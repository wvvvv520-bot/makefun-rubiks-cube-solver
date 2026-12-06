// Rubik's Cube solver — own implementation of the Kociemba two-phase algorithm.
// Reads cubes from MAKEFUN_INPUT_DIR (default /input): one 54-letter facelet
// string per instance dir (cube.txt, Kociemba order, faces U R F D L B).
// Writes MAKEFUN_OUTPUT_DIR/<id>/solution.txt for each instance (moves
// whitespace-separated, face letter + optional 2 or ').
// Deterministic: every budget is a fixed node count. No wall clock, no
// randomness. Pruning tables are generated at runtime in memory (no table
// files shipped), so the repository stays small.

import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';

// ---- budgets (fixed work counts) ----
const P1_NODES = 50000000;   // phase-1 search node cap per cube
const P1_SOLS = 5000;        // phase-1 solutions enumerated per cube
const P2_NODES = 2000000;    // phase-2 node cap per phase-1 solution
const TOTAL_NODES = 50000000;// total node cap per cube (bounds worst-case time; binds only for the hardest ~10% of cubes)
const STOP_AT = 18;          // stop improving a cube once a solution this short is found
const P1_MAX_DEPTH = 12;
const P2_MAX_DEPTH = 18;

const FACES = 'URFDLB';
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function Cnk(n, k) {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

// ---- cubie model: the six basic face turns ----
// cp/ep: which cubie sits at each position; co/eo: its orientation.
// Convention: new.cp[i] = old.cp[M.cp[i]] (the cubie now at position i came
// from position M.cp[i]).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const ID = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };

// compose: apply A then B (new.cp[to] = A.cp[B.cp[to]])
function composeMove(A, B) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const f = B.cp[i]; cp[i] = A.cp[f]; co[i] = (A.co[f] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const f = B.ep[i]; ep[i] = A.ep[f]; eo[i] = (A.eo[f] + B.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
// the 18 moves: m = face*3 + power (0 quarter, 1 half, 2 prime)
const MOVE = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) {
  let m = ID;
  for (let k = 0; k <= p; k++) m = composeMove(m, BASIC[f]);
  MOVE.push(m);
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// G1 moves (phase 2): U,U2,U',D,D2,D',R2,F2,L2,B2
const G1 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

// ---- coordinate conversions (Kociemba coordinates) ----
function coToTwist(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function twistToCo(t) {
  const co = new Array(8).fill(0);
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
function eoToFlip(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function flipToEo(f) {
  const eo = new Array(12).fill(0);
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f & 1; s += eo[i]; f >>= 1; }
  eo[11] = s & 1;
  return eo;
}
// slice: index of the 4 positions holding slice edges (FR,FL,BL,BR = edges 8..11).
// Solved cube -> 0.
function epToSlice(ep) {
  const q = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) q.push(i);
  return Cnk(11 - q[3], 1) + Cnk(11 - q[2], 2) + Cnk(11 - q[1], 3) + Cnk(11 - q[0], 4);
}
const SLICE_POS = new Array(495);
for (let a = 0; a < 9; a++) for (let b = a + 1; b < 10; b++) for (let c = b + 1; c < 11; c++) for (let d = c + 1; d < 12; d++) {
  SLICE_POS[Cnk(11 - d, 1) + Cnk(11 - c, 2) + Cnk(11 - b, 3) + Cnk(11 - a, 4)] = [a, b, c, d];
}
function sliceToEp(s) {
  const pos = SLICE_POS[s];
  const ep = new Array(12);
  let si = 0, ni = 0;
  for (let i = 0; i < 12; i++) {
    if (si < 4 && i === pos[si]) { ep[i] = 8 + si; si++; }
    else { ep[i] = ni; ni++; }
  }
  return ep;
}
// permutations via factorial number system
function permToArr(p, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const d = (p / f) | 0; out[i] = avail[d]; avail.splice(d, 1); p %= f; }
  return out;
}
function arrToPerm(a) {
  const n = a.length;
  let p = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++; p += c * FACT[n - 1 - i]; }
  return p;
}
const cpToPerm = (cp) => arrToPerm(cp);
const permToCp = (p) => permToArr(p, 8);
const epToUDPerm = (ep) => arrToPerm(ep.slice(0, 8));
const udPermToEp = (p) => permToArr(p, 8).concat([8, 9, 10, 11]);
const epToSlicePerm = (ep) => arrToPerm(ep.slice(8, 12).map((x) => x - 8));
const slicePermToEp = (p) => [0, 1, 2, 3, 4, 5, 6, 7].concat(permToArr(p, 4).map((x) => x + 8));

// ---- facelet <-> cubie ----
const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)], [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)], [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)], [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)], [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)], [fidx('U', 8), fidx('F', 2)], [fidx('U', 4), fidx('L', 2)], [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)], [fidx('D', 2), fidx('F', 8)], [fidx('D', 4), fidx('L', 8)], [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)], [fidx('F', 4), fidx('L', 6)], [fidx('B', 6), fidx('L', 4)], [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j; co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function applyMoveCubie(c, m) {
  const M = MOVE[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const f = M.cp[i]; cp[i] = c.cp[f]; co[i] = (c.co[f] + M.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const f = M.ep[i]; ep[i] = c.ep[f]; eo[i] = (c.eo[f] + M.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// ---- coordinate move tables (built at runtime) ----
let twistMove, flipMove, sliceMove, cornMove, udMove, slicePermMove;
function buildMoveTables() {
  twistMove = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = twistToCo(t);
    for (let m = 0; m < 18; m++) {
      const M = MOVE[m];
      let nt = 0;
      for (let i = 0; i < 7; i++) nt = nt * 3 + ((co[M.cp[i]] + M.co[i]) % 3);
      twistMove[t * 18 + m] = nt;
    }
  }
  flipMove = new Uint16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    const eo = flipToEo(f);
    for (let m = 0; m < 18; m++) {
      const M = MOVE[m];
      let nf = 0;
      for (let i = 0; i < 11; i++) nf = nf * 2 + ((eo[M.ep[i]] + M.eo[i]) % 2);
      flipMove[f * 18 + m] = nf;
    }
  }
  sliceMove = new Uint16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    const ep = sliceToEp(s);
    for (let m = 0; m < 18; m++) {
      const M = MOVE[m];
      const nep = new Array(12);
      for (let i = 0; i < 12; i++) nep[i] = ep[M.ep[i]];
      sliceMove[s * 18 + m] = epToSlice(nep);
    }
  }
  cornMove = new Uint16Array(40320 * 10);
  for (let p = 0; p < 40320; p++) {
    const cp = permToArr(p, 8);
    for (let gi = 0; gi < 10; gi++) {
      const M = MOVE[G1[gi]];
      const ncp = new Array(8);
      for (let i = 0; i < 8; i++) ncp[i] = cp[M.cp[i]];
      cornMove[p * 10 + gi] = arrToPerm(ncp);
    }
  }
  udMove = new Uint16Array(40320 * 10);
  for (let p = 0; p < 40320; p++) {
    const ep = udPermToEp(p);
    for (let gi = 0; gi < 10; gi++) {
      const M = MOVE[G1[gi]];
      const nep = new Array(12);
      for (let i = 0; i < 12; i++) nep[i] = ep[M.ep[i]];
      udMove[p * 10 + gi] = arrToPerm(nep.slice(0, 8));
    }
  }
  slicePermMove = new Uint16Array(24 * 10);
  for (let p = 0; p < 24; p++) {
    const ep = slicePermToEp(p);
    for (let gi = 0; gi < 10; gi++) {
      const M = MOVE[G1[gi]];
      const nep = new Array(12);
      for (let i = 0; i < 12; i++) nep[i] = ep[M.ep[i]];
      slicePermMove[p * 10 + gi] = arrToPerm(nep.slice(8, 12).map((x) => x - 8));
    }
  }
}

// ---- pruning tables via BFS (built at runtime) ----
function buildPrune(moveA, sizeA, moveB, sizeB, nMoves) {
  const N = sizeA * sizeB;
  const depth = new Int8Array(N).fill(-1);
  const queue = new Int32Array(N);
  depth[0] = 0;
  let qh = 0, qt = 0;
  queue[qt++] = 0;
  while (qh < qt) {
    const idx = queue[qh++];
    const a = (idx / sizeB) | 0, b = idx % sizeB, d = depth[idx];
    for (let m = 0; m < nMoves; m++) {
      const nidx = moveA[a * nMoves + m] * sizeB + moveB[b * nMoves + m];
      if (depth[nidx] === -1) { depth[nidx] = d + 1; queue[qt++] = nidx; }
    }
  }
  return depth;
}
let flipSlice, twistSlice, sliceCorn, sliceEdge;
function buildPruneTables() {
  flipSlice = buildPrune(flipMove, 2048, sliceMove, 495, 18);
  twistSlice = buildPrune(twistMove, 2187, sliceMove, 495, 18);
  sliceCorn = buildPrune(slicePermMove, 24, cornMove, 40320, 10);
  sliceEdge = buildPrune(slicePermMove, 24, udMove, 40320, 10);
}

// ---- two-phase search ----
function solveCube(cube, cfg) {
  const tw0 = coToTwist(cube.co), fl0 = eoToFlip(cube.eo), sl0 = epToSlice(cube.ep);
  if (tw0 === 0 && fl0 === 0 && sl0 === 0 && cpToPerm(cube.cp) === 0 && epToUDPerm(cube.ep) === 0 && epToSlicePerm(cube.ep) === 0) {
    return { moves: [], best: 0 };
  }
  let best = Infinity, bestSeq = null;
  let nodes = 0;
  let p1Nodes = 0;
  const sols = [];

  // Phase 2: IDA* inside the G1 subgroup from the state left by a phase-1
  // sequence. Coordinates: corner permutation, UD-edge permutation, slice
  // permutation. Heuristic: max of the two pruning tables.
  function phase2(corn, ud, sp, maxLen) {
    const h0 = Math.max(sliceCorn[sp * 40320 + corn], sliceEdge[sp * 40320 + ud]);
    if (h0 > maxLen) return null;
    let p2Nodes = 0;
    const seq = [];
    function dfs(c, u, s, depth, lastFace) {
      if (p2Nodes >= cfg.p2Nodes || nodes >= cfg.totalNodes) return false;
      p2Nodes++; nodes++;
      if (depth === 0) return c === 0 && u === 0 && s === 0;
      const h = Math.max(sliceCorn[s * 40320 + c], sliceEdge[s * 40320 + u]);
      if (depth < h) return false;
      for (let gi = 0; gi < 10; gi++) {
        const m = G1[gi];
        const face = (m / 3) | 0;
        if (face === lastFace) continue;
        seq.push(m);
        if (dfs(cornMove[c * 10 + gi], udMove[u * 10 + gi], slicePermMove[s * 10 + gi], depth - 1, face)) return true;
        seq.pop();
        if (p2Nodes >= cfg.p2Nodes || nodes >= cfg.totalNodes) return false;
      }
      return false;
    }
    for (let lim = h0; lim <= maxLen; lim++) {
      seq.length = 0;
      if (dfs(corn, ud, sp, lim, -1)) return seq.slice();
      if (p2Nodes >= cfg.p2Nodes || nodes >= cfg.totalNodes) break;
    }
    return null;
  }

  // Phase 1: IDA* over all 18 moves; a solution is a sequence that zeroes
  // twist, flip and slice (the cube is then inside the G1 subgroup).
  // Note: the solution-count cap is enforced between depth levels (in the
  // loop below), not inside this DFS, so one level enumerates freely up to
  // the node caps.
  function dfs1(tw, fl, sl, depth, lastFace, seq) {
    if (p1Nodes >= cfg.p1Nodes || nodes >= cfg.totalNodes) return;
    p1Nodes++; nodes++;
    if (tw === 0 && fl === 0 && sl === 0) {
      if (depth === 0) sols.push(seq.slice());
      return;
    }
    if (depth === 0) return;
    const h = Math.max(flipSlice[fl * 495 + sl], twistSlice[tw * 495 + sl]);
    if (depth < h) return;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      seq.push(m);
      dfs1(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], depth - 1, face, seq);
      seq.pop();
      if (p1Nodes >= cfg.p1Nodes || nodes >= cfg.totalNodes) return;
    }
  }

  const h0 = Math.max(flipSlice[fl0 * 495 + sl0], twistSlice[tw0 * 495 + sl0]);
  for (let lim = h0; lim <= cfg.p1MaxDepth; lim++) {
    const before = sols.length;
    dfs1(tw0, fl0, sl0, lim, -1, []);
    for (let i = before; i < sols.length; i++) {
      const s1 = sols[i];
      if (best !== Infinity && s1.length >= best) continue;
      let c = cube;
      for (const m of s1) c = applyMoveCubie(c, m);
      const corn = cpToPerm(c.cp), ud = epToUDPerm(c.ep), sp = epToSlicePerm(c.ep);
      const maxLen = best === Infinity ? P2_MAX_DEPTH : best - s1.length - 1;
      const s2 = phase2(corn, ud, sp, maxLen);
      if (s2 !== null) {
        const total = s1.length + s2.length;
        if (total < best) { best = total; bestSeq = s1.concat(s2); }
      }
    }
    if (best <= cfg.stopAt) break;
    if (p1Nodes >= cfg.p1Nodes || sols.length >= cfg.p1Sols || nodes >= cfg.totalNodes) break;
  }
  return { moves: bestSeq, best };
}

const CFG = { p1Nodes: P1_NODES, p1Sols: P1_SOLS, p2Nodes: P2_NODES, totalNodes: TOTAL_NODES, stopAt: STOP_AT, p1MaxDepth: P1_MAX_DEPTH };
function solveWithRescue(cube) {
  const r = solveCube(cube, CFG);
  if (r.moves !== null) return r;
  // Rescue: much bigger budgets, deeper phase 1. Deterministic, fixed counts.
  const rescue = { p1Nodes: 2000000, p1Sols: 200, p2Nodes: 200000, totalNodes: 20000000, stopAt: 18, p1MaxDepth: 13 };
  return solveCube(cube, rescue);
}

// ---- driver ----
function main() {
  buildMoveTables();
  buildPruneTables();
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = readdirSync(inDir, { withFileTypes: true })
    .filter((d) => d.isDirectory())
    .map((d) => d.name)
    .sort();
  for (const id of ids) {
    let text = '';
    try {
      const s = readFileSync(`${inDir}/${id}/cube.txt`, 'utf8').trim();
      const cube = fromFacelets(s);
      if (cube) {
        const r = solveWithRescue(cube);
        if (r.moves !== null) text = r.moves.map(moveName).join(' ');
      }
    } catch (e) {
      // unreadable/invalid cube: leave an empty solution file
    }
    mkdirSync(`${outDir}/${id}`, { recursive: true });
    writeFileSync(`${outDir}/${id}/solution.txt`, text, { mode: 0o644 });
  }
}
main();
