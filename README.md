# Rubik's Cube Solver

A from-scratch implementation of the Kociemba two-phase algorithm in plain
Node.js (stdlib only, no dependencies).

How it works:

- The cube is modelled as corner/edge cubies with orientations.
- Phase 1 (IDA\* over all 18 moves) brings the cube into the G1 subgroup:
  all corners and edges oriented, and the four middle-slice edges in the
  middle layer.
- Phase 2 (IDA\* over the 10 G1 moves) solves the cube inside that subgroup.
- Both phases use coordinate-based pruning tables (corner twist, edge flip,
  slice position, corner permutation, UD-edge permutation, slice permutation)
  that are generated at runtime in memory by breadth-first search, so no
  table files are shipped and the repository stays small.
- The search is fully deterministic: every budget is a fixed node count.
  There is no wall-clock reading and no randomness, so two runs write
  byte-identical solutions.

Usage: set `MAKEFUN_INPUT_DIR` (default `/input`) to a directory holding one
subdirectory per instance, each with a `cube.txt` (54-letter facelet string,
Kociemba order, faces U R F D L B). Solutions are written to
`MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (default `/output`).
