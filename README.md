# Written on the Wall II, Conjecture 269 is false

A Lean 4 / Mathlib proof that Graffiti.pc conjecture 269 from *Written on the Wall II* fails, using
Qirui Zhu and Jiayuan Wang's 170-vertex counterexample (doi:10.5281/zenodo.24724578).

- `Challenge.lean`: the statement, copied from google-deepmind/formal-conjectures
  (`WrittenOnTheWallII/GraphConjecture269.lean`), with `sorry`.
- `Solution.lean`: the same statement, proved.
- `WOWII269/Proof.lean`: the graph and the proof.

The graph is connected and has no 4-cycle; its four hubs totally dominate it, so the total
domination number is at most 4. Its center has 166 vertices (eccentricity 4), and the average
distance between distinct center vertices is 82174/27390 = 3 + 2/13695, so the conjectured lower
bound is ⌈1 + 3 + 2/13695⌉ = 5. Every distance is certified by a breadth-first-search parent
function and checked by the kernel with `decide +kernel`.

Build with `lake exe cache get && lake build` (the kernel checks take a few minutes). Axioms:
`propext`, `Classical.choice`, `Quot.sound`.
