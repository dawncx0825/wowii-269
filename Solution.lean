/-
Copyright (c) 2026 An Xiru. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOWII269.Proof

/-! # Proved solution

The statement of `Challenge.lean`, proved from the explicit 170-vertex graph in
`WOWII269/Proof.lean`. -/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture269

open SimpleGraph

/--
WOWII Conjecture 269 claims that for a simple connected $C_4$-free graph $G$ on at least two
vertices, $\gamma_t(G) \ge \lceil 1 + \operatorname{dist}_{\mathrm{avg}}(C) \rceil$, where
$\gamma_t(G)$ is the total domination number and $C$ is the center. This statement says that the
conjecture is false.
-/
theorem conjecture269 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected →
      (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ⌈1 + distAvgSet G G.center⌉ ≤ (G.totalDominationNumber : ℤ) :=
  WOWII269.not_conjecture269

end WrittenOnTheWallII.GraphConjecture269
