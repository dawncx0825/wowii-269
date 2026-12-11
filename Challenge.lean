/-
Copyright (c) 2026 An Xiru. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A counterexample to Written on the Wall II, Conjecture 269

E. DeLaVina, *Written on the Wall II, Conjectures of Graffiti.pc*, Conjecture 269. Qirui Zhu and
Jiayuan Wang refuted it: doi:10.5281/zenodo.24724578. The statement and the definitions it uses are
copied from google-deepmind/formal-conjectures (`WrittenOnTheWallII/GraphConjecture269.lean`).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-- The average distance between distinct vertices of a set `S`: the mean of
`dist_G(u, v)` over all ordered pairs `(u, v)` of distinct vertices of `S`. Returns `0` when `S`
contains fewer than two vertices. -/
noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

end SimpleGraph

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
  sorry

end WrittenOnTheWallII.GraphConjecture269
