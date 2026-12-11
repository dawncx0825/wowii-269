/-
Copyright (c) 2026 An Xiru. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOWII269.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A counterexample to WOWII Conjecture 269

Qirui Zhu and Jiayuan Wang's 170-vertex graph. Vertex `n : Fin 170` is: `0, 1, 2, 3` the hubs
`a₁, b₁, a₂, b₂`; `4 + 4i + k` (`i < 21`) the vertices `pᵢ, qᵢ, xᵢ, zᵢ` for `k = 0, 1, 2, 3`;
`88 + 2j + k` (`j < 40`) the vertices `uⱼ, vⱼ`; `168, 169` the leaves at `a₁, a₂`. Adjacency and
distances depend only on the types of the two vertices and on whether they share an index, so they
are read from small tables. Distances are certified by a parent function (a BFS tree from every
source), and all finite checks are done by the kernel with `decide +kernel`.
-/

@[expose] public section


namespace WOWII269

def ty (n : ℕ) : ℕ :=
  if n < 4 then n else if n < 88 then 4 + (n - 4) % 4 else if n < 168 then 8 + (n - 88) % 2
  else n - 158
def ix (n : ℕ) : ℕ :=
  if n < 4 then 0 else if n < 88 then (n - 4) / 4 else if n < 168 then (n - 88) / 2 else 0
def fam (t : ℕ) : ℕ := if t < 4 then 0 else if t < 8 then 1 else if t < 10 then 2 else t - 7
def sameIx (a b : ℕ) : Bool :=
  fam (ty a) == fam (ty b) && (fam (ty a) == 1 || fam (ty a) == 2) && ix a == ix b
def kidx (a b : ℕ) : ℕ := (ty a * 12 + ty b) * 2 + (if sameIx a b then 1 else 0)
def adjM : ℕ := 474284399296704437204613223235289073401010239457416624709833300986724378039292164
def dM : ℕ := 151587558547324847091667607606029350954843008121149665514785546496015823437931346905298076635596924774556096980908699078791033074605844359044597064680736523187289824288840839526161186879367964615971766937053993839413287606098989647770303473728632147437170752
def pM : ℕ := 661307969931763437650383443177959276587642205924863074781128517518110887841329901953681885424522399471927334804753611970169870607024196482719050203178501632077576305730778376639057464384796967674868193858706288904738214226109928885918832378397495586179989365628521578258613596983180899708719522503447336624530483953482879410067392407229784066629783963516951232235162030534116705715744138310992112007736858818520557098543593195266943000030106217750762636472407197099873737099661896179222316577768323243057348608
def adjB (a b : ℕ) : Bool := (adjM >>> kidx a b) % 2 == 1
def Dn (a b : ℕ) : ℕ := (dM >>> (3 * kidx a b)) % 8
def enc (t i : ℕ) : ℕ :=
  if t < 4 then t else if t < 8 then 4 + 4 * i + (t - 4) else if t < 10 then 88 + 2 * i + (t - 8)
  else 168 + (t - 10)
def parN (s v : ℕ) : ℕ :=
  let c := (pM >>> (6 * kidx s v)) % 64
  if c < 4 then c else if c = 4 then 168 else if c = 5 then 169
  else if c < 18 then enc (c - 6) (ix v) else if c < 30 then enc (c - 18) (ix s) else enc (c - 30) 0

abbrev V := Fin 170

def D (a b : V) : ℕ := Dn a.val b.val
def par (s v : V) : V := ⟨parN s.val v.val % 170, Nat.mod_lt _ (by decide)⟩


def nbrN (n : ℕ) : List ℕ :=
  match ty n with
  | 0 => [1, 168] ++ (List.range 21).map (enc 4) ++ (List.range 21).map (enc 6)
  | 1 => [0] ++ (List.range 40).map (enc 8)
  | 2 => [3, 169] ++ (List.range 21).map (enc 5) ++ (List.range 21).map (enc 7)
  | 3 => [2] ++ (List.range 40).map (enc 9)
  | 4 => [0, enc 5 (ix n), enc 6 (ix n)]
  | 5 => [2, enc 4 (ix n), enc 7 (ix n)]
  | 6 => [0, enc 4 (ix n)]
  | 7 => [2, enc 5 (ix n)]
  | 8 => [1, enc 9 (ix n)]
  | 9 => [3, enc 8 (ix n)]
  | 10 => [0]
  | _ => [2]

open SimpleGraph

def G : SimpleGraph V where
  Adj a b := adjB a.val b.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adjB a.val b.val = true))

lemma hpar : ∀ s v : V, v ≠ s → G.Adj v (par s v) ∧ D s (par s v) + 1 = D s v := by
  decide +kernel

lemma hlip : ∀ v w : V, G.Adj v w → ∀ s, D s v ≤ D s w + 1 := by
  decide +kernel

lemma h0 : ∀ s : V, D s s = 0 := by decide +kernel

lemma nbr_complete : ∀ a b : V, G.Adj a b → b.val ∈ nbrN a.val := by
  decide +kernel

lemma c4_check : ∀ a : V, ∀ b ∈ nbrN a.val, ∀ d ∈ nbrN a.val, b ≠ d →
    ∀ c ∈ nbrN b, c ≠ a.val → adjB d c = false := by
  decide +kernel


/-- A BFS certificate determines graph distances from `s`. -/
lemma walk_bound {α : Type*} (H : SimpleGraph α) (L : α → ℕ)
    (hlip : ∀ v w, H.Adj v w → L v ≤ L w + 1) {u v : α} (p : H.Walk u v) :
    L v ≤ L u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [Walk.length_cons]
    have := hlip _ _ h.symm
    omega

lemma reach_of_cert {α : Type*} (H : SimpleGraph α) (s : α) (L : α → ℕ)
    (h0 : L s = 0) (hpar : ∀ v, v ≠ s → ∃ w, H.Adj v w ∧ L w + 1 = L v) :
    ∀ n, ∀ v, L v = n → ∃ p : H.Walk s v, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    by_cases h : v = s
    · subst h; exact ⟨Walk.nil, rfl⟩
    · obtain ⟨w, -, hw⟩ := hpar v h; omega
  | succ n ih =>
    intro v hv
    have h : v ≠ s := by rintro rfl; omega
    obtain ⟨w, hadj, hw⟩ := hpar v h
    obtain ⟨p, hp⟩ := ih w (by omega)
    exact ⟨p.concat hadj.symm, by simp [hp]⟩

lemma dist_of_cert {α : Type*} (H : SimpleGraph α) (s : α) (L : α → ℕ)
    (h0 : L s = 0) (hpar : ∀ v, v ≠ s → ∃ w, H.Adj v w ∧ L w + 1 = L v)
    (hlip : ∀ v w, H.Adj v w → L v ≤ L w + 1) (v : α) :
    H.Reachable s v ∧ H.dist s v = L v := by
  obtain ⟨p, hp⟩ := reach_of_cert H s L h0 hpar _ v rfl
  have hr : H.Reachable s v := ⟨p⟩
  refine ⟨hr, le_antisymm ?_ ?_⟩
  · exact hp ▸ dist_le p
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    have := walk_bound H L hlip q
    omega

lemma dist_eq (s v : V) : G.Reachable s v ∧ G.dist s v = D s v :=
  dist_of_cert G s (D s) (h0 s) (fun v hv => ⟨par s v, hpar s v hv⟩)
    (fun v w h => hlip v w h s) v

lemma connected : G.Connected := by
  have : Nonempty V := ⟨0⟩
  exact ⟨fun u v => (dist_eq u v).1⟩

lemma edist_eq (s v : V) : G.edist s v = D s v := by
  rw [← (dist_eq s v).1.coe_dist_eq_edist, (dist_eq s v).2]

/-- Eccentricities. -/
def e (s : V) : ℕ := if ty s.val = 1 ∨ ty s.val = 3 ∨ ty s.val = 10 ∨ ty s.val = 11 then 5 else 4

lemma D_le_e : ∀ s v : V, D s v ≤ e s := by decide +kernel
lemma e_attained : ∀ s : V, ∃ v, D s v = e s := by decide +kernel

lemma eccent_eq (s : V) : G.eccent s = e s := by
  apply le_antisymm
  · apply iSup_le
    intro v
    rw [edist_eq]
    exact_mod_cast D_le_e s v
  · obtain ⟨v, hv⟩ := e_attained s
    rw [← hv, ← edist_eq]
    exact edist_le_eccent

lemma four_le_e : ∀ s : V, 4 ≤ e s := by decide +kernel

lemma radius_eq : G.radius = 4 := by
  apply le_antisymm
  · have : e 0 = 4 := by decide
    exact (radius_le_eccent (u := 0)).trans (by rw [eccent_eq, this]; rfl)
  · apply le_iInf
    intro u
    rw [eccent_eq]
    exact_mod_cast four_le_e u

def C : Finset V := Finset.univ.filter fun v => e v = 4

lemma mem_center (v : V) : v ∈ G.center ↔ v ∈ C := by
  simp only [center, Set.mem_ofPred_eq, eccent_eq, radius_eq, C, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact_mod_cast Iff.rfl


lemma c4_free : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, hab, hbc, hcd, hda⟩
  have := c4_check a b.val (nbr_complete a b hab) d.val (nbr_complete a d hda.symm)
    (fun h => hbd (Fin.ext h)) c.val (nbr_complete b c hbc) (fun h => hac (Fin.ext h).symm)
  have h2 : adjB d.val c.val = true := hcd.symm
  rw [this] at h2
  exact Bool.false_ne_true h2

def hubs : Finset V := {0, 1, 2, 3}

lemma hubs_dom : ∀ v : V, ∃ w ∈ hubs, G.Adj v w := by decide +kernel

lemma totalDom_le : G.totalDominationNumber ≤ 4 := by
  apply Nat.sInf_le
  exact ⟨hubs, ⟨fun v => by
    obtain ⟨w, hw, h⟩ := hubs_dom v
    exact ⟨w, by exact_mod_cast hw, h⟩, by decide⟩⟩

def pairsC : Finset (V × V) := (C ×ˢ C).filter fun p => p.1 ≠ p.2

lemma pairsC_card : pairsC.card = 27390 := by decide +kernel
lemma pairsC_sum : ∑ p ∈ pairsC, D p.1 p.2 = 82174 := by decide +kernel

lemma distAvg_eq : distAvgSet G G.center = 82174 / 27390 := by
  classical
  unfold distAvgSet
  have hP : ((G.center.toFinset ×ˢ G.center.toFinset).filter fun p : V × V => p.1 ≠ p.2) =
      pairsC := by
    ext p
    simp [pairsC, Set.mem_toFinset, mem_center]
  simp only
  rw [hP]
  have hne : pairsC.Nonempty := by
    rw [← Finset.card_pos, pairsC_card]; norm_num
  rw [ite_eq_left hne, pairsC_card]
  have : ∑ p ∈ pairsC, (G.dist p.1 p.2 : ℝ) = 82174 := by
    rw [show (82174 : ℝ) = ((82174 : ℕ) : ℝ) by norm_num, ← pairsC_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [(dist_eq p.1 p.2).2]
  rw [this]
  norm_num


/-- WOWII Conjecture 269 is false. -/
theorem not_conjecture269 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected →
      (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ⌈1 + distAvgSet G G.center⌉ ≤ (G.totalDominationNumber : ℤ) := by
  intro h
  have key := h V G connected c4_free
  rw [distAvg_eq] at key
  have h4 := totalDom_le
  have hc : ⌈(1 : ℝ) + 82174 / 27390⌉ = 5 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [hc] at key
  have : (G.totalDominationNumber : ℤ) ≤ 4 := by exact_mod_cast h4
  omega


end WOWII269
