/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Uniform.Small

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The diagrams of rank at least three with few reflections

Geometry paper, Lemma 6.4, with the diagram read from the Coxeter matrix.

*Hand proof.* The number of reflections is `n h / 2`. The file `Small` proves that at most ten reflections is the same as
`(n - 2) (h - 4) <= 2`, and the same as a numbered path in which the edges are given by their weights `2 cos (pi / label)`.
It also reads the Coxeter matrix and `h` from such a path. So it remains to go from the labels back to the weights. A label
`3` has weight `1`, a label `4` has weight with square `2`, and a label `2`, or a node and itself, has weight `0`. With
`r + d <= 2` and `r >= 1` the last label is `3` or `4`, and these values are the rows that define the path in `Small`.

*Fidelity.* `n` is the number of the nodes and `h` is `χ.order`, the Coxeter number. The differences are differences of
natural numbers; as `n >= 3` and `h >= 4`, which is the third clause, they are the ordinary ones. Clauses 1 and 2 are the
equivalences (1) with (2) and (1) with (3), and `IsEndPath` is the condition on the diagram in (3). The last clause has the
two formulas after the list.
-/

set_option maxHeartbeats 1600000

namespace UniformFan
open F1 F16 VIII93U FANRHO FANRAD

/-- The diagram is a path on `r + 2` nodes, numbered by `e 1, ..., e (r + 2)`; its first `r` edges have the label `3`, and the last edge has the label `3 + d`. -/
def IsEndPath {B : Type} [Fintype B] (M : CoxeterMatrix B) (r d : ℕ) (e : ℕ → B) : Prop :=
  1 ≤ r ∧ Fintype.card B = r + 2 ∧ Set.BijOn e (Set.Icc 1 (r + 2)) Set.univ ∧
    ∀ k l, 1 ≤ k → k < l → l ≤ r + 2 → M (e k) (e l) = if l = k + 1 then 3 + (if k = r + 1 then d else 0) else 2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {v : B → ℝ} {κ : ℝ}

theorem weight_zero (G : Dg M v κ) {i j : B} (h : M i j = 2) : Gm M i j = 0 := by
  rcases G.val i j with t | t | t | t
  · exact t.1
  all_goals (have := t.2; omega)

theorem weight_one (G : Dg M v κ) {i j : B} (h : M i j = 3) : Gm M i j = 1 := by
  rcases G.val i j with t | t | t | t
  · rcases t.2 with e | e
    · rw [e, M.diagonal] at h; omega
    · omega
  · exact t.1
  all_goals (have := t.2; omega)

theorem weight_two (G : Dg M v κ) {i j : B} (h : M i j = 4) : Gm M i j ^ 2 = 2 := by
  rcases G.val i j with t | t | t | t
  · rcases t.2 with e | e
    · rw [e, M.diagonal] at h; omega
    · omega
  · have := t.2; omega
  · exact t.1
  · have := t.2; omega

theorem weight_self (i : B) : Gm M i i = 0 := by
  by_contra h
  exact (adj_of_Gm h).1 rfl

/-- from the labels to the weights -/
theorem weights_of_labels (G : Dg M v κ) {r d : ℕ} {e : ℕ → B} (hd : d ≤ 1) (P : IsEndPath M r d e) : EndPath M r d e := by
  obtain ⟨hr, hs, hb, hl⟩ := P
  have num : ∀ j, ∃ l, 1 ≤ l ∧ l ≤ r + 2 ∧ j = e l := fun j => by
    obtain ⟨l, h, rfl⟩ := hb.2.2 (Set.mem_univ j)
    exact ⟨l, h.1, h.2, rfl⟩
  have inj : ∀ {a b : ℕ}, 1 ≤ a → a ≤ r + 2 → 1 ≤ b → b ≤ r + 2 → e a = e b → a = b :=
    fun h1 h2 h3 h4 h => hb.2.1 ⟨h1, h2⟩ ⟨h3, h4⟩ h
  have far : ∀ {k l : ℕ}, 1 ≤ k → k + 1 < l → l ≤ r + 2 → Gm M (e k) (e l) = 0 := fun h1 h2 h3 =>
    weight_zero G (by rw [hl _ _ h1 (by omega) h3, ite_eq_right (by omega)])
  have near : ∀ {k : ℕ}, 1 ≤ k → k ≤ r → Gm M (e k) (e (k + 1)) = 1 := fun h1 h2 =>
    weight_one G (by rw [hl _ _ h1 (by omega) (by omega), ite_eq_left rfl, ite_eq_right (by omega)])
  refine ⟨hr, hs, hb, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2 j
    obtain ⟨l, l1, l2, rfl⟩ := num j
    rcases Nat.lt_trichotomy l k with h | h | h
    · rw [ite_eq_right (fun h' => by have := inj l1 l2 (by omega) (by omega) h'; omega), zero_add]
      by_cases h3 : l + 1 = k
      · subst h3
        rw [ite_eq_left ⟨by omega, by rw [Nat.add_sub_cancel]⟩, G.symm]
        exact near l1 (by omega)
      · rw [ite_eq_right (fun h' => by have := inj l1 l2 (by omega) (by omega) h'.2; omega), G.symm]
        exact far l1 (by omega) (by omega)
    · subst h
      rw [weight_self, ite_eq_right (fun h' => by have := inj l1 l2 (by omega) (by omega) h'; omega),
        ite_eq_right (fun h' => by have := inj l1 l2 (by omega) (by omega) h'.2; omega), add_zero]
    · rw [ite_eq_right (c := 2 ≤ k ∧ e l = e (k - 1)) (fun h' => by have := inj l1 l2 (by omega) (by omega) h'.2; omega), add_zero]
      by_cases h3 : l = k + 1
      · subst h3
        rw [ite_eq_left rfl]; exact near h1 h2
      · rw [ite_eq_right (fun h' => h3 (inj l1 l2 (by omega) (by omega) h'))]
        exact far h1 (by omega) l2
  · have h := hl (r + 1) (r + 2) (by omega) (by omega) le_rfl
    rw [ite_eq_left rfl, ite_eq_left rfl] at h
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · rw [weight_one G h]; norm_num
    · rw [weight_two G h]; norm_num
  · intro j j1 j2
    obtain ⟨l, l1, l2, rfl⟩ := num j
    rcases Nat.lt_trichotomy l (r + 1) with h | h | h
    · have : l ≠ r := fun h' => j1 (by rw [h'])
      rw [G.symm]; exact far l1 (by omega) (by omega)
    · rw [h]; exact weight_self _
    · exact absurd (by rw [show l = r + 2 by omega]) j2
  · intro j j1
    obtain ⟨l, l1, l2, rfl⟩ := num j
    rcases Nat.lt_trichotomy l (r + 1) with h | h | h
    · rw [G.symm]; exact far l1 (by omega) le_rfl
    · exact absurd (by rw [h]) j1
    · rw [show l = r + 2 by omega]; exact weight_self _

/-- **The diagrams of rank at least three with `n h <= 20`.** -/
theorem small_diagrams (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) :
    (Fintype.card B * χ.order ≤ 20 ↔ (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
    (Fintype.card B * χ.order ≤ 20 ↔ ∃ r d e, IsEndPath M r d e ∧ r + d ≤ 2) ∧
    4 ≤ χ.order ∧
    ∀ r d e, IsEndPath M r d e → r + d ≤ 2 →
      χ.order = r + 3 + d * (r + 1) ∧ (Fintype.card B - 2) * (χ.order - 4) = 2 * (r + d - 1) := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  have h2 := ord_two cs χ hω hM
  have G : Dg M v (kap χ.order) := mkDg cs hM hc h2 hv he
  have count := refl_count cs χ hM
  obtain ⟨di, ord⟩ := diagram hM χ hc
  have cr := (criterion hM χ (m := 1) le_rfl).2
  rw [one_mul] at cr
  have back : ∀ r d e, IsEndPath M r d e → r + d ≤ 2 → EndPath M r d e := fun r d e P b =>
    weights_of_labels G (by have := P.1; omega) P
  refine ⟨?_, ?_, rank_order G h2, ?_⟩
  · constructor
    · intro h; by_contra h'
      have := cr.1 (by omega)
      omega
    · intro h; by_contra h'
      have := cr.2 ⟨hc, Or.inl ⟨rfl, by omega⟩⟩
      omega
  · constructor
    · intro h
      obtain ⟨r, d, e, P, b⟩ := di.1 (by omega)
      have h1 := P.length
      exact ⟨r, d, e, ⟨h1, P.size, P.numbering, (ord r d e P (by omega)).2⟩, b⟩
    · rintro ⟨r, d, e, P, b⟩
      have := di.2 ⟨r, d, e, back r d e P b, b⟩
      omega
  · intro r d e P b
    have h1 := P.1
    have o := (ord r d e (back r d e P b) (by omega)).1
    refine ⟨o, ?_⟩
    rw [o, P.2.1]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (r = 1 ∧ d = 0) ∨ (r = 1 ∧ d = 1) ∨ (r = 2 ∧ d = 0) := by omega
    all_goals norm_num

end UniformFan
