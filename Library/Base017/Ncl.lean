/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base017.Form

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F17.Ncl

open Real

variable {B : Type*} {M : CoxeterMatrix B}

/-- A node of `N'` has the colour of `p 0`. -/
theorem colour_of_mem_ncN {n : ℕ} {p : Fin n → B} (hp : IsLabel3Path M p) {c : B → Bool}
    (hc : ∀ i j : B, i ≠ j → c i = c j → M i j = 2) (h0 : 0 < n) {k : B} (hk : k ∈ ncN M p) :
    c k = c (p ⟨0, h0⟩) := by
  obtain ⟨-, _, ⟨s', hs', rfl⟩, hadj⟩ := hk
  have hadj' := Glue.coxeterGraph_adj_iff.mp hadj
  have hne : c k ≠ c (p s') := by
    intro h
    exact hadj'.2 (by rw [M.symmetric]; exact hc _ _ (Ne.symm hadj'.1) h)
  have hodd : c (p s') ≠ c (p ⟨0, h0⟩) := by
    intro h
    exact (Nat.not_even_iff_odd.mpr hs') ((Form.colour_eq_iff_even hp.1 hp.2.1 hc h0 s').mp h)
  revert hne hodd
  generalize c k = x
  generalize c (p s') = y
  generalize c (p ⟨0, h0⟩) = z
  revert x y z
  decide

/-- Consecutive path nodes are adjacent. -/
theorem adj_of_succ {n : ℕ} {p : Fin n → B} (hp : IsLabel3Path M p) (a b : Fin n) (hab : (a : ℕ) + 1 = b) :
    (coxeterGraph M).Adj (p a) (p b) := by
  rw [Glue.coxeterGraph_adj_iff]
  refine ⟨fun h => ?_, by rw [hp.2.1 a b hab]; decide⟩
  have := congrArg Fin.val (hp.1 h)
  omega

theorem ncl_a (hbr : BranchFacts M) (hend : EndFacts M) {q : ℕ} (hq : 1 ≤ q) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) :
    ∀ s : Fin (2 * q + 2), Odd (s : ℕ) → ∀ k ∈ ncN M p, (coxeterGraph M).Adj (p s) k →
      M (p s) k = 3 ∨
        (M (p s) k = 4 ∧ (s : ℕ) = 2 * q + 1 ∧
          ∀ k' ∈ ncN M p, (coxeterGraph M).Adj (p s) k' → k' = k) := by
  intro s hs k hk hadj
  have hnotin : ∀ t : Fin (2 * q + 2), p t ≠ k := fun t h => hk.1 ⟨t, h⟩
  rcases Nat.lt_or_ge (s : ℕ) (2 * q + 1) with hlt | hge
  · left
    obtain ⟨m, hm⟩ := hs
    have hsa : (coxeterGraph M).Adj (p s) (p ⟨(s : ℕ) - 1, by omega⟩) :=
      (adj_of_succ hp _ s (by simp only; omega)).symm
    have hsb : (coxeterGraph M).Adj (p s) (p ⟨(s : ℕ) + 1, by omega⟩) := adj_of_succ hp s _ rfl
    have hab : p ⟨(s : ℕ) - 1, by omega⟩ ≠ p ⟨(s : ℕ) + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hp.1 h)
      simp only at this
      omega
    exact hbr _ _ _ k hsa hsb hadj hab (hnotin _) (hnotin _)
  · have hse : (s : ℕ) = 2 * q + 1 := by have := s.isLt; omega
    obtain ⟨h0, h4⟩ := hend (2 * q + 2) (by omega) p hp.1 hp.2.1 k hk.1 s (by omega)
    have hadj' := Glue.coxeterGraph_adj_iff.mp hadj
    have h1 : M (p s) k ≠ 1 := M.off_diagonal _ _ hadj'.1
    have hcases : M (p s) k = 3 ∨ M (p s) k = 4 := by have := hadj'.2; omega
    rcases hcases with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, hse, fun k' hk' hadjk' => ?_⟩
      by_contra hne
      have hsa : (coxeterGraph M).Adj (p s) (p ⟨2 * q, by omega⟩) :=
        (adj_of_succ hp _ s (by simp only; omega)).symm
      have := hbr _ _ _ k hsa hadjk' hadj (fun h => hk'.1 ⟨_, h⟩) (hnotin _) hne
      omega

theorem ncl_attach_odd (hbip : ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2) {n : ℕ}
    (p : Fin n → B) (hp : IsLabel3Path M p) :
    ∀ k ∈ ncN M p, ∀ s : Fin n, (coxeterGraph M).Adj (p s) k → Odd (s : ℕ) := by
  obtain ⟨c, hc⟩ := hbip
  intro k hk s hadj
  have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have hck := colour_of_mem_ncN hp hc h0 hk
  rw [← Nat.not_even_iff_odd]
  intro hev
  have hcs := (Form.colour_eq_iff_even hp.1 hp.2.1 hc h0 s).mpr hev
  have hadj' := Glue.coxeterGraph_adj_iff.mp hadj
  exact hadj'.2 (hc _ _ hadj'.1 (hcs.trans hck.symm))

/-- two nodes of `N' = ncN M p` are never
adjacent. -/
theorem ncl_indep (hbip : ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2) {n : ℕ}
    (p : Fin n → B) (hp : IsLabel3Path M p) :
    ∀ k ∈ ncN M p, ∀ k' ∈ ncN M p, ¬ (coxeterGraph M).Adj k k' := by
  obtain ⟨c, hc⟩ := hbip
  intro k hk k' hk' hadj
  have h0 : 0 < n := by
    obtain ⟨-, _, ⟨s', -, -⟩, -⟩ := hk
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) s'.isLt
  have h1 := colour_of_mem_ncN hp hc h0 hk
  have h2 := colour_of_mem_ncN hp hc h0 hk'
  have hadj' := Glue.coxeterGraph_adj_iff.mp hadj
  exact hadj'.2 (hc _ _ hadj'.1 (h1.trans h2.symm))

theorem ncl_c (hbr : BranchFacts M) (hend : EndFacts M)
    (hbip : ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2) {q : ℕ} (hq : 1 ≤ q)
    (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) :
    ∀ i ∈ Set.range p ∪ ncN M p, ∀ j ∈ Set.range p ∪ ncN M p, (coxeterGraph M).Adj i j →
      M i j = 3 ∨ M i j = 4 := by
  have hA := ncl_a hbr hend hq p hp
  have hO := ncl_attach_odd hbip p hp
  have hI := ncl_indep hbip p hp
  have hPP : ∀ s t : Fin (2 * q + 2), (coxeterGraph M).Adj (p s) (p t) → M (p s) (p t) = 3 := by
    intro s t hadj
    have hadj' := Glue.coxeterGraph_adj_iff.mp hadj
    have hst : s ≠ t := fun h => hadj'.1 (by rw [h])
    by_cases h1 : (s : ℕ) + 1 = t
    · exact hp.2.1 s t h1
    by_cases h2 : (t : ℕ) + 1 = s
    · rw [M.symmetric]; exact hp.2.1 t s h2
    exact absurd (hp.2.2 s t hst h1 h2) hadj'.2
  rintro i (⟨s, rfl⟩ | hi) j (⟨t, rfl⟩ | hj) hadj
  · exact Or.inl (hPP s t hadj)
  · exact (hA s (hO j hj s hadj) j hj hadj).imp id (fun h => h.1)
  · rw [M.symmetric]
    exact (hA t (hO i hi t hadj.symm) i hi hadj.symm).imp id (fun h => h.1)
  · exact absurd hadj (hI i hi j hj)

end F17.Ncl
