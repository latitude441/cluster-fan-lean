/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base028.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

namespace DegC

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- An `I`-`N'` edge term of `S`: on an edge `i ~ k` of the Coxeter graph of a finite `W`, `4 cos² (π / m) ≥ 1`
(`m = M i k ≥ 3`: `m ≠ 0` by `Glue.coxeterMatrix_ne_zero`, `m ≠ 1` off the diagonal, `m ≠ 2` on an edge), and
`4 cos² (π / m) > 1` unless `m = 3` (`cos` is decreasing on `[0, π]`, `cos (π / 3) = 1 / 2`). -/
theorem edge_term [Finite W] (cs : CoxeterSystem M W) {i k : B} (hadj : (coxeterGraph M).Adj i k) :
    1 ≤ 4 * Real.cos (Real.pi / M i k) ^ 2 ∧ (M i k ≠ 3 → 1 < 4 * Real.cos (Real.pi / M i k) ^ 2) := by
  obtain ⟨hne, h2⟩ := Glue.coxeterGraph_adj_iff.mp hadj
  have h1 : M i k ≠ 1 := M.off_diagonal i k hne
  have h0 : M i k ≠ 0 := Glue.coxeterMatrix_ne_zero cs i k
  have h3 : (3 : ℝ) ≤ (M i k : ℝ) := by exact_mod_cast (show 3 ≤ M i k by omega)
  have hx0 : 0 ≤ Real.pi / M i k := div_nonneg Real.pi_pos.le (by linarith)
  have hxle : Real.pi / M i k ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
  have hcos : 1 / 2 ≤ Real.cos (Real.pi / M i k) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos]) hxle
  refine ⟨by nlinarith, fun h3' => ?_⟩
  have h4 : (4 : ℝ) ≤ (M i k : ℝ) := by exact_mod_cast (show 4 ≤ M i k by omega)
  have hxlt : Real.pi / M i k < Real.pi / 3 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hcos' : 1 / 2 < Real.cos (Real.pi / M i k) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos]) hxlt
  nlinarith

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The hypotheses of the theorem of record `deg_c` (NO label hypothesis): `S ≤ 1` iff `N'` is empty or
a single node `k` whose edges to the path have label `3`. every `I`-`N'` edge term of `S` is
`4 cos² (π / m) ≥ 1` (`m ≥ 3`; `m ≠ 0` for finite `W`: `Glue.coxeterMatrix_ne_zero`), `= 1` iff `m = 3`; every
`k ∈ N'` has exactly one neighbour on the path, at an odd place (`Glue.ncLocalA`, the forest property). -/
theorem b2S_le_one_iff [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    b2S M p ≤ 1 ↔
      (b2N M p = ∅ ∨ ∃ k, b2N M p = {k} ∧
        ∀ s : Fin (2 * q + 2), Odd (s : ℕ) → (coxeterGraph M).Adj (p s) k → M (p s) k = 3) := by
  classical
  -- the summand of `b2S`, restated under `classical` (the instances of `b2S`'s `open Classical in`)
  set t : Fin (2 * q + 2) → B → ℝ := fun s k =>
    if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
      4 * Real.cos (Real.pi / M (p s) k) ^ 2 else 0 with ht
  have hS : b2S M p = ∑ k, ∑ s, t s k := by
    unfold b2S
    exact Finset.sum_comm

  have hN := Glue.ncLocalA cs p hp c hc
  have ht0 : ∀ s k, 0 ≤ t s k := by
    intro s k
    simp only [ht]
    split_ifs
    · positivity
    · exact le_refl 0
  have htN : ∀ s k, k ∉ b2N M p → t s k = 0 := by
    intro s k hk
    simp only [ht]
    exact ite_eq_right (fun h => hk h.2.1)
  have hg0 : ∀ k, 0 ≤ ∑ s, t s k := fun k => Finset.sum_nonneg fun s _ => ht0 s k
  -- the inner sum at `k ∈ N'` is the one edge term of `k`
  have hgk : ∀ k ∈ b2N M p, ∃ s : Fin (2 * q + 2), Odd (s : ℕ) ∧ (coxeterGraph M).Adj (p s) k ∧
      ∑ s', t s' k = 4 * Real.cos (Real.pi / M (p s) k) ^ 2 := by
    intro k hk
    obtain ⟨-, s, hs, hadj, huniq⟩ := hN k hk
    refine ⟨s, hs, hadj, ?_⟩
    rw [Finset.sum_eq_single s]
    · simp only [ht]
      exact ite_eq_left ⟨hs, hk, hadj⟩
    · intro s' _ hs'
      simp only [ht]
      exact ite_eq_right (fun h => hs' (huniq s' h.2.2))
    · intro h
      exact absurd (Finset.mem_univ s) h
  have hge : ∀ k ∈ b2N M p, 1 ≤ ∑ s, t s k := by
    intro k hk
    obtain ⟨s, -, hadj, heq⟩ := hgk k hk
    rw [heq]
    exact (edge_term cs hadj).1
  constructor
  · -- (→) `S ≤ 1`: at most one `k ∈ N'`, and its edge has label `3`
    intro hS1
    rw [hS] at hS1
    by_cases hE : b2N M p = ∅
    · exact Or.inl hE
    · right
      obtain ⟨k, hk⟩ := Set.nonempty_iff_ne_empty.mpr hE
      refine ⟨k, Set.eq_singleton_iff_unique_mem.mpr ⟨hk, fun k' hk' => ?_⟩, fun s hs hadj => ?_⟩
      · by_contra hne
        have h2 : (∑ s, t s k') + (∑ s, t s k) ≤ ∑ k'', ∑ s, t s k'' :=
          Finset.add_le_sum (fun i _ => hg0 i) (Finset.mem_univ k') (Finset.mem_univ k) hne
        linarith [hge k hk, hge k' hk']
      · by_contra h3
        obtain ⟨s', -, hadj', heq⟩ := hgk k hk
        obtain ⟨-, s0, -, -, huniq⟩ := hN k hk
        have hss : s' = s := (huniq s' hadj').trans (huniq s hadj).symm
        rw [hss] at heq
        have h1 := (edge_term cs hadj).2 h3
        have h2 : ∑ s, t s k ≤ ∑ k', ∑ s, t s k' := Finset.single_le_sum (fun i _ => hg0 i) (Finset.mem_univ k)
        linarith
  · -- (←) `N' = ∅` gives `S = 0`; `N' = {k}` with label-3 edges gives `S = 4 cos² (π / 3) = 1`
    rintro (hE | ⟨k, hE, hL⟩)
    · rw [hS]
      have h0 : ∀ k, ∑ s, t s k = 0 := fun k =>
        Finset.sum_eq_zero fun s _ => htN s k (by rw [hE]; exact Set.notMem_empty k)
      simp only [h0, Finset.sum_const_zero]
      norm_num
    · rw [hS, Finset.sum_eq_single k]
      · have hk : k ∈ b2N M p := by
          rw [hE]
          exact Set.mem_singleton k
        obtain ⟨s, hs, hadj, heq⟩ := hgk k hk
        exact (heq.trans (Glue.four_cos_sq_of_eq_three (hL s hs hadj))).le
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun s _ => htN s k' (by rw [hE]; exact hk')
      · intro h
        exact absurd (Finset.mem_univ k) h

end Exports

end DegC

end F28
