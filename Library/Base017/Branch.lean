/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base017.Form

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F17.Branch

open Real

variable {B : Type*} {M : CoxeterMatrix B}

theorem ncLocal_branch' (hPD : PosDef M) {z u₁ u₂ k : B} (hzu₁ : (coxeterGraph M).Adj z u₁)
    (hzu₂ : (coxeterGraph M).Adj z u₂) (hzk : (coxeterGraph M).Adj z k) (hu₁₂ : u₁ ≠ u₂)
    (hu₁k : u₁ ≠ k) (hu₂k : u₂ ≠ k) : M z k = 3 := by
  classical
  obtain ⟨hzu₁ne, hzu₁2⟩ := Glue.coxeterGraph_adj_iff.mp hzu₁
  obtain ⟨hzu₂ne, hzu₂2⟩ := Glue.coxeterGraph_adj_iff.mp hzu₂
  obtain ⟨hzkne, hzk2⟩ := Glue.coxeterGraph_adj_iff.mp hzk
  have hzk1 : M z k ≠ 1 := M.off_diagonal z k hzkne
  by_contra hne3
  -- `m := M z k` is `0` (read as `∞`) or at least `4`
  have hm : M z k = 0 ∨ 4 ≤ M z k := by omega
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = cos (π / M z k) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact Form.cos_nonneg_of_ne_one hzk1
  have hc2 : 1 ≤ 2 * c ^ 2 := by rw [hc]; exact Form.one_le_two_mul_cos_sq hm
  -- the library's test vector `v = 2 α_z + α_u₁ + α_u₂ + 2 c α_k`
  obtain ⟨v, hv⟩ : ∃ v : B →₀ ℝ, v = (2 : ℝ) • simpleRoot z + (1 : ℝ) • simpleRoot u₁ +
      (1 : ℝ) • simpleRoot u₂ + (2 * c) • simpleRoot k := ⟨_, rfl⟩
  -- `B(v, v) ≤ 6 + 4 c² - 2 - 2 - 8 c² = 2 - 4 c² ≤ 0`
  have hB : CoxeterMatrix.geometricForm M v v ≤ 0 := by
    rw [hv]
    simp only [map_add, LinearMap.add_apply, Form.geometricForm_smul_smul]
    rw [M.symmetric u₁ z, M.symmetric u₂ z, M.symmetric k z, M.symmetric u₂ u₁, M.symmetric k u₁,
      M.symmetric k u₂, Glue.gram_diag z, Glue.gram_diag u₁, Glue.gram_diag u₂, Glue.gram_diag k, ← hc]
    have e1 : -cos (π / M z u₁) ≤ -1 / 2 := Glue.gram_le_neg_half hzu₁ne hzu₁2
    have e2 : -cos (π / M z u₂) ≤ -1 / 2 := Glue.gram_le_neg_half hzu₂ne hzu₂2
    have f1 : 0 ≤ cos (π / M u₁ u₂) := Form.cos_nonneg_of_ne_one (M.off_diagonal _ _ hu₁₂)
    have f2 : 0 ≤ c * cos (π / M u₁ k) :=
      mul_nonneg hc0 (Form.cos_nonneg_of_ne_one (M.off_diagonal _ _ hu₁k))
    have f3 : 0 ≤ c * cos (π / M u₂ k) :=
      mul_nonneg hc0 (Form.cos_nonneg_of_ne_one (M.off_diagonal _ _ hu₂k))
    linarith
  -- `v ≠ 0`: its coefficient at `z` is `2`
  have hv0 : v ≠ 0 := by
    intro h0
    have h' := congrArg (fun w : B →₀ ℝ => w z) h0
    rw [hv] at h'
    simp [simpleRoot, hzu₁ne, hzu₂ne, hzkne] at h'
  exact absurd (hPD v hv0) (not_lt.mpr hB)

end F17.Branch
