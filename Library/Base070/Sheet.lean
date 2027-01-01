/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Basic
public import Library.Base070.Ncp
public import Library.Base044.Main
public import Library.Base059.BaseApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70.Sheet

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ(c_b) α_j = -α_j` when `j` has colour `b` (same-colour simple roots are orthogonal). -/
private theorem prod_simpleRoot_same [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (j : B)
    (hj : χ.colour j = b) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (F16.simpleRoot j) = -F16.simpleRoot j := by
  classical
  rw [F44.Bridge.prod_apply, Finset.sum_eq_single j]
  · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro i hi hij
    rw [F70.Ncp.form_simpleRoot_eq_zero_of_commute cs hij
      (χ.comm i j ((Finset.mem_filter.mp hi).2.trans hj.symm)), mul_zero, zero_smul]
  · intro hj'
    exact (hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).elim

/-- `B(α_j, Σ_{i ∈ S} a_i ω_i) = a_j` or `0` by `j ∈ S`. -/
private theorem form_sum_fundWt [DecidableEq B] {ω : B → B →₀ ℝ} (hω : F59.IsFundWt M ω) (a : B →₀ ℝ)
    (S : Finset B) (j : B) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (S.sum fun i => a i • ω i) =
      if j ∈ S then a j else 0 := by
  rw [map_sum]
  simp_rw [map_smul, hω _ j, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq S j (fun i => a i)

theorem nf0 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : F59.IsFundWt M ω) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) =
      (1 / 2 : ℝ) • ((Finset.univ.filter fun i => χ.colour i = true).sum (fun i => a i • ω i) -
        (Finset.univ.filter fun i => χ.colour i = false).sum (fun i => a i • ω i)) := by
  apply F59.BaseApi.eq_of_form_simpleRoot cs
  intro j
  have hc : (χ.prod false)⁻¹ = χ.prod false :=
    inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ false)
  rw [F59.BaseApi.bh_form_sigma_right, hc, map_smul, map_sub, form_sum_fundWt hω, form_sum_fundWt hω,
    smul_eq_mul]
  cases h : χ.colour j with
  | false =>
    rw [prod_simpleRoot_same cs χ false j h, map_neg, LinearMap.neg_apply, (F44.form_xv cs χ a).1 j h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Bool.false_eq_true, ↓reduceIte]
    ring
  | true =>
    rw [(F44.form_xv cs χ a).2 j h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Bool.true_eq_false, ↓reduceIte]
    ring

end F70.Sheet
