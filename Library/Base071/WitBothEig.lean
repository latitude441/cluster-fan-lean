/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base071.Basic
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

namespace WitBothEig

/-- The bond `m₀₁ = 3` of `A₂` (Mathlib's `CoxeterMatrix.A 2`, index type `Fin 2`). -/
private theorem A2_zero_one : (CoxeterMatrix.A 2) 0 1 = 3 := by
  decide

/-- `B(α₀, α₀ + 2 α₁) = 1 + 2 (-cos (π / 3)) = 0` on `A₂`. -/
private theorem form_fix :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 2) (F16.simpleRoot 0)
      (F16.simpleRoot 0 + (2 : ℝ) • F16.simpleRoot 1) = 0 := by
  rw [map_add, map_smul, F16.Glue.geometricForm_simpleRoot_self,
    F16.Glue.geometricForm_simpleRoot_simpleRoot, A2_zero_one, smul_eq_mul, Nat.cast_ofNat,
    Real.cos_pi_div_three]
  norm_num

/-- `α₀ + 2 α₁ ≠ 0` (its coefficient at `0` is `1`). -/
private theorem fix_ne_zero : F16.simpleRoot (0 : Fin 2) + (2 : ℝ) • F16.simpleRoot 1 ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp [F16.simpleRoot] at h0

/-- `BothEig` holds at the simple reflection `s₀` of `A₂`. -/
theorem wit_bothEig_A2 :
    BothEig (CoxeterMatrix.A 2).toCoxeterSystem ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) := by
  refine ⟨⟨F16.simpleRoot 0 + (2 : ℝ) • F16.simpleRoot 1, fix_ne_zero, ?_⟩,
    ⟨F16.simpleRoot 0, F16.Glue.simpleRoot_ne_zero 0, ?_⟩⟩
  · rw [F16.Glue.geometricRepresentation_simple_apply, form_fix, mul_zero, zero_smul, sub_zero]
  · exact F16.Glue.geometricRepresentation_simple_simpleRoot _ 0

end WitBothEig

end F71
