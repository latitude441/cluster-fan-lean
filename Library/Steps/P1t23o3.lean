/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.P1t23o1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T23O3

/-- the vectors of a face are independent. -/
def UNIT_P1T23O3 : Prop := P1T23S.OBL3

end P1T23O3

namespace HXP1T23O3Aux

end HXP1T23O3Aux

theorem P1T23O3.unitProof_P1T23O3 : P1T23O3.UNIT_P1T23O3 := by
  intro B W _ _ M _ _ cs χ f hf
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    (LinearMap.id - ρ (χ.prod true * χ.prod false)).comp (ρ (χ.prod false))
  have recover (a : B →₀ ℝ) : L (TWU.lamV χ a) = a := by
    simp only [L, ρ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LD1Aux.lam_eq_cw_xv cs χ, LD1Aux.colour_twice cs χ, F39.SxSign.xv_spec cs χ]
  apply LinearIndependent.of_comp L
  simpa only [Function.comp_def, recover] using HXRF.U22tAux.basis3Roots cs χ f hf
