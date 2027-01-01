/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Lv1b
public import Library.Steps.L89leafx

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L89DCMX

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- for every finite
irreducible bicoloured factor `Q`, both reflection choices `F` and every `w`, if `K(F, w)` has a vertex, then `K(F, w)` and the
link of each of its faces are doubly Cohen-Macaulay over `ℤ` and over every field. -/
def L89DCM : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    (∃ v, {v} ∈ Kfw Q.cs Q.chi F w) →
      (P1C75RH.IsDCM (Kfw Q.cs Q.chi F w) ∧ ∀ (k : Type) [Field k], P1C75RH.IsDCMK k (Kfw Q.cs Q.chi F w)) ∧
      ∀ σ ∈ Kfw Q.cs Q.chi F w,
        P1C75RH.IsDCM (link (Kfw Q.cs Q.chi F w) σ) ∧
        ∀ (k : Type) [Field k], P1C75RH.IsDCMK k (link (Kfw Q.cs Q.chi F w) σ)

end L89DCMX

theorem L89DCMX.unitProof_L89DCMX : L89DCMX.L89DCM := by
  intro Q F w hvertex
  exact LV1B.unitProof_LV1B Q F w hvertex (FreeFrames.e1 Q F w)
