/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Main
public import Library.Base064.Euler

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- no named hypothesis. -/
theorem euler_compat (Q : CoxFactor) (a b : Q.B →₀ ℝ) (ha : a ∈ F16.aPos Q.cs) (hb : b ∈ F16.aPos Q.cs)
    (hapos : ∀ i, 0 ≤ a i) (hbpos : ∀ i, 0 ≤ b i) (hab : a ≠ b) :
    ({a, b} : Finset (Q.B →₀ ℝ)) ∈ F16.gammaC Q.chi ↔
      0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.xv Q.chi a) b ∧
        0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.xv Q.chi b) a := by
  exact F64.Euler.euler_compat Q a b ha hb hapos hbpos hab

end F64
