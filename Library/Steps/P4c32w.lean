/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ltj
public import Library.Steps.C152
public import Library.Steps.Cc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4C32W

open F1 F16 F18 HXRF RHOP

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The dimension display of Corollary 3.2 at every `w`, `corr_J` read at `w`:
`2 (dim K(F, w) + 1) = 2|J| - l_T(w^2) - corr_J(w)`. -/
def DIMW : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    2 * (dim (Kfw Q.cs Q.chi F w) + 1) = 2 * sizeJ Q F - (PRINTBR.reflLen Q.cs (w * w) : ℤ) - corrJ Q F w

/-- **Corollary 3.2 of the earlier paper on fixed complexes and reflection traces** (Reflection length), whole: (A) the direct sum, (B) `l_T(w^2) = 2 p(w)`,
(C) the display for `r_J(w)` (`twoR = 2 r_J`), and the display for `dim K(F, w)`, each for every `w`. -/
def UNIT_P4C32W : Prop := COR152.C152_A ∧ COR152.C152_B ∧ COR152.C152_C ∧ DIMW

end P4C32W

namespace HXP4C32WAux

/-- The dimension display with the correction read at `w`: -/
theorem dimW : P4C32W.DIMW := by
  intro Q F w
  obtain ⟨⟨t, L, hL⟩, hdim⟩ := COR152.unitProof_C152.2.2.2.2 Q w
  simpa only [CC.unitProof_CC Q F t w] using hdim F t L hL

end HXP4C32WAux

theorem P4C32W.unitProof_P4C32W : P4C32W.UNIT_P4C32W :=
  ⟨COR152.unitProof_C152.1, COR152.unitProof_C152.2.1, COR152.unitProof_C152.2.2.1, HXP4C32WAux.dimW⟩
