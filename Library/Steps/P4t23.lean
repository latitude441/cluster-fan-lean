/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg1
public import Library.Steps.P4c32w
public import Library.Steps.P4c33z

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4T23

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The two displays of Theorem 2.3: `dim K(F, w) = |J| - 1 - p(w) - corr_J(w)/2 = |J| - 1 - (l_T(w^2) + corr_J(w))/2`
(doubled; `p(w)` is half the number of non-real eigenvalues) and `dim K(S, w) + dim K(S R, w) = dim ker(w^2 - 1) - 2`. -/
def DISPLAYS : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    2 * (dim (Kfw Q.cs Q.chi F w) + 1) = 2 * sizeJ Q F - 2 * ((nonreal Q w / 2 : ℕ) : ℤ) - corrJ Q F w ∧
    2 * (dim (Kfw Q.cs Q.chi F w) + 1) = 2 * sizeJ Q F - (PRINTBR.reflLen Q.cs (w * w) : ℤ) - corrJ Q F w ∧
    dim (Kfw Q.cs Q.chi Refl.S w) + dim (Kfw Q.cs Q.chi Refl.SR w) =
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) - 2

/-- **Theorem 2.3 of the earlier paper on fixed complexes and reflection traces (Theorem A)**, as ONE statement: -/
def THM_A : Prop :=
  DISPLAYS ∧ SG1.UNIT_SG1 ∧ COR152.C152_A ∧ COR152.C152_B ∧ COR152.C152_C ∧
    P4C33Z.CHAIN ∧ P4C33Z.ZROOTS ∧ COR153.C153_C

end P4T23

namespace HXP4T23Aux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem displays : P4T23.DISPLAYS := by
  intro Q F w
  have h1 := HXP4C32WAux.dimW Q F w
  have h2 := (COR152.unitProof_C152.2.1 Q w).2.2.2
  have h3 := (HXP4C33ZAux.chain Q w).2.2.2
  exact ⟨by rw [h1, h2], h1, h3⟩

end HXP4T23Aux

theorem P4T23.unitProof_P4T23 : P4T23.THM_A :=
  ⟨HXP4T23Aux.displays, SG1.unitProof_SG1, COR152.unitProof_C152.1, COR152.unitProof_C152.2.1,
    COR152.unitProof_C152.2.2.1, HXP4C33ZAux.chain, HXP4C33ZAux.zroots, COR153.unitProof_C153.2.2⟩
