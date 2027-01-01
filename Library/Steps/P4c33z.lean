/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ltj
public import Library.Steps.C152
public import Library.Steps.C153
public import Library.Steps.P4l41a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4C33Z

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The links of the chain: `2 r_J + 2 r_J' = 2 (dim Fix(w) + dim Fix(-w))`, `dim Fix(w) + dim Fix(-w) = dim ker(w^2 - 1)`,
`dim ker(w^2 - 1) = n - l_T(w^2)`, and `dim K(S, w) + dim K(S R, w) = dim ker(w^2 - 1) - 2`. -/
def CHAIN : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    twoR Q Refl.S w + twoR Q Refl.SR w = 2 * (fixP Q w + fixN Q w) ∧
    fixP Q w + fixN Q w =
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) ∧
    (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) =
      (Fintype.card Q.B : ℤ) - (PRINTBR.reflLen Q.cs (w * w) : ℤ) ∧
    dim (Kfw Q.cs Q.chi Refl.S w) + dim (Kfw Q.cs Q.chi Refl.SR w) =
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) - 2

/-- `Z(w)`, the set of roots orthogonal to `Fix(w)` and `Fix(-w)`, is empty when `w^2 = 1`. -/
def ZROOTS : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), w * w = 1 → RP Q {x | grp Q w x = x ∨ grp Q w x = -x} = ∅

/-- **Corollary 3.3 of the earlier paper on fixed complexes and reflection traces**, whole: -/
def UNIT_P4C33Z : Prop := COR153.UNIT_C153 ∧ CHAIN ∧ ZROOTS

end P4C33Z

namespace HXP4C33ZAux

open F1 F16 F18 RHOP

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem fixSum_eq_card_sub_reflLen (Q : CoxFactor) (w : Q.G) :
    fixP Q w + fixN Q w = (Fintype.card Q.B : ℤ) - (PRINTBR.reflLen Q.cs (w * w) : ℤ) := by
  linarith only [(COR152.unitProof_C152.2.1 Q w).1]

theorem ker_finrank_eq_card_sub_reflLen (Q : CoxFactor) (w : Q.G) :
    (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) =
      (Fintype.card Q.B : ℤ) - (PRINTBR.reflLen Q.cs (w * w) : ℤ) :=
  (COR152Aux.fixsum Q w).symm.trans (fixSum_eq_card_sub_reflLen Q w)

theorem chain : P4C33Z.CHAIN := by
  intro Q w
  refine ⟨?_, COR152Aux.fixsum Q w, ker_finrank_eq_card_sub_reflLen Q w, ?_⟩
  · rw [fixSum_eq_card_sub_reflLen Q w]
    exact COR153.unitProof_C153.1 Q w
  · rw [ker_finrank_eq_card_sub_reflLen Q w]
    exact COR153.unitProof_C153.2.1 Q w

theorem zroots : P4C33Z.ZROOTS := fun Q w h => (P4L41A.unitProof_P4L41A Q w).2.2.2.2.2 h

end HXP4C33ZAux

theorem P4C33Z.unitProof_P4C33Z : P4C33Z.UNIT_P4C33Z :=
  ⟨COR153.unitProof_C153, HXP4C33ZAux.chain, HXP4C33ZAux.zroots⟩
