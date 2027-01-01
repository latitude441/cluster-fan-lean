/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4c33z

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5C511D

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP Classical

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `d`: the dimension of `ker (w - 1)` if `w` has no eigenvalue `-1`, and of `ker (w + 1)` otherwise. -/
noncomputable def dd (Q : CoxFactor) (w : Q.G) : ℤ :=
  if Module.End.HasEigenvalue (grp Q w) (-1) then fixN Q w else fixP Q w

/-- **Corollary 5.11 of the earlier paper on fixed complexes and folded associahedra, the dimension clause**, with no condition on `N_F(w)`: `r_J(w) + r_J'(w) = d`. -/
def UNIT_P5C511D : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    (¬ Module.End.HasEigenvalue (grp Q w) (-1) ∨ ¬ Module.End.HasEigenvalue (grp Q w) 1) →
      (dim (Kfw Q.cs Q.chi Refl.S w) + 1) + (dim (Kfw Q.cs Q.chi Refl.SR w) + 1) = dd Q w ∧
      twoR Q Refl.S w + twoR Q Refl.SR w = 2 * dd Q w

end P5C511D

theorem P5C511D.unitProof_P5C511D : P5C511D.UNIT_P5C511D := by
  classical
  intro Q w h
  have kernel_eq_bot (μ : ℝ) (hμ : ¬ Module.End.HasEigenvalue (HXRF.grp Q w) μ) :
      LinearMap.ker (HXRF.grp Q w - μ • LinearMap.id) = ⊥ := by
    by_contra hker
    apply hμ
    rwa [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, Module.End.one_eq_id]
  have finrank_eq_zero {p : Submodule ℝ (Q.B →₀ ℝ)} (hp : p = ⊥) :
      Module.finrank ℝ p = 0 := by
    subst p
    exact finrank_bot _ _
  have hd : P5C511D.dd Q w = RHOP.fixP Q w + RHOP.fixN Q w := by
    by_cases hNeg : Module.End.HasEigenvalue (HXRF.grp Q w) (-1)
    · have hPos := h.neg_resolve_left hNeg
      have hker : LinearMap.ker (HXRF.grp Q w - LinearMap.id) = ⊥ := by
        simpa only [one_smul] using kernel_eq_bot 1 hPos
      simp [P5C511D.dd, hNeg, RHOP.fixP, finrank_eq_zero hker]
    · have hker : LinearMap.ker (HXRF.grp Q w + LinearMap.id) = ⊥ := by
        refine LinearMap.ker_eq_bot'.mpr ?_
        intro x hx
        change HXRF.grp Q w x + x = 0 at hx
        by_contra hx0
        have hxEigen : HXRF.grp Q w x = (-1 : ℝ) • x :=
          (eq_neg_of_add_eq_zero_left hx).trans (neg_one_smul ℝ x).symm
        have hxVector : Module.End.HasEigenvector (HXRF.grp Q w) (-1) x :=
          ⟨Module.End.mem_eigenspace_iff.mpr hxEigen, hx0⟩
        exact hNeg (Module.End.hasEigenvalue_of_hasEigenvector hxVector)
      simp [P5C511D.dd, hNeg, RHOP.fixN, finrank_eq_zero hker]
  obtain ⟨hRanks, hFix, _, hDim⟩ := P4C33Z.unitProof_P4C33Z.2.1 Q w
  constructor
  · linarith only [hd, hFix, hDim]
  · simpa only [hd] using hRanks
