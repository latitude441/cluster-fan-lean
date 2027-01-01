/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace K8

open F1 F16 F18 RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the part used: `corr_J(w)` depends only on the conjugacy class of `w`. -/
def CorrConj : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (t w : Q.G), corrJ Q F (t * w * t⁻¹) = corrJ Q F w

/-- **Theorem 14.8.** For every finite irreducible Coxeter system with a bicolouring (`Q`), `F ∈ {S, SR}` (the class `J`)
and `w ∈ W`: `K(F, w)` is pure and shellable, every facet (maximal face) `A` has `r_J(w)` atoms (`2 |A| = twoR = 2 r_J(w)`),
and `K(F, w)` is Cohen-Macaulay over `ℤ`. -/
def UNIT_K8 : Prop :=
  CorrConj →
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    SHL.Shellable (Kfw Q.cs Q.chi F w) ∧
    (∀ A ∈ Kfw Q.cs Q.chi F w, (∀ A' ∈ Kfw Q.cs Q.chi F w, A ⊆ A' → A' = A) →
      2 * (A.card : ℤ) = twoR Q F w) ∧
    IsCM (Kfw Q.cs Q.chi F w)

end K8

namespace K8Aux

open F1 F16 F18 RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem two_dim (hc : K8.CorrConj) (Q : CoxFactor) (F : F16.Refl) (w : Q.G) :
    2 * (dim (Kfw Q.cs Q.chi F w) + 1) = twoR Q F w := by
  obtain ⟨⟨t, L, hL⟩, hE⟩ := COR152.unitProof_C152.2.2.2.2 Q w
  rw [hE F t L hL, hc Q F t w, COR152.unitProof_C152.2.2.1 Q F w]

end K8Aux

open F1 F16 F18 RHOP in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem K8.unitProof_K8 : K8.UNIT_K8 := by
  intro hc Q F w
  have hS := (SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w)
  have hCM := SHFIN.unitProof_SHFIN.2 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  refine ⟨hS, ?_, hCM⟩
  intro A hA hmax
  obtain ⟨N, Fc, hpos, hmem, hcard, -⟩ := hS
  obtain ⟨i, hi, hAi⟩ := (hmem A).1 hA
  have hFi : Fc i ∈ Kfw Q.cs Q.chi F w := (hmem (Fc i)).2 ⟨i, hi, subset_rfl⟩
  have hEq : Fc i = A := hmax (Fc i) hFi hAi
  rw [← K8Aux.two_dim hc Q F w, ← hEq, hcard i hi]
