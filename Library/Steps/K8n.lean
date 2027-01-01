/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152
public import Library.Steps.K8
public import Library.Steps.Cc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace K8N

open F1 F16 F18 RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Theorem 14.8.** For every finite irreducible Coxeter system with a bicolouring (`Q`), `F ∈ {S, SR}` (the class `J`)
and `w ∈ W`: `K(F, w)` is pure and shellable, every facet (maximal face) `A` has `r_J(w)` atoms (`2 |A| = twoR = 2 r_J(w)`),
and `K(F, w)` is Cohen-Macaulay over `ℤ`. -/
def UNIT_K8N : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    SHL.Shellable (Kfw Q.cs Q.chi F w) ∧
    (∀ A ∈ Kfw Q.cs Q.chi F w, (∀ A' ∈ Kfw Q.cs Q.chi F w, A ⊆ A' → A' = A) →
      2 * (A.card : ℤ) = twoR Q F w) ∧
    IsCM (Kfw Q.cs Q.chi F w)

end K8N

/-- The bridge: -/
theorem K8N.corrConj_K8 (h : CC.CorrConj) : K8.CorrConj := h

open F1 F16 F18 RHOP in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem K8N.unitProof_K8N : K8N.UNIT_K8N :=
  K8.unitProof_K8 (K8N.corrConj_K8 CC.unitProof_CC)
