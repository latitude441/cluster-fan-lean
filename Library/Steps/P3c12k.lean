/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3C12K

open F1 F16 F18 HXRF RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The last sentence of Proposition 1.2: for every finite irreducible Coxeter system, both reflections F and every w, dim K(F, w) = |J| - 1 - m with 2 m = l_T(w^2) + corr_J(w). -/
def UNIT_P3C12K : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    ∃ m : ℤ, 2 * m = (PRINTBR.reflLen Q.cs (w * w) : ℤ) + corrJ Q F w ∧
      dim (Kfw Q.cs Q.chi F w) = sizeJ Q F - 1 - m

end P3C12K

theorem P3C12K.unitProof_P3C12K : P3C12K.UNIT_P3C12K := by
  intro Q F w
  have corollary := COR152.unitProof_C152
  unfold COR152.UNIT_C152 at corollary
  have normalFormFormula : COR152.C152_E := corollary.2.2.2.2
  unfold COR152.C152_E at normalFormFormula
  obtain ⟨⟨t, L, hNormal⟩, hFormula⟩ := normalFormFormula Q w
  have corrConj : CC.CorrConj := CC.unitProof_CC
  unfold CC.CorrConj at corrConj
  have hDimension := hFormula F t L hNormal
  rw [corrConj Q F t w] at hDimension
  have existsHalf {dimension size length correction : ℤ}
      (h : 2 * (dimension + 1) = 2 * size - length - correction) :
      ∃ m : ℤ, 2 * m = length + correction ∧ dimension = size - 1 - m :=
    ⟨size - 1 - dimension, by omega, by omega⟩
  exact existsHalf hDimension
