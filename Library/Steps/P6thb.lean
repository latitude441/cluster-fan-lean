/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6tr2
public import Library.Steps.P6ju

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6THB

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- for crystallographic `Q` of rank `n ≥ 2`, `u`, and induced maps `φS`, `φR` of the vertex permutations
of `S ∘ u` and `SR ∘ u`, `tr(φS n) = (-1)^n tr(φR n)` on the reduced rational homology in degree `n - 1`. -/
def CHAR61 : Prop :=
  ∀ (Q : CoxFactor), P6V.IsCryst Q.M → 2 ≤ Fintype.card Q.B → ∀ (u : Q.G) (gS gR : Equiv.Perm (LTJ.Vt Q)),
    (∀ v, (gS v : CPFVtx Q.B) = Tmap Q.chi Refl.S u v) → (∀ v, (gR v : CPFVtx Q.B) = Tmap Q.chi Refl.SR u v) →
    ∀ φS φR, LTJ.Induced Q gS φS → LTJ.Induced Q gR φR →
      LinearMap.trace ℚ _ (φS (Fintype.card Q.B)) = LTJ.sg (Fintype.card Q.B : ℤ) * LinearMap.trace ℚ _ (φR (Fintype.card Q.B))

def UNIT_P6THB : Prop :=
  CHAR61 → ∀ (Q : CoxFactor), P6V.IsCryst Q.M → 2 ≤ Fintype.card Q.B → ∀ (u : Q.G),
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = (-1 : ℤ) ^ Fintype.card Q.B * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u)

end P6THB

theorem P6THB.unitProof_P6THB : P6THB.UNIT_P6THB := by
  intro hChar Q hCryst hRank u
  have hS := P6TR2.unitProof_P6TR2 Q .S u hRank
  have hSR := P6TR2.unitProof_P6TR2 Q .SR u hRank
  obtain ⟨gS, hgS⟩ := hS.1
  obtain ⟨gSR, hgSR⟩ := hSR.1
  obtain ⟨φS, hφS⟩ := (hS.2 gS hgS).1
  obtain ⟨φSR, hφSR⟩ := (hSR.2 gSR hgSR).1
  have hEulerS := (hS.2 gS hgS).2 φS hφS
  have hEulerSR := (hSR.2 gSR hgSR).2 φSR hφSR
  have hTrace := hChar Q hCryst hRank u gS gSR hgS hgSR φS φSR hφS hφSR
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, HXLTJAux.negpow_eq_sg,
    hEulerS, hEulerSR, hTrace]
  ac_rfl
