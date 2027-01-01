/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sg3n
public import Library.Steps.P4l32w
public import Library.Steps.P4t61s

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4T42W

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_P4T42W : Prop :=
  (∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) →
      (∃ φ, LTJ.Induced Q g φ) ∧
      ∀ φ, LTJ.Induced Q g φ →
        (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
            LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (P4L32U.bP Q w : ℤ)) * SG3N.NF Q F w) ∧
        0 ≤ SG3N.NF Q F w ∧
        (P4L32U.bP Q w = 0 ∨ P4L32U.bP Q w = 1) ∧
        0 ≤ LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (P4L32U.bP Q w : ℤ)) *
          (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F)) ∧
        ((∀ b : Q.B, ¬ DIMC.Br Q b) →
          P4L32U.bP Q w = 0 ∧
          LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (P4L32U.bP Q w : ℤ)) = LTJ.sg ((RHOP.nonreal Q w / 2 : ℕ) : ℤ))) ∧
  (∀ (Q : CoxFactor) (w : Q.G) (g g' : Equiv.Perm (LTJ.Vt Q)),
    (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi Refl.S w v) → (∀ v, (g' v : CPFVtx Q.B) = Tmap Q.chi Refl.SR w v) →
    ∀ φ φ', LTJ.Induced Q g φ → LTJ.Induced Q g' φ' →
      0 ≤ (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q Refl.S)) *
        (LinearMap.trace ℚ _ (φ' (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q Refl.SR)))

end P4T42W

theorem P4T42W.unitProof_P4T42W : P4T42W.UNIT_P4T42W := by
  have hSign := SG3N.unitProof_SG3N
  have hSides := P4T61S.unitProof_P4T61S
  refine ⟨?_, hSides.2.2⟩
  intro Q F w
  have hIndicator : P4L32U.bP Q w = 0 ∨ P4L32U.bP Q w = 1 := by
    unfold P4L32U.bP
    split <;> simp
  obtain ⟨hBound, hOne⟩ := (P4L32W.unitProof_P4L32W Q w).2.2.1
  have hCount : RHOP.bw Q w = P4L32U.bP Q w := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hBound with hCountZero | hCountOne
    · rcases hIndicator with hIndicatorZero | hIndicatorOne
      · exact hCountZero.trans hIndicatorZero.symm
      · have hImpossible : (0 : ℕ) = 1 := hCountZero.symm.trans (hOne.mpr hIndicatorOne)
        cases hImpossible
    · exact hCountOne.trans (hOne.mp hCountOne).symm
  have hMaps := hSides.1 Q F w
  refine ⟨hMaps.1, ?_⟩
  intro g hg
  refine ⟨hMaps.2 g hg, ?_⟩
  intro φ hφ
  have hTrace := (((hSign.1 Q F w).2 g hg).2 φ hφ).1.1
  rw [hCount] at hTrace
  have hNF := hSign.2 Q F w
  refine ⟨hTrace, hNF, hIndicator, ?_, ?_⟩
  · rw [hTrace, ← mul_assoc, HXLTJAux.sg_sq, one_mul]
    exact hNF
  · intro hNoBranch
    have hZero := (SG1.unitProof_SG1 Q F w).2.2.2 hNoBranch
    rw [hCount] at hZero
    exact ⟨hZero, by rw [hZero, Nat.cast_zero, add_zero]⟩
