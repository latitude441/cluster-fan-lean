/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L95ridge
public import Library.Steps.P4t42w
public import Library.Steps.P4djz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L95THMB

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The reflection trace is never zero: for every `Q`, both `F`, every `w`, every vertex permutation `g` that is `F ∘ w` and every
family `φ` of maps induced by `g`, the trace on the top homology of `CPF(W)` is not zero. -/
def NEVERZERO : Prop := ∀ (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q)),
  (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) → ∀ φ, LTJ.Induced Q g φ →
    LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) ≠ 0

/-- Theorem B of the earlier paper on fixed complexes and reflection traces, the part for all `W`: `g` and `φ` exist, and for each of them `(ΛΣ)(F, w) = (-1)^(p(w) + b(w)) N_F(w)`,
`b(w) ∈ {0, 1}`, `N_F(w) ≥ 1`, `N_F(w) ≡ (h + 1)^(dim ker(w² - 1)) (mod 2)`, and `(ΛΣ)(F, w)` is not zero, of sign `(-1)^(p(w) + b(w))`. -/
def THMB : Prop := ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
  (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧
  ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) →
    (∃ φ, LTJ.Induced Q g φ) ∧
    ∀ φ, LTJ.Induced Q g φ →
      LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
          LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (P4L32U.bP Q w : ℤ)) * SG3N.NF Q F w ∧
        (P4L32U.bP Q w = 0 ∨ P4L32U.bP Q w = 1) ∧
        1 ≤ SG3N.NF Q F w ∧ P4L37W.PAR Q F w ∧
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) ≠ 0 ∧
        0 < LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (P4L32U.bP Q w : ℤ)) *
          (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F))

def UNIT_L95THMB : Prop := NEVERZERO ∧ THMB

theorem neverzero : NEVERZERO := by
  intro Q F w g hg φ hφ h0
  have h := (((SG3N.unitProof_SG3N.1 Q F w).2 g hg).2 φ hφ).1.1
  have hp := L95RIDGE.unitProof_L95RIDGE.2.2 Q F w
  rw [h0, zero_mul] at h
  have hs := HXLTJAux.sg_sq (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (RHOP.bw Q w : ℤ))
  rcases mul_eq_zero.mp h.symm with h1 | h1
  · rw [h1, mul_zero] at hs; exact zero_ne_one hs
  · exact hp.ne' h1

theorem thmB : THMB := by
  intro Q F w
  obtain ⟨hex, hall⟩ := P4T42W.unitProof_P4T42W.1 Q F w
  refine ⟨hex, fun g hg => ⟨(hall g hg).1, fun φ hφ => ?_⟩⟩
  obtain ⟨hT, _, hb, _, _⟩ := (hall g hg).2 φ hφ
  have hp := L95RIDGE.unitProof_L95RIDGE.2.2 Q F w
  have hpar := P4DJZ.unitProof_P4DJZ.2.1 Q F w
  have hpos : 0 < LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (P4L32U.bP Q w : ℤ)) *
      (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F)) := by
    rw [hT, ← mul_assoc, HXLTJAux.sg_sq, one_mul]; exact hp
  refine ⟨hT, hb, ?_, hpar, fun h => ?_, hpos⟩
  · obtain ⟨m, hm⟩ := hpar
    set d := (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1))
    have he : SG3N.NF Q F w = (((d : ℤ) + 2 * m : ℤ) : ℚ) := by push_cast; linarith
    rw [he] at hp ⊢
    have h1 : 0 < (d : ℤ) + 2 * m := by exact_mod_cast hp
    exact_mod_cast h1
  · rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos

theorem unitProof_L95THMB : UNIT_L95THMB := ⟨neverzero, thmB⟩

end L95THMB
