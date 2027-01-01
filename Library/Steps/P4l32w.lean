/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4l32u
public import Library.Steps.P4dimb
public import Library.Steps.P4l31e
public import Library.Steps.P4sgbc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L32W

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Lemma 3.2** (odd branch components), (a) and (b), in one declaration. -/
def UNIT_P4L32W : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    (∀ C : Set (Q.B →₀ ℝ), C ∈ RHOP.oddComps Q w →
      (∃ k : ℕ, 2 ≤ k ∧ ∃ e : Fin (2 * k) ≃ C, ∀ a b : Fin (2 * k), bf Q (e a) (e b) = P4L31E.DGram (2 * k) a b) ∧
      (∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧ ∀ c ∈ C, grp Q w c = grp Q v c)) ∧
    (∀ C : Set (Q.B →₀ ℝ), IsCompS Q (RHOP.Zs Q w) C →
      (∃ k : ℕ, 2 ≤ k ∧ ∃ e : Fin (2 * k) ≃ C, ∀ a b : Fin (2 * k), bf Q (e a) (e b) = P4L31E.DGram (2 * k) a b) →
      (∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧ ∀ c ∈ C, grp Q w c = grp Q v c) →
      C ∈ RHOP.oddComps Q w) ∧
    (RHOP.bw Q w ≤ 1 ∧ (RHOP.bw Q w = 1 ↔ P4L32U.bP Q w = 1)) ∧
    (∀ F : F16.Refl,
      RHOP.corrJ Q F w = -2 * P4DIMB.epsJ Q F * (RHOP.bw Q w : ℤ) ∧
      RHOP.corrJ Q F16.Refl.S w + RHOP.corrJ Q F16.Refl.SR w = 0 ∧
      2 * RHOP.sizeJ Q F - RHOP.twoR Q F w =
        2 * ((RHOP.nonreal Q w / 2 : ℕ) : ℤ) - 2 * P4DIMB.epsJ Q F * (RHOP.bw Q w : ℤ))

end P4L32W

theorem P4L32W.unitProof_P4L32W : P4L32W.UNIT_P4L32W := by
  intro Q w
  refine ⟨?_, P4SGBC.unitProof_P4SGBC Q w, P4L32U.unitProof_P4L32U Q w, ?_⟩
  · intro C hC
    exact ⟨P4L31E.unitProof_P4L31E Q w C hC, (Classical.choose_spec hC).2⟩
  · intro F
    have h := P4DIMB.unitProof_P4DIMB Q F w
    exact ⟨h.2.1, (RHOP.unitProof_RHOP.2.1 Q w).2.1, h.2.2⟩
