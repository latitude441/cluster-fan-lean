/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4sgbc
public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L32U

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- The printed `b(w)` (Section 2): `1` if `Z(w)` has a component of type `D_(2k)`, `k ≥ 2`, on which `w` acts as an element of its
reflection group, `0` otherwise. -/
noncomputable def bP (Q : CoxFactor) (w : Q.G) : ℕ :=
  if ∃ C : Set (Q.B →₀ ℝ), IsCompS Q (RHOP.Zs Q w) C ∧
      (∃ k : ℕ, 2 ≤ k ∧ ∃ e : Fin (2 * k) ≃ C, ∀ a b : Fin (2 * k), bf Q (e a) (e b) = P4L31E.DGram (2 * k) a b) ∧
      (∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧ ∀ c ∈ C, grp Q w c = grp Q v c)
  then 1 else 0

/-- Lemma 3.2 (a), last sentence: at most one odd branch component, and one exactly when `b(w) = 1`. -/
def UNIT_P4L32U : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), RHOP.bw Q w ≤ 1 ∧ (RHOP.bw Q w = 1 ↔ bP Q w = 1)

end P4L32U

theorem P4L32U.unitProof_P4L32U : P4L32U.UNIT_P4L32U := by
  intro Q w
  rcases HXRHOPAux.bw_cases Q w with ⟨hCount, hNoOdd⟩ | ⟨hCount, C, b, hOdd⟩
  · have hBit : P4L32U.bP Q w = 0 := by
      unfold P4L32U.bP
      apply ite_eq_right
      rintro ⟨C, hComp, hGram, hAction⟩
      obtain ⟨b, hOdd⟩ := P4SGBC.unitProof_P4SGBC Q w C hComp hGram hAction
      exact hNoOdd ⟨C, b, hOdd⟩
    simp [hCount, hBit]
  · have hMem : C ∈ RHOP.oddComps Q w := ⟨b, hOdd⟩
    have hBit : P4L32U.bP Q w = 1 := by
      unfold P4L32U.bP
      apply ite_eq_left
      exact ⟨C, hOdd.1.1, P4L31E.unitProof_P4L31E Q w C hMem, hOdd.2⟩
    simp [hCount, hBit]
