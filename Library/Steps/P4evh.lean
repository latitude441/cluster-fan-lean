/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4l37f

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4EVH

open F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The even-h sentence, relative to the character formula. -/
def EVH : Prop :=
  ODDSPH.DJCHAR → ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    Even (orderOf (Q.chi.prod true * Q.chi.prod false)) →
      (∃ m : ℤ, SG3N.NF Q F w = 2 * m + 1) ∧ 1 ≤ SG3N.NF Q F w

def UNIT_P4EVH : Prop := EVH

end P4EVH

namespace HXP4EVHAux

theorem odd_and_one_le_of_parity {x : ℚ} {a d : ℕ} (ha : Odd a)
    (hp : ∃ m : ℤ, x - ((a ^ d : ℕ) : ℚ) = 2 * m) (hx : 0 ≤ x) :
    (∃ n : ℤ, x = 2 * n + 1) ∧ 1 ≤ x := by
  obtain ⟨m, hm⟩ := hp
  obtain ⟨k, hk⟩ := ha.pow (n := d)
  rw [hk] at hm
  let n : ℤ := m + k
  have hn : x = 2 * (n : ℚ) + 1 := by
    dsimp only [n]
    push_cast at hm ⊢
    linarith only [hm]
  refine ⟨⟨n, hn⟩, ?_⟩
  rw [hn] at hx ⊢
  have hi : (0 : ℤ) ≤ 2 * n + 1 := by exact_mod_cast hx
  exact_mod_cast (show (1 : ℤ) ≤ 2 * n + 1 by omega)

end HXP4EVHAux

theorem P4EVH.unitProof_P4EVH : P4EVH.UNIT_P4EVH := by
  intro hDJ Q F w hh
  exact HXP4EVHAux.odd_and_one_le_of_parity hh.add_one
    (P4L37F.unitProof_P4L37F hDJ Q F w) (SG3N.unitProof_SG3N.2 Q F w)
