/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base044.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5RSR

open F16

/-- S is an involution of the almost positive roots and S R S = R^-1 there. -/
def RSR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ a ∈ aPos cs,
      Sphi χ a ∈ aPos cs ∧ Sphi χ (Sphi χ a) = a ∧ Sphi χ (Rphi χ (Sphi χ (Rphi χ a))) = a

def UNIT_P5RSR : Prop := RSR

end P5RSR

theorem P5RSR.unitProof_P5RSR : P5RSR.UNIT_P5RSR := by
  unfold P5RSR.UNIT_P5RSR P5RSR.RSR
  intro B W _ _ _ _ M cs _ χ a ha
  exact ⟨F44.Bridge.sphi_mem_aPos cs χ ha,
    F44.Bridge.sphi_sphi cs χ ha, F44.Bridge.srphi_srphi cs χ ha⟩
