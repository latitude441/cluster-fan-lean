/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sg5f
public import Library.Steps.Sg5sf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4SG5W

/-- Proposition 4.2 of the fourth paper (odd branch components in type D_n), its two claims, as ONE declaration. -/
def UNIT_P4SG5W : Prop :=
  SG5A.S5A ∧ SG5S.S5S

end P4SG5W

theorem P4SG5W.unitProof_P4SG5W : P4SG5W.UNIT_P4SG5W := by
  exact ⟨SG5F.unitProof_S5A, SG5SF.unitProof_SG5SF⟩
