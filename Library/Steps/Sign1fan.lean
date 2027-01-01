/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sigfan
public import Library.Steps.Sign1gal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SIGN1FAN

/-- (2) the doubled cluster fan is unfolded; (3) the doubled cluster fan is a complete simplicial fan; (4) the spheres
of all traces. -/
def UNIT_SIGN1FAN : Prop :=
  SIGFAN.SIGN1 ∧ F79.XiUnfoldedAll ∧ F74.XI ∧ SIGFAN.TRACES

end SIGN1FAN

theorem SIGN1FAN.unitProof_SIGN1FAN : SIGN1FAN.UNIT_SIGN1FAN := by
  have h : SIGFAN.SIGN1 := SIGN1GAL.unitProof_SIGN1GAL.1
  have U := SIGFAN.unitProof_SIGFAN
  exact ⟨h, U.1.mp h, U.2.1.mp h, U.2.2.1 h⟩
