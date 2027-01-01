/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7p57c
public import Library.Steps.P7p59comp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P59OUT

/-- Proposition 5.9 (iii) of the earlier paper on parabolic geometry and homology outright: no hypothesis. -/
def UNIT_P7P59OUT : Prop := P7P59COMP.PART3

end P7P59OUT

theorem P7P59OUT.unitProof_P7P59OUT : P7P59OUT.UNIT_P7P59OUT := by
  exact P7P59COMP.unitProof_P7P59COMP P7P57C.unitProof_P7P57C
