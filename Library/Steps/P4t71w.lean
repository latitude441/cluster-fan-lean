/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4thiv
public import Library.Steps.P4thivz
public import Library.Steps.P4rkz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4T71W

/-- Theorem 7.1 of the fourth paper (Theorem 5.2 of the text of record) with no cited hypothesis: -/
def UNIT_P4T71W : Prop := P4THIV.UNIT_P4THIV

end P4T71W

theorem P4T71W.unitProof_P4T71W : P4T71W.UNIT_P4T71W := by
  exact P4THIVZ.unitProof_P4THIVZ P4RKZ.unitProof_P4RKZ
