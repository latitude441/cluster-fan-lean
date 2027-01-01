/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6ju
public import Library.Steps.P6c54c
public import Library.Steps.P6lxr
public import Library.Steps.P6s4cr
public import Library.Steps.P6s5cr
public import Library.Steps.P6lfh34a
public import Library.Steps.P6thaw

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6C54COMPFULL

def UNIT_P6C54COMPFULL : Prop :=
  P6LF.UNIT_P6C54 ∧
  P6V.UNIT_P6S5 ∧
  (P6THAW.LINK → P6THAW.THMA)

end P6C54COMPFULL

theorem P6C54COMPFULL.unitProof_P6C54COMPFULL : P6C54COMPFULL.UNIT_P6C54COMPFULL := by
  have hLeading : P6LF.UNIT_P6LF := P6LFH34A.unitProof_P6LFH34A
  have hCycle : P6V.UNIT_P6S4C := P6V.unitProof_P6S4C
  have hOrder : P6LF.UNIT_P6LX := P6LF.unitProof_P6LX
  have hBasis : P6LF.UNIT_P6C54 :=
    P6LF.unitProof_P6C54C hLeading hOrder hCycle
  have hSpan : P6V.UNIT_P6S5 :=
    P6LF.unitProof_P6S5C hLeading hOrder hCycle
  exact ⟨hBasis, hSpan, fun hLink => P6THAW.unitProof_P6THAW hCycle hSpan hLink⟩
