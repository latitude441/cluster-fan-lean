/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blc
public import Library.Steps.Hkzall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1BLCZ

def UNIT_P1BLCZ : Prop :=
  (P1BLC.THM53D ∧ P1BLC.LOC56 ∧ P1BLC.PARK58) ∧ P1BLC.CONTR

end P1BLCZ

theorem P1BLCZ.unitProof_P1BLCZ : P1BLCZ.UNIT_P1BLCZ := by
  exact ⟨P1BLC.unitProof_P1BLC.1 HKZC.unitProof_HKZALL, P1BLC.unitProof_P1BLC.2⟩
