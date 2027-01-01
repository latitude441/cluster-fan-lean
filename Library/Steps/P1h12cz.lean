/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1h12c
public import Library.Steps.Hkzall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1H12CZ

def UNIT_P1H12CZ : Prop :=
  P1H12.H12

end P1H12CZ

theorem P1H12CZ.unitProof_P1H12CZ : P1H12CZ.UNIT_P1H12CZ := by
  exact P1H12C.unitProof_P1H12C HKZC.unitProof_HKZALL
