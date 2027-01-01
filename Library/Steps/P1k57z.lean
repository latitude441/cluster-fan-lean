/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1k57
public import Library.Steps.Hkzall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1K57Z

def UNIT_P1K57Z : Prop :=
  P1K57.BIDX ∧ P1K57.QKAP

end P1K57Z

theorem P1K57Z.unitProof_P1K57Z : P1K57Z.UNIT_P1K57Z := by
  exact ⟨P1K57.unitProof_P1K57.1, P1K57.unitProof_P1K57.2 HKZC.unitProof_HKZALL⟩
