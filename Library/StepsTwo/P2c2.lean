/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Printbr
public import Library.StepsTwo.P2layer
public import Library.StepsTwo.P2c2a
public import Library.StepsTwo.P2t1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem P2C2.unitProof_P2C2 : P2C2.UNIT_P2C2 := by
  exact P2C2A.unitProof_P2C2A P2T1.unitProof_P2T1
