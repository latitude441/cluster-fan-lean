/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Printbr
public import Library.StepsTwo.P2layer
public import Library.StepsTwo.P2ps
public import Library.StepsTwo.P2t1a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem P2T1.unitProof_P2T1 : P2T1.UNIT_P2T1 := by
  exact P2T1A.unitProof_P2T1A P2PS.unitProof_P2PS
