/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.K6ap
public import Library.Steps.K4p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem K6C.unitProof_K6C : K6A.UNIT_K6A :=
  K6AP.unitProof_K6A_of_K4 K4.unitProof_K4
