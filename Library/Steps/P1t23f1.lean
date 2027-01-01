/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t23o1
public import Library.Steps.P1t23o2
public import Library.Steps.P1t23o3
public import Library.Steps.P1t23o4
public import Library.Steps.P1t23o5
public import Library.Steps.P1t23as

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem P1T23F1.unitProof_P1T23F1 : P1T23S.F1FAN :=
  P1T23AS.unitProof_P1T23AS P1T23O1.unitProof_P1T23O1 P1T23O2.unitProof_P1T23O2 P1T23O3.unitProof_P1T23O3
    P1T23O4.unitProof_P1T23O4 P1T23O5.unitProof_P1T23O5
