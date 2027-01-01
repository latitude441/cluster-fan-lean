/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t32o
public import Library.Steps.P1l35a
public import Library.Steps.P1l35b
public import Library.Steps.P1wally
public import Library.Steps.P1posy
public import Library.Steps.P1m1
public import Library.Steps.P1l34
public import Library.Steps.P1t23f1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem P1T32NP.unitProof_P1T32NP : P1T32O.ORD32 :=
  P1T32O.unitProof_P1T32O P1L35A.unitProof_P1L35A P1L35B.unitProof_P1L35B P1WALLY.unitProof_P1WALLY P1POSY.unitProof_P1POSY P1MIN1.dich_proved P1L34.unitProof_P1L34 P1T23F1.unitProof_P1T23F1
