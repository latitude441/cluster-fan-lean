/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Steps.P1p36c
import Library.Steps.P1p36h
import Library.Steps.P1l35a
import Library.Steps.P1l35b
import Library.Steps.P1wally
import Library.Steps.P1posy
import Library.Steps.P1m1

theorem P1P36NP.unitProof_A : P1O2A.PROP36A :=
  P1P36C.unitProof_P1P36C P1L35A.unitProof_P1L35A P1L35B.unitProof_P1L35B P1WALLY.unitProof_P1WALLY P1POSY.unitProof_P1POSY

theorem P1P36NP.unitProof_H : P1P36H.HFORM :=
  P1P36H.unitProof_P1P36H P1L35A.unitProof_P1L35A P1L35B.unitProof_P1L35B P1WALLY.unitProof_P1WALLY P1POSY.unitProof_P1POSY P1MIN1.dich_proved
