/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t73
public import Library.Steps.P1m6
public import Library.Steps.P1m4
public import Library.Steps.P1m2
public import Library.Steps.P1signrs
public import Library.Steps.P1listx
public import Library.Steps.Jshr
public import Library.Steps.Fspl

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

theorem P1T73NP.unitProof_P1T73NP : P1T73.T73ALL :=
  P1T73.unitProof_P1T73 P1MIN6.thm52_proved P1MIN4.lem43b_proved P1MIN2.l44_proved P1SIGN.unitProof_P1SIGN P1LISTX.unitProof_P1LISTX JSHR.unitProof_JSHR FSPL.unitProof_FSPL
