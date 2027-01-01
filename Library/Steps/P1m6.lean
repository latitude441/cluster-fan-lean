/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1o5
public import Library.Steps.O4r
public import Library.Steps.O3rb
public import Library.Steps.P1m1
public import Library.Steps.P1m2
public import Library.Steps.P1m3
public import Library.Steps.P1m4
public import Library.Steps.M5b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1MIN6

theorem cor46_proved : P1F4R.COR46 := P1F3R.unitProof_COR46R P1MIN5.lem45_proved

theorem thm52_proved : P1F5.THM52 :=
  P1F4R.unitProof_THM52R cor46_proved P1MIN3.s51_proved P1MIN2.l44_proved P1MIN1.pos_proved P1MIN1.dich_proved

theorem thm51a_proved : P1F5.THM51A := P1F5.unitProof_THM51A thm52_proved P1MIN4.lem43b_proved

end P1MIN6
