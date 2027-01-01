/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.O2a
public import Library.Steps.P1m1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1P36C

def UNIT_P1P36C : Prop :=
  P1O2A.L35I → P1O2A.L35II → P1O2A.WALLY → P1O2A.POSY → P1O2A.PROP36A

end P1P36C

namespace HXP1P36CAux

end HXP1P36CAux

theorem P1P36C.unitProof_P1P36C : P1P36C.UNIT_P1P36C := by
  intro h1 h2 hW hP
  exact P1O2A.unitProof_PROP36A h1 h2 hW hP P1MIN1.dich_proved
