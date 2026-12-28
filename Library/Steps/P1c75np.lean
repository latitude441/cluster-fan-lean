/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Steps.P1c75r
import Library.Steps.P1t73
import Library.Steps.P1m6
import Library.Steps.P1m4
import Library.Steps.P1m2
import Library.Steps.P1signrs
import Library.Steps.P1listx
import Library.Steps.Jshr
import Library.Steps.Fspl

theorem P1C75NP.unitProof_P1C75NP : P1C75R.C75A_ALL ∧ P1C75R.C75F_ALL ∧ P1C75R.C75B_ALL :=
  P1C75R.unitProof_P1C75R
    (P1T73.unitProof_P1T73 P1MIN6.thm52_proved P1MIN4.lem43b_proved P1MIN2.l44_proved P1SIGN.unitProof_P1SIGN P1LISTX.unitProof_P1LISTX JSHR.unitProof_JSHR FSPL.unitProof_FSPL)
