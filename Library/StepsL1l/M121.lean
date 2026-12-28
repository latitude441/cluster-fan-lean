/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Base001.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Library.Base002.JoinLinks
import Library.Base011.Main
import Library.Base010.Glueing
import Library.Base010.PureConn
import Library.Base031.PureGlue
import Library.StepsL1l.M024

namespace L40ZR0

/-- The MSR rows with `c = e = 0`: PO and NO lengths odd, `a` odd, `b` even, `n ≥ 4`. -/
def IsZR0Row (lpo lno : List ℕ) : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ lpo.length % 2 = 1 ∧ lno.length % 2 = 0 ∧
    4 ≤ L40MS.rk lpo lno []

def ZMSR0 : Prop :=
  ∀ (lpo lno : List ℕ), IsZR0Row lpo lno →
    F1.IsPure (L40MSR.QMSR lpo lno []) ∧ F1.IsCM (L40MSR.QMSR lpo lno []) ∧
      F1.dim (L40MSR.QMSR lpo lno []) = (((lpo.length - 1) / 2 : ℕ) : ℤ) + ((lno.length / 2 : ℕ) : ℤ) - 1

end L40ZR0
