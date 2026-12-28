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
import Library.Base010.Main
import Library.Base010.Links
import Library.StepsL1l.M047

namespace L40ZV0

/-- The VV rows with `a = c = e = 0`: NO lengths odd, `b` even, `b ≥ 2`, `n ≥ 4`. -/
def IsZV0Row (lno : List ℕ) : Prop :=
  (∀ x ∈ lno, x % 2 = 1) ∧ lno.length % 2 = 0 ∧ 2 ≤ lno.length ∧ 4 ≤ L40MS.rk [] lno []

def ZVV0 : Prop :=
  ∀ (lno : List ℕ), IsZV0Row lno →
    F1.IsPure (L40VVQ.QVV [] lno []) ∧ F1.IsCM (L40VVQ.QVV [] lno []) ∧
      F1.dim (L40VVQ.QVV [] lno []) = ((lno.length / 2 : ℕ) : ℤ)

end L40ZV0
