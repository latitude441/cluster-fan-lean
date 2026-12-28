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
import Library.StepsL1l.M009

namespace L40VV00

/-- The VV rows with `a = b = e = 0` and `c ≥ 1`: PE lengths even and positive, at least one PE cycle. -/
def IsVV00Row (lpe : List ℕ) : Prop :=
  (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ 1 ≤ lpe.length

def VVQ00 : Prop :=
  ∀ (lpe : List ℕ), IsVV00Row lpe →
    F1.IsPure (L40VVQ.QVV [] [] lpe) ∧ F1.IsCM (L40VVQ.QVV [] [] lpe) ∧
      F1.dim (L40VVQ.QVV [] [] lpe) = (lpe.length : ℤ)

end L40VV00
