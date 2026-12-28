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
import Library.StepsL1l.M009

namespace L40VV0

/-- The VV rows with `b = e = 0` and `a ≥ 2`: PO lengths odd, PE lengths even and positive, `a` even, `a ≥ 2`. -/
def IsVV0Row (lpo lpe : List ℕ) : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lpo.length % 2 = 0 ∧ 2 ≤ lpo.length

def VVQ0 : Prop :=
  ∀ (lpo lpe : List ℕ), IsVV0Row lpo lpe →
    F1.IsPure (L40VVQ.QVV lpo [] lpe) ∧ F1.IsCM (L40VVQ.QVV lpo [] lpe) ∧
      F1.dim (L40VVQ.QVV lpo [] lpe) = ((lpo.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ)

end L40VV0
