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
import Library.StepsL1l.M006

namespace L40MS0

/-- The MS rows with `b = 0`: PO lengths odd, PE lengths even and positive, `a` odd, `n ≥ 3`. -/
def IsMS0Row (lpo lpe : List ℕ) : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lpo.length % 2 = 1 ∧ 3 ≤ L40MS.rk lpo [] lpe

def MSQ0 : Prop :=
  ∀ (lpo lpe : List ℕ), IsMS0Row lpo lpe →
    F1.IsPure (L40MSQ.QMS lpo [] lpe) ∧ F1.IsCM (L40MSQ.QMS lpo [] lpe) ∧
      F1.dim (L40MSQ.QMS lpo [] lpe) = (((lpo.length - 1) / 2 : ℕ) : ℤ) + (lpe.length : ℤ)

end L40MS0
