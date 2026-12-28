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
import Library.StepsL1l.M077

namespace L40VVC

/-- PE and NE lengths even and positive, `e` even,
`e ≥ 2`, `c ≥ 2`. -/
def IsVVCRow (lpe lne : List ℕ) : Prop :=
  (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) ∧ lne.length % 2 = 0 ∧ 2 ≤ lne.length ∧
    2 ≤ lpe.length

def VVQC : Prop :=
  ∀ (lpe lne : List ℕ), IsVVCRow lpe lne →
    F1.IsPure (L40VVNQ.QVN [] [] lpe lne) ∧ F1.IsCM (L40VVNQ.QVN [] [] lpe lne) ∧
      F1.dim (L40VVNQ.QVN [] [] lpe lne) = (lpe.length : ℤ) - 1

end L40VVC
