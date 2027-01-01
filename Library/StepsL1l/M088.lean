/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Library.Base002.JoinLinks
public import Library.Base011.Main
public import Library.Base010.Glueing
public import Library.Base010.PureConn
public import Library.Base010.Main
public import Library.Base010.Links
public import Library.StepsL1l.M077

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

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
