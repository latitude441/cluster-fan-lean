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
public import Library.StepsL1l.M047
public import Library.StepsL1l.M075

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40VVE

variable (lpo lno lpe lne : List ℕ)

/-- PO and NO lengths odd, PE and NE
lengths even and positive, `n` even, `b + e` even, `e ≥ 1`, `c ≥ 2`, `a + b ≥ 1`. -/
def IsVVERow : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧
    (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) ∧ L40VVNQ.rk lpo lno lpe lne % 2 = 0 ∧ (lno.length + lne.length) % 2 = 0 ∧
      1 ≤ lne.length ∧ 2 ≤ lpe.length ∧ 1 ≤ lpo.length + lno.length

def VVQE : Prop :=
  ∀ (lpo lno lpe lne : List ℕ), IsVVERow lpo lno lpe lne →
    F1.IsPure (L40VVNQ.QVN lpo lno lpe lne) ∧ F1.IsCM (L40VVNQ.QVN lpo lno lpe lne) ∧
      F1.dim (L40VVNQ.QVN lpo lno lpe lne) =
        (((lpo.length + 1) / 2 : ℕ) : ℤ) + (((lno.length + 1) / 2 : ℕ) : ℤ) + (lpe.length : ℤ) - 1

end L40VVE
