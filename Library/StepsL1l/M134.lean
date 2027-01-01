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

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40ZV1

/-- The VV rows with `a = e = 0`, `c ≥ 1`: NO lengths odd, PE lengths even and positive, `b` even, `b ≥ 2`, at least
one PE cycle. -/
def IsZV1Row (lno lpe : List ℕ) : Prop :=
  (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lno.length % 2 = 0 ∧ 2 ≤ lno.length ∧ 1 ≤ lpe.length

def ZVV1 : Prop :=
  ∀ (lno lpe : List ℕ), IsZV1Row lno lpe →
    F1.IsPure (L40VVQ.QVV [] lno lpe) ∧ F1.IsCM (L40VVQ.QVV [] lno lpe) ∧
      F1.dim (L40VVQ.QVV [] lno lpe) = ((lno.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ)

end L40ZV1
