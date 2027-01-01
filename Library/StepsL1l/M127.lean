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

namespace L40ZV0

/-- The VV rows with `a = c = e = 0`: NO lengths odd, `b` even, `b ≥ 2`, `n ≥ 4`. -/
def IsZV0Row (lno : List ℕ) : Prop :=
  (∀ x ∈ lno, x % 2 = 1) ∧ lno.length % 2 = 0 ∧ 2 ≤ lno.length ∧ 4 ≤ L40MS.rk [] lno []

def ZVV0 : Prop :=
  ∀ (lno : List ℕ), IsZV0Row lno →
    F1.IsPure (L40VVQ.QVV [] lno []) ∧ F1.IsCM (L40VVQ.QVV [] lno []) ∧
      F1.dim (L40VVQ.QVV [] lno []) = ((lno.length / 2 : ℕ) : ℤ)

end L40ZV0
