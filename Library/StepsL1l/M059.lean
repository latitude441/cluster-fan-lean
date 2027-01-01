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
public import Library.StepsL1l.M009

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40VV00

/-- The VV rows with `a = b = e = 0` and `c ≥ 1`: PE lengths even and positive, at least one PE cycle. -/
def IsVV00Row (lpe : List ℕ) : Prop :=
  (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ 1 ≤ lpe.length

def VVQ00 : Prop :=
  ∀ (lpe : List ℕ), IsVV00Row lpe →
    F1.IsPure (L40VVQ.QVV [] [] lpe) ∧ F1.IsCM (L40VVQ.QVV [] [] lpe) ∧
      F1.dim (L40VVQ.QVV [] [] lpe) = (lpe.length : ℤ)

end L40VV00
