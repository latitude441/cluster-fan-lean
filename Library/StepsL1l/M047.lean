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
public import Library.StepsL1l.M009

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40VV0

/-- The VV rows with `b = e = 0` and `a ≥ 2`: PO lengths odd, PE lengths even and positive, `a` even, `a ≥ 2`. -/
def IsVV0Row (lpo lpe : List ℕ) : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lpo.length % 2 = 0 ∧ 2 ≤ lpo.length

def VVQ0 : Prop :=
  ∀ (lpo lpe : List ℕ), IsVV0Row lpo lpe →
    F1.IsPure (L40VVQ.QVV lpo [] lpe) ∧ F1.IsCM (L40VVQ.QVV lpo [] lpe) ∧
      F1.dim (L40VVQ.QVV lpo [] lpe) = ((lpo.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ)

end L40VV0
