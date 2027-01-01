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
public import Library.StepsL1l.M006

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40MS0

/-- The MS rows with `b = 0`: PO lengths odd, PE lengths even and positive, `a` odd, `n ≥ 3`. -/
def IsMS0Row (lpo lpe : List ℕ) : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lpo.length % 2 = 1 ∧ 3 ≤ L40MS.rk lpo [] lpe

def MSQ0 : Prop :=
  ∀ (lpo lpe : List ℕ), IsMS0Row lpo lpe →
    F1.IsPure (L40MSQ.QMS lpo [] lpe) ∧ F1.IsCM (L40MSQ.QMS lpo [] lpe) ∧
      F1.dim (L40MSQ.QMS lpo [] lpe) = (((lpo.length - 1) / 2 : ℕ) : ℤ) + (lpe.length : ℤ)

end L40MS0
