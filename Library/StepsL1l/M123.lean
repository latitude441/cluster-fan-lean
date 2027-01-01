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
public import Library.StepsL1l.M026

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40ZE0

/-- The EE rows with `c = 0`: PO and NO lengths odd, NE lengths even and positive, `n` even, `b + e` even, `n ≥ 4`. -/
def IsZE0Row (lpo lno lne : List ℕ) : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) ∧
    L40EEQ.rk lpo lno [] lne % 2 = 0 ∧ (lno.length + lne.length) % 2 = 0 ∧ 4 ≤ L40EEQ.rk lpo lno [] lne

def ZEE0 : Prop :=
  ∀ (lpo lno lne : List ℕ), IsZE0Row lpo lno lne →
    F1.IsPure (L40EEQ.QEE lpo lno [] lne) ∧ F1.IsCM (L40EEQ.QEE lpo lno [] lne) ∧
      F1.dim (L40EEQ.QEE lpo lno [] lne) = ((lpo.length / 2 : ℕ) : ℤ) + ((lno.length / 2 : ℕ) : ℤ) - 2 +
        (if lne = [] then 0 else 1)

end L40ZE0
