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
public import Library.StepsL1l.M105

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40ONC

variable (lpo lno lpe lne : List ℕ)

/-- The odd-rank rows with `e ≥ 1`: PO and NO lengths odd, PE and NE lengths even and positive, `lne` non-empty, `n`
odd, `b + e` even, `n ≥ 4` (`a = 0`, `b = 0`, `c = 0` allowed). -/
def IsONRow : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧
    (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) ∧ lne ≠ [] ∧ L40EEQ.rk lpo lno lpe lne % 2 = 1 ∧
      (lno.length + lne.length) % 2 = 0 ∧ 4 ≤ L40EEQ.rk lpo lno lpe lne

/-- The row dimension: `⌊a/2⌋ + ⌈b/2⌉ + c - 1` for `par = 1` (`F = S`), `⌈a/2⌉ + ⌊b/2⌋ + c - 1` for `par = 0`
(`F = SR`). -/
def onDim (par : ℕ) : ℤ :=
  if par = 1 then ((lpo.length / 2 : ℕ) : ℤ) + (((lno.length + 1) / 2 : ℕ) : ℤ) + (lpe.length : ℤ) - 1
  else (((lpo.length + 1) / 2 : ℕ) : ℤ) + ((lno.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ) - 1

/-- `F = S`; `par = 0`: `F = SR`,
`Q(F, w)` is pure and CM over `ℤ` of dimension `onDim par`. -/
def ROWSMS : Prop :=
  ∀ (par : ℕ), par ≤ 1 → ∀ (lpo lno lpe lne : List ℕ), IsONRow lpo lno lpe lne →
    F1.IsPure (L40ONQ.QON par lpo lno lpe lne) ∧ F1.IsCM (L40ONQ.QON par lpo lno lpe lne) ∧
      F1.dim (L40ONQ.QON par lpo lno lpe lne) = onDim lpo lno lpe par

end L40ONC
