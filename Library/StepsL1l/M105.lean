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
public import Mathlib.Tactic
public import Library.StepsL1l.M086

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40ONQ

variable (par : ℕ) (lpo lno lpe lne : List ℕ)

/-- A quarter vertex of the fold: `x ≤ n` with `x % 2 = par` (`par = 1`: MS, `1, 3, ..., n`; `par = 0`: MSR,
`0, 2, ..., n - 1`; `n` odd). -/
def qv (x : ℕ) : Bool := decide (x % 2 = par ∧ x ≤ L40EEQ.rk lpo lno lpe lne)

/-- The validity of a vertex: F-cuts, T-cuts and caps; never a D-vertex, no M-vertex. -/
def isOVx : L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1) → Bool
  | .N (.F Apo Ape) =>
      qv par lpo lno lpe lne (L40MS.levF lpo lpe Apo Ape) && decide (2 ≤ L40MS.levF lpo lpe Apo Ape) &&
        decide (L40MS.levF lpo lpe Apo Ape + 1 ≤ L40EEQ.rk lpo lno lpe lne)
  | .N (.T Bno Bpe) =>
      qv par lpo lno lpe lne (L40EEQ.rk lpo lno lpe lne - L40MS.levT lno lpe Bno Bpe) &&
        decide (2 ≤ L40MS.levT lno lpe Bno Bpe) && decide (L40MS.levT lno lpe Bno Bpe + 1 ≤ L40EEQ.rk lpo lno lpe lne)
  | .N (.D _ _ _ _) => false
  | .C al I =>
      qv par lpo lno lpe lne al.val && qv par lpo lno lpe lne (L40MSQ.beta lpe al.val I) &&
        decide (al.val + 4 ≤ L40MSQ.beta lpe al.val I)

/-- The vertices of `Q(F, w)`. -/
def overts : Finset (L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1)) :=
  Finset.univ.filter (fun x => isOVx par lpo lno lpe lne x = true)

def QON : Finset (Finset (L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1))) :=
  (overts par lpo lno lpe lne).powerset.filter
    (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → L40EEQ.eadj lpo lno lpe lne x x' = true)

end L40ONQ

namespace DNM7NE

open DNM1 DNM2 DNM4A DNM4B DNM5

/-- for every odd-rank type with `e ≥ 1` (PO and
NO lengths odd, PE and NE lengths even and positive, `lne` non-empty, `n` odd, `b + e` even; `a = 0`, `b = 0`, `c = 0`
allowed) with `n ≥ 4` there are `φ`, `ψ`, mutually inverse between the atoms of `K^c(S, w_std)` and the vertices of
`Q(S, w_std)`, such that a set of atoms is a face of `K^c(S, w_std)` iff its image under `φ` is a face of
`Q(S, w_std)`. -/
def MSNEMODEL : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lno lpe lne : List ℕ, (∀ x ∈ lpo, x % 2 = 1) → (∀ x ∈ lno, x % 2 = 1) →
      (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) → (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) → lne ≠ [] →
      L40EEQ.rk lpo lno lpe lne % 2 = 1 → (lno.length + lne.length) % 2 = 0 → 4 ≤ L40EEQ.rk lpo lno lpe lne →
      ∃ φ : AtomC (L40EEQ.rk lpo lno lpe lne) →
          L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1),
        ∃ ψ : L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1) →
          AtomC (L40EEQ.rk lpo lno lpe lne),
        (∀ A ∈ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.S (DNM7EE.stdRep lpo lno lpe lne),
          φ A ∈ L40ONQ.overts 1 lpo lno lpe lne ∧ ψ (φ A) = A) ∧
        (∀ x ∈ L40ONQ.overts 1 lpo lno lpe lne,
          ψ x ∈ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.S (DNM7EE.stdRep lpo lno lpe lne) ∧ φ (ψ x) = x) ∧
        ∀ As : Finset (AtomC (L40EEQ.rk lpo lno lpe lne)),
          As ⊆ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.S (DNM7EE.stdRep lpo lno lpe lne) →
            (As ∈ Kc (L40EEQ.rk lpo lno lpe lne) Fold.S (DNM7EE.stdRep lpo lno lpe lne) ↔
              As.image φ ∈ L40ONQ.QON 1 lpo lno lpe lne)

def MSRNEMODEL : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lno lpe lne : List ℕ, (∀ x ∈ lpo, x % 2 = 1) → (∀ x ∈ lno, x % 2 = 1) →
      (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) → (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) → lne ≠ [] →
      L40EEQ.rk lpo lno lpe lne % 2 = 1 → (lno.length + lne.length) % 2 = 0 → 4 ≤ L40EEQ.rk lpo lno lpe lne →
      ∃ φ : AtomC (L40EEQ.rk lpo lno lpe lne) →
          L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1),
        ∃ ψ : L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1) →
          AtomC (L40EEQ.rk lpo lno lpe lne),
        (∀ A ∈ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.SR (DNM7EE.stdRep lpo lno lpe lne),
          φ A ∈ L40ONQ.overts 0 lpo lno lpe lne ∧ ψ (φ A) = A) ∧
        (∀ x ∈ L40ONQ.overts 0 lpo lno lpe lne,
          ψ x ∈ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.SR (DNM7EE.stdRep lpo lno lpe lne) ∧ φ (ψ x) = x) ∧
        ∀ As : Finset (AtomC (L40EEQ.rk lpo lno lpe lne)),
          As ⊆ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.SR (DNM7EE.stdRep lpo lno lpe lne) →
            (As ∈ Kc (L40EEQ.rk lpo lno lpe lne) Fold.SR (DNM7EE.stdRep lpo lno lpe lne) ↔
              As.image φ ∈ L40ONQ.QON 0 lpo lno lpe lne)

/-- Both odd-rank NE models: -/
def NEMODEL : Prop := MSNEMODEL ∧ MSRNEMODEL

end DNM7NE
