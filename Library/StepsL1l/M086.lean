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
public import Library.StepsL1l.M024
public import Library.StepsL1l.M085

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM7MSR

open DNM1 DNM2 DNM4A DNM4B DNM5

/-- for every MSR type with `e = 0` (PO and NO lengths
odd, PE lengths even and positive, `a` odd, `b` even; `c = 0` allowed) with `n ≥ 4` there are `φ`, `ψ`, mutually
inverse between the atoms of `K^c(SR, w_std)` and the vertices of `Q(SR, w_std)`, such that a set of atoms is a face
of `K^c(SR, w_std)` iff its image under `φ` is a face of `Q(SR, w_std)`. -/
def MSRMODEL : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lno lpe : List ℕ, (∀ x ∈ lpo, x % 2 = 1) → (∀ x ∈ lno, x % 2 = 1) →
      (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) → lpo.length % 2 = 1 → lno.length % 2 = 0 → 4 ≤ L40MS.rk lpo lno lpe →
      ∃ φ : AtomC (L40MS.rk lpo lno lpe) →
          L40MSQ.QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1),
        ∃ ψ : L40MSQ.QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) →
          AtomC (L40MS.rk lpo lno lpe),
        (∀ A ∈ DNM7MS.atomsC (L40MS.rk lpo lno lpe) Fold.SR (DNM7MS.stdRep lpo lno lpe),
          φ A ∈ L40MSR.rverts lpo lno lpe ∧ ψ (φ A) = A) ∧
        (∀ x ∈ L40MSR.rverts lpo lno lpe,
          ψ x ∈ DNM7MS.atomsC (L40MS.rk lpo lno lpe) Fold.SR (DNM7MS.stdRep lpo lno lpe) ∧ φ (ψ x) = x) ∧
        ∀ As : Finset (AtomC (L40MS.rk lpo lno lpe)),
          As ⊆ DNM7MS.atomsC (L40MS.rk lpo lno lpe) Fold.SR (DNM7MS.stdRep lpo lno lpe) →
            (As ∈ Kc (L40MS.rk lpo lno lpe) Fold.SR (DNM7MS.stdRep lpo lno lpe) ↔
              As.image φ ∈ L40MSR.QMSR lpo lno lpe)

end DNM7MSR
