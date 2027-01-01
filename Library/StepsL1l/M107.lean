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
public import Library.StepsL1l.M105

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM7MSB0

open DNM1 DNM2 DNM4A DNM4B DNM5

/-- for every MS type with `b = e = 0` (PO lengths odd,
PE lengths even and positive, `a` odd; `c = 0` allowed) with `n ≥ 4` there are `φ`, `ψ`, mutually inverse between the
atoms of `K^c(S, w_std)` and the vertices of `Q(S, w_std)`, such that a set of atoms is a face of `K^c(S, w_std)` iff
its image under `φ` is a face of `Q(S, w_std)`. -/
def MSB0MODEL : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lpe : List ℕ, (∀ x ∈ lpo, x % 2 = 1) → (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) → lpo.length % 2 = 1 →
      4 ≤ L40MS.rk lpo [] lpe →
      ∃ φ : AtomC (L40MS.rk lpo [] lpe) →
          L40MSQ.QVx lpo.length ([] : List ℕ).length lpe.length (L40MS.rk lpo [] lpe + 1),
        ∃ ψ : L40MSQ.QVx lpo.length ([] : List ℕ).length lpe.length (L40MS.rk lpo [] lpe + 1) →
          AtomC (L40MS.rk lpo [] lpe),
        (∀ A ∈ DNM7MS.atomsC (L40MS.rk lpo [] lpe) Fold.S (DNM7MS.stdRep lpo [] lpe),
          φ A ∈ L40MSQ.qverts lpo [] lpe ∧ ψ (φ A) = A) ∧
        (∀ x ∈ L40MSQ.qverts lpo [] lpe,
          ψ x ∈ DNM7MS.atomsC (L40MS.rk lpo [] lpe) Fold.S (DNM7MS.stdRep lpo [] lpe) ∧ φ (ψ x) = x) ∧
        ∀ As : Finset (AtomC (L40MS.rk lpo [] lpe)),
          As ⊆ DNM7MS.atomsC (L40MS.rk lpo [] lpe) Fold.S (DNM7MS.stdRep lpo [] lpe) →
            (As ∈ Kc (L40MS.rk lpo [] lpe) Fold.S (DNM7MS.stdRep lpo [] lpe) ↔
              As.image φ ∈ L40MSQ.QMS lpo [] lpe)

end DNM7MSB0
