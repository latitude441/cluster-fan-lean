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
public import Library.StepsL1l.M026
public import Library.StepsL1l.M084

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM7EE

open DNM1 DNM2 DNM4A DNM4B DNM5

/-- The block lengths of an EE type: PO, then NO, then PE, then NE. -/
def rowLens (lpo lno lpe lne : List ℕ) : List ℕ := lpo ++ lno ++ lpe ++ lne

def stdPerm (lpo lno lpe lne : List ℕ) : Equiv.Perm (Fin (L40EEQ.rk lpo lno lpe lne)) :=
  (finCongr (by simp [rowLens, L40EEQ.rk, List.sum_append, Nat.add_assoc])).permCongr
    (DNM7MS.blockPerm (rowLens lpo lno lpe lne))

/-- The signs of `w_std`: a sign change exactly at the first coordinate `Σ lpo + Σ_{k' < k} lno_{k'}` of every NO
block `k` and at the first coordinate `Σ lpo + Σ lno + Σ lpe + Σ_{k' < k} lne_{k'}` of every NE block `k`. -/
def stdSign (lpo lno lpe lne : List ℕ) (j : Fin (L40EEQ.rk lpo lno lpe lne)) : Bool :=
  decide ((∃ k : Fin lno.length, j.val = lpo.sum + (lno.take k.val).sum) ∨
    ∃ k : Fin lne.length, j.val = lpo.sum + lno.sum + lpe.sum + (lne.take k.val).sum)

/-- The standard representative `w_std = (stdPerm, stdSign)` of the EE type. -/
def stdRep (lpo lno lpe lne : List ℕ) : SPerm (L40EEQ.rk lpo lno lpe lne) :=
  (stdPerm lpo lno lpe lne, stdSign lpo lno lpe lne)

/-- for every EE type (PO and NO lengths odd, PE and NE
lengths even and positive, `n` even, `b + e` even; `c = 0` allowed) with `n ≥ 4` there are `φ`, `ψ`, mutually inverse
between the atoms of `K^c(S, w_std)` and the vertices of `Q(S, w_std)`, such that a set of atoms is a face of
`K^c(S, w_std)` iff its image under `φ` is a face of `Q(S, w_std)`. -/
def EEMODEL : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lno lpe lne : List ℕ, (∀ x ∈ lpo, x % 2 = 1) → (∀ x ∈ lno, x % 2 = 1) →
      (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) → (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) →
      L40EEQ.rk lpo lno lpe lne % 2 = 0 → (lno.length + lne.length) % 2 = 0 → 4 ≤ L40EEQ.rk lpo lno lpe lne →
      ∃ φ : AtomC (L40EEQ.rk lpo lno lpe lne) →
          L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1),
        ∃ ψ : L40MSQ.QVx lpo.length lno.length lpe.length (L40EEQ.rk lpo lno lpe lne + 1) →
          AtomC (L40EEQ.rk lpo lno lpe lne),
        (∀ A ∈ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.S (stdRep lpo lno lpe lne),
          φ A ∈ L40EEQ.everts lpo lno lpe lne ∧ ψ (φ A) = A) ∧
        (∀ x ∈ L40EEQ.everts lpo lno lpe lne,
          ψ x ∈ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.S (stdRep lpo lno lpe lne) ∧ φ (ψ x) = x) ∧
        ∀ As : Finset (AtomC (L40EEQ.rk lpo lno lpe lne)),
          As ⊆ DNM7MS.atomsC (L40EEQ.rk lpo lno lpe lne) Fold.S (stdRep lpo lno lpe lne) →
            (As ∈ Kc (L40EEQ.rk lpo lno lpe lne) Fold.S (stdRep lpo lno lpe lne) ↔
              As.image φ ∈ L40EEQ.QEE lpo lno lpe lne)

end DNM7EE
