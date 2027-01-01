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
public import Library.StepsL1l.M053

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM7MS

open DNM1 DNM2 DNM4A DNM4B DNM5

/-- The block permutation of a list `L` of block lengths: on `Fin L.sum`, the cycle `s ↦ s + 1 ↦ ... ↦ s + l - 1 ↦ s`
on every block `{s, ..., s + l - 1}` of length `l` (the blocks consecutive, in the order of `L`). -/
def blockPerm : (L : List ℕ) → Equiv.Perm (Fin L.sum)
  | [] => Equiv.refl _
  | l :: L => (finCongr List.sum_cons.symm).permCongr
      (finSumFinEquiv.permCongr (Equiv.sumCongr (finRotate l) (blockPerm L)))

/-- The block lengths of an MS row: PO, then NO, then PE. -/
def rowLens (lpo lno lpe : List ℕ) : List ℕ := lpo ++ lno ++ lpe

def stdPerm (lpo lno lpe : List ℕ) : Equiv.Perm (Fin (L40MS.rk lpo lno lpe)) :=
  (finCongr (by simp [rowLens, L40MS.rk, List.sum_append, Nat.add_assoc])).permCongr (blockPerm (rowLens lpo lno lpe))

/-- The signs of `w_std`: a sign change exactly at the first coordinate `Σ lpo + Σ_{k' < k} lno_{k'}` of every NO
block `k`. -/
def stdSign (lpo lno lpe : List ℕ) (j : Fin (L40MS.rk lpo lno lpe)) : Bool :=
  decide (∃ k : Fin lno.length, j.val = lpo.sum + (lno.take k.val).sum)

/-- The standard representative `w_std = (stdPerm, stdSign)` of the MS row. -/
def stdRep (lpo lno lpe : List ℕ) : SPerm (L40MS.rk lpo lno lpe) :=
  (stdPerm lpo lno lpe, stdSign lpo lno lpe)

/-- The vertex set of `K^c(F, w)`: the atoms of `g = F ∘ w`, each as one vertex. -/
noncomputable def atomsC (n : ℕ) (F : Fold) (w : SPerm n) : Finset (AtomC n) :=
  (gAtoms n F w).map ⟨AtomC.mk, fun _ _ h => AtomC.mk.inj h⟩

/-- for every MS row with `n ≥ 4` there are `φ`, `ψ`,
mutually inverse between the atoms of `K^c(S, w_std)` and the vertices of `Q(S, w_std)`, such that a set of atoms is
a face of `K^c(S, w_std)` iff its image under `φ` is a face of `Q(S, w_std)`. -/
def MSMODEL : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lno lpe : List ℕ, L40MS.IsMSRow lpo lno lpe → 4 ≤ L40MS.rk lpo lno lpe →
      ∃ φ : AtomC (L40MS.rk lpo lno lpe) →
          L40MSQ.QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1),
        ∃ ψ : L40MSQ.QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) →
          AtomC (L40MS.rk lpo lno lpe),
        (∀ A ∈ atomsC (L40MS.rk lpo lno lpe) Fold.S (stdRep lpo lno lpe),
          φ A ∈ L40MSQ.qverts lpo lno lpe ∧ ψ (φ A) = A) ∧
        (∀ x ∈ L40MSQ.qverts lpo lno lpe,
          ψ x ∈ atomsC (L40MS.rk lpo lno lpe) Fold.S (stdRep lpo lno lpe) ∧ φ (ψ x) = x) ∧
        ∀ As : Finset (AtomC (L40MS.rk lpo lno lpe)),
          As ⊆ atomsC (L40MS.rk lpo lno lpe) Fold.S (stdRep lpo lno lpe) →
            (As ∈ Kc (L40MS.rk lpo lno lpe) Fold.S (stdRep lpo lno lpe) ↔
              As.image φ ∈ L40MSQ.QMS lpo lno lpe)

end DNM7MS
