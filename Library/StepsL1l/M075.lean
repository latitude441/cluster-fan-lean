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
public import Mathlib.Tactic
public import Library.StepsL1l.M069

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM6B

open DNM1 DNM2 DNM4A DNM4B DNM5 DNM6A

/-- The cap flip: every item `(o, h)` of a cap becomes `(!o, h)`; cuts and D-vertices are unchanged. -/
def capFlip {a b c N : ℕ} : L40VVQ.VVx a b c N → L40VVQ.VVx a b c N
  | .N v => .N v
  | .C al I => .C al fun u => (I u).map fun p => (!p.1, p.2)

variable (lpo lno lpe : List ℕ)

/-- The atom of a vertex `x` of `Q(SR, w)`: -/
def atomQ (w : SPerm (L40MS.rk lpo lno lpe))
    (x : L40VVQ.VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1)) :
    Finset (Vec (L40MS.rk lpo lno lpe) × Vec (L40MS.rk lpo lno lpe)) :=
  atomOf lpo lno lpe w (capFlip x)

/-- The atom union of a set `σ` of vertices of `Q(SR, w)`: the union of the atoms `atomQ w x`, `x ∈ σ`. -/
def atomUnion (w : SPerm (L40MS.rk lpo lno lpe))
    (σ : Finset (L40VVQ.VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1))) :
    Finset (Vec (L40MS.rk lpo lno lpe) × Vec (L40MS.rk lpo lno lpe)) :=
  σ.biUnion (atomQ lpo lno lpe w)

open Classical in
/-- The atom face of a set `σ` of vertices: the set of the atoms `atomQ w x`, `x ∈ σ`, as vertices of `K^c(SR, w)`. -/
noncomputable def atomFace (w : SPerm (L40MS.rk lpo lno lpe))
    (σ : Finset (L40VVQ.VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1))) :
    Finset (AtomC (L40MS.rk lpo lno lpe)) :=
  σ.image fun x => AtomC.mk (atomQ lpo lno lpe w x)

/-- for every VV row with `e = 0` and `n ≥ 4` and every standard
representative `w`: (E) for distinct vertices `x`, `x'` of `Q(SR, w)`, `atomQ w x ∪ atomQ w x'` is a face iff
`qadj x x'`; (F) pairwise compatible atoms span a face; (P) for `σ ⊆ qverts`, the atom face of `σ` is a face of
`K^c(SR, w)` iff `σ ∈ QVV`, with as many atoms as vertices; (O) every face of `K^c(SR, w)` is the atom face of a face
of `Q(SR, w)`. -/
def EDGES : Prop :=
  DNM6A.ATOMS → DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lno lpe : List ℕ, IsVVRowE0 lpo lno lpe →
      ∀ w : SPerm (L40MS.rk lpo lno lpe), IsStd lpo lno lpe w →
        (∀ x ∈ L40VVQ.qverts lpo lno lpe, ∀ x' ∈ L40VVQ.qverts lpo lno lpe, x ≠ x' →
          (atomQ lpo lno lpe w x ∪ atomQ lpo lno lpe w x' ∈ cpfC (L40MS.rk lpo lno lpe) ↔
            L40VVQ.qadj lpo lno lpe x x' = true)) ∧
        (∀ σ ⊆ L40VVQ.qverts lpo lno lpe,
          (∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → atomQ lpo lno lpe w x ∪ atomQ lpo lno lpe w x' ∈ cpfC (L40MS.rk lpo lno lpe)) →
            atomUnion lpo lno lpe w σ ∈ cpfC (L40MS.rk lpo lno lpe)) ∧
        (∀ σ ⊆ L40VVQ.qverts lpo lno lpe,
          (atomFace lpo lno lpe w σ ∈ Kc (L40MS.rk lpo lno lpe) Fold.SR w ↔ σ ∈ L40VVQ.QVV lpo lno lpe) ∧
            (atomFace lpo lno lpe w σ).card = σ.card) ∧
        ∀ A ∈ Kc (L40MS.rk lpo lno lpe) Fold.SR w, ∃ σ ∈ L40VVQ.QVV lpo lno lpe, atomFace lpo lno lpe w σ = A

end DNM6B

namespace L40VVNQ

variable (lpo lno lpe lne : List ℕ)

/-- `n`, the rank (the NE cycles included). -/
def rk : ℕ := lpo.sum + lno.sum + lpe.sum + lne.sum

/-- A quarter vertex (VV): one of `0, 2, ..., n`. -/
def qv (x : ℕ) : Bool := decide (x % 2 = 0 ∧ x ≤ rk lpo lno lpe lne)

/-- The validity of a vertex (the VV rule table without D-vertices): F-cuts, T-cuts and caps. -/
def isNVx : L40VVQ.VVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1) → Bool
  | .N (.F Apo Ape) =>
      qv lpo lno lpe lne (L40MS.levF lpo lpe Apo Ape) && decide (2 ≤ L40MS.levF lpo lpe Apo Ape) &&
        decide (L40MS.levF lpo lpe Apo Ape + 1 ≤ rk lpo lno lpe lne)
  | .N (.T Bno Bpe) =>
      qv lpo lno lpe lne (rk lpo lno lpe lne - L40MS.levT lno lpe Bno Bpe) &&
        decide (2 ≤ L40MS.levT lno lpe Bno Bpe) && decide (L40MS.levT lno lpe Bno Bpe + 1 ≤ rk lpo lno lpe lne)
  | .N (.D _ _ _ _) => false
  | .C al I =>
      qv lpo lno lpe lne al.val && qv lpo lno lpe lne (L40VVQ.beta lpe al.val I) &&
        decide (al.val + 4 ≤ L40VVQ.beta lpe al.val I)

/-- The rules between cuts, one direction of each kind of pair (F-F, T-T, F-T). -/
def nrule : L40MS.MVx lpo.length lno.length lpe.length → L40MS.MVx lpo.length lno.length lpe.length → Bool
  | .F Apo Ape, .F Apo' Ape' =>
      !decide (L40MS.levF lpo lpe Apo Ape = L40MS.levF lpo lpe Apo' Ape') &&
        ((L40MS.incl Apo Apo' && L40MS.incl Ape Ape') || (L40MS.incl Apo' Apo && L40MS.incl Ape' Ape))
  | .T Bno Bpe, .T Bno' Bpe' =>
      !decide (L40MS.levT lno lpe Bno Bpe = L40MS.levT lno lpe Bno' Bpe') &&
        ((L40MS.incl Bno Bno' && L40MS.incl Bpe Bpe') || (L40MS.incl Bno' Bno && L40MS.incl Bpe' Bpe))
  | .F Apo Ape, .T Bno Bpe =>
      decide (L40MS.levF lpo lpe Apo Ape + L40MS.levT lno lpe Bno Bpe ≤ rk lpo lno lpe lne) && L40MS.disj Ape Bpe
  | _, _ => false

/-- The edges between cuts (symmetric). -/
def nadj (x x' : L40MS.MVx lpo.length lno.length lpe.length) : Bool :=
  nrule lpo lno lpe lne x x' || nrule lpo lno lpe lne x' x

/-- The rules between the cap `(α, I)` and a cut: F-cap, T-cap (`p_T = n - L`, the corrected outside rule with "`B`
avoids `U`"); never a D-vertex. -/
def capV (al : ℕ) (I : Fin lpe.length → Option (Bool × Bool)) :
    L40MS.MVx lpo.length lno.length lpe.length → Bool
  | .F Apo Ape =>
      (decide (L40MS.levF lpo lpe Apo Ape ≤ al) && L40VVQ.avoids I Ape) ||
        (decide (L40VVQ.beta lpe al I ≤ L40MS.levF lpo lpe Apo Ape) && L40VVQ.orientIn I Ape)
  | .T Bno Bpe =>
      (decide (L40VVQ.beta lpe al I ≤ rk lpo lno lpe lne - L40MS.levT lno lpe Bno Bpe) && L40VVQ.avoids I Bpe) ||
        (decide (rk lpo lno lpe lne - L40MS.levT lno lpe Bno Bpe ≤ al) && L40VVQ.halfIn I Bpe)
  | .D _ _ _ _ => false

/-- The edges of `Q(SR, w)` (symmetric). -/
def vadj : L40VVQ.VVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1) →
    L40VVQ.VVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1) → Bool
  | .N v, .N v' => nadj lpo lno lpe lne v v'
  | .C al I, .N v => capV lpo lno lpe lne al.val I v
  | .N v, .C al I => capV lpo lno lpe lne al.val I v
  | .C al I, .C al' I' => L40VVQ.capcap lpe al.val I al'.val I'

/-- The vertices of `Q(SR, w)`. -/
def nverts : Finset (L40VVQ.VVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1)) :=
  Finset.univ.filter (fun x => isNVx lpo lno lpe lne x = true)

/-- `Q(SR, w)`: the flag complex of the graph `vadj` on `nverts`. -/
def QVN : Finset (Finset (L40VVQ.VVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1))) :=
  (nverts lpo lno lpe lne).powerset.filter
    (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → vadj lpo lno lpe lne x x' = true)

end L40VVNQ

namespace DNM6C

open DNM1 DNM2 DNM4A DNM4B DNM5

/-- The block permutation of a list of block lengths: on each block, the cycle `s ↦ s + 1 ↦ ... ↦ s + l - 1 ↦ s`. -/
def blockPerm : (L : List ℕ) → Equiv.Perm (Fin L.sum)
  | [] => Equiv.refl _
  | l :: L => (finCongr List.sum_cons.symm).permCongr
      (finSumFinEquiv.permCongr (Equiv.sumCongr (finRotate l) (blockPerm L)))

/-- The block lengths of a VV-NE type: PO, then NO, then PE, then NE. -/
def rowLens (lpo lno lpe lne : List ℕ) : List ℕ := lpo ++ lno ++ lpe ++ lne

/-- the block
permutation of the block lengths. -/
def stdPerm (lpo lno lpe lne : List ℕ) : Equiv.Perm (Fin (L40VVNQ.rk lpo lno lpe lne)) :=
  (finCongr (by simp [rowLens, L40VVNQ.rk, List.sum_append, Nat.add_assoc])).permCongr
    (blockPerm (rowLens lpo lno lpe lne))

/-- The signs of `w_std`: a sign change exactly at the first coordinate `Σ lpo + Σ_{k' < k} lno_{k'}` of every NO
block `k` and at the first coordinate `Σ lpo + Σ lno + Σ lpe + Σ_{k' < k} lne_{k'}` of every NE block `k`. -/
def stdSign (lpo lno lpe lne : List ℕ) (j : Fin (L40VVNQ.rk lpo lno lpe lne)) : Bool :=
  decide ((∃ k : Fin lno.length, j.val = lpo.sum + (lno.take k.val).sum) ∨
    ∃ k : Fin lne.length, j.val = lpo.sum + lno.sum + lpe.sum + (lne.take k.val).sum)

/-- The standard representative `w_std = (stdPerm, stdSign)` of the VV-NE type. -/
def stdRep (lpo lno lpe lne : List ℕ) : SPerm (L40VVNQ.rk lpo lno lpe lne) :=
  (stdPerm lpo lno lpe lne, stdSign lpo lno lpe lne)

/-- The vertices of `K^c(F, w)`: the atoms of `g = F ∘ w`, as vertices. -/
noncomputable def atomsC (n : ℕ) (F : Fold) (w : SPerm n) : Finset (AtomC n) :=
  (gAtoms n F w).map ⟨AtomC.mk, fun _ _ h => AtomC.mk.inj h⟩

/-- for every VV type with `e ≥ 1` (PO and NO lengths odd,
PE and NE lengths even and positive, `lne` non-empty, `n` even, `b + e` even; `c = 0` allowed) with `n ≥ 4` there are
`φ`, `ψ`, mutually inverse between the atoms of `K^c(SR, w_std)` and the vertices of `Q(SR, w_std)`, such that a set
of atoms is a face of `K^c(SR, w_std)` iff its image under `φ` is a face of `Q(SR, w_std)`. -/
def VVNEMODEL : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lno lpe lne : List ℕ, (∀ x ∈ lpo, x % 2 = 1) → (∀ x ∈ lno, x % 2 = 1) →
      (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) → (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) → lne ≠ [] →
      L40VVNQ.rk lpo lno lpe lne % 2 = 0 → (lno.length + lne.length) % 2 = 0 → 4 ≤ L40VVNQ.rk lpo lno lpe lne →
      ∃ φ : AtomC (L40VVNQ.rk lpo lno lpe lne) →
          L40VVQ.VVx lpo.length lno.length lpe.length (L40VVNQ.rk lpo lno lpe lne + 1),
        ∃ ψ : L40VVQ.VVx lpo.length lno.length lpe.length (L40VVNQ.rk lpo lno lpe lne + 1) →
          AtomC (L40VVNQ.rk lpo lno lpe lne),
        (∀ A ∈ atomsC (L40VVNQ.rk lpo lno lpe lne) Fold.SR (stdRep lpo lno lpe lne),
          φ A ∈ L40VVNQ.nverts lpo lno lpe lne ∧ ψ (φ A) = A) ∧
        (∀ x ∈ L40VVNQ.nverts lpo lno lpe lne,
          ψ x ∈ atomsC (L40VVNQ.rk lpo lno lpe lne) Fold.SR (stdRep lpo lno lpe lne) ∧ φ (ψ x) = x) ∧
        ∀ As : Finset (AtomC (L40VVNQ.rk lpo lno lpe lne)),
          As ⊆ atomsC (L40VVNQ.rk lpo lno lpe lne) Fold.SR (stdRep lpo lno lpe lne) →
            (As ∈ Kc (L40VVNQ.rk lpo lno lpe lne) Fold.SR (stdRep lpo lno lpe lne) ↔
              As.image φ ∈ L40VVNQ.QVN lpo lno lpe lne)

end DNM6C
