/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Mathlib.Order.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F18

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section JoinF

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- for complexes `X j` on
linearly ordered vertex types `V j` (`j : For
`r = 0` it is `{∅}` (the empty join). -/
def joinF (X : ∀ j, Finset (Finset (V j))) : Finset (Finset (Σₗ j, V j)) :=
  (Fintype.piFinset X).image fun t => (Finset.univ.sigma t).map toLex.toEmbedding

end JoinF

section FibIdx

variable {r : ℕ} {V : Fin r → Type*}

/-- The factor indices of a set `a` of vertices of a join: -/
def fibIdx (a : Finset (Σₗ j, V j)) : Finset (Fin r) :=
  a.image fun x => (ofLex x).1

end FibIdx

/-- Fields: the index type `B` with its
`Fintype` / `DecidableEq`, the Coxeter matrix `M`, the group `G` (`Group`, `Finite`), the Coxeter system `cs`,
the bicolouring `chi`, and `IsIrreducible M`. -/
structure CoxFactor : Type 1 where
  /-- The index set of the simple reflections. -/
  B : Type
  [instFintype : Fintype B]
  [instDecEq : DecidableEq B]
  /-- The Coxeter matrix. -/
  M : CoxeterMatrix B
  /-- The group. -/
  G : Type
  [instGroup : Group G]
  [instFinite : Finite G]
  /-- The Coxeter system. -/
  cs : CoxeterSystem M G
  /-- The bicolouring (`true` = black). -/
  chi : Bicolouring cs
  /-- Irreducibility: `B` nonempty and the Coxeter graph connected. -/
  irr : IsIrreducible M

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Stab

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def stabF (cs : CoxeterSystem M W) (σ : Finset (CPFVtx B)) : Subgroup W where
  carrier := {u | σ.image (act cs u) = σ}
  one_mem' := by
    change σ.image (act cs 1) = σ
    have h : act cs (1 : W) = id := by
      funext v
      change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs 1 v.pt) = v
      rw [map_one, Module.End.one_apply]
    rw [h, Finset.image_id]
  mul_mem' := by
    intro a b ha hb
    change σ.image (act cs a) = σ at ha
    change σ.image (act cs b) = σ at hb
    change σ.image (act cs (a * b)) = σ
    have h : act cs (a * b) = act cs a ∘ act cs b := by
      funext v
      change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs (a * b) v.pt) =
        CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs a
          (F16.CoxeterSystem.geometricRepresentation cs b v.pt))
      rw [map_mul, Module.End.mul_apply]
    rw [h, ← Finset.image_image, hb, ha]
  inv_mem' := by
    intro a ha
    change σ.image (act cs a) = σ at ha
    change σ.image (act cs a⁻¹) = σ
    have h : act cs a⁻¹ ∘ act cs a = id := by
      funext v
      change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs a⁻¹
        (F16.CoxeterSystem.geometricRepresentation cs a v.pt)) = v
      rw [Representation.inv_self_apply]
    conv_lhs => rw [← ha]
    rw [Finset.image_image, h, Finset.image_id]

end Stab

/-- x P_r ... with generators the conjugates
of J and the restricted colouring"): W`, index maps `e j : (Q j).B → B` and group maps
`iota j : (Q j).G →* W`. the conditions are the `Prop` `IsParaPres`. -/
structure ParaPres (B W : Type) [Group W] : Type 1 where
  /-- The number of irreducible factors. -/
  r : ℕ
  /-- The factors `P_j`, as abstract bundled systems. -/
  Q : Fin r → CoxFactor
  /-- The conjugator: `P = y W_J y⁻¹`. -/
  y : W
  /-- The index maps `B_j → B` (`J = ⋃_j e_j(B_j)`). -/
  e : ∀ j, (Q j).B → B
  /-- The inclusions `P_j → W`. -/
  iota : ∀ j, (Q j).G →* W

section Pres

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (gen) `iota j (s_i) = y s_{e j i} y⁻¹`; (mat) `(Q j).M i i' = M (e j i) (e j i')`; (col)
the restricted colouring `(Q j).chi i = χ (e j i)`; (inj) `(j, i) ↦ e j i` injective; (cross) `M = 2` between
different factors (the factors commute: `P = P_1 × ... × P_r`); (iota) every `iota j` injective; (stab)
`Stab_W(σ) = y W_J y⁻¹` with `J = ⋃_j e_j(B_j)`. -/
def IsParaPres (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) :
    Prop :=
  (∀ j i, pres.iota j ((pres.Q j).cs.simple i) = pres.y * cs.simple (pres.e j i) * pres.y⁻¹) ∧
    (∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i')) ∧
    (∀ j i, (pres.Q j).chi.colour i = χ.colour (pres.e j i)) ∧
    Function.Injective (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2) ∧
    (∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2) ∧
    (∀ j, Function.Injective (pres.iota j)) ∧
    stabF cs σ = (F16.parabolic cs (⋃ j, Set.range (pres.e j))).map (MulAut.conj pres.y).toMonoidHom

end Pres

section PresObjects

variable {B W : Type} [Group W]

abbrev PVtx (pres : ParaPres B W) : Type :=
  Σₗ j : Fin pres.r, CPFVtx (pres.Q j).B

noncomputable def cpfP (pres : ParaPres B W) : Finset (Finset (PVtx pres)) :=
  joinF fun j => cpf (pres.Q j).cs (pres.Q j).chi

/-- `pelt g = ∏_j iota j
(g j)`, a list product in the order of `Fin r` (the factors commute). -/
def pelt (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) : W :=
  (List.ofFn fun j => pres.iota j (g j)).prod

noncomputable def pact (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (x : PVtx pres) : PVtx pres :=
  toLex ⟨(ofLex x).1, act (pres.Q (ofLex x).1).cs (g (ofLex x).1) (ofLex x).2⟩

end PresObjects

/-- a
permutation `δ` of the index set preserving the Coxeter matrix and the colouring. -/
def IsColDiag (Q : CoxFactor) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i i', Q.M (δ i) (δ i') = Q.M i i') ∧ ∀ i, Q.chi.colour (δ i) = Q.chi.colour i

/-- `δ` acts on
`B →₀ ℝ` by permuting the basis (`α_i ↦ α_{δ i}`, `Finsupp.mapDomain`). -/
noncomputable def dact {B : Type} (δ : Equiv.Perm B) (v : CPFVtx B) : CPFVtx B :=
  ⟨Finsupp.mapDomain δ v.root, Finsupp.mapDomain δ v.pt⟩

noncomputable def FxO (Q : CoxFactor) : Option F16.Refl → CPFVtx Q.B → CPFVtx Q.B
  | none => id
  | some F => Fx Q.chi F

noncomputable def pieceT (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    CPFVtx Q.B → CPFVtx Q.B :=
  FxO Q F ∘ act Q.cs u ∘ dact δ

/-- `T` maps the vertex
set of `X` bijectively onto itself, and a set of vertices is a face iff its image is a face. (The vertex type
may be larger than the vertex set; values of `T` off `verts X` are irrelevant.) -/
def IsSimpAut {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V) : Prop :=
  Set.BijOn T ↑(verts X) ↑(verts X) ∧ ∀ s : Finset V, s ⊆ verts X → (s ∈ X ↔ s.image T ∈ X)

section Adm

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `pres` presents `P = Stab_W(σ)`,
`T` is a simplicial automorphism of `CPF(P)`, and there are `π : Perm (Fin r)`, `n :
* (SQ) on every `T`-fixed factor `j`: the same `n` and `g2`); -/
def IsV0Adm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (T : PVtx pres → PVtx pres) : Prop :=
  IsParaPres cs χ σ pres ∧ IsSimpAut (cpfP pres) T ∧
    ∃ (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G),
      (∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1) ∧
      (n ∈ Subgroup.normalizer (stabF cs σ : Set W) ∧
        ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
          ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v)) ∧
      (∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) ∧
      (∀ j, π j = j → ∀ i,
        F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g2 j))
            (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
          F16.CoxeterSystem.geometricRepresentation cs (n * n)
            (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) ∧
      (∀ j, π j = j → ∃ (F : Option F16.Refl) (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B) (m : W),
        IsColDiag (pres.Q j) δ ∧ δ * δ = 1 ∧ m ∈ Subgroup.normalizer (stabF cs σ : Set W) ∧
        (∀ i, m * pres.iota j ((pres.Q j).cs.simple i) * m⁻¹ = pres.iota j ((pres.Q j).cs.simple (δ i))) ∧
        ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
          T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩)

end Adm

section Members

variable {B W : Type} [Group W]

/-- an atom, cap
or cross, is ONE vertex: -/
noncomputable def memberK (pres : ParaPres B W) (T : PVtx pres → PVtx pres) :
    Finset (Finset (AtomOf (PVtx pres))) :=
  orbitC (cpfP pres) T

/-- `X` re-read on the finite vertex subtype `{v // v ∈ verts X}` (with
`Subtype`'s own linear order); -/
def resV {V : Type*} [LinearOrder V] (X : Finset (Finset V)) : Finset (Finset {v // v ∈ verts X}) :=
  X.image fun s => s.subtype (· ∈ verts X)

/-- `resV (memberK pres T)`. -/
noncomputable def memberKf (pres : ParaPres B W) (T : PVtx pres → PVtx pres) :
    Finset (Finset {A // A ∈ verts (memberK pres T)}) :=
  resV (memberK pres T)

/-- the faces of `K(P, T)` all of whose atoms lie over `O`. -/
noncomputable def orbPart (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
    (j : Fin pres.r) : Finset (Finset (AtomOf (PVtx pres))) :=
  (memberK pres T).filter fun A => ∀ a ∈ A, fibIdx a.val ⊆ {j, π j}

/-- `∑_j |B_j|` (`= |J|`). -/
def rankP (pres : ParaPres B W) : ℕ :=
  ∑ j, Fintype.card (pres.Q j).B

end Members

/-- a face `σ` of `CPF(W)` (`σ = ∅`
allowed: `P = W`), a presentation `pres` of `P = Stab_W(σ)` and a vertex map `T` on `CPF(P)` with
`IsV0Adm` (the members of ONE `W`, so "in the same W" is built in). -/
structure AIdxW {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) : Type 1 where
  /-- The face `σ` of `CPF(W)`. -/
  σ : Finset (CPFVtx B)
  /-- `σ` is a face of `CPF(W)`. -/
  hσ : σ ∈ cpf cs χ
  /-- The presentation of `P = Stab_W(σ)`. -/
  pres : ParaPres B W
  /-- The vertex map `T` on `CPF(P)`. -/
  T : PVtx pres → PVtx pres
  /-- `(P, T)` is v0-admissible in `W`. -/
  adm : IsV0Adm cs χ σ pres T

structure AIdx : Type 1 where
  /-- The ambient `W` (finite irreducible, with a bicolouring). -/
  amb : CoxFactor
  /-- The index in that ambient. -/
  idx : AIdxW amb.cs amb.chi

/-- its vertex SET (the atoms) as a finite subtype. -/
abbrev AV (i : AIdx) : Type :=
  {A // A ∈ verts (memberK i.idx.pres i.idx.T)}

noncomputable def AX (i : AIdx) : Finset (Finset (AV i)) :=
  memberKf i.idx.pres i.idx.T

def Ar (i : AIdx) : ℕ :=
  rankP i.idx.pres

section Target

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- "K(F, w) = K(W, F o w) with sigma = empty, P = W":
one factor, the ambient system itself, `y = 1`, `e = id`, `iota = id`. A plain definition. -/
def targetPres (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) : ParaPres B W where
  r := 1
  Q := fun _ => { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
  y := 1
  e := fun _ => id
  iota := fun _ => MonoidHom.id W

/-- `(0, v) ↦ (0, Tmap χ F w v)`. -/
noncomputable def targetT {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hirr : IsIrreducible M) (F : F16.Refl)
    (w : W) : PVtx (targetPres cs χ hirr) → PVtx (targetPres cs χ hirr) :=
  fun x => toLex ⟨(ofLex x).1, Tmap χ F w (ofLex x).2⟩

end Target

/--
A definition of record: -/
def PJ : Prop :=
  ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (s : Finset {A // A ∈ verts (memberK i.pres i.T)}),
    s ∈ memberKf i.pres i.T → s.Nonempty →
      ∃ j : AIdxW Wc.cs Wc.chi,
        rankP j.pres + (s.biUnion fun A => A.1.val).card = rankP i.pres ∧
          SimpIso (link (memberKf i.pres i.T) s) (memberKf j.pres j.T)

/-- for every finite irreducible `W`, bicolouring and `F ∈ {S, SR}`: -/
def JVTGT : Prop :=
  ∀ (Wc : CoxFactor) (F : F16.Refl),
    IsSimpAut (cpf Wc.cs Wc.chi) (Fx Wc.chi F) ∧
      (∀ u : Wc.G, ∀ v ∈ verts (cpf Wc.cs Wc.chi),
        Fx Wc.chi F (act Wc.cs u v) = act Wc.cs u (Fx Wc.chi F v)) ∧
      ∀ v ∈ verts (cpf Wc.cs Wc.chi), Fx Wc.chi F (Fx Wc.chi F v) = v

noncomputable def piece (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  orbitC (cpf Q.cs Q.chi) (pieceT Q F u δ)

inductive PieceKind
  | MRK01
  | MPURE
  | MPTW
  | MREF

/-- COV 1.3: else `F = id`: `F ∈ {S, SR}`: M-REF. -/
def pieceKind (Q : CoxFactor) (F : Option F16.Refl) (δ : Equiv.Perm Q.B) : PieceKind :=
  if Fintype.card Q.B ≤ 1 then PieceKind.MRK01
  else
    match F with
    | none => if δ = 1 then PieceKind.MPURE else PieceKind.MPTW
    | some _ => PieceKind.MREF

/-- the parameters (u, delta) are free: no type list, no ambient, no 'induced by N_W(P)' clause": -/
def InPStar {V : Type*} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  K = {∅} ∨ ∃ (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B),
    IsColDiag Q δ ∧ δ * δ = 1 ∧ SimpIso K (piece Q F u δ)

end F18
