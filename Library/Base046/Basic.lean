/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic
public import Library.Base039.Basic
public import Library.Base043.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F46

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **The design's family of kind sets** ("X containing C",
verbatim): -/
def DesignFam : Set (Set F39.Kind) :=
  {X | F39.Kind.C ∈ X}

def KindLVFam : Set (Set F39.Kind) :=
  {{F39.Kind.B, F39.Kind.C}, {F39.Kind.A, F39.Kind.C}}

/-- **An eigen datum of an index of `A_v0`**: -/
def IsEigA3 (i : AIdx) (u : ∀ j, (i.idx.pres.Q j).G) (δ : ∀ j, Equiv.Perm (i.idx.pres.Q j).B) : Prop :=
  ∀ j, (∀ v ∈ verts (cpf (i.idx.pres.Q j).cs (i.idx.pres.Q j).chi),
      (ofLex (i.idx.T (toLex ⟨j, v⟩))).1 = j) →
    ∃ (F : Option F16.Refl) (m : i.amb.G),
      IsColDiag (i.idx.pres.Q j) (δ j) ∧ δ j * δ j = 1 ∧
        m ∈ Subgroup.normalizer (stabF i.amb.cs i.idx.σ : Set i.amb.G) ∧
        (∀ b, m * i.idx.pres.iota j ((i.idx.pres.Q j).cs.simple b) * m⁻¹ =
          i.idx.pres.iota j ((i.idx.pres.Q j).cs.simple (δ j b))) ∧
        ∀ v ∈ verts (cpf (i.idx.pres.Q j).cs (i.idx.pres.Q j).chi),
          i.idx.T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (i.idx.pres.Q j) F (u j) (δ j) v⟩

/-- **A sign vector**: one sign `ζ_j = ±1` per factor. -/
def IsSign {n : ℕ} (ζ : Fin n → ℝ) : Prop :=
  ∀ j, ζ j = 1 ∨ ζ j = -1

/-- **The signed eigen datum** `h_j = ζ_j σ(u_j) ∘ δ_j`:
`eigS pres u δ ζ x ε` iff `eigP pres u δ x (ζ_j * ε)` for the vertex `x` over factor `j`. -/
noncomputable def eigS {B W : Type} [Group W] (pres : ParaPres B W) (u : ∀ j, (pres.Q j).G)
    (δ : ∀ j, Equiv.Perm (pres.Q j).B) (ζ : Fin pres.r → ℝ) : PVtx pres → ℝ → Prop :=
  fun x ε => F39.eigP pres u δ x (ζ (ofLex x).1 * ε)

structure KIdx (𝒳 : Set (Set F39.Kind)) : Type 1 where
  /-- the member's index in `A_v0` -/
  i : AIdx
  /-- the eigen datum: `u_j` -/
  u : ∀ j, (i.idx.pres.Q j).G
  /-- the eigen datum: `δ_j` -/
  δ : ∀ j, Equiv.Perm (i.idx.pres.Q j).B

  hE : IsEigA3 i u δ
  /-- the signs of the datum, one per factor -/
  ζ : Fin i.idx.pres.r → ℝ
  /-- every `ζ_j` is `±1` -/
  hζ : IsSign ζ
  /-- the set of kinds -/
  X : Set F39.Kind
  /-- `X` is in the family -/
  hX : X ∈ 𝒳

/-- The eigen datum of the index: the signed datum `eigS`. -/
noncomputable def KE {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : PVtx k.i.idx.pres → ℝ → Prop :=
  eigS k.i.idx.pres k.u k.δ k.ζ

/-- the induced subcomplex on the atoms of kinds in X". **`K_i[X]`**
on the atoms: -/
noncomputable def KS {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : Finset (Finset (AtomOf (PVtx k.i.idx.pres))) :=
  F39.kindSel (memberK k.i.idx.pres k.i.idx.T) k.i.idx.T (KE k) k.X

/-- The vertex type of the family member of index `k`: its vertex
SET as a finite subtype. -/
abbrev KV {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : Type :=
  {A // A ∈ verts (KS k)}

noncomputable def KX {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : Finset (Finset (KV k)) :=
  resV (KS k)

def Kr {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : ℕ :=
  Ar k.i

/-- **The exchange of the two signs of
fixed atoms**: `A ↦ B`, `B ↦ A`, `C ↦ C`. -/
def kindSwap : F39.Kind → F39.Kind
  | F39.Kind.A => F39.Kind.B
  | F39.Kind.B => F39.Kind.A
  | F39.Kind.C => F39.Kind.C

def PJE : Prop :=
  ∀ (i : AIdx) (u : ∀ j, (i.idx.pres.Q j).G) (δ : ∀ j, Equiv.Perm (i.idx.pres.Q j).B)
    (ζ : Fin i.idx.pres.r → ℝ), IsEigA3 i u δ → IsSign ζ →
    ∀ s ∈ memberK i.idx.pres i.idx.T, s.Nonempty →
      ∃ (j : AIdxW i.amb.cs i.amb.chi) (u' : ∀ l, (j.pres.Q l).G) (δ' : ∀ l, Equiv.Perm (j.pres.Q l).B)
        (ζ' : Fin j.pres.r → ℝ) (Ψ : PVtx i.idx.pres → PVtx j.pres),
        IsEigA3 ⟨i.amb, j⟩ u' δ' ∧ IsSign ζ' ∧
          rankP j.pres + (s.biUnion AtomOf.val).card = rankP i.idx.pres ∧
          Set.MapsTo i.idx.T ↑(verts (link (cpfP i.idx.pres) (s.biUnion AtomOf.val)))
            ↑(verts (link (cpfP i.idx.pres) (s.biUnion AtomOf.val))) ∧
          Set.BijOn Ψ ↑(verts (link (cpfP i.idx.pres) (s.biUnion AtomOf.val))) ↑(verts (cpfP j.pres)) ∧
          (∀ t ⊆ verts (link (cpfP i.idx.pres) (s.biUnion AtomOf.val)),
            t ∈ link (cpfP i.idx.pres) (s.biUnion AtomOf.val) ↔ t.image Ψ ∈ cpfP j.pres) ∧
          (∀ v ∈ verts (link (cpfP i.idx.pres) (s.biUnion AtomOf.val)), Ψ (i.idx.T v) = j.T (Ψ v)) ∧
          ∀ v ∈ verts (link (cpfP i.idx.pres) (s.biUnion AtomOf.val)), i.idx.T v = v → ∀ ε : ℝ,
            eigS j.pres u' δ' ζ' (Ψ v) ε ↔ eigS i.idx.pres u δ ζ v ε

end F46
