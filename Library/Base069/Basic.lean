/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F69

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Vocab

variable (Q : CoxFactor)

/-- The one-factor target presentation of the factor `Q` (`σ = ∅`, `P = W`). -/
abbrev tP : ParaPres Q.B Q.G :=
  targetPres Q.cs Q.chi Q.irr

/-- A vertex map of `CPF(Q)` lifted to the one-factor join `PVtx (tP Q)`, `(0, v) ↦ (0, T v)`. -/
noncomputable def liftT (T : CPFVtx Q.B → CPFVtx Q.B) : PVtx (tP Q) → PVtx (tP Q) :=
  fun x => toLex ⟨(ofLex x).1, T (ofLex x).2⟩

/-- **The vertex map** `T = F ∘ u ∘ δ` of the twisted member, lifted. -/
noncomputable abbrev TL (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) : PVtx (tP Q) → PVtx (tP Q) :=
  liftT Q (pieceT Q (some F) u δ)

/-- Auxiliary statement. -/
noncomputable def memK (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    Finset (Finset (AtomOf (PVtx (tP Q)))) :=
  memberK (tP Q) (TL Q F u δ)

/-- Auxiliary statement. -/
noncomputable def eigL (u : Q.G) (δ : Equiv.Perm Q.B) : PVtx (tP Q) → ℝ → Prop :=
  fun x ε => F39.eigH Q u δ (ofLex x).2 ε

/-- an atom of `K(F, k)` that is one vertex `(α, y)`, `y ∈ Fix(k)`. -/
def IsKA (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (A : AtomOf (PVtx (tP Q))) : Prop :=
  A ∈ verts (memK Q F u δ) ∧ F39.HasKind (TL Q F u δ) (eigL Q u δ) A.val F39.Kind.A

/-- an atom of `K(F, k)` that is one vertex `(β, z)`, `z ∈ Fix(-k)`. -/
def IsKB (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (A : AtomOf (PVtx (tP Q))) : Prop :=
  A ∈ verts (memK Q F u δ) ∧ F39.HasKind (TL Q F u δ) (eigL Q u δ) A.val F39.Kind.B

/-- every atom of `K(F, k)` is ONE vertex. -/
def CapFree (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) : Prop :=
  ∀ A ∈ verts (memK Q F u δ), A.val.card = 1

/-- `σ(g)` of the factor's geometric representation. -/
noncomputable abbrev sig (g : Q.G) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation Q.cs g

/-- The canonical bilinear form `B(·, ·)` of the factor. -/
noncomputable abbrev bf : LinearMap.BilinForm ℝ (Q.B →₀ ℝ) :=
  F16.CoxeterMatrix.geometricForm Q.M

/-- **`k = u δ` as a linear map** on `V = B →₀ ℝ`: `v ↦ σ(u)(δ v)`. -/
noncomputable def kL (u : Q.G) (δ : Equiv.Perm Q.B) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (sig Q u).comp (Finsupp.lmapDomain ℝ ℝ ⇑δ)

/-- `e+ = dim Fix(k)`. -/
noncomputable def ePlus (u : Q.G) (δ : Equiv.Perm Q.B) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (kL Q u δ - LinearMap.id))

/-- `e- = dim Fix(-k)`. -/
noncomputable def eMinus (u : Q.G) (δ : Equiv.Perm Q.B) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (kL Q u δ + LinearMap.id))

/-- `y` on the ray of the Coxeter-complex vertex `(g, t)` (`y ∈ σ(g) ℝ_{>0} ω_t`). -/
def OnRay (g : Q.G) (t : Q.B) (y : Q.B →₀ ℝ) : Prop :=
  (∀ j, j ≠ t → bf Q (simpleRoot j) (sig Q g⁻¹ y) = 0) ∧ 0 < bf Q (simpleRoot t) (sig Q g⁻¹ y)

/-- Two Coxeter-complex vertices are the same vertex (same ray). -/
def SameVtx (g : Q.G) (t : Q.B) (g' : Q.G) (t' : Q.B) : Prop :=
  ∀ y, OnRay Q g t y ↔ OnRay Q g' t' y

/-- `σ(g) V_K^⊥ = Fix(k)`. -/
def IsFrame (u : Q.G) (δ : Equiv.Perm Q.B) (g : Q.G) (K : Finset Q.B) : Prop :=
  ∀ v, kL Q u δ v = v ↔ ∀ j ∈ K, bf Q (simpleRoot j) (sig Q g⁻¹ v) = 0

/-- facets `(g, K)`, `(g', K')` sharing the ridge `G - {x} = G' - {x'}`. -/
def RidgePair (g : Q.G) (K : Finset Q.B) (a : Q.B) (g' : Q.G) (K' : Finset Q.B) (a' : Q.B) : Prop :=
  (∀ t, t ∉ K → t ≠ a → ∃ t', t' ∉ K' ∧ t' ≠ a' ∧ SameVtx Q g t g' t') ∧
    (∀ t', t' ∉ K' → t' ≠ a' → ∃ t, t ∉ K ∧ t ≠ a ∧ SameVtx Q g t g' t') ∧
    ¬ SameVtx Q g a g' a'

/-- An atom that is ONE vertex whose point lies on the ray of `(g, t)`. -/
def AtomAt (g : Q.G) (t : Q.B) (A : AtomOf (PVtx (tP Q))) : Prop :=
  ∃ v : PVtx (tP Q), A.val = {v} ∧ OnRay Q g t (ofLex v).2.pt

/-- The atom `A` is one vertex with label (root) `-α_i`. -/
def LabelNeg (A : AtomOf (PVtx (tP Q))) (i : Q.B) : Prop :=
  ∃ v : PVtx (tP Q), A.val = {v} ∧ (ofLex v).2.root = -simpleRoot i

/-- some facet frame exists. -/
def IsFlat (u : Q.G) (δ : Equiv.Perm Q.B) : Prop :=
  ∃ (g : Q.G) (K : Finset Q.B), IsFrame Q u δ g K

/-- Auxiliary statement. -/
def IsA3Path {m : ℕ} (p : Fin m → Q.B) : Prop :=
  Function.Injective p ∧
    ∀ a b : Fin m, a ≠ b →
      Q.M (p a) (p b) = if (a.val + 1 = b.val ∨ b.val + 1 = a.val) then 3 else 2

/-- `V_J = span{α_j : j ∈ J}` for `J = range p`. -/
noncomputable def VJ {m : ℕ} (p : Fin m → Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ (Set.range fun a => simpleRoot (p a))

/-- Auxiliary statement. -/
def IsCompOf (K K1 : Finset Q.B) : Prop :=
  K1 ⊆ K ∧ ∀ i ∈ K1, ∀ j ∈ K, j ∉ K1 → Q.M i j = 2

/-- Auxiliary statement. -/
def HypE2 (u : Q.G) (δ : Equiv.Perm Q.B) : Prop :=
  ∃ (g : Q.G) (K : Finset Q.B) (m : ℕ) (p : Fin m → Q.B),
    IsFrame Q u δ g K ∧ IsA3Path Q p ∧ Odd m ∧
      IsCompOf Q K (Finset.univ.image p) ∧ (∀ a, δ (p a) = p a) ∧
      (∀ z, kL Q u δ z = -z → sig Q g⁻¹ z ∈ VJ Q p)

open Classical in
/-- The connected component of `X ⊆ B` containing `a` (`m ≠ 2` adjacency inside `X`). -/
noncomputable def comp (X : Finset Q.B) (a : Q.B) : Finset Q.B :=
  X.filter fun b => Relation.ReflTransGen (fun i j => i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) a b

open Classical in
/-- Auxiliary statement. -/
def IsPathSet (C : Finset Q.B) : Prop :=
  ∀ b ∈ C, (C.filter fun c => c ≠ b ∧ Q.M b c ≠ 2).card ≤ 2

/-- the c1 half of r86's LC(j): -/
def C1 (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (j : Q.B) : Prop :=
  ∀ Z : AtomOf (PVtx (tP Q)), IsKB Q F u δ Z → ∀ v : PVtx (tP Q), Z.val = {v} → (ofLex v).2.root j = 0

/-- the frame part of `HypE2`:  `HypE2 Q u δ` unfolds to
`∃ g K, IsFrame Q u δ g K ∧ IsE2Frame Q u δ g K`. -/
def IsE2Frame (u : Q.G) (δ : Equiv.Perm Q.B) (g : Q.G) (K : Finset Q.B) : Prop :=
  ∃ (m : ℕ) (p : Fin m → Q.B),
    IsA3Path Q p ∧ Odd m ∧ IsCompOf Q K (Finset.univ.image p) ∧ (∀ a, δ (p a) = p a) ∧
      (∀ z, kL Q u δ z = -z → sig Q g⁻¹ z ∈ VJ Q p)

/-- ONE
component: the l-component of the frame `(g, K)` contains a moved node -- some `s` with `δ s ≠ s` and `σ(g)⁻¹ l ⊆ V_{comp K s}`. -/
def IsCaseI (u : Q.G) (δ : Equiv.Perm Q.B) (g : Q.G) (K : Finset Q.B) : Prop :=
  ∃ s, δ s ≠ s ∧
    ∀ z, kL Q u δ z = -z → sig Q g⁻¹ z ∈ Submodule.span ℝ ((fun j => simpleRoot j) '' (comp Q K s : Set Q.B))

end Vocab

end F69
