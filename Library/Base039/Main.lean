/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic
public import Library.Base039.Shared
public import Library.Base039.Sel
public import Library.Base039.Vtx
public import Library.Base039.LinkSel
public import Library.Base039.AtomLink
public import Library.Base039.Disj
public import Library.Base039.Restrict
public import Library.Base016.Main
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Core1

variable {V : Type*} [LinearOrder V]

/-- for a complex `K`, a face of `K[X]` is a face of `K` all of whose vertices (atoms) have a kind in `X`. -/
theorem mem_kindSel (K : Finset (Finset (AtomOf V))) (hK : IsComplex K) (T : V → V) (E : V → ℝ → Prop)
    (X : Set Kind) (s : Finset (AtomOf V)) :
    s ∈ kindSel K T E X ↔ s ∈ K ∧ ∀ a ∈ s, ∃ k ∈ X, HasKind T E a.val k := by
  exact F39.Sel.mem_kindSel K hK T E X s

/-- `K[X] ⊆ K` (no hypothesis). -/
theorem kindSel_subset (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (X : Set Kind) :
    kindSel K T E X ⊆ K := by
  exact F39.Sel.kindSel_subset K T E X

/-- `K[X]` is a complex for every complex `K`. -/
theorem kindSel_isComplex (K : Finset (Finset (AtomOf V))) (hK : IsComplex K) (T : V → V)
    (E : V → ℝ → Prop) (X : Set Kind) : IsComplex (kindSel K T E X) := by
  exact F39.Sel.kindSel_isComplex K hK T E X

/-- the selection is monotone in the set of kinds, `X ⊆ X'` gives
`K[X] ⊆ K[X']` (no hypothesis). -/
theorem kindSel_mono (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) {X X' : Set Kind}
    (h : X ⊆ X') : kindSel K T E X ⊆ kindSel K T E X' := by
  exact F39.Sel.kindSel_mono K T E h

/-- `Φ(∅) = P(K)` (no hypothesis: `lk_K(∅) = K`). -/
theorem phi_empty (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) :
    Phi K T E ∅ = posPart K T E := by
  exact F39.Sel.phi_empty K T E

/-- `depth(K) ≥ 0` (no hypothesis:
`P(K) ⊆ K`). -/
theorem depth_nonneg (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) :
    0 ≤ depth K T E := by
  exact F39.Sel.depth_nonneg K T E

/-- '2-orbit', 'fixed with w y = y', 'fixed with
w y = -y' are properties of the orbit": on an atom `α` of a complex `Y` under `T`, `α` has kind `C` iff it has
two vertices, kind `A` iff `α = {v}` with `v` fixed by `T` and its point in `Fix(h)`, kind `B` iff `α = {v}`
with `v` fixed by `T` and its point in `Fix(-h)` (every `T`, every eigen datum `E`). -/
theorem hasKind_atom (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (E : V → ℝ → Prop)
    (α : Finset V) (hα : α ∈ atoms Y T) :
    (HasKind T E α Kind.C ↔ α.card = 2) ∧
      (HasKind T E α Kind.A ↔ ∃ v, α = {v} ∧ T v = v ∧ E v 1) ∧
      (HasKind T E α Kind.B ↔ ∃ v, α = {v} ∧ T v = v ∧ E v (-1)) := by
  exact F39.Vtx.hasKind_atom Y hY T E α hα

/-- for a complex `K` and a face `σ` of `K[X]`, `lk_{K[X]}(σ) = (lk_K σ)[X]`. -/
theorem link_kindSel (K : Finset (Finset (AtomOf V))) (hK : IsComplex K) (T : V → V) (E : V → ℝ → Prop)
    (X : Set Kind) (σ : Finset (AtomOf V)) (hσ : σ ∈ kindSel K T E X) :
    link (kindSel K T E X) σ = kindSel (link K σ) T E X := by
  exact F39.LinkSel.link_kindSel K hK T E X σ hσ

/-- are unchanged": for a complex `Y`, every `T` and every `τ`, the atoms of `lk_Y(τ)` under `T` are the
atoms of `Y` disjoint from `τ` whose union with `τ` is a face of `Y`. -/
theorem atoms_link (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (τ : Finset V) :
    atoms (link Y τ) T = (atoms Y T).filter fun α => Disjoint α τ ∧ α ∪ τ ∈ Y := by
  exact F39.AtomLink.atoms_link Y hY T τ

end Core1

section Core2

variable {V : Type*} [LinearOrder V]

/-- two distinct atoms of a complex `Y` under any `T` are
disjoint. -/
theorem atoms_disjoint (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (α β : Finset V)
    (hα : α ∈ atoms Y T) (hβ : β ∈ atoms Y T) (hne : α ≠ β) : Disjoint α β := by
  exact F39.Disj.atoms_disjoint Y hY T α β hα hβ hne

end Core2

section Core2

variable {V : Type*} [LinearOrder V]

/-- hence for every eigen datum `E` and every set of kinds `X` the
selection `K[X]` of the link is that of the orbit complex of the link (every kind is unchanged). -/
theorem link_orbitC (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (σ : Finset (AtomOf V))
    (hσ : σ ∈ orbitC Y T) :
    link (orbitC Y T) σ = orbitC (link Y (σ.biUnion AtomOf.val)) T ∧
      ∀ (E : V → ℝ → Prop) (X : Set Kind),
        kindSel (link (orbitC Y T) σ) T E X = kindSel (orbitC (link Y (σ.biUnion AtomOf.val)) T) T E X := by
  exact F39.Restrict.link_orbitC Y hY T σ hσ

end Core2

/-- for every finite `W`, bicolouring, `F`,
`w` and face `σ` of `K(F, w)`, `lk_{K(F, w)}(σ) = O_{F ∘ w}(lk_{CPF(W)}(⋃σ))`. -/
theorem link_Kfw {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (F : Refl) (w : W) (σ : Finset (AtomOf (CPFVtx B))) (hσ : σ ∈ Kfw cs χ F w) :
    link (Kfw cs χ F w) σ = orbitC (link (cpf cs χ) (σ.biUnion AtomOf.val)) (Tmap χ F w) := by
  exact (F39.link_orbitC (cpf cs χ) (F16.cpf_isComplex cs χ) (Tmap χ F w) σ hσ).1

/-- for every presentation `pres`, every
vertex map `T` on `CPF(P)` and face `σ` of `K(P, T)`, `lk_{K(P, T)}(σ) = O_T(lk_{CPF(P)}(⋃σ))`. -/
theorem link_memberK {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (σ : Finset (AtomOf (PVtx pres))) (hσ : σ ∈ memberK pres T) :
    link (memberK pres T) σ = orbitC (link (cpfP pres) (σ.biUnion AtomOf.val)) T := by
  exact (F39.link_orbitC (cpfP pres) (F18.cpfP_isComplex pres) T σ hσ).1

end F39
