/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic
public import Library.Base043.Shared
public import Library.Base043.Atom
public import Library.Base043.LinkLink
public import Library.Base043.LinkOrbit
public import Library.Base043.Member
public import Library.Base043.Transport
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base043.StepZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section General

variable {V : Type*} [LinearOrder V]

/-- u A_r": two distinct atoms of a complex under any vertex map are disjoint. -/
theorem atoms_disjoint (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) {a b : Finset V}
    (ha : a ∈ atoms Y T) (hb : b ∈ atoms Y T) (hab : a ≠ b) : Disjoint a b := by
  exact Atom.atoms_disjoint Y T hY ha hb hab

/-- the number of vertices of the union `τ = ⋃ s` of a face `s` of `O_T(Y)` is
the sum of the sizes of its atoms. -/
theorem card_biUnion_orbitC (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) (s : Finset (AtomOf V))
    (hs : s ∈ orbitC Y T) : (s.biUnion AtomOf.val).card = ∑ A ∈ s, A.val.card := by
  exact Atom.card_biUnion_orbitC Y T hY s hs

/-- for a complex
`K` and disjoint `s`, `t`: `lk_{lk_K(s)}(t) = lk_K(s ∪ t)`. -/
theorem link_link (K : Finset (Finset V)) (hK : IsComplex K) (s t : Finset V) (hst : Disjoint s t) :
    link (link K s) t = link K (s ∪ t) := by
  exact LinkLink.link_link K hK s t hst

/-- for a complex `Y`, any vertex map `T` and a face `s` of `O_T(Y)`, the link of `s` in `O_T(Y)` is the
orbit complex of the link of `τ = ⋃ s` in `Y`, with the same `T` (equality of `Finset`s of atom sets). -/
theorem link_orbitC (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) (s : Finset (AtomOf V))
    (hs : s ∈ orbitC Y T) : link (orbitC Y T) s = orbitC (link Y (s.biUnion AtomOf.val)) T := by
  exact LinkOrbit.link_orbitC Y T hY s hs

/-- the link of a vertex `{A}`
(an atom `a = A.val`) of `K(P, T) = memberK pres T` is the orbit complex of `lk_{CPF(P)}(a)` under the same `T`. -/
theorem link_memberK_atom {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (A : AtomOf (PVtx pres)) (hA : A ∈ verts (memberK pres T)) :
    link (memberK pres T) {A} = orbitC (link (cpfP pres) A.val) T := by
  exact Member.link_memberK_atom pres T A hA

/-- the
domain of `OneAtom`: a vertex of a member is an atom of `(CPF(P), T)`. -/
theorem atom_of_mem_verts_memberK {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (A : AtomOf (PVtx pres)) (hA : A ∈ verts (memberK pres T)) : A.val ∈ atoms (cpfP pres) T := by
  exact Member.atom_of_mem_verts_memberK pres T A hA

/-- if `T` maps the vertices of `Y` into
themselves and `Ψ` is a simplicial isomorphism from `Y` onto `Y'` (vertex sets bijectively, faces iff) with
`Ψ ∘ T = T' ∘ Ψ` on the vertices of `Y`, then `O_T(Y) ≅ O_{T'}(Y')`. -/
theorem orbitC_transport {V' : Type*} [LinearOrder V'] (Y : Finset (Finset V)) (Y' : Finset (Finset V'))
    (T : V → V) (T' : V' → V') (Ψ : V → V') (hY : IsComplex Y) (hY' : IsComplex Y')
    (hTm : Set.MapsTo T ↑(verts Y) ↑(verts Y))
    (hbij : Set.BijOn Ψ ↑(verts Y) ↑(verts Y'))
    (hface : ∀ t ⊆ verts Y, t ∈ Y ↔ t.image Ψ ∈ Y')
    (hT : ∀ v ∈ verts Y, Ψ (T v) = T' (Ψ v)) :
    SimpIso (orbitC Y T) (orbitC Y' T') := by
  obtain ⟨hbij', hface', -⟩ := Transport.vmap_orbitC Y Y' T T' Ψ hY hY' hTm hbij hface hT
  exact Shared.simpIso_of_vmap (orbitC Y T) (orbitC Y' T') (F16.orbitC_isComplex Y T hY)
    (F16.orbitC_isComplex Y' T' hY') (Shared.amap Ψ) hbij' hface'

end General

/-- induction on the number r of atoms of tau ... (b):  Named hypothesis: -/
theorem pj_of (hOne : OneAtom) : PJ := by
  exact StepZero.pj_of hOne

/--
`OneAtom` implies (J<) for `A_v0` with index rank `rank P`.  Named hypothesis: `hOne` (as `pj_of`). -/
theorem jLess_of_oneAtom (hOne : OneAtom) : JLess AV AX Ar := by
  exact F18.jLess_of_PJ (pj_of hOne)

end F43
