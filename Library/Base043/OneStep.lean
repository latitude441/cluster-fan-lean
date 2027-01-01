/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic
public import Library.Base043.Shared
public import Library.Base043.Atom
public import Library.Base043.LinkLink
public import Library.Base043.Member
public import Library.Base043.Transport
public import Library.Base043.LinkIso
public import Library.Base001.Sphere
public import Library.Base016.Main
public import Library.Base018.JoinApi
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

namespace OneStep

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

/-- named hypothesis `hOne`. -/
theorem pj_step (hOne : OneAtom) (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi)
    (S : Finset (AtomOf (PVtx i.pres))) (hS : S ∈ memberK i.pres i.T) (Ao : AtomOf (PVtx i.pres))
    (hAo : Ao ∈ S) :
    ∃ (j1 : AIdxW Wc.cs Wc.chi) (S1 : Finset (AtomOf (PVtx j1.pres))),
      S1 ∈ memberK j1.pres j1.T ∧ S1.card < S.card ∧
        rankP j1.pres + (S.biUnion AtomOf.val).card = rankP i.pres + (S1.biUnion AtomOf.val).card ∧
          SimpIso (link (memberK i.pres i.T) S) (link (memberK j1.pres j1.T) S1) := by
  have hXi : IsComplex (cpfP i.pres) := F18.cpfP_isComplex i.pres
  have hKi : IsComplex (memberK i.pres i.T) := F18.memberK_isComplex i.pres i.T
  have hAov : Ao ∈ verts (memberK i.pres i.T) := F18.JoinApi.face_subset_verts _ hKi S hS hAo
  have ha : Ao.val ∈ atoms (cpfP i.pres) i.T := Member.atom_of_mem_verts_memberK i.pres i.T Ao hAov
  obtain ⟨haY, -, haT⟩ := F16.atoms_spec (cpfP i.pres) i.T Ao.val ha
  obtain ⟨j1, Ψ, hrank, hbij, hface, hT⟩ := hOne Wc i Ao.val ha
  have hY : IsComplex (link (cpfP i.pres) Ao.val) := F1.Sphere.isComplex_link _ _ hXi haY
  have hXj : IsComplex (cpfP j1.pres) := F18.cpfP_isComplex j1.pres
  have hTm : Set.MapsTo i.T ↑(verts (link (cpfP i.pres) Ao.val)) ↑(verts (link (cpfP i.pres) Ao.val)) :=
    LinkIso.mapsTo_verts_link (cpfP i.pres) i.T hXi i.adm.2.1 Ao.val haY haT
  obtain ⟨hφbij, hφface, hφcard⟩ := Transport.vmap_orbitC (link (cpfP i.pres) Ao.val) (cpfP j1.pres)
    i.T j1.T Ψ hY hXj hTm hbij hface hT
  have hOY : IsComplex (orbitC (link (cpfP i.pres) Ao.val) i.T) := F16.orbitC_isComplex _ _ hY
  have hOj : IsComplex (orbitC (cpfP j1.pres) j1.T) := F16.orbitC_isComplex _ _ hXj
  have hlk : link (memberK i.pres i.T) {Ao} = orbitC (link (cpfP i.pres) Ao.val) i.T :=
    Member.link_memberK_atom i.pres i.T Ao hAov
  have hsplit : {Ao} ∪ S.erase Ao = S := by
    rw [← Finset.insert_eq]
    exact Finset.insert_erase hAo
  have hdisj : Disjoint ({Ao} : Finset (AtomOf (PVtx i.pres))) (S.erase Ao) :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase Ao S)
  have hLL : link (memberK i.pres i.T) S =
      link (orbitC (link (cpfP i.pres) Ao.val) i.T) (S.erase Ao) := by
    rw [← hlk, LinkLink.link_link _ hKi _ _ hdisj, hsplit]
  have hS' : S.erase Ao ∈ orbitC (link (cpfP i.pres) Ao.val) i.T := by
    rw [← hlk, F1.Sphere.mem_link]
    refine ⟨hKi.2 S hS _ (Finset.erase_subset Ao S), hdisj.symm, ?_⟩
    rw [Finset.union_comm, hsplit]
    exact hS
  have hS'v : S.erase Ao ⊆ verts (orbitC (link (cpfP i.pres) Ao.val) i.T) :=
    F18.JoinApi.face_subset_verts _ hOY _ hS'
  have hinj : Set.InjOn (Shared.amap Ψ) ↑(S.erase Ao) :=
    hφbij.injOn.mono (Finset.coe_subset.2 hS'v)
  have hS1 : (S.erase Ao).image (Shared.amap Ψ) ∈ orbitC (cpfP j1.pres) j1.T := (hφface _ hS'v).1 hS'
  refine ⟨j1, (S.erase Ao).image (Shared.amap Ψ), hS1, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    exact Finset.card_erase_lt_of_mem hAo
  · have e1 : (S.biUnion AtomOf.val).card = ∑ A ∈ S, A.val.card :=
      Atom.card_biUnion_orbitC _ _ hXi S hS
    have e2 : (((S.erase Ao).image (Shared.amap Ψ)).biUnion AtomOf.val).card =
        ∑ B ∈ (S.erase Ao).image (Shared.amap Ψ), B.val.card :=
      Atom.card_biUnion_orbitC _ _ hXj _ hS1
    have e3 : ∑ B ∈ (S.erase Ao).image (Shared.amap Ψ), B.val.card =
        ∑ A ∈ S.erase Ao, (Shared.amap Ψ A).val.card := Finset.sum_image hinj
    have e4 : Ao.val.card + ∑ A ∈ S.erase Ao, A.val.card = ∑ A ∈ S, A.val.card :=
      Finset.add_sum_erase S (fun A : AtomOf (PVtx i.pres) => A.val.card) hAo
    have e5 : ∑ A ∈ S.erase Ao, (Shared.amap Ψ A).val.card = ∑ A ∈ S.erase Ao, A.val.card :=
      Finset.sum_congr rfl (fun A hA => hφcard A (hS'v hA))
    omega
  · rw [hLL]
    exact LinkIso.simpIso_link_of_vmap _ _ hOY hOj (Shared.amap Ψ) hφbij hφface _ hS'

end Exports

end OneStep

end F43
