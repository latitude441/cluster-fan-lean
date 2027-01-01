/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic
public import Library.Base001.Sphere
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base018.JoinApi
public import Library.Base043.Member
public import Library.Base043.Transport
public import Library.Base043.LinkLink
public import Library.Base043.Atom
public import Library.Base043.LinkIso
public import Library.Base043.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace PJRev

theorem pj_step_rev (hOne : OneAtomR) (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi)
    (S : Finset (AtomOf (PVtx i.pres))) (hS : S ∈ memberK i.pres i.T) (Ao : AtomOf (PVtx i.pres))
    (hAo : Ao ∈ S) :
    ∃ (j1 : AIdxW Wc.cs Wc.chi) (S1 : Finset (AtomOf (PVtx j1.pres))),
      S1 ∈ memberK j1.pres j1.T ∧ S1.card < S.card ∧
        rankP j1.pres + (S.biUnion AtomOf.val).card = rankP i.pres + (S1.biUnion AtomOf.val).card ∧
          SimpIso (link (memberK i.pres i.T) S) (link (memberK j1.pres j1.T) S1) := by
  have hXi : IsComplex (cpfP i.pres) := F18.cpfP_isComplex i.pres
  have hKi : IsComplex (memberK i.pres i.T) := F18.memberK_isComplex i.pres i.T
  have hAov : Ao ∈ verts (memberK i.pres i.T) := F18.JoinApi.face_subset_verts _ hKi S hS hAo
  have ha : Ao.val ∈ atoms (cpfP i.pres) i.T := F43.Member.atom_of_mem_verts_memberK i.pres i.T Ao hAov
  obtain ⟨haY, -, -⟩ := F16.atoms_spec (cpfP i.pres) i.T Ao.val ha
  obtain ⟨j1, Φ, hrank, hbij, hface, hT⟩ := hOne Wc i Ao.val ha
  have hY : IsComplex (link (cpfP i.pres) Ao.val) := F1.Sphere.isComplex_link _ _ hXi haY
  have hXj : IsComplex (cpfP j1.pres) := F18.cpfP_isComplex j1.pres
  have hTm : Set.MapsTo j1.T ↑(verts (cpfP j1.pres)) ↑(verts (cpfP j1.pres)) := j1.adm.2.1.1.mapsTo
  obtain ⟨hφbij, hφface, hφcard⟩ := F43.Transport.vmap_orbitC (cpfP j1.pres) (link (cpfP i.pres) Ao.val)
    j1.T i.T Φ hXj hY hTm hbij hface hT
  have hOY : IsComplex (orbitC (link (cpfP i.pres) Ao.val) i.T) := F16.orbitC_isComplex _ _ hY
  have hOj : IsComplex (orbitC (cpfP j1.pres) j1.T) := F16.orbitC_isComplex _ _ hXj
  have hlk : link (memberK i.pres i.T) {Ao} = orbitC (link (cpfP i.pres) Ao.val) i.T :=
    F43.Member.link_memberK_atom i.pres i.T Ao hAov
  have hsplit : {Ao} ∪ S.erase Ao = S := by
    rw [← Finset.insert_eq]
    exact Finset.insert_erase hAo
  have hdisj : Disjoint ({Ao} : Finset (AtomOf (PVtx i.pres))) (S.erase Ao) :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase Ao S)
  have hLL : link (memberK i.pres i.T) S =
      link (orbitC (link (cpfP i.pres) Ao.val) i.T) (S.erase Ao) := by
    rw [← hlk, F43.LinkLink.link_link _ hKi _ _ hdisj, hsplit]
  have hS' : S.erase Ao ∈ orbitC (link (cpfP i.pres) Ao.val) i.T := by
    rw [← hlk, F1.Sphere.mem_link]
    refine ⟨hKi.2 S hS _ (Finset.erase_subset Ao S), hdisj.symm, ?_⟩
    rw [Finset.union_comm, hsplit]
    exact hS
  have hS'v : S.erase Ao ⊆ verts (orbitC (link (cpfP i.pres) Ao.val) i.T) :=
    F18.JoinApi.face_subset_verts _ hOY _ hS'
  obtain ⟨S1, hS1sub, hS1img⟩ : ∃ S1 : Finset (AtomOf (PVtx j1.pres)),
      ↑S1 ⊆ (↑(verts (orbitC (cpfP j1.pres) j1.T)) : Set (AtomOf (PVtx j1.pres))) ∧
        S1.image (F43.Shared.amap Φ) = S.erase Ao := by
    rw [← Finset.subset_set_image_iff, hφbij.image_eq]
    exact Finset.coe_subset.2 hS'v
  have hS1v : S1 ⊆ verts (orbitC (cpfP j1.pres) j1.T) := Finset.coe_subset.1 hS1sub
  have hinj : Set.InjOn (F43.Shared.amap Φ) ↑S1 := hφbij.injOn.mono hS1sub
  have hS1 : S1 ∈ orbitC (cpfP j1.pres) j1.T := by
    rw [hφface S1 hS1v, hS1img]
    exact hS'
  refine ⟨j1, S1, hS1, ?_, ?_, ?_⟩
  · have hc : S1.card = (S.erase Ao).card := by
      rw [← hS1img, Finset.card_image_of_injOn hinj]
    rw [hc]
    exact Finset.card_erase_lt_of_mem hAo
  · have e1 : (S.biUnion AtomOf.val).card = ∑ A ∈ S, A.val.card :=
      F43.Atom.card_biUnion_orbitC _ _ hXi S hS
    have e2 : (S1.biUnion AtomOf.val).card = ∑ B ∈ S1, B.val.card :=
      F43.Atom.card_biUnion_orbitC _ _ hXj _ hS1
    have e3 : ∑ A ∈ S.erase Ao, A.val.card = ∑ B ∈ S1, (F43.Shared.amap Φ B).val.card := by
      rw [← hS1img, Finset.sum_image hinj]
    have e4 : Ao.val.card + ∑ A ∈ S.erase Ao, A.val.card = ∑ A ∈ S, A.val.card :=
      Finset.add_sum_erase S (fun A : AtomOf (PVtx i.pres) => A.val.card) hAo
    have e5 : ∑ B ∈ S1, (F43.Shared.amap Φ B).val.card = ∑ B ∈ S1, B.val.card :=
      Finset.sum_congr rfl (fun B hB => hφcard B (hS1v hB))
    omega
  · rw [hLL, ← hS1img]
    exact F16.Glue.simpIso_symm _ _
      (F43.LinkIso.simpIso_link_of_vmap _ _ hOj hOY (F43.Shared.amap Φ) hφbij hφface _ hS1)

theorem pj_memberK_rev (hOne : OneAtomR) (Wc : CoxFactor) :
    ∀ (n : ℕ) (i : AIdxW Wc.cs Wc.chi) (S : Finset (AtomOf (PVtx i.pres))), S.card = n →
      S ∈ memberK i.pres i.T →
        ∃ j : AIdxW Wc.cs Wc.chi, rankP j.pres + (S.biUnion AtomOf.val).card = rankP i.pres ∧
          SimpIso (link (memberK i.pres i.T) S) (memberK j.pres j.T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i S hn hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨Ao, hAo⟩
    · subst h0
      refine ⟨i, by simp, ?_⟩
      rw [F1.Sphere.link_empty]
      exact F16.Glue.simpIso_refl _ (F18.memberK_isComplex i.pres i.T)
    · obtain ⟨j1, S1, hS1, hlt, hrk, hiso⟩ := pj_step_rev hOne Wc i S hS Ao hAo
      obtain ⟨j, hrkj, hisoj⟩ := ih S1.card (lt_of_lt_of_eq hlt hn) j1 S1 rfl hS1
      exact ⟨j, by omega, F16.Glue.simpIso_trans _ _ _ hiso hisoj⟩

/--
Proof to port: count 0. -/
theorem pj_of_oneAtomR (hOne : OneAtomR) : PJ := by
  intro Wc i s hs hne
  have hX : IsComplex (memberK i.pres i.T) := F18.memberK_isComplex i.pres i.T
  obtain ⟨hall, hbij, hface⟩ := F43.LinkIso.vmap_resV (memberK i.pres i.T) hX
  have hsv : s ⊆ verts (resV (memberK i.pres i.T)) := fun u _ => hall u
  have hS : s.image Subtype.val ∈ memberK i.pres i.T := (hface s hsv).1 hs
  obtain ⟨j, hrk, hiso⟩ := pj_memberK_rev hOne Wc _ i (s.image Subtype.val) rfl hS
  refine ⟨j, ?_, ?_⟩
  · rw [Finset.image_biUnion] at hrk
    exact hrk
  · have h1 : SimpIso (link (memberKf i.pres i.T) s) (link (memberK i.pres i.T) (s.image Subtype.val)) :=
      F43.LinkIso.simpIso_link_of_vmap (resV (memberK i.pres i.T)) (memberK i.pres i.T)
        (F18.memberKf_spec i.pres i.T).1 hX Subtype.val hbij hface s hs
    exact F16.Glue.simpIso_trans _ _ _ h1
      (F16.Glue.simpIso_trans _ _ _ hiso (F18.memberKf_spec j.pres j.T).2.2)

end PJRev

end F65
