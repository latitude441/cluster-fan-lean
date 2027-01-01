/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base046.Basic
public import Library.Base046.Fam
public import Library.Base046.Trans
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base039.Main
public import Library.Base043.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F46

namespace KindM

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The link of a face of a complex is a complex. -/
theorem link_isComplex' {V : Type*} [LinearOrder V] (K : Finset (Finset V)) (hK : IsComplex K) (s : Finset V)
    (hs : s ∈ K) : IsComplex (link K s) := by
  refine ⟨?_, ?_⟩
  · simp only [link, Finset.mem_filter]
    exact ⟨hK.1, Finset.disjoint_empty_left s, by simpa using hs⟩
  · intro t ht t' ht'
    simp only [link, Finset.mem_filter] at ht ⊢
    obtain ⟨htK, hdis, hun⟩ := ht
    exact ⟨hK.2 t htK t' ht', Finset.disjoint_of_subset_left ht' hdis,
      hK.2 _ hun _ (Finset.union_subset_union ht' (Finset.Subset.refl _))⟩

theorem card_tau_pos {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (s : Finset (AtomOf (PVtx pres))) (hs : s ∈ memberK pres T) (hne : s.Nonempty) :
    0 < (s.biUnion AtomOf.val).card := by
  obtain ⟨A, hA⟩ := hne
  have hK := memberK_isComplex pres T
  have hAv : A ∈ verts (memberK pres T) := by
    unfold verts
    simp only [Finset.mem_filter, Finset.mem_biUnion, id]
    exact ⟨⟨s, hs, hA⟩, hK.2 s hs {A} (Finset.singleton_subset_iff.2 hA)⟩
  have hat := F43.atom_of_mem_verts_memberK pres T A hAv
  obtain ⟨-, hne', -⟩ := atoms_spec (cpfP pres) T A.val hat
  exact Finset.card_pos.2 (hne'.mono (Finset.subset_biUnion_of_mem AtomOf.val hA))

theorem biUnion_mem_of_mem_orbitC {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (s : Finset (AtomOf V)) (hs : s ∈ orbitC Y T) : s.biUnion AtomOf.val ∈ Y := by
  unfold orbitC at hs
  exact (Finset.mem_filter.1 hs).2

section Exports

theorem jLess_kind (𝒳 : Set (Set F39.Kind)) (hP : PJE) : JLess (@KV 𝒳) (@KX 𝒳) (@Kr 𝒳) := by
  intro k s hs hne
  obtain ⟨t, ht, hcard, hlk⟩ := Fam.link_KX k s hs
  have htne : t.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Finset.card_pos.2 hne
  have htK : t ∈ F39.kindSel (memberK k.i.idx.pres k.i.idx.T) k.i.idx.T (KE k) k.X := ht
  have htM : t ∈ memberK k.i.idx.pres k.i.idx.T := F39.kindSel_subset _ _ _ _ htK
  obtain ⟨j, u', δ', ζ', Ψ, hE', hζ', hrank, hTm, hbij, hface, hT, hEc⟩ :=
    hP k.i k.u k.δ k.ζ k.hE k.hζ t htM htne

  let k' : KIdx 𝒳 := ⟨⟨k.i.amb, j⟩, u', δ', hE', ζ', hζ', k.X, k.hX⟩
  have hcpx : IsComplex (cpfP k.i.idx.pres) := cpfP_isComplex _
  have htau : t.biUnion AtomOf.val ∈ cpfP k.i.idx.pres :=
    biUnion_mem_of_mem_orbitC (cpfP k.i.idx.pres) k.i.idx.T t htM
  have hL : IsComplex (link (cpfP k.i.idx.pres) (t.biUnion AtomOf.val)) := link_isComplex' _ hcpx _ htau
  have h1 : link (KS k) t =
      F39.kindSel (orbitC (link (cpfP k.i.idx.pres) (t.biUnion AtomOf.val)) k.i.idx.T) k.i.idx.T (KE k) k.X := by
    have e1 := F39.link_kindSel (memberK k.i.idx.pres k.i.idx.T) (memberK_isComplex _ _) k.i.idx.T (KE k) k.X t htK
    have e2 := F39.link_memberK k.i.idx.pres k.i.idx.T t htM
    show link (F39.kindSel (memberK k.i.idx.pres k.i.idx.T) k.i.idx.T (KE k) k.X) t = _
    rw [e1, e2]
  have h2 : SimpIso
      (F39.kindSel (orbitC (link (cpfP k.i.idx.pres) (t.biUnion AtomOf.val)) k.i.idx.T) k.i.idx.T (KE k) k.X)
      (KS k') :=
    Trans.kindSel_transport _ (cpfP j.pres) _ j.T Ψ _ (eigS j.pres u' δ' ζ') hL (cpfP_isComplex _) hTm hbij
      hface hT hEc k.X
  refine ⟨KV k', inferInstance, inferInstance, KX k', FamJoin.mem k' ?_, ?_⟩
  · show rankP j.pres < rankP k.i.idx.pres
    have := card_tau_pos _ _ t htM htne
    omega
  · refine F16.Glue.simpIso_trans _ _ _ hlk ?_
    rw [h1]
    exact F16.Glue.simpIso_trans _ _ _ h2 (Fam.KX_spec k').2.2

theorem isCM_kind (𝒳 : Set (Set F39.Kind)) (hP : PJE) (hV : VLess (@KV 𝒳) (@KX 𝒳) (@Kr 𝒳)) :
    ∀ k : KIdx 𝒳, IsCM (KX k) := by
  exact F16.Glue.isCM_of_rankInduction (@KV 𝒳) (@KX 𝒳) (@Kr 𝒳) (fun k => (Fam.KX_spec k).1)
    (jLess_kind 𝒳 hP) hV

end Exports

end KindM

end F46
