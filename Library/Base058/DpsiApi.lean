/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base058.Basic
public import Library.Base058.BaseApi
public import Library.Base058.XjApi
public import Library.Base058.ProjApi
public import Library.Base058.LinkDescApi
public import Library.Base016.Main
public import Library.Base047.Main
public import Library.Base049.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F58

namespace DpsiApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem lift_fix_z (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) (δ : Equiv.Perm B) (hδJ : ∀ i, i ∈ J0 → δ i ∈ J0)
    (hδJ' : ∀ j, j ∈ J0 → ∃ i ∈ J0, δ i = j) (φ : W →* W) (hφ : ∀ k, φ (cs.simple k) = cs.simple (δ k)) :
    φ (if b then (1 : W) else (J0.toList.map cs.simple).prod) =
      (if b then (1 : W) else (J0.toList.map cs.simple).prod) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [map_list_prod, List.map_map]
    have hfun : (⇑φ ∘ cs.simple) = cs.simple ∘ ⇑δ := by
      funext k
      exact hφ k
    rw [hfun, ← List.map_map]
    have hperm : List.Perm (J0.toList.map ⇑δ) J0.toList := by
      rw [List.perm_ext_iff_of_nodup ((Finset.nodup_toList J0).map δ.injective) (Finset.nodup_toList J0)]
      intro j
      rw [List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hδJ i (Finset.mem_toList.1 hi)
      · intro hj
        obtain ⟨i, hi, hij⟩ := hδJ' j hj
        exact ⟨i, Finset.mem_toList.2 hi, hij⟩
    have hcomm : (J0.toList.map cs.simple).Pairwise Commute := by
      apply List.pairwise_of_forall_mem_list
      intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact χ.comm i j ((hJ0 i (Finset.mem_toList.1 hi)).trans (hJ0 j (Finset.mem_toList.1 hj)).symm)
    exact ((hperm.map cs.simple).symm.prod_eq' hcomm).symm
  · simp

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/--  No named hypothesis. -/
theorem psi_delta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i')
    (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (hδJ : J0.image δ = J0) (δ' : Equiv.Perm B')
    (hδ' : ∀ k, e (δ' k) = δ (e k)) :
    ∀ v ∈ verts (link (cpf cs χ) (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B))),
      psiJ0 cs e J0 b (dact δ v) = dact δ' (psiJ0 cs e J0 b v) := by
  intro v hv
  obtain ⟨ι, hι⟩ := F49.BaseApi.exists_lift cs cs' e hM
  obtain ⟨b', hb', q0, rfl⟩ := (LinkDescApi.link_verts cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι v).1 hv
  obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift cs cs δ (fun k l => (hδM k l).symm)
  have hδ'M : ∀ k l, M' (δ' k) (δ' l) = M' k l := by
    intro k l
    rw [hM, hM, hδ', hδ', hδM]
  have hδ'c : ∀ k, χ'.colour (δ' k) = χ'.colour k := by
    intro k
    rw [hc, hc, hδ', hδc]
  obtain ⟨φ', hφ'⟩ := F49.BaseApi.exists_lift cs' cs' δ' (fun k l => (hδ'M k l).symm)

  have hδJ1 : ∀ i, i ∈ J0 → δ i ∈ J0 := by
    intro i hi
    rw [← hδJ]
    exact Finset.mem_image_of_mem _ hi
  have hδJ2 : ∀ j, j ∈ J0 → ∃ i ∈ J0, δ i = j := by
    intro j hj
    rw [← hδJ] at hj
    exact Finset.mem_image.1 hj
  have hφz := lift_fix_z cs χ J0 b hJ0 δ hδJ1 hδJ2 φ hφ

  have hφι : ∀ q : W', φ (ι q) = ι (φ' q) := by
    have hext : φ.comp ι = ι.comp φ' := by
      apply cs'.ext_simple
      intro k
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hι, hφ, hφ', hι, hδ']
    intro q
    exact DFunLike.congr_fun hext q

  have hroot : Finsupp.mapDomain δ (Finsupp.mapDomain e b') =
      Finsupp.mapDomain e (Finsupp.mapDomain δ' b') := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext k
    exact (hδ' k).symm
  have hdv : dact δ (⟨Finsupp.mapDomain e b', xv χ (Finsupp.mapDomain e b')⟩ : CPFVtx B) =
      ⟨Finsupp.mapDomain e (Finsupp.mapDomain δ' b'), xv χ (Finsupp.mapDomain e (Finsupp.mapDomain δ' b'))⟩ := by
    show (⟨Finsupp.mapDomain δ (Finsupp.mapDomain e b'), Finsupp.mapDomain δ (xv χ (Finsupp.mapDomain e b'))⟩ :
      CPFVtx B) = _
    rw [(F47.diag_cpf cs χ δ hδM hδc).1, hroot]
  have hLHS : dact δ (⟨Finsupp.mapDomain e b',
      F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q0 *
        (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e b'))⟩ : CPFVtx B) =
      ⟨Finsupp.mapDomain e (Finsupp.mapDomain δ' b'),
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι (φ' q0) *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹)
          (xv χ (Finsupp.mapDomain e (Finsupp.mapDomain δ' b')))⟩ := by
    have hv1 : (⟨Finsupp.mapDomain e b',
        F16.CoxeterSystem.geometricRepresentation cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q0 *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹) (xv χ (Finsupp.mapDomain e b'))⟩ : CPFVtx B) =
        act cs ((if b then (1 : W) else (J0.toList.map cs.simple).prod) * ι q0 *
          (if b then (1 : W) else (J0.toList.map cs.simple).prod)⁻¹)
          ⟨Finsupp.mapDomain e b', xv χ (Finsupp.mapDomain e b')⟩ := rfl
    rw [hv1, (F47.diag_cpf cs χ δ hδM hδc).2.2 φ hφ, hdv, map_mul, map_mul, map_inv, hφz, hφι]
    rfl
  have hRHS : dact δ' (⟨b', F16.CoxeterSystem.geometricRepresentation cs' q0 (xv χ' b')⟩ : CPFVtx B') =
      ⟨Finsupp.mapDomain δ' b', F16.CoxeterSystem.geometricRepresentation cs' (φ' q0) (xv χ' (Finsupp.mapDomain δ' b'))⟩ := by
    have hv2 : (⟨b', F16.CoxeterSystem.geometricRepresentation cs' q0 (xv χ' b')⟩ : CPFVtx B') =
        act cs' q0 ⟨b', xv χ' b'⟩ := rfl
    rw [hv2, (F47.diag_cpf cs' χ' δ' hδ'M hδ'c).2.2 φ' hφ']
    show (⟨Finsupp.mapDomain δ' b', F16.CoxeterSystem.geometricRepresentation cs' (φ' q0)
      (Finsupp.mapDomain δ' (xv χ' b'))⟩ : CPFVtx B') = _
    rw [(F47.diag_cpf cs' χ' δ' hδ'M hδ'c).1]
  rw [hLHS, ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι (φ' q0) (Finsupp.mapDomain δ' b'),
    ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι q0 b', hRHS]

end Exports

end DpsiApi

end F58
