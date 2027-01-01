/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic
public import Library.Base018.JoinApi
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F18

namespace StabApi

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-! ## Internal lemmas: the one-factor join of the target presentation -/

section TargetInternal

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The target vertex embedding `v ↦ (0, v)` of `CPF(W)` into the one-factor join `CPF(P)` of the target
presentation (Sigma pairs, no casts; the index is `⟨0, _⟩`, never a numeral at `Fin (targetPres ..).r`). -/
def tgtEmb (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) :
    CPFVtx B ↪ PVtx (targetPres cs χ hirr) :=
  ⟨fun v => toLex ⟨⟨0, Nat.one_pos⟩, v⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (toLex.injective h)).2⟩

/-- `tgtEmb` on a vertex, as a Sigma pair. -/
theorem tgtEmb_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (v : CPFVtx B) :
    tgtEmb cs χ hirr v = (toLex (⟨⟨0, Nat.one_pos⟩, v⟩ : Σ j : Fin (targetPres cs χ hirr).r,
      CPFVtx ((targetPres cs χ hirr).Q j).B) : PVtx (targetPres cs χ hirr)) :=
  rfl

/-- The join of the target presentation is a complex. -/
theorem cpfP_target_isComplex (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) :
    IsComplex (cpfP (targetPres cs χ hirr)) :=
  JoinApi.joinF_isComplex _ fun _ => F16.cpf_isComplex _ _

/-- The faces of the one-factor join are exactly the images of the faces of `CPF(W)` under `tgtEmb`. -/
theorem target_face_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ s.map (tgtEmb cs χ hirr) ∈ cpfP (targetPres cs χ hirr) := by
  unfold cpfP
  rw [JoinApi.mem_joinF_iff]
  constructor
  · intro hs j
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.eq_zero j
    exact ⟨s, hs, fun v => Finset.mem_map' (tgtEmb cs χ hirr) (a := v)⟩
  · intro h
    obtain ⟨t, ht, htv⟩ := h ⟨0, Nat.one_pos⟩
    have hst : s = t := by
      ext v
      exact (Finset.mem_map' (tgtEmb cs χ hirr) (a := v)).symm.trans (htv v)
    rw [hst]
    exact ht

/-- Every vertex of the one-factor join is `tgtEmb` of a vertex of `CPF(W)`. -/
theorem target_verts_surj (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) :
    ∀ v' ∈ verts (cpfP (targetPres cs χ hirr)), ∃ v ∈ verts (cpf cs χ), tgtEmb cs χ hirr v = v' := by
  intro v' hv'
  obtain ⟨j, v⟩ := v'
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.eq_zero j
  refine ⟨v, ?_, rfl⟩
  exact (JoinApi.mem_verts_joinF
    (fun j => cpf ((targetPres cs χ hirr).Q j).cs ((targetPres cs χ hirr).Q j).chi)
    (fun _ => F16.cpf_isComplex _ _) ⟨0, Nat.one_pos⟩ v).mp hv'

end TargetInternal

section Exports

section APIc

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- one vertex
per root): for a face `s` of `CPF(W)`, `u ∈ Stab_W(s)` iff `u` fixes every vertex of `s`. -/
theorem mem_stabF_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) (hs : s ∈ cpf cs χ) (u : W) :
    u ∈ stabF cs s ↔ ∀ v ∈ s, act cs u v = v := by
  constructor
  · intro h v hv
    have h' : s.image (act cs u) = s := h
    have hmem : act cs u v ∈ s := by
      have h'' := Finset.mem_image_of_mem (act cs u) hv
      rwa [h'] at h''
    exact F16.cpf_root_injOn cs χ s hs (act cs u v) hmem v hv rfl
  · intro h
    show s.image (act cs u) = s
    rw [Finset.image_congr (g := id) (fun v hv => h v hv), Finset.image_id]

/-- P = W": `Stab_W(∅) = W`. -/
theorem stabF_empty (cs : CoxeterSystem M W) : stabF cs ∅ = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun u => ?_
  show (∅ : Finset (CPFVtx B)).image (act cs u) = ∅
  exact Finset.image_empty _

end APIc

section APIe

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- no JV input: for finite irreducible `M`, the
one-factor presentation presents `Stab_W(∅) = W`. -/
theorem isParaPres_target (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) :
    IsParaPres cs χ ∅ (targetPres cs χ hirr) := by
  unfold IsParaPres
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (gen) `iota (s_i) = 1 * s_i * 1⁻¹`
    intro j i
    show cs.simple i = 1 * cs.simple i * 1⁻¹
    rw [one_mul, inv_one, mul_one]
  · -- (mat)
    intro j i i'
    rfl
  · -- (col)
    intro j i
    rfl
  · -- (inj): one factor, `e = id`
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.eq_zero j
    obtain rfl : j' = ⟨0, Nat.one_pos⟩ := Fin.eq_zero j'
    obtain rfl : b = b' := h
    rfl
  · -- (cross): there are no two different factors
    intro j j' i i' hne
    exact absurd ((Fin.eq_zero j).trans (Fin.eq_zero j').symm) hne
  · -- (iota): `iota = id`
    intro j a b h
    exact h
  · -- (stab): `Stab_W(∅) = W = W_B = 1 W_B 1⁻¹`
    rw [stabF_empty]
    symm
    refine (Subgroup.eq_top_iff' _).mpr fun x => ?_
    refine Subgroup.mem_map.mpr ⟨x, ?_, ?_⟩
    · have hU : (⋃ j, Set.range ((targetPres cs χ hirr).e j)) = (Set.univ : Set B) :=
        Set.eq_univ_of_forall fun b => Set.mem_iUnion.mpr ⟨⟨0, Nat.one_pos⟩, ⟨b, rfl⟩⟩
      rw [hU, F16.Glue.parabolic_univ]
      exact Subgroup.mem_top x
    · show (MulAut.conj (1 : W)).toMonoidHom x = x
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one]

/-- no JV input:
`K(F, w) ≅ K(targetPres, targetT)` for every `F` and `w`. -/
theorem simpIso_Kfw_target (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (F : F16.Refl) (w : W) :
    SimpIso (Kfw cs χ F w) (memberK (targetPres cs χ hirr) (targetT χ hirr F w)) := by
  exact JoinApi.orbitC_transport_full (cpf cs χ) (Tmap χ F w) (cpfP (targetPres cs χ hirr))
    (targetT χ hirr F w) (F16.cpf_isComplex cs χ) (cpfP_target_isComplex cs χ hirr) (tgtEmb cs χ hirr)
    (target_face_iff cs χ hirr) (target_verts_surj cs χ hirr) (fun _ _ => rfl)

end APIe

end Exports

end StabApi

end F18
