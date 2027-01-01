/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base053.Basic
public import Library.Base053.Shared
public import Library.Base053.WtApi
public import Library.Base053.PresApi
public import Library.Base061.RankApi
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FrameApi

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem pelt_mul (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (a b : ∀ j, (pres.Q j).G) :
    pelt pres (a * b) = pelt pres a * pelt pres b := by
  have hcomm : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y) :=
    fun j k hjk x x' => F18.OptApi.iota_commute cs χ σ pres hP hjk x x'
  simp only [F18.OptApi.pelt_eq_noncommPiCoprod pres hcomm, map_mul]

/-- Conjugating a factor image by `pelt u` is conjugating inside the factor by `u j` (the other factors commute
with it, `iota_commute`). -/
theorem conj_pelt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (u : ∀ j, (pres.Q j).G) (j : Fin pres.r) (x : (pres.Q j).G) :
    pelt pres u * pres.iota j x * (pelt pres u)⁻¹ = pres.iota j (u j * x * (u j)⁻¹) := by
  have hu : u = Pi.mulSingle j (u j) * Function.update u j 1 := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Pi.mulSingle_eq_of_ne hk, Function.update_of_ne hk]
  have hd : Commute (pelt pres (Function.update u j 1)) (pres.iota j x) := by
    apply Commute.list_prod_left
    intro z hz
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hz
    by_cases hk : k = j
    · subst hk
      simp
    · exact F18.OptApi.iota_commute cs χ σ pres hP hk _ _
  have hpu : pelt pres u = pres.iota j (u j) * pelt pres (Function.update u j 1) := by
    rw [← Shared.pelt_mulSingle pres j (u j), ← pelt_mul cs χ σ pres hP]
    exact congrArg (pelt pres) hu
  rw [hpu, map_mul, map_mul, map_inv]
  calc pres.iota j (u j) * pelt pres (Function.update u j 1) * pres.iota j x *
        (pres.iota j (u j) * pelt pres (Function.update u j 1))⁻¹
      = pres.iota j (u j) * (pelt pres (Function.update u j 1) * pres.iota j x) *
          (pelt pres (Function.update u j 1))⁻¹ * (pres.iota j (u j))⁻¹ := by group
    _ = pres.iota j (u j) * (pres.iota j x * pelt pres (Function.update u j 1)) *
          (pelt pres (Function.update u j 1))⁻¹ * (pres.iota j (u j))⁻¹ := by rw [hd.eq]
    _ = pres.iota j (u j) * pres.iota j x * (pres.iota j (u j))⁻¹ := by group

/-- (gen) maps a standard parabolic of a factor into the conjugate (by `pres.y`) of a standard parabolic of `W`. -/
theorem iota_mem_parabolic (cs : CoxeterSystem M W) (pres : ParaPres B W)
    (hgen : ∀ j i, pres.iota j ((pres.Q j).cs.simple i) = pres.y * cs.simple (pres.e j i) * pres.y⁻¹)
    (j : Fin pres.r) (K : Finset (pres.Q j).B) (J : Set B) (hKJ : ∀ i ∈ K, pres.e j i ∈ J)
    (h : (pres.Q j).G) (hh : h ∈ F16.parabolic (pres.Q j).cs (K : Set (pres.Q j).B)) :
    pres.iota j h ∈ (F16.parabolic cs J).map (MulAut.conj pres.y).toMonoidHom := by
  have hle : F16.parabolic (pres.Q j).cs (K : Set (pres.Q j).B) ≤
      ((F16.parabolic cs J).map (MulAut.conj pres.y).toMonoidHom).comap (pres.iota j) := by
    rw [F16.Glue.parabolic_le_iff]
    intro i hi
    rw [Subgroup.mem_comap, hgen]
    refine Subgroup.mem_map.2 ⟨cs.simple (pres.e j i), F16.Glue.simple_mem_parabolic cs (hKJ i hi), ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact hle hh

/-- Conjugation bookkeeping: `w ∈ c(a⁻¹ b) H` iff `a w a⁻¹ ∈ c(b) H`. -/
theorem mem_map_conj_inv_mul (H : Subgroup W) (a b w : W) :
    w ∈ H.map (MulAut.conj (a⁻¹ * b)).toMonoidHom ↔ a * w * a⁻¹ ∈ H.map (MulAut.conj b).toMonoidHom := by
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by group⟩
  · rintro ⟨p, hp, hpw⟩
    refine ⟨p, hp, ?_⟩
    calc a⁻¹ * b * p * (a⁻¹ * b)⁻¹ = a⁻¹ * (b * p * b⁻¹) * a := by group
      _ = a⁻¹ * (a * w * a⁻¹) * a := by rw [hpw]
      _ = w := by group

/-- the `pelt`-image of the product of the conjugate parabolics `u_j W_{K_j} u_j⁻¹` of the
factors is `(pelt u * y) W_{J'} (pelt u * y)⁻¹` with `J' = ⋃_j e_j(K_j)`. -/
theorem pelt_prod_parabolic [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (K : ∀ j, Finset (pres.Q j).B)
    (u : ∀ j, (pres.Q j).G) (w : W) :
    (∃ g : ∀ j, (pres.Q j).G, pelt pres g = w ∧ ∀ j,
        g j ∈ (F16.parabolic (pres.Q j).cs (K j : Set (pres.Q j).B)).map (MulAut.conj (u j)).toMonoidHom) ↔
      w ∈ (F16.parabolic cs ((Finset.univ.biUnion fun j => (K j).image (pres.e j) : Finset B) : Set B)).map
        (MulAut.conj (pelt pres u * pres.y)).toMonoidHom := by
  have hgen := hP.1
  have hcomm : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y) :=
    fun j k hjk x x' => F18.OptApi.iota_commute cs χ σ pres hP hjk x x'
  have hJ : ∀ j, ∀ i ∈ K j,
      pres.e j i ∈ ((Finset.univ.biUnion fun j => (K j).image (pres.e j) : Finset B) : Set B) := by
    intro j i hi
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩
  constructor
  · rintro ⟨g, rfl, hg⟩
    show (List.ofFn fun j => pres.iota j (g j)).prod ∈ _
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨h, hh, hgj⟩ := Subgroup.mem_map.1 (hg j)
    have hgj' : g j = u j * h * (u j)⁻¹ := by
      rw [← hgj]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    show pres.iota j (g j) ∈ _
    rw [hgj', ← conj_pelt cs χ σ pres hP u j h]
    obtain ⟨p, hp, hpe⟩ := Subgroup.mem_map.1 (iota_mem_parabolic cs pres hgen j (K j) _ (hJ j) h hh)
    refine Subgroup.mem_map.2 ⟨p, hp, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hpe ⊢
    rw [← hpe]
    group
  · intro hw
    have hle : (F16.parabolic cs ((Finset.univ.biUnion fun j => (K j).image (pres.e j) : Finset B) : Set B)).map
          (MulAut.conj (pelt pres u * pres.y)).toMonoidHom ≤
        (Subgroup.pi Set.univ fun j =>
          (F16.parabolic (pres.Q j).cs (K j : Set (pres.Q j).B)).map (MulAut.conj (u j)).toMonoidHom).map
          (MonoidHom.noncommPiCoprod pres.iota hcomm) := by
      rw [Subgroup.map_le_iff_le_comap, F16.Glue.parabolic_le_iff]
      intro b hb
      rw [Finset.mem_coe, Finset.mem_biUnion] at hb
      obtain ⟨j, -, hb⟩ := hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
      rw [Subgroup.mem_comap]
      refine Subgroup.mem_map.2 ⟨Pi.mulSingle j (u j * (pres.Q j).cs.simple i * (u j)⁻¹), ?_, ?_⟩
      · rw [Subgroup.mem_pi]
        intro k _
        by_cases hk : k = j
        · subst hk
          rw [Pi.mulSingle_eq_same]
          refine Subgroup.mem_map.2 ⟨_, F16.Glue.simple_mem_parabolic _ (Finset.mem_coe.2 hi), ?_⟩
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        · rw [Pi.mulSingle_eq_of_ne hk]
          exact Subgroup.one_mem _
      · rw [← F18.OptApi.pelt_eq_noncommPiCoprod pres hcomm, Shared.pelt_mulSingle,
          ← conj_pelt cs χ σ pres hP u j, hgen]
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
    obtain ⟨g, hg, hgw⟩ := Subgroup.mem_map.1 (hle hw)
    refine ⟨g, ?_, fun j => ((Subgroup.mem_pi _).1 hg) j (Set.mem_univ j)⟩
    rw [F18.OptApi.pelt_eq_noncommPiCoprod pres hcomm]
    exact hgw

theorem image_pact_eq_iff (pres : ParaPres B W) (τ : Finset (PVtx pres)) (g : ∀ j, (pres.Q j).G) :
    τ.image (pact pres g) = τ ↔ ∀ j, g j ∈ stabF (pres.Q j).cs (F45.Fibre.fib j τ) := by
  rw [F45.Fibre.fib_ext]
  refine forall_congr' fun j => ?_
  have h : F45.Fibre.fib j (τ.image (pact pres g)) =
      (F45.Fibre.fib j τ).image (act (pres.Q j).cs (g j)) :=
    F45.Fibre.fib_image_sigmaMap (fun k => act (pres.Q k).cs (g k)) τ j
  rw [h]
  rfl

theorem card_eq_sum_fib (pres : ParaPres B W) (τ : Finset (PVtx pres)) :
    τ.card = ∑ j, (F45.Fibre.fib j τ).card := by
  conv_lhs => rw [← F45.Fibre.enc_fib τ]
  rw [Finset.card_map, Finset.card_sigma]

end Helpers

theorem frame_stab {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres) (y : ∀ k, (pres.Q k).G) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W), σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧
      (∀ w : W, w ∈ stabF cs σ' ↔
        ∃ g, pelt pres g = pelt pres y * w * (pelt pres y)⁻¹ ∧ τ.image (pact pres g) = τ) ∧
      rankP pres' + τ.card = rankP pres ∧
      (rankP pres' < Fintype.card B → σ'.Nonempty) := by
  have hinj := hP.2.2.2.1
  have hτj : ∀ j, F45.Fibre.fib j τ ∈ cpf (pres.Q j).cs (pres.Q j).chi := fun j =>
    (F45.Fibre.mem_joinF_iff_fib (fun k => cpf (pres.Q k).cs (pres.Q k).chi) τ).1 hτ j
  choose z K hK hcard using fun j =>
    RankApi.stab_face_rank (pres.Q j).cs (pres.Q j).chi (pres.Q j).irr (F45.Fibre.fib j τ) (hτj j)
  obtain ⟨σ', hσ', hstab', hcard'⟩ := WtApi.face_of_parabolic cs χ
    ((pelt pres y)⁻¹ * (pelt pres z * pres.y)) (Finset.univ.biUnion fun j => (K j).image (pres.e j))
  obtain ⟨pres', hP', hrank'⟩ := PresApi.pres_core cs χ σ' ((pelt pres y)⁻¹ * (pelt pres z * pres.y))
    (Finset.univ.biUnion fun j => (K j).image (pres.e j)) hstab'
  have hJcard : (Finset.univ.biUnion fun j => (K j).image (pres.e j)).card = ∑ j, (K j).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ ?_
      intro a b hab
      have h := hinj (a₁ := ⟨j, a⟩) (a₂ := ⟨j, b⟩) hab
      exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
    · intro j _ k _ hjk
      show Disjoint ((K j).image (pres.e j)) ((K k).image (pres.e k))
      rw [Finset.disjoint_left]
      intro b hbj hbk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hbj
      obtain ⟨i', -, hii⟩ := Finset.mem_image.1 hbk
      have h := hinj (a₁ := ⟨k, i'⟩) (a₂ := ⟨j, i⟩) hii
      exact hjk (Sigma.mk.inj_iff.1 h).1.symm
  refine ⟨σ', pres', hσ', hP', ?_, ?_, ?_⟩
  · intro w
    rw [hstab', mem_map_conj_inv_mul, ← pelt_prod_parabolic cs χ σ pres hP K z]
    constructor
    · rintro ⟨g, hg, hgK⟩
      exact ⟨g, hg, (image_pact_eq_iff pres τ g).2 fun j => by rw [hK j]; exact hgK j⟩
    · rintro ⟨g, hg, hgτ⟩
      exact ⟨g, hg, fun j => by rw [← hK j]; exact (image_pact_eq_iff pres τ g).1 hgτ j⟩
  · rw [hrank', hJcard, card_eq_sum_fib pres τ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hcard j
  · intro hlt
    rw [hrank'] at hlt
    apply Finset.card_pos.1
    omega

end FrameApi

end F61
