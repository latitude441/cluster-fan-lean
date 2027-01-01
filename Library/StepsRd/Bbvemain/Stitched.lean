/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Bbvemain.Stitched.Part1
public import Library.StepsRd.Bbvemain.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

lemma finsupp_sum_apply_fsu {ι B M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → B →₀ M) (b : B) :
    (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp

lemma finsupp_eq_sum_simpleRoot_fsu {B : Type*} [Fintype B] (v : B →₀ ℝ) :
    v = ∑ i : B, v i • simpleRoot i := by
  classical
  calc v = v.sum Finsupp.single := (Finsupp.sum_single v).symm
    _ = ∑ i ∈ v.support, Finsupp.single i (v i) := rfl
    _ = ∑ i : B, Finsupp.single i (v i) :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          simp only [Finsupp.mem_support_iff, not_not] at hi
          simp [hi]
    _ = ∑ i : B, v i • simpleRoot i :=
        Finset.sum_congr rfl fun i _ => by simp [simpleRoot, Finsupp.smul_single]

lemma simpleRoot_apply {B : Type*} [DecidableEq B] (i j : B) :
    simpleRoot i j = if i = j then 1 else 0 := by
  classical
  simp [simpleRoot, Finsupp.single_apply]

lemma comm_geometricForm_zero {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    (hcomm : Commute (cs.simple i) (cs.simple j)) :
    M.geometricForm (simpleRoot i) (simpleRoot j) = 0 := by
  classical
  have h1 : cs.geometricRepresentation (cs.simple i * cs.simple j) (simpleRoot i) =
      cs.geometricRepresentation (cs.simple j * cs.simple i) (simpleRoot i) := by
    rw [hcomm.eq]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h1
  simp only [Glue.geometricRepresentation_simple_apply, geometricForm_simpleRoot_self,
    map_sub, map_smul, Glue.geometricForm_comm (simpleRoot j) (simpleRoot i)] at h1
  have hcoord := congrArg (fun f : B →₀ ℝ => f j) h1
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, simpleRoot_apply, hij, ↓reduceIte] at hcoord
  linarith

lemma geometricForm_simpleRoot_nonpos_of_ne {B : Type*} {M : CoxeterMatrix B}
    {i j : B} (hij : i ≠ j) :
    M.geometricForm (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot]
  have hm1 : M.M i j ≠ 1 := M.off_diagonal i j hij
  by_cases hm0 : M.M i j = 0
  · simp [hm0]
  · have hm2 : 2 ≤ M.M i j := by omega
    have hm_pos : (0 : ℝ) < (M.M i j : ℝ) := by positivity
    have hle : Real.pi / (M.M i j : ℝ) ≤ Real.pi / 2 := by
      gcongr
      exact_mod_cast hm2
    have hnonneg : 0 ≤ Real.pi / (M.M i j : ℝ) := by positivity
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    linarith

lemma prod_subset_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [DecidableEq B] (cs : CoxeterSystem M W) (S : Finset B)
    (hcomm : (S : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j))
    (v : B →₀ ℝ) :
    cs.geometricRepresentation (S.noncommProd cs.simple hcomm) v =
      v - ∑ i ∈ S, (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
  induction S using Finset.induction with
  | empty =>
    simp
  | @insert a S ha ih =>
    have hcommS : (S : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    rw [map_mul, Module.End.mul_apply, ih hcommS, Glue.geometricRepresentation_simple_apply]
    have hform : M.geometricForm (simpleRoot a)
        (v - ∑ i ∈ S, (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i) =
        M.geometricForm (simpleRoot a) v := by
      rw [map_sub, map_sum]
      have hsum0 : ∑ i ∈ S, M.geometricForm (simpleRoot a)
          ((2 * M.geometricForm (simpleRoot i) v) • simpleRoot i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        have hca : Commute (cs.simple a) (cs.simple i) :=
          hcomm (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) hne
        rw [map_smul, comm_geometricForm_zero cs hne hca, smul_eq_mul, mul_zero]
      rw [hsum0, sub_zero]
    rw [hform, Finset.sum_insert ha]
    abel

lemma prod_subset_sq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [DecidableEq B] (cs : CoxeterSystem M W) (S : Finset B)
    (hcomm : (S : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j)) :
    (S.noncommProd cs.simple hcomm) * (S.noncommProd cs.simple hcomm) = 1 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have hcommS : (S : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have ha_comm : Commute (cs.simple a) (S.noncommProd cs.simple hcommS) := by
      refine Finset.noncommProd_commute _ _ _ _ fun i hi => ?_
      exact hcomm (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    calc (cs.simple a * S.noncommProd cs.simple hcommS) *
          (cs.simple a * S.noncommProd cs.simple hcommS)
        = (cs.simple a * cs.simple a) *
          (S.noncommProd cs.simple hcommS * S.noncommProd cs.simple hcommS) := by
            rw [mul_assoc, ← mul_assoc (S.noncommProd cs.simple hcommS) (cs.simple a),
              ← ha_comm.eq, mul_assoc (cs.simple a), ← mul_assoc (cs.simple a)]
      _ = 1 * 1 := by rw [← sq, cs.simple_sq, ih hcommS]
      _ = 1 := one_mul 1

def flipBicolouring {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all)

lemma bicolouring_prod_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (Finset.univ.filter fun i => χ.colour i = b).noncommProd cs.simple (fun i hi j hj _ => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact χ.comm i j (hi.trans hj.symm)) := by
  rfl

lemma bicolouring_prod_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) :
    cs.geometricRepresentation (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
  rw [bicolouring_prod_eq]
  exact prod_subset_apply cs _ _ v

lemma bicolouring_prod_sq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  rw [bicolouring_prod_eq]
  exact prod_subset_sq cs _ _

lemma flipBicolouring_prod {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (flipBicolouring χ).prod b = χ.prod (!b) := by
  simp only [Bicolouring.prod, flipBicolouring]
  congr 1
  ext i
  cases χ.colour i <;> cases b <;> simp

lemma one_sub_coxeter_inj {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Function.Injective ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
      cs.geometricRepresentation (χ.prod true * χ.prod false)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_mul, Module.End.mul_apply,
    sub_eq_zero] at hv
  let splus := cs.geometricRepresentation (χ.prod true)
  let sminus := cs.geometricRepresentation (χ.prod false)
  have hv' : (v - sminus v) + (sminus v - splus (sminus v)) = 0 := by
    rw [← hv]
    abel
  have h1 : v - sminus v = ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = false),
      (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
    dsimp [sminus]
    rw [bicolouring_prod_apply]
    abel
  have h2 : sminus v - splus (sminus v) = ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = true),
      (2 * M.geometricForm (simpleRoot i) (sminus v)) • simpleRoot i := by
    dsimp [splus]
    conv_lhs => arg 2; rw [bicolouring_prod_apply]
    abel
  have hcoord : ∀ i : B, (v - sminus v) i + (sminus v - splus (sminus v)) i = 0 := fun i => by
    have := congrArg (fun f : B →₀ ℝ => f i) hv'
    simpa using this
  have hfalse : ∀ i : B, χ.colour i = false → M.geometricForm (simpleRoot i) v = 0 := by
    intro i hi
    have hci := hcoord i
    rw [h1, h2] at hci
    simp only [finsupp_sum_apply_fsu, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, simpleRoot_apply] at hci
    have hs1 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
        2 * M.geometricForm (simpleRoot x) v * (if x = i then 1 else 0) =
        2 * M.geometricForm (simpleRoot i) v := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hni; exfalso; apply hni; simp [hi]
    have hs2 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = true),
        2 * M.geometricForm (simpleRoot x) (sminus v) * (if x = i then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxi : x ≠ i := fun h => by rw [h, hi] at hx; simp at hx
      simp [hxi]
    rw [hs1, hs2, add_zero] at hci
    linarith
  have hsminus_eq : sminus v = v := by
    have h0 : v - sminus v = 0 := by
      rw [h1]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hfalse i hi, mul_zero, zero_smul]
    exact (sub_eq_zero.mp h0).symm
  have htrue : ∀ i : B, χ.colour i = true → M.geometricForm (simpleRoot i) v = 0 := by
    intro i hi
    have hci := hcoord i
    rw [h1, h2, hsminus_eq] at hci
    simp only [finsupp_sum_apply_fsu, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, simpleRoot_apply] at hci
    have hs1 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
        2 * M.geometricForm (simpleRoot x) v * (if x = i then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxi : x ≠ i := fun h => by rw [h, hi] at hx; simp at hx
      simp [hxi]
    have hs2 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = true),
        2 * M.geometricForm (simpleRoot x) v * (if x = i then 1 else 0) =
        2 * M.geometricForm (simpleRoot i) v := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hni; exfalso; apply hni; simp [hi]
    rw [hs1, hs2, zero_add] at hci
    linarith
  have hall : ∀ i : B, M.geometricForm (simpleRoot i) v = 0 := fun i => by
    cases hi : χ.colour i
    · exact hfalse i hi
    · exact htrue i hi
  by_contra hv0
  have hpos := Glue.geometricForm_pos cs v hv0
  have hform0 : M.geometricForm v v = 0 := by
    conv_lhs => arg 1; rw [finsupp_eq_sum_simpleRoot_fsu v]
    simp [map_sum, map_smul, hall]
  linarith

lemma xv_spec {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a : B →₀ ℝ) :
    xv χ a - cs.geometricRepresentation (χ.prod true * χ.prod false) (xv χ a) = a := by
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    LinearMap.id - cs.geometricRepresentation (χ.prod true * χ.prod false)
  have hinj : Function.Injective L := one_sub_coxeter_inj χ
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hinj
    · rfl
  exact Classical.epsilon_spec (hsurj a)

lemma aPos_mem_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] {cs : CoxeterSystem M W} (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i : B, a = -simpleRoot i := by
  classical
  simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists, positiveRoots, roots, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨⟨w, i, rfl⟩, hnn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hnn⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨⟨w, i, rfl⟩, hnn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hnn⟩
    · exact Or.inr ⟨i, rfl⟩

lemma roots_dichotomy {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    IsNonneg r ∨ IsNonneg (-r) := by
  obtain ⟨w, i, rfl⟩ := hr
  by_cases h : cs.IsRightDescent w i
  · exact Or.inr (nonneg_neg_of_isRightDescent cs w i h)
  · exact Or.inl (nonneg_of_not_isRightDescent cs (cs.length w) w le_rfl i h)

noncomputable def sigmaMinus {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i : B, χ.colour i = true ∧ a = -simpleRoot i then a
  else cs.geometricRepresentation (χ.prod false) a

lemma sigmaMinus_neg_simpleRoot_of_true {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i : B} (hi : χ.colour i = true) :
    sigmaMinus χ (-simpleRoot i) = -simpleRoot i := by
  unfold sigmaMinus
  split_ifs with h
  · rfl
  · exact absurd ⟨i, hi, rfl⟩ h

lemma sigmaMinus_involutive {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    sigmaMinus χ (sigmaMinus χ a) = a := by
  classical
  by_cases h1 : ∃ i : B, χ.colour i = true ∧ a = -simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := h1
    rw [sigmaMinus_neg_simpleRoot_of_true χ hi, sigmaMinus_neg_simpleRoot_of_true χ hi]
  · conv_lhs => arg 2; rw [sigmaMinus]; simp only [h1, ↓reduceIte]
    rw [sigmaMinus]
    by_cases h2 : ∃ i : B, χ.colour i = true ∧
        cs.geometricRepresentation (χ.prod false) a = -simpleRoot i
    · simp only [h2, ↓reduceIte]
      obtain ⟨i, hi, heq⟩ := h2
      exfalso
      apply h1
      have hai : a i = -1 := by
        have hcoord := congrArg (fun f : B →₀ ℝ => f i) heq
        rw [bicolouring_prod_apply] at hcoord
        simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, simpleRoot_apply, Finsupp.coe_neg, Pi.neg_apply] at hcoord
        have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
            2 * M.geometricForm (simpleRoot x) a * (if x = i then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxi : x ≠ i := fun h => by rw [h, hi] at hx; simp at hx
          simp [hxi]
        rw [hs0, sub_zero] at hcoord
        simpa using hcoord
      rcases (aPos_mem_iff a).mp ha with ⟨_, hnn⟩ | ⟨j, rfl⟩
      · have := hnn i; linarith
      · by_cases hij : j = i
        · exact ⟨i, hi, hij ▸ rfl⟩
        · simp [simpleRoot_apply, hij] at hai
    · simp only [h2, ↓reduceIte]
      rw [← Module.End.mul_apply, ← map_mul, bicolouring_prod_sq, map_one,
        Module.End.one_apply]

lemma bicolouring_prod_neg_simpleRoot_self {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i : B} {b : Bool} (hi : χ.colour i = b) :
    cs.geometricRepresentation (χ.prod b) (simpleRoot i) = -simpleRoot i := by
  rw [bicolouring_prod_apply]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = b),
      (2 * M.geometricForm (simpleRoot j) (simpleRoot i)) • simpleRoot j =
      (2 : ℝ) • simpleRoot i := by
    rw [Finset.sum_eq_single i]
    · rw [geometricForm_simpleRoot_self, mul_one]
    · intro j hj hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hcomm := χ.comm j i (hj.trans hi.symm)
      rw [comm_geometricForm_zero cs hji hcomm, mul_zero, zero_smul]
    · intro hni
      exfalso; apply hni; simp [hi]
  rw [hsum]
  module

lemma sigmaMinus_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    sigmaMinus χ a ∈ aPos cs := by
  classical
  dsimp [sigmaMinus]
  split_ifs with h1
  · exact ha
  · rcases (aPos_mem_iff a).mp ha with ⟨ha_root, ha_nn⟩ | ⟨i, rfl⟩
    · have hsa_root : cs.geometricRepresentation (χ.prod false) a ∈ roots cs := by
        obtain ⟨w, l, rfl⟩ := ha_root
        exact ⟨χ.prod false * w, l, by rw [map_mul, Module.End.mul_apply]⟩
      rcases roots_dichotomy hsa_root with hnn | hneg
      · exact (aPos_mem_iff _).mpr (Or.inl ⟨hsa_root, hnn⟩)
      · have htrue0 : ∀ j : B, χ.colour j = true → a j = 0 := by
          intro j hj
          have hcoord := hneg j
          rw [Finsupp.coe_neg, Pi.neg_apply, bicolouring_prod_apply] at hcoord
          simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, simpleRoot_apply] at hcoord
          have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
              2 * M.geometricForm (simpleRoot x) a * (if x = j then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hxj : x ≠ j := fun h => by rw [h, hj] at hx; simp at hx
            simp [hxj]
          rw [hs0, sub_zero] at hcoord
          exact le_antisymm (by linarith) (ha_nn j)
        have hex_k : ∃ k : B, χ.colour k = false ∧ a = a k • simpleRoot k := by
          have ha_ne : a ≠ 0 := by
            intro h0
            obtain ⟨w, l, hwl⟩ := ha_root
            have hfm : M.geometricForm a a = 1 := by
              rw [← hwl, Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
            simp [h0] at hfm
          have hpos_k : ∃ k : B, 0 < a k := by
            by_contra hno; push Not at hno
            apply ha_ne; ext j; exact le_antisymm (hno j) (ha_nn j)
          obtain ⟨k, hk_pos⟩ := hpos_k
          have hk_col : χ.colour k = false := by
            by_contra hc
            have hct : χ.colour k = true := Bool.eq_true_of_not_eq_false hc
            linarith [htrue0 k hct]
          refine ⟨k, hk_col, ?_⟩
          have hother0 : ∀ l : B, l ≠ k → a l = 0 := by
            intro l hlk
            by_cases hl_col : χ.colour l = true
            · exact htrue0 l hl_col
            · have hl_f : χ.colour l = false := Bool.eq_false_of_not_eq_true hl_col
              by_contra hl0
              have hl_pos : 0 < a l := lt_of_le_of_ne (ha_nn l) (Ne.symm hl0)
              let r := cs.geometricRepresentation (cs.simple k) a
              have hr_root : r ∈ roots cs := by
                obtain ⟨w, m, rfl⟩ := ha_root
                exact ⟨cs.simple k * w, m, by rw [map_mul, Module.End.mul_apply]⟩
              have hform_ka : M.geometricForm (simpleRoot k) a = a k := by
                conv_lhs => arg 2; rw [finsupp_eq_sum_simpleRoot_fsu a]
                rw [map_sum]
                rw [Finset.sum_eq_single k]
                · rw [map_smul, geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
                · intro m _ hmk
                  by_cases hm_col : χ.colour m = true
                  · rw [htrue0 m hm_col, zero_smul, map_zero]
                  · have hm_f : χ.colour m = false := Bool.eq_false_of_not_eq_true hm_col
                    rw [map_smul, comm_geometricForm_zero cs hmk.symm (χ.comm k m (hk_col.trans hm_f.symm)),
                      smul_eq_mul, mul_zero]
                · intro h; exfalso; exact h (Finset.mem_univ k)
              have hrk : r k = -a k := by
                dsimp [r]
                rw [Glue.geometricRepresentation_simple_apply, hform_ka]
                simp [simpleRoot_apply]
                ring
              have hrl : r l = a l := by
                dsimp [r]
                rw [Glue.geometricRepresentation_simple_apply, hform_ka]
                simp [simpleRoot_apply, hlk.symm]
              rcases roots_dichotomy hr_root with hr_nn | hr_neg
              · linarith [hr_nn k]
              · have := hr_neg l; simp at this; linarith
          ext j
          by_cases hjk : j = k
          · subst hjk; simp [simpleRoot_apply]
          · simp [simpleRoot_apply, Ne.symm hjk, hother0 j hjk]
        obtain ⟨k, hk_col, ha_eq⟩ := hex_k
        have hfm : M.geometricForm a a = 1 := by
          obtain ⟨w, l, rfl⟩ := ha_root
          rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
        rw [ha_eq] at hfm
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
          geometricForm_simpleRoot_self, mul_one] at hfm
        have hak1 : a k = 1 := by nlinarith [ha_nn k]
        have ha_sk : a = simpleRoot k := by rw [ha_eq, hak1, one_smul]
        rw [ha_sk, bicolouring_prod_neg_simpleRoot_self χ hk_col]
        exact (aPos_mem_iff _).mpr (Or.inr ⟨k, rfl⟩)
    · have hi_f : χ.colour i = false := by
        by_contra hc
        exact h1 ⟨i, Bool.eq_true_of_not_eq_false hc, rfl⟩
      rw [map_neg, bicolouring_prod_neg_simpleRoot_self χ hi_f, neg_neg]
      exact (aPos_mem_iff _).mpr (Or.inl ⟨⟨1, i, by simp⟩, isNonneg_single i⟩)

lemma Rphi_eq_sigma {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a = sigmaMinus (flipBicolouring χ) (sigmaMinus χ a) := by
  classical
  have hflip_t : ∀ i, (flipBicolouring χ).colour i = true ↔ χ.colour i = false := by
    intro i; simp [flipBicolouring]
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := h1
    have hR : Rphi χ (simpleRoot i) = -simpleRoot i := by
      dsimp [Rphi]
      simp only [show ∃ i_1, χ.colour i_1 = false ∧ simpleRoot i = simpleRoot i_1 from ⟨i, hi, rfl⟩,
        ↓reduceIte]
    have hns : ¬ ∃ j, χ.colour j = true ∧ simpleRoot i = -simpleRoot j := by
      rintro ⟨j, _, heq⟩
      have := congrArg (fun f : B →₀ ℝ => f i) heq
      simp only [simpleRoot_apply, ↓reduceIte, Finsupp.coe_neg, Pi.neg_apply] at this
      split_ifs at this <;> linarith
    rw [hR]
    conv_rhs => arg 2; rw [sigmaMinus]; simp only [hns, ↓reduceIte, bicolouring_prod_neg_simpleRoot_self χ hi]
    exact (sigmaMinus_neg_simpleRoot_of_true (flipBicolouring χ) ((hflip_t i).mpr hi)).symm
  · by_cases h2 : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := h2
      have hR : Rphi χ (-simpleRoot i) = simpleRoot i := by
        dsimp [Rphi]
        simp only [h1, ↓reduceIte,
          show ∃ i_1, χ.colour i_1 = true ∧ -simpleRoot i = -simpleRoot i_1 from ⟨i, hi, rfl⟩]
        module
      have hnf : ¬ ∃ j, (flipBicolouring χ).colour j = true ∧ -simpleRoot i = -simpleRoot j := by
        rintro ⟨j, hj, heq⟩
        have hji : i = j := by
          by_contra hne
          have := congrArg (fun f : B →₀ ℝ => f i) heq
          simp [simpleRoot_apply, Ne.symm hne] at this
        rw [← hji, hflip_t, hi] at hj
        simp at hj
      rw [hR, sigmaMinus_neg_simpleRoot_of_true χ hi]
      rw [sigmaMinus]
      simp only [hnf, ↓reduceIte, flipBicolouring_prod, Bool.not_false,
        map_neg, bicolouring_prod_neg_simpleRoot_self χ hi, neg_neg]
    · have hR : Rphi χ a = cs.geometricRepresentation (χ.prod true * χ.prod false) a := by
        dsimp [Rphi]
        simp only [h1, h2, ↓reduceIte]
      have hnf : ¬ ∃ j, (flipBicolouring χ).colour j = true ∧
          cs.geometricRepresentation (χ.prod false) a = -simpleRoot j := by
        rintro ⟨j, hj, heq⟩
        have hjf : χ.colour j = false := (hflip_t j).mp hj
        have ha_eq : a = simpleRoot j := by
          calc a = cs.geometricRepresentation (χ.prod false * χ.prod false) a := by
                rw [bicolouring_prod_sq, map_one, Module.End.one_apply]
            _ = cs.geometricRepresentation (χ.prod false) (-simpleRoot j) := by
                rw [map_mul, Module.End.mul_apply, heq]
            _ = simpleRoot j := by
                rw [map_neg, bicolouring_prod_neg_simpleRoot_self χ hjf, neg_neg]
        exact h1 ⟨j, hjf, ha_eq⟩
      rw [hR]
      conv_rhs => arg 2; rw [sigmaMinus]; simp only [h2, ↓reduceIte]
      rw [sigmaMinus]
      simp only [hnf, ↓reduceIte, flipBicolouring_prod, Bool.not_false, map_mul, Module.End.mul_apply]

lemma sigmaMinus_eq_flip {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    flipBicolouring (flipBicolouring χ) = χ := by
  cases χ; simp [flipBicolouring]

lemma Rphi_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a ∈ aPos cs := by
  rw [Rphi_eq_sigma χ ha]
  exact sigmaMinus_mem_aPos _ (sigmaMinus_mem_aPos _ ha)

lemma Rphi_iter_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (Rphi χ)^[k] a ∈ aPos cs := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Rphi_mem_aPos χ ih

lemma Rphi_injOn_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Set.InjOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) := by
  intro a ha b hb hab
  rw [Finset.mem_coe] at ha hb
  rw [Rphi_eq_sigma χ ha, Rphi_eq_sigma χ hb] at hab
  have h1 := congrArg (sigmaMinus (flipBicolouring χ)) hab
  rw [sigmaMinus_involutive _ (sigmaMinus_mem_aPos χ ha),
    sigmaMinus_involutive _ (sigmaMinus_mem_aPos χ hb)] at h1
  have h2 := congrArg (sigmaMinus χ) h1
  rwa [sigmaMinus_involutive χ ha, sigmaMinus_involutive χ hb] at h2

lemma Rphi_iter_injOn_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    Set.InjOn (Rphi χ)^[k] (aPos cs : Set (B →₀ ℝ)) := by
  induction k with
  | zero => intro a _ b _ h; exact h
  | succ k ih =>
    intro a ha b hb h
    simp only [Function.iterate_succ_apply'] at h
    exact ih ha hb (Rphi_injOn_aPos χ (Rphi_iter_mem_aPos χ k ha) (Rphi_iter_mem_aPos χ k hb) h)

lemma Rphi_periodic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    ∃ m : ℕ, 0 < m ∧ (Rphi χ)^[m] a = a ∧ (Rphi χ)^[m] b = b := by
  let f : ℕ → (B →₀ ℝ) × (B →₀ ℝ) := fun k => ((Rphi χ)^[k] a, (Rphi χ)^[k] b)
  have hmem : ∀ k, f k ∈ ((aPos cs) ×ˢ (aPos cs) : Finset _) := fun k =>
    Finset.mem_product.mpr ⟨Rphi_iter_mem_aPos χ k ha, Rphi_iter_mem_aPos χ k hb⟩
  obtain ⟨k₁, k₂, hlt, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (⟨f k, hmem k⟩ : ((aPos cs) ×ˢ (aPos cs))))
  have hpair : f k₁ = f k₂ := congrArg Subtype.val heq
  clear heq
  have go : ∀ k1 k2, k1 < k2 → f k1 = f k2 →
      ∃ m : ℕ, 0 < m ∧ (Rphi χ)^[m] a = a ∧ (Rphi χ)^[m] b = b := by
    intro k1 k2 hkl hpair
    refine ⟨k2 - k1, Nat.sub_pos_of_lt hkl, ?_, ?_⟩
    · have h1 := congrArg Prod.fst hpair
      dsimp [f] at h1
      have hadd : k2 = k1 + (k2 - k1) := (Nat.add_sub_of_le hkl.le).symm
      rw [hadd, Function.iterate_add_apply] at h1
      exact Rphi_iter_injOn_aPos χ k1 (Rphi_iter_mem_aPos χ (k2 - k1) ha) ha h1.symm
    · have h2 := congrArg Prod.snd hpair
      dsimp [f] at h2
      have hadd : k2 = k1 + (k2 - k1) := (Nat.add_sub_of_le hkl.le).symm
      rw [hadd, Function.iterate_add_apply] at h2
      exact Rphi_iter_injOn_aPos χ k1 (Rphi_iter_mem_aPos χ (k2 - k1) hb) hb h2.symm
  rcases Nat.lt_or_gt_of_ne hlt with hkl | hkl
  · exact go k₁ k₂ hkl hpair
  · exact go k₂ k₁ hkl hpair.symm

lemma Rphi_flip_sigmaMinus {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (Rphi (flipBicolouring χ))^[k] (sigmaMinus χ a) = sigmaMinus χ ((Rphi χ)^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hmem : (Rphi χ)^[k] a ∈ aPos cs := Rphi_iter_mem_aPos χ k ha
    rw [Rphi_eq_sigma (flipBicolouring χ) (sigmaMinus_mem_aPos χ hmem), sigmaMinus_eq_flip,
      Rphi_eq_sigma χ hmem]

lemma sigmaMinus_coord_of_colour_true {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i : B} (hi : χ.colour i = true) (v : B →₀ ℝ) :
    (sigmaMinus χ v) i = v i := by
  dsimp [sigmaMinus]
  split_ifs
  · rfl
  · rw [bicolouring_prod_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, simpleRoot_apply]
    have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
        2 * M.geometricForm (simpleRoot x) v * (if x = i then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxi : x ≠ i := fun h => by rw [h, hi] at hx; simp at hx
      simp [hxi]
    rw [hs0, sub_zero]

lemma compat_sigmaMinus {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ a b → Compat (flipBicolouring χ) (sigmaMinus χ a) (sigmaMinus χ b) := by
  rintro ⟨k, i, hka, hkb⟩
  have hk_pos : ∃ k' : ℕ, 0 < k' ∧ (Rphi χ)^[k'] a = -simpleRoot i ∧ ((Rphi χ)^[k'] b) i = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨m, hm, hma, hmb⟩ := Rphi_periodic χ ha hb
      exact ⟨m, hm, by rw [hma]; exact hka, by rw [hmb]; exact hkb⟩
    · exact ⟨k, hk, hka, hkb⟩
  obtain ⟨k', hk', hk'a, hk'b⟩ := hk_pos
  by_cases hi : χ.colour i = true
  · refine ⟨k', i, ?_, ?_⟩
    · rw [Rphi_flip_sigmaMinus χ k' ha, hk'a]
      exact sigmaMinus_neg_simpleRoot_of_true χ hi
    · rw [Rphi_flip_sigmaMinus χ k' hb, sigmaMinus_coord_of_colour_true χ hi, hk'b]
  · have hif : χ.colour i = false := Bool.eq_false_of_not_eq_true hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
    have hma_mem : (Rphi χ)^[m] a ∈ aPos cs := Rphi_iter_mem_aPos χ m ha
    have hmb_mem : (Rphi χ)^[m] b ∈ aPos cs := Rphi_iter_mem_aPos χ m hb
    have hstep_a : sigmaMinus (flipBicolouring χ) (sigmaMinus χ ((Rphi χ)^[m] a)) = -simpleRoot i := by
      rw [← Rphi_eq_sigma χ hma_mem, ← Function.iterate_succ_apply' (Rphi χ) m a]
      exact hk'a
    have hflip_i : (flipBicolouring χ).colour i = true := by simp [flipBicolouring, hif]
    have hsigma_a : sigmaMinus χ ((Rphi χ)^[m] a) = -simpleRoot i := by
      have hinv := congrArg (sigmaMinus (flipBicolouring χ)) hstep_a
      rw [sigmaMinus_involutive _ (sigmaMinus_mem_aPos χ hma_mem)] at hinv
      rw [hinv, sigmaMinus_neg_simpleRoot_of_true (flipBicolouring χ) hflip_i]
    refine ⟨m, i, ?_, ?_⟩
    · rw [Rphi_flip_sigmaMinus χ m ha, hsigma_a]
    · rw [Rphi_flip_sigmaMinus χ m hb]
      have hstep_b : sigmaMinus (flipBicolouring χ) (sigmaMinus χ ((Rphi χ)^[m] b)) =
          (Rphi χ)^[m + 1] b := by
        rw [← Rphi_eq_sigma χ hmb_mem, ← Function.iterate_succ_apply' (Rphi χ) m b]
      have hcoord : (sigmaMinus (flipBicolouring χ) (sigmaMinus χ ((Rphi χ)^[m] b))) i =
          (sigmaMinus χ ((Rphi χ)^[m] b)) i :=
        sigmaMinus_coord_of_colour_true (flipBicolouring χ) hflip_i _
      rw [hstep_b] at hcoord
      rw [← hcoord, hk'b]

/-! ### Stage 3a: Perron-Frobenius eigenvector & chamber uniqueness -/

lemma coxeterMatrix_ne_zero (Q : CoxFactor) {i j : Q.B} (hij : i ≠ j) :
    Q.M.M i j ≠ 0 := by
  intro h0
  let z : Q.B →₀ ℝ := simpleRoot i + simpleRoot j
  have hz_ne : z ≠ 0 := by
    intro h
    have hcoord := congrArg (fun f : Q.B →₀ ℝ => f i) h
    simp [z, simpleRoot_apply, Ne.symm hij] at hcoord
  have hpos := Glue.geometricForm_pos Q.cs z hz_ne
  have hj0 : Q.M.M j i = 0 := by rw [Q.M.symmetric]; exact h0
  have hform : Q.M.geometricForm z z = 0 := by
    dsimp [z]
    simp only [map_add, LinearMap.add_apply, geometricForm_simpleRoot_self,
      Glue.geometricForm_simpleRoot_simpleRoot, h0, hj0, Nat.cast_zero, div_zero, Real.cos_zero]
    ring
  linarith

noncomputable def adjMat (Q : CoxFactor) (i j : Q.B) : ℝ :=
  if i = j then 0 else -2 * Q.M.geometricForm (simpleRoot i) (simpleRoot j)

lemma adjMat_symm (Q : CoxFactor) (i j : Q.B) : adjMat Q i j = adjMat Q j i := by
  dsimp [adjMat]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, Glue.geometricForm_comm]

lemma adjMat_nonneg (Q : CoxFactor) (i j : Q.B) : 0 ≤ adjMat Q i j := by
  dsimp [adjMat]
  split_ifs with h
  · exact le_rfl
  · have := geometricForm_simpleRoot_nonpos_of_ne (M := Q.M) h
    linarith

lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : ι, f i x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i).add ih

lemma coxeterGraph_adj_iff_adjMat_pos (Q : CoxFactor) (i j : Q.B) :
    (coxeterGraph Q.M).Adj i j ↔ 0 < adjMat Q i j := by
  by_cases hij : i = j
  · subst hij
    simp [adjMat]
  · have hadj : (coxeterGraph Q.M).Adj i j ↔ Q.M.M i j ≠ 2 := by
      dsimp [coxeterGraph, SimpleGraph.fromRel]
      simp [hij, Q.M.symmetric]
    rw [hadj]
    dsimp [adjMat]
    simp only [hij, ↓reduceIte, Glue.geometricForm_simpleRoot_simpleRoot]
    have hm1 : Q.M.M i j ≠ 1 := Q.M.off_diagonal i j hij
    have hm0 : Q.M.M i j ≠ 0 := coxeterMatrix_ne_zero Q hij
    constructor
    · intro hm2
      have hm3 : 3 ≤ Q.M.M i j := by omega
      have hpos : (0 : ℝ) < Real.pi / (Q.M.M i j : ℝ) := by positivity
      have hlt : Real.pi / (Q.M.M i j : ℝ) < Real.pi / 2 := by
        have : (2 : ℝ) < (Q.M.M i j : ℝ) := by exact_mod_cast (by omega : 2 < Q.M.M i j)
        exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two this
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
    · intro hpos hm2
      rw [hm2, Nat.cast_two, Real.cos_pi_div_two] at hpos
      linarith

lemma perron_frobenius (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B) :
    ∃ (v : Q.B → ℝ) (lam : ℝ),
      (∀ i, 0 < v i) ∧ (∑ i : Q.B, v i ^ 2 = 1) ∧ 0 < lam ∧ lam < 2 ∧
      ∀ i : Q.B, ∑ j : Q.B, adjMat Q i j * v j = lam * v i := by
  classical
  let Qform : (Q.B → ℝ) → ℝ := fun w => ∑ i : Q.B, ∑ j : Q.B, adjMat Q i j * w i * w j
  let S : Set (Q.B → ℝ) := {w : Q.B → ℝ | ∑ i : Q.B, w i ^ 2 = 1}
  have hS_closed : IsClosed S := by
    refine isClosed_singleton.preimage ?_
    exact continuous_sum_univ (fun i (w : Q.B → ℝ) => w i ^ 2) fun i => (continuous_apply i).pow 2
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : Q.B => Set.Icc (-1 : ℝ) 1 := by
    intro w hw i _
    have hsq : w i ^ 2 ≤ 1 := by
      calc w i ^ 2 ≤ ∑ j : Q.B, w j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
        _ = 1 := hw
    have habs : |w i| ≤ 1 := by nlinarith [sq_abs (w i), abs_nonneg (w i)]
    exact abs_le.mp habs
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨i_init⟩ := Q.irr.1
  let w_init : Q.B → ℝ := fun i => if i = i_init then 1 else 0
  have hw_init : w_init ∈ S := by
    change ∑ i : Q.B, w_init i ^ 2 = 1
    rw [Finset.sum_eq_single i_init]
    · simp [w_init]
    · intro i _ hi; simp [w_init, hi]
    · intro h; exfalso; exact h (Finset.mem_univ i_init)
  have hS_ne : S.Nonempty := ⟨w_init, hw_init⟩
  have hQ_cont : Continuous Qform := by
    refine continuous_sum_univ _ fun i => continuous_sum_univ _ fun j => ?_
    exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  obtain ⟨w, hwS, hwMax⟩ := hS_compact.exists_isMaxOn hS_ne hQ_cont.continuousOn
  let v : Q.B → ℝ := fun i => |w i|
  have hv_nn : ∀ i, 0 ≤ v i := fun i => abs_nonneg (w i)
  have hvS : v ∈ S := by
    change ∑ i : Q.B, |w i| ^ 2 = 1
    simp only [sq_abs]
    exact hwS
  have hv_ge_w : Qform w ≤ Qform v := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hmul : w i * w j ≤ |w i| * |w j| := by
      calc w i * w j ≤ |w i * w j| := le_abs_self _
        _ = |w i| * |w j| := abs_mul _ _
    have ha := adjMat_nonneg Q i j
    nlinarith
  have hvMax : ∀ u ∈ S, Qform u ≤ Qform v := fun u hu => le_trans (hwMax hu) hv_ge_w
  let Av : Q.B → ℝ := fun i => ∑ j : Q.B, adjMat Q i j * v j
  let lam : ℝ := Qform v
  have hsymm_form : ∀ f g : Q.B → ℝ,
      ∑ i : Q.B, f i * (∑ j : Q.B, adjMat Q i j * g j) =
      ∑ i : Q.B, g i * (∑ j : Q.B, adjMat Q i j * f j) := by
    intro f g
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [adjMat_symm]
    ring
  have hQ_inner : ∀ f : Q.B → ℝ, Qform f = ∑ i : Q.B, f i * (∑ j : Q.B, adjMat Q i j * f j) := by
    intro f
    dsimp [Qform]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hv_Av : ∑ i : Q.B, v i * Av i = lam := (hQ_inner v).symm
  let r : Q.B → ℝ := fun i => Av i - lam * v i
  have hvr : ∑ i : Q.B, v i * r i = 0 := by
    calc ∑ i : Q.B, v i * r i = ∑ i : Q.B, (v i * Av i - lam * v i ^ 2) :=
          Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
      _ = (∑ i : Q.B, v i * Av i) - lam * (∑ i : Q.B, v i ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = lam - lam * 1 := by rw [hv_Av, hvS]
      _ = 0 := by ring
  let R2 : ℝ := ∑ i : Q.B, r i ^ 2
  have hr_Av : ∑ i : Q.B, r i * Av i = R2 := by
    calc ∑ i : Q.B, r i * Av i = ∑ i : Q.B, (r i ^ 2 + lam * (v i * r i)) :=
          Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
      _ = R2 + lam * (∑ i : Q.B, v i * r i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = R2 := by rw [hvr, mul_zero, add_zero]
  have hR2_zero : R2 = 0 := by
    by_contra hR2_ne
    have hR2_nonneg : 0 ≤ R2 := Finset.sum_nonneg fun i _ => sq_nonneg (r i)
    have hR2_pos : 0 < R2 := lt_of_le_of_ne hR2_nonneg (Ne.symm hR2_ne)
    let Qr := Qform r
    let t : ℝ := R2 / (|Qr - lam * R2| + 1)
    have ht_pos : 0 < t := by positivity
    let D2 : ℝ := 1 + t ^ 2 * R2
    have hD2_pos : 0 < D2 := by positivity
    let D : ℝ := Real.sqrt D2
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2_pos
    have hD_sq : D ^ 2 = D2 := Real.sq_sqrt hD2_pos.le
    let u : Q.B → ℝ := fun i => (v i + t * r i) / D
    have hnorm : ∑ i : Q.B, (v i + t * r i) ^ 2 = D2 := by
      have hexp : ∀ i : Q.B, (v i + t * r i) ^ 2 =
          v i ^ 2 + 2 * t * (v i * r i) + t ^ 2 * r i ^ 2 := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hvS, hvr, mul_zero, add_zero]
    have huS : u ∈ S := by
      change ∑ i : Q.B, ((v i + t * r i) / D) ^ 2 = 1
      calc ∑ i : Q.B, ((v i + t * r i) / D) ^ 2
          = (∑ i : Q.B, (v i + t * r i) ^ 2) / D ^ 2 := by
            simp_rw [div_pow, ← Finset.sum_div]
        _ = D2 / D2 := by rw [hnorm, hD_sq]
        _ = 1 := div_self hD2_pos.ne'
    have hQ_vtr : Qform (fun i => v i + t * r i) = lam + 2 * t * R2 + t ^ 2 * Qr := by
      have hexp : ∀ i, (v i + t * r i) * (∑ j : Q.B, adjMat Q i j * (v j + t * r j)) =
          v i * Av i + t * (r i * Av i + v i * (∑ j : Q.B, adjMat Q i j * r j)) +
          t ^ 2 * (r i * (∑ j : Q.B, adjMat Q i j * r j)) := by
        intro i
        have hs : ∑ j : Q.B, adjMat Q i j * (v j + t * r j) =
            Av i + t * ∑ j : Q.B, adjMat Q i j * r j := by
          have hterm : ∀ j : Q.B, adjMat Q i j * (v j + t * r j) =
              adjMat Q i j * v j + t * (adjMat Q i j * r j) := fun j => by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        rw [hs]
        ring
      rw [hQ_inner]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcross : ∑ i : Q.B, v i * (∑ j : Q.B, adjMat Q i j * r j) = R2 := by
        rw [hsymm_form]; exact hr_Av
      rw [hv_Av, hQ_inner r |>.symm]
      have hsum_cross : ∑ i : Q.B, (r i * Av i + v i * (∑ j : Q.B, adjMat Q i j * r j)) = 2 * R2 := by
        rw [Finset.sum_add_distrib, hr_Av, hcross]; ring
      rw [hsum_cross]
      dsimp [Qr]
      ring
    have hQu : Qform u = Qform (fun i => v i + t * r i) / D2 := by
      rw [hQ_inner u, hQ_inner (fun i => v i + t * r i), Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u]
      rw [← hD_sq]
      field_simp [hD_pos.ne']
    have hbound : -R2 < t * (Qr - lam * R2) := by
      have h1 : t * |Qr - lam * R2| < R2 := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < |Qr - lam * R2| + 1)]
        nlinarith [abs_nonneg (Qr - lam * R2)]
      have h2 := neg_abs_le (Qr - lam * R2)
      nlinarith
    have hstrict : lam * D2 < Qform (fun i => v i + t * r i) := by
      rw [hQ_vtr]
      dsimp [D2]
      nlinarith
    have hQu_gt : lam < Qform u := by
      rw [hQu, lt_div_iff₀ hD2_pos]
      exact hstrict
    exact absurd (hvMax u huS) (not_le.mpr hQu_gt)
  have hAv_eq : ∀ i : Q.B, Av i = lam * v i := by
    intro i
    have hri_sq : r i ^ 2 = 0 := by
      have hle : r i ^ 2 ≤ R2 := Finset.single_le_sum (fun j _ => sq_nonneg (r j)) (Finset.mem_univ i)
      rw [hR2_zero] at hle
      exact le_antisymm hle (sq_nonneg (r i))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hri_sq)
  have hcard1 : 1 < Fintype.card Q.B := by omega
  obtain ⟨i0, i1, hi01⟩ := Fintype.one_lt_card_iff.mp hcard1
  have hex_adj : ∃ j0 : Q.B, (coxeterGraph Q.M).Adj i0 j0 := by
    obtain ⟨p⟩ := Q.irr.2 i0 i1
    cases p with
    | nil => exact absurd rfl hi01
    | @cons _ b _ h _ => exact ⟨b, h⟩
  obtain ⟨j0, hadj0⟩ := hex_adj
  have hij0 : i0 ≠ j0 := hadj0.ne
  have hA_pos0 : 0 < adjMat Q i0 j0 := (coxeterGraph_adj_iff_adjMat_pos Q i0 j0).mp hadj0
  let w_test : Q.B → ℝ := fun i => if i = i0 ∨ i = j0 then 1 / Real.sqrt 2 else 0
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hw_test_S : w_test ∈ S := by
    change ∑ i : Q.B, w_test i ^ 2 = 1
    have hsum : ∑ i : Q.B, w_test i ^ 2 =
        w_test i0 ^ 2 + w_test j0 ^ 2 +
        ∑ i ∈ (Finset.univ.erase i0).erase j0, w_test i ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hj_in : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij0.symm, Finset.mem_univ j0⟩
      rw [← Finset.add_sum_erase _ _ hj_in]
      ring
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase j0, w_test i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_erase] at hi
      simp [w_test, hi.1, hi.2.1]
    rw [hsum, hrest, add_zero]
    simp [w_test]
    norm_num
  have hQ_test : Qform w_test = adjMat Q i0 j0 := by
    have hsplit : ∀ f : Q.B → ℝ,
        ∑ i : Q.B, f i = f i0 + f j0 + ∑ i ∈ (Finset.univ.erase i0).erase j0, f i := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hj_in : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij0.symm, Finset.mem_univ j0⟩
      rw [← Finset.add_sum_erase _ _ hj_in]
      ring
    dsimp [Qform]
    simp_rw [hsplit (fun i => ∑ j : Q.B, adjMat Q i j * w_test i * w_test j)]
    have hinner : ∀ i : Q.B,
        (i = i0 ∨ i = j0) →
        (∑ j : Q.B, adjMat Q i j * w_test i * w_test j) =
        adjMat Q i i0 * w_test i * w_test i0 + adjMat Q i j0 * w_test i * w_test j0 := by
      intro i _
      rw [hsplit (fun j => adjMat Q i j * w_test i * w_test j)]
      have hz : ∑ j ∈ (Finset.univ.erase i0).erase j0, adjMat Q i j * w_test i * w_test j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_erase] at hj
        simp [w_test, hj.1, hj.2.1]
      rw [hz, add_zero]
    have houter0 : ∑ i ∈ (Finset.univ.erase i0).erase j0,
        (∑ j : Q.B, adjMat Q i j * w_test i * w_test j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
      simp only [Finset.mem_erase] at hi
      simp [w_test, hi.1, hi.2.1]
    rw [hinner i0 (Or.inl rfl), hinner j0 (Or.inr rfl), houter0, add_zero]
    have hself0 : adjMat Q i0 i0 = 0 := by simp [adjMat]
    have hself1 : adjMat Q j0 j0 = 0 := by simp [adjMat]
    have hwt0 : w_test i0 = 1 / Real.sqrt 2 := by simp [w_test]
    have hwt1 : w_test j0 = 1 / Real.sqrt 2 := by simp [w_test]
    rw [hself0, hself1, hwt0, hwt1, adjMat_symm Q j0 i0]
    calc 0 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
          adjMat Q i0 j0 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
          (adjMat Q i0 j0 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
          0 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2))
        = 2 * adjMat Q i0 j0 * ((1 / Real.sqrt 2) ^ 2) := by ring
      _ = adjMat Q i0 j0 := by rw [hsq2]; ring
  have hlam_pos : 0 < lam := lt_of_lt_of_le hA_pos0 (hQ_test ▸ hvMax w_test hw_test_S)
  have hex_vpos : ∃ k0 : Q.B, 0 < v k0 := by
    by_contra hno
    push Not at hno
    have hv0 : ∀ i : Q.B, v i = 0 := fun i => le_antisymm (hno i) (hv_nn i)
    have hzero : ∑ i : Q.B, v i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hv0 i]
    have hvS' : ∑ i : Q.B, v i ^ 2 = 1 := hvS
    linarith
  obtain ⟨k0, hk0_pos⟩ := hex_vpos
  have hv_pos : ∀ i : Q.B, 0 < v i := by
    have hv_step : ∀ {a b : Q.B}, (coxeterGraph Q.M).Adj a b → 0 < v b → 0 < v a := by
      intro a b hadj hb
      have hab : 0 < adjMat Q a b := (coxeterGraph_adj_iff_adjMat_pos Q a b).mp hadj
      have hterm : adjMat Q a b * v b ≤ ∑ j : Q.B, adjMat Q a j * v j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (adjMat_nonneg Q a j) (hv_nn j)) (Finset.mem_univ b)
      have hpos_prod : 0 < adjMat Q a b * v b := mul_pos hab hb
      have hlam_va : 0 < lam * v a := by
        calc 0 < adjMat Q a b * v b := hpos_prod
          _ ≤ Av a := hterm
          _ = lam * v a := hAv_eq a
      exact (mul_pos_iff_of_pos_left hlam_pos).mp hlam_va
    have hv_walk : ∀ {x y : Q.B}, (coxeterGraph Q.M).Walk x y → 0 < v y → 0 < v x := by
      intro x y p hy
      induction p with
      | nil => exact hy
      | cons hadj _ ih => exact hv_step hadj (ih hy)
    intro i
    obtain ⟨p⟩ := Q.irr.2 i k0
    exact hv_walk p hk0_pos
  have hlam_lt2 : lam < 2 := by
    let vRoot : Q.B →₀ ℝ := ∑ i : Q.B, v i • simpleRoot i
    have hvRoot_ne : vRoot ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun f : Q.B →₀ ℝ => f k0) h0
      simp only [vRoot, finsupp_sum_apply_fsu, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        simpleRoot_apply, Finsupp.coe_zero, Pi.zero_apply] at hcoord
      have hsum : ∑ i : Q.B, v i * (if i = k0 then 1 else 0) = v k0 := by
        rw [Finset.sum_eq_single k0]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exfalso; exact h (Finset.mem_univ k0)
      rw [hsum] at hcoord
      linarith
    have hform_pos := Glue.geometricForm_pos Q.cs vRoot hvRoot_ne
    have hform_eq : Q.M.geometricForm vRoot vRoot = 1 - lam / 2 := by
      dsimp [vRoot]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hsplit : ∀ i : Q.B,
          v i * (∑ j : Q.B, v j * Q.M.geometricForm (simpleRoot j) (simpleRoot i)) =
          v i ^ 2 - (1 / 2 : ℝ) * (v i * ∑ j : Q.B, adjMat Q i j * v j) := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum]
        have hdiag : ∀ j : Q.B,
            v i * (v j * Q.M.geometricForm (simpleRoot j) (simpleRoot i)) =
            (if i = j then v i ^ 2 else 0) - (1 / 2 : ℝ) * (v i * (adjMat Q i j * v j)) := by
          intro j
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, geometricForm_simpleRoot_self, adjMat, mul_zero, zero_mul, sub_zero]
            ring
          · rw [Glue.geometricForm_comm (simpleRoot j) (simpleRoot i)]
            simp only [hij, ↓reduceIte, adjMat]
            ring
        simp_rw [hdiag, Finset.sum_sub_distrib]
        have hsum_diag : ∑ j : Q.B, (if i = j then v i ^ 2 else 0) = v i ^ 2 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exfalso; exact h (Finset.mem_univ i)
        rw [hsum_diag, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ i : Q.B, v i ^ 2) - 1 / 2 * (∑ i : Q.B, v i * Av i) = 1 - lam / 2
      rw [hvS, hv_Av]
      ring
    linarith
  exact ⟨v, lam, hv_pos, hvS, hlam_pos, hlam_lt2, hAv_eq⟩

lemma chambers_unique (Q : CoxFactor) {x : Q.B →₀ ℝ}
    (hx : ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) x)
    {w : Q.G} (hw : Q.cs.geometricRepresentation w x = x) : w = 1 := by
  by_contra hw1
  have hwinv1 : w⁻¹ ≠ 1 := inv_ne_one.mpr hw1
  obtain ⟨i, hdi⟩ := Q.cs.exists_rightDescent_of_ne_one hwinv1
  let γ := -Q.cs.geometricRepresentation w⁻¹ (simpleRoot i)
  have hγ_nn : IsNonneg γ := nonneg_neg_of_isRightDescent Q.cs w⁻¹ i hdi
  have hγ_form : Q.M.geometricForm γ γ = 1 := by
    simp only [γ, map_neg, LinearMap.neg_apply, neg_neg,
      Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0] at hγ_form
    simp at hγ_form
  have hγ_pos_coord : ∃ j : Q.B, 0 < γ j := by
    by_contra hno
    push Not at hno
    apply hγ_ne
    ext j
    exact le_antisymm (hno j) (hγ_nn j)
  have hγ_x_pos : 0 < Q.M.geometricForm γ x := by
    conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu γ]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hγ_nn j) (hx j).le) ?_
    obtain ⟨j, hj⟩ := hγ_pos_coord
    exact ⟨j, Finset.mem_univ j, mul_pos hj (hx j)⟩
  have hcontra : Q.M.geometricForm (simpleRoot i) x = -Q.M.geometricForm γ x := by
    have h1 := F59.BaseApi.bh_form_sigma_right Q.cs w (simpleRoot i) x
    rw [hw] at h1
    dsimp [γ]
    rw [map_neg, LinearMap.neg_apply, ← h1]
    ring
  linarith [hx i]

/-! ### Stage 3b: 2D Coxeter plane, dihedral order `m_0`, and longest element `w_0` -/

lemma cos_lt_one_of_pos_of_lt_two_pi {x : ℝ} (h0 : 0 < x) (h2pi : x < 2 * Real.pi) :
    Real.cos x < 1 := by
  have h1 : 0 < x / 2 := by linarith
  have h2 : x / 2 < Real.pi := by linarith
  have hsin : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have hx : x = x / 2 + x / 2 := by ring
    conv_lhs => rw [hx, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  nlinarith [sq_pos_of_pos hsin]

lemma cos_add_nat_two_pi (x : ℝ) (k : ℕ) :
    Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]
    linarith

lemma sin_add_nat_two_pi (x : ℝ) (k : ℕ) :
    Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, Real.sin_add, Real.cos_two_pi, Real.sin_two_pi]
    linarith

lemma exists_nat_mul_two_pi_of_cos_eq_one {ψ : ℝ} (hpos : 0 < ψ) (hcos : Real.cos ψ = 1) :
    ∃ k : ℕ, 0 < k ∧ ψ = (k : ℝ) * (2 * Real.pi) := by
  let q : ℕ := Nat.floor (ψ / (2 * Real.pi))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hq_le : (q : ℝ) ≤ ψ / (2 * Real.pi) := Nat.floor_le (div_nonneg hpos.le h2pi_pos.le)
  have hq_lt : ψ / (2 * Real.pi) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  let r : ℝ := ψ - (q : ℝ) * (2 * Real.pi)
  have hr_nn : 0 ≤ r := by
    have := (le_div_iff₀ h2pi_pos).mp hq_le
    dsimp [r]; linarith
  have hr_lt : r < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp hq_lt
    dsimp [r]; linarith
  have hcos_r : Real.cos r = 1 := by
    have hψ : ψ = r + (q : ℝ) * (2 * Real.pi) := by dsimp [r]; ring
    rw [hψ, cos_add_nat_two_pi] at hcos
    exact hcos
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr_ne)
    linarith [cos_lt_one_of_pos_of_lt_two_pi hr_pos hr_lt]
  have hψ_eq : ψ = (q : ℝ) * (2 * Real.pi) := by dsimp [r] at hr0; linarith
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq0 : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq_eq0, Nat.cast_zero, zero_mul] at hψ_eq
    linarith
  exact ⟨q, hq_pos, hψ_eq⟩

lemma exists_mul_mod_eq_one_of_coprime {k m : ℕ} (hm : 3 ≤ m) (hcop : Nat.Coprime k m) :
    ∃ a q : ℕ, a * k = m * q + 1 := by
  classical
  let S := Finset.range m
  let f : ℕ → ℕ := fun x => (x * k) % m
  have himg_sub : S.image f ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_range] at hx hy
    have go : ∀ a b : ℕ, a < m → b < m → a ≤ b → (a * k) % m = (b * k) % m → a = b := by
      intro a b ha hb hab heq
      have hmod : (b - a) * k % m = 0 := by
        have hm1 : (a * k) % m = (b * k) % m := heq
        have hd : m ∣ (b * k - a * k) := by
          exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right k hab)).mp hm1
        rw [← Nat.sub_mul] at hd
        exact Nat.mod_eq_zero_of_dvd hd
      have hdvd : m ∣ (b - a) * k := Nat.dvd_of_mod_eq_zero hmod
      have hdvd' : m ∣ (b - a) := hcop.symm.dvd_of_dvd_mul_right hdvd
      have hlt : b - a < m := by omega
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
      omega
    rcases le_total x y with hle | hle
    · exact go x y hx hy hle hxy
    · exact (go y x hy hx hle hxy.symm).symm
  have hcard_eq : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  have himg_eq : S.image f = S := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
  have h1_mem : 1 ∈ S.image f := himg_eq.symm ▸ Finset.mem_range.mpr (by omega)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1_mem
  refine ⟨a, (a * k) / m, ?_⟩
  have hdm := Nat.div_add_mod (a * k) m
  dsimp [f] at ha
  omega

lemma coxPlane_basis (Q : CoxFactor) (v : Q.B → ℝ) (lam : ℝ)
    (_hv_pos : ∀ i : Q.B, 0 < v i) (hvS : ∑ i : Q.B, v i ^ 2 = 1)
    (hlam_pos : 0 < lam) (hlam_lt2 : lam < 2)
    (hAv_eq : ∀ i : Q.B, ∑ j : Q.B, adjMat Q i j * v j = lam * v i) :
    ∃ (e1 e2 : Q.B →₀ ℝ) (θ : ℝ) (i_plus : Q.B),
      Q.chi.colour i_plus = true ∧
      0 < θ ∧ θ < Real.pi / 2 ∧
      Q.M.geometricForm e1 e1 = 1 ∧
      Q.M.geometricForm e2 e2 = 1 ∧
      Q.M.geometricForm e1 e2 = 0 ∧
      (∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod true) (Real.cos φ • e1 + Real.sin φ • e2) =
        Real.cos (θ - φ) • e1 + Real.sin (θ - φ) • e2) ∧
      (∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod false) (Real.cos φ • e1 + Real.sin φ • e2) =
        Real.cos (-θ - φ) • e1 + Real.sin (-θ - φ) • e2) ∧
      (∀ i : Q.B, ∀ φ : ℝ,
        (Q.chi.colour i = true →
          Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
            Real.sqrt 2 * v i * Real.sin (θ / 2 - φ)) ∧
        (Q.chi.colour i = false →
          Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
            Real.sqrt 2 * v i * Real.sin (θ / 2 + φ))) := by
  classical
  let Splus := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = true)
  let Sminus := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = false)
  let uplus : Q.B →₀ ℝ := ∑ i ∈ Splus, v i • simpleRoot i
  let uminus : Q.B →₀ ℝ := ∑ j ∈ Sminus, v j • simpleRoot j
  have hcol_disj : ∀ i j : Q.B, Q.chi.colour i = Q.chi.colour j → i ≠ j →
      Q.M.geometricForm (simpleRoot i) (simpleRoot j) = 0 :=
    fun i j hc hij => comm_geometricForm_zero Q.cs hij (Q.chi.comm i j hc)
  have huplus_dot : ∀ i : Q.B, Q.chi.colour i = true →
      Q.M.geometricForm (simpleRoot i) uplus = v i := by
    intro i hi
    dsimp [uplus]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
    · intro j hj hji
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [map_smul, hcol_disj i j (hi.trans hj.symm) hji.symm, smul_eq_mul, mul_zero]
    · intro hni
      exfalso; apply hni; simp [Splus, hi]
  have huminus_dot : ∀ j : Q.B, Q.chi.colour j = false →
      Q.M.geometricForm (simpleRoot j) uminus = v j := by
    intro j hj
    dsimp [uminus]
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
    · intro k hk hkj
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [map_smul, hcol_disj j k (hj.trans hk.symm) hkj.symm, smul_eq_mul, mul_zero]
    · intro hnj
      exfalso; apply hnj; simp [Sminus, hj]
  have huplus_uminus_i : ∀ i : Q.B, Q.chi.colour i = true →
      Q.M.geometricForm (simpleRoot i) uminus = -(1 / 2 : ℝ) * lam * v i := by
    intro i hi
    dsimp [uminus]
    rw [map_sum]
    have hsplit : ∑ j ∈ Sminus, Q.M.geometricForm (simpleRoot i) (v j • simpleRoot j) =
        -(1 / 2 : ℝ) * ∑ j : Q.B, adjMat Q i j * v j := by
      have hterm : ∀ j : Q.B, -(1 / 2 : ℝ) * (adjMat Q i j * v j) =
          if Q.chi.colour j = false then Q.M.geometricForm (simpleRoot i) (v j • simpleRoot j) else 0 := by
        intro j
        by_cases hj : Q.chi.colour j = false
        · simp only [hj, ↓reduceIte, map_smul, smul_eq_mul]
          have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; simp at hj
          simp [adjMat, hij]
          ring
        · have hj_t : Q.chi.colour j = true := Bool.eq_true_of_not_eq_false hj
          simp only [hj]
          by_cases hij : i = j
          · subst hij; simp [adjMat]
          · simp [adjMat, hij, hcol_disj i j (hi.trans hj_t.symm) hij]
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
    rw [hsplit, hAv_eq i]
    ring
  have huminus_uplus_j : ∀ j : Q.B, Q.chi.colour j = false →
      Q.M.geometricForm (simpleRoot j) uplus = -(1 / 2 : ℝ) * lam * v j := by
    intro j hj
    dsimp [uplus]
    rw [map_sum]
    have hsplit : ∑ i ∈ Splus, Q.M.geometricForm (simpleRoot j) (v i • simpleRoot i) =
        -(1 / 2 : ℝ) * ∑ i : Q.B, adjMat Q j i * v i := by
      have hterm : ∀ i : Q.B, -(1 / 2 : ℝ) * (adjMat Q j i * v i) =
          if Q.chi.colour i = true then Q.M.geometricForm (simpleRoot j) (v i • simpleRoot i) else 0 := by
        intro i
        by_cases hi : Q.chi.colour i = true
        · simp only [hi, ↓reduceIte, map_smul, smul_eq_mul]
          have hji : j ≠ i := fun h => by subst h; rw [hj] at hi; simp at hi
          simp [adjMat, hji]
          ring
        · have hi_f : Q.chi.colour i = false := Bool.eq_false_of_not_eq_true hi
          simp only [hi]
          by_cases hji : j = i
          · subst hji; simp [adjMat]
          · simp [adjMat, hji, hcol_disj j i (hj.trans hi_f.symm) hji]
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
    rw [hsplit, hAv_eq j]
    ring
  have hcross1 : Q.M.geometricForm uplus uminus = -(1 / 2 : ℝ) * lam * ∑ i ∈ Splus, v i ^ 2 := by
    dsimp [uplus]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcongr : ∑ i ∈ Splus, v i * Q.M.geometricForm (simpleRoot i) uminus =
        ∑ i ∈ Splus, -(1 / 2 : ℝ) * lam * v i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [huplus_uminus_i i hi]
      ring
    rw [hcongr, ← Finset.mul_sum]
  have hcross2 : Q.M.geometricForm uminus uplus = -(1 / 2 : ℝ) * lam * ∑ j ∈ Sminus, v j ^ 2 := by
    dsimp [uminus]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcongr : ∑ j ∈ Sminus, v j * Q.M.geometricForm (simpleRoot j) uplus =
        ∑ j ∈ Sminus, -(1 / 2 : ℝ) * lam * v j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [huminus_uplus_j j hj]
      ring
    rw [hcongr, ← Finset.mul_sum]
  have hsum_pm_eq : ∑ i ∈ Splus, v i ^ 2 = ∑ j ∈ Sminus, v j ^ 2 := by
    have hcomm := Glue.geometricForm_comm (M := Q.M) uplus uminus
    rw [hcross1, hcross2] at hcomm
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    nlinarith
  have hsum_split : (∑ i ∈ Splus, v i ^ 2) + (∑ j ∈ Sminus, v j ^ 2) = 1 := by
    have hdisj : Disjoint Splus Sminus := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Splus, Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rw [hi1] at hi2; simp at hi2
    have hunion : Splus ∪ Sminus = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Splus, Sminus, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases Q.chi.colour i <;> simp
    rw [← Finset.sum_union hdisj, hunion]
    exact hvS
  have hnorm_p : ∑ i ∈ Splus, v i ^ 2 = (1 / 2 : ℝ) := by linarith
  have hnorm_m : ∑ j ∈ Sminus, v j ^ 2 = (1 / 2 : ℝ) := by linarith
  have hSplus_ne : Splus.Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty.mp hno, Finset.sum_empty] at hnorm_p
    linarith
  have hfu_pp : Q.M.geometricForm uplus uplus = 1 / 2 := by
    conv_lhs => arg 1; dsimp [uplus]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcongr : ∑ i ∈ Splus, v i * Q.M.geometricForm (simpleRoot i) uplus = ∑ i ∈ Splus, v i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [huplus_dot i hi]; ring
    rw [hcongr, hnorm_p]
  have hfu_mm : Q.M.geometricForm uminus uminus = 1 / 2 := by
    conv_lhs => arg 1; dsimp [uminus]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcongr : ∑ j ∈ Sminus, v j * Q.M.geometricForm (simpleRoot j) uminus = ∑ j ∈ Sminus, v j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [huminus_dot j hj]; ring
    rw [hcongr, hnorm_m]
  have hfu_pm : Q.M.geometricForm uplus uminus = -lam / 4 := by
    rw [hcross1, hnorm_p]; ring
  have hfu_mp : Q.M.geometricForm uminus uplus = -lam / 4 := by
    rw [Glue.geometricForm_comm, hfu_pm]
  let splus := Q.cs.geometricRepresentation (Q.chi.prod true)
  let sminus := Q.cs.geometricRepresentation (Q.chi.prod false)
  have hsplus_p : splus uplus = -uplus := by
    dsimp [splus]
    rw [bicolouring_prod_apply]
    have hsum : ∑ i ∈ Splus, (2 * Q.M.geometricForm (simpleRoot i) uplus) • simpleRoot i = (2 : ℝ) • uplus := by
      dsimp [uplus]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [huplus_dot i hi, smul_smul]
    change uplus - ∑ i ∈ Splus, (2 * Q.M.geometricForm (simpleRoot i) uplus) • simpleRoot i = -uplus
    rw [hsum]; module
  have hsminus_m : sminus uminus = -uminus := by
    dsimp [sminus]
    rw [bicolouring_prod_apply]
    have hsum : ∑ j ∈ Sminus, (2 * Q.M.geometricForm (simpleRoot j) uminus) • simpleRoot j = (2 : ℝ) • uminus := by
      dsimp [uminus]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [huminus_dot j hj, smul_smul]
    change uminus - ∑ j ∈ Sminus, (2 * Q.M.geometricForm (simpleRoot j) uminus) • simpleRoot j = -uminus
    rw [hsum]; module
  have hsplus_m : splus uminus = uminus + lam • uplus := by
    dsimp [splus]
    rw [bicolouring_prod_apply]
    have hsum : ∑ i ∈ Splus, (2 * Q.M.geometricForm (simpleRoot i) uminus) • simpleRoot i = -lam • uplus := by
      dsimp [uplus]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [huplus_uminus_i i hi, smul_smul]
      congr 1; ring
    change uminus - ∑ i ∈ Splus, (2 * Q.M.geometricForm (simpleRoot i) uminus) • simpleRoot i = uminus + lam • uplus
    rw [hsum]; module
  have hsminus_p : sminus uplus = uplus + lam • uminus := by
    dsimp [sminus]
    rw [bicolouring_prod_apply]
    have hsum : ∑ j ∈ Sminus, (2 * Q.M.geometricForm (simpleRoot j) uplus) • simpleRoot j = -lam • uminus := by
      dsimp [uminus]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [huminus_uplus_j j hj, smul_smul]
      congr 1; ring
    change uplus - ∑ j ∈ Sminus, (2 * Q.M.geometricForm (simpleRoot j) uplus) • simpleRoot j = uplus + lam • uminus
    rw [hsum]; module
  let θ : ℝ := Real.arccos (lam / 2)
  have hcos_θ : Real.cos θ = lam / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hθ_pos : 0 < θ := by
    by_contra hle
    have h0 : θ = 0 := le_antisymm (not_lt.mp hle) hθ_nn
    rw [h0, Real.cos_zero] at hcos_θ
    linarith
  have hθ_lt : θ < Real.pi / 2 := by
    by_contra hle
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ_le_pi (not_lt.mp hle)
    rw [Real.cos_pi_div_two, hcos_θ] at h1
    linarith
  have hsin_h_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_h_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h : θ = θ / 2 + θ / 2 := by ring
    conv_lhs => rw [h]
    rw [Real.sin_add]; ring
  have hsin_h_sq : 2 * Real.sin (θ / 2) ^ 2 = 1 - lam / 2 := by
    have h : θ = θ / 2 + θ / 2 := by ring
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [h]
      rw [Real.cos_add]
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith
  have hcos_h_sq : 2 * Real.cos (θ / 2) ^ 2 = 1 + lam / 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  let d1 : ℝ := Real.sqrt 2 * Real.sin (θ / 2)
  let d2 : ℝ := Real.sqrt 2 * Real.cos (θ / 2)
  have hd1_pos : 0 < d1 := by positivity
  have hd2_pos : 0 < d2 := by positivity
  have hd1_sq : d1 ^ 2 = 1 - lam / 2 := by
    dsimp [d1]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  have hd2_sq : d2 ^ 2 = 1 + lam / 2 := by
    dsimp [d2]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  let e1 : Q.B →₀ ℝ := (1 / d1) • (uplus + uminus)
  let e2 : Q.B →₀ ℝ := (1 / d2) • (uminus - uplus)
  have he1_norm : Q.M.geometricForm e1 e1 = 1 := by
    dsimp [e1]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply]
    rw [hfu_pp, hfu_pm, hfu_mp, hfu_mm]
    have hmul : 1 / d1 * (1 / d1 * (1 / 2 + -lam / 4) + 1 / d1 * (-lam / 4 + 1 / 2)) = (1 - lam / 2) / d1 ^ 2 := by ring
    rw [hmul, hd1_sq, div_self (by linarith)]
  have he2_norm : Q.M.geometricForm e2 e2 = 1 := by
    dsimp [e2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply]
    rw [hfu_pp, hfu_pm, hfu_mp, hfu_mm]
    have hmul : 1 / d2 * (1 / d2 * (1 / 2 - -lam / 4) - 1 / d2 * (-lam / 4 - 1 / 2)) = (1 + lam / 2) / d2 ^ 2 := by ring
    rw [hmul, hd2_sq, div_self (by linarith)]
  have he12_ortho : Q.M.geometricForm e1 e2 = 0 := by
    dsimp [e1, e2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply,
      map_sub]
    rw [hfu_pp, hfu_pm, hfu_mp, hfu_mm]; ring
  have he21_ortho : Q.M.geometricForm e2 e1 = 0 := by
    rw [Glue.geometricForm_comm, he12_ortho]
  have hsplus_e1 : splus e1 = Real.cos θ • e1 + Real.sin θ • e2 := by
    have hupm : uplus + uminus = d1 • e1 := by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hd1_pos.ne', one_smul]
    have hump : uminus - uplus = d2 • e2 := by dsimp [e2]; rw [smul_smul, mul_one_div_cancel hd2_pos.ne', one_smul]
    have h1 : splus (uplus + uminus) = (lam / 2) • (uplus + uminus) + (1 - lam / 2) • (uminus - uplus) := by
      rw [map_add, hsplus_p, hsplus_m]; module
    have hsin_rel : (1 - lam / 2) * d2 = Real.sin θ * d1 := by
      have hsq : 1 - lam / 2 = 2 * Real.sin (θ / 2) ^ 2 := by linarith
      rw [hsq, hsin_θ]
      dsimp [d1, d2]; ring
    have h2 : d1 • splus e1 = d1 • (Real.cos θ • e1 + Real.sin θ • e2) := by
      calc d1 • splus e1 = splus (d1 • e1) := (map_smul splus d1 e1).symm
        _ = splus (uplus + uminus) := by rw [hupm]
        _ = (lam / 2) • (d1 • e1) + (1 - lam / 2) • (d2 • e2) := by rw [h1, hupm, hump]
        _ = (Real.cos θ * d1) • e1 + (Real.sin θ * d1) • e2 := by
            rw [smul_smul (lam / 2) d1 e1, smul_smul (1 - lam / 2) d2 e2, hcos_θ, hsin_rel]
        _ = d1 • (Real.cos θ • e1 + Real.sin θ • e2) := by
            rw [smul_add, smul_smul d1 (Real.cos θ) e1, smul_smul d1 (Real.sin θ) e2,
              mul_comm d1 (Real.cos θ), mul_comm d1 (Real.sin θ)]
    calc splus e1 = (1 / d1) • (d1 • splus e1) := by rw [smul_smul (1 / d1) d1 (splus e1), one_div_mul_cancel hd1_pos.ne', one_smul]
      _ = (1 / d1) • (d1 • (Real.cos θ • e1 + Real.sin θ • e2)) := congrArg ((1 / d1) • ·) h2
      _ = Real.cos θ • e1 + Real.sin θ • e2 := by rw [smul_smul (1 / d1) d1 _, one_div_mul_cancel hd1_pos.ne', one_smul]
  have hsplus_e2 : splus e2 = Real.sin θ • e1 - Real.cos θ • e2 := by
    have hupm : uplus + uminus = d1 • e1 := by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hd1_pos.ne', one_smul]
    have hump : uminus - uplus = d2 • e2 := by dsimp [e2]; rw [smul_smul, mul_one_div_cancel hd2_pos.ne', one_smul]
    have h1 : splus (uminus - uplus) = (1 + lam / 2) • (uplus + uminus) - (lam / 2) • (uminus - uplus) := by
      rw [map_sub, hsplus_p, hsplus_m]; module
    have hsin_rel : (1 + lam / 2) * d1 = Real.sin θ * d2 := by
      have hsq : 1 + lam / 2 = 2 * Real.cos (θ / 2) ^ 2 := by linarith
      rw [hsq, hsin_θ]
      dsimp [d1, d2]; ring
    have h2 : d2 • splus e2 = d2 • (Real.sin θ • e1 - Real.cos θ • e2) := by
      calc d2 • splus e2 = splus (d2 • e2) := (map_smul splus d2 e2).symm
        _ = splus (uminus - uplus) := by rw [hump]
        _ = (1 + lam / 2) • (d1 • e1) - (lam / 2) • (d2 • e2) := by rw [h1, hupm, hump]
        _ = (Real.sin θ * d2) • e1 - (Real.cos θ * d2) • e2 := by
            rw [smul_smul (1 + lam / 2) d1 e1, smul_smul (lam / 2) d2 e2, hcos_θ, hsin_rel]
        _ = d2 • (Real.sin θ • e1 - Real.cos θ • e2) := by
            rw [smul_sub, smul_smul d2 (Real.sin θ) e1, smul_smul d2 (Real.cos θ) e2,
              mul_comm d2 (Real.sin θ), mul_comm d2 (Real.cos θ)]
    calc splus e2 = (1 / d2) • (d2 • splus e2) := by rw [smul_smul (1 / d2) d2 (splus e2), one_div_mul_cancel hd2_pos.ne', one_smul]
      _ = (1 / d2) • (d2 • (Real.sin θ • e1 - Real.cos θ • e2)) := congrArg ((1 / d2) • ·) h2
      _ = Real.sin θ • e1 - Real.cos θ • e2 := by rw [smul_smul (1 / d2) d2 _, one_div_mul_cancel hd2_pos.ne', one_smul]
  have hsminus_e1 : sminus e1 = Real.cos θ • e1 - Real.sin θ • e2 := by
    have hupm : uplus + uminus = d1 • e1 := by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hd1_pos.ne', one_smul]
    have hump : uminus - uplus = d2 • e2 := by dsimp [e2]; rw [smul_smul, mul_one_div_cancel hd2_pos.ne', one_smul]
    have h1 : sminus (uplus + uminus) = (lam / 2) • (uplus + uminus) - (1 - lam / 2) • (uminus - uplus) := by
      rw [map_add, hsminus_p, hsminus_m]; module
    have hsin_rel : (1 - lam / 2) * d2 = Real.sin θ * d1 := by
      have hsq : 1 - lam / 2 = 2 * Real.sin (θ / 2) ^ 2 := by linarith
      rw [hsq, hsin_θ]
      dsimp [d1, d2]; ring
    have h2 : d1 • sminus e1 = d1 • (Real.cos θ • e1 - Real.sin θ • e2) := by
      calc d1 • sminus e1 = sminus (d1 • e1) := (map_smul sminus d1 e1).symm
        _ = sminus (uplus + uminus) := by rw [hupm]
        _ = (lam / 2) • (d1 • e1) - (1 - lam / 2) • (d2 • e2) := by rw [h1, hupm, hump]
        _ = (Real.cos θ * d1) • e1 - (Real.sin θ * d1) • e2 := by
            rw [smul_smul (lam / 2) d1 e1, smul_smul (1 - lam / 2) d2 e2, hcos_θ, hsin_rel]
        _ = d1 • (Real.cos θ • e1 - Real.sin θ • e2) := by
            rw [smul_sub, smul_smul d1 (Real.cos θ) e1, smul_smul d1 (Real.sin θ) e2,
              mul_comm d1 (Real.cos θ), mul_comm d1 (Real.sin θ)]
    calc sminus e1 = (1 / d1) • (d1 • sminus e1) := by rw [smul_smul (1 / d1) d1 (sminus e1), one_div_mul_cancel hd1_pos.ne', one_smul]
      _ = (1 / d1) • (d1 • (Real.cos θ • e1 - Real.sin θ • e2)) := congrArg ((1 / d1) • ·) h2
      _ = Real.cos θ • e1 - Real.sin θ • e2 := by rw [smul_smul (1 / d1) d1 _, one_div_mul_cancel hd1_pos.ne', one_smul]
  have hsminus_e2 : sminus e2 = -Real.sin θ • e1 - Real.cos θ • e2 := by
    have hupm : uplus + uminus = d1 • e1 := by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hd1_pos.ne', one_smul]
    have hump : uminus - uplus = d2 • e2 := by dsimp [e2]; rw [smul_smul, mul_one_div_cancel hd2_pos.ne', one_smul]
    have h1 : sminus (uminus - uplus) = -(1 + lam / 2) • (uplus + uminus) - (lam / 2) • (uminus - uplus) := by
      rw [map_sub, hsminus_p, hsminus_m]; module
    have hsin_rel : (1 + lam / 2) * d1 = Real.sin θ * d2 := by
      have hsq : 1 + lam / 2 = 2 * Real.cos (θ / 2) ^ 2 := by linarith
      rw [hsq, hsin_θ]
      dsimp [d1, d2]; ring
    have h2 : d2 • sminus e2 = d2 • (-Real.sin θ • e1 - Real.cos θ • e2) := by
      calc d2 • sminus e2 = sminus (d2 • e2) := (map_smul sminus d2 e2).symm
        _ = sminus (uminus - uplus) := by rw [hump]
        _ = -(1 + lam / 2) • (d1 • e1) - (lam / 2) • (d2 • e2) := by rw [h1, hupm, hump]
        _ = -(Real.sin θ * d2) • e1 - (Real.cos θ * d2) • e2 := by
            rw [smul_smul (-(1 + lam / 2)) d1 e1, smul_smul (lam / 2) d2 e2, hcos_θ,
              show -(1 + lam / 2) * d1 = -((1 + lam / 2) * d1) by ring, hsin_rel]
        _ = d2 • (-Real.sin θ • e1 - Real.cos θ • e2) := by
            rw [smul_sub, smul_smul d2 (-Real.sin θ) e1, smul_smul d2 (Real.cos θ) e2]; module
    calc sminus e2 = (1 / d2) • (d2 • sminus e2) := by rw [smul_smul (1 / d2) d2 (sminus e2), one_div_mul_cancel hd2_pos.ne', one_smul]
      _ = (1 / d2) • (d2 • (-Real.sin θ • e1 - Real.cos θ • e2)) := congrArg ((1 / d2) • ·) h2
      _ = -Real.sin θ • e1 - Real.cos θ • e2 := by rw [smul_smul (1 / d2) d2 _, one_div_mul_cancel hd2_pos.ne', one_smul]
  let rotVec : ℝ → (Q.B →₀ ℝ) := fun φ => Real.cos φ • e1 + Real.sin φ • e2
  let cG : Q.G := Q.chi.prod true * Q.chi.prod false
  have hsplus_rot : ∀ φ : ℝ, splus (rotVec φ) = rotVec (θ - φ) := by
    intro φ
    dsimp [rotVec]
    rw [map_add, map_smul splus (Real.cos φ) e1, map_smul splus (Real.sin φ) e2,
      hsplus_e1, hsplus_e2, Real.cos_sub, Real.sin_sub]
    module
  have hsminus_rot : ∀ φ : ℝ, sminus (rotVec φ) = rotVec (-θ - φ) := by
    intro φ
    dsimp [rotVec]
    rw [map_add, map_smul sminus (Real.cos φ) e1, map_smul sminus (Real.sin φ) e2,
      hsminus_e1, hsminus_e2]
    have h1 : Real.cos (-θ - φ) = Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ := by
      rw [sub_eq_add_neg, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]; ring
    have h2 : Real.sin (-θ - φ) = -Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ := by
      rw [sub_eq_add_neg, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]; ring
    rw [h1, h2]
    module
  have hc_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation cG (rotVec φ) = rotVec (φ + 2 * θ) := by
    intro φ
    dsimp [cG]
    rw [map_mul, Module.End.mul_apply]
    change splus (sminus (rotVec φ)) = rotVec (φ + 2 * θ)
    rw [hsminus_rot, hsplus_rot]
    congr 1; ring
  have hc_pow_rot : ∀ (n : ℕ) (φ : ℝ),
      Q.cs.geometricRepresentation (cG ^ n) (rotVec φ) = rotVec (φ + (n : ℝ) * (2 * θ)) := by
    intro n φ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hc_rot]
      congr 1; push_cast; ring
  have he1_rot : rotVec 0 = e1 := by simp [rotVec]
  have hroot_rot : ∀ i : Q.B, ∀ φ : ℝ,
      (Q.chi.colour i = true → Q.M.geometricForm (simpleRoot i) (rotVec φ) =
        Real.sqrt 2 * v i * Real.sin (θ / 2 - φ)) ∧
      (Q.chi.colour i = false → Q.M.geometricForm (simpleRoot i) (rotVec φ) =
        Real.sqrt 2 * v i * Real.sin (θ / 2 + φ)) := by
    intro i φ
    have hrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    have hroot_calc : ∀ s vi : ℝ, s ≠ 0 →
        (1 / (Real.sqrt 2 * s)) * (2 * s ^ 2 * vi) = Real.sqrt 2 * vi * s := by
      intro s vi hs
      calc (1 / (Real.sqrt 2 * s)) * (2 * s ^ 2 * vi)
          = (Real.sqrt 2 * vi * s) * ((Real.sqrt 2 * s) / (Real.sqrt 2 * s)) := by
              conv_lhs => rhs; lhs; lhs; rw [← hsq2]
              ring
        _ = Real.sqrt 2 * vi * s := by rw [div_self (mul_ne_zero hrt2_ne hs), mul_one]
    have hfe1_p : Q.chi.colour i = true → Q.M.geometricForm (simpleRoot i) e1 = Real.sqrt 2 * v i * Real.sin (θ / 2) := by
      intro hi
      dsimp [e1, d1]
      rw [map_smul, map_add, huplus_dot i hi, huplus_uminus_i i hi, smul_eq_mul,
        show v i + -(1 / 2) * lam * v i = (1 - lam / 2) * v i by ring, ← hsin_h_sq]
      exact hroot_calc (Real.sin (θ / 2)) (v i) hsin_h_pos.ne'
    have hfe2_p : Q.chi.colour i = true → Q.M.geometricForm (simpleRoot i) e2 = -Real.sqrt 2 * v i * Real.cos (θ / 2) := by
      intro hi
      dsimp [e2, d2]
      rw [map_smul, map_sub, huplus_uminus_i i hi, huplus_dot i hi, smul_eq_mul,
        show -(1 / 2) * lam * v i - v i = -((1 + lam / 2) * v i) by ring, ← hcos_h_sq,
        mul_neg, hroot_calc (Real.cos (θ / 2)) (v i) hcos_h_pos.ne']
      ring
    have hfe1_m : Q.chi.colour i = false → Q.M.geometricForm (simpleRoot i) e1 = Real.sqrt 2 * v i * Real.sin (θ / 2) := by
      intro hi
      dsimp [e1, d1]
      rw [map_smul, map_add, huminus_uplus_j i hi, huminus_dot i hi, smul_eq_mul,
        show -(1 / 2) * lam * v i + v i = (1 - lam / 2) * v i by ring, ← hsin_h_sq]
      exact hroot_calc (Real.sin (θ / 2)) (v i) hsin_h_pos.ne'
    have hfe2_m : Q.chi.colour i = false → Q.M.geometricForm (simpleRoot i) e2 = Real.sqrt 2 * v i * Real.cos (θ / 2) := by
      intro hi
      dsimp [e2, d2]
      rw [map_smul, map_sub, huminus_dot i hi, huminus_uplus_j i hi, smul_eq_mul,
        show v i - -(1 / 2) * lam * v i = (1 + lam / 2) * v i by ring, ← hcos_h_sq]
      exact hroot_calc (Real.cos (θ / 2)) (v i) hcos_h_pos.ne'
    constructor
    · intro hi
      dsimp [rotVec]
      rw [map_add, map_smul _ (Real.cos φ) e1, map_smul _ (Real.sin φ) e2,
        smul_eq_mul, smul_eq_mul, hfe1_p hi, hfe2_p hi, Real.sin_sub]
      ring
    · intro hi
      dsimp [rotVec]
      rw [map_add, map_smul _ (Real.cos φ) e1, map_smul _ (Real.sin φ) e2,
        smul_eq_mul, smul_eq_mul, hfe1_m hi, hfe2_m hi, Real.sin_add]
      ring
  obtain ⟨i_plus, hi_plus⟩ := hSplus_ne
  simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi_plus
  exact ⟨e1, e2, θ, i_plus, hi_plus, hθ_pos, hθ_lt, he1_norm, he2_norm, he12_ortho,
    hsplus_rot, hsminus_rot, hroot_rot⟩

lemma coxPlane_order (Q : CoxFactor) (v : Q.B → ℝ) (e1 e2 : Q.B →₀ ℝ) (θ : ℝ) (i0 : Q.B)
    (hv_pos : ∀ i : Q.B, 0 < v i) (hi0 : Q.chi.colour i0 = true)
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (he1_norm : Q.M.geometricForm e1 e1 = 1) (he12_ortho : Q.M.geometricForm e1 e2 = 0)
    (hsplus_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod true) (Real.cos φ • e1 + Real.sin φ • e2) =
      Real.cos (θ - φ) • e1 + Real.sin (θ - φ) • e2)
    (hsminus_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod false) (Real.cos φ • e1 + Real.sin φ • e2) =
      Real.cos (-θ - φ) • e1 + Real.sin (-θ - φ) • e2)
    (hroot_rot : ∀ i : Q.B, ∀ φ : ℝ,
      (Q.chi.colour i = true →
        Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
          Real.sqrt 2 * v i * Real.sin (θ / 2 - φ)) ∧
      (Q.chi.colour i = false →
        Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
          Real.sqrt 2 * v i * Real.sin (θ / 2 + φ))) :
    ∃ m0 : ℕ, 3 ≤ m0 ∧ θ = Real.pi / (m0 : ℝ) ∧
      (Q.chi.prod true * Q.chi.prod false) ^ m0 = 1 := by
  classical
  let rotVec : ℝ → (Q.B →₀ ℝ) := fun φ => Real.cos φ • e1 + Real.sin φ • e2
  let cG : Q.G := Q.chi.prod true * Q.chi.prod false
  let splus := Q.cs.geometricRepresentation (Q.chi.prod true)
  have hc_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation cG (rotVec φ) = rotVec (φ + 2 * θ) := by
    intro φ
    dsimp [cG, rotVec]
    rw [map_mul, Module.End.mul_apply, hsminus_rot φ, hsplus_rot (-θ - φ)]
    rw [show θ - (-θ - φ) = φ + 2 * θ by ring]
  have hc_pow_rot : ∀ (n : ℕ) (φ : ℝ),
      Q.cs.geometricRepresentation (cG ^ n) (rotVec φ) = rotVec (φ + (n : ℝ) * (2 * θ)) := by
    intro n φ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hc_rot]
      congr 1; push_cast; ring
  have he1_rot : rotVec 0 = e1 := by simp [rotVec]
  have hchamber_rot : ∀ φ : ℝ, -θ / 2 < φ → φ < θ / 2 →
      ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) (rotVec φ) := by
    intro φ hlo hhi i
    have hsin_p : 0 < Real.sin (θ / 2 - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin_m : 0 < Real.sin (θ / 2 + φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hv_i := hv_pos i
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    rcases Bool.dichotomy (Q.chi.colour i) with hc | hc
    · rw [(hroot_rot i φ).2 hc]; positivity
    · rw [(hroot_rot i φ).1 hc]; positivity
  have he1_chamber : ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) e1 := by
    rw [← he1_rot]
    exact hchamber_rot 0 (by linarith) (by linarith)
  have hex_period : ∃ m : ℕ, 0 < m ∧ Real.cos ((m : ℝ) * (2 * θ)) = 1 := by
    have hord_pos : 0 < orderOf cG := orderOf_pos cG
    have hpow1 : cG ^ orderOf cG = 1 := pow_orderOf_eq_one cG
    have hrot : rotVec ((orderOf cG : ℝ) * (2 * θ)) = e1 := by
      have h := hc_pow_rot (orderOf cG) 0
      rw [hpow1, map_one, Module.End.one_apply, he1_rot, zero_add] at h
      exact h.symm
    have hform := congrArg (Q.M.geometricForm e1) hrot
    dsimp [rotVec] at hform
    rw [map_add, map_smul _ _ e1, map_smul _ _ e2, he1_norm, he12_ortho, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at hform
    exact ⟨orderOf cG, hord_pos, hform⟩
  let m0 := Nat.find hex_period
  have hm0_spec : 0 < m0 ∧ Real.cos ((m0 : ℝ) * (2 * θ)) = 1 := Nat.find_spec hex_period
  have hm0_min : ∀ m : ℕ, m < m0 → ¬ (0 < m ∧ Real.cos ((m : ℝ) * (2 * θ)) = 1) :=
    fun m hm => Nat.find_min hex_period hm
  have hm0_ne1 : m0 ≠ 1 := by
    intro h1
    have hcos1 := hm0_spec.2
    rw [h1, Nat.cast_one, one_mul] at hcos1
    linarith [cos_lt_one_of_pos_of_lt_two_pi (by linarith : 0 < 2 * θ) (by linarith [Real.pi_pos] : 2 * θ < 2 * Real.pi)]
  have hm0_ne2 : m0 ≠ 2 := by
    intro h2
    have hcos2 := hm0_spec.2
    rw [h2, Nat.cast_two] at hcos2
    linarith [cos_lt_one_of_pos_of_lt_two_pi (by linarith : 0 < 2 * (2 * θ)) (by linarith [Real.pi_pos] : 2 * (2 * θ) < 2 * Real.pi)]
  have hm0_ge3 : 3 ≤ m0 := by have := hm0_spec.1; omega
  obtain ⟨k, hk_pos, hmk_eq⟩ :=
    exists_nat_mul_two_pi_of_cos_eq_one (mul_pos (Nat.cast_pos.mpr hm0_spec.1) (by linarith)) hm0_spec.2
  have hθ_eq : θ = (k : ℝ) * Real.pi / (m0 : ℝ) := by
    have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
    field_simp [hm0_ne]
    linarith
  have hcop : Nat.Coprime k m0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    let d := Nat.gcd k m0
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m0 hk_pos
    have hd_gt1 : 1 < d := by omega
    have hdk : d ∣ k := Nat.gcd_dvd_left k m0
    have hdm : d ∣ m0 := Nat.gcd_dvd_right k m0
    let k' := k / d
    let m' := m0 / d
    have hk_eq : k = k' * d := (Nat.div_mul_cancel hdk).symm
    have hm_eq : m0 = m' * d := (Nat.div_mul_cancel hdm).symm
    have hm'_pos : 0 < m' := by
      by_contra h0
      have : m' = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, zero_mul] at hm_eq
      omega
    have hm'_lt : m' < m0 := Nat.div_lt_self hm0_spec.1 hd_gt1
    have hcos' : Real.cos ((m' : ℝ) * (2 * θ)) = 1 := by
      have hm'_eq : (m' : ℝ) * (2 * θ) = (k' : ℝ) * (2 * Real.pi) := by
        have hd_ne : (d : ℝ) ≠ 0 := by positivity
        have h1 : (m0 : ℝ) = (m' : ℝ) * (d : ℝ) := by exact_mod_cast hm_eq
        have h2 : (k : ℝ) = (k' : ℝ) * (d : ℝ) := by exact_mod_cast hk_eq
        rw [h1, h2] at hmk_eq
        have hmul_d : ((m' : ℝ) * (2 * θ)) * (d : ℝ) = ((k' : ℝ) * (2 * Real.pi)) * (d : ℝ) := by
          linarith
        exact mul_right_cancel₀ hd_ne hmul_d
      rw [hm'_eq]
      simp
    exact hm0_min m' hm'_lt ⟨hm'_pos, hcos'⟩
  have hk_lt_3 : k < 3 := by
    by_contra hk_ge3
    push Not at hk_ge3
    obtain ⟨a, q, haq⟩ := exists_mul_mod_eq_one_of_coprime hm0_ge3 hcop
    let φ0 : ℝ := θ / 2 - 2 * Real.pi / (m0 : ℝ)
    have hlo : -θ / 2 < φ0 := by
      have hk_real : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
      have : 2 * Real.pi / (m0 : ℝ) < (k : ℝ) * Real.pi / (m0 : ℝ) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hk_real Real.pi_pos) hm0_pos
      dsimp [φ0]
      linarith
    have hhi : φ0 < θ / 2 := by
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
      have : 0 < 2 * Real.pi / (m0 : ℝ) := by positivity
      dsimp [φ0]; linarith
    have hc_rot_a : Q.cs.geometricRepresentation (cG ^ a) (rotVec φ0) = rotVec (θ / 2) := by
      rw [hc_pow_rot]
      have hang : φ0 + (a : ℝ) * (2 * θ) = θ / 2 + (q : ℝ) * (2 * Real.pi) := by
        have hcast : (a : ℝ) * (k : ℝ) = (m0 : ℝ) * (q : ℝ) + 1 := by exact_mod_cast haq
        have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
        dsimp [φ0]
        rw [hθ_eq]
        calc (k : ℝ) * Real.pi / (m0 : ℝ) / 2 - 2 * Real.pi / (m0 : ℝ) + (a : ℝ) * (2 * ((k : ℝ) * Real.pi / (m0 : ℝ)))
            = ((k : ℝ) * Real.pi - 4 * Real.pi + 4 * ((a : ℝ) * (k : ℝ)) * Real.pi) / (2 * (m0 : ℝ)) := by
                field_simp [hm0_ne]; ring
          _ = ((k : ℝ) * Real.pi - 4 * Real.pi + 4 * ((m0 : ℝ) * (q : ℝ) + 1) * Real.pi) / (2 * (m0 : ℝ)) := by
                rw [hcast]
          _ = (k : ℝ) * Real.pi / (m0 : ℝ) / 2 + (q : ℝ) * (2 * Real.pi) := by
                field_simp [hm0_ne]; ring
      rw [hang]
      dsimp [rotVec]
      rw [cos_add_nat_two_pi, sin_add_nat_two_pi]
    have hzero : Q.M.geometricForm (simpleRoot i0) (Q.cs.geometricRepresentation (cG ^ a) (rotVec φ0)) = 0 := by
      rw [hc_rot_a]
      dsimp [rotVec]
      rw [(hroot_rot i0 (θ / 2)).1 hi0, sub_self, Real.sin_zero, mul_zero]
    let γ := Q.cs.geometricRepresentation (cG ^ a)⁻¹ (simpleRoot i0)
    have hγ_zero : Q.M.geometricForm γ (rotVec φ0) = 0 := by
      dsimp [γ]
      rw [← hzero]
      calc Q.M.geometricForm (Q.cs.geometricRepresentation (cG ^ a)⁻¹ (simpleRoot i0)) (rotVec φ0)
          = Q.M.geometricForm (Q.cs.geometricRepresentation (cG ^ a) (Q.cs.geometricRepresentation (cG ^ a)⁻¹ (simpleRoot i0)))
              (Q.cs.geometricRepresentation (cG ^ a) (rotVec φ0)) :=
            (Glue.geometricForm_geometricRepresentation Q.cs (cG ^ a) _ _).symm
        _ = Q.M.geometricForm (simpleRoot i0) (Q.cs.geometricRepresentation (cG ^ a) (rotVec φ0)) := by
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hγ_root : γ ∈ roots Q.cs := ⟨(cG ^ a)⁻¹, i0, rfl⟩
    have hγ_form : Q.M.geometricForm γ γ = 1 := by
      dsimp [γ]; rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
    have hγ_ne : γ ≠ 0 := by intro h; rw [h] at hγ_form; simp at hγ_form
    have hpos_all := hchamber_rot φ0 hlo hhi
    rcases roots_dichotomy hγ_root with hnn | hneg
    · have hex : ∃ j : Q.B, 0 < γ j := by
        by_contra hno; push Not at hno; apply hγ_ne; ext j; exact le_antisymm (hno j) (hnn j)
      have hpos : 0 < Q.M.geometricForm γ (rotVec φ0) := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu γ]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_pos' (fun j _ => mul_nonneg (hnn j) (hpos_all j).le) ?_
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_univ j, mul_pos hj (hpos_all j)⟩
      linarith
    · have hneg_ne : -γ ≠ 0 := neg_ne_zero.mpr hγ_ne
      have hex : ∃ j : Q.B, 0 < (-γ) j := by
        by_contra hno; push Not at hno; apply hneg_ne; ext j; exact le_antisymm (hno j) (hneg j)
      have hpos : 0 < Q.M.geometricForm (-γ) (rotVec φ0) := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu (-γ)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_pos' (fun j _ => mul_nonneg (hneg j) (hpos_all j).le) ?_
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_univ j, mul_pos hj (hpos_all j)⟩
      simp only [map_neg, LinearMap.neg_apply] at hpos
      linarith
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    rw [hk2] at hcop
    have hm0_odd : ¬ 2 ∣ m0 := fun h => by
      have := Nat.dvd_gcd (dvd_refl 2) h
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
      omega
    have hm0_ge5 : 5 ≤ m0 := by
      have : (2 : ℝ) * Real.pi / (m0 : ℝ) < Real.pi / 2 := by
        rw [hk2, Nat.cast_two] at hθ_eq
        linarith
      have : (4 : ℝ) < (m0 : ℝ) := by
        have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
        have hlt_pi : (4 : ℝ) * Real.pi < (m0 : ℝ) * Real.pi := by
          have h1 : (2 : ℝ) * Real.pi / (m0 : ℝ) < Real.pi / 2 := by assumption
          rw [div_lt_div_iff₀ hm0_pos zero_lt_two] at h1
          linarith
        exact lt_of_mul_lt_mul_right hlt_pi Real.pi_pos.le
      have hm0_gt4 : 4 < m0 := by exact_mod_cast this
      omega
    let q := (m0 - 1) / 2
    have hm0_eq : m0 = 2 * q + 1 := by omega
    have hc_rot_q1 : Q.cs.geometricRepresentation (cG ^ (q + 1)) e1 = rotVec θ := by
      rw [← he1_rot, hc_pow_rot]
      have hang : 0 + ((q + 1 : ℕ) : ℝ) * (2 * θ) = θ + (1 : ℕ) * (2 * Real.pi) := by
        have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
        have hq_real : (m0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm0_eq
        rw [hθ_eq, hk2, Nat.cast_two]
        field_simp [hm0_ne]
        push_cast
        rw [hq_real]
        ring
      rw [hang]
      dsimp [rotVec]
      rw [cos_add_nat_two_pi, sin_add_nat_two_pi]
    have hfix : Q.cs.geometricRepresentation (Q.chi.prod true * cG ^ (q + 1)) e1 = e1 := by
      rw [map_mul, Module.End.mul_apply, hc_rot_q1]
      change splus (rotVec θ) = e1
      dsimp [rotVec, splus]
      rw [hsplus_rot θ, sub_self]
      exact he1_rot
    have hprod_eq1 : Q.chi.prod true * cG ^ (q + 1) = 1 := chambers_unique Q he1_chamber hfix
    have hsp_sq : Q.chi.prod true * Q.chi.prod true = 1 := bicolouring_prod_sq Q.chi true
    have hsm_sq : Q.chi.prod false * Q.chi.prod false = 1 := bicolouring_prod_sq Q.chi false
    have hsp_eq : Q.chi.prod true = cG ^ (q + 1) := by
      calc Q.chi.prod true = Q.chi.prod true * (Q.chi.prod true * cG ^ (q + 1)) := by rw [hprod_eq1, mul_one]
        _ = (Q.chi.prod true * Q.chi.prod true) * cG ^ (q + 1) := by group
        _ = cG ^ (q + 1) := by rw [hsp_sq, one_mul]
    have hcomm_sp_c : Q.chi.prod true * cG = cG * Q.chi.prod true := by
      rw [hsp_eq]; exact (Commute.pow_self cG (q + 1)).eq
    have hcomm_sp_sm : Q.chi.prod true * Q.chi.prod false = Q.chi.prod false * Q.chi.prod true := by
      have h1 : Q.chi.prod true * (Q.chi.prod true * Q.chi.prod false) =
          (Q.chi.prod true * Q.chi.prod false) * Q.chi.prod true := hcomm_sp_c
      rw [← mul_assoc, hsp_sq, one_mul] at h1
      calc Q.chi.prod true * Q.chi.prod false
          = Q.chi.prod true * (Q.chi.prod true * Q.chi.prod false * Q.chi.prod true) := by rw [← h1]
        _ = (Q.chi.prod true * Q.chi.prod true) * (Q.chi.prod false * Q.chi.prod true) := by group
        _ = Q.chi.prod false * Q.chi.prod true := by rw [hsp_sq, one_mul]
    have hc2_eq1 : cG ^ 2 = 1 := by
      dsimp [cG]
      rw [sq]
      calc (Q.chi.prod true * Q.chi.prod false) * (Q.chi.prod true * Q.chi.prod false)
          = Q.chi.prod true * (Q.chi.prod false * Q.chi.prod true) * Q.chi.prod false := by group
        _ = Q.chi.prod true * (Q.chi.prod true * Q.chi.prod false) * Q.chi.prod false := by rw [← hcomm_sp_sm]
        _ = (Q.chi.prod true * Q.chi.prod true) * (Q.chi.prod false * Q.chi.prod false) := by group
        _ = 1 := by rw [hsp_sq, hsm_sq, mul_one]
    have hcos2 : Real.cos ((2 : ℕ) * (2 * θ)) = 1 := by
      have h := hc_pow_rot 2 0
      rw [hc2_eq1, map_one, Module.End.one_apply, he1_rot, zero_add] at h
      have hform := congrArg (Q.M.geometricForm e1) h.symm
      dsimp [rotVec] at hform
      rw [map_add, map_smul _ _ e1, map_smul _ _ e2, he1_norm, he12_ortho, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at hform
      exact hform
    exact absurd hcos2 (ne_of_lt (cos_lt_one_of_pos_of_lt_two_pi (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos])))
  have hk1 : k = 1 := by omega
  have hθ_pi : θ = Real.pi / (m0 : ℝ) := by
    rw [hθ_eq, hk1, Nat.cast_one, one_mul]
  have hc_m0 : cG ^ m0 = 1 := by
    apply chambers_unique Q he1_chamber
    rw [← he1_rot, hc_pow_rot]
    have hang : 0 + (m0 : ℝ) * (2 * θ) = 0 + (1 : ℕ) * (2 * Real.pi) := by
      have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
      rw [hθ_pi]; push_cast; field_simp [hm0_ne]
    rw [hang]
    dsimp [rotVec]
    rw [cos_add_nat_two_pi, sin_add_nat_two_pi]
  exact ⟨m0, hm0_ge3, hθ_pi, hc_m0⟩

lemma coxPlane_w0 (Q : CoxFactor) (v : Q.B → ℝ) (e1 e2 : Q.B →₀ ℝ) (θ : ℝ) (m0 : ℕ)
    (hv_pos : ∀ i : Q.B, 0 < v i) (hm0_ge3 : 3 ≤ m0)
    (hθ_pi : θ = Real.pi / (m0 : ℝ))
    (hc_m0 : (Q.chi.prod true * Q.chi.prod false) ^ m0 = 1)
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hsplus_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod true) (Real.cos φ • e1 + Real.sin φ • e2) =
      Real.cos (θ - φ) • e1 + Real.sin (θ - φ) • e2)
    (hsminus_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod false) (Real.cos φ • e1 + Real.sin φ • e2) =
      Real.cos (-θ - φ) • e1 + Real.sin (-θ - φ) • e2)
    (hroot_rot : ∀ i : Q.B, ∀ φ : ℝ,
      (Q.chi.colour i = true →
        Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
          Real.sqrt 2 * v i * Real.sin (θ / 2 - φ)) ∧
      (Q.chi.colour i = false →
        Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
          Real.sqrt 2 * v i * Real.sin (θ / 2 + φ))) :
    ∃ (w0 : Q.G) (star : Q.B → Q.B),
      w0 * w0 = 1 ∧
      (∀ i : Q.B, star (star i) = i) ∧
      (∀ i : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i)) ∧
      (∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
        Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot i) ∈ positiveRoots Q.cs) ∧
      (∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
        Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs) ∧
      ((Even m0 ∧
          ∃ q : ℕ, m0 = 2 * q ∧ w0 = (Q.chi.prod true * Q.chi.prod false) ^ q ∧
            ∀ i : Q.B, Q.chi.colour (star i) = Q.chi.colour i) ∨
       (Odd m0 ∧
          ∃ q : ℕ, m0 = 2 * q + 1 ∧
            w0 = Q.chi.prod false * (Q.chi.prod true * Q.chi.prod false) ^ q ∧
            w0 = (Q.chi.prod true * Q.chi.prod false) ^ q * Q.chi.prod true ∧
            ∀ i : Q.B, Q.chi.colour (star i) = !(Q.chi.colour i))) := by
  classical
  let rotVec : ℝ → (Q.B →₀ ℝ) := fun φ => Real.cos φ • e1 + Real.sin φ • e2
  let cG : Q.G := Q.chi.prod true * Q.chi.prod false
  let splus := Q.cs.geometricRepresentation (Q.chi.prod true)
  let sminus := Q.cs.geometricRepresentation (Q.chi.prod false)
  have hcos_h_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation cG (rotVec φ) = rotVec (φ + 2 * θ) := by
    intro φ
    dsimp [cG, rotVec]
    rw [map_mul, Module.End.mul_apply, hsminus_rot φ, hsplus_rot (-θ - φ)]
    rw [show θ - (-θ - φ) = φ + 2 * θ by ring]
  have hc_pow_rot : ∀ (n : ℕ) (φ : ℝ),
      Q.cs.geometricRepresentation (cG ^ n) (rotVec φ) = rotVec (φ + (n : ℝ) * (2 * θ)) := by
    intro n φ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hc_rot]
      congr 1; push_cast; ring
  have he1_rot : rotVec 0 = e1 := by simp [rotVec]
  have hchamber_rot : ∀ φ : ℝ, -θ / 2 < φ → φ < θ / 2 →
      ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) (rotVec φ) := by
    intro φ hlo hhi i
    have hsin_p : 0 < Real.sin (θ / 2 - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin_m : 0 < Real.sin (θ / 2 + φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hv_i := hv_pos i
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    dsimp [rotVec]
    rcases Bool.dichotomy (Q.chi.colour i) with hc | hc
    · rw [(hroot_rot i φ).2 hc]; positivity
    · rw [(hroot_rot i φ).1 hc]; positivity
  have he1_chamber : ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) e1 := by
    rw [← he1_rot]
    exact hchamber_rot 0 (by linarith) (by linarith)
  have he1_neg : rotVec Real.pi = -e1 := by
    dsimp [rotVec]
    rw [Real.cos_pi, Real.sin_pi]
    module
  have hw0_exists : ∃ (w0 : Q.G),
      w0 * w0 = 1 ∧
      Q.cs.geometricRepresentation w0 e1 = -e1 ∧
      ((Even m0 ∧ ∃ q : ℕ, m0 = 2 * q ∧ w0 = cG ^ q ∧ Q.cs.geometricRepresentation w0 e2 = -e2) ∨
       (Odd m0 ∧ ∃ q : ℕ, m0 = 2 * q + 1 ∧ w0 = Q.chi.prod false * cG ^ q ∧ w0 = cG ^ q * Q.chi.prod true ∧
         Q.cs.geometricRepresentation w0 e2 = e2)) := by
    rcases Nat.even_or_odd m0 with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hm0_eq : m0 = 2 * q := by omega
      let w0 := cG ^ q
      have hw0_sq : w0 * w0 = 1 := by
        dsimp [w0]; rw [← pow_add, ← two_mul, ← hm0_eq]; exact hc_m0
      have hw0_e1 : Q.cs.geometricRepresentation w0 e1 = -e1 := by
        dsimp [w0]
        conv_lhs => arg 2; rw [← he1_rot]
        rw [hc_pow_rot]
        have hang : 0 + (q : ℝ) * (2 * θ) = Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang, he1_neg]
      have hw0_e2 : Q.cs.geometricRepresentation w0 e2 = -e2 := by
        have he2_rot : rotVec (Real.pi / 2) = e2 := by
          dsimp [rotVec]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; module
        dsimp [w0]
        conv_lhs => arg 2; rw [← he2_rot]
        rw [hc_pow_rot]
        have hang : Real.pi / 2 + (q : ℝ) * (2 * θ) = Real.pi / 2 + Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang]
        dsimp [rotVec]
        rw [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
        module
      exact ⟨w0, hw0_sq, hw0_e1, Or.inl ⟨⟨q, hq⟩, q, hm0_eq, rfl, hw0_e2⟩⟩
    · have hm0_eq : m0 = 2 * q + 1 := hq
      let w0 := Q.chi.prod false * cG ^ q
      let w0' := cG ^ q * Q.chi.prod true
      have hw0_e1 : Q.cs.geometricRepresentation w0 e1 = -e1 := by
        dsimp [w0]
        rw [map_mul, Module.End.mul_apply]
        conv_lhs => arg 2; arg 2; rw [← he1_rot]
        rw [hc_pow_rot]
        change sminus (rotVec (0 + (q : ℝ) * (2 * θ))) = -e1
        dsimp [rotVec, sminus]
        rw [hsminus_rot]
        have hang : -θ - (0 + (q : ℝ) * (2 * θ)) = -Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
        module
      have hw0'_e1 : Q.cs.geometricRepresentation w0' e1 = -e1 := by
        dsimp [w0']
        rw [map_mul, Module.End.mul_apply]
        conv_lhs => arg 2; arg 2; rw [← he1_rot]
        change Q.cs.geometricRepresentation (cG ^ q) (splus (rotVec 0)) = -e1
        dsimp [rotVec, splus]
        rw [hsplus_rot 0]
        change Q.cs.geometricRepresentation (cG ^ q) (rotVec (θ - 0)) = -e1
        rw [hc_pow_rot]
        have hang : (θ - 0) + (q : ℝ) * (2 * θ) = Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang, he1_neg]
      have hw0_prod1 : w0' * w0 = 1 := by
        dsimp [w0', w0]
        calc (cG ^ q * Q.chi.prod true) * (Q.chi.prod false * cG ^ q)
            = cG ^ q * (Q.chi.prod true * Q.chi.prod false) * cG ^ q := by group
          _ = cG ^ (2 * q + 1) := by
              change cG ^ q * cG * cG ^ q = cG ^ (2 * q + 1)
              rw [← pow_succ, ← pow_add]; congr 1; omega
          _ = 1 := by rw [← hm0_eq]; exact hc_m0
      have hw0_eq : w0 = w0' := by
        have hfix2 : Q.cs.geometricRepresentation (w0⁻¹ * w0') e1 = e1 := by
          rw [map_mul, Module.End.mul_apply, hw0'_e1]
          have := congrArg (Q.cs.geometricRepresentation w0⁻¹) hw0_e1
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
          exact this.symm
        have h1 := chambers_unique Q he1_chamber hfix2
        exact eq_of_inv_mul_eq_one h1
      have hw0_sq : w0 * w0 = 1 := by rw [← hw0_eq] at hw0_prod1; exact hw0_prod1
      have hw0_e2 : Q.cs.geometricRepresentation w0 e2 = e2 := by
        have he2_rot : rotVec (Real.pi / 2) = e2 := by
          dsimp [rotVec]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; module
        dsimp [w0]
        rw [map_mul, Module.End.mul_apply]
        conv_lhs => arg 2; arg 2; rw [← he2_rot]
        rw [hc_pow_rot]
        change sminus (rotVec (Real.pi / 2 + (q : ℝ) * (2 * θ))) = e2
        dsimp [rotVec, sminus]
        rw [hsminus_rot]
        have hang : -θ - (Real.pi / 2 + (q : ℝ) * (2 * θ)) = Real.pi / 2 - 2 * Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang, Real.cos_sub, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        module
      exact ⟨w0, hw0_sq, hw0_e1, Or.inr ⟨⟨q, hq⟩, q, hm0_eq, rfl, hw0_eq, hw0_e2⟩⟩
  obtain ⟨w0, hw0_sq, hw0_e1, hw0_parity⟩ := hw0_exists
  have hw0_pos_roots : ∀ β : Q.B →₀ ℝ, β ∈ positiveRoots Q.cs →
      -Q.cs.geometricRepresentation w0 β ∈ positiveRoots Q.cs := by
    intro β ⟨hβ_root, hβ_nn⟩
    have hβ_ne : β ≠ 0 := by
      obtain ⟨w, l, hwl⟩ := hβ_root
      intro h0
      have hfm : Q.M.geometricForm β β = 1 := by
        rw [← hwl, Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
      simp [h0] at hfm
    have hβ_pos_coord : ∃ j : Q.B, 0 < β j := by
      by_contra hno; push Not at hno; apply hβ_ne; ext j; exact le_antisymm (hno j) (hβ_nn j)
    have hβ_e1_pos : 0 < Q.M.geometricForm β e1 := by
      conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu β]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_pos' (fun j _ => mul_nonneg (hβ_nn j) (he1_chamber j).le) ?_
      obtain ⟨j, hj⟩ := hβ_pos_coord
      exact ⟨j, Finset.mem_univ j, mul_pos hj (he1_chamber j)⟩
    have hwβ_root : Q.cs.geometricRepresentation w0 β ∈ roots Q.cs := by
      obtain ⟨w, l, rfl⟩ := hβ_root
      exact ⟨w0 * w, l, by rw [map_mul, Module.End.mul_apply]⟩
    have hneg_root : -Q.cs.geometricRepresentation w0 β ∈ roots Q.cs := by
      obtain ⟨w, l, hwl⟩ := hwβ_root
      exact ⟨w * Q.cs.simple l, l, by
        rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
          geometricForm_simpleRoot_self, map_sub, map_smul, hwl]; module⟩
    have hwβ_e1 : Q.M.geometricForm (Q.cs.geometricRepresentation w0 β) e1 < 0 := by
      have hform : Q.M.geometricForm (Q.cs.geometricRepresentation w0 β) (-e1) = Q.M.geometricForm β e1 := by
        rw [← hw0_e1, Glue.geometricForm_geometricRepresentation]
      simp only [map_neg] at hform
      linarith
    rcases roots_dichotomy hwβ_root with hw_nn | hw_neg
    · have hge0 : 0 ≤ Q.M.geometricForm (Q.cs.geometricRepresentation w0 β) e1 := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu (Q.cs.geometricRepresentation w0 β)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn j) (he1_chamber j).le
      linarith
    · exact ⟨hneg_root, hw_neg⟩
  have hstar_ex : ∀ i : Q.B, ∃ j : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot j := by
    intro i
    let γ := -Q.cs.geometricRepresentation w0 (simpleRoot i)
    have hγ_pos : γ ∈ positiveRoots Q.cs :=
      hw0_pos_roots (simpleRoot i) ⟨⟨1, i, by rw [map_one, Module.End.one_apply]⟩, isNonneg_single i⟩
    have hsum : ∑ j : Q.B, γ j • (-Q.cs.geometricRepresentation w0 (simpleRoot j)) = simpleRoot i := by
      have h1 : -Q.cs.geometricRepresentation w0 γ = simpleRoot i := by
        dsimp [γ]
        rw [map_neg, neg_neg, ← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply]
      rw [← h1]
      conv_rhs => arg 1; arg 2; rw [finsupp_eq_sum_simpleRoot_fsu γ]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]; module
    have hex_j : ∃ j : Q.B, 0 < γ j := by
      by_contra hno; push Not at hno
      have h0 : γ = 0 := by ext j; exact le_antisymm (hno j) (hγ_pos.2 j)
      have hfm : Q.M.geometricForm γ γ = 1 := by
        dsimp [γ]
        simp only [map_neg, LinearMap.neg_apply, neg_neg, Glue.geometricForm_geometricRepresentation,
          geometricForm_simpleRoot_self]
      simp [h0] at hfm
    obtain ⟨j, hj_pos⟩ := hex_j
    let δ := -Q.cs.geometricRepresentation w0 (simpleRoot j)
    have hδ_pos : δ ∈ positiveRoots Q.cs :=
      hw0_pos_roots (simpleRoot j) ⟨⟨1, j, by rw [map_one, Module.End.one_apply]⟩, isNonneg_single j⟩
    have hother0 : ∀ l : Q.B, l ≠ i → δ l = 0 := by
      intro l hli
      have hterm : γ j * δ l ≤ (simpleRoot i) l := by
        have := congrArg (fun f : Q.B →₀ ℝ => f l) hsum
        rw [finsupp_sum_apply_fsu] at this
        have hle : (γ j • (-Q.cs.geometricRepresentation w0 (simpleRoot j))) l ≤
            ∑ m : Q.B, (γ m • (-Q.cs.geometricRepresentation w0 (simpleRoot m))) l := by
          refine Finset.single_le_sum
            (f := fun m : Q.B => (γ m • (-Q.cs.geometricRepresentation w0 (simpleRoot m))) l)
            (fun m _ => ?_) (Finset.mem_univ j)
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hm_pos := hw0_pos_roots (simpleRoot m)
            ⟨⟨1, m, by rw [map_one, Module.End.one_apply]⟩, isNonneg_single m⟩
          exact mul_nonneg (hγ_pos.2 m) (hm_pos.2 l)
        rw [this] at hle
        change (γ j • δ) l ≤ (simpleRoot i) l at hle
        simpa [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using hle
      have hsi_l : (simpleRoot i) l = 0 := by simp [simpleRoot_apply, Ne.symm hli]
      rw [hsi_l] at hterm
      have hnonneg : 0 ≤ δ l := hδ_pos.2 l
      nlinarith
    have hδ_eq : δ = δ i • simpleRoot i := by
      ext l
      by_cases hli : l = i
      · subst hli; simp [simpleRoot_apply]
      · simp [simpleRoot_apply, Ne.symm hli, hother0 l hli]
    have hδ_form : Q.M.geometricForm δ δ = 1 := by
      dsimp [δ]
      simp only [map_neg, LinearMap.neg_apply, neg_neg, Glue.geometricForm_geometricRepresentation,
        geometricForm_simpleRoot_self]
    rw [hδ_eq] at hδ_form
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self, mul_one] at hδ_form
    have hδ_i1 : δ i = 1 := by nlinarith [hδ_pos.2 i]
    have hδ_si : δ = simpleRoot i := by rw [hδ_eq, hδ_i1, one_smul]
    refine ⟨j, ?_⟩
    have h1 := congrArg (Q.cs.geometricRepresentation w0) hδ_si
    dsimp [δ] at h1
    rw [map_neg, ← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply] at h1
    exact h1.symm
  choose star hstar using hstar_ex
  have hstar_inv : ∀ i : Q.B, star (star i) = i := by
    intro i
    have h1 := congrArg (Q.cs.geometricRepresentation w0) (hstar i)
    rw [← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply, map_neg, hstar (star i),
      neg_neg] at h1
    have hcoord := congrArg (fun f : Q.B →₀ ℝ => f i) h1
    simp only [simpleRoot_apply, ↓reduceIte] at hcoord
    by_contra hne
    have hne' : star (star i) ≠ i := hne
    simp [hne'] at hcoord
  have hstar_colour : ∀ (s : ℝ), (s = -1 ∨ s = 1) → Q.cs.geometricRepresentation w0 e2 = s • e2 →
      ∀ i : Q.B, (s = -1 → Q.chi.colour (star i) = Q.chi.colour i) ∧
        (s = 1 → Q.chi.colour (star i) = !(Q.chi.colour i)) := by
    intro s hs hwe2 i
    have hfe2_eq : Q.M.geometricForm (simpleRoot (star i)) e2 = -s * Q.M.geometricForm (simpleRoot i) e2 := by
      have h1 : Q.M.geometricForm (simpleRoot (star i)) e2 =
          -Q.M.geometricForm (Q.cs.geometricRepresentation w0 (simpleRoot i)) e2 := by
        rw [hstar i, map_neg, LinearMap.neg_apply, neg_neg]
      rw [h1]
      have h2 : Q.M.geometricForm (Q.cs.geometricRepresentation w0 (simpleRoot i)) (s • e2) =
          Q.M.geometricForm (simpleRoot i) e2 := by
        rw [← hwe2, Glue.geometricForm_geometricRepresentation]
      rw [map_smul, smul_eq_mul] at h2
      rcases hs with rfl | rfl <;> linarith
    have hsign_i : (Q.chi.colour i = true → Q.M.geometricForm (simpleRoot i) e2 < 0) ∧
        (Q.chi.colour i = false → 0 < Q.M.geometricForm (simpleRoot i) e2) := by
      have h1 := (hroot_rot i (Real.pi / 2)).1
      have h2 := (hroot_rot i (Real.pi / 2)).2
      have hrot_e2 : Real.cos (Real.pi / 2) • e1 + Real.sin (Real.pi / 2) • e2 = e2 := by
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; module
      rw [hrot_e2] at h1 h2
      constructor
      · intro hi
        rw [h1 hi]
        have hsin : Real.sin (θ / 2 - Real.pi / 2) = -Real.cos (θ / 2) := by
          rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hsin]
        have hvi := hv_pos i
        have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
        have hprod : 0 < Real.sqrt 2 * v i * Real.cos (θ / 2) := by positivity
        linarith
      · intro hi
        rw [h2 hi]
        have hsin : Real.sin (θ / 2 + Real.pi / 2) = Real.cos (θ / 2) := by
          rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hsin]
        have hvi := hv_pos i
        have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
        positivity
    have hsign_si : (Q.chi.colour (star i) = true → Q.M.geometricForm (simpleRoot (star i)) e2 < 0) ∧
        (Q.chi.colour (star i) = false → 0 < Q.M.geometricForm (simpleRoot (star i)) e2) := by
      have h1 := (hroot_rot (star i) (Real.pi / 2)).1
      have h2 := (hroot_rot (star i) (Real.pi / 2)).2
      have hrot_e2 : Real.cos (Real.pi / 2) • e1 + Real.sin (Real.pi / 2) • e2 = e2 := by
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; module
      rw [hrot_e2] at h1 h2
      constructor
      · intro hi
        rw [h1 hi]
        have hsin : Real.sin (θ / 2 - Real.pi / 2) = -Real.cos (θ / 2) := by
          rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hsin]
        have hvi := hv_pos (star i)
        have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
        have hprod : 0 < Real.sqrt 2 * v (star i) * Real.cos (θ / 2) := by positivity
        linarith
      · intro hi
        rw [h2 hi]
        have hsin : Real.sin (θ / 2 + Real.pi / 2) = Real.cos (θ / 2) := by
          rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hsin]
        have hvi := hv_pos (star i)
        have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
        positivity
    constructor
    · intro hs1
      rw [hs1] at hfe2_eq
      cases hci : Q.chi.colour i <;> cases hcs : Q.chi.colour (star i)
      · rfl
      · exfalso; linarith [hsign_i.2 hci, hsign_si.1 hcs]
      · exfalso; linarith [hsign_i.1 hci, hsign_si.2 hcs]
      · rfl
    · intro hs1
      rw [hs1] at hfe2_eq
      cases hci : Q.chi.colour i <;> cases hcs : Q.chi.colour (star i)
      · exfalso; linarith [hsign_i.2 hci, hsign_si.2 hcs]
      · rfl
      · rfl
      · exfalso; linarith [hsign_i.1 hci, hsign_si.1 hcs]
  have hc_pos_of_true : ∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
      Q.cs.geometricRepresentation (cG ^ m) (simpleRoot i) ∈ positiveRoots Q.cs := by
    intro i hi m hm
    let γ := Q.cs.geometricRepresentation (cG ^ m) (simpleRoot i)
    have hγ_root : γ ∈ roots Q.cs := ⟨cG ^ m, i, rfl⟩
    have hinv_rot : Q.cs.geometricRepresentation (cG ^ m)⁻¹ (rotVec 0) =
        rotVec (-(m : ℝ) * (2 * θ)) := by
      have h1 := hc_pow_rot m (-(m : ℝ) * (2 * θ))
      have h0 : -(m : ℝ) * (2 * θ) + (m : ℝ) * (2 * θ) = 0 := by ring
      rw [h0] at h1
      have h2 := congrArg (Q.cs.geometricRepresentation (cG ^ m)⁻¹) h1
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h2
      exact h2.symm
    have hγ_e1 : Q.M.geometricForm γ e1 =
        Real.sqrt 2 * v i * Real.sin ((2 * (m : ℝ) + 1 / 2) * θ) := by
      calc Q.M.geometricForm γ e1
          = Q.M.geometricForm (Q.cs.geometricRepresentation (cG ^ m)⁻¹ γ)
              (Q.cs.geometricRepresentation (cG ^ m)⁻¹ e1) :=
            (Glue.geometricForm_geometricRepresentation Q.cs (cG ^ m)⁻¹ γ e1).symm
        _ = Q.M.geometricForm (simpleRoot i) (rotVec (-(m : ℝ) * (2 * θ))) := by
            have hleft : Q.cs.geometricRepresentation (cG ^ m)⁻¹ γ = simpleRoot i := by
              dsimp [γ]
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hleft, ← he1_rot, hinv_rot]
        _ = Real.sqrt 2 * v i * Real.sin (θ / 2 - -(m : ℝ) * (2 * θ)) := by
            dsimp [rotVec]; exact (hroot_rot i _).1 hi
        _ = Real.sqrt 2 * v i * Real.sin ((2 * (m : ℝ) + 1 / 2) * θ) := by congr 2; ring
    have hang_pos : 0 < (2 * (m : ℝ) + 1 / 2) * θ := by positivity
    have hang_lt : (2 * (m : ℝ) + 1 / 2) * θ < Real.pi := by
      have hm_real : 2 * (m : ℝ) + 1 / 2 < (m0 : ℝ) := by
        have : (2 * m + 1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ m0)
        linarith
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
      rw [hθ_pi, mul_div_assoc', div_lt_iff₀ hm0_pos, mul_comm Real.pi (m0 : ℝ)]
      exact mul_lt_mul_of_pos_right hm_real Real.pi_pos
    have hsin_pos : 0 < Real.sin ((2 * (m : ℝ) + 1 / 2) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt
    have hvi := hv_pos i
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hform_pos : 0 < Q.M.geometricForm γ e1 := by rw [hγ_e1]; positivity
    rcases roots_dichotomy hγ_root with hnn | hneg
    · exact ⟨hγ_root, hnn⟩
    · exfalso
      have hge0 : 0 ≤ Q.M.geometricForm (-γ) e1 := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu (-γ)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hneg j) (he1_chamber j).le
      simp only [map_neg, LinearMap.neg_apply] at hge0
      linarith
  have hc_splus_pos_of_false : ∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
      Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs := by
    intro i hi m hm
    let γ := Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true) (simpleRoot i)
    have hγ_root : γ ∈ roots Q.cs := ⟨cG ^ m * Q.chi.prod true, i, rfl⟩
    have hsp_inv : (Q.chi.prod true)⁻¹ = Q.chi.prod true :=
      inv_eq_iff_mul_eq_one.mpr (bicolouring_prod_sq Q.chi true)
    have hinv_rot : Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true)⁻¹ e1 =
        rotVec ((2 * (m : ℝ) + 1) * θ) := by
      have hinv_eq : (cG ^ m * Q.chi.prod true)⁻¹ = Q.chi.prod true * (cG ^ m)⁻¹ := by
        rw [mul_inv_rev, hsp_inv]
      have h1 := hc_pow_rot m (-(m : ℝ) * (2 * θ))
      have h0 : -(m : ℝ) * (2 * θ) + (m : ℝ) * (2 * θ) = 0 := by ring
      rw [h0, he1_rot] at h1
      have h2 := congrArg (Q.cs.geometricRepresentation (cG ^ m)⁻¹) h1
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h2
      rw [hinv_eq, map_mul, Module.End.mul_apply, ← h2]
      change splus (rotVec (-(m : ℝ) * (2 * θ))) = rotVec ((2 * (m : ℝ) + 1) * θ)
      dsimp [rotVec, splus]
      rw [hsplus_rot]
      rw [show θ - -(m : ℝ) * (2 * θ) = (2 * (m : ℝ) + 1) * θ by ring]
    have hγ_e1 : Q.M.geometricForm γ e1 =
        Real.sqrt 2 * v i * Real.sin ((2 * (m : ℝ) + 3 / 2) * θ) := by
      calc Q.M.geometricForm γ e1
          = Q.M.geometricForm (Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true)⁻¹ γ)
              (Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true)⁻¹ e1) :=
            (Glue.geometricForm_geometricRepresentation Q.cs _ γ e1).symm
        _ = Q.M.geometricForm (simpleRoot i) (rotVec ((2 * (m : ℝ) + 1) * θ)) := by
            have hleft : Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true)⁻¹ γ = simpleRoot i := by
              dsimp [γ]
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hleft, hinv_rot]
        _ = Real.sqrt 2 * v i * Real.sin (θ / 2 + (2 * (m : ℝ) + 1) * θ) := by
            dsimp [rotVec]; exact (hroot_rot i _).2 hi
        _ = Real.sqrt 2 * v i * Real.sin ((2 * (m : ℝ) + 3 / 2) * θ) := by congr 2; ring
    have hang_pos : 0 < (2 * (m : ℝ) + 3 / 2) * θ := by positivity
    have hang_lt : (2 * (m : ℝ) + 3 / 2) * θ < Real.pi := by
      have hm_real : 2 * (m : ℝ) + 3 / 2 < (m0 : ℝ) := by
        have : (2 * m + 2 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm
        linarith
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
      rw [hθ_pi, mul_div_assoc', div_lt_iff₀ hm0_pos, mul_comm Real.pi (m0 : ℝ)]
      exact mul_lt_mul_of_pos_right hm_real Real.pi_pos
    have hsin_pos : 0 < Real.sin ((2 * (m : ℝ) + 3 / 2) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt
    have hvi := hv_pos i
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hform_pos : 0 < Q.M.geometricForm γ e1 := by rw [hγ_e1]; positivity
    rcases roots_dichotomy hγ_root with hnn | hneg
    · exact ⟨hγ_root, hnn⟩
    · exfalso
      have hge0 : 0 ≤ Q.M.geometricForm (-γ) e1 := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu (-γ)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hneg j) (he1_chamber j).le
      simp only [map_neg, LinearMap.neg_apply] at hge0
      linarith
  refine ⟨w0, star, hw0_sq, hstar_inv, hstar, hc_pos_of_true, hc_splus_pos_of_false, ?_⟩
  rcases hw0_parity with ⟨heven, q, hq_eq, hw0_eq, hwe2⟩ | ⟨hodd, q, hq_eq, hw0_eq, hw0_eq', hwe2⟩
  · refine Or.inl ⟨heven, q, hq_eq, hw0_eq, fun i => ?_⟩
    exact (hstar_colour (-1) (Or.inl rfl) (by rw [neg_one_smul]; exact hwe2) i).1 rfl
  · refine Or.inr ⟨hodd, q, hq_eq, hw0_eq, hw0_eq', fun i => ?_⟩
    exact (hstar_colour 1 (Or.inr rfl) (by rw [one_smul]; exact hwe2) i).2 rfl

lemma coxeterPlane_data (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B) :
    ∃ (m0 : ℕ) (w0 : Q.G) (star : Q.B → Q.B),
      3 ≤ m0 ∧
      (Q.chi.prod true * Q.chi.prod false) ^ m0 = 1 ∧
      w0 * w0 = 1 ∧
      (∀ i : Q.B, star (star i) = i) ∧
      (∀ i : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i)) ∧
      (∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
        Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot i) ∈ positiveRoots Q.cs) ∧
      (∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
        Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs) ∧
      ((Even m0 ∧
          ∃ q : ℕ, m0 = 2 * q ∧ w0 = (Q.chi.prod true * Q.chi.prod false) ^ q ∧
            ∀ i : Q.B, Q.chi.colour (star i) = Q.chi.colour i) ∨
       (Odd m0 ∧
          ∃ q : ℕ, m0 = 2 * q + 1 ∧
            w0 = Q.chi.prod false * (Q.chi.prod true * Q.chi.prod false) ^ q ∧
            w0 = (Q.chi.prod true * Q.chi.prod false) ^ q * Q.chi.prod true ∧
            ∀ i : Q.B, Q.chi.colour (star i) = !(Q.chi.colour i))) := by
  obtain ⟨v, lam, hv_pos, hvS, hlam_pos, hlam_lt2, hAv_eq⟩ := perron_frobenius Q hcard
  obtain ⟨e1, e2, θ, i0, hi0, hθ_pos, hθ_lt, he1_norm, _, he12_ortho,
    hsplus_rot, hsminus_rot, hroot_rot⟩ := coxPlane_basis Q v lam hv_pos hvS hlam_pos hlam_lt2 hAv_eq
  obtain ⟨m0, hm0_ge3, hθ_pi, hc_m0⟩ :=
    coxPlane_order Q v e1 e2 θ i0 hv_pos hi0 hθ_pos hθ_lt he1_norm he12_ortho hsplus_rot hsminus_rot hroot_rot
  obtain ⟨w0, star, hw0_sq, hstar_inv, hstar, hc1, hc2, hpar⟩ :=
    coxPlane_w0 Q v e1 e2 θ m0 hv_pos hm0_ge3 hθ_pi hc_m0 hθ_pos hθ_lt hsplus_rot hsminus_rot hroot_rot
  exact ⟨m0, w0, star, hm0_ge3, hc_m0, hw0_sq, hstar_inv, hstar, hc1, hc2, hpar⟩

/-! ### Stage 3d: Compatibility with `-simpleRoot i` (`compat_neg_simpleRoot`) -/

lemma geomRep_pow_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (g : W) (m : ℕ) (v : B →₀ ℝ) :
    cs.geometricRepresentation (g ^ m) v = (cs.geometricRepresentation g)^[m] v := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, Function.iterate_succ_apply', ih]

lemma positiveRoots_mem_iff {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] {cs : CoxeterSystem M W} (r : B →₀ ℝ) :
    r ∈ positiveRoots cs ↔ r ∈ roots cs ∧ IsNonneg r := by
  simp only [positiveRoots, Set.mem_ofPred_eq]

lemma simpleRoot_mem_positiveRoots {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs := by
  rw [positiveRoots_mem_iff]
  refine ⟨⟨1, i, by simp⟩, isNonneg_single i⟩

lemma neg_mem_roots {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    -r ∈ roots cs := by
  obtain ⟨w, i, rfl⟩ := hr
  refine ⟨w * cs.simple i, i, ?_⟩
  rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
    geometricForm_simpleRoot_self]
  have h2 : (simpleRoot i : B →₀ ℝ) - (2 * 1 : ℝ) • simpleRoot i = -simpleRoot i := by module
  rw [h2, map_neg]

lemma neg_simpleRoot_notMem_positiveRoots {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∉ positiveRoots cs := by
  intro h
  rw [positiveRoots_mem_iff] at h
  have h0 := h.2 i
  simp [simpleRoot_apply] at h0
  linarith

lemma neg_simpleRoot_inj {B : Type*} [DecidableEq B] {i j : B}
    (h : (-simpleRoot i : B →₀ ℝ) = -simpleRoot j) : i = j := by
  have hc := congrArg (fun f : B →₀ ℝ => f i) h
  simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot_apply, ↓reduceIte] at hc
  by_contra hne
  have hne' : j ≠ i := fun h1 => hne h1.symm
  simp [hne'] at hc

lemma sigmaMinus_of_pos {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) :
    sigmaMinus χ γ = cs.geometricRepresentation (χ.prod false) γ := by
  unfold sigmaMinus
  split_ifs with h1
  · exfalso
    rcases h1 with ⟨i, _, rfl⟩
    exact neg_simpleRoot_notMem_positiveRoots cs i hγ
  · rfl

lemma Rphi_eq_coxeter_of_pos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs)
    (hc : cs.geometricRepresentation (χ.prod true * χ.prod false) γ ∈ positiveRoots cs) :
    Rphi χ γ = cs.geometricRepresentation (χ.prod true * χ.prod false) γ := by
  have hγ_aPos : γ ∈ aPos cs := (aPos_mem_iff γ).mpr (Or.inl hγ)
  rw [Rphi_eq_sigma χ hγ_aPos, sigmaMinus_of_pos χ hγ]
  unfold sigmaMinus
  split_ifs with h1
  · exfalso
    rcases h1 with ⟨j, hjf, heq⟩
    have hj_false : χ.colour j = false := by simpa [flipBicolouring] using hjf
    have hc_coord : (cs.geometricRepresentation (χ.prod true * χ.prod false) γ) j = -1 := by
      rw [map_mul, Module.End.mul_apply, heq, bicolouring_prod_apply]
      simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.coe_neg, Pi.neg_apply, simpleRoot_apply]
      have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = true),
          2 * M.geometricForm (simpleRoot x) (-simpleRoot j) * (if x = j then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxj : x ≠ j := fun h => by rw [h, hj_false] at hx; simp at hx
        simp [hxj]
      rw [hs0, sub_zero]
      simp
    rw [positiveRoots_mem_iff] at hc
    have h0 := hc.2 j
    linarith
  · rw [flipBicolouring_prod, Bool.not_false, ← Module.End.mul_apply, ← map_mul]

lemma exists_iter_neg_simpleRoot (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    {b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs) :
    ∃ (m : ℕ) (l : Q.B), (Rphi Q.chi)^[m] b = -simpleRoot l := by
  classical
  by_cases hb_pos : b ∈ positiveRoots Q.cs
  · obtain ⟨m0, _, _, hm0_ge3, hc_m0, _⟩ := coxeterPlane_data Q hcard
    let cG : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
      Q.cs.geometricRepresentation (Q.chi.prod true * Q.chi.prod false)
    have hex_not : ∃ m : ℕ, cG^[m] b ∉ positiveRoots Q.cs := by
      by_contra hall
      push Not at hall
      let S : Q.B →₀ ℝ := ∑ m ∈ Finset.range m0, cG^[m] b
      have hcS : cG S = S := by
        dsimp [S]
        rw [map_sum]
        have hshift : ∑ m ∈ Finset.range m0, cG (cG^[m] b) =
            ∑ m ∈ Finset.range m0, cG^[m + 1] b :=
          Finset.sum_congr rfl fun m _ => (Function.iterate_succ_apply' cG m b).symm
        have hcm0 : cG^[m0] b = b := by
          dsimp [cG]
          rw [← geomRep_pow_apply, hc_m0, map_one, Module.End.one_apply]
        have hsum1 : b + ∑ m ∈ Finset.range m0, cG^[m + 1] b =
            ∑ m ∈ Finset.range (m0 + 1), cG^[m] b := by
          rw [Finset.sum_range_succ' (fun m => cG^[m] b) m0, Function.iterate_zero_apply, add_comm]
        have hsum2 : ∑ m ∈ Finset.range m0, cG^[m] b + b =
            ∑ m ∈ Finset.range (m0 + 1), cG^[m] b := by
          rw [Finset.sum_range_succ (fun m => cG^[m] b) m0, hcm0]
        rw [hshift]
        exact add_left_cancel (hsum1.trans (by rw [← hsum2, add_comm]))
      have hS0 : S = 0 := by
        apply one_sub_coxeter_inj Q.chi
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_zero]
        change S - cG S = 0
        rw [hcS, sub_self]
      have hb_ne0 : b ≠ 0 := by
        have hb_root := (positiveRoots_mem_iff b).mp hb_pos |>.1
        obtain ⟨w, i, rfl⟩ := hb_root
        intro h0
        have hf : Q.M.geometricForm (Q.cs.geometricRepresentation w (simpleRoot i))
            (Q.cs.geometricRepresentation w (simpleRoot i)) = 1 := by
          rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
        simp [h0] at hf
      have hb_j0 : ∃ j0 : Q.B, 0 < b j0 := by
        by_contra hno
        push Not at hno
        have hb_nn := (positiveRoots_mem_iff b).mp hb_pos |>.2
        apply hb_ne0
        ext j
        exact le_antisymm (hno j) (hb_nn j)
      obtain ⟨j0, hj0⟩ := hb_j0
      have hSj0 : 0 < S j0 := by
        dsimp [S]
        rw [finsupp_sum_apply_fsu]
        have hmem0 : (0 : ℕ) ∈ Finset.range m0 := Finset.mem_range.mpr (by omega)
        have hnonneg : ∀ m ∈ Finset.range m0, 0 ≤ (cG^[m] b) j0 := fun m _ =>
          ((positiveRoots_mem_iff _).mp (hall m)).2 j0
        have hsplit := Finset.add_sum_erase (Finset.range m0) (fun m => (cG^[m] b) j0) hmem0
        have hrest : 0 ≤ ∑ m ∈ (Finset.range m0).erase 0, (cG^[m] b) j0 :=
          Finset.sum_nonneg fun m hm => hnonneg m (Finset.mem_of_mem_erase hm)
        rw [Function.iterate_zero_apply] at hsplit
        linarith
      rw [hS0, Finsupp.coe_zero, Pi.zero_apply] at hSj0
      linarith
    let m1 := Nat.find hex_not
    have hm1_spec : cG^[m1] b ∉ positiveRoots Q.cs := Nat.find_spec hex_not
    have hm1_pos : 0 < m1 := by
      by_contra h0
      have hm1_0 : m1 = 0 := by omega
      rw [hm1_0, Function.iterate_zero_apply] at hm1_spec
      exact hm1_spec hb_pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm1_pos.ne'
    have hlt_pos : ∀ r ≤ k, cG^[r] b ∈ positiveRoots Q.cs := fun r hr => by
      by_contra hnot
      have hle := Nat.find_min' hex_not hnot
      omega
    have hiter_eq : ∀ r ≤ k, (Rphi Q.chi)^[r] b = cG^[r] b := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        exact Rphi_eq_coxeter_of_pos Q.chi (hlt_pos r (by omega))
          (by rw [← Function.iterate_succ_apply' cG r b]; exact hlt_pos (r + 1) hr)
    let γ := cG^[k] b
    have hγ_pos : γ ∈ positiveRoots Q.cs := hlt_pos k le_rfl
    have hγ_aPos : γ ∈ aPos Q.cs := (aPos_mem_iff γ).mpr (Or.inl hγ_pos)
    have hcγ_not : cG γ ∉ positiveRoots Q.cs := by
      dsimp [γ]
      rw [← Function.iterate_succ_apply' cG k b, ← hk]
      exact hm1_spec
    have hsγ_aPos : sigmaMinus Q.chi γ ∈ aPos Q.cs := sigmaMinus_mem_aPos Q.chi hγ_aPos
    by_cases hsγ_pos : sigmaMinus Q.chi γ ∈ positiveRoots Q.cs
    · have hR_eq : Rphi Q.chi γ = cG γ := by
        rw [Rphi_eq_sigma Q.chi hγ_aPos, sigmaMinus_of_pos (flipBicolouring Q.chi) hsγ_pos,
          sigmaMinus_of_pos Q.chi hγ_pos, flipBicolouring_prod, Bool.not_false,
          ← Module.End.mul_apply, ← map_mul]
      have hR_aPos : Rphi Q.chi γ ∈ aPos Q.cs := Rphi_mem_aPos Q.chi hγ_aPos
      rw [hR_eq] at hR_aPos
      rcases (aPos_mem_iff (cG γ)).mp hR_aPos with hc_pos | ⟨l, hl⟩
      · exact absurd hc_pos hcγ_not
      · refine ⟨k + 1, l, ?_⟩
        rw [Function.iterate_succ_apply', hiter_eq k le_rfl]
        change Rphi Q.chi γ = -simpleRoot l
        rw [hR_eq, hl]
    · rcases (aPos_mem_iff (sigmaMinus Q.chi γ)).mp hsγ_aPos with hs_pos | ⟨l, hl⟩
      · exact absurd hs_pos hsγ_pos
      · have hflip_l : (flipBicolouring Q.chi).colour l = true := by
          by_contra hnf
          have hfl : (flipBicolouring Q.chi).colour l = false := Bool.eq_false_of_not_eq_true hnf
          have htrue : Q.chi.colour l = true := by
            simpa [flipBicolouring] using hfl
          have hcoord := sigmaMinus_coord_of_colour_true Q.chi htrue γ
          rw [hl] at hcoord
          simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot_apply, ↓reduceIte] at hcoord
          have h0 := (positiveRoots_mem_iff γ).mp hγ_pos |>.2 l
          linarith
        refine ⟨k + 1, l, ?_⟩
        rw [Function.iterate_succ_apply', hiter_eq k le_rfl]
        change Rphi Q.chi γ = -simpleRoot l
        rw [Rphi_eq_sigma Q.chi hγ_aPos, hl]
        exact sigmaMinus_neg_simpleRoot_of_true (flipBicolouring Q.chi) hflip_l
  · rcases (aPos_mem_iff b).mp hb with hb_p | ⟨l, hl⟩
    · exact absurd hb_p hb_pos
    · exact ⟨0, l, hl⟩

lemma bicolouring_prod_neg_simpleRoot_of_ne {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i : B} {b : Bool} (hi : χ.colour i ≠ b) :
    (cs.geometricRepresentation (χ.prod b) (-simpleRoot i)) i = -1 := by
  rw [bicolouring_prod_apply]
  simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.coe_neg, Pi.neg_apply, simpleRoot_apply, ↓reduceIte]
  have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = b),
      2 * M.geometricForm (simpleRoot x) (-simpleRoot i) * (if x = i then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hxi : x ≠ i := fun h => hi (h ▸ hx)
    simp [hxi]
  rw [hs0, sub_zero]

lemma negW0_coord {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (w0 : W) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (x : B →₀ ℝ) (i : B) :
    (-cs.geometricRepresentation w0 x) (star i) = x i := by
  have hexp : -cs.geometricRepresentation w0 x = ∑ j : B, x j • simpleRoot (star j) := by
    conv_lhs => arg 1; arg 2; rw [finsupp_eq_sum_simpleRoot_fsu x]
    simp only [map_sum, map_smul, hstar, Finset.sum_neg_distrib, neg_neg, smul_neg]
  rw [hexp, finsupp_sum_apply_fsu]
  rw [Finset.sum_eq_single i]
  · simp [simpleRoot_apply]
  · intro j _ hji
    have hne : star j ≠ star i := fun h => hji (by simpa [hstar_inv] using congrArg star h)
    simp [simpleRoot_apply, hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma negW0_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}
    (w0 : W) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    -cs.geometricRepresentation w0 a ∈ aPos cs := by
  rw [aPos_mem_iff] at ha ⊢
  rcases ha with ha_pos | ⟨i, rfl⟩
  · refine Or.inl ?_
    rw [positiveRoots_mem_iff] at ha_pos ⊢
    refine ⟨?_, fun j => ?_⟩
    · obtain ⟨w, i, rfl⟩ := ha_pos.1
      exact neg_mem_roots ⟨w0 * w, i, by rw [map_mul, Module.End.mul_apply]⟩
    · have hj := negW0_coord w0 star hstar_inv hstar a (star j)
      rw [hstar_inv j] at hj
      rw [hj]
      exact ha_pos.2 (star j)
  · refine Or.inr ⟨star i, ?_⟩
    rw [map_neg, neg_neg, hstar i]

lemma negW0_prod {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (w0 : W) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (χ₁ χ₂ : Bicolouring cs) (hcol : ∀ j : B, χ₁.colour (star j) = χ₂.colour j)
    (b : Bool) (v : B →₀ ℝ) :
    -cs.geometricRepresentation w0 (cs.geometricRepresentation (χ₁.prod b) v) =
      cs.geometricRepresentation (χ₂.prod b) (-cs.geometricRepresentation w0 v) := by
  rw [bicolouring_prod_apply, bicolouring_prod_apply, map_sub, map_sum, neg_sub]
  have hterm : ∑ i ∈ Finset.univ.filter (fun i => χ₁.colour i = b),
      cs.geometricRepresentation w0 ((2 * M.geometricForm (simpleRoot i) v) • simpleRoot i) =
      -∑ k ∈ Finset.univ.filter (fun k => χ₂.colour k = b),
        (2 * M.geometricForm (simpleRoot k) (-cs.geometricRepresentation w0 v)) • simpleRoot k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => star i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hcol (star i), hstar_inv i, hi]
    · intro i₁ _ i₂ _ h
      simpa [hstar_inv] using congrArg star h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨star k, by simp [hcol k, hk], hstar_inv k⟩
    · intro i _
      rw [map_smul, hstar i]
      have hform : M.geometricForm (simpleRoot i) v =
          M.geometricForm (simpleRoot (star i)) (-cs.geometricRepresentation w0 v) := by
        calc M.geometricForm (simpleRoot i) v
            = M.geometricForm (cs.geometricRepresentation w0 (simpleRoot i))
                (cs.geometricRepresentation w0 v) :=
              (Glue.geometricForm_geometricRepresentation cs w0 (simpleRoot i) v).symm
          _ = M.geometricForm (-simpleRoot (star i)) (cs.geometricRepresentation w0 v) := by
              rw [hstar i]
          _ = M.geometricForm (simpleRoot (star i)) (-cs.geometricRepresentation w0 v) := by
              simp [map_neg]
      rw [hform]
      module
  rw [hterm]
  abel

lemma negW0_sigmaMinus {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (w0 : W) (hw0_sq : w0 * w0 = 1) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (χ₁ χ₂ : Bicolouring cs) (hcol : ∀ j : B, χ₁.colour (star j) = χ₂.colour j)
    (v : B →₀ ℝ) :
    -cs.geometricRepresentation w0 (sigmaMinus χ₁ v) =
      sigmaMinus χ₂ (-cs.geometricRepresentation w0 v) := by
  have hiff : (∃ i : B, χ₁.colour i = true ∧ v = -simpleRoot i) ↔
      (∃ k : B, χ₂.colour k = true ∧ -cs.geometricRepresentation w0 v = -simpleRoot k) := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨star i, ?_, ?_⟩
      · rw [← hcol (star i), hstar_inv i, hi]
      · rw [map_neg, neg_neg, hstar i]
    · rintro ⟨k, hk, heq⟩
      refine ⟨star k, ?_, ?_⟩
      · rw [hcol k, hk]
      · have h1 := congrArg (fun x => -cs.geometricRepresentation w0 x) heq
        rw [map_neg, neg_neg, ← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply,
          map_neg, neg_neg, hstar k] at h1
        exact h1
  unfold sigmaMinus
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact negW0_prod w0 star hstar_inv hstar χ₁ χ₂ hcol false v

lemma negW0_Rphi_iter {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}
    (w0 : W) (hw0_sq : w0 * w0 = 1) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (χ₁ χ₂ : Bicolouring cs) (hcol : ∀ j : B, χ₁.colour (star j) = χ₂.colour j)
    (r : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    -cs.geometricRepresentation w0 ((Rphi χ₁)^[r] a) =
      (Rphi χ₂)^[r] (-cs.geometricRepresentation w0 a) := by
  have hcol_flip : ∀ j : B, (flipBicolouring χ₁).colour (star j) = (flipBicolouring χ₂).colour j := by
    intro j; simp [flipBicolouring, hcol j]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hmem : (Rphi χ₁)^[r] a ∈ aPos cs := Rphi_iter_mem_aPos χ₁ r ha
    have hmem2 : -cs.geometricRepresentation w0 ((Rphi χ₁)^[r] a) ∈ aPos cs :=
      negW0_mem_aPos w0 star hstar_inv hstar hmem
    rw [Rphi_eq_sigma χ₁ hmem, ← ih, Rphi_eq_sigma χ₂ hmem2]
    rw [negW0_sigmaMinus w0 hw0_sq star hstar_inv hstar (flipBicolouring χ₁) (flipBicolouring χ₂) hcol_flip,
      negW0_sigmaMinus w0 hw0_sq star hstar_inv hstar χ₁ χ₂ hcol]

lemma orbit_step_pos_even (Q : CoxFactor) (m0 q : ℕ) (w0 : Q.G) (star : Q.B → Q.B)
    (hm0_ge3 : 3 ≤ m0) (hq_eq : m0 = 2 * q)
    (hw0_eq : w0 = (Q.chi.prod true * Q.chi.prod false) ^ q)
    (hstar : ∀ i : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (hc1 : ∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
      Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot i) ∈ positiveRoots Q.cs)
    (hc2 : ∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
      Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs)
    (hcol : ∀ i : Q.B, Q.chi.colour (star i) = Q.chi.colour i)
    (i : Q.B) :
    (∀ r : ℕ, 0 < r → r < q + 1 → (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs) ∧
    (Rphi Q.chi)^[q + 1] (-simpleRoot i) = -simpleRoot (star i) := by
  have hq_ge2 : 2 ≤ q := by omega
  let c : Q.G := Q.chi.prod true * Q.chi.prod false
  let splus : Q.G := Q.chi.prod true
  let sminus : Q.G := Q.chi.prod false
  by_cases hi : Q.chi.colour i = true
  · have horb : ∀ r : ℕ, 1 ≤ r → r ≤ q →
        (Rphi Q.chi)^[r] (-simpleRoot i) = Q.cs.geometricRepresentation (c ^ (r - 1)) (simpleRoot i) ∧
        (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs := by
      intro r hr1 hrq
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h1 : Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
            have ha : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨i, rfl⟩)
            rw [Rphi_eq_sigma Q.chi ha, sigmaMinus_neg_simpleRoot_of_true Q.chi hi]
            unfold sigmaMinus
            split_ifs with h1
            · exfalso
              rcases h1 with ⟨j, hj, heq⟩
              have hij := neg_simpleRoot_inj heq
              rw [← hij] at hj
              have hfl : Q.chi.colour i = false := by simpa [flipBicolouring] using hj
              rw [hi] at hfl; simp at hfl
            · rw [flipBicolouring_prod, Bool.not_false, map_neg,
                bicolouring_prod_neg_simpleRoot_self Q.chi hi, neg_neg]
          rw [Function.iterate_one, h1]
          refine ⟨by simp, by simpa using hc1 i hi 0 (by omega)⟩
        · obtain ⟨ih_eq, ih_pos⟩ := ih (by omega) (by omega)
          have hnext_pos : Q.cs.geometricRepresentation (c ^ r) (simpleRoot i) ∈ positiveRoots Q.cs :=
            hc1 i hi r (by omega)
          have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (r - 1)) (simpleRoot i)) =
              Q.cs.geometricRepresentation (c ^ r) (simpleRoot i) := by
            rw [← Module.End.mul_apply, ← map_mul, ← pow_succ']
            have hidx : r - 1 + 1 = r := by omega
            rw [hidx]
          rw [Function.iterate_succ_apply',
            Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact hnext_pos), ih_eq, hstep]
          exact ⟨by simp, hnext_pos⟩
    refine ⟨fun r hr1 hr2 => (horb r hr1 (by omega)).2, ?_⟩
    have hq_mem := (horb q (by omega) le_rfl)
    rw [Function.iterate_succ_apply', hq_mem.1]
    have hsm : Q.cs.geometricRepresentation (sminus * c ^ (q - 1)) (simpleRoot i) =
        simpleRoot (star i) := by
      have h1 : Q.cs.geometricRepresentation (splus * (sminus * c ^ (q - 1))) (simpleRoot i) =
          -simpleRoot (star i) := by
        have hmul : splus * (sminus * c ^ (q - 1)) = w0 := by
          rw [hw0_eq, ← mul_assoc]
          change c * c ^ (q - 1) = c ^ q
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hmul, hstar i]
      have h2 := congrArg (Q.cs.geometricRepresentation splus) h1
      rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, bicolouring_prod_sq Q.chi true, one_mul,
        map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi ((hcol i).trans hi), neg_neg] at h2
      exact h2
    have ha_q : Q.cs.geometricRepresentation (c ^ (q - 1)) (simpleRoot i) ∈ aPos Q.cs :=
      (aPos_mem_iff _).mpr (Or.inl (hq_mem.1 ▸ hq_mem.2))
    rw [Rphi_eq_sigma Q.chi ha_q, sigmaMinus_of_pos Q.chi (hq_mem.1 ▸ hq_mem.2)]
    have hsm' : Q.cs.geometricRepresentation sminus (Q.cs.geometricRepresentation (c ^ (q - 1)) (simpleRoot i)) =
        simpleRoot (star i) := by
      rw [← Module.End.mul_apply, ← map_mul]; exact hsm
    rw [hsm', sigmaMinus_of_pos (flipBicolouring Q.chi) (simpleRoot_mem_positiveRoots Q.cs (star i)),
      flipBicolouring_prod, Bool.not_false]
    exact bicolouring_prod_neg_simpleRoot_self Q.chi ((hcol i).trans hi)
  · have hif : Q.chi.colour i = false := Bool.eq_false_of_not_eq_true hi
    have horb : ∀ r : ℕ, 1 ≤ r → r ≤ q - 1 →
        (Rphi Q.chi)^[r] (-simpleRoot i) = Q.cs.geometricRepresentation (c ^ (r - 1) * splus) (simpleRoot i) ∧
        (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs := by
      intro r hr1 hrq
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h1 : Rphi Q.chi (-simpleRoot i) = Q.cs.geometricRepresentation splus (simpleRoot i) := by
            have ha : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨i, rfl⟩)
            rw [Rphi_eq_sigma Q.chi ha]
            have hsm : sigmaMinus Q.chi (-simpleRoot i) = simpleRoot i := by
              unfold sigmaMinus
              split_ifs with h1
              · exfalso
                rcases h1 with ⟨j, hj, heq⟩
                have hij := neg_simpleRoot_inj heq
                rw [← hij] at hj
                rw [hj] at hif; simp at hif
              · rw [map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi hif, neg_neg]
            rw [hsm, sigmaMinus_of_pos (flipBicolouring Q.chi) (simpleRoot_mem_positiveRoots Q.cs i),
              flipBicolouring_prod, Bool.not_false]
          rw [Function.iterate_one, h1]
          refine ⟨by simp, by simpa using hc2 i hif 0 (by omega)⟩
        · obtain ⟨ih_eq, ih_pos⟩ := ih (by omega) (by omega)
          have hnext_pos : Q.cs.geometricRepresentation (c ^ r * splus) (simpleRoot i) ∈ positiveRoots Q.cs :=
            hc2 i hif r (by omega)
          have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (r - 1) * splus) (simpleRoot i)) =
              Q.cs.geometricRepresentation (c ^ r * splus) (simpleRoot i) := by
            rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← pow_succ']
            have hidx : r - 1 + 1 = r := by omega
            rw [hidx]
          rw [Function.iterate_succ_apply',
            Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact hnext_pos), ih_eq, hstep]
          exact ⟨by simp, hnext_pos⟩
    have hq_star : Q.cs.geometricRepresentation (c ^ (q - 1) * splus) (simpleRoot i) = simpleRoot (star i) := by
      have h1 : Q.cs.geometricRepresentation ((c ^ (q - 1) * splus) * sminus) (-simpleRoot i) =
          simpleRoot (star i) := by
        have hmul : (c ^ (q - 1) * splus) * sminus = w0 := by
          rw [hw0_eq, mul_assoc]
          change c ^ (q - 1) * c = c ^ q
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hmul, map_neg, hstar i, neg_neg]
      rw [map_mul, Module.End.mul_apply, map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi hif, neg_neg] at h1
      exact h1
    have hq_eq_R : (Rphi Q.chi)^[q] (-simpleRoot i) = simpleRoot (star i) := by
      obtain ⟨ih_eq, ih_pos⟩ := horb (q - 1) (by omega) le_rfl
      have hq12 : q - 1 - 1 = q - 2 := by omega
      rw [hq12] at ih_eq
      have hidx : q - 1 + 1 = q := by omega
      have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (q - 2) * splus) (simpleRoot i)) =
          simpleRoot (star i) := by
        rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← pow_succ']
        have hidx2 : q - 2 + 1 = q - 1 := by omega
        rw [hidx2]
        exact hq_star
      rw [← hidx, Function.iterate_succ_apply',
        Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact simpleRoot_mem_positiveRoots Q.cs (star i)),
        ih_eq, hstep]
    refine ⟨fun r hr1 hr2 => ?_, ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr2) with hrlt | rfl
      · exact (horb r hr1 (by omega)).2
      · rw [hq_eq_R]
        exact simpleRoot_mem_positiveRoots Q.cs (star i)
    · rw [Function.iterate_succ_apply', hq_eq_R]
      have ha_star : (simpleRoot (star i) : Q.B →₀ ℝ) ∈ aPos Q.cs :=
        (aPos_mem_iff _).mpr (Or.inl (simpleRoot_mem_positiveRoots Q.cs (star i)))
      rw [Rphi_eq_sigma Q.chi ha_star, sigmaMinus_of_pos Q.chi (simpleRoot_mem_positiveRoots Q.cs (star i)),
        bicolouring_prod_neg_simpleRoot_self Q.chi ((hcol i).trans hif)]
      refine sigmaMinus_neg_simpleRoot_of_true (flipBicolouring Q.chi) ?_
      simp [flipBicolouring, (hcol i).trans hif]

lemma orbit_step_pos_odd (Q : CoxFactor) (m0 q : ℕ) (w0 : Q.G) (star : Q.B → Q.B)
    (hm0_ge3 : 3 ≤ m0) (hq_eq : m0 = 2 * q + 1)
    (hw0_eq1 : w0 = Q.chi.prod false * (Q.chi.prod true * Q.chi.prod false) ^ q)
    (hw0_eq2 : w0 = (Q.chi.prod true * Q.chi.prod false) ^ q * Q.chi.prod true)
    (hstar : ∀ i : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (hc1 : ∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
      Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot i) ∈ positiveRoots Q.cs)
    (hc2 : ∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
      Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs)
    (hcol : ∀ i : Q.B, Q.chi.colour (star i) = !(Q.chi.colour i))
    (i : Q.B) :
    let k0 := if Q.chi.colour i = true then q + 2 else q + 1
    (∀ r : ℕ, 0 < r → r < k0 → (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs) ∧
    (Rphi Q.chi)^[k0] (-simpleRoot i) = -simpleRoot (star i) ∧
    sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] (-simpleRoot i)) = -simpleRoot (star i) := by
  have hq_ge1 : 1 ≤ q := by omega
  let c : Q.G := Q.chi.prod true * Q.chi.prod false
  let splus : Q.G := Q.chi.prod true
  let sminus : Q.G := Q.chi.prod false
  by_cases hi : Q.chi.colour i = true
  · have horb : ∀ r : ℕ, 1 ≤ r → r ≤ q + 1 →
        (Rphi Q.chi)^[r] (-simpleRoot i) = Q.cs.geometricRepresentation (c ^ (r - 1)) (simpleRoot i) ∧
        (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs := by
      intro r hr1 hrq
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h1 : Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
            have ha : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨i, rfl⟩)
            rw [Rphi_eq_sigma Q.chi ha, sigmaMinus_neg_simpleRoot_of_true Q.chi hi]
            unfold sigmaMinus
            split_ifs with h1
            · exfalso
              rcases h1 with ⟨j, hj, heq⟩
              have hij := neg_simpleRoot_inj heq
              rw [← hij] at hj
              have hfl : Q.chi.colour i = false := by simpa [flipBicolouring] using hj
              rw [hi] at hfl; simp at hfl
            · rw [flipBicolouring_prod, Bool.not_false, map_neg,
                bicolouring_prod_neg_simpleRoot_self Q.chi hi, neg_neg]
          rw [Function.iterate_one, h1]
          exact ⟨by simp, by simpa using hc1 i hi 0 (by omega)⟩
        · obtain ⟨ih_eq, ih_pos⟩ := ih (by omega) (by omega)
          have hnext_pos : Q.cs.geometricRepresentation (c ^ r) (simpleRoot i) ∈ positiveRoots Q.cs :=
            hc1 i hi r (by omega)
          have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (r - 1)) (simpleRoot i)) =
              Q.cs.geometricRepresentation (c ^ r) (simpleRoot i) := by
            rw [← Module.End.mul_apply, ← map_mul, ← pow_succ']
            have hidx : r - 1 + 1 = r := by omega
            rw [hidx]
          rw [Function.iterate_succ_apply',
            Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact hnext_pos), ih_eq, hstep]
          exact ⟨by simp, hnext_pos⟩
    have hsm_q1 : sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] (-simpleRoot i)) = -simpleRoot (star i) := by
      obtain ⟨hq1_eq, hq1_pos⟩ := horb (q + 1) (by omega) le_rfl
      rw [hq1_eq, sigmaMinus_of_pos Q.chi (hq1_eq ▸ hq1_pos)]
      simp only [Nat.add_sub_cancel]
      rw [← Module.End.mul_apply, ← map_mul]
      change Q.cs.geometricRepresentation (sminus * c ^ q) (simpleRoot i) = -simpleRoot (star i)
      rw [← hw0_eq1, hstar i]
    have hR_q2 : (Rphi Q.chi)^[q + 2] (-simpleRoot i) = -simpleRoot (star i) := by
      have ha_q1 : (Rphi Q.chi)^[q + 1] (-simpleRoot i) ∈ aPos Q.cs :=
        (aPos_mem_iff _).mpr (Or.inl (horb (q + 1) (by omega) le_rfl).2)
      rw [show q + 2 = (q + 1) + 1 from rfl, Function.iterate_succ_apply',
        Rphi_eq_sigma Q.chi ha_q1, hsm_q1]
      refine sigmaMinus_neg_simpleRoot_of_true (flipBicolouring Q.chi) ?_
      simp [flipBicolouring, hcol i, hi]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h => absurd hi h)]
    exact ⟨fun r hr1 hr2 => (horb r hr1 (by omega)).2, hR_q2, hsm_q1⟩
  · have hif : Q.chi.colour i = false := Bool.eq_false_of_not_eq_true hi
    have horb : ∀ r : ℕ, 1 ≤ r → r ≤ q →
        (Rphi Q.chi)^[r] (-simpleRoot i) = Q.cs.geometricRepresentation (c ^ (r - 1) * splus) (simpleRoot i) ∧
        (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs := by
      intro r hr1 hrq
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h1 : Rphi Q.chi (-simpleRoot i) = Q.cs.geometricRepresentation splus (simpleRoot i) := by
            have ha : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨i, rfl⟩)
            rw [Rphi_eq_sigma Q.chi ha]
            have hsm : sigmaMinus Q.chi (-simpleRoot i) = simpleRoot i := by
              unfold sigmaMinus
              split_ifs with h1
              · exfalso
                rcases h1 with ⟨j, hj, heq⟩
                have hij := neg_simpleRoot_inj heq
                rw [← hij] at hj
                rw [hj] at hif; simp at hif
              · rw [map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi hif, neg_neg]
            rw [hsm, sigmaMinus_of_pos (flipBicolouring Q.chi) (simpleRoot_mem_positiveRoots Q.cs i),
              flipBicolouring_prod, Bool.not_false]
          rw [Function.iterate_one, h1]
          refine ⟨by simp, by simpa using hc2 i hif 0 (by omega)⟩
        · obtain ⟨ih_eq, ih_pos⟩ := ih (by omega) (by omega)
          have hnext_pos : Q.cs.geometricRepresentation (c ^ r * splus) (simpleRoot i) ∈ positiveRoots Q.cs :=
            hc2 i hif r (by omega)
          have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (r - 1) * splus) (simpleRoot i)) =
              Q.cs.geometricRepresentation (c ^ r * splus) (simpleRoot i) := by
            rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← pow_succ']
            have hidx : r - 1 + 1 = r := by omega
            rw [hidx]
          rw [Function.iterate_succ_apply',
            Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact hnext_pos), ih_eq, hstep]
          exact ⟨by simp, hnext_pos⟩
    have hq1_eq_R : (Rphi Q.chi)^[q + 1] (-simpleRoot i) = -simpleRoot (star i) := by
      obtain ⟨hq_eq_val, hq_pos⟩ := horb q (by omega) le_rfl
      have hstar_true : Q.chi.colour (star i) = true := by rw [hcol i, hif]; rfl
      have hsm : Q.cs.geometricRepresentation (sminus * (c ^ (q - 1) * splus)) (simpleRoot i) =
          simpleRoot (star i) := by
        have h1 : Q.cs.geometricRepresentation (splus * (sminus * (c ^ (q - 1) * splus))) (simpleRoot i) =
            -simpleRoot (star i) := by
          have hmul : splus * (sminus * (c ^ (q - 1) * splus)) = w0 := by
            rw [hw0_eq2, ← mul_assoc, ← mul_assoc]
            change (c * c ^ (q - 1)) * splus = c ^ q * splus
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hmul, hstar i]
        have h2 := congrArg (Q.cs.geometricRepresentation splus) h1
        rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, bicolouring_prod_sq Q.chi true, one_mul,
          map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi hstar_true, neg_neg] at h2
        exact h2
      have ha_q : Q.cs.geometricRepresentation (c ^ (q - 1) * splus) (simpleRoot i) ∈ aPos Q.cs :=
        (aPos_mem_iff _).mpr (Or.inl (hq_eq_val ▸ hq_pos))
      rw [Function.iterate_succ_apply', hq_eq_val, Rphi_eq_sigma Q.chi ha_q,
        sigmaMinus_of_pos Q.chi (hq_eq_val ▸ hq_pos)]
      have hsm' : Q.cs.geometricRepresentation sminus
          (Q.cs.geometricRepresentation (c ^ (q - 1) * splus) (simpleRoot i)) = simpleRoot (star i) := by
        rw [← Module.End.mul_apply, ← map_mul]; exact hsm
      rw [hsm', sigmaMinus_of_pos (flipBicolouring Q.chi) (simpleRoot_mem_positiveRoots Q.cs (star i)),
        flipBicolouring_prod, Bool.not_false]
      exact bicolouring_prod_neg_simpleRoot_self Q.chi hstar_true
    have hsm_q1 : sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] (-simpleRoot i)) = -simpleRoot (star i) := by
      rw [hq1_eq_R]
      exact sigmaMinus_neg_simpleRoot_of_true Q.chi (by rw [hcol i, hif]; rfl)
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    exact ⟨fun r hr1 hr2 => (horb r hr1 (by omega)).2, hq1_eq_R, hsm_q1⟩

lemma compat_neg_simpleRoot (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    {i : Q.B} {b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs) (hc : Compat Q.chi (-simpleRoot i) b) :
    b i = 0 := by
  obtain ⟨m0, w0, star, hm0_ge3, _, hw0_sq, hstar_inv, hstar, hc1, hc2, hpar⟩ :=
    coxeterPlane_data Q hcard
  have hw0_inv : ∀ y : Q.B →₀ ℝ,
      -Q.cs.geometricRepresentation w0 (-Q.cs.geometricRepresentation w0 y) = y := by
    intro y
    rw [map_neg, neg_neg, ← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply]
  have hstep_data : ∀ (j : Q.B) (y : Q.B →₀ ℝ), y ∈ aPos Q.cs →
      ∃ k0 : ℕ, 1 ≤ k0 ∧
        (∀ r : ℕ, 0 < r → r < k0 → (Rphi Q.chi)^[r] (-simpleRoot j) ∈ positiveRoots Q.cs) ∧
        (Rphi Q.chi)^[k0] (-simpleRoot j) = -simpleRoot (star j) ∧
        ((Rphi Q.chi)^[k0] y) (star j) = y j := by
    intro j y hy
    obtain ⟨m, l, hm_eq⟩ := exists_iter_neg_simpleRoot Q hcard hy
    obtain ⟨P, hP_pos, _, hPy⟩ := Rphi_periodic Q.chi hy hy
    have hPm : ∃ t : ℕ, m ≤ t * P := ⟨m, Nat.le_mul_of_pos_right m hP_pos⟩
    obtain ⟨t, ht⟩ := hPm
    let r : ℕ := t * P - m
    have hy_orb : y = (Rphi Q.chi)^[r] (-simpleRoot l) := by
      have hpow : (Rphi Q.chi)^[t * P] y = y := by
        clear ht r
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply, hPy, ih]
      have hadd : r + m = t * P := Nat.sub_add_cancel ht
      calc y = (Rphi Q.chi)^[t * P] y := hpow.symm
        _ = (Rphi Q.chi)^[r + m] y := by rw [hadd]
        _ = (Rphi Q.chi)^[r] ((Rphi Q.chi)^[m] y) := Function.iterate_add_apply (Rphi Q.chi) r m y
        _ = (Rphi Q.chi)^[r] (-simpleRoot l) := by rw [hm_eq]
    have hl_aPos : (-simpleRoot l : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨l, rfl⟩)
    rcases hpar with ⟨_, q, hq_eq, hw0_eq, hcol⟩ | ⟨_, q, hq_eq, hw0_eq1, hw0_eq2, hcol⟩
    · have hj_orb := orbit_step_pos_even Q m0 q w0 star hm0_ge3 hq_eq hw0_eq hstar hc1 hc2 hcol j
      have hl_orb := orbit_step_pos_even Q m0 q w0 star hm0_ge3 hq_eq hw0_eq hstar hc1 hc2 hcol l
      refine ⟨q + 1, by omega, hj_orb.1, hj_orb.2, ?_⟩
      have hcomm : (Rphi Q.chi)^[q + 1] y = -Q.cs.geometricRepresentation w0 y := by
        calc (Rphi Q.chi)^[q + 1] y
            = (Rphi Q.chi)^[q + 1] ((Rphi Q.chi)^[r] (-simpleRoot l)) := by rw [hy_orb]
          _ = (Rphi Q.chi)^[r] ((Rphi Q.chi)^[q + 1] (-simpleRoot l)) := by
              rw [← Function.iterate_add_apply, Nat.add_comm (q + 1) r, Function.iterate_add_apply]
          _ = (Rphi Q.chi)^[r] (-simpleRoot (star l)) := by rw [hl_orb.2]
          _ = (Rphi Q.chi)^[r] (-Q.cs.geometricRepresentation w0 (-simpleRoot l)) := by
              rw [map_neg, neg_neg, hstar l]
          _ = -Q.cs.geometricRepresentation w0 ((Rphi Q.chi)^[r] (-simpleRoot l)) :=
              (negW0_Rphi_iter w0 hw0_sq star hstar_inv hstar Q.chi Q.chi hcol r hl_aPos).symm
          _ = -Q.cs.geometricRepresentation w0 y := by rw [← hy_orb]
      rw [hcomm]
      exact negW0_coord w0 star hstar_inv hstar y j
    · have hj_orb := orbit_step_pos_odd Q m0 q w0 star hm0_ge3 hq_eq hw0_eq1 hw0_eq2 hstar hc1 hc2 hcol j
      have hl_orb := orbit_step_pos_odd Q m0 q w0 star hm0_ge3 hq_eq hw0_eq1 hw0_eq2 hstar hc1 hc2 hcol l
      dsimp only at hj_orb hl_orb
      have hcomm_sm : sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] y) = -Q.cs.geometricRepresentation w0 y := by
        have hcol' : ∀ z : Q.B, Q.chi.colour (star z) = (flipBicolouring Q.chi).colour z := by
          intro z; simp [flipBicolouring, hcol z]
        calc sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] y)
            = sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] ((Rphi Q.chi)^[r] (-simpleRoot l))) := by rw [hy_orb]
          _ = sigmaMinus Q.chi ((Rphi Q.chi)^[r] ((Rphi Q.chi)^[q + 1] (-simpleRoot l))) := by
              rw [← Function.iterate_add_apply, Nat.add_comm (q + 1) r, Function.iterate_add_apply]
          _ = (Rphi (flipBicolouring Q.chi))^[r] (sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] (-simpleRoot l))) :=
              (Rphi_flip_sigmaMinus Q.chi r (Rphi_iter_mem_aPos Q.chi (q + 1) hl_aPos)).symm
          _ = (Rphi (flipBicolouring Q.chi))^[r] (-simpleRoot (star l)) := by rw [hl_orb.2.2]
          _ = (Rphi (flipBicolouring Q.chi))^[r] (-Q.cs.geometricRepresentation w0 (-simpleRoot l)) := by
              rw [map_neg, neg_neg, hstar l]
          _ = -Q.cs.geometricRepresentation w0 ((Rphi Q.chi)^[r] (-simpleRoot l)) :=
              (negW0_Rphi_iter w0 hw0_sq star hstar_inv hstar Q.chi (flipBicolouring Q.chi) hcol' r hl_aPos).symm
          _ = -Q.cs.geometricRepresentation w0 y := by rw [← hy_orb]
      by_cases hjc : Q.chi.colour j = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hjc h)] at hj_orb
        refine ⟨q + 2, by omega, hj_orb.1, hj_orb.2.1, ?_⟩
        have hq2 : (Rphi Q.chi)^[q + 2] y =
            sigmaMinus (flipBicolouring Q.chi) (-Q.cs.geometricRepresentation w0 y) := by
          have ha_q1 : (Rphi Q.chi)^[q + 1] y ∈ aPos Q.cs := Rphi_iter_mem_aPos Q.chi (q + 1) hy
          rw [show q + 2 = (q + 1) + 1 from rfl, Function.iterate_succ_apply',
            Rphi_eq_sigma Q.chi ha_q1, hcomm_sm]
        have hflip_star : (flipBicolouring Q.chi).colour (star j) = true := by
          simp [flipBicolouring, hcol j, hjc]
        rw [hq2, sigmaMinus_coord_of_colour_true (flipBicolouring Q.chi) hflip_star]
        exact negW0_coord w0 star hstar_inv hstar y j
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hjc)] at hj_orb
        refine ⟨q + 1, by omega, hj_orb.1, hj_orb.2.1, ?_⟩
        have hjf : Q.chi.colour j = false := Bool.eq_false_of_not_eq_true hjc
        have hstar_true : Q.chi.colour (star j) = true := by rw [hcol j, hjf]; rfl
        have hcoord : ((Rphi Q.chi)^[q + 1] y) (star j) =
            (sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] y)) (star j) :=
          (sigmaMinus_coord_of_colour_true Q.chi hstar_true _).symm
        rw [hcoord, hcomm_sm]
        exact negW0_coord w0 star hstar_inv hstar y j
  obtain ⟨k, l, hka, hkb⟩ := hc
  revert i b
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i b hb hka hkb
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Function.iterate_zero_apply] at hka hkb
      have hil := neg_simpleRoot_inj hka
      rw [hil]
      exact hkb
    · obtain ⟨k0, hk0_pos, hk0_lt, hk0_end, hk0_coord⟩ := hstep_data i b hb
      have hk0_le : k0 ≤ k := by
        by_contra hlt
        push Not at hlt
        have hpos := hk0_lt k hk_pos hlt
        rw [hka] at hpos
        exact neg_simpleRoot_notMem_positiveRoots Q.cs l hpos
      have hk'_lt : k - k0 < k := Nat.sub_lt hk_pos hk0_pos
      have hadd : (k - k0) + k0 = k := Nat.sub_add_cancel hk0_le
      have hka' : (Rphi Q.chi)^[k - k0] (-simpleRoot (star i)) = -simpleRoot l := by
        rw [← hk0_end, ← Function.iterate_add_apply, hadd]
        exact hka
      have hb' : (Rphi Q.chi)^[k0] b ∈ aPos Q.cs := Rphi_iter_mem_aPos Q.chi k0 hb
      have hkb' : ((Rphi Q.chi)^[k - k0] ((Rphi Q.chi)^[k0] b)) l = 0 := by
        rw [← Function.iterate_add_apply, hadd]
        exact hkb
      have hres := ih (k - k0) hk'_lt hb' hka' hkb'
      rw [← hk0_coord, hres]

/-! ### Stage 2: Piecewise-linear transport `tMinus` / `tRphi` & disjoint interiors (`cone_inter_eq`) -/

def flipCoxFactor (Q : CoxFactor) : CoxFactor where
  B := Q.B
  M := Q.M
  G := Q.G
  cs := Q.cs
  chi := flipBicolouring Q.chi
  irr := Q.irr

def isPosCone {B : Type*} (D : Finset (B →₀ ℝ)) (u : B →₀ ℝ) : Prop :=
  ∃ c : (B →₀ ℝ) → ℝ, (∀ a ∈ D, 0 < c a) ∧ u = ∑ a ∈ D, c a • a

noncomputable def tMinus {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (u : B →₀ ℝ) : B →₀ ℝ :=
  cs.geometricRepresentation (χ.prod false) u +
    ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = true),
      max 0 (-u i) • (-simpleRoot i - cs.geometricRepresentation (χ.prod false) (-simpleRoot i))

noncomputable def tRphi {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (u : B →₀ ℝ) : B →₀ ℝ :=
  tMinus (flipBicolouring χ) (tMinus χ u)

lemma gammaC_mem_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (D : Finset (B →₀ ℝ)) :
    D ∈ gammaC χ ↔ D ⊆ aPos cs ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Compat χ a b := by
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

lemma clusters_mem_iff (Q : CoxFactor) (D : Finset (Q.B →₀ ℝ)) :
    D ∈ clusters Q ↔ D ∈ gammaC Q.chi ∧ D.card = Fintype.card Q.B := by
  simp only [clusters, Finset.mem_filter]

lemma sigmaMinus_gammaC {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ) :
    D.image (sigmaMinus χ) ∈ gammaC (flipBicolouring χ) := by
  rw [gammaC_mem_iff] at hD ⊢
  refine ⟨fun a' ha' => ?_, fun a' ha' b' hb' hab => ?_⟩
  · obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp ha'
    exact sigmaMinus_mem_aPos χ (hD.1 haD)
  · obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp hb'
    have hne : a ≠ b := fun h => hab (h ▸ rfl)
    exact compat_sigmaMinus χ (hD.1 haD) (hD.1 hbD) (hD.2 a haD b hbD hne)

lemma Rphi_clusters (Q : CoxFactor) {D : Finset (Q.B →₀ ℝ)} (hD : D ∈ clusters Q) :
    D.image (Rphi Q.chi) ∈ clusters Q := by
  rw [clusters_mem_iff] at hD ⊢
  have hD_sub : D ⊆ aPos Q.cs := ((gammaC_mem_iff Q.chi D).mp hD.1).1
  have h1 : D.image (sigmaMinus Q.chi) ∈ gammaC (flipBicolouring Q.chi) :=
    sigmaMinus_gammaC Q.chi hD.1
  have h2 : (D.image (sigmaMinus Q.chi)).image (sigmaMinus (flipBicolouring Q.chi)) ∈
      gammaC (flipBicolouring (flipBicolouring Q.chi)) :=
    sigmaMinus_gammaC (flipBicolouring Q.chi) h1
  have himg : D.image (Rphi Q.chi) =
      (D.image (sigmaMinus Q.chi)).image (sigmaMinus (flipBicolouring Q.chi)) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun a ha => Rphi_eq_sigma Q.chi (hD_sub ha)
  rw [sigmaMinus_eq_flip, ← himg] at h2
  refine ⟨h2, ?_⟩
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => Rphi_injOn_aPos Q.chi (hD_sub ha) (hD_sub hb) hab)]
  exact hD.2

lemma tMinus_preserves_cone (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    {D : Finset (Q.B →₀ ℝ)} (hD : D ∈ gammaC Q.chi) {u : Q.B →₀ ℝ} (hu : isPosCone D u) :
    isPosCone (D.image (sigmaMinus Q.chi)) (tMinus Q.chi u) := by
  obtain ⟨hD_sub, hD_compat⟩ := (gammaC_mem_iff Q.chi D).mp hD
  obtain ⟨c, hc_pos, hu_eq⟩ := hu
  refine ⟨fun a' => c (sigmaMinus Q.chi a'), fun a' ha' => ?_, ?_⟩
  · obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp ha'
    dsimp only
    rw [sigmaMinus_involutive Q.chi (hD_sub haD)]
    exact hc_pos a haD
  · have hinj : Set.InjOn (sigmaMinus Q.chi) ↑D := by
      intro a ha b hb hab
      have h1 := congrArg (sigmaMinus Q.chi) hab
      rwa [sigmaMinus_involutive Q.chi (hD_sub ha), sigmaMinus_involutive Q.chi (hD_sub hb)] at h1
    have hsum1 : ∑ a' ∈ D.image (sigmaMinus Q.chi), c (sigmaMinus Q.chi a') • a' =
        ∑ a ∈ D, c a • sigmaMinus Q.chi a := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [sigmaMinus_involutive Q.chi (hD_sub ha)]
    rw [hsum1]
    let sminus := Q.cs.geometricRepresentation (Q.chi.prod false)
    let g : Q.B → (Q.B →₀ ℝ) := fun i => -simpleRoot i - sminus (-simpleRoot i)
    have hsm_decomp : ∀ a ∈ aPos Q.cs, sigmaMinus Q.chi a =
        sminus a + ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
          (if a = -simpleRoot i then (1 : ℝ) else 0) • g i := by
      intro a _
      unfold sigmaMinus
      split_ifs with h1
      · obtain ⟨i0, hi0, rfl⟩ := h1
        have hsum_i : ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
            (if (-simpleRoot i0 : Q.B →₀ ℝ) = -simpleRoot i then (1 : ℝ) else 0) • g i = g i0 := by
          rw [Finset.sum_eq_single i0]
          · simp
          · intro i _ hii0
            have hne : (-simpleRoot i0 : Q.B →₀ ℝ) ≠ -simpleRoot i :=
              fun h => hii0 (neg_simpleRoot_inj h).symm
            simp [hne]
          · intro hi0_not; exfalso; exact hi0_not (by simp [hi0])
        rw [hsum_i]
        dsimp [g, sminus]
        abel
      · have hsum_0 : ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
            (if a = -simpleRoot i then (1 : ℝ) else 0) • g i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne : a ≠ -simpleRoot i := fun heq => h1 ⟨i, hi, heq⟩
          simp [hne]
        rw [hsum_0, add_zero]
    have hsum_eq : ∑ a ∈ D, c a • sigmaMinus Q.chi a =
        sminus u + ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
          (∑ a ∈ D, if a = -simpleRoot i then c a else 0) • g i := by
      calc ∑ a ∈ D, c a • sigmaMinus Q.chi a
          = ∑ a ∈ D, (c a • sminus a +
              ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
                (if a = -simpleRoot i then c a else 0) • g i) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hsm_decomp a (hD_sub ha), smul_add, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
        _ = (∑ a ∈ D, c a • sminus a) +
              ∑ a ∈ D, ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
                (if a = -simpleRoot i then c a else 0) • g i := Finset.sum_add_distrib
        _ = sminus (∑ a ∈ D, c a • a) +
              ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
                ∑ a ∈ D, (if a = -simpleRoot i then c a else 0) • g i := by
            rw [map_sum]
            simp only [map_smul]
            rw [Finset.sum_comm]
        _ = sminus u + ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
              (∑ a ∈ D, if a = -simpleRoot i then c a else 0) • g i := by
            rw [← hu_eq]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_smul]
    rw [hsum_eq]
    dsimp [tMinus]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    by_cases himem : -simpleRoot i ∈ D
    · have hsum_c : ∑ a ∈ D, (if a = -simpleRoot i then c a else 0) = c (-simpleRoot i) := by
        rw [Finset.sum_eq_single (-simpleRoot i)]
        · simp
        · intro a _ hne; simp [hne]
        · intro hno; exact absurd himem hno
      have hui : u i = -c (-simpleRoot i) := by
        rw [hu_eq, finsupp_sum_apply_fsu, Finset.sum_eq_single (-simpleRoot i)]
        · simp [simpleRoot_apply]
        · intro a ha hne
          have hac : a i = 0 :=
            compat_neg_simpleRoot Q hcard (hD_sub ha) (hD_compat (-simpleRoot i) himem a ha hne.symm)
          simp [hac]
        · intro hno; exact absurd himem hno
      rw [hsum_c, hui, neg_neg, max_eq_right (hc_pos (-simpleRoot i) himem).le]
    · have hsum_0 : ∑ a ∈ D, (if a = -simpleRoot i then c a else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne : a ≠ -simpleRoot i := fun h => himem (h ▸ ha)
        simp [hne]
      have hui_nn : 0 ≤ u i := by
        rw [hu_eq, finsupp_sum_apply_fsu]
        refine Finset.sum_nonneg fun a ha => ?_
        refine mul_nonneg (hc_pos a ha).le ?_
        rcases (aPos_mem_iff a).mp (hD_sub ha) with hpos | ⟨j, rfl⟩
        · exact (positiveRoots_mem_iff a).mp hpos |>.2 i
        · have hji : j ≠ i := fun h => himem (h ▸ ha)
          simp [simpleRoot_apply, hji]
      rw [hsum_0, max_eq_left (by linarith)]

lemma tRphi_iter_preserves_cone (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    {D : Finset (Q.B →₀ ℝ)} (hD : D ∈ clusters Q) {u : Q.B →₀ ℝ} (hu : isPosCone D u)
    (k : ℕ) :
    D.image (Rphi Q.chi)^[k] ∈ clusters Q ∧
    isPosCone (D.image (Rphi Q.chi)^[k]) ((tRphi Q.chi)^[k] u) := by
  induction k with
  | zero =>
    have himg : D.image (Rphi Q.chi)^[0] = D := by
      ext x; simp
    rw [himg, Function.iterate_zero_apply]
    exact ⟨hD, hu⟩
  | succ k ih =>
    obtain ⟨ih_cl, ih_cone⟩ := ih
    have hcard_flip : 2 ≤ Fintype.card (flipCoxFactor Q).B := hcard
    have ih_gamma : D.image (Rphi Q.chi)^[k] ∈ gammaC Q.chi := ((clusters_mem_iff Q _).mp ih_cl).1
    have hcone1 : isPosCone ((D.image (Rphi Q.chi)^[k]).image (sigmaMinus Q.chi))
        (tMinus Q.chi ((tRphi Q.chi)^[k] u)) :=
      tMinus_preserves_cone Q hcard ih_gamma ih_cone
    have hgamma1 : (D.image (Rphi Q.chi)^[k]).image (sigmaMinus Q.chi) ∈
        gammaC (flipCoxFactor Q).chi :=
      sigmaMinus_gammaC Q.chi ih_gamma
    have hcone2 := tMinus_preserves_cone (flipCoxFactor Q) hcard_flip hgamma1 hcone1
    have himg_k1 : D.image (Rphi Q.chi)^[k + 1] =
        ((D.image (Rphi Q.chi)^[k]).image (sigmaMinus Q.chi)).image (sigmaMinus (flipBicolouring Q.chi)) := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun a ha => ?_
      rw [Function.iterate_succ_apply']
      exact Rphi_eq_sigma Q.chi (Rphi_iter_mem_aPos Q.chi k
        (((gammaC_mem_iff Q.chi D).mp ((clusters_mem_iff Q D).mp hD).1).1 ha))
    have hcl_k1 : D.image (Rphi Q.chi)^[k + 1] ∈ clusters Q := by
      have himg_R : D.image (Rphi Q.chi)^[k + 1] = (D.image (Rphi Q.chi)^[k]).image (Rphi Q.chi) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun a _ => Function.iterate_succ_apply' (Rphi Q.chi) k a
      rw [himg_R]
      exact Rphi_clusters Q ih_cl
    refine ⟨hcl_k1, ?_⟩
    rw [himg_k1, Function.iterate_succ_apply']
    exact hcone2

lemma cone_inter_eq (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    (C C' : Finset (Q.B →₀ ℝ)) (hC : C ∈ clusters Q) (hC' : C' ∈ clusters Q)
    {u : Q.B →₀ ℝ} (huC : isPosCone C u) (huC' : isPosCone C' u) :
    C = C' := by
  have hsub : ∀ D₁ D₂ : Finset (Q.B →₀ ℝ), D₁ ∈ clusters Q → D₂ ∈ clusters Q →
      isPosCone D₁ u → isPosCone D₂ u → D₁ ⊆ D₂ := by
    intro D₁ D₂ hD1 hD2 hu1 hu2 a ha1
    have hD1_sub : D₁ ⊆ aPos Q.cs := ((gammaC_mem_iff Q.chi D₁).mp ((clusters_mem_iff Q D₁).mp hD1).1).1
    obtain ⟨k, i, hka⟩ := exists_iter_neg_simpleRoot Q hcard (hD1_sub ha1)
    obtain ⟨hE1_cl, hE1_cone⟩ := tRphi_iter_preserves_cone Q hcard hD1 hu1 k
    obtain ⟨hE2_cl, hE2_cone⟩ := tRphi_iter_preserves_cone Q hcard hD2 hu2 k
    let E₁ := D₁.image (Rphi Q.chi)^[k]
    let E₂ := D₂.image (Rphi Q.chi)^[k]
    let w := (tRphi Q.chi)^[k] u
    obtain ⟨hE1_sub, hE1_compat⟩ := (gammaC_mem_iff Q.chi E₁).mp ((clusters_mem_iff Q E₁).mp hE1_cl).1
    obtain ⟨hE2_sub, _⟩ := (gammaC_mem_iff Q.chi E₂).mp ((clusters_mem_iff Q E₂).mp hE2_cl).1
    have hneg_in_E1 : -simpleRoot i ∈ E₁ := Finset.mem_image.mpr ⟨a, ha1, hka⟩
    have hwi_neg : w i < 0 := by
      obtain ⟨c₁, hc₁_pos, hw_eq⟩ := hE1_cone
      have hwi_eq : w i = -c₁ (-simpleRoot i) := by
        dsimp [w]
        rw [hw_eq, finsupp_sum_apply_fsu, Finset.sum_eq_single (-simpleRoot i)]
        · simp [simpleRoot_apply]
        · intro x hx hne
          have hxc : x i = 0 :=
            compat_neg_simpleRoot Q hcard (hE1_sub hx)
              (hE1_compat (-simpleRoot i) hneg_in_E1 x hx hne.symm)
          simp [hxc]
        · intro hno; exact absurd hneg_in_E1 hno
      rw [hwi_eq]
      linarith [hc₁_pos (-simpleRoot i) hneg_in_E1]
    have hneg_in_E2 : -simpleRoot i ∈ E₂ := by
      obtain ⟨c₂, hc₂_pos, hw_eq⟩ := hE2_cone
      have hex_neg : ∃ x ∈ E₂, x i < 0 := by
        by_contra hall
        push Not at hall
        have hw_nn : 0 ≤ w i := by
          dsimp [w]
          rw [hw_eq, finsupp_sum_apply_fsu]
          exact Finset.sum_nonneg fun x hx => mul_nonneg (hc₂_pos x hx).le (hall x hx)
        linarith
      obtain ⟨x, hxE2, hxi⟩ := hex_neg
      rcases (aPos_mem_iff x).mp (hE2_sub hxE2) with hx_pos | ⟨j, rfl⟩
      · have h0 := (positiveRoots_mem_iff x).mp hx_pos |>.2 i
        linarith
      · have hji : j = i := by
          by_contra hne
          simp [simpleRoot_apply, hne] at hxi
        rw [hji] at hxE2
        exact hxE2
    obtain ⟨a', ha'2, hka'⟩ := Finset.mem_image.mp hneg_in_E2
    have hD2_sub : D₂ ⊆ aPos Q.cs := ((gammaC_mem_iff Q.chi D₂).mp ((clusters_mem_iff Q D₂).mp hD2).1).1
    have ha_eq : a' = a :=
      Rphi_iter_injOn_aPos Q.chi k (hD2_sub ha'2) (hD1_sub ha1) (hka'.trans hka.symm)
    exact ha_eq ▸ ha'2
  exact Finset.Subset.antisymm (hsub C C' hC hC' huC huC') (hsub C' C hC' hC huC' huC)

/-! ### Stage 1: Uniqueness of selected cluster (`sel_unique`) -/

lemma cluster_xv_span_top (Q : CoxFactor) (hcard_pos : 0 < Fintype.card Q.B)
    (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ clusters Q) :
    Submodule.span ℝ (xv Q.chi '' ↑C) = ⊤ := by
  obtain ⟨hC_gamma, hC_card⟩ := (clusters_mem_iff Q C).mp hC
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hC_card ▸ hcard_pos)
  have : Nonempty C := ⟨⟨a₀, ha₀⟩⟩
  have hLI : LinearIndependent ℝ (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) :=
    (F72.full_face_fix Q.cs Q.irr Q.chi C hC_gamma).1
  have hcard : Fintype.card C = Module.finrank ℝ (Q.B →₀ ℝ) := by
    rw [Fintype.card_coe, hC_card, Module.finrank_finsupp_self]
  have htop := hLI.span_eq_top_of_card_eq_finrank hcard
  have hrange : Set.range (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) = xv Q.chi '' ↑C := by
    ext v; simp
  rwa [hrange] at htop

lemma exists_openChamberVec (Q : CoxFactor) :
    ∃ x₀ : Q.B →₀ ℝ, ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) x₀ = 1 := by
  let Φ : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B → ℝ) :=
    { toFun := fun y i => Q.M.geometricForm (simpleRoot i) y
      map_add' := fun y₁ y₂ => by ext i; simp [map_add]
      map_smul' := fun r y => by ext i; simp [map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy0 : ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) y = 0 := fun i => congrFun hy i
    have hform : Q.M.geometricForm y y = 0 := by
      conv_lhs => arg 1; rw [finsupp_eq_sum_simpleRoot_fsu y]
      simp [map_sum, map_smul, hy0]
    by_contra hne
    have hpos := Glue.geometricForm_pos Q.cs y hne
    linarith
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hΦ_inj
    · rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card]
  obtain ⟨x₀, hx₀⟩ := hΦ_surj (fun _ => 1)
  exact ⟨x₀, fun i => congrFun hx₀ i⟩

lemma fm_pos_of_positiveRoot (Q : CoxFactor) {β x₀ : Q.B →₀ ℝ}
    (hβ : β ∈ positiveRoots Q.cs) (hx₀ : ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) x₀ = 1) :
    0 < fm Q β x₀ := by
  rw [positiveRoots_mem_iff] at hβ
  have hβ_ne0 : β ≠ 0 := by
    obtain ⟨w, i, rfl⟩ := hβ.1
    intro h0
    have hf : Q.M.geometricForm (Q.cs.geometricRepresentation w (simpleRoot i))
        (Q.cs.geometricRepresentation w (simpleRoot i)) = 1 := by
      rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
    simp [h0] at hf
  have hβ_j0 : ∃ j0 : Q.B, 0 < β j0 := by
    by_contra hno
    push Not at hno
    apply hβ_ne0
    ext j
    exact le_antisymm (hno j) (hβ.2 j)
  obtain ⟨j0, hj0⟩ := hβ_j0
  have hfm_eq : fm Q β x₀ = ∑ i : Q.B, β i := by
    change Q.M.geometricForm β x₀ = ∑ i : Q.B, β i
    conv_lhs => arg 1; rw [finsupp_eq_sum_simpleRoot_fsu β]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hx₀, mul_one]
  rw [hfm_eq]
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => β i) (Finset.mem_univ j0)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j0, β i :=
    Finset.sum_nonneg fun i _ => hβ.2 i
  linarith

lemma mem_span_finset_exists_fun {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset V) {v : V} (hv : v ∈ Submodule.span ℝ (s : Set V)) :
    ∃ c : V → ℝ, v = ∑ y ∈ s, c y • y := by
  classical
  induction hv using Submodule.span_induction with
  | mem y hy =>
    refine ⟨fun z => if z = y then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [hzy]
    · intro hno; exact absurd (Finset.mem_coe.mp hy) hno
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨cx, rfl⟩ := ihx
    obtain ⟨cy, rfl⟩ := ihy
    refine ⟨fun z => cx z + cy z, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => (add_smul (cx z) (cy z) z).symm
  | smul r x _ ihx =>
    obtain ⟨cx, rfl⟩ := ihx
    refine ⟨fun z => r * cx z, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => smul_smul r (cx z) z

/-- distinct maximal cones have disjoint
interiors: the selected cluster of a face is unique. -/
theorem sel_unique (Q : CoxFactor) (T C C' : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (h : IsSel Q T C)
    (h' : IsSel Q T C') : C = C' := by
  have _ := hT
  obtain ⟨hC_cl, hTC, hdown⟩ := h
  obtain ⟨hC'_cl, hTC', hdown'⟩ := h'
  by_cases hcard0 : Fintype.card Q.B = 0
  · have hc0 : C.card = 0 := ((clusters_mem_iff Q C).mp hC_cl).2.trans hcard0
    have hc0' : C'.card = 0 := ((clusters_mem_iff Q C').mp hC'_cl).2.trans hcard0
    rw [Finset.card_eq_zero.mp hc0, Finset.card_eq_zero.mp hc0']
  · have hcard_pos : 0 < Fintype.card Q.B := Nat.pos_of_ne_zero hcard0
    obtain ⟨x₀, hx₀⟩ := exists_openChamberVec Q
    have hexpand : ∀ (D : Finset (Q.B →₀ ℝ)), D ∈ clusters Q → T ⊆ D →
        (∀ a ∈ D, a ∉ T → IsDown Q D a) →
        ∃ c : (Q.B →₀ ℝ) → ℝ,
          x₀ = ∑ a ∈ D, c a • xv Q.chi a ∧ ∀ a ∈ D, a ∉ T → 0 < c a := by
      intro D hD_cl _ hD_down
      have hspan := cluster_xv_span_top Q hcard_pos D hD_cl
      have hx_mem : x₀ ∈ Submodule.span ℝ ((D.image (xv Q.chi) : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ)) := by
        rw [Finset.coe_image, hspan]
        exact Submodule.mem_top
      obtain ⟨g, hg_eq⟩ := mem_span_finset_exists_fun (D.image (xv Q.chi)) hx_mem
      have hinj : Set.InjOn (xv Q.chi) ↑D := by
        have hLI := (F72.full_face_fix Q.cs Q.irr Q.chi D ((clusters_mem_iff Q D).mp hD_cl).1).1
        intro a ha b hb hab
        have hsub_eq : (⟨a, ha⟩ : D) = ⟨b, hb⟩ := hLI.injective hab
        exact congrArg Subtype.val hsub_eq
      refine ⟨fun a => g (xv Q.chi a), ?_, fun a ha haT => ?_⟩
      · rw [hg_eq, Finset.sum_image hinj]
      · have hwall := wallRoot_spec Q D hD_cl a ha
        have hpos_beta : 0 < fm Q (wallRoot Q D a) x₀ :=
          fm_pos_of_positiveRoot Q hwall.1 hx₀
        have hx₀_D : x₀ = ∑ b ∈ D, g (xv Q.chi b) • xv Q.chi b := by
          rw [hg_eq, Finset.sum_image hinj]
        have hfm_eq : fm Q (wallRoot Q D a) x₀ =
            g (xv Q.chi a) * fm Q (wallRoot Q D a) (xv Q.chi a) := by
          have hfm_lhs : fm Q (wallRoot Q D a) x₀ =
              Q.M.geometricForm (wallRoot Q D a) (∑ b ∈ D, g (xv Q.chi b) • xv Q.chi b) := by
            rw [← hx₀_D]; rfl
          rw [hfm_lhs, map_sum, Finset.sum_eq_single a]
          · rw [map_smul, smul_eq_mul]; rfl
          · intro b hb hba
            rw [map_smul, smul_eq_mul]
            change g (xv Q.chi b) * fm Q (wallRoot Q D a) (xv Q.chi b) = 0
            rw [hwall.2.1 b hb hba, mul_zero]
          · intro hno; exact absurd ha hno
        have hdown_a : 0 < fm Q (wallRoot Q D a) (xv Q.chi a) := hD_down a ha haT
        have hmul_pos : 0 < g (xv Q.chi a) * fm Q (wallRoot Q D a) (xv Q.chi a) := by
          rw [← hfm_eq]; exact hpos_beta
        exact pos_of_mul_pos_left hmul_pos hdown_a.le
    obtain ⟨c, hx₀_C, hc_pos⟩ := hexpand C hC_cl hTC hdown
    obtain ⟨c', hx₀_C', hc'_pos⟩ := hexpand C' hC'_cl hTC' hdown'
    let M : ℝ := 1 + ∑ a ∈ C, |c a| + ∑ a ∈ C', |c' a|
    have hM_pos : 0 < M := by
      dsimp [M]
      have h1 : 0 ≤ ∑ a ∈ C, |c a| := Finset.sum_nonneg fun a _ => abs_nonneg _
      have h2 : 0 ≤ ∑ a ∈ C', |c' a| := Finset.sum_nonneg fun a _ => abs_nonneg _
      linarith
    let ε : ℝ := 1 / (2 * M)
    have hε_pos : 0 < ε := by positivity
    let v : Q.B →₀ ℝ := (∑ t ∈ T, xv Q.chi t) + ε • x₀
    let coeff : ((Q.B →₀ ℝ) → ℝ) → (Q.B →₀ ℝ) → ℝ :=
      fun cf a => (if a ∈ T then 1 else 0) + ε * cf a
    have hcoeff_C : ∀ a ∈ C, 0 < coeff c a := by
      intro a ha
      dsimp [coeff]
      by_cases haT : a ∈ T
      · rw [ite_eq_left_iff.mpr (fun h => absurd haT h)]
        have hle_sum : |c a| ≤ ∑ b ∈ C, |c b| :=
          Finset.single_le_sum (fun b _ => abs_nonneg (c b)) ha
        have h2 : 0 ≤ ∑ b ∈ C', |c' b| := Finset.sum_nonneg fun b _ => abs_nonneg _
        have hca_le_M : |c a| ≤ M := by dsimp [M]; linarith
        have hε_mul : ε * |c a| ≤ 1 / 2 := by
          have h1 : ε * |c a| ≤ ε * M := mul_le_mul_of_nonneg_left hca_le_M hε_pos.le
          have h2 : ε * M = 1 / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
          linarith
        have hneg : -(1 / 2 : ℝ) ≤ ε * c a := by
          have := neg_abs_le (ε * c a)
          rw [abs_mul, abs_of_pos hε_pos] at this
          linarith
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h haT), zero_add]
        exact mul_pos hε_pos (hc_pos a ha haT)
    have hcoeff_C' : ∀ a ∈ C', 0 < coeff c' a := by
      intro a ha
      dsimp [coeff]
      by_cases haT : a ∈ T
      · rw [ite_eq_left_iff.mpr (fun h => absurd haT h)]
        have hle_sum : |c' a| ≤ ∑ b ∈ C', |c' b| :=
          Finset.single_le_sum (fun b _ => abs_nonneg (c' b)) ha
        have h1 : 0 ≤ ∑ b ∈ C, |c b| := Finset.sum_nonneg fun b _ => abs_nonneg _
        have hca_le_M : |c' a| ≤ M := by dsimp [M]; linarith
        have hε_mul : ε * |c' a| ≤ 1 / 2 := by
          have h1' : ε * |c' a| ≤ ε * M := mul_le_mul_of_nonneg_left hca_le_M hε_pos.le
          have h2' : ε * M = 1 / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
          linarith
        have hneg : -(1 / 2 : ℝ) ≤ ε * c' a := by
          have := neg_abs_le (ε * c' a)
          rw [abs_mul, abs_of_pos hε_pos] at this
          linarith
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h haT), zero_add]
        exact mul_pos hε_pos (hc'_pos a ha haT)
    let L : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
      LinearMap.id - Q.cs.geometricRepresentation (Q.chi.prod true * Q.chi.prod false)
    have hL_xv : ∀ a : Q.B →₀ ℝ, L (xv Q.chi a) = a := fun a => xv_spec Q.chi a
    have hv_sum : ∀ (D : Finset (Q.B →₀ ℝ)) (cf : (Q.B →₀ ℝ) → ℝ),
        T ⊆ D → x₀ = ∑ a ∈ D, cf a • xv Q.chi a →
        v = ∑ a ∈ D, coeff cf a • xv Q.chi a := by
      intro D cf hTD hx₀_D
      dsimp [v, coeff]
      have hT_split : ∑ t ∈ T, xv Q.chi t =
          ∑ a ∈ D, (if a ∈ T then (1 : ℝ) else 0) • xv Q.chi a := by
        have hs1 : ∑ a ∈ D, (if a ∈ T then (1 : ℝ) else 0) • xv Q.chi a =
            ∑ a ∈ D.filter (· ∈ T), xv Q.chi a := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [hs1]
        congr 1
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h1 => ⟨hTD h1, h1⟩, fun h1 => h1.2⟩
      calc (∑ t ∈ T, xv Q.chi t) + ε • x₀
          = (∑ a ∈ D, (if a ∈ T then (1 : ℝ) else 0) • xv Q.chi a) +
              ε • (∑ a ∈ D, cf a • xv Q.chi a) := by rw [hT_split, ← hx₀_D]
        _ = (∑ a ∈ D, (if a ∈ T then (1 : ℝ) else 0) • xv Q.chi a) +
              ∑ a ∈ D, (ε * cf a) • xv Q.chi a := by
            rw [Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun a _ => smul_smul ε (cf a) (xv Q.chi a)
        _ = ∑ a ∈ D, ((if a ∈ T then (1 : ℝ) else 0) + ε * cf a) • xv Q.chi a := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => (add_smul _ _ _).symm
    let u : Q.B →₀ ℝ := L v
    have huC : isPosCone C u := by
      refine ⟨coeff c, hcoeff_C, ?_⟩
      dsimp [u]
      rw [hv_sum C c hTC hx₀_C, map_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hL_xv]
    have huC' : isPosCone C' u := by
      refine ⟨coeff c', hcoeff_C', ?_⟩
      dsimp [u]
      rw [hv_sum C' c' hTC' hx₀_C', map_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hL_xv]
    by_cases hcard1 : Fintype.card Q.B = 1
    · have hc1 : C.card = 1 := ((clusters_mem_iff Q C).mp hC_cl).2.trans hcard1
      have hc1' : C'.card = 1 := ((clusters_mem_iff Q C').mp hC'_cl).2.trans hcard1
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨a', rfl⟩ := Finset.card_eq_one.mp hc1'
      obtain ⟨r₁, hr₁_pos, hu₁⟩ := huC
      obtain ⟨r₂, hr₂_pos, hu₂⟩ := huC'
      have hr₁ := hr₁_pos a (Finset.mem_singleton_self a)
      have hr₂ := hr₂_pos a' (Finset.mem_singleton_self a')
      simp only [Finset.sum_singleton] at hu₁ hu₂
      have hnorm : ∀ x ∈ aPos Q.cs, Q.M.geometricForm x x = 1 := by
        intro x hx
        rcases (aPos_mem_iff x).mp hx with hpos | ⟨i, rfl⟩
        · obtain ⟨w, i, rfl⟩ := (positiveRoots_mem_iff x).mp hpos |>.1
          rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
        · simp [map_neg, geometricForm_simpleRoot_self]
      have ha_aPos : a ∈ aPos Q.cs :=
        ((gammaC_mem_iff Q.chi {a}).mp ((clusters_mem_iff Q {a}).mp hC_cl).1).1
          (Finset.mem_singleton_self a)
      have ha'_aPos : a' ∈ aPos Q.cs :=
        ((gammaC_mem_iff Q.chi {a'}).mp ((clusters_mem_iff Q {a'}).mp hC'_cl).1).1
          (Finset.mem_singleton_self a')
      have hf1 : Q.M.geometricForm u u = r₁ a * r₁ a := by
        rw [hu₁]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hnorm a ha_aPos, mul_one]
      have hf2 : Q.M.geometricForm u u = r₂ a' * r₂ a' := by
        rw [hu₂]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hnorm a' ha'_aPos, mul_one]
      have hreq : r₁ a = r₂ a' := by nlinarith
      have hsm : r₁ a • a = r₁ a • a' := by rw [← hu₁, hu₂, hreq]
      have ha_eq : a = a' := by
        have := congrArg ((r₁ a)⁻¹ • ·) hsm
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ hr₁.ne', one_smul, one_smul] at this
      rw [ha_eq]
    · have hcard2 : 2 ≤ Fintype.card Q.B := by omega
      exact cone_inter_eq Q hcard2 C C' hC_cl hC'_cl huC huC'

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FanLemmaSAux

open FanSelMain

lemma sortable_cluster {Q : CoxFactor} {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ clusters Q) :
    isClusterS Q.chi Finset.univ C := by
  classical
  have cf := complete_and_face_J Q.cs Q.chi _ Finset.univ rfl
  have hc := (mem_gammaC_iff Q.chi C).mp (Finset.mem_filter.mp hC).1
  have hJ : C ∈ gammaCJ Q.chi Finset.univ := by
    rw [mem_gammaCJ_iff]
    exact ⟨by rw [aPosJ_univ]; exact hc.1, fun a ha b hb e =>
      (CompatJ_univ_iff_Compat Q.chi (hc.1 ha) (hc.1 hb)).mpr (hc.2 a ha b hb e)⟩
  obtain ⟨D, hD, hsum⟩ := cf.1 (∑ a ∈ C, a) (fun j hj => (hj (Finset.mem_univ j)).elim)
  have hCD := cf.2.2 C hJ D hD hsum
  have e := Finset.eq_of_subset_of_card_le hCD
    (((Finset.mem_filter.mp (isClusterS_mem_clusters hD)).2 : D.card = Fintype.card Q.B).le.trans
      ((Finset.mem_filter.mp hC).2 : C.card = Fintype.card Q.B).ge)
  exact e ▸ hD

lemma dominant_face (Q : CoxFactor) :
    isClusterS Q.chi Finset.univ (Finset.univ.image (F72.rhoLev Q.chi)) := by
  classical
  have h := isClusterS_image_RphiJ Q.chi Finset.univ (isClusterS_one Q.chi Finset.univ)
  rw [Finset.image_image] at h
  convert h using 2
  funext i
  change F72.rhoLev Q.chi i = RphiJ Q.chi Finset.univ (-simpleRoot i)
  rw [RphiJ_univ Q.chi (neg_simpleRoot_mem_aPos i), (F72.Points.point_ids Q.cs Q.chi i).1]

lemma nonneg_empty (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (h : IsSel Q ∅ C)
    {β : Q.B →₀ ℝ} (hβ : β ∈ positiveRoots Q.cs) : ∀ a ∈ C, 0 ≤ fm Q β (xv Q.chi a) := by
  classical
  let D := Finset.univ.image (F72.rhoLev Q.chi)
  have hD : isClusterS Q.chi Finset.univ D := dominant_face Q
  have hC := sortable_cluster h.1
  have cf := complete_and_face_J Q.cs Q.chi _ Finset.univ rfl
  have hcone : inCone C (∑ a ∈ D, a) := by
    apply (inCone_iff_clusterCoord_nonneg Q h.1 _).mpr
    intro c hc
    have he : xv Q.chi (∑ a ∈ D, a) = ∑ a ∈ D, xv Q.chi a := by
      change (xvEquiv Q.chi) _ = _
      rw [map_sum]; rfl
    dsimp only [clusterCoord]; rw [he, map_sum]
    apply div_nonneg _ (h.2.2 c hc (Finset.notMem_empty _)).le
    apply Finset.sum_nonneg
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [F72.Points.form_xv_rhoLev]
    exact div_nonneg ((wallRoot_spec Q C h.1 c hc).1.2 i) (by norm_num)
  have hDC : D ⊆ C := cf.2.1 D hD D (Finset.Subset.refl D) C hC hcone
  have e := Finset.eq_of_subset_of_card_le hDC
    (((Finset.mem_filter.mp h.1).2 : C.card = Fintype.card Q.B).le.trans
      ((Finset.mem_filter.mp (isClusterS_mem_clusters hD)).2 : D.card = Fintype.card Q.B).ge)
  intro a ha
  rw [← e] at ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  change 0 ≤ Q.M.geometricForm β _
  rw [F72.Points.form_xv_rhoLev]
  exact div_nonneg (hβ.2 i) (by norm_num)

lemma positive_somewhere (Q : CoxFactor) {T C : Finset (Q.B →₀ ℝ)} (h : IsSel Q T C)
    {β : Q.B →₀ ℝ} (hβ : β ∈ positiveRoots Q.cs) (hz : ∀ a ∈ T, fm Q β (xv Q.chi a) = 0) :
    ∃ a ∈ C \ T, 0 < fm Q β (xv Q.chi a) := by
  classical
  obtain ⟨p, _, hp⟩ := p0_exists Q
  have hpos := hp β hβ
  let e := xvEquiv Q.chi
  let q := e.symm p
  let coef := fun a => clusterCoord Q C a q
  have he : xv Q.chi q = p := e.apply_symm_apply p
  have hd (a) (ha : a ∈ C) (ht : a ∉ T) : 0 < coef a := by
    dsimp only [coef, clusterCoord]; rw [he]
    exact div_pos (hp _ (wallRoot_spec Q C h.1 a ha).1) (h.2.2 a ha ht)
  have expand : q = ∑ a ∈ C, coef a • a := by
    let z := q - ∑ a ∈ C, coef a • a
    have hz0 : ∀ b ∈ C, clusterCoord Q C b z = 0 := by
      intro b hb
      have hsum : ∀ S : Finset (Q.B →₀ ℝ),
          clusterCoord Q C b (∑ a ∈ S, coef a • a) = ∑ a ∈ S, coef a * clusterCoord Q C b a := by
        intro S; induction S using Finset.cons_induction with
        | empty =>
          have hh := clusterCoord_smul Q C b 0 (0 : Q.B →₀ ℝ)
          simpa using hh
        | cons a S ha ih => rw [Finset.sum_cons, clusterCoord_add, clusterCoord_smul, ih, Finset.sum_cons]
      dsimp only [z]
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (∑ a ∈ C, coef a • a), clusterCoord_add, clusterCoord_smul,
        hsum, Finset.sum_eq_single_of_mem b hb]
      · rw [clusterCoord_of_mem Q h.1 hb hb]; simp [coef]
      · intro a ha hab; simp [clusterCoord_of_mem Q h.1 hb ha, hab]
    have hzcone := (inCone_iff_clusterCoord_nonneg Q h.1 z).mpr fun b hb => (hz0 b hb).ge
    obtain ⟨k, _, hk⟩ := hzcone
    have hzero : z = 0 := by
      rw [hk]
      apply Finset.sum_eq_zero
      intro b hb
      have hh := hz0 b hb
      rw [hk] at hh
      dsimp only [clusterCoord] at hh
      change Q.M.geometricForm (wallRoot Q C b) (e (∑ a ∈ C, k a • a)) / _ = 0 at hh
      rw [map_sum, map_sum, Finset.sum_eq_single_of_mem b hb] at hh
      · simp only [map_smul, smul_eq_mul] at hh
        have hne := wallRoot_form_xv_ne_zero Q h.1 hb
        change k b * Q.M.geometricForm (wallRoot Q C b) (xv Q.chi b) / _ = 0 at hh
        rw [mul_div_cancel_right₀ _ hne] at hh
        rw [hh, zero_smul]
      · intro a ha hab
        simp only [map_smul, smul_eq_mul]
        have hh := (wallRoot_spec Q C h.1 b hb).2.1 a ha hab
        change _ * fm Q (wallRoot Q C b) (xv Q.chi a) = 0
        rw [hh, mul_zero]
    exact sub_eq_zero.mp hzero
  have hev : p = ∑ a ∈ C, coef a • xv Q.chi a := by
    calc p = e q := he.symm
         _ = e (∑ a ∈ C, coef a • a) := congrArg e expand
         _ = _ := by rw [map_sum]; apply Finset.sum_congr rfl; intro a _; exact map_smul e _ _
  change 0 < Q.M.geometricForm β p at hpos
  rw [hev, map_sum] at hpos
  by_contra hn
  push Not at hn
  apply hpos.not_ge
  apply Finset.sum_nonpos
  intro a ha; rw [map_smul, smul_eq_mul]
  by_cases ht : a ∈ T
  · change coef a * fm Q β (xv Q.chi a) ≤ 0; rw [hz a ht, mul_zero]
  · exact mul_nonpos_of_nonneg_of_nonpos (hd a ha ht).le (hn a (Finset.mem_sdiff.mpr ⟨ha, ht⟩))

lemma wall_coordinates (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (β : Q.B →₀ ℝ) (hβ : β ∈ positiveRoots Q.cs)
    (hperp : ∀ a ∈ T, fm Q β (xv Q.chi a) = 0) :
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ a, c a = if a ∈ C \ T then
      fm Q β (xv Q.chi a) / fm Q (wallRoot Q C a) (xv Q.chi a) else 0) ∧
      β = ∑ a ∈ C \ T, c a • wallRoot Q C a := by
  classical
  let c := fun a => if a ∈ C \ T then
    fm Q β (xv Q.chi a) / fm Q (wallRoot Q C a) (xv Q.chi a) else 0
  refine ⟨c, fun _ => rfl, ?_⟩
  let v := β - ∑ a ∈ C \ T, c a • wallRoot Q C a
  have hvan : ∀ b ∈ C, Q.M.geometricForm v (xv Q.chi b) = 0 := by
    intro b hb
    dsimp only [v]
    rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, sub_eq_zero]
    by_cases hbT : b ∈ T
    · change fm Q β (xv Q.chi b) = _
      rw [hperp b hbT]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
      have hz := (wallRoot_spec Q C h.1 a haC).2.1 b hb (fun e => haT (e ▸ hbT))
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [show Q.M.geometricForm (wallRoot Q C a) (xv Q.chi b) = 0 from hz, mul_zero]
    · have hmem := Finset.mem_sdiff.mpr ⟨hb, hbT⟩
      rw [Finset.sum_eq_single_of_mem b hmem]
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        change fm Q β (xv Q.chi b) = c b * fm Q (wallRoot Q C b) (xv Q.chi b)
        simp only [c, if_pos hmem, div_mul_cancel₀ _ (ne_of_gt (h.2.2 b hb hbT))]
      · intro a ha hab
        have hz := (wallRoot_spec Q C h.1 a (Finset.mem_sdiff.mp ha).1).2.1 b hb hab.symm
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [show Q.M.geometricForm (wallRoot Q C a) (xv Q.chi b) = 0 from hz, mul_zero]
  obtain ⟨w, i, hi⟩ := hβ.1
  have hpos : 0 < C.card := by
    rw [(Finset.mem_filter.mp h.1).2]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  letI : Nonempty C := ⟨⟨a, ha⟩⟩
  have hli := (F72.full_face_fix Q.cs Q.irr Q.chi C (Finset.mem_filter.mp h.1).1).1
  have hcard : Fintype.card C = Module.finrank ℝ (Q.B →₀ ℝ) := by
    rw [Fintype.card_coe, (Finset.mem_filter.mp h.1).2, Module.finrank_finsupp_self]
  have hker : Submodule.span ℝ (Set.range (fun a : C => xv Q.chi a.val)) ≤
      (Q.M.geometricForm v).ker := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact hvan b b.property
  rw [hli.span_eq_top_of_card_eq_finrank hcard] at hker
  have hvv : Q.M.geometricForm v v = 0 := hker Submodule.mem_top
  apply sub_eq_zero.mp
  change v = 0
  by_contra hn
  exact (Glue.geometricForm_pos Q.cs v hn).ne' hvv

/- A chamber at a generic point of the flat, with ties broken toward the dominant chamber. -/
lemma adapted_chamber (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) :
    ∃ w : Q.G, ∀ r ∈ roots Q.cs,
      (∀ t ∈ T, fm Q r (xv Q.chi t) = 0) →
      (r ∈ positiveRoots Q.cs ↔ IsNonneg (Q.cs.geometricRepresentation w⁻¹ r)) ∧
      ∀ i, Q.cs.geometricRepresentation w⁻¹ r i ≠ 0 →
        (Q.cs.geometricRepresentation w (simpleRoot i) ∈ positiveRoots Q.cs ∧
          ∀ t ∈ T, fm Q (Q.cs.geometricRepresentation w (simpleRoot i)) (xv Q.chi t) = 0) := by
  classical
  let H := Submodule.span ℝ (xv Q.chi '' (T : Set (Q.B →₀ ℝ)))
  let K := fun p : Q.G × Q.B => (Q.M.geometricForm (Q.cs.geometricRepresentation p.1 (simpleRoot p.2))).ker
  letI := Fintype.ofFinite Q.G
  let S := Finset.univ.filter (fun i : Q.G × Q.B => ¬H ≤ K i)
  have hex : ∃ u ∈ H, ∀ i ∈ S, u ∉ K i := by
    by_contra h
    push Not at h
    obtain ⟨i, hi, hle⟩ := submodule_subset_finset_biUnion H S K h
    exact (Finset.mem_filter.mp hi).2 hle
  obtain ⟨u, hu, hgen⟩ := hex
  have hflat (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
      Q.M.geometricForm r u = 0 ↔ ∀ t ∈ T, fm Q r (xv Q.chi t) = 0 := by
    obtain ⟨v, i, rfl⟩ := hr
    have hh : H ≤ K (v,i) ↔ ∀ t ∈ T, fm Q (Q.cs.geometricRepresentation v (simpleRoot i)) (xv Q.chi t) = 0 := by
      change Submodule.span ℝ _ ≤ _ ↔ _
      rw [Submodule.span_le]; constructor
      · intro e t ht; exact e ⟨t, ht, rfl⟩
      · rintro e _ ⟨t, ht, rfl⟩; exact e t ht
    rw [← hh]
    exact ⟨fun hz => by
      by_contra hn
      exact hgen (v,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩) hz,
      fun h => h hu⟩
  obtain ⟨p, hpi, hp⟩ := p0_exists Q
  let val := fun (v : Q.G) (x : Q.B →₀ ℝ) => Q.M.geometricForm (Q.cs.geometricRepresentation v p) x
  obtain ⟨v, hv⟩ := Finite.exists_max (fun v => val v u)
  let A := Finset.univ.filter (fun g : Q.G => val g u = val v u)
  obtain ⟨w, hwA, hwmax⟩ := A.exists_max_image (fun g => val g p)
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hw := (Finset.mem_filter.mp hwA).2
  let g := fun i : Q.B => Q.cs.geometricRepresentation w (simpleRoot i)
  have step (i : Q.B) (x : Q.B →₀ ℝ) :
      val (w * Q.cs.simple i) x = val w x - 2 * Q.M.geometricForm (g i) x := by
    dsimp [val, g]
    rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
      show Q.M.geometricForm (simpleRoot i) p = 1 from hpi i, mul_one, map_sub, map_smul,
      map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hgu (i : Q.B) : 0 ≤ Q.M.geometricForm (g i) u := by
    have h := hv (w * Q.cs.simple i)
    change val (w * Q.cs.simple i) u ≤ val v u at h
    rw [step, ← hw] at h; linarith
  have hgr (i : Q.B) : g i ∈ roots Q.cs := ⟨w, i, rfl⟩
  have hgp (i : Q.B) (hi : Q.M.geometricForm (g i) u = 0) : g i ∈ positiveRoots Q.cs := by
    have hmem : w * Q.cs.simple i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [step, hi]; simpa using hw⟩
    have hh := hwmax _ hmem
    change val (w * Q.cs.simple i) p ≤ val w p at hh
    rw [step] at hh
    rcases FanSelS1.root_dichotomy Q.cs (hgr i) with h | h
    · exact ⟨hgr i, h⟩
    · have hneg : -g i ∈ positiveRoots Q.cs := ⟨(Glue.neg_mem_roots_iff Q.cs _).mpr (hgr i), h⟩
      have hlt := hp _ hneg
      simp only [fm, map_neg, LinearMap.neg_apply] at hlt
      linarith
  refine ⟨w, fun r hr ht => ?_⟩
  let d := Q.cs.geometricRepresentation w⁻¹ r
  have hD : d ∈ roots Q.cs := FanSelS1.repr_mem_roots Q.cs _ hr
  have hsum : r = ∑ i : Q.B, d i • g i := by
    calc r = Q.cs.geometricRepresentation w d := by
           dsimp [d]; rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
         _ = _ := by
           conv_lhs => rw [FanSelS1.fins_eq_sum_simpleRoot d]
           simp only [map_sum, map_smul, g]
  have hz : ∑ i : Q.B, d i * Q.M.geometricForm (g i) u = 0 := by
    have hh := (hflat r hr).mpr ht
    conv_lhs at hh => arg 1; rw [hsum]
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using hh
  have hmm (i : Q.B) (hi : d i ≠ 0) : Q.M.geometricForm (g i) u = 0 := by
    have hz' : d i * Q.M.geometricForm (g i) u = 0 := by
      rcases FanSelS1.root_dichotomy Q.cs hD with h | h
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (h j) (hgu j))).mp hz i (Finset.mem_univ _)
      · exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg
          (by simpa using h j) (hgu j))).mp hz i (Finset.mem_univ _)
    exact (mul_eq_zero.mp hz').resolve_left hi
  have hcoord (i j : Q.B) (hi : d i ≠ 0) : 0 ≤ g i j := (hgp i (hmm i hi)).2 j
  refine ⟨⟨fun hpos => ?_, fun hnn => ⟨hr, fun j => ?_⟩⟩, fun i hi =>
    ⟨hgp i (hmm i hi), (hflat _ (hgr i)).mp (hmm i hi)⟩⟩
  · rcases FanSelS1.root_dichotomy Q.cs hD with h | h
    · exact h
    · exfalso
      apply FanSelS1.root_ne_zero Q.cs hr
      ext j
      apply le_antisymm _ (hpos.2 j)
      conv_lhs => rw [hsum]
      rw [FanSelS1.finsupp_finset_sum_apply]; apply Finset.sum_nonpos
      intro i _; by_cases hi : d i = 0
      · simp [hi]
      · exact mul_nonpos_of_nonpos_of_nonneg (by simpa using h i) (hcoord i j hi)
  · conv_rhs => rw [hsum]
    rw [FanSelS1.finsupp_finset_sum_apply]; apply Finset.sum_nonneg
    intro i _; by_cases hi : d i = 0
    · simp [hi]
    · exact mul_nonneg (hnn i) (hcoord i j hi)

lemma simple_of_no_split (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (w : Q.G) (hw : ∀ r ∈ roots Q.cs, (∀ t ∈ T, fm Q r (xv Q.chi t) = 0) →
      (r ∈ positiveRoots Q.cs ↔ IsNonneg (Q.cs.geometricRepresentation w⁻¹ r)) ∧
      ∀ i, Q.cs.geometricRepresentation w⁻¹ r i ≠ 0 →
        (Q.cs.geometricRepresentation w (simpleRoot i) ∈ positiveRoots Q.cs ∧
          ∀ t ∈ T, fm Q (Q.cs.geometricRepresentation w (simpleRoot i)) (xv Q.chi t) = 0))
    (a : Q.B →₀ ℝ) (ha : a ∈ C \ T)
    (hn : ∀ u ∈ positiveRoots Q.cs, ∀ v ∈ positiveRoots Q.cs, ∀ k : ℝ, 0 < k →
        (∀ t ∈ T, fm Q u (xv Q.chi t) = 0) → (∀ t ∈ T, fm Q v (xv Q.chi t) = 0) →
        wallRoot Q C a = u + k • v → wallRoot Q C a = v) :
    ∃ i : Q.B, Q.cs.geometricRepresentation w⁻¹ (wallRoot Q C a) = simpleRoot i := by
  let r := wallRoot Q C a
  obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
  have hr := wallRoot_spec Q C h.1 a haC
  have ht : ∀ t ∈ T, fm Q r (xv Q.chi t) = 0 := fun t ht =>
    hr.2.1 t (h.2.1 ht) (fun e => haT (e ▸ ht))
  let d := Q.cs.geometricRepresentation w⁻¹ r
  have hd : d ∈ positiveRoots Q.cs := ⟨FanSelS1.repr_mem_roots Q.cs _ hr.1.1,
    (hw r hr.1.1 ht).1.mp hr.1⟩
  have hex : ∃ i, 0 < d i * Q.M.geometricForm (simpleRoot i) d := by
    by_contra hno
    push Not at hno
    have hh := FanSelS1.root_form_self_eq_one Q.cs hd.1
    rw [F72.Prim.form_expand] at hh
    linarith [Finset.sum_nonpos (s := Finset.univ) (fun i _ => hno i)]
  obtain ⟨i, hi⟩ := hex
  have hdi : 0 < d i := lt_of_le_of_ne (hd.2 i) (by intro he; rw [← he, zero_mul] at hi; exact hi.false)
  have hk : 0 < 2 * Q.M.geometricForm (simpleRoot i) d := by
    have := pos_of_mul_pos_right hi (hd.2 i); linarith
  refine ⟨i, ?_⟩
  by_contra hne
  have hs := (FanSelS1.simple_apply_posRoot_of_ne Q.cs hd hne).1
  let u := Q.cs.geometricRepresentation w (Q.cs.geometricRepresentation (Q.cs.simple i) d)
  let v := Q.cs.geometricRepresentation w (simpleRoot i)
  let k := 2 * Q.M.geometricForm (simpleRoot i) d
  have hwi := (hw r hr.1.1 ht).2 i hdi.ne'
  have he : r = u + k • v := by
    dsimp [u, v, k]
    rw [Glue.geometricRepresentation_simple_apply, map_sub, map_smul, sub_add_cancel]
    dsimp [d]; rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have htu : ∀ t ∈ T, fm Q u (xv Q.chi t) = 0 := by
    intro t ht'
    have hh := ht t ht'
    change Q.M.geometricForm r _ = 0 at hh
    rw [he, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, show Q.M.geometricForm v _ = 0 from hwi.2 t ht', mul_zero, add_zero] at hh
    exact hh
  have hu := FanSelS1.repr_mem_roots Q.cs w hs.1
  have hup : u ∈ positiveRoots Q.cs := (hw u hu htu).1.mpr (by
    dsimp [u]; rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]; exact hs.2)
  have hev := hn u hup v hwi.1 k hk htu hwi.2 he
  change r = v at hev
  apply hne
  change Q.cs.geometricRepresentation w⁻¹ r = _
  rw [hev]; dsimp [v]
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma of_common_chamber (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (β : Q.B →₀ ℝ) (hβ : β ∈ positiveRoots Q.cs) (ht : ∀ t ∈ T, fm Q β (xv Q.chi t) = 0)
    (w : Q.G) (hs : ∀ a ∈ C \ T, ∃ i : Q.B,
      Q.cs.geometricRepresentation w⁻¹ (wallRoot Q C a) = simpleRoot i) :
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ β = ∑ a ∈ C \ T, c a • wallRoot Q C a := by
  classical
  obtain ⟨c, hc, he⟩ := wall_coordinates Q T C h β hβ ht
  have eval (a) (ha : a ∈ C \ T) : ∃ i : Q.B, (Q.cs.geometricRepresentation w⁻¹ β) i = c a := by
    obtain ⟨i, hi⟩ := hs a ha
    refine ⟨i, ?_⟩
    conv_lhs => rw [he]
    rw [map_sum, FanSelS1.finsupp_finset_sum_apply, Finset.sum_eq_single_of_mem a ha]
    · simp [map_smul, hi, simpleRoot]
    · intro b hb hba
      obtain ⟨j, hj⟩ := hs b hb
      have hij : i ≠ j := by
        rintro rfl
        have eqr := congrArg (Q.cs.geometricRepresentation w) (hj.trans hi.symm)
        simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at eqr
        have hz := (wallRoot_spec Q C h.1 b (Finset.mem_sdiff.mp hb).1).2.1 a (Finset.mem_sdiff.mp ha).1 hba.symm
        exact (ne_of_gt (h.2.2 a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2)) (eqr ▸ hz)
      simp [map_smul, hj, simpleRoot, Finsupp.single_eq_of_ne hij]
  rcases FanSelS1.root_dichotomy Q.cs (FanSelS1.repr_mem_roots Q.cs w⁻¹ hβ.1) with hn | hn
  · refine ⟨c, fun a => ?_, he⟩
    by_cases ha : a ∈ C \ T
    · obtain ⟨i, hi⟩ := eval a ha
      exact hi ▸ hn i
    · rw [hc a, if_neg ha]
  · obtain ⟨a, ha, hpos⟩ := positive_somewhere Q h hβ ht
    obtain ⟨i, hi⟩ := eval a ha
    have hca : 0 < c a := by
      rw [hc a, if_pos ha]
      exact div_pos hpos (h.2.2 a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2)
    have hneg := hn i
    simp only [Finsupp.coe_neg, Pi.neg_apply, hi] at hneg
    linarith

lemma nonnegative_coordinates (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (β : Q.B →₀ ℝ) (hβ : β ∈ positiveRoots Q.cs) (ht : ∀ t ∈ T, fm Q β (xv Q.chi t) = 0)
    (hs : ∀ a ∈ C \ T, ∀ u ∈ positiveRoots Q.cs, ∀ v ∈ positiveRoots Q.cs, ∀ k : ℝ, 0 < k →
        (∀ t ∈ T, fm Q u (xv Q.chi t) = 0) → (∀ t ∈ T, fm Q v (xv Q.chi t) = 0) →
        wallRoot Q C a = u + k • v → wallRoot Q C a = v) :
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ β = ∑ a ∈ C \ T, c a • wallRoot Q C a := by
  obtain ⟨w, hw⟩ := adapted_chamber Q T
  exact of_common_chamber Q T C h β hβ ht w fun a ha => simple_of_no_split Q T C h w hw a ha (hs a ha)

lemma atomic_simple (Q : CoxFactor) (i : Q.B) {u v : Q.B →₀ ℝ}
    (hu : u ∈ positiveRoots Q.cs) (hv : v ∈ positiveRoots Q.cs)
    {k : ℝ} (hk : 0 < k) (he : simpleRoot i = u + k • v) : simpleRoot i = v := by
  classical
  have hzero (j : Q.B) (hj : j ≠ i) : v j = 0 := by
    have hh := DFunLike.congr_fun he j
    simp only [simpleRoot, Finsupp.single_eq_of_ne hj, Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hh
    have := hu.2 j
    have := hv.2 j
    nlinarith
  have hvi : v = v i • simpleRoot i := by
    ext j
    by_cases h : j = i
    · simp [h, simpleRoot]
    · simp [hzero j h, simpleRoot, Finsupp.single_eq_of_ne h]
  have hh := FanSelS1.root_form_self_eq_one Q.cs hv.1
  conv_lhs at hh => rw [hvi]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self, mul_one] at hh
  have h1 : v i = 1 := by nlinarith [hv.2 i]
  simpa only [h1, one_smul] using hvi.symm

noncomputable def pair (Q : CoxFactor) : List Q.B → (Q.B →₀ ℝ) → (Q.B →₀ ℝ) → ℝ
  | [], _, _ => 0
  | s :: L, z, a => pair Q L z a - z s * a s -
      (∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * z j) * max (a s) 0

def Sup {Q : CoxFactor} (L : List Q.B) (z : Q.B →₀ ℝ) : Prop :=
  ∀ j, j ∉ L → z j = 0

lemma pair_congr (Q : CoxFactor) (L : List Q.B) {z z' a a' : Q.B →₀ ℝ}
    (hz : ∀ j ∈ L, z j = z' j) (ha : ∀ j ∈ L, a j = a' j) :
    pair Q L z a = pair Q L z' a' := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    have hzt : ∀ j ∈ L, z j = z' j := fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hat : ∀ j ∈ L, a j = a' j := fun j hj => ha j (List.mem_cons_of_mem _ hj)
    have he : (∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * z j) =
        ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * z' j :=
      Finset.sum_congr rfl fun j hj => by rw [hzt j (List.mem_toFinset.mp hj)]
    simp only [pair, ih hzt hat, he, hz s List.mem_cons_self, ha s List.mem_cons_self]

@[simp] lemma pair_zero_left (Q : CoxFactor) (L : List Q.B) (a : Q.B →₀ ℝ) :
    pair Q L 0 a = 0 := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [pair, ih]

lemma pair_zero_right (Q : CoxFactor) (L : List Q.B) (z : Q.B →₀ ℝ) :
    pair Q L z 0 = 0 := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [pair, ih]

lemma pair_simple_left (Q : CoxFactor) (s : Q.B) (L : List Q.B) (a : Q.B →₀ ℝ)
    (hs : s ∉ L) : pair Q (s :: L) (simpleRoot s) a = -a s := by
  have h0 (j : Q.B) (hj : j ∈ L) : simpleRoot s j = 0 := by
    have hjs : j ≠ s := fun e => hs (e ▸ hj)
    simp [simpleRoot, Finsupp.single_eq_of_ne hjs]
  have ht : pair Q L (simpleRoot s) a = 0 :=
    (pair_congr Q L (z' := 0) (fun j hj => h0 j hj) (fun _ _ => rfl)).trans (pair_zero_left Q L a)
  have he : (∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * simpleRoot s j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [h0 j (List.mem_toFinset.mp hj), mul_zero]
  rw [pair, ht, he]
  simp [simpleRoot]

lemma pair_neg_simple_right (Q : CoxFactor) (s : Q.B) (L : List Q.B) (z : Q.B →₀ ℝ)
    (hs : s ∉ L) : pair Q (s :: L) z (-simpleRoot s) = z s := by
  have h0 (j : Q.B) (hj : j ∈ L) : (-simpleRoot s) j = 0 := by
    have hjs : j ≠ s := fun e => hs (e ▸ hj)
    simp [simpleRoot, Finsupp.single_eq_of_ne hjs]
  have ht : pair Q L z (-simpleRoot s) = 0 :=
    (pair_congr Q L (a' := 0) (fun _ _ => rfl) (fun j hj => h0 j hj)).trans (pair_zero_right Q L z)
  rw [pair, ht]
  norm_num [simpleRoot]

lemma pair_append_one (Q : CoxFactor) (s : Q.B) (L : List Q.B) (z a : Q.B →₀ ℝ)
    (hn : L.Nodup) (hs : s ∉ L) :
    pair Q (L ++ [s]) z a = pair Q L z a - z s * (a s +
      ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * max (a j) 0) := by
  induction L with
  | nil => simp [pair]
  | cons i L ih =>
    have hiL := (List.nodup_cons.mp hn).1
    have hsL : s ∉ L := fun h => hs (List.mem_cons_of_mem i h)
    have hif : i ∉ L.toFinset := by simpa using hiL
    have hsf : s ∉ L.toFinset := by simpa using hsL
    have hset : (L ++ [s]).toFinset = insert s L.toFinset := by ext j; simp [or_comm]
    have hsym : Q.M.geometricForm (simpleRoot i) (simpleRoot s) =
        Q.M.geometricForm (simpleRoot s) (simpleRoot i) := Glue.geometricForm_comm _ _
    simp only [List.cons_append, pair, ih (List.nodup_cons.mp hn).2 hsL, List.toFinset_cons,
      hset, Finset.sum_insert hif, Finset.sum_insert hsf, hsym]
    ring

lemma pair_reflect_off (Q : CoxFactor) (s : Q.B) (z : Q.B →₀ ℝ) (j : Q.B) (hj : j ≠ s) :
    Q.cs.geometricRepresentation (Q.cs.simple s) z j = z j := by
  rw [Glue.geometricRepresentation_simple_apply]
  simp [simpleRoot, Finsupp.single_eq_of_ne hj]

lemma pair_reflect_at (Q : CoxFactor) (s : Q.B) (L : List Q.B) (z : Q.B →₀ ℝ)
    (hs : s ∉ L) (hz : Sup (Q := Q) (s :: L) z) :
    Q.cs.geometricRepresentation (Q.cs.simple s) z s = -z s -
      ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * z j := by
  have he : z = ∑ j ∈ (s :: L).toFinset, z j • simpleRoot j := by
    calc z = ∑ j : Q.B, z j • simpleRoot j := FanSelS1.fins_eq_sum_simpleRoot z
         _ = _ := (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
           rw [hz j (fun h => hj (List.mem_toFinset.mpr h)), zero_smul])).symm
  have hform : Q.M.geometricForm (simpleRoot s) z = z s +
      ∑ j ∈ L.toFinset, z j * Q.M.geometricForm (simpleRoot s) (simpleRoot j) := by
    conv_lhs => arg 2; rw [he]
    simp [List.toFinset_cons, Finset.sum_insert (show s ∉ L.toFinset by simpa using hs),
      map_sum, map_smul, Glue.geometricForm_simpleRoot_self]
  rw [Glue.geometricRepresentation_simple_apply, hform]
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    simpleRoot, Finsupp.single_eq_same, mul_one, mul_add, Finset.mul_sum]
  have hh : (∑ j ∈ L.toFinset, 2 * (z j * Q.M.geometricForm (Finsupp.single s 1) (Finsupp.single j 1))) =
      ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (Finsupp.single s 1) (Finsupp.single j 1)) * z j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hh]
  ring

lemma pair_rotate (Q : CoxFactor) (s : Q.B) (L : List Q.B) (z a : Q.B →₀ ℝ)
    (hn : (s :: L).Nodup) (ha : a ∈ aPos Q.cs) (hne : a ≠ -simpleRoot s)
    (hzs : Sup (Q := Q) (s :: L) z) (has : Sup (Q := Q) (s :: L) a) :
    pair Q (L ++ [s]) (Q.cs.geometricRepresentation (Q.cs.simple s) z) (FanSel.sigmaS Q.cs s a) =
      pair Q (s :: L) z a := by
  have hs := (List.nodup_cons.mp hn).1
  have hjne (j : Q.B) (hj : j ∈ L) : j ≠ s := fun e => hs (e ▸ hj)
  have hz (j : Q.B) (hj : j ∈ L) := pair_reflect_off Q s z j (hjne j hj)
  rw [pair_append_one Q s L _ _ (List.nodup_cons.mp hn).2 hs]
  rcases (FanSelS1.mem_aPos_iff a).mp ha with hp | ⟨k, rfl⟩
  · rw [FanSelMain.sigmaS_pos Q.cs s hp]
    have ha' (j : Q.B) (hj : j ∈ L) := pair_reflect_off Q s a j (hjne j hj)
    rw [pair_congr Q L hz ha', pair_reflect_at Q s L z hs hzs, pair_reflect_at Q s L a hs has]
    have he : (∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) *
        max (Q.cs.geometricRepresentation (Q.cs.simple s) a j) 0) =
        ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * a j :=
      Finset.sum_congr rfl fun j hj => by
        rw [ha' j (List.mem_toFinset.mp hj), max_eq_left (hp.2 j)]
    rw [he, pair, max_eq_left (hp.2 s)]
    ring
  · have hks : k ≠ s := by rintro rfl; exact hne rfl
    rw [FanSelMain.sigmaS_neg_ne Q.cs hks, pair_congr Q L hz (fun _ _ => rfl)]
    have hm (j : Q.B) : max ((-simpleRoot k) j) 0 = 0 := by
      apply max_eq_right
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_nonpos]
      exact FanSelS1.isNonneg_single k j
    have hzero : (-simpleRoot k) s = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne hks.symm]
    simp only [pair, hm, mul_zero, Finset.sum_const_zero, hzero, max_self, add_zero, sub_zero]

open FanSel

lemma cl_label {Q : CoxFactor} {L : List Q.B} {w : Q.G} {a : Q.B →₀ ℝ}
    (hs : Sortable Q.cs L w) (ha : a ∈ cl Q.cs L w) :
    a ∈ aPos Q.cs ∧ Sup (Q := Q) L a := by
  obtain ⟨h, h'⟩ := mem_aPosJ.mp (cl_subset_aPosJ Q.cs hs ha)
  exact ⟨h, fun j hj => h' j (by simpa using hj)⟩

lemma reflect_twice (Q : CoxFactor) (s : Q.B) (z : Q.B →₀ ℝ) :
    Q.cs.geometricRepresentation (Q.cs.simple s) (Q.cs.geometricRepresentation (Q.cs.simple s) z) = z := by
  rw [← Module.End.mul_apply, ← map_mul, FanSelS1.simple_mul_simple, map_one, Module.End.one_apply]

lemma reflect_sup (Q : CoxFactor) (s : Q.B) (L : List Q.B) {z : Q.B →₀ ℝ}
    (hz : Sup (Q := Q) (s :: L) z) :
    Sup (Q := Q) (L ++ [s]) (Q.cs.geometricRepresentation (Q.cs.simple s) z) := by
  intro j hj
  have hjs : j ≠ s := fun e => hj (by simp [e])
  rw [FanSelS1.FanSelS1Sub2.repr_simple_apply_ne Q.cs hjs]
  exact hz j (by simpa [or_comm] using hj)

lemma tail_sup (Q : CoxFactor) {s : Q.B} {L : List Q.B} {z : Q.B →₀ ℝ}
    (hz : Sup (Q := Q) (s :: L) z) (h : z s = 0) : Sup (Q := Q) L z := by
  intro j hj
  by_cases e : j = s
  · simpa [e] using h
  · exact hz j (by simp [e, hj])

lemma descent_label {Q : CoxFactor} {s : Q.B} {L : List Q.B} {w : Q.G}
    (hd : isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    {a : Q.B →₀ ℝ} (ha : a ∈ cl Q.cs (s :: L) w) :
    a ≠ -simpleRoot s ∧ 0 ≤ a s := by
  have hne : a ≠ -simpleRoot s := by
    intro e
    have hp := (cl_neg_simple_inParabolic Q.cs (s :: L) w hn hs s (by simp)).mp (e ▸ ha)
    exact (inParabolic_not_isLeftD Q.cs hp (Finset.notMem_erase s _)) hd
  refine ⟨hne, ?_⟩
  rcases (FanSelS1.mem_aPos_iff _).mp (cl_label hs ha).1 with hp | ⟨j, rfl⟩
  · exact hp.2 s
  · have hsj : s ≠ j := fun e => hne (by rw [e])
    simp [simpleRoot, Finsupp.single_eq_of_ne hsj]

lemma rotate_label {Q : CoxFactor} {s : Q.B} {L : List Q.B} {w : Q.G}
    (hd : isLeftD Q.cs w s) (hs : Sortable Q.cs (s :: L) w)
    {a : Q.B →₀ ℝ} (ha : a ∈ cl Q.cs (s :: L) w) :
    sigmaS Q.cs s a ∈ cl Q.cs (L ++ [s]) (Q.cs.simple s * w) := by
  rw [cl_cons_pos Q.cs hd] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  rwa [sigmaS_invol_aPos Q.cs s (cl_label ((FanSelMain.Sortable_cons_pos Q.cs hd).mp hs) hb).1]

lemma rotate_eval {Q : CoxFactor} {s : Q.B} {L : List Q.B} {w : Q.G}
    (hd : isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    {a z : Q.B →₀ ℝ} (ha : a ∈ cl Q.cs (s :: L) w) (hz : Sup (Q := Q) (s :: L) z) :
    pair Q (L ++ [s]) (Q.cs.geometricRepresentation (Q.cs.simple s) z) (sigmaS Q.cs s a) =
      pair Q (s :: L) z a :=
  pair_rotate Q s L z a hn (cl_label hs ha).1 (descent_label hd hn hs ha).1 hz (cl_label hs ha).2

lemma tail_eval {Q : CoxFactor} {s : Q.B} {L : List Q.B} {w : Q.G}
    (hn : s ∉ L) (hs : Sortable Q.cs L w) {a : Q.B →₀ ℝ} (ha : a ∈ cl Q.cs L w) (z : Q.B →₀ ℝ) :
    pair Q (s :: L) z a = pair Q L z a := by
  simp [pair, (cl_label hs ha).2 s hn]

lemma chart_separates (Q : CoxFactor) :
    ∀ (L : List Q.B) (w : Q.G), L.Nodup → Sortable Q.cs L w →
      ∀ z, Sup (Q := Q) L z → (∀ a ∈ cl Q.cs L w, pair Q L z a = 0) → z = 0 := by
  classical
  apply Sortable_induction Q.cs
  · intro w _ _ z hz _
    ext j; exact hz j (by simp)
  · intro s L w hd ih hn hs z hz he
    have hs' := (FanSelMain.Sortable_cons_pos Q.cs hd).mp hs
    have e := ih (nodup_append_singleton_of_nodup_cons hn) hs' _ (reflect_sup Q s L hz) (by
      intro b hb
      have ha : sigmaS Q.cs s b ∈ cl Q.cs (s :: L) w := by
        rw [cl_cons_pos Q.cs hd]; exact Finset.mem_image_of_mem _ hb
      have h := rotate_eval hd hn hs ha hz
      rw [sigmaS_invol_aPos Q.cs s (cl_label hs' hb).1] at h
      exact h.trans (he _ ha))
    have eq := congrArg (Q.cs.geometricRepresentation (Q.cs.simple s)) e
    simpa only [reflect_twice, map_zero] using eq
  · intro s L w hd ih hn hs z hz he
    have hn' := List.nodup_cons.mp hn
    have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
    rw [cl_cons_neg Q.cs hd] at he
    have h0 := he _ (Finset.mem_insert_self _ _)
    rw [pair_neg_simple_right Q s L z hn'.1] at h0
    apply ih hn'.2 hs' z (tail_sup Q hz h0)
    intro a ha
    exact (tail_eval hn'.1 hs' ha z).symm.trans (he _ (Finset.mem_insert_of_mem ha))

def Oriented (Q : CoxFactor) (I : List Q.B) (z : Q.B →₀ ℝ) : Prop :=
  (z ∈ positiveRoots Q.cs ∧ ∀ i ∈ I, z ≠ simpleRoot i) ∨ ∃ i ∈ I, z = -simpleRoot i

lemma orientation_coord (Q : CoxFactor) (s : Q.B) (I : List Q.B) (z : Q.B →₀ ℝ)
    (ho : Oriented Q I z) (hz : z ≠ -simpleRoot s) : 0 ≤ z s := by
  classical
  rcases ho with ⟨hp, _⟩ | ⟨i, _, rfl⟩
  · exact hp.2 s
  · have hsi : s ≠ i := by rintro rfl; exact hz rfl
    simp [simpleRoot, Finsupp.single_eq_of_ne hsi]

lemma orientation_restrict (Q : CoxFactor) (s : Q.B) (I : List Q.B) (z : Q.B →₀ ℝ)
    (ho : Oriented Q I z) (hs : I = [] ∨ ∃ J, I = s :: J) (hz : z s = 0) :
    Oriented Q I.tail z := by
  classical
  rcases hs with rfl | ⟨J, rfl⟩
  · exact ho
  · rcases ho with ⟨hp, hn⟩ | ⟨i, hi, he⟩
    · exact Or.inl ⟨hp, fun j hj => hn j (List.mem_cons_of_mem _ hj)⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · rw [he] at hz
        norm_num [simpleRoot] at hz
      · exact Or.inr ⟨i, hi, he⟩

lemma orientation_rotate (Q : CoxFactor) (s : Q.B) (I : List Q.B) (z : Q.B →₀ ℝ)
    (ho : Oriented Q I z) (hs : I = [] ∨ ∃ J, I = s :: J)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Commute (Q.cs.simple i) (Q.cs.simple j)) (hn : I.Nodup)
    (hne : z ≠ simpleRoot s) :
    Oriented Q I.tail (Q.cs.geometricRepresentation (Q.cs.simple s) z) := by
  classical
  rcases hs with rfl | ⟨J, rfl⟩
  · rcases ho with ⟨hp, _⟩ | ⟨i, hi, _⟩
    · exact Or.inl ⟨(FanSelS1.simple_apply_posRoot_of_ne Q.cs hp hne).1, by simp⟩
    · simp at hi
  · have hsj (j : Q.B) (hj : j ∈ J) : s ≠ j := by rintro rfl; exact (List.nodup_cons.mp hn).1 hj
    have hfix (j : Q.B) (hj : j ∈ J) :
        Q.cs.geometricRepresentation (Q.cs.simple s) (simpleRoot j) = simpleRoot j := by
      rw [Glue.geometricRepresentation_simple_apply, commute_simple_form_zero Q.cs (hsj _ hj)
        (hc _ List.mem_cons_self _ (List.mem_cons_of_mem _ hj)), mul_zero, zero_smul, sub_zero]
    rcases ho with ⟨hp, hex⟩ | ⟨i, hi, he⟩
    · refine Or.inl ⟨(FanSelS1.simple_apply_posRoot_of_ne Q.cs hp hne).1, ?_⟩
      intro j hj he
      apply hex j (List.mem_cons_of_mem _ hj)
      have e := congrArg (Q.cs.geometricRepresentation (Q.cs.simple s)) he
      rwa [← Module.End.mul_apply, ← map_mul, FanSelS1.simple_mul_simple, map_one,
        Module.End.one_apply, hfix j hj] at e
    · by_cases his : i = s
      · subst i
        have hspos : Q.cs.geometricRepresentation (Q.cs.simple s) (-simpleRoot s) = simpleRoot s := by
          rw [map_neg, Glue.geometricRepresentation_simple_apply, Glue.geometricForm_simpleRoot_self]
          module
        rw [he, hspos]
        exact Or.inl ⟨⟨Glue.simpleRoot_mem_roots Q.cs s, FanSelS1.isNonneg_single s⟩,
          fun j hj h => neg_simpleRoot_ne_of_ne (hsj j hj) (congrArg Neg.neg h)⟩
      · have hi' := (List.mem_cons.mp hi).resolve_left his
        exact Or.inr ⟨i, hi', by rw [he, map_neg, hfix i hi']⟩

lemma orientation_start (Q : CoxFactor) (z : Q.B →₀ ℝ) (hz : z ∈ positiveRoots Q.cs) :
    Oriented Q (LF Q.chi Finset.univ) (Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ false) z) := by
  classical
  have hza : z ∈ aPosJ Q.cs Finset.univ := by
    rw [aPosJ_univ]; exact (FanSelS1.mem_aPos_iff _).mpr (Or.inl hz)
  have hza' := tauJ_mem_aPosJ Q.chi Finset.univ false hza
  have hnos : ¬ ∃ i ∈ (Finset.univ : Finset Q.B), Q.chi.colour i ≠ false ∧ z = -simpleRoot i :=
    fun ⟨i, _, _, he⟩ => neg_simpleRoot_ne_pos hz i he
  rw [tauJ, if_neg hnos, aPosJ_univ] at hza'
  rcases (FanSelS1.mem_aPos_iff _).mp hza' with hp | ⟨i, he⟩
  · refine Or.inl ⟨hp, ?_⟩
    intro i hi he
    have hm := (mem_LF_iff Q.chi Finset.univ i).mp hi
    have e := congrArg (Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ false)) he
    rw [← Module.End.mul_apply, ← map_mul, prodJ_sq, map_one, Module.End.one_apply,
      prodJ_neg_simple_same Q.chi Finset.univ hm.1 hm.2] at e
    exact neg_simpleRoot_ne_pos hz i e
  · refine Or.inr ⟨i, (mem_LF_iff Q.chi Finset.univ i).mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    by_contra hcol
    have e := DFunLike.congr_fun he i
    rw [prodJ_coord_of_ne Q.chi Finset.univ false (fun h => hcol h.2)] at e
    have hnonneg := hz.2 i
    simp [simpleRoot] at e
    linarith

lemma compat_tau_true (Q : CoxFactor) {a b : Q.B →₀ ℝ}
    (ha : a ∈ aPosJ Q.cs Finset.univ) (hb : b ∈ aPosJ Q.cs Finset.univ)
    (h : CompatJ Q.chi Finset.univ a b) :
    CompatJ Q.chi Finset.univ (tauJ Q.chi Finset.univ true a) (tauJ Q.chi Finset.univ true b) := by
  classical
  let J : Finset Q.B := Finset.univ
  have hstep (x y : Q.B →₀ ℝ) (hx : x ∈ aPosJ Q.cs J) (hy : y ∈ aPosJ Q.cs J)
      (hh : CompatJ Q.chi J (tauJ Q.chi J false x) (tauJ Q.chi J false y)) :
      CompatJ Q.chi J (tauJ Q.chi J true x) (tauJ Q.chi J true y) := by
    have hr := RphiJ_preserves_CompatJ Q.chi J (tauJ_mem_aPosJ Q.chi J false hx)
      (tauJ_mem_aPosJ Q.chi J false hy) hh
    simpa only [RphiJ, tauJ_invol Q.chi J false hx, tauJ_invol Q.chi J false hy] using hr
  have hbase (i : Q.B) (y : Q.B →₀ ℝ) (hy : y ∈ aPosJ Q.cs J) (hy0 : y i = 0)
      (ε : Bool) (hcol : Q.chi.colour i ≠ ε) :
      CompatJ Q.chi J (tauJ Q.chi J ε (-simpleRoot i)) (tauJ Q.chi J ε y) := by
    have hi : i ∈ J := Finset.mem_univ _
    refine ⟨0, i, hi, ?_, ?_⟩
    · change tauJ Q.chi J ε (-simpleRoot i) = -simpleRoot i
      exact if_pos ⟨i, hi, hcol, rfl⟩
    · change tauJ Q.chi J ε y i = 0
      rw [← T_PL_eq_tauJ Q.chi J ε hy, T_PL_apply, if_neg (fun h => hcol h.2), hy0]
  obtain ⟨k, i, _, he, hz⟩ := h
  induction k generalizing a b with
  | zero =>
    change a = -simpleRoot i at he
    change b i = 0 at hz
    subst a
    cases hc : Q.chi.colour i with
    | false => exact hbase i b hb hz true (by simp [hc])
    | true => exact hstep _ _ ha hb (hbase i b hb hz false (by simp [hc]))
  | succ k ih =>
    rw [Function.iterate_succ_apply] at he hz
    have hrec := ih (a := RphiJ Q.chi J a) (b := RphiJ Q.chi J b)
      (RphiJ_mem_aPosJ Q.chi J ha) (RphiJ_mem_aPosJ Q.chi J hb) he hz
    change CompatJ Q.chi J (tauJ Q.chi J true (RphiJ Q.chi J a))
      (tauJ Q.chi J true (RphiJ Q.chi J b)) at hrec
    apply hstep _ _ ha hb
    simpa only [RphiJ, tauJ_invol Q.chi J true (tauJ_mem_aPosJ Q.chi J false ha),
      tauJ_invol Q.chi J true (tauJ_mem_aPosJ Q.chi J false hb)] using hrec

lemma cluster_tau_true (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ clusters Q) :
    isClusterS Q.chi Finset.univ (C.image (tauJ Q.chi Finset.univ true)) := by
  classical
  have hsort := sortable_cluster hC
  have hsub := isClusterS_subset_aPosJ hsort
  have hsub' : C.image (tauJ Q.chi Finset.univ true) ⊆ aPosJ Q.cs Finset.univ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact tauJ_mem_aPosJ Q.chi Finset.univ true (hsub hx)
  apply sortable_cluster
  refine Finset.mem_filter.mpr ⟨(mem_gammaC_iff Q.chi _).mpr ⟨by rwa [← aPosJ_univ], ?_⟩, ?_⟩
  · intro a ha b hb hab
    apply (CompatJ_univ_iff_Compat Q.chi (by rw [← aPosJ_univ]; exact hsub' ha)
      (by rw [← aPosJ_univ]; exact hsub' hb)).mp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    apply compat_tau_true Q (hsub hx) (hsub hy)
    exact (CompatJ_iff_exists_isClusterS Q.chi Finset.univ (hsub hx) (hsub hy)).mpr
      ⟨fun he => hab (congrArg _ he), C, hsort, hx, hy⟩
  · rw [Finset.card_image_of_injOn (fun _ hx _ hy h => tauJ_injOn Q.chi Finset.univ true
      (hsub hx) (hsub hy) h)]
    exact (Finset.mem_filter.mp hC).2

def Witness (Q : CoxFactor) (I L : List Q.B) (w : Q.G) (z : Q.B →₀ ℝ) : Prop :=
  Oriented Q I z ∧ Sup (Q := Q) L z ∧ ∃ a ∈ cl Q.cs L w, 0 < pair Q L z a

lemma prefix_step {B : Type} {I L : List B} {s : B} (hp : ∃ K, s :: L = I ++ K) :
    (I = [] ∨ ∃ J, I = s :: J) ∧ ∃ K, L = I.tail ++ K := by
  obtain ⟨K, hk⟩ := hp
  cases I with
  | nil => exact ⟨Or.inl rfl, L, rfl⟩
  | cons t J =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hk
    exact ⟨Or.inr ⟨J, rfl⟩, K, rfl⟩

lemma witness_rotate {Q : CoxFactor} {s : Q.B} {I L : List Q.B} {w : Q.G}
    (hd : isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    (hp : ∃ K, s :: L = I ++ K) (hc : ∀ i ∈ I, ∀ j ∈ I, Commute (Q.cs.simple i) (Q.cs.simple j))
    {z : Q.B →₀ ℝ} (hz : Witness Q I (s :: L) w z) :
    Witness Q I.tail (L ++ [s]) (Q.cs.simple s * w) (Q.cs.geometricRepresentation (Q.cs.simple s) z) := by
  obtain ⟨ho, hz, a, ha, hpos⟩ := hz
  have hne : z ≠ simpleRoot s := by
    intro e; rw [e, pair_simple_left Q s L a (List.nodup_cons.mp hn).1] at hpos
    linarith [(descent_label hd hn hs ha).2]
  have hnI : I.Nodup := by
    obtain ⟨K, hK⟩ := hp; rw [hK] at hn; exact (List.nodup_append.mp hn).1
  exact ⟨orientation_rotate Q s I z ho (prefix_step hp).1 hc hnI hne, reflect_sup Q s L hz,
    sigmaS Q.cs s a, rotate_label hd hs ha, (rotate_eval hd hn hs ha hz).symm ▸ hpos⟩

lemma witness_coord {Q : CoxFactor} {s : Q.B} {I L : List Q.B} {w : Q.G}
    (hd : ¬isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    {z : Q.B →₀ ℝ} (hz : Witness Q I (s :: L) w z) : 0 ≤ z s := by
  obtain ⟨ho, _, a, ha, he⟩ := hz
  apply orientation_coord Q s I z ho
  rintro rfl
  have hns := (List.nodup_cons.mp hn).1
  have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
  rw [cl_cons_neg Q.cs hd, Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · rw [pair_neg_simple_right Q s L _ hns] at he
    norm_num [simpleRoot] at he
  · rw [tail_eval hns hs' ha] at he
    have heq : pair Q L (-simpleRoot s) a = pair Q L 0 a := by
      apply pair_congr Q L _ (fun j _ => rfl)
      intro j hj
      simp [simpleRoot, Finsupp.single_eq_of_ne (show j ≠ s from fun e => hns (e ▸ hj))]
    simpa [heq] using he

lemma witness_tail {Q : CoxFactor} {s : Q.B} {I L : List Q.B} {w : Q.G}
    (hd : ¬isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    (hp : ∃ K, s :: L = I ++ K) {z : Q.B →₀ ℝ} (hz : Witness Q I (s :: L) w z)
    (h0 : z s = 0) : Witness Q I.tail L w z := by
  obtain ⟨ho, hsup, a, ha, he⟩ := hz
  refine ⟨orientation_restrict Q s I z ho (prefix_step hp).1 h0, tail_sup Q hsup h0, a, ?_⟩
  have hns := (List.nodup_cons.mp hn).1
  have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
  rw [cl_cons_neg Q.cs hd, Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · rw [pair_neg_simple_right Q s L _ hns, h0] at he; exact he.false.elim
  · exact ⟨ha, (tail_eval hns hs' ha z) ▸ he⟩

lemma head_wall {Q : CoxFactor} {s : Q.B} {I L : List Q.B} {w : Q.G}
    (hd : ¬isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    {d : Q.B →₀ ℝ} (hdw : Witness Q I (s :: L) w d)
    (hzero : ∀ a ∈ cl Q.cs (s :: L) w, a ≠ -simpleRoot s → pair Q (s :: L) d a = 0) :
    d = simpleRoot s := by
  classical
  have hn' := List.nodup_cons.mp hn
  have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
  obtain ⟨a, ha, hpos⟩ := hdw.2.2
  have hds : 0 < d s := by
    by_cases ea : a = -simpleRoot s
    · rwa [ea, pair_neg_simple_right Q s L d hn'.1] at hpos
    · rw [hzero a ha ea] at hpos; exact hpos.false.elim
  let z := d - d s • simpleRoot s
  have hzs (j : Q.B) (hj : j ≠ s) : z j = d j := by
    simp [z, simpleRoot, Finsupp.single_eq_of_ne hj]
  have hzt : Sup (Q := Q) L z := by
    intro j hj
    by_cases ej : j = s
    · simp [z, ej, simpleRoot]
    · exact (hzs j ej).trans (hdw.2.1 j (by simp [hj, ej]))
  have heq := chart_separates Q L w hn'.2 hs' z hzt (by
    intro b hb
    have hb0 := (cl_label hs' hb).2 s hn'.1
    have eb : b ≠ -simpleRoot s := by intro e; simp [e, simpleRoot] at hb0
    have hb' : b ∈ cl Q.cs (s :: L) w := by rw [cl_cons_neg Q.cs hd]; exact Finset.mem_insert_of_mem hb
    calc pair Q L z b = pair Q L d b := pair_congr Q L (fun j hj => hzs j (fun e => hn'.1 (e ▸ hj))) (fun _ _ => rfl)
         _ = _ := (tail_eval hn'.1 hs' hb d).symm.trans (hzero b hb' eb))
  have deq : d = d s • simpleRoot s := sub_eq_zero.mp heq
  have dr : d ∈ roots Q.cs := by
    rcases hdw.1 with ⟨hh, _⟩ | ⟨i, _, e⟩
    · exact hh.1
    · rw [e]; exact (Glue.neg_mem_roots_iff Q.cs _).mpr (Glue.simpleRoot_mem_roots Q.cs i)
  have one := FanSelS1.root_form_self_eq_one Q.cs dr
  conv_lhs at one => rw [deq]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self, mul_one] at one
  have h1 : d s = 1 := by nlinarith
  simpa only [h1, one_smul] using deq

lemma chart_atomic (Q : CoxFactor) :
    ∀ (L : List Q.B) (w : Q.G), L.Nodup → Sortable Q.cs L w → ∀ I, (∃ K, L = I ++ K) →
      (∀ i ∈ I, ∀ j ∈ I, Commute (Q.cs.simple i) (Q.cs.simple j)) →
      ∀ (d u v p : Q.B →₀ ℝ) (k : ℝ), 0 < k → Witness Q I L w d →
      Witness Q I L w u → Witness Q I L w v → p ∈ cl Q.cs L w →
      (∀ a ∈ cl Q.cs L w, a ≠ p → pair Q L d a = 0) → d = u + k • v → d = v := by
  classical
  apply Sortable_induction Q.cs
  · intro w _ _ I _ _ d u v p k hk dd du dv hmem
    rw [cl_nil] at hmem; exact (Finset.notMem_empty _ hmem).elim
  · intro s L w hd ih hn hs I hp hc d u v p k hk dd du dv hm hz he
    have hs' := (FanSelMain.Sortable_cons_pos Q.cs hd).mp hs
    obtain ⟨K, hK⟩ := (prefix_step hp).2
    have e := ih (nodup_append_singleton_of_nodup_cons hn) hs' I.tail
      ⟨K ++ [s], by conv_lhs => rw [hK]; simp only [List.append_assoc]⟩
      (fun i hi j hj => hc i (List.mem_of_mem_tail hi) j (List.mem_of_mem_tail hj)) _ _ _
      (sigmaS Q.cs s p) k hk (witness_rotate hd hn hs hp hc dd) (witness_rotate hd hn hs hp hc du)
      (witness_rotate hd hn hs hp hc dv) (rotate_label hd hs hm) (by
        intro b hb hne
        have hb' : sigmaS Q.cs s b ∈ cl Q.cs (s :: L) w := by
          rw [cl_cons_pos Q.cs hd]; exact Finset.mem_image_of_mem _ hb
        have hbb := sigmaS_invol_aPos Q.cs s (cl_label hs' hb).1
        have hbp : sigmaS Q.cs s b ≠ p := fun e => hne (hbb.symm.trans (congrArg _ e))
        have eq := rotate_eval hd hn hs hb' dd.2.1
        rw [hbb] at eq; exact eq.trans (hz _ hb' hbp)) (by rw [he, map_add, map_smul])
    simpa only [reflect_twice] using congrArg (Q.cs.geometricRepresentation (Q.cs.simple s)) e
  · intro s L w hd ih hn hs I hp hc d u v p k hk dd du dv hm hz he
    have hn' := List.nodup_cons.mp hn
    have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
    have hin : -simpleRoot s ∈ cl Q.cs (s :: L) w := by rw [cl_cons_neg Q.cs hd]; exact Finset.mem_insert_self _ _
    by_cases ep : p = -simpleRoot s
    · subst p
      have ed := head_wall hd hn hs dd hz
      have hI : I = [] := by
        rcases (prefix_step hp).1 with h | ⟨J, rfl⟩
        · exact h
        · exfalso
          rcases dd.1 with ⟨_, hx⟩ | ⟨j, _, ej⟩
          · exact hx s (by simp) ed
          · exact neg_simpleRoot_ne_pos (cs := Q.cs) ⟨Glue.simpleRoot_mem_roots Q.cs s, FanSelS1.isNonneg_single s⟩ j (ed.symm.trans ej)
      have pos {z} (hh : Witness Q I (s :: L) w z) : z ∈ positiveRoots Q.cs := by
        rcases hh.1 with ⟨hz, _⟩ | ⟨j, hj, _⟩
        · exact hz
        · simp [hI] at hj
      rw [ed] at he ⊢
      exact atomic_simple Q s (pos du) (pos dv) hk he
    · have dz := hz _ hin (Ne.symm ep)
      rw [pair_neg_simple_right Q s L d hn'.1] at dz
      have hcoord := DFunLike.congr_fun he s
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, dz] at hcoord
      have u0 := witness_coord hd hn hs du
      have v0 := witness_coord hd hn hs dv
      have vz : v s = 0 := by nlinarith
      have uz : u s = 0 := by linarith [show k * v s = 0 by rw [vz, mul_zero]]
      rw [cl_cons_neg Q.cs hd, Finset.mem_insert] at hm
      apply ih hn'.2 hs' I.tail (prefix_step hp).2
        (fun i hi j hj => hc i (List.mem_of_mem_tail hi) j (List.mem_of_mem_tail hj)) d u v p k hk
        (witness_tail hd hn hs hp dd dz) (witness_tail hd hn hs hp du uz) (witness_tail hd hn hs hp dv vz)
        (hm.resolve_left ep) _ he
      intro b hb hbp
      have hb' : b ∈ cl Q.cs (s :: L) w := by rw [cl_cons_neg Q.cs hd]; exact Finset.mem_insert_of_mem hb
      exact (tail_eval hn'.1 hs' hb d).symm.trans (hz b hb' hbp)

noncomputable def bridgeG (Q : CoxFactor) (i j : Q.B) : ℝ :=
  2 * Q.M.geometricForm (simpleRoot i) (simpleRoot j)

lemma bridge_prepend (Q : CoxFactor) (z b : Q.B →₀ ℝ) (ε : Bool) (V : List Q.B) :
    ∀ U : List Q.B, U.Nodup → (∀ i ∈ U, Q.chi.colour i = ε) →
    pair Q (U ++ V) z b = pair Q V z b - ∑ i ∈ U.toFinset,
      (z i * b i + (∑ j ∈ V.toFinset, bridgeG Q i j * z j) * max (b i) 0) := by
  classical
  intro U
  induction U with
  | nil => simp
  | cons s U ih =>
    intro hn hc
    obtain ⟨hs, hu⟩ := List.nodup_cons.mp hn
    have hcU : ∀ i ∈ U, Q.chi.colour i = ε := fun i hi => hc i (List.mem_cons_of_mem _ hi)
    have hz : (∑ j ∈ (U ++ V).toFinset, bridgeG Q s j * z j) =
        ∑ j ∈ V.toFinset, bridgeG Q s j * z j := by
      symm
      apply Finset.sum_subset
      · intro j hj
        exact List.mem_toFinset.mpr (List.mem_append.mpr (.inr (List.mem_toFinset.mp hj)))
      · intro j hj hjV
        have hjU := (List.mem_append.mp (List.mem_toFinset.mp hj)).resolve_right
          (fun h => hjV (List.mem_toFinset.mpr h))
        have hsj : s ≠ j := fun h => hs (h ▸ hjU)
        simp [bridgeG, commute_simple_form_zero Q.cs hsj
          (Q.chi.comm s j ((hc s List.mem_cons_self).trans (hcU j hjU).symm))]
    change pair Q (U ++ V) z b - z s * b s -
      (∑ j ∈ (U ++ V).toFinset, bridgeG Q s j * z j) * max (b s) 0 = _
    rw [ih hu hcU, hz, List.toFinset_cons, Finset.sum_insert (by simpa using hs)]
    ring

lemma bridge_colour_chart (Q : CoxFactor) (z a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    pair Q (LJ Q.chi Finset.univ) z (tauJ Q.chi Finset.univ true a) =
      (∑ j ∈ (LT Q.chi Finset.univ).toFinset, z j * a j) -
      (∑ i ∈ (LF Q.chi Finset.univ).toFinset, z i * a i) := by
  classical
  let F := LF Q.chi Finset.univ
  let P := LT Q.chi Finset.univ
  let b := tauJ Q.chi Finset.univ true a
  have hf (i : Q.B) : i ∈ F ↔ Q.chi.colour i = false := by simp [F, mem_LF_iff]
  have hp (i : Q.B) : i ∈ P ↔ Q.chi.colour i = true := by simp [P, mem_LT_iff]
  have he : T_PL Q.chi Finset.univ true a = b := T_PL_eq_tauJ Q.chi Finset.univ true
    (by rwa [aPosJ_univ])
  have bf (i : Q.B) (hi : i ∈ F.toFinset) : b i = a i := by
    rw [← he, T_PL_apply]
    simp [(hf i).mp (List.mem_toFinset.mp hi)]
  have bp (j : Q.B) (hj : j ∈ P.toFinset) :
      b j = -a j - ∑ i ∈ F.toFinset, bridgeG Q j i * max (a i) 0 := by
    have hj' := (hp j).mp (List.mem_toFinset.mp hj)
    rw [← he, T_PL_apply]
    simp only [Finset.mem_univ, hj', and_self, ↓reduceIte, true_and]
    congr 1
    symm
    apply Finset.sum_subset
    · intro i hi
      have hh := (hf i).mp (List.mem_toFinset.mp hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by subst i; rw [hj'] at hh; contradiction⟩
    · intro i hi hnot
      have hc : Q.chi.colour i = true := by
        cases h : Q.chi.colour i with
        | false => exact False.elim (hnot (List.mem_toFinset.mpr ((hf i).mpr h)))
        | true => rfl
      simp [bridgeG, commute_simple_form_zero Q.cs (Finset.mem_filter.mp hi).2.symm
        (Q.chi.comm j i (hj'.trans hc.symm))]
  have hP : pair Q P z b = -(∑ j ∈ P.toFinset, z j * b j) := by
    have h := bridge_prepend Q z b true [] P (LT_nodup Q.chi _) (fun i hi => (hp i).mp hi)
    simpa [pair] using h
  have hF := bridge_prepend Q z b false P F (LF_nodup Q.chi _) (fun i hi => (hf i).mp hi)
  change pair Q (F ++ P) z b = (∑ j ∈ P.toFinset, z j * a j) - ∑ i ∈ F.toFinset, z i * a i
  rw [hF, hP]
  have sf : (∑ i ∈ F.toFinset, (z i * b i + (∑ j ∈ P.toFinset, bridgeG Q i j * z j) * max (b i) 0)) =
      (∑ i ∈ F.toFinset, z i * a i) +
      ∑ i ∈ F.toFinset, ∑ j ∈ P.toFinset, bridgeG Q i j * z j * max (a i) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [bf i hi, Finset.sum_mul]
  have sp : (∑ j ∈ P.toFinset, z j * b j) = -(∑ j ∈ P.toFinset, z j * a j) -
      ∑ i ∈ F.toFinset, ∑ j ∈ P.toFinset, bridgeG Q i j * z j * max (a i) 0 := by
    rw [Finset.sum_comm (s := F.toFinset), ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [bp j hj, mul_sub, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : bridgeG Q j i = bridgeG Q i j := by unfold bridgeG; rw [Glue.geometricForm_comm]
    rw [hs]; ring
  rw [sf, sp]; ring

lemma pair_initial (Q : CoxFactor) (z a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    pair Q (LJ Q.chi Finset.univ) (Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ false) z)
      (tauJ Q.chi Finset.univ true a) = 2 * fm Q z (xv Q.chi a) := by
  classical
  let F := (LF Q.chi Finset.univ).toFinset
  let P := (LT Q.chi Finset.univ).toFinset
  let f := prodJ Q.chi Finset.univ false
  let t := prodJ Q.chi Finset.univ true
  let x := xv Q.chi a
  let y := Q.cs.geometricRepresentation f x
  let w := Q.cs.geometricRepresentation f z
  have hf (i : Q.B) : i ∈ F ↔ Q.chi.colour i = false := by simp [F, mem_LF_iff]
  have hp (i : Q.B) : i ∈ P ↔ Q.chi.colour i = true := by simp [P, mem_LT_iff]
  have hy : Q.cs.geometricRepresentation f y = x := by
    dsimp only [y]
    rw [← Module.End.mul_apply, ← map_mul, prodJ_sq, map_one, Module.End.one_apply]
  have haeq : x - Q.cs.geometricRepresentation t y = a := by
    dsimp only [x, y, t, f]
    rw [← Module.End.mul_apply, ← map_mul, prodJ_univ, prodJ_univ, xv_spec]
  have cp (i : Q.B) (hi : i ∈ P) : 2 * Q.M.geometricForm (simpleRoot i) y = a i := by
    have hc := (hp i).mp hi
    have hyx : y i = x i := prodJ_coord_of_ne Q.chi Finset.univ false (by simp [hc]) x
    have he := DFunLike.congr_fun haeq i
    change x i - Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ true) y i = a i at he
    rw [prodJ_coord_of_mem Q.chi _ (Finset.mem_univ _) hc y] at he
    linarith
  have cf (i : Q.B) (hi : i ∈ F) : 2 * Q.M.geometricForm (simpleRoot i) y = -a i := by
    have hc := (hf i).mp hi
    have hty : Q.cs.geometricRepresentation t y i = y i :=
      prodJ_coord_of_ne Q.chi Finset.univ true (by simp [hc]) y
    have hx := DFunLike.congr_fun hy i
    change Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ false) y i = x i at hx
    rw [prodJ_coord_of_mem Q.chi _ (Finset.mem_univ _) hc y] at hx
    have he := DFunLike.congr_fun haeq i
    change x i - Q.cs.geometricRepresentation t y i = a i at he
    rw [hty] at he
    linarith
  have hu : P ∪ F = Finset.univ := by
    ext i; simp only [Finset.mem_union, hp, hf, Finset.mem_univ, iff_true]; cases Q.chi.colour i <;> simp
  have hd : Disjoint P F := Finset.disjoint_left.mpr fun i hi hj =>
    Bool.noConfusion (((hp i).mp hi).symm.trans ((hf i).mp hj))
  rw [bridge_colour_chart Q _ _ ha]
  change (∑ i ∈ P, w i * a i) - (∑ i ∈ F, w i * a i) = 2 * Q.M.geometricForm z x
  have hw : Q.M.geometricForm w y = Q.M.geometricForm z x := by
    dsimp only [w, y]
    rw [Glue.geometricForm_geometricRepresentation]
  rw [← hw, F72.Prim.form_expand, Finset.mul_sum, ← hu, Finset.sum_union hd]
  have h1 : (∑ i ∈ P, 2 * (w i * Q.M.geometricForm (simpleRoot i) y)) = ∑ i ∈ P, w i * a i :=
    Finset.sum_congr rfl fun i hi => by rw [← cp i hi]; ring
  have h2 : (∑ i ∈ F, 2 * (w i * Q.M.geometricForm (simpleRoot i) y)) = -(∑ i ∈ F, w i * a i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      calc 2 * (w i * Q.M.geometricForm (simpleRoot i) y) =
          w i * (2 * Q.M.geometricForm (simpleRoot i) y) := by ring
        _ = _ := by rw [cf i hi]; ring
  rw [h1, h2]; ring

lemma selected_wall_indecomposable (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (a : Q.B →₀ ℝ) (ha : a ∈ C \ T) (u : Q.B →₀ ℝ) (hu : u ∈ positiveRoots Q.cs)
    (v : Q.B →₀ ℝ) (hv : v ∈ positiveRoots Q.cs) (k : ℝ) (hk : 0 < k)
    (huT : ∀ b ∈ T, fm Q u (xv Q.chi b) = 0) (hvT : ∀ b ∈ T, fm Q v (xv Q.chi b) = 0)
    (he : wallRoot Q C a = u + k • v) : wallRoot Q C a = v := by
  classical
  let J : Finset Q.B := Finset.univ
  let L := LJ Q.chi J
  let I := LF Q.chi J
  let f := Q.cs.geometricRepresentation (prodJ Q.chi J false)
  let t := tauJ Q.chi J true
  let d := wallRoot Q C a
  obtain ⟨w, hw, hcl⟩ := cluster_tau_true Q C h.1
  have sub (b) (hb : b ∈ C) : b ∈ aPos Q.cs := (mem_gammaC_iff Q.chi C).mp (Finset.mem_filter.mp h.1).1 |>.1 hb
  have mem (b) (hb : b ∈ C) : t b ∈ cl Q.cs L w := hcl ▸ Finset.mem_image_of_mem t hb
  have witness (z : Q.B →₀ ℝ) (hz : z ∈ positiveRoots Q.cs)
      (hp : ∃ b ∈ C, 0 < fm Q z (xv Q.chi b)) : Witness Q I L w (f z) := by
    obtain ⟨b, hb, hpos⟩ := hp
    refine ⟨orientation_start Q z hz, ?_, t b, mem b hb, ?_⟩
    · intro j hj
      exact (hj (List.mem_toFinset.mp (by rw [show L.toFinset = J from LJ_toFinset _ _]; exact Finset.mem_univ _))).elim
    · exact (pair_initial Q z b (sub b hb)).symm ▸ (mul_pos (by norm_num : (0 : ℝ) < 2) hpos)
  obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
  have spec := wallRoot_spec Q C h.1 a haC
  have wp (z : Q.B →₀ ℝ) (hz : z ∈ positiveRoots Q.cs) (hzT : ∀ b ∈ T, fm Q z (xv Q.chi b) = 0) :
      Witness Q I L w (f z) := by
    obtain ⟨b, hb, hpos⟩ := positive_somewhere Q h hz hzT
    exact witness z hz ⟨b, (Finset.mem_sdiff.mp hb).1, hpos⟩
  have eq := chart_atomic Q L w (LJ_nodup Q.chi J) hw I ⟨LT Q.chi J, rfl⟩
    (fun i hi j hj => Q.chi.comm i j (((mem_LF_iff Q.chi J i).mp hi).2.trans ((mem_LF_iff Q.chi J j).mp hj).2.symm))
    (f d) (f u) (f v) (t a) k hk (witness d spec.1 ⟨a, haC, h.2.2 a haC haT⟩)
    (wp u hu huT) (wp v hv hvT) (mem a haC) (by
      intro y hy hyne
      rw [← hcl] at hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [pair_initial Q d b (sub b hb)]
      change 2 * fm Q (wallRoot Q C a) _ = 0
      rw [spec.2.1 b hb (fun e => hyne (congrArg t e)), mul_zero]) (by
        dsimp only [d]; rw [he, map_add, map_smul])
  have cancel (z) : f (f z) = z := by
    dsimp only [f]; rw [← Module.End.mul_apply, ← map_mul, prodJ_sq, map_one, Module.End.one_apply]
  simpa only [cancel] using congrArg f eq

end FanLemmaSAux

/-- the walls of `σ_{C_T}` through `σ_T` are the canonical
simple roots of `Q_T = Stab(σ_T)`: every positive root orthogonal to `σ_T` is a nonnegative combination of the wall
roots of `C_T` opposite the vertices `a ∈ C_T \ T`. -/
theorem lemmaS (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (h : IsSel Q T C)
    (β : Q.B →₀ ℝ) (hβ : β ∈ positiveRoots Q.cs) (hperp : ∀ a ∈ T, fm Q β (xv Q.chi a) = 0) :
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ β = ∑ a ∈ C \ T, c a • wallRoot Q C a := by
  exact FanLemmaSAux.nonnegative_coordinates Q T C h β hβ hperp (FanLemmaSAux.selected_wall_indecomposable Q T C h)

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FanOrderAux

abbrev V (Q : CoxFactor) := Q.B →₀ ℝ

def Supported (Q : CoxFactor) (f : V Q → ℝ) : Prop :=
  ∀ C ∈ clusters Q, ∃ l : V Q →ₗ[ℝ] ℝ,
    (∀ a ∈ aPos Q.cs, l a ≤ f a) ∧ ∀ a ∈ C, l a = f a

def DC (Q : CoxFactor) (f : V Q → ℝ) : Prop :=
  ∃ g h : V Q → ℝ, Supported Q g ∧ Supported Q h ∧ ∀ a ∈ aPos Q.cs, f a = g a - h a

variable {Q : CoxFactor} {f g : V Q → ℝ}

lemma supported_lin (l : V Q →ₗ[ℝ] ℝ) : Supported Q l :=
  fun _ _ => ⟨l, fun _ _ => le_rfl, fun _ _ => rfl⟩

lemma supported_add (hf : Supported Q f) (hg : Supported Q g) :
    Supported Q (fun a => f a + g a) := by
  intro C hC
  obtain ⟨l, hl, el⟩ := hf C hC
  obtain ⟨m, hm, em⟩ := hg C hC
  exact ⟨l + m, fun a ha => add_le_add (hl a ha) (hm a ha),
    fun a ha => congrArg₂ (· + ·) (el a ha) (em a ha)⟩

lemma supported_mul (hf : Supported Q f) (r : ℝ) (hr : 0 ≤ r) :
    Supported Q (fun a => r * f a) := by
  intro C hC
  obtain ⟨l, hl, el⟩ := hf C hC
  exact ⟨r • l, fun a ha => mul_le_mul_of_nonneg_left (hl a ha) hr,
    fun a ha => congrArg (r * ·) (el a ha)⟩

lemma dc_congr (hf : DC Q f) (he : ∀ a ∈ aPos Q.cs, g a = f a) : DC Q g := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  exact ⟨u, v, hu, hv, fun a ha => (he a ha).trans (e a ha)⟩

lemma dc_lin (l : V Q →ₗ[ℝ] ℝ) : DC Q l :=
  ⟨l, 0, supported_lin l, supported_lin (0 : V Q →ₗ[ℝ] ℝ), fun _ _ => (sub_zero _).symm⟩

lemma dc_neg (hf : DC Q f) : DC Q (fun a => -f a) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  exact ⟨v, u, hv, hu, fun a ha => by dsimp only; rw [e a ha]; ring⟩

lemma dc_add (hf : DC Q f) (hg : DC Q g) : DC Q (fun a => f a + g a) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  obtain ⟨u', v', hu', hv', e'⟩ := hg
  exact ⟨_, _, supported_add hu hu', supported_add hv hv', fun a ha => by
    dsimp only; rw [e a ha, e' a ha]; ring⟩

lemma dc_mul (r : ℝ) (hf : DC Q f) : DC Q (fun a => r * f a) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  rcases le_total 0 r with hr | hr
  · exact ⟨_, _, supported_mul hu r hr, supported_mul hv r hr, fun a ha => by
      dsimp only; rw [e a ha]; ring⟩
  · exact ⟨_, _, supported_mul hv (-r) (neg_nonneg.mpr hr), supported_mul hu (-r) (neg_nonneg.mpr hr),
      fun a ha => by dsimp only; rw [e a ha]; ring⟩

lemma dc_sum {ι : Type*} (s : Finset ι) (u : ι → V Q → ℝ) (hu : ∀ i ∈ s, DC Q (u i)) :
    DC Q (fun a => ∑ i ∈ s, u i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact dc_lin (0 : V Q →ₗ[ℝ] ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact dc_add (hu i (Finset.mem_insert_self ..)) (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

def Coherent (Q : CoxFactor) (f : V Q → ℝ) : Prop :=
  ∀ C ∈ clusters Q, (∀ a ∈ C, 0 ≤ f a) ∨ (∀ a ∈ C, f a ≤ 0)

lemma dc_max (hf : DC Q f) (hs : Coherent Q f) : DC Q (fun a => max (f a) 0) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  refine ⟨fun a => max (u a) (v a), v, ?_, hv, fun a ha => ?_⟩
  · intro C hC
    have hsub := ((gammaC_mem_iff Q.chi C).mp (Finset.mem_filter.mp hC).1).1
    rcases hs C hC with hp | hn
    · obtain ⟨l, hl, el⟩ := hu C hC
      exact ⟨l, fun a ha => (hl a ha).trans (le_max_left ..), fun a ha => by
        dsimp only; rw [el a ha, max_eq_left]; linarith [hp a ha, e a (hsub ha)]⟩
    · obtain ⟨l, hl, el⟩ := hv C hC
      exact ⟨l, fun a ha => (hl a ha).trans (le_max_right ..), fun a ha => by
        dsimp only; rw [el a ha, max_eq_right]; linarith [hn a ha, e a (hsub ha)]⟩
  · dsimp only; rw [e a ha]
    rcases le_total (u a) (v a) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left h]

lemma sign_coord (χ : Bicolouring Q.cs) {C : Finset (V Q)} (hC : C ∈ gammaC χ) (i : Q.B) :
    (∀ a ∈ C, 0 ≤ a i) ∨ (∀ a ∈ C, a i ≤ 0) := by
  classical
  obtain ⟨hsub, hcomp⟩ := (gammaC_mem_iff χ C).mp hC
  by_cases hi : -simpleRoot i ∈ C
  · right; intro a ha
    by_cases e : a = -simpleRoot i
    · simp [e, simpleRoot]
    have hab := (FanSelMain.CompatJ_univ_iff_Compat χ (hsub hi) (hsub ha)).mpr
      (hcomp _ hi _ ha (Ne.symm e))
    exact (FanSelMain.compatJ_neg_simple χ Finset.univ (Finset.mem_univ i)
      (by rw [FanSelMain.aPosJ_univ]; exact hsub ha) hab).le
  · left; intro a ha
    rcases (aPos_mem_iff a).mp (hsub ha) with h | ⟨j, rfl⟩
    · exact h.2 i
    · have hne : i ≠ j := fun e => hi (e ▸ ha)
      simp [simpleRoot, Finsupp.single_eq_of_ne hne]

lemma coherent_image (χ : Bicolouring Q.cs) (p : V Q → V Q)
    (hp : ∀ C ∈ clusters Q, C.image p ∈ gammaC χ) (i : Q.B) :
    Coherent Q (fun a => p a i) := by
  intro C hC
  rcases sign_coord χ (hp C hC) i with h | h
  · exact Or.inl fun a ha => h _ (Finset.mem_image_of_mem _ ha)
  · exact Or.inr fun a ha => h _ (Finset.mem_image_of_mem _ ha)

lemma half_step (χ : Bicolouring Q.cs) (p : V Q → V Q)
    (ha : ∀ a ∈ aPos Q.cs, p a ∈ aPos Q.cs)
    (hc : ∀ C ∈ clusters Q, C.image p ∈ gammaC χ)
    (hd : ∀ i, DC Q (fun a => p a i)) (i : Q.B) :
    DC Q (fun a => sigmaMinus χ (p a) i) := by
  classical
  let S := Finset.univ.filter (fun j : Q.B => j ∈ (Finset.univ : Finset Q.B) ∧ j ≠ i)
  have hform (a : V Q) (ham : a ∈ aPos Q.cs) :
      sigmaMinus χ (p a) = FanSelMain.T_PL χ Finset.univ false (p a) := by
    rw [FanSelMain.T_PL_eq_tauJ χ Finset.univ false (by rw [FanSelMain.aPosJ_univ]; exact ha a ham)]
    simp [sigmaMinus, FanSelMain.tauJ, FanSelMain.prodJ_univ]
  by_cases hi : χ.colour i = false
  · have hsum := dc_sum S (fun j a => 2 * Q.M.geometricForm (simpleRoot i) (simpleRoot j) * max (p a j) 0)
      (fun j _ => dc_mul _ (dc_max (hd j) (coherent_image χ p hc j)))
    apply dc_congr (dc_add (dc_neg (hd i)) (dc_neg hsum))
    intro a ham
    rw [hform a ham, FanSelMain.T_PL_apply]
    simp [hi, S, sub_eq_add_neg]
  · apply dc_congr (hd i)
    intro a ham
    rw [hform a ham, FanSelMain.T_PL_apply]
    simp [hi]

lemma iterate_image (Q : CoxFactor) (k : ℕ) (C : Finset (V Q)) (hC : C ∈ clusters Q) :
    C.image (Rphi Q.chi)^[k] ∈ clusters Q := by
  induction k with
  | zero => simpa using hC
  | succ k ih =>
    have he : (Rphi Q.chi)^[k + 1] = Rphi Q.chi ∘ (Rphi Q.chi)^[k] :=
      funext (Function.iterate_succ_apply' _ _)
    simpa only [he, Finset.image_image] using Rphi_clusters Q ih

lemma dc_iterate (Q : CoxFactor) (k : ℕ) (i : Q.B) :
    DC Q (fun a => ((Rphi Q.chi)^[k] a) i) := by
  induction k generalizing i with
  | zero => exact dc_lin (Finsupp.lapply i)
  | succ k ih =>
    let p := (Rphi Q.chi)^[k]
    have ha : ∀ a ∈ aPos Q.cs, p a ∈ aPos Q.cs := fun _ h => Rphi_iter_mem_aPos Q.chi k h
    have hc : ∀ C ∈ clusters Q, C.image p ∈ gammaC Q.chi := fun C hC =>
      (Finset.mem_filter.mp (iterate_image Q k C hC)).1
    have hb : ∀ a ∈ aPos Q.cs, sigmaMinus Q.chi (p a) ∈ aPos Q.cs :=
      fun a h => sigmaMinus_mem_aPos Q.chi (ha a h)
    have he := half_step (flipBicolouring Q.chi) (fun a => sigmaMinus Q.chi (p a)) hb
      (fun C hC => by simpa [Finset.image_image, Function.comp_def] using sigmaMinus_gammaC Q.chi (hc C hC))
      (half_step Q.chi p ha hc ih) i
    exact dc_congr he fun a h => by
      rw [Function.iterate_succ_apply', Rphi_eq_sigma Q.chi (ha a h)]

lemma dc_indicator (r : V Q) (hr : r ∈ aPos Q.cs) :
    DC Q (fun a => if a = r then 1 else 0) := by
  classical
  obtain ⟨k, i, hi⟩ := (F49.rot_neg Q.cs Q.chi).1 r hr
  let p := (Rphi Q.chi)^[k]
  have hc := coherent_image Q.chi p
    (fun C hC => (Finset.mem_filter.mp (iterate_image Q k C hC)).1) i
  have hs : Coherent Q (fun a => -p a i) := by
    intro C hC
    rcases hc C hC with h | h
    · exact Or.inr fun a ha => neg_nonpos.mpr (h a ha)
    · exact Or.inl fun a ha => neg_nonneg.mpr (h a ha)
  apply dc_congr (dc_max (dc_neg (dc_iterate Q k i)) hs)
  intro a ha
  change (if a = r then 1 else 0) = max (-(p a i)) 0
  have he : p r = -simpleRoot i := hi
  by_cases har : a = r
  · subst a; simp [he, simpleRoot]
  · rw [if_neg har, max_eq_right]
    apply neg_nonpos.mpr
    have hpa : p a ∈ aPos Q.cs := Rphi_iter_mem_aPos Q.chi k ha
    rcases (aPos_mem_iff (p a)).mp hpa with hp | ⟨j, hj⟩
    · exact hp.2 i
    · have hij : i ≠ j := by
        rintro rfl
        exact har (Rphi_iter_injOn_aPos Q.chi k ha hr (hj.trans he.symm))
      simp [hj, simpleRoot, Finsupp.single_eq_of_ne hij]

lemma coeff_exists (Q : CoxFactor) (hn : 0 < Fintype.card Q.B) (p : V Q)
    (hp : ∀ β ∈ positiveRoots Q.cs, 0 < fm Q β p) :
    ∃ (q : V Q) (d : Finset (V Q) → V Q → ℝ),
      (∀ C ∈ clusters Q, q = ∑ a ∈ C, d C a • a) ∧
      ∀ T C, IsSel Q T C → ∀ a ∈ C, a ∉ T → 0 < d C a := by
  classical
  let e := FanSelMain.xvEquiv Q.chi
  let q := e.symm p
  have hex (C : Finset (V Q)) : ∃ d : V Q → ℝ,
      C ∈ clusters Q → p = ∑ a ∈ C, d a • xv Q.chi a := by
    by_cases hC : C ∈ clusters Q
    · have hsp := cluster_xv_span_top Q hn C hC
      have hm : p ∈ Submodule.span ℝ ((C.image (xv Q.chi) : Finset (V Q)) : Set (V Q)) := by
        rw [Finset.coe_image, hsp]; exact Submodule.mem_top
      obtain ⟨g, hg⟩ := mem_span_finset_exists_fun _ hm
      have hinj : Set.InjOn (xv Q.chi) C := fun _ _ _ _ hh => e.injective hh
      exact ⟨fun a => g (xv Q.chi a), fun _ => by rwa [Finset.sum_image hinj] at hg⟩
    · exact ⟨0, fun hc => (hC hc).elim⟩
  choose d hd using hex
  refine ⟨q, d, fun C hC => ?_, fun T C hs a ha haT => ?_⟩
  · apply e.injective
    rw [show e q = p from e.apply_symm_apply p, map_sum]
    simp only [map_smul]
    change p = ∑ a ∈ C, d C a • xv Q.chi a
    exact hd C hC
  · have hw := wallRoot_spec Q C hs.1 a ha
    have hpos := hp _ hw.1
    change 0 < Q.M.geometricForm (wallRoot Q C a) p at hpos
    rw [hd C hs.1, map_sum, Finset.sum_eq_single_of_mem a ha] at hpos
    · rw [map_smul, smul_eq_mul] at hpos
      exact pos_of_mul_pos_left hpos (hs.2.2 a ha haT).le
    · intro b hb hba
      have hz : Q.M.geometricForm (wallRoot Q C a) (xv Q.chi b) = 0 := hw.2.1 b hb hba
      rw [map_smul, smul_eq_mul, hz, mul_zero]

noncomputable def score (d : Finset (V Q) → V Q → ℝ) (C : Finset (V Q)) (f : V Q → ℝ) :=
  ∑ a ∈ C, d C a * f a

lemma score_sub {d : Finset (V Q) → V Q → ℝ} {C : Finset (V Q)} (hC : C ∈ clusters Q)
    {u v f : V Q → ℝ} (he : ∀ a ∈ aPos Q.cs, f a = u a - v a) :
    score d C f = score d C u - score d C v := by
  unfold score
  rw [← Finset.sum_sub_distrib]
  have hsub := ((gammaC_mem_iff Q.chi C).mp (Finset.mem_filter.mp hC).1).1
  exact Finset.sum_congr rfl fun a ha => by rw [he a (hsub ha), mul_sub]

def Dominates (d : Finset (V Q) → V Q → ℝ) (C D : Finset (V Q)) : Prop :=
  ∀ f, Supported Q f → score d D f ≤ score d C f

lemma dominates_sel {q : V Q} {d : Finset (V Q) → V Q → ℝ}
    (hq : ∀ C ∈ clusters Q, q = ∑ a ∈ C, d C a • a)
    (hd : ∀ T C, IsSel Q T C → ∀ a ∈ C, a ∉ T → 0 < d C a)
    {T C D : Finset (V Q)} (hs : IsSel Q T C) (hD : D ∈ clusters Q) (hTD : T ⊆ D) :
    Dominates d C D := by
  intro f hf
  obtain ⟨l, hl, el⟩ := hf D hD
  have hlin (E : Finset (V Q)) (hE : E ∈ clusters Q) : score d E l = l q := by
    rw [hq E hE, map_sum]; simp [score, map_smul]
  calc score d D f = score d D l := Finset.sum_congr rfl fun a ha => by rw [el a ha]
       _ = score d C l := (hlin D hD).trans (hlin C hs.1).symm
       _ ≤ score d C f := by
         apply Finset.sum_le_sum
         intro a ha
         by_cases hat : a ∈ T
         · rw [el a (hTD hat)]
         · have hsub := ((gammaC_mem_iff Q.chi C).mp (Finset.mem_filter.mp hs.1).1).1
           exact mul_le_mul_of_nonneg_left (hl a (hsub ha)) (hd T C hs a ha hat).le

lemma rank_of_coeff (Q : CoxFactor) (q : V Q) (d : Finset (V Q) → V Q → ℝ)
    (hq : ∀ C ∈ clusters Q, q = ∑ a ∈ C, d C a • a)
    (hd : ∀ T C, IsSel Q T C → ∀ a ∈ C, a ∉ T → 0 < d C a) :
    ∃ ρ, IsClRank Q ρ := by
  classical
  let upper := fun C => (clusters Q).filter fun E => Dominates d E C
  refine ⟨fun C => (upper C).card, fun T hT D hD hTD hne => ?_⟩
  let C := sel Q T
  have hs : IsSel Q T C := sel_spec Q T hT
  have hCD := dominates_sel hq hd hs hD hTD
  have hnot : ¬Dominates d D C := by
    intro hDC
    have hmiss : ¬ C ⊆ D := by
      intro hh
      apply hne
      apply (Finset.eq_of_subset_of_card_le hh _).symm
      exact ((clusters_mem_iff Q D).mp hD).2.le.trans ((clusters_mem_iff Q C).mp hs.1).2.ge
    obtain ⟨r, hr, hrD⟩ := Finset.not_subset.mp hmiss
    have hrT : r ∉ T := fun hh => hrD (hTD hh)
    have hrA := ((gammaC_mem_iff Q.chi C).mp (Finset.mem_filter.mp hs.1).1).1 hr
    obtain ⟨u, v, hu, hv, he⟩ := dc_indicator r hrA
    have ee (f : V Q → ℝ) (hf : Supported Q f) := le_antisymm (hDC f hf) (hCD f hf)
    have eqs := (score_sub hs.1 he).trans ((congrArg₂ (· - ·) (ee u hu) (ee v hv)).trans
      (score_sub hD he).symm)
    simp [score, hr, hrD] at eqs
    exact (hd T C hs r hr hrT).ne' eqs
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro E he
    obtain ⟨hE, hEC⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hE, fun f hf => (hCD f hf).trans (hEC f hf)⟩
  · intro ee
    have hm : D ∈ upper D := Finset.mem_filter.mpr ⟨hD, fun _ _ => le_rfl⟩
    rw [← ee] at hm
    exact hnot (Finset.mem_filter.mp hm).2

end FanOrderAux

/-- `ψ(v_C) = (v_C, p_0)` on the associahedron, or `N(C)`: a cluster rank
compatible with the selection exists. -/
theorem clRank_exists (Q : CoxFactor) : ∃ ρ, IsClRank Q ρ := by
  classical
  by_cases hn : 0 < Fintype.card Q.B
  · obtain ⟨p, _, hp⟩ := FanSelMain.p0_exists Q
    obtain ⟨q, d, hq, hd⟩ := FanOrderAux.coeff_exists Q hn p hp
    exact FanOrderAux.rank_of_coeff Q q d hq hd
  · refine ⟨fun _ => 0, fun T hT C hC _ hne => ?_⟩
    exfalso
    apply hne
    have empty (D) (hD : D ∈ clusters Q) : D = ∅ := Finset.card_eq_zero.mp (by
      rw [((clusters_mem_iff Q D).mp hD).2]; omega)
    rw [empty C hC, empty _ (sel_spec Q T hT).1]

theorem clRank_spec (Q : CoxFactor) : IsClRank Q (clRank Q) :=
  Classical.epsilon_spec (clRank_exists Q)

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem umin_spec (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) :
    umin Q s ∈ cosetOf Q s ∧ ∀ w ∈ cosetOf Q s, Q.cs.length (umin Q s) ≤ Q.cs.length w := by
  classical
  have hne : (cosetOf Q s).Nonempty := by
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    refine ⟨p.2, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
    rfl
  rcases hne with ⟨w₀, hw₀⟩
  have hex : ∃ n : ℕ, ∃ u ∈ cosetOf Q s, Q.cs.length u = n := ⟨Q.cs.length w₀, w₀, hw₀, rfl⟩
  rcases Nat.find_spec hex with ⟨u, hu, hlen⟩
  have hmin : u ∈ cosetOf Q s ∧ ∀ w ∈ cosetOf Q s, Q.cs.length u ≤ Q.cs.length w := by
    refine ⟨hu, fun w hw => ?_⟩
    rw [hlen]
    exact Nat.find_min' hex ⟨w, hw, rfl⟩
  exact Classical.epsilon_spec (p := fun u => u ∈ cosetOf Q s ∧ ∀ w ∈ cosetOf Q s, Q.cs.length u ≤ Q.cs.length w) ⟨u, hmin⟩

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

lemma geometricForm_simpleRoot_self_cmp {B : Type} (M : CoxeterMatrix B) (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := by
  simp [CoxeterMatrix.geometricForm, simpleRoot]

lemma root_ne_zero' {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) : γ ≠ 0 := by
  rcases hγ with ⟨u, i, rfl⟩
  intro h0
  have h1 : (CoxeterSystem.geometricRepresentation cs u⁻¹)
      ((CoxeterSystem.geometricRepresentation cs u) (simpleRoot i)) = 0 := by
    rw [h0, map_zero]
  have h2 : (CoxeterSystem.geometricRepresentation cs u⁻¹)
      ((CoxeterSystem.geometricRepresentation cs u) (simpleRoot i)) = simpleRoot i := by
    change ((CoxeterSystem.geometricRepresentation cs u⁻¹ *
        CoxeterSystem.geometricRepresentation cs u) (simpleRoot i)) = simpleRoot i
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have h3 : simpleRoot i = (0 : B →₀ ℝ) := h2.symm.trans h1
  have h4 := congrArg (fun f : B →₀ ℝ ↦ f i) h3
  simp [simpleRoot] at h4

lemma root_dichotomy' {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) :
    IsNonneg γ ∨ F9.IsNonpos γ := by
  rcases hγ with ⟨u, i, rfl⟩
  rcases CoxeterSystem.length_mul_simple cs u i with hlt | hgt
  · left
    exact Glue.nonneg_of_length_lt cs u i (by omega)
  · right
    exact F9.Glue.nonpos_of_length_gt cs u i (by omega)

lemma exists_right_descent_of_length_pos {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} (hw : 0 < cs.length w) :
    ∃ j : B, cs.length (w * cs.simple j) + 1 = cs.length w := by
  have hne : w ≠ 1 := fun h1 ↦ by simp [h1] at hw
  obtain ⟨j, hj⟩ := CoxeterSystem.exists_rightDescent_of_ne_one cs hne
  exact ⟨j, (cs.isRightDescent_iff).mp hj⟩

lemma length_mul_lt_of_isNonpos {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W), cs.length w = n → ∀ {β t : _},
      β ∈ positiveRoots cs → IsRootReflection cs β t →
      F9.IsNonpos ((CoxeterSystem.geometricRepresentation cs) w β) →
      cs.length (w * t) < cs.length w := by
  intro n
  induction n with
  | zero =>
    intro w hw0 β t hβ _ hnp
    have hw1 : w = 1 := (cs.length_eq_zero_iff).mp hw0
    subst hw1
    have hnp1 : F9.IsNonpos β := by simpa [map_one] using hnp
    have hzero : β = 0 := Finsupp.ext fun b ↦ le_antisymm (hnp1 b) (hβ.2 b)
    exact absurd hzero (root_ne_zero' cs hβ.1)
  | succ n ih =>
    intro w hwn β t hβ ht hnp
    have hwpos : 0 < cs.length w := by omega
    obtain ⟨j, hj⟩ := exists_right_descent_of_length_pos cs hwpos
    set w' := w * cs.simple j
    have hw' : cs.length w' = n := by dsimp [w'] at *; omega
    set β' := (CoxeterSystem.geometricRepresentation cs (cs.simple j)) β
    set t' := cs.simple j * t * cs.simple j
    have hβ'_roots : β' ∈ roots cs := Glue.geometricRepresentation_mem_roots cs (cs.simple j) hβ.1
    have ht' : IsRootReflection cs β' t' := by
      rcases ht with ⟨u, i, hu, rfl⟩
      refine ⟨cs.simple j * u, i, ?_, ?_⟩
      · rw [map_mul]
        change (CoxeterSystem.geometricRepresentation cs (cs.simple j))
            ((CoxeterSystem.geometricRepresentation cs u) (simpleRoot i)) = β'
        rw [hu]
      · simp only [t', mul_inv_rev, cs.inv_simple, mul_assoc]
    have hβ'_apply : β' = β - (2 * CoxeterMatrix.geometricForm M (simpleRoot j) β) • simpleRoot j :=
      Glue.geometricRepresentation_simple_apply cs j β
    by_cases hother : ∃ k : B, k ≠ j ∧ 0 < β k
    · obtain ⟨k, hkj, hkpos⟩ := hother
      have hkpos' : 0 < β' k := by
        rw [hβ'_apply, Finsupp.sub_apply, Finsupp.smul_apply]
        simp [simpleRoot, Ne.symm hkj, hkpos]
      have hnot_np : ¬ F9.IsNonpos β' := fun h ↦ not_lt_of_ge (h k) hkpos'
      have hnn' : IsNonneg β' := (root_dichotomy' cs hβ'_roots).resolve_right hnot_np
      have hnp' : F9.IsNonpos ((CoxeterSystem.geometricRepresentation cs w') β') := by
        have heq : (CoxeterSystem.geometricRepresentation cs w') β' =
            (CoxeterSystem.geometricRepresentation cs w) β := by
          change (CoxeterSystem.geometricRepresentation cs (w * cs.simple j) *
              CoxeterSystem.geometricRepresentation cs (cs.simple j)) β = _
          rw [← map_mul, cs.simple_mul_simple_cancel_right]
        rwa [heq]
      have hlt' : cs.length (w' * t') < cs.length w' := ih w' hw' ⟨hβ'_roots, hnn'⟩ ht' hnp'
      have hwt_eq : w * t = (w' * t') * cs.simple j := by
        dsimp [w', t']
        have hs1 : w * cs.simple j * cs.simple j = w := cs.simple_mul_simple_cancel_right j
        have hs2 : cs.simple j * t * cs.simple j * cs.simple j = cs.simple j * t :=
          cs.simple_mul_simple_cancel_right j
        calc w * t
            = w * cs.simple j * cs.simple j * t := by rw [hs1]
          _ = w * cs.simple j * (cs.simple j * t) := by simp only [mul_assoc]
          _ = w * cs.simple j * (cs.simple j * t * cs.simple j * cs.simple j) := by rw [hs2]
          _ = w * cs.simple j * (cs.simple j * t * cs.simple j) * cs.simple j := by simp only [mul_assoc]
      rw [hwt_eq]
      rcases CoxeterSystem.length_mul_simple cs (w' * t') j with h1 | h2 <;> omega
    · push Not at hother
      have hβ_eq : β = β j • simpleRoot j := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [simpleRoot]
        · have hle : β k ≤ 0 := hother k hkj
          have hge : 0 ≤ β k := hβ.2 k
          simp [simpleRoot, Ne.symm hkj, le_antisymm hle hge]
      have hfm1 : CoxeterMatrix.geometricForm M β β = 1 := by
        rcases ht with ⟨u, i, hu, _⟩
        rw [← hu, Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self_cmp]
      have hfm2 : CoxeterMatrix.geometricForm M β β = β j * β j := by
        conv_lhs => rw [hβ_eq]
        simp [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self_cmp]
      have hβj1 : β j = 1 := by
        have hsq : β j * β j = 1 := hfm2.symm.trans hfm1
        have hnnj : 0 ≤ β j := hβ.2 j
        nlinarith
      have hβ_simp : β = simpleRoot j := by
        rw [hβ_eq, hβj1, one_smul]
      have hact_eq : ∀ v : B →₀ ℝ,
          (CoxeterSystem.geometricRepresentation cs t) v =
          (CoxeterSystem.geometricRepresentation cs (cs.simple j)) v := by
        intro v
        rcases ht with ⟨u, i, hu, rfl⟩
        rw [Glue.geometricRepresentation_conj_apply, hu, hβ_simp,
            Glue.geometricRepresentation_simple_apply]
      have hrep_eq : CoxeterSystem.geometricRepresentation cs t =
          CoxeterSystem.geometricRepresentation cs (cs.simple j) := LinearMap.ext hact_eq
      have ht_eq : t = cs.simple j := Glue.geometricRepresentation_injective cs hrep_eq
      rw [ht_eq]
      dsimp [w'] at hj
      omega

/-- a shortest coset element `w` of a face `s` maps every positive root
orthogonal to the points of `s`'s roots to a positive root (else `w t_β` is shorter and in the coset). -/
theorem min_pos (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) (w : Q.G)
    (hw : w ∈ cosetOf Q s) (hmin : ∀ w' ∈ cosetOf Q s, Q.cs.length w ≤ Q.cs.length w') (β : Q.B →₀ ℝ)
    (hβ : β ∈ positiveRoots Q.cs) (hperp : ∀ v ∈ s, fm Q β (xv Q.chi v.root) = 0) :
    IsNonneg (act' Q w β) := by
  let _ := hs
  have hact_roots : act' Q w β ∈ roots Q.cs :=
    Glue.geometricRepresentation_mem_roots Q.cs w hβ.1
  rcases root_dichotomy' Q.cs hact_roots with hpos | hneg
  · exact hpos
  · exfalso
    set t := rootRefl Q.cs β
    have ht : IsRootReflection Q.cs β t := F48.RootApi.isRootReflection_rootRefl Q.cs hβ.1
    have hwt_mem : w * t ∈ cosetOf Q s := by
      intro v hv
      have hmul : act' Q (w * t) (xv Q.chi v.root) =
          act' Q w (act' Q t (xv Q.chi v.root)) := by
        dsimp [act']
        rw [map_mul]
        rfl
      have ht_fix : act' Q t (xv Q.chi v.root) = xv Q.chi v.root := by
        dsimp [act', t]
        rw [F44.Vert.rootRefl_apply Q.cs hβ.1]
        have hp : fm Q β (xv Q.chi v.root) = 0 := hperp v hv
        change xv Q.chi v.root - (2 * fm Q β (xv Q.chi v.root)) • β = xv Q.chi v.root
        rw [hp, mul_zero, zero_smul, sub_zero]
      rw [hmul, ht_fix]
      exact hw v hv
    have hle : Q.cs.length w ≤ Q.cs.length (w * t) := hmin (w * t) hwt_mem
    have hlt : Q.cs.length (w * t) < Q.cs.length w :=
      length_mul_lt_of_isNonpos Q.cs (Q.cs.length w) w rfl hβ ht hneg
    omega

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

lemma act'_mul (Q : CoxFactor) (w₁ w₂ : Q.G) (v : Q.B →₀ ℝ) :
    act' Q (w₁ * w₂) v = act' Q w₁ (act' Q w₂ v) := by
  dsimp [act']
  rw [map_mul]
  rfl

lemma act'_one (Q : CoxFactor) (v : Q.B →₀ ℝ) : act' Q 1 v = v := by
  dsimp [act']
  simp

lemma act'_simple (Q : CoxFactor) (i : Q.B) (v : Q.B →₀ ℝ) :
    act' Q (Q.cs.simple i) v = v - (2 * fm Q (simpleRoot i) v) • simpleRoot i :=
  Glue.geometricRepresentation_simple_apply Q.cs i v

lemma act'_simple_self (Q : CoxFactor) (i : Q.B) :
    act' Q (Q.cs.simple i) (simpleRoot i) = - simpleRoot i := by
  rw [act'_simple]
  have h1 : fm Q (simpleRoot i) (simpleRoot i) = 1 := geometricForm_simpleRoot_self_cmp Q.M i
  rw [h1]
  module

lemma neg_mem_roots' {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : -β ∈ roots cs := by
  rcases hβ with ⟨w, i, rfl⟩
  refine ⟨w * cs.simple i, i, ?_⟩
  rw [map_mul]
  change (CoxeterSystem.geometricRepresentation cs w)
      ((CoxeterSystem.geometricRepresentation cs (cs.simple i)) (simpleRoot i)) =
    -((CoxeterSystem.geometricRepresentation cs w) (simpleRoot i))
  rw [Glue.geometricRepresentation_simple_apply, geometricForm_simpleRoot_self_cmp]
  have hneg : simpleRoot i - (2 * (1 : ℝ)) • simpleRoot i = -simpleRoot i := by module
  rw [hneg, map_neg]

lemma simpleRoot_mem_positiveRoots' {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ positiveRoots cs := by
  refine ⟨⟨1, i, by simp⟩, fun k => ?_⟩
  by_cases h : k = i
  · subst h; simp [simpleRoot]
  · simp [simpleRoot, Ne.symm h]

lemma finsupp_sum_apply {B ι : Type*} (s : Finset ι) (f : ι → B →₀ ℝ) (k : B) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  simp

lemma finsupp_eq_sum_simpleRoot {B : Type} [Fintype B] (u : B →₀ ℝ) :
    u = ∑ i : B, u i • simpleRoot i := by
  classical
  ext k
  rw [finsupp_sum_apply]
  simp [simpleRoot, Finsupp.single_apply]

lemma finsupp_eq_sum_simpleRoot_of_supp {B : Type} [Fintype B] [DecidableEq B]
    {J : Finset B} {u : B →₀ ℝ} (hu : ∀ i ∉ J, u i = 0) :
    u = ∑ i ∈ J, u i • simpleRoot i := by
  conv_lhs => rw [finsupp_eq_sum_simpleRoot u]
  symm
  apply Finset.sum_subset (Finset.subset_univ J)
  intro i _ hiJ
  rw [hu i hiJ, zero_smul]

def paraSubgroup (Q : CoxFactor) (J : Finset Q.B) : Subgroup Q.G :=
  Subgroup.closure (Q.cs.simple '' (J : Set Q.B))

lemma paraSubgroup_mono (Q : CoxFactor) {J₁ J₂ : Finset Q.B} (hJ : J₁ ⊆ J₂) :
    paraSubgroup Q J₁ ≤ paraSubgroup Q J₂ := by
  apply Subgroup.closure_mono
  exact Set.image_mono hJ

lemma paraSubgroup_univ (Q : CoxFactor) : paraSubgroup Q Finset.univ = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hlen : ∀ (n : ℕ) (w : Q.G), Q.cs.length w = n → w ∈ paraSubgroup Q Finset.univ := by
    intro n
    induction n with
    | zero =>
      intro w hw0
      rw [(Q.cs.length_eq_zero_iff).mp hw0]
      exact (paraSubgroup Q Finset.univ).one_mem
    | succ n ih =>
      intro w hwn
      have hwpos : 0 < Q.cs.length w := by omega
      obtain ⟨j, hj⟩ := exists_right_descent_of_length_pos Q.cs hwpos
      have hws : w * Q.cs.simple j ∈ paraSubgroup Q Finset.univ := ih _ (by omega)
      have hsj : Q.cs.simple j ∈ paraSubgroup Q Finset.univ :=
        Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
      have heq : w = (w * Q.cs.simple j) * Q.cs.simple j :=
        (Q.cs.simple_mul_simple_cancel_right j).symm
      rw [heq]
      exact (paraSubgroup Q Finset.univ).mul_mem hws hsj
  exact hlen (Q.cs.length g) g rfl

lemma act'_paraSubgroup_not_mem (Q : CoxFactor) (J : Finset Q.B) {h : Q.G}
    (hh : h ∈ paraSubgroup Q J) : ∀ (v : Q.B →₀ ℝ) {i : Q.B}, i ∉ J → act' Q h v i = v i := by
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    intro v i hi
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [act'_simple, Finsupp.sub_apply, Finsupp.smul_apply]
    simp [simpleRoot, hji]
  | one =>
    intro v i _
    rw [act'_one]
  | mul x y _ _ ihx ihy =>
    intro v i hi
    rw [act'_mul, ihx _ hi, ihy _ hi]
  | inv x hx ihx =>
    intro v i hi
    have h1 : act' Q x (act' Q x⁻¹ v) = v := by
      rw [← act'_mul, mul_inv_cancel, act'_one]
    have h2 := ihx (act' Q x⁻¹ v) hi
    rw [h1] at h2
    exact h2.symm

lemma rightDescent_mem_of_mem_paraSubgroup (Q : CoxFactor) {J : Finset Q.B} {h : Q.G}
    (hh : h ∈ paraSubgroup Q J) {j : Q.B}
    (hj : Q.cs.length (h * Q.cs.simple j) + 1 = Q.cs.length h) : j ∈ J := by
  by_contra hjJ
  have h1 : act' Q h (simpleRoot j) j = simpleRoot j j :=
    act'_paraSubgroup_not_mem Q J hh (simpleRoot j) hjJ
  have h2 : simpleRoot j j = 1 := by simp [simpleRoot]
  have hnp : F9.IsNonpos (act' Q h (simpleRoot j)) :=
    F9.Glue.nonpos_of_length_gt Q.cs h j (by omega)
  have h3 : act' Q h (simpleRoot j) j ≤ 0 := hnp j
  linarith

lemma act'_paraSubgroup_fix (Q : CoxFactor) {J : Finset Q.B} {h : Q.G}
    (hh : h ∈ paraSubgroup Q J) {y : Q.B →₀ ℝ} (hy : ∀ j ∈ J, fm Q (simpleRoot j) y = 0) :
    act' Q h y = y := by
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    rw [act'_simple, hy j hj, mul_zero, zero_smul, sub_zero]
  | one =>
    exact act'_one Q y
  | mul x₁ x₂ _ _ ih1 ih2 =>
    rw [act'_mul, ih2, ih1]
  | inv x _ ih =>
    have h1 : act' Q x⁻¹ (act' Q x y) = y := by
      rw [← act'_mul, inv_mul_cancel, act'_one]
    rwa [ih] at h1

lemma exists_conj_paraSubgroup_of_list (Q : CoxFactor) :
    ∀ (k : ℕ) (xs : List (Q.B →₀ ℝ)), xs.length = k → ∀ (J₀ : Finset Q.B),
      ∃ a ∈ paraSubgroup Q J₀, ∃ J ⊆ J₀,
        (∀ j ∈ J, ∀ x ∈ xs, fm Q (simpleRoot j) (act' Q a x) = 0) ∧
        (∀ g ∈ paraSubgroup Q J₀, (∀ x ∈ xs, act' Q g x = x) → a * g * a⁻¹ ∈ paraSubgroup Q J) := by
  intro k
  induction k with
  | zero =>
    intro xs hxs J₀
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hxs
    subst hnil
    refine ⟨1, (paraSubgroup Q J₀).one_mem, J₀, Finset.Subset.refl J₀, ?_, ?_⟩
    · intro j _ x hx
      simp at hx
    · intro g hg _
      simpa using hg
  | succ k ih =>
    intro xs hxs J₀
    cases xs with
    | nil => simp at hxs
    | cons x rest =>
    have hrest_len : rest.length = k := by simpa using hxs
    classical
    let : Fintype Q.G := Fintype.ofFinite Q.G
    let L : (Q.B →₀ ℝ) → ℝ := fun v => ∑ i : Q.B, v i
    let S : Finset Q.G := Finset.univ.filter (fun b => b ∈ paraSubgroup Q J₀)
    have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (paraSubgroup Q J₀).one_mem⟩⟩
    obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S (fun b => L (act' Q b x)) hS
    have hb : b ∈ paraSubgroup Q J₀ := (Finset.mem_filter.mp hbS).2
    let y : Q.B →₀ ℝ := act' Q b x
    have hL_simple : ∀ (j : Q.B) (v : Q.B →₀ ℝ),
        L (act' Q (Q.cs.simple j) v) = L v - 2 * fm Q (simpleRoot j) v := by
      intro j v
      dsimp [L]
      rw [act'_simple]
      have hsum : (∑ i : Q.B, (v - (2 * fm Q (simpleRoot j) v) • simpleRoot j) i) =
          (∑ i : Q.B, v i) - (2 * fm Q (simpleRoot j) v) * ∑ i : Q.B, simpleRoot j i := by
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      have hsr : (∑ i : Q.B, simpleRoot j i) = 1 := by
        simp [simpleRoot]
      rw [hsum, hsr, mul_one]
    have hy_nonneg : ∀ j ∈ J₀, 0 ≤ fm Q (simpleRoot j) y := by
      intro j hj
      have hsb : Q.cs.simple j * b ∈ paraSubgroup Q J₀ :=
        (paraSubgroup Q J₀).mul_mem (Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr hj, rfl⟩) hb
      have hle : L (act' Q (Q.cs.simple j * b) x) ≤ L (act' Q b x) :=
        hbmax (Q.cs.simple j * b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb⟩)
      rw [act'_mul] at hle
      change L (act' Q (Q.cs.simple j) y) ≤ L y at hle
      rw [hL_simple] at hle
      linarith
    let J₁ : Finset Q.B := J₀.filter (fun j => fm Q (simpleRoot j) y = 0)
    have hJ₁_sub : J₁ ⊆ J₀ := Finset.filter_subset _ _
    have hJ₁_fix : ∀ j ∈ J₁, fm Q (simpleRoot j) y = 0 := fun j hj => (Finset.mem_filter.mp hj).2
    have hmem_J₁ : ∀ (n : ℕ) (h : Q.G), Q.cs.length h = n → h ∈ paraSubgroup Q J₀ →
        act' Q h y = y → h ∈ paraSubgroup Q J₁ := by
      intro n
      induction n with
      | zero =>
        intro h hlen _ _
        rw [(Q.cs.length_eq_zero_iff).mp hlen]
        exact (paraSubgroup Q J₁).one_mem
      | succ n ihn =>
        intro h hlen hhJ₀ hhy
        have hhpos : 0 < Q.cs.length h := by omega
        obtain ⟨j, hj⟩ := exists_right_descent_of_length_pos Q.cs hhpos
        have hjJ₀ : j ∈ J₀ := rightDescent_mem_of_mem_paraSubgroup Q hhJ₀ hj
        have hsupp : ∀ i ∉ J₀, act' Q h (simpleRoot j) i = 0 := by
          intro i hi
          rw [act'_paraSubgroup_not_mem Q J₀ hhJ₀ (simpleRoot j) hi]
          have hji : j ≠ i := fun h => hi (h ▸ hjJ₀)
          simp [simpleRoot, hji]
        have hnp : F9.IsNonpos (act' Q h (simpleRoot j)) :=
          F9.Glue.nonpos_of_length_gt Q.cs h j (by omega)
        have hfm_eq : fm Q (act' Q h (simpleRoot j)) y = fm Q (simpleRoot j) y := by
          conv_lhs => rw [← hhy]
          exact Glue.geometricForm_geometricRepresentation Q.cs h (simpleRoot j) y
        have hdec : act' Q h (simpleRoot j) =
            ∑ i ∈ J₀, (act' Q h (simpleRoot j) i) • simpleRoot i :=
          finsupp_eq_sum_simpleRoot_of_supp hsupp
        have hfm_le : fm Q (act' Q h (simpleRoot j)) y ≤ 0 := by
          conv_lhs => rw [hdec]
          dsimp [fm]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          apply Finset.sum_nonpos
          intro i hi
          exact mul_nonpos_of_nonpos_of_nonneg (hnp i) (hy_nonneg i hi)
        have hfm_zero : fm Q (simpleRoot j) y = 0 :=
          le_antisymm (hfm_eq ▸ hfm_le) (hy_nonneg j hjJ₀)
        have hjJ₁ : j ∈ J₁ := Finset.mem_filter.mpr ⟨hjJ₀, hfm_zero⟩
        have hsj_J₁ : Q.cs.simple j ∈ paraSubgroup Q J₁ :=
          Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr hjJ₁, rfl⟩
        have hsj_J₀ : Q.cs.simple j ∈ paraSubgroup Q J₀ := paraSubgroup_mono Q hJ₁_sub hsj_J₁
        have hsj_fix : act' Q (Q.cs.simple j) y = y := by
          rw [act'_simple, hfm_zero, mul_zero, zero_smul, sub_zero]
        have hrec : h * Q.cs.simple j ∈ paraSubgroup Q J₁ := by
          apply ihn (h * Q.cs.simple j) (by omega)
          · exact (paraSubgroup Q J₀).mul_mem hhJ₀ hsj_J₀
          · rw [act'_mul, hsj_fix, hhy]
        have heq : h = (h * Q.cs.simple j) * Q.cs.simple j :=
          (Q.cs.simple_mul_simple_cancel_right j).symm
        rw [heq]
        exact (paraSubgroup Q J₁).mul_mem hrec hsj_J₁
    obtain ⟨a₁, ha₁, J, hJ_sub, hJ_orth, hJ_conj⟩ :=
      ih (rest.map (act' Q b)) (by simp [hrest_len]) J₁
    refine ⟨a₁ * b, (paraSubgroup Q J₀).mul_mem (paraSubgroup_mono Q hJ₁_sub ha₁) hb,
      J, hJ_sub.trans hJ₁_sub, ?_, ?_⟩
    · intro j hj z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz_rest
      · rw [act'_mul]
        change fm Q (simpleRoot j) (act' Q a₁ y) = 0
        rw [act'_paraSubgroup_fix Q ha₁ hJ₁_fix]
        exact hJ₁_fix j (hJ_sub hj)
      · rw [act'_mul]
        exact hJ_orth j hj (act' Q b z) (List.mem_map.mpr ⟨z, hz_rest, rfl⟩)
    · intro g hg hfix
      have hbgb : b * g * b⁻¹ ∈ paraSubgroup Q J₀ :=
        (paraSubgroup Q J₀).mul_mem ((paraSubgroup Q J₀).mul_mem hb hg)
          ((paraSubgroup Q J₀).inv_mem hb)
      have hbgb_y : act' Q (b * g * b⁻¹) y = y := by
        dsimp [y]
        rw [act'_mul, act'_mul]
        have hinv : act' Q b⁻¹ (act' Q b x) = x := by
          rw [← act'_mul, inv_mul_cancel, act'_one]
        rw [hinv, hfix x (List.mem_cons_self ..)]
      have hbgb_J₁ : b * g * b⁻¹ ∈ paraSubgroup Q J₁ :=
        hmem_J₁ (Q.cs.length (b * g * b⁻¹)) (b * g * b⁻¹) rfl hbgb hbgb_y
      have hbgb_rest : ∀ z' ∈ rest.map (act' Q b), act' Q (b * g * b⁻¹) z' = z' := by
        intro z' hz'
        rcases List.mem_map.mp hz' with ⟨z, hz_rest, rfl⟩
        rw [act'_mul, act'_mul]
        have hinv : act' Q b⁻¹ (act' Q b z) = z := by
          rw [← act'_mul, inv_mul_cancel, act'_one]
        rw [hinv, hfix z (List.mem_cons_of_mem x hz_rest)]
      have hres := hJ_conj (b * g * b⁻¹) hbgb_J₁ hbgb_rest
      have heq : a₁ * (b * g * b⁻¹) * a₁⁻¹ = (a₁ * b) * g * (a₁ * b)⁻¹ := by group
      rwa [heq] at hres

lemma exists_pos_align (Q : CoxFactor) (a : Q.G) (J : Finset Q.B) :
    ∃ c ∈ paraSubgroup Q J, ∀ j ∈ J, IsNonneg (act' Q (a⁻¹ * c⁻¹) (simpleRoot j)) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let R_all : Finset (Q.B →₀ ℝ) :=
    ((Finset.univ : Finset Q.G) ×ˢ (Finset.univ : Finset Q.B)).image
      (fun p => act' Q p.1 (simpleRoot p.2))
  have hR_iff : ∀ β, β ∈ R_all ↔ β ∈ roots Q.cs := by
    intro β
    simp only [R_all, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    rfl
  let Φ_J_pos : Finset (Q.B →₀ ℝ) :=
    R_all.filter (fun β => IsNonneg β ∧ ∀ i ∉ J, β i = 0)
  let F : Q.G → Finset (Q.B →₀ ℝ) :=
    fun c => Φ_J_pos.filter (fun β => IsNonneg (act' Q (a⁻¹ * c⁻¹) β))
  let S : Finset Q.G := Finset.univ.filter (fun c => c ∈ paraSubgroup Q J)
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (paraSubgroup Q J).one_mem⟩⟩
  obtain ⟨c, hcS, hcmax⟩ := Finset.exists_max_image S (fun c => (F c).card) hS
  have hc : c ∈ paraSubgroup Q J := (Finset.mem_filter.mp hcS).2
  refine ⟨c, hc, ?_⟩
  intro j hj
  by_contra hnot
  have hj_roots : act' Q (a⁻¹ * c⁻¹) (simpleRoot j) ∈ roots Q.cs :=
    Glue.geometricRepresentation_mem_roots Q.cs (a⁻¹ * c⁻¹) (simpleRoot_mem_positiveRoots' Q.cs j).1
  have hj_np : F9.IsNonpos (act' Q (a⁻¹ * c⁻¹) (simpleRoot j)) :=
    (root_dichotomy' Q.cs hj_roots).resolve_left hnot
  let c' : Q.G := Q.cs.simple j * c
  have hc' : c' ∈ paraSubgroup Q J :=
    (paraSubgroup Q J).mul_mem (Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr hj, rfl⟩) hc
  have hc'inv : c'⁻¹ = c⁻¹ * Q.cs.simple j := by
    dsimp [c']
    rw [mul_inv_rev, Q.cs.inv_simple]
  let f : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) := act' Q (Q.cs.simple j)
  have hf_invol : Function.Involutive f := by
    intro β
    dsimp [f]
    have hsq : Q.cs.simple j * Q.cs.simple j = 1 := by simp
    rw [← act'_mul, hsq, act'_one]
  have hf_inj : Function.Injective f := hf_invol.injective
  have hsj_mem_Φ : simpleRoot j ∈ Φ_J_pos := by
    refine Finset.mem_filter.mpr ⟨(hR_iff _).mpr (simpleRoot_mem_positiveRoots' Q.cs j).1, ?_, ?_⟩
    · exact (simpleRoot_mem_positiveRoots' Q.cs j).2
    · intro i hi
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [simpleRoot, hji]
  have hsj_not_Fc : simpleRoot j ∉ F c := by
    intro hmem
    exact hnot (Finset.mem_filter.mp hmem).2
  have hsj_mem_Fc' : simpleRoot j ∈ F c' := by
    refine Finset.mem_filter.mpr ⟨hsj_mem_Φ, ?_⟩
    rw [hc'inv, ← mul_assoc, act'_mul, act'_simple_self]
    dsimp [act']
    rw [map_neg]
    intro k
    exact neg_nonneg.mpr (hj_np k)
  have himg_sub : (F c).image f ⊆ F c' := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨β, hβFc, rfl⟩
    have hβ_Φ : β ∈ Φ_J_pos := (Finset.mem_filter.mp hβFc).1
    have hβ_roots : β ∈ roots Q.cs := (hR_iff _).mp (Finset.mem_filter.mp hβ_Φ).1
    have hβ_nn : IsNonneg β := (Finset.mem_filter.mp hβ_Φ).2.1
    have hβ_supp : ∀ i ∉ J, β i = 0 := (Finset.mem_filter.mp hβ_Φ).2.2
    have hβ_act_nn : IsNonneg (act' Q (a⁻¹ * c⁻¹) β) := (Finset.mem_filter.mp hβFc).2
    have hβ_ne : β ≠ simpleRoot j := fun heq => hsj_not_Fc (heq ▸ hβFc)
    have hfβ_roots : f β ∈ roots Q.cs :=
      Glue.geometricRepresentation_mem_roots Q.cs (Q.cs.simple j) hβ_roots
    have hfβ_nn : IsNonneg (f β) := by
      rcases root_dichotomy' Q.cs hfβ_roots with hpos' | hnp'
      · exact hpos'
      · exfalso
        have hβ_eq : β = β j • simpleRoot j := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [simpleRoot]
          · have hk1 : f β k = β k := by
              dsimp [f]
              rw [act'_simple, Finsupp.sub_apply, Finsupp.smul_apply]
              simp [simpleRoot, Ne.symm hkj]
            have hle : β k ≤ 0 := hk1 ▸ hnp' k
            have hge : 0 ≤ β k := hβ_nn k
            simp [simpleRoot, Ne.symm hkj, le_antisymm hle hge]
        have hfm1 : fm Q β β = 1 := by
          rcases hβ_roots with ⟨u, i, rfl⟩
          dsimp [fm]
          rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self_cmp]
        have hfm2 : fm Q β β = β j * β j := by
          conv_lhs => rw [hβ_eq]
          dsimp [fm]
          simp [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self_cmp]
        have hβj1 : β j = 1 := by
          have hsq : β j * β j = 1 := hfm2.symm.trans hfm1
          have hnnj : 0 ≤ β j := hβ_nn j
          nlinarith
        exact hβ_ne (by rw [hβ_eq, hβj1, one_smul])
    have hfβ_supp : ∀ i ∉ J, f β i = 0 := by
      intro i hi
      dsimp [f]
      have hsj_J : Q.cs.simple j ∈ paraSubgroup Q J :=
        Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      rw [act'_paraSubgroup_not_mem Q J hsj_J β hi, hβ_supp i hi]
    have hfβ_Φ : f β ∈ Φ_J_pos :=
      Finset.mem_filter.mpr ⟨(hR_iff _).mpr hfβ_roots, hfβ_nn, hfβ_supp⟩
    refine Finset.mem_filter.mpr ⟨hfβ_Φ, ?_⟩
    rw [hc'inv, ← mul_assoc, act'_mul]
    change IsNonneg (act' Q (a⁻¹ * c⁻¹) (f (f β)))
    rw [hf_invol β]
    exact hβ_act_nn
  have hsj_not_img : simpleRoot j ∉ (F c).image f := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨β, hβFc, hfeq⟩
    have hβ_eq : β = -simpleRoot j := by
      calc β = f (f β) := (hf_invol β).symm
        _ = f (simpleRoot j) := by rw [hfeq]
        _ = -simpleRoot j := act'_simple_self Q j
    have hβ_nn : IsNonneg β := (Finset.mem_filter.mp (Finset.mem_filter.mp hβFc).1).2.1
    have hj_ge : 0 ≤ (-simpleRoot j) j := hβ_eq ▸ hβ_nn j
    simp [simpleRoot] at hj_ge
    linarith
  have hsub_ins : insert (simpleRoot j) ((F c).image f) ⊆ F c' := by
    intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl | hγ'
    · exact hsj_mem_Fc'
    · exact himg_sub hγ'
  have hcard_lt : (F c).card < (F c').card := by
    have h1 : (F c).card + 1 = (insert (simpleRoot j) ((F c).image f)).card := by
      rw [Finset.card_insert_of_notMem hsj_not_img, Finset.card_image_of_injective _ hf_inj]
    have h2 : (insert (simpleRoot j) ((F c).image f)).card ≤ (F c').card :=
      Finset.card_le_card hsub_ins
    omega
  have hle : (F c').card ≤ (F c).card :=
    hcmax c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)
  omega

/-- Steinberg + Dyer): a coset element that keeps every positive root
orthogonal to the face positive is THE shortest element `umin`. -/
theorem eq_umin_of_pos (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) (w : Q.G)
    (hw : w ∈ cosetOf Q s)
    (hpos : ∀ β ∈ positiveRoots Q.cs, (∀ v ∈ s, fm Q β (xv Q.chi v.root) = 0) → IsNonneg (act' Q w β)) :
    w = umin Q s := by
  classical
  have hu_spec := umin_spec Q s hs
  have hu_mem : umin Q s ∈ cosetOf Q s := hu_spec.1
  have hu_min : ∀ w' ∈ cosetOf Q s, Q.cs.length (umin Q s) ≤ Q.cs.length w' := hu_spec.2
  have hu_pos : ∀ β ∈ positiveRoots Q.cs, (∀ v ∈ s, fm Q β (xv Q.chi v.root) = 0) →
      IsNonneg (act' Q (umin Q s) β) :=
    min_pos Q s hs (umin Q s) hu_mem hu_min
  let g : Q.G := (umin Q s)⁻¹ * w
  have hg_fix : ∀ v ∈ s, act' Q g (xv Q.chi v.root) = xv Q.chi v.root := by
    intro v hv
    dsimp [g]
    rw [act'_mul, hw v hv]
    have h1 : act' Q (umin Q s)⁻¹ (act' Q (umin Q s) (xv Q.chi v.root)) = xv Q.chi v.root := by
      rw [← act'_mul, inv_mul_cancel, act'_one]
    conv_lhs => rw [← hu_mem v hv]
    exact h1
  let xs : List (Q.B →₀ ℝ) := s.toList.map (fun v => xv Q.chi v.root)
  obtain ⟨a, _, J, _, hJ_orth, hJ_conj⟩ := exists_conj_paraSubgroup_of_list Q xs.length xs rfl Finset.univ
  have hg_conj : a * g * a⁻¹ ∈ paraSubgroup Q J := by
    apply hJ_conj g (by rw [paraSubgroup_univ]; trivial)
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact hg_fix v (Finset.mem_toList.mp hv)
  obtain ⟨c, hc, halign⟩ := exists_pos_align Q a J
  let d : Q.G := c * a
  let h : Q.G := d * g * d⁻¹
  have hd_inv : d⁻¹ = a⁻¹ * c⁻¹ := by dsimp [d]; rw [mul_inv_rev]
  have hh_mem : h ∈ paraSubgroup Q J := by
    have heq : h = c * (a * g * a⁻¹) * c⁻¹ := by dsimp [h, d]; group
    rw [heq]
    exact (paraSubgroup Q J).mul_mem ((paraSubgroup Q J).mul_mem hc hg_conj)
      ((paraSubgroup Q J).inv_mem hc)
  have hd_orth : ∀ j ∈ J, ∀ v ∈ s, fm Q (simpleRoot j) (act' Q d (xv Q.chi v.root)) = 0 := by
    intro j hj v hv
    have hx_mem : xv Q.chi v.root ∈ xs :=
      List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
    have ha_orth : ∀ k ∈ J, fm Q (simpleRoot k) (act' Q a (xv Q.chi v.root)) = 0 :=
      fun k hk => hJ_orth k hk (xv Q.chi v.root) hx_mem
    dsimp [d]
    rw [act'_mul, act'_paraSubgroup_fix Q hc ha_orth]
    exact ha_orth j hj
  by_cases hg1 : g = 1
  · have hEq : (umin Q s)⁻¹ * w = 1 := hg1
    exact (inv_mul_eq_one.mp hEq).symm
  · exfalso
    have hh1 : h ≠ 1 := by
      intro h0
      apply hg1
      have hd1 : d * g * d⁻¹ = 1 := h0
      calc g = d⁻¹ * (d * g * d⁻¹) * d := by group
        _ = d⁻¹ * 1 * d := by rw [hd1]
        _ = 1 := by group
    have hh_pos : 0 < Q.cs.length h := by
      by_contra hle
      have h0 : Q.cs.length h = 0 := by omega
      exact hh1 ((Q.cs.length_eq_zero_iff).mp h0)
    obtain ⟨j, hj⟩ := exists_right_descent_of_length_pos Q.cs hh_pos
    have hjJ : j ∈ J := rightDescent_mem_of_mem_paraSubgroup Q hh_mem hj
    let β : Q.B →₀ ℝ := act' Q d⁻¹ (simpleRoot j)
    have hβ_pos : β ∈ positiveRoots Q.cs := by
      refine ⟨Glue.geometricRepresentation_mem_roots Q.cs d⁻¹ (simpleRoot_mem_positiveRoots' Q.cs j).1, ?_⟩
      dsimp [β]
      rw [hd_inv]
      exact halign j hjJ
    have hβ_orth : ∀ v ∈ s, fm Q β (xv Q.chi v.root) = 0 := by
      intro v hv
      dsimp [β]
      have heq : fm Q (act' Q d⁻¹ (simpleRoot j)) (xv Q.chi v.root) =
          fm Q (simpleRoot j) (act' Q d (xv Q.chi v.root)) := by
        have hinv : act' Q d⁻¹ (act' Q d (xv Q.chi v.root)) = xv Q.chi v.root := by
          rw [← act'_mul, inv_mul_cancel, act'_one]
        conv_lhs => rw [← hinv]
        exact Glue.geometricForm_geometricRepresentation Q.cs d⁻¹ (simpleRoot j) (act' Q d (xv Q.chi v.root))
      rw [heq]
      exact hd_orth j hjJ v hv
    let u_neg : Q.B →₀ ℝ := - act' Q h (simpleRoot j)
    have hu_supp : ∀ i ∉ J, u_neg i = 0 := by
      intro i hi
      simp only [u_neg, Finsupp.neg_apply, neg_eq_zero]
      rw [act'_paraSubgroup_not_mem Q J hh_mem (simpleRoot j) hi]
      have hji : j ≠ i := fun h => hi (h ▸ hjJ)
      simp [simpleRoot, hji]
    have hu_nn : IsNonneg u_neg := by
      have hnp : F9.IsNonpos (act' Q h (simpleRoot j)) :=
        F9.Glue.nonpos_of_length_gt Q.cs h j (by omega)
      intro i
      simp only [u_neg, Finsupp.neg_apply, neg_nonneg]
      exact hnp i
    let γ : Q.B →₀ ℝ := act' Q d⁻¹ u_neg
    have hγ_roots : γ ∈ roots Q.cs := by
      apply Glue.geometricRepresentation_mem_roots Q.cs d⁻¹
      apply neg_mem_roots' Q.cs
      exact Glue.geometricRepresentation_mem_roots Q.cs h (simpleRoot_mem_positiveRoots' Q.cs j).1
    have hγ_nn : IsNonneg γ := by
      have hdec : u_neg = ∑ k ∈ J, u_neg k • simpleRoot k :=
        finsupp_eq_sum_simpleRoot_of_supp hu_supp
      dsimp [γ]
      rw [hdec]
      dsimp [act']
      simp only [map_sum, map_smul]
      intro i
      rw [finsupp_sum_apply]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      apply Finset.sum_nonneg
      intro k hk
      refine mul_nonneg (hu_nn k) ?_
      change 0 ≤ act' Q d⁻¹ (simpleRoot k) i
      rw [hd_inv]
      exact halign k hk i
    have hγ_pos : γ ∈ positiveRoots Q.cs := ⟨hγ_roots, hγ_nn⟩
    have hγ_orth : ∀ v ∈ s, fm Q γ (xv Q.chi v.root) = 0 := by
      intro v hv
      have hinv : act' Q d⁻¹ (act' Q d (xv Q.chi v.root)) = xv Q.chi v.root := by
        rw [← act'_mul, inv_mul_cancel, act'_one]
      have heq : fm Q γ (xv Q.chi v.root) = fm Q u_neg (act' Q d (xv Q.chi v.root)) := by
        dsimp [γ]
        conv_lhs => rw [← hinv]
        exact Glue.geometricForm_geometricRepresentation Q.cs d⁻¹ u_neg (act' Q d (xv Q.chi v.root))
      rw [heq, finsupp_eq_sum_simpleRoot_of_supp hu_supp]
      dsimp [fm]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro k hk
      change u_neg k * fm Q (simpleRoot k) (act' Q d (xv Q.chi v.root)) = 0
      rw [hd_orth k hk v hv, mul_zero]
    have hgw : act' Q w β = - act' Q (umin Q s) γ := by
      have hw_eq : w = umin Q s * g := by dsimp [g]; group
      have hg_eq : g = d⁻¹ * h * d := by dsimp [h]; group
      have hγ_eq : act' Q g β = -γ := by
        calc act' Q g β = act' Q (d⁻¹ * h * d) (act' Q d⁻¹ (simpleRoot j)) := by rw [hg_eq]
          _ = act' Q (d⁻¹ * h) (act' Q (d * d⁻¹) (simpleRoot j)) := by
              rw [← act'_mul, mul_assoc, act'_mul]
          _ = act' Q d⁻¹ (act' Q h (simpleRoot j)) := by
              rw [mul_inv_cancel, act'_one, act'_mul]
          _ = act' Q d⁻¹ (-u_neg) := by dsimp [u_neg]; rw [neg_neg]
          _ = -γ := by dsimp [γ, act']; rw [map_neg]
      rw [hw_eq, act'_mul, hγ_eq]
      dsimp [act']
      rw [map_neg]
    have hw_nn : IsNonneg (act' Q w β) := hpos β hβ_pos hβ_orth
    have hu_nn' : IsNonneg (act' Q (umin Q s) γ) := hu_pos γ hγ_pos hγ_orth
    have hu_ne : act' Q (umin Q s) γ ≠ 0 :=
      root_ne_zero' Q.cs (Glue.geometricRepresentation_mem_roots Q.cs (umin Q s) hγ_roots)
    have hu_zero : act' Q (umin Q s) γ = 0 := by
      ext i
      have h1 : 0 ≤ act' Q (umin Q s) γ i := hu_nn' i
      have h2 : 0 ≤ (- act' Q (umin Q s) γ) i := hgw ▸ hw_nn i
      rw [Finsupp.neg_apply] at h2
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    exact hu_ne hu_zero

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem isComplex_KE (Q : CoxFactor) (J : Finset Q.B) : IsComplex (KE Q J) := by
  have ⟨h0, hsub⟩ := cpf_isComplex Q.cs Q.chi
  refine ⟨?_, ?_⟩
  · simp [KE, h0]
  · intro s hs t hts
    simp only [KE, Finset.mem_filter] at hs ⊢
    exact ⟨hsub s hs.1 t hts, fun v hv => hs.2 v (hts hv)⟩

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

lemma mem_verts_iff {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    (v : V) : v ∈ verts Y ↔ {v} ∈ Y := by
  constructor
  · intro hv
    simp only [verts, Finset.mem_filter] at hv
    exact hv.2
  · intro hv
    simp only [verts, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    exact ⟨⟨{v}, hv, Finset.mem_singleton_self v⟩, hv⟩

lemma mem_atoms_id {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    (hY : IsComplex Y) (s : Finset V) : s ∈ atoms Y id ↔ ∃ v, {v} ∈ Y ∧ s = {v} := by
  constructor
  · intro hs
    simp only [atoms, Finset.mem_filter, Finset.image_id] at hs
    rcases hs with ⟨hsY, ⟨v, hv⟩, _, hmin⟩
    have hvs : {v} ⊆ s := Finset.singleton_subset_iff.mpr hv
    have hvY : {v} ∈ Y := hY.2 s hsY {v} hvs
    exact ⟨v, hvY, (hmin {v} hvY hvs ⟨v, Finset.mem_singleton_self v⟩ trivial).symm⟩
  · rintro ⟨v, hvY, rfl⟩
    simp only [atoms, Finset.mem_filter, Finset.image_id]
    refine ⟨hvY, ⟨v, Finset.mem_singleton_self v⟩, trivial, ?_⟩
    intro t htY htv htne _
    rw [Finset.subset_singleton_iff] at htv
    rcases htv with rfl | rfl
    · simp at htne
    · rfl

lemma mem_verts_orbitC_id {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    (hY : IsComplex Y) (a : AtomOf V) :
    a ∈ verts (orbitC Y id) ↔ ∃ v, {v} ∈ Y ∧ a = AtomOf.mk {v} := by
  constructor
  · intro ha
    simp only [verts, Finset.mem_filter] at ha
    have ha_orb := ha.2
    simp only [orbitC, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_singleton, forall_eq, Finset.mem_map] at ha_orb
    rcases ha_orb.1 with ⟨s, hs, hsa⟩
    rcases (mem_atoms_id hY s).mp hs with ⟨v, hvY, rfl⟩
    exact ⟨v, hvY, hsa.symm⟩
  · rintro ⟨v, hvY, rfl⟩
    have hsing : ({AtomOf.mk {v}} : Finset (AtomOf V)) ∈ orbitC Y id := by
      simp only [orbitC, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
        Finset.mem_singleton, forall_eq, Finset.mem_map]
      refine ⟨⟨{v}, (mem_atoms_id hY {v}).mpr ⟨v, hvY, rfl⟩, rfl⟩, ?_⟩
      simpa using hvY
    simp only [verts, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    exact ⟨⟨{AtomOf.mk {v}}, hsing, Finset.mem_singleton_self _⟩, hsing⟩

lemma simpIso_orbitC_id {V : Type*} [LinearOrder V] (Y : Finset (Finset V))
    (hY : IsComplex Y) : SimpIso (orbitC Y id) Y := by
  let f : ↥(verts Y) → ↥(verts (orbitC Y id)) := fun ⟨v, hv⟩ =>
    ⟨AtomOf.mk {v}, (mem_verts_orbitC_id hY _).mpr ⟨v, (mem_verts_iff v).mp hv, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v1, _⟩ ⟨v2, _⟩ h12
      have hmk : AtomOf.mk {v1} = AtomOf.mk {v2} := congrArg Subtype.val h12
      have hset : ({v1} : Finset V) = {v2} := congrArg AtomOf.val hmk
      exact Subtype.ext (Finset.singleton_injective hset)
    · rintro ⟨a, ha⟩
      rcases (mem_verts_orbitC_id hY a).mp ha with ⟨v, hvY, rfl⟩
      exact ⟨⟨v, (mem_verts_iff v).mpr hvY⟩, rfl⟩
  let g : ↥(verts Y) ≃ ↥(verts (orbitC Y id)) := Equiv.ofBijective f hf
  let e : ↥(verts (orbitC Y id)) ≃ ↥(verts Y) := g.symm
  refine ⟨e, ?_, ?_, ?_⟩
  · intro A hA a ha
    simp only [orbitC, Finset.mem_filter, Finset.mem_powerset] at hA
    have ha_map := hA.1 ha
    rw [Finset.mem_map] at ha_map
    rcases ha_map with ⟨s, hs, rfl⟩
    rcases (mem_atoms_id hY s).mp hs with ⟨v, hvY, rfl⟩
    exact (mem_verts_orbitC_id hY _).mpr ⟨v, hvY, rfl⟩
  · intro t ht v hv
    exact (mem_verts_iff v).mpr (hY.2 t ht {v} (Finset.singleton_subset_iff.mpr hv))
  · intro s
    have hsub :
        Finset.map (Function.Embedding.subtype fun x => x ∈ verts (orbitC Y id)) s ∈
          (Finset.map (AtomOf.emb V) (atoms Y id)).powerset := by
      rw [Finset.mem_powerset]
      intro a ha
      rw [Finset.mem_map] at ha
      rcases ha with ⟨y, _, rfl⟩
      rcases (mem_verts_orbitC_id hY y.1).mp y.2 with ⟨v, hvY, hy⟩
      rw [Finset.mem_map]
      refine ⟨{v}, (mem_atoms_id hY {v}).mpr ⟨v, hvY, rfl⟩, ?_⟩
      change AtomOf.mk {v} = y.1
      exact hy.symm
    have hbi :
        (Finset.map (Function.Embedding.subtype fun x => x ∈ verts (orbitC Y id)) s).biUnion
            AtomOf.val =
          Finset.map (Function.Embedding.subtype fun x => x ∈ verts Y)
            (Finset.map e.toEmbedding s) := by
      ext v
      constructor
      · intro hv
        rw [Finset.mem_biUnion] at hv
        rcases hv with ⟨a, ha, hva⟩
        rw [Finset.mem_map] at ha
        rcases ha with ⟨y, hy, rfl⟩
        change v ∈ y.1.val at hva
        have hfy : f (e y) = y := g.apply_symm_apply y
        have hy_val : y.1 = AtomOf.mk {(e y).1} := (congrArg Subtype.val hfy).symm
        rw [hy_val] at hva
        have hv_eq : v = (e y).1 := Finset.mem_singleton.mp hva
        rw [Finset.mem_map]
        refine ⟨e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
        simpa using hv_eq.symm
      · intro hv
        rw [Finset.mem_map] at hv
        rcases hv with ⟨x, hx, rfl⟩
        rw [Finset.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hfy : f (e y) = y := g.apply_symm_apply y
        have hy_val : y.1 = AtomOf.mk {(e y).1} := (congrArg Subtype.val hfy).symm
        rw [Finset.mem_biUnion]
        refine ⟨y.1, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
        change (e y).1 ∈ y.1.val
        rw [hy_val]
        simp
    have hmem : ∀ A, A ∈ orbitC Y id ↔
        A ∈ (Finset.map (AtomOf.emb V) (atoms Y id)).powerset ∧ A.biUnion AtomOf.val ∈ Y := by
      intro A
      simp only [orbitC, Finset.mem_filter]
    rw [hmem, and_iff_right hsub, hbi]

/-- vanishing transfers. -/
theorem keo_homology (Q : CoxFactor) (J : Finset Q.B) (i : ℤ) (h : Subsingleton (homology (KE Q J) i)) :
    Subsingleton (homology (KEo Q J) i) := by
  have hdact : dact (1 : Equiv.Perm Q.B) = id := by
    funext v
    cases v
    simp [dact]
  have hiso : SimpIso (KEo Q J) (KE Q J) := by
    change SimpIso (orbitC (KE Q J) (dact 1)) (KE Q J)
    rw [hdact]
    exact simpIso_orbitC_id (KE Q J) (isComplex_KE Q J)
  have hhom : HomIso (KEo Q J) (KE Q J) := F16.Glue.simpIso_homIso (KEo Q J) (KE Q J) hiso
  rcases hhom.2 i with ⟨e⟩
  exact e.toEquiv.subsingleton

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `s = {(a, σ(u) x_a) : a ∈ T}`. -/
theorem face_KE (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J) :
    s ∈ cpf Q.cs Q.chi ∧ rts s ∈ gammaC Q.chi ∧ s = (rts s).image (vmap Q (umin Q s)) := by
  have hcpf : s ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hs).1
  refine ⟨hcpf, ?_, ?_⟩
  · rcases Finset.mem_image.mp hcpf with ⟨p, hp, hps⟩
    have hrts : rts s = p.1 := by
      rw [← hps]
      ext a
      simp [rts]
    rw [hrts]
    exact (Finset.mem_product.mp hp).1
  · have hu : umin Q s ∈ cosetOf Q s := (umin_spec Q s hcpf).1
    ext v
    constructor
    · intro hv
      have hvr : v.root ∈ rts s := by
        simp only [rts, Finset.mem_image]
        exact ⟨v, hv, rfl⟩
      refine Finset.mem_image.mpr ⟨v.root, hvr, ?_⟩
      have hpt : act' Q (umin Q s) (xv Q.chi v.root) = v.pt := hu v hv
      rcases v with ⟨r, p⟩
      exact congrArg (CPFVtx.mk r) hpt
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      simp only [rts, Finset.mem_image] at ha
      rcases ha with ⟨w, hw, rfl⟩
      have hpt : act' Q (umin Q s) (xv Q.chi w.root) = w.pt := hu w hw
      have hvw : vmap Q (umin Q s) w.root = w := by
        rcases w with ⟨r, p⟩
        exact congrArg (CPFVtx.mk r) hpt
      rw [hvw]
      exact hw

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

lemma cpf_subset (Q : CoxFactor) {s s' : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (hss : s' ⊆ s) : s' ∈ cpf Q.cs Q.chi := by
  classical
  rcases Finset.mem_image.mp hs with ⟨⟨T, w⟩, hTw, rfl⟩
  rcases Finset.mem_product.mp hTw with ⟨hT, hw⟩
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hT
  let f : (Q.B →₀ ℝ) → CPFVtx Q.B :=
    fun a => { root := a, pt := (CoxeterSystem.geometricRepresentation Q.cs w) (xv Q.chi a) }
  let T' : Finset (Q.B →₀ ℝ) := T.filter (fun a => f a ∈ s')
  have hT'_sub : T' ⊆ T := Finset.filter_subset _ _
  have hT'_mem : T' ∈ gammaC Q.chi := by
    simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hT'_sub.trans hT.1, fun a ha b hb hab => hT.2 a (hT'_sub ha) b (hT'_sub hb) hab⟩
  have himg : T'.image f = s' := by
    ext v
    simp only [T', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, hfa⟩, rfl⟩
      exact hfa
    · intro hv
      rcases Finset.mem_image.mp (hss hv) with ⟨a, haT, hfa⟩
      have hfa' : f a = v := hfa
      exact ⟨a, ⟨haT, hfa'.symm ▸ hv⟩, hfa'⟩
  refine Finset.mem_image.mpr ⟨(T', w), Finset.mem_product.mpr ⟨hT'_mem, hw⟩, himg⟩

theorem umin_mono (Q : CoxFactor) (s s' : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) (hss : s' ⊆ s) :
    Q.cs.length (umin Q s') ≤ Q.cs.length (umin Q s) ∧
      (Q.cs.length (umin Q s') = Q.cs.length (umin Q s) → umin Q s' = umin Q s) := by
  have hs' : s' ∈ cpf Q.cs Q.chi := cpf_subset Q hs hss
  have hsub : cosetOf Q s ⊆ cosetOf Q s' := fun w hw v hv => hw v (hss hv)
  have hu := umin_spec Q s hs
  have hu' := umin_spec Q s' hs'
  have huss' : umin Q s ∈ cosetOf Q s' := hsub hu.1
  refine ⟨hu'.2 (umin Q s) huss', fun hlen => ?_⟩
  have hmin' : ∀ w' ∈ cosetOf Q s', Q.cs.length (umin Q s) ≤ Q.cs.length w' := by
    intro w' hw'
    rw [← hlen]
    exact hu'.2 w' hw'
  have hpos' : ∀ β ∈ positiveRoots Q.cs, (∀ v ∈ s', fm Q β (xv Q.chi v.root) = 0) →
      IsNonneg (act' Q (umin Q s) β) :=
    min_pos Q s' hs' (umin Q s) huss' hmin'
  exact (eq_umin_of_pos Q s' hs' (umin Q s) huss' hpos').symm

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace KJWAux

lemma simpleRoot_pairing_one {B : Type*} (M : CoxeterMatrix B) (j : B) :
    M.geometricForm (simpleRoot j) (simpleRoot j) = 1 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal j]
  simp

end KJWAux

/-- `J_u ⊆ Down(C_T)`: for a face `s` of `K(E)` with `u = umin s`,
`C = C_T`, every `j ∈ J` has a vertex `a ∈ C \ T` whose wall is down with `u(β_a) = α_j`. -/
theorem jwall (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J) (j : Q.B)
    (hj : j ∈ J) :
    ∃ a ∈ blkC Q s, a ∉ rts s ∧ IsDown Q (blkC Q s) a ∧
      act' Q (umin Q s) (wallRoot Q (blkC Q s) a) = simpleRoot j := by
  classical
  let u := umin Q s
  let T := rts s
  let C := blkC Q s
  let β := act' Q u⁻¹ (simpleRoot j)
  obtain ⟨hcpf, hT, hface⟩ := face_KE Q J s hs
  have hsel : IsSel Q T C := sel_spec Q T hT
  obtain ⟨hu, hmin⟩ := umin_spec Q s hcpf
  have hflat := (Finset.mem_filter.mp hs).2
  have hmul : Q.cs.simple j * u ∈ cosetOf Q s := by
    intro v hv
    change Q.cs.geometricRepresentation (Q.cs.simple j * u) _ = _
    rw [Glue.geometricRepresentation_mul_apply]
    change Q.cs.geometricRepresentation (Q.cs.simple j) (act' Q u _) = _
    rw [hu v hv, FanSelS1.repr_simple_apply, hflat v hv j hj]
    simp
  have hnd : ¬ FanSel.isLeftD Q.cs u j := by
    intro hd
    have hshort := (FanSelS1.isLeftD_iff_length_add Q.cs u j).mp hd
    have hle : Q.cs.length u ≤ Q.cs.length (Q.cs.simple j * u) := hmin _ hmul
    omega
  have hβ : β ∈ positiveRoots Q.cs :=
    ⟨Glue.geometricRepresentation_mem_roots Q.cs u⁻¹ (Glue.simpleRoot_mem_roots Q.cs j),
      FanSelS1.nonneg_of_not_isRightDescent Q.cs _ u⁻¹ le_rfl j hnd⟩
  have hperp : ∀ a ∈ T, fm Q β (xv Q.chi a) = 0 := by
    intro a ha
    have hv : vmap Q u a ∈ s := hface.symm ▸ Finset.mem_image_of_mem _ ha
    exact (F59.BaseApi.bh_form_sigma_right Q.cs u (simpleRoot j) (xv Q.chi a)).symm.trans
      (hflat _ hv j hj)
  obtain ⟨c, hc, hsum⟩ := lemmaS Q T C hT hsel β hβ hperp
  have hpos (a) (ha : a ∈ C \ T) : act' Q u (wallRoot Q C a) ∈ positiveRoots Q.cs := by
    obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
    have hw := wallRoot_spec Q C hsel.1 a haC
    refine ⟨Glue.geometricRepresentation_mem_roots Q.cs u hw.1.1,
      min_pos Q s hcpf u hu hmin _ hw.1 ?_⟩
    intro v hv
    have hvT : v.root ∈ T := by
      simp only [T, rts, Finset.mem_image]
      exact ⟨v, hv, rfl⟩
    exact hw.2.1 _ (hsel.2.1 hvT) (fun he => haT (he ▸ hvT))
  by_contra hnone
  let L := Q.cs.geometricRepresentation (Q.cs.simple j * u)
  have hnn : IsNonneg (L β) := by
    rw [hsum, map_sum]
    apply FanSelS1.isNonneg_finset_sum
    intro a ha
    obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
    have hne : act' Q u (wallRoot Q C a) ≠ simpleRoot j :=
      fun he => hnone ⟨a, haC, haT, hsel.2.2 a haC haT, he⟩
    rw [map_smul]
    apply FanSelS1.isNonneg_smul (hc a)
    change IsNonneg (Q.cs.geometricRepresentation (Q.cs.simple j * u) _)
    rw [Glue.geometricRepresentation_mul_apply]
    exact (FanSelS1.simple_apply_posRoot_of_ne Q.cs (hpos a ha) hne).1.2
  have hbad := hnn j
  change 0 ≤ (Q.cs.geometricRepresentation (Q.cs.simple j * u)
      (Q.cs.geometricRepresentation u⁻¹ (simpleRoot j))) j at hbad
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply,
    FanSelS1.repr_simple_apply, KJWAux.simpleRoot_pairing_one] at hbad
  norm_num [simpleRoot, Finsupp.sub_apply, Finsupp.smul_apply] at hbad

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- every face of `K(E)` lies in its own interval. -/
theorem K_sub (Q : CoxFactor) (J : Finset Q.B) : ∀ s ∈ KE Q J, lo Q s ⊆ s ∧ s ⊆ hi Q J s := by
  classical
  intro s hs
  obtain ⟨hcpf, hT, hface⟩ := face_KE Q J s hs
  let u := umin Q s
  let C := blkC Q s
  have hsel : IsSel Q (rts s) C := sel_spec Q _ hT
  obtain ⟨hu, hmin⟩ := umin_spec Q s hcpf
  constructor
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    obtain ⟨haC, hkeep⟩ := Finset.mem_filter.mp ha
    apply hface.symm ▸ Finset.mem_image_of_mem _
    by_contra haT
    have hw := wallRoot_spec Q C hsel.1 a haC
    apply hkeep
    refine ⟨hsel.2.2 a haC haT, min_pos Q s hcpf u hu hmin _ hw.1 ?_⟩
    intro v hv
    have hroot : v.root ∈ rts s := by
      simp only [rts, Finset.mem_image]
      exact ⟨v, hv, rfl⟩
    exact hw.2.1 _ (hsel.2.1 hroot) (fun he => haT (he ▸ hroot))
  · intro v hv
    have hv' := hv
    rw [hface] at hv'
    rcases Finset.mem_image.mp hv' with ⟨a, ha, rfl⟩
    have haC := hsel.2.1 ha
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haC, ?_⟩, rfl⟩
    rintro ⟨_, j, hj, he⟩
    apply (wallRoot_spec Q C hsel.1 a haC).2.2
    have hflat := (Finset.mem_filter.mp hs).2 _ hv j hj
    change fm Q (simpleRoot j) (act' Q u (xv Q.chi a)) = 0 at hflat
    rw [← he] at hflat
    exact (Glue.geometricForm_geometricRepresentation Q.cs u _ _).symm.trans hflat

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Proposition 3.1 (1): the interval of a face of `K(E)` lies
in `K(E)`. -/
theorem ivl_mem (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J)
    (t : Finset (CPFVtx Q.B)) (h1 : lo Q s ⊆ t) (h2 : t ⊆ hi Q J s) : t ∈ KE Q J := by
  classical
  have hC : blkC Q s ∈ clusters Q :=
    (sel_spec Q (rts s) (face_KE Q J s hs).2.1).1
  have hfull : (blkC Q s).image (vmap Q (umin Q s)) ∈ cpf Q.cs Q.chi := by
    apply Finset.mem_image.mpr
    refine ⟨(blkC Q s, umin Q s), Finset.mem_product.mpr ⟨?_, by simp⟩, rfl⟩
    exact (Finset.mem_filter.mp hC).1
  refine Finset.mem_filter.mpr ⟨(cpf_isComplex Q.cs Q.chi).2 _ hfull _ ?_, ?_⟩
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (h2 hv)
    exact Finset.mem_image.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩
  · intro v hv j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (h2 hv)
    obtain ⟨hbC, hallowed⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, haC, _, hdown, hjwall⟩ := jwall Q J s hs j hj
    have hne : b ≠ a := by
      rintro rfl
      exact hallowed ⟨hdown, j, hj, hjwall⟩
    change fm Q (simpleRoot j) (act' Q (umin Q s) (xv Q.chi b)) = 0
    rw [← hjwall]
    exact (Glue.geometricForm_geometricRepresentation Q.cs (umin Q s) _ _).trans
      ((wallRoot_spec Q (blkC Q s) hC a haC).2.1 b hbC hne)

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the faces of one interval select the same cluster. -/
theorem ivl_sel (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J)
    (t : Finset (CPFVtx Q.B)) (h1 : lo Q s ⊆ t) (h2 : t ⊆ hi Q J s) : blkC Q t = blkC Q s := by
  classical
  have hT := (face_KE Q J t (ivl_mem Q J s hs t h1 h2)).2.1
  apply sel_unique Q (rts t) (blkC Q t) (blkC Q s) hT (sel_spec Q (rts t) hT)
  refine ⟨(sel_spec Q (rts s) (face_KE Q J s hs).2.1).1, ?_, ?_⟩
  · intro a ha
    simp only [rts, Finset.mem_image] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (h2 hv)
    exact (Finset.mem_filter.mp hb).1
  · intro a ha hout
    by_contra hdown
    have hv : vmap Q (umin Q s) a ∈ lo Q s :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, fun h => hdown h.1⟩, rfl⟩
    apply hout
    simp only [rts, Finset.mem_image]
    exact ⟨_, h1 hv, rfl⟩

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Lemma (S): the faces of one interval have the same
shortest coset element. -/
theorem ivl_umin (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J)
    (t : Finset (CPFVtx Q.B)) (h1 : lo Q s ⊆ t) (h2 : t ⊆ hi Q J s) : umin Q t = umin Q s := by
  classical
  have ht := face_KE Q J t (ivl_mem Q J s hs t h1 h2)
  have hsel : IsSel Q (rts t) (blkC Q s) := by
    rw [← ivl_sel Q J s hs t h1 h2]
    exact sel_spec Q (rts t) ht.2.1
  symm
  apply eq_umin_of_pos Q t ht.1
  · intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (h2 hv)
    rfl
  · intro β hβ hperp
    have hroot : ∀ a ∈ rts t, fm Q β (xv Q.chi a) = 0 := by
      intro a ha
      simp only [rts, Finset.mem_image] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      exact hperp v hv
    obtain ⟨c, hc, hsum⟩ := lemmaS Q (rts t) (blkC Q s) ht.2.1 hsel β hβ hroot
    have hpos : ∀ a ∈ blkC Q s \ rts t, IsNonneg (act' Q (umin Q s) (wallRoot Q (blkC Q s) a)) := by
      intro a ha
      obtain ⟨haC, hout⟩ := Finset.mem_sdiff.mp ha
      by_contra hn
      have hv : vmap Q (umin Q s) a ∈ lo Q s :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haC, fun h => hn h.2⟩, rfl⟩
      apply hout
      simp only [rts, Finset.mem_image]
      exact ⟨_, h1 hv, rfl⟩
    rw [hsum]
    intro i
    calc
      0 ≤ ∑ a ∈ blkC Q s \ rts t, c a * act' Q (umin Q s) (wallRoot Q (blkC Q s) a) i :=
        Finset.sum_nonneg fun a ha => mul_nonneg (hc a) (hpos a ha i)
      _ = _ := by simp [act', Finsupp.smul_apply, smul_eq_mul]

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- deleting a vertex of `lo s` lowers the rank: the
new face is in `M_u` (shorter `umin`, Proposition 3.1 (2)) or selects an earlier cluster (`ρ` drops, Step 2). -/
theorem K_down (Q : CoxFactor) (J : Finset Q.B) : ∀ s ∈ KE Q J, ∀ v ∈ lo Q s, rk Q (s.erase v) < rk Q s := by
  classical
  intro s hs v hv
  let t := s.erase v
  have hsub : t ⊆ s := Finset.erase_subset _ _
  have ht := (isComplex_KE Q J).2 s hs t hsub
  have hsface := face_KE Q J s hs
  have htface := face_KE Q J t ht
  have hCs : IsSel Q (rts s) (blkC Q s) := sel_spec Q _ hsface.2.1
  have hCt : IsSel Q (rts t) (blkC Q t) := sel_spec Q _ htface.2.1
  obtain ⟨hle, heq⟩ := umin_mono Q s t hsface.1 hsub
  let M := (clusters Q).sup (clRank Q)
  change Q.cs.length (umin Q t) * (M + 1) + clRank Q (blkC Q t) <
    Q.cs.length (umin Q s) * (M + 1) + clRank Q (blkC Q s)
  by_cases hlen : Q.cs.length (umin Q t) = Q.cs.length (umin Q s)
  · have hu := heq hlen
    obtain ⟨a, ha, hva⟩ := Finset.mem_image.mp hv
    obtain ⟨haC, hbad⟩ := Finset.mem_filter.mp ha
    have hrt : rts t ⊆ rts s := by
      intro b hb
      simp only [rts, Finset.mem_image] at hb ⊢
      obtain ⟨w, hw, rfl⟩ := hb
      exact ⟨w, hsub hw, rfl⟩
    have hout : a ∉ rts t := by
      simp only [rts, Finset.mem_image]
      rintro ⟨w, hw, hwa⟩
      have hpt := (umin_spec Q s hsface.1).1 w (hsub hw)
      have hgraph : vmap Q (umin Q s) w.root = w := by
        cases w with
        | mk b p => exact congrArg (CPFVtx.mk b) hpt
      apply (Finset.mem_erase.mp hw).1
      exact hgraph.symm.trans ((congrArg (vmap Q (umin Q s)) hwa).trans hva)
    have hw := wallRoot_spec Q (blkC Q s) hCs.1 a haC
    have hpos : IsNonneg (act' Q (umin Q s) (wallRoot Q (blkC Q s) a)) := by
      rw [← hu]
      obtain ⟨htcos, htmin⟩ := umin_spec Q t htface.1
      apply min_pos Q t htface.1 _ htcos htmin _ hw.1
      intro w hwt
      have hwr : w.root ∈ rts t := by
        simp only [rts, Finset.mem_image]
        exact ⟨w, hwt, rfl⟩
      exact hw.2.1 _ (hCs.2.1 (hrt hwr)) (fun e => hout (e ▸ hwr))
    have hne : blkC Q s ≠ sel Q (rts t) := by
      intro he
      have hsel : IsSel Q (rts t) (blkC Q s) := by rw [he]; exact hCt
      exact hbad ⟨hsel.2.2 a haC hout, hpos⟩
    have hr := clRank_spec Q (rts t) htface.2.1 (blkC Q s) hCs.1 (hrt.trans hCs.2.1) hne
    rw [hlen]
    exact Nat.add_lt_add_left hr _
  · have hbound : clRank Q (blkC Q t) ≤ M := Finset.le_sup hCt.1
    have hstep : (Q.cs.length (umin Q t) + 1) * (M + 1) ≤ Q.cs.length (umin Q s) * (M + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hstep
    omega

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- a one-face interval has `|B| - |J| = d + 1` vertices. -/
theorem K_crit (Q : CoxFactor) (J : Finset Q.B) :
    ∀ s ∈ KE Q J, lo Q s = hi Q J s → (s.card : ℤ) = dE Q J + 1 := by
  classical
  intro s hs heq
  let C := blkC Q s
  let u := umin Q s
  let g := fun a => act' Q u (wallRoot Q C a)
  let p := fun a => IsDown Q C a ∧ ∃ j ∈ J, g a = simpleRoot j
  let E := C.filter p
  have hsel : IsSel Q (rts s) C := sel_spec Q _ (face_KE Q J s hs).2.1
  have hinj : Set.InjOn g (↑E) := by
    intro a ha b hb hab
    have haC : a ∈ C := (Finset.mem_filter.mp ha).1
    have hbC : b ∈ C := (Finset.mem_filter.mp hb).1
    have hw := congrArg (Q.cs.geometricRepresentation u⁻¹) hab
    change Q.cs.geometricRepresentation u⁻¹ (Q.cs.geometricRepresentation u _) =
      Q.cs.geometricRepresentation u⁻¹ (Q.cs.geometricRepresentation u _) at hw
    simp only [Glue.geometricRepresentation_inv_apply_apply] at hw
    by_contra hne
    apply (wallRoot_spec Q C hsel.1 a haC).2.2
    rw [hw]
    exact (wallRoot_spec Q C hsel.1 b hbC).2.1 a haC hne
  have hsimple : Function.Injective (simpleRoot (B := Q.B)) := by
    intro i j he
    by_contra hij
    have hc := congrArg (fun f : Q.B →₀ ℝ => f i) he
    simpa [simpleRoot, Finsupp.single_apply, hij, Ne.symm hij] using hc
  have himage : E.image g = J.image simpleRoot := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, he⟩ := (Finset.mem_filter.mp ha).2.2
      exact Finset.mem_image.mpr ⟨j, hj, he.symm⟩
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha, _, hd, he⟩ := jwall Q J s hs j hj
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hd, j, hj, he⟩, he⟩
  have hE : E.card = J.card := by
    simpa only [Finset.card_image_of_injOn hinj, Finset.card_image_of_injective _ hsimple]
      using congrArg Finset.card himage
  obtain ⟨hlo, hhi⟩ := K_sub Q J s hs
  have hshi : s = hi Q J s := Finset.Subset.antisymm hhi (heq ▸ hlo)
  have hvmap : Function.Injective (vmap Q u) := fun _ _ h => congrArg CPFVtx.root h
  have hsCard : s.card = (C.filter fun a => ¬ p a).card := by
    calc
      s.card = (hi Q J s).card := congrArg Finset.card hshi
      _ = _ := Finset.card_image_of_injective _ hvmap
  have hparts := Finset.card_filter_add_card_filter_not (s := C) p
  have hC : C.card = Fintype.card Q.B := (Finset.mem_filter.mp hsel.1).2
  change (C.filter p).card = J.card at hE
  unfold dE
  omega

end HXBBVE

namespace HXBBVE

open F1

section Abstract

variable {V : Type*} [LinearOrder V]

/-- For a Boolean partition (`IsBoolPart`) with the number `d`: `H~_i(Δ; ℤ) = 0` for `i ≠ d`. -/
theorem boolPart_vanishing (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d) :
    ∀ i : ℤ, i ≠ d → Subsingleton (homology Δ i) :=
  morse_vanishing Δ hΔ (bpMatch Δ lo hi) (bpMatch_isMatching Δ hΔ h) (bpMatch_isAcyclic Δ hΔ h) d
    (bpMatch_critical Δ hΔ h)

end Abstract

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem K_ivl (Q : CoxFactor) (J : Finset Q.B) :
    ∀ s ∈ KE Q J, ∀ t : Finset (CPFVtx Q.B), lo Q s ⊆ t → t ⊆ hi Q J s →
      t ∈ KE Q J ∧ lo Q t = lo Q s ∧ hi Q J t = hi Q J s ∧ rk Q t = rk Q s := by
  intro s hs t h1 h2
  have hC := ivl_sel Q J s hs t h1 h2
  have hu := ivl_umin Q J s hs t h1 h2
  refine ⟨ivl_mem Q J s hs t h1 h2, ?_, ?_, ?_⟩
  · simp only [lo]; rw [hC, hu]
  · simp only [hi]; rw [hC, hu]
  · simp only [rk, hC, hu]

theorem KE_boolPart (Q : CoxFactor) (J : Finset Q.B) : IsBoolPart (KE Q J) (lo Q) (hi Q J) (rk Q) (dE Q J) :=
  ⟨K_sub Q J, K_ivl Q J, K_down Q J, K_crit Q J⟩

theorem bbve_glue : BBVE := by
  intro Q J i hi
  exact keo_homology Q J i (boolPart_vanishing (KE Q J) (isComplex_KE Q J) (KE_boolPart Q J) i hi)

end HXBBVE

