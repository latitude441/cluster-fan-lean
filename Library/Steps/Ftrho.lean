/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ftcut
public import Library.Steps.Fandet
public import Library.Steps.P6s3
public import Library.Steps.P6rho

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FTRHO

open F1 F16 F74 Module FANCHAR FTCUT
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

section Defs0

/-- the list of the cluster `C_0`: the labels at the times 0 and 1 -/
noncomputable def listZero {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) : B →₀ ℝ :=
  if χ.colour i = true then simpleRoot i else -simpleRoot i

end Defs0

/-- For every finite irreducible Coxeter system and every colouring: (1) for all clusters `C`, `D` the partner element `ρ(C, D)` of the earlier paper on twisted integral duality is `c_0 r c_0⁻¹` with the transition element
`r = r_0(C, D)`; (2) if all labels of `C` have a time `≤ 1`, then `r_0(C, D) = 1` for every `D`; (3) the list `listZero` is a cluster `C_0` with the times 0 (white nodes) and 1 (black nodes);
(4) its rotation is a cluster `C_1` with the times 2 and 1, and `r_0(C_1, C_0) = c_0`; (5) if all labels of `D` have a time `< h`, then `r_0(R D, D) = γ`; (6) there is no map `g` from clusters to
the group with `r_0(C, D) = g(C)⁻¹ g(D)` for all `C`, `D`. -/
def UNIT_FTRHO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ r : W, IsTrans χ a a' 0 r →
      ∀ ρ : W, P6V.Partner χ (Finset.univ.image a) (Finset.univ.image a') ρ ↔ ρ = χ.prod false * r * (χ.prod false)⁻¹) ∧
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → (∀ i, levIdx χ (a i) ≤ 1) → IsTrans χ a a' 0 1) ∧
    (Lists χ (listZero χ) ∧ ∀ i, levIdx χ (listZero χ i) = if χ.colour i = true then 1 else 0) ∧
    (Lists χ (fun i => Rphi χ (-simpleRoot i)) ∧ (∀ i, levIdx χ (Rphi χ (-simpleRoot i)) = if χ.colour i = true then 1 else 2) ∧
      IsTrans χ (fun i => Rphi χ (-simpleRoot i)) (listZero χ) 0 (χ.prod false)) ∧
    (∀ a' : B → B →₀ ℝ, Lists χ a' → (∀ i, levIdx χ (a' i) < χ.order) →
      Lists χ (fun i => Rphi χ (a' i)) ∧ IsTrans χ (fun i => Rphi χ (a' i)) a' 0 (χ.prod true * χ.prod false)) ∧
    ¬ ∃ g : Finset (B →₀ ℝ) → W, ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ r : W, IsTrans χ a a' 0 r →
      r = (g (Finset.univ.image a))⁻¹ * g (Finset.univ.image a')

end FTRHO

namespace FTRHO

open F1 F16 F74 Module FANCHAR FTCUT
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem lft_zero (v : B →₀ ℝ) : lft χ 0 v = v := by simp [lft]

theorem cox_lft_neg_one (v : B →₀ ℝ) : σ (χ.prod true * χ.prod false) (lft χ (-1) v) = -v := by
  unfold lft
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, zpow_neg_one, zpow_neg_one, mul_inv_cancel, map_one, Module.End.one_apply]; norm_num

include hM in
/-- the row of the defining equation at the time 0 -/
theorem row_zero {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (i j : B) :
    G i j • (if (0 : ℤ) ≤ time χ (a i) (num χ (a i) (a' j)) then lft χ (num χ (a i) (a' j)) (xv χ (a i))
        else σ (χ.prod true * χ.prod false) (lft χ (num χ (a i) (a' j)) (xv χ (a i)))) =
      (F79.winSign χ (levIdx χ (a' j) + 1) (a i) * G i j) • xv χ (a i) := by
  obtain ⟨G0, hP, -, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  by_cases hg : G i j = 0
  · rw [hg]; simp
  have hlev : levIdx χ (a i) ≤ χ.order + 1 := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1
  have h1 : ¬ (levIdx χ (a i) : ℤ) < levIdx χ (a' j) - χ.order := fun h => hg (hP.G_far h)
  unfold F79.winSign
  by_cases h2 : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
  · have hn : num χ (a i) (a' j) = 0 := by unfold num; rw [ite_eq_right h1, ite_eq_left (by exact_mod_cast h2)]
    rw [hn, ite_eq_left (by unfold time; positivity), ite_eq_left h2, lft_zero, one_mul]
  · have hn : num χ (a i) (a' j) = -1 := by unfold num; rw [ite_eq_right h1, ite_eq_right (by exact_mod_cast h2)]
    rw [hn, ite_eq_right (by unfold time; omega), ite_eq_right h2, cox_lft_neg_one, neg_one_mul, neg_smul, smul_neg]

include hM in
/-- at the time 0 it is enough to test the window matrix -/
theorem isTrans_zero_iff {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (r : W) :
    IsTrans χ a a' 0 r ↔ ∀ j, σ r (xv χ (a' j)) = ∑ i, (F79.winSign χ (levIdx χ (a' j) + 1) (a i) * G i j) • xv χ (a i) := by
  obtain ⟨G0, hP, -, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  have htime : ∀ i j, (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧
      (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := fun i j => hP.time i j
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hlev : ∀ j, levIdx χ (a' j) ≤ χ.order + 1 := fun j => (F79.Base.spec cs hM χ (mem_ap cs χ ha' j)).1
  constructor
  · intro hr j
    have h := hr j 0 (fun i => num χ (a i) (a' j)) (fun i => G i j) (by unfold time; positivity) (by unfold time; have := hlev j; omega)
      (fun i => by have := htime i j; unfold time; constructor <;> linarith [this.1, this.2]) (by rw [lft_zero]; exact hG j)
    rw [lft_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => row_zero cs χ hM ha ha' hG i j
  · intro h j m' m g h1 h2 hm hg
    have hm0 : m' = 0 := by
      obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a' j)) 0 hL
      have := hlev j
      unfold time at h1 h2
      exact (hu m' ⟨h1, by linarith⟩).trans (hu 0 ⟨by positivity, by omega⟩).symm
    subst hm0
    have hmn : m = fun i => num χ (a i) (a' j) := by
      funext i
      obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a i)) ((levIdx χ (a' j) : ℤ) - χ.order) hL
      have e1 := hm i
      have e2 := htime i j
      unfold time at e1
      exact (hu (m i) ⟨by linarith [e1.1], by linarith [e1.2]⟩).trans (hu _ ⟨e2.1, by linarith [e2.2]⟩).symm
    subst hmn
    have hgG : g = fun i => G i j := by
      have hli := win_lin cs χ hM ha ((levIdx χ (a' j) : ℤ) - χ.order) (fun i => num χ (a i) (a' j)) fun i => by
        have := htime i j; unfold time; constructor <;> linarith [this.1, this.2]
      rw [Fintype.linearIndependent_iff] at hli
      funext i
      refine sub_eq_zero.1 (hli (fun i => g i - G i j) ?_ i)
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hg, lft_zero]; exact sub_eq_zero.2 (hG j)
    subst hgG
    rw [lft_zero, h j]
    exact (Finset.sum_congr rfl fun i _ => row_zero cs χ hM ha ha' hG i j).symm

include hM in
theorem mem_cl {a : B → B →₀ ℝ} (ha : Lists χ a) : Finset.univ.image a ∈ P6V.clusters χ := HXP6S3Aux.mem_clusters_iff.mpr ha.2

include hM in
/-- the transition element at the time 0 is the partner element, up to the fixed element `c_0` -/
theorem trans_partner {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {r : W} (hr : IsTrans χ a a' 0 r) :
    P6V.Partner χ (Finset.univ.image a) (Finset.univ.image a') (χ.prod false * r * (χ.prod false)⁻¹) := by
  classical
  obtain ⟨G, hG, -⟩ := (FANDET.unitProof_FANDET B W M cs hM χ).2.1 a a' ha ha'
  have hP := FANDET.pair cs χ hM ha ha' hG
  have hG' : IsWindow χ a a' G := fun j => hP.exp' j
  have hc := ha.2
  have hd := ha'.2
  have hg : HXT61.GramLabel cs χ := F82.gramLabelAll_of_middle F84.Opt.g2MiddleAll B W M cs hM χ
  obtain ⟨w, hw⟩ := HXT61.labelSheet_of_gram cs hM χ
    (HXT62.labelsOfCluster cs hM χ) (HXT62.ridgeReflection cs hM χ)
    (fun _ _ h k => HXP6S3Aux.cluster_flip_path (HXP6S3Aux.mem_clusters_iff.mpr h) (HXP6S3Aux.mem_clusters_iff.mpr k))
    (fun _ h => HXP6S3Aux.cluster_xv_span hM (HXP6S3Aux.mem_clusters_iff.mpr h)) hg _ _ hc hd
  have hrw : r = w := by
    refine FANTRANS.basis_unique cs χ hM ha' fun j => ?_
    have hmem : a' j ∈ Finset.univ.image a' := Finset.mem_image_of_mem a' (Finset.mem_univ j)
    have hsp := F79.Base.spec cs hM χ (mem_ap cs χ ha' j)
    rw [(isTrans_zero_iff cs χ hM ha ha' hG' r).1 hr j, hw _ hmem _ hsp.1 hsp.2]
    have : Nonempty B := ⟨j⟩
    have hinv : ∀ i, Function.invFun a (a i) = i := Function.leftInverse_invFun ha.1
    have h := HXT77.labelY_window cs χ (F79.Base.spec cs hM χ) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ)
      (Finset.univ.image a) ha.2 (a' j) (levIdx χ (a' j)) (fun x => G (Function.invFun a x) j)
      (by rw [Finset.sum_image ha.1.injOn]; simp only [hinv]; exact hG j)
    refine (h.trans ?_).symm
    rw [Finset.sum_image ha.1.injOn]
    simp only [hinv]
    rfl
  subst hrw
  intro b hb x hx
  obtain ⟨hp, hap⟩ := HXT41.levIdx_spec cs hM χ (HXT80.mem_aPos_of_isCluster hd hx)
  obtain ⟨hq, hbq⟩ := HXT41.levIdx_spec cs hM χ (HXT80.mem_aPos_of_isCluster hc hb)
  simp only [P6V.lpt, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
    F16.Glue.geometricForm_geometricRepresentation, hw x hx _ hp hap]
  exact HXP6S3Aux.label_pairing_eq_beta hM (HXP6S3Aux.mem_clusters_iff.mpr hc) hb hp hq hap hbq

include hM in
theorem lists_of {a : B → B →₀ ℝ} (hinj : Function.Injective a) (hmem : ∀ i, a i ∈ aPos cs) (hc : ∀ i j, i ≠ j → Compat χ (a i) (a j)) : Lists χ a := by
  refine ⟨hinj, (F76.OneSheet.isCluster_iff cs χ _).mpr ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩⟩
  rw [F44.Bridge.mem_gammaC_iff]
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx; exact hmem j
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact hc i j fun h => hxy (by rw [h])

theorem simple_inj {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := by
  unfold simpleRoot at h
  exact Finsupp.single_left_injective one_ne_zero h

theorem simple_ne_neg (i j : B) : (simpleRoot i : B →₀ ℝ) ≠ -simpleRoot j := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp only [simpleRoot, Finsupp.single_apply, Finsupp.neg_apply, ite_true] at this
  split_ifs at this <;> norm_num at this

include hM in
theorem lists_neg : Lists χ fun i => -simpleRoot i :=
  lists_of cs χ hM (fun i j h => simple_inj (neg_injective h)) (fun i => F44.Vert.neg_simpleRoot_mem_aPos cs i) fun i j hij => F44.Bridge.compat_neg_neg cs hM χ hij

include hM in
theorem lev_zero {i : B} (hi : χ.colour i = false) : levIdx χ (-simpleRoot i) = 0 :=
  HXT41.levIdx_eq cs hM χ (Nat.zero_le _) ⟨-simpleRoot i, ⟨i, hi, rfl⟩, rfl⟩

include hM in
theorem lev_one {i : B} (hi : χ.colour i = true) : levIdx χ (simpleRoot i) = 1 :=
  HXT41.levIdx_eq cs hM χ (by omega) ⟨simpleRoot i, ⟨i, hi, rfl⟩, rfl⟩

include hM in
theorem lev_listZero (i : B) : levIdx χ (listZero χ i) ≤ 1 := by
  unfold listZero
  split_ifs with h
  · exact (lev_one cs χ hM h).le
  · rw [lev_zero cs χ hM (by simpa using h)]; exact Nat.zero_le _

include hM in
theorem lists_zero : Lists χ (listZero χ) := by
  have hm : ∀ i, listZero χ i ∈ aPos cs := fun i => by
    unfold listZero; split_ifs
    · exact F44.Vert.simpleRoot_mem_aPos cs i
    · exact F44.Vert.neg_simpleRoot_mem_aPos cs i
  have hinj : Function.Injective (listZero χ) := by
    intro i j h
    unfold listZero at h
    split_ifs at h
    · exact simple_inj h
    · exact absurd h (simple_ne_neg _ _)
    · exact absurd h.symm (simple_ne_neg _ _)
    · exact simple_inj (neg_injective h)
  have hc : ∀ i j, i ≠ j → levIdx χ (listZero χ j) ≤ levIdx χ (listZero χ i) → Compat χ (listZero χ i) (listZero χ j) := fun i j hij hle => by
    have h1 := HXT41.levIdx_spec cs hM χ (hm i)
    have h2 := HXT41.levIdx_spec cs hM χ (hm j)
    exact HXT90.compat_of_lev_adj cs hM χ h1.1 hle ((lev_listZero cs χ hM i).trans (by omega)) h1.2 h2.2 fun h => hij (hinj h)
  refine lists_of cs χ hM hinj hm fun i j hij => ?_
  rcases le_total (levIdx χ (listZero χ j)) (levIdx χ (listZero χ i)) with h | h
  · exact hc i j hij h
  · exact (F44.Bridge.compat_symm cs hM χ (hm i) (hm j) fun h => hij (hinj h)).2 (hc j i hij.symm h)

include hM in
theorem partner_unique {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {ρ ρ' : W}
    (h : P6V.Partner χ (Finset.univ.image a) (Finset.univ.image a') ρ) (h' : P6V.Partner χ (Finset.univ.image a) (Finset.univ.image a') ρ') : ρ = ρ' := by
  obtain ⟨ρ0, ⟨-, hu⟩, -⟩ := ((P6RHO.unitProof_P6RHO B W M cs hM χ).2 _ (mem_cl cs χ hM ha) _ (mem_cl cs χ hM ha')).2
  rw [hu ρ h, hu ρ' h']

include hM in
/-- a cluster with labels at the times 0 and 1 only has the trivial element with each cluster -/
theorem trans_one {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hl : ∀ i, levIdx χ (a i) ≤ 1) : IsTrans χ a a' 0 1 := by
  obtain ⟨r, hr, -⟩ : ∃! r : W, IsTrans χ a a' 0 r := (FANTRANS.unitProof_FANTRANS B W M cs hM χ a a' ha ha' 0).2.2.2
  have h1 := trans_partner cs χ hM ha ha' hr
  have h2 : P6V.Partner χ (Finset.univ.image a) (Finset.univ.image a') 1 := HXP6S3Aux.identity_partner_of_initial_columns fun b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    have h := HXT41.levIdx_spec cs hM χ (mem_ap cs χ ha i)
    rw [HXP6S3Aux.col_eq_at_level hM h.1 h.2]; exact hl i
  have h3 := partner_unique cs χ hM ha ha' h1 h2
  have h4 : r = 1 := by
    have := congrArg (fun x => (χ.prod false)⁻¹ * x * χ.prod false) h3
    simpa [mul_assoc] using this
  rw [← h4]; exact hr

include hM in
theorem window_R {b : B → B →₀ ℝ} (hb : Lists χ b) : IsWindow χ (fun j => Rphi χ (b j)) b (-1) := by
  intro j
  rw [Finset.sum_eq_single j]
  · rw [(num_R cs χ hM (mem_ap cs χ hb j)).1]; simp
  · intro i _ hij; simp [Matrix.one_apply_ne hij]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem xv_neg (v : B →₀ ℝ) : xv χ (-v) = -xv χ v := map_neg (SGINST.Xl cs χ) v

include hM in
/-- the pair `(R(D), D)` with all labels of `D` before the time `h`: the element is the Coxeter element -/
theorem trans_cox {b : B → B →₀ ℝ} (hb : Lists χ b) (hl : ∀ i, levIdx χ (b i) < χ.order) : IsTrans χ (fun j => Rphi χ (b j)) b 0 (χ.prod true * χ.prod false) := by
  refine (isTrans_zero_iff cs χ hM (lists_R cs χ hM hb) hb (window_R cs χ hM hb) _).2 fun j => ?_
  obtain ⟨-, h⟩ := lev_R cs χ hM (mem_ap cs χ hb j)
  obtain ⟨-, h2, h3⟩ : levIdx χ (b j) < χ.order ∧ _ := h.resolve_right fun h' => absurd h'.1 (not_le.2 (hl j))
  rw [Finset.sum_eq_single j]
  · unfold F79.winSign
    rw [ite_eq_right (by rw [h2]; omega), h3, F44.Orth.xv_cox]; simp
  · intro i _ hij; simp [Matrix.one_apply_ne hij]
  · intro h; exact absurd (Finset.mem_univ j) h

include hM in
/-- the pair `(C_1, C_0)`: the element is `c_0` -/
theorem trans_white : IsTrans χ (fun j => Rphi χ (-simpleRoot j)) (listZero χ) 0 (χ.prod false) := by
  have hord := SGINST.two_le_order cs χ hM
  have hRt : ∀ j, χ.colour j = true → Rphi χ (-simpleRoot j) = simpleRoot j := fun j hj => by
    unfold Rphi
    rw [ite_eq_right, ite_eq_left ⟨j, hj, rfl⟩, neg_neg]
    rintro ⟨i, -, h⟩; exact simple_ne_neg i j h.symm
  have hz1 : ∀ j, χ.colour j = true → listZero χ j = simpleRoot j := fun j hj => ite_eq_left hj
  have hz0 : ∀ j, χ.colour j = false → listZero χ j = -simpleRoot j := fun j hj => ite_eq_right (by rw [hj]; decide)
  let G : Matrix B B ℝ := Matrix.of fun i j => if i = j then (if χ.colour j = true then 1 else -1) else 0
  have hG : IsWindow χ (fun j => Rphi χ (-simpleRoot j)) (listZero χ) G := by
    intro j
    rw [Finset.sum_eq_single j]
    · by_cases hj : χ.colour j = true
      · have hn : num χ (simpleRoot j) (simpleRoot j) = 0 := by unfold num; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [G, Matrix.of_apply, ite_true, ite_eq_left hj, hRt j hj, hz1 j hj, hn, lft_zero, one_smul]
      · have hj' : χ.colour j = false := by simpa using hj
        simp only [G, Matrix.of_apply, ite_true, ite_eq_right hj, hz0 j hj']
        rw [(num_R cs χ hM (F44.Vert.neg_simpleRoot_mem_aPos cs j)).1]; simp
    · intro i _ hij; simp [G, hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine (isTrans_zero_iff cs χ hM (lists_R cs χ hM (lists_neg cs χ hM)) (lists_zero cs χ hM) hG _).2 fun j => ?_
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  have hsq : ∀ (e : Bool) (v : B →₀ ℝ), σ (χ.prod e) (σ (χ.prod e) v) = v := fun e v => by
    rw [← Module.End.mul_apply, ← map_mul, F44.Bridge.prod_mul_self, map_one, Module.End.one_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hj : χ.colour j = true
    · have hx : xv χ (simpleRoot j) = (1 / 2 : ℝ) • ω j := by
        have := HXT190.xv_frame cs χ ω hω 1 j (by rw [hj]; decide)
        have hg : HXT190.gT χ 1 = 1 := by norm_num [HXT190.gT]
        rwa [hg, map_one, Module.End.one_apply, Module.End.one_apply] at this
      simp only [G, Matrix.of_apply, ite_true, ite_eq_left hj, hRt j hj, hz1 j hj, F79.winSign]
      rw [ite_eq_left (by omega), hx, map_smul, F44.Orth.prod_weight_ne cs χ hω (by rw [hj]; decide)]; simp
    · have hj' : χ.colour j = false := by simpa using hj
      have hx : xv χ (-simpleRoot j) = (1 / 2 : ℝ) • σ (χ.prod false) (ω j) := by
        have h0 := HXT190.xv_frame cs χ ω hω 0 j (by rw [hj']; decide)
        have hg : HXT190.gT χ 0 = χ.prod false := by
          have := HXT190.gT_succ χ 0
          have hg1 : HXT190.gT χ (0 + 1) = 1 := by norm_num [HXT190.gT]
          rw [hg1, show decide ((0 : ℤ) % 2 = 1) = false by decide] at this
          exact mul_right_cancel (b := χ.prod false) (by rw [← this, F44.Bridge.prod_mul_self])
        rw [hg] at h0
        rw [← h0]
        congr 1
        rw [F44.Bridge.prod_apply, Finset.sum_eq_single j]
        · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul]; abel
        · intro k hk hkj
          rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkj ((Finset.mem_filter.1 hk).2.trans hj'.symm), mul_zero, zero_smul]
        · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj'⟩) h
      obtain ⟨-, h⟩ := lev_R cs χ hM (F44.Vert.neg_simpleRoot_mem_aPos cs j)
      have hl0 := lev_zero cs χ hM hj'
      obtain ⟨-, h2, h3⟩ : levIdx χ (-simpleRoot j) < χ.order ∧ _ := h.resolve_right fun h' => absurd h'.1 (by rw [hl0]; omega)
      simp only [G, Matrix.of_apply, ite_true, ite_eq_right hj, hz0 j hj', F79.winSign]
      rw [ite_eq_right (by rw [h2]; omega), h3, F44.Orth.xv_cox, hx, map_smul, map_smul, hsq, map_mul, Module.End.mul_apply, hsq,
        F44.Orth.prod_weight_ne cs χ hω (by rw [hj']; decide)]
      simp
  · intro i _ hij; simp [G, hij]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem cox_ne_one (hM : IsIrreducible M) : χ.prod true * χ.prod false ≠ 1 := by
  intro h
  obtain ⟨i⟩ : Nonempty B := hM.1
  have h1 := F44.Bridge.xv_sub cs χ (simpleRoot i)
  rw [h, map_one, Module.End.one_apply, sub_self] at h1
  have := congrArg (fun v : B →₀ ℝ => v i) h1
  simp [simpleRoot] at this

end

theorem unitProof_FTRHO : UNIT_FTRHO := by
  intro B W _ _ M _ _ cs hM χ
  have hord := SGINST.two_le_order cs χ hM
  have h5 : ∀ a' : B → B →₀ ℝ, Lists χ a' → (∀ i, levIdx χ (a' i) < χ.order) →
      Lists χ (fun i => Rphi χ (a' i)) ∧ IsTrans χ (fun i => Rphi χ (a' i)) a' 0 (χ.prod true * χ.prod false) :=
    fun a' ha' hl => ⟨lists_R cs χ hM ha', trans_cox cs χ hM ha' hl⟩
  refine ⟨fun a a' ha ha' r hr ρ => ⟨fun h => partner_unique cs χ hM ha ha' h (trans_partner cs χ hM ha ha' hr), fun h => h ▸ trans_partner cs χ hM ha ha' hr⟩,
    fun a a' ha ha' hl => trans_one cs χ hM ha ha' hl, ⟨lists_zero cs χ hM, fun i => ?_⟩, ⟨lists_R cs χ hM (lists_neg cs χ hM), fun i => ?_, trans_white cs χ hM⟩, h5, ?_⟩
  · unfold listZero
    by_cases h : χ.colour i = true
    · rw [ite_eq_left h, ite_eq_left h, lev_one cs χ hM h]
    · rw [ite_eq_right h, ite_eq_right h, lev_zero cs χ hM (by simpa using h)]
  · by_cases h : χ.colour i = true
    · have e : Rphi χ (-simpleRoot i) = simpleRoot i := by
        unfold Rphi
        rw [ite_eq_right, ite_eq_left ⟨i, h, rfl⟩, neg_neg]
        rintro ⟨k, -, h⟩; exact simple_ne_neg k i h.symm
      rw [ite_eq_left h, e, lev_one cs χ hM h]
    · rw [ite_eq_right h]
      obtain ⟨-, h'⟩ := lev_R cs χ hM (F44.Vert.neg_simpleRoot_mem_aPos cs i)
      have hl0 := lev_zero cs χ hM (show χ.colour i = false by simpa using h)
      obtain ⟨-, h2, -⟩ := h'.resolve_right fun h' => absurd h'.1 (by rw [hl0]; omega)
      rw [h2, hl0]
  · rintro ⟨g, hg⟩
    have hz := lists_zero cs χ hM
    have hR := h5 (listZero χ) hz fun i => lt_of_le_of_lt (lev_listZero cs χ hM i) hord
    have e1 := hg _ _ hR.1 hz _ hR.2
    have e2 := hg _ _ hz hR.1 _ (trans_one cs χ hM hz hR.1 fun i => lev_listZero cs χ hM i)
    refine cox_ne_one cs χ hM (e1.trans ?_)
    rw [inv_mul_eq_one.1 e2.symm, inv_mul_cancel]

end FTRHO
