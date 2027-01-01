/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintSteps
public import Library.Steps.Fussfan
public import Library.Steps.Fusslevone
public import Library.Steps.Rem8
public import Library.Steps.Fantwo
public import Library.Steps.Sigfan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Linked pairs of facets for `m = 1`: Propositions 5.7, 5.8 and 5.9 of the print, in lists

Source: "Cluster parking functions and the doubled cluster fan", Section 5.
A facet `[C, g]` of `CPF(W)` is given by a list `x` of the labels of `C` (places with times in `[0, h + 1]`) and `g`.
-/

namespace PRINTPAIR

open F1 F16 F74 FUSSP1 FUSSFAN Finset MGAL
open HXT41 (levIdx)
open FANCHAR (Lists IsWindow time num)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ}

local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "GG" => SGINST.gal cs χ hM
local notation "gg" => SGINST.cox cs χ

theorem per1 (hm : m = 1) : per χ m = (χ.order : ℤ) + 2 := by subst hm; exact FUSSLEVONE.per_one cs χ

include hM in
/-- the labels of `CPF(W)` as places with times in `[0, h + 1]`: the time is the level, and compatibility is a product `0` -/
theorem dat1 (hm : m = 1) : (∀ z, IsLbl cs χ m z → z.2 ∈ aPos cs ∧ (levIdx χ z.2 : ℤ) = z.1) ∧
    ∀ z w, IsLbl cs χ m z → IsLbl cs χ m w → w.1 ≤ z.1 → z ≠ w → (Compat χ z.2 w.2 ↔ (GG).B (lw χ z) w.2 = 0) := by
  have hp := per1 cs χ hm
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨st, hst, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have hb : ∀ x : ℤ × B, SGINST.rt cs χ x.1 x.2 = ρ cs (χ.prod false) (FANPLACE.dd χ x) := fun x => (FANCONE.kd cs χ x).symm
  obtain ⟨R1, R2, R3⟩ := FANPLACE.roots B W M cs hM χ ω hω st hst (fun x => SGINST.rt cs χ x.1 x.2) hb
  have pl : ∀ z, IsLbl cs χ m z → ∃ i, FANPLACE.Pl χ (z.1, i) ∧ z.2 = SGINST.rt cs χ z.1 i ∧ 0 ≤ z.1 ∧ z.1 ≤ χ.order + 1 := fun z hz => by
    obtain ⟨⟨i, h1, h2⟩, h3, h4⟩ := hz
    exact ⟨i, h1, h2, h3, by omega⟩
  refine ⟨fun z hz => ?_, fun z w hz hw h hne => ?_⟩
  · obtain ⟨i, h1, h2, h3, h4⟩ := pl z hz
    have e0 := R1.mapsTo (show (z.1, i) ∈ {x : ℤ × B | FANPLACE.Pl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1} from ⟨h1, h3, h4⟩)
    have e1 := Finset.mem_coe.1 e0
    have e2 := (R2 (z.1, i) h1 h3 h4).1
    dsimp only at e2
    rw [h2]; exact ⟨e1, e2⟩
  · obtain ⟨i, h1, h2, h3, h4⟩ := pl z hz
    obtain ⟨j, k1, k2, k3, k4⟩ := pl w hw
    have h5 := R3 (z.1, i) (w.1, j) h1 k1 k3 h h4 fun e => hne (by
      have e1 : z.1 = w.1 := congrArg (fun p : ℤ × B => p.1) e
      have e2 : i = j := congrArg (fun p : ℤ × B => p.2) e
      refine Prod.ext e1 ?_
      rw [h2, k2, e1, e2])
    rw [FANPLACE.ipdl cs χ hM hω h1] at h5
    unfold lw
    rw [h2, k2]; exact h5

include hM in
/-- an `m`-cluster for `m = 1` is a cluster of the library -/
theorem lst_lists (hm : m = 1) {x : B → ℤ × V} (hx : Lst cs χ m x) : Lists χ (fun i => (x i).2) := by
  classical
  obtain ⟨d1, d2⟩ := dat1 cs χ hM hm
  have hinj : Function.Injective fun i => (x i).2 := fun i j h => hx.inj (Prod.ext (by rw [← (d1 _ (hx.lbl i)).2, ← (d1 _ (hx.lbl j)).2]; dsimp only at h; rw [h]) h)
  have van : ∀ i j, i ≠ j → (x j).1 ≤ (x i).1 → (GG).B (lw χ (x i)) (x j).2 = 0 := fun i j hij h => by
    have hb := hx.bs cs χ hM m
    rcases eq_or_lt_of_le h with h1 | h1
    · exact (GG).wt_orth (hb.fr i) (by have := hb.fr j; beta_reduce at this; rw [h1] at this; exact this) (fun h2 => hij (hb.inj i j h1.symm h2))
    · exact hb.van j i h1
  have hf : Finset.univ.image (fun i => (x i).2) ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨fun v hv => ?_, fun u hu v hv hne => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact (d1 _ (hx.lbl i)).1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      have hij : i ≠ j := fun h => hne (by rw [h])
      rcases le_total (x j).1 (x i).1 with h | h
      · exact (d2 _ _ (hx.lbl i) (hx.lbl j) h fun e => hij (hx.inj e)).2 (van i j hij h)
      · rw [(F49.C1Api.compat_c1 cs χ).1 _ (d1 _ (hx.lbl i)).1 _ (d1 _ (hx.lbl j)).1]
        exact (d2 _ _ (hx.lbl j) (hx.lbl i) h fun e => hij (hx.inj e).symm).2 (van j i hij.symm h)
  refine ⟨hinj, hf, fun E hE h => Finset.eq_of_subset_of_card_le h ?_⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; exact (F60.gamma_pure cs χ E hE).1

include hM in
/-- a cluster of the library is an `m`-cluster for `m = 1` -/
theorem lists_lst (hm : m = 1) {a : B → V} (ha : Lists χ a) : Lst cs χ m (fun i => ((levIdx χ (a i) : ℤ), a i)) := by
  classical
  have hl : ∀ i, IsLbl cs χ m ((levIdx χ (a i) : ℤ), a i) := fun i => by subst hm; exact FUSSLEVONE.bp_lbl cs χ hM (FANCHAR.mem_ap cs χ ha i)
  have hin : Function.Injective (fun i => ((levIdx χ (a i) : ℤ), a i)) := fun i j h => ha.1 (congrArg Prod.snd h)
  refine mk_lst cs χ hM hl hin fun i j hij h => ?_
  have h1 := ((F16.CpfApi.mem_gammaC_iff χ _).1 ha.2.1).2 (a j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) fun e => hij (ha.1 e).symm
  have h2 := ((dat1 cs χ hM hm).2 _ _ (hl j) (hl i) h fun e => hij (hin e).symm).1 h1
  rw [B_eq, F16.Glue.geometricForm_comm] at h2
  linarith

include hM in
theorem lev1 (hm : m = 1) {x : B → ℤ × V} (hx : Lst cs χ m x) (i : B) : (levIdx χ (x i).2 : ℤ) = (x i).1 := ((dat1 cs χ hM hm).1 _ (hx.lbl i)).2

/-- places at the time difference `h + 1` have the product `0`: for `m = 1` the condition of Lemma 5.6 is empty -/
theorem lnk1 (hm : m = 1) {x y : B → ℤ × V} (hx : Lst cs χ m x) (hy : Lst cs χ m y) : Lnk (GG) (per χ m) (lf cs χ hM m x) (lf cs χ hM m y) := by
  have hp := per1 cs χ hm
  intro s s' a b ha hb h1 h2
  have hL0 := per_pos cs χ m
  have a1 := (clu_lft (T := tw cs χ hM m) hL0 (eps_ne m) (hx.bs cs χ hM m)).sub _ ha
  have b1 := (clu_lft (T := tw cs χ hM m) hL0 (eps_ne m) (hy.bs cs χ hM m)).sub _ hb
  rw [SGINST.gal_h] at h1
  have := FUSSLEVONE.orth_top cs χ hM (x := (s, a)) (x' := (s', b)) ((SGINST.mem_Frm cs χ).1 a1) ((SGINST.mem_Frm cs χ).1 b1) (by dsimp only; omega)
  rw [B_eq, F16.Glue.geometricForm_comm]
  change 2 * M.geometricForm a (lw χ (s', b)) = 0
  rw [this, mul_zero]

variable {x y : B → ℤ × (B →₀ ℝ)} (hm : m = 1) (hx : Lst cs χ m x) (hy : Lst cs χ m y) {u : W}
  (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j))))

include hM hm hx hy hl in
/-- the products of the vectors of two linked facets, in the window of the column -/
theorem claimA (i j : B) : (GG).B (ρ cs u ((GG).X (y j).2)) ((GG).X (x i).2)
    = (GG).B ((GG).X (y j).2) (ρ cs (gg ^ (kp (x i).1 (y j).1)) ((GG).X (x i).2)) := by
  have hbx := hx.bs cs χ hM m
  have hby := hy.bs cs χ hM m
  have hord := per1 cs χ hm
  have ho : (0 : ℤ) ≤ χ.order := by positivity
  rcases lkd_cases cs χ hM m (hx.lbl i) (hy.lbl j) (hl i j) with ⟨hc, w, h1, h2⟩ | ⟨k, k', w, h1, h2, h3, h4⟩
  · change ρ cs w ((GG).X (x i).2) = (GG).X (x i).2 at h1
    change ρ cs w ((GG).X (y j).2) = ρ cs u ((GG).X (y j).2) at h2
    rw [← h2]
    conv_lhs => rw [← h1]
    rw [B_rep]
    by_cases ht : (x i).1 ≤ (y j).1
    · rw [kp, ite_eq_left ht, rep_zero]
    · rw [kp, ite_eq_right ht]
      rcases hc with hc | ⟨hc, -⟩
      · exact absurd (by rw [hc]) ht
      · have h5 := hc 0
        have hs : sh cs χ m 0 (x i) = x i := by
          unfold sh; rw [zero_mul, add_zero, zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]
        rw [hs] at h5
        have h6 := h5 (by omega) (by have := (hy.lbl j).2.1; have := (hx.lbl i).2.2; omega)
        refine (wt_step cs χ hM _ _ ?_).symm
        rw [B_eq, F16.Glue.geometricForm_comm]
        change 2 * M.geometricForm (y j).2 (lw χ (x i)) = 0
        rw [h6, mul_zero]
  · change ρ cs w (ρ cs (gg ^ k) ((GG).X (x i).2)) = (GG).X (x i).2 at h3
    change ρ cs w (ρ cs (gg ^ k') ((GG).X (y j).2)) = ρ cs u ((GG).X (y j).2) at h4
    rw [← h4]
    conv_lhs => rw [← h3]
    rw [B_rep, iso_pow]
    congr 3
    exact congrArg _ (kp_unique (L := per χ m) (hx.lbl i).2.1 (hx.lbl i).2.2 (hy.lbl j).2.1 (hy.lbl j).2.2 (by linarith) (by linarith))

/-- the condition of Proposition 5.7 on `r`: the products of `r l_b` with the `l_a` -/
def Star (χ : Bicolouring cs) (hM : IsIrreducible M) (x : B → ℤ × (B →₀ ℝ)) (z : ℤ × (B →₀ ℝ)) (v : B →₀ ℝ) : Prop :=
  ∀ i, (SGINST.gal cs χ hM).B (lw χ (x i)) v = (SGINST.gal cs χ hM).B (lw χ (x i)) (cs.geometricRepresentation (SGINST.cox cs χ ^ (-kp (x i).1 z.1)) (lw χ z))

include hx in
/-- a vector is fixed by its products with the `l_a` -/
theorem star_uniq {z : ℤ × V} {v v' : V} (h : Star cs χ hM x z v) (h' : Star cs χ hM x z v') : v = v' := by
  rw [← sub_eq_zero]
  refine (hx.bs cs χ hM m).span _ fun i => ?_
  rw [map_sub, sub_eq_zero]; exact (h i).trans (h' i).symm

include hm hx hy hl in
/-- linked pairs satisfy the condition -/
theorem star_lkd (j : B) : Star cs χ hM x (y j) (ρ cs u (lw χ (y j))) := fun i => by
  have h4 := claimA cs χ hM hm hx hy hl i j
  have h5 := iso_pow cs χ hM 0 (kp (x i).1 (y j).1) (lw χ (x i)) (lw χ (y j))
  rw [rep_zero, zero_sub] at h5
  rw [← h5, (GG).symm, (GG).symm _ (lw χ (y j))]; exact h4

include hM hm hx in
/-- the vector of a linked vertex is fixed by its label -/
theorem vec_eq {y y' : B → ℤ × V} (hy : Lst cs χ m y) (hy' : Lst cs χ m y') {u u' : W}
    (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j)))) (hl' : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y' j, ρ cs u' (lw χ (y' j)))) {j : B}
    (h : y' j = y j) : ρ cs u' (lw χ (y' j)) = ρ cs u (lw χ (y j)) :=
  star_uniq cs χ hM hx (h ▸ star_lkd cs χ hM hm hx hy' hl' j) (star_lkd cs χ hM hm hx hy hl j)

variable {G : Matrix B B ℝ} (hG : IsWindow χ (fun i => (x i).2) (fun j => (y j).2) G)

include hM hm hx hy hG in
/-- the number of the lift of `a` in the window of `b`, where `G_ab ≠ 0` -/
theorem num_kp {i j : B} (h : G i j ≠ 0) : num χ (x i).2 (y j).2 = kp (x i).1 (y j).1 := by
  have h1 := PRINTONE.G_top cs χ hM (lst_lists cs χ hM hm hx) (lst_lists cs χ hM hm hy) hG h
  have l1 := lev1 cs χ hM hm hx i
  have l2 := lev1 cs χ hM hm hy j
  have r1 := (hx.lbl i).2; have r2 := (hy.lbl j).2
  rw [per1 cs χ hm] at r1 r2
  unfold time num at h1
  unfold num kp
  rw [l1, l2] at h1 ⊢
  split_ifs at h1 ⊢ <;> first | rfl | omega

/-- the matrix of the vectors: `G_ab` with the sign of the shift -/
noncomputable def Pm (m : ℕ) (x y : B → ℤ × (B →₀ ℝ)) (G : Matrix B B ℝ) : Matrix B B ℝ := Matrix.of fun i j => G i j * ((-1 : ℝ) ^ m) ^ kp (x i).1 (y j).1

include hm in
theorem S_lft (k : ℤ) (v : V) : (tw cs χ hM m).S k v = FANCHAR.lft χ k v := by subst hm; rw [tw_apply, pow_one]; rfl

include hM hm hx hy hG in
/-- the expansion of the weight `l_b` -/
theorem exp1 (j : B) : lw χ (y j) = ∑ i, Pm m x y G i j • ρ cs (gg ^ kp (x i).1 (y j).1) (lw χ (x i)) := by
  have h1 : (y j).2 = ∑ i, G i j • (tw cs χ hM m).S (kp (x i).1 (y j).1) (x i).2 := by
    have := hG j; dsimp only at this
    conv_lhs => rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : G i j = 0
    · rw [h, zero_smul, zero_smul]
    · rw [S_lft cs χ hM hm, num_kp cs χ hM hm hx hy hG h]
  change (GG).X (y j).2 = _
  conv_lhs => rw [h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, X_S, smul_smul]; rfl

include hM in
/-- the matrix `(G_ab)` with the window of the orientation theorem: it is the same matrix -/
theorem win_lift {a a' : B → V} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) : ∀ j, a' j = ∑ i, G i j • F79.winLift χ (levIdx χ (a' j) + 1) (a i) := by
  obtain ⟨G1, h1⟩ := F79.Kit.exists_window F80.Opt77.hx77 cs hM χ a a' ha.1 ha.2
  have hP : SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (HXT41.levIdx χ v : ℤ)) a a' G1 := by
    refine ⟨ha.1, ha'.1, SGINST.base_of_cluster cs χ hM ha.2, SGINST.base_of_cluster cs χ hM ha'.2, fun j => ?_⟩
    conv_lhs => rw [h1 j]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold F79.winLift
    by_cases h : HXT41.levIdx χ (a i) ≤ HXT41.levIdx χ (a' j) + 1
    · rw [ite_eq_left h, ite_eq_left (show (HXT41.levIdx χ (a i) : ℤ) ≤ HXT41.levIdx χ (a' j) + 1 by exact_mod_cast h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ (HXT41.levIdx χ (a i) : ℤ) ≤ HXT41.levIdx χ (a' j) + 1 by exact_mod_cast h), SGINST.deck_neg_one]
  obtain ⟨G2, -, -, hu⟩ := PRINTONE.pair_ex cs χ hM ha ha'
  rw [hu G hG, ← hu G1 fun j => hP.exp' j]
  exact h1

include hM hm hx hy hG in
/-- the transition element `r_0(C, D)`, in the weights of the two lists -/
theorem trans1 : ∃ r : W, ∀ j, ρ cs r (lw χ (y j)) = ∑ i, Pm m x y G i j • lw χ (x i) := by
  have ha := lst_lists cs χ hM hm hx
  have ha' := lst_lists cs χ hM hm hy
  obtain ⟨r, hr⟩ := FANTRANS.trans_zero cs χ hM ha ha'
  refine ⟨r, fun j => (hr j (fun i => G i j) (win_lift cs χ hM ha ha' hG j)).trans ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : G i j = 0
  · unfold Pm; rw [Matrix.of_apply, h, mul_zero, zero_mul, zero_smul, zero_smul]
  · have l1 := lev1 cs χ hM hm hx i
    have l2 := lev1 cs χ hM hm hy j
    have h1 := num_kp cs χ hM hm hx hy hG h
    unfold num kp at h1
    unfold Pm F79.winSign kp
    rw [Matrix.of_apply]
    change _ = _ • xv χ (x i).2
    congr 1
    rw [l1, l2] at h1
    by_cases h2 : (x i).1 ≤ (y j).1
    · rw [ite_eq_left h2, zpow_zero, mul_one, ite_eq_left (by omega), one_mul]
    · rw [ite_eq_right h2] at h1 ⊢
      have h3 : ¬ levIdx χ (x i).2 ≤ levIdx χ (y j).2 + 1 := fun h4 => by
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h1
        exact absurd h1 (by norm_num)
      rw [ite_eq_right h3, hm, pow_one, zpow_neg_one, show ((-1 : ℝ))⁻¹ = -1 by norm_num]; ring

include hM hm hx hy hG in
/-- the vectors with the coefficients of the matrix satisfy the condition of Proposition 5.7 -/
theorem star_G (j : B) : Star cs χ hM x (y j) (∑ i, Pm m x y G i j • lw χ (x i)) := fun i' => by
  have h5 := iso_pow cs χ hM 0 (kp (x i').1 (y j).1) (lw χ (x i')) (lw χ (y j))
  rw [rep_zero, zero_sub] at h5
  rw [← h5]
  conv_rhs => rw [exp1 cs χ hM hm hx hy hG j]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  congr 1
  exact (claimB cs χ hM hx i' i (y j).1).symm

include hM hm hx hy in
/-- **Proposition 5.7** (one direction): the products fix the pairs, so all pairs are linked -/
theorem lkw_of {r : W} (hr : ∀ j, Star cs χ hM x (y j) (ρ cs r (lw χ (y j)))) (i j : B) : LkW cs χ m (x i) (y j) (ρ cs r (lw χ (y j))) := by
  refine ⟨(lkT_iff cs χ hM hx hy).mpr (lnk1 cs χ hM hm hx hy) i j, ?_⟩
  have kr : ∀ j, 0 ≤ (y j).1 + -kp (x i).1 (y j).1 * per χ m - (x i).1 ∧ (y j).1 + -kp (x i).1 (y j).1 * per χ m - (x i).1 < per χ m := by
    intro j
    have r0 := (hx.lbl i).2.1
    have r1 := (hx.lbl i).2.2
    have r2 := (hy.lbl j).2.1
    have r3 := (hy.lbl j).2.2
    unfold kp
    by_cases h : (x i).1 ≤ (y j).1
    · rw [ite_eq_left h]; constructor <;> linarith
    · rw [ite_eq_right h]; constructor <;> linarith
  obtain ⟨r2, hr2⟩ := win' cs χ hM hy ((x i).1 + per χ m - 1)
  have hwi : ∀ j, ρ cs (r * r2) (ρ cs (gg ^ (-kp (x i).1 (y j).1)) (lw χ (y j))) = ρ cs r (lw χ (y j)) := fun j => by
    rw [rmul cs r r2, hr2 j _ (by have := (kr j).1; linarith) (by have := (kr j).2; linarith)]
  refine ⟨-kp (x i).1 (y j).1, r * r2, (kr j).1, (kr j).2, ?_, hwi j⟩
  rw [← sub_eq_zero]
  set d := ρ cs (r * r2) (lw χ (x i)) - lw χ (x i) with hd
  have h9 : ρ cs r⁻¹ d = 0 := by
    refine (hy.bs cs χ hM m).span _ fun j' => ?_
    have h10 := B_rep cs χ hM r (lw χ (y j')) (ρ cs r⁻¹ d)
    rw [rinv'] at h10
    change (GG).B (lw χ (y j')) _ = 0
    rw [← h10, hd, map_sub]
    conv_lhs => enter [1]; rw [← hwi j']
    rw [B_rep, (GG).symm, (GG).symm _ (lw χ (x i)), ← hr j' i, sub_self]
  rw [← rinv' cs r d, h9, map_zero]

/-- the orientation of a list: the sign of the determinant of the roots -/
noncomputable abbrev orl (x : B → ℤ × (B →₀ ℝ)) : SignType := SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det fun i => (x i).2)

include hM hm hx hy hl in
/-- **Proposition 5.8**: the matrix of the imaginary parts is `(sin(π E_ab / L) G_ab)`, and Theorem A gives its sign `o(C) o(D)` -/
theorem det1 {P : Matrix B B ℝ} (hP : ∀ j, ρ cs u (lw χ (y j)) = ∑ i, P i j • lw χ (x i)) :
    (fsM χ m x y P).det ≠ 0 ∧ SignType.sign (fsM χ m x y P).det = orl x * orl y := by
  have ha := lst_lists cs χ hM hm hx
  have ha' := lst_lists cs χ hM hm hy
  obtain ⟨T1, T2, T3, T4, T5, T6⟩ := PRINTPHASE.unitProof_PRINTPHASE B W M cs hM χ
  obtain ⟨G, hG, -⟩ := (T2 _ _ ha ha').1
  have hPG : P = Pm m x y G := by
    obtain ⟨b, hb⟩ := bas cs χ hM hx
    ext i j
    have h1 := star_uniq cs χ hM hx (star_lkd cs χ hM hm hx hy hl j) (star_G cs χ hM hm hx hy hG j)
    rw [hP] at h1
    have h2 := congrArg (fun v => b.repr v i) h1
    have h3 : ∀ Q : Matrix B B ℝ, b.repr (∑ i, Q i j • lw χ (x i)) i = Q i j := fun Q => by
      simp only [← hb]; rw [b.repr_sum_self fun i => Q i j]
    beta_reduce at h2
    rwa [h3, h3] at h2
  have o2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have o2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast o2
  obtain ⟨g0, g1⟩ := T5 _ _ ha ha' G hG
  obtain ⟨g2, g3⟩ := g1 (Real.pi / ((χ.order : ℝ) + 2)) (by positivity) (div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith))
  have hE : fsM χ m x y P = Matrix.of fun i j => Real.sin (Real.pi / ((χ.order : ℝ) + 2) * (FANCHAR.Eab χ (fun i => (x i).2) (fun j => (y j).2) i j : ℝ)) * G i j := by
    ext i j
    unfold fsM
    rw [Matrix.of_apply, Matrix.of_apply, hPG]
    unfold Pm
    rw [Matrix.of_apply]
    by_cases h : G i j = 0
    · rw [h]; ring
    · unfold FANCHAR.Eab time
      rw [num_kp cs χ hM hm hx hy hG h, lev1 cs χ hM hm hx i, lev1 cs χ hM hm hy j]
      have hne : (χ.order : ℝ) + 2 ≠ 0 := by positivity
      subst hm
      unfold kp
      split_ifs with h2
      · rw [zpow_zero, mul_one, mul_comm]
        congr 2
        push_cast; ring
      · rw [zpow_neg_one, pow_one, show ((-1 : ℝ))⁻¹ = -1 by norm_num]
        have : Real.pi / ((χ.order : ℝ) + 2) * (((y j).1 + 1 - ((x i).1 + -1 * ((χ.order : ℤ) + 2)) : ℤ) : ℝ) = (((1 : ℕ) : ℝ) * (((y j).1 : ℝ) - ((x i).1 : ℝ)) + 1) * Real.pi / (((1 : ℕ) : ℝ) * χ.order + 2) + Real.pi := by
          push_cast; field_simp; ring
        rw [this, Real.sin_add_pi]; ring
  rw [hE]
  exact ⟨g2, g3.trans (SIGFAN.goSign_all B W M cs hM χ _ _ ha.1 ha'.1 ha.2 ha'.2 G (win_lift cs χ hM ha ha' hG))⟩

include hM hm hy in
/-- the second cluster at a wall: there is exactly one (Section 2.3 of the print for `E = D ∖ {x}`) -/
theorem other1 (j0 : B) : ∃ y' : B → ℤ × V, Lst cs χ m y' ∧ (∀ i, i ≠ j0 → y' i = y i) ∧ y' j0 ≠ y j0 ∧
    ∀ z : B → ℤ × V, Lst cs χ m z → (∀ i, i ≠ j0 → z i = y i) → z j0 = y j0 ∨ z j0 = y' j0 := by
  classical
  have ha := lst_lists cs χ hM hm hy
  set a : B → V := fun i => (y i).2 with haa
  set E := (Finset.univ.image a).erase (a j0) with hE
  have hgE : E ∈ gammaC χ := (F16.CpfApi.gammaC_isComplex cs χ).2 _ ha.2.1 _ (Finset.erase_subset _ _)
  have hcE : E.card + 1 = Fintype.card B := by
    rw [hE, Finset.card_erase_add_one (Finset.mem_image_of_mem _ (Finset.mem_univ j0)), Finset.card_image_of_injective _ ha.1, Finset.card_univ]
  obtain ⟨v1, v2, h1, h2, h3, h4⟩ := REM8.ridge1 cs χ E hgE hcE
  have im : ∀ z : B → ℤ × V, Lst cs χ m z → (∀ i, i ≠ j0 → z i = y i) → Finset.univ.image (fun i => (z i).2) = insert (z j0).2 E ∧ (z j0).2 ∉ E := fun z hz hzi => by
    have hb := lst_lists cs χ hM hm hz
    have e1 : ∀ v, v ∈ E ↔ ∃ i, i ≠ j0 ∧ (z i).2 = v := fun v => by
      rw [hE, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨p1, i, -, rfl⟩
        have : i ≠ j0 := fun e => p1 (by rw [e])
        exact ⟨i, this, by rw [hzi i this]⟩
      · rintro ⟨i, hi, rfl⟩
        rw [hzi i hi]
        exact ⟨fun e => hi (ha.1 e), i, Finset.mem_univ _, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · ext v
      rw [Finset.mem_image, Finset.mem_insert, e1]
      constructor
      · rintro ⟨i, -, rfl⟩
        by_cases hi : i = j0
        · left; rw [hi]
        · right; exact ⟨i, hi, rfl⟩
      · rintro (rfl | ⟨i, -, rfl⟩)
        · exact ⟨j0, Finset.mem_univ _, rfl⟩
        · exact ⟨i, Finset.mem_univ _, rfl⟩
    · obtain ⟨i, hi, e⟩ := (e1 _).1 h
      exact hi (hb.1 e)
  have two : ∀ z : B → ℤ × V, Lst cs χ m z → (∀ i, i ≠ j0 → z i = y i) → (z j0).2 = v1 ∨ (z j0).2 = v2 := fun z hz hzi => by
    obtain ⟨p1, p2⟩ := im z hz hzi
    have hb := (lst_lists cs χ hM hm hz).2
    rw [p1] at hb
    rcases (h4 _).1 ⟨hb, Finset.subset_insert _ _⟩ with h | h
    · left; have := h ▸ Finset.mem_insert_self (z j0).2 E
      exact (Finset.mem_insert.1 this).resolve_right p2
    · right; have := h ▸ Finset.mem_insert_self (z j0).2 E
      exact (Finset.mem_insert.1 this).resolve_right p2
  obtain ⟨v, hv, hvE, hvc, hvt⟩ : ∃ v, v ≠ a j0 ∧ v ∉ E ∧ IsCluster χ (insert v E) ∧ ∀ z : B → ℤ × V, Lst cs χ m z → (∀ i, i ≠ j0 → z i = y i) → (z j0).2 = a j0 ∨ (z j0).2 = v := by
    rcases two y hy fun _ _ => rfl with h | h
    · exact ⟨v2, fun e => h1 (by rw [← h, e]), h3, ((h4 _).2 (Or.inr rfl)).1, fun z hz hzi => by rw [show a j0 = v1 from h]; exact two z hz hzi⟩
    · exact ⟨v1, fun e => h1 (by rw [e, ← h]), h2, ((h4 _).2 (Or.inl rfl)).1, fun z hz hzi => by rw [show a j0 = v2 from h]; exact (two z hz hzi).symm⟩
  let b : B → V := Function.update a j0 v
  have b0 : b j0 = v := Function.update_self _ _ _
  have bi : ∀ i, i ≠ j0 → b i = a i := fun i hi => Function.update_of_ne hi _ _
  have hbE : ∀ i, i ≠ j0 → a i ∈ E := fun i hi => Finset.mem_erase.2 ⟨fun e => hi (ha.1 e), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hbinj : Function.Injective b := by
    have k : ∀ i, i ≠ j0 → b i ≠ b j0 := fun i hi e => hvE (by rw [← b0, ← e, bi i hi]; exact hbE i hi)
    intro i j h
    by_cases hi : i = j0
    · by_cases hj : j = j0
      · rw [hi, hj]
      · rw [hi] at h; exact absurd h.symm (k j hj)
    · by_cases hj : j = j0
      · rw [hj] at h; exact absurd h (k i hi)
      · rw [bi i hi, bi j hj] at h; exact ha.1 h
  have hbim : Finset.univ.image b = insert v E := by
    ext w
    rw [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨i, -, rfl⟩
      by_cases hi : i = j0
      · left; rw [hi, b0]
      · right; rw [bi i hi]; exact hbE i hi
    · rintro (rfl | h)
      · exact ⟨j0, Finset.mem_univ _, b0⟩
      · obtain ⟨p1, p2⟩ := Finset.mem_erase.1 h
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 p2
        exact ⟨i, Finset.mem_univ _, bi i fun e => p1 (by rw [e])⟩
  have hb : Lists χ b := ⟨hbinj, by rw [hbim]; exact hvc⟩
  have hy' := lists_lst cs χ hM hm hb
  refine ⟨_, hy', fun i hi => ?_, fun e => ?_, fun z hz hzi => ?_⟩
  · rw [bi i hi]; exact Prod.ext (lev1 cs χ hM hm hy i) rfl
  · have := congrArg Prod.snd e; dsimp only at this; rw [b0] at this; exact hv this
  · rcases hvt z hz hzi with h | h
    · left; exact Prod.ext (by rw [← lev1 cs χ hM hm hz, ← lev1 cs χ hM hm hy]; congr 2) h
    · right; rw [b0]; exact Prod.ext (by rw [← lev1 cs χ hM hm hz, h]) h

include hM hm hx hy hl in
/-- **Proposition 5.9, existence**: the second facet at a wall of the second copy -/
theorem sec1 (j0 : B) : ∃ (y' : B → ℤ × (B →₀ ℝ)) (u' : W), Lst cs χ m y' ∧ (∀ i, i ≠ j0 → y' i = y i) ∧ y' j0 ≠ y j0 ∧
    (∀ i, i ≠ j0 → ρ cs u' (lw χ (y' i)) = ρ cs u (lw χ (y i))) ∧ ∀ i j, LkW cs χ m (x i) (y' j) (ρ cs u' (lw χ (y' j))) := by
  obtain ⟨y', hy', h1, h2, -⟩ := other1 cs χ hM hm hy j0
  obtain ⟨G, hG, -⟩ := ((PRINTPHASE.unitProof_PRINTPHASE B W M cs hM χ).2.1 _ _ (lst_lists cs χ hM hm hx) (lst_lists cs χ hM hm hy')).1
  obtain ⟨r, hr⟩ := trans1 cs χ hM hm hx hy' hG
  have hs : ∀ j, Star cs χ hM x (y' j) (ρ cs r (lw χ (y' j))) := fun j => by rw [hr]; exact star_G cs χ hM hm hx hy' hG j
  refine ⟨y', r, hy', h1, h2, fun i hi => star_uniq cs χ hM hx (hs i) ?_, lkw_of cs χ hM hm hx hy' hs⟩
  rw [h1 i hi]; exact star_lkd cs χ hM hm hx hy hl i

include hM hm hx hy hl in
/-- **Proposition 5.9, uniqueness**: among three facets at a wall two are equal -/
theorem wall1 (j0 : B) : ∀ (y1 y2 : B → ℤ × (B →₀ ℝ)) (u1 u2 : W), Lst cs χ m y1 → Lst cs χ m y2 → (∀ i, i ≠ j0 → y1 i = y i) → (∀ i, i ≠ j0 → y2 i = y i) →
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y1 j, ρ cs u1 (lw χ (y1 j)))) → (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y2 j, ρ cs u2 (lw χ (y2 j)))) →
    (y1 j0 = y j0 ∧ ρ cs u1 (lw χ (y1 j0)) = ρ cs u (lw χ (y j0))) ∨ (y2 j0 = y j0 ∧ ρ cs u2 (lw χ (y2 j0)) = ρ cs u (lw χ (y j0))) ∨
      (y2 j0 = y1 j0 ∧ ρ cs u2 (lw χ (y2 j0)) = ρ cs u1 (lw χ (y1 j0))) := by
  intro y1 y2 u1 u2 h1 h2 e1 e2 l1 l2
  obtain ⟨y', -, -, -, hu⟩ := other1 cs χ hM hm hy j0
  rcases hu y1 h1 e1 with h | h
  · exact Or.inl ⟨h, vec_eq cs χ hM hm hx hy h1 hl l1 h⟩
  · rcases hu y2 h2 e2 with h' | h'
    · exact Or.inr (Or.inl ⟨h', vec_eq cs χ hM hm hx hy h2 hl l2 h'⟩)
    · exact Or.inr (Or.inr ⟨h'.trans h.symm, vec_eq cs χ hM hm hx h1 h2 l1 l2 (h'.trans h.symm)⟩)

include hM hm hx hy hl in
/-- **Proposition 5.9, the two sides**: a flip changes the orientation of the cluster, so the determinant of Proposition 5.8 changes its sign -/
theorem flip1 {y' : B → ℤ × V} (hy' : Lst cs χ m y') {u' : W} (hl' : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y' j, ρ cs u' (lw χ (y' j)))) (j0 : B)
    (h1 : ∀ i, i ≠ j0 → y' i = y i) (h2 : y' j0 ≠ y j0) {P P' : Matrix B B ℝ} (hP : ∀ j, ρ cs u (lw χ (y j)) = ∑ i, P i j • lw χ (x i))
    (hP' : ∀ j, ρ cs u' (lw χ (y' j)) = ∑ i, P' i j • lw χ (x i)) : (fsM χ m x y P).det * (fsM χ m x y' P').det < 0 := by
  classical
  have ha := lst_lists cs χ hM hm hy
  have ha' := lst_lists cs χ hM hm hy'
  obtain ⟨-, s1⟩ := det1 cs χ hM hm hx hy hl hP
  obtain ⟨-, s2⟩ := det1 cs χ hM hm hx hy' hl' hP'
  have hup : (fun i => (y' i).2) = Function.update (fun i => (y i).2) j0 (y' j0).2 := by
    funext i
    by_cases hi : i = j0
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi, h1 i hi]
  have hn : (y' j0).2 ∉ Set.range fun i => (y i).2 := by
    rintro ⟨i, hi⟩
    dsimp only at hi
    by_cases h : i = j0
    · subst h
      exact h2 (Prod.ext (by rw [← lev1 cs χ hM hm hy', ← lev1 cs χ hM hm hy, hi]) hi.symm)
    · exact h (ha'.1 (by dsimp only; rw [h1 i h]; exact hi))
  have hf := F84.flipSignAll_holds B W M cs hM χ (fun i => (y i).2) j0 (y' j0).2 ha.1 hn ha.2 (by have := ha'.2; rwa [hup] at this)
  rw [← hup] at hf
  rw [← sign_eq_neg_one_iff, sign_mul, s1, s2]
  rw [← sign_eq_neg_one_iff, sign_mul] at hf
  have h3 : orl x * orl x = 1 := by
    have : orl x ≠ 0 := by
      intro h
      obtain ⟨g1, g2⟩ := det1 cs χ hM hm hx hy hl hP
      rw [h, zero_mul, sign_eq_zero_iff] at g2; exact g1 g2
    revert this; generalize orl x = s; revert s; decide
  calc orl x * orl y * (orl x * orl y') = (orl x * orl x) * (orl y * orl y') := mul_mul_mul_comm _ _ _ _
    _ = -1 := by rw [h3, one_mul]; exact hf

end

end PRINTPAIR
