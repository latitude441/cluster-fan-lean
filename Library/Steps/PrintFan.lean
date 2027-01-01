/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintPair
public import Library.Steps.Fanone
public import Library.Steps.Fancount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem B (1) along the printed proof

Source: "Cluster parking functions and the doubled cluster fan", Theorem B (1) and Section 5 (Propositions 5.7 to 5.10, Lemma 5.12).
Propositions 5.7, 5.8 and 5.9 are in the file `PrintPair`. The sections below give Proposition 5.10, Lemma 5.12 and the fan criterion for `m = 1`. The text of the proofs is
that of the files `Fusspt` and `Fussfan` (the case `m ≥ 2` of the second paper) with `m = 1`; the new parts are the four statements on pairs, the times in Lemma 5.12
and the real vertices.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false

/-! ## 1. Proposition 5.10 for `m = 1` -/

namespace PRINTFAN

open F1 F16 F74 FUSSP1 Finset MGAL

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ}

local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "GG" => SGINST.gal cs χ hM
local notation "gg" => SGINST.cox cs χ

variable {x y : B → ℤ × (B →₀ ℝ)} (hm2 : m = 1) (hx : Lst cs χ m x) (hy : Lst cs χ m y) {u : W}
  (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j)))) {a b : B → ℝ}
  (h0 : ∑ i, a i • lw χ (x i) + ∑ j, b j • ρ cs u (lw χ (y j)) = 0)

include hM hm2 hx hy hl h0 in
/-- under the two sign rules at `t` the sum of the window is 0. -/
theorem nrg {t : ℤ} (hα : ∀ i j, (x i).1 ≤ t → t < (y j).1 → (y j).1 ≤ (x i).1 + χ.order → a i * b j ≤ 0)
    (hβ : ∀ i j, (y j).1 < (x i).1 → ((x i).1 ≤ t ∨ t < (y j).1) → (y j).1 + per χ m ≤ (x i).1 + χ.order → (-1 : ℝ) ^ m * (a i * b j) ≤ 0) :
    Yt cs χ x y a b t = 0 := by
  have hlk := PRINTPAIR.lnk1 cs χ hM hm2 hx hy
  have hbx := hx.bs cs χ hM m
  have hby := hy.bs cs χ hM m
  have hL0 := per_pos cs χ m
  have hh : (GG).h = χ.order := SGINST.gal_h cs χ hM
  have hmx : ∀ i, (x i).2 ∈ lf cs χ hM m x (x i).1 := fun i => (mem_lf cs χ hM hx).mpr ⟨i, 0, by ring, ((tw cs χ hM m).zero _).symm⟩
  have hmy : ∀ j, (y j).2 ∈ lf cs χ hM m y (y j).1 := fun j => (mem_lf cs χ hM hy).mpr ⟨j, 0, by ring, ((tw cs χ hM m).zero _).symm⟩
  have hmy1 : ∀ j, (tw cs χ hM m).S 1 (y j).2 ∈ lf cs χ hM m y ((y j).1 + per χ m) := fun j => (mem_lf cs χ hM hy).mpr ⟨j, 1, by ring, rfl⟩
  have hε : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; norm_num
  have term : ∀ i j, 0 ≤ a i * b j * ((GG).B (lw χ (x i)) (ρ cs u (lw χ (y j))) -
      (GG).B (ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i))) (ρ cs (gg ^ (kp (y j).1 t)) (lw χ (y j)))) := by
    intro i j
    have e0 : (GG).B (lw χ (x i)) (ρ cs u (lw χ (y j))) = (GG).B (ρ cs (gg ^ (kp (x i).1 (y j).1)) (lw χ (x i))) (lw χ (y j)) := by
      rw [(GG).symm, (GG).symm (ρ cs (gg ^ (kp (x i).1 (y j).1)) (lw χ (x i)))]; exact PRINTPAIR.claimA cs χ hM hm2 hx hy hl i j
    rw [e0]
    have k1 := key1 cs χ hM (x i).2 (y j).2
    have k2 := key1 cs χ hM (y j).2 (x i).2
    change (GG).B (lw χ (x i)) (lw χ (y j)) - (GG).B (lw χ (x i)) (ρ cs (gg ^ (-1 : ℤ)) (lw χ (y j))) = (GG).B ((GG).X (y j).2) (x i).2 at k1
    change (GG).B (lw χ (y j)) (lw χ (x i)) - (GG).B (lw χ (y j)) (ρ cs (gg ^ (-1 : ℤ)) (lw χ (x i))) = (GG).B ((GG).X (x i).2) (y j).2 at k2
    rcases le_or_gt (x i).1 (y j).1 with h1 | h1
    · have e1 : kp (x i).1 (y j).1 = 0 := by unfold kp; rw [ite_eq_left h1]
      rw [e1, rep_zero]
      by_cases h2 : (x i).1 ≤ t <;> by_cases h3 : (y j).1 ≤ t
      · have e2 : kp (x i).1 t = 0 := by unfold kp; rw [ite_eq_left h2]
        have e3 : kp (y j).1 t = 0 := by unfold kp; rw [ite_eq_left h3]
        rw [e2, e3, rep_zero, rep_zero, sub_self, mul_zero]
      · have e2 : kp (x i).1 t = 0 := by unfold kp; rw [ite_eq_left h2]
        have e3 : kp (y j).1 t = -1 := by unfold kp; rw [ite_eq_right h3]
        rw [e2, e3, rep_zero, k1]
        rcases le_or_gt (y j).1 ((x i).1 + χ.order) with h4 | h4
        · refine mul_nonneg_of_nonpos_of_nonpos (hα i j h2 (not_le.mp h3) h4) ?_
          exact (GG).wt_nonpos (hby.fr j) (by rw [hh]; omega) (by omega) (hbx.fr i)
        · rw [hlk _ _ _ _ (hmx i) (hmy j) (by rw [hh]; omega) (by have := (hy.lbl j).2.2; have := (hx.lbl i).2.1; omega), mul_zero]
      · omega
      · have e2 : kp (x i).1 t = -1 := by unfold kp; rw [ite_eq_right h2]
        have e3 : kp (y j).1 t = -1 := by unfold kp; rw [ite_eq_right h3]
        rw [e2, e3, B_rep, sub_self, mul_zero]
    · have e1 : kp (x i).1 (y j).1 = -1 := by unfold kp; rw [ite_eq_right (by omega)]
      rw [e1]
      have main : ((x i).1 ≤ t ∨ t < (y j).1) → 0 ≤ a i * b j * ((GG).B (ρ cs (gg ^ (-1 : ℤ)) (lw χ (x i))) (lw χ (y j)) - (GG).B (lw χ (x i)) (lw χ (y j))) := by
        intro h2
        have e5 : (GG).B (ρ cs (gg ^ (-1 : ℤ)) (lw χ (x i))) (lw χ (y j)) - (GG).B (lw χ (x i)) (lw χ (y j)) = -(GG).B ((GG).X (x i).2) (y j).2 := by
          rw [← k2, (GG).symm (ρ cs (gg ^ (-1 : ℤ)) (lw χ (x i))), (GG).symm (lw χ (x i))]; ring
        have e6 : (GG).B ((GG).X ((tw cs χ hM m).S 1 (y j).2)) (x i).2 = (-1 : ℝ) ^ m * -(GG).B ((GG).X (x i).2) (y j).2 := by
          rw [(tw cs χ hM m).one, Xdeck, (GG).euler']
        rw [e5]
        rcases le_or_gt ((y j).1 + per χ m) ((x i).1 + χ.order) with h4 | h4
        · have h5 := hβ i j h1 h2 h4
          have h6 := (GG).wt_nonpos ((clu_lft (T := tw cs χ hM m) hL0 (eps_ne m) hby).sub _ (hmy1 j)) (s := (x i).1) (by rw [hh]; omega)
            (by have := (hx.lbl i).2.2; have := (hy.lbl j).2.1; omega) (hbx.fr i)
          rw [e6] at h6
          have h7 := mul_nonneg_of_nonpos_of_nonpos h5 h6
          have h8 : (-1 : ℝ) ^ m * (a i * b j) * ((-1 : ℝ) ^ m * -(GG).B ((GG).X (x i).2) (y j).2) = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (a i * b j * -(GG).B ((GG).X (x i).2) (y j).2) := by ring
          rw [h8, hε, one_mul] at h7; exact h7
        · have h6 := hlk _ _ _ _ (hmx i) (hmy1 j) (by rw [hh]; omega) (by omega)
          rw [e6] at h6
          rw [(mul_eq_zero.mp h6).resolve_left (eps_ne m), mul_zero]
      by_cases h2 : (x i).1 ≤ t <;> by_cases h3 : (y j).1 ≤ t
      · have e2 : kp (x i).1 t = 0 := by unfold kp; rw [ite_eq_left h2]
        have e3 : kp (y j).1 t = 0 := by unfold kp; rw [ite_eq_left h3]
        rw [e2, e3, rep_zero, rep_zero]; exact main (Or.inl h2)
      · omega
      · have e2 : kp (x i).1 t = -1 := by unfold kp; rw [ite_eq_right h2]
        have e3 : kp (y j).1 t = 0 := by unfold kp; rw [ite_eq_left h3]
        rw [e2, e3, rep_zero, sub_self, mul_zero]
      · have e2 : kp (x i).1 t = -1 := by unfold kp; rw [ite_eq_right h2]
        have e3 : kp (y j).1 t = -1 := by unfold kp; rw [ite_eq_right h3]
        rw [e2, e3, B_rep]; exact main (Or.inr (not_le.mp h3))
  have hP := expandB cs χ hM (fun i => lw χ (x i)) (fun j => ρ cs u (lw χ (y j))) a b
  have hY := expandB cs χ hM (fun i => ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i))) (fun j => ρ cs (gg ^ (kp (y j).1 t)) (lw χ (y j))) a b
  rw [h0, map_zero] at hP
  have f1 : ∀ i i', (GG).B (ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i))) (ρ cs (gg ^ (kp (x i').1 t)) (lw χ (x i'))) = (GG).B (lw χ (x i)) (lw χ (x i')) :=
    fun i i' => claimB cs χ hM hx i i' t
  have f2 : ∀ i i', (GG).B (ρ cs (gg ^ (kp (y i).1 t)) (lw χ (y i))) (ρ cs (gg ^ (kp (y i').1 t)) (lw χ (y i'))) = (GG).B (ρ cs u (lw χ (y i))) (ρ cs u (lw χ (y i'))) :=
    fun i i' => (claimB cs χ hM hy i i' t).trans (B_rep cs χ hM u _ _).symm
  have h1 : 0 ≤ ∑ i, ∑ j, a i * b j * ((GG).B (lw χ (x i)) (ρ cs u (lw χ (y j))) -
      (GG).B (ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i))) (ρ cs (gg ^ (kp (y j).1 t)) (lw χ (y j)))) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => term i j
  simp only [mul_sub, Finset.sum_sub_distrib] at h1
  simp only [f1, f2] at hY
  have h2 : (GG).B (Yt cs χ x y a b t) (Yt cs χ x y a b t) ≤ 0 := by
    unfold Yt; rw [hY]
    linarith
  by_contra hne
  have := F16.Glue.geometricForm_pos cs _ hne
  rw [B_eq] at h2; linarith

variable {p q : B → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
  (h0' : ∑ i, (p i * sa cs χ m (x i).1) • lw χ (x i) + ∑ j, (q j * sb cs χ m (y j).1) • ρ cs u (lw χ (y j)) = 0)

include hM hm2 hx hy hl h0' hp hq in
/-- the windows that begin near a half turn -/
theorem good {s k : ℤ} (h1 : 0 ≤ s) (h3 : 2 * k - 1 ≤ (m : ℤ) * s - m * k * χ.order) (h4 : (m : ℤ) * s - m * k * χ.order ≤ m + 2 * k) :
    Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (s - 1) = 0 := by
  have hL0 := per_pos cs χ m
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hper : per χ m = (m : ℤ) * χ.order + 2 := rfl
  have hm3 : (1 : ℤ) ≤ m := by rw [hm2]; norm_num
  refine nrg cs χ hM hm2 hx hy hl h0' (fun i j h5 h6 h7 => ?_) fun i j h5 h6 h7 => ?_
  · have e1 := mul_le_mul_of_nonneg_left (show (x i).1 ≤ s - 1 by omega) hm0
    have e2 := mul_le_mul_of_nonneg_left (show s - χ.order ≤ (x i).1 by omega) hm0
    have e3 := mul_le_mul_of_nonneg_left (show s ≤ (y j).1 by omega) hm0
    have e4 := mul_le_mul_of_nonneg_left (show (y j).1 ≤ s - 1 + χ.order by omega) hm0
    have a1 := sg (N := (m : ℤ) * (x i).1) (k := k - 1) hL0 (by rw [hper]; linarith) (by rw [hper]; linarith)
    have a2 := sg (N := (m : ℤ) * (y j).1 + 1) (k := k) hL0 (by rw [hper]; linarith) (by rw [hper]; linarith)
    rw [zpow_sub_one₀ (by norm_num)] at a1
    have a3 := mul_nonneg a1 a2
    have a4 : ((-1 : ℝ) ^ k * (-1)⁻¹ * sa cs χ m (x i).1) * ((-1 : ℝ) ^ k * sb cs χ m (y j).1) = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * -(sa cs χ m (x i).1 * sb cs χ m (y j).1) := by
      rw [show ((-1 : ℝ))⁻¹ = -1 by norm_num]; ring
    change 0 ≤ ((-1 : ℝ) ^ k * (-1)⁻¹ * sa cs χ m (x i).1) * ((-1 : ℝ) ^ k * sb cs χ m (y j).1) at a3
    rw [a4, ee, one_mul] at a3
    have a5 := mul_nonneg (mul_nonneg (hp i) (hq j)) a3
    calc p i * sa cs χ m (x i).1 * (q j * sb cs χ m (y j).1) = -(p i * q j * -(sa cs χ m (x i).1 * sb cs χ m (y j).1)) := by ring
      _ ≤ 0 := by linarith
  · have r1 := (hx.lbl i).2.2
    have r2 := (hy.lbl j).2.1
    have e1 := mul_le_mul_of_nonneg_left (show (x i).1 ≤ per χ m by omega) hm0
    have e2 := mul_le_mul_of_nonneg_left (show per χ m - χ.order ≤ (x i).1 by omega) hm0
    have e3 := mul_le_mul_of_nonneg_left r2 hm0
    have e4 := mul_le_mul_of_nonneg_left (show (y j).1 ≤ χ.order - 1 by omega) hm0
    have a1 := sg (N := (m : ℤ) * (x i).1) (k := (m : ℤ) - 1) hL0 (by rw [mul_sub] at e2; linarith) (by linarith)
    have a2 := sg (N := (m : ℤ) * (y j).1 + 1) (k := 0) hL0 (by linarith) (by rw [hper]; linarith)
    rw [zpow_sub_one₀ (by norm_num), zpow_natCast] at a1
    rw [zpow_zero, one_mul] at a2
    have a3 := mul_nonneg a1 a2
    change 0 ≤ ((-1 : ℝ) ^ m * (-1)⁻¹ * sa cs χ m (x i).1) * sb cs χ m (y j).1 at a3
    have a5 := mul_nonneg (mul_nonneg (hp i) (hq j)) a3
    calc (-1 : ℝ) ^ m * (p i * sa cs χ m (x i).1 * (q j * sb cs χ m (y j).1)) = -(p i * q j * ((-1 : ℝ) ^ m * (-1)⁻¹ * sa cs χ m (x i).1 * sb cs χ m (y j).1)) := by
          rw [show ((-1 : ℝ))⁻¹ = -1 by norm_num]; ring
      _ ≤ 0 := by linarith

include hM hm2 hx hy hl h0' hp hq in
/-- each time lies in a block -/
theorem cover {τ : ℤ} (h1 : 0 ≤ τ) (h2 : τ < per χ m) : (∀ i, (x i).1 = τ → p i * sa cs χ m (x i).1 = 0) ∧ ∀ j, (y j).1 = τ → q j * sb cs χ m (y j).1 = 0 := by
  have hL0 := per_pos cs χ m
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hm2' : (m : ℤ) = 1 := by rw [hm2]; norm_num
  have hper : per χ m = (m : ℤ) * χ.order + 2 := rfl
  have hh2 : (2 : ℤ) ≤ χ.order := by exact_mod_cast two_le_ord cs χ hM
  have gd := fun {s k : ℤ} => good (s := s) (k := k) cs χ hM hm2 hx hy hl hp hq h0'
  -- the end of the last window
  have last : Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (per χ m - 1) = 0 := by
    have h3 := gd (s := 0) (k := 0) le_rfl (by simp) (by simp)
    have h4 : (GG).c (Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (0 - 1)) =
        Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (per χ m - 1) := by
      unfold Yt
      simp only [map_add, map_sum, map_smul]
      have h5 : ∀ (z : B → ℤ × V), Lst cs χ m z → ∀ i, (GG).c (ρ cs (gg ^ (kp (z i).1 (0 - 1))) (lw χ (z i))) = ρ cs (gg ^ (kp (z i).1 (per χ m - 1))) (lw χ (z i)) := by
        intro z hz i
        have := (hz.lbl i).2
        unfold kp
        rw [ite_eq_right (by omega), ite_eq_left (by omega), g_ginv, rep_zero]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [h5 x hx]
      · exact Finset.sum_congr rfl fun i _ => by rw [h5 y hy]
    rw [← h4, h3, map_zero]
  -- one block with one sign
  have blk : ∀ s s' k : ℤ, Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (s - 1) = 0 →
      Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (s' - 1) = 0 → s ≤ τ → τ < s' → s' ≤ s + χ.order →
      k * per χ m ≤ m * s → (m : ℤ) * (s' - 1) + 1 ≤ (k + 1) * per χ m →
      (∀ i, (x i).1 = τ → p i * sa cs χ m (x i).1 = 0) ∧ ∀ j, (y j).1 = τ → q j * sb cs χ m (y j).1 = 0 := by
    intro s s' k g1 g2 g3 g4 g5 g6 g7
    have h3 := block cs χ hM hx hy g1 g2 g5 (by omega) (σ := (-1 : ℝ) ^ k) (zpow_ne_zero _ (by norm_num)) (fun i h5 h6 => ?_) fun i h5 h6 => ?_
    · exact ⟨fun i h => h3.1 i (by omega) (by omega), fun i h => h3.2 i (by omega) (by omega)⟩
    · have e1 := mul_le_mul_of_nonneg_left h5 hm0
      have e2 := mul_le_mul_of_nonneg_left (show (x i).1 ≤ s' - 1 by omega) hm0
      have := mul_nonneg (hp i) (sg (N := (m : ℤ) * (x i).1) (k := k) hL0 (by linarith) (by linarith))
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by change _ = (-1 : ℝ) ^ k * (p i * Real.sin _); ring
    · have e1 := mul_le_mul_of_nonneg_left h5 hm0
      have e2 := mul_le_mul_of_nonneg_left (show (y i).1 ≤ s' - 1 by omega) hm0
      have := mul_nonneg (hq i) (sg (N := (m : ℤ) * (y i).1 + 1) (k := k) hL0 (by linarith) (by linarith))
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by change _ = (-1 : ℝ) ^ k * (q i * Real.sin _); ring
  rcases eq_or_lt_of_le h1 with rfl | h3
  · -- time 0
    exact blk 0 1 0 (gd (k := 0) le_rfl (by simp) (by simp)) (gd (s := 1) (k := 0) (by norm_num) (by simp) (by simp)) le_rfl (by norm_num)
      (by linarith) (by simp) (by rw [hper]; nlinarith)
  obtain ⟨k, j, hk, hj0, hj1⟩ : ∃ k j : ℤ, τ = k * χ.order + 1 + j ∧ 0 ≤ j ∧ j < χ.order := by
    refine ⟨(τ - 1) / χ.order, (τ - 1) % χ.order, ?_, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have := Int.emod_add_mul_ediv (τ - 1) χ.order
    linarith [mul_comm (χ.order : ℤ) ((τ - 1) / χ.order)]
  have hk0 : 0 ≤ k := by
    by_contra hcon
    have : k * χ.order ≤ -1 * χ.order := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hkm : k ≤ m := by
    by_contra hcon
    have : ((m : ℤ) + 1) * χ.order ≤ k * χ.order := mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [hper] at h2; linarith
  -- the good windows
  have gA : ∀ k : ℤ, 0 ≤ k → 2 * k - 1 ≤ m → Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (k * χ.order + 1 - 1) = 0 := by
    intro k g1 g2
    have g5 := mul_nonneg g1 (show (0 : ℤ) ≤ χ.order by omega)
    exact gd (k := k) (by linarith) (by linarith) (by linarith)
  have gB : ∀ k : ℤ, 0 ≤ k → (m : ℤ) ≤ 2 * k → k ≤ m → Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (k * χ.order + 2 - 1) = 0 := by
    intro k g1 g2 g3
    rcases eq_or_lt_of_le g3 with rfl | g3
    · exact last
    · have g4 := mul_le_mul_of_nonneg_right (show k ≤ (m : ℤ) - 1 by omega) (show (0 : ℤ) ≤ χ.order by omega)
      have g5 := mul_nonneg g1 (show (0 : ℤ) ≤ χ.order by omega)
      exact gd (k := k) (by linarith) (by linarith) (by linarith)
  have gB' : ∀ k : ℤ, 0 ≤ k → (m : ℤ) ≤ 2 * k → 2 * k - 1 ≤ m → Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (k * χ.order + 2 - 1) = 0 :=
    fun k g1 g2 g3 => gB k g1 g2 (by omega)
  by_cases c1 : 2 * k < m
  · -- block `[kh+1, (k+1)h+1)`
    refine blk (k * χ.order + 1) ((k + 1) * χ.order + 1) k (gA k hk0 (by omega)) (gA (k + 1) (by omega) (by omega)) (by omega) (by linarith) (by linarith) (by rw [hper]; linarith) (by rw [hper]; linarith)
  · by_cases c2 : j = 0
    · subst c2
      by_cases c3 : 2 * k - 1 ≤ m
      · -- the second single time
        by_cases c4 : 2 * k = m
        · exact blk (k * χ.order + 1) (k * χ.order + 2) k (gA k hk0 c3) (gB' k hk0 (by omega) c3) (by omega) (by omega) (by omega) (by rw [hper]; linarith) (by rw [hper]; linarith)
        · have c5 : (m : ℤ) + 1 ≤ 2 * k := by omega
          exact blk (k * χ.order + 1) (k * χ.order + 2) (k - 1) (gA k hk0 c3) (gB' k hk0 (by omega) c3) (by omega) (by omega) (by omega) (by rw [hper]; nlinarith) (by rw [hper]; linarith)
      · exact blk ((k - 1) * χ.order + 2) (k * χ.order + 2) (k - 1) (gB (k - 1) (by omega) (by omega) (by omega)) (gB k hk0 (by omega) hkm) (by linarith) (by omega) (by linarith)
          (by rw [hper]; linarith) (by rw [hper]; linarith)
    · have hkm' : k ≤ (m : ℤ) - 1 := by
        by_contra hcon
        have : k = m := by omega
        rw [this] at hk; rw [hper] at h2; omega
      exact blk (k * χ.order + 2) ((k + 1) * χ.order + 2) k (gB k hk0 (by omega) hkm) (gB (k + 1) (by omega) (by omega) (by omega)) (by omega) (by linarith) (by linarith)
        (by rw [hper]; linarith) (by rw [hper]; linarith)

end

/-- **Proposition 5.10** for `m = 1`: if a combination of the rays of a linked pair with coefficients `≥ 0` is real, each ray with a coefficient `> 0` is real -/
theorem pt1 (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : m = 1) (x y : B → ℤ × (B →₀ ℝ)) (hx : Lst cs χ m x) (hy : Lst cs χ m y) (u : W)
    (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j))))
    (p q : B → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (h0 : (∑ i, (p i * Real.sin ((m : ℝ) * ((x i).1 : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2))) • lw χ (x i)) +
        (∑ j, (q j * Real.sin (((m : ℝ) * ((y j).1 : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2))) • cs.geometricRepresentation u (lw χ (y j))) = 0) :
      (∀ i, p i * Real.sin ((m : ℝ) * ((x i).1 : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) = 0) ∧
      ∀ j, q j * Real.sin (((m : ℝ) * ((y j).1 : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2)) = 0 := by
  have ea : ∀ t : ℤ, Real.sin ((m : ℝ) * (t : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) = sa cs χ m t := fun t => by
    unfold sa per; push_cast; rfl
  have eb : ∀ t : ℤ, Real.sin (((m : ℝ) * (t : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2)) = sb cs χ m t := fun t => by
    unfold sb per; push_cast; rfl
  simp only [ea, eb] at h0 ⊢
  constructor
  · intro i
    exact (cover cs χ hM hm hx hy hl hp hq h0 (hx.lbl i).2.1 (hx.lbl i).2.2).1 i rfl
  · intro j
    exact (cover cs χ hM hm hx hy hl hp hq h0 (hy.lbl j).2.1 (hy.lbl j).2.2).2 j rfl


/-- **the first part of Lemma 5.12** for `m = 1`: the times of the labels of a pair of facets whose cone contains the point -/
theorem star1 (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : m = 1) (x y : B → ℤ × (B →₀ ℝ)) (hx : Lst cs χ m x) (hy : Lst cs χ m y) (u : W)
    (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j))))
    (T : ℤ) (hT : T = ((m : ℤ) + 1) / 2 * χ.order + 1) (hC0 : ∀ a, IsPl cs χ a → a.1 = 0 → ∃ i, x i = a)
    (hCe : Even m → ∀ a, IsPl cs χ a → a.1 = T → ∃ i, x i = a) (hCo : Odd m → ∀ a, IsPl cs χ a → a.1 = T → ∃ j, y j = a) :
      (∀ i, (x i).1 = 0 ∨ (x i).1 = T ∨ (Odd m ∧ (x i).1 = T - χ.order)) ∧
      ∀ j, (y j).1 = 0 ∨ (y j).1 = χ.order ∨ (y j).1 = T ∨ (Even m ∧ (y j).1 = T + χ.order) := by
  have hh : (SGINST.gal cs χ hM).h = χ.order := SGINST.gal_h cs χ hM
  have h2h : (2 : ℤ) ≤ χ.order := by exact_mod_cast two_le_ord cs χ hM
  have hper := PRINTPAIR.per1 cs χ hm
  have hT1 : T = χ.order + 1 := by rw [hT, hm]; norm_num
  have ho : Odd m := by rw [hm]; exact odd_one
  have hbx := hx.bs cs χ hM m
  have hby := hy.bs cs χ hM m
  have full : ∀ (z : B → ℤ × (B →₀ ℝ)) (t : ℤ), (∀ a, IsPl cs χ a → a.1 = t → ∃ i, z i = a) → ∀ a ∈ (SGINST.gal cs χ hM).Fr t, ∃ i, z i = (t, a) := fun z t h a ha =>
    h (t, a) ((SGINST.mem_Frm cs χ).mp ha) rfl
  have f0 := full x 0 hC0
  have f1 := full y T (hCo ho)
  constructor
  · intro i
    have r := (hx.lbl i).2
    rcases eq_or_lt_of_le r.1 with h | h
    · exact Or.inl h.symm
    right
    obtain ⟨k, hk⟩ := later _ (hbx.fr i) h fun a ha => by
      obtain ⟨i', hi'⟩ := f0 a ha
      have := hbx.van i' i (by rw [hi']; exact h)
      rw [hi'] at this; exact this
    rw [hh] at hk
    rcases Nat.lt_or_ge k 2 with h3 | h3
    · interval_cases k
      · right; exact ⟨ho, by rw [hk, hT1]; push_cast; ring⟩
      · left; rw [hk, hT1]; push_cast; ring
    · exfalso
      have h4 := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ (k : ℤ) by exact_mod_cast h3) (show (0 : ℤ) ≤ χ.order by omega)
      omega
  · intro j
    have r := (hy.lbl j).2
    rcases eq_or_lt_of_le (show (y j).1 ≤ T by omega) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    obtain ⟨k, hk⟩ := earlier _ (hby.fr j) h fun a ha => by
      obtain ⟨j', hj'⟩ := f1 a ha
      have := hby.van j j' (by rw [hj']; exact h)
      rw [hj'] at this; exact this
    rw [hh] at hk
    rcases Nat.lt_or_ge k 2 with h3 | h3
    · interval_cases k
      · right; left; rw [hk, hT1]; push_cast; ring
      · left; rw [hk, hT1]; push_cast; ring
    · exfalso
      have h4 := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ (k : ℤ) by exact_mod_cast h3) (show (0 : ℤ) ≤ χ.order by omega)
      omega


end PRINTFAN

/-! ## 2. The fan of the linked pairs for `m = 1` -/

namespace PRINTFAN

open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN
open Matrix

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Al
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ}
local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "GG" => SGINST.gal cs χ hM
local notation "gg" => SGINST.cox cs χ

variable {x y : B → ℤ × (B →₀ ℝ)} (hm : m = 1) (hx : Lst cs χ m x) (hy : Lst cs χ m y) {u : W}
  (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j))))
include hM hm hx hy hl

/-- the rays of a linked pair of facets are independent -/
theorem ind_pair {p q : B → ℝ} (h : ∑ i, p i • rr cs χ m false (x i) (lw χ (x i)) + ∑ j, q j • rr cs χ m true (y j) (ρ cs u (lw χ (y j))) = 0) :
    p = 0 ∧ q = 0 := by
  obtain ⟨b, hb⟩ := bas cs χ hM hx
  let P : Matrix B B ℝ := Matrix.of fun i j => b.repr (ρ cs u (lw χ (y j))) i
  have hP : ∀ j, ρ cs u (lw χ (y j)) = ∑ i, P i j • lw χ (x i) := fun j => by
    conv_lhs => rw [← b.sum_repr (ρ cs u (lw χ (y j)))]
    exact Finset.sum_congr rfl fun i _ => by rw [hb]; rfl
  have hdet := (PRINTPAIR.det1 cs χ hM hm hx hy hl hP).1
  let θ : B → ℝ := fun i => FUSSFAN.ang cs χ m false (x i).1
  have hdel : ∀ i i', b.repr (lw χ (x i')) i = if i' = i then 1 else 0 := fun i i' => by rw [← hb, b.repr_self, Finsupp.single_apply]
  have hq : q = 0 := by
    have h1 := congrArg (pr1 b θ (fun i => -Real.sin (θ i)) (fun i => Real.cos (θ i))) h
    have h2 : fsM χ m x y P *ᵥ q = 0 := by
      funext i
      have h3 := congrFun h1 i
      rw [map_add, map_sum, map_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, map_zero, Pi.zero_apply, Finset.sum_eq_zero, zero_add] at h3
      · rw [Pi.zero_apply, ← h3]
        unfold Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Pi.smul_apply, pr1_apply, rr_eq, smul_eq_mul]
        dsimp only
        rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
        change P i j * Real.sin _ * q j = q j * (-Real.sin (θ i) * (Real.cos _ * P i j) + Real.cos (θ i) * (Real.sin _ * P i j))
        rw [← ang_sub cs χ, Real.sin_sub]; ring
      · intro i' _
        rw [map_smul, Pi.smul_apply, pr1_apply, rr_eq]
        dsimp only
        rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hdel]
        split_ifs with h4
        · subst h4; simp only [smul_eq_mul, mul_one]; change p i' * (-Real.sin (θ i') * Real.cos (θ i') + Real.cos (θ i') * Real.sin (θ i')) = 0; ring
        · simp
    have h3 : IsUnit (fsM χ m x y P).det := isUnit_iff_ne_zero.2 hdet
    have h4 := congrArg (fun v => (fsM χ m x y P)⁻¹ *ᵥ v) h2
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h3] using h4
  refine ⟨?_, hq⟩
  have h1 := congrArg (pr1 b θ (fun i => Real.cos (θ i)) (fun i => Real.sin (θ i))) h
  funext i
  have h3 := congrFun h1 i
  rw [hq] at h3
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_zero] at h3
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i] at h3
  · rw [map_smul, Pi.smul_apply, pr1_apply, rr_eq] at h3
    dsimp only at h3
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hdel, if_pos rfl] at h3
    simp only [smul_eq_mul, mul_one] at h3
    change p i * (Real.cos (θ i) * Real.cos (θ i) + Real.sin (θ i) * Real.sin (θ i)) = 0 at h3
    rw [show Real.cos (θ i) * Real.cos (θ i) + Real.sin (θ i) * Real.sin (θ i) = 1 by nlinarith [Real.sin_sq_add_cos_sq (θ i)], mul_one] at h3
    exact h3
  · intro i' _ hne
    rw [map_smul, Pi.smul_apply, pr1_apply, rr_eq]
    dsimp only
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hdel, if_neg hne]
    simp
  · intro h; exact absurd (Finset.mem_univ i) h

/-- the functional of a wall: it is 1 at the removed ray, 0 at the other rays, and `< 0` at the new ray of the other facet at the wall -/
theorem sep_pair (j0 : B) : ∃ ℓ : (V × V) →ₗ[ℝ] ℝ, (∀ i, ℓ (rr cs χ m false (x i) (lw χ (x i))) = 0) ∧
    (∀ j, ℓ (rr cs χ m true (y j) (ρ cs u (lw χ (y j)))) = if j = j0 then 1 else 0) ∧
    ∀ (y' : B → ℤ × V) (u' : W), Lst cs χ m y' → (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y' j, ρ cs u' (lw χ (y' j)))) →
      (∀ i, i ≠ j0 → y' i = y i) → y' j0 ≠ y j0 → ℓ (rr cs χ m true (y' j0) (ρ cs u' (lw χ (y' j0)))) < 0 := by
  obtain ⟨b, hb⟩ := bas cs χ hM hx
  let PP : (B → ℤ × V) → W → Matrix B B ℝ := fun y u => Matrix.of fun i j => b.repr (ρ cs u (lw χ (y j))) i
  have hP : ∀ y u j, ρ cs u (lw χ (y j)) = ∑ i, PP y u i j • lw χ (x i) := fun y u j => by
    conv_lhs => rw [← b.sum_repr (ρ cs u (lw χ (y j)))]
    exact Finset.sum_congr rfl fun i _ => by rw [hb]; rfl
  have hdet := (PRINTPAIR.det1 cs χ hM hm hx hy hl (hP y u)).1
  let θ : B → ℝ := fun i => FUSSFAN.ang cs χ m false (x i).1
  have hdel : ∀ i i', b.repr (lw χ (x i')) i = if i' = i then 1 else 0 := fun i i' => by rw [← hb, b.repr_self, Finsupp.single_apply]
  set F := fsM χ m x y (PP y u) with hF
  let ψ := pr1 b θ (fun i => -Real.sin (θ i)) (fun i => Real.cos (θ i))
  have hψ0 : ∀ i, ψ (rr cs χ m false (x i) (lw χ (x i))) = 0 := fun i' => by
    funext i
    change pr1 b θ _ _ _ i = 0
    rw [pr1_apply, rr_eq]
    dsimp only
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hdel]
    split_ifs with h4
    · subst h4; simp only [smul_eq_mul, mul_one]; change -Real.sin (θ i') * Real.cos (θ i') + Real.cos (θ i') * Real.sin (θ i') = 0; ring
    · simp
  have hψ1 : ∀ (y : B → ℤ × V) (u : W) j, ψ (rr cs χ m true (y j) (ρ cs u (lw χ (y j)))) = fun i => fsM χ m x y (PP y u) i j := fun y u j => by
    funext i
    change pr1 b θ _ _ _ i = _
    rw [pr1_apply, rr_eq]
    dsimp only
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    change -Real.sin (θ i) * (Real.cos _ * PP y u i j) + Real.cos (θ i) * (Real.sin _ * PP y u i j) = PP y u i j * Real.sin _
    rw [← ang_sub cs χ, Real.sin_sub]; ring
  refine ⟨LinearMap.proj j0 ∘ₗ (Matrix.toLin' F⁻¹) ∘ₗ ψ, fun i => ?_, fun j => ?_, fun y' u' hy' hl' h1 h2 => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ0, map_zero, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ1, Matrix.toLin'_apply]
    have h3 : IsUnit F.det := isUnit_iff_ne_zero.2 hdet
    have h4 := congrFun (congrFun (Matrix.nonsing_inv_mul F h3) j0) j
    rw [Matrix.one_apply] at h4
    rw [show (if j = j0 then (1 : ℝ) else 0) = if j0 = j then 1 else 0 by simp only [eq_comm], ← h4]
    rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ1, Matrix.toLin'_apply]
    have hf := PRINTPAIR.flip1 cs χ hM hm hx hy hl hy' hl' j0 h1 h2 (hP y u) (hP y' u')
    have h5 : fsM χ m x y' (PP y' u') = F.updateCol j0 fun i => fsM χ m x y' (PP y' u') i j0 := by
      ext i j
      by_cases hj : j = j0
      · subst hj; rw [Matrix.updateCol_self]
      · rw [Matrix.updateCol_ne hj, hF]
        change PP y' u' i j * Real.sin _ = PP y u i j * Real.sin _
        have h6 : ρ cs u' (lw χ (y' j)) = ρ cs u (lw χ (y j)) := PRINTPAIR.vec_eq cs χ hM hm hx hy hy' hl hl' (h1 j hj)
        have h7 : PP y' u' i j = PP y u i j := congrArg (fun v => b.repr v i) h6
        rw [h7, h1 j hj]
    change (F⁻¹ *ᵥ fun i => fsM χ m x y' (PP y' u') i j0) j0 < 0
    rw [h5, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec] at hf
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have h8 : F.det⁻¹ * (F.adjugate *ᵥ fun i => fsM χ m x y' (PP y' u') i j0) j0 = (F.det * (F.adjugate *ᵥ fun i => fsM χ m x y' (PP y' u') i j0) j0) * (F.det⁻¹ * F.det⁻¹) := by
      field_simp
    rw [h8]
    exact mul_neg_of_neg_of_pos hf (mul_self_pos.2 (inv_ne_zero hdet))

end Al

section Wl
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "Vx" => FUSS.FussVtx B
variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}
variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt)
include hV

variable (hm : m = 1)
include hM hm

/-- the rays of a pair are independent -/
theorem ind {A A' : Finset Vx} (h : Pr cs χ m vt A A') (l : Cop Bool Vx → ℝ) (h0 : ∑ a ∈ cc A A', l a • ray χ m a.cp a.vx = 0) : ∀ a ∈ cc A A', l a = 0 := by
  obtain ⟨hA, hA', hl⟩ := h
  obtain ⟨x, g, hx, rfl⟩ := (hV.full A).1 hA
  obtain ⟨y, g', hy, rfl⟩ := (hV.full A').1 hA'
  have hl' := nf cs χ hM hV (by omega) hx hy (g := g) (g' := g') fun i j => hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  change ∑ a ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)), l a • ray χ m a.cp a.vx = 0 at h0
  rw [cc_sum, Finset.sum_image fun _ _ _ _ h => vl_inj cs χ hV hx g h, Finset.sum_image fun _ _ _ _ h => vl_inj cs χ hV hy g' h] at h0
  have h1 : wL cs g (∑ i, l ⟨false, vl cs χ vt g x i⟩ • rr cs χ m false (x i) (lw χ (x i)) + ∑ j, l ⟨true, vl cs χ vt g' y j⟩ • rr cs χ m true (y j) (ρ cs (g⁻¹ * g') (lw χ (y j)))) = wL cs g 0 := by
    rw [map_zero, map_add, map_sum, map_sum, ← h0]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, wL_rr, ray_vl cs χ hV hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, wL_rr, ray_vl cs χ hV hy, ← rmul, mul_inv_cancel_left]
  obtain ⟨h2, h3⟩ := ind_pair cs χ hM hm hx hy hl' (wL_inj cs g h1)
  intro a ha
  obtain ⟨b, v⟩ := a
  rcases mem_cc.1 ha with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h4; exact congrFun h2 i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h4; exact congrFun h3 i

/-- **the second facet at a wall** in the second copy: there is exactly one -/
theorem wall_ex {A A' : Finset Vx} (h : Pr cs χ m vt A A') {v : Vx} (hv : v ∈ A') : ∃! C, Pr cs χ m vt A C ∧ C ≠ A' ∧ A'.erase v ⊆ C := by
  obtain ⟨hA, hA', hl⟩ := h
  obtain ⟨x, g, hx, rfl⟩ := (hV.full A).1 hA
  obtain ⟨y, g', hy, rfl⟩ := (hV.full A').1 hA'
  obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 hv
  have hl' := nf cs χ hM hV (by omega) hx hy (g := g) (g' := g') fun i j => hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨y', u', hy', h1, h2, h3, h4⟩ := PRINTPAIR.sec1 cs χ hM hm hx hy hl' j0
  have h5 : ∀ i, i ≠ j0 → vl cs χ vt (g * u') y' i = vl cs χ vt g' y i := fun i hi => by
    unfold vl
    rw [rmul, h3 i hi, h1 i hi, ← rmul, mul_inv_cancel_left]
  have hex : Pr cs χ m vt (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt (g * u') y')) ∧ Finset.univ.image (vl cs χ vt (g * u') y') ≠ Finset.univ.image (vl cs χ vt g' y) ∧
      (Finset.univ.image (vl cs χ vt g' y)).erase (vl cs χ vt g' y j0) ⊆ Finset.univ.image (vl cs χ vt (g * u') y') := by
   refine ⟨⟨hA, (hV.full _).2 ⟨y', g * u', hy', rfl⟩, ?_⟩, ?_, ?_⟩
   · intro v hv v' hv'
     obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
     obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
     have h6 := LK_act cs χ hM hV (of_lkW cs χ hM hV (hx.lbl i).1 (hy'.lbl j).1 (h4 i j)) g
     have h7 : vt (x i) (lw χ (x i)) = vt (x i) (ρ cs 1 (lw χ (x i))) := by rw [rone]
     rw [h7, hV.act _ (hx.lbl i).1, hV.act _ (hy'.lbl j).1, mul_one] at h6
     exact h6
   · intro he
     have h6 : vl cs χ vt (g * u') y' j0 ∈ Finset.univ.image (vl cs χ vt g' y) := by
       rw [show Finset.univ.image (vl cs χ vt g' y) = _ from he.symm]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
     obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h6
     have h7 := (vl_eq cs χ hV hy hy' hk).1
     by_cases hkj : k = j0
     · rw [hkj] at h7; exact h2 h7
     · rw [← h1 k hkj] at h7; exact hkj (hy'.inj h7).symm
   · intro v hv
     obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hv
     obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h7
     have hi : i ≠ j0 := fun e => h6 (by rw [e])
     change vl cs χ vt g' y i ∈ _
     rw [← h5 i hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨_, hex, ?_⟩
  · -- uniqueness
    have key : ∀ C, Pr cs χ m vt (Finset.univ.image (vl cs χ vt g x)) C → C ≠ Finset.univ.image (vl cs χ vt g' y) →
        (Finset.univ.image (vl cs χ vt g' y)).erase (vl cs χ vt g' y j0) ⊆ C → ∃ (z : B → ℤ × V) (k : W), Lst cs χ m z ∧ C = Finset.univ.image (vl cs χ vt k z) ∧
        (∀ i, i ≠ j0 → vl cs χ vt k z i = vl cs χ vt g' y i) ∧ (∀ i, i ≠ j0 → z i = y i) ∧
        (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (z j, ρ cs (g⁻¹ * k) (lw χ (z j)))) ∧ vl cs χ vt k z j0 ≠ vl cs χ vt g' y j0 := by
      intro C hC hne hs
      obtain ⟨z, k, hz, rfl, h6⟩ := align cs χ hV hy hC.2.1 j0 hs
      refine ⟨z, k, hz, rfl, h6, fun i hi => (vl_eq cs χ hV hy hz (h6 i hi).symm).1, ?_, ?_⟩
      · exact nf cs χ hM hV (by omega) hx hz fun i j => hC.2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · intro h7
        refine hne (im_eq cs χ hV fun i => ?_)
        by_cases hi : i = j0
        · rw [hi]; exact h7
        · exact h6 i hi
    have back : ∀ {z z' : B → ℤ × V} {k k' : W}, z j0 = z' j0 → ρ cs (g⁻¹ * k) (lw χ (z j0)) = ρ cs (g⁻¹ * k') (lw χ (z' j0)) → vl cs χ vt k z j0 = vl cs χ vt k' z' j0 := by
      intro z z' k k' e1 e2
      have e3 := congrArg (ρ cs g) e2
      rw [← rmul, ← rmul, mul_inv_cancel_left, mul_inv_cancel_left] at e3
      unfold vl; rw [e3, e1]
    have fin : ∀ C C', (Pr cs χ m vt (Finset.univ.image (vl cs χ vt g x)) C ∧ C ≠ Finset.univ.image (vl cs χ vt g' y) ∧ (Finset.univ.image (vl cs χ vt g' y)).erase (vl cs χ vt g' y j0) ⊆ C) →
        (Pr cs χ m vt (Finset.univ.image (vl cs χ vt g x)) C' ∧ C' ≠ Finset.univ.image (vl cs χ vt g' y) ∧ (Finset.univ.image (vl cs χ vt g' y)).erase (vl cs χ vt g' y j0) ⊆ C') → C = C' := by
      rintro C C' ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
      obtain ⟨z, k, hz, rfl, p1, p2, p3, p4⟩ := key C a1 a2 a3
      obtain ⟨z', k', hz', rfl, q1, q2, q3, q4⟩ := key C' b1 b2 b3
      rcases PRINTPAIR.wall1 cs χ hM hm hx hy hl' j0 z z' _ _ hz hz' p2 q2 p3 q3 with h | h | h
      · exact absurd (back h.1 h.2) p4
      · exact absurd (back h.1 h.2) q4
      · refine im_eq cs χ hV fun i => ?_
        by_cases hi : i = j0
        · rw [hi]; exact (back h.1 h.2).symm
        · rw [p1 i hi, q1 i hi]
    intro C hC
    exact fin _ _ hC hex

/-- **the functional of a wall** in the second copy -/
theorem wall_sep {A A' C : Finset Vx} (h : Pr cs χ m vt A A') {v : Vx} (hv : v ∈ A') (hC : Pr cs χ m vt A C) (hne : C ≠ A') (hs : A'.erase v ⊆ C) :
    ∃ ℓ : (V × V) →ₗ[ℝ] ℝ, ℓ (ray χ m true v) = 1 ∧ (∀ w ∈ A, ℓ (ray χ m false w) = 0) ∧ (∀ w ∈ A'.erase v, ℓ (ray χ m true w) = 0) ∧
      ∀ w ∈ C, w ∉ A' → ℓ (ray χ m true w) < 0 := by
  obtain ⟨hA, hA', hl⟩ := h
  obtain ⟨x, g, hx, rfl⟩ := (hV.full A).1 hA
  obtain ⟨y, g', hy, rfl⟩ := (hV.full A').1 hA'
  obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 hv
  have hl' := nf cs χ hM hV (by omega) hx hy (g := g) (g' := g') fun i j => hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨z, k, hz, rfl, h6⟩ := align cs χ hV hy hC.2.1 j0 hs
  have hl2 := nf cs χ hM hV (by omega) hx hz (g := g) (g' := k) fun i j => hC.2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h7 : ∀ i, i ≠ j0 → z i = y i := fun i hi => (vl_eq cs χ hV hy hz (h6 i hi).symm).1
  have h8 : z j0 ≠ y j0 := fun e => by
    have h9 := PRINTPAIR.vec_eq cs χ hM hm hx hy hz hl' hl2 e
    refine hne (im_eq cs χ hV fun i => ?_)
    by_cases hi : i = j0
    · rw [hi]
      have e3 := congrArg (ρ cs g) h9
      rw [← rmul, ← rmul, mul_inv_cancel_left, mul_inv_cancel_left] at e3
      unfold vl; rw [e3, e]
    · exact h6 i hi
  obtain ⟨ℓ, l1, l2, l3⟩ := sep_pair cs χ hM hm hx hy hl' j0
  have hr : ∀ (b : Bool) (y : B → ℤ × V) (_ : Lst cs χ m y) (k : W) (j : B), wL cs g⁻¹ (ray χ m b (vl cs χ vt k y j)) = rr cs χ m b (y j) (ρ cs (g⁻¹ * k) (lw χ (y j))) := fun b y hy k j => by
    rw [ray_vl cs χ hV hy, wL_rr, ← rmul]
  refine ⟨ℓ ∘ₗ wL cs g⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_apply]
    change ℓ (wL cs g⁻¹ (ray χ m true (vl cs χ vt g' y j0))) = 1
    rw [hr _ _ hy, l2, if_pos rfl]
  · intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    rw [LinearMap.comp_apply]
    change ℓ (wL cs g⁻¹ (ray χ m false (vl cs χ vt g x i))) = 0
    rw [hr _ _ hx, inv_mul_cancel, rone, l1]
  · intro w hw
    obtain ⟨h9, h10⟩ := Finset.mem_erase.1 hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h10
    rw [LinearMap.comp_apply]
    change ℓ (wL cs g⁻¹ (ray χ m true (vl cs χ vt g' y i))) = 0
    rw [hr _ _ hy, l2, if_neg (fun e => h9 (by rw [e]))]
  · intro w hw hnw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    have hi : i = j0 := by
      by_contra hi
      exact hnw (by rw [h6 i hi]; exact Finset.mem_image_of_mem (vl cs χ vt g' y) (Finset.mem_univ i))
    subst hi
    rw [LinearMap.comp_apply, hr _ _ hz]
    exact l3 z _ hz hl2 h7 h8

end Wl

section St
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "Vx" => FUSS.FussVtx B
variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}
variable (hM : IsIrreducible M)
include hM

/-- the real vertices -/
theorem real_t (hm : m = 1) {t : ℤ} (h0 : 0 ≤ t) (h1 : t < per χ m) (b : Bool) (h : Real.sin (FUSSFAN.ang cs χ m b t) = 0) :
    (t = 0 ∧ b = false) ∨ (t = 1 + (k0 m : ℤ) * χ.order ∧ b = decide (m % 2 = 1)) := by
  subst hm
  have ho := two_le_ord cs χ hM
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hp : (0 : ℝ) < ((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2 := by positivity
  unfold FUSSFAN.ang at hn
  rw [eq_div_iff hp.ne'] at hn
  have h2 : (n : ℝ) * (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2) = ((1 : ℕ) : ℝ) * (t : ℝ) + if b then 1 else 0 := by
    have := Real.pi_pos.ne'
    apply mul_left_cancel₀ this
    linarith
  have h3 : n * ((χ.order : ℤ) + 2) = t + if b then 1 else 0 := by
    have : ((n * ((χ.order : ℤ) + 2) : ℤ) : ℝ) = ((t + if b then 1 else 0 : ℤ) : ℝ) := by
      push_cast; rw [Nat.cast_one, one_mul, one_mul] at h2; rw [h2]
    exact_mod_cast this
  rw [PRINTPAIR.per1 cs χ rfl] at h1
  have hh2 : (2 : ℤ) ≤ χ.order := by exact_mod_cast ho
  have hk : (k0 1 : ℤ) = 1 := by unfold k0; norm_num
  have n0 : 0 ≤ n := by
    by_contra hh; push Not at hh
    have : n * ((χ.order : ℤ) + 2) ≤ -1 * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    cases b <;> simp at h3 <;> linarith
  have n1 : n ≤ 1 := by
    by_contra hh; push Not at hh
    have : 2 * ((χ.order : ℤ) + 2) ≤ n * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    cases b <;> simp at h3 <;> linarith
  rw [hk]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · left
    cases b
    · exact ⟨by simp at h3; omega, rfl⟩
    · exfalso; simp at h3; omega
  · right
    cases b
    · exfalso; simp at h3; omega
    · exact ⟨by simp at h3; omega, by decide⟩

end St

section Sr
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "Vx" => FUSS.FussVtx B
variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}
variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt)
include hM hV

omit hV in
theorem lbl_re (hm : m = 1) {a : ℤ × V} (ha : IsLbl cs χ m a) {b : Bool} (h : Real.sin (FUSSFAN.ang cs χ m b a.1) = 0) : ∃ i, a = a0 cs χ m i ∧ b = ka cs χ m i := by
  rcases real_t cs χ hM hm ha.2.1 ha.2.2 b h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, h3, h4⟩ := (ex_a0 (m := m) cs χ hM ha.1).1 h1
    exact ⟨i, h3, by unfold ka; rw [h2, h4]; rfl⟩
  · obtain ⟨i, h3, h4⟩ := (ex_a0 (m := m) cs χ hM ha.1).2 h1
    exact ⟨i, h3, by unfold ka; rw [h2, h4, Bool.true_and]⟩

variable (hm : m = 1)
include hm

/-- the rays of the real vertices -/
theorem ray_re (i : B) (G : W) : ray χ m (ka cs χ m i) (vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))) = (ρ cs G (w0 cs χ i), 0) := by
  have h1 := hV.ray (a0 cs χ m i) ((lst_a0 cs χ hM (by omega)).lbl i).1 G (ka cs χ m i)
  rw [h1, ROTCM.rotL_apply, lw_a0 cs χ hM]
  dsimp only
  have hp : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by positivity
  by_cases h : χ.colour i
  · have h2 : Real.pi * ((m : ℝ) * (((a0 cs χ m i).1 : ℤ) : ℝ) + if ka cs χ m i then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = (k0 m : ℕ) * Real.pi := by
      rw [div_eq_iff hp.ne', a0_t cs χ hM, if_pos h]
      have h3 : ((m : ℤ) + if ka cs χ m i then 1 else 0) = 2 * (k0 m : ℤ) := by
        unfold ka k0; rw [h, Bool.true_and]
        by_cases h4 : m % 2 = 1
        · rw [decide_eq_true h4, if_pos rfl]; push_cast; omega
        · rw [decide_eq_false h4, if_neg (by simp)]; push_cast; omega
      have h4 : (m : ℝ) + (if ka cs χ m i then 1 else 0) = 2 * (k0 m : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) h3
        push_cast at this
        exact this
      push_cast
      linear_combination Real.pi * h4
    rw [h2, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, if_pos h, map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    simp
  · have h2 : ka cs χ m i = false := by unfold ka; simp [h]
    rw [h2, a0_t cs χ hM, if_neg h, if_neg h, one_smul]
    simp

theorem ray_v (i : B) : ray χ m (ka cs χ m i) (vv cs χ m vt i) = (w0 cs χ i, 0) := by
  rw [vv_eq, ray_re cs χ hM hV hm, rone]

theorem vv_vert (i : B) : vv cs χ m vt i ∈ verts (P1OF.cpfL cs χ m) :=
  (hV.vert _).2 ⟨_, 1, (lst_a0 cs χ hM (by omega)).lbl i, vv_eq cs χ i⟩

/-- **the star of the point**: if a cone of the complex contains the point `Σ w_i`, it has all `n` real vertices of the facet of the point, and each other ray is
`ζ w_i` or `ζ⁻¹ w_i` -/
theorem star {A A' : Finset Vx} (h : Pr cs χ m vt A A') (l : Cop Bool Vx → ℝ) (hl : ∀ a ∈ cc A A', 0 ≤ l a)
    (hs : ∑ a ∈ cc A A', l a • ray χ m a.cp a.vx = (∑ j, w0 cs χ j, 0)) :
    (∀ i, (⟨ka cs χ m i, vv cs χ m vt i⟩ : Cop Bool Vx) ∈ cc A A') ∧ ∀ a ∈ cc A A', (∃ i, ray χ m a.cp a.vx = (w0 cs χ i, 0)) ∨ NR cs χ m a := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hA, hA', hlk⟩ := h
  obtain ⟨x, g, hx, rfl⟩ := (hV.full A).1 hA
  obtain ⟨y, g', hy, rfl⟩ := (hV.full A').1 hA'
  change ∀ v ∈ Finset.univ.image (vl cs χ vt g x), ∀ v' ∈ Finset.univ.image (vl cs χ vt g' y), LK cs χ m vt v v' at hlk
  change ∑ a ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)), _ = _ at hs
  change ∀ a ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)), _ at hl
  change (∀ i, _ ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y))) ∧ ∀ a ∈ cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)), _
  have mx : ∀ i, vl cs χ vt g x i ∈ Finset.univ.image (vl cs χ vt g x) := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have my : ∀ i, vl cs χ vt g' y i ∈ Finset.univ.image (vl cs χ vt g' y) := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hl' := nf cs χ hM hV hm1 hx hy (g := g) (g' := g') fun i j => hlk _ (mx i) _ (my j)
  have ha0 := lst_a0 cs χ hM (m := m) hm1
  set c := cc (Finset.univ.image (vl cs χ vt g x)) (Finset.univ.image (vl cs χ vt g' y)) with hc
  -- the rays with a positive coefficient are real
  have hpt : (∀ i, l ⟨false, vl cs χ vt g x i⟩ * Real.sin (FUSSFAN.ang cs χ m false (x i).1) = 0) ∧ ∀ j, l ⟨true, vl cs χ vt g' y j⟩ * Real.sin (FUSSFAN.ang cs χ m true (y j).1) = 0 := by
    have h1 := congrArg (wL cs g⁻¹) hs
    rw [hc, cc_sum, Finset.sum_image fun _ _ _ _ h => vl_inj cs χ hV hx g h, Finset.sum_image fun _ _ _ _ h => vl_inj cs χ hV hy g' h, map_add, map_sum, map_sum] at h1
    have h2 := congrArg Prod.snd h1
    rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum] at h2
    have h3 : (wL cs g⁻¹ (∑ j, w0 cs χ j, 0)).2 = 0 := map_zero (ρ cs g⁻¹)
    rw [h3] at h2
    have e1 : ∀ t : ℤ, (m : ℝ) * (t : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2) = FUSSFAN.ang cs χ m false t := fun t => by unfold FUSSFAN.ang; simp; ring
    have e2 : ∀ t : ℤ, ((m : ℝ) * (t : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2) = FUSSFAN.ang cs χ m true t := fun t => by unfold FUSSFAN.ang; simp; ring
    have h4 := pt1 B W M cs hM χ m hm x y hx hy _ hl' (fun i => l ⟨false, vl cs χ vt g x i⟩) (fun j => l ⟨true, vl cs χ vt g' y j⟩)
      (fun i => hl _ (mem_cc.2 (Or.inl ⟨rfl, mx i⟩))) (fun j => hl _ (mem_cc.2 (Or.inr ⟨rfl, my j⟩))) ?_
    · simp only [e1, e2] at h4; exact h4
    · rw [← h2]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ray_vl cs χ hV hx, wL_rr, ← rmul, inv_mul_cancel, rone, rr_eq, e1, Prod.smul_snd, smul_smul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ray_vl cs χ hV hy, wL_rr, ← rmul, rr_eq, e2, Prod.smul_snd, smul_smul]
  let S := c.filter fun a => 0 < l a
  have hS : ∀ a : Cop Bool Vx, ∃ (i : B) (G : W), a ∈ S → a = ⟨ka cs χ m i, vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))⟩ := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b, v⟩ := a
      rcases mem_cc.1 ha1 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h4
        obtain ⟨i, h5, h6⟩ := lbl_re cs χ hM hm (hx.lbl k) ((mul_eq_zero.1 (hpt.1 k)).resolve_left ha2.ne')
        exact ⟨i, g, fun _ => by rw [← h6, ← h5]; rfl⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h4
        obtain ⟨i, h5, h6⟩ := lbl_re cs χ hM hm (hy.lbl k) ((mul_eq_zero.1 (hpt.2 k)).resolve_left ha2.ne')
        exact ⟨i, g', fun _ => by rw [← h6, ← h5]; rfl⟩
    · exact ⟨Classical.choice hM.1, 1, fun h => absurd h ha⟩
  choose ix G hG using hS
  -- one common `w` for two real vertices
  have hcom : ∀ (i j : B) (G G' : W), (⟨ka cs χ m i, vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))⟩ : Cop Bool Vx) ∈ c → (⟨ka cs χ m j, vt (a0 cs χ m j) (ρ cs G' (lw χ (a0 cs χ m j)))⟩ : Cop Bool Vx) ∈ c →
      ∃ H : W, ρ cs G (lw χ (a0 cs χ m i)) = ρ cs H (lw χ (a0 cs χ m i)) ∧ ρ cs G' (lw χ (a0 cs χ m j)) = ρ cs H (lw χ (a0 cs χ m j)) := by
    intro i j G G' h1 h2
    have cro : ∀ (i j : B) (G G' : W), ka cs χ m i = false → ka cs χ m j = true → vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i))) ∈ Finset.univ.image (vl cs χ vt g x) →
        vt (a0 cs χ m j) (ρ cs G' (lw χ (a0 cs χ m j))) ∈ Finset.univ.image (vl cs χ vt g' y) → ∃ H : W, ρ cs G (lw χ (a0 cs χ m i)) = ρ cs H (lw χ (a0 cs χ m i)) ∧ ρ cs G' (lw χ (a0 cs χ m j)) = ρ cs H (lw χ (a0 cs χ m j)) := by
      intro i j G G' k1 k2 h1 h2
      refine common cs χ hM hV (ha0.lbl i) (ha0.lbl j) ?_ (hlk _ h1 _ h2)
      unfold ka at k1 k2
      rw [Bool.and_eq_true] at k2
      rw [k2.2, Bool.and_true] at k1
      rw [a0_t cs χ hM, k1, if_neg (by simp)]
      exact (ha0.lbl j).2.1
    have sa : ∀ (z : B → ℤ × V) (_ : Lst cs χ m z) (g : W) (i : B) (G : W), vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i))) ∈ Finset.univ.image (vl cs χ vt g z) → ρ cs G (lw χ (a0 cs χ m i)) = ρ cs g (lw χ (a0 cs χ m i)) := by
      intro z hz g i G h
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      obtain ⟨e1, e2⟩ := vl_eq cs χ hV hz ha0 (g := g) (g' := G) (i := k) (j := i) hk
      rw [e2, e1]
    rcases mem_cc.1 h1 with ⟨k1, h3⟩ | ⟨k1, h3⟩ <;> rcases mem_cc.1 h2 with ⟨k2, h4⟩ | ⟨k2, h4⟩
    · exact ⟨g, sa x hx g i G h3, sa x hx g j G' h4⟩
    · exact cro i j G G' k1 k2 h3 h4
    · obtain ⟨H, e1, e2⟩ := cro j i G' G k2 k1 h4 h3
      exact ⟨H, e2, e1⟩
    · exact ⟨g', sa y hy g' i G h3, sa y hy g' j G' h4⟩
  have hsg : ∀ i, (if χ.colour i then (-1 : ℝ) ^ k0 m else 1) ≠ 0 := fun i => by split_ifs; exacts [pow_ne_zero _ (by norm_num), one_ne_zero]
  have hun : ∀ (i : B) (G H : W), ρ cs G (lw χ (a0 cs χ m i)) = ρ cs H (lw χ (a0 cs χ m i)) ↔ ρ cs G (w0 cs χ i) = ρ cs H (w0 cs χ i) := fun i G H => by
    rw [lw_a0 cs χ hM, map_smul, map_smul]
    exact ⟨fun h => smul_right_injective _ (hsg i) h, fun h => by rw [h]⟩
  have hSc : ∀ a ∈ S, a ∈ c := fun a ha => (Finset.mem_filter.1 ha).1
  have hyS : ∀ a ∈ S, ray χ m a.cp a.vx = (ρ cs (G a) (w0 cs χ (ix a)), 0) := fun a ha => by
    have := hG a ha
    conv_lhs => rw [this]
    exact ray_re cs χ hM hV hm _ _
  have hsS : ∑ a ∈ S, l a • (ray χ m a.cp a.vx).1 = ∑ j, w0 cs χ j := by
    have h1 := congrArg Prod.fst hs
    rw [Prod.fst_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => ?_
    change l a • (ray χ m a.cp a.vx).1 = 0
    have : l a = 0 := le_antisymm (not_lt.1 fun h => hna (Finset.mem_filter.2 ⟨ha, h⟩)) (hl a ha)
    rw [this, zero_smul]
  have hch := chamber cs χ hM S l ix (fun a => (ray χ m a.cp a.vx).1) (fun a ha => (Finset.mem_filter.1 ha).2) (fun a ha b hb => by
    have ha' := hG a ha; have hb' := hG b hb
    obtain ⟨H, e1, e2⟩ := hcom (ix a) (ix b) (G a) (G b) (by rw [← ha']; exact hSc a ha) (by rw [← hb']; exact hSc b hb)
    refine ⟨H, ?_, ?_⟩
    · rw [hyS a ha]; exact (hun _ _ _).1 e1
    · rw [hyS b hb]; exact (hun _ _ _).1 e2) hsS
  have hall : ∀ i, (⟨ka cs χ m i, vv cs χ m vt i⟩ : Cop Bool Vx) ∈ c := by
    intro j
    obtain ⟨b, hb⟩ := bas cs χ hM (lst_x0 cs χ hM m hm1)
    have h1 : ∃ a ∈ S, ix a = j := by
      by_contra hne
      push Not at hne
      have h2 := congrArg (fun v => b.repr v j) hsS
      rw [map_sum, map_sum] at h2
      have hw : ∀ i, b.repr (w0 cs χ i) j = if i = j then 1 else 0 := fun i => by unfold w0; rw [← hb, b.repr_self, Finsupp.single_apply]
      have h3 : (∑ a ∈ S, b.repr (l a • (ray χ m a.cp a.vx).1)) j = 0 := by
        rw [Finset.sum_apply']
        refine Finset.sum_eq_zero fun a ha => ?_
        have h4 := hch a ha
        rw [map_smul, Finsupp.smul_apply, h4, hw, if_neg (hne a ha), smul_zero]
      rw [h3, Finset.sum_apply', Finset.sum_eq_single j (fun i _ hi => by rw [hw, if_neg hi]) (fun h => absurd (Finset.mem_univ j) h), hw, if_pos rfl] at h2
      exact zero_ne_one h2
    obtain ⟨a, ha, rfl⟩ := h1
    have h2 := hch a ha
    rw [hyS a ha] at h2
    have h3 : ρ cs (G a) (lw χ (a0 cs χ m (ix a))) = ρ cs 1 (lw χ (a0 cs χ m (ix a))) := (hun _ _ _).2 (by rw [rone]; exact h2)
    rw [vv_eq, ← h3, ← hG a ha]
    exact hSc a ha
  refine ⟨hall, ?_⟩
  -- the times of the letters
  have hin : ∀ i, ka cs χ m i = false → vv cs χ m vt i ∈ Finset.univ.image (vl cs χ vt g x) := fun i hi => by
    rcases mem_cc.1 (hall i) with h | h
    · exact h.2
    · rw [show ka cs χ m i = true from h.1] at hi; exact absurd hi (by simp)
  have hin' : ∀ i, ka cs χ m i = true → vv cs χ m vt i ∈ Finset.univ.image (vl cs χ vt g' y) := fun i hi => by
    rcases mem_cc.1 (hall i) with h | h
    · rw [show ka cs χ m i = false from h.1] at hi; exact absurd hi (by simp)
    · exact h.2
  have hlab : ∀ (z : B → ℤ × V) (_ : Lst cs χ m z) (g : W) (i : B), vv cs χ m vt i ∈ Finset.univ.image (vl cs χ vt g z) → ∃ k, z k = a0 cs χ m i := by
    intro z hz g i h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    rw [vv_eq] at hk
    exact ⟨k, (vl_eq cs χ hV hz ha0 (g := g) (g' := 1) (i := k) (j := i) hk).1.symm⟩
  have hkT : ((m : ℤ) + 1) / 2 = (k0 m : ℤ) := by unfold k0; push_cast; rfl
  obtain ⟨t1, t2⟩ := star1 B W M cs hM χ m hm x y hx hy _ hl' (1 + (k0 m : ℤ) * χ.order) (by rw [hkT]; ring)
    (fun a ha h0 => by
      obtain ⟨i, rfl, h1⟩ := (ex_a0 (m := m) cs χ hM ha).1 h0
      exact hlab x hx g i (hin i (by unfold ka; rw [h1]; rfl)))
    (fun he a ha h0 => by
      obtain ⟨i, rfl, h1⟩ := (ex_a0 (m := m) cs χ hM ha).2 h0
      exact hlab x hx g i (hin i (by unfold ka; rw [decide_eq_false (by have := Nat.even_iff.1 he; omega), Bool.and_false])))
    (fun ho a ha h0 => by
      obtain ⟨i, rfl, h1⟩ := (ex_a0 (m := m) cs χ hM ha).2 h0
      exact hlab y hy g' i (hin' i (by unfold ka; rw [h1, decide_eq_true (Nat.odd_iff.1 ho)]; rfl)))
  have hre : ∀ (i : B) (G : W) (b : Bool), b = ka cs χ m i → (⟨b, vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))⟩ : Cop Bool Vx) ∈ c →
      ∃ j, ray χ m b (vt (a0 cs χ m i) (ρ cs G (lw χ (a0 cs χ m i)))) = (w0 cs χ j, 0) := fun i G b hb hmem => by
    have h1 := hall i
    rw [vv_eq] at h1
    rw [hb] at hmem ⊢
    obtain ⟨H, e1, e2⟩ := hcom i i G 1 hmem h1
    exact ⟨i, by rw [e1, ← e2, ← vv_eq (m := m) (vt := vt) cs χ i, ray_v cs χ hM hV hm]⟩
  have vf := fun i => vfacts cs χ hM hV hm1 (vv_vert cs χ hM hV hm i)
  rintro ⟨b, v⟩ ha
  rcases mem_cc.1 ha with ⟨hb, h4⟩ | ⟨hb, h4⟩
  · dsimp only at hb h4 ⊢
    subst hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h4
    have hvl : vl cs χ vt g x k = vt (x k) (ρ cs g (lw χ (x k))) := rfl
    rcases t1 k with h5 | h5 | ⟨h6, h5⟩
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM (hx.lbl k).1).1 h5
      left; rw [hvl, h7] at ha ⊢; exact hre i g false (by unfold ka; rw [h8]; rfl) ha
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM (hx.lbl k).1).2 h5
      by_cases hp : m % 2 = 1
      · right
        have hk : ka cs χ m i = true := by unfold ka; rw [h8, decide_eq_true hp]; rfl
        have h9 := hlk _ h4 _ (hin' i hk)
        rw [hvl, h7, vv_eq] at h9
        have h10 := eqv1 cs χ hM hV (ha0.lbl i) h9
        refine ⟨i, false, ?_⟩
        rw [hvl, h7, h10, ← vv_eq (m := m) (vt := vt) cs χ i]
        have h11 := ray_v cs χ hM hV hm i
        rw [hk] at h11
        rw [if_neg (by simp), ← h11]
        exact rot_back _ (vf i).2.2.1
      · left; rw [hvl, h7] at ha ⊢; exact hre i g false (by unfold ka; rw [decide_eq_false hp, Bool.and_false]) ha
    · right
      have h12 := up_pl cs χ hM (hx.lbl k).1
      obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM h12).2 (by dsimp only; rw [h5]; ring)
      have hk : ka cs χ m i = true := by unfold ka; rw [h8, decide_eq_true (Nat.odd_iff.1 h6)]; rfl
      have h9 := hlk _ h4 _ (hin' i hk)
      rw [hvl, vv_eq] at h9
      have h10 := eqv2 cs χ hM hV (hx.lbl k) (ha0.lbl i) h7.symm h9
      refine ⟨i, true, ?_⟩
      have h11 := ray_v cs χ hM hV hm i
      rw [hk] at h11
      rw [if_pos rfl, one_mul, ← h11, vv_eq, ← h10]
      exact ((vfacts cs χ hM hV hm1 (fa_vert cs χ hM hV hm1 hA.1 (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).2.2.2).symm
  · dsimp only at hb h4 ⊢
    subst hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h4
    have hvl : vl cs χ vt g' y k = vt (y k) (ρ cs g' (lw χ (y k))) := rfl
    -- equal label, the vertex is in the first copy
    have q1 : ∀ i, y k = a0 cs χ m i → ka cs χ m i = false → NR cs χ m ⟨true, vl cs χ vt g' y k⟩ := fun i h7 hk => by
      have h9 := hlk _ (hin i hk) _ h4
      rw [hvl, h7, vv_eq] at h9
      have h10 := eqv1 cs χ hM hV (ha0.lbl i) h9
      refine ⟨i, true, ?_⟩
      dsimp only
      rw [hvl, h7, ← h10, ← vv_eq (m := m) (vt := vt) cs χ i]
      have h11 := ray_v cs χ hM hV hm i
      rw [hk] at h11
      rw [if_pos rfl, one_mul, ← h11]
      exact (vf i).2.2.1.symm
    -- the label moved by `R`
    have q2 : ∀ i, y k = ((a0 cs χ m i).1 + (χ.order : ℤ), -(a0 cs χ m i).2) → ka cs χ m i = false → NR cs χ m ⟨true, vl cs χ vt g' y k⟩ := fun i h7 hk => by
      have h9 := hlk _ (hin i hk) _ h4
      rw [hvl, vv_eq] at h9
      have h10 := eqv2 cs χ hM hV (ha0.lbl i) (hy.lbl k) h7 h9
      refine ⟨i, false, ?_⟩
      dsimp only
      rw [hvl, ← h10, ← vv_eq (m := m) (vt := vt) cs χ i]
      have h11 := ray_v cs χ hM hV hm i
      rw [hk] at h11
      rw [if_neg (by simp), ← h11]
      exact rot_back _ (vf i).2.2.2
    have dn : IsPl cs χ ((y k).1 - χ.order, -(y k).2) := by
      refine dnk cs χ hM 1 ?_
      convert (hy.lbl k).1 using 1
      refine Prod.ext ?_ ?_
      · dsimp only; push_cast; ring
      · dsimp only; rw [pow_one, neg_one_smul, neg_neg]
    have up : ∀ i, ((y k).1 - (χ.order : ℤ), -(y k).2) = a0 cs χ m i → y k = ((a0 cs χ m i).1 + (χ.order : ℤ), -(a0 cs χ m i).2) := fun i h => by
      rw [← h]
      refine Prod.ext ?_ ?_
      · dsimp only; ring
      · dsimp only; rw [neg_neg]
    rcases t2 k with h5 | h5 | h5 | ⟨h6, h5⟩
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM (hy.lbl k).1).1 h5
      exact Or.inr (q1 i h7 (by unfold ka; rw [h8]; rfl))
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM dn).1 (by dsimp only; rw [h5]; ring)
      exact Or.inr (q2 i (up i h7) (by unfold ka; rw [h8]; rfl))
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM (hy.lbl k).1).2 h5
      by_cases hp : m % 2 = 1
      · left; rw [hvl, h7] at ha ⊢; exact hre i g' true (by unfold ka; rw [h8, decide_eq_true hp]; rfl) ha
      · exact Or.inr (q1 i h7 (by unfold ka; rw [decide_eq_false hp, Bool.and_false]))
    · obtain ⟨i, h7, h8⟩ := (ex_a0 (m := m) cs χ hM dn).2 (by dsimp only; rw [h5]; ring)
      exact Or.inr (q2 i (up i h7) (by unfold ka; rw [decide_eq_false (by have := Nat.even_iff.1 h6; omega), Bool.and_false]))

end Sr

section Ce
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "Vx" => FUSS.FussVtx B

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}
set_option quotPrecheck false in
local notation "RR" => fun a : Cop Bool (FUSS.FussVtx B) => ray χ m a.cp a.vx
variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt) (hm : m = 1)
include hM hV hm

theorem Pr0 : Pr cs χ m vt (A0 cs χ m vt) (A0 cs χ m vt) := by
  have ha0 := lst_a0 cs χ hM (m := m) (by omega)
  have h1 : Fa cs χ m (A0 cs χ m vt) := (hV.full _).2 ⟨_, 1, ha0, Finset.image_congr fun i _ => vv_eq cs χ i⟩
  refine ⟨h1, h1, fun v hv v' hv' => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
  rw [vv_eq, vv_eq]
  exact LK_self cs χ hM hV ha0 1 i j

theorem vv_inj : Function.Injective (vv cs χ m vt) := fun i j h => by
  have ha0 := lst_a0 cs χ hM (m := m) (by omega)
  rw [vv_eq, vv_eq] at h
  exact vl_inj cs χ hV ha0 1 h

/-- the ray of the other copy of a real vertex -/
theorem ray_im (i : B) : ray χ m (!ka cs χ m i) (vv cs χ m vt i) = ROTCM.rotL B ((if ka cs χ m i then -1 else 1) * th cs χ m) (w0 cs χ i, 0) := by
  have h := ray_v cs χ hM hV hm i
  have h2 := (vfacts cs χ hM hV (by omega) (vv_vert cs χ hM hV hm i)).2.2.1
  cases hk : ka cs χ m i
  · rw [hk] at h
    rw [if_neg (by simp), one_mul, ← h]; exact h2.symm
  · rw [hk] at h
    rw [if_pos rfl, ← h]; exact rot_back _ h2

theorem th_pos : 0 < Real.sin (th cs χ m) := by
  have hp : (2 : ℝ) ≤ (m : ℝ) * (χ.order : ℝ) + 2 := by have : (0 : ℝ) ≤ (m : ℝ) * (χ.order : ℝ) := by positivity
                                                        linarith
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) ?_
  unfold th
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- **one cone**: a cone of the complex that contains `p0` and `p0 + ε d`, `ε > 0`, is the cone of the facet of the point -/
theorem one_cone {A A' : Finset Vx} (h : Pr cs χ m vt A A') (h0 : p0 cs χ ∈ coneOf RR (cc A A')) {ε : ℝ} (hε : 0 < ε)
    (h1 : p0 cs χ + ε • dr cs χ m vt ∈ coneOf RR (cc A A')) : cc A A' = cc (A0 cs χ m vt) (A0 cs χ m vt) := by
  classical
  obtain ⟨l, hl, hs⟩ := h0
  obtain ⟨l', hl', hs'⟩ := h1
  obtain ⟨hall, hst⟩ := star cs χ hM hV hm h l hl hs.symm
  have hs0 := th_pos cs χ hM hV hm
  obtain ⟨b, hb⟩ := bas cs χ hM (lst_x0 cs χ hM m (by omega))
  have hw : ∀ i j, b.repr (w0 cs χ i) j = if i = j then 1 else 0 := fun i j => by unfold w0; rw [← hb, b.repr_self, Finsupp.single_apply]
  have hvA : ∀ a ∈ cc A A', a.vx ∈ verts (P1OF.cpfL cs χ m) := fun a ha => by
    rcases mem_cc.1 ha with h2 | h2
    · exact fa_vert cs χ hM hV (by omega) h.1.1 h2.2
    · exact fa_vert cs χ hM hV (by omega) h.2.1.1 h2.2
  have key : ∀ j, (⟨!ka cs χ m j, vv cs χ m vt j⟩ : Cop Bool Vx) ∈ cc A A' := by
    intro j
    by_contra hne
    let σ : ℝ := if ka cs χ m j then -1 else 1
    let φ : V × V → ℝ := fun z => σ * b.repr z.2 j
    have hφs : ∀ (s : Finset (Cop Bool Vx)) (F : Cop Bool Vx → V × V), φ (∑ a ∈ s, F a) = ∑ a ∈ s, φ (F a) := fun s F => by
      change σ * b.repr (∑ a ∈ s, F a).2 j = ∑ a ∈ s, σ * b.repr (F a).2 j
      rw [Prod.snd_sum, map_sum, Finset.sum_apply', Finset.mul_sum]
    have hφr : ∀ (t : ℝ) (i : B), φ (ROTCM.rotL B (t * th cs χ m) (w0 cs χ i, 0)) = σ * (Real.sin (t * th cs χ m) * if i = j then 1 else 0) := fun t i => by
      change σ * b.repr (ROTCM.rotL B (t * th cs χ m) (w0 cs χ i, 0)).2 j = _
      rw [ROTCM.rotL_apply]
      dsimp only
      rw [smul_zero, add_zero, map_smul, Finsupp.smul_apply, hw, smul_eq_mul]
    have hle : ∀ a ∈ cc A A', φ (l' a • ray χ m a.cp a.vx) ≤ 0 := fun a ha => by
      have e1 : φ (l' a • ray χ m a.cp a.vx) = l' a * φ (ray χ m a.cp a.vx) := by
        change σ * b.repr (l' a • ray χ m a.cp a.vx).2 j = l' a * (σ * b.repr (ray χ m a.cp a.vx).2 j)
        rw [Prod.smul_snd, map_smul, Finsupp.smul_apply, smul_eq_mul]; ring
      rw [e1]
      refine mul_nonpos_of_nonneg_of_nonpos (hl' a ha) ?_
      rcases hst a ha with ⟨i, h2⟩ | ⟨i, τ, h2⟩
      · change σ * b.repr (ray χ m a.cp a.vx).2 j ≤ 0
        rw [h2]; simp
      · rw [h2, hφr]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, mul_one]
          by_cases hτ : τ = !ka cs χ m i
          · exfalso
            refine hne ?_
            have h3 := ray_im cs χ hM hV hm i
            have h4 : ray χ m a.cp a.vx = (1 : ℝ) • ray χ m (!ka cs χ m i) (vv cs χ m vt i) := by
              rw [one_smul, h2, h3, hτ]; cases ka cs χ m i <;> simp
            obtain ⟨e2, e3⟩ := ((unitProof_FUSSRAY B W M cs hM χ m (by omega)).2.1 _ (hvA a ha) a.cp).2 _ (vv_vert cs χ hM hV hm i) _ 1 one_pos h4
            have e4 : a = ⟨!ka cs χ m i, vv cs χ m vt i⟩ := by obtain ⟨u, v⟩ := a; dsimp only at e2 e3; rw [e2, e3]
            rw [← e4]; exact ha
          · have hτ' : τ = ka cs χ m i := by cases τ <;> cases hk : ka cs χ m i <;> simp_all
            change (if ka cs χ m i then (-1 : ℝ) else 1) * Real.sin ((if τ then 1 else -1) * th cs χ m) ≤ 0
            rw [hτ']
            cases ka cs χ m i
            · rw [if_neg (by simp), if_neg (by simp), neg_one_mul, Real.sin_neg]; linarith
            · rw [if_pos rfl, if_pos rfl, one_mul]; linarith
        · rw [if_neg hij, mul_zero, mul_zero]
    have h5 : φ (p0 cs χ + ε • dr cs χ m vt) ≤ 0 := by
      rw [hs', hφs]; exact Finset.sum_nonpos hle
    have h6 : φ (p0 cs χ + ε • dr cs χ m vt) = ε * Real.sin (th cs χ m) := by
      change σ * b.repr (0 + ε • (dr cs χ m vt).2) j = _
      unfold dr
      rw [zero_add, map_smul, Finsupp.smul_apply, Prod.snd_sum, map_sum, Finset.sum_apply', Finset.sum_eq_single j]
      · have h7 : φ (ray χ m (!ka cs χ m j) (vv cs χ m vt j)) = Real.sin (th cs χ m) := by
          rw [ray_im cs χ hM hV hm, hφr, if_pos rfl, mul_one]
          change (if ka cs χ m j then (-1 : ℝ) else 1) * _ = _
          cases ka cs χ m j
          · rw [if_neg (by simp), one_mul, one_mul]
          · rw [if_pos rfl, neg_one_mul, neg_one_mul, Real.sin_neg, neg_neg]
        change σ * b.repr (ray χ m (!ka cs χ m j) (vv cs χ m vt j)).2 j = _ at h7
        rw [← h7, smul_eq_mul]; ring
      · intro i _ hij
        have h7 : φ (ray χ m (!ka cs χ m i) (vv cs χ m vt i)) = 0 := by
          rw [ray_im cs χ hM hV hm, hφr, if_neg hij, mul_zero, mul_zero]
        have h8 : σ ≠ 0 := by change (if ka cs χ m j then (-1 : ℝ) else 1) ≠ 0; split_ifs <;> norm_num
        exact (mul_eq_zero.1 h7).resolve_left h8
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h6] at h5
    exact absurd (mul_pos hε hs0) (not_lt.2 h5)
  have hsub : cc (A0 cs χ m vt) (A0 cs χ m vt) ⊆ cc A A' := by
    rintro ⟨u, v⟩ ha
    have hv : v ∈ A0 cs χ m vt := by rcases mem_cc.1 ha with h | h <;> exact h.2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    by_cases hu : u = ka cs χ m i
    · rw [hu]; exact hall i
    · have : u = !ka cs χ m i := by cases u <;> cases hk : ka cs χ m i <;> simp_all
      rw [this]; exact key i
  obtain ⟨e1, e2⟩ := cc_eq cs χ (Pr0 cs χ hM hV hm) h hsub
  rw [e1] at e2 ⊢
  rw [← e2]

/-- the coefficients of the point on the facet of the point -/
theorem pt_mem {ε : ℝ} (hε : 0 < ε) : ∃ l : Cop Bool Vx → ℝ, (∀ a, 0 < l a) ∧ p0 cs χ + ε • dr cs χ m vt = ∑ a ∈ cc (A0 cs χ m vt) (A0 cs χ m vt), l a • ray χ m a.cp a.vx := by
  classical
  let l : Cop Bool Vx → ℝ := fun a => if ∃ i, a = ⟨ka cs χ m i, vv cs χ m vt i⟩ then 1 else ε
  have h1 : ∀ i, l ⟨ka cs χ m i, vv cs χ m vt i⟩ = 1 := fun i => if_pos ⟨i, rfl⟩
  have h2 : ∀ i, l ⟨!ka cs χ m i, vv cs χ m vt i⟩ = ε := fun i => if_neg (by
    rintro ⟨j, hj⟩
    obtain ⟨e1, e2⟩ := Cop.mk.inj hj
    rw [vv_inj cs χ hM hV hm e2] at e1
    cases h : ka cs χ m j <;> rw [h] at e1 <;> simp at e1)
  refine ⟨l, fun a => ?_, ?_⟩
  · change 0 < if _ then (1 : ℝ) else ε
    split_ifs
    · exact one_pos
    · exact hε
  · unfold A0
    rw [cc_sum, Finset.sum_image fun _ _ _ _ h => vv_inj cs χ hM hV hm h, Finset.sum_image fun _ _ _ _ h => vv_inj cs χ hM hV hm h, ← Finset.sum_add_distrib]
    have h3 : ∀ i, l ⟨false, vv cs χ m vt i⟩ • ray χ m false (vv cs χ m vt i) + l ⟨true, vv cs χ m vt i⟩ • ray χ m true (vv cs χ m vt i) =
        (w0 cs χ i, 0) + ε • ray χ m (!ka cs χ m i) (vv cs χ m vt i) := fun i => by
      have a1 := h1 i; have a2 := h2 i; have a3 := ray_v cs χ hM hV hm i
      cases hk : ka cs χ m i <;> rw [hk] at a1 a2 a3
      · rw [← a3, a1, one_smul]; change _ + l ⟨!false, _⟩ • _ = _; rw [a2]; rfl
      · rw [← a3, a1, one_smul, add_comm]; change _ + l ⟨!true, _⟩ • _ = _; rw [a2]; rfl
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib, ← Finset.smul_sum]
    unfold dr p0
    congr 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]; simp

end Ce

section Ct
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "Vx" => FUSS.FussVtx B

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}
set_option quotPrecheck false in
local notation "RR" => fun a : Cop Bool (FUSS.FussVtx B) => ray χ m a.cp a.vx
variable (hM : IsIrreducible M) (hV : Mdl cs χ m vt) (hm : m = 1)
include hM hV hm

/-- back: `(A', A.image R)` is linked if `(A, A')` is -/
theorem Pr_zt' {A A' : Finset Vx} (h : Pr cs χ m vt A A') : Pr cs χ m vt A' (A.image (R3EVEN.fuR χ m)) := by
  refine ⟨h.2.1, Fa_R cs χ hM hV (by omega) h.1, fun v hv v' hv' => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
  exact LK_rot cs χ hM hV (by omega) (h.2.2 _ hw _ hv)

theorem im_back {A : Finset Vx} (hA : Fa cs χ m A) : (A.image (R3EVEN.fuR χ m)^[m * χ.order + 1]).image (R3EVEN.fuR χ m) = A := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := A)]
  refine Finset.image_congr fun v hv => ?_
  have := (vfacts cs χ hM hV (by omega) (fa_vert cs χ hM hV (by omega) hA.1 hv)).2.1
  rw [Function.iterate_succ_apply'] at this
  exact this

theorem Pr_iff {A A' : Finset Vx} (hA' : Fa cs χ m A') : Pr cs χ m vt A A' ↔ Pr cs χ m vt (A'.image (R3EVEN.fuR χ m)^[m * χ.order + 1]) A := by
  refine ⟨Pr_zt cs χ hM hV (by omega), fun h => ?_⟩
  have := Pr_zt' cs χ hM hV hm h
  rwa [im_back cs χ hM hV hm hA'] at this

/-- the walls of the complex, in both copies -/
theorem wall {A A' : Finset Vx} (h : Pr cs χ m vt A A') {a : Cop Bool Vx} (ha : a ∈ cc A A') :
    (∃! c', c' ∈ facets (Xi cs χ m vt) ∧ c' ≠ cc A A' ∧ (cc A A').erase a ⊆ c') ∧
    ∀ c' ∈ facets (Xi cs χ m vt), c' ≠ cc A A' → (cc A A').erase a ⊆ c' →
      ∃ ℓ : (V × V) →ₗ[ℝ] ℝ, ℓ (ray χ m a.cp a.vx) = 1 ∧ (∀ b ∈ (cc A A').erase a, ℓ (ray χ m b.cp b.vx) = 0) ∧ ∀ b ∈ c', b ∉ cc A A' → ℓ (ray χ m b.cp b.vx) < 0 := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨u, v⟩ := a
  rcases mem_cc.1 ha with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> dsimp only at hu hv <;> subst hu
  · -- first copy: moved by `ζ`
    set D := A'.image (R3EVEN.fuR χ m)^[m * χ.order + 1] with hD
    have hP := Pr_zt cs χ hM hV hm1 h
    obtain ⟨C, ⟨c1, c2, c3⟩, c4⟩ := wall_ex cs χ hM hV hm hP hv
    have red : ∀ c', c' ∈ facets (Xi cs χ m vt) ∧ c' ≠ cc A A' ∧ (cc A A').erase ⟨false, v⟩ ⊆ c' → ∃ E, c' = cc E A' ∧ Pr cs χ m vt D E ∧ E ≠ A ∧ A.erase v ⊆ E := by
      rintro c' ⟨h1, h2, h3⟩
      obtain ⟨E, E', h4, rfl⟩ := (fac_iff cs χ).1 h1
      rw [er_f] at h3
      obtain ⟨h5, h6⟩ := cc_sub.1 h3
      obtain rfl := Finset.eq_of_subset_of_card_le h6 (by rw [h.2.1.2, h4.2.1.2])
      exact ⟨E, rfl, (Pr_iff cs χ hM hV hm h.2.1).1 h4, fun e => h2 (by rw [e]), h5⟩
    refine ⟨⟨cc C A', ⟨(fac_iff cs χ).2 ⟨C, A', (Pr_iff cs χ hM hV hm h.2.1).2 c1, rfl⟩, fun e => c2 (Finset.Subset.antisymm (cc_sub.1 e.le).1 (cc_sub.1 e.ge).1), ?_⟩, ?_⟩, ?_⟩
    · rw [er_f]; exact cc_sub.2 ⟨c3, le_rfl⟩
    · intro c' hc'
      obtain ⟨E, rfl, h1, h2, h3⟩ := red c' hc'
      rw [c4 E ⟨h1, h2, h3⟩]
    · intro c' h1 h2 h3
      obtain ⟨E, rfl, h4, h5, h6⟩ := red c' ⟨h1, h2, h3⟩
      obtain ⟨ℓ, l1, l2, l3, l4⟩ := wall_sep cs χ hM hV hm hP hv h4 h5 h6
      have rf : ∀ w ∈ verts (P1OF.cpfL cs χ m), ROTCM.rotL B (th cs χ m) (ray χ m false w) = ray χ m true w := fun w hw => (vfacts cs χ hM hV hm1 hw).2.2.1
      refine ⟨ℓ ∘ₗ ROTCM.rotL B (th cs χ m), ?_, ?_, ?_⟩
      · rw [LinearMap.comp_apply]; dsimp only
        rw [rf v (fa_vert cs χ hM hV hm1 h.1.1 hv)]; exact l1
      · rintro ⟨u, w⟩ hb
        rw [er_f] at hb
        rw [LinearMap.comp_apply]
        rcases mem_cc.1 hb with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> dsimp only at hu hw ⊢ <;> subst hu
        · rw [rf w (fa_vert cs χ hM hV hm1 h.1.1 (Finset.mem_of_mem_erase hw))]; exact l3 w hw
        · have hwv := fa_vert cs χ hM hV hm1 h.2.1.1 hw
          have hz : (R3EVEN.fuR χ m)^[m * χ.order + 1] w ∈ D := Finset.mem_image_of_mem _ hw
          have h7 := (vfacts cs χ hM hV hm1 (fa_vert cs χ hM hV hm1 hP.1.1 hz)).2.2.2
          rw [← Function.iterate_succ_apply' (R3EVEN.fuR χ m), (vfacts cs χ hM hV hm1 hwv).2.1] at h7
          change ℓ (ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) _) = 0
          rw [h7]; exact l2 _ hz
      · rintro ⟨u, w⟩ hb hnb
        rw [LinearMap.comp_apply]
        rcases mem_cc.1 hb with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> dsimp only at hu hw ⊢ <;> subst hu
        · rw [rf w (fa_vert cs χ hM hV hm1 h4.2.1.1 hw)]
          exact l4 w hw fun hh => hnb (mem_cc.2 (Or.inl ⟨rfl, hh⟩))
        · exact absurd (mem_cc.2 (Or.inr ⟨rfl, hw⟩)) hnb
  · obtain ⟨C, ⟨c1, c2, c3⟩, c4⟩ := wall_ex cs χ hM hV hm h hv
    have red : ∀ c', c' ∈ facets (Xi cs χ m vt) ∧ c' ≠ cc A A' ∧ (cc A A').erase ⟨true, v⟩ ⊆ c' → ∃ E, c' = cc A E ∧ Pr cs χ m vt A E ∧ E ≠ A' ∧ A'.erase v ⊆ E := by
      rintro c' ⟨h1, h2, h3⟩
      obtain ⟨E', E, h4, rfl⟩ := (fac_iff cs χ).1 h1
      rw [er_t] at h3
      obtain ⟨h5, h6⟩ := cc_sub.1 h3
      obtain rfl := Finset.eq_of_subset_of_card_le h5 (by rw [h.1.2, h4.1.2])
      exact ⟨E, rfl, h4, fun e => h2 (by rw [e]), h6⟩
    refine ⟨⟨cc A C, ⟨(fac_iff cs χ).2 ⟨A, C, c1, rfl⟩, fun e => c2 (Finset.Subset.antisymm (cc_sub.1 e.le).2 (cc_sub.1 e.ge).2), ?_⟩, ?_⟩, ?_⟩
    · rw [er_t]; exact cc_sub.2 ⟨le_rfl, c3⟩
    · intro c' hc'
      obtain ⟨E, rfl, h1, h2, h3⟩ := red c' hc'
      rw [c4 E ⟨h1, h2, h3⟩]
    · intro c' h1 h2 h3
      obtain ⟨E, rfl, h4, h5, h6⟩ := red c' ⟨h1, h2, h3⟩
      obtain ⟨ℓ, l1, l2, l3, l4⟩ := wall_sep cs χ hM hV hm h hv h4 h5 h6
      refine ⟨ℓ, l1, ?_, ?_⟩
      · rintro ⟨u, w⟩ hb
        rw [er_t] at hb
        rcases mem_cc.1 hb with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> dsimp only at hu hw ⊢ <;> subst hu
        · exact l2 w hw
        · exact l3 w hw
      · rintro ⟨u, w⟩ hb hnb
        rcases mem_cc.1 hb with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> dsimp only at hu hw ⊢ <;> subst hu
        · exact absurd (mem_cc.2 (Or.inl ⟨rfl, hw⟩)) hnb
        · exact l4 w hw fun hh => hnb (mem_cc.2 (Or.inr ⟨rfl, hh⟩))

theorem ind' {A A' : Finset Vx} (h : Pr cs χ m vt A A') : LinearIndependent ℝ (fun a : cc A A' => RR (a : Cop Bool Vx)) := by
  have h1 : LinearIndepOn ℝ RR (↑(cc A A') : Set (Cop Bool Vx)) := linearIndepOn_finset_iff.2 (ind cs χ hM hV hm h)
  exact h1

theorem crd {A A' : Finset Vx} (h : Pr cs χ m vt A A') : (cc A A').card = Module.finrank ℝ (V × V) := by
  rw [cc_card, h.1.2, h.2.1.2, Module.finrank_prod, Module.finrank_finsupp_self]

/-- **the fan certificate** -/
theorem cert : Nonempty (F76.FanCert (⊤ : Submodule ℝ (V × V)) RR (Xi cs χ m vt)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hfr : Module.finrank ℝ (⊤ : Submodule ℝ (V × V)) = Module.finrank ℝ (V × V) := finrank_top ℝ (V × V)
  obtain ⟨ε₀, he0, he⟩ := F76.Coord.eps_avoid (ρ := RR) (Φ := (facets (Xi cs χ m vt)).filter fun c => p0 cs χ ∉ coneOf RR c) (p0 cs χ) (dr cs χ m vt)
    (fun c hc => by obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 (Finset.mem_filter.1 hc).1; exact ind' cs χ hM hV hm h)
    (fun c hc => by obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 (Finset.mem_filter.1 hc).1; exact crd cs χ hM hV hm h)
    (fun c hc => (Finset.mem_filter.1 hc).2)
  have hε : 0 < ε₀ / 2 := by linarith
  have h2 := he (ε₀ / 2) hε (by linarith)
  obtain ⟨l, hl, hls⟩ := pt_mem cs χ hM hV hm hε
  set c0 := cc (A0 cs χ m vt) (A0 cs χ m vt) with hc0
  have hP0 := Pr0 cs χ hM hV hm
  have huni : ∀ c ∈ facets (Xi cs χ m vt), p0 cs χ + (ε₀ / 2) • dr cs χ m vt ∈ coneOf RR c → c = c0 := by
    intro c hc hp
    obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
    by_cases h3 : p0 cs χ ∈ coneOf RR (cc A A')
    · exact one_cone cs χ hM hV hm h h3 hε hp
    · exact absurd hp (h2 _ (Finset.mem_filter.2 ⟨hc, h3⟩))
  exact ⟨{
    complex := ⟨(mem_Xi cs χ).2 ⟨_, _, hP0, Finset.empty_subset _⟩, fun s hs t ht => by
      obtain ⟨A, A', h, h3⟩ := (mem_Xi cs χ).1 hs
      exact (mem_Xi cs χ).2 ⟨A, A', h, ht.trans h3⟩⟩
    card_eq := fun c hc => by
      obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
      rw [hfr]; exact crd cs χ hM hV hm h
    indep := fun c hc => by
      obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
      exact ind' cs χ hM hV hm h
    mem := fun _ _ _ _ => Submodule.mem_top
    closed := fun c hc a ha => by
      obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
      exact (wall cs χ hM hV hm h ha).1
    sep := fun c hc a ha c' hc' hne hs => by
      obtain ⟨A, A', h, rfl⟩ := (fac_iff cs χ).1 hc
      exact (wall cs χ hM hV hm h ha).2 c' hc' hne hs
    p := p0 cs χ + (ε₀ / 2) • dr cs χ m vt
    p_mem := Submodule.mem_top
    p_generic := fun c hc s hs hp => by
      have h3 := huni c hc (F76.Coord.coneOf_mono hs.1 hp)
      subst h3
      obtain ⟨l', hl', hs'⟩ := hp
      obtain ⟨a, ha, hna⟩ := Finset.exists_of_ssubset hs
      have h4 : ∑ b ∈ c0, (l b - if b ∈ s then l' b else 0) • ray χ m b.cp b.vx = 0 := by
        have e1 : ∀ b : Cop Bool Vx, (l b - if b ∈ s then l' b else 0) • ray χ m b.cp b.vx = l b • ray χ m b.cp b.vx - if b ∈ s then l' b • ray χ m b.cp b.vx else 0 := fun b => by
          split_ifs
          · exact sub_smul (l b) (l' b) (ray χ m b.cp b.vx)
          · rw [sub_zero, sub_zero]
        have e2 : p0 cs χ + (ε₀ / 2) • dr cs χ m vt = ∑ b ∈ s, l' b • ray χ m b.cp b.vx := hs'
        rw [Finset.sum_congr rfl fun b _ => e1 b, Finset.sum_sub_distrib, ← hls, e2, Finset.sum_ite_mem, Finset.inter_eq_right.2 hs.1, sub_self]
      have h5 := ind cs χ hM hV hm hP0 _ h4 a ha
      rw [if_neg hna, sub_zero] at h5
      exact absurd h5 (hl a).ne'
    cover := ⟨c0, ⟨(fac_iff cs χ).2 ⟨_, _, hP0, rfl⟩, l, fun a _ => (hl a).le, hls⟩, fun c hc => huni c hc.1 hc.2⟩ }⟩

end Ct

end PRINTFAN

/-! ## 3. Theorem B (1) -/

namespace PRINTFAN

open F1 F16 F74

section
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {e : ι → κ} {ρ : ι → U} {r : κ → U}

/-- the converse of `FANONE.move`: the names of the rays do not matter -/
theorem unmove (he : Function.Injective e) {Φ : Finset (Finset ι)} (hF : IsCompleteFan ⊤ r (Φ.image fun c => c.image e)) (hr : ∀ c ∈ Φ, ∀ a ∈ c, r (e a) = ρ a) :
    IsCompleteFan ⊤ ρ Φ := by
  have hi : Function.Injective fun c : Finset ι => c.image e := Finset.image_injective he
  have mem : ∀ {c : Finset ι}, c.image e ∈ Φ.image (fun c => c.image e) → c ∈ Φ := fun {c} h => by
    obtain ⟨c', hc', h'⟩ := Finset.mem_image.1 h
    rwa [← hi h']
  obtain ⟨⟨h0, h1⟩, -, h3, h4, h5⟩ := hF
  have im : ∀ c ∈ Φ, c.image e ∈ Φ.image fun c => c.image e := fun c hc => Finset.mem_image_of_mem _ hc
  have h1' : ∀ c ∈ Φ, ∀ t, t ⊆ c → t ∈ Φ := fun c hc t ht => mem (h1 _ (im c hc) _ (Finset.image_subset_image ht))
  refine ⟨⟨mem (by rw [Finset.image_empty]; exact h0), h1'⟩, fun _ _ _ _ => trivial, fun c hc => ?_, fun c hc c' hc' => ?_, fun x _ => ?_⟩
  · have h := (h3 _ (im c hc)).comp (fun a : c => (⟨e a, Finset.mem_image_of_mem e a.2⟩ : c.image e)) fun a b h => Subtype.ext (he (congrArg Subtype.val h))
    convert h using 1
    funext a
    exact (hr c hc a a.2).symm
  · rw [← FANONE.cone_im he (hr c hc), ← FANONE.cone_im he (hr c' hc'), h4 _ (im c hc) _ (im c' hc'), ← Finset.image_inter _ _ he,
      FANONE.cone_im he (hr _ (h1' c hc _ Finset.inter_subset_left))]
  · obtain ⟨s, hs, hx⟩ := h5 x trivial
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨c, hc, by rwa [FANONE.cone_im he (hr c hc)] at hx⟩

end

section
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the doubled cluster fan is a complete simplicial fan: the certificate of the linked pairs, read in the names of the first paper -/
theorem xi_fan1 (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) :
    IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := 1) le_rfl
  obtain ⟨c⟩ := cert cs χ hM hV rfl
  have h := F76.fanCertSound F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ c
  rw [FUSSLEVONE.xi_one cs χ hM hω hk hV] at h
  exact unmove FANONE.one_inj h fun c hc a ha => FANONE.ray_one cs χ hM hk a (FANONE.xi_v cs χ hc ha)

end

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **Theorem B (1) of the print, with its proof along the print.**

Statement. For every finite irreducible Coxeter system and every colouring, the fundamental weights and a decoration exist, and for all of them the statement
`FANCOUNT.UNIT_FANCOUNT` holds: (1) the doubled cluster fan `Xi` is a complete simplicial fan in `V ⊕ iV`; (2) every facet has `2n` vertices, and there are `|W| Cat(W)^2`
facets; (3) different faces have different cones; (4) every vertex of each copy of `CPF(W)` is a ray, and different vertices span different rays; (5) a set of vertices of one
copy spans a cone of the fan if and only if it is a face of `CPF(W)`.

Hand proof (the printed one). Let `([C, 1], [D, u])` be a linked pair of facets, with labels `a`, `b` at the times `t_a, t_b ∈ [0, h + 1]`, and `L = h + 2`.
(5.7) The products `⟨l_a, u l_b⟩` are those of the lifts of `l_a`, `l_b` in one window. They fix `u l_b`, because the `l_a` are a basis. So for each `C, D` there is one `u`,
the transition element `r_0(C, D)`.
(5.8) So `u l_b = Σ_a G_ab (-1)^(κ_ab) l_a` with the matrix `(G_ab)` of the two clusters. The matrix of the coordinates of the rays of the second copy, after the rotation of the
ray of `a` to the real axis, has the imaginary part `(sin(π E_ab / L) G_ab)`. By Theorem A at `θ = π / (h + 2) < π / (h + 1)` its determinant is not `0` and has the sign of
`det G`, which is `o(C) o(D)`. So the `2n` rays are independent.
(5.9) At a wall that omits a vertex of the second copy there is exactly one second facet: the cluster `D'` with `D ∖ {b} ⊆ D' ≠ D` is unique, the element `u'` is `r_0(C, D')`, and
the vectors of `D ∩ D'` are the same because the products fix them. The orientation `o` changes its sign at a flip, so the determinant of (5.8) changes its sign, and the two facets
lie on different sides of the wall. A wall that omits a vertex of the first copy is moved to this case by `ζ = exp(iπ/L)`.
(5.10) If a combination of the `2n` rays with coefficients `≥ 0` is real, all the terms are real. Proof: at a good time `s` (for `m = 1`: `s = 0, 1, h + 1, h + 2`) the sum of the
imaginary parts, moved to the window that ends at `s - 1`, has the square of its length at most `0`, so it is `0`. The difference of two good times is a combination of roots of one
positive system with one sign, so each term is `0`.
(5.12) Let `p = Σ w_i` and let `d` be the sum of the other rays of the facet pair of the point. By (5.10) a cone of the complex that contains `p` contains the `n` real vertices of
that pair, and by the times (labels at `0`, `1`, `h + 1` in the first copy, `0`, `h`, `h + 1` in the second) its other rays are `ζ^(±1) w_i`. So the cone with `p + ε d` is unique.
The fan criterion [Hohlweg, Pilaud, Stella, Proposition 16] in the form of a certificate gives the complete fan: independent rays, one second facet at each wall on the other side,
one generic point in exactly one cone. (2) to (5) follow from the count of the sheets and from the faces of the fan, as in `Fancount`.

Fidelity. The statement is `FANCOUNT.UNIT_FANCOUNT`, word for word the statement that the release already has for this theorem; the invariance of the fan under `W`, `ζ` and
conjugation is not in it (release files `Fanzeta`, `Rotcm`). The proof uses Theorem A in the form proved along the print (`PRINTPHASE`, part (5)). It uses these earlier results
as they stand: the equality `sgn det G = o(C) o(D)` (`SIGFAN.goSign_all`), the sign of a flip (`F84.flipSignAll_holds`), the existence of the transition element
(`FANTRANS.trans_zero`), the count of the sheets (`ROTCM.u1e`, `FANCOUNT.card_facets`). The case `m ≥ 2` in the release has the same steps; here they are proved for `m = 1`. -/
def UNIT_PRINTFAN : Prop := FANCOUNT.UNIT_FANCOUNT

open FANCOUNT in
theorem unitProof_PRINTFAN : UNIT_PRINTFAN := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨?_, fun ω hω k hk => ?_⟩
  · obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
    obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
    exact ⟨ω, k, hω, hk⟩
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := xi_fan1 cs χ hM hω hk
  have hH := F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk)
  have hcard := card_facets cs χ hM hω k hk
  have hcone : ∀ c ∈ Xi cs χ ω k, ∀ c' ∈ Xi cs χ ω k, coneOf (xiRay χ k) c = coneOf (xiRay χ k) c' → c = c' := fun c hc c' hc' h => cone_inj hF hc hc' h
  have hv : ∀ (b : Bool), ∀ v ∈ verts (cpf cs χ), {(⟨b, v⟩ : XiVtx B)} ∈ Xi cs χ ω k := by
    intro b v hv
    have := (hH b {v}).2 ((F18.JoinApi.mem_verts_iff _ v).1 hv)
    rwa [Finset.image_singleton] at this
  refine ⟨hF, ⟨fun c hc => F79.Kit.card_facet cs χ ω k hc, hcard⟩, ⟨hcone, ?_⟩, ⟨hv, ?_⟩, ?_⟩
  · have : {K | ∃ c ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) c} = coneOf (xiRay χ k) '' (facets (Xi cs χ ω k) : Set (Finset (XiVtx B))) := by
      ext K; exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
    rw [this, Set.InjOn.ncard_image ?_, Set.ncard_coe_finset, hcard]
    intro c hc c' hc' h
    exact hcone c (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).1 c' (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).1 h
  · intro v v' h h' hne t ht he
    have h1 := hv v.half v.vtx h
    have h2 := hv v'.half v'.vtx h'
    refine hne (Finset.mem_singleton.1 (face_of_ray hF (a := v) (c := {v'}) h1 h2 ?_))
    exact ⟨fun _ => t, fun _ _ => ht.le, by rw [he, Finset.sum_singleton]⟩
  · intro b A hA
    constructor
    · rintro ⟨c, hc, h⟩
      rw [← hH b A]
      refine hF.1.2 _ hc _ fun x hx => ?_
      obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.1 hx
      exact face_of_ray hF (hv b v (hA hvA)) hc (h ▸ ray_mem hx)
    · intro h
      exact ⟨_, (hH b A).2 h, rfl⟩


end PRINTFAN
