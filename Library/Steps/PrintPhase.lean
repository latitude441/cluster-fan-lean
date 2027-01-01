/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintLaw
public import Library.Steps.PrintOne
public import Library.Steps.Phaselaw

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 4.11 (the sign law with a phase) for all `m ≥ 1`, and Theorem A, by the printed proofs

Source: "Cluster parking functions and the doubled cluster fan", Theorem 4.11 and Theorem A, and the proofs that are printed after Theorem 4.11.
-/

namespace PRINTPHASE

open F1 F16 F74
open FANCHAR (Lists IsWindow lft time num)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false

/-- formula (4.11) of the print: `sin (θ j + τ) = sin (θ + τ) ([j]_μ + q [j-1]_μ)` for `μ = 2 cos θ`, `q = - sin τ / sin (θ + τ)` and all integers `j` -/
theorem br_ph {θ τ : ℝ} (hs : Real.sin (θ + τ) ≠ 0) (h0 : Real.sin θ ≠ 0) (j : ℤ) :
    Real.sin (θ * j + τ) = Real.sin (θ + τ) * ((Polynomial.Chebyshev.S ℝ (j - 1)).eval (2 * Real.cos θ) + -Real.sin τ / Real.sin (θ + τ) * (Polynomial.Chebyshev.S ℝ (j - 1 - 1)).eval (2 * Real.cos θ)) := by
  have h1 := PHASELAW.br_sin θ j
  have h2 := PHASELAW.br_sin θ (j - 1)
  unfold PHASELAW.br at h1 h2
  refine mul_right_cancel₀ h0 ?_
  have h3 : ((j - 1 : ℤ) : ℝ) * θ = j * θ - θ := by push_cast; ring
  rw [h3, Real.sin_sub] at h2
  have e : Real.sin (θ + τ) * ((Polynomial.Chebyshev.S ℝ (j - 1)).eval (2 * Real.cos θ) + -Real.sin τ / Real.sin (θ + τ) * (Polynomial.Chebyshev.S ℝ (j - 1 - 1)).eval (2 * Real.cos θ)) * Real.sin θ =
      Real.sin (θ + τ) * ((Polynomial.Chebyshev.S ℝ (j - 1)).eval (2 * Real.cos θ) * Real.sin θ) - Real.sin τ * ((Polynomial.Chebyshev.S ℝ (j - 1 - 1)).eval (2 * Real.cos θ) * Real.sin θ) := by
    field_simp; ring
  rw [e, h1, h2, mul_comm θ, Real.sin_add, Real.sin_add]; ring

theorem sg_of {a b : ℝ} (h : 0 < a * b) : a ≠ 0 ∧ SignType.sign a = SignType.sign b := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.ne', by rw [sign_pos h1, sign_pos h2]⟩
  · exact ⟨h1.ne, by rw [sign_neg h1, sign_neg h2]⟩

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 1 ≤ m)
variable {C D : Set (ℤ × B)} {θ' κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)} {G : ℤ × B → ℤ × B → ℝ} {x z : B → ℤ × B}

/-- the matrix `(sin (θ E_ab + τ) G_ab)` for two `m`-clusters -/
noncomputable def phm (χ : Bicolouring cs) (st : B → B) (m : ℕ) (G : ℤ × B → ℤ × B → ℝ) (x z : B → ℤ × B) (θ τ : ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => Real.sin (θ * ((VIII11M.Eab χ st m (x i) (z j) : ℤ) : ℝ) + τ) * VIII11M.Gm χ st m G x z i j

include hM hω hst hm in
/-- **The printed proof of Theorem 4.11.** `det (sin (θ E_ab + τ) G_ab) · det (G_ab) > 0` on the triangle.

1. By (4.11) and the second equation of Proposition 4.4 the determinant is `sin(θ+τ)^n det(G_ab) det(μ + q - Up - Dn - q Up Dn)`.
2. By the two row vectors (`PRINTROWS.det_sign`) the last factor is not `0`, and it is positive for `q ≥ 0`.
3. For `q < 0` we have `τ > 0`, and the segment from `(θ, 0)` to `(θ, τ)` is in the triangle. The determinant is continuous and not `0` on it, and at `(θ, 0)` it has the sign of `det(G_ab)`. -/
theorem core (H : PRINTCUT.Lk1 χ ω st m C D θ' κ) (hG : VIII11M.IsG χ m C D G) (hx : VIII11M.Enu χ st m C x) (hz : VIII11M.Enu χ st m D z) {θ τ : ℝ}
    (h0 : 0 < θ) (h1 : 0 < θ + τ) (h2 : ((χ.order : ℝ) + 1) * θ + τ < Real.pi) : 0 < (phm cs χ st m G x z θ τ).det * (VIII11M.Gm χ st m G x z).det := by
  obtain rfl := MLWEAK.om_uniq cs hω
  have hst' := MLWEAK.st_w cs χ hM hst
  have cC := (MLWEAK.mcl_cl hM χ hst' hm C).1 H.mC
  have cD := (MLWEAK.mcl_cl hM χ hst' hm D).1 H.mD
  have ml := MLWEAK.cnd_m cs χ fun a ha b hb => (H.l a ha b hb).1
  obtain ⟨K, hK⟩ := VIII11M.K_ex hM χ hm hst' cD C
  obtain ⟨kI, gI⟩ := PRINTLAW.inv_of cs χ hM hω H hG hK
  obtain ⟨-, fin, U, D', hU, hD', hdet⟩ := PRINTCHAR.mchar χ hM hm hst' cC.1 cD.1 ml kI gI hG hK hx hz
  have gk := congrArg Matrix.det (PRINTCHAR.GK_one χ hM hst' hm cC.1 cD.1 ml kI gI hG hK hx hz)
  rw [Matrix.det_mul, Matrix.det_one] at gk
  have g0 : (VIII11M.Gm χ st m G x z).det ≠ 0 := left_ne_zero_of_mul (by rw [gk]; exact one_ne_zero)
  have o2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have o2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast o2
  have hpi := Real.pi_pos
  -- the eigenvector of the Coxeter graph
  obtain ⟨st0, hst0, -, ⟨p, hpos, hp⟩, hu⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have est : st = st0 := funext fun i => FANPLACE.sinj (neg_injective ((hst i).symm.trans (hst0 i)))
  have hps := (hu p (Real.pi / χ.order) hpos (by positivity) (div_le_self hpi.le (by linarith)) hp).2
  rw [← est] at hps
  obtain ⟨S⟩ := PRINTLAW.data cs χ hM hω hst hm hp H hG hpos hps hU hD'
  -- the determinant is not zero, and it has the right sign for `q ≥ 0`
  have key : ∀ t : ℝ, 0 < θ + t → ((χ.order : ℝ) + 1) * θ + t < Real.pi →
      (phm cs χ st m G x z θ t).det ≠ 0 ∧ (0 ≤ -Real.sin t / Real.sin (θ + t) → 0 < (phm cs χ st m G x z θ t).det * (VIII11M.Gm χ st m G x z).det) := fun t t1 t2 => by
    have a1 : (χ.order : ℝ) * θ < Real.pi := by nlinarith
    have a2 : 0 < Real.sin (θ + t) := Real.sin_pos_of_pos_of_lt_pi t1 (by nlinarith)
    have a3 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by nlinarith)
    have e1 : phm cs χ st m G x z θ t = Real.sin (θ + t) • VIII11M.Mq (VIII11M.Gm χ st m G x z) (fun i j => VIII11M.Eab χ st m (x i) (z j)) (-Real.sin t / Real.sin (θ + t)) (2 * Real.cos θ) := by
      ext i j
      unfold phm VIII11M.Mq
      rw [Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, br_ph a2.ne' a3.ne', mul_assoc]
    obtain ⟨r1, r2⟩ := PRINTROWS.det_sign S o2 h0 t1 t2 rfl
    rw [e1, Matrix.det_smul, hdet]
    refine ⟨mul_ne_zero (pow_ne_zero _ a2.ne') (mul_ne_zero g0 r1), fun hq => ?_⟩
    have := r2 hq
    have g2 : 0 < (VIII11M.Gm χ st m G x z).det * (VIII11M.Gm χ st m G x z).det := mul_self_pos.2 g0
    calc 0 < Real.sin (θ + t) ^ Fintype.card B * ((VIII11M.Gm χ st m G x z).det * (VIII11M.Gm χ st m G x z).det) * _ := mul_pos (mul_pos (pow_pos a2 _) g2) this
      _ = _ := by ring
  by_cases hq : 0 ≤ -Real.sin τ / Real.sin (θ + τ)
  · exact (key τ h1 h2).2 hq
  -- `q < 0`, so `τ > 0`
  have a1 : (χ.order : ℝ) * θ < Real.pi := by nlinarith
  have a2 : 0 < Real.sin (θ + τ) := Real.sin_pos_of_pos_of_lt_pi h1 (by nlinarith)
  have hτ : 0 < τ := by
    by_contra h
    refine hq (div_nonneg (neg_nonneg.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) (by nlinarith))) a2.le)
  let F : ℝ → ℝ := fun s => (phm cs χ st m G x z θ (s * τ)).det * (VIII11M.Gm χ st m G x z).det
  have hF : Continuous F := by
    refine Continuous.mul (Continuous.matrix_det (continuous_matrix fun i j => ?_)) continuous_const
    unfold phm; simp only [Matrix.of_apply]; fun_prop
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, F s ≠ 0 := fun s hs => by
    have b1 : 0 ≤ s * τ := mul_nonneg hs.1 hτ.le
    have b2 : s * τ ≤ τ := by nlinarith [hs.2]
    exact mul_ne_zero (key (s * τ) (by linarith) (by linarith)).1 g0
  have hF0 : 0 < F 0 := by
    change 0 < (phm cs χ st m G x z θ (0 * τ)).det * _
    rw [zero_mul]
    exact (key 0 (by linarith) (by linarith)).2 (by rw [Real.sin_zero, neg_zero, zero_div])
  have hF1 : F 1 = (phm cs χ st m G x z θ τ).det * (VIII11M.Gm χ st m G x z).det := by change (phm cs χ st m G x z θ (1 * τ)).det * _ = _; rw [one_mul]
  rw [← hF1]
  by_contra hcon
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hF.continuousOn ⟨not_lt.1 hcon, hF0.le⟩
  exact hne s hs hs0

include hM hst in
/-- the data of Section 4 for two `m`-clusters with the condition (3.6), for every `m ≥ 1` -/
theorem lk1_all (hm : 1 ≤ m) (hst' : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (cC : VIII11M.IsCl χ st m C) (cD : VIII11M.IsCl χ st m D) (h1 : VIII11M.Ml1 χ m C D) (hω : IsFundamentalWeights M (MLWEAK.om M)) : ∃ θ' κ, PRINTCUT.Lk1 χ (MLWEAK.om M) st m C D θ' κ := by
  have mC := (MLWEAK.mcl_cl hM χ hst' hm C).2 cC
  have mD := (MLWEAK.mcl_cl hM χ hst' hm D).2 cD
  rcases Nat.lt_or_ge 1 m with h | h
  · have cn : MLWEAK.Cnd χ (MLWEAK.om M) m C D := fun a ha b hb u v => by
      have := h1 a ha b hb u v
      rw [MLWEAK.ll_lv, MLWEAK.dd_dv]; exact this
    obtain ⟨θ', κ, L⟩ := PRINTCUT.lk_ex cs χ hM hω hst hm mC mD (MLWEAK.cnd_ml cs χ hM hω hst mC.1 mD.1 cn)
    exact ⟨θ', κ, PRINTCUT.lk1_two cs χ hM hω hst h L⟩
  · obtain rfl : m = 1 := by omega
    obtain ⟨a, ha, rfl⟩ := (PRINTONE.lifts1 B W M cs hM χ _ hω st hst C).1 mC
    obtain ⟨a', ha', rfl⟩ := (PRINTONE.lifts1 B W M cs hM χ _ hω st hst D).1 mD
    exact PRINTONE.lk1_one cs χ hM hω hst ha ha'
/-! ### two clusters given by lists of labels (`m = 1`) -/

variable {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G0 : Matrix B B ℝ} (hG0 : IsWindow χ a a' G0) {P P' : B × ℤ → ℤ × B}

include hM hω hst in
theorem P_sh1 (hP : PRINTONE.IsP cs χ a P) (i : B) (n : ℤ) : FUSSPL.shk χ st 1 1 (P (i, n)) = P (i, n + 1) := by
  refine VIII1STEP.place_ext cs χ hM ?_ ?_
  · rw [VIII11C.shk_fst, (hP _).2.1, (hP _).2.1, MLWEAK.time_succ, one_mul]
  · rw [MLWEAK.dd1 cs χ hM hω hst, (hP _).2.2, (hP _).2.2, MLWEAK.lft_succ]

include hM hω hst in
theorem P_sh (hP : PRINTONE.IsP cs χ a P) (i : B) (k : ℤ) : ∀ n : ℤ, FUSSPL.shk χ st 1 k (P (i, n)) = P (i, n + k) := by
  induction k using Int.induction_on with
  | zero => intro n; rw [VIII11C.shk_zero, add_zero]
  | succ k ih => intro n; rw [add_comm (k : ℤ) 1, ← VIII11C.shk_shk cs χ hst, ih, P_sh1 cs χ hM hω hst hP]; congr 2; ring
  | pred k ih =>
    intro n
    have h1 := P_sh1 cs χ hM hω hst hP i (n - 1)
    rw [sub_add_cancel] at h1
    rw [← h1, VIII11C.shk_shk cs χ hst, sub_add_cancel, ih]; congr 2; ring

include hM hω hst ha in
theorem enu_P (hP : PRINTONE.IsP cs χ a P) : VIII11M.Enu χ st 1 (MLWEAK.Lfs χ a) fun i => P (i, 0) := by
  refine ⟨fun i => PRINTONE.P_lif cs χ hP _, fun c hc => ?_⟩
  obtain ⟨⟨i, n⟩, rfl⟩ := PRINTONE.P_sur cs χ hM hP hc
  refine ⟨i, ⟨n, by rw [P_sh cs χ hM hω hst hP, zero_add]⟩, ?_⟩
  rintro i' ⟨k, hk⟩
  dsimp only at hk
  rw [P_sh cs χ hM hω hst hP] at hk
  exact (congrArg Prod.fst (PRINTONE.P_inj cs χ hM ha hP hk)).symm

include hM hω hst ha ha' hG0 in
/-- the matrix of the two lists is the matrix of the two sets of places -/
theorem phm_one (hP : PRINTONE.IsP cs χ a P) (hP' : PRINTONE.IsP cs χ a' P') {G : ℤ × B → ℤ × B → ℝ} (hG : VIII11M.IsG χ 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') G) (f : ℤ → ℝ) (i j : B) :
    f (VIII11M.Eab χ st 1 (P (i, 0)) (P' (j, 0))) * VIII11M.Gm χ st 1 G (fun i => P (i, 0)) (fun j => P' (j, 0)) i j = f (FANCHAR.Eab χ a a' i j) * G0 i j := by
  classical
  have hL := PRINTONE.per_one cs χ
  have hLp : VIII11M.Lp χ 1 = (χ.order : ℤ) + 2 := hL
  have hC := PRINTONE.lif_mcl1 cs χ hM hω hst ha
  -- the two expansions of `b`
  have e1 : VIII11M.tb χ 1 (MLWEAK.Lfs χ a) G (P' (j, 0)) = PRINTONE.psi P (FANCHAR.eB χ a a' G0 (j, 0)) :=
    VIII11C.tl_uniq cs χ hM hω hC.1 (PRINTLAW.tb_tl cs χ hG (PRINTONE.P_lif cs χ hP' _)) (PRINTONE.psi_eB_tl cs χ hM hω ha ha' hG0 hP hP' (j, 0))
  have e2 : ∀ n : ℤ, (PRINTONE.psi P (FANCHAR.eB χ a a' G0 (j, 0))) (P (i, n)) = if n = num χ (a i) (a' j) then G0 i j else 0 := fun n => by
    unfold FANCHAR.eB
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_smul, PRINTONE.psi_eA, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      dsimp only
      rw [zero_add]
      by_cases h : n = num χ (a i) (a' j)
      · rw [if_pos h, if_pos (by rw [h]), mul_one]
      · rw [if_neg h, if_neg (fun h' => h (congrArg Prod.snd (PRINTONE.P_inj cs χ hM ha hP h')).symm), mul_zero]
    · intro i' _ hne
      rw [map_smul, PRINTONE.psi_eA, Finsupp.smul_apply, Finsupp.single_apply, if_neg (fun h' => hne (congrArg Prod.fst (PRINTONE.P_inj cs χ hM ha hP h'))), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have e3 : ∀ c ∈ VIII11M.Wn χ 1 (MLWEAK.Lfs χ a) ((P' (j, 0)).1 - VIII11M.Lp χ 1 + 1), VIII11M.tb χ 1 (MLWEAK.Lfs χ a) G (P' (j, 0)) c = G c (P' (j, 0)) := fun c hc => by
    unfold VIII11M.tb
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · intro h; exact absurd hc h
  -- the lift of `a i` in the window
  have hst' := MLWEAK.st_w cs χ hM hst
  obtain rfl := MLWEAK.om_uniq cs hω
  have cC := (MLWEAK.mcl_cl hM χ hst' le_rfl _).1 hC
  have m1 := VIII11M.lif_mem hM χ cC.1 ((P' (j, 0)).1 - VIII11M.Lp χ 1 + 1) (PRINTONE.P_lif cs χ hP (i, 0))
  obtain ⟨n, hn⟩ : ∃ n, VIII11M.lif χ st 1 ((P' (j, 0)).1 - VIII11M.Lp χ 1 + 1) (P (i, 0)) = P (i, n) := by
    unfold VIII11M.lif; exact ⟨_, by rw [P_sh cs χ hM hω hst hP, zero_add]⟩
  have g1 : VIII11M.Gm χ st 1 G (fun i => P (i, 0)) (fun j => P' (j, 0)) i j = if n = num χ (a i) (a' j) then G0 i j else 0 := by
    unfold VIII11M.Gm
    rw [Matrix.of_apply]
    dsimp only
    rw [← e3 _ m1, hn, e1, e2]
  have E1 : VIII11M.Eab χ st 1 (P (i, 0)) (P' (j, 0)) = time χ (a' j) 0 + 1 - time χ (a i) n := by
    unfold VIII11M.Eab; rw [hn, (hP _).2.1, (hP' _).2.1]
  have E2 : FANCHAR.Eab χ a a' i j = time χ (a' j) 0 + 1 - time χ (a i) (num χ (a i) (a' j)) := by
    unfold FANCHAR.Eab; congr 2; unfold time; ring
  rw [g1, E1, E2]
  by_cases h : n = num χ (a i) (a' j)
  · rw [if_pos h, h]
  · rw [if_neg h, mul_zero]
    -- the lifts differ, so the lift `num` is at the time `T + 1`, and there `G_ab = 0`
    by_contra h5
    have h6 : G0 i j ≠ 0 := fun h7 => h5 (by rw [h7, mul_zero])
    have h7 := PRINTONE.G_top cs χ hM ha ha' hG0 h6
    have h8 := FANTWO.numwin cs χ hM ha ha' i j 0
    rw [zero_add] at h8
    obtain ⟨-, w1, w2⟩ := (VIII11M.mem_Wn χ).1 m1
    rw [hn, (hP _).2.1, (hP' _).2.1, hLp] at w1 w2
    dsimp only at w1 w2
    exact h (FANTWO.time_inj cs χ (v := a i) (s := time χ (a' j) 0 - (χ.order + 1)) (by omega) (by omega) (by omega) (by omega))

include hM ha ha' hG0 in
/-- **Theorem 4.11 for two clusters**: the determinant is not `0` and has the sign of `det (G_ab)`, which is not `0`. -/
theorem one {θ τ : ℝ} (h0 : 0 < θ) (h1 : 0 < θ + τ) (h2 : ((χ.order : ℝ) + 1) * θ + τ < Real.pi) :
    G0.det ≠ 0 ∧ (PHASELAW.phM χ a a' G0 θ τ).det ≠ 0 ∧ SignType.sign (PHASELAW.phM χ a a' G0 θ τ).det = SignType.sign G0.det := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  obtain ⟨ω, hω⟩ : ∃ ω, IsFundamentalWeights M ω := F9.Glue.exists_isFundamentalWeights cs
  obtain rfl := MLWEAK.om_uniq cs hω
  have hst' := MLWEAK.st_w cs χ hM hst
  obtain ⟨θ', κ, L⟩ := PRINTONE.lk1_one cs χ hM hω hst ha ha'
  obtain ⟨P, hP⟩ := PRINTONE.isP_ex cs χ hM ha
  obtain ⟨P', hP'⟩ := PRINTONE.isP_ex cs χ hM ha'
  have cC := (MLWEAK.mcl_cl hM χ hst' le_rfl _).1 L.mC
  obtain ⟨G, hG⟩ := VIII11M.G_ex hM χ le_rfl hst' cC (MLWEAK.Lfs χ a')
  have r := core cs χ hM hω hst le_rfl L hG (enu_P cs χ hM hω hst ha hP) (enu_P cs χ hM hω hst ha' hP') h0 h1 h2
  have e1 : phm cs χ st 1 G (fun i => P (i, 0)) (fun j => P' (j, 0)) θ τ = PHASELAW.phM χ a a' G0 θ τ := by
    ext i j
    unfold phm PHASELAW.phM
    rw [Matrix.of_apply, Matrix.of_apply]
    exact phm_one cs χ hM hω hst ha ha' hG0 hP hP' hG (fun k => Real.sin (θ * (k : ℝ) + τ)) i j
  have e2 : VIII11M.Gm χ st 1 G (fun i => P (i, 0)) (fun j => P' (j, 0)) = G0 := by
    ext i j
    have := phm_one cs χ hM hω hst ha ha' hG0 hP hP' hG (fun _ => 1) i j
    rwa [one_mul, one_mul] at this
  rw [e1, e2] at r
  exact ⟨right_ne_zero_of_mul r.ne', sg_of r⟩

/-! ### the two sides of the triangle for `m = 1` -/

include hM in
/-- `D = C`: `G_ab = δ_ab` and `E_bb = 1` -/
theorem side_low : ∃ (a : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ IsWindow χ a a G ∧
    (∀ x φ : ℝ, PHASELAW.phM χ a a G x φ = Real.sin (x + φ) • (1 : Matrix B B ℝ)) ∧ ∀ x φ : ℝ, x + φ = 0 → (PHASELAW.phM χ a a G x φ).det = 0 := by
  obtain ⟨D, hD⟩ := FANCHAR.exists_cluster cs χ
  obtain ⟨b, hb, -⟩ := FANCHAR.exists_list cs χ hD
  have hW : IsWindow χ b b 1 := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [PHASELAW.num_self cs χ]; simp [lft]
    · intro i _ hij; simp [Matrix.one_apply_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hform : ∀ x φ : ℝ, PHASELAW.phM χ b b 1 x φ = Real.sin (x + φ) • (1 : Matrix B B ℝ) := by
    intro x φ
    ext i j
    unfold PHASELAW.phM FANCHAR.Eab
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [PHASELAW.num_self cs χ]
      unfold FANCHAR.time
      rw [zero_mul, add_zero, add_sub_cancel_left, Int.cast_one, mul_one]
    · rw [Matrix.one_apply_ne hij, mul_zero, mul_zero]
  have : Nonempty B := hM.1
  exact ⟨b, 1, hb, hW, hform, fun x φ h => by rw [hform, h, Real.sin_zero, zero_smul, Matrix.det_zero]⟩

include hM in
/-- `C` any cluster, `D` the cluster of the labels of the places `a` with `a⁺ ∈ C`: `G_ab = -δ_ab` and `E_ab = h + 1` -/
theorem side_high : ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
    (∀ x φ : ℝ, PHASELAW.phM χ a a' G x φ = -Real.sin (((χ.order : ℝ) + 1) * x + φ) • (1 : Matrix B B ℝ)) ∧
    ∀ x φ : ℝ, ((χ.order : ℝ) + 1) * x + φ = Real.pi → (PHASELAW.phM χ a a' G x φ).det = 0 := by
  have : Nonempty B := hM.1
  obtain ⟨D, hD⟩ := FANCHAR.exists_cluster cs χ
  obtain ⟨b, hb, -⟩ := FANCHAR.exists_list cs χ hD
  have hW : IsWindow χ (fun j => F16.Rphi χ (b j)) b (-1) := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [(FANCHAR.num_R cs χ hM (FANCHAR.mem_ap cs χ hb j)).1]; simp
    · intro i _ hij; simp [Matrix.one_apply_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hE : ∀ i, FANCHAR.Eab χ (fun j => F16.Rphi χ (b j)) b i i = (χ.order : ℤ) + 1 := fun i => by
    unfold FANCHAR.Eab
    rw [(FANCHAR.num_R cs χ hM (FANCHAR.mem_ap cs χ hb i)).2]; ring
  have hform : ∀ x φ : ℝ, PHASELAW.phM χ (fun j => F16.Rphi χ (b j)) b (-1) x φ = -Real.sin (((χ.order : ℝ) + 1) * x + φ) • (1 : Matrix B B ℝ) := by
    intro x φ
    ext i j
    unfold PHASELAW.phM
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    by_cases hij : i = j
    · subst hij
      rw [hE]; push_cast; rw [mul_comm x]; ring
    · rw [Matrix.one_apply_ne hij, neg_zero, mul_zero, mul_zero]
  refine ⟨_, b, -1, FANCHAR.lists_R cs χ hM hb, hb, hW, hform, fun x φ h => ?_⟩
  rw [hform, h, Real.sin_pi, neg_zero, zero_smul, Matrix.det_zero]

end

/-- **Theorem 4.11 (sign law with a phase), for every `m ≥ 1`, and Theorem A.** For every finite irreducible Coxeter system and both colourings:

(1) Let `m ≥ 1`, let `C`, `D` be `m`-clusters with condition (3.6), let `(G_ab)` be their matrix, and let `θ > 0`, `θ + τ > 0`, `(h+1)θ + τ < π`. Then `det(G_ab) ≠ 0`, and
`det(sin(θ E_ab + τ) G_ab)` is not `0` and has the sign of `det(G_ab)`.
(2) The same for two arbitrary clusters (`m = 1`), given by the lists `a`, `a'` of their labels; the matrix `G` exists and is unique.
(3) There is a cluster `C` for which the matrix of the pair `(C, C)` is `sin(θ+τ)` times the unit matrix for all real `θ`, `τ`; so its determinant is `sin(θ+τ)^n`, and it is `0` if `θ + τ = 0`.
(4) There is a pair `(C, D)` for which the matrix is `-sin((h+1)θ+τ)` times the unit matrix for all real `θ`, `τ`; so its determinant is `0` if `(h+1)θ + τ = π`.
(5) Theorem A: for two clusters and `0 < θ < π/(h+1)`, `det(sin(θ E_ab) G_ab)` is not `0` and has the sign of `det(G_ab)`, and there is a pair for which this determinant is `0` at `θ = π/(h+1)`.

Source: Theorem 4.11 and Theorem A of "Cluster parking functions and the doubled cluster fan".

Hand proof: the printed one, step by step.
1. Matrices for `Up` and `Dn` (`PRINTLAW.data`). The index set is the disjoint union of the sets `X_s` modulo the shift. The classes `p(e_x)` of the vectors `d_x`, `x ∈ X_s`, span `𝒱` (Lemma 4.8). The canonical decompositions of `Up d_x` and `Dn d_x`
(Proposition 4.7) are the columns of matrices with entries `≥ 0`; with `k_x = t_x - s`, `Up` lowers `k` and `Dn` raises it, by Proposition 4.7 (2).
2. Two row vectors (`PRINTROWS.row_U`, `row_D`). With `sin((h+1)η) + q sin(hη) = 0`, `0 < η < π/h`, `φ₁(j) = sin(jη)`, `φ₂(j) = sin(jη) + q sin((j-1)η)` and the Perron vector `ρ`, the rows `w_ν(x) = ρ_x φ_ν(k_x + 1)` are positive and
`w₁ Up ≤ ρ_x φ₁(k_x)`, `w₂ Dn ≤ ρ_x φ₂(k_x + 2)`. This uses the linear forms `Λ₁`, `Λ₂` (`PRINTLAW.lam`) and that `sin(uη)/sin(uπ/h)` increases.
3. The case `q ≥ 0` (`PRINTROWS.eig_pos`): each eigenvalue of `N = Up + Dn + q Up Dn` has absolute value at most `2cos η + q`.
4. The determinant (`PRINTPHASE.core`). With `μ = 2cos θ`, `q = -sin τ/sin(θ+τ)` it is `sin(θ+τ)^n det(G_ab) det(μ + q - Up - Dn - q Up Dn)` by (4.11) and the second equation of Proposition 4.4 for all `m ≥ 1` (`PRINTCHAR.mchar`).
There is `η` with `θ < η < π/h` as in step 2. For `q ≥ 0` the polynomial `det(x - N)` is monic and has no zero above `2cos η + q`, so it is positive at `μ + q`.
5. The case `q < 0` (`PRINTROWS.eig_neg`): with `r = -q`, `P = (1 - r Up)(1 - r Dn)` and `κ_q = 1 + q² + 2q cos η > 0`, each eigenvalue of `P` has absolute value at least `κ_q`, and `0 < 1 + q² + qμ < κ_q`. So the determinant is not `0`.
6. The sign for `q < 0`: continuity on the triangle, along the segment from `(θ, 0)` to `(θ, τ)`.
7. The two sides: `D = C` gives `G = 1`, `E = 1`; `D = {a : a⁺ ∈ C}` gives `G = -1`, `E = h+1`.
8. Theorem A is the case `m = 1`, `τ = 0`, with the pair of (4) at `θ = π/(h+1)`.
For `m = 1` the facts of Section 4 that the print proves for `m ≥ 2` or for all `m ≥ 1` are in `PRINTCUT` (Lemma 4.6 (2), (3), Proposition 4.7, Lemma 4.8), `PRINTCHAR` (Proposition 4.4) and `PRINTONE` (Proposition 3.11 for places, Lemma 4.6 (1)).

Fidelity. In (1) `IsCl χ st m C` says that `C` is the set of all lifts of the `m`-labels of an `m`-cluster, `Ml1` is condition (3.6) (for `m = 1` it holds for each pair of clusters), `IsG` is the expansion `d_b = ∑ G_ab d_a` over the lifts
with `0 ≤ t_b - t_a ≤ L - 1`, `Enu` lists the `m`-labels, each once, and `Gm`, `Eab` are `G_ab`, `E_ab = t_b + 1 - t_a`. In (2) to (5) a cluster is a list `a : B → V` of its labels, `IsWindow` is the expansion `d_b = ∑ G_ab d_a` over the lifts in `[T-h, T+1]`, and
`PHASELAW.phM χ a a' G θ τ` is the matrix `(sin(θ E_ab + τ) G_ab)`. `χ.order` is the Coxeter number `h`. `st` is `i ↦ i*`. The rows and columns are indexed by the nodes, as each cluster has `n` labels. The clause `det(G_ab) ≠ 0` is part of Theorem A and of (1).
The determinant in (3), (4) is given through the matrix, which is more than the print says. Nothing of the printed theorems is missing. -/
def UNIT_PRINTPHASE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    -- (1) Theorem 4.11 for every `m ≥ 1`
    (∀ m : ℕ, 1 ≤ m → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ C D : Set (ℤ × B), VIII11M.IsCl χ st m C → VIII11M.IsCl χ st m D → VIII11M.Ml1 χ m C D → ∀ G : ℤ × B → ℤ × B → ℝ, VIII11M.IsG χ m C D G →
      ∀ x z : B → ℤ × B, VIII11M.Enu χ st m C x → VIII11M.Enu χ st m D z → ∀ θ τ : ℝ, 0 < θ → 0 < θ + τ → ((χ.order : ℝ) + 1) * θ + τ < Real.pi →
        (VIII11M.Gm χ st m G x z).det ≠ 0 ∧
        (Matrix.of fun i j => Real.sin (θ * ((VIII11M.Eab χ st m (x i) (z j) : ℤ) : ℝ) + τ) * VIII11M.Gm χ st m G x z i j).det ≠ 0 ∧
        SignType.sign (Matrix.of fun i j => Real.sin (θ * ((VIII11M.Eab χ st m (x i) (z j) : ℤ) : ℝ) + τ) * VIII11M.Gm χ st m G x z i j).det = SignType.sign (VIII11M.Gm χ st m G x z).det) ∧
    -- (2) Theorem 4.11 for two clusters
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → (∃! G : Matrix B B ℝ, IsWindow χ a a' G) ∧ ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      G.det ≠ 0 ∧ ∀ θ τ : ℝ, 0 < θ → 0 < θ + τ → ((χ.order : ℝ) + 1) * θ + τ < Real.pi →
        (PHASELAW.phM χ a a' G θ τ).det ≠ 0 ∧ SignType.sign (PHASELAW.phM χ a a' G θ τ).det = SignType.sign G.det) ∧
    -- (3) the side `θ + τ = 0`
    (∃ (a : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ IsWindow χ a a G ∧
      (∀ θ τ : ℝ, PHASELAW.phM χ a a G θ τ = Real.sin (θ + τ) • (1 : Matrix B B ℝ)) ∧ ∀ θ τ : ℝ, θ + τ = 0 → (PHASELAW.phM χ a a G θ τ).det = 0) ∧
    -- (4) the side `(h + 1) θ + τ = π`
    (∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
      (∀ θ τ : ℝ, PHASELAW.phM χ a a' G θ τ = -Real.sin (((χ.order : ℝ) + 1) * θ + τ) • (1 : Matrix B B ℝ)) ∧
      ∀ θ τ : ℝ, ((χ.order : ℝ) + 1) * θ + τ = Real.pi → (PHASELAW.phM χ a a' G θ τ).det = 0) ∧
    -- (5) Theorem A
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G → G.det ≠ 0 ∧ ∀ θ : ℝ, 0 < θ → θ < Real.pi / ((χ.order : ℝ) + 1) →
      (Matrix.of fun i j => Real.sin (θ * (FANCHAR.Eab χ a a' i j : ℝ)) * G i j).det ≠ 0 ∧
      SignType.sign (Matrix.of fun i j => Real.sin (θ * (FANCHAR.Eab χ a a' i j : ℝ)) * G i j).det = SignType.sign G.det) ∧
    ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
      (Matrix.of fun i j => Real.sin (Real.pi / ((χ.order : ℝ) + 1) * (FANCHAR.Eab χ a a' i j : ℝ)) * G i j).det = 0

/-- Theorem 4.11 and Theorem A, by the printed proofs. The hand proof and the fidelity statement are at the definition. -/
theorem unitProof_PRINTPHASE : UNIT_PRINTPHASE := by
  intro B W _ _ M _ _ cs hM χ
  have hpi := Real.pi_pos
  have o2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have o2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast o2
  have hz : ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (θ : ℝ), (Matrix.of fun i j => Real.sin (θ * (FANCHAR.Eab χ a a' i j : ℝ)) * G i j) = PHASELAW.phM χ a a' G θ 0 := fun a a' G θ => by
    ext i j; unfold PHASELAW.phM; rw [Matrix.of_apply, Matrix.of_apply, add_zero]
  have ang : ∀ θ : ℝ, θ < Real.pi / ((χ.order : ℝ) + 1) → ((χ.order : ℝ) + 1) * θ + 0 < Real.pi := fun θ h => by
    rw [lt_div_iff₀ (by linarith)] at h; linarith
  have g0 : ∀ (a a' : B → B →₀ ℝ) (ha : Lists χ a) (ha' : Lists χ a') (G : Matrix B B ℝ), IsWindow χ a a' G → G.det ≠ 0 := fun a a' ha ha' G hG =>
    (one cs χ hM ha ha' hG (θ := Real.pi / (2 * ((χ.order : ℝ) + 1))) (τ := 0) (by positivity) (by positivity) (ang _ (by
      rw [div_lt_div_iff_of_pos_left hpi (by positivity) (by positivity)]; linarith))).1
  refine ⟨fun m hm st hst' C D cC cD h1 G hG x z hx hz' θ τ t0 t1 t2 => ?_, fun a a' ha ha' => ⟨(by obtain ⟨G, -, hG, hu⟩ := PRINTONE.pair_ex cs χ hM ha ha'; exact ⟨G, hG, hu⟩), fun G hG =>
    ⟨g0 a a' ha ha' G hG, fun θ τ t0 t1 t2 => (one cs χ hM ha ha' hG t0 t1 t2).2⟩⟩, side_low cs χ hM, ?_, fun a a' ha ha' G hG => ⟨g0 a a' ha ha' G hG, fun θ t0 t1 => ?_⟩, ?_⟩
  · obtain ⟨ω, hω⟩ : ∃ ω, IsFundamentalWeights M ω := F9.Glue.exists_isFundamentalWeights cs
    obtain rfl := MLWEAK.om_uniq cs hω
    have hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [MLWEAK.lon_Fw hM χ]; exact hst'
    obtain ⟨θ', κ, L⟩ := lk1_all cs χ hM hst hm hst' cC cD h1 hω
    have r := core cs χ hM hω hst hm L hG hx hz' t0 t1 t2
    exact ⟨right_ne_zero_of_mul r.ne', sg_of r⟩
  · obtain ⟨a, a', G, h1, h2, h3, h4, h5⟩ := side_high cs χ hM
    exact ⟨a, a', G, h1, h2, h3, h4, h5⟩
  · rw [hz]; exact (one cs χ hM ha ha' hG t0 (by linarith) (ang θ t1)).2
  · obtain ⟨a, a', G, h1, h2, h3, h4, h5⟩ := side_high cs χ hM
    exact ⟨a, a', G, h1, h2, h3, by rw [hz]; exact h5 _ _ (by field_simp; ring)⟩

end PRINTPHASE
