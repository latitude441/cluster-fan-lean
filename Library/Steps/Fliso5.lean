/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fliso2
public import Library.Steps.Fliso3
public import Library.Steps.Viii10b
public import Library.Steps.Cldisc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Topology Filter
namespace FLISO5
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame HP_open)
open FANCHAR (Lists mem_ap)
open FLISO2 (OO OO_list OO_cover FP fp IsFlat act rot RP TubeLaw IsBelt IsP flat_uniq flat_mono flat_ext flat_rot flat_mat pl_flat RP_open RP_convex HP_I HP_I' act_act act_place rot_place rot_add rot_zero fp_surj act_fp)

section Rot
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {F F' : (B → ℂ) → FP cs} {N : Set (B → ℂ)} {w : B → ℂ}

/-- a map that is near each point equal to a flat map is flat -/
theorem flat_loc (hN : IsOpen N) (h : ∀ w ∈ N, ∃ (N' : Set (B → ℂ)) (F' : (B → ℂ) → FP cs), IsOpen N' ∧ w ∈ N' ∧ IsFlat cs χ F' N' ∧ ∀ v ∈ N', F v = F' v) : IsFlat cs χ F N := fun w hw => by
  obtain ⟨N', F', h1, h2, h3, h4⟩ := h w hw
  obtain ⟨h5, h6, h7⟩ := h3 w h2
  rw [h4 w h2]
  refine ⟨h5, h6, fun x f hx U hU => ?_⟩
  have h8 := h7 x f hx U hU
  rw [h1.nhdsWithin_eq h2] at h8
  rw [hN.nhdsWithin_eq hw]
  filter_upwards [h8, h1.mem_nhds h2] with v h9 h10
  rw [h4 v h10]; exact h9

theorem exp_cancel (θ : ℂ) (w : B → ℂ) : Complex.exp θ • Complex.exp (-θ) • w = w := by rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
theorem exp_cancel' (θ : ℂ) (w : B → ℂ) : Complex.exp (-θ) • Complex.exp θ • w = w := by rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

theorem exp_open (θ : ℂ) : IsOpen {w : B → ℂ | Complex.exp θ • w ∈ RP B} := RP_open.preimage (continuous_const_smul _)

/-- homogeneity of a flat map on the tube -/
theorem rot_tube (hM : IsIrreducible M) (hF : IsFlat cs χ F (RP B)) (hw : w ∈ RP B) {θ : ℝ} (hθ : |θ| < Real.pi) (h1 : Complex.exp ((θ : ℂ) * Complex.I) • w ∈ RP B) :
    F (Complex.exp ((θ : ℂ) * Complex.I) • w) = rot χ θ (F w) := by
  let N : Set (B → ℂ) := RP B ∩ {v | Complex.exp (-((θ : ℂ) * Complex.I)) • v ∈ RP B}
  have hN : IsOpen N := RP_open.inter (exp_open _)
  have hq : IsFlat cs χ (fun v => rot χ (Real.pi / 2) (F (-Complex.I • v))) (HP B) := flat_mono (FLISO2.flat_quarter hF) fun v hv => (HP_I' v).2 hv
  have hΓ := (pl_flat hM HP_open hq).2
  have e1 : ∀ u : B → ℂ, -Complex.I • Complex.I • u = u := fun u => by rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hp : ∀ v ∈ N, (F v).place = (rot χ θ (F (Complex.exp (-((θ : ℂ) * Complex.I)) • v))).place := fun v hv => by
    have h2 := hΓ.rot hM (w := Complex.I • Complex.exp (-((θ : ℂ) * Complex.I)) • v) ((HP_I _).2 hv.2) hθ (by rw [smul_comm _ Complex.I, exp_cancel]; exact (HP_I _).2 hv.1)
    rw [smul_comm _ Complex.I (Complex.exp (-((θ : ℂ) * Complex.I)) • v), exp_cancel, e1, e1, rot_place, rot_place] at h2
    rw [rot_place, ← tn_neg (cs := cs) (χ := χ) (Real.pi / 2) (F v).place, h2, ← tn_add, ← tn_add]
    congr 1; ring
  have h3 := flat_ext hM hN (flat_mono hF Set.inter_subset_left) (flat_mono (flat_rot θ hF) Set.inter_subset_right) hp (x := Complex.exp ((θ : ℂ) * Complex.I) • w) ⟨h1, by
    show Complex.exp (-((θ : ℂ) * Complex.I)) • Complex.exp ((θ : ℂ) * Complex.I) • w ∈ RP B
    rw [exp_cancel']; exact hw⟩
  refine h3.trans ?_
  show rot χ θ (F (Complex.exp (-((θ : ℂ) * Complex.I)) • Complex.exp ((θ : ℂ) * Complex.I) • w)) = _
  rw [exp_cancel']

/-- the union `R_C` of the sets `e^(ir) ℂ^C_→`, `|r| < π/2` -/
def Rt (B : Type) : Set (B → ℂ) := {w | ∃ r : ℝ, |r| < Real.pi / 2 ∧ Complex.exp (-((r : ℂ) * Complex.I)) • w ∈ RP B}

/-- the map `Ĝ_C(w) = rot_r G_C(e^(-ir) w)` -/
noncomputable def Hat (χ : Bicolouring cs) (F : (B → ℂ) → FP cs) (w : B → ℂ) : FP cs :=
  open Classical in if h : ∃ r : ℝ, |r| < Real.pi / 2 ∧ Complex.exp (-((r : ℂ) * Complex.I)) • w ∈ RP B then rot χ h.choose (F (Complex.exp (-((h.choose : ℂ) * Complex.I)) • w)) else F w

theorem hat_eq (hM : IsIrreducible M) (hF : IsFlat cs χ F (RP B)) {r : ℝ} (hr : |r| < Real.pi / 2) (h : Complex.exp (-((r : ℂ) * Complex.I)) • w ∈ RP B) : Hat χ F w = rot χ r (F (Complex.exp (-((r : ℂ) * Complex.I)) • w)) := by
  have hex : ∃ r : ℝ, |r| < Real.pi / 2 ∧ Complex.exp (-((r : ℂ) * Complex.I)) • w ∈ RP B := ⟨r, hr, h⟩
  have e : Hat χ F w = rot χ hex.choose (F (Complex.exp (-((hex.choose : ℂ) * Complex.I)) • w)) := dite_eq_left hex
  rw [e]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  generalize hex.choose = r₀ at h1 h2
  have h3 : Complex.exp ((((r₀ - r : ℝ)) : ℂ) * Complex.I) • Complex.exp (-((r₀ : ℂ) * Complex.I)) • w = Complex.exp (-((r : ℂ) * Complex.I)) • w := by
    rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have h4 := rot_tube hM hF h2 (θ := r₀ - r) (by rw [abs_lt] at *; constructor <;> linarith [h1.1, h1.2, hr.1, hr.2]) (by rw [h3]; exact h)
  rw [h3] at h4
  rw [h4, ← rot_add]; congr 1; ring

theorem hat_RP (hM : IsIrreducible M) (hF : IsFlat cs χ F (RP B)) (h : w ∈ RP B) : Hat χ F w = F w := by
  have e : Complex.exp (-(((0 : ℝ) : ℂ) * Complex.I)) • w = w := by simp
  rw [hat_eq hM hF (r := 0) (by rw [abs_zero]; exact Real.pi_div_two_pos) (by rw [e]; exact h), e, rot_zero]

theorem Rt_open : IsOpen (Rt B) := by
  have : Rt B = ⋃ r : {r : ℝ // |r| < Real.pi / 2}, {w | Complex.exp (-((r.1 : ℂ) * Complex.I)) • w ∈ RP B} := by
    ext w; simp [Rt]
  rw [this]; exact isOpen_iUnion fun r => exp_open _

theorem hat_flat (hM : IsIrreducible M) (hF : IsFlat cs χ F (RP B)) : IsFlat cs χ (Hat χ F) (Rt B) := flat_loc Rt_open fun w ⟨r, h1, h2⟩ =>
  ⟨_, _, exp_open _, h2, flat_rot r hF, fun _ hv => hat_eq hM hF h1 hv⟩

/-- the points of the two half walls are in `R_C` -/
theorem wall_Rt {x : B} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : (w x).re = 0) (h1 : 0 < σ * (w x).im) (h2 : ∀ e, e ≠ x → 0 < (w e).re) : w ∈ Rt B := by
  have e : ∀ (r : ℝ) (i : B), ((Complex.exp (-((r : ℂ) * Complex.I)) • w) i).re = Real.cos r * (w i).re + Real.sin r * (w i).im := fun r i => by
    rw [Pi.smul_apply, smul_eq_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp
    rfl
  have h3 : ∀ i, ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < Real.cos (σ * r) * (w i).re + Real.sin (σ * r) * (w i).im := fun i => by
    by_cases hi : i = x
    · subst hi
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with r hr
      have h4 := Real.sin_pos_of_mem_Ioo hr
      rw [h0, mul_zero, zero_add]
      rcases hσ with h | h
      · rw [h, one_mul] at h1 ⊢; exact mul_pos h4 h1
      · rw [h] at h1 ⊢; rw [neg_one_mul, Real.sin_neg]; nlinarith
    · have h4 : Continuous fun r : ℝ => Real.cos (σ * r) * (w i).re + Real.sin (σ * r) * (w i).im := by fun_prop
      have h5 := h4.tendsto 0
      simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h5
      exact (h5.eventually (lt_mem_nhds (h2 i hi))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, h4, h5⟩ := ((eventually_all.2 h3).and (Ioo_mem_nhdsGT Real.pi_div_two_pos)).exists
  refine ⟨σ * r, ?_, fun i => by rw [e]; exact h4 i⟩
  rw [abs_mul, show |σ| = 1 by rcases hσ with h | h <;> rw [h] <;> simp, one_mul, abs_of_pos h5.1]; exact h5.2
end Rot

section Mat
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {C C' d : B → B →₀ ℝ} {x : B}

/-- the matrix of a flip -/
theorem rm_flip (hM : IsIrreducible M) (hf : IsFlipAt χ C C' x) (w : B → ℂ) (i : B) : rm (Gm cs χ C' C) w i = if i = x then -w x else w i + (Gm cs χ C' C i x : ℂ) * w x := REDUCE.Gm_vec cs χ hM (flip_symm cs χ hf) w i

theorem flip_sq (hM : IsIrreducible M) (hf : IsFlipAt χ C C' x) : Gm cs χ C' C * Gm cs χ C' C = 1 := by
  refine CLMAXI.mat_ext (r := fun _ => 1) (Eventually.of_forall fun u => ?_)
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have hf' := flip_symm cs χ hf
  funext i
  rw [FLISO3.flipr hM hf', FLISO3.flipr hM hf', FLISO3.flipr hM hf', ite_eq_left rfl]
  split_ifs with hi
  · rw [hi, neg_neg]
  · ring

theorem flip_inv (hM : IsIrreducible M) (hf : IsFlipAt χ C C' x) : (Gm cs χ C' C)⁻¹ = Gm cs χ C' C := Matrix.inv_eq_right_inv (flip_sq hM hf)

/-- the row at `x` of `G^(C O_t)` for `x ∈ O_t` -/
theorem row_pos (hM : IsIrreducible M) (hC : Lists χ C) (hd : Lists χ d) {j : B} (hj : d j = C x) {v : B → ℝ} (hv : ∀ i, 0 < v i) : 0 < (Gm cs χ C d).mulVec v x := by
  have h1 := Gm_sh (cs := cs) hM hd hC
  rcases row_const hM (RR_list hM hd) hC x with h | h
  · rw [h1, Matrix.neg_mulVec, Pi.neg_apply]; linarith [h v hv]
  · exfalso
    have h2 : ∀ v : B → ℝ, (∀ i, 0 < v i) → (Gm cs χ C d).mulVec v x < 0 := fun v hv => by rw [h1, Matrix.neg_mulVec, Pi.neg_apply]; linarith [h v hv]
    have h3 := h2 (fun _ => 1) fun _ => one_pos
    set a := (Gm cs χ C d).mulVec (fun _ => 1) x with ha
    have h4 : (Gm cs χ C d).mulVec (Pi.single j 1) x = 1 := by
      rw [Matrix.mulVec_single_one]
      show col cs χ C (d j) x = 1
      rw [hj, col_self cs χ hM hC, ite_eq_left rfl]
    have h5 : 0 < -1 / (2 * a) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
    have h6 := h2 (Pi.single j 1 + (-1 / (2 * a)) • fun _ => 1) fun i => by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      have : 0 ≤ (Pi.single j 1 : B → ℝ) i := by rw [Pi.single_apply]; split_ifs <;> norm_num
      linarith
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, h4, ← ha, smul_eq_mul] at h6
    have h7 : -1 / (2 * a) * a = -1 / 2 := by have := h3.ne; field_simp
    rw [h7] at h6; norm_num at h6

/-- `G^(C'D) = G^(C'C) G^(CD)` if `x ∈ D` -/
theorem mat_flip (hM : IsIrreducible M) (hf : IsFlipAt χ C C' x) (hd : Lists χ d) {j : B} (hj : d j = C x) : Gm cs χ C' d = Gm cs χ C' C * Gm cs χ C d := by
  refine CLMAXI.mat_ext (r := fun _ => 1) ?_
  filter_upwards [(eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds one_pos) : ∀ᶠ r : B → ℝ in 𝓝 fun _ => 1, ∀ i, 0 < r i)] with u hu
  obtain ⟨φ, h1, h2⟩ := pt_cone cs χ hM hd fun i => (hu i).le
  have h3 := q_on (a := C) hM hd h1
  have h4 := q_on (a := C') hM hd h1
  rw [h2] at h3 h4
  have h5 := (FLISO3.trop_mut hM hf φ).1
  have h6 := ONECLUSTER.flip_neg cs χ hM (flip_symm cs χ hf) φ.2 (by rw [h5, h3]; linarith [row_pos hM hf.1 hd hj hu])
  rw [← Matrix.mulVec_mulVec, ← h3, h6, Matrix.mulVec_mulVec, flip_sq hM hf, Matrix.one_mulVec, h4]
end Mat

section Walls
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {C C' : B → B →₀ ℝ} {x : B} {F F' : (B → ℂ) → FP cs} {𝓑 : ℤ → (B → ℂ) → FP cs}

theorem act_id (m : FP cs) : act (fun v => v) m = m := by obtain ⟨y, f, rfl⟩ := fp_surj m; rfl

/-- the half wall `H` -/
def Hw (x : B) : Set (B → ℂ) := {w | (w x).re = 0 ∧ 0 < (w x).im ∧ ∀ e, e ≠ x → 0 < (w e).re}

theorem Hw_convex (x : B) : Convex ℝ (Hw x) := fun w hw v hv a b ha hb hab => by
  have e : ∀ i, ((a • w + b • v) i).re = a * (w i).re + b * (v i).re := fun i => by simp
  have e' : ∀ i, ((a • w + b • v) i).im = a * (w i).im + b * (v i).im := fun i => by simp
  have key : ∀ {s t : ℝ}, 0 < s → 0 < t → 0 < a * s + b * t := fun {s t} hs ht => by
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · have := mul_pos h hs; have := mul_nonneg hb ht.le; linarith
  exact ⟨by rw [e, hw.1, hv.1]; ring, by rw [e']; exact key hw.2.1 hv.2.1, fun i hi => by rw [e]; exact key (hw.2.2 i hi) (hv.2.2 i hi)⟩

/-- the wall with positive imaginary part -/
theorem half (hM : IsIrreducible M) (hf : IsFlipAt χ C C' x) (hb : ∀ t, IsFlat cs χ (𝓑 t) (HP B)) (hF : IsFlat cs χ F (RP B)) (hL : TubeLaw χ 𝓑 C F) (hF' : IsFlat cs χ F' (RP B)) (hL' : TubeLaw χ 𝓑 C' F') :
    ∃ (N : Set (B → ℂ)) (𝓕 : (B → ℂ) → FP cs), IsOpen N ∧ {w | (w x).re = 0 ∧ 0 < (w x).im ∧ ∀ e, e ≠ x → 0 < (w e).re} ⊆ N ∧ IsFlat cs χ 𝓕 N ∧
      (∀ w ∈ N, 0 < (w x).re → w ∈ RP B ∧ 𝓕 w = F w) ∧
      ∀ w ∈ N, (w x).re < 0 → rm (Gm cs χ C' C) w ∈ RP B ∧ 𝓕 w = act (rm (Gm cs χ C' C)⁻¹) (F' (rm (Gm cs χ C' C) w)) := by
  have rfl' := rm_flip (cs := cs) hM hf
  have hAA := flip_sq (cs := cs) hM hf
  have hI := flip_inv (cs := cs) hM hf
  have hre : ∀ (w : B → ℂ) i, (rm (Gm cs χ C' C) w i).re = if i = x then -(w x).re else (w i).re + Gm cs χ C' C i x * (w x).re := fun w i => by
    rw [rfl']; split_ifs
    · rfl
    · rw [Complex.add_re, Complex.re_ofReal_mul]
  have him : ∀ (w : B → ℂ), (rm (Gm cs χ C' C) w x).im = -(w x).im := fun w => by rw [rfl', ite_eq_left rfl]; rfl
  have h1 : (Gm cs χ C' C)⁻¹ * Gm cs χ C' C = 1 := by rw [hI, hAA]
  have h2 : Gm cs χ C' C * (Gm cs χ C' C)⁻¹ = 1 := by rw [hI, hAA]
  set A := Gm cs χ C' C with hA
  -- the two flat maps
  have k1 := hat_flat hM hF
  have k2 := flat_mat (hat_flat hM hF') h1 h2
  let N₀ : Set (B → ℂ) := {w | w ∈ Rt B ∧ rm A w ∈ Rt B ∧ ∀ e, e ≠ x → 0 < (w e).re ∧ 0 < (rm A w e).re}
  have o0 : IsOpen N₀ := by
    have : N₀ = Rt B ∩ (rm A ⁻¹' Rt B ∩ ⋂ e : {e // e ≠ x}, {w | 0 < (w e.1).re} ∩ {w | 0 < (rm A w e.1).re}) := by
      exact Set.ext fun w => ⟨fun h => ⟨h.1, h.2.1, Set.mem_iInter.2 fun e => h.2.2 e.1 e.2⟩, fun h => ⟨h.1, h.2.1, fun e he => Set.mem_iInter.1 h.2.2 ⟨e, he⟩⟩⟩
    rw [this]
    refine Rt_open.inter ((Rt_open.preimage (rm_cont A)).inter (isOpen_iInter_of_finite fun e => (isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)))
    · exact Complex.continuous_re.comp (continuous_apply _)
    · exact Complex.continuous_re.comp ((continuous_apply _).comp (rm_cont A))
  have hH : Hw x ⊆ N₀ := fun w hw => by
    have h3 : ∀ e, e ≠ x → 0 < (rm A w e).re := fun e he => by rw [hre, ite_eq_right he, hw.1, mul_zero, add_zero]; exact hw.2.2 e he
    exact ⟨wall_Rt (σ := 1) (Or.inl rfl) hw.1 (by rw [one_mul]; exact hw.2.1) hw.2.2,
      wall_Rt (σ := -1) (Or.inr rfl) (by rw [hre, ite_eq_left rfl, hw.1, neg_zero]) (by rw [him]; linarith [hw.2.1]) h3, fun e he => ⟨hw.2.2 e he, h3 e he⟩⟩
  -- the time of the belt
  obtain ⟨t, -, -, j, hj⟩ := OO_cover (cs := cs) (χ := χ) hM 0 (lab hf.1 x)
  have hj' : OO χ t j = C x := hj
  have hO := OO_list (cs := cs) (χ := χ) hM t
  have hmat := mat_flip hM hf hO hj'
  rw [← hA] at hmat
  have g1 := Gm_r (cs := cs) hM hf.1 hO
  have g2 := Gm_l (cs := cs) hM hf.1 hO
  have hpos := row_pos (cs := cs) hM hf.1 hO hj' (v := fun _ => 1) fun _ => one_pos
  have hlaw := hL t
  have hlaw' := hL' t
  rw [hmat] at hlaw'
  set T := Gm cs χ C (OO χ t) with hT
  have k3 := flat_mat (hb t) g1 g2
  let w₀ : B → ℂ := cx (fun i => if i = x then 0 else 1) (T.mulVec fun _ => 1)
  have w0H : w₀ ∈ Hw x := by
    refine ⟨by rw [cx_re, ite_eq_left rfl], by rw [cx_im]; exact hpos, fun e he => by rw [cx_re, ite_eq_right he]; exact one_pos⟩
  have w0Y : rm T⁻¹ w₀ ∈ HP B := by
    show rm T⁻¹ (cx _ _) ∈ HP B
    rw [rm_cx, Matrix.mulVec_mulVec, g2, Matrix.one_mulVec]
    intro i; rw [cx_im]; exact one_pos
  have oY : IsOpen {w | rm T⁻¹ w ∈ HP B} := HP_open.preimage (rm_cont _)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (o0.inter oY) w₀ ⟨hH w0H, w0Y⟩
  have hnorm : ∀ s : ℝ, |s| < δ → w₀ + (Pi.single x (s : ℂ) : B → ℂ) ∈ Metric.ball w₀ δ := fun s hs => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Complex.norm_real]; exact hs
  have hw0 : w₀ ∈ Metric.ball w₀ δ := Metric.mem_ball_self hδ
  have hx0 : ∀ s : ℝ, ((w₀ + (Pi.single x (s : ℂ) : B → ℂ)) x).re = s := fun s => by rw [Pi.add_apply, Pi.single_eq_same, Complex.add_re, w0H.1, zero_add]; rfl
  -- the two maps are equal at `w₀`
  have e1 : Hat χ F w₀ = act (rm T) (𝓑 t (rm T⁻¹ w₀)) := by
    have m1 := hnorm (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
    have m2 := hball m1
    have m3 : w₀ + (Pi.single x ((δ / 2 : ℝ) : ℂ) : B → ℂ) ∈ RP B := fun i => by
      by_cases hi : i = x
      · rw [hi, hx0]; exact half_pos hδ
      · exact (m2.1.2.2 i hi).1
    refine flat_uniq hM Metric.isOpen_ball (convex_ball _ _).isPreconnected (flat_mono k1 fun v hv => (hball hv).1.1) (flat_mono k3 fun v hv => (hball hv).2) m1 ?_ hw0
    rw [hat_RP hM hF m3]; exact hlaw _ m3 m2.2
  have e2 : act (rm A⁻¹) (Hat χ F' (rm A w₀)) = act (rm T) (𝓑 t (rm T⁻¹ w₀)) := by
    have m1 := hnorm (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    have m2 := hball m1
    set w₂ := w₀ + (Pi.single x ((-(δ / 2) : ℝ) : ℂ) : B → ℂ) with hw2
    have m3 : rm A w₂ ∈ RP B := fun i => by
      by_cases hi : i = x
      · rw [hi, hre, ite_eq_left rfl, hx0, neg_neg]; exact half_pos hδ
      · exact (m2.1.2.2 i hi).2
    have m4 : rm (A * T)⁻¹ (rm A w₂) = rm T⁻¹ w₂ := by rw [← rm_mul, Matrix.mul_inv_rev, Matrix.mul_assoc, h1, Matrix.mul_one]
    refine flat_uniq hM Metric.isOpen_ball (convex_ball _ _).isPreconnected (flat_mono k2 fun v hv => (hball hv).1.2.1) (flat_mono k3 fun v hv => (hball hv).2) m1 ?_ hw0
    show act (rm A⁻¹) (Hat χ F' (rm A w₂)) = act (rm T) (𝓑 t (rm T⁻¹ w₂))
    rw [hat_RP hM hF' m3, hlaw' _ m3 (by rw [m4]; exact m2.2), m4, act_act]
    congr 1; funext v; rw [rm_mul, ← rm_mul A⁻¹, h1, rm_one]
  -- the component of the half wall
  let N := connectedComponentIn N₀ w₀
  have hN : N ⊆ N₀ := connectedComponentIn_subset _ _
  have oN : IsOpen N := o0.connectedComponentIn
  have E : Set.EqOn (Hat χ F) (fun w => act (rm A⁻¹) (Hat χ F' (rm A w))) N :=
    flat_uniq hM oN isPreconnected_connectedComponentIn (flat_mono k1 fun v hv => (hN hv).1) (flat_mono k2 fun v hv => (hN hv).2.1) (mem_connectedComponentIn (hH w0H)) (e1.trans e2.symm)
  refine ⟨N, Hat χ F, oN, (Hw_convex x).isPreconnected.subset_connectedComponentIn w0H hH, flat_mono k1 fun v hv => (hN hv).1, fun w hw h => ?_, fun w hw h => ?_⟩
  · have m3 : w ∈ RP B := fun i => by
      by_cases hi : i = x
      · rw [hi]; exact h
      · exact ((hN hw).2.2 i hi).1
    exact ⟨m3, hat_RP hM hF m3⟩
  · have m3 : rm A w ∈ RP B := fun i => by
      by_cases hi : i = x
      · rw [hi, hre, ite_eq_left rfl]; linarith
      · exact ((hN hw).2.2 i hi).2
    refine ⟨m3, (E hw).trans ?_⟩
    show act (rm A⁻¹) (Hat χ F' (rm A w)) = _
    rw [hat_RP hM hF' m3]

/-- the wall with negative imaginary part -/
theorem half' (hM : IsIrreducible M) (hf : IsFlipAt χ C C' x) (hb : ∀ t, IsFlat cs χ (𝓑 t) (HP B)) (hF : IsFlat cs χ F (RP B)) (hL : TubeLaw χ 𝓑 C F) (hF' : IsFlat cs χ F' (RP B)) (hL' : TubeLaw χ 𝓑 C' F') :
    ∃ (N : Set (B → ℂ)) (𝓕 : (B → ℂ) → FP cs), IsOpen N ∧ {w | (w x).re = 0 ∧ (w x).im < 0 ∧ ∀ e, e ≠ x → 0 < (w e).re} ⊆ N ∧ IsFlat cs χ 𝓕 N ∧
      (∀ w ∈ N, 0 < (w x).re → w ∈ RP B ∧ 𝓕 w = F w) ∧
      ∀ w ∈ N, (w x).re < 0 → rm (Gm cs χ C C')⁻¹ w ∈ RP B ∧ 𝓕 w = act (rm (Gm cs χ C C')) (F' (rm (Gm cs χ C C')⁻¹ w)) := by
  have hf' := flip_symm cs χ hf
  obtain ⟨N', 𝓕', h1, h2, h3, h4, h5⟩ := half hM hf' hb hF' hL' hF hL
  have r1 := rm_flip (cs := cs) hM hf'
  have hAA := flip_sq (cs := cs) hM hf'
  have hI := flip_inv (cs := cs) hM hf'
  have g1 : Gm cs χ C C' * (Gm cs χ C C')⁻¹ = 1 := by rw [hI, hAA]
  have g2 : (Gm cs χ C C')⁻¹ * Gm cs χ C C' = 1 := by rw [hI, hAA]
  have hx : ∀ w : B → ℂ, rm (Gm cs χ C C')⁻¹ w x = -w x := fun w => by rw [hI, r1, ite_eq_left rfl]
  have hc : ∀ w : B → ℂ, rm (Gm cs χ C C') (rm (Gm cs χ C C')⁻¹ w) = w := fun w => by rw [← rm_mul, g1, rm_one]
  refine ⟨{w | rm (Gm cs χ C C')⁻¹ w ∈ N'}, fun w => act (rm (Gm cs χ C C')) (𝓕' (rm (Gm cs χ C C')⁻¹ w)), h1.preimage (rm_cont _), fun w hw => h2 ⟨by rw [hx, Complex.neg_re, hw.1, neg_zero], by rw [hx, Complex.neg_im]; linarith [hw.2.1], fun e he => ?_⟩,
    flat_mat h3 g1 g2, fun w hw h => ?_, fun w hw h => ?_⟩
  · rw [hI, r1, ite_eq_right he, Complex.add_re, Complex.re_ofReal_mul, hw.1, mul_zero, add_zero]; exact hw.2.2 e he
  · obtain ⟨h6, h7⟩ := h5 _ hw (by rw [hx, Complex.neg_re]; linarith)
    rw [hc] at h6 h7
    refine ⟨h6, ?_⟩
    show act _ (𝓕' _) = _
    rw [h7, act_act]
    have : (fun v => rm (Gm cs χ C C') (rm (Gm cs χ C C')⁻¹ v)) = fun v => v := funext hc
    rw [this, act_id]
  · obtain ⟨h6, h7⟩ := h4 _ hw (by rw [hx, Complex.neg_re]; linarith)
    exact ⟨h6, by show act _ (𝓕' _) = _; rw [h7]⟩

/-- the printed matrices, with the printed numbers `m_e`, `m'_e` of the two exchange equations -/
theorem mats (hM : IsIrreducible M) (hf : IsFlipAt χ C C' x) {p q : ℤ} (hl : VIII10B.IsLifts χ C C' x p q) {m m' : B → ℝ} (h : VIII10B.IsExch χ C C' x p q m m') (w : B → ℂ) (i : B) :
    rm (Gm cs χ C' C) w i = (if i = x then -w x else w i + (m' i : ℂ) * w x) ∧ rm (Gm cs χ C C')⁻¹ w i = if i = x then -w x else w i + (m i : ℂ) * w x := by
  rw [flip_inv hM (flip_symm cs χ hf), rm_flip hM hf, rm_flip hM (flip_symm cs χ hf)]
  by_cases hi : i = x
  · constructor <;> simp [hi]
  · have := VIII10B.exch_val cs χ hM hf hl h i hi
    rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, FLISO3.Gm_pos hM hf hi, FLISO3.Gm_neg hM hf hi, this.1, this.2]
    exact ⟨rfl, rfl⟩
end Walls
end FLISO5
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Topology Filter
namespace FLISO5
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame HP_open)
open FANCHAR (Lists mem_ap)
open FLISO2 (OO OO_list OO_cover FP fp IsFlat act rot RP TubeLaw IsBelt IsP flat_uniq flat_mono flat_ext flat_rot flat_mat pl_flat RP_open RP_convex HP_I HP_I' act_act act_place rot_place rot_add rot_zero fp_surj act_fp)

section Fam
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {C C' : B → B →₀ ℝ} {x : B} {𝓑 : ℤ → (B → ℂ) → FP cs} {F : (B → B →₀ ℝ) → (B → ℂ) → FP cs}
variable {P p : B → (B → ℂ) → ℂ} {ω : B → B →₀ ℝ} {s : B → ℝ}

/-- the map `G_C` belongs to the cluster, not to the order of its list -/
theorem fam_perm' (hM : IsIrreducible M) (hF : ∀ C, Lists χ C → IsFlat cs χ (F C) (RP B) ∧ TubeLaw χ 𝓑 C (F C)) (hC : Lists χ C) (e : Equiv.Perm B) {z : B → ℂ} (hz : z ∈ RP B) : (F (C ∘ e) (z ∘ e)).place = (F C z).place := by
  have hC' := lists_comp hM hC e
  let T : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := (LinearEquiv.funCongrLeft ℂ ℂ e).symm
  have eT : ∀ w : B → ℂ, T.symm w = w ∘ e := fun w => rfl
  have eT' : ∀ w : B → ℂ, T (w ∘ e) = w := fun w => by rw [← eT, LinearEquiv.apply_symm_apply]
  have h1 := FLISO2.flat_act T (hF _ hC').1
  have hT : T.symm ⁻¹' RP B = RP B := Set.ext fun w => ⟨fun h j => by have := h (e.symm j); rwa [eT, Function.comp_apply, Equiv.apply_symm_apply] at this, fun h j => h (e j)⟩
  rw [hT] at h1
  have h2 : TubeLaw χ 𝓑 C fun w => act T (F (C ∘ e) (T.symm w)) := fun t w hw h => by
    have hO := OO_list (cs := cs) (χ := χ) hM t
    have h3 := rm_perm_l hM hC hO e w
    have h4 := (hF _ hC').2 t (w ∘ e) (fun j => hw (e j)) (by rw [h3]; exact h)
    show act T (F (C ∘ e) (w ∘ e)) = _
    rw [h4, h3, act_act]
    congr 1; funext v
    have h5 : rm (Gm cs χ (C ∘ e) (OO χ t)) v = rm (Gm cs χ C (OO χ t)) v ∘ e := by
      have h6 := rm_perm_l hM hC hO e (rm (Gm cs χ C (OO χ t)) v)
      rw [rm_l hM hC hO] at h6
      rw [← rm_r hM hC' hO (rm (Gm cs χ C (OO χ t)) v ∘ e), h6]
    rw [h5, eT']
  have h3 := FLISO2.tube_uniq hM hC h1 (hF C hC).1 h2 (hF C hC).2 hz
  rw [← h3]; exact (act_place _ _).symm

theorem pO_eq (hPp : ∀ j z, P j z = s j * p j z) : FLISO2.pO χ P = FLISO3.pO χ s p := by
  funext z j
  unfold FLISO2.pO FLISO3.pO
  rw [hPp]
  cases χ.colour j <;> simp

/-- the printed maps are a family of tubes in the sense of Proposition VI.39 -/
theorem fam_tubes (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (hb : IsBelt χ P 𝓑) (hs : ∀ j, 0 < s j) (hPp : ∀ j z, P j z = s j * p j z)
    (hF : ∀ C, Lists χ C → IsFlat cs χ (F C) (RP B) ∧ TubeLaw χ 𝓑 C (F C)) : FLISO3.Tubes cs χ (FLISO3.MR cs χ p) (fun C w => (F C w).place) where
  cont C hC := (pl_flat hM RP_open (hF C hC).1).2.1
  flat C hC z hz := by
    obtain ⟨e, f, h1⟩ := fp_surj (F C z)
    refine ⟨e, f, FLISO3.Fr_TFrame.2 ((pl_flat hM RP_open (hF C hC).1).1 z hz e f h1), fun i => ?_⟩
    have h3 := ((FLISO2.s29 hM h2 hω hP hb).1 C hC).2.2 _ (hF C hC).1 (hF C hC).2 z hz e f h1 i
    rwa [FLISO2.RM_scale hs hPp] at h3
  perm C hC e z hz := fam_perm' hM hF hC e hz
  wall C C' x hf z h1 h3 h4 := by
    obtain ⟨N, 𝓕, k1, k2, k3, k4, k5⟩ := half hM hf (fun t => (hb t).1) (hF C hf.1).1 (hF C hf.1).2 (hF C' hf.2.1).1 (hF C' hf.2.1).2
    have hz : z ∈ N := k2 ⟨h1, h3, h4⟩
    have hc : ContinuousAt (fun w => (𝓕 w).place) z := (pl_flat hM k1 k3).2.at k1 hz
    have hAA := flip_sq (cs := cs) hM hf
    refine ⟨(𝓕 z).place, ?_, ?_⟩
    · refine (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := RP B))).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (k1.mem_nhds hz)] with w h5 h6
      rw [(k4 w h6 (h5 x)).2]
    · show Tendsto _ (𝓝[RP B] (rm (Gm cs χ C' C) z)) _
      have h5 : Tendsto (rm (Gm cs χ C' C)) (𝓝[RP B] (rm (Gm cs χ C' C) z)) (𝓝 z) := by
        have h6 := (rm_cont (Gm cs χ C' C)).tendsto (rm (Gm cs χ C' C) z)
        rw [← rm_mul, hAA, rm_one] at h6
        exact h6.mono_left nhdsWithin_le_nhds
      refine (hc.tendsto.comp h5).congr' ?_
      filter_upwards [self_mem_nhdsWithin, h5.eventually (k1.mem_nhds hz)] with u h6 h7
      have h8 := (k5 _ h7 (by rw [rm_flip hM hf, ite_eq_left rfl, Complex.neg_re]; have := h6 x; linarith)).2
      show (𝓕 (rm (Gm cs χ C' C) u)).place = _
      rw [h8, act_place, ← rm_mul, hAA, rm_one]

/-- the start value -/
theorem fam_start (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (hb : IsBelt χ P 𝓑) (hPp : ∀ j z, P j z = s j * p j z)
    (hF : ∀ C, Lists χ C → IsFlat cs χ (F C) (RP B) ∧ TubeLaw χ 𝓑 C (F C)) : FLISO3.Start cs χ p s (fun w => (F O w).place) := fun y hy ε hε e he => by
  have hO := lists_O cs χ
  have he' : vc cs e.1 = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) • re2c y := by rw [he]; congr 2; push_cast; ring
  have h3 := (FLISO2.s29 hM h2 hω hP hb).2 _ (hF O hO).1 (hF O hO).2 e y ε hy hε.1 hε.2 he'
  have h4 := FLISO2.pO_RP hM hω hP hy hε.1 hε.2 he'
  have h5 := (pl_flat hM RP_open (hF O hO).1).1 _ h4 e _ h3
  rw [pO_eq hPp] at h5
  exact FLISO3.Fr_TFrame.2 h5
end Fam
end FLISO5
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Topology Filter
namespace FLISO5
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame HP_open)
open FANCHAR (Lists mem_ap)
open FLISO2 (FP fp IsFlat flat_mono flat_ext pl_flat of_flat place_fp Tp Tp_open Tp_convex)

section Disc
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the ball of the Euclidean norm -/
def Eb (r₀ : B → ℝ) (δ : ℝ) : Set (B → ℝ) := {r | Real.sqrt (∑ i, (r i - r₀ i) ^ 2) < δ}

theorem Eb_sub (r₀ : B → ℝ) {δ : ℝ} (hδ : 0 < δ) : Eb r₀ δ ⊆ Metric.ball r₀ δ := fun r hr => by
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro i
  rw [Real.dist_eq]
  exact (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => (r i - r₀ i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))).trans_lt hr

theorem cx_Tp {C D : Set (B → ℝ)} {u v : B → ℝ} : cx u v ∈ Tp C D ↔ u ∈ C ∧ v ∈ D := by
  show ((fun i => (cx u v i).re) ∈ C ∧ (fun i => (cx u v i).im) ∈ D) ↔ _
  rw [funext (cx_re u v), funext (cx_im u v)]

/-- `0` is in the convex hull of the cones -/
theorem hull (hB : Nonempty B) {m : ℕ} {Y : ℕ → Set (B → ℝ)} (hY : ∀ i ≤ m, IsOpen (Y i)) (hΛ : ∀ Λ : (B → ℝ) →ₗ[ℝ] ℝ, (∀ i ≤ m, ∀ y ∈ Y i, 0 ≤ Λ y) → Λ = 0) :
    (0 : B → ℝ) ∈ convexHull ℝ (⋃ i ∈ Set.Iic m, Y i) := by
  by_contra h
  have ho : IsOpen (⋃ i ∈ Set.Iic m, Y i) := isOpen_biUnion fun i hi => hY i hi
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open (convex_convexHull ℝ _) ho.convexHull h
  have h1 : ∀ i ≤ m, ∀ y ∈ Y i, 0 < f y := fun i hi y hy => by
    have := hf y (subset_convexHull ℝ _ (Set.mem_biUnion (show i ∈ Set.Iic m from hi) hy))
    rwa [map_zero] at this
  by_cases hne : ∃ i ≤ m, ∃ y, y ∈ Y i
  · obtain ⟨i, hi, y, hy⟩ := hne
    have h2 := LinearMap.congr_fun (hΛ f.toLinearMap fun i hi y hy => (h1 i hi y hy).le) y
    have h3 : f y = 0 := h2
    exact (h1 i hi y hy).ne' h3
  · obtain ⟨i₀⟩ := hB
    have h2 := LinearMap.congr_fun (hΛ (LinearMap.proj i₀) fun i hi y hy => absurd ⟨i, hi, y, hy⟩ hne) fun _ => 1
    exact one_ne_zero (h2 : (1 : ℝ) = 0)

/-- **Proposition VI.33** -/
theorem disc (hM : IsIrreducible M) (P₀ : Set (B → ℝ)) (r₀ : B → ℝ) (m : ℕ) (Y : ℕ → Set (B → ℝ)) (𝓕 : ℕ → (B → ℂ) → FP cs) (hP : IsOpen P₀) (hr : r₀ ∈ P₀)
    (hY : ∀ i ≤ m, IsOpen (Y i) ∧ Convex ℝ (Y i) ∧ (∀ a : ℝ, 0 < a → ∀ y ∈ Y i, a • y ∈ Y i) ∧ IsFlat cs χ (𝓕 i) (Tp P₀ (Y i)))
    (hn : ∀ i < m, (Y i ∩ Y (i + 1)).Nonempty ∧ Set.EqOn (𝓕 i) (𝓕 (i + 1)) (Tp P₀ (Y i ∩ Y (i + 1))))
    (hΛ : ∀ Λ : (B → ℝ) →ₗ[ℝ] ℝ, (∀ i ≤ m, ∀ y ∈ Y i, 0 ≤ Λ y) → Λ = 0) :
    ∃ δ > 0, ∃ δ' > 0, ∃ F, IsFlat cs χ F (Tp (Eb r₀ δ) (Eb 0 δ')) ∧ ∀ i ≤ m, Set.EqOn F (𝓕 i) (Tp (Eb r₀ δ) (Eb 0 δ') ∩ Tp P₀ (Y i)) := by
  have hO : ∀ i ≤ m, IsOpen (Tp P₀ (Y i)) := fun i hi => Tp_open hP (hY i hi).1
  have hpl := fun i (hi : i ≤ m) => pl_flat hM (hO i hi) (hY i hi).2.2.2
  obtain ⟨N, G, h1, h2, h3, h4⟩ := CLDISC.disc_all hM χ r₀ m Y (fun i => Tp P₀ (Y i)) (fun i w => (𝓕 i w).place)
    (fun i hi => ⟨(hY i hi).1, (hY i hi).2.1, hO i hi, (hpl i hi).2, fun y hy => CLPCHAIN.nr_of (p := fun r => r ∈ P₀) (q := fun y => y ∈ Y i) (hP.mem_nhds hr) ((hY i hi).1.mem_nhds hy) fun r y' t h5 h6 h7 => cx_Tp.2 ⟨h5, (hY i hi).2.2.1 t h7 y' h6⟩⟩)
    (fun i hi => by
      obtain ⟨⟨y, hy⟩, h5⟩ := hn i hi
      refine ⟨y, hy, CLPCHAIN.nr_of (p := fun r => r ∈ P₀) (q := fun y => y ∈ Y i ∩ Y (i + 1)) (hP.mem_nhds hr) (((hY i hi.le).1.inter (hY (i + 1) hi).1).mem_nhds hy) fun r y' t h6 h7 h8 => ?_⟩
      exact congrArg FP.place (h5 (cx_Tp.2 ⟨h6, (hY i hi.le).2.2.1 t h8 y' h7.1, (hY (i + 1) hi).2.2.1 t h8 y' h7.2⟩)))
    (hull hM.1 (fun i hi => (hY i hi).1) hΛ)
  obtain ⟨F, h5, h6⟩ := of_flat h1 h3
  have hpF : ∀ w ∈ N, (F w).place = G w := fun w hw => by
    obtain ⟨e, he⟩ := oc_surj cs (G w)
    obtain ⟨g, hg⟩ := h3.2 w hw e he.symm
    rw [h6 w hw e g hg, place_fp, he]
  -- the size of the box
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.isOpen_iff.1 h1 _ h2
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.isOpen_iff.1 hP _ hr
  let δ := min (ρ₁ / 2) ρ₂
  have hδ : 0 < δ := lt_min (half_pos hρ₁) hρ₂
  have hbox : Tp (Metric.ball r₀ δ) (Metric.ball 0 δ) ⊆ N := fun v hv => hb₁ (by
    rw [Metric.mem_ball, dist_pi_lt_iff hρ₁]
    intro i
    have e1 := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hv.1) i
    have e2 := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hv.2) i
    rw [Real.dist_eq] at e1 e2
    rw [Pi.zero_apply, sub_zero] at e2
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, cx_re, cx_im, Pi.zero_apply, sub_zero]
    linarith [min_le_left (ρ₁ / 2) ρ₂])
  have hsub : Tp (Eb r₀ δ) (Eb 0 δ) ⊆ Tp (Metric.ball r₀ δ) (Metric.ball 0 δ) := fun v hv => ⟨Eb_sub _ hδ hv.1, Eb_sub _ hδ hv.2⟩
  refine ⟨δ, hδ, δ, hδ, F, flat_mono h5 (hsub.trans hbox), fun i hi w hw => ?_⟩
  let S : Set (B → ℂ) := Tp (Metric.ball r₀ δ) (Metric.ball 0 δ ∩ Y i)
  have oS : IsOpen S := Tp_open Metric.isOpen_ball (Metric.isOpen_ball.inter (hY i hi).1)
  have cS : Convex ℝ S := Tp_convex (convex_ball _ _) ((convex_ball _ _).inter (hY i hi).2.1)
  have s1 : S ⊆ N := fun v hv => hbox ⟨hv.1, hv.2.1⟩
  have s2 : S ⊆ Tp P₀ (Y i) := fun v hv => ⟨hb₂ (Metric.ball_subset_ball (min_le_right _ _) hv.1), hv.2.2⟩
  have wS : w ∈ S := ⟨(hsub hw.1).1, (hsub hw.1).2, hw.2.2⟩
  have hy : (fun i => (w i).im) ∈ Y i := hw.2.2
  have t1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t • (fun i => (w i).im) ∈ Metric.ball (0 : B → ℝ) δ := by
    have h7 : Continuous fun t : ℝ => t • (fun i => (w i).im) := continuous_id.smul continuous_const
    have h8 := h7.tendsto 0
    rw [zero_smul] at h8
    exact (h8.eventually (Metric.ball_mem_nhds _ hδ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, t2, t3, t4⟩ := ((CLPCHAIN.nr_near (h4 i hi _ hy)).and (t1.and self_mem_nhdsWithin)).exists
  have hE := (h3.mono s1).uniq hM oS cS.isPreconnected ((hpl i hi).2.mono s2) (w₀ := cx r₀ (t • fun i => (w i).im)) (cx_Tp.2 ⟨Metric.mem_ball_self hδ, t3, (hY i hi).2.2.1 t t4 _ hy⟩) t2
  exact flat_ext hM oS (flat_mono h5 s1) (flat_mono (hY i hi).2.2.2 s2) (fun v hv => (hpF v (s1 hv)).trans (hE hv)) wS
end Disc
end FLISO5
end

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Topology Filter
namespace FLISO5
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP)
open FANCHAR (Lists)
open FLISO2 (FP IsFlat act RP TubeLaw IsBelt IsP RM Tp)

section Statements
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- **The walls between two tubes** (Theorem VI.35 and the text after it). `C'` is the flip of the cluster `C` at `x`; `F = 𝒢_C` and `F' = 𝒢_C'` are flat maps on the tubes with the equations of Theorem VI.34. The numbers `m_e`, `m'_e` are those of the two exchange equations of the flip.
Then the two printed matrix formulas hold; there is one flat map near the half wall `Im w_x > 0`, and one near the half wall `Im w_x < 0`, with the printed values on the two sides. -/
def S_walls (cs : CoxeterSystem M W) (χ : Bicolouring cs) (𝓑 : ℤ → (B → ℂ) → FP cs) : Prop :=
  ∀ (C C' : B → B →₀ ℝ) (x : B), IsFlipAt χ C C' x → ∀ F F' : (B → ℂ) → FP cs, IsFlat cs χ F (RP B) → TubeLaw χ 𝓑 C F → IsFlat cs χ F' (RP B) → TubeLaw χ 𝓑 C' F' →
    (∃ N 𝓕, IsOpen N ∧ {w | (w x).re = 0 ∧ 0 < (w x).im ∧ ∀ e, e ≠ x → 0 < (w e).re} ⊆ N ∧ IsFlat cs χ 𝓕 N ∧
      (∀ w ∈ N, 0 < (w x).re → w ∈ RP B ∧ 𝓕 w = F w) ∧
      ∀ w ∈ N, (w x).re < 0 → rm (Gm cs χ C' C) w ∈ RP B ∧ 𝓕 w = act (rm (Gm cs χ C' C)⁻¹) (F' (rm (Gm cs χ C' C) w))) ∧
    ((∃ p q m m', VIII10B.IsLifts χ C C' x p q ∧ VIII10B.IsExch χ C C' x p q m m') ∧ ∀ p q m m', VIII10B.IsLifts χ C C' x p q → VIII10B.IsExch χ C C' x p q m m' →
      ∀ (w : B → ℂ), (rm (Gm cs χ C' C) w x = -w x ∧ ∀ e, e ≠ x → rm (Gm cs χ C' C) w e = w e + (m' e : ℂ) * w x) ∧
        rm (Gm cs χ C C')⁻¹ w x = -w x ∧ ∀ e, e ≠ x → rm (Gm cs χ C C')⁻¹ w e = w e + (m e : ℂ) * w x) ∧
    (Gm cs χ C' C * (Gm cs χ C' C)⁻¹ = 1 ∧ Gm cs χ C C' * (Gm cs χ C C')⁻¹ = 1) ∧
    ∃ N 𝓕, IsOpen N ∧ {w | (w x).re = 0 ∧ (w x).im < 0 ∧ ∀ e, e ≠ x → 0 < (w e).re} ⊆ N ∧ IsFlat cs χ 𝓕 N ∧
      (∀ w ∈ N, 0 < (w x).re → w ∈ RP B ∧ 𝓕 w = F w) ∧
      ∀ w ∈ N, (w x).re < 0 → rm (Gm cs χ C C')⁻¹ w ∈ RP B ∧ 𝓕 w = act (rm (Gm cs χ C C')) (F' (rm (Gm cs χ C C')⁻¹ w))

/-- `F C = 𝒢_C` for all clusters `C`: the maps of Theorem VI.34 -/
def IsG (cs : CoxeterSystem M W) (χ : Bicolouring cs) (𝓑 : ℤ → (B → ℂ) → FP cs) (F : (B → B →₀ ℝ) → (B → ℂ) → FP cs) : Prop :=
  ∀ C, Lists χ C → IsFlat cs χ (F C) (RP B) ∧ TubeLaw χ 𝓑 C (F C)

/-- **The printed maps `𝒢_C` in Proposition VI.39 and Theorem VI.43.** The places of the maps of Theorem VI.34 are a family `Tubes` with the start value `Start`; there is exactly one flat map `𝒢` on the cluster stability space with the value "place of `𝒢_C(z_C(m))`" on each `U(C, C)`, and it is a homeomorphism. -/
def S_family (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (P : B → (B → ℂ) → ℂ) (𝓑 : ℤ → (B → ℂ) → FP cs) : Prop :=
  (∃ F, IsG cs χ 𝓑 F) ∧ ∀ F, IsG cs χ 𝓑 F →
    (∀ (p : B → (B → ℂ) → ℂ) (s : B → ℝ), IsEdgeBasis cs χ ω p → (∀ j, 0 < s j) → (∀ j z, P j z = s j * p j z) →
      FLISO3.Tubes cs χ (FLISO3.MR cs χ p) (fun C w => (F C w).place) ∧ FLISO3.Start cs χ p s (fun w => (F O w).place)) ∧
    (∃! G : CS χ → Orb cs, FLISO3.FlatZ cs χ (RM cs χ P) Set.univ G ∧ FLISO3.Vals χ (fun C w => (F C w).place) G) ∧
    ∀ G : CS χ → Orb cs, FLISO3.FlatZ cs χ (RM cs χ P) Set.univ G → FLISO3.Vals χ (fun C w => (F C w).place) G → IsHomeomorph G

/-- **Discs with the boundary in a chain** (Proposition VI.33). The cones are `Y 0, …, Y m`; `Tp P₀ Y = P₀ + iY`; `Eb r₀ δ` is the ball of the Euclidean norm. -/
def S_disc (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (P₀ : Set (B → ℝ)) (r₀ : B → ℝ) (m : ℕ) (Y : ℕ → Set (B → ℝ)) (𝓕 : ℕ → (B → ℂ) → FP cs), IsOpen P₀ → r₀ ∈ P₀ →
    (∀ i ≤ m, IsOpen (Y i) ∧ Convex ℝ (Y i) ∧ (∀ a : ℝ, 0 < a → ∀ y ∈ Y i, a • y ∈ Y i) ∧ IsFlat cs χ (𝓕 i) (Tp P₀ (Y i))) →
    (∀ i < m, (Y i ∩ Y (i + 1)).Nonempty ∧ Set.EqOn (𝓕 i) (𝓕 (i + 1)) (Tp P₀ (Y i ∩ Y (i + 1)))) →
    (∀ Λ : (B → ℝ) →ₗ[ℝ] ℝ, (∀ i ≤ m, ∀ y ∈ Y i, 0 ≤ Λ y) → Λ = 0) →
    ∃ δ > 0, ∃ δ' > 0, ∃ F, IsFlat cs χ F (Tp (Eb r₀ δ) (Eb 0 δ')) ∧ ∀ i ≤ m, Set.EqOn F (𝓕 i) (Tp (Eb r₀ δ) (Eb 0 δ') ∩ Tp P₀ (Y i))

/-- Source. Proposition VI.33 (discs), Theorem VI.35 (walls), Proposition VI.39 (a) (gluing) and Theorem VI.43 (b) (one sheet) of an earlier version of "Convex polytopes and cluster stability spaces from doubled cluster fans"; they are not printed in this form in the present version.

Hand proof. A flat map is a continuous map to the space of the period data whose value is the identity in the coordinates; two flat maps on a connected set that agree at one point are equal.
Discs (`S_disc`). The flat maps on the tubes `P_0 + i Y_k` agree on the overlaps. The only linear form that is nonnegative on all cones `Y_k` is zero, so the origin is in the interior of the convex hull of points of the cones. The cones are connected by a path of maps, so one path of directions with the mean value zero goes through them. Each point near `r_0` is then the centre of a
holomorphic disc whose boundary points have imaginary parts in the cones, and the places extend along these discs to one flat map on a neighbourhood of `r_0`. In a small box this map agrees with each given map near the points `r_0 + i t y` with small `t > 0`, and so on the whole overlap, which is convex.
Walls (`S_walls`). For the flip of a cluster at one label the matrix between the coordinates changes the sign of the coordinate `x` and adds to the other coordinates multiples of it; the multiples are the coefficients of the two exchange equations. Near the half wall with positive imaginary part of `w_x` the
map of the first tube and the moved map of the second tube both agree with a map of the common half space of the belt. So they are parts of one flat map. The half wall with negative imaginary part is the first case with the two clusters exchanged.
Gluing and one sheet (`S_family`). The maps of the tubes exist for all clusters and satisfy the conditions of a family with the right start value. So the general gluing theorem gives exactly one flat map on the cluster stability space with these values on the charts, and the general theorem on one
sheet says that it is a homeomorphism onto the orbit space.

Fidelity. The disc clause is for every rank; the others are for rank at least two. The ball in the disc clause is the ball of the Euclidean norm. The map to the period data and the map to the orbit space (its place) are different objects here; the gluing clause is stated for the places. The present paper states
the result in Theorem 7.6 without these steps. The wording of the earlier version was not compared. -/
def UNIT_FLISO5 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    S_disc cs χ ∧ (2 ≤ Fintype.card B → ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → (∃ P, IsP cs χ ω P) ∧ ∀ P, IsP cs χ ω P →
      (∃ 𝓑, IsBelt χ P 𝓑) ∧ ∀ 𝓑, IsBelt χ P 𝓑 → S_walls cs χ 𝓑 ∧ S_family cs χ ω P 𝓑)
end Statements

section Proofs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {P : B → (B → ℂ) → ℂ} {ω : B → B →₀ ℝ} {𝓑 : ℤ → (B → ℂ) → FP cs}

theorem s_walls (hM : IsIrreducible M) (hb : IsBelt χ P 𝓑) : S_walls cs χ 𝓑 := fun C C' x hf F F' h1 h2 h3 h4 => by
  refine ⟨half hM hf (fun t => (hb t).1) h1 h2 h3 h4, ⟨?_, fun p q m m' hl he w => ?_⟩, ⟨Gm_r hM hf.2.1 hf.1, Gm_r hM hf.1 hf.2.1⟩, half' hM hf (fun t => (hb t).1) h1 h2 h3 h4⟩
  · obtain ⟨p, q, hl⟩ := VIII10B.lifts_ex cs χ hM hf
    obtain ⟨mm, hm, -⟩ := VIII10B.exch_ex cs χ hM hf hl
    exact ⟨p, q, mm.1, mm.2, hl, hm⟩
  · have h := mats hM hf hl he w
    exact ⟨⟨(h x).1.trans (ite_eq_left rfl), fun e he => (h e).1.trans (ite_eq_right he)⟩, (h x).2.trans (ite_eq_left rfl), fun e he => (h e).2.trans (ite_eq_right he)⟩

theorem s_family (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (hb : IsBelt χ P 𝓑) : S_family cs χ ω P 𝓑 := by
  have h29 := (FLISO2.s29 hM h2 hω hP hb).1
  constructor
  · have h : ∀ C, ∃ F, Lists χ C → IsFlat cs χ F (RP B) ∧ TubeLaw χ 𝓑 C F := fun C => by
      by_cases hC : Lists χ C
      · obtain ⟨F, hF⟩ := (h29 C hC).1; exact ⟨F, fun _ => hF⟩
      · obtain ⟨F, -⟩ := (h29 O (lists_O cs χ)).1; exact ⟨F, fun h => absurd h hC⟩
    choose F hF using h
    exact ⟨F, hF⟩
  · intro F hF
    have key : ∀ (p : B → (B → ℂ) → ℂ) (s : B → ℝ), IsEdgeBasis cs χ ω p → (∀ j, 0 < s j) → (∀ j z, P j z = s j * p j z) →
        FLISO3.Tubes cs χ (FLISO3.MR cs χ p) (fun C w => (F C w).place) ∧ FLISO3.Start cs χ p s (fun w => (F O w).place) := fun p s hp hs hPp =>
      ⟨fam_tubes hM h2 hω hP hb hs hPp hF, fam_start hM h2 hω hP hb hPp hF⟩
    obtain ⟨p, s, hp, hs, hPp⟩ := hP.1
    obtain ⟨hT, hS⟩ := key p s hp hs hPp
    have hR : RM cs χ P = FLISO3.MR cs χ p := FLISO2.RM_scale hs hPp
    have h3 := FLISO3.unitProof_FLISO3 B W M cs hM χ
    obtain ⟨-, -, -, -, -, -, -, hglue, -, hsheet, -⟩ := h3
    have h4 := ((hsheet h2).2 ω hω).2 p hp
    rw [hR]
    exact ⟨key, hglue _ h4.1.1 _ hT, fun G h5 h6 => h4.2.2.2.2 s hs _ h4.1.1 _ hT hS G h5 h6⟩

theorem unitProof_FLISO5 : UNIT_FLISO5 := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨disc hM, fun h2 ω hω => ?_⟩
  obtain ⟨h3, h4⟩ := (FLISO2.unitProof_FLISO2 B W M cs hM χ).2.2 h2 ω hω
  exact ⟨h3, fun P hP => ⟨(h4 P hP).2.2.1, fun 𝓑 hb => ⟨s_walls hM hb, s_family hM h2 hω hP hb⟩⟩⟩
end Proofs
end FLISO5
end
