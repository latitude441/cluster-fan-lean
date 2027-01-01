/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT141

open Matrix

/-! ## The weighted matrices, the sine arc, the triangle and the named Props -/
section Defs

/-- The clock matrix of a function `φ : ℤ → ℝ`: the entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` the window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

/-- at `s = δ = π/(h+2)` it is
the fork's sine clock `σ(e) = sin(π e/(h+2))`. -/
noncomputable def arc (s δ : ℝ) (e : ℤ) : ℝ :=
  Real.sin (s * ((e : ℝ) - 1) + δ)

/-- s > 0, δ > 0, s h + δ < π}`. -/
def InTri (h : ℕ) (s δ : ℝ) : Prop :=
  0 < s ∧ 0 < δ ∧ s * (h : ℝ) + δ < Real.pi

/--  TRI: on all of `T_h` the sine arc keeps the sign of `det G`:
`sign det(φ_(s,δ)(E) ∘ G) = sign det G`. -/
def Tri (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s δ : ℝ, InTri h s δ → SignType.sign (wt (arc s δ) E G).det = SignType.sign G.det

/-- entry `(i, j)` is
`exp(i s (E i j - 1)) * G i j`. -/
noncomputable def phased {n : ℕ} (s : ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => Complex.exp (((s * ((E i j : ℝ) - 1) : ℝ) : ℂ) * Complex.I) * (G i j : ℂ)

/--  (`ψ_j` complex here; `ArcAngles` asks for real ones.) -/
def EigenAngles {n : ℕ} (T0 : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : Prop :=
  ((T0.map star)⁻¹ * T0).charpoly =
    ∏ j, (Polynomial.X - Polynomial.C (Complex.exp (2 * ψ j * Complex.I)))

def ArcAngles (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s * (h : ℝ) < Real.pi →
    (phased s E G).det ≠ 0 ∧ ∃ ψ : Fin n → ℝ, EigenAngles (phased s E G) (fun j => (ψ j : ℂ)) ∧
      ∀ j, 0 ≤ ψ j ∧ ψ j ≤ s * (h : ℝ)

end Defs

section Identity

lemma det_conjugate {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    (T.map star).det = star T.det :=
  (RingHom.map_det (starRingEnd ℂ) T).symm

lemma conjugate_mul_S {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.det ≠ 0) :
    T.map star * ((T.map star)⁻¹ * T) = T := by
  have hc : (T.map star).det ≠ 0 := by
    rw [det_conjugate]
    intro hz
    apply hT
    have he := congrArg star hz
    simpa using he
  exact Matrix.mul_nonsing_inv_cancel_left (T.map star) T (isUnit_iff_ne_zero.mpr hc)

lemma det_affine_of_charpoly {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hχ : S.charpoly = ∏ j, (Polynomial.X - Polynomial.C (μ j)))
    (a b : ℂ) (ha : a ≠ 0) :
    (a • S - b • (1 : Matrix (Fin n) (Fin n) ℂ)).det = ∏ j, (a * μ j - b) := by
  have hab : a * (b / a) = b := mul_div_cancel₀ b ha
  have hm : a • S - b • (1 : Matrix (Fin n) (Fin n) ℂ) =
      (-a) • (Matrix.scalar (Fin n) (b / a) - S) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_sub, smul_smul, neg_mul, hab,
      neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub]
  rw [hm, Matrix.det_smul, Fintype.card_fin, ← Matrix.eval_charpoly, hχ, Polynomial.eval_prod,
    ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_sub, neg_mul, hab]
  ring

lemma exp_phase_conj (δ : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((δ : ℂ) * Complex.I)) = Complex.exp (-(δ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

lemma two_I_sin (z : ℂ) :
    2 * Complex.I * Complex.sin z = Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by
  calc
    _ = Complex.I * (2 * Complex.sin z) := by ring
    _ = Complex.I * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I) := by
      rw [Complex.two_sin]
    _ = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

lemma phase_factor (δ : ℝ) (ψ : ℂ) :
    Complex.exp ((δ : ℂ) * Complex.I) * Complex.exp (2 * ψ * Complex.I) -
      Complex.exp (-(δ : ℂ) * Complex.I) =
      (2 * Complex.I) * (Complex.exp (ψ * Complex.I) * Complex.sin ((δ : ℂ) + ψ)) := by
  have hp : Complex.exp (ψ * Complex.I) * Complex.exp (((δ : ℂ) + ψ) * Complex.I) =
      Complex.exp ((δ : ℂ) * Complex.I) * Complex.exp (2 * ψ * Complex.I) := by
    simp only [← Complex.exp_add]
    congr 1
    ring
  have hn : Complex.exp (ψ * Complex.I) * Complex.exp (-((δ : ℂ) + ψ) * Complex.I) =
      Complex.exp (-(δ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← hp, ← hn, ← mul_sub, ← two_I_sin]
  ring

lemma prod_exp_angles {n : ℕ} (ψ : Fin n → ℂ) :
    (∏ j, Complex.exp (ψ j * Complex.I)) = Complex.exp ((∑ j, ψ j) * Complex.I) := by
  rw [← Complex.exp_sum, Finset.sum_mul]

theorem det_im_phase {n : ℕ} (T0 : Matrix (Fin n) (Fin n) ℂ) (hT0 : T0.det ≠ 0) (ψ : Fin n → ℂ)
    (hψ : EigenAngles T0 ψ) (δ : ℝ) :
    (Matrix.of fun i j => (((Complex.exp ((δ : ℂ) * Complex.I) * T0 i j).im : ℝ) : ℂ)).det =
      (T0.map star).det * Complex.exp ((∑ j, ψ j) * Complex.I) * ∏ j, Complex.sin ((δ : ℂ) + ψ j) := by
  classical
  let C := T0.map star
  let S := C⁻¹ * T0
  let q := Complex.exp ((δ : ℂ) * Complex.I)
  let r := Complex.exp (-(δ : ℂ) * Complex.I)
  let c : ℂ := (2 * Complex.I)⁻¹
  have hCS : C * S = T0 := conjugate_mul_S T0 hT0
  have hm : (Matrix.of fun i j => (((q * T0 i j).im : ℝ) : ℂ)) =
      c • (C * (q • S - r • (1 : Matrix (Fin n) (Fin n) ℂ))) := by
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, hCS, mul_one]
    ext i j
    change ((Complex.exp ((δ : ℂ) * Complex.I) * T0 i j).im : ℂ) =
      (2 * Complex.I)⁻¹ * (Complex.exp ((δ : ℂ) * Complex.I) * T0 i j -
        Complex.exp (-(δ : ℂ) * Complex.I) * (starRingEnd ℂ) (T0 i j))
    rw [Complex.im_eq_sub_conj, map_mul, exp_phase_conj]
    ring
  have hf : (∏ j, (q * Complex.exp (2 * ψ j * Complex.I) - r)) =
      (2 * Complex.I) ^ n *
        (Complex.exp ((∑ j, ψ j) * Complex.I) * ∏ j, Complex.sin ((δ : ℂ) + ψ j)) := by
    rw [← prod_exp_angles, ← Finset.prod_mul_distrib, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => phase_factor δ (ψ j)
  have hc : c ^ n * (2 * Complex.I) ^ n = 1 := by
    dsimp [c]
    rw [← mul_pow, inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), one_pow]
  change (Matrix.of fun i j => (((q * T0 i j).im : ℝ) : ℂ)).det = _
  rw [hm, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin,
    det_affine_of_charpoly S (fun j => Complex.exp (2 * ψ j * Complex.I)) hψ q r
      (Complex.exp_ne_zero _), hf]
  calc
    _ = (c ^ n * (2 * Complex.I) ^ n) *
        ((T0.map star).det * Complex.exp ((∑ j, ψ j) * Complex.I) *
          ∏ j, Complex.sin ((δ : ℂ) + ψ j)) := by dsimp only [C]; ring
    _ = _ := by rw [hc, one_mul]

theorem kappa_sign {n : ℕ} (T0 : Matrix (Fin n) (Fin n) ℂ) (hT0 : T0.det ≠ 0) (ψ : Fin n → ℂ)
    (hψ : EigenAngles T0 ψ) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧
      (T0.map star).det * Complex.exp ((∑ j, ψ j) * Complex.I) = ((κ * ‖T0.det‖ : ℝ) : ℂ) := by
  classical
  let C := T0.map star
  let S := C⁻¹ * T0
  have hCS : C * S = T0 := conjugate_mul_S T0 hT0
  have hdetS : S.det = ∏ j, Complex.exp (2 * ψ j * Complex.I) := by
    simpa using det_affine_of_charpoly S (fun j => Complex.exp (2 * ψ j * Complex.I))
      hψ 1 0 one_ne_zero
  have hpow : Complex.exp ((∑ j, ψ j) * Complex.I) ^ 2 =
      ∏ j, Complex.exp (2 * ψ j * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_sum]
    congr 1
    simp only [Nat.cast_ofNat, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hprod : C.det * S.det = T0.det := by rw [← Matrix.det_mul, hCS]
  have hsq : ((T0.map star).det * Complex.exp ((∑ j, ψ j) * Complex.I)) ^ 2 =
      (‖T0.det‖ : ℂ) ^ 2 := by
    calc
      _ = C.det * (C.det * S.det) := by rw [mul_pow, hpow, ← hdetS]; dsimp [C]; ring
      _ = (T0.map star).det * T0.det := by rw [hprod]
      _ = (‖T0.det‖ : ℂ) ^ 2 := by
        rw [det_conjugate]
        simpa [Complex.star_def, Complex.normSq_eq_norm_sq, mul_comm] using Complex.mul_conj T0.det
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa using hp
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simpa using hn

theorem det_arc_eq {n : ℕ} (s : ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hT0 : (phased s E G).det ≠ 0) (ψ : Fin n → ℂ) (hψ : EigenAngles (phased s E G) ψ) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∀ δ : ℝ,
      ((wt (arc s δ) E G).det : ℂ) =
        ((κ * ‖(phased s E G).det‖ : ℝ) : ℂ) * ∏ j, Complex.sin ((δ : ℂ) + ψ j) := by
  classical
  obtain ⟨κ, hκ, hk⟩ := kappa_sign (phased s E G) hT0 ψ hψ
  refine ⟨κ, hκ, ?_⟩
  intro δ
  have hm : (Matrix.of fun i j =>
      (((Complex.exp ((δ : ℂ) * Complex.I) * phased s E G i j).im : ℝ) : ℂ)) =
      (wt (arc s δ) E G).map Complex.ofRealHom := by
    ext i j
    have he : Complex.exp ((δ : ℂ) * Complex.I) *
        Complex.exp (((s * ((E i j : ℝ) - 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((s * ((E i j : ℝ) - 1) + δ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    change (((Complex.exp ((δ : ℂ) * Complex.I) *
      (Complex.exp (((s * ((E i j : ℝ) - 1) : ℝ) : ℂ) * Complex.I) * (G i j : ℂ))).im : ℝ) : ℂ) = _
    rw [← mul_assoc, he, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
    rfl
  calc
    ((wt (arc s δ) E G).det : ℂ) = (Matrix.of fun i j =>
        (((Complex.exp ((δ : ℂ) * Complex.I) * phased s E G i j).im : ℝ) : ℂ)).det := by
      rw [hm]
      exact RingHom.map_det Complex.ofRealHom _
    _ = _ := by rw [det_im_phase (phased s E G) hT0 ψ hψ δ, hk]

theorem nondeg_of_arcAngles (h : ℕ) {n : ℕ} (s δ : ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hT0 : (phased s E G).det ≠ 0) (ψ : Fin n → ℝ) (hψ : EigenAngles (phased s E G) (fun j => (ψ j : ℂ)))
    (harc : ∀ j, 0 ≤ ψ j ∧ ψ j ≤ s * (h : ℝ)) (hδ : 0 < δ) (hδs : s * (h : ℝ) + δ < Real.pi) :
    (wt (arc s δ) E G).det ≠ 0 := by
  classical
  obtain ⟨κ, hκ, he⟩ := det_arc_eq s E G hT0 (fun j => (ψ j : ℂ)) hψ
  have hk : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hp : (∏ j, Complex.sin ((δ : ℂ) + (ψ j : ℂ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro j hj
    have hs : 0 < Real.sin (δ + ψ j) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(harc j).1]) (by linarith [(harc j).2])
    rw [← Complex.ofReal_add, ← Complex.ofReal_sin]
    exact_mod_cast ne_of_gt hs
  have hc : ((κ * ‖(phased s E G).det‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero hk (norm_ne_zero_iff.mpr hT0)
  have hn := mul_ne_zero hc hp
  rw [← he δ] at hn
  intro hz
  apply hn
  simp [hz]

end Identity

section Sign

/-- The slice `s = 0` of the triangle: `sin(0 (e - 1) + δ) ∘ G = sin δ • G`. -/
theorem wt_arc_zero {n : ℕ} (δ : ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) :
    wt (arc 0 δ) E G = Real.sin δ • G := by
  ext i j
  simp [wt, arc]

theorem det_sign_eq_of_path {n : ℕ} (N : ℝ → Matrix (Fin n) (Fin n) ℝ) (hN : Continuous N) {a b : ℝ}
    (hab : a ≤ b) (hnd : ∀ s ∈ Set.Icc a b, (N s).det ≠ 0) :
    SignType.sign (N a).det = SignType.sign (N b).det := by
  have hf := hN.matrix_det
  have ha := hnd a ⟨le_rfl, hab⟩
  have hb := hnd b ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · obtain ⟨s, hs, hz⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
    exact (hnd s hs hz).elim
  · obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb.le, ha.le⟩
    exact (hnd s hs hz).elim
  · rw [sign_pos ha, sign_pos hb]

theorem tri_of_nondeg (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hnd : ∀ s δ : ℝ, 0 ≤ s → 0 < δ → s * (h : ℝ) + δ < Real.pi → (wt (arc s δ) E G).det ≠ 0) :
    Tri h E G := by
  intro s δ ht
  have convex_pos (t a b : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
      0 < (1 - t) * a + t * b := by
    by_cases he : t = 1
    · simpa [he] using hb
    · have ht1 : t < 1 := lt_of_le_of_ne ht.2 he
      have hp : 0 < (1 - t) * a := mul_pos (by linarith) ha
      have hn := mul_nonneg ht.1 hb.le
      linarith
  let N : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => wt (arc (t * s) ((1 - t) * (Real.pi / 2) + t * δ)) E G
  have hN : Continuous N := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun t : ℝ =>
      Real.sin (t * s * ((E i j : ℝ) - 1) + ((1 - t) * (Real.pi / 2) + t * δ)) * G i j)
    fun_prop
  have hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, (N t).det ≠ 0 := by
    intro t hti
    apply hnd
    · exact mul_nonneg hti.1 ht.1.le
    · exact convex_pos t _ _ hti (by positivity : 0 < Real.pi / 2) ht.2.1
    · have hp := convex_pos t (Real.pi / 2) (Real.pi - (s * (h : ℝ) + δ)) hti
        (by positivity) (by linarith [ht.2.2])
      nlinarith
  have he := det_sign_eq_of_path N hN (show (0 : ℝ) ≤ 1 by norm_num) hn
  have hzero : N 0 = G := by ext i j; simp [N, wt, arc]
  have hone : N 1 = wt (arc s δ) E G := by ext i j; simp [N, wt, arc]
  rw [hzero, hone] at he
  exact he.symm

theorem tri_of_arcAngles (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.det ≠ 0) (hA : ArcAngles h E G) : Tri h E G := by
  apply tri_of_nondeg h E G
  intro s δ hs hδ hbound
  by_cases hz : s = 0
  · subst s
    rw [wt_arc_zero, Matrix.det_smul, Fintype.card_fin]
    apply mul_ne_zero _ hG
    apply pow_ne_zero
    apply ne_of_gt
    exact Real.sin_pos_of_pos_of_lt_pi hδ (by simpa using hbound)
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
    obtain ⟨hT, ψ, hψ, harc⟩ := hA s hspos (by linarith)
    exact nondeg_of_arcAngles h s δ E G hT ψ hψ harc hδ hbound

end Sign

end HXT141
