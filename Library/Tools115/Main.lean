/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT115

open Matrix

/-! ## The weighted matrices, the clocks and the named Props -/
section Defs

/-- The clock matrix of a function `φ : ℤ → ℝ`: the entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` the window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

/--  `σ(e) = sin(π e/(h+2))`. -/
noncomputable def sineClock (h : ℕ) (e : ℤ) : ℝ :=
  Real.sin (Real.pi * (e : ℝ) / ((h : ℝ) + 2))

/-- along the cosine clock `t ↦ cos(t (E - (h+2)/2)) ∘ G`,
`0 ≤ t ≤ π/(h+2)`, the determinant never vanishes. -/
def NondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)),
    (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det ≠ 0

/-- along the window clock `t ↦ (sin(t E)/t) ∘ G`,
`0 < t ≤ π/(h+2)`, the determinant never vanishes. -/
def NondegWin (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)),
    (wt (fun e => Real.sin (t * (e : ℝ)) / t) E G).det ≠ 0

/-- The condition `sign det G = sign det R`. It is used with `R = R_C⁻¹ R_C'` (the coordinates of
the roots of `C'` in the basis `C`, rows and columns in the orders of `G`). -/
def GO {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  SignType.sign G.det = SignType.sign R.det

/-- the window limit `t → 0`. `sign det(E ∘ G) = sign det R`. -/
def OrE {n : ℕ} (E : Fin n → Fin n → ℤ) (G R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  SignType.sign (wt (fun e => (e : ℝ)) E G).det = SignType.sign R.det

end Defs

section Deform

/-- a continuous path of real matrices whose determinant does not vanish
on `[a, b]` has the same determinant sign at both ends (IVT). -/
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

/-- The weight `1` gives `G` back. -/
theorem wt_one {ι : Type*} (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : wt (fun _ => (1 : ℝ)) E G = G := by
  ext i j
  simp only [wt, Matrix.of_apply, one_mul]

/-- a continuous path of weights `φ_s` (`a ≤ s ≤ b`) from `1` to the sine clock
along which every `det(φ_s(E) ∘ G)` is nonzero gives (M): `sign det(σ(E) ∘ G) = sign det G`. -/
theorem deform_weights (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (φ : ℝ → ℤ → ℝ) (hφ : ∀ i j, Continuous fun s => φ s (E i j)) {a b : ℝ} (hab : a ≤ b)
    (h1 : ∀ i j, φ a (E i j) = 1) (hσ : ∀ i j, φ b (E i j) = sineClock h (E i j))
    (hnd : ∀ s ∈ Set.Icc a b, (wt (φ s) E G).det ≠ 0) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign G.det := by
  have hN : Continuous (fun s => wt (φ s) E G) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hφ i j).mul continuous_const
  have hstart : wt (φ a) E G = G := by
    ext i j
    simp only [wt, Matrix.of_apply, h1, one_mul]
  have hend : wt (φ b) E G = wt (sineClock h) E G := by
    ext i j
    simp only [wt, Matrix.of_apply, hσ]
  have he := det_sign_eq_of_path (fun s => wt (φ s) E G) hN hab hnd
  rw [hstart, hend] at he
  exact he.symm

end Deform

section Reductions

/-- `cos(π/(h+2) · (e - (h+2)/2)) = sin(π e/(h+2))`. -/
theorem cos_path_end (h : ℕ) (e : ℤ) :
    Real.cos (Real.pi / ((h : ℝ) + 2) * ((e : ℝ) - ((h : ℝ) + 2) / 2)) = sineClock h e := by
  have hh : (h : ℝ) + 2 ≠ 0 := by positivity
  have he : Real.pi / ((h : ℝ)+2) * ((e : ℝ)-((h : ℝ)+2)/2) =
      Real.pi * e / ((h : ℝ)+2) - Real.pi/2 := by field_simp
  rw [he, Real.cos_sub_pi_div_two]
  rfl

theorem orientM_of_nondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hND : NondegCos h E G) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign G.det := by
  apply deform_weights h E G (fun t e => Real.cos (t * ((e : ℝ)-((h : ℝ)+2)/2)))
    (fun i j => Real.continuous_cos.comp (continuous_id.mul continuous_const))
    (a := 0) (b := Real.pi / ((h : ℝ)+2)) (by positivity)
  · intro i j
    simp only [zero_mul, Real.cos_zero]
  · intro i j
    exact cos_path_end h (E i j)
  · exact hND

/-- not part of this task. -/
theorem orG_of_go_nondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G R : Matrix (Fin n) (Fin n) ℝ)
    (hGO : GO G R) (hND : NondegCos h E G) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign R.det := by
  exact (orientM_of_nondegCos h E G hND).trans hGO

/-- `e · sinc(t e) = sin(t e)/t` for `t ≠ 0` (and `e` at `t = 0`). -/
theorem win_weight_eq (t : ℝ) (ht : t ≠ 0) (e : ℝ) : e * Real.sinc (t * e) = Real.sin (t * e) / t := by
  by_cases he : e = 0
  · simp only [he, mul_zero, Real.sin_zero, zero_mul, zero_div]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ht he)]
    field_simp

/-- `E ∘ G` at `t = 0`, `(h+2)/π · σ(E) ∘ G` at
`t = π/(h+2)`. -/
theorem sign_sine_eq_win (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hE0 : (wt (fun e => (e : ℝ)) E G).det ≠ 0) (hND : NondegWin h E G) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign (wt (fun e => (e : ℝ)) E G).det := by
  let A : ℝ := Real.pi / ((h : ℝ)+2)
  have hA : 0 < A := by dsimp [A]; positivity
  let N : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => wt (fun e => (e : ℝ) * Real.sinc (t*e)) E G
  have hN : Continuous N := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_const.mul (Real.continuous_sinc.comp
      (continuous_id.mul continuous_const))).mul continuous_const
  have hzero : N 0 = wt (fun e => (e : ℝ)) E G := by
    ext i j
    simp only [N, wt, Matrix.of_apply, zero_mul, Real.sinc_zero, mul_one]
  have hnonzero (t : ℝ) (ht : t ≠ 0) : N t = wt (fun e => Real.sin (t*e)/t) E G := by
    ext i j
    simp only [N, wt, Matrix.of_apply, win_weight_eq t ht]
  have hnd : ∀ t ∈ Set.Icc 0 A, (N t).det ≠ 0 := by
    intro t ht
    by_cases he : t = 0
    · rw [he, hzero]
      exact hE0
    · rw [hnonzero t he]
      exact hND t ⟨lt_of_le_of_ne ht.1 (Ne.symm he), ht.2⟩
  have hend : N A = A⁻¹ • wt (sineClock h) E G := by
    rw [hnonzero A hA.ne']
    ext i j
    simp only [wt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sineClock]
    dsimp only [A]
    rw [div_mul_eq_mul_div]
    ring
  have he := det_sign_eq_of_path N hN hA.le hnd
  rw [hzero, hend, Matrix.det_smul, Fintype.card_fin, sign_mul,
    sign_pos (pow_pos (inv_pos.mpr hA) n), one_mul] at he
  exact he.symm

theorem orG_of_orE_nondegWin (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R.det ≠ 0) (hOE : OrE E G R) (hND : NondegWin h E G) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign R.det := by
  have he : (wt (fun e => (e : ℝ)) E G).det ≠ 0 := by
    apply sign_ne_zero.mp
    rw [hOE]
    exact sign_ne_zero.mpr hR
  exact (sign_sine_eq_win h E G he hND).trans hOE

lemma weighted_det_nonzero {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (φ : ℤ → ℝ) (s : ℝ) (hs : s ≠ 0)
    (hterm : ∀ σ : Equiv.Perm (Fin n), 0 ≤ s * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G (σ i) i)
    (hne : ∃ σ : Equiv.Perm (Fin n), ∏ i, G (σ i) i ≠ 0)
    (hφ : ∀ i j, G i j ≠ 0 → 0 < φ (E i j)) : (wt φ E G).det ≠ 0 := by
  classical
  let P := fun σ : Equiv.Perm (Fin n) => ∏ i, φ (E (σ i) i)
  let T := fun σ : Equiv.Perm (Fin n) => s * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G (σ i) i
  have hP (σ : Equiv.Perm (Fin n)) (hσ : ∏ i, G (σ i) i ≠ 0) : 0 < P σ := by
    apply Finset.prod_pos
    intro i hi
    exact hφ (σ i) i ((Finset.prod_ne_zero_iff.mp hσ) i hi)
  have hnonneg (σ : Equiv.Perm (Fin n)) : 0 ≤ P σ * T σ := by
    by_cases hσ : ∏ i, G (σ i) i = 0
    · simp only [T, hσ, mul_zero, le_refl]
    · exact mul_nonneg (hP σ hσ).le (hterm σ)
  obtain ⟨σ, hσ⟩ := hne
  have hsign : (((Equiv.Perm.sign σ : ℤ) : ℝ)) ≠ 0 := by
    exact_mod_cast (Units.ne_zero (Equiv.Perm.sign σ))
  have hT : 0 < T σ := lt_of_le_of_ne (hterm σ)
    (Ne.symm (mul_ne_zero (mul_ne_zero hs hsign) hσ))
  have he : s * (wt φ E G).det = ∑ σ : Equiv.Perm (Fin n), P σ * T σ := by
    rw [Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    simp only [wt, Matrix.of_apply, Finset.prod_mul_distrib, P, T]
    ring
  have hpos : 0 < s * (wt φ E G).det := by
    rw [he]
    exact lt_of_lt_of_le (mul_pos (hP σ hσ) hT)
      (Finset.single_le_sum (fun τ _ => hnonneg τ) (Finset.mem_univ σ))
  intro hz
  rw [hz, mul_zero] at hpos
  exact (lt_irrefl 0) hpos

lemma cosine_weight_pos (h : ℕ) (e t : ℝ) (he : 1 ≤ e ∧ e ≤ (h : ℝ)+1)
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ)+2))) :
    0 < Real.cos (t * (e - ((h : ℝ)+2)/2)) := by
  have hh : 0 < (h : ℝ)+2 := by positivity
  have hb := (le_div_iff₀ hh).mp ht.2
  have hstrict : t*(h : ℝ) < Real.pi := by
    by_cases hz : t = 0
    · simpa only [hz, zero_mul] using Real.pi_pos
    · have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      nlinarith
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have hmul := mul_nonneg ht.1 (show 0 ≤ e-1 by linarith [he.1])
    nlinarith
  · have hmul := mul_nonneg ht.1 (show 0 ≤ (h : ℝ)+1-e by linarith [he.2])
    nlinarith

lemma window_weight_pos (h : ℕ) (e t : ℝ) (he : 1 ≤ e ∧ e ≤ (h : ℝ)+1)
    (ht : t ∈ Set.Ioc (0 : ℝ) (Real.pi / ((h : ℝ)+2))) :
    0 < Real.sin (t*e) / t := by
  have hh : 0 < (h : ℝ)+2 := by positivity
  have hb := (le_div_iff₀ hh).mp ht.2
  apply div_pos _ ht.1
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 (by linarith [he.1]))
  have hmul := mul_nonneg ht.1.le (show 0 ≤ (h : ℝ)+1-e by linarith [he.2])
  nlinarith [ht.1]

theorem nondeg_of_single_signed (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ i j, G i j ≠ 0 → 1 ≤ E i j ∧ E i j ≤ (h : ℤ) + 1) (s : ℝ) (hs : s ≠ 0)
    (hterm : ∀ σ : Equiv.Perm (Fin n), 0 ≤ s * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G (σ i) i)
    (hne : ∃ σ : Equiv.Perm (Fin n), ∏ i, G (σ i) i ≠ 0) :
    NondegCos h E G ∧ NondegWin h E G := by
  have hEr (i j : Fin n) (hij : G i j ≠ 0) :
      1 ≤ (E i j : ℝ) ∧ (E i j : ℝ) ≤ (h : ℝ)+1 := by
    exact_mod_cast hE i j hij
  constructor
  · intro t ht
    exact weighted_det_nonzero E G _ s hs hterm hne
      (fun i j hij => cosine_weight_pos h (E i j) t (hEr i j hij) ht)
  · intro t ht
    exact weighted_det_nonzero E G _ s hs hterm hne
      (fun i j hij => window_weight_pos h (E i j) t (hEr i j hij) ht)

end Reductions

end HXT115
