/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT202

open scoped Polynomial

/-! ## The definitions (copied word for word) -/
section Defs

/-- The clock matrix of a function `φ : ℤ → ℝ`: the entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` the window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

/-- along the cosine clock `t ↦ cos(t (E - (h+2)/2)) ∘ G`,
`0 ≤ t ≤ π/(h+2)`, the determinant never vanishes. -/
def NondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)),
    (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det ≠ 0

/-- entry `(i, j)` is `T_(2E i j - h - 2)(u) * G i j` (CQ writes `T_|2E-h-2|`; `T_(-k) = T_k`).  `Z(cos(t/2))` is the
determinant of the cosine clock `cos(t(E - (h+2)/2)) ∘ G`, `Z(1) = det G`. -/
noncomputable def cornerDet (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  Matrix.det (Matrix.of fun i j => Polynomial.Chebyshev.T ℝ (2 * E i j - (h : ℤ) - 2) * Polynomial.C (G i j))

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

end Defs

section Anchor

/-- for an integer `e` and real `t`,
`T_(2e-h-2)(cos(t/2)) = cos(t (e - (h+2)/2))`. -/
theorem cheb_clock (h : ℕ) (e : ℤ) (t : ℝ) :
    (Polynomial.Chebyshev.T ℝ (2 * e - (h : ℤ) - 2)).eval (Real.cos (t / 2)) =
      Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2)) := by
  rw [Polynomial.Chebyshev.T_real_cos]
  congr 1
  push_cast
  ring

/-- the corner determinant along the cosine clock, `Z(cos(t/2)) = det(cos(t(E - (h+2)/2)) ∘ G)`. -/
theorem cornerDet_eval_clock (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (cornerDet h E G).eval (Real.cos (t / 2)) =
      (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det := by
  unfold cornerDet
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, wt]
  rw [Polynomial.Chebyshev.T_real_cos]
  congr 1
  push_cast
  ring

theorem nondegCos_iff_cornerDet (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) :
    NondegCos h E G ↔
      ∀ u ∈ Set.Icc (Real.cos (Real.pi / (2 * (h : ℝ) + 4))) 1, (cornerDet h E G).eval u ≠ 0 := by
  have hden : Real.pi / (2 * (h : ℝ) + 4) = (Real.pi / ((h : ℝ) + 2)) / 2 := by
    have hmul : 2 * (h : ℝ) + 4 = ((h : ℝ) + 2) * 2 := by ring
    rw [hmul]
    exact (div_div Real.pi ((h : ℝ) + 2) 2).symm
  have hφ_nonneg : 0 ≤ Real.pi / (2 * (h : ℝ) + 4) :=
    div_nonneg Real.pi_nonneg (by linarith)
  have hφ_le : Real.pi / (2 * (h : ℝ) + 4) ≤ Real.pi := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (h : ℝ) + 4)]
    have : (1 : ℝ) ≤ 2 * (h : ℝ) + 4 := by linarith
    have : Real.pi * 1 ≤ Real.pi * (2 * (h : ℝ) + 4) :=
      mul_le_mul_of_nonneg_left this Real.pi_nonneg
    simpa using this
  constructor
  · intro hN u hu
    have hu_lo : -1 ≤ u := le_trans (Real.neg_one_le_cos _) hu.1
    let θ : ℝ := Real.arccos u
    have hθcos : Real.cos θ = u := Real.cos_arccos hu_lo hu.2
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg u
    have hθ_le : θ ≤ Real.pi / (2 * (h : ℝ) + 4) := by
      have hcmp := Real.arccos_le_arccos hu.1
      have hback : Real.arccos (Real.cos (Real.pi / (2 * (h : ℝ) + 4))) =
          Real.pi / (2 * (h : ℝ) + 4) :=
        Real.arccos_cos hφ_nonneg hφ_le
      simpa [hback] using hcmp
    let t : ℝ := 2 * θ
    have ht0 : 0 ≤ t := mul_nonneg (by norm_num) hθ0
    have htA : t ≤ Real.pi / ((h : ℝ) + 2) := by
      have htwo : 2 * θ ≤ 2 * (Real.pi / (2 * (h : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_left hθ_le (by norm_num)
      have htwice : 2 * (Real.pi / (2 * (h : ℝ) + 4)) = Real.pi / ((h : ℝ) + 2) := by
        rw [hden]
        ring
      linarith
    have hmem : t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)) := ⟨ht0, htA⟩
    have hclock := cornerDet_eval_clock h E G t
    have hhalf : Real.cos (t / 2) = u := by
      have : t / 2 = θ := by ring
      rw [this, hθcos]
    rw [hhalf] at hclock
    intro hz
    exact hN t hmem (hclock.symm.trans hz)
  · intro hZ t ht
    have hhalf0 : 0 ≤ t / 2 := by linarith [ht.1]
    have hhalf1 : t / 2 ≤ Real.pi / (2 * (h : ℝ) + 4) := by
      have : t / 2 ≤ (Real.pi / ((h : ℝ) + 2)) / 2 :=
        div_le_div_of_nonneg_right ht.2 (by norm_num)
      rwa [← hden] at this
    have hu_lo : Real.cos (Real.pi / (2 * (h : ℝ) + 4)) ≤ Real.cos (t / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hhalf0 hφ_le hhalf1
    have hu_hi : Real.cos (t / 2) ≤ 1 := by
      have : Real.cos (t / 2) ≤ Real.cos 0 :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (le_trans hhalf1 hφ_le) hhalf0
      simpa [Real.cos_zero] using this
    have hu : Real.cos (t / 2) ∈ Set.Icc (Real.cos (Real.pi / (2 * (h : ℝ) + 4))) 1 :=
      ⟨hu_lo, hu_hi⟩
    rw [← cornerDet_eval_clock h E G t]
    exact hZ _ hu

end Anchor

section Single

/-- `T_e(u) > 0` for `0 ≤ e ≤ h` and `u0 < u ≤ 1`, `u0 = cos(π/(2h))` (vacuous at `h = 0`). -/
theorem cheb_pos (h e : ℕ) (he : e ≤ h) (u : ℝ) (hu0 : Real.cos (Real.pi / (2 * (h : ℝ))) < u) (hu1 : u ≤ 1) :
    0 < (Polynomial.Chebyshev.T ℝ (e : ℤ)).eval u := by
  by_cases hh : h = 0
  · subst hh
    rw [Nat.cast_zero, mul_zero, div_zero, Real.cos_zero] at hu0
    linarith
  · have hR : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero hh
    have hu_lo : -1 ≤ u := le_trans (Real.neg_one_le_cos _) (le_of_lt hu0)
    let θ : ℝ := Real.arccos u
    have hθcos : Real.cos θ = u := Real.cos_arccos hu_lo hu1
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg u
    have hone : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
    have hdenpos : (0 : ℝ) < 2 * h := by linarith
    have hφ_le : Real.pi / (2 * (h : ℝ)) ≤ Real.pi := by
      rw [div_le_iff₀ hdenpos]
      have : (1 : ℝ) ≤ 2 * h := by linarith
      have : Real.pi * 1 ≤ Real.pi * (2 * h) := mul_le_mul_of_nonneg_left this Real.pi_nonneg
      simpa using this
    have hθ_lt : θ < Real.pi / (2 * (h : ℝ)) := by
      have hcmp := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hu0 hu1
      have hback : Real.arccos (Real.cos (Real.pi / (2 * (h : ℝ)))) = Real.pi / (2 * (h : ℝ)) :=
        Real.arccos_cos (div_nonneg Real.pi_nonneg hdenpos.le) hφ_le
      simpa [hback] using hcmp
    rw [← hθcos, Polynomial.Chebyshev.T_real_cos]
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ ((e : ℤ) : ℝ) * θ :=
        mul_nonneg (by exact_mod_cast Nat.zero_le e) hθ0
      linarith [Real.pi_pos]
    · have heR : (e : ℝ) ≤ h := by exact_mod_cast he
      have hle : ((e : ℤ) : ℝ) * θ ≤ (h : ℝ) * θ := by
        have : ((e : ℤ) : ℝ) ≤ h := by simpa using heR
        exact mul_le_mul_of_nonneg_right this hθ0
      have hlt : (h : ℝ) * θ < (h : ℝ) * (Real.pi / (2 * (h : ℝ))) :=
        mul_lt_mul_of_pos_left hθ_lt hR
      have hcanc : (h : ℝ) * (Real.pi / (2 * (h : ℝ))) = Real.pi / 2 := by
        field_simp
      linarith

theorem nondegCos_fin_one (h : ℕ) (E : Fin 1 → Fin 1 → ℤ) (G : Matrix (Fin 1) (Fin 1) ℝ)
    (hE : 1 ≤ E 0 0 ∧ E 0 0 ≤ (h : ℤ) + 1) (hG : G 0 0 ≠ 0) : NondegCos h E G := by
  intro t ht
  rw [Matrix.det_fin_one, wt, Matrix.of_apply]
  refine mul_ne_zero ?_ hG
  apply ne_of_gt
  apply Real.cos_pos_of_mem_Ioo
  rw [Set.mem_Ioo]
  have hloZ : (1 : ℝ) ≤ (E 0 0 : ℝ) := by exact_mod_cast hE.1
  have hhiZ : (E 0 0 : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast hE.2
  let δ : ℝ := (E 0 0 : ℝ) - ((h : ℝ) + 2) / 2
  have hδlo : -((h : ℝ) / 2) ≤ δ := by
    have heq : -((h : ℝ) / 2) = (1 : ℝ) - ((h : ℝ) + 2) / 2 := by ring
    dsimp [δ]
    linarith
  have hδhi : δ ≤ (h : ℝ) / 2 := by
    have heq : (h : ℝ) / 2 = (h : ℝ) + 1 - ((h : ℝ) + 2) / 2 := by ring
    dsimp [δ]
    linarith
  have habsδ : |δ| ≤ (h : ℝ) / 2 := abs_le.mpr ⟨hδlo, hδhi⟩
  have hdenpos : (0 : ℝ) < (h : ℝ) + 2 := by linarith
  have hfrac : (h : ℝ) / ((h : ℝ) + 2) < 1 := by
    rw [div_lt_one hdenpos]
    linarith
  have hprod : Real.pi / ((h : ℝ) + 2) * ((h : ℝ) / 2) < Real.pi / 2 := by
    have heq : Real.pi / ((h : ℝ) + 2) * ((h : ℝ) / 2) =
        (Real.pi / 2) * ((h : ℝ) / ((h : ℝ) + 2)) := by ring
    rw [heq]
    have : (Real.pi / 2) * ((h : ℝ) / ((h : ℝ) + 2)) < (Real.pi / 2) * 1 :=
      mul_lt_mul_of_pos_left hfrac (div_pos Real.pi_pos (by norm_num))
    simpa using this
  have habs : |t * δ| < Real.pi / 2 := by
    calc
      |t * δ| = t * |δ| := by rw [abs_mul, abs_of_nonneg ht.1]
      _ ≤ t * ((h : ℝ) / 2) := mul_le_mul_of_nonneg_left habsδ ht.1
      _ ≤ (Real.pi / ((h : ℝ) + 2)) * ((h : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right ht.2 (div_nonneg (Nat.cast_nonneg h) (by norm_num))
      _ < Real.pi / 2 := hprod
  exact abs_lt.mp habs

end Single

section TriCos

/-- the cosine clock is the sine arc at `(s, δ) = (t, π/2 - t h/2)`. -/
theorem arc_clock (h : ℕ) (t : ℝ) (e : ℤ) :
    arc t (Real.pi / 2 - t * (h : ℝ) / 2) e = Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2)) := by
  unfold arc
  have harg : t * ((e : ℝ) - 1) + (Real.pi / 2 - t * (h : ℝ) / 2) =
      t * ((e : ℝ) - ((h : ℝ) + 2) / 2) + Real.pi / 2 := by ring
  rw [harg, Real.sin_add_pi_div_two]

/-- for `0 < t` with `t h < π` the point `(t, π/2 - t h/2)` lies in TRI's triangle. -/
theorem inTri_clock (h : ℕ) (t : ℝ) (ht : 0 < t) (hth : t * (h : ℝ) < Real.pi) :
    InTri h t (Real.pi / 2 - t * (h : ℝ) / 2) := by
  unfold InTri
  refine ⟨ht, ?_, ?_⟩
  · linarith [hth, Real.pi_pos]
  · linarith [hth]

/-- TRI with `det G ≠ 0` gives `det(cos(t(E - (h+2)/2)) ∘ G) ≠ 0` for `0 ≤ t`, `t h < π`
(that is, on `[0, π/h)`; every `t ≥ 0` when `h = 0`). -/
theorem nondeg_lt_corner_of_tri (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.det ≠ 0) (hT : Tri h E G) (t : ℝ) (ht : 0 ≤ t) (hth : t * (h : ℝ) < Real.pi) :
    (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det ≠ 0 := by
  by_cases ht0 : t = 0
  · subst ht0
    have hmat : wt (fun e => Real.cos (0 * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G = G := by
      ext i j
      simp [wt, Matrix.of_apply, Real.cos_zero]
    rw [hmat]
    exact hG
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hsign := hT t (Real.pi / 2 - t * (h : ℝ) / 2) (inTri_clock h t htpos hth)
    have hφ : arc t (Real.pi / 2 - t * (h : ℝ) / 2) =
        (fun e : ℤ => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) := by
      funext e
      exact arc_clock h t e
    rw [hφ] at hsign
    intro hz
    rw [hz, sign_zero] at hsign
    exact hG (sign_eq_zero_iff.mp hsign.symm)

theorem nondegCos_of_tri (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.det ≠ 0) (hT : Tri h E G) : NondegCos h E G := by
  intro t ht
  refine nondeg_lt_corner_of_tri h E G hG hT t ht.1 ?_
  have hpos : (0 : ℝ) < (h : ℝ) + 2 := by linarith
  have hfrac : (h : ℝ) / ((h : ℝ) + 2) < 1 := by
    rw [div_lt_one hpos]
    linarith
  have hscale : Real.pi * ((h : ℝ) / ((h : ℝ) + 2)) < Real.pi := by
    simpa using mul_lt_mul_of_pos_left hfrac Real.pi_pos
  have hle : t * (h : ℝ) ≤ Real.pi * ((h : ℝ) / ((h : ℝ) + 2)) := by
    have h1 : t * (h : ℝ) ≤ Real.pi / ((h : ℝ) + 2) * (h : ℝ) :=
      mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg h)
    have h2 : Real.pi / ((h : ℝ) + 2) * (h : ℝ) =
        Real.pi * ((h : ℝ) / ((h : ℝ) + 2)) := by ring
    linarith
  linarith

end TriCos

end HXT202
