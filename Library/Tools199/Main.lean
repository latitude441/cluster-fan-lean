/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.Filter.AtTopBot.Field

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT199

open Filter Topology

/-! ## The definitions -/
section Defs

/-- the lifts extended by `α_(j+d+1) = α_j + 2π`. `α (j+1)`,
and `α 0 + 2π` for the last gap `j = d`. -/
noncomputable def gapEnd {d : ℕ} (α : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  if h : (j : ℕ) + 1 < d + 1 then α ⟨(j : ℕ) + 1, h⟩ else α 0 + 2 * Real.pi

noncomputable def secF {d : ℕ} (α p : Fin (d + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k, p k * Real.cot ((t - α k) / 2)

/--
For strictly increasing points `α` in one turn (`α_d < α_0 + 2π`), positive weights `p` and every real `y`, there is a
root `t j` of `F = y` in every gap `(α j, gapEnd α j)`. -/
def SecularInterlace : Prop :=
  ∀ (d : ℕ) (α p : Fin (d + 1) → ℝ) (y : ℝ), StrictMono α → α (Fin.last d) < α 0 + 2 * Real.pi →
    (∀ k, 0 < p k) →
    ∃ t : Fin (d + 1) → ℝ, ∀ j, α j < t j ∧ t j < gapEnd α j ∧ secF α p (t j) = y

end Defs

section Gap

lemma two_pos : (0 : ℝ) < 2 := by norm_num

lemma gapEnd_succ {d : ℕ} (α : Fin (d + 1) → ℝ) (j : Fin (d + 1))
    (h : (j : ℕ) + 1 < d + 1) : gapEnd α j = α ⟨(j : ℕ) + 1, h⟩ := by
  unfold gapEnd
  split
  · next h' => rfl
  · next h' => exact (h' h).elim

lemma gapEnd_last {d : ℕ} (α : Fin (d + 1) → ℝ) (j : Fin (d + 1))
    (h : ¬ (j : ℕ) + 1 < d + 1) : gapEnd α j = α 0 + 2 * Real.pi := by
  unfold gapEnd
  split
  · next h' => exact (h h').elim
  · rfl

lemma eq_last_of_not_succ {d : ℕ} {j : Fin (d + 1)} (h : ¬ (j : ℕ) + 1 < d + 1) :
    j = Fin.last d := by
  apply Fin.ext
  have hlt : (j : ℕ) < d + 1 := j.isLt
  simp [Fin.last]
  omega

lemma alpha_bounds {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α) (k : Fin (d + 1)) :
    α 0 ≤ α k ∧ α k ≤ α (Fin.last d) :=
  ⟨hα.monotone (Fin.zero_le k), hα.monotone (Fin.le_last k)⟩

lemma t_lt_turn {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j : Fin (d + 1)) {t : ℝ}
    (ht : t < gapEnd α j) : t < α 0 + 2 * Real.pi := by
  by_cases h : (j : ℕ) + 1 < d + 1
  · rw [gapEnd_succ α j h] at ht
    have hle : α ⟨(j : ℕ) + 1, h⟩ ≤ α (Fin.last d) := (alpha_bounds α hα _).2
    linarith [hlast]
  · rw [gapEnd_last α j h] at ht
    exact ht

lemma half_open {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j k : Fin (d + 1)) {t : ℝ}
    (ht1 : α j < t) (ht2 : t < gapEnd α j) :
    (0 < (t - α k) / 2 ∧ (t - α k) / 2 < Real.pi) ∨
      (-Real.pi < (t - α k) / 2 ∧ (t - α k) / 2 < 0) := by
  have htpi : t < α 0 + 2 * Real.pi := t_lt_turn α hα hlast j ht2
  have hak := alpha_bounds α hα k
  by_cases hk : k ≤ j
  · left
    have hle : α k ≤ α j := hα.monotone hk
    have hpos : 0 < t - α k := by linarith
    have hlt : t - α k < 2 * Real.pi := by linarith [hak.1]
    refine ⟨div_pos hpos two_pos, ?_⟩
    rw [div_lt_iff₀ two_pos]
    linarith
  · right
    have hjk : j < k := lt_of_not_ge hk
    have hkn : (j : ℕ) < (k : ℕ) := (Fin.lt_def).mp hjk
    have hsucc : (j : ℕ) + 1 < d + 1 := by
      have := k.isLt
      omega
    have hb : gapEnd α j = α ⟨(j : ℕ) + 1, hsucc⟩ := gapEnd_succ α j hsucc
    have hle : α ⟨(j : ℕ) + 1, hsucc⟩ ≤ α k := by
      apply hα.monotone
      rw [Fin.le_iff_val_le_val]
      simp
      omega
    have hneg : t - α k < 0 := by linarith
    have hgt : -2 * Real.pi < t - α k := by
      have hup : α k < α 0 + 2 * Real.pi := by linarith [hak.2, hlast]
      have hlow : α 0 < t := by
        have haj : α 0 ≤ α j := (alpha_bounds α hα j).1
        linarith
      linarith
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ two_pos]
      linarith
    · rw [div_lt_iff₀ two_pos]
      linarith

lemma sin_half_ne {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j : Fin (d + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (α j) (gapEnd α j)) (k : Fin (d + 1)) :
    Real.sin ((t - α k) / 2) ≠ 0 := by
  rcases half_open α hα hlast j k ht.1 ht.2 with ⟨h0, hpi⟩ | ⟨hmpi, h0⟩
  · exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt h0 hmpi).ne

lemma half_at_left {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j k : Fin (d + 1)) (hk : k ≠ j) :
    (0 < (α j - α k) / 2 ∧ (α j - α k) / 2 < Real.pi) ∨
      (-Real.pi < (α j - α k) / 2 ∧ (α j - α k) / 2 < 0) := by
  by_cases hkj : k < j
  · left
    have hpos : 0 < α j - α k := sub_pos.mpr (hα hkj)
    have hlt : α j - α k < 2 * Real.pi := by
      have hak := (alpha_bounds α hα k).1
      have haj := (alpha_bounds α hα j).2
      linarith [hlast]
    refine ⟨div_pos hpos two_pos, ?_⟩
    rw [div_lt_iff₀ two_pos]
    linarith
  · right
    have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hkj) hk.symm
    have hneg : α j - α k < 0 := sub_neg.mpr (hα hjk)
    have hgt : -2 * Real.pi < α j - α k := by
      have hup : α k < α 0 + 2 * Real.pi := by
        linarith [(alpha_bounds α hα k).2, hlast]
      have hlow : α 0 ≤ α j := (alpha_bounds α hα j).1
      linarith
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ two_pos]
      linarith
    · rw [div_lt_iff₀ two_pos]
      linarith

lemma sin_left_ne {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j k : Fin (d + 1)) (hk : k ≠ j) :
    Real.sin ((α j - α k) / 2) ≠ 0 := by
  rcases half_at_left α hα hlast j k hk with ⟨h0, hpi⟩ | ⟨hmpi, h0⟩
  · exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt h0 hmpi).ne

lemma half_at_right_inner {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j : Fin (d + 1))
    (h : (j : ℕ) + 1 < d + 1) (k : Fin (d + 1))
    (hk : k ≠ ⟨(j : ℕ) + 1, h⟩) :
    (0 < (α ⟨(j : ℕ) + 1, h⟩ - α k) / 2 ∧ (α ⟨(j : ℕ) + 1, h⟩ - α k) / 2 < Real.pi) ∨
      (-Real.pi < (α ⟨(j : ℕ) + 1, h⟩ - α k) / 2 ∧ (α ⟨(j : ℕ) + 1, h⟩ - α k) / 2 < 0) := by
  let pole : Fin (d + 1) := ⟨(j : ℕ) + 1, h⟩
  by_cases hkp : k < pole
  · left
    have hpos : 0 < α pole - α k := sub_pos.mpr (hα hkp)
    have hlt : α pole - α k < 2 * Real.pi := by
      linarith [(alpha_bounds α hα k).1, (alpha_bounds α hα pole).2, hlast]
    refine ⟨div_pos hpos two_pos, ?_⟩
    rw [div_lt_iff₀ two_pos]
    linarith
  · right
    have hpk : pole < k := lt_of_le_of_ne (le_of_not_gt hkp) hk.symm
    have hneg : α pole - α k < 0 := sub_neg.mpr (hα hpk)
    have hgt : -2 * Real.pi < α pole - α k := by
      linarith [(alpha_bounds α hα k).2, (alpha_bounds α hα pole).1, hlast]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ two_pos]
      linarith
    · rw [div_lt_iff₀ two_pos]
      linarith

lemma sin_right_inner_ne {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j : Fin (d + 1))
    (h : (j : ℕ) + 1 < d + 1) (k : Fin (d + 1)) (hk : k ≠ ⟨(j : ℕ) + 1, h⟩) :
    Real.sin ((α ⟨(j : ℕ) + 1, h⟩ - α k) / 2) ≠ 0 := by
  rcases half_at_right_inner α hα hlast j h k hk with ⟨h0, hpi⟩ | ⟨hmpi, h0⟩
  · exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt h0 hmpi).ne

lemma sin_right_last_ne {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) {k : Fin (d + 1)} (hk : k ≠ 0) :
    Real.sin (((α 0 + 2 * Real.pi) - α k) / 2) ≠ 0 := by
  have hk0 : (0 : Fin (d + 1)) < k := Fin.pos_iff_ne_zero.mpr hk
  have hpos : 0 < α 0 + 2 * Real.pi - α k := by
    linarith [(alpha_bounds α hα k).2, hlast]
  have hlt : α 0 + 2 * Real.pi - α k < 2 * Real.pi := by
    have : α 0 < α k := hα hk0
    linarith
  have h0 : 0 < (α 0 + 2 * Real.pi - α k) / 2 := div_pos hpos two_pos
  have hpi : (α 0 + 2 * Real.pi - α k) / 2 < Real.pi := by
    rw [div_lt_iff₀ two_pos]
    linarith
  exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'

lemma continuousAt_term (c a t0 : ℝ) (hs : Real.sin ((t0 - a) / 2) ≠ 0) :
    ContinuousAt (fun t : ℝ => c * Real.cot ((t - a) / 2)) t0 := by
  have hsub : Continuous fun t : ℝ => (t - a) / 2 :=
    (continuous_id.sub continuous_const).div_const 2
  have hsin : ContinuousAt (fun t => Real.sin ((t - a) / 2)) t0 :=
    (Real.continuous_sin.comp hsub).continuousAt
  have hcos : ContinuousAt (fun t => Real.cos ((t - a) / 2)) t0 :=
    (Real.continuous_cos.comp hsub).continuousAt
  have hdiv : ContinuousAt (fun t => Real.cos ((t - a) / 2) / Real.sin ((t - a) / 2)) t0 :=
    hcos.div hsin hs
  have hc : ContinuousAt (fun _ : ℝ => c) t0 := continuousAt_const
  refine (hc.mul hdiv).congr ?_
  filter_upwards with t
  simp [Pi.mul_apply, Real.cot_eq_cos_div_sin]

lemma tendsto_cot_gt : Tendsto Real.cot (𝓝[>] (0 : ℝ)) atTop := by
  have hsin_nhds : Tendsto Real.sin (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sin_zero] using (Real.continuous_sin.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hsin_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < Real.sin x := by
    have hpi : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < Real.pi := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.pi_pos)] with x hx
      simpa [Set.mem_Iio] using hx
    filter_upwards [self_mem_nhdsWithin, hpi] with x hx hlt
    exact Real.sin_pos_of_pos_of_lt_pi hx hlt
  have hsin : Tendsto Real.sin (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    (tendsto_nhdsWithin_iff).2 ⟨hsin_nhds, hsin_pos⟩
  have hinv : Tendsto (fun x => (Real.sin x)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin
  have hcos : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Real.cos_zero] using (Real.continuous_cos.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun x => Real.cos x * (Real.sin x)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hcos.pos_mul_atTop one_pos hinv
  exact Tendsto.congr' (by
    filter_upwards with x
    rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]) hmul

lemma tendsto_cot_lt : Tendsto Real.cot (𝓝[<] (0 : ℝ)) atBot := by
  have hsin_nhds : Tendsto Real.sin (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sin_zero] using (Real.continuous_sin.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hsin_neg : ∀ᶠ x in 𝓝[<] (0 : ℝ), Real.sin x < 0 := by
    have hpi : ∀ᶠ x in 𝓝[<] (0 : ℝ), -Real.pi < x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (neg_neg_of_pos Real.pi_pos))] with x hx
      simpa [Set.mem_Ioi] using hx
    filter_upwards [self_mem_nhdsWithin, hpi] with x hx hlt
    exact Real.sin_neg_of_neg_of_neg_pi_lt hx hlt
  have hsin : Tendsto Real.sin (𝓝[<] (0 : ℝ)) (𝓝[<] 0) :=
    (tendsto_nhdsWithin_iff).2 ⟨hsin_nhds, hsin_neg⟩
  have hinv : Tendsto (fun x => (Real.sin x)⁻¹) (𝓝[<] (0 : ℝ)) atBot :=
    tendsto_inv_nhdsLT_zero.comp hsin
  have hcos : Tendsto Real.cos (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    simpa [Real.cos_zero] using (Real.continuous_cos.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun x => Real.cos x * (Real.sin x)⁻¹) (𝓝[<] (0 : ℝ)) atBot :=
    hcos.pos_mul_atBot one_pos hinv
  exact Tendsto.congr' (by
    filter_upwards with x
    rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]) hmul

lemma tendsto_cot_pi : Tendsto Real.cot (𝓝[<] Real.pi) atBot := by
  have hsin_nhds : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝 0) := by
    simpa [Real.sin_pi] using (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds
  have hsin_pos : ∀ᶠ x in 𝓝[<] Real.pi, 0 < Real.sin x := by
    have hpos : ∀ᶠ x in 𝓝[<] Real.pi, 0 < x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds Real.pi_pos)] with x hx
      simpa [Set.mem_Ioi] using hx
    filter_upwards [hpos, self_mem_nhdsWithin] with x hx0 hxlt
    exact Real.sin_pos_of_pos_of_lt_pi hx0 hxlt
  have hsin : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) :=
    (tendsto_nhdsWithin_iff).2 ⟨hsin_nhds, hsin_pos⟩
  have hinv : Tendsto (fun x => (Real.sin x)⁻¹) (𝓝[<] Real.pi) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin
  have hcos : Tendsto Real.cos (𝓝[<] Real.pi) (𝓝 (-1)) := by
    simpa [Real.cos_pi] using (Real.continuous_cos.tendsto Real.pi).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun x => (Real.sin x)⁻¹ * Real.cos x) (𝓝[<] Real.pi) atBot :=
    hinv.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) hcos
  exact Tendsto.congr' (by
    filter_upwards with x
    rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv, mul_comm]) hmul

lemma tendsto_half_gt (a : ℝ) : Tendsto (fun t : ℝ => (t - a) / 2) (𝓝[>] a) (𝓝[>] 0) := by
  have hcont : Continuous fun t : ℝ => (t - a) / 2 :=
    (continuous_id.sub continuous_const).div_const 2
  have h0 : (a - a) / 2 = 0 := by ring
  have hnhds : Tendsto (fun t : ℝ => (t - a) / 2) (𝓝 a) (𝓝 0) := by
    simpa [h0] using hcont.tendsto a
  have hpos : ∀ᶠ t in 𝓝[>] a, 0 < (t - a) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht
    exact div_pos (sub_pos.mpr ht) two_pos
  exact (tendsto_nhdsWithin_iff).2 ⟨hnhds.mono_left nhdsWithin_le_nhds, hpos⟩

lemma tendsto_half_lt (a : ℝ) : Tendsto (fun t : ℝ => (t - a) / 2) (𝓝[<] a) (𝓝[<] 0) := by
  have hcont : Continuous fun t : ℝ => (t - a) / 2 :=
    (continuous_id.sub continuous_const).div_const 2
  have h0 : (a - a) / 2 = 0 := by ring
  have hnhds : Tendsto (fun t : ℝ => (t - a) / 2) (𝓝 a) (𝓝 0) := by
    simpa [h0] using hcont.tendsto a
  have hneg : ∀ᶠ t in 𝓝[<] a, (t - a) / 2 < 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Iio] at ht
    rw [div_lt_iff₀ two_pos]
    linarith
  exact (tendsto_nhdsWithin_iff).2 ⟨hnhds.mono_left nhdsWithin_le_nhds, hneg⟩

lemma tendsto_half_pi (a : ℝ) :
    Tendsto (fun t : ℝ => (t - a) / 2) (𝓝[<] (a + 2 * Real.pi)) (𝓝[<] Real.pi) := by
  have hb : ((a + 2 * Real.pi) - a) / 2 = Real.pi := by ring
  have hcont : Continuous fun t : ℝ => (t - a) / 2 :=
    (continuous_id.sub continuous_const).div_const 2
  have hnhds : Tendsto (fun t : ℝ => (t - a) / 2) (𝓝 (a + 2 * Real.pi)) (𝓝 Real.pi) := by
    simpa [hb] using hcont.tendsto (a + 2 * Real.pi)
  have hlt : ∀ᶠ t in 𝓝[<] (a + 2 * Real.pi), (t - a) / 2 < Real.pi := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Iio] at ht
    rw [div_lt_iff₀ two_pos]
    linarith
  exact (tendsto_nhdsWithin_iff).2 ⟨hnhds.mono_left nhdsWithin_le_nhds, hlt⟩

lemma tendsto_sum_atTop {ι : Type*} [Fintype ι] [DecidableEq ι] (pole : ι) (f : ι → ℝ → ℝ)
    (l : Filter ℝ) {c : ℝ} (hp : Tendsto (f pole) l atTop)
    (hr : Tendsto (fun t => ∑ k ∈ Finset.univ.erase pole, f k t) l (𝓝 c)) :
    Tendsto (fun t => ∑ k, f k t) l atTop := by
  rw [tendsto_atTop]
  intro M
  have hsplit : ∀ t, ∑ k, f k t = f pole t + ∑ k ∈ Finset.univ.erase pole, f k t :=
    fun t => (Finset.add_sum_erase Finset.univ (fun k => f k t) (Finset.mem_univ pole)).symm
  filter_upwards [(tendsto_atTop.mp hp) (M - (c - 1)),
    hr.eventually (Ioi_mem_nhds (by linarith : c - 1 < c))] with t hpt hrt
  rw [hsplit]
  linarith

lemma tendsto_sum_atBot {ι : Type*} [Fintype ι] [DecidableEq ι] (pole : ι) (f : ι → ℝ → ℝ)
    (l : Filter ℝ) {c : ℝ} (hp : Tendsto (f pole) l atBot)
    (hr : Tendsto (fun t => ∑ k ∈ Finset.univ.erase pole, f k t) l (𝓝 c)) :
    Tendsto (fun t => ∑ k, f k t) l atBot := by
  rw [tendsto_atBot]
  intro M
  have hsplit : ∀ t, ∑ k, f k t = f pole t + ∑ k ∈ Finset.univ.erase pole, f k t :=
    fun t => (Finset.add_sum_erase Finset.univ (fun k => f k t) (Finset.mem_univ pole)).symm
  filter_upwards [(tendsto_atBot.mp hp) (M - (c + 1)),
    hr.eventually (Iio_mem_nhds (by linarith : c < c + 1))] with t hpt hrt
  rw [hsplit]
  linarith

lemma rest_tendsto_left {d : ℕ} (α p : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j : Fin (d + 1)) :
    Tendsto (fun t => ∑ k ∈ Finset.univ.erase j, p k * Real.cot ((t - α k) / 2))
      (𝓝[>] (α j))
      (𝓝 (∑ k ∈ Finset.univ.erase j, p k * Real.cot ((α j - α k) / 2))) := by
  refine tendsto_finsetSum (Finset.univ.erase j) ?_
  intro k hk
  have hne := sin_left_ne α hα hlast j k (Finset.mem_erase.mp hk).1
  exact (continuousAt_term (p k) (α k) (α j) hne).tendsto.mono_left nhdsWithin_le_nhds

/-- The gap is a nonempty open interval. -/
theorem gap_lt {d : ℕ} (α : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j : Fin (d + 1)) :
    α j < gapEnd α j := by
  unfold gapEnd
  split
  · next h =>
      apply hα
      rw [Fin.lt_def]
      exact Nat.lt_succ_self _
  · next h =>
      rw [eq_last_of_not_succ h]
      exact hlast

/-- `F` is continuous on each gap. -/
theorem secF_continuousOn {d : ℕ} (α p : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (j : Fin (d + 1)) :
    ContinuousOn (secF α p) (Set.Ioo (α j) (gapEnd α j)) := by
  unfold secF
  refine continuousOn_finsetSum Finset.univ fun k _ => ?_
  have hsub : Continuous fun t : ℝ => (t - α k) / 2 :=
    (continuous_id.sub continuous_const).div_const 2
  have hsin : ContinuousOn (fun t => Real.sin ((t - α k) / 2))
      (Set.Ioo (α j) (gapEnd α j)) :=
    Real.continuous_sin.comp_continuousOn hsub.continuousOn
  have hcos : ContinuousOn (fun t => Real.cos ((t - α k) / 2))
      (Set.Ioo (α j) (gapEnd α j)) :=
    Real.continuous_cos.comp_continuousOn hsub.continuousOn
  have hne : ∀ t ∈ Set.Ioo (α j) (gapEnd α j), Real.sin ((t - α k) / 2) ≠ 0 :=
    fun t ht => sin_half_ne α hα hlast j ht k
  have hc : ContinuousOn (fun _ : ℝ => p k) (Set.Ioo (α j) (gapEnd α j)) :=
    continuousOn_const
  refine (hc.mul (hcos.div hsin hne)).congr ?_
  intro t _
  simp [Pi.mul_apply, Real.cot_eq_cos_div_sin]

/-- `F → +∞` at the left end of each gap. -/
theorem secF_tendsto_left {d : ℕ} (α p : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (hp : ∀ k, 0 < p k) (j : Fin (d + 1)) :
    Tendsto (secF α p) (𝓝[>] (α j)) atTop := by
  unfold secF
  exact tendsto_sum_atTop j (fun k t => p k * Real.cot ((t - α k) / 2)) (𝓝[>] (α j))
    ((tendsto_cot_gt.comp (tendsto_half_gt (α j))).const_mul_atTop (hp j))
    (rest_tendsto_left α p hα hlast j)

/-- `F → -∞` at the right end of each gap. -/
theorem secF_tendsto_right {d : ℕ} (α p : Fin (d + 1) → ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (hp : ∀ k, 0 < p k) (j : Fin (d + 1)) :
    Tendsto (secF α p) (𝓝[<] (gapEnd α j)) atBot := by
  unfold secF
  by_cases h : (j : ℕ) + 1 < d + 1
  · have hb : gapEnd α j = α ⟨(j : ℕ) + 1, h⟩ := gapEnd_succ α j h
    rw [hb]
    let pole : Fin (d + 1) := ⟨(j : ℕ) + 1, h⟩
    exact tendsto_sum_atBot pole (fun k t => p k * Real.cot ((t - α k) / 2)) (𝓝[<] (α pole))
      ((tendsto_cot_lt.comp (tendsto_half_lt (α pole))).const_mul_atBot (hp pole))
      (tendsto_finsetSum (Finset.univ.erase pole) (fun k hk => by
        have hne := sin_right_inner_ne α hα hlast j h k (Finset.mem_erase.mp hk).1
        exact (continuousAt_term (p k) (α k) (α pole) hne).tendsto.mono_left nhdsWithin_le_nhds))
  · have hb : gapEnd α j = α 0 + 2 * Real.pi := gapEnd_last α j h
    rw [hb]
    exact tendsto_sum_atBot (0 : Fin (d + 1))
      (fun k t => p k * Real.cot ((t - α k) / 2)) (𝓝[<] (α 0 + 2 * Real.pi))
      ((tendsto_cot_pi.comp (tendsto_half_pi (α 0))).const_mul_atBot (hp 0))
      (tendsto_finsetSum (Finset.univ.erase (0 : Fin (d + 1))) (fun k hk => by
        have hne := sin_right_last_ne α hα hlast (Finset.mem_erase.mp hk).1
        exact (continuousAt_term (p k) (α k) (α 0 + 2 * Real.pi) hne).tendsto.mono_left
          nhdsWithin_le_nhds))

theorem secular_gap {d : ℕ} (α p : Fin (d + 1) → ℝ) (y : ℝ) (hα : StrictMono α)
    (hlast : α (Fin.last d) < α 0 + 2 * Real.pi) (hp : ∀ k, 0 < p k) (j : Fin (d + 1)) :
    ∃ t, α j < t ∧ t < gapEnd α j ∧ secF α p t = y := by
  have hab : α j < gapEnd α j := gap_lt α hα hlast j
  have hs : (Set.Ioo (α j) (gapEnd α j)).Nonempty := by
    refine ⟨(α j + gapEnd α j) / 2, ?_⟩
    rw [Set.mem_Ioo]
    constructor <;> linarith [hab]
  have hsurj : Set.SurjOn (secF α p) (Set.Ioo (α j) (gapEnd α j)) Set.univ :=
    ContinuousOn.surjOn_of_tendsto' hs (secF_continuousOn α p hα hlast j)
      ((tendsto_comp_coe_Ioo_atBot hab).2 (secF_tendsto_left α p hα hlast hp j))
      ((tendsto_comp_coe_Ioo_atTop hab).2 (secF_tendsto_right α p hα hlast hp j))
  obtain ⟨t, ht, hy⟩ := hsurj (Set.mem_univ y)
  exact ⟨t, ht.1, ht.2, hy⟩

end Gap

section Named

theorem secularInterlace : SecularInterlace := by
  unfold SecularInterlace
  intro d α p y hα hlast hp
  classical
  refine ⟨fun j => (secular_gap α p y hα hlast hp j).choose, ?_⟩
  intro j
  exact (secular_gap α p y hα hlast hp j).choose_spec

end Named

end HXT199
