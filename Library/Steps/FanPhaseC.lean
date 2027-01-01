/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.FanPhaseA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! The sign law with a phase `τ ≥ 0`, for the gallery of a pair of clusters of period `mh + 2`, `m ≥ 2`; the whole triangle of angles. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace FANPHASE

open Finset MGAL SGAL SGAL.Gal

/-- the data of two costs for a real `k`: `f2 = f1 + k f1(t+1)` and `f2 + k f2(t-1) = ν f1` -/
structure Prf {V : Type} [AddCommGroup V] [Module ℝ V] (G : Gal V) (f0 f1 f2 : ℤ → ℤ → V → ℝ) (k ν δ K0 : ℝ) : Prop where
  hν : 0 < ν
  hδ : 0 < δ
  hK : 0 ≤ K0
  sl1 : ∀ t, G.Slack t (f1 t)
  sl2 : ∀ t, G.Slack t (f2 t)
  hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0
  lo0 : ∀ t a, a ∈ G.Fr t → f1 (t + 1) t a = 0
  e1 : ∀ t s a, f2 t s a + k * f2 (t - 1) s a = ν * f1 t s a
  e2 : ∀ t s a, f1 t s a + k * f1 (t + 1) s a = f2 t s a
  n1 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → 0 ≤ f1 (t + 1) s a
  n2 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → 0 ≤ f2 (t - 1) s a
  lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f1 t s a
  cmp : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K0 * f0 t s a

section Costs
open SGINST FUSSK F1 F16 F74
open HXT190 (gT frameB posSys)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- for a root `η` of `sin((h+1)η) + k sin(hη)` the second profile is a positive multiple of the reversed first one -/
theorem g2_refl {h : ℕ} {k η : ℝ} (hr : Real.sin (((h : ℝ) + 1) * η) + k * Real.sin (h * η) = 0) (j : ℤ) :
    g2 k η j * Real.sin (h * η) = Real.sin η * Real.sin (((h : ℝ) + 1 - j) * η) := by
  unfold g2
  have e : k * Real.sin (h * η) = -Real.sin (((h : ℝ) + 1) * η) := by linarith
  have h1 : (Real.sin (j * η) + k * Real.sin (((j : ℝ) - 1) * η)) * Real.sin (h * η)
      = Real.sin (j * η) * Real.sin (h * η) + (k * Real.sin (h * η)) * Real.sin (((j : ℝ) - 1) * η) := by ring
  rw [h1, e, show ((h : ℝ) + 1) * η = h * η + η by ring, show ((j : ℝ) - 1) * η = j * η - η by ring,
    show ((h : ℝ) + 1 - j) * η = h * η + η - j * η by ring, Real.sin_sub (h * η + η), Real.sin_sub, Real.sin_add, Real.cos_add]
  have := Real.sin_sq_add_cos_sq η
  linear_combination (-(Real.sin (j * η) * Real.sin (h * η))) * this

include hM in
/-- the two costs, for each real `k` with a root `η` of `sin((h+1)η) + k sin(hη)` in `(0, π/h)` -/
theorem prf {k η : ℝ} (h0 : 0 < η) (h1 : η < Real.pi / χ.order) (hr : Real.sin (((χ.order : ℝ) + 1) * η) + k * Real.sin (χ.order * η) = 0) :
    ∃ (v v' : B → ℝ) (m0 δ0 Δ0 δ K0 : ℝ), SGAL.Cost (gal cs χ hM) (clk cs χ v') m0 δ0 Δ0 ∧
      Prf (gal cs χ hM) (clk cs χ v') (cst cs χ v (g1 η)) (cst cs χ v (g2 k η)) k (1 + k ^ 2 + 2 * k * Real.cos η) δ K0 := by
  classical
  obtain ⟨v, hv, hper⟩ := perron cs χ hM
  have hclk := clock cs χ hM
  have : Nonempty B := hM.1
  have h2 : 2 ≤ χ.order := two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hhη : χ.order * η < Real.pi := by rwa [lt_div_iff₀ (by linarith), mul_comm] at h1
  have hs : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi h0 (by nlinarith)
  have hsh : 0 < Real.sin (χ.order * η) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hhη
  have hcos : Real.cos (Real.pi / (χ.order : ℝ)) ≤ Real.cos η :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (div_le_self hpi.le (by linarith)) h1.le
  have p1 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 < g1 η j := fun j a b => by
    have a' : (1 : ℝ) ≤ j := by exact_mod_cast a
    have b' : (j : ℝ) ≤ χ.order := by exact_mod_cast b
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have p2 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order + 1 → 0 ≤ g2 k η j := fun j a b => by
    have a' : (1 : ℝ) ≤ j := by exact_mod_cast a
    have b' : (j : ℝ) ≤ χ.order + 1 := by exact_mod_cast b
    have h5 : 0 ≤ g2 k η j * Real.sin (χ.order * η) := by
      rw [g2_refl hr]
      exact mul_nonneg hs.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) h0.le) (by nlinarith))
    exact nonneg_of_mul_nonneg_left h5 hsh
  obtain ⟨v', δ0, Δ0, hc⟩ := hclk
  have hs1 := slackG cs χ hM hv hper (g := g1 η) (g1_rec η) (fun j a b => (p1 j a b).le) hcos
  have hs2 := slackG cs χ hM hv hper (g := g2 k η) (g2_rec k η) (fun j a b => p2 j a (by omega)) hcos
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (univ : Finset B) v univ_nonempty
  obtain ⟨j0, hj0, hj1⟩ := Finset.exists_min_image (Finset.Icc (1 : ℤ) χ.order) (g1 η) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hj0
  have hj0p := p1 j0 hj0.1 hj0.2
  have hδ0 := hc.δpos
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => (hv i).le
  refine ⟨v, v', _, δ0, Δ0, v i0 * g1 η j0, (∑ i, v i) / δ0, hc, ⟨?_, mul_pos (hv i0) hj0p, div_nonneg hsum hδ0.le, hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := Real.sin_sq_add_cos_sq η
    have h6 : 0 < Real.sin η ^ 2 := by positivity
    nlinarith [sq_nonneg (k + Real.cos η)]
  · intro t a _
    rw [cst, gal_h, show t + (χ.order : ℤ) - t + 1 = (χ.order : ℤ) + 1 by ring]
    unfold g2
    push_cast
    rw [add_sub_cancel_right, hr, mul_zero]
  · intro t a _
    rw [cst, show t - (t + 1) + 1 = 0 by ring]; simp [g1]
  · intro t s a
    unfold cst
    rw [show s - (t - 1) + 1 = (s - t + 1) + 1 by ring]
    generalize s - t + 1 = j
    have h3 := g1_rec η j
    rw [g2_eq, g2_eq, add_sub_cancel_right]
    linear_combination (hgt cs χ v s a * k) * h3
  · intro t s a
    unfold cst
    rw [show s - (t + 1) + 1 = (s - t + 1) - 1 by ring, g2_eq]; ring
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, hgt_rt, show s - (t + 1) + 1 = s - t by ring]
    refine mul_nonneg (hv i).le ?_
    rcases eq_or_lt_of_le (sub_nonneg.2 h3) with e | e
    · rw [← e]; simp [g1]
    · exact (p1 _ (by omega) (by omega)).le
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, hgt_rt]
    exact mul_nonneg (hv i).le (p2 _ (by omega) (by omega))
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, hgt_rt]
    exact mul_le_mul (hi0 i (mem_univ i)) (hj1 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hj0p.le (hv i).le
  · intro t s a ha h3 h4
    have h5 := hc.lo t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    calc cst cs χ v (g1 η) t s (rt cs χ s i) = v i * g1 η (s - t + 1) := by rw [cst, hgt_rt]
      _ ≤ v i * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) (hv i).le
      _ = v i := mul_one _
      _ ≤ ∑ i, v i := Finset.single_le_sum (fun i _ => (hv i).le) (mem_univ i)
      _ = (∑ i, v i) / δ0 * δ0 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (div_nonneg hsum hδ0.le)

/-- the step of the first cost: `f1(t-1) + f1(t+1) = 2 cos η f1(t)` -/
theorem cst_step (v : B → ℝ) (η : ℝ) (t s : ℤ) (a : B →₀ ℝ) :
    cst cs χ v (g1 η) (t - 1) s a + cst cs χ v (g1 η) (t + 1) s a = 2 * Real.cos η * cst cs χ v (g1 η) t s a := by
  unfold cst
  rw [show s - (t - 1) + 1 = (s - t + 1) + 1 by ring, show s - (t + 1) + 1 = (s - t + 1) - 1 by ring]
  have h3 := g1_rec η (s - t + 1)
  linear_combination (hgt cs χ v s a) * h3

end Costs

section Cone
variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}
variable {L : ℤ} {ε : ℝ} {C D : ℤ → Finset V} {f f0 f1 f2 : ℤ → ℤ → V → ℝ} {κ ν : ℝ}

section
variable (H : Dat G L ε C D)
include H

theorem sglA {t s : ℤ} {r : V} {l : ℝ} (hl : 0 ≤ l) (h1 : t ≤ s) (h2 : s < t + G.h) (hr : r ∈ G.Fr s) (ha : Adm G L C D t r)
    (sl : ∀ t, G.Slack t (f2 t)) (hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0) :
    TG G L C D f2 (G.opA C (Pi.single t (l • r))) (l * f2 (t - 1) s r) := by
  rw [opA_single, map_smul]
  rcases step_back H.cov H.hε H.hL H.hC H.hD H.hl (sl (t - 1)) (hi0 (t - 1)) (s := s) (r := r) (by omega) (by omega) hr
    (by rwa [sub_add_cancel]) with ⟨rfl, h0⟩ | ⟨h3, hp⟩
  · rw [h0, smul_zero, Pi.single_zero, hi0 _ _ hr, mul_zero]; exact TG.zero
  · exact hp.toTG hl

theorem sglB {t s : ℤ} {r : V} {l : ℝ} (hl : 0 ≤ l) (h1 : t ≤ s) (h2 : s < t + G.h) (hr : r ∈ G.Fr s) (ha : Adm G L C D t r)
    (sl : ∀ t, G.Slack t (f1 t)) (lo0 : ∀ t a, a ∈ G.Fr t → f1 (t + 1) t a = 0) :
    TG G L C D f1 (G.opB D (Pi.single t (l • r))) (l * f1 (t + 1) s r) := by
  rw [opB_single, map_smul]
  rcases step_forw H.cov H.hε H.hL H.hC H.hD H.hl (sl (t + 1)) (lo0 t) h1 h2 hr ha with ⟨rfl, h0⟩ | ⟨h3, hp⟩
  · rw [h0, smul_zero, Pi.single_zero, lo0 _ _ hr, mul_zero]; exact TG.zero
  · exact hp.toTG hl

/-- one step with `A`: the second cost of `x` pays for `ν` times its first cost and for the second cost of `κ A x` -/
theorem spA (hκ : 0 ≤ κ) (sl : ∀ t, G.Slack t (f2 t)) (hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → ν * f1 t s a + κ * f2 (t - 1) s a ≤ f2 t s a) {x : ℤ → V} {w : ℝ}
    (hx : TG G L C D f2 x w) : ∃ u v, TG G L C D f1 x u ∧ TG G L C D f2 (κ • G.opA C x) v ∧ ν * u + v ≤ w := by
  induction hx with
  | zero => exact ⟨0, 0, TG.zero, by rw [map_zero, smul_zero]; exact TG.zero, by simp⟩
  | add x y w w' _ _ h1 h2 =>
    obtain ⟨u, v, a1, a2, a3⟩ := h1
    obtain ⟨u', v', b1, b2, b3⟩ := h2
    exact ⟨u + u', v + v', TG.add _ _ _ _ a1 b1, by rw [map_add, smul_add]; exact TG.add _ _ _ _ a2 b2, by rw [mul_add]; linarith⟩
  | mono x w w' _ h ih =>
    obtain ⟨u, v, a1, a2, a3⟩ := ih
    exact ⟨u, v, a1, a2, a3.trans h⟩
  | sgl t s r l hl h1 h2 hr ha =>
    refine ⟨l * f1 t s r, κ * (l * f2 (t - 1) s r), TG.sgl t s r l hl h1 h2 hr ha, (sglA H hl h1 h2 hr ha sl hi0).smul hκ, ?_⟩
    have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
    linarith

/-- one step with `B` -/
theorem spB (hκ : 0 ≤ κ) (sl : ∀ t, G.Slack t (f1 t)) (lo0 : ∀ t a, a ∈ G.Fr t → f1 (t + 1) t a = 0)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f2 t s a + κ * f1 (t + 1) s a ≤ f1 t s a) {x : ℤ → V} {w : ℝ}
    (hx : TG G L C D f1 x w) : ∃ u v, TG G L C D f2 x u ∧ TG G L C D f1 (κ • G.opB D x) v ∧ u + v ≤ w := by
  induction hx with
  | zero => exact ⟨0, 0, TG.zero, by rw [map_zero, smul_zero]; exact TG.zero, by simp⟩
  | add x y w w' _ _ h1 h2 =>
    obtain ⟨u, v, a1, a2, a3⟩ := h1
    obtain ⟨u', v', b1, b2, b3⟩ := h2
    exact ⟨u + u', v + v', TG.add _ _ _ _ a1 b1, by rw [map_add, smul_add]; exact TG.add _ _ _ _ a2 b2, by linarith⟩
  | mono x w w' _ h ih =>
    obtain ⟨u, v, a1, a2, a3⟩ := ih
    exact ⟨u, v, a1, a2, a3.trans h⟩
  | sgl t s r l hl h1 h2 hr ha =>
    refine ⟨l * f2 t s r, κ * (l * f1 (t + 1) s r), TG.sgl t s r l hl h1 h2 hr ha, (sglB H hl h1 h2 hr ha sl lo0).smul hκ, ?_⟩
    have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
    linarith

/-- one step with `A + B` -/
theorem spAB {μ : ℝ} (hμ : 0 ≤ μ) (sl : ∀ t, G.Slack t (f t)) (hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f t (t + G.h) a = 0)
    (lo0 : ∀ t a, a ∈ G.Fr t → f (t + 1) t a = 0) (e : ∀ t s a, f (t - 1) s a + f (t + 1) s a = μ * f t s a) {x : ℤ → V} {w : ℝ}
    (hx : TG G L C D f x w) : TG G L C D f (G.opA C x + G.opB D x) (μ * w) := by
  induction hx with
  | zero => rw [map_zero, map_zero, add_zero, mul_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 => rw [map_add, map_add, add_add_add_comm, mul_add]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hμ)
  | sgl t s r l hl h1 h2 hr ha =>
    refine TG.mono _ _ _ (TG.add _ _ _ _ (sglA H hl h1 h2 hr ha sl hi0) (sglB H hl h1 h2 hr ha sl lo0)) ?_
    have := e t s r
    rw [← mul_add, this]; exact le_of_eq (by ring)

theorem opA_nil (v : ℤ → V) (t : ℤ) : ((G.opA C : Module.End ℝ (ℤ → V)) ^ L.toNat) v t = 0 := by
  classical
  have hC := H.hC
  have hL := H.hL
  have key : ∀ n : ℕ, (n : ℤ) ≤ L → ∀ t s : ℤ, t ≤ s → s < t + n → ∀ a ∈ C s,
      G.B (G.X a) (((G.opA C : Module.End ℝ (ℤ → V)) ^ n) v t) = 0 := by
    intro n
    induction n with
    | zero => intro _ t s h1 h2; push_cast at h2; omega
    | succ n ih =>
      intro hn t s h1 h2 a ha
      push_cast at h2 hn
      rw [pow_succ', Module.End.mul_apply, opA_apply]
      rcases eq_or_lt_of_le h1 with rfl | h3
      · rw [X_pc (fun t => hC.sub t) (hC.sub _ ha), ite_eq_left ha]
      · rw [pc_apply, map_sub, ih (by omega) (t + 1) s (by omega) (by omega) a ha, map_sum, Finset.sum_eq_zero, sub_zero]
        intro α hα
        rw [map_smul, hC.van _ _ _ _ hα ha h3 (by omega), smul_zero]
  exact hC.span t _ fun s h1 h2 a ha => key _ (by omega) t s h1 (by omega) a ha

end

/-- the truncated series `1 + κT + ... + (κT)^(n-1)` -/
noncomputable def gs (T : Module.End ℝ (ℤ → V)) (κ : ℝ) : ℕ → Module.End ℝ (ℤ → V)
  | 0 => 0
  | n + 1 => LinearMap.id + gs T κ n ∘ₗ (κ • T)

theorem gs_succ (T : Module.End ℝ (ℤ → V)) (κ : ℝ) (n : ℕ) (x : ℤ → V) : gs T κ (n + 1) x = x + gs T κ n (κ • T x) := rfl

theorem gs_inv (T : Module.End ℝ (ℤ → V)) (κ : ℝ) : ∀ (n : ℕ) (z : ℤ → V), gs T κ n (z - κ • T z) = z - κ ^ n • (T ^ n) z
  | 0, z => by simp [gs]
  | n + 1, z => by
    have e : κ • T (z - κ • T z) = κ • T z - κ • T (κ • T z) := by rw [map_sub, smul_sub]
    rw [gs_succ, e, gs_inv T κ n (κ • T z), map_smul, smul_smul, pow_succ, pow_succ, Module.End.mul_apply]
    abel

theorem gs_loc (T : Module.End ℝ (ℤ → V)) (κ : ℝ) (hT : ∀ (t : ℤ) (x y : ℤ → V), (∀ u, t - 1 ≤ u → u ≤ t + 1 → x u = y u) → T x t = T y t) :
    ∀ (n : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - n ≤ u → u ≤ t + n → x u = y u) → gs T κ n x t = gs T κ n y t := by
  intro n
  induction n with
  | zero => intro t x y _; rfl
  | succ n ih =>
    intro t x y h
    push_cast at h
    rw [gs_succ, gs_succ, Pi.add_apply, Pi.add_apply, h t (by omega) (by omega)]
    congr 1
    refine ih t _ _ fun u h1 h2 => ?_
    rw [Pi.smul_apply, Pi.smul_apply, hT u x y fun v h3 h4 => h v (by omega) (by omega)]

theorem loc_powR (R : ℕ) (T : Module.End ℝ (ℤ → V)) (hT : ∀ (t : ℤ) (x y : ℤ → V), (∀ u, t - R ≤ u → u ≤ t + R → x u = y u) → T x t = T y t) :
    ∀ (r : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - (r * R : ℕ) ≤ u → u ≤ t + (r * R : ℕ) → x u = y u) → (T ^ r) x t = (T ^ r) y t := by
  intro r
  induction r with
  | zero => intro t x y h; simpa using h t (by simp) (by simp)
  | succ r ih =>
    intro t x y h
    rw [show ((r + 1) * R : ℕ) = r * R + R by ring] at h
    push_cast at h ih
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact hT t _ _ fun u h1 h2 => ih u x y fun v h3 h4 => h v (by omega) (by omega)

variable (H : Dat G L ε C D)
include H

/-- `MGAL.grow` for an operator with the radius `R` -/
theorem growR (R : ℕ) (hR : 1 ≤ R) (T : Module.End ℝ (ℤ → V))
    (hT : ∀ (t : ℤ) (x y : ℤ → V), (∀ u, t - R ≤ u → u ≤ t + R → x u = y u) → T x t = T y t)
    {δ m0 μ K : ℝ} (hd : 0 < δ) (lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f t s a) (hm0 : 0 ≤ m0) (hm : m0 < μ)
    (hcon : ∀ x w, TG G L C D f x w → TG G L C D f (T x) (m0 * w)) (hK0 : 0 ≤ K)
    (hsd : ∀ j < G.h, ∀ τ, ∀ b ∈ Ed C D τ, TG G L C D f (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b)) K)
    (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (q : ℤ → V → ℝ) (Kq : ℝ) (hq : ∀ t b, |q t b| ≤ Kq) (g : ℕ → ℝ)
    (hM : T (Sw G C D q g 1) = μ • Sw G C D q g 1) : Sw G C D q g 1 = 0 := by
  classical
  have hKq : 0 ≤ Kq := (abs_nonneg _).trans (hq 0 0)
  have hconr : ∀ (r : ℕ) x w, TG G L C D f x w → TG G L C D f ((T ^ r) x) (m0 ^ r * w) := by
    intro r
    induction r with
    | zero => intro x w hx; simpa using hx
    | succ r ih => intro x w hx; rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]; exact hcon _ _ (ih x w hx)
  have key : ∀ (ψ : V →ₗ[ℝ] ℝ) (t0 : ℤ), ψ (Sw G C D q g 1 t0) = 0 := by
    intro ψ t0
    set Kψ : ℝ := ∑ a ∈ Φ, |ψ a| with hKψ
    have hKψ0 : 0 ≤ Kψ := Finset.sum_nonneg fun a _ => abs_nonneg _
    have hKb : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ Kψ := fun s a ha =>
      Finset.single_le_sum (f := fun a => |ψ a|) (fun a _ => abs_nonneg _) (hΦ s ha)
    set W0 : ℝ := ∑ b ∈ Φ, ∑ j ∈ range G.h, Kq * |g (j + 1)| * (Kψ / δ * K) with hW0
    have hW00 : 0 ≤ W0 := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => by positivity
    refine abs_eq_zero.mp (growth_zero (K := R * W0) (G.h + 1) hm0 hm (abs_nonneg _) fun r => ?_)
    let I : Finset ℤ := Finset.Ico (t0 - (r * R : ℕ)) (t0 + (r * R : ℕ) + G.h + 1)
    let term (τ : ℤ) (b : V) (j : ℕ) : ℤ → V :=
      (q τ b * g (j + 1)) • ((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b)
    let y : ℤ → V := ∑ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, term τ b j
    have hy : ∀ u, t0 - (r * R : ℕ) ≤ u → u ≤ t0 + (r * R : ℕ) → Sw G C D q g 1 u = y u := by
      intro u h1 h2
      simp only [y, Finset.sum_apply]
      have : ∀ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, term τ b j u
          = ∑ j ∈ range G.h, if τ = u + j then
              ∑ b ∈ Ed C D (u + j), (q (u + j) b * g (j + 1)) • G.Qb C j u b else 0 := by
        intro τ _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · subst h
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [term, Pi.smul_apply, opA_pow_single]
          rw [add_sub_cancel_right, Pi.single_eq_same]
        · refine Finset.sum_eq_zero fun b _ => ?_
          simp only [term, Pi.smul_apply, opA_pow_single]
          rw [Pi.single_eq_of_ne (by omega), smul_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_comm, Sw]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Finset.sum_ite_eq' I (u + j), ite_eq_left]
      rw [Finset.mem_Ico]; omega
    have hloc := loc_powR R T hT r t0 _ _ hy
    rw [pow_eigen hM, Pi.smul_apply] at hloc
    have hψ : |ψ (Sw G C D q g 1 t0)| * μ ^ r = |ψ ((T ^ r) y t0)| := by
      rw [← hloc, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg (hm0.trans hm.le) r), mul_comm]
    rw [hψ]
    have hexp : (T ^ r) y t0 = ∑ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h,
        (q τ b * g (j + 1)) • ((T ^ r) (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))) t0 := by
      simp only [y, term, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [hexp]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ τ ∈ I, |∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, q τ b * g (j + 1) *
        ψ (((T ^ r) (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))) t0)| ≤ W0 * m0 ^ r := by
      intro τ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : Ed C D τ ⊆ Φ := fun x hx => hΦ τ (H.hD.sub _ (mem_Ed.mp hx).1)
      have hnn : ∀ b ∈ Φ, 0 ≤ ∑ j ∈ range G.h, Kq * |g (j + 1)| * (Kψ / δ * K) * m0 ^ r :=
        fun b _ => Finset.sum_nonneg fun j _ => by positivity
      calc _ ≤ ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, Kq * |g (j + 1)| * (Kψ / δ * K) * m0 ^ r := by
            refine Finset.sum_le_sum fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j hj => ?_)
            have h1 := (hconr r _ _ (hsd j (mem_range.mp hj) τ b hb)).bound hd lo hKb hKψ0 t0
            rw [abs_mul, abs_mul]
            calc |q τ b| * |g (j + 1)| * _ ≤ Kq * |g (j + 1)| * (Kψ / δ * (m0 ^ r * K)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hq τ b) (abs_nonneg _)) h1 (abs_nonneg _)
                    (by positivity)
              _ = _ := by ring
        _ ≤ ∑ b ∈ Φ, ∑ j ∈ range G.h, Kq * |g (j + 1)| * (Kψ / δ * K) * m0 ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hnn b hb
        _ = W0 * m0 ^ r := by simp only [hW0, Finset.sum_mul]
    calc _ ≤ ∑ τ ∈ I, W0 * m0 ^ r := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = (2 * ((r : ℝ) * R) + (G.h + 1)) * (W0 * m0 ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico,
          show t0 + (r * R : ℕ) + G.h + 1 - (t0 - (r * R : ℕ)) = ((2 * (r * R) + (G.h + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        push_cast; ring
      _ ≤ (R * (2 * r + (G.h + 1))) * (W0 * m0 ^ r) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hW00 (pow_nonneg hm0 r))
        have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
        have hh : (0 : ℝ) ≤ (G.h : ℝ) + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hR' hh]
      _ = _ := by push_cast; ring
  funext t
  exact H.hC.span 0 _ fun s _ _ a _ => key (G.B (G.X a)) t

/-- `k = 0`: `A + B` contracts the first cost by `μ < M`, and `(A + B) S = M S`. -/
theorem good_zero {m0 δ0 Δ0 δ K0 ν μ M : ℝ} (hc : Cost G f0 m0 δ0 Δ0) (hp : Prf G f0 f1 f2 0 ν δ K0) (hμ : 0 ≤ μ)
    (e : ∀ t s a, f1 (t - 1) s a + f1 (t + 1) s a = μ * f1 t s a) (hM : μ < M) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) : Good G C D (wt M 1 0) := by
  intro q Kq hq hK
  refine q_zero H hc q _ rfl hK ?_
  have he := eigen H hc q M 1 0 hK
  have e12 : ∀ t s a, f2 t s a = f1 t s a := fun t s a => by have := hp.e2 t s a; linarith
  refine grow H (opT G C D 1 0) ?_ (μ := M + 0) (m0 := μ) hp.hδ hp.lo hμ (by linarith) (fun x w hx => ?_) ?_
    (seeds H hc (Kc := K0) hp.hK hp.cmp) Φ hΦ q Kq hq _ he
  · intro t x y h
    simp only [opT_apply]
    rw [h t (by omega) (by omega), h (t + 1) (by omega) (by omega), h (t - 1) (by omega) (by omega)]
  · have := spAB H hμ hp.sl1 (fun t a ha => by rw [← e12]; exact hp.hi0 t a ha) hp.lo0 e hx
    have h3 : opT G C D 1 0 x = G.opA C x + G.opB D x := by
      simp only [opT, LinearMap.add_apply, one_smul, zero_smul, add_zero]
    rw [h3]; exact this
  · exact mul_nonneg hp.hK (mul_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg hc.m0_nonneg i) (abs_nonneg _))

/-- `k < 0`: the inverse of `(1 + kA)(1 + kB)` contracts -/
theorem good_neg {m0 δ0 Δ0 δ K0 ν k M : ℝ} (hc : Cost G f0 m0 δ0 Δ0) (hp : Prf G f0 f1 f2 k ν δ K0) (hk : k ≤ 0)
    (hc0 : 0 < 1 + k * (M + k)) (hc1 : 1 + k * (M + k) < ν) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) : Good G C D (wt M 1 k) := by
  intro q Kq hq hK
  refine q_zero H hc q _ rfl hK ?_
  have he := eigen H hc q M 1 k hK
  have hL := H.hL
  have h2h := G.two_le
  have hκ : 0 ≤ -k := by linarith
  have lo2 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → ν * δ ≤ f2 t s a := by
    intro t s a h1 h3 h4
    have e1 := hp.e1 t s a
    have e2 := mul_nonneg hκ (hp.n2 t s a h1 h3 h4)
    have e3 := mul_le_mul_of_nonneg_left (hp.lo t s a h1 h3 h4) hp.hν.le
    linarith
  have hνδ : 0 < ν * δ := mul_pos hp.hν hp.hδ
  have le12 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f2 t s a ≤ K0 * f0 t s a := by
    intro t s a h1 h3 h4
    have e1 := hp.e2 t s a
    have e2 := mul_nonneg hκ (hp.n1 t s a h1 h3 h4)
    have e3 := hp.cmp t s a h1 h3 h4
    linarith
  have hA : ∀ n x w, TG G L C D f2 x w → TG G L C D f1 (gs (G.opA C) (-k) n x) (ν⁻¹ * w) := by
    intro n
    induction n with
    | zero =>
      intro x w hx
      exact TG.mono _ _ _ TG.zero (mul_nonneg (inv_nonneg.2 hp.hν.le) (hx.nonneg hνδ lo2))
    | succ n ih =>
      intro x w hx
      obtain ⟨u, v, a1, a2, a3⟩ := spA H hκ hp.sl2 hp.hi0 (f1 := f1) (ν := ν) (fun t s a _ _ _ => by have := hp.e1 t s a; linarith) hx
      rw [gs_succ]
      refine TG.mono _ _ _ (TG.add _ _ _ _ a1 (ih _ _ a2)) ?_
      have h5 := mul_le_mul_of_nonneg_left a3 (inv_nonneg.2 hp.hν.le)
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hp.hν.ne', one_mul] at h5
  have hB : ∀ n x w, TG G L C D f1 x w → TG G L C D f2 (gs (G.opB D) (-k) n x) w := by
    intro n
    induction n with
    | zero =>
      intro x w hx
      exact TG.mono _ _ _ TG.zero (hx.nonneg hp.hδ hp.lo)
    | succ n ih =>
      intro x w hx
      obtain ⟨u, v, a1, a2, a3⟩ := spB H hκ hp.sl1 hp.lo0 (f2 := f2) (fun t s a _ _ _ => by have := hp.e2 t s a; linarith) hx
      rw [gs_succ]
      exact TG.mono _ _ _ (TG.add _ _ _ _ a1 (ih _ _ a2)) a3
  set S := Sw G C D q (wt M 1 k) 1 with hS
  set N := L.toNat with hN
  set c := 1 + k * (M + k) with hcdef
  let T : Module.End ℝ (ℤ → V) := gs (G.opB D) (-k) N ∘ₗ gs (G.opA C) (-k) N
  have nA : ((G.opA C : Module.End ℝ (ℤ → V)) ^ N) = 0 := by ext v t; exact opA_nil H v t
  have nB : ((G.opB D : Module.End ℝ (ℤ → V)) ^ N) = 0 := by ext v t; exact opB_nil H v t
  have hP : (S - (-k) • G.opB D S) - (-k) • G.opA C (S - (-k) • G.opB D S) = c • S := by
    have h5 : k • (G.opA C S + G.opB D S + k • G.opA C (G.opB D S)) = k • ((M + k) • S) := by
      rw [← he]
      simp only [opT, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, one_smul]
    rw [map_sub, map_smul, hcdef]
    linear_combination (norm := module) h5
  have hTS : T S = c⁻¹ • S := by
    have h6 : T (c • S) = S := by
      change gs (G.opB D) (-k) N (gs (G.opA C) (-k) N (c • S)) = S
      rw [← hP, gs_inv, nA, LinearMap.zero_apply, smul_zero, sub_zero, gs_inv, nB, LinearMap.zero_apply, smul_zero, sub_zero]
    rw [map_smul] at h6
    rw [← h6, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul, h6]
  refine growR H (N + N) (by omega) T ?_ (μ := c⁻¹) (m0 := ν⁻¹) hνδ lo2 (inv_nonneg.2 hp.hν.le) ((inv_lt_inv₀ hp.hν hc0).2 hc1)
    (fun x w hx => hB N _ _ (hA N x w hx)) ?_ (seeds H hc (Kc := K0) hp.hK le12) Φ hΦ q Kq hq _ hTS
  · intro t x y h
    push_cast at h
    refine gs_loc _ _ (fun t x y h => ?_) N t _ _ fun u h1 h2 => gs_loc _ _ (fun t x y h => ?_) N u _ _ fun v h3 h4 => h v (by omega) (by omega)
    · rw [opB_apply, opB_apply, h (t - 1) (by omega) (by omega)]
    · rw [opA_apply, opA_apply, h (t + 1) (by omega) (by omega)]
  · exact mul_nonneg hp.hK (mul_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg hc.m0_nonneg i) (abs_nonneg _))

end Cone

open F1 F16 FUSSP1

theorem mat_phase {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hM : IsIrreducible M) (m : ℕ) {a b : B → B →₀ ℝ} {ta tb : B → ℤ} {Gm : Matrix B B ℝ} (hP : LPair (tw cs χ hM m) a b ta tb Gm)
    {θ τ : ℝ} (hs : Real.sin (θ + τ) ≠ 0) :
    (Matrix.of fun i j => Real.sin (θ * (El (per χ m) (ta i) (tb j) : ℝ) + τ) * Gm i j)
      = Real.sin (θ + τ) • Nw (per χ m) ta tb Gm (wt (2 * Real.cos θ) 1 (-Real.sin τ / Real.sin (θ + τ))) := by
  ext i j
  have hr := El_range (hP.hA.r0 i) (hP.hA.r1 i) (hP.hB.r0 j) (hP.hB.r1 j)
  have hw := wt_phase θ τ hs (El (per χ m) (ta i) (tb j)).toNat (by omega)
  have hcast : (((El (per χ m) (ta i) (tb j)).toNat : ℕ) : ℝ) = ((El (per χ m) (ta i) (tb j) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ El (per χ m) (ta i) (tb j))
  rw [hcast] at hw
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  change _ = Real.sin (θ + τ) * (wt _ 1 _ _ * Gm i j)
  rw [← mul_assoc, hw]

/-- the determinant is not zero for `τ ≥ 0` -/
theorem phase_ne {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hM : IsIrreducible M) (m : ℕ) (hm : 2 ≤ m) {a b : B → B →₀ ℝ} {ta tb : B → ℤ} {Gm : Matrix B B ℝ} (hP : LPair (tw cs χ hM m) a b ta tb Gm)
    {θ τ : ℝ} (h0 : 0 < θ) (hτ : 0 ≤ τ) (h3 : ((χ.order : ℝ) + 1) * θ + τ < Real.pi) :
    (Matrix.of fun i j => Real.sin (θ * (El (per χ m) (ta i) (tb j) : ℝ) + τ) * Gm i j).det ≠ 0 := by
  classical
  have hcov := SGINST.cov cs χ hM
  have h2 := two_le_ord cs χ hM
  have hL : 2 * ((SGINST.gal cs χ hM).h : ℤ) + 2 ≤ per χ m := ord_lt cs χ hm
  have hpi := Real.pi_pos
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hθh : (χ.order : ℝ) * θ < Real.pi := by nlinarith
  have hs : 0 < Real.sin (θ + τ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith)
  have hs2 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by nlinarith)
  have hs3 : 0 < Real.sin (((χ.order : ℝ) + 1) * θ + τ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) h3
  have hs4 : 0 ≤ Real.sin τ := Real.sin_nonneg_of_nonneg_of_le_pi hτ (by nlinarith)
  rw [mat_phase cs χ hM m hP hs.ne', Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ hs.ne') ?_
  have hk0 : -Real.sin τ / Real.sin (θ + τ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  have hτ0 : -Real.sin τ / Real.sin (θ + τ) = 0 ∨ -Real.sin τ / Real.sin (θ + τ) < 0 := eq_or_lt_of_le hk0
  have hval : 0 < Real.sin (((χ.order : ℝ) + 1) * θ) + -Real.sin τ / Real.sin (θ + τ) * Real.sin (χ.order * θ) := by
    have e : Real.sin (((χ.order : ℝ) + 1) * θ) + -Real.sin τ / Real.sin (θ + τ) * Real.sin (χ.order * θ)
        = Real.sin θ * Real.sin (((χ.order : ℝ) + 1) * θ + τ) / Real.sin (θ + τ) := by
      have h4 : Real.sin τ = Real.sin (θ + τ) * Real.cos θ - Real.cos (θ + τ) * Real.sin θ := by
        rw [← Real.sin_sub]; congr 1; ring
      rw [eq_div_iff hs.ne', add_mul, mul_right_comm, div_mul_cancel₀ _ hs.ne', h4, show ((χ.order : ℝ) + 1) * θ = χ.order * θ + θ by ring,
        show (χ.order : ℝ) * θ + θ + τ = χ.order * θ + (θ + τ) by ring, Real.sin_add (χ.order * θ) θ, Real.sin_add (χ.order * θ) (θ + τ)]
      ring
    rw [e]; positivity
  set k := -Real.sin τ / Real.sin (θ + τ) with hk
  -- the root `η`
  have hθπ : θ < Real.pi / χ.order := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hend : Real.sin (((χ.order : ℝ) + 1) * (Real.pi / χ.order)) + k * Real.sin (χ.order * (Real.pi / χ.order)) < 0 := by
    have hh : (χ.order : ℝ) ≠ 0 := by linarith
    rw [show ((χ.order : ℝ) + 1) * (Real.pi / χ.order) = Real.pi / χ.order + Real.pi by field_simp; ring, mul_div_cancel₀ _ hh, Real.sin_pi, mul_zero, add_zero, Real.sin_add_pi]
    have : 0 < Real.sin (Real.pi / χ.order) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by linarith))
    linarith
  obtain ⟨η, hη1, hη2⟩ := intermediate_value_Icc' hθπ.le
    (f := fun x => Real.sin (((χ.order : ℝ) + 1) * x) + k * Real.sin (χ.order * x)) (by fun_prop) ⟨hend.le, hval.le⟩
  dsimp only at hη2
  have hη3 : θ < η := lt_of_le_of_ne hη1.1 (by rintro rfl; rw [hη2] at hval; exact lt_irrefl _ hval)
  have hη4 : η < Real.pi / χ.order := lt_of_le_of_ne hη1.2 (by rintro rfl; rw [hη2] at hend; exact lt_irrefl _ hend)
  obtain ⟨v, v', m0, δ0, Δ0, δ, K0, hc, hp⟩ := prf cs χ hM (h0.trans hη3) hη4 hη2
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  have hηpi : η ≤ Real.pi := hη4.le.trans (div_le_self hpi.le (by linarith))
  have hcos : Real.cos η < Real.cos θ := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le hηpi hη3
  have H := hP.dat hcov (eps_ne m) hL
  refine hP.det_ne hcov (eps_ne m) hL rfl ?_
  rcases hτ0 with h5 | h5
  · rw [h5] at hp ⊢
    have hc2 : 0 ≤ Real.cos η := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith)
      (hη4.le.trans (div_le_div_of_nonneg_left hpi.le two_pos h2r))
    exact good_zero H hc hp (μ := 2 * Real.cos η) (by linarith) (cst_step cs χ v η) (by linarith) Φ hΦ
  · refine good_neg H hc hp h5.le ?_ (by nlinarith) Φ hΦ
    have := Real.sin_sq_add_cos_sq θ
    have h6 : 0 < Real.sin θ ^ 2 := by positivity
    nlinarith [sq_nonneg (k + Real.cos θ)]

/-- The sign law with a phase on the whole triangle, for a pair in the form of the gallery. -/
theorem phase_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hM : IsIrreducible M) (m : ℕ) (hm : 2 ≤ m) {a b : B → B →₀ ℝ} {ta tb : B → ℤ} {Gm : Matrix B B ℝ} (hP : LPair (tw cs χ hM m) a b ta tb Gm)
    {θ τ : ℝ} (h0 : 0 < θ) (h1 : 0 < θ + τ) (h3 : ((χ.order : ℝ) + 1) * θ + τ < Real.pi) :
    (Matrix.of fun i j => Real.sin (θ * (El (per χ m) (ta i) (tb j) : ℝ) + τ) * Gm i j).det ≠ 0 ∧
      SignType.sign (Matrix.of fun i j => Real.sin (θ * (El (per χ m) (ta i) (tb j) : ℝ) + τ) * Gm i j).det = SignType.sign Gm.det := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · exact phase_gal cs χ hM m hm hP h0 h1 h3 hτ
  refine ⟨phase_ne cs χ hM m hm hP h0 hτ h3, ?_⟩
  have hf : Continuous fun x : ℝ => (Matrix.of fun i j => Real.sin (θ * (El (per χ m) (ta i) (tb j) : ℝ) + x) * Gm i j).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Matrix.of_apply]
    fun_prop
  rw [sign_const hf (a := τ) (b := -θ / 2) fun x hx => ?_]
  · exact (phase_gal cs χ hM m hm hP h0 (by linarith) (by linarith) (by linarith)).2
  · rw [Set.uIcc_of_ge (by linarith)] at hx
    rcases lt_or_ge x 0 with h5 | h5
    · exact (phase_gal cs χ hM m hm hP h0 (by linarith [hx.1]) (by linarith [hx.2]) h5).1
    · exact phase_ne cs χ hM m hm hP h0 h5 (by linarith [hx.2])

end FANPHASE
