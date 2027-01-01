/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sign1gal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SIGNCLK

open F1 F16

/-- The bracket of a clock `m` that starts at the time `s` and has the length `j`: `[0] = 0`, `[1] = 1`,
`[j+2] = m (s+j+1) [j+1] - [j]`. -/
def vbr (m : ℤ → ℝ) (s : ℤ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j + 2 => m (s + j + 1) * vbr m s (j + 1) - vbr m s j

/-- The function `p(s,t)`, `s ≤ t`, of the clock `m`: `p(s,s) = 0`, `p(s,s+1) = 1`, `p(s,t+1) = m_t p(s,t) - p(s,t-1)` (see `p_rec`). -/
def p (m : ℤ → ℝ) (s t : ℤ) : ℝ := vbr m s (t - s).toNat

/-- For every finite irreducible Coxeter system, every colouring `χ`, every
real clock `m` with `m (s + (h+2)) = m s` and `2 cos (π / (h+1)) < m s` for all `s`, and every ordered pair of clusters, listed by `a` and `a'`, with the
window matrix `G`: the matrix with the entries `p(t_a, t_b + 1) G_ab` has a determinant that is not zero and has the sign of `det G`. -/
def UNIT_SIGNCLK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℤ → ℝ), (∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) → (∀ s, 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) < m s) →
    ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
      F74.IsCluster χ (Finset.univ.image a) → F74.IsCluster χ (Finset.univ.image a') →
      ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • F79.winLift χ (HXT41.levIdx χ (a' j) + 1) (a i)) →
        Matrix.det (Matrix.of fun i j => p m (((HXT41.levIdx χ (a' j) : ℤ) + 1) - F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i))
            ((HXT41.levIdx χ (a' j) : ℤ) + 1) * G i j) ≠ 0 ∧
        SignType.sign (Matrix.det (Matrix.of fun i j => p m (((HXT41.levIdx χ (a' j) : ℤ) + 1) - F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i))
            ((HXT41.levIdx χ (a' j) : ℤ) + 1) * G i j)) = SignType.sign (Matrix.det G)

end SIGNCLK

/-! Part 1: the bracket. -/

namespace SIGNCLK

open Finset

theorem vbr_step (m : ℤ → ℝ) (s : ℤ) (j : ℕ) : vbr m s (j + 2) = m (s + j + 1) * vbr m s (j + 1) - vbr m s j := rfl

/-- The three rules that define `p`. -/
theorem p_rec (m : ℤ → ℝ) (s : ℤ) :
    p m s s = 0 ∧ p m s (s + 1) = 1 ∧ ∀ t, s < t → p m s (t + 1) = m t * p m s t - p m s (t - 1) := by
  refine ⟨by simp [p, vbr], by simp [p, vbr], fun t ht => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, t = s + j + 1 := ⟨(t - s - 1).toNat, by omega⟩
  subst hj
  unfold p
  rw [show (s + (j : ℤ) + 1 + 1 - s).toNat = j + 2 by omega, show (s + (j : ℤ) + 1 - s).toNat = j + 1 by omega,
    show (s + (j : ℤ) + 1 - 1 - s).toNat = j by omega]
  exact vbr_step m s j

/-- The recurrence at the left end: `p(s, t) = m (s+1) p(s+1, t) - p(s+2, t)`. -/
theorem vbr_left (m : ℤ → ℝ) (j : ℕ) : ∀ s : ℤ, vbr m s (j + 2) = m (s + 1) * vbr m (s + 1) (j + 1) - vbr m (s + 2) j := by
  induction j using Nat.twoStepInduction with
  | zero => intro s; simp [vbr]
  | one =>
    intro s
    have a1 : vbr m s 3 = m (s + 2) * (m (s + 1) * 1 - 0) - 1 := by
      have e1 := vbr_step m s 1
      have e2 := vbr_step m s 0
      rw [show s + ((1 : ℕ) : ℤ) + 1 = s + 2 by push_cast; ring] at e1
      rw [show s + ((0 : ℕ) : ℤ) + 1 = s + 1 by push_cast; ring] at e2
      rw [show (3 : ℕ) = 1 + 2 from rfl, e1, show (1 + 1 : ℕ) = 0 + 2 from rfl, e2]; rfl
    have a2 : vbr m (s + 1) 2 = m (s + 2) * 1 - 0 := by
      have e2 := vbr_step m (s + 1) 0
      rw [show s + 1 + ((0 : ℕ) : ℤ) + 1 = s + 2 by push_cast; ring] at e2
      exact e2
    have a3 : vbr m (s + 2) 1 = 1 := rfl
    change vbr m s 3 = m (s + 1) * vbr m (s + 1) 2 - vbr m (s + 2) 1
    rw [a1, a2, a3]; ring
  | more j h1 h2 =>
    intro s
    have a1 : vbr m s (j + 2 + 2) = m (s + j + 3) * vbr m s (j + 2 + 1) - vbr m s (j + 2) := by
      have := vbr_step m s (j + 2)
      rwa [show s + ((j + 2 : ℕ) : ℤ) + 1 = s + j + 3 by push_cast; ring] at this
    have a2 : vbr m (s + 1) (j + 2 + 1) = m (s + j + 3) * vbr m (s + 1) (j + 2) - vbr m (s + 1) (j + 1) := by
      have := vbr_step m (s + 1) (j + 1)
      rwa [show s + 1 + ((j + 1 : ℕ) : ℤ) + 1 = s + j + 3 by push_cast; ring] at this
    have a3 : vbr m (s + 2) (j + 2) = m (s + j + 3) * vbr m (s + 2) (j + 1) - vbr m (s + 2) j := by
      have := vbr_step m (s + 2) j
      rwa [show s + 2 + (j : ℤ) + 1 = s + j + 3 by ring] at this
    have b1 : vbr m s (j + 2 + 1) = m (s + 1) * vbr m (s + 1) (j + 2) - vbr m (s + 2) (j + 1) := h2 s
    rw [a1, b1, h1 s, a2, a3]; ring

theorem vbr_per {m : ℤ → ℝ} {L : ℤ} (hm : ∀ s, m (s + L) = m s) (s : ℤ) (j : ℕ) : vbr m (s + L) j = vbr m s j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more j h1 h2 => rw [vbr_step, vbr_step, h1, h2, show s + L + (j : ℤ) + 1 = s + j + 1 + L by ring, hm]

theorem per_mul {β : Type*} {m : ℤ → β} {L : ℤ} (hm : ∀ s, m (s + L) = m s) (s u : ℤ) : m (s + u * L) = m s := by
  have h : Function.Periodic m L := hm
  have := h.int_mul u s
  simpa using this

theorem vbr_per_mul {m : ℤ → ℝ} {L : ℤ} (hm : ∀ s, m (s + L) = m s) (s u : ℤ) (j : ℕ) : vbr m (s + u * L) j = vbr m s j :=
  per_mul (m := fun s => vbr m s j) (fun s => vbr_per hm s j) s u

theorem vbr_const (M : ℝ) (s : ℤ) (j : ℕ) : vbr (fun _ => M) s j = SGAL.brk M 1 j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more j h1 h2 => rw [vbr_step, SGAL.brk_step, h1, h2, one_mul]

theorem vbr_cont {μ : ℝ → ℤ → ℝ} (hμ : ∀ t, Continuous fun x => μ x t) (s : ℤ) (j : ℕ) : Continuous fun x => vbr (μ x) s j := by
  induction j using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more j h1 h2 => exact ((hμ _).mul h2).sub h1

/-- A periodic function on the integers is bounded. -/
theorem per_bdd {g : ℤ → ℝ} {L : ℤ} (hL : 0 < L) (hg : ∀ s, g (s + L) = g s) (s : ℤ) : |g s| ≤ ∑ r ∈ Finset.Ico 0 L, |g r| := by
  have h1 := Int.emod_nonneg s hL.ne'
  have h2 := Int.emod_lt_of_pos s hL
  have h3 : g s = g (s % L) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv s L, mul_comm L (s / L)]
    exact per_mul hg _ _
  rw [h3]
  exact Finset.single_le_sum (f := fun r => |g r|) (fun r _ => abs_nonneg _) (Finset.mem_Ico.mpr ⟨h1, h2⟩)

/-- A periodic clock above `m0` stays above a number larger than `m0`. -/
theorem per_min {m : ℤ → ℝ} {L : ℤ} (hL : 0 < L) (hm : ∀ s, m (s + L) = m s) {m0 : ℝ} (h0 : ∀ s, m0 < m s) : ∃ μ, m0 < μ ∧ ∀ s, μ ≤ m s := by
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image (Finset.Ico 0 L) m ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, hL⟩⟩
  refine ⟨m r, h0 r, fun s => ?_⟩
  have h3 : m s = m (s % L) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv s L, mul_comm L (s / L)]
    exact per_mul hm _ _
  rw [h3]
  exact hr _ (Finset.mem_Ico.mpr ⟨Int.emod_nonneg s hL.ne', Int.emod_lt_of_pos s hL⟩)

end SIGNCLK

/-! Part 2: a kernel vector of the matrix gives a vector with `(A + B) v = m v`, where `m` acts by `m t` at the time `t`. -/

namespace SIGNCLK

open Finset SGAL SGAL.Gal

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}
variable {C D : ℤ → Finset V} {f : ℤ → ℤ → V → ℝ} {m0 δ Δ : ℝ}

variable (G) in
/-- The sums of the backwards trajectories of the seeds with the coefficients `β t j`. -/
noncomputable def Sg (C D : ℤ → Finset V) (q : ℤ → V → ℝ) (β : ℤ → ℕ → ℝ) (t : ℤ) : V :=
  ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + j), (q (t + j) b * β t j) • G.Qb C j t b

/-- The three coefficient families: the bracket ends at `t + j + 1` and starts at `t + 1`, at `t`, at `t - 1`. -/
def b0 (m : ℤ → ℝ) (t : ℤ) (j : ℕ) : ℝ := vbr m (t + 1) j
def b1 (m : ℤ → ℝ) (t : ℤ) (j : ℕ) : ℝ := vbr m t (j + 1)
def b2 (m : ℤ → ℝ) (t : ℤ) (j : ℕ) : ℝ := vbr m (t - 1) (j + 2)

theorem b_rec (m : ℤ → ℝ) (t : ℤ) (j : ℕ) : b2 m t j = m t * b1 m t j - b0 m t j := by
  unfold b0 b1 b2
  rw [vbr_left, sub_add_cancel, show t - 1 + 2 = t + 1 by ring]

theorem Sg_rec (q : ℤ → V → ℝ) (m : ℤ → ℝ) (t : ℤ) :
    Sg G C D q (b2 m) t = m t • Sg G C D q (b1 m) t - Sg G C D q (b0 m) t := by
  simp only [Sg, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [b_rec]; congr 1; ring

/-- The backwards projection moves the start by one step. -/
theorem pc_shift (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℝ) {β γ : ℤ → ℕ → ℝ} {t : ℤ} (hβ : ∀ j, β (t + 1) j = γ t (j + 1)) :
    Sg G C D q γ t = G.pc C t (Sg G C D q β (t + 1)) + ∑ b ∈ Ed C D t, (q t b * γ t 0) • b := by
  have hz : ∑ b ∈ Ed C D (t + ((G.h : ℕ) : ℤ)), (q (t + ((G.h : ℕ) : ℤ)) b * γ t G.h) • G.Qb C G.h t b = 0 :=
    Finset.sum_eq_zero fun b hb => by
      rw [mem_Ed] at hb
      rw [Qb_nil hC (hD.sub _ hb.1) hb.2, smul_zero]
  have hs : ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + (j : ℤ)), (q (t + (j : ℤ)) b * γ t j) • G.Qb C j t b
      = ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + ((j + 1 : ℕ) : ℤ)), (q (t + ((j + 1 : ℕ) : ℤ)) b * γ t (j + 1)) • G.Qb C (j + 1) t b
        + ∑ b ∈ Ed C D (t + ((0 : ℕ) : ℤ)), (q (t + ((0 : ℕ) : ℤ)) b * γ t 0) • G.Qb C 0 t b :=
    sum_shift (fun j => ∑ b ∈ Ed C D (t + (j : ℤ)), (q (t + (j : ℤ)) b * γ t j) • G.Qb C j t b) G.h hz
  have h1 : G.pc C t (Sg G C D q β (t + 1))
      = ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + ((j + 1 : ℕ) : ℤ)), (q (t + ((j + 1 : ℕ) : ℤ)) b * γ t (j + 1)) • G.Qb C (j + 1) t b := by
    simp only [Sg, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show t + 1 + (j : ℤ) = t + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Finset.sum_congr rfl fun b _ => by rw [hβ]; rfl
  have h0 : ∑ b ∈ Ed C D (t + ((0 : ℕ) : ℤ)), (q (t + ((0 : ℕ) : ℤ)) b * γ t 0) • G.Qb C 0 t b = ∑ b ∈ Ed C D t, (q t b * γ t 0) • b := by
    rw [show t + ((0 : ℕ) : ℤ) = t by simp]
    exact Finset.sum_congr rfl fun b _ => by simp [Qb]
  rw [h1, ← h0]; exact hs

theorem Sg_zero_eq (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℝ) (m : ℤ → ℝ) (t : ℤ) :
    G.pc C t (Sg G C D q (b1 m) (t + 1)) = Sg G C D q (b0 m) t := by
  rw [pc_shift (β := b1 m) (γ := b0 m) hC hD q (fun j => rfl), Finset.sum_eq_zero (s := Ed C D t), add_zero]
  intro b _
  rw [show b0 m t 0 = 0 from rfl, mul_zero, zero_smul]

theorem Sg_one_eq (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℝ) (m : ℤ → ℝ) (t : ℤ) :
    Sg G C D q (b1 m) t = G.pc C t (Sg G C D q (b2 m) (t + 1)) + ∑ b ∈ Ed C D t, q t b • b := by
  rw [pc_shift (β := b2 m) (γ := b1 m) hC hD q (fun j => by unfold b1 b2; rw [add_sub_cancel_right])]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [show b1 m t 0 = 1 from rfl, mul_one]

theorem Sg_van (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℝ) (β : ℤ → ℕ → ℝ)
    (t : ℤ) {b : V} (hb : b ∈ D (t - 1)) : G.B (G.c (G.X b)) (Sg G C D q β t) = 0 := by
  rw [Sg, map_sum, Finset.sum_eq_zero]
  intro j _
  rw [map_sum, Finset.sum_eq_zero]
  intro b' hb'
  have h1 := ((tg_seed (f := f) hC hD hb').opA_pow hcov hC hD hc j).van hD t hb
  rw [opA_pow_single, add_sub_cancel_right, Pi.single_eq_same] at h1
  rw [map_smul, h1, smul_zero]

/-- `(A + B) v = m v` for the sequence `v` of a kernel vector. -/
theorem eigen (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℝ) (m : ℤ → ℝ)
    (hK : ∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (Sg G C D q (b2 m) (t + 1)) = 0) (t : ℤ) :
    G.opM C D 1 (Sg G C D q (b1 m)) t = m t • Sg G C D q (b1 m) t := by
  have h1 := Sg_one_eq hC hD q m (t - 1)
  rw [sub_add_cancel] at h1
  have e1 : G.pd D (t - 1) (∑ b ∈ Ed C D (t - 1), q (t - 1) b • b) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun b hb => by rw [map_smul, pd_mem hD (mem_Ed.mp hb).1, smul_zero]
  have h2 : G.pd D (t - 1) (Sg G C D q (b1 m) (t - 1)) = Sg G C D q (b2 m) t := by
    rw [h1, map_add, e1, add_zero]
    refine pd_pc hC hD (fun b hb => Sg_van hcov hC hD hc q _ t hb) fun a ha haD => ?_
    have := hK (t - 1) a ha haD
    rwa [sub_add_cancel] at this
  rw [opM_apply, one_smul, Sg_zero_eq hC hD, h2, Sg_rec]
  abel

theorem q_zero (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℝ) (m : ℤ → ℝ) (hv : Sg G C D q (b1 m) = 0) :
    ∀ t, ∀ b ∈ Ed C D t, q t b = 0 := by
  classical
  intro t b hb
  have h0 : ∀ t, Sg G C D q (b0 m) t = 0 := fun t => by
    rw [← Sg_zero_eq hC hD, hv, Pi.zero_apply, map_zero]
  have h2 : ∀ t, Sg G C D q (b2 m) t = 0 := fun t => by
    rw [Sg_rec, h0, hv, Pi.zero_apply, smul_zero, sub_zero]
  have h1 := Sg_one_eq hC hD q m t
  rw [hv, Pi.zero_apply, h2, map_zero, zero_add] at h1
  have hsub : Ed C D t ⊆ G.Fr t := fun x hx => hD.sub _ (mem_Ed.mp hx).1
  have h3 := X_sum hsub (hsub hb) (q t)
  rw [← h1, map_zero, ite_eq_left hb] at h3
  exact h3.symm

/-! Part 3: the operator `N = m⁻¹ (A + B)` contracts the cost, so the vector is zero. -/

/-- A multiplication at each time by a number in `[0, K]` keeps the cone and multiplies the cost by at most `K`. -/
theorem TG_diag (hc : Cost G f m0 δ Δ) {c : ℤ → ℝ} {K : ℝ} (h0 : ∀ t, 0 ≤ c t) (h1 : ∀ t, c t ≤ K) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f x w) : G.TG C D f (fun t => c t • x t) (K * w) := by
  have hK : 0 ≤ K := (h0 0).trans (h1 0)
  induction hx with
  | zero =>
    have e : (fun t => c t • (0 : ℤ → V) t) = 0 := by funext t; simp
    rw [e, mul_zero]; exact TG.zero
  | add x y w w' _ _ h2 h3 =>
    have e : (fun t => c t • (x + y) t) = (fun t => c t • x t) + fun t => c t • y t := by funext t; simp
    rw [e, mul_add]; exact TG.add _ _ _ _ h2 h3
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hK)
  | sgl t s r k hk h2 h3 hr ha =>
    have e : (fun u => c u • (Pi.single t (k • r) : ℤ → V) u) = Pi.single t ((c t * k) • r) := by
      funext u
      by_cases hu : u = t
      · subst hu; rw [Pi.single_eq_same, Pi.single_eq_same, smul_smul]
      · rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu, smul_zero]
    rw [e]
    refine TG.mono _ _ _ (TG.sgl t s r (c t * k) (mul_nonneg (h0 t) hk) h2 h3 hr ha) ?_
    have hf : 0 ≤ k * f t s r := mul_nonneg hk (hc.δpos.le.trans (hc.lo t s r hr h2 h3))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1 t) hf

variable (G) in
/-- The operator `x ↦ c (A + B) x`. -/
noncomputable def opN (C D : ℤ → Finset V) (c : ℤ → ℝ) : Module.End ℝ (ℤ → V) where
  toFun x := fun t => c t • G.opM C D 1 x t
  map_add' x y := by funext t; simp [smul_add]
  map_smul' r x := by
    funext t
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

theorem opN_apply (c : ℤ → ℝ) (x : ℤ → V) (t : ℤ) : opN G C D c x t = c t • G.opM C D 1 x t := rfl

theorem TG_opN (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) {c : ℤ → ℝ} {K : ℝ} (h0 : ∀ t, 0 ≤ c t) (h1 : ∀ t, c t ≤ K)
    {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) (r : ℕ) : G.TG C D f ((opN G C D c ^ r) x) ((K * m0) ^ r * w) := by
  have hK : 0 ≤ K := (h0 0).trans (h1 0)
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨a, b, ha, hb, hab⟩ := ih.step hcov hC hD hc
    have e : G.opM C D 1 ((opN G C D c ^ r) x) = G.opA C ((opN G C D c ^ r) x) + G.opB D ((opN G C D c ^ r) x) := by
      change (1 : ℝ) • G.opA C _ + G.opB D _ = _
      rw [one_smul]
    have h2 := TG_diag hc h0 h1 (TG.add _ _ _ _ ha hb)
    rw [← e] at h2
    refine TG.mono _ _ _ h2 ?_
    calc K * (a + b) ≤ K * (m0 * ((K * m0) ^ r * w)) := mul_le_mul_of_nonneg_left hab hK
      _ = _ := by ring

theorem local_pow (c : ℤ → ℝ) : ∀ (r : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - r ≤ u → u ≤ t + r → x u = y u) →
    (opN G C D c ^ r) x t = (opN G C D c ^ r) y t := by
  intro r
  induction r with
  | zero => intro t x y h; simpa using h t (by simp) (by simp)
  | succ r ih =>
    intro t x y h
    push_cast at h
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, opN_apply, opN_apply, opM_apply, opM_apply,
      ih (t + 1) x y (fun u h1 h2 => h u (by omega) (by omega)),
      ih (t - 1) x y (fun u h1 h2 => h u (by omega) (by omega))]

/-- a sum of trajectories with `(A + B) v = m v` and `m0 < μ ≤ m t` is zero. -/
theorem Sg_zero_of_gt (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (Φ : Finset V)
    (hΦ : ∀ t, G.Fr t ⊆ Φ) (q : ℤ → V → ℝ) (Kq : ℝ) (hq : ∀ t b, |q t b| ≤ Kq) (β : ℤ → ℕ → ℝ) (Kb : ℕ → ℝ) (hb : ∀ t j, |β t j| ≤ Kb j)
    {m : ℤ → ℝ} {μ : ℝ} (hμ : m0 < μ) (hμm : ∀ t, μ ≤ m t)
    (hM : ∀ t, G.opM C D 1 (Sg G C D q β) t = m t • Sg G C D q β t) : Sg G C D q β = 0 := by
  classical
  have hKq : 0 ≤ Kq := (abs_nonneg _).trans (hq 0 0)
  have hKb : ∀ j, 0 ≤ Kb j := fun j => (abs_nonneg _).trans (hb 0 j)
  have hd := hc.δpos
  have hm0 := hc.m0_nonneg
  have hμ0 : 0 < μ := lt_of_le_of_lt hm0 hμ
  have hmpos : ∀ t, 0 < m t := fun t => hμ0.trans_le (hμm t)
  set c : ℤ → ℝ := fun t => (m t)⁻¹ with hcdef
  have hc0 : ∀ t, 0 ≤ c t := fun t => inv_nonneg.mpr (hmpos t).le
  have hc1 : ∀ t, c t ≤ μ⁻¹ := fun t => inv_anti₀ hμ0 (hμm t)
  set ρ : ℝ := μ⁻¹ * m0 with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg (inv_nonneg.mpr hμ0.le) hm0
  have hρ1 : ρ < 1 := by rw [hρ, inv_mul_lt_iff₀ hμ0, mul_one]; exact hμ
  have hN : opN G C D c (Sg G C D q β) = (1 : ℝ) • Sg G C D q β := by
    funext t
    rw [opN_apply, hM, smul_smul, hcdef, inv_mul_cancel₀ (hmpos t).ne', Pi.smul_apply]
  have key : ∀ (ψ : V →ₗ[ℝ] ℝ) (t0 : ℤ), ψ (Sg G C D q β t0) = 0 := by
    intro ψ t0
    set Kψ : ℝ := ∑ a ∈ Φ, |ψ a| with hKψ
    have hKψ0 : 0 ≤ Kψ := Finset.sum_nonneg fun a _ => abs_nonneg _
    have hKb' : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ Kψ := fun s a ha =>
      Finset.single_le_sum (f := fun a => |ψ a|) (fun a _ => abs_nonneg _) (hΦ s ha)
    set W0 : ℝ := ∑ b ∈ Φ, ∑ j ∈ range G.h, Kq * Kb j * (Kψ / δ * (m0 ^ j * |Δ|)) with hW0
    refine abs_eq_zero.mp (growth_zero (K := W0) (G.h + 1) hρ0 hρ1 (abs_nonneg _) fun r => ?_)
    let I : Finset ℤ := Finset.Ico (t0 - r) (t0 + r + G.h + 1)
    let term (τ : ℤ) (b : V) (j : ℕ) : ℤ → V :=
      (q τ b * β (τ - j) j) • ((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b)
    let y : ℤ → V := ∑ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, term τ b j
    have hy : ∀ u, t0 - r ≤ u → u ≤ t0 + r → Sg G C D q β u = y u := by
      intro u h1 h2
      simp only [y, Finset.sum_apply]
      have : ∀ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, term τ b j u
          = ∑ j ∈ range G.h, if τ = u + j then
              ∑ b ∈ Ed C D (u + j), (q (u + j) b * β u j) • G.Qb C j u b else 0 := by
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
      rw [Finset.sum_congr rfl this, Finset.sum_comm, Sg]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Finset.sum_ite_eq' I (u + j), ite_eq_left]
      rw [Finset.mem_Ico]; omega
    have hloc := local_pow (C := C) (D := D) (G := G) c r t0 _ _ hy
    rw [pow_eigen hN, Pi.smul_apply] at hloc
    have hψ : |ψ (Sg G C D q β t0)| * 1 ^ r = |ψ ((opN G C D c ^ r) y t0)| := by
      rw [← hloc, one_pow, one_smul, mul_one]
    rw [hψ]
    have hexp : (opN G C D c ^ r) y t0 = ∑ τ ∈ I, ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h,
        (q τ b * β (τ - j) j) • ((opN G C D c ^ r) (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))) t0 := by
      simp only [y, term, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [hexp]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ τ ∈ I, |∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, q τ b * β (τ - j) j *
        ψ (((opN G C D c ^ r) (((G.opA C : Module.End ℝ (ℤ → V)) ^ j) (Pi.single τ b))) t0)| ≤ W0 * ρ ^ r := by
      intro τ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : Ed C D τ ⊆ Φ := fun x hx => hΦ τ (hD.sub _ (mem_Ed.mp hx).1)
      have hnn : ∀ b ∈ Φ, 0 ≤ ∑ j ∈ range G.h, Kq * Kb j * (Kψ / δ * (m0 ^ j * |Δ|)) * ρ ^ r :=
        fun b _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (mul_nonneg hKq (hKb j)) (by positivity)) (pow_nonneg hρ0 r)
      calc _ ≤ ∑ b ∈ Ed C D τ, ∑ j ∈ range G.h, Kq * Kb j * (Kψ / δ * (m0 ^ j * |Δ|)) * ρ ^ r := by
            refine Finset.sum_le_sum fun b hbE => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ => ?_)
            have h1 := (TG_opN hcov hC hD hc hc0 hc1 ((tg_seed (f := f) hC hD hbE).opA_pow hcov hC hD hc j) r).bound
              hc hKb' hKψ0 t0
            have h2 : f τ τ b ≤ |Δ| := (hc.hi τ τ b (hD.sub _ (mem_Ed.mp hbE).1) le_rfl
              (by have := G.two_le; omega)).trans (le_abs_self _)
            rw [abs_mul, abs_mul]
            have h3 : Kψ / δ * (ρ ^ r * (m0 ^ j * f τ τ b)) ≤ Kψ / δ * (m0 ^ j * |Δ|) * ρ ^ r := by
              have : ρ ^ r * (m0 ^ j * f τ τ b) ≤ ρ ^ r * (m0 ^ j * |Δ|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (pow_nonneg hm0 j)) (pow_nonneg hρ0 r)
              calc _ ≤ Kψ / δ * (ρ ^ r * (m0 ^ j * |Δ|)) :=
                    mul_le_mul_of_nonneg_left this (div_nonneg hKψ0 hd.le)
                _ = _ := by ring
            calc |q τ b| * |β (τ - j) j| * _ ≤ Kq * Kb j * (Kψ / δ * (m0 ^ j * |Δ|) * ρ ^ r) :=
                  mul_le_mul (mul_le_mul (hq τ b) (hb _ j) (abs_nonneg _) hKq) (h1.trans h3) (abs_nonneg _)
                    (mul_nonneg hKq (hKb j))
              _ = _ := by ring
        _ ≤ ∑ b ∈ Φ, ∑ j ∈ range G.h, Kq * Kb j * (Kψ / δ * (m0 ^ j * |Δ|)) * ρ ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hnn b hb
        _ = W0 * ρ ^ r := by simp only [hW0, Finset.sum_mul]
    calc _ ≤ ∑ τ ∈ I, W0 * ρ ^ r := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico,
          show t0 + r + G.h + 1 - (t0 - r) = ((2 * r + (G.h + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        push_cast; ring
  funext t
  exact hD.span 0 _ fun s _ _ a _ => key (G.B (G.X a)) t

theorem nonvanish (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (Φ : Finset V)
    (hΦ : ∀ t, G.Fr t ⊆ Φ) (q : ℤ → V → ℝ) (Kq : ℝ) (hq : ∀ t b, |q t b| ≤ Kq) {m : ℤ → ℝ} (hper : ∀ s, m (s + ((G.h : ℤ) + 2)) = m s)
    {μ : ℝ} (hμ : m0 < μ) (hμm : ∀ t, μ ≤ m t)
    (hK : ∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (Sg G C D q (b2 m) (t + 1)) = 0) :
    ∀ t, ∀ b ∈ D t, b ∉ C t → q t b = 0 := by
  have hv : Sg G C D q (b1 m) = 0 :=
    Sg_zero_of_gt hcov hC hD hc Φ hΦ q Kq hq (b1 m) (fun j => ∑ r ∈ Finset.Ico 0 ((G.h : ℤ) + 2), |b1 m r j|)
      (fun t j => per_bdd (g := fun t => b1 m t j) (Lpos G) (fun s => vbr_per hper s (j + 1)) t) hμ hμm (eigen hcov hC hD hc q m hK)
  exact fun t b hb hbC => q_zero hC hD q m hv t b (mem_Ed.mpr ⟨hb, hbC⟩)

/-! Part 4: the matrix of an ordered pair of clusters, and the sign by the straight path to a constant clock. -/

section Pair

variable [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Deck G} {lev : V → ℤ} {a b : ι → V} {Gm : Matrix ι ι ℝ}

variable (G lev a b Gm) in
/-- The matrix `p(t_a, t_b + 1) G_ab`: the bracket starts at the time `lev b + 1 - E` and has the length `E`. -/
noncomputable def Nv (m : ℤ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => vbr m (lev (b j) + 1 - Ew G lev (a i) (b j)) (Ew G lev (a i) (b j)).toNat * Gm i j

/-- The matrix is invertible for a periodic clock above `m0`. -/
theorem det_ne_zero (hP : Pair T lev a b Gm) (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V)
    (hΦ : ∀ t, G.Fr t ⊆ Φ) {m : ℤ → ℝ} (hper : ∀ s, m (s + ((G.h : ℤ) + 2)) = m s) {μ : ℝ} (hμ : m0 < μ) (hμm : ∀ t, μ ≤ m t) :
    (Nv G lev a b Gm m).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨q0, hq0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hL := Lpos G
  have hC := clu_CL T hP.hA
  have hD := clu_CL T hP.hB
  set C := CL T (univ.image a) lev with hCdef
  set D := CL T (univ.image b) lev with hDdef
  have hrow : ∀ i, ∑ j, vbr m (lev (b j) + 1 - Ew G lev (a i) (b j)) (Ew G lev (a i) (b j)).toNat * Gm i j * q0 j = 0 := fun i => by
    have := congrFun hker i
    simpa [Matrix.mulVec, dotProduct, Nv] using this
  let q (t : ℤ) (v : V) : ℝ := ∑ j, if lev (b j) = t % (G.h + 2) ∧ T.f (t / (G.h + 2)) (b j) = v then q0 j else 0
  have hqb : ∀ t v, |q t v| ≤ ∑ j, |q0 j| := by
    intro t v
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have divmod : ∀ (j : ι) (k t : ℤ), t = lev (b j) + k * (G.h + 2) → t / (G.h + 2) = k ∧ t % (G.h + 2) = lev (b j) := by
    intro j k t ht
    exact (Int.ediv_emod_unique hL).mpr ⟨by rw [ht]; ring, hP.b0 j, hP.b1 j⟩
  have hqlift : ∀ (j : ι) (k : ℤ), q (lev (b j) + k * (G.h + 2)) (T.f k (b j)) = q0 j := by
    intro j k
    obtain ⟨h1, h2⟩ := divmod j k _ rfl
    simp only [q, h1, h2]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro j' _ hne
      rw [ite_eq_right]
      rintro ⟨_, h3⟩; exact hne (hP.binj (T.inj _ h3))
    · intro h; exact absurd (mem_univ j) h
  -- membership of a lift of `b j` in `C`
  have hinC : ∀ (j : ι) (k : ℤ), T.f k (b j) ∈ C (lev (b j) + k * (G.h + 2)) ↔ ∃ i', b j = a i' := by
    intro j k
    rw [hP.memA]
    constructor
    · rintro ⟨i', k', h1, h2⟩
      have q1 := (Int.ediv_emod_unique hL (a := lev (b j) + k * (G.h + 2)) (r := lev (b j)) (q := k)).mpr
        ⟨by ring, hP.b0 j, hP.b1 j⟩
      have q2 := (Int.ediv_emod_unique hL (a := lev (a i') + k' * (G.h + 2)) (r := lev (a i')) (q := k')).mpr
        ⟨by ring, hP.a0 i', hP.a1 i'⟩
      have hk : k = k' := by rw [← q1.1, ← q2.1, h1]
      subst hk
      exact ⟨i', T.inj _ h2⟩
    · rintro ⟨i', h⟩
      exact ⟨i', k, by rw [h], by rw [h]⟩
  have hK : ∀ t, ∀ x ∈ C t, x ∉ D t → G.B (G.X x) (Sg G C D q (b2 m) (t + 1)) = 0 := by
    intro t x hx hxD
    obtain ⟨i0, u, ht, hxe⟩ := hP.memA.mp hx
    have hib : ∀ j, b j ≠ a i0 := by
      intro j h
      exact hxD (hP.memB.mpr ⟨j, u, by rw [h]; exact ht, by rw [h]; exact hxe⟩)
    rw [← hrow i0, Sg, map_sum]
    have e1 : ∀ n ∈ range G.h, G.B (G.X x) (∑ v ∈ Ed C D (t + 1 + n), (q (t + 1 + n) v * b2 m (t + 1) n) • G.Qb C n (t + 1) v)
        = ∑ j, if lev (b j) = (t + 1 + n) % (G.h + 2) ∧ T.f ((t + 1 + n) / (G.h + 2)) (b j) ∉ C (t + 1 + n) then
            q0 j * b2 m (t + 1) n * G.B (G.X x) (G.Qb C n (t + 1) (T.f ((t + 1 + n) / (G.h + 2)) (b j))) else 0 := by
      intro n _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, q, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [Finset.sum_eq_single (T.f ((t + 1 + n) / (G.h + 2)) (b j))]
        · rw [ite_eq_left ⟨h.1, rfl⟩]
        · intro v _ hne
          rw [ite_eq_right (fun h => hne h.2.symm)]; ring
        · intro hno
          refine absurd (mem_Ed.mpr ⟨?_, h.2⟩) hno
          refine hP.memB.mpr ⟨j, _, ?_, rfl⟩
          rw [h.1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      · refine Finset.sum_eq_zero fun v hv => ?_
        rw [mem_Ed] at hv
        rw [ite_eq_right]
        · ring
        · rintro ⟨h1, h2⟩; exact h ⟨h1, h2 ▸ hv.2⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    -- one column
    set κ := kap G lev (a i0) (b j) with hκ
    set E := Ew G lev (a i0) (b j) with hE
    have hEr := Ew_range (G := G) lev (hP.a0 i0) (hP.a1 i0) (hP.b0 j) (hP.b1 j)
    rw [← hE] at hEr
    have hτ : t + E - 1 = lev (b j) + (u - κ) * (G.h + 2) := by
      rw [ht, hE, Ew, ← hκ]; ring
    have hun : ∀ n ∈ range G.h, lev (b j) = (t + 1 + n) % (G.h + 2) → (n : ℤ) = E - 2 := by
      intro n hn h1
      rw [mem_range] at hn
      have h2 : t + 1 + n = lev (b j) + ((t + 1 + n) / (G.h + 2)) * (G.h + 2) := by
        rw [h1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      have h3 : (n : ℤ) - (E - 2) = ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) := by linarith
      have h4 : ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) < 1 * ((G.h : ℤ) + 2) := by rw [← h3]; omega
      have h5 : (-1) * ((G.h : ℤ) + 2) < ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) := by rw [← h3]; omega
      have h6 := lt_of_mul_lt_mul_right h4 hL.le
      have h7 := lt_of_mul_lt_mul_right h5 hL.le
      have h8 : (t + 1 + n) / ((G.h : ℤ) + 2) - (u - κ) = 0 := by omega
      rw [h8, zero_mul] at h3
      omega
    by_cases hbC : ∃ i', b j = a i'
    · obtain ⟨i', hi'⟩ := hbC
      have hG0 : Gm i0 j = 0 := by
        rw [hP.G_unit hi' i0, ite_eq_right]
        rintro rfl; exact hib j hi'
      rw [hG0, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun n _ => ite_eq_right ?_
      rintro ⟨h1, h2⟩
      refine h2 ?_
      have h3 : t + 1 + n = lev (b j) + ((t + 1 + n) / (G.h + 2)) * (G.h + 2) := by
        rw [h1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      have := (hinC j ((t + 1 + n) / (G.h + 2))).mpr ⟨i', hi'⟩
      rwa [← h3] at this
    · rcases lt_or_ge E 2 with hE2 | hE2
      · rw [hP.G_late (i := i0) (j := j) (by omega) (Or.inr fun i' h => hbC ⟨i', h⟩), mul_zero, zero_mul]
        refine Finset.sum_eq_zero fun n hn => ite_eq_right ?_
        rintro ⟨h1, _⟩
        have := hun n hn h1
        omega
      · obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = E - 2 := ⟨(E - 2).toNat, by omega⟩
        have ht0 : t + 1 + n0 = lev (b j) + (u - κ) * (G.h + 2) := by rw [← hτ]; omega
        obtain ⟨d1, d2⟩ := divmod j (u - κ) _ ht0
        rw [Finset.sum_eq_single n0]
        · rw [d1, d2, ite_eq_left]
          · have hnotC : T.f (u - κ) (b j) ∉ C (t + 1 + n0) := by
              rw [ht0]; exact fun h => hbC ((hinC j _).mp h)
            have hbF : T.f (u - κ) (b j) ∈ G.Fr (t + 1 + n0) := by
              rw [ht0]; exact T.mem_Fr (hP.bF j) _
            have hti : ∀ i, lev (a i) + (u - κ + kap G lev (a i) (b j)) * (G.h + 2)
                = lev (a i) + kap G lev (a i) (b j) * (G.h + 2) + (u - κ) * (G.h + 2) := fun i => by ring
            have hs0 : lev (a i0) + (u - κ + kap G lev (a i0) (b j)) * (G.h + 2) = t := by
              rw [ht, ← hκ]; ring
            have := Qb_coef hC _ (hP.lift_inj j (u - κ))
              (fun i => lev (a i) + (u - κ + kap G lev (a i) (b j)) * (G.h + 2))
              (fun i => hP.memA.mpr ⟨i, _, rfl, rfl⟩) (t + 1 + n0)
              (fun i => by rw [hti, ht0]; have := (hP.time i j).1; linarith)
              (fun i => by rw [hti, ht0]; have := (hP.time i j).2; linarith)
              (fun i => Gm i j) hbF hnotC (hP.lift_exp j (u - κ)) i0 n0 (by rw [hs0])
            simp only [hs0] at this
            rw [← hκ, sub_add_cancel, ← hxe] at this
            have hv : b2 m (t + 1) n0 = vbr m (lev (b j) + 1 - E) E.toNat := by
              unfold b2
              rw [show n0 + 2 = E.toNat by omega, show t + 1 - 1 = lev (b j) + 1 - E + (u - κ) * ((G.h : ℤ) + 2) by omega]
              exact vbr_per_mul hper _ _ _
            rw [this, hv]; ring
          · refine ⟨rfl, ?_⟩
            rw [ht0]; exact fun h => hbC ((hinC j _).mp h)
        · intro n hn hne
          refine ite_eq_right ?_
          rintro ⟨h1, _⟩
          have := hun n hn h1
          omega
        · intro h
          exact absurd (mem_range.mpr (by omega)) h
  have hz := nonvanish hcov hC hD hc Φ hΦ q _ hqb hper hμ hμm hK
  have hz' : ∀ j, (¬ ∃ i', b j = a i') → q0 j = 0 := by
    intro j hj
    rw [← hqlift j 0]
    exact hz _ _ (hP.memB.mpr ⟨j, 0, rfl, rfl⟩) (fun h => hj ((hinC j 0).mp h))
  apply hq0
  funext j
  by_cases hj : ∃ i', b j = a i'
  · obtain ⟨i', hi'⟩ := hj
    have h1 := hrow i'
    rw [Finset.sum_eq_single j] at h1
    · have hE1 : Ew G lev (a i') (b j) = 1 := by
        unfold Ew kap; rw [hi', ite_eq_right (by omega), ite_eq_left (by omega)]; ring
      rw [hE1, hP.G_unit hi', ite_eq_left rfl] at h1
      simpa [vbr] using h1
    · intro j' _ hne
      by_cases hj' : ∃ i'', b j' = a i''
      · obtain ⟨i'', hi''⟩ := hj'
        rw [hP.G_unit hi'', ite_eq_right]
        · ring
        · rintro rfl; exact hne (hP.binj (hi''.trans hi'.symm))
      · rw [hz' j' hj', mul_zero]
    · intro h; exact absurd (mem_univ j) h
  · exact hz' j hj

theorem Nv_cont {ν : ℝ → ℤ → ℝ} (hν : ∀ t, Continuous fun x => ν x t) : Continuous fun x => (Nv G lev a b Gm (ν x)).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact (vbr_cont hν _ _).mul continuous_const

theorem sign (hP : Pair T lev a b Gm) (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V)
    (hΦ : ∀ t, G.Fr t ⊆ Φ) {m : ℤ → ℝ} (hper : ∀ s, m (s + ((G.h : ℤ) + 2)) = m s) {μ : ℝ} (hμ : m0 < μ) (hμm : ∀ t, μ ≤ m t) :
    SignType.sign (Nv G lev a b Gm m).det = SignType.sign Gm.det := by
  have hm0 := hc.m0_nonneg
  have h0 : Nv G lev a b Gm (fun t => (1 - (0 : ℝ)) * (m0 + 1) + 0 * m t) = Nm G lev a b Gm (m0 + 1) 1 := by
    ext i j
    change vbr _ _ _ * Gm i j = brk _ _ _ * Gm i j
    rw [show (fun t => (1 - (0 : ℝ)) * (m0 + 1) + 0 * m t) = fun _ => m0 + 1 by funext t; ring, vbr_const]
  have h1 : Nv G lev a b Gm (fun t => (1 - (1 : ℝ)) * (m0 + 1) + 1 * m t) = Nv G lev a b Gm m := by
    congr 1; funext t; ring
  have s1 := sign_const (Nv_cont (G := G) (lev := lev) (a := a) (b := b) (Gm := Gm) (ν := fun x t => (1 - x) * (m0 + 1) + x * m t)
    (fun t => by fun_prop)) (a := 0) (b := 1) fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      refine det_ne_zero hP hcov hc Φ hΦ (μ := min (m0 + 1) μ) (fun s => by simp only [hper]) (lt_min (by linarith) hμ) fun t => ?_
      have e1 : (1 - x) * min (m0 + 1) μ ≤ (1 - x) * (m0 + 1) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [hx.2])
      have e2 : x * min (m0 + 1) μ ≤ x * m t := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hμm t)) hx.1
      calc min (m0 + 1) μ = (1 - x) * min (m0 + 1) μ + x * min (m0 + 1) μ := by ring
        _ ≤ _ := add_le_add e1 e2
  rw [h0, h1] at s1
  rw [← s1]
  exact hP.sign hcov hc Φ hΦ (by linarith) (by linarith)

end Pair

end SIGNCLK

/-! Part 5: every finite irreducible Coxeter system. -/

namespace SIGNCLK

open F1 F16 F74 Finset
open HXT41 (levIdx)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "V" => (B →₀ ℝ)

include hM in

theorem signClock {m : ℤ → ℝ} (hper : ∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) (hm : ∀ s, 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) < m s)
    (a a' : B → V) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : IsCluster χ (univ.image a)) (hD : IsCluster χ (univ.image a')) (Gm : Matrix B B ℝ)
    (hG : ∀ j, a' j = ∑ i, Gm i j • F79.winLift χ (levIdx χ (a' j) + 1) (a i)) :
    Matrix.det (Matrix.of fun i j => p m (((levIdx χ (a' j) : ℤ) + 1) - F79.elapsed χ (levIdx χ (a' j) + 1) (a i))
        ((levIdx χ (a' j) : ℤ) + 1) * Gm i j) ≠ 0 ∧
    SignType.sign (Matrix.det (Matrix.of fun i j => p m (((levIdx χ (a' j) : ℤ) + 1) - F79.elapsed χ (levIdx χ (a' j) + 1) (a i))
        ((levIdx χ (a' j) : ℤ) + 1) * Gm i j)) = SignType.sign (Matrix.det Gm) := by
  let lev : V → ℤ := fun v => (levIdx χ v : ℤ)
  have hP : SGAL.Gal.Pair (SGINST.deck cs χ hM) lev a a' Gm := by
    refine ⟨ha, ha', SGINST.base_of_cluster cs χ hM hC, SGINST.base_of_cluster cs χ hM hD, fun j => ?_⟩
    conv_lhs => rw [hG j]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold F79.winLift
    by_cases h : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
    · rw [ite_eq_left h, ite_eq_left (show lev (a i) ≤ lev (a' j) + 1 by simp only [lev]; exact_mod_cast h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ lev (a i) ≤ lev (a' j) + 1 by simp only [lev]; exact_mod_cast h),
        SGINST.deck_neg_one]
  obtain ⟨v, δ, Δ, hc⟩ := SGINST.clock cs χ hM
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  obtain ⟨μ, hμ, hμm⟩ := per_min (show (0 : ℤ) < (χ.order : ℤ) + 2 by positivity) hper hm
  have hper' : ∀ s, m (s + (((SGINST.gal cs χ hM).h : ℤ) + 2)) = m s := hper
  have hmat : (Matrix.of fun i j => p m (((levIdx χ (a' j) : ℤ) + 1) - F79.elapsed χ (levIdx χ (a' j) + 1) (a i))
        ((levIdx χ (a' j) : ℤ) + 1) * Gm i j) = Nv (SGINST.gal cs χ hM) lev a a' Gm m := by
    ext i j
    change p m (((levIdx χ (a' j) : ℤ) + 1) - F79.elapsed χ (levIdx χ (a' j) + 1) (a i)) ((levIdx χ (a' j) : ℤ) + 1) * Gm i j
      = vbr m (lev (a' j) + 1 - SGAL.Gal.Ew (SGINST.gal cs χ hM) lev (a i) (a' j)) (SGAL.Gal.Ew (SGINST.gal cs χ hM) lev (a i) (a' j)).toNat * Gm i j
    by_cases hfar : lev (a i) < lev (a' j) - (SGINST.gal cs χ hM).h
    · rw [hP.G_far hfar, mul_zero, mul_zero]
    · have hE : F79.elapsed χ (levIdx χ (a' j) + 1) (a i) = SGAL.Gal.Ew (SGINST.gal cs χ hM) lev (a i) (a' j) := by
        unfold F79.elapsed SGAL.Gal.Ew SGAL.Gal.kap
        rw [ite_eq_right hfar]
        by_cases h : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
        · rw [ite_eq_left h, ite_eq_left (show lev (a i) ≤ lev (a' j) + 1 by simp only [lev]; exact_mod_cast h)]
          simp only [lev]; push_cast; ring
        · rw [ite_eq_right h, ite_eq_right (show ¬ lev (a i) ≤ lev (a' j) + 1 by simp only [lev]; exact_mod_cast h)]
          simp only [lev, SGINST.gal_h]; push_cast; ring
      unfold p
      rw [hE, sub_sub_cancel]
  rw [hmat]
  exact ⟨det_ne_zero hP (SGINST.cov cs χ hM) hc Φ hΦ hper' hμ hμm, sign hP (SGINST.cov cs χ hM) hc Φ hΦ hper' hμ hμm⟩

/-- At a constant clock `2 cos ϑ` the function `p` is `sin ((t - s) ϑ) / sin ϑ`: -/
theorem p_const (ϑ : ℝ) {s t : ℤ} (h : s ≤ t) : Real.sin ϑ * p (fun _ => 2 * Real.cos ϑ) s t = Real.sin (((t - s : ℤ) : ℝ) * ϑ) := by
  unfold p
  rw [vbr_const, SGAL.brk_sin]
  congr 2
  have := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  exact_mod_cast this

end SIGNCLK

theorem SIGNCLK.unitProof_SIGNCLK : SIGNCLK.UNIT_SIGNCLK :=
  fun _ _ _ _ _ _ _ cs hM χ _ hper hm a a' ha ha' hC hD G hG => SIGNCLK.signClock cs χ hM hper hm a a' ha ha' hC hD G hG
