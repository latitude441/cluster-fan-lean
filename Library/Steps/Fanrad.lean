/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrho
public import Library.Base013.Eps
public import Library.Base026.MainOpt
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANRAD

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **the fan of a finite irreducible Coxeter group of rank `≥ 3` with more than `10` reflections is not polytopal**: for each colouring there is exactly one matrix `N(W)`; its spectral radius is
greater than `2`; each convex function on `V ⊕ iV` that is linear on each cone of the doubled cluster fan is linear; so no strictly convex function is linear on the cones, and the fan is neither the
fan of the faces nor the normal fan of a convex polytope. -/
def UNIT_FANRAD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    3 ≤ Fintype.card B → 10 < Nat.card {t : W // cs.IsReflection t} →
      ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω →
        (∃! N : Matrix B B ℝ, IsFanMatrix cs χ ω N) ∧
        ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →
          2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) ∧
          ∀ k, IsDecoration cs χ k →
            (∀ f, LinearOnCones cs χ ω k f → ConvexOn ℝ Set.univ f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
            (¬ ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P

/-! ## Part 1. The test for the spectral radius -/

section Test
open Matrix Filter Topology

/-- **the lower bound of the spectral radius**: a nonnegative matrix with `N y ≥ c y` for one vector `y ≥ 0`, `y ≠ 0`, has a spectral radius `≥ c` (Gelfand's formula) -/
theorem le_rho {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) {a : ι} (ha : 0 < y a) {c : ℝ} (hc : 0 < c)
    (hN : ∀ i, c * y i ≤ ∑ j, N i j * y j) : ENNReal.ofReal c ≤ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
  set A : Matrix ι ι ℂ := N.map (algebraMap ℝ ℂ) with hA
  -- the powers
  have pw : ∀ k : ℕ, ∀ i, c ^ k * y i ≤ (N ^ k *ᵥ y) i := by
    intro k
    induction k with
    | zero => intro i; rw [pow_zero, pow_zero, Matrix.one_mulVec, one_mul]
    | succ k ih =>
      intro i
      rw [pow_succ' N k, ← Matrix.mulVec_mulVec]
      calc c ^ (k + 1) * y i = c ^ k * (c * y i) := by ring
        _ ≤ c ^ k * ∑ j, N i j * y j := mul_le_mul_of_nonneg_left (hN i) (pow_pos hc k).le
        _ = ∑ j, N i j * (c ^ k * y j) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j, N i j * (N ^ k *ᵥ y) j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (h0 i j)
        _ = (N *ᵥ (N ^ k *ᵥ y)) i := rfl
  set y' : ι → ℂ := fun i => (y i : ℂ) with hy'
  have hy0 : 0 < ‖y'‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := congrFun h a
    simp only [hy', Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact ha.ne' this
  have Ak : ∀ k : ℕ, (A ^ k *ᵥ y') a = (((N ^ k *ᵥ y) a : ℝ) : ℂ) := by
    intro k
    have h1 : A ^ k = (N ^ k).map (algebraMap ℝ ℂ) := (Matrix.map_pow N (algebraMap ℝ ℂ) k).symm
    rw [h1]
    simp [Matrix.mulVec, dotProduct, hy']
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = y a / ‖y'‖ := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact div_pos ha hy0
  have low : ∀ k : ℕ, c ^ k * δ ≤ ‖A ^ k‖ := by
    intro k
    have h1 : ‖(A ^ k *ᵥ y') a‖ ≤ ‖A ^ k‖ * ‖y'‖ := (norm_le_pi_norm _ a).trans (Matrix.linfty_opNorm_mulVec _ _)
    rw [Ak, Complex.norm_real] at h1
    have h2 := (pw k a).trans ((le_abs_self _).trans h1)
    rw [hδ, ← mul_div_assoc, div_le_iff₀ hy0]; exact h2
  by_contra hlt
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hlt)
  have hrc : (r : ℝ) < c := by
    have h3 : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal c := by rwa [ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hc).1 h3
  have ev1 := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_lt_const h1
  have hr0 : (0 : ℝ) ≤ r := r.2
  have ev2 : ∀ᶠ n : ℕ in atTop, ((r : ℝ) / c) ^ n < δ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hc.le) ((div_lt_one hc).2 hrc)).eventually_lt_const δ0
  obtain ⟨n, ⟨h3, h4⟩, h5⟩ := ((ev1.and ev2).and (eventually_ge_atTop 1)).exists
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  have h6 := ENNReal.rpow_lt_rpow h3 hn
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at h6
  have h7 : ‖A ^ n‖ < (r : ℝ) ^ n := by exact_mod_cast h6
  have h8 := (low n).trans_lt h7
  rw [div_pow, div_lt_iff₀ (pow_pos hc n)] at h4
  linarith

/-- **the test**: `N ≥ 0`, `N_ij > 0` on the edges of a connected graph, `y ≥ 0`, `N y ≥ 2 y`, and `(N y)_b > 2 y_b` at one node `b`; then the spectral radius of `N` is greater than `2` -/
theorem rho_gt {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) {G : SimpleGraph ι} (hG : G.Connected) (hE : ∀ i j, G.Adj i j → 0 < N i j)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hN : ∀ i, 2 * y i ≤ ∑ j, N i j * y j) {b : ι} (hb : 2 * y b < ∑ j, N b j * y j) : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
  obtain ⟨T, hT⟩ : ∃ T : Matrix ι ι ℝ, T = 1 + N := ⟨_, rfl⟩
  have Tmul : ∀ (w : ι → ℝ) i, (T *ᵥ w) i = w i + ∑ j, N i j * w j := by
    intro w i; rw [hT, Matrix.add_mulVec, Matrix.one_mulVec]; rfl
  have pw : ∀ (k : ℕ) (w : ι → ℝ), (T ^ (k + 1)) *ᵥ w = T *ᵥ (T ^ k *ᵥ w) := by intro k w; rw [pow_succ', Matrix.mulVec_mulVec]
  have nn : ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∀ (k : ℕ) i, 0 ≤ (T ^ k *ᵥ w) i := by
    intro w hw k
    induction k with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]; exact hw i
    | succ k ih => intro i; rw [pw, Tmul]; exact add_nonneg (ih i) (Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (ih j))
  have mono : ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∀ (k : ℕ) i, w i ≤ (T ^ k *ᵥ w) i := by
    intro w hw k
    induction k with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      intro i; rw [pw, Tmul]
      have := Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (h0 i j) (nn w hw k j)
      linarith [ih i]
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, z = N *ᵥ y - (2 : ℝ) • y := ⟨_, rfl⟩
  have zi : ∀ i, z i = ∑ j, N i j * y j - 2 * y i := fun i => by rw [hz]; rfl
  have z0 : ∀ i, 0 ≤ z i := fun i => by rw [zi]; linarith [hN i]
  have zb : 0 < z b := by rw [zi]; linarith
  have spread : ∀ {i c : ι} (p : G.Walk i c), 0 < z c → ∀ k : ℕ, p.length ≤ k → 0 < (T ^ k *ᵥ z) i := by
    intro i c p
    induction p with
    | nil => intro h k _; exact h.trans_le (mono z z0 k _)
    | @cons u v w huv p ih =>
      intro h k hk
      rw [SimpleGraph.Walk.length_cons] at hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 := ih h k' (by omega)
      rw [pw, Tmul]
      have h2 : N u v * (T ^ k' *ᵥ z) v ≤ ∑ j, N u j * (T ^ k' *ᵥ z) j :=
        Finset.single_le_sum (f := fun j => N u j * (T ^ k' *ᵥ z) j) (fun j _ => mul_nonneg (h0 u j) (nn z z0 k' j)) (Finset.mem_univ v)
      have h3 := mul_pos (hE u v huv) h1
      have h4 := nn z z0 k' u
      linarith
  have hK : ∀ i, ∃ K : ℕ, ∀ k, K ≤ k → 0 < (T ^ k *ᵥ z) i := fun i => by
    obtain ⟨p⟩ := hG.preconnected i b
    exact ⟨p.length, fun k hk => spread p zb k hk⟩
  choose K hK using hK
  obtain ⟨m, hm⟩ : ∃ m, m = Finset.univ.sup K := ⟨_, rfl⟩
  have zp : ∀ i, 0 < (T ^ m *ᵥ z) i := fun i => hK i m (by rw [hm]; exact Finset.le_sup (Finset.mem_univ i))
  have comm : N *ᵥ (T ^ m *ᵥ y) = T ^ m *ᵥ (N *ᵥ y) := by
    have h1 : Commute N (T ^ m) := by rw [hT]; exact ((Commute.one_right N).add_right (Commute.refl N)).pow_right m
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1.eq]
  have key : ∀ i, ∑ j, N i j * (T ^ m *ᵥ y) j = 2 * (T ^ m *ᵥ y) i + (T ^ m *ᵥ z) i := fun i => by
    have h1 : T ^ m *ᵥ z = N *ᵥ (T ^ m *ᵥ y) - (2 : ℝ) • (T ^ m *ᵥ y) := by rw [hz, Matrix.mulVec_sub, Matrix.mulVec_smul, comm]
    rw [h1]
    show _ = 2 * (T ^ m *ᵥ y) i + ((N *ᵥ (T ^ m *ᵥ y)) i - 2 * (T ^ m *ᵥ y) i)
    rw [add_sub_cancel]; rfl
  have yp := nn y hy m
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset ι) (fun i => (T ^ m *ᵥ z) i / ((T ^ m *ᵥ y) i + 1)) ⟨b, Finset.mem_univ b⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (T ^ m *ᵥ z) i₀ / ((T ^ m *ᵥ y) i₀ + 1) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact div_pos (zp i₀) (by linarith [yp i₀])
  have hεi : ∀ i, ε * (T ^ m *ᵥ y) i ≤ (T ^ m *ᵥ z) i := fun i => by
    have h1 := hi₀ i (Finset.mem_univ i)
    rw [← hε] at h1
    have h2 := (le_div_iff₀ (by linarith [yp i])).1 h1
    linarith
  obtain ⟨a, ha⟩ : ∃ a, 0 < y a := by
    by_contra h
    push Not at h
    have h1 : ∀ i, y i = 0 := fun i => le_antisymm (h i) (hy i)
    simp [h1] at hb
  have h3 := le_rho h0 yp (ha.trans_le (mono y hy m a)) (show 0 < 2 + ε by linarith) fun i => by rw [key i]; linarith [hεi i]
  refine lt_of_lt_of_le ?_ h3
  rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  simpa using ε0

end Test

/-! ## Part 2. The numbers of an arm: the defect, the gain, the loss -/

/-! ## Real numbers: the solution of the rows on a chain -/

section Num

/-- the second form of `bd` -/
theorem bd_eq (θ : ℝ) (j : ℕ) : bd θ j = (1 + 2 * Real.cos θ) * Real.sin ((j : ℝ) * θ) + j * Real.sin θ * Real.cos ((j + 1 : ℝ) * θ) := by
  unfold VIII93U.bd
  rw [show (j : ℝ) * θ = (j + 1 : ℝ) * θ - θ by ring, Real.sin_sub]; ring

/-- the linear recursion of `bd` -/
theorem bd_lin (θ : ℝ) (j : ℕ) : bd θ (j + 2) + bd θ j = 2 * Real.cos θ * bd θ (j + 1) - 2 * Real.sin θ ^ 2 * Real.sin ((j + 2 : ℝ) * θ) := by
  unfold VIII93U.bd
  push_cast
  rw [show (j + 2 + 1 : ℝ) * θ = (j + 2 : ℝ) * θ + θ by ring, show (j + 1 + 1 : ℝ) * θ = (j + 2 : ℝ) * θ by ring, show (j + 1 : ℝ) * θ = (j + 2 : ℝ) * θ - θ by ring,
    Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
  ring

/-- the defect of two successive quotients -/
noncomputable def Zd (θ ψ : ℝ) (j : ℕ) : ℝ := bd θ j * Real.sin ((j + 1 : ℝ) * ψ) - bd θ (j + 1) * Real.sin ((j : ℝ) * ψ)

theorem Zd_zero (θ ψ : ℝ) : Zd θ ψ 0 = 0 := by unfold Zd; rw [bd_zero]; push_cast; simp

theorem Zd_step (θ ψ : ℝ) (j : ℕ) : Zd θ ψ (j + 1) = Zd θ ψ j + 2 * Real.sin ((j + 1 : ℝ) * ψ) *
    (Real.sin θ ^ 2 * Real.sin ((j + 2 : ℝ) * θ) - (Real.cos θ - Real.cos ψ) * bd θ (j + 1)) := by
  have h1 := bd_lin θ j
  have h2 := sin_trig ψ (j + 1 : ℝ)
  unfold Zd
  push_cast
  rw [show (j + 1 - 1 : ℝ) = j by ring] at h2
  rw [show (j + 1 + 1 : ℝ) = j + 2 by ring] at h2 ⊢
  rw [show j + 1 + 1 = j + 2 by ring]
  linear_combination bd θ (j + 1) * h2 - Real.sin ((j + 1 : ℝ) * ψ) * h1

theorem bd_one' (θ : ℝ) : bd θ 1 = 2 * (1 + Real.cos θ) * Real.sin θ * Real.cos θ := by rw [bd_one]; rfl

theorem bd_two' (θ : ℝ) : bd θ 2 = 4 * Real.sin θ * Real.cos θ * (2 * Real.cos θ - 1) * (1 + Real.cos θ) := by
  have h1 := bd_lin θ 0
  rw [bd_zero, zero_add, zero_add, bd_one'] at h1
  push_cast at h1
  rw [zero_add, Real.sin_two_mul] at h1
  have p := Real.sin_sq_add_cos_sq θ
  linear_combination h1 - 4 * Real.sin θ * Real.cos θ * p

variable {h : ℕ} {θ ψ : ℝ} (hθ : ((h : ℝ) + 2) * θ = Real.pi) (hψ : (h : ℝ) * ψ = Real.pi)

include hθ in
theorem ang0 : 0 < θ := by
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  exact (mul_pos_iff_of_pos_left (show (0 : ℝ) < h + 2 by linarith)).1 (by rw [hθ]; exact Real.pi_pos)

include hθ in
theorem half {j : ℕ} (hj : 2 * j ≤ h) : ((j : ℝ) + 1) * θ ≤ Real.pi / 2 ∧ (j : ℝ) * θ < Real.pi / 2 := by
  have θ0 := ang0 hθ
  have h1 : 2 * (j : ℝ) ≤ h := by exact_mod_cast hj
  have h2 : (2 * (j : ℝ) + 2) * θ ≤ (h + 2) * θ := mul_le_mul_of_nonneg_right (by linarith) θ0.le
  rw [hθ] at h2
  constructor
  · linarith
  · nlinarith

include hθ in
theorem bd_pos {j : ℕ} (h1 : 1 ≤ j) (hj : 2 * j ≤ h) : 0 < bd θ j := by
  have θ0 := ang0 hθ
  have hπ := Real.pi_pos
  obtain ⟨a1, a2⟩ := half hθ hj
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hθ2 : θ ≤ Real.pi / 2 := by nlinarith
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ0 (by linarith)
  have c0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ2⟩
  have sj : 0 < Real.sin ((j : ℝ) * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have a0 : 0 ≤ (j + 1 : ℝ) * θ := by positivity
  have cj : 0 ≤ Real.cos ((j + 1 : ℝ) * θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, a1⟩
  rw [bd_eq]
  have : 0 < (1 + 2 * Real.cos θ) * Real.sin ((j : ℝ) * θ) := mul_pos (by linarith) sj
  have : 0 ≤ j * Real.sin θ * Real.cos ((j + 1 : ℝ) * θ) := by positivity
  linarith

include hθ in
theorem bd_le {j : ℕ} (h1 : 1 ≤ j) (hj : 2 * j ≤ h) : bd θ j ≤ 4 * Real.sin ((j : ℝ) * θ) := by
  have θ0 := ang0 hθ
  have hπ := Real.pi_pos
  obtain ⟨a1, a2⟩ := half hθ hj
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hθ2 : θ < Real.pi / 2 := by nlinarith
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ0 (by linarith)
  have xθ0 : 0 < (j : ℝ) * θ := by positivity
  have sj : 0 < Real.sin ((j : ℝ) * θ) := Real.sin_pos_of_pos_of_lt_pi xθ0 (by linarith)
  have cj0 : 0 < Real.cos ((j : ℝ) * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, a2⟩
  have cj : Real.cos ((j + 1 : ℝ) * θ) ≤ Real.cos ((j : ℝ) * θ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi xθ0.le (by linarith) (by nlinarith)
  have g1 : (j : ℝ) * θ * Real.cos ((j : ℝ) * θ) ≤ Real.sin ((j : ℝ) * θ) := by
    have := (Real.lt_tan xθ0 a2).le
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ cj0] at this; exact this
  have g2 : (j : ℝ) * Real.sin θ * Real.cos ((j + 1 : ℝ) * θ) ≤ (j : ℝ) * θ * Real.cos ((j : ℝ) * θ) :=
    (mul_le_mul_of_nonneg_left cj (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sin_lt θ0).le (by linarith)) cj0.le)
  have g3 : (1 + 2 * Real.cos θ) * Real.sin ((j : ℝ) * θ) ≤ 3 * Real.sin ((j : ℝ) * θ) := mul_le_mul_of_nonneg_right (by linarith [Real.cos_le_one θ]) sj.le
  rw [bd_eq]; linarith

include hψ in
theorem sψ_pos {j : ℕ} (h1 : 1 ≤ j) (hj : j < h) : 0 < Real.sin ((j : ℝ) * ψ) := by
  have h2 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have ψ0 : 0 < ψ := (mul_pos_iff_of_pos_left h2).1 (by rw [hψ]; exact Real.pi_pos)
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hj' : (j : ℝ) < h := by exact_mod_cast hj
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hψ]; exact mul_lt_mul_of_pos_right hj' ψ0)

include hθ hψ in
/-- the terms of the defect are not negative -/
theorem term_nonneg (hh : 6 ≤ h) {j : ℕ} (hj : 2 * j + 6 ≤ h) : 0 ≤ Real.sin θ ^ 2 * Real.sin ((j + 2 : ℝ) * θ) - (Real.cos θ - Real.cos ψ) * bd θ (j + 1) := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have n1 := num1 hh hθ hψ
    rw [zero_add, bd_one']
    push_cast
    rw [zero_add, Real.sin_two_mul]
    have h7 : 0 < Real.sin θ * Real.cos θ := mul_pos h4 h5
    have h8 : (1 + Real.cos θ) * (Real.cos θ - Real.cos ψ) ≤ Real.sin θ ^ 2 := by nlinarith [sq_nonneg (Real.sin θ)]
    nlinarith
  · have n2 := num2 hh hθ hψ (j + 2) (by omega) (by omega)
    rw [show j + 2 - 1 = j + 1 by omega] at n2
    push_cast at n2
    linarith

include hθ hψ in
/-- the defect increases -/
theorem Zd_mono (hh : 6 ≤ h) {i j : ℕ} (hij : i ≤ j) (hj : 2 * j + 4 ≤ h) : Zd θ ψ i ≤ Zd θ ψ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega)).trans ?_
    rw [Zd_step]
    have h1 := term_nonneg hθ hψ hh (j := j) (by omega)
    have h2 := sψ_pos hψ (j := j + 1) (by omega) (by omega)
    push_cast at h2
    have := mul_nonneg h2.le h1
    linarith

include hθ hψ in
theorem Zd_nonneg (hh : 6 ≤ h) {j : ℕ} (hj : 2 * j + 4 ≤ h) : 0 ≤ Zd θ ψ j := by
  have := Zd_mono hθ hψ hh (Nat.zero_le j) hj
  rwa [Zd_zero] at this

include hθ hψ in
/-- the quotients `bd j / sin (j ψ)` decrease -/
theorem quot_anti (hh : 6 ≤ h) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 2 * n + 2 ≤ h) : bd θ n * Real.sin ((k : ℝ) * ψ) ≤ bd θ k * Real.sin ((n : ℝ) * ψ) := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hkn ih =>
    have h1 := ih (by omega)
    have h2 := Zd_nonneg hθ hψ hh (j := n) (by omega)
    unfold Zd at h2
    have s1 := sψ_pos hψ (j := n) (by omega) (by omega)
    have s2 := sψ_pos hψ (j := n + 1) (by omega) (by omega)
    have s3 := sψ_pos hψ (j := k) (by omega) (by omega)
    push_cast at s2 ⊢
    refine le_of_mul_le_mul_right ?_ s1
    have h3 := mul_le_mul_of_nonneg_right h1 s2.le
    have h4 := mul_le_mul_of_nonneg_right (sub_nonneg.1 h2) s3.le
    linarith

/-- the loss -/
noncomputable def lam (θ ψ : ℝ) : ℝ := 2 - 2 * Real.cos θ * Real.cos ψ - 2 * Real.sin θ * Real.sin ψ

/-- the gain of a simple arm of length `m` -/
noncomputable def gn (θ ψ : ℝ) (m : ℕ) : ℝ := bd θ m / bd θ (m + 1) - Real.sin ((m : ℝ) * ψ) / Real.sin ((m + 1 : ℝ) * ψ)

theorem lam_eq (θ ψ : ℝ) : lam θ ψ = 2 * (1 - Real.cos (ψ - θ)) := by unfold lam; rw [Real.cos_sub]; ring

theorem lam_nonneg (θ ψ : ℝ) : 0 ≤ lam θ ψ := by rw [lam_eq]; linarith [Real.cos_le_one (ψ - θ)]

theorem lam_le (θ ψ : ℝ) : lam θ ψ ≤ (ψ - θ) ^ 2 := by rw [lam_eq]; linarith [Real.one_sub_sq_div_two_le_cos (x := ψ - θ)]

include hθ hψ in
theorem gn_nonneg (hh : 6 ≤ h) {m : ℕ} (hm : 1 ≤ m) (hj : 2 * m + 4 ≤ h) : 0 ≤ gn θ ψ m := by
  have h1 := quot_anti hθ hψ hh hm (Nat.le_succ m) (by omega)
  have b1 := bd_pos hθ (j := m + 1) (by omega) (by omega)
  have s1 := sψ_pos hψ (j := m + 1) (by omega) (by omega)
  rw [Nat.succ_eq_add_one] at h1
  push_cast at h1 s1
  unfold gn
  rw [sub_nonneg, div_le_div_iff₀ s1 b1]
  linarith

include hθ hψ in
/-- **a lower bound of the gain** of an arm of length `≥ 2` -/
theorem gn_two (hh : 6 ≤ h) {m : ℕ} (hm : 2 ≤ m) (hj : 2 * m + 4 ≤ h) : Zd θ ψ 2 ≤ gn θ ψ m * (4 * Real.cos ψ ^ 2) := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  have b1 := bd_pos hθ (j := m + 1) (by omega) (by omega)
  have b2 := bd_le hθ (j := m + 1) (by omega) (by omega)
  have s1 := sψ_pos hψ (j := m + 1) (by omega) (by omega)
  have hz := Zd_mono hθ hψ hh hm hj
  have hz0 := Zd_nonneg hθ hψ hh hj
  have hπ := Real.pi_pos
  have ψ0 : 0 < ψ := by linarith
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hj' : 2 * (m : ℝ) + 4 ≤ h := by exact_mod_cast hj
  have a1 : ((m : ℝ) + 1) * ψ ≤ Real.pi / 2 - ψ := by
    have := mul_le_mul_of_nonneg_right hj' ψ0.le
    rw [hψ] at this; linarith
  have c1 : Real.sin (((m : ℝ) + 1) * ψ) ≤ Real.cos ψ := by
    rw [← Real.sin_pi_div_two_sub]
    have a0 : 0 ≤ ((m : ℝ) + 1) * ψ := by positivity
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a1
  have c2 : Real.sin (((m : ℝ) + 1) * θ) ≤ Real.sin (((m : ℝ) + 1) * ψ) := by
    have : ((m : ℝ) + 1) * θ ≤ ((m : ℝ) + 1) * ψ := mul_le_mul_of_nonneg_left h1.le (by linarith)
    have a0 : 0 ≤ ((m : ℝ) + 1) * θ := by positivity
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) this
  push_cast at b2 s1
  have e : gn θ ψ m = Zd θ ψ m / (bd θ (m + 1) * Real.sin (((m : ℝ) + 1) * ψ)) := by
    unfold gn Zd; rw [div_sub_div _ _ b1.ne' s1.ne']
  have d : bd θ (m + 1) * Real.sin (((m : ℝ) + 1) * ψ) ≤ 4 * Real.cos ψ ^ 2 := by
    calc bd θ (m + 1) * Real.sin (((m : ℝ) + 1) * ψ) ≤ (4 * Real.cos ψ) * Real.cos ψ :=
          mul_le_mul (by linarith) c1 s1.le (by linarith)
      _ = _ := by ring
  have dp := mul_pos b1 s1
  have g0 : 0 ≤ gn θ ψ m := by rw [e]; exact div_nonneg hz0 dp.le
  calc Zd θ ψ 2 ≤ Zd θ ψ m := hz
    _ = gn θ ψ m * (bd θ (m + 1) * Real.sin (((m : ℝ) + 1) * ψ)) := by rw [e]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left d g0

/-- the bracket of `Zd 2` -/
noncomputable def brk (θ ψ : ℝ) : ℝ :=
  Real.sin θ ^ 2 * (Real.cos θ + Real.cos ψ * (4 * Real.cos θ ^ 2 - 1)) - (Real.cos θ - Real.cos ψ) * (Real.cos θ * (1 + Real.cos θ) * (1 + 4 * Real.cos ψ * (2 * Real.cos θ - 1)))

theorem Zd_two (θ ψ : ℝ) : Zd θ ψ 2 = 4 * Real.sin θ * Real.sin ψ * brk θ ψ := by
  have h1 := Zd_step θ ψ 0
  have h2 := Zd_step θ ψ 1
  rw [Zd_zero, zero_add, zero_add, bd_one'] at h1
  rw [h1, show 1 + 1 = 2 from rfl, bd_two'] at h2
  push_cast at h2
  rw [zero_add, zero_add, one_mul, show (1 + 1 : ℝ) = 2 by norm_num, show (1 + 2 : ℝ) = 3 by norm_num, Real.sin_two_mul, Real.sin_two_mul, Real.sin_three_mul] at h2
  rw [h2]
  unfold brk
  have p := Real.sin_sq_add_cos_sq θ
  linear_combination (-16) * Real.sin θ ^ 3 * Real.sin ψ * Real.cos ψ * p

/-- the gain of an arm of length `1` -/
theorem gn_one (θ ψ : ℝ) (h1 : Real.sin θ ≠ 0) (h2 : Real.cos θ ≠ 0) (h3 : 2 * Real.cos θ - 1 ≠ 0) (h4 : 1 + Real.cos θ ≠ 0) (h5 : Real.sin ψ ≠ 0) (h6 : Real.cos ψ ≠ 0) :
    gn θ ψ 1 * (2 * Real.cos ψ * (2 * Real.cos θ - 1)) = 1 + Real.cos ψ - 2 * Real.cos θ := by
  unfold gn
  rw [show 1 + 1 = 2 from rfl, bd_one', bd_two']
  push_cast
  rw [one_mul, show (1 + 1 : ℝ) = 2 by norm_num, Real.sin_two_mul]
  field_simp
  ring

end Num

/-! ## Part 3. The rows of N(W): the Perron vector, the lower bounds, the dominant nodes -/

/-! ## The rows of `N(W)` -/

section Row
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-- the matrix `Γ` of the diagram: `Γ_ij = 2 cos (π / m_ij)` for `i ≠ j`, `Γ_ii = 0` -/
noncomputable def Gm (M : CoxeterMatrix B) (i j : B) : ℝ := 2 * F9.cosMatrix M i j

theorem Gm_form (i j : B) : (if i = j then 0 else -(2 * ⟪simpleRoot i, simpleRoot j⟫)) = Gm M i j := by
  unfold Gm
  rw [F9.Plane.cosMatrix_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, mul_zero]
  · rw [ite_eq_right h, ite_eq_right h, F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring

theorem Gm_symm (i j : B) : Gm M i j = Gm M j i := by
  unfold Gm; rw [F9.Plane.cosMatrix_apply, F9.Plane.cosMatrix_apply, M.symmetric i j]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem Gm_nonneg (cs : CoxeterSystem M W) (i j : B) : 0 ≤ Gm M i j := mul_nonneg zero_le_two (F9.Plane.cosMatrix_nonneg cs i j)

include hω in
/-- the wave equation of the vectors of the places -/
theorem wave {s : ℕ} {i : B} (hi : bit χ i = s % 2) : lv cs χ ω (s, i) + lv cs χ ω (s + 2, i) = ∑ j, Gm M i j • lv cs χ ω (s + 1, j) := by
  conv_lhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i))]
  exact Finset.sum_congr rfl fun j _ => by rw [up_eq hω hi, Gm_form]

include hω in
theorem lv_skip {q : ℕ} {i : B} (h : bit χ i ≠ q % 2) : lv cs χ ω (q + 1, i) = lv cs χ ω (q, i) := by
  unfold lv; rw [xw_succ, cl_ne cs χ hω h]

include hω hM in
/-- the row as a sum over the frame and the carrier -/
theorem row_sum {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (y : B → ℝ) :
    ∑ j, ent cs χ ω (s + 1) X b i j * y j = ∑ j, pc χ ω s X b i j * y j + ∑ x ∈ X, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) * y x.2 := by
  classical
  rw [← Finset.sum_fiberwise X (fun x : ℕ × B => x.2) fun x => Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) * y x.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ent
  rw [← (C.pc_eq hω hM hi hs hs' j).2.2.2, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

/-- the part of the frame of a row, for the vector `p` -/
noncomputable def zv (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i : B) : B →₀ ℝ :=
  Real.cos (ang χ) • (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - Real.sin (ang χ) • wv χ ω (s + 1) X b

include hω in
theorem sum_pc (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i : B) (p p' : B →₀ ℝ) (α α' : ℝ) {j j' : B} (h : zv χ ω s X b i = α • lv cs χ ω (s + 1, j) + α' • p')
    (hp : p' = 0 ∨ p' = lv cs χ ω (s + 1, j')) (y : B → ℝ) :
    ∑ l, pc χ ω s X b i l * y l = α * y j + α' * (if p' = 0 then 0 else y j') := by
  have e : ∀ l, pc χ ω s X b i l = α * (if l = j then 1 else 0) + α' * (if p' = 0 then 0 else if l = j' then 1 else 0) := fun l => by
    show ⟪rt cs χ (s + 1, l), zv χ ω s X b i⟫ = _
    rw [h, map_add, map_smul, map_smul, pr_same cs χ hω, smul_eq_mul, smul_eq_mul]
    by_cases h0 : p' = 0
    · rw [ite_eq_left h0, h0, map_zero]
    · rw [ite_eq_right h0, hp.resolve_left h0, pr_same cs χ hω]
  simp only [e, add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  · simp
  · by_cases h0 : p' = 0
    · simp [h0]
    · simp [h0]

/-! ### the Perron vector -/

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

theorem trig_rec (f : ℝ → ℝ) (ψ : ℝ) (hf : ∀ x, f (x + ψ) + f (x - ψ) = 2 * Real.cos ψ * f x) (r : ℝ) (t : ℕ) :
    f (((t + 2 : ℕ) : ℝ) * ψ - r) = 2 * Real.cos ψ * f (((t + 1 : ℕ) : ℝ) * ψ - r) - f ((t : ℝ) * ψ - r) := by
  have := hf (((t + 1 : ℕ) : ℝ) * ψ - r)
  push_cast at this ⊢
  rw [show ((t : ℝ) + 1) * ψ - r + ψ = (t + 2) * ψ - r by ring, show ((t : ℝ) + 1) * ψ - r - ψ = t * ψ - r by ring] at this
  linarith

include hω he in
/-- the two Perron functions with a phase `r` -/
theorem per_fun (r : ℝ) : ∃ P Q : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ (q : ℕ) (i : B), bit χ i = q % 2 →
    P (lv cs χ ω (q, i)) = v i * Real.cos ((q : ℝ) * (Real.pi / χ.order) - r) ∧ Q (lv cs χ ω (q, i)) = v i * Real.sin ((q : ℝ) * (Real.pi / χ.order) - r) := by
  have h1 := fn_seq (cs := cs) (χ := χ) (a := fun t : ℕ => Real.cos ((t : ℝ) * (Real.pi / χ.order) - r)) hω he
    (fun t => trig_rec Real.cos (Real.pi / χ.order) (fun x => by rw [Real.cos_add, Real.cos_sub]; ring) r t)
  have h2 := fn_seq (cs := cs) (χ := χ) (a := fun t : ℕ => Real.sin ((t : ℝ) * (Real.pi / χ.order) - r)) hω he
    (fun t => trig_rec Real.sin (Real.pi / χ.order) (fun x => by rw [Real.sin_add, Real.sin_sub]; ring) r t)
  refine ⟨fn M fun j => v j * Real.cos (((2 - bit χ j : ℕ) : ℝ) * (Real.pi / χ.order) - r), fn M fun j => v j * Real.sin (((2 - bit χ j : ℕ) : ℝ) * (Real.pi / χ.order) - r), fun q i hq => ⟨?_, ?_⟩⟩
  · have := h1 q i; rw [ite_eq_left hq] at this; exact this
  · have := h2 q i; rw [ite_eq_left hq] at this; exact this

include hω hM hv he in
/-- **the row of the Perron vector** -/
theorem row_perron {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) :
    ∑ j, ent cs χ ω (s + 1) X b i j * v j =
      (2 * Real.cos (ang χ) * Real.cos (Real.pi / χ.order) + 2 * Real.sin (ang χ) * Real.sin (Real.pi / χ.order)) * v i +
        ∑ x ∈ X, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) * v x.2 * (1 - Real.cos (ta χ (s + 1) x - ((s : ℝ) + 1 - x.1) * (Real.pi / χ.order))) := by
  rw [row_sum hω hM C hi hs hs']
  have hT := C.times hω hM hi hs hs'
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, Q, hPQ⟩ := per_fun hω he (((s : ℝ) + 1) * ψ)
  rw [← hψ] at hPQ ⊢
  have P1 := (hPQ s i hi).1
  have P2 := (hPQ (s + 2) i (by omega)).1
  have Q1 := (hPQ s i hi).2
  have Q2 := (hPQ (s + 2) i (by omega)).2
  push_cast at P1 P2 Q1 Q2
  rw [show (s : ℝ) * ψ - (s + 1) * ψ = -ψ by ring] at P1 Q1
  rw [show ((s : ℝ) + 2) * ψ - (s + 1) * ψ = ψ by ring] at P2 Q2
  rw [Real.cos_neg] at P1
  rw [Real.sin_neg] at Q1
  -- the part of the frame
  have e1 : ∑ j, pc χ ω s X b i j * v j = P (zv χ ω s X b i) := by
    conv_rhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (zv χ ω s X b i), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    show pc χ ω s X b i j * v j = pc χ ω s X b i j * P (lv cs χ ω (s + 1, j))
    have hb := bit_le χ j
    by_cases hj : bit χ j = s % 2
    · rw [(C.pc_eq hω hM hi hs hs' j).1 hj, zero_mul, zero_mul]
    · rw [(hPQ (s + 1) j (by omega)).1]
      push_cast
      rw [sub_self, Real.cos_zero, mul_one]
  have e2 : P (zv χ ω s X b i) = 2 * Real.cos (ang χ) * Real.cos ψ * v i - Real.sin (ang χ) * ∑ x ∈ X, b x * Real.cot (ta χ (s + 1) x) * (v x.2 * Real.cos (((s : ℝ) + 1 - x.1) * ψ)) := by
    unfold zv wv
    rw [map_sub, map_smul, map_smul, map_add, P1, P2, map_sum, smul_eq_mul, smul_eq_mul]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1, x.2) from rfl, (hPQ x.1 x.2 (C.plc x hx)).1, ← Real.cos_neg]
      congr 3; ring
  have e3 : 2 * Real.sin ψ * v i = ∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by
    have h1 := congrArg Q C.eq
    rw [Nat.add_sub_cancel, map_sub, Q1, show s + 1 + 1 = s + 2 from rfl, Q2, map_sum] at h1
    have h2 : ∑ x ∈ X, Q (b x • lv cs χ ω x) = -∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1, x.2) from rfl, (hPQ x.1 x.2 (C.plc x hx)).2,
        show (x.1 : ℝ) * ψ - (s + 1) * ψ = -(((s : ℝ) + 1 - x.1) * ψ) by ring, Real.sin_neg]; ring
    rw [h2] at h1
    linarith
  rw [e1, e2]
  have e4 : (2 * Real.cos (ang χ) * Real.cos ψ + 2 * Real.sin (ang χ) * Real.sin ψ) * v i =
      2 * Real.cos (ang χ) * Real.cos ψ * v i + Real.sin (ang χ) * ∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by rw [← e3]; ring
  rw [e4, Finset.mul_sum, Finset.mul_sum, sub_add, add_assoc, sub_eq_add_neg, neg_sub]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h2 := (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1
  rw [Real.cos_sub, Real.cot_eq_cos_div_sin]
  field_simp
  ring

include hω hM in
/-- the lower bounds of the entries: `N_ij ≥ Γ_ij / (2 cos θ)`; and `N_ij ≥ cos θ Γ_ij` if all places of the carrier are half a turn away -/
theorem ent_low {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    (hc : 0 < Real.cos (ang χ)) (j : B) :
    Gm M i j ≤ 2 * Real.cos (ang χ) * ent cs χ ω (s + 1) X b i j ∧ ((∀ x ∈ X, ta χ (s + 1) x = Real.pi / 2) → Real.cos (ang χ) * Gm M i j ≤ ent cs χ ω (s + 1) X b i j) := by
  have hT := C.times hω hM hi hs hs'
  have h2 := ord_two cs χ hω hM
  have ha := ang_pos χ
  have hL := ang_mul χ
  have h2' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have s0 : 0 < Real.sin (ang χ) := Real.sin_pos_of_pos_of_lt_pi ha (by nlinarith)
  have r0 : 0 ≤ ∑ x ∈ X with x.2 = j, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) := Finset.sum_nonneg fun x hx => by
    have hx := (Finset.mem_filter.1 hx).1
    exact div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1.le
  have e : ent cs χ ω (s + 1) X b i j = pc χ ω s X b i j + ∑ x ∈ X with x.2 = j, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) := by
    unfold ent; rw [← (C.pc_eq hω hM hi hs hs' j).2.2.2]
  suffices h : Gm M i j ≤ 2 * Real.cos (ang χ) * pc χ ω s X b i j ∧ ((∀ x ∈ X, ta χ (s + 1) x = Real.pi / 2) → Real.cos (ang χ) * Gm M i j ≤ pc χ ω s X b i j) by
    rw [e]
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)), fun h' => (h.2 h').trans (by linarith)⟩
  have hb := bit_le χ j
  by_cases hj : bit χ j = s % 2
  · have hc' : χ.colour i = χ.colour j := by rw [(col_iff cs χ i s).2 hi, (col_iff cs χ j s).2 hj]
    have hG : Gm M i j = 0 := by
      rw [← Gm_form (M := M)]
      by_cases h : i = j
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h hc']; ring
    rw [(C.pc_eq hω hM hi hs hs' j).1 hj, hG]; simp
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have g0 : ∀ x ∈ X, 0 ≤ b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := fun x hx => by
    have h1 := hT x hx
    exact mul_nonneg (C.pos x hx).le (sgn cs χ hω hM (x := (s + 1, j)) (y := x) (by show bit χ j = (s + 1) % 2; omega) (C.plc x hx) (by show x.1 < s + 1; omega) (by show s + 1 + 1 ≤ _; omega))
  have P := C.pair hω (j := j) hi
  have hG : Gm M i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := by rw [P, ← Gm_form (M := M), ite_eq_right hij]
  have e2 : pc χ ω s X b i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ * (Real.cos (ang χ) - Real.sin (ang χ) * Real.cot (ta χ (s + 1) x)) := by
    unfold pc
    rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul, Gm_form, hG]
    unfold wv
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  refine ⟨?_, fun h => ?_⟩
  · rw [hG, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 := (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1
    have h3 : 1 ≤ 2 * Real.cos (ang χ) * (Real.cos (ang χ) - Real.sin (ang χ) * Real.cot (ta χ (s + 1) x)) := by
      have h4 : 0 ≤ Real.sin (ta χ (s + 1) x - 2 * ang χ) := by
        have t1 : ((s : ℝ) + 2) ≤ x.1 + χ.order := by exact_mod_cast (hT x hx).1
        have t2 : (x.1 : ℝ) ≤ s := by exact_mod_cast (hT x hx).2
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
        · unfold ta; push_cast
          have := mul_nonneg (sub_nonneg.2 t2) ha.le
          linarith
        · unfold ta; push_cast
          have : ((s : ℝ) + 1 + 1 - x.1) * ang χ ≤ (χ.order + 2) * ang χ := mul_le_mul_of_nonneg_right (by linarith) ha.le
          linarith
      rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul] at h4
      rw [Real.cot_eq_cos_div_sin]
      refine le_of_mul_le_mul_right ?_ h1
      have e5 : 2 * Real.cos (ang χ) * (Real.cos (ang χ) - Real.sin (ang χ) * (Real.cos (ta χ (s + 1) x) / Real.sin (ta χ (s + 1) x))) * Real.sin (ta χ (s + 1) x) =
          2 * Real.cos (ang χ) * (Real.cos (ang χ) * Real.sin (ta χ (s + 1) x) - Real.sin (ang χ) * Real.cos (ta χ (s + 1) x)) := by field_simp
      rw [e5]; linarith
    have := mul_le_mul_of_nonneg_left h3 (g0 x hx)
    linarith
  · rw [hG, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => le_of_eq ?_
    rw [h x hx, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]; ring

/-! ### dominant nodes -/

include hω hM hv he in
/-- **dominant nodes** (Lemma 4): if `v_j ≤ v_i` for all nodes `j` whose simple root is in the orbit of `± α_i`, then the places of the carrier of `i` are near half a turn -/
theorem dom_times {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    (hdom : ∀ j, (∃ g : W, ϱ g (simpleRoot i) = simpleRoot j ∨ ϱ g (simpleRoot i) = -simpleRoot j) → v j ≤ v i) :
    ∀ x ∈ X, χ.order < 2 * (s + 2 - x.1) ∧ 2 * s < 2 * x.1 + χ.order := by
  classical
  have hT := C.times hω hM hi hs hs'
  have h2 := ord_two cs χ hω hM
  -- the latest place
  have hne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := C.eq
    rw [h0, Finset.sum_empty, Nat.add_sub_cancel, show s + 1 + 1 = s + 2 from rfl, ← two_rt cs χ hω hi] at h1
    have h3 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    have h4 := rt_same cs χ s i i
    rw [h3, F16.Glue.geometricForm_simpleRoot_self] at h4
    simp at h4
  obtain ⟨a, haX, hamax⟩ := Finset.exists_max_image X (fun x => x.1) hne
  have pa : bit χ a.2 = a.1 % 2 := C.plc a haX
  have ba := C.pos a haX
  suffices main : χ.order < 2 * (s + 2 - a.1) by
    have all : ∀ x ∈ X, χ.order < 2 * (s + 2 - x.1) := fun x hx => by have := hamax x hx; omega
    obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
    obtain ⟨m1, -, -, -, -⟩ := C.mirror hω hM hs1 hs2 hi hs hs'
    intro x hx
    refine ⟨all x hx, ?_⟩
    have h3 := all _ (m1 x hx)
    have h4 : (mir χ st s x).1 = 2 * (s + 1) - χ.order - x.1 := rfl
    have h5 := hT x hx
    omega
  -- the coefficient of the latest place is a product of two roots
  have key : b a = -(2 * ⟪rt cs χ a, rt cs χ (s + 2, i)⟫) := by
    have E := C.eq
    rw [Nat.add_sub_cancel, show s + 1 + 1 = s + 2 from rfl] at E
    have E2 : ∑ x ∈ X, b x • ((2 : ℝ) • rt cs χ x) = (2 : ℝ) • rt cs χ (s, i) - (2 : ℝ) • rt cs χ (s + 2, i) := by
      have h3 : ∀ x ∈ X, b x • ((2 : ℝ) • rt cs χ x) = b x • lv cs χ ω x - ϱ (χ.prod true * χ.prod false) (b x • lv cs χ ω x) := fun x hx => by
        rw [show rt cs χ x = rt cs χ (x.1, x.2) from rfl, two_rt cs χ hω (C.plc x hx), lv_two, map_smul, smul_sub]
      rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, ← map_sum, ← E, two_rt cs χ hω hi, two_rt cs χ hω (q := s + 2) (j := i) (by omega), map_sub, ← lv_two, ← lv_two]
    have E3 := congrArg (fun w => ⟪w, lv cs χ ω a⟫) E2
    simp only [map_sum, map_sub, map_smul, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at E3
    rw [Finset.sum_eq_single a] at E3
    · have h4 : ⟪rt cs χ a, lv cs χ ω a⟫ = 1 := by
        have := pr_same cs χ hω a.1 a.2 a.2
        rwa [ite_eq_left rfl] at this
      have h5 := congrArg (fun w => ⟪rt cs χ (s + 2, i), w⟫) (two_rt cs χ hω (q := a.1) (j := a.2) pa)
      simp only [map_sub, map_smul, smul_eq_mul] at h5
      have h6 : ⟪rt cs χ (s + 2, i), lv cs χ ω (a.1 + 2, a.2)⟫ = ⟪rt cs χ (s, i), lv cs χ ω (a.1, a.2)⟫ := by
        rw [rt_two, lv_two, F16.Glue.geometricForm_geometricRepresentation]
      rw [h6] at h5
      rw [h4] at E3
      have h7 := F16.Glue.geometricForm_comm (M := M) (rt cs χ (s + 2, i)) (rt cs χ a)
      have h8 : ⟪rt cs χ (s + 2, i), rt cs χ (a.1, a.2)⟫ = ⟪rt cs χ (s + 2, i), rt cs χ a⟫ := rfl
      have h9 : ⟪rt cs χ (s, i), lv cs χ ω (a.1, a.2)⟫ = ⟪rt cs χ (s, i), lv cs χ ω a⟫ := rfl
      have h10 : ⟪rt cs χ (s + 2, i), lv cs χ ω (a.1, a.2)⟫ = ⟪rt cs χ (s + 2, i), lv cs χ ω a⟫ := rfl
      rw [h8, h9, h10] at h5
      linarith
    · intro x hx hxa
      rw [C.cmp x hx a haX hxa (hamax x hx)]; ring
    · intro h; exact absurd haX h
  -- the reflected root
  obtain ⟨g, hg⟩ : ∃ g, g = xw cs χ a.1 * cs.simple a.2 * (xw cs χ a.1)⁻¹ * xw cs χ (s + 2) := ⟨_, rfl⟩
  have hd : ϱ g (simpleRoot i) = rt cs χ (s + 2, i) + b a • rt cs χ a := by
    rw [hg, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_conj_apply]
    show rt cs χ (s + 2, i) - (2 * ⟪rt cs χ a, rt cs χ (s + 2, i)⟫) • rt cs χ a = _
    rw [key, neg_smul, sub_eq_add_neg]
  obtain ⟨t, -, j, hj, hdj⟩ := root_level (cs := cs) (χ := χ) hM hω g i
  have hvj : v j ≤ v i := by
    refine hdom j ⟨(xw cs χ t)⁻¹ * g, ?_⟩
    rw [F16.Glue.geometricRepresentation_mul_apply]
    rcases hdj with h | h
    · left; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
    · right; rw [h, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply]
  -- the projection to the Perron plane
  have hh' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hπ := Real.pi_pos
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  have hψh : (χ.order : ℝ) * ψ = Real.pi := by rw [hψ]; field_simp
  have ψ0 : 0 < ψ := by rw [hψ]; positivity
  have S0 : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi ψ0 (by nlinarith)
  obtain ⟨P, Q, hPQ⟩ := per_fun hω he 0
  rw [← hψ] at hPQ
  have rP : ∀ (q : ℕ) (l : B), bit χ l = q % 2 → P (rt cs χ (q, l)) = v l * Real.sin ψ * Real.sin (((q : ℝ) + 1) * ψ) ∧ Q (rt cs χ (q, l)) = -(v l * Real.sin ψ * Real.cos (((q : ℝ) + 1) * ψ)) := by
    intro q l hl
    have h3 := two_rt cs χ hω hl
    have h4 := congrArg P h3
    have h5 := congrArg Q h3
    have h6 := hPQ q l hl
    have h7 := hPQ (q + 2) l (by omega)
    rw [map_smul, map_sub, h6.1, h7.1, smul_eq_mul] at h4
    rw [map_smul, map_sub, h6.2, h7.2, smul_eq_mul] at h5
    push_cast at h4 h5
    rw [sub_zero, sub_zero, show (q : ℝ) * ψ = ((q : ℝ) + 1) * ψ - ψ by ring, show ((q : ℝ) + 2) * ψ = ((q : ℝ) + 1) * ψ + ψ by ring] at h4 h5
    rw [Real.cos_sub, Real.cos_add] at h4
    rw [Real.sin_sub, Real.sin_add] at h5
    constructor <;> linarith
  have n1 := rP (s + 2) i (by omega)
  have n2 := rP a.1 a.2 pa
  have n3 := rP t j hj
  have eP := congrArg P hd
  have eQ := congrArg Q hd
  rw [map_add, map_smul, smul_eq_mul, n1.1, show rt cs χ a = rt cs χ (a.1, a.2) from rfl, n2.1] at eP
  rw [map_add, map_smul, smul_eq_mul, n1.2, show rt cs χ a = rt cs χ (a.1, a.2) from rfl, n2.2] at eQ
  have norm : P (ϱ g (simpleRoot i)) ^ 2 + Q (ϱ g (simpleRoot i)) ^ 2 = (v j * Real.sin ψ) ^ 2 := by
    have p := Real.sin_sq_add_cos_sq (((t : ℝ) + 1) * ψ)
    have h3 : (P (rt cs χ (t, j))) ^ 2 + (Q (rt cs χ (t, j))) ^ 2 = (v j * Real.sin ψ) ^ 2 := by
      rw [n3.1, n3.2]; linear_combination (v j * Real.sin ψ) ^ 2 * p
    rcases hdj with h | h
    · rw [h]; exact h3
    · rw [h, map_neg, map_neg, neg_sq, neg_sq]; exact h3
  rw [eP, eQ] at norm
  by_contra hlt
  have hta := hT a haX
  have hcos : 0 ≤ Real.cos ((((s + 2 : ℕ) : ℝ) + 1) * ψ - ((a.1 : ℝ) + 1) * ψ) := by
    have h3 : 2 * (((s + 2 - a.1 : ℕ) : ℝ)) ≤ χ.order := by exact_mod_cast (not_lt.1 hlt)
    rw [Nat.cast_sub (by omega)] at h3
    have h4 : (((s + 2 : ℕ) : ℝ) + 1) * ψ - ((a.1 : ℝ) + 1) * ψ = (((s + 2 : ℕ) : ℝ) - a.1) * ψ := by ring
    have h5 : (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) - a.1 := by
      have : (a.1 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : a.1 ≤ s + 2)
      linarith
    rw [h4]
    refine Real.cos_nonneg_of_mem_Icc ⟨by have := mul_nonneg h5 ψ0.le; linarith, ?_⟩
    have := mul_le_mul_of_nonneg_right h3 ψ0.le
    rw [hψh] at this; linarith
  rw [Real.cos_sub] at hcos
  have p1 := Real.sin_sq_add_cos_sq ((((s + 2 : ℕ) : ℝ) + 1) * ψ)
  have p2 := Real.sin_sq_add_cos_sq (((a.1 : ℝ) + 1) * ψ)
  have expand : (v j * Real.sin ψ) ^ 2 = (v i * Real.sin ψ) ^ 2 + 2 * b a * (v i * v a.2 * Real.sin ψ ^ 2) *
      (Real.cos ((((s + 2 : ℕ) : ℝ) + 1) * ψ) * Real.cos (((a.1 : ℝ) + 1) * ψ) + Real.sin ((((s + 2 : ℕ) : ℝ) + 1) * ψ) * Real.sin (((a.1 : ℝ) + 1) * ψ)) + (b a * v a.2 * Real.sin ψ) ^ 2 := by
    rw [← norm]; linear_combination (v i * Real.sin ψ) ^ 2 * p1 + (b a * v a.2 * Real.sin ψ) ^ 2 * p2
  have q1 : 0 < (b a * v a.2 * Real.sin ψ) ^ 2 := by have := hv a.2; positivity
  have q2 : 0 ≤ 2 * b a * (v i * v a.2 * Real.sin ψ ^ 2) * (Real.cos ((((s + 2 : ℕ) : ℝ) + 1) * ψ) * Real.cos (((a.1 : ℝ) + 1) * ψ) + Real.sin ((((s + 2 : ℕ) : ℝ) + 1) * ψ) * Real.sin (((a.1 : ℝ) + 1) * ψ)) := by
    have := hv a.2; have := hv i; exact mul_nonneg (by positivity) hcos
  have q3 : (v j * Real.sin ψ) ^ 2 ≤ (v i * Real.sin ψ) ^ 2 :=
    pow_le_pow_left₀ (mul_pos (hv j) S0).le (mul_le_mul_of_nonneg_right hvj S0.le) 2
  linarith

end Row

/-! ## Part 4. The rows of an arm -/

/-! ## The rows of a simple arm -/

section Arms
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- **a simple arm**: the nodes `e 1, …, e m`, each one joined by a simple edge to the next one (`e (m + 1)` is the last next one) and to the one before, and to no other node -/
def Arm (M : CoxeterMatrix B) (e : ℕ → B) (m : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → ∀ j, Gm M (e k) j = (if j = e (k + 1) then 1 else 0) + (if 2 ≤ k ∧ j = e (k - 1) then 1 else 0)

theorem adj_of_Gm {i j : B} (h : Gm M i j ≠ 0) : i ≠ j ∧ M i j ≠ 2 := by
  constructor
  · intro e; apply h; unfold Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_left e, mul_zero]
  · intro e; apply h; unfold Gm; rw [F9.Plane.cosMatrix_apply, e]
    by_cases h' : i = j
    · rw [ite_eq_left h', mul_zero]
    · rw [ite_eq_right h', Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero]

variable {e : ℕ → B} {m : ℕ}

theorem Arm.next (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : Gm M (e k) (e (k + 1)) ≠ 0 := by
  rw [A k h1 hk, ite_eq_left rfl]
  split_ifs <;> norm_num

theorem Arm.bits (A : Arm M e m) (χ : Bicolouring cs) : ∀ k, 1 ≤ k → k ≤ m + 1 → bit χ (e k) = (bit χ (e 1) + k + 1) % 2 := by
  intro k h1
  induction k, h1 using Nat.le_induction with
  | base => intro _; have := bit_le χ (e 1); omega
  | succ k h1 ih =>
    intro hk
    have h2 := adj_of_Gm (A.next h1 (by omega))
    have h3 := bit_adj χ h2.1 h2.2
    have h4 := ih (by omega)
    omega

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-- the vectors of an arm, `0` at the place `0` -/
noncomputable def Lk (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (e : ℕ → B) (k q : ℕ) : B →₀ ℝ := if k = 0 then 0 else lv cs χ ω (q, e k)

theorem Lk_pos {k : ℕ} (hk : 1 ≤ k) (q : ℕ) : Lk χ ω e k q = lv cs χ ω (q, e k) := by unfold Lk; rw [ite_eq_right (by omega)]

include hω in
theorem Arm.wave (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) {s : ℕ} (hi : bit χ (e k) = s % 2) :
    Lk χ ω e k s + Lk χ ω e k (s + 2) = Lk χ ω e (k + 1) (s + 1) + Lk χ ω e (k - 1) (s + 1) := by
  rw [Lk_pos h1, Lk_pos h1, Lk_pos (by omega), FANRAD.wave hω hi]
  have h2 : ∀ j, Gm M (e k) j • lv cs χ ω (s + 1, j) = (if j = e (k + 1) then lv cs χ ω (s + 1, j) else 0) + (if j = e (k - 1) then (if 2 ≤ k then lv cs χ ω (s + 1, j) else 0) else 0) := fun j => by
    rw [A k h1 hk, add_smul, ite_smul, ite_smul, one_smul, zero_smul]
    congr 1
    by_cases a : 2 ≤ k <;> by_cases b : j = e (k - 1) <;> simp [a, b]
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  congr 1
  unfold Lk
  by_cases a : 2 ≤ k
  · rw [ite_eq_left a, ite_eq_right (by omega)]
  · rw [ite_eq_right a, ite_eq_left (by omega)]

include hω in
theorem Arm.I (A : Arm M e m) : ∀ k, k ≤ m → ∀ q, bit χ (e 1) = q % 2 → Lk χ ω e (k + 1) (q + k) - Lk χ ω e k (q + k + 1) = lv cs χ ω (q, e 1) := by
  intro k
  induction k with
  | zero => intro _ q _; simp [Lk]
  | succ k ih =>
    intro hk q hq
    have hb := A.bits χ (k + 1) (by omega) (by omega)
    have w := A.wave (χ := χ) hω (k := k + 1) (by omega) hk (s := q + k) (by omega)
    rw [Nat.add_sub_cancel] at w
    rw [← ih (by omega) q hq, sub_eq_sub_iff_add_eq_add]
    exact w.symm

include hω in
theorem Arm.II (A : Arm M e m) : ∀ k, k ≤ m → ∀ q, bit χ (e 1) = (q + 1 + k) % 2 → Lk χ ω e (k + 1) (q + 1) - Lk χ ω e k q = lv cs χ ω (q + 1 + k, e 1) := by
  intro k
  induction k with
  | zero => intro _ q _; simp [Lk]
  | succ k ih =>
    intro hk q hq
    have hb := A.bits χ (k + 1) (by omega) (by omega)
    have w := A.wave (χ := χ) hω (k := k + 1) (by omega) hk (s := q) (by omega)
    rw [Nat.add_sub_cancel] at w
    rw [show q + 1 + (k + 1) = q + 1 + 1 + k by omega, ← ih (by omega) (q + 1) (by omega), sub_eq_sub_iff_add_eq_add, add_comm (Lk χ ω e (k + 1) (q + 1 + 1))]
    exact w.symm

theorem two_sum {V α : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq α] (x y : α) (f : α → V) :
    ∑ z ∈ ({x, y} : Finset α), ((if z = x then (1 : ℝ) else 0) + (if z = y then 1 else 0)) • f z = f x + f y := by
  simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω hs1 hs2 in
/-- the carrier of an arm node -/
theorem Arm.carrier (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) (hkh : 2 * k ≤ χ.order) {s : ℕ} (hi : bit χ (e k) = s % 2) (hs' : χ.order ≤ s + 1) :
    CarrierAt cs χ ω (s + 1) (e k) {(s + 1 - k, e 1), (s + 1 + k - χ.order, st (e 1))}
      (fun z => (if z = (s + 1 - k, e 1) then 1 else 0) + (if z = (s + 1 + k - χ.order, st (e 1)) then 1 else 0)) := by
  have hb := A.bits χ k h1 (by omega)
  have hb' := A.bits χ (k + 1) (by omega) (by omega)
  have hle := bit_le χ (e 1)
  have hst := hs1 (e 1)
  have hle' := bit_le χ (st (e 1))
  have I1 := A.I (χ := χ) hω k hk (s + 1 - k) (by omega)
  rw [show s + 1 - k + k = s + 1 by omega] at I1
  have I2 := A.II (χ := χ) hω k hk s (by omega)
  have I3 := A.II (χ := χ) hω k hk (s + 2) (by omega)
  have ne : e (k + 1) ≠ e k := (adj_of_Gm (A.next h1 hk)).1.symm
  rw [Lk_pos (by omega), Lk_pos h1] at I1 I2 I3
  have hx' : lv cs χ ω (s + 1 + k, e 1) = -lv cs χ ω (s + 1 + k - χ.order, st (e 1)) := by
    have := hs2 (e 1) (s + 1 + k - χ.order) (by omega)
    rwa [show s + 1 + k - χ.order + χ.order = s + 1 + k by omega] at this
  have hr' : rt cs χ (s + 1 + k, e 1) = -rt cs χ (s + 1 + k - χ.order, st (e 1)) := by
    have := rt_star cs χ hω hs1 hs2 (e 1) (s + 1 + k - χ.order) (by omega)
    rwa [show s + 1 + k - χ.order + χ.order = s + 1 + k by omega] at this
  have r1 : rt cs χ (s + 1 + k, e 1) = rt cs χ (s + 1, e (k + 1)) - rt cs χ (s, e k) := by
    have a1 := two_rt cs χ hω (q := s + 1 + k) (j := e 1) (by omega)
    have a2 := two_rt cs χ hω (q := s + 1) (j := e (k + 1)) (by omega)
    have a3 := two_rt cs χ hω (q := s) (j := e k) hi
    rw [show s + 1 + k + 2 = s + 2 + 1 + k by omega, ← I2, ← I3] at a1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    show (2 : ℝ) • rt cs χ (s + 1 + k, e 1) = (2 : ℝ) • (rt cs χ (s + 1, e (k + 1)) - rt cs χ (s, e k))
    rw [smul_sub, a1, a2, a3, show s + 1 + 2 = s + 2 + 1 by omega]
    abel
  have z0 : ⟪rt cs χ (s + 1 + k - χ.order, st (e 1)), lv cs χ ω (s + 1 - k, e 1)⟫ = 0 := by
    have b1 : ⟪rt cs χ (s + 1, e (k + 1)), lv cs χ ω (s + 1, e (k + 1))⟫ = 1 := by rw [pr_same cs χ hω, ite_eq_left rfl]
    have b2 : ⟪rt cs χ (s + 1, e (k + 1)), lv cs χ ω (s + 1 + 1, e k)⟫ = 0 := by
      rw [lv_skip hω (q := s + 1) (i := e k) (by omega), pr_same cs χ hω, ite_eq_right ne]
    have b3 : ⟪rt cs χ (s, e k), lv cs χ ω (s + 1, e (k + 1))⟫ = 0 := by
      rw [lv_skip hω (q := s) (i := e (k + 1)) (by omega), pr_same cs χ hω, ite_eq_right ne.symm]
    have b4 : ⟪rt cs χ (s, e k), lv cs χ ω (s + 1 + 1, e k)⟫ = -1 := by
      rw [show s + 1 + 1 = s + 2 from rfl, antisym cs χ hω hi (q := s + 2) (j := e k) (by omega), pr_same cs χ hω, ite_eq_left rfl]
    have b5 : ⟪rt cs χ (s + 1 + k, e 1), lv cs χ ω (s + 1 - k, e 1)⟫ = 0 := by
      rw [r1, ← I1]
      simp only [map_sub, LinearMap.sub_apply]
      rw [b1, b2, b3, b4]; norm_num
    rw [hr', map_neg, LinearMap.neg_apply, neg_eq_zero] at b5
    exact b5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨by show s + 1 ≤ s + 1 - k + χ.order; omega, by show s + 1 - k ≤ s + 1 + 1; omega⟩
    · rw [Finset.mem_singleton.1 hx]
      exact ⟨by show s + 1 ≤ s + 1 + k - χ.order + χ.order; omega, by show s + 1 + k - χ.order ≤ s + 1 + 1; omega⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · show bit χ (e 1) = (s + 1 - k) % 2; omega
    · rw [Finset.mem_singleton.1 hx]; show bit χ (st (e 1)) = (s + 1 + k - χ.order) % 2; omega
  · intro x hx y hy hxy hle2
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · rw [Finset.mem_singleton.1 hy] at hxy hle2 ⊢
      have h5 : s + 1 - k ≤ s + 1 + k - χ.order := hle2
      have h6 : s + 1 + k - χ.order = s + 1 - k := by omega
      rw [h6, pr_same cs χ hω, ite_eq_right]
      intro h7; exact hxy (by rw [h6, ← h7])
    · rw [Finset.mem_singleton.1 hx]; exact z0
    · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
  · intro x hx
    show (0 : ℝ) < _
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [ite_eq_left rfl]; split_ifs <;> norm_num
    · rw [Finset.mem_singleton.1 hx, ite_eq_left (rfl : (s + 1 + k - χ.order, st (e 1)) = _)]; split_ifs <;> norm_num
  · rw [two_sum, Nat.add_sub_cancel]
    have h8 : lv cs χ ω (s + 1 + k - χ.order, st (e 1)) = -lv cs χ ω (s + 1 + k, e 1) := by rw [hx', neg_neg]
    rw [h8, ← I1, ← I2]
    abel

include hω hM hs1 hs2 in
/-- **the row of an arm node** -/
theorem Arm.row (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) (hkh : 2 * k ≤ χ.order) {s : ℕ} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ}
    (C : CarrierAt cs χ ω (s + 1) (e k) X b) (hi : bit χ (e k) = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (y : B → ℝ) :
    Real.sin (((k : ℝ) + 1) * ang χ) * ∑ j, ent cs χ ω (s + 1) X b (e k) j * y j =
      Real.sin ((k : ℝ) * ang χ) * y (e (k + 1)) + (if 2 ≤ k then Real.sin (((k : ℝ) + 2) * ang χ) * y (e (k - 1)) else 0) + Real.sin (ang χ) * (y (e 1) + y (st (e 1))) := by
  classical
  have hb := A.bits χ k h1 (by omega)
  have hle := bit_le χ (e 1)
  have hst := hs1 (e 1)
  have C0 := A.carrier hω hs1 hs2 h1 hk hkh hi hs'
  obtain ⟨hX, hb0⟩ := carrier_unique hω hM hi hs C C0
  have ha := ang_pos χ
  have hL := ang_mul χ
  have hkr : 2 * (k : ℝ) ≤ χ.order := by exact_mod_cast hkh
  have h1r : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have hs'r : (χ.order : ℝ) ≤ s + 1 := by exact_mod_cast hs'
  have S1 : 0 < Real.sin (((k : ℝ) + 1) * ang χ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  -- the sums over the carrier
  have sumV : ∀ f : ℕ × B → (B →₀ ℝ), ∑ x ∈ X, b x • f x = f (s + 1 - k, e 1) + f (s + 1 + k - χ.order, st (e 1)) := fun f => by
    rw [← two_sum, ← hX]
    exact Finset.sum_congr rfl fun x hx => by rw [hb0 x hx]
  have sumR : ∀ f : ℕ × B → ℝ, ∑ x ∈ X, b x * f x = f (s + 1 - k, e 1) + f (s + 1 + k - χ.order, st (e 1)) := fun f => by
    rw [← two_sum, ← hX]
    exact Finset.sum_congr rfl fun x hx => by rw [hb0 x hx]; rfl
  have t1 : ta χ (s + 1) (s + 1 - k, e 1) = ((k : ℝ) + 1) * ang χ := by
    unfold ta
    show ((((s + 1 : ℕ) : ℝ)) + 1 - ((s + 1 - k : ℕ) : ℝ)) * ang χ = _
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have t2 : ta χ (s + 1) (s + 1 + k - χ.order, st (e 1)) = Real.pi - ((k : ℝ) + 1) * ang χ := by
    unfold ta
    show ((((s + 1 : ℕ) : ℝ)) + 1 - ((s + 1 + k - χ.order : ℕ) : ℝ)) * ang χ = _
    rw [Nat.cast_sub (by omega), ← hL]; push_cast; ring
  rw [row_sum hω hM C hi hs hs' y]
  -- the part of the carrier
  have e2 : ∑ x ∈ X, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) * y x.2 = Real.sin (ang χ) / Real.sin (((k : ℝ) + 1) * ang χ) * (y (e 1) + y (st (e 1))) := by
    rw [show ∑ x ∈ X, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) * y x.2 = ∑ x ∈ X, b x * (Real.sin (ang χ) / Real.sin (ta χ (s + 1) x) * y x.2) from
      Finset.sum_congr rfl fun x _ => by ring, sumR, t1, t2, Real.sin_pi_sub]
    ring
  -- the part of the frame
  obtain ⟨Y, hY⟩ : ∃ Y : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ p, Y p = ∑ j, ⟪rt cs χ (s + 1, j), p⟫ * y j :=
    ⟨∑ j, y j • F16.CoxeterMatrix.geometricForm M (rt cs χ (s + 1, j)), fun p => by
      rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]⟩
  have Yl : ∀ l, Y (lv cs χ ω (s + 1, l)) = y l := fun l => by
    rw [hY, Finset.sum_congr rfl fun j _ => by rw [pr_same cs χ hω]]; simp
  have e1 : ∑ j, pc χ ω s X b (e k) j * y j = Y (zv χ ω s X b (e k)) := by rw [hY]; rfl
  have I1 := A.I (χ := χ) hω k hk (s + 1 - k) (by omega)
  rw [show s + 1 - k + k = s + 1 by omega] at I1
  have I2 := A.II (χ := χ) hω k hk s (by omega)
  have w := A.wave (χ := χ) hω h1 hk hi
  have hx' : lv cs χ ω (s + 1 + k - χ.order, st (e 1)) = -lv cs χ ω (s + 1 + k, e 1) := by
    have := hs2 (e 1) (s + 1 + k - χ.order) (by omega)
    rw [show s + 1 + k - χ.order + χ.order = s + 1 + k by omega] at this
    rw [this, neg_neg]
  have e3 : Real.sin (((k : ℝ) + 1) * ang χ) • zv χ ω s X b (e k) = Real.sin ((k : ℝ) * ang χ) • Lk χ ω e (k + 1) (s + 1) + Real.sin (((k : ℝ) + 2) * ang χ) • Lk χ ω e (k - 1) (s + 1) := by
    have u1 : wv χ ω (s + 1) X b = Real.cot (((k : ℝ) + 1) * ang χ) • (Lk χ ω e (k + 1) (s + 1) - Lk χ ω e (k - 1) (s + 1)) := by
      unfold wv
      rw [show ∑ x ∈ X, (b x * Real.cot (ta χ (s + 1) x)) • lv cs χ ω x = ∑ x ∈ X, b x • (Real.cot (ta χ (s + 1) x) • lv cs χ ω x) from Finset.sum_congr rfl fun x _ => mul_smul _ _ _,
        sumV, t1, t2, hx', Real.cot_eq_cos_div_sin (Real.pi - _), Real.sin_pi_sub, Real.cos_pi_sub, neg_div, ← Real.cot_eq_cos_div_sin, neg_smul, smul_neg, neg_neg, ← smul_add, ← I1, ← I2]
      congr 1
      have : Lk χ ω e (k + 1) (s + 1) - Lk χ ω e k (s + 1 + 1) + (Lk χ ω e (k + 1) (s + 1) - Lk χ ω e k s) =
        Lk χ ω e (k + 1) (s + 1) + Lk χ ω e (k + 1) (s + 1) - (Lk χ ω e k s + Lk χ ω e k (s + 2)) := by abel
      rw [this, w]; abel
    unfold zv
    rw [← Lk_pos h1, ← Lk_pos h1, w, u1]
    have c1 : Real.sin ((k : ℝ) * ang χ) = Real.sin (((k : ℝ) + 1) * ang χ) * (Real.cos (ang χ) - Real.sin (ang χ) * Real.cot (((k : ℝ) + 1) * ang χ)) := by
      rw [show (k : ℝ) * ang χ = ((k : ℝ) + 1) * ang χ - ang χ by ring, Real.sin_sub, Real.cot_eq_cos_div_sin]
      field_simp
    have c2 : Real.sin (((k : ℝ) + 2) * ang χ) = Real.sin (((k : ℝ) + 1) * ang χ) * (Real.cos (ang χ) + Real.sin (ang χ) * Real.cot (((k : ℝ) + 1) * ang χ)) := by
      rw [show ((k : ℝ) + 2) * ang χ = ((k : ℝ) + 1) * ang χ + ang χ by ring, Real.sin_add, Real.cot_eq_cos_div_sin]
      field_simp
    rw [c1, c2]
    module
  have e4 := congrArg Y e3
  rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Lk_pos (by omega), Yl] at e4
  have e5 : Real.sin (((k : ℝ) + 2) * ang χ) * Y (Lk χ ω e (k - 1) (s + 1)) = if 2 ≤ k then Real.sin (((k : ℝ) + 2) * ang χ) * y (e (k - 1)) else 0 := by
    by_cases a : 2 ≤ k
    · rw [ite_eq_left a, Lk_pos (by omega), Yl]
    · rw [ite_eq_right a]; unfold Lk; rw [ite_eq_left (by omega), map_zero, mul_zero]
  rw [mul_add, e1, e4, e5, e2]
  congr 1
  field_simp

/-! ### the star map -/

include hω hs1 hs2 in
theorem Gm_star (i j : B) : Gm M (st i) (st j) = Gm M i j := by
  obtain ⟨s, hs⟩ : ∃ s, bit χ i = (s + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
  have hst := hs1 i
  have hle := bit_le χ (st i)
  have w1 := FANRAD.wave hω hs
  have w2 := FANRAD.wave hω (χ := χ) (s := s) (i := st i) (by omega)
  have e1 : ∑ l, Gm M i l • lv cs χ ω (s + χ.order + 1, l) = -∑ l, Gm M i l • lv cs χ ω (s + 1, st l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : Gm M i l = 0
    · rw [h, zero_smul, zero_smul, neg_zero]
    · have h2 := adj_of_Gm h
      have h3 := bit_adj χ h2.1 h2.2
      rw [show s + χ.order + 1 = s + 1 + χ.order by omega, hs2 l (s + 1) (by omega), smul_neg]
  rw [e1, hs2 i s hs, show s + χ.order + 2 = s + 2 + χ.order by omega, hs2 i (s + 2) (by omega), ← neg_add, neg_inj, w2] at w1
  have w3 := congrArg (fun p => ⟪rt cs χ (s + 1, st j), p⟫) w1
  simp only [map_sum, map_smul, smul_eq_mul, pr_same cs χ hω] at w3
  have inj : ∀ l, (st j = st l) ↔ j = l := fun l => ⟨fun h => st_inj cs χ hω hs1 hs2 h, fun h => by rw [h]⟩
  simp only [inj] at w3
  simpa using w3

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

include hω hs1 hs2 he in
theorem v_star (hh : 1 ≤ χ.order) (j : B) : v (st j) = v j := by
  obtain ⟨q, hq⟩ : ∃ q, bit χ j = (q + χ.order) % 2 := ⟨bit χ j + χ.order, by have := bit_le χ j; omega⟩
  obtain ⟨P, Q, hP⟩ := per_fun (cs := cs) (χ := χ) hω he ((q : ℝ) * (Real.pi / χ.order))
  have h1 := congrArg P (hs2 j q hq)
  have h0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  rw [(hP (q + χ.order) j hq).1, map_neg] at h1
  have h2 : (((q + χ.order : ℕ) : ℝ)) * (Real.pi / χ.order) - q * (Real.pi / χ.order) = Real.pi := by push_cast; field_simp; ring
  rw [h2, Real.cos_pi] at h1
  have h3 : P (lv cs χ ω (q, st j)) = v (st j) := by
    have h4 := hs1 j
    have h5 := bit_le χ (st j)
    rw [(hP q (st j) (by omega)).1, sub_self, Real.cos_zero, mul_one]
  linarith

end Arms

/-! ## Part 5. The gain is greater than the loss; the values on a full path -/

/-! ## Real numbers: gain and loss -/

section Nums

theorem sq_lo {a x c : ℝ} (h0 : 0 ≤ a) (h : a ≤ x) (hc : c ≤ a ^ 2) : c ≤ x ^ 2 := hc.trans (pow_le_pow_left₀ h0 h 2)

theorem sq_hi {x b c : ℝ} (h0 : 0 ≤ x) (h : x ≤ b) (hc : b ^ 2 ≤ c) : x ^ 2 ≤ c := (pow_le_pow_left₀ h0 h 2).trans hc

theorem mu_lo {a b x y c : ℝ} (hx : a ≤ x) (hy : b ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a * b) : c ≤ x * y := hc.trans (mul_le_mul hx hy hb (ha.trans hx))

theorem mu_hi {a b x y c : ℝ} (hx : x ≤ a) (hy : y ≤ b) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hc : a * b ≤ c) : x * y ≤ c := (mul_le_mul hx hy hy0 (hx0.trans hx)).trans hc

variable {h : ℕ} {θ ψ : ℝ} (hh : 6 ≤ h) (hθ : ((h : ℝ) + 2) * θ = Real.pi) (hψ : (h : ℝ) * ψ = Real.pi)

include hh hθ hψ in
/-- the sines and the cosines of the two angles -/
theorem more : θ ^ 2 * (1 - θ ^ 2 / 3) ≤ Real.sin θ ^ 2 ∧ 0 < Real.cos ψ ∧ 0 < Real.sin ψ ∧ Real.sin θ * Real.sin ψ ≤ θ * ψ ∧
    θ * ψ * Real.cos ψ ≤ Real.sin θ * Real.sin ψ ∧ 0 < ψ ∧ Real.cos θ - Real.cos ψ ≤ (ψ ^ 2 - θ ^ 2) / 2 := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have ψ0 : 0 < ψ := θ0.trans h1
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  have ψ1 : ψ ≤ 0.525 := by
    have : 6 * ψ ≤ h * ψ := mul_le_mul_of_nonneg_right hh' ψ0.le
    linarith
  have C0 : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have S0 : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi ψ0 (by linarith)
  have a1 : θ * (1 - θ ^ 2 / 6) ≤ Real.sin θ := by have := Real.sin_ge_sub_cube θ0.le; linarith
  have a2 : ψ * (1 - ψ ^ 2 / 6) ≤ Real.sin ψ := by have := Real.sin_ge_sub_cube ψ0.le; linarith
  have w1 : ψ ^ 2 ≤ 0.276 := sq_hi ψ0.le ψ1 (by norm_num)
  have w0 : θ ^ 2 ≤ ψ ^ 2 := pow_le_pow_left₀ θ0.le h1.le 2
  refine ⟨?_, C0, S0, ?_, ?_, ψ0, ?_⟩
  · have b1 : 0 ≤ θ * (1 - θ ^ 2 / 6) := mul_nonneg θ0.le (by linarith)
    have := pow_le_pow_left₀ b1 a1 2
    nlinarith [sq_nonneg (θ ^ 3)]
  · exact mul_le_mul (Real.sin_lt θ0).le (Real.sin_lt ψ0).le S0.le θ0.le
  · have b1 : θ * (1 - ψ ^ 2 / 6) ≤ Real.sin θ := (mul_le_mul_of_nonneg_left (by linarith) θ0.le).trans a1
    have b2 : θ * (1 - ψ ^ 2 / 6) * (ψ * (1 - ψ ^ 2 / 6)) ≤ Real.sin θ * Real.sin ψ := mul_le_mul b1 a2 (mul_nonneg ψ0.le (by linarith)) h4.le
    have b3 : Real.cos ψ ≤ (1 - ψ ^ 2 / 6) ^ 2 := by
      have b4 := Real.cos_bound (x := ψ) (by rw [abs_of_pos ψ0]; linarith)
      rw [abs_of_pos ψ0] at b4
      have b5 := (abs_le.1 b4).2
      have b6 := mul_le_mul_of_nonneg_right w1 (sq_nonneg ψ)
      have b7 := sq_nonneg ψ
      linarith only [b5, b6, b7]
    have b8 := mul_le_mul_of_nonneg_left b3 (mul_pos θ0 ψ0).le
    linarith only [b2, b8]
  · rw [Real.cos_sub_cos, show (θ - ψ) / 2 = -((ψ - θ) / 2) by ring, Real.sin_neg]
    have d0 : 0 ≤ (ψ - θ) / 2 := by linarith
    have d1 : Real.sin ((ψ - θ) / 2) ≤ (ψ - θ) / 2 := Real.sin_le d0
    have d2 : 0 ≤ Real.sin ((ψ - θ) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi d0 (by linarith)
    have d3 : Real.sin ((θ + ψ) / 2) ≤ (θ + ψ) / 2 := Real.sin_le (by linarith)
    have d4 := mul_le_mul d3 d1 d2 (show 0 ≤ (θ + ψ) / 2 by linarith)
    linarith only [d4]

include hh hθ hψ in
/-- the angles on a range `N ≤ h` -/
theorem rng {N a b : ℝ} (N0 : 0 < N) (hN : N ≤ h) (ha : 3.1416 ≤ (N + 2) * a) (hb : 3.1416 ≤ N * b) : θ ≤ a ∧ ψ ≤ b := by
  obtain ⟨θ0, h1, -⟩ := ang_facts hh hθ hψ
  have ψ0 := θ0.trans h1
  have p2 := Real.pi_lt_d4
  constructor
  · have : (N + 2) * θ ≤ (h + 2) * θ := mul_le_mul_of_nonneg_right (by linarith) θ0.le
    exact le_of_mul_le_mul_left (show (N + 2) * θ ≤ (N + 2) * a by linarith) (by linarith)
  · have : N * ψ ≤ h * ψ := mul_le_mul_of_nonneg_right hN ψ0.le
    exact le_of_mul_le_mul_left (show N * ψ ≤ N * b by linarith) N0

include hh hθ hψ in
/-- the difference of the squares of the angles on a range `N ≤ h` -/
theorem e_le {N E : ℝ} (N0 : 0 < N) (hN : N ≤ h) (hE : 2 / N + (2 / N) ^ 2 / 2 ≤ E) : (ψ ^ 2 - θ ^ 2) / 2 ≤ E * θ ^ 2 := by
  obtain ⟨θ0, -, -, h3, -⟩ := ang_facts hh hθ hψ
  have h0 : (0 : ℝ) < h := N0.trans_le hN
  have u : 2 / (h : ℝ) ≤ 2 / N := div_le_div_of_nonneg_left zero_le_two N0 hN
  have u0 : 0 < 2 / (h : ℝ) := div_pos two_pos h0
  have u2 : (2 / (h : ℝ)) ^ 2 ≤ (2 / N) ^ 2 := pow_le_pow_left₀ u0.le u 2
  have e : (ψ ^ 2 - θ ^ 2) / 2 = (2 / h + (2 / h) ^ 2 / 2) * θ ^ 2 := by rw [h3]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg θ)

include hθ hψ in
/-- `θ ψ h² = π² h / (h + 2)` increases with `h` -/
theorem tp_ge {N q : ℝ} (N0 : 0 < N) (hN : N ≤ h) (hq : q * (N + 2) ≤ 9.869 * N) (hq' : q ≤ 9.869) : q ≤ θ * ψ * (h : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have h0 : (0 : ℝ) < h := N0.trans_le hN
  have e1 : θ * ψ * (h : ℝ) ^ 2 * (h + 2) = Real.pi ^ 2 * h := by linear_combination (h : ℝ) * (h * ψ) * hθ + (h : ℝ) * Real.pi * hψ
  have e3 : (9.869 : ℝ) ≤ Real.pi ^ 2 := sq_lo (by norm_num) p1.le (by norm_num)
  have e4 : 0 < (h : ℝ) + 2 := by linarith
  refine le_of_mul_le_mul_right ?_ e4
  rw [e1]
  have e5 := mul_le_mul_of_nonneg_right e3 h0.le
  have e6 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 9.869 - q by linarith)
  linarith only [e5, e6, hq]

include hθ hψ in
theorem lam_sq (h0 : 0 < h) : lam θ ψ ≤ 4 * θ ^ 2 / (h : ℝ) ^ 2 := by
  have h1 : (0 : ℝ) < h := by exact_mod_cast h0
  have e : ψ - θ = 2 * θ / h := by field_simp; linarith
  refine (lam_le θ ψ).trans (le_of_eq ?_)
  rw [e]; field_simp; ring

include hh hθ hψ in
/-- the loss on a range `N ≤ h` -/
theorem lam_rng {N a : ℝ} (N0 : 0 < N) (hN : N ≤ h) (ha : 4 ≤ a * N ^ 2) (a0 : 0 ≤ a) : lam θ ψ ≤ a * θ ^ 2 := by
  have h0 : (0 : ℝ) < h := N0.trans_le hN
  refine (lam_sq hθ hψ (by omega)).trans ?_
  rw [div_le_iff₀ (pow_pos h0 2)]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N0.le hN 2) a0
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) (sq_nonneg θ)
  linarith only [h2]

include hh hθ hψ in
/-- the gain of an arm of length `1` -/
theorem gain1 : (1 + Real.cos ψ - 2 * Real.cos θ) / 2 ≤ Real.cos θ * gn θ ψ 1 := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  obtain ⟨-, m4, m5, -⟩ := more hh hθ hψ
  obtain ⟨-, -, c3, c4, -⟩ := cos_facts hh hθ hψ
  have T : θ ^ 2 ≤ 0.1543 := sq_hi θ0.le h2 (by norm_num)
  have c9 : 0.9 ≤ Real.cos θ := by linarith only [c3, T]
  have e := gn_one θ ψ h4.ne' h5.ne' (by linarith) (by linarith) m5.ne' m4.ne'
  have g0 := gn_nonneg hθ hψ hh (m := 1) le_rfl (by omega)
  have a1 : Real.cos ψ * (2 * Real.cos θ - 1) ≤ Real.cos θ * 1 := mul_le_mul c4.le (by linarith only [h6]) (by linarith only [c9]) h5.le
  have a2 := mul_le_mul_of_nonneg_left a1 g0
  linarith only [a2, e]

include hh hθ hψ in
/-- the gain of an arm of length `1` on a range `N ≤ h` -/
theorem gain1_rng {N E t a : ℝ} (N0 : 0 < N) (hN : N ≤ h) (hE : 2 / N + (2 / N) ^ 2 / 2 ≤ E) (T : θ ^ 2 ≤ t) (ha : 2 * a ≤ 1 / 2 - 5 / 96 * t - E) :
    a * θ ^ 2 ≤ Real.cos θ * gn θ ψ 1 := by
  obtain ⟨c1, -⟩ := cos_facts hh hθ hψ
  obtain ⟨-, -, -, -, -, -, m7⟩ := more hh hθ hψ
  have e := e_le hh hθ hψ N0 hN hE
  have g := gain1 hh hθ hψ
  have b1 := mul_le_mul_of_nonneg_left T (sq_nonneg θ)
  have b2 := mul_le_mul_of_nonneg_left ha (sq_nonneg θ)
  linarith only [c1, m7, e, g, b1, b2]

include hh hθ hψ in
/-- the gain of an arm of length `≥ 2` -/
theorem gain2 {m : ℕ} (hm : 2 ≤ m) (hj : 2 * m + 4 ≤ h) (hb : 0 ≤ brk θ ψ) : θ * ψ * brk θ ψ ≤ Real.cos θ * gn θ ψ m := by
  obtain ⟨-, m4, -, -, m6, -, -⟩ := more hh hθ hψ
  obtain ⟨-, -, -, c4, -⟩ := cos_facts hh hθ hψ
  have g1 := gn_two hθ hψ hh hm hj
  have g0 := gn_nonneg hθ hψ hh (m := m) (by omega) hj
  rw [Zd_two] at g1
  have e1 := mul_le_mul_of_nonneg_right m6 hb
  have e2 : θ * ψ * brk θ ψ * Real.cos ψ ≤ gn θ ψ m * Real.cos ψ * Real.cos ψ := by linarith only [e1, g1]
  have e3 := le_of_mul_le_mul_right e2 m4
  have e5 := mul_le_mul_of_nonneg_left c4.le g0
  linarith only [e3, e5]

/-- in the bracket the second factor is at most `5/2` times the first one -/
theorem brk_ge (h1 : 0.9 ≤ Real.cos θ) (h2 : Real.cos θ ≤ 1) (h3 : 0 ≤ Real.cos ψ) (h4 : Real.cos ψ ≤ Real.cos θ) :
    (Real.sin θ ^ 2 - 5 / 2 * (Real.cos θ - Real.cos ψ)) * (Real.cos θ + Real.cos ψ * (4 * Real.cos θ ^ 2 - 1)) ≤ brk θ ψ := by
  unfold brk
  generalize Real.cos θ = c at *
  generalize Real.cos ψ = C at *
  have p1 : C * (2 * c - 1) ≤ 1 * 1 := mul_le_mul (h4.trans h2) (by linarith) (by linarith) zero_le_one
  have p0 : 0 ≤ C * (2 * c - 1) := mul_nonneg h3 (by linarith)
  have e : 5 * (c + C * (4 * c ^ 2 - 1)) - 2 * (c * (1 + c) * (1 + 4 * C * (2 * c - 1))) =
      (1 - c) * (2 * c - 1) + 2 * (C * (2 * c - 1) * ((1 - c) * (4 * c + 3))) + (1 - C * (2 * c - 1)) := by ring
  have q : 0 ≤ (1 - c) * (2 * c - 1) := mul_nonneg (by linarith) (by linarith)
  have q' : 0 ≤ C * (2 * c - 1) * ((1 - c) * (4 * c + 3)) := mul_nonneg p0 (mul_nonneg (by linarith) (by linarith))
  have k : c * (1 + c) * (1 + 4 * C * (2 * c - 1)) ≤ 5 / 2 * (c + C * (4 * c ^ 2 - 1)) := by linarith only [e, q, q', p1]
  have k' := mul_le_mul_of_nonneg_left k (sub_nonneg.2 h4)
  linarith only [k']

theorem X_ge {c C c0 C0 : ℝ} (h1 : c0 ≤ c) (h2 : C0 ≤ C) (h3 : 0.9 ≤ c0) (h4 : 0 ≤ C0) : c0 + C0 * (4 * c0 ^ 2 - 1) ≤ c + C * (4 * c ^ 2 - 1) := by
  have h5 : c0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h6 : 0 ≤ 4 * c0 ^ 2 - 1 := by nlinarith
  have := mul_le_mul h2 (show 4 * c0 ^ 2 - 1 ≤ 4 * c ^ 2 - 1 by linarith) h6 (h4.trans h2)
  linarith

include hh hθ hψ in
/-- the bracket on a range `N ≤ h` -/
theorem brk_rng {N E t r c0 C0 k : ℝ} (N0 : 0 < N) (hN : N ≤ h) (hE : 2 / N + (2 / N) ^ 2 / 2 ≤ E) (T : θ ^ 2 ≤ t) (r0 : 0 ≤ r) (hr : r ≤ 1 - t / 3 - 5 / 2 * E)
    (h1 : c0 ≤ Real.cos θ) (h2 : C0 ≤ Real.cos ψ) (h3 : 0.9 ≤ c0) (h4 : 0 ≤ C0) (hk : k ≤ r * (c0 + C0 * (4 * c0 ^ 2 - 1))) : θ ^ 2 * k ≤ brk θ ψ := by
  obtain ⟨θ0, -, -, -, -, -, h6⟩ := ang_facts hh hθ hψ
  obtain ⟨m1, m4, -, -, -, -, m7⟩ := more hh hθ hψ
  obtain ⟨-, -, -, c4, -⟩ := cos_facts hh hθ hψ
  have e := e_le hh hθ hψ N0 hN hE
  refine le_trans ?_ (brk_ge (h3.trans h1) h6 m4.le c4.le)
  have a : θ ^ 2 * r ≤ Real.sin θ ^ 2 - 5 / 2 * (Real.cos θ - Real.cos ψ) := by
    have b1 := mul_le_mul_of_nonneg_left hr (sq_nonneg θ)
    have b2 := mul_le_mul_of_nonneg_left T (sq_nonneg θ)
    linarith only [m1, m7, e, b1, b2]
  have X0 : 0 ≤ c0 + C0 * (4 * c0 ^ 2 - 1) := add_nonneg (by linarith) (mul_nonneg h4 (by nlinarith))
  refine (mul_le_mul_of_nonneg_left hk (sq_nonneg θ)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul a (X_ge h1 h2 h3 h4) X0 ((mul_nonneg (sq_nonneg θ) r0).trans a)

include hh hθ hψ in
/-- gain and loss for an arm of length `≥ 2`: here `q` is a lower bound of `θ ψ h²` -/
theorem big2 {q k K : ℝ} {m : ℕ} (hm : 2 ≤ m) (hj : 2 * m + 4 ≤ h) (hq : q ≤ θ * ψ * (h : ℝ) ^ 2) (k0 : 0 ≤ k) (hk : θ ^ 2 * k ≤ brk θ ψ) (K0 : 0 ≤ K) (hK : 4 * K < q * k) :
    lam θ ψ * K < Real.cos θ * gn θ ψ m := by
  obtain ⟨θ0, h1, -⟩ := ang_facts hh hθ hψ
  have ψ0 := θ0.trans h1
  have T0 : 0 < θ ^ 2 := pow_pos θ0 2
  have h0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have g := gain2 hh hθ hψ hm hj ((mul_nonneg T0.le k0).trans hk)
  have l := mul_le_mul_of_nonneg_right (lam_sq hθ hψ (by omega)) K0
  refine l.trans_lt (lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_left hk (mul_pos θ0 ψ0).le).trans g))
  rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos h0 2)]
  have e1 := hK.trans_le (mul_le_mul_of_nonneg_right hq k0)
  have e2 := mul_lt_mul_of_pos_left e1 T0
  linarith only [e2]

include hh hθ hψ in
/-- `h ≥ 6`: three arms of length `1` -/
theorem n6 : lam θ ψ + lam θ ψ / (2 * Real.cos θ * Real.cos ψ) * (2 * Real.sin θ * Real.sin ψ) < 3 * (Real.cos θ * gn θ ψ 1) ∧ lam θ ψ / (2 * Real.cos θ * Real.cos ψ) ≤ 1 := by
  obtain ⟨-, c2, c3, -, -⟩ := cos_facts hh hθ hψ
  obtain ⟨-, m4, -, m6, -, ψ0, -⟩ := more hh hθ hψ
  obtain ⟨θ0, -, -, -, -, c0, -⟩ := ang_facts hh hθ hψ
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨t2, t3⟩ := rng hh hθ hψ (N := 6) (a := 0.3927) (b := 0.5236) (by norm_num) hh' (by norm_num) (by norm_num)
  have T0 : 0 < θ ^ 2 := pow_pos θ0 2
  have T2 : θ ^ 2 ≤ 0.154214 := sq_hi θ0.le t2 (by norm_num)
  have T3 : ψ ^ 2 ≤ 0.274157 := sq_hi ψ0.le t3 (by norm_num)
  have cc : 0.7963 ≤ Real.cos θ * Real.cos ψ := mu_lo (a := 0.92289) (b := 0.86292) (by linarith only [c3, T2]) (by linarith only [c2, T3]) (by norm_num) (by norm_num) (by norm_num)
  have ss : Real.sin θ * Real.sin ψ ≤ 0.205618 := m6.trans (mu_hi t2 t3 θ0.le ψ0.le (by norm_num))
  have l := lam_rng hh hθ hψ (N := 6) (a := 1 / 9) (by norm_num) hh' (by norm_num) (by norm_num)
  have g := gain1_rng hh hθ hψ (N := 6) (E := 7 / 18) (t := 0.154214) (a := 0.0515) (by norm_num) hh' (by norm_num) T2 (by norm_num)
  have dd : 0 < 2 * Real.cos θ * Real.cos ψ := by linarith only [cc]
  refine ⟨?_, by rw [div_le_one dd]; linarith only [l, T2, cc]⟩
  have e : lam θ ψ / (2 * Real.cos θ * Real.cos ψ) * (2 * Real.sin θ * Real.sin ψ) ≤ lam θ ψ * 0.2583 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ dd]
    have := mul_le_mul_of_nonneg_left (show 2 * (Real.sin θ * Real.sin ψ) ≤ 0.2583 * (2 * (Real.cos θ * Real.cos ψ)) by linarith only [ss, cc]) (lam_nonneg θ ψ)
    linarith only [this]
  linarith only [e, l, g, T0]

include hθ hψ in
/-- `h ≥ 8`: an arm at a node without a label `5` -/
theorem n8 (h8 : 8 ≤ h) : (∀ m, 1 ≤ m → 2 * m + 4 ≤ h → lam θ ψ + lam θ ψ / (2 * Real.cos θ * Real.cos ψ) * (2 * Real.sin θ * Real.sin ψ) < Real.cos θ * gn θ ψ m) ∧
    ∀ m, 2 ≤ m → 2 * m + 4 ≤ h → lam θ ψ + lam θ ψ / (2 * Real.cos θ * Real.cos ψ) * (2 * Real.sin θ * Real.sin ψ + Real.cos θ * 2 / (2 * Real.cos ψ)) < Real.cos θ * gn θ ψ m := by
  have hh : 6 ≤ h := by omega
  obtain ⟨-, c2, c3, -, -⟩ := cos_facts hh hθ hψ
  obtain ⟨-, m4, -, m6, -, ψ0, -⟩ := more hh hθ hψ
  obtain ⟨θ0, -, -, -, -, c0, -⟩ := ang_facts hh hθ hψ
  have h8' : (8 : ℝ) ≤ h := by exact_mod_cast h8
  obtain ⟨t2, t3⟩ := rng hh hθ hψ (N := 8) (a := 0.31416) (b := 0.3927) (by norm_num) h8' (by norm_num) (by norm_num)
  have l0 := lam_nonneg θ ψ
  have T0 : 0 < θ ^ 2 := pow_pos θ0 2
  have T2 : θ ^ 2 ≤ 0.098697 := sq_hi θ0.le t2 (by norm_num)
  have T3 : ψ ^ 2 ≤ 0.154214 := sq_hi ψ0.le t3 (by norm_num)
  have a1 : 0.92289 ≤ Real.cos ψ := by linarith only [c2, T3]
  have a3 : 0.95065 ≤ Real.cos θ := by linarith only [c3, T2]
  have cc : 0.8773 ≤ Real.cos θ * Real.cos ψ := mu_lo a3 a1 (by norm_num) (by norm_num) (by norm_num)
  have CC : 0.85172 ≤ Real.cos ψ ^ 2 := sq_lo (by norm_num) a1 (by norm_num)
  have ss : Real.sin θ * Real.sin ψ ≤ 0.12338 := m6.trans (mu_hi t2 t3 θ0.le ψ0.le (by norm_num))
  have dd : 0 < 2 * Real.cos θ * Real.cos ψ := by linarith only [cc]
  have e : lam θ ψ / (2 * Real.cos θ * Real.cos ψ) * (2 * Real.sin θ * Real.sin ψ) ≤ lam θ ψ * 0.1407 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ dd]
    have := mul_le_mul_of_nonneg_left (show 2 * (Real.sin θ * Real.sin ψ) ≤ 0.1407 * (2 * (Real.cos θ * Real.cos ψ)) by linarith only [ss, cc]) l0
    linarith only [this]
  have e' : lam θ ψ / (2 * Real.cos θ * Real.cos ψ) * (Real.cos θ * 2 / (2 * Real.cos ψ)) ≤ lam θ ψ * 0.5871 := by
    have e1 : lam θ ψ / (2 * Real.cos θ * Real.cos ψ) * (Real.cos θ * 2 / (2 * Real.cos ψ)) = lam θ ψ / (2 * Real.cos ψ ^ 2) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e1, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 0.5871 * (2 * Real.cos ψ ^ 2) by linarith only [CC]) l0
    linarith only [this]
  have big : ∀ m, 2 ≤ m → 2 * m + 4 ≤ h → lam θ ψ * 1.7278 < Real.cos θ * gn θ ψ m := fun m hm hj => by
    have b := brk_rng hh hθ hψ (N := 8) (E := 9 / 32) (t := 0.098697) (r := 0.26397) (c0 := 0.95065) (C0 := 0.92289) (k := 0.8879) (by norm_num) h8' (by norm_num) T2 (by norm_num) (by norm_num) a3 a1
      (by norm_num) (by norm_num) (by norm_num)
    exact big2 hh hθ hψ hm hj (tp_ge hθ hψ (N := 8) (q := 7.895) (by norm_num) h8' (by norm_num) (by norm_num)) (by norm_num) b (by norm_num) (by norm_num)
  refine ⟨fun m hm hj => ?_, fun m hm hj => ?_⟩
  · rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · have l := lam_rng hh hθ hψ (N := 8) (a := 1 / 16) (by norm_num) h8' (by norm_num) (by norm_num)
      have g := gain1_rng hh hθ hψ (N := 8) (E := 9 / 32) (t := 0.098697) (a := 0.106) (by norm_num) h8' (by norm_num) T2 (by norm_num)
      linarith only [e, l, g, T0]
    · linarith only [e, big m hm2 hj, l0]
  · rw [mul_add]; linarith only [e, e', big m hm hj]

include hθ hψ in
/-- `h ≥ 10`: an arm at a node with at most one label `5` (`f` is the square of the entry) -/
theorem n10 (h10 : 10 ≤ h) {f : ℝ} (hf : f ≤ 2.6181) (hf0 : 0 ≤ f) :
    (∀ m, 1 ≤ m → 2 * m + 4 ≤ h → lam θ ψ + Real.cos θ * lam θ ψ / Real.cos ψ * (2 * Real.sin θ * Real.sin ψ + Real.cos θ * f / (2 * Real.cos ψ)) < Real.cos θ * gn θ ψ m) ∧
      Real.cos θ * lam θ ψ / Real.cos ψ ≤ 1 ∧ lam θ ψ ≤ Real.cos θ * lam θ ψ / Real.cos ψ * (2 * Real.cos θ * Real.cos ψ) := by
  have hh : 6 ≤ h := by omega
  obtain ⟨-, c2, c3, -, -⟩ := cos_facts hh hθ hψ
  obtain ⟨-, m4, m5, m6, -, ψ0, m7⟩ := more hh hθ hψ
  obtain ⟨θ0, -, -, -, h4, h5, -⟩ := ang_facts hh hθ hψ
  have h10' : (10 : ℝ) ≤ h := by exact_mod_cast h10
  obtain ⟨t2, t3⟩ := rng hh hθ hψ (N := 10) (a := 0.2618) (b := 0.31416) (by norm_num) h10' (by norm_num) (by norm_num)
  have l0 := lam_nonneg θ ψ
  have T0 : 0 < θ ^ 2 := pow_pos θ0 2
  have T2 : θ ^ 2 ≤ 0.06854 := sq_hi θ0.le t2 (by norm_num)
  have T3 : ψ ^ 2 ≤ 0.098697 := sq_hi ψ0.le t3 (by norm_num)
  have a1 : 0.95065 ≤ Real.cos ψ := by linarith only [c2, T3]
  have a3 : 0.96573 ≤ Real.cos θ := by linarith only [c3, T2]
  have d := e_le hh hθ hψ (N := 10) (E := 11 / 50) (by norm_num) h10' (by norm_num)
  -- the loss
  have ss0 : 0 ≤ Real.sin θ * Real.sin ψ := mul_nonneg h4.le m5.le
  have ss : Real.sin θ * Real.sin ψ ≤ 0.08225 := m6.trans (mu_hi t2 t3 θ0.le ψ0.le (by norm_num))
  have r : Real.cos θ / Real.cos ψ ≤ 1.0162 := by rw [div_le_iff₀ m4]; linarith only [m7, d, T2, a1]
  have r1 : 0 ≤ Real.cos θ / Real.cos ψ := div_nonneg h5.le m4.le
  have loss : lam θ ψ + Real.cos θ * lam θ ψ / Real.cos ψ * (2 * Real.sin θ * Real.sin ψ + Real.cos θ * f / (2 * Real.cos ψ)) ≤ lam θ ψ * 2.52 := by
    have e1 : lam θ ψ + Real.cos θ * lam θ ψ / Real.cos ψ * (2 * Real.sin θ * Real.sin ψ + Real.cos θ * f / (2 * Real.cos ψ)) =
        lam θ ψ * (1 + Real.cos θ / Real.cos ψ * (2 * (Real.sin θ * Real.sin ψ) + Real.cos θ / Real.cos ψ * (f / 2))) := by field_simp
    have e2 : Real.cos θ / Real.cos ψ * (f / 2) ≤ 1.33026 := mu_hi (a := 1.0162) (b := 1.30905) r (by linarith only [hf]) r1 (by linarith only [hf0]) (by norm_num)
    have e2' : 0 ≤ Real.cos θ / Real.cos ψ * (f / 2) := mul_nonneg r1 (by linarith only [hf0])
    have e3 : Real.cos θ / Real.cos ψ * (2 * (Real.sin θ * Real.sin ψ) + Real.cos θ / Real.cos ψ * (f / 2)) ≤ 1.52 :=
      mu_hi (a := 1.0162) (b := 1.49476) r (by linarith only [ss, e2]) r1 (by linarith only [ss0, e2']) (by norm_num)
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith only [e3]) l0
  have l := lam_rng hh hθ hψ (N := 10) (a := 0.04) (by norm_num) h10' (by norm_num) (by norm_num)
  refine ⟨fun m hm hj => loss.trans_lt ?_, ?_, ?_⟩
  · rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · have g := gain1_rng hh hθ hψ (N := 10) (E := 11 / 50) (t := 0.06854) (a := 0.138) (by norm_num) h10' (by norm_num) T2 (by norm_num)
      linarith only [l, g, T0]
    · have b := brk_rng hh hθ hψ (N := 10) (E := 11 / 50) (t := 0.06854) (r := 0.4271) (c0 := 0.96573) (C0 := 0.95065) (k := 1.521) (by norm_num) h10' (by norm_num) T2 (by norm_num) (by norm_num) a3 a1
        (by norm_num) (by norm_num) (by norm_num)
      exact big2 hh hθ hψ hm2 hj (tp_ge hθ hψ (N := 10) (q := 8.224) (by norm_num) h10' (by norm_num) (by norm_num)) (by norm_num) b (by norm_num) (by norm_num)
  · have e : Real.cos θ * lam θ ψ / Real.cos ψ = Real.cos θ / Real.cos ψ * lam θ ψ := by ring
    rw [e]; exact mu_hi (b := 0.01) r (by linarith only [l, T2]) r1 l0 (by norm_num)
  · have e : Real.cos θ * lam θ ψ / Real.cos ψ * (2 * Real.cos θ * Real.cos ψ) = lam θ ψ * (2 * Real.cos θ ^ 2) := by field_simp
    have e2 : 0.9 ≤ Real.cos θ ^ 2 := sq_lo (by norm_num) a3 (by norm_num)
    rw [e]; exact le_mul_of_one_le_right l0 (by linarith only [e2])

/-! ### the values on a full path -/

/-- the value at the place `k` of a full path with `h - 1` nodes -/
noncomputable def pv (h : ℕ) (θ : ℝ) (k : ℕ) : ℝ := (h : ℝ) / 2 * Real.sin ((k : ℝ) * θ) + k * Real.sin θ * Real.cos ((k + 1 : ℝ) * θ)

theorem pv_zero (h : ℕ) (θ : ℝ) : pv h θ 0 = 0 := by unfold pv; simp

theorem pv_rec (h : ℕ) (θ : ℝ) (k : ℕ) : 2 * Real.sin ((k + 2 : ℝ) * θ) * pv h θ (k + 1) =
    Real.sin ((k + 1 : ℝ) * θ) * pv h θ (k + 2) + Real.sin ((k + 3 : ℝ) * θ) * pv h θ k + (h + 2) * Real.cos θ * Real.sin θ ^ 2 := by
  unfold pv
  push_cast
  rw [show (k + 2 + 1 : ℝ) * θ = (k + 2 : ℝ) * θ + θ by ring, show (k + 1 + 1 : ℝ) * θ = (k + 2 : ℝ) * θ by ring, show (k + 3 : ℝ) * θ = (k + 2 : ℝ) * θ + θ by ring,
    show (k + 1 : ℝ) * θ = (k + 2 : ℝ) * θ - θ by ring, show (k : ℝ) * θ = (k + 2 : ℝ) * θ - θ - θ by ring]
  simp only [Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
  have p := Real.sin_sq_add_cos_sq θ
  have q := Real.sin_sq_add_cos_sq ((k + 2 : ℝ) * θ)
  set x := Real.sin ((k + 2 : ℝ) * θ)
  set y := Real.cos ((k + 2 : ℝ) * θ)
  set s := Real.sin θ
  set c := Real.cos θ
  linear_combination (-((h : ℝ) / 2 * (x ^ 2 * c - x * y * s) + 2 * k * x * y * s + 2 * x * y * s)) * p + ((h : ℝ) + 2) * c * s ^ 2 * q

include hh hθ hψ in
theorem pv_one : (h + 2) * Real.cos θ * Real.sin θ ^ 2 < 2 * Real.sin θ * pv h θ 1 := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  have c1 : Real.cos θ < 1 := by
    have p := Real.sin_sq_add_cos_sq θ
    nlinarith
  unfold pv
  push_cast
  rw [one_mul, one_mul, show (1 + 1 : ℝ) = 2 by norm_num, Real.cos_two_mul]
  have e : 2 * Real.sin θ * ((h : ℝ) / 2 * Real.sin θ + Real.sin θ * (2 * Real.cos θ ^ 2 - 1)) - (h + 2) * Real.cos θ * Real.sin θ ^ 2 =
      Real.sin θ ^ 2 * ((1 - Real.cos θ) * (h - 2 - 4 * Real.cos θ)) := by ring
  have : 0 < Real.sin θ ^ 2 * ((1 - Real.cos θ) * (h - 2 - 4 * Real.cos θ)) := mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
  linarith

include hθ in
theorem pv_symm {k : ℕ} (hk : k ≤ h) : pv h θ (h - k) = pv h θ k := by
  unfold pv
  rw [Nat.cast_sub hk, show ((h : ℝ) - k) * θ = Real.pi - ((k : ℝ) + 2) * θ by rw [← hθ]; ring, show ((h : ℝ) - k + 1) * θ = Real.pi - ((k : ℝ) + 1) * θ by rw [← hθ]; ring,
    Real.sin_pi_sub, Real.cos_pi_sub, show ((k : ℝ) + 2) * θ = ((k : ℝ) + 1) * θ + θ by ring]
  conv_rhs => rw [show (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ by ring]
  rw [Real.sin_add, Real.sin_sub]; ring

include hθ in
theorem pv_pos {k : ℕ} (h1 : 1 ≤ k) (hk : 2 * k ≤ h) : 0 < pv h θ k := by
  have θ0 := ang0 hθ
  have hπ := Real.pi_pos
  obtain ⟨a1, a2⟩ := half hθ hk
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have hk' : 2 * (k : ℝ) ≤ h := by exact_mod_cast hk
  have a0 : 0 ≤ (k + 1 : ℝ) * θ := by positivity
  have sk : 0 < Real.sin ((k : ℝ) * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ0 (by nlinarith)
  have ck : 0 ≤ Real.cos ((k + 1 : ℝ) * θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, a1⟩
  unfold pv
  have : 0 < (h : ℝ) / 2 * Real.sin ((k : ℝ) * θ) := mul_pos (by linarith) sk
  have : 0 ≤ k * Real.sin θ * Real.cos ((k + 1 : ℝ) * θ) := by positivity
  linarith

end Nums

/-! ## Part 6. The diagram -/

/-! ## The diagram with its Perron vector -/

section Diagram
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- the facts on the diagram that the proof uses: `Γ v = κ v`, `v > 0`, `0 < κ < 2`, at least three nodes, connected -/
structure Dg (M : CoxeterMatrix B) (v : B → ℝ) (κ : ℝ) : Prop where
  symm : ∀ i j, Gm M i j = Gm M j i
  nn : ∀ i j, 0 ≤ Gm M i j
  val0 : ∀ i j, (Gm M i j = 0 ∧ (i = j ∨ M i j = 2)) ∨ (Gm M i j = 1 ∧ M i j = 3) ∨ (Gm M i j ^ 2 = 2 ∧ M i j = 4) ∨ (Gm M i j ^ 2 = Gm M i j + 1 ∧ M i j = 5) ∨ 3 ≤ Gm M i j ^ 2
  pos : ∀ i, 0 < v i
  eig : ∀ i, ∑ j, Gm M i j * v j = κ * v i
  k0 : 0 < κ
  k2 : κ < 2
  conn : ∀ S : Set B, S.Nonempty → (∀ i ∈ S, ∀ j, Gm M i j ≠ 0 → j ∈ S) → ∀ j, j ∈ S
  card : 3 ≤ Fintype.card B

/-- the sum of the squares of a row of `Γ` -/
noncomputable def Dq (M : CoxeterMatrix B) (i : B) : ℝ := ∑ j, Gm M i j ^ 2

/-- the big nodes: `∑_j Γ_ij² ≥ 3` -/
def Big (M : CoxeterMatrix B) (i : B) : Prop := 3 ≤ Dq M i

variable {v : B → ℝ} {κ : ℝ} (G : Dg M v κ)

include G in
theorem Dg.one_le {i j : B} (h : Gm M i j ≠ 0) : 1 ≤ Gm M i j := by
  have h0 := G.nn i j
  rcases G.val0 i j with h1 | h1 | h1 | h1 | h1
  · exact absurd h1.1 h
  · exact h1.1.ge
  · nlinarith [h1.1]
  · nlinarith [h1.1]
  · nlinarith

include G in
theorem Dg.cases {i j : B} (h : Gm M i j ≠ 0) : Gm M i j = 1 ∨ 2 ≤ Gm M i j ^ 2 := by
  have h2 := G.one_le h
  rcases G.val0 i j with h1 | h1 | h1 | h1 | h1
  · exact absurd h1.1 h
  · exact Or.inl h1.1
  · exact Or.inr h1.1.ge
  · right; rw [h1.1]; linarith
  · right; linarith

theorem D1 (i a : B) : Gm M i a ^ 2 ≤ Dq M i := Finset.single_le_sum (f := fun j => Gm M i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ a)

theorem D2 (i : B) {a b : B} (h : a ≠ b) : Gm M i a ^ 2 + Gm M i b ^ 2 ≤ Dq M i := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset B)) (fun j _ _ => sq_nonneg (Gm M i j))
  rwa [Finset.sum_pair h] at this

theorem D3 (i : B) {a b c : B} (h : a ≠ b) (h' : a ≠ c) (h'' : b ≠ c) : Gm M i a ^ 2 + Gm M i b ^ 2 + Gm M i c ^ 2 ≤ Dq M i := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b, c} : Finset B)) (fun j _ _ => sq_nonneg (Gm M i j))
  rw [Finset.sum_insert (by simp [h, h']), Finset.sum_pair h''] at this
  unfold Dq
  linarith

include G in
theorem Dg.cap (T : Finset B) (i : B) : κ * ∑ j ∈ T, Gm M i j * v j + (∑ j ∈ Finset.univ \ T, Gm M i j ^ 2) * v i ≤ κ ^ 2 * v i := by
  have h1 : κ ^ 2 * v i = κ * (∑ j ∈ Finset.univ \ T, Gm M i j * v j) + κ * ∑ j ∈ T, Gm M i j * v j := by
    rw [← mul_add, Finset.sum_sdiff (Finset.subset_univ T), G.eig]; ring
  have h2 : (∑ j ∈ Finset.univ \ T, Gm M i j ^ 2) * v i ≤ κ * ∑ j ∈ Finset.univ \ T, Gm M i j * v j := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : Gm M j i * v i ≤ κ * v j := by
      rw [← G.eig j]; exact Finset.single_le_sum (f := fun l => Gm M j l * v l) (fun l _ => mul_nonneg (G.nn j l) (G.pos l).le) (Finset.mem_univ i)
    rw [G.symm j i] at h3
    have := mul_le_mul_of_nonneg_left h3 (G.nn i j)
    linarith
  linarith

include G in
theorem Dg.cap1 (i a : B) : κ * (Gm M i a * v a) + (Dq M i - Gm M i a ^ 2) * v i ≤ κ ^ 2 * v i := by
  have h := G.cap {a} i
  have h1 := Finset.sum_sdiff (f := fun j => Gm M i j ^ 2) (Finset.subset_univ ({a} : Finset B))
  rw [Finset.sum_singleton] at h h1
  have h2 : Dq M i - Gm M i a ^ 2 = ∑ j ∈ Finset.univ \ {a}, Gm M i j ^ 2 := by unfold Dq; linarith
  rw [h2]; exact h

include G in
theorem Dg.D_le (i : B) : Dq M i ≤ κ ^ 2 := by
  have h := G.cap ∅ i
  rw [Finset.sum_empty, mul_zero, zero_add, Finset.sdiff_empty] at h
  exact le_of_mul_le_mul_right h (G.pos i)

include G in
theorem Dg.D_lt (i : B) : Dq M i < 4 := (G.D_le i).trans_lt (by have := G.k0; have := G.k2; nlinarith)

include G in
/-- an edge has a further node at one of its ends -/
theorem Dg.third (i j : B) : ∃ k, k ≠ i ∧ k ≠ j ∧ (Gm M i k ≠ 0 ∨ Gm M j k ≠ 0) := by
  by_contra h
  push Not at h
  have h1 := G.conn {i, j} ⟨i, by simp⟩ (by
    intro a ha b hb
    by_contra hb'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb' ha
    obtain ⟨h2, h3⟩ := h b hb'.1 hb'.2
    rcases ha with rfl | rfl
    · exact hb h2
    · exact hb h3)
  have h2 : Fintype.card B ≤ ({i, j} : Finset B).card := by
    rw [← Finset.card_univ]; exact Finset.card_le_card fun x _ => by have := h1 x; simpa using this
  have h3 : ({i, j} : Finset B).card ≤ 2 := Finset.card_le_two
  have := G.card
  omega

include G in
theorem Dg.sq_lt (i j : B) : Gm M i j ^ 2 + 1 ≤ κ ^ 2 := by
  obtain ⟨k, h1, h2, h3⟩ := G.third i j
  rcases h3 with h3 | h3
  · have := G.one_le h3; have := D2 (M := M) i (Ne.symm h2); have := G.D_le i; nlinarith
  · have := G.one_le h3; have := D2 (M := M) j (Ne.symm h1); have := G.D_le j; rw [G.symm i j]; nlinarith

include G in
/-- no label is `≥ 6` -/
theorem Dg.val (i j : B) : (Gm M i j = 0 ∧ (i = j ∨ M i j = 2)) ∨ (Gm M i j = 1 ∧ M i j = 3) ∨ (Gm M i j ^ 2 = 2 ∧ M i j = 4) ∨ (Gm M i j ^ 2 = Gm M i j + 1 ∧ M i j = 5) := by
  have h1 := G.sq_lt i j
  have k0 := G.k0; have k2 := G.k2
  rcases G.val0 i j with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · nlinarith

include G in
theorem Dg.k1 : 1 < κ := by
  obtain ⟨i⟩ : Nonempty B := Fintype.card_pos_iff.1 (by have := G.card; omega)
  have h1 := G.sq_lt i i
  obtain ⟨k, h2, -, h3⟩ := G.third i i
  have h4 := G.one_le (i := i) (j := k) (by tauto)
  have h5 := G.sq_lt i k
  have := G.k0
  nlinarith

include G in
/-- the simple neighbours of a big node, and its neighbours along a label `5`, have smaller entries -/
theorem Dg.big_lt {b a : B} (hb : Big M b) (h : Gm M b a = 1 ∨ Gm M b a ^ 2 = Gm M b a + 1) : v a < v b := by
  have h1 := G.cap1 b a
  have pa := G.pos a; have pb := G.pos b
  have k0 := G.k0; have k2 := G.k2; have k1 := G.k1
  unfold Big at hb
  rcases h with h | h
  · rw [h] at h1
    have h2 : κ * v a ≤ (κ ^ 2 - 2) * v b := by nlinarith
    have h3 : (κ ^ 2 - 2) * v b < κ * v b := mul_lt_mul_of_pos_right (by nlinarith) pb
    exact lt_of_mul_lt_mul_left (h2.trans_lt h3) k0.le
  · have g0 := G.nn b a
    have g1 : 1.6 < Gm M b a := by nlinarith
    have g2 := G.sq_lt b a
    -- another neighbour
    have h4 : 1 ≤ Dq M b - Gm M b a ^ 2 := by
      by_contra hlt
      have h5 : ∀ c, c ≠ a → Gm M b c = 0 := fun c hc => by
        by_contra h6
        have h7 := G.one_le h6
        have h8 := D2 (M := M) b hc
        nlinarith
      have h9 : Dq M b = Gm M b a ^ 2 := Finset.sum_eq_single a (fun c _ hc => by rw [h5 c hc]; norm_num) (fun h => absurd (Finset.mem_univ a) h)
      nlinarith
    have h2 : κ * Gm M b a * v a ≤ (κ ^ 2 - 1) * v b := by nlinarith
    have h3 : (κ ^ 2 - 1) * v b < κ * Gm M b a * v b := mul_lt_mul_of_pos_right (by nlinarith) pb
    exact lt_of_mul_lt_mul_left (h2.trans_lt h3) (mul_nonneg k0.le g0)

include G in
/-- the entries decrease away from a node with a greater neighbour -/
theorem Dg.step {x p y : B} (h : v x < v p) (hp : Gm M x p ≠ 0) (hy : Gm M x y ≠ 0) (hyp : y ≠ p) : v y < v x := by
  have h1 := G.one_le hp
  have h2 := G.one_le hy
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p, y} : Finset B)) (fun j _ _ => mul_nonneg (G.nn x j) (G.pos j).le)
  rw [Finset.sum_pair (Ne.symm hyp), G.eig] at h3
  have pp := G.pos p; have py := G.pos y; have px := G.pos x
  have k2 := G.k2
  nlinarith [mul_le_mul_of_nonneg_right h1 pp.le, mul_le_mul_of_nonneg_right h2 py.le]

include G in
theorem Dg.odd {x y : B} (hxy : x ≠ y) (h : Odd (M x y)) : Gm M x y = 1 ∨ Gm M x y ^ 2 = Gm M x y + 1 := by
  rcases G.val x y with h1 | h1 | h1 | h1
  · rcases h1.2 with h2 | h2
    · exact absurd h2 hxy
    · rw [h2] at h; exact absurd h (by decide)
  · exact Or.inl h1.1
  · rw [h1.2] at h; exact absurd h (by decide)
  · exact Or.inr h1.1

/-- the nodes that go down from `b` -/
inductive Desc (M : CoxeterMatrix B) (v : B → ℝ) (b : B) : B → Prop
  | base : Desc M v b b
  | down {p x : B} (hp : Desc M v b p) (hx : Gm M x p ≠ 0) (h : v x < v p) : Desc M v b x

include G in
theorem Desc.lt {b x : B} (h : Desc M v b x) : x = b ∨ v x < v b := by
  induction h with
  | base => exact Or.inl rfl
  | down _ _ h ih =>
    rcases ih with rfl | ih
    · exact Or.inr h
    · exact Or.inr (h.trans ih)

include G in
/-- **a big node is the strict maximum of its class of odd-joined nodes** -/
theorem Dg.big_max {b x : B} (hb : Big M b) (h : F13.OddJoined M b x) : x = b ∨ v x < v b := by
  suffices h' : Desc M v b x from h'.lt G
  unfold F13.OddJoined at h
  induction h with
  | refl => exact Desc.base
  | @tail x y _ hxy ih =>
    by_cases e : x = y
    · rw [← e]; exact ih
    have h1 := G.odd e hxy
    have h2 : Gm M x y ≠ 0 := by intro h3; rw [h3] at h1; norm_num at h1
    have h2' : Gm M y x ≠ 0 := by rwa [G.symm]
    cases ih with
    | base => exact Desc.down Desc.base h2' (G.big_lt hb h1)
    | @down p _ hp hx h =>
      by_cases e2 : y = p
      · rw [e2]; exact hp
      · exact Desc.down (Desc.down hp hx h) h2' (G.step h hx h2 e2)

include G in
theorem Dg.big_simple {b a : B} (hb : Big M b) (h : Gm M b a = 1) : ¬ Big M a := fun ha =>
  absurd (G.big_lt hb (Or.inl h)) (not_lt.2 (G.big_lt ha (Or.inl (by rw [G.symm]; exact h))).le)

/-- a simple node: all its edges are simple -/
def Simp (M : CoxeterMatrix B) (i : B) : Prop := ∀ j, Gm M i j = 0 ∨ Gm M i j = 1

include G in
/-- a node that is not big and has a simple edge has only simple edges -/
theorem Dg.simp_of {i a : B} (hi : ¬ Big M i) (h : Gm M i a = 1) : Simp M i := fun j => by
  by_contra h1
  push Not at h1
  rcases G.cases h1.1 with h2 | h2
  · exact h1.2 h2
  · refine hi ?_
    have h3 : j ≠ a := by intro e; rw [e] at h1; exact h1.2 h
    have := D2 (M := M) i h3
    unfold Big; rw [h] at this; linarith

include G in
/-- a node that is not big and not simple is a leaf at a big node -/
theorem Dg.leaf {i : B} (hi : ¬ Big M i) (hs : ¬ Simp M i) : ∃ p, 2 ≤ Gm M i p ^ 2 ∧ (∀ j, j ≠ p → Gm M i j = 0) ∧ Big M p := by
  unfold Simp at hs
  push Not at hs
  obtain ⟨p, h1, h2⟩ := hs
  have h3 : 2 ≤ Gm M i p ^ 2 := (G.cases h1).resolve_left h2
  have h4 : ∀ j, j ≠ p → Gm M i j = 0 := fun j hj => by
    by_contra h5
    have h6 := G.one_le h5
    have h7 := D2 (M := M) i hj
    exact hi (by unfold Big; nlinarith)
  refine ⟨p, h3, h4, ?_⟩
  obtain ⟨k, k1, k2, k3⟩ := G.third i p
  have k4 := G.one_le (k3.resolve_left fun h => h (h4 k k2))
  have h7 := D2 (M := M) p k1
  unfold Big
  rw [G.symm p i] at h7; nlinarith

variable {e : ℕ → B} {m : ℕ}

include G in
theorem Arm.eig (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : (if 2 ≤ k then v (e (k - 1)) else 0) + v (e (k + 1)) = κ * v (e k) := by
  rw [← G.eig, Finset.sum_congr rfl fun j _ => by rw [A k h1 hk]]
  by_cases h : 2 ≤ k <;> simp [h, add_mul, Finset.sum_add_distrib, add_comm]

include G in
theorem Arm.one (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : Gm M (e k) (e (k + 1)) = 1 := by
  have h2 := A k h1 hk (e (k + 1))
  have h3 := G.D_lt (e k)
  have h4 := D1 (M := M) (e k) (e (k + 1))
  rw [ite_eq_left rfl] at h2
  split_ifs at h2 with h5
  · rw [h2] at h4; norm_num at h4; linarith
  · linarith

include G in
theorem Arm.ne2 (A : Arm M e m) {k : ℕ} (h1 : 2 ≤ k) (hk : k ≤ m) : e (k + 1) ≠ e (k - 1) := fun h => by
  have h2 := A k (by omega) hk (e (k + 1))
  rw [ite_eq_left rfl, ite_eq_left ⟨h1, h⟩, A.one G (by omega) hk] at h2
  norm_num at h2

include G in
theorem Arm.Dle (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : ¬ Big M (e k) := by
  have h2 : ∀ j, Gm M (e k) j ^ 2 = Gm M (e k) j := fun j => by
    have h4 := A k h1 hk j
    have h5 := G.D_lt (e k)
    have h6 := D1 (M := M) (e k) j
    split_ifs at h4
    · exfalso; rw [h4] at h6; norm_num at h6; linarith
    · rw [h4]; norm_num
    · rw [h4]; norm_num
    · rw [h4]; norm_num
  unfold Big Dq
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_congr rfl fun j _ => A k h1 hk j, Finset.sum_add_distrib]
  have h3 : ∑ j, (if 2 ≤ k ∧ j = e (k - 1) then (1 : ℝ) else 0) ≤ 1 := by
    by_cases h : 2 ≤ k <;> simp [h]
  have h4 : ∑ j, (if j = e (k + 1) then (1 : ℝ) else 0) = 1 := by simp
  rw [h4]; intro h5; linarith

include G in
/-- **arms from below**: a node that is not big and simple is the last node of an increasing arm -/
theorem Dg.arm {i : B} (hi : ¬ Big M i) (hs : Simp M i) : ∃ e m, 1 ≤ m ∧ Arm M e m ∧ e m = i ∧ ∀ k, 1 ≤ k → k < m → v (e k) < v (e (k + 1)) := by
  have wf : WellFounded fun a b : B => v a < v b := Finite.wellFounded_of_trans_of_irrefl _
  induction i using wf.induction with
  | _ i ih =>
    obtain ⟨p, hp0, -, hp⟩ := G.third i i
    have hp : Gm M i p = 1 := (hs p).resolve_left (by tauto)
    by_cases h : ∃ a, a ≠ p ∧ Gm M i a = 1
    · obtain ⟨a, hap, ha⟩ := h
      have only : ∀ j, j ≠ a → j ≠ p → Gm M i j = 0 := fun j h1 h2 => by
        refine (hs j).resolve_right fun h3 => hi ?_
        have := D3 (M := M) i h1 h2 hap
        unfold Big; rw [h3, ha, hp] at this; linarith
      have E : κ * v i = v a + v p := by
        rw [← G.eig, Finset.sum_eq_add a p hap (fun j _ hj => by rw [only j hj.1 hj.2, zero_mul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ha, hp]; ring
      -- the smaller one of the two neighbours
      have key : ∀ a p, a ≠ p → Gm M i a = 1 → Gm M i p = 1 → (∀ j, j ≠ a → j ≠ p → Gm M i j = 0) → v a < v i →
          ∃ e m, 1 ≤ m ∧ Arm M e m ∧ e m = i ∧ ∀ k, 1 ≤ k → k < m → v (e k) < v (e (k + 1)) := by
        intro a p hap ha hp only hlt
        have ha' : Gm M a i = 1 := by rw [G.symm]; exact ha
        have h1 : ¬ Big M a := fun h2 => absurd (G.big_lt h2 (Or.inl ha')) (not_lt.2 hlt.le)
        obtain ⟨e, m, hm, A, hem, mono⟩ := ih a hlt h1 (G.simp_of h1 ha')
        have h2 : i = e (m + 1) := by
          have h3 := A m hm le_rfl i
          rw [hem, ha'] at h3
          by_contra h4
          rw [ite_eq_right h4, zero_add] at h3
          split_ifs at h3 with h5
          · have h6 := mono (m - 1) (by omega) (by omega)
            rw [show m - 1 + 1 = m by omega, hem, ← h5.2] at h6
            exact absurd h6 (not_lt.2 hlt.le)
          · norm_num at h3
        refine ⟨Function.update e (m + 2) p, m + 1, by omega, ?_, ?_, ?_⟩
        · intro k h3 hk j
          rcases Nat.lt_or_ge m k with h4 | h4
          · obtain rfl : k = m + 1 := by omega
            rw [Function.update_of_ne (by omega), show m + 1 + 1 = m + 2 from rfl, Function.update_self, Nat.add_sub_cancel, Function.update_of_ne (by omega), ← h2, hem]
            by_cases h5 : j = p
            · rw [ite_eq_left h5, h5, hp, ite_eq_right (fun h => hap h.2.symm)]; norm_num
            · rw [ite_eq_right h5]
              by_cases h6 : j = a
              · rw [ite_eq_left ⟨by omega, h6⟩, h6, ha]; norm_num
              · rw [ite_eq_right (fun h => h6 h.2), only j h6 h5]; norm_num
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact A k h3 h4 j
        · rw [Function.update_of_ne (by omega), ← h2]
        · intro k h3 hk
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          rcases Nat.lt_or_ge k m with h4 | h4
          · exact mono k h3 h4
          · obtain rfl : k = m := by omega
            rw [hem, ← h2]; exact hlt
      have k2 := G.k2
      have pi := G.pos i
      rcases lt_or_ge (v a) (v i) with h1 | h1
      · exact key a p hap ha hp only h1
      · exact key p a hap.symm hp ha (fun j h2 h3 => only j h3 h2) (by nlinarith)
    · push Not at h
      refine ⟨fun k => if k = 1 then i else p, 1, le_rfl, ?_, ?_, fun k h1 h2 => by omega⟩
      · intro k h1 hk j
        obtain rfl : k = 1 := by omega
        show Gm M i j = (if j = p then 1 else 0) + (if 2 ≤ 1 ∧ j = p then 1 else 0)
        rw [ite_eq_right (fun h => by omega : ¬ (2 ≤ 1 ∧ j = p)), add_zero]
        by_cases h5 : j = p
        · rw [ite_eq_left h5, h5, hp]
        · rw [ite_eq_right h5]; exact (hs j).resolve_right (h j h5)
      · rfl

/-- a full path: an arm whose last next node is a leaf -/
def Full (M : CoxeterMatrix B) (e : ℕ → B) (m : ℕ) : Prop := Arm M e m ∧ ∀ j, Gm M (e (m + 1)) j = if j = e m then 1 else 0

include G in
/-- the nodes of a full path are all nodes -/
theorem Full.all (F : Full M e m) (hm : 1 ≤ m) (j : B) : ∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧ e k = j := by
  refine G.conn {j | ∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧ e k = j} ⟨e 1, 1, le_rfl, by omega, rfl⟩ ?_ j
  rintro _ ⟨k, h1, hk, rfl⟩ j hj
  rcases Nat.lt_or_ge m k with h4 | h4
  · obtain rfl : k = m + 1 := by omega
    rw [F.2] at hj
    split_ifs at hj with h
    · exact ⟨m, hm, by omega, h.symm⟩
    · exact absurd rfl hj
  · rw [F.1 k h1 h4] at hj
    by_cases h5 : j = e (k + 1)
    · exact ⟨k + 1, by omega, by omega, h5.symm⟩
    · rw [ite_eq_right h5, zero_add] at hj
      split_ifs at hj with h
      · exact ⟨k - 1, by omega, by omega, h.2.symm⟩
      · exact absurd rfl hj

include G in
theorem Full.not_big (F : Full M e m) (hm : 1 ≤ m) (j : B) : ¬ Big M j := by
  obtain ⟨k, h1, hk, rfl⟩ := F.all G hm j
  rcases Nat.lt_or_ge m k with h4 | h4
  · obtain rfl : k = m + 1 := by omega
    unfold Big Dq
    rw [Finset.sum_congr rfl fun j _ => by rw [F.2 j]]
    simp
  · exact F.1.Dle G h1 h4

variable {h : ℕ} (hh : 2 ≤ h) (hk : κ = 2 * Real.cos (Real.pi / h))

include G hk in
/-- the entries on an arm: `v (e k) sin ψ = v (e 1) sin (k ψ)` -/
theorem Arm.sin (A : Arm M e m) : ∀ k, 1 ≤ k → k ≤ m + 1 → v (e k) * Real.sin (Real.pi / h) = v (e 1) * Real.sin ((k : ℝ) * (Real.pi / h)) := by
  intro k h1 h2
  have h3 := (arm_sin (y := fun k => if k = 0 then 0 else v (e k)) (ψ := Real.pi / h) (r := m) (by simp) (fun j h4 h5 => by
    have h6 := A.eig G h4 h5
    rw [← hk]
    by_cases h7 : 2 ≤ j
    · rw [ite_eq_left h7] at h6
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6
    · rw [ite_eq_right h7] at h6
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6) (k - 1) (by omega)).2
  rw [show k - 1 + 1 = k by omega, ite_eq_right (by omega), ite_eq_right (by omega), show ((k - 1 : ℕ) : ℝ) + 1 = k by push_cast [Nat.cast_sub h1]; ring] at h3
  exact h3

include G hh hk in
theorem Arm.lt (A : Arm M e m) : m + 1 < h := by
  by_contra hlt
  have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have h1 := A.sin G hk h (by omega) (by omega)
  rw [show (h : ℝ) * (Real.pi / h) = Real.pi by field_simp, Real.sin_pi, mul_zero] at h1
  have h2 : 0 < Real.sin (Real.pi / h) := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hπ := Real.pi_pos
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by linarith)]; nlinarith)
  exact absurd h1 (mul_pos (G.pos _) h2).ne'

include G hh hk in
/-- **arms from above**: each arm goes on to a big node or to the other end of a path -/
theorem Arm.up (n : ℕ) : ∀ (e : ℕ → B) (m : ℕ), 1 ≤ m → Arm M e m → h ≤ m + n → ∃ e' m', m ≤ m' ∧ Arm M e' m' ∧ (∀ k, k ≤ m + 1 → e' k = e k) ∧ (Big M (e' (m' + 1)) ∨ Full M e' m') := by
  induction n with
  | zero => intro e m _ A h1; have := A.lt G hh hk; omega
  | succ n ih =>
    intro e m hm A h1
    by_cases hp : Big M (e (m + 1))
    · exact ⟨e, m, le_rfl, A, fun _ _ => rfl, Or.inl hp⟩
    have h2 : Gm M (e (m + 1)) (e m) = 1 := by rw [G.symm]; exact A.one G hm le_rfl
    have hs := G.simp_of hp h2
    by_cases h : ∃ q, q ≠ e m ∧ Gm M (e (m + 1)) q = 1
    · obtain ⟨q, hq, hq1⟩ := h
      obtain ⟨e', m', h3, h4, h5, h6⟩ := ih (Function.update e (m + 2) q) (m + 1) (by omega) (by
        intro k h3 hk j
        rcases Nat.lt_or_ge m k with h4 | h4
        · obtain rfl : k = m + 1 := by omega
          rw [Function.update_of_ne (by omega), show m + 1 + 1 = m + 2 from rfl, Function.update_self, Nat.add_sub_cancel, Function.update_of_ne (by omega)]
          by_cases h5 : j = q
          · rw [ite_eq_left h5, h5, hq1, ite_eq_right (fun h => hq h.2)]; norm_num
          · rw [ite_eq_right h5]
            by_cases h6 : j = e m
            · rw [ite_eq_left ⟨by omega, h6⟩, h6, h2]; norm_num
            · rw [ite_eq_right (fun h => h6 h.2), add_zero]
              refine (hs j).resolve_right fun h7 => hp ?_
              have := D3 (M := M) (e (m + 1)) h5 h6 hq
              unfold Big; rw [h7, hq1, h2] at this; linarith
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact A k h3 h4 j) (by omega)
      exact ⟨e', m', by omega, h4, fun k hk => by rw [h5 k (by omega), Function.update_of_ne (by omega)], h6⟩
    · push Not at h
      refine ⟨e, m, le_rfl, A, fun _ _ => rfl, Or.inr ⟨A, fun j => ?_⟩⟩
      by_cases h6 : j = e m
      · rw [ite_eq_left h6, h6, h2]
      · rw [ite_eq_right h6]; exact (hs j).resolve_right (h j h6)

include G hh hk in
/-- **the arms at big nodes**: if there is a big node, then each node that is not big and simple is on an arm that ends at a big node -/
theorem Dg.arm_big {b : B} (hb : Big M b) {i : B} (hi : ¬ Big M i) (hs : Simp M i) : ∃ e m k, 1 ≤ k ∧ k ≤ m ∧ e k = i ∧ Arm M e m ∧ Big M (e (m + 1)) := by
  obtain ⟨e, m, hm, A, hem, -⟩ := G.arm hi hs
  obtain ⟨e', m', h1, h2, h3, h4⟩ := Arm.up G hh hk h e m hm A (by omega)
  refine ⟨e', m', m, hm, h1, by rw [h3 m (by omega), hem], h2, h4.resolve_right fun F => ?_⟩
  exact F.not_big G (by omega) b hb

include G hh hk in
/-- the length of an arm at a big node: `2 m + 4 ≤ h` -/
theorem Arm.len (A : Arm M e m) (hm : 1 ≤ m) (hb : Big M (e (m + 1))) : 2 * m + 4 ≤ h := by
  have h1 := G.cap1 (e (m + 1)) (e m)
  have h2 : Gm M (e (m + 1)) (e m) = 1 := by rw [G.symm]; exact A.one G hm le_rfl
  have pb := G.pos (e (m + 1)); have pa := G.pos (e m)
  have k0 := G.k0
  unfold Big at hb
  rw [h2] at h1
  have h3 : κ * v (e m) + 2 * v (e (m + 1)) ≤ κ ^ 2 * v (e (m + 1)) := by nlinarith
  have h4 : 0 < κ * v (e (m + 1)) - v (e m) := by
    by_contra h5
    have := mul_le_mul_of_nonneg_left (not_lt.1 h5) k0.le
    nlinarith
  have h5 := arm_len (y := fun k => if k = 0 then 0 else if k = m + 2 then κ * v (e (m + 1)) - v (e m) else v (e k)) (h := h) (r := m + 1) hh (by simp) (fun j h6 h7 => by
    rw [← hk]
    rcases Nat.lt_or_ge m j with h8 | h8
    · obtain rfl : j = m + 1 := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]; ring
    · have h9 := A.eig G h6 h8
      by_cases h10 : 2 ≤ j
      · rw [ite_eq_left h10] at h9
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h9
      · rw [ite_eq_right h10] at h9
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h9)
    (fun j h6 h7 => by
      show 0 < (if j = 0 then 0 else if j = m + 2 then κ * v (e (m + 1)) - v (e m) else v (e j))
      rw [ite_eq_right (by omega)]
      split_ifs
      · exact h4
      · exact G.pos _) (by omega) (by
    show (if m + 1 = 0 then 0 else if m + 1 = m + 2 then κ * v (e (m + 1)) - v (e m) else v (e (m + 1))) ≤ Real.cos (Real.pi / h) * (if m + 1 + 1 = 0 then 0 else if m + 1 + 1 = m + 2 then κ * v (e (m + 1)) - v (e m) else v (e (m + 1 + 1)))
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have h6 : Real.cos (Real.pi / h) = κ / 2 := by rw [hk]; ring
    rw [h6]; nlinarith)
  omega

end Diagram

/-! ## The data of a Coxeter system -/

section Data
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

theorem Gm_val (cs : CoxeterSystem M W) (i j : B) : (Gm M i j = 0 ∧ (i = j ∨ M i j = 2)) ∨ (Gm M i j = 1 ∧ M i j = 3) ∨ (Gm M i j ^ 2 = 2 ∧ M i j = 4) ∨ (Gm M i j ^ 2 = Gm M i j + 1 ∧ M i j = 5) ∨ 3 ≤ Gm M i j ^ 2 := by
  by_cases h : i = j
  · exact Or.inl ⟨by unfold Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_left h, mul_zero], Or.inl h⟩
  have e : Gm M i j = 2 * Real.cos (Real.pi / (M i j : ℝ)) := by unfold Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_right h]
  have h2 := F9.Plane.two_le_of_ne cs h
  rcases (by omega : M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 5 ∨ 6 ≤ M i j) with h3 | h3 | h3 | h3 | h3
  · left; rw [e, h3, Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero]; exact ⟨rfl, Or.inr rfl⟩
  · right; left; rw [e, h3, Nat.cast_ofNat, Real.cos_pi_div_three]; norm_num
  · right; right; left; rw [e, h3, Nat.cast_ofNat, Real.cos_pi_div_four]
    exact ⟨by rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sq_sqrt zero_le_two], rfl⟩
  · right; right; right; left; rw [e, h3, Nat.cast_ofNat, Real.cos_pi_div_five]
    exact ⟨by have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); ring_nf; rw [this]; ring, rfl⟩
  · right; right; right; right
    have h6 : (6 : ℝ) ≤ M i j := by exact_mod_cast h3
    have hπ := Real.pi_pos
    have h7 : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (div_le_div_of_nonneg_left hπ.le (by norm_num) h6)
    rw [Real.cos_pi_div_six] at h7
    have h8 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h9 := Real.sqrt_nonneg 3
    rw [e]; nlinarith

/-- the diagram data of a finite irreducible Coxeter group of rank `≥ 3` -/
theorem mkDg (cs : CoxeterSystem M W) (hM : IsIrreducible M) (hc : 3 ≤ Fintype.card B) {h : ℕ} (hh : 2 ≤ h) {v : B → ℝ} (hv : ∀ i, 0 < v i)
    (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / h) * v i) : Dg M v (2 * Real.cos (Real.pi / h)) := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hπ := Real.pi_pos
  have eig : ∀ i, ∑ j, Gm M i j * v j = 2 * Real.cos (Real.pi / h) * v i := fun i => by
    rw [mul_assoc, ← he i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by unfold Gm; ring
  have adj : ∀ i j, (coxeterGraph M).Adj i j → 0 < Gm M i j := fun i j h => mul_pos two_pos (F9.Plane.cosMatrix_pos_of_adj cs h)
  obtain ⟨i₀, j₀, hne⟩ : ∃ i j : B, i ≠ j := Fintype.one_lt_card_iff.1 (by omega)
  obtain ⟨p⟩ := hM.2.preconnected i₀ j₀
  refine ⟨Gm_symm, Gm_nonneg cs, Gm_val cs, hv, eig, ?_, ?_, ?_, hc⟩
  · cases p with
    | nil => exact absurd rfl hne
    | @cons _ w _ h1 _ =>
      have h2 : Gm M i₀ w * v w ≤ 2 * Real.cos (Real.pi / h) * v i₀ := by
        rw [← eig]; exact Finset.single_le_sum (f := fun l => Gm M i₀ l * v l) (fun l _ => mul_nonneg (Gm_nonneg cs i₀ l) (hv l).le) (Finset.mem_univ w)
      exact (mul_pos_iff_of_pos_right (hv i₀)).1 ((mul_pos (adj _ _ h1) (hv w)).trans_le h2)
  · have h1 : 0 < Real.pi / h := by positivity
    have h2 : Real.pi / h ≤ Real.pi := div_le_self hπ.le (by linarith)
    have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 h1
    rw [Real.cos_zero] at h3; linarith
  · intro S hS hcl j
    obtain ⟨i, hi⟩ := hS
    obtain ⟨p⟩ := hM.2.preconnected i j
    induction p with
    | nil => exact hi
    | cons h1 _ ih => exact ih (hcl _ hi _ (adj _ _ h1).ne')

/-- simple roots of one orbit up to sign belong to odd-joined nodes -/
theorem orbit_odd {i j : B} (h : ∃ g : W, ϱ g (simpleRoot i) = simpleRoot j ∨ ϱ g (simpleRoot i) = -simpleRoot j) : F13.OddJoined M i j := by
  obtain ⟨g, h⟩ := h
  refine F13.Eps.lemmaEpsRes cs (isConj_iff.2 ⟨g, ?_⟩)
  rcases h with h | h
  · have h1 := F16.Glue.conj_eq_of_root_eq cs (w := g) (w' := 1) (i := i) (j := j) (by rw [h, map_one]; rfl)
    rwa [one_mul, inv_one, mul_one] at h1
  · have h2 := F16.Glue.geometricRepresentation_mul_simple_simpleRoot cs 1 j
    rw [one_mul, map_one] at h2
    have h1 := F16.Glue.conj_eq_of_root_eq cs (w := g) (w' := cs.simple j) (i := i) (j := j) (by rw [h, h2]; rfl)
    rwa [mul_assoc (cs.simple j), mul_inv_cancel, mul_one] at h1

end Data

/-! ## Part 7. The case of a path -/

/-! ## The test vector -/

section Test2
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- the facts on the matrix `N` that the test vector uses; `st` is the opposite node -/
structure Nf (M : CoxeterMatrix B) (h : ℕ) (θ ψ : ℝ) (v : B → ℝ) (st : B → B) (N : Matrix B B ℝ) : Prop where
  low : ∀ i j, Gm M i j ≤ 2 * Real.cos θ * N i j
  per : ∀ i, (2 * Real.cos θ * Real.cos ψ + 2 * Real.sin θ * Real.sin ψ) * v i ≤ ∑ j, N i j * v j
  dom : h % 2 = 0 → ∀ i, (∀ j, F13.OddJoined M i j → v j ≤ v i) →
    (∑ j, N i j * v j = (2 * Real.cos θ * Real.cos ψ + 2 * Real.sin θ * Real.sin ψ) * v i ∧ ∀ j, Real.cos θ * Gm M i j ≤ N i j)
  arm : ∀ (e : ℕ → B) (m : ℕ), Arm M e m → ∀ k, 1 ≤ k → k ≤ m → 2 * k ≤ h → ∀ y : B → ℝ,
    Real.sin (((k : ℝ) + 1) * θ) * ∑ j, N (e k) j * y j = Real.sin ((k : ℝ) * θ) * y (e (k + 1)) + (if 2 ≤ k then Real.sin (((k : ℝ) + 2) * θ) * y (e (k - 1)) else 0) + Real.sin θ * (y (e 1) + y (st (e 1)))
  nn : ∀ i j, 0 ≤ N i j
  star : ∀ i j, Gm M (st i) (st j) = Gm M i j
  stst : ∀ i, st (st i) = i
  vst : ∀ i, v (st i) = v i
  cnj : ∀ i, F13.OddJoined M i (st i)
  par : ∀ i, st i = i → h % 2 = 0

variable {e : ℕ → B} {m : ℕ} {st : B → B}

theorem Arm.star (A : Arm M e m) (h1 : ∀ i j, Gm M (st i) (st j) = Gm M i j) (h2 : ∀ i, st (st i) = i) : Arm M (fun k => st (e k)) m := fun k a1 hk j => by
  have h3 : ∀ i, (st j = i) ↔ (j = st i) := fun i => ⟨fun h => by rw [← h, h2], fun h => by rw [h, h2]⟩
  have h4 := h1 (e k) (st j)
  rw [h2] at h4
  show Gm M (st (e k)) j = _
  rw [h4, A k a1 hk (st j)]
  simp only [h3]

theorem Full.star (F : Full M e m) (h1 : ∀ i j, Gm M (st i) (st j) = Gm M i j) (h2 : ∀ i, st (st i) = i) : Full M (fun k => st (e k)) m := by
  refine ⟨F.1.star h1 h2, fun j => ?_⟩
  have h3 : ∀ i, (st j = i) ↔ (j = st i) := fun i => ⟨fun h => by rw [← h, h2], fun h => by rw [h, h2]⟩
  have h4 := h1 (e (m + 1)) (st j)
  rw [h2] at h4
  show Gm M (st (e (m + 1))) j = _
  rw [h4, F.2 (st j)]
  simp only [h3]

/-- the reversed path -/
theorem Full.rev (F : Full M e m) (hm : 1 ≤ m) : Full M (fun k => e (m + 2 - k)) m := by
  constructor
  · intro k h1 hk j
    show Gm M (e (m + 2 - k)) j = (if j = e (m + 2 - (k + 1)) then 1 else 0) + (if 2 ≤ k ∧ j = e (m + 2 - (k - 1)) then 1 else 0)
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h2
    · rw [show m + 2 - 1 = m + 1 by omega, F.2, show m + 2 - (1 + 1) = m by omega, ite_eq_right (fun h => by omega : ¬ (2 ≤ 1 ∧ _)), add_zero]
    · rw [F.1 (m + 2 - k) (by omega) (by omega) j, show m + 2 - k + 1 = m + 2 - (k - 1) by omega, show m + 2 - k - 1 = m + 2 - (k + 1) by omega, add_comm]
      congr 1
      · by_cases h : j = e (m + 2 - (k + 1))
        · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
      · by_cases h : j = e (m + 2 - (k - 1))
        · rw [ite_eq_left h, ite_eq_left ⟨h2, h⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
  · intro j
    show Gm M (e (m + 2 - (m + 1))) j = if j = e (m + 2 - m) then 1 else 0
    rw [show m + 2 - (m + 1) = 1 by omega, show m + 2 - m = 2 by omega, F.1 1 le_rfl hm j, ite_eq_right (fun h => by omega : ¬ (2 ≤ 1 ∧ _)), add_zero]

variable {v : B → ℝ} {h : ℕ} {θ ψ : ℝ}

theorem Full.order (G : Dg M v (2 * Real.cos ψ)) (h2 : 2 ≤ h) (hψ : (h : ℝ) * ψ = Real.pi) (F : Full M e m) (hm : 1 ≤ m) : m + 2 = h := by
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have ψe : ψ = Real.pi / h := by field_simp; linarith
  have hπ := Real.pi_pos
  have ψ0 : 0 < ψ := by rw [ψe]; positivity
  have lt := F.1.lt G h2 (by rw [ψe])
  have h3 := (arm_sin (y := fun k => if k = 0 then 0 else if k = m + 2 then 0 else v (e k)) (ψ := ψ) (r := m + 1) (by simp) (fun j h4 h5 => by
    rcases Nat.lt_or_ge m j with h8 | h8
    · obtain rfl : j = m + 1 := by omega
      have h9 : v (e m) = 2 * Real.cos ψ * v (e (m + 1)) := by rw [← G.eig, Finset.sum_congr rfl fun j _ => by rw [F.2 j]]; simp
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, add_zero]; exact h9
    · have h6 := F.1.eig G h4 h8
      by_cases h7 : 2 ≤ j
      · rw [ite_eq_left h7] at h6
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6
      · rw [ite_eq_right h7] at h6
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6) (m + 1) le_rfl).2
  rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_mul, ite_eq_right (by omega), ite_eq_right (by omega)] at h3
  have h4 : Real.sin (((m + 1 : ℕ) + 1 : ℝ) * ψ) = 0 := by
    rcases mul_eq_zero.1 h3.symm with h5 | h5
    · exact absurd h5 (G.pos _).ne'
    · exact h5
  by_contra hne
  have h5 : ((m : ℝ) + 3) ≤ h := by exact_mod_cast (by omega : m + 3 ≤ h)
  refine absurd h4 (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [← hψ]
  push_cast
  exact mul_lt_mul_of_pos_right (by linarith) ψ0

/-- **the case of a path**: no big node -/
theorem path_case {N : Matrix B B ℝ} (G : Dg M v (2 * Real.cos ψ)) (F : Nf M h θ ψ v st N) (h2 : 2 ≤ h) (hθ : ((h : ℝ) + 2) * θ = Real.pi) (hψ : (h : ℝ) * ψ = Real.pi)
    (hB : ∀ b, ¬ Big M b) (h20 : 20 < Fintype.card B * h) : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
  classical
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have ψe : ψ = Real.pi / h := by field_simp; linarith
  have kap : 2 * Real.cos ψ = 2 * Real.cos (Real.pi / h) := by rw [ψe]
  have hs : ∀ i, Simp M i := fun i => by
    by_contra h
    obtain ⟨p, -, -, hp⟩ := G.leaf (hB i) h
    exact hB p hp
  obtain ⟨i₀⟩ : Nonempty B := Fintype.card_pos_iff.1 (by have := G.card; omega)
  obtain ⟨e₀, m₀, hm₀, A₀, -, -⟩ := G.arm (hB i₀) (hs i₀)
  obtain ⟨e₁, m₁, h1, -, -, h3⟩ := Arm.up G h2 kap h e₀ m₀ hm₀ A₀ (by omega)
  have F₁ : Full M e₁ m₁ := h3.resolve_left (hB _)
  have ord₁ := F₁.order G h2 hψ (by omega)
  have card₁ : Fintype.card B ≤ m₁ + 1 := by
    have h4 : (Finset.univ : Finset B) ⊆ (Finset.Icc 1 (m₁ + 1)).image e₁ := fun j _ => by
      obtain ⟨k, h5, h6, h7⟩ := F₁.all G (by omega) j
      exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨h5, h6⟩, h7⟩
    have h5 := (Finset.card_le_card h4).trans Finset.card_image_le
    rw [Finset.card_univ, Nat.card_Icc] at h5; omega
  have h6 : 6 ≤ h := by
    by_contra hlt
    have h7 : Fintype.card B ≤ 4 := by omega
    have := Nat.mul_le_mul h7 (by omega : h ≤ 5)
    omega
  obtain ⟨θ0, -, -, -, s0, -, -⟩ := ang_facts h6 hθ hψ
  have sp : ∀ j : ℕ, 1 ≤ j → j ≤ h + 1 → 0 < Real.sin ((j : ℝ) * θ) := fun j h7 h8 => by
    have h7' : (1 : ℝ) ≤ j := by exact_mod_cast h7
    have h8' : (j : ℝ) ≤ h + 1 := by exact_mod_cast h8
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hθ]; nlinarith)
  have pp : ∀ k, 1 ≤ k → k < h → 0 < pv h θ k := fun k h7 h8 => by
    rcases Nat.lt_or_ge h (2 * k) with h9 | h9
    · rw [← pv_symm hθ (k := k) (by omega)]; exact pv_pos hθ (by omega) (by omega)
    · exact pv_pos hθ h7 h9
  -- the largest value over all full paths
  have fin : ∀ i, {r : ℝ | ∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ k ≤ m + 1 ∧ e k = i ∧ r = pv h θ k}.Finite := fun i => by
    refine ((Finset.range h).image fun k => pv h θ k).finite_toSet.subset ?_
    rintro r ⟨e, m, k, hm, F', h7, h8, -, rfl⟩
    have := F'.order G h2 hψ hm
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  have ex : ∀ i, ∃ r : ℝ, (∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ k ≤ m + 1 ∧ e k = i ∧ r = pv h θ k) ∧ ∀ e m k, 1 ≤ m → Full M e m → 1 ≤ k → k ≤ m + 1 → e k = i → pv h θ k ≤ r := fun i => by
    obtain ⟨k, h7, h8, h9⟩ := F₁.all G (by omega) i
    obtain ⟨r, hr, hmax⟩ := Set.exists_max_image _ id (fin i) ⟨_, e₁, m₁, k, by omega, F₁, h7, h8, h9, rfl⟩
    exact ⟨r, hr, fun e m k a1 a2 a3 a4 a5 => hmax _ ⟨e, m, k, a1, a2, a3, a4, a5, rfl⟩⟩
  choose y yr ym using ex
  have strict : ∀ i, 2 * y i < ∑ j, N i j * y j := fun i => by
    obtain ⟨e, m, k, hm, F', h7, h8, h9, hy⟩ : ∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ 2 * k ≤ h ∧ e k = i ∧ y i = pv h θ k := by
      obtain ⟨e, m, k, hm, F', h7, h8, h9, hy⟩ := yr i
      have o := F'.order G h2 hψ hm
      rcases Nat.lt_or_ge h (2 * k) with h10 | h10
      · refine ⟨fun k => e (m + 2 - k), m, h - k, hm, F'.rev hm, by omega, by omega, ?_, ?_⟩
        · show e (m + 2 - (h - k)) = i
          rw [show m + 2 - (h - k) = k by omega]; exact h9
        · rw [hy, pv_symm hθ (by omega)]
      · exact ⟨e, m, k, hm, F', h7, h10, h9, hy⟩
    have o := F'.order G h2 hψ hm
    have row := F.arm e m F'.1 k h7 (by omega) h8 y
    rw [h9] at row
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have t1 := ym _ e m (k + 1 + 1) hm F' (by omega) (by omega) rfl
    have t3 := ym _ e m 1 hm F' le_rfl (by omega) rfl
    have t4 := ym _ (fun k => st (e k)) m 1 hm (F'.star F.star F.stst) le_rfl (by omega) rfl
    have p1 := sp (k + 1) (by omega) (by omega)
    have p2 := sp (k + 2) (by omega) (by omega)
    have p3 := sp (k + 3) (by omega) (by omega)
    have hrec := pv_rec h θ k
    have hone := pv_one h6 hθ hψ
    have t2 : Real.sin (((k + 3 : ℕ) : ℝ) * θ) * pv h θ k ≤ if 2 ≤ k + 1 then Real.sin ((((k + 1 : ℕ) : ℝ) + 2) * θ) * y (e (k + 1 - 1)) else 0 := by
      by_cases h10 : 2 ≤ k + 1
      · rw [ite_eq_left h10, Nat.add_sub_cancel]
        have h11 := ym _ e m k hm F' (by omega) (by omega) rfl
        rw [show (((k + 1 : ℕ) : ℝ) + 2) = ((k + 3 : ℕ) : ℝ) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left h11 p3.le
      · rw [ite_eq_right h10, show k = 0 by omega, pv_zero, mul_zero]
    have u1 := mul_le_mul_of_nonneg_left t1 p1.le
    have u3 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) s0.le
    have p2' : 0 < Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) := by
      rw [show (((k + 1 : ℕ) : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring]; exact p2
    refine lt_of_mul_lt_mul_left ?_ p2'.le
    rw [row, hy]
    push_cast at hrec u1 u3 t2 ⊢
    rw [show ((k : ℝ) + 1 + 1) = k + 2 by ring]
    linarith
  refine ⟨y, i₀, fun i => ?_, fun i => (strict i).le, strict i₀⟩
  obtain ⟨e, m, k, hm, F', h7, h8, -, hy⟩ := yr i
  have o := F'.order G h2 hψ hm
  rw [hy]; exact (pp k h7 (by omega)).le

/-- the numbers of the case with a big node; `ε` has one form for `h < 10` and one for `h ≥ 10` -/
theorem nums (h6 : 6 ≤ h) (hθ : ((h : ℝ) + 2) * θ = Real.pi) (hψ : (h : ℝ) * ψ = Real.pi) : ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧ lam θ ψ ≤ ε * (2 * Real.cos θ * Real.cos ψ) ∧
    (10 ≤ h → Real.cos θ * lam θ ψ ≤ ε * Real.cos ψ) ∧
    (∀ m, 1 ≤ m → 2 * m + 4 ≤ h → lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ) < 3 * (Real.cos θ * gn θ ψ m)) ∧
    (8 ≤ h → ∀ m, 1 ≤ m → 2 * m + 4 ≤ h → lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ) < Real.cos θ * gn θ ψ m) ∧
    (8 ≤ h → ∀ m, 2 ≤ m → 2 * m + 4 ≤ h → lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ + Real.cos θ * 2 / (2 * Real.cos ψ)) < Real.cos θ * gn θ ψ m) ∧
    (10 ≤ h → ∀ f, 0 ≤ f → f ≤ 2.6181 → ∀ m, 1 ≤ m → 2 * m + 4 ≤ h → lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ + Real.cos θ * f / (2 * Real.cos ψ)) < Real.cos θ * gn θ ψ m) := by
  have l0 := lam_nonneg θ ψ
  obtain ⟨-, -, -, -, -, c0, -⟩ := ang_facts h6 hθ hψ
  obtain ⟨-, C0, -⟩ := more h6 hθ hψ
  have cC2 : 0 < 2 * Real.cos θ * Real.cos ψ := mul_pos (mul_pos two_pos c0) C0
  rcases lt_or_ge h 10 with h10 | h10
  · obtain ⟨n1, n2⟩ := n6 h6 hθ hψ
    refine ⟨lam θ ψ / (2 * Real.cos θ * Real.cos ψ), div_nonneg l0 cC2.le, n2, by rw [div_mul_cancel₀ _ cC2.ne'], fun h => by omega, fun m hm hj => ?_, fun h8 => (n8 hθ hψ h8).1, fun h8 => (n8 hθ hψ h8).2, fun h => by omega⟩
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · exact n1
    · have := (n8 hθ hψ (by omega)).1 m hm hj
      have := mul_nonneg c0.le (gn_nonneg hθ hψ h6 hm hj)
      linarith
  · have e0 : 0 ≤ Real.cos θ * lam θ ψ / Real.cos ψ := div_nonneg (mul_nonneg c0.le l0) C0.le
    obtain ⟨n1, n2, n4⟩ := n10 hθ hψ h10 (f := 0) (by norm_num) le_rfl
    refine ⟨Real.cos θ * lam θ ψ / Real.cos ψ, e0, n2, n4, fun _ => by rw [div_mul_cancel₀ _ C0.ne'], fun m hm hj => ?_, fun _ m hm hj => ?_, fun _ m hm hj => ?_, fun _ f f0 hf m hm hj => (n10 hθ hψ h10 hf f0).1 m hm hj⟩
    · have := n1 m hm hj
      rw [mul_zero, zero_div, add_zero] at this
      have := mul_nonneg c0.le (gn_nonneg hθ hψ h6 hm hj)
      linarith
    · have := n1 m hm hj
      rwa [mul_zero, zero_div, add_zero] at this
    · exact (n10 hθ hψ h10 (f := 2) (by norm_num) zero_le_two).1 m (by omega) hj

theorem Dg.big_nbr {κ : ℝ} (G : Dg M v κ) {b : B} (hb : Big M b) : ∃ a, Gm M b a = 1 := by
  by_contra h
  push Not at h
  obtain ⟨a, -, -, ha⟩ := G.third b b
  have ha : Gm M b a ≠ 0 := by tauto
  have h1 := (G.cases ha).resolve_left (h a)
  have h2 := G.sq_lt b a
  have k0 := G.k0; have k2 := G.k2
  have h3 : ∀ c, c ≠ a → Gm M b c = 0 := fun c hc => by
    by_contra h4
    have h5 := (G.cases h4).resolve_left (h c)
    have h6 := D2 (M := M) b hc
    have h7 := G.D_lt b
    linarith
  have h9 : Dq M b = Gm M b a ^ 2 := Finset.sum_eq_single a (fun c _ hc => by rw [h3 c hc]; norm_num) (fun h => absurd (Finset.mem_univ a) h)
  unfold Big at hb
  nlinarith

/-- the square of `κ`: it is `3` for `h = 6`, it is `< 4 cos² (π / 10)` for `h < 10`, and it is `> 3.4` for `h ≥ 8` -/
theorem kap_sq (h6 : 6 ≤ h) (hψ : (h : ℝ) * ψ = Real.pi) : (h = 6 → (2 * Real.cos ψ) ^ 2 = 3) ∧ (h < 10 → (2 * Real.cos ψ) ^ 2 < 2 + (1 + √5) / 2) ∧ (8 ≤ h → 3.4 < (2 * Real.cos ψ) ^ 2) := by
  have q1 : 1.4142 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hπ := Real.pi_pos
  have c8 : ∀ x : ℝ, 8 * x = Real.pi → (2 * Real.cos x) ^ 2 = 2 + √2 := fun x hx => by
    rw [mul_pow, Real.cos_sq, show 2 * x = Real.pi / 4 by linarith, Real.cos_pi_div_four]; ring
  refine ⟨fun h => ?_, fun h9 => ?_, fun h8' => ?_⟩
  · subst h
    push_cast at hψ
    rw [show ψ = Real.pi / 6 by linarith, Real.cos_pi_div_six]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  · have h1 : (6 : ℝ) ≤ h := by exact_mod_cast h6
    have h2 : (h : ℝ) < 10 := by exact_mod_cast h9
    have ψ0 : 0 < ψ := (mul_pos_iff_of_pos_left (show (0 : ℝ) < h by linarith)).1 (by rw [hψ]; exact hπ)
    have h3 := mul_lt_mul_of_pos_right h2 ψ0
    have h4 := mul_le_mul_of_nonneg_right h1 ψ0.le
    have h5 : Real.cos (2 * ψ) < Real.cos (Real.pi / 5) := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_div_five] at h5
    rw [mul_pow, Real.cos_sq]; linarith
  · have h8 : (8 : ℝ) ≤ h := by exact_mod_cast h8'
    have ψ0 : 0 < ψ := (mul_pos_iff_of_pos_left (show (0 : ℝ) < h by linarith)).1 (by rw [hψ]; exact hπ)
    have h1 : Real.cos (Real.pi / 8) ≤ Real.cos ψ := Real.cos_le_cos_of_nonneg_of_le_pi ψ0.le (by linarith) (by nlinarith)
    have h2 : 0 ≤ Real.cos (Real.pi / 8) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h3 := c8 (Real.pi / 8) (by ring)
    have h4 := pow_le_pow_left₀ (mul_nonneg zero_le_two h2) (mul_le_mul_of_nonneg_left h1 zero_le_two) 2
    rw [h3] at h4; linarith

end Test2

/-! ## Part 8. The case with a big node -/

/-! ## The case with a big node -/

section BigCase
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {st : B → B} {v : B → ℝ} {h : ℕ} {θ ψ : ℝ}

set_option maxHeartbeats 8000000 in
/-- **the case with a big node** -/
theorem big_case {N : Matrix B B ℝ} (G : Dg M v (2 * Real.cos ψ)) (F : Nf M h θ ψ v st N) (h2 : 2 ≤ h) (hθ : ((h : ℝ) + 2) * θ = Real.pi) (hψ : (h : ℝ) * ψ = Real.pi)
    (hb0 : ∃ b, Big M b) (h20 : 20 < Fintype.card B * h) : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
  classical
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have ψe : ψ = Real.pi / h := by field_simp; linarith
  have kap : 2 * Real.cos ψ = 2 * Real.cos (Real.pi / h) := by rw [ψe]
  obtain ⟨b₀, hb₀⟩ := hb0
  have bdom : ∀ b, Big M b → ∀ j, F13.OddJoined M b j → v j ≤ v b := fun b hb j hj => by
    rcases G.big_max hb hj with h | h
    · exact (congrArg v h).le
    · exact h.le
  have bst : ∀ b, Big M b → st b = b := fun b hb => by
    rcases G.big_max hb (F.cnj b) with h | h
    · exact h
    · rw [F.vst] at h; exact absurd h (lt_irrefl _)
  have hev : h % 2 = 0 := F.par b₀ (bst b₀ hb₀)
  -- the simple neighbours of a big node are ends of arms
  have nbr : ∀ b a, Big M b → Gm M b a = 1 → ∃ (e : ℕ → B) (m : ℕ), 1 ≤ m ∧ Arm M e m ∧ e m = a ∧ e (m + 1) = b ∧ 2 * m + 4 ≤ h := by
    intro b a hb hab
    have hab' : Gm M a b = 1 := by rw [G.symm]; exact hab
    have ha := G.big_simple hb hab
    obtain ⟨e, m, k, h1, hk, hek, A, hB⟩ := G.arm_big h2 kap hb₀ ha (G.simp_of ha hab')
    have row := A k h1 hk b
    rw [hek, hab'] at row
    have h3 : b = e (k + 1) := by
      by_contra h4
      rw [ite_eq_right h4, zero_add] at row
      by_cases h5 : 2 ≤ k ∧ b = e (k - 1)
      · exact A.Dle G (k := k - 1) (by omega) (by omega) (h5.2 ▸ hb)
      · rw [ite_eq_right h5] at row; norm_num at row
    have h4 : k = m := by
      by_contra h5
      exact A.Dle G (k := k + 1) (by omega) (by omega) (h3 ▸ hb)
    subst h4
    exact ⟨e, k, h1, A, hek, h3.symm, A.len G h2 kap h1 hB⟩
  have h6 : 6 ≤ h := by
    obtain ⟨a, ha⟩ := G.big_nbr hb₀
    obtain ⟨e, m, h1, -, -, -, h3⟩ := nbr b₀ a hb₀ ha
    omega
  obtain ⟨k6, k8, k8'⟩ := kap_sq h6 hψ
  obtain ⟨θ0, -, -, -, s0, c0, -⟩ := ang_facts h6 hθ hψ
  obtain ⟨-, C0, S0, -, -, ψ0, -⟩ := more h6 hθ hψ
  obtain ⟨ε, ε0, ε1, εl, εc, z6, z8, z82, z10⟩ := nums h6 hθ hψ
  have l0 := lam_nonneg θ ψ
  have Aeq : 2 * Real.cos θ * Real.cos ψ + 2 * Real.sin θ * Real.sin ψ = 2 - lam θ ψ := by unfold lam; ring
  have sp : ∀ j : ℕ, 1 ≤ j → j ≤ h + 1 → 0 < Real.sin ((j : ℝ) * θ) := fun j h7 h8 => by
    have h7' : (1 : ℝ) ≤ j := by exact_mod_cast h7
    have h8' : (j : ℝ) ≤ h + 1 := by exact_mod_cast h8
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hθ]; nlinarith)
  have five : ∀ i j, Gm M i j ^ 2 = Gm M i j + 1 → 10 ≤ h ∧ Gm M i j ^ 2 ≤ 2.6181 := fun i j hg => by
    have g0 := G.nn i j
    have g1 : 1.6 < Gm M i j := by nlinarith
    have g2 : Gm M i j ≤ 1.6181 := by nlinarith
    have g3 := G.sq_lt i j
    refine ⟨?_, by linarith⟩
    by_contra hlt
    have h7 := k8 (by omega)
    have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have s50 := Real.sqrt_nonneg 5
    have q : 0 < ((1 + √5) / 2 - Gm M i j) * (Gm M i j + (√5 - 1) / 2) := mul_pos (by linarith) (by linarith)
    linarith only [q, s5, hg]
  -- the largest value over all arms
  have fin : ∀ i, {r : ℝ | ∃ e m k, 1 ≤ k ∧ k ≤ m ∧ Arm M e m ∧ Big M (e (m + 1)) ∧ e k = i ∧ r = v (e (m + 1)) * (bd θ k / bd θ (m + 1))}.Finite := fun i => by
    refine ((Finset.univ ×ˢ (Finset.range h ×ˢ Finset.range h)).image fun x : B × ℕ × ℕ => v x.1 * (bd θ x.2.2 / bd θ (x.2.1 + 1))).finite_toSet.subset ?_
    rintro r ⟨e, m, k, h1, hk, A, -, -, rfl⟩
    have := A.lt G h2 kap
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(e (m + 1), m, k), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_range.2 (by show m < h; omega), Finset.mem_range.2 (by show k < h; omega)⟩⟩, rfl⟩)
  have ex : ∀ i, ∃ r : ℝ, (Big M i → r = v i) ∧
      (¬ Big M i → Simp M i → (∃ e m k, 1 ≤ k ∧ k ≤ m ∧ Arm M e m ∧ Big M (e (m + 1)) ∧ e k = i ∧ r = v (e (m + 1)) * (bd θ k / bd θ (m + 1))) ∧
        ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → Big M (e (m + 1)) → e k = i → v (e (m + 1)) * (bd θ k / bd θ (m + 1)) ≤ r) ∧
      (¬ Big M i → ¬ Simp M i → r = (1 - ε) * v i) := fun i => by
    by_cases hB : Big M i
    · exact ⟨v i, fun _ => rfl, fun h => absurd hB h, fun h => absurd hB h⟩
    by_cases hS : Simp M i
    · obtain ⟨e, m, k, h1, hk, hek, A, hB'⟩ := G.arm_big h2 kap hb₀ hB hS
      obtain ⟨r, hr, hmax⟩ := Set.exists_max_image _ id (fin i) ⟨_, e, m, k, h1, hk, A, hB', hek, rfl⟩
      exact ⟨r, fun h => absurd h hB, fun _ _ => ⟨hr, fun e m k h1 hk A hB' hek => hmax _ ⟨e, m, k, h1, hk, A, hB', hek, rfl⟩⟩, fun _ h => absurd hS h⟩
    · exact ⟨(1 - ε) * v i, fun h => absurd h hB, fun _ h => absurd h hS, fun _ _ => rfl⟩
  choose y yB yS yL using ex
  have yA : ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → Big M (e (m + 1)) → v (e (m + 1)) * (bd θ k / bd θ (m + 1)) ≤ y (e k) := fun e m k h1 hk A hB =>
    (yS _ (A.Dle G h1 hk) (G.simp_of (A.Dle G h1 hk) (A.one G h1 hk))).2 e m k h1 hk A hB rfl
  have vA : ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → v (e k) * Real.sin (((m : ℝ) + 1) * ψ) = v (e (m + 1)) * Real.sin ((k : ℝ) * ψ) := fun e m k h1 hk A => by
    have a1 := A.sin G kap k h1 (by omega)
    have a2 := A.sin G kap (m + 1) (by omega) le_rfl
    rw [← ψe] at a1 a2
    push_cast at a2
    refine mul_right_cancel₀ S0.ne' ?_
    linear_combination Real.sin (((m : ℝ) + 1) * ψ) * a1 - Real.sin ((k : ℝ) * ψ) * a2
  have Sm : ∀ m, 2 * m + 4 ≤ h → 0 < Real.sin (((m : ℝ) + 1) * ψ) := fun m hm => by
    have := sψ_pos hψ (j := m + 1) (by omega) (by omega)
    push_cast at this; exact this
  have yV : ∀ i, ¬ Big M i → Simp M i → v i ≤ y i := fun i hi hs => by
    obtain ⟨e, m, k, h1, hk, hek, A, hB⟩ := G.arm_big h2 kap hb₀ hi hs
    have len := A.len G h2 kap (by omega) hB
    have a1 := yA e m k h1 hk A hB
    have a2 := vA e m k h1 hk A
    have a3 := quot_anti hθ hψ h6 (k := k) (n := m + 1) h1 (by omega) (by omega)
    push_cast at a3
    have bm := bd_pos hθ (j := m + 1) (by omega) (by omega)
    rw [← hek]
    refine le_trans ?_ a1
    refine le_of_mul_le_mul_right ?_ (Sm m len)
    rw [a2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (G.pos _).le
    rw [div_mul_eq_mul_div, le_div_iff₀ bm]; linarith
  have yG : ∀ b a, Big M b → Gm M b a = 1 → ∃ m, 1 ≤ m ∧ 2 * m + 4 ≤ h ∧ gn θ ψ m * v b ≤ y a - v a ∧ (m = 1 → ∀ j, j ≠ b → Gm M a j = 0) := by
    intro b a hb hab
    obtain ⟨e, m, hm, A, hem, hb', len⟩ := nbr b a hb hab
    have a1 := yA e m m hm le_rfl A (by rw [hb']; exact hb)
    have a2 := vA e m m hm le_rfl A
    rw [hem, hb'] at a1 a2
    refine ⟨m, hm, len, ?_, ?_⟩
    · have a3 : v a = v b * (Real.sin ((m : ℝ) * ψ) / Real.sin (((m : ℝ) + 1) * ψ)) := by rw [← mul_div_assoc, eq_div_iff (Sm m len).ne']; exact a2
      unfold gn; linarith
    · rintro rfl j hj
      have a4 := A 1 le_rfl le_rfl j
      rw [hem, hb', ite_eq_right hj, ite_eq_right (fun h => by omega : ¬ (2 ≤ 1 ∧ _)), add_zero] at a4
      exact a4
  have yW : ∀ j, (1 - ε) * v j ≤ y j := fun j => by
    have pj := G.pos j
    have a1 : (1 - ε) * v j ≤ v j := by have := mul_nonneg ε0 pj.le; linarith
    by_cases hB : Big M j
    · rw [yB j hB]; exact a1
    by_cases hS : Simp M j
    · exact a1.trans (yV j hB hS)
    · exact (yL j hB hS).ge
  have y0 : ∀ j, 0 ≤ y j := fun j => (mul_nonneg (sub_nonneg.2 ε1) (G.pos j).le).trans (yW j)
  -- the rows of the arm nodes
  have simple_row : ∀ i, ¬ Big M i → Simp M i → 2 * y i ≤ ∑ j, N i j * y j := by
    intro i hi hs
    obtain ⟨⟨e, m, k, h1, hk, A, hB, hek, hy⟩, -⟩ := yS i hi hs
    have len := A.len G h2 kap (by omega) hB
    have row := F.arm e m A k h1 hk (by omega) y
    rw [hek] at row
    have bm := bd_pos hθ (j := m + 1) (by omega) (by omega)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = v (e (m + 1)) / bd θ (m + 1) := ⟨_, rfl⟩
    have val : ∀ k, 1 ≤ k → k ≤ m + 1 → Q * bd θ k ≤ y (e k) := fun k a1 a2 => by
      rcases (by omega : k ≤ m ∨ k = m + 1) with a3 | rfl
      · have := yA e m k a1 a3 A hB
        rw [hQ, div_mul_eq_mul_div, mul_div_assoc]; exact this
      · rw [yB _ hB, hQ, div_mul_cancel₀ _ bm.ne']
    have val' : Q * bd θ 1 ≤ y (st (e 1)) := by
      have a1 : v (st (e (m + 1))) * (bd θ 1 / bd θ (m + 1)) ≤ y (st (e 1)) :=
        yA (fun k => st (e k)) m 1 le_rfl (by omega) (A.star F.star F.stst) (by show Big M (st (e (m + 1))); rw [bst _ hB]; exact hB)
      rw [F.vst] at a1
      rw [hQ, div_mul_eq_mul_div, mul_div_assoc]; exact a1
    have hy' : y i = Q * bd θ k := by rw [hy, hQ, div_mul_eq_mul_div, mul_div_assoc]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have p1 := sp (k + 1) (by omega) (by omega)
    have p2 := sp (k + 2) (by omega) (by omega)
    have p3 := sp (k + 3) (by omega) (by omega)
    have hrec := bd_rec θ k
    rw [← bd_one θ] at hrec
    have t2 : Real.sin (((k + 3 : ℕ) : ℝ) * θ) * (Q * bd θ k) ≤ if 2 ≤ k + 1 then Real.sin ((((k + 1 : ℕ) : ℝ) + 2) * θ) * y (e (k + 1 - 1)) else 0 := by
      by_cases h10 : 2 ≤ k + 1
      · rw [ite_eq_left h10, Nat.add_sub_cancel, show (((k + 1 : ℕ) : ℝ) + 2) = ((k + 3 : ℕ) : ℝ) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left (val k (by omega) (by omega)) p3.le
      · rw [ite_eq_right h10, show k = 0 by omega, bd_zero, mul_zero, mul_zero]
    have u1 := mul_le_mul_of_nonneg_left (val (k + 1 + 1) (by omega) (by omega)) p1.le
    have u3 := mul_le_mul_of_nonneg_left (add_le_add (val 1 le_rfl (by omega)) val') s0.le
    have p2' : 0 < Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) := by
      rw [show (((k + 1 : ℕ) : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring]; exact p2
    refine le_of_mul_le_mul_left ?_ p2'
    rw [row, hy']
    have rQ : Q * (Real.sin ((k + 1 : ℝ) * θ) * bd θ (k + 2)) = Q * (2 * Real.sin ((k + 2 : ℝ) * θ) * bd θ (k + 1) - Real.sin ((k + 3 : ℝ) * θ) * bd θ k - 2 * Real.sin θ * bd θ 1) := by rw [hrec]
    push_cast at u1 u3 t2 ⊢
    rw [show ((k : ℝ) + 1 + 1) = k + 2 by ring]
    rw [show k + 1 + 1 = k + 2 from rfl] at u1 ⊢
    linarith
  -- the rows of the leaves at a multiple edge
  have leaf_row : ∀ q, ¬ Big M q → ¬ Simp M q → 2 * y q ≤ ∑ j, N q j * y j := by
    intro q hq hs
    obtain ⟨p, hp2, hp0, hpB⟩ := G.leaf hq hs
    have pq := G.pos q; have pp := G.pos p
    have E : 2 * Real.cos ψ * v q = Gm M q p * v p := by
      rw [← G.eig]; exact Finset.sum_eq_single p (fun j _ hj => by rw [hp0 j hj, zero_mul]) (fun h => absurd (Finset.mem_univ p) h)
    have L : lam θ ψ * v q ≤ ε * (N q p * v p) := by
      rcases G.val q p with h | h | h | h
      · rw [h.1] at hp2; norm_num at hp2
      · rw [h.1] at hp2; norm_num at hp2
      · -- label 4: the leaf is alone in its class
        have cls : ∀ j, F13.OddJoined M q j → j = q := fun j hj => by
          unfold F13.OddJoined at hj
          induction hj with
          | refl => rfl
          | @tail x z _ hxz ih =>
            rw [ih] at hxz
            by_contra hne
            have h3 := G.odd (Ne.symm hne) hxz
            by_cases hzp : z = p
            · rw [hzp] at h3
              rcases h3 with h3 | h3
              · rw [h3] at hp2; norm_num at hp2
              · have h4 : Gm M q p = 1 := by linarith [h.1]
                rw [h4] at hp2; norm_num at hp2
            · rw [hp0 z hzp] at h3; norm_num at h3
        have D := (F.dom hev q fun j hj => (congrArg v (cls j hj)).le).2 p
        have h4 := mul_le_mul_of_nonneg_right D pp.le
        have h5 : 2 * Real.cos θ * Real.cos ψ * v q ≤ N q p * v p := by
          have : Real.cos θ * (2 * Real.cos ψ * v q) = Real.cos θ * (Gm M q p * v p) := by rw [E]
          linarith
        have h7 := mul_le_mul_of_nonneg_left h5 ε0
        have h8 := mul_le_mul_of_nonneg_right εl pq.le
        linarith
      · -- label 5
        have h10 := (five q p h.1).1
        have h4 := mul_le_mul_of_nonneg_right (F.low q p) pp.le
        have h5 := mul_le_mul_of_nonneg_right (εc h10) pq.le
        have h7 : Real.cos ψ * v q ≤ Real.cos θ * (N q p * v p) := by linarith
        have h8 := mul_le_mul_of_nonneg_left h7 ε0
        refine le_of_mul_le_mul_left ?_ c0
        linarith
    have R : (1 - ε) * ∑ j, N q j * v j + ε * (N q p * v p) ≤ ∑ j, N q j * y j := by
      have h4 : ∑ j, ((1 - ε) * (N q j * v j) + if j = p then ε * (N q p * v p) else 0) ≤ ∑ j, N q j * y j := Finset.sum_le_sum fun j _ => by
        by_cases h : j = p
        · rw [ite_eq_left h, h, yB p hpB]; linarith
        · rw [ite_eq_right h, add_zero]
          have := mul_le_mul_of_nonneg_left (yW j) (F.nn q j)
          linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ p)] at h4
      exact h4
    have P := mul_le_mul_of_nonneg_left (F.per q) (sub_nonneg.2 ε1)
    rw [Aeq] at P
    rw [yL q hq hs]
    have := mul_nonneg (mul_nonneg ε0 l0) pq.le
    linarith
  -- the rows of the big nodes
  have big_row : ∀ b, Big M b → 2 * y b < ∑ j, N b j * y j := by
    intro b hb
    have pb := G.pos b
    obtain ⟨D1', D2'⟩ := F.dom hev b (bdom b hb)
    rw [Aeq] at D1'
    obtain ⟨w, hw⟩ : ∃ w : B → ℝ, w = fun j => if Big M j ∨ Simp M j then y j - v j else 0 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : B → ℝ, q = fun j => if Big M j ∨ Simp M j then 0 else v j := ⟨_, rfl⟩
    have w1 : ∀ j, (Big M j ∨ Simp M j) → w j = y j - v j ∧ q j = 0 := fun j hj => ⟨by rw [hw]; exact ite_eq_left hj, by rw [hq]; exact ite_eq_left hj⟩
    have w2 : ∀ j, ¬ (Big M j ∨ Simp M j) → w j = 0 ∧ q j = v j := fun j hj => ⟨by rw [hw]; exact ite_eq_right hj, by rw [hq]; exact ite_eq_right hj⟩
    have w0 : ∀ j, 0 ≤ w j := fun j => by
      by_cases hj : Big M j ∨ Simp M j
      · rw [(w1 j hj).1]
        by_cases hB : Big M j
        · rw [yB j hB]; linarith
        · linarith [yV j hB (hj.resolve_left hB)]
      · rw [(w2 j hj).1]
    have q1 : ∀ j, q j ≤ v j := fun j => by
      by_cases hj : Big M j ∨ Simp M j
      · rw [(w1 j hj).2]; exact (G.pos j).le
      · rw [(w2 j hj).2]
    have yj : ∀ j, y j = v j + w j - ε * q j := fun j => by
      by_cases hj : Big M j ∨ Simp M j
      · rw [(w1 j hj).1, (w1 j hj).2]; ring
      · rw [(w2 j hj).1, (w2 j hj).2, yL j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))]; ring
    have S1 : ∑ j, N b j * y j = ∑ j, N b j * v j + ∑ j, N b j * w j - ε * ∑ j, N b j * q j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [yj j]; ring
    have S2 : Real.cos θ * ∑ j, Gm M b j * w j ≤ ∑ j, N b j * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_right (D2' j) (w0 j)
      linarith
    have S3 : ∑ j, N b j * q j ≤ 2 * Real.sin θ * Real.sin ψ * v b + Real.cos θ * ∑ j, Gm M b j * q j := by
      have h4 : 0 ≤ ∑ j, (N b j - Real.cos θ * Gm M b j) * (v j - q j) := Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (D2' j)) (sub_nonneg.2 (q1 j))
      have h5 : ∑ j, (N b j - Real.cos θ * Gm M b j) * (v j - q j) = (∑ j, N b j * v j - ∑ j, N b j * q j) - Real.cos θ * (∑ j, Gm M b j * v j - ∑ j, Gm M b j * q j) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h5, D1', G.eig, ← Aeq] at h4
      linarith
    obtain ⟨GW, hGW⟩ : ∃ GW, GW = ∑ j, Gm M b j * w j := ⟨_, rfl⟩
    obtain ⟨GQ, hGQ⟩ : ∃ GQ, GQ = ∑ j, Gm M b j * q j := ⟨_, rfl⟩
    rw [← hGW] at S2
    rw [← hGQ] at S3
    suffices key : lam θ ψ * v b + ε * (2 * Real.sin θ * Real.sin ψ * v b + Real.cos θ * GQ) < Real.cos θ * GW by
      rw [yB b hb, S1, D1']
      have := mul_le_mul_of_nonneg_left S3 ε0
      linarith
    -- one simple neighbour
    obtain ⟨a, ha⟩ := G.big_nbr hb
    obtain ⟨m, hm, len, g1, g2⟩ := yG b a hb ha
    have ha' : Gm M a b = 1 := by rw [G.symm]; exact ha
    have haB := G.big_simple hb ha
    have GW1 : gn θ ψ m * v b ≤ GW := by
      have h4 : Gm M b a * w a ≤ GW := by rw [hGW]; exact Finset.single_le_sum (f := fun j => Gm M b j * w j) (fun j _ => mul_nonneg (G.nn b j) (w0 j)) (Finset.mem_univ a)
      rw [ha, one_mul, (w1 a (Or.inr (G.simp_of haB ha'))).1] at h4
      exact g1.trans h4
    have GW2 := mul_le_mul_of_nonneg_left GW1 c0.le
    -- a leaf that is joined to `b`
    have leafb : ∀ j, ¬ Big M j → ¬ Simp M j → Gm M b j ≠ 0 → 2 ≤ Gm M b j ^ 2 ∧ ∀ l, l ≠ b → Gm M j l = 0 := fun j h3 h4 h5 => by
      obtain ⟨p, hp2, hp0, -⟩ := G.leaf h3 h4
      have h7 : b = p := by
        by_contra h; exact h5 (by rw [G.symm]; exact hp0 b h)
      rw [← h7] at hp2 hp0
      exact ⟨by rw [G.symm]; exact hp2, hp0⟩
    by_cases hlf : ∃ q', ¬ Big M q' ∧ ¬ Simp M q' ∧ Gm M b q' ≠ 0
    · obtain ⟨q', r1, r2, r3⟩ := hlf
      obtain ⟨r4, r5⟩ := leafb q' r1 r2 r3
      have E : 2 * Real.cos ψ * v q' = Gm M b q' * v b := by
        rw [← G.eig, G.symm b q']; exact Finset.sum_eq_single b (fun j _ hj => by rw [r5 j hj, zero_mul]) (fun h => absurd (Finset.mem_univ b) h)
      have GQ1 : GQ = Gm M b q' * v q' := by
        rw [hGQ, Finset.sum_eq_single q' (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ q') h), (w2 q' (by tauto)).2]
        by_cases h4 : Big M j ∨ Simp M j
        · rw [(w1 j h4).2, mul_zero]
        · by_cases h5 : Gm M b j = 0
          · rw [h5, zero_mul]
          · have h7 := (leafb j (fun h => h4 (Or.inl h)) (fun h => h4 (Or.inr h)) h5).1
            have h8 := D2 (M := M) b hj
            have h9 := G.D_lt b
            linarith
      have GQ2 : Real.cos θ * GQ = Real.cos θ * Gm M b q' ^ 2 / (2 * Real.cos ψ) * v b := by
        have : GQ = Gm M b q' ^ 2 / (2 * Real.cos ψ) * v b := by
          rw [GQ1, div_mul_eq_mul_div, eq_div_iff (by linarith)]; linear_combination Gm M b q' * E
        rw [this]; ring
      suffices fin2 : lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ + Real.cos θ * Gm M b q' ^ 2 / (2 * Real.cos ψ)) < Real.cos θ * gn θ ψ m by
        have := mul_lt_mul_of_pos_right fin2 pb
        rw [GQ2]
        linarith
      rcases G.val b q' with hg | hg | hg | hg
      · exact absurd hg.1 r3
      · rw [hg.1] at r4; norm_num at r4
      · -- label 4
        rw [hg.1]
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have m1 : m = 1 := by omega
          have haq : a ≠ q' := fun h' => by rw [← h', ha] at r4; norm_num at r4
          have only : ∀ j, Gm M b j ≠ 0 → j = a ∨ j = q' := fun j hj => by
            by_contra h'
            push Not at h'
            have a1 := D3 (M := M) b haq (Ne.symm h'.1) (Ne.symm h'.2)
            have a2 := G.one_le hj
            have a3 := G.D_lt b
            rw [ha, hg.1] at a1
            linarith only [a1, a3, pow_le_pow_left₀ zero_le_one a2 2]
          have all := G.conn {a, b, q'} ⟨a, by simp⟩ (by
            intro i hi j hj
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
            rcases hi with rfl | rfl | rfl
            · right; left; by_contra h'; exact hj (g2 m1 j h')
            · rcases only j hj with h' | h'
              · exact Or.inl h'
              · exact Or.inr (Or.inr h')
            · right; left; by_contra h'; exact hj (r5 j h'))
          have cardB : Fintype.card B ≤ 3 := by
            have a1 : Fintype.card B ≤ ({a, b, q'} : Finset B).card := by
              rw [← Finset.card_univ]; exact Finset.card_le_card fun x _ => by have := all x; simpa using this
            exact a1.trans Finset.card_le_three
          have a2 := Nat.mul_le_mul_right h cardB
          have a3 := k8' (by omega)
          have a4 : 2 * Real.cos ψ * v a = v b := by
            rw [← G.eig, Finset.sum_eq_single b (fun j _ hj => by rw [g2 m1 j hj, zero_mul]) (fun h => absurd (Finset.mem_univ b) h), ha', one_mul]
          have a5 : 2 * Real.cos ψ * v b = v a + Gm M b q' * v q' := by
            rw [← G.eig, Finset.sum_eq_add a q' haq (fun j _ hj => by
              have : Gm M b j = 0 := by by_contra h'; rcases only j h' with h' | h'; exacts [hj.1 h', hj.2 h']
              rw [this, zero_mul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ha, one_mul]
          have a6 : (2 * Real.cos ψ) ^ 2 * v b = 3 * v b := by
            linear_combination (2 * Real.cos ψ) * a5 + a4 + Gm M b q' * E + v b * hg.1
          have := mul_right_cancel₀ pb.ne' a6
          linarith
        exact z82 (by omega) m hm2 len
      · -- label 5
        obtain ⟨h10, h11⟩ := five b q' hg.1
        exact z10 h10 _ (sq_nonneg _) h11 m hm len
    · push Not at hlf
      have GQ0 : GQ = 0 := by
        rw [hGQ]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h4 : Big M j ∨ Simp M j
        · rw [(w1 j h4).2, mul_zero]
        · rw [hlf j (fun h => h4 (Or.inl h)) (fun h => h4 (Or.inr h)), zero_mul]
      rw [GQ0, mul_zero, add_zero]
      by_cases simp_b : ∀ j, Gm M b j = 0 ∨ Gm M b j = 1
      · -- all edges at `b` are simple: there are at least three arms at `b`
        obtain ⟨P, hP⟩ : ∃ P, P = lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ) := ⟨_, rfl⟩
        have P0 : 0 ≤ P := by rw [hP]; exact add_nonneg (lam_nonneg θ ψ) (mul_nonneg ε0 (mul_nonneg (mul_nonneg zero_le_two s0.le) S0.le))
        have t0 : ∀ j, Gm M b j = 1 → P / 3 * v b < Real.cos θ * w j := fun j h' => by
          obtain ⟨m', hm', len', g', -⟩ := yG b j hb h'
          have hj' : Gm M j b = 1 := by rw [G.symm]; exact h'
          rw [(w1 j (Or.inr (G.simp_of (G.big_simple hb h') hj'))).1]
          have c1 := mul_le_mul_of_nonneg_left g' c0.le
          have c2 := mul_lt_mul_of_pos_right (z6 m' hm' len') pb
          rw [← hP] at c2
          linarith
        have t1 : Dq M b * (P / 3 * v b) < Real.cos θ * GW := by
          unfold Dq
          rw [hGW, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
          · rcases simp_b j with h' | h'
            · rw [h']; simp
            · rw [h', one_pow, one_mul, one_mul]; exact (t0 j h').le
          · rw [ha, one_pow, one_mul, one_mul]; exact t0 a ha
        have t2 := mul_le_mul_of_nonneg_right hb (mul_nonneg (div_nonneg P0 zero_le_three) pb.le)
        have t3 : P * v b < Real.cos θ * GW := by linarith
        rw [hP] at t3
        linarith
      · -- an edge at `b` with a label `≥ 4` goes to a big node, and then `h ≥ 8`
        have h8 : 8 ≤ h := by
          by_contra hlt
          have κ2 := k6 (by omega)
          have kp : 0 < 2 * Real.cos ψ := by linarith
          refine simp_b fun j => ?_
          by_contra h'
          push Not at h'
          have a1 := (G.cases h'.1).resolve_left h'.2
          have hj : Big M j := by
            by_contra hj
            by_cases hs : Simp M j
            · have := hs b; rw [G.symm] at this; tauto
            · exact h'.1 (hlf j hj hs)
          have c1 := G.cap1 b j
          have c2 := G.cap1 j b
          rw [G.symm j b] at c2
          unfold Big at hb hj
          rw [κ2] at c1 c2
          have pj := G.pos j
          have g0 := G.one_le h'.1
          have b1 : 0 ≤ (Dq M b - 3) * v b := mul_nonneg (by linarith) pb.le
          have b2 : 0 ≤ (Dq M j - 3) * v j := mul_nonneg (by linarith) pj.le
          have b3 : 2 * Real.cos ψ * Gm M b j * (v b + v j) ≤ Gm M b j ^ 2 * (v b + v j) := by linarith
          have b4 := le_of_mul_le_mul_right b3 (by linarith)
          have b5 : 2 * Real.cos ψ ≤ Gm M b j := by
            refine le_of_mul_le_mul_right ?_ (show 0 < Gm M b j by linarith)
            linarith
          have b6 := G.sq_lt b j
          have b7 := pow_le_pow_left₀ kp.le b5 2
          linarith
        have a2 := mul_lt_mul_of_pos_right (z8 h8 m hm len) pb
        linarith
  refine ⟨y, b₀, y0, fun i => ?_, big_row b₀ hb₀⟩
  by_cases hB : Big M i
  · exact (big_row i hB).le
  by_cases hS : Simp M i
  · exact simple_row i hB hS
  · exact leaf_row i hB hS

end BigCase

/-! ## The matrix `N(W)` has the facts of the test vector -/

section Rows
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)

include hM hN in
theorem N_data (i : B) : ∃ s X b, bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 ∧ CarrierAt cs χ ω (s + 1) i X b ∧ ∀ j, N i j = ent cs χ ω (s + 1) X b i j := by
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  obtain ⟨X, b, C, hX⟩ := hN i (s + 1) h3 (by omega)
  exact ⟨s, X, b, h1, h2, h3, C, hX⟩

include hω hM in
theorem ang_range : 0 < Real.sin (ang χ) ∧ 0 < Real.cos (ang χ) := by
  have h2 := ord_two cs χ hω hM
  have ha := ang_pos χ
  have hL := ang_mul χ
  have h2' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have h4 : 4 * ang χ ≤ Real.pi := by
    rw [← hL]; exact mul_le_mul_of_nonneg_right (by linarith) ha.le
  exact ⟨Real.sin_pos_of_pos_of_lt_pi ha (by linarith), Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

include hω hM hN hv he in
theorem N_perron (i : B) : (2 * Real.cos (ang χ) * Real.cos (Real.pi / χ.order) + 2 * Real.sin (ang χ) * Real.sin (Real.pi / χ.order)) * v i ≤ ∑ j, N i j * v j := by
  obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
  have e : ∑ j, N i j * v j = ∑ j, ent cs χ ω (s + 1) X b i j * v j := Finset.sum_congr rfl fun j _ => by rw [hX j]
  rw [e, row_perron hω hM hv he C hi hs hs']
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun x hx => ?_)
  have hT := C.times hω hM hi hs hs' x hx
  have h1 := (sin_ta (χ := χ) hT.1 hT.2).1
  exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (ang_range (χ := χ) hω hM).1.le (C.pos x hx).le) h1.le) (hv x.2).le) (sub_nonneg.2 (Real.cos_le_one _))

include hω hM hN hv he in
theorem N_dom (hev : χ.order % 2 = 0) (i : B) (hdom : ∀ j, F13.OddJoined M i j → v j ≤ v i) :
    ∑ j, N i j * v j = (2 * Real.cos (ang χ) * Real.cos (Real.pi / χ.order) + 2 * Real.sin (ang χ) * Real.sin (Real.pi / χ.order)) * v i ∧ ∀ j, Real.cos (ang χ) * Gm M i j ≤ N i j := by
  obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
  have hD := dom_times hω hM hv he C hi hs hs' fun j hj => hdom j (orbit_odd (cs := cs) hj)
  have h2 := ord_two cs χ hω hM
  obtain ⟨n, hn⟩ : ∃ n, χ.order = 2 * n := ⟨χ.order / 2, by omega⟩
  have hn' : (χ.order : ℝ) = 2 * n := by rw [hn]; push_cast; ring
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL := ang_mul χ
  have cast : ∀ x ∈ X, (s : ℝ) + 1 - x.1 = n := fun x hx => by
    have h3 := hD x hx
    have h4 : x.1 + n = s + 1 := by omega
    have h5 : (x.1 : ℝ) + n = s + 1 := by exact_mod_cast h4
    linarith
  have ht : ∀ x ∈ X, ta χ (s + 1) x = Real.pi / 2 := fun x hx => by
    have h3 := cast x hx
    unfold ta
    push_cast
    rw [show (s : ℝ) + 1 + 1 - x.1 = n + 1 by linarith]
    rw [hn'] at hL; linarith
  constructor
  · have e : ∑ j, N i j * v j = ∑ j, ent cs χ ω (s + 1) X b i j * v j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    rw [e, row_perron hω hM hv he C hi hs hs', add_eq_left]
    refine Finset.sum_eq_zero fun x hx => ?_
    have h4 : (n : ℝ) * (Real.pi / χ.order) = Real.pi / 2 := by rw [hn']; field_simp
    rw [ht x hx, cast x hx, h4, sub_self, Real.cos_zero, sub_self, mul_zero]
  · intro j
    rw [hX j]
    exact (ent_low hω hM C hi hs hs' (ang_range (χ := χ) hω hM).2 j).2 ht

variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω hM hN hv he hs1 hs2 in
/-- all facts together -/
theorem mkNf (h0 : ∀ i j, 0 ≤ N i j) : Nf M χ.order (ang χ) (Real.pi / χ.order) v st N where
  low i j := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    rw [hX j]; exact (ent_low hω hM C hi hs hs' (ang_range (χ := χ) hω hM).2 j).1
  per := N_perron hω hM hN hv he
  dom hev i hd := N_dom hω hM hN hv he hev i hd
  arm e m A k h1 hk hkh y := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN (e k)
    have E : ∑ j, N (e k) j * y j = ∑ j, ent cs χ ω (s + 1) X b (e k) j * y j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    rw [E]; exact A.row hω hM hs1 hs2 h1 hk hkh C hi hs hs' y
  nn := h0
  star := Gm_star hω hs1 hs2
  stst := st_st hω hs1 hs2
  vst := v_star hω hs1 hs2 he (ord_pos cs χ)
  cnj i := by
    obtain ⟨q, hq⟩ : ∃ q, bit χ i = (q + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
    refine orbit_odd (cs := cs) ⟨(xw cs χ q)⁻¹ * xw cs χ (q + χ.order), Or.inr ?_⟩
    have h1 : ϱ (xw cs χ (q + χ.order)) (simpleRoot i) = -ϱ (xw cs χ q) (simpleRoot (st i)) := rt_star cs χ hω hs1 hs2 i q hq
    rw [F16.Glue.geometricRepresentation_mul_apply, h1, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply]
  par i hi := by have := hs1 i; rw [hi] at this; omega

/-- twice the number of the reflections is `n h` -/
theorem refl_count (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) : 2 * Nat.card {t : W // cs.IsReflection t} = Fintype.card B * χ.order := by
  have h1 := F26.coxnum cs ((F26.Glue.isIrreducible_iff_F16 M).2 hM) ⟨χ.colour, χ.comm⟩
  have h2 := F26.Opt.ncard_roots cs
  have h3 := F26.Opt.length_longest_eq_ncard cs
  have h4 := (F9.Glue.longest_univ_spec cs).2.1
  have h5 : cs.length (F26.longest cs Set.univ) = cs.length (F9.longest cs Set.univ) := rfl
  have h6 : (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs).order = χ.order := rfl
  rw [h6] at h1
  omega

/-- **the spectral radius**: for each finite irreducible Coxeter group of rank `≥ 3` with more than `10` reflections the spectral radius of `N(W)` is greater than `2` -/
theorem rho_gt_two (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) (hc : 3 ≤ Fintype.card B) (h10 : 10 < Nat.card {t : W // cs.IsReflection t}) (hN : IsFanMatrix cs χ ω N)
    (h0 : ∀ i j, 0 ≤ N i j) (hE : ∀ i j, i ≠ j → M i j ≠ 2 → 0 < N i j) : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
  have h2 := ord_two cs χ hω hM
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have G := mkDg cs hM hc h2 hv he
  have F := mkNf hω hM hN hv he hs1 hs2 h0
  have hθ := ang_mul χ
  have hψ : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by
    have : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
    field_simp
  have h20 : 20 < Fintype.card B * χ.order := by have := refl_count cs χ hM; omega
  obtain ⟨y, b, y0, hy, hb⟩ : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
    by_cases hB : ∃ b, Big M b
    · exact big_case G F h2 hθ hψ hB h20
    · exact path_case G F h2 hθ hψ (fun b hb => hB ⟨b, hb⟩) h20
  refine rho_gt h0 hM.2 (fun i j h => ?_) y0 hy hb
  obtain ⟨h3, h4⟩ := (SimpleGraph.fromRel_adj _ i j).1 h
  exact hE i j h3 (h4.elim id fun h5 => by rwa [M.symmetric i j])

end Rows

/-- Source: Theorem 4.1 of the paper on the geometry (fans that are not normal fans), and part (a) of
Theorem 5.1, which is part of Main Theorem A.

Hand proof: The matrix N has the rows that come from the relations l_x^- - l_x^+ = sum of b_y l_y,
b_y > 0, between the lifts before and after a place x and the lifts of the neighbours. So N >= 0,
N_ij > 0 on the edges of the diagram, and N does not depend on the colouring. Let rho be its
spectral radius. (i) rho > 2 excludes convexity. Let F be a convex cone-linear function that is
invariant under W and under the multiplication by zeta. Its values F_i on the weights are >= 0 and
satisfy sum_j N_ij F_j <= 2 F_i for each i. As N >= 0 has positive entries on the edges of a
connected diagram and rho > 2, all F_i are zero, so F = 0. From this for the average of a convex
cone-linear f it follows that f is linear. So there is no strictly convex f, and the fan is neither
the normal fan nor the face fan of a polytope, because each of these gives a strictly convex f. (ii)
rho > 2 for rank n >= 3 and more than 10 reflections. Twice the number of reflections is n h, so n h
> 20. It is enough to find y >= 0, y not 0, with N y >= 2 y and one strict row, because N is
irreducible and N y >= c y gives rho >= c. Let v be the positive eigenvector of Gamma for 2
cos(pi/h), theta = pi/(h+2), psi = pi/h. Two bounds hold: N v >= (2 - lambda) v with lambda = 2 - 2
cos(psi - theta), and N_ij >= Gamma_ij/(2 cos theta). If no node has sum_j Gamma_ij^2 >= 3, the
diagram is a path with n = h - 1 nodes, and y is the maximum of the two orientations of an explicit
sequence p_k = (h/2) sin(k theta) + k sin(theta) cos((k+1) theta), for which all rows are strict.
Otherwise take y = v at the nodes with sum_j Gamma_ij^2 >= 3, y = (1-eps) v at the leaves that are
joined to them by a multiple edge, and an explicit sequence of the same kind along the arms. For h =
6 the gains of the three arms at the node together are larger than the loss; for h >= 8 one arm is
enough. The loss is lambda and the terms with eps of the lowered leaves. This is checked by
estimates for h = 6, h >= 8 and h >= 10, not by a list of groups.

Fidelity: Only m = 1 is covered; the printed Theorem 4.1 also has a case with m >= 2, which is not
here. The condition is rank at least 3 and more than 10 reflections, as printed for m = 1. For
Theorem 5.1 only part (a) is given. -/
theorem unitProof_FANRAD : UNIT_FANRAD := by
  intro B W _ _ M _ _ cs hM hc h10 χ ω hω
  obtain ⟨-, h1, h2⟩ := unitProof_FANRHO B W M cs hM χ ω hω
  refine ⟨h1, fun N hN => ?_⟩
  obtain ⟨-, h3, h4, h5⟩ := h2 N hN
  have h6 := rho_gt_two hω hM hc h10 hN h3 h4
  exact ⟨h6, h5 h6⟩

/-- the data of the statement exist for every finite irreducible Coxeter group; so `Fan(W)` of a group of rank `≥ 3` with more than `10` reflections is not polytopal -/
theorem not_polytopal (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (h10 : 10 < Nat.card {t : W // cs.IsReflection t}) :
    ∃ (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))), IsFundamentalWeights M ω ∧ IsDecoration cs χ k ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P := by
  obtain ⟨χ, ω, k, N, hω, hk, hN⟩ := data_exist B W M cs hM
  obtain ⟨-, -, -, h1, h2⟩ := ((unitProof_FANRAD B W M cs hM hc h10 χ ω hω).2 N hN).imp id fun h => h k hk
  exact ⟨χ, ω, k, hω, hk, h1, h2⟩

end FANRAD
