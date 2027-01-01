/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanchar
public import Library.Base079.Kit
public import Library.Base076.OneSheet
public import Library.Base080.Opt77

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSK

open F1 F16 F74
open HXT41 (levIdx)
open FANCHAR (Lists IsWindow Eab cutSeq IsUp IsDn)

/-- The matrix `(G_ab ([E_ab]_x + k [E_ab - 1]_x))`, where `[j]_x = S_{j-1}(x)` with the rescaled Chebyshev polynomials of the second kind, so
`[j]_{2 cos θ} = sin(jθ)/sin θ`. -/
noncomputable def brK {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (k x : ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => ((Polynomial.Chebyshev.S ℝ (Eab χ a a' i j - 1)).eval x + k * (Polynomial.Chebyshev.S ℝ (Eab χ a a' i j - 2)).eval x) * G i j

/-- `ω` is the end of the interval for the parameter `k`: `0 < ω < π/h` and `sin((h+1)ω) + k sin(hω) = 0`. -/
def IsEnd (h : ℕ) (k ω : ℝ) : Prop := 0 < ω ∧ ω < Real.pi / h ∧ Real.sin ((h + 1) * ω) + k * Real.sin (h * ω) = 0

/-- For every finite irreducible Coxeter system and every colouring, with `h` the order of the Coxeter element:
(1) for all lists `a`, `a'` of two clusters and their window matrix `G`, with the operators up `U` and down `D` on the space of the cut vectors modulo the
shift, for all real `k` and `x`: `det(G_ab ([E_ab]_x + k [E_ab - 1]_x)) = det(G_ab) det((x + k) - (U + D) - k U D)`;
(2) for each `k ≥ 0` there is exactly one `ω` with `0 < ω < π/h` and `sin((h+1)ω) + k sin(hω) = 0`, and it is at least `π/(h+1)`;
(3) for all pairs of (1), each `k ≥ 0` with its `ω`, and every real `x > 2 cos ω`, the determinant of `(G_ab ([E_ab]_x + k [E_ab - 1]_x))` is not 0 and has
the sign of `det(G_ab)`; the bound in (3) is the best possible for every `k ≥ 0`. -/
def UNIT_FUSSK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D → ∀ k x : ℝ,
        (brK χ a a' G k x).det = G.det * LinearMap.det ((x + k) • (1 : Module.End ℝ (cutSeq χ a a' G)) - (U + D) - k • (U * D))) ∧
    (∀ k : ℝ, 0 ≤ k → (∃! ω, IsEnd χ.order k ω) ∧ ∀ ω, IsEnd χ.order k ω → Real.pi / ((χ.order : ℝ) + 1) ≤ ω) ∧
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ k ω x : ℝ, 0 ≤ k → IsEnd χ.order k ω → 2 * Real.cos ω < x →
        (brK χ a a' G k x).det ≠ 0 ∧ SignType.sign (brK χ a a' G k x).det = SignType.sign G.det) ∧
    ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
      (∀ k x : ℝ, brK χ a a' G k x = -((Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval x + k * (Polynomial.Chebyshev.S ℝ ((χ.order : ℤ) - 1)).eval x) • (1 : Matrix B B ℝ)) ∧
      ∀ k ω : ℝ, 0 ≤ k → IsEnd χ.order k ω → (brK χ a a' G k (2 * Real.cos ω)).det = 0

end FUSSK

/-! matrix layer: the determinant identity with the extra parameter `k` -/

namespace FUSSK

open Matrix FANGAL

section Id
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable {A B : Matrix κ κ ℝ} {a b : Matrix κ ι ℝ} {c d : Matrix ι κ ℝ} {g e : Matrix ι ι ℝ}

theorem det_core2 (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hA : IsNilpotent A) (hB : IsNilpotent B)
    {w : ℝ} (hw : w ≠ 0) (k : ℝ) :
    ((1 + k * w) • T A a c g w⁻¹ - (w * (w + k)) • T A a c g w).det =
      (1 - w ^ 2) ^ Fintype.card ι * ((1 + w * (w + k)) • (1 : Matrix κ κ ℝ) - w • (A + B) - (k * w) • (B * A)).det * (T A a c g w⁻¹).det := by
  obtain ⟨-, h1, -, -, -⟩ := blocks hQ
  have k1 : T A a c g w⁻¹ * T B b d e w = 1 := by
    rw [T_mul_T hQ hA hB, inv_mul_cancel₀ hw]; simp
  have k1' := _root_.mul_eq_one_comm.mp k1
  have k2 := T_mul_T hQ hA hB w w
  set R := (1 - w • A)⁻¹ with hRd
  set S := (1 - w • B)⁻¹ with hSd
  set l := w * (w + k) with hl
  have k3 : (1 + k * w) • T A a c g w⁻¹ - l • T A a c g w =
      ((1 - w ^ 2) • (1 + l • (c * (R * S) * b))) * T A a c g w⁻¹ := by
    have : (1 - w ^ 2) • (1 + l • (c * (R * S) * b)) = (1 + k * w) • (1 : Matrix ι ι ℝ) - l • (T A a c g w * T B b d e w) := by
      have q : c * ((1 - w * w) • (R * S)) * b = (1 - w * w) • (c * (R * S) * b) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [k2, q, hl]
      generalize c * (R * S) * b = X
      module
    rw [this, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, k1', Matrix.mul_one]
  have hR : (1 - w • A) * R = 1 := Matrix.mul_nonsing_inv _ (by rw [det_one_sub_smul hA]; exact isUnit_one)
  have hS : (1 - w • B) * S = 1 := Matrix.mul_nonsing_inv _ (by rw [det_one_sub_smul hB]; exact isUnit_one)
  have k4 : (1 + l • (c * (R * S) * b)).det = ((1 + l) • (1 : Matrix κ κ ℝ) - w • (A + B) - (k * w) • (B * A)).det := by
    have e1 : (1 + l • (c * (R * S) * b)).det = (1 + (l • (S * b * c)) * R).det := by
      have : l • (c * (R * S) * b) = (c * R) * (l • (S * b)) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
      rw [this, Matrix.det_one_add_mul_comm]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    have e2 : (1 - w • B) * (1 + (l • (S * b * c)) * R) * (1 - w • A) = (1 + l) • (1 : Matrix κ κ ℝ) - w • (A + B) - (k * w) • (B * A) := by
      have hR2 : R * (1 - w • A) = 1 := _root_.mul_eq_one_comm.mp hR
      have : (1 - w • B) * (1 + (l • (S * b * c)) * R) * (1 - w • A) =
          (1 - w • B) * (1 - w • A) + l • (((1 - w • B) * S) * (b * c) * (R * (1 - w • A))) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [this, hS, hR2, Matrix.one_mul, Matrix.mul_one]
      have hbc : b * c = 1 - B * A := by rw [← h1]; abel
      rw [hbc]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      generalize B * A = X
      rw [hl]
      module
    have e3 := congrArg Matrix.det e2
    rw [Matrix.det_mul, Matrix.det_mul, det_one_sub_smul hA, det_one_sub_smul hB, one_mul, mul_one] at e3
    rw [e1, e3]
  rw [k3, Matrix.det_mul, Matrix.det_smul, k4]

/-- the matrix `G o ([E]_x + k [E - 1]_x)` -/
noncomputable def gm2 (G : Matrix ι ι ℝ) (E : ι → ι → ℤ) (k x : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ((Polynomial.Chebyshev.S ℝ (E i j - 1)).eval x + k * (Polynomial.Chebyshev.S ℝ (E i j - 2)).eval x) * G i j

/-- **The determinant identity with two parameters**, matrix form. -/
theorem gallery2 (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (G : Matrix ι ι ℝ) (E : ι → ι → ℤ)
    (hG : ∀ w : ℝ, w ≠ 0 → ∀ i j, T A a c g w i j = G i j * w ^ (E i j - 1)) (k x : ℝ) :
    (gm2 G E k x).det = G.det * (A + B + k • (B * A)).charpoly.eval (x + k) := by
  have hG1 : T A a c g 1 = G := by ext i j; simp [hG 1 one_ne_zero i j]
  have main : ∀ w : ℝ, 0 < w → w < 1 → (gm2 G E k (w + w⁻¹)).det = G.det * (A + B + k • (B * A)).charpoly.eval (w + w⁻¹ + k) := by
    intro w h0 h1
    have hw : w ≠ 0 := h0.ne'
    have hz : (1 - w ^ 2) ≠ 0 := by nlinarith
    have m1 : (1 + k * w) • T A a c g w⁻¹ - (w * (w + k)) • T A a c g w = (1 - w ^ 2) • gm2 G E k (w + w⁻¹) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, hG _ (inv_ne_zero hw), hG _ hw, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      simp only [gm2, Matrix.of_apply]
      have s := S_eval hw (E i j)
      have s' := S_eval hw (E i j - 1)
      rw [show E i j - 1 - 1 = E i j - 2 by ring] at s'
      have q1 : (w⁻¹) ^ (E i j - 1) = w ^ (-(E i j - 1)) := by rw [_root_.inv_zpow, ← _root_.zpow_neg]
      have q2 : w ^ (E i j) = w * w ^ (E i j - 1) := by rw [← zpow_one_add₀ hw]; congr 1; ring
      have q4 : w * w ^ (-(E i j)) = w ^ (-(E i j - 1)) := by rw [← zpow_one_add₀ hw]; congr 1; ring
      have q3 : (1 - w ^ 2) = -(w * (w - w⁻¹)) := by field_simp; ring
      rw [q1, q3]
      rw [q2] at s
      linear_combination (w * G i j) * s + (w * k * G i j) * s' - G i j * q4
    have m2 := det_core2 hQ hA hB hw k
    rw [m1, Matrix.det_smul, det_T hQ hA hB (inv_ne_zero hw)] at m2
    have m3 := det_T hQ hA hB one_ne_zero
    rw [hG1] at m3
    have m4 : ((1 + w * (w + k)) • (1 : Matrix κ κ ℝ) - w • (A + B) - (k * w) • (B * A)).det = w ^ Fintype.card κ * (A + B + k • (B * A)).charpoly.eval (w + w⁻¹ + k) := by
      rw [Matrix.eval_charpoly, ← Matrix.det_smul]
      congr 1
      rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
      have : 1 + w * (w + k) = w * (w + w⁻¹ + k) := by field_simp; ring
      rw [this]
      module
    rw [m4] at m2
    have m5 := mul_left_cancel₀ (pow_ne_zero _ hz) (m2.trans (mul_assoc _ _ _))
    rw [m5, m3]
    have : w ^ Fintype.card κ * (-w⁻¹) ^ Fintype.card κ = (-1) ^ Fintype.card κ := by
      rw [← mul_pow]; congr 1; field_simp
    calc _ = (w ^ Fintype.card κ * (-w⁻¹) ^ Fintype.card κ) * (fromBlocks A a c g).det * (A + B + k • (B * A)).charpoly.eval (w + w⁻¹ + k) := by ring
      _ = _ := by rw [this]
  let P : Polynomial ℝ := (Matrix.of fun i j => (Polynomial.Chebyshev.S ℝ (E i j - 1) + Polynomial.C k * Polynomial.Chebyshev.S ℝ (E i j - 2)) * Polynomial.C (G i j) : Matrix ι ι (Polynomial ℝ)).det
  let Q : Polynomial ℝ := Polynomial.C G.det * (A + B + k • (B * A)).charpoly.comp (Polynomial.X + Polynomial.C k)
  have hP : ∀ y, P.eval y = (gm2 G E k y).det := by
    intro y
    change Polynomial.evalRingHom y (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [gm2]
  have hQe : ∀ y, Q.eval y = G.det * (A + B + k • (B * A)).charpoly.eval (y + k) := by
    intro y; simp [Q, Polynomial.eval_comp]
  have hinf : Set.Infinite {y : ℝ | P.eval y = Q.eval y} := by
    have hinj : Set.InjOn (fun w : ℝ => w + w⁻¹) (Set.Ioo 0 1) := by
      intro u hu v hv huv
      have hu0 : u ≠ 0 := hu.1.ne'
      have hv0 : v ≠ 0 := hv.1.ne'
      have h2 : (u - v) * (u * v - 1) = 0 := by
        have : u + u⁻¹ = v + v⁻¹ := huv
        field_simp at this
        linarith
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · nlinarith [hu.1, hu.2, hv.1, hv.2, mul_pos hu.1 hv.1]
    refine ((Set.Ioo_infinite (zero_lt_one' ℝ)).image hinj).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_ofPred_eq, hP, hQe]
    exact main w hw.1 hw.2
  have := Polynomial.eq_of_infinite_eval_eq _ _ hinf
  rw [← hP, this, hQe]

end Id

/-- a monic real polynomial without a zero above `a` is positive above `a` -/
theorem monic_pos {p : Polynomial ℝ} (hp : p.Monic) {a : ℝ} (h : ∀ y, a < y → p.eval y ≠ 0) {y : ℝ} (hy : a < y) : 0 < p.eval y := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
  · rw [hp.natDegree_eq_zero.mp h0]; simp
  · have ht := p.tendsto_atTop_of_leadingCoeff_nonneg (Polynomial.natDegree_pos_iff_degree_pos.mp h0) (by rw [hp.leadingCoeff]; exact zero_le_one)
    obtain ⟨z, hz1, hz2⟩ := ((ht.eventually_gt_atTop 0).and (Filter.eventually_gt_atTop y)).exists
    by_contra hn
    have hn' : p.eval y ≤ 0 := not_lt.1 hn
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hz2.le (p.continuous.continuousOn (s := Set.Icc y z)) (show (0 : ℝ) ∈ Set.Icc (p.eval y) (p.eval z) from ⟨hn', hz1.le⟩)
    exact h u (lt_of_lt_of_le hy hu.1) hu0

end FUSSK

/-! gallery layer: the cone of the admissible roots with two costs -/

namespace FUSSK

open Finset SGAL SGAL.Gal

section Cone
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}
variable {C D : ℤ → Finset V} {f f1 f2 : ℤ → ℤ → V → ℝ} {m0 δ Δ k m K : ℝ}

/-- change of the cost -/
theorem conv (hK : 0 ≤ K) (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K * f t s a) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f x w) : G.TG C D f1 x (K * w) := by
  induction hx with
  | zero => rw [mul_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 => rw [mul_add]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hK)
  | sgl t s r l hl h1 h2 hr ha =>
    refine TG.mono _ _ _ (TG.sgl t s r l hl h1 h2 hr ha) ?_
    have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
    linarith

/-- `1 + k A` moves the cone with the first cost to the cone with the second cost -/
theorem stepA (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hk : 0 ≤ k) (hm : 0 ≤ m) (sl : ∀ t, G.Slack t (f2 t))
    (hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f2 t s a + k * f2 (t - 1) s a ≤ m * f1 t s a) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f1 x w) : G.TG C D f2 (x + k • G.opA C x) (m * w) := by
  induction hx with
  | zero => rw [map_zero, smul_zero, add_zero, mul_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 =>
    rw [mul_add, map_add, smul_add, add_add_add_comm]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih (mul_le_mul_of_nonneg_left h hm)
  | sgl t s r l hl h1 h2 hr ha =>
    have hA : G.TG C D f2 (G.opA C (Pi.single t (l • r))) (l * f2 (t - 1) s r) := by
      rw [opA_single, map_smul]
      rcases step_back hcov hC hD (sl (t - 1)) (hi0 (t - 1)) (s := s) (r := r) (by omega) (by omega) hr
        (by rwa [sub_add_cancel]) with ⟨rfl, h0⟩ | ⟨h3, hp⟩
      · rw [h0, smul_zero, Pi.single_zero, hi0 _ _ hr, mul_zero]; exact TG.zero
      · exact hp.toTG hl
    refine TG.mono _ _ _ (TG.add _ _ _ _ (TG.sgl t s r l hl h1 h2 hr ha) (hA.smul hk)) ?_
    have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
    linarith

/-- `1 + k B` moves the cone with the second cost to the cone with the first cost -/
theorem stepB (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hk : 0 ≤ k) (sl : ∀ t, G.Slack t (f1 t))
    (lo0 : ∀ t a, a ∈ G.Fr t → f1 (t + 1) t a = 0)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a + k * f1 (t + 1) s a ≤ f2 t s a) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f2 x w) : G.TG C D f1 (x + k • G.opB D x) w := by
  induction hx with
  | zero => rw [map_zero, smul_zero, add_zero]; exact TG.zero
  | add x y w w' _ _ h1 h2 =>
    rw [map_add, smul_add, add_add_add_comm]; exact TG.add _ _ _ _ h1 h2
  | mono x w w' _ h ih => exact TG.mono _ _ _ ih h
  | sgl t s r l hl h1 h2 hr ha =>
    have hB : G.TG C D f1 (G.opB D (Pi.single t (l • r))) (l * f1 (t + 1) s r) := by
      rw [opB_single, map_smul]
      rcases step_forw hcov hC hD (sl (t + 1)) (lo0 t) h1 h2 hr ha with ⟨rfl, h0⟩ | ⟨h3, hp⟩
      · rw [h0, smul_zero, Pi.single_zero, lo0 _ _ hr, mul_zero]; exact TG.zero
      · exact hp.toTG hl
    refine TG.mono _ _ _ (TG.add _ _ _ _ (TG.sgl t s r l hl h1 h2 hr ha) (hB.smul hk)) ?_
    have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
    linarith

/-- the functionals are bounded by the cost -/
theorem bnd (hδ : 0 < δ) (lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f t s a)
    {ψ : V →ₗ[ℝ] ℝ} {K : ℝ} (hK : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ K) (hK0 : 0 ≤ K)
    {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) (t : ℤ) : |ψ (x t)| ≤ K / δ * w := by
  induction hx with
  | zero => simp
  | add x y w w' _ _ h1 h2 =>
    rw [Pi.add_apply, map_add, mul_add]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  | mono x w w' _ h ih => exact ih.trans (mul_le_mul_of_nonneg_left h (div_nonneg hK0 hδ.le))
  | sgl t' s r k hk h1 h2 hr ha =>
    have hf := lo t' s r hr h1 h2
    by_cases h : t = t'
    · subst h
      rw [Pi.single_eq_same, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hk]
      calc k * |ψ r| ≤ k * K := mul_le_mul_of_nonneg_left (hK s r hr) hk
        _ = K / δ * (k * δ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hk) (div_nonneg hK0 hδ.le)
    · rw [Pi.single_eq_of_ne h, map_zero, abs_zero]
      exact mul_nonneg (div_nonneg hK0 hδ.le) (mul_nonneg hk (hδ.le.trans hf))

/-- the operator `(1 + k B)(1 + k A)` -/
noncomputable def opN (G : Gal V) (C D : ℤ → Finset V) (k : ℝ) : Module.End ℝ (ℤ → V) where
  toFun x := (x + k • G.opA C x) + k • G.opB D (x + k • G.opA C x)
  map_add' x y := by simp only [map_add, smul_add]; abel
  map_smul' r x := by simp only [map_add, map_smul, RingHom.id_apply]; module

theorem opN_apply (x : ℤ → V) : opN G C D k x = (x + k • G.opA C x) + k • G.opB D (x + k • G.opA C x) := rfl

theorem opN_pow (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (sl1 : ∀ t, G.Slack t (f1 t)) (sl2 : ∀ t, G.Slack t (f2 t))
    (hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0) (lo0 : ∀ t a, a ∈ G.Fr t → f1 (t + 1) t a = 0)
    (e1 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f2 t s a + k * f2 (t - 1) s a ≤ m * f1 t s a)
    (e2 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a + k * f1 (t + 1) s a ≤ f2 t s a) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f1 x w) (r : ℕ) : G.TG C D f1 ((opN G C D k ^ r) x) (m ^ r * w) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, opN_apply, pow_succ', mul_assoc]
    exact stepB hcov hC hD hk sl1 lo0 e2 (stepA hcov hC hD hk hm sl2 hi0 e1 ih)

theorem opN_local : ∀ (r : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - r ≤ u → u ≤ t + r → x u = y u) →
    (opN G C D k ^ r) x t = (opN G C D k ^ r) y t := by
  intro r
  induction r with
  | zero => intro t x y h; simpa using h t (by simp) (by simp)
  | succ r ih =>
    intro t x y h
    push_cast at h
    have h0 := ih t x y (fun u h1 h2 => h u (by omega) (by omega))
    have h1 := ih (t + 1) x y (fun u h1 h2 => h u (by omega) (by omega))
    have h2 := ih (t - 1) x y (fun u h1 h2 => h u (by omega) (by omega))
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, opN_apply, opN_apply]
    simp only [Pi.add_apply, Pi.smul_apply, opB_apply, opA_apply, sub_add_cancel, h0, h1, h2]

end Cone

end FUSSK

/-! growth layer: the operator `(1 + k Up)(1 + k Dn)` on the cut spaces -/

namespace FUSSK

open Module SGAL FANCHAR

section Grow
variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V} [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {T : Deck G} {lev : V → ℤ} {a b : ι → V} {Gm : Matrix ι ι ℝ} (hP : Gal.Pair T lev a b Gm)
variable {H : Type} [AddCommGroup H] [Module ℝ H] {bA bB : Basis (ι × ℤ) ℝ H} {sh : H →ₗ[ℝ] H}
variable (hd : Dat bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh)
variable (ρ : H →ₗ[ℝ] V) (hρA : ∀ i m, ρ (bA (i, m)) = T.f m (a i)) (hρB : ∀ j m, ρ (bB (j, m)) = T.f m (b j))

local notation "CC" => CL T (Finset.univ.image a) lev
local notation "DD" => CL T (Finset.univ.image b) lev
local notation "τA" => tm (fun i => lev (a i)) ((G.h : ℤ) + 2)
local notation "τB" => tm (fun j => lev (b j)) ((G.h : ℤ) + 2)
local notation "VVV" => VV bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh

/-- the operator `(1 + k Up)(1 + k Dn)` -/
noncomputable def PP (k : ℝ) : VVV →ₗ[ℝ] VVV := (LinearMap.id + k • Up hd) ∘ₗ (LinearMap.id + k • Dn hd)

include hP hρA hρB in
theorem rs_PP (k : ℝ) (r : ℕ) (w : VVV) : rs ρ (((PP hd k : Module.End ℝ VVV) ^ r) w) = (opN G CC DD k ^ r) (rs ρ w) := by
  have add : ∀ (u v : VVV) (l : ℝ), rs ρ (u + l • v) = rs ρ u + l • rs ρ v := fun u v l => by funext s; simp [rs]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih, opN_apply]
    set v := ((PP hd k : Module.End ℝ VVV) ^ r) w
    change rs ρ ((v + k • Dn hd v) + k • Up hd (v + k • Dn hd v)) = _
    rw [add, rs_up hP hd ρ hρB, add, rs_dn hP hd ρ hρA]

variable {f0 f1 f2 : ℤ → ℤ → V → ℝ} {m0 δ0 Δ0 δ m k K0 : ℝ}

/-- the data of the two costs -/
structure Two (G : Gal V) (f0 f1 f2 : ℤ → ℤ → V → ℝ) (k m δ K0 : ℝ) : Prop where
  hk : 0 ≤ k
  hm : 0 ≤ m
  hδ : 0 < δ
  hK : 0 ≤ K0
  sl1 : ∀ t, G.Slack t (f1 t)
  sl2 : ∀ t, G.Slack t (f2 t)
  hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0
  lo0 : ∀ t a, a ∈ G.Fr t → f1 (t + 1) t a = 0
  e1 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f2 t s a + k * f2 (t - 1) s a ≤ m * f1 t s a
  e2 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a + k * f1 (t + 1) s a ≤ f2 t s a
  lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f1 t s a
  cmp : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K0 * f0 t s a

include hP in
/-- a sequence of seeds grows at most like `r m^r` -/
theorem seed_bound2 (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (h2 : Two G f0 f1 f2 k m δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (x : ℤ → V)
    (hx : ∀ s, x s = 0 ∨ x s ∈ Gal.Ed CC DD s) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℕ) (t : ℤ), |ψ ((opN G CC DD k ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) x) t)| ≤ K * (2 * r + (2 * n + 1 : ℕ)) * m ^ r := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hm0 := hc.m0_nonneg
  have hδ := h2.hδ
  have hK0 := h2.hK
  set Kψ : ℝ := ∑ a ∈ Φ, |ψ a| with hKψ
  have hKψ0 : 0 ≤ Kψ := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hKb : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ Kψ := fun s a ha => Finset.single_le_sum (f := fun a => |ψ a|) (fun a _ => abs_nonneg _) (hΦ s ha)
  refine ⟨Kψ / δ * (K0 * (m0 ^ n * |Δ0|)), by positivity, fun r t => ?_⟩
  let I : Finset ℤ := Finset.Ico (t - r - n) (t + r + n + 1)
  let y : ℤ → V := ∑ τ ∈ I, Pi.single τ (x τ)
  have hy : ∀ u, t - r - n ≤ u → u ≤ t + r + n → y u = x u := by
    intro u h1 h2
    simp only [y, Finset.sum_apply]
    rw [Finset.sum_eq_single u]
    · rw [Pi.single_eq_same]
    · intro v _ hv; rw [Pi.single_eq_of_ne hv.symm]
    · intro h; exact absurd (Finset.mem_Ico.2 ⟨h1, by linarith⟩) h
  have hyT : G.TG CC DD f0 y (∑ τ ∈ I, |Δ0|) := by
    refine Gal.TG.sum _ _ _ fun τ _ => ?_
    rcases hx τ with h | h
    · rw [h, Pi.single_zero]; exact Gal.TG.mono _ _ _ Gal.TG.zero (abs_nonneg _)
    · exact Gal.TG.mono _ _ _ (Gal.tg_seed (f := f0) hC hD h) ((hc.hi τ τ _ (hD.sub _ (Gal.mem_Ed.mp h).1) le_rfl (by have := G.two_le; omega)).trans (le_abs_self _))
  have hloc : (opN G CC DD k ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) x) t = (opN G CC DD k ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) y) t :=
    opN_local r t _ _ fun u h1 h2 => opA_local _ n u x y (hy _ (by linarith) (by linarith)).symm
  rw [hloc]
  have hb := bnd hδ h2.lo hKb hKψ0 (opN_pow hcov hC hD h2.hk h2.hm h2.sl1 h2.sl2 h2.hi0 h2.lo0 h2.e1 h2.e2 (conv hK0 h2.cmp (hyT.opA_pow hcov hC hD hc n)) r) t
  refine hb.trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico, show t + r + n + 1 - (t - r - n) = ((2 * r + (2 * n + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast; ring

/-- the space of the slowly growing elements -/
def Slow2 (k m : ℝ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) : Submodule ℝ VVV where
  carrier := {w | ∃ (K : ℝ) (L : ℕ), 0 ≤ K ∧ ∀ r : ℕ, |ψ (rs ρ (((PP hd k : Module.End ℝ VVV) ^ r) w) t)| ≤ K * (2 * r + L) * |m| ^ r}
  zero_mem' := ⟨0, 0, le_rfl, fun r => by simp [rs]⟩
  add_mem' := by
    rintro v w ⟨K, L, hK, h⟩ ⟨K', L', hK', h'⟩
    refine ⟨K + K', L + L', add_nonneg hK hK', fun r => ?_⟩
    have e : ψ (rs ρ (((PP hd k : Module.End ℝ VVV) ^ r) (v + w)) t) = ψ (rs ρ (((PP hd k : Module.End ℝ VVV) ^ r) v) t) + ψ (rs ρ (((PP hd k : Module.End ℝ VVV) ^ r) w) t) := by simp [rs]
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (h r) (h' r)).trans ?_)
    have p := pow_nonneg (abs_nonneg m) r
    have q1 : 0 ≤ K * L' * |m| ^ r := by positivity
    have q2 : 0 ≤ K' * L * |m| ^ r := by positivity
    push_cast; nlinarith
  smul_mem' := by
    rintro c w ⟨K, L, hK, h⟩
    refine ⟨|c| * K, L, by positivity, fun r => ?_⟩
    have e : ψ (rs ρ (((PP hd k : Module.End ℝ VVV) ^ r) (c • w)) t) = c * ψ (rs ρ (((PP hd k : Module.End ℝ VVV) ^ r) w) t) := by simp [rs]
    rw [e, abs_mul]
    calc _ ≤ |c| * (K * (2 * r + L) * |m| ^ r) := mul_le_mul_of_nonneg_left (h r) (abs_nonneg c)
      _ = _ := by ring

include hP hρA hρB in
theorem slow_seed2 (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (h2 : Two G f0 f1 f2 k m δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) (n : ℕ) (j : ι) :
    (Dn hd ^ n) (aL hd (Pi.single j 1)) ∈ Slow2 hd ρ k m ψ t := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hs : ∀ s, rs ρ (aL hd (Pi.single j 1)) s = 0 ∨ rs ρ (aL hd (Pi.single j 1)) s ∈ Gal.Ed CC DD s := by
    intro s
    change ρ (tr bA τA (fun t => t < s) (ins bB (fun j => lev (b j)) (G.h + 2) s (Pi.single j 1))) = 0 ∨ ρ (tr bA τA (fun t => t < s) (ins bB (fun j => lev (b j)) (G.h + 2) s (Pi.single j 1))) ∈ _
    rw [ins_single]
    split_ifs with hdv
    · obtain ⟨m, hm⟩ := hdv
      have e : (s - lev (b j)) / ((G.h : ℤ) + 2) = m := by rw [hm, Int.mul_ediv_cancel_left _ (Lp G.h).ne']
      have hts : s = lev (b j) + m * (G.h + 2) := by linarith [mul_comm ((G.h : ℤ) + 2) m]
      rw [e]
      have hmem : T.f m (b j) ∈ DD s := hP.memB.mpr ⟨j, m, hts, rfl⟩
      rw [rho_dn hP ρ hρA s fun p hp => ?_, hρB]
      · by_cases hin : T.f m (b j) ∈ CC s
        · left
          rw [Gal.pc_apply, Finset.sum_eq_single _ (fun v hv hne => by rw [G.wt_orth (hC.sub _ hv) (hD.sub _ hmem) hne, zero_smul]) (fun h => absurd hin h),
            G.wt_self (hD.sub _ hmem), one_smul, sub_self]
        · right
          rw [Gal.pc_apply, Finset.sum_eq_zero, sub_zero]
          · exact Gal.mem_Ed.mpr ⟨hmem, hin⟩
          · intro v hv
            rw [G.wt_orth (hC.sub _ hv) (hD.sub _ hmem) (fun h => hin (h ▸ hv)), zero_smul]
      · have := hd.BA (j, m) p hp
        simp only [tm] at this ⊢
        constructor <;> linarith [this.1, this.2]
    · left; rw [map_zero, map_zero]
  obtain ⟨K, hK, h⟩ := seed_bound2 hP hcov hc h2 Φ hΦ ψ _ hs n
  refine ⟨K, 2 * n + 1, hK, fun r => ?_⟩
  have e : rs ρ ((Dn hd ^ n) (aL hd (Pi.single j 1))) = ((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) (rs ρ (aL hd (Pi.single j 1))) := by
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, rs_dn hP hd ρ hρA, ih]
  rw [rs_PP hP hd ρ hρA hρB, e, abs_of_nonneg h2.hm]
  exact h r t

include hP hρA hρB in
/-- every element grows slowly -/
theorem slow_all2 (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (h2 : Two G f0 f1 f2 k m δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) (w : VVV) :
    w ∈ Slow2 hd ρ k m ψ t := by
  have h1 : ∀ (n : ℕ) (y : ι → ℝ), (Dn hd ^ n) (aL hd y) ∈ Slow2 hd ρ k m ψ t := by
    intro n y
    rw [show y = ∑ j, y j • (Pi.single j 1 : ι → ℝ) by
      funext i; simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ (slow_seed2 hP hd ρ hρA hρB hcov hc h2 Φ hΦ ψ t n j)
  have h2 : ∀ n : ℕ, ∀ w : VVV, w - (Dn hd ^ n) ((Up hd ^ n) w) ∈ Slow2 hd ρ k m ψ t := by
    intro n w
    induction n with
    | zero => simp
    | succ n ih =>
      have e := R1 hd ((Up hd ^ n) w)
      have : w - (Dn hd ^ (n + 1)) ((Up hd ^ (n + 1)) w) = (w - (Dn hd ^ n) ((Up hd ^ n) w)) + (Dn hd ^ n) (aL hd (dL ((Up hd ^ n) w))) := by
        rw [pow_succ, pow_succ' (Up hd), Module.End.mul_apply, Module.End.mul_apply]
        conv_rhs => rw [show aL hd (dL ((Up hd ^ n) w)) = (Up hd ^ n) w - Dn hd (Up hd ((Up hd ^ n) w)) from eq_sub_of_add_eq' e]
        rw [map_sub]; abel
      rw [this]; exact Submodule.add_mem _ ih (h1 n _)
  obtain ⟨n, hn⟩ := Up_nil hd
  have := h2 n w
  rwa [hn, LinearMap.zero_apply, map_zero, sub_zero] at this

include hP hρA hρB in
/-- the operator `y - (Dn + Up) - k Up Dn` is injective when `1 + k^2 + k (y - k) > m` -/
theorem inj2 (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (h2 : Two G f0 f1 f2 k m δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) {y : ℝ}
    (hy : m < 1 + k * y) (w : VVV) (hw : y • w = Dn hd w + Up hd w + k • Up hd (Dn hd w)) : w = 0 := by
  have hPw : PP hd k w = (1 + k * y) • w := by
    change (w + k • Dn hd w) + k • Up hd (w + k • Dn hd w) = _
    rw [add_smul, mul_smul, hw, map_add, map_smul]; module
  have hpow : ∀ r : ℕ, ((PP hd k : Module.End ℝ VVV) ^ r) w = (1 + k * y) ^ r • w := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hPw, smul_smul, pow_succ]
  have hC := Gal.clu_CL T hP.hA
  have hpos : 0 < 1 + k * y := lt_of_le_of_lt h2.hm hy
  have key : ∀ (ψ : V →ₗ[ℝ] ℝ) (t : ℤ), ψ (rs ρ w t) = 0 := by
    intro ψ t
    obtain ⟨K, L, hK, h⟩ := slow_all2 hP hd ρ hρA hρB hcov hc h2 Φ hΦ ψ t w
    have := Gal.growth_zero (a := |ψ (rs ρ w t)|) (K := K) L h2.hm hy (abs_nonneg _) fun r => ?_
    · exact abs_eq_zero.1 this
    · have h3 := h r
      rw [hpow r, abs_of_nonneg h2.hm] at h3
      have e : ψ (rs ρ ((1 + k * y) ^ r • w) t) = (1 + k * y) ^ r * ψ (rs ρ w t) := by simp [rs]
      rw [e, abs_mul, abs_of_nonneg (pow_nonneg hpos.le r)] at h3
      linarith
  exact rs_inj hP hd ρ hρA w (funext fun t => hC.span 0 _ fun s _ _ a _ => key (G.B (G.X a)) t)

end Grow

end FUSSK

/-! the two costs for a finite irreducible Coxeter system -/

namespace FUSSK

open Finset SGINST
open F1 F16 F74
open HXT190 (gT frameB posSys)

section Costs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the cost with the profile `g`: node weight times the value of `g` at the number of the column -/
noncomputable def cst (v : B → ℝ) (g : ℤ → ℝ) (t s : ℤ) (a : V) : ℝ := hgt cs χ v s a * g (s - t + 1)

theorem slackG {v : B → ℝ} (hv : ∀ i, 0 < v i) (hper : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / (χ.order : ℝ)) * v i)
    {g : ℤ → ℝ} {q : ℝ} (hg : ∀ j, g (j - 1) + g (j + 1) = 2 * q * g j) (hp : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 ≤ g j)
    (hq : Real.cos (Real.pi / (χ.order : ℝ)) ≤ q) (t : ℤ) : (gal cs χ hM).Slack t (cst cs χ v g t) := by
  classical
  intro s h3 h4 a ha
  rw [gal_h] at h4
  obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
  rw [gal_Fr, sum_Frm]
  have h1 : rt cs χ s i = -rt cs χ (s + 1) i := by rw [rt_succ cs χ s hi, neg_neg]
  set S := g (s - t + 2) with hS
  have hSnn : 0 ≤ S := hp _ (by omega) (by omega)
  have e1 : ∀ j ∈ univ.filter (fun j => χ.colour j = tc (s + 1)),
      (gal cs χ hM).B (rt cs χ s i) (rt cs χ (s + 1) j) * cst cs χ v g t (s + 1) (rt cs χ (s + 1) j)
        = 2 * S * (F9.cosMatrix M i j * v j) := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    have hij : i ≠ j := by
      rintro rfl; rw [hi, tc_succ] at hj'; revert hj'; cases tc s <;> decide
    have h5 : (gal cs χ hM).B (rt cs χ s i) (rt cs χ (s + 1) j) = 2 * F9.cosMatrix M i j := by
      change B2 M _ _ = _
      rw [h1, map_neg, LinearMap.neg_apply]
      unfold rt
      rw [B2_rep, B2_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, F9.Plane.cosMatrix_apply,
        ite_eq_right hij]; ring
    rw [h5, cst, hgt_rt, show s + 1 - t + 1 = s - t + 2 by ring, ← hS]; ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  have e2 : ∑ j ∈ univ.filter (fun j => χ.colour j = tc (s + 1)), F9.cosMatrix M i j * v j
      = Real.cos (Real.pi / (χ.order : ℝ)) * v i := by
    rw [← hper i]
    refine Finset.sum_subset (filter_subset _ _) fun j _ hj => ?_
    have hj' : χ.colour i = χ.colour j := by
      have : χ.colour j ≠ tc (s + 1) := fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [tc_succ] at this
      rw [hi]; revert this; cases χ.colour j <;> cases tc s <;> simp
    rw [F9.Plane.cosMatrix_eq_zero_of_colour_eq (F16.Glue.toF9 χ) hj', zero_mul]
  rw [e2]
  have e3 : cst cs χ v g t s (rt cs χ s i) + cst cs χ v g t (s + 2) ((gal cs χ hM).c (rt cs χ s i)) = v i * (2 * q * S) := by
    rw [gal_c, ← rt_two, cst, cst, hgt_rt, hgt_rt, ← mul_add, hS, ← hg]
    congr 3 <;> ring
  rw [e3]
  have := mul_le_mul_of_nonneg_right hq (mul_nonneg hSnn (hv i).le)
  nlinarith

/-- the profile of the first cost -/
noncomputable def g1 (ω : ℝ) (j : ℤ) : ℝ := Real.sin ((j : ℝ) * ω)
/-- the profile of the second cost -/
noncomputable def g2 (k ω : ℝ) (j : ℤ) : ℝ := Real.sin ((j : ℝ) * ω) + k * Real.sin (((j : ℝ) - 1) * ω)

theorem g1_rec (ω : ℝ) (j : ℤ) : g1 ω (j - 1) + g1 ω (j + 1) = 2 * Real.cos ω * g1 ω j := by
  unfold g1; push_cast; exact sin_mesh _ _

theorem g2_eq (k ω : ℝ) (j : ℤ) : g2 k ω j = g1 ω j + k * g1 ω (j - 1) := by unfold g2 g1; push_cast; rfl

theorem g2_rec (k ω : ℝ) (j : ℤ) : g2 k ω (j - 1) + g2 k ω (j + 1) = 2 * Real.cos ω * g2 k ω j := by
  have h1 := g1_rec ω j
  have h2 := g1_rec ω (j - 1)
  rw [sub_add_cancel] at h2
  rw [g2_eq, g2_eq, g2_eq, add_sub_cancel_right]
  linear_combination h1 + k * h2

include hM in
/-- the two costs have all properties of the contraction -/
theorem two {k ω : ℝ} (hk : 0 ≤ k) (h0 : 0 < ω) (h1 : ω < Real.pi / χ.order) (hr : Real.sin ((χ.order + 1) * ω) + k * Real.sin (χ.order * ω) = 0) :
    ∃ (v v' : B → ℝ) (m0 δ0 Δ0 δ K0 : ℝ), SGAL.Cost (gal cs χ hM) (clk cs χ v') m0 δ0 Δ0 ∧
      Two (gal cs χ hM) (clk cs χ v') (cst cs χ v (g1 ω)) (cst cs χ v (g2 k ω)) k (1 + k ^ 2 + 2 * k * Real.cos ω) δ K0 := by
  classical
  obtain ⟨v, hv, hper⟩ := perron cs χ hM
  have hclk := clock cs χ hM
  have : Nonempty B := hM.1
  have h2 : 2 ≤ χ.order := two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hhω : χ.order * ω < Real.pi := by rwa [lt_div_iff₀ (by linarith), mul_comm] at h1
  have hcos : Real.cos (Real.pi / (χ.order : ℝ)) ≤ Real.cos ω :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (div_le_self hpi.le (by linarith)) h1.le
  have p1 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 < g1 ω j := fun j a b => by
    have a' : (1 : ℝ) ≤ j := by exact_mod_cast a
    have b' : (j : ℝ) ≤ χ.order := by exact_mod_cast b
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have p2 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 ≤ g2 k ω j := fun j a b => by
    rw [g2_eq]
    refine add_nonneg (p1 j a b).le (mul_nonneg hk ?_)
    rcases eq_or_lt_of_le a with rfl | a
    · simp [g1]
    · exact (p1 _ (by omega) (by omega)).le
  obtain ⟨v', δ0, Δ0, hc⟩ := hclk
  have hs1 := slackG cs χ hM hv hper (g := g1 ω) (g1_rec ω) (fun j a b => (p1 j a b).le) hcos
  have hs2 := slackG cs χ hM hv hper (g := g2 k ω) (g2_rec k ω) p2 hcos
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (univ : Finset B) v univ_nonempty
  obtain ⟨j0, hj0, hj1⟩ := Finset.exists_min_image (Finset.Icc (1 : ℤ) χ.order) (g1 ω) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hj0
  have hj0p := p1 j0 hj0.1 hj0.2
  have hδ0 := hc.δpos
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => (hv i).le
  refine ⟨v, v', _, δ0, Δ0, v i0 * g1 ω j0, (∑ i, v i) / δ0, hc, ⟨hk, ?_, mul_pos (hv i0) hj0p, div_nonneg hsum hδ0.le, hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · nlinarith [Real.neg_one_le_cos ω, sq_nonneg (1 - k)]
  · intro t a _
    rw [cst, gal_h, show t + (χ.order : ℤ) - t + 1 = (χ.order : ℤ) + 1 by ring]
    unfold g2
    push_cast
    rw [add_sub_cancel_right, hr, mul_zero]
  · intro t a _
    rw [cst, show t - (t + 1) + 1 = 0 by ring]; simp [g1]
  · intro t s a _ _ _
    refine le_of_eq ?_
    unfold cst
    rw [show s - (t - 1) + 1 = (s - t + 1) + 1 by ring]
    generalize s - t + 1 = j
    have h3 := g1_rec ω j
    rw [g2_eq, g2_eq, add_sub_cancel_right]
    linear_combination (hgt cs χ v s a * k) * h3
  · intro t s a _ _ _
    refine le_of_eq ?_
    unfold cst
    rw [show s - (t + 1) + 1 = (s - t + 1) - 1 by ring, g2_eq]; ring
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, hgt_rt]
    exact mul_le_mul (hi0 i (mem_univ i)) (hj1 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hj0p.le (hv i).le
  · intro t s a ha h3 h4
    have h5 := hc.lo t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    calc cst cs χ v (g1 ω) t s (rt cs χ s i) = v i * g1 ω (s - t + 1) := by rw [cst, hgt_rt]
      _ ≤ v i * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) (hv i).le
      _ = v i := mul_one _
      _ ≤ ∑ i, v i := Finset.single_le_sum (fun i _ => (hv i).le) (mem_univ i)
      _ = (∑ i, v i) / δ0 * δ0 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (div_nonneg hsum hδ0.le)

/-! the root `ω` -/

/-- the function whose zero is the end of the interval -/
noncomputable def ff (h : ℕ) (k ω : ℝ) : ℝ := Real.sin ((h + 1) * ω) + k * Real.sin (h * ω)

theorem root_low {h : ℕ} (h2 : 2 ≤ h) {k ω : ℝ} (hk : 0 ≤ k) (h0 : 0 < ω) (h1 : ω < Real.pi / h) (hr : ff h k ω = 0) : Real.pi / (h + 1) ≤ ω := by
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hhω : h * ω < Real.pi := by rwa [lt_div_iff₀ (by linarith), mul_comm] at h1
  by_contra hn
  rw [not_le, lt_div_iff₀ (by linarith)] at hn
  have p1 : 0 < Real.sin ((h + 1) * ω) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have p2 : 0 ≤ k * Real.sin (h * ω) := mul_nonneg hk (Real.sin_pos_of_pos_of_lt_pi (by positivity) hhω).le
  unfold ff at hr; linarith

theorem ff_anti {h : ℕ} (h2 : 2 ≤ h) {k u v : ℝ} (hk : 0 ≤ k) (h0 : Real.pi / (h + 1) ≤ u) (huv : u < v) (h1 : v < Real.pi / h) : ff h k v < ff h k u := by
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hpi := Real.pi_pos
  rw [div_le_iff₀ (by linarith)] at h0
  rw [lt_div_iff₀ (by linarith)] at h1
  have hu : 0 < u := by nlinarith
  have hv2 : v * 2 < Real.pi := by nlinarith
  have hu2 : u * h ≥ Real.pi / 2 := by nlinarith
  have s1 : ∀ y : ℝ, Real.sin y = -Real.sin (y - Real.pi) := fun y => by rw [Real.sin_sub_pi, neg_neg]
  have m1 : Real.sin ((h + 1) * u - Real.pi) < Real.sin ((h + 1) * v - Real.pi) :=
    Real.strictMonoOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  have m2 : Real.sin (h * u - Real.pi) < Real.sin (h * v - Real.pi) :=
    Real.strictMonoOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  unfold ff
  rw [s1 ((h + 1) * v), s1 (h * v), s1 ((h + 1) * u), s1 (h * u)]
  have := mul_le_mul_of_nonneg_left m2.le hk
  linarith

theorem root_unique {h : ℕ} (h2 : 2 ≤ h) {k : ℝ} (hk : 0 ≤ k) : ∃! ω, 0 < ω ∧ ω < Real.pi / h ∧ ff h k ω = 0 := by
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hle : Real.pi / (h + 1) ≤ Real.pi / h := div_le_div_of_nonneg_left hpi.le (by linarith) (by linarith)
  have a0 : 0 ≤ ff h k (Real.pi / (h + 1)) := by
    unfold ff
    rw [mul_div_cancel₀ _ (by linarith : (h : ℝ) + 1 ≠ 0), Real.sin_pi, zero_add]
    refine mul_nonneg hk (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have a1 : ff h k (Real.pi / h) < 0 := by
    unfold ff
    rw [add_mul, one_mul, mul_div_cancel₀ _ (by linarith : (h : ℝ) ≠ 0), Real.sin_pi, mul_zero, add_zero, add_comm, Real.sin_add_pi]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by linarith)))
  have hcont : ContinuousOn (ff h k) (Set.Icc (Real.pi / (h + 1)) (Real.pi / h)) := by unfold ff; fun_prop
  obtain ⟨ω, hω, hω0⟩ := intermediate_value_Icc' hle hcont ⟨a1.le, a0⟩
  have hne : ω ≠ Real.pi / h := fun h' => by rw [h'] at hω0; linarith
  refine ⟨ω, ⟨lt_of_lt_of_le (by positivity) hω.1, lt_of_le_of_ne hω.2 hne, hω0⟩, fun u ⟨u0, u1, u2⟩ => ?_⟩
  rcases lt_trichotomy u ω with h' | h' | h'
  · have := ff_anti h2 hk (root_low h2 hk u0 u1 u2) h' (lt_of_le_of_ne hω.2 hne); linarith
  · exact h'
  · have := ff_anti h2 hk hω.1 h' u1; linarith

end Costs

end FUSSK

namespace FUSSK

open Module FANCHAR

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Tr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]
variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)
variable {G : Matrix ι ι ℝ} {κ : ι → ι → ℤ}

include hd in

theorem det_id2 [Module.Finite ℝ (VV bA bB α β h sh)] (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) (k x : ℝ) :
    (gm2 G (fun i j => β j + 1 - (α i + κ i j * ((h : ℤ) + 2))) k x).det = G.det * (LinearMap.charpoly (Dn hd + Up hd + k • (Up hd ∘ₗ Dn hd))).eval (x + k) := by
  let bv := Module.finBasis ℝ (VV bA bB α β h sh)
  let bs := Pi.basisFun ℝ ι
  have hQ : Matrix.fromBlocks (LinearMap.toMatrix bv bv (Dn hd)) (LinearMap.toMatrix bs bv (aL hd)) (LinearMap.toMatrix bv bs cL) (LinearMap.toMatrix bs bs (gL bA bB α β h)) *
      Matrix.fromBlocks (LinearMap.toMatrix bv bv (Up hd)) (LinearMap.toMatrix bs bv (bL hd)) (LinearMap.toMatrix bv bs dL) (LinearMap.toMatrix bs bs (eL bA bB α β h)) = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [← LinearMap.toMatrix_comp, ← map_add]
    congr 1
    · rw [show Dn hd ∘ₗ Up hd + aL hd ∘ₗ dL = LinearMap.id from LinearMap.ext (R1 hd), LinearMap.toMatrix_id]
    · rw [show Dn hd ∘ₗ bL hd + aL hd ∘ₗ eL bA bB α β h = 0 from LinearMap.ext (R2 hd), map_zero]
    · rw [show cL ∘ₗ Up hd + gL bA bB α β h ∘ₗ dL = 0 from LinearMap.ext (R3 hd), map_zero]
    · rw [show cL ∘ₗ bL hd + gL bA bB α β h ∘ₗ eL bA bB α β h = LinearMap.id from LinearMap.ext (R4 hd), LinearMap.toMatrix_id]
  have hnil : ∀ f : VV bA bB α β h sh →ₗ[ℝ] VV bA bB α β h sh, IsNilpotent f → IsNilpotent (LinearMap.toMatrix bv bv f) := fun f hf => by
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, by rw [LinearMap.toMatrix_pow, hn, map_zero]⟩
  have hA := hnil _ (Dn_nil hd)
  have key := gallery2 hQ hA (hnil _ (Up_nil hd)) G (fun i j => β j + 1 - (α i + κ i j * ((h : ℤ) + 2))) (fun w hw i j => ?_) k x
  · rw [key, ← LinearMap.toMatrix_comp, ← map_add, ← map_smul, ← map_add, LinearMap.charpoly_toMatrix]
  · let S : (ι → ℝ) →ₗ[ℝ] VV bA bB α β h sh := bs.constr ℝ fun j => ser hd w j
    have hS : (1 - w • LinearMap.toMatrix bv bv (Dn hd)) * LinearMap.toMatrix bs bv S = LinearMap.toMatrix bs bv (aL hd) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← LinearMap.toMatrix_comp, ← map_smul, ← map_sub]
      congr 1
      refine bs.ext fun j => ?_
      have := ser_eq hd w j
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, S, Basis.constr_basis]
      rw [this, Pi.basisFun_apply]
    have hu : IsUnit (1 - w • LinearMap.toMatrix bv bv (Dn hd)).det := by rw [FANGAL.det_one_sub_smul hA]; exact isUnit_one
    have hS' : (1 - w • LinearMap.toMatrix bv bv (Dn hd))⁻¹ * LinearMap.toMatrix bs bv (aL hd) = LinearMap.toMatrix bs bv S := by
      rw [← hS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    unfold FANGAL.T
    rw [Matrix.mul_assoc, hS', ← LinearMap.toMatrix_comp, Matrix.add_apply, Matrix.smul_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_repr, LinearMap.comp_apply, smul_eq_mul]
    rw [show S (bs j) = ser hd w j from Basis.constr_basis _ _ _ _, show (bs j : ι → ℝ) = Pi.single j 1 from Pi.basisFun_apply _ _ _]
    exact coef hd hG hw i j

end Tr

theorem ss {X : Type} [AddCommGroup X] [Module ℝ X] (y u d p : Module.End ℝ X) : y - (d + u + p) = y - (u + d) - p := by abel

section Main
open F1 F16 F74
open HXT41 (levIdx)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- `det G` is not 0: the forward expansions give an inverse matrix -/
theorem det_ne {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) : G.det ≠ 0 := by
  obtain ⟨G0, hP, hw, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  obtain ⟨K, σ, hKt, hKx, hKG⟩ := fwd cs χ hM ha ha' hP hG
  have h1 : (Matrix.of fun b i => K i b) * G = 1 := by
    ext b j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have : ∀ s : Finset ℤ, (∀ i, σ i b + num χ (a i) (a' j) ∈ s) → ∑ i, K i b * G i j = ∑ n ∈ s, if b = j ∧ n = 0 then (1 : ℝ) else 0 := by
      intro s hs
      rw [← Finset.sum_congr rfl fun n _ => hKG b j n, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (hs i)]
    rw [this (insert 0 (Finset.univ.image fun i => σ i b + num χ (a i) (a' j))) fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    by_cases hbj : b = j
    · simp [hbj]
    · simp [hbj]
  intro h
  have := congrArg Matrix.det h1
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

set_option maxHeartbeats 800000 in
include hM in
theorem pair_main2 {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
      ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D → ∀ k : ℝ,
        (∀ x : ℝ, (brK χ a a' G k x).det = G.det * LinearMap.det ((x + k) • (1 : Module.End ℝ (cutSeq χ a a' G)) - (U + D) - k • (U * D))) ∧
        ∀ ω x : ℝ, 0 ≤ k → IsEnd χ.order k ω → 2 * Real.cos ω < x →
          (brK χ a a' G k x).det ≠ 0 ∧ SignType.sign (brK χ a a' G k x).det = SignType.sign G.det := by
  obtain ⟨G0, hP, hw, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  obtain ⟨K, σ, hKt, hKx, hKG⟩ := fwd cs χ hM ha ha' hP hG
  have hGK := laurent_swap G K (fun i j => num χ (a i) (a' j)) σ hKG
  let κ : B → B → ℤ := fun i j => num χ (a i) (a' j)
  let e : HH B ≃ₗ[ℝ] HH B := (LinearEquiv.ofLinearMap (sub G κ) (sub (fun b i => K i b) (fun b i => σ i b))
    (sub_sub (fun b i => K i b) (fun j i => G i j) (fun b i => σ i b) (fun j i => κ i j) (fun i' i n => by
      rw [← hGK i' i n]))
    (sub_sub G K κ σ hKG) : ((B × ℤ) →₀ ℝ) ≃ₗ[ℝ] ((B × ℤ) →₀ ℝ))
  let bA : Basis (B × ℤ) ℝ (HH B) := (Finsupp.basisSingleOne : Basis (B × ℤ) ℝ ((B × ℤ) →₀ ℝ))
  let bB : Basis (B × ℤ) ℝ (HH B) := bA.map e
  have hA : ∀ p, bA p = eA p := fun p => congrFun (Finsupp.coe_basisSingleOne (R := ℝ) (ι := B × ℤ)) p
  have hB : ∀ p, bB p = eB χ a a' G p := fun p => by
    rw [Basis.map_apply, hA]; exact sub_single G κ p.1 p.2
  have hAB : ∀ i m, eA (i, m) = ∑ j, K i j • eB χ a a' G (j, m + σ i j) := fun i m => by
    have h1 : e.symm (eA (i, m)) = ∑ j, K i j • eA (j, m + σ i j) := sub_single (fun b i => K i b) (fun b i => σ i b) i m
    rw [← e.apply_symm_apply (eA (i, m)), h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hA, ← hB]; rfl
  have hd : Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
    refine ⟨fun i m => ?_, fun j m => ?_, fun i => by positivity, fun i => ?_, fun q p hp => ?_, fun q p hp => ?_⟩
    · rw [hA, hA, shft_eA]
    · rw [hB, hB]; unfold eB; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, shft_eA]
      simp only [add_right_comm]
    · have := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1; omega
    · obtain ⟨j, m⟩ := q
      rw [hB, eB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply] at hi
      split_ifs at hi with h1
      · subst h1
        have hg : G i j ≠ 0 := fun h => hi (by rw [h]; simp)
        have t1 : (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧ (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := hP.time i j
        have t2 : ¬ (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) = 0 := fun h =>
          hg (hP.G_late (by change (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) ≤ 1; omega) (Or.inl h))
        have t3 : (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) := by omega
        simp only [tm]
        constructor <;> linarith [t1.1]
      · simp at hi
    · obtain ⟨i, m⟩ := q
      rw [hA, hAB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hB, Basis.repr_self, Finsupp.single_apply] at hj
      split_ifs at hj with h1
      · subst h1
        have hk : K i j ≠ 0 := fun h => hj (by rw [h]; simp)
        have := hKt i j hk
        simp only [time] at this
        simp only [tm]
        constructor <;> linarith [this.1, this.2]
      · simp at hj
  have hsA : ∀ S w, w ∈ spA χ a S ↔ Sup bA (tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spA
    rw [show (eA : B × ℤ → HH B) = bA from funext fun p => (hA p).symm]; rfl
  have hsB : ∀ S w, w ∈ spB χ a a' G S ↔ Sup bB (tm (fun j => (levIdx χ (a' j) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spB
    rw [show eB χ a a' G = bB from funext fun p => (hB p).symm]; rfl
  have hcut : cutSeq χ a a' G = VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
    ext w
    refine and_congr (forall_congr' fun s => ?_) Iff.rfl
    unfold cut; rw [Submodule.mem_inf, hsA, hsB]; rfl
  -- a vector of the cut space in the complement is zero
  have hz : ∀ s x, InV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order s x → x ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s) → x = 0 := by
    intro s x hx hx2
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx2
    rw [hsB] at hy; rw [hsA] at hz
    have z0 : z = 0 := by
      refine Sup.disj (b := bA) (S := fun t => t ∈ Set.Ici s) hz ?_
      have := hx.1.sub (B_lt hd hy)
      rw [add_sub_cancel_left] at this
      exact this.mono fun t ht => by simpa using ht
    subst z0
    rw [add_zero] at hx ⊢
    exact Sup.disj (b := bB) (S := fun t => t ∈ Set.Iio s) hy (hx.2.mono fun t ht => by simpa using ht)
  unfold IsUp IsDn
  rw [hcut]
  have hfin : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)) := fin hd
  have upu : ∀ U : Module.End ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)),
      (∀ w s, w.1 (s - 1) - (U w).1 s ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) → U = Up hd := by
    intro U hU
    refine LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)
    have h1 := Submodule.sub_mem _ (Submodule.mem_sup_left ((hsB (Set.Iio s) _).2 (concl hd w s).1) : _ ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) (hU w s)
    rw [sub_sub_sub_cancel_left] at h1
    exact sub_eq_zero.1 (hz s _ ⟨((U w).2.1 s).1.sub ((Up hd w).2.1 s).1, ((U w).2.1 s).2.sub ((Up hd w).2.1 s).2⟩ h1)
  have dnu : ∀ U : Module.End ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)),
      (∀ w s, w.1 (s + 1) - (U w).1 s ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) → U = Dn hd := by
    intro U hU
    refine LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)
    have h1 := Submodule.sub_mem _ (Submodule.mem_sup_right ((hsA (Set.Ici s) _).2 (concl hd w s).2) : _ ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) (hU w s)
    rw [sub_sub_sub_cancel_left] at h1
    exact sub_eq_zero.1 (hz s _ ⟨((U w).2.1 s).1.sub ((Dn hd w).2.1 s).1, ((U w).2.1 s).2.sub ((Dn hd w).2.1 s).2⟩ h1)
  intro U D hU hD k
  obtain rfl := upu U hU
  obtain rfl := dnu D hD
  have hid : ∀ x : ℝ, (brK χ a a' G k x).det = G.det * (LinearMap.charpoly (Dn hd + Up hd + k • (Up hd ∘ₗ Dn hd))).eval (x + k) := by
    intro m
    refine det_id2 hd (G := G) (κ := κ) (fun i j m m' => ?_) k m
    rw [hB, eB, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply]
      by_cases hc : m' = m + κ i j
      · rw [ite_eq_left hc, ite_eq_left (by rw [hc])]; simp
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (Prod.mk.inj h).2.symm)]; simp
    · intro i' _ hne
      rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => hne (Prod.mk.inj h).1), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨fun x => ?_, fun ω x hk hω hx => ?_⟩
  · rw [hid x, ← det_gen]
    congr 2
    exact ss _ _ _ _
  obtain ⟨h0, h1, hr⟩ := hω
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  let ρ : HH B →ₗ[ℝ] (B →₀ ℝ) := bA.constr ℝ fun p : B × ℤ => (SGINST.deck cs χ hM).f p.2 (a p.1)
  have hρA : ∀ i m, ρ (bA (i, m)) = (SGINST.deck cs χ hM).f m (a i) := fun i m => by
    exact bA.constr_basis ℝ _ (i, m)
  have hρB : ∀ j m, ρ (bB (j, m)) = (SGINST.deck cs χ hM).f m (a' j) := fun j m => by
    rw [hB, hP.lift_exp j m]; unfold eB; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hA, hρA]; rfl
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  have hnz : ∀ y : ℝ, 2 * Real.cos ω + k < y → (LinearMap.charpoly (Dn hd + Up hd + k • (Up hd ∘ₗ Dn hd))).eval y ≠ 0 := by
    intro y hy h00
    rcases eq_or_lt_of_le hk with rfl | hk0
    · have hω : ω = Real.pi / ((χ.order : ℝ) + 1) := by
        refine (root_unique h2 le_rfl).unique ⟨h0, h1, hr⟩ ⟨by positivity, ?_, ?_⟩
        · exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
        · unfold ff; rw [mul_div_cancel₀ _ (by positivity), Real.sin_pi, zero_mul, add_zero]
      obtain ⟨v, δ, Δ, hc⟩ := SGINST.clock cs χ hM
      rw [zero_smul, add_zero] at h00
      have h3 : ((LinearMap.charpoly (Dn hd + Up hd)).map (algebraMap ℝ ℂ)).IsRoot (algebraMap ℝ ℂ y) := Polynomial.IsRoot.map (f := algebraMap ℝ ℂ) h00
      have : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) (SGINST.gal cs χ hM).h (shft B)) := hfin
      have h4 := eig_bound hP hd ρ hρA hρB (SGINST.cov cs χ hM) hc Φ hΦ _ h3
      rw [← hω] at h4
      have h5 : ‖(algebraMap ℝ ℂ y)‖ = |y| := by simp
      rw [h5] at h4
      have := le_abs_self y
      linarith
    · rw [← det_gen] at h00
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero h00).ne'
      obtain ⟨v, v', m0, δ0, Δ0, δ, K0, hc, htwo⟩ := two cs χ hM hk h0 h1 hr
      refine hw0 (inj2 hP hd ρ hρA hρB (SGINST.cov cs χ hM) hc htwo Φ hΦ (y := y) ?_ w ?_)
      · nlinarith
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hw
        exact hw
  have hpos := monic_pos (LinearMap.charpoly_monic (Dn hd + Up hd + k • (Up hd ∘ₗ Dn hd))) hnz (y := x + k) (by linarith)
  have hG0 : G.det ≠ 0 := det_ne cs χ hM ha ha' hG
  rw [hid x]
  exact ⟨mul_ne_zero hG0 hpos.ne', by rw [sign_mul, sign_pos hpos, mul_one]⟩

end Main

open F1 F16 F74 in
open HXT41 (levIdx) in
theorem unitProof_FUSSK : UNIT_FUSSK := by
  intro B W _ _ M _ _ cs hM χ
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have opsE : ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G → ∃ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U ∧ IsDn χ a a' G D := by
    intro a a' ha ha' G hG
    obtain ⟨-, ⟨-, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, -⟩ := pair_main cs χ hM ha ha' hG
    exact ⟨U, D, hU, hD⟩
  refine ⟨fun a a' ha ha' G hG U D hU hD k => (pair_main2 cs χ hM ha ha' hG U D hU hD k).1, fun k hk => ⟨root_unique h2 hk, fun ω hω => root_low h2 hk hω.1 hω.2.1 hω.2.2⟩,
    fun a a' ha ha' G hG k ω x hk hω hx => ?_, ?_⟩
  · obtain ⟨U, D, hU, hD⟩ := opsE a a' ha ha' G hG
    exact (pair_main2 cs χ hM ha ha' hG U D hU hD k).2 ω x hk hω hx
  · obtain ⟨D, hD⟩ := exists_cluster cs χ
    obtain ⟨b, hb, -⟩ := exists_list cs χ hD
    have hW : IsWindow χ (fun j => Rphi χ (b j)) b (-1) := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [(num_R cs χ hM (mem_ap cs χ hb j)).1]; simp
      · intro i _ hij; simp [Matrix.one_apply_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hform : ∀ k x : ℝ, brK χ (fun j => Rphi χ (b j)) b (-1) k x = -((Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval x + k * (Polynomial.Chebyshev.S ℝ ((χ.order : ℤ) - 1)).eval x) • (1 : Matrix B B ℝ) := by
      intro k x
      ext i j
      unfold brK Eab
      rw [Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [(num_R cs χ hM (mem_ap cs χ hb i)).2, show (levIdx χ (b i) : ℤ) + 1 - (levIdx χ (b i) - χ.order) - 1 = χ.order by ring,
          show (levIdx χ (b i) : ℤ) + 1 - (levIdx χ (b i) - χ.order) - 2 = χ.order - 1 by ring, Matrix.one_apply_eq]; ring
      · rw [Matrix.one_apply_ne hij]; simp
    refine ⟨_, b, -1, lists_R cs χ hM hb, hb, hW, hform, fun k ω hk hω => ?_⟩
    obtain ⟨h0, h1, hr⟩ := hω
    have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
    have hs : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi h0 (h1.trans_le (div_le_self Real.pi_pos.le (by linarith)))
    have e1 := Polynomial.Chebyshev.S_two_mul_real_cos ω (χ.order : ℤ)
    have e2 := Polynomial.Chebyshev.S_two_mul_real_cos ω ((χ.order : ℤ) - 1)
    push_cast at e1 e2
    rw [sub_add_cancel] at e2
    have e3 : (Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval (2 * Real.cos ω) + k * (Polynomial.Chebyshev.S ℝ ((χ.order : ℤ) - 1)).eval (2 * Real.cos ω) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hs.ne'
      rw [add_mul, mul_assoc, e1, e2, hr]
    have : Nonempty B := hM.1
    rw [hform, e3, neg_zero, zero_smul, Matrix.det_zero]

end FUSSK
