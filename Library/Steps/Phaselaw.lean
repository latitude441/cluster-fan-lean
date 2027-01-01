/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.T3angle
public import Library.Steps.Clkchar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PHASELAW

open F1 F16
open HXT41 (levIdx)
open FANCHAR (Lists IsWindow Eab time num)

/-- The matrix `(sin(x E_ab + φ) G_ab)`: the weight of the pair `(a i, a' j)` is the sine at the elapsed time `E_ab` with the frequency `x` and the phase `φ`. -/
noncomputable def phM {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (x φ : ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => Real.sin (x * (Eab χ a a' i j : ℝ) + φ) * G i j

/-- The matrix `((p(t_a, t_b + 1) + k p(t_a + 1, t_b + 1)) G_ab)` of a clock `m` and a real number `k`. -/
noncomputable def kcM {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (k : ℝ) (m : ℤ → ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => (SIGNCLK.p m (time χ (a i) (num χ (a i) (a' j))) ((levIdx χ (a' j) : ℤ) + 1)
    + k * SIGNCLK.p m (time χ (a i) (num χ (a i) (a' j)) + 1) ((levIdx χ (a' j) : ℤ) + 1)) * G i j

/-- `μ = μ(k)` is the largest real zero of `[h+1]_x + k [h]_x`, where `[j]_x = S_{j-1}(x)` with the rescaled Chebyshev polynomials of the second kind
(`[j]_{2 cos θ} = sin(jθ)/sin θ`). -/
def IsMu (h : ℕ) (k μ : ℝ) : Prop :=
  IsGreatest {x : ℝ | (Polynomial.Chebyshev.S ℝ (h : ℤ)).eval x + k * (Polynomial.Chebyshev.S ℝ ((h : ℤ) - 1)).eval x = 0} μ

/-- For every finite irreducible Coxeter system and every colouring, with `h` the order of the Coxeter element: For all lists `a`, `a'` of two clusters and their window matrix `G`, and all real `x`, `φ` with `0 < x`, `0 < x + φ` and `(h+1)x + φ < π`:
`det(sin(x E_ab + φ) G_ab)` is not 0 and has the sign of `det(G_ab)`.
(2) For each real `k` the number `μ(k)` exists, and it is larger than `2 cos(π/h)`; for `q > 0` it is `μ(-q) < q + 1/q`. Let `m` be a real function on the integers with the period `h + 2`. The determinant of
`((p(t_a, t_b + 1) + k p(t_a + 1, t_b + 1)) G_ab)` is not 0 and has the sign of `det(G_ab)` in each of these cases:
(3a) `k ≥ 0` and `m s > μ(k)` for all `s`; (3b) `k = -q < 0` and `μ(k) < m s < 2(1 + q²)/q - μ(k)` for all `s`; (3c) `k = -q < 0` and `m s ≥ q + 1/q` for all `s`. The same holds for every real `k` and each constant clock `N > μ(k)`.
(5) The conditions are sharp: -/
def UNIT_PHASELAW : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    -- (1)
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ x φ : ℝ, 0 < x → 0 < x + φ → ((χ.order : ℝ) + 1) * x + φ < Real.pi →
        (phM χ a a' G x φ).det ≠ 0 ∧ SignType.sign (phM χ a a' G x φ).det = SignType.sign G.det) ∧
    -- (2)
    ((∀ k : ℝ, ∃ μ, IsMu χ.order k μ) ∧ (∀ k μ : ℝ, IsMu χ.order k μ → 2 * Real.cos (Real.pi / (χ.order : ℝ)) < μ) ∧
      ∀ q μ : ℝ, 0 < q → IsMu χ.order (-q) μ → μ < q + 1 / q) ∧
    -- (3)
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ m : ℤ → ℝ, (∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) →
        (∀ k μ : ℝ, 0 ≤ k → IsMu χ.order k μ → (∀ s, μ < m s) →
          (kcM χ a a' G k m).det ≠ 0 ∧ SignType.sign (kcM χ a a' G k m).det = SignType.sign G.det) ∧
        (∀ q μ : ℝ, 0 < q → IsMu χ.order (-q) μ → (∀ s, μ < m s ∧ m s < 2 * (1 + q ^ 2) / q - μ) →
          (kcM χ a a' G (-q) m).det ≠ 0 ∧ SignType.sign (kcM χ a a' G (-q) m).det = SignType.sign G.det) ∧
        ∀ q : ℝ, 0 < q → (∀ s, q + 1 / q ≤ m s) →
          (kcM χ a a' G (-q) m).det ≠ 0 ∧ SignType.sign (kcM χ a a' G (-q) m).det = SignType.sign G.det) ∧
    -- (4)
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ k μ N : ℝ, IsMu χ.order k μ → μ < N →
        (kcM χ a a' G k fun _ => N).det ≠ 0 ∧ SignType.sign (kcM χ a a' G k fun _ => N).det = SignType.sign G.det) ∧
    -- (5a)
    (∃ (a : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ IsWindow χ a a G ∧
      (∀ x φ : ℝ, phM χ a a G x φ = Real.sin (x + φ) • (1 : Matrix B B ℝ)) ∧ ∀ x φ : ℝ, x + φ = 0 → (phM χ a a G x φ).det = 0) ∧
    -- (5b)
    ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
      (∀ x φ : ℝ, phM χ a a' G x φ = -Real.sin (((χ.order : ℝ) + 1) * x + φ) • (1 : Matrix B B ℝ)) ∧
      (∀ x φ : ℝ, ((χ.order : ℝ) + 1) * x + φ = Real.pi → (phM χ a a' G x φ).det = 0) ∧
      ∀ k μ : ℝ, IsMu χ.order k μ → (kcM χ a a' G k fun _ => μ).det = 0

end PHASELAW

namespace PHASELAW

open Finset SGAL SGAL.Gal

section Cone
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}
variable {C D : ℤ → Finset V} {f g f1 : ℤ → ℤ → V → ℝ} {δ θ K : ℝ}

variable (G) in
/-- `x` is a difference of two cone vectors with the total cost at most `w` -/
def SC (C D : ℤ → Finset V) (f : ℤ → ℤ → V → ℝ) (x : ℤ → V) (w : ℝ) : Prop :=
  ∃ (y z : ℤ → V) (u v : ℝ), x = y - z ∧ G.TG C D f y u ∧ G.TG C D f z v ∧ u + v ≤ w

theorem SC.of {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) : SC G C D f x w := ⟨x, 0, w, 0, by simp, hx, TG.zero, by simp⟩

theorem SC.of_neg {x : ℤ → V} {w : ℝ} (hx : G.TG C D f x w) : SC G C D f (-x) w := ⟨0, x, 0, w, by simp, TG.zero, hx, by simp⟩

theorem SC.mono {x : ℤ → V} {w w' : ℝ} (hx : SC G C D f x w) (h : w ≤ w') : SC G C D f x w' := by
  obtain ⟨y, z, u, v, e, h1, h2, h3⟩ := hx
  exact ⟨y, z, u, v, e, h1, h2, h3.trans h⟩

theorem SC.add {x x' : ℤ → V} {w w' : ℝ} (hx : SC G C D f x w) (hx' : SC G C D f x' w') : SC G C D f (x + x') (w + w') := by
  obtain ⟨y, z, u, v, rfl, h1, h2, h3⟩ := hx
  obtain ⟨y', z', u', v', rfl, h1', h2', h3'⟩ := hx'
  exact ⟨y + y', z + z', u + u', v + v', by abel, TG.add _ _ _ _ h1 h1', TG.add _ _ _ _ h2 h2', by linarith⟩

theorem SC.neg {x : ℤ → V} {w : ℝ} (hx : SC G C D f x w) : SC G C D f (-x) w := by
  obtain ⟨y, z, u, v, rfl, h1, h2, h3⟩ := hx
  exact ⟨z, y, v, u, by abel, h2, h1, by linarith⟩

theorem SC.smul {x : ℤ → V} {w : ℝ} (hx : SC G C D f x w) (r : ℝ) : SC G C D f (r • x) (|r| * w) := by
  have key : ∀ s : ℝ, 0 ≤ s → SC G C D f (s • x) (s * w) := fun s hs => by
    obtain ⟨y, z, u, v, rfl, h1, h2, h3⟩ := hx
    refine ⟨s • y, s • z, s * u, s * v, smul_sub _ _ _, h1.smul hs, h2.smul hs, ?_⟩
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h3 hs
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]; exact key r h
  · rw [abs_of_nonpos h]
    have := (key (-r) (by linarith)).neg
    rwa [neg_smul, neg_neg] at this

/-- a linear map that moves the cone of the cost `f` into the differences of the cost `g` with the factor `θ` does the same with the differences -/
theorem SC.map {Q : (ℤ → V) →ₗ[ℝ] (ℤ → V)} (h0 : 0 ≤ θ) (h : ∀ x w, G.TG C D f x w → SC G C D g (Q x) (θ * w)) {x : ℤ → V} {w : ℝ}
    (hx : SC G C D f x w) : SC G C D g (Q x) (θ * w) := by
  obtain ⟨y, z, u, v, rfl, h1, h2, h3⟩ := hx
  rw [map_sub, sub_eq_add_neg]
  refine ((h _ _ h1).add (h _ _ h2).neg).mono ?_
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left h3 h0

/-- the operator: multiplication by the number `c t` at the time `t` -/
def dia (c : ℤ → ℝ) : (ℤ → V) →ₗ[ℝ] (ℤ → V) where
  toFun x := fun t => c t • x t
  map_add' x y := by funext t; simp
  map_smul' r x := by funext t; simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _

theorem dia_apply (c : ℤ → ℝ) (x : ℤ → V) (t : ℤ) : (dia c x : ℤ → V) t = c t • x t := rfl

/-- numbers with absolute value at most `K` multiply the total cost by at most `K` -/
theorem TG.dia (lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → 0 ≤ f t s a) {c : ℤ → ℝ} (hc : ∀ t, |c t| ≤ K) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f x w) : SC G C D f (dia c x) (K * w) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hc 0)
  induction hx with
  | zero => rw [map_zero, mul_zero]; exact SC.of TG.zero
  | add x y w w' _ _ h2 h3 => rw [map_add, mul_add]; exact h2.add h3
  | mono x w w' _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h hK)
  | sgl t s r l hl h2 h3 hr ha =>
    have e : (PHASELAW.dia c (Pi.single t (l • r) : ℤ → V)) = c t • (Pi.single t (l • r) : ℤ → V) := by
      funext u
      rw [dia_apply, Pi.smul_apply]
      by_cases hu : u = t
      · subst hu; rfl
      · rw [Pi.single_eq_of_ne hu, smul_zero, smul_zero]
    rw [e]
    refine ((SC.of (TG.sgl t s r l hl h2 h3 hr ha)).smul (c t)).mono ?_
    exact mul_le_mul_of_nonneg_right (hc t) (mul_nonneg hl (lo t s r hr h2 h3))

/-- the values of a linear form are bounded by the total cost -/
theorem SC.bnd (hδ : 0 < δ) (lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f t s a) {ψ : V →ₗ[ℝ] ℝ} (hK : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ K) (hK0 : 0 ≤ K)
    {x : ℤ → V} {w : ℝ} (hx : SC G C D f x w) (t : ℤ) : |ψ (x t)| ≤ K / δ * w := by
  obtain ⟨y, z, u, v, rfl, h1, h2, h3⟩ := hx
  have b1 := FUSSK.bnd hδ lo hK hK0 h1 t
  have b2 := FUSSK.bnd hδ lo hK hK0 h2 t
  rw [Pi.sub_apply, map_sub]
  have h4 : K / δ * (u + v) ≤ K / δ * w := mul_le_mul_of_nonneg_left h3 (div_nonneg hK0 hδ.le)
  have := abs_sub (ψ (y t)) (ψ (z t))
  linarith

/-- the value of `Q x` at `t` depends only on the values of `x` at the distance at most `N` -/
def Loc (Q : Module.End ℝ (ℤ → V)) (N : ℕ) : Prop := ∀ (t : ℤ) (x y : ℤ → V), (∀ u, t - N ≤ u → u ≤ t + N → x u = y u) → Q x t = Q y t

theorem Loc.pow {Q : Module.End ℝ (ℤ → V)} {N : ℕ} (hQ : Loc Q N) : ∀ (r : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - r * N ≤ u → u ≤ t + r * N → x u = y u) →
    (Q ^ r) x t = (Q ^ r) y t := by
  intro r
  induction r with
  | zero => intro t x y h; simpa using h t (by simp) (by simp)
  | succ r ih =>
    intro t x y h
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    refine hQ t _ _ fun u h1 h2 => ih u x y fun z h3 h4 => h z ?_ ?_
    · push_cast; linarith
    · push_cast; linarith

end Cone

end PHASELAW

namespace PHASELAW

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

variable {f0 f1 : ℤ → ℤ → V → ℝ} {m0 δ0 Δ0 δ K0 θ : ℝ}

variable (T lev a b bA bB sh f1) in
/-- the sequences that agree on each interval of length `2R + 1` with a cone difference of total cost at most linear in `R` -/
def Near : Submodule ℝ VVV where
  carrier := {w | ∃ (K : ℝ) (L : ℕ), 0 ≤ K ∧ ∀ (R : ℕ) (t : ℤ), ∃ y : ℤ → V, (∀ u, t - R ≤ u → u ≤ t + R → y u = rs ρ w u) ∧ SC G CC DD f1 y (K * (2 * R + L))}
  zero_mem' := ⟨0, 0, le_rfl, fun R t => ⟨0, fun u _ _ => by simp [rs], (SC.of Gal.TG.zero).mono (by simp)⟩⟩
  add_mem' := by
    rintro v w ⟨K, L, hK, h⟩ ⟨K', L', hK', h'⟩
    refine ⟨K + K', L + L', add_nonneg hK hK', fun R t => ?_⟩
    obtain ⟨y, h1, h2⟩ := h R t
    obtain ⟨y', h1', h2'⟩ := h' R t
    refine ⟨y + y', fun u a1 a2 => by rw [Pi.add_apply, h1 u a1 a2, h1' u a1 a2]; simp [rs], (h2.add h2').mono ?_⟩
    have q1 : 0 ≤ K * L' := by positivity
    have q2 : 0 ≤ K' * L := by positivity
    push_cast; nlinarith
  smul_mem' := by
    rintro c w ⟨K, L, hK, h⟩
    refine ⟨|c| * K, L, by positivity, fun R t => ?_⟩
    obtain ⟨y, h1, h2⟩ := h R t
    exact ⟨c • y, fun u a1 a2 => by rw [Pi.smul_apply, h1 u a1 a2]; simp [rs], (h2.smul c).mono (le_of_eq (by ring))⟩

include hP hρA hρB in
theorem near_seed (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (hK0 : 0 ≤ K0) (hcmp : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K0 * f0 t s a)
    (n : ℕ) (j : ι) : (Dn hd ^ n) (aL hd (Pi.single j 1)) ∈ Near T lev a b bA bB sh ρ f1 := by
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
  have hm0 := hc.m0_nonneg
  refine ⟨K0 * (m0 ^ n * |Δ0|), 2 * n + 1, by positivity, fun R t => ?_⟩
  set x := rs ρ (aL hd (Pi.single j 1)) with hx
  let I : Finset ℤ := Finset.Ico (t - R - n) (t + R + n + 1)
  let y : ℤ → V := ∑ τ ∈ I, Pi.single τ (x τ)
  have hy : ∀ u, t - R - n ≤ u → u ≤ t + R + n → y u = x u := by
    intro u h1 h2
    simp only [y, Finset.sum_apply]
    rw [Finset.sum_eq_single u]
    · rw [Pi.single_eq_same]
    · intro v _ hv; rw [Pi.single_eq_of_ne hv.symm]
    · intro h; exact absurd (Finset.mem_Ico.2 ⟨h1, by linarith⟩) h
  have hyT : G.TG CC DD f0 y (∑ τ ∈ I, |Δ0|) := by
    refine Gal.TG.sum _ _ _ fun τ _ => ?_
    rcases hs τ with h | h
    · rw [h, Pi.single_zero]; exact Gal.TG.mono _ _ _ Gal.TG.zero (abs_nonneg _)
    · exact Gal.TG.mono _ _ _ (Gal.tg_seed (f := f0) hC hD h) ((hc.hi τ τ _ (hD.sub _ (Gal.mem_Ed.mp h).1) le_rfl (by have := G.two_le; omega)).trans (le_abs_self _))
  have e : rs ρ ((Dn hd ^ n) (aL hd (Pi.single j 1))) = ((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) x := by
    rw [hx]
    clear hyT hy y I hs hx x
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, rs_dn hP hd ρ hρA, ih]
  refine ⟨((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) y, fun u h1 h2 => ?_, ?_⟩
  · rw [e]
    exact opA_local _ n u y x (hy _ (by linarith) (by linarith))
  · refine (SC.of (FUSSK.conv hK0 hcmp (hyT.opA_pow hcov hC hD hc n))).mono (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico, show t + R + n + 1 - (t - R - n) = ((2 * R + (2 * n + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast; ring

include hP hd hρA hρB in
/-- every cut sequence is near a cone difference -/
theorem near_all (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (hK0 : 0 ≤ K0) (hcmp : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K0 * f0 t s a)
    (w : VVV) : w ∈ Near T lev a b bA bB sh ρ f1 := by
  have h1 : ∀ (n : ℕ) (y : ι → ℝ), (Dn hd ^ n) (aL hd y) ∈ Near T lev a b bA bB sh ρ f1 := by
    intro n y
    rw [show y = ∑ j, y j • (Pi.single j 1 : ι → ℝ) by
      funext i; simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ (near_seed hP hd ρ hρA hρB hcov hc hK0 hcmp n j)
  have h2 : ∀ n : ℕ, ∀ w : VVV, w - (Dn hd ^ n) ((Up hd ^ n) w) ∈ Near T lev a b bA bB sh ρ f1 := by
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

include hP hd hρA hρB in
/-- a local operator that multiplies the cost by at most `θ < 1` has only the fixed cut sequence 0 -/
theorem fix_zero (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (hK0 : 0 ≤ K0) (hcmp : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K0 * f0 t s a)
    (hδ : 0 < δ) (lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f1 t s a) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ)
    {Q : Module.End ℝ (ℤ → V)} {N : ℕ} (hQ : Loc Q N) (h0 : 0 ≤ θ) (h1 : θ < 1) (hstep : ∀ x w, G.TG CC DD f1 x w → SC G CC DD f1 (Q x) (θ * w))
    (w : VVV) (hw : Q (rs ρ w) = rs ρ w) : w = 0 := by
  have hC := Gal.clu_CL T hP.hA
  have key : ∀ (ψ : V →ₗ[ℝ] ℝ) (t : ℤ), ψ (rs ρ w t) = 0 := by
    intro ψ t
    set Kψ : ℝ := ∑ a ∈ Φ, |ψ a| with hKψ
    have hKψ0 : 0 ≤ Kψ := Finset.sum_nonneg fun a _ => abs_nonneg _
    have hKb : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ Kψ := fun s a ha => Finset.single_le_sum (f := fun a => |ψ a|) (fun a _ => abs_nonneg _) (hΦ s ha)
    obtain ⟨K, L, hK, h⟩ := near_all hP hd ρ hρA hρB hcov hc hK0 hcmp w
    have hfix : ∀ r : ℕ, (Q ^ r) (rs ρ w) = rs ρ w := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, hw]
    have := Gal.growth_zero (a := |ψ (rs ρ w t)|) (K := Kψ / δ * K * (N + 1)) L h0 h1 (abs_nonneg _) fun r => ?_
    · exact abs_eq_zero.1 this
    · obtain ⟨y, hy1, hy2⟩ := h (r * N) t
      push_cast at hy1 hy2
      have e : (Q ^ r) y t = rs ρ w t := by rw [hQ.pow r t y (rs ρ w) hy1, hfix r]
      have hcost : SC G CC DD f1 ((Q ^ r) y) (θ ^ r * (K * (2 * (r * N) + L))) := by
        clear e hy1 hfix
        generalize K * (2 * ((r : ℝ) * N) + L) = W at hy2
        induction r with
        | zero => simpa using hy2
        | succ r ih =>
          rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
          exact SC.map h0 hstep ih
      have hb := hcost.bnd hδ lo hKb hKψ0 t
      rw [e] at hb
      rw [one_pow, mul_one]
      refine hb.trans ?_
      have a1 : (0 : ℝ) ≤ r := by positivity
      have a2 : (0 : ℝ) ≤ N := by positivity
      have a3 : (0 : ℝ) ≤ L := by positivity
      have h7 : 2 * ((r : ℝ) * N) + L ≤ (N + 1) * (2 * r + L) := by nlinarith [mul_nonneg a2 a3]
      have h8 : 0 ≤ Kψ / δ * K * θ ^ r := by positivity
      calc _ = (Kψ / δ * K * θ ^ r) * (2 * ((r : ℝ) * N) + L) := by ring
        _ ≤ (Kψ / δ * K * θ ^ r) * ((N + 1) * (2 * r + L)) := mul_le_mul_of_nonneg_left h7 h8
        _ = _ := by ring
  exact rs_inj hP hd ρ hρA w (funext fun t => hC.span 0 _ fun s _ _ a _ => key (G.B (G.X a)) t)

theorem chi_self (G : Gal V) (v : V) : G.B v (G.X v) = G.B v v / 2 := by
  have hx := G.X_sub v
  have e1 : G.B v v = G.B (G.X v - G.c (G.X v)) (G.X v - G.c (G.X v)) := by rw [hx]
  have e2 : G.B v (G.X v) = G.B (G.X v - G.c (G.X v)) (G.X v) := by rw [hx]
  rw [e1, e2]
  simp only [map_sub, LinearMap.sub_apply]
  rw [G.iso, G.symm (G.c (G.X v)) (G.X v)]
  ring

include hP hd hρB in
/-- `χ(b, v_s) = 0` for the labels `b` of `D` at the time `s - 1` -/
theorem chi_up (v : VVV) (s : ℤ) (x : V) : G.B (G.pd DD (s - 1) x) (G.X (rs ρ v s)) = G.B x (G.X (rs ρ v s)) := by
  have hD := Gal.clu_CL T hP.hB
  have h0 : ∀ c ∈ DD (s - 1), G.B c (G.X (rs ρ v s)) = 0 := by
    intro c hcm
    have := Sup.ext_lin (b := bB) (τ := τB) (w := v.1 s) (S := fun t => s ≤ t ∧ t < s + G.h) (fun q hq => ⟨(v.2.1 s).2 q hq, A_lt hd (v.2.1 s).1 q hq⟩)
      (f := G.B c ∘ₗ G.X ∘ₗ ρ) (g := 0) fun q hq => ?_
    · exact this
    · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [hρB q.1 q.2, G.symm]
      exact hD.van _ _ _ _ hcm (mB hP q) (by linarith [hq.1]) (by linarith [hq.2])
  rw [Gal.pd_apply, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
  intro c hcm
  rw [map_smul, LinearMap.smul_apply, h0 c hcm, smul_zero]

include hP hd hρA in
/-- `χ(u_s, a) = 0` for the labels `a` of `C` at the time `s` -/
theorem chi_dn (u : VVV) (s : ℤ) (x : V) : G.B (rs ρ u s) (G.X (G.pc CC s x)) = G.B (rs ρ u s) (G.X x) := by
  have hC := Gal.clu_CL T hP.hA
  have h0 : ∀ c ∈ CC s, G.B (rs ρ u s) (G.X c) = 0 := by
    intro c hcm
    have := Sup.ext_lin (b := bA) (τ := τA) (w := u.1 s) (S := fun t => s - G.h ≤ t ∧ t < s) (fun q hq => ⟨B_ge hd (u.2.1 s).2 q hq, (u.2.1 s).1 q hq⟩)
      (f := G.B (G.X c) ∘ₗ ρ) (g := 0) fun q hq => ?_
    · rw [G.symm]; exact this
    · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [hρA q.1 q.2]
      exact hC.van _ _ _ _ (mA hP q) hcm hq.2 (by linarith [hq.1])
  rw [Gal.pc_apply, map_sub, map_sub, map_sum, map_sum, Finset.sum_eq_zero, sub_zero]
  intro c hcm
  rw [map_smul, map_smul, h0 c hcm, smul_zero]

/-- the sum over one period does not change under a shift by one -/
theorem per_shift {F : ℤ → ℝ} {L : ℕ} (hF : ∀ s, F (s + L) = F s) : ∑ s ∈ Finset.range L, F ((s : ℤ) - 1) = ∑ s ∈ Finset.range L, F s := by
  have h1 := Finset.sum_range_succ' (fun s : ℕ => F ((s : ℤ) - 1)) L
  have h2 := Finset.sum_range_succ (fun s : ℕ => F ((s : ℤ) - 1)) L
  have h3 : F ((L : ℤ) - 1) = F (((0 : ℕ) : ℤ) - 1) := by
    rw [show (L : ℤ) - 1 = (((0 : ℕ) : ℤ) - 1) + L by push_cast; ring, hF]
  have h4 : ∑ s ∈ Finset.range L, F (((s + 1 : ℕ) : ℤ) - 1) = ∑ s ∈ Finset.range L, F s := Finset.sum_congr rfl fun s _ => by push_cast; rw [add_sub_cancel_right]
  linarith

/-- the form `χ` on the cut sequences: the sum over one period -/
noncomputable def chi (G : Gal V) (x y : ℤ → V) : ℝ := ∑ s ∈ Finset.range (G.h + 2), G.B (x s) (G.X (y s))

include hP hd hρA in
theorem rs_per (w : VVV) (s : ℤ) : rs ρ w (s + ((G.h + 2 : ℕ) : ℤ)) = -G.c (rs ρ w s) := by
  unfold rs
  rw [show s + ((G.h + 2 : ℕ) : ℤ) = s + ((G.h : ℤ) + 2) by push_cast; ring, w.2.2]
  have : ρ ∘ₗ sh = -(G.c ∘ₗ ρ) := bA.ext fun q => by
    obtain ⟨i, m⟩ := q
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [hd.shA, hρA, hρA, T.succ]
  exact LinearMap.congr_fun this (w.1 s)

include hP hd hρA hρB in
/-- `χ(Up u, v) = χ(u, Dn v)` -/
theorem chi_adj (u v : VVV) : chi G (rs ρ (Up hd u)) (rs ρ v) = chi G (rs ρ u) (rs ρ (Dn hd v)) := by
  unfold chi
  have e1 : ∀ s : ℤ, G.B (rs ρ (Up hd u) s) (G.X (rs ρ v s)) = G.B (rs ρ u (s - 1)) (G.X (rs ρ v (s - 1 + 1))) := fun s => by
    rw [rs_up hP hd ρ hρB, Gal.opB_apply, chi_up hP hd ρ hρB, sub_add_cancel]
  have e2 : ∀ s : ℤ, G.B (rs ρ u s) (G.X (rs ρ (Dn hd v) s)) = G.B (rs ρ u s) (G.X (rs ρ v (s + 1))) := fun s => by
    rw [rs_dn hP hd ρ hρA, Gal.opA_apply, chi_dn hP hd ρ hρA]
  refine (Finset.sum_congr rfl fun s _ => e1 _).trans (Eq.trans ?_ (Finset.sum_congr rfl fun s _ => (e2 _).symm))
  refine per_shift (F := fun s : ℤ => G.B (rs ρ u s) (G.X (rs ρ v (s + 1)))) (L := G.h + 2) fun s => ?_
  beta_reduce
  rw [show s + ((G.h + 2 : ℕ) : ℤ) + 1 = (s + 1) + ((G.h + 2 : ℕ) : ℤ) by ring, rs_per hP hd ρ hρA, rs_per hP hd ρ hρA, map_neg, map_neg, map_neg,
    LinearMap.neg_apply, neg_neg, G.cX, G.iso]

include hP hd hρA hρB in
/-- `(1 - q Up)(1 - q Dn) f = diag(c) f` with all `c ≤ 0` has only the solution `f = 0` -/
theorem euler_zero (hpos : ∀ v, v ≠ 0 → 0 < G.B v v) {q : ℝ} {c : ℤ → ℝ} (hc : ∀ s, c s ≤ 0) (f : VVV)
    (hf : ∀ s, rs ρ ((f - q • Dn hd f) - q • Up hd (f - q • Dn hd f)) s = c s • rs ρ f s) : f = 0 := by
  have hnn : ∀ v, 0 ≤ G.B v v := fun v => by
    by_cases h : v = 0
    · rw [h]; simp
    · exact (hpos v h).le
  set g := f - q • Dn hd f with hg
  have l1 : ∀ x y y' : ℤ → V, ∀ r : ℝ, chi G x (y - r • y') = chi G x y - r * chi G x y' := fun x y y' r => by
    unfold chi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp
  have l2 : ∀ x x' y : ℤ → V, ∀ r : ℝ, chi G (x - r • x') y = chi G x y - r * chi G x' y := fun x x' y r => by
    unfold chi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp
  have r1 : ∀ (u v : VVV) (r : ℝ), rs ρ (u - r • v) = rs ρ u - r • rs ρ v := fun u v r => by
    funext s; change ρ (u.1 s - r • v.1 s) = ρ (u.1 s) - r • ρ (v.1 s); rw [map_sub, map_smul]
  have h1 : chi G (rs ρ g) (rs ρ g) = ∑ s ∈ Finset.range (G.h + 2), c s * (G.B (rs ρ f s) (rs ρ f s) / 2) := by
    calc chi G (rs ρ g) (rs ρ g) = chi G (rs ρ g) (rs ρ f - q • rs ρ (Dn hd f)) := by rw [← r1]
      _ = chi G (rs ρ g) (rs ρ f) - q * chi G (rs ρ (Up hd g)) (rs ρ f) := by rw [l1, chi_adj hP hd ρ hρA hρB]
      _ = chi G (rs ρ (g - q • Up hd g)) (rs ρ f) := by rw [r1 g (Up hd g) q, l2]
      _ = _ := Finset.sum_congr rfl fun s _ => by rw [hf, map_smul, LinearMap.smul_apply, chi_self, smul_eq_mul]
  have h2 : chi G (rs ρ g) (rs ρ g) = ∑ s ∈ Finset.range (G.h + 2), G.B (rs ρ g s) (rs ρ g s) / 2 := Finset.sum_congr rfl fun s _ => chi_self G _
  have h3 : ∑ s ∈ Finset.range (G.h + 2), c s * (G.B (rs ρ f s) (rs ρ f s) / 2) ≤ 0 :=
    Finset.sum_nonpos fun s _ => mul_nonpos_of_nonpos_of_nonneg (hc _) (by have := hnn (rs ρ f s); linarith)
  have h4 : ∀ s ∈ Finset.range (G.h + 2), G.B (rs ρ g s) (rs ρ g s) / 2 = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun s _ => by have := hnn (rs ρ g s); linarith).mp (le_antisymm (by linarith) ?_)
    exact Finset.sum_nonneg fun s _ => by have := hnn (rs ρ g s); linarith
  have hper : ∀ s : ℤ, G.B (rs ρ g (s + ((G.h + 2 : ℕ) : ℤ))) (rs ρ g (s + ((G.h + 2 : ℕ) : ℤ))) = G.B (rs ρ g s) (rs ρ g s) := fun s => by
    rw [rs_per hP hd ρ hρA, map_neg, map_neg, LinearMap.neg_apply, neg_neg, G.iso]
  have hg0 : g = 0 := by
    refine rs_inj hP hd ρ hρA g (funext fun s => ?_)
    by_contra h
    have h5 := hpos _ h
    have hL : (0 : ℤ) < ((G.h + 2 : ℕ) : ℤ) := by positivity
    have h6 : G.B (rs ρ g s) (rs ρ g s) = G.B (rs ρ g (s % ((G.h + 2 : ℕ) : ℤ))) (rs ρ g (s % ((G.h + 2 : ℕ) : ℤ))) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv s ((G.h + 2 : ℕ) : ℤ), mul_comm ((G.h + 2 : ℕ) : ℤ) (s / _)]
      exact SIGNCLK.per_mul (m := fun s : ℤ => G.B (rs ρ g s) (rs ρ g s)) hper _ _
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = s % ((G.h + 2 : ℕ) : ℤ) := ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg s hL.ne')⟩
    have h7 := h4 n (Finset.mem_range.mpr (by have := Int.emod_lt_of_pos s hL; omega))
    rw [h6, ← hn] at h5
    linarith
  obtain ⟨n, hn⟩ := Dn_nil hd
  have h8 : f = q • Dn hd f := sub_eq_zero.mp hg0
  have h9 : ∀ n : ℕ, f = q ^ n • (Dn hd ^ n) f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [ih, h8]
      rw [map_smul, smul_smul, ← pow_succ, pow_succ (Dn hd), Module.End.mul_apply]
  rw [h9 n, hn, LinearMap.zero_apply, smul_zero]

end Grow

end PHASELAW

namespace PHASELAW

open Module FANCHAR SIGNCLK CLKCHAR

section Abs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]
variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)

local notation "τA" => tm α ((h : ℤ) + 2)
local notation "τB" => tm β ((h : ℤ) + 2)
local notation "VVV" => VV bA bB α β h sh

variable {m : ℤ → ℝ} (hm : ∀ s, m (s + ((h : ℤ) + 2)) = m s) {G : Matrix ι ι ℝ} {κ : ι → ι → ℤ}

/-- the coefficients of `cL S`: the matrix `p(t_a + 1, t_b + 1) G_ab` -/
theorem cS_coef (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) (i j : ι) :
    cL (SS hd hm (Pi.single j 1)) i = vbr m (α i + 1) (β j - (α i + κ i j * ((h : ℤ) + 2))).toNat * G i j := by
  have c1 : ∀ k : ℕ, bA.repr ((zz hd k (Pi.single j 1)).1 (α i + 1)) (i, 0) = if ((k + 1 : ℕ) : ℤ) = β j - (α i + κ i j * ((h : ℤ) + 2)) then G i j else 0 := fun k => by
    rw [zz_apply, repr_tr, ite_eq_left (show tm α ((h : ℤ) + 2) (i, 0) < α i + 1 by simp [tm]), show α i + 1 + (k : ℤ) = α i + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    exact insc (α := α) (β := β) (h := h) hG i j _
  change bA.repr ((SS hd hm (Pi.single j 1)).1 (α i + 1)) (i, 0) = _
  rw [SS_apply, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, c1, smul_eq_mul]
  by_cases h0 : G i j = 0
  · rw [h0]; simp
  have hb := hd.BA (j, 0) (i, κ i j) (by rw [hG]; simpa using h0)
  simp only [tm, zero_mul, add_zero] at hb
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = β j - (α i + κ i j * ((h : ℤ) + 2)) := ⟨(β j - (α i + κ i j * ((h : ℤ) + 2))).toNat, by rw [Int.toNat_of_nonneg]; linarith [hb.1]⟩
  have hnh : n < h + 2 := by
    have : (n : ℤ) ≤ h := by rw [hn]; linarith [hb.2]
    omega
  rw [← hn, Int.toNat_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [show vbr m (α i + 1) 0 = 0 from rfl, zero_mul]
    exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right, mul_zero]; omega
  · rw [Finset.sum_eq_single (n - 1)]
    · rw [ite_eq_left (by omega), show n - 1 + 1 = n by omega]
    · intro k _ hk
      rw [ite_eq_right, mul_zero]; omega
    · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh

include hm in
/-- if the relation has only the solution 0, then the determinant is not 0 -/
theorem det_ne_of_inj [Module.Finite ℝ VVV] (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) (k : ℝ)
    (hinj : ∀ f : VVV, (∀ s, m s • f.1 s + k • (f.1 s - (Up hd (Dn hd f)).1 s) - ((Up hd f).1 s + (Dn hd f).1 s) = 0) → f = 0) :
    (Matrix.of fun i j => (vbr m (α i) (β j + 1 - (α i + κ i j * ((h : ℤ) + 2))).toNat
      + k * vbr m (α i + 1) (β j - (α i + κ i j * ((h : ℤ) + 2))).toNat) * G i j).det ≠ 0 := by
  intro h0
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy0
  have e : ∀ i, PP bA bB hd m y i + k * cL (SS hd hm y) i = 0 := fun i => by
    have h1 := congrFun hy i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [← h1]
    have hy' : y = ∑ j, y j • (Pi.single j 1 : ι → ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy', map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, PP_coef hd hG, cS_coef hd hm hG, Matrix.of_apply, smul_eq_mul, smul_eq_mul]
    ring
  have e' : PP bA bB hd m y = -(k • cL (SS hd hm y)) := by
    funext i; rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; linarith [e i]
  obtain ⟨r1, -, r3, -⟩ := rel hd
  set f := SS hd hm y with hf
  have hf0 : f = 0 := by
    refine hinj f fun s => ?_
    have q1 := rel1 hd hm y
    rw [e', map_neg, map_smul, ← hf, show bL hd (cL f) = f - Up hd (Dn hd f) from eq_sub_of_add_eq' (r1 f)] at q1
    have q2 := congrFun (congrArg Subtype.val q1) s
    change m s • f.1 s - ((Up hd f).1 s + (Dn hd f).1 s) = -(k • (f.1 s - (Up hd (Dn hd f)).1 s)) at q2
    rw [add_sub_right_comm, q2, neg_add_cancel]
  have q3 := rel2 hd hm y
  rw [e', ← hf, hf0] at q3
  simpa using q3.symm

end Abs

end PHASELAW

namespace PHASELAW

open Module SGAL FANCHAR SIGNCLK

/-- the data of the two costs for a real `k`: `f2 = f1 + k f1(t+1)` and `f2 + k f2(t-1) = ν f1` -/
structure Prof {V : Type*} [AddCommGroup V] [Module ℝ V] (G : Gal V) (f0 f1 f2 : ℤ → ℤ → V → ℝ) (k ν δ K0 : ℝ) : Prop where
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

section Grow
variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V} [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {T : Deck G} {lev : V → ℤ} {a b : ι → V} {Gm : Matrix ι ι ℝ} (hP : Gal.Pair T lev a b Gm)
variable {H : Type} [AddCommGroup H] [Module ℝ H] {bA bB : Basis (ι × ℤ) ℝ H} {sh : H →ₗ[ℝ] H}
variable (hd : Dat bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh)
variable (ρ : H →ₗ[ℝ] V) (hρA : ∀ i m, ρ (bA (i, m)) = T.f m (a i)) (hρB : ∀ j m, ρ (bB (j, m)) = T.f m (b j))

local notation "CC" => CL T (Finset.univ.image a) lev
local notation "DD" => CL T (Finset.univ.image b) lev
local notation "VVV" => VV bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh

variable {f0 f1 f2 : ℤ → ℤ → V → ℝ} {m0 δ0 Δ0 δ K0 ν k : ℝ} {m : ℤ → ℝ}

theorem neg_aux {X : Type*} [AddCommGroup X] [Module ℝ X] (k : ℝ) (x y : X) : x - (-k) • y = x + k • y := by rw [neg_smul, sub_neg_eq_add]

/-- the factorised form of the relation -/
theorem fac {f : VVV} (hf : ∀ s, m s • f.1 s + k • (f.1 s - (Up hd (Dn hd f)).1 s) - ((Up hd f).1 s + (Dn hd f).1 s) = 0) (s : ℤ) :
    ((f + k • Dn hd f) + k • Up hd (f + k • Dn hd f)).1 s = (1 + k * m s + k ^ 2) • f.1 s := by
  have e : ((f + k • Dn hd f) + k • Up hd (f + k • Dn hd f)).1 s = f.1 s + k • (Dn hd f).1 s + k • ((Up hd f).1 s + k • (Up hd (Dn hd f)).1 s) := by
    rw [map_add, map_smul]; rfl
  rw [e]
  linear_combination (norm := module) (-k) • hf s

include hP hρA hρB in

theorem inj_pos (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (hp : Prof G f0 f1 f2 k ν δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (hk : 0 ≤ k)
    {d0 : ℝ} (hd0 : ν < d0) (hm : ∀ s, d0 ≤ 1 + k * m s + k ^ 2) (f : VVV)
    (hf : ∀ s, m s • f.1 s + k • (f.1 s - (Up hd (Dn hd f)).1 s) - ((Up hd f).1 s + (Dn hd f).1 s) = 0) : f = 0 := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hd00 : 0 < d0 := hp.hν.trans hd0
  have hdp : ∀ s, 0 < 1 + k * m s + k ^ 2 := fun s => hd00.trans_le (hm s)
  let c : ℤ → ℝ := fun s => (1 + k * m s + k ^ 2)⁻¹
  refine fix_zero hP hd ρ hρA hρB hcov hc hp.hK hp.cmp hp.hδ hp.lo Φ hΦ (Q := dia c * FUSSK.opN G CC DD k) (N := 1) (θ := d0⁻¹ * ν) ?_
    (mul_nonneg (inv_nonneg.2 hd00.le) hp.hν.le) (by rw [inv_mul_lt_iff₀ hd00, mul_one]; exact hd0) (fun x w hx => ?_) f ?_
  · intro t x y h
    rw [Module.End.mul_apply, Module.End.mul_apply, dia_apply, dia_apply]
    congr 1
    have := FUSSK.opN_local (G := G) (C := CC) (D := DD) (k := k) 1 t x y (by simpa using h)
    simpa using this
  · rw [Module.End.mul_apply, mul_assoc]
    refine TG.dia (fun t s a h1 h2 h3 => hp.hδ.le.trans (hp.lo t s a h1 h2 h3)) (fun t => ?_) ?_
    · rw [abs_of_nonneg (inv_nonneg.2 (hdp t).le)]
      exact inv_anti₀ hd00 (hm t)
    · rw [FUSSK.opN_apply]
      exact FUSSK.stepB hcov hC hD hk hp.sl1 hp.lo0 (fun t s a _ _ _ => (hp.e2 t s a).le)
        (FUSSK.stepA hcov hC hD hk hp.hν.le hp.sl2 hp.hi0 (fun t s a _ _ _ => (hp.e1 t s a).le) hx)
  · have h1 := FUSSK.rs_PP hP hd ρ hρA hρB k 1 f
    rw [pow_one, pow_one] at h1
    rw [Module.End.mul_apply, ← h1]
    funext s
    rw [dia_apply]
    change c s • ρ (((f + k • Dn hd f) + k • Up hd (f + k • Dn hd f)).1 s) = ρ (f.1 s)
    rw [fac hd hf, map_smul, smul_smul, inv_mul_cancel₀ (hdp s).ne', one_smul]

include hP hρA hρB in

theorem inj_zero (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ)
    {d0 : ℝ} (hd0 : m0 < d0) (hm : ∀ s, d0 ≤ m s) (f : VVV)
    (hf : ∀ s, m s • f.1 s + (0 : ℝ) • (f.1 s - (Up hd (Dn hd f)).1 s) - ((Up hd f).1 s + (Dn hd f).1 s) = 0) : f = 0 := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hd00 : 0 < d0 := hc.m0_nonneg.trans_lt hd0
  have hdp : ∀ s, 0 < m s := fun s => hd00.trans_le (hm s)
  let c : ℤ → ℝ := fun s => (m s)⁻¹
  refine fix_zero hP hd ρ hρA hρB hcov hc zero_le_one (f1 := f0) (fun t s a _ _ _ => by rw [one_mul]) hc.δpos hc.lo Φ hΦ
    (Q := dia c * (G.opA CC + G.opB DD)) (N := 1) (θ := d0⁻¹ * m0) ?_
    (mul_nonneg (inv_nonneg.2 hd00.le) hc.m0_nonneg) (by rw [inv_mul_lt_iff₀ hd00, mul_one]; exact hd0) (fun x w hx => ?_) f ?_
  · intro t x y h
    rw [Module.End.mul_apply, Module.End.mul_apply, dia_apply, dia_apply, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply, Pi.add_apply,
      Gal.opA_apply, Gal.opA_apply, Gal.opB_apply, Gal.opB_apply, h (t + 1) (by push_cast; omega) (by push_cast; omega), h (t - 1) (by push_cast; omega) (by push_cast; omega)]
  · obtain ⟨u, v, hu, hv, huv⟩ := hx.step hcov hC hD hc
    rw [Module.End.mul_apply, mul_assoc]
    refine TG.dia (fun t s a h1 h2 h3 => hc.δpos.le.trans (hc.lo t s a h1 h2 h3)) (fun t => ?_) ?_
    · rw [abs_of_nonneg (inv_nonneg.2 (hdp t).le)]
      exact inv_anti₀ hd00 (hm t)
    · rw [LinearMap.add_apply]
      exact Gal.TG.mono _ _ _ (Gal.TG.add _ _ _ _ hu hv) huv
  · rw [Module.End.mul_apply, LinearMap.add_apply, ← rs_dn hP hd ρ hρA, ← rs_up hP hd ρ hρB]
    funext s
    rw [dia_apply, Pi.add_apply]
    change c s • (ρ ((Dn hd f).1 s) + ρ ((Up hd f).1 s)) = ρ (f.1 s)
    have h1 := hf s
    rw [zero_smul, add_zero, sub_eq_zero] at h1
    rw [← map_add, add_comm, ← h1, map_smul, smul_smul, inv_mul_cancel₀ (hdp s).ne', one_smul]

include hP hρA hρB in
/-- `k = -q < 0`, the numbers `1 - q m + q²` have an absolute value below `ν` -/
theorem inj_neg (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (hp : Prof G f0 f1 f2 k ν δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (hk : k ≤ 0)
    {c0 : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 < ν) (hm : ∀ s, |1 + k * m s + k ^ 2| ≤ c0) (f : VVV)
    (hf : ∀ s, m s • f.1 s + k • (f.1 s - (Up hd (Dn hd f)).1 s) - ((Up hd f).1 s + (Dn hd f).1 s) = 0) : f = 0 := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hlow : T3LOW.Low G f0 f1 f2 (-k) ν δ K0 := by
    refine ⟨by linarith, hp.hν, hp.hδ, hp.hK, hp.sl1, hp.sl2, hp.hi0, hp.lo0, fun t s a h1 h2 h3 => ?_, fun t s a h1 h2 h3 => ?_,
      fun t s a h1 h2 h3 => ?_, fun t s a h1 h2 h3 => ?_, hp.lo, hp.cmp⟩
    · have := mul_nonneg (neg_nonneg.2 hk) (hp.n1 t s a h1 h2 h3)
      linarith [hp.e2 t s a]
    · linarith [hp.e2 t s a]
    · have := mul_nonneg (neg_nonneg.2 hk) (hp.n2 t s a h1 h2 h3)
      linarith [hp.e1 t s a]
    · linarith [hp.e1 t s a]
  obtain ⟨n1, hn1⟩ := Dn_nil hd
  obtain ⟨n2, hn2⟩ := Up_nil hd
  set N := n1 + n2 with hN
  have z1 : (Dn hd : Module.End ℝ VVV) ^ (N + 1) = 0 := by rw [show N + 1 = n1 + (n2 + 1) by omega, pow_add, hn1, zero_mul]
  have z2 : (Up hd : Module.End ℝ VVV) ^ (N + 1) = 0 := by rw [show N + 1 = n2 + (n1 + 1) by omega, pow_add, hn2, zero_mul]
  let c : ℤ → ℝ := fun s => 1 + k * m s + k ^ 2
  refine fix_zero hP hd ρ hρA hρB hcov hc hp.hK hp.cmp hp.hδ hp.lo Φ hΦ (Q := T3LOW.opR G CC DD (-k) N * dia c) (N := N) (θ := ν⁻¹ * c0) ?_
    (mul_nonneg (inv_nonneg.2 hp.hν.le) hc0) (by rw [inv_mul_lt_iff₀ hp.hν, mul_one]; exact hc1) (fun x w hx => ?_) f ?_
  · intro t x y h
    rw [Module.End.mul_apply, Module.End.mul_apply]
    have := T3LOW.opR_local (G := G) (C := CC) (D := DD) (κ := -k) N 1 t (dia c x) (dia c y) (fun u h1 h2 => by
      rw [Nat.cast_one, one_mul] at h1 h2
      rw [dia_apply, dia_apply, h u h1 h2])
    simpa using this
  · rw [Module.End.mul_apply, mul_assoc]
    exact SC.map (inv_nonneg.2 hp.hν.le) (fun x w hx => SC.of (T3LOW.opR_step hcov hC hD hlow N hx))
      (TG.dia (fun t s a h1 h2 h3 => hp.hδ.le.trans (hp.lo t s a h1 h2 h3)) hm hx)
  · have h1 : dia c (rs ρ f) = rs ρ ((f + k • Dn hd f) + k • Up hd (f + k • Dn hd f)) := by
      funext s
      rw [dia_apply]
      change c s • ρ (f.1 s) = ρ (((f + k • Dn hd f) + k • Up hd (f + k • Dn hd f)).1 s)
      rw [fac hd hf, map_smul]
    have h2 := T3LOW.rs_RR hP hd ρ hρA hρB (-k) N 1 ((f + k • Dn hd f) + k • Up hd (f + k • Dn hd f))
    rw [pow_one, pow_one] at h2
    rw [Module.End.mul_apply, h1, ← h2]
    congr 1
    unfold T3LOW.RR
    rw [Module.End.mul_apply]
    have e1 : (f + k • Dn hd f) + k • Up hd (f + k • Dn hd f) = (f + k • Dn hd f) - (-k) • (Up hd : Module.End ℝ VVV) (f + k • Dn hd f) :=
      (neg_aux k _ _).symm
    have e2 : f + k • Dn hd f = f - (-k) • (Dn hd : Module.End ℝ VVV) f := (neg_aux k _ _).symm
    rw [e1, T3LOW.gsum_inv z2, e2, T3LOW.gsum_inv z1]

include hP hρA hρB in
/-- `k < 0`, all numbers `1 + k m + k²` are at most 0 -/
theorem inj_far (hpos : ∀ v, v ≠ 0 → 0 < G.B v v) (hm : ∀ s, 1 + k * m s + k ^ 2 ≤ 0) (f : VVV)
    (hf : ∀ s, m s • f.1 s + k • (f.1 s - (Up hd (Dn hd f)).1 s) - ((Up hd f).1 s + (Dn hd f).1 s) = 0) : f = 0 := by
  refine euler_zero hP hd ρ hρA hρB hpos (q := -k) hm f fun s => ?_
  have e : (f - (-k) • Dn hd f) - (-k) • Up hd (f - (-k) • Dn hd f) = (f + k • Dn hd f) + k • Up hd (f + k • Dn hd f) := by
    have h1 : f - (-k) • Dn hd f = f + k • Dn hd f := neg_aux k _ _
    rw [h1]; exact neg_aux k _ _
  rw [e]
  change ρ (((f + k • Dn hd f) + k • Up hd (f + k • Dn hd f)).1 s) = _ • ρ (f.1 s)
  rw [fac hd hf, map_smul]

end Grow

end PHASELAW

namespace PHASELAW

/-- `[j]_x = S_{j-1}(x)`; for `x = 2 cos θ` it is `sin(jθ)/sin θ` -/
noncomputable def br (x : ℝ) (j : ℤ) : ℝ := (Polynomial.Chebyshev.S ℝ (j - 1)).eval x

theorem br_rec (x : ℝ) (j : ℤ) : br x (j - 1) + br x (j + 1) = x * br x j := by
  unfold br
  have h := Polynomial.Chebyshev.S_add_one ℝ (j - 1)
  rw [show j + 1 - 1 = j - 1 + 1 by ring, h]
  simp

theorem br_zero (x : ℝ) : br x 0 = 0 := by
  unfold br; rw [show (0 : ℤ) - 1 = -1 by ring, Polynomial.Chebyshev.S_neg_one]; simp

theorem br_one (x : ℝ) : br x 1 = 1 := by
  unfold br; rw [sub_self, Polynomial.Chebyshev.S_zero]; simp

theorem br_step (x : ℝ) (n : ℕ) : br x ((n : ℤ) + 2) = x * br x ((n : ℤ) + 1) - br x n := by
  have := br_rec x ((n : ℤ) + 1)
  rw [add_sub_cancel_right, show (n : ℤ) + 1 + 1 = n + 2 by ring] at this
  linarith

theorem br_sin (θ : ℝ) (j : ℤ) : br (2 * Real.cos θ) j * Real.sin θ = Real.sin (j * θ) := by
  unfold br
  rw [Polynomial.Chebyshev.S_two_mul_real_cos]
  push_cast; congr 1; ring

theorem br_cont (j : ℤ) : Continuous fun x => br x j := (Polynomial.Chebyshev.S ℝ (j - 1)).continuous

/-- from 2 on the brackets grow by at least 1 -/
theorem br_two {x : ℝ} (hx : 2 ≤ x) (n : ℕ) : 0 ≤ br x n ∧ br x n + 1 ≤ br x ((n : ℤ) + 1) := by
  induction n with
  | zero => simp [br_zero, br_one]
  | succ n ih =>
    have h := br_step x n
    push_cast
    rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, h]
    have h1 : 0 ≤ br x ((n : ℤ) + 1) := by linarith [ih.1, ih.2]
    exact ⟨h1, by nlinarith [ih.1, ih.2]⟩

section Mu
variable {h : ℕ} (h2 : 2 ≤ h) {k μ x : ℝ}

include h2 in
/-- the brackets of the numbers `1, …, h` are positive above `2 cos(π/h)` -/
theorem br_pos (hx : 2 * Real.cos (Real.pi / h) < x) {j : ℤ} (h1 : 1 ≤ j) (hj : j ≤ h) : 0 < br x j := by
  have hpi := Real.pi_pos
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hh : (0 : ℝ) < h := by linarith
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have j2 : (j : ℝ) ≤ h := by exact_mod_cast hj
  rcases lt_or_ge x 2 with hlt | hge
  · have c1 : 0 ≤ Real.pi / h := by positivity
    have c0 : 0 ≤ Real.cos (Real.pi / h) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (div_le_div_of_nonneg_left hpi.le (by norm_num) h2r)
    have hx0 : 0 < x := by linarith
    set θ := Real.arccos (x / 2) with hθ
    have e : x = 2 * Real.cos θ := by rw [hθ, Real.cos_arccos (by linarith) (by linarith)]; ring
    have t0 : 0 < θ := Real.arccos_pos.2 (by linarith)
    have t1 : θ < Real.pi / h := by
      by_contra hn
      rw [not_lt] at hn
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / h) (Real.arccos_le_pi (x / 2)) hn
      rw [← hθ] at this
      linarith
    rw [lt_div_iff₀ hh] at t1
    have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi t0 (by nlinarith)
    have s1 : 0 < Real.sin (j * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [← br_sin, ← e] at s1
    exact pos_of_mul_pos_left s1 s0.le
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have := br_two hge n
    linarith [this.1, this.2]

/-- the polynomial `[h+1]_x + k [h]_x` -/
noncomputable def Pk (h : ℕ) (k x : ℝ) : ℝ := br x ((h : ℤ) + 1) + k * br x h

theorem Pk_eq (h : ℕ) (k x : ℝ) : (Polynomial.Chebyshev.S ℝ (h : ℤ)).eval x + k * (Polynomial.Chebyshev.S ℝ ((h : ℤ) - 1)).eval x = Pk h k x := by
  unfold Pk br; rw [add_sub_cancel_right]

theorem Pk_cont (h : ℕ) (k : ℝ) : Continuous (Pk h k) := (br_cont _).add (continuous_const.mul (br_cont _))

include h2 in
theorem Pk_low : Pk h k (2 * Real.cos (Real.pi / h)) = -1 := by
  have hpi := Real.pi_pos
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hh : (0 : ℝ) < h := by linarith
  have s0 : 0 < Real.sin (Real.pi / h) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by linarith))
  have e1 := br_sin (Real.pi / h) h
  have e2 := br_sin (Real.pi / h) ((h : ℤ) + 1)
  push_cast at e1 e2
  rw [mul_div_cancel₀ _ hh.ne', Real.sin_pi] at e1
  rw [add_mul, one_mul, mul_div_cancel₀ _ hh.ne', Real.sin_add, Real.sin_pi, Real.cos_pi, zero_mul, zero_add] at e2
  unfold Pk
  rw [(mul_eq_zero.1 e1).resolve_right s0.ne', mul_zero, add_zero]
  exact mul_right_cancel₀ s0.ne' (by rw [e2])

include h2 in
theorem Pk_high (hx : 2 + |k| ≤ x) : 0 < Pk h k x := by
  have h3 : 2 ≤ x := by linarith [abs_nonneg k]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, h = n + 1 := ⟨h - 1, by omega⟩
  have q := br_two h3 n
  have s := br_step x n
  have hb : 0 < br x ((n : ℤ) + 1) := by linarith [q.1, q.2]
  have := neg_abs_le k
  unfold Pk
  push_cast
  rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, s]
  nlinarith [mul_nonneg (show 0 ≤ x - 2 - |k| by linarith) hb.le, mul_nonneg (show 0 ≤ k + |k| by linarith) hb.le]

include h2 in
/-- for every real `k` the number `μ(k)` exists -/
theorem mu_exists (k : ℝ) : ∃ μ, IsMu h k μ := by
  have hle : 2 * Real.cos (Real.pi / h) ≤ 2 + |k| := by linarith [Real.cos_le_one (Real.pi / h), abs_nonneg k]
  have hz : Set.Nonempty {x : ℝ | (Polynomial.Chebyshev.S ℝ (h : ℤ)).eval x + k * (Polynomial.Chebyshev.S ℝ ((h : ℤ) - 1)).eval x = 0} := by
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc hle (Pk_cont h k).continuousOn ⟨by rw [Pk_low h2]; norm_num, (Pk_high h2 le_rfl).le⟩
    exact ⟨z, by rw [Set.mem_ofPred_eq, Pk_eq]; exact hz⟩
  have hb : BddAbove {x : ℝ | (Polynomial.Chebyshev.S ℝ (h : ℤ)).eval x + k * (Polynomial.Chebyshev.S ℝ ((h : ℤ) - 1)).eval x = 0} := by
    refine ⟨2 + |k|, fun x hx => ?_⟩
    rw [Set.mem_ofPred_eq, Pk_eq] at hx
    by_contra hn
    have := Pk_high h2 (k := k) (not_le.1 hn).le
    linarith
  have hc : IsClosed {x : ℝ | (Polynomial.Chebyshev.S ℝ (h : ℤ)).eval x + k * (Polynomial.Chebyshev.S ℝ ((h : ℤ) - 1)).eval x = 0} := by
    simp only [Pk_eq]
    exact isClosed_eq (Pk_cont h k) continuous_const
  exact ⟨sSup _, hc.csSup_mem hz hb, fun x hx => le_csSup hb hx⟩

variable (hμ : IsMu h k μ)

include hμ in
theorem mu_zero : Pk h k μ = 0 := by have := hμ.1; rwa [Set.mem_ofPred_eq, Pk_eq] at this

include h2 hμ in
theorem mu_low : 2 * Real.cos (Real.pi / h) < μ := by
  have hle : 2 * Real.cos (Real.pi / h) ≤ 2 + |k| := by linarith [Real.cos_le_one (Real.pi / h), abs_nonneg k]
  obtain ⟨z, hz1, hz⟩ := intermediate_value_Icc hle (Pk_cont h k).continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [Pk_low h2]; norm_num, (Pk_high h2 le_rfl).le⟩)
  have h3 : z ≤ μ := hμ.2 (by rw [Set.mem_ofPred_eq, Pk_eq]; exact hz)
  refine lt_of_lt_of_le (lt_of_le_of_ne hz1.1 fun h4 => ?_) h3
  rw [← h4, Pk_low h2] at hz
  norm_num at hz

/-- `[n+1]_x [n]_μ - [n]_x [n+1]_μ = (x - μ) Σ_{j ≤ n} [j]_x [j]_μ` -/
theorem darboux (x μ : ℝ) (n : ℕ) : br x ((n : ℤ) + 1) * br μ n - br x n * br μ ((n : ℤ) + 1) = (x - μ) * ∑ j ∈ Finset.range (n + 1), br x j * br μ j := by
  induction n with
  | zero => simp [br_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    push_cast
    rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, br_step, br_step]
    ring

include h2 hμ in
/-- above `2 cos(π/h)` the number `[h+1]_x + k [h]_x` is positive exactly for `x > μ(k)` -/
theorem Pk_pos_iff (hx : 2 * Real.cos (Real.pi / h) < x) : 0 < Pk h k x ↔ μ < x := by
  have hl := mu_low h2 hμ
  have b1 := br_pos h2 hl (j := h) (by omega) le_rfl
  have hz := mu_zero hμ
  have d := darboux x μ h
  have hS : 0 < ∑ j ∈ Finset.range (h + 1), br x j * br μ j := by
    refine Finset.sum_pos' (fun j hj => ?_) ⟨1, Finset.mem_range.2 (by omega), by push_cast; rw [br_one, br_one]; norm_num⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [br_zero]
    · have := Finset.mem_range.1 hj
      exact (mul_pos (br_pos h2 hx (by omega) (by omega)) (br_pos h2 hl (by omega) (by omega))).le
  have e : Pk h k x * br μ h = (x - μ) * ∑ j ∈ Finset.range (h + 1), br x j * br μ j := by
    rw [← d]; unfold Pk at hz ⊢
    linear_combination (br x h) * hz
  constructor
  · intro hp
    have h3 : 0 < (x - μ) * ∑ j ∈ Finset.range (h + 1), br x j * br μ j := by rw [← e]; exact mul_pos hp b1
    linarith [pos_of_mul_pos_left h3 hS.le]
  · intro hp
    have h3 : 0 < Pk h k x * br μ h := by rw [e]; exact mul_pos (by linarith) hS
    exact pos_of_mul_pos_left h3 b1.le

include hμ in
theorem mu_ge (hx : Pk h k x = 0) : x ≤ μ := hμ.2 (by rw [Set.mem_ofPred_eq, Pk_eq]; exact hx)

/-- the value at `q + 1/q` -/
theorem br_q {q : ℝ} (hq : q ≠ 0) (n : ℕ) : br (q + 1 / q) ((n : ℤ) + 1) - q * br (q + 1 / q) n = (1 / q) ^ n := by
  induction n with
  | zero => simp [br_zero, br_one]
  | succ n ih =>
    push_cast
    rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, br_step, pow_succ, ← ih]
    field_simp
    ring

include h2 in
/-- `μ(-q) < q + 1/q` -/
theorem mu_lt_q {q : ℝ} (hq : 0 < q) (hμ : IsMu h (-q) μ) : μ < q + 1 / q := by
  have h3 : 2 ≤ q + 1 / q := by
    have : q + 1 / q - 2 = (q - 1) ^ 2 / q := by field_simp; ring
    have := div_nonneg (sq_nonneg (q - 1)) hq.le
    linarith
  have hpi := Real.pi_pos
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hc : Real.cos (Real.pi / h) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (div_le_self hpi.le (by linarith)) (by positivity)
  refine (Pk_pos_iff h2 hμ (by linarith)).1 ?_
  have := br_q hq.ne' h
  unfold Pk
  rw [neg_mul, ← sub_eq_add_neg, this]
  positivity

include h2 hμ in
/-- `(1 + k μ + k²) [h]_μ² = 1` -/
theorem mu_nu : (1 + k * μ + k ^ 2) * br μ h ^ 2 = 1 := by
  have h1 := congrArg (Polynomial.eval μ) (Polynomial.Chebyshev.S_sq_add_S_sq ℝ ((h : ℤ) - 1))
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one] at h1
  have hz := mu_zero hμ
  unfold Pk at hz
  have e1 : (Polynomial.Chebyshev.S ℝ ((h : ℤ) - 1)).eval μ = br μ h := rfl
  have e2 : (Polynomial.Chebyshev.S ℝ ((h : ℤ) - 1 + 1)).eval μ = br μ ((h : ℤ) + 1) := by unfold br; congr 2; ring
  rw [e1, e2] at h1
  have e3 : br μ ((h : ℤ) + 1) = -k * br μ h := by linarith
  rw [e3] at h1
  linear_combination h1

include h2 hμ in
theorem mu_nu_pos : 0 < 1 + k * μ + k ^ 2 := by
  have h1 := mu_nu h2 hμ
  by_contra hn
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (sq_nonneg (br μ h))
  linarith

/-- the profile of the second cost -/
noncomputable def g2 (k μ : ℝ) (j : ℤ) : ℝ := br μ j + k * br μ (j - 1)

theorem g2_rec (k μ : ℝ) (j : ℤ) : g2 k μ (j - 1) + g2 k μ (j + 1) = μ * g2 k μ j := by
  have h1 := br_rec μ j
  have h2 := br_rec μ (j - 1)
  rw [sub_add_cancel] at h2
  unfold g2
  rw [add_sub_cancel_right]
  linear_combination h1 + k * h2

include h2 hμ in
/-- the reflection of the second profile: `g2(j) [h] = [h + 1 - j]` -/
theorem g2_refl (n : ℕ) : g2 k μ n * br μ h = br μ ((h : ℤ) + 1 - n) ∧ g2 k μ ((n : ℤ) + 1) * br μ h = br μ ((h : ℤ) - n) := by
  have hz := mu_zero hμ
  unfold Pk at hz
  induction n with
  | zero =>
    have h3 : br μ (-1) = -1 := by
      have := br_rec μ 0
      rw [show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring, br_zero, br_one] at this
      linarith
    unfold g2
    constructor
    · rw [Nat.cast_zero, zero_sub, sub_zero, br_zero, h3]
      linear_combination -hz
    · rw [Nat.cast_zero, zero_add, sub_self, sub_zero, br_zero, br_one]; ring
  | succ n ih =>
    have h3 := g2_rec k μ ((n : ℤ) + 1)
    have h4 := br_rec μ ((h : ℤ) - n)
    rw [add_sub_cancel_right] at h3
    push_cast
    refine ⟨by rw [ih.2]; congr 1; ring, ?_⟩
    rw [show (h : ℤ) - (n + 1) = h - n - 1 by ring]
    rw [show (h : ℤ) - n + 1 = h + 1 - n by ring] at h4
    linear_combination br μ h * h3 - ih.1 - h4 + μ * ih.2

include h2 hμ in
theorem g2_nonneg {j : ℤ} (h1 : 1 ≤ j) (hj : j ≤ h + 1) : 0 ≤ g2 k μ j := by
  have hl := mu_low h2 hμ
  have b1 := br_pos h2 hl (j := h) (by omega) le_rfl
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
  have h3 := (g2_refl h2 hμ n).1
  have h4 : 0 ≤ br μ ((h : ℤ) + 1 - n) := by
    rcases eq_or_lt_of_le hj with e | e
    · rw [e, sub_self, br_zero]
    · exact (br_pos h2 hl (by omega) (by omega)).le
  rw [← h3] at h4
  exact nonneg_of_mul_nonneg_left h4 b1

end Mu

end PHASELAW

namespace PHASELAW

open Finset SGINST FUSSK
open F1 F16 F74

section Costs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- the two costs have all properties of the contraction, for every real `k` -/
theorem prof {k μ : ℝ} (hμ : IsMu χ.order k μ) :
    ∃ (v v' : B → ℝ) (m0 δ0 Δ0 δ K0 : ℝ), SGAL.Cost (gal cs χ hM) (clk cs χ v') m0 δ0 Δ0 ∧
      Prof (gal cs χ hM) (clk cs χ v') (cst cs χ v (br μ)) (cst cs χ v (g2 k μ)) k (1 + k * μ + k ^ 2) δ K0 := by
  classical
  obtain ⟨v, hv, hper⟩ := perron cs χ hM
  have hclk := clock cs χ hM
  have : Nonempty B := hM.1
  have h2 : 2 ≤ χ.order := two_le_order cs χ hM
  have hl := mu_low h2 hμ
  have hcos : Real.cos (Real.pi / (χ.order : ℝ)) ≤ μ / 2 := by linarith
  have p1 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 < br μ j := fun j a b => br_pos h2 hl a b
  have p2 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order + 1 → 0 ≤ g2 k μ j := fun j a b => g2_nonneg h2 hμ a b
  obtain ⟨v', δ0, Δ0, hc⟩ := hclk
  have hs1 := slackG cs χ hM hv hper (g := br μ) (q := μ / 2) (fun j => by rw [br_rec]; ring) (fun j a b => (p1 j a b).le) hcos
  have hs2 := slackG cs χ hM hv hper (g := g2 k μ) (q := μ / 2) (fun j => by rw [g2_rec]; ring) (fun j a b => p2 j a (by omega)) hcos
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (univ : Finset B) v univ_nonempty
  obtain ⟨j0, hj0, hj1⟩ := Finset.exists_min_image (Finset.Icc (1 : ℤ) χ.order) (br μ) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  obtain ⟨j2, hj2, hj3⟩ := Finset.exists_max_image (Finset.Icc (1 : ℤ) χ.order) (br μ) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hj0 hj2
  have hj0p := p1 j0 hj0.1 hj0.2
  have hj2p := p1 j2 hj2.1 hj2.2
  have hδ0 := hc.δpos
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => (hv i).le
  refine ⟨v, v', _, δ0, Δ0, v i0 * br μ j0, (∑ i, v i) * br μ j2 / δ0, hc, ⟨mu_nu_pos h2 hμ, mul_pos (hv i0) hj0p,
    div_nonneg (mul_nonneg hsum hj2p.le) hδ0.le, hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t a _
    have hz := mu_zero hμ
    unfold Pk at hz
    rw [cst, gal_h, show t + (χ.order : ℤ) - t + 1 = (χ.order : ℤ) + 1 by ring]
    unfold PHASELAW.g2
    rw [add_sub_cancel_right, hz, mul_zero]
  · intro t a _
    rw [cst, show t - (t + 1) + 1 = 0 by ring, br_zero, mul_zero]
  · intro t s a
    unfold cst
    rw [show s - (t - 1) + 1 = (s - t + 1) + 1 by ring]
    generalize s - t + 1 = j
    have h3 := br_rec μ j
    unfold PHASELAW.g2
    rw [add_sub_cancel_right]
    linear_combination (hgt cs χ v s a * k) * h3
  · intro t s a
    unfold cst PHASELAW.g2
    rw [show s - (t + 1) + 1 = (s - t + 1) - 1 by ring]; ring
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, hgt_rt, show s - (t + 1) + 1 = s - t by ring]
    refine mul_nonneg (hv i).le ?_
    rcases eq_or_lt_of_le (sub_nonneg.2 h3) with e | e
    · rw [← e, br_zero]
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
    calc cst cs χ v (br μ) t s (rt cs χ s i) = v i * br μ (s - t + 1) := by rw [cst, hgt_rt]
      _ ≤ (∑ i, v i) * br μ j2 := mul_le_mul (Finset.single_le_sum (fun i _ => (hv i).le) (mem_univ i)) (hj3 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
          (p1 _ (by omega) (by omega)).le hsum
      _ = (∑ i, v i) * br μ j2 / δ0 * δ0 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (div_nonneg (mul_nonneg hsum hj2p.le) hδ0.le)

end Costs

end PHASELAW

/-! ### part D: every finite irreducible Coxeter system -/

namespace PHASELAW

open F1 F16 F74
open HXT41 (levIdx)
open FANCHAR (Lists IsWindow Eab time num)

section Main
open Module FANCHAR SIGNCLK
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

set_option maxHeartbeats 800000 in
include hM in
/-- the frame of an ordered pair of clusters: the two bases of the space of all lifts, and the map onto the root space -/
theorem frame {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
    ∃ (bA bB : Basis (B × ℤ) ℝ (HH B)) (ρ : HH B →ₗ[ℝ] (B →₀ ℝ)),
      SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (levIdx χ v : ℤ)) a a' G ∧
      Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) ∧
      (∀ i m, ρ (bA (i, m)) = (SGINST.deck cs χ hM).f m (a i)) ∧ (∀ j m, ρ (bB (j, m)) = (SGINST.deck cs χ hM).f m (a' j)) ∧
      ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + num χ (a i) (a' j) then G i j else 0 := by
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
  let ρ : HH B →ₗ[ℝ] (B →₀ ℝ) := bA.constr ℝ fun p : B × ℤ => (SGINST.deck cs χ hM).f p.2 (a p.1)
  have hρA : ∀ i m, ρ (bA (i, m)) = (SGINST.deck cs χ hM).f m (a i) := fun i m => by
    exact bA.constr_basis ℝ _ (i, m)
  have hρB : ∀ j m, ρ (bB (j, m)) = (SGINST.deck cs χ hM).f m (a' j) := fun j m => by
    rw [hB, hP.lift_exp j m]; unfold eB; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hA, hρA]; rfl
  refine ⟨bA, bB, ρ, hP, hd, hρA, hρB, fun i j m m' => ?_⟩
  rw [hB, eB, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply]
    by_cases hc : m' = m + κ i j
    · rw [ite_eq_left hc, ite_eq_left (by rw [hc])]; simp
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (Prod.mk.inj h).2.symm)]; simp
  · intro i' _ hne
    rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => hne (Prod.mk.inj h).1), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

variable {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G)

theorem kcM_eq {m : ℤ → ℝ} (hm : ∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) (k : ℝ) :
    kcM χ a a' G k m = Matrix.of fun i j => (vbr m (levIdx χ (a i)) ((levIdx χ (a' j) : ℤ) + 1 - ((levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2))).toNat
      + k * vbr m ((levIdx χ (a i) : ℤ) + 1) ((levIdx χ (a' j) : ℤ) - ((levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2))).toNat) * G i j := by
  ext i j
  unfold kcM SIGNCLK.p FANCHAR.time
  rw [Matrix.of_apply, Matrix.of_apply,
    show (levIdx χ (a' j) : ℤ) + 1 - ((levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) + 1)
      = (levIdx χ (a' j) : ℤ) - ((levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) by ring,
    show (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) + 1 = ((levIdx χ (a i) : ℤ) + 1) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) by ring,
    vbr_per_mul hm, vbr_per_mul hm]

include hM ha ha' hG in
/-- the determinant is not 0 -/
theorem ne_near {m : ℤ → ℝ} (hm : ∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) {k μ : ℝ} (hμ : IsMu χ.order k μ)
    (hr : (0 ≤ k ∧ ∀ s, μ < m s) ∨ (k < 0 ∧ ∀ s, |1 + k * m s + k ^ 2| < 1 + k * μ + k ^ 2)) : (kcM χ a a' G k m).det ≠ 0 := by
  obtain ⟨bA, bB, ρ, hP, hd, hρA, hρB, hco⟩ := frame cs χ hM ha ha' hG
  have hfin : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)) := fin hd
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  rw [kcM_eq cs χ hm]
  refine det_ne_of_inj hd hm hco k fun f hf => ?_
  rcases hr with ⟨hk, hr⟩ | ⟨hk, hr⟩
  · obtain ⟨d, hd1, hd2⟩ := per_min hL hm hr
    rcases eq_or_lt_of_le hk with rfl | hk0
    · obtain ⟨v, δ, Δ, hc⟩ := SGINST.clock cs χ hM
      refine inj_zero hP hd ρ hρA hρB (SGINST.cov cs χ hM) hc Φ hΦ (d0 := d) (lt_of_le_of_lt (mu_ge hμ ?_) hd1) hd2 f hf
      have hpi := Real.pi_pos
      have s0 : 0 < Real.sin (Real.pi / ((χ.order : ℝ) + 1)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by
        have : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
        linarith))
      have e1 := br_sin (Real.pi / ((χ.order : ℝ) + 1)) ((χ.order : ℤ) + 1)
      push_cast at e1
      rw [mul_div_cancel₀ _ (by positivity), Real.sin_pi] at e1
      unfold Pk
      rw [(mul_eq_zero.1 e1).resolve_right s0.ne', zero_mul, add_zero]
    · obtain ⟨v, v', m0, δ0, Δ0, δ, K0, hc, hp⟩ := prof cs χ hM hμ
      refine inj_pos hP hd ρ hρA hρB (SGINST.cov cs χ hM) hc hp Φ hΦ hk (d0 := 1 + k * d + k ^ 2) ?_ (fun s => ?_) f hf
      · have := mul_lt_mul_of_pos_left hd1 hk0; linarith
      · have := mul_le_mul_of_nonneg_left (hd2 s) hk; linarith
  · obtain ⟨d, hd1, hd2⟩ := per_min (m := fun s => -|1 + k * m s + k ^ 2|) hL (fun s => by beta_reduce; rw [hm]) (m0 := -(1 + k * μ + k ^ 2)) (fun s => by have := hr s; linarith)
    obtain ⟨v, v', m0, δ0, Δ0, δ, K0, hc, hp⟩ := prof cs χ hM hμ
    refine inj_neg hP hd ρ hρA hρB (SGINST.cov cs χ hM) hc hp Φ hΦ hk.le (c0 := -d) ?_ (by linarith) (fun s => by have := hd2 s; linarith) f hf
    have := hd2 0; have := abs_nonneg (1 + k * m 0 + k ^ 2); linarith

include hM ha ha' hG in
/-- the determinant is not 0 -/
theorem ne_far {m : ℤ → ℝ} (hm : ∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) {k : ℝ} (hr : ∀ s, 1 + k * m s + k ^ 2 ≤ 0) : (kcM χ a a' G k m).det ≠ 0 := by
  obtain ⟨bA, bB, ρ, hP, hd, hρA, hρB, hco⟩ := frame cs χ hM ha ha' hG
  have hfin : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)) := fin hd
  rw [kcM_eq cs χ hm]
  refine det_ne_of_inj hd hm hco k fun f hf => inj_far hP hd ρ hρA hρB (fun v hv => ?_) hr f hf
  change 0 < SGINST.B2 M v v
  rw [SGINST.B2_apply]
  have := F16.Glue.geometricForm_pos cs v hv
  linarith

/-- the bracket of a constant clock -/
theorem vbr_br (N : ℝ) (s : ℤ) (n : ℕ) : vbr (fun _ => N) s n = br N n := by
  have key : ∀ n : ℕ, vbr (fun _ => N) s n = br N n ∧ vbr (fun _ => N) s (n + 1) = br N ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [Nat.cast_zero, br_zero]; rfl, by rw [Nat.cast_zero, zero_add, zero_add, br_one]; rfl⟩
    | succ n ih =>
      refine ⟨by rw [ih.2]; push_cast; rfl, ?_⟩
      rw [vbr_step, ih.1, ih.2]
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, br_step]
  exact (key n).1

include hM ha ha' hG in
/-- at a constant clock the matrix is the two-parameter matrix -/
theorem kcM_const (k N : ℝ) : kcM χ a a' G k (fun _ => N) = FUSSK.brK χ a a' G k N := by
  obtain ⟨bA, bB, ρ, hP, hd, hρA, hρB, hco⟩ := frame cs χ hM ha ha' hG
  ext i j
  unfold kcM FUSSK.brK
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases h0 : G i j = 0
  · rw [h0, mul_zero, mul_zero]
  have hb := hd.BA (j, 0) (i, num χ (a i) (a' j)) (by rw [hco]; simpa using h0)
  simp only [tm, zero_mul, add_zero] at hb
  have hE : 1 ≤ Eab χ a a' i j := by unfold Eab FANCHAR.time; linarith [hb.1]
  congr 1
  unfold SIGNCLK.p
  rw [vbr_br, vbr_br, show (levIdx χ (a' j) : ℤ) + 1 - (FANCHAR.time χ (a i) (num χ (a i) (a' j)) + 1) = Eab χ a a' i j - 1 by unfold Eab; ring,
    show (levIdx χ (a' j) : ℤ) + 1 - FANCHAR.time χ (a i) (num χ (a i) (a' j)) = Eab χ a a' i j from rfl,
    Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  unfold br
  rw [show Eab χ a a' i j - 1 - 1 = Eab χ a a' i j - 2 by ring]

theorem kq {q : ℝ} (hq : 0 < q) (y : ℝ) : 1 + -q * y + (-q) ^ 2 = q * (q + 1 / q - y) := by field_simp; ring

include hM ha ha' hG in

theorem const_law {k μ N : ℝ} (hμ : IsMu χ.order k μ) (hN : μ < N) :
    (FUSSK.brK χ a a' G k N).det ≠ 0 ∧ SignType.sign (FUSSK.brK χ a a' G k N).det = SignType.sign G.det := by
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hne : ∀ N : ℝ, μ < N → (FUSSK.brK χ a a' G k N).det ≠ 0 := fun N hN => by
    rw [← kcM_const cs χ hM ha ha' hG]
    rcases le_or_gt 0 k with hk | hk
    · exact ne_near cs χ hM ha ha' hG (fun _ => rfl) hμ (Or.inl ⟨hk, fun _ => hN⟩)
    · obtain ⟨q, rfl⟩ : ∃ q, k = -q := ⟨-k, by ring⟩
      have hq : 0 < q := by linarith
      have h3 := mu_lt_q h2 hq hμ
      rcases le_or_gt (q + 1 / q) N with h4 | h4
      · refine ne_far cs χ hM ha ha' hG (fun _ => rfl) fun _ => ?_
        rw [kq hq]; exact mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)
      · refine ne_near cs χ hM ha ha' hG (fun _ => rfl) hμ (Or.inr ⟨hk, fun _ => ?_⟩)
        rw [kq hq, kq hq, abs_of_pos (mul_pos hq (by linarith))]
        exact mul_lt_mul_of_pos_left (by linarith) hq
  obtain ⟨bA, bB, ρ, hP, hd, hρA, hρB, hco⟩ := frame cs χ hM ha ha' hG
  have hfin : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)) := fin hd
  have hid : ∀ x : ℝ, (FUSSK.brK χ a a' G k x).det = G.det * (LinearMap.charpoly (Dn hd + Up hd + k • (Up hd ∘ₗ Dn hd))).eval (x + k) := fun x =>
    FUSSK.det_id2 hd (G := G) (κ := fun i j => num χ (a i) (a' j)) hco k x
  have hpos := FUSSK.monic_pos (LinearMap.charpoly_monic (Dn hd + Up hd + k • (Up hd ∘ₗ Dn hd))) (a := μ + k) (fun y hy h0 => by
    have := hid (y - k)
    rw [sub_add_cancel, h0, mul_zero] at this
    exact hne (y - k) (by linarith) this) (y := N + k) (by linarith)
  refine ⟨hne N hN, ?_⟩
  rw [hid N, sign_mul, sign_pos hpos, mul_one]

include hM ha ha' hG in
/-- the sign along the straight path to a constant clock -/
theorem sign_path {m : ℤ → ℝ} {k μ N : ℝ} (hμ : IsMu χ.order k μ) (hN : μ < N)
    (hne : ∀ x ∈ Set.uIcc (1 : ℝ) 0, (kcM χ a a' G k fun s => x * m s + (1 - x) * N).det ≠ 0) :
    (kcM χ a a' G k m).det ≠ 0 ∧ SignType.sign (kcM χ a a' G k m).det = SignType.sign G.det := by
  have e1 : (fun s => (1 : ℝ) * m s + (1 - 1) * N) = m := funext fun s => by ring
  have e0 : (fun s => (0 : ℝ) * m s + (1 - 0) * N) = fun _ => N := funext fun s => by ring
  have hc : Continuous fun x : ℝ => (kcM χ a a' G k fun s => x * m s + (1 - x) * N).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    unfold kcM SIGNCLK.p
    simp only [Matrix.of_apply]
    have hv : ∀ (s : ℤ) (j : ℕ), Continuous fun x : ℝ => vbr (fun s => x * m s + (1 - x) * N) s j := fun s j =>
      vbr_cont (μ := fun x s => x * m s + (1 - x) * N) (fun t => by fun_prop) s j
    exact ((hv _ _).add (continuous_const.mul (hv _ _))).mul continuous_const
  have h1 := SGAL.sign_const hc hne
  have h2 := hne 1 Set.left_mem_uIcc
  beta_reduce at h1
  rw [e1] at h1 h2
  rw [e0, kcM_const cs χ hM ha ha' hG, (const_law cs χ hM ha ha' hG hμ hN).2] at h1
  exact ⟨h2, h1⟩

include hM ha ha' hG in

theorem clock_law {m : ℤ → ℝ} (hm : ∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) {k μ : ℝ} (hμ : IsMu χ.order k μ)
    (hr : (0 ≤ k ∧ ∀ s, μ < m s) ∨ (∃ q, 0 < q ∧ k = -q ∧ ∀ s, μ < m s ∧ m s < 2 * (1 + q ^ 2) / q - μ) ∨ ∃ q, 0 < q ∧ k = -q ∧ ∀ s, q + 1 / q ≤ m s) :
    (kcM χ a a' G k m).det ≠ 0 ∧ SignType.sign (kcM χ a a' G k m).det = SignType.sign G.det := by
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hx01 : ∀ x ∈ Set.uIcc (1 : ℝ) 0, 0 ≤ x ∧ x ≤ 1 := fun x hx => by rwa [Set.uIcc_of_ge zero_le_one, Set.mem_Icc] at hx
  -- a strict linear bound is kept on the segment
  have seg : ∀ (x u v w : ℝ), 0 ≤ x → x ≤ 1 → u < v → u < w → u < x * v + (1 - x) * w := fun x u v w h0 h1 h3 h4 => by
    rcases eq_or_lt_of_le h0 with rfl | h0
    · linarith
    · have := mul_lt_mul_of_pos_left h3 h0
      have := mul_le_mul_of_nonneg_left h4.le (sub_nonneg.2 h1)
      linarith
  have hper : ∀ (x N : ℝ) (s : ℤ), x * m (s + ((χ.order : ℤ) + 2)) + (1 - x) * N = x * m s + (1 - x) * N := fun x N s => by rw [hm]
  rcases hr with ⟨hk, hr⟩ | ⟨q, hq, rfl, hr⟩ | ⟨q, hq, rfl, hr⟩
  · refine sign_path cs χ hM ha ha' hG hμ (N := μ + 1) (by linarith) fun x hx => ?_
    exact ne_near cs χ hM ha ha' hG (hper x _) hμ (Or.inl ⟨hk, fun s => seg x _ _ _ (hx01 x hx).1 (hx01 x hx).2 (hr s) (by linarith)⟩)
  · have h3 := mu_lt_q h2 hq hμ
    have e : 2 * (1 + q ^ 2) / q = 2 * (q + 1 / q) := by field_simp; ring
    refine sign_path cs χ hM ha ha' hG hμ (N := q + 1 / q) h3 fun x hx => ?_
    refine ne_near cs χ hM ha ha' hG (hper x _) hμ (Or.inr ⟨by linarith, fun s => ?_⟩)
    rw [kq hq, kq hq, abs_mul, abs_of_pos hq]
    refine mul_lt_mul_of_pos_left (abs_lt.2 ⟨?_, ?_⟩) hq
    · have := seg x (-(2 * (q + 1 / q) - μ)) (-m s) (-(q + 1 / q)) (hx01 x hx).1 (hx01 x hx).2 (by have := (hr s).2; rw [e] at this; linarith) (by linarith)
      linarith
    · have := seg x μ (m s) (q + 1 / q) (hx01 x hx).1 (hx01 x hx).2 (hr s).1 h3
      linarith
  · have h3 := mu_lt_q h2 hq hμ
    refine sign_path cs χ hM ha ha' hG hμ (N := q + 1 / q) h3 fun x hx => ne_far cs χ hM ha ha' hG (hper x _) fun s => ?_
    rw [kq hq]
    refine mul_nonpos_of_nonneg_of_nonpos hq.le ?_
    have := mul_le_mul_of_nonneg_left (hr s) (hx01 x hx).1
    linarith

/-- the weight `sin(xE + φ)` is a multiple of `[E] + k [E - 1]` at `2 cos x` with `k = -sin φ / sin(x + φ)` -/
theorem entry {x φ : ℝ} (hx : Real.sin x ≠ 0) (hφ : Real.sin (x + φ) ≠ 0) (E : ℤ) :
    Real.sin (x * E + φ) = Real.sin (x + φ) * (br (2 * Real.cos x) E + -Real.sin φ / Real.sin (x + φ) * br (2 * Real.cos x) (E - 1)) := by
  have e1 := br_sin x E
  have e2 := br_sin x (E - 1)
  apply mul_right_cancel₀ hx
  have e3 : Real.sin (x + φ) * (br (2 * Real.cos x) E + -Real.sin φ / Real.sin (x + φ) * br (2 * Real.cos x) (E - 1)) * Real.sin x
      = Real.sin (x + φ) * (br (2 * Real.cos x) E * Real.sin x) - Real.sin φ * (br (2 * Real.cos x) (E - 1) * Real.sin x) := by field_simp; ring
  rw [e3, e1, e2]
  push_cast
  rw [show ((E : ℝ) - 1) * x = x * E - x by ring, mul_comm (E : ℝ) x, Real.sin_sub, Real.sin_add, Real.sin_add]
  ring

include hM ha ha' hG in

theorem phase_law {x φ : ℝ} (h0 : 0 < x) (h1 : 0 < x + φ) (h3 : ((χ.order : ℝ) + 1) * x + φ < Real.pi) :
    (phM χ a a' G x φ).det ≠ 0 ∧ SignType.sign (phM χ a a' G x φ).det = SignType.sign G.det := by
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hhx : 0 < (χ.order : ℝ) * x := by positivity
  have a1 : (χ.order : ℝ) * x < Real.pi := by linarith
  have a2 : x + φ < Real.pi := by linarith
  have a3 : x < Real.pi := by nlinarith
  have s1 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 a3
  have s2 : 0 < Real.sin (x + φ) := Real.sin_pos_of_pos_of_lt_pi h1 a2
  set k := -Real.sin φ / Real.sin (x + φ) with hk
  obtain ⟨μ, hμ⟩ := mu_exists h2 k
  have hlow : 2 * Real.cos (Real.pi / (χ.order : ℝ)) < 2 * Real.cos x := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (div_le_self hpi.le (by linarith)) (show x < Real.pi / (χ.order : ℝ) by rw [lt_div_iff₀ (by linarith)]; linarith)
    linarith
  have hN : μ < 2 * Real.cos x := by
    refine (Pk_pos_iff h2 hμ hlow).1 ?_
    have e := entry s1.ne' s2.ne' ((χ.order : ℤ) + 1)
    rw [add_sub_cancel_right] at e
    push_cast at e
    have s3 : 0 < Real.sin (x * ((χ.order : ℝ) + 1) + φ) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by linarith)
    rw [e] at s3
    exact pos_of_mul_pos_right s3 s2.le
  have hmat : phM χ a a' G x φ = Real.sin (x + φ) • FUSSK.brK χ a a' G k (2 * Real.cos x) := by
    ext i j
    unfold phM FUSSK.brK
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc, entry s1.ne' s2.ne']
    unfold br
    rw [show Eab χ a a' i j - 1 - 1 = Eab χ a a' i j - 2 by ring]
  have h4 := const_law cs χ hM ha ha' hG hμ hN
  rw [hmat, Matrix.det_smul]
  have hp : 0 < Real.sin (x + φ) ^ Fintype.card B := by positivity
  exact ⟨mul_ne_zero hp.ne' h4.1, by rw [sign_mul, sign_pos hp, one_mul, h4.2]⟩

end Main

end PHASELAW

/-! ### part E: the sides of the triangle and the bound `μ(k)` cannot be moved -/

namespace PHASELAW

open F1 F16 F74
open HXT41 (levIdx)
open FANCHAR (Lists IsWindow Eab time num)

section Sharp
open Module FANCHAR SIGNCLK
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem num_self (v : B →₀ ℝ) : num χ v v = 0 := by
  unfold FANCHAR.num
  rw [ite_eq_right (by have : (0 : ℤ) ≤ χ.order := by positivity
                       omega), ite_eq_left (by omega)]

include hM in
/-- the pair `C = D`: -/
theorem side_low : ∃ (a : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ IsWindow χ a a G ∧
    (∀ x φ : ℝ, phM χ a a G x φ = Real.sin (x + φ) • (1 : Matrix B B ℝ)) ∧ ∀ x φ : ℝ, x + φ = 0 → (phM χ a a G x φ).det = 0 := by
  obtain ⟨D, hD⟩ := exists_cluster cs χ
  obtain ⟨b, hb, -⟩ := exists_list cs χ hD
  have hW : IsWindow χ b b 1 := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [num_self cs χ]; simp [lft]
    · intro i _ hij; simp [Matrix.one_apply_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hform : ∀ x φ : ℝ, phM χ b b 1 x φ = Real.sin (x + φ) • (1 : Matrix B B ℝ) := by
    intro x φ
    ext i j
    unfold phM Eab
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [num_self cs χ]
      unfold FANCHAR.time
      rw [zero_mul, add_zero, add_sub_cancel_left, Int.cast_one, mul_one]
    · rw [Matrix.one_apply_ne hij, mul_zero, mul_zero]
  have : Nonempty B := hM.1
  exact ⟨b, 1, hb, hW, hform, fun x φ h => by rw [hform, h, Real.sin_zero, zero_smul, Matrix.det_zero]⟩

include hM in

theorem side_high : ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
    (∀ x φ : ℝ, phM χ a a' G x φ = -Real.sin (((χ.order : ℝ) + 1) * x + φ) • (1 : Matrix B B ℝ)) ∧
    (∀ x φ : ℝ, ((χ.order : ℝ) + 1) * x + φ = Real.pi → (phM χ a a' G x φ).det = 0) ∧
    ∀ k μ : ℝ, IsMu χ.order k μ → (kcM χ a a' G k fun _ => μ).det = 0 := by
  have : Nonempty B := hM.1
  obtain ⟨D, hD⟩ := exists_cluster cs χ
  obtain ⟨b, hb, -⟩ := exists_list cs χ hD
  have hW : IsWindow χ (fun j => Rphi χ (b j)) b (-1) := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [(num_R cs χ hM (mem_ap cs χ hb j)).1]; simp
    · intro i _ hij; simp [Matrix.one_apply_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hE : ∀ i, Eab χ (fun j => Rphi χ (b j)) b i i = (χ.order : ℤ) + 1 := fun i => by
    unfold Eab
    rw [(num_R cs χ hM (mem_ap cs χ hb i)).2]; ring
  have hform : ∀ x φ : ℝ, phM χ (fun j => Rphi χ (b j)) b (-1) x φ = -Real.sin (((χ.order : ℝ) + 1) * x + φ) • (1 : Matrix B B ℝ) := by
    intro x φ
    ext i j
    unfold phM
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    by_cases hij : i = j
    · subst hij
      rw [hE]; push_cast; rw [mul_comm x]; ring
    · rw [Matrix.one_apply_ne hij, neg_zero, mul_zero, mul_zero]
  have hform2 : ∀ k μ : ℝ, FUSSK.brK χ (fun j => Rphi χ (b j)) b (-1) k μ = -Pk χ.order k μ • (1 : Matrix B B ℝ) := by
    intro k μ
    ext i j
    unfold FUSSK.brK
    rw [← Pk_eq, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    by_cases hij : i = j
    · subst hij
      rw [hE, add_sub_cancel_right, show (χ.order : ℤ) + 1 - 2 = χ.order - 1 by ring]; ring
    · rw [Matrix.one_apply_ne hij, neg_zero, mul_zero, mul_zero]
  refine ⟨_, b, -1, lists_R cs χ hM hb, hb, hW, hform, fun x φ h => ?_, fun k μ hμ => ?_⟩
  · rw [hform, h, Real.sin_pi, neg_zero, zero_smul, Matrix.det_zero]
  · rw [kcM_const cs χ hM (lists_R cs χ hM hb) hb hW, hform2, mu_zero hμ, neg_zero, zero_smul, Matrix.det_zero]

end Sharp

end PHASELAW

namespace PHASELAW

open F1 F16
open FANCHAR (Lists IsWindow Eab)

/-- for `0 < θ < π/h` this point lies in the triangle -/
theorem t3_line {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (θ : ℝ) :
    FUSSSGN.shM χ a a' G θ = phM χ a a' G θ ((Real.pi - χ.order * θ) / 2 - θ) ∧
      (0 < θ → (χ.order : ℝ) * θ < Real.pi → 0 < θ + ((Real.pi - χ.order * θ) / 2 - θ) ∧ ((χ.order : ℝ) + 1) * θ + ((Real.pi - χ.order * θ) / 2 - θ) < Real.pi) := by
  refine ⟨?_, fun _ h1 => ⟨by linarith, by linarith⟩⟩
  ext i j
  unfold FUSSSGN.shM phM
  rw [Matrix.of_apply, Matrix.of_apply, mul_comm (G i j)]
  congr 2; ring

end PHASELAW

/-- Source: Theorem 4.11 of the paper on the doubled fan and Theorem 2.16 of the paper on the geometry
(the sign law with a phase).

Hand proof: Let [j] be the Chebyshev value with [j] = sin(j x)/sin x at 2 cos x. Constant clock: for
k real and N > mu(k), where mu(k) is the largest zero of [h+1] + k [h], the matrix ( ([E_ab] + k
[E_ab - 1]) G_ab ) at N has a non-zero determinant with the sign of det G. If the determinant were
zero, a vector of the kernel would give a non-zero sequence f with (1 + k Dn)(1 + k Up) f = (1 + k N
+ k^2) f, where Up and Dn are the two shift operators of the pair of clusters. For k >= 0, and for k
< 0 with N in the lower range, a cost that contracts by a factor < 1 excludes this. For k < 0 and N
in the upper range one uses that Up and Dn are adjoint for a positive form, chi(Up u, v) = chi(u, Dn
v), and compares the two sides. So the determinant is not zero for all N > mu(k). It is det G times
the value at N + k of the characteristic polynomial of Dn + Up + k Up Dn. This polynomial is monic
and has no zero from N + k to infinity, so its value is positive, and the sign is that of det G.
Periodic clock m: the same argument gives a non-zero determinant when each value m(s) is in the
stated range, and the range is convex and contains a constant clock. The straight path from m to
that constant clock keeps the sign. Phase: for 0 < x, 0 < x + phi and (h+1) x + phi < pi, put k = -
sin(phi)/sin(x + phi). Then sin(x E + phi) = sin(x + phi) ([E] + k [E-1]) at 2 cos x, the factor
sin(x+phi) is positive, and the condition on (x, phi) is 2 cos x > mu(k). So (1) follows from the
constant clock. Sharpness: for C = D the matrix G is the identity and E_aa = 1, so the matrix is
sin(x + phi) times the identity, which is zero for x + phi = 0. For C the image of D under the
rotation, G is minus the identity and E_aa = h+1, so the matrix is - sin((h+1) x + phi) times the
identity, which is zero for (h+1) x + phi = pi.

Fidelity: The first clause is the printed statement for m = 1, with x and phi for the printed angle
and phase. The clauses on mu(k), on periodic clocks and on sharpness are additional. The formal
route differs from the printed proof, which writes the matrix by a nilpotent matrix and moves the
phase. -/
theorem PHASELAW.unitProof_PHASELAW : PHASELAW.UNIT_PHASELAW := by
  intro B W _ _ M _ _ cs hM χ
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  refine ⟨fun a a' ha ha' G hG x φ h0 h1 h3 => PHASELAW.phase_law cs χ hM ha ha' hG h0 h1 h3,
    ⟨PHASELAW.mu_exists h2, fun k μ hμ => PHASELAW.mu_low h2 hμ, fun q μ hq hμ => PHASELAW.mu_lt_q h2 hq hμ⟩,
    fun a a' ha ha' G hG m hm => ⟨fun k μ hk hμ hr => PHASELAW.clock_law cs χ hM ha ha' hG hm hμ (Or.inl ⟨hk, hr⟩),
      fun q μ hq hμ hr => PHASELAW.clock_law cs χ hM ha ha' hG hm hμ (Or.inr (Or.inl ⟨q, hq, rfl, hr⟩)), fun q hq hr => ?_⟩,
    fun a a' ha ha' G hG k μ N hμ hN => ?_, PHASELAW.side_low cs χ hM, PHASELAW.side_high cs χ hM⟩
  · obtain ⟨μ, hμ⟩ := PHASELAW.mu_exists h2 (-q)
    exact PHASELAW.clock_law cs χ hM ha ha' hG hm hμ (Or.inr (Or.inr ⟨q, hq, rfl, hr⟩))
  · rw [PHASELAW.kcM_const cs χ hM ha ha' hG]
    exact PHASELAW.const_law cs χ hM ha ha' hG hμ hN
