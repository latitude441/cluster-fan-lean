/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clhalf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace CLINJFRAME1
open Matrix Complex Filter Topology

/-! ### systems -/

/-- `ζ = e^(iπ/(h+2))` -/
noncomputable def zeta (h : ℕ) : ℂ := exp ((Real.pi / (h + 2) : ℝ) * I)

/-- `ε = 2/(h+2)` -/
noncomputable def eps (h : ℕ) : ℝ := 2 / (h + 2)

/-- `E_t(z) = e^(iεt) (Re - iε Im)(e^(it) z)`, a real linear map of `ℂ`. -/
noncomputable def E (h : ℕ) (t : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := exp ((eps h * t : ℝ) * I) * (((exp ((t : ℝ) * I) * z).re : ℂ) - ((eps h * (exp ((t : ℝ) * I) * z).im : ℝ) : ℂ) * I)
  map_add' x y := by
    simp only [mul_add, add_re, add_im]; push_cast; ring
  map_smul' r x := by
    have : exp ((t : ℝ) * I) * (r • x) = (r : ℂ) * (exp ((t : ℝ) * I) * x) := by rw [real_smul]; ring
    rw [this, re_ofReal_mul, im_ofReal_mul, RingHom.id_apply, real_smul]; push_cast; ring

/-- `T = {0 ≤ t_1 ≤ … ≤ t_N ≤ π}` -/
def OS (N : ℕ) : Set (Fin N → ℝ) := {t | Monotone t ∧ ∀ k, 0 ≤ t k ∧ t k ≤ Real.pi}

/-- the vertex `(0, …, 0, π, …, π)` of `T` with `j` zeros -/
noncomputable def vtx (N j : ℕ) : Fin N → ℝ := fun k => if k.val < j then 0 else Real.pi

section
variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}

/-- The matrix after the first `j` crossings: `K_j = K_0 + ∑_{k < j} Δ_k ⊗ f_k`. -/
noncomputable def Kj (K0 : Matrix J J ℂ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (j : ℕ) : Matrix J J ℂ :=
  K0 + ∑ k : Fin N, if k.val < j then vecMulVec (Δ k) (fun i => (f k i : ℂ)) else 0

/-- A half-turn system with `N` crossings in the dimension `n = card J`: complex vectors `Δ_k`, real linear forms `f_k`, `K_N = -ζ⁻² K_0`, and `det K_k = ζ^(τ_k) det K_(k-1)`. -/
structure IsHalfTurn (h : ℕ) (K0 : Matrix J J ℂ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (τ : Fin N → ℤ) : Prop where
  inv : K0.det ≠ 0
  close : Kj K0 Δ f N = (-(zeta h ^ 2)⁻¹) • K0
  det : ∀ k : Fin N, (Kj K0 Δ f (k.val + 1)).det = zeta h ^ τ k * (Kj K0 Δ f k.val).det

/-- `D(t)(δ) = ∑_k E_(t_k)(f_k(δ)) Δ_k`, a real linear map of `ℂ^J`. -/
noncomputable def Dt (h : ℕ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (t : Fin N → ℝ) : (J → ℂ) →ₗ[ℝ] (J → ℂ) where
  toFun δ := ∑ k, E h (t k) (∑ i, (f k i : ℂ) * δ i) • Δ k
  map_add' x y := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add, add_smul]
  map_smul' r x := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ i, (f k i : ℂ) * (r • x) i = r • ∑ i, (f k i : ℂ) * x i := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, real_smul]; ring
    rw [this, map_smul, RingHom.id_apply, smul_assoc]

/-- `g(t) = det_ℝ D(t) / det_ℝ D(0)` -/
noncomputable def gfun (h : ℕ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (t : Fin N → ℝ) : ℝ :=
  LinearMap.det (Dt h Δ f t) / LinearMap.det (Dt h Δ f 0)

/-- The conclusion about `g`: it is concave on `T`, it is `1` at the vertices, `g ≥ 1` on `T`, and `D(t)` is injective for each `t` in `T`. -/
def GoodG (h : ℕ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) : Prop :=
  ConcaveOn ℝ (OS N) (gfun h Δ f) ∧ (∀ j, gfun h Δ f (vtx N j) = 1) ∧ ∀ t ∈ OS N, 1 ≤ gfun h Δ f t ∧ Function.Injective (Dt h Δ f t)

end

/-- the lower bound of the determinant: `(c₀² · 4 cos²(π/(h+2)) · ε)^n`, `c₀ = 2/(π(1 - ε²))` -/
noncomputable def kap (h n : ℕ) : ℝ := ((2 / (Real.pi * (1 - eps h ^ 2))) ^ 2 * (4 * Real.cos (Real.pi / (h + 2)) ^ 2 * eps h)) ^ n

/-! ### the clusters of `W` -/

section
variable {B : Type} [Fintype B] [DecidableEq B]

/-- a real matrix as a complex matrix -/
noncomputable def cM (G : Matrix B B ℝ) : Matrix B B ℂ := G.map ((↑) : ℝ → ℂ)

/-- `G(ζ)`: the matrix `(G_ij ζ^(E_ij))` -/
noncomputable def Gc (h : ℕ) (G : Matrix B B ℝ) (E : B → B → ℤ) : Matrix B B ℂ := Matrix.of fun i j => (G i j : ℂ) * zeta h ^ E i j

/-- `Λ = ζ⁻¹ G(ζ) G⁻¹` -/
noncomputable def Lam (h : ℕ) (G : Matrix B B ℝ) (E : B → B → ℤ) : Matrix B B ℂ := (zeta h)⁻¹ • (Gc h G E * cM G⁻¹)

end

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- The clusters `c 0, …, c N` with their lists: consecutive clusters differ at most at the position `x k`, and the last one is `(c 0)[1]`, up to the order `σ` of the
list: `b = a[1]` means `Rphi b = a` for the rotation `Rphi` of the labels (it adds 2 to the level). So `Rphi` maps `c N` onto `c 0`. -/
structure IsChain (N : ℕ) (c : ℕ → B → B →₀ ℝ) (x : ℕ → B) (σ : Equiv.Perm B) : Prop where
  lists : ∀ j ≤ N, Lists χ (c j)
  flip : ∀ k < N, ∀ i, i ≠ x k → c (k + 1) i = c k i
  last : ∀ i, Rphi χ (c N i) = c 0 (σ i)

/-- `Λ(C, D) = ζ⁻¹ G(C, D)(ζ) G(C, D)⁻¹` for the clusters with the lists `a`, `d`; `Gm` is the matrix of the numbers `G_ab`, `Eab` the matrix of the time differences `E_ab = t_b + 1 - t_a`. -/
noncomputable def LamW (a d : B → B →₀ ℝ) : Matrix B B ℂ := Lam χ.order (Gm cs χ a d) (Eab χ a d)

/-- The matrices `K_j` of the half turn, in the frame of the cluster `c 0`: `Λ(c 0, c j)` for `j ≤ m`, and `Λ(c 0, c m) G(c 0, c m) Λ(c m, c j) G(c 0, c m)⁻¹` for `j > m`. -/
noncomputable def KW (c : ℕ → B → B →₀ ℝ) (m j : ℕ) : Matrix B B ℂ :=
  if j ≤ m then LamW cs χ (c 0) (c j) else LamW cs χ (c 0) (c m) * cM (Gm cs χ (c 0) (c m)) * LamW cs χ (c m) (c j) * cM (Gm cs χ (c 0) (c m))⁻¹

/-- `Φ_C(φ)_i = ∑_b G_ib ζ^(E_ib - 1) φ(b)`, the sum over all labels `b`, for the cluster `C` with the list `a`; `E_ib - 1 = t_b - t_(a i)`, with the lift of `a i` in the window of `b`. -/
noncomputable def Phi (a : B → B →₀ ℝ) (φ : Lbl cs → ℝ) : B → ℂ :=
  fun i => ∑ b : Lbl cs, (col cs χ a b.1 i : ℂ) * zeta χ.order ^ ((levIdx χ b.1 : ℤ) - time χ (a i) (num χ (a i) b.1)) * (φ b : ℂ)

/-- The change of the frame from the cluster `D` (list `d`) to the cluster `C` (list `a`): the matrix `(G_ab ζ^(E_ab - 1))`. -/
noncomputable def Fr (a d : B → B →₀ ℝ) : Matrix B B ℂ :=
  Matrix.of fun i j => (Gm cs χ a d i j : ℂ) * zeta χ.order ^ (Eab χ a d i j - 1)

/-- The coordinates `q_C(x) + i q_C(y)` of the point `z = (x, y)` at the cluster `C` with the list `a`. -/
noncomputable def coord (a : B → B →₀ ℝ) (z : CS χ) : B → ℂ := cx (q χ a z.1.1.1) (q χ a z.1.2.1)

/-- The first part of the lifted orbit in the frame of `C`: `Φ_C(y_θ)` for `θ ≤ π/2`, and `Fr(C, D) Φ_D(y_θ)` for `θ > π/2`; `y_θ` is the second component of `act(iθ) z`. -/
noncomputable def Yc (act : ℂ → CS χ → CS χ) (a d : B → B →₀ ℝ) (z : CS χ) (θ : ℝ) : B → ℂ :=
  if θ ≤ Real.pi / 2 then Phi cs χ a (act ((θ : ℂ) * I) z).1.2.1 else (Fr cs χ a d).mulVec (Phi cs χ d (act ((θ : ℂ) * I) z).1.2.1)

/-- The averaged map in the frame of `C`: `(2/π) ∫_0^π e^(iεθ) Y_θ dθ`. -/
noncomputable def avg (act : ℂ → CS χ → CS χ) (a d : B → B →₀ ℝ) (z : CS χ) : B → ℂ :=
  ((2 / Real.pi : ℝ) : ℂ) • ∫ θ in (0 : ℝ)..Real.pi, exp ((eps χ.order * θ : ℝ) * I) • Yc cs χ act a d z θ

/-- The half turn of the orbit of `p` has the crossing times `t 1 < … < t N` between `t 0 = 0` and `t (N + 1) = π`: for `t j < θ < t (j + 1)` the second component of
`act(iθ) p` is in the interior of the cone of the cluster `c j` (it is positive at the labels of `c j`). The start `0`, the quarter `π/2` and the end `π` are no crossing
times; the quarter is between `t m` and `t (m + 1)`. Several labels can cross at one time. -/
structure Cells (act : ℂ → CS χ → CS χ) (p : CS χ) (N m : ℕ) (t : ℕ → ℝ) (c : ℕ → B → B →₀ ℝ) : Prop where
  lists : ∀ j ≤ N, Lists χ (c j)
  t_zero : t 0 = 0
  t_last : t (N + 1) = Real.pi
  lt : ∀ j ≤ N, t j < t (j + 1)
  cell : ∀ j ≤ N, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, (j = 0 ∨ t j < θ) → (j = N ∨ θ < t (j + 1)) → ∀ b : Lbl cs, (∃ i, c j i = b.1) → 0 < (act ((θ : ℂ) * I) p).1.2.1 b
  quarter : m ≤ N ∧ t m < Real.pi / 2 ∧ Real.pi / 2 < t (m + 1)

/-- A half turn with single crossings: the clusters `c k`, `c (k + 1)` differ at most at the position `x k`. -/
structure HalfTurn (act : ℂ → CS χ → CS χ) (p : CS χ) (N m : ℕ) (t : ℕ → ℝ) (c : ℕ → B → B →₀ ℝ) (x : ℕ → B) : Prop extends Cells cs χ act p N m t c where
  flip : ∀ k < N, ∀ i, i ≠ x k → c (k + 1) i = c k i

end

/-- For each half-turn system with `N = n + 1`, `τ_k ≤ h` and `∑ τ_k = n h`: `g` is concave on `T`, `g = 1` at the vertices, `g ≥ 1` on `T`, and `D(t)` is injective for each `t` in `T`.
(A') The order of the angles is needed: there is such a system (`n = 1`, `N = 2`, `h = 4`) and a `t` in the cube `[0, π]²` with `D(t) = 0`.
For every finite irreducible Coxeter group `W` and every colouring: For each chain of `N` flips from a cluster `C` to `C[1]` and each `m ≤ N`: the matrices `K_j` satisfy `K_0 = 1`, `K_N = -ζ⁻²`, each jump is `Δ_k ⊗ f_k` with a real `f_k`, and for all such
`Δ`, `f` they are a half-turn system with `τ_k ≤ h` and `∑ τ_k = n h` (the sum rule). If `N = n + 1`, the conclusion of (A) holds. Let `act` be the flow of the Euler field on the cluster stability space `S`, and let `p` be a point with finitely many crossing times (ties are allowed; `0`, `π/2`, `π` are not crossing times).
The chart `z ↦ coord z` at the cluster `c 0` has a local inverse near `p`. Near `p` and between two crossing times the first part is `K_j Im(e^(iθ) coord z)`. For each local inverse `φ` of the chart the averaged
map has a derivative at `p`. If the crossings are single, the clusters are a chain as in (B), and the derivative is `c₀ D(t_1, …, t_N)`, `c₀ = 2/(π(1 - ε²))`; if in addition `N = n + 1`, then
`|det| ≥ kap` and the derivative is injective. If `p` is a limit of points of `S` that have a half turn with `n + 1` single crossings, then the derivative at `p` has `|det| ≥ kap` and is injective. -/
def UNIT_CLINJFRAME1 : Prop :=
  -- (A)
  (∀ (h N : ℕ) (J : Type) [Fintype J] [DecidableEq J] (K0 : Matrix J J ℂ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (τ : Fin N → ℤ), 0 < h → N = Fintype.card J + 1 →
    IsHalfTurn h K0 Δ f τ → (∀ k, τ k ≤ h) → ∑ k, τ k = (Fintype.card J * h : ℤ) → GoodG h Δ f) ∧
  -- (A')
  (∃ (Δ : Fin 2 → Fin 1 → ℂ) (f : Fin 2 → Fin 1 → ℝ) (τ : Fin 2 → ℤ), IsHalfTurn 4 1 Δ f τ ∧ (∀ k, τ k ≤ (4 : ℕ)) ∧ ∑ k, τ k = (Fintype.card (Fin 1) * (4 : ℕ) : ℤ) ∧
    ∃ t : Fin 2 → ℝ, (∀ k, 0 ≤ t k ∧ t k ≤ Real.pi) ∧ Dt 4 Δ f t = 0) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    -- (B)
    (∀ (N m : ℕ) (c : ℕ → B → B →₀ ℝ) (x : ℕ → B) (σ : Equiv.Perm B), IsChain cs χ N c x σ → m ≤ N →
      KW cs χ c m 0 = 1 ∧ KW cs χ c m N = (-(zeta χ.order ^ 2)⁻¹) • 1 ∧
      (∀ k < N, ∃ (Δ : B → ℂ) (f : B → ℝ), KW cs χ c m (k + 1) = KW cs χ c m k + vecMulVec Δ (fun i => (f i : ℂ))) ∧
      ∀ (Δ : Fin N → B → ℂ) (f : Fin N → B → ℝ), (∀ k : Fin N, KW cs χ c m (k.val + 1) = KW cs χ c m k.val + vecMulVec (Δ k) (fun i => (f k i : ℂ))) →
        (∃ τ : Fin N → ℤ, IsHalfTurn χ.order 1 Δ f τ ∧ (∀ k, τ k ≤ χ.order) ∧ ∑ k, τ k = (Fintype.card B * χ.order : ℤ) ∧ ∀ j ≤ N, Kj 1 Δ f j = KW cs χ c m j) ∧
        (N = Fintype.card B + 1 → GoodG χ.order Δ f)) ∧
    ∀ act : ℂ → CS χ → CS χ, IsFlow (Ut χ) (wm χ) (CS χ) act → ∀ (p : CS χ) (N m : ℕ) (t : ℕ → ℝ) (c : ℕ → B → B →₀ ℝ), Cells cs χ act p N m t c →
      -- (C)
      (∃ φ : (B → ℂ) → CS χ, ∀ᶠ w in 𝓝 (coord cs χ (c 0) p), coord cs χ (c 0) (φ w) = w) ∧
      (∀ j ≤ N, ∀ θ ∈ Set.Ioo (t j) (t (j + 1)), θ ≠ Real.pi / 2 → ∀ᶠ z in 𝓝 p,
        Yc cs χ act (c 0) (c m) z θ = (KW cs χ c m j).mulVec fun i => (((exp ((θ : ℂ) * I) * coord cs χ (c 0) z i).im : ℝ) : ℂ)) ∧
      ∀ φ : (B → ℂ) → CS χ, (∀ᶠ w in 𝓝 (coord cs χ (c 0) p), coord cs χ (c 0) (φ w) = w) →
        ∃ D' : (B → ℂ) →L[ℝ] (B → ℂ), HasFDerivAt (fun w => avg cs χ act (c 0) (c m) (φ w)) D' (coord cs χ (c 0) p) ∧
          (∀ x : ℕ → B, HalfTurn cs χ act p N m t c x → (∃ σ, IsChain cs χ N c x σ) ∧
            (∀ (Δ : Fin N → B → ℂ) (f : Fin N → B → ℝ), (∀ k : Fin N, KW cs χ c m (k.val + 1) = KW cs χ c m k.val + vecMulVec (Δ k) (fun i => (f k i : ℂ))) →
              ∀ δ, D' δ = (2 / (Real.pi * (1 - eps χ.order ^ 2)) : ℝ) • Dt χ.order Δ f (fun k => t (k.val + 1)) δ) ∧
            (N = Fintype.card B + 1 → kap χ.order (Fintype.card B) ≤ |D'.det| ∧ Function.Injective D')) ∧
          -- (D)
          (p ∈ closure {p' : CS χ | ∃ (N' m' : ℕ) (t' : ℕ → ℝ) (c' : ℕ → B → B →₀ ℝ) (x' : ℕ → B), HalfTurn cs χ act p' N' m' t' c' x' ∧ N' = Fintype.card B + 1} →
            kap χ.order (Fintype.card B) ≤ |D'.det| ∧ Function.Injective D')

end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex

/-! ### one determinant identity -/

theorem det_block {R v r p : Type*} [CommRing R] [Fintype v] [DecidableEq v] [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p]
    (e : p ≃ v ⊕ r) (X : Matrix v p R) (F : Matrix p v R) (A : Matrix r p R) (B : Matrix p r R) (E E' : Matrix p p R)
    (hE : E * E' = 1) (hAF : A * F = 0) (hXB : X * B = 0) :
    (X * E * F).det * (A * B).det = E.det * ((X * F).det * (A * E' * B).det) := by
  have hr : ∀ (P : Matrix (v ⊕ r) p R) (Q : Matrix p (v ⊕ r) R), (P * Q).det = (P.submatrix id e.symm).det * (Q.submatrix e.symm id).det := by
    intro P Q
    rw [← det_mul, submatrix_mul_equiv, submatrix_id_id]
  have h1 : fromRows X A * (E * fromCols F (E' * B)) = fromBlocks (X * E * F) 0 (A * E * F) (A * B) := by
    rw [mul_fromCols, fromRows_mul_fromCols]
    congr 1
    · rw [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc E, hE, Matrix.one_mul, hXB]
    · rw [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc E, hE, Matrix.one_mul]
  have h2 : fromRows X A * fromCols F (E' * B) = fromBlocks (X * F) (X * E' * B) 0 (A * E' * B) := by
    rw [fromRows_mul_fromCols, hAF, Matrix.mul_assoc, Matrix.mul_assoc]
  have h3 : ((E * fromCols F (E' * B)).submatrix e.symm id).det = E.det * ((fromCols F (E' * B)).submatrix e.symm id).det := by
    rw [← det_submatrix_equiv_self e.symm E, ← det_mul, submatrix_mul_equiv]
  have h4 := hr (fromRows X A) (E * fromCols F (E' * B))
  have h5 := hr (fromRows X A) (fromCols F (E' * B))
  rw [h1, det_fromBlocks_zero₁₂] at h4
  rw [h2, det_fromBlocks_zero₂₁] at h5
  rw [h4, h3, h5]; ring

theorem det_block_lin {k V R P : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup R] [Module k R] [FiniteDimensional k R]
    [AddCommGroup P] [Module k P] [FiniteDimensional k P] (hd : Module.finrank k P = Module.finrank k V + Module.finrank k R)
    (X : P →ₗ[k] V) (F : V →ₗ[k] P) (A : P →ₗ[k] R) (B : R →ₗ[k] P) (E E' : P →ₗ[k] P)
    (hE : E ∘ₗ E' = LinearMap.id) (hAF : A ∘ₗ F = 0) (hXB : X ∘ₗ B = 0) :
    LinearMap.det (X ∘ₗ E ∘ₗ F) * LinearMap.det (A ∘ₗ B) = LinearMap.det E * (LinearMap.det (X ∘ₗ F) * LinearMap.det (A ∘ₗ E' ∘ₗ B)) := by
  classical
  let bV := Module.finBasis k V
  let bR := Module.finBasis k R
  let bP := Module.finBasis k P
  have e : Fin (Module.finrank k P) ≃ Fin (Module.finrank k V) ⊕ Fin (Module.finrank k R) :=
    (finCongr hd).trans finSumFinEquiv.symm
  have key := det_block e (LinearMap.toMatrix bP bV X) (LinearMap.toMatrix bV bP F) (LinearMap.toMatrix bP bR A) (LinearMap.toMatrix bR bP B)
    (LinearMap.toMatrix bP bP E) (LinearMap.toMatrix bP bP E')
    (by rw [← LinearMap.toMatrix_comp, hE, LinearMap.toMatrix_id]) (by rw [← LinearMap.toMatrix_comp, hAF, map_zero])
    (by rw [← LinearMap.toMatrix_comp, hXB, map_zero])
  simp only [← LinearMap.toMatrix_comp, LinearMap.det_toMatrix, LinearMap.comp_assoc] at key
  exact key

/-! ### one-variable calculus -/

/-- `H_χ(u) = (1+ε)² cos((1-ε)u - χ) - (1-ε)² cos((1+ε)u + χ)` -/
noncomputable def Hf (ε χ u : ℝ) : ℝ := (1 + ε) ^ 2 * Real.cos ((1 - ε) * u - χ) - (1 - ε) ^ 2 * Real.cos ((1 + ε) * u + χ)

theorem Hf_concave {ε χ : ℝ} (hε : 0 ≤ ε) (hχ : 0 ≤ χ) (h : χ + ε * Real.pi ≤ Real.pi) : ConcaveOn ℝ (Set.Icc 0 Real.pi) (Hf ε χ) := by
  have d1 : ∀ x, HasDerivAt (Hf ε χ) (-((1 + ε) ^ 2 * (1 - ε)) * Real.sin ((1 - ε) * x - χ) + (1 - ε) ^ 2 * (1 + ε) * Real.sin ((1 + ε) * x + χ)) x := by
    intro x
    have a : HasDerivAt (fun u : ℝ => (1 - ε) * u - χ) (1 - ε) x := by simpa using ((hasDerivAt_id x).const_mul (1 - ε)).sub_const χ
    have b : HasDerivAt (fun u : ℝ => (1 + ε) * u + χ) (1 + ε) x := by simpa using ((hasDerivAt_id x).const_mul (1 + ε)).add_const χ
    have := (a.cos.const_mul ((1 + ε) ^ 2)).sub (b.cos.const_mul ((1 - ε) ^ 2))
    refine HasDerivAt.congr_deriv this ?_
    ring
  have d2 : ∀ x, HasDerivAt (fun x => -((1 + ε) ^ 2 * (1 - ε)) * Real.sin ((1 - ε) * x - χ) + (1 - ε) ^ 2 * (1 + ε) * Real.sin ((1 + ε) * x + χ))
      (-2 * ((1 + ε) * (1 - ε)) ^ 2 * (Real.sin x * Real.sin (χ + ε * x))) x := by
    intro x
    have a : HasDerivAt (fun u : ℝ => (1 - ε) * u - χ) (1 - ε) x := by simpa using ((hasDerivAt_id x).const_mul (1 - ε)).sub_const χ
    have b : HasDerivAt (fun u : ℝ => (1 + ε) * u + χ) (1 + ε) x := by simpa using ((hasDerivAt_id x).const_mul (1 + ε)).add_const χ
    have := (a.sin.const_mul (-((1 + ε) ^ 2 * (1 - ε)))).add (b.sin.const_mul ((1 - ε) ^ 2 * (1 + ε)))
    refine HasDerivAt.congr_deriv this ?_
    have e1 : (1 - ε) * x - χ = x - (χ + ε * x) := by ring
    have e2 : (1 + ε) * x + χ = x + (χ + ε * x) := by ring
    rw [e1, e2, Real.cos_sub x, Real.cos_add x]; ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (fun x _ => (d1 x).continuousAt.continuousWithinAt)
    (fun x _ => (d1 x).hasDerivWithinAt) (fun x _ => (d2 x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  have s1 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
  have s2 : 0 ≤ Real.sin (χ + ε * x) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have := mul_nonneg hε hx.1.le; linarith
    · have := mul_le_mul_of_nonneg_left hx.2.le hε; linarith
  have := mul_nonneg s1 s2
  have h2 := mul_nonneg (sq_nonneg ((1 + ε) * (1 - ε))) this
  nlinarith [h2]

/-- the norm square of a sum of numbers `r_k e^(iθ_k)` -/
theorem normSq_sum_exp {ι : Type*} [Fintype ι] (r θ : ι → ℝ) :
    normSq (∑ k, (r k : ℂ) * exp ((θ k : ℝ) * I)) = ∑ j, ∑ k, r j * r k * Real.cos (θ k - θ j) := by
  have hre : (∑ k, (r k : ℂ) * exp ((θ k : ℝ) * I)).re = ∑ k, r k * Real.cos (θ k) := by
    rw [re_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  have him : (∑ k, (r k : ℂ) * exp ((θ k : ℝ) * I)).im = ∑ k, r k * Real.sin (θ k) := by
    rw [im_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  rw [normSq_apply, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.cos_sub]; ring

/-- the real determinant of `c ↦ α c + β c̄` -/
theorem det_conj (α β : ℂ) (f : ℂ →ₗ[ℝ] ℂ) (hf : ∀ c, f c = α * c + β * (starRingEnd ℂ) c) : LinearMap.det f = normSq α - normSq β := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, hf, normSq_apply]
  simp
  ring

/-! ### the ordered simplex -/

theorem OS_convex (N : ℕ) : Convex ℝ (OS N) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  refine ⟨fun i j hij => ?_, fun k => ⟨?_, ?_⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha) (mul_le_mul_of_nonneg_left (hy hij) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx' k).1) (mul_nonneg hb (hy' k).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x k + b * y k ≤ a * Real.pi + b * Real.pi := add_le_add (mul_le_mul_of_nonneg_left (hx' k).2 ha) (mul_le_mul_of_nonneg_left (hy' k).2 hb)
      _ = Real.pi := by rw [← add_mul, hab, one_mul]

theorem vtx_mem (N j : ℕ) : vtx N j ∈ OS N := by
  have hp := Real.pi_pos.le
  refine ⟨fun a b hab => ?_, fun k => ?_⟩
  · unfold vtx
    have hab' : a.val ≤ b.val := hab
    by_cases h1 : a.val < j
    · rw [if_pos h1]; split_ifs <;> simp [hp]
    · rw [if_neg h1, if_neg (by omega)]
  · unfold vtx; split_ifs <;> simp [hp]

/-- a concave function on `T` that is at least `m` at the vertices is at least `m` on `T` -/
theorem ge_of_vtx {N : ℕ} {g : (Fin N → ℝ) → ℝ} (hg : ConcaveOn ℝ (OS N) g) {m : ℝ} (hv : ∀ j, m ≤ g (vtx N j)) {t : Fin N → ℝ} (ht : t ∈ OS N) : m ≤ g t := by
  have hp := Real.pi_pos
  let u : ℕ → ℝ := fun j => if j = 0 then 0 else if h : j - 1 < N then t ⟨j - 1, h⟩ else Real.pi
  have u0 : u 0 = 0 := by simp [u]
  have uk : ∀ k : Fin N, u (k.val + 1) = t k := by intro k; simp [u]
  have uN : u (N + 1) = Real.pi := by simp [u]
  have um : ∀ j ∈ Finset.range (N + 1), 0 ≤ (u (j + 1) - u j) / Real.pi := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine div_nonneg (sub_nonneg.2 ?_) hp.le
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [u0]
      by_cases h : 0 < N
      · rw [uk ⟨0, h⟩]; exact (ht.2 _).1
      · have : N = 0 := by omega
        subst this; rw [uN]; exact hp.le
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [uk ⟨i, by omega⟩]
      by_cases h : i + 1 < N
      · rw [uk ⟨i + 1, h⟩]; exact ht.1 (by simp [Fin.le_def])
      · have : i + 1 = N := by omega
        rw [this, uN]; exact (ht.2 _).2
  have us : ∑ j ∈ Finset.range (N + 1), (u (j + 1) - u j) / Real.pi = 1 := by
    rw [← Finset.sum_div, Finset.sum_range_sub, u0, uN, sub_zero, div_self hp.ne']
  have ut : ∑ j ∈ Finset.range (N + 1), ((u (j + 1) - u j) / Real.pi) • vtx N j = t := by
    funext k
    rw [Finset.sum_apply]
    have : ∀ j ∈ Finset.range (N + 1), (((u (j + 1) - u j) / Real.pi) • vtx N j) k = if j ∈ Finset.range (k.val + 1) then u (j + 1) - u j else 0 := by
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul, vtx, Finset.mem_range]
      by_cases h : k.val < j
      · rw [if_pos h, if_neg (by omega), mul_zero]
      · rw [if_neg h, if_pos (by omega), div_mul_cancel₀ _ hp.ne']
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
    have h2 : (Finset.range (N + 1)).filter (fun j => j ∈ Finset.range (k.val + 1)) = Finset.range (k.val + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := k.2; omega
    rw [h2, Finset.sum_range_sub, u0, uk, sub_zero]
  have J := hg.le_map_sum (t := Finset.range (N + 1)) (w := fun j => (u (j + 1) - u j) / Real.pi) (p := fun j => vtx N j) um us (fun j _ => vtx_mem N j)
  rw [ut] at J
  refine le_trans ?_ J
  calc m = ∑ j ∈ Finset.range (N + 1), ((u (j + 1) - u j) / Real.pi) • m := by rw [← Finset.sum_smul, us, one_smul]
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
        simp only [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hv j) (um j hj)

end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex

/-! ### the function `G` -/

/-- `G(t) = (1+ε)² |∑ c_k e^(i(1-ε)t_k)|² - (1-ε)² |∑ c_k e^(-i(1+ε)t_k)|²` -/
noncomputable def GG {N : ℕ} (ε : ℝ) (c : Fin N → ℂ) (t : Fin N → ℝ) : ℝ :=
  (1 + ε) ^ 2 * normSq (∑ k, c k * exp (((1 - ε) * t k : ℝ) * I)) - (1 - ε) ^ 2 * normSq (∑ k, c k * exp ((-((1 + ε) * t k) : ℝ) * I))

/-- partial sums -/
noncomputable def PS {N : ℕ} {M : Type*} [AddCommMonoid M] (ψ : Fin N → M) (j : ℕ) : M := ∑ k, if k.val < j then ψ k else 0

theorem PS_zero {N : ℕ} {M : Type*} [AddCommMonoid M] (ψ : Fin N → M) : PS ψ 0 = 0 := by simp [PS]

theorem PS_top {N : ℕ} {M : Type*} [AddCommMonoid M] (ψ : Fin N → M) : PS ψ N = ∑ k, ψ k := by
  unfold PS; exact Finset.sum_congr rfl fun k _ => if_pos k.2

theorem PS_succ {N : ℕ} {M : Type*} [AddCommMonoid M] (ψ : Fin N → M) (k : Fin N) : PS ψ (k.val + 1) = PS ψ k.val + ψ k := by
  have h : ∀ i : Fin N, (if i.val < k.val + 1 then ψ i else 0) = (if i.val < k.val then ψ i else 0) + if i = k then ψ i else 0 := by
    intro i
    by_cases h1 : i = k
    · subst h1; simp
    · have h2 : i.val ≠ k.val := fun h => h1 (Fin.ext h)
      by_cases h3 : i.val < k.val
      · rw [if_pos (by omega), if_pos h3, if_neg h1, add_zero]
      · rw [if_neg (by omega), if_neg h3, if_neg h1, add_zero]
  unfold PS
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k ψ, if_pos (Finset.mem_univ _)]

theorem PS_mono {N : ℕ} {ψ : Fin N → ℝ} (h : ∀ k, 0 ≤ ψ k) {i j : ℕ} (hij : i ≤ j) : PS ψ i ≤ PS ψ j := by
  unfold PS
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h1 : k.val < i
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]; split_ifs
    · exact h k
    · exact le_rfl

theorem PS_le_top {N : ℕ} {ψ : Fin N → ℝ} (h : ∀ k, 0 ≤ ψ k) (j : ℕ) : PS ψ j ≤ ∑ k, ψ k := by
  unfold PS
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · exact le_rfl
  · exact h k

theorem Hf_neg (ε χ u : ℝ) : Hf ε (-χ) (-u) = Hf ε χ u := by
  unfold Hf
  rw [show (1 - ε) * -u - -χ = -((1 - ε) * u - χ) by ring, show (1 + ε) * -u + -χ = -((1 + ε) * u + χ) by ring, Real.cos_neg, Real.cos_neg]

theorem concave_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (g : ι → E → ℝ)
    (h : ∀ i ∈ s, ConcaveOn ℝ S (g i)) : ConcaveOn ℝ S (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (𝕜 := ℝ) (0 : ℝ) hS
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine this.congr fun x _ => ?_
    simp [Finset.sum_insert ha]

theorem Hf_pair {N : ℕ} {ε χ : ℝ} (hε : 0 ≤ ε) (hχ : 0 ≤ χ) (h : χ + ε * Real.pi ≤ Real.pi) {j k : Fin N} (hjk : j ≤ k) :
    ConcaveOn ℝ (OS N) (fun t => Hf ε χ (t k - t j)) := by
  have H := Hf_concave hε hχ h
  refine ⟨OS_convex N, fun x hx y hy a b ha hb hab => ?_⟩
  have hm : ∀ z ∈ OS N, z k - z j ∈ Set.Icc 0 Real.pi := fun z hz =>
    ⟨sub_nonneg.2 (hz.1 hjk), by have := (hz.2 k).2; have := (hz.2 j).1; linarith⟩
  have := H.2 (hm x hx) (hm y hy) ha hb hab
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- the numbers `c_k` are chords of a circle, and `G` is concave on `T` -/
theorem GG_concave {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {q : ℂ} (hq : q ≠ 0) (c : Fin N → ℂ) (S : ℕ → ℂ) (hc : ∀ k : Fin N, q * c k = S (k.val + 1) - S k.val)
    (ψ : Fin N → ℝ) (hψ : ∀ k, 0 ≤ ψ k) (hsum : ∑ k, ψ k + ε * Real.pi ≤ Real.pi) (hS : ∀ k : Fin N, S (k.val + 1) = exp ((-ψ k : ℝ) * I) * S k.val) :
    ConcaveOn ℝ (OS N) (GG ε c) := by
  have hSj : ∀ j, j ≤ N → S j = S 0 * exp ((-PS ψ j : ℝ) * I) := by
    intro j
    induction j with
    | zero => intro _; simp [PS_zero]
    | succ j ih =>
      intro hj
      have h1 := hS ⟨j, hj⟩
      have h2 := PS_succ ψ ⟨j, hj⟩
      simp only at h1 h2
      rw [h1, ih (by omega), h2]
      rw [show ((-(PS ψ j + ψ ⟨j, hj⟩) : ℝ) : ℂ) * I = ((-ψ ⟨j, hj⟩ : ℝ) : ℂ) * I + ((-PS ψ j : ℝ) : ℂ) * I by push_cast; ring, exp_add]; ring
  let χ : Fin N → ℝ := fun k => PS ψ k.val + ψ k / 2
  let ρ : Fin N → ℝ := fun k => Real.sin (ψ k / 2)
  let w : ℂ := -2 * I * S 0 / q
  have hc' : ∀ k, c k = w * ((ρ k : ℂ) * exp ((-χ k : ℝ) * I)) := by
    intro k
    have h1 := hc k
    rw [hSj _ k.2, hSj _ k.2.le, PS_succ] at h1
    have e1 : exp ((-(PS ψ k.val + ψ k) : ℝ) * I) = exp ((-χ k : ℝ) * I) * exp (-((ψ k / 2 : ℝ) : ℂ) * I) := by
      rw [← exp_add]; congr 1; simp only [χ]; push_cast; ring
    have e2 : exp ((-PS ψ k.val : ℝ) * I) = exp ((-χ k : ℝ) * I) * exp (((ψ k / 2 : ℝ) : ℂ) * I) := by
      rw [← exp_add]; congr 1; simp only [χ]; push_cast; ring
    have e3 : (ρ k : ℂ) = (exp (-((ψ k / 2 : ℝ) : ℂ) * I) - exp (((ψ k / 2 : ℝ) : ℂ) * I)) * I / 2 := by
      simp only [ρ]; rw [ofReal_sin, Complex.sin]
    rw [e1, e2] at h1
    have hw : q * w = -2 * I * S 0 := by simp only [w]; field_simp
    apply mul_left_cancel₀ hq
    rw [h1, e3, ← mul_assoc q w, hw]
    generalize exp ((-χ k : ℝ) * I) = x
    generalize exp (-((ψ k / 2 : ℝ) : ℂ) * I) = y
    generalize exp (((ψ k / 2 : ℝ) : ℂ) * I) = z
    linear_combination (S 0 * x * (y - z)) * I_sq
  have key : ∀ t, GG ε c t = normSq w * ∑ j, ∑ k, ρ j * ρ k * Hf ε (χ k - χ j) (t k - t j) := by
    intro t
    have s1 : ∑ k, c k * exp (((1 - ε) * t k : ℝ) * I) = w * ∑ k, (ρ k : ℂ) * exp ((((1 - ε) * t k - χ k : ℝ)) * I) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc' k, show ((((1 - ε) * t k - χ k : ℝ)) : ℂ) * I = ((-χ k : ℝ) : ℂ) * I + (((1 - ε) * t k : ℝ) : ℂ) * I by push_cast; ring, exp_add]; ring
    have s2 : ∑ k, c k * exp ((-((1 + ε) * t k) : ℝ) * I) = w * ∑ k, (ρ k : ℂ) * exp (((-((1 + ε) * t k + χ k) : ℝ)) * I) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc' k, show ((-((1 + ε) * t k + χ k) : ℝ) : ℂ) * I = ((-χ k : ℝ) : ℂ) * I + ((-((1 + ε) * t k) : ℝ) : ℂ) * I by push_cast; ring, exp_add]; ring
    unfold GG
    rw [s1, s2, normSq_mul, normSq_mul, normSq_sum_exp, normSq_sum_exp]
    have : ∀ x y z u v : ℝ, x * (z * u) - y * (z * v) = z * (x * u - y * v) := by intros; ring
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Hf
    rw [show (1 - ε) * t k - χ k - ((1 - ε) * t j - χ j) = (1 - ε) * (t k - t j) - (χ k - χ j) by ring,
      show -((1 + ε) * t k + χ k) - -((1 + ε) * t j + χ j) = -((1 + ε) * (t k - t j) + (χ k - χ j)) by ring, Real.cos_neg]
    ring
  have hρ : ∀ k, 0 ≤ ρ k := by
    intro k
    have h1 := hψ k
    have h2 : ψ k ≤ ∑ k, ψ k := Finset.single_le_sum (fun i _ => hψ i) (Finset.mem_univ k)
    have h3 := mul_nonneg hε Real.pi_pos.le
    have h4 := Real.pi_pos
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith
  have hχ : ∀ j k : Fin N, j ≤ k → 0 ≤ χ k - χ j ∧ χ k - χ j ≤ ∑ k, ψ k := by
    intro j k hjk
    have a0 : 0 ≤ PS ψ j.val := by have := PS_mono hψ (Nat.zero_le j.val); rwa [PS_zero] at this
    have a1 := PS_succ ψ k
    have a2 := PS_le_top hψ (k.val + 1)
    have a3 := hψ k
    have a4 := hψ j
    simp only [χ]
    rcases eq_or_lt_of_le hjk with h | h
    · subst h; simp; exact Finset.sum_nonneg fun i _ => hψ i
    · have b1 : PS ψ (j.val + 1) ≤ PS ψ k.val := PS_mono hψ h
      rw [PS_succ] at b1
      constructor <;> linarith
  have hpair : ∀ j k : Fin N, ConcaveOn ℝ (OS N) (fun t => ρ j * ρ k * Hf ε (χ k - χ j) (t k - t j)) := by
    intro j k
    have h0 : ConcaveOn ℝ (OS N) (fun t => Hf ε (χ k - χ j) (t k - t j)) := by
      rcases le_total j k with h | h
      · exact Hf_pair hε (hχ j k h).1 (by linarith [(hχ j k h).2]) h
      · refine (Hf_pair hε (hχ k j h).1 (by linarith [(hχ k j h).2]) h).congr fun t _ => ?_
        simp only
        rw [← Hf_neg, neg_sub, neg_sub]
    simpa [smul_eq_mul] using h0.smul (mul_nonneg (hρ j) (hρ k))
  have hs := concave_sum (OS_convex N) Finset.univ (fun j t => ∑ k, ρ j * ρ k * Hf ε (χ k - χ j) (t k - t j)) fun j _ =>
    concave_sum (OS_convex N) Finset.univ (fun k t => ρ j * ρ k * Hf ε (χ k - χ j) (t k - t j)) fun k _ => hpair j k
  refine (hs.smul (normSq_nonneg w)).congr fun t _ => ?_
  rw [key t]; simp [smul_eq_mul]

/-- `ε` and the value of `G` where both sums are one number -/
theorem GG_eq {N : ℕ} {ε : ℝ} {c : Fin N → ℂ} {t : Fin N → ℝ} {s : ℂ} (h1 : ∑ k, c k * exp (((1 - ε) * t k : ℝ) * I) = s)
    (h2 : ∑ k, c k * exp ((-((1 + ε) * t k) : ℝ) * I) = s) : GG ε c t = 4 * ε * normSq s := by
  unfold GG; rw [h1, h2]; ring

end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex

/-! ### the objects -/

section
variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}

/-! ### the maps `X`, `F`, `A`, `B` -/

noncomputable def Xl (Δ : Fin N → J → ℂ) : (Fin N → ℂ) →ₗ[ℂ] (J → ℂ) := toLin' (Matrix.of fun i k => Δ k i)
noncomputable def Fl (f : Fin N → J → ℝ) : (J → ℂ) →ₗ[ℂ] (Fin N → ℂ) := toLin' (Matrix.of fun k i => (f k i : ℂ))
noncomputable def Al (a : Fin N → ℝ) : (Fin N → ℂ) →ₗ[ℂ] ℂ := ∑ k, (a k : ℂ) • LinearMap.proj k
noncomputable def Bl (b : Fin N → ℂ) : ℂ →ₗ[ℂ] (Fin N → ℂ) := LinearMap.pi fun k => (LinearMap.mulLeft ℂ (b k))
noncomputable def Dl (l : Fin N → ℂ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) := LinearMap.pi fun k => (LinearMap.mulLeft ℂ (l k)).comp (LinearMap.proj k)

theorem Xl_apply (Δ : Fin N → J → ℂ) (p : Fin N → ℂ) : Xl Δ p = ∑ k, p k • Δ k := by
  funext i
  rw [Xl, toLin'_apply]; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
theorem Fl_apply (f : Fin N → J → ℝ) (δ : J → ℂ) (k : Fin N) : Fl f δ k = ∑ i, (f k i : ℂ) * δ i := by
  rw [Fl, toLin'_apply]; simp [Matrix.mulVec, dotProduct]
theorem Al_apply (a : Fin N → ℝ) (p : Fin N → ℂ) : Al a p = ∑ k, (a k : ℂ) * p k := by
  simp [Al, LinearMap.sum_apply]
theorem Bl_apply (b : Fin N → ℂ) (c : ℂ) (k : Fin N) : Bl b c k = b k * c := by simp [Bl]
theorem Dl_apply (l p : Fin N → ℂ) (k : Fin N) : Dl l p k = l k * p k := by simp [Dl]
theorem Dl_det (l : Fin N → ℂ) : LinearMap.det (Dl l) = ∏ k, l k := by
  rw [Dl, LinearMap.det_pi]; refine Finset.prod_congr rfl fun k _ => ?_; simp

/-- `X Λ F` as a matrix -/
theorem XDF (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (l : Fin N → ℂ) :
    Xl Δ ∘ₗ Dl l ∘ₗ Fl f = toLin' (∑ k, l k • vecMulVec (Δ k) (fun i => (f k i : ℂ))) := by
  refine LinearMap.ext fun δ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Xl_apply, toLin'_apply, sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Dl_apply, Fl_apply, smul_mulVec]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, vecMulVec_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- the kernel vectors for `N = n + 1` -/
theorem exists_a (f : Fin N → J → ℝ) (hN : Fintype.card J < N) : ∃ a : Fin N → ℝ, a ≠ 0 ∧ Al a ∘ₗ Fl f = 0 := by
  have h : LinearMap.ker (Matrix.of fun (i : J) (k : Fin N) => f k i).mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hN)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨a, ha0, LinearMap.ext fun δ => ?_⟩
  have h1 : ∀ i, ∑ k, f k i * a k = 0 := fun i => by
    have := congrFun (LinearMap.mem_ker.1 ha) i
    simpa [Matrix.mulVec, dotProduct] using this
  rw [LinearMap.comp_apply, Al_apply, LinearMap.zero_apply]
  simp only [Fl_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : ∑ k, (a k : ℂ) * ((f k i : ℂ) * δ i) = ((∑ k, f k i * a k : ℝ) : ℂ) * δ i := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [h2, h1 i]; simp

theorem exists_b (Δ : Fin N → J → ℂ) (hN : Fintype.card J < N) : ∃ b : Fin N → ℂ, b ≠ 0 ∧ Xl Δ ∘ₗ Bl b = 0 := by
  have h : LinearMap.ker (Xl Δ) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hN)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨b, hb0, LinearMap.ext fun c => ?_⟩
  have : Bl b c = c • b := by funext k; rw [Bl_apply]; simp [mul_comm]
  rw [LinearMap.comp_apply, this, map_smul, LinearMap.mem_ker.1 hb, smul_zero, LinearMap.zero_apply]

/-- `∑ a_k b_k ≠ 0` -/
theorem ab_ne {f : Fin N → J → ℝ} {Δ : Fin N → J → ℂ} (hN : N = Fintype.card J + 1) (hinj : Function.Injective (Xl Δ ∘ₗ Fl f)) {a : Fin N → ℝ} (ha : a ≠ 0)
    (hA : Al a ∘ₗ Fl f = 0) {b : Fin N → ℂ} (hb : b ≠ 0) (hB : Xl Δ ∘ₗ Bl b = 0) : ∑ k, (a k : ℂ) * b k ≠ 0 := by
  intro h0
  have hF : Function.Injective (Fl f) := by
    intro x y hxy; apply hinj; rw [LinearMap.comp_apply, LinearMap.comp_apply, hxy]
  have hA1 : LinearMap.range (Al a) = ⊤ := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
    rw [LinearMap.range_eq_top]
    intro z
    refine ⟨Pi.single k (z / a k), ?_⟩
    have hk' : (a k : ℂ) ≠ 0 := by exact_mod_cast hk
    rw [Al_apply, Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]; field_simp
    · intro i _ hik; rw [Pi.single_eq_of_ne hik, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := LinearMap.finrank_range_add_finrank_ker (Al a)
  rw [hA1, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  have h2 : Module.finrank ℂ (LinearMap.range (Fl f)) = Fintype.card J := by
    rw [LinearMap.finrank_range_of_inj hF, Module.finrank_fintype_fun_eq_card]
  have h3 : LinearMap.range (Fl f) = LinearMap.ker (Al a) := by
    refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.2 hA) ?_
    omega
  have h4 : b ∈ LinearMap.ker (Al a) := by rw [LinearMap.mem_ker, Al_apply]; exact h0
  rw [← h3] at h4
  obtain ⟨δ, hδ⟩ := h4
  have h5 : Xl Δ b = 0 := by
    have := LinearMap.congr_fun hB 1
    have h6 : Bl b 1 = b := by funext k; rw [Bl_apply, mul_one]
    rwa [LinearMap.comp_apply, h6, LinearMap.zero_apply] at this
  have h7 : δ = 0 := by
    apply hinj; rw [LinearMap.comp_apply, hδ, h5, map_zero]
  rw [h7, map_zero] at hδ
  exact hb hδ.symm

/-! ### step 1: the points `S_j` -/

/-- the weights `1` before the crossing number `j` and `-ζ²` after it -/
noncomputable def wt (N h j : ℕ) : Fin N → ℂ := fun k => if k.val < j then 1 else -(zeta h ^ 2)

theorem zeta_ne (h : ℕ) : zeta h ≠ 0 := exp_ne_zero _

theorem wt_ne (N h j : ℕ) (k : Fin N) : wt N h j k ≠ 0 := by
  unfold wt; split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.2 (pow_ne_zero _ (zeta_ne h))

theorem Kj_eq (K0 : Matrix J J ℂ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (j : ℕ) :
    Kj K0 Δ f j = K0 + PS (fun k => vecMulVec (Δ k) (fun i => (f k i : ℂ))) j := rfl

theorem wt_sum {h : ℕ} {K0 : Matrix J J ℂ} {Δ : Fin N → J → ℂ} {f : Fin N → J → ℝ} (hc : Kj K0 Δ f N = (-(zeta h ^ 2)⁻¹) • K0) (j : ℕ) :
    ∑ k, wt N h j k • vecMulVec (Δ k) (fun i => (f k i : ℂ)) = (1 + zeta h ^ 2) • Kj K0 Δ f j := by
  have h1 : ∀ k : Fin N, wt N h j k • vecMulVec (Δ k) (fun i => (f k i : ℂ)) =
      (-(zeta h ^ 2)) • vecMulVec (Δ k) (fun i => (f k i : ℂ)) + (1 + zeta h ^ 2) • (if k.val < j then vecMulVec (Δ k) (fun i => (f k i : ℂ)) else 0) := by
    intro k; unfold wt
    split_ifs
    · rw [← add_smul]; congr 1; ring
    · rw [smul_zero, add_zero]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  have h2 : ∑ k, vecMulVec (Δ k) (fun i => (f k i : ℂ)) = (-(zeta h ^ 2)⁻¹) • K0 - K0 := by
    rw [← hc, Kj_eq, PS_top, add_sub_cancel_left]
  rw [h2, smul_sub, smul_smul]
  have h3 : -(zeta h ^ 2) * -(zeta h ^ 2)⁻¹ = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 (zeta_ne h))]
  rw [h3, neg_smul, sub_neg_eq_add, Kj, smul_add]
  simp only [add_smul, one_smul]

theorem wt_prod (h : ℕ) (k : Fin N) : ∏ i, wt N h k.val i = -(zeta h ^ 2) * ∏ i, wt N h (k.val + 1) i := by
  have h1 : ∀ i : Fin N, wt N h k.val i = (if i = k then -(zeta h ^ 2) else 1) * wt N h (k.val + 1) i := by
    intro i; unfold wt
    by_cases h1 : i = k
    · subst h1; simp
    · have h2 : i.val ≠ k.val := fun h => h1 (Fin.ext h)
      by_cases h3 : i.val < k.val
      · rw [if_pos h3, if_neg h1, if_pos (by omega), one_mul]
      · rw [if_neg h3, if_neg h1, if_neg (by omega), one_mul]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)]

/-- `S_j = ∑ λ_k⁻¹ c_k` for the weights `λ` of `j` -/
noncomputable def Sj (h : ℕ) (c : Fin N → ℂ) (j : ℕ) : ℂ := ∑ k, (wt N h j k)⁻¹ * c k

theorem Sj_succ (h : ℕ) (c : Fin N → ℂ) (k : Fin N) : (1 + (zeta h ^ 2)⁻¹) * c k = Sj h c (k.val + 1) - Sj h c k.val := by
  unfold Sj
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · unfold wt; rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), inv_neg]; ring
  · intro i _ hik
    have h2 : i.val ≠ k.val := fun h => hik (Fin.ext h)
    unfold wt
    by_cases h3 : i.val < k.val
    · rw [if_pos h3, if_pos (by omega), sub_self]
    · rw [if_neg h3, if_neg (by omega), sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the determinant of `K_j` is a constant times the product of the weights times `S_j` -/
theorem det_Kj {h : ℕ} {K0 : Matrix J J ℂ} {Δ : Fin N → J → ℂ} {f : Fin N → J → ℝ} (hN : N = Fintype.card J + 1) (hc : Kj K0 Δ f N = (-(zeta h ^ 2)⁻¹) • K0)
    {a : Fin N → ℝ} (hA : Al a ∘ₗ Fl f = 0) {b : Fin N → ℂ} (hB : Xl Δ ∘ₗ Bl b = 0) (j : ℕ) :
    (1 + zeta h ^ 2) ^ Fintype.card J * (Kj K0 Δ f j).det * (∑ k, (a k : ℂ) * b k) =
      (∏ k, wt N h j k) * (LinearMap.det (Xl Δ ∘ₗ Fl f) * Sj h (fun k => (a k : ℂ) * b k) j) := by
  have H := det_block_lin (k := ℂ) (by simp [hN]) (Xl Δ) (Fl f) (Al a) (Bl b) (Dl (wt N h j)) (Dl fun k => (wt N h j k)⁻¹)
    (LinearMap.ext fun p => funext fun k => by
      rw [LinearMap.comp_apply, Dl_apply, Dl_apply, ← mul_assoc, mul_inv_cancel₀ (wt_ne _ _ _ _), one_mul]; rfl) hA hB
  rw [XDF, wt_sum hc, LinearMap.det_toLin', det_smul, Dl_det, LinearMap.det_ring, LinearMap.det_ring] at H
  have e1 : (Al a ∘ₗ Bl b) 1 = ∑ k, (a k : ℂ) * b k := by
    rw [LinearMap.comp_apply, Al_apply]; simp only [Bl_apply, mul_one]
  have e2 : (Al a ∘ₗ (Dl fun k => (wt N h j k)⁻¹) ∘ₗ Bl b) 1 = Sj h (fun k => (a k : ℂ) * b k) j := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Al_apply, Sj]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Dl_apply, Bl_apply, mul_one]; ring
  rw [e1, e2] at H
  exact H

end
end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex
open scoped ComplexConjugate

theorem nsq_exp (θ : ℝ) : normSq (exp ((θ : ℝ) * I)) = 1 := by
  rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]

theorem conj_exp (θ : ℝ) : conj (exp ((θ : ℝ) * I)) = exp ((-θ : ℝ) * I) := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I]; congr 1; push_cast; ring

theorem exp_neg_mul (θ : ℝ) : exp ((θ : ℝ) * I) * exp ((-θ : ℝ) * I) = 1 := by
  rw [← exp_add, show ((θ : ℝ) : ℂ) * I + ((-θ : ℝ) : ℂ) * I = 0 by push_cast; ring, exp_zero]

theorem eps_pos (h : ℕ) : 0 < eps h := by unfold eps; positivity

theorem E_conj (h : ℕ) (t : ℝ) (z : ℂ) : E h t z = (((1 - eps h) / 2 : ℝ) : ℂ) * exp (((1 + eps h) * t : ℝ) * I) * z +
    (((1 + eps h) / 2 : ℝ) : ℂ) * exp ((-((1 - eps h) * t) : ℝ) * I) * conj z := by
  have e1 : exp (((1 + eps h) * t : ℝ) * I) = exp ((eps h * t : ℝ) * I) * exp ((t : ℝ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have e2 : exp ((-((1 - eps h) * t) : ℝ) * I) = exp ((eps h * t : ℝ) * I) * exp ((-t : ℝ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have e3 : ∀ w : ℂ, (w.re : ℂ) - ((eps h * w.im : ℝ) : ℂ) * I = (((1 - eps h) / 2 : ℝ) : ℂ) * w + (((1 + eps h) / 2 : ℝ) : ℂ) * conj w := by
    intro w
    apply Complex.ext <;> simp <;> ring
  change exp ((eps h * t : ℝ) * I) * (((exp ((t : ℝ) * I) * z).re : ℂ) - ((eps h * (exp ((t : ℝ) * I) * z).im : ℝ) : ℂ) * I) = _
  rw [e3, map_mul, conj_exp, e1, e2]; ring

/-- the inverse of `E_t` -/
noncomputable def EI (h : ℕ) (t : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := (((1 + eps h) / (2 * eps h) : ℝ) : ℂ) * exp ((-((1 - eps h) * t) : ℝ) * I) * conj z -
    (((1 - eps h) / (2 * eps h) : ℝ) : ℂ) * exp ((-((1 + eps h) * t) : ℝ) * I) * z
  map_add' x y := by rw [map_add]; ring
  map_smul' r x := by rw [real_smul, map_mul, conj_ofReal, RingHom.id_apply, real_smul]; ring

theorem EI_apply (h : ℕ) (t : ℝ) (z : ℂ) : EI h t z = (((1 + eps h) / (2 * eps h) : ℝ) : ℂ) * exp ((-((1 - eps h) * t) : ℝ) * I) * conj z -
    (((1 - eps h) / (2 * eps h) : ℝ) : ℂ) * exp ((-((1 + eps h) * t) : ℝ) * I) * z := rfl

theorem E_EI (h : ℕ) (t : ℝ) (z : ℂ) : E h t (EI h t z) = z := by
  have hε := (eps_pos h).ne'
  have a1 : (((1 + eps h) / 2 : ℝ) : ℂ) * (((1 + eps h) / (2 * eps h) : ℝ) : ℂ) - (((1 - eps h) / 2 : ℝ) : ℂ) * (((1 - eps h) / (2 * eps h) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_sub, ← ofReal_one]; congr 1; field_simp; ring
  have a2 : (((1 - eps h) / 2 : ℝ) : ℂ) * (((1 + eps h) / (2 * eps h) : ℝ) : ℂ) - (((1 + eps h) / 2 : ℝ) : ℂ) * (((1 - eps h) / (2 * eps h) : ℝ) : ℂ) = 0 := by
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_sub, ← ofReal_zero]; congr 1; field_simp; ring
  have p1 := exp_neg_mul ((1 + eps h) * t)
  have m1 := exp_neg_mul ((1 - eps h) * t)
  have c1 : conj (EI h t z) = (((1 + eps h) / (2 * eps h) : ℝ) : ℂ) * exp (((1 - eps h) * t : ℝ) * I) * z -
      (((1 - eps h) / (2 * eps h) : ℝ) : ℂ) * exp (((1 + eps h) * t : ℝ) * I) * conj z := by
    rw [EI_apply, map_sub, map_mul, map_mul, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_exp, conj_exp, conj_conj, neg_neg, neg_neg]
  rw [E_conj, c1, EI_apply]
  generalize exp (((1 + eps h) * t : ℝ) * I) = p at *
  generalize exp ((-((1 + eps h) * t) : ℝ) * I) = p' at *
  generalize exp (((1 - eps h) * t : ℝ) * I) = m' at *
  generalize exp ((-((1 - eps h) * t) : ℝ) * I) = m at *
  generalize (((1 + eps h) / (2 * eps h) : ℝ) : ℂ) = A at *
  generalize (((1 - eps h) / (2 * eps h) : ℝ) : ℂ) = B at *
  generalize (((1 + eps h) / 2 : ℝ) : ℂ) = C at *
  generalize (((1 - eps h) / 2 : ℝ) : ℂ) = D at *
  generalize conj z = y
  linear_combination z * a1 + p * m * y * a2 - D * B * z * p1 + C * A * z * m1

theorem E_det (h : ℕ) (t : ℝ) : LinearMap.det (E h t) = -eps h := by
  rw [det_conj _ _ (E h t) (E_conj h t), normSq_mul, normSq_mul, nsq_exp, nsq_exp, normSq_ofReal, normSq_ofReal]; ring

section
variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}

noncomputable def EE (h : ℕ) (t : Fin N → ℝ) : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ) := LinearMap.pi fun k => (E h (t k)).comp (LinearMap.proj k)
noncomputable def EEI (h : ℕ) (t : Fin N → ℝ) : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ) := LinearMap.pi fun k => (EI h (t k)).comp (LinearMap.proj k)

theorem EE_det (h : ℕ) (t : Fin N → ℝ) : LinearMap.det (EE h t) = (-eps h) ^ N := by
  rw [EE, LinearMap.det_pi]; simp [E_det]

theorem Dt_eq (h : ℕ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (t : Fin N → ℝ) :
    Dt h Δ f t = (Xl Δ).restrictScalars ℝ ∘ₗ EE h t ∘ₗ (Fl f).restrictScalars ℝ := by
  refine LinearMap.ext fun δ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, Xl_apply]
  change ∑ k, E h (t k) (∑ i, (f k i : ℂ) * δ i) • Δ k = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fl_apply]; rfl

/-- the real determinant of `A E⁻¹ B` is `-G/(4ε²)` -/
theorem M_det (h : ℕ) (a : Fin N → ℝ) (b : Fin N → ℂ) (t : Fin N → ℝ) :
    LinearMap.det ((Al a).restrictScalars ℝ ∘ₗ EEI h t ∘ₗ (Bl b).restrictScalars ℝ) = -(GG (eps h) (fun k => (a k : ℂ) * b k) t) / (4 * eps h ^ 2) := by
  have hε := (eps_pos h).ne'
  have H := det_conj (-((((1 - eps h) / (2 * eps h) : ℝ) : ℂ) * ∑ k, (a k : ℂ) * b k * exp ((-((1 + eps h) * t k) : ℝ) * I)))
    ((((1 + eps h) / (2 * eps h) : ℝ) : ℂ) * conj (∑ k, (a k : ℂ) * b k * exp (((1 - eps h) * t k : ℝ) * I)))
    ((Al a).restrictScalars ℝ ∘ₗ EEI h t ∘ₗ (Bl b).restrictScalars ℝ) (by
      intro c
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, Al_apply]
      have : ∀ k, EEI h t (Bl b c) k = EI h (t k) (b k * c) := fun k => by rw [← Bl_apply]; rfl
      rw [map_sum, Finset.mul_sum, Finset.mul_sum, neg_mul, Finset.sum_mul, Finset.sum_mul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [this, EI_apply, map_mul, map_mul, map_mul, conj_ofReal, conj_exp]; ring)
  rw [H, normSq_neg, normSq_mul, normSq_mul, normSq_conj, normSq_ofReal, normSq_ofReal]
  simp only [GG]
  generalize normSq (∑ k, (a k : ℂ) * b k * exp ((-((1 + eps h) * t k) : ℝ) * I)) = P
  generalize normSq (∑ k, (a k : ℂ) * b k * exp (((1 - eps h) * t k : ℝ) * I)) = Q
  field_simp; ring

/-! ### the theorem -/

theorem zeta_sq (h : ℕ) : zeta h ^ 2 = exp ((2 * (Real.pi / (h + 2)) : ℝ) * I) := by
  rw [zeta, ← exp_nat_mul]; congr 1; push_cast; ring

theorem q_ne {h : ℕ} (hh : 0 < h) : 1 + (zeta h ^ 2)⁻¹ ≠ 0 := by
  intro h0
  have h1 : zeta h ^ 2 = -1 := by
    have h1 : (zeta h ^ 2)⁻¹ = -1 := by linear_combination h0
    rw [← inv_inv (zeta h ^ 2), h1]; norm_num
  have h2 := congrArg Complex.re h1
  rw [zeta_sq, exp_ofReal_mul_I_re] at h2
  have h3 : (0:ℝ) < h := by exact_mod_cast hh
  have h4 : 0 < Real.cos (Real.pi / (h + 2)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / (h + 2) := by positivity
      linarith [Real.pi_pos]
    · apply div_lt_div_of_pos_left Real.pi_pos (by norm_num); linarith
  rw [Real.cos_two_mul] at h2
  simp at h2
  exact h4.ne' h2

theorem XF_inj {h : ℕ} (hh : 0 < h) {K0 : Matrix J J ℂ} {Δ : Fin N → J → ℂ} {f : Fin N → J → ℝ} (h0 : K0.det ≠ 0)
    (hc : Kj K0 Δ f N = (-(zeta h ^ 2)⁻¹) • K0) : LinearMap.det (Xl Δ ∘ₗ Fl f) ≠ 0 := by
  have h1 := XDF Δ f (fun _ => 1)
  have h2 : Dl (fun _ : Fin N => (1:ℂ)) = LinearMap.id := by
    refine LinearMap.ext fun p => funext fun k => ?_; rw [Dl_apply, one_mul]; rfl
  rw [h2, LinearMap.id_comp] at h1
  have h3 : ∑ k, (1:ℂ) • vecMulVec (Δ k) (fun i => (f k i : ℂ)) = (-(1 + (zeta h ^ 2)⁻¹)) • K0 := by
    simp only [one_smul]
    rw [← PS_top, ← add_sub_cancel_left K0 (PS _ N), ← Kj_eq, hc, neg_smul, neg_smul, add_smul, one_smul]; abel
  rw [h1, h3, LinearMap.det_toLin', det_smul]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (q_ne hh))) h0

theorem inj_of_det {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] {f : V →ₗ[k] V} (h : LinearMap.det f ≠ 0) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]; by_contra h1; exact h (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h1)

theorem det_of_inj {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] {f : V →ₗ[k] V} (h : Function.Injective f) : LinearMap.det f ≠ 0 :=
  fun h1 => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h1 (LinearMap.ker_eq_bot.2 h)

/-- the angle of the chord number `k` -/
noncomputable def psi (h : ℕ) (τ : Fin N → ℤ) (k : Fin N) : ℝ := ((h : ℝ) - τ k) * (Real.pi / (h + 2))

theorem zeta_step (h : ℕ) (τ : Fin N → ℤ) (k : Fin N) : -(zeta h ^ 2) * zeta h ^ τ k = exp ((-psi h τ k : ℝ) * I) := by
  have h0 : ((h : ℝ) + 2) ≠ 0 := by positivity
  rw [neg_mul, ← zpow_natCast, ← zpow_add₀ (zeta_ne h), zeta, ← exp_int_mul, neg_eq_neg_one_mul, ← exp_pi_mul_I, ← exp_add]
  rw [show exp ((-psi h τ k : ℝ) * I) = exp ((-psi h τ k : ℝ) * I + 2 * Real.pi * I) by rw [exp_add, exp_two_pi_mul_I, mul_one]]
  congr 1
  have : Real.pi = (h + 2) * (Real.pi / (h + 2)) := by field_simp
  have h2 : (Real.pi : ℂ) = ((h + 2) * (Real.pi / (h + 2)) : ℝ) := by exact_mod_cast this
  unfold psi
  rw [h2]; push_cast
  have h3 : ((h : ℂ) + 2) ≠ 0 := by exact_mod_cast h0
  field_simp; ring

theorem main {h : ℕ} (hh : 0 < h) {K0 : Matrix J J ℂ} {Δ : Fin N → J → ℂ} {f : Fin N → J → ℝ} {τ : Fin N → ℤ} (S : IsHalfTurn h K0 Δ f τ)
    (hN : N = Fintype.card J + 1) (hτ : ∀ k, τ k ≤ h) (hsum : ∑ k, τ k = (Fintype.card J * h : ℤ)) :
    ConcaveOn ℝ (OS N) (gfun h Δ f) ∧ (∀ j, gfun h Δ f (vtx N j) = 1) ∧ ∀ t ∈ OS N, 1 ≤ gfun h Δ f t ∧ Function.Injective (Dt h Δ f t) := by
  obtain ⟨a, ha, hA⟩ := exists_a f (by omega)
  obtain ⟨b, hb, hB⟩ := exists_b Δ (by omega)
  have hd := XF_inj hh S.inv S.close
  have hs := ab_ne hN (inj_of_det hd) ha hA hb hB
  set c : Fin N → ℂ := fun k => (a k : ℂ) * b k with hcdef
  set s : ℂ := ∑ k, (a k : ℂ) * b k with hsdef
  have hε := eps_pos h
  have hφ : 0 < Real.pi / ((h:ℝ) + 2) := by positivity
  -- the points `S_j`
  have hS : ∀ k : Fin N, Sj h c (k.val + 1) = exp ((-psi h τ k : ℝ) * I) * Sj h c k.val := by
    intro k
    have h1 := det_Kj hN S.close hA hB k.val
    have h2 := det_Kj hN S.close hA hB (k.val + 1)
    rw [S.det k] at h2
    rw [wt_prod] at h1
    have hP : (∏ i, wt N h (k.val + 1) i) * LinearMap.det (Xl Δ ∘ₗ Fl f) ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => wt_ne _ _ _ i) hd
    rw [← zeta_step]
    apply mul_left_cancel₀ hP
    linear_combination zeta h ^ τ k * h1 - h2
  have hS0 : ∀ j, normSq (Sj h c j) = normSq s := by
    intro j
    induction j with
    | zero =>
      have : Sj h c 0 = -(zeta h ^ 2)⁻¹ * s := by
        unfold Sj; rw [hsdef, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        unfold wt; rw [if_neg (Nat.not_lt_zero _), inv_neg]
      rw [this, normSq_mul, normSq_neg, map_inv₀, zeta_sq, nsq_exp, inv_one, one_mul]
    | succ j ih =>
      by_cases hj : j < N
      · have := hS ⟨j, hj⟩
        simp only at this
        rw [this, normSq_mul, nsq_exp, one_mul, ih]
      · rw [← ih]; congr 1; unfold Sj; refine Finset.sum_congr rfl fun k _ => ?_
        have := k.2
        unfold wt; rw [if_pos (by omega), if_pos (by omega)]
  have hψ0 : ∀ k, 0 ≤ psi h τ k := fun k => mul_nonneg (sub_nonneg.2 (by exact_mod_cast hτ k)) hφ.le
  have hepi : eps h * Real.pi = 2 * (Real.pi / (h + 2)) := by unfold eps; ring
  have hψs : ∑ k, psi h τ k + eps h * Real.pi ≤ Real.pi := by
    have e1 : ∑ k, psi h τ k = h * (Real.pi / (h + 2)) := by
      unfold psi
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      have : ∑ k, (τ k : ℝ) = Fintype.card J * h := by exact_mod_cast hsum
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN]; push_cast; ring
    rw [e1, hepi]
    have h0 : ((h : ℝ) + 2) ≠ 0 := by positivity
    apply le_of_eq; field_simp
  have hcon : ConcaveOn ℝ (OS N) (GG (eps h) c) := GG_concave hε.le (q_ne hh) c (Sj h c) (Sj_succ h c) (psi h τ) hψ0 hψs hS
  -- the values at the vertices
  have hv : ∀ j, GG (eps h) c (vtx N j) = 4 * eps h * normSq s := by
    intro j
    have hw : ∀ k : Fin N, ∀ x : ℝ, exp ((x : ℝ) * I) = -(zeta h ^ 2)⁻¹ → (wt N h j k)⁻¹ * c k = c k * exp (((if k.val < j then 0 else x : ℝ)) * I) := by
      intro k x hx; unfold wt
      split_ifs
      · simp
      · rw [hx, inv_neg]; ring
    have hz : (zeta h ^ 2)⁻¹ = exp ((-(2 * (Real.pi / (h + 2))) : ℝ) * I) := by
      rw [zeta_sq, eq_comm, ← mul_right_inj' (exp_ne_zero ((2 * (Real.pi / (h + 2)) : ℝ) * I)), exp_neg_mul, mul_inv_cancel₀ (exp_ne_zero _)]
    have x1 : exp (((1 - eps h) * Real.pi : ℝ) * I) = -(zeta h ^ 2)⁻¹ := by
      rw [hz, neg_eq_neg_one_mul, ← exp_pi_mul_I, ← exp_add]; congr 1
      rw [sub_mul, hepi]; push_cast; ring
    have x2 : exp ((-((1 + eps h) * Real.pi) : ℝ) * I) = -(zeta h ^ 2)⁻¹ := by
      have e : ((-((1 + eps h) * Real.pi) : ℝ) : ℂ) * I = -((Real.pi : ℂ) * I) + ((-(2 * (Real.pi / (h + 2))) : ℝ) : ℂ) * I := by
        rw [add_mul, hepi]; push_cast; ring
      rw [e, exp_add, exp_neg_pi_mul_I, neg_one_mul, hz]
    rw [GG_eq (s := Sj h c j), hS0]
    · unfold Sj; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw k _ x1]; unfold vtx; split_ifs <;> simp
    · unfold Sj; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw k _ x2]; unfold vtx; split_ifs <;> simp
  have hvt0 : (0 : Fin N → ℝ) = vtx N N := by funext k; unfold vtx; rw [if_pos k.2]; rfl
  have hG0 : GG (eps h) c 0 = 4 * eps h * normSq s := by rw [hvt0, hv]
  have hnz : 0 < 4 * eps h * normSq s := mul_pos (by linarith) (normSq_pos.2 hs)
  -- the determinant of `D(t)`
  have hdR : LinearMap.det ((Xl Δ).restrictScalars ℝ ∘ₗ (Fl f).restrictScalars ℝ) ≠ 0 := det_of_inj fun x y hxy => inj_of_det (k := ℂ) hd hxy
  have hD : ∀ t, LinearMap.det (Dt h Δ f t) * normSq s = (-eps h) ^ N * (LinearMap.det ((Xl Δ).restrictScalars ℝ ∘ₗ (Fl f).restrictScalars ℝ) * (-(GG (eps h) c t) / (4 * eps h ^ 2))) := by
    intro t
    have H := det_block_lin (k := ℝ) (P := Fin N → ℂ) (V := J → ℂ) (R := ℂ) (by simp [hN, Complex.finrank_real_complex, Module.finrank_pi_fintype]; ring) ((Xl Δ).restrictScalars ℝ) ((Fl f).restrictScalars ℝ)
      ((Al a).restrictScalars ℝ) ((Bl b).restrictScalars ℝ) (EE h t) (EEI h t)
      (LinearMap.ext fun p => funext fun k => E_EI h (t k) (p k))
      (LinearMap.ext fun p => LinearMap.congr_fun hA p) (LinearMap.ext fun p => LinearMap.congr_fun hB p)
    rw [← Dt_eq, EE_det, M_det] at H
    have e1 : LinearMap.det ((Al a).restrictScalars ℝ ∘ₗ (Bl b).restrictScalars ℝ) = normSq s := by
      rw [det_conj s 0 _ (by
        intro z
        rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, Al_apply, hsdef, Finset.sum_mul, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Bl_apply]; ring), normSq_zero, sub_zero]
    rw [e1] at H
    exact H
  have hs' : normSq s ≠ 0 := (normSq_pos.2 hs).ne'
  have hg : ∀ t, gfun h Δ f t = (4 * eps h * normSq s)⁻¹ * GG (eps h) c t := by
    intro t
    have hC : (-eps h) ^ N * LinearMap.det ((Xl Δ).restrictScalars ℝ ∘ₗ (Fl f).restrictScalars ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hε.ne')) hdR
    have h1 := hD t
    have h2 := hD 0
    rw [hG0] at h2
    have h3 : LinearMap.det (Dt h Δ f 0) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h2
      have : -(4 * eps h * normSq s) / (4 * eps h ^ 2) ≠ 0 := div_ne_zero (neg_ne_zero.2 hnz.ne') (by positivity)
      rw [← mul_assoc] at h2
      exact mul_ne_zero hC this h2.symm
    unfold gfun
    rw [div_eq_iff h3]
    apply mul_right_cancel₀ hs'
    rw [h1, mul_assoc, h2]
    field_simp
  have hgc : ConcaveOn ℝ (OS N) (gfun h Δ f) := by
    refine (hcon.smul (inv_nonneg.2 hnz.le)).congr fun t _ => ?_
    rw [hg t]; rfl
  have hgv : ∀ j, gfun h Δ f (vtx N j) = 1 := fun j => by rw [hg, hv, inv_mul_cancel₀ hnz.ne']
  refine ⟨hgc, hgv, fun t ht => ?_⟩
  have h1 : 1 ≤ gfun h Δ f t := ge_of_vtx hgc (fun j => (hgv j).ge) ht
  refine ⟨h1, inj_of_det fun h0 => ?_⟩
  unfold gfun at h1
  rw [h0, zero_div] at h1
  linarith

end
end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex LaurentPolynomial

section
variable {B : Type} [Fintype B] [DecidableEq B]

/-- `G(z)` for a real matrix `G` and exponents `E` -/
noncomputable def Gzz (G : Matrix B B ℝ) (E : B → B → ℤ) : Matrix B B (LaurentPolynomial ℝ) := Matrix.of fun i j => C (G i j) * T (E i j)

noncomputable def Kzz (K : Matrix B B ℝ) (E : B → B → ℤ) : Matrix B B (LaurentPolynomial ℝ) := Matrix.of fun j i => C (K j i) * T (-E i j)

/-- the data of a pair of clusters: the window matrix `G`, the time differences `E`, the inverse matrix `K` and the exponent `e` of `det G(z)` -/
structure Win (h : ℕ) (G : Matrix B B ℝ) (E : B → B → ℤ) (K : Matrix B B ℝ) (e : ℤ) : Prop where
  range : ∀ i j, G i j ≠ 0 → 1 ≤ E i j ∧ E i j ≤ h + 1
  krange : ∀ i j, K j i ≠ 0 → 1 ≤ E i j ∧ E i j ≤ h + 1
  inv : Gzz G E * Kzz K E = 1
  ne : G.det ≠ 0
  det : (Gzz G E).det = C G.det * T e

theorem CT_mul (a b : ℝ) (m n : ℤ) : (C a * T m : LaurentPolynomial ℝ) * (C b * T n) = C (a * b) * T (m + n) := by
  rw [T_add, map_mul]; ring

theorem CT_coeff (a : ℝ) (m n : ℤ) : (C a * T m : LaurentPolynomial ℝ).coeff n = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T]; exact Finsupp.single_apply

/-- a flip of one column changes the exponent by at most `h` -/
theorem Win.step {h : ℕ} {G G' : Matrix B B ℝ} {E E' : B → B → ℤ} {K K' : Matrix B B ℝ} {e e' : ℤ} (w : Win h G E K e) (w' : Win h G' E' K' e') (x : B)
    (hG : ∀ i j, j ≠ x → G' i j = G i j) (hE : ∀ i j, j ≠ x → E' i j = E i j) : e' - e ≤ h := by
  have h1 : Gzz G' E' = (Gzz G E).updateCol x (fun i => C (G' i x) * T (E' i x)) := by
    ext1 i j
    by_cases hj : j = x
    · subst hj; rw [updateCol_self]; rfl
    · rw [updateCol_ne hj, Gzz, Gzz, Matrix.of_apply, Matrix.of_apply, hG i j hj, hE i j hj]
  have h2 : (Gzz G E).adjugate = (C G.det * T e : LaurentPolynomial ℝ) • Kzz K E := by
    calc (Gzz G E).adjugate = (Gzz G E).adjugate * (Gzz G E * Kzz K E) := by rw [w.inv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, w.det, Matrix.smul_mul, Matrix.one_mul]
  have h3 : (Gzz G' E').det = ∑ i, C (G.det * (K x i * G' i x)) * T (e + (-E i x + E' i x)) := by
    rw [h1, ← cramer_apply, cramer_eq_adjugate_mulVec, h2]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Kzz, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, CT_mul, CT_mul]
  rw [w'.det] at h3
  have h4 := congrArg (fun p : LaurentPolynomial ℝ => p.coeff e') h3
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, CT_coeff, if_pos rfl] at h4
  by_contra hcon
  refine w'.ne (h4.trans (Finset.sum_eq_zero fun i _ => ?_))
  split_ifs with h5
  · by_contra h6
    have a1 : K x i ≠ 0 := fun h => h6 (by rw [h]; ring)
    have a2 : G' i x ≠ 0 := fun h => h6 (by rw [h]; ring)
    have b1 := w.krange i x a1
    have b2 := w'.range i x a2
    omega
  · rfl

noncomputable def zU (h : ℕ) : ℂˣ := Units.mk0 (zeta h) (zeta_ne h)
/-- the evaluation at `ζ` -/
noncomputable def ev (h : ℕ) : LaurentPolynomial ℝ →+* ℂ := LaurentPolynomial.eval₂ Complex.ofRealHom (zU h)

theorem ev_CT (h : ℕ) (a : ℝ) (n : ℤ) : ev h (C a * T n) = (a : ℂ) * zeta h ^ n := by
  rw [ev, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]; rfl

noncomputable def Kc (h : ℕ) (K : Matrix B B ℝ) (E : B → B → ℤ) : Matrix B B ℂ := Matrix.of fun j i => (K j i : ℂ) * zeta h ^ (-E i j)
theorem cM_mul (G H : Matrix B B ℝ) : cM (G * H) = cM G * cM H := by
  unfold cM; exact Matrix.map_mul (f := Complex.ofRealHom)
theorem cM_one : cM (1 : Matrix B B ℝ) = 1 := by unfold cM; exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
theorem cM_det (G : Matrix B B ℝ) : (cM G).det = (G.det : ℂ) := by
  have := (RingHom.map_det Complex.ofRealHom G).symm; exact this

theorem Gc_ev (h : ℕ) (G : Matrix B B ℝ) (E : B → B → ℤ) : (ev h).mapMatrix (Gzz G E) = Gc h G E := by
  ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, Gzz, Matrix.of_apply, ev_CT]; rfl
theorem Kc_ev (h : ℕ) (K : Matrix B B ℝ) (E : B → B → ℤ) : (ev h).mapMatrix (Kzz K E) = Kc h K E := by
  ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, Kzz, Matrix.of_apply, ev_CT]; rfl

theorem Win.inv_c {h : ℕ} {G : Matrix B B ℝ} {E : B → B → ℤ} {K : Matrix B B ℝ} {e : ℤ} (w : Win h G E K e) : Gc h G E * Kc h K E = 1 := by
  rw [← Gc_ev, ← Kc_ev, ← map_mul, w.inv, map_one]

theorem Win.det_c {h : ℕ} {G : Matrix B B ℝ} {E : B → B → ℤ} {K : Matrix B B ℝ} {e : ℤ} (w : Win h G E K e) : (Gc h G E).det = (G.det : ℂ) * zeta h ^ e := by
  rw [← Gc_ev, ← RingHom.map_det, w.det, ev_CT]

theorem Win.GK {h : ℕ} {G : Matrix B B ℝ} {E : B → B → ℤ} {K : Matrix B B ℝ} {e : ℤ} (w : Win h G E K e) : G * K = 1 := by
  have h1 := congrArg ((LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix) w.inv
  rw [map_mul, map_one] at h1
  have h2 : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix (Gzz G E) = G := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, Gzz, Matrix.of_apply, eval₂_C_mul_T]; simp
  have h3 : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix (Kzz K E) = K := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, Kzz, Matrix.of_apply, eval₂_C_mul_T]; simp
  rwa [h2, h3] at h1

theorem Lam_mul {h : ℕ} {G : Matrix B B ℝ} (hG : G.det ≠ 0) (E : B → B → ℤ) : Lam h G E * cM G = (zeta h)⁻¹ • Gc h G E := by
  rw [Lam, Matrix.smul_mul, Matrix.mul_assoc, ← cM_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG), cM_one, Matrix.mul_one]

theorem Win.Lam_det {h : ℕ} {G : Matrix B B ℝ} {E : B → B → ℤ} {K : Matrix B B ℝ} {e : ℤ} (w : Win h G E K e) : (Lam h G E).det = zeta h ^ (e - Fintype.card B) := by
  have h0 : ((G.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast w.ne
  rw [Lam, det_smul, det_mul, w.det_c, cM_det, det_nonsing_inv, Ring.inverse_eq_inv', zpow_sub₀ (zeta_ne h), zpow_natCast, inv_pow]
  push_cast
  field_simp

/-- the jump at a flip has rank one, with a real form -/
theorem Lam_step {h : ℕ} {G G' : Matrix B B ℝ} {E E' : B → B → ℤ} (hd : G.det ≠ 0) (hd' : G'.det ≠ 0) (x : B)
    (hG : ∀ i j, j ≠ x → G' i j = G i j) (hE : ∀ i j, j ≠ x → E' i j = E i j) :
    ∃ (Δ : B → ℂ) (f : B → ℝ), Lam h G' E' = Lam h G E + vecMulVec Δ (fun i => (f i : ℂ)) := by
  refine ⟨((Lam h G' E' - Lam h G E) * cM G).col x, G⁻¹.row x, ?_⟩
  have h1 : (Lam h G' E' - Lam h G E) * cM G = vecMulVec (((Lam h G' E' - Lam h G E) * cM G).col x) (Pi.single x 1) := by
    ext i j
    rw [vecMulVec_apply]
    by_cases hj : j = x
    · subst hj; rw [Pi.single_eq_same, mul_one]; rfl
    · rw [Pi.single_eq_of_ne hj, mul_zero, Matrix.sub_mul, Matrix.sub_apply]
      have a1 : (Lam h G' E' * cM G) i j = (Lam h G' E' * cM G') i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
        unfold cM; rw [Matrix.map_apply, Matrix.map_apply, hG k j hj]
      rw [a1, Lam_mul hd', Lam_mul hd, Matrix.smul_apply, Matrix.smul_apply, Gc, Gc, Matrix.of_apply, Matrix.of_apply, hG i j hj, hE i j hj, sub_self]
  have h2 : Lam h G' E' - Lam h G E = (Lam h G' E' - Lam h G E) * cM G * cM G⁻¹ := by
    rw [Matrix.mul_assoc, ← cM_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), cM_one, Matrix.mul_one]
  have h3 : (Pi.single x 1 : B → ℂ) ᵥ* cM G⁻¹ = fun i => ((G⁻¹.row x i : ℝ) : ℂ) := by
    rw [single_one_vecMul]; rfl
  rw [← h3, ← vecMulVec_mul, ← h1, ← h2]; abel

theorem Lam_one {h : ℕ} {E : B → B → ℤ} (hE : ∀ i, E i i = 1) : Lam h (1 : Matrix B B ℝ) E = 1 := by
  have : Gc h (1 : Matrix B B ℝ) E = zeta h • 1 := by
    ext i j; rw [Gc, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, hE, zpow_one]; push_cast; ring
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]; push_cast; ring
  rw [Lam, this, inv_one, cM_one, Matrix.mul_one, smul_smul, inv_mul_cancel₀ (zeta_ne h), one_smul]

theorem Win.e_one {h : ℕ} {E : B → B → ℤ} {K : Matrix B B ℝ} {e : ℤ} (w : Win h (1 : Matrix B B ℝ) E K e) (hE : ∀ i, E i i = 1) : e = Fintype.card B := by
  have h1 : Gzz (1 : Matrix B B ℝ) E = Matrix.diagonal fun _ => (T 1 : LaurentPolynomial ℝ) := by
    ext1 i j; rw [Gzz, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, hE, map_one, one_mul]
    · rw [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, map_zero, zero_mul]
  have h2 := w.det
  rw [h1, det_diagonal, Finset.prod_const, Finset.card_univ, T_pow, det_one, map_one, one_mul, mul_one] at h2
  have h3 := congrArg (fun p : LaurentPolynomial ℝ => p.coeff e) h2
  simp only [T_apply, if_pos rfl] at h3
  by_contra hne
  rw [if_neg (fun h => hne h.symm)] at h3
  exact zero_ne_one h3

/-- the end of the half turn: the window matrix of `D` and `C[1]` is `-K`, with the exponents `h + 2 - E` -/
theorem Win.close_e {h : ℕ} {G G' : Matrix B B ℝ} {E E' : B → B → ℤ} {K K' : Matrix B B ℝ} {e e' : ℤ} (w : Win h G E K e) (w' : Win h G' E' K' e') (σ : Equiv.Perm B)
    (hG : ∀ i j, G' i j = -K i (σ j)) (hE : ∀ i j, K i (σ j) ≠ 0 → E' i j = h + 2 - E (σ j) i) : e' = Fintype.card B * (h + 2) - e := by
  have h1 : Gzz G' E' = (C (-1) * T (h + 2) : LaurentPolynomial ℝ) • (Kzz K E).submatrix id σ := by
    ext1 i j
    rw [Gzz, Matrix.of_apply, Matrix.smul_apply, submatrix_apply, Kzz, Matrix.of_apply, smul_eq_mul, CT_mul, hG]
    by_cases h0 : K i (σ j) = 0
    · simp [h0]
    · rw [hE i j h0, id]; congr 2 <;> ring
  have h2 : (Kzz K E).det * (C G.det * T e) = 1 := by rw [← w.det, ← det_mul, mul_eq_one_comm.1 w.inv, det_one]
  have h3 : (Gzz G' E').det * (C G.det * T e) = C ((-1) ^ Fintype.card B * ((Equiv.Perm.sign σ : ℤ) : ℝ)) * T (Fintype.card B * (h + 2)) := by
    have : ((Kzz K E).submatrix id σ).det = ((Equiv.Perm.sign σ : ℤ) : LaurentPolynomial ℝ) * (Kzz K E).det := det_permute' σ _
    rw [h1, det_smul, this, mul_pow, T_pow, ← map_pow, map_mul]
    have e1 : (C (((Equiv.Perm.sign σ : ℤ) : ℝ)) : LaurentPolynomial ℝ) = ((Equiv.Perm.sign σ : ℤ) : LaurentPolynomial ℝ) := map_intCast C _
    rw [e1]
    linear_combination (C ((-1) ^ Fintype.card B) * T (Fintype.card B * (h + 2)) * ((Equiv.Perm.sign σ : ℤ) : LaurentPolynomial ℝ)) * h2
  rw [w'.det, CT_mul] at h3
  have h4 := congrArg (fun p : LaurentPolynomial ℝ => p.coeff (e' + e)) h3
  simp only [CT_coeff, if_pos rfl] at h4
  have h5 := mul_ne_zero w'.ne w.ne
  by_contra hne
  rw [if_pos trivial, if_neg (fun h' => hne (by linarith))] at h4
  exact h5 h4

theorem zeta_L (h : ℕ) : zeta h ^ ((h : ℤ) + 2) = -1 := by
  rw [zeta, ← exp_int_mul, ← exp_pi_mul_I]; congr 1
  have : ((h : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : ((h : ℝ) + 2) ≠ 0)
  push_cast; field_simp

theorem Win.close_K {h : ℕ} {G G' : Matrix B B ℝ} {E E' : B → B → ℤ} {K : Matrix B B ℝ} {e : ℤ} (w : Win h G E K e) (hd' : G'.det ≠ 0) (σ : Equiv.Perm B)
    (hG : ∀ i j, G' i j = -K i (σ j)) (hE : ∀ i j, K i (σ j) ≠ 0 → E' i j = h + 2 - E (σ j) i) :
    Lam h G E * cM G * Lam h G' E' * cM G⁻¹ = (-(zeta h ^ 2)⁻¹) • 1 := by
  have h1 : Gc h G' E' = (Kc h K E).submatrix id σ := by
    ext i j
    rw [Gc, Matrix.of_apply, submatrix_apply, Kc, Matrix.of_apply, hG]
    by_cases h0 : K i (σ j) = 0
    · simp [h0]
    · rw [hE i j h0, sub_eq_add_neg, zpow_add₀ (zeta_ne h), zeta_L, id]; push_cast; ring
  have h2 : cM G' = -((cM K).submatrix id σ) := by
    ext i j; unfold cM; rw [Matrix.map_apply, hG, Matrix.neg_apply, submatrix_apply, Matrix.map_apply]; push_cast; rfl
  have h3 : Lam h G' E' * cM K = -((zeta h)⁻¹ • Kc h K E) := by
    have a1 := Lam_mul (h := h) hd' E'
    rw [h1, h2, Matrix.mul_neg] at a1
    have a2 := congrArg (fun M : Matrix B B ℂ => M.submatrix id σ.symm) a1
    ext i j
    have a3 := congrFun (congrFun a2 i) j
    simp only [submatrix_apply, Matrix.neg_apply, Matrix.smul_apply, id, Matrix.mul_apply, Equiv.apply_symm_apply] at a3 ⊢
    rw [← a3, neg_neg]
  have h4 : cM K * cM G = 1 := by rw [← cM_mul, mul_eq_one_comm.1 w.GK, cM_one]
  have h5 : G⁻¹ = K := inv_eq_right_inv w.GK
  have h6 : Lam h G' E' = -((zeta h)⁻¹ • Kc h K E) * cM G := by
    rw [← h3, Matrix.mul_assoc, h4, Matrix.mul_one]
  rw [h6, h5, Lam_mul w.ne, Matrix.mul_assoc, Matrix.mul_assoc, ← cM_mul, w.GK, cM_one, Matrix.mul_one, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, w.inv_c, smul_smul, neg_smul]
  congr 2
  have := zeta_ne h
  field_simp

end
end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
theorem Gm_win {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) : IsWindow χ a c (Gm cs χ a c) := by
  obtain ⟨⟨G, hG, -⟩, -⟩ := (FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a c ha hc
  have hG' : IsWindow χ a c G := hG
  have e1 : Gm cs χ a c = G := by ext i j; exact (col_win cs χ hM ha hc hG' i j).symm
  rw [e1]; exact hG'

include hM in
theorem Gm_uniq {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) {G : Matrix B B ℝ} (hG : IsWindow χ a c G) : Gm cs χ a c = G := by
  ext i j; exact (col_win cs χ hM ha hc hG i j).symm

include hM in
/-- the exponents at the nonzero entries of the window matrix -/
theorem Gm_range {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) {i j : B} (h0 : Gm cs χ a c i j ≠ 0) : 1 ≤ Eab χ a c i j ∧ Eab χ a c i j ≤ χ.order + 1 := by
  have hw : FANDET.IsWindow χ a c (Gm cs χ a c) := fun j => win cs χ hM ha hc (Gm_win cs χ hM ha hc) j
  have hr := FANDET.range cs χ hM (a := a) (a' := c) ha hc hw h0
  have l1 := (HXT41.levIdx_spec cs hM χ (mem_ap cs χ ha i)).1
  have l2 := (HXT41.levIdx_spec cs hM χ (mem_ap cs χ hc j)).1
  unfold FANDET.E F79.elapsed at hr
  unfold Eab time num
  split_ifs at hr ⊢ <;> push_cast at hr ⊢ <;> constructor <;> omega

include hM in
/-- the data of a pair of clusters of `W` -/
theorem win_ex {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) :
    ∃ (K : Matrix B B ℝ) (e : ℤ), Win χ.order (Gm cs χ a c) (Eab χ a c) K e ∧ FANTWO.IsBack χ a c K := by
  have hG := Gm_win cs χ hM ha hc
  obtain ⟨⟨K0, n, hKt, hKx, -⟩, -⟩ := (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a c ha hc).2 _ hG).1
  have hn : ∀ i j, K0 j i ≠ 0 → n i j = -num χ (a i) (c j) := fun i j hz => by
    have h1 := hKt i j hz
    have h2 := FANTWO.backwin cs χ hM ha hc i j
    exact FANTWO.time_inj cs χ (s := (levIdx χ (a i) : ℤ) - 1) (by linarith [h1.1]) (by linarith [h1.2]) h2.1 h2.2
  have hK : FANTWO.IsBack χ a c (Matrix.of fun j i => K0 j i) := fun i => by
    conv_lhs => rw [hKx i]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : K0 j i = 0
    · rw [Matrix.of_apply, hz, zero_smul, zero_smul]
    rw [hn i j hz]; rfl
  obtain ⟨h1, e, h2⟩ := FANTWO.detG cs χ hM ha hc hG hK
  refine ⟨_, e, ⟨fun i j h => Gm_range cs χ hM ha hc h, fun i j h => ?_, FANTWO.GK cs χ hM ha hc hG hK, h1, h2⟩, hK⟩
  have h3 := hKt i j h
  rw [hn i j h] at h3
  unfold time at h3
  unfold Eab time
  constructor <;> linarith [h3.1, h3.2]

include hM in
/-- the end of the half turn -/
theorem back_shift {a d b : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) (hb : Lists χ b) (σ : Equiv.Perm B) (hσ : ∀ j, Rphi χ (b j) = a (σ j))
    {K : Matrix B B ℝ} {e : ℤ} (w : Win χ.order (Gm cs χ a d) (Eab χ a d) K e) (hK : FANTWO.IsBack χ a d K) :
    (∀ i j, Gm cs χ d b i j = -K i (σ j)) ∧ ∀ i j, K i (σ j) ≠ 0 → Eab χ d b i j = (χ.order : ℤ) + 2 - Eab χ a d (σ j) i := by
  have key : ∀ i j, K i (σ j) ≠ 0 → num χ (a (σ j)) (b j) - num χ (a (σ j)) (d i) = num χ (d i) (b j) := fun i j h => by
    obtain ⟨h1, h2⟩ := FANCHAR.num_R cs χ hM (mem_ap cs χ hb j)
    rw [hσ] at h1 h2
    have h3 := w.krange (σ j) i h
    have h4 := FANTWO.numwin cs χ hM hd hb i j 0
    rw [zero_add] at h4
    unfold Eab at h3
    refine FANTWO.time_inj cs χ (v := d i) (s := (levIdx χ (b j) : ℤ) - χ.order) ?_ ?_ ?_ ?_
    · unfold time at h2 h3 ⊢; linarith [h3.1, h3.2]
    · unfold time at h2 h3 ⊢; linarith [h3.1, h3.2]
    · unfold time at h4 ⊢; linarith [h4.1]
    · unfold time at h4 ⊢; linarith [h4.2]
  constructor
  · have hG : IsWindow χ d b (Matrix.of fun i j => -K i (σ j)) := fun j => by
      have h1 := (FANCHAR.num_R cs χ hM (mem_ap cs χ hb j)).1
      rw [hσ] at h1
      have h2 := hK (σ j)
      have h3 : lft χ (num χ (a (σ j)) (b j)) (a (σ j)) = ∑ i, K i (σ j) • lft χ (num χ (a (σ j)) (b j) - num χ (a (σ j)) (d i)) (d i) := by
        have h4 : lft χ (num χ (a (σ j)) (b j)) (a (σ j)) = lft χ (num χ (a (σ j)) (b j)) (∑ i, K i (σ j) • lft χ (-num χ (a (σ j)) (d i)) (d i)) := congrArg _ h2
        rw [h4, FANTWO.lft_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_eq_add_neg, FANTWO.lft_add]
      have h5 : b j = -∑ i, K i (σ j) • lft χ (num χ (a (σ j)) (b j) - num χ (a (σ j)) (d i)) (d i) := by rw [← h3, h1, neg_neg]
      refine h5.trans ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.of_apply, neg_smul]
      by_cases hz : K i (σ j) = 0
      · rw [hz, zero_smul, zero_smul]
      · rw [key i j hz]
    intro i j
    rw [Gm_uniq cs χ hM hd hb hG]; rfl
  · intro i j h
    have h1 := (FANCHAR.num_R cs χ hM (mem_ap cs χ hb j)).2
    rw [hσ] at h1
    have h2 := key i j h
    unfold Eab
    rw [← h2]
    unfold time at h1 ⊢
    linarith

theorem Eab_self {a : B → B →₀ ℝ} (i : B) : Eab χ a a i i = 1 := by
  unfold Eab time num
  rw [if_neg (by push_cast; omega), if_pos (by omega)]; ring

/-! ### a chain of flips from a cluster `C` to `C[1]` -/

variable {N : ℕ} {c : ℕ → B → B →₀ ℝ} {x : ℕ → B} {σ : Equiv.Perm B}

include hM in
theorem LamW_self {a : B → B →₀ ℝ} (ha : Lists χ a) : LamW cs χ a a = 1 := by
  rw [LamW, Gm_self cs χ hM ha]; exact Lam_one (Eab_self cs χ)

include hM in
theorem Gm_ne {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) : (Gm cs χ a d).det ≠ 0 := by
  obtain ⟨K, e, w, -⟩ := win_ex cs χ hM ha hd; exact w.ne

theorem cM_inv {G : Matrix B B ℝ} (h : G.det ≠ 0) : cM G * cM G⁻¹ = 1 := by
  rw [← cM_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), cM_one]

include hM in
theorem KW_ge (hl : ∀ j ≤ N, Lists χ (c j)) {m : ℕ} (hm : m ≤ N) {j : ℕ} (hj : m ≤ j) :
    KW cs χ c m j = LamW cs χ (c 0) (c m) * cM (Gm cs χ (c 0) (c m)) * LamW cs χ (c m) (c j) * cM (Gm cs χ (c 0) (c m))⁻¹ := by
  unfold KW
  split_ifs with h
  · obtain rfl : j = m := le_antisymm h hj
    rw [LamW_self cs χ hM (hl j hm), Matrix.mul_one, Matrix.mul_assoc, cM_inv (Gm_ne cs χ hM (hl 0 (Nat.zero_le _)) (hl j hm)), Matrix.mul_one]
  · rfl

include hM in
theorem KW_zero (S : IsChain cs χ N c x σ) (m : ℕ) : KW cs χ c m 0 = 1 := by
  rw [KW, if_pos (Nat.zero_le _), LamW_self cs χ hM (S.lists 0 (Nat.zero_le _))]

include hM in
theorem KW_last (S : IsChain cs χ N c x σ) {m : ℕ} (hm : m ≤ N) : KW cs χ c m N = (-(zeta χ.order ^ 2)⁻¹) • 1 := by
  have h0 := S.lists 0 (Nat.zero_le _)
  have h1 := S.lists m hm
  have h2 := S.lists N le_rfl
  obtain ⟨K, e, w, hK⟩ := win_ex cs χ hM h0 h1
  obtain ⟨hG, hE⟩ := back_shift cs χ hM h0 h1 h2 σ S.last w hK
  rw [KW_ge cs χ hM S.lists hm hm]
  exact w.close_K (Gm_ne cs χ hM h1 h2) σ hG hE

/-- the flip changes one column of the matrix -/
theorem Gm_flip {a d d' : B → B →₀ ℝ} {i0 : B} (h : ∀ i, i ≠ i0 → d' i = d i) : (∀ i j, j ≠ i0 → Gm cs χ a d' i j = Gm cs χ a d i j) ∧ ∀ i j, j ≠ i0 → Eab χ a d' i j = Eab χ a d i j :=
  ⟨fun i j hj => by unfold Gm; rw [Matrix.of_apply, Matrix.of_apply, h j hj], fun i j hj => by unfold Eab; rw [h j hj]⟩

include hM in
theorem KW_jump (S : IsChain cs χ N c x σ) {m : ℕ} (hm : m ≤ N) {k : ℕ} (hk : k < N) :
    ∃ (Δ : B → ℂ) (f : B → ℝ), KW cs χ c m (k + 1) = KW cs χ c m k + vecMulVec Δ (fun i => (f i : ℂ)) := by
  have h0 := S.lists 0 (Nat.zero_le _)
  have h1 := S.lists m hm
  have h2 := S.lists k hk.le
  have h3 := S.lists (k + 1) hk
  rcases Nat.lt_or_ge k m with h | h
  · rw [KW, if_pos (by omega), KW, if_pos (by omega)]
    obtain ⟨g1, g2⟩ := Gm_flip cs χ (a := c 0) (S.flip k hk)
    exact Lam_step (Gm_ne cs χ hM h0 h2) (Gm_ne cs χ hM h0 h3) (x k) g1 g2
  · rw [KW_ge cs χ hM S.lists hm h, KW_ge cs χ hM S.lists hm (h.trans (Nat.le_succ k))]
    obtain ⟨g1, g2⟩ := Gm_flip cs χ (a := c m) (S.flip k hk)
    obtain ⟨Δ, f, h4⟩ := Lam_step (h := χ.order) (Gm_ne cs χ hM h1 h2) (Gm_ne cs χ hM h1 h3) (x k) g1 g2
    refine ⟨(LamW cs χ (c 0) (c m) * cM (Gm cs χ (c 0) (c m))).mulVec Δ, f ᵥ* (Gm cs χ (c 0) (c m))⁻¹, ?_⟩
    have h5 : LamW cs χ (c m) (c (k + 1)) = LamW cs χ (c m) (c k) + vecMulVec Δ (fun i => (f i : ℂ)) := h4
    rw [h5, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul]
    congr 2
    funext i
    simp [Matrix.vecMul, dotProduct, cM]

include hM in
theorem KW_det (S : IsChain cs χ N c x σ) {m : ℕ} (hm : m ≤ N) :
    ∃ ε : ℕ → ℤ, ε 0 = 0 ∧ ε N = Fintype.card B * χ.order ∧ (∀ j ≤ N, (KW cs χ c m j).det = zeta χ.order ^ ε j) ∧ ∀ k < N, ε (k + 1) - ε k ≤ χ.order := by
  have h0 := S.lists 0 (Nat.zero_le _)
  have h1 := S.lists m hm
  have key : ∀ a d : B → B →₀ ℝ, ∃ (e : ℤ), Lists χ a → Lists χ d → ∃ K, Win χ.order (Gm cs χ a d) (Eab χ a d) K e ∧ FANTWO.IsBack χ a d K := fun a d => by
    by_cases h : Lists χ a ∧ Lists χ d
    · obtain ⟨K, e, w⟩ := win_ex cs χ hM h.1 h.2; exact ⟨e, fun _ _ => ⟨K, w⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using key
  have e1 : ∀ a, Lists χ a → e a a = Fintype.card B := fun a ha => by
    obtain ⟨K, w, -⟩ := he a a ha ha
    rw [Gm_self cs χ hM ha] at w
    exact w.e_one (Eab_self cs χ)
  have e2 : ∀ a d d' i0, Lists χ a → Lists χ d → Lists χ d' → (∀ i, i ≠ i0 → d' i = d i) → e a d' - e a d ≤ χ.order := fun a d d' i0 ha hd hd' h => by
    obtain ⟨K, w, -⟩ := he a d ha hd
    obtain ⟨K', w', -⟩ := he a d' ha hd'
    obtain ⟨g1, g2⟩ := Gm_flip cs χ (a := a) h
    exact w.step w' i0 g1 g2
  have e3 : ∀ a d, Lists χ a → Lists χ d → (LamW cs χ a d).det = zeta χ.order ^ (e a d - Fintype.card B) := fun a d ha hd => by
    obtain ⟨K, w, -⟩ := he a d ha hd; exact w.Lam_det
  have e4 : e (c m) (c N) = Fintype.card B * (χ.order + 2) - e (c 0) (c m) := by
    obtain ⟨K, w, hK⟩ := he _ _ h0 h1
    obtain ⟨K', w', -⟩ := he _ _ h1 (S.lists N le_rfl)
    obtain ⟨hG, hE⟩ := back_shift cs χ hM h0 h1 (S.lists N le_rfl) σ S.last w hK
    exact w.close_e w' σ hG hE
  let ε : ℕ → ℤ := fun j => if j ≤ m then e (c 0) (c j) - Fintype.card B else e (c 0) (c m) - Fintype.card B + (e (c m) (c j) - Fintype.card B)
  have hge : ∀ j, m ≤ j → ε j = e (c 0) (c m) - Fintype.card B + (e (c m) (c j) - Fintype.card B) := fun j hj => by
    by_cases h : j ≤ m
    · obtain rfl : j = m := le_antisymm h hj
      simp only [ε, if_pos le_rfl, e1 _ h1]; ring
    · simp only [ε, if_neg h]
  refine ⟨ε, ?_, ?_, fun j hj => ?_, fun k hk => ?_⟩
  · simp only [ε, if_pos (Nat.zero_le m), e1 _ h0]; ring
  · rw [hge N hm, e4]; ring
  · by_cases h : j ≤ m
    · simp only [ε, KW, if_pos h]; exact e3 _ _ h0 (S.lists j hj)
    · rw [hge j (by omega), KW_ge cs χ hM S.lists hm (by omega), Matrix.mul_assoc, Matrix.mul_assoc, det_mul, Matrix.det_mul_comm, Matrix.mul_assoc, ← cM_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Gm_ne cs χ hM h0 h1)), cM_one, Matrix.mul_one,
        e3 _ _ h0 h1, e3 _ _ h1 (S.lists j hj), zpow_add₀ (zeta_ne _)]
  · rcases Nat.lt_or_ge k m with h | h
    · simp only [ε, if_pos (show k + 1 ≤ m by omega), if_pos (show k ≤ m by omega)]
      linarith [e2 _ _ _ _ h0 (S.lists k hk.le) (S.lists (k + 1) hk) (S.flip k hk)]
    · rw [hge k h, hge (k + 1) (by omega)]
      linarith [e2 _ _ _ _ h1 (S.lists k hk.le) (S.lists (k + 1) hk) (S.flip k hk)]

include hM in
/-- a chain of flips gives a half-turn system, with `τ_k ≤ h` and `∑ τ_k = n h` -/
theorem chain_system (S : IsChain cs χ N c x σ) {m : ℕ} (hm : m ≤ N) (Δ : Fin N → B → ℂ) (f : Fin N → B → ℝ)
    (hΔ : ∀ k : Fin N, KW cs χ c m (k.val + 1) = KW cs χ c m k.val + vecMulVec (Δ k) (fun i => (f k i : ℂ))) :
    ∃ τ : Fin N → ℤ, IsHalfTurn χ.order 1 Δ f τ ∧ (∀ k, τ k ≤ χ.order) ∧ ∑ k, τ k = (Fintype.card B * χ.order : ℤ) ∧ ∀ j ≤ N, Kj 1 Δ f j = KW cs χ c m j := by
  obtain ⟨ε, h0, hN, hd, hs⟩ := KW_det cs χ hM S hm
  have hK : ∀ j ≤ N, Kj 1 Δ f j = KW cs χ c m j := by
    intro j
    induction j with
    | zero => intro _; rw [KW_zero cs χ hM S]; simp [Kj]
    | succ j ih =>
      intro hj
      rw [hΔ ⟨j, hj⟩, ← ih (by omega)]
      unfold Kj
      rw [add_assoc]; congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin N)), ← Finset.sum_erase_add (s := Finset.univ) (f := fun k : Fin N => if k.val < j then vecMulVec (Δ k) (fun i => (f k i : ℂ)) else 0) (a := ⟨j, hj⟩) (Finset.mem_univ _)]
      simp only [Nat.lt_succ_self, if_true, lt_irrefl, if_false, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k.val ≠ j := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
      by_cases h : k.val < j
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
  refine ⟨fun k => ε (k.val + 1) - ε k.val, ⟨by rw [det_one]; exact one_ne_zero, ?_, fun k => ?_⟩, fun k => hs k k.2, ?_, hK⟩
  · rw [hK N le_rfl, KW_last cs χ hM S hm]
  · rw [hK _ k.2, hK _ k.2.le, hd _ k.2, hd _ k.2.le, ← zpow_add₀ (zeta_ne _)]; congr 1; ring
  · rw [Fin.sum_univ_eq_sum_range (fun k => ε (k + 1) - ε k) N, Finset.sum_range_sub, h0, hN, sub_zero]

include hM in

theorem chain_main (S : IsChain cs χ N c x σ) (hN : N = Fintype.card B + 1) {m : ℕ} (hm : m ≤ N) (Δ : Fin N → B → ℂ) (f : Fin N → B → ℝ)
    (hΔ : ∀ k : Fin N, KW cs χ c m (k.val + 1) = KW cs χ c m k.val + vecMulVec (Δ k) (fun i => (f k i : ℂ))) :
    ConcaveOn ℝ (OS N) (gfun χ.order Δ f) ∧ (∀ j, gfun χ.order Δ f (vtx N j) = 1) ∧ ∀ t ∈ OS N, 1 ≤ gfun χ.order Δ f t ∧ Function.Injective (Dt χ.order Δ f t) := by
  obtain ⟨τ, h1, h2, h3, -⟩ := chain_system cs χ hM S hm Δ f hΔ
  exact main (lt_of_lt_of_le two_pos (SGINST.two_le_order cs χ hM)) h1 hN h2 h3

end
end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex MeasureTheory Filter Topology Set

/-! ### a piecewise linear map is Lipschitz -/

theorem pl_lip {ι V U : Type} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U] {Ψ : V → U} (hΨ : Continuous Ψ)
    (S : ι → Set V) (hS : ∀ i, IsClosed (S i)) (hcov : ∀ v, ∃ i, v ∈ S i) (L : ι → V →L[ℝ] U) (hL : ∀ i, ∀ v ∈ S i, Ψ v = L i v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, ‖Ψ v - Ψ u‖ ≤ C * ‖v - u‖ := by
  have := Fintype.ofFinite ι
  refine ⟨∑ i, ‖L i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun u v => ?_⟩
  set C := ∑ i, ‖L i‖ with hC
  have hCi : ∀ i, ‖L i‖ ≤ C := fun i => Finset.single_le_sum (f := fun i => ‖L i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  let p : ℝ → V := fun s => u + s • (v - u)
  have hp : Continuous p := by fun_prop
  let T : Set ℝ := {s | ‖Ψ (p s) - Ψ u‖ ≤ C * (s * ‖v - u‖)}
  have hT : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  have key : Icc (0 : ℝ) 1 ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_exists_gt (hT.inter isClosed_Icc) (by simp [T, p]) fun s hs y hy => ?_
    have h1 : ∃ i, ∃ᶠ s' in 𝓝[>] s, p s' ∈ S i := by
      by_contra hcon
      push Not at hcon
      have h2 : ∀ᶠ s' in 𝓝[>] s, ∀ i, p s' ∉ S i := eventually_all.2 fun i => hcon i
      obtain ⟨s', hs'⟩ := h2.exists
      obtain ⟨i, hi⟩ := hcov (p s')
      exact hs' i hi
    obtain ⟨i, hi⟩ := h1
    have hsi : p s ∈ S i := isClosed_iff_frequently.1 ((hS i).preimage hp) s (hi.filter_mono nhdsWithin_le_nhds)
    obtain ⟨s', h3, h4⟩ := (hi.and_eventually (Ioc_mem_nhdsGT (show s < y from hy))).exists
    refine ⟨s', ?_, h4⟩
    have h5 : ‖Ψ (p s') - Ψ (p s)‖ ≤ C * ((s' - s) * ‖v - u‖) := by
      rw [hL i _ h3, hL i _ hsi, ← map_sub]
      have e : p s' - p s = (s' - s) • (v - u) := by simp only [p]; module
      rw [e]
      refine ((L i).le_opNorm _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith [h4.1])]
      exact mul_le_mul_of_nonneg_right (hCi i) (mul_nonneg (by linarith [h4.1]) (norm_nonneg _))
    have h6 : ‖Ψ (p s) - Ψ u‖ ≤ C * (s * ‖v - u‖) := hs.1
    show ‖Ψ (p s') - Ψ u‖ ≤ C * (s' * ‖v - u‖)
    calc ‖Ψ (p s') - Ψ u‖ ≤ ‖Ψ (p s') - Ψ (p s)‖ + ‖Ψ (p s) - Ψ u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  have := key (right_mem_Icc.2 zero_le_one)
  simpa [T, p] using this

section
variable {B : Type} [Fintype B] [DecidableEq B]

/-- `v ↦ K v` for a complex matrix `K` and a real vector `v` -/
noncomputable def ML (K : Matrix B B ℂ) : (B → ℝ) →L[ℝ] (B → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => K.mulVec fun i => (v i : ℂ)
      map_add' := fun u v => by rw [← Matrix.mulVec_add]; congr 1; funext i; simp
      map_smul' := fun r v => by
        have : (fun i => ((r • v) i : ℂ)) = (r : ℂ) • fun i => (v i : ℂ) := by funext i; simp
        rw [this, Matrix.mulVec_smul, RingHom.id_apply]; funext i; simp }

theorem ML_apply (K : Matrix B B ℂ) (v : B → ℝ) : ML K v = K.mulVec fun i => (v i : ℂ) := rfl

/-- `w ↦ Im(e^(iθ) w)` -/
noncomputable def imL (θ : ℝ) : (B → ℂ) →L[ℝ] (B → ℝ) :=
  Real.sin θ • (ContinuousLinearMap.pi fun i => reCLM.comp (ContinuousLinearMap.proj i)) + Real.cos θ • (ContinuousLinearMap.pi fun i => imCLM.comp (ContinuousLinearMap.proj i))

theorem imL_apply (θ : ℝ) (w : B → ℂ) (i : B) : imL θ w i = Real.sin θ * (w i).re + Real.cos θ * (w i).im := by
  simp [imL]

theorem imL_cont : Continuous (imL (B := B)) := by unfold imL; fun_prop

theorem imL_exp (θ : ℝ) (w : B → ℂ) (i : B) : imL θ w i = (exp ((θ : ℝ) * I) * w i).im := by
  rw [imL_apply, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]; ring

theorem imL_norm (θ : ℝ) (w : B → ℂ) : ‖imL θ w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [imL_exp, Real.norm_eq_abs]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact norm_le_pi_norm w i

/-- the weight `e^(iεθ)` -/
noncomputable def rho (h : ℕ) (θ : ℝ) : ℂ := exp ((eps h * θ : ℝ) * I)

theorem rho_cont (h : ℕ) : Continuous (rho h) := by unfold rho; fun_prop
theorem rho_norm (h : ℕ) (θ : ℝ) : ‖rho h θ‖ = 1 := norm_exp_ofReal_mul_I _

/-- the map is `Ψ1` in the first quarter and `Ψ2` in the second quarter -/
noncomputable def PP2 (Ψ1 Ψ2 : (B → ℝ) → (B → ℂ)) (θ : ℝ) : (B → ℝ) → (B → ℂ) := if θ ≤ Real.pi / 2 then Ψ1 else Ψ2

variable {Ψ1 Ψ2 : (B → ℝ) → (B → ℂ)} (h1 : Continuous Ψ1) (h2 : Continuous Ψ2)

include h1 h2 in
theorem PP2_meas (h : ℕ) (w : B → ℂ) : Measurable fun θ => rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w) := by
  have e : (fun θ => rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w)) = fun θ => if θ ≤ Real.pi / 2 then rho h θ • Ψ1 (imL θ w) else rho h θ • Ψ2 (imL θ w) := by
    funext θ; unfold PP2; split_ifs <;> rfl
  have c0 : Continuous fun θ => imL θ w := (imL_cont (B := B)).clm_apply continuous_const
  rw [e]
  exact Measurable.ite measurableSet_Iic ((rho_cont h).smul (h1.comp c0)).measurable ((rho_cont h).smul (h2.comp c0)).measurable

include h1 h2 in
theorem PP2_int (h : ℕ) (w : B → ℂ) (a b : ℝ) : IntervalIntegrable (fun θ => rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w)) volume a b := by
  have c0 : Continuous fun θ => imL θ w := (imL_cont (B := B)).clm_apply continuous_const
  refine IntervalIntegrable.mono_fun' (g := fun θ => ‖Ψ1 (imL θ w)‖ + ‖Ψ2 (imL θ w)‖) (((h1.comp c0).norm.add (h2.comp c0).norm).intervalIntegrable _ _)
    (PP2_meas h1 h2 h w).aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
  show ‖rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w)‖ ≤ _
  rw [norm_smul, rho_norm, one_mul]
  unfold PP2; split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

include h1 h2 in
/-- the derivative of the integral over an interval in which the map is linear near the curve of `w0` -/
theorem deriv_piece (h : ℕ) {C : ℝ} (hC : 0 ≤ C) (l1 : ∀ u v, ‖Ψ1 v - Ψ1 u‖ ≤ C * ‖v - u‖) (l2 : ∀ u v, ‖Ψ2 v - Ψ2 u‖ ≤ C * ‖v - u‖) {a b : ℝ} (hab : a ≤ b)
    (w0 : B → ℂ) (K : Matrix B B ℂ) (hloc : ∀ θ ∈ Ioo a b, θ ≠ Real.pi / 2 → ∀ᶠ v in 𝓝 (imL θ w0), PP2 Ψ1 Ψ2 θ v = ML K v) :
    HasFDerivAt (fun w => ∫ θ in a..b, rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w)) (∫ θ in a..b, rho h θ • ((ML K).comp (imL θ))) w0 := by
  have cF : Continuous fun θ => rho h θ • ((ML K).comp (imL (B := B) θ)) := (rho_cont h).smul ((continuous_const (y := ML K)).clm_comp imL_cont)
  have hne : ∀ᵐ θ : ℝ ∂volume, θ ≠ b ∧ θ ≠ Real.pi / 2 := by
    have hf : ({b, Real.pi / 2} : Set ℝ).Finite := by simp
    filter_upwards [hf.countable.ae_notMem volume] with θ hθ
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hθ
    exact hθ
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (bound := fun _ => C) (s := univ) univ_mem
    (Eventually.of_forall fun w => (PP2_meas h1 h2 h w).aestronglyMeasurable) (PP2_int h1 h2 h w0 a b) cF.aestronglyMeasurable
    (Eventually.of_forall fun θ _ => ?_) intervalIntegrable_const ?_).2
  · refine LipschitzOnWith.of_dist_le_mul fun w _ w' _ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, rho_norm, one_mul, Real.coe_nnabs, abs_of_nonneg hC]
    have h3 : ‖PP2 Ψ1 Ψ2 θ (imL θ w) - PP2 Ψ1 Ψ2 θ (imL θ w')‖ ≤ C * ‖imL θ w - imL θ w'‖ := by
      unfold PP2; split_ifs
      · exact l1 _ _
      · exact l2 _ _
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← map_sub]; exact imL_norm θ _
  · filter_upwards [hne] with θ hθ hθ'
    rw [uIoc_of_le hab] at hθ'
    have h3 := hloc θ ⟨hθ'.1, lt_of_le_of_ne hθ'.2 hθ.1⟩ hθ.2
    have h4 : HasFDerivAt (PP2 Ψ1 Ψ2 θ) (ML K) (imL θ w0) := (ML K).hasFDerivAt.congr_of_eventuallyEq h3
    exact (h4.comp w0 (imL θ).hasFDerivAt).const_smul (rho h θ)

/-- the componentwise map `δ ↦ (E_t(δ_i))_i` -/
noncomputable def Ev (h : ℕ) (δ : B → ℂ) (t : ℝ) : B → ℂ := fun i => E h t (δ i)

theorem E_explicit (h : ℕ) (t : ℝ) (z : ℂ) : E h t z = rho h t * (((Real.cos t * z.re - Real.sin t * z.im : ℝ) : ℂ) - ((eps h * (Real.sin t * z.re + Real.cos t * z.im) : ℝ) : ℂ) * I) := by
  show exp ((eps h * t : ℝ) * I) * (((exp ((t : ℝ) * I) * z).re : ℂ) - ((eps h * (exp ((t : ℝ) * I) * z).im : ℝ) : ℂ) * I) = _
  rw [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, rho]
  congr 4; ring

theorem E_deriv (h : ℕ) (z : ℂ) (t : ℝ) : HasDerivAt (fun t => E h t z) (-(1 - (eps h : ℂ) ^ 2) * (rho h t * ((Real.sin t * z.re + Real.cos t * z.im : ℝ) : ℂ))) t := by
  have e : (fun t => E h t z) = fun t => rho h t * (((Real.cos t * z.re - Real.sin t * z.im : ℝ) : ℂ) - ((eps h * (Real.sin t * z.re + Real.cos t * z.im) : ℝ) : ℂ) * I) := funext fun t => E_explicit h t z
  have d1 : HasDerivAt (rho h) (rho h t * ((eps h : ℂ) * I)) t := by
    have h0 : HasDerivAt (fun t : ℝ => ((eps h * t : ℝ) : ℂ) * I) (((eps h * 1 : ℝ) : ℂ) * I) t := (((hasDerivAt_id t).const_mul (eps h)).ofReal_comp).mul_const I
    have := h0.cexp
    rw [mul_one] at this; exact this
  have d2 : HasDerivAt (fun t => Real.cos t * z.re - Real.sin t * z.im) (-Real.sin t * z.re - Real.cos t * z.im) t := ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
  have d3 : HasDerivAt (fun t => eps h * (Real.sin t * z.re + Real.cos t * z.im)) (eps h * (Real.cos t * z.re + -Real.sin t * z.im)) t :=
    (((Real.hasDerivAt_sin t).mul_const _).add ((Real.hasDerivAt_cos t).mul_const _)).const_mul _
  rw [e]
  refine (d1.mul (d2.ofReal_comp.sub (d3.ofReal_comp.mul_const I))).congr_deriv ?_
  simp only [Pi.sub_apply]
  push_cast
  linear_combination (rho h t * (eps h : ℂ) * (-(eps h : ℂ) * (Complex.sin t * z.re + Complex.cos t * z.im))) * I_sq

theorem eps_lt (h : ℕ) (hh : 0 < h) : 1 - (eps h : ℂ) ^ 2 ≠ 0 := by
  have h1 : eps h < 1 := by
    unfold eps; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have h2 : 0 ≤ eps h := by unfold eps; positivity
  have h3 : (1 : ℝ) - eps h ^ 2 ≠ 0 := by nlinarith
  exact_mod_cast h3

/-- the integral over one interval -/
theorem piece_int (h : ℕ) (hh : 0 < h) (K : Matrix B B ℂ) (δ : B → ℂ) (a b : ℝ) :
    (∫ θ in a..b, rho h θ • ((ML K).comp (imL θ))) δ = (1 - (eps h : ℂ) ^ 2)⁻¹ • K.mulVec (Ev h δ a - Ev h δ b) := by
  have cF : Continuous fun θ => rho h θ • ((ML K).comp (imL (B := B) θ)) := (rho_cont h).smul ((continuous_const (y := ML K)).clm_comp imL_cont)
  rw [ContinuousLinearMap.intervalIntegral_apply (cF.intervalIntegrable _ _)]
  let TK : (B → ℂ) →L[ℝ] (B → ℂ) := (LinearMap.toContinuousLinearMap (toLin' K)).restrictScalars ℝ
  have hTK : ∀ v, TK v = K.mulVec v := fun v => toLin'_apply K v
  have d : ∀ θ, HasDerivAt (fun θ => (1 - (eps h : ℂ) ^ 2)⁻¹ • -TK (Ev h δ θ)) ((rho h θ • ((ML K).comp (imL θ))) δ) θ := fun θ => by
    have d1 : HasDerivAt (Ev h δ) (fun i => -(1 - (eps h : ℂ) ^ 2) * (rho h θ * ((Real.sin θ * (δ i).re + Real.cos θ * (δ i).im : ℝ) : ℂ))) θ := hasDerivAt_pi.2 fun i => E_deriv h (δ i) θ
    refine ((TK.hasFDerivAt.comp_hasDerivAt θ d1).neg.const_smul ((1 - (eps h : ℂ) ^ 2)⁻¹)).congr_deriv ?_
    have e1 : (fun i => -(1 - (eps h : ℂ) ^ 2) * (rho h θ * ((Real.sin θ * (δ i).re + Real.cos θ * (δ i).im : ℝ) : ℂ))) = (-(1 - (eps h : ℂ) ^ 2) * rho h θ) • fun i => ((imL θ δ i : ℝ) : ℂ) := by
      funext i; rw [Pi.smul_apply, imL_apply, smul_eq_mul]; ring
    rw [e1, hTK, Matrix.mulVec_smul, ← neg_smul, smul_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ML_apply]
    congr 1
    have := eps_lt h hh
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => d θ) ((cF.clm_apply continuous_const).intervalIntegrable _ _), hTK, hTK, ← smul_sub, Matrix.mulVec_sub]
  congr 1; abel

include h1 h2 in
/-- the derivative of the integral over the half turn -/
theorem deriv_total (h : ℕ) (hh : 0 < h) {C : ℝ} (hC : 0 ≤ C) (l1 : ∀ u v, ‖Ψ1 v - Ψ1 u‖ ≤ C * ‖v - u‖) (l2 : ∀ u v, ‖Ψ2 v - Ψ2 u‖ ≤ C * ‖v - u‖) {N : ℕ} {t : ℕ → ℝ}
    (ht : ∀ j ≤ N, t j ≤ t (j + 1)) (w0 : B → ℂ) (K : ℕ → Matrix B B ℂ)
    (hloc : ∀ j ≤ N, ∀ θ ∈ Ioo (t j) (t (j + 1)), θ ≠ Real.pi / 2 → ∀ᶠ v in 𝓝 (imL θ w0), PP2 Ψ1 Ψ2 θ v = ML (K j) v) :
    ∃ D' : (B → ℂ) →L[ℝ] (B → ℂ), HasFDerivAt (fun w => ∫ θ in t 0..t (N + 1), rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w)) D' w0 ∧
      ∀ δ, D' δ = (1 - (eps h : ℂ) ^ 2)⁻¹ • ∑ j ∈ Finset.range (N + 1), (K j).mulVec (Ev h δ (t j) - Ev h δ (t (j + 1))) := by
  refine ⟨∑ j ∈ Finset.range (N + 1), ∫ θ in t j..t (j + 1), rho h θ • ((ML (K j)).comp (imL θ)), ?_, fun δ => ?_⟩
  · have e : (fun w => ∫ θ in t 0..t (N + 1), rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w)) = fun w => ∑ j ∈ Finset.range (N + 1), ∫ θ in t j..t (j + 1), rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w) := by
      funext w
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => PP2_int h1 h2 h w _ _).symm
    rw [e]
    refine HasFDerivAt.fun_sum fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact deriv_piece h1 h2 h hC l1 l2 (ht j hj') w0 (K j) (hloc j hj')
  · rw [ContinuousLinearMap.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => piece_int h hh (K j) δ _ _

theorem Ev_pi (h : ℕ) (δ : B → ℂ) : Ev h δ Real.pi = (-(zeta h ^ 2)) • Ev h δ 0 := by
  funext i
  rw [Pi.smul_apply, Ev, Ev, E_explicit, E_explicit, smul_eq_mul]
  have e1 : rho h Real.pi = zeta h ^ 2 := by
    rw [rho, zeta, ← exp_nat_mul]; congr 1; unfold eps; push_cast; ring
  have e2 : rho h 0 = 1 := by rw [rho, mul_zero, ofReal_zero, zero_mul, exp_zero]
  rw [e1, e2, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  push_cast; ring

theorem abel (K : ℕ → Matrix B B ℂ) (P : ℕ → B → ℂ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (K j).mulVec (P j - P (j + 1)) = (K 0).mulVec (P 0) + ∑ k ∈ Finset.range N, (K (k + 1) - K k).mulVec (P (k + 1)) - (K N).mulVec (P (N + 1)) := by
  induction N with
  | zero => simp [Matrix.mulVec_sub]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => (K (k + 1) - K k).mulVec (P (k + 1))), Matrix.mulVec_sub, Matrix.sub_mulVec]; abel

/-- the sum of the pieces is `D(t)` -/
theorem sum_eq_Dt (h : ℕ) {N : ℕ} {t : ℕ → ℝ} (t0 : t 0 = 0) (tN : t (N + 1) = Real.pi) {K : ℕ → Matrix B B ℂ} (K0 : K 0 = 1) (KN : K N = (-(zeta h ^ 2)⁻¹) • 1)
    {Δ : Fin N → B → ℂ} {f : Fin N → B → ℝ} (hK : ∀ k : Fin N, K (k.val + 1) = K k.val + vecMulVec (Δ k) (fun i => (f k i : ℂ))) (δ : B → ℂ) :
    ∑ j ∈ Finset.range (N + 1), (K j).mulVec (Ev h δ (t j) - Ev h δ (t (j + 1))) = Dt h Δ f (fun k => t (k.val + 1)) δ := by
  rw [abel K (fun j => Ev h δ (t j)) N, t0, tN, K0, KN, Ev_pi, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, neg_mul_neg, inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne h)), one_smul,
    add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range (fun k => (K (k + 1) - K k).mulVec (Ev h δ (t (k + 1)))) N]
  show _ = ∑ k, E h (t (k.val + 1)) (∑ i, (f k i : ℂ) * δ i) • Δ k
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hK k, add_sub_cancel_left]
  have e : E h (t (k.val + 1)) (∑ i, (f k i : ℂ) * δ i) = ∑ i, (f k i : ℂ) * Ev h δ (t (k.val + 1)) i := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_smul, map_smul, real_smul]; rfl
  rw [e]
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

include h1 h2 in
theorem PP2_fmeas (h : ℕ) (w : B → ℂ) : Measurable fun θ => rho h θ • (fderiv ℝ (PP2 Ψ1 Ψ2 θ) (imL θ w)).comp (imL (B := B) θ) := by
  have c0 : Continuous fun θ => imL θ w := (imL_cont (B := B)).clm_apply continuous_const
  have e : (fun θ => rho h θ • (fderiv ℝ (PP2 Ψ1 Ψ2 θ) (imL θ w)).comp (imL (B := B) θ)) =
      fun θ => if θ ≤ Real.pi / 2 then rho h θ • (fderiv ℝ Ψ1 (imL θ w)).comp (imL (B := B) θ) else rho h θ • (fderiv ℝ Ψ2 (imL θ w)).comp (imL (B := B) θ) := by
    funext θ; unfold PP2; split_ifs <;> rfl
  have cc : Continuous fun q : ((B → ℝ) →L[ℝ] (B → ℂ)) × ((B → ℂ) →L[ℝ] (B → ℝ)) => q.1.comp q.2 := continuous_fst.clm_comp continuous_snd
  have m1 : ∀ Ψ : (B → ℝ) → (B → ℂ), Measurable fun θ => rho h θ • (fderiv ℝ Ψ (imL θ w)).comp (imL (B := B) θ) := fun Ψ =>
    (rho_cont h).measurable.smul (cc.measurable.comp (((measurable_fderiv ℝ Ψ).comp c0.measurable).prodMk imL_cont.measurable))
  rw [e]
  exact Measurable.ite measurableSet_Iic (m1 Ψ1) (m1 Ψ2)

/-- the integral of the derivatives -/
noncomputable def DD (h : ℕ) (Ψ : ℝ → (B → ℝ) → (B → ℂ)) (w : B → ℂ) : (B → ℂ) →L[ℝ] (B → ℂ) :=
  ∫ θ in (0 : ℝ)..Real.pi, rho h θ • (fderiv ℝ (Ψ θ) (imL θ w)).comp (imL (B := B) θ)

theorem PP2_lip {C : ℝ} (l1 : ∀ u v, ‖Ψ1 v - Ψ1 u‖ ≤ C * ‖v - u‖) (l2 : ∀ u v, ‖Ψ2 v - Ψ2 u‖ ≤ C * ‖v - u‖) (θ : ℝ) (u v : B → ℝ) : ‖PP2 Ψ1 Ψ2 θ v - PP2 Ψ1 Ψ2 θ u‖ ≤ C * ‖v - u‖ := by
  unfold PP2; split_ifs
  · exact l1 _ _
  · exact l2 _ _

include h1 h2 in
theorem DD_has (h : ℕ) {C : ℝ} (hC : 0 ≤ C) (l1 : ∀ u v, ‖Ψ1 v - Ψ1 u‖ ≤ C * ‖v - u‖) (l2 : ∀ u v, ‖Ψ2 v - Ψ2 u‖ ≤ C * ‖v - u‖) (w0 : B → ℂ)
    (hloc : ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc (0 : ℝ) Real.pi → ∃ K : Matrix B B ℂ, ∀ᶠ v in 𝓝 (imL θ w0), PP2 Ψ1 Ψ2 θ v = ML K v) :
    HasFDerivAt (fun w => ∫ θ in (0 : ℝ)..Real.pi, rho h θ • PP2 Ψ1 Ψ2 θ (imL θ w)) (DD h (PP2 Ψ1 Ψ2) w0) w0 := by
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (bound := fun _ => C) (s := univ) univ_mem
    (Eventually.of_forall fun w => (PP2_meas h1 h2 h w).aestronglyMeasurable) (PP2_int h1 h2 h w0 _ _) (PP2_fmeas h1 h2 h w0).aestronglyMeasurable
    (Eventually.of_forall fun θ _ => ?_) intervalIntegrable_const ?_).2
  · refine LipschitzOnWith.of_dist_le_mul fun w _ w' _ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, rho_norm, one_mul, Real.coe_nnabs, abs_of_nonneg hC]
    refine (PP2_lip l1 l2 θ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← map_sub]; exact imL_norm θ _
  · filter_upwards [hloc] with θ hθ hθ'
    obtain ⟨K, hK⟩ := hθ hθ'
    have h4 : HasFDerivAt (PP2 Ψ1 Ψ2 θ) (ML K) (imL θ w0) := (ML K).hasFDerivAt.congr_of_eventuallyEq hK
    exact (h4.differentiableAt.hasFDerivAt.comp w0 (imL θ).hasFDerivAt).const_smul (rho h θ)

include h1 h2 in
theorem DD_cont (h : ℕ) {C : ℝ} (hC : 0 ≤ C) (l1 : ∀ u v, ‖Ψ1 v - Ψ1 u‖ ≤ C * ‖v - u‖) (l2 : ∀ u v, ‖Ψ2 v - Ψ2 u‖ ≤ C * ‖v - u‖) (w0 : B → ℂ)
    (hloc : ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc (0 : ℝ) Real.pi → ∃ K : Matrix B B ℂ, ∀ᶠ v in 𝓝 (imL θ w0), PP2 Ψ1 Ψ2 θ v = ML K v) :
    ContinuousAt (DD h (PP2 Ψ1 Ψ2)) w0 := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Eventually.of_forall fun w => (PP2_fmeas h1 h2 h w).aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall fun θ _ => ?_) intervalIntegrable_const ?_
  · rw [norm_smul, rho_norm, one_mul]
    have e1 : ‖fderiv ℝ (PP2 Ψ1 Ψ2 θ) (imL θ w)‖ ≤ C := norm_fderiv_le_of_lip' ℝ hC (Eventually.of_forall fun v => PP2_lip l1 l2 θ _ _)
    have e2 : ‖(imL (B := B) θ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact imL_norm θ v
    calc _ ≤ ‖fderiv ℝ (PP2 Ψ1 Ψ2 θ) (imL θ w)‖ * ‖(imL (B := B) θ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul e1 e2 (norm_nonneg _) hC
      _ = C := mul_one C
  · filter_upwards [hloc] with θ hθ hθ'
    obtain ⟨K, hK⟩ := hθ hθ'
    have c0 : Continuous fun w => imL (B := B) θ w := (imL θ).continuous
    have e1 : ∀ᶠ w in 𝓝 w0, fderiv ℝ (PP2 Ψ1 Ψ2 θ) (imL θ w) = ML K := by
      have := c0.continuousAt.eventually (eventually_eventually_nhds.2 hK)
      filter_upwards [this] with w hw
      have h5 : HasFDerivAt (PP2 Ψ1 Ψ2 θ) (ML K) (imL θ w) := (ML K).hasFDerivAt.congr_of_eventuallyEq hw
      exact h5.fderiv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e1] with w hw
    rw [hw, e1.self_of_nhds]

/-- a point of a half turn that is no break point is in one of the open intervals -/
theorem cell_ex {t : ℕ → ℝ} {θ : ℝ} (n : ℕ) (h0 : t 0 < θ) (hn : θ ≤ t n) : ∃ j < n, t j < θ ∧ θ ≤ t (j + 1) := by
  induction n with
  | zero => exact absurd hn (not_le.2 h0)
  | succ n ih =>
    rcases le_or_gt θ (t n) with h | h
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, by omega, h'⟩
    · exact ⟨n, by omega, h, hn⟩

theorem ae_cells {t : ℕ → ℝ} {N : ℕ} (t0 : t 0 = 0) (tN : t (N + 1) = Real.pi) {P : ℝ → Prop} (hP : ∀ j ≤ N, ∀ θ ∈ Ioo (t j) (t (j + 1)), θ ≠ Real.pi / 2 → P θ) :
    ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc (0 : ℝ) Real.pi → P θ := by
  have hf : (insert (Real.pi / 2) (t '' (Finset.range (N + 2) : Set ℕ))).Finite := ((Finset.finite_toSet _).image t).insert _
  filter_upwards [hf.countable.ae_notMem volume] with θ hθ hθ'
  rw [uIoc_of_le Real.pi_pos.le] at hθ'
  rw [mem_insert_iff, not_or] at hθ
  obtain ⟨j, hj, h3, h4⟩ := cell_ex (t := t) (N + 1) (by rw [t0]; exact hθ'.1) (by rw [tN]; exact hθ'.2)
  refine hP j (by omega) θ ⟨h3, lt_of_le_of_ne h4 fun h => hθ.2 ⟨j + 1, ?_, h.symm⟩⟩ hθ.1
  exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))

end
end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex MeasureTheory Filter Topology Set
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- a tropical point that is positive at all labels of a cluster is in the cone of this cluster -/
theorem supp_full {c : B → B →₀ ℝ} (hc : Lists χ c) (φ : TT χ) (h : ∀ i, 0 < φ.1 (lab hc i)) : φ.1 ∈ TTD χ c := by
  obtain ⟨d, hd, hy⟩ := TT_list cs χ φ.2
  have h1 : ∀ i, ∃ j, d j = c i := fun i => hy.2 (lab hc i) (h i).ne'
  choose τ hτ using h1
  have h2 : Function.Injective τ := fun i j e => hc.1 (by rw [← hτ i, ← hτ j, e])
  have h3 := (Finite.injective_iff_surjective.1 h2)
  refine ⟨φ.2, fun b hb => ?_⟩
  obtain ⟨j, hj⟩ := hy.2 b hb
  obtain ⟨i, rfl⟩ := h3 j
  exact ⟨i, by rw [← hτ i, hj]⟩

theorem Fr_eq (hM : IsIrreducible M) {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) : Fr cs χ a d = LamW cs χ a d * cM (Gm cs χ a d) := by
  rw [LamW, Lam_mul (Gm_ne cs χ hM ha hd)]
  ext i j
  rw [Fr, Matrix.of_apply, Matrix.smul_apply, Gc, Matrix.of_apply, zpow_sub_one₀ (zeta_ne _), smul_eq_mul]; ring

theorem cM_vec (G : Matrix B B ℝ) (v : B → ℝ) : (cM G).mulVec (fun i => (v i : ℂ)) = fun i => ((G.mulVec v i : ℝ) : ℂ) := by
  funext i; simp [Matrix.mulVec, dotProduct, cM]

include hM in
/-- on the cone of `d` the first part is the linear map `Λ(a, d)` of the coordinates at `a` -/
theorem Phi_cone {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {φ : Lbl cs → ℝ} (hφ : φ ∈ TTD χ d) : Phi cs χ a φ = (LamW cs χ a d).mulVec fun i => (q χ a φ i : ℂ) := by
  rw [q_TTD cs χ hd hφ.2 χ a, ← cM_vec, Matrix.mulVec_mulVec, ← Fr_eq cs χ hM ha hd]
  funext i
  show ∑ b : Lbl cs, (col cs χ a b.1 i : ℂ) * zeta χ.order ^ ((levIdx χ b.1 : ℤ) - time χ (a i) (num χ (a i) b.1)) * (φ b : ℂ) = ∑ j, Fr cs χ a d i j * (φ (lab hd j) : ℂ)
  refine (Fintype.sum_of_injective (lab hd) (lab_inj cs χ hd) _ _ (fun b hb => ?_) fun j => ?_).symm
  · by_cases h0 : φ b = 0
    · rw [h0, ofReal_zero, mul_zero]
    · obtain ⟨j, hj⟩ := hφ.2 b h0
      exact absurd ⟨j, Subtype.ext hj⟩ hb
  · rw [Fr, Matrix.of_apply]
    have : Eab χ a d i j - 1 = (levIdx χ (d j) : ℤ) - time χ (a i) (num χ (a i) (d j)) := by unfold Eab; ring
    rw [this]; rfl

/-- the two pieces of the integrand as functions of the coordinates -/
noncomputable def Psi {d : B → B →₀ ℝ} (hd : Lists χ d) (R : Matrix B B ℂ) (H : Matrix B B ℝ) (v : B → ℝ) : B → ℂ := R.mulVec (Phi cs χ d ((hq cs χ hM hd).symm (H.mulVec v)).1)

theorem Phi_cont (a : B → B →₀ ℝ) : Continuous fun φ : TT χ => Phi cs χ a φ.1 :=
  continuous_pi fun i => continuous_finsetSum _ fun b _ => continuous_const.mul (Complex.continuous_ofReal.comp (cont_at cs χ b))

theorem mv_cont (H : Matrix B B ℝ) : Continuous fun v : B → ℝ => H.mulVec v := by fun_prop

theorem Psi_cont {d : B → B →₀ ℝ} (hd : Lists χ d) (R : Matrix B B ℂ) (H : Matrix B B ℝ) : Continuous (Psi cs χ hM hd R H) := by
  have h1 : Continuous fun v : B → ℝ => Phi cs χ d ((hq cs χ hM hd).symm (H.mulVec v)).1 := (Phi_cont cs χ d).comp ((hq cs χ hM hd).symm.continuous.comp (mv_cont H))
  unfold Psi
  fun_prop

theorem Psi_lin {d : B → B →₀ ℝ} (hd : Lists χ d) (R : Matrix B B ℂ) (H : Matrix B B ℝ) {c : B → B →₀ ℝ} (hc : Lists χ c) {v : B → ℝ} (h : ((hq cs χ hM hd).symm (H.mulVec v)).1 ∈ TTD χ c) :
    Psi cs χ hM hd R H v = ML (R * LamW cs χ d c * cM H) v := by
  have h1 : q χ d ((hq cs χ hM hd).symm (H.mulVec v)).1 = H.mulVec v := (hq cs χ hM hd).apply_symm_apply _
  rw [Psi, Phi_cone cs χ hM hd hc h, h1, ML_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cM_vec]

theorem lists_finite (χ : Bicolouring cs) : Finite {c : B → B →₀ ℝ // Lists χ c} := by
  refine Finite.of_injective (β := B → Lbl cs) (fun c i => lab c.2 i) fun c c' h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

theorem Psi_lip {d : B → B →₀ ℝ} (hd : Lists χ d) (R : Matrix B B ℂ) (H : Matrix B B ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, ‖Psi cs χ hM hd R H v - Psi cs χ hM hd R H u‖ ≤ C * ‖v - u‖ := by
  have := lists_finite cs χ
  refine pl_lip (ι := {c : B → B →₀ ℝ // Lists χ c}) (Psi_cont cs χ hM hd R H) (fun c => {v | ((hq cs χ hM hd).symm (H.mulVec v)).1 ∈ TTD χ c.1})
    (fun c => (TTD_closed cs χ c.2).preimage (continuous_subtype_val.comp ((hq cs χ hM hd).symm.continuous.comp (mv_cont H)))) (fun v => ?_)
    (fun c => ML (R * LamW cs χ d c.1 * cM H)) fun c v hv => Psi_lin cs χ hM hd R H c.2 hv
  obtain ⟨c, hc, h⟩ := TT_list cs χ ((hq cs χ hM hd).symm (H.mulVec v)).2
  exact ⟨⟨c, hc⟩, h⟩

/-- near a point whose tropical point is positive on the cluster `c`, the piece is linear -/
theorem Psi_near {d : B → B →₀ ℝ} (hd : Lists χ d) (R : Matrix B B ℂ) (H : Matrix B B ℝ) {c : B → B →₀ ℝ} (hc : Lists χ c) {v : B → ℝ} (h : ∀ i, 0 < ((hq cs χ hM hd).symm (H.mulVec v)).1 (lab hc i)) :
    ∀ᶠ v' in 𝓝 v, Psi cs χ hM hd R H v' = ML (R * LamW cs χ d c * cM H) v' := by
  have h1 : ∀ᶠ v' in 𝓝 v, ∀ i, 0 < ((hq cs χ hM hd).symm (H.mulVec v')).1 (lab hc i) := eventually_all.2 fun i =>
    (((cont_at cs χ (lab hc i)).comp ((hq cs χ hM hd).symm.continuous.comp (mv_cont H))).continuousAt).eventually (lt_mem_nhds (h i))
  filter_upwards [h1] with v' hv'
  exact Psi_lin cs χ hM hd R H hc (supp_full cs χ hc _ hv')

/-! ### the orbit in the coordinates -/

include hM in
/-- the second component of `act(iθ) z` for `0 ≤ θ ≤ π`, in the coordinates `w` of `z` at `a` -/
theorem orbit {act : ℂ → CS χ → CS χ} (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {z : CS χ} {w : B → ℂ}
    (hw : cx (q χ a z.1.1.1) (q χ a z.1.2.1) = w) (h1 : ∀ i, 0 < (w i).im) (h2 : ∀ i, 0 < (Gm cs χ a d)⁻¹.mulVec (fun i => (w i).re) i) :
    (∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), q χ a (act ((θ : ℂ) * I) z).1.2.1 = imL θ w) ∧
    ∀ θ ∈ Icc (Real.pi / 2) Real.pi, q χ d (act ((θ : ℂ) * I) z).1.2.1 = (Gm cs χ a d)⁻¹.mulVec (imL θ w) := by
  obtain ⟨T, J, hT, -, -, -, -, -, -, -, hC4, -, act0, -, hu, -, c7, c8, -, -⟩ := unitProof_CLHALF B W M cs hM χ
  obtain rfl := hu act hF
  have hre : ∀ i, q χ a z.1.1.1 i = (w i).re := fun i => by rw [← hw]; simp [cx]
  have him : ∀ i, q χ a z.1.2.1 i = (w i).im := fun i => by rw [← hw]; simp [cx]
  have hH : ∀ i, ((q χ a z.1.1.1 i : ℂ) + (q χ a z.1.2.1 i : ℂ) * Complex.I) ∈ Hhalf := fun i => (mem_Hhalf _ _).2 (Or.inl (by rw [him]; exact h1 i))
  have hG := Gm_ne cs χ hM ha hd
  have hq1 : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), q χ a (act ((θ : ℂ) * I) z).1.2.1 = imL θ w := fun θ hθ => by
    have := c7 z a ha hH θ hθ
    rw [hw] at this
    funext i
    have h3 := congrArg Complex.im (congrFun this i)
    rw [imL_exp]
    simpa [cx] using h3
  refine ⟨hq1, fun θ hθ => ?_⟩
  have hz' := c8 z
  have hpi : (Real.pi : ℂ) / 2 * I = ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have e1 : act ((θ : ℂ) * I) z = act (((θ - Real.pi / 2 : ℝ) : ℂ) * I) (act ((Real.pi : ℂ) / 2 * I) z) := by
    rw [← hF.add]; congr 1; push_cast; ring
  -- the coordinates of the quarter point at `d`
  have hre' : (fun i => (w i).re) = q χ a z.1.1.1 := funext fun i => (hre i).symm
  have x1 : q χ d z.1.1.1 = (Gm cs χ a d)⁻¹.mulVec fun i => (w i).re := by
    obtain ⟨ψ, g1, g2⟩ := pt_cone cs χ hM hd fun i => (h2 i).le
    have g3 : q χ a ψ.1 = q χ a z.1.1.1 := by
      rw [q_TTD cs χ hd g1.2 χ a, ← q_own cs χ hM hd g1, g2, Matrix.mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG), Matrix.one_mulVec, hre']
    rw [← q_inj cs χ hM ha g3, g2]
  have x2 : q χ a (T z.1.2).1 = fun i => -(w i).im := by
    have h3 := c7 z a ha hH (Real.pi / 2) ⟨by positivity, le_rfl⟩
    rw [← hpi, hz', hw] at h3
    funext i
    have h4 := congrArg Complex.re (congrFun h3 i)
    rw [hpi, Pi.smul_apply, smul_eq_mul, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_pi_div_two, Real.sin_pi_div_two] at h4
    simp only [cx, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul, zero_sub, one_mul] at h4
    exact h4
  have x3 : q χ d (T z.1.2).1 = (Gm cs χ a d)⁻¹.mulVec fun i => -(w i).im := by
    have h3 := (hC4 a d ha hd).2 (T z.1.2) 0 (fun i => (w i).im) (fun i => le_rfl) (fun i => (h1 i).le) (by rw [x2, Matrix.mulVec_zero, zero_sub]; rfl)
    rw [← x2, ← h3, Matrix.mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG), Matrix.one_mulVec]
  have hH' : ∀ i, ((q χ d (act ((Real.pi : ℂ) / 2 * I) z).1.1.1 i : ℂ) + (q χ d (act ((Real.pi : ℂ) / 2 * I) z).1.2.1 i : ℂ) * Complex.I) ∈ Hhalf := fun i => (mem_Hhalf _ _).2 (Or.inl (by
    rw [hz']; show 0 < q χ d z.1.1.1 i; rw [x1]; exact h2 i))
  have h5 := c7 (act ((Real.pi : ℂ) / 2 * I) z) d hd hH' (θ - Real.pi / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [← e1, hz'] at h5
  have h6 : (Gm cs χ a d)⁻¹.mulVec (imL θ w) = Real.sin θ • (Gm cs χ a d)⁻¹.mulVec (fun i => (w i).re) - Real.cos θ • (Gm cs χ a d)⁻¹.mulVec (fun i => -(w i).im) := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    congr 1; funext i
    rw [imL_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  rw [h6, ← x1, ← x3]
  funext i
  have h7 := congrArg Complex.im (congrFun h5 i)
  rw [Pi.smul_apply, smul_eq_mul, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at h7
  simp only [cx, add_re, add_im, ofReal_re, mul_re, mul_im, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at h7
  rw [h7, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

end
end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex MeasureTheory Filter Topology Set
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {act : ℂ → CS χ → CS χ} {p : CS χ} {N m : ℕ} {t : ℕ → ℝ} {c : ℕ → B → B →₀ ℝ} {x : ℕ → B}

theorem Cells.mono (H : Cells cs χ act p N m t c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N + 1) : t i ≤ t j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (H.lt j (by omega)).le
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

include hM in
/-- the clusters of a half turn are a chain of flips from `c 0` to `(c 0)[1]` -/
theorem HalfTurn.chain (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : HalfTurn cs χ act p N m t c x) : ∃ σ : Equiv.Perm B, IsChain cs χ N c x σ := by
  have h0 := H.lists 0 (Nat.zero_le _)
  have hN := H.lists N le_rfl
  obtain ⟨T, J, hT, -, -, -, -, -, -, -, -, -, act0, -, hu, -, -, -, c8, -⟩ := unitProof_CLHALF B W M cs hM χ
  obtain rfl := hu act hF
  have y0 : ∀ i, 0 < p.1.2.1 (lab h0 i) := fun i => by
    have := H.cell 0 (Nat.zero_le _) 0 ⟨le_rfl, Real.pi_pos.le⟩ (Or.inl rfl) (Or.inr (by have := H.lt 0 (Nat.zero_le _); rwa [H.t_zero] at this)) (lab h0 i) ⟨i, rfl⟩
    rwa [ofReal_zero, zero_mul, hF.zero] at this
  have hy0 := supp_full cs χ h0 p.1.2 y0
  have h1 : ∀ i, ∃ j, c 0 j = Rphi χ (c N i) := fun i => by
    have h2 := H.cell N le_rfl Real.pi ⟨Real.pi_pos.le, le_rfl⟩ (Or.inr (by have := H.lt N le_rfl; rwa [H.t_last] at this)) (Or.inl rfl) (lab hN i) ⟨i, rfl⟩
    rw [c8 p] at h2
    have h3 : 0 < p.1.2.1 (up χ (lab hN i)) := by rw [← hT]; exact h2
    exact hy0.2 _ h3.ne'
  choose τ hτ using h1
  have hi : Function.Injective τ := fun i j e => by
    have h2 : up χ (lab hN i) = up χ (lab hN j) := Subtype.ext (by
      show Rphi χ (c N i) = Rphi χ (c N j)
      rw [← hτ i, ← hτ j, e])
    exact lab_inj cs χ hN (up_inj cs χ h2)
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hi), H.lists, H.flip, fun i => (hτ i).symm⟩

/-- the two pieces of the integrand for the clusters `a` (first quarter) and `d` (second quarter) -/
noncomputable def QQ {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) : ℝ → (B → ℝ) → (B → ℂ) :=
  PP2 (Psi cs χ hM ha 1 1) (Psi cs χ hM hd (Fr cs χ a d) (Gm cs χ a d)⁻¹)

include hM in
theorem QQ_lip {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) : ∃ C : ℝ, 0 ≤ C ∧ (∀ u v, ‖Psi cs χ hM ha 1 1 v - Psi cs χ hM ha 1 1 u‖ ≤ C * ‖v - u‖) ∧
    ∀ u v, ‖Psi cs χ hM hd (Fr cs χ a d) (Gm cs χ a d)⁻¹ v - Psi cs χ hM hd (Fr cs χ a d) (Gm cs χ a d)⁻¹ u‖ ≤ C * ‖v - u‖ := by
  obtain ⟨C1, C1p, l1⟩ := Psi_lip cs χ hM ha 1 1
  obtain ⟨C2, C2p, l2⟩ := Psi_lip cs χ hM hd (Fr cs χ a d) (Gm cs χ a d)⁻¹
  exact ⟨max C1 C2, le_max_of_le_left C1p, fun u v => (l1 u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun u v => (l2 u v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

theorem hq_eq {d : B → B →₀ ℝ} (hd : Lists χ d) (ψ : TT χ) (v : B → ℝ) (h : q χ d ψ.1 = v) : (hq cs χ hM hd).symm v = ψ := by
  rw [← h]; exact (hq cs χ hM hd).symm_apply_apply ψ

include hM in
/-- the first part is the piece of the integrand at the curve `Im(e^(iθ) w)` -/
theorem Yc_eq (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {z : CS χ} {w : B → ℂ}
    (hw : cx (q χ a z.1.1.1) (q χ a z.1.2.1) = w) (g1 : ∀ i, 0 < (w i).im) (g2 : ∀ i, 0 < (Gm cs χ a d)⁻¹.mulVec (fun i => (w i).re) i) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    Yc cs χ act a d z θ = QQ cs χ hM ha hd θ (imL θ w) := by
  obtain ⟨o1, o2⟩ := orbit cs χ hM hF ha hd hw g1 g2
  unfold Yc QQ PP2
  split_ifs with h
  · have := hq_eq cs χ hM ha _ _ (o1 θ ⟨hθ.1, h⟩)
    rw [Psi, Matrix.one_mulVec, Matrix.one_mulVec, this]
  · have := hq_eq cs χ hM hd _ _ (o2 θ ⟨by linarith, hθ.2⟩)
    rw [Psi, this]

include hM in
/-- the averaged map as an integral of the two pieces -/
theorem avg_key (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {z : CS χ} {w : B → ℂ}
    (hw : cx (q χ a z.1.1.1) (q χ a z.1.2.1) = w) (g1 : ∀ i, 0 < (w i).im) (g2 : ∀ i, 0 < (Gm cs χ a d)⁻¹.mulVec (fun i => (w i).re) i) :
    avg cs χ act a d z = ((2 / Real.pi : ℝ) : ℂ) • ∫ θ in (0 : ℝ)..Real.pi, rho χ.order θ • QQ cs χ hM ha hd θ (imL θ w) := by
  unfold avg
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  show exp ((eps χ.order * θ : ℝ) * I) • _ = exp ((eps χ.order * θ : ℝ) * I) • _
  rw [Yc_eq cs χ hM hF ha hd hw g1 g2 hθ]

/-- the coordinates are positive -/
theorem pos_w (hM : IsIrreducible M) {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {z : CS χ} {w : B → ℂ} (hw : cx (q χ a z.1.1.1) (q χ a z.1.2.1) = w)
    (y0 : ∀ i, 0 < z.1.2.1 (lab ha i)) (x0 : ∀ i, 0 < z.1.1.1 (lab hd i)) : (∀ i, 0 < (w i).im) ∧ ∀ i, 0 < (Gm cs χ a d)⁻¹.mulVec (fun i => (w i).re) i := by
  constructor
  · intro i
    have h1 : (w i).im = q χ a z.1.2.1 i := by rw [← hw]; simp [cx]
    rw [h1, q_own cs χ hM ha (supp_full cs χ ha _ y0)]; exact y0 i
  · intro i
    have h1 : (fun i => (w i).re) = q χ a z.1.1.1 := funext fun i => by rw [← hw]; simp [cx]
    have h2 := supp_full cs χ hd _ x0
    rw [h1, q_TTD cs χ hd h2.2 χ a, Matrix.mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Gm_ne cs χ hM ha hd)), Matrix.one_mulVec]; exact x0 i

theorem pos_ev (a d : B → B →₀ ℝ) {w0 : B → ℂ} (w1 : ∀ i, 0 < (w0 i).im) (w2 : ∀ i, 0 < (Gm cs χ a d)⁻¹.mulVec (fun i => (w0 i).re) i) :
    ∀ᶠ w : B → ℂ in 𝓝 w0, (∀ i, 0 < (w i).im) ∧ ∀ i, 0 < (Gm cs χ a d)⁻¹.mulVec (fun i => (w i).re) i := by
  refine Filter.Eventually.and (eventually_all.2 fun i => ((Complex.continuous_im.comp (continuous_apply i)).continuousAt (x := w0)).eventually (lt_mem_nhds (w1 i))) (eventually_all.2 fun i => ?_)
  have : Continuous fun w : B → ℂ => (Gm cs χ a d)⁻¹.mulVec (fun i => (w i).re) i :=
    (continuous_apply i).comp ((mv_cont _).comp (continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)))
  exact this.continuousAt.eventually (lt_mem_nhds (w2 i))

include hM in
theorem Cells.pos (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : Cells cs χ act p N m t c) :
    (∀ i, 0 < p.1.2.1 (lab (H.lists 0 (Nat.zero_le _)) i)) ∧ ∀ i, 0 < p.1.1.1 (lab (H.lists m H.quarter.1) i) := by
  have hpi := Real.pi_pos
  constructor
  · intro i
    have := H.cell 0 (Nat.zero_le _) 0 ⟨le_rfl, Real.pi_pos.le⟩ (Or.inl rfl) (Or.inr (by have := H.lt 0 (Nat.zero_le _); rwa [H.t_zero] at this)) (lab (H.lists 0 (Nat.zero_le _)) i) ⟨i, rfl⟩
    rwa [ofReal_zero, zero_mul, hF.zero] at this
  · intro i
    have := H.cell m H.quarter.1 (Real.pi / 2) ⟨by linarith, by linarith⟩ (Or.inr H.quarter.2.1) (Or.inr H.quarter.2.2) (lab (H.lists m H.quarter.1) i) ⟨i, rfl⟩
    obtain ⟨T, J, -, -, -, -, -, -, -, -, -, -, act0, -, hu, -, -, c8, -, -⟩ := unitProof_CLHALF B W M cs hM χ
    obtain rfl := hu act hF
    have e : ((Real.pi / 2 : ℝ) : ℂ) * I = (Real.pi : ℂ) / 2 * I := by push_cast; ring
    rw [e, c8 p] at this
    exact this

include hM in
/-- between two crossing times the integrand is linear near the curve, with the matrix `K_j` -/
theorem Cells.loc (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : Cells cs χ act p N m t c) {w0 : B → ℂ} (hw0 : cx (q χ (c 0) p.1.1.1) (q χ (c 0) p.1.2.1) = w0) :
    ∀ j ≤ N, ∀ θ ∈ Ioo (t j) (t (j + 1)), θ ≠ Real.pi / 2 → ∀ᶠ v in 𝓝 (imL θ w0), QQ cs χ hM (H.lists 0 (Nat.zero_le _)) (H.lists m H.quarter.1) θ v = ML (KW cs χ c m j) v := by
  intro j hj θ hθ hne
  have hA := H.lists 0 (Nat.zero_le _)
  have hD := H.lists m H.quarter.1
  obtain ⟨w1, w2⟩ := pos_w cs χ hM hA hD hw0 (H.pos cs χ hM hF).1 (H.pos cs χ hM hF).2
  obtain ⟨o1, o2⟩ := orbit cs χ hM hF hA hD hw0 w1 w2
  have hθ' : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by rw [← H.t_zero]; exact (H.mono cs χ (Nat.zero_le j) (by omega)).trans hθ.1.le, by rw [← H.t_last]; exact hθ.2.le.trans (H.mono cs χ (by omega) le_rfl)⟩
  have hpos := H.cell j hj θ hθ' (Or.inr hθ.1) (Or.inr hθ.2)
  have hcj := H.lists j hj
  unfold QQ PP2
  split_ifs with h
  · have hjm : j ≤ m := by
      by_contra hc
      have := H.mono cs χ (show m + 1 ≤ j by omega) (by omega)
      linarith [H.quarter.2.2, hθ.1]
    have e1 := hq_eq cs χ hM hA _ _ (o1 θ ⟨hθ'.1, h⟩)
    have e2 := Psi_near cs χ hM hA 1 1 hcj (v := imL θ w0) (fun i => by rw [Matrix.one_mulVec, e1]; exact hpos _ ⟨i, rfl⟩)
    have e3 : (1 : Matrix B B ℂ) * LamW cs χ (c 0) (c j) * cM (1 : Matrix B B ℝ) = KW cs χ c m j := by rw [cM_one, Matrix.one_mul, Matrix.mul_one, KW, if_pos hjm]
    rw [e3] at e2; exact e2
  · have hjm : m ≤ j := by
      by_contra hc
      have := H.mono cs χ (show j + 1 ≤ m by omega) (by have := H.quarter.1; omega)
      linarith [H.quarter.2.1, hθ.2]
    have e1 := hq_eq cs χ hM hD _ _ (o2 θ ⟨by linarith, hθ'.2⟩)
    have e2 := Psi_near cs χ hM hD (Fr cs χ (c 0) (c m)) (Gm cs χ (c 0) (c m))⁻¹ hcj (v := imL θ w0) (fun i => by rw [e1]; exact hpos _ ⟨i, rfl⟩)
    have e3 : Fr cs χ (c 0) (c m) * LamW cs χ (c m) (c j) * cM (Gm cs χ (c 0) (c m))⁻¹ = KW cs χ c m j := by rw [Fr_eq cs χ hM hA hD, KW_ge cs χ hM H.lists H.quarter.1 hjm]
    rw [e3] at e2; exact e2

include hM in
/-- the averaged map is differentiable at each point with finitely many crossing times (ties allowed) -/
theorem avg_has (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : Cells cs χ act p N m t c) {φ : (B → ℂ) → CS χ} {w0 : B → ℂ} (hw0 : cx (q χ (c 0) p.1.1.1) (q χ (c 0) p.1.2.1) = w0)
    (hφ : ∀ᶠ w in 𝓝 w0, cx (q χ (c 0) (φ w).1.1.1) (q χ (c 0) (φ w).1.2.1) = w) :
    HasFDerivAt (fun w => avg cs χ act (c 0) (c m) (φ w)) (((2 / Real.pi : ℝ) : ℂ) • DD χ.order (QQ cs χ hM (H.lists 0 (Nat.zero_le _)) (H.lists m H.quarter.1)) w0) w0 := by
  have hA := H.lists 0 (Nat.zero_le _)
  have hD := H.lists m H.quarter.1
  obtain ⟨w1, w2⟩ := pos_w cs χ hM hA hD hw0 (H.pos cs χ hM hF).1 (H.pos cs χ hM hF).2
  obtain ⟨C, hC, l1, l2⟩ := QQ_lip cs χ hM hA hD
  have h := DD_has (Psi_cont cs χ hM hA 1 1) (Psi_cont cs χ hM hD (Fr cs χ (c 0) (c m)) (Gm cs χ (c 0) (c m))⁻¹) χ.order hC l1 l2 w0
    (ae_cells H.t_zero H.t_last fun j hj θ hθ hne => ⟨_, H.loc cs χ hM hF hw0 j hj θ hθ hne⟩)
  refine (h.const_smul ((2 / Real.pi : ℝ) : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [hφ, pos_ev cs χ (c 0) (c m) w1 w2] with w g0 g
  exact avg_key cs χ hM hF hA hD g0 g.1 g.2

include hM in

theorem avg_deriv (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : HalfTurn cs χ act p N m t c x) {φ : (B → ℂ) → CS χ} {w0 : B → ℂ} (hw0 : cx (q χ (c 0) p.1.1.1) (q χ (c 0) p.1.2.1) = w0)
    (hφ : ∀ᶠ w in 𝓝 w0, cx (q χ (c 0) (φ w).1.1.1) (q χ (c 0) (φ w).1.2.1) = w) {Δ : Fin N → B → ℂ} {f : Fin N → B → ℝ}
    (hΔ : ∀ k : Fin N, KW cs χ c m (k.val + 1) = KW cs χ c m k.val + vecMulVec (Δ k) (fun i => (f k i : ℂ))) :
    ∃ D' : (B → ℂ) →L[ℝ] (B → ℂ), HasFDerivAt (fun w => avg cs χ act (c 0) (c m) (φ w)) D' w0 ∧
      ∀ δ, D' δ = (2 / (Real.pi * (1 - eps χ.order ^ 2)) : ℝ) • Dt χ.order Δ f (fun k => t (k.val + 1)) δ := by
  obtain ⟨σ, S⟩ := H.chain cs χ hM hF
  have hh : 0 < χ.order := lt_of_lt_of_le two_pos (SGINST.two_le_order cs χ hM)
  have hA := H.lists 0 (Nat.zero_le _)
  have hD := H.lists m H.quarter.1
  obtain ⟨w1, w2⟩ := pos_w cs χ hM hA hD hw0 (H.pos cs χ hM hF).1 (H.pos cs χ hM hF).2
  obtain ⟨C, hC, l1, l2⟩ := QQ_lip cs χ hM hA hD
  obtain ⟨D0, d1, d2⟩ := deriv_total (Psi_cont cs χ hM hA 1 1) (Psi_cont cs χ hM hD (Fr cs χ (c 0) (c m)) (Gm cs χ (c 0) (c m))⁻¹) χ.order hh hC l1 l2
    (fun j hj => (H.lt j hj).le) w0 (KW cs χ c m) (H.loc cs χ hM hF hw0)
  rw [H.t_zero, H.t_last] at d1
  refine ⟨((2 / Real.pi : ℝ) : ℂ) • D0, ?_, fun δ => ?_⟩
  · refine (d1.const_smul ((2 / Real.pi : ℝ) : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hφ, pos_ev cs χ (c 0) (c m) w1 w2] with w g0 g
    exact avg_key cs χ hM hF hA hD g0 g.1 g.2
  · rw [ContinuousLinearMap.smul_apply, d2, sum_eq_Dt χ.order H.t_zero H.t_last (KW_zero cs χ hM S m) (KW_last cs χ hM S H.quarter.1) hΔ, smul_smul, ← Complex.coe_smul]
    congr 1
    have := eps_lt χ.order hh
    push_cast
    rw [div_mul_eq_div_div, div_eq_mul_inv (2 / (Real.pi : ℂ))]

include hM in
/-- with `n + 1` crossings the derivative of the averaged map is injective. -/
theorem avg_main (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : HalfTurn cs χ act p N m t c x) (hN : N = Fintype.card B + 1) {φ : (B → ℂ) → CS χ} {w0 : B → ℂ}
    (hw0 : cx (q χ (c 0) p.1.1.1) (q χ (c 0) p.1.2.1) = w0) (hφ : ∀ᶠ w in 𝓝 w0, cx (q χ (c 0) (φ w).1.1.1) (q χ (c 0) (φ w).1.2.1) = w) :
    ∃ D' : (B → ℂ) →L[ℝ] (B → ℂ), HasFDerivAt (fun w => avg cs χ act (c 0) (c m) (φ w)) D' w0 ∧ Function.Injective D' := by
  obtain ⟨σ, S⟩ := H.chain cs χ hM hF
  have hh : 0 < χ.order := lt_of_lt_of_le two_pos (SGINST.two_le_order cs χ hM)
  have hj : ∀ k : Fin N, ∃ (Δ : B → ℂ) (f : B → ℝ), KW cs χ c m (k.val + 1) = KW cs χ c m k.val + vecMulVec Δ (fun i => (f i : ℂ)) := fun k => KW_jump cs χ hM S H.quarter.1 k.2
  choose Δ f hΔ using hj
  obtain ⟨D', d1, d2⟩ := avg_deriv cs χ hM hF H hw0 hφ hΔ
  refine ⟨D', d1, fun u v huv => ?_⟩
  obtain ⟨-, -, h3⟩ := chain_main cs χ hM S hN H.quarter.1 Δ f hΔ
  have ht : (fun k : Fin N => t (k.val + 1)) ∈ OS N := ⟨fun i j hij => H.toCells.mono cs χ (Nat.succ_le_succ hij) (by omega), fun k => ⟨by rw [← H.t_zero]; exact H.toCells.mono cs χ (Nat.zero_le _) (by omega),
    by rw [← H.t_last]; exact H.toCells.mono cs χ (by omega) le_rfl⟩⟩
  refine (h3 _ ht).2 ?_
  rw [d2, d2] at huv
  refine smul_right_injective _ ?_ huv
  have h1 : (1 : ℝ) - eps χ.order ^ 2 ≠ 0 := by exact_mod_cast eps_lt χ.order hh
  exact div_ne_zero two_ne_zero (mul_ne_zero Real.pi_ne_zero h1)

end
end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex MeasureTheory Filter Topology Set
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

/-! ### the value of the determinant at `t = 0` -/
section
variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}

theorem Dt_sum (h : ℕ) (Δ : Fin N → J → ℂ) (f : Fin N → J → ℝ) (t : Fin N → ℝ) (δ : J → ℂ) :
    Dt h Δ f t δ = ∑ k, (vecMulVec (Δ k) (fun i => (f k i : ℂ))).mulVec (Ev h δ (t k)) := by
  show ∑ k, E h (t k) (∑ i, (f k i : ℂ) * δ i) • Δ k = _
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : E h (t k) (∑ i, (f k i : ℂ) * δ i) = ∑ i, (f k i : ℂ) * Ev h δ (t k) i := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_smul, map_smul, real_smul]; rfl
  rw [e]
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem nsq_zeta (h : ℕ) : normSq (-(1 + (zeta h ^ 2)⁻¹)) = 4 * Real.cos (Real.pi / (h + 2)) ^ 2 := by
  have e : (zeta h ^ 2)⁻¹ = exp ((-(2 * (Real.pi / (h + 2))) : ℝ) * I) := by
    rw [zeta, ← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
  rw [normSq_neg, normSq_apply, add_re, add_im, e, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, one_im, Real.cos_neg, Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi / ((h : ℝ) + 2))
  linear_combination (4 * Real.cos (Real.pi / ((h : ℝ) + 2)) ^ 2) * this

theorem Dt_zero_det (h : ℕ) {Δ : Fin N → J → ℂ} {f : Fin N → J → ℝ} (hc : Kj 1 Δ f N = (-(zeta h ^ 2)⁻¹) • (1 : Matrix J J ℂ)) :
    LinearMap.det (Dt h Δ f 0) = (-(4 * Real.cos (Real.pi / (h + 2)) ^ 2 * eps h)) ^ Fintype.card J := by
  have h1 : ∑ k : Fin N, vecMulVec (Δ k) (fun i => (f k i : ℂ)) = (-(1 + (zeta h ^ 2)⁻¹)) • (1 : Matrix J J ℂ) := by
    unfold Kj at hc
    rw [Finset.sum_congr rfl (g := fun k : Fin N => vecMulVec (Δ k) (fun i => (f k i : ℂ))) fun k _ => if_pos k.2] at hc
    rw [eq_sub_of_add_eq' hc]; module
  have h2 : Dt h Δ f 0 = LinearMap.pi fun i => ((-(1 + (zeta h ^ 2)⁻¹)) • E h 0).comp (LinearMap.proj i) := by
    refine LinearMap.ext fun δ => ?_
    rw [Dt_sum]
    simp only [Pi.zero_apply]
    rw [← Matrix.sum_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [h2, LinearMap.det_pi, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [det_conj (-(1 + (zeta h ^ 2)⁻¹) * (((1 - eps h) / 2 : ℝ) : ℂ)) (-(1 + (zeta h ^ 2)⁻¹) * (((1 + eps h) / 2 : ℝ) : ℂ)) _ fun c => by
    rw [LinearMap.smul_apply, E_conj]; simp; ring]
  rw [normSq_mul, normSq_mul, nsq_zeta, normSq_ofReal, normSq_ofReal]; ring

theorem det_ge {h : ℕ} {Δ : Fin N → J → ℂ} {f : Fin N → J → ℝ} {t : Fin N → ℝ} (hg : 1 ≤ gfun h Δ f t) : |LinearMap.det (Dt h Δ f 0)| ≤ |LinearMap.det (Dt h Δ f t)| := by
  have h0 : LinearMap.det (Dt h Δ f 0) ≠ 0 := fun h => by unfold gfun at hg; rw [h, div_zero] at hg; linarith
  have h1 : |LinearMap.det (Dt h Δ f t)| = gfun h Δ f t * |LinearMap.det (Dt h Δ f 0)| := by
    rw [← abs_of_nonneg (zero_le_one.trans hg), ← abs_mul, gfun, div_mul_cancel₀ _ h0]
  rw [h1]
  exact le_mul_of_one_le_left (abs_nonneg _) hg

theorem kap_pos {h : ℕ} (hh : 0 < h) (n : ℕ) : 0 < kap h n := by
  have h1 : (1 : ℝ) - eps h ^ 2 ≠ 0 := by exact_mod_cast eps_lt h hh
  have h2 : 0 < eps h := by unfold eps; positivity
  have h3 : 0 < Real.cos (Real.pi / (h + 2)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨by have : 0 < Real.pi / ((h : ℝ) + 2) := by positivity
                                       linarith [Real.pi_pos], ?_⟩
    have : (0 : ℝ) < h := by exact_mod_cast hh
    exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have h4 : 2 / (Real.pi * (1 - eps h ^ 2)) ≠ 0 := div_ne_zero two_ne_zero (mul_ne_zero Real.pi_ne_zero h1)
  unfold kap; positivity

end

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {act : ℂ → CS χ → CS χ} {p : CS χ} {N m : ℕ} {t : ℕ → ℝ} {c : ℕ → B → B →₀ ℝ} {x : ℕ → B}

include hM in
/-- the determinant bound at a point with a half turn of `n + 1` single crossings -/
theorem avg_bound (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : HalfTurn cs χ act p N m t c x) (hN : N = Fintype.card B + 1) {φ : (B → ℂ) → CS χ} {w0 : B → ℂ}
    (hw0 : cx (q χ (c 0) p.1.1.1) (q χ (c 0) p.1.2.1) = w0) (hφ : ∀ᶠ w in 𝓝 w0, cx (q χ (c 0) (φ w).1.1.1) (q χ (c 0) (φ w).1.2.1) = w) :
    ∃ D' : (B → ℂ) →L[ℝ] (B → ℂ), HasFDerivAt (fun w => avg cs χ act (c 0) (c m) (φ w)) D' w0 ∧ kap χ.order (Fintype.card B) ≤ |D'.det| := by
  obtain ⟨σ, S⟩ := H.chain cs χ hM hF
  have hh : 0 < χ.order := lt_of_lt_of_le two_pos (SGINST.two_le_order cs χ hM)
  have hj : ∀ k : Fin N, ∃ (Δ : B → ℂ) (f : B → ℝ), KW cs χ c m (k.val + 1) = KW cs χ c m k.val + vecMulVec Δ (fun i => (f i : ℂ)) := fun k => KW_jump cs χ hM S H.quarter.1 k.2
  choose Δ f hΔ using hj
  obtain ⟨D', d1, d2⟩ := avg_deriv cs χ hM hF H hw0 hφ hΔ
  refine ⟨D', d1, ?_⟩
  obtain ⟨-, -, h3⟩ := chain_main cs χ hM S hN H.quarter.1 Δ f hΔ
  have ht : (fun k : Fin N => t (k.val + 1)) ∈ OS N := ⟨fun i j hij => H.toCells.mono cs χ (Nat.succ_le_succ hij) (by omega), fun k => ⟨by rw [← H.t_zero]; exact H.toCells.mono cs χ (Nat.zero_le _) (by omega),
    by rw [← H.t_last]; exact H.toCells.mono cs χ (by omega) le_rfl⟩⟩
  have h4 := det_ge (h3 _ ht).1
  obtain ⟨τ, h5, -, -, -⟩ := chain_system cs χ hM S H.quarter.1 Δ f hΔ
  rw [Dt_zero_det χ.order h5.close, abs_pow, abs_neg] at h4
  have h6 : (D' : (B → ℂ) →ₗ[ℝ] (B → ℂ)) = (2 / (Real.pi * (1 - eps χ.order ^ 2)) : ℝ) • Dt χ.order Δ f (fun k => t (k.val + 1)) := LinearMap.ext d2
  have h7 : D'.det = (2 / (Real.pi * (1 - eps χ.order ^ 2)) : ℝ) ^ (2 * Fintype.card B) * LinearMap.det (Dt χ.order Δ f (fun k => t (k.val + 1))) := by
    show LinearMap.det (D' : (B → ℂ) →ₗ[ℝ] (B → ℂ)) = _
    rw [h6, LinearMap.det_smul]
    congr 2
    rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]
  have h8 : 0 ≤ 4 * Real.cos (Real.pi / ((χ.order : ℝ) + 2)) ^ 2 * eps χ.order := by unfold eps; positivity
  rw [h7, abs_mul, abs_pow, pow_mul, sq_abs, kap, mul_pow]
  rw [abs_of_nonneg h8] at h4
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### another order of the lists -/

theorem lists_perm {c : B → B →₀ ℝ} (hc : Lists χ c) (π : Equiv.Perm B) : Lists χ fun i => c (π i) := by
  have : Finset.univ.image (fun i => c (π i)) = Finset.univ.image c := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨π i, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by rw [Equiv.apply_symm_apply, h]⟩⟩
  exact ⟨hc.1.comp π.injective, by rw [this]; exact hc.2⟩

theorem same_perm {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (φ : TT χ) (h1 : ∀ i, 0 < φ.1 (lab hc i)) (h2 : ∀ i, 0 < φ.1 (lab hd i)) : ∃ π : Equiv.Perm B, (fun i => d (π i)) = c := by
  have h3 := supp_full cs χ hd φ h2
  have h4 : ∀ i, ∃ j, d j = c i := fun i => h3.2 (lab hc i) (h1 i).ne'
  choose τ hτ using h4
  have hi : Function.Injective τ := fun i j e => hc.1 (by rw [← hτ i, ← hτ j, e])
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hi), funext hτ⟩

theorem HalfTurn.relabel (H : HalfTurn cs χ act p N m t c x) (π : Equiv.Perm B) : HalfTurn cs χ act p N m t (fun j i => c j (π i)) (fun k => π.symm (x k)) where
  lists j hj := lists_perm cs χ (H.lists j hj) π
  t_zero := H.t_zero
  t_last := H.t_last
  lt := H.lt
  cell j hj θ hθ h1 h2 b hb := H.cell j hj θ hθ h1 h2 b (by obtain ⟨i, hi⟩ := hb; exact ⟨π i, hi⟩)
  quarter := H.quarter
  flip k hk i hi := H.flip k hk (π i) fun h => hi (by rw [← h, Equiv.symm_apply_apply])

include hM in
theorem col_perm {d : B → B →₀ ℝ} (hd : Lists χ d) (π : Equiv.Perm B) (y : B →₀ ℝ) (i : B) : col cs χ (fun i => d (π i)) y i = col cs χ d y (π i) := by
  refine (congrFun (col_unique cs χ hM (lists_perm cs χ hd π) (g := fun i => col cs χ d y (π i)) ?_) i).symm
  conv_lhs => rw [col_spec cs χ hM hd y]
  exact (Equiv.sum_comp π fun i => col cs χ d y i • F79.winLift χ (levIdx χ y + 1) (d i)).symm

theorem QQ_perm {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) (π : Equiv.Perm B) (hd' : Lists χ fun i => d (π i)) : QQ cs χ hM ha hd' = QQ cs χ hM ha hd := by
  have key : Psi cs χ hM hd' (Fr cs χ a fun i => d (π i)) (Gm cs χ a fun i => d (π i))⁻¹ = Psi cs χ hM hd (Fr cs χ a d) (Gm cs χ a d)⁻¹ := by
    funext v
    let ψ := (hq cs χ hM hd).symm ((Gm cs χ a d)⁻¹.mulVec v)
    have h1 : q χ d ψ.1 = (Gm cs χ a d)⁻¹.mulVec v := (hq cs χ hM hd).apply_symm_apply _
    have h2 : (Gm cs χ a d).mulVec (q χ d ψ.1) = v := by rw [h1, Matrix.mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Gm_ne cs χ hM ha hd)), Matrix.one_mulVec]
    have h3 : ∀ i, q χ (fun i => d (π i)) ψ.1 i = q χ d ψ.1 (π i) := fun i => by
      show ∑ b : Lbl cs, col cs χ (fun i => d (π i)) b.1 i * ψ.1 b = ∑ b : Lbl cs, col cs χ d b.1 (π i) * ψ.1 b
      exact Finset.sum_congr rfl fun b _ => by rw [col_perm cs χ hM hd]
    have h4 : (Gm cs χ a fun i => d (π i)).mulVec (q χ (fun i => d (π i)) ψ.1) = v := by
      rw [← h2]; funext i
      simp only [Matrix.mulVec, dotProduct, h3]
      exact Equiv.sum_comp π fun j => Gm cs χ a d i j * q χ d ψ.1 j
    have h5 : q χ (fun i => d (π i)) ψ.1 = (Gm cs χ a fun i => d (π i))⁻¹.mulVec v := by
      rw [← h4, Matrix.mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Gm_ne cs χ hM ha hd')), Matrix.one_mulVec]
    have h6 : (hq cs χ hM hd').symm ((Gm cs χ a fun i => d (π i))⁻¹.mulVec v) = ψ := hq_eq cs χ hM hd' ψ _ h5
    rw [Psi, h6]
    show _ = (Fr cs χ a d).mulVec (Phi cs χ d ψ.1)
    have h7 : ∀ i, Phi cs χ (fun i => d (π i)) ψ.1 i = Phi cs χ d ψ.1 (π i) := fun i => by
      unfold Phi; exact Finset.sum_congr rfl fun b _ => by rw [col_perm cs χ hM hd]
    funext i
    simp only [Matrix.mulVec, dotProduct, h7]
    exact Equiv.sum_comp π fun j => Fr cs χ a d i j * Phi cs χ d ψ.1 j
  unfold QQ; rw [key]

include hM in
/-- the bound at a point near the limit point, in the frame of the limit point -/
theorem near_bound (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) (hy : ∀ i, 0 < p.1.2.1 (lab ha i)) (hx : ∀ i, 0 < p.1.1.1 (lab hd i))
    (H : HalfTurn cs χ act p N m t c x) (hN : N = Fintype.card B + 1) {φ : (B → ℂ) → CS χ} {w0 : B → ℂ}
    (hw0 : cx (q χ a p.1.1.1) (q χ a p.1.2.1) = w0) (hφ : ∀ᶠ w in 𝓝 w0, cx (q χ a (φ w).1.1.1) (q χ a (φ w).1.2.1) = w) :
    kap χ.order (Fintype.card B) ≤ |(((2 / Real.pi : ℝ) : ℂ) • DD χ.order (QQ cs χ hM ha hd) w0).det| := by
  obtain ⟨π, hπ⟩ := same_perm cs χ ha (H.lists 0 (Nat.zero_le _)) p.1.2 hy (H.pos cs χ hM hF).1
  have H' := H.relabel cs χ π
  subst hπ
  obtain ⟨π', hπ'⟩ := same_perm cs χ hd (H'.lists m H'.quarter.1) p.1.1 hx (H'.pos cs χ hM hF).2
  subst hπ'
  obtain ⟨D', d1, d2⟩ := avg_bound cs χ hM hF H' hN hw0 hφ
  have d3 := avg_has cs χ hM hF H'.toCells hw0 hφ
  rw [d1.unique d3] at d2
  rw [QQ_perm cs χ hM ha (H'.lists m H'.quarter.1) π' hd]
  exact d2

theorem coord_cont (a : B → B →₀ ℝ) : Continuous fun z : CS χ => cx (q χ a z.1.1.1) (q χ a z.1.2.1) := by
  have h1 : ∀ i, Continuous fun φ : TT χ => q χ a φ.1 i := fun i => continuous_finsetSum _ fun b _ => continuous_const.mul (cont_at cs χ b)
  refine continuous_pi fun i => ?_
  exact (Complex.continuous_ofReal.comp ((h1 i).comp (continuous_fst.comp continuous_subtype_val))).add ((Complex.continuous_ofReal.comp ((h1 i).comp (continuous_snd.comp continuous_subtype_val))).mul continuous_const)

include hM in
/-- at a limit of points with `n + 1` single crossings the averaged map is differentiable, with the same bound, and its derivative is injective. -/
theorem avg_limit (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : Cells cs χ act p N m t c)
    (hcl : p ∈ closure {p' : CS χ | ∃ (N' m' : ℕ) (t' : ℕ → ℝ) (c' : ℕ → B → B →₀ ℝ) (x' : ℕ → B), HalfTurn cs χ act p' N' m' t' c' x' ∧ N' = Fintype.card B + 1})
    {φ : (B → ℂ) → CS χ} {w0 : B → ℂ} (hw0 : cx (q χ (c 0) p.1.1.1) (q χ (c 0) p.1.2.1) = w0)
    (hφ : ∀ᶠ w in 𝓝 w0, cx (q χ (c 0) (φ w).1.1.1) (q χ (c 0) (φ w).1.2.1) = w) :
    ∃ D' : (B → ℂ) →L[ℝ] (B → ℂ), HasFDerivAt (fun w => avg cs χ act (c 0) (c m) (φ w)) D' w0 ∧ kap χ.order (Fintype.card B) ≤ |D'.det| ∧ Function.Injective D' := by
  have hA := H.lists 0 (Nat.zero_le _)
  have hD := H.lists m H.quarter.1
  have hh : 0 < χ.order := lt_of_lt_of_le two_pos (SGINST.two_le_order cs χ hM)
  obtain ⟨p1, p2⟩ := H.pos cs χ hM hF
  obtain ⟨C, hC, l1, l2⟩ := QQ_lip cs χ hM hA hD
  have hc := DD_cont (Psi_cont cs χ hM hA 1 1) (Psi_cont cs χ hM hD (Fr cs χ (c 0) (c m)) (Gm cs χ (c 0) (c m))⁻¹) χ.order hC l1 l2 w0
    (ae_cells H.t_zero H.t_last fun j hj θ hθ hne => ⟨_, H.loc cs χ hM hF hw0 j hj θ hθ hne⟩)
  have hc' : ContinuousAt (fun w => |(((2 / Real.pi : ℝ) : ℂ) • DD χ.order (QQ cs χ hM hA hD) w).det|) w0 :=
    (continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt.comp (hc.const_smul ((2 / Real.pi : ℝ) : ℂ))
  have hW : Tendsto (fun z : CS χ => cx (q χ (c 0) z.1.1.1) (q χ (c 0) z.1.2.1)) (𝓝 p) (𝓝 w0) := by rw [← hw0]; exact (coord_cont cs χ (c 0)).continuousAt
  have e1 : ∀ᶠ z : CS χ in 𝓝 p, ∀ i, 0 < z.1.2.1 (lab hA i) := eventually_all.2 fun i =>
    (((cont_at cs χ (lab hA i)).comp (continuous_snd.comp continuous_subtype_val)).continuousAt (x := p)).eventually (lt_mem_nhds (p1 i))
  have e2 : ∀ᶠ z : CS χ in 𝓝 p, ∀ i, 0 < z.1.1.1 (lab hD i) := eventually_all.2 fun i =>
    (((cont_at cs χ (lab hD i)).comp (continuous_fst.comp continuous_subtype_val)).continuousAt (x := p)).eventually (lt_mem_nhds (p2 i))
  have e3 := hW.eventually (eventually_eventually_nhds.2 hφ)
  have h1 : ∃ᶠ z : CS χ in 𝓝 p, kap χ.order (Fintype.card B) ≤ |(((2 / Real.pi : ℝ) : ℂ) • DD χ.order (QQ cs χ hM hA hD) (cx (q χ (c 0) z.1.1.1) (q χ (c 0) z.1.2.1))).det| := by
    refine ((mem_closure_iff_frequently.1 hcl).and_eventually (e1.and (e2.and e3))).mono fun z hz => ?_
    obtain ⟨⟨N', m', t', c', x', H', hN'⟩, g1, g2, g3⟩ := hz
    exact near_bound cs χ hM hF hA hD g1 g2 H' hN' rfl g3
  have h2 : kap χ.order (Fintype.card B) ≤ |(((2 / Real.pi : ℝ) : ℂ) • DD χ.order (QQ cs χ hM hA hD) w0).det| :=
    isClosed_Ici.mem_of_frequently_of_tendsto h1 (hc'.tendsto.comp hW)
  refine ⟨_, avg_has cs χ hM hF H hw0 hφ, h2, fun u v huv => ?_⟩
  refine inj_of_det (k := ℝ) (fun h => ?_) huv
  have h3 := kap_pos hh (Fintype.card B)
  have h4 : (((2 / Real.pi : ℝ) : ℂ) • DD χ.order (QQ cs χ hM hA hD) w0).det = 0 := h
  rw [h4, abs_zero] at h2
  linarith

include hM in
/-- the local inverse of the chart exists -/
theorem chart_inv {a : B → B →₀ ℝ} (ha : Lists χ a) (hy : ∀ i, 0 < p.1.2.1 (lab ha i)) :
    ∃ φ : (B → ℂ) → CS χ, ∀ᶠ w in 𝓝 (cx (q χ a p.1.1.1) (q χ a p.1.2.1)), cx (q χ a (φ w).1.1.1) (q χ a (φ w).1.2.1) = w := by
  classical
  let z : (B → ℂ) → TT χ × TT χ := fun w => ((hq cs χ hM ha).symm fun i => (w i).re, (hq cs χ hM ha).symm fun i => (w i).im)
  have h1 : ∀ w, q χ a (z w).1.1 = fun i => (w i).re := fun w => (hq cs χ hM ha).apply_symm_apply _
  have h2 : ∀ w, q χ a (z w).2.1 = fun i => (w i).im := fun w => (hq cs χ hM ha).apply_symm_apply _
  refine ⟨fun w => if h : z w ∈ CS χ then ⟨z w, h⟩ else p, ?_⟩
  have h3 : ∀ i, 0 < (cx (q χ a p.1.1.1) (q χ a p.1.2.1) i).im := fun i => by
    have : (cx (q χ a p.1.1.1) (q χ a p.1.2.1) i).im = q χ a p.1.2.1 i := by simp [cx]
    rw [this, q_own cs χ hM ha (supp_full cs χ ha _ hy)]; exact hy i
  have h4 : ∀ᶠ w : B → ℂ in 𝓝 (cx (q χ a p.1.1.1) (q χ a p.1.2.1)), ∀ i, 0 < (w i).im := eventually_all.2 fun i =>
    ((Complex.continuous_im.comp (continuous_apply i)).continuousAt).eventually (lt_mem_nhds (h3 i))
  filter_upwards [h4] with w hw
  have h5 : z w ∈ CS χ := ⟨a, ha, fun i => (mem_Hhalf _ _).2 (Or.inl (by rw [h2]; exact hw i))⟩
  rw [dif_pos h5]
  show cx (q χ a (z w).1.1) (q χ a (z w).2.1) = w
  rw [h1, h2]; funext i; exact re_add_im (w i)

end
end CLINJFRAME1

namespace CLINJFRAME1
open Matrix Complex MeasureTheory Filter Topology Set
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

theorem E_pi (h : ℕ) (z : ℂ) : E h Real.pi z = -(zeta h ^ 2) * E h 0 z := by
  have := congrFun (Ev_pi (B := Fin 1) h fun _ => z) 0
  exact this

/-- the order of the angles is needed -/
theorem order_needed : ∃ (Δ : Fin 2 → Fin 1 → ℂ) (f : Fin 2 → Fin 1 → ℝ) (τ : Fin 2 → ℤ), IsHalfTurn 4 1 Δ f τ ∧ (∀ k, τ k ≤ (4 : ℕ)) ∧ ∑ k, τ k = (Fintype.card (Fin 1) * (4 : ℕ) : ℤ) ∧
    ∃ t : Fin 2 → ℝ, (∀ k, 0 ≤ t k ∧ t k ≤ Real.pi) ∧ Dt 4 Δ f t = 0 := by
  have hz := zeta_ne 4
  have h6 : zeta 4 ^ 6 = -1 := by have := zeta_L 4; norm_num at this; exact_mod_cast this
  have h4 : -(zeta 4 ^ 2)⁻¹ = zeta 4 ^ 4 := by field_simp; linear_combination -h6
  refine ⟨![fun _ => zeta 4 ^ 2 - 1, fun _ => zeta 4 ^ 4 - zeta 4 ^ 2], fun _ _ => 1, fun _ => 2, ⟨by simp, ?_, ?_⟩, fun k => by norm_num, by simp, ![Real.pi, 0], ?_, ?_⟩
  · rw [h4]; ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simp [Kj, Fin.sum_univ_two, vecMulVec_apply]
  · intro k
    fin_cases k
    · simp [Kj, Fin.sum_univ_two, vecMulVec_apply]
    · simp [Kj, Fin.sum_univ_two, vecMulVec_apply]; rw [← pow_add]
  · intro k; fin_cases k <;> simp [Real.pi_pos.le]
  · refine LinearMap.ext fun δ => funext fun i => ?_
    show (∑ k, E 4 ((![Real.pi, 0] : Fin 2 → ℝ) k) (∑ i, ((1 : ℝ) : ℂ) * δ i) • (![fun _ => zeta 4 ^ 2 - 1, fun _ => zeta 4 ^ 4 - zeta 4 ^ 2] : Fin 2 → Fin 1 → ℂ) k) i = 0
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, E_pi]
    ring

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {act : ℂ → CS χ → CS χ} {p : CS χ} {N m : ℕ} {t : ℕ → ℝ} {c : ℕ → B → B →₀ ℝ} {x : ℕ → B}

include hM in
/-- between two crossing times the first part is `K_j Im(e^(iθ) coord z)` for all points `z` near `p` -/
theorem Cells.first (hF : IsFlow (Ut χ) (wm χ) (CS χ) act) (H : Cells cs χ act p N m t c) {j : ℕ} (hj : j ≤ N) {θ : ℝ} (hθ : θ ∈ Ioo (t j) (t (j + 1))) (hne : θ ≠ Real.pi / 2) :
    ∀ᶠ z in 𝓝 p, Yc cs χ act (c 0) (c m) z θ = (KW cs χ c m j).mulVec fun i => (((exp ((θ : ℂ) * I) * coord cs χ (c 0) z i).im : ℝ) : ℂ) := by
  have hA := H.lists 0 (Nat.zero_le _)
  have hD := H.lists m H.quarter.1
  obtain ⟨w1, w2⟩ := pos_w cs χ hM hA hD rfl (H.pos cs χ hM hF).1 (H.pos cs χ hM hF).2
  have hc := (coord_cont cs χ (c 0)).continuousAt (x := p)
  have e1 := hc.eventually (pos_ev cs χ (c 0) (c m) w1 w2)
  have e2 := ((imL (B := B) θ).continuous.continuousAt.comp hc).eventually (H.loc cs χ hM hF rfl j hj θ hθ hne)
  have hθ' : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by rw [← H.t_zero]; exact (H.mono cs χ (Nat.zero_le j) (by omega)).trans hθ.1.le, by rw [← H.t_last]; exact hθ.2.le.trans (H.mono cs χ (by omega) le_rfl)⟩
  filter_upwards [e1, e2] with z g1 g2
  rw [Yc_eq cs χ hM hF hA hD rfl g1.1 g1.2 hθ']
  refine g2.trans ?_
  rw [ML_apply]
  congr 1; funext i
  rw [Function.comp_apply, imL_exp]; rfl

end

theorem unitProof_CLINJFRAME1 : UNIT_CLINJFRAME1 := by
  refine ⟨fun h N J _ _ K0 Δ f τ hh hN S h1 h2 => main hh S hN h1 h2, order_needed, fun B W _ _ M _ _ cs hM χ => ⟨fun N m c x σ S hm => ?_, fun act hF p N m t c H => ?_⟩⟩
  · refine ⟨KW_zero cs χ hM S m, KW_last cs χ hM S hm, fun k hk => KW_jump cs χ hM S hm hk, fun Δ f hΔ => ⟨chain_system cs χ hM S hm Δ f hΔ, fun hN => chain_main cs χ hM S hN hm Δ f hΔ⟩⟩
  · refine ⟨chart_inv cs χ hM (H.lists 0 (Nat.zero_le _)) (H.pos cs χ hM hF).1, fun j hj θ hθ hne => H.first cs χ hM hF hj hθ hne, fun φ hφ => ?_⟩
    have hd := avg_has cs χ hM hF H rfl hφ
    refine ⟨_, hd, fun x HT => ⟨HT.chain cs χ hM hF, fun Δ f hΔ => ?_, fun hN => ?_⟩, fun hcl => ?_⟩
    · obtain ⟨D1, d1, d2⟩ := avg_deriv cs χ hM hF HT rfl hφ hΔ
      rw [hd.unique d1]; exact d2
    · obtain ⟨D1, d1, d2⟩ := avg_bound cs χ hM hF HT hN rfl hφ
      obtain ⟨D2, d3, d4⟩ := avg_main cs χ hM hF HT hN rfl hφ
      refine ⟨?_, ?_⟩
      · rw [hd.unique d1]; exact d2
      · rw [hd.unique d3]; exact d4
    · obtain ⟨D1, d1, d2, d3⟩ := avg_limit cs χ hM hF H hcl rfl hφ
      rw [hd.unique d1]; exact ⟨d2, d3⟩

end CLINJFRAME1
