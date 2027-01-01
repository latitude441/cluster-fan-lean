/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrho
public import Library.Steps.Fanperron

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FANROWCERT

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- The ray `v(x, k) = ζ^(t_x + k) l_x` of the place `x` and the phase `k`, `ζ = exp(π i/(h+2))`; `V ⊕ iV` is the space of the pairs. -/
noncomputable def ray (ω : B → B →₀ ℝ) (x : ℕ × B) (k : ℤ) : (B →₀ ℝ) × (B →₀ ℝ) := zL χ ((x.1 : ℤ) + k) (lv cs χ ω x)

open Classical in
/-- The carrier `X(t, i)` of the node `i` at the time `t` with its coefficients `b` (it exists and is unique for `t ≥ h`, `(t - 1, i)` a place). -/
noncomputable def car (ω : B → B →₀ ℝ) (t : ℕ) (i : B) : Finset (ℕ × B) × (ℕ × B → ℝ) :=
  if H : ∃ q : Finset (ℕ × B) × (ℕ × B → ℝ), CarrierAt cs χ ω t i q.1 q.2 then H.choose else (∅, 0)

/-- The number `p_ij` from the carrier `X`, `b` of the node `i` at the time `t`: -/
noncomputable def pp (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ℝ :=
  if i ≠ j ∧ M i j ≠ 2 then
      Real.cos (ang χ) * -(2 * ⟪simpleRoot i, simpleRoot j⟫) - Real.sin (ang χ) * ∑ x ∈ X, b x * Real.cot (ta χ t x) * ⟪rt cs χ (t, j), lv cs χ ω x⟫
    else 0

/-- The number `r_x = sin θ b_x / sin(τ_x θ)` of a place `x` of a carrier at the time `t`. -/
noncomputable def rr {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℕ) (b : ℕ × B → ℝ) (x : ℕ × B) : ℝ := Real.sin (ang χ) * b x / Real.sin (ta χ t x)

/-- `P` is the matrix of the numbers `p_ij`: at each time `t ≥ h` such that `(t - 1, i)` is a place, `P i j` is the number `p_ij` of the carrier of `i`. -/
def IsRowMatrix (ω : B → B →₀ ℝ) (P : Matrix B B ℝ) : Prop :=
  ∀ (i : B) (t : ℕ), χ.order ≤ t → bit χ i ≠ t % 2 → ∀ j, P i j = pp cs χ ω t (car cs χ ω t i).1 (car cs χ ω t i).2 i j

/-- `ρ = (t, i, k)` is the index of a row `R_k(t, i)`: `t ≥ h` and `(t - 1, i)` is a place. -/
def IsRow {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ρ : ℕ × B × ℤ) : Prop := χ.order ≤ ρ.1 ∧ bit χ ρ.2.1 ≠ ρ.1 % 2

/-- The row `R_k(t, i)` as a formal sum of rays (an element of the free module on the vectors of `V ⊕ iV`): the left side minus the right side,
`[v((t-1,i),k)] + [v((t+1,i),k)] - ∑_j p_ij [v((t,j),k)] - ∑_(x in X(t,i)) r_x [v(x,k-1)]`. -/
noncomputable def rowF (ω : B → B →₀ ℝ) (ρ : ℕ × B × ℤ) : ((B →₀ ℝ) × (B →₀ ℝ)) →₀ ℝ :=
  Finsupp.single (ray cs χ ω (ρ.1 - 1, ρ.2.1) ρ.2.2) 1 + Finsupp.single (ray cs χ ω (ρ.1 + 1, ρ.2.1) ρ.2.2) 1
    - ∑ j, pp cs χ ω ρ.1 (car cs χ ω ρ.1 ρ.2.1).1 (car cs χ ω ρ.1 ρ.2.1).2 ρ.2.1 j • Finsupp.single (ray cs χ ω (ρ.1, j) ρ.2.2) 1
    - ∑ x ∈ (car cs χ ω ρ.1 ρ.2.1).1, rr χ ρ.1 (car cs χ ω ρ.1 ρ.2.1).2 x • Finsupp.single (ray cs χ ω x (ρ.2.2 - 1)) 1

/-- **A certificate for the pair `(a, b)` made of rows with phases in `K`**: a finite set `S` of rows with weights `c ≥ 0`, not all `0`, such that in the formal sum of rays
`∑ c_ρ R_ρ` each ray other than `a` and `b` has a coefficient `≤ 0`. -/
def Cert (ω : B → B →₀ ℝ) (K : Set ℤ) (a b : (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  ∃ (S : Finset (ℕ × B × ℤ)) (c : ℕ × B × ℤ → ℝ), (∀ ρ ∈ S, IsRow χ ρ ∧ ρ.2.2 ∈ K) ∧ (∀ ρ ∈ S, 0 ≤ c ρ) ∧ (∃ ρ ∈ S, 0 < c ρ) ∧
    ∀ w, w ≠ a → w ≠ b → (∑ ρ ∈ S, c ρ • rowF cs χ ω ρ) w ≤ 0

/-- The heights: `h_i > 0`, `h_(i*) = h_i` (`i*` is the node with `ω_(i*)` in the orbit of `-ω_i`), and `N h < 2 h` in each coordinate. -/
def IsHeight (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) (h : B → ℝ) : Prop :=
  (∀ i, 0 < h i) ∧ (∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → h i' = h i) ∧ ∀ i, (N *ᵥ h) i < 2 * h i

/-- `L` is in `Q_h`: the real linear function `L` is at most `h_i` on each ray `ζ^n g ω_i` of the fan. -/
def Below (ω : B → B →₀ ℝ) (h : B → ℝ) (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) : Prop := ∀ (n : ℤ) (g : W) (i : B), L (zL χ n (ϱ g (ω i))) ≤ h i

/-- `a` is a ray `ζ^n g ω_i` of the node `i`. -/
def RayOf (ω : B → B →₀ ℝ) (a : (B →₀ ℝ) × (B →₀ ℝ)) (i : B) : Prop := ∃ (n : ℤ) (g : W), a = zL χ n (ϱ g (ω i))

/-- **The pair of rays `(a, b)` is excluded**: for no heights `h > 0`, `h = h*`, `N h < 2 h` and no `L` in `Q_h` the two rays are both tight. -/
def Excluded (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) (a b : (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  ∀ h, IsHeight cs ω N h → ∀ L, Below cs χ ω h L → ∀ i j, RayOf cs χ ω a i → RayOf cs χ ω b j → ¬ (L a = h i ∧ L b = h j)

/-- places `x = (t, i)`, `b = (t + δ, j)` with `3 ≤ δ ≤ L - 3 = h - 1` and `⟨d_x, l_b⟩ ≠ 0`. -/
def O1Pair (ω : B → B →₀ ℝ) (x b : ℕ × B) (δ : ℕ) : Prop :=
  bit χ x.2 = x.1 % 2 ∧ bit χ b.2 = b.1 % 2 ∧ b.1 = x.1 + δ ∧ 3 ≤ δ ∧ δ + 1 ≤ χ.order ∧ ⟪rt cs χ x, lv cs χ ω b⟫ ≠ 0

def O1 (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) : Prop := ∀ x b δ, O1Pair cs χ ω x b δ → Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0)

/-- The sentence MS for `W`: No heights occur in it. -/
def MS (ω : B → B →₀ ℝ) : Prop := ∀ x b δ, O1Pair cs χ ω x b δ → Cert cs χ ω {0, 1} (ray cs χ ω x 0) (ray cs χ ω b 0)

end Defs

def UNIT_FANROWCERT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →
      -- (0) up to the factor `2` the rays of the doubled cluster fan are the vectors `ζ^n g ω_i`; each `v(x, k)` is one of them; `v((q, j), k)` has the period `2 h L` in `q`
      ((∀ k, IsDecoration cs χ k → (∀ v, {v} ∈ Xi cs χ ω k → ∃ i, RayOf cs χ ω ((2 : ℝ) • xiRay χ k v) i) ∧
          ∀ a i, RayOf cs χ ω a i → ∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = a) ∧
        (∀ x k, RayOf cs χ ω (ray cs χ ω x k) x.2) ∧
        ∀ q j k, ray cs χ ω (q + 2 * χ.order * (χ.order + 2), j) k = ray cs χ ω (q, j) k) ∧
      -- (1) the numbers `p_ij` and `r_x` of the rows
      ∃ P : Matrix B B ℝ, IsRowMatrix cs χ ω P ∧ (∀ P', IsRowMatrix cs χ ω P' → P' = P) ∧
        (∀ i j, 0 ≤ P i j ∧ (0 < P i j ↔ i ≠ j ∧ M i j ≠ 2)) ∧
        (∀ (t : ℕ) (i : B), IsRow χ (t, i, 0) → CarrierAt cs χ ω t i (car cs χ ω t i).1 (car cs χ ω t i).2 ∧
          (∀ x ∈ (car cs χ ω t i).1, t + 1 ≤ x.1 + χ.order ∧ x.1 + 1 ≤ t ∧ 0 < rr χ t (car cs χ ω t i).2 x) ∧
          ∀ j, N i j = P i j + ∑ x ∈ (car cs χ ω t i).1 with x.2 = j, rr χ t (car cs χ ω t i).2 x) ∧
        -- (2) Lemma 2, the rows on the differences `u(z, k) = H_(node z) - L(v(z, k))`
        (∀ (H : B → ℝ) (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) (t : ℕ) (i : B) (k : ℤ), IsRow χ (t, i, k) →
          (H i - L (ray cs χ ω (t - 1, i) k)) + (H i - L (ray cs χ ω (t + 1, i) k)) =
            (2 * H i - (N *ᵥ H) i) + ∑ j, P i j * (H j - L (ray cs χ ω (t, j) k)) +
              ∑ x ∈ (car cs χ ω t i).1, rr χ t (car cs χ ω t i).2 x * (H x.2 - L (ray cs χ ω x (k - 1)))) ∧
        -- (3) Lemma 3, the certificate principle
        (∀ (K : Set ℤ) a b, Cert cs χ ω K a b → Excluded cs χ ω N a b) ∧
        -- (4) rows of the phases `0` and `1` are enough; if the spectral radius of `N` is at least `2`, each pair has a certificate
        (∀ (K : Set ℤ) a b, Cert cs χ ω K a b → Cert cs χ ω {0, 1} a b) ∧
        (2 ≤ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) → ∀ a b, Cert cs χ ω {0, 1} a b) ∧
        -- (5) Proposition 4: chains of phase `0`
        (∀ (x b : ℕ × B) (f : (ℕ × B) →₀ ℝ), (∀ z, 0 ≤ f z) → f ≠ 0 → (∀ z, f z ≠ 0 → bit χ z.2 = z.1 % 2 ∧ χ.order ≤ z.1) →
          (∀ (q : ℕ) (m : B), bit χ m = q % 2 → (q + 2, m) ≠ x → (q + 2, m) ≠ b → f (q + 2, m) + f (q, m) ≤ ∑ j, P j m * f (q + 1, j)) →
          Cert cs χ ω {0} (ray cs χ ω x 0) (ray cs χ ω b 0)) ∧
        -- Corollary 5: at the angle `3` the two rows `R_0(t+1, i)`, `R_0(t+2, j)` with the weights `1`, `p_ij` are a certificate if `p_ij p_ji ≥ 1`
        (∀ (t : ℕ) (i j : B), bit χ i = t % 2 → bit χ j = (t + 1) % 2 → 1 ≤ P i j * P j i →
          Cert cs χ ω {0} (ray cs χ ω (t, i) 0) (ray cs χ ω (t + 3, j) 0) ∧
          (χ.order ≤ t + 1 → ∀ w, w ≠ ray cs χ ω (t, i) 0 → w ≠ ray cs χ ω (t + 3, j) 0 →
            (rowF cs χ ω (t + 1, i, 0) + P i j • rowF cs χ ω (t + 2, j, 0)) w ≤ 0)) ∧
        -- Corollary 6: an edge with `Γ_ij ≥ √2` such that all carrier places of `i` and of `j` have `τ_x = L/2`
        (∀ i j : B, i ≠ j → Real.sqrt 2 ≤ FANPERRON.Gam M i j →
          (∀ l, l = i ∨ l = j → ∀ t, IsRow χ (t, l, 0) → ∀ x ∈ (car cs χ ω t l).1, 2 * (t + 1) = 2 * x.1 + (χ.order + 2)) →
          1 ≤ P i j * P j i ∧ ∀ t : ℕ, bit χ i = t % 2 → bit χ j = (t + 1) % 2 → Excluded cs χ ω N (ray cs χ ω (t, i) 0) (ray cs χ ω (t + 3, j) 0)) ∧

        (∀ (t n : ℕ) (i j : B), bit χ i = t % 2 → bit χ j = (t + n + 1) % 2 →
          F16.CoxeterMatrix.geometricForm M (rt cs χ (t, i)) (lv cs χ ω (t + n + 1, j)) = -(Polynomial.aeval (FANPERRON.Gam M) (Polynomial.Chebyshev.S ℝ ((n : ℤ) - 1))) j i) ∧
        (∀ (t : ℕ) (i j : B), 4 ≤ χ.order → bit χ i = t % 2 → bit χ j = (t + 1) % 2 → (O1Pair cs χ ω (t, i) (t + 3, j) 3 ↔ i ≠ j ∧ M i j ≠ 2)) ∧

        (MS cs χ ω → O1 cs χ ω N)

end FANROWCERT

namespace FANROWCERT

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-! ## Rays -/

section Rays
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-- the linear map `z ↦ ζ^m z` -/
noncomputable def zM (χ : Bicolouring cs) (m : ℤ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) where
  toFun z := zpw χ m z
  map_add' z z' := zpw_lin cs χ m z z'
  map_smul' r z := by rw [RingHom.id_apply, ← zpw_smul]

theorem zM_zL (m n : ℤ) (v : B →₀ ℝ) : zM χ m (zL χ n v) = zL χ (m + n) v := (zpw_add cs χ m n (v, 0)).symm

theorem zL_add_L (n : ℤ) (v : B →₀ ℝ) : zL χ (n + ((χ.order : ℤ) + 2)) v = zL χ n (-v) := by
  rw [zL_apply, zL_apply]
  have h : ((n + ((χ.order : ℤ) + 2) : ℤ) : ℝ) * ang χ = n * ang χ + Real.pi := by
    rw [← ang_mul χ]; push_cast; ring
  rw [h, Real.cos_add_pi, Real.sin_add_pi]
  simp

theorem zL_add_2L (n : ℤ) (v : B →₀ ℝ) : zL χ (n + 2 * ((χ.order : ℤ) + 2)) v = zL χ n v := by
  rw [show n + 2 * ((χ.order : ℤ) + 2) = n + ((χ.order : ℤ) + 2) + ((χ.order : ℤ) + 2) by ring, zL_add_L, zL_add_L, neg_neg]

theorem lv_per (q : ℕ) (j : B) : lv cs χ ω (q + 2 * χ.order, j) = lv cs χ ω (q, j) := by
  unfold lv; rw [show q + 2 * χ.order = 2 * χ.order + q by ring, gam_pow]

/-- the phase has the period `2 L` -/
theorem ray_phase (x : ℕ × B) (k : ℤ) : ray cs χ ω x (k + 2 * ((χ.order : ℤ) + 2)) = ray cs χ ω x k := by
  unfold ray; rw [← add_assoc, zL_add_2L]

/-- a full turn of the times is a change of the phase -/
theorem ray_turn (q : ℕ) (j : B) (k : ℤ) : ray cs χ ω (q + 2 * χ.order, j) k = ray cs χ ω (q, j) (k + 2 * χ.order) := by
  unfold ray; rw [lv_per]; congr 1; push_cast; ring_nf

/-- the times have the period `2 h L` -/
theorem ray_time (m q : ℕ) (j : B) (k : ℤ) : ray cs χ ω (q + m * (2 * χ.order * (χ.order + 2)), j) k = ray cs χ ω (q, j) k := by
  have h1 : ∀ a : ℕ, ∀ k : ℤ, ray cs χ ω (q + 2 * χ.order * a, j) k = ray cs χ ω (q, j) (k + 2 * χ.order * a) := by
    intro a
    induction a with
    | zero => intro k; simp
    | succ a ih => intro k; rw [show q + 2 * χ.order * (a + 1) = q + 2 * χ.order * a + 2 * χ.order by ring, ray_turn, ih]; congr 1; push_cast; ring
  have h2 : ∀ a : ℕ, ∀ k : ℤ, ray cs χ ω (q, j) (k + 2 * ((χ.order : ℤ) + 2) * a) = ray cs χ ω (q, j) k := by
    intro a
    induction a with
    | zero => intro k; simp
    | succ a ih => intro k; rw [show k + 2 * ((χ.order : ℤ) + 2) * ((a + 1 : ℕ) : ℤ) = k + 2 * ((χ.order : ℤ) + 2) * a + 2 * ((χ.order : ℤ) + 2) by push_cast; ring, ray_phase, ih]
  rw [show q + m * (2 * χ.order * (χ.order + 2)) = q + 2 * χ.order * (m * (χ.order + 2)) by ring, h1,
    show k + 2 * (χ.order : ℤ) * ((m * (χ.order + 2) : ℕ) : ℤ) = k + 2 * ((χ.order : ℤ) + 2) * ((m * χ.order : ℕ) : ℤ) by push_cast; ring, h2]

include hω in
theorem wt_ne (i : B) : ω i ≠ 0 := fun h => by
  have h1 := hω i i
  rw [h] at h1; simp at h1

theorem rho_ne {g : W} {v : B →₀ ℝ} (h : v ≠ 0) : ϱ g v ≠ 0 := fun h' => h (F16.Glue.geometricRepresentation_apply_injective cs g (by rw [h', map_zero]))

/-- two equal rays of real vectors come from equal or opposite vectors -/
theorem zL_eq {n n' : ℤ} {y y' : B →₀ ℝ} (hy : y ≠ 0) (h : zL χ n y = zL χ n' y') :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ y = e • y' ∧ Real.cos (((n : ℝ) - n') * ang χ) = e := by
  rw [zL_apply, zL_apply] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  set a := (n : ℝ) * ang χ with ha
  set a' := (n' : ℝ) * ang χ with ha'
  have e0 : ((n : ℝ) - n') * ang χ = a - a' := by rw [ha, ha']; ring
  have p := Real.sin_sq_add_cos_sq a
  have p' := Real.sin_sq_add_cos_sq a'
  have hc : Real.cos (a - a') = Real.cos a * Real.cos a' + Real.sin a * Real.sin a' := Real.cos_sub a a'
  have k1 : y = Real.cos (a - a') • y' := by
    have : y = Real.cos a • (Real.cos a • y) + Real.sin a • (Real.sin a • y) := by
      rw [smul_smul, smul_smul, ← add_smul, show Real.cos a * Real.cos a + Real.sin a * Real.sin a = 1 by nlinarith, one_smul]
    rw [this, h1, h2, smul_smul, smul_smul, ← add_smul, hc]
  have k2 : y' = Real.cos (a - a') • y := by
    have : y' = Real.cos a' • (Real.cos a' • y') + Real.sin a' • (Real.sin a' • y') := by
      rw [smul_smul, smul_smul, ← add_smul, show Real.cos a' * Real.cos a' + Real.sin a' * Real.sin a' = 1 by nlinarith, one_smul]
    rw [this, ← h1, ← h2, smul_smul, smul_smul, ← add_smul, hc, mul_comm (Real.cos a'), mul_comm (Real.sin a')]
  refine ⟨Real.cos (a - a'), ?_, k1, by rw [e0]⟩
  have k3 : (Real.cos (a - a') * Real.cos (a - a') - 1) • y = 0 := by
    rw [sub_smul, one_smul, ← smul_smul, ← k2, ← k1, sub_self]
  have k4 := (smul_eq_zero.1 k3).resolve_right hy
  have k5 : (Real.cos (a - a') - 1) * (Real.cos (a - a') + 1) = 0 := by linarith
  rcases mul_eq_zero.1 k5 with h | h
  · left; linarith
  · right; linarith

include hω in
/-- the node of a ray is determined up to `i ↦ i*` -/
theorem ray_node {i j : B} {n n' : ℤ} {g g' : W} (h : zL χ n (ϱ g (ω i)) = zL χ n' (ϱ g' (ω j))) : i = j ∨ ∃ u : W, ω i = -ϱ u (ω j) := by
  obtain ⟨e, he, h1, -⟩ := zL_eq (rho_ne (cs := cs) (wt_ne hω i)) h
  have h2 : ω i = e • ϱ (g⁻¹ * g') (ω j) := by
    refine F16.Glue.geometricRepresentation_apply_injective cs g ?_
    rw [h1, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
  rcases he with rfl | rfl
  · left
    rw [one_smul] at h2
    have dom : ∀ l, ω l ∈ F9.closedChamber M := fun l m => by show 0 ≤ ⟪simpleRoot m, ω l⟫; rw [hω l m]; split_ifs <;> norm_num
    have h3 := F9.Glue.eq_of_mem_closedChamber cs (w := g⁻¹ * g') (x := ω j) (dom j) (by have h4 := dom i; rw [h2] at h4; exact h4)
    exact wt_inj hω (h2.trans h3)
  · right
    exact ⟨g⁻¹ * g', by rw [h2, neg_one_smul]⟩

end Rays

section PartB
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The numbers of the rows at all times -/

theorem pp_up (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : pp cs χ ω (t + 2) (X.image up) b i j = pp cs χ ω t X (fun x => b (up x)) i j := by
  have e0 : ∀ x : ℕ × B, ta χ (t + 2) (up x) = ta χ t x := fun x => by unfold ta up; push_cast; ring
  unfold pp
  rw [Finset.sum_image up_inj.injOn]
  simp only [e0]
  have e3 : ∀ x : ℕ × B, ⟪rt cs χ (t + 2, j), lv cs χ ω (up x)⟫ = ⟪rt cs χ (t, j), lv cs χ ω x⟫ := fun x => by
    rw [lv_up, show ((t + 2, j) : ℕ × B) = up (t, j) from rfl, rt_up, F16.Glue.geometricForm_geometricRepresentation]
  simp only [e3]

theorem pc_up (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : pc χ ω (s + 2) (X.image up) b i j = pc χ ω s X (fun x => b (up x)) i j := by
  have e0 : ∀ x : ℕ × B, ta χ (s + 2 + 1) (up x) = ta χ (s + 1) x := fun x => by unfold ta up; push_cast; ring
  unfold pc wv
  rw [Finset.sum_image up_inj.injOn]
  simp only [e0, lv_up]
  have e : Real.cos (ang χ) • (lv cs χ ω (s + 2, i) + lv cs χ ω (s + 2 + 2, i)) -
      Real.sin (ang χ) • ∑ x ∈ X, (b (up x) * Real.cot (ta χ (s + 1) x)) • ϱ (χ.prod true * χ.prod false) (lv cs χ ω x) =
      ϱ (χ.prod true * χ.prod false) (Real.cos (ang χ) • (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - Real.sin (ang χ) • ∑ x ∈ X, (b (up x) * Real.cot (ta χ (s + 1) x)) • lv cs χ ω x) := by
    simp only [map_sub, map_smul, map_add, map_sum, ← lv_two]
  rw [show s + 2 + 1 = s + 1 + 2 by ring, rt_two]
  rw [e, F16.Glue.geometricForm_geometricRepresentation]

include hω hM in
/-- the numbers of a carrier at a later time -/
theorem later {A : Type*} [AddCommMonoid A] [Module ℝ A] {i : B} {s₀ : ℕ} (h1 : bit χ i = s₀ % 2) (h2 : s₀ ≤ χ.order) (h3 : χ.order ≤ s₀ + 1) {X₀ : Finset (ℕ × B)} {b₀ : ℕ × B → ℝ}
    (C₀ : CarrierAt cs χ ω (s₀ + 1) i X₀ b₀) (m : ℕ) : ∀ {X : Finset (ℕ × B)} {b : ℕ × B → ℝ}, CarrierAt cs χ ω (s₀ + 2 * m + 1) i X b →
      (∀ x ∈ X, s₀ + 2 * m + 2 ≤ x.1 + χ.order ∧ x.1 ≤ s₀ + 2 * m) ∧
      (∀ j, pp cs χ ω (s₀ + 2 * m + 1) X b i j = pp cs χ ω (s₀ + 1) X₀ b₀ i j ∧ pc χ ω (s₀ + 2 * m) X b i j = pc χ ω s₀ X₀ b₀ i j) ∧
      ∀ F : ℕ × B → A, ∑ x ∈ X, rr χ (s₀ + 2 * m + 1) b x • F x = ∑ x ∈ X₀, rr χ (s₀ + 1) b₀ x • F (x.1 + 2 * m, x.2) := by
  induction m with
  | zero =>
    intro X b C
    obtain ⟨rfl, e⟩ := carrier_unique hω hM h1 h2 C C₀
    have hw : wv χ ω (s₀ + 1) X b = wv χ ω (s₀ + 1) X b₀ := Finset.sum_congr rfl fun x hx => by rw [e x hx]
    refine ⟨fun x hx => C₀.times hω hM h1 h2 h3 x hx, fun j => ⟨?_, ?_⟩, fun F => Finset.sum_congr rfl fun x hx => ?_⟩
    · unfold pp; rw [Finset.sum_congr rfl fun x hx => by rw [e x hx]]
    · unfold pc; rw [show s₀ + 2 * 0 = s₀ from rfl, hw]
    · unfold rr; rw [e x hx]; rfl
  | succ m ih =>
    intro X b C
    have e1 : s₀ + 2 * (m + 1) + 1 = s₀ + 2 * m + 1 + 2 := by ring
    have e2 : s₀ + 2 * (m + 1) = s₀ + 2 * m + 2 := by ring
    rw [e1] at C ⊢
    obtain ⟨X₁, rfl⟩ := exists_down X fun x hx => by have := C.win x hx; omega
    obtain ⟨k1, k2, k3⟩ := ih ((carrier_up (by omega) _ _).1 C)
    refine ⟨fun x' hx' => ?_, fun j => ⟨?_, ?_⟩, fun F => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      have := k1 x hx
      have h : (up x).1 = x.1 + 2 := rfl
      omega
    · rw [pp_up]; exact (k2 j).1
    · rw [e2, pc_up]; exact (k2 j).2
    · rw [Finset.sum_image up_inj.injOn]
      have := k3 fun x => F (up x)
      have e0 : ∀ x : ℕ × B, ta χ (s₀ + 2 * m + 1 + 2) (up x) = ta χ (s₀ + 2 * m + 1) x := fun x => by unfold ta up; push_cast; ring
      unfold rr at this ⊢
      simp only [e0]
      rw [this]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1

include hω hM in
theorem car_spec {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) :
    CarrierAt cs χ ω (s + 1) i (car cs χ ω (s + 1) i).1 (car cs χ ω (s + 1) i).2 ∧
      ∀ X b, CarrierAt cs χ ω (s + 1) i X b → X = (car cs χ ω (s + 1) i).1 ∧ ∀ x ∈ X, b x = (car cs χ ω (s + 1) i).2 x := by
  obtain ⟨X, b, C, -, hu⟩ := (unitProof_FANRHO B W M cs hM χ ω hω).1 i (s + 1) hs (by omega)
  have H : ∃ q : Finset (ℕ × B) × (ℕ × B → ℝ), CarrierAt cs χ ω (s + 1) i q.1 q.2 := ⟨(X, b), C⟩
  have C' : CarrierAt cs χ ω (s + 1) i (car cs χ ω (s + 1) i).1 (car cs χ ω (s + 1) i).2 := by
    unfold car; rw [dif_pos H]; exact H.choose_spec
  refine ⟨C', fun X' b' C'' => ?_⟩
  obtain ⟨e1, e2⟩ := hu _ _ C'
  obtain ⟨e3, e4⟩ := hu _ _ C''
  exact ⟨e3.trans e1.symm, fun x hx => by rw [e4 x (e3 ▸ hx), e2 x (e3 ▸ hx)]⟩

/-- the parity of the first time -/
theorem split_time {i : B} {s s₀ : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (h1 : bit χ i = s₀ % 2) (h2 : s₀ ≤ χ.order) : ∃ m, s = s₀ + 2 * m :=
  ⟨(s - s₀) / 2, by omega⟩

include hω hM in
theorem rowMatrix_ex : ∃ P : Matrix B B ℝ, IsRowMatrix cs χ ω P := by
  choose s₀ h1 h2 h3 using first cs χ hM
  choose X₀ b₀ C₀ using fun i => carrier_ex hω hM (h1 i) (h2 i) (h3 i)
  refine ⟨fun i j => pp cs χ ω (s₀ i + 1) (X₀ i) (b₀ i) i j, fun i t ht hp j => ?_⟩
  have hb := bit_le χ i
  have ho := ord_pos cs χ
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨m, rfl⟩ := split_time (s₀ := s₀ i) ht (by omega) (h1 i) (h2 i)
  exact (((later (A := ℝ) hω hM (h1 i) (h2 i) (h3 i) (C₀ i) m) (car_spec hω hM ht (by omega)).1).2.1 j).1.symm

include hω hM in
theorem rowMatrix_unique {P P' : Matrix B B ℝ} (h : IsRowMatrix cs χ ω P) (h' : IsRowMatrix cs χ ω P') : P = P' := by
  funext i j
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  have hb := bit_le χ i
  rw [h i (s + 1) h3 (by omega) j, h' i (s + 1) h3 (by omega) j]

variable {P N : Matrix B B ℝ} (hP : IsRowMatrix cs χ ω P) (hN : IsFanMatrix cs χ ω N)

include hω hM hP in
/-- the numbers `p_ij` at each time -/
theorem rowfacts {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) :
    (∀ x ∈ (car cs χ ω (s + 1) i).1, s + 2 ≤ x.1 + χ.order ∧ x.1 ≤ s) ∧
    ∀ j, P i j = pp cs χ ω (s + 1) (car cs χ ω (s + 1) i).1 (car cs χ ω (s + 1) i).2 i j ∧ P i j = pc χ ω s (car cs χ ω (s + 1) i).1 (car cs χ ω (s + 1) i).2 i j ∧ 0 ≤ P i j ∧
      (i ≠ j ∧ M i j ≠ 2 → 0 < P i j) ∧ (bit χ j = s % 2 → P i j = 0) ∧ (¬ (i ≠ j ∧ M i j ≠ 2) → P i j = 0) := by
  obtain ⟨s₀, h1, h2, h3⟩ := first cs χ hM i
  obtain ⟨X₀, b₀, C₀⟩ := carrier_ex hω hM h1 h2 h3
  have hb := bit_le χ i
  obtain ⟨m, rfl⟩ := split_time hs hi h1 h2
  obtain ⟨k1, k2, -⟩ := later (A := ℝ) hω hM h1 h2 h3 C₀ m (car_spec hω hM hs hi).1
  refine ⟨k1, fun j => ?_⟩
  have e0 := hP i (s₀ + 2 * m + 1) hs (by omega) j
  obtain ⟨q1, q2, q3, q4⟩ := C₀.pc_eq hω hM h1 h2 h3 j
  have q5 : pc χ ω s₀ X₀ b₀ i j = pp cs χ ω (s₀ + 1) X₀ b₀ i j := q4
  have e1 : P i j = pc χ ω s₀ X₀ b₀ i j := by rw [e0, (k2 j).1, q5]
  refine ⟨e0, by rw [e1, (k2 j).2], by rw [e1]; exact q2, fun h => by rw [e1]; exact q3 h, fun h => by rw [e1]; exact q1 (by omega), fun h => ?_⟩
  rw [e1, q4, if_neg h]

include hω hM hP hN in
/-- the matrix `N(W)` from the numbers of the rows -/
theorem N_eq {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (j : B) :
    N i j = P i j + ∑ x ∈ (car cs χ ω (s + 1) i).1 with x.2 = j, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x := by
  obtain ⟨X, b, C, he⟩ := hN i (s + 1) hs (by omega)
  obtain ⟨rfl, e2⟩ := (car_spec hω hM hs hi).2 X b C
  rw [he j, ent_congr e2, hP i (s + 1) hs (by omega) j]
  rfl

include hω hM hP hN in
theorem N_mul {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (h : B → ℝ) :
    (N *ᵥ h) i = ∑ j, P i j * h j + ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x * h x.2 := by
  show ∑ j, N i j * h j = _
  rw [← Finset.sum_fiberwise (car cs χ ω (s + 1) i).1 (fun x : ℕ × B => x.2) fun x => rr χ (s + 1) (car cs χ ω (s + 1) i).2 x * h x.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [N_eq hω hM hP hN hs hi j, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

include hω hM in
theorem sin_ang : 0 < Real.sin (ang χ) := by
  have h2 := ord_two cs χ hω hM
  have hL := ang_mul χ
  have ha := ang_pos χ
  refine Real.sin_pos_of_pos_of_lt_pi ha ?_
  have : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  nlinarith

include hω hM in
theorem rr_pos {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) : ∀ x ∈ (car cs χ ω (s + 1) i).1, 0 < rr χ (s + 1) (car cs χ ω (s + 1) i).2 x := fun x hx => by
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  have h1 := (rowfacts hω hM hP hs hi).1 x hx
  exact div_pos (mul_pos (sin_ang hω hM) ((car_spec hω hM hs hi).1.pos x hx)) (sin_ta (χ := χ) h1.1 h1.2).1

include hω hM hP in
/-- **the relation of a row** at each phase -/
theorem ray_rel {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (k : ℤ) :
    ray cs χ ω (s, i) k + ray cs χ ω (s + 2, i) k = ∑ j, P i j • ray cs χ ω (s + 1, j) k +
      ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x • ray cs χ ω x (k - 1) := by
  obtain ⟨h1, h2⟩ := rowfacts hω hM hP hs hi
  have R := congrArg (zM χ (k - 2)) ((car_spec hω hM hs hi).1.rel hω h1)
  simp only [map_add, map_sum, map_smul, zM_zL] at R
  unfold ray
  have e1 : k - 2 + ((s + 2 : ℕ) : ℤ) = ((s : ℕ) : ℤ) + k := by push_cast; ring
  have e2 : k - 2 + ((s + 4 : ℕ) : ℤ) = ((s + 2 : ℕ) : ℤ) + k := by push_cast; ring
  have e3 : k - 2 + ((s + 3 : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) + k := by push_cast; ring
  have e4 : ∀ x : ℕ × B, k - 2 + ((x.1 + 1 : ℕ) : ℤ) = (x.1 : ℤ) + (k - 1) := fun x => by push_cast; ring
  simp only [e1, e2, e3, e4] at R
  rw [R]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [(h2 j).2.1]

include hω hM hP hN in
/-- **Lemma 2: the rows on the slacks** -/
theorem slack_row {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (k : ℤ) (h : B → ℝ) (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) :
    (h i - L (ray cs χ ω (s, i) k)) + (h i - L (ray cs χ ω (s + 2, i) k)) = (2 * h i - (N *ᵥ h) i) + ∑ j, P i j * (h j - L (ray cs χ ω (s + 1, j) k)) +
      ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x * (h x.2 - L (ray cs χ ω x (k - 1))) := by
  have R := congrArg L (ray_rel hω hM hP hs hi k)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at R
  rw [N_mul hω hM hP hN hs hi h]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

end PartB

section PartC
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The certificate principle -/

theorem rayOf (x : ℕ × B) (k : ℤ) : RayOf cs χ ω (ray cs χ ω x k) x.2 := ⟨_, _, rfl⟩

variable {P N : Matrix B B ℝ} (hP : IsRowMatrix cs χ ω P) (hN : IsFanMatrix cs χ ω N)

include hP in
/-- a row as a formal sum, with the matrix `P` -/
theorem rowF_eq {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (k : ℤ) :
    rowF cs χ ω (s + 1, i, k) = Finsupp.single (ray cs χ ω (s, i) k) 1 + Finsupp.single (ray cs χ ω (s + 2, i) k) 1
      - ∑ j, P i j • Finsupp.single (ray cs χ ω (s + 1, j) k) 1
      - ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x • Finsupp.single (ray cs χ ω x (k - 1)) 1 := by
  have e : ∀ j, P i j = pp cs χ ω (s + 1) (car cs χ ω (s + 1) i).1 (car cs χ ω (s + 1) i).2 i j := hP i (s + 1) hs (by omega)
  simp only [e]
  rfl

theorem isRow_iff {ρ : ℕ × B × ℤ} (h : IsRow χ ρ) : ∃ s, ρ = (s + 1, ρ.2.1, ρ.2.2) ∧ χ.order ≤ s + 1 ∧ bit χ ρ.2.1 = s % 2 := by
  obtain ⟨t, i, k⟩ := ρ
  obtain ⟨h1, h2⟩ := h
  have hb := bit_le χ i
  have ho := ord_pos cs χ
  simp only at h1 h2
  exact ⟨t - 1, by simp only [Prod.mk.injEq, and_self, and_true]; omega, by omega, by show bit χ i = _; omega⟩

include hP in
/-- the pairing of a row with a function on the vectors -/
theorem pair_row (u : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (k : ℤ) :
    Finsupp.linearCombination ℝ u (rowF cs χ ω (s + 1, i, k)) = u (ray cs χ ω (s, i) k) + u (ray cs χ ω (s + 2, i) k) - ∑ j, P i j * u (ray cs χ ω (s + 1, j) k) -
      ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x * u (ray cs χ ω x (k - 1)) := by
  rw [rowF_eq hP hs hi k]
  simp only [map_sub, map_add, map_sum, map_smul, Finsupp.linearCombination_single, smul_eq_mul, one_mul]

/-- **the duality lemma**: a function `u ≥ 0` with `u(a) = u(b) = 0` that is strictly positive on each row forbids a certificate -/
theorem no_cert {K : Set ℤ} {a b : (B →₀ ℝ) × (B →₀ ℝ)} (u : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) (u0 : ∀ w, 0 ≤ u w) (ua : u a = 0) (ub : u b = 0)
    (hr : ∀ ρ, IsRow χ ρ → ρ.2.2 ∈ K → 0 < Finsupp.linearCombination ℝ u (rowF cs χ ω ρ)) : ¬ Cert cs χ ω K a b := by
  rintro ⟨S, c, h1, h2, ⟨ρ₀, hρ₀, h3⟩, h4⟩
  have e1 : Finsupp.linearCombination ℝ u (∑ ρ ∈ S, c ρ • rowF cs χ ω ρ) = ∑ ρ ∈ S, c ρ * Finsupp.linearCombination ℝ u (rowF cs χ ω ρ) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  have e2 : 0 < ∑ ρ ∈ S, c ρ * Finsupp.linearCombination ℝ u (rowF cs χ ω ρ) :=
    Finset.sum_pos' (fun ρ hρ => mul_nonneg (h2 ρ hρ) (hr ρ (h1 ρ hρ).1 (h1 ρ hρ).2).le) ⟨ρ₀, hρ₀, mul_pos h3 (hr ρ₀ (h1 ρ₀ hρ₀).1 (h1 ρ₀ hρ₀).2)⟩
  have e3 : Finsupp.linearCombination ℝ u (∑ ρ ∈ S, c ρ • rowF cs χ ω ρ) ≤ 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_nonpos fun w _ => ?_
    show _ * u w ≤ 0
    by_cases ha : w = a
    · rw [ha, ua, mul_zero]
    by_cases hb : w = b
    · rw [hb, ub, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (h4 w ha hb) (u0 w)
  rw [e1] at e3
  exact absurd e2 (not_lt.2 e3)

include hω in
theorem height_eq {h : B → ℝ} (hh : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → h i' = h i) {w : (B →₀ ℝ) × (B →₀ ℝ)} {i j : B} (h1 : RayOf cs χ ω w i) (h2 : RayOf cs χ ω w j) : h i = h j := by
  obtain ⟨n, g, e1⟩ := h1
  obtain ⟨n', g', e2⟩ := h2
  rcases ray_node hω (e1.symm.trans e2) with h | ⟨u, h⟩
  · rw [h]
  · exact hh j i u h

include hω hM hN in
/-- **Lemma 3: the certificate principle** -/
theorem excluded_of_cert {K : Set ℤ} {a b : (B →₀ ℝ) × (B →₀ ℝ)} (hc : Cert cs χ ω K a b) : Excluded cs χ ω N a b := by
  classical
  rintro h ⟨h0, h1, h2⟩ L hL i j ha hb ⟨ta, tb⟩
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  set u : (B →₀ ℝ) × (B →₀ ℝ) → ℝ := fun w => if H : ∃ l, RayOf cs χ ω w l then h H.choose - L w else 0 with hu
  have uv : ∀ w l, RayOf cs χ ω w l → u w = h l - L w := fun w l hl => by
    have H : ∃ l, RayOf cs χ ω w l := ⟨l, hl⟩
    rw [hu]; simp only
    rw [dif_pos H, height_eq hω h1 H.choose_spec hl]
  refine no_cert u (fun w => ?_) (by rw [uv a i ha, ta, sub_self]) (by rw [uv b j hb, tb, sub_self]) (fun ρ hρ _ => ?_) hc
  · by_cases H : ∃ l, RayOf cs χ ω w l
    · obtain ⟨l, hl⟩ := H
      rw [uv w l hl]
      obtain ⟨n, g, rfl⟩ := hl
      linarith [hL n g l]
    · rw [hu]; simp only; rw [dif_neg H]
  · obtain ⟨s, e, hs, hi⟩ := isRow_iff hρ
    rw [e, pair_row hP u hs hi]
    simp only [fun (x : ℕ × B) (k : ℤ) => uv _ _ (rayOf (cs := cs) (χ := χ) (ω := ω) x k)]
    have := slack_row hω hM hP hN hs hi ρ.2.2 h L
    have := h2 ρ.2.1
    linarith

include hω hM hN in

theorem O1_of_MS (h : MS cs χ ω) : O1 cs χ ω N := fun x b δ hx => excluded_of_cert hω hM hN (h x b δ hx)

/-! ## Certificates from families of rows -/

theorem cert_family {ι : Type} {K : Set ℤ} {a b : (B →₀ ℝ) × (B →₀ ℝ)} (I : Finset ι) (g : ι → ℝ) (r : ι → ℕ × B × ℤ) (h0 : ∀ i ∈ I, 0 ≤ g i) (h1 : ∃ i ∈ I, 0 < g i)
    (h2 : ∀ i ∈ I, IsRow χ (r i) ∧ (r i).2.2 ∈ K) (h3 : ∀ w, w ≠ a → w ≠ b → (∑ i ∈ I, g i • rowF cs χ ω (r i)) w ≤ 0) : Cert cs χ ω K a b := by
  classical
  have e : ∑ ρ ∈ I.image r, (∑ i ∈ I with r i = ρ, g i) • rowF cs χ ω ρ = ∑ i ∈ I, g i • rowF cs χ ω (r i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := I.image r) (g := r) fun i hi => Finset.mem_image_of_mem r hi]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  refine ⟨I.image r, fun ρ => ∑ i ∈ I with r i = ρ, g i, fun ρ hρ => ?_, fun ρ _ => Finset.sum_nonneg fun i hi => h0 i (Finset.mem_filter.1 hi).1, ?_, fun w ha hb => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hρ
    exact h2 i hi
  · obtain ⟨i, hi, hg⟩ := h1
    exact ⟨r i, Finset.mem_image_of_mem r hi, lt_of_lt_of_le hg (Finset.single_le_sum (f := g) (fun l hl => h0 l (Finset.mem_filter.1 hl).1) (Finset.mem_filter.2 ⟨hi, rfl⟩))⟩
  · rw [e]; exact h3 w ha hb

theorem sum_ap {ι E : Type*} (S : Finset ι) (f : ι → E →₀ ℝ) (w : E) : (∑ i ∈ S, f i) w = ∑ i ∈ S, f i w := map_sum (Finsupp.lapply (R := ℝ) (M := ℝ) w) f S

/-- the coefficient of the vector `w` in the ray `v(x, k)` -/
noncomputable def dl (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (w : (B →₀ ℝ) × (B →₀ ℝ)) (x : ℕ × B) (k : ℤ) : ℝ := (Finsupp.single (ray cs χ ω x k) (1 : ℝ)) w

theorem dl_nonneg (w : (B →₀ ℝ) × (B →₀ ℝ)) (x : ℕ × B) (k : ℤ) : 0 ≤ dl cs χ ω w x k := by
  classical
  unfold dl; rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem dl_zero {w : (B →₀ ℝ) × (B →₀ ℝ)} {x : ℕ × B} {k : ℤ} (h : w ≠ ray cs χ ω x k) : dl cs χ ω w x k = 0 := by
  classical
  unfold dl; rw [Finsupp.single_apply, if_neg fun h' => h h'.symm]

include hω hM hP in
/-- the coefficient of a row, without the carrier -/
theorem rowF_le {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (k : ℤ) (w : (B →₀ ℝ) × (B →₀ ℝ)) :
    rowF cs χ ω (s + 1, i, k) w ≤ dl cs χ ω w (s, i) k + dl cs χ ω w (s + 2, i) k - ∑ j, P i j * dl cs χ ω w (s + 1, j) k := by
  rw [rowF_eq hP hs hi k]
  simp only [Finsupp.sub_apply, Finsupp.add_apply, sum_ap, Finsupp.smul_apply, smul_eq_mul]
  have : 0 ≤ ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x * dl cs χ ω w x (k - 1) :=
    Finset.sum_nonneg fun x hx => mul_nonneg (rr_pos hω hM hs hi x hx).le (dl_nonneg w x _)
  unfold dl at this ⊢
  linarith

include hω hM hP in
/-- **Proposition 4: chains of phase `0`** -/
theorem chain {x b : ℕ × B} (f : (ℕ × B) →₀ ℝ) (f0 : ∀ z, 0 ≤ f z) (f1 : f ≠ 0) (f2 : ∀ z, f z ≠ 0 → bit χ z.2 = z.1 % 2 ∧ χ.order ≤ z.1)
    (hC : ∀ (q : ℕ) (m : B), bit χ m = q % 2 → (q + 2, m) ≠ x → (q + 2, m) ≠ b → f (q + 2, m) + f (q, m) ≤ ∑ j, P j m * f (q + 1, j)) :
    Cert cs χ ω {0} (ray cs χ ω x 0) (ray cs χ ω b 0) := by
  classical
  have h2 := ord_two cs χ hω hM
  obtain ⟨z₀, hz₀⟩ := Finsupp.ne_iff.1 f1
  refine cert_family f.support f (fun z => (z.1 + 1, z.2, 0)) (fun z _ => f0 z) ⟨z₀, Finsupp.mem_support_iff.2 hz₀, lt_of_le_of_ne (f0 z₀) (Ne.symm hz₀)⟩
    (fun z hz => ?_) fun w hx hb => ?_
  · have := f2 z (Finsupp.mem_support_iff.1 hz)
    refine ⟨⟨by show χ.order ≤ z.1 + 1; omega, by show bit χ z.2 ≠ (z.1 + 1) % 2; omega⟩, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ z ∈ f.support, z.1 < n := ⟨f.support.sup (fun z => z.1) + 1, fun z hz => Nat.lt_succ_of_le (Finset.le_sup (f := fun z : ℕ × B => z.1) hz)⟩
  have big : ∀ q m, n ≤ q → f (q, m) = 0 := fun q m hq => by
    by_contra h; have := hn _ (Finsupp.mem_support_iff.2 h); simp only at this; omega
  have small : ∀ q m, q < 2 → f (q, m) = 0 := fun q m hq => by
    by_contra h; have := (f2 _ h).2; simp only at this; omega
  set d : ℕ → B → ℝ := fun q m => dl cs χ ω w (q, m) 0 with hd
  have d0 : ∀ q m, 0 ≤ d q m := fun q m => dl_nonneg w _ _
  have s1 : (∑ z ∈ f.support, f z • rowF cs χ ω (z.1 + 1, z.2, 0)) w ≤ ∑ z ∈ f.support, f z * (d z.1 z.2 + d (z.1 + 2) z.2 - ∑ j, P z.2 j * d (z.1 + 1) j) := by
    rw [sum_ap]
    refine Finset.sum_le_sum fun z hz => ?_
    have := f2 z (Finsupp.mem_support_iff.1 hz)
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (rowF_le hω hM hP (s := z.1) (i := z.2) (by omega) this.1 0 w) (f0 z)
  refine s1.trans ?_
  have s2 : ∑ z ∈ f.support, f z * (d z.1 z.2 + d (z.1 + 2) z.2 - ∑ j, P z.2 j * d (z.1 + 1) j) =
      ∑ q ∈ Finset.range n, ∑ m, f (q, m) * (d q m + d (q + 2) m - ∑ j, P m j * d (q + 1) j) := by
    rw [← Finset.sum_product' (s := Finset.range n) (t := (Finset.univ : Finset B)) (f := fun q m => f (q, m) * (d q m + d (q + 2) m - ∑ j, P m j * d (q + 1) j))]
    refine Finset.sum_subset (fun z hz => Finset.mem_product.2 ⟨Finset.mem_range.2 (hn z hz), Finset.mem_univ _⟩) fun z _ hz => ?_
    rw [Finsupp.notMem_support_iff.1 hz, zero_mul]
  rw [s2]
  set A : ℕ → ℝ := fun q => ∑ m, f (q, m) * d q m with hA
  set C : ℕ → ℝ := fun q => ∑ m, f (q, m) * ∑ j, P m j * d (q + 1) j with hC'
  have s3 : ∑ q ∈ Finset.range n, ∑ m, f (q, m) * (d q m + d (q + 2) m - ∑ j, P m j * d (q + 1) j) =
      ∑ q ∈ Finset.range n, A q + ∑ q ∈ Finset.range n, ∑ m, f (q, m) * d (q + 2) m - ∑ q ∈ Finset.range n, C q := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hA, hC']; simp only
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have A0 : ∀ q, n ≤ q → A q = 0 := fun q hq => Finset.sum_eq_zero fun m _ => by rw [big q m hq, zero_mul]
  have C0 : ∀ q, n ≤ q → C q = 0 := fun q hq => Finset.sum_eq_zero fun m _ => by rw [big q m hq, zero_mul]
  have A1 : ∀ q, q < 2 → A q = 0 := fun q hq => Finset.sum_eq_zero fun m _ => by rw [small q m hq, zero_mul]
  have C1 : ∀ q, q < 2 → C q = 0 := fun q hq => Finset.sum_eq_zero fun m _ => by rw [small q m hq, zero_mul]
  have A2 : ∑ q ∈ Finset.range n, A q = ∑ q ∈ Finset.range n, A (q + 2) := by
    have e1 := Finset.sum_range_succ A n
    have e2 := Finset.sum_range_succ A (n + 1)
    rw [Finset.sum_range_succ' A (n + 1), Finset.sum_range_succ' (fun q => A (q + 1)) n] at e2
    have := A0 n le_rfl; have := A0 (n + 1) (Nat.le_succ n); have := A1 0 (by norm_num); have := A1 (0 + 1) (by norm_num)
    simp only [show ∀ q, q + 1 + 1 = q + 2 from fun q => rfl] at e2
    linarith
  have C2 : ∑ q ∈ Finset.range n, C q = ∑ q ∈ Finset.range n, C (q + 1) := by
    have e1 := Finset.sum_range_succ C n
    rw [Finset.sum_range_succ' C n] at e1
    have := C0 n le_rfl; have := C1 0 (by norm_num)
    linarith
  rw [s3, A2, C2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun q _ => ?_
  have s4 : C (q + 1) = ∑ m, (∑ j, P j m * f (q + 1, j)) * d (q + 2) m := by
    rw [hC']; simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [s4, hA]; simp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun m _ => ?_
  have s5 : f (q + 2, m) * d (q + 2) m + f (q, m) * d (q + 2) m - (∑ j, P j m * f (q + 1, j)) * d (q + 2) m = (f (q + 2, m) + f (q, m) - ∑ j, P j m * f (q + 1, j)) * d (q + 2) m := by ring
  rw [s5]
  by_cases h3 : (q + 2, m) = x
  · have : d (q + 2) m = 0 := dl_zero (by rw [h3]; exact hx)
    rw [this, mul_zero]
  by_cases h4 : (q + 2, m) = b
  · have : d (q + 2) m = 0 := dl_zero (by rw [h4]; exact hb)
    rw [this, mul_zero]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (d0 _ _)
  by_cases h5 : bit χ m = q % 2
  · linarith [hC q m h5 h3 h4]
  · have e1 : f (q + 2, m) = 0 := by
      by_contra h; have := (f2 _ h).1; simp only at this; omega
    have e2 : f (q, m) = 0 := by
      by_contra h; have := (f2 _ h).1; simp only at this; omega
    have e3 : 0 ≤ ∑ j, P j m * f (q + 1, j) := Finset.sum_nonneg fun j _ => by
      obtain ⟨s, h6, h7, h8⟩ := first cs χ hM j
      exact mul_nonneg ((rowfacts hω hM hP h8 h6).2 m).2.2.1 (f0 _)
    linarith

/-- the first shift of a time by a full period -/
theorem late (t : ℕ) (i : B) : ∃ T, χ.order ≤ T ∧ t % 2 = T % 2 ∧ ∀ (e : ℕ) (j : B) (k : ℤ), ray cs χ ω (t + e, j) k = ray cs χ ω (T + e, j) k := by
  refine ⟨t + 1 * (2 * χ.order * (χ.order + 2)), by nlinarith, ?_, fun e j k => ?_⟩
  · rw [show t + 1 * (2 * χ.order * (χ.order + 2)) = t + 2 * (χ.order * (χ.order + 2)) by ring]; omega
  · rw [show t + 1 * (2 * χ.order * (χ.order + 2)) + e = t + e + 1 * (2 * χ.order * (χ.order + 2)) by ring, ray_time]

include hω hM hP in
/-- **Corollary 5, the two rows**: `R_0(t+1,i)` with the weight `1` and `R_0(t+2,j)` with the weight `p_ij` -/
theorem two_le {T : ℕ} {i j : B} (hT : χ.order ≤ T + 1) (hi : bit χ i = T % 2) (hj : bit χ j = (T + 1) % 2) (h1 : 1 ≤ P i j * P j i)
    (w : (B →₀ ℝ) × (B →₀ ℝ)) (hx : w ≠ ray cs χ ω (T, i) 0) (hb : w ≠ ray cs χ ω (T + 3, j) 0) :
    (rowF cs χ ω (T + 1, i, 0) + P i j • rowF cs χ ω (T + 2, j, 0)) w ≤ 0 := by
  have p1 := (rowfacts hω hM hP (i := i) (s := T) (by omega) (by omega)).2
  have p2 := (rowfacts hω hM hP (i := j) (s := T + 1) (by omega) (by omega)).2
  have pij := (p1 j).2.2.1
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have r1 := rowF_le hω hM hP (i := i) (s := T) (by omega) (by omega) 0 w
  have r2 := rowF_le hω hM hP (i := j) (s := T + 1) (by omega) (by omega) 0 w
  rw [dl_zero hx] at r1
  rw [show T + 1 + 2 = T + 3 from rfl, dl_zero hb, show T + 1 + 1 = T + 2 from rfl] at r2
  have q1 : P i j * dl cs χ ω w (T + 1, j) 0 ≤ ∑ l, P i l * dl cs χ ω w (T + 1, l) 0 :=
    Finset.single_le_sum (f := fun l => P i l * dl cs χ ω w (T + 1, l) 0) (fun l _ => mul_nonneg (p1 l).2.2.1 (dl_nonneg _ _ _)) (Finset.mem_univ j)
  have q2 : P j i * dl cs χ ω w (T + 2, i) 0 ≤ ∑ l, P j l * dl cs χ ω w (T + 2, l) 0 :=
    Finset.single_le_sum (f := fun l => P j l * dl cs χ ω w (T + 2, l) 0) (fun l _ => mul_nonneg (p2 l).2.2.1 (dl_nonneg _ _ _)) (Finset.mem_univ i)
  have q3 := mul_le_mul_of_nonneg_left r2 pij
  have q4 := mul_le_mul_of_nonneg_left q2 pij
  have q5 := mul_le_mul_of_nonneg_right h1 (dl_nonneg (cs := cs) (χ := χ) (ω := ω) w (T + 2, i) 0)
  nlinarith

include hω hM hP in
/-- **Corollary 5: two rows at the angle `3`** -/
theorem two_rows {t : ℕ} {i j : B} (hi : bit χ i = t % 2) (hj : bit χ j = (t + 1) % 2) (h1 : 1 ≤ P i j * P j i) :
    Cert cs χ ω {0} (ray cs χ ω (t, i) 0) (ray cs χ ω (t + 3, j) 0) := by
  obtain ⟨T, hT, hp, hr⟩ := late (cs := cs) (χ := χ) (ω := ω) t i
  have e0 := hr 0 i 0
  rw [add_zero, add_zero] at e0
  rw [e0, hr 3 j 0]
  have pij := ((rowfacts hω hM hP (i := i) (s := T) (by omega) (by omega)).2 j).2.2.1
  refine cert_family (Finset.univ : Finset Bool) (fun c => if c then 1 else P i j) (fun c => if c then (T + 1, i, 0) else (T + 2, j, 0)) (fun c _ => by cases c <;> simp [pij])
    ⟨true, Finset.mem_univ _, by simp⟩ (fun c _ => ?_) fun w hx hb => ?_
  · cases c
    · exact ⟨⟨by show χ.order ≤ T + 2; omega, by show bit χ j ≠ (T + 2) % 2; omega⟩, rfl⟩
    · exact ⟨⟨by show χ.order ≤ T + 1; omega, by show bit χ i ≠ (T + 1) % 2; omega⟩, rfl⟩
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, one_smul]
  exact two_le hω hM hP (by omega) (by omega) (by omega) h1 w hx hb

include hω hM hP in
/-- the numbers `p_ij` for a carrier with tau_x = L/2 (a quarter turn) -/
theorem p_half {i j : B} (h : i ≠ j ∧ M i j ≠ 2) (hc : ∀ t, χ.order ≤ t → bit χ i ≠ t % 2 → ∀ x ∈ (car cs χ ω t i).1, 2 * (t + 1) = 2 * x.1 + (χ.order + 2)) :
    P i j = Real.cos (ang χ) * -(2 * ⟪simpleRoot i, simpleRoot j⟫) := by
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  have hb := bit_le χ i
  rw [hP i (s + 1) h3 (by omega) j]
  unfold pp
  rw [if_pos h, Finset.sum_eq_zero, mul_zero, sub_zero]
  intro x hx
  have e := hc (s + 1) h3 (by omega) x hx
  have e' : (2 : ℝ) * ((s + 1 : ℕ) + 1) = 2 * x.1 + (χ.order + 2) := by exact_mod_cast e
  have e2 : ta χ (s + 1) x = Real.pi / 2 := by
    unfold ta; have := ang_mul χ
    have : (((s + 1 : ℕ) : ℝ) + 1 - x.1) = ((χ.order : ℝ) + 2) / 2 := by linarith
    rw [this]; linarith
  rw [e2, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero, zero_mul]

include hω hM hP in
/-- **Corollary 6: an edge with `Γ_ij ≥ √2` and carriers with tau_x = L/2 (a quarter turn)** -/
theorem half_turn {i j : B} (h : i ≠ j ∧ M i j ≠ 2) (hG : Real.sqrt 2 ≤ -(2 * ⟪simpleRoot i, simpleRoot j⟫))
    (hci : ∀ t, χ.order ≤ t → bit χ i ≠ t % 2 → ∀ x ∈ (car cs χ ω t i).1, 2 * (t + 1) = 2 * x.1 + (χ.order + 2))
    (hcj : ∀ t, χ.order ≤ t → bit χ j ≠ t % 2 → ∀ x ∈ (car cs χ ω t j).1, 2 * (t + 1) = 2 * x.1 + (χ.order + 2)) : 1 ≤ P i j * P j i := by
  have h2 := ord_two cs χ hω hM
  have ha := ang_pos χ
  rw [p_half hω hM hP h hci, p_half hω hM hP ⟨h.1.symm, by rw [M.symmetric]; exact h.2⟩ hcj, F16.Glue.geometricForm_comm (simpleRoot j)]
  set G := -(2 * ⟪simpleRoot i, simpleRoot j⟫) with hG'
  have c1 : Real.sqrt 2 / 2 ≤ Real.cos (ang χ) := by
    rw [← Real.cos_pi_div_four]
    refine Real.cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith [Real.pi_pos]) ?_
    unfold ang
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by have : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
                                                                     linarith)
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have q1 : 1 ≤ Real.cos (ang χ) * G := by
    calc (1 : ℝ) = Real.sqrt 2 / 2 * Real.sqrt 2 := by linarith
      _ ≤ Real.cos (ang χ) * G := mul_le_mul c1 hG s0 (by linarith)
  nlinarith

end PartC

section PartD
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The phases `0` and `1` are enough -/

variable {P N : Matrix B B ℝ} (hP : IsRowMatrix cs χ ω P) (hN : IsFanMatrix cs χ ω N)

section Star
variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

/-- half a turn of the places: `(q, j)` goes to `(q + h, j*)` -/
noncomputable def tw (χ : Bicolouring cs) (st : B → B) (x : ℕ × B) : ℕ × B := (x.1 + χ.order, st x.2)

include hω hs1 hs2 in
theorem tw_lv {x : ℕ × B} (hx : bit χ x.2 = x.1 % 2) : lv cs χ ω (tw χ st x) = -lv cs χ ω x := by
  have h0 := hs1 x.2
  have h1 := bit_le χ x.2
  have h2 := bit_le χ (st x.2)
  have := hs2 (st x.2) x.1 (by omega)
  rw [st_st hω hs1 hs2] at this
  exact this

include hω hs1 hs2 in
theorem tw_rt {x : ℕ × B} (hx : bit χ x.2 = x.1 % 2) : rt cs χ (tw χ st x) = -rt cs χ x := by
  have h0 := hs1 x.2
  have h1 := bit_le χ x.2
  have h2 := bit_le χ (st x.2)
  have := rt_star cs χ hω hs1 hs2 (st x.2) x.1 (by omega)
  rw [st_st hω hs1 hs2] at this
  exact this

include hω hs1 hs2 in
theorem tw_ray {x : ℕ × B} (hx : bit χ x.2 = x.1 % 2) (k : ℤ) : ray cs χ ω (tw χ st x) (k + 2) = ray cs χ ω x k := by
  unfold ray
  rw [tw_lv hω hs1 hs2 hx, show (((tw χ st x).1 : ℕ) : ℤ) + (k + 2) = (x.1 : ℤ) + k + ((χ.order : ℤ) + 2) by unfold tw; push_cast; ring, zL_add_L, neg_neg]

include hω hs1 hs2 in
theorem tw_inj : Function.Injective (tw χ st) := fun x y h => by
  have h1 : x.1 + χ.order = y.1 + χ.order := congrArg Prod.fst h
  have h2 : st x.2 = st y.2 := congrArg Prod.snd h
  have h3 := congrArg st h2
  rw [st_st hω hs1 hs2, st_st hω hs1 hs2] at h3
  exact Prod.ext (Nat.add_right_cancel h1) h3

theorem tw_ta (s : ℕ) (x : ℕ × B) : ta χ (s + χ.order + 1) (tw χ st x) = ta χ (s + 1) x := by
  unfold ta tw; push_cast; ring

include hω hs1 hs2 in
/-- the carrier of `i*` at the time `t + h` -/
theorem tw_carrier {i : B} {s : ℕ} (hi : bit χ i = s % 2) {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) :
    CarrierAt cs χ ω (s + χ.order + 1) (st i) (X.image (tw χ st)) (fun y => b (y.1 - χ.order, st y.2)) := by
  have hb : ∀ x : ℕ × B, b ((tw χ st x).1 - χ.order, st (tw χ st x).2) = b x := fun x => by
    show b (x.1 + χ.order - χ.order, st (st x.2)) = b x
    rw [Nat.add_sub_cancel, st_st hω hs1 hs2]
  have h0 := hs1
  refine ⟨fun x' hx' => ?_, fun x' hx' => ?_, fun x' hx' y' hy' hne hle => ?_, fun x' hx' => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    have := C.win x hx
    have e : (tw χ st x).1 = x.1 + χ.order := rfl
    omega
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    have h1 := C.plc x hx
    have h2 := hs1 x.2
    have h3 := bit_le χ (st x.2)
    have e : (tw χ st x).1 = x.1 + χ.order := rfl
    have e' : (tw χ st x).2 = st x.2 := rfl
    rw [e, e']; omega
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    rw [tw_rt hω hs1 hs2 (C.plc x hx), tw_lv hω hs1 hs2 (C.plc y hy), map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact C.cmp x hx y hy (fun h => hne (by rw [h])) (Nat.le_of_add_le_add_right hle)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    rw [hb]; exact C.pos x hx
  · have e1 := tw_lv hω hs1 hs2 (x := (s, i)) hi
    have e2 := tw_lv hω hs1 hs2 (x := (s + 2, i)) (by show bit χ i = (s + 2) % 2; omega)
    unfold tw at e1 e2
    have e3 := C.eq
    rw [Finset.sum_image (tw_inj hω hs1 hs2).injOn]
    rw [show s + χ.order + 1 - 1 = s + χ.order by omega, show s + χ.order + 1 + 1 = s + 2 + χ.order by ring, e1, e2]
    rw [show s + 1 - 1 = s from rfl, show s + 1 + 1 = s + 2 from rfl] at e3
    rw [neg_sub_neg, ← neg_sub, e3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hb, tw_lv hω hs1 hs2 (C.plc x hx), smul_neg]

include hω hM hP hs1 hs2 in
/-- the numbers `p_ij` are invariant under `i ↦ i*` -/
theorem P_star (i j : B) : P (st i) (st j) = P i j := by
  obtain ⟨s, hi, hs, hs'⟩ := first cs χ hM i
  have h1 := hs1 i
  have h2 := hs1 j
  have b1 := bit_le χ i
  have b2 := bit_le χ j
  have b3 := bit_le χ (st i)
  have b4 := bit_le χ (st j)
  have hi' : bit χ (st i) = (s + χ.order) % 2 := by omega
  have f1 := (rowfacts hω hM hP hs' hi).2 j
  have f2 := (rowfacts hω hM hP (i := st i) (s := s + χ.order) (by omega) hi').2 (st j)
  by_cases hj : bit χ j = s % 2
  · rw [f1.2.2.2.2.1 hj, f2.2.2.2.2.1 (by omega)]
  have C := (car_spec hω hM hs' hi).1
  obtain ⟨e1, e2⟩ := (car_spec hω hM (i := st i) (s := s + χ.order) (by omega) hi').2 _ _ (tw_carrier hω hs1 hs2 hi C)
  rw [f1.2.1, f2.2.1, ← e1]
  have r1 := tw_rt hω hs1 hs2 (x := (s + 1, j)) (by show bit χ j = (s + 1) % 2; omega)
  have r2 := tw_lv hω hs1 hs2 (x := (s, i)) hi
  have r3 := tw_lv hω hs1 hs2 (x := (s + 2, i)) (by show bit χ i = (s + 2) % 2; omega)
  have r4 : wv χ ω (s + χ.order + 1) ((car cs χ ω (s + 1) i).1.image (tw χ st)) (car cs χ ω (s + χ.order + 1) (st i)).2 = -wv χ ω (s + 1) (car cs χ ω (s + 1) i).1 (car cs χ ω (s + 1) i).2 := by
    unfold wv
    rw [Finset.sum_image (tw_inj hω hs1 hs2).injOn, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← e2 _ (Finset.mem_image_of_mem _ hx), tw_ta, tw_lv hω hs1 hs2 (C.plc x hx), smul_neg]
    show -((_ : ℝ) • _) = _
    congr 3
    show (car cs χ ω (s + 1) i).2 (x.1 + χ.order - χ.order, st (st x.2)) = _
    rw [Nat.add_sub_cancel, st_st hω hs1 hs2]
  unfold tw at r1 r2 r3
  simp only at r1 r2 r3
  unfold pc
  rw [r4, show s + χ.order + 1 = s + 1 + χ.order by ring, show s + χ.order + 2 = s + 2 + χ.order by ring, r1, r2, r3]
  rw [show Real.cos (ang χ) • (-lv cs χ ω (s, i) + -lv cs χ ω (s + 2, i)) - Real.sin (ang χ) • -wv χ ω (s + 1) (car cs χ ω (s + 1) i).1 (car cs χ ω (s + 1) i).2 =
    -(Real.cos (ang χ) • (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - Real.sin (ang χ) • wv χ ω (s + 1) (car cs χ ω (s + 1) i).1 (car cs χ ω (s + 1) i).2) by module,
    map_neg, map_neg, LinearMap.neg_apply, neg_neg]

include hω hM hP hs1 hs2 in
/-- **the row `R_(k+2)(t + h, i*)` is the row `R_k(t, i)`** -/
theorem row_step {i : B} {s : ℕ} (hs : χ.order ≤ s + 1) (hi : bit χ i = s % 2) (k : ℤ) : rowF cs χ ω (s + χ.order + 1, st i, k + 2) = rowF cs χ ω (s + 1, i, k) := by
  classical
  have h1 := hs1 i
  have b1 := bit_le χ i
  have b3 := bit_le χ (st i)
  have hi' : bit χ (st i) = (s + χ.order) % 2 := by omega
  have C := (car_spec hω hM hs hi).1
  obtain ⟨e1, e2⟩ := (car_spec hω hM (i := st i) (s := s + χ.order) (by omega) hi').2 _ _ (tw_carrier hω hs1 hs2 hi C)
  rw [rowF_eq hP (s := s + χ.order) (by omega) hi', rowF_eq hP hs hi, ← e1]
  have r2 := tw_ray hω hs1 hs2 (x := (s, i)) hi k
  have r3 := tw_ray hω hs1 hs2 (x := (s + 2, i)) (by show bit χ i = (s + 2) % 2; omega) k
  unfold tw at r2 r3
  simp only at r2 r3
  rw [r2, show s + χ.order + 2 = s + 2 + χ.order by ring, r3]
  have hinv : Function.Involutive st := fun j => st_st hω hs1 hs2 j
  have q1 : ∑ j, P (st i) j • Finsupp.single (ray cs χ ω (s + χ.order + 1, j) (k + 2)) (1 : ℝ) = ∑ j, P i j • Finsupp.single (ray cs χ ω (s + 1, j) k) (1 : ℝ) := by
    rw [← Equiv.sum_comp (hinv.toPerm st)]
    refine Finset.sum_congr rfl fun j _ => ?_
    show P (st i) (st j) • Finsupp.single (ray cs χ ω (s + χ.order + 1, st j) (k + 2)) (1 : ℝ) = _
    rw [P_star hω hM hP hs1 hs2]
    have b2 := bit_le χ j
    by_cases hj : bit χ j = s % 2
    · rw [((rowfacts hω hM hP hs hi).2 j).2.2.2.2.1 hj, zero_smul, zero_smul]
    · have r1 := tw_ray hω hs1 hs2 (x := (s + 1, j)) (by show bit χ j = (s + 1) % 2; omega) k
      unfold tw at r1
      simp only at r1
      rw [show s + χ.order + 1 = s + 1 + χ.order by ring, r1]
  have q2 : ∑ x ∈ (car cs χ ω (s + 1) i).1.image (tw χ st), rr χ (s + χ.order + 1) (car cs χ ω (s + χ.order + 1) (st i)).2 x • Finsupp.single (ray cs χ ω x (k + 2 - 1)) (1 : ℝ) =
      ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x • Finsupp.single (ray cs χ ω x (k - 1)) (1 : ℝ) := by
    rw [Finset.sum_image (tw_inj hω hs1 hs2).injOn]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [show k + 2 - 1 = k - 1 + 2 by ring, tw_ray hω hs1 hs2 (C.plc x hx)]
    congr 1
    unfold rr
    rw [← e2 _ (Finset.mem_image_of_mem _ hx), tw_ta]
    show Real.sin (ang χ) * (car cs χ ω (s + 1) i).2 (x.1 + χ.order - χ.order, st (st x.2)) / _ = _
    rw [Nat.add_sub_cancel, st_st hω hs1 hs2]
  rw [q1, q2]

end Star

theorem row_phase (t : ℕ) (i : B) (k : ℤ) (m : ℕ) : rowF cs χ ω (t, i, k + 2 * ((χ.order : ℤ) + 2) * m) = rowF cs χ ω (t, i, k) := by
  have h2 : ∀ (x : ℕ × B) (k : ℤ), ray cs χ ω x (k + 2 * ((χ.order : ℤ) + 2) * m) = ray cs χ ω x k := by
    intro x
    induction m with
    | zero => intro k; simp
    | succ a ih => intro k; rw [show k + 2 * ((χ.order : ℤ) + 2) * ((a + 1 : ℕ) : ℤ) = k + 2 * ((χ.order : ℤ) + 2) * a + 2 * ((χ.order : ℤ) + 2) by push_cast; ring, ray_phase, ih]
  unfold rowF
  simp only [h2, show k + 2 * ((χ.order : ℤ) + 2) * m - 1 = k - 1 + 2 * ((χ.order : ℤ) + 2) * m by ring]

include hω hM in
/-- each row is a row of the phase `0` or `1` -/
theorem row_01 {ρ : ℕ × B × ℤ} (h : IsRow χ ρ) : ∃ ρ', IsRow χ ρ' ∧ ρ'.2.2 ∈ ({0, 1} : Set ℤ) ∧ rowF cs χ ω ρ' = rowF cs χ ω ρ := by
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have key : ∀ (n : ℕ) (s : ℕ) (i : B) (k : ℤ), χ.order ≤ s + 1 → bit χ i = s % 2 → (k = -2 * n ∨ k = -2 * n + 1) →
      ∃ ρ', IsRow χ ρ' ∧ ρ'.2.2 ∈ ({0, 1} : Set ℤ) ∧ rowF cs χ ω ρ' = rowF cs χ ω (s + 1, i, k) := by
    intro n
    induction n with
    | zero =>
      intro s i k hs hi hk
      refine ⟨(s + 1, i, k), ⟨hs, by show bit χ i ≠ (s + 1) % 2; omega⟩, ?_, rfl⟩
      rcases hk with rfl | rfl <;> simp
    | succ n ih =>
      intro s i k hs hi hk
      have h1 := hs1 i
      have b1 := bit_le χ i
      have b3 := bit_le χ (st i)
      obtain ⟨ρ', g1, g2, g3⟩ := ih (s + χ.order) (st i) (k + 2) (by omega) (by omega) (by push_cast at hk; omega)
      exact ⟨ρ', g1, g2, g3.trans (row_step hω hM hP hs1 hs2 hs hi k)⟩
  obtain ⟨s, e, hs, hi⟩ := isRow_iff h
  set k := ρ.2.2 with hk
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k ≤ m := ⟨k.toNat, Int.self_le_toNat k⟩
  have hm' : k ≤ 2 * (((χ.order : ℤ) + 2) * m) := by nlinarith [Int.natCast_nonneg χ.order, Int.natCast_nonneg m]
  obtain ⟨M', hM'⟩ : ∃ M' : ℤ, M' = ((χ.order : ℤ) + 2) * m := ⟨_, rfl⟩
  rw [← hM'] at hm'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k - 2 * M' = -2 * n ∨ k - 2 * M' = -2 * n + 1 := ⟨((2 * M' - k + 1) / 2).toNat, by omega⟩
  obtain ⟨ρ', g1, g2, g3⟩ := key n s ρ.2.1 (k - 2 * M') hs hi hn
  refine ⟨ρ', g1, g2, g3.trans ?_⟩
  rw [e, ← row_phase (s + 1) ρ.2.1 (k - 2 * M') m]
  congr 3
  rw [hM']; ring

include hω hM in
/-- **rows of the phases `0` and `1` are enough** -/
theorem cert_01 {K : Set ℤ} {a b : (B →₀ ℝ) × (B →₀ ℝ)} (hc : Cert cs χ ω K a b) : Cert cs χ ω {0, 1} a b := by
  obtain ⟨S, c, h1, h2, h3, h4⟩ := hc
  choose! r g1 g2 g3 using fun ρ (h : IsRow χ ρ) => row_01 (cs := cs) (χ := χ) hω hM h
  refine cert_family S c r h2 h3 (fun ρ hρ => ⟨g1 ρ (h1 ρ hρ).1, g2 ρ (h1 ρ hρ).1⟩) fun w ha hb => ?_
  rw [Finset.sum_congr rfl fun ρ hρ => by rw [g3 ρ (h1 ρ hρ).1]]
  exact h4 w ha hb

/-! ## Spectral radius at least `2` -/

/-- a left vector `w ≥ 0`, `w ≠ 0` with `w N ≥ 2 w` for a nonnegative matrix of spectral radius at least `2` (no theorem of Perron and Frobenius is used) -/
theorem left_vec {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) (hρ : 2 ≤ spectralRadius ℂ (N.map (algebraMap ℝ ℂ))) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ ∀ j, 2 * w j ≤ ∑ i, w i * N i j := by
  set A := N.map (algebraMap ℝ ℂ) with hA
  obtain ⟨μ, hμ, h2⟩ : ∃ μ ∈ spectrum ℂ A, (2 : ℝ) ≤ ‖μ‖ := by
    by_contra hn
    have hn' : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 2 := fun μ hμ => not_le.1 fun h => hn ⟨μ, hμ, h⟩
    have hf : (spectrum ℂ A).Finite := Matrix.finite_spectrum A
    have h3 : spectralRadius ℂ A ≤ hf.toFinset.sup fun μ => (‖μ‖₊ : ENNReal) := by
      rw [spectralRadius_eq_of_unital]
      exact iSup₂_le fun μ hμ => Finset.le_sup (f := fun μ : ℂ => (‖μ‖₊ : ENNReal)) (hf.mem_toFinset.2 hμ)
    have h4 : (hf.toFinset.sup fun μ => (‖μ‖₊ : ENNReal)) < 2 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro μ hμ
      have := hn' μ (hf.mem_toFinset.1 hμ)
      have h5 : ‖μ‖₊ < 2 := by rw [← NNReal.coe_lt_coe]; simpa using this
      exact_mod_cast h5
    exact absurd (hρ.trans h3) (not_le.2 h4)
  have hd : (algebraMap ℂ (Matrix ι ι ℂ) μ - A).det = 0 := by
    by_contra hd
    exact (spectrum.mem_iff.1 hμ) ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
  obtain ⟨z, hz, hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  have e : ∀ j, μ * z j = ∑ i, z i * (N i j : ℂ) := fun j => by
    have h3 := congrFun hz' j
    rw [Matrix.vecMul_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul] at h3
    rw [h3]; rfl
  refine ⟨fun i => ‖z i‖, fun i => norm_nonneg _, ?_, fun j => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    exact ⟨i, norm_pos_iff.2 hi⟩
  · calc 2 * ‖z j‖ ≤ ‖μ‖ * ‖z j‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖∑ i, z i * (N i j : ℂ)‖ := by rw [← norm_mul, e]
      _ ≤ ∑ i, ‖z i * (N i j : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i, ‖z i‖ * N i j := Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i j)]

theorem per_step (f : ℤ → ℝ) (K : ℕ) (hf : ∀ k, f (k + K) = f k) (c : ℤ) : ∑ k ∈ Finset.range K, f (k + (c + 1)) = ∑ k ∈ Finset.range K, f (k + c) := by
  have e1 := Finset.sum_range_succ (fun k : ℕ => f (k + c)) K
  rw [Finset.sum_range_succ' (fun k : ℕ => f (k + c)) K] at e1
  have e2 : f ((K : ℕ) + c) = f ((0 : ℕ) + c) := by rw [show ((K : ℕ) : ℤ) + c = c + K by ring, hf]; simp
  have e3 : ∀ k : ℕ, f (((k + 1 : ℕ) : ℤ) + c) = f (k + (c + 1)) := fun k => by congr 1; push_cast; ring
  simp only [e3] at e1
  linarith

/-- a sum over one period -/
theorem per_sum (f : ℤ → ℝ) (K : ℕ) (hf : ∀ k, f (k + K) = f k) (c : ℤ) : ∑ k ∈ Finset.range K, f (k + c) = ∑ k ∈ Finset.range K, f k := by
  induction c using Int.induction_on with
  | zero => simp
  | succ c ih => rw [per_step f K hf, ih]
  | pred c ih => rw [← ih, ← per_step f K hf (-(c : ℤ) - 1)]; simp only [sub_add_cancel]

/-- the sum of the coefficients of `w` over all rays of the node `j` -/
noncomputable def EE (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (w : (B →₀ ℝ) × (B →₀ ℝ)) (j : B) : ℝ :=
  ∑ m ∈ Finset.range χ.order, ∑ k ∈ Finset.range (2 * (χ.order + 2)), dl cs χ ω w (bit χ j + 2 * m, j) k

theorem EE_eq (w : (B →₀ ℝ) × (B →₀ ℝ)) {q : ℕ} {j : B} (hq : bit χ j = q % 2) (c : ℤ) :
    ∑ m ∈ Finset.range χ.order, ∑ k ∈ Finset.range (2 * (χ.order + 2)), dl cs χ ω w (q + 2 * m, j) (k + c) = EE cs χ ω w j := by
  have h1 : ∀ (q : ℕ) (c : ℤ), ∑ k ∈ Finset.range (2 * (χ.order + 2)), dl cs χ ω w (q, j) (k + c) = ∑ k ∈ Finset.range (2 * (χ.order + 2)), dl cs χ ω w (q, j) k := fun q c =>
    per_sum (fun k => dl cs χ ω w (q, j) k) _ (fun k => by
      show dl cs χ ω w (q, j) (k + ((2 * (χ.order + 2) : ℕ) : ℤ)) = _
      unfold dl; rw [show k + ((2 * (χ.order + 2) : ℕ) : ℤ) = k + 2 * ((χ.order : ℤ) + 2) by push_cast; ring, ray_phase]) c
  set S : ℕ → ℝ := fun q => ∑ k ∈ Finset.range (2 * (χ.order + 2)), dl cs χ ω w (q, j) k with hS
  have h2 : ∀ q, S (q + 2 * χ.order) = S q := fun q => by
    rw [hS]; simp only
    rw [← h1 q (2 * χ.order)]
    exact Finset.sum_congr rfl fun k _ => by unfold dl; rw [ray_turn]
  have h3 : ∀ q, ∑ m ∈ Finset.range χ.order, S (q + 2 + 2 * m) = ∑ m ∈ Finset.range χ.order, S (q + 2 * m) := fun q => by
    have e1 := Finset.sum_range_succ (fun m => S (q + 2 * m)) χ.order
    rw [Finset.sum_range_succ' (fun m => S (q + 2 * m)) χ.order, h2 q] at e1
    simp only [show ∀ m, q + 2 * (m + 1) = q + 2 + 2 * m from fun m => by ring] at e1
    simp only [mul_zero, add_zero] at e1
    linarith
  have h4 : ∀ a, ∑ m ∈ Finset.range χ.order, S (bit χ j + 2 * a + 2 * m) = ∑ m ∈ Finset.range χ.order, S (bit χ j + 2 * m) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => rw [show bit χ j + 2 * (a + 1) = bit χ j + 2 * a + 2 by ring, h3, ih]
  rw [Finset.sum_congr rfl fun m _ => h1 (q + 2 * m) c]
  have hb := bit_le χ j
  obtain ⟨a, rfl⟩ : ∃ a, q = bit χ j + 2 * a := ⟨q / 2, by omega⟩
  exact h4 a

include hω hM hN in
/-- **if the spectral radius of `N(W)` is at least `2`, each pair of vectors has a certificate** -/
theorem cert_of_rho (hρ : 2 ≤ spectralRadius ℂ (N.map (algebraMap ℝ ℂ))) (a b : (B →₀ ℝ) × (B →₀ ℝ)) : Cert cs χ ω {0, 1} a b := by
  classical
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  have n0 := ((unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN).2.1
  obtain ⟨w, w0, ⟨i₀, w1⟩, w2⟩ := left_vec n0 hρ
  choose s₀ h1 h2 h3 using first cs χ hM
  have ho := ord_pos cs χ
  refine cert_01 hω hM (K := Set.univ) (cert_family ((Finset.univ : Finset B) ×ˢ (Finset.range χ.order ×ˢ Finset.range (2 * (χ.order + 2)))) (fun y => w y.1)
    (fun y => (s₀ y.1 + 2 * y.2.1 + 1, y.1, (y.2.2 : ℤ))) (fun y _ => w0 _) ⟨(i₀, 0, 0), by simp; omega, w1⟩ (fun y _ => ?_) fun v _ _ => ?_)
  · have := h1 y.1; have := h3 y.1; have := bit_le χ y.1
    exact ⟨⟨by show χ.order ≤ s₀ y.1 + 2 * y.2.1 + 1; omega, by show bit χ y.1 ≠ (s₀ y.1 + 2 * y.2.1 + 1) % 2; omega⟩, trivial⟩
  rw [sum_ap, Finset.sum_product]
  simp only [Finset.sum_product, Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  set E := EE cs χ ω v with hE
  have E0 : ∀ j, 0 ≤ E j := fun j => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => dl_nonneg _ _ _
  have key : ∀ i, ∑ m ∈ Finset.range χ.order, ∑ k ∈ Finset.range (2 * (χ.order + 2)), rowF cs χ ω (s₀ i + 2 * m + 1, i, (k : ℤ)) v = 2 * E i - (N *ᵥ E) i := by
    intro i
    have b1 := bit_le χ i
    have hi := h1 i
    have hs := h3 i
    have C := (car_spec hω hM hs hi).1
    have r1 : ∀ (m k : ℕ), rowF cs χ ω (s₀ i + 2 * m + 1, i, (k : ℤ)) v = dl cs χ ω v (s₀ i + 2 * m, i) (k + 0) + dl cs χ ω v (s₀ i + 2 + 2 * m, i) (k + 0) -
        ∑ j, P i j * dl cs χ ω v (s₀ i + 1 + 2 * m, j) (k + 0) -
        ∑ x ∈ (car cs χ ω (s₀ i + 1) i).1, rr χ (s₀ i + 1) (car cs χ ω (s₀ i + 1) i).2 x * dl cs χ ω v (x.1 + 2 * m, x.2) (k + (-1)) := by
      intro m k
      rw [rowF_eq hP (s := s₀ i + 2 * m) (by omega) (by omega)]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, sum_ap, Finsupp.smul_apply, smul_eq_mul]
      have q := (later (A := ℝ) hω hM hi (h2 i) hs C m (car_spec hω hM (i := i) (s := s₀ i + 2 * m) (by omega) (by omega)).1).2.2 fun x => dl cs χ ω v x ((k : ℤ) - 1)
      simp only [smul_eq_mul] at q
      unfold dl at q ⊢
      rw [q, add_zero, show s₀ i + 2 * m + 2 = s₀ i + 2 + 2 * m by ring, show s₀ i + 2 * m + 1 = s₀ i + 1 + 2 * m by ring]
      rfl
    simp only [r1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [EE_eq v (q := s₀ i) hi 0, EE_eq v (q := s₀ i + 2) (by omega) 0, N_mul hω hM hP hN hs hi E]
    have t1 : ∑ m ∈ Finset.range χ.order, ∑ k ∈ Finset.range (2 * (χ.order + 2)), ∑ j, P i j * dl cs χ ω v (s₀ i + 1 + 2 * m, j) ((k : ℤ) + 0) = ∑ j, P i j * E j := by
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [← Finset.mul_sum]
      by_cases hj : bit χ j = s₀ i % 2
      · rw [((rowfacts hω hM hP hs hi).2 j).2.2.2.2.1 hj, zero_mul, zero_mul]
      · have := bit_le χ j
        rw [EE_eq v (q := s₀ i + 1) (by omega) 0]
    have t2 : ∑ m ∈ Finset.range χ.order, ∑ k ∈ Finset.range (2 * (χ.order + 2)), ∑ x ∈ (car cs χ ω (s₀ i + 1) i).1,
        rr χ (s₀ i + 1) (car cs χ ω (s₀ i + 1) i).2 x * dl cs χ ω v (x.1 + 2 * m, x.2) ((k : ℤ) + (-1)) =
        ∑ x ∈ (car cs χ ω (s₀ i + 1) i).1, rr χ (s₀ i + 1) (car cs χ ω (s₀ i + 1) i).2 x * E x.2 := by
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [← Finset.mul_sum]
      rw [EE_eq v (q := x.1) (C.plc x hx) (-1)]
    rw [t1, t2]
    ring
  rw [Finset.sum_congr rfl fun i _ => by rw [key i]]
  have e : ∑ i, w i * (2 * E i - (N *ᵥ E) i) = ∑ j, (2 * w j - ∑ i, w i * N i j) * E j := by
    have e1 : ∑ i, w i * (N *ᵥ E) i = ∑ j, (∑ i, w i * N i j) * E j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, e1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (by linarith [w2 j]) (E0 j)

end PartD

section PartE
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Lemma 1: the products of roots and vectors of places -/

open FANPERRON (Gam)

theorem Gam_def (i j : B) : Gam M i j = if i = j then 0 else -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) := rfl

theorem Gam_same {i j : B} (h : bit χ i = bit χ j) : Gam M i j = 0 := by
  rw [Gam_def]
  by_cases hij : i = j
  · rw [if_pos hij]
  · have hb := bit_le χ j
    have hc : χ.colour i = χ.colour j := by rw [(col_iff cs χ i (bit χ j)).2 (by omega), (col_iff cs χ j (bit χ j)).2 (by omega)]
    rw [if_neg hij, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij hc]; ring

include hω in
/-- the mesh -/
theorem mesh {s : ℕ} {i : B} (hi : bit χ i = s % 2) : lv cs χ ω (s, i) + lv cs χ ω (s + 2, i) = ∑ j, Gam M i j • lv cs χ ω (s + 1, j) := by
  rw [frame (cs := cs) (χ := χ) hω (s + 1) (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i))]
  exact Finset.sum_congr rfl fun j _ => by rw [up_eq hω hi]; rfl

include hω in
/-- the product at two consecutive times is `0` -/
theorem next_zero {t : ℕ} {i j : B} (hi : bit χ i = t % 2) (hj : bit χ j = (t + 1) % 2) : ⟪rt cs χ (t, i), lv cs χ ω (t + 1, j)⟫ = 0 := by
  have h3 : lv cs χ ω (t + 2, i) = lv cs χ ω (t + 1, i) := by
    unfold lv; rw [show t + 2 = (t + 1) + 1 from rfl, xw_succ, cl_ne cs χ hω (show bit χ i ≠ (t + 1) % 2 by omega)]
  rw [antisym cs χ hω (p := t) (q := t + 1) hi hj, h3, pr_same cs χ hω, if_neg fun h => by rw [h] at hj; omega, neg_zero]

include hω in
/-- **Lemma 1**, with `δ = n + 1` -/
theorem ham (t : ℕ) {i : B} (hi : bit χ i = t % 2) (n : ℕ) : ∀ j, bit χ j = (t + n + 1) % 2 →
    ⟪rt cs χ (t, i), lv cs χ ω (t + n + 1, j)⟫ = -(Polynomial.aeval (Gam M) (Polynomial.Chebyshev.S ℝ ((n : ℤ) - 1))) j i := by
  have key : ∀ n : ℕ, (∀ j, bit χ j = (t + n + 1) % 2 → ⟪rt cs χ (t, i), lv cs χ ω (t + n + 1, j)⟫ = -(Polynomial.aeval (Gam M) (Polynomial.Chebyshev.S ℝ ((n : ℤ) - 1))) j i) ∧
      ∀ j, bit χ j = (t + (n + 1) + 1) % 2 → ⟪rt cs χ (t, i), lv cs χ ω (t + (n + 1) + 1, j)⟫ = -(Polynomial.aeval (Gam M) (Polynomial.Chebyshev.S ℝ (((n + 1 : ℕ) : ℤ) - 1))) j i := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro j hj
        rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, Polynomial.Chebyshev.S_neg_one, map_zero, Matrix.zero_apply, neg_zero]
        exact next_zero hω hi hj
      · intro j hj
        rw [show ((0 + 1 : ℕ) : ℤ) - 1 = 0 by norm_num, Polynomial.Chebyshev.S_zero, map_one]
        have e := antisym cs χ hω (p := t) (q := t + 2) (i := i) (j := j) hi (by omega)
        rw [pr_same cs χ hω] at e
        rw [show t + (0 + 1) + 1 = t + 2 by ring, e, Matrix.one_apply]
    | succ n ih =>
      refine ⟨ih.2, fun j hj => ?_⟩
      have m1 := mesh hω (cs := cs) (χ := χ) (s := t + n + 1) (i := j) (by omega)
      have m2 := congrArg (fun v => ⟪rt cs χ (t, i), v⟫) m1
      simp only [map_add, map_sum, map_smul, smul_eq_mul] at m2
      rw [ih.1 j (by omega)] at m2
      have m3 : ∑ l, Gam M j l * ⟪rt cs χ (t, i), lv cs χ ω (t + n + 1 + 1, l)⟫ = -(Gam M * Polynomial.aeval (Gam M) (Polynomial.Chebyshev.S ℝ (((n + 1 : ℕ) : ℤ) - 1))) j i := by
        rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : bit χ l = bit χ j
        · rw [Gam_same hl.symm, zero_mul, zero_mul, neg_zero]
        · have b1 := bit_le χ l; have b2 := bit_le χ j
          have := ih.2 l (by omega)
          rw [show t + n + 1 + 1 = t + (n + 1) + 1 by ring, this, mul_neg]
      rw [m3] at m2
      have e1 : ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 2 := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 1 := by push_cast; ring
      rw [e1, Polynomial.Chebyshev.S_add_two, map_sub, map_mul, Polynomial.aeval_X, Matrix.sub_apply, ← e2, show t + (n + 1 + 1) + 1 = t + n + 1 + 2 by ring]
      linarith
  exact (key n).1

theorem Gam_ne (χ : Bicolouring cs) {i j : B} : Gam M i j ≠ 0 ↔ i ≠ j ∧ M i j ≠ 2 := by
  constructor
  · intro h
    refine ⟨fun h' => h (by rw [Gam_def, if_pos h']), fun h' => h ?_⟩
    rw [Gam_def]
    split_ifs
    · rfl
    · rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h']; simp
  · rintro ⟨h1, h2⟩ h
    have h3 : bit χ i ≠ bit χ j := fun h' => h2 (by
      have hb := bit_le χ j
      exact F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h1 (by rw [(col_iff cs χ i (bit χ j)).2 (by omega), (col_iff cs χ j (bit χ j)).2 (by omega)]))
    rw [Gam_def, if_neg h1, F16.Glue.geometricForm_simpleRoot_simpleRoot] at h
    have h4 := F16.Glue.coxeterMatrix_ne_zero cs i j
    have h5 : M i j ≠ 1 := M.off_diagonal i j h1
    have h7 : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (show 3 ≤ M i j by omega)
    have h10 : 0 < Real.pi / M i j := div_pos Real.pi_pos (by linarith)
    have h11 : Real.pi / M i j < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
    have h8 : 0 < Real.cos (Real.pi / M i j) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h11⟩
    linarith

include hω in

theorem o1_three {t : ℕ} {i j : B} (hh : 4 ≤ χ.order) (hi : bit χ i = t % 2) (hj : bit χ j = (t + 1) % 2) : O1Pair cs χ ω (t, i) (t + 3, j) 3 ↔ i ≠ j ∧ M i j ≠ 2 := by
  have h1 := ham hω t hi 2 j (by omega)
  rw [show (((2 : ℕ) : ℤ) - 1) = 1 by norm_num, Polynomial.Chebyshev.S_one, Polynomial.aeval_X, show t + 2 + 1 = t + 3 by ring] at h1
  have h2 : Gam M j i ≠ 0 ↔ i ≠ j ∧ M i j ≠ 2 := by rw [Gam_ne χ, M.symmetric, ne_comm]
  rw [← h2]
  constructor
  · intro h h3; exact h.2.2.2.2.2 (by rw [h1, h3, neg_zero])
  · intro h; exact ⟨hi, by dsimp only; omega, rfl, le_rfl, hh, by rw [h1]; exact neg_ne_zero.2 h⟩

end PartE

section PartG
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

/-! ## The vectors `ζ^n g ω_i` are the rays of the fan `Xi` (up to the factor `2`) -/

include hω hM hk in
theorem fan : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk

theorem zL_zpw (n : ℤ) (v : B →₀ ℝ) : zL χ n v = zpw χ n (v, 0) := by
  rw [zL_apply]; unfold zpw ang; ext <;> simp

include hω hM hk in
/-- a place of the window `[0, h + 1]` in the second copy -/
theorem place_ray {q : ℕ} {i : B} (hq : q ≤ χ.order + 1) (hi : bit χ i = q % 2) :
    ({(⟨true, ⟨lab cs χ (q / 2) i, xv χ (lab cs χ (q / 2) i)⟩⟩ : XiVtx B)} : Finset (XiVtx B)) ∈ Xi cs χ ω k ∧
      zL χ (q + 1 : ℕ) (lv cs χ ω (q, i)) = (2 : ℝ) • xiRay χ k ⟨true, ⟨lab cs χ (q / 2) i, xv χ (lab cs χ (q / 2) i)⟩⟩ := by
  classical
  have h2 : 2 * (q / 2) + bit χ i = q := by omega
  have hg : ({lab cs χ (q / 2) i} : Finset (B →₀ ℝ)) ∈ gammaC χ := FANPOLY.mem_gam cs χ (fun a ha => by rw [Finset.mem_singleton.1 ha]; exact lab_ap cs χ hM _ i (by omega))
    fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  refine ⟨(fan hω hM hk).1.2 _ (joint_mem cs χ hM hω hk hg) _ ?_, ?_⟩
  · exact Finset.singleton_subset_iff.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_singleton_self _, rfl⟩))
  · rw [ray_lab cs χ hM hω hk true (q / 2) i (by omega), smul_smul, h2, zL_zpw]
    unfold lv
    rw [wt_xw cs χ (l := q) hi]
    norm_num

include hω hM hk in
/-- the labels and the group elements of a face -/
theorem face_data {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : ∃ (C : Bool → Finset (B →₀ ℝ)) (g : Bool → W), (∀ b, IsCluster χ (C b)) ∧
    (∀ v ∈ c, v.vtx.root ∈ C v.half ∧ v.vtx.pt = ϱ (g v.half) (xv χ v.vtx.root)) ∧
    ∀ a ∈ C false, ∀ b ∈ C true, mixedAdj cs χ ω k ⟨a, ϱ (g false) (xv χ a)⟩ ⟨b, ϱ (g true) (xv χ b)⟩ := by
  classical
  obtain ⟨f, hf, hcf⟩ := facet_cover cs χ (fan hω hM hk) c hc
  obtain ⟨C, D, hC, hD, u, r, hr, rfl⟩ := (F79.Facets.mem_facets_xi_iff cs χ ω k f).1 hf
  refine ⟨fun b => if b then D else C, fun b => if b then u * r else u, fun b => by cases b <;> simpa, fun v hv => ?_, fun a ha b hb => ?_⟩
  · rcases Finset.mem_union.1 (hcf hv) with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h; exact ⟨by simpa using hx, by simp⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h; exact ⟨by simpa using hx, by simp⟩
  · simp only [Bool.false_eq_true, if_false, if_true] at ha hb ⊢
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact (F76.OneSheet.mixedAdj_act cs χ ω k u a b _ _).2 (hr a ha b hb)

theorem Rm_zL (n m : ℤ) (g : W) (v : B →₀ ℝ) : zwL cs χ n g (zL χ m v) = zL χ (n + m) (ϱ g v) := by
  show zpw χ n (wmul cs g (zL χ m v)) = _
  rw [zL_zpw, zL_zpw, wmul_zpw, ← zpw_add]
  congr 1; unfold wmul; simp

theorem zpw_mfull (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ ((m * (2 * (χ.order + 2)) : ℕ) : ℤ) z = z := by
  induction m generalizing z with
  | zero => simp [zpw_zero]
  | succ m ih => rw [show (((m + 1) * (2 * (χ.order + 2)) : ℕ) : ℤ) = ((m * (2 * (χ.order + 2)) : ℕ) : ℤ) + ((2 * (χ.order + 2) : ℕ) : ℤ) by push_cast; ring, zpw_add, zpw_full, ih]

theorem zmul_smul (r : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zmul χ (r • z) = r • zmul χ z := by rw [← zpw_one, zpw_smul]

include hω hM hk in
theorem ray_fwd {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) : ∃ (n : ℤ) (g : W) (i : B), (2 : ℝ) • xiRay χ k v = zL χ n (ϱ g (ω i)) := by
  obtain ⟨C, g, h1, h2, -⟩ := face_data hω hM hk hv
  obtain ⟨h3, h4⟩ := h2 v (Finset.mem_singleton_self v)
  have h5 : v.vtx.root ∈ aPos cs := ((F44.Bridge.mem_gammaC_iff χ _).1 (h1 v.half).1).1 h3
  obtain ⟨⟨t, i⟩, ht, hi, hr⟩ := rt_surj cs χ hω hM h5
  have hi' : bit χ i = t % 2 := hi
  have hl : lab cs χ (t / 2) i = v.vtx.root := by rw [← hr]; exact rt_lab cs χ hω hi'
  have h6 : 2 * (t / 2) + bit χ i ≤ χ.order + 1 := by have : t ≤ χ.order + 1 := ht; omega
  have h7 := ray_lab cs χ hM hω hk v.half (t / 2) i h6
  have h8 : xiRay χ k v = wmul cs (g v.half) (xiRay χ k ⟨v.half, ⟨lab cs χ (t / 2) i, xv χ (lab cs χ (t / 2) i)⟩⟩) := by
    have e : xiAngle χ k ⟨v.half, ⟨lab cs χ (t / 2) i, xv χ (lab cs χ (t / 2) i)⟩⟩ = xiAngle χ k v := by unfold xiAngle; simp only [hl]
    unfold xiRay wmul
    rw [e]
    simp only [hl, map_smul, ← h4]
  refine ⟨((2 * (t / 2) + bit χ i + (if v.half then 1 else 0) : ℕ) : ℤ), g v.half * xw cs χ t, i, ?_⟩
  rw [h8, h7, F16.Glue.geometricRepresentation_mul_apply, ← wt_xw cs χ hi']
  have h9 := Rm_zL (cs := cs) (χ := χ) 0 ((2 * (t / 2) + bit χ i + (if v.half then 1 else 0) : ℕ) : ℤ) (g v.half) (wt cs χ ω (t / 2) i)
  rw [zero_add] at h9
  rw [← h9]
  show _ = zpw χ 0 (wmul cs (g v.half) (zpw χ _ (_, 0)))
  rw [zpw_zero]
  unfold wmul
  ext <;> simp

include hω hM hk in
theorem ray_zeta {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) : ∃ v', {v'} ∈ Xi cs χ ω k ∧ xiRay χ k v' = zmul χ (xiRay χ k v) := by
  classical
  have h1 := Xi_zeta cs hM χ hω k hk hv
  rw [Finset.image_singleton] at h1
  refine ⟨_, h1, ?_⟩
  obtain ⟨b, x⟩ := v
  cases b with
  | false => exact ray_true χ k x
  | true =>
    refine ray_R0 cs χ k hk ?_
    obtain ⟨f, hf, hcf⟩ := facet_cover cs χ (fan hω hM hk) _ hv
    rw [F76.XiBase.facets_xi] at hf
    unfold xiFacets at hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    rcases Finset.mem_union.1 (hcf (Finset.mem_singleton_self _)) with h | h
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h; cases e
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h; cases e
      exact cpf_face_subset_verts cs χ _ (Finset.mem_filter.1 h4).1 hy

theorem ray_act (g : W) {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) : ∃ v', {v'} ∈ Xi cs χ ω k ∧ xiRay χ k v' = wmul cs g (xiRay χ k v) := by
  classical
  have h1 := ROTCM.Xi_act cs χ ω k g hv
  rw [Finset.image_singleton] at h1
  refine ⟨_, h1, ?_⟩
  unfold xiRay wmul
  simp only [map_smul]
  rfl

include hω hM hk in
theorem ray_bwd (n : ℤ) (g : W) (i : B) : ∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = zL χ n (ϱ g (ω i)) := by
  have hbi := bit_le χ i
  have up : ∀ (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = z) → ∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = zpw χ (m : ℤ) z := by
    intro m
    induction m with
    | zero => intro z h; rw [Nat.cast_zero, zpw_zero]; exact h
    | succ m ih =>
      intro z h
      obtain ⟨v, h1, h2⟩ := ih z h
      obtain ⟨v', h3, h4⟩ := ray_zeta hω hM hk h1
      exact ⟨v', h3, by rw [h4, ← zmul_smul, h2, ← zpw_one, ← zpw_add]; congr 1; push_cast; ring⟩
  have act : ∀ (g : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), (∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = z) → ∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = wmul cs g z := by
    rintro g z ⟨v, h1, rfl⟩
    obtain ⟨v', h3, h4⟩ := ray_act g h1
    exact ⟨v', h3, by rw [h4]; unfold wmul; ext <;> simp⟩
  obtain ⟨h1, h2⟩ := place_ray hω hM hk (q := bit χ i) (i := i) (by omega) (by omega)
  have h3 : ((n - (bit χ i + 1 : ℕ) + (n - (bit χ i + 1 : ℕ)).natAbs * (2 * (χ.order + 2) : ℕ)).toNat : ℤ) = (n - (bit χ i + 1 : ℕ)) + (((n - (bit χ i + 1 : ℕ)).natAbs * (2 * (χ.order + 2)) : ℕ) : ℤ) := by
    generalize n - ((bit χ i + 1 : ℕ) : ℤ) = r
    rw [Int.toNat_of_nonneg]
    · push_cast; ring
    · have h1 : -(r.natAbs : ℤ) ≤ r := by omega
      have h2 : (r.natAbs : ℤ) ≤ r.natAbs * (2 * (χ.order + 2) : ℕ) := by
        have : r.natAbs * 1 ≤ r.natAbs * (2 * (χ.order + 2)) := Nat.mul_le_mul_left _ (by omega)
        exact_mod_cast (by omega : r.natAbs ≤ r.natAbs * (2 * (χ.order + 2)))
      linarith
  obtain ⟨v, h4, h5⟩ := up _ _ (act (g * (xw cs χ (bit χ i))⁻¹) _ ⟨_, h1, h2.symm⟩)
  refine ⟨v, h4, ?_⟩
  rw [h5, h3, zpw_add, zpw_mfull]
  have h6 := Rm_zL (cs := cs) (χ := χ) (n - (bit χ i + 1 : ℕ)) (bit χ i + 1 : ℕ) (g * (xw cs χ (bit χ i))⁻¹) (lv cs χ ω (bit χ i, i))
  rw [sub_add_cancel] at h6
  refine Eq.trans ?_ (h6.trans ?_)
  · rfl
  · unfold lv
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]

end PartG

section Unit
open FANPERRON (Gam)

theorem unitProof_FANROWCERT : UNIT_FANROWCERT := by
  intro B W _ _ M _ _ cs hM χ ω hω N hN
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  have ho := ord_two cs χ hω hM
  -- a row at the time `t` as a row at the time `s + 1`
  have hs : ∀ {t : ℕ} {i : B} {k : ℤ}, IsRow χ (t, i, k) → ∃ s, t = s + 1 ∧ χ.order ≤ s + 1 ∧ bit χ i = s % 2 := by
    rintro t i k ⟨h1, h2⟩
    dsimp only at h1 h2
    have h3 := bit_le χ i
    exact ⟨t - 1, by omega, by omega, by omega⟩
  refine ⟨⟨fun k hk => ⟨fun v hv => ?_, fun a i h => ?_⟩, rayOf, fun q j k => ?_⟩, P, hP, fun P' h => rowMatrix_unique hω hM h hP, fun i j => ?_, fun t i h => ?_, fun H L t i k h => ?_,
    fun K a b => excluded_of_cert hω hM hN, fun K a b => cert_01 hω hM, cert_of_rho hω hM hN, fun x b f f0 f1 f2 hC => chain hω hM hP f f0 f1 f2 hC,
    fun t i j h1 h2 h3 => ⟨two_rows hω hM hP h1 h2 h3, fun h4 w => two_le hω hM hP h4 h1 h2 h3 w⟩, fun i j hij hG hc => ?_, fun t n i j h1 h2 => ham hω t h1 n j h2,
    fun t i j h1 h2 h3 => o1_three hω h1 h2 h3, O1_of_MS hω hM hN⟩
  · obtain ⟨n, g, i, h⟩ := ray_fwd hω hM hk hv
    exact ⟨i, n, g, h⟩
  · obtain ⟨n, g, rfl⟩ := h
    exact ray_bwd hω hM hk n g i
  · have := ray_time (cs := cs) (χ := χ) (ω := ω) 1 q j k
    rwa [one_mul] at this
  · obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
    have h4 := (rowfacts hω hM hP h3 h1).2 j
    refine ⟨h4.2.2.1, fun h5 => ?_, h4.2.2.2.1⟩
    by_contra h6
    exact h5.ne' (h4.2.2.2.2.2 h6)
  · obtain ⟨s, rfl, h1, h2⟩ := hs h
    refine ⟨(car_spec hω hM h1 h2).1, fun x hx => ?_, fun j => N_eq hω hM hP hN h1 h2 j⟩
    have h3 := (rowfacts hω hM hP h1 h2).1 x hx
    exact ⟨by omega, by omega, rr_pos hω hM h1 h2 x hx⟩
  · obtain ⟨s, rfl, h1, h2⟩ := hs h
    exact slack_row hω hM hP hN h1 h2 k H L
  · have hj : i ≠ j ∧ M i j ≠ 2 := by
      refine (Gam_ne χ).1 fun h => ?_
      rw [h] at hG
      exact absurd hG (not_le.2 (Real.sqrt_pos.2 two_pos))
    have hG' : Real.sqrt 2 ≤ -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) := by rwa [Gam_def, if_neg hij] at hG
    have h1 := half_turn hω hM hP hj hG' (fun t h2 h3 => hc i (Or.inl rfl) t ⟨h2, h3⟩) (fun t h2 h3 => hc j (Or.inr rfl) t ⟨h2, h3⟩)
    exact ⟨h1, fun t h2 h3 => excluded_of_cert hω hM hN (two_rows hω hM hP h2 h3 h1)⟩

end Unit

end FANROWCERT
