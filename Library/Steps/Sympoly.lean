/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanreal
public import Library.Steps.Fancount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SYMPOLY

open F1 F16 F74 FANZETA

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {X : Type} [AddCommGroup X] [Module ℝ X] {ι : Type} [LinearOrder ι]

/-- `G` is a proper face of the convex set `P`: `G ≠ P`, and for some linear function `l` and some number `a` with `l ≤ a` on `P`, `G` is the set of the
points of `P` with `l = a`. (The empty set is a proper face: `l = 0`, `a = 1`.) -/
def IsProperFace (P G : Set X) : Prop :=
  G ≠ P ∧ ∃ (l : X →ₗ[ℝ] ℝ) (a : ℝ), (∀ p ∈ P, l p ≤ a) ∧ G = {p | p ∈ P ∧ l p = a}

/-- `φ` is an isomorphism from the simplicial complex `Φ` onto the boundary complex of the convex polytope `P`, and `P` has the dimension of the space `X`:
`P` is the convex hull of the points `φ v`, `v` a vertex of `Φ`; it spans `X` affinely; `φ` is a bijection from the vertices of `Φ` onto the vertices (extreme
points) of `P`; and a set `c` of vertices of `Φ` is a face of `Φ` if and only if the convex hull of `φ(c)` is a proper face of `P`. -/
def IsBoundaryIso (Φ : Finset (Finset ι)) (φ : ι → X) (P : Set X) : Prop :=
  P = convexHull ℝ (φ '' (F16.verts Φ : Set ι)) ∧ affineSpan ℝ P = ⊤ ∧ Set.InjOn φ (F16.verts Φ : Set ι) ∧ P.extremePoints ℝ = φ '' (F16.verts Φ : Set ι) ∧
    ∀ c : Finset ι, c ⊆ F16.verts Φ → (c ∈ Φ ↔ IsProperFace P (convexHull ℝ (φ '' (c : Set ι))))

/-- The barycentre of the points `φ v`, `v` a vertex of `Φ`. -/
noncomputable def bary (Φ : Finset (Finset ι)) (φ : ι → X) : X := ((F16.verts Φ).card : ℝ)⁻¹ • ∑ v ∈ F16.verts Φ, φ v

/-- The cone over the set `G` with the apex `b`, moved so that the apex is the origin: the vectors `t (p - b)` with `t ≥ 0` and `p ∈ G`, and the vector `0`. -/
def coneOver (b : X) (G : Set X) : Set X := {x | x = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ G, x = t • (p - b)}

end Defs

/-- The map `A` of `X` acts on the points `φ v`, `v` a vertex of the doubled cluster complex, as the map `L` of `V ⊕ iV` acts on the rays: if the ray vector of `v'`
is the image under `L` of the ray vector of `v`, then `A (φ v) = φ v'`. -/
def ActsAs {B W X : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (φ : XiVtx B → X) (L : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) (A : X → X) : Prop :=
  ∀ v v' : XiVtx B, {v} ∈ Xi cs χ ω k → {v'} ∈ Xi cs χ ω k → xiRay χ k v' = L (xiRay χ k v) → A (φ v) = φ v'

/-- Let `W` be a finite irreducible Coxeter group of rank `n`, `D` the doubled cluster complex (`Xi`), `ζ = exp(iπ/(h+2))`. Let `P` be a convex polytope of
dimension `2n` in a real space `X` of dimension `2n`, and `φ` an isomorphism from `D` onto the boundary complex of `P`. Suppose that each `w` in `W`, `ζ²` and the complex
conjugation act on the vertices of `P`, through `φ`, as affine maps `S w`, `Z`, `C` of `X`. Let `b` be the barycentre of the vertices of `P`. Then there is a linear
isomorphism `Θ` from `V ⊕ iV` onto `X` such that (1) for each vertex `v`, `φ v - b` is a positive multiple of the image under `Θ` of the ray vector of `v`; (2) the cones
over the proper faces of `P` with the apex `b` (moved so that `b` is the origin) are exactly the images under `Θ` of the cones of the doubled cluster fan; for each face `c` of
`D` the cone over the face `φ(c)` of `P` is the image of the cone of `c`; (3) `Θ` changes the actions of `W`, `ζ²` and the conjugation on `V ⊕ iV` into the affine maps `S w`,
`Z`, `C`, with `b` as the origin of `X`.

Source. Theorem 6.4 of the paper on the geometry of the doubled cluster fan.

Hand proof. Let P be a polytope with the given symmetries. The affine symmetries permute the vertices of P, so they
fix the barycentre b. The cones from b over the proper faces form a complete simplicial fan, and the linear parts of
the symmetries give actions of W, of an element A in the role of zeta^2, and of an involution J in the role of
conjugation. For u different from 0, A^2 u is different from u. Let U be the fixed space of J. Then X = U + A U is a
direct sum, dim U = n, and the images q_i of the weights omega_i form a basis of U. Average an inner product over the
finite group; the simple reflections then act on U as orthogonal reflections. The sign coherence of the fan fixes the
angles between their normals: <beta_i, beta_j> = -cos(pi/m_ij) for unit normals. So there is an isometry from V to U
that commutes with W. On U the operator A + A^-1 is a scalar, so A is a rotation; its angle is 2 pi/L because
neighbours among the 2L rays of a plane span cones of the fan. This gives a linear isomorphism Theta from the
complexification of V to X. It sends each ray vector to a positive multiple of a vertex minus b, so it maps the cones
of the doubled cluster fan onto the cones over the faces of P, and each proper face is the convex hull of its
vertices.

Fidelity. X is any real vector space of dimension 2n, as in the print. The actions are required only on the vertices,
that is, on ray vectors. The angles come from sign coherence, not from the printed argument with mirrors. The
conclusion on cones is an equality of sets.
-/
def UNIT_SYMPOLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X], Module.finrank ℝ X = 2 * Fintype.card B →
        ∀ (φ : XiVtx B → X) (P : Set X), IsBoundaryIso (Xi cs χ ω k) φ P →
          ∀ (S : W → X →ᵃ[ℝ] X) (Z C : X →ᵃ[ℝ] X), (∀ w, ActsAs cs χ ω k φ (wmul cs w) (S w)) → ActsAs cs χ ω k φ (fun z => zmul χ (zmul χ z)) Z →
            ActsAs cs χ ω k φ conj C →
              ∃ Θ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] X,
                (∀ v, {v} ∈ Xi cs χ ω k → ∃ t : ℝ, 0 < t ∧ φ v - bary (Xi cs χ ω k) φ = t • Θ (xiRay χ k v)) ∧
                {K | ∃ G, IsProperFace P G ∧ K = coneOver (bary (Xi cs χ ω k) φ) G} = {K | ∃ K' ∈ cones cs χ ω k, K = Θ '' K'} ∧
                (∀ c ∈ Xi cs χ ω k, coneOver (bary (Xi cs χ ω k) φ) (convexHull ℝ (φ '' (c : Set (XiVtx B)))) = Θ '' coneOf (xiRay χ k) c) ∧
                (∀ w z, S w (bary (Xi cs χ ω k) φ + Θ z) = bary (Xi cs χ ω k) φ + Θ (wmul cs w z)) ∧
                (∀ z, Z (bary (Xi cs χ ω k) φ + Θ z) = bary (Xi cs χ ω k) φ + Θ (zmul χ (zmul χ z))) ∧
                ∀ z, C (bary (Xi cs χ ω k) φ + Θ z) = bary (Xi cs χ ω k) φ + Θ (conj z)

/-- The same for a complete simplicial fan in `X` with the complex `D`, given by a nonzero vector `ψ v` on each ray, when `W`, `ζ²` and the conjugation act
on these vectors as linear maps `S w`, `Z`, `C` of `X`. -/
def UNIT_SYMFAN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X], Module.finrank ℝ X = 2 * Fintype.card B →
        ∀ (ψ : XiVtx B → X), IsCompleteFan (⊤ : Submodule ℝ X) ψ (Xi cs χ ω k) →
          ∀ (S : W → X →ₗ[ℝ] X) (Z C : X →ₗ[ℝ] X), (∀ w, ActsAs cs χ ω k ψ (wmul cs w) (S w)) → ActsAs cs χ ω k ψ (fun z => zmul χ (zmul χ z)) Z →
            ActsAs cs χ ω k ψ conj C →
              ∃ Θ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] X,
                (∀ v, {v} ∈ Xi cs χ ω k → ∃ t : ℝ, 0 < t ∧ ψ v = t • Θ (xiRay χ k v)) ∧
                (∀ c ∈ Xi cs χ ω k, coneOf ψ c = Θ '' coneOf (xiRay χ k) c) ∧
                (∀ w z, S w (Θ z) = Θ (wmul cs w z)) ∧ (∀ z, Z (Θ z) = Θ (zmul χ (zmul χ z))) ∧ ∀ z, C (Θ z) = Θ (conj z)

end SYMPOLY

namespace SYMPOLY

open F1 F74

/-! ### numbers -/
section Num

theorem sin_step (ψ u : ℝ) : Real.sin (u + ψ) = 2 * Real.cos ψ * Real.sin u - Real.sin (u - ψ) := by
  rw [Real.sin_add, Real.sin_sub]; ring

/-- if the numbers `sin ((p+1)ψ)`, `sin (pψ)` never have the signs `-`, `+`, then `ψ = π/p` -/
theorem num1 {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < Real.pi)
    (h : ∀ p : ℕ, ¬ (Real.sin (((p : ℝ) + 1) * ψ) < 0 ∧ 0 < Real.sin ((p : ℝ) * ψ))) : ∃ p : ℕ, 0 < p ∧ (p : ℝ) * ψ = Real.pi := by
  have hpi := Real.pi_pos
  set p := ⌊Real.pi / ψ⌋₊ with hp
  have ha : (p : ℝ) * ψ ≤ Real.pi := by
    have := Nat.floor_le (div_nonneg hpi.le h0.le)
    rwa [le_div_iff₀ h0] at this
  have hb : Real.pi < ((p : ℝ) + 1) * ψ := by
    have := Nat.lt_floor_add_one (Real.pi / ψ)
    rwa [div_lt_iff₀ h0] at this
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h2 | h2
    · rw [h2] at hb; norm_num at hb; linarith
    · exact h2
  refine ⟨p, hp0, ?_⟩
  by_contra hne
  have hc : (p : ℝ) * ψ < Real.pi := lt_of_le_of_ne ha hne
  have hp1 : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  refine h p ⟨?_, Real.sin_pos_of_pos_of_lt_pi (mul_pos hp1 h0) hc⟩
  have h3 : Real.sin (((p : ℝ) + 1) * ψ - Real.pi) = -Real.sin (((p : ℝ) + 1) * ψ) := Real.sin_sub_pi _
  have h4 : 0 < Real.sin (((p : ℝ) + 1) * ψ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith)
  linarith

/-- the angle of a closed cycle of `N` rays, if no ray lies in the cone of the rays `0` and `1` -/
theorem num2 {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < Real.pi) {N : ℕ} (hN : 0 < N) (hper : Real.cos ((N : ℝ) * ψ) = 1)
    (h : ∀ k : ℕ, 0 ≤ Real.sin ((k : ℝ) * ψ) → Real.sin (((k : ℝ) - 1) * ψ) ≤ 0 → ∃ j : ℤ, (k : ℤ) = N * j ∨ (k : ℤ) = N * j + 1) :
    (N : ℝ) * ψ = 2 * Real.pi := by
  have hpi := Real.pi_pos
  set k := ⌈2 * Real.pi / ψ⌉₊ with hk
  have ha : 2 * Real.pi ≤ (k : ℝ) * ψ := by
    have := Nat.le_ceil (2 * Real.pi / ψ)
    rwa [div_le_iff₀ h0] at this
  have hb : ((k : ℝ) - 1) * ψ < 2 * Real.pi := by
    have := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.pi) h0.le)
    have h2 : (k : ℝ) - 1 < 2 * Real.pi / ψ := by linarith
    rwa [lt_div_iff₀ h0] at h2
  have hk2 : (2 : ℝ) < k := by
    by_contra h2
    have : (k : ℝ) * ψ ≤ 2 * ψ := mul_le_mul_of_nonneg_right (not_lt.1 h2) h0.le
    linarith
  have hk3 : 2 < k := by exact_mod_cast hk2
  have e1 : ((k : ℝ) - 1) * ψ = (k : ℝ) * ψ - ψ := by ring
  have hs1 : 0 ≤ Real.sin ((k : ℝ) * ψ) := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : Real.sin (((k : ℝ) - 1) * ψ) ≤ 0 := by
    have h3 : Real.sin (((k : ℝ) - 1) * ψ - Real.pi) = -Real.sin (((k : ℝ) - 1) * ψ) := Real.sin_sub_pi _
    have h4 : 0 ≤ Real.sin (((k : ℝ) - 1) * ψ - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hper
  have hNψ : 0 < (N : ℝ) * ψ := mul_pos (Nat.cast_pos.2 hN) h0
  have hn0 : 0 < n := by
    by_contra h2
    have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h2
    nlinarith
  obtain ⟨j, hj⟩ := h k hs1 hs2
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  have hkZ : (2 : ℤ) < k := by exact_mod_cast hk3
  have hj1 : 1 ≤ j := by
    by_contra h2
    have h3 : (N : ℤ) * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNZ.le (by omega)
    omega
  have hNj : (N : ℤ) ≤ N * j := by nlinarith
  have hn2 : (n : ℝ) < 2 := by
    rcases hj with hj | hj
    · have h3 : (N : ℝ) ≤ k := by
        have : (N : ℤ) ≤ k := by omega
        exact_mod_cast this
      have h4 : (N : ℝ) * ψ ≤ (k : ℝ) * ψ := mul_le_mul_of_nonneg_right h3 h0.le
      by_contra h5
      have h6 : (2 : ℝ) ≤ n := not_lt.1 h5
      nlinarith
    · have h3 : (N : ℝ) ≤ (k : ℝ) - 1 := by
        have : (N : ℤ) ≤ k - 1 := by omega
        exact_mod_cast this
      have h4 : (N : ℝ) * ψ ≤ ((k : ℝ) - 1) * ψ := mul_le_mul_of_nonneg_right h3 h0.le
      by_contra h5
      have h6 : (2 : ℝ) ≤ n := not_lt.1 h5
      nlinarith
  have hn3 : n = 1 := by
    have : n < 2 := by exact_mod_cast hn2
    omega
  rw [← hn, hn3]; norm_num

end Num

/-! ### the recursion of two reflections -/
section Rec
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- the vector `sin (t + ψ) a + sin t b` -/
noncomputable def F (ψ : ℝ) (a b : Y) (t : ℝ) : Y := Real.sin (t + ψ) • a + Real.sin t • b

theorem F_step {ψ : ℝ} {a b : Y} (S R : Y →ₗ[ℝ] Y) (h1 : S a = -a) (h2 : S b = b + (2 * Real.cos ψ) • a) (h3 : R b = -b)
    (h4 : R a = a + (2 * Real.cos ψ) • b) (t : ℝ) : S (R (F ψ a b t)) = F ψ a b (t + 2 * ψ) := by
  have e1 : Real.sin (t + 2 * ψ) = 2 * Real.cos ψ * Real.sin (t + ψ) - Real.sin t := by
    have := sin_step ψ (t + ψ)
    rwa [show t + ψ + ψ = t + 2 * ψ by ring, show t + ψ - ψ = t by ring] at this
  have e2 : Real.sin (t + 2 * ψ + ψ) = 2 * Real.cos ψ * Real.sin (t + 2 * ψ) - Real.sin (t + ψ) := by
    have := sin_step ψ (t + 2 * ψ)
    rwa [show t + 2 * ψ - ψ = t + ψ by ring] at this
  unfold F
  rw [e2, e1]
  simp only [map_add, map_smul, h1, h2, h3, h4, map_neg]
  module

theorem F_pow {ψ : ℝ} {a b : Y} (G : Y →ₗ[ℝ] Y) {δ : ℝ} (h : ∀ t, G (F ψ a b t) = F ψ a b (t + δ)) (k : ℕ) (t : ℝ) :
    (G ^ k) (F ψ a b t) = F ψ a b (t + k * δ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, h]
    congr 1; push_cast; ring

end Rec

/-! ### the rotation on pairs -/
section Rot
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- multiplication by `exp(iθ)` on `V ⊕ iV` -/
noncomputable def rot (θ : ℝ) : (V × V) →ₗ[ℝ] (V × V) :=
  LinearMap.prod (Real.cos θ • LinearMap.fst ℝ V V - Real.sin θ • LinearMap.snd ℝ V V) (Real.sin θ • LinearMap.fst ℝ V V + Real.cos θ • LinearMap.snd ℝ V V)

theorem rot_apply (θ : ℝ) (z : V × V) : rot θ z = (Real.cos θ • z.1 - Real.sin θ • z.2, Real.sin θ • z.1 + Real.cos θ • z.2) := rfl

theorem rot_add (θ θ' : ℝ) (z : V × V) : rot (θ + θ') z = rot θ (rot θ' z) := by
  simp only [rot_apply, Real.cos_add, Real.sin_add]
  refine Prod.ext ?_ ?_ <;> simp only <;> module

theorem rot_zero (z : V × V) : rot (0 : ℝ) z = z := by simp [rot_apply]

theorem rot_real (θ : ℝ) (x : V) : rot θ ((x, 0) : V × V) = (Real.cos θ • x, Real.sin θ • x) := by simp [rot_apply]

theorem rot_two_pi_mul (n : ℤ) (z : V × V) : rot ((n : ℝ) * (2 * Real.pi)) z = z := by
  have h1 : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi n
  have h2 : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    have := Real.sin_int_mul_pi (2 * n)
    rwa [show ((2 * n : ℤ) : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by push_cast; ring] at this
  simp [rot_apply, h1, h2]

theorem rot_pow (θ : ℝ) (k : ℕ) (z : V × V) : ((rot θ : (V × V) →ₗ[ℝ] (V × V)) ^ k) z = rot (k * θ) z := by
  induction k with
  | zero => simp [rot_zero]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ← rot_add]
    congr 2; push_cast; ring

/-- a rotation that is not the identity has no fixed vector but `0` -/
theorem rot_fix {θ : ℝ} (hθ : Real.cos θ ≠ 1) {z : V × V} (h : rot θ z = z) : z = 0 := by
  obtain ⟨x, y⟩ := z
  rw [rot_apply] at h
  have h1 : Real.cos θ • x - Real.sin θ • y = x := congrArg Prod.fst h
  have h2 : Real.sin θ • x + Real.cos θ • y = y := congrArg Prod.snd h
  have hsc := Real.sin_sq_add_cos_sq θ
  have hne : (2 - 2 * Real.cos θ) ≠ 0 := fun h => hθ (by linarith)
  have e1 : (2 - 2 * Real.cos θ) • x = 0 := by
    have : (2 - 2 * Real.cos θ) • x = (1 - Real.cos θ) • (x - (Real.cos θ • x - Real.sin θ • y)) + (-Real.sin θ) • (y - (Real.sin θ • x + Real.cos θ • y)) + ((1 - (Real.sin θ ^ 2 + Real.cos θ ^ 2))) • x := by
      module
    rw [this, h1, h2, hsc]; simp
  have e2 : (2 - 2 * Real.cos θ) • y = 0 := by
    have : (2 - 2 * Real.cos θ) • y = (Real.sin θ) • (x - (Real.cos θ • x - Real.sin θ • y)) + (1 - Real.cos θ) • (y - (Real.sin θ • x + Real.cos θ • y)) + ((1 - (Real.sin θ ^ 2 + Real.cos θ ^ 2))) • y := by
      module
    rw [this, h1, h2, hsc]; simp
  exact Prod.ext ((smul_eq_zero.1 e1).resolve_left hne) ((smul_eq_zero.1 e2).resolve_left hne)

end Rot

/-! ### a positive form that is a sum over a finite family of maps -/
section Form
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

theorem exists_form {J : Type} [Fintype J] (G : J → X →ₗ[ℝ] X) (j0 : J) (h0 : G j0 = LinearMap.id) :
    ∃ Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ, (∀ u v, Q u v = Q v u) ∧ (∀ u, u ≠ 0 → 0 < Q u u) ∧
      ∃ q : X → X → ℝ, ∀ u v, Q u v = ∑ j, q (G j u) (G j v) := by
  classical
  let b := Module.finBasis ℝ X
  let g : J → Fin (Module.finrank ℝ X) → X →ₗ[ℝ] ℝ := fun j i => (b.coord i).comp (G j)
  have hQ : ∀ u v, (∑ j, ∑ i, (g j i).smulRight (g j i)) u v = ∑ j, ∑ i, g j i u * g j i v := fun u v => by
    simp [LinearMap.sum_apply]
  refine ⟨∑ j, ∑ i, (g j i).smulRight (g j i), fun u v => ?_, fun u hu => ?_, fun u v => ∑ i, b.coord i u * b.coord i v, fun u v => ?_⟩
  · rw [hQ, hQ]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [hQ]
    have hnn : ∀ j, 0 ≤ ∑ i, g j i u * g j i u := fun j => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => ∑ i, g j i u * g j i u) (fun j _ => hnn j) (Finset.mem_univ j0))
    refine lt_of_le_of_ne (hnn j0) fun h => hu ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (g j0 i u)).1 h.symm
    refine b.ext_elem fun i => ?_
    have h2 := mul_self_eq_zero.1 (h1 i (Finset.mem_univ i))
    simpa [g, h0] using h2
  · rw [hQ]; rfl

end Form

/-! ### cones and complete fans -/
section Fan
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}

theorem cone_zero (c : Finset ι) : (0 : U) ∈ coneOf ρ c := ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩

theorem cone_add {c : Finset ι} {x y : U} (hx : x ∈ coneOf ρ c) (hy : y ∈ coneOf ρ c) : x + y ∈ coneOf ρ c := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨m, hm, rfl⟩ := hy
  exact ⟨fun a => l a + m a, fun a ha => add_nonneg (hl a ha) (hm a ha), by simp only [add_smul, Finset.sum_add_distrib]⟩

theorem cone_smul {c : Finset ι} {x : U} (hx : x ∈ coneOf ρ c) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ coneOf ρ c := by
  obtain ⟨l, hl, rfl⟩ := hx
  exact ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [Finset.smul_sum]; simp only [mul_smul]⟩

theorem cone_sum {c : Finset ι} {κ : Type} (s : Finset κ) (y : κ → U) (h : ∀ v ∈ s, y v ∈ coneOf ρ c) : ∑ v ∈ s, y v ∈ coneOf ρ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cone_zero c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cone_add (h a (Finset.mem_insert_self a s)) (ih fun v hv => h v (Finset.mem_insert_of_mem hv))

variable {Φ : Finset (Finset ι)}

theorem single_mem (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {a : ι} (ha : a ∈ c) : {a} ∈ Φ :=
  hF.1.2 _ hc _ (Finset.singleton_subset_iff.2 ha)

/-- each point has a representation with positive coefficients on a face -/
theorem pos_rep (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) (x : U) :
    ∃ c ∈ Φ, ∃ l : ι → ℝ, (∀ a ∈ c, 0 < l a) ∧ x = ∑ a ∈ c, l a • ρ a := by
  classical
  obtain ⟨c, hc, l, hl, rfl⟩ := hF.2.2.2.2 x trivial
  refine ⟨c.filter fun a => 0 < l a, hF.1.2 _ hc _ (Finset.filter_subset _ _), l, fun a ha => (Finset.mem_filter.1 ha).2, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  split_ifs with h
  · rfl
  · rw [le_antisymm (not_lt.1 h) (hl a ha), zero_smul]

/-- two vertices on one ray are equal -/
theorem vtx_eq (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {a a' : ι} (ha : {a} ∈ Φ) (ha' : {a'} ∈ Φ) {t : ℝ} (ht : 0 ≤ t) (h : ρ a = t • ρ a') : a = a' := by
  refine Finset.mem_singleton.1 (FANCOUNT.face_of_ray hF ha ha' ?_)
  exact ⟨fun _ => t, fun _ _ => ht, by rw [h, Finset.sum_singleton]⟩

/-- two linear maps that agree on the rays are equal -/
theorem span_ext (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {Y : Type} [AddCommGroup Y] [Module ℝ Y] {G H : U →ₗ[ℝ] Y}
    (h : ∀ a, {a} ∈ Φ → G (ρ a) = H (ρ a)) : G = H := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, hc, l, -, rfl⟩ := pos_rep hF x
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul, map_smul, h a (single_mem hF hc ha)]

/-- a point with positive coefficients on `c` that is fixed by a map: the vertex map permutes `c` -/
theorem carrier_fix (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {G : U →ₗ[ℝ] U} {τ : ι → ι} (hτ : ∀ c ∈ Φ, c.image τ ∈ Φ)
    (hG : ∀ a, {a} ∈ Φ → G (ρ a) = ρ (τ a)) {c : Finset ι} (hc : c ∈ Φ) {l : ι → ℝ} (hl : ∀ a ∈ c, 0 < l a)
    (hx : G (∑ a ∈ c, l a • ρ a) = ∑ a ∈ c, l a • ρ a) : c.image τ = c := by
  have h1 : ∑ a ∈ c, l a • ρ a ∈ coneOf ρ (c.image τ) := by
    rw [← hx, map_sum]
    refine cone_sum c _ fun a ha => ?_
    rw [map_smul, hG a (single_mem hF hc ha)]
    exact cone_smul (FANCOUNT.ray_mem (Finset.mem_image_of_mem _ ha)) (hl a ha).le
  exact (Finset.eq_of_subset_of_card_le (FANREAL.carrier hF hc (hτ c hc) hl h1) Finset.card_image_le).symm

end Fan

end SYMPOLY

namespace SYMPOLY

open F1 F74

section Defs2
variable {X : Type} [AddCommGroup X] [Module ℝ X] {ι : Type} [LinearOrder ι]

theorem mem_vtx {Φ : Finset (Finset ι)} {v : ι} : v ∈ F16.verts Φ ↔ {v} ∈ Φ := by
  unfold F16.verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun h => h.2, fun h => ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩⟩

end Defs2

section Hull
variable {X : Type} [AddCommGroup X] [Module ℝ X] {ι : Type} [LinearOrder ι]

theorem mem_hull {V : Finset ι} {φ : ι → X} {x : X} (hx : x ∈ convexHull ℝ (φ '' (V : Set ι))) :
    ∃ w : ι → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ ∑ v ∈ V, w v = 1 ∧ x = ∑ v ∈ V, w v • φ v := by
  classical
  have h1 : φ '' (V : Set ι) ⊆ {x | ∃ w : ι → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ ∑ v ∈ V, w v = 1 ∧ x = ∑ v ∈ V, w v • φ v} := by
    rintro _ ⟨v0, hv0, rfl⟩
    have hv0' : v0 ∈ V := hv0
    refine ⟨fun v => if v = v0 then 1 else 0, fun v _ => ?_, ?_, ?_⟩
    · show (0 : ℝ) ≤ if v = v0 then 1 else 0
      split_ifs <;> norm_num
    · rw [Finset.sum_ite_eq' V v0 fun _ => (1 : ℝ)]; simp [hv0']
    · simp [ite_smul, hv0']
  have h2 : Convex ℝ {x | ∃ w : ι → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ ∑ v ∈ V, w v = 1 ∧ x = ∑ v ∈ V, w v • φ v} := by
    rintro x ⟨w, hw, hw1, rfl⟩ y ⟨w', hw', hw1', rfl⟩ a b ha hb hab
    refine ⟨fun v => a * w v + b * w' v, fun v hv => add_nonneg (mul_nonneg ha (hw v hv)) (mul_nonneg hb (hw' v hv)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hw1', mul_one, mul_one, hab]
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [add_smul, mul_smul, mul_smul]
  exact convexHull_min h1 h2 hx

theorem hull_of {V : Finset ι} {φ : ι → X} {w : ι → ℝ} (h0 : ∀ v ∈ V, 0 ≤ w v) (h1 : ∑ v ∈ V, w v = 1) :
    ∑ v ∈ V, w v • φ v ∈ convexHull ℝ (φ '' (V : Set ι)) :=
  (convex_convexHull ℝ _).sum_mem h0 h1 fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

theorem hull_le {V : Finset ι} {φ : ι → X} {l : X →ₗ[ℝ] ℝ} {a : ℝ} (h : ∀ v ∈ V, l (φ v) ≤ a) {x : X} (hx : x ∈ convexHull ℝ (φ '' (V : Set ι))) : l x ≤ a := by
  obtain ⟨w, hw, hw1, rfl⟩ := mem_hull hx
  rw [map_sum]
  calc ∑ v ∈ V, l (w v • φ v) ≤ ∑ v ∈ V, w v * a := Finset.sum_le_sum fun v hv => by
        rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h v hv) (hw v hv)
    _ = a := by rw [← Finset.sum_mul, hw1, one_mul]

theorem hull_eq {V : Finset ι} {φ : ι → X} {l : X →ₗ[ℝ] ℝ} {a : ℝ} (h : ∀ v ∈ V, l (φ v) = a) {x : X} (hx : x ∈ convexHull ℝ (φ '' (V : Set ι))) : l x = a := by
  obtain ⟨w, hw, hw1, rfl⟩ := mem_hull hx
  rw [map_sum, Finset.sum_congr rfl fun v hv => show l (w v • φ v) = w v * a by rw [map_smul, smul_eq_mul, h v hv], ← Finset.sum_mul, hw1, one_mul]

/-- weights of a point at which the largest value is attained -/
theorem weight_zero {V : Finset ι} {φ : ι → X} {l : X →ₗ[ℝ] ℝ} {a : ℝ} (h : ∀ v ∈ V, l (φ v) ≤ a) {w : ι → ℝ} (h0 : ∀ v ∈ V, 0 ≤ w v)
    (h1 : ∑ v ∈ V, w v = 1) (hx : l (∑ v ∈ V, w v • φ v) = a) : ∀ v ∈ V, l (φ v) ≠ a → w v = 0 := by
  have h2 : ∑ v ∈ V, w v * (a - l (φ v)) = 0 := by
    have : ∑ v ∈ V, w v * (a - l (φ v)) = (∑ v ∈ V, w v) * a - l (∑ v ∈ V, w v • φ v) := by
      rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]; ring
    rw [this, h1, hx]; ring
  intro v hv hne
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (h0 v hv) (sub_nonneg.2 (h v hv))).1 h2 v hv
  exact (mul_eq_zero.1 h3).resolve_right fun h4 => hne (by linarith)

end Hull

section Cover

/-- each point is on the cone over a proper face: the version for a normed space -/
theorem cover_normed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type} [LinearOrder ι] {V : Finset ι} {φ : ι → E}
    (hspan : affineSpan ℝ (φ '' (V : Set ι)) = ⊤) {b : E} (hbP : b ∈ convexHull ℝ (φ '' (V : Set ι)))
    (hb : ∀ (l : E →ₗ[ℝ] ℝ) (a : ℝ), (∀ v ∈ V, l (φ v) ≤ a) → (∃ v ∈ V, l (φ v) < a) → l b < a) {x : E} (hx : x ≠ 0) :
    ∃ (l : E →ₗ[ℝ] ℝ) (a : ℝ), (∀ v ∈ V, l (φ v) ≤ a) ∧ (∃ v ∈ V, l (φ v) < a) ∧
      ∃ w : ι → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ (∀ v ∈ V, l (φ v) ≠ a → w v = 0) ∧ x = ∑ v ∈ V, w v • (φ v - b) := by
  classical
  set P := convexHull ℝ (φ '' (V : Set ι)) with hP
  have hcv : Convex ℝ P := convex_convexHull ℝ _
  have hcomp : IsCompact P := (V.finite_toSet.image φ).isCompact_convexHull ℝ
  have hint : (interior P).Nonempty := interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hspan
  have hcont : Continuous fun t : ℝ => b + t • x := by fun_prop
  let K : Set ℝ := Set.Ici 0 ∩ (fun t : ℝ => b + t • x) ⁻¹' P
  have hKc : IsClosed K := isClosed_Ici.inter (hcomp.isClosed.preimage hcont)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : E)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hKsub : K ⊆ Set.Icc 0 ((R + ‖b‖) / ‖x‖) := by
    rintro t ⟨ht0, htP⟩
    refine ⟨ht0, ?_⟩
    have h1 : ‖b + t • x‖ ≤ R := by simpa using hR htP
    have h2 : ‖t • x‖ ≤ ‖b + t • x‖ + ‖b‖ := by
      have := norm_sub_le (b + t • x) b
      rwa [add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h2
    rw [le_div_iff₀ hxn]; linarith
  have hKcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hKc hKsub
  have hK0 : (0 : ℝ) ∈ K := ⟨le_refl (0 : ℝ), by show b + (0 : ℝ) • x ∈ P; rw [zero_smul, add_zero]; exact hbP⟩
  obtain ⟨t, ⟨ht0, htP⟩, htmax⟩ := hKcomp.exists_isGreatest ⟨0, hK0⟩
  have ht0' : (0 : ℝ) ≤ t := ht0
  have htP' : b + t • x ∈ P := htP
  have hyint : b + t • x ∉ interior P := by
    intro hy
    have hop : IsOpen ((fun t : ℝ => b + t • x) ⁻¹' interior P) := isOpen_interior.preimage hcont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop t hy
    have h1 : t + ε / 2 ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have h2 : t + ε / 2 ∈ K := ⟨show (0 : ℝ) ≤ t + ε / 2 by linarith, show b + (t + ε / 2) • x ∈ P from interior_subset (show b + (t + ε / 2) • x ∈ interior P from hball h1)⟩
    have h3 := htmax h2
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hyint
  have hfP : ∀ p ∈ P, f p ≤ f (b + t • x) := by
    intro p hp
    have hcl : closure (interior P) ⊆ f ⁻¹' Set.Iic (f (b + t • x)) :=
      closure_minimal (fun q hq => (hf q hq).le) (isClosed_Iic.preimage f.continuous)
    refine hcl ?_
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hp
  let l : E →ₗ[ℝ] ℝ := (f : E →ₗ[ℝ] ℝ)
  have hlf : ∀ z, l z = f z := fun _ => rfl
  have hle : ∀ v ∈ V, l (φ v) ≤ f (b + t • x) := fun v hv => hfP _ (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
  have hlt : ∃ v ∈ V, l (φ v) < f (b + t • x) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p0, hp0⟩ := hint
    have h1 : l p0 = f (b + t • x) := hull_eq (fun v hv => le_antisymm (hle v hv) (hcon v hv)) (interior_subset hp0)
    exact (hf p0 hp0).ne h1
  obtain ⟨w, hw0, hw1, hw⟩ := mem_hull htP'
  have hwz := weight_zero hle hw0 hw1 (by rw [← hw, hlf])
  have hbl := hb l _ hle hlt
  have ht : t ≠ 0 := by
    rintro rfl
    rw [hlf, zero_smul, add_zero] at hbl
    exact lt_irrefl _ hbl
  refine ⟨l, _, hle, hlt, fun v => t⁻¹ * w v, fun v hv => mul_nonneg (inv_nonneg.2 ht0') (hw0 v hv), fun v hv h => ?_, ?_⟩
  · show t⁻¹ * w v = 0
    rw [hwz v hv h, mul_zero]
  · have h1 : ∑ v ∈ V, (t⁻¹ * w v) • (φ v - b) = t⁻¹ • (∑ v ∈ V, w v • φ v - (∑ v ∈ V, w v) • b) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [mul_smul, smul_sub]
    rw [h1, ← hw, hw1, one_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- each point is on the cone over a proper face -/
theorem cover_gen {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι] {V : Finset ι} {φ : ι → X}
    (hspan : affineSpan ℝ (φ '' (V : Set ι)) = ⊤) {b : X} {β : ι → ℝ} (hβ0 : ∀ v ∈ V, 0 ≤ β v) (hβ1 : ∑ v ∈ V, β v = 1) (hbβ : b = ∑ v ∈ V, β v • φ v)
    (hb : ∀ (l : X →ₗ[ℝ] ℝ) (a : ℝ), (∀ v ∈ V, l (φ v) ≤ a) → (∃ v ∈ V, l (φ v) < a) → l b < a) {x : X} (hx : x ≠ 0) :
    ∃ (l : X →ₗ[ℝ] ℝ) (a : ℝ), (∀ v ∈ V, l (φ v) ≤ a) ∧ (∃ v ∈ V, l (φ v) < a) ∧
      ∃ w : ι → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ (∀ v ∈ V, l (φ v) ≠ a → w v = 0) ∧ x = ∑ v ∈ V, w v • (φ v - b) := by
  let e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  have h1 : affineSpan ℝ ((fun v => e (φ v)) '' (V : Set ι)) = ⊤ := by
    have := AffineMap.span_eq_top_of_surjective (e : X →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))).toAffineMap e.surjective hspan
    rwa [← Set.image_comp] at this
  have h2 : e b ∈ convexHull ℝ ((fun v => e (φ v)) '' (V : Set ι)) := by
    have : e b = ∑ v ∈ V, β v • e (φ v) := by rw [hbβ, map_sum]; exact Finset.sum_congr rfl fun v _ => map_smul _ _ _
    rw [this]; exact hull_of (φ := fun v => e (φ v)) hβ0 hβ1
  obtain ⟨l, a, hle, hlt, w, hw0, hwz, hw⟩ := cover_normed (φ := fun v => e (φ v)) h1 h2
    (fun l a h3 h4 => hb (l.comp (e : X →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)))) a h3 h4) (x := e x) (by simpa using hx)
  refine ⟨l.comp (e : X →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))), a, hle, hlt, w, hw0, hwz, e.injective ?_⟩
  rw [hw, map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [map_smul, map_sub]

end Cover

section Poly
variable {X : Type} [AddCommGroup X] [Module ℝ X] {ι : Type} [LinearOrder ι] {Φ : Finset (Finset ι)} {φ : ι → X}

theorem face_functional (hΦ : IsComplex Φ) {P : Set X} (h : IsBoundaryIso Φ φ P) {c : Finset ι} (hc : c ∈ Φ) :
    ∃ (l : X →ₗ[ℝ] ℝ) (a : ℝ), (∀ v ∈ F16.verts Φ, l (φ v) ≤ a) ∧ (∃ v ∈ F16.verts Φ, l (φ v) < a) ∧ ∀ v ∈ F16.verts Φ, (v ∈ c ↔ l (φ v) = a) := by
  obtain ⟨hP, -, hinj, hext, hf⟩ := h
  have hcV : c ⊆ F16.verts Φ := fun v hv => mem_vtx.2 (hΦ.2 _ hc _ (Finset.singleton_subset_iff.2 hv))
  obtain ⟨hne, l, a, hle, hF⟩ := (hf c hcV).1 hc
  have hvP : ∀ v ∈ F16.verts Φ, φ v ∈ P := fun v hv => by rw [hP]; exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have hsub : convexHull ℝ (φ '' (c : Set ι)) ⊆ P := by rw [hP]; exact convexHull_mono (Set.image_mono (Finset.coe_subset.2 hcV))
  refine ⟨l, a, fun v hv => hle _ (hvP v hv), ?_, fun v hv => ⟨fun hvc => ?_, fun hva => ?_⟩⟩
  · by_contra hcon
    push Not at hcon
    refine hne (Set.Subset.antisymm hsub fun p hp => ?_)
    rw [hF]
    refine ⟨hp, ?_⟩
    rw [hP] at hp
    exact hull_eq (fun v hv => le_antisymm (hle _ (hvP v hv)) (hcon v hv)) hp
  · have h1 : φ v ∈ convexHull ℝ (φ '' (c : Set ι)) := subset_convexHull ℝ _ ⟨v, hvc, rfl⟩
    rw [hF] at h1; exact h1.2
  · have h1 : φ v ∈ convexHull ℝ (φ '' (c : Set ι)) := by rw [hF]; exact ⟨hvP v hv, hva⟩
    have h2 : φ v ∈ P.extremePoints ℝ := by rw [hext]; exact ⟨v, hv, rfl⟩
    obtain ⟨v', hv', he⟩ := extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨h1, h2⟩)
    rw [← hinj (hcV hv') hv he]; exact hv'

/-- the points of `P` where a linear function has its largest value are the convex hull of the vertices with this value -/
theorem face_hull {P : Set X} (h : IsBoundaryIso Φ φ P) {l : X →ₗ[ℝ] ℝ} {a : ℝ} (hle : ∀ v ∈ F16.verts Φ, l (φ v) ≤ a) :
    convexHull ℝ (φ '' (((F16.verts Φ).filter (fun v => l (φ v) = a) : Finset ι) : Set ι)) = {p | p ∈ P ∧ l p = a} := by
  classical
  obtain ⟨hP, -, hinj, hext, hf⟩ := h
  ext p
  constructor
  · intro hp
    refine ⟨?_, hull_eq (fun v hv => (Finset.mem_filter.1 hv).2) hp⟩
    rw [hP]; exact convexHull_mono (Set.image_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) hp
  · rintro ⟨hp, hpa⟩
    rw [hP] at hp
    obtain ⟨w, hw0, hw1, rfl⟩ := mem_hull hp
    have hz := weight_zero hle hw0 hw1 hpa
    have e1 : ∑ v ∈ F16.verts Φ, w v • φ v = ∑ v ∈ (F16.verts Φ).filter (fun v => l (φ v) = a), w v • φ v := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      split_ifs with h1
      · rfl
      · rw [hz v hv h1, zero_smul]
    have e2 : ∑ v ∈ (F16.verts Φ).filter (fun v => l (φ v) = a), w v = 1 := by
      rw [← hw1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      split_ifs with h1
      · rfl
      · rw [hz v hv h1]
    rw [e1]; exact hull_of (fun v hv => hw0 v (Finset.mem_filter.1 hv).1) e2

theorem functional_face {P : Set X} (h : IsBoundaryIso Φ φ P) {l : X →ₗ[ℝ] ℝ} {a : ℝ} (hle : ∀ v ∈ F16.verts Φ, l (φ v) ≤ a)
    (hlt : ∃ v ∈ F16.verts Φ, l (φ v) < a) : (F16.verts Φ).filter (fun v => l (φ v) = a) ∈ Φ := by
  have hfh := face_hull h hle
  obtain ⟨hP, -, hinj, hext, hf⟩ := h
  refine (hf _ (Finset.filter_subset _ _)).2 ⟨fun he => ?_, l, a, fun p hp => ?_, hfh⟩
  · obtain ⟨v, hv, hva⟩ := hlt
    have h1 : φ v ∈ P := by rw [hP]; exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    rw [← he] at h1
    exact hva.ne (hull_eq (fun v hv => (Finset.mem_filter.1 hv).2) h1)
  · rw [hP] at hp; exact hull_le hle hp

/-- each proper face of `P` is the convex hull of the points of a face of the complex -/
theorem proper_face {P G : Set X} (h : IsBoundaryIso Φ φ P) (hG : IsProperFace P G) : ∃ c ∈ Φ, G = convexHull ℝ (φ '' (c : Set ι)) := by
  obtain ⟨hne, l, a, hle, rfl⟩ := hG
  have hP := h.1
  have hv : ∀ v ∈ F16.verts Φ, l (φ v) ≤ a := fun v hv => hle _ (by rw [hP]; exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
  refine ⟨_, functional_face h hv ?_, (face_hull h hv).symm⟩
  by_contra hcon
  push Not at hcon
  refine hne (Set.Subset.antisymm (fun p hp => hp.1) fun p hp => ⟨hp, ?_⟩)
  rw [hP] at hp
  exact hull_eq (fun v hv' => le_antisymm (hv v hv') (hcon v hv')) hp

/-- the cone over the convex hull of the points `φ v`, `v ∈ c` -/
theorem coneOver_hull (b : X) (c : Finset ι) : coneOver b (convexHull ℝ (φ '' (c : Set ι))) = coneOf (fun v => φ v - b) c := by
  ext x
  constructor
  · rintro (rfl | ⟨t, ht, p, hp, rfl⟩)
    · exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
    · obtain ⟨w, hw0, hw1, rfl⟩ := mem_hull hp
      refine ⟨fun v => t * w v, fun v hv => mul_nonneg ht (hw0 v hv), ?_⟩
      have h1 : ∑ v ∈ c, w v • φ v - b = ∑ v ∈ c, w v • (φ v - b) := by
        simp only [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
      rw [h1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => smul_smul _ _ _
  · rintro ⟨w, hw, rfl⟩
    by_cases hs : ∑ v ∈ c, w v = 0
    · refine Or.inl (Finset.sum_eq_zero fun v hv => ?_)
      show w v • (φ v - b) = 0
      rw [(Finset.sum_eq_zero_iff_of_nonneg hw).1 hs v hv, zero_smul]
    · have hs0 : 0 ≤ ∑ v ∈ c, w v := Finset.sum_nonneg hw
      refine Or.inr ⟨∑ v ∈ c, w v, hs0, ∑ v ∈ c, ((∑ v ∈ c, w v)⁻¹ * w v) • φ v, ?_, ?_⟩
      · exact hull_of (fun v hv => mul_nonneg (inv_nonneg.2 hs0) (hw v hv)) (by rw [← Finset.mul_sum, inv_mul_cancel₀ hs])
      · rw [smul_sub, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, smul_sub]

theorem bary_lt {l : X →ₗ[ℝ] ℝ} {a : ℝ} (hle : ∀ v ∈ F16.verts Φ, l (φ v) ≤ a) (hlt : ∃ v ∈ F16.verts Φ, l (φ v) < a) : l (bary Φ φ) < a := by
  have hpos : (0 : ℝ) < (F16.verts Φ).card := by
    obtain ⟨v, hv, -⟩ := hlt
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hv⟩)
  have h1 : ∑ v ∈ F16.verts Φ, l (φ v) < ∑ v ∈ F16.verts Φ, a := Finset.sum_lt_sum hle hlt
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  unfold bary
  rw [map_smul, map_sum, smul_eq_mul, inv_mul_lt_iff₀ hpos]; exact h1

/-- the comparison of two representations -/
theorem key {b : X} {l : X →ₗ[ℝ] ℝ} {a : ℝ} (hab : l b < a) {V c s : Finset ι} (hle : ∀ v ∈ V, l (φ v) ≤ a) (hc : ∀ v ∈ V, (v ∈ c ↔ l (φ v) = a))
    (hcV : c ⊆ V) (hsV : s ⊆ V) {x y : ι → ℝ} (hx : ∀ v ∈ s, 0 ≤ x v) (h : ∑ v ∈ s, x v • (φ v - b) = ∑ v ∈ c, y v • (φ v - b)) :
    ∑ v ∈ c, y v ≤ ∑ v ∈ s, x v ∧ (∑ v ∈ c, y v = ∑ v ∈ s, x v → ∀ v ∈ s, 0 < x v → v ∈ c) := by
  have e1 : ∑ v ∈ s, x v * (l (φ v) - l b) = (∑ v ∈ c, y v) * (a - l b) := by
    have := congrArg l h
    rw [map_sum, map_sum] at this
    simp only [map_smul, map_sub, smul_eq_mul] at this
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v hv => by rw [(hc v (hcV hv)).1 hv]
  have e2 : ∑ v ∈ s, x v * (a - l (φ v)) = (∑ v ∈ s, x v - ∑ v ∈ c, y v) * (a - l b) := by
    rw [sub_mul, ← e1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hnn : ∀ v ∈ s, 0 ≤ x v * (a - l (φ v)) := fun v hv => mul_nonneg (hx v hv) (sub_nonneg.2 (hle v (hsV hv)))
  have hpos : 0 < a - l b := sub_pos.2 hab
  refine ⟨?_, fun he v hv hxv => ?_⟩
  · have h1 := Finset.sum_nonneg hnn
    rw [e2] at h1
    have := nonneg_of_mul_nonneg_left h1 hpos
    linarith
  · rw [he, sub_self, zero_mul] at e2
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 e2 v hv
    have h2 := (mul_eq_zero.1 h1).resolve_left hxv.ne'
    exact (hc v (hsV hv)).2 (by linarith)

/-- the cones over the proper faces of a polytope, seen from its barycentre, are a complete simplicial fan -/
theorem polytope_fan [FiniteDimensional ℝ X] (hΦ : IsComplex Φ) {P : Set X} (h : IsBoundaryIso Φ φ P) :
    IsCompleteFan (⊤ : Submodule ℝ X) (fun v => φ v - bary Φ φ) Φ := by
  classical
  have hV : ∀ c ∈ Φ, c ⊆ F16.verts Φ := fun c hc v hv => mem_vtx.2 (hΦ.2 _ hc _ (Finset.singleton_subset_iff.2 hv))
  have hkey : ∀ c ∈ Φ, ∀ s ∈ Φ, ∀ x y : ι → ℝ, (∀ v ∈ s, 0 ≤ x v) → ∑ v ∈ s, x v • (φ v - bary Φ φ) = ∑ v ∈ c, y v • (φ v - bary Φ φ) →
      ∑ v ∈ c, y v ≤ ∑ v ∈ s, x v ∧ (∑ v ∈ c, y v = ∑ v ∈ s, x v → ∀ v ∈ s, 0 < x v → v ∈ c) := by
    intro c hc s hs x y hx he
    obtain ⟨l, a, hle, hlt, hiff⟩ := face_functional hΦ h hc
    exact key (bary_lt hle hlt) hle hiff (hV c hc) (hV s hs) hx he
  refine ⟨hΦ, fun _ _ _ _ => trivial, fun c hc => ?_, fun c hc c' hc' => ?_, fun x _ => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    let g' : ι → ℝ := fun v => if hv : v ∈ c then g ⟨v, hv⟩ else 0
    have hg' : ∑ v ∈ c, g' v • (φ v - bary Φ φ) = 0 := by
      rw [← hg, ← Finset.sum_coe_sort c]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : g' (i : ι) = g i := by simp only [g', i.2, dite_true, Subtype.coe_eta]
      rw [this]
    have hp : c.filter (fun v => 0 < g' v) ∈ Φ := hΦ.2 _ hc _ (Finset.filter_subset _ _)
    have hn : c.filter (fun v => g' v < 0) ∈ Φ := hΦ.2 _ hc _ (Finset.filter_subset _ _)
    have hsplit : ∑ v ∈ c.filter (fun v => 0 < g' v), g' v • (φ v - bary Φ φ) = ∑ v ∈ c.filter (fun v => g' v < 0), (-g' v) • (φ v - bary Φ φ) := by
      rw [← sub_eq_zero, ← hg', Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases lt_trichotomy (g' v) 0 with h1 | h1 | h1
      · rw [ite_eq_right h1.not_gt, ite_eq_left h1, neg_smul, zero_sub, neg_neg]
      · simp [h1]
      · rw [ite_eq_left h1, ite_eq_right h1.not_gt, sub_zero]
    have k1 := hkey _ hn _ hp g' (fun v => -g' v) (fun v hv => (Finset.mem_filter.1 hv).2.le) hsplit
    have k2 := hkey _ hp _ hn (fun v => -g' v) g' (fun v hv => (neg_pos.2 (Finset.mem_filter.1 hv).2).le) hsplit.symm
    have hsum := le_antisymm k1.1 k2.1
    intro i
    have hi : g' (i : ι) = g i := by simp only [g', i.2, dite_true, Subtype.coe_eta]
    rw [← hi]
    rcases lt_trichotomy (g' i) 0 with h1 | h1 | h1
    · have := k2.2 hsum.symm i (Finset.mem_filter.2 ⟨i.2, h1⟩) (neg_pos.2 h1)
      exact absurd (Finset.mem_filter.1 this).2 h1.not_gt
    · exact h1
    · have := k1.2 hsum i (Finset.mem_filter.2 ⟨i.2, h1⟩) h1
      exact absurd (Finset.mem_filter.1 this).2 h1.not_gt
  · refine Set.Subset.antisymm ?_ (Set.subset_inter (FANREAL.cone_mono Finset.inter_subset_left) (FANREAL.cone_mono Finset.inter_subset_right))
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    have k1 := hkey _ hc' _ hc x y hx he
    have k2 := hkey _ hc _ hc' y x hy he.symm
    have hsum := le_antisymm k1.1 k2.1
    refine ⟨x, fun v hv => hx v (Finset.mem_inter.1 hv).1, ?_⟩
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    split_ifs with h1
    · rfl
    · have : x v = 0 := le_antisymm (not_lt.1 fun h2 => h1 (k1.2 hsum v hv h2)) (hx v hv)
      rw [this, zero_smul]
  · by_cases hx : x = 0
    · exact ⟨∅, hΦ.1, ⟨fun _ => 0, fun _ _ => le_rfl, by simp [hx]⟩⟩
    have hspan : affineSpan ℝ (φ '' (F16.verts Φ : Set ι)) = ⊤ := by
      have := h.2.1
      rwa [h.1, affineSpan_convexHull] at this
    have hne : (F16.verts Φ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty] at hspan
      exact AffineSubspace.bot_ne_top ℝ X X hspan
    have hcard : (0 : ℝ) < (F16.verts Φ).card := Nat.cast_pos.2 (Finset.card_pos.2 hne)
    obtain ⟨l, a, hle, hlt, w, hw0, hwz, hw⟩ := cover_gen hspan (b := bary Φ φ) (β := fun _ => ((F16.verts Φ).card : ℝ)⁻¹) (fun _ _ => (inv_pos.2 hcard).le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']) (by unfold bary; rw [Finset.smul_sum]) (fun l a h1 h2 => bary_lt h1 h2) hx
    refine ⟨_, functional_face h hle hlt, w, fun v hv => hw0 v (Finset.mem_filter.1 hv).1, ?_⟩
    rw [hw, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    split_ifs with h1
    · rfl
    · rw [hwz v hv h1, zero_smul]

end Poly

end SYMPOLY

namespace SYMPOLY

open F1 F16 F74

local notation "σ" => F16.CoxeterSystem.geometricRepresentation
local notation "fm" => F16.CoxeterMatrix.geometricForm

/-! ### lifted maps -/
section Lift
variable {U X : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup X] [Module ℝ X] {ι : Type} [LinearOrder ι]

/-- `G` acts on the rays `ψ` as `g` acts on the rays `ρ`, through a map of the vertices that keeps the faces -/
def Lift (Φ : Finset (Finset ι)) (ρ : ι → U) (ψ : ι → X) (G : Module.End ℝ X) (g : Module.End ℝ U) : Prop :=
  ∃ τ : ι → ι, (∀ c ∈ Φ, c.image τ ∈ Φ) ∧ ∀ a, {a} ∈ Φ → ρ (τ a) = g (ρ a) ∧ G (ψ a) = ψ (τ a)

variable {Φ : Finset (Finset ι)} {ρ : ι → U} {ψ : ι → X} {G H : Module.End ℝ X} {g h : Module.End ℝ U}

theorem single_im {τ : ι → ι} (hτ : ∀ c ∈ Φ, c.image τ ∈ Φ) {a : ι} (ha : {a} ∈ Φ) : {τ a} ∈ Φ := by
  have := hτ _ ha
  rwa [Finset.image_singleton] at this

theorem lift_mul (h1 : Lift Φ ρ ψ G g) (h2 : Lift Φ ρ ψ H h) : Lift Φ ρ ψ (G * H) (g * h) := by
  obtain ⟨τ, hτ, h1⟩ := h1
  obtain ⟨τ', hτ', h2⟩ := h2
  refine ⟨fun a => τ (τ' a), fun c hc => ?_, fun a ha => ?_⟩
  · have := hτ _ (hτ' c hc)
    rwa [Finset.image_image] at this
  · have h3 := h2 a ha
    have h4 := h1 _ (single_im hτ' ha)
    exact ⟨by rw [h4.1, h3.1]; rfl, by rw [Module.End.mul_apply, h3.2, h4.2]⟩

theorem lift_one : Lift Φ ρ ψ (1 : Module.End ℝ X) (1 : Module.End ℝ U) := ⟨fun a => a, fun c hc => by simpa using hc, fun a _ => ⟨rfl, rfl⟩⟩

theorem lift_pow (h1 : Lift Φ ρ ψ G g) (k : ℕ) : Lift Φ ρ ψ (G ^ k) (g ^ k) := by
  induction k with
  | zero => simpa using lift_one
  | succ k ih => rw [pow_succ, pow_succ]; exact lift_mul ih h1

theorem lift_unique (hρ : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) (hψ : IsCompleteFan (⊤ : Submodule ℝ X) ψ Φ) (h1 : Lift Φ ρ ψ G g) (h2 : Lift Φ ρ ψ H h)
    (he : ∀ z, g z = h z) : G = H := by
  obtain ⟨τ, hτ, h1⟩ := h1
  obtain ⟨τ', hτ', h2⟩ := h2
  refine span_ext hψ fun a ha => ?_
  rw [(h1 a ha).2, (h2 a ha).2, vtx_eq hρ (single_im hτ ha) (single_im hτ' ha) zero_le_one (by rw [one_smul, (h1 a ha).1, (h2 a ha).1, he])]

theorem lift_vtx (hρ : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) (h1 : Lift Φ ρ ψ G g) {a a' : ι} (ha : {a} ∈ Φ) (ha' : {a'} ∈ Φ) {t : ℝ} (ht : 0 ≤ t)
    (he : g (ρ a) = t • ρ a') : G (ψ a) = ψ a' := by
  obtain ⟨τ, hτ, h1⟩ := h1
  rw [(h1 a ha).2, vtx_eq hρ (single_im hτ ha) ha' ht (by rw [(h1 a ha).1, he])]

theorem pow_fix {G : Module.End ℝ X} {x : X} (h : G x = x) (k : ℕ) : (G ^ k) x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, h, ih]

end Lift

section Core
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem lin_ext {Y : Type} [AddCommGroup Y] [Module ℝ Y] {G H : (B →₀ ℝ) →ₗ[ℝ] Y} (h : ∀ i, G (simpleRoot i) = H (simpleRoot i)) : G = H := by
  refine Finsupp.lhom_ext fun i a => ?_
  have : (Finsupp.single i a : B →₀ ℝ) = a • simpleRoot i := by simp [simpleRoot]
  rw [this, map_smul, map_smul, h]

/-- `w` on `V ⊕ iV` -/
noncomputable def sg2 (cs : CoxeterSystem M W) (w : W) : Module.End ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap (σ cs w) (σ cs w)

/-- the conjugation on `V ⊕ iV` -/
noncomputable def cj (B : Type) : Module.End ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem sg2_apply (cs : CoxeterSystem M W) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : sg2 cs w z = (σ cs w z.1, σ cs w z.2) := rfl
theorem cj_apply (z : (B →₀ ℝ) × (B →₀ ℝ)) : cj B z = (z.1, -z.2) := rfl

theorem sg2_rot (cs : CoxeterSystem M W) (w : W) (θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : sg2 cs w (rot θ z) = rot θ (sg2 cs w z) := by
  simp only [sg2_apply, rot_apply, map_sub, map_add, map_smul]

theorem sg2_mul (cs : CoxeterSystem M W) (w w' : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : sg2 cs (w * w') z = sg2 cs w (sg2 cs w' z) := by
  simp only [sg2_apply, F16.Glue.geometricRepresentation_mul_apply]

theorem sg2_one (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : sg2 cs 1 z = z := by
  simp only [sg2_apply, F16.Glue.geometricRepresentation_one_apply]

theorem sg2_cj (cs : CoxeterSystem M W) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : sg2 cs w (cj B z) = cj B (sg2 cs w z) := by
  simp only [sg2_apply, cj_apply, map_neg]

theorem cj_cj (z : (B →₀ ℝ) × (B →₀ ℝ)) : cj B (cj B z) = z := by simp only [cj_apply, neg_neg]

theorem cj_rot (θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : cj B (rot θ z) = rot (-θ) (cj B z) := by
  simp only [cj_apply, rot_apply, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ ?_ <;> simp only <;> module

theorem cj_real (x : B →₀ ℝ) : cj B (x, 0) = (x, 0) := by simp [cj_apply]
theorem sg2_real (cs : CoxeterSystem M W) (w : W) (x : B →₀ ℝ) : sg2 cs w (x, 0) = (σ cs w x, 0) := by simp [sg2_apply]

/-- a group element that fixes all fundamental weights is `1` -/
theorem weights_fix (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {w : W} (h : ∀ i, σ cs w (ω i) = ω i) : w = 1 := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun x => ?_)
  rw [F16.Glue.geometricRepresentation_one_apply, FANREAL.expand cs hω x, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h]

theorem simple_omega (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {i j : B} (h : j ≠ i) : σ cs (cs.simple j) (ω i) = ω i := by
  have h1 : fm M (simpleRoot j) (ω i) = 0 := by rw [hω i j, ite_eq_right h]
  rw [F16.Glue.geometricRepresentation_simple_apply, h1]; simp

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι]

/-- the data of the core: two complete fans `ρ` (in `V ⊕ iV`) and `ψ` (in `X`) with one complex `Φ`, and the lifted symmetries -/
structure Data (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (L : ℕ) (Φ : Finset (Finset ι)) (ρ : ι → (B →₀ ℝ) × (B →₀ ℝ)) (ψ : ι → X)
    (D : W → Module.End ℝ X) (A C : Module.End ℝ X) (b e : B → ι) : Prop where
  hM : F16.IsIrreducible M
  hω : IsFundamentalWeights M ω
  hL : 3 ≤ L
  hρ : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) ρ Φ
  hψ : IsCompleteFan (⊤ : Submodule ℝ X) ψ Φ
  hdim : Module.finrank ℝ X = 2 * Fintype.card B
  hD : ∀ w, Lift Φ ρ ψ (D w) (sg2 cs w)
  hA : Lift Φ ρ ψ A (rot (2 * (Real.pi / (L : ℝ))))
  hC : Lift Φ ρ ψ C (cj B)
  hbe : ∃ f ∈ Φ, ∀ i, b i ∈ f ∧ e i ∈ f
  hb : ∀ i, ∃ t : ℝ, 0 < t ∧ ρ (b i) = t • ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ))
  he : ∀ i, ∃ t : ℝ, 0 < t ∧ ρ (e i) = t • rot (Real.pi / (L : ℝ)) ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ))
  hty : ∀ (w : W) (i j : B) (t : ℝ), 0 < t → σ cs w (ω i) = t • ω j → i = j
  hall : ∀ a, {a} ∈ Φ → ∃ (n : ℕ) (w : W) (i : B) (t : ℝ), 0 < t ∧ ρ a = t • rot ((n : ℝ) * (Real.pi / (L : ℝ))) ((σ cs w (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ))

variable {cs : CoxeterSystem M W} {ω : B → B →₀ ℝ} {L : ℕ} {Φ : Finset (Finset ι)} {ρ : ι → (B →₀ ℝ) × (B →₀ ℝ)} {ψ : ι → X}
  {D : W → Module.End ℝ X} {A C : Module.End ℝ X} {b e : B → ι}

namespace Data
variable (d : Data cs ω L Φ ρ ψ D A C b e)
include d

theorem b_mem (i : B) : {b i} ∈ Φ := by
  obtain ⟨f, hf, h⟩ := d.hbe
  exact single_mem d.hρ hf (h i).1

theorem e_mem (i : B) : {e i} ∈ Φ := by
  obtain ⟨f, hf, h⟩ := d.hbe
  exact single_mem d.hρ hf (h i).2

theorem b_inj : Function.Injective b := by
  intro i j h
  obtain ⟨t, ht, h1⟩ := d.hb i
  obtain ⟨t', ht', h2⟩ := d.hb j
  rw [h, h2] at h1
  have h3 : t' • ω j = t • ω i := congrArg Prod.fst h1
  refine d.hty 1 i j (t⁻¹ * t') (mul_pos (inv_pos.2 ht) ht') ?_
  rw [F16.Glue.geometricRepresentation_one_apply, mul_smul, h3, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

theorem D_mul (w w' : W) : D (w * w') = D w * D w' :=
  lift_unique d.hρ d.hψ (d.hD _) (lift_mul (d.hD w) (d.hD w')) fun z => sg2_mul cs w w' z

theorem D_one : D 1 = 1 := lift_unique d.hρ d.hψ (d.hD _) lift_one fun z => sg2_one cs z

theorem D_mul_apply (w w' : W) (x : X) : D (w * w') x = D w (D w' x) := by rw [d.D_mul]; rfl

theorem D_inv (w : W) (x : X) : D w (D w⁻¹ x) = x := by rw [← d.D_mul_apply, mul_inv_cancel, d.D_one]; rfl

theorem D_pow (w : W) (k : ℕ) : D (w ^ k) = D w ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, d.D_one]
  | succ k ih => rw [pow_succ, pow_succ, d.D_mul, ih]

theorem C_C (x : X) : C (C x) = x := by
  have : C * C = 1 := lift_unique d.hρ d.hψ (lift_mul d.hC d.hC) lift_one fun z => cj_cj z
  exact DFunLike.congr_fun this x

theorem C_D (w : W) (x : X) : C (D w x) = D w (C x) := by
  have : C * D w = D w * C := lift_unique d.hρ d.hψ (lift_mul d.hC (d.hD w)) (lift_mul (d.hD w) d.hC) fun z => (sg2_cj cs w z).symm
  exact DFunLike.congr_fun this x

theorem A_D (w : W) (x : X) : A (D w x) = D w (A x) := by
  have : A * D w = D w * A := lift_unique d.hρ d.hψ (lift_mul d.hA (d.hD w)) (lift_mul (d.hD w) d.hA) fun z => by
    rw [Module.End.mul_apply, Module.End.mul_apply]; exact (sg2_rot cs w _ z).symm
  exact DFunLike.congr_fun this x

theorem ACAC (x : X) : A (C (A (C x))) = x := by
  have : A * (C * (A * C)) = 1 := lift_unique d.hρ d.hψ (lift_mul d.hA (lift_mul d.hC (lift_mul d.hA d.hC))) lift_one fun z => by
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply, cj_rot, cj_cj, ← rot_add, add_neg_cancel, rot_zero]
  exact DFunLike.congr_fun this x

theorem L_pos : (0 : ℝ) < L := by have := d.hL; exact Nat.cast_pos.2 (by omega)

theorem A_pow_L : A ^ L = 1 := lift_unique d.hρ d.hψ (lift_pow d.hA L) lift_one fun z => by
  have h1 := rot_two_pi_mul (V := B →₀ ℝ) 1 z
  rw [rot_pow, show (L : ℝ) * (2 * (Real.pi / (L : ℝ))) = ((1 : ℤ) : ℝ) * (2 * Real.pi) by have := d.L_pos; push_cast; field_simp, h1]
  rfl

/-- (2.1): the map `ζ^4` has no fixed vector in `X` but `0` -/
theorem AA_fix {u : X} (h : A (A u) = u) : u = 0 := by
  obtain ⟨c, hc, l, hl, hu⟩ := pos_rep d.hψ u
  obtain ⟨τ, hτ, h1⟩ := lift_mul d.hA d.hA
  have hcar : c.image τ = c := carrier_fix d.hψ hτ (fun a ha => (h1 a ha).2) hc hl (by rw [← hu]; exact h)
  have hinj : Set.InjOn τ c := Finset.card_image_iff.1 (by rw [hcar])
  have hfix : rot (2 * (Real.pi / (L : ℝ)) + 2 * (Real.pi / (L : ℝ))) (∑ a ∈ c, ρ a) = ∑ a ∈ c, ρ a := by
    have h2 : ∑ a ∈ c, ρ (τ a) = ∑ a ∈ c, ρ a := by
      rw [← Finset.sum_image (f := ρ) hinj, hcar]
    rw [rot_add]
    refine Eq.trans ?_ h2
    show (rot (2 * (Real.pi / (L : ℝ))) * rot (2 * (Real.pi / (L : ℝ))) : Module.End ℝ ((B →₀ ℝ) × (B →₀ ℝ))) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => ((h1 a (single_mem d.hρ hc ha)).1).symm
  have hcos : Real.cos (2 * (Real.pi / (L : ℝ)) + 2 * (Real.pi / (L : ℝ))) ≠ 1 := by
    intro h2
    have hpi := Real.pi_pos
    have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast d.hL
    have h3 : Real.pi / (L : ℝ) ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) hL3
    have h4 : 0 < Real.pi / (L : ℝ) := div_pos hpi d.L_pos
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h2
    linarith
  have hs := rot_fix hcos hfix
  have hce : c = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    have := ROTCM.eq_zero_of (d.hρ.2.2.1 c hc) (f := fun _ => 1) (by simpa using hs) ha
    exact one_ne_zero this
  rw [hu, hce]; simp

/-- (2.2): the sum `U + A U` is direct -/
theorem direct {u u' : X} (hu : C u = u) (hu' : C u' = u') (h : u + A u' = 0) : u = 0 ∧ u' = 0 := by
  have h1 := congrArg C h
  rw [map_add, hu, map_zero] at h1
  have h2 : C (A u') = A u' := by rw [eq_neg_of_add_eq_zero_right h1, ← eq_neg_of_add_eq_zero_right h]
  have h3 : A (A u') = u' := by
    have := d.ACAC u'
    rwa [hu', h2] at this
  have h4 := d.AA_fix h3
  rw [h4, map_zero, add_zero] at h
  exact ⟨h, h4⟩

theorem direct2 {u1 u1' u2 u2' : X} (h1 : C u1 = u1) (h1' : C u1' = u1') (h2 : C u2 = u2) (h2' : C u2' = u2') (h : u1 + A u1' = u2 + A u2') :
    u1 = u2 ∧ u1' = u2' := by
  have := d.direct (u := u1 - u2) (u' := u1' - u2') (by rw [map_sub, h1, h2]) (by rw [map_sub, h1', h2'])
    (by rw [map_sub, sub_add_sub_comm, h, sub_self])
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

theorem C_q (i : B) : C (ψ (b i)) = ψ (b i) := by
  obtain ⟨t, ht, h1⟩ := d.hb i
  refine lift_vtx d.hρ d.hC (d.b_mem i) (d.b_mem i) zero_le_one ?_
  rw [h1, map_smul, cj_real, one_smul]

/-- the real part `U` of `X` has the basis `ψ (b i)`, and `X = U + A U` -/
theorem real_part : (∀ u : X, C u = u → ∃ a : B → ℝ, u = ∑ i, a i • ψ (b i)) ∧ ∀ x : X, ∃ u u' : X, C u = u ∧ C u' = u' ∧ x = u + A u' := by
  let U : Submodule ℝ X := LinearMap.eqLocus C LinearMap.id
  have hU : ∀ u, u ∈ U ↔ C u = u := fun u => LinearMap.mem_eqLocus
  let j : (U × U) →ₗ[ℝ] X := LinearMap.coprod U.subtype (A.comp U.subtype)
  have hj : ∀ p, j p = (p.1 : X) + A (p.2 : X) := fun p => LinearMap.coprod_apply _ _ _
  have hjinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun p hp => ?_
    rw [hj] at hp
    have := d.direct ((hU _).1 p.1.2) ((hU _).1 p.2.2) hp
    exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)
  have h1 : 2 * Module.finrank ℝ U ≤ 2 * Fintype.card B := by
    have := LinearMap.finrank_le_finrank_of_injective hjinj
    rw [Module.finrank_prod, d.hdim] at this; omega
  let q : B → U := fun i => ⟨ψ (b i), (hU _).2 (d.C_q i)⟩
  have hq : LinearIndependent ℝ q := by
    obtain ⟨f, hf, h⟩ := d.hbe
    refine LinearIndependent.of_comp U.subtype ?_
    have h2 := (d.hψ.2.2.1 f hf).comp (fun i : B => (⟨b i, (h i).1⟩ : f)) fun i i' hi => d.b_inj (congrArg Subtype.val hi)
    exact h2
  have h2 : Fintype.card B ≤ Module.finrank ℝ U := hq.fintype_card_le_finrank
  have h3 : Module.finrank ℝ U = Fintype.card B := by omega
  have hspan := hq.span_eq_top_of_card_eq_finrank' h3.symm
  refine ⟨fun u hu => ?_, fun x => ?_⟩
  · have h4 : (⟨u, (hU u).2 hu⟩ : U) ∈ Submodule.span ℝ (Set.range q) := by rw [hspan]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h4
    refine ⟨a, ?_⟩
    have := congrArg (U.subtype) ha
    rw [map_sum] at this
    exact this.symm
  · have hfin : Module.finrank ℝ (U × U) = Module.finrank ℝ X := by rw [Module.finrank_prod, d.hdim]; omega
    obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hjinj x
    exact ⟨p.1, p.2, (hU _).1 p.1.2, (hU _).1 p.2.2, by rw [← hp, hj]⟩

/-- an element of `W` that fixes all `ψ (b i)` is `1` -/
theorem D_fix {w : W} (h : ∀ i, D w (ψ (b i)) = ψ (b i)) : w = 1 := by
  refine weights_fix cs d.hω fun i => ?_
  obtain ⟨τ, hτ, h1⟩ := d.hD w
  have h2 := h1 _ (d.b_mem i)
  have h3 : τ (b i) = b i := vtx_eq d.hψ (single_im hτ (d.b_mem i)) (d.b_mem i) zero_le_one (by rw [one_smul, ← h2.2, h])
  obtain ⟨t, ht, h4⟩ := d.hb i
  have h5 := h2.1
  rw [h3, h4, map_smul, sg2_real] at h5
  have h6 : t • ω i = t • σ cs w (ω i) := congrArg Prod.fst h5
  exact (smul_right_injective _ ht.ne' h6).symm

theorem D_simple_q {i j : B} (h : j ≠ i) : D (cs.simple j) (ψ (b i)) = ψ (b i) := by
  obtain ⟨t, ht, h4⟩ := d.hb i
  refine lift_vtx d.hρ (d.hD _) (d.b_mem i) (d.b_mem i) zero_le_one ?_
  rw [h4, map_smul, sg2_real, simple_omega cs d.hω h, one_smul]

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h => by
  have := F16.Glue.orderOf_simple cs i
  rw [h, orderOf_one] at this; omega

theorem D_simple_q_ne (i : B) : D (cs.simple i) (ψ (b i)) ≠ ψ (b i) := fun h =>
  d.simple_ne_one i (d.D_fix fun j => by
    by_cases hj : i = j
    · rw [← hj]; exact h
    · exact d.D_simple_q hj)

theorem D_ss (i : B) (x : X) : D (cs.simple i) (D (cs.simple i) x) = x := by
  rw [← d.D_mul_apply, cs.simple_mul_simple_self, d.D_one]; rfl

end Data

/-! ### the vectors `β i` -/

structure Frame (cs : CoxeterSystem M W) (ψ : ι → X) (D : W → Module.End ℝ X) (C : Module.End ℝ X) (b : B → ι) (Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (β : B → X)
    (m : B → ℝ) : Prop where
  qs : ∀ u v, Q u v = Q v u
  qp : ∀ u, u ≠ 0 → 0 < Q u u
  qi : ∀ w u v, Q (D w u) (D w v) = Q u v
  mp : ∀ i, 0 < m i
  cb : ∀ i, C (β i) = β i
  bq : ∀ i j, Q (β i) (ψ (b j)) = if i = j then m i else 0
  bb : ∀ i, Q (β i) (β i) = 1
  rf : ∀ i u, C u = u → D (cs.simple i) u = u - (2 * Q (β i) u) • β i

theorem exists_frame (d : Data cs ω L Φ ρ ψ D A C b e) : ∃ Q β m, Frame cs ψ D C b Q β m := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨Q, qs, qp, q, hq⟩ := exists_form D 1 d.D_one
  have qi : ∀ w u v, Q (D w u) (D w v) = Q u v := by
    intro w u v
    rw [hq, hq, ← Equiv.sum_comp (Equiv.mulRight w) (fun j => q (D j u) (D j v))]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show Equiv.mulRight w j = j * w from rfl, d.D_mul_apply, d.D_mul_apply]
  have hex : ∀ i, ∃ (β : X) (m : ℝ), 0 < m ∧ C β = β ∧ (∀ j, Q β (ψ (b j)) = if i = j then m else 0) ∧ Q β β = 1 ∧
      ∀ u, C u = u → D (cs.simple i) u = u - (2 * Q β u) • β := by
    intro i
    set S := D (cs.simple i) with hS
    set d0 := ψ (b i) - S (ψ (b i)) with hd0
    have hne : d0 ≠ 0 := fun h => d.D_simple_q_ne i (sub_eq_zero.1 h).symm
    have hN := qp d0 hne
    set N := Real.sqrt (Q d0 d0) with hNd
    have hNpos : 0 < N := Real.sqrt_pos.2 hN
    have hNN : N * N = Q d0 d0 := Real.mul_self_sqrt hN.le
    have h1 : ∀ j, i ≠ j → Q d0 (ψ (b j)) = 0 := fun j hj => by
      have h2 := qi (cs.simple i) (ψ (b i)) (ψ (b j))
      rw [d.D_simple_q hj] at h2
      rw [hd0, map_sub, LinearMap.sub_apply, h2, sub_self]
    have h2 : 2 * Q d0 (ψ (b i)) = Q d0 d0 := by
      have h3 := qi (cs.simple i) (ψ (b i)) (ψ (b i))
      have h4 : Q d0 d0 = Q (ψ (b i)) (ψ (b i)) - Q (ψ (b i)) (S (ψ (b i))) - (Q (S (ψ (b i))) (ψ (b i)) - Q (S (ψ (b i))) (S (ψ (b i)))) := by
        rw [hd0]; simp only [map_sub, LinearMap.sub_apply]; ring
      have h5 : Q d0 (ψ (b i)) = Q (ψ (b i)) (ψ (b i)) - Q (S (ψ (b i))) (ψ (b i)) := by
        rw [hd0]; simp only [map_sub, LinearMap.sub_apply]
      rw [h4, h5, h3, qs (ψ (b i)) (S (ψ (b i)))]; ring
    have h3 : ∀ x, Q (N⁻¹ • d0) x = N⁻¹ * Q d0 x := fun x => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hbq : ∀ j, Q (N⁻¹ • d0) (ψ (b j)) = if i = j then N / 2 else 0 := fun j => by
      rw [h3]
      split_ifs with h
      · subst h
        have h4 : Q d0 (ψ (b i)) = N * N / 2 := by rw [hNN]; linarith
        rw [h4]; field_simp
      · rw [h1 j h, mul_zero]
    refine ⟨N⁻¹ • d0, N / 2, half_pos hNpos, ?_, hbq, ?_, fun u hu => ?_⟩
    · rw [map_smul, hd0, map_sub, d.C_D, d.C_q]
    · rw [h3, map_smul, smul_eq_mul, ← hNN]; field_simp
    · obtain ⟨a, rfl⟩ := d.real_part.1 u hu
      let R : X →ₗ[ℝ] X := LinearMap.id - ((2 : ℝ) • Q (N⁻¹ • d0)).smulRight (N⁻¹ • d0)
      have hR : ∀ x, R x = x - (2 * Q (N⁻¹ • d0) x) • (N⁻¹ • d0) := fun x => rfl
      rw [← hR, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, hR, hbq]
      congr 1
      by_cases h : i = j
      · subst h
        rw [ite_eq_left rfl, show 2 * (N / 2) = N by ring, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul, hd0, sub_sub_cancel]
      · rw [ite_eq_right h, mul_zero, zero_smul, sub_zero, d.D_simple_q h]
  choose β m h1 h2 h3 h4 h5 using hex
  exact ⟨Q, β, m, qs, qp, qi, h1, h2, h3, h4, h5⟩

namespace Frame
variable {Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {β : B → X} {m : B → ℝ}

theorem q_sum (r : Frame cs ψ D C b Q β m) (i : B) (a : B → ℝ) : Q (β i) (∑ k, a k • ψ (b k)) = a i * m i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, r.bq, ite_eq_left rfl, smul_eq_mul]
  · intro k _ hk; rw [map_smul, r.bq, ite_eq_right (Ne.symm hk), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- a vector of the real part that is orthogonal to all `β i` is `0` -/
theorem q_zero (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) {u : X} (hu : C u = u) (h : ∀ i, Q (β i) u = 0) : u = 0 := by
  obtain ⟨a, rfl⟩ := d.real_part.1 u hu
  refine Finset.sum_eq_zero fun i _ => ?_
  have := h i
  rw [r.q_sum] at this
  rw [(mul_eq_zero.1 this).resolve_right (r.mp i).ne', zero_smul]

/-- the sign coherence of the vectors `w β i` -/
theorem coherent (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) {w : W} {i i' j' : B} {x y : ℝ} (hij : i' ≠ j')
    (h : D w (β i) = x • β i' + y • β j') (hx : 0 < x) (hy : y < 0) : False := by
  classical
  let c : B → ℝ := fun k => if k = i' then -y / m i' else if k = j' then x / m j' else 1
  have hc : ∀ k, 0 < c k := fun k => by
    simp only [c]
    split_ifs
    · exact div_pos (neg_pos.2 hy) (r.mp _)
    · exact div_pos hx (r.mp _)
    · exact one_pos
  have hci : c i' = -y / m i' := by simp only [c, ite_true]
  have hcj : c j' = x / m j' := by simp only [c, ite_eq_right hij.symm, ite_true]
  set p := ∑ k, c k • ψ (b k) with hp
  have hCp : C p = p := by rw [hp, map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, d.C_q]
  have h1 : Q (D w (β i)) p = 0 := by
    rw [h, map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hp, r.q_sum, r.q_sum, hci, hcj,
      div_mul_cancel₀ _ (r.mp _).ne', div_mul_cancel₀ _ (r.mp _).ne', smul_eq_mul, smul_eq_mul]
    ring
  have h2 : Q (β i) (D w⁻¹ p) = 0 := by rw [← r.qi w, d.D_inv, h1]
  have h3 : D (w * cs.simple i * w⁻¹) p = p := by
    rw [d.D_mul_apply, d.D_mul_apply, r.rf i _ (by rw [d.C_D, hCp]), h2, mul_zero, zero_smul, sub_zero, d.D_inv]
  obtain ⟨f, hf, hbe⟩ := d.hbe
  have hface : Finset.univ.image b ∈ Φ := d.hρ.1.2 _ hf _ fun a ha => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha; exact (hbe k).1
  obtain ⟨τ, hτ, h4⟩ := d.hD (w * cs.simple i * w⁻¹)
  have hp2 : p = ∑ a ∈ Finset.univ.image b, Function.extend b c 0 a • ψ a := by
    rw [Finset.sum_image d.b_inj.injOn, hp]
    exact Finset.sum_congr rfl fun k _ => by rw [d.b_inj.extend_apply]
  have hcar := carrier_fix d.hψ hτ (fun a ha => (h4 a ha).2) hface (l := Function.extend b c 0) (fun a ha => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    rw [d.b_inj.extend_apply]; exact hc k) (by rw [← hp2]; exact h3)
  have h5 : w * cs.simple i * w⁻¹ = 1 := by
    refine weights_fix cs d.hω fun k => ?_
    have h6 : τ (b k) ∈ Finset.univ.image b := by
      rw [← hcar]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h6
    have h7 := (h4 _ (d.b_mem k)).1
    obtain ⟨t, ht, h8⟩ := d.hb k
    obtain ⟨t', ht', h9⟩ := d.hb l
    rw [← hl, h9, h8, map_smul, sg2_real] at h7
    have h10 : t' • ω l = t • σ cs (w * cs.simple i * w⁻¹) (ω k) := congrArg Prod.fst h7
    have h11 : σ cs (w * cs.simple i * w⁻¹) (ω k) = (t⁻¹ * t') • ω l := by rw [mul_smul, h10, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have h12 : k = l := d.hty _ _ _ _ (mul_pos (inv_pos.2 ht) ht') h11
    subst h12
    rw [h8] at h9
    have h13 : t • ω k = t' • ω k := congrArg Prod.fst h9
    rw [h11, mul_smul, ← h13, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  exact d.simple_ne_one i (conj_eq_one_iff.1 h5)

/-- (1.3): the angle between the mirrors of two simple reflections is `π / m_ij` -/
theorem gram (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) {i j : B} (hij : i ≠ j) : Q (β i) (β j) = -Real.cos (Real.pi / M i j) := by
  classical
  have hpi := Real.pi_pos
  set g := Q (β i) (β j) with hg
  have hji : Q (β j) (β i) = g := r.qs _ _
  have hv : β i - g • β j ≠ 0 := fun h => by
    have h1 := congrArg (fun u => Q u (ψ (b i))) h
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, r.bq, map_zero, LinearMap.zero_apply, ite_eq_right hij.symm, smul_zero, sub_zero,
      ite_true] at h1
    exact (r.mp i).ne' h1
  have hg2 : 0 < 1 - g * g := by
    have h1 := r.qp _ hv
    have h2 : Q (β i - g • β j) (β i - g • β j) = 1 - g * g := by
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, r.bb, hji, ← hg]; ring
    rwa [h2] at h1
  have hgl : -1 < g := by nlinarith
  have hgu : g < 1 := by nlinarith
  set φ := Real.arccos (-g) with hφ
  have hcos : Real.cos φ = -g := Real.cos_arccos (by linarith) (by linarith)
  have h0 : 0 < φ := Real.arccos_pos.2 (by linarith)
  have h1 : φ < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by
    rw [h, Real.cos_pi] at hcos; linarith
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have S1 : D (cs.simple i) (β i) = -β i := by rw [r.rf i _ (r.cb i), r.bb]; module
  have S2 : D (cs.simple i) (β j) = β j + (2 * Real.cos φ) • β i := by rw [r.rf i _ (r.cb j), hcos, ← hg]; module
  have R1 : D (cs.simple j) (β j) = -β j := by rw [r.rf j _ (r.cb j), r.bb]; module
  have R2 : D (cs.simple j) (β i) = β i + (2 * Real.cos φ) • β j := by rw [r.rf j _ (r.cb i), hcos, hji]; module
  have hG : ∀ t, D (cs.simple i * cs.simple j) (F φ (β i) (β j) t) = F φ (β i) (β j) (t + 2 * φ) := fun t => by
    rw [d.D_mul_apply]; exact F_step (D (cs.simple i)) (D (cs.simple j)) S1 S2 R1 R2 t
  have hF : ∀ (k : ℕ) (t : ℝ), D ((cs.simple i * cs.simple j) ^ k) (F φ (β i) (β j) t) = F φ (β i) (β j) (t + k * (2 * φ)) := fun k t => by
    rw [d.D_pow]; exact F_pow _ hG k t
  have F0 : F φ (β i) (β j) 0 = Real.sin φ • β i := by simp [F]
  have F1 : F φ (β i) (β j) φ = Real.sin φ • D (cs.simple i) (β j) := by
    rw [S2]; unfold F
    rw [show Real.sin (φ + φ) = 2 * Real.sin φ * Real.cos φ by rw [← Real.sin_two_mul]; congr 1; ring]
    module
  have b0 : β i = (Real.sin φ)⁻¹ • F φ (β i) (β j) 0 := by rw [F0, smul_smul, inv_mul_cancel₀ hsin.ne', one_smul]
  have b1 : D (cs.simple i) (β j) = (Real.sin φ)⁻¹ • F φ (β i) (β j) φ := by rw [F1, smul_smul, inv_mul_cancel₀ hsin.ne', one_smul]
  have hcoh : ∀ p : ℕ, ¬ (Real.sin (((p : ℝ) + 1) * φ) < 0 ∧ 0 < Real.sin ((p : ℝ) * φ)) := by
    rintro p ⟨hp1, hp2⟩
    have hi := inv_pos.2 hsin
    obtain ⟨k, hk | hk⟩ := p.even_or_odd'
    · refine r.coherent d (w := (cs.simple i * cs.simple j) ^ k) (i := i) hij.symm (x := (Real.sin φ)⁻¹ * Real.sin ((p : ℝ) * φ))
        (y := (Real.sin φ)⁻¹ * Real.sin (((p : ℝ) + 1) * φ)) ?_ (mul_pos hi hp2) (mul_neg_of_pos_of_neg hi hp1)
      conv_lhs => rw [b0]
      rw [map_smul, hF]; unfold F
      rw [show (0 : ℝ) + (k : ℝ) * (2 * φ) + φ = ((p : ℝ) + 1) * φ by rw [hk]; push_cast; ring, show (0 : ℝ) + (k : ℝ) * (2 * φ) = (p : ℝ) * φ by rw [hk]; push_cast; ring]
      module
    · refine r.coherent d (w := (cs.simple i * cs.simple j) ^ k * cs.simple i) (i := j) hij.symm (x := (Real.sin φ)⁻¹ * Real.sin ((p : ℝ) * φ))
        (y := (Real.sin φ)⁻¹ * Real.sin (((p : ℝ) + 1) * φ)) ?_ (mul_pos hi hp2) (mul_neg_of_pos_of_neg hi hp1)
      rw [d.D_mul_apply, b1, map_smul, hF]; unfold F
      rw [show φ + (k : ℝ) * (2 * φ) + φ = ((p : ℝ) + 1) * φ by rw [hk]; push_cast; ring, show φ + (k : ℝ) * (2 * φ) = (p : ℝ) * φ by rw [hk]; push_cast; ring]
      module
  obtain ⟨p, hp0, hp⟩ := num1 h0 h1 hcoh
  have hper : ∀ t, F φ (β i) (β j) (t + p * (2 * φ)) = F φ (β i) (β j) t := fun t => by
    unfold F
    rw [show t + (p : ℝ) * (2 * φ) + φ = (t + φ) + 2 * Real.pi by rw [← hp]; ring, show t + (p : ℝ) * (2 * φ) = t + 2 * Real.pi by rw [← hp]; ring, Real.sin_add_two_pi,
      Real.sin_add_two_pi]
  -- the element `(s_i s_j)^p` acts as the identity
  have hw1 : (cs.simple i * cs.simple j) ^ p = 1 := by
    set w := (cs.simple i * cs.simple j) ^ p with hw
    have w1 : D w (β i) = β i := by
      have h2 := hF p 0
      rw [hper, F0, map_smul] at h2
      exact smul_right_injective _ hsin.ne' h2
    have w2 : D w (β j) = β j := by
      have h2 := hF p φ
      rw [hper] at h2
      have h3 : F φ (β i) (β j) φ = Real.sin (φ + φ) • β i + Real.sin φ • β j := rfl
      rw [h3, map_add, map_smul, map_smul, w1] at h2
      exact smul_right_injective _ hsin.ne' (add_left_cancel h2)
    have w3 : ∀ k, k ≠ i → k ≠ j → D w (ψ (b k)) = ψ (b k) := fun k hki hkj => by
      rw [hw, d.D_pow]
      exact pow_fix (by rw [d.D_mul_apply, d.D_simple_q hkj.symm, d.D_simple_q hki.symm]) p
    refine d.D_fix fun k => ?_
    set z := D w (ψ (b k)) - ψ (b k) with hz
    have hCz : C z = z := by rw [hz, map_sub, d.C_D, d.C_q]
    have z0 : ∀ u, D w u = u → Q u z = 0 := fun u hu => by
      have h2 := r.qi w u (ψ (b k))
      rw [hu] at h2
      rw [hz, map_sub, h2, sub_self]
    obtain ⟨a, ha⟩ := d.real_part.1 z hCz
    have ai : a i = 0 := by
      have h2 := z0 _ w1
      rw [ha, r.q_sum] at h2
      exact (mul_eq_zero.1 h2).resolve_right (r.mp i).ne'
    have aj : a j = 0 := by
      have h2 := z0 _ w2
      rw [ha, r.q_sum] at h2
      exact (mul_eq_zero.1 h2).resolve_right (r.mp j).ne'
    have hzz : Q z z = 0 := by
      have h3 : Q z z = Q z (∑ l, a l • ψ (b l)) := by rw [← ha]
      rw [h3, map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [map_smul]
      by_cases hli : l = i
      · rw [hli, ai, zero_smul]
      by_cases hlj : l = j
      · rw [hlj, aj, zero_smul]
      rw [r.qs, z0 _ (w3 l hli hlj), smul_zero]
    have hz0 : z = 0 := by
      by_contra h2
      exact (r.qp z h2).ne' hzz
    exact sub_eq_zero.1 hz0
  have hdvd1 : M i j ∣ p := by
    rw [← F16.Glue.orderOf_simple_mul_simple cs i j]; exact orderOf_dvd_of_pow_eq_one hw1
  have hdvd2 : p ∣ M i j := by
    have h2 := hF (M i j) 0
    rw [cs.simple_mul_simple_pow i j, d.D_one] at h2
    have h3 : F φ (β i) (β j) 0 = F φ (β i) (β j) (0 + (M i j : ℝ) * (2 * φ)) := h2
    have h4 := congrArg (fun u => Q u (ψ (b j))) h3
    have h5 := congrArg (fun u => Q u (ψ (b i))) h3
    simp only [F, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, r.bq, ite_eq_right hij, ite_eq_right hij.symm, ite_true, smul_zero, zero_add, add_zero, smul_eq_mul,
      Real.sin_zero, zero_mul, mul_zero] at h4 h5
    have h6 : Real.sin ((M i j : ℝ) * (2 * φ)) = 0 := (mul_eq_zero.1 h4.symm).resolve_right (r.mp j).ne'
    have h7 : Real.sin φ = Real.sin ((M i j : ℝ) * (2 * φ) + φ) := mul_right_cancel₀ (r.mp i).ne' h5
    rw [Real.sin_add, h6, zero_mul, zero_add] at h7
    have h8 : Real.cos ((M i j : ℝ) * (2 * φ)) = 1 := by
      have : (Real.cos ((M i j : ℝ) * (2 * φ)) - 1) * Real.sin φ = 0 := by rw [sub_mul, ← h7]; ring
      linarith [(mul_eq_zero.1 this).resolve_right hsin.ne']
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h8
    have h9 : (n : ℝ) * p = M i j := by
      have : ((n : ℝ) * p - M i j) * φ = 0 := by
        have h10 : (n : ℝ) * (2 * ((p : ℝ) * φ)) = (M i j : ℝ) * (2 * φ) := by rw [hp]; exact hn
        linarith
      linarith [(mul_eq_zero.1 this).resolve_right h0.ne']
    have h10 : (n : ℤ) * p = M i j := by exact_mod_cast h9
    exact Int.natCast_dvd_natCast.1 ⟨n, by rw [← h10]; ring⟩
  have hpM : p = M i j := Nat.dvd_antisymm hdvd2 hdvd1
  have hp1 : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  have hφ2 : Real.pi / M i j = φ := by rw [← hpM, div_eq_iff hp1.ne', ← hp]; ring
  rw [hφ2, hcos, neg_neg]

end Frame

end Core

end SYMPOLY

namespace SYMPOLY

open F1 F16 F74

local notation "σ" => F16.CoxeterSystem.geometricRepresentation
local notation "fm" => F16.CoxeterMatrix.geometricForm

section Core
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι]
variable {cs : CoxeterSystem M W} {ω : B → B →₀ ℝ} {L : ℕ} {Φ : Finset (Finset ι)} {ρ : ι → (B →₀ ℝ) × (B →₀ ℝ)} {ψ : ι → X}
  {D : W → Module.End ℝ X} {A C : Module.End ℝ X} {b e : B → ι}
variable {Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {β : B → X} {m : B → ℝ}

/-- the linear map `V → X` with `α_i ↦ β_i` -/
noncomputable def TT (β : B → X) : (B →₀ ℝ) →ₗ[ℝ] X := Finsupp.linearCombination ℝ β

theorem TT_root (β : B → X) (i : B) : TT β (simpleRoot i) = β i := by simp [TT, simpleRoot]

/-- a rotation that maps a real vector to a positive multiple of it has cosine `1` -/
theorem rot_ang {η s : ℝ} {x : B →₀ ℝ} (hx : x ≠ 0) (hs : 0 < s) (h : rot η ((x, 0) : (B →₀ ℝ) × (B →₀ ℝ)) = s • ((x, 0) : (B →₀ ℝ) × (B →₀ ℝ))) :
    Real.cos η = 1 := by
  rw [rot_real] at h
  have h1 : Real.cos η • x = s • x := congrArg Prod.fst h
  have h2 : Real.sin η • x = s • (0 : B →₀ ℝ) := congrArg Prod.snd h
  rw [smul_zero] at h2
  have h3 : Real.cos η = s := smul_left_injective ℝ hx h1
  have h4 : Real.sin η = 0 := (smul_eq_zero.1 h2).resolve_right hx
  have h5 := Real.sin_sq_add_cos_sq η
  rw [h4] at h5
  have h6 : (Real.cos η - 1) * (Real.cos η + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h6 with h7 | h7
  · linarith
  · linarith

theorem omega_ne (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i : B) : ω i ≠ 0 := fun h => by
  have := hω i i
  rw [h, map_zero, ite_eq_left rfl] at this
  exact zero_ne_one this

/-- the integer in a multiple of `π / L` that is a multiple of `2π` -/
theorem int_of_ang {L : ℕ} (hL : (0 : ℝ) < L) {n : ℝ} {k : ℤ} (hn : n = (k : ℝ)) (h : Real.cos (n * (Real.pi / (L : ℝ))) = 1) : ∃ j : ℤ, k = ((2 * L : ℕ) : ℤ) * j := by
  obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).1 h
  refine ⟨j, ?_⟩
  have h1 : (k : ℝ) = 2 * (L : ℝ) * j := by
    have hpi := Real.pi_pos.ne'
    have h2 : (j : ℝ) * (2 * Real.pi) * L = k * Real.pi := by rw [hj, hn]; field_simp
    have h3 : (2 * (L : ℝ) * j - k) * Real.pi = 0 := by linarith
    linarith [(mul_eq_zero.1 h3).resolve_right hpi]
  have h2 : (k : ℝ) = ((((2 * L : ℕ) : ℤ) * j : ℤ) : ℝ) := by push_cast; exact h1
  exact_mod_cast h2

namespace Frame

theorem C_T (r : Frame cs ψ D C b Q β m) (x : B →₀ ℝ) : C (TT β x) = TT β x := by
  have : C.comp (TT β) = TT β := lin_ext fun i => by rw [LinearMap.comp_apply, TT_root, r.cb]
  exact DFunLike.congr_fun this x

theorem T_form (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) (x y : B →₀ ℝ) : Q (TT β x) (TT β y) = fm M x y := by
  have : Q.compl₁₂ (TT β) (TT β) = fm M := lin_ext fun i => lin_ext fun j => by
    rw [LinearMap.compl₁₂_apply, TT_root, TT_root]
    by_cases h : i = j
    · subst h
      rw [r.bb, F16.Glue.geometricForm_simpleRoot_self]
    · rw [r.gram d h, F16.Glue.geometricForm_simpleRoot_simpleRoot]
  rw [← this, LinearMap.compl₁₂_apply]

theorem D_T (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) (w : W) : ∀ x : B →₀ ℝ, D w (TT β x) = TT β (σ cs w x) := by
  induction w using cs.simple_induction with
  | simple i =>
    intro x
    rw [r.rf i _ (r.C_T x), F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, TT_root]
    congr 3
    rw [← TT_root β i, r.T_form d]
  | one => intro x; rw [d.D_one, F16.Glue.geometricRepresentation_one_apply]; rfl
  | mul w w' h h' => intro x; rw [d.D_mul_apply, h', h, F16.Glue.geometricRepresentation_mul_apply]

theorem T_inj (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) {x : B →₀ ℝ} (h : TT β x = 0) : x = 0 := by
  by_contra hx
  have h1 := F16.Glue.geometricForm_pos cs x hx
  rw [← r.T_form d, h, map_zero] at h1
  exact lt_irrefl _ h1

theorem T_inj2 (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) {x y : B →₀ ℝ} (h : TT β x = TT β y) : x = y :=
  sub_eq_zero.1 (r.T_inj d (by rw [map_sub, h, sub_self]))

theorem T_surj (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) {u : X} (hu : C u = u) : ∃ y, u = TT β y := by
  refine ⟨∑ k, Q (β k) u • ω k, sub_eq_zero.1 (r.q_zero d (by rw [map_sub, hu, r.C_T]) fun i => ?_)⟩
  rw [map_sub]
  conv_lhs => rw [← TT_root β i]
  rw [r.T_form d, FANREAL.pairing d.hω, TT_root, sub_self]

theorem q_eq (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) (i : B) : ψ (b i) = m i • TT β (ω i) := by
  refine sub_eq_zero.1 (r.q_zero d (by rw [map_sub, d.C_q, map_smul, r.C_T]) fun j => ?_)
  have h1 : Q (β j) (TT β (ω i)) = if j = i then 1 else 0 := by rw [← TT_root β j, r.T_form d]; exact d.hω i j
  rw [map_sub, r.bq, map_smul, h1]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- (2.3): `ζ^2 + ζ^(-2)` is a scalar on the real part -/
theorem scalar (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) : ∃ k : ℝ, ∀ x, A (TT β x) + C (A (TT β x)) = k • TT β x := by
  have hβ0 : ∀ i, β i ≠ 0 := fun i h => by
    have := r.bb i
    rw [h, map_zero] at this; exact zero_ne_one this
  have h1 : ∀ i, ∃ k : ℝ, A (β i) + C (A (β i)) = k • β i := fun i => by
    obtain ⟨y, hy⟩ := r.T_surj d (u := A (β i) + C (A (β i))) (by rw [map_add, d.C_C, add_comm])
    have h2 : D (cs.simple i) (β i) = -β i := by rw [r.rf i _ (r.cb i), r.bb]; module
    have h3 : D (cs.simple i) (A (β i) + C (A (β i))) = -(A (β i) + C (A (β i))) := by
      rw [map_add, ← d.C_D, ← d.A_D, h2, map_neg, map_neg]; abel
    rw [hy, r.D_T d, ← map_neg] at h3
    have h4 := r.T_inj2 d h3
    rw [F16.Glue.geometricRepresentation_simple_apply] at h4
    refine ⟨fm M (simpleRoot i) y, ?_⟩
    have h5 : y = fm M (simpleRoot i) y • simpleRoot i := by
      calc y = (1 / 2 : ℝ) • (y - -y) := by module
        _ = (1 / 2 : ℝ) • (y - (y - (2 * fm M (simpleRoot i) y) • simpleRoot i)) := by rw [h4]
        _ = fm M (simpleRoot i) y • simpleRoot i := by module
    rw [hy]
    conv_lhs => rw [h5]
    rw [map_smul, TT_root]
  choose k hk using h1
  have hadj : ∀ i j, (F16.coxeterGraph M).Adj i j → k i = k j := fun i j h => by
    obtain ⟨hij, h2⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    have hM2 : M i j ≠ 2 := by
      rcases h2 with h2 | h2
      · exact h2
      · rwa [M.symmetric j i] at h2
    have hM0 := F16.Glue.coxeterMatrix_ne_zero cs i j
    have hM1 := M.off_diagonal i j hij
    have hM3 : (3 : ℝ) ≤ M i j := by
      have : 3 ≤ M i j := by omega
      exact_mod_cast this
    have hpi := Real.pi_pos
    have hcos : 0 < Real.cos (Real.pi / M i j) := by
      have h3 : Real.pi / (M i j : ℝ) ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) hM3
      have h4 : 0 < Real.pi / (M i j : ℝ) := div_pos hpi (by linarith)
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hg := r.gram d hij
    set g := Q (β i) (β j) with hgd
    have hg0 : g ≠ 0 := by rw [hg]; exact (neg_neg_of_pos hcos).ne
    have h5 : D (cs.simple i) (β j) = β j - (2 * g) • β i := r.rf i _ (r.cb j)
    have h6 : D (cs.simple i) (A (β j) + C (A (β j))) = (A (β j) + C (A (β j))) - (2 * g) • (A (β i) + C (A (β i))) := by
      rw [map_add, ← d.C_D, ← d.A_D, h5]
      simp only [map_sub, map_smul]; module
    rw [hk, hk, map_smul, h5] at h6
    have h7 : (2 * g * (k i - k j)) • β i = 0 := by
      have h8 : (2 * g * (k i - k j)) • β i = k j • (β j - (2 * g) • β i) - (k j • β j - (2 * g) • k i • β i) := by module
      rw [h8, h6, sub_self]
    have h8 := (smul_eq_zero.1 h7).resolve_right (hβ0 i)
    have h9 := (mul_eq_zero.1 h8).resolve_left (mul_ne_zero two_ne_zero hg0)
    linarith
  have hwalk : ∀ {u v : B} (_ : (F16.coxeterGraph M).Walk u v), k u = k v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨i0⟩ := d.hM.1
  refine ⟨k i0, fun x => ?_⟩
  have h2 : A.comp (TT β) + C.comp (A.comp (TT β)) = k i0 • TT β := lin_ext fun i => by
    obtain ⟨p⟩ := d.hM.2.preconnected i0 i
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, TT_root]
    rw [hk, hwalk p]
  exact DFunLike.congr_fun h2 x

theorem AAT {k : ℝ} (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) (hk : ∀ x, A (TT β x) + C (A (TT β x)) = k • TT β x) (x : B →₀ ℝ) :
    A (A (TT β x)) = k • A (TT β x) - TT β x := by
  have h1 := congrArg A (hk x)
  have h2 := d.ACAC (TT β x)
  rw [r.C_T] at h2
  rw [map_add, h2, map_smul] at h1
  rw [← h1, add_sub_cancel_right]

theorem scalar_lt {k : ℝ} (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) (hk : ∀ x, A (TT β x) + C (A (TT β x)) = k • TT β x) :
    -2 < k ∧ k < 2 := by
  have hL0 : 0 < L := by have := d.hL; omega
  obtain ⟨Q2, q2s, q2p, q, hq⟩ := exists_form (fun j : Fin L => ((A ^ (j : ℕ) : Module.End ℝ X) : X →ₗ[ℝ] X)) ⟨0, hL0⟩ (by show A ^ 0 = _; rw [pow_zero]; rfl)
  have hinv : ∀ u v, Q2 (A u) (A v) = Q2 u v := fun u v => by
    let f : ℕ → ℝ := fun j => q ((A ^ j) u) ((A ^ j) v)
    have h1 : Q2 u v = ∑ j ∈ Finset.range L, f j := by rw [hq, ← Fin.sum_univ_eq_sum_range]
    have h2 : Q2 (A u) (A v) = ∑ j ∈ Finset.range L, f (j + 1) := by
      rw [hq, ← Fin.sum_univ_eq_sum_range (fun j => f (j + 1))]
      exact Finset.sum_congr rfl fun j _ => by simp only [f, pow_succ, Module.End.mul_apply]
    have h3 : f L = f 0 := by simp only [f, d.A_pow_L, pow_zero]
    have h4 := Finset.sum_range_succ f L
    have h5 := Finset.sum_range_succ' f L
    rw [h1, h2]; linarith
  obtain ⟨i0⟩ := d.hM.1
  set u := TT β (simpleRoot i0) with hu
  have hu0 : u ≠ 0 := fun h => F16.Glue.simpleRoot_ne_zero i0 (r.T_inj d h)
  have h1 := r.AAT d hk (simpleRoot i0)
  rw [← hu] at h1
  have hN := q2p u hu0
  have h2 : Q2 (A (A u)) (A u) = Q2 (A u) u := hinv _ _
  have h3 : Q2 (A u) (A u) = Q2 u u := hinv _ _
  have h4 : Q2 u (A u) = Q2 (A u) u := q2s _ _
  rw [h1, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h3, h4] at h2
  have n1 : A u - u ≠ 0 := fun h => by
    have h5 : A u = u := sub_eq_zero.1 h
    exact hu0 (d.AA_fix (by rw [h5, h5]))
  have n2 : A u + u ≠ 0 := fun h => by
    have h5 : A u = -u := eq_neg_of_add_eq_zero_left h
    exact hu0 (d.AA_fix (by rw [h5, map_neg, h5, neg_neg]))
  have p1 := q2p _ n1
  have p2 := q2p _ n2
  have e1 : Q2 (A u - u) (A u - u) = 2 * Q2 u u - 2 * Q2 (A u) u := by
    simp only [map_sub, LinearMap.sub_apply]; rw [h3, h4]; ring
  have e2 : Q2 (A u + u) (A u + u) = 2 * Q2 u u + 2 * Q2 (A u) u := by
    simp only [map_add, LinearMap.add_apply]; rw [h3, h4]; ring
  rw [e1] at p1
  rw [e2] at p2
  constructor
  · by_contra h
    have := not_lt.1 h
    nlinarith
  · by_contra h
    have := not_lt.1 h
    nlinarith

/-- (2.4) and (2.5) for the vertices at the time `1` -/
theorem odd (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) (i : B) : ∃ c : ℝ, c ≠ 0 ∧ ψ (e i) = c • (TT β (ω i) + A (TT β (ω i))) := by
  obtain ⟨t, ht, h1⟩ := d.he i
  have hAC : A (C (ψ (e i))) = ψ (e i) := by
    have := lift_vtx d.hρ (lift_mul d.hA d.hC) (d.e_mem i) (d.e_mem i) zero_le_one (by
      show rot _ (cj B (ρ (e i))) = _
      rw [h1, map_smul, map_smul, cj_rot, cj_real, ← rot_add, one_smul]
      congr 2; congr 1; ring)
    exact this
  obtain ⟨u, u', hu, hu', h2⟩ := d.real_part.2 (ψ (e i))
  have h3 : u' + A u = u + A u' := by
    have h4 := hAC
    rw [h2, map_add, map_add, hu] at h4
    have h5 := d.ACAC u'
    rw [hu'] at h5
    rw [h5] at h4
    rw [← h4, add_comm]
  have h4 := (d.direct2 hu' hu hu hu' h3).1
  rw [h4] at h2
  obtain ⟨x, hx⟩ := r.T_surj d hu
  have h5 : ∀ j, j ≠ i → fm M (simpleRoot j) x = 0 := fun j hj => by
    have h6 : D (cs.simple j) (ψ (e i)) = ψ (e i) := by
      refine lift_vtx d.hρ (d.hD _) (d.e_mem i) (d.e_mem i) zero_le_one ?_
      rw [h1, map_smul, sg2_rot, sg2_real, simple_omega cs d.hω hj, one_smul]
    rw [h2, map_add, ← d.A_D, hx, r.D_T d] at h6
    have h7 := r.T_inj2 d (d.direct2 (r.C_T _) (r.C_T _) (r.C_T _) (r.C_T _) h6).1
    rw [F16.Glue.geometricRepresentation_simple_apply, sub_eq_self] at h7
    have h8 := (smul_eq_zero.1 h7).resolve_right (F16.Glue.simpleRoot_ne_zero j)
    linarith
  have h6 : x = fm M (simpleRoot i) x • ω i := by
    conv_lhs => rw [FANREAL.expand cs d.hω x]
    refine Finset.sum_eq_single i (fun j _ hj => by rw [h5 j hj, zero_smul]) fun h => absurd (Finset.mem_univ i) h
  refine ⟨fm M (simpleRoot i) x, fun h => ?_, ?_⟩
  · rw [h, zero_smul] at h6
    rw [hx, h6, map_zero, map_zero, add_zero] at h2
    obtain ⟨f, hf, hbe⟩ := d.hbe
    exact (d.hψ.2.2.1 f hf).ne_zero ⟨e i, (hbe i).2⟩ h2
  · rw [h2, hx]
    conv_lhs => rw [h6]
    rw [map_smul, map_smul, smul_add]

/-- Step 3: the angle -/
theorem angle (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi)
    (hk : ∀ x, A (TT β x) + C (A (TT β x)) = (2 * Real.cos a) • TT β x) {i : B} {c : ℝ} (hc : c ≠ 0) (he : ψ (e i) = c • (TT β (ω i) + A (TT β (ω i)))) :
    0 < c ∧ a = 2 * (Real.pi / (L : ℝ)) := by
  classical
  have hpi := Real.pi_pos
  have hLp := d.L_pos
  set θ := Real.pi / (L : ℝ) with hθ
  have hθ0 : 0 < θ := div_pos hpi hLp
  have hθ3 : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by exact_mod_cast d.hL)
  have hca : 0 < Real.cos (a / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨φ, h0, h1, hcc, hc2, hφ⟩ : ∃ φ : ℝ, 0 < φ ∧ φ < Real.pi ∧ 0 < c * Real.cos φ ∧ Real.cos (2 * φ) = Real.cos a ∧ (φ = a / 2 ∨ φ = Real.pi - a / 2) := by
    rcases lt_or_gt_of_ne hc with h | h
    · refine ⟨Real.pi - a / 2, by linarith, by linarith, ?_, ?_, Or.inr rfl⟩
      · rw [Real.cos_pi_sub]; nlinarith
      · rw [show 2 * (Real.pi - a / 2) = 2 * Real.pi - a by ring, Real.cos_two_pi_sub]
    · exact ⟨a / 2, by linarith, by linarith, mul_pos h hca, by congr 1; ring, Or.inl rfl⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hcφ : Real.cos φ ≠ 0 := fun h => by rw [h, mul_zero] at hcc; exact lt_irrefl _ hcc
  set u := TT β (ω i) with hu
  have hu0 : u ≠ 0 := fun h => omega_ne cs d.hω i (r.T_inj d h)
  have hCu : C u = u := r.C_T _
  obtain ⟨P, hP⟩ : ∃ P : X, P = (2 * Real.cos φ)⁻¹ • (u + A u) := ⟨_, rfl⟩
  have h2c : 2 * Real.cos φ ≠ 0 := mul_ne_zero two_ne_zero hcφ
  have hP2 : (2 * Real.cos φ) • P = u + A u := by rw [hP, smul_smul, mul_inv_cancel₀ h2c, one_smul]
  have hAu : A u = (2 * Real.cos φ) • P - u := by rw [hP2, add_sub_cancel_left]
  have hAA := r.AAT d hk (ω i)
  rw [← hu] at hAA
  have hcosa : Real.cos a = 2 * Real.cos φ ^ 2 - 1 := by rw [← hc2, Real.cos_two_mul]
  have hAP : A P = (4 * Real.cos φ ^ 2 - 1) • P - (2 * Real.cos φ) • u := by
    refine smul_right_injective _ h2c ?_
    show (2 * Real.cos φ) • A P = (2 * Real.cos φ) • ((4 * Real.cos φ ^ 2 - 1) • P - (2 * Real.cos φ) • u)
    have e1 : (2 * Real.cos φ) • ((4 * Real.cos φ ^ 2 - 1) • P - (2 * Real.cos φ) • u) = (4 * Real.cos φ ^ 2 - 1) • ((2 * Real.cos φ) • P) - (4 * Real.cos φ ^ 2) • u := by module
    rw [e1, hP2, ← map_smul, hP2, map_add, hAA, hcosa]; module
  have hstep : ∀ t, A (F φ P (-u) t) = F φ P (-u) (t + 2 * φ) := fun t => by
    have e1 : Real.sin (t + 2 * φ) = 2 * Real.cos φ * Real.sin (t + φ) - Real.sin t := by
      have := sin_step φ (t + φ)
      rwa [show t + φ + φ = t + 2 * φ by ring, show t + φ - φ = t by ring] at this
    have e2 : Real.sin (t + 2 * φ + φ) = 2 * Real.cos φ * Real.sin (t + 2 * φ) - Real.sin (t + φ) := by
      have := sin_step φ (t + 2 * φ)
      rwa [show t + 2 * φ - φ = t + φ by ring] at this
    unfold F
    rw [e2, e1, map_add, map_smul, map_smul, map_neg, hAP, hAu]; module
  have hpow : ∀ (k : ℕ) (t : ℝ), (A ^ k) (F φ P (-u) t) = F φ P (-u) (t + k * (2 * φ)) := fun k t => F_pow A hstep k t
  have Fu : u = (Real.sin φ)⁻¹ • F φ P (-u) (-φ) := by
    unfold F
    rw [neg_add_cancel, Real.sin_zero, zero_smul, zero_add, Real.sin_neg, neg_smul_neg, smul_smul, inv_mul_cancel₀ hsin.ne', one_smul]
  have FP : P = (Real.sin φ)⁻¹ • F φ P (-u) 0 := by
    unfold F
    rw [Real.sin_zero, zero_smul, zero_add, add_zero, smul_smul, inv_mul_cancel₀ hsin.ne', one_smul]
  have hb : ψ (b i) = m i • u := r.q_eq d i
  have he2 : ψ (e i) = (c * (2 * Real.cos φ)) • P := by rw [he, ← hP2, smul_smul]
  have hcp : 0 < c * (2 * Real.cos φ) := by linarith
  -- `P` and `u` are independent
  have hind : ∀ x y : ℝ, x • P + y • u = 0 → x = 0 ∧ y = 0 := fun x y h => by
    have h3 : (x + y * (2 * Real.cos φ)) • u + A (x • u) = 0 := by
      have h4 : (x + y * (2 * Real.cos φ)) • u + A (x • u) = x • (u + A u) + (y * (2 * Real.cos φ)) • u := by rw [map_smul]; module
      rw [h4, ← hP2]
      have h5 : x • (2 * Real.cos φ) • P + (y * (2 * Real.cos φ)) • u = (2 * Real.cos φ) • (x • P + y • u) := by module
      rw [h5, h, smul_zero]
    have h4 := (d.direct (by rw [map_smul, hCu]) (by rw [map_smul, hCu]) h3).2
    have h5 : x = 0 := (smul_eq_zero.1 h4).resolve_right hu0
    rw [h5, zero_smul, zero_add] at h
    exact ⟨h5, (smul_eq_zero.1 h).resolve_right hu0⟩
  -- the vertices at all times
  have hvert : ∀ n : ℕ, ∃ v, {v} ∈ Φ ∧ (∃ s : ℝ, 0 < s ∧ ρ v = s • rot ((n : ℝ) * θ) ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ))) ∧
      ∃ s : ℝ, 0 < s ∧ ψ v = s • F φ P (-u) (((n : ℝ) - 1) * φ) := by
    intro n
    obtain ⟨k, hk' | hk'⟩ := n.even_or_odd'
    · obtain ⟨τ, hτ, h3⟩ := lift_pow d.hA k
      have h4 := h3 _ (d.b_mem i)
      obtain ⟨t, ht, h5⟩ := d.hb i
      refine ⟨τ (b i), single_im hτ (d.b_mem i), ⟨t, ht, ?_⟩, ⟨m i * (Real.sin φ)⁻¹, mul_pos (r.mp i) (inv_pos.2 hsin), ?_⟩⟩
      · rw [h4.1, rot_pow, h5, map_smul]
        congr 2; congr 1; rw [hk']; push_cast; ring
      · rw [← h4.2, hb, map_smul]
        conv_lhs => rw [Fu]
        rw [map_smul, hpow, smul_smul]
        congr 2; rw [hk']; push_cast; ring
    · obtain ⟨τ, hτ, h3⟩ := lift_pow d.hA k
      have h4 := h3 _ (d.e_mem i)
      obtain ⟨t, ht, h5⟩ := d.he i
      refine ⟨τ (e i), single_im hτ (d.e_mem i), ⟨t, ht, ?_⟩, ⟨c * (2 * Real.cos φ) * (Real.sin φ)⁻¹, mul_pos hcp (inv_pos.2 hsin), ?_⟩⟩
      · rw [h4.1, rot_pow, h5, map_smul, ← rot_add]
        congr 2; congr 1; rw [hk']; push_cast; ring
      · rw [← h4.2, he2, map_smul]
        conv_lhs => rw [FP]
        rw [map_smul, hpow, smul_smul]
        congr 2; rw [hk']; push_cast; ring
  have hNR : ((2 * L : ℕ) : ℝ) * φ = (L : ℝ) * (2 * φ) := by push_cast; ring
  have hper : Real.cos (((2 * L : ℕ) : ℝ) * φ) = 1 := by
    have h3 := hpow L (-φ)
    rw [d.A_pow_L] at h3
    have h4 : F φ P (-u) (-φ) = F φ P (-u) (-φ + (L : ℝ) * (2 * φ)) := h3
    unfold F at h4
    rw [neg_add_cancel, Real.sin_zero, zero_smul, zero_add, Real.sin_neg, neg_smul_neg, show -φ + (L : ℝ) * (2 * φ) + φ = (L : ℝ) * (2 * φ) by ring] at h4
    have h5 := hind (Real.sin ((L : ℝ) * (2 * φ))) (-Real.sin (-φ + (L : ℝ) * (2 * φ)) - Real.sin φ) (by
      have h6 : Real.sin ((L : ℝ) * (2 * φ)) • P + (-Real.sin (-φ + (L : ℝ) * (2 * φ)) - Real.sin φ) • u =
        (Real.sin ((L : ℝ) * (2 * φ)) • P + Real.sin (-φ + (L : ℝ) * (2 * φ)) • -u) - Real.sin φ • u := by module
      rw [h6, ← h4, sub_self])
    have h6 : Real.sin (-φ + (L : ℝ) * (2 * φ)) = -Real.sin φ := by linarith [h5.2]
    rw [show -φ + (L : ℝ) * (2 * φ) = (L : ℝ) * (2 * φ) - φ by ring, Real.sin_sub, h5.1, zero_mul, zero_sub] at h6
    rw [hNR]
    exact mul_right_cancel₀ hsin.ne' (by rw [one_mul]; linarith)
  have hω0 := omega_ne cs d.hω i
  have hφL := num2 h0 h1 (N := 2 * L) (by have := d.hL; omega) hper (fun n hs1 hs2 => by
    obtain ⟨v, hv, ⟨s, hs, hρv⟩, ⟨s', hs', hψv⟩⟩ := hvert n
    obtain ⟨f, hf, hbe⟩ := d.hbe
    have hedge : ({b i, e i} : Finset ι) ∈ Φ := d.hρ.1.2 _ hf _ fun x hx => by
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact (hbe i).1
      · rw [Finset.mem_singleton.1 h]; exact (hbe i).2
    have hcone : ψ v ∈ coneOf ψ ({b i, e i} : Finset ι) := by
      have e1 : ψ v = (s' * Real.sin ((n : ℝ) * φ) * (c * (2 * Real.cos φ))⁻¹) • ψ (e i) + (s' * -Real.sin (((n : ℝ) - 1) * φ) * (m i)⁻¹) • ψ (b i) := by
        rw [hψv, he2, hb, smul_smul, smul_smul, mul_assoc _ (c * (2 * Real.cos φ))⁻¹, inv_mul_cancel₀ hcp.ne', mul_assoc _ (m i)⁻¹, inv_mul_cancel₀ (r.mp i).ne']
        unfold F
        rw [show ((n : ℝ) - 1) * φ + φ = (n : ℝ) * φ by ring]; module
      rw [e1]
      refine cone_add (cone_smul (FANCOUNT.ray_mem (by simp)) ?_) (cone_smul (FANCOUNT.ray_mem (by simp)) ?_)
      · exact mul_nonneg (mul_nonneg hs'.le hs1) (inv_pos.2 hcp).le
      · exact mul_nonneg (mul_nonneg hs'.le (neg_nonneg.2 hs2)) (inv_pos.2 (r.mp i)).le
    have hmem := FANCOUNT.face_of_ray d.hψ hv hedge hcone
    rcases Finset.mem_insert.1 hmem with h | h
    · obtain ⟨t, ht, h5⟩ := d.hb i
      rw [h, h5] at hρv
      have h6 : rot ((n : ℝ) * θ) ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) = (s⁻¹ * t) • ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) := by
        rw [mul_smul, hρv, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      obtain ⟨j, hj⟩ := int_of_ang hLp (k := (n : ℤ)) (by push_cast; rfl) (rot_ang hω0 (mul_pos (inv_pos.2 hs) ht) h6)
      exact ⟨j, Or.inl hj⟩
    · obtain ⟨t, ht, h5⟩ := d.he i
      rw [Finset.mem_singleton.1 h, h5] at hρv
      have h6 : rot (((n : ℝ) - 1) * θ) ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) = (s⁻¹ * t) • ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) := by
        have h7 := congrArg (rot (-θ)) hρv
        rw [map_smul, map_smul, ← rot_add, ← rot_add, neg_add_cancel, rot_zero, show -θ + (n : ℝ) * θ = ((n : ℝ) - 1) * θ by ring] at h7
        rw [mul_smul, h7, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      obtain ⟨j, hj⟩ := int_of_ang hLp (n := (n : ℝ) - 1) (k := (n : ℤ) - 1) (by push_cast; rfl) (rot_ang hω0 (mul_pos (inv_pos.2 hs) ht) h6)
      exact ⟨j, Or.inr (by linarith)⟩)
  have hφθ : φ = θ := by
    rw [hθ, eq_div_iff hLp.ne']
    rw [hNR] at hφL; linarith
  rcases hφ with h | h
  · refine ⟨?_, by linarith⟩
    rw [h] at hcc
    exact pos_of_mul_pos_left hcc hca.le
  · exfalso; linarith

/-- the core theorem -/
theorem main (r : Frame cs ψ D C b Q β m) (d : Data cs ω L Φ ρ ψ D A C b e) :
    ∃ Θ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] X, (∀ a, {a} ∈ Φ → ∃ t : ℝ, 0 < t ∧ Θ (ρ a) = t • ψ a) ∧ (∀ w z, Θ (sg2 cs w z) = D w (Θ z)) ∧
      (∀ z, Θ (rot (2 * (Real.pi / (L : ℝ))) z) = A (Θ z)) ∧ ∀ z, Θ (cj B z) = C (Θ z) := by
  have hpi := Real.pi_pos
  have hLp := d.L_pos
  obtain ⟨k, hk⟩ := r.scalar d
  obtain ⟨hk1, hk2⟩ := r.scalar_lt d hk
  have hcosa : Real.cos (Real.arccos (k / 2)) = k / 2 := Real.cos_arccos (by linarith) (by linarith)
  have ha0 : 0 < Real.arccos (k / 2) := Real.arccos_pos.2 (by linarith)
  have ha1 : Real.arccos (k / 2) < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by rw [h, Real.cos_pi] at hcosa; linarith
  have hk' : ∀ x, A (TT β x) + C (A (TT β x)) = (2 * Real.cos (Real.arccos (k / 2))) • TT β x := fun x => by
    rw [hcosa, show 2 * (k / 2) = k by ring]; exact hk x
  choose c hc hce using r.odd d
  have hang := fun i => r.angle d ha0 ha1 hk' (hc i) (hce i)
  obtain ⟨i0⟩ := d.hM.1
  have hae := (hang i0).2
  have hkc : ∀ x, A (TT β x) + C (A (TT β x)) = (2 * Real.cos (2 * (Real.pi / (L : ℝ)))) • TT β x := fun x => by rw [← hae]; exact hk' x
  set θ := Real.pi / (L : ℝ) with hθ
  have hθ0 : 0 < θ := div_pos hpi hLp
  have hθ3 : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by exact_mod_cast d.hL)
  have hS : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hSC := Real.sin_sq_add_cos_sq (2 * θ)
  let J : (B →₀ ℝ) →ₗ[ℝ] X := (Real.sin (2 * θ))⁻¹ • (A.comp (TT β) - Real.cos (2 * θ) • TT β)
  have hJ : ∀ y, Real.sin (2 * θ) • J y = A (TT β y) - Real.cos (2 * θ) • TT β y := fun y => by
    show Real.sin (2 * θ) • (Real.sin (2 * θ))⁻¹ • (A (TT β y) - Real.cos (2 * θ) • TT β y) = _
    rw [smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
  have hcan : ∀ {x y : X}, Real.sin (2 * θ) • x = Real.sin (2 * θ) • y → x = y := fun h => smul_right_injective _ hS.ne' h
  have hAA := r.AAT d hkc
  have hAJ : ∀ y, A (J y) = Real.cos (2 * θ) • J y - Real.sin (2 * θ) • TT β y := fun y => hcan (by
    have e1 : Real.sin (2 * θ) • (Real.cos (2 * θ) • J y - Real.sin (2 * θ) • TT β y) = Real.cos (2 * θ) • (Real.sin (2 * θ) • J y) - (Real.sin (2 * θ) ^ 2) • TT β y := by module
    have e2 : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by linarith
    rw [e1, e2, ← map_smul, hJ, map_sub, map_smul, hAA]; module)
  have hCJ : ∀ y, C (J y) = -J y := fun y => hcan (by
    have h1 : C (A (TT β y)) = (2 * Real.cos (2 * θ)) • TT β y - A (TT β y) := by rw [← hkc y, add_sub_cancel_left]
    rw [smul_neg, ← map_smul, hJ, map_sub, map_smul, h1, r.C_T]; module)
  have hDJ : ∀ w y, D w (J y) = J (σ cs w y) := fun w y => hcan (by
    rw [← map_smul, hJ, hJ, map_sub, map_smul, ← d.A_D, r.D_T d])
  let Θ0 : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] X := LinearMap.coprod (TT β) J
  have hΘ : ∀ z, Θ0 z = TT β z.1 + J z.2 := fun z => LinearMap.coprod_apply _ _ _
  have hinj : Function.Injective Θ0 := by
    refine (injective_iff_map_eq_zero Θ0).2 fun z hz => ?_
    rw [hΘ] at hz
    have h1 : TT β (Real.sin (2 * θ) • z.1 - Real.cos (2 * θ) • z.2) + A (TT β z.2) = 0 := by
      have h2 : Real.sin (2 * θ) • (TT β z.1 + J z.2) = 0 := by rw [hz, smul_zero]
      rw [smul_add, hJ] at h2
      rw [← h2, map_sub, map_smul, map_smul]; abel
    have h2 := d.direct (r.C_T _) (r.C_T _) h1
    have h3 := r.T_inj d h2.2
    have h4 := r.T_inj d h2.1
    rw [h3, smul_zero, sub_zero] at h4
    exact Prod.ext ((smul_eq_zero.1 h4).resolve_left hS.ne') h3
  have hfin : Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = Module.finrank ℝ X := by
    rw [Module.finrank_prod, d.hdim, Module.finrank_finsupp_self]; ring
  let Θ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] X := LinearEquiv.ofBijective Θ0 ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
  have hΘ' : ∀ z, Θ z = TT β z.1 + J z.2 := fun z => hΘ z
  have hrot : ∀ z, Θ (rot (2 * θ) z) = A (Θ z) := fun z => by
    have e1 : A (TT β z.1 + J z.2) = A (TT β z.1) + A (J z.2) := map_add _ _ _
    rw [hΘ', hΘ', rot_apply, e1, hAJ]
    simp only [map_sub, map_add, map_smul]
    rw [hJ]; module
  have hcj : ∀ z, Θ (cj B z) = C (Θ z) := fun z => by
    rw [hΘ', hΘ', cj_apply, map_add, hCJ, r.C_T, map_neg]
  have hw : ∀ w z, Θ (sg2 cs w z) = D w (Θ z) := fun w z => by
    rw [hΘ', hΘ', sg2_apply, map_add, hDJ, r.D_T d]
  have hrotk : ∀ (n : ℕ) z, Θ (((rot (2 * θ) : Module.End ℝ ((B →₀ ℝ) × (B →₀ ℝ))) ^ n) z) = (A ^ n) (Θ z) := fun n => by
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hrot]
  have base0 : ∀ i, Θ (ω i, 0) = (m i)⁻¹ • ψ (b i) := fun i => by
    rw [hΘ', r.q_eq d i, smul_smul, inv_mul_cancel₀ (r.mp i).ne', one_smul, map_zero, add_zero]
  have base1 : ∀ i, Θ (rot θ (ω i, 0)) = ((2 * Real.cos θ)⁻¹ * (c i)⁻¹) • ψ (e i) := fun i => by
    rw [hce i, smul_smul, mul_assoc, inv_mul_cancel₀ (hc i), mul_one, hΘ', rot_real]
    have h2c : 2 * Real.cos θ ≠ 0 := by positivity
    refine smul_right_injective _ h2c ?_
    show (2 * Real.cos θ) • (TT β (Real.cos θ • ω i) + J (Real.sin θ • ω i)) = (2 * Real.cos θ) • (2 * Real.cos θ)⁻¹ • (TT β (ω i) + A (TT β (ω i)))
    rw [smul_smul (2 * Real.cos θ) (2 * Real.cos θ)⁻¹, mul_inv_cancel₀ h2c, one_smul, map_smul, map_smul]
    have e1 : (2 * Real.cos θ) • (Real.cos θ • TT β (ω i) + Real.sin θ • J (ω i)) = (2 * Real.cos θ ^ 2) • TT β (ω i) + (2 * Real.sin θ * Real.cos θ) • J (ω i) := by module
    rw [e1, ← Real.sin_two_mul, hJ, Real.cos_two_mul]; module
  refine ⟨Θ, fun a ha => ?_, hw, hrot, hcj⟩
  obtain ⟨n, w, i, t, ht, hρa⟩ := d.hall a ha
  -- one vertex `x` at the time `0` or `1` is enough
  have hred : ∀ (n' : ℕ) (x : ι) (s0 s1 : ℝ) (y : (B →₀ ℝ) × (B →₀ ℝ)), {x} ∈ Φ → 0 < s0 → 0 < s1 → ρ x = s0 • y → Θ y = s1 • ψ x →
      ρ a = t • ((rot (2 * θ) : Module.End ℝ ((B →₀ ℝ) × (B →₀ ℝ))) ^ n') (sg2 cs w y) → ∃ t : ℝ, 0 < t ∧ Θ (ρ a) = t • ψ a := by
    intro n' x s0 s1 y hx hs0 hs1 h1 h2 h3
    have h4 : (A ^ n' * D w) (ψ x) = ψ a := by
      refine lift_vtx d.hρ (lift_mul (lift_pow d.hA n') (d.hD w)) hx ha (t := s0 * t⁻¹) (by positivity) ?_
      rw [Module.End.mul_apply, h1, map_smul, map_smul, h3, smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
    refine ⟨t * s1, mul_pos ht hs1, ?_⟩
    rw [h3, map_smul, hrotk, hw, h2, map_smul, map_smul, smul_smul, ← h4]; rfl
  obtain ⟨n', hn | hn⟩ := n.even_or_odd'
  · obtain ⟨s0, hs0, h1⟩ := d.hb i
    refine hred n' (b i) s0 (m i)⁻¹ (ω i, 0) (d.b_mem i) hs0 (inv_pos.2 (r.mp i)) h1 (base0 i) ?_
    rw [hρa, rot_pow, sg2_real]
    congr 2; congr 1; rw [hn]; push_cast; ring
  · obtain ⟨s0, hs0, h1⟩ := d.he i
    refine hred n' (e i) s0 ((2 * Real.cos θ)⁻¹ * (c i)⁻¹) (rot θ (ω i, 0)) (d.e_mem i) hs0
      (mul_pos (inv_pos.2 (by linarith)) (inv_pos.2 (hang i).1)) h1 (base1 i) ?_
    rw [hρa, rot_pow, sg2_rot, sg2_real, ← rot_add]
    congr 2; congr 1; rw [hn]; push_cast; ring

end Frame

end Core

end SYMPOLY

namespace SYMPOLY

open F1 F16 F74 F76 FANZETA

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Gen
variable {U X : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup X] [Module ℝ X] {ι : Type} [LinearOrder ι]

theorem cone_im {ρ : ι → U} {ψ : ι → X} (Θ : U ≃ₗ[ℝ] X) {c : Finset ι} {t : ι → ℝ} (ht : ∀ a ∈ c, 0 < t a) (h : ∀ a ∈ c, ψ a = t a • Θ (ρ a)) :
    coneOf ψ c = Θ '' coneOf ρ c := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨∑ a ∈ c, (l a * t a) • ρ a, ⟨fun a => l a * t a, fun a ha => mul_nonneg (hl a ha) (ht a ha).le, rfl⟩, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, h a ha, smul_smul]
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨fun a => l a * (t a)⁻¹, fun a ha => mul_nonneg (hl a ha) (inv_pos.2 (ht a ha)).le, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, h a ha, smul_smul, mul_assoc, inv_mul_cancel₀ (ht a ha).ne', mul_one]

theorem bary_fix {Φ : Finset (Finset ι)} {φ : ι → X} {T : X →ᵃ[ℝ] X} {τ : ι → ι} (h1 : ∀ v ∈ F16.verts Φ, τ v ∈ F16.verts Φ) (hinj : Set.InjOn τ (F16.verts Φ : Set ι))
    (h2 : ∀ v ∈ F16.verts Φ, T (φ v) = φ (τ v)) (hne : (F16.verts Φ).Nonempty) : T (bary Φ φ) = bary Φ φ := by
  have hT : ∀ x, T x = T.linear x + T 0 := fun x => congrFun T.decomp x
  have hc : ((F16.verts Φ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne'
  have him : (F16.verts Φ).image τ = F16.verts Φ := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 h1) (by rw [Finset.card_image_of_injOn hinj])
  have h3 : ∑ v ∈ F16.verts Φ, φ (τ v) = ∑ v ∈ F16.verts Φ, φ v := by rw [← Finset.sum_image (f := φ) hinj, him]
  have h4 : ∑ v ∈ F16.verts Φ, φ (τ v) = T.linear (∑ v ∈ F16.verts Φ, φ v) + ((F16.verts Φ).card : ℝ) • T 0 := by
    rw [map_sum, Nat.cast_smul_eq_nsmul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => by rw [← hT, h2 v hv]
  rw [hT]
  unfold bary
  rw [map_smul]
  refine smul_right_injective _ hc ?_
  show ((F16.verts Φ).card : ℝ) • (((F16.verts Φ).card : ℝ)⁻¹ • T.linear (∑ v ∈ F16.verts Φ, φ v) + T 0) = ((F16.verts Φ).card : ℝ) • ((F16.verts Φ).card : ℝ)⁻¹ • ∑ v ∈ F16.verts Φ, φ v
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, one_smul, ← h4, h3]

end Gen

section Inst
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the facts on the doubled cluster fan that the core needs -/
theorem fan_facts (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) ∧
      (∀ w : W, ∃ τ : XiVtx B → XiVtx B, (∀ c ∈ Xi cs χ ω k, c.image τ ∈ Xi cs χ ω k) ∧ ∀ a, {a} ∈ Xi cs χ ω k → xiRay χ k (τ a) = wmul cs w (xiRay χ k a)) ∧
      (∃ τ : XiVtx B → XiVtx B, (∀ c ∈ Xi cs χ ω k, c.image τ ∈ Xi cs χ ω k) ∧ ∀ a, {a} ∈ Xi cs χ ω k → xiRay χ k (τ a) = zmul χ (zmul χ (xiRay χ k a))) ∧
      ∃ τ : XiVtx B → XiVtx B, (∀ c ∈ Xi cs χ ω k, c.image τ ∈ Xi cs χ ω k) ∧ ∀ a, {a} ∈ Xi cs χ ω k → xiRay χ k (τ a) = conj (xiRay χ k a) := by
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hvx : ∀ v, {v} ∈ Xi cs χ ω k → v.vtx ∈ verts (cpf cs χ) := fun v hv => F74.Def.mem_verts_of_mem_Xi cs χ ω k hv (Finset.mem_singleton_self v)
  have hZ1 : ∀ v, {v} ∈ Xi cs χ ω k → xiRay χ k (Zv χ v) = zmul χ (xiRay χ k v) := fun v hv => by
    have h := hvx v hv
    obtain ⟨b, v⟩ := v
    cases b
    · exact ray_true χ k v
    · exact ray_R0 cs χ k hk h
  have hZf : ∀ c ∈ Xi cs χ ω k, c.image (Zv χ) ∈ Xi cs χ ω k := fun c hc => Xi_zeta cs hM χ hω k hk hc
  have hZs : ∀ v, {v} ∈ Xi cs χ ω k → {Zv χ v} ∈ Xi cs χ ω k := fun v hv => by
    have := hZf _ hv
    rwa [Finset.image_singleton] at this
  refine ⟨hF, fun w => ⟨ROTCM.liftXi (act cs w), fun c hc => ROTCM.Xi_act cs χ ω k w hc, fun v _ => ?_⟩,
    ⟨fun v => Zv χ (Zv χ v), fun c hc => ?_, fun v hv => ?_⟩, ⟨xiT χ 1, fun c hc => ?_, fun v hv => ?_⟩⟩
  · show xiRay χ k ⟨v.half, act cs w v.vtx⟩ = _
    simp only [xiRay, xiAngle, act, wmul, map_smul]
  · have := hZf _ (hZf _ hc)
    rwa [Finset.image_image] at this
  · rw [hZ1 _ (hZs v hv), hZ1 v hv]
  · have h := F78.xiSym_glue B W M cs hM χ ω hω k hk 1
    unfold XiSymAt at h
    rw [← h]; exact Finset.mem_image_of_mem _ hc
  · rw [F74.Equivar.xiRay_xiT_vtx cs χ k hk 1 v (hvx v hv)]
    simp [sigmaW, conj]

theorem omega_ne0 {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i : B) : ω i ≠ 0 := fun h => by
  have := hω i i
  rw [h, map_zero, ite_eq_left rfl] at this
  exact zero_ne_one this

theorem coneOf_single {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {ρ : ι → U} {v : ι} {x : U} (h : x ∈ coneOf ρ {v}) : ∃ a : ℝ, 0 ≤ a ∧ x = a • ρ v := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l v, hl v (Finset.mem_singleton_self v), by rw [Finset.sum_singleton]⟩

/-- the rays of the doubled cluster fan -/
theorem ray_facts (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    (∀ (w : W) (i j : B) (t : ℝ), 0 < t → F16.CoxeterSystem.geometricRepresentation cs w (ω i) = t • ω j → i = j) ∧
      ∀ a, {a} ∈ Xi cs χ ω k → ∃ (n : ℕ) (w : W) (i : B) (t : ℝ), 0 < t ∧
        xiRay χ k a = t • rot ((n : ℝ) * (Real.pi / ((χ.order + 2 : ℕ) : ℝ))) ((F16.CoxeterSystem.geometricRepresentation cs w (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := by
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hS : XiStar cs χ ω k := F78.StarGlue.xiStar_glue cs hM χ ω hω k hk
  have hR : XiStarRays cs χ ω k := F80.Opt96.hx96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have hbv : ∀ g i, {baseVtx cs χ g i} ∈ Xi cs χ ω k := fun g i => by
    have h1 := (hS g _).2 ⟨fun _ => true, rfl⟩
    have h2 : starFacet cs χ g (fun _ => true) ∈ Xi cs χ ω k := by
      have h3 := h1.1
      rw [← hfx] at h3
      exact (Finset.mem_filter.1 h3).1
    refine hF.1.2 _ h2 _ (Finset.singleton_subset_iff.2 (h1.2 ?_))
    rw [FANREAL.starBase_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨fun w i j t ht h => ?_, fun a ha => ?_⟩
  · obtain ⟨t1, ht1, h1⟩ := (hR w).1 i
    obtain ⟨t2, ht2, h2⟩ := (hR 1).1 j
    rw [F16.Glue.geometricRepresentation_one_apply] at h2
    have h3 : baseVtx cs χ w i = baseVtx cs χ 1 j := by
      refine vtx_eq hF (hbv w i) (hbv 1 j) (t := t1 * t * t2⁻¹) (by positivity) ?_
      rw [h1, h2, h, smul_smul, mul_assoc, inv_mul_cancel₀ ht2.ne', mul_one, mul_smul]
      congr 1
      exact Prod.ext rfl (smul_zero t).symm
    have h4 := congrArg (fun v : XiVtx B => v.vtx.root) h3
    exact FANREAL.root_inj (neg_injective h4)
  · obtain ⟨-, h2, h3, -⟩ := FANREAL.unitProof_FANREAL B W M cs hM χ ω hω k hk
    obtain ⟨m, hm0, -, hsub⟩ := h3 a ha
    have h4 : coneOf (xiRay χ k) {a} ∈ {K | K ∈ cones cs χ ω k ∧ K ⊆ FANREAL.zpw χ m '' FANREAL.realPart B} := ⟨⟨_, ha, rfl⟩, hsub⟩
    rw [h2 m] at h4
    obtain ⟨w, J, hK⟩ := h4
    have hρ0 : xiRay χ k a ≠ 0 := fun h0 => by
      have hI := hF.2.2.1 {a} ha
      have h1 : ∑ v ∈ ({a} : Finset (XiVtx B)), (fun _ => (1 : ℝ)) v • xiRay χ k v = 0 := by rw [Finset.sum_singleton, h0, smul_zero]
      exact one_ne_zero (ROTCM.eq_zero_of hI h1 (Finset.mem_singleton_self a))
    have hJ : J.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h5 : xiRay χ k a ∈ coneOf (xiRay χ k) {a} := FANCOUNT.ray_mem (Finset.mem_singleton_self a)
      rw [hK, h] at h5
      obtain ⟨y, ⟨l, -, hy⟩, hy2⟩ := h5
      rw [Finset.sum_empty] at hy
      refine hρ0 ?_
      rw [← hy2, hy]
      simp [FANREAL.zpw]
    obtain ⟨i, hi⟩ := hJ
    have h5 : FANREAL.zpw χ m (F16.CoxeterSystem.geometricRepresentation cs w (ω i), 0) ∈ coneOf (xiRay χ k) {a} := by
      rw [hK]
      refine Set.mem_image_of_mem _ ⟨fun j => if j = i then 1 else 0, fun j _ => ?_, ?_⟩
      · show (0 : ℝ) ≤ if j = i then 1 else 0
        split_ifs <;> norm_num
      · have e : ∑ j ∈ J, (if j = i then (1 : ℝ) else 0) • F16.CoxeterSystem.geometricRepresentation cs w (ω j) = F16.CoxeterSystem.geometricRepresentation cs w (ω i) := by
          rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, zero_smul]) (fun h => absurd hi h), ite_eq_left rfl, one_smul]
        show ((F16.CoxeterSystem.geometricRepresentation cs w (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) =
          (∑ j ∈ J, (if j = i then (1 : ℝ) else 0) • F16.CoxeterSystem.geometricRepresentation cs w (ω j), 0)
        rw [e]
    obtain ⟨s, hs, h6⟩ := coneOf_single h5
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have h7 : FANREAL.zpw χ (n : ℤ) (F16.CoxeterSystem.geometricRepresentation cs w (ω i), 0) =
        rot ((n : ℝ) * (Real.pi / ((χ.order + 2 : ℕ) : ℝ))) ((F16.CoxeterSystem.geometricRepresentation cs w (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := by
      rw [rot_apply]; unfold FANREAL.zpw; push_cast; rfl
    have hs0 : s ≠ 0 := fun h => by
      rw [h, zero_smul, h7] at h6
      have h8 := congrArg (rot (-((n : ℝ) * (Real.pi / ((χ.order + 2 : ℕ) : ℝ))))) h6
      rw [← rot_add, neg_add_cancel, rot_zero, map_zero] at h8
      have h9 : F16.CoxeterSystem.geometricRepresentation cs w (ω i) = 0 := congrArg Prod.fst h8
      exact omega_ne0 hω i (F16.Glue.geometricRepresentation_apply_injective cs w (by rw [h9, map_zero]))
    refine ⟨n, w, i, s⁻¹, inv_pos.2 (lt_of_le_of_ne hs hs0.symm), ?_⟩
    rw [← h7, h6, smul_smul, inv_mul_cancel₀ hs0, one_smul]

/-- the facet at the chamber of `1` with all signs `+` -/
theorem base_facts (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    ∃ b e : B → XiVtx B, (∃ f ∈ Xi cs χ ω k, ∀ i, b i ∈ f ∧ e i ∈ f) ∧ (∀ i, ∃ t : ℝ, 0 < t ∧ xiRay χ k (b i) = t • ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ))) ∧
      ∀ i, ∃ t : ℝ, 0 < t ∧ xiRay χ k (e i) = t • rot (Real.pi / ((χ.order + 2 : ℕ) : ℝ)) ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) := by
  have hS : XiStar cs χ ω k := F78.StarGlue.xiStar_glue cs hM χ ω hω k hk
  have hR : XiStarRays cs χ ω k := F80.Opt96.hx96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have h1 := (hS 1 _).2 ⟨χ.colour, rfl⟩
  have h2 : starFacet cs χ 1 χ.colour ∈ Xi cs χ ω k := by
    have h3 := h1.1
    rw [← hfx] at h3
    exact (Finset.mem_filter.1 h3).1
  refine ⟨baseVtx cs χ 1, starVtx cs χ 1 χ.colour, ⟨_, h2, fun i => ⟨h1.2 ?_, ?_⟩⟩, fun i => ?_, fun i => ?_⟩
  · rw [FANREAL.starBase_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · rw [FANREAL.starFacet_eq]
    exact Finset.mem_image.2 ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
  · obtain ⟨t, ht, h⟩ := (hR 1).1 i
    rw [F16.Glue.geometricRepresentation_one_apply] at h
    exact ⟨t, ht, h⟩
  · obtain ⟨t, ht, h⟩ := (hR 1).2.1 χ.colour i
    rw [F16.Glue.geometricRepresentation_one_apply, ite_eq_left rfl] at h
    refine ⟨t, ht, ?_⟩
    rw [h, rot_real]; push_cast; rfl

theorem zz_rot {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zmul χ (zmul χ z) = rot (2 * (Real.pi / ((χ.order + 2 : ℕ) : ℝ))) z := by
  have h : ∀ z, zmul χ z = rot (Real.pi / ((χ.order + 2 : ℕ) : ℝ)) z := fun z => by rw [rot_apply]; unfold zmul; push_cast; rfl
  rw [h, h, ← rot_add]; congr 2; ring

end Inst

end SYMPOLY

namespace SYMPOLY

open F1 F16 F74 F76 FANZETA

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Inst2
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem lift_of {X : Type} [AddCommGroup X] [Module ℝ X] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}
    {ψ : XiVtx B → X} {L : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)} {g : Module.End ℝ ((B →₀ ℝ) × (B →₀ ℝ))} {G : Module.End ℝ X} (hLg : ∀ z, L z = g z)
    (hτ : ∃ τ : XiVtx B → XiVtx B, (∀ c ∈ Xi cs χ ω k, c.image τ ∈ Xi cs χ ω k) ∧ ∀ a, {a} ∈ Xi cs χ ω k → xiRay χ k (τ a) = L (xiRay χ k a))
    (h : ActsAs cs χ ω k ψ L G) : Lift (Xi cs χ ω k) (xiRay χ k) ψ G g := by
  obtain ⟨τ, h1, h2⟩ := hτ
  exact ⟨τ, h1, fun a ha => ⟨by rw [h2 a ha, hLg], h a (τ a) ha (single_im h1 ha) (h2 a ha)⟩⟩

end Inst2

theorem unitProof_SYMFAN : UNIT_SYMFAN := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk X _ _ _ hdim ψ hψ S Z C hS hZ hC
  obtain ⟨hF, f1, f2, f3⟩ := fan_facts cs hM χ hω k hk
  obtain ⟨hty, hall⟩ := ray_facts cs hM χ hω k hk
  obtain ⟨b, e, hbe, hb, he⟩ := base_facts cs hM χ hω k hk
  have hord : 0 < χ.order := by unfold F16.Bicolouring.order; exact orderOf_pos _
  have d : Data cs ω (χ.order + 2) (Xi cs χ ω k) (xiRay χ k) ψ S Z C b e :=
    { hM := hM, hω := hω, hL := by omega, hρ := hF, hψ := hψ, hdim := hdim
      hD := fun w => lift_of (fun _ => rfl) (f1 w) (hS w)
      hA := lift_of (fun z => zz_rot χ z) f2 hZ
      hC := lift_of (fun _ => rfl) f3 hC
      hbe := hbe, hb := hb, he := he, hty := hty, hall := hall }
  obtain ⟨Q, β, m, r⟩ := exists_frame d
  obtain ⟨Θ, h1, h2, h3, h4⟩ := r.main d
  have h5 : ∀ v, {v} ∈ Xi cs χ ω k → ∃ t : ℝ, 0 < t ∧ ψ v = t • Θ (xiRay χ k v) := fun v hv => by
    obtain ⟨t, ht, h⟩ := h1 v hv
    exact ⟨t⁻¹, inv_pos.2 ht, by rw [h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩
  refine ⟨Θ, h5, fun c hc => ?_, fun w z => (h2 w z).symm, fun z => ?_, fun z => (h4 z).symm⟩
  · have h6 : ∀ v, ∃ t : ℝ, v ∈ c → 0 < t ∧ ψ v = t • Θ (xiRay χ k v) := fun v => by
      by_cases hv : v ∈ c
      · obtain ⟨t, ht⟩ := h5 v (single_mem hF hc hv)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose t ht using h6
    exact cone_im Θ (fun a ha => (ht a ha).1) fun a ha => (ht a ha).2
  · rw [zz_rot, h3]

theorem unitProof_SYMPOLY : UNIT_SYMPOLY := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk X _ _ _ hdim φ P hP S Z C hS hZ hC
  obtain ⟨hF, f1, f2, f3⟩ := fan_facts cs hM χ hω k hk
  obtain ⟨b, e, ⟨f, hf, hbe⟩, -, -⟩ := base_facts cs hM χ hω k hk
  have hne : (F16.verts (Xi cs χ ω k)).Nonempty := by
    obtain ⟨i0⟩ := hM.1
    exact ⟨b i0, mem_vtx.2 (single_mem hF hf (hbe i0).1)⟩
  have hψ := polytope_fan hF.1 hP
  set p := bary (Xi cs χ ω k) φ with hp
  -- the affine maps fix the barycentre
  have hfix : ∀ (L : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) (T : X →ᵃ[ℝ] X), Function.Injective L →
      (∃ τ : XiVtx B → XiVtx B, (∀ c ∈ Xi cs χ ω k, c.image τ ∈ Xi cs χ ω k) ∧ ∀ a, {a} ∈ Xi cs χ ω k → xiRay χ k (τ a) = L (xiRay χ k a)) →
      ActsAs cs χ ω k φ L T → T p = p := by
    rintro L T hL ⟨τ, h1, h2⟩ h
    refine bary_fix (τ := τ) (fun v hv => mem_vtx.2 (single_im h1 (mem_vtx.1 hv))) (fun v hv v' hv' hvv => ?_)
      (fun v hv => h v _ (mem_vtx.1 hv) (single_im h1 (mem_vtx.1 hv)) (h2 v (mem_vtx.1 hv))) hne
    have h3 : xiRay χ k v = xiRay χ k v' := hL (by rw [← h2 v (mem_vtx.1 hv), ← h2 v' (mem_vtx.1 hv'), hvv])
    exact vtx_eq hF (mem_vtx.1 hv) (mem_vtx.1 hv') zero_le_one (by rw [h3, one_smul])
  have hlin : ∀ (T : X →ᵃ[ℝ] X), T p = p → ∀ x, T (p + x) = p + T.linear x := fun T hT x => by
    have := T.map_vadd p x
    rw [vadd_eq_add, vadd_eq_add, hT, add_comm x p, add_comm _ p] at this
    exact this
  have hact : ∀ (L : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) (T : X →ᵃ[ℝ] X), T p = p → ActsAs cs χ ω k φ L T →
      ActsAs cs χ ω k (fun v => φ v - p) L T.linear := fun L T hT h v v' hv hv' hvv => by
    have h1 := hlin T hT (φ v - p)
    rw [add_sub_cancel, h v v' hv hv' hvv] at h1
    show T.linear (φ v - p) = φ v' - p
    rw [h1, add_sub_cancel_left]
  have injw : ∀ w, Function.Injective (wmul cs w) := fun w x y h =>
    Prod.ext (F16.Glue.geometricRepresentation_apply_injective cs w (congrArg Prod.fst h)) (F16.Glue.geometricRepresentation_apply_injective cs w (congrArg Prod.snd h))
  have injz : Function.Injective fun z => zmul χ (zmul χ z) := fun x y h => by
    have h' : zmul χ (zmul χ x) = zmul χ (zmul χ y) := h
    rw [zz_rot, zz_rot] at h'
    have h2 := congrArg (rot (-(2 * (Real.pi / ((χ.order + 2 : ℕ) : ℝ))))) h'
    rwa [← rot_add, ← rot_add, neg_add_cancel, rot_zero, rot_zero] at h2
  have injc : Function.Injective (conj (B := B)) := fun x y h => by
    have h' : ((x.1, -x.2) : (B →₀ ℝ) × (B →₀ ℝ)) = (y.1, -y.2) := h
    have a1 := congrArg Prod.fst h'
    have a2 := congrArg Prod.snd h'
    exact Prod.ext a1 (neg_injective a2)
  have pS : ∀ w, S w p = p := fun w => hfix _ (S w) (injw w) (f1 w) (hS w)
  have pZ : Z p = p := hfix _ Z injz f2 hZ
  have pC : C p = p := hfix _ C injc f3 hC
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := unitProof_SYMFAN B W M cs hM χ ω hω k hk X hdim (fun v => φ v - p) hψ (fun w => (S w).linear) Z.linear C.linear
    (fun w => hact _ _ (pS w) (hS w)) (hact _ _ pZ hZ) (hact _ _ pC hC)
  have hcV : ∀ c ∈ Xi cs χ ω k, c ⊆ F16.verts (Xi cs χ ω k) := fun c hc v hv => mem_vtx.2 (single_mem hF hc hv)
  have h2' : ∀ c ∈ Xi cs χ ω k, coneOver p (convexHull ℝ (φ '' (c : Set (XiVtx B)))) = Θ '' coneOf (xiRay χ k) c := fun c hc => by
    rw [coneOver_hull]; exact h2 c hc
  refine ⟨Θ, h1, ?_, h2', fun w z => by rw [hlin _ (pS w), h3], fun z => by rw [hlin _ pZ, h4], fun z => by rw [hlin _ pC, h5]⟩
  ext K
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨c, hc, rfl⟩ := proper_face hP hG
    exact ⟨_, ⟨c, hc, rfl⟩, h2' c hc⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, (hP.2.2.2.2 c (hcV c hc)).1 hc, (h2' c hc).symm⟩

/-- the hypotheses of the form for fans hold for the doubled cluster fan itself, with the actions of `W`, `ζ²` and the conjugation -/
theorem hypotheses_hold {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B ∧ IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) ∧
      (∀ w, ActsAs cs χ ω k (xiRay χ k) (wmul cs w) (sg2 cs w)) ∧
      ActsAs cs χ ω k (xiRay χ k) (fun z => zmul χ (zmul χ z)) (rot (2 * (Real.pi / ((χ.order + 2 : ℕ) : ℝ))) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] _) ∧
      ActsAs cs χ ω k (xiRay χ k) conj (cj B) :=
  ⟨by rw [Module.finrank_prod, Module.finrank_finsupp_self]; ring, (fan_facts cs hM χ hω k hk).1, fun _ _ _ _ _ h => h.symm,
    fun _ _ _ _ h => by rw [h]; exact (zz_rot χ _).symm, fun _ _ _ _ h => h.symm⟩

end SYMPOLY
