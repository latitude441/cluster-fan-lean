/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv1
public import Library.Steps.Rsv2
public import Library.Steps.Rsv5
public import Library.Steps.Cap11a
public import Library.Steps.Cap11b
public import Library.Steps.Cap11c
public import Library.Steps.Cap11d
public import Library.Steps.Cap11e
public import Library.Steps.Cap11f
public import Library.Steps.Cap11g
public import Library.Steps.Cap11h
public import Library.Steps.Cap12a
public import Library.Steps.Cap12b
public import Library.Steps.Cap12bo
public import Library.Steps.Cap12c
public import Library.Steps.Cap12cw
public import Library.Steps.Cap13a
public import Library.Steps.Cap13b
public import Library.Steps.Cap13c
public import Library.Steps.Cap14a
public import Library.Steps.Cap14b
public import Library.Steps.Cap14p
public import Library.Steps.Cap14w
public import Library.Steps.Carter
public import Library.Steps.Cap11cx
public import Library.Base048.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7SEC1
open RSV2 CAP12BO
open scoped InnerProductSpace

section Defs
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `c` is the compression `γ_U` of `γ` to `U`: for each `x` the vector `(1 - c) x` is the vector `z` of `U` with
`E(z, w) = (x, w)` for all `w ∈ U`. Theorem 1.1 gives the formula with a basis. -/
def IsCompression (γ : V ≃ₗᵢ[ℝ] V) (U : Submodule ℝ V) (c : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∀ x : V, x - c x ∈ U ∧ ∀ w ∈ U, eulerForm γ (x - c x) w = ⟪x, w⟫_ℝ

/-- `K_L(U) = {x : E(x, U) = 0}`. -/
def KL (γ : V ≃ₗᵢ[ℝ] V) (U : Submodule ℝ V) : Submodule ℝ V where
  carrier := {x | ∀ y ∈ U, eulerForm γ x y = 0}
  add_mem' := fun {a b} ha hb y hy => by
    have h1 : ⟪resolvent γ a, y⟫_ℝ = 0 := ha y hy
    have h2 : ⟪resolvent γ b, y⟫_ℝ = 0 := hb y hy
    show ⟪resolvent γ (a + b), y⟫_ℝ = 0
    rw [map_add, inner_add_left, h1, h2, add_zero]
  zero_mem' := fun y _ => by
    show ⟪resolvent γ 0, y⟫_ℝ = 0
    rw [map_zero, inner_zero_left]
  smul_mem' := fun c x hx y hy => by
    have h1 : ⟪resolvent γ x, y⟫_ℝ = 0 := hx y hy
    show ⟪resolvent γ (c • x), y⟫_ℝ = 0
    rw [map_smul, real_inner_smul_left, h1, mul_zero]

/-- `K_R(U) = {x : E(U, x) = 0}`. -/
def KR (γ : V ≃ₗᵢ[ℝ] V) (U : Submodule ℝ V) : Submodule ℝ V where
  carrier := {x | ∀ y ∈ U, eulerForm γ y x = 0}
  add_mem' := fun {a b} ha hb y hy => by
    have h1 : ⟪resolvent γ y, a⟫_ℝ = 0 := ha y hy
    have h2 : ⟪resolvent γ y, b⟫_ℝ = 0 := hb y hy
    show ⟪resolvent γ y, a + b⟫_ℝ = 0
    rw [inner_add_right, h1, h2, add_zero]
  zero_mem' := fun y _ => inner_zero_right _
  smul_mem' := fun c x hx y hy => by
    have h1 : ⟪resolvent γ y, x⟫_ℝ = 0 := hx y hy
    show ⟪resolvent γ y, c • x⟫_ℝ = 0
    rw [real_inner_smul_right, h1, mul_zero]

/-- The matrix `AᵀBA` of a family of columns `A`. -/
noncomputable def gramB (γ : V ≃ₗᵢ[ℝ] V) {k : ℕ} (A : Fin k → V) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ⟪A i, resolvent γ (A j)⟫_ℝ

end Defs

/-- **Theorem 1.1 of the earlier paper on parabolic geometry and homology** (McCammond and Paolini), all clauses. -/
def UNIT_11 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V),
    (∀ v : V, γ v = v → v = 0) →
    -- the definition of the compression: `γ_U` exists, is unique, and is `1 - A (AᵀBA)⁻¹ Aᵀ` for each basis matrix `A` of `U`
    (∀ U : Submodule ℝ V, ∃! c : V ≃ₗᵢ[ℝ] V, IsCompression γ U c) ∧
    (∀ (U : Submodule ℝ V) (c : V ≃ₗᵢ[ℝ] V), IsCompression γ U c → ∀ (k : ℕ) (A : Fin k → V), LinearIndependent ℝ A →
      Submodule.span ℝ (Set.range A) = U → (gramB γ A).det ≠ 0 ∧
        ∀ x : V, c x = x - ∑ i, Matrix.mulVec (gramB γ A)⁻¹ (fun j => ⟪A j, x⟫_ℝ) i • A i) ∧
    -- (a) `E` is the Wall form of `γ`
    ((∀ x y : V, eulerForm γ x y + eulerForm γ y x = ⟪x, y⟫_ℝ) ∧ (∀ x : V, eulerForm γ x x = ‖x‖ ^ 2 / 2) ∧
      (∀ x y : V, eulerForm γ (γ x) y = - eulerForm γ y x)) ∧
    -- (b) the compression: moved space, ranks, uniqueness, Wall form
    (∀ (U : Submodule ℝ V) (c : V ≃ₗᵢ[ℝ] V), IsCompression γ U c →
      movSp c = U ∧
      Module.finrank ℝ (LinearMap.range (1 - c.toLinearEquiv.toLinearMap)) +
        Module.finrank ℝ (LinearMap.range (c.toLinearEquiv.toLinearMap - γ.toLinearEquiv.toLinearMap)) = Module.finrank ℝ V ∧
      (∀ c' : V ≃ₗᵢ[ℝ] V, movSp c' = U →
        Module.finrank ℝ (LinearMap.range (1 - c'.toLinearEquiv.toLinearMap)) +
          Module.finrank ℝ (LinearMap.range (c'.toLinearEquiv.toLinearMap - γ.toLinearEquiv.toLinearMap)) = Module.finrank ℝ V →
        c' = c) ∧
      -- the Wall form of `γ_U` on its moved space is the restriction of `E`
      ∀ x ∈ U, (∃! z : V, z ∈ U ∧ z - c z = x) ∧ ∀ z ∈ U, z - c z = x → ∀ y ∈ U, ⟪z, y⟫_ℝ = eulerForm γ x y) ∧
    -- (b) `u ↦ Mov(u)` is an order isomorphism from `[1, γ]_O` onto the subspaces, with inverse `U ↦ γ_U`
    ((∀ u : V ≃ₗᵢ[ℝ] V, absLeqO u γ → IsCompression γ (movSp u) u) ∧
      (∀ (U : Submodule ℝ V) (c : V ≃ₗᵢ[ℝ] V), IsCompression γ U c → absLeqO c γ ∧ movSp c = U) ∧
      (∀ u v : V ≃ₗᵢ[ℝ] V, absLeqO u γ → absLeqO v γ → (absLeqO u v ↔ movSp u ≤ movSp v))) ∧
    -- (b') compressions in a subgroup `W`
    (∀ W : Subgroup (V ≃ₗᵢ[ℝ] V), γ ∈ W → ∀ (U : Submodule ℝ V) (c : V ≃ₗᵢ[ℝ] V), IsCompression γ U c →
      (c ∈ W ↔ ∃ u ∈ W, absLeqO u γ ∧ movSp u = U) ∧ ∀ u ∈ W, absLeqO u γ → movSp u = U → c = u) ∧
    -- (c) `T = U ⊕ (T ∖_E U)` and `γ_T = γ_{T ∖_E U} γ_U`
    (∀ U T : Submodule ℝ V, U ≤ T →
      U ⊔ (T ⊓ KL γ U) = T ∧ U ⊓ (T ⊓ KL γ U) = ⊥ ∧
      ∀ cT cK cU : V ≃ₗᵢ[ℝ] V, IsCompression γ T cT → IsCompression γ (T ⊓ KL γ U) cK → IsCompression γ U cU → cT = cK * cU) ∧
    -- (d) the two perpendiculars
    ((∀ U : Submodule ℝ V, KL γ U = (U.map (LinearMap.adjoint (resolvent γ)))ᗮ) ∧
      (∀ U : Submodule ℝ V, KR γ U = (U.map (resolvent γ))ᗮ) ∧
      (∀ U : Submodule ℝ V, KL γ (KL γ U) = U.map γ.toLinearEquiv.toLinearMap) ∧
      (∀ U : Submodule ℝ V, KR γ (KL γ U) = U) ∧ (∀ U : Submodule ℝ V, KL γ (KR γ U) = U) ∧
      (∀ u : V ≃ₗᵢ[ℝ] V, absLeqO u γ → KL γ (movSp u) = movSp (γ * u⁻¹) ∧ KR γ (movSp u) = movSp (u⁻¹ * γ)))

/-- **Theorem 1.2 of the earlier paper on parabolic geometry and homology** (Ordered triangularity), all clauses. In (c) the group is a finite Coxeter group in its geometric representation, `γ` is a
Coxeter element, and the order is the absolute order of `W`. -/
def UNIT_12 : Prop :=
  -- (a)
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (k : ℕ) (b : Fin k → V), (∀ i, b i ≠ 0) →
    ∀ x : V, x - prodR b x = ∑ i, Matrix.mulVec (CAP12.triU b)⁻¹ (fun j => ⟪b j, x⟫_ℝ) i • b i) ∧
  -- (b)
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V) (k : ℕ) (b : Fin k → V),
    (∀ v : V, γ v = v → v = 0) → (∀ i, b i ≠ 0) →
      ((∀ i j, i < j → eulerForm γ (b i) (b j) = 0) ↔ gramB γ b = CAP12.triU b) ∧
      ((∀ i j, i < j → eulerForm γ (b i) (b j) = 0) ↔
        (Module.finrank ℝ (movSp (prodR b)) = k ∧
          Module.finrank ℝ (LinearMap.range ((prodR b).toLinearEquiv.toLinearMap - γ.toLinearEquiv.toLinearMap)) + k =
            Module.finrank ℝ V)) ∧
      ((∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
        absLeqO (prodR b) γ ∧ movSp (prodR b) = Submodule.span ℝ (Set.range b) ∧
        fixSp ((prodR b)⁻¹ * γ) = (Submodule.span ℝ (Set.range b)).map (resolvent γ) ∧
        fixSp (γ * (prodR b)⁻¹) = (Submodule.span ℝ (Set.range b)).map (LinearMap.adjoint (resolvent γ)))) ∧
  -- (c)
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (γ : W),
    CAP12CW.IsCoxElt cs γ →
      (∀ (k : ℕ) (t : Fin k → W) (a : Fin k → B →₀ ℝ), (∀ j, F9.IsRootReflection cs (a j) (t j)) →
        ((Module.finrank ℝ (PRINTBR.movSp cs (List.ofFn t).prod) = k ∧
            Module.finrank ℝ (LinearMap.range (F16.CoxeterSystem.geometricRepresentation cs (List.ofFn t).prod -
              F16.CoxeterSystem.geometricRepresentation cs γ)) + k = Fintype.card B) ↔
          (PRINTBR.reflLen cs (List.ofFn t).prod = k ∧ PRINTBR.absOrd cs (List.ofFn t).prod γ))) ∧
      ∀ a ∈ F16.roots cs, ∀ b ∈ F16.roots cs,
        (CAP11CX.Eform cs γ a b = 0 → PRINTBR.absOrd cs (F16.rootRefl cs a * F16.rootRefl cs b) γ) ∧
        (a ≠ b → a ≠ -b → PRINTBR.absOrd cs (F16.rootRefl cs a * F16.rootRefl cs b) γ → CAP11CX.Eform cs γ a b = 0))

/-- `θ` lists the principal angles between `U'` and `U`: there is an orthonormal basis `f` of `U` whose projections to `U'` are
pairwise orthogonal of length `cos θ_i`, `0 ≤ θ_i ≤ π/2`. (If `dim U > dim U'`, the additional angles are `π/2`.) -/
def PrincipalAngles {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (U' U : Submodule ℝ V) (θ : Fin (Module.finrank ℝ U) → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) ∧ ∃ f : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U,
    ∀ i j, ⟪U'.starProjection (f i : V), U'.starProjection (f j : V)⟫_ℝ = if i = j then Real.cos (θ i) ^ 2 else 0

/-- **Proposition 1.3 of the earlier paper on parabolic geometry and homology** (Determinant law), all clauses. for the
compression `c = γ_X` it is `δ(X)`. -/
def UNIT_13 : Prop :=
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V),
    (∀ v : V, γ v = v → v = 0) →
    -- (a)
    (∀ (U : Submodule ℝ V) (c : V ≃ₗᵢ[ℝ] V), IsCompression γ U c → ∀ (k : ℕ) (A : Fin k → V), LinearIndependent ℝ A →
      Submodule.span ℝ (Set.range A) = U → CAP13C.cd c = (Matrix.of fun i j => ⟪A i, A j⟫_ℝ).det / (gramB γ A).det) ∧
    -- (b)
    (∀ (U' U : Submodule ℝ V) (cT c' c : V ≃ₗᵢ[ℝ] V), (∀ x ∈ U', ∀ y ∈ U, eulerForm γ x y = 0) →
      IsCompression γ (U' ⊔ U) cT → IsCompression γ U' c' → IsCompression γ U c →
      U' ⊓ U = ⊥ ∧ (∃ θ, PrincipalAngles U' U θ) ∧
      (∀ θ, PrincipalAngles U' U θ → CAP13C.cd cT = CAP13C.cd c' * CAP13C.cd c * ∏ i, Real.sin (θ i) ^ 2) ∧
      CAP13C.cd cT ≤ CAP13C.cd c' * CAP13C.cd c ∧
      (CAP13C.cd cT = CAP13C.cd c' * CAP13C.cd c ↔ ∀ x ∈ U', ∀ y ∈ U, ⟪x, y⟫_ℝ = 0))) ∧
  -- (c), `v ⋖ v t_α` in the absolute order
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : V ≃ₗᵢ[ℝ] V) (α : V), α ≠ 0 →
    absLeqO v (v * tR α) → reflLenO (v * tR α) = reflLenO v + 1 →
      CAP13C.cd (v * tR α) = 2 * CAP13C.cd v * ‖(fixSp v).starProjection α‖ ^ 2 / ‖α‖ ^ 2)

/-- **Theorem 1.4 of the earlier paper on parabolic geometry and homology** (Residual transport and dual roots), all clauses, for an orthogonal map `γ` without the
eigenvalue `1` and nonzero vectors `b_i`; for a Coxeter element of a finite reflection group `W` and its roots this is the printed
statement. -/
def UNIT_14 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V),
    (∀ v : V, γ v = v → v = 0) →
    -- (a) the element left over by an `E`-triangular sequence
    (∀ (k : ℕ) (b : Fin k → V), (∀ i, b i ≠ 0) → (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
      let X := Submodule.span ℝ (Set.range fun i => LinearMap.adjoint (resolvent γ) (b i))
      let κ := γ * (prodR b)⁻¹
      KL γ (Submodule.span ℝ (Set.range b)) = Xᗮ ∧ IsCompression γ Xᗮ κ ∧ fixSp κ = X ∧
      (∀ x ∈ Xᗮ, (∃! z : V, z ∈ Xᗮ ∧ z - κ z = x) ∧ ∀ z ∈ Xᗮ, z - κ z = x → ∀ y ∈ Xᗮ, ⟪z, y⟫_ℝ = eulerForm γ x y) ∧
      ∀ W : Subgroup (V ≃ₗᵢ[ℝ] V), γ ∈ W → (∀ i, tR (b i) ∈ W) → κ ∈ W ∧ ∀ x ∈ X, κ x = x) ∧
    -- (b) the dual roots of a factorization of `γ`
    (∀ (n : ℕ) (b : Fin n → V), (∀ i, b i ≠ 0) → Module.finrank ℝ V = n → prodR b = γ →
      (∀ i j : Fin n, ⟪RSV5.pref b (i : ℕ) (b i), LinearMap.adjoint (resolvent γ) (b j)⟫_ℝ = if i = j then ‖b i‖ ^ 2 / 2 else 0) ∧
      (∀ i j : Fin n, ⟪(2 / ‖b i‖ ^ 2) • RSV5.pref b (i : ℕ) (b i), LinearMap.adjoint (resolvent γ) (b j)⟫_ℝ = if i = j then 1 else 0) ∧
      (∀ D : Finset (Fin n),
        γ * (List.ofFn fun i => if i ∈ D then tR (b i) else 1).prod⁻¹ =
          (List.ofFn fun i => if i ∈ D then 1 else tR (RSV5.pref b (i : ℕ) (b i))).reverse.prod) ∧
      LinearIndependent ℝ (fun j => LinearMap.adjoint (resolvent γ) (b j)) ∧
      (∀ y : V, (∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ y = ∑ j, c j • LinearMap.adjoint (resolvent γ) (b j)) ↔
        ∀ i : Fin n, 0 ≤ ⟪RSV5.pref b (i : ℕ) (b i), y⟫_ℝ))

end P7SEC1

namespace HXP7SEC1Aux
open RSV2 CAP12BO P7SEC1
open scoped InnerProductSpace

section One
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Scherk: the reflection length in the orthogonal group is the dimension of the moved space -/
theorem len_eq (u : V ≃ₗᵢ[ℝ] V) : reflLenO u = Module.finrank ℝ (movSp u) := by
  rw [HXCAP12BOAux.reflLenO_eq_codim_fix u]
  have h : Module.finrank ℝ (movSp u) + Module.finrank ℝ (fixSp u) = Module.finrank ℝ V :=
    LinearMap.finrank_range_add_finrank_ker (u.toLinearEquiv.toLinearMap - 1)
  omega

theorem leq_iff (u v : V ≃ₗᵢ[ℝ] V) : absLeqO u v ↔
    Module.finrank ℝ (movSp u) + Module.finrank ℝ (movSp (u⁻¹ * v)) = Module.finrank ℝ (movSp v) := by
  unfold absLeqO
  rw [len_eq, len_eq, len_eq]

variable {γ : V ≃ₗᵢ[ℝ] V} (hγ : ∀ v : V, γ v = v → v = 0)
include hγ

theorem euler_self {x : V} (h : eulerForm γ x x = 0) : x = 0 := by
  have h1 : eulerForm γ x x = ‖x‖ ^ 2 / 2 := (CAP11A.unitProof_CAP11A V γ hγ).2.1 x
  rw [h1] at h
  have : ‖x‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp this)

theorem comp_unique {U : Submodule ℝ V} {c c' : V ≃ₗᵢ[ℝ] V} (h : IsCompression γ U c) (h' : IsCompression γ U c') : c' = c := by
  apply LinearIsometryEquiv.ext
  intro x
  have hd : (x - c x) - (x - c' x) ∈ U := Submodule.sub_mem _ (h x).1 (h' x).1
  have h0 : eulerForm γ ((x - c x) - (x - c' x)) ((x - c x) - (x - c' x)) = 0 := by
    have h1 := (h x).2 _ hd
    have h2 := (h' x).2 _ hd
    unfold eulerForm at h1 h2 ⊢
    rw [map_sub, inner_sub_left, h1, h2, sub_self]
  have := euler_self hγ h0
  rw [sub_sub_sub_cancel_left] at this
  exact sub_eq_zero.mp this

theorem comp_of_le {u : V ≃ₗᵢ[ℝ] V} (h : absLeqO u γ) : IsCompression γ (movSp u) u := by
  have h1 := (CAP11F.unitProof_CAP11F V γ hγ).1 u ((leq_iff u γ).mp h)
  refine fun x => ⟨⟨-x, ?_⟩, fun w hw => h1 x w hw⟩
  show u (-x) - -x = x - u x
  rw [map_neg]
  abel

theorem comp_exists (U : Submodule ℝ V) : ∃ u : V ≃ₗᵢ[ℝ] V, absLeqO u γ ∧ movSp u = U ∧ IsCompression γ U u := by
  obtain ⟨u, hu, hU⟩ := (CAP11F.unitProof_CAP11F V γ hγ).2.1 U
  have hu' : absLeqO u γ := (leq_iff u γ).mpr hu
  have hU' : movSp u = U := hU
  exact ⟨u, hu', hU', hU' ▸ comp_of_le hγ hu'⟩

theorem comp_le {U : Submodule ℝ V} {c : V ≃ₗᵢ[ℝ] V} (h : IsCompression γ U c) : absLeqO c γ ∧ movSp c = U := by
  obtain ⟨u, hu, hU, hc⟩ := comp_exists hγ U
  rw [comp_unique hγ hc h]
  exact ⟨hu, hU⟩

theorem comp_matrix {U : Submodule ℝ V} {c : V ≃ₗᵢ[ℝ] V} (h : IsCompression γ U c) {k : ℕ} {A : Fin k → V}
    (hA : LinearIndependent ℝ A) (hU : Submodule.span ℝ (Set.range A) = U) : (gramB γ A).det ≠ 0 ∧
        ∀ x : V, c x = x - ∑ i, Matrix.mulVec (gramB γ A)⁻¹ (fun j => ⟪A j, x⟫_ℝ) i • A i := by
  have ev (y : Fin k → ℝ) (i : Fin k) : eulerForm γ (∑ j, y j • A j) (A i) = (gramB γ A).mulVec y i := by
    unfold eulerForm gramB
    rw [map_sum, sum_inner]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, real_inner_smul_left]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm, mul_comm]
  have hdet : (gramB γ A).det ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hy
    have hz : ∑ j, y j • A j = 0 := by
      apply euler_self hγ
      have hs : ∀ w ∈ Submodule.span ℝ (Set.range A), eulerForm γ (∑ j, y j • A j) w = 0 := by
        intro w hw
        obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
        have : eulerForm γ (∑ j, y j • A j) (∑ i, d i • A i) = ∑ i, d i * eulerForm γ (∑ j, y j • A j) (A i) := by
          unfold eulerForm
          rw [inner_sum]
          exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
        rw [this]
        exact Finset.sum_eq_zero fun i _ => by rw [ev, hy0]; simp
      exact hs _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    exact funext fun j => (Fintype.linearIndependent_iff.mp hA) y hz j
  refine ⟨hdet, fun x => ?_⟩
  set y := (gramB γ A)⁻¹.mulVec (fun j => ⟪A j, x⟫_ℝ) with hy
  have hmem : ∑ j, y j • A j ∈ U := by
    rw [← hU]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hd : (x - c x) - ∑ j, y j • A j ∈ U := Submodule.sub_mem _ (h x).1 hmem
  have hA0 (i : Fin k) : eulerForm γ ((x - c x) - ∑ j, y j • A j) (A i) = 0 := by
    have hAi : A i ∈ U := hU ▸ Submodule.subset_span ⟨i, rfl⟩
    have h1 := (h x).2 _ hAi
    have h2 := ev y i
    have h3 : (gramB γ A).mulVec y = fun j => ⟪A j, x⟫_ℝ := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    rw [h3] at h2
    unfold eulerForm at h1 h2 ⊢
    rw [map_sub, inner_sub_left, h1, h2, real_inner_comm, sub_self]
  have h0 : eulerForm γ ((x - c x) - ∑ j, y j • A j) ((x - c x) - ∑ j, y j • A j) = 0 := by
    have hs : ∀ w ∈ Submodule.span ℝ (Set.range A), eulerForm γ ((x - c x) - ∑ j, y j • A j) w = 0 := by
      intro w hw
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
      unfold eulerForm
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [real_inner_smul_right]
        have := hA0 i
        unfold eulerForm at this
        rw [this, mul_zero]
    exact hs _ (hU ▸ hd)
  have h4 := sub_eq_zero.mp (euler_self hγ h0)
  rw [← h4]
  abel

end One

theorem theorem11 : UNIT_11 := by
  intro V _ _ _ γ hγ
  have hA := CAP11A.unitProof_CAP11A V γ hγ
  have hG := CAP11G.unitProof_CAP11G V γ hγ
  have hKL (U : Submodule ℝ V) : KL γ U = (U.map (LinearMap.adjoint (resolvent γ)))ᗮ := Submodule.ext fun x => hG.1 U x
  have hKR (U : Submodule ℝ V) : KR γ U = (U.map (resolvent γ))ᗮ := Submodule.ext fun x => hG.2.1 U x
  refine ⟨fun U => ?_, fun U c hc k A hli hU => comp_matrix hγ hc hli hU, hA, fun U c hc => ?_,
    ⟨fun u hu => comp_of_le hγ hu, fun U c hc => comp_le hγ hc, fun u v hu hv => ?_⟩, fun W hW U c hc => ?_, fun U T hUT => ?_,
    hKL, hKR, fun U => ?_, fun U => ?_, fun U => ?_, fun u hu => ?_⟩
  · obtain ⟨u, -, -, h⟩ := comp_exists hγ U
    exact ⟨u, h, fun c hc => comp_unique hγ h hc⟩
  · have h1 := CAP11B.unitProof_CAP11B V γ U hγ c.toLinearEquiv.toLinearMap hc
    have h2 := CAP11E.unitProof_CAP11E V γ U hγ c.toLinearEquiv.toLinearMap hc
    exact ⟨h1.2.1, h1.2.2.1, fun c' h3 h4 => LinearIsometryEquiv.ext fun x => h1.2.2.2 c' h3 h4 x, h2⟩
  · rw [leq_iff u v]
    exact (CAP11F.unitProof_CAP11F V γ hγ).2.2 u v ((leq_iff u γ).mp hu) ((leq_iff v γ).mp hv)
  · have h1 := CAP11H.unitProof_CAP11H V γ U hγ W hW c.toLinearEquiv.toLinearMap hc
    refine ⟨?_, fun u hu hle hm => LinearIsometryEquiv.ext fun x => h1.2 u hu ((leq_iff u γ).mp hle) hm x⟩
    constructor
    · exact fun hcW => ⟨c, hcW, comp_le hγ hc⟩
    · rintro ⟨u, hu, hle, hm⟩
      have : c = u := LinearIsometryEquiv.ext fun x => h1.2 u hu ((leq_iff u γ).mp hle) hm x
      exact this ▸ hu
  · have h1 := CAP11C.unitProof_CAP11C V γ hγ U T hUT
    refine ⟨le_antisymm (sup_le hUT inf_le_left) fun x hx => ?_, ?_, fun cT cK cU hT hK hU => ?_⟩
    · obtain ⟨u, hu, k, hk, hk0, rfl⟩ := h1.1 x hx
      exact Submodule.add_mem_sup hu ⟨hk, hk0⟩
    · rw [eq_bot_iff]
      rintro x ⟨hx, -, hx0⟩
      exact h1.2 x hx hx0
    · exact LinearIsometryEquiv.ext fun x => CAP11D.unitProof_CAP11D V γ U T hγ hUT cT.toLinearEquiv.toLinearMap
        cK.toLinearEquiv.toLinearMap cU.toLinearEquiv.toLinearMap hT
        (fun y => ⟨(hK y).1, fun w hw hw0 => (hK y).2 w ⟨hw, hw0⟩⟩) hU x
  · exact Submodule.ext fun x => hG.2.2.1 U x
  · exact Submodule.ext fun x => hG.2.2.2.1 U x
  · exact Submodule.ext fun x => hG.2.2.2.2.1 U x
  · have h1 := hG.2.2.2.2.2 u ((leq_iff u γ).mp hu)
    exact ⟨Submodule.ext h1.1, Submodule.ext h1.2⟩

end HXP7SEC1Aux

namespace HXP7SEC1Aux
open RSV2 CAP12BO P7SEC1
open scoped InnerProductSpace

section Cox
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {γ : W}
local notation "β" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
open F16.Glue (geometricRepresentation_mul_apply)

theorem two_roots (hγ : CAP12CW.IsCoxElt cs γ) {a b : B →₀ ℝ} (ha : a ∈ F16.roots cs) (hb : b ∈ F16.roots cs) :
    (CAP11CX.Eform cs γ a b = 0 → PRINTBR.absOrd cs (F16.rootRefl cs a * F16.rootRefl cs b) γ) ∧
    (a ≠ b → a ≠ -b → PRINTBR.absOrd cs (F16.rootRefl cs a * F16.rootRefl cs b) γ → CAP11CX.Eform cs γ a b = 0) := by
  obtain ⟨hunit, hE⟩ := CAP11CX.unitProof_CAP11CX B W M cs γ hγ
  have h12 := CAP12CW.unitProof_CAP12CW B W M cs γ hγ 2 ![F16.rootRefl cs a, F16.rootRefl cs b] ![a, b] (by
    intro j
    fin_cases j
    · exact F48.RootApi.isRootReflection_rootRefl cs ha
    · exact F48.RootApi.isRootReflection_rootRefl cs hb)
  have hprod : (List.ofFn ![F16.rootRefl cs a, F16.rootRefl cs b]).prod = F16.rootRefl cs a * F16.rootRefl cs b := by
    simp [List.ofFn_succ]
  rw [hprod] at h12
  set u := F16.rootRefl cs a * F16.rootRefl cs b with hu
  have one (r) (hr : r ∈ F16.roots cs) : β r r = 1 := by
    obtain ⟨w, i, rfl⟩ := hr
    exact F16.Glue.geometricForm_root_self cs w i
  have ref (r) (hr : r ∈ F16.roots cs) (x) := F48.RootApi.rootRefl_apply cs hr x
  have act (x) : σ u x = σ (F16.rootRefl cs a) (σ (F16.rootRefl cs b) x) := geometricRepresentation_mul_apply cs _ _ x
  set R := CAP11CX.Bres cs γ with hR
  have hRl (y) : R y - σ γ (R y) = y := LinearMap.congr_fun (Ring.mul_inverse_cancel _ hunit) y
  have hEf (x y) : CAP11CX.Eform cs γ x y = β (R x) y := rfl
  have hcomm (x y) := F16.Glue.geometricForm_comm (M := M) x y
  have hself (r) (hr : r ∈ F16.roots cs) : β r (R r) = 1 / 2 := by
    rw [hcomm, ← hEf, (hE r r).2.1, one r hr]
  have hdim : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B := by simp
  -- the moved space lies in the plane of `a`, `b`
  have hmov : PRINTBR.movSp cs u ≤ Submodule.span ℝ {a, b} := by
    rintro _ ⟨x, rfl⟩
    change σ u x - x ∈ _
    rw [act, ref a ha, ref b hb]
    rw [show x - (2 * β b x) • b - (2 * β a (x - (2 * β b x) • b)) • a - x =
      (-(2 * β a (x - (2 * β b x) • b))) • a + (-(2 * β b x)) • b by module]
    exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
  have hle2 : Module.finrank ℝ (Submodule.span ℝ {a, b}) ≤ 2 := by
    have := finrank_span_le_card (R := ℝ) ({a, b} : Set (B →₀ ℝ))
    refine this.trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  have hsum : Fintype.card B ≤ Module.finrank ℝ (PRINTBR.movSp cs u) + Module.finrank ℝ (LinearMap.range (σ u - σ γ)) := by
    have htop : (⊤ : Submodule ℝ (B →₀ ℝ)) ≤ PRINTBR.movSp cs u ⊔ LinearMap.range (σ u - σ γ) := by
      intro y _
      have : y = σ u (-(R y)) - (-(R y)) + (σ u (R y) - σ γ (R y)) := by
        rw [map_neg]
        conv_lhs => rw [← hRl y]
        abel
      rw [this]
      exact Submodule.add_mem_sup ⟨-(R y), rfl⟩ ⟨R y, rfl⟩
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top, hdim] at h1
    exact h1.trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hindep (h1 : a ≠ b) (h2 : a ≠ -b) : LinearIndependent ℝ ![a, b] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hs : s ^ 2 = t ^ 2 := by
      have e : s • a = -(t • b) := eq_neg_of_add_eq_zero_left hst
      have e2 : β (s • a) (s • a) = β (-(t • b)) (-(t • b)) := by rw [e]
      simp only [map_smul, map_neg, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, one a ha, one b hb] at e2
      nlinarith
    by_cases ht : t = 0
    · subst ht
      exact ⟨by nlinarith, rfl⟩
    · exfalso
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
      · apply h2
        have : t • (a + b) = 0 := by rw [smul_add, ← h]; rwa [← h] at hst
        exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp this).resolve_left ht)
      · apply h1
        have : t • (b - a) = 0 := by
          rw [h, neg_smul] at hst
          rw [smul_sub, ← hst]
          abel
        exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left ht)).symm
  -- for independent roots the moved space is the plane
  have hmov2 (hli : LinearIndependent ℝ ![a, b]) : Module.finrank ℝ (PRINTBR.movSp cs u) = 2 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ {a, b}) = 2 := by
      have := finrank_span_eq_card hli
      rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Fintype.card_fin] at this
    apply le_antisymm (h1 ▸ Submodule.finrank_mono hmov)
    have hker : LinearMap.ker (σ u - LinearMap.id) ≤ LinearMap.ker (β a) ⊓ LinearMap.ker (β b) := by
      intro x hx
      have hx' : σ u x = x := sub_eq_zero.mp hx
      rw [act, ref a ha, ref b hb] at hx'
      have h2 : (-(2 * β a (x - (2 * β b x) • b))) • a + (-(2 * β b x)) • b = 0 := by
        have := sub_eq_zero.mpr hx'
        rw [← this]
        module
      obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.mp hli _ _ h2
      have hb0 : β b x = 0 := by linarith
      rw [hb0] at h3
      simp only [mul_zero, zero_smul, sub_zero] at h3
      exact ⟨by show β a x = 0; linarith, hb0⟩
    have h5 : Module.finrank ℝ (PRINTBR.movSp cs u) + Module.finrank ℝ (LinearMap.ker (σ u - LinearMap.id)) = Fintype.card B := by
      rw [← hdim]
      exact LinearMap.finrank_range_add_finrank_ker (σ u - LinearMap.id)
    have h6 := Submodule.finrank_mono hker
    have h7 : Module.finrank ℝ ↥(LinearMap.ker (β a) ⊓ LinearMap.ker (β b)) + 2 ≤ Fintype.card B := by
      let L : (B →₀ ℝ) →ₗ[ℝ] ℝ × ℝ := (β a).prod (β b)
      have hL : LinearMap.ker L = LinearMap.ker (β a) ⊓ LinearMap.ker (β b) := LinearMap.ker_prod _ _
      have hsur : Function.Surjective L := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [Module.finrank_prod, Module.finrank_self]
        have hmap : LinearIndependent ℝ (fun i : Fin 2 => L (![a, b] i)) := by
          rw [show (fun i : Fin 2 => L (![a, b] i)) = ![L a, L b] by ext i <;> fin_cases i <;> rfl, LinearIndependent.pair_iff]
          intro s t hst
          have e1 : β (s • a + t • b) (s • a + t • b) = 0 := by
            have h8 : s * β a a + t * β a b = 0 := congrArg Prod.fst hst
            have h9 : s * β b a + t * β b b = 0 := congrArg Prod.snd hst
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linear_combination s * h8 + t * h9
          have e2 : s • a + t • b = 0 := by
            by_contra hne
            exact (F16.Glue.geometricForm_pos cs _ hne).ne' e1
          exact LinearIndependent.pair_iff.mp hli s t e2
        have hsub : Submodule.span ℝ (Set.range fun i : Fin 2 => L (![a, b] i)) ≤ LinearMap.range L := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨_, rfl⟩
        have h8 := Submodule.finrank_mono hsub
        rw [finrank_span_eq_card hmap, Fintype.card_fin] at h8
        have h9 := Submodule.finrank_le (LinearMap.range L)
        rw [Module.finrank_prod, Module.finrank_self] at h9
        omega
      have h8 := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_prod, Module.finrank_self, hL, hdim] at h8
      omega
    omega
  constructor
  · intro h0
    have h0' : β (R a) b = 0 := h0
    have hba : β a b = β (R b) a := by
      have := (hE a b).1
      rw [h0, zero_add] at this
      exact this.symm
    have hne1 : a ≠ b := by
      rintro rfl
      have := (hE a a).2.1
      rw [h0, one a ha] at this
      norm_num at this
    have hne2 : a ≠ -b := by
      intro h
      have h1 : β (R b) b = 0 := by
        rw [h, map_neg, map_neg, LinearMap.neg_apply] at h0'
        linarith
      rw [hcomm, hself b hb] at h1
      norm_num at h1
    have hli := hindep hne1 hne2
    have hm := hmov2 hli
    refine ((h12.mp ⟨hm, ?_⟩)).2
    -- `B a` and `B b` are in the kernel of `u - γ`
    have ka : σ u (R a) = σ γ (R a) := by
      have e : σ γ (R a) = R a - a := by rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']; exact (hRl a).symm
      rw [e, act, ref b hb, hcomm b, h0', mul_zero, zero_smul, sub_zero, ref a ha, hself a ha]
      norm_num
    have kb : σ u (R b) = σ γ (R b) := by
      have e : σ γ (R b) = R b - b := by rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']; exact (hRl b).symm
      rw [e, act, ref b hb, hself b hb]
      norm_num
      rw [ref a ha b, hba, ref a ha (R b), hcomm a (R b)]
      abel
    have hinjR : Function.Injective R := by
      intro x y hxy
      rw [← hRl x, ← hRl y, hxy]
    have hker2 : 2 ≤ Module.finrank ℝ (LinearMap.ker (σ u - σ γ)) := by
      have h1 : LinearIndependent ℝ (fun i : Fin 2 => R (![a, b] i)) := hli.map' R (LinearMap.ker_eq_bot.mpr hinjR)
      have h2 : Submodule.span ℝ (Set.range fun i : Fin 2 => R (![a, b] i)) ≤ LinearMap.ker (σ u - σ γ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact sub_eq_zero.mpr ka
        · exact sub_eq_zero.mpr kb
      have h3 := Submodule.finrank_mono h2
      rwa [finrank_span_eq_card h1, Fintype.card_fin] at h3
    have h4 := LinearMap.finrank_range_add_finrank_ker (σ u - σ γ)
    rw [hdim] at h4
    omega
  · intro hne1 hne2 hle
    have hli := hindep hne1 hne2
    have hm := hmov2 hli
    have hlen : PRINTBR.reflLen cs u = 2 := by
      have h1 := CARTER.unitProof_CARTER.2.1 B W M cs u
      have h2 : Module.finrank ℝ (PRINTBR.movSp cs u) + Module.finrank ℝ (PRINTBR.fixSp cs u) = Fintype.card B := by
        rw [← hdim]
        exact LinearMap.finrank_range_add_finrank_ker (σ u - LinearMap.id)
      omega
    have h3 := (h12.mpr ⟨hlen, hle⟩).2
    -- the two ranges are independent
    have hdis : PRINTBR.movSp cs u ⊓ LinearMap.range (σ u - σ γ) = ⊥ := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (PRINTBR.movSp cs u) (LinearMap.range (σ u - σ γ))
      have htop : (⊤ : Submodule ℝ (B →₀ ℝ)) ≤ PRINTBR.movSp cs u ⊔ LinearMap.range (σ u - σ γ) := by
        intro y _
        have : y = σ u (-(R y)) - (-(R y)) + (σ u (R y) - σ γ (R y)) := by
          rw [map_neg]
          conv_lhs => rw [← hRl y]
          abel
        rw [this]
        exact Submodule.add_mem_sup ⟨-(R y), rfl⟩ ⟨R y, rfl⟩
      have h2 := Submodule.finrank_mono htop
      rw [finrank_top, hdim] at h2
      have h4 := Submodule.finrank_le (PRINTBR.movSp cs u ⊔ LinearMap.range (σ u - σ γ))
      rw [hdim] at h4
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hplane : PRINTBR.movSp cs u = Submodule.span ℝ {a, b} :=
      Submodule.eq_of_le_of_finrank_le hmov (hm ▸ hle2)
    have hz : σ u (R a) - σ γ (R a) = 0 := by
      have h1 : σ u (R a) - σ γ (R a) ∈ PRINTBR.movSp cs u ⊓ LinearMap.range (σ u - σ γ) := by
        refine ⟨?_, ⟨R a, rfl⟩⟩
        have e : σ u (R a) - σ γ (R a) = a + (σ u (R a) - R a) := by
          conv_rhs => enter [1]; rw [← hRl a]
          abel
        rw [e]
        exact Submodule.add_mem _ (hplane ▸ Submodule.subset_span (Set.mem_insert _ _)) ⟨R a, rfl⟩
      rw [hdis] at h1
      exact (Submodule.mem_bot ℝ).mp h1
    have e1 : σ γ (R a) = R a - a := by rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']; exact (hRl a).symm
    have e2 : σ u (R a) = R a - a - (2 * β b (R a)) • σ (F16.rootRefl cs a) b := by
      rw [act, ref b hb, map_sub, map_smul, ref a ha (R a), hself a ha]
      norm_num
    have e3 : (2 * β b (R a)) • σ (F16.rootRefl cs a) b = 0 := by
      rw [e2, e1] at hz
      have : -((2 * β b (R a)) • σ (F16.rootRefl cs a) b) = 0 := by rw [← hz]; abel
      exact neg_eq_zero.mp this
    rcases smul_eq_zero.mp e3 with h | h
    · rw [hEf, hcomm]
      linarith
    · exfalso
      have h1 : β (σ (F16.rootRefl cs a) b) (σ (F16.rootRefl cs a) b) = β b b := F16.Glue.geometricForm_geometricRepresentation cs _ b b
      rw [h, one b hb, map_zero] at h1
      norm_num at h1

end Cox

theorem theorem12 : UNIT_12 := by
  refine ⟨fun V _ _ _ k b hb x => CAP12.unitProof_CAP12A V k b hb x, fun V _ _ _ γ k b hγ hb => ?_, fun B W _ _ M _ _ cs γ hγ =>
    ⟨fun k t a h => CAP12CW.unitProof_CAP12CW B W M cs γ hγ k t a h, fun a ha b hb => two_roots hγ ha hb⟩⟩
  have h := CAP12.unitProof_CAP12B V γ k b hγ hb
  refine ⟨h.1.trans ?_, h.2, fun h0 => CAP12BO.unitProof_CAP12BO V γ k b hγ hb h0⟩
  constructor
  · intro H
    ext i j
    rw [← H i j]
    exact real_inner_comm _ _
  · intro H i j
    rw [← H]
    exact real_inner_comm _ _

end HXP7SEC1Aux

namespace HXP7SEC1Aux
open RSV2 CAP12BO P7SEC1
open scoped InnerProductSpace

section Det
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem cd_eq (c : V ≃ₗᵢ[ℝ] V) (P : Submodule ℝ V) (h : movSp c = P)
    (hP : ∀ x ∈ P, (1 - c.toLinearEquiv.toLinearMap) x ∈ P) :
    CAP13C.cd c = LinearMap.det ((1 - c.toLinearEquiv.toLinearMap).restrict hP) := by
  subst h
  rfl

variable {γ : V ≃ₗᵢ[ℝ] V} (hγ : ∀ v : V, γ v = v → v = 0)
include hγ

theorem det_law {U : Submodule ℝ V} {c : V ≃ₗᵢ[ℝ] V} (hc : IsCompression γ U c) {k : ℕ} {A : Fin k → V}
    (hA : LinearIndependent ℝ A) (hU : Submodule.span ℝ (Set.range A) = U) :
    CAP13C.cd c = (Matrix.of fun i j => ⟪A i, A j⟫_ℝ).det / (gramB γ A).det := by
  subst hU
  have hm := (comp_le hγ hc).2
  rw [cd_eq c _ hm fun x _ => (hc x).1]
  exact CAP13A.unitProof_CAP13A V γ k A hγ hA _ fun y w => (hc y).2 w w.2

theorem cd_pos {U : Submodule ℝ V} {c : V ≃ₗᵢ[ℝ] V} (hc : IsCompression γ U c) : CAP13C.cd c ≠ 0 := by
  have hm := (comp_le hγ hc).2
  rw [cd_eq c _ hm fun x _ => (hc x).1]
  intro h0
  have h1 : LinearMap.ker ((1 - c.toLinearEquiv.toLinearMap).restrict fun x (_ : x ∈ U) => (hc x).1) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h2 : (x : V) - c x = 0 := congrArg Subtype.val hx
    have h3 := (hc x).2 x x.2
    rw [h2] at h3
    unfold eulerForm at h3
    rw [map_zero, inner_zero_left] at h3
    exact Subtype.ext (inner_self_eq_zero.mp h3.symm)
  exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' h1

/-- the principal angles exist: the spectral theorem for the compression to `U` of the projection to `U'` -/
theorem angles_exist (U' U : Submodule ℝ V) : ∃ θ, PrincipalAngles U' U θ := by
  let T : U →ₗ[ℝ] U := U.orthogonalProjectionOnto.toLinearMap ∘ₗ U'.starProjection.toLinearMap ∘ₗ U.subtype
  have hTi (x y : U) : ⟪T x, y⟫_ℝ = ⟪U'.starProjection (x : V), U'.starProjection (y : V)⟫_ℝ := by
    have h1 : ⟪T x, y⟫_ℝ = ⟪U'.starProjection (x : V), (y : V)⟫_ℝ := by
      change ⟪U.orthogonalProjectionOnto (U'.starProjection (x : V)), y⟫_ℝ = _
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y _
    rw [h1, Submodule.inner_starProjection_left_eq_right]
    rw [← Submodule.inner_starProjection_left_eq_right, ← Submodule.inner_starProjection_left_eq_right]
    congr 1
    exact (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)).symm
  have hT : T.IsSymmetric := fun x y =>
    (hTi x y).trans ((real_inner_comm _ _).trans ((hTi y x).symm.trans (real_inner_comm _ _)))
  have hlam (i) : ⟪U'.starProjection (hT.eigenvectorBasis rfl i : V), U'.starProjection (hT.eigenvectorBasis rfl i : V)⟫_ℝ =
      hT.eigenvalues rfl i := by
    rw [← hTi, hT.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    simp
  have h01 (i) : 0 ≤ hT.eigenvalues rfl i ∧ hT.eigenvalues rfl i ≤ 1 := by
    rw [← hlam i, real_inner_self_eq_norm_sq]
    refine ⟨by positivity, ?_⟩
    have h1 := Submodule.norm_starProjection_apply_le U' (hT.eigenvectorBasis rfl i : V)
    have h2 : ‖(hT.eigenvectorBasis rfl i : V)‖ = 1 := (hT.eigenvectorBasis rfl).norm_eq_one i
    rw [h2] at h1
    exact pow_le_one₀ (norm_nonneg _) h1
  refine ⟨fun i => Real.arccos (Real.sqrt (hT.eigenvalues rfl i)), fun i => ⟨Real.arccos_nonneg _,
    Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)⟩, hT.eigenvectorBasis rfl, fun i j => ?_⟩
  split_ifs with h
  · subst h
    rw [hlam, Real.cos_arccos (by linarith [Real.sqrt_nonneg (hT.eigenvalues rfl i)]) (Real.sqrt_le_one.mpr (h01 i).2),
      Real.sq_sqrt (h01 i).1]
  · rw [← hTi, hT.apply_eigenvectorBasis, real_inner_smul_left, (hT.eigenvectorBasis rfl).orthonormal.2 h, mul_zero]

theorem angle_law {U' U : Submodule ℝ V} {cT c' c : V ≃ₗᵢ[ℝ] V} (hE : ∀ x ∈ U', ∀ y ∈ U, eulerForm γ x y = 0)
    (hT : IsCompression γ (U' ⊔ U) cT) (h' : IsCompression γ U' c') (h : IsCompression γ U c)
    {θ : Fin (Module.finrank ℝ U) → ℝ} (hθ : PrincipalAngles U' U θ) :
    CAP13C.cd cT = CAP13C.cd c' * CAP13C.cd c * ∏ i, Real.sin (θ i) ^ 2 := by
  obtain ⟨-, f, hf⟩ := hθ
  have hdis : U' ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx', hx⟩
    exact euler_self hγ (hE x hx' x hx)
  let e := stdOrthonormalBasis ℝ U'
  let p : ℕ := Module.finrank ℝ U'
  let q : ℕ := Module.finrank ℝ U
  let E1 : Fin p → V := fun i => (e i : V)
  let F1 : Fin q → V := fun i => (f i : V)
  have hE1 : Orthonormal ℝ E1 := e.orthonormal.comp_linearIsometry U'.subtypeₗᵢ
  have hF1 : Orthonormal ℝ F1 := f.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  have sE : Submodule.span ℝ (Set.range E1) = U' := by
    have h1 : Set.range E1 = U'.subtype '' Set.range e := by rw [← Set.range_comp]; rfl
    rw [h1, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis, e.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
  have sF : Submodule.span ℝ (Set.range F1) = U := by
    have h1 : Set.range F1 = U.subtype '' Set.range f := by rw [← Set.range_comp]; rfl
    rw [h1, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis, f.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
  let A : Fin (p + q) → V := Fin.append E1 F1
  have hAs : A ∘ finSumFinEquiv = Sum.elim E1 F1 := by
    funext x
    rcases x with i | i
    · simp [A]
    · simp [A]
  have sA : Submodule.span ℝ (Set.range A) = U' ⊔ U := by
    have h1 : Set.range A = Set.range E1 ∪ Set.range F1 := by
      rw [← Set.Sum.elim_range, ← hAs, Set.range_comp, finSumFinEquiv.surjective.range_eq, Set.image_univ]
    rw [h1, Submodule.span_union, sE, sF]
  have hAli : LinearIndependent ℝ A := by
    rw [← linearIndependent_equiv finSumFinEquiv, hAs]
    refine hE1.linearIndependent.sum_type hF1.linearIndependent ?_
    rw [sE, sF, disjoint_iff, hdis]
  have dE := det_law hγ h' hE1.linearIndependent sE
  have dF := det_law hγ h hF1.linearIndependent sF
  have dA := det_law hγ hT hAli sA
  have gone {k : ℕ} (G : Fin k → V) (hG : Orthonormal ℝ G) : (Matrix.of fun i j => ⟪G i, G j⟫_ℝ) = 1 := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_apply, orthonormal_iff_ite.mp hG i j]
  rw [gone E1 hE1, Matrix.det_one] at dE
  rw [gone F1 hF1, Matrix.det_one] at dF
  -- the Wall matrix is block triangular
  have b1 : (gramB γ A).det = (gramB γ E1).det * (gramB γ F1).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have h1 : (gramB γ A).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (gramB γ E1) (Matrix.of fun i j => ⟪E1 i, resolvent γ (F1 j)⟫_ℝ) 0 (gramB γ F1) := by
      ext x y
      have hx := congrFun hAs x
      have hy := congrFun hAs y
      simp only [Function.comp_apply] at hx hy
      rw [Matrix.submatrix_apply]
      unfold gramB
      rw [Matrix.of_apply, hx, hy]
      rcases x with i | i <;> rcases y with j | j
      · rfl
      · rfl
      · change ⟪F1 i, resolvent γ (E1 j)⟫_ℝ = 0
        rw [real_inner_comm]
        exact hE _ (e j).2 _ (f i).2
      · rfl
    rw [h1, Matrix.det_fromBlocks_zero₂₁]
  -- the Gram determinant is the product of the squares of the sines
  have b2 : (Matrix.of fun i j => ⟪A i, A j⟫_ℝ).det = ∏ i, Real.sin (θ i) ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have h1 : (Matrix.of fun i j => ⟪A i, A j⟫_ℝ).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks 1 (Matrix.of fun i j => ⟪E1 i, F1 j⟫_ℝ) (Matrix.of fun i j => ⟪F1 i, E1 j⟫_ℝ) 1 := by
      rw [← gone E1 hE1, ← gone F1 hF1]
      ext x y
      have hx := congrFun hAs x
      have hy := congrFun hAs y
      simp only [Function.comp_apply] at hx hy
      rw [Matrix.submatrix_apply, Matrix.of_apply, hx, hy]
      rcases x with i | i <;> rcases y with j | j <;> rfl
    rw [h1, Matrix.det_fromBlocks_one₁₁]
    have h2 : (1 - (Matrix.of fun i j => ⟪F1 i, E1 j⟫_ℝ) * (Matrix.of fun i j => ⟪E1 i, F1 j⟫_ℝ) : Matrix (Fin q) (Fin q) ℝ) =
        Matrix.diagonal fun i => Real.sin (θ i) ^ 2 := by
      ext i j
      have h3 : ((Matrix.of fun i j => ⟪F1 i, E1 j⟫_ℝ) * (Matrix.of fun i j => ⟪E1 i, F1 j⟫_ℝ) : Matrix (Fin q) (Fin q) ℝ) i j =
          ⟪U'.starProjection (F1 i), U'.starProjection (F1 j)⟫_ℝ := by
        rw [Matrix.mul_apply]
        have h4 := e.sum_inner_mul_inner (U'.orthogonalProjectionOnto (F1 i)) (U'.orthogonalProjectionOnto (F1 j))
        have h5 : ⟪U'.starProjection (F1 i), U'.starProjection (F1 j)⟫_ℝ =
            ⟪U'.orthogonalProjectionOnto (F1 i), U'.orthogonalProjectionOnto (F1 j)⟫_ℝ := rfl
        rw [h5, ← h4]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.of_apply]
        congr 1
        · exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (e k) (F1 i)).symm
        · exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (e k) (F1 j)).symm
      rw [Matrix.sub_apply, h3, hf i j, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs with h6
      · rw [Real.sin_sq]
      · rw [sub_zero]
    rw [h2, Matrix.det_diagonal]
  rw [dA, dE, dF, b1, b2]
  ring

end Det

theorem theorem13 : UNIT_13 := by
  refine ⟨fun V _ _ _ γ hγ => ⟨fun U c hc k A hA hU => det_law hγ hc hA hU, fun U' U cT c' c hE hT h' h => ?_⟩,
    fun V _ _ _ v α hα hle hlen => ?_⟩
  · have hdis : U' ⊓ U = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx', hx⟩
      exact euler_self hγ (hE x hx' x hx)
    have hb := CAP13B.unitProof_CAP13B V γ U' U hγ hdis hE
      ((1 - cT.toLinearEquiv.toLinearMap).restrict fun x _ => (hT x).1)
      ((1 - c'.toLinearEquiv.toLinearMap).restrict fun x _ => (h' x).1)
      ((1 - c.toLinearEquiv.toLinearMap).restrict fun x _ => (h x).1)
      (fun y w => (hT y).2 w w.2) (fun y w => (h' y).2 w w.2) (fun y w => (h y).2 w w.2)
    rw [← cd_eq cT _ (comp_le hγ hT).2, ← cd_eq c' _ (comp_le hγ h').2, ← cd_eq c _ (comp_le hγ h).2] at hb
    exact ⟨hdis, angles_exist hγ U' U, fun θ hθ => angle_law hγ hE hT h' h hθ, hb.2⟩
  · have h1 := hlen
    rw [len_eq, len_eq] at h1
    exact CAP13C.unitProof_CAP13C V v α hα h1

theorem theorem14 : UNIT_14 := by
  intro V _ _ _ γ hγ
  refine ⟨fun k b hb hE => ?_, fun n b hb hn hprod => ?_⟩
  · dsimp only
    have hA := CAP14A.unitProof_CAP14A V γ k b hγ hb hE
    have hO := CAP12BO.unitProof_CAP12BO V γ k b hγ hb hE
    set X := Submodule.span ℝ (Set.range fun i => LinearMap.adjoint (resolvent γ) (b i)) with hX
    set κ := γ * (prodR b)⁻¹ with hκ
    have hmem (x : V) : (∀ a ∈ Submodule.span ℝ (Set.range b), eulerForm γ x a = 0) ↔ x ∈ Xᗮ := hA.1 x
    have hfix : fixSp κ = X := by
      rw [hO.2.2.2, Submodule.map_span, ← Set.range_comp]
      rfl
    have hc : IsCompression γ Xᗮ κ := fun x =>
      ⟨(hmem _).mp (hA.2 x).1, fun w hw => (hA.2 x).2 w ((hmem w).mpr hw)⟩
    refine ⟨Submodule.ext fun x => hmem x, hc, hfix, CAP11E.unitProof_CAP11E V γ Xᗮ hγ κ.toLinearEquiv.toLinearMap hc,
      fun W hW hW' => CAP14P.unitProof_CAP14P V γ k b hγ hb hE W hW hW'⟩
  · have h := CAP14B.unitProof_CAP14B V γ n b hγ hb hn hprod
    refine ⟨h.1, fun i j => ?_, h.2⟩
    have h1 : ⟪RSV5.pref b (i : ℕ) (b i), LinearMap.adjoint (resolvent γ) (b j)⟫_ℝ = if i = j then ‖b i‖ ^ 2 / 2 else 0 := h.1 i j
    rw [real_inner_smul_left, h1]
    split_ifs with hij
    · have : ‖b i‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
      field_simp
    · rw [mul_zero]

end HXP7SEC1Aux

theorem P7SEC1.unitProof_11 : P7SEC1.UNIT_11 := HXP7SEC1Aux.theorem11

theorem P7SEC1.unitProof_12 : P7SEC1.UNIT_12 := HXP7SEC1Aux.theorem12

theorem P7SEC1.unitProof_13 : P7SEC1.UNIT_13 := HXP7SEC1Aux.theorem13

theorem P7SEC1.unitProof_14 : P7SEC1.UNIT_14 := HXP7SEC1Aux.theorem14
