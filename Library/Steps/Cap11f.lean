/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP11F

open RSV1
open scoped InnerProductSpace

/-- `Mov(u)`: the range of `u - 1`. -/
noncomputable def movO {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V :=
  LinearMap.range (u.toLinearEquiv.toLinearMap - 1)

/-- The length of the absolute order of `O(V)`: `ℓ(u) = rank(1 - u) = dim Mov(u)`. -/
noncomputable def lenO {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : V ≃ₗᵢ[ℝ] V) : ℕ :=
  Module.finrank ℝ (movO u)

/-- The absolute order of `O(V)`: `u ≤ v` iff `ℓ(u) + ℓ(u⁻¹ v) = ℓ(v)`. -/
def leO {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V ≃ₗᵢ[ℝ] V) : Prop :=
  lenO u + lenO (u⁻¹ * v) = lenO v

/-- Theorem 1.1 (b): `u ↦ Mov(u)` is an order isomorphism from `[1, γ]_O` onto the subspaces, with inverse `U ↦ γ_U`. -/
def UNIT_CAP11F : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V),
    (∀ v : V, γ v = v → v = 0) →
      (∀ u : V ≃ₗᵢ[ℝ] V, leO u γ → ∀ x : V, ∀ w ∈ movO u, eulerForm γ (x - u x) w = ⟪x, w⟫_ℝ) ∧
      (∀ U : Submodule ℝ V, ∃ u : V ≃ₗᵢ[ℝ] V, leO u γ ∧ movO u = U) ∧
      (∀ u v : V ≃ₗᵢ[ℝ] V, leO u γ → leO v γ → (leO u v ↔ movO u ≤ movO v))

end CAP11F

namespace HXCAP11FAux

open CAP11F RSV1
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem range_one_sub_eq_mov (u : V ≃ₗᵢ[ℝ] V) :
    LinearMap.range (1 - u.toLinearEquiv.toLinearMap) = movO u := by
  rw [movO, ← neg_sub u.toLinearEquiv.toLinearMap 1, LinearMap.range_neg]

theorem sub_mem_mov (u : V ≃ₗᵢ[ℝ] V) (x : V) : x - u x ∈ movO u := by
  rw [← range_one_sub_eq_mov]
  exact ⟨x, rfl⟩

theorem mov_le_sup_range_sub (u v : V ≃ₗᵢ[ℝ] V) :
    movO v ≤ movO u ⊔ LinearMap.range (u.toLinearEquiv.toLinearMap - v.toLinearEquiv.toLinearMap) := by
  rw [← range_one_sub_eq_mov v]
  rintro _ ⟨x, rfl⟩
  change x - v x ∈ _
  rw [show x - v x = (x - u x) + (u x - v x) by abel]
  exact Submodule.add_mem_sup (sub_mem_mov u x) ⟨x, rfl⟩

variable [FiniteDimensional ℝ V]

theorem finrank_range_sub_eq_len (u v : V ≃ₗᵢ[ℝ] V) :
    Module.finrank ℝ (LinearMap.range (u.toLinearEquiv.toLinearMap - v.toLinearEquiv.toLinearMap)) =
      lenO (u⁻¹ * v) := by
  let d : Module.End ℝ V := u.toLinearEquiv.toLinearMap - v.toLinearEquiv.toLinearMap
  let f : Module.End ℝ V := (u⁻¹ * v).toLinearEquiv.toLinearMap - 1
  have hker : LinearMap.ker d = LinearMap.ker f := by
    ext x
    simp only [LinearMap.mem_ker]
    change u x - v x = 0 ↔ u.symm (v x) - x = 0
    rw [sub_eq_zero, sub_eq_zero]
    constructor
    · intro h
      rw [← h, u.symm_apply_apply]
    · intro h
      have h' := congrArg (fun y : V => u y) h
      rw [u.apply_symm_apply] at h'
      exact h'.symm
  change Module.finrank ℝ (LinearMap.range d) = Module.finrank ℝ (LinearMap.range f)
  have hd := LinearMap.finrank_range_add_finrank_ker d
  have hf := LinearMap.finrank_range_add_finrank_ker f
  rw [hker] at hd
  omega

theorem moved_split_of_le {u v : V ≃ₗᵢ[ℝ] V} (h : leO u v) :
    movO v = movO u ⊔ LinearMap.range (u.toLinearEquiv.toLinearMap - v.toLinearEquiv.toLinearMap) ∧
    Disjoint (movO u) (LinearMap.range (u.toLinearEquiv.toLinearMap - v.toLinearEquiv.toLinearMap)) := by
  let D := LinearMap.range (u.toLinearEquiv.toLinearMap - v.toLinearEquiv.toLinearMap)
  have hsum : Module.finrank ℝ (movO u) + Module.finrank ℝ D = Module.finrank ℝ (movO v) :=
    calc
      _ = lenO u + lenO (u⁻¹ * v) :=
        congrArg (fun k => lenO u + k) (finrank_range_sub_eq_len u v)
      _ = _ := h
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (movO u) D
  have hle : movO v ≤ movO u ⊔ D := mov_le_sup_range_sub u v
  have hlow := Submodule.finrank_mono hle
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hzero : Module.finrank ℝ (movO u ⊓ D : Submodule ℝ V) = 0 := by omega
  have hinf : (⊥ : Submodule ℝ V) = movO u ⊓ D :=
    Submodule.eq_of_le_of_finrank_le bot_le (by rw [hzero]; exact Nat.zero_le _)
  exact ⟨heq, disjoint_iff_inf_le.mpr hinf.ge⟩

theorem compression_of_le (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    (u : V ≃ₗᵢ[ℝ] V) (hu : leO u γ) (x : V) (w : V) (hw : w ∈ movO u) :
    eulerForm γ (x - u x) w = ⟪x, w⟫_ℝ := by
  let z := resolvent γ (x - u x)
  have hz : z - γ z = x - u x := res_left γ hγ _
  -- The two ranges in the length decomposition intersect in zero.
  have hm : u z - γ z ∈ movO u := by
    rw [show u z - γ z = (z - γ z) - (z - u z) by abel, hz]
    exact (movO u).sub_mem (sub_mem_mov u x) (sub_mem_mov u z)
  have hzero : u z - γ z = 0 :=
    Submodule.disjoint_def.mp (moved_split_of_le hu).2 _ hm ⟨z, rfl⟩
  have hmove : z - u z = x - u x := by
    rw [sub_eq_zero.mp hzero]
    exact hz
  have hfix : u (z - x) = z - x := by
    calc
      u (z - x) = u z - u x := map_sub u _ _
      _ = (z - x) - ((z - u z) - (x - u x)) := by abel
      _ = z - x := by rw [hmove, sub_self, sub_zero]
  obtain ⟨y, rfl⟩ := hw
  change ⟪z, u y - y⟫_ℝ = ⟪x, u y - y⟫_ℝ
  have hortho : ⟪z - x, u y - y⟫_ℝ = 0 := by
    calc
      ⟪z - x, u y - y⟫_ℝ = ⟪u (z - x), u y⟫_ℝ - ⟪z - x, y⟫_ℝ := by
        rw [inner_sub_right, hfix]
      _ = 0 := by rw [u.inner_map_map, sub_self]
  exact sub_eq_zero.mp (by simpa only [inner_sub_left] using hortho)

theorem euler_diag_eq_zero (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    {d : V} (hd : eulerForm γ d d = 0) : d = 0 := by
  have h := res_key γ hγ d d
  change ⟪resolvent γ d, d⟫_ℝ = 0 at hd
  rw [real_inner_comm (resolvent γ d) d, hd, add_zero] at h
  exact inner_self_eq_zero.mp h.symm

theorem le_of_compressions (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    {u v : V ≃ₗᵢ[ℝ] V} (hsub : movO u ≤ movO v)
    (hu : ∀ x w : V, w ∈ movO u → eulerForm γ (x - u x) w = ⟪x, w⟫_ℝ)
    (hv : ∀ x w : V, w ∈ movO v → eulerForm γ (x - v x) w = ⟪x, w⟫_ℝ) :
    leO u v := by
  let D := LinearMap.range (u.toLinearEquiv.toLinearMap - v.toLinearEquiv.toLinearMap)
  have hdiff (x : V) : u x - v x = (x - v x) - (x - u x) := by abel
  have hD : D ≤ movO v := by
    rintro _ ⟨x, rfl⟩
    change u x - v x ∈ movO v
    rw [hdiff]
    exact (movO v).sub_mem (sub_mem_mov v x) (hsub (sub_mem_mov u x))
  have hsup : movO v = movO u ⊔ D :=
    le_antisymm (mov_le_sup_range_sub u v) (sup_le hsub hD)
  -- On the intersection, the compression equations force the Euler diagonal to vanish.
  have hdisj : Disjoint (movO u) D := Submodule.disjoint_def.mpr (by
    rintro _ hw ⟨x, rfl⟩
    change u x - v x ∈ movO u at hw
    change u x - v x = 0
    apply euler_diag_eq_zero γ hγ
    calc
      eulerForm γ (u x - v x) (u x - v x) =
          eulerForm γ ((x - v x) - (x - u x)) (u x - v x) :=
        congrArg (fun z => eulerForm γ z (u x - v x)) (hdiff x)
      _ =
          eulerForm γ (x - v x) (u x - v x) - eulerForm γ (x - u x) (u x - v x) := by
        simp only [eulerForm, map_sub, inner_sub_left]
      _ = 0 := by rw [hv x _ (hsub hw), hu x _ hw, sub_self])
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (movO u) D
  rw [← hsup, disjoint_iff.mp hdisj, finrank_bot, add_zero] at hdim
  unfold leO
  rw [← finrank_range_sub_eq_len u v]
  exact hdim.symm

theorem exists_order_compression (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    (U : Submodule ℝ V) : ∃ u : V ≃ₗᵢ[ℝ] V, leO u γ ∧ movO u = U := by
  let p : V →ₗ[ℝ] U := U.orthogonalProjectionOnto.toLinearMap
  let a : U →ₗ[ℝ] U := p.comp ((resolvent γ).comp U.subtype)
  have hp (z : V) (w : U) : ⟪p z, w⟫_ℝ = ⟪z, (w : V)⟫_ℝ :=
    U.inner_orthogonalProjectionOnto_eq_of_mem_right w z
  -- The projected resolvent is invertible by definiteness of the Euler diagonal.
  have ha : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    change (w : V) = 0
    apply euler_diag_eq_zero γ hγ
    change ⟪resolvent γ (w : V), (w : V)⟫_ℝ = 0
    rw [← hp (resolvent γ (w : V)) w]
    change ⟪a w, w⟫_ℝ = 0
    rw [hw, inner_zero_left]
  let e := LinearEquiv.ofInjectiveEndo a ha
  let d : V →ₗ[ℝ] U := e.symm.toLinearMap.comp p
  let c : V →ₗ[ℝ] V := 1 - U.subtype.comp d
  have hd (x : V) : a (d x) = p x := e.apply_symm_apply (p x)
  have hmove (x : V) : x - c x = (d x : V) := by
    change x - (x - (d x : V)) = (d x : V)
    exact sub_sub_cancel _ _
  have hpair (x : V) (w : U) : eulerForm γ (x - c x) (w : V) = ⟪x, (w : V)⟫_ℝ := by
    rw [hmove]
    change ⟪resolvent γ (d x : V), (w : V)⟫_ℝ = ⟪x, (w : V)⟫_ℝ
    rw [← hp (resolvent γ (d x : V)) w, ← hp x w]
    change ⟪a (d x), w⟫_ℝ = ⟪p x, w⟫_ℝ
    rw [hd]
  have hnorm (x : V) : ‖c x‖ = ‖x‖ := by
    have hright : ⟪x, (d x : V)⟫_ℝ = ‖(d x : V)‖ ^ 2 / 2 := by
      rw [← hpair x (d x), hmove]
      exact res_self γ hγ _
    have hleft : ⟪(d x : V), x⟫_ℝ = ‖(d x : V)‖ ^ 2 / 2 :=
      (real_inner_comm _ _).trans hright
    have hc : x - (d x : V) = c x := by rw [← hmove, sub_sub_cancel]
    have hsq : ‖c x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← hc, ← real_inner_self_eq_norm_sq (x - (d x : V))]
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hleft, hright]
      ring
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq
  let f : V →ₗᵢ[ℝ] V := ⟨c, hnorm⟩
  let u := LinearIsometryEquiv.ofSurjective f
    ((LinearMap.injective_iff_surjective (f := c)).mp f.injective)
  have hu (x : V) : u x = c x := rfl
  have hmov : movO u = U := by
    rw [← range_one_sub_eq_mov u]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change x - u x ∈ U
      rw [hu, hmove]
      exact (d x).property
    · intro w hw
      let y : U := ⟨w, hw⟩
      refine ⟨resolvent γ w, ?_⟩
      change resolvent γ w - u (resolvent γ w) = w
      rw [hu, hmove]
      exact congrArg (fun t : U => (t : V))
        (ha (show a (d (resolvent γ w)) = a y from hd _))
  have hγmov : movO γ = ⊤ := by
    apply top_unique
    intro x _
    rw [← res_left γ hγ x]
    exact sub_mem_mov γ _
  have hγcomp (x w : V) : eulerForm γ (x - γ x) w = ⟪x, w⟫_ℝ := by
    have hx := congrArg (fun g : Module.End ℝ V => g x)
      (Ring.inverse_mul_cancel _ (isUnit_one_sub γ hγ))
    have hres : resolvent γ (x - γ x) = x := by
      simpa [RSV1.resolvent] using hx
    rw [eulerForm, hres]
  refine ⟨u, le_of_compressions γ hγ (v := γ) (by rw [hγmov]; exact le_top) ?_ ?_, hmov⟩
  · intro x w hw
    rw [hmov] at hw
    rw [hu]
    exact hpair x ⟨w, hw⟩
  · exact fun x w _ => hγcomp x w

end HXCAP11FAux

theorem CAP11F.unitProof_CAP11F : CAP11F.UNIT_CAP11F := by
  intro V _ _ _ γ hγ
  refine ⟨fun u hu => HXCAP11FAux.compression_of_le γ hγ u hu,
    HXCAP11FAux.exists_order_compression γ hγ, ?_⟩
  intro u v hu hv
  constructor
  · intro huv
    rw [(HXCAP11FAux.moved_split_of_le huv).1]
    exact le_sup_left
  · intro hsub
    exact HXCAP11FAux.le_of_compressions γ hγ hsub
      (HXCAP11FAux.compression_of_le γ hγ u hu) (HXCAP11FAux.compression_of_le γ hγ v hv)
