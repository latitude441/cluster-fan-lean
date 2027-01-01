/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RSV5

open scoped InnerProductSpace

/-- The resolvent `B = (1 - γ)⁻¹` of a linear isometry `γ` of `V`, as `Ring.inverse` in `Module.End ℝ V`: the
two-sided inverse of `1 - γ` whenever `1 - γ` is invertible (in finite dimension: whenever `γ` has no eigenvalue 1). -/
noncomputable def resolvent {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (γ : V ≃ₗᵢ[ℝ] V) : Module.End ℝ V :=
  Ring.inverse (1 - γ.toLinearEquiv.toLinearMap)

/-- The Euler form `E(x, y) = (B x, y)`, `B = (1 - γ)⁻¹`. -/
noncomputable def eulerForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (γ : V ≃ₗᵢ[ℝ] V) (x y : V) : ℝ :=
  ⟪resolvent γ x, y⟫_ℝ

/-- The reflection `t_b` in the hyperplane orthogonal to `b` (Mathlib's reflection in `(ℝ ∙ b)ᗮ`). -/
noncomputable def tR {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : V) : V ≃ₗᵢ[ℝ] V :=
  (ℝ ∙ b)ᗮ.reflection

/-- The fixed space `Fix(w) = ker(w - 1)`. -/
def fixSp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V :=
  LinearMap.ker (w.toLinearEquiv.toLinearMap - 1)

/-- The moved space `Mov(w) = range(w - 1)`. -/
def movSp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V :=
  LinearMap.range (w.toLinearEquiv.toLinearMap - 1)

/-- The product `u = t_{b_1} t_{b_2} ⋯ t_{b_k}` of the reflections of a sequence, in sequence order. -/
noncomputable def prodR {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (b : Fin k → V) : V ≃ₗᵢ[ℝ] V :=
  (List.ofFn fun i => tR (b i)).prod

/-- The prefix product `p_m = t_{b_1} ⋯ t_{b_m}` (the first `m` reflections; `p_0 = 1`). -/
noncomputable def pref {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (b : Fin n → V) (m : ℕ) : V ≃ₗᵢ[ℝ] V :=
  ((List.ofFn fun i => tR (b i)).take m).prod

/-- `u(C) = γ`; `t'_i = p_i p_(i-1)⁻¹`; (a) the pairing; (b) `γ u(D)⁻¹ = ∏_{i ∉ D, decreasing} t'_i`. -/
def UNIT_RSV5 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (n : ℕ) (b : Fin n → V),
    (∀ v : V, γ v = v → v = 0) → (∀ i, b i ≠ 0) → (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
    Module.finrank ℝ V = n →
      prodR b = γ ∧
      (∀ i : Fin n, tR (pref b (i : ℕ) (b i)) = pref b ((i : ℕ) + 1) * (pref b (i : ℕ))⁻¹) ∧
      (∀ i j : Fin n, ⟪pref b (i : ℕ) (b i), LinearMap.adjoint (resolvent γ) (b j)⟫_ℝ =
        if i = j then ‖b i‖ ^ 2 / 2 else 0) ∧
      (∀ D : Finset (Fin n),
        γ * (List.ofFn fun i => if i ∈ D then tR (b i) else 1).prod⁻¹ =
          (List.ofFn fun i => if i ∈ D then 1 else tR (pref b (i : ℕ) (b i))).reverse.prod)

section Proofs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem isUnit_one_sub (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) :
    IsUnit (1 - γ.toLinearEquiv.toLinearMap) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  apply h1 m
  have h : m - γ m = 0 := by simpa using hm
  exact (sub_eq_zero.mp h).symm

theorem res_left (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (x : V) :
    resolvent γ x - γ (resolvent γ x) = x := by
  have h := congrArg (fun f : Module.End ℝ V => f x)
    (Ring.mul_inverse_cancel _ (isUnit_one_sub γ h1))
  simpa [resolvent] using h

theorem res_key (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (x y : V) :
    ⟪resolvent γ x, y⟫_ℝ + ⟪x, resolvent γ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hx := res_left γ h1 x
  have hy := res_left γ h1 y
  set p := resolvent γ x
  set q := resolvent γ y
  calc ⟪p, y⟫_ℝ + ⟪x, q⟫_ℝ = ⟪p, q - γ q⟫_ℝ + ⟪p - γ p, q⟫_ℝ := by rw [hx, hy]
    _ = ⟪p - γ p, q - γ q⟫_ℝ := by
        simp only [inner_sub_left, inner_sub_right, LinearIsometryEquiv.inner_map_map]; ring
    _ = ⟪x, y⟫_ℝ := by rw [hx, hy]

theorem res_self (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (x : V) :
    ⟪resolvent γ x, x⟫_ℝ = ‖x‖ ^ 2 / 2 := by
  have h := res_key γ h1 x x
  have h2 : ⟪x, resolvent γ x⟫_ℝ = ⟪resolvent γ x, x⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  linarith

theorem res_add_adjoint (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) :
    resolvent γ + LinearMap.adjoint (resolvent γ) = 1 := by
  apply LinearMap.ext; intro x
  apply ext_inner_right ℝ; intro y
  rw [LinearMap.add_apply, inner_add_left, LinearMap.adjoint_inner_left]
  exact res_key γ h1 x y

end Proofs

section ProofsB

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem tR_apply (b x : V) : tR b x = x - (2 * ⟪b, x⟫_ℝ / ‖b‖ ^ 2) • b := by
  simp only [tR]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    Submodule.starProjection_singleton]
  try simp only [RCLike.ofReal_real_eq_id, id]
  module

theorem tR_fix {b x : V} (h : ⟪b, x⟫_ℝ = 0) : tR b x = x := by
  rw [tR_apply, h]; simp

theorem tR_sub_mem (b x : V) : tR b x - x ∈ ℝ ∙ b := by
  rw [tR_apply, Submodule.mem_span_singleton]
  exact ⟨-(2 * ⟪b, x⟫_ℝ / ‖b‖ ^ 2), by module⟩

theorem tR_inv (b : V) : (tR b)⁻¹ = tR b := by
  simp only [tR]; exact Submodule.reflection_inv

theorem mem_fixSp (w : V ≃ₗᵢ[ℝ] V) (x : V) : x ∈ fixSp w ↔ w x = x := by
  simp [fixSp, sub_eq_zero]

theorem inv_apply_eq {w : V ≃ₗᵢ[ℝ] V} {x y : V} (h : w⁻¹ x = y) : x = w y := by
  rw [← h, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]

theorem prodR_succ {k : ℕ} (b : Fin (k + 1) → V) :
    prodR b = tR (b 0) * prodR (fun i : Fin k => b i.succ) := by
  simp only [prodR, List.ofFn_succ, List.prod_cons]

theorem prodR_fix : ∀ (k : ℕ) (b : Fin k → V) (x : V), (∀ i, ⟪b i, x⟫_ℝ = 0) → prodR b x = x := by
  intro k
  induction k with
  | zero => intro b x _; simp [prodR]
  | succ k ih =>
    intro b x h
    rw [prodR_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      ih (fun i : Fin k => b i.succ) x (fun i => h i.succ), tR_fix (h 0)]

theorem prodR_sub_mem : ∀ (k : ℕ) (b : Fin k → V) (x : V),
    prodR b x - x ∈ Submodule.span ℝ (Set.range b) := by
  intro k
  induction k with
  | zero => intro b x; simp [prodR]
  | succ k ih =>
    intro b x
    rw [prodR_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have e : tR (b 0) (prodR (fun i : Fin k => b i.succ) x) - x =
        (tR (b 0) (prodR (fun i : Fin k => b i.succ) x) - prodR (fun i : Fin k => b i.succ) x) +
        (prodR (fun i : Fin k => b i.succ) x - x) := by abel
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.span_mono (by rintro _ rfl; exact ⟨0, rfl⟩) (tR_sub_mem _ _)
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩) (ih _ x)

theorem res_gamma (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (x : V) :
    γ (resolvent γ x) = resolvent γ x - x := by
  rw [← sub_sub_cancel (resolvent γ x) (γ (resolvent γ x)), res_left γ h1 x]

theorem adj_apply (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (x : V) :
    LinearMap.adjoint (resolvent γ) x = x - resolvent γ x := by
  have h := congrArg (fun f : Module.End ℝ V => f x) (res_add_adjoint γ h1)
  simp only [LinearMap.add_apply] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

theorem ker_res (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) :
    LinearMap.ker (resolvent γ) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have h := res_left γ h1 x
  rw [hx, map_zero, sub_zero] at h
  exact h.symm

theorem ker_adj (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) :
    LinearMap.ker (LinearMap.adjoint (resolvent γ)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  rw [adj_apply γ h1, sub_eq_zero] at hx
  have h := res_left γ h1 x
  rw [← hx, sub_eq_self] at h
  have h2 : γ x = γ 0 := by rw [h, map_zero]
  exact γ.injective h2

theorem finrank_add_le_of_inf_eq_bot (P Q : Submodule ℝ V) (h : P ⊓ Q = ⊥) :
    Module.finrank ℝ P + Module.finrank ℝ Q ≤ Module.finrank ℝ V := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [h, finrank_bot, add_zero] at e
  rw [← e]
  exact Submodule.finrank_le _

theorem finrank_map_span {k : ℕ} (b : Fin k → V) (hb : LinearIndependent ℝ b)
    (L : V →ₗ[ℝ] V) (hL : LinearMap.ker L = ⊥) :
    Module.finrank ℝ ((Submodule.span ℝ (Set.range b)).map L) = k := by
  rw [Submodule.map_span, ← Set.range_comp, finrank_span_eq_card (hb.map' L hL), Fintype.card_fin]

theorem s2a (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) :
    ∀ (k : ℕ) (b : Fin k → V), (∀ i, b i ≠ 0) → (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
      ∀ i, prodR b (resolvent γ (b i)) = resolvent γ (b i) - b i := by
  intro k
  induction k with
  | zero => intro b _ _ i; exact i.elim0
  | succ k ih =>
    intro b hb hE i
    rw [prodR_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have hE' : ∀ i j : Fin k, i < j → eulerForm γ (b i.succ) (b j.succ) = 0 :=
      fun i j hij => hE _ _ (Fin.succ_lt_succ_iff.mpr hij)
    refine Fin.cases ?_ (fun i => ?_) i
    · have hfix : prodR (fun j : Fin k => b j.succ) (resolvent γ (b 0)) = resolvent γ (b 0) := by
        apply prodR_fix
        intro j
        rw [real_inner_comm]
        exact hE 0 j.succ (Fin.succ_pos j)
      rw [hfix, tR_apply, real_inner_comm, res_self γ h1]
      have hn : ‖b 0‖ ^ 2 ≠ 0 := by
        have := norm_pos_iff.mpr (hb 0); positivity
      have hn0 : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hb 0)
      have hc : 2 * (‖b 0‖ ^ 2 / 2) / ‖b 0‖ ^ 2 = 1 := by field_simp
      rw [hc, one_smul]
    · have hi : prodR (fun j : Fin k => b j.succ) (resolvent γ (b i.succ)) =
          resolvent γ (b i.succ) - b i.succ := ih (fun j => b j.succ) (fun j => hb _) hE' i
      rw [hi]
      apply tR_fix
      have hk := res_key γ h1 (b i.succ) (b 0)
      have h0 : eulerForm γ (b 0) (b i.succ) = 0 := hE 0 i.succ (Fin.succ_pos i)
      simp only [eulerForm] at h0
      have c1 : ⟪b 0, resolvent γ (b i.succ)⟫_ℝ = ⟪resolvent γ (b i.succ), b 0⟫_ℝ := real_inner_comm _ _
      have c2 : ⟪b i.succ, resolvent γ (b 0)⟫_ℝ = ⟪resolvent γ (b 0), b i.succ⟫_ℝ := real_inner_comm _ _
      have c3 : ⟪b 0, b i.succ⟫_ℝ = ⟪b i.succ, b 0⟫_ℝ := real_inner_comm _ _
      rw [inner_sub_right]
      linarith

theorem s2b (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) :
    ∀ (k : ℕ) (b : Fin k → V), (∀ i, b i ≠ 0) → (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
      LinearIndependent ℝ b := by
  intro k
  induction k with
  | zero => intro b _ _; exact linearIndependent_empty_type
  | succ k ih =>
    intro b hb hE
    rw [← Fin.cons_self_tail b, linearIndependent_finCons]
    refine ⟨ih _ (fun j => hb _) (fun i j hij => hE _ _ (Fin.succ_lt_succ_iff.mpr hij)), ?_⟩
    intro hmem
    have hle : Submodule.span ℝ (Set.range (Fin.tail b)) ≤ (ℝ ∙ resolvent γ (b 0))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hE 0 j.succ (Fin.succ_pos j)
    have h0 := hle hmem
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, res_self γ h1] at h0
    have hp : 0 < ‖b 0‖ := norm_pos_iff.mpr (hb 0)
    have hq : 0 < ‖b 0‖ ^ 2 / 2 := by positivity
    linarith

theorem s2 (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (k : ℕ) (b : Fin k → V)
    (hb : ∀ i, b i ≠ 0) (hE : ∀ i j, i < j → eulerForm γ (b i) (b j) = 0) :
    (∀ i, prodR b (resolvent γ (b i)) = γ (resolvent γ (b i)) ∧
          γ (resolvent γ (b i)) = resolvent γ (b i) - b i) ∧
    LinearIndependent ℝ b ∧
    Module.finrank ℝ (fixSp (prodR b)) + k = Module.finrank ℝ V ∧
    Module.finrank ℝ (fixSp ((prodR b)⁻¹ * γ)) = k ∧
    movSp (prodR b) = Submodule.span ℝ (Set.range b) ∧
    fixSp ((prodR b)⁻¹ * γ) = (Submodule.span ℝ (Set.range b)).map (resolvent γ) ∧
    fixSp (γ * (prodR b)⁻¹) = (Submodule.span ℝ (Set.range b)).map (LinearMap.adjoint (resolvent γ)) ∧
    fixSp (prodR b) = (Submodule.span ℝ (Set.range b))ᗮ := by
  have ha := s2a γ h1 k b hb hE
  have hli := s2b γ h1 k b hb hE
  have hFu : (Submodule.span ℝ (Set.range b))ᗮ ≤ fixSp (prodR b) := by
    intro x hx
    rw [mem_fixSp]
    exact prodR_fix k b x (fun i =>
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (f := b) i) : b i ∈ Submodule.span ℝ (Set.range b)) hx)
  have hfixB : ∀ i, (prodR b)⁻¹ (γ (resolvent γ (b i))) = resolvent γ (b i) := by
    intro i
    rw [res_gamma γ h1, ← ha i, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
  have hFg : (Submodule.span ℝ (Set.range b)).map (resolvent γ) ≤ fixSp ((prodR b)⁻¹ * γ) := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mem_fixSp]
    exact hfixB i
  have hdisj1 : fixSp (prodR b) ⊓ fixSp ((prodR b)⁻¹ * γ) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_fixSp, mem_fixSp] at hx
    rw [Submodule.mem_bot]
    apply h1 x
    have h2 : (prodR b)⁻¹ (γ x) = x := hx.2
    rw [inv_apply_eq h2, hx.1]
  have dS : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have dSo := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range b))
  have dB := finrank_map_span b hli _ (ker_res γ h1)
  have le1 := Submodule.finrank_mono hFu
  have le2 := Submodule.finrank_mono hFg
  have le3 := finrank_add_le_of_inf_eq_bot _ _ hdisj1
  have e1 : Module.finrank ℝ (fixSp (prodR b)) + k = Module.finrank ℝ V := by omega
  have e2 : Module.finrank ℝ (fixSp ((prodR b)⁻¹ * γ)) = k := by omega
  have E2 := Submodule.eq_of_le_of_finrank_le hFg (by omega)
  have E0 := Submodule.eq_of_le_of_finrank_le hFu (by omega)
  have hMle : movSp (prodR b) ≤ Submodule.span ℝ (Set.range b) := by
    rintro _ ⟨x, rfl⟩
    exact prodR_sub_mem k b x
  have dM := LinearMap.finrank_range_add_finrank_ker
    ((prodR b).toLinearEquiv.toLinearMap - 1)
  have dM' : Module.finrank ℝ (movSp (prodR b)) + Module.finrank ℝ (fixSp (prodR b)) =
      Module.finrank ℝ V := dM
  have EM := Submodule.eq_of_le_of_finrank_le hMle (by omega)
  have hFg2 : (Submodule.span ℝ (Set.range b)).map (LinearMap.adjoint (resolvent γ)) ≤
      fixSp (γ * (prodR b)⁻¹) := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mem_fixSp]
    have hBs : LinearMap.adjoint (resolvent γ) (b i) = -(γ (resolvent γ (b i))) := by
      rw [adj_apply γ h1, res_gamma γ h1]; abel
    rw [hBs, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_neg, map_neg, hfixB i]
  have hdisj2 : fixSp (γ * (prodR b)⁻¹) ⊓ fixSp (prodR b) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_fixSp, mem_fixSp] at hx
    rw [Submodule.mem_bot]
    apply h1 x
    have h2 : (prodR b)⁻¹ x = x := by
      rw [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_eq, hx.2]
    have h3 : γ ((prodR b)⁻¹ x) = x := hx.1
    rw [h2] at h3
    exact h3
  have dBs := finrank_map_span b hli _ (ker_adj γ h1)
  have le4 := Submodule.finrank_mono hFg2
  have le5 := finrank_add_le_of_inf_eq_bot _ _ hdisj2
  have E3 := Submodule.eq_of_le_of_finrank_le hFg2 (by omega)
  refine ⟨fun i => ⟨by rw [ha i, res_gamma γ h1], res_gamma γ h1 _⟩, hli, e1, e2, EM,
    E2.symm, E3.symm, E0.symm⟩

end ProofsB

section ProofsD

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem tR_res_self (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (c : V) (hc : c ≠ 0) :
    tR c (resolvent γ c) = resolvent γ c - c := by
  rw [tR_apply, real_inner_comm, res_self γ h1]
  have hn0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hk : 2 * (‖c‖ ^ 2 / 2) / ‖c‖ ^ 2 = 1 := by field_simp
  rw [hk, one_smul]

theorem inner_res (γ : V ≃ₗᵢ[ℝ] V) (a c : V) (h : eulerForm γ c a = 0) :
    ⟪a, resolvent γ c⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact h

theorem inner_res_sub (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (a c : V)
    (h : eulerForm γ a c = 0) : ⟪a, resolvent γ c - c⟫_ℝ = 0 := by
  have hk := res_key γ h1 c a
  simp only [eulerForm] at h
  have c1 : ⟪a, resolvent γ c⟫_ℝ = ⟪resolvent γ c, a⟫_ℝ := real_inner_comm _ _
  have c2 : ⟪c, resolvent γ a⟫_ℝ = ⟪resolvent γ a, c⟫_ℝ := real_inner_comm _ _
  have c3 : ⟪a, c⟫_ℝ = ⟪c, a⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_right]
  linarith

theorem tR_conj (p : V ≃ₗᵢ[ℝ] V) (v : V) : tR (p v) = p * tR v * p⁻¹ := by
  ext x
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [tR_apply, tR_apply, map_sub, map_smul, LinearIsometryEquiv.norm_map]
  have e1 : p (p⁻¹ x) = x := by
    rw [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
  have e2 : ⟪v, p⁻¹ x⟫_ℝ = ⟪p v, x⟫_ℝ := by
    rw [← LinearIsometryEquiv.inner_map_map p v, e1]
  rw [e1, e2]

theorem pref_succ {n : ℕ} (b : Fin n → V) (m : ℕ) (h : m < n) :
    pref b (m + 1) = pref b m * tR (b ⟨m, h⟩) := by
  simp only [pref]
  rw [List.prod_take_succ _ _ (by simpa using h)]
  simp

theorem pref_n {n : ℕ} (b : Fin n → V) : pref b n = prodR b := by
  simp only [pref, prodR]
  rw [List.take_of_length_le (by simp)]

theorem take_succ_reverse_prod {M : Type*} [Monoid M] (L : List M) (m : ℕ) (h : m < L.length) :
    (L.take (m + 1)).reverse.prod = L[m] * (L.take m).reverse.prod := by
  rw [List.take_succ_eq_append_getElem h, List.reverse_append, List.prod_append]
  simp

end ProofsD

theorem unitProof_RSV5 : UNIT_RSV5 := by
  intro V _ _ _ γ n b h1 hb hE hn
  obtain ⟨-, -, -, e2, -, -, -, -⟩ := s2 γ h1 n b hb hE
  -- u(C) = γ
  have htop : fixSp ((prodR b)⁻¹ * γ) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [e2, hn])
  have hγ : prodR b = γ := by
    ext x
    have hx : x ∈ fixSp ((prodR b)⁻¹ * γ) := by rw [htop]; exact Submodule.mem_top
    rw [mem_fixSp] at hx
    exact (inv_apply_eq hx).symm
  -- the prefix products on y_j - b_j and on y_j
  have hP1 : ∀ j : Fin n, ∀ m : ℕ, m ≤ (j : ℕ) →
      pref b m (resolvent γ (b j) - b j) = resolvent γ (b j) - b j := by
    intro j m
    induction m with
    | zero => intro _; simp [pref]
    | succ m ih =>
      intro hm
      have hj := j.isLt
      have hmn : m < n := by omega
      rw [pref_succ b m hmn, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        tR_fix (inner_res_sub γ h1 _ _ (hE ⟨m, hmn⟩ j
          (Fin.lt_iff_val_lt_val.mpr (show m < (j : ℕ) by omega)))), ih (by omega)]
  have hP2 : ∀ j : Fin n, ∀ m : ℕ, (j : ℕ) < m → m ≤ n →
      pref b m (resolvent γ (b j)) = resolvent γ (b j) - b j := by
    intro j m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hjm hmn
      have hm : m < n := by omega
      rw [pref_succ b m hm, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rcases Nat.lt_or_ge (j : ℕ) m with hlt | hge
      · rw [tR_fix (inner_res γ _ _ (hE j ⟨m, hm⟩ (Fin.lt_iff_val_lt_val.mpr hlt))),
          ih hlt (by omega)]
      · have hjm' : (j : ℕ) = m := by omega
        rw [show (⟨m, hm⟩ : Fin n) = j from Fin.ext hjm'.symm, tR_res_self γ h1 (b j) (hb j),
          hP1 j m (by omega)]
  -- the conjugated reflections
  have hT : ∀ i : Fin n, tR (pref b (i : ℕ) (b i)) = pref b ((i : ℕ) + 1) * (pref b (i : ℕ))⁻¹ := by
    intro i
    rw [tR_conj, show pref b ((i : ℕ) + 1) = pref b (i : ℕ) * tR (b i) from pref_succ b i i.isLt]
  -- (a) the pairing
  have hA : ∀ i j : Fin n, ⟪pref b (i : ℕ) (b i), LinearMap.adjoint (resolvent γ) (b j)⟫_ℝ =
      if i = j then ‖b i‖ ^ 2 / 2 else 0 := by
    intro i j
    have hadj : LinearMap.adjoint (resolvent γ) (b j) = -(resolvent γ (b j) - b j) := by
      rw [adj_apply γ h1]; abel
    rw [hadj]
    have hi := i.isLt
    rcases Nat.lt_or_ge (j : ℕ) (i : ℕ) with hji | hij
    · have hp : -(resolvent γ (b j) - b j) = pref b (i : ℕ) (-(resolvent γ (b j))) := by
        rw [map_neg, hP2 j i hji (by omega)]
      rw [hp, LinearIsometryEquiv.inner_map_map, inner_neg_right,
        if_neg (ne_of_gt (Fin.lt_iff_val_lt_val.mpr hji))]
      have h0 : eulerForm γ (b j) (b i) = 0 := hE j i (Fin.lt_iff_val_lt_val.mpr hji)
      simp only [eulerForm] at h0
      have c1 : ⟪b i, resolvent γ (b j)⟫_ℝ = ⟪resolvent γ (b j), b i⟫_ℝ := real_inner_comm _ _
      linarith
    · have hp : -(resolvent γ (b j) - b j) = pref b (i : ℕ) (-(resolvent γ (b j) - b j)) := by
        rw [map_neg, hP1 j i hij]
      rw [hp, LinearIsometryEquiv.inner_map_map, inner_neg_right, inner_sub_right]
      rcases eq_or_lt_of_le hij with heq | hlt
      · have hij' : i = j := Fin.ext heq
        subst hij'
        rw [if_pos rfl]
        have h3 := res_self γ h1 (b i)
        have c1 : ⟪b i, resolvent γ (b i)⟫_ℝ = ⟪resolvent γ (b i), b i⟫_ℝ := real_inner_comm _ _
        have c2 := real_inner_self_eq_norm_sq (b i)
        linarith
      · rw [if_neg (ne_of_lt (Fin.lt_iff_val_lt_val.mpr hlt))]
        have hk := res_key γ h1 (b j) (b i)
        have h0 : eulerForm γ (b i) (b j) = 0 := hE i j (Fin.lt_iff_val_lt_val.mpr hlt)
        simp only [eulerForm] at h0
        have c1 : ⟪b i, resolvent γ (b j)⟫_ℝ = ⟪resolvent γ (b j), b i⟫_ℝ := real_inner_comm _ _
        have c2 : ⟪b j, resolvent γ (b i)⟫_ℝ = ⟪resolvent γ (b i), b j⟫_ℝ := real_inner_comm _ _
        have c3 : ⟪b i, b j⟫_ℝ = ⟪b j, b i⟫_ℝ := real_inner_comm _ _
        linarith
  -- (b) the Kreweras product, by induction on the prefix length
  have hB : ∀ D : Finset (Fin n),
      γ * (List.ofFn fun i => if i ∈ D then tR (b i) else 1).prod⁻¹ =
        (List.ofFn fun i => if i ∈ D then 1 else tR (pref b (i : ℕ) (b i))).reverse.prod := by
    intro D
    have gen : ∀ m : ℕ, m ≤ n →
        pref b m * ((List.ofFn fun i => if i ∈ D then tR (b i) else 1).take m).prod⁻¹ =
          ((List.ofFn fun i => if i ∈ D then 1 else tR (pref b (i : ℕ) (b i))).take m).reverse.prod := by
      intro m
      induction m with
      | zero => intro _; simp [pref]
      | succ m ih =>
        intro hmn
        have hm : m < n := by omega
        rw [pref_succ b m hm, List.prod_take_succ _ _ (by simpa using hm),
          take_succ_reverse_prod _ m (by simpa using hm), ← ih (by omega)]
        simp only [List.getElem_ofFn]
        by_cases hD : (⟨m, hm⟩ : Fin n) ∈ D
        · simp only [hD, if_true]
          group
        · simp only [hD, if_false]
          rw [tR_conj]
          group
    have h := gen n le_rfl
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp), pref_n, hγ] at h
    exact h
  exact ⟨hγ, hT, hA, hB⟩

end RSV5
