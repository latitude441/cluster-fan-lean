/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base058.Basic
public import Library.Base058.BaseApi
public import Library.Base016.Main
public import Library.Base020.Main
public import Library.Base044.Main
public import Library.Base049.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F58

namespace SpanApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Nondegeneracy through the fundamental weights: -/
theorem eq_zero_of_form [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (y : B →₀ ℝ) (hy : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot k) y = 0) : y = 0 := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨i0⟩⟩
  · exact Finsupp.ext fun k => isEmptyElim k
  · have h' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) ((fun i => ω i + y) i) =
        if j = i then 1 else 0 := by
      intro i j
      simp only [map_add, hω, hy, add_zero]
    have hω20 : F20.IsFundamentalWeights M ω := hω
    have hω21 : F20.IsFundamentalWeights M (fun i => ω i + y) := h'
    have he := congrFun (F20.Glue.isFundamentalWeights_unique cs hω20 hω21) i0
    have h2 : ω i0 + y = ω i0 + 0 := by rw [add_zero]; exact he.symm
    exact add_left_cancel h2

/-- The inverse of the white `s_J0` is the product over the reversed list (`List.prod_inv_reverse`,
`CoxeterSystem.inv_simple`). -/
theorem prod_inv_eq (cs : CoxeterSystem M W) (L : List B) :
    ((L.map cs.simple).prod)⁻¹ = (L.reverse.map cs.simple).prod := by
  rw [List.prod_inv_reverse, List.map_map, ← List.map_reverse]
  congr 2
  funext k
  exact cs.inv_simple k

/-- `ω'_i = σ(z) x_{-α_i}` is `∓(1/2) ω_i` for the fundamental weights `ω` (black: white: for `s_J0⁻¹`). -/
theorem z_xv_eq [Fintype B] [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (J0 : Finset B) (b : Bool) (hJ0 : ∀ i ∈ J0, χ.colour i = b) (i : B) (hi : i ∈ J0) :
    F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
        (xv χ (-simpleRoot i)) = (if b then -(1 / 2 : ℝ) else 1 / 2) • ω i := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hx := F49.OptStab.xv_white cs χ ω hω i (hJ0 i hi)
    have hr := F49.OptStab.prod_list_omega cs χ ω hω false i (hJ0 i hi) J0.toList.reverse
      (List.nodup_reverse.mpr (Finset.nodup_toList J0))
      (fun k hk => hJ0 k (Finset.mem_toList.mp (List.mem_reverse.mp hk)))
    rw [ite_eq_left (List.mem_reverse.mpr (Finset.mem_toList.mpr hi)), ← prod_inv_eq] at hr
    rw [hx, ← hr, ← map_smul, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel,
      F16.Glue.geometricRepresentation_one_apply]
  · simp only [↓reduceIte]
    rw [F16.Glue.geometricRepresentation_one_apply, F49.OptStab.xv_black cs χ ω hω i (hJ0 i hi)]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- every x_i lies in V_J^perp and spans
with the others V_J^perp ... x_i = s_J0(omega_i) with omega_i spanning V_J^perp"; `(1 - c) ω_i = -α_i` (black), `(1 - c) s_J0 ω_i = -α_i` (white), i.e. `B(α_k, ω_i) = ∓ δ_ki / 2`:  No named hypothesis. -/
theorem span_perp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) :
    (∀ i ∈ J0,
      F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
          (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
            (xv χ (-simpleRoot i))) = xv χ (-simpleRoot i) ∧
        (∀ j ∉ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot j)
          (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
            (xv χ (-simpleRoot i))) = 0) ∧
        ∀ k ∈ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot k)
          (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
            (xv χ (-simpleRoot i))) = if k = i then (if b then -(1 / 2 : ℝ) else 1 / 2) else 0) ∧
      LinearIndependent ℝ (fun i : J0 =>
        F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
          (xv χ (-simpleRoot (i : B)))) ∧
      ∀ x : B →₀ ℝ, (∀ j ∉ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) ↔
        x ∈ Submodule.span ℝ (Set.range fun i : J0 =>
          F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
            (xv χ (-simpleRoot (i : B)))) := by
  classical
  obtain ⟨ω, hω0⟩ := F20.Glue.exists_isFundamentalWeights cs
  have hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω0
  have hc0 : (if b then -(1 / 2 : ℝ) else 1 / 2) ≠ 0 := by
    cases b <;> norm_num
  have hz := fun i (hi : i ∈ J0) => z_xv_eq cs χ ω hω J0 b hJ0 i hi
  have hpair : ∀ i k, F16.CoxeterMatrix.geometricForm M (simpleRoot k)
      ((if b then -(1 / 2 : ℝ) else 1 / 2) • ω i) = if k = i then (if b then -(1 / 2 : ℝ) else 1 / 2) else 0 := by
    intro i k
    rw [map_smul, smul_eq_mul, hω]
    by_cases hki : k = i
    · rw [ite_eq_left hki, ite_eq_left hki, mul_one]
    · rw [ite_eq_right hki, ite_eq_right hki, mul_zero]
  have hfun : (fun i : J0 =>
      F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
        (xv χ (-simpleRoot (i : B)))) = fun i : J0 => (if b then -(1 / 2 : ℝ) else 1 / 2) • ω (i : B) :=
    funext fun i => hz i i.2
  refine ⟨fun i hi => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hz i hi]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp := F49.OptStab.prod_list_omega cs χ ω hω false i (hJ0 i hi) J0.toList (Finset.nodup_toList J0)
        (fun k hk => hJ0 k (Finset.mem_toList.mp hk))
      rw [ite_eq_left (Finset.mem_toList.mpr hi)] at hp
      rw [map_smul, hp, F49.OptStab.xv_white cs χ ω hω i (hJ0 i hi)]
    · simp only [↓reduceIte, F16.Glue.geometricRepresentation_one_apply]
      rw [F49.OptStab.xv_black cs χ ω hω i (hJ0 i hi)]
  · intro j hj
    have hji : j ≠ i := by
      rintro rfl
      exact hj hi
    rw [hz i hi, hpair, ite_eq_right hji]
  · intro k hk
    rw [hz i hi, hpair]
  · rw [hfun, Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (F16.CoxeterMatrix.geometricForm M (simpleRoot (i : B))) hg
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h
    · rw [map_smul, smul_eq_mul, hpair, ite_eq_left rfl] at h
      exact (mul_eq_zero.mp h).resolve_right hc0
    · intro j _ hji
      have hne : (i : B) ≠ (j : B) := fun h => hji (Subtype.ext h).symm
      rw [map_smul, smul_eq_mul, hpair, ite_eq_right hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro x
    rw [hfun]
    constructor
    · intro hx
      set c : ℝ := if b then -(1 / 2 : ℝ) else 1 / 2 with hc
      have hy : x - ∑ i : J0, (F16.CoxeterMatrix.geometricForm M (simpleRoot (i : B)) x / c) • (c • ω (i : B)) = 0 := by
        refine eq_zero_of_form cs ω hω _ fun k => ?_
        rw [map_sub, map_sum]
        by_cases hk : k ∈ J0
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [map_smul, smul_eq_mul, hpair, ite_eq_left rfl]
            field_simp
            ring
          · intro j _ hjk
            have hne : k ≠ (j : B) := fun h => hjk (Subtype.ext h.symm)
            rw [map_smul, smul_eq_mul, hpair, ite_eq_right hne, mul_zero]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · rw [hx k hk, Finset.sum_eq_zero]
          · ring
          · intro j _
            have hne : k ≠ (j : B) := fun h => hk (h ▸ j.2)
            rw [map_smul, smul_eq_mul, hpair, ite_eq_right hne, mul_zero]
      rw [sub_eq_zero.mp hy]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hx j hj
      have hle : Submodule.span ℝ (Set.range fun i : J0 => (if b then -(1 / 2 : ℝ) else 1 / 2) • ω (i : B)) ≤
          LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j)) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hne : j ≠ (i : B) := fun h => hj (h ▸ i.2)
        rw [SetLike.mem_coe, LinearMap.mem_ker, hpair, ite_eq_right hne]
      exact LinearMap.mem_ker.mp (hle hx)

end Exports

end SpanApi

end F58
