/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base073.Defs
public import Library.Base073.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F73.Witness

open F1 F16

/-- `m₀₁ = 3` on `A₂`. -/
theorem wA2_01 : (CoxeterMatrix.A 2) 0 1 = 3 := by decide

/-- `m₁₀ = 3` on `A₂`. -/
theorem wA2_10 : (CoxeterMatrix.A 2) 1 0 = 3 := by decide

/-- `B(α₁, α₀) = -1/2` on `A₂`. -/
theorem wformA2_10 :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 2) (simpleRoot 1) (simpleRoot 0) = -1 / 2 :=
  RootApi.form_simpleRoot_of_eq_three 1 0 wA2_10

/-- `B(α₀, α₁) = -1/2` on `A₂`. -/
theorem wformA2_01 :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 2) (simpleRoot 0) (simpleRoot 1) = -1 / 2 :=
  RootApi.form_simpleRoot_of_eq_three 0 1 wA2_01

/-- `B(α₀, v) = v₀ - v₁ / 2` on `A₂`. -/
theorem wformA2_0 (v : Fin 2 →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 2) (simpleRoot 0) v = v 0 - v 1 / 2 := by
  rw [RootApi.form_simpleRoot_eq_sum, Fin.sum_univ_two, F16.Glue.geometricForm_simpleRoot_self, wformA2_01]
  ring

/-- `B(α₁, v) = v₁ - v₀ / 2` on `A₂`. -/
theorem wformA2_1 (v : Fin 2 →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 2) (simpleRoot 1) v = v 1 - v 0 / 2 := by
  rw [RootApi.form_simpleRoot_eq_sum, Fin.sum_univ_two, F16.Glue.geometricForm_simpleRoot_self, wformA2_10]
  ring

/-- `σ(s₀) α₁ = α₀ + α₁` on `A₂`. -/
theorem wsA2_0_alpha1 :
    F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) (simpleRoot 1) = simpleRoot 0 + simpleRoot 1 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, wformA2_01,
    show (2 : ℝ) * (-1 / 2) = -1 by norm_num, neg_one_smul, sub_neg_eq_add, add_comm]

theorem wfin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

/-- A simple root of `A₂` is a canonical simple root of `W` (coordinates: a decomposition `α_i = x c + y d` into positive
roots forces `c`, `d` to be supported on `{i}`, hence `c = d = α_i`). -/
theorem wsimple_mem_canonSimple_A2 (i : Fin 2) :
    simpleRoot i ∈ canonSimple (CoxeterMatrix.A 2).toCoxeterSystem ⊤ := by
  have hroot : simpleRoot i ∈ roots (CoxeterMatrix.A 2).toCoxeterSystem :=
    F16.Glue.simpleRoot_mem_roots _ i
  refine ⟨⟨hroot, Subgroup.mem_top _⟩, ⟨hroot, fun j => ?_⟩, ?_⟩
  · rw [simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rintro ⟨c, d, _, _, hc, hd, hci, _, x, y, hx, hy, hxy⟩
    apply hci
    refine RootApi.eq_simpleRoot_of_support _ hc i fun j hj => ?_
    have h0 := congrArg (fun f : Fin 2 →₀ ℝ => f j) hxy
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, simpleRoot,
      Finsupp.single_apply, if_neg (Ne.symm hj)] at h0
    have hc0 := hc.2 j
    have hd0 := hd.2 j
    have h1 : 0 ≤ x * c j := mul_nonneg hx.le hc0
    have h2 : 0 ≤ y * d j := mul_nonneg hy.le hd0
    have h3 : x * c j = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hx.ne'
    · exact h

/-- Every off-diagonal entry of `I 0` (`A₁ × A₁`) is `2`. -/
theorem wI0_off (j k : Fin 2) (h : j ≠ k) : (CoxeterMatrix.I 0) j k = 2 := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl h
  · decide
  · decide
  · exact absurd rfl h

/-- The form on simple roots of `I 0`: `B(α_j, α_k) = 1` if `j = k`, else `0`. -/
theorem wformI0 (j k : Fin 2) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 0) (simpleRoot j) (simpleRoot k) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, F16.Glue.geometricForm_simpleRoot_self]
  · rw [if_neg h]
    exact (RootApi.form_simpleRoot_eq_zero_iff j k h).mpr (wI0_off j k h)

/-- `σ(s_j) α_k = -α_k` if `j = k`, else `α_k`, on `I 0`. -/
theorem wsI0 (j k : Fin 2) :
    F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.I 0).toCoxeterSystem
      ((CoxeterMatrix.I 0).toCoxeterSystem.simple j) (simpleRoot k) =
      if j = k then -simpleRoot k else simpleRoot k := by
  rw [F16.Glue.geometricRepresentation_simple_apply, wformI0]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_one, two_smul]
    abel
  · rw [if_neg h, if_neg h, mul_zero, zero_smul, sub_zero]

/-- The set `{±α₀, ±α₁}` is stable under `σ(w)` on `I 0`. -/
theorem wI0_stable (w : (CoxeterMatrix.I 0).Group) (v : Fin 2 →₀ ℝ)
    (hv : ∃ k, v = simpleRoot k ∨ v = -simpleRoot k) :
    ∃ k, F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.I 0).toCoxeterSystem w v = simpleRoot k ∨
      F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.I 0).toCoxeterSystem w v = -simpleRoot k := by
  induction w using (CoxeterMatrix.I 0).toCoxeterSystem.simple_induction_left with
  | one =>
    rw [map_one, Module.End.one_apply]
    exact hv
  | mul_simple_left w j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k, ?_⟩
    rw [map_mul, Module.End.mul_apply]
    rcases hk with hk | hk <;> rw [hk]
    · rw [wsI0]
      by_cases h : j = k
      · rw [if_pos h]
        exact Or.inr rfl
      · rw [if_neg h]
        exact Or.inl rfl
    · rw [map_neg, wsI0]
      by_cases h : j = k
      · rw [if_pos h, neg_neg]
        exact Or.inl rfl
      · rw [if_neg h]
        exact Or.inr rfl

/-- The roots of `I 0` are `±α₀`, `±α₁`. -/
theorem wroots_I0 (c : Fin 2 →₀ ℝ) (hc : c ∈ roots (CoxeterMatrix.I 0).toCoxeterSystem) :
    ∃ k, c = simpleRoot k ∨ c = -simpleRoot k := by
  obtain ⟨w, i, rfl⟩ := hc
  exact wI0_stable w (simpleRoot i) ⟨i, Or.inl rfl⟩

/-- `B(±α_i, ±α_k)` vanishes for `i ≠ k` and is `±1` for `i = k`: the general form on `I 0`. -/
theorem wformI0_pm (i k : Fin 2) (b c : Fin 2 →₀ ℝ) (hb : b = simpleRoot i ∨ b = -simpleRoot i)
    (hc : c = simpleRoot k ∨ c = -simpleRoot k) (hne : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 0) b c ≠ 0) :
    i = k := by
  by_contra h
  apply hne
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [map_neg, LinearMap.neg_apply, wformI0, if_neg h, neg_zero]

/-- `{α_i, -α_i}` is a root component of `W(I 0)`. -/
theorem wcomp_I0 (i : Fin 2) :
    IsRootComponent (CoxeterMatrix.I 0).toCoxeterSystem ⊤ {simpleRoot i, -simpleRoot i} := by
  have hr : simpleRoot i ∈ roots (CoxeterMatrix.I 0).toCoxeterSystem := F16.Glue.simpleRoot_mem_roots _ i
  have hnr : -simpleRoot i ∈ roots (CoxeterMatrix.I 0).toCoxeterSystem :=
    (F16.Glue.neg_mem_roots_iff _ _).mpr hr
  have hself : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 0) (simpleRoot i) (simpleRoot i) = 1 :=
    F16.Glue.geometricForm_simpleRoot_self i
  refine ⟨⟨simpleRoot i, Set.mem_insert _ _⟩, ?_, ?_, ?_⟩
  · intro b hb
    rw [Defs.rootsIn_top]
    rcases hb with rfl | hb
    · exact hr
    · rw [Set.mem_singleton_iff.mp hb]
      exact hnr
  · intro b hb c hc hne
    rw [Defs.rootsIn_top] at hc
    obtain ⟨k, hk⟩ := wroots_I0 c hc
    have hb' : b = simpleRoot i ∨ b = -simpleRoot i := hb
    obtain rfl := wformI0_pm i k b c hb' hk hne
    exact hk
  · intro D hD hDne hDcl
    obtain ⟨b, hbD⟩ := hDne
    have hb : b = simpleRoot i ∨ b = -simpleRoot i := hD hbD
    have hboth : simpleRoot i ∈ D ∧ -simpleRoot i ∈ D := by
      rcases hb with rfl | rfl
      · refine ⟨hbD, hDcl _ hbD _ (Or.inr rfl) ?_⟩
        rw [map_neg, hself]
        norm_num
      · refine ⟨hDcl _ hbD _ (Or.inl rfl) ?_, hbD⟩
        rw [map_neg, LinearMap.neg_apply, hself]
        norm_num
    refine Set.Subset.antisymm hD fun c hc => ?_
    rcases hc with rfl | hc
    · exact hboth.1
    · rw [Set.mem_singleton_iff.mp hc]
      exact hboth.2

/-! ## Exports: the witnesses of record -/

/-- `s₀` fixes `Fix(s₀)` pointwise and `s₁` does
not. -/
theorem wit_fixer_A2 :
    (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 ∈ fixer (CoxeterMatrix.A 2).toCoxeterSystem
        (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
          ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) - 1)) ∧
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 ∉ fixer (CoxeterMatrix.A 2).toCoxeterSystem
        (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
          ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) - 1)) := by
  have hmem : ∀ v : Fin 2 →₀ ℝ, v ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation
      (CoxeterMatrix.A 2).toCoxeterSystem ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) - 1) ↔
      F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
        ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) v = v := by
    intro v
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  refine ⟨fun x hx => (hmem x).mp hx, fun h => ?_⟩
  set v : Fin 2 →₀ ℝ := simpleRoot 0 + (2 : ℝ) • simpleRoot 1 with hvdef
  have hv0 : v 0 = 1 := by simp [hvdef, simpleRoot]
  have hv1 : v 1 = 2 := by simp [hvdef, simpleRoot]
  have hfix : F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) v = v := by
    rw [F16.Glue.geometricRepresentation_simple_apply, wformA2_0, hv0, hv1]
    norm_num
  have h1 := h v ((hmem v).mpr hfix)
  have hc := congrArg (fun f : Fin 2 →₀ ℝ => f 1) h1
  rw [F16.Glue.geometricRepresentation_simple_apply, wformA2_1, hv0, hv1] at hc
  simp [simpleRoot] at hc
  rw [hv1] at hc
  norm_num at hc
/-- the canonical simple roots of `W` are `α₀`, `α₁`
(not `α₀ + α₁`, a positive root of `W`). -/
theorem wit_canonSimple_A2 :
    simpleRoot 0 ∈ canonSimple (CoxeterMatrix.A 2).toCoxeterSystem ⊤ ∧
      simpleRoot 0 + simpleRoot 1 ∈ rootsIn (CoxeterMatrix.A 2).toCoxeterSystem ⊤ ∧
      simpleRoot 0 + simpleRoot 1 ∈ positiveRoots (CoxeterMatrix.A 2).toCoxeterSystem ∧
      simpleRoot 0 + simpleRoot 1 ∉ canonSimple (CoxeterMatrix.A 2).toCoxeterSystem ⊤ := by
  have hr : simpleRoot 0 + simpleRoot 1 ∈ roots (CoxeterMatrix.A 2).toCoxeterSystem :=
    ⟨(CoxeterMatrix.A 2).toCoxeterSystem.simple 0, 1, wsA2_0_alpha1⟩
  have hnn : ∀ j, 0 ≤ (simpleRoot 0 + simpleRoot 1 : Fin 2 →₀ ℝ) j := fun j => by
    rcases wfin2_cases j with rfl | rfl <;> simp [simpleRoot]
  have hpos : ∀ i : Fin 2, simpleRoot i ∈ positiveRoots (CoxeterMatrix.A 2).toCoxeterSystem := fun i =>
    ⟨F16.Glue.simpleRoot_mem_roots _ i, fun j => by
      rw [simpleRoot, Finsupp.single_apply]
      split_ifs <;> norm_num⟩
  have hin : ∀ i : Fin 2, simpleRoot i ∈ rootsIn (CoxeterMatrix.A 2).toCoxeterSystem ⊤ := fun i =>
    ⟨F16.Glue.simpleRoot_mem_roots _ i, Subgroup.mem_top _⟩
  refine ⟨wsimple_mem_canonSimple_A2 0, ⟨hr, Subgroup.mem_top _⟩, ⟨hr, hnn⟩, ?_⟩
  rintro ⟨-, -, hnot⟩
  refine hnot ⟨simpleRoot 0, simpleRoot 1, hin 0, hin 1, hpos 0, hpos 1, ?_, ?_, 1, 1, one_pos, one_pos, by
    rw [one_smul, one_smul]⟩
  · intro h
    have h1 := congrArg (fun f : Fin 2 →₀ ℝ => f 1) h
    simp [simpleRoot] at h1
  · intro h
    have h1 := congrArg (fun f : Fin 2 →₀ ℝ => f 0) h
    simp [simpleRoot] at h1
/-- `{α₀, -α₀}` and `{α₁, -α₁}`
are two different root components of `W`. -/
theorem wit_rootComponent_A1A1 :
    IsRootComponent (CoxeterMatrix.I 0).toCoxeterSystem ⊤ {simpleRoot 0, -simpleRoot 0} ∧
      IsRootComponent (CoxeterMatrix.I 0).toCoxeterSystem ⊤ {simpleRoot 1, -simpleRoot 1} ∧
      ({simpleRoot 0, -simpleRoot 0} : Set (Fin 2 →₀ ℝ)) ≠ {simpleRoot 1, -simpleRoot 1} := by
  refine ⟨wcomp_I0 0, wcomp_I0 1, fun h => ?_⟩
  have h0 : simpleRoot (0 : Fin 2) ∈ ({simpleRoot 1, -simpleRoot 1} : Set (Fin 2 →₀ ℝ)) := by
    rw [← h]
    exact Set.mem_insert _ _
  rcases h0 with h0 | h0
  · have h1 := congrArg (fun f : Fin 2 →₀ ℝ => f 0) h0
    simp [simpleRoot] at h1
  · have h1 := congrArg (fun f : Fin 2 →₀ ℝ => f 0) (Set.mem_singleton_iff.mp h0)
    simp [simpleRoot] at h1

end F73.Witness
