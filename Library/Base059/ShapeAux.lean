/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base059.Flat
public import Library.Base025.Main
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.ShapeAux

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ### Linear algebra -/

section LinAlg

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A family with a dual family of functionals is linearly independent. -/
theorem linIndep_of_dual {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → V) (φ : ι → V →ₗ[ℝ] ℝ)
    (hφ : ∀ i j, φ i (v j) = if i = j then 1 else 0) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (φ i) hg
  simp only [map_sum, map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, map_zero] at h
  exact h

/-- The trace of an operator on the span of a family with a dual family: `∑ φ_i (k v_i)`. -/
theorem trace_eq_sum_dual {ι : Type} [Fintype ι] [DecidableEq ι] (S : Submodule ℝ V) (v : ι → V)
    (φ : ι → V →ₗ[ℝ] ℝ) (hφ : ∀ i j, φ i (v j) = if i = j then 1 else 0)
    (hS : Submodule.span ℝ (Set.range v) = S) (k : V →ₗ[ℝ] V) (hk : ∀ x ∈ S, k x ∈ S) :
    LinearMap.trace ℝ S (k.restrict hk) = ∑ i, φ i (k (v i)) := by
  subst hS
  have hli := linIndep_of_dual v φ hφ
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.span hli), Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have key : (Finsupp.lapply i ∘ₗ (Module.Basis.span hli).repr.toLinearMap) =
      (φ i ∘ₗ (Submodule.span ℝ (Set.range v)).subtype) := by
    refine (Module.Basis.span hli).ext (fun j => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
      Finsupp.lapply_apply, Submodule.subtype_apply, Module.Basis.span_apply, hφ, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have := congrArg (fun f => f ((k.restrict hk) ((Module.Basis.span hli) i))) key
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
    Submodule.subtype_apply] at this
  rw [this, LinearMap.restrict_apply, Module.Basis.span_apply]

/-- Equal spans of two dually-paired families have equal index cardinalities. -/
theorem card_eq_of_span_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι → V) (φ : ι → V →ₗ[ℝ] ℝ) (hφ : ∀ i j, φ i (v j) = if i = j then 1 else 0)
    (u : κ → V) (ψ : κ → V →ₗ[ℝ] ℝ) (hψ : ∀ i j, ψ i (u j) = if i = j then 1 else 0)
    (h : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range u)) :
    Fintype.card ι = Fintype.card κ := by
  rw [← finrank_span_eq_card (linIndep_of_dual v φ hφ), ← finrank_span_eq_card (linIndep_of_dual u ψ hψ), h]

end LinAlg

/-- An involution of a finite set without fixed points: the set has even cardinality. -/
theorem even_card_of_invol {α : Type} (s : Finset α) (g : α → α) (hg : ∀ x ∈ s, g x ∈ s)
    (hgg : ∀ x ∈ s, g (g x) = x) (hne : ∀ x ∈ s, g x ≠ x) : Even s.card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h : ∑ _x ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => g a) (fun _ _ => by decide) (fun a ha _ => hne a ha)
      (fun a ha => hg a ha) (fun a ha => hgg a ha)
  simpa using h

/-! ### The frame of a flat -/

section Frame

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `B(α_k, ∑_J e_j ω^P_j) = e_k [k ∈ J]` for `k ≠ t`. -/
theorem form_sum_omP [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) {t k : B} (hk : k ≠ t)
    (J : Finset B) (e : B → ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (∑ j ∈ J, e j • omP M ω t j) =
      if k ∈ J then e k else 0 := by
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, F59.BaseApi.form_simpleRoot_omP hω hk, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq J k e

/-- The dual pairing of the frame `v_t = ω_t`, `v_j = ω^P_j` with `φ_j = B(α_j, ·)` and
`φ_t = B(α_t, ·) - ∑_J B(α_t, ω^P_j) B(α_j, ·)`. -/
theorem dual_frame [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) {t : B} {J : Finset B}
    (hJ : t ∉ J) (v : B → B →₀ ℝ) (hv : ∀ i, v i = if i = t then ω t else omP M ω t i)
    (φ : B → (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ i, φ i = if i = t then
        F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) -
          ∑ j ∈ J, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) (omP M ω t j) •
            F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j)
      else F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i))
    {i j : B} (hi : i ∈ insert t J) (hj : j ∈ insert t J) :
    φ i (v j) = if i = j then 1 else 0 := by
  have hJt : ∀ j' ∈ J, j' ≠ t := fun j' hj' h => hJ (h ▸ hj')
  rw [hφ, hv]
  by_cases hit : i = t
  · rw [if_pos hit, hit]
    by_cases hjt : j = t
    · rw [if_pos hjt, hjt, if_pos rfl, LinearMap.sub_apply, LinearMap.sum_apply]
      rw [Finset.sum_eq_zero (fun j' hj' => by
        rw [LinearMap.smul_apply, hω t j', if_neg (hJt j' hj'), smul_zero])]
      rw [hω t t, if_pos rfl, sub_zero]
    · have hjJ : j ∈ J := (Finset.mem_insert.1 hj).resolve_left hjt
      rw [if_neg hjt, if_neg (Ne.symm hjt), LinearMap.sub_apply, LinearMap.sum_apply]
      rw [Finset.sum_congr rfl (fun j' hj' => by
        rw [LinearMap.smul_apply, F59.BaseApi.form_simpleRoot_omP hω (hJt j' hj') j, smul_eq_mul, mul_ite,
          mul_one, mul_zero])]
      rw [Finset.sum_ite_eq' J j, if_pos hjJ, sub_self]
  · rw [if_neg hit]
    by_cases hjt : j = t
    · rw [if_pos hjt, hjt, hω t i, if_neg hit]
    · rw [if_neg hjt, F59.BaseApi.form_simpleRoot_omP hω hit j]

end Frame

section Cox

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `s_k` fixes `x` only if `B(α_k, x) = 0`. -/
theorem form_eq_zero_of_simple_fix (cs : CoxeterSystem M W) (k : B) {x : B →₀ ℝ}
    (h : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) x = x) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) x = 0 := by
  rw [F16.Glue.geometricRepresentation_simple_apply] at h
  have h2 : (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) x) • F16.simpleRoot k = 0 :=
    sub_eq_self.1 h
  rcases smul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exfalso
    have h4 : (F16.simpleRoot k : B →₀ ℝ) k = 1 := by simp [F16.simpleRoot]
    rw [h3] at h4
    simp at h4

/-- `B(α_k, x) = 0` makes `s_k` fix `x`. -/
theorem simple_fix_of_form (cs : CoxeterSystem M W) (k : B) {x : B →₀ ℝ}
    (h : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) x = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) x = x := by
  rw [F16.Glue.geometricRepresentation_simple_apply, h]
  simp

/-- it fixes every `ω_i`, `i ∈ J + t`
(`z + C ω_t` lies in the closed chamber with walls exactly outside `J + t`). -/
theorem fix_of_stab [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) {t : B} {J : Finset B} {e : B → ℝ} (he : ∀ j ∈ J, 0 < e j) {w : W}
    (h1 : F16.CoxeterSystem.geometricRepresentation cs w (ω t) = ω t)
    (h2 : F16.CoxeterSystem.geometricRepresentation cs w (∑ j ∈ J, e j • omP M ω t j) =
      ∑ j ∈ J, e j • omP M ω t j) :
    ∀ i ∈ insert t J, F16.CoxeterSystem.geometricRepresentation cs w (ω i) = ω i := by
  set z := ∑ j ∈ J, e j • omP M ω t j with hz
  set C : ℝ := 1 - F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) z with hC
  have hlam : F16.CoxeterSystem.geometricRepresentation cs w (z + C • ω t) = z + C • ω t := by
    rw [map_add, map_smul, h1, h2]
  have hform : ∀ k, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (z + C • ω t) =
      if k = t then 1 else (if k ∈ J then e k else 0) := by
    intro k
    rw [map_add, map_smul, hω t k, smul_eq_mul]
    by_cases hk : k = t
    · rw [if_pos hk, if_pos hk, hk, hC]
      ring
    · rw [if_neg hk, if_neg hk, mul_zero, add_zero, hz, form_sum_omP hω hk]
  have hc : z + C • ω t ∈ F8.closedChamber M := by
    show ∀ k, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (z + C • ω t)
    intro k
    rw [hform k]
    split_ifs with h3 h4
    · norm_num
    · exact (he k h4).le
    · exact le_refl 0
  have hw : w ∈ F8.parabolic cs (F8.wallIndices M (z + C • ω t)) :=
    (F8.fix_iff_mem_parabolic cs hc w).1 hlam
  have hsub : F8.wallIndices M (z + C • ω t) ⊆ ((↑(insert t J) : Set B))ᶜ := by
    intro k hk hkJ
    have hk0 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (z + C • ω t) = 0 := hk
    rw [hform k] at hk0
    rcases Finset.mem_insert.1 hkJ with h3 | h3
    · rw [if_pos h3] at hk0
      norm_num at hk0
    · by_cases h4 : k = t
      · rw [if_pos h4] at hk0
        norm_num at hk0
      · rw [if_neg h4, if_pos h3] at hk0
        exact (he k h3).ne' hk0
  have hw' : w ∈ F16.parabolic cs ((↑(insert t J) : Set B))ᶜ :=
    Subgroup.closure_mono (Set.image_mono hsub) hw
  intro i hi
  exact (F59.BaseApi.fixer_fundWt cs hω _ w).2 hw' i hi

/-- An element fixing `ω_i` for `i ∈ J + t` fixes the frame vectors. -/
theorem fix_frame [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} {t : B} {J : Finset B} {w : W}
    (hfix : ∀ i ∈ insert t J, F16.CoxeterSystem.geometricRepresentation cs w (ω i) = ω i) {i : B}
    (hi : i ∈ insert t J) :
    F16.CoxeterSystem.geometricRepresentation cs w (if i = t then ω t else omP M ω t i) =
      (if i = t then ω t else omP M ω t i) := by
  split_ifs
  · exact hfix t (Finset.mem_insert_self _ _)
  · unfold omP
    rw [map_sub, map_smul, hfix i hi, hfix t (Finset.mem_insert_self _ _)]

/-- A vector with `B(α_k, x) = 0` outside `J + t` lies in the span of the frame (dual-basis expansion). -/
theorem mem_span_frame [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) {t : B} {J : Finset B} (v : B → B →₀ ℝ)
    (hv : ∀ i, v i = if i = t then ω t else omP M ω t i) (x : B →₀ ℝ)
    (hx : ∀ k, k ∉ insert t J → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) x = 0) :
    x ∈ Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => v i)) := by
  rw [F59.BaseApi.eq_sum_form_smul_fundWt cs hω x]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : i ∈ insert t J
  · refine Submodule.smul_mem _ _ ?_
    have ht : ω t ∈ Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => v i)) :=
      Submodule.subset_span ⟨⟨t, Finset.mem_insert_self _ _⟩, by simp [hv]⟩
    by_cases hit : i = t
    · rw [hit]
      exact ht
    · have hiv : v i = omP M ω t i := by rw [hv, if_neg hit]
      have hmem : v i ∈ Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => v i)) :=
        Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hsplit : ω i = v i + (F16.CoxeterMatrix.geometricForm M (ω i) (ω t) /
          F16.CoxeterMatrix.geometricForm M (ω t) (ω t)) • ω t := by
        rw [hiv]
        unfold omP
        abel
      rw [hsplit]
      exact add_mem hmem (Submodule.smul_mem _ _ ht)
  · rw [hx i hi, zero_smul]
    exact Submodule.zero_mem _

/-- `σ(g)` maps the frame of `(b; Jb)` into the flat `(t; J)` when `σ(g)` maps
`ℝ_{>0} ω_b` onto `ℝ_{>0} z` and the B-side point onto `ℝ_{>0} ω_t`. -/
theorem incl [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) {t : B} {J : Finset B} {e : B → ℝ}
    {b : B} {Jb : Finset B} {e' : B → ℝ} (he' : ∀ i ∈ Jb, 0 < e' i)
    {g : W} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hb : F16.CoxeterSystem.geometricRepresentation cs g (c₁ • ω b) = ∑ j ∈ J, e j • omP M ω t j)
    (hy : F16.CoxeterSystem.geometricRepresentation cs g (∑ i ∈ Jb, e' i • omP M ω b i) = c₂ • ω t)
    {k : B} (hk : k ∉ insert t J) {i : B} (hi : i ∈ insert b Jb) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k)
      (F16.CoxeterSystem.geometricRepresentation cs g (if i = b then ω b else omP M ω b i)) = 0 := by
  have hkt : k ≠ t := fun h => hk (h ▸ Finset.mem_insert_self _ _)
  have hkJ : k ∉ J := fun h => hk (Finset.mem_insert_of_mem h)
  have hsz : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) (∑ j ∈ J, e j • omP M ω t j) =
      ∑ j ∈ J, e j • omP M ω t j :=
    simple_fix_of_form cs k (by rw [form_sum_omP hω hkt, if_neg hkJ])
  have hst : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) (ω t) = ω t :=
    simple_fix_of_form cs k (by rw [hω t k, if_neg hkt])
  have hwapp : ∀ x, F16.CoxeterSystem.geometricRepresentation cs (g⁻¹ * cs.simple k * g) x =
      F16.CoxeterSystem.geometricRepresentation cs g⁻¹
        (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k)
          (F16.CoxeterSystem.geometricRepresentation cs g x)) := by
    intro x
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
  have hwb : F16.CoxeterSystem.geometricRepresentation cs (g⁻¹ * cs.simple k * g) (ω b) = ω b := by
    have h1 : F16.CoxeterSystem.geometricRepresentation cs (g⁻¹ * cs.simple k * g) (c₁ • ω b) = c₁ • ω b := by
      rw [hwapp, hb, hsz, ← hb, F16.Glue.geometricRepresentation_inv_apply_apply]
    rw [map_smul] at h1
    exact smul_right_injective (B →₀ ℝ) hc₁.ne' h1
  have hwy : F16.CoxeterSystem.geometricRepresentation cs (g⁻¹ * cs.simple k * g)
      (∑ i ∈ Jb, e' i • omP M ω b i) = ∑ i ∈ Jb, e' i • omP M ω b i := by
    rw [hwapp, hy, map_smul, hst, ← hy, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hfix := fix_of_stab cs hω he' hwb hwy
  have hv := fix_frame cs hfix hi
  apply form_eq_zero_of_simple_fix cs k
  have h5 : F16.CoxeterSystem.geometricRepresentation cs g
      (F16.CoxeterSystem.geometricRepresentation cs (g⁻¹ * cs.simple k * g)
        (if i = b then ω b else omP M ω b i)) =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple k)
        (F16.CoxeterSystem.geometricRepresentation cs g (if i = b then ω b else omP M ω b i)) := by
    rw [hwapp, F16.Glue.geometricRepresentation_apply_inv_apply]
  rw [← h5, hv]

theorem dom_uniq [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) {b : B} {J1 J2 : Finset B} (h1 : b ∉ J1) (h2 : b ∉ J2) {a e : B → ℝ}
    (ha : ∀ j ∈ J1, 0 < a j) (he : ∀ j ∈ J2, 0 < e j) {g : W}
    (hg : F16.CoxeterSystem.geometricRepresentation cs g (ω b) = ω b)
    (hs : F16.CoxeterSystem.geometricRepresentation cs g (∑ j ∈ J1, a j • omP M ω b j) =
      ∑ j ∈ J2, e j • omP M ω b j) :
    J1 = J2 ∧ ∑ j ∈ J1, a j • omP M ω b j = ∑ j ∈ J2, e j • omP M ω b j := by
  set s1 := ∑ j ∈ J1, a j • omP M ω b j with hs1
  set s2 := ∑ j ∈ J2, e j • omP M ω b j with hs2
  set C : ℝ := |F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) s1| +
    |F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) s2| with hC
  have hcc : ∀ (J : Finset B) (e : B → ℝ), (∀ j ∈ J, 0 < e j) →
      -C ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) (∑ j ∈ J, e j • omP M ω b j) →
      (∑ j ∈ J, e j • omP M ω b j) + C • ω b ∈ F8.closedChamber M := by
    intro J e he hCb
    show ∀ k, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) ((∑ j ∈ J, e j • omP M ω b j) + C • ω b)
    intro k
    rw [map_add, map_smul, hω b k, smul_eq_mul]
    by_cases hk : k = b
    · rw [if_pos hk, hk]
      linarith
    · rw [if_neg hk, mul_zero, add_zero, form_sum_omP hω hk]
      split_ifs with h3
      · exact (he k h3).le
      · exact le_refl 0
  have hC1 : -C ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) s1 := by
    have := neg_abs_le (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) s1)
    have := abs_nonneg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) s2)
    linarith
  have hC2 : -C ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) s2 := by
    have := neg_abs_le (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) s2)
    have := abs_nonneg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) s1)
    linarith
  have hx1 := hcc J1 a ha hC1
  have hx2' := hcc J2 e he hC2
  have hgx : F16.CoxeterSystem.geometricRepresentation cs g (s1 + C • ω b) = s2 + C • ω b := by
    rw [map_add, map_smul, hs, hg]
  have hx2 : F16.CoxeterSystem.geometricRepresentation cs g (s1 + C • ω b) ∈ F8.closedChamber M := by
    rw [hgx]
    exact hx2'
  have heq : F16.CoxeterSystem.geometricRepresentation cs g (s1 + C • ω b) = s1 + C • ω b :=
    F8.eq_of_mem_closedChamber (w := g) cs hx1 hx2
  rw [hgx] at heq
  have hss : s2 = s1 := add_right_cancel heq
  refine ⟨?_, hss.symm⟩
  ext k
  by_cases hkb : k = b
  · rw [hkb]
    simp [h1, h2]
  · have h3 := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k)) hss
    rw [hs1, hs2, form_sum_omP hω hkb, form_sum_omP hω hkb] at h3
    constructor
    · intro hk1
      by_contra hk2
      rw [if_neg hk2, if_pos hk1] at h3
      exact (ha k hk1).ne' h3.symm
    · intro hk2
      by_contra hk1
      rw [if_pos hk2, if_neg hk1] at h3
      exact (he k hk2).ne' h3

theorem theta_fix [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω)
    (θ' : Equiv.Perm B) (hθ' : ∀ i i', M (θ' i) (θ' i') = M i i') {h π : W} {b : B} {c' : ℝ} (hc' : 0 < c')
    {z' : B →₀ ℝ} (hb : F16.CoxeterSystem.geometricRepresentation cs π (c' • ω b) = z')
    (hk : F16.CoxeterSystem.geometricRepresentation cs h (Finsupp.mapDomain θ' z') = z') : θ' b = b := by
  obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift cs cs θ' (fun k l => (hθ' k l).symm)
  have ht := F49.BaseApi.transport_apply cs cs θ' (fun k l => (hθ' k l).symm) φ hφ π (c' • ω b)
  rw [hb, Finsupp.mapDomain_smul, F59.BaseApi.mapDomain_fundWt cs hω θ' hθ' b] at ht
  have h3 : F16.CoxeterSystem.geometricRepresentation cs (π⁻¹ * h * φ π) (c' • ω (θ' b)) = c' • ω b := by
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ht, hk, ← hb,
      F16.Glue.geometricRepresentation_inv_apply_apply]
  exact (F59.BaseApi.fundWt_type_unique cs hω hc' hc' h3).1

/-- `σ(w₀) y = -θ_op* y`. -/
theorem longest_univ_apply [Finite W] (cs : CoxeterSystem M W) (y : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) y =
      -Finsupp.mapDomain (F16.opp cs Set.univ) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, Finsupp.mapDomain_add, neg_add]
  | single i a =>
    have h3 : Finsupp.single i a = a • F16.simpleRoot i := by simp [F16.simpleRoot]
    rw [h3, map_smul, F59.BaseApi.longest_simpleRoot cs Set.univ (Set.mem_univ i), Finsupp.mapDomain_smul]
    simp [F16.simpleRoot, Finsupp.mapDomain_single]

/-- `ρ_t` as a linear map. -/
theorem rho_eq_lin (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (t : B) (x : B →₀ ℝ) :
    rho cs θ t x = ((F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B))) ∘ₗ
      Finsupp.lmapDomain ℝ ℝ θ) x := rfl

/-- `-ρ_t = σ(w₀(S-t) w₀) ∘ (θ θ_op)_*`. -/
theorem neg_rho [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B)
    (hθ : ∀ i i', M (θ i) (θ i') = M i i') (θ' : Equiv.Perm B)
    (hθ' : ∀ i, θ' i = θ (F16.opp cs Set.univ i)) (t : B) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs
        (F16.longest cs ({t}ᶜ : Set B) * F16.longest cs Set.univ) (Finsupp.mapDomain θ' x) =
      -rho cs θ t x := by
  rw [F16.Glue.geometricRepresentation_mul_apply, longest_univ_apply, map_neg]
  unfold rho
  congr 2
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext i
  simp only [Function.comp_apply, hθ']
  rw [F59.BaseApi.opp_diag cs θ hθ Set.univ (fun _ => by simp) (Set.mem_univ _),
    F59.BaseApi.opp_opp cs Set.univ (Set.mem_univ i)]

/-- `ρ_t` of a finite sum. -/
theorem rho_sum (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (t : B) {ι : Type} (s : Finset ι)
    (f : ι → B →₀ ℝ) : rho cs θ t (∑ j ∈ s, f j) = ∑ j ∈ s, rho cs θ t (f j) := by
  rw [rho_eq_lin, map_sum]
  rfl

/-- `ν = ι_{S-t} θ` maps the support `J` of a `ν`-symmetric point into itself. -/
theorem nu_mem [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') {t : B} (htθ : θ t = t)
    {J : Finset B} (hJ : t ∉ J) {e : B → ℝ} (he : ∀ j ∈ J, 0 < e j)
    (hν : rho cs θ t (∑ j ∈ J, e j • omP M ω t j) = -∑ j ∈ J, e j • omP M ω t j) :
    ∀ j ∈ J, F16.opp cs ({t}ᶜ : Set B) (θ j) ∈ J := by
  have hJt : ∀ j ∈ J, j ≠ t := fun j hj h => hJ (h ▸ hj)
  have hsum : ∑ j ∈ J, e j • omP M ω t (F16.opp cs ({t}ᶜ : Set B) (θ j)) = ∑ j ∈ J, e j • omP M ω t j := by
    have h3 : rho cs θ t (∑ j ∈ J, e j • omP M ω t j) =
        -∑ j ∈ J, e j • omP M ω t (F16.opp cs ({t}ᶜ : Set B) (θ j)) := by
      rw [rho_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [F59.BaseApi.rho_smul, F59.BaseApi.rho_omP cs hω θ hθ htθ (hJt j hj), smul_neg]
    rw [h3] at hν
    exact neg_injective hν
  intro j0 hj0
  set k := F16.opp cs ({t}ᶜ : Set B) (θ j0) with hk
  have hθj0 : θ j0 ∈ ({t}ᶜ : Set B) := by
    intro h3
    apply hJt j0 hj0
    apply θ.injective
    rw [htθ]
    exact h3
  have hkt : k ≠ t := F59.BaseApi.opp_mem cs _ hθj0
  have h3 := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k)) hsum
  rw [form_sum_omP hω hkt, map_sum] at h3
  simp only [map_smul, smul_eq_mul, F59.BaseApi.form_simpleRoot_omP hω hkt] at h3
  by_contra hkJ
  rw [if_neg hkJ] at h3
  have hle : e j0 * (if k = F16.opp cs ({t}ᶜ : Set B) (θ j0) then 1 else 0) ≤
      ∑ j ∈ J, e j * (if k = F16.opp cs ({t}ᶜ : Set B) (θ j) then 1 else 0) := by
    refine Finset.single_le_sum (f := fun j => e j * (if k = F16.opp cs ({t}ᶜ : Set B) (θ j) then 1 else 0))
      (fun j hj => ?_) hj0
    split_ifs
    · simpa using (he j hj).le
    · simp
  rw [if_pos rfl, mul_one, h3] at hle
  exact absurd hle (not_le.2 (he j0 hj0))

/-- `ν = ι_{S-t} θ` is an involution of `S - t`. -/
theorem nu_nu [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i')
    (hθ2 : θ * θ = 1) {t : B} (htθ : θ t = t) {j : B} (hj : j ≠ t) :
    F16.opp cs ({t}ᶜ : Set B) (θ (F16.opp cs ({t}ᶜ : Set B) (θ j))) = j := by
  have hK : ∀ i, θ i ∈ ({t}ᶜ : Set B) ↔ i ∈ ({t}ᶜ : Set B) := by
    intro i
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro h1 h2
      apply h1
      rw [h2, htθ]
    · intro h1 h2
      apply h1
      apply θ.injective
      rw [h2, htθ]
  have hθj : θ j ∈ ({t}ᶜ : Set B) := (hK j).2 hj
  have hθθ : θ (θ j) = j := by
    have := congrArg (fun f : Equiv.Perm B => f j) hθ2
    simpa [Equiv.Perm.mul_apply] using this
  rw [F59.BaseApi.opp_diag cs θ hθ _ hK (F59.BaseApi.opp_mem cs _ hθj),
    F59.BaseApi.opp_opp cs _ hθj, hθθ]

/-- with `K = -σ(h₀) θ'_*`, `σ(h₀) θ'_* σ(π') ω_i = σ(π' w₀(S-b)) ω_{θ' i}` and
`σ(h₀) θ'_*` fixing `σ(π') ω_b`, the `α_i`-coordinate of `σ(π')⁻¹ K σ(π') ω^P_{b,i}` is `[ι_{S-b} i = θ' i]`. -/
theorem diagB [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω)
    {b i : B} (hib : i ≠ b) (θ' : Equiv.Perm B) {h0 π' : W} (K : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hK : ∀ x, K x = -F16.CoxeterSystem.geometricRepresentation cs h0 (Finsupp.mapDomain θ' x))
    (hact : F16.CoxeterSystem.geometricRepresentation cs h0
        (Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs π' (ω i))) =
      F16.CoxeterSystem.geometricRepresentation cs (π' * F16.longest cs ({b}ᶜ : Set B)) (ω (θ' i)))
    (hfixb : F16.CoxeterSystem.geometricRepresentation cs h0
        (Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs π' (ω b))) =
      F16.CoxeterSystem.geometricRepresentation cs π' (ω b)) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs π'⁻¹
          (K (F16.CoxeterSystem.geometricRepresentation cs π' (omP M ω b i)))) =
      if F16.opp cs ({b}ᶜ : Set B) i = θ' i then 1 else 0 := by
  have hiK : i ∈ ({b}ᶜ : Set B) := hib
  rw [hK]
  unfold omP
  rw [map_sub (F16.CoxeterSystem.geometricRepresentation cs π'), map_smul, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_smul, map_sub, map_smul, hact, hfixb, map_neg, map_sub, map_smul,
    F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
    F16.Glue.geometricRepresentation_inv_apply_apply, map_neg, map_sub, map_smul, hω b i, if_neg hib,
    smul_zero, sub_zero]
  rw [← F16.Glue.geometricForm_geometricRepresentation cs (F16.longest cs ({b}ᶜ : Set B)),
    F59.BaseApi.longest_simpleRoot cs _ hiK, ← F16.Glue.geometricRepresentation_mul_apply,
    F59.BaseApi.longest_mul_self, F16.Glue.geometricRepresentation_one_apply, map_neg, LinearMap.neg_apply,
    hω (θ' i) (F16.opp cs ({b}ᶜ : Set B) i), neg_neg]

end Cox

end F59.ShapeAux
