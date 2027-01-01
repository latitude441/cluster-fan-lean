/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue
public import Library.Base027.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace OM1Aux

section Form

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem form_self_nonneg [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    0 ≤ CoxeterMatrix.geometricForm M v v := by
  by_cases hv : v = 0
  · rw [hv]
    simp
  · exact (Glue.geometricForm_pos cs v hv).le

theorem eq_zero_of_form_self_eq_zero [Finite W] (cs : CoxeterSystem M W) {v : B →₀ ℝ}
    (h : CoxeterMatrix.geometricForm M v v = 0) : v = 0 := by
  by_contra hv
  have := Glue.geometricForm_pos cs v hv
  linarith

/-- Expansion `B(u + v, u + v) = B(u, u) + 2 B(u, v) + B(v, v)`. -/
theorem form_add_self (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (u + v) (u + v) =
      CoxeterMatrix.geometricForm M u u + 2 * CoxeterMatrix.geometricForm M u v +
        CoxeterMatrix.geometricForm M v v := by
  simp only [map_add, LinearMap.add_apply]
  rw [Glue.geometricForm_comm v u]
  ring

/-- Expansion `B(u - v, u - v) = B(u, u) - 2 B(u, v) + B(v, v)`. -/
theorem form_sub_self (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (u - v) (u - v) =
      CoxeterMatrix.geometricForm M u u - 2 * CoxeterMatrix.geometricForm M u v +
        CoxeterMatrix.geometricForm M v v := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [Glue.geometricForm_comm v u]
  ring

end Form

section SL

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `π / 0 = 0` and `cos 0 = 1`. -/
theorem two_form_simpleRoot_int (hSL : ∀ i j, M i j ≤ 3) (i j : B) :
    ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = n := by
  by_cases hij : i = j
  · subst hij
    exact ⟨2, by rw [Glue.geometricForm_simpleRoot_self]; norm_num⟩
  · have h1 : M i j ≠ 1 := M.off_diagonal i j hij
    have h3 := hSL i j
    have hc : M i j = 0 ∨ M i j = 2 ∨ M i j = 3 := by omega
    rcases hc with h | h | h
    · refine ⟨-2, ?_⟩
      rw [Glue.geometricForm_simpleRoot_simpleRoot, h]
      norm_num
    · exact ⟨0, by rw [Glue.geometricForm_simpleRoot_of_eq_two h]; norm_num⟩
    · exact ⟨-1, by rw [Glue.geometricForm_simpleRoot_of_eq_three h]; norm_num⟩

/-- `2 B(α_i, α_j) = -1` (`M i j ∉ {0, 1, 2}`, so `M i j = 3`). -/
theorem two_form_of_adj [Finite W] (cs : CoxeterSystem M W) (hSL : ∀ i j, M i j ≤ 3) {i j : B}
    (h : (coxeterGraph M).Adj i j) :
    2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -1 := by
  rw [Glue.coxeterGraph_adj_iff] at h
  have h0 := Glue.coxeterMatrix_ne_zero cs i j
  have h1 : M i j ≠ 1 := M.off_diagonal i j h.1
  have h2 := h.2
  have h3 := hSL i j
  have hc : M i j = 3 := by omega
  rw [Glue.geometricForm_simpleRoot_of_eq_three hc]
  norm_num

/-- Distinct non-adjacent nodes: `B(α_i, α_j) = 0` (`M i j = 2`). -/
theorem form_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [Glue.coxeterGraph_adj_iff] at h
  have h2 : M i j = 2 := by
    by_contra h2
    exact h ⟨hij, h2⟩
  exact Glue.geometricForm_simpleRoot_of_eq_two h2

end SL

section Span

variable {B : Type*}

theorem apply_eq_zero_of_mem_span {K1 : Set B} {lam : B →₀ ℝ}
    (hlam : lam ∈ Submodule.span ℝ (simpleRoot '' K1)) {u : B} (hu : u ∉ K1) : lam u = 0 := by
  classical
  induction hlam using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hju : j ≠ u := fun h => hu (h ▸ hj)
    rw [simpleRoot, Finsupp.single_apply, if_neg hju]
  | zero => rfl
  | add x y _ _ hx hy => rw [Finsupp.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [Finsupp.smul_apply, hx, smul_zero]

theorem eq_on_span {K1 : Set B} (f g : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ j ∈ K1, f (simpleRoot j) = g (simpleRoot j)) {x : B →₀ ℝ}
    (hx : x ∈ Submodule.span ℝ (simpleRoot '' K1)) : f x = g x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    exact h j hj
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul a y _ hy => rw [map_smul, map_smul, hy]

theorem finrank_span_simpleRoot [Finite B] (K1 : Set B) :
    Module.finrank ℝ (Submodule.span ℝ (simpleRoot '' K1)) = K1.ncard := by
  classical
  haveI : Fintype B := Fintype.ofFinite B
  have hli : LinearIndependent ℝ (fun j : K1 => simpleRoot (j : B)) :=
    (Finsupp.linearIndependent_single_one ℝ B).comp (fun j : K1 => (j : B)) Subtype.val_injective
  rw [Set.image_eq_range, finrank_span_eq_card hli, Set.ncard_eq_toFinset_card', Set.toFinset_card]

end Span

section Lattice

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem two_form_int_of_mem_closure {K1 : Set B} {μ : B →₀ ℝ}
    (hμ : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) μ = n)
    {q : B →₀ ℝ} (hq : q ∈ AddSubgroup.closure (simpleRoot '' K1)) :
    ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M q μ = n := by
  induction hq using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact hμ j hj
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [map_add, LinearMap.add_apply, mul_add, ha, hb]
    push_cast
    ring
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨-a, ?_⟩
    rw [map_neg, LinearMap.neg_apply, mul_neg, ha]
    push_cast
    ring

theorem intPair_of_mem_closure (hSL : ∀ i j, M i j ≤ 3) {K1 : Set B} {q : B →₀ ℝ}
    (hq : q ∈ AddSubgroup.closure (simpleRoot '' K1)) :
    ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) q = n := by
  intro j _
  obtain ⟨n, hn⟩ := two_form_int_of_mem_closure (M := M) (μ := simpleRoot j)
    (fun k _ => two_form_simpleRoot_int hSL k j) hq
  exact ⟨n, by rw [Glue.geometricForm_comm]; exact hn⟩

theorem intPair_of_sub_mem (hSL : ∀ i j, M i j ≤ 3) {K1 : Set B} {μ ν : B →₀ ℝ}
    (hμ : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) μ = n)
    (h : ν - μ ∈ AddSubgroup.closure (simpleRoot '' K1)) :
    ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) ν = n := by
  intro j hj
  obtain ⟨a, ha⟩ := intPair_of_mem_closure hSL h j hj
  obtain ⟨b, hb⟩ := hμ j hj
  refine ⟨a + b, ?_⟩
  have hν : ν = (ν - μ) + μ := by abel
  rw [hν, map_add, mul_add, ha, hb]
  push_cast
  ring

theorem orbit_step (cs : CoxeterSystem M W) {K1 : Set B} {μ : B →₀ ℝ}
    (hμ : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) μ = n) {k : B} (hk : k ∈ K1) :
    CoxeterSystem.geometricRepresentation cs (cs.simple k) μ - μ ∈
      AddSubgroup.closure (simpleRoot '' K1) := by
  obtain ⟨n, hn⟩ := hμ k hk
  rw [Glue.geometricRepresentation_simple_apply, hn, Int.cast_smul_eq_zsmul ℝ, sub_sub_cancel_left]
  exact neg_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_image_of_mem simpleRoot hk)) n)

theorem orbit_word (cs : CoxeterSystem M W) (hSL : ∀ i j, M i j ≤ 3) {K1 : Set B} (ω : List B)
    (hω : ∀ i ∈ ω, i ∈ K1) {μ : B →₀ ℝ}
    (hμ : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) μ = n) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) μ - μ ∈
      AddSubgroup.closure (simpleRoot '' K1) := by
  induction ω with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply, sub_self]
    exact zero_mem _
  | cons i ω ih =>
    have hi : i ∈ K1 := hω i (List.mem_cons.mpr (Or.inl rfl))
    have h1 := ih (fun j hj => hω j (List.mem_cons.mpr (Or.inr hj)))
    have hνint := intPair_of_sub_mem hSL hμ h1
    have h2 := orbit_step cs hνint hi
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply]
    have hsplit : CoxeterSystem.geometricRepresentation cs (cs.simple i)
          (CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) μ) - μ =
        (CoxeterSystem.geometricRepresentation cs (cs.simple i)
          (CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) μ) -
            CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) μ) +
        (CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) μ - μ) := by abel
    rw [hsplit]
    exact add_mem h2 h1

theorem orbit_mem (cs : CoxeterSystem M W) (hSL : ∀ i j, M i j ≤ 3) {K1 : Set B} {w : W}
    (hw : w ∈ parabolic cs K1) {μ : B →₀ ℝ}
    (hμ : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) μ = n) :
    CoxeterSystem.geometricRepresentation cs w μ - μ ∈ AddSubgroup.closure (simpleRoot '' K1) := by
  obtain ⟨ω, hω, rfl⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp hw
  exact orbit_word cs hSL ω hω hμ

theorem mem_span_of_parabolic (cs : CoxeterSystem M W) {K1 : Set B} {w : W} (hw : w ∈ parabolic cs K1)
    {μ : B →₀ ℝ} (hμ : μ ∈ Submodule.span ℝ (simpleRoot '' K1)) :
    CoxeterSystem.geometricRepresentation cs w μ ∈ Submodule.span ℝ (simpleRoot '' K1) := by
  obtain ⟨ω, hω, rfl⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp hw
  clear hw
  induction ω with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
    exact hμ
  | cons i ω ih =>
    have hi : i ∈ K1 := hω i (List.mem_cons.mpr (Or.inl rfl))
    have h1 := ih (fun j hj => hω j (List.mem_cons.mpr (Or.inr hj)))
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_simple_apply]
    exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

theorem neg_of_mem_span (cs : CoxeterSystem M W) {K1 : Set B} {w : W}
    (hw : ∀ k ∈ K1, CoxeterSystem.geometricRepresentation cs w (simpleRoot k) = -simpleRoot k)
    {μ : B →₀ ℝ} (hμ : μ ∈ Submodule.span ℝ (simpleRoot '' K1)) :
    CoxeterSystem.geometricRepresentation cs w μ = -μ := by
  induction hμ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    exact hw k hk
  | zero => rw [map_zero, neg_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
  | smul a x _ hx => rw [map_smul, hx, smul_neg]

end Lattice

end OM1Aux

end F27
