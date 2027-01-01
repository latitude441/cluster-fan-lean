/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue
public import Library.Base029.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

namespace W0Slice

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- -1 at iota_D(t), 0 at every
other node (at t: on D, delta_tj - delta_tj - delta_{iota_D t, j}; on
the other components of S - i, 0"). For finite `W`, fundamental weights `ω`, `t ≠ i` and every `j ≠ i`:
`B(α_j, σ(w₀^{(i)}) ω_t) = -1` if `j = ι_J t` and `0` otherwise. (No `B`-dual family is needed: strict
generalisation of "(a)'s hypotheses".) -/
theorem w0Slice_labels [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i t : B) (hti : t ≠ i) (j : B) (hj : j ≠ i) :
    CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t)) =
      if j = opp cs {i}ᶜ t then -1 else 0 := by
  have hjJ : j ∈ ({i}ᶜ : Set B) := Set.mem_compl_singleton_iff.mpr hj
  have htJ : t ∈ ({i}ᶜ : Set B) := Set.mem_compl_singleton_iff.mpr hti
  -- `σ(w₁) σ(w₁) ω_t = ω_t` (`w₁² = 1`).
  have hinv : CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ)
      (CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t)) = ω t := by
    rw [← Glue.geometricRepresentation_mul_apply, Glue.longest_mul_self,
      Glue.geometricRepresentation_one_apply]
  -- invariance: `B(α_j, σ(w₁) ω_t) = B(σ(w₁) α_j, ω_t) = B(-α_{ι j}, ω_t) = -[ι j = t]`.
  have h1 := Glue.geometricForm_geometricRepresentation cs (longest cs {i}ᶜ) (simpleRoot j)
    (CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t))
  rw [hinv, Glue.longest_simpleRoot_parabolic cs _ hjJ, LinearMap.map_neg₂, hω t] at h1
  rw [← h1]
  -- `ι j = t ↔ j = ι t` (`ι` is an involution of `{i}ᶜ`).
  have hiff : opp cs {i}ᶜ j = t ↔ j = opp cs {i}ᶜ t := by
    constructor
    · intro h
      rw [← h, Glue.opp_opp cs _ hjJ]
    · intro h
      rw [h, Glue.opp_opp cs _ htJ]
  by_cases h : j = opp cs {i}ᶜ t
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h')), neg_zero]

/-- `J = S - i = {i}ᶜ`, `w₀^{(i)} = longest cs {i}ᶜ`,
`ι_J = opp cs {i}ᶜ`, `ω^J` a `B`-dual family of `V_J` (on the component `D` of `J` containing `t`, `ω^J` and `ι_J`
are the library's `om^D` (times 2) and `ι_D`). For finite `W`, fundamental weights `ω`, every `B`-dual family `ω^J`
of `V_{S - i}` (one exists: (d)) and every `t ≠ i`: `σ(w₀^{(i)}) ω_t = ω_t - ω^J_t - ω^J_{ι_J t}`. -/
theorem w0Slice [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {ωJ : B → B →₀ ℝ} (i t : B) (hJ : IsDualOn M {i}ᶜ ωJ) (hti : t ≠ i) :
    CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t) = ω t - ωJ t - ωJ (opp cs {i}ᶜ t) := by
  have htJ : t ∈ ({i}ᶜ : Set B) := Set.mem_compl_singleton_iff.mpr hti
  have hιJ : opp cs {i}ᶜ t ∈ ({i}ᶜ : Set B) := Glue.opp_mem cs _ htJ
  -- PD-J: the difference is supported in `{i}ᶜ` and has zero labels on `{i}ᶜ`.
  rw [← sub_eq_zero]
  apply Glue.eq_zero_of_support_of_labels cs (J := {i}ᶜ)
  · intro k hk
    by_contra hkJ
    apply hk
    have h1 := Glue.parabolic_apply_apply_of_notMem cs (Glue.longest_mem_parabolic cs {i}ᶜ) (ω t) hkJ
    have h2 : ωJ t k = 0 := by
      by_contra h
      exact hkJ ((hJ t htJ).1 k h)
    have h3 : ωJ (opp cs {i}ᶜ t) k = 0 := by
      by_contra h
      exact hkJ ((hJ _ hιJ).1 k h)
    rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.sub_apply, h1, h2, h3, sub_zero, sub_zero, sub_self]
  · intro j hj
    have hji : j ≠ i := Set.mem_compl_singleton_iff.mp hj
    rw [map_sub, w0Slice_labels cs hω i t hti j hji, map_sub, map_sub, hω t j, (hJ t htJ).2 j hj,
      (hJ _ hιJ).2 j hj]
    split_ifs <;> norm_num

/-- Use whichever of them the proof needs (route). -/
theorem w0Slice_pos [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i t : B) (hti : t ≠ i) (hit : (coxeterGraph M).Reachable i t)
    (hNN : Defs.NonnegFacts M) (hWP : Defs.WeightPosFacts M) (hDO : Defs.DualOnFacts M) :
    0 < CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs (longest cs {i}ᶜ) (ω t)) := by

  clear hWP
  obtain ⟨ωJ, hJ⟩ := hDO {i}ᶜ
  have htJ : t ∈ ({i}ᶜ : Set B) := Set.mem_compl_singleton_iff.mpr hti
  have hιJ : opp cs {i}ᶜ t ∈ ({i}ᶜ : Set B) := Glue.opp_mem cs _ htJ
  -- (a): the label at `i` is `0 - B(α_i, ω^J_t) - B(α_i, ω^J_{ι t})`.
  rw [w0Slice cs hω i t hJ hti, map_sub, map_sub, hω t i, ite_eq_right (Ne.symm hti)]

  have hnn : ∀ u ∈ ({i}ᶜ : Set B), ∀ k, 0 ≤ ωJ u k := by
    intro u hu
    apply hNN {i}ᶜ (ωJ u) (hJ u hu).1
    intro j hj
    rw [(hJ u hu).2 j hj]
    split_ifs <;> norm_num
  have hzero : ∀ u ∈ ({i}ᶜ : Set B), ωJ u i = 0 := by
    intro u hu
    by_contra h
    exact (Set.mem_compl_singleton_iff.mp ((hJ u hu).1 i h)) rfl

  have hle : ∀ u ∈ ({i}ᶜ : Set B), CoxeterMatrix.geometricForm M (simpleRoot i) (ωJ u) ≤ 0 :=
    fun u hu => Glue.label_nonpos_of_nonneg_of_eq_zero (hnn u hu) (hzero u hu)
  -- Strictness at `u = t`: a zero label at `i` would make every label of `ω^J_t` `≥ 0`; the zero at `i` then
  -- spreads along a walk from `i` to `t`, so `(ω^J_t)_t = 0`, and the label at `t` would be `≤ 0`, not `1`.
  have hlt : CoxeterMatrix.geometricForm M (simpleRoot i) (ωJ t) < 0 := by
    rcases lt_or_eq_of_le (hle t htJ) with h | h
    · exact h
    · exfalso
      have hlab : ∀ j, ωJ t j = 0 → 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (ωJ t) := by
        intro j _
        by_cases hj : j = i
        · rw [hj]
          exact h.ge
        · rw [(hJ t htJ).2 j (Set.mem_compl_singleton_iff.mpr hj)]
          split_ifs <;> norm_num
      have h0 : ωJ t t = 0 := Glue.zero_of_reachable (hnn t htJ) hlab hit (hzero t htJ)
      have h1 := Glue.label_nonpos_of_nonneg_of_eq_zero (M := M) (hnn t htJ) h0
      rw [(hJ t htJ).2 t htJ, ite_eq_left rfl] at h1
      norm_num at h1
  linarith [hle _ hιJ]

end Exports

end W0Slice

end F29
