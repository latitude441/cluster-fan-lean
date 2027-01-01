/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F9.EO

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem eq_zero_of_form_eq_zero [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : ∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) : x = 0 :=
  F8.CH.eq_zero_of_form_simpleRoot_eq_zero (fun u hu => Glue.geometricForm_pos cs u hu) hx

/-- `B(α_i, σ(w₀) y) = -B(α_{ι i}, y)` (invariance of `B` and `w₀² = 1`). -/
theorem form_simpleRoot_longest [Finite W] (cs : CoxeterSystem M W) (hι : IotaRoots cs) (i : B)
    (y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) y) =
      -CoxeterMatrix.geometricForm M (simpleRoot (opp cs Set.univ i)) y := by
  have h := Glue.geometricForm_geometricRepresentation cs (longest cs Set.univ) (simpleRoot i)
    (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) y)
  rw [← h, hι i, ← Glue.geometricRepresentation_mul_apply, Glue.longest_mul_self,
    Glue.geometricRepresentation_one_apply, map_neg, LinearMap.neg_apply]

/-- `-σ(w₀)` maps the closed chamber into itself. -/
theorem neg_longest_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (hι : IotaRoots cs)
    {q : B →₀ ℝ} (hq : q ∈ closedChamber M) :
    -CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) q ∈ closedChamber M := by
  intro i
  show 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i)
    (-CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) q)
  rw [map_neg, form_simpleRoot_longest cs hι, neg_neg]
  exact hq (opp cs Set.univ i)

/-- `σ(w₀) ω_s = -ω_{ι s}` for the fundamental weights `ω`. -/
theorem longest_fundamentalWeight [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    (hι : IotaRoots cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (s : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω s) =
      -ω (opp cs Set.univ s) := by
  have hinv := (Glue.opp_univ_spec cs).1
  have hω' : ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine eq_zero_of_form_eq_zero cs fun j => ?_
  rw [map_add, form_simpleRoot_longest cs hι, hω', hω']
  by_cases hj : j = opp cs Set.univ s
  · have hj' : opp cs Set.univ j = s := by rw [hj, hinv]
    rw [ite_eq_left hj', ite_eq_left hj]
    ring
  · have hj' : opp cs Set.univ j ≠ s := by
      intro h
      apply hj
      rw [← h, hinv]
    rw [ite_eq_right hj', ite_eq_right hj]
    ring

/-- **EO-U, relative form.** For finite `W` with `σ(w₀) α_i = -α_{ι i}` and `ι` fixing no node: every `w ∈ W`
whose `σ(w)` fixes no nonzero vector has no nonzero `v` with `σ(w) v = -v`. -/
theorem lemmaEO' [Finite W] (cs : CoxeterSystem M W) (hι : IotaRoots cs)
    (hnofix : ∀ i : B, opp cs Set.univ i ≠ i) (w : W)
    (hfix : ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w v = v → v = 0)
    (v : B →₀ ℝ) (hv : CoxeterSystem.geometricRepresentation cs w v = -v) : v = 0 := by
  classical
  have hinv := (Glue.opp_univ_spec cs).1
  by_contra hv0
  -- (1) move `v` into the closed chamber: `q = σ(z) v`, `w' = z w z⁻¹`, `σ(w') q = -q`
  obtain ⟨z, hz⟩ := Glue.exists_mem_closedChamber cs v
  have hq0 : CoxeterSystem.geometricRepresentation cs z v ≠ 0 := by
    intro h
    apply hv0
    apply Glue.geometricRepresentation_apply_injective cs z
    rw [h, map_zero]
  generalize hqdef : CoxeterSystem.geometricRepresentation cs z v = q at hz hq0
  have hw'q : CoxeterSystem.geometricRepresentation cs (z * w * z⁻¹) q = -q := by
    rw [← hqdef, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply,
      Glue.geometricRepresentation_mul_apply, hv, map_neg]
  -- (2), (3) `σ(w₀ w') q = -σ(w₀) q ∈ C̄`, so `σ(w₀) q = -q` and `w₀ w' ∈ W_J`, `J = J(q)`
  have h3 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * (z * w * z⁻¹)) q =
      -CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) q := by
    rw [Glue.geometricRepresentation_mul_apply, hw'q, map_neg]
  have hC : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * (z * w * z⁻¹)) q ∈
      closedChamber M := by
    rw [h3]
    exact neg_longest_mem_closedChamber cs hι hz
  have h4 := Glue.eq_of_mem_closedChamber cs hz hC
  have hmem : longest cs Set.univ * (z * w * z⁻¹) ∈ parabolic cs (wallIndices M q) :=
    (Glue.fix_iff_mem_parabolic cs hz _).1 h4
  have hw0q : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) q = -q := by
    rw [h3] at h4
    exact neg_eq_iff_eq_neg.mp h4
  -- `J` is `ι`-stable
  have hJ : ∀ i, CoxeterMatrix.geometricForm M (simpleRoot (opp cs Set.univ i)) q =
      CoxeterMatrix.geometricForm M (simpleRoot i) q := by
    intro i
    have h := form_simpleRoot_longest cs hι i q
    rw [hw0q, map_neg, neg_inj] at h
    exact h.symm
  -- (4) `J ≠ univ`: some `t` with `B(α_t, q) ≠ 0`; then also `B(α_{ι t}, q) ≠ 0`
  obtain ⟨t, ht⟩ : ∃ t, CoxeterMatrix.geometricForm M (simpleRoot t) q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hq0 (eq_zero_of_form_eq_zero cs hcon)
  have ht' : t ∈ (wallIndices M q)ᶜ := fun h => ht h
  have hιt' : opp cs Set.univ t ∈ (wallIndices M q)ᶜ := by
    intro h
    apply ht
    rw [← hJ t]
    exact h
  -- (5) `w₀ w'` fixes `ω_s` for `s ∉ J`
  obtain ⟨ω, hω⟩ := Glue.exists_isFundamentalWeights cs
  have hω' : ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  have hfixω : ∀ s ∈ (wallIndices M q)ᶜ,
      CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * (z * w * z⁻¹)) (ω s) = ω s := by
    refine (Glue.fixer_fundamentalWeights cs hω (wallIndices M q)ᶜ _).2 ?_
    rw [compl_compl]
    exact hmem
  -- (6), (7) `σ(w') ω_s = σ(w₀) ω_s = -ω_{ι s}` for `s ∉ J`, so `x = ω_t - ω_{ι t}` is fixed by `w'`
  have hw' : ∀ s ∈ (wallIndices M q)ᶜ,
      CoxeterSystem.geometricRepresentation cs (z * w * z⁻¹) (ω s) = -ω (opp cs Set.univ s) := by
    intro s hs
    have e : z * w * z⁻¹ = longest cs Set.univ * (longest cs Set.univ * (z * w * z⁻¹)) := by
      rw [← mul_assoc, Glue.longest_mul_self, one_mul]
    rw [e, Glue.geometricRepresentation_mul_apply, hfixω s hs, longest_fundamentalWeight cs hι hω]
  have hxfix : CoxeterSystem.geometricRepresentation cs (z * w * z⁻¹) (ω t - ω (opp cs Set.univ t)) =
      ω t - ω (opp cs Set.univ t) := by
    rw [map_sub, hw' t ht', hw' _ hιt', hinv t]
    abel
  have hx0 : ω t - ω (opp cs Set.univ t) ≠ 0 := by
    intro h
    have h1 : CoxeterMatrix.geometricForm M (simpleRoot t) (ω t - ω (opp cs Set.univ t)) =
        CoxeterMatrix.geometricForm M (simpleRoot t) 0 := by
      rw [h]
    rw [map_sub, hω', hω', ite_eq_left rfl, ite_eq_right (Ne.symm (hnofix t)), map_zero] at h1
    norm_num at h1
  -- (8) `σ(z⁻¹) x ≠ 0` is fixed by `w`: contradiction with `hfix`
  apply hx0
  have hy : CoxeterSystem.geometricRepresentation cs w
      (CoxeterSystem.geometricRepresentation cs z⁻¹ (ω t - ω (opp cs Set.univ t))) =
      CoxeterSystem.geometricRepresentation cs z⁻¹ (ω t - ω (opp cs Set.univ t)) := by
    conv_rhs => rw [← hxfix]
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply]
  have hy0 := hfix _ hy
  apply Glue.geometricRepresentation_apply_injective cs z⁻¹
  rw [hy0, map_zero]

end F9.EO
