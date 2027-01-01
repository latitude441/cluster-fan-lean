/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

namespace NoFix

section NoFixInternal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- a fixed vector of `σ(s_{l_1} ⋯ s_{l_r})` is orthogonal to every `α_j`, `j ∈ l`. -/
theorem noFix_aux (cs : CoxeterSystem M W) : ∀ (l : List B), l.Nodup → ∀ v : B →₀ ℝ,
    CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v = v →
      ∀ j ∈ l, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
  intro l
  induction l with
  | nil =>
    intro _ v _ j hj
    exact absurd hj List.not_mem_nil
  | cons j l' ih =>
    intro hl v hv
    have hjl' : j ∉ l' := (List.nodup_cons.mp hl).1
    have hl' : l'.Nodup := (List.nodup_cons.mp hl).2
    rw [List.map_cons, List.prod_cons, Glue.geometricRepresentation_mul_apply] at hv
    -- hv : σ(s_j) (σ(P') v) = v, so σ(P') v = σ(s_j) v
    have h1 : CoxeterSystem.geometricRepresentation cs (l'.map cs.simple).prod v =
        CoxeterSystem.geometricRepresentation cs (cs.simple j) v := by
      have h := congrArg (CoxeterSystem.geometricRepresentation cs (cs.simple j)) hv
      rwa [Glue.simple_apply_simple_apply] at h
    -- the `j`-coordinate: `P'` is a word in the letters of `l'`, which avoid `j`
    have h2 : CoxeterSystem.geometricRepresentation cs (l'.map cs.simple).prod v j = v j :=
      Glue.wordProd_apply_apply_of_notMem cs (J := {k | k ∈ l'}) hjl' l' (fun k hk => hk) v
    have h3 := Glue.simple_apply_apply_self cs j v
    have hB : CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
      rw [h1] at h2
      rw [h2] at h3
      linarith
    have hsj : CoxeterSystem.geometricRepresentation cs (cs.simple j) v = v := by
      rw [Glue.geometricRepresentation_simple_apply, hB, mul_zero, zero_smul, sub_zero]
    have hP : CoxeterSystem.geometricRepresentation cs (l'.map cs.simple).prod v = v := h1.trans hsj
    intro k hk
    rcases List.mem_cons.mp hk with hkj | hk'
    · rw [hkj]
      exact hB
    · exact ih hl' v hP k hk'

end NoFixInternal

section WalkDropInternal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- A colour-class product on a fundamental weight: `σ(c_b) ω_t = ω_t - [colour t = b] 2 α_t` (Glue.prod_apply with
`B(α_i, ω_t) = [i = t]`). -/
theorem prod_apply_fundamentalWeight [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (b : Bool) (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω t) =
      ω t - (if χ.colour t = b then (2 : ℝ) • simpleRoot t else 0) := by
  rw [Glue.prod_apply]
  congr 1
  by_cases h : χ.colour t = b
  · rw [ite_eq_left h, Finset.sum_eq_single t]
    · rw [hω t t, ite_eq_left rfl, mul_one]
    · intro i _ hit
      rw [hω t i, ite_eq_right hit, mul_zero, zero_smul]
    · intro ht
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩) ht
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hit : i ≠ t := by
      rintro rfl
      exact h (Finset.mem_filter.mp hi).2
    rw [hω t i, ite_eq_right hit, mul_zero, zero_smul]

/-- `σ(c) ω_t = ω_t - 2 ζ_t`. -/
theorem walkDrop_one [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (ω t) =
        ω t - (2 : ℝ) • (if χ.colour t = true then simpleRoot t
          else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) := by
  have hb := prod_apply_fundamentalWeight cs χ hω true t
  have hw := prod_apply_fundamentalWeight cs χ hω false t
  rw [Glue.geometricRepresentation_mul_apply, hw]
  cases h : χ.colour t
  · -- `t` white: `σ(c_w) ω_t = ω_t - 2 α_t`, `σ(c_b) ω_t = ω_t`
    rw [h] at hb
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, map_sub, map_smul, hb,
      ite_eq_right Bool.false_ne_true, sub_zero]
  · -- `t` black: `σ(c_w) ω_t = ω_t`, `σ(c_b) ω_t = ω_t - 2 α_t`
    rw [h] at hb
    rw [ite_eq_right Bool.false_ne_true.symm, sub_zero, hb, ite_eq_left rfl, ite_eq_left rfl]

end WalkDropInternal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- s_k
(simple reflections of C', alpha_1..alpha_k independent) fixes v ..., then s_1 v - v = s_2 .. s_k v - v lies in
R alpha_1 n span(alpha_2..alpha_k) = 0, so s_1 v = v and s_2 .. s_k v = v; by induction v is orthogonal to every
alpha_j", for every Coxeter system and every word `l` of pairwise distinct letters (no `v ∈ V_{C'}` needed for
this conclusion): if `σ(s_{l_1} ⋯ s_{l_r})` fixes `v`, then `B(α_j, v) = 0` for every letter `j` of `l`. -/
theorem noFix (cs : CoxeterSystem M W) (l : List B) (hl : l.Nodup) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v = v) :
    ∀ j ∈ l, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
  exact noFix_aux cs l hl v hv

/-- v is orthogonal to every alpha_j,
j in C', so v = 0", for `v ∈ V_{C'}`: for finite `W`, a vector supported on the letters of a word `l` of pairwise
distinct letters and fixed by `σ(s_{l_1} ⋯ s_{l_r})` is `0`. -/
theorem noFix_eq_zero [Finite W] (cs : CoxeterSystem M W) (l : List B) (hl : l.Nodup) (v : B →₀ ℝ)
    (hvl : ∀ k, v k ≠ 0 → k ∈ l) (hv : CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v = v) :
    v = 0 := by
  exact Glue.eq_zero_of_support_of_labels cs (J := {k | k ∈ l}) hvl (fun j hj => noFix cs l hl v hv j hj)

/-- `m ∈ Z`.
For every Coxeter system with fundamental weights and every bicolouring. -/
theorem walkDrop [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (ω t) =
        ω t - (2 : ℝ) • (if χ.colour t = true then simpleRoot t
          else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) ∧
      ∀ m : ℤ, CoxeterMatrix.geometricForm M (ω t)
            (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)) -
          CoxeterMatrix.geometricForm M (ω t)
            (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1)) (ω t)) =
        2 * CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m)
          (if χ.colour t = true then simpleRoot t
            else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) t := by
  have h1 := walkDrop_one cs χ hω t
  refine ⟨h1, fun m => ?_⟩
  rw [zpow_add_one, Glue.geometricRepresentation_mul_apply cs ((χ.prod true * χ.prod false) ^ m)
    (χ.prod true * χ.prod false) (ω t), h1, map_sub, map_smul, map_sub, map_smul]
  simp only [Glue.fundamentalWeight_form hω t, smul_eq_mul]
  ring

end Exports

end NoFix

end F29
