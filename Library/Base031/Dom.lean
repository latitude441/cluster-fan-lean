/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.RootGlue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace Dom

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

section Internal

/-- The set counted by `negCount`: `{β ∈ Φ⁺ : B(β, z) < 0}`. -/
def negSet (cs : CoxeterSystem M W) (z : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {β | β ∈ positiveRoots cs ∧ CoxeterMatrix.geometricForm M β z < 0}

theorem negCount_eq_ncard (cs : CoxeterSystem M W) (z : B →₀ ℝ) :
    negCount cs z = (negSet cs z).ncard := rfl

theorem mem_negSet (cs : CoxeterSystem M W) (z β : B →₀ ℝ) :
    β ∈ negSet cs z ↔ β ∈ positiveRoots cs ∧ CoxeterMatrix.geometricForm M β z < 0 := Iff.rfl

theorem negSet_finite [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) : (negSet cs z).Finite :=
  (RootGlue.positiveRoots_finite cs).subset (fun _ hβ => hβ.1)

/-- `B(α_i, σ(s_i) z) = -B(α_i, z)` (invariance at `s_i`, involution, `σ(s_i) α_i = -α_i`). -/
theorem form_simpleRoot_simple_apply (cs : CoxeterSystem M W) (i : B) (z : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) z) =
      -CoxeterMatrix.geometricForm M (simpleRoot i) z := by
  have h := RootGlue.geometricForm_geometricRepresentation cs (cs.simple i) (simpleRoot i)
    (CoxeterSystem.geometricRepresentation cs (cs.simple i) z)
  rw [RootGlue.simple_apply_simple_apply, RootGlue.geometricRepresentation_simple_simpleRoot,
    LinearMap.map_neg₂] at h
  linarith

/-- `B(σ(s_i) β, z) = B(β, σ(s_i) z)` (invariance at `s_i` and the involution). -/
theorem form_simple_apply_left (cs : CoxeterSystem M W) (i : B) (β z : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs (cs.simple i) β) z =
      CoxeterMatrix.geometricForm M β (CoxeterSystem.geometricRepresentation cs (cs.simple i) z) := by
  have h := RootGlue.geometricForm_geometricRepresentation cs (cs.simple i) β
    (CoxeterSystem.geometricRepresentation cs (cs.simple i) z)
  rw [RootGlue.simple_apply_simple_apply] at h
  exact h

/-- for `B(α_i, z) < 0`,
`negSet (σ(s_i) z) = σ(s_i) '' (negSet z \ {α_i})`. -/
theorem negSet_simple_apply (cs : CoxeterSystem M W) (z : B →₀ ℝ) (i : B)
    (hi : CoxeterMatrix.geometricForm M (simpleRoot i) z < 0) :
    negSet cs (CoxeterSystem.geometricRepresentation cs (cs.simple i) z) =
      CoxeterSystem.geometricRepresentation cs (cs.simple i) '' (negSet cs z \ {simpleRoot i}) := by
  ext γ
  constructor
  · intro hγ
    obtain ⟨hγp, hγz⟩ := (mem_negSet cs _ γ).mp hγ
    have hne : γ ≠ simpleRoot i := by
      intro h
      rw [h, form_simpleRoot_simple_apply] at hγz
      linarith
    obtain ⟨hβp, hβne⟩ := RootGlue.simple_apply_mem_positiveRoots cs i hγp hne
    refine ⟨CoxeterSystem.geometricRepresentation cs (cs.simple i) γ, ?_, ?_⟩
    · rw [Set.mem_sdiff_singleton]
      refine ⟨(mem_negSet cs z _).mpr ⟨hβp, ?_⟩, hβne⟩
      rw [form_simple_apply_left]
      exact hγz
    · exact RootGlue.simple_apply_simple_apply cs i γ
  · rintro ⟨β, hβ, rfl⟩
    rw [Set.mem_sdiff_singleton] at hβ
    obtain ⟨hβs, hβne⟩ := hβ
    obtain ⟨hβp, hβz⟩ := (mem_negSet cs z β).mp hβs
    refine (mem_negSet cs _ _).mpr ⟨(RootGlue.simple_apply_mem_positiveRoots cs i hβp hβne).1, ?_⟩
    rw [form_simple_apply_left, RootGlue.simple_apply_simple_apply]
    exact hβz

end Internal

/-- a legal step lowers `N` by exactly one. -/
theorem negCount_step [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) (i : B)
    (hi : CoxeterMatrix.geometricForm M (simpleRoot i) z < 0) :
    negCount cs (CoxeterSystem.geometricRepresentation cs (cs.simple i) z) + 1 = negCount cs z := by
  have hα : simpleRoot i ∈ negSet cs z :=
    (mem_negSet cs z _).mpr ⟨RootGlue.simpleRoot_mem_positiveRoots cs i, hi⟩
  rw [negCount_eq_ncard cs (CoxeterSystem.geometricRepresentation cs (cs.simple i) z),
    negCount_eq_ncard cs z, negSet_simple_apply cs z i hi,
    Set.ncard_image_of_injective _ (RootGlue.geometricRepresentation_apply_injective cs (cs.simple i))]
  exact Set.ncard_sdiff_singleton_add_one hα (negSet_finite cs z)

/-- `N(z) = 0` iff `z` is dominant. -/
theorem negCount_eq_zero_iff [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) :
    negCount cs z = 0 ↔ ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) z := by
  rw [negCount_eq_ncard, Set.ncard_eq_zero (negSet_finite cs z)]
  constructor
  · intro h i
    by_contra hlt
    have hmem : simpleRoot i ∈ negSet cs z :=
      (mem_negSet cs z _).mpr ⟨RootGlue.simpleRoot_mem_positiveRoots cs i, not_le.mp hlt⟩
    rw [h] at hmem
    exact hmem
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro β hβ
    obtain ⟨hβp, hβz⟩ := (mem_negSet cs z β).mp hβ
    have hnn : 0 ≤ CoxeterMatrix.geometricForm M β z := by
      rw [RootGlue.form_eq_sum]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (((RootGlue.mem_positiveRoots_iff cs β).mp hβp).2 k) (h k)
    exact absurd hβz (not_lt.mpr hnn)

/-- every legal run `l` from `z` has `|l| + N(end) = N(z)`. -/
theorem domRun_length [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) (l : List B)
    (hl : IsDomRun cs z l) : l.length + negCount cs (domEnd cs z l) = negCount cs z := by
  induction l generalizing z with
  | nil =>
    simp only [List.length_nil, domEnd, Nat.zero_add]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := hl
    have h1 := ih (CoxeterSystem.geometricRepresentation cs (cs.simple i) z) hl'
    have h2 := negCount_step cs z i hi
    simp only [domEnd, List.length_cons]
    omega

/-- some legal run of exactly `N(z)` steps ends at a dominant vector. -/
theorem domRun_exists [Finite W] (cs : CoxeterSystem M W) (z : B →₀ ℝ) :
    ∃ l, IsDomRun cs z l ∧ l.length = negCount cs z ∧
      ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) (domEnd cs z l) := by
  suffices h : ∀ (n : ℕ) (z : B →₀ ℝ), negCount cs z = n → ∃ l, IsDomRun cs z l ∧
      l.length = negCount cs z ∧ ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) (domEnd cs z l) from
    h _ z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz
    by_cases hdom : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) z
    · refine ⟨[], trivial, ?_, ?_⟩
      · rw [List.length_nil]
        exact ((negCount_eq_zero_iff cs z).mpr hdom).symm
      · simp only [domEnd]
        exact hdom
    · push Not at hdom
      obtain ⟨i, hi⟩ := hdom
      have hstep := negCount_step cs z i hi
      obtain ⟨l, hl, hlen, hend⟩ :=
        ih (negCount cs (CoxeterSystem.geometricRepresentation cs (cs.simple i) z)) (by omega) _ rfl
      refine ⟨i :: l, ⟨hi, hl⟩, ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · simp only [domEnd]
        exact hend

end Dom

end F31
