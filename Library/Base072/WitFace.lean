/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base072.Wit

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F72.WitFace

open F1 F16 F72.Wit

/-- `σ(w) α_i ∈ Φ_{≥-1}` when it is nonnegative (the definition of `aPos`). -/
theorem rep_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : IsNonneg (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) :
    F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ aPos cs := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  unfold aPos
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(w, i), Finset.mem_univ _, rfl⟩, h⟩)

/-- `α₀ ∈ Φ_{≥-1}` on `A₂`. -/
theorem alpha0_mem_aPos [Finite (CoxeterMatrix.A 2).Group] :
    simpleRoot 0 ∈ aPos (CoxeterMatrix.A 2).toCoxeterSystem := by
  have h := rep_mem_aPos (CoxeterMatrix.A 2).toCoxeterSystem 1 0 (by
    intro i
    rw [F16.Glue.geometricRepresentation_one_apply]
    fin_cases i <;> simp [simpleRoot])
  rwa [F16.Glue.geometricRepresentation_one_apply] at h

/-- `α₀ + α₁ = σ(s₀) α₁ ∈ Φ_{≥-1}` on `A₂`. -/
theorem sum_mem_aPos [Finite (CoxeterMatrix.A 2).Group] :
    simpleRoot 0 + simpleRoot 1 ∈ aPos (CoxeterMatrix.A 2).toCoxeterSystem := by
  have h := rep_mem_aPos (CoxeterMatrix.A 2).toCoxeterSystem ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) 1 (by
    rw [sA2_0_alpha1]
    intro i
    fin_cases i <;> simp [simpleRoot])
  rwa [sA2_0_alpha1] at h

/-- `R α₀ = c α₀ = α₁` (node `0` black). -/
theorem RA2_alpha0 : Rphi χA2 (simpleRoot 0) = simpleRoot 1 := by
  have c1 : ¬ ∃ i, χA2.colour i = false ∧ simpleRoot (0 : Fin 2) = simpleRoot i := by
    rintro ⟨i, hi, he⟩
    have h0 := congrArg (fun v : Fin 2 →₀ ℝ => v 0) he
    fin_cases i
    · simp [χA2] at hi
    · simp [simpleRoot] at h0
  have c2 : ¬ ∃ i, χA2.colour i = true ∧ simpleRoot (0 : Fin 2) = -simpleRoot i := by
    rintro ⟨i, -, he⟩
    have h0 := congrArg (fun v : Fin 2 →₀ ℝ => v 0) he
    fin_cases i <;> norm_num [simpleRoot] at h0
  unfold Rphi
  rw [if_neg c1, if_neg c2, cA2_apply, sA2_1_alpha0, map_add, sA2_self, sA2_0_alpha1]
  abel

/-- `R α₁ = -α₁` (node `1` white). -/
theorem RA2_alpha1 : Rphi χA2 (simpleRoot 1) = -simpleRoot 1 := by
  unfold Rphi
  rw [if_pos ⟨1, rfl, rfl⟩]

/-- `R(-α₀) = α₀` (node `0` black). -/
theorem RA2_neg_alpha0 : Rphi χA2 (-simpleRoot 0) = simpleRoot 0 := by
  have c1 : ¬ ∃ i, χA2.colour i = false ∧ -simpleRoot (0 : Fin 2) = simpleRoot i := by
    rintro ⟨i, -, he⟩
    have h0 := congrArg (fun v : Fin 2 →₀ ℝ => v 0) he
    fin_cases i <;> norm_num [simpleRoot] at h0
  unfold Rphi
  rw [if_neg c1, if_pos ⟨0, rfl, rfl⟩, neg_neg]

/-- `R(-α₁) = c(-α₁) = α₀ + α₁`. -/
theorem RA2_neg_alpha1 : Rphi χA2 (-simpleRoot 1) = simpleRoot 0 + simpleRoot 1 := by
  have c1 : ¬ ∃ i, χA2.colour i = false ∧ -simpleRoot (1 : Fin 2) = simpleRoot i := by
    rintro ⟨i, -, he⟩
    have h1 := congrArg (fun v : Fin 2 →₀ ℝ => v 1) he
    fin_cases i <;> norm_num [simpleRoot] at h1
  have c2 : ¬ ∃ i, χA2.colour i = true ∧ -simpleRoot (1 : Fin 2) = -simpleRoot i := by
    rintro ⟨i, hi, he⟩
    have h1 := congrArg (fun v : Fin 2 →₀ ℝ => v 1) he
    fin_cases i
    · norm_num [simpleRoot] at h1
    · simp [χA2] at hi
  unfold Rphi
  rw [if_neg c1, if_neg c2, cA2_apply, map_neg, sA2_self, neg_neg, sA2_0_alpha1]

/-- `R(α₀ + α₁) = c(α₀ + α₁) = -α₀`. -/
theorem RA2_sum : Rphi χA2 (simpleRoot 0 + simpleRoot 1) = -simpleRoot 0 := by
  have c1 : ¬ ∃ i, χA2.colour i = false ∧ simpleRoot (0 : Fin 2) + simpleRoot 1 = simpleRoot i := by
    rintro ⟨i, -, he⟩
    have h0 := congrArg (fun v : Fin 2 →₀ ℝ => v 0) he
    have h1 := congrArg (fun v : Fin 2 →₀ ℝ => v 1) he
    fin_cases i
    · norm_num [simpleRoot] at h1
    · norm_num [simpleRoot] at h0
  have c2 : ¬ ∃ i, χA2.colour i = true ∧ simpleRoot (0 : Fin 2) + simpleRoot 1 = -simpleRoot i := by
    rintro ⟨i, -, he⟩
    have h0 := congrArg (fun v : Fin 2 →₀ ℝ => v 0) he
    have h1 := congrArg (fun v : Fin 2 →₀ ℝ => v 1) he
    fin_cases i
    · norm_num [simpleRoot] at h0
    · norm_num [simpleRoot] at h1
  unfold Rphi
  rw [if_neg c1, if_neg c2, cA2_apply, map_add, sA2_1_alpha0, sA2_self, add_neg_cancel_right, sA2_self]

/-- `α₀ ∥ α₀ + α₁`: `R² α₀ = R α₁ = -α₁` and `R²(α₀ + α₁) = R(-α₀) = α₀` has `α₁`-coordinate `0`. -/
theorem compat_A2_01 : Compat χA2 (simpleRoot 0) (simpleRoot 0 + simpleRoot 1) :=
  ⟨2, 1, by
    show Rphi χA2 (Rphi χA2 (simpleRoot 0)) = -simpleRoot 1
    rw [RA2_alpha0, RA2_alpha1], by
    show (Rphi χA2 (Rphi χA2 (simpleRoot 0 + simpleRoot 1))) 1 = 0
    rw [RA2_sum, RA2_neg_alpha0]
    simp [simpleRoot]⟩

/-- `α₀ + α₁ ∥ α₀`: `R(α₀ + α₁) = -α₀` and `R α₀ = α₁` has `α₀`-coordinate `0`. -/
theorem compat_A2_10 : Compat χA2 (simpleRoot 0 + simpleRoot 1) (simpleRoot 0) :=
  ⟨1, 0, by
    show Rphi χA2 (simpleRoot 0 + simpleRoot 1) = -simpleRoot 0
    exact RA2_sum, by
    show (Rphi χA2 (simpleRoot 0)) 0 = 0
    rw [RA2_alpha0]
    simp [simpleRoot]⟩

/--
on `A₂` with node `0` black, `{α₀, α₀ + α₁}` is a face of `Γ` with `α₀ ∈ Π^(1)`, `α₀ + α₁ ∈ Π^(2)` and `2 ≤ h`. -/
theorem wit_face_A2 [Finite (CoxeterMatrix.A 2).Group] :
    ∃ χ : Bicolouring (CoxeterMatrix.A 2).toCoxeterSystem, χ.colour 0 = true ∧
      ({simpleRoot 0, simpleRoot 0 + simpleRoot 1} : Finset (Fin 2 →₀ ℝ)) ∈ gammaC χ ∧
      simpleRoot 0 ∈ lev χ 1 ∧ simpleRoot 0 + simpleRoot 1 ∈ lev χ 2 ∧ 2 ≤ χ.order := by
  refine ⟨χA2, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact alpha0_mem_aPos
      · exact sum_mem_aPos
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact compat_A2_01
      · exact compat_A2_10
      · exact absurd rfl hab
  · exact (F72.Prim.mem_lev_one χA2 _).mpr ⟨0, rfl, rfl⟩
  · exact (F72.Prim.mem_lev_two χA2 _).mpr ⟨1, rfl, RA2_neg_alpha1.symm⟩
  · have hc1 : χA2.prod true * χA2.prod false ≠ 1 := by
      intro h
      have h2 := congrArg (fun w => F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem w
        (simpleRoot 1)) h
      simp only [F16.Glue.geometricRepresentation_one_apply] at h2
      rw [cA2_apply, sA2_self, map_neg, sA2_0_alpha1] at h2
      have h3 := congrArg (fun v : Fin 2 →₀ ℝ => v 0) h2
      norm_num [simpleRoot] at h3
    have hpos : 0 < χA2.order := orderOf_pos _
    have hne1 : χA2.order ≠ 1 := fun h => hc1 (orderOf_eq_one_iff.mp h)
    omega

end F72.WitFace
