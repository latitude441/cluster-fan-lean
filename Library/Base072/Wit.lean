/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base072.Prim
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F72.Wit

open F1 F16

/-- `A₂` with node `0` black and node `1` white. -/
def χA2 : Bicolouring (CoxeterMatrix.A 2).toCoxeterSystem where
  colour := fun i => decide (i = 0)
  comm := fun i j h => by
    fin_cases i <;> fin_cases j
    · exact Commute.refl _
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact Commute.refl _

theorem χA2_colour0 : χA2.colour 0 = true := rfl

theorem χA2_colour1 : χA2.colour 1 = false := rfl

/-- `prodOn` through a rewriting of its filtered index set. -/
theorem prodOn_eq {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (J : Finset B) (b : Bool) (s : Finset B) (hs : J.filter (fun i => χ.colour i = b) = s) (comm) :
    prodOn cs χ J b = s.noncommProd cs.simple comm := by
  unfold prodOn
  exact Finset.noncommProd_congr hs (fun _ _ => rfl) _

/-- `c_b = s₀` on `A₂`. -/
theorem prodA2_true : χA2.prod true = (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 := by
  unfold Bicolouring.prod
  exact (Finset.noncommProd_congr (s₂ := {0}) (by ext i; fin_cases i <;> simp [χA2]) (fun _ _ => rfl) _).trans
    (Finset.noncommProd_singleton _ _)

/-- `c_w = s₁` on `A₂`. -/
theorem prodA2_false : χA2.prod false = (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 := by
  unfold Bicolouring.prod
  exact (Finset.noncommProd_congr (s₂ := {1}) (by ext i; fin_cases i <;> simp [χA2]) (fun _ _ => rfl) _).trans
    (Finset.noncommProd_singleton _ _)

/-- `B(α_i, α_j) = -1/2` for `i ≠ j` on `A₂`. -/
theorem formA2_ne {i j : Fin 2} (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 2) (simpleRoot i) (simpleRoot j) = -(1 / 2) := by
  have hM : (CoxeterMatrix.A 2) i j = 3 := by
    fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.A]
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
  norm_num [Real.cos_pi_div_three]

/-- `σ(s₀) α₁ = α₀ + α₁` on `A₂`. -/
theorem sA2_0_alpha1 :
    F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) (simpleRoot 1) = simpleRoot 0 + simpleRoot 1 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, formA2_ne (i := 0) (j := 1) (by decide)]
  ext k
  fin_cases k <;> simp [simpleRoot]

/-- `σ(s₁) α₀ = α₀ + α₁` on `A₂`. -/
theorem sA2_1_alpha0 :
    F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1) (simpleRoot 0) = simpleRoot 0 + simpleRoot 1 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, formA2_ne (i := 1) (j := 0) (by decide)]
  ext k
  fin_cases k <;> simp [simpleRoot]

/-- `σ(s_i) α_i = -α_i` on `A₂`. -/
theorem sA2_self (i : Fin 2) :
    F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple i) (simpleRoot i) = -simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_simpleRoot _ i

/-- `σ(c) v = σ(s₀) (σ(s₁) v)` on `A₂`. -/
theorem cA2_apply (v : Fin 2 →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem (χA2.prod true * χA2.prod false) v =
      F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
        ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0)
        (F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
          ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1) v) := by
  rw [prodA2_true, prodA2_false, F16.Glue.geometricRepresentation_mul_apply]

/-- on `A₂` with node `0` black, `prodOn {0} true = s₀` and `prodOn {0} false = 1`. -/
theorem wit_prodOn_A2 :
    ∃ χ : Bicolouring (CoxeterMatrix.A 2).toCoxeterSystem, χ.colour 0 = true ∧
      prodOn (CoxeterMatrix.A 2).toCoxeterSystem χ {0} true = (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 ∧
      prodOn (CoxeterMatrix.A 2).toCoxeterSystem χ {0} false = 1 :=
  ⟨χA2, rfl,
    (prodOn_eq _ χA2 {0} true {0} (by ext i; fin_cases i <;> simp [χA2]) _).trans (Finset.noncommProd_singleton _ _),
    (prodOn_eq _ χA2 {0} false ∅ (by ext i; fin_cases i <;> simp [χA2]) (by simp)).trans (Finset.noncommProd_empty _ _)⟩

/-- on `A₂` with node `0` black, `ρ₀ = α₀` and `ρ₁ = s₀ α₁ = α₀ + α₁`. -/
theorem wit_rhoLev_A2 :
    ∃ χ : Bicolouring (CoxeterMatrix.A 2).toCoxeterSystem, χ.colour 0 = true ∧ χ.colour 1 = false ∧
      rhoLev χ 0 = simpleRoot 0 ∧ rhoLev χ 1 = simpleRoot 0 + simpleRoot 1 := by
  refine ⟨χA2, rfl, rfl, ?_, ?_⟩
  · unfold rhoLev
    rw [if_pos χA2_colour0]
  · unfold rhoLev
    rw [if_neg (by simp [χA2_colour1]), prodA2_true]
    exact sA2_0_alpha1

end F72.Wit
