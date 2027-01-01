/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T23S

open F1 F16

/-- `cone(f)`: the nonnegative combinations of the `λ(a)`, `a ∈ f`. -/
def coneF {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {v | ∃ c : (B →₀ ℝ) → ℝ, (∀ a ∈ f, 0 ≤ c a) ∧ v = ∑ a ∈ f, c a • TWU.lamV χ a}

/-- every face lies in a cluster (a maximal face). -/
def OBL1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
    ∀ f ∈ gammaC χ, ∃ C ∈ gammaC χ, f ⊆ C ∧ ∀ C' ∈ gammaC χ, C ⊆ C' → C' = C

/-- every cluster (maximal face) has `n` labels. -/
def OBL2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
    ∀ C ∈ gammaC χ, (∀ C' ∈ gammaC χ, C ⊆ C' → C' = C) → C.card = Fintype.card B

/-- the vectors `λ(a)`, `a ∈ f`, are linearly independent, for every face `f`. -/
def OBL3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
    ∀ f ∈ gammaC χ, LinearIndependent ℝ (fun a : f => TWU.lamV χ (a : B →₀ ℝ))

/-- `cone(f) ∩ cone(g) = cone(f ∩ g)` for all faces `f`, `g`. -/
def OBL4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
    ∀ f ∈ gammaC χ, ∀ g ∈ gammaC χ, coneF χ f ∩ coneF χ g = coneF χ (f ∩ g)

/-- the cones cover `V`. -/
def OBL5 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
    ∀ v : B →₀ ℝ, ∃ f ∈ gammaC χ, v ∈ coneF χ f

/-- the five clauses together. -/
def F1FAN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
    (∀ f ∈ gammaC χ, ∃ C ∈ gammaC χ, f ⊆ C ∧ ∀ C' ∈ gammaC χ, C ⊆ C' → C' = C) ∧
    (∀ C ∈ gammaC χ, (∀ C' ∈ gammaC χ, C ⊆ C' → C' = C) → C.card = Fintype.card B) ∧
    (∀ f ∈ gammaC χ, LinearIndependent ℝ (fun a : f => TWU.lamV χ (a : B →₀ ℝ))) ∧
    (∀ f ∈ gammaC χ, ∀ g ∈ gammaC χ, coneF χ f ∩ coneF χ g = coneF χ (f ∩ g)) ∧
    (∀ v : B →₀ ℝ, ∃ f ∈ gammaC χ, v ∈ coneF χ f)

end P1T23S

namespace P1T23O1

/-- every face lies in a cluster. -/
def UNIT_P1T23O1 : Prop := P1T23S.OBL1

end P1T23O1

namespace HXP1T23O1Aux

end HXP1T23O1Aux

theorem P1T23O1.unitProof_P1T23O1 : P1T23O1.UNIT_P1T23O1 := by
  intro B W _ _ M _ _ cs χ f hf
  obtain ⟨C, hC, hfC, hcard⟩ := (F60.Gamma.gamma_pure cs χ f hf).2
  refine ⟨C, hC, hfC, ?_⟩
  intro C' hC' hsub
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [hcard]
  exact (F60.Gamma.gamma_pure cs χ C' hC').1
