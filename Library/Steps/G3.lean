/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G3

open F26

/-- `Φ_S = {γ ∈ Φ : (γ, λ_b) = 0 for all b ∈ S}`, for the pair with `J` = the colour class `e`; -/
def PhiS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0}

/--
(a) For basic roots `γ ≠ γ⁻` of the plane `Φ_T` there are labels `b, b'` such that `T ∪ {b}` and `T ∪ {b'}` are cluster
faces with `n - 1` labels, `(γ, λ_b) = (γ, λ_b') = 0` and `(γ⁻, λ_b) < 0 < (γ⁻, λ_b')`. -/
def UNIT_G3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)),
      2 ≤ Fintype.card B → T ∈ F16.gammaC (Glue.toF16 χ) → T.card = Fintype.card B - 2 →
        (∀ γ γm : B →₀ ℝ, G1.IsBasic cs (PhiS χ e T) γ → G1.IsBasic cs (PhiS χ e T) γm → γm ≠ γ →
          ∃ b b' : B →₀ ℝ,
            insert b T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b T).card = Fintype.card B - 1 ∧
            insert b' T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b' T).card = Fintype.card B - 1 ∧
            E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 ∧ E1.formP M γ (E1.lamP (Glue.toF16 χ) e b') = 0 ∧
            E1.formP M γm (E1.lamP (Glue.toF16 χ) e b) < 0 ∧ 0 < E1.formP M γm (E1.lamP (Glue.toF16 χ) e b')) ∧
        (∀ γ β₁ : B →₀ ℝ, G1.IsNonBasic cs (PhiS χ e T) γ → G2.IsFirst χ e (PhiS χ e T) β₁ →
          ∃ b : B →₀ ℝ,
            insert b T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b T).card = Fintype.card B - 1 ∧
            E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 ∧
            E1.formP M β₁ (E1.lamP (Glue.toF16 χ) e b) < 0)

end G3
