/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P3rf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3R12C

open Classical in
/-- `r_J(w) = (dim Fix(w) + dim Fix(-w) + |J| - |J'| - corr_J(w))/2`, with `corr_J(w) = c` and `J' = B \ J`. -/
noncomputable def rJ {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (J : Finset B) (w : W)
    (c : ℤ) : ℚ :=
  ((Module.finrank ℝ (PRINTBR.fixSp cs w) : ℚ) + (Module.finrank ℝ (P3RF.fixNeg cs w) : ℚ) + (J.card : ℚ) - ((Jᶜ).card : ℚ) - c) / 2

/-- Proposition 1.2 (c) for every finite `W`: `r_J(w) = |J| - p(w) - corr_J(w)/2 = |J| - (ℓ_T(w²) + corr_J(w))/2`, for every value
`c` of `corr_J(w)`. -/
def UNIT_P3R12C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (J : Finset B)
    (w : W) (c : ℤ),
    rJ cs J w c = (J.card : ℚ) - ((P3RF.nonreal cs w / 2 : ℕ) : ℚ) - (c : ℚ) / 2 ∧
    rJ cs J w c = (J.card : ℚ) - ((PRINTBR.reflLen cs (w * w) : ℚ) + c) / 2

end P3R12C

theorem P3R12C.unitProof_P3R12C : P3R12C.UNIT_P3R12C := by
  intro B W _ decEqB M _ _ cs J w c
  clear decEqB
  classical
  have sibling : P3RF.RFA ∧ P3RF.RFB := P3RF.unitProof_P3RF
  have dimensions :
      (Module.finrank ℝ (PRINTBR.fixSp cs w) : ℚ) +
        (Module.finrank ℝ (P3RF.fixNeg cs w) : ℚ) +
        2 * ((P3RF.nonreal cs w / 2 : ℕ) : ℚ) = (Fintype.card B : ℚ) := by
    exact_mod_cast (sibling.1 B W M cs w).2.2.2
  have cardinalities : (J.card : ℚ) + ((Jᶜ).card : ℚ) = (Fintype.card B : ℚ) := by
    exact_mod_cast Finset.card_add_card_compl J
  have reflectionLength :
      (PRINTBR.reflLen cs (w * w) : ℚ) = 2 * ((P3RF.nonreal cs w / 2 : ℕ) : ℚ) := by
    exact_mod_cast (sibling.2 B W M cs w)
  have firstForm :
      P3R12C.rJ cs J w c = (J.card : ℚ) - ((P3RF.nonreal cs w / 2 : ℕ) : ℚ) - (c : ℚ) / 2 := by
    unfold P3R12C.rJ
    linarith only [dimensions, cardinalities]
  exact ⟨firstForm, by linarith only [firstForm, reflectionLength]⟩
