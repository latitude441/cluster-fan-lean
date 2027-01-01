/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Printbr
public import Library.Base009.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CARTER

/-- Carter's lemma for every finite Coxeter system in its geometric representation: (2) reflection length + dimension of the fixed space = rank; (3) a
product of `k` reflections has reflection length `k` iff their positive roots are linearly independent. -/
def UNIT_CARTER : Prop :=
  PRINTBR.CARTER ∧
  (∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W),
    PRINTBR.reflLen cs w + Module.finrank ℝ (PRINTBR.fixSp cs w) = Fintype.card B) ∧
  (∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (k : ℕ)
      (t : Fin k → W) (β : Fin k → B →₀ ℝ), (∀ j, F9.IsPosRootOf cs (t j) (β j)) →
    (PRINTBR.reflLen cs (List.ofFn t).prod = k ↔ LinearIndependent ℝ β))

end CARTER

theorem CARTER.unitProof_CARTER : CARTER.UNIT_CARTER := by
  refine ⟨?_, ?_, ?_⟩
  · intro B W _ M _ _ cs w
    exact F9.carter_reflLength cs w
  · intro B W _ M _ _ cs w
    exact F9.carter_reflLength_add_finrank_ker cs w
  · intro B W _ M _ _ cs k t β hβ
    exact F9.carter_reduced_iff_linearIndependent cs t β hβ
