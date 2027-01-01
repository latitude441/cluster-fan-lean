/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base060.Gamma

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F1AB

open F16

open Classical in
/-- a set of pairwise compatible labels is contained in a cluster face with
`n = |B|` labels (a cluster); (b) every cluster face with `n - 1` labels is contained in exactly two clusters. -/
def UNIT_F1AB : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
    (∀ S ∈ gammaC χ, ∃ T ∈ gammaC χ, S ⊆ T ∧ T.card = Fintype.card B) ∧
    (∀ S ∈ gammaC χ, S.card + 1 = Fintype.card B →
      ((gammaC χ).filter (fun T => S ⊆ T ∧ T.card = Fintype.card B)).card = 2)

end F1AB

theorem F1AB.unitProof_F1AB : F1AB.UNIT_F1AB := by
  intro B W _ M _ _ cs χ
  exact ⟨fun S hS => (F60.Gamma.gamma_pure cs χ S hS).2, F60.Gamma.gamma_ridge2 cs χ⟩
