/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1c53b
public import Library.Steps.P1t51brs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L24W

open F1 F16 FUSS P1OF

/-- **Lemma 2.4 of the earlier paper on shellings, the representative clause**: `[f, w] = [f, w']` iff `w⁻¹ w' ∈ W_f`, and
`[f, w] ⊆ [g, w']` iff `f ⊆ g` and `w⁻¹ w' ∈ W_f` (inclusion of labels and reverse inclusion of cosets `w' W_g ⊆ w W_f`). -/
def L24W : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f g : Finset ((B →₀ ℝ) × ℕ)) (w w' : W),
      (pf χ f w = pf χ f w' ↔ w⁻¹ * w' ∈ P1C53B.WF cs χ f) ∧
      (pf χ f w ⊆ pf χ g w' ↔ f ⊆ g ∧ w⁻¹ * w' ∈ P1C53B.WF cs χ f)

def UNIT_P1L24W : Prop := L24W

end P1L24W

open F1 F16 FUSS P1OF in
theorem P1L24W.unitProof_P1L24W : P1L24W.UNIT_P1L24W := by
  classical
  intro B W _ _ M _ _ cs χ f g w w'
  have key : ∀ x : B →₀ ℝ, (CoxeterSystem.geometricRepresentation cs (w⁻¹ * w') x = x ↔
      CoxeterSystem.geometricRepresentation cs w' x = CoxeterSystem.geometricRepresentation cs w x) := by
    intro x
    rw [map_mul, Module.End.mul_apply]
    constructor
    · intro h
      have h2 := congrArg (CoxeterSystem.geometricRepresentation cs w) h
      rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h2
    · intro h
      rw [h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hW : w⁻¹ * w' ∈ P1C53B.WF cs χ f ↔
      ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs w' (lamL χ a) =
        CoxeterSystem.geometricRepresentation cs w (lamL χ a) := by
    unfold P1C53B.WF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall₂_congr fun a _ => key _
  refine ⟨?_, ?_⟩
  · rw [hW]
    constructor
    · intro h
      exact ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f w w').1 h.le).2
    · intro h
      apply le_antisymm
      · exact (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f w w').2 ⟨le_rfl, h⟩
      · exact (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f w' w).2 ⟨le_rfl, fun a ha => (h a ha).symm⟩
  · rw [hW]
    exact HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f g w w'
