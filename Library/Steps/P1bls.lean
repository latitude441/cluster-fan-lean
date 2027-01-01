/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1blk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1BLS

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- Full complex: `W_<τ> = u W_D u⁻¹` for the base face `τ = [D, u]` of the block `B(C, uG)`. -/
def STABF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), IsCl χ m C →
        ∀ w : W, (∀ x ∈ Submodule.span ℝ (((pf χ (Dset χ m ρ C) u).image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)),
            CoxeterSystem.geometricRepresentation cs w x = x) ↔
          ∃ g ∈ P1C53B.WF cs χ (Dset χ m ρ C), w = u * g * u⁻¹

/-- Positive complex (original point model, `D = H⁻¹ D'(HC)`): the same. -/
def STABP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ,
      IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
        ∀ w : W, (∀ x ∈ Submodule.span ℝ (((pf χ (P1BLK.Dpos χ m ρ' C) u).image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)),
            CoxeterSystem.geometricRepresentation cs w x = x) ↔
          ∃ g ∈ P1C53B.WF cs χ (P1BLK.Dpos χ m ρ' C), w = u * g * u⁻¹

/-- the group of a block is the pointwise stabiliser of the span of its base face, both complexes. -/
def UNIT_P1BLS : Prop := STABF ∧ STABP

end P1BLS

namespace HXP1BLSAux

open F1 F16 FUSS P1OF
open F16.Glue (geometricRepresentation_mul_apply geometricRepresentation_inv_apply_apply)

attribute [local instance] FUSS.FussVtx.linearOrder

section

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "σ" => CoxeterSystem.geometricRepresentation cs

theorem span_stabilizer_pf (χ : Bicolouring cs) (D : Finset ((B →₀ ℝ) × ℕ)) (u w : W) :
    (∀ x ∈ Submodule.span ℝ (((pf χ D u).image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)),
        σ w x = x) ↔
      ∃ g ∈ P1C53B.WF cs χ D, w = u * g * u⁻¹ := by
  let points : Set (B →₀ ℝ) := ((pf χ D u).image FussVtx.pt : Finset (B →₀ ℝ))
  change (∀ x ∈ Submodule.span ℝ points, σ w x = x) ↔ _
  classical
  have mem_points (x : B →₀ ℝ) : x ∈ points ↔ ∃ a ∈ D, σ u (lamL χ a) = x := by
    simp only [points, Finset.mem_coe, pf, Finset.image_image, P1FCP.mem_image_any]
    rfl
  have mem_stabilizer (g : W) :
      g ∈ P1C53B.WF cs χ D ↔ ∀ a ∈ D, σ g (lamL χ a) = lamL χ a := by
    simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]
  have fixes_generators : (∀ x ∈ Submodule.span ℝ points, σ w x = x) ↔
      ∀ a ∈ D, σ w (σ u (lamL χ a)) = σ u (lamL χ a) := by
    constructor
    · intro h a ha
      exact h _ (Submodule.subset_span ((mem_points _).2 ⟨a, ha, rfl⟩))
    · intro h x hx
      refine Submodule.span_induction (p := fun y _ => σ w y = y) ?_ ?_ ?_ ?_ hx
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := (mem_points y).1 hy
        exact h a ha
      · exact map_zero (σ w)
      · intro y z _ _ hy hz
        rw [map_add, hy, hz]
      · intro r y _ hy
        rw [map_smul, hy]
  rw [fixes_generators]
  constructor
  · intro h
    refine ⟨u⁻¹ * w * u, (mem_stabilizer _).2 ?_, ?_⟩
    · intro a ha
      simp only [geometricRepresentation_mul_apply, h a ha, geometricRepresentation_inv_apply_apply]
    · rw [← mul_assoc u (u⁻¹ * w) u, mul_inv_cancel_left, mul_inv_cancel_right]
  · rintro ⟨g, hg, rfl⟩ a ha
    simp only [geometricRepresentation_mul_apply, geometricRepresentation_inv_apply_apply,
      (mem_stabilizer g).1 hg a ha]

end

end HXP1BLSAux

theorem P1BLS.unitProof_P1BLS : P1BLS.UNIT_P1BLS := by
  change P1BLS.STABF ∧ P1BLS.STABP
  constructor
  · intro B W _ _ M _ _ cs _ χ m _ ρ _ C u _ w
    exact HXP1BLSAux.span_stabilizer_pf χ (P1OF.Dset χ m ρ C) u w
  · intro B W _ _ M _ _ cs _ χ m _ ρ' _ C u _ w
    exact HXP1BLSAux.span_stabilizer_pf χ (P1BLK.Dpos χ m ρ' C) u w
