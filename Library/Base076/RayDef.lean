/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base076.Basic
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F76.RayDef

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/--  `OnRay` is non-vacuous: every vector lies on its own ray. -/
theorem onRay_refl {U : Type*} [AddCommGroup U] [Module ℝ U] (v : U) : OnRay v v := by
  exact ⟨1, one_pos, (one_smul ℝ v).symm⟩

/--  A real vertex (`sin (xiAngle) = 0`) has its ray in `V × {0}`, equal to `± y_v`. -/
theorem xiRay_of_real {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v : XiVtx B)
    (hv : Real.sin (xiAngle χ k v) = 0) :
    (xiRay χ k v).2 = 0 ∧ ((xiRay χ k v).1 = v.vtx.pt ∨ (xiRay χ k v).1 = -v.vtx.pt) := by
  refine ⟨by simp [xiRay, hv], ?_⟩
  rcases Real.sin_eq_zero_iff_cos_eq.mp hv with h | h
  · exact Or.inl (by simp [xiRay, h])
  · exact Or.inr (by simp [xiRay, h])

/--  (ii)
alone does not give (iii): the signs of the sines are needed (`hph`; the fork: the phase index is in `0 .. h+2`). -/
theorem xiPointed_of_halfSpace (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hph : ∀ F ∈ xiFacets cs χ ω k, ∀ v ∈ F, 0 ≤ Real.sin (xiAngle χ k v))
    (hii : ∀ F ∈ xiFacets cs χ ω k, ∃ ξ : B →₀ ℝ, ∀ v ∈ F, Real.sin (xiAngle χ k v) ≠ 0 →
      0 < CoxeterMatrix.geometricForm M ξ v.vtx.pt) :
    XiPointed cs χ ω k := by
  intro F hF l hl h0 v hv hs
  obtain ⟨ξ, hξ⟩ := hii F hF
  -- pair the dependency with the linear form `B(ξ, ·)` of the half-space
  have h1 : ∑ u ∈ F, (l u * Real.sin (xiAngle χ k u)) * CoxeterMatrix.geometricForm M ξ u.vtx.pt = 0 := by
    have h2 := congrArg (CoxeterMatrix.geometricForm M ξ) h0
    rw [map_sum, map_zero] at h2
    simpa only [map_smul, smul_eq_mul] using h2
  -- every term is nonnegative: `l ≥ 0`, `sin ≥ 0` (the phase range), `B(ξ, y) > 0` where `sin ≠ 0`
  have hnn : ∀ u ∈ F, 0 ≤ (l u * Real.sin (xiAngle χ k u)) * CoxeterMatrix.geometricForm M ξ u.vtx.pt := by
    intro u hu
    by_cases hsu : Real.sin (xiAngle χ k u) = 0
    · rw [hsu, mul_zero, zero_mul]
    · exact mul_nonneg (mul_nonneg (hl u hu) (hph F hF u hu)) (le_of_lt (hξ u hu hsu))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1 v hv
  have hB : 0 < CoxeterMatrix.geometricForm M ξ v.vtx.pt := hξ v hv hs
  rcases mul_eq_zero.mp hterm with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' hs
  · exact absurd h (ne_of_gt hB)

end Statements

end F76.RayDef
