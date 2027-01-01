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

namespace F76.RealPoint

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

open Classical in

theorem xi_real_point (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hC3 : XiPointed cs χ ω k)
    {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) {x : (B →₀ ℝ) × (B →₀ ℝ)}
    (hx : x ∈ coneOf (xiRay χ k) F) (hre : x.2 = 0) :
    x ∈ coneOf (xiRay χ k) (F.filter (fun v => Real.sin (xiAngle χ k v) = 0)) := by
  obtain ⟨l, hl, rfl⟩ := hx
  -- the second coordinate of `x = ∑ l v • xiRay v` is the sine-weighted sum of the labels
  have h2 : ∑ v ∈ F, (l v * Real.sin (xiAngle χ k v)) • v.vtx.pt = 0 := by
    calc ∑ v ∈ F, (l v * Real.sin (xiAngle χ k v)) • v.vtx.pt
        = (∑ a ∈ F, l a • xiRay χ k a).2 := by
          rw [Prod.snd_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [xiRay, Prod.smul_snd, smul_smul]
      _ = 0 := hre

  have hz := hC3 F hF l hl h2
  refine ⟨l, fun v hv => hl v (Finset.mem_filter.mp hv).1, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  split_ifs with h
  all_goals (try rfl)
  all_goals (rw [hz v hv h, zero_smul])

end Statements

end F76.RealPoint
