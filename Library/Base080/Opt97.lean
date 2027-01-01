/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Basic
public import Library.Tools097.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.Opt97

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

-- the same local instances here make every `DecidableEq` below the one their terms carry.
attribute [local instance] F74.XiVtx.linearOrder HXT97.XiVtx.linearOrder

section Transport

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def toF (v : HXT97.XiVtx B) : F74.XiVtx B :=
  ⟨v.half, v.vtx⟩

theorem toF_mk (b : Bool) (x : CPFVtx B) : toF (HXT97.XiVtx.mk b x) = F74.XiVtx.mk b x :=
  rfl

/-- The angle of a vertex is the same across `toF` (equal by unfolding). -/
theorem xiAngle_toF [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : HXT97.XiVtx B) :
    F74.xiAngle χ k (toF v) = HXT97.xiAngle χ k v :=
  rfl

/-- The ray of a vertex is the same across `toF` (equal by unfolding). -/
theorem xiRay_toF [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : HXT97.XiVtx B) :
    F74.xiRay χ k (toF v) = HXT97.xiRay χ k v :=
  rfl

open Classical in
/-- every facet of the library's `Ξ(W)` is the `toF`-image of a facet of the solution's copy. -/
theorem exists_xiFacets_toF [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {F : Finset (F74.XiVtx B)}
    (hF : F ∈ F74.xiFacets cs χ ω k) :
    ∃ F' ∈ HXT97.xiFacets cs χ ω k, F = F'.image toF := by
  unfold F74.xiFacets at hF
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hF
  unfold HXT97.xiFacets
  refine ⟨_, Finset.mem_image.2 ⟨p, ?_, rfl⟩, ?_⟩
  · rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨HXT97.XiVtx.mk false a, Or.inl ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨HXT97.XiVtx.mk true a, Or.inr ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨y, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩

end Transport

theorem hx97 : F78.HX97 := by
  unfold F78.HX97 F78.T97_xiRealPairs
  intro B W _ M _ _ _ cs hirr χ ω hω k hDEC hSPEC hEQ hADJ
  have H := HXT97.xiRealPairs cs hirr χ hω k hDEC hSPEC hEQ hADJ
  intro F hF u hu v hv hsu hsv
  obtain ⟨F', hF', rfl⟩ := exists_xiFacets_toF cs χ ω k hF
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
  exact H F' hF' u' hu' v' hv' hsu hsv

end F80.Opt97
