/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base079.Indep
public import Library.Base079.SepMinus
public import Library.Base079.SepPlus

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F79.U3Main

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY ClusterSpans)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiUnfolded_of_parts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hI : ∀ c ∈ facets (Xi cs χ ω k), LinearIndependent ℝ (fun a : c => xiRay χ k (a : XiVtx B)))
    (hSM : ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, a.half = true → ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
        ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0)
    (hSP : ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, a.half = false → ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
        ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0) :
    XiUnfolded cs χ ω k := by
  refine ⟨hI, fun c hc a ha c' hc' hne hsub => ?_⟩
  cases hh : a.half
  · exact hSP c hc a ha hh c' hc' hne hsub
  · exact hSM c hc a ha hh c' hc' hne hsub

theorem xiUnfolded_rel (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ)
    (hFZF : FlipSign χ) : XiUnfolded cs χ ω k := by
  exact xiUnfolded_of_parts cs χ ω k (F79.Indep.xi_indep hT77 hT79 cs hM χ ω hω k hk hORG)
    (F79.SepMinus.xi_sep_minus hT77 hT79 cs hM χ ω hω k hk hORG hFZF)
    (F79.SepPlus.xi_sep_plus hT77 hT79 cs hM χ ω hω k hk hORG hFZF)

end U3

/-- the uniform statement from the per-`(W, χ)` one, with `OrGAll` and `FlipSignAll`
instantiated (the binder lists of `XiUnfoldedAll`, `OrGAll`, `FlipSignAll` agree). -/
theorem xiUnfoldedAll_of_point
    (h : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
        IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → OrG cs χ → FlipSign χ → XiUnfolded cs χ ω k)
    (hO : OrGAll) (hF : FlipSignAll) : XiUnfoldedAll := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  exact h B W M cs hM χ ω hω k hk (hO B W M cs hM χ) (hF B W M cs hM χ)

theorem xiUnfoldedAll_rel (hORG : OrGAll) (hFZF : FlipSignAll) (hT77 : HX77) (hT79 : HX79) :
    XiUnfoldedAll := by
  refine xiUnfoldedAll_of_point ?_ hORG hFZF
  intro B W _ _ M _ _ cs hM χ ω hω k hk hO hF
  exact xiUnfolded_rel hT77 hT79 cs hM χ ω hω k hk hO hF

end F79.U3Main
