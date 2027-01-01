/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base079.RidgeMinus

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F79.SepMinus

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY ClusterSpans)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- if `c'` is a second facet through the
ridge `c - {a}`, `a` an X- vertex, the coordinate functional of `c`'s rays at `a` separates.  Proof: both X+ parts are
`σ(u)(C, 1)+` (cards), so `σ(u') = σ(u)` (`x_C` spans); opposite signs; -/
theorem xi_sep_minus (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ)
    (hFZF : FlipSign χ) :
    ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, a.half = true → ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
        ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0 := by
  intro c hc a ha hhalf c' hc' hne hsub
  -- (1) `c` is an enumerated translated sheet `σ(u)((C, 1)+ ∪ (C', r)-)`.
  obtain ⟨e, e', u, r, he, he', hC, hC', hr, hce⟩ := F79.Kit.exists_sheet_enum cs χ ω k hc
  -- (2) the ridge: `a` is the X- vertex at `j0`, `c'` is the flipped sheet `C'' = C' - e' j0 + b1`.
  obtain ⟨j0, b1, r', rfl, hb1, hC'', hr', hagree, hce'⟩ :=
    F79.RidgeMinus.ridge_minus cs hM χ ω hω k e e' u r he he' hC hC' hr hce hc' a ha hhalf hne hsub
  -- (3) the flipped enumeration and the label basis `x_C` (one enumeration `e` of the common cluster `C`).
  have he'' : Function.Injective (Function.update e' j0 b1) := F79.Kit.injective_update e' he' j0 b1 hb1
  obtain ⟨b, hb⟩ := F79.Kit.exists_labelBasis cs hM χ e hC

  have hs1 := F79.Kit.sheetDet_sign hT77 hT79 cs hM χ ω hω k hk hORG e e' he he' hC hC' r hr b hb
  have hs2 := F79.Kit.sheetDet_sign hT77 hT79 cs hM χ ω hω k hk hORG e (Function.update e' j0 b1) he he''
    hC hC'' r' hr' b hb
  have hflip := hFZF e' j0 b1 he' hb1 hC' hC''
  have hneg := F79.Kit.mul_neg_of_signs _ _ _ _ _ hs1 hs2 (F79.Kit.rootDet_ne_zero cs χ hORG e he hC) hflip
  -- (5) the flipped family is the base family with its `inr j0` entry replaced.
  have hupd : F79.Kit.sheetFam χ k r' e (Function.update e' j0 b1) =
      Function.update (F79.Kit.sheetFam χ k r e e') (Sum.inr j0)
        (F79.Kit.sheetFam χ k r' e (Function.update e' j0 b1) (Sum.inr j0)) := by
    funext s
    rcases s with i | j
    · have hi : (Sum.inl i : B ⊕ B) ≠ Sum.inr j0 := Sum.inl_ne_inr
      rw [Function.update_of_ne hi]
      rfl
    · by_cases hj : j = j0
      · subst hj
        rw [Function.update_self]
      · have hj' : (Sum.inr j : B ⊕ B) ≠ Sum.inr j0 := fun h => hj (Sum.inr_injective h)
        rw [Function.update_of_ne hj', F79.Kit.sheetFam_inr, F79.Kit.sheetFam_inr, Function.update_of_ne hj,
          hagree j hj]
  rw [hupd] at hneg

  have hneg2 := F79.Kit.det_mul_neg_map hT79 b (CoxeterSystem.geometricRepresentation cs u)
    (F79.Kit.det_rep_ne_zero cs u) (F79.Kit.sheetFam χ k r e e') (Sum.inr j0)
    (F79.Kit.sheetFam χ k r' e (Function.update e' j0 b1) (Sum.inr j0)) hneg
  obtain ⟨ℓ, hℓ1, hℓ0, hℓneg⟩ := F79.SepFun.sep_functional hT79 (b.prod b) _ (Sum.inr j0) _ hneg2
  refine ⟨ℓ, ?_⟩
  -- (7) back to the facet: the only vertex of `c'` outside `c` is the new X- vertex `a'`.
  have hnew : ∀ x ∈ c', x ∉ c →
      x = F79.Kit.sheetVtx cs χ u r' e (Function.update e' j0 b1) (Sum.inr j0) := by
    intro x hx hxc
    obtain ⟨s, rfl⟩ := (hce' x).1 hx
    rcases s with i | j
    · exact (hxc ((hce _).2 ⟨Sum.inl i, rfl⟩)).elim
    · by_cases hj : j = j0
      · rw [hj]
      · exfalso
        apply hxc
        refine (hce _).2 ⟨Sum.inr j, ?_⟩
        rw [F79.Kit.sheetVtx_inr, F79.Kit.sheetVtx_inr, Function.update_of_ne hj]
        simp only [map_mul, Module.End.mul_apply, hagree j hj]
  refine F79.Kit.sep_of_enum (xiRay χ k) (F79.Kit.sheetVtx cs χ u r e e') c c' hce (Sum.inr j0)
    (F79.Kit.sheetVtx cs χ u r' e (Function.update e' j0 b1) (Sum.inr j0)) hnew ℓ ?_ ?_ ?_
  · rw [F79.Kit.xiRay_sheetVtx]
    exact hℓ1
  · intro s hs
    rw [F79.Kit.xiRay_sheetVtx]
    exact hℓ0 s hs
  · rw [F79.Kit.xiRay_sheetVtx]
    exact hℓneg

end U3

end F79.SepMinus
