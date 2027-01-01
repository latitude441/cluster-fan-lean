/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base047.Basic
public import Library.Base047.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F47

namespace DiagApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

open Classical in
/-- `δ (δ⁻¹ f) = f` on finite sets of vectors (`Finsupp.mapDomain δ ∘ Finsupp.mapDomain δ.symm = id`). -/
theorem image_image_symm {B : Type} (δ : Equiv.Perm B) (f : Finset (B →₀ ℝ)) :
    (f.image (Finsupp.mapDomain δ.symm)).image (Finsupp.mapDomain δ) = f := by
  have h : ∀ v : B →₀ ℝ, Finsupp.mapDomain δ (Finsupp.mapDomain δ.symm v) = v := by
    intro v
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [h u]
    exact hu
  · intro hv
    exact ⟨Finsupp.mapDomain δ.symm v, ⟨v, hv, rfl⟩, h v⟩

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a colour-preserving diagram automorphism `δ` maps every level `Π^(i)`
onto itself. -/
theorem diag_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    ∀ i, Finsupp.mapDomain δ '' lev χ i = lev χ i := by
  refine Shared.image_lev_of_comm χ (Finsupp.mapDomain δ) (Shared.l0_rphi cs χ δ hδM hδc) ?_ ?_
  · rw [Shared.lev_zero]
    exact Shared.l0_negSimple cs χ δ hδM hδc false
  · rw [Shared.lev_one]
    ext b
    constructor
    · rintro ⟨a, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨δ j, (hδc j).trans hj, Shared.mapDomain_simpleRoot δ j⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨simpleRoot (δ.symm j), ⟨δ.symm j, ?_, rfl⟩, ?_⟩
      · have h := hδc (δ.symm j)
        rw [Equiv.apply_symm_apply] at h
        rw [← h]
        exact hj
      · rw [Shared.mapDomain_simpleRoot, Equiv.apply_symm_apply]

open Classical in

theorem diag_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    (∀ i, Finsupp.mapDomain δ '' lev χ i = lev χ i) ∧
      (gammaC χ).image (fun f => f.image (Finsupp.mapDomain δ)) = gammaC χ := by
  refine ⟨diag_lev cs χ δ hδM hδc, ?_⟩
  ext f'
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (Shared.l0_gamma cs χ δ hδM hδc f).mp hf
  · intro hf'
    refine ⟨f'.image (Finsupp.mapDomain δ.symm), ?_, image_image_symm δ f'⟩
    refine (Shared.l0_gamma cs χ δ hδM hδc _).mpr ?_
    rw [image_image_symm δ f']
    exact hf'

end Exports

end DiagApi

end F47
