/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.Mono

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a point of the flat `(t; J')` lies in the flat `(t; J)` when `J' ⊆ J`. -/
theorem inFlat_mono [DecidableEq B] {ω : B → B →₀ ℝ} {t : B} {J' J : Finset B} (hJ : J' ⊆ J)
    {x : B →₀ ℝ} (h : InFlat ω t J' x) : InFlat ω t J x := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨fun i => if i ∈ insert t J' then e i else 0, ?_⟩
  calc ∑ i ∈ insert t J', e i • ω i
      = ∑ i ∈ insert t J', (if i ∈ insert t J' then e i else 0) • ω i :=
        Finset.sum_congr rfl (fun i hi => by rw [if_pos hi])
    _ = ∑ i ∈ insert t J, (if i ∈ insert t J' then e i else 0) • ω i :=
        Finset.sum_subset (Finset.insert_subset_insert t hJ) (fun i _ hi => by rw [if_neg hi, zero_smul])

/-- J') carries a cap frame and J' is a subset of J, then (t; J) does"; for every finite `W`, colouring, `F` and `θ`. -/
theorem capFrameIn_mono [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (ω : B → B →₀ ℝ) (t : B) (J' J : Finset B) (hJ : J' ⊆ J)
    (h : CapFrameIn cs χ F θ ω t J') : CapFrameIn cs χ F θ ω t J := by
  obtain ⟨c, d, u, hp, h1, h2, h3, h4⟩ := h
  exact ⟨c, d, u, hp, inFlat_mono hJ h1, inFlat_mono hJ h2, h3, h4⟩

end Exports

end F59.Mono
