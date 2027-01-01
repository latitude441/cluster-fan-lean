/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base048.ExApi
public import Library.Base048.Ec
public import Library.Base048.XApi
public import Library.Base048.EdgeAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F48.Edge

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ## Exports -/

theorem lemma_edge [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : LevelsL1 χ) (hC1 : CompatC1 χ) (a b : B →₀ ℝ) (ha : a ∈ aPos cs)
    (hb : b ∈ aPos cs) (hab : a ≠ b) :
    Compat χ a b ↔ exEdge χ a b := by
  obtain ⟨p, ⟨hp, hap⟩, -⟩ := hL.2.1 a ha
  obtain ⟨q, ⟨hq, hbq⟩, -⟩ := hL.2.1 b hb
  -- the case p ≤ q (the other one: hC1.1 and ExApi.exEdge_comm, then this case for (b, a))
  have key : ∀ {a b : B →₀ ℝ} {p q : ℕ}, a ∈ aPos cs → b ∈ aPos cs → a ≠ b → p ≤ q → q ≤ χ.order + 1 →
      a ∈ lev χ p → b ∈ lev χ q → (Compat χ a b ↔ exEdge χ a b) := by
    intro a b p q ha hb hab hpq hq hap hbq
    rw [F48.EdgeAux.compat_iff_form cs χ hL hC1 hpq hq hap hbq,
      F48.ExApi.exEdge_iff_of_le cs χ hL hpq hq hap hbq]
    by_cases hneg : a = -b
    · subst hneg
      have hr : b ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs hb
      have h12 := F48.XApi.geometricForm_xv_self cs χ hr
      simp only [map_neg, h12]
      constructor
      · intro h; norm_num at h
      · intro h; exact absurd rfl h.1
    · have hra : a ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs ha
      have hrb : b ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs hb
      rw [← F48.Ec.ec cs χ a b hra hrb hab hneg]
      exact ⟨fun h => ⟨hneg, h⟩, fun h => h.2⟩
  rcases le_total p q with hpq | hqp
  · exact key ha hb hab hpq hq hap hbq
  · rw [hC1.1 a ha b hb, F48.ExApi.exEdge_comm]
    exact key hb ha (Ne.symm hab) hqp hp hbq hap

end F48.Edge
