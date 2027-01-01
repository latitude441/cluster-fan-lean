/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base060.StabAux3
public import Library.Base060.Sconn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F60

namespace StabAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- Adjacent facets of `Γ` (sharing `n - 1` roots) generate the same subgroup of reflections. -/
theorem closure_adjacent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f f' : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (hf' : f' ∈ gammaC χ) (hc : f.card = Fintype.card B)
    (hc' : f'.card = Fintype.card B) (hcap : (f ∩ f').card + 1 = Fintype.card B) :
    Subgroup.closure (rootRefl cs '' (f : Set (B →₀ ℝ))) =
      Subgroup.closure (rootRefl cs '' (f' : Set (B →₀ ℝ))) := by
  have hgf : f ∩ f' ⊆ f := Finset.inter_subset_left
  have hgf' : f' ∩ f ⊆ f' := Finset.inter_subset_left
  obtain ⟨a, ha⟩ : ∃ a, f \ (f ∩ f') = {a} :=
    Finset.card_eq_one.1 (by rw [Finset.card_sdiff_of_subset hgf, hc]; omega)
  obtain ⟨a', ha'⟩ : ∃ a', f' \ (f' ∩ f) = {a'} :=
    Finset.card_eq_one.1 (by rw [Finset.card_sdiff_of_subset hgf', hc', Finset.inter_comm]; omega)
  have haf : a ∈ f := (Finset.mem_sdiff.1 (by rw [ha]; exact Finset.mem_singleton_self a)).1
  have haf' : a' ∈ f' := (Finset.mem_sdiff.1 (by rw [ha']; exact Finset.mem_singleton_self a')).1
  have herase : f.erase a = f ∩ f' := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨hxa, hxf⟩
      refine ⟨hxf, ?_⟩
      by_contra hx'
      have : x ∈ f \ (f ∩ f') := by simp [Finset.mem_sdiff, hxf, hx']
      rw [ha] at this
      exact hxa (Finset.mem_singleton.1 this)
    · rintro ⟨hxf, hxf'⟩
      refine ⟨?_, hxf⟩
      rintro rfl
      have : x ∈ f \ (f ∩ f') := by rw [ha]; exact Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_inter.2 ⟨hxf, hxf'⟩)
  have herase' : f'.erase a' = f ∩ f' := by
    rw [Finset.inter_comm]
    ext x
    simp only [Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨hxa, hxf⟩
      refine ⟨hxf, ?_⟩
      by_contra hx'
      have : x ∈ f' \ (f' ∩ f) := by simp [Finset.mem_sdiff, hxf, hx']
      rw [ha'] at this
      exact hxa (Finset.mem_singleton.1 this)
    · rintro ⟨hxf, hxf'⟩
      refine ⟨?_, hxf⟩
      rintro rfl
      have : x ∈ f' \ (f' ∩ f) := by rw [ha']; exact Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_inter.2 ⟨hxf, hxf'⟩)
  obtain ⟨t, ht, hiff, hcl⟩ := ridge_data cs χ f hf hc a haf
  obtain ⟨t', ht', hiff', hcl'⟩ := ridge_data cs χ f' hf' hc' a' haf'
  have htt : t = t' := by
    have h1 := (hiff t).2 (Or.inr rfl)
    rw [herase, ← herase'] at h1
    rcases (hiff' t).1 h1 with h | h
    · exact absurd h (refl_ne_one cs ht)
    · exact h
  rw [hcl, hcl', herase, ← herase', htt]

open Classical in
/-- `gen`: the root reflections of a facet generate `W`. -/
theorem gen_aux [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hcard : f.card = Fintype.card B) :
    Subgroup.closure (rootRefl cs '' (f : Set (B →₀ ℝ))) = ⊤ := by
  obtain ⟨hf0, hf0c⟩ := F60.Rot.negSimple_mem_gammaC cs χ
  have hconn := F60.Sconn.gamma_strongConn cs χ _ hf0 f hf hf0c hcard
  have base : Subgroup.closure (rootRefl cs '' (((Finset.univ.image fun i : B => -simpleRoot i) :
      Finset (B →₀ ℝ)) : Set (B →₀ ℝ))) = ⊤ := by
    have hset : rootRefl cs '' (((Finset.univ.image fun i : B => -simpleRoot i) : Finset (B →₀ ℝ)) :
        Set (B →₀ ℝ)) = Set.range cs.simple := by
      ext x
      simp only [Set.mem_image, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by rw [F48.RootApi.rootRefl_neg cs (F16.Glue.simpleRoot_mem_roots cs i),
          F48.RootApi.rootRefl_simpleRoot]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨-simpleRoot i, ⟨i, rfl⟩, by rw [F48.RootApi.rootRefl_neg cs (F16.Glue.simpleRoot_mem_roots cs i),
          F48.RootApi.rootRefl_simpleRoot]⟩
    rw [hset]
    exact cs.subgroup_closure_range_simple
  induction hconn with
  | refl => exact base
  | tail hab hbc ih =>
    obtain ⟨hb1, hc1, hb3, hc2, hcap⟩ := hbc
    rw [← closure_adjacent cs χ hb1 hc1 hb3 hc2 hcap]
    exact ih hb1 hb3

end Gen

end StabAux

end F60
