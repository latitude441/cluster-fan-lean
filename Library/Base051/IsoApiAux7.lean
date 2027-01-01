/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux5
public import Library.Base051.Rank3ApiAux2
public import Library.Base051.Base
public import Library.Base051.DihApi
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace IsoApiAux7

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux5 Rank3ApiAux2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Rank1

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

/-- Every root of a rank-1 system is `±α_b`. -/
theorem root_rank1 (cs : CoxeterSystem M W) (b : B) (hb : ∀ i, i = b) (w : W) :
    F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot b) = simpleRoot b ∨
      F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot b) = -simpleRoot b := by
  refine cs.simple_induction (p := fun w => F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot b) =
    simpleRoot b ∨ F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot b) = -simpleRoot b) w ?_ ?_ ?_
  · intro i
    right
    rw [hb i]
    exact F16.Glue.geometricRepresentation_simple_simpleRoot cs b
  · left
    exact F16.Glue.geometricRepresentation_one_apply cs _
  · intro w w' h h'
    rw [F16.Glue.geometricRepresentation_mul_apply]
    rcases h' with h' | h'
    · rw [h']; exact h
    · rw [h', map_neg]
      rcases h with h | h
      · right; rw [h]
      · left; rw [h, neg_neg]

open Classical in
/-- Rank 1: `Φ_{≥-1} = {-α_b, α_b}`. -/
theorem aPos_rank1 (cs : CoxeterSystem M W) (b : B) (hb : ∀ i, i = b) :
    aPos cs = {-simpleRoot b, simpleRoot b} := by
  classical
  ext a
  rw [F16.mem_aPos, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨⟨w, i, hwi⟩, hnn⟩ | ⟨i, rfl⟩)
    · rw [hb i] at hwi
      rcases root_rank1 cs b hb w with h | h
      · right; rw [← hwi]; exact h
      · exfalso
        rw [h] at hwi
        exact ne_negSimple_of_nonneg hnn b hwi.symm
    · left; rw [hb i]
  · rintro (rfl | rfl)
    · exact Or.inr ⟨b, rfl⟩
    · exact Or.inl ⟨F20.TauApi.TauInt.simpleRoot_mem_positiveRoots cs b |>.1, F20.TauApi.TauInt.simpleRoot_nonneg b⟩

end Rank1

section Iso1

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}

theorem rphi_rank1 (χ₂ : Bicolouring cs₂) (b₂ : B₂) (hb₂ : ∀ i, i = b₂) :
    Rphi χ₂ (-simpleRoot b₂) = simpleRoot b₂ ∧ Rphi χ₂ (simpleRoot b₂) = -simpleRoot b₂ := by
  classical
  have hA : aPos cs₂ = {-simpleRoot b₂, simpleRoot b₂} := aPos_rank1 cs₂ b₂ hb₂
  have hnA : -simpleRoot b₂ ∈ aPos cs₂ := negSimple_mem_aPos cs₂ b₂
  have hpA : simpleRoot b₂ ∈ aPos cs₂ := F47.Shared.simpleRoot_mem_aPos' cs₂ b₂
  have hmem : ∀ a ∈ aPos cs₂, a = -simpleRoot b₂ ∨ a = simpleRoot b₂ := by
    intro a ha; rw [hA] at ha; simpa using ha
  have hinj := (F47.Shared.rphi_bijOn cs₂ χ₂).injOn
  have hmaps := (F47.Shared.rphi_bijOn cs₂ χ₂).mapsTo
  have hne : (simpleRoot b₂ : B₂ →₀ ℝ) ≠ -simpleRoot b₂ := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot b₂ b₂ e
  by_cases hc : χ₂.colour b₂ = true
  · have h1 : Rphi χ₂ (-simpleRoot b₂) = simpleRoot b₂ := F47.Shared.rphi_neg_simpleRoot_black χ₂ hc
    refine ⟨h1, ?_⟩
    rcases hmem _ (hmaps hpA) with h | h
    · exact h
    · exfalso
      exact hne (hinj hpA hnA (h.trans h1.symm))
  · have hw : χ₂.colour b₂ = false := by simpa using hc
    have h1 : Rphi χ₂ (simpleRoot b₂) = -simpleRoot b₂ := F47.Shared.rphi_simpleRoot_white χ₂ hw
    refine ⟨?_, h1⟩
    rcases hmem _ (hmaps hnA) with h | h
    · exfalso
      exact hne (hinj hpA hnA (h1.trans h.symm))
    · exact h

open Classical in
/-- `Γ = {{α}, {-α}}` has two vertices and no edge; `F` is the identity or `R`. -/
theorem iso_rank1' (hirr₂ : IsIrreducible M₂) {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂}
    {F : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hn : Fintype.card B = 1) (hF : GIso χ χ₂ F) :
    IsoConcl cs cs₂ χ₂ F := by
  classical
  obtain ⟨b, hb⟩ := Fintype.card_eq_one_iff.1 hn
  have hA : aPos cs = {-simpleRoot b, simpleRoot b} := aPos_rank1 cs b hb
  have hnA : -simpleRoot b ∈ aPos cs := negSimple_mem_aPos cs b
  have hpA : simpleRoot b ∈ aPos cs := F47.Shared.simpleRoot_mem_aPos' cs b
  have hne : (simpleRoot b : B →₀ ℝ) ≠ -simpleRoot b := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot b b e
  have hcard : (aPos cs).card = 2 := by
    rw [hA]; exact Finset.card_pair (Ne.symm hne)
  have himg : (aPos cs).image F = aPos cs₂ := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact hF.1.image_eq
  have hcard₂ : (aPos cs₂).card = 2 := by
    rw [← himg, Finset.card_image_of_injOn hF.1.injOn, hcard]
  -- the second system has rank 1
  have hB₂ : ∀ j j' : B₂, j = j' := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨j, j', hjj⟩ := hcon
    have hsub : ({-simpleRoot j, simpleRoot j, -simpleRoot j', simpleRoot j'} : Finset (B₂ →₀ ℝ)) ⊆
        aPos cs₂ := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact negSimple_mem_aPos cs₂ j
      · exact F47.Shared.simpleRoot_mem_aPos' cs₂ j
      · exact negSimple_mem_aPos cs₂ j'
      · exact F47.Shared.simpleRoot_mem_aPos' cs₂ j'
    have d1 : (-simpleRoot j : B₂ →₀ ℝ) ≠ simpleRoot j := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot j j e.symm
    have d2 : (-simpleRoot j : B₂ →₀ ℝ) ≠ -simpleRoot j' := negSimple_ne_negSimple hjj
    have d3 : (-simpleRoot j : B₂ →₀ ℝ) ≠ simpleRoot j' := negSimple_ne_simple j j'
    have d4 : (simpleRoot j : B₂ →₀ ℝ) ≠ -simpleRoot j' := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot j j' e
    have d5 : (simpleRoot j : B₂ →₀ ℝ) ≠ simpleRoot j' := simpleRoot_ne_simpleRoot hjj
    have d6 : (-simpleRoot j' : B₂ →₀ ℝ) ≠ simpleRoot j' := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot j' j' e.symm
    have hc4 : ({-simpleRoot j, simpleRoot j, -simpleRoot j', simpleRoot j'} : Finset (B₂ →₀ ℝ)).card = 4 := by
      simp [Finset.card_insert_of_notMem, d1, d2, d3, d4, d5, d6]
    have := Finset.card_le_card hsub
    omega
  obtain ⟨b₂⟩ := hirr₂.1
  have hb₂ : ∀ i, i = b₂ := fun i => hB₂ i b₂
  have hA₂ : aPos cs₂ = {-simpleRoot b₂, simpleRoot b₂} := aPos_rank1 cs₂ b₂ hb₂
  have hnA₂ : -simpleRoot b₂ ∈ aPos cs₂ := negSimple_mem_aPos cs₂ b₂
  have hpA₂ : simpleRoot b₂ ∈ aPos cs₂ := F47.Shared.simpleRoot_mem_aPos' cs₂ b₂
  have hne₂ : (simpleRoot b₂ : B₂ →₀ ℝ) ≠ -simpleRoot b₂ :=
    fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot b₂ b₂ e
  have hmem₂ : ∀ a ∈ aPos cs₂, a = -simpleRoot b₂ ∨ a = simpleRoot b₂ := by
    intro a ha; rw [hA₂] at ha; simpa using ha
  let δ : B ≃ B₂ := ⟨fun _ => b₂, fun _ => b, fun i => (hb i).symm, fun j => (hb₂ j).symm⟩
  have hδ : ∀ i, δ i = b₂ := fun _ => rfl
  have hmdp : Finsupp.mapDomain δ (simpleRoot b) = simpleRoot b₂ := by
    rw [F47.Shared.mapDomain_simpleRoot, hδ]
  have hmdn : Finsupp.mapDomain δ (-simpleRoot b) = -simpleRoot b₂ := by
    rw [F47.Shared.mapDomain_neg, hmdp]
  refine ⟨δ, ?_, ?_⟩
  · intro i j
    rw [hb i, hb j]
    exact (M₂.diagonal b₂).trans (M.diagonal b).symm
  · have hFn : F (-simpleRoot b) ∈ aPos cs₂ := hF.1.mapsTo hnA
    have hFp : F (simpleRoot b) ∈ aPos cs₂ := hF.1.mapsTo hpA
    have hFne : F (simpleRoot b) ≠ F (-simpleRoot b) := fun e => hne (hF.1.injOn hpA hnA e)
    rcases hmem₂ _ hFn with h | h
    · have hFp' : F (simpleRoot b) = simpleRoot b₂ := by
        rcases hmem₂ _ hFp with h' | h'
        · exact absurd (h'.trans h.symm) hFne
        · exact h'
      refine ⟨0, false, fun a ha => ?_⟩
      rw [hA] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [hmdn, h]
      · simp [hmdp, hFp']
    · have hFp' : F (simpleRoot b) = -simpleRoot b₂ := by
        rcases hmem₂ _ hFp with h' | h'
        · exact h'
        · exact absurd (h'.trans h.symm) hFne
      obtain ⟨hR1, hR2⟩ := rphi_rank1 (cs₂ := cs₂) χ₂ b₂ hb₂
      refine ⟨1, false, fun a ha => ?_⟩
      rw [hA] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [hmdn, h, hR1]
      · simp [hmdp, hFp', hR2]

end Iso1

end IsoApiAux7

end F51
