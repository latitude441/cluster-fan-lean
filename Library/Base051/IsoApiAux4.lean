/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux3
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

namespace IsoApiAux4

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux3

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Normalise

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]

/-- `S α = -α` for a black node. -/
theorem sphi_simpleRoot_black {cs₂ : CoxeterSystem M₂ W₂} (χ₂ : Bicolouring cs₂) {γ : B₂}
    (hγ : χ₂.colour γ = true) : Sphi χ₂ (simpleRoot γ) = -simpleRoot γ := by
  unfold Sphi
  have h1 : ¬ ∃ i, χ₂.colour i = false ∧ simpleRoot γ = -simpleRoot i := by
    rintro ⟨i, -, hi⟩; exact F47.Shared.simpleRoot_ne_neg_simpleRoot γ i hi
  have h2 : ∃ i, χ₂.colour i = true ∧ (simpleRoot γ = simpleRoot i ∨ simpleRoot γ = -simpleRoot i) :=
    ⟨γ, hγ, Or.inl rfl⟩
  rw [if_neg h1, if_pos h2]

/-- `S (-α) = -α` for a white node. -/
theorem sphi_negSimple_white {cs₂ : CoxeterSystem M₂ W₂} (χ₂ : Bicolouring cs₂) {γ : B₂}
    (hγ : χ₂.colour γ = false) : Sphi χ₂ (-simpleRoot γ) = -simpleRoot γ := by
  unfold Sphi
  exact if_pos ⟨γ, hγ, rfl⟩

/-- `S β = -β` for a black node, as the image of `R (-β) = β`. -/
theorem sphi_rphi_negSimple_black {cs₂ : CoxeterSystem M₂ W₂} (χ₂ : Bicolouring cs₂) {γ : B₂}
    (hγ : χ₂.colour γ = true) : Sphi χ₂ (Rphi χ₂ (-simpleRoot γ)) = -simpleRoot γ := by
  rw [F47.Shared.rphi_neg_simpleRoot_black χ₂ hγ]
  exact sphi_simpleRoot_black χ₂ hγ

/-- `S R α = -α` for a white node. -/
theorem sphi_rphi_simpleRoot_white {cs₂ : CoxeterSystem M₂ W₂} (χ₂ : Bicolouring cs₂) {γ : B₂}
    (hγ : χ₂.colour γ = false) : Sphi χ₂ (Rphi χ₂ (simpleRoot γ)) = -simpleRoot γ := by
  rw [F47.Shared.rphi_simpleRoot_white χ₂ hγ]
  exact sphi_negSimple_white χ₂ hγ

/-- In an irreducible diagram with a node `γ` joined to no node other than `β'` (`β' ≠ γ`), `γ` and `β'` are joined. -/
theorem adj_of_irreducible_leaf (hirr₂ : IsIrreducible M₂) {γ β' : B₂} (hγβ : γ ≠ β')
    (hlf : ∀ j, j ≠ γ → j ≠ β' → M₂ γ j = 2) : M₂ γ β' ≠ 2 := by
  intro h2
  have hall : ∀ j, j ≠ γ → M₂ γ j = 2 := by
    intro j hj
    by_cases hjβ : j = β'
    · rw [hjβ]; exact h2
    · exact hlf j hj hjβ
  obtain ⟨p⟩ := hirr₂.2.preconnected γ β'
  cases p with
  | nil => exact hγβ rfl
  | cons hadj _ =>
    rename_i v _
    unfold coxeterGraph at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hne, h | h⟩ := hadj
    · exact h (hall v (Ne.symm hne))
    · apply h
      rw [M₂.symmetric]
      exact hall v (Ne.symm hne)

open Classical in

theorem normalise {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} (hirr : IsIrreducible M)
    (hirr₂ : IsIrreducible M₂) {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂} (hC1 : CompatC1 χ)
    (hC1₂ : CompatC1 χ₂) {F : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hG : GIso χ χ₂ F) (α β : B) (hαβ : α ≠ β)
    (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) :
    ∃ (k : ℕ) (s : Bool) (α' β' : B₂), α' ≠ β' ∧ M₂ α' β' ≠ 2 ∧ (∀ j, j ≠ α' → j ≠ β' → M₂ α' j = 2) ∧
      GIso χ χ₂ (dihFn χ₂ k s ∘ F) ∧ dihFn χ₂ k s (F (-simpleRoot β)) = -simpleRoot β' ∧
      dihFn χ₂ k s (F (-simpleRoot α)) = -simpleRoot α' := by
  have hαA : simpleRoot α ∈ aPos cs := F47.Shared.simpleRoot_mem_aPos' cs α
  have hnαA : -simpleRoot α ∈ aPos cs := negSimple_mem_aPos cs α
  have hnβA : -simpleRoot β ∈ aPos cs := negSimple_mem_aPos cs β
  -- Step 1: move `F(-β)` to a negative simple root by a power of `R`
  obtain ⟨k₀, β', hk₀⟩ := (F51.Base.exists_rphi_negSimple cs₂ hirr₂ χ₂).2 (F (-simpleRoot β))
    (hG.1.mapsTo hnβA)
  have hG₁ : GIso χ χ₂ (dihFn χ₂ k₀ false ∘ F) := giso_comp hG (dihFn_giso hirr₂ hC1₂ k₀ false)
  have hG₁β : dihFn χ₂ k₀ false (F (-simpleRoot β)) = -simpleRoot β' := by
    simpa [dihFn_apply] using hk₀
  -- Step 2: the pair `x = G₁(-α)`, `y = G₁(α)` is a twin pair in the link of `-β'`
  set x : B₂ →₀ ℝ := dihFn χ₂ k₀ false (F (-simpleRoot α)) with hxdef
  set y : B₂ →₀ ℝ := dihFn χ₂ k₀ false (F (simpleRoot α)) with hydef
  have hxA : x ∈ aPos cs₂ := hG₁.1.mapsTo hnαA
  have hyA : y ∈ aPos cs₂ := hG₁.1.mapsTo hαA
  have hnβ'A : -simpleRoot β' ∈ aPos cs₂ := negSimple_mem_aPos cs₂ β'
  have hne1 : (-simpleRoot β : B →₀ ℝ) ≠ -simpleRoot α := negSimple_ne_negSimple (Ne.symm hαβ)
  have hne2 : (-simpleRoot β : B →₀ ℝ) ≠ simpleRoot α := fun e =>
    ne_negSimple_of_nonneg (F20.TauApi.TauInt.simpleRoot_nonneg α) β e.symm
  have hxβ : x β' = 0 := by
    have h1 : Compat χ (-simpleRoot β) (-simpleRoot α) := compat_negSimple_negSimple hC1 hαβ
    have h2 := ((GIso.compat_iff hC1 hC1₂ hG₁) hnβA hnαA hne1).1 h1
    simp only [Function.comp_apply] at h2
    rw [hG₁β] at h2
    exact (compat_negSimple_iff hC1₂ β' hxA).1 h2
  have hyβ : y β' = 0 := by
    have h1 : Compat χ (-simpleRoot β) (simpleRoot α) :=
      (compat_negSimple_iff hC1 β hαA).2 (by simp [simpleRoot, Finsupp.single_apply, hαβ])
    have h2 := ((GIso.compat_iff hC1 hC1₂ hG₁) hnβA hαA hne2).1 h1
    simp only [Function.comp_apply] at h2
    rw [hG₁β] at h2
    exact (compat_negSimple_iff hC1₂ β' hyA).1 h2
  have hxy : x ≠ y := by
    intro e
    have := hG₁.1.injOn hnαA hαA e
    have h3 := congrArg (fun v : B →₀ ℝ => v α) this
    simp [simpleRoot] at h3
    norm_num at h3
  have hinc : ¬ Compat χ₂ x y := by
    intro hc
    have hne : (-simpleRoot α : B →₀ ℝ) ≠ simpleRoot α := fun e => ne_negSimple_of_nonneg
      (F20.TauApi.TauInt.simpleRoot_nonneg α) α e.symm
    have h1 := ((GIso.compat_iff hC1 hC1₂ hG₁) hnαA hαA hne).2 hc
    have h2 := (compat_negSimple_iff hC1 α hαA).1 h1
    simp [simpleRoot] at h2
  have hall : ∀ z ∈ aPos cs₂, z β' = 0 → z ≠ x → z ≠ y → Compat χ₂ x z ∧ Compat χ₂ y z := by
    intro z hz hzβ hzx hzy
    obtain ⟨u, hu, rfl⟩ := hG₁.1.surjOn hz
    have hu' : u ∈ aPos cs := hu
    have hneu : (-simpleRoot β : B →₀ ℝ) ≠ u := by
      intro e
      rw [← e] at hzβ
      simp only [Function.comp_apply] at hzβ
      rw [hG₁β, negSimple_apply_self] at hzβ
      norm_num at hzβ
    have h1 : Compat χ₂ (-simpleRoot β') ((dihFn χ₂ k₀ false ∘ F) u) :=
      (compat_negSimple_iff hC1₂ β' hz).2 hzβ
    have h2 : Compat χ (-simpleRoot β) u := by
      have := ((GIso.compat_iff hC1 hC1₂ hG₁) hnβA hu' hneu).2
      apply this
      simp only [Function.comp_apply] at h1 ⊢
      rw [hG₁β]; exact h1
    have huβ : u β = 0 := (compat_negSimple_iff hC1 β hu').1 h2
    have hu1 : u ≠ -simpleRoot α := fun e => hzx (by rw [e]; rfl)
    have hu2 : u ≠ simpleRoot α := fun e => hzy (by rw [e]; rfl)
    obtain ⟨hc1, hc2⟩ := leaf_hall cs hirr hC1 α β hαβ hlf hu' huβ hu1 hu2
    have hzx' : x = (dihFn χ₂ k₀ false ∘ F) (-simpleRoot α) := rfl
    have hzy' : y = (dihFn χ₂ k₀ false ∘ F) (simpleRoot α) := rfl
    constructor
    · rw [hzx']
      exact ((GIso.compat_iff hC1 hC1₂ hG₁) hnαA hu' (Ne.symm hu1)).1 hc1
    · rw [hzy']
      exact ((GIso.compat_iff hC1 hC1₂ hG₁) hαA hu' (Ne.symm hu2)).1 hc2
  obtain ⟨γ, hγβ, hlf₂, hcases⟩ := two_point_factor hC1₂ β' x y hxA hyA hxβ hyβ hxy hinc hall
  have hMγ : M₂ γ β' ≠ 2 := adj_of_irreducible_leaf hirr₂ hγβ hlf₂
  -- Step 3: choose the final element of `Dih`
  rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · -- `x = -γ`: `R^k₀` already works
    refine ⟨k₀, false, γ, β', hγβ, hMγ, hlf₂, giso_comp hG (dihFn_giso hirr₂ hC1₂ k₀ false), hG₁β, ?_⟩
    exact hx
  · -- `x = γ`: flip with the generator of the colour of `γ`
    have hcol : χ₂.colour γ ≠ χ₂.colour β' := by
      apply F16.Glue.colour_ne_of_adj χ₂
      unfold coxeterGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hγβ, Or.inl hMγ⟩
    by_cases hb : χ₂.colour γ = true
    · have hbw : χ₂.colour β' = false := by
        revert hcol; rw [hb]; cases χ₂.colour β' <;> simp
      refine ⟨k₀, true, γ, β', hγβ, hMγ, hlf₂, giso_comp hG (dihFn_giso hirr₂ hC1₂ k₀ true), ?_, ?_⟩
      · simp only [Function.comp_apply, dihFn_apply, ite_true]
        have : (Rphi χ₂)^[k₀] (F (-simpleRoot β)) = -simpleRoot β' := by
          simpa [dihFn_apply] using hG₁β
        rw [this]
        exact sphi_negSimple_white χ₂ hbw
      · simp only [Function.comp_apply, dihFn_apply, ite_true]
        have : (Rphi χ₂)^[k₀] (F (-simpleRoot α)) = simpleRoot γ := by
          have h0 : x = (Rphi χ₂)^[k₀] (F (-simpleRoot α)) := by
            rw [hxdef]; rfl
          rw [← h0]; exact hx
        rw [this]
        exact sphi_simpleRoot_black χ₂ hb
    · have hw : χ₂.colour γ = false := by simpa using hb
      have hbb : χ₂.colour β' = true := by
        revert hcol; rw [hw]; cases χ₂.colour β' <;> simp
      refine ⟨k₀ + 1, true, γ, β', hγβ, hMγ, hlf₂, giso_comp hG (dihFn_giso hirr₂ hC1₂ (k₀ + 1) true), ?_, ?_⟩
      · simp only [Function.comp_apply, dihFn_apply, ite_true, Function.iterate_succ_apply']
        have : (Rphi χ₂)^[k₀] (F (-simpleRoot β)) = -simpleRoot β' := by
          simpa [dihFn_apply] using hG₁β
        rw [this]
        exact sphi_rphi_negSimple_black χ₂ hbb
      · simp only [Function.comp_apply, dihFn_apply, ite_true, Function.iterate_succ_apply']
        have : (Rphi χ₂)^[k₀] (F (-simpleRoot α)) = simpleRoot γ := by
          have h0 : x = (Rphi χ₂)^[k₀] (F (-simpleRoot α)) := by
            rw [hxdef]; rfl
          rw [← h0]; exact hx
        rw [this]
        exact sphi_rphi_simpleRoot_white χ₂ hw

end Normalise

end IsoApiAux4

end F51
