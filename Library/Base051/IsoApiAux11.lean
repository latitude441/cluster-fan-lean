/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux10
public import Library.Base051.IsoApiAux5
public import Library.Base051.Base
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

namespace IsoApiAux11

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux5 IsoApiAux10

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Diag

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}

/-- The pull-back of `χ₂` along `δ` is a bicolouring of `cs`. -/
def pullChi (χ₂ : Bicolouring cs₂) (δ : B ≃ B₂) (hδM : ∀ i j, M₂ (δ i) (δ j) = M i j) : Bicolouring cs :=
  ⟨fun i => χ₂.colour (δ i), fun i j hij => by
    by_cases hne : i = j
    · subst hne; exact Commute.refl _
    · have h2 : M₂ (δ i) (δ j) = 2 :=
        F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ₂ (fun e => hne (δ.injective e)) hij
      exact F16.Opt.commute_simple_of_eq_two cs ((hδM i j).symm.trans h2)⟩

theorem pullChi_colour (χ₂ : Bicolouring cs₂) (δ : B ≃ B₂) (hδM : ∀ i j, M₂ (δ i) (δ j) = M i j) (i : B) :
    (pullChi (cs := cs) χ₂ δ hδM).colour i = χ₂.colour (δ i) := rfl

/-- `mapDomain δ` intertwines `R` of the pulled-back colouring with `R₂`. -/
theorem diag_rphi (hirr : IsIrreducible M) (χ₂ : Bicolouring cs₂) (δ : B ≃ B₂)
    (hδM : ∀ i j, M₂ (δ i) (δ j) = M i j) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Finsupp.mapDomain δ (Rphi (pullChi (cs := cs) χ₂ δ hδM) a) = Rphi χ₂ (Finsupp.mapDomain δ a) := by
  classical
  set χq : Bicolouring cs := pullChi χ₂ δ hδM with hχq
  let Q : CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χq, irr := hirr }
  have h0 := F47.res_factor cs₂ χ₂ Q δ δ.injective (fun i i' => (hδM i i').symm) (fun i => rfl) false ∅
    (by simp) (by simp) (by
      intro i j _ hj
      exact absurd ⟨δ.symm j, by simp⟩ hj)
  have h1 := F47.res_factor cs₂ χ₂ Q δ δ.injective (fun i i' => (hδM i i').symm) (fun i => rfl) true ∅
    (by simp) (by simp) (by
      intro i j _ hj
      exact absurd ⟨δ.symm j, by simp⟩ hj)
  have hRa : Rphi χq a ∈ aPos cs := F47.Shared.rphi_mem_aPos cs χq ha
  have hy : Sphi χq (Rphi χq a) ∈ aPos cs := F47.Shared.sphi_mem_aPos cs χq hRa
  have hΔa : Finsupp.mapDomain δ a ∈ aPos cs₂ := (h0 a ha).1
  have hΔR : Rphi χ₂ (Finsupp.mapDomain δ a) ∈ aPos cs₂ := F47.Shared.rphi_mem_aPos cs₂ χ₂ hΔa
  have e1 : Sphi χ₂ (Rphi χ₂ (Finsupp.mapDomain δ a)) = Finsupp.mapDomain δ (Sphi χq (Rphi χq a)) :=
    (h1 a ha).2.2 rfl
  have e2 : Sphi χ₂ (Finsupp.mapDomain δ (Sphi χq (Rphi χq a))) =
      Finsupp.mapDomain δ (Sphi χq (Sphi χq (Rphi χq a))) := (h0 _ hy).2.1 rfl
  calc Finsupp.mapDomain δ (Rphi χq a)
      = Finsupp.mapDomain δ (Sphi χq (Sphi χq (Rphi χq a))) := by
        rw [F47.Shared.sphi_sphi cs χq hRa]
    _ = Sphi χ₂ (Finsupp.mapDomain δ (Sphi χq (Rphi χq a))) := e2.symm
    _ = Sphi χ₂ (Sphi χ₂ (Rphi χ₂ (Finsupp.mapDomain δ a))) := by rw [e1]
    _ = Rphi χ₂ (Finsupp.mapDomain δ a) := F47.Shared.sphi_sphi cs₂ χ₂ hΔR

theorem diag_rphi_iter (hirr : IsIrreducible M) (χ₂ : Bicolouring cs₂) (δ : B ≃ B₂)
    (hδM : ∀ i j, M₂ (δ i) (δ j) = M i j) (k : ℕ) :
    ∀ {a : B →₀ ℝ}, a ∈ aPos cs →
      Finsupp.mapDomain δ ((Rphi (pullChi (cs := cs) χ₂ δ hδM))^[k] a) =
        (Rphi χ₂)^[k] (Finsupp.mapDomain δ a) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (F47.Shared.rphi_mem_aPos cs _ ha), diag_rphi hirr χ₂ δ hδM ha]

/-- `δ` preserves compatibility (for the pulled-back colouring). -/
theorem diag_compat (hirr : IsIrreducible M) (χ₂ : Bicolouring cs₂) (δ : B ≃ B₂)
    (hδM : ∀ i j, M₂ (δ i) (δ j) = M i j) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat (pullChi (cs := cs) χ₂ δ hδM) a b ↔
      Compat χ₂ (Finsupp.mapDomain δ a) (Finsupp.mapDomain δ b) := by
  have hinj : Function.Injective (Finsupp.mapDomain δ : (B →₀ ℝ) → B₂ →₀ ℝ) :=
    Finsupp.mapDomain_injective δ.injective
  constructor
  · rintro ⟨k, i, h1, h2⟩
    refine ⟨k, δ i, ?_, ?_⟩
    · rw [← diag_rphi_iter hirr χ₂ δ hδM k ha, h1, F47.Shared.mapDomain_neg,
        F47.Shared.mapDomain_simpleRoot]
    · rw [← diag_rphi_iter hirr χ₂ δ hδM k hb, Finsupp.mapDomain_apply_of_injective δ.injective]
      exact h2
  · rintro ⟨k, j, h1, h2⟩
    refine ⟨k, δ.symm j, ?_, ?_⟩
    · apply hinj
      rw [diag_rphi_iter hirr χ₂ δ hδM k ha, h1, F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot]
      simp
    · have := diag_rphi_iter hirr χ₂ δ hδM k hb
      have h3 : (Finsupp.mapDomain δ ((Rphi (pullChi (cs := cs) χ₂ δ hδM))^[k] b)) j = 0 := by
        rw [this]; exact h2
      have h4 : j = δ (δ.symm j) := by simp
      rw [h4, Finsupp.mapDomain_apply_of_injective δ.injective] at h3
      exact h3

open Classical in
/-- for irreducible `W`,
`W₂` and `δ : B ≃ B₂` with `M₂ (δ i) (δ j) = M i j`, `mapDomain δ` is an isomorphism `Γ(χ) → Γ(χ₂)`. -/
theorem diag_giso (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂) (χ : Bicolouring cs)
    (χ₂ : Bicolouring cs₂) (δ : B ≃ B₂) (hδM : ∀ i j, M₂ (δ i) (δ j) = M i j) :
    GIso χ χ₂ (Finsupp.mapDomain δ) := by
  set χq : Bicolouring cs := pullChi (cs := cs) χ₂ δ hδM with hχq
  have hext : ∀ (x y : Bicolouring cs), x.colour = y.colour → x = y := by
    intro x y h
    cases x with
    | mk c1 h1 =>
      cases y with
      | mk c2 h2 =>
        simp only at h
        subst h
        rfl
  have hrel : χq = χ ∨ χq = flipχ χ := by
    obtain ⟨χ', hχ'⟩ := F16.bicolouring_two cs hirr
    have h1 := hχ' χ
    have h2 := hχ' χq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (hext _ _ (h2.trans h1.symm))
    · right
      apply hext
      rw [h2]
      funext i
      have := congrFun h1 i
      simp [flipχ_colour, this]
    · right
      apply hext
      funext i
      rw [h2]
      have := congrFun h1 i
      simp [flipχ_colour, this]
    · exact Or.inl (hext _ _ (h2.trans h1.symm))
  have hΓ : gammaC χ = gammaC χq := by
    rcases hrel with h | h
    · rw [h]
    · rw [h, gammaC_flip hirr χ]
  have hmaps : ∀ a ∈ aPos cs, Finsupp.mapDomain δ a ∈ aPos cs₂ := mapDomain_aPos hirr χ₂ δ hδM
  have hinj : Function.Injective (Finsupp.mapDomain δ : (B →₀ ℝ) → B₂ →₀ ℝ) :=
    Finsupp.mapDomain_injective δ.injective
  have hδM' : ∀ i j, M (δ.symm i) (δ.symm j) = M₂ i j := by
    intro i j
    rw [← hδM (δ.symm i) (δ.symm j)]
    simp
  refine ⟨⟨fun a ha => hmaps a ha, fun a _ b _ h => hinj h, ?_⟩, ?_⟩
  · intro w hw
    have hu : Finsupp.mapDomain δ.symm w ∈ aPos cs := mapDomain_aPos hirr₂ χ δ.symm hδM' w hw
    refine ⟨Finsupp.mapDomain δ.symm w, hu, ?_⟩
    rw [← Finsupp.mapDomain_comp]
    simp
  · intro f hf
    rw [hΓ, mem_gammaC, mem_gammaC]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hmaps y (hf hy)
      · intro x hx y hy hxy
        rw [Finset.mem_image] at hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        have huv : u ≠ v := fun e => hxy (by rw [e])
        exact (diag_compat hirr χ₂ δ hδM (hf hu) (hf hv)).1 (h u hu v hv huv)
    · rintro ⟨-, h⟩
      refine ⟨hf, fun u hu v hv huv => ?_⟩
      have hne : Finsupp.mapDomain δ u ≠ Finsupp.mapDomain δ v := fun e => huv (hinj e)
      refine (diag_compat hirr χ₂ δ hδM (hf hu) (hf hv)).2 (h _ ?_ _ ?_ hne)
      · rw [Finset.mem_image]; exact ⟨u, hu, rfl⟩
      · rw [Finset.mem_image]; exact ⟨v, hv, rfl⟩

end Diag

end IsoApiAux11

end F51
