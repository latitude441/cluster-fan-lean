/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base051.IsoApiAux8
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

namespace IsoApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- F lies in Dih(W') . a bijection `F` of `Φ_{≥-1}(W)` onto `Φ_{≥-1}(W')` mapping faces of `Γ` exactly onto faces of `Γ'` is
`g ∘ δ` with `δ` an isomorphism of the labelled Coxeter graphs acting on root labels and `g ∈ Dih(W') = ⟨S', R'⟩`
(`g = R'^k` or `S' R'^k`). none is a hypothesis here. -/
theorem iso_dih_diag
    (hC1 : ∀ (B' W' : Type) [Fintype B'] [Group W'] [Finite W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), CompatC1 χ')
    (hC5 : ∀ (B' W' : Type) [Fintype B'] [Group W'] [Finite W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), LinkNegC5 χ')
    {B₂ W₂ : Type} [Group W₂] {M₂ : CoxeterMatrix B₂} [Fintype B] [Finite W] [Fintype B₂] [Finite W₂]
    (cs : CoxeterSystem M W) (cs₂ : CoxeterSystem M₂ W₂) (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂)
    (χ : Bicolouring cs) (χ₂ : Bicolouring cs₂) (F : (B →₀ ℝ) → (B₂ →₀ ℝ))
    (hF : Set.BijOn F (aPos cs : Set (B →₀ ℝ)) (aPos cs₂ : Set (B₂ →₀ ℝ)))
    (hface : ∀ f : Finset (B →₀ ℝ), f ⊆ aPos cs → (f ∈ gammaC χ ↔ f.image F ∈ gammaC χ₂)) :
    ∃ δ : B ≃ B₂, (∀ i j, M₂ (δ i) (δ j) = M i j) ∧ ∃ (k : ℕ) (s : Bool),
      ∀ a ∈ aPos cs, F a = (if s then Sphi χ₂ else id) ((Rphi χ₂)^[k] (Finsupp.mapDomain δ a)) := by
  exact IsoApiAux8.iso_all hC1 hC5 (Fintype.card B) B W B₂ W₂ M M₂ cs cs₂ hirr hirr₂ χ χ₂ F rfl
    ⟨hF, hface⟩

end Exports

end IsoApi

end F51
