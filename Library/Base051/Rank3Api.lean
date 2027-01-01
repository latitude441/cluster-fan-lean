/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base051.Rank3ApiAux3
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

namespace Rank3Api

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- no isomorphism G : -/
theorem rank3
    (hC1 : ∀ (B' W' : Type) [Fintype B'] [Group W'] [Finite W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), CompatC1 χ')
    (hC5 : ∀ (B' W' : Type) [Fintype B'] [Group W'] [Finite W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), LinkNegC5 χ')
    {B₂ W₂ : Type} [Group W₂] {M₂ : CoxeterMatrix B₂} [Fintype B] [Finite W] [Fintype B₂] [Finite W₂]
    (cs : CoxeterSystem M W) (cs₂ : CoxeterSystem M₂ W₂) (χ : Bicolouring cs) (χ₂ : Bicolouring cs₂)
    (x y z : B) (hB : ∀ b, b = x ∨ b = y ∨ b = z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : M x y ≠ 2) (h2 : M y z ≠ 2) (h3 : M x z = 2)
    (x₂ y₂ z₂ : B₂) (hB₂ : ∀ b, b = x₂ ∨ b = y₂ ∨ b = z₂) (hxy₂ : x₂ ≠ y₂) (hyz₂ : y₂ ≠ z₂) (hxz₂ : x₂ ≠ z₂)
    (h1₂ : M₂ x₂ y₂ ≠ 2) (h2₂ : M₂ y₂ z₂ ≠ 2) (h3₂ : M₂ x₂ z₂ = 2) (F : (B →₀ ℝ) → (B₂ →₀ ℝ))
    (hF : Set.BijOn F (aPos cs : Set (B →₀ ℝ)) (aPos cs₂ : Set (B₂ →₀ ℝ)))
    (hface : ∀ f : Finset (B →₀ ℝ), f ⊆ aPos cs → (f ∈ gammaC χ ↔ f.image F ∈ gammaC χ₂)) :
    ¬ (F (-simpleRoot y) = -simpleRoot y₂ ∧ F (-simpleRoot z) = -simpleRoot z₂ ∧
        F (-simpleRoot x) = simpleRoot x₂) := by
  rintro ⟨hy, hz, hx⟩
  exact Rank3ApiAux3.rank3_main (hC1 B W M cs χ) (hC1 B₂ W₂ M₂ cs₂ χ₂) x y z hB hxy hyz hxz h1 h2 h3
    x₂ y₂ z₂ hB₂ hxy₂ hyz₂ hxz₂ h1₂ h2₂ h3₂ ⟨hF, hface⟩ hy hz hx

end Exports

end Rank3Api

end F51
