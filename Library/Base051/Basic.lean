/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
it is symmetric on `Φ_{≥-1}`, and whenever `R^k a = -α_i`, `a ∥ b` iff the `α_i`-coefficient of `R^k b` is `0`. -/
def CompatC1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a) ∧
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ (k : ℕ) (i : B),
      (Rphi χ)^[k] a = -simpleRoot i → (Compat χ a b ↔ ((Rphi χ)^[k] b) i = 0)

end Defs

section C5Def

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
def LinkNegC5 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (i : B) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B), Function.Injective e →
    (∀ k, k ≠ i ↔ ∃ k', e k' = k) → (∀ k l, M' k l = M (e k) (e l)) → (∀ k, χ'.colour k = χ.colour (e k)) →
    ∀ f : Finset (B →₀ ℝ), (f ∈ gammaC χ ∧ -simpleRoot i ∈ f) ↔
      ∃ g ∈ gammaC χ', f = insert (-simpleRoot i) (g.image (Finsupp.mapDomain e))

end C5Def

end F51
