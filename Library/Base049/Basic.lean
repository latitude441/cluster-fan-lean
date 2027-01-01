/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F49

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section NewF20

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `tau_eq`. On `V \ Φ_{≥-1}` the
second branch applies. -/
noncomputable def tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i then a
  else CoxeterSystem.geometricRepresentation cs (χ.prod e) a

/-- the values at `a` of all finite words in the two
maps `tauC χ true`, `tauC χ false` (`l.foldr (tauC χ) a` applies the last letter of `l` first). -/
noncomputable def tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Set (B →₀ ℝ) :=
  {b | ∃ l : List Bool, l.foldr (tauC χ) a = b}

end NewF20

section C5Def

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- "Every W, every i: the faces of Gamma(Phi)
containing -alpha_i are exactly {-alpha_i} u e with e a face of Gamma(Phi(I - i)) (restricted colouring), the
identification being the identity on root labels"; count 2).  `Γ(Φ(I - i))`
is `gammaC χ'` of ANY presentation of `W_{I-i}`: a finite Coxeter system `cs'` on `B'` with a bicolouring `χ'` and an
injective `e : B' → B` onto `B - {i}` with the inherited matrix (`M' k l = M (e k) (e l)`) and the restricted
colouring (`χ'.colour k = χ.colour (e k)`); root labels are identified by `Finsupp.mapDomain e`. no type, label or crystallographic condition. -/
def LinkNegC5 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (i : B) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B), Function.Injective e →
    (∀ k, k ≠ i ↔ ∃ k', e k' = k) → (∀ k l, M' k l = M (e k) (e l)) → (∀ k, χ'.colour k = χ.colour (e k)) →
    ∀ f : Finset (B →₀ ℝ), (f ∈ gammaC χ ∧ -simpleRoot i ∈ f) ↔
      ∃ g ∈ gammaC χ', f = insert (-simpleRoot i) (g.image (Finsupp.mapDomain e))

end C5Def

end F49
