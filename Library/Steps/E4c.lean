/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace E4C

open F16

open Classical in
/-- for every finite Coxeter system (irreducible or not), every colouring, every node `i`
and every presentation of `W_(I - i)` (a finite Coxeter system `cs'` on `B'` with a bicolouring `χ'`, and an injective
`e : B' → B` onto `B - {i}` with the inherited matrix and the restricted colouring; labels of `W_(I - i)` are carried to
`V` by `Finsupp.mapDomain e`): -/
def UNIT_E4C : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (i : B)
    (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B), Function.Injective e →
    (∀ k, k ≠ i ↔ ∃ k', e k' = k) →
    (∀ k l, M' k l = M (e k) (e l)) → (∀ k, χ'.colour k = χ.colour (e k)) →
    ∀ S : Finset (B →₀ ℝ), (S ∈ gammaC χ ∧ -simpleRoot i ∈ S) ↔
      ∃ S' ∈ gammaC χ', S = insert (-simpleRoot i) (S'.image (Finsupp.mapDomain e))

end E4C

theorem E4C.unitProof_E4C : E4C.UNIT_E4C := by
  intro B W _ M _ _ cs χ i B' W' _ M' _ _ cs' χ' e he hrange hM hc S
  exact F49.link_neg cs χ i cs' χ' e he hrange hM hc S
