/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base049.Basic
public import Library.Base049.BaseApi
public import Library.Base049.C1Api
public import Library.Base049.StabApi
public import Library.Base049.ProdApi
public import Library.Base049.ParaApi
public import Library.Base049.CoconnApi
public import Library.Base049.RotApi
public import Library.Base049.LinkApi
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F49

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
whenever `R^k a = -α_i`, `a ∥ b` iff the `α_i`-coefficient of `R^k b` is `0`.  No named hypothesis. -/
theorem compat_c1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a) ∧
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ (k : ℕ) (i : B),
        (Rphi χ)^[k] a = -simpleRoot i → (Compat χ a b ↔ ((Rphi χ)^[k] b) i = 0) := by
  exact C1Api.compat_c1 cs χ

/-- for finite `W` and every `J ⊆ B`, `w` fixes every vector orthogonal to all
`α_j` (`j ∈ J`) iff `w ∈ W_J`.  No named hypothesis. -/
theorem stab_perp [Finite W] (cs : CoxeterSystem M W) (J : Set B) (w : W) :
    (∀ x : B →₀ ℝ, (∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) →
        F16.CoxeterSystem.geometricRepresentation cs w x = x) ↔ w ∈ parabolic cs J := by
  exact StabApi.stab_perp cs J w

/--
No named hypothesis. -/
theorem prod_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (pres : ParaPres B W)
    (hgen : ∀ j i, pres.iota j ((pres.Q j).cs.simple i) = cs.simple (pres.e j i))
    (hmat : ∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i'))
    (hcol : ∀ j i, (pres.Q j).chi.colour i = χ.colour (pres.e j i))
    (hinj : Function.Injective (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2))
    (hcross : ∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2)
    (hcov : ∀ b, ∃ j i, pres.e j i = b) :
    let ι : PVtx pres → CPFVtx B := fun x =>
      ⟨Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.root,
        Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.pt⟩
    Set.BijOn ι ↑(verts (cpfP pres)) ↑(verts (cpf cs χ)) ∧
      (∀ t ⊆ verts (cpfP pres), t ∈ cpfP pres ↔ t.image ι ∈ cpf cs χ) ∧
      ∀ (g : ∀ j, (pres.Q j).G), ∀ x ∈ verts (cpfP pres), ι (pact pres g x) = act cs (pelt pres g) (ι x) := by
  exact ProdApi.prod_cpf cs χ pres hgen hmat hcol hinj hcross hcov

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
"every <R>-orbit of Phi_{>=-1} meets -Pi. count 2; (b) for irreducible `W`, the negative simple roots in the `⟨τ_b, τ_w⟩`-orbit of
any almost positive root are exactly `-α_i` and `-α_{ι i}` for one `i` (`ι = opp cs univ`); (c) hence, when
`w₀ = -1`, exactly one:  No named hypothesis. -/
theorem rot_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i) ∧
      (IsIrreducible M → ∀ a ∈ aPos cs, ∃ i, -simpleRoot i ∈ tauOrbit χ a ∧
        ∀ j, -simpleRoot j ∈ tauOrbit χ a ↔ (j = i ∨ j = opp cs Set.univ i)) ∧
      (IsIrreducible M → (∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) →
        ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) := by
  exact ⟨C1Api.iterate_neg cs χ, RotApi.rot_neg_orbit cs χ, RotApi.rot_neg_unique cs χ⟩

/-- for every finite `W`, every `i` and every
presentation of `W_{I-i}` (a finite Coxeter system `cs'` with bicolouring `χ'`, an injective `e` onto `B - {i}` with
the inherited matrix and colouring, as in `LinkNegC5`): (i) the almost positive roots of `W` with `α_i`-coefficient
`0` are exactly the images of those of `W'`; (ii) `e` maps `Φ_{≥-1}(W')` into `Φ_{≥-1}(W)`; (iii) compatibility
restricts.  No named hypothesis. -/
theorem link_neg_restrict [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    (∀ b ∈ aPos cs, b i = 0 ↔ ∃ b' ∈ aPos cs', Finsupp.mapDomain e b' = b) ∧
      (∀ a' ∈ aPos cs', Finsupp.mapDomain e a' ∈ aPos cs) ∧
      ∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
        Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') ↔ Compat χ' a' b' := by
  exact LinkApi.link_neg_restrict cs χ i cs' χ' e he hrange hM hc

/-- count 2): the faces of `Γ(W)` containing `-α_i` are exactly
`{-α_i} ∪ e(g)`, `g ∈ Γ(W')`, for every `i` and every presentation of `W_{I-i}`.  No named hypothesis. -/
theorem link_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : LinkNegC5 χ := by
  exact LinkApi.link_neg cs χ

/-- (Uniform; no type list.)", count 2): -/
theorem coconn_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (SimpleGraph.fromRel fun u v : ↥(verts (cpf cs χ)) =>
      ({u.1, v.1} : Finset (CPFVtx B)) ∉ cpf cs χ).Preconnected := by
  exact CoconnApi.coconn_cpf cs hirr χ

end CORE2

end F49
