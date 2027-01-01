/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Main
public import Library.Base061.FlatOpt
public import Library.Base061.VLink
public import Library.Base061.FLink

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE2

/-- as CPF(W_J) = the join of its irreducible components"; Psi_v = Psi_l o z^-1 o R_j^i (i from ROT-NEG, z in P_j), y = z or z s_l"; counts: for
every finite irreducible `Q` with a bicolouring and every vertex `v` of `CPF(Q)`, a presentation `pres` (in `Q`'s own group) of
`Stab_Q({v})` and a vertex map `Ψ` from `lk_{CPF(Q)}(v)` onto `CPF(pres) = *_k CPF(pres.Q k)`: vertex sets bijectively, faces
iff, `rank pres + 1 = rank Q`, and `Ψ (p x) = g . Ψ x` for `p = pelt pres g` (the presentation's own element).  No named
hypothesis. -/
def vertex_link : Prop := ∀ (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)),
    ∃ (pres : ParaPres Q.B Q.G) (Ψ : CPFVtx Q.B → PVtx pres),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
      (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
        Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x)

/-- counts: for the ambient finite irreducible `W`, every face `σ` of
`CPF(W)` with a presentation `pres` of `P = Stab_W(σ)` and every face `τ` of `CPF(P)`: a face `σ'` of `CPF(W)`, a presentation
`pres'` of `Stab_W(σ')` and a vertex map `Ψ` from `lk_{CPF(P)}(τ)` onto `CPF(P')`: `rank P' + |τ| = rank P`, vertex sets
bijectively, faces iff, `P' = Stab_P(τ)` (setwise; `P' = Set.range (pelt pres')`), and `Ψ (g x) = g' (Ψ x)` whenever `g` fixes `τ`
and `pelt g' = pelt g`.  No named hypothesis. -/
def pres_link : Prop := ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres),
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W) (Ψ : PVtx pres → PVtx pres'),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      Set.BijOn Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')) ∧
      (∀ t ⊆ verts (link (cpfP pres) τ), t ∈ link (cpfP pres) τ ↔ t.image Ψ ∈ cpfP pres') ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
        ∀ x ∈ verts (link (cpfP pres) τ), Ψ (pact pres g x) = pact pres' g' (Ψ x)

/-- for every ambient `W`, every index `i` of
`A_v0` in it and every atom `a` of `(CPF(P_i), T_i)`.  No named hypothesis. -/
def link_closure : Prop := ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)),
    a ∈ atoms (cpfP i.pres) i.T →
    ∃ (σ' : Finset (CPFVtx Wc.B)) (pres' : ParaPres Wc.B Wc.G) (Ψ : PVtx i.pres → PVtx pres')
      (y : ∀ k, (i.pres.Q k).G),
      σ' ∈ cpf Wc.cs Wc.chi ∧ IsParaPres Wc.cs Wc.chi σ' pres' ∧
      rankP pres' + a.card = rankP i.pres ∧
      Set.BijOn Ψ ↑(verts (link (cpfP i.pres) a)) ↑(verts (cpfP pres')) ∧
      (∀ t ⊆ verts (link (cpfP i.pres) a), t ∈ link (cpfP i.pres) a ↔ t.image Ψ ∈ cpfP pres') ∧
      (∀ w : Wc.G, w ∈ Set.range (pelt pres') ↔
        ∃ g, pelt i.pres g = pelt i.pres y * w * (pelt i.pres y)⁻¹ ∧ a.image (pact i.pres g) = a) ∧
      ∀ g g', a.image (pact i.pres g) = a → pelt pres' g' = (pelt i.pres y)⁻¹ * pelt i.pres g * pelt i.pres y →
        ∀ v ∈ verts (link (cpfP i.pres) a), Ψ (pact i.pres g v) = pact pres' g' (Ψ v)

end CORE2

section OPT

/-- if not proved there, the glue proves them)"; for complexes `X j k` (`k : Fin (s j)`) and any equivalence
`e : Fin r' ≃ Σ j, Fin (s j)`, `*_j (*_k X_{j k}) ≅ *_m X_{e m}`.  No named hypothesis. -/
theorem joinF_flatten {r r' : ℕ} {s : Fin r → ℕ} {V : ∀ j, Fin (s j) → Type*} [∀ j k, LinearOrder (V j k)]
    (X : ∀ j k, Finset (Finset (V j k))) (hX : ∀ j k, IsComplex (X j k)) (e : Fin r' ≃ Σ j, Fin (s j)) :
    SimpIso (joinF fun j => joinF (X j)) (joinF fun m => X (e m).1 (e m).2) := by
  exact FlatOpt.joinF_flatten X hX e

end OPT

end F61
