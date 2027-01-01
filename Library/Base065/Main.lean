/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic
public import Library.Base065.LinkRev
public import Library.Base065.PJRev
public import Library.Base065.Master

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

/-- Psi_v = Psi_l o z^-1 o R_j^i"; counts: vertex sets bijectively (`verts (cpfP pres)` onto the
link's vertices), faces iff, and `Φ (g . x) = pelt g . Φ x`.  At rank one `pres` has no factor and both sides are `{∅}`.  No named
hypothesis. -/
theorem vertex_link_rev (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ∃ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) {v})) ∧
      (∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) {v}) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres),
        Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x) := by
  exact LinkRev.vertex_link_rev Q v hv

/-- vertex sets bijectively, faces iff,
equivariant.  No named hypothesis. -/
theorem face_link_rev (Q : CoxFactor) (t : Finset (CPFVtx Q.B)) (ht : t ∈ cpf Q.cs Q.chi) :
    ∃ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi t pres ∧ rankP pres + t.card = Fintype.card Q.B ∧
      Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) t)) ∧
      (∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) t) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres),
        Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x) := by
  exact LinkRev.face_link_rev Q t ht

/-- counts: for the ambient finite irreducible `W`, every face `σ` of `CPF(W)` with a presentation `pres` of `Stab_W(σ)` and
every face `τ` of `CPF(P)` (facets included): a face `σ'` of `CPF(W)`, a presentation `pres'` of `Stab_W(σ')` and a vertex map
`Φ : `rank P' + |τ| = rank P`, vertex sets bijectively, faces iff,
`P' = Stab_P(τ)` (setwise), and `Φ (g' x) = g (Φ x)` whenever `g` fixes `τ` and `pelt g' = pelt g`.  (`hirr`, `hσ` are the
record's binders.)  No named hypothesis. -/
theorem pres_link_rev {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W) (Φ : PVtx pres' → PVtx pres),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) τ)) ∧
      (∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) τ) ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
        ∀ x ∈ verts (cpfP pres'), Φ (pact pres' g' x) = pact pres g (Φ x) := by
  exact LinkRev.pres_link_rev cs χ hirr σ hσ pres hP τ hτ

/-- for every ambient `W`, every index `i` of `A_v0`
in it and every atom `a` of `(CPF(P_i), T_i)` (facet atoms included).  No named hypothesis. -/
theorem link_closure_rev : ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)),
    a ∈ atoms (cpfP i.pres) i.T →
    ∃ (σ' : Finset (CPFVtx Wc.B)) (pres' : ParaPres Wc.B Wc.G) (Φ : PVtx pres' → PVtx i.pres)
      (y : ∀ k, (i.pres.Q k).G),
      σ' ∈ cpf Wc.cs Wc.chi ∧ IsParaPres Wc.cs Wc.chi σ' pres' ∧
      rankP pres' + a.card = rankP i.pres ∧
      Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP i.pres) a)) ∧
      (∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP i.pres) a) ∧
      (∀ w : Wc.G, w ∈ Set.range (pelt pres') ↔
        ∃ g, pelt i.pres g = pelt i.pres y * w * (pelt i.pres y)⁻¹ ∧ a.image (pact i.pres g) = a) ∧
      ∀ g g', a.image (pact i.pres g) = a → pelt pres' g' = (pelt i.pres y)⁻¹ * pelt i.pres g * pelt i.pres y →
        ∀ v ∈ verts (cpfP pres'), Φ (pact pres' g' v) = pact i.pres g (Φ v) := by
  exact LinkRev.link_closure_rev

end CORE1

section CORE2

/-- induction on the number r of atoms of tau ...  Named hypothesis: -/
theorem pj_of_oneAtomR (hOne : OneAtomR) : PJ := by
  exact PJRev.pj_of_oneAtomR hOne

/-- `OneAtomR`
implies (J<) for `A_v0` with index rank `rank P`.  Named hypothesis: `hOne` (as `pj_of_oneAtomR`). -/
theorem jLess_of_oneAtomR (hOne : OneAtomR) : JLess AV AX Ar := by
  exact Master.jLess_of_oneAtomR hOne

/--  Named hypotheses: -/
theorem mainTheorem_of_oneAtomR (hOne : OneAtomR) (hV : VLess AV AX Ar) : MainTheorem := by
  exact Master.mainTheorem_of_oneAtomR hOne hV

end CORE2

end F65
