/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.RankApi
public import Library.Base061.FrameApi
public import Library.Base061.Rem
public import Library.Base061.Kind

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

/-- if `-α_i` is compatible with
`β ∈ Φ_{≥-1}`, `β ≠ -α_i`, then `β_i = 0`.  Route:  No named
hypothesis. -/
theorem compat_c10 {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (i : B) (β : B →₀ ℝ), β ∈ aPos cs → β ≠ -simpleRoot i → Compat χ (-simpleRoot i) β →
      β i = 0 := by
  exact RankApi.compat_c10 cs χ

/-- for the
ambient finite irreducible `W`, every face `σ` of `CPF(W)` with a presentation `pres` of `P = Stab_W(σ)`, every face `τ` of `CPF(P)`
and every `y ∈ P`: a face `σ'` of `CPF(W)` and a presentation `pres'` of `Stab_W(σ') = y⁻¹ Stab_P(τ) y`, `rank P' + |τ| = rank P`,
`σ'` nonempty when `rank P' < rank W`.  Route:
No named hypothesis. -/
theorem frame_stab {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres) (y : ∀ k, (pres.Q k).G) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W), σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧
      (∀ w : W, w ∈ stabF cs σ' ↔
        ∃ g, pelt pres g = pelt pres y * w * (pelt pres y)⁻¹ ∧ τ.image (pact pres g) = τ) ∧
      rankP pres' + τ.card = rankP pres ∧
      (rankP pres' < Fintype.card B → σ'.Nonempty) := by
  exact FrameApi.frame_stab cs χ hirr σ hσ pres hP τ hτ y

/-- count 2):  No named hypothesis. -/
theorem atom_kind {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (hT : IsV0Adm cs χ σ pres T)
    (a : Finset (PVtx pres)) (ha : a ∈ atoms (cpfP pres) T) :
    ∃ v ∈ a,
      (a = {v} ∧ T v = v ∧
          ∀ x ∈ verts (cpfP pres), (ofLex x).1 = (ofLex v).1 → (ofLex (T x)).1 = (ofLex v).1) ∨
        (a = {v, T v} ∧ T v ≠ v ∧ T (T v) = v ∧
          (∃ w : CPFVtx (pres.Q (ofLex v).1).B, T v = toLex ⟨(ofLex v).1, w⟩ ∧ w.root ≠ (ofLex v).2.root) ∧
          ∀ x ∈ verts (cpfP pres), (ofLex x).1 = (ofLex v).1 → (ofLex (T x)).1 = (ofLex v).1) ∨
        (a = {v, T v} ∧ T v ≠ v ∧ T (T v) = v ∧ (ofLex (T v)).1 ≠ (ofLex v).1 ∧
          ∀ x ∈ verts (cpfP pres), ((ofLex x).1 = (ofLex v).1 → (ofLex (T x)).1 = (ofLex (T v)).1) ∧
            ((ofLex x).1 = (ofLex (T v)).1 → (ofLex (T x)).1 = (ofLex v).1)) := by
  exact Kind.atom_kind cs χ σ pres T hT a ha

/--  Named hypotheses: -/
theorem mainTheorem_of_oneAtom_jv (hOne : F43.OneAtom) (hV : VLess AV AX Ar) : MainTheorem := by
  exact Rem.mainTheorem_of_oneAtom_jv hOne hV

/-- every simplicial automorphism of
`CPF(P) = *_j CPF(P_j)` permutes the factors.  No named hypothesis. -/
theorem factor_perm_cpf {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (hT : IsSimpAut (cpfP pres) T) :
    ∃ π : Equiv.Perm (Fin pres.r), ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1 := by
  exact Rem.factor_perm_cpf pres T hT

end CORE1

end F61
