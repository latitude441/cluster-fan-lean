/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic
public import Library.Base065.LinkRevAux1
public import Library.Base061.FLink
public import Library.Base061.Main
public import Library.Base061.MLink
public import Library.Base061.VStd
public import Library.Base061.VLink
public import Library.Base061.LinkTr
public import Library.Base061.Flat
public import Library.Base061.FrameApi
public import Library.Base061.MLinkAux1
public import Library.Base061.MLinkAux2
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base043.Main
public import Library.Base045.Main
public import Library.Base053.Shared
public import Library.Base053.WtApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace LinkRev

/--
Proof to port:
count 0; -/
theorem vertex_link_rev (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ∃ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) {v})) ∧
      (∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) {v}) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres),
        Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x) := by
  exact LinkRevAux1.PLinkRev.vlink_rev Q v hv

/--
Proof to port: -/
theorem face_link_rev (Q : CoxFactor) (t : Finset (CPFVtx Q.B)) (ht : t ∈ cpf Q.cs Q.chi) :
    ∃ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi t pres ∧ rankP pres + t.card = Fintype.card Q.B ∧
      Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) t)) ∧
      (∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) t) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres),
        Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x) := by
  exact LinkRevAux1.PLinkRev.face_link_rev Q t ht

/--
Proof to port: -/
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
  exact LinkRevAux1.PLinkRev.pres_link_rev cs χ hirr σ hσ pres hP τ hτ

/--
Proof to port: `pres_link_rev` at `y = 1`, with `FLink.pelt_one`. -/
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
  exact LinkRevAux1.PLinkRev.link_closure_rev

end LinkRev

end F65
