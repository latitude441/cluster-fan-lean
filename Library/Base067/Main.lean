/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.Basic
public import Library.Base067.TSimp
public import Library.Base067.Conv
public import Library.Base067.Asm
public import Library.Base067.A3
public import Library.Base067.Span
public import Library.Base065.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

/-- a simplicial automorphism `T` of
`CPF(P)` with `T(a) = a` for a face `a` is a simplicial automorphism of `lk_{CPF(P)}(a)`.  No named hypothesis. -/
theorem isSimpAut_link {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (hT : IsSimpAut (cpfP pres) T) (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (hTa : a.image T = a) :
    IsSimpAut (link (cpfP pres) a) T := by
  exact F67.TSimp.isSimpAut_link pres T hT a ha hTa

/--  No named hypothesis. -/
theorem tsimp_transport {B W : Type} [Group W] (pres pres' : ParaPres B W) (T : PVtx pres → PVtx pres)
    (hT : IsSimpAut (cpfP pres) T) (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (hTa : a.image T = a)
    (Φ : PVtx pres' → PVtx pres) (hbij : Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)))
    (hface : ∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) a)
    [Nonempty (PVtx pres')] :
    IsSimpAut (cpfP pres') (fun x => Function.invFunOn Φ ↑(verts (cpfP pres')) (T (Φ x))) ∧
      ∀ u ∈ verts (cpfP pres'), Φ (Function.invFunOn Φ ↑(verts (cpfP pres')) (T (Φ u))) = T (Φ u) := by
  exact F67.TSimp.tsimp_transport pres pres' T hT a ha hTa Φ hbij hface

/--  No named hypothesis. -/
theorem conv_transport {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W) (hP' : IsParaPres cs χ σ' pres')
    (a : Finset (PVtx pres)) (Φ : PVtx pres' → PVtx pres) (y : ∀ k, (pres.Q k).G)
    (hbij : Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)))
    (hface : ∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) a)
    (hstab : ∀ w : W, w ∈ Set.range (pelt pres') ↔
      ∃ g, pelt pres g = pelt pres y * w * (pelt pres y)⁻¹ ∧ a.image (pact pres g) = a)
    (hequiv : ∀ g g', a.image (pact pres g) = a → pelt pres' g' = (pelt pres y)⁻¹ * pelt pres g * pelt pres y →
      ∀ v ∈ verts (cpfP pres'), Φ (pact pres' g' v) = pact pres g (Φ v))
    [Nonempty (PVtx pres')] :
    Set.MapsTo (Function.invFunOn Φ ↑(verts (cpfP pres'))) ↑(verts (link (cpfP pres) a)) ↑(verts (cpfP pres')) ∧
      Set.MapsTo Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)) ∧
      Set.InvOn Φ (Function.invFunOn Φ ↑(verts (cpfP pres'))) ↑(verts (link (cpfP pres) a)) ↑(verts (cpfP pres')) ∧
      (∀ s ⊆ verts (link (cpfP pres) a), s ∈ link (cpfP pres) a ↔
        s.image (Function.invFunOn Φ ↑(verts (cpfP pres'))) ∈ cpfP pres') ∧
      (∀ u : W, u ∈ stabF cs σ' ↔
        ∃ g : ∀ j, (pres.Q j).G, pelt pres g = pelt pres y * u * (pelt pres y)⁻¹ ∧ a.image (pact pres g) = a) ∧
      ∀ (g : ∀ j, (pres.Q j).G) (g' : ∀ k, (pres'.Q k).G), pelt pres g = pelt pres y * pelt pres' g' * (pelt pres y)⁻¹ →
        a.image (pact pres g) = a →
          ∀ v ∈ verts (link (cpfP pres) a),
            Function.invFunOn Φ ↑(verts (cpfP pres')) (pact pres g v) =
              pact pres' g' (Function.invFunOn Φ ↑(verts (cpfP pres')) v) := by
  exact F67.Conv.conv_transport cs χ σ' pres pres' hP' a Φ y hbij hface hstab hequiv

/--  No named hypothesis. -/
theorem nonempty_sigma' {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (hP' : IsParaPres cs χ σ' pres') (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (hane : a.Nonempty)
    (y : ∀ k, (pres.Q k).G)
    (hstab : ∀ w : W, w ∈ Set.range (pelt pres') ↔
      ∃ g, pelt pres g = pelt pres y * w * (pelt pres y)⁻¹ ∧ a.image (pact pres g) = a) :
    σ'.Nonempty := by
  exact F67.Conv.nonempty_sigma' cs χ σ σ' pres pres' hP hP' a ha hane y hstab

/--  Rank 0 (`a.card = rankP i.pres`):  Rank `≥ 1`: `ρ̂` simplicial; equivariance: `T'' ρ̂ = ρ̂ T'`. by rank"; -/
theorem oneAtomR_of
    (hSPAN : ∀ {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
      (χ : Bicolouring cs) (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W) (hP : IsParaPres cs χ σ pres)
      (hP' : IsParaPres cs χ σ' pres') (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
      (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
      (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (Φ : PVtx pres' → PVtx pres) (y : ∀ k, (pres.Q k).G)
      (hbij : Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)))
      (hstab : ∀ w : W, w ∈ Set.range (pelt pres') ↔
        ∃ g, pelt pres g = pelt pres y * w * (pelt pres y)⁻¹ ∧ a.image (pact pres g) = a)
      (hequiv : ∀ g g', a.image (pact pres g) = a → pelt pres' g' = (pelt pres y)⁻¹ * pelt pres g * pelt pres y →
        ∀ v ∈ verts (cpfP pres'), Φ (pact pres' g' v) = pact pres g (Φ v))
      (T' : PVtx pres' → PVtx pres') (hT' : ∀ u ∈ verts (cpfP pres'), Φ (T' u) = T (Φ u))
      (π' : Equiv.Perm (Fin pres'.r)) (hA0' : ∀ x ∈ verts (cpfP pres'), (ofLex (T' x)).1 = π' (ofLex x).1),
      ∃ ρ : Fin pres'.r → Fin pres.r, (∀ k, π' k = k → π (ρ k) = ρ k) ∧
        ∀ k, π' k = k → ∀ i, F16.CoxeterSystem.geometricRepresentation cs (pelt pres y)
            (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) ∈
          Submodule.span ℝ (Set.range fun i' : (pres.Q (ρ k)).B =>
            F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e (ρ k) i'))))
    (hA3 : ∀ {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
      (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
      (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
      (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T)
      (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G)
      (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
      (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
      (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
        ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
      (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
      (hSQ : ∀ j, π j = j → ∀ i,
        F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g2 j))
            (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
          F16.CoxeterSystem.geometricRepresentation cs (n * n)
            (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))),
      ∃ (ρ : ∀ j, CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (T'' : PVtx pres → PVtx pres),
        (∀ j, IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) (ρ j)) ∧
        (∀ j (q : (pres.Q j).G), ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
          ρ j (act (pres.Q j).cs q v) = act (pres.Q j).cs q (ρ j v)) ∧
        (∀ x ∈ verts (cpfP pres),
          T'' (toLex (⟨(ofLex x).1, ρ (ofLex x).1 (ofLex x).2⟩ : Σ j, CPFVtx (pres.Q j).B)) =
            toLex (⟨(ofLex (T x)).1, ρ (ofLex (T x)).1 (ofLex (T x)).2⟩ : Σ j, CPFVtx (pres.Q j).B)) ∧
        IsV0Adm cs χ σ pres T'') :
    OneAtomR := by
  exact F67.Asm.oneAtomR_of hSPAN hA3

end CORE1

section CORE2

/-- rank 1: rank >= 2: For an untouched
factor ... the inherited form";  Route: `ρ_j = id`;
`ρ_j = id` on swapped factors;  No named hypothesis. -/
theorem reframe_adm {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T)
    (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (hSQ : ∀ j, π j = j → ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g2 j))
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    ∃ (ρ : ∀ j, CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (T'' : PVtx pres → PVtx pres),
      (∀ j, IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) (ρ j)) ∧
      (∀ j (q : (pres.Q j).G), ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        ρ j (act (pres.Q j).cs q v) = act (pres.Q j).cs q (ρ j v)) ∧
      (∀ x ∈ verts (cpfP pres),
        T'' (toLex (⟨(ofLex x).1, ρ (ofLex x).1 (ofLex x).2⟩ : Σ j, CPFVtx (pres.Q j).B)) =
          toLex (⟨(ofLex (T x)).1, ρ (ofLex (T x)).1 (ofLex (T x)).2⟩ : Σ j, CPFVtx (pres.Q j).B)) ∧
      IsV0Adm cs χ σ pres T'' := by
  exact F67.A3.reframe_adm cs χ σ hσ hσne pres hP T hT π n g2 hA0 hn hA1 hA2 hSQ

/-- the glue discharges it by
`exact`; `oneAtomR_of l_span reframe_adm`.  No named hypothesis. -/
theorem oneAtomR : OneAtomR := by
  exact F67.Asm.oneAtomR_of' F67.Span.l_span' F67.A3.reframe_adm

/--
No named hypothesis. -/
theorem pj : PJ := by
  exact F65.pj_of_oneAtomR F67.oneAtomR

/--  No named hypothesis. -/
theorem jLess : JLess AV AX Ar := by
  exact F65.jLess_of_oneAtomR F67.oneAtomR

/--  Named hypothesis: -/
theorem mainTheorem_of_vLess (hV : VLess AV AX Ar) : MainTheorem := by
  exact F65.mainTheorem_of_oneAtomR F67.oneAtomR hV

end CORE2

end F67
