/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.TSimp
public import Library.Base067.Conv
public import Library.Base050.Main
public import Library.Base053.Main
public import Library.Base061.Main
public import Library.Base065.Main
public import Library.Base065.MainOpt
public import Library.Base065.PVtxApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67.Asm

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the library's `oneAtomR_of` with `hT'm` added to `hSPAN`. -/
theorem oneAtomR_of'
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
      (hT'm : Set.MapsTo T' ↑(verts (cpfP pres')) ↑(verts (cpfP pres')))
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
  intro Wc i a hat

  obtain ⟨hP, hT, π, n, g2, hA0, ⟨hn, hA1⟩, hA2, hSQ, -⟩ := i.adm

  obtain ⟨ha, hane, hTa, -⟩ := F16.OrbitApi.mem_atoms_iff.1 hat

  obtain ⟨σ', pres', Φ, y, hσ', hP', hrank, hbij, hface, hstab, hequiv⟩ := F65.link_closure_rev Wc i a hat
  by_cases h0 : rankP pres' = 0
  ·
    exact F65.oneAtomR_of_card_eq Wc i a hat (by omega)
  -- rank ≥ 1: `PVtx pres'` is inhabited (and so is `PVtx i.pres`, as `a ≠ ∅`)
  have : Nonempty (PVtx pres') := F65.PVtxApi.nonempty_pvtx_of_rankP_pos pres' (Nat.pos_of_ne_zero h0)
  obtain ⟨x0, -⟩ := id hane
  have : Nonempty (PVtx i.pres) := ⟨x0⟩

  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    F67.Conv.conv_transport Wc.cs Wc.chi σ' i.pres pres' hP' a Φ y hbij hface hstab hequiv

  obtain ⟨hT', ⟨hn', hA1'⟩, g2', hg2', hA2'⟩ :=
    F50.transport Wc.cs Wc.chi i.σ σ' i.pres pres' hP hP' i.T hT n g2 hn hA1 hA2 a ha hTa
      (Function.invFunOn Φ ↑(verts (cpfP pres'))) Φ h1 h2 h3 h4 (pelt i.pres y) h5 h6
      (fun x => Function.invFunOn Φ ↑(verts (cpfP pres')) (i.T (Φ x))) (fun x _ => rfl)

  obtain ⟨π', hA0'⟩ := F61.factor_perm_cpf pres' _ hT'

  have hTΦ := (F67.TSimp.tsimp_transport i.pres pres' i.T hT a ha hTa Φ hbij hface).2

  obtain ⟨ρ, hρ, hV⟩ := hSPAN Wc.cs Wc.chi i.σ σ' i.pres pres' hP hP' i.T π hA0 a ha Φ y hbij hstab hequiv _
    hTΦ hT'.1.mapsTo π' hA0'

  have hSQ' := F50.sq_inherit Wc.cs Wc.chi i.σ σ' i.pres pres' hP hP' π n g2 hSQ π' (pelt i.pres y) g2' hg2'
    ρ hρ hV

  have hne := F67.Conv.nonempty_sigma' Wc.cs Wc.chi i.σ σ' i.pres pres' hP hP' a ha hane y hstab

  obtain ⟨ρ', T'', hρ', hρc', hT'', hadm⟩ :=
    hA3 Wc.cs Wc.chi σ' hσ' hne pres' hP' _ hT' π' _ g2' hA0' hn' hA1' hA2' hSQ'

  have hbijΨ : Set.BijOn (Function.invFunOn Φ ↑(verts (cpfP pres')))
      ↑(verts (link (cpfP i.pres) a)) ↑(verts (cpfP pres')) := h3.bijOn h1 h2
  have hTΨ : ∀ v ∈ verts (link (cpfP i.pres) a),
      Function.invFunOn Φ ↑(verts (cpfP pres')) (i.T v) =
        Function.invFunOn Φ ↑(verts (cpfP pres'))
          (i.T (Φ (Function.invFunOn Φ ↑(verts (cpfP pres')) v))) := by
    intro v hv
    rw [h3.1 hv]
  have heqΨ : ∀ g g', a.image (pact i.pres g) = a →
      pelt pres' g' = (pelt i.pres y)⁻¹ * pelt i.pres g * pelt i.pres y →
      ∀ v ∈ verts (link (cpfP i.pres) a),
        Function.invFunOn Φ ↑(verts (cpfP pres')) (pact i.pres g v) =
          pact pres' g' (Function.invFunOn Φ ↑(verts (cpfP pres')) v) := by
    intro g g' hga hg' v hv
    refine h6 g g' ?_ hga v hv
    rw [hg']
    group
  obtain ⟨Ψ', -, hbijΨ', hfaceΨ', hTΨ', -⟩ :=
    F53.rechoose_eq i.pres pres' a i.T
      (fun x => Function.invFunOn Φ ↑(verts (cpfP pres')) (i.T (Φ x))) T''
      (Function.invFunOn Φ ↑(verts (cpfP pres'))) y ρ' hρ' hρc' hbijΨ h4 hTΨ heqΨ hT''
  -- `T` keeps the vertices of the link (from `Φ ∘ T' = T ∘ Φ`, `T'` keeping the vertices of `CPF(P')`)
  have hlkT : Set.MapsTo i.T ↑(verts (link (cpfP i.pres) a)) ↑(verts (link (cpfP i.pres) a)) := by
    intro v hv
    have hΨv : Function.invFunOn Φ ↑(verts (cpfP pres')) v ∈ verts (cpfP pres') := h1 hv
    have hT'v : Function.invFunOn Φ ↑(verts (cpfP pres'))
        (i.T (Φ (Function.invFunOn Φ ↑(verts (cpfP pres')) v))) ∈ verts (cpfP pres') :=
      hT'.1.mapsTo hΨv
    have hΦT := hTΦ _ hΨv
    rw [h3.1 hv] at hT'v hΦT
    rw [← hΦT]
    exact h2 hT'v
  -- the vertex map of `OneAtomR`: `Φ'' := Ψ'⁻¹` (`= Φ ∘ ρ̂'⁻¹`) on the vertices of `CPF(P')`
  have hinv := hbijΨ'.invOn_invFunOn
  have hbij'' : Set.BijOn (Function.invFunOn Ψ' ↑(verts (link (cpfP i.pres) a)))
      ↑(verts (cpfP pres')) ↑(verts (link (cpfP i.pres) a)) := hbijΨ'.symm hinv.symm
  refine ⟨⟨σ', hσ', pres', T'', hadm⟩, Function.invFunOn Ψ' ↑(verts (link (cpfP i.pres) a)), hrank, hbij'',
    ?_, ?_⟩
  · intro t ht
    have hsub : t.image (Function.invFunOn Ψ' ↑(verts (link (cpfP i.pres) a))) ⊆
        verts (link (cpfP i.pres) a) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact hbij''.mapsTo (ht hu)
    rw [hfaceΨ' _ hsub, Finset.image_image]
    have himg : t.image (Ψ' ∘ Function.invFunOn Ψ' ↑(verts (link (cpfP i.pres) a))) = t := by
      refine (Finset.image_congr ?_).trans Finset.image_id
      intro u hu
      exact hinv.2 (ht hu)
    rw [himg]
  · intro u hu
    have hv : Function.invFunOn Ψ' ↑(verts (link (cpfP i.pres) a)) u ∈ verts (link (cpfP i.pres) a) :=
      hbij''.mapsTo hu
    have hΨv : Ψ' (Function.invFunOn Ψ' ↑(verts (link (cpfP i.pres) a)) u) = u := hinv.2 hu
    have hTv := hTΨ' _ hv
    rw [hΨv] at hTv
    show Function.invFunOn Ψ' ↑(verts (link (cpfP i.pres) a)) (T'' u) =
      i.T (Function.invFunOn Ψ' ↑(verts (link (cpfP i.pres) a)) u)
    rw [← hTv]
    exact hinv.1 (hlkT hv)

/-- from `oneAtomR_of'` (the library's `hSPAN` gives the corrected one by
dropping `hT'm`). -/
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
  refine oneAtomR_of' ?_ hA3
  intro B W _ _ _ M cs χ σ σ' pres pres' hP hP' T π hA0 a ha Φ y hbij hstab hequiv T' hT' _ π' hA0'
  exact hSPAN cs χ σ σ' pres pres' hP hP' T π hA0 a ha Φ y hbij hstab hequiv T' hT' π' hA0'

end F67.Asm
