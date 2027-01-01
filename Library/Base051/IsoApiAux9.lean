/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux4
public import Library.Base051.IsoApiAux5
public import Library.Base051.IsoApiAux6
public import Library.Base051.SubApi
public import Library.Base051.Base
public import Library.Base051.DihApi
public import Library.Base051.IsoApiAux13
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace IsoApiAux9

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux3 IsoApiAux4 IsoApiAux5 IsoApiAux6

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Graph

theorem coxeterGraph_adj_iff'' {B : Type} (M : CoxeterMatrix B) (a b : B) :
    (coxeterGraph M).Adj a b ↔ a ≠ b ∧ M a b ≠ 2 := by
  unfold coxeterGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hab, h | h⟩
    · exact ⟨hab, h⟩
    · refine ⟨hab, ?_⟩
      rw [M.symmetric a b]; exact h
  · rintro ⟨hab, h⟩
    exact ⟨hab, Or.inl h⟩

end Graph

section Realise

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

open Classical in
/-- The sub-system on `B ∖ {i}` as an abstract realisation: a finite Coxeter system `(B', W', M', cs', χ')` with an
injective index map `e` onto `B ∖ {i}` carrying the matrix and the colouring (the data of `LinkNegC5`). -/
theorem exists_link_data (χ : Bicolouring cs) (i : B) :
    ∃ (B' W' : Type) (_ : Fintype B') (_ : Group W') (_ : Finite W') (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B), Function.Injective e ∧
      (∀ k, k ≠ i ↔ ∃ k', e k' = k) ∧ (∀ k l, M' k l = M (e k) (e l)) ∧
      (∀ k, χ'.colour k = χ.colour (e k)) := by
  obtain ⟨M', hM⟩ := F51.SubApi.exists_sub_matrix (M := M) ({i}ᶜ : Set B)
  have hM' : ∀ k l : ↥({i}ᶜ : Set B), M' k l = M (Subtype.val k) (Subtype.val l) := hM
  haveI hfin : Finite M'.Group := F51.SubApi.finite_sub_group cs M' Subtype.val Subtype.val_injective hM'
  obtain ⟨χ', hχ'⟩ := F51.SubApi.exists_sub_bicolouring χ M' Subtype.val Subtype.val_injective hM'
  refine ⟨↥({i}ᶜ : Set B), M'.Group, inferInstance, inferInstance, hfin, M', M'.toCoxeterSystem, χ',
    Subtype.val, Subtype.val_injective, fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, ?_⟩, hM', hχ'⟩
  rintro ⟨k', hk'⟩
  rw [← hk']
  exact k'.2

/-- Removing a leaf `α` (joined only to `β`) from an irreducible diagram leaves an irreducible diagram. -/
theorem irr_of_leaf_removal {B' : Type} (M' : CoxeterMatrix B') (e : B' → B) (he : Function.Injective e)
    {α β : B} (hr : ∀ k, k ≠ α ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hirr : IsIrreducible M) (hαβ : α ≠ β) (hMαβ : M α β ≠ 2) (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) :
    IsIrreducible M' := by
  classical
  obtain ⟨k₀, hk₀⟩ := (hr β).1 (Ne.symm hαβ)
  haveI hne : Nonempty B' := ⟨k₀⟩
  refine ⟨hne, ?_⟩
  -- the degree of `α` is `1`
  have hadj : ∀ a b, (coxeterGraph M).Adj a b ↔ a ≠ b ∧ M a b ≠ 2 := coxeterGraph_adj_iff'' M
  have hdeg : (coxeterGraph M).degree α = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨β, (hadj α β).2 ⟨hαβ, hMαβ⟩, fun j hj => ?_⟩
    obtain ⟨hne', hj2⟩ := (hadj α j).1 hj
    by_contra hjβ
    exact hj2 (hlf j (Ne.symm hne') hjβ)
  have hind := hirr.2.induce_compl_singleton_of_degree_eq_one hdeg
  -- `coxeterGraph M'` is isomorphic to the induced graph
  let f : B' → ↥({α}ᶜ : Set B) := fun k => ⟨e k, (hr (e k)).2 ⟨k, rfl⟩⟩
  have hinj : Function.Injective f := fun k l h => he (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    obtain ⟨k, hk⟩ := (hr b).1 hb
    exact ⟨k, Subtype.ext hk⟩
  let φ : coxeterGraph M' ≃g (coxeterGraph M).induce ({α}ᶜ : Set B) :=
    ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, by
      intro k l
      show (coxeterGraph M).Adj (e k) (e l) ↔ (coxeterGraph M').Adj k l
      rw [hadj, coxeterGraph_adj_iff'' M', hM k l, he.ne_iff]⟩
  exact φ.connected_iff.2 hind

end Realise

section Heart

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}

/-- `G` is a normalised isomorphism (`G(-α) = -α'`,
`G(-β) = -β'`, `α`, `α'` leaves joined only to `β`, `β'`, rank `n ≥ 3`), `ft` its restriction to the links
`Γ(B ∖ α) → Γ(B₂ ∖ α')` (`link_iso`), and `ft = S^s R^k ∘ mapDomain δ_K` by the induction hypothesis.  To prove:
`G = S^s' R^k' ∘ mapDomain δ` on `Φ_{≥-1}`. not imported here yet]: `ft(-β_K) = -β'_K` gives `g' = t ι'^e`,
  `t ∈ {1, τ_{ε(α)}}` on `K'`; `δ₂ := ι'^e δ_K` is a colour-preserving diagram isomorphism `K → K'` with `δ₂ β = β'`
  [O: bookkeeping of the `Equiv`s on the subtypes `↥({α}ᶜ)`, `ι' = opp`, colour preservation of a tree isomorphism].
* (c) `t = 1`: `δ := δ₂ ∪ {α ↦ α'}` is a diagram isomorphism iff `m_{αβ} = m_{α'β'}`: [O] needs `|{u : supp u ⊆ {α,β}}| =
  m + 2` for the rank-2 parabolic (multi-link lemma = `link_vertices` iterated, then `IsoApiAux12.card_aPos_rank2` [P]).
  Then `mapDomain δ` is an isomorphism of cluster complexes for any colourings (`IsoApiAux11.diag_giso` [P]) that agrees with
  `G` on `{-α} ∪ N(-α)`; the components) gives `G = Δ_δ` everywhere.  In rank 2 the same propagation is
  `IsoApiAux12.agree_of_reach` [P] (2-regular connected graph).
* (d) `t = τ_{ε(α)}`: `G(-γ₁) = +γ₁'` for a second neighbour `γ₁` of `β`; `τ' ∘ G` maps `-Π ∖ {-α}` to `-Π' ∖ {-α'}` and
  `-α` to `+α'`; [O] the multi-link lemma (link of `{-γ : -/
theorem heart_extend (hC1 : AllC1) (hC5 : AllC5) (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂)
    {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂} (hn : 3 ≤ Fintype.card B)
    {G : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hG : GIso χ χ₂ G) (α β : B) (α' β' : B₂) (hαβ : α ≠ β) (hMαβ : M α β ≠ 2)
    (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) (hα'β' : α' ≠ β') (hMα'β' : M₂ α' β' ≠ 2)
    (hlf' : ∀ j, j ≠ α' → j ≠ β' → M₂ α' j = 2)
    (hGβ : G (-simpleRoot β) = -simpleRoot β') (hGα : G (-simpleRoot α) = -simpleRoot α')
    {B' W' B₂' W₂' : Type} [Fintype B'] [Group W'] [Finite W'] [Fintype B₂'] [Group W₂'] [Finite W₂']
    {M' : CoxeterMatrix B'} {M₂' : CoxeterMatrix B₂'} {cs' : CoxeterSystem M' W'}
    {cs₂' : CoxeterSystem M₂' W₂'} (χ' : Bicolouring cs') (χ₂' : Bicolouring cs₂') (e : B' → B)
    (e₂ : B₂' → B₂) (he : Function.Injective e) (hr : ∀ k, k ≠ α ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (hc : ∀ k, χ'.colour k = χ.colour (e k))
    (he₂ : Function.Injective e₂) (hr₂ : ∀ k, k ≠ α' ↔ ∃ k', e₂ k' = k)
    (hM₂ : ∀ k l, M₂' k l = M₂ (e₂ k) (e₂ l)) (hc₂ : ∀ k, χ₂'.colour k = χ₂.colour (e₂ k))
    {ft : (B' →₀ ℝ) → (B₂' →₀ ℝ)} (hft : GIso χ' χ₂' ft)
    (hcompat : ∀ v ∈ aPos cs', Finsupp.mapDomain e₂ (ft v) = G (Finsupp.mapDomain e v))
    (hlink : IsoConcl cs' cs₂' χ₂' ft) : IsoConcl cs cs₂ χ₂ G := by
  exact IsoApiAux13.heart_core hC1 hC5 hirr hirr₂ hn hG α β α' β' hαβ hMαβ hlf hα'β' hMα'β' hlf' hGβ hGα χ₂' e
    e₂ he hr hM he₂ hr₂ hM₂ hc₂ hcompat hlink (irr_of_leaf_removal M' e he hr hM hirr hαβ hMαβ hlf)
    (irr_of_leaf_removal M₂' e₂ he₂ hr₂ hM₂ hirr₂ hα'β' hMα'β' hlf')

theorem iso_normalised (hC1 : AllC1) (hC5 : AllC5) (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂)
    {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂} (hn : 3 ≤ Fintype.card B)
    (ih : IsoAt hC1 hC5 (Fintype.card B - 1)) {G : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hG : GIso χ χ₂ G) (α β : B)
    (α' β' : B₂) (hαβ : α ≠ β) (hMαβ : M α β ≠ 2) (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2)
    (hα'β' : α' ≠ β') (hMα'β' : M₂ α' β' ≠ 2) (hlf' : ∀ j, j ≠ α' → j ≠ β' → M₂ α' j = 2)
    (hGβ : G (-simpleRoot β) = -simpleRoot β') (hGα : G (-simpleRoot α) = -simpleRoot α') :
    IsoConcl cs cs₂ χ₂ G := by
  classical
  obtain ⟨B', W', hF', hG', hFin', M', cs', χ', e, he, hr, hM, hc⟩ := exists_link_data χ α
  obtain ⟨B₂', W₂', hF₂', hG₂', hFin₂', M₂', cs₂', χ₂', e₂, he₂, hr₂, hM₂, hc₂⟩ := exists_link_data χ₂ α'
  letI := hF'
  letI := hG'
  haveI := hFin'
  letI := hF₂'
  letI := hG₂'
  haveI := hFin₂'
  have hirr' : IsIrreducible M' := irr_of_leaf_removal M' e he hr hM hirr hαβ hMαβ hlf
  have hirr₂' : IsIrreducible M₂' := irr_of_leaf_removal M₂' e₂ he₂ hr₂ hM₂ hirr₂ hα'β' hMα'β' hlf'
  have hcard : Fintype.card B' = Fintype.card B - 1 := by
    have himage : (Finset.univ : Finset B').image e = Finset.univ.erase α := by
      ext b
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(hr (e k)).2 ⟨k, rfl⟩, trivial⟩
      · rintro ⟨hb, -⟩
        exact (hr b).1 hb
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ he, himage,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ]
  obtain ⟨ft, hft, hcompat⟩ := link_iso (hC1 B W M cs χ) (hC5 B W M cs χ) (hC1 B₂ W₂ M₂ cs₂ χ₂)
    (hC5 B₂ W₂ M₂ cs₂ χ₂) hG α α' hGα χ' e he hr hM hc χ₂' e₂ he₂ hr₂ hM₂ hc₂
  have hlink : IsoConcl cs' cs₂' χ₂' ft :=
    ih B' W' B₂' W₂' M' M₂' cs' cs₂' hirr' hirr₂' χ' χ₂' ft hcard hft
  exact heart_extend hC1 hC5 hirr hirr₂ hn hG α β α' β' hαβ hMαβ hlf hα'β' hMα'β' hlf' hGβ hGα χ' χ₂' e e₂
    he hr hM hc he₂ hr₂ hM₂ hc₂ hft hcompat hlink

theorem iso_step (hC1 : AllC1) (hC5 : AllC5) (hirr : IsIrreducible M) (hirr₂ : IsIrreducible M₂)
    {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂} (hn : 3 ≤ Fintype.card B)
    (ih : IsoAt hC1 hC5 (Fintype.card B - 1)) {F : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hF : GIso χ χ₂ F) :
    IsoConcl cs cs₂ χ₂ F := by
  obtain ⟨α, β, hαβ, hMαβ, hlf⟩ := exists_leaf cs hirr (by omega)
  obtain ⟨k, s, α', β', hα'β', hMα'β', hlf', hG, hGβ, hGα⟩ :=
    normalise hirr hirr₂ (hC1 B W M cs χ) (hC1 B₂ W₂ M₂ cs₂ χ₂) hF α β hαβ hlf
  have hGβ' : (dihFn χ₂ k s ∘ F) (-simpleRoot β) = -simpleRoot β' := hGβ
  have hGα' : (dihFn χ₂ k s ∘ F) (-simpleRoot α) = -simpleRoot α' := hGα
  obtain ⟨δ, hδM, k₁, s₁, hk₁⟩ :=
    iso_normalised hC1 hC5 hirr hirr₂ hn ih hG α β α' β' hαβ hMαβ hlf hα'β' hMα'β' hlf' hGβ' hGα'
  obtain ⟨k', s', hk'⟩ := F51.Base.dih_inv cs₂ hirr₂ χ₂ k s
  obtain ⟨k₃, s₃, hk₃⟩ := F51.Base.dih_comp cs₂ hirr₂ χ₂ k' k₁ s' s₁
  refine ⟨δ, hδM, k₃, s₃, fun a ha => ?_⟩
  have hFa : F a ∈ aPos cs₂ := hF.1.mapsTo ha
  have hda : Finsupp.mapDomain δ a ∈ aPos cs₂ := mapDomain_aPos hirr χ₂ δ hδM a ha
  have e1 := hk' (F a) hFa
  have e2 : (if s then Sphi χ₂ else id) ((Rphi χ₂)^[k] (F a)) =
      (if s₁ then Sphi χ₂ else id) ((Rphi χ₂)^[k₁] (Finsupp.mapDomain δ a)) := hk₁ a ha
  rw [e2] at e1
  rw [← e1]
  exact hk₃ _ hda

end Heart

end IsoApiAux9

end F51
