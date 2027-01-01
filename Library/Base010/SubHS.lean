/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Defs
public import Library.Base010.Glue
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10.SubHS

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- a homology sphere read at its empty face (the reduced homology of the complex itself). -/
theorem at_empty {L : Finset (Finset V)} {e : ℤ} (h : IsHomologySphere L e) (i : ℤ) :
    (i = e → Nonempty (homology L i ≃ₗ[ℤ] ℤ)) ∧ (i ≠ e → Subsingleton (homology L i)) := by
  have := h.2 ∅ h.1.1 i
  rw [F1.Sphere.link_empty] at this
  simpa using this

/-- the inductive statement of SUB-HS on a finite vertex type, by strong induction on `Δ.card`. -/
theorem subHS_card (hN : LinkNewProp) (hO : LinkOldProp) (hH : StellarHomologyProp)
    (hC : StellarComplexProp) [Fintype V] (k : ℕ) : ∀ (Δ : Finset (Finset V)), Δ.card = k → ∀ (d : ℤ),
    IsHomologySphere Δ d → ∀ (τ : Finset V), τ ∈ Δ → τ.Nonempty → ∀ (n : V), (∀ s ∈ Δ, n ∉ s) →
    IsHomologySphere (stellar Δ τ n) d := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro Δ hk d hΔ τ hτ hne n hn
  refine ⟨hC V Δ τ n hΔ.1 hτ hne hn, ?_⟩
  intro s hs i
  by_cases hse : s = ∅
  · subst hse
    rw [F1.Sphere.link_empty]
    obtain ⟨e⟩ := hH V Δ τ n hΔ.1 hτ hne hn i
    have h0 := hΔ.2 ∅ hΔ.1.1 i
    rw [F1.Sphere.link_empty] at h0
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain ⟨f⟩ := h0.1 hi
      exact ⟨e.trans f⟩
    · have := h0.2 hi
      exact e.toEquiv.injective.subsingleton
  by_cases hns : n ∈ s
  · have hL := hN V Δ d hΔ τ hτ hne n hn s hs hns
    exact at_empty hL i
  · obtain ⟨hsΔ, -, hno, hyes⟩ := hO V Δ τ n hΔ.1 hτ hne hn s hs hns
    by_cases hu : s ∪ τ ∈ Δ
    · obtain ⟨hl, hτs, hne', hn'⟩ := hyes hu
      rw [hl]
      have hsph := F1.Sphere.sphere_link Δ d s hΔ hsΔ
      have hlt : (link Δ s).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2 ⟨s, hsΔ, ?_⟩
        intro hm
        rw [Finset.mem_filter] at hm
        have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.2 hse
        obtain ⟨x, hx⟩ := hsne
        exact Finset.disjoint_left.1 hm.2.1 hx hx
      have := ih _ hlt (link Δ s) rfl (d - s.card) hsph (τ \ s) hτs hne' n hn'
      exact at_empty this i
    · rw [hno hu]
      exact hΔ.2 s hsΔ i

/-- (suggested): SUB-HS on a finite vertex type (induction on `d`; the empty face by
`StellarHomologyProp`, faces with `n` by `LinkNewProp`, other faces by `LinkOldProp` and the induction hypothesis). -/
theorem subHS_fintype (hN : LinkNewProp) (hO : LinkOldProp) (hH : StellarHomologyProp)
    (hC : StellarComplexProp) [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d)
    (τ : Finset V) (hτ : τ ∈ Δ) (hne : τ.Nonempty) (n : V) (hn : ∀ s ∈ Δ, n ∉ s) :
    IsHomologySphere (stellar Δ τ n) d :=
  subHS_card hN hO hH hC Δ.card Δ rfl d hΔ τ hτ hne n hn

theorem subHS_of (hP : PushFacts) (hN : LinkNewProp) (hO : LinkOldProp) (hH : StellarHomologyProp)
    (hC : StellarComplexProp) : StellarSphereProp := by
  intro W _ Δ d hΔ τ hτ hne n hn
  classical
  set S : Finset W := insert n (Δ.biUnion id) with hSdef
  have hsub : ∀ s ∈ Δ, s ⊆ S := fun s hs x hx =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨s, hs, hx⟩)
  obtain ⟨K, hK⟩ := hP.exists_pull W Δ S hsub
  set ι : {x // x ∈ S} ↪o W := OrderEmbedding.subtype (fun x => x ∈ S) with hι
  let τ' : Finset {x // x ∈ S} := τ.subtype (fun x => x ∈ S)
  let n' : {x // x ∈ S} := ⟨n, Finset.mem_insert_self _ _⟩
  have hτmap : τ'.map ι.toEmbedding = τ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, τ', ι]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hsub τ hτ hx⟩, hx, rfl⟩
  have hιn : ι n' = n := rfl
  have hst : stellar Δ τ n = push ι (stellar K τ' n') := by
    rw [← hP.push_stellar, hτmap, hιn, hK]
  have hKs : IsHomologySphere K d := (hP.push_isHomologySphere _ _ ι K d).1 (hK ▸ hΔ)
  have hτ' : τ' ∈ K := by
    have : τ ∈ push ι K := hK ▸ hτ
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 this
    rw [← hτmap] at hteq
    rwa [← Finset.map_inj.1 hteq]
  have hne' : τ'.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hsub τ hτ hx⟩, by simp [τ', hx]⟩
  have hn' : ∀ s ∈ K, n' ∉ s := by
    intro s hs hm
    have hmem : s.map ι.toEmbedding ∈ Δ := hK ▸ Finset.mem_image_of_mem _ hs
    exact hn _ hmem (Finset.mem_map.2 ⟨n', hm, rfl⟩)
  rw [hst]
  exact (hP.push_isHomologySphere _ _ ι _ d).2 (subHS_fintype hN hO hH hC K d hKs τ' hτ' hne' n' hn')

end F10.SubHS
