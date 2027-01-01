/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Defs
public import Library.Base010.Glue
public import Library.Base001.Main
public import Library.Base001.Glue
public import Library.Base004.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10.SubdivAD

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-! ## Internal: the list induction -/

theorem stellarSeq_cons (Γ : Finset (Finset V)) (p : Finset V × V) (L : List (Finset V × V)) :
    stellarSeq Γ (p :: L) = stellarSeq (stellar Γ p.1 p.2) L := rfl

theorem stellarSeq_nil (Γ : Finset (Finset V)) : stellarSeq Γ [] = Γ := rfl

/-- The core induction: invariant along the list. -/
theorem core (hMem : StellarMemProp) (hSph : StellarSphereProp) (hInd : StellarInducedProp)
    (J : Finset (Finset V)) (N : ℤ) (U : Finset V) (X : Finset (Finset V)) (hX : IsComplex X) :
    ∀ (L : List (Finset V × V)) (Γ : Finset (Finset V)), IsHomologySphere Γ N →
      (induced Γ U = (induced J U).filter
        (fun ρ => ∀ τ ∈ minNonFaces J U X, τ ⊆ ρ → τ ∈ L.map Prod.fst)) →
      (L.map Prod.fst).Nodup → (L.map Prod.snd).Nodup →
      (∀ p ∈ L, p.1 ∈ minNonFaces J U X) → (∀ p ∈ L, p.1 ∈ Γ) →
      (∀ p ∈ L, ∀ s ∈ Γ, p.2 ∉ s) → (∀ p ∈ L, p.2 ∉ U) →
      IsHomologySphere (stellarSeq Γ L) N ∧
        induced (stellarSeq Γ L) U = (induced J U).filter
          (fun ρ => ∀ τ ∈ minNonFaces J U X, ¬ τ ⊆ ρ) := by
  classical
  intro L
  induction L with
  | nil =>
    intro Γ hΓ hI _ _ _ _ _ _
    refine ⟨hΓ, ?_⟩
    rw [stellarSeq_nil, hI]
    ext ρ
    simp only [Finset.mem_filter, List.map_nil, List.not_mem_nil]
  | cons p L ih =>
    intro Γ hΓ hI hn1 hn3 hT hF hfr hU
    rw [List.map_cons, List.nodup_cons] at hn1 hn3
    have hpT : p.1 ∈ minNonFaces J U X := hT p (List.mem_cons_self ..)
    have hpX : p.1 ∉ X := by
      unfold minNonFaces at hpT; exact (Finset.mem_filter.1 hpT).2.1
    have hpne : p.1.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro h; rw [h] at hpX; exact hpX hX.1
    have hpΓ : p.1 ∈ Γ := hF p (List.mem_cons_self ..)
    have hpfr : ∀ s ∈ Γ, p.2 ∉ s := hfr p (List.mem_cons_self ..)
    have hpU : p.2 ∉ U := hU p (List.mem_cons_self ..)
    rw [stellarSeq_cons]
    apply ih
    · exact hSph V Γ N hΓ p.1 hpΓ hpne p.2 hpfr
    · rw [hInd V Γ p.1 p.2 hΓ.1 hpΓ hpne hpfr U hpU, hI]
      ext ρ
      simp only [Finset.mem_filter, List.map_cons, List.mem_cons]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun τ hτ hs => ?_⟩
        rcases h2 τ hτ hs with h | h
        · rw [h] at hs; exact (h3 hs).elim
        · exact h
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun τ hτ hs => Or.inr (h2 τ hτ hs)⟩, fun hs => hn1.1 (h2 p.1 hpT hs)⟩
    · exact hn1.2
    · exact hn3.2
    · exact fun q hq => hT q (List.mem_cons_of_mem _ hq)
    · intro q hq
      have hqT : q.1 ∈ minNonFaces J U X := hT q (List.mem_cons_of_mem _ hq)
      rw [hMem]
      refine Or.inl ⟨hF q (List.mem_cons_of_mem _ hq), fun hsub => ?_⟩
      have hne : p.1 ≠ q.1 := by
        rintro h; exact hn1.1 (List.mem_map.2 ⟨q, hq, h.symm⟩)
      unfold minNonFaces at hqT
      exact hpX ((Finset.mem_filter.1 hqT).2.2 p.1 (Finset.mem_powerset.2 hsub) hne)
    · intro q hq s hs
      have hq2 : q.2 ≠ p.2 := by
        rintro h; exact hn3.1 (List.mem_map.2 ⟨q, hq, h⟩)
      rw [hMem] at hs
      rcases hs with ⟨hs, _⟩ | ⟨α, hα, β, hβ, rfl⟩
      · exact hfr q (List.mem_cons_of_mem _ hq) s hs
      · have hqfr := hfr q (List.mem_cons_of_mem _ hq)
        rw [Finset.mem_insert, Finset.mem_union, not_or, not_or]
        refine ⟨hq2, fun h => hqfr p.1 hpΓ ((Finset.ssubset_iff_subset_ne.1 hα).1 h), fun h => ?_⟩
        unfold link at hβ
        exact hqfr β (Finset.mem_filter.1 hβ).1 h
    · exact fun q hq => hU q (List.mem_cons_of_mem _ hq)

/-- The final identification: the faces of `J[U]` containing no minimal non-face are exactly `X`. -/
theorem filter_eq (J : Finset (Finset V)) (hJ : IsComplex J) (U : Finset V) (X : Finset (Finset V))
    (hX : IsComplex X) (hXJ : X ⊆ induced J U) :
    (induced J U).filter (fun ρ => ∀ τ ∈ minNonFaces J U X, ¬ τ ⊆ ρ) = X := by
  classical
  ext ρ
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hρ, hno⟩
    by_contra hρX
    obtain ⟨σ, hσS, hσmin⟩ := Finset.exists_min_image (ρ.powerset.filter (fun s => s ∉ X))
      Finset.card ⟨ρ, Finset.mem_filter.2 ⟨Finset.mem_powerset_self ρ, hρX⟩⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hσS
    apply hno σ _ hσS.1
    unfold minNonFaces
    have hρ' := hρ
    unfold induced at hρ'
    rw [Finset.mem_filter] at hρ'
    refine Finset.mem_filter.2 ⟨?_, hσS.2, fun σ' hσ' hne => ?_⟩
    · unfold induced
      exact Finset.mem_filter.2 ⟨hJ.2 ρ hρ'.1 σ hσS.1, hσS.1.trans hρ'.2⟩
    · by_contra hσ'X
      rw [Finset.mem_powerset] at hσ'
      have hlt : σ'.card < σ.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hσ', hne⟩)
      have := hσmin σ' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hσ'.trans hσS.1), hσ'X⟩)
      omega
  · intro hρ
    refine ⟨hXJ hρ, fun τ hτ hs => ?_⟩
    unfold minNonFaces at hτ
    exact (Finset.mem_filter.1 hτ).2.1 (hX.2 ρ hρ τ hs)

/-- Both conclusions of the core lemma, from the hypotheses of the exports. -/
theorem main (hMem : StellarMemProp) (hSph : StellarSphereProp)
    (hInd : StellarInducedProp)
    (J : Finset (Finset V)) (N : ℤ) (hJ : IsHomologySphere J N) (U : Finset V)
    (X : Finset (Finset V)) (hX : IsComplex X) (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X)
    (L : List (Finset V × V)) (hL1 : (L.map Prod.fst).Nodup)
    (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X) (hL3 : (L.map Prod.snd).Nodup)
    (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s) :
    IsHomologySphere (stellarSeq J L) N ∧ induced (stellarSeq J L) U = X := by
  classical
  have hTJ : ∀ τ ∈ minNonFaces J U X, τ ∈ J := by
    intro τ hτ
    unfold minNonFaces at hτ
    have := (Finset.mem_filter.1 hτ).1
    unfold induced at this
    exact (Finset.mem_filter.1 this).1
  have hc := core hMem hSph hInd J N U X hX L J hJ ?_ hL1 hL3
    (fun p hp => (hL2 p.1).1 (List.mem_map.2 ⟨p, hp, rfl⟩))
    (fun p hp => hTJ p.1 ((hL2 p.1).1 (List.mem_map.2 ⟨p, hp, rfl⟩))) hL4 ?_
  · exact ⟨hc.1, hc.2.trans (filter_eq J hJ.1 U X hX hXJ)⟩
  · ext ρ
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h, fun τ hτ _ => (hL2 τ).2 hτ⟩, fun h => h.1⟩
  · intro p hp hpU
    have h1 := hXJ (hXU p.2 hpU)
    unfold induced at h1
    exact hL4 p hp _ (Finset.mem_filter.1 h1).1 (Finset.mem_singleton_self _)

/-- the library's `subdivAD_sphere`. Then `Σ_X = stellarSeq J L` is a `ℤ`-homology `N`-sphere. -/
theorem subdivAD_sphere' (hMem : StellarMemProp) (hSph : StellarSphereProp)
    (hInd : StellarInducedProp)
    (J : Finset (Finset V)) (N : ℤ) (hJ : IsHomologySphere J N) (U : Finset V)
    (X : Finset (Finset V)) (hX : IsComplex X) (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X)
    (L : List (Finset V × V)) (hL1 : (L.map Prod.fst).Nodup)
    (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X) (hL3 : (L.map Prod.snd).Nodup)
    (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s) :
    IsHomologySphere (stellarSeq J L) N := by
  exact (main hMem hSph hInd J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4).1

/-- the library's `subdivAD_induced`. `Σ_X[U] = X`. -/
theorem subdivAD_induced' (hMem : StellarMemProp) (hSph : StellarSphereProp)
    (hInd : StellarInducedProp)
    (J : Finset (Finset V)) (N : ℤ) (hJ : IsHomologySphere J N) (U : Finset V)
    (X : Finset (Finset V)) (hX : IsComplex X) (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X)
    (L : List (Finset V × V)) (hL1 : (L.map Prod.fst).Nodup)
    (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X) (hL3 : (L.map Prod.snd).Nodup)
    (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s) :
    induced (stellarSeq J L) U = X := by
  exact (main hMem hSph hInd J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4).2

/-- the library's `subdivAD_duality`. for every `i ∈ ℤ`,
`H~_i(X; ℤ) ≅ H~^{N-1-i}(C_X; ℤ)`. -/
theorem subdivAD_duality' (hMem : StellarMemProp) (hSph : StellarSphereProp)
    (hInd : StellarInducedProp)
    [Fintype V] (J : Finset (Finset V)) (N : ℤ) (hJ : IsHomologySphere J N)
    (U : Finset V) (X : Finset (Finset V)) (hX : IsComplex X) (hXJ : X ⊆ induced J U)
    (hXU : ∀ u ∈ U, {u} ∈ X) (L : List (Finset V × V)) (hL1 : (L.map Prod.fst).Nodup)
    (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X) (hL3 : (L.map Prod.snd).Nodup)
    (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s) (i : ℤ) :
    Nonempty (homology X i ≃ₗ[ℤ] cohomology (induced (stellarSeq J L) Uᶜ) (N - 1 - i)) := by
  obtain ⟨hS, h2⟩ := main hMem hSph hInd J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4
  have := F1.alexander_duality (stellarSeq J L) N hS U i
  rw [h2] at this
  exact this

/-- the library's `subdivAD_lowerVanishing`. if `dim X + dim C_X ≤ N - 1`, then `H~_i(X; ℤ) = 0`
for every `i < dim X` (torsion included). -/
theorem subdivAD_lowerVanishing' (hMem : StellarMemProp) (hSph : StellarSphereProp)
    (hInd : StellarInducedProp)
    [Fintype V] (J : Finset (Finset V)) (N : ℤ)
    (hJ : IsHomologySphere J N) (U : Finset V) (X : Finset (Finset V)) (hX : IsComplex X)
    (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X) (L : List (Finset V × V))
    (hL1 : (L.map Prod.fst).Nodup) (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X)
    (hL3 : (L.map Prod.snd).Nodup) (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s)
    (hbal : dim X + dim (induced (stellarSeq J L) Uᶜ) ≤ N - 1) :
    ∀ i : ℤ, i < dim X → Subsingleton (homology X i) := by
  intro i hi
  obtain ⟨e⟩ := subdivAD_duality' hMem hSph hInd J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4 i
  have : IsEmpty (faces (induced (stellarSeq J L) Uᶜ) (N - 1 - i)) := by
    constructor
    rintro ⟨s, hs⟩
    unfold faces at hs
    rw [Finset.mem_filter] at hs
    have hle : s.card ≤ (induced (stellarSeq J L) Uᶜ).sup Finset.card :=
      Finset.le_sup (f := Finset.card) hs.1
    have hc := hs.2
    unfold dim at hbal hi
    omega
  have := F1.Glue.cohomology_subsingleton_of_isEmpty (induced (stellarSeq J L) Uᶜ) (N - 1 - i)
  exact e.toEquiv.subsingleton

/-- the library's `subdivAD_completion`. equality holds, every
facet of `Σ_X` has `dim X + 1` vertices in `U`, and `X` and `C_X` are pure, Cohen–Macaulay and doubly
Cohen–Macaulay over `ℤ`. -/
theorem subdivAD_completion' (hMem : StellarMemProp) (hSph : StellarSphereProp)
    (hInd : StellarInducedProp)
    [Fintype V] (J : Finset (Finset V)) (N : ℤ)
    (hJ : IsHomologySphere J N) (U : Finset V) (X : Finset (Finset V)) (hX : IsComplex X)
    (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X) (L : List (Finset V × V))
    (hL1 : (L.map Prod.fst).Nodup) (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X)
    (hL3 : (L.map Prod.snd).Nodup) (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s)
    (hbal : dim X + dim (induced (stellarSeq J L) Uᶜ) ≤ N - 1) :
    dim X + dim (induced (stellarSeq J L) Uᶜ) = N - 1 ∧
      (∀ σ ∈ facets (stellarSeq J L), ((σ ∩ U).card : ℤ) = dim X + 1) ∧
      (IsPure X ∧ IsCM X ∧ IsDoublyCM X) ∧
      (IsPure (induced (stellarSeq J L) Uᶜ) ∧ IsCM (induced (stellarSeq J L) Uᶜ) ∧
        IsDoublyCM (induced (stellarSeq J L) Uᶜ)) := by
  obtain ⟨hS, h2⟩ := main hMem hSph hInd J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4
  have hdim : dim (induced (stellarSeq J L) U) + dim (induced (stellarSeq J L) Uᶜ) ≤ N - 1 := by
    rw [h2]; exact hbal
  obtain ⟨_, _, heq, hfac⟩ := F4.completion_facets (stellarSeq J L) N U hS hdim
  obtain ⟨hcm1, hcm2⟩ := F4.completion_isCM (stellarSeq J L) N U hS hdim
  obtain ⟨hd1, hd2⟩ := F4.completion_isDoublyCM (stellarSeq J L) N U hS hdim
  rw [h2] at heq hfac hcm1 hd1
  exact ⟨heq, fun σ hσ => (hfac σ hσ).1, ⟨hcm1.1, hcm1.2, hd1⟩, ⟨hcm2.1, hcm2.2, hd2⟩⟩

end F10.SubdivAD
