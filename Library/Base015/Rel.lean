/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Basic
public import Library.Base015.Glue
public import Library.Base015.Cite
public import Library.Base015.Func
public import Library.Base015.Pair
public import Library.Base015.Filt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Rel

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section Helpers

variable {V : Type} [LinearOrder V]

/-- Internal:
if `H~_{n-p}(capLink X N τ) = 0` for every cap face `τ` of size `p ≥ 1`, then `H_n(X_p, X_{p-1}) = 0`. -/
theorem rel_step (X : Finset (Finset V)) (N : Finset V) (hX : IsComplex X) (p : ℕ) (hp : 1 ≤ p)
    (n : ℤ) (h : ∀ τ ∈ capFaces X N p, Subsingleton (homology (capLink X N τ) (n - p))) :
    Subsingleton (relHomology (stage X N p) (stage X N (p - 1)) n) := by
  obtain ⟨e⟩ := Cite.cap_filtration X N hX p hp n
  have : ∀ τ : capFaces X N p, Subsingleton (homology (capLink X N (τ : Finset V)) (n - p)) :=
    fun τ => h τ τ.2
  exact e.toEquiv.subsingleton

/-- `b_n` is onto when `H_n(K, A; ℤ) = 0` (`im b_n = ker j_n = ⊤`: `j_n` maps into a zero group;
`Cite.exact_at_total`). -/
theorem incl_surjective_of_rel (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (n : ℤ) (h : Subsingleton (relHomology K A n)) :
    Function.Surjective (inclHom A K n) := by
  rw [← LinearMap.range_eq_top, Cite.exact_at_total A K hA hK hAK n, LinearMap.ker_eq_top]
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

/-- a cap face of size `p ≥ 1` is a nonempty face inside `N`. -/
theorem mem_capFaces {X : Finset (Finset V)} {N τ : Finset V} {p : ℕ} (hτ : τ ∈ capFaces X N p) :
    τ ∈ X ∧ τ ⊆ N ∧ τ.card = p := by
  unfold capFaces at hτ
  rw [Finset.mem_filter] at hτ
  exact ⟨hτ.1, hτ.2.1, hτ.2.2⟩

/-- INJ-REL with the base written as stage `0` of the cap filtration (no `Fintype`): under the
hypothesis of INJ-REL, `H_i(X, X_0; ℤ) = 0` for every `i < d`. -/
theorem injRel_stage (X : Finset (Finset V)) (N : Finset V) (d : ℤ) (hX : IsComplex X)
    (hL : ∀ ρ ∈ X, ρ ⊆ N → ρ ≠ ∅ → ∀ t : ℤ, t < d - (ρ.card : ℤ) →
      Subsingleton (homology (capLink X N ρ) t)) :
    ∀ i : ℤ, i < d → Subsingleton (relHomology X (stage X N 0) i) := by
  refine Filt.relchain X (stage X N) N.card (fun p _ => Cite.stage_isComplex X N p hX)
    (fun p _ => Cite.stage_subset_succ X N p) (Cite.stage_of_card_le X N N.card le_rfl) d ?_
  intro p hp1 _ n hn
  refine rel_step X N hX p hp1 n ?_
  intro τ hτ
  obtain ⟨hτX, hτN, hτc⟩ := mem_capFaces hτ
  have hne : τ ≠ ∅ := by
    rintro rfl
    rw [Finset.card_empty] at hτc
    omega
  refine hL τ hτX hτN hne (n - p) ?_
  rw [hτc]
  omega

/-- Auxiliary statement. -/
theorem stage_induced_zero (K : Finset (Finset V)) (V0 VA : Finset V) (h : VA ⊆ V0) :
    stage (induced K V0) (V0 \ VA) 0 = induced K VA := by
  ext s
  simp only [stage, induced, Finset.mem_filter, Nat.le_zero, Finset.card_eq_zero]
  constructor
  · rintro ⟨⟨hs, hs0⟩, he⟩
    refine ⟨hs, fun x hx => ?_⟩
    by_contra hxa
    have : x ∈ s ∩ (V0 \ VA) := Finset.mem_inter.2 ⟨hx, Finset.mem_sdiff.2 ⟨hs0 hx, hxa⟩⟩
    rw [he] at this
    exact Finset.notMem_empty x this
  · rintro ⟨hs, hsa⟩
    refine ⟨⟨hs, hsa.trans h⟩, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
    exact fun hx _ => hsa hx

/-- Auxiliary statement. -/
theorem capLink_induced_eq_bLink (K : Finset (Finset V)) (V0 VA β : Finset V) (h : VA ⊆ V0)
    (hβ : β ⊆ V0 \ VA) : capLink (induced K V0) (V0 \ VA) β = bLink K VA β := by
  ext σ
  unfold capLink bLink
  rw [Finset.mem_filter, Finset.mem_filter, F1.Sphere.mem_link, F1.Sphere.mem_induced,
    F1.Sphere.mem_induced]
  constructor
  · rintro ⟨⟨⟨hσK, hσV0⟩, _, hσβK, _⟩, hdis⟩
    refine ⟨hσK, ?_, hσβK⟩
    intro x hx
    by_contra hxa
    exact Finset.disjoint_left.1 hdis hx (Finset.mem_sdiff.2 ⟨hσV0 hx, hxa⟩)
  · rintro ⟨hσK, hσVA, hσβK⟩
    have hβV0 : β ⊆ V0 := fun x hx => (Finset.mem_sdiff.1 (hβ hx)).1
    refine ⟨⟨⟨hσK, hσVA.trans h⟩, ?_, hσβK, Finset.union_subset (hσVA.trans h) hβV0⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxσ hxβ
      exact (Finset.mem_sdiff.1 (hβ hxβ)).2 (hσVA hxσ)
    · rw [Finset.disjoint_left]
      intro x hxσ hx
      exact (Finset.mem_sdiff.1 hx).2 (hσVA hxσ)

end Helpers

section INJRED

variable {V : Type} [LinearOrder V] [Fintype V]

/-- `X` a complex, `N` any vertex set (the non-A atoms), `d`
ANY integer (the library has `d = dim X`; its proof works for every `d`). The hypothesis is "`H~_t(L_ρ; ℤ) = 0` for every `t < d - |ρ|` and every nonempty face `ρ ⊆ N`", with
`L_ρ = {s : Then `H_i(X, X[V \ N]). -/
theorem injRel (X : Finset (Finset V)) (N : Finset V) (d : ℤ) (hX : IsComplex X)
    (hL : ∀ ρ ∈ X, ρ ⊆ N → ρ ≠ ∅ → ∀ t : ℤ, t < d - (ρ.card : ℤ) →
      Subsingleton (homology (capLink X N ρ) t)) :
    ∀ i : ℤ, i < d →
      Subsingleton (relHomology X (induced X Nᶜ) i) ∧ Function.Surjective (inclHom (induced X Nᶜ) X i) := by
  intro i hi
  have hA : IsComplex (induced X Nᶜ) := F1.Sphere.isComplex_induced X Nᶜ hX
  have hAX : induced X Nᶜ ⊆ X := Finset.filter_subset _ _
  have h0 : Subsingleton (relHomology X (induced X Nᶜ) i) := by
    rw [← Cite.stage_zero X N]
    exact injRel_stage X N d hX hL i hi
  exact ⟨h0, incl_surjective_of_rel (induced X Nᶜ) X hA hX hAX i h0⟩

end INJRED

section BRB

variable {V : Type} [LinearOrder V]

/-- The hypothesis is "`H~_t(L_β; -/
theorem brbRel (K : Finset (Finset V)) (V0 VA : Finset V) (d : ℤ) (hK : IsComplex K) (hVA : VA ⊆ V0)
    (hL : ∀ β ∈ K, β ⊆ V0 \ VA → β ≠ ∅ → ∀ t : ℤ, t < d - (β.card : ℤ) →
      Subsingleton (homology (bLink K VA β) t)) :
    ∀ i : ℤ, i < d → BRV (induced K VA) (induced K V0) i ∧ BRB (induced K VA) (induced K V0) i := by
  intro i hi
  have hX : IsComplex (induced K V0) := F1.Sphere.isComplex_induced K V0 hK
  have hKA : IsComplex (induced K VA) := F1.Sphere.isComplex_induced K VA hK
  have hsub : induced K VA ⊆ induced K V0 := by
    intro s hs
    rw [F1.Sphere.mem_induced] at hs ⊢
    exact ⟨hs.1, hs.2.trans hVA⟩
  have hL' : ∀ ρ ∈ induced K V0, ρ ⊆ V0 \ VA → ρ ≠ ∅ → ∀ t : ℤ, t < d - (ρ.card : ℤ) →
      Subsingleton (homology (capLink (induced K V0) (V0 \ VA) ρ) t) := by
    intro ρ hρ hρN hne t ht
    rw [capLink_induced_eq_bLink K V0 VA ρ hVA hρN]
    exact hL ρ ((F1.Sphere.mem_induced K V0 ρ).1 hρ).1 hρN hne t ht
  have h0 : BRV (induced K VA) (induced K V0) i := by
    unfold BRV
    rw [← stage_induced_zero K V0 VA hVA]
    exact injRel_stage (induced K V0) (V0 \ VA) d hX hL' i hi
  exact ⟨h0, incl_surjective_of_rel (induced K VA) (induced K V0) hKA hX hsub i h0⟩

end BRB

end F15.Rel
