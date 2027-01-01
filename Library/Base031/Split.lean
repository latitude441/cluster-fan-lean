/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.CplxGlue
public import Library.Base031.SplitDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace Split

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- if every facet of `Δ` has exactly `e` vertices in `VD`, every face has at most `e`, so the stage
`Δ^{≤e}` of the filtration by `VD` is all of `Δ`. -/
theorem stage_top (Δ : Finset (Finset V)) (VD : Finset V) (e : ℕ)
    (he : ∀ s ∈ facets Δ, (s ∩ VD).card = e) : F6.stage Δ VD e = Δ := by
  unfold F6.stage
  apply Finset.filter_true_of_mem
  intro s hs
  obtain ⟨t, htf, hst⟩ := CplxGlue.facet_above hs
  rw [← he t htf]
  exact Finset.card_le_card (Finset.inter_subset_inter_right hst)

/-- for `τ ⊆ VD`, a facet `t` of `lk_Δ τ` satisfies `|t ∩ VD| + |τ| = e` (the facet
`t ∪ τ` of `Δ` meets `VD` in the disjoint union `(t ∩ VD) ∪ τ`). -/
theorem facet_link_card (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (VD : Finset V) (e : ℕ)
    (he : ∀ s ∈ facets Δ, (s ∩ VD).card = e) (τ : Finset V) (hτVD : τ ⊆ VD) (t : Finset V)
    (ht : t ∈ facets (link Δ τ)) : (t ∩ VD).card + τ.card = e := by
  have hf := CplxGlue.union_mem_facets_of_mem_facets_link Δ hΔ τ t ht
  have htl : t ∈ link Δ τ := (CplxGlue.mem_facets.1 ht).1
  rw [CplxGlue.mem_link] at htl
  have hdisj : Disjoint (t ∩ VD) τ :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left htl.2.1
  have heq : (t ∪ τ) ∩ VD = (t ∩ VD) ∪ τ := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hτVD]
  rw [← he _ hf, heq, Finset.card_union_of_disjoint hdisj]

/-- the statement of `SplitLV V` at a fixed number `e` of `VD`-vertices per facet. -/
def LVAt (V : Type) [LinearOrder V] [Fintype V] (e : ℕ) : Prop :=
  ∀ (Δ : Finset (Finset V)) (d : ℤ), IsCM Δ → IsPure Δ → dim Δ = d - 1 →
    ∀ (VD : Finset V), (∀ s ∈ facets Δ, (s ∩ VD).card = e) →
      ∀ i : ℤ, i < d - 1 - (e : ℤ) → Subsingleton (homology (induced Δ (Finset.univ \ VD)) i)

/-- (one step of the filtration, the relative group): for a cap face size `j' + 1 ≤ e` and the induction
hypothesis at `e - (j' + 1)`, the relative group `H_{i+1}(Δ^{≤j'+1}, Δ^{≤j'})` vanishes for `i < d - 1 - e`. -/
theorem rel_step [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hCM : IsCM Δ) (hp : IsPure Δ)
    (hdim : dim Δ = d - 1) (VD : Finset V) (e : ℕ) (he : ∀ s ∈ facets Δ, (s ∩ VD).card = e) (i : ℤ)
    (hi : i < d - 1 - (e : ℤ)) (j' : ℕ) (hj' : j' + 1 ≤ e) (IH : LVAt V (e - (j' + 1))) :
    Subsingleton (F6.relHomology (F6.stage Δ VD (j' + 1)) (F6.stage Δ VD j') (i + 1)) := by
  have hΔ : IsComplex Δ := hCM.1
  have hrel := CplxGlue.rel_stage_subsingleton Δ VD hΔ (j' + 1) (by omega) (i + 1) (by
    intro τ hτ
    simp only [F6.capFaces, Finset.mem_filter] at hτ
    obtain ⟨hτΔ, hτVD, hτcard⟩ := hτ
    rw [CplxGlue.capLink_eq_induced]
    refine IH (link Δ τ) (d - ((j' + 1 : ℕ) : ℤ)) (CplxGlue.isCM_link Δ hCM τ hτΔ)
      (CplxGlue.isPure_link Δ hΔ hp τ hτΔ) ?_ VD ?_ _ ?_
    · rw [CplxGlue.dim_link_of_isPure Δ hΔ hp τ hτΔ, hdim, hτcard]
      ring
    · intro t ht
      have h1 := facet_link_card Δ hΔ VD e he τ hτVD t ht
      omega
    · push_cast
      omega)
  rwa [Nat.add_sub_cancel] at hrel

/-- (the descent): `H~_i(Δ^{≤e-k}) = 0` for every `k ≤ e`, by induction on `k`. -/
theorem stage_descent [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hCM : IsCM Δ) (hp : IsPure Δ)
    (hdim : dim Δ = d - 1) (VD : Finset V) (e : ℕ) (he : ∀ s ∈ facets Δ, (s ∩ VD).card = e) (i : ℤ)
    (hi : i < d - 1 - (e : ℤ)) (IH : ∀ m < e, LVAt V m) :
    ∀ k : ℕ, k ≤ e → Subsingleton (homology (F6.stage Δ VD (e - k)) i) := by
  have hΔ : IsComplex Δ := hCM.1
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.sub_zero, stage_top Δ VD e he]
    have h := hCM.2 ∅ hΔ.1 i
    rw [CplxGlue.link_empty] at h
    exact h (by omega)
  | succ k ihk =>
    intro hk
    have hprev := ihk (by omega)
    obtain ⟨j', hj'⟩ : ∃ j' : ℕ, e - k = j' + 1 := ⟨e - (k + 1), by omega⟩
    have hj'' : e - (k + 1) = j' := by omega
    rw [hj'']
    rw [hj'] at hprev
    exact CplxGlue.homology_subsingleton_of_rel_succ (F6.stage Δ VD j') (F6.stage Δ VD (j' + 1))
      (F6.stage_isComplex Δ VD j' hΔ) (F6.stage_isComplex Δ VD (j' + 1) hΔ) (F6.stage_subset_succ Δ VD j') i
      hprev (rel_step Δ d hCM hp hdim VD e he i hi j' (by omega) (IH _ (by omega)))

/-- `LVAt V e` for every `e`, by strong induction on `e`. -/
theorem lvAt [Fintype V] (e : ℕ) : LVAt V e := by
  induction e using Nat.strong_induction_on with
  | _ e IH =>
    intro Δ d hCM hp hdim VD he i hi
    have h0 := stage_descent Δ d hCM hp hdim VD e he i hi IH e le_rfl
    rw [Nat.sub_self, F6.stage_zero, ← CplxGlue.induced_univ_sdiff] at h0
    exact h0

/-- `H~_i(Δ[univ \ VD]) = 0` for `i < d - 1 - e`, for every
CM pure `Δ` of dimension `d - 1` whose facets all have `e` vertices in `VD`. -/
theorem splitLV [Fintype V] : SplitLV V := by
  intro Δ d hCM hp hdim VD e he i hi
  exact lvAt e Δ d hCM hp hdim VD he i hi

end Split

end F31
