/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LFFC2

open F1

variable {V : Type*} [DecidableEq V]

/-- the faces `t` of `K` disjoint from `σ` with `t ∪ σ ∈ K`. -/
def link (K : Finset (Finset V)) (σ : Finset V) : Finset (Finset V) :=
  K.filter fun t => Disjoint t σ ∧ t ∪ σ ∈ K

/-- the faces of `K` not containing `v`. -/
def del (K : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  K.filter fun t => v ∉ t

/-- every face has at most `n` vertices and lies in a face with `n` vertices. -/
def IsPureN (K : Finset (Finset V)) (n : ℕ) : Prop :=
  (∀ s ∈ K, s.card ≤ n) ∧ ∀ s ∈ K, ∃ F ∈ K, s ⊆ F ∧ F.card = n

/-- `K` is CM and, for every vertex `v`,
`K - v` is CM of the same dimension as `K`. -/
def DCM (CM : Finset (Finset V) → Prop) (K : Finset (Finset V)) : Prop :=
  CM K ∧ ∀ v, {v} ∈ K → CM (del K v) ∧ dim (del K v) = dim K

/-- links of a Cohen-Macaulay complex over `Z` are Cohen-Macaulay; immediate from the
local-homology definition: a link of a CM complex at a face is CM. -/
def CMLINK (CM : Finset (Finset V) → Prop) : Prop :=
  ∀ K, IsComplex K → CM K → ∀ σ ∈ K, CM (link K σ)

/-- a Cohen-Macaulay complex is pure): a nonempty CM complex is pure. -/
def CMPURE (CM : Finset (Finset V) → Prop) : Prop :=
  ∀ K, IsComplex K → CM K → ∃ n, IsPureN K n

/-- for `v ∉ σ`, `lk_{K-v}(σ) = lk_K(σ) - v`. -/
theorem link_del (K : Finset (Finset V)) (σ : Finset V) (v : V) (hv : v ∉ σ) :
    link (del K v) σ = del (link K σ) v := by
  ext t
  simp only [link, del, Finset.mem_filter, Finset.mem_union, not_or]
  constructor
  · rintro ⟨⟨htK, hvt⟩, hd, hu, -⟩
    exact ⟨⟨htK, hd, hu⟩, hvt⟩
  · rintro ⟨⟨htK, hd, hu⟩, hvt⟩
    exact ⟨⟨htK, hvt⟩, hd, hu, hvt, hv⟩

theorem isComplex_del {K : Finset (Finset V)} (hK : IsComplex K) (v : V) : IsComplex (del K v) := by
  refine ⟨Finset.mem_filter.mpr ⟨hK.1, by simp⟩, ?_⟩
  intro s hs t hts
  obtain ⟨hsK, hvs⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hK.2 s hsK t hts, fun h => hvs (hts h)⟩

theorem isComplex_link {K : Finset (Finset V)} (hK : IsComplex K) {σ : Finset V} (hσ : σ ∈ K) :
    IsComplex (link K σ) := by
  refine ⟨Finset.mem_filter.mpr ⟨hK.1, by simp, by simpa using hσ⟩, ?_⟩
  intro s hs t hts
  obtain ⟨hsK, hd, hu⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨hK.2 s hsK t hts, Finset.disjoint_of_subset_left hts hd, ?_⟩
  exact hK.2 _ hu _ (Finset.union_subset_union hts le_rfl)

theorem dim_of_pure {K : Finset (Finset V)} {n : ℕ} (hK : IsPureN K n) (hne : K.Nonempty) :
    dim K = (n : ℤ) - 1 := by
  unfold dim
  congr 1
  have hle : K.sup Finset.card ≤ n := Finset.sup_le hK.1
  obtain ⟨s, hs⟩ := hne
  obtain ⟨F, hF, -, hFc⟩ := hK.2 s hs
  have hge : n ≤ K.sup Finset.card := hFc ▸ Finset.le_sup (f := Finset.card) hF
  exact_mod_cast le_antisymm hle hge

/-- The link of a face of a pure complex is pure with `|σ|` fewer vertices per facet. -/
theorem pure_link {K : Finset (Finset V)} (hK : IsComplex K) {n : ℕ} (hp : IsPureN K n) {σ : Finset V}
    (hσ : σ ∈ K) : IsPureN (link K σ) (n - σ.card) := by
  constructor
  · intro t ht
    obtain ⟨-, hd, hu⟩ := Finset.mem_filter.mp ht
    have := hp.1 _ hu
    rw [Finset.card_union_of_disjoint hd] at this
    omega
  · intro t ht
    obtain ⟨-, hd, hu⟩ := Finset.mem_filter.mp ht
    obtain ⟨F, hF, htF, hFc⟩ := hp.2 _ hu
    refine ⟨F \ σ, Finset.mem_filter.mpr ⟨hK.2 F hF _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩, ?_, ?_⟩
    · have : F \ σ ∪ σ = F := Finset.sdiff_union_of_subset (Finset.union_subset_right htF)
      rw [this]; exact hF
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨htF (Finset.mem_union_left _ hx), Finset.disjoint_left.mp hd hx⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset_right htF), hFc]

theorem dim_link {K : Finset (Finset V)} (hK : IsComplex K) {n : ℕ} (hp : IsPureN K n) {σ : Finset V}
    (hσ : σ ∈ K) : dim (link K σ) = dim K - σ.card := by
  have hlk := pure_link hK hp hσ
  rw [dim_of_pure hlk ⟨∅, (isComplex_link hK hσ).1⟩, dim_of_pure hp ⟨σ, hσ⟩]
  have := hp.1 σ hσ
  push_cast [Nat.cast_sub this]
  ring

/-- if the complex `K` is doubly CM, every link `lk_K(σ)` (`σ ∈ K`) is doubly CM;
and the combinatorial core used: for every vertex `v` of `lk_K(σ)`, `lk_K(σ) - v = lk_{K-v}(σ)`, of dimension
`dim K - |σ| = dim lk_K(σ)`. -/
theorem FC2 (CM : Finset (Finset V) → Prop) (hlink : CMLINK CM) (hpure : CMPURE CM)
    (K : Finset (Finset V)) (hK : IsComplex K) (hD : DCM CM K) (σ : Finset V) (hσ : σ ∈ K) :
    (∀ v, {v} ∈ link K σ → del (link K σ) v = link (del K v) σ ∧
      dim (link (del K v) σ) = dim K - σ.card ∧ dim (link K σ) = dim K - σ.card) ∧
    DCM CM (link K σ) := by
  have hcore : ∀ v, {v} ∈ link K σ → del (link K σ) v = link (del K v) σ ∧
      dim (link (del K v) σ) = dim K - σ.card ∧ dim (link K σ) = dim K - σ.card := by
    intro v hv
    obtain ⟨-, hd, hu⟩ := Finset.mem_filter.mp hv
    have hvσ : v ∉ σ := Finset.disjoint_singleton_left.mp hd
    have hvK : {v} ∈ K := hK.2 _ hu _ Finset.subset_union_left
    obtain ⟨hCMd, hdimd⟩ := hD.2 v hvK
    have hKd := isComplex_del hK v
    obtain ⟨nd, hpd⟩ := hpure _ hKd hCMd
    obtain ⟨n, hp⟩ := hpure _ hK hD.1
    have hσd : σ ∈ del K v := Finset.mem_filter.mpr ⟨hσ, hvσ⟩
    refine ⟨(link_del K σ v hvσ).symm, ?_, dim_link hK hp hσ⟩
    rw [dim_link hKd hpd hσd, hdimd]
  refine ⟨hcore, hlink K hK hD.1 σ hσ, ?_⟩
  intro v hv
  obtain ⟨hdel, hdim1, hdim2⟩ := hcore v hv
  obtain ⟨-, hd, -⟩ := Finset.mem_filter.mp hv
  have hvσ : v ∉ σ := Finset.disjoint_singleton_left.mp hd
  have hσd : σ ∈ del K v := Finset.mem_filter.mpr ⟨hσ, hvσ⟩
  have hu := (Finset.mem_filter.mp hv).2.2
  have hvK : {v} ∈ K := hK.2 _ hu _ Finset.subset_union_left
  refine ⟨?_, ?_⟩
  · rw [hdel]
    exact hlink _ (isComplex_del hK v) (hD.2 v hvK).1 σ hσd
  · rw [hdel, hdim1, hdim2]

end LFFC2
