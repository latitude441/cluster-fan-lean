/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LFR2A1

open F1 SHL

section Defs

variable {V : Type*} [LinearOrder V]

/-- the faces of `K` that do not contain `σ`. -/
def costar (K : Finset (Finset V)) (σ : Finset V) : Finset (Finset V) :=
  K.filter (fun S => ¬ σ ⊆ S)

/-- Explicit data of an interval shelling (the body of `SHL.IvShell`, word for word): facets `Fc i` with `m`
vertices (`i < N`) and restriction faces `τ i ⊆ Fc i` such that the subsets of `Fc i` that lie in `M` and in no
earlier `Fc j` are exactly the sets between `τ i` and `Fc i`; and every set of `M` lies in some `Fc i`. -/
def IvData (M : Finset (Finset V)) (m N : ℕ) (Fc τ : ℕ → Finset V) : Prop :=
  (∀ i < N, (Fc i).card = m ∧ τ i ⊆ Fc i ∧
      ∀ S, S ⊆ Fc i → ((S ∈ M ∧ ∀ j < i, ¬ S ⊆ Fc j) ↔ τ i ⊆ S)) ∧
    ∀ S ∈ M, ∃ i < N, S ⊆ Fc i

/-- `IvData` is the body of the library's `SHL.IvShell` (definitional). -/
theorem ivShell_iff_exists_ivData (M : Finset (Finset V)) (m : ℕ) :
    IvShell M m ↔ ∃ (N : ℕ) (Fc τ : ℕ → Finset V), IvData M m N Fc τ := Iff.rfl

/-- The `a`-th element (from `0`) of a finite set of natural numbers in increasing order. -/
noncomputable def enum (s : Finset ℕ) (a : ℕ) : ℕ :=
  if h : a < s.card then s.orderEmbOfFin rfl ⟨a, h⟩ else 0

end Defs

section Proofs

variable {V : Type*} [LinearOrder V]

lemma enum_mem {s : Finset ℕ} {a : ℕ} (ha : a < s.card) : enum s a ∈ s := by
  rw [enum, dif_pos ha]
  exact Finset.orderEmbOfFin_mem s rfl _

lemma enum_lt {s : Finset ℕ} {a b : ℕ} (hab : a < b) (hb : b < s.card) : enum s a < enum s b := by
  have ha : a < s.card := lt_trans hab hb
  rw [enum, dif_pos ha, enum, dif_pos hb]
  exact (s.orderEmbOfFin rfl).strictMono (show (⟨a, ha⟩ : Fin s.card) < ⟨b, hb⟩ from hab)

lemma lt_of_enum_lt {s : Finset ℕ} {a b : ℕ} (ha : a < s.card) (h : enum s a < enum s b) : a < b := by
  by_contra hba
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hba) with hlt | heq
  · exact absurd h (not_lt.2 (le_of_lt (enum_lt hlt ha)))
  · subst heq; exact lt_irrefl _ h

lemma exists_enum {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : ∃ a < s.card, enum s a = i := by
  have hr : i ∈ Set.range ⇑(s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 hi
  obtain ⟨⟨a, ha⟩, hai⟩ := hr
  exact ⟨a, ha, by rw [enum, dif_pos ha]; exact hai⟩

variable {K : Finset (Finset V)} {m N : ℕ} {Fc τ : ℕ → Finset V}

/-- Every face lies in the interval of the first facet that contains it. -/
lemma first_interval (h : IvData K m N Fc τ) {S : Finset V} (hS : S ∈ K) :
    ∃ i < N, τ i ⊆ S ∧ S ⊆ Fc i ∧ ∀ j < i, ¬ S ⊆ Fc j := by
  classical
  have hex : ∃ i, i < N ∧ S ⊆ Fc i := by
    obtain ⟨i, hi, hSi⟩ := h.2 S hS
    exact ⟨i, hi, hSi⟩
  have hi0 : Nat.find hex < N ∧ S ⊆ Fc (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ S ⊆ Fc j := by
    intro j hj hSj
    exact Nat.find_min hex hj ⟨lt_trans hj hi0.1, hSj⟩
  exact ⟨Nat.find hex, hi0.1, ((h.1 _ hi0.1).2.2 S hi0.2).1 ⟨hS, hmin⟩, hi0.2, hmin⟩

lemma mem_of_interval (h : IvData K m N Fc τ) {i : ℕ} (hi : i < N) {S : Finset V}
    (h1 : τ i ⊆ S) (h2 : S ⊆ Fc i) : S ∈ K ∧ ∀ j < i, ¬ S ⊆ Fc j :=
  ((h.1 i hi).2.2 S h2).2 h1

lemma interval_unique (h : IvData K m N Fc τ) {i j : ℕ} (hi : i < N) (hj : j < N) {S : Finset V}
    (h1 : τ i ⊆ S) (h2 : S ⊆ Fc i) (h3 : τ j ⊆ S) (h4 : S ⊆ Fc j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h2 ((mem_of_interval h hj h3 h4).2 i hij)
  · exact hij
  · exact absurd h4 ((mem_of_interval h hi h1 h2).2 j hij)

/-- (11.3): under (11.2) the costar is the union of the intervals of the facets not containing `σ`. -/
lemma mem_costar_iff (h : IvData K m N Fc τ) {σ : Finset V}
    (h112 : ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) (S : Finset V) :
    S ∈ costar K σ ↔ ∃ i < N, ¬ σ ⊆ Fc i ∧ τ i ⊆ S ∧ S ⊆ Fc i := by
  constructor
  · intro hS
    rw [costar, Finset.mem_filter] at hS
    obtain ⟨i, hi, h1, h2, -⟩ := first_interval h hS.1
    exact ⟨i, hi, fun hσ => hS.2 ((h112 i hi hσ).trans h1), h1, h2⟩
  · rintro ⟨i, hi, hσ, h1, h2⟩
    rw [costar, Finset.mem_filter]
    exact ⟨(mem_of_interval h hi h1 h2).1, fun hσS => hσ (hσS.trans h2)⟩

end Proofs

/--
Hypotheses: `K` is a complex with an interval shelling (facets `Fc i` with `m` vertices, restriction faces `τ i`,
`i < N`), `σ` a nonempty face of `K`, and (11.2): `σ ⊆ Fc i → σ ⊆ τ i` for every `i < N`.
Conclusions: (1) (11.3) a set is a face of the costar iff it lies in the interval `[τ i, Fc i]` of a facet not
containing `σ`; (2) the intervals are disjoint; (3) the retained facets (those not containing `σ`) listed in their
original order, `e 0 < e 1 < ... (4) the costar is a complex, pure and shellable (`SHL.Shellable`),
of the same dimension as `K`. -/
theorem A1_shelling_criterion {V : Type*} [LinearOrder V] (K : Finset (Finset V)) (m N : ℕ)
    (Fc τ : ℕ → Finset V) (σ : Finset V)
    (hK : IsComplex K) (hsh : IvData K m N Fc τ) (hσK : σ ∈ K) (hσ : σ.Nonempty)
    (h112 : ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) :
    (∀ S, S ∈ costar K σ ↔ ∃ i < N, ¬ σ ⊆ Fc i ∧ τ i ⊆ S ∧ S ⊆ Fc i) ∧
    (∀ (S : Finset V) (i j : ℕ), i < N → j < N → τ i ⊆ S → S ⊆ Fc i → τ j ⊆ S → S ⊆ Fc j → i = j) ∧
    (∃ (N' : ℕ) (e : ℕ → ℕ), 0 < N' ∧ (∀ a b, a < b → b < N' → e a < e b) ∧
       (∀ i, (i < N ∧ ¬ σ ⊆ Fc i) ↔ ∃ a < N', e a = i) ∧
       IvData (costar K σ) m N' (fun a => Fc (e a)) (fun a => τ (e a))) ∧
    IsComplex (costar K σ) ∧ Shellable (costar K σ) ∧ dim (costar K σ) = dim K := by
  classical
  have _hσK := hσK
  -- the retained indices
  set s : Finset ℕ := (Finset.range N).filter (fun i => ¬ σ ⊆ Fc i) with hs
  have mem_s : ∀ i, i ∈ s ↔ i < N ∧ ¬ σ ⊆ Fc i := by
    intro i; rw [hs, Finset.mem_filter, Finset.mem_range]
  have hσne : ¬ σ ⊆ ∅ := by
    intro h0; exact hσ.ne_empty (Finset.subset_empty.1 h0)
  -- the costar is a complex
  have hcc : IsComplex (costar K σ) := by
    refine ⟨?_, ?_⟩
    · rw [costar, Finset.mem_filter]; exact ⟨hK.1, hσne⟩
    · intro S hS t hts
      rw [costar, Finset.mem_filter] at hS ⊢
      exact ⟨hK.2 S hS.1 t hts, fun hσt => hS.2 (hσt.trans hts)⟩
  -- the retained shelling
  have hiv : IvData (costar K σ) m s.card (fun a => Fc (enum s a)) (fun a => τ (enum s a)) := by
    refine ⟨?_, ?_⟩
    · intro a ha
      have hi := (mem_s _).1 (enum_mem ha)
      refine ⟨(hsh.1 _ hi.1).1, (hsh.1 _ hi.1).2.1, ?_⟩
      intro S hSF
      constructor
      · rintro ⟨hS, hb⟩
        have hS' := hS
        rw [costar, Finset.mem_filter] at hS'
        apply ((hsh.1 _ hi.1).2.2 S hSF).1
        refine ⟨hS'.1, ?_⟩
        intro j hj hSj
        obtain ⟨i0, hi0, h1, h2, hmin⟩ := first_interval hsh hS'.1
        have hi0j : i0 ≤ j := by
          by_contra hc; exact hmin j (lt_of_not_ge hc) hSj
        have hret : ¬ σ ⊆ Fc i0 := fun hσ0 => hS'.2 ((h112 i0 hi0 hσ0).trans h1)
        obtain ⟨b, hb', hbi⟩ := exists_enum ((mem_s i0).2 ⟨hi0, hret⟩)
        have hlt : enum s b < enum s a := by rw [hbi]; exact lt_of_le_of_lt hi0j hj
        exact hb b (lt_of_enum_lt hb' hlt) (show S ⊆ Fc (enum s b) by rw [hbi]; exact h2)
      · intro h1
        obtain ⟨hSK, hmin⟩ := mem_of_interval hsh hi.1 h1 hSF
        refine ⟨?_, ?_⟩
        · rw [costar, Finset.mem_filter]
          exact ⟨hSK, fun hσS => hi.2 (hσS.trans hSF)⟩
        · intro b hb
          exact hmin _ (enum_lt hb ha)
    · intro S hS
      obtain ⟨i, hi, hσi, h1, h2⟩ := (mem_costar_iff hsh h112 S).1 hS
      obtain ⟨a, ha, hai⟩ := exists_enum ((mem_s i).2 ⟨hi, hσi⟩)
      exact ⟨a, ha, show S ⊆ Fc (enum s a) by rw [hai]; exact h2⟩
  -- the first facet is retained
  have hpos : 0 < s.card := by
    obtain ⟨i, hi, -⟩ := hsh.2 ∅ hK.1
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hi
    have hτ0 : τ 0 ⊆ ∅ :=
      ((hsh.1 0 hN).2.2 ∅ (Finset.empty_subset _)).1 ⟨hK.1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have h0 : 0 ∈ s := (mem_s 0).2 ⟨hN, fun hσ0 => hσne ((h112 0 hN hσ0).trans hτ0)⟩
    exact Finset.card_pos.2 ⟨0, h0⟩

  have hA := HXSHCMAux.interval_shellable V (costar K σ) m hcc ⟨s.card, _, _, hiv⟩
  have hAK := HXSHCMAux.interval_shellable V K m hK ⟨N, Fc, τ, hsh⟩
  refine ⟨mem_costar_iff hsh h112, ?_, ⟨s.card, enum s, hpos, ?_, ?_, hiv⟩, hcc, hA.1, ?_⟩
  · intro S i j hi hj h1 h2 h3 h4
    exact interval_unique hsh hi hj h1 h2 h3 h4
  · intro a b hab hb
    exact enum_lt hab hb
  · intro i
    constructor
    · intro hi; exact exists_enum ((mem_s i).2 hi)
    · rintro ⟨a, ha, rfl⟩; exact (mem_s _).1 (enum_mem ha)
  · have e1 := hA.2
    have e2 := hAK.2
    linarith

end LFR2A1
