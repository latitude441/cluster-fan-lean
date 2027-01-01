/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend
public import Library.Base074.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace E8Shell

open F1 F74

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- it lies in `E` and in the span of no face with fewer than `dim E` rays. -/
def Gen (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (w : U) : Prop :=
  w ∈ E ∧ ∀ F ∈ Φ, ∀ l : ι → ℝ, w = ∑ a ∈ F, l a • ρ a → F.card = Module.finrank ℝ E

/-- `F` is a facet of the fan on which all coordinates of `w` off `A` are negative, `a` in `F ∩ A` has a positive
coordinate, `F'` is the facet on the other side of the wall `F` without `a`. The step goes from `F ∩ A` to `F' ∩ A`. -/
def Cross (ρ : ι → U) (Φ : Finset (Finset ι)) (A : Finset ι) (w : U) (G G' : Finset ι) : Prop :=
  ∃ F ∈ Φ, ∃ F' ∈ Φ, ∃ l : ι → ℝ, ∃ a ∈ F ∩ A, w = ∑ b ∈ F, l b • ρ b ∧ (∀ b ∈ F, b ∉ A → l b < 0) ∧ 0 < l a ∧ F.erase a ⊆ F' ∧ a ∉ F' ∧ F'.card = F.card ∧
    G = F ∩ A ∧ G' = F' ∩ A

def NoCycle (ρ : ι → U) (Φ : Finset (Finset ι)) (A : Finset ι) (w : U) : Prop := ∀ G, ¬ Relation.TransGen (Cross ρ Φ A w) G G

end Defs

/-- the common faces of `D` and `L` are
the faces of the first `k` facets. Then `D` with the cone from `r` over `L` is pure and shellable of the dimension of `D`. -/
def ADDSTAR : Prop :=
  ∀ (V : Type) [LinearOrder V] (D L : Finset (Finset V)) (r : V), (∀ S ∈ D, r ∉ S) → (∀ S ∈ L, r ∉ S) → IsComplex D → IsComplex L → SHL.Shellable D →
    ∀ (N k : ℕ) (T : ℕ → Finset V), SHL.IsShelling L N T → dim L + 1 = dim D → (∀ S, (S ∈ D ∧ S ∈ L) ↔ ∃ i < k, S ⊆ T i) →
      SHL.Shellable (D ∪ L ∪ L.image (insert r)) ∧ dim (D ∪ L ∪ L.image (insert r)) = dim D

/-- the faces without a point of `Q` form a shellable complex, and the link of each point of `Q` in `K`
is shellable of one dimension less. Then `K` is pure and shellable. -/
def DELSET : Prop :=
  ∀ (V : Type) [LinearOrder V] (K : Finset (Finset V)), IsComplex K → ∀ Q : Finset V, (∀ s ∈ K, ∀ q ∈ Q, ∀ q' ∈ Q, q ∈ s → q' ∈ s → q = q') →
    SHL.Shellable (K.filter fun s => Disjoint s Q) →
    (∀ q ∈ Q, {q} ∈ K → SHL.Shellable (link K {q}) ∧ dim (link K {q}) + 1 = dim (K.filter fun s => Disjoint s Q)) →
      SHL.Shellable K ∧ dim K = dim (K.filter fun s => Disjoint s Q)

/-- Then `K` is pure and
shellable, with facets of `n` points. -/
def FLOWLEMMA : Prop :=
  ∀ (V : Type) [LinearOrder V] (K : Finset (Finset V)), IsComplex K → ∀ (n : ℕ) (Fs : Finset (Finset V)) (R : Finset V → Finset V) (rk : Finset V → ℕ),
    (∀ G ∈ Fs, G ∈ K ∧ G.card = n ∧ R G ⊆ G) → (∀ S ∈ K, ∃! G, G ∈ Fs ∧ R G ⊆ S ∧ S ⊆ G) →
    (∀ G ∈ Fs, ∀ a ∈ R G, ∃ G' ∈ Fs, G.erase a ⊆ G' ∧ rk G' < rk G) → SHL.Shellable K ∧ (n : ℤ) = dim K + 1

/-- If for ONE generic
direction the flow has no cycle, then the subcomplex on `A` is pure and shellable, with facets of `s` rays. -/
def FANCLASS : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ →
    ∀ s : ℕ, Module.finrank ℝ E = 2 * s → ∀ A : Finset ι, (∀ c ∈ Φ, (c ∩ A).card ≤ s) → (∀ c ∈ Φ, (c \ A).card ≤ s) →
      ∀ w : U, Gen E ρ Φ w → NoCycle ρ Φ A w → SHL.Shellable (induced Φ A) ∧ (s : ℤ) = dim (induced Φ A) + 1

def UNIT_L85FLOW : Prop := ADDSTAR ∧ DELSET ∧ FLOWLEMMA ∧ FANCLASS

end E8Shell

namespace E8Shell

open F1 SHL

variable {V : Type*} [LinearOrder V]

theorem dim_eq {K : Finset (Finset V)} {n : ℕ} (h1 : ∀ S ∈ K, S.card ≤ n) (h2 : ∃ S ∈ K, S.card = n) : dim K = (n : ℤ) - 1 := by
  have : K.sup Finset.card = n := by
    apply le_antisymm (Finset.sup_le h1)
    obtain ⟨S, hS, rfl⟩ := h2
    exact Finset.le_sup (f := Finset.card) hS
  unfold dim
  rw [this]

theorem card_le_dim {K : Finset (Finset V)} {S : Finset V} (h : S ∈ K) : (S.card : ℤ) ≤ dim K + 1 := by
  have := Finset.le_sup (f := Finset.card) h
  unfold dim
  push_cast
  have h' : ((S.card : ℕ) : ℤ) ≤ ((K.sup Finset.card : ℕ) : ℤ) := by exact_mod_cast this
  linarith

/-- If the faces that
`D` and `L` share are exactly the faces of the first `k` facets of that shelling, then `D` together with the cone from `r` over `L` is pure and shellable of the
dimension of `D`. -/
theorem addStar {D L : Finset (Finset V)} {r : V} (hrD : ∀ S ∈ D, r ∉ S) (hrL : ∀ S ∈ L, r ∉ S) (hDc : IsComplex D) (hLc : IsComplex L)
    (hD : Shellable D) {N k : ℕ} {T : ℕ → Finset V} (hT : IsShelling L N T) (hdim : dim L + 1 = dim D)
    (hseg : ∀ S, (S ∈ D ∧ S ∈ L) ↔ ∃ i < k, S ⊆ T i) :
    Shellable (D ∪ L ∪ L.image (insert r)) ∧ dim (D ∪ L ∪ L.image (insert r)) = dim D := by
  classical
  obtain ⟨M, F, hM, hF1, hF2, hF3⟩ := hD
  obtain ⟨hN, hT1, hT2, hT3⟩ := hT
  have hFr : ∀ i < M, r ∉ F i := fun i hi => hrD _ ((hF1 _).mpr ⟨i, hi, Finset.Subset.refl _⟩)
  have hTL : ∀ i < N, T i ∈ L := fun i hi => (hT1 _).mpr ⟨i, hi, Finset.Subset.refl _⟩
  have hTr : ∀ i < N, r ∉ T i := fun i hi => hrL _ (hTL i hi)
  have hmem : ∀ S, S ∈ D ∪ L ∪ L.image (insert r) ↔ S ∈ D ∨ ∃ i < N, S ⊆ insert r (T i) := by
    intro S
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h | h) | ⟨S', h, rfl⟩)
      · exact Or.inl h
      · obtain ⟨i, hi, h'⟩ := (hT1 S).mp h
        exact Or.inr ⟨i, hi, h'.trans (Finset.subset_insert _ _)⟩
      · obtain ⟨i, hi, h'⟩ := (hT1 S').mp h
        exact Or.inr ⟨i, hi, Finset.insert_subset_insert _ h'⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hr : r ∈ S
        · refine Or.inr ⟨S.erase r, (hT1 _).mpr ⟨i, hi, ?_⟩, Finset.insert_erase hr⟩
          intro x hx
          obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (h h2)).resolve_left h1
        · refine Or.inl (Or.inr ((hT1 _).mpr ⟨i, hi, fun x hx => ?_⟩))
          exact (Finset.mem_insert.mp (h hx)).resolve_left fun hxr => hr (hxr ▸ hx)
  have hcT : ∀ i < N, ((insert r (T i)).card : ℤ) = dim D + 1 := by
    intro i hi
    rw [Finset.card_insert_of_notMem (hTr i hi)]
    push_cast
    rw [hT2 i hi]
    linarith
  have hdimK : dim (D ∪ L ∪ L.image (insert r)) = dim D := by
    have h0 := hF2 0 hM
    rw [dim_eq (n := (F 0).card) (fun S hS => ?_) ⟨F 0, (hmem _).mpr (Or.inl ((hF1 _).mpr ⟨0, hM, Finset.Subset.refl _⟩)), rfl⟩]
    · linarith
    · rcases (hmem S).mp hS with h | ⟨i, hi, h⟩
      · have := card_le_dim h
        have h' : (S.card : ℤ) ≤ (F 0).card := by linarith
        exact_mod_cast h'
      · have h1 : (S.card : ℤ) ≤ (insert r (T i)).card := by exact_mod_cast Finset.card_le_card h
        have h2 := hcT i hi
        have h' : (S.card : ℤ) ≤ (F 0).card := by linarith
        exact_mod_cast h'
  refine ⟨⟨M + N, fun i => if i < M then F i else insert r (T (i - M)), by omega, fun S => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩, hdimK⟩
  · rw [hmem]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · obtain ⟨i, hi, h'⟩ := (hF1 S).mp h
        exact ⟨i, by omega, by simpa only [ite_eq_left hi] using h'⟩
      · refine ⟨M + i, by omega, ?_⟩
        have h1 : ¬ M + i < M := by omega
        have h2 : M + i - M = i := by omega
        simpa only [ite_eq_right h1, h2] using h
    · rintro ⟨i, hi, h⟩
      by_cases h1 : i < M
      · simp only [ite_eq_left h1] at h
        exact Or.inl ((hF1 S).mpr ⟨i, h1, h⟩)
      · simp only [ite_eq_right h1] at h
        exact Or.inr ⟨i - M, by omega, h⟩
  · rw [hdimK]
    by_cases h1 : i < M
    · simp only [ite_eq_left h1]; exact hF2 i h1
    · simp only [ite_eq_right h1]; exact hcT (i - M) (by omega)
  · -- the step inside the star, from the shelling of `L`
    have hstar : ∀ a < N, ∀ b < a, ∃ c < a, T b ∩ T a ⊆ T c ∧ ∃ x ∈ T a, insert r (T c) ∩ insert r (T a) = (insert r (T a)).erase x := by
      intro a ha b hb
      obtain ⟨-, c, hc, h1, x, hx, h2⟩ := hT3 b a hb ha
      refine ⟨c, hc, h1, x, hx, ?_⟩
      have hxr : r ≠ x := fun h => hTr a ha (h ▸ hx)
      rw [← Finset.insert_inter_distrib, h2, Finset.erase_insert_of_ne hxr]
    by_cases hjM : j < M
    · have hiM : i < M := by omega
      obtain ⟨h1, c, hc, h2, h3⟩ := hF3 i j hij hjM
      have hcM : c < M := by omega
      simp only [ite_eq_left hjM, ite_eq_left hiM]
      exact ⟨h1, c, hc, by simpa only [ite_eq_left hcM] using h2, by simpa only [ite_eq_left hcM] using h3⟩
    · obtain ⟨a, rfl⟩ : ∃ a, j = M + a := ⟨j - M, by omega⟩
      have ha : a < N := by omega
      have hja : M + a - M = a := by omega
      simp only [ite_eq_right hjM, hja]
      by_cases hiM : i < M
      · simp only [ite_eq_left hiM]
        have hint : F i ∩ insert r (T a) ⊆ F i ∩ T a := by
          intro x hx
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨h1, (Finset.mem_insert.mp h2).resolve_left fun h => hFr i hiM (h ▸ h1)⟩
        refine ⟨fun h => hFr i hiM (h ▸ Finset.mem_insert_self _ _), ?_⟩
        by_cases hak : a < k
        · obtain ⟨c, hc, h1⟩ := (hF1 (T a)).mp ((hseg (T a)).mpr ⟨a, hak, Finset.Subset.refl _⟩).1
          refine ⟨c, by omega, ?_, r, Finset.mem_insert_self _ _, ?_⟩
          · simp only [ite_eq_left hc]
            exact hint.trans (Finset.inter_subset_right.trans h1)
          · simp only [ite_eq_left hc]
            rw [Finset.erase_insert (hTr a ha), Finset.inter_insert_of_notMem (hFr c hc)]
            exact Finset.inter_eq_right.mpr h1
        · have hS : F i ∩ T a ∈ D ∧ F i ∩ T a ∈ L :=
            ⟨hDc.2 _ ((hF1 _).mpr ⟨i, hiM, Finset.Subset.refl _⟩) _ Finset.inter_subset_left, hLc.2 _ (hTL a ha) _ Finset.inter_subset_right⟩
          obtain ⟨b, hb, h1⟩ := (hseg _).mp hS
          obtain ⟨c, hc, h2, x, hx, h3⟩ := hstar a ha b (by omega)
          have h4 : ¬ M + c < M := by omega
          have h5 : M + c - M = c := by omega
          refine ⟨M + c, by omega, ?_, x, Finset.mem_insert_of_mem hx, ?_⟩
          · simp only [ite_eq_right h4, h5]
            exact hint.trans (((Finset.subset_inter h1 Finset.inter_subset_right).trans h2).trans (Finset.subset_insert _ _))
          · simpa only [ite_eq_right h4, h5] using h3
      · obtain ⟨b, rfl⟩ : ∃ b, i = M + b := ⟨i - M, by omega⟩
        have hib : M + b - M = b := by omega
        simp only [ite_eq_right hiM, hib]
        have hba : b < a := by omega
        obtain ⟨c, hc, h2, x, hx, h3⟩ := hstar a ha b hba
        have h4 : ¬ M + c < M := by omega
        have h5 : M + c - M = c := by omega
        refine ⟨fun h => (hT3 b a hba ha).1 ?_, M + c, by omega, ?_, x, Finset.mem_insert_of_mem hx, ?_⟩
        · rw [← Finset.erase_insert (hTr b (by omega)), h, Finset.erase_insert (hTr a ha)]
        · simp only [ite_eq_right h4, h5]
          rw [← Finset.insert_inter_distrib]
          exact Finset.insert_subset_insert _ h2
        · simpa only [ite_eq_right h4, h5] using h3

/-- all points over one label. `Q` is a set of points, no face of `K` holds two of them. If the faces of `K`
without a point of `Q` form a pure shellable complex, and the link of each point of `Q` in `K` is pure and shellable of one dimension less, then `K` is pure and shellable. -/
theorem delSet {K : Finset (Finset V)} (hK : IsComplex K) (Q : Finset V) (hQ : ∀ s ∈ K, ∀ q ∈ Q, ∀ q' ∈ Q, q ∈ s → q' ∈ s → q = q')
    (hD : Shellable (K.filter fun s => Disjoint s Q))
    (hL : ∀ q ∈ Q, {q} ∈ K → Shellable (link K {q}) ∧ dim (link K {q}) + 1 = dim (K.filter fun s => Disjoint s Q)) :
    Shellable K ∧ dim K = dim (K.filter fun s => Disjoint s Q) := by
  classical
  suffices H : ∀ P ⊆ Q, Shellable (K.filter fun s => Disjoint s (Q \ P)) ∧ dim (K.filter fun s => Disjoint s (Q \ P)) = dim (K.filter fun s => Disjoint s Q) by
    have h := H Q (Finset.Subset.refl _)
    simpa using h
  intro P
  induction P using Finset.induction_on with
  | empty => intro _; simpa using hD
  | insert q P hqP ih =>
    intro hsub
    have hqQ : q ∈ Q := hsub (Finset.mem_insert_self _ _)
    obtain ⟨ih1, ih2⟩ := ih fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hset : ∀ s : Finset V, Disjoint s (Q \ insert q P) ↔ (Disjoint s (Q \ P) ∨ (q ∈ s ∧ Disjoint (s.erase q) (Q \ P))) := by
      intro s
      simp only [Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro h
        by_cases hq : q ∈ s
        · exact Or.inr ⟨hq, fun x hx hx' => h hx.2 ⟨hx'.1, fun h' => h'.elim hx.1 hx'.2⟩⟩
        · exact Or.inl fun x hx hx' => h hx ⟨hx'.1, fun h' => h'.elim (fun e => hq (e ▸ hx)) hx'.2⟩
      · rintro (h | ⟨-, h⟩) x hx hx'
        · exact h hx ⟨hx'.1, fun h' => hx'.2 (Or.inr h')⟩
        · exact h ⟨fun e => hx'.2 (Or.inl e), hx⟩ ⟨hx'.1, fun h' => hx'.2 (Or.inr h')⟩
    by_cases hqK : {q} ∈ K
    · obtain ⟨⟨N, T, hT⟩, hdim⟩ := hL q hqQ hqK
      have hlk : ∀ s, s ∈ link K {q} ↔ q ∉ s ∧ insert q s ∈ K := by
        intro s
        simp only [link, Finset.mem_filter, Finset.disjoint_singleton_right, Finset.union_singleton]
        exact ⟨fun h => h.2, fun h => ⟨hK.2 _ h.2 _ (Finset.subset_insert _ _), h⟩⟩
      have hlQ : ∀ s ∈ link K {q}, Disjoint s Q := by
        intro s hs
        obtain ⟨h1, h2⟩ := (hlk s).mp hs
        rw [Finset.disjoint_left]
        intro x hx hxQ
        exact h1 (hQ _ h2 x hxQ q hqQ (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) ▸ hx)
      have hlD : ∀ s ∈ link K {q}, s ∈ K.filter fun s => Disjoint s (Q \ P) := fun s hs =>
        Finset.mem_filter.mpr ⟨hK.2 _ ((hlk s).mp hs).2 _ (Finset.subset_insert _ _), (hlQ s hs).mono_right Finset.sdiff_subset⟩
      have hqD : ∀ s ∈ K.filter fun s => Disjoint s (Q \ P), q ∉ s := fun s hs hq =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp hs).2 hq (Finset.mem_sdiff.mpr ⟨hqQ, hqP⟩)
      have hcomp : ∀ R : Finset V, IsComplex (K.filter fun s => Disjoint s R) := fun R =>
        ⟨Finset.mem_filter.mpr ⟨hK.1, Finset.disjoint_empty_left _⟩, fun s hs t ht =>
          Finset.mem_filter.mpr ⟨hK.2 s (Finset.mem_filter.mp hs).1 t ht, (Finset.mem_filter.mp hs).2.mono_left ht⟩⟩
      have hlc : IsComplex (link K {q}) :=
        ⟨(hlk _).mpr ⟨Finset.notMem_empty _, by simpa using hqK⟩, fun s hs t ht =>
          (hlk t).mpr ⟨fun h => ((hlk s).mp hs).1 (ht h), hK.2 _ ((hlk s).mp hs).2 _ (Finset.insert_subset_insert _ ht)⟩⟩
      have hfin : (K.filter fun s => Disjoint s (Q \ insert q P)) =
          (K.filter fun s => Disjoint s (Q \ P)) ∪ link K {q} ∪ (link K {q}).image (insert q) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · intro hs
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs
          rcases (hset s).mp h2 with h | ⟨h, -⟩
          · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨h1, h⟩))
          · exact Or.inr ⟨s.erase q, (hlk _).mpr ⟨Finset.notMem_erase _ _, by rwa [Finset.insert_erase h]⟩, Finset.insert_erase h⟩
        · rintro ((h | h) | ⟨t, h, rfl⟩)
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (hset s).mpr (Or.inl (Finset.mem_filter.mp h).2)⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hlD s h)).1, (hset s).mpr (Or.inl (Finset.mem_filter.mp (hlD s h)).2)⟩
          · obtain ⟨h1, h2⟩ := (hlk t).mp h
            refine Finset.mem_filter.mpr ⟨h2, (hset _).mpr (Or.inr ⟨Finset.mem_insert_self _ _, ?_⟩)⟩
            rw [Finset.erase_insert h1]
            exact (Finset.mem_filter.mp (hlD t h)).2
      have hres := addStar (r := q) hqD (fun s hs => ((hlk s).mp hs).1) (hcomp _) hlc ih1 hT (by rw [ih2]; exact hdim)
        (fun S => ⟨fun h => (hT.2.1 S).mp h.2, fun h => ⟨hlD S ((hT.2.1 S).mpr h), (hT.2.1 S).mpr h⟩⟩)
      rw [hfin]
      exact ⟨hres.1, hres.2.trans ih2⟩
    · have hfin : (K.filter fun s => Disjoint s (Q \ insert q P)) = K.filter fun s => Disjoint s (Q \ P) := by
        apply Finset.filter_congr
        intro s hs
        rw [hset]
        exact ⟨fun h => h.elim id fun h' => absurd (hK.2 s hs _ (Finset.singleton_subset_iff.mpr h'.1)) hqK, Or.inl⟩
      rw [hfin]
      exact ⟨ih1, ih2⟩

/-- Suppose every face `S` of `K` lies in exactly one interval `R G ⊆ S ⊆ G`,
and for every `G` in `Fs` and `a` in `R G` there is `G'` in `Fs` that contains `G` without `a` and has a smaller value `ρ G' < ρ G` (this is what "the flow has no cycle"
gives). Then `K` is pure and shellable, with facets of `n` vertices. -/
theorem flow {K : Finset (Finset V)} (hK : IsComplex K) {n : ℕ} (Fs : Finset (Finset V)) (R : Finset V → Finset V) (ρ : Finset V → ℕ)
    (hFs : ∀ G ∈ Fs, G ∈ K ∧ G.card = n ∧ R G ⊆ G) (hpart : ∀ S ∈ K, ∃! G, G ∈ Fs ∧ R G ⊆ S ∧ S ⊆ G)
    (hstep : ∀ G ∈ Fs, ∀ a ∈ R G, ∃ G' ∈ Fs, G.erase a ⊆ G' ∧ ρ G' < ρ G) : Shellable K ∧ (n : ℤ) = dim K + 1 := by
  classical
  -- the facets in a list with increasing `ρ`
  let l := Fs.toList.mergeSort fun a b => decide (ρ a ≤ ρ b)
  have hl : ∀ G, G ∈ l ↔ G ∈ Fs := fun G => by simp [l]
  have hnd : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hso : l.Pairwise fun a b => ρ a ≤ ρ b := by
    have := List.pairwise_mergeSort (le := fun a b => decide (ρ a ≤ ρ b)) (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) Fs.toList
    exact this.imp fun h => by simpa using h
  have hget : ∀ i (hi : i < l.length), l.getD i ∅ = l[i] := fun i hi => by simp [List.getD, hi]
  have hmono : ∀ i j, i < l.length → j < l.length → ρ (l.getD i ∅) < ρ (l.getD j ∅) → i < j := by
    intro i j hi hj h
    rw [hget i hi, hget j hj] at h
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h' | h'
    · have := List.pairwise_iff_getElem.mp hso j i hj hi h'
      omega
    · subst h'
      omega
  have hin : ∀ i < l.length, l.getD i ∅ ∈ Fs := fun i hi => by rw [hget i hi]; exact (hl _).mp (List.getElem_mem hi)
  have hidx : ∀ G ∈ Fs, ∃ i < l.length, l.getD i ∅ = G := fun G hG => by
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem ((hl G).mpr hG)
    exact ⟨i, hi, (hget i hi).trans h⟩
  have hinj : ∀ i j, i < l.length → j < l.length → l.getD i ∅ = l.getD j ∅ → i = j := fun i j hi hj h => by
    rw [hget i hi, hget j hj] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  refine HXSHCMAux.interval_shellable V K n hK ⟨l.length, fun i => l.getD i ∅, fun i => R (l.getD i ∅), fun i hi => ⟨(hFs _ (hin i hi)).2.1, (hFs _ (hin i hi)).2.2, fun S hS => ?_⟩, fun S hS => ?_⟩
  · constructor
    · rintro ⟨-, h2⟩ a ha
      by_contra haS
      obtain ⟨G', hG', h3, h4⟩ := hstep _ (hin i hi) a ha
      obtain ⟨j, hj, rfl⟩ := hidx G' hG'
      exact h2 j (hmono j i hj hi h4) (fun x hx => h3 (Finset.mem_erase.mpr ⟨fun h => haS (h ▸ hx), hS hx⟩))
    · intro hR
      have hSK : S ∈ K := hK.2 _ (hFs _ (hin i hi)).1 _ hS
      refine ⟨hSK, fun j => ?_⟩
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hji hSj
        have hj : j < l.length := by omega
        have hne : ¬ R (l.getD j ∅) ⊆ S := fun h =>
          absurd (hinj j i hj hi ((hpart S hSK).unique ⟨hin j hj, h, hSj⟩ ⟨hin i hi, hR, hS⟩)) (by omega)
        obtain ⟨a, ha, haS⟩ := Finset.not_subset.mp hne
        obtain ⟨G', hG', h3, h4⟩ := hstep _ (hin j hj) a ha
        obtain ⟨m, hm, rfl⟩ := hidx G' hG'
        have hmj := hmono m j hm hj h4
        exact ih m hmj (by omega) (fun x hx => h3 (Finset.mem_erase.mpr ⟨fun h => haS (h ▸ hx), hSj hx⟩))
  · obtain ⟨G, ⟨h1, -, h3⟩, -⟩ := hpart S hS
    obtain ⟨i, hi, rfl⟩ := hidx G h1
    exact ⟨i, hi, h3⟩

end E8Shell

namespace E8Shell

open F1 F74

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- coordinates on a face of the fan are unique -/
theorem coord_unique {ρ : ι → U} {c : Finset ι} (h : LinearIndependent ℝ (fun a : c => ρ (a : ι))) {l m : ι → ℝ}
    (hlm : ∑ a ∈ c, l a • ρ a = ∑ a ∈ c, m a • ρ a) : ∀ a ∈ c, l a = m a := by
  have h1 : ∑ a : c, (l a - m a) • ρ (a : ι) = 0 := by
    rw [Finset.sum_coe_sort c fun a => (l a - m a) • ρ a]
    simp only [sub_smul, Finset.sum_sub_distrib, hlm, sub_self]
  intro a ha
  have := Fintype.linearIndependent_iff.mp h (fun a => l a - m a) h1 ⟨a, ha⟩
  linarith

/-- a sum over a subset, as a sum over the face with zeros -/
theorem sum_zero_off {ρ : ι → U} {c d : Finset ι} (h : d ⊆ c) (l : ι → ℝ) :
    ∑ a ∈ d, l a • ρ a = ∑ a ∈ c, (if a ∈ d then l a else 0) • ρ a := by
  rw [← Finset.sum_subset h (f := fun a => (if a ∈ d then l a else 0) • ρ a)]
  · exact Finset.sum_congr rfl fun a ha => by simp [ha]
  · intro a _ ha
    simp [ha]

theorem exists_far {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {w : U} (hw : w ∈ E) {S : Finset ι} (hS : S ∈ Φ) :
    ∃ F ∈ Φ, S ⊆ F ∧ ∃ l : ι → ℝ, w = ∑ a ∈ F, l a • ρ a ∧ ∀ a ∈ F, a ∉ S → l a ≤ 0 := by
  classical
  obtain ⟨-, hE, hind, hint, hcov⟩ := hF
  set p := ∑ a ∈ S, ρ a with hp
  have hpE : p ∈ E := Submodule.sum_mem _ fun a ha => hE S hS a ha
  have hx : ∀ n : ℕ, ∃ c : {c // c ∈ Φ}, (n : ℝ) • p - w ∈ coneOf ρ c.1 := fun n => by
    obtain ⟨c, hc, h⟩ := hcov _ (E.sub_mem (E.smul_mem (n : ℝ) hpE) hw)
    exact ⟨⟨c, hc⟩, h⟩
  choose f hf using hx
  obtain ⟨⟨F, hFΦ⟩, hinf⟩ := Finite.exists_infinite_fiber f
  have hinf' : (f ⁻¹' {⟨F, hFΦ⟩}).Infinite := Set.infinite_coe_iff.mp hinf
  have hbig : ∀ N : ℕ, ∃ n, N < n ∧ (n : ℝ) • p - w ∈ coneOf ρ F := fun N => by
    obtain ⟨n, hn, hN⟩ := hinf'.exists_gt N
    refine ⟨n, hN, ?_⟩
    have := hf n
    rwa [show f n = ⟨F, hFΦ⟩ from hn] at this
  obtain ⟨n0, -, l0, hl0, he0⟩ := hbig 0
  obtain ⟨n1, h01, l1, hl1, he1⟩ := hbig n0
  have hd : (0 : ℝ) < (n1 : ℝ) - n0 := by
    have : (n0 : ℝ) < n1 := by exact_mod_cast h01
    linarith
  let m : ι → ℝ := fun a => (l1 a - l0 a) / ((n1 : ℝ) - n0)
  have hpm : p = ∑ a ∈ F, m a • ρ a := by
    have h1 : ((n1 : ℝ) - n0) • p = ∑ a ∈ F, (l1 a - l0 a) • ρ a := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← he1, ← he0]
      abel
    have h2 : p = ((n1 : ℝ) - n0)⁻¹ • ∑ a ∈ F, (l1 a - l0 a) • ρ a := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    rw [h2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]; congr 1; simp only [m]; ring
  let lw : ι → ℝ := fun a => n0 * m a - l0 a
  have hwl : w = ∑ a ∈ F, lw a • ρ a := by
    simp only [lw, sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [← Finset.smul_sum, ← hpm, ← he0]
    abel
  have hrep : ∀ n : ℕ, (n : ℝ) • p - w = ∑ a ∈ F, (n * m a - lw a) • ρ a := fun n => by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [← Finset.smul_sum, ← hpm, ← hwl]
  have hge : ∀ N : ℕ, ∃ n, N < n ∧ ∀ a ∈ F, 0 ≤ n * m a - lw a := fun N => by
    obtain ⟨n, hn, l, hl, he⟩ := hbig N
    refine ⟨n, hn, fun a ha => ?_⟩
    rw [coord_unique (hind F hFΦ) ((hrep n).symm.trans he) a ha]
    exact hl a ha
  have hm : ∀ a ∈ F, 0 ≤ m a := by
    intro a ha
    by_contra hneg
    push Not at hneg
    obtain ⟨N, hN⟩ := exists_nat_gt (lw a / m a)
    obtain ⟨n, hn, h⟩ := hge N
    have h1 : lw a / m a < n := hN.trans (by exact_mod_cast hn)
    have h2 := (div_lt_iff_of_neg hneg).mp h1
    linarith [h a ha]
  have hpS : p = ∑ a ∈ S, (1 : ℝ) • ρ a := by simp [hp]
  have hpc : p ∈ coneOf ρ (S ∩ F) := by
    rw [← hint S hS F hFΦ]
    exact ⟨⟨fun _ => 1, fun _ _ => zero_le_one, hpS⟩, ⟨m, hm, hpm⟩⟩
  obtain ⟨q, -, hq⟩ := hpc
  rw [sum_zero_off Finset.inter_subset_left] at hq
  have hSF : S ⊆ F := fun a ha => by
    have h1 := coord_unique (hind S hS) (hpS.symm.trans hq) a ha
    by_contra h
    rw [ite_eq_right (fun h' => h (Finset.mem_inter.mp h').2)] at h1
    exact one_ne_zero h1
  refine ⟨F, hFΦ, hSF, lw, hwl, fun a ha haS => ?_⟩
  have h1 := coord_unique (hind F hFΦ) (hpm.symm.trans (hpS.trans (sum_zero_off hSF fun _ => 1))) a ha
  rw [ite_eq_right haS] at h1
  obtain ⟨n, -, h⟩ := hge 0
  have := h a ha
  rw [h1] at this
  linarith

/-- the face of `exists_far` is unique when all the coordinates off `S` are negative -/
theorem unique_far {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {w : U} {S F F' : Finset ι} (hFΦ : F ∈ Φ) (hF' : F' ∈ Φ)
    (hS : S ⊆ F) (hS' : S ⊆ F') {l l' : ι → ℝ} (hl : w = ∑ a ∈ F, l a • ρ a) (hl' : w = ∑ a ∈ F', l' a • ρ a) (hn : ∀ a ∈ F, a ∉ S → l a < 0)
    (hn' : ∀ a ∈ F', a ∉ S → l' a < 0) : F = F' := by
  classical
  obtain ⟨-, -, hind, hint, -⟩ := hF
  obtain ⟨n, hN⟩ := exists_nat_gt (∑ a ∈ F, |l a| + ∑ a ∈ F', |l' a|)
  have hb1 : ∀ a ∈ F, l a < n := fun a ha => by
    have h1 := Finset.single_le_sum (f := fun a => |l a|) (fun _ _ => abs_nonneg _) ha
    have h2 : 0 ≤ ∑ a ∈ F', |l' a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have := le_abs_self (l a)
    linarith
  have hb2 : ∀ a ∈ F', l' a < n := fun a ha => by
    have h1 := Finset.single_le_sum (f := fun a => |l' a|) (fun _ _ => abs_nonneg _) ha
    have h2 : 0 ≤ ∑ a ∈ F, |l a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have := le_abs_self (l' a)
    linarith
  set x := (n : ℝ) • (∑ a ∈ S, (1 : ℝ) • ρ a) - w with hx
  have hr : ∀ (G : Finset ι) (g : ι → ℝ), S ⊆ G → w = ∑ a ∈ G, g a • ρ a → x = ∑ a ∈ G, (n * (if a ∈ S then 1 else 0) - g a) • ρ a := by
    intro G g hSG hg
    rw [hx, sum_zero_off hSG fun _ => 1]
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [← Finset.smul_sum, ← hg]
  have hpos : ∀ (G : Finset ι) (g : ι → ℝ), (∀ a ∈ G, g a < n) → (∀ a ∈ G, a ∉ S → g a < 0) → ∀ a ∈ G, 0 < n * (if a ∈ S then (1 : ℝ) else 0) - g a := by
    intro G g h1 h2 a ha
    by_cases h : a ∈ S
    · rw [ite_eq_left h]; linarith [h1 a ha]
    · rw [ite_eq_right h]; linarith [h2 a ha h]
  have hc : x ∈ coneOf ρ (F ∩ F') := by
    rw [← hint F hFΦ F' hF']
    exact ⟨⟨_, fun a ha => (hpos F l hb1 hn a ha).le, hr F l hS hl⟩, ⟨_, fun a ha => (hpos F' l' hb2 hn' a ha).le, hr F' l' hS' hl'⟩⟩
  obtain ⟨q, -, hq⟩ := hc
  apply Finset.Subset.antisymm
  · intro a ha
    have h1 := coord_unique (hind F hFΦ) ((hr F l hS hl).symm.trans (hq.trans (sum_zero_off Finset.inter_subset_left q))) a ha
    by_contra h
    rw [ite_eq_right (fun h' => h (Finset.mem_inter.mp h').2)] at h1
    exact (hpos F l hb1 hn a ha).ne' h1
  · intro a ha
    have h1 := coord_unique (hind F' hF') ((hr F' l' hS' hl').symm.trans (hq.trans (sum_zero_off Finset.inter_subset_right q))) a ha
    by_contra h
    rw [ite_eq_right (fun h' => h (Finset.mem_inter.mp h').1)] at h1
    exact (hpos F' l' hb2 hn' a ha).ne' h1

/-- a natural number that drops at each step excludes a cycle; this is the form in which a finite table can enter -/
theorem noCycle_of_rank {ρ : ι → U} {Φ : Finset (Finset ι)} {A : Finset ι} {w : U} (rk : Finset ι → ℕ) (h : ∀ G G', Cross ρ Φ A w G G' → rk G' < rk G) :
    NoCycle ρ Φ A w := by
  have H : ∀ G G', Relation.TransGen (Cross ρ Φ A w) G G' → rk G' < rk G := by
    intro G G' hG
    induction hG with
    | single h1 => exact h _ _ h1
    | tail _ h1 ih => exact (h _ _ h1).trans ih
  exact fun G hG => lt_irrefl _ (H G G hG)

theorem fanShell {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {s : ℕ} (hs : Module.finrank ℝ E = 2 * s) (A : Finset ι)
    (hA : ∀ c ∈ Φ, (c ∩ A).card ≤ s) (hB : ∀ c ∈ Φ, (c \ A).card ≤ s) {w : U} (hw : Gen E ρ Φ w) (hac : NoCycle ρ Φ A w) :
    SHL.Shellable (induced Φ A) ∧ (s : ℤ) = dim (induced Φ A) + 1 := by
  classical
  obtain ⟨hwE, hgen⟩ := hw
  have hΦ := hF.1
  have hcard : ∀ F ∈ Φ, F.card = 2 * s → (F ∩ A).card = s := fun F hFΦ h => by
    have h1 := hA F hFΦ
    have h2 := hB F hFΦ
    have h3 := Finset.card_inter_add_card_sdiff F A
    omega
  have hne : ∀ F ∈ Φ, ∀ l : ι → ℝ, w = ∑ a ∈ F, l a • ρ a → ∀ a ∈ F, l a ≠ 0 := by
    intro F hFΦ l hl a ha h0
    have h1 : w = ∑ b ∈ F.erase a, l b • ρ b := by rw [hl, ← Finset.add_sum_erase F _ ha, h0, zero_smul, zero_add]
    have h2 := hgen _ (hΦ.2 F hFΦ _ (Finset.erase_subset a F)) l h1
    have h3 := hgen F hFΦ l hl
    have h4 := Finset.card_erase_lt_of_mem ha
    omega
  let K := induced Φ A
  have hKm : ∀ S, S ∈ K ↔ S ∈ Φ ∧ S ⊆ A := fun S => Finset.mem_filter
  have hK : IsComplex K := ⟨(hKm _).mpr ⟨hΦ.1, Finset.empty_subset _⟩, fun S hS t ht => (hKm t).mpr ⟨hΦ.2 S ((hKm S).mp hS).1 t ht, ht.trans ((hKm S).mp hS).2⟩⟩
  -- the pairs (facet of the fan, coordinates of w) over a face G of the class
  let P : Finset ι → Finset ι → (ι → ℝ) → Prop := fun G F l => F ∈ Φ ∧ w = ∑ b ∈ F, l b • ρ b ∧ (∀ b ∈ F, b ∉ A → l b < 0) ∧ G = F ∩ A
  let Fs := K.filter fun G => ∃ F l, P G F l
  let R : Finset ι → Finset ι := fun G => G.filter fun a => ∃ F l, P G F l ∧ 0 < l a
  have hPcard : ∀ G F l, P G F l → G.card = s := fun G F l h => by
    rw [h.2.2.2]
    exact hcard F h.1 ((hgen F h.1 l h.2.1).trans hs)
  have hR : ∀ G F l, P G F l → ∀ a, a ∈ R G ↔ a ∈ G ∧ 0 < l a := by
    intro G F l h a
    constructor
    · intro ha
      obtain ⟨haG, F1, l1, h1, h2⟩ := Finset.mem_filter.mp ha
      refine ⟨haG, ?_⟩
      have hsub : ∀ F l, P G F l → G ⊆ F ∧ ∀ b ∈ F, b ∉ G → l b < 0 := fun F l h =>
        ⟨by rw [h.2.2.2]; exact Finset.inter_subset_left, fun b hb hbG => h.2.2.1 b hb fun hbA => hbG (by rw [h.2.2.2]; exact Finset.mem_inter.mpr ⟨hb, hbA⟩)⟩
      have hFF : F = F1 := unique_far hF h.1 h1.1 (hsub F l h).1 (hsub F1 l1 h1).1 h.2.1 h1.2.1 (hsub F l h).2 (hsub F1 l1 h1).2
      subst hFF
      rw [coord_unique (hF.2.2.1 F h.1) (h.2.1.symm.trans h1.2.1) a ((hsub F l h).1 haG)]
      exact h2
    · rintro ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨h1, F, l, h, h2⟩
  have hPFs : ∀ G F l, P G F l → G ∈ Fs := fun G F l h =>
    Finset.mem_filter.mpr ⟨(hKm G).mpr (by rw [h.2.2.2]; exact ⟨hΦ.2 F h.1 _ Finset.inter_subset_left, Finset.inter_subset_right⟩), F, l, h⟩
  -- every face lies in exactly one interval
  have hpart : ∀ S ∈ K, ∃! G, G ∈ Fs ∧ R G ⊆ S ∧ S ⊆ G := by
    intro S hS
    obtain ⟨hSΦ, hSA⟩ := (hKm S).mp hS
    obtain ⟨F, hFΦ, hSF, l, hl, hle⟩ := exists_far hF hwE hSΦ
    have hlt : ∀ a ∈ F, a ∉ S → l a < 0 := fun a ha haS => lt_of_le_of_ne (hle a ha haS) (hne F hFΦ l hl a ha)
    have hP : P (F ∩ A) F l := ⟨hFΦ, hl, fun b hb hbA => hlt b hb fun h => hbA (hSA h), rfl⟩
    refine ⟨F ∩ A, ⟨hPFs _ F l hP, fun a ha => ?_, Finset.subset_inter hSF hSA⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := (hR _ F l hP a).mp ha
      by_contra haS
      exact absurd (hlt a (Finset.mem_inter.mp h1).1 haS) (not_lt.mpr h2.le)
    · rintro G1 ⟨hG1, hRS, hSG⟩
      obtain ⟨-, F1, l1, h1⟩ := Finset.mem_filter.mp hG1
      have hG1F : G1 ⊆ F1 := by rw [h1.2.2.2]; exact Finset.inter_subset_left
      have hFF : F1 = F := by
        refine unique_far hF h1.1 hFΦ (hSG.trans hG1F) hSF h1.2.1 hl (fun b hb hbS => ?_) hlt
        by_cases hbA : b ∈ A
        · have hbG : b ∈ G1 := by rw [h1.2.2.2]; exact Finset.mem_inter.mpr ⟨hb, hbA⟩
          refine lt_of_le_of_ne (not_lt.mp fun h => hbS (hRS ((hR G1 F1 l1 h1 b).mpr ⟨hbG, h⟩))) (hne F1 h1.1 l1 h1.2.1 b hb)
        · exact h1.2.2.1 b hb hbA
      rw [h1.2.2.2, hFF]
  let rk : Finset ι → ℕ := fun G => (Fs.filter fun G' => Relation.TransGen (Cross ρ Φ A w) G G').card
  refine flow hK Fs R rk (fun G hG => ?_) hpart (fun G hG a ha => ?_)
  · obtain ⟨h1, F, l, h2⟩ := Finset.mem_filter.mp hG
    exact ⟨h1, hPcard G F l h2, Finset.filter_subset _ _⟩
  · obtain ⟨-, F, l, h⟩ := Finset.mem_filter.mp hG
    obtain ⟨haG, hla⟩ := (hR G F l h a).mp ha
    have haFA : a ∈ F ∩ A := by rw [← h.2.2.2]; exact haG
    have haF := (Finset.mem_inter.mp haFA).1
    -- the facet on the other side of the wall
    obtain ⟨F', hF'Φ, hsub, m, hm, hm0⟩ := exists_far hF (hF.2.1 F h.1 a haF) (hΦ.2 F h.1 _ (Finset.erase_subset a F))
    have haF' : a ∉ F' := by
      intro haF'
      have h1 : ∑ b ∈ F', m b • ρ b = ∑ b ∈ F', (if b ∈ ({a} : Finset ι) then (1 : ℝ) else 0) • ρ b := by
        rw [← sum_zero_off (Finset.singleton_subset_iff.mpr haF') fun _ => 1, ← hm]
        simp
      have h2 := coord_unique (hF.2.2.1 F' hF'Φ) h1 a haF'
      rw [ite_eq_left (Finset.mem_singleton_self a)] at h2
      have h3 := hm0 a haF' (Finset.notMem_erase a F)
      linarith
    have hwF' : w = ∑ b ∈ F', (l a * m b + if b ∈ F.erase a then l b else 0) • ρ b := by
      simp only [add_smul, Finset.sum_add_distrib, mul_smul]
      rw [← Finset.smul_sum, ← hm, ← sum_zero_off hsub l, h.2.1]
      exact (Finset.add_sum_erase F (fun b => l b • ρ b) haF).symm
    have hc' : F'.card = 2 * s := (hgen F' hF'Φ _ hwF').trans hs
    have hc : F.card = 2 * s := (hgen F h.1 l h.2.1).trans hs
    have hcross : Cross ρ Φ A w G (F' ∩ A) := ⟨F, h.1, F', hF'Φ, l, a, haFA, h.2.1, h.2.2.1, hla, hsub, haF', hc'.trans hc.symm, h.2.2.2, rfl⟩
    have hG'K : F' ∩ A ∈ K := (hKm _).mpr ⟨hΦ.2 F' hF'Φ _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    have hG'Fs : F' ∩ A ∈ Fs := by
      obtain ⟨G1, ⟨h1, -, h2⟩, -⟩ := hpart _ hG'K
      obtain ⟨-, F1, l1, h3⟩ := Finset.mem_filter.mp h1
      rwa [Finset.eq_of_subset_of_card_le h2 (by rw [hPcard G1 F1 l1 h3, hcard F' hF'Φ hc'])]
    refine ⟨F' ∩ A, hG'Fs, ?_, ?_⟩
    · intro x hx
      have hx' := hx
      rw [h.2.2.2] at hx'
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx'
      exact Finset.mem_inter.mpr ⟨hsub (Finset.mem_erase.mpr ⟨h1, (Finset.mem_inter.mp h2).1⟩), (Finset.mem_inter.mp h2).2⟩
    · apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun X hX => ?_, fun he => ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hX
        exact Finset.mem_filter.mpr ⟨h1, Relation.TransGen.head hcross h2⟩
      · have : F' ∩ A ∈ Fs.filter fun G' => Relation.TransGen (Cross ρ Φ A w) G G' := Finset.mem_filter.mpr ⟨hG'Fs, Relation.TransGen.single hcross⟩
        rw [← he] at this
        exact hac _ (Finset.mem_filter.mp this).2

end E8Shell

theorem E8Shell.unitProof_L85FLOW : E8Shell.UNIT_L85FLOW :=
  ⟨fun _ _ _ _ _ h1 h2 h3 h4 h5 _ _ _ h6 h7 h8 => E8Shell.addStar h1 h2 h3 h4 h5 h6 h7 h8, fun _ _ _ h1 Q h2 h3 h4 => E8Shell.delSet h1 Q h2 h3 h4,
    fun _ _ _ h1 _ Fs R rk h2 h3 h4 => E8Shell.flow h1 Fs R rk h2 h3 h4, fun _ _ _ _ _ _ _ _ h1 _ h2 A h3 h4 _ h5 h6 => E8Shell.fanShell h1 h2 A h3 h4 h5 h6⟩
