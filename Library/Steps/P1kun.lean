/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1KUN

variable {V : Type} [LinearOrder V] [Fintype V]

/-- `(-1)^(number of elements of T below x)`: the sign of inserting `x` into the oriented face `T`. -/
def posSign (T : Finset V) (x : V) : ℤ := (-1) ^ (T.filter (· < x)).card

/-- The boundary on coefficients: `(bd c)(T) = ∑_{x ∉ T} posSign T x * c (T ∪ {x})`. -/
def bd (c : Finset V → ℤ) (T : Finset V) : ℤ := ∑ x ∈ Finset.univ \ T, posSign T x * c (insert x T)

/-- `c` is a chain on the faces of `K` with `k` elements. -/
def IsChain (K : Set (Finset V)) (k : ℕ) (c : Finset V → ℤ) : Prop := ∀ S, c S ≠ 0 → S ∈ K ∧ S.card = k

/-- `c` is a cycle on the faces of `K` with `k` elements. -/
def IsCycle (K : Set (Finset V)) (k : ℕ) (c : Finset V → ℤ) : Prop := IsChain K k c ∧ ∀ T, bd c T = 0

/-- The reduced homology of `K` vanishes below the faces with `n` elements. -/
def AcycBelow (K : Set (Finset V)) (n : ℕ) : Prop :=
  ∀ k, k < n → ∀ c, IsCycle K k c → ∃ d, IsChain K (k + 1) d ∧ ∀ T, bd d T = c T

open Classical in
/-- The join of `K` (on `A`) and `L` (on `B`). -/
def joinC (A B : Finset V) (K L : Set (Finset V)) : Set (Finset V) :=
  {S | S ⊆ A ∪ B ∧ S.filter (· ∈ A) ∈ K ∧ S.filter (· ∈ B) ∈ L}

open Classical in
/-- The join of two chains. -/
def jc (A B : Finset V) (c d : Finset V → ℤ) (S : Finset V) : ℤ :=
  if S ⊆ A ∪ B then c (S.filter (· ∈ A)) * d (S.filter (· ∈ B)) else 0

/-- `c` is a `ℤ`-basis of the cycles on the faces of `K` with `n` elements. -/
def IsBasis {ι : Type} (K : Set (Finset V)) (n : ℕ) (c : ι → Finset V → ℤ) : Prop :=
  (∀ i, IsCycle K n (c i)) ∧ LinearIndependent ℤ c ∧ ∀ z, IsCycle K n z → z ∈ Submodule.span ℤ (Set.range c)

/-- Top-degree Kunneth for joins of ordered complexes. -/
def UNIT_P1KUN : Prop :=
  ∀ (V : Type) [LinearOrder V] [Fintype V] (A B : Finset V), (∀ a ∈ A, ∀ b ∈ B, a < b) →
    ∀ (K L : Set (Finset V)) (nK nL : ℕ),
      (∀ S ∈ K, S ⊆ A ∧ S.card ≤ nK ∧ ∀ T, T ⊆ S → T ∈ K) → (∀ S ∈ L, S ⊆ B ∧ S.card ≤ nL ∧ ∀ T, T ⊆ S → T ∈ L) →
      AcycBelow K nK → AcycBelow L nL →
        AcycBelow (joinC A B K L) (nK + nL) ∧
        ∀ (ι₁ ι₂ : Type) (c : ι₁ → Finset V → ℤ) (d : ι₂ → Finset V → ℤ), IsBasis K nK c → IsBasis L nL d →
          IsBasis (joinC A B K L) (nK + nL) (fun p : ι₁ × ι₂ => jc A B (c p.1) (d p.2))

end P1KUN

namespace HXP1KUNAux

open P1KUN Finset Module
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V : Type} [LinearOrder V] [Fintype V]

local notation "C" => (Finset V → ℤ)

private theorem bd_vanish {c : C} {T : Finset V}
    (h : ∀ x, x ∉ T → c (insert x T) = 0) : bd c T = 0 := by
  unfold bd
  apply Finset.sum_eq_zero
  intro x hx
  rw [h x (Finset.mem_sdiff.mp hx).2, mul_zero]

private theorem bd_nonzero {c : C} {T : Finset V} (h : bd c T ≠ 0) :
    ∃ x, x ∉ T ∧ c (insert x T) ≠ 0 := by
  by_contra! hn
  exact h (bd_vanish hn)

private def boundary : C →ₗ[ℤ] C where
  toFun := bd
  map_add' c d := by
    funext T
    simp [bd, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [bd, bd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem bd_add (c d : C) : bd (c + d) = bd c + bd d :=
  boundary.map_add c d

private theorem bd_sub (c d : C) : bd (c - d) = bd c - bd d :=
  boundary.map_sub c d

private theorem posSign_insert (T : Finset V) {x y : V} (hx : x ∉ T) :
    posSign (insert x T) y = (if x < y then -1 else 1) * posSign T y := by
  unfold posSign
  by_cases h : x < y
  · have hn : x ∉ T.filter (· < y) := fun hh => hx (Finset.mem_filter.mp hh).1
    rw [Finset.filter_insert, ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem hn, pow_succ,
      mul_comm]
  · rw [Finset.filter_insert, ite_eq_right h, ite_eq_right h, one_mul]

private theorem bd_square (c : C) (T : Finset V) : bd (bd c) T = 0 := by
  classical
  let E : Finset V := Finset.univ \ T
  let f (x y : V) : ℤ :=
    if x = y then 0 else posSign T x * posSign (insert x T) y * c (insert y (insert x T))
  have hE (x : V) : Finset.univ \ insert x T = E.erase x := by
    ext y
    simp [E]
  have heq : bd (bd c) T = ∑ x ∈ E, ∑ y ∈ E, f x y := by
    unfold bd
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum, hE]
    calc
      _ = ∑ y ∈ E.erase x, f x y := by
        apply Finset.sum_congr rfl
        intro y hy
        simp [f, Ne.symm (Finset.mem_erase.mp hy).1, mul_assoc]
      _ = _ := Finset.sum_subset (Finset.erase_subset _ _) (by
        intro y hy hnot
        by_cases hyx : y = x
        · simp [f, hyx]
        · exact (hnot (Finset.mem_erase.mpr ⟨hyx, hy⟩)).elim)
  have hswap (x) (hx : x ∈ E) (y) (hy : y ∈ E) : f x y = -f y x := by
    by_cases hxy : x = y
    · simp [f, hxy]
    have hnx : x ∉ T := (Finset.mem_sdiff.mp hx).2
    have hny : y ∉ T := (Finset.mem_sdiff.mp hy).2
    simp only [f, ite_eq_right hxy, ite_eq_right (Ne.symm hxy), posSign_insert T hnx,
      posSign_insert T hny, Finset.insert_comm y x]
    rcases lt_or_gt_of_ne hxy with h | h
    · simp only [ite_eq_left h, ite_eq_right (not_lt_of_gt h)]
      ring
    · simp only [ite_eq_left h, ite_eq_right (not_lt_of_gt h)]
      ring
  have hsum : (∑ x ∈ E, ∑ y ∈ E, f x y) = -(∑ x ∈ E, ∑ y ∈ E, f x y) := by
    calc
      _ = ∑ y ∈ E, ∑ x ∈ E, f x y := Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun y hy => Finset.sum_congr rfl (fun x hx => hswap x hx y hy))
  omega

private theorem chain_zero (K : Set (Finset V)) (k : ℕ) : IsChain K k (0 : C) :=
  fun _ h => (h rfl).elim

private theorem chain_add {K : Set (Finset V)} {k : ℕ} {c d : C}
    (hc : IsChain K k c) (hd : IsChain K k d) : IsChain K k (c + d) := by
  intro S h
  by_cases hcs : c S = 0
  · apply hd
    simpa [Pi.add_apply, hcs] using h
  · exact hc S hcs

private theorem chain_sub {K : Set (Finset V)} {k : ℕ} {c d : C}
    (hc : IsChain K k c) (hd : IsChain K k d) : IsChain K k (c - d) := by
  intro S h
  by_cases hcs : c S = 0
  · apply hd
    simpa [Pi.sub_apply, hcs] using h
  · exact hc S hcs

private theorem chain_sum {I : Type*} {K : Set (Finset V)} {k : ℕ}
    (s : Finset I) (u : I → C) (h : ∀ i ∈ s, IsChain K k (u i)) :
    IsChain K k (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using chain_zero K k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact chain_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem chain_bd {K : Set (Finset V)} {k : ℕ} {c : C}
    (hK : ∀ S ∈ K, ∀ T ⊆ S, T ∈ K) (hc : IsChain K (k + 1) c) : IsChain K k (bd c) := by
  intro T ht
  obtain ⟨x, hx, hn⟩ := bd_nonzero ht
  obtain ⟨hm, hcard⟩ := hc _ hn
  rw [Finset.card_insert_of_notMem hx] at hcard
  exact ⟨hK _ hm _ (Finset.subset_insert _ _), Nat.add_right_cancel hcard⟩

private def pack (A B : Finset V) (m : Finset V → C) (S : Finset V) : ℤ :=
  if S ⊆ A ∪ B then m (S.filter (· ∈ A)) (S.filter (· ∈ B)) else 0

private theorem pack_in_union {A B : Finset V} {m : Finset V → C} :
    ∀ S, pack A B m S ≠ 0 → S ⊆ A ∪ B := by
  intro S h
  by_contra hs
  exact h (ite_eq_right hs)

private def unpack (A B : Finset V) (c : C) (U W : Finset V) : ℤ :=
  if U ⊆ A ∧ W ⊆ B then c (U ∪ W) else 0

private theorem parts_cover {A B S : Finset V} (hS : S ⊆ A ∪ B) :
    S.filter (· ∈ A) ∪ S.filter (· ∈ B) = S := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases Finset.mem_union.mp (hS hx) with ha | hb
    · exact Or.inl ⟨hx, ha⟩
    · exact Or.inr ⟨hx, hb⟩

private theorem part_sub (S A : Finset V) : S.filter (· ∈ A) ⊆ A :=
  fun _ hx => (Finset.mem_filter.mp hx).2

private theorem parts_left {A B U W : Finset V} (hab : Disjoint A B)
    (hu : U ⊆ A) (hw : W ⊆ B) : (U ∪ W).filter (· ∈ A) = U := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨h | h, ha⟩
    · exact h
    · exact (Finset.disjoint_left.mp hab ha (hw h)).elim
  · exact fun h => ⟨Or.inl h, hu h⟩

private theorem parts_right {A B U W : Finset V} (hab : Disjoint A B)
    (hu : U ⊆ A) (hw : W ⊆ B) : (U ∪ W).filter (· ∈ B) = W := by
  rw [Finset.union_comm]
  exact parts_left hab.symm hw hu

private theorem pack_union {A B U W : Finset V} (hab : Disjoint A B)
    (hu : U ⊆ A) (hw : W ⊆ B) (m : Finset V → C) :
    pack A B m (U ∪ W) = m U W := by
  simp only [pack, ite_eq_left (Finset.union_subset_union hu hw), parts_left hab hu hw,
    parts_right hab hu hw]

private theorem pack_unpack {A B : Finset V} {c : C}
    (hc : ∀ S, c S ≠ 0 → S ⊆ A ∪ B) : pack A B (unpack A B c) = c := by
  funext S
  by_cases hs : S ⊆ A ∪ B
  · simp only [pack, unpack, ite_eq_left hs, ite_eq_left (And.intro (part_sub S A) (part_sub S B)), parts_cover hs]
  · simp only [pack, ite_eq_right hs]
    symm
    by_contra hn
    exact hs (hc S hn)

private theorem unpack_outside {A B : Finset V} (c : C) {U W : Finset V}
    (h : unpack A B c U W ≠ 0) : U ⊆ A ∧ W ⊆ B := by
  by_contra hn
  exact h (ite_eq_right hn)

private theorem pack_chain {A B : Finset V} {K L : Set (Finset V)} {k : ℕ} {m : Finset V → C}
    (h : ∀ U W, m U W ≠ 0 → U ∈ K ∧ W ∈ L ∧ U.card + W.card = k)
    (hab : Disjoint A B) : IsChain (joinC A B K L) k (pack A B m) := by
  intro S hs
  by_cases hS : S ⊆ A ∪ B
  · obtain ⟨hk, hl, hc⟩ := h _ _ (by simpa only [pack, ite_eq_left hS] using hs)
    have hd := hab.mono (part_sub S A) (part_sub S B)
    have hcard := Finset.card_union_of_disjoint hd
    rw [parts_cover hS] at hcard
    exact ⟨⟨hS, hk, hl⟩, hcard.trans hc⟩
  · exact (hs (ite_eq_right hS)).elim

private theorem unpack_chain {A B : Finset V} {K L : Set (Finset V)} {k : ℕ} {c : C}
    (hab : Disjoint A B) (hc : IsChain (joinC A B K L) k c) {U W : Finset V}
    (h : unpack A B c U W ≠ 0) : U ∈ K ∧ W ∈ L ∧ U.card + W.card = k := by
  obtain ⟨hu, hw⟩ := unpack_outside c h
  have hs : c (U ∪ W) ≠ 0 := by simpa only [unpack, ite_eq_left (And.intro hu hw)] using h
  obtain ⟨⟨_, hk, hl⟩, hcard⟩ := hc _ hs
  rw [parts_left hab hu hw] at hk
  rw [parts_right hab hu hw] at hl
  rw [Finset.card_union_of_disjoint (hab.mono hu hw)] at hcard
  exact ⟨hk, hl, hcard⟩

private theorem bd_restrict {A U : Finset V} {c : C}
    (hc : ∀ S, c S ≠ 0 → S ⊆ A) :
    bd c U = ∑ x ∈ A \ U, posSign U x * c (insert x U) := by
  symm
  apply Finset.sum_subset
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  · intro x hx hx'
    have hxa : x ∉ A := fun hh => hx' (Finset.mem_sdiff.mpr ⟨hh, (Finset.mem_sdiff.mp hx).2⟩)
    have hz : c (insert x U) = 0 := by
      by_contra hn
      exact hxa (hc _ hn (Finset.mem_insert_self x U))
    rw [hz, mul_zero]

private theorem sign_left {A B U W : Finset V}
    (hord : ∀ a ∈ A, ∀ b ∈ B, a < b) (hw : W ⊆ B) {x : V} (hx : x ∈ A) :
    posSign (U ∪ W) x = posSign U x := by
  have hw' : W.filter (· < x) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ⟨hy, hlt⟩ => (not_lt_of_gt (hord x hx y (hw hy))) hlt
  simp only [posSign, Finset.filter_union, hw', Finset.union_empty]

private theorem sign_right {A B U W : Finset V} (hab : Disjoint A B)
    (hord : ∀ a ∈ A, ∀ b ∈ B, a < b) (hu : U ⊆ A) (hw : W ⊆ B) {x : V} (hx : x ∈ B) :
    posSign (U ∪ W) x = (-1 : ℤ) ^ U.card * posSign W x := by
  have hu' : U.filter (· < x) = U := by
    ext y
    exact ⟨fun h => (Finset.mem_filter.mp h).1,
      fun h => Finset.mem_filter.mpr ⟨h, hord y (hu h) x hx⟩⟩
  have hd : Disjoint U (W.filter (· < x)) :=
    hab.mono hu (fun _ h => hw (Finset.mem_filter.mp h).1)
  simp only [posSign, Finset.filter_union, hu', Finset.card_union_of_disjoint hd, pow_add]

private theorem bd_pack_union {A B : Finset V}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {m : Finset V → C} (hm : ∀ U W, m U W ≠ 0 → U ⊆ A ∧ W ⊆ B)
    {U W : Finset V} (hu : U ⊆ A) (hw : W ⊆ B) :
    bd (pack A B m) (U ∪ W) =
      bd (fun X => m X W) U + (-1 : ℤ) ^ U.card * bd (m U) W := by
  classical
  have he : (A ∪ B) \ (U ∪ W) = (A \ U) ∪ (B \ W) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨ha | hb, hn⟩
      · exact Or.inl ⟨ha, fun hh => hn (Or.inl hh)⟩
      · exact Or.inr ⟨hb, fun hh => hn (Or.inr hh)⟩
    · rintro (⟨ha, hn⟩ | ⟨hb, hn⟩)
      · exact ⟨Or.inl ha, fun hh => hh.elim hn (fun h => Finset.disjoint_left.mp hab ha (hw h))⟩
      · exact ⟨Or.inr hb, fun hh => hh.elim (fun h => Finset.disjoint_left.mp hab (hu h) hb) hn⟩
  have hd : Disjoint (A \ U) (B \ W) := hab.mono Finset.sdiff_subset Finset.sdiff_subset
  rw [bd_restrict pack_in_union, he, Finset.sum_union hd,
    bd_restrict (fun X hX => (hm X W hX).1),
    bd_restrict (fun Y hY => (hm U Y hY).2), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    have ha := (Finset.mem_sdiff.mp hx).1
    have hi : insert x U ⊆ A := Finset.insert_subset_iff.mpr ⟨ha, hu⟩
    rw [sign_left hord hw ha, ← Finset.insert_union, pack_union hab hi hw]
  · apply Finset.sum_congr rfl
    intro x hx
    have hb := (Finset.mem_sdiff.mp hx).1
    have hi : insert x W ⊆ B := Finset.insert_subset_iff.mpr ⟨hb, hw⟩
    rw [sign_right hab hord hu hw hb, ← Finset.union_insert, pack_union hab hu hi, mul_assoc]

private theorem unpack_bd {A B : Finset V}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {c : C} (hc : ∀ S, c S ≠ 0 → S ⊆ A ∪ B)
    {U W : Finset V} (hu : U ⊆ A) (hw : W ⊆ B) :
    unpack A B (bd c) U W =
      bd (fun X => unpack A B c X W) U + (-1 : ℤ) ^ U.card * bd (unpack A B c U) W := by
  rw [unpack, ite_eq_left (And.intro hu hw)]
  conv_lhs => rw [← pack_unpack hc]
  exact bd_pack_union hab hord (fun _ _ => unpack_outside c) hu hw

private theorem join_closed {A B : Finset V} {K L : Set (Finset V)}
    (hK : ∀ S ∈ K, ∀ T ⊆ S, T ∈ K) (hL : ∀ S ∈ L, ∀ T ⊆ S, T ∈ L)
    (S : Finset V) (hs : S ∈ joinC A B K L) (T : Finset V) (ht : T ⊆ S) :
    T ∈ joinC A B K L := by
  obtain ⟨hs, hk, hl⟩ := hs
  exact ⟨ht.trans hs, hK _ hk _ (Finset.filter_subset_filter _ ht),
    hL _ hl _ (Finset.filter_subset_filter _ ht)⟩

private theorem chain_in_union {A B : Finset V} {K L : Set (Finset V)} {k : ℕ}
    {c : C} (hc : IsChain (joinC A B K L) k c) :
    ∀ S, c S ≠ 0 → S ⊆ A ∪ B :=
  fun S h => (hc S h).1.1

private theorem unpack_pack {A B : Finset V} (hab : Disjoint A B)
    {m : Finset V → C} (h : ∀ U W, m U W ≠ 0 → U ⊆ A ∧ W ⊆ B)
    (U W : Finset V) : unpack A B (pack A B m) U W = m U W := by
  by_cases hs : U ⊆ A ∧ W ⊆ B
  · rw [unpack, ite_eq_left hs, pack_union hab hs.1 hs.2]
  · rw [unpack, ite_eq_right hs]
    symm
    by_contra hn
    exact hs (h U W hn)

private theorem unpack_sub (A B : Finset V) (c d : C) (U W : Finset V) :
    unpack A B (c - d) U W = unpack A B c U W - unpack A B d U W := by
  by_cases hs : U ⊆ A ∧ W ⊆ B <;> simp [unpack, hs]

private theorem unpack_bd_all {A B : Finset V}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {c : C} (hc : ∀ S, c S ≠ 0 → S ⊆ A ∪ B) (U W : Finset V) :
    unpack A B (bd c) U W =
      bd (fun X => unpack A B c X W) U + (-1 : ℤ) ^ U.card * bd (unpack A B c U) W := by
  by_cases h : U ⊆ A ∧ W ⊆ B
  · exact unpack_bd hab hord hc h.1 h.2
  have hl : bd (fun X => unpack A B c X W) U = 0 := by
    apply bd_vanish
    intro x _
    apply ite_eq_right
    intro hi
    exact h ⟨(Finset.subset_insert x U).trans hi.1, hi.2⟩
  have hr : bd (unpack A B c U) W = 0 := by
    apply bd_vanish
    intro x _
    apply ite_eq_right
    intro hi
    exact h ⟨hi.1, (Finset.subset_insert x W).trans hi.2⟩
  rw [hl, hr, mul_zero, add_zero, unpack, ite_eq_right h]

private theorem joint_cycle_eq {A B : Finset V} {K L : Set (Finset V)} {k : ℕ}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {c : C} (hc : IsCycle (joinC A B K L) k c) (U W : Finset V) :
    bd (fun X => unpack A B c X W) U + (-1 : ℤ) ^ U.card * bd (unpack A B c U) W = 0 := by
  rw [← unpack_bd_all hab hord (chain_in_union hc.1) U W, show bd c = 0 from funext hc.2]
  simp [unpack]

private theorem bd_mul_const (c : C) (a : ℤ) (T : Finset V) :
    bd (fun U => c U * a) T = bd c T * a := by
  simp only [bd, Finset.sum_mul, mul_assoc]

private theorem bd_const_mul (c : C) (a : ℤ) (T : Finset V) :
    bd (fun U => a * c U) T = a * bd c T := by
  simp only [bd, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem bd_jc {A B : Finset V}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {c d : C} (hc : ∀ U, c U ≠ 0 → U ⊆ A) (hd : ∀ W, d W ≠ 0 → W ⊆ B) :
    bd (jc A B c d) = pack A B
      (fun U W => bd c U * d W + (-1 : ℤ) ^ U.card * c U * bd d W) := by
  let m : Finset V → C := fun U W => c U * d W
  change bd (pack A B m) = _
  have hm (U W) (h : m U W ≠ 0) : U ⊆ A ∧ W ⊆ B :=
    ⟨hc U (mul_ne_zero_iff.mp h).1, hd W (mul_ne_zero_iff.mp h).2⟩
  funext T
  by_cases hT : T ⊆ A ∪ B
  · let U := T.filter (· ∈ A)
    let W := T.filter (· ∈ B)
    have hu : U ⊆ A := part_sub T A
    have hw : W ⊆ B := part_sub T B
    have hparts : U ∪ W = T := parts_cover hT
    rw [← hparts, pack_union hab hu hw, bd_pack_union hab hord hm hu hw]
    dsimp only [m]
    rw [bd_mul_const, bd_const_mul, mul_assoc]
  · rw [pack, ite_eq_right hT]
    apply bd_vanish
    intro x _
    exact ite_eq_right (fun hs => hT ((Finset.subset_insert x T).trans hs))

private theorem bd_jc_right_cycle {A B : Finset V}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {c d : C} (hc : ∀ U, c U ≠ 0 → U ⊆ A) (hd : ∀ W, d W ≠ 0 → W ⊆ B)
    (h : ∀ W, bd d W = 0) : bd (jc A B c d) = jc A B (bd c) d := by
  rw [bd_jc hab hord hc hd]
  simp only [h, mul_zero, add_zero]
  rfl

private theorem chain_jc {A B : Finset V} {K L : Set (Finset V)} {p q : ℕ} {c d : C}
    (hab : Disjoint A B) (hc : IsChain K p c) (hd : IsChain L q d) :
    IsChain (joinC A B K L) (p + q) (jc A B c d) := by
  change IsChain (joinC A B K L) (p + q) (pack A B fun U W => c U * d W)
  apply pack_chain _ hab
  intro U W hn
  obtain ⟨hk, hp⟩ := hc U (mul_ne_zero_iff.mp hn).1
  obtain ⟨hl, hq⟩ := hd W (mul_ne_zero_iff.mp hn).2
  exact ⟨hk, hl, by rw [hp, hq]⟩

private theorem cycle_jc {A B : Finset V} {K L : Set (Finset V)} {p q : ℕ} {c d : C}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hKA : ∀ U ∈ K, U ⊆ A) (hLB : ∀ W ∈ L, W ⊆ B)
    (hc : IsCycle K p c) (hd : IsCycle L q d) :
    IsCycle (joinC A B K L) (p + q) (jc A B c d) := by
  refine ⟨chain_jc hab hc.1 hd.1, fun T => ?_⟩
  rw [congrFun (bd_jc_right_cycle hab hord
    (fun U h => hKA U (hc.1 U h).1) (fun W h => hLB W (hd.1 W h).1) hd.2) T]
  simp [jc, hc.2]

private theorem sign_ne_zero (p : ℕ) : (-1 : ℤ) ^ p ≠ 0 :=
  pow_ne_zero _ (by decide)

private theorem sign_squared (p : ℕ) : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by
  rw [← mul_pow]
  norm_num

private theorem cycle_at_max_row {A B : Finset V} {K L : Set (Finset V)} {k p q : ℕ}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {c : C} (hc : IsCycle (joinC A B K L) k c)
    (hb : ∀ U W, unpack A B c U W ≠ 0 → U.card ≤ p)
    (hdeg : p + q = k) {U : Finset V} (hU : U.card = p) :
    IsCycle L q (unpack A B c U) := by
  refine ⟨fun W hW => ?_, fun W => ?_⟩
  · obtain ⟨_, hl, hcard⟩ := unpack_chain hab hc.1 hW
    exact ⟨hl, by omega⟩
  · have hleft : bd (fun X => unpack A B c X W) U = 0 := by
      apply bd_vanish
      intro x hx
      by_contra hn
      have hcard := hb _ _ hn
      rw [Finset.card_insert_of_notMem hx] at hcard
      omega
    have hr := joint_cycle_eq hab hord hc U W
    rw [hleft, zero_add] at hr
    exact (mul_eq_zero.mp hr).resolve_left (sign_ne_zero _)

private def cycleSpace (K : Set (Finset V)) (k : ℕ) : Submodule ℤ C where
  carrier := {c | IsCycle K k c}
  zero_mem' := ⟨chain_zero K k, fun _ => bd_vanish (fun _ _ => rfl)⟩
  add_mem' := by
    intro c d hc hd
    change IsCycle K k c at hc
    change IsCycle K k d at hd
    exact ⟨chain_add hc.1 hd.1, by simp [bd_add, hc.2, hd.2]⟩
  smul_mem' := by
    intro a c hc
    change IsCycle K k c at hc
    constructor
    · intro S hs
      apply hc.1
      intro hh
      exact hs (by simp [hh])
    · intro T
      have he : bd (a • c) T = a * bd c T := bd_const_mul c a T
      rw [he, hc.2, mul_zero]

private noncomputable def suppliedBasis {I : Type} {K : Set (Finset V)} {k : ℕ} {c : I → C}
    (hc : IsBasis K k c) : Basis I ℤ (cycleSpace K k) := by
  let Z := cycleSpace K k
  let v (i : I) : Z := ⟨c i, hc.1 i⟩
  have hli : LinearIndependent ℤ v := LinearIndependent.of_comp Z.subtype hc.2.1
  apply Basis.mk hli
  intro y _
  have hy := hc.2.2 y.1 y.2
  have he : Submodule.map Z.subtype (Submodule.span ℤ (Set.range v)) =
      Submodule.span ℤ (Set.range c) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← he, Submodule.mem_map] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  exact (Subtype.ext hxy : x = y) ▸ hx

private theorem suppliedBasis_apply {I : Type} {K : Set (Finset V)} {k : ℕ} {c : I → C}
    (hc : IsBasis K k c) (i : I) : ((suppliedBasis hc i : cycleSpace K k) : C) = c i := by
  unfold suppliedBasis
  rw [Basis.mk_apply]

/-- In one bidegree, each row and each column of a join cycle is a cycle. Using
a basis on the right, the coefficient of each basis vector is a left cycle. -/
private theorem pure_cycle_expansion {A B : Finset V} {K L : Set (Finset V)} {k p q : ℕ}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {c : C} (hc : IsCycle (joinC A B K L) k c) (hdeg : p + q = k)
    (hshape : ∀ U W, unpack A B c U W ≠ 0 → U.card = p ∧ W.card = q)
    {I : Type*} [Fintype I] (b : Basis I ℤ (cycleSpace L q)) :
    ∃ u : I → C, (∀ i, IsCycle K p (u i)) ∧ c = ∑ i, jc A B (u i) (b i : C) := by
  classical
  let m := unpack A B c
  have hrow (U : Finset V) : IsCycle L q (m U) := by
    by_cases hu : U.card = p
    · exact cycle_at_max_row hab hord hc (fun X W h => (hshape X W h).1.le) hdeg hu
    · have he : m U = 0 := by
        funext W
        by_contra hn
        exact hu (hshape U W hn).1
      rw [he]
      exact ⟨chain_zero L q, fun _ => bd_vanish (fun _ _ => rfl)⟩
  have hcol (W U : Finset V) : bd (fun X => m X W) U = 0 := by
    by_cases hw : W.card = q
    · have hr : bd (m U) W = 0 := by
        apply bd_vanish
        intro x hx
        by_contra hn
        have hxcard := (hshape U _ hn).2
        rw [Finset.card_insert_of_notMem hx] at hxcard
        omega
      have he := joint_cycle_eq hab hord hc U W
      change bd (fun X => m X W) U + (-1 : ℤ) ^ U.card * bd (m U) W = 0 at he
      simpa only [hr, mul_zero, add_zero] using he
    · apply bd_vanish
      intro x _
      by_contra hn
      exact hw (hshape _ W hn).2
  let r (U : Finset V) : cycleSpace L q := ⟨m U, hrow U⟩
  let u (i : I) (U : Finset V) := b.repr (r U) i
  refine ⟨u, fun i => ⟨?_, ?_⟩, ?_⟩
  · intro U hn
    by_contra hu
    have hr : r U = 0 := by
      apply Subtype.ext
      funext W
      by_contra hW
      exact hu ⟨(unpack_chain hab hc.1 hW).1, (hshape U W hW).1⟩
    exact hn (by simp [u, hr])
  · intro U
    let rs : cycleSpace L q := ∑ x ∈ Finset.univ \ U, posSign U x • r (insert x U)
    have hzero : rs = 0 := by
      apply Subtype.ext
      change (cycleSpace L q).subtype rs = 0
      simp only [rs, map_sum, map_smul, Submodule.subtype_apply]
      funext W
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, r, bd]
        using hcol W U
    have he := congrArg (fun v : cycleSpace L q => b.repr v i) hzero
    simpa only [rs, map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.zero_apply, bd, u] using he
  · conv_lhs => rw [← pack_unpack (chain_in_union hc.1)]
    funext S
    by_cases hs : S ⊆ A ∪ B
    · let U := S.filter (· ∈ A)
      let W := S.filter (· ∈ B)
      have he := congrArg (cycleSpace L q).subtype (b.sum_repr (r U))
      simp only [map_sum, map_smul, Submodule.subtype_apply] at he
      have hW := congrFun he W
      simpa only [pack, jc, ite_eq_left hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r, u, m, U, W]
        using hW.symm
    · simp [pack, jc, hs]

private theorem bd_sum {I : Type*} (s : Finset I) (c : I → C) :
    bd (∑ i ∈ s, c i) = ∑ i ∈ s, bd (c i) :=
  map_sum boundary c s

private theorem fill_pure_cycle {A B : Finset V} {K L : Set (Finset V)} {k p q n : ℕ}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hKA : ∀ U ∈ K, U ⊆ A) (hLB : ∀ W ∈ L, W ⊆ B)
    (hK : AcycBelow K n) (hp : p < n)
    {c : C} (hc : IsCycle (joinC A B K L) k c) (hdeg : p + q = k)
    (hshape : ∀ U W, unpack A B c U W ≠ 0 → U.card = p ∧ W.card = q) :
    ∃ w, IsChain (joinC A B K L) (k + 1) w ∧ ∀ T, bd w T = c T := by
  classical
  obtain ⟨_, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Finset V)) (cycleSpace L q)
  obtain ⟨u, hu, he⟩ := pure_cycle_expansion hab hord hc hdeg hshape b
  choose w hw hbd using fun i => hK p hp (u i) (hu i)
  let lifts (i : _) := jc A B (w i) (b i : C)
  refine ⟨∑ i, lifts i, ?_, fun T => ?_⟩
  · rw [show k + 1 = (p + 1) + q by omega]
    exact chain_sum _ lifts (fun i _ => chain_jc hab (hw i) (b i).2.1)
  · rw [bd_sum]
    have hl (i : _) : bd (lifts i) = jc A B (u i) (b i : C) := by
      have hc' (U) (hn : w i U ≠ 0) := hKA U ((hw i) U hn).1
      have hd' (W) (hn : (b i : C) W ≠ 0) := hLB W ((b i).2.1 W hn).1
      change bd (jc A B (w i) (b i : C)) = _
      rw [bd_jc_right_cycle hab hord hc' hd' (b i).2.2, funext (hbd i)]
    simp only [hl, ← he]

/-- Lift the rows of maximum first-factor size through the second-factor
boundary. The sign compensates for the first factor's size in the join. -/
private theorem fill_max_row {A B : Finset V} {K L : Set (Finset V)} {k p q n : ℕ}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hKA : ∀ U ∈ K, U ⊆ A) (hLB : ∀ W ∈ L, W ⊆ B)
    (hL : AcycBelow L n) (hq : q < n) {c : C} (hc : IsCycle (joinC A B K L) k c)
    (hmax : ∀ U W, unpack A B c U W ≠ 0 → U.card ≤ p) (hdeg : p + q = k) :
    ∃ w, IsChain (joinC A B K L) (k + 1) w ∧
      ∀ U W, p ≤ U.card →
        unpack A B (bd w) U W = if U.card = p then unpack A B c U W else 0 := by
  classical
  have hlift (U : Finset V) : ∃ w : C, IsChain L (q + 1) w ∧
      (∀ W, bd w W = if U.card = p then unpack A B c U W else 0) ∧
      (∀ W, w W ≠ 0 → U ∈ K ∧ U.card = p) := by
    by_cases hu : U ∈ K ∧ U.card = p
    · obtain ⟨w, hw, hb⟩ :=
        hL q hq (unpack A B c U) (cycle_at_max_row hab hord hc hmax hdeg hu.2)
      exact ⟨w, hw, by simpa only [ite_eq_left hu.2] using hb, fun _ _ => hu⟩
    · refine ⟨0, chain_zero L _, fun W => ?_, fun _ h => (h rfl).elim⟩
      rw [show bd (0 : C) W = 0 from bd_vanish (fun _ _ => rfl)]
      split
      · rename_i hcard
        symm
        by_contra hn
        exact hu ⟨(unpack_chain hab hc.1 hn).1, hcard⟩
      · rfl
  choose w hw hwbd hleft using hlift
  let m (U W : Finset V) := (-1 : ℤ) ^ p * w U W
  have hm (U W) (hn : m U W ≠ 0) :
      (U ∈ K ∧ U.card = p) ∧ (W ∈ L ∧ W.card = q + 1) := by
    have hz := (mul_ne_zero_iff.mp hn).2
    exact ⟨hleft U W hz, hw U W hz⟩
  have hm_sub (U W) (hn : m U W ≠ 0) : U ⊆ A ∧ W ⊆ B :=
    ⟨hKA U (hm U W hn).1.1, hLB W (hm U W hn).2.1⟩
  refine ⟨pack A B m, pack_chain (fun U W hn => ?_) hab, fun U W hU => ?_⟩
  · obtain ⟨⟨hk, hp⟩, ⟨hl, hq'⟩⟩ := hm U W hn
    exact ⟨hk, hl, by omega⟩
  · rw [unpack_bd_all hab hord pack_in_union U W]
    have he (X : Finset V) : unpack A B (pack A B m) X = m X := funext (unpack_pack hab hm_sub X)
    simp only [he]
    have hb : bd (fun X => m X W) U = 0 := by
      apply bd_vanish
      intro x hx
      by_contra hn
      have hcard := (hm _ W hn).1.2
      rw [Finset.card_insert_of_notMem hx] at hcard
      omega
    rw [hb, zero_add]
    change (-1 : ℤ) ^ U.card * bd (fun Y => (-1 : ℤ) ^ p * w U Y) W = _
    rw [bd_const_mul, hwbd]
    split
    · rename_i hcard
      rw [hcard, ← mul_assoc, sign_squared, one_mul]
    · rw [mul_zero, mul_zero]

private theorem fill_zero_unpack {A B : Finset V} {K L : Set (Finset V)} {k : ℕ}
    {c : C} (hc : IsChain (joinC A B K L) k c)
    (h : ∀ U W, unpack A B c U W = 0) :
    ∃ w, IsChain (joinC A B K L) (k + 1) w ∧ ∀ T, bd w T = c T := by
  have hz : c = 0 := by
    rw [← pack_unpack (chain_in_union hc)]
    funext T
    simp [pack, h]
  refine ⟨0, chain_zero _ _, fun T => ?_⟩
  rw [hz]
  exact bd_vanish (fun _ _ => rfl)

/-- Remove the rows of largest first-factor size until the second factor
has top degree. In that bidegree, fill the left coefficients of a right basis. -/
private theorem acyclic_join {A B : Finset V} {K L : Set (Finset V)} {nK nL : ℕ}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hK : ∀ S ∈ K, S ⊆ A ∧ S.card ≤ nK ∧ ∀ T, T ⊆ S → T ∈ K)
    (hL : ∀ S ∈ L, S ⊆ B ∧ S.card ≤ nL ∧ ∀ T, T ⊆ S → T ∈ L)
    (haK : AcycBelow K nK) (haL : AcycBelow L nL) :
    AcycBelow (joinC A B K L) (nK + nL) := by
  have hKA (U) (hU : U ∈ K) := (hK U hU).1
  have hLB (W) (hW : W ∈ L) := (hL W hW).1
  have hclosed := join_closed (fun U hU => (hK U hU).2.2) (fun W hW => (hL W hW).2.2)
    (A := A) (B := B)
  intro k hk c hc
  have go : ∀ t (z : C), IsCycle (joinC A B K L) k z →
      (∀ U W, unpack A B z U W ≠ 0 → U.card < t) →
      ∃ w, IsChain (joinC A B K L) (k + 1) w ∧ ∀ T, bd w T = z T := by
    intro t
    induction t with
    | zero =>
        intro z hz hmax
        apply fill_zero_unpack hz.1
        intro U W
        by_contra hn
        exact Nat.not_lt_zero _ (hmax U W hn)
    | succ p ih =>
        intro z hz hmax
        by_cases he : p + nL = k
        · apply fill_pure_cycle hab hord hKA hLB haK (by omega : p < nK) hz he
          intro U W hn
          obtain ⟨_, hW, hcard⟩ := unpack_chain hab hz.1 hn
          have hp := hmax U W hn
          have hq := (hL W hW).2.1
          omega
        by_cases hsmall : k < p + nL
        · by_cases hp : p ≤ k
          · have hdeg : p + (k - p) = k := by omega
            obtain ⟨w, hw, hwbd⟩ := fill_max_row hab hord hKA hLB haL
              (by omega : k - p < nL) hz (fun U W hn => Nat.le_of_lt_succ (hmax U W hn)) hdeg
            have hres : IsCycle (joinC A B K L) k (z - bd w) := by
              refine ⟨chain_sub hz.1 (chain_bd hclosed hw), fun T => ?_⟩
              rw [bd_sub, Pi.sub_apply, hz.2, bd_square, sub_zero]
            have hbound (U W) (hn : unpack A B (z - bd w) U W ≠ 0) : U.card < p := by
              by_contra hn'
              have hU : p ≤ U.card := Nat.le_of_not_gt hn'
              rw [unpack_sub, hwbd U W hU] at hn
              by_cases h : U.card = p
              · exact hn (by rw [ite_eq_left h, sub_self])
              · have hz' : unpack A B z U W = 0 := by
                  by_contra hnz
                  have hlt := hmax U W hnz
                  omega
                exact hn (by rw [ite_eq_right h, hz', sub_zero])
            obtain ⟨e, hec, hebd⟩ := ih (z - bd w) hres hbound
            refine ⟨e + w, chain_add hec hw, fun T => ?_⟩
            rw [bd_add, Pi.add_apply, hebd, Pi.sub_apply, sub_add_cancel]
          · apply ih z hz
            intro U W hn
            have hcard := (unpack_chain hab hz.1 hn).2.2
            omega
        · apply fill_zero_unpack hz.1
          intro U W
          by_contra hn
          obtain ⟨_, hW, hcard⟩ := unpack_chain hab hz.1 hn
          have hp := hmax U W hn
          have hq := (hL W hW).2.1
          omega
  exact go (k + 1) c hc (fun U W hn => by
    have hcard := (unpack_chain hab hc.1 hn).2.2
    omega)

private theorem independent_jc {A B : Finset V} (hab : Disjoint A B)
    {I J : Type} {c : I → C} {d : J → C}
    (hca : ∀ i U, c i U ≠ 0 → U ⊆ A) (hdb : ∀ j W, d j W ≠ 0 → W ⊆ B)
    (hc : LinearIndependent ℤ c) (hd : LinearIndependent ℤ d) :
    LinearIndependent ℤ (fun ij : I × J => jc A B (c ij.1) (d ij.2)) := by
  classical
  let _ : Finite I := hc.finite
  let _ : Finite J := hd.finite
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  let F := Fintype.linearCombination ℤ (fun ij : I × J => jc A B (c ij.1) (d ij.2))
  have hzero (r : I × J → ℤ) (hr : F r = 0) : r = 0 := by
    have hval (U W : Finset V) : ∑ ij : I × J, r ij * (c ij.1 U * d ij.2 W) = 0 := by
      by_cases h : U ⊆ A ∧ W ⊆ B
      · have hr' := congrFun hr (U ∪ W)
        simpa only [F, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, jc, ite_eq_left (Finset.union_subset_union h.1 h.2),
          parts_left hab h.1 h.2, parts_right hab h.1 h.2] using hr'
      · apply Finset.sum_eq_zero
        intro ij _
        by_contra hn
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2
        exact h ⟨hca ij.1 U h1, hdb ij.2 W h2⟩
    have hrow (U : Finset V) :
        (∑ j, (∑ i, r (i, j) * c i U) • d j) = (0 : C) := by
      funext W
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp_rw [Finset.sum_mul, mul_assoc]
      simpa only [Fintype.sum_prod_type_right] using hval U W
    have hcol (j : J) : (∑ i, r (i, j) • c i) = (0 : C) := by
      funext U
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using linearIndependent_iff'.mp hd Finset.univ _ (hrow U) j (Finset.mem_univ j)
    funext ij
    exact linearIndependent_iff'.mp hc Finset.univ _ (hcol ij.2) ij.1 (Finset.mem_univ ij.1)
  intro r s h
  change F r = F s at h
  exact sub_eq_zero.mp (hzero (r - s) (by rw [map_sub, h, sub_self]))

private def joinRight (A B : Finset V) (d : C) : C →ₗ[ℤ] C where
  toFun := fun c => jc A B c d
  map_add' c e := by
    funext S
    by_cases hs : S ⊆ A ∪ B <;> simp [jc, hs, add_mul]
  map_smul' a c := by
    funext S
    by_cases hs : S ⊆ A ∪ B <;> simp [jc, hs, mul_assoc]

private theorem basis_join {A B : Finset V} {K L : Set (Finset V)} {nK nL : ℕ}
    (hab : Disjoint A B) (hord : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hK : ∀ S ∈ K, S ⊆ A ∧ S.card ≤ nK ∧ ∀ T, T ⊆ S → T ∈ K)
    (hL : ∀ S ∈ L, S ⊆ B ∧ S.card ≤ nL ∧ ∀ T, T ⊆ S → T ∈ L)
    {I J : Type} {c : I → C} {d : J → C}
    (hc : IsBasis K nK c) (hd : IsBasis L nL d) :
    IsBasis (joinC A B K L) (nK + nL)
      (fun ij : I × J => jc A B (c ij.1) (d ij.2)) := by
  have hKA (U) (hU : U ∈ K) := (hK U hU).1
  have hLB (W) (hW : W ∈ L) := (hL W hW).1
  refine ⟨fun ij => cycle_jc hab hord hKA hLB (hc.1 ij.1) (hd.1 ij.2), ?_, ?_⟩
  · exact independent_jc hab (fun i U h => hKA U ((hc.1 i).1 U h).1)
      (fun j W h => hLB W ((hd.1 j).1 W h).1) hc.2.1 hd.2.1
  · classical
    let _ : Finite J := hd.2.1.finite
    let _ : Fintype J := Fintype.ofFinite J
    intro z hz
    have hshape (U W) (hn : unpack A B z U W ≠ 0) : U.card = nK ∧ W.card = nL := by
      obtain ⟨hu, hw, hcard⟩ := unpack_chain hab hz.1 hn
      have hp := (hK U hu).2.1
      have hq := (hL W hw).2.1
      omega
    obtain ⟨u, hu, he⟩ := pure_cycle_expansion hab hord hz rfl hshape (suppliedBasis hd)
    simp only [suppliedBasis_apply] at he
    rw [he]
    apply Submodule.sum_mem
    intro j _
    let P := Submodule.span ℤ (Set.range fun ij : I × J => jc A B (c ij.1) (d ij.2))
    have hmap : Submodule.map (joinRight A B (d j)) (Submodule.span ℤ (Set.range c)) ≤ P := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨(i, j), rfl⟩
    exact hmap (Submodule.mem_map_of_mem (hc.2.2 (u j) (hu j)))

end HXP1KUNAux

theorem P1KUN.unitProof_P1KUN : P1KUN.UNIT_P1KUN := by
  unfold P1KUN.UNIT_P1KUN
  intro V _ _ A B hord K L nK nL hK hL haK haL
  have hab : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb => lt_irrefl a (hord a ha a hb)
  exact ⟨HXP1KUNAux.acyclic_join hab hord hK hL haK haL,
    fun _ _ _ _ hc hd => HXP1KUNAux.basis_join hab hord hK hL hc hd⟩
