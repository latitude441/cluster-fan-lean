/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussjroot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## Part 1 -/
namespace JALL
open PRINTBR Polynomial

section Vn
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ} {NC : Set G}

variable (ℓ NC) in
/-- `F` is in `A_j`: it is `0` at the elements of `NC` of length less than `j`. -/
def Van (j : ℕ) (F : G → ℝ) : Prop := ∀ u ∈ NC, ℓ u < j → F u = 0

theorem Van.mono {i j : ℕ} (h : i ≤ j) {F : G → ℝ} (hF : Van ℓ NC j F) : Van ℓ NC i F := fun u hu h1 => hF u hu (by omega)

theorem Van.zero (F : G → ℝ) : Van ℓ NC 0 F := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem Van.conv (hD : Down ℓ NC) {i j : ℕ} {F H : G → ℝ} (hF : Van ℓ NC i F) (hH : Van ℓ NC j H) : Van ℓ NC (i + j) (conv ℓ F H) := by
  intro u hu h
  unfold JALL.conv
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with hv
  · by_cases h1 : ℓ v < i
    · rw [hF v (hD u hu v hv).1 h1, zero_mul]
    · rw [hH _ (hD u hu v hv).2 (by omega), mul_zero]
  · rfl

theorem Van.add {j : ℕ} {F H : G → ℝ} (hF : Van ℓ NC j F) (hH : Van ℓ NC j H) : Van ℓ NC j (fun u => F u + H u) :=
  fun u hu h => by simp only [hF u hu h, hH u hu h, add_zero]

theorem Van.sub {j : ℕ} {F H : G → ℝ} (hF : Van ℓ NC j F) (hH : Van ℓ NC j H) : Van ℓ NC j (fun u => F u - H u) :=
  fun u hu h => by simp only [hF u hu h, hH u hu h, sub_zero]

variable (ℓ) in
/-- The inverse for the convolution. -/
noncomputable def cinv (F : G → ℝ) : G → ℝ := rpow ℓ F (-1)

theorem conv_cinv (hℓ : IsLen ℓ) {F : G → ℝ} (h : F 1 = 1) : conv ℓ F (cinv ℓ F) = unitFn := by
  have := rpow_add' hℓ h 1 (-1)
  rwa [rpow_one' hℓ h, add_neg_cancel, rpow_zero' hℓ h] at this

theorem cinv_conv (hℓ : IsLen ℓ) {F : G → ℝ} (h : F 1 = 1) : conv ℓ (cinv ℓ F) F = unitFn := by
  have := rpow_add' hℓ h (-1) 1
  rwa [rpow_one' hℓ h, neg_add_cancel, rpow_zero' hℓ h] at this

/-- Cancellation on the left, modulo `A_j`. -/
theorem van_cancel (hℓ : IsLen ℓ) (hD : Down ℓ NC) {j : ℕ} {F X Y : G → ℝ} (h : F 1 = 1) (hv : Van ℓ NC j fun u => conv ℓ F X u - conv ℓ F Y u) :
    Van ℓ NC j fun u => X u - Y u := by
  have h1 := (Van.zero (ℓ := ℓ) (NC := NC) (cinv ℓ F)).conv hD hv
  rw [zero_add] at h1
  intro u hu hj
  have h2 := h1 u hu hj
  rw [conv_sub_right, ← conv_assoc hℓ, ← conv_assoc hℓ, cinv_conv hℓ h, conv_unit_left hℓ, conv_unit_left hℓ] at h2
  exact h2

end Vn

/-- `S`: the slices, with the inclusion as the order and the shift `a` (`r ↦ r[1]`). `Lin r r' u`: the finite set of the linear pairs between the
slices `r ≤ r'` over the element `u`. `cut q p`: the pair `p` is cut at `q`; `lo q p`, `hi q p`: its parts below and above `q`.
`split`, `elt`, `cut_lo`, `cut_hi` are Lemma 10 of the source and the remark after it, `range` is Lemma 11 (a). -/
structure CutSys {G : Type} [Group G] (ℓ : G → ℕ) (NC : Set G) {S : Type} [PartialOrder S] (a : S ≃o S) where
  Pr : Type
  Lin : S → S → G → Set Pr
  cut : S → Pr → Prop
  lo : S → Pr → Pr
  hi : S → Pr → Pr
  le_shift : ∀ r, r ≤ a r
  low : ∀ q q' : S, ∃ s, s ≤ q ∧ s ≤ q'
  fin : ∀ r r' u, (Lin r r' u).Finite
  one : ∀ r r', r ≤ r' → (Lin r r' 1).ncard = 1
  elt : ∀ {r r' u v p}, p ∈ Lin r r' u → p ∈ Lin r r' v → u = v
  split : ∀ {r q r' u}, u ∈ NC → r ≤ q → q ≤ r' → Set.BijOn (fun p => (lo q p, hi q p)) {p | p ∈ Lin r r' u ∧ cut q p}
    {x | ∃ v, ℓ v + ℓ (v⁻¹ * u) = ℓ u ∧ x.1 ∈ Lin r q v ∧ x.2 ∈ Lin q r' (v⁻¹ * u)}
  cut_lo : ∀ {r t q r' u p}, u ∈ NC → r ≤ t → t ≤ q → q ≤ r' → p ∈ Lin r r' u → cut q p → (cut t p ↔ cut t (lo q p))
  cut_hi : ∀ {r t q r' u p}, u ∈ NC → r ≤ q → q ≤ t → t ≤ r' → p ∈ Lin r r' u → cut q p → (cut t p ↔ cut t (hi q p))
  range : ∀ {r r' u p}, u ∈ NC → p ∈ Lin r r' u → ∀ (k : ℕ) (t : ℕ → S), (∀ i, i + 1 < k → a (t i) ≤ t (i + 1)) →
    (∀ i < k, r ≤ t i ∧ t i ≤ r' ∧ ¬ cut (t i) p) → k ≤ ℓ u

namespace CutSys
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ} {NC : Set G} {S : Type} [PartialOrder S] {a : S ≃o S} (Q : CutSys ℓ NC a)

/-- The number of the pairs in `Lin r r' u` that are cut at no element of `T`. -/
noncomputable def Nc (T : Set S) (r r' : S) (u : G) : ℝ := ({p | p ∈ Q.Lin r r' u ∧ ∀ t ∈ T, ¬ Q.cut t p}.ncard : ℝ)

/-- `Z(r,r')(u)` = the number of the linear pairs. -/
noncomputable def Z (r r' : S) (u : G) : ℝ := ((Q.Lin r r' u).ncard : ℝ)

theorem Nc_empty (r r' : S) : Q.Nc ∅ r r' = Q.Z r r' := by
  funext u; simp [Nc, Z]

theorem Z_one {r r' : S} (h : r ≤ r') : Q.Z r r' 1 = 1 := by simp [Z, Q.one r r' h]

/-- One step: the pairs that are cut at `s`, and the others. -/
theorem step {T : Set S} {r s r' : S} {u : G} (hu : u ∈ NC) (h1 : r ≤ s) (h2 : s ≤ r') (hT : ∀ t ∈ T, r ≤ t ∧ t ≤ s) :
    Q.Nc T r r' u = conv ℓ (Q.Nc T r s) (Q.Z s r') u + Q.Nc (insert s T) r r' u := by
  classical
  have hfin : ∀ (P : Q.Pr → Prop) r r' v, {p | p ∈ Q.Lin r r' v ∧ P p}.Finite := fun P r r' v => (Q.fin r r' v).subset fun _ h => h.1
  have e1 : {p | p ∈ Q.Lin r r' u ∧ ∀ t ∈ T, ¬ Q.cut t p} =
      {p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)} ∪ {p | p ∈ Q.Lin r r' u ∧ ∀ t ∈ insert s T, ¬ Q.cut t p} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.forall_mem_insert]
    tauto
  have hdis : Disjoint {p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)} {p | p ∈ Q.Lin r r' u ∧ ∀ t ∈ insert s T, ¬ Q.cut t p} := by
    rw [Set.disjoint_left]
    rintro p ⟨-, h, -⟩ ⟨-, h'⟩
    exact h' s (Set.mem_insert _ _) h
  let f1 : G → Finset Q.Pr := fun v => (hfin (fun p => ∀ t ∈ T, ¬ Q.cut t p) r s v).toFinset
  let f2 : G → Finset Q.Pr := fun v => (Q.fin s r' (v⁻¹ * u)).toFinset
  let I : Finset G := Finset.univ.filter fun v => ℓ v + ℓ (v⁻¹ * u) = ℓ u
  have hb := Q.split hu h1 h2
  have e2 : (fun p => (Q.lo s p, Q.hi s p)) '' {p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)} = ↑(I.biUnion fun v => f1 v ×ˢ f2 v) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_product, I, f1, f2, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨p, ⟨hp, hc, hn⟩, he⟩
      obtain ⟨v, hv, hx, hy⟩ := hb.mapsTo ⟨hp, hc⟩
      rw [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨v, hv, ⟨hx, fun t ht hct => hn t ht ((Q.cut_lo hu (hT t ht).1 (hT t ht).2 h2 hp hc).mpr hct)⟩, hy⟩
    · rintro ⟨v, hv, ⟨hx, hn⟩, hy⟩
      obtain ⟨p, ⟨hp, hc⟩, he⟩ := hb.surjOn (show ((x, y) : Q.Pr × Q.Pr) ∈ _ from ⟨v, hv, hx, hy⟩)
      refine ⟨p, ⟨hp, hc, fun t ht hct => ?_⟩, he⟩
      have := (Q.cut_lo hu (hT t ht).1 (hT t ht).2 h2 hp hc).mp hct
      rw [show Q.lo s p = x from congrArg Prod.fst he] at this
      exact hn t ht this
  have hinj : Set.InjOn (fun p => (Q.lo s p, Q.hi s p)) {p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)} :=
    hb.injOn.mono (show _ ⊆ {p | p ∈ Q.Lin r r' u ∧ Q.cut s p} from fun p hp => ⟨hp.1, hp.2.1⟩)
  have e3 : ({p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)}.ncard : ℝ) = conv ℓ (Q.Nc T r s) (Q.Z s r') u := by
    rw [← hinj.ncard_image, e2, Set.ncard_coe_finset, Finset.card_biUnion]
    · unfold conv
      rw [← Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_product]
      push_cast
      unfold Nc Z
      rw [Set.ncard_eq_toFinset_card _ (hfin _ r s v), Set.ncard_eq_toFinset_card _ (Q.fin s r' (v⁻¹ * u))]
    · intro v _ v' _ hvv
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ hx hx'
      simp only [Finset.mem_product, f1, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hx hx'
      exact hvv (Q.elt hx.1.1 hx'.1.1)
  unfold Nc
  rw [e1, Set.ncard_union_eq hdis (hfin _ _ _ _) (hfin _ _ _ _)]
  push_cast
  rw [e3]
  rfl

/-- The same step with the cuts of `T` above `s`. -/
theorem stepR {T : Set S} {r s r' : S} {u : G} (hu : u ∈ NC) (h1 : r ≤ s) (h2 : s ≤ r') (hT : ∀ t ∈ T, s ≤ t ∧ t ≤ r') :
    Q.Nc T r r' u = conv ℓ (Q.Z r s) (Q.Nc T s r') u + Q.Nc (insert s T) r r' u := by
  classical
  have hfin : ∀ (P : Q.Pr → Prop) r r' v, {p | p ∈ Q.Lin r r' v ∧ P p}.Finite := fun P r r' v => (Q.fin r r' v).subset fun _ h => h.1
  have e1 : {p | p ∈ Q.Lin r r' u ∧ ∀ t ∈ T, ¬ Q.cut t p} =
      {p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)} ∪ {p | p ∈ Q.Lin r r' u ∧ ∀ t ∈ insert s T, ¬ Q.cut t p} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.forall_mem_insert]
    tauto
  have hdis : Disjoint {p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)} {p | p ∈ Q.Lin r r' u ∧ ∀ t ∈ insert s T, ¬ Q.cut t p} := by
    rw [Set.disjoint_left]
    rintro p ⟨-, h, -⟩ ⟨-, h'⟩
    exact h' s (Set.mem_insert _ _) h
  let f1 : G → Finset Q.Pr := fun v => (Q.fin r s v).toFinset
  let f2 : G → Finset Q.Pr := fun v => (hfin (fun p => ∀ t ∈ T, ¬ Q.cut t p) s r' (v⁻¹ * u)).toFinset
  let I : Finset G := Finset.univ.filter fun v => ℓ v + ℓ (v⁻¹ * u) = ℓ u
  have hb := Q.split hu h1 h2
  have e2 : (fun p => (Q.lo s p, Q.hi s p)) '' {p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)} = ↑(I.biUnion fun v => f1 v ×ˢ f2 v) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_product, I, f1, f2, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨p, ⟨hp, hc, hn⟩, he⟩
      obtain ⟨v, hv, hx, hy⟩ := hb.mapsTo ⟨hp, hc⟩
      rw [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨v, hv, hx, ⟨hy, fun t ht hct => hn t ht ((Q.cut_hi hu h1 (hT t ht).1 (hT t ht).2 hp hc).mpr hct)⟩⟩
    · rintro ⟨v, hv, hx, ⟨hy, hn⟩⟩
      obtain ⟨p, ⟨hp, hc⟩, he⟩ := hb.surjOn (show ((x, y) : Q.Pr × Q.Pr) ∈ _ from ⟨v, hv, hx, hy⟩)
      refine ⟨p, ⟨hp, hc, fun t ht hct => ?_⟩, he⟩
      have := (Q.cut_hi hu h1 (hT t ht).1 (hT t ht).2 hp hc).mp hct
      rw [show Q.hi s p = y from congrArg Prod.snd he] at this
      exact hn t ht this
  have hinj : Set.InjOn (fun p => (Q.lo s p, Q.hi s p)) {p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)} :=
    hb.injOn.mono (show _ ⊆ {p | p ∈ Q.Lin r r' u ∧ Q.cut s p} from fun p hp => ⟨hp.1, hp.2.1⟩)
  have e3 : ({p | p ∈ Q.Lin r r' u ∧ (Q.cut s p ∧ ∀ t ∈ T, ¬ Q.cut t p)}.ncard : ℝ) = conv ℓ (Q.Z r s) (Q.Nc T s r') u := by
    rw [← hinj.ncard_image, e2, Set.ncard_coe_finset, Finset.card_biUnion]
    · unfold conv
      rw [← Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_product]
      push_cast
      unfold Nc Z
      rw [Set.ncard_eq_toFinset_card _ (Q.fin r s v), Set.ncard_eq_toFinset_card _ (hfin _ s r' (v⁻¹ * u))]
    · intro v _ v' _ hvv
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ hx hx'
      simp only [Finset.mem_product, f1, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hx hx'
      exact hvv (Q.elt hx.1 hx'.1)
  unfold Nc
  rw [e1, Set.ncard_union_eq hdis (hfin _ _ _ _) (hfin _ _ _ _)]
  push_cast
  rw [e3]
  rfl

theorem Nc_van {T : Set S} {r r' : S} (k : ℕ) (t : ℕ → S) (h1 : ∀ i, i + 1 < k → a (t i) ≤ t (i + 1)) (h2 : ∀ i < k, t i ∈ T ∧ r ≤ t i ∧ t i ≤ r') :
    Van ℓ NC k (Q.Nc T r r') := by
  intro u hu hk
  unfold Nc
  have : {p | p ∈ Q.Lin r r' u ∧ ∀ t ∈ T, ¬ Q.cut t p} = ∅ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, hn⟩
    have := Q.range hu hp k t h1 fun i hi => ⟨(h2 i hi).2.1, (h2 i hi).2.2, hn _ (h2 i hi).1⟩
    omega
  rw [this]; simp

include Q in
/-- The shifted slices `s, s[1], s[2], …`. -/
theorem it_le (s : S) {i j : ℕ} (h : i ≤ j) : a^[i] s ≤ a^[j] s := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (Q.le_shift _)

/-- The set `{s, s[1], …, s[i-1]}`. -/
def ch (a : S ≃o S) (s : S) (i : ℕ) : Set S := {t | ∃ j < i, t = a^[j] s}

/-- The part with the first cut at `s[i]`. -/
noncomputable def E (q s : S) (i : ℕ) : G → ℝ := Q.Nc (ch a s i) q (a^[i] s)

theorem E_van {q s : S} (h : q ≤ s) (i : ℕ) : Van ℓ NC i (Q.E q s i) := by
  refine Q.Nc_van i (fun j => a^[j] s) (fun j _ => ?_) fun j hj => ⟨⟨j, hj, rfl⟩, h.trans (Q.it_le s (Nat.zero_le j)), Q.it_le s hj.le⟩
  show a (a^[j] s) ≤ a^[j + 1] s
  rw [Function.iterate_succ_apply']

theorem expand {q s x : S} (h : q ≤ s) {J : ℕ} (hJ : a^[J] s ≤ x) {u : G} (hu : u ∈ NC) : ∀ k ≤ J + 1,
    Q.Z q x u = ∑ i ∈ Finset.range k, conv ℓ (Q.E q s i) (Q.Z (a^[i] s) x) u + Q.Nc (ch a s k) q x u := by
  intro k hk
  induction k with
  | zero =>
    have : ch a s 0 = ∅ := by ext t; simp [ch]
    rw [this, Q.Nc_empty]; simp
  | succ k ih =>
    rw [ih (by omega), Finset.sum_range_succ, add_assoc]
    congr 1
    have hi : insert (a^[k] s) (ch a s k) = ch a s (k + 1) := by
      ext t
      simp only [ch, Set.mem_insert_iff, Set.mem_setOf_eq]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
        · exact Or.inr ⟨j, h1, rfl⟩
        · exact Or.inl rfl
    rw [← hi]
    refine Q.step hu (h.trans (Q.it_le s (Nat.zero_le k))) ((Q.it_le s (by omega)).trans hJ) ?_
    rintro t ⟨j, hj, rfl⟩
    exact ⟨h.trans (Q.it_le s (Nat.zero_le j)), Q.it_le s hj.le⟩

/-- `Z(s,r)⁻¹ Z(s,r')`. -/
noncomputable def Wq (r r' s : S) : G → ℝ := conv ℓ (cinv ℓ (Q.Z s r)) (Q.Z s r')

theorem Wq_spec (hℓ : IsLen ℓ) {r r' s : S} (h : s ≤ r) : conv ℓ (Q.Z s r) (Q.Wq r r' s) = Q.Z s r' := by
  unfold Wq
  rw [← conv_assoc hℓ, conv_cinv hℓ (Q.Z_one h), conv_unit_left hℓ]

theorem conv_sum_left {ι : Type*} (t : Finset ι) (F : ι → G → ℝ) (H : G → ℝ) (w : G) :
    conv ℓ (fun v => ∑ i ∈ t, F i v) H w = ∑ i ∈ t, conv ℓ (F i) H w := by
  unfold conv
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [Finset.sum_mul]
  · simp

/-- **Main lemma.** `Z(q,r') = Z(q,r) · Z(s,r)⁻¹ Z(s,r')` modulo `A_(J+1)`, if `q ≤ s` and `s[J] ≤ r`. -/
theorem main (hℓ : IsLen ℓ) (hD : Down ℓ NC) {r r' : S} (hr : r ≤ r') : ∀ (J : ℕ) (q s : S), q ≤ s → a^[J] s ≤ r →
    Van ℓ NC (J + 1) fun u => Q.Z q r' u - conv ℓ (Q.Z q r) (Q.Wq r r' s) u := by
  intro J
  induction J using Nat.strong_induction_on with
  | _ J IH =>
  intro q s hqs hJ u hu hlt
  have hs : ∀ i ≤ J, a^[i] s ≤ r := fun i hi => (Q.it_le s hi).trans hJ
  have hs0 : s ≤ r := hs 0 (Nat.zero_le J)
  have e1 := Q.expand hqs (hJ.trans hr) hu (J + 1) le_rfl
  have v1 : ∀ x, a^[J] s ≤ x → Van ℓ NC (J + 1) (Q.Nc (ch a s (J + 1)) q x) := fun x hx =>
    Q.Nc_van (J + 1) (fun j => a^[j] s) (fun j _ => by show a (a^[j] s) ≤ a^[j + 1] s; rw [Function.iterate_succ_apply'])
      fun j hj => ⟨⟨j, hj, rfl⟩, hqs.trans (Q.it_le s (Nat.zero_le j)), (Q.it_le s (by omega)).trans hx⟩
  rw [v1 _ (hJ.trans hr) u hu hlt, add_zero] at e1
  have e2 : conv ℓ (Q.Z q r) (Q.Wq r r' s) u = ∑ i ∈ Finset.range (J + 1), conv ℓ (Q.E q s i) (conv ℓ (Q.Z (a^[i] s) r) (Q.Wq r r' s)) u := by
    rw [conv_congr (F' := fun v => ∑ i ∈ Finset.range (J + 1), conv ℓ (Q.E q s i) (Q.Z (a^[i] s) r) v + Q.Nc (ch a s (J + 1)) q r v)
      (H' := Q.Wq r r' s) (fun v hv => ⟨Q.expand hqs hJ (hD u hu v hv).1 (J + 1) le_rfl, rfl⟩), conv_add_left]
    dsimp only
    rw [conv_sum_left]
    have := (v1 r hJ).conv hD (Van.zero (Q.Wq r r' s)) u hu (by omega)
    rw [this, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [conv_assoc hℓ]
  show Q.Z q r' u - conv ℓ (Q.Z q r) (Q.Wq r r' s) u = 0
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ J := by have := Finset.mem_range.mp hi; omega
  rw [← conv_sub_right]
  have key : Van ℓ NC (J + 1 - i) fun v => Q.Z (a^[i] s) r' v - conv ℓ (Q.Z (a^[i] s) r) (Q.Wq r r' s) v := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · intro v _ _
      show Q.Z s r' v - conv ℓ (Q.Z s r) (Q.Wq r r' s) v = 0
      rw [Q.Wq_spec hℓ hs0, sub_self]
    · have h1 := IH (J - i) (by omega) s (a^[i] s) (Q.it_le s (Nat.zero_le i)) (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi']; exact hJ)
      rw [← Q.Wq_spec hℓ (r := r) (r' := r') hs0] at h1
      have h2 := van_cancel hℓ hD (Q.Z_one hs0) h1
      have h3 := (Van.zero (ℓ := ℓ) (NC := NC) (Q.Z (a^[i] s) r)).conv hD h2
      intro v hv hvl
      have h4 := h3 v hv (by omega)
      rw [conv_sub_right, Q.Wq_spec hℓ (hs i hi')] at h4
      show Q.Z (a^[i] s) r' v - conv ℓ (Q.Z (a^[i] s) r) (Q.Wq r r' s) v = 0
      linarith
  have := (Q.E_van hqs i).conv hD key u hu (by omega)
  exact this

theorem Wq_diff (hℓ : IsLen ℓ) (hD : Down ℓ NC) {r r' : S} (hr : r ≤ r') {J : ℕ} {q s : S} (h : q ≤ s) (hJ : a^[J] s ≤ r) :
    Van ℓ NC (J + 1) fun u => Q.Wq r r' q u - Q.Wq r r' s u := by
  have h1 := Q.main hℓ hD hr J q s h hJ
  have hq : q ≤ r := h.trans ((Q.it_le s (Nat.zero_le J)).trans hJ)
  rw [← Q.Wq_spec hℓ (r := r) (r' := r') hq] at h1
  exact van_cancel hℓ hD (Q.Z_one hq) h1

theorem symm_it (N : ℕ) (r : S) : a^[N] (a.symm^[N] r) = r :=
  Function.LeftInverse.iterate (fun x => a.apply_symm_apply x) N r

variable (ℓ) in
/-- The rank: the largest value of `ℓ`. -/
def rk : ℕ := Finset.univ.sup ℓ

noncomputable def U (r r' : S) : G → ℝ := Q.Wq r r' (a.symm^[rk ℓ] r)

/-- **Proposition 12 (a)** of the source: `Z(q,r')(u) = (Z(q,r) U(r,r'))(u)` whenever `q[ℓ(u)] ≤ r`. -/
theorem U_spec (hℓ : IsLen ℓ) (hD : Down ℓ NC) {q r r' : S} (hr : r ≤ r') {u : G} (hu : u ∈ NC) (h : a^[ℓ u] q ≤ r) :
    Q.Z q r' u = conv ℓ (Q.Z q r) (Q.U r r') u := by
  obtain ⟨s, h1, h2⟩ := Q.low q (a.symm^[rk ℓ] r)
  have hrk : ∀ v, ℓ v ≤ rk ℓ := fun v => Finset.le_sup (Finset.mem_univ v)
  have hq : q ≤ r := (Q.it_le q (Nat.zero_le _)).trans h
  have d1 := Q.Wq_diff hℓ hD hr h1 h
  have d2 := Q.Wq_diff hℓ hD hr h2 (symm_it (rk ℓ) r).le
  rw [← Q.Wq_spec hℓ (r := r) (r' := r') hq]
  refine conv_congr fun v hv => ⟨rfl, ?_⟩
  have hm := (hD u hu v hv).2
  have e1 := d1 _ hm (by omega)
  have e2 := d2 _ hm (by have := hrk (v⁻¹ * u); omega)
  unfold U
  linarith

theorem Z_top (hℓ : IsLen ℓ) (hD : Down ℓ NC) {q r r' : S} (hr : r ≤ r') (h : a^[rk ℓ] q ≤ r) {u : G} (hu : u ∈ NC) :
    Q.Z q r' u = conv ℓ (Q.Z q r) (Q.U r r') u :=
  Q.U_spec hℓ hD hr hu ((Q.it_le q (Finset.le_sup (Finset.mem_univ u))).trans h)

/-- **Uniqueness** in Proposition 12: one slice `q` far below `r` fixes `U(r,r')`. -/
theorem U_unique (hℓ : IsLen ℓ) (hD : Down ℓ NC) {q r r' : S} (hr : r ≤ r') (h : a^[rk ℓ] q ≤ r) {F : G → ℝ}
    (hF : ∀ u ∈ NC, Q.Z q r' u = conv ℓ (Q.Z q r) F u) : ∀ u ∈ NC, F u = Q.U r r' u := by
  have hv : Van ℓ NC (rk ℓ + 1) fun u => conv ℓ (Q.Z q r) F u - conv ℓ (Q.Z q r) (Q.U r r') u := fun u hu _ => by
    show conv ℓ (Q.Z q r) F u - conv ℓ (Q.Z q r) (Q.U r r') u = 0
    rw [← hF u hu, ← Q.Z_top hℓ hD hr h hu, sub_self]
  intro u hu
  have := van_cancel hℓ hD (Q.Z_one ((Q.it_le q (Nat.zero_le _)).trans h)) hv u hu
    (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u)))
  linarith

/-- **Proposition 12 (b)**: `U(r,r') U(r',r'') = U(r,r'')`. -/
theorem U_mul (hℓ : IsLen ℓ) (hD : Down ℓ NC) {r r' r'' : S} (h1 : r ≤ r') (h2 : r' ≤ r'') : ∀ u ∈ NC,
    conv ℓ (Q.U r r') (Q.U r' r'') u = Q.U r r'' u := by
  have hq := (symm_it (a := a) (rk ℓ) r).le
  refine Q.U_unique hℓ hD (h1.trans h2) hq fun u hu => ?_
  rw [Q.Z_top hℓ hD h2 (hq.trans h1) hu, ← conv_assoc hℓ]
  exact conv_congr fun v hv => ⟨Q.Z_top hℓ hD h1 hq (hD u hu v hv).1, rfl⟩

theorem U_self (hℓ : IsLen ℓ) (hD : Down ℓ NC) (r : S) : ∀ u ∈ NC, Q.U r r u = unitFn u := by
  intro u hu
  exact (Q.U_unique hℓ hD le_rfl (symm_it (a := a) (rk ℓ) r).le (F := unitFn) (fun v _ => by rw [conv_unit_right hℓ]) u hu).symm

/-- A symmetry `g` of the slices that acts on the counts by the conjugation with `c` acts so on the transfer elements. -/
theorem U_equiv (hℓ : IsLen ℓ) (hc : Cls ℓ) (hD : Down ℓ NC) (g : S ≃o S) (hg : ∀ r, a (g r) = g (a r)) (c : G) (hN : ∀ u ∈ NC, c * u * c⁻¹ ∈ NC)
    (hZ : ∀ r r', r ≤ r' → Q.Z (g r) (g r') = tauF c (Q.Z r r')) {r r' : S} (hr : r ≤ r') : ∀ u ∈ NC, Q.U (g r) (g r') u = tauF c (Q.U r r') u := by
  have hq := (symm_it (a := a) (rk ℓ) r).le
  set q := a.symm^[rk ℓ] r
  have hgi : ∀ i x, a^[i] (g x) = g (a^[i] x) := by
    intro i x
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg]
  have hqr : q ≤ r := (Q.it_le q (Nat.zero_le _)).trans hq
  intro u hu
  refine (Q.U_unique hℓ hD (g.monotone hr) (q := g q) (by rw [hgi]; exact g.monotone hq) (fun v hv => ?_) u hu).symm
  rw [hZ q r' (hqr.trans hr), hZ q r hqr, tau_conv hc]
  exact Q.Z_top hℓ hD hr hq (hN v hv)

end CutSys
end JALL

/-! ## Part 2 -/
namespace JALL
open PRINTBR Polynomial

/-! ### The ring of the functions on the interval -/

section Rg
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ} {NC : Set G}

/-- The functions on the group with the convolution as the product. -/
def Cv (_ : IsLen ℓ) : Type := G → ℝ

noncomputable instance (hℓ : IsLen ℓ) : Ring (Cv hℓ) :=
  { (inferInstance : AddCommGroup (G → ℝ)) with
    mul := fun F H => conv ℓ F H
    one := unitFn
    left_distrib := fun F H K => funext fun w => by
      show conv ℓ F (fun v => H v + K v) w = conv ℓ F H w + conv ℓ F K w
      unfold conv
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    right_distrib := fun F H K => conv_add_left F H K
    zero_mul := fun F => funext fun w => by
      show conv ℓ (fun _ => 0) F w = 0
      simp [conv]
    mul_zero := fun F => funext fun w => by
      show conv ℓ F (fun _ => 0) w = 0
      simp [conv]
    mul_assoc := fun F H K => conv_assoc hℓ F H K
    one_mul := fun F => conv_unit_left hℓ F
    mul_one := fun F => conv_unit_right hℓ F }

/-- Equality on `NC`. -/
noncomputable def eqNC (hℓ : IsLen ℓ) (hD : Down ℓ NC) : RingCon (Cv hℓ) where
  r F H := ∀ u ∈ NC, F u = H u
  iseqv := ⟨fun _ _ _ => rfl, fun h u hu => (h u hu).symm, fun h h' u hu => (h u hu).trans (h' u hu)⟩
  add' := fun h h' u hu => congrArg₂ (fun x y : ℝ => x + y) (h u hu) (h' u hu)
  mul' := fun {F F' H H'} h h' u hu => conv_congr fun v hv => ⟨h v (hD u hu v hv).1, h' _ (hD u hu v hv).2⟩

/-- The class of `F` in the ring of the functions on `NC`. -/
noncomputable def cl (hℓ : IsLen ℓ) (hD : Down ℓ NC) (F : G → ℝ) : (eqNC hℓ hD).Quotient := (eqNC hℓ hD).mk' (show Cv hℓ from F)

theorem cl_eq {hℓ : IsLen ℓ} {hD : Down ℓ NC} {F H : G → ℝ} : cl hℓ hD F = cl hℓ hD H ↔ ∀ u ∈ NC, F u = H u := RingCon.eq _

theorem cl_conv (hℓ : IsLen ℓ) (hD : Down ℓ NC) (F H : G → ℝ) : cl hℓ hD (conv ℓ F H) = cl hℓ hD F * cl hℓ hD H := rfl
theorem cl_unit (hℓ : IsLen ℓ) (hD : Down ℓ NC) : cl hℓ hD unitFn = 1 := rfl
theorem cl_sub (hℓ : IsLen ℓ) (hD : Down ℓ NC) (F H : G → ℝ) : cl hℓ hD (fun u => F u - H u) = cl hℓ hD F - cl hℓ hD H := rfl
theorem cl_sum (hℓ : IsLen ℓ) (hD : Down ℓ NC) {ι : Type*} (t : Finset ι) (F : ι → G → ℝ) :
    cl hℓ hD (fun u => ∑ i ∈ t, F i u) = ∑ i ∈ t, cl hℓ hD (F i) := by
  have : (fun u => ∑ i ∈ t, F i u) = ∑ i ∈ t, F i := by funext u; rw [Finset.sum_apply]
  rw [this]
  exact map_sum (eqNC hℓ hD).mk' (fun i => (show Cv hℓ from F i)) t

theorem cl_inv (hℓ : IsLen ℓ) (hD : Down ℓ NC) {F : G → ℝ} (h : F 1 = 1) : cl hℓ hD F * cl hℓ hD (cinv ℓ F) = 1 := by
  rw [← cl_conv, conv_cinv hℓ h, cl_unit]
theorem inv_cl (hℓ : IsLen ℓ) (hD : Down ℓ NC) {F : G → ℝ} (h : F 1 = 1) : cl hℓ hD (cinv ℓ F) * cl hℓ hD F = 1 := by
  rw [← cl_conv, cinv_conv hℓ h, cl_unit]

theorem cinv_one (hℓ : IsLen ℓ) (F : G → ℝ) : cinv ℓ F 1 = 1 := by
  unfold cinv rpow
  rw [hℓ.one]
  simp [npow, unitFn]

end Rg

namespace CutSys
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ} {NC : Set G} {S : Type} [PartialOrder S] {a : S ≃o S} (Q : CutSys ℓ NC a)

theorem U_one (hℓ : IsLen ℓ) {r r' : S} (hr : r ≤ r') : Q.U r r' 1 = 1 := by
  have h : a.symm^[rk ℓ] r ≤ r := (Q.it_le _ (Nat.zero_le (rk ℓ))).trans (symm_it (a := a) (rk ℓ) r).le
  unfold U Wq
  rw [conv_one hℓ, cinv_one hℓ, Q.Z_one (h.trans hr), one_mul]

/-- First cut: a chain `x 0 ≤ x 1 ≤ …`, the pairs between `q` and `y` by their first cut. -/
theorem firstCut {x : ℕ → S} (hx : Monotone x) {q y : S} (hq : q ≤ x 0) {u : G} (hu : u ∈ NC) (k : ℕ) (hy : ∀ i < k, x i ≤ y) :
    Q.Z q y u = ∑ i ∈ Finset.range k, conv ℓ (Q.Nc (x '' Set.Iio i) q (x i)) (Q.Z (x i) y) u + Q.Nc (x '' Set.Iio k) q y u := by
  induction k with
  | zero =>
    rw [show x '' Set.Iio 0 = ∅ by simp, Q.Nc_empty]; simp
  | succ k ih =>
    rw [ih fun i hi => hy i (by omega), Finset.sum_range_succ, add_assoc]
    congr 1
    have hi : insert (x k) (x '' Set.Iio k) = x '' Set.Iio (k + 1) := by
      rw [← Set.image_insert_eq]
      congr 1
      ext j; simp only [Set.mem_insert_iff, Set.mem_Iio]; omega
    rw [← hi]
    refine Q.step hu (hq.trans (hx (Nat.zero_le k))) (hy k (by omega)) ?_
    rintro t ⟨j, hj, rfl⟩
    exact ⟨hq.trans (hx (Nat.zero_le j)), hx (le_of_lt hj)⟩

/-- Last cut: the pairs between `q` and `x p` by their last cut among `x (p-1), …, x (p-k)`. -/
theorem lastCut {x : ℕ → S} (hx : Monotone x) {q : S} (hq : q ≤ x 0) {u : G} (hu : u ∈ NC) (p k : ℕ) (hk : k ≤ p) :
    Q.Z q (x p) u = ∑ i ∈ Finset.Ico (p - k) p, conv ℓ (Q.Z q (x i)) (Q.Nc (x '' Set.Ioo i p) (x i) (x p)) u +
      Q.Nc (x '' Set.Ico (p - k) p) q (x p) u := by
  induction k with
  | zero => simp [Q.Nc_empty]
  | succ k ih =>
    have e : p - (k + 1) + 1 = p - k := by omega
    rw [ih (by omega), Finset.sum_eq_sum_Ico_succ_bot (show p - (k + 1) < p by omega), e]
    have hi : insert (x (p - (k + 1))) (x '' Set.Ico (p - k) p) = x '' Set.Ico (p - (k + 1)) p := by
      rw [← Set.image_insert_eq]
      congr 1
      ext j; simp only [Set.mem_insert_iff, Set.mem_Ico]; omega
    have hj : Set.Ioo (p - (k + 1)) p = Set.Ico (p - k) p := by ext j; simp only [Set.mem_Ioo, Set.mem_Ico]; omega
    rw [Q.stepR hu (hq.trans (hx (Nat.zero_le (p - (k + 1))))) (hx (Nat.sub_le p (k + 1))) (T := x '' Set.Ico (p - k) p), hi, hj]
    · ring
    · rintro t ⟨j, hj, rfl⟩
      exact ⟨hx (by have := hj.1; omega), hx hj.2.le⟩

end CutSys
end JALL

/-! ## Part 3 -/
namespace JALL
open PRINTBR Polynomial

namespace CutSys
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ} {NC : Set G} {S : Type} [PartialOrder S] {a : S ≃o S} (Q : CutSys ℓ NC a)

/-- `θ(z) = U(z,Y) Z(z,Y)⁻¹`. -/
noncomputable def th (Y z : S) : G → ℝ := conv ℓ (Q.U z Y) (cinv ℓ (Q.Z z Y))

theorem th_Z (hℓ : IsLen ℓ) {Y z : S} (h : z ≤ Y) : conv ℓ (Q.th Y z) (Q.Z z Y) = Q.U z Y := by
  unfold th
  rw [conv_assoc hℓ, cinv_conv hℓ (Q.Z_one h), conv_unit_right hℓ]

theorem th_one (hℓ : IsLen ℓ) {Y z : S} (h : z ≤ Y) : Q.th Y z 1 = 1 := by
  unfold th
  rw [conv_one hℓ, cinv_one hℓ, Q.U_one hℓ h, one_mul]

/-- `θ(z) Z(z,y) = U(z,y)` at the elements `v` with `z[ℓ(v)] ≤ y`. -/
theorem th_near (hℓ : IsLen ℓ) (hD : Down ℓ NC) {Y z y : S} (h1 : z ≤ y) (h2 : y ≤ Y) {v : G} (hv : v ∈ NC) (h : a^[ℓ v] z ≤ y) :
    conv ℓ (Q.th Y z) (Q.Z z y) v = Q.U z y v := by
  have hU := conv_cinv hℓ (Q.U_one hℓ h2)
  have e1 : conv ℓ (Q.th Y z) (Q.Z z y) = conv ℓ (conv ℓ (Q.th Y z) (conv ℓ (Q.Z z y) (Q.U y Y))) (cinv ℓ (Q.U y Y)) := by
    rw [conv_assoc hℓ, conv_assoc hℓ (Q.Z z y), hU, conv_unit_right hℓ]
  have e2 : Q.U z y = conv ℓ (conv ℓ (Q.U z y) (Q.U y Y)) (cinv ℓ (Q.U y Y)) := by
    rw [conv_assoc hℓ, hU, conv_unit_right hℓ]
  rw [e1, e2]
  refine conv_congr fun v' hv' => ⟨?_, rfl⟩
  have hvN := (hD v hv v' hv').1
  rw [Q.U_mul hℓ hD h1 h2 v' hvN, ← Q.th_Z hℓ (h1.trans h2)]
  refine conv_congr fun w hw => ⟨rfl, ?_⟩
  exact (Q.U_spec hℓ hD h2 (hD v' hvN w hw).2 ((Q.it_le z (by omega)).trans h)).symm

section Circle
variable (hℓ : IsLen ℓ) (hc : Cls ℓ) (hD : Down ℓ NC) {c : G} (hcN : c ∈ NC) (hN : ∀ u ∈ NC, c * u * c⁻¹ ∈ NC)
  {s : ℕ → S} (hs : Monotone s) {h L : ℕ} (hsa : ∀ p, a (s p) = s (p + h)) (sh : S ≃o S) (hshs : ∀ p, sh (s p) = s (p + L))
  (hsha : ∀ r, a (sh r) = sh (a r)) (hle : ∀ r, r ≤ sh r) (hZ : ∀ r r', r ≤ r' → Q.Z (sh r) (sh r') = tauF c (Q.Z r r'))
  (hm : ∀ u ∈ NC, h * ℓ u < L)

/-- The pairs from `s(i+L)` to `s(p+L)` that are cut at none of the slices between. -/
noncomputable def Ig (s : ℕ → S) (L i p : ℕ) : G → ℝ := Q.Nc ((fun j => s (j + L)) '' Set.Ioo i p) (s (i + L)) (s (p + L))

/-- The pairs from `z` to `s(p+L)` that are cut at none of `s(L), …, s(p-1+L)`. -/
noncomputable def Kg (s : ℕ → S) (L p : ℕ) (z : S) : G → ℝ := Q.Nc ((fun j => s (j + L)) '' Set.Iio p) z (s (p + L))

/-- `V(p) = U(x_0,x_p) - ∑_(i<p) U(x_0,x_i) I(i,p)`, `x_i = s(i+L)`. -/
noncomputable def Vg (s : ℕ → S) (L p : ℕ) : G → ℝ := fun u =>
  Q.U (s (0 + L)) (s (p + L)) u - ∑ i ∈ Finset.range p, conv ℓ (Q.U (s (0 + L)) (s (i + L))) (Q.Ig s L i p) u

include hsa in
theorem it_s (j p : ℕ) : a^[j] (s p) = s (p + h * j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, hsa]; congr 1; ring

include hs hsa in
theorem Nc_zero {T : Set S} {r r' : S} {q : ℕ} {u : G} (hu : u ∈ NC) (h1 : ∀ j ≤ h * ℓ u, s (q + j) ∈ T ∧ r ≤ s (q + j) ∧ s (q + j) ≤ r') :
    Q.Nc T r r' u = 0 := by
  refine Q.Nc_van (ℓ u + 1) (fun j => s (q + h * j)) (fun j _ => ?_) (fun j hj => h1 _ (Nat.mul_le_mul_left h (by omega))) u hu (by omega)
  show a (s (q + h * j)) ≤ s (q + h * (j + 1))
  rw [hsa]
  exact le_of_eq (by congr 1; ring)

include hs hsa hm in
/-- `θ(z) K(p,z) = U(z,x_0) V(p)`. -/
theorem claimK {Y z : S} {p : ℕ} (hz0 : z ≤ s (0 + L)) (hY : s (p + L) ≤ Y)
    (hz : ∀ i ≤ p, ∀ v ∈ NC, p + h * ℓ v ≤ i + L → a^[ℓ v] z ≤ s (i + L)) :
    cl hℓ hD (Q.th Y z) * cl hℓ hD (Q.Kg s L p z) = cl hℓ hD (Q.U z (s (0 + L))) * cl hℓ hD (Q.Vg s L p) := by
  have hx : Monotone fun j => s (j + L) := fun i j hij => hs (by omega)
  have hzx : ∀ i, z ≤ s (i + L) := fun i => hz0.trans (hx (Nat.zero_le i))
  have e1 : cl hℓ hD (Q.Z z (s (p + L))) = ∑ i ∈ Finset.range p, cl hℓ hD (Q.Z z (s (i + L))) * cl hℓ hD (Q.Ig s L i p) + cl hℓ hD (Q.Kg s L p z) := by
    have : cl hℓ hD (Q.Z z (s (p + L))) = cl hℓ hD (fun u => ∑ i ∈ Finset.range p, conv ℓ (Q.Z z (s (i + L))) (Q.Ig s L i p) u) + cl hℓ hD (Q.Kg s L p z) := by
      refine cl_eq.mpr fun u hu => ?_
      have := Q.lastCut hx hz0 hu p p le_rfl
      rw [Nat.sub_self, show Set.Ico 0 p = Set.Iio p by ext j; simp, ← Finset.range_eq_Ico] at this
      exact this
    rw [this, cl_sum]; rfl
  have e2 : cl hℓ hD (Q.th Y z) * cl hℓ hD (Q.Z z (s (p + L))) = cl hℓ hD (Q.U z (s (p + L))) :=
    cl_eq.mpr fun v hv => Q.th_near hℓ hD (hzx p) hY hv (hz p le_rfl v hv (by have := hm v hv; omega))
  have e3 : ∀ i ∈ Finset.range p, cl hℓ hD (Q.th Y z) * (cl hℓ hD (Q.Z z (s (i + L))) * cl hℓ hD (Q.Ig s L i p)) =
      cl hℓ hD (Q.U z (s (0 + L))) * (cl hℓ hD (Q.U (s (0 + L)) (s (i + L))) * cl hℓ hD (Q.Ig s L i p)) := by
    intro i hi
    have hip := Finset.mem_range.mp hi
    rw [← mul_assoc, ← mul_assoc]
    have e4 : cl hℓ hD (Q.U z (s (0 + L))) * cl hℓ hD (Q.U (s (0 + L)) (s (i + L))) = cl hℓ hD (Q.U z (s (i + L))) :=
      cl_eq.mpr (Q.U_mul hℓ hD hz0 (hx (Nat.zero_le i)))
    rw [e4]
    refine cl_eq.mpr fun v hv => ?_
    show (∑ w : G, if ℓ w + ℓ (w⁻¹ * v) = ℓ v then conv ℓ (Q.th Y z) (Q.Z z (s (i + L))) w * Q.Ig s L i p (w⁻¹ * v) else 0) =
      ∑ w : G, if ℓ w + ℓ (w⁻¹ * v) = ℓ v then Q.U z (s (i + L)) w * Q.Ig s L i p (w⁻¹ * v) else 0
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · by_cases h1 : p + h * ℓ w ≤ i + L
      · rw [Q.th_near hℓ hD (hzx i) ((hx hip.le).trans hY) (hD v hv w hw).1 (hz i hip.le w (hD v hv w hw).1 h1)]
      · have h2 := hm v hv
        rw [← hw, Nat.mul_add] at h2
        have h3 : Q.Ig s L i p (w⁻¹ * v) = 0 := by
          refine Q.Nc_zero hs hsa (q := i + 1 + L) (hD v hv w hw).2 fun j hj => ⟨⟨i + 1 + j, ⟨by omega, by omega⟩, ?_⟩, hs (by omega), hs (by omega)⟩
          show s (i + 1 + j + L) = s (i + 1 + L + j)
          congr 1; omega
        rw [h3, mul_zero, mul_zero]
    · rfl
  have e5 : cl hℓ hD (Q.Kg s L p z) = cl hℓ hD (Q.Z z (s (p + L))) - ∑ i ∈ Finset.range p, cl hℓ hD (Q.Z z (s (i + L))) * cl hℓ hD (Q.Ig s L i p) := by
    rw [e1]; abel
  have e6 : cl hℓ hD (Q.Vg s L p) = cl hℓ hD (Q.U (s (0 + L)) (s (p + L))) - ∑ i ∈ Finset.range p, cl hℓ hD (Q.U (s (0 + L)) (s (i + L))) * cl hℓ hD (Q.Ig s L i p) := by
    unfold Vg
    rw [cl_sub, cl_sum]; rfl
  have e7 : cl hℓ hD (Q.U z (s (0 + L))) * cl hℓ hD (Q.U (s (0 + L)) (s (p + L))) = cl hℓ hD (Q.U z (s (p + L))) :=
    cl_eq.mpr (Q.U_mul hℓ hD hz0 (hx (Nat.zero_le p)))
  rw [e5, e6, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, e2, e7, Finset.sum_congr rfl e3]

include hℓ hD hs hsa hshs hsha hle hZ hm hcN hN hc in
/-- **Proposition 13 (a) of the source**, for a cut system with the hypotheses of the `variable` line of this section: `l` a length and a class function, `NC` closed under the two parts of a reduced product and under the
conjugation with `c`, `c` in `NC`, slices `s_p` with `s_p[1] = s_(p+h)`, a symmetry `sh` with `sh(s_p) = s_(p+L)` and the law of the counts, and `h l(u) < L` on `NC`. The count of the pairs on the circle by their first cut is `U(s_0, s_L)(c)`. -/
theorem circle : ∑ p ∈ Finset.range L, Q.Kg s L p (s p) c = Q.U (s 0) (s L) c := by
  classical
  set Y := a^[rk ℓ] (s (L + L)) with hY
  have hsY : ∀ p ≤ L + L, s p ≤ Y := fun p hp => (hs hp).trans (Q.it_le _ (Nat.zero_le (rk ℓ)))
  have hx : Monotone fun j => s (j + L) := fun i j hij => hs (by omega)
  let w : ℕ → G → ℝ := fun p => conv ℓ (Q.U (s 0) (s p)) (Q.th Y (s p))
  let W : ℕ → G → ℝ := fun p => tauF c (cinv ℓ (w p))
  have w1 : ∀ p ≤ L, w p 1 = 1 := fun p hp => by
    show conv ℓ _ _ 1 = 1
    rw [conv_one hℓ, Q.U_one hℓ (hs (Nat.zero_le p)), Q.th_one hℓ (hsY p (by omega)), one_mul]
  have Ww : ∀ p ≤ L, cl hℓ hD (W p) * cl hℓ hD (tauF c (w p)) = 1 := fun p hp => by
    rw [← cl_conv, tau_conv hc, cinv_conv hℓ (w1 p hp), tau_unit, cl_unit]
  -- `W(p) U(x_0,Y) = Z(x_p,Y)`
  have hW : ∀ p < L, cl hℓ hD (Q.Z (s (p + L)) Y) = cl hℓ hD (W p) * cl hℓ hD (Q.U (s (0 + L)) Y) := by
    intro p hp
    have hYs := hle Y
    have hxY : s (p + L) ≤ Y := hsY _ (by omega)
    have a1 : cl hℓ hD (tauF c (Q.th Y (s p))) * cl hℓ hD (Q.Z (s (p + L)) (sh Y)) = cl hℓ hD (Q.U (s (p + L)) (sh Y)) := by
      have b1 : cl hℓ hD (Q.U (s (p + L)) (sh Y)) = cl hℓ hD (tauF c (Q.U (s p) Y)) := by
        rw [← hshs]
        exact cl_eq.mpr (Q.U_equiv hℓ hc hD sh hsha c hN hZ (hsY p (by omega)))
      rw [b1, ← hshs, hZ _ _ (hsY p (by omega)), ← cl_conv, tau_conv hc, Q.th_Z hℓ (hsY p (by omega))]
    have a2 : cl hℓ hD (Q.Z (s (p + L)) (sh Y)) = cl hℓ hD (Q.Z (s (p + L)) Y) * cl hℓ hD (Q.U Y (sh Y)) :=
      cl_eq.mpr fun u hu => Q.Z_top hℓ hD hYs ((a.monotone.iterate (rk ℓ)) (hs (by omega : p + L ≤ L + L))) hu
    have a3 : cl hℓ hD (Q.U (s (p + L)) (sh Y)) = cl hℓ hD (Q.U (s (p + L)) Y) * cl hℓ hD (Q.U Y (sh Y)) :=
      (cl_eq.mpr (Q.U_mul hℓ hD hxY hYs)).symm
    have a4 : cl hℓ hD (tauF c (Q.th Y (s p))) * cl hℓ hD (Q.Z (s (p + L)) Y) = cl hℓ hD (Q.U (s (p + L)) Y) := by
      have := congrArg (· * cl hℓ hD (cinv ℓ (Q.U Y (sh Y)))) (a1.trans a3)
      rw [a2] at this
      simpa only [mul_assoc, cl_inv hℓ hD (Q.U_one hℓ hYs), mul_one] using this
    have a5 : cl hℓ hD (tauF c (w p)) = cl hℓ hD (Q.U (s (0 + L)) (s (p + L))) * cl hℓ hD (tauF c (Q.th Y (s p))) := by
      have b1 : cl hℓ hD (Q.U (s (0 + L)) (s (p + L))) = cl hℓ hD (tauF c (Q.U (s 0) (s p))) := by
        rw [← hshs, ← hshs]
        exact cl_eq.mpr (Q.U_equiv hℓ hc hD sh hsha c hN hZ (hs (Nat.zero_le p)))
      rw [b1, ← cl_conv, tau_conv hc]
    have a6 : cl hℓ hD (Q.U (s (0 + L)) (s (p + L))) * cl hℓ hD (Q.U (s (p + L)) Y) = cl hℓ hD (Q.U (s (0 + L)) Y) :=
      cl_eq.mpr (Q.U_mul hℓ hD (hx (Nat.zero_le p)) hxY)
    calc cl hℓ hD (Q.Z (s (p + L)) Y) = cl hℓ hD (W p) * cl hℓ hD (tauF c (w p)) * cl hℓ hD (Q.Z (s (p + L)) Y) := by rw [Ww p hp.le, one_mul]
      _ = cl hℓ hD (W p) * cl hℓ hD (Q.U (s (0 + L)) Y) := by rw [a5, mul_assoc, mul_assoc, a4, a6]
  -- the identity `∑ V(p) W(p) = 1`
  have hone : ∑ p ∈ Finset.range L, cl hℓ hD (Q.Vg s L p) * cl hℓ hD (W p) = 1 := by
    set z := a.symm^[rk ℓ] (s 0) with hzd
    have hz1 : a^[rk ℓ] z = s 0 := symm_it (rk ℓ) (s 0)
    have hz2 : z ≤ s 0 := (Q.it_le z (Nat.zero_le (rk ℓ))).trans hz1.le
    have hzx : z ≤ s (0 + L) := hz2.trans (hs (Nat.zero_le _))
    have hzY : z ≤ Y := hz2.trans (hsY 0 (Nat.zero_le _))
    have hz3 : ∀ v : G, a^[ℓ v] z ≤ s 0 := fun v => (Q.it_le z (Finset.le_sup (Finset.mem_univ v))).trans hz1.le
    have a1 : cl hℓ hD (Q.Z z Y) = ∑ p ∈ Finset.range L, cl hℓ hD (Q.Kg s L p z) * cl hℓ hD (Q.Z (s (p + L)) Y) := by
      have : cl hℓ hD (Q.Z z Y) = cl hℓ hD (fun u => ∑ p ∈ Finset.range L, conv ℓ (Q.Kg s L p z) (Q.Z (s (p + L)) Y) u) := by
        refine cl_eq.mpr fun u hu => ?_
        have := Q.firstCut hx hzx hu L (y := Y) fun i hi => hsY _ (by omega)
        have h0 : Q.Nc ((fun j => s (j + L)) '' Set.Iio L) z Y u = 0 := by
          refine Q.Nc_zero hs hsa (q := L) hu fun j hj => ?_
          have h1 := hm u hu
          have h2 : j < L := lt_of_le_of_lt hj h1
          exact ⟨⟨j, h2, by show s (j + L) = s (L + j); congr 1; omega⟩, hzx.trans (hs (by omega)), hsY _ (by omega)⟩
        rw [h0, add_zero] at this
        exact this
      rw [this, cl_sum]; rfl
    have a2 : cl hℓ hD (Q.U z (s (0 + L))) * cl hℓ hD (Q.U (s (0 + L)) Y) = cl hℓ hD (Q.U z Y) :=
      cl_eq.mpr (Q.U_mul hℓ hD hzx (hsY _ (by omega)))
    have a3 : cl hℓ hD (Q.U z Y) = cl hℓ hD (Q.U z (s (0 + L))) * (∑ p ∈ Finset.range L, cl hℓ hD (Q.Vg s L p) * cl hℓ hD (W p)) * cl hℓ hD (Q.U (s (0 + L)) Y) := by
      rw [← Q.th_Z hℓ hzY, cl_conv, a1, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpL := Finset.mem_range.mp hp
      rw [hW p hpL, ← mul_assoc, Q.claimK hℓ hD hs hsa hm hzx (hsY _ (by omega)) (fun i _ v _ _ => (hz3 v).trans (hs (Nat.zero_le _)))]
      simp only [mul_assoc]
    rw [← a2] at a3
    have a4 := congrArg (fun t => cl hℓ hD (cinv ℓ (Q.U z (s (0 + L)))) * t * cl hℓ hD (cinv ℓ (Q.U (s (0 + L)) Y))) a3
    have i1 := inv_cl hℓ hD (Q.U_one hℓ hzx)
    have i2 := cl_inv hℓ hD (Q.U_one hℓ (hsY (0 + L) (by omega)))
    simp only [mul_assoc, i2, mul_one] at a4
    rw [i1, ← mul_assoc, i1, one_mul] at a4
    exact a4.symm
  have hterm : ∀ p ∈ Finset.range L, Q.Kg s L p (s p) c = conv ℓ (conv ℓ (w p) (Q.Kg s L p (s p))) (W p) c := by
    intro p hp
    have hpL := Finset.mem_range.mp hp
    rw [← trace_rule hc c (cinv ℓ (w p)), ← conv_assoc hℓ, cinv_conv hℓ (w1 p hpL.le), conv_unit_left hℓ]
  rw [Finset.sum_congr rfl hterm]
  have hfin : cl hℓ hD (fun u => ∑ p ∈ Finset.range L, conv ℓ (conv ℓ (w p) (Q.Kg s L p (s p))) (W p) u) = cl hℓ hD (Q.U (s 0) (s L)) := by
    rw [cl_sum]
    have b1 : ∀ p ∈ Finset.range L, cl hℓ hD (conv ℓ (conv ℓ (w p) (Q.Kg s L p (s p))) (W p)) =
        cl hℓ hD (Q.U (s 0) (s L)) * (cl hℓ hD (Q.Vg s L p) * cl hℓ hD (W p)) := by
      intro p hp
      have hpL := Finset.mem_range.mp hp
      have hpx : s p ≤ s (0 + L) := hs (by omega)
      have b2 : cl hℓ hD (Q.U (s 0) (s p)) * cl hℓ hD (Q.U (s p) (s (0 + L))) = cl hℓ hD (Q.U (s 0) (s L)) := by
        rw [Nat.zero_add] at hpx ⊢
        exact cl_eq.mpr (Q.U_mul hℓ hD (hs (Nat.zero_le p)) hpx)
      have b3 := Q.claimK hℓ hD hs hsa hm (Y := Y) (z := s p) (p := p) hpx (hsY _ (by omega)) (fun i _ v _ hv => by
        rw [it_s hsa]; exact hs hv)
      rw [cl_conv, cl_conv]
      show cl hℓ hD (conv ℓ (Q.U (s 0) (s p)) (Q.th Y (s p))) * _ * _ = _
      rw [cl_conv, mul_assoc (cl hℓ hD (Q.U (s 0) (s p))), b3, ← mul_assoc, b2, mul_assoc]
    rw [Finset.sum_congr rfl b1, ← Finset.mul_sum, hone, mul_one]
  exact cl_eq.mp hfin c hcN

end Circle
end CutSys
/-- **The first-cut count, relative to a cut system** (Propositions 12 and 13 (a), Section 13 and Corollary 16 of the source). The number `N(W,m)` of the source is not in the statement. -/
theorem cut_count (lam : TypeFn) (hlam : IsMult lam) : ∃ α ω : TypeFn, IsMult α ∧ IsMult ω ∧
    ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
      ∀ l : List B, l.Nodup → (∀ i, i ∈ l) →
      ∀ (S : Type) [PartialOrder S] (a σ : S ≃o S) (Q : CutSys (reflLen cs) {u | reflLen cs u + reflLen cs (u⁻¹ * cs.wordProd l) = reflLen cs (cs.wordProd l)} a)
        (s : ℕ → S), Monotone s →
        (∀ p, a (s p) = s (p + orderOf (cs.wordProd l))) → (∀ p, σ (s p) = s (p + 2)) → (∀ r, a (σ r) = σ (a r)) → (∀ r, r ≤ σ r) →
        (∀ r r', r ≤ r' → Q.Z (a r) (a r') = Q.Z r r') → (∀ r r', r ≤ r' → Q.Z (σ r) (σ r') = tauF (cs.wordProd l) (Q.Z r r')) →
        (∀ u, reflLen cs u + reflLen cs (u⁻¹ * cs.wordProd l) = reflLen cs (cs.wordProd l) → Q.U (s 0) (a (s 0)) u = onW cs lam u) →
      ∀ m : ℕ, Fintype.card B ≤ m →
        ∑ p ∈ Finset.range (m * orderOf (cs.wordProd l) + 2), Q.Kg s (m * orderOf (cs.wordProd l) + 2) p (s p) (cs.wordProd l) =
            rpow (reflLen cs) (onW cs lam) (m + 2 / (orderOf (cs.wordProd l) : ℝ)) (cs.wordProd l) ∧
        ∑ p ∈ Finset.range (m * orderOf (cs.wordProd l) + 2), Q.Kg s (m * orderOf (cs.wordProd l) + 2) p (s p) (cs.wordProd l) =
            conv (reflLen cs) (onW cs α) (npow (reflLen cs) (onW cs ω) m) (cs.wordProd l) := by
  obtain ⟨α, ω, hα, hω, hform⟩ := count_form lam hlam
  refine ⟨α, ω, hα, hω, ?_⟩
  intro B W i1 i2 i3 i4 M cs hirr l hn hmem
  have hform' := hform B W M cs hirr l hn hmem
  clear hform
  set c := cs.wordProd l with hcdef
  set h := orderOf c with hh
  intro S i5 a σ Q s hs hsa hsσ haσ hσ hZa hZσ hLam m hm
  have haa : ∀ (j : ℕ) r, a (a^[j] r) = a^[j] (a r) := fun j r =>
    (Function.iterate_succ_apply' a j r).symm.trans (Function.iterate_succ_apply a j r)
  have hℓ := isLen cs
  have hc : Cls (reflLen cs) := lenCls cs
  have hD : Down (reflLen cs) (NCs cs c) := down cs c
  have hcN : c ∈ NCs cs c := one_NC cs c
  have hN : ∀ u ∈ NCs cs c, c * u * c⁻¹ ∈ NCs cs c := by
    intro u hu
    have hu' : reflLen cs u + reflLen cs (u⁻¹ * c) = reflLen cs c := hu
    show reflLen cs (c * u * c⁻¹) + reflLen cs ((c * u * c⁻¹)⁻¹ * c) = reflLen cs c
    rw [show (c * u * c⁻¹)⁻¹ * c = c * (u⁻¹ * c) * c⁻¹ by group, hc, hc, hu']
  have hlen : ∀ u ∈ NCs cs c, reflLen cs u ≤ m := by
    intro u hu
    have hu' : reflLen cs u + reflLen cs (u⁻¹ * c) = reflLen cs c := hu
    have h1 : reflLen cs c ≤ l.length := by
      have : reflLen cs c ≤ (l.map cs.simple).length := F9.Carter.reflLength_le_length cs (l.map cs.simple) (by
        intro t ht
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
        exact cs.isReflection_simple i) (rfl : (l.map cs.simple).prod = cs.wordProd l)
      rwa [List.length_map] at this
    have h2 : l.length ≤ Fintype.card B := hn.length_le_card
    omega
  let L := m * h + 2
  have hL : ∀ u ∈ NCs cs c, h * reflLen cs u < L := fun u hu => by
    have := Nat.mul_le_mul_left h (hlen u hu)
    show h * reflLen cs u < m * h + 2
    rw [Nat.mul_comm m h]; omega
  have hpa : ∀ (j : ℕ) r, a^[j] (σ r) = σ (a^[j] r) := by
    intro j r
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, haσ]
  let am : ℕ → (S ≃o S) := fun j => Nat.rec (OrderIso.refl S) (fun _ f => f.trans a) j
  have ham : ∀ j r, am j r = a^[j] r := by
    intro j r
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  let sh : S ≃o S := (am m).trans σ
  have hshr : ∀ r, sh r = σ (a^[m] r) := fun r => congrArg σ (ham m r)
  have hZam : ∀ (j : ℕ) r r', r ≤ r' → Q.Z (a^[j] r) (a^[j] r') = Q.Z r r' := by
    intro j r r' hr
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hZa _ _ ((a.monotone.iterate j) hr), ih]
  have hsit : ∀ j p, a^[j] (s p) = s (p + h * j) := fun j p => CutSys.it_s hsa j p
  have key := Q.circle hℓ hc hD hcN hN hs hsa sh (L := L) (fun p => by rw [hshr, hsit, hsσ]; congr 1; show _ = p + (m * h + 2); ring)
    (fun r => by rw [hshr, hshr, haσ, haa])
    (fun r => by rw [hshr]; exact (Q.it_le r (Nat.zero_le m)).trans (hσ _))
    (fun r r' hr => by rw [hshr, hshr, hZσ _ _ ((a.monotone.iterate m) hr), hZam m r r' hr]) hL
  -- the transfer element `X = U(s_0, σ s_0)`
  set X := Q.U (s 0) (σ (s 0)) with hX
  have hU1 : ∀ j : ℕ, cl hℓ hD (Q.U (s 0) (a^[j] (s 0))) = cl hℓ hD (npow (reflLen cs) (onW cs lam) j) := by
    intro j
    induction j with
    | zero => exact cl_eq.mpr (Q.U_self hℓ hD (s 0))
    | succ j ih =>
      have b1 : cl hℓ hD (Q.U (a^[j] (s 0)) (a^[j + 1] (s 0))) = cl hℓ hD (onW cs lam) := by
        have b2 : cl hℓ hD (Q.U (am j (s 0)) (am j (a (s 0)))) = cl hℓ hD (tauF 1 (Q.U (s 0) (a (s 0)))) :=
          cl_eq.mpr (Q.U_equiv hℓ hc hD (am j) (fun r => by rw [ham, ham, haa]) 1
            (fun u hu => by simpa using hu) (fun r r' hr => by
              rw [ham, ham, hZam j r r' hr]; funext u; simp [tauF]) (Q.le_shift (s 0)))
        rw [ham, ham, ← Function.iterate_succ_apply] at b2
        rw [b2]
        exact cl_eq.mpr fun u hu => by simpa [tauF] using hLam u hu
      have b3 : cl hℓ hD (Q.U (s 0) (a^[j] (s 0))) * cl hℓ hD (Q.U (a^[j] (s 0)) (a^[j + 1] (s 0))) = cl hℓ hD (Q.U (s 0) (a^[j + 1] (s 0))) :=
        cl_eq.mpr (Q.U_mul hℓ hD (Q.it_le (s 0) (Nat.zero_le j)) (Q.it_le (s 0) (Nat.le_succ j)))
      rw [← b3, ih, b1, npow_succ' hℓ, cl_conv]
  have hσit : ∀ j p, σ^[j] (s p) = s (p + 2 * j) := by
    intro j p
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hsσ]; congr 1
  have hcyc : ∀ j : ℕ, cl hℓ hD (cyc (reflLen cs) c X j) = cl hℓ hD (Q.U (s 0) (σ^[j] (s 0))) := by
    intro j
    induction j with
    | zero => exact (cl_eq.mpr (Q.U_self hℓ hD (s 0))).symm
    | succ j ih =>
      have b0 : s 0 ≤ σ^[j] (s 0) := by rw [hσit]; exact hs (Nat.zero_le _)
      have b1 : cl hℓ hD (tauF c (cyc (reflLen cs) c X j)) = cl hℓ hD (Q.U (σ (s 0)) (σ (σ^[j] (s 0)))) := by
        have b2 : cl hℓ hD (Q.U (σ (s 0)) (σ (σ^[j] (s 0)))) = cl hℓ hD (tauF c (Q.U (s 0) (σ^[j] (s 0)))) :=
          cl_eq.mpr (Q.U_equiv hℓ hc hD σ haσ c hN hZσ b0)
        rw [b2]
        exact cl_eq.mpr fun u hu => cl_eq.mp ih _ (hN u hu)
      show cl hℓ hD (conv _ X (tauF c (cyc _ c X j))) = _
      rw [cl_conv, b1, Function.iterate_succ_apply']
      exact cl_eq.mpr (Q.U_mul hℓ hD (hσ _) (σ.monotone b0))
  have hroot : IsCyclicRoot cs lam c X := by
    refine ⟨Q.U_one hℓ (hσ _), fun u hu => ?_⟩
    have e1 : σ^[h] (s 0) = a^[2] (s 0) := by rw [hσit, hsit]; congr 1; ring
    have e2 := (hcyc h).trans ((congrArg (fun r => cl hℓ hD (Q.U (s 0) r)) e1).trans (hU1 2))
    have e3 := cl_eq.mp e2 u hu
    rw [e3]
    show conv _ _ (conv _ _ unitFn) u = _
    rw [conv_unit_right hℓ]
  have hfin : Q.U (s 0) (s L) c = conv (reflLen cs) (npow (reflLen cs) (onW cs lam) m) X c := by
    have e1 : s L = σ (a^[m] (s 0)) := by rw [hsit, hsσ]; congr 1; show m * h + 2 = _; ring
    have e2 : cl hℓ hD (Q.U (a^[m] (s 0)) (σ (a^[m] (s 0)))) = cl hℓ hD X := by
      have b2 : cl hℓ hD (Q.U (am m (s 0)) (am m (σ (s 0)))) = cl hℓ hD (tauF 1 (Q.U (s 0) (σ (s 0)))) :=
        cl_eq.mpr (Q.U_equiv hℓ hc hD (am m) (fun r => by rw [ham, ham, haa]) 1
          (fun u hu => by simpa using hu) (fun r r' hr => by
            rw [ham, ham, hZam m r r' hr]; funext u; simp [tauF]) (hσ (s 0)))
      rw [ham, ham, hpa] at b2
      rw [b2]
      exact cl_eq.mpr fun u _ => by simp [tauF, hX]
    have e3 : cl hℓ hD (Q.U (s 0) (a^[m] (s 0))) * cl hℓ hD (Q.U (a^[m] (s 0)) (σ (a^[m] (s 0)))) = cl hℓ hD (Q.U (s 0) (σ (a^[m] (s 0)))) :=
      cl_eq.mpr (Q.U_mul hℓ hD (Q.it_le (s 0) (Nat.zero_le m)) (hσ _))
    rw [e1]
    refine (cl_eq (hℓ := hℓ) (hD := hD)).mp ?_ c hcN
    rw [← e3, e2, hU1 m, cl_conv]
  have hres := hform' X hroot m
  rw [← hfin, ← key] at hres
  exact hres

end JALL

/-! ## Part 4 -/
namespace JALL
open PRINTBR Polynomial

section RankOne
variable {G : Type} [Group G] {ℓ : G → ℕ}

/-- The pairs of rank one: `none` is the pair of empty sets, `some (j, e)` the pair of the places `j` and `j + e`, `e = 0` or `1`. -/
def L1 (c : G) (r r' : ℤ) (u : G) : Set (Option (ℤ × ℤ)) :=
  {p | (p = none ∧ u = 1) ∨ ∃ j e : ℤ, p = some (j, e) ∧ u = c ∧ (e = 0 ∨ e = 1) ∧ r ≤ j ∧ j + e < r'}

/-- The pair `(j, j+e)` is not cut at `q` if `j < q ≤ j + e`. -/
def cut1 (q : ℤ) : Option (ℤ × ℤ) → Prop
  | none => True
  | some (j, e) => ¬ (j < q ∧ q ≤ j + e)

def lo1 (q : ℤ) : Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | none => none
  | some (j, e) => if j < q then some (j, e) else none

def hi1 (q : ℤ) : Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | none => none
  | some (j, e) => if j < q then none else some (j, e)

/-- The cut system of rank one. The slices are the integers, `r[1] = r + 1`. -/
def rankOne (hℓ : IsLen ℓ) {c : G} (hc : ℓ c = 1) : CutSys ℓ ({1, c} : Set G) (OrderIso.addRight (1 : ℤ)) where
  Pr := Option (ℤ × ℤ)
  Lin := L1 c
  cut := cut1
  lo := lo1
  hi := hi1
  le_shift r := by show r ≤ r + 1; omega
  low q q' := ⟨min q q', min_le_left _ _, min_le_right _ _⟩
  fin r r' u := by
    refine ((Set.finite_singleton none).union (((Set.finite_Ico r r').prod (Set.finite_Icc (0 : ℤ) 1)).image some)).subset ?_
    rintro p (⟨rfl, -⟩ | ⟨j, e, rfl, -, he, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(j, e), ⟨⟨h1, by dsimp only; omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, rfl⟩
  one r r' _ := by
    have hc1 : (1 : G) ≠ c := by rintro rfl; rw [hℓ.one] at hc; omega
    have : L1 c r r' 1 = {none} := by
      ext p
      simp only [L1, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h, -⟩ | ⟨j, e, -, h, -⟩)
        · exact h
        · exact absurd h hc1
      · rintro rfl; exact Or.inl ⟨rfl, trivial⟩
    rw [this, Set.ncard_singleton]
  elt := by
    rintro r r' u v p (⟨rfl, rfl⟩ | ⟨j, e, rfl, rfl, -⟩) (⟨h, h'⟩ | ⟨j', e', h, h', -⟩)
    · exact h'.symm
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact h'.symm
  split := by
    intro r q r' u hu hrq hqr'
    have hc1 : (1 : G) ≠ c := by rintro rfl; rw [hℓ.one] at hc; omega
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨h0 | ⟨j, e, rfl, rfl, he, h1, h2⟩, hcut⟩
      · obtain ⟨rfl, rfl⟩ := h0
        exact ⟨1, by simp [hℓ.one], Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩⟩
      · have hcut' : ¬ (j < q ∧ q ≤ j + e) := hcut
        by_cases hj : j < q
        · refine ⟨u, by simp [hℓ.one], Or.inr ⟨j, e, by simp [lo1, hj], rfl, he, h1, by omega⟩, Or.inl ⟨by simp [hi1, hj], by simp⟩⟩
        · refine ⟨1, by simp [hℓ.one], Or.inl ⟨by simp [lo1, hj], rfl⟩, Or.inr ⟨j, e, by simp [hi1, hj], by simp, he, by omega, h2⟩⟩
    · rintro p ⟨hp, -⟩ p' ⟨hp', -⟩ h
      rcases p with _ | ⟨j, e⟩ <;> rcases p' with _ | ⟨j', e'⟩
      · rfl
      · simp only [lo1, hi1, Prod.mk.injEq] at h
        by_cases hj : j' < q <;> simp [hj] at h
      · simp only [lo1, hi1, Prod.mk.injEq] at h
        by_cases hj : j < q <;> simp [hj] at h
      · simp only [lo1, hi1, Prod.mk.injEq] at h
        by_cases hj : j < q <;> by_cases hj' : j' < q <;> simp [hj, hj'] at h <;> simp [h]
    · rintro ⟨x, y⟩ ⟨v, hv, h1, h2⟩
      dsimp only at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨j, e, rfl, rfl, he, h3, h4⟩ <;> rcases h2 with ⟨rfl, h5⟩ | ⟨j', e', rfl, h5, he', h6, h7⟩
      · exact ⟨none, ⟨Or.inl ⟨rfl, by simpa using h5⟩, True.intro⟩, rfl⟩
      · refine ⟨some (j', e'), ⟨Or.inr ⟨j', e', rfl, by simpa using h5, he', by omega, h7⟩, ?_⟩, ?_⟩
        · show ¬ (j' < q ∧ q ≤ j' + e'); omega
        · have : ¬ j' < q := by omega
          simp [lo1, hi1, this]
      · refine ⟨some (j, e), ⟨Or.inr ⟨j, e, rfl, (inv_mul_eq_one.mp h5).symm, he, h3, by omega⟩, ?_⟩, ?_⟩
        · show ¬ (j < q ∧ q ≤ j + e); omega
        · have : j < q := by omega
          simp [lo1, hi1, this]
      · exfalso
        rw [h5, hc] at hv
        rcases hu with rfl | hu
        · rw [hℓ.one] at hv; omega
        · rw [Set.mem_singleton_iff.mp hu, hc] at hv; omega
  cut_lo := by
    rintro r t q r' u p - hrt htq hqr hp hcut
    rcases p with _ | ⟨j, e⟩
    · rfl
    · have hcut' : ¬ (j < q ∧ q ≤ j + e) := hcut
      by_cases hj : j < q
      · simp [lo1, hj]
      · simp only [lo1, hj, if_false, cut1, iff_true]; omega
  cut_hi := by
    rintro r t q r' u p - hrq hqt htr hp hcut
    rcases p with _ | ⟨j, e⟩
    · rfl
    · have hcut' : ¬ (j < q ∧ q ≤ j + e) := hcut
      by_cases hj : j < q
      · simp only [hi1, hj, if_true, cut1, iff_true]; omega
      · simp [hi1, hj]
  range := by
    rintro r r' u p - hp k t h1 h2
    rcases hp with ⟨rfl, rfl⟩ | ⟨j, e, rfl, rfl, he, h3, h4⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Nat.zero_le _
      · exact absurd trivial (h2 0 hk).2.2
    · rw [hc]
      by_contra hk
      have a0 := (h2 0 (by omega)).2.2
      have a1 := (h2 1 (by omega)).2.2
      have b := h1 0 (by omega)
      have a0' : ¬ ¬ (j < t 0 ∧ t 0 ≤ j + e) := a0
      have a1' : ¬ ¬ (j < t 1 ∧ t 1 ≤ j + e) := a1
      have b' : t 0 + 1 ≤ t 1 := b
      omega

/-- `Z(r, r[k])(c) = 2k - 1` for `k ≥ 1` and `l(c) = 1`: -/
theorem rankOne_Z (hℓ : IsLen ℓ) {c : G} (hc : ℓ c = 1) (r : ℤ) (k : ℕ) (hk : 0 < k) : (rankOne hℓ hc).Z r (r + k) c = 2 * k - 1 := by
  have hc1 : c ≠ 1 := by rintro rfl; rw [hℓ.one] at hc; omega
  have e : L1 c r (r + k) c = ↑(((Finset.Ico r (r + k)).image fun j => some (j, (0 : ℤ))) ∪ ((Finset.Ico r (r + k - 1)).image fun j => some (j, (1 : ℤ)))) := by
    ext p
    simp only [L1, Set.mem_setOf_eq, hc1, and_false, false_or, true_and, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.coe_Ico, Set.mem_Ico]
    constructor
    · rintro ⟨j, e, rfl, rfl | rfl, h1, h2⟩
      · exact Or.inl ⟨j, ⟨h1, by omega⟩, rfl⟩
      · exact Or.inr ⟨j, ⟨h1, by omega⟩, rfl⟩
    · rintro (⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨j, 0, rfl, Or.inl rfl, h1, by omega⟩
      · exact ⟨j, 1, rfl, Or.inr rfl, h1, by omega⟩
  have hz : (rankOne hℓ hc).Z r (r + k) c = ((L1 c r (r + k) c).ncard : ℝ) := rfl
  rw [hz, e, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective, Int.card_Ico, Int.card_Ico]
  · have h1 : (r + k - r).toNat = k := by omega
    have h2 : (r + k - 1 - r).toNat = k - 1 := by omega
    rw [h1, h2]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk.ne')]
    ring
  · intro i j h; simpa using h
  · intro i j h; simpa using h
  · rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.mp h2
    simp at h

theorem rankOne_U [Fintype G] [DecidableEq G] (hℓ : IsLen ℓ) {c : G} (hc : ℓ c = 1) (hD : Down ℓ ({1, c} : Set G)) (r : ℤ) :
    (rankOne hℓ hc).U r (r + 1) c = 2 := by
  have hc1 : c ≠ 1 := by rintro rfl; rw [hℓ.one] at hc; omega
  have hcm : c ∈ ({1, c} : Set G) := Or.inr rfl
  have h := (rankOne hℓ hc).U_spec hℓ hD (q := r - 1) (r := r) (r' := r + 1) (by omega) hcm (by
    rw [hc]; show r - 1 + 1 ≤ r; omega)
  have z1 := rankOne_Z hℓ hc (r - 1) 1 (by norm_num)
  have z2 := rankOne_Z hℓ hc (r - 1) 2 (by norm_num)
  rw [show r - 1 + ((1 : ℕ) : ℤ) = r by push_cast; ring] at z1
  rw [show r - 1 + ((2 : ℕ) : ℤ) = r + 1 by push_cast; ring] at z2
  rw [z2] at h
  have hsum : conv ℓ ((rankOne hℓ hc).Z (r - 1) r) ((rankOne hℓ hc).U r (r + 1)) c = (rankOne hℓ hc).U r (r + 1) c + (rankOne hℓ hc).Z (r - 1) r c := by
    unfold conv
    rw [← Finset.sum_subset (Finset.subset_univ {1, c}), Finset.sum_pair (Ne.symm hc1)]
    · rw [if_pos (by simp [hℓ.one]), if_pos (by simp [hℓ.one]), (rankOne hℓ hc).Z_one (by omega), inv_one, one_mul, one_mul, inv_mul_cancel,
        (rankOne hℓ hc).U_one hℓ (by omega), mul_one]
    · intro v _ hv
      rw [if_neg]
      intro h'
      have := (hD c hcm v h').1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv this
  rw [hsum, z1] at h
  norm_num at h
  linarith

end RankOne
end JALL

/-! ## Part 5 -/
namespace JALL
open PRINTBR Polynomial

def sl (p : ℕ) : ℤ := (((p + 1) / 2 : ℕ) : ℤ)

theorem L1_shift {G : Type} [Group G] (c : G) (r r' : ℤ) (u : G) : (L1 c (r + 1) (r' + 1) u).ncard = (L1 c r r' u).ncard := by
  let f : Option (ℤ × ℤ) → Option (ℤ × ℤ) := Option.map fun q => (q.1 + 1, q.2)
  have hf : Function.Injective f := Option.map_injective fun x y h => by
    simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  have : L1 c (r + 1) (r' + 1) u = f '' L1 c r r' u := by
    ext p
    constructor
    · rintro (⟨rfl, h⟩ | ⟨j, e, rfl, h, he, h1, h2⟩)
      · exact ⟨none, Or.inl ⟨rfl, h⟩, rfl⟩
      · exact ⟨some (j - 1, e), Or.inr ⟨j - 1, e, rfl, h, he, by omega, by omega⟩, by simp [f]⟩
    · rintro ⟨p, ⟨rfl, h⟩ | ⟨j, e, rfl, h, he, h1, h2⟩, rfl⟩
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨j + 1, e, rfl, h, he, by omega, by omega⟩
  rw [this, Set.ncard_image_of_injective _ hf]

/-- **Non-vacuity of `cut_count`.** At every Coxeter system of rank one there are `lam` and a cut system with all the hypotheses of `cut_count`. -/
theorem cut_count_nonvacuous {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (hirr : F16.IsIrreducible M) (i : B) (hB : ∀ j, j = i) :
    ∃ (lam : TypeFn) (a σ : ℤ ≃o ℤ) (Q : CutSys (reflLen cs) {u | reflLen cs u + reflLen cs (u⁻¹ * cs.wordProd [i]) = reflLen cs (cs.wordProd [i])} a)
      (s : ℕ → ℤ), IsMult lam ∧ Monotone s ∧ (∀ p, a (s p) = s (p + orderOf (cs.wordProd [i]))) ∧ (∀ p, σ (s p) = s (p + 2)) ∧
      (∀ r, a (σ r) = σ (a r)) ∧ (∀ r, r ≤ σ r) ∧ (∀ r r', r ≤ r' → Q.Z (a r) (a r') = Q.Z r r') ∧
      (∀ r r', r ≤ r' → Q.Z (σ r) (σ r') = tauF (cs.wordProd [i]) (Q.Z r r')) ∧
      (∀ u, reflLen cs u + reflLen cs (u⁻¹ * cs.wordProd [i]) = reflLen cs (cs.wordProd [i]) → Q.U (s 0) (a (s 0)) u = onW cs lam u) := by
  have hne : cs.simple i ≠ 1 := by
    intro h
    have h1 := cs.length_simple i
    rw [h, cs.length_one] at h1
    omega
  have hw : cs.wordProd [i] = cs.simple i := by simp [CoxeterSystem.wordProd]
  have hord : orderOf (cs.wordProd [i]) = 2 := by
    rw [hw]
    exact orderOf_eq_prime (by rw [pow_two, cs.simple_mul_simple_self]) hne
  have hlen : reflLen cs (cs.wordProd [i]) = 1 := by
    have h1 : reflLen cs (cs.wordProd [i]) ≤ [cs.simple i].length :=
      F9.Carter.reflLength_le_length cs [cs.simple i] (List.forall_mem_singleton.mpr (cs.isReflection_simple i)) (by simp [hw])
    have h2 : reflLen cs (cs.wordProd [i]) ≠ 0 := fun h0 => hne (by rw [← hw]; exact (isLen cs).eq_one _ h0)
    simp only [List.length_singleton] at h1
    omega
  obtain ⟨lam, hlam, hval⟩ := exists_mult (fun _ _ => 2) (fun _ _ _ _ => rfl)
  have hNC : {u | reflLen cs u + reflLen cs (u⁻¹ * cs.wordProd [i]) = reflLen cs (cs.wordProd [i])} = ({1, cs.wordProd [i]} : Set W) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [hlen] at h
      rcases Nat.eq_zero_or_pos (reflLen cs u) with h0 | h0
      · exact Or.inl ((isLen cs).eq_one u h0)
      · exact Or.inr (inv_mul_eq_one.mp ((isLen cs).eq_one _ (by omega)))
    · rintro (rfl | rfl)
      · simp [(isLen cs).one]
      · simp [(isLen cs).one]
  have hD := down cs (cs.wordProd [i])
  have hD' : Down (reflLen cs) ({1, cs.wordProd [i]} : Set W) := by rw [← hNC]; exact hD
  rw [hNC]
  have hsh : ∀ p, sl p + 1 = sl (p + 2) := by intro p; unfold sl; omega
  have hZ : ∀ r r', (rankOne (isLen cs) hlen).Z (r + 1) (r' + 1) = (rankOne (isLen cs) hlen).Z r r' := fun r r' => funext fun u => by
    show ((L1 _ (r + 1) (r' + 1) u).ncard : ℝ) = ((L1 _ r r' u).ncard : ℝ)
    rw [L1_shift]
  refine ⟨lam, OrderIso.addRight (1 : ℤ), OrderIso.addRight (1 : ℤ), rankOne (isLen cs) hlen, sl, hlam, ?_, ?_, ?_, fun r => rfl, ?_, fun r r' _ => hZ r r', ?_, ?_⟩
  · intro p q h; unfold sl; omega
  · intro p; rw [hord]; exact hsh p
  · exact hsh
  · intro r; show r ≤ r + 1; omega
  · intro r r' _
    show (rankOne (isLen cs) hlen).Z (r + 1) (r' + 1) = _
    rw [hZ]
    funext u
    show ((L1 _ r r' u).ncard : ℝ) = ((L1 _ r r' (cs.wordProd [i] * u * (cs.wordProd [i])⁻¹)).ncard : ℝ)
    have e1 : cs.wordProd [i] * u * (cs.wordProd [i])⁻¹ = 1 ↔ u = 1 := by
      generalize cs.wordProd [i] = c
      constructor
      · intro h; exact mul_left_cancel ((mul_inv_eq_one.mp h).trans (mul_one c).symm)
      · rintro rfl; group
    have e2 : cs.wordProd [i] * u * (cs.wordProd [i])⁻¹ = cs.wordProd [i] ↔ u = cs.wordProd [i] := by
      generalize cs.wordProd [i] = c
      constructor
      · intro h; exact mul_left_cancel (mul_inv_eq_iff_eq_mul.mp h)
      · rintro rfl; group
    have : L1 (cs.wordProd [i]) r r' (cs.wordProd [i] * u * (cs.wordProd [i])⁻¹) = L1 (cs.wordProd [i]) r r' u := by
      ext p; simp only [L1, Set.mem_setOf_eq, e1, e2]
    rw [this]
  · intro u hu
    have hu' : u ∈ ({1, cs.wordProd [i]} : Set W) := by rw [← hNC]; exact hu
    rcases hu' with rfl | hu'
    · rw [onW_one hlam cs]
      exact (rankOne (isLen cs) hlen).U_one (isLen cs) (by show sl 0 ≤ sl 0 + 1; omega)
    · rw [Set.mem_singleton_iff.mp hu', onW_cox hlam cs (List.nodup_singleton i) (fun j => by simp [hB j]), hval B M hirr]
      exact rankOne_U (isLen cs) hlen hD' (sl 0)

end JALL
