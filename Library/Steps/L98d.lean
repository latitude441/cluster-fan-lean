/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.L98c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L98Fr
open Finset L93Core L98N

variable {B : Type} [Fintype B] [DecidableEq B] {Φ : Datum B}

/-- **The coordinates of a full frame.** -/
theorem complete (S : Sim Φ) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → B → ℤ) (hn : ∀ i, ip Φ (f i) (f i) = 4)
    (ho : ∀ i j, i ≠ j → ip Φ (f i) (f j) = 0) (hc : Fintype.card ι = Fintype.card B) (x : B → ℤ) :
    (4 : ℤ) • x = ∑ j, ip Φ (f j) x • f j := by
  set r := (4 : ℤ) • x - ∑ j, ip Φ (f j) x • f j with hr
  have h1 : ∀ k, ip Φ (f k) r = 0 := by
    intro k
    rw [hr, map_sub, map_smul, map_sum, Finset.sum_eq_single k (fun j _ hj => by rw [map_smul, ho k j hj.symm, smul_zero])
      (fun h => absurd (Finset.mem_univ k) h), map_smul, hn]
    simp only [smul_eq_mul]; ring
  suffices r = 0 from sub_eq_zero.mp this
  by_contra hne
  have hrr : ip Φ r r ≠ 0 := fun h => hne (S.pd r h)
  have hli : LinearIndependent ℤ (fun o : Option ι => o.elim r f) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_option] at hg
    simp only [Option.elim] at hg
    have h2 : g none = 0 := by
      have h3 := congrArg (ip Φ r) hg
      rw [map_add, map_smul, map_sum, Finset.sum_eq_zero (fun j _ => by rw [map_smul, ip_comm S, h1, smul_zero]), map_zero, add_zero, smul_eq_mul] at h3
      exact (mul_eq_zero.mp h3).resolve_right hrr
    rintro (_ | k)
    · exact h2
    · have h3 := congrArg (ip Φ (f k)) hg
      rw [map_add, map_smul, h1, smul_zero, zero_add, map_sum, Finset.sum_eq_single k (fun j _ hj => by rw [map_smul, ho k j hj.symm, smul_zero])
        (fun h => absurd (Finset.mem_univ k) h), map_zero, map_smul, hn, smul_eq_mul] at h3
      omega
  have h4 := hli.fintype_card_le_finrank
  rw [Fintype.card_option, Module.finrank_fintype_fun_eq_card] at h4
  omega

/-- **A transversal** of an involution without fixed points. -/
theorem transversal {α : Type} [DecidableEq α] (F : Finset α) (inv : α → α) (h1 : ∀ a ∈ F, inv a ∈ F) (h2 : ∀ a ∈ F, inv (inv a) = a)
    (h3 : ∀ a ∈ F, inv a ≠ a) : ∃ T ⊆ F, 2 * T.card = F.card ∧ ∀ a ∈ T, inv a ∉ T := by
  let e := F.equivFin
  let k : α → ℕ := fun a => if h : a ∈ F then (e ⟨a, h⟩ : ℕ) else 0
  have hk : ∀ a ∈ F, ∀ b ∈ F, k a = k b → a = b := by
    intro a ha b hb h
    simp only [k, ha, hb, dite_true] at h
    have := e.injective (Fin.ext h)
    simpa using this
  refine ⟨F.filter fun a => k a < k (inv a), Finset.filter_subset _ _, ?_, ?_⟩
  · have h4 : (F.filter fun a => ¬ k a < k (inv a)).card = (F.filter fun a => k a < k (inv a)).card := by
      refine Finset.card_nbij' inv inv ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g1, g2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h1 a g1, ?_⟩)
        rw [h2 a g1]
        exact lt_of_le_of_ne (not_lt.mp g2) (fun h => h3 a g1 (hk _ (h1 a g1) _ g1 h))
      · intro a ha
        obtain ⟨g1, g2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h1 a g1, ?_⟩)
        rw [h2 a g1]; omega
      · intro a ha; exact h2 a (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      · intro a ha; exact h2 a (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have h5 := Finset.card_filter_add_card_filter_not (s := F) (fun a => k a < k (inv a))
    omega
  · intro a ha hb
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, g4⟩ := Finset.mem_filter.mp hb
    rw [h2 a g1] at g4; omega

/-- **Short signed sums.** At a regular point no signed sum of one or two coordinates is zero. -/
theorem short_sum {p m : ℕ} {z : Fin m → ZMod p} (hz : L98.RegB z) (a : Fin m → ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1)
    (h2 : (univ.filter fun i => a i ≠ 0).card ≤ 2) (h0 : ∑ i, (a i : ZMod p) * z i = 0) : ∀ i, a i = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hcon
  obtain ⟨z1, z2, z3⟩ := hz
  have hmem : ∀ j, j ∈ univ.filter (fun i => a i ≠ 0) ↔ a j ≠ 0 := by simp
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => a i ≠ 0),
    Finset.sum_eq_zero (s := univ.filter fun i => ¬ a i ≠ 0) (fun j hj => by
      have : a j = 0 := by simpa using hj
      rw [this]; simp), add_zero] at h0
  have h3 : 0 < (univ.filter fun i => a i ≠ 0).card := Finset.card_pos.mpr ⟨i, (hmem i).mpr hi⟩
  rcases (show (univ.filter fun i => a i ≠ 0).card = 1 ∨ (univ.filter fun i => a i ≠ 0).card = 2 by omega) with h | h
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    have hj' := (hmem j).mp (by rw [hj]; simp)
    rw [hj, Finset.sum_singleton] at h0
    rcases (ha j).resolve_left hj' with e | e <;> rw [e] at h0
    · exact z1 j (by simpa using h0)
    · exact z1 j (by simpa using h0)
  · obtain ⟨j, k, hjk, hj⟩ := Finset.card_eq_two.mp h
    have hj' := (hmem j).mp (by rw [hj]; simp)
    have hk' := (hmem k).mp (by rw [hj]; simp)
    rw [hj, Finset.sum_pair hjk] at h0
    rcases (ha j).resolve_left hj' with e | e <;> rcases (ha k).resolve_left hk' with e' | e' <;> rw [e, e'] at h0 <;> push_cast at h0
    · exact z3 j k (by linear_combination h0)
    · exact hjk (z2 (by linear_combination h0))
    · exact hjk (z2 (by linear_combination -h0))
    · exact z3 j k (by linear_combination -h0)

end L98Fr

namespace L98Ch
open Finset L93Core L98N L98N.Perp L98Fr

variable {B : Type} [Fintype B] [DecidableEq B] {Φ : Datum B}

/-- Four roots with the products of a chain. -/
structure Chain (Φ : Datum B) (b1 b2 b3 b4 : B → ℤ) : Prop where
  S : Sim Φ
  m1 : b1 ∈ Φ.R
  m2 : b2 ∈ Φ.R
  m3 : b3 ∈ Φ.R
  m4 : b4 ∈ Φ.R
  p12 : ip Φ b1 b2 = -1
  p23 : ip Φ b2 b3 = -1
  p34 : ip Φ b3 b4 = -1
  p13 : ip Φ b1 b3 = 0
  p14 : ip Φ b1 b4 = 0
  p24 : ip Φ b2 b4 = 0

/-- The pairs, for two orthogonal roots. -/
theorem pair {β δ : B → ℤ} (S : Sim Φ) (hβ : β ∈ Φ.R) (hδ : δ ∈ Φ.R) (h0 : ip Φ β δ = 0) {γ : B → ℤ} (hγ : γ ∈ F2 Φ (β + δ)) : β + δ - γ ∈ F2 Φ (β + δ) := by
  have h0' : ip Φ δ β = 0 := by rw [ip_comm S, h0]
  obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
  have hvv : ip Φ (β + δ) (β + δ) = 4 := by
    simp only [map_add, LinearMap.add_apply, ip_self S hβ, ip_self S hδ, h0, h0']; norm_num
  refine Finset.mem_filter.mpr ⟨?_, by rw [map_sub, hvv, g2]; norm_num⟩
  by_cases e5 : γ = β
  · rw [e5, show β + δ - β = δ by abel]; exact hδ
  by_cases e6 : γ = δ
  · rw [e6, show β + δ - δ = β by abel]; exact hβ
  have k1 := ip_le S hβ g1 e5
  have k2 := ip_le S hδ g1 e6
  rw [map_add, LinearMap.add_apply] at g2
  have k3 : ip Φ β γ = 1 := by omega
  have k4 : ip Φ δ γ = 1 := by omega
  have m1 := rf_mem Φ g1 hβ
  rw [rf_eq S g1, ip_comm S γ β, k3, one_smul] at m1
  have m2 := rf_mem Φ hδ m1
  rw [rf_eq S hδ, map_sub, h0', k4, zero_sub, neg_one_smul, sub_neg_eq_add] at m2
  rwa [show β + δ - γ = β - γ + δ by abel]

/-- Two roots of `F` that are not equal and not a pair have product 1. -/
theorem prod_one {β δ : B → ℤ} (S : Sim Φ) (hβ : β ∈ Φ.R) (hδ : δ ∈ Φ.R) (h0 : ip Φ β δ = 0) {γ γ' : B → ℤ} (hγ : γ ∈ F2 Φ (β + δ))
    (hγ' : γ' ∈ F2 Φ (β + δ)) (h1 : γ' ≠ γ) (h2 : γ' ≠ β + δ - γ) : ip Φ γ γ' = 1 := by
  obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
  obtain ⟨g3, g4⟩ := Finset.mem_filter.mp hγ'
  obtain ⟨g5, _⟩ := Finset.mem_filter.mp (pair S hβ hδ h0 hγ)
  have k1 := ip_le S g1 g3 h1
  have k2 := ip_le S g5 g3 h2
  rw [map_sub, LinearMap.sub_apply, g4] at k2
  omega

/-- **The frame bound.** `F` has at most `2 (n - 1)` roots: one vector `2 γ - v` for each pair, and `v`, are orthogonal and not zero. -/
theorem F2_bound {β δ : B → ℤ} (S : Sim Φ) (hβ : β ∈ Φ.R) (hδ : δ ∈ Φ.R) (h0 : ip Φ β δ = 0) : (F2 Φ (β + δ)).card + 2 ≤ 2 * Fintype.card B := by
  have h0' : ip Φ δ β = 0 := by rw [ip_comm S, h0]
  have hvv : ip Φ (β + δ) (β + δ) = 4 := by
    simp only [map_add, LinearMap.add_apply, ip_self S hβ, ip_self S hδ, h0, h0']; norm_num
  obtain ⟨T, hT, hTc, hTn⟩ := transversal (F2 Φ (β + δ)) (fun x => β + δ - x) (fun a ha => pair S hβ hδ h0 ha) (fun a _ => by abel)
    (fun a ha e => by
      obtain ⟨a3, a4⟩ := Finset.mem_filter.mp ha
      have e' : β + δ - a = a := e
      have := congrArg (ip Φ a) e'
      rw [map_sub, ip_comm S a (β + δ), a4, ip_self S a3] at this; omega)
  let f : Option T → B → ℤ := fun o => o.elim (β + δ) fun a => (2 : ℤ) • (a : B → ℤ) - (β + δ)
  have hv : ∀ a : T, ip Φ (β + δ) a = 2 := fun a => (Finset.mem_filter.mp (hT a.2)).2
  have hv' : ∀ a : T, ip Φ a (β + δ) = 2 := fun a => by rw [ip_comm S, hv]
  have ho : ∀ i j, i ≠ j → ip Φ (f i) (f j) = 0 := by
    rintro (_ | a) (_ | b) hne
    · exact absurd rfl hne
    · simp only [f, Option.elim]; rw [map_sub, map_smul, hv, hvv]; norm_num
    · simp only [f, Option.elim]; rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hv', hvv]; norm_num
    · have h1 : ip Φ (a : B → ℤ) b = 1 := prod_one S hβ hδ h0 (hT a.2) (hT b.2) (fun e => hne (by rw [Subtype.ext e]))
        (fun e => hTn a a.2 (by rw [← e]; exact b.2))
      simp only [f, Option.elim]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h1, hv, hv', hvv]; norm_num
  have hn : ∀ i, ip Φ (f i) (f i) ≠ 0 := by
    rintro (_ | a)
    · simp only [f, Option.elim]; rw [hvv]; norm_num
    · simp only [f, Option.elim]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ip_self S (Finset.mem_filter.mp (hT a.2)).1, hv, hv', hvv]
      norm_num
  have hli : LinearIndependent ℤ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h3 := congrArg (ip Φ (f k)) hc
    rw [map_sum, Finset.sum_eq_single k (fun j _ hj => by rw [map_smul, ho k j hj.symm, smul_zero])
      (fun h => absurd (Finset.mem_univ k) h), map_zero, map_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_right (hn k)
  have h4 := hli.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at h4
  omega

/-- The frame of a chain: `m` roots of `F`, one of each pair, without the pairs of `b2` and of `-b3`. -/
structure Fr (Φ : Datum B) (b1 b2 b3 b4 : B → ℤ) (m : ℕ) (g : Fin m → B → ℤ) : Prop extends Chain Φ b1 b2 b3 b4 where
  gm : ∀ i, g i ∈ Φ.R
  g2 : ∀ i, ip Φ b2 (g i) = 1
  g3 : ∀ i, ip Φ b3 (g i) = -1
  g4 : ∀ i, ip Φ b4 (g i) = 1
  gg : ∀ i j, i ≠ j → ip Φ (g i) (g j) = 1
  card : m + 3 = Fintype.card B

variable {b1 b2 b3 b4 : B → ℤ}

/-- **The frame exists** when `F` has `2 (n - 1)` roots. -/
theorem Chain.frame (H : Chain Φ b1 b2 b3 b4) (hF : (F2 Φ (b2 + b4)).card + 2 = 2 * Fintype.card B) : ∃ m g, Fr Φ b1 b2 b3 b4 m g := by
  obtain ⟨S, m1, m2, m3, m4, p12, p23, p34, p13, p14, p24⟩ := H
  have p42 : ip Φ b4 b2 = 0 := by rw [ip_comm S, p24]
  have p43 : ip Φ b4 b3 = -1 := by rw [ip_comm S, p34]
  have p32 : ip Φ b3 b2 = -1 := by rw [ip_comm S, p23]
  have s2 := ip_self S m2
  have s3 := ip_self S m3
  have s4 := ip_self S m4
  have k2 : b2 ∈ F2 Φ (b2 + b4) := Finset.mem_filter.mpr ⟨m2, by rw [map_add, LinearMap.add_apply, s2, p42]; norm_num⟩
  have k3 : -b3 ∈ F2 Φ (b2 + b4) := Finset.mem_filter.mpr ⟨neg_mem Φ m3, by rw [map_neg, map_add, LinearMap.add_apply, p23, p43]; norm_num⟩
  have k4 : b2 + b4 - b2 ∈ F2 Φ (b2 + b4) := pair S m2 m4 p24 k2
  have k5 : b2 + b4 - -b3 ∈ F2 Φ (b2 + b4) := pair S m2 m4 p24 k3
  have hinj : ∀ x y : B → ℤ, ip Φ b2 x ≠ ip Φ b2 y → x ≠ y := fun x y h e => h (by rw [e])
  have v2 : ip Φ b2 (b2 + b4 - b2) = 0 := by rw [map_sub, map_add, s2, p24]; norm_num
  have v3 : ip Φ b2 (-b3) = 1 := by rw [map_neg, p23]; norm_num
  have v5 : ip Φ b2 (b2 + b4 - -b3) = 1 := by rw [map_sub, map_add, s2, p24, v3]; norm_num
  have n35 : -b3 ≠ b2 + b4 - -b3 := by
    intro e
    have := congrArg (ip Φ b3) e
    rw [map_sub, map_neg, map_add, s3, p32, p34] at this; omega
  set Q : Finset (B → ℤ) := {b2, b2 + b4 - b2, -b3, b2 + b4 - -b3} with hQ
  have hQc : Q.card = 4 := by
    rw [hQ, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n35]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hinj _ _ (by rw [v2, v3]; norm_num), hinj _ _ (by rw [v2, v5]; norm_num)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hinj _ _ (by rw [v2, s2]; norm_num), hinj _ _ (by rw [v3, s2]; norm_num), hinj _ _ (by rw [v5, s2]; norm_num)⟩
  have hQs : Q ⊆ F2 Φ (b2 + b4) := by
    intro x hx
    simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [k2, k4, k3, k5]
  have hQi : ∀ x, b2 + b4 - x ∈ Q → x ∈ Q := by
    intro x hx
    simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | h | h | h
    · right; left; exact sub_right_injective (show b2 + b4 - x = b2 + b4 - (b2 + b4 - b2) by rw [h]; abel)
    · left; exact sub_right_injective h
    · right; right; right; rw [← h]; abel
    · right; right; left; exact sub_right_injective h
  obtain ⟨T, hT, hTc, hTn⟩ := transversal (F2 Φ (b2 + b4) \ Q) (fun x => b2 + b4 - x)
    (fun a ha => by
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨pair S m2 m4 p24 a1, fun h => a2 (hQi a h)⟩)
    (fun a _ => by abel)
    (fun a ha e => by
      obtain ⟨a1, _⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨a3, a4⟩ := Finset.mem_filter.mp a1
      have e' : b2 + b4 - a = a := e
      have := congrArg (ip Φ a) e'
      rw [map_sub, ip_comm S a (b2 + b4), a4, ip_self S a3] at this; omega)
  rw [Finset.card_sdiff_of_subset hQs, hQc] at hTc
  have h4 : 4 ≤ (F2 Φ (b2 + b4)).card := by rw [← hQc]; exact Finset.card_le_card hQs
  let ε := T.equivFin
  have hg : ∀ i, ((ε.symm i : T) : B → ℤ) ∈ F2 Φ (b2 + b4) ∧ ((ε.symm i : T) : B → ℤ) ∉ Q := fun i => Finset.mem_sdiff.mp (hT (ε.symm i).2)
  have hq : ∀ x, x ∉ Q → x ≠ b2 ∧ x ≠ b2 + b4 - b2 ∧ x ≠ -b3 ∧ x ≠ b2 + b4 - -b3 := by
    intro x hx
    simpa only [hQ, Finset.mem_insert, Finset.mem_singleton, not_or] using hx
  refine ⟨T.card, fun i => (ε.symm i : T), ⟨⟨S, m1, m2, m3, m4, p12, p23, p34, p13, p14, p24⟩, fun i => (Finset.mem_filter.mp (hg i).1).1, ?_, ?_, ?_, ?_, by omega⟩⟩
  · intro i
    obtain ⟨q1, q2, _, _⟩ := hq _ (hg i).2
    exact prod_one S m2 m4 p24 k2 (hg i).1 q1 q2
  · intro i
    obtain ⟨_, _, q3, q4⟩ := hq _ (hg i).2
    have := prod_one S m2 m4 p24 k3 (hg i).1 q3 q4
    rw [map_neg, LinearMap.neg_apply] at this; omega
  · intro i
    obtain ⟨q1, q2, _, _⟩ := hq _ (hg i).2
    have h5 := prod_one S m2 m4 p24 k2 (hg i).1 q1 q2
    have h6 := (Finset.mem_filter.mp (hg i).1).2
    rw [map_add, LinearMap.add_apply] at h6; omega
  · intro i j hij
    refine prod_one S m2 m4 p24 (hg i).1 (hg j).1 (fun e => hij (ε.symm.injective (Subtype.ext e)).symm) (fun e => ?_)
    exact hTn _ (ε.symm i).2 (by rw [← e]; exact (ε.symm j).2)

namespace Fr
variable {m : ℕ} {g : Fin m → B → ℤ} (H : Fr Φ b1 b2 b3 b4 m g)

/-- The frame vectors. -/
def f (b2 b4 : B → ℤ) (g : Fin m → B → ℤ) (i : Fin m) : B → ℤ := (2 : ℤ) • g i - (b2 + b4)

omit [Fintype B] [DecidableEq B] in
theorem f_def (i : Fin m) : f b2 b4 g i = (2 : ℤ) • g i - (b2 + b4) := rfl

theorem ip_f (i : Fin m) (x : B → ℤ) : ip Φ (f b2 b4 g i) x = 2 * ip Φ (g i) x - (ip Φ b2 x + ip Φ b4 x) := by
  rw [f_def]; simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]

include H

theorem tab : ip Φ b2 b1 = -1 ∧ ip Φ b3 b2 = -1 ∧ ip Φ b4 b3 = -1 ∧ ip Φ b3 b1 = 0 ∧ ip Φ b4 b1 = 0 ∧ ip Φ b4 b2 = 0 ∧ ip Φ b1 b1 = 2 ∧ ip Φ b2 b2 = 2 ∧
    ip Φ b3 b3 = 2 ∧ ip Φ b4 b4 = 2 := by
  have S := H.S
  exact ⟨by rw [ip_comm S, H.p12], by rw [ip_comm S, H.p23], by rw [ip_comm S, H.p34], by rw [ip_comm S, H.p13], by rw [ip_comm S, H.p14],
    by rw [ip_comm S, H.p24], ip_self S H.m1, ip_self S H.m2, ip_self S H.m3, ip_self S H.m4⟩

theorem f_b2 (i : Fin m) : ip Φ (f b2 b4 g i) b2 = 0 := by
  obtain ⟨_, _, _, _, _, t6, _, t8, _, _⟩ := H.tab
  rw [ip_f, ip_comm H.S (g i), H.g2, t8, t6]; norm_num
theorem f_b3 (i : Fin m) : ip Φ (f b2 b4 g i) b3 = 0 := by
  obtain ⟨_, _, t3, _, _, _, _, _, _, _⟩ := H.tab
  rw [ip_f, ip_comm H.S (g i), H.g3, H.p23, t3]; norm_num
theorem f_b4 (i : Fin m) : ip Φ (f b2 b4 g i) b4 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, t10⟩ := H.tab
  rw [ip_f, ip_comm H.S (g i), H.g4, H.p24, t10]; norm_num
theorem f_g (i j : Fin m) : ip Φ (f b2 b4 g i) (g j) = if i = j then 2 else 0 := by
  rw [ip_f, H.g2, H.g4]
  split_ifs with h
  · rw [h, ip_self H.S (H.gm j)]; norm_num
  · rw [H.gg i j h]; norm_num
theorem f_f (i j : Fin m) : ip Φ (f b2 b4 g i) (f b2 b4 g j) = if i = j then 4 else 0 := by
  rw [f_def j, map_sub, map_smul, map_add, H.f_g, H.f_b2, H.f_b4]
  split_ifs <;> norm_num

/-- **The coordinates.** -/
theorem coords (x : B → ℤ) : (4 : ℤ) • x = (ip Φ b2 x + ip Φ b4 x) • (b2 + b4) + (ip Φ b2 x - ip Φ b4 x) • (b2 - b4) +
    (2 * ip Φ b3 x + ip Φ b2 x + ip Φ b4 x) • (b3 + b3 + b2 + b4) + ∑ i, ip Φ (f b2 b4 g i) x • f b2 b4 g i := by
  have S := H.S
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := H.tab
  have hcross : ∀ (i : Fin m) (j : Fin 3), ip Φ (f b2 b4 g i) ((![b2 + b4, b2 - b4, b3 + b3 + b2 + b4] : Fin 3 → B → ℤ) j) = 0 := by
    intro i j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub,
      H.f_b2, H.f_b3, H.f_b4] <;> norm_num
  have h := complete S (Sum.elim (![b2 + b4, b2 - b4, b3 + b3 + b2 + b4] : Fin 3 → B → ℤ) (f b2 b4 g)) (by
      rintro (j | i)
      · fin_cases j <;> simp [H.p24, H.p23, H.p34, t2, t3, t6, t8, t9, t10]
      · simp only [Sum.elim_inr]; rw [H.f_f, ite_eq_left rfl]) (by
      rintro (j | i) (j' | i') hne
      · fin_cases j <;> fin_cases j' <;> first | exact absurd rfl hne | simp [H.p24, H.p23, H.p34, t2, t3, t6, t8, t9, t10]
      · simp only [Sum.elim_inl, Sum.elim_inr]; rw [ip_comm S]; exact hcross i' j
      · exact hcross i j'
      · simp only [Sum.elim_inr]; rw [H.f_f, ite_eq_right (fun e => hne (by rw [e]))]) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; have := H.card; omega) x
  rw [h, Fintype.sum_sum_type, Fin.sum_univ_three]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, two_mul]

/-- The norm of a vector from its coordinates. -/
theorem norm (x : B → ℤ) : 4 * ip Φ x x = (ip Φ b2 x + ip Φ b4 x) ^ 2 + (ip Φ b2 x - ip Φ b4 x) ^ 2 + (2 * ip Φ b3 x + ip Φ b2 x + ip Φ b4 x) ^ 2 +
    ∑ i, ip Φ (f b2 b4 g i) x ^ 2 := by
  have h := congrArg (fun u => ip Φ u x) (H.coords x)
  simp only [map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] at h
  rw [h]
  simp only [pow_two]
  ring

/-- **Odd roots** have frame coordinates `1` or `-1`. -/
theorem odd {γ : B → ℤ} (hγ : γ ∈ Φ.R) (h : ip Φ b2 γ + ip Φ b4 γ = 1 ∨ ip Φ b2 γ + ip Φ b4 γ = -1) (i : Fin m) :
    ip Φ (f b2 b4 g i) γ = 1 ∨ ip Φ (f b2 b4 g i) γ = -1 := by
  have S := H.S
  have hF : g i ∈ F2 Φ (b2 + b4) := Finset.mem_filter.mpr ⟨H.gm i, by rw [map_add, LinearMap.add_apply, H.g2, H.g4]; norm_num⟩
  obtain ⟨q1, q2⟩ := Finset.mem_filter.mp (pair S H.m2 H.m4 H.p24 hF)
  have a1 : γ ≠ g i := by rintro rfl; rw [H.g2, H.g4] at h; omega
  have a2 : γ ≠ -g i := by rintro rfl; rw [map_neg, map_neg, H.g2, H.g4] at h; omega
  have q3 : ip Φ b2 (b2 + b4 - g i) + ip Φ b4 (b2 + b4 - g i) = 2 := by rw [map_add, LinearMap.add_apply] at q2; exact q2
  have a3 : γ ≠ b2 + b4 - g i := by rintro rfl; omega
  have a4 : γ ≠ -(b2 + b4 - g i) := by rintro rfl; rw [map_neg, map_neg] at h; omega
  have c1 := ip_le S (H.gm i) hγ a1
  have c2 := ip_ge S (H.gm i) hγ a2
  have c3 := ip_le S q1 hγ a3
  have c4 := ip_ge S q1 hγ a4
  rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply] at c3 c4
  rw [ip_f]; omega

/-- The root `b1` is odd. -/
theorem odd1 (i : Fin m) : ip Φ (f b2 b4 g i) b1 = 1 ∨ ip Φ (f b2 b4 g i) b1 = -1 := by
  obtain ⟨t1, _, _, _, t5, _⟩ := H.tab
  exact H.odd H.m1 (Or.inr (by rw [t1, t5]; norm_num)) i

/-- **The number of nodes.** The norm of `b1` is a sum of `n` squares of `1` or `-1`, so `n = 8` and five coordinates are left. -/
theorem five : m = 5 := by
  obtain ⟨t1, _, _, t4, t5, _, t7, _⟩ := H.tab
  have h := H.norm b1
  rw [t1, t4, t5, t7, Finset.sum_congr rfl (fun i _ => show ip Φ (f b2 b4 g i) b1 ^ 2 = 1 by rcases H.odd1 i with e | e <;> rw [e] <;> norm_num),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  norm_num at h
  omega

end Fr
end L98Ch

namespace L98Pt
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98N L98Fr L98Ch
open Classical

section int
variable {B : Type} [Fintype B] [DecidableEq B] {Φ : Datum B} {b1 b2 b3 b4 : B → ℤ} {m : ℕ} {g : Fin m → B → ℤ} (H : Fr Φ b1 b2 b3 b4 m g)

/-- Shorthand for the frame vectors. -/
local notation "ff" => Fr.f b2 b4 g

include H

/-- The coordinates under an additive map that is zero on `b2, b3, b4`. -/
theorem coords_hom {R : Type} [CommRing R] (φ : (B → ℤ) →+ R) (h2 : φ b2 = 0) (h3 : φ b3 = 0) (h4 : φ b4 = 0) (x : B → ℤ) :
    4 * φ x = ∑ i, (ip Φ (ff i) x : R) * φ (ff i) := by
  have h := congrArg φ (H.coords x)
  simp only [map_add, map_sub, map_zsmul, map_sum, h2, h3, h4, add_zero, sub_zero, smul_zero, zero_add] at h
  have h5 : ∀ (k : ℤ) (r : R), k • r = (k : R) * r := fun k r => zsmul_eq_mul r k
  rw [h5, Finset.sum_congr rfl fun i _ => h5 _ _] at h
  rw [← h]; norm_num

/-- **A root whose value is zero at a regular point of the plane** has the coordinates of a multiple of `b1`. -/
theorem back {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {z : Fin m → ZMod p} (hz : L98.RegB z) (hc : ∑ i, (ip Φ (ff i) b1 : ZMod p) * z i = 0)
    {γ : B → ℤ} (hγ : γ ∈ Φ.R) (h0 : ∑ i, (ip Φ (ff i) γ : ZMod p) * z i = 0) : ∃ e : ℤ, ∀ i, ip Φ (ff i) γ = e * ip Φ (ff i) b1 := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hodd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h1)
  have half : ∀ a d : Fin m → ℤ, (∀ i, 2 * a i = d i) → ∑ i, (d i : ZMod p) * z i = 0 → ∑ i, (a i : ZMod p) * z i = 0 := by
    intro a d h h1
    have h2 : (2 : ZMod p) * ∑ i, (a i : ZMod p) * z i = 0 := by
      rw [← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← h i]; push_cast; ring
    exact (mul_eq_zero.mp h2).resolve_left two
  set t := ip Φ b2 γ + ip Φ b4 γ with ht
  have hn := H.norm γ
  rw [ip_self H.S hγ, ← ht] at hn
  have hs : 0 ≤ ∑ i, ip Φ (ff i) γ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have q1 := sq_nonneg (ip Φ b2 γ - ip Φ b4 γ)
  have q2 := sq_nonneg (2 * ip Φ b3 γ + ip Φ b2 γ + ip Φ b4 γ)
  have hd : ∀ i, ip Φ (ff i) γ = 2 * ip Φ (g i) γ - t := fun i => Fr.ip_f i γ
  have t1 : t ≤ 2 := by nlinarith
  have t2 : -2 ≤ t := by nlinarith
  by_cases hodd' : t = 1 ∨ t = -1
  · have o := H.odd hγ hodd'
    have o1 := H.odd1
    choose a ha using fun i => show ∃ a : ℤ, 2 * a = ip Φ (ff i) γ - ip Φ (ff i) b1 by
      rcases o i with e | e <;> rcases o1 i with e' | e' <;> rw [e, e']
      exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩]
    choose b hb using fun i => show ∃ a : ℤ, 2 * a = ip Φ (ff i) γ + ip Φ (ff i) b1 by
      rcases o i with e | e <;> rcases o1 i with e' | e' <;> rw [e, e']
      exacts [⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]
    have sa := half a _ ha (by simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, h0, hc, sub_zero])
    have sb := half b _ hb (by simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, h0, hc, add_zero])
    have hab : ∀ i, (b i ≠ 0 ↔ ¬ a i ≠ 0) := by
      intro i
      have := ha i; have := hb i
      rcases o i with e | e <;> rcases o1 i with e' | e' <;> omega
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun i => a i ≠ 0)
    rw [Finset.card_univ, Fintype.card_fin, ← Finset.filter_congr (fun i _ => hab i)] at hcard
    have h5 := H.five
    rcases (show (Finset.univ.filter fun i => a i ≠ 0).card ≤ 2 ∨ (Finset.univ.filter fun i => b i ≠ 0).card ≤ 2 by omega) with h | h
    · have := short_sum hz a (fun i => by have := ha i; rcases o i with e | e <;> rcases o1 i with e' | e' <;> omega) h sa
      exact ⟨1, fun i => by have := ha i; have := this; rw [‹∀ i, a i = 0› i] at this; omega⟩
    · have := short_sum hz b (fun i => by have := hb i; rcases o i with e | e <;> rcases o1 i with e' | e' <;> omega) h sb
      exact ⟨-1, fun i => by have := hb i; have := this; rw [‹∀ i, b i = 0› i] at this; omega⟩
  · obtain ⟨u, hu⟩ : ∃ u, t = 2 * u := by
      rcases (show t = -2 ∨ t = 0 ∨ t = 2 by omega) with h | h | h
      exacts [⟨-1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
    let a : Fin m → ℤ := fun i => ip Φ (g i) γ - u
    have ha : ∀ i, 2 * a i = ip Φ (ff i) γ := fun i => by rw [hd, hu]; simp only [a]; ring
    have sq : ∑ i, a i ^ 2 ≤ 2 := by
      have h1 : ∑ i, ip Φ (ff i) γ ^ 2 = 4 * ∑ i, a i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← ha i]; ring
      rw [h1] at hn
      have := sq_nonneg t
      linarith
    have sa := half a _ ha h0
    have h3 : ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1 := by
      intro i
      have h4 : a i ^ 2 ≤ 2 := (Finset.single_le_sum (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans sq
      have h5 : a i ≤ 1 := by nlinarith
      have h6 : -1 ≤ a i := by nlinarith
      omega
    have h7 : (Finset.univ.filter fun i => a i ≠ 0).card ≤ 2 := by
      have h8 : ((Finset.univ.filter fun i => a i ≠ 0).card : ℤ) = ∑ i, a i ^ 2 := by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun i _ => by rcases h3 i with e | e | e <;> rw [e] <;> norm_num
      omega
    have h9 := short_sum hz a h3 h7 sa
    exact ⟨0, fun i => by rw [← ha i, h9 i]; norm_num⟩

end int

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

/-- The flat of four roots. -/
noncomputable def X4 (M : CoxeterMatrix B) (s : B → ℝ) (b1 b2 b3 b4 : B → ℤ) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b1)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b2)) ⊓
    LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b3)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b4))

omit [DecidableEq B] in
theorem mem_X4 {s : B → ℝ} {b1 b2 b3 b4 : B → ℤ} {x : B →₀ ℝ} : x ∈ X4 M s b1 b2 b3 b4 ↔
    Bf (sv s b1) x = 0 ∧ Bf (sv s b2) x = 0 ∧ Bf (sv s b3) x = 0 ∧ Bf (sv s b4) x = 0 := by
  simp only [X4, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

variable {s : B → ℝ} {Φ : Datum B} (md : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0)
  {b1 b2 b3 b4 : B → ℤ} {m : ℕ} {g : Fin m → B → ℤ} (H : Fr Φ b1 b2 b3 b4 m g)

local notation "ff" => Fr.f b2 b4 g

include md in
theorem X4_flat (h1 : b1 ∈ Φ.R) (h2 : b2 ∈ Φ.R) (h3 : b3 ∈ Φ.R) (h4 : b4 ∈ Φ.R) : P2T1.IsFlat cs (X4 M s b1 b2 b3 b4) := by
  obtain ⟨r1, k1, e1⟩ := root_mirror md h1
  obtain ⟨r2, k2, e2⟩ := root_mirror md h2
  obtain ⟨r3, k3, e3⟩ := root_mirror md h3
  obtain ⟨r4, k4, e4⟩ := root_mirror md h4
  refine ⟨{r1, r2, r3, r4}, by simp [k1, k2, k3, k4], ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Submodule.mem_iInf, forall_eq_or_imp, forall_eq]
  rw [mem_X4, e1, e2, e3, e4]

/-- The value at a real vector, as an additive map on the lattice. -/
noncomputable def ev (M : CoxeterMatrix B) (s : B → ℝ) (x : B →₀ ℝ) : (B → ℤ) →+ ℝ :=
  AddMonoidHom.mk' (fun β => F16.CoxeterMatrix.geometricForm M (sv s β) x) (fun β γ => by
    have : sv s (β + γ) = sv s β + sv s γ := by ext j; simp only [Finsupp.add_apply, sv_apply, Pi.add_apply]; push_cast; ring
    rw [this, map_add, LinearMap.add_apply])

/-- The value at a point modulo `p`, as an additive map on the lattice. -/
def zh (p : ℕ) (y : B → ZMod p) : (B → ℤ) →+ ZMod p :=
  AddMonoidHom.mk' (fun β => zv p y β) (fun β γ => by
    simp only [zv, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib])

include H in
/-- A root with the coordinates of a multiple of `b1` is zero on the flat. -/
theorem van {γ : B → ℤ} {e : ℤ} (he : ∀ i, ip Φ (ff i) γ = e * ip Φ (ff i) b1) {x : B →₀ ℝ} (hx : x ∈ X4 M s b1 b2 b3 b4) : Bf (sv s γ) x = 0 := by
  obtain ⟨x1, x2, x3, x4⟩ := mem_X4.mp hx
  have k1 := coords_hom H (ev M s x) x2 x3 x4 b1
  have k2 := coords_hom H (ev M s x) x2 x3 x4 γ
  have k3 : ev M s x b1 = 0 := x1
  rw [k3, mul_zero] at k1
  have k4 : ∑ i, (ip Φ (ff i) γ : ℝ) * ev M s x (ff i) = e * ∑ i, (ip Φ (ff i) b1 : ℝ) * ev M s x (ff i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [he i]; push_cast; ring
  rw [k4, ← k1, mul_zero] at k2
  have k5 : ev M s x γ = 0 := by linarith
  exact k5

include md h0 H in
/-- **A root is not zero on the flat** when one coordinate is not zero and another one is zero. -/
theorem not_van {γ : B → ℤ} (hγ : γ ∈ Φ.R) {i k : Fin m} (hi : ip Φ (ff i) γ ≠ 0) (hk : ip Φ (ff k) γ = 0) :
    ∃ x ∈ X4 M s b1 b2 b3 b4, Bf (sv s γ) x ≠ 0 := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by have := H.card; omega)
  have S := H.S
  let x : B → ℤ := ip Φ (ff k) b1 • ff i - ip Φ (ff i) b1 • ff k
  have hx : ∀ y, ip Φ y x = ip Φ (ff k) b1 * ip Φ (ff i) y - ip Φ (ff i) b1 * ip Φ (ff k) y := fun y => by
    simp only [x, map_sub, map_smul, smul_eq_mul]; rw [ip_comm S y, ip_comm S y]
  have hz : ∀ β ∈ Φ.R, ip Φ β x = 0 ↔ Bf (sv s β) (sv s x) = 0 := fun β hβ => by rw [ip_root S hβ]; exact pr_zero md h0 hβ x
  refine ⟨sv s x, mem_X4.mpr ⟨(hz _ H.m1).mp ?_, (hz _ H.m2).mp ?_, (hz _ H.m3).mp ?_, (hz _ H.m4).mp ?_⟩, fun h => ?_⟩
  · rw [hx]; ring
  · rw [hx, H.f_b2, H.f_b2]; ring
  · rw [hx, H.f_b3, H.f_b3]; ring
  · rw [hx, H.f_b4, H.f_b4]; ring
  · have h1 := (hz γ hγ).mpr h
    rw [hx, hk, mul_zero, sub_zero] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases H.odd1 k with e | e <;> omega
    · exact hi h2

variable {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)

include md h0 H hm hmp hmax in
/-- **The points of the flat are the regular points of the plane.** -/
theorem count {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (hco : ∀ i, Nat.Coprime p (mk i)) :
    (Finset.univ.filter fun y : B → ZMod p => mf cs s Φ p y = X4 M s b1 b2 b3 b4).card =
      Nat.card {z : Fin m → ZMod p // L98.RegB z ∧ ∑ i, ((ip Φ (ff i) b1 : ℤ) : ZMod p) * z i = 0} := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hodd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h1)
  have four : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero two two
  have hflat := X4_flat md H.m1 H.m2 H.m3 H.m4
  have S := H.S
  have hm5 := H.five
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let bk : (Fin m → ZMod p) → (B → ZMod p) := fun z b => 4⁻¹ * ∑ i, ((ip Φ (ff i) (e b) : ℤ) : ZMod p) * z i
  have hbk : ∀ z x, zh p (bk z) x = 4⁻¹ * ∑ i, ((ip Φ (ff i) x : ℤ) : ZMod p) * z i := by
    intro z x
    change ∑ b, (x b : ZMod p) * (4⁻¹ * ∑ i, ((ip Φ (ff i) (e b) : ℤ) : ZMod p) * z i) = _
    have h1 : ∀ i, ((ip Φ (ff i) x : ℤ) : ZMod p) = ∑ b, (x b : ZMod p) * ((ip Φ (ff i) (e b) : ℤ) : ZMod p) := by
      intro i
      conv_lhs => rw [← sum_e x, map_sum]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]; push_cast; ring
    simp only [h1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  refine Finset.card_nbij' (fun y i => zh p y (ff i)) bk ?_ ?_ ?_ ?_
  · -- a point of the flat gives a regular point
    intro y hy
    have hy' : mf cs s Φ p y = X4 M s b1 b2 b3 b4 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hzero : ∀ β ∈ Φ.R, (∀ x ∈ X4 M s b1 b2 b3 b4, Bf (sv s β) x = 0) → zh p y β = 0 := fun β hβ h =>
      (mf_le md p hm hmp hmax hco y hflat).mp hy'.le β ⟨hβ, h⟩
    have hvan : ∀ β ∈ Φ.R, zh p y β = 0 → ∀ x ∈ X4 M s b1 b2 b3 b4, Bf (sv s β) x = 0 := fun β hβ h x hx =>
      (mem_mf md p y x).mp (hy' ▸ hx) β hβ h
    have z1 := hzero _ H.m1 fun x hx => (mem_X4.mp hx).1
    have z2 := hzero _ H.m2 fun x hx => (mem_X4.mp hx).2.1
    have z3 := hzero _ H.m3 fun x hx => (mem_X4.mp hx).2.2.1
    have z4 := hzero _ H.m4 fun x hx => (mem_X4.mp hx).2.2.2
    have zf : ∀ i, zh p y (ff i) = 2 * zh p y (g i) := fun i => by
      rw [Fr.f_def, map_sub, map_add, z2, z4, map_zsmul]; simp [two_mul, two_smul]
    have key : ∀ γ ∈ Φ.R, ∀ i k : Fin m, ip Φ (ff i) γ ≠ 0 → ip Φ (ff k) γ = 0 → zh p y γ ≠ 0 := by
      intro γ hγ i k hi hk h
      obtain ⟨x, hx, h1⟩ := not_van md h0 H hγ hi hk
      exact h1 (hvan γ hγ h x hx)
    have third : ∀ i j : Fin m, ∃ k, k ≠ i ∧ k ≠ j := by
      intro i j
      have h1 : ({i, j} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; have := Finset.card_le_two (a := i) (b := j); omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk⟩
    have r1 : ∀ i, zh p y (g i) ≠ 0 := by
      intro i
      obtain ⟨k, hk, _⟩ := third i i
      exact key _ (H.gm i) i k (by rw [H.f_g, ite_eq_left rfl]; norm_num) (by rw [H.f_g, ite_eq_right hk])
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩, ?_⟩)
    · change zh p y (ff i) ≠ 0
      rw [zf]; exact mul_ne_zero two (r1 i)
    · change zh p y (ff i) = zh p y (ff j) at hij
      by_contra hne
      obtain ⟨k, hk1, hk2⟩ := third i j
      rw [zf, zf] at hij
      have h1 := mul_left_cancel₀ two hij
      have h2 : g i - g j ∈ Φ.R := by
        have := rf_mem Φ (H.gm j) (H.gm i)
        rwa [rf_eq S (H.gm j), H.gg j i (Ne.symm hne), one_smul] at this
      refine key _ h2 i k ?_ ?_ (by rw [map_sub, h1, sub_self])
      · rw [map_sub, H.f_g, H.f_g, ite_eq_left rfl, ite_eq_right hne]; norm_num
      · rw [map_sub, H.f_g, H.f_g, ite_eq_right hk1, ite_eq_right hk2]; norm_num
    · change zh p y (ff i) = - zh p y (ff j) at hij
      rw [zf, zf, ← mul_neg] at hij
      have h1 := mul_left_cancel₀ two hij
      by_cases hne : i = j
      · subst hne
        have h2 : (2 : ZMod p) * zh p y (g i) = 0 := by linear_combination h1
        exact r1 i ((mul_eq_zero.mp h2).resolve_left two)
      obtain ⟨k, hk1, hk2⟩ := third i j
      have hF : g j ∈ Perp.F2 Φ (b2 + b4) := Finset.mem_filter.mpr ⟨H.gm j, by rw [map_add, LinearMap.add_apply, H.g2, H.g4]; norm_num⟩
      have h5 := (Finset.mem_filter.mp (pair S H.m2 H.m4 H.p24 hF)).1
      have h2 : g i - (b2 + b4 - g j) ∈ Φ.R := by
        have := rf_mem Φ h5 (H.gm i)
        rwa [rf_eq S h5, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, H.g2, H.g4, H.gg j i (Ne.symm hne), show (1 : ℤ) + 1 - 1 = 1 by norm_num, one_smul] at this
      refine key _ h2 i k ?_ ?_ (by rw [map_sub, map_sub, map_add, h1, z2, z4]; ring)
      · rw [map_sub, map_sub, map_add, H.f_g, H.f_g, H.f_b2, H.f_b4, ite_eq_left rfl, ite_eq_right hne]; norm_num
      · rw [map_sub, map_sub, map_add, H.f_g, H.f_g, H.f_b2, H.f_b4, ite_eq_right hk1, ite_eq_right hk2]; norm_num
    · have h1 := coords_hom H (zh p y) z2 z3 z4 b1
      rw [z1, mul_zero] at h1
      exact h1.symm
  · -- a regular point gives a point of the flat
    intro z hz
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have w1 : zh p (bk z) b1 = 0 := by rw [hbk, h2, mul_zero]
    have w2 : zh p (bk z) b2 = 0 := by rw [hbk]; simp [H.f_b2]
    have w3 : zh p (bk z) b3 = 0 := by rw [hbk]; simp [H.f_b3]
    have w4 : zh p (bk z) b4 = 0 := by rw [hbk]; simp [H.f_b4]
    apply le_antisymm
    · intro x hx
      have h3 := (mem_mf md p (bk z) x).mp hx
      exact mem_X4.mpr ⟨h3 _ H.m1 w1, h3 _ H.m2 w2, h3 _ H.m3 w3, h3 _ H.m4 w4⟩
    · intro x hx
      refine (mem_mf md p (bk z) x).mpr fun γ hγ h => ?_
      have h' : zh p (bk z) γ = 0 := h
      rw [hbk] at h'
      obtain ⟨c, hc⟩ := back H hodd h1 h2 hγ ((mul_eq_zero.mp h').resolve_left (inv_ne_zero four))
      exact van H hc hx
  · intro y hy
    have hy' : mf cs s Φ p y = X4 M s b1 b2 b3 b4 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hzero : ∀ β ∈ Φ.R, (∀ x ∈ X4 M s b1 b2 b3 b4, Bf (sv s β) x = 0) → zh p y β = 0 := fun β hβ h =>
      (mf_le md p hm hmp hmax hco y hflat).mp hy'.le β ⟨hβ, h⟩
    funext b
    change 4⁻¹ * ∑ i, ((ip Φ (ff i) (e b) : ℤ) : ZMod p) * zh p y (ff i) = y b
    rw [← coords_hom H (zh p y) (hzero _ H.m2 fun x hx => (mem_X4.mp hx).2.1) (hzero _ H.m3 fun x hx => (mem_X4.mp hx).2.2.1)
      (hzero _ H.m4 fun x hx => (mem_X4.mp hx).2.2.2), inv_mul_cancel_left₀ four]
    exact zv_single p y b
  · intro z _
    funext k
    change zh p (bk z) (ff k) = z k
    rw [hbk, Finset.sum_eq_single k (fun i _ hi => by rw [H.f_f, ite_eq_right hi]; simp) (fun h => absurd (Finset.mem_univ k) h), H.f_f, ite_eq_left rfl]
    push_cast
    exact inv_mul_cancel_left₀ four _

end L98Pt

namespace L98A4
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98N L98Ch L98Pt
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

variable {s : B → ℝ} {Φ : Datum B} (md : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0) {b1 b2 b3 b4 : B → ℤ}
  {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)

include md h0 hm hmp hmax in
/-- **The place `r = 4`, with the frame hypothesis.** The number of nodes is derived. -/
theorem a4_zero (H : Chain Φ b1 b2 b3 b4) (hF : (Perp.F2 Φ (b2 + b4)).card + 2 = 2 * Fintype.card B) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) :
    Fintype.card B = 8 ∧ ∀ t : ℤ, P2T1.chiX cs μ (X4 M s b1 b2 b3 b4) t =
      (t - 1) * ((t - (Fintype.card B - 1)) * (t - Fintype.card B) * (t - (Fintype.card B + 1))) := by
  obtain ⟨m, g, G⟩ := H.frame hF
  have h5 := G.five
  subst h5
  have hn : Fintype.card B = 8 := by have := G.card; omega
  refine ⟨hn, ?_⟩
  rw [hn]
  have hflat := X4_flat md H.m1 H.m2 H.m3 H.m4
  obtain ⟨P, hP⟩ := chiX_poly cs μ (X4 M s b1 b2 b3 b4)
  have key : ∀ p : ℕ, p.Prime → 6 + ∑ i, mk i < p → P.eval (p : ℤ) = ((X - 1) * ((X - C 7) * (X - C 8) * (X - C 9)) : ℤ[X]).eval (p : ℤ) := by
    intro p hp hlt
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hle : ∀ i, mk i ≤ ∑ i, mk i := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hco : ∀ i, Nat.Coprime p (mk i) := fun i =>
      (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => by have := Nat.le_of_dvd (hmp i) h; have := hle i; omega
    have h2 : p ≠ 2 := by omega
    have c1 : ∀ i, |ip Φ (Fr.f b2 b4 g i) b1| = 1 := fun i => by rcases G.odd1 i with e | e <;> rw [e] <;> norm_num
    have c2 : ∀ i, ip Φ (Fr.f b2 b4 g i) b1 ≠ 0 := fun i => by rcases G.odd1 i with e | e <;> rw [e] <;> norm_num
    have hs := L98.sgn_section p (hp.odd_of_ne_two h2) (m := 5) (k := 3) (by norm_num) (by norm_num) (by omega) (fun i => ip Φ (Fr.f b2 b4 g i) b1)
      (by simp only [c1]; norm_num) (by simp only [c2, ite_false]; norm_num)
    rw [← hP, chi_eq_card md p hm hmp hmax hco hμ hflat, count md h0 G hm hmp hmax h2 hco]
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [hs]
    simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero, eval_mul, eval_sub, eval_X, eval_one, eval_C]
    push_cast
    ring
  have hPQ : P = (X - 1) * ((X - C 7) * (X - C 8) * (X - C 9)) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_forall_exists_gt fun a => ?_)
    obtain ⟨p, h1, h2⟩ := Nat.exists_infinite_primes (7 + ∑ i, mk i + a.toNat)
    exact ⟨p, key p h2 (by omega), by have := Int.self_le_toNat a; omega⟩
  intro t
  rw [hP, hPQ]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C]
  push_cast
  ring

/-! ### The frame hypothesis from the marks -/

include md h0 in
theorem F2_le [Nonempty B] {β δ β' δ' : B → ℤ} (hβ : β ∈ Φ.R) (hδ : δ ∈ Φ.R) (hβ' : β' ∈ Φ.R) (hδ' : δ' ∈ Φ.R) (w : W)
    (e1 : sv s β' = σ w (sv s β)) (e2 : sv s δ' = σ w (sv s δ)) : (Perp.F2 Φ (β + δ)).card ≤ (Perp.F2 Φ (β' + δ')).card := by
  have S := L98K.sim md h0
  choose! c hc1 hc2 using fun γ (hγ : γ ∈ Φ.R) => L98U.conj_root md hγ w
  refine Finset.card_le_card_of_injOn c ?_ ?_
  · intro γ hγ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hγ)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hc1 γ g1, ?_⟩)
    rw [map_add, LinearMap.add_apply, ip_root S hβ, ip_root S hδ] at g2
    rw [map_add, LinearMap.add_apply, ip_root S hβ', ip_root S hδ', L98U.val_conj md h0 hβ hβ' w e1 (hc2 γ g1), L98U.val_conj md h0 hδ hδ' w e2 (hc2 γ g1), g2]
  · intro γ hγ γ' hγ' h
    have g1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hγ)).1
    have g2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hγ')).1
    apply sv_inj md.pos
    apply F16.Glue.geometricRepresentation_apply_injective cs w
    rw [← hc2 γ g1, ← hc2 γ' g2, h]

variable (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B) {Φ' : Datum K}
  (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

include md h0 hm hmp hmax hK hc m' hm' hmp' hmax' in
/-- A mark 3 of `θ^⊥` gives `q = 6` and `n = 8`. -/
theorem rank_of_three {l : B → ℤ} (hl : l ∈ Φ.R) (hp : val (Φ.cor (fun i => (mk i : ℤ))) l = -1) (h3 : ∃ i, mk' i = 3) :
    1 + ∑ i, mk' i = 18 ∧ Fintype.card B = 8 := by
  obtain ⟨q, q1, q2, q3, q4⟩ := L98K.q_exists md h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax'
  obtain ⟨i, hi⟩ := h3
  have hq3 : 3 ∣ q := by
    have := q4 i
    rw [hi] at this
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) this)
  have hq0 : 0 < q := by
    have hB : Nonempty B := ⟨(i : B)⟩
    exact lt_of_lt_of_le (hmp i) (q1 i)
  have hdvd : (q : ℤ) ∣ 12 := ⟨_, q3.symm⟩
  have hq12 : q ≤ 12 := Nat.le_of_dvd (by norm_num) (by exact_mod_cast hdvd)
  -- one mark is 3, so the sum of the marks is at least the number of the nodes of `K` and 2 more
  have hsum : Fintype.card K + 2 ≤ ∑ i, mk' i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi]
    have h1 : (Finset.univ.erase i).card • 1 ≤ ∑ j ∈ Finset.univ.erase i, mk' j := Finset.card_nsmul_le_sum _ _ _ fun j _ => hmp' j
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1
    simp only [smul_eq_mul, mul_one] at h1
    omega
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, mk' i := ⟨_, rfl⟩
  rw [← hA] at q2 hsum ⊢
  obtain ⟨r, rfl⟩ := hq3
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · exfalso; push_cast at q2 q3; omega
  · push_cast at q2 q3; exact ⟨by omega, by omega⟩
  · exfalso; push_cast at q3; omega
  · exfalso
    -- the frame bound: `q + 2 ≤ n`
    have G := L98K.perp md h0 hm hmp hmax K hK hc m' hm' hmp' hmax'
    have hlam : -l ∈ Perp.L Φ (fun i => (mk i : ℤ)) := Finset.mem_filter.mpr ⟨neg_mem Φ hl, by rw [map_neg, ip_root G.S hm, hp]; norm_num⟩
    have r0 := G.card_L
    have r1 := G.rel1 hlam
    obtain ⟨u, u1, u2, _⟩ := G.numbers hlam
    have r4 := G.F2_card G.mem' G.orth
    rw [L98K.sum_xt] at u2
    have hA' : ∑ i, (mk' i : ℤ) = A := by rw [hA]; push_cast; rfl
    rw [hA'] at u2
    have h1 := F2_bound G.S G.mem G.mem' G.orth
    push_cast at q2 q3
    omega

include md h0 hm hmp hmax hK hc m' hm' hmp' hmax' in
/-- **The frame is full** at every chain when a mark of `θ^⊥` is 3 (irreducible, one root length). -/
theorem frame_full (hirr : F16.IsIrreducible M) (H : Chain Φ b1 b2 b3 b4) (h3 : ∃ i, mk' i = 3) : (Perp.F2 Φ (b2 + b4)).card + 2 = 2 * Fintype.card B := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have S := H.S
  obtain ⟨w, hw⟩ := L98J.root_conj md h0 (irr_of_model md hirr) H.m2 hm
  obtain ⟨l, hl, e1⟩ := L98U.conj_root md H.m1 w
  obtain ⟨δ, hδ, e4⟩ := L98U.conj_root md H.m4 w
  have hp : val (Φ.cor (fun i => (mk i : ℤ))) l = -1 := by
    rw [L98U.val_conj md h0 H.m2 hm w hw.symm e1, ← ip_root S H.m2, ip_comm S, H.p12]
  have hd : ip Φ (fun i => (mk i : ℤ)) δ = 0 := by
    rw [ip_root S hm, L98U.val_conj md h0 H.m2 hm w hw.symm e4, ← ip_root S H.m2, H.p24]
  obtain ⟨hs, hn⟩ := rank_of_three md h0 hm hmp hmax K hK hc m' hm' hmp' hmax' hl hp h3
  have G := L98K.perp md h0 hm hmp hmax K hK hc m' hm' hmp' hmax'
  have hlam : -l ∈ Perp.L Φ (fun i => (mk i : ℤ)) := Finset.mem_filter.mpr ⟨neg_mem Φ hl, by rw [map_neg, ip_root S hm, hp]; norm_num⟩
  obtain ⟨u, u1, u2, _⟩ := G.numbers hlam
  have r0 := G.card_L
  have r1 := G.rel1 hlam
  have r4 := G.F2_card hδ hd
  rw [L98K.sum_xt] at u2
  have hs' : (1 : ℤ) + ∑ i, (mk' i : ℤ) = 18 := by exact_mod_cast hs
  have hcard : (Perp.F2 Φ ((fun i => (mk i : ℤ)) + δ)).card = 14 := by
    have : ((Perp.F2 Φ ((fun i => (mk i : ℤ)) + δ)).card : ℤ) = 14 := by linarith
    exact_mod_cast this
  have inv : ∀ {a b : B → ℤ}, sv s a = σ w (sv s b) → sv s b = σ w⁻¹ (sv s a) := fun h => by
    rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
  have k1 := F2_le md h0 H.m2 H.m4 hm hδ w hw.symm e4
  have k2 := F2_le md h0 hm hδ H.m2 H.m4 w⁻¹ (inv hw.symm) (inv e4)
  omega

include md h0 hm hmp hmax hK hc m' hm' hmp' hmax' in

theorem a4_all (hirr : F16.IsIrreducible M) (h3 : ∃ i, mk' i = 3) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) (H : Chain Φ b1 b2 b3 b4) :
    Fintype.card B = 8 ∧ ∀ t : ℤ, P2T1.chiX cs μ (X4 M s b1 b2 b3 b4) t =
      (t - 1) * ((t - (Fintype.card B - 1)) * (t - Fintype.card B) * (t - (Fintype.card B + 1))) :=
  a4_zero md h0 hm hmp hmax H (frame_full md h0 hm hmp hmax K hK hc m' hm' hmp' hmax' hirr H h3) hμ

end L98A4

namespace L98DU
open F1 F16 L93Core L93Glue

def A4Base {B : Type} [Fintype B] [DecidableEq B] (Φ : Datum B) (b1 b2 b3 b4 : B → ℤ) : Prop :=
  (b1 ∈ Φ.R ∧ b2 ∈ Φ.R ∧ b3 ∈ Φ.R ∧ b4 ∈ Φ.R) ∧ (val (Φ.cor b1) b2 = -1 ∧ val (Φ.cor b2) b3 = -1 ∧ val (Φ.cor b3) b4 = -1) ∧
    val (Φ.cor b1) b3 = 0 ∧ val (Φ.cor b1) b4 = 0 ∧ val (Φ.cor b2) b4 = 0

def CLAUSE_A4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R → (∀ i, 1 ≤ mk i) →
    (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (b1 b2 b3 b4 : B → ℤ), A4Base Φ b1 b2 b3 b4 →
    (Φ.R.filter (fun γ => val (Φ.cor b2) γ + val (Φ.cor b4) γ = 2)).card + 2 = 2 * Fintype.card B →
    Fintype.card B = 8 ∧ ∀ t : ℤ, P2T1.chiX cs μ (LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b1)) ⊓
      LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b2)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b3)) ⊓
      LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b4))) t =
      (t - 1) * ((t - (Fintype.card B - 1)) * (t - Fintype.card B) * (t - (Fintype.card B + 1)))

def CLAUSE_RANK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R → (∀ i, 1 ≤ mk i) →
    (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) →
    ∀ (l : B → ℤ), l ∈ Φ.R → val (Φ.cor (fun i => (mk i : ℤ))) l = -1 → (∃ i, mk' i = 3) → 1 + ∑ i, mk' i = 18 ∧ Fintype.card B = 8

def CLAUSE_A4ALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R →
    (∀ i, 1 ≤ mk i) → (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) → (∃ i, mk' i = 3) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (b1 b2 b3 b4 : B → ℤ), A4Base Φ b1 b2 b3 b4 →
    Fintype.card B = 8 ∧ ∀ t : ℤ, P2T1.chiX cs μ (LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b1)) ⊓
      LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b2)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b3)) ⊓
      LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s b4))) t =
      (t - 1) * ((t - (Fintype.card B - 1)) * (t - Fintype.card B) * (t - (Fintype.card B + 1)))

def UNIT_L98D : Prop := CLAUSE_A4 ∧ CLAUSE_RANK ∧ CLAUSE_A4ALL

theorem chain_of {B : Type} [Fintype B] [DecidableEq B] {Φ : Datum B} (S : L98N.Sim Φ) {b1 b2 b3 b4 : B → ℤ} (h : A4Base Φ b1 b2 b3 b4) : L98Ch.Chain Φ b1 b2 b3 b4 := by
  obtain ⟨⟨m1, m2, m3, m4⟩, ⟨p12, p23, p34⟩, p13, p14, p24⟩ := h
  exact ⟨S, m1, m2, m3, m4, by rw [L98N.ip_root S m1, p12], by rw [L98N.ip_root S m2, p23], by rw [L98N.ip_root S m3, p34], by rw [L98N.ip_root S m1, p13],
    by rw [L98N.ip_root S m1, p14], by rw [L98N.ip_root S m2, p24]⟩

theorem unitProof_L98D : UNIT_L98D := by
  refine ⟨?_, ?_, ?_⟩
  · intro B W _ _ _ _ _ M cs s Φ m s0 h0 mk hm hmp hmax μ hμ b1 b2 b3 b4 hb hF
    have hB : Nonempty B := by
      by_contra h
      have := not_nonempty_iff.mp h
      have h1 := Φ.cor_self _ hm
      simp [val] at h1
    have S := L98K.sim m h0
    refine L98A4.a4_zero m h0 hm hmp hmax (chain_of S hb) ?_ hμ
    rw [← hF]
    congr 2
    exact Finset.filter_congr fun γ _ => by rw [map_add, LinearMap.add_apply, L98N.ip_root S hb.1.2.1, L98N.ip_root S hb.1.2.2.2]
  · intro B W _ _ _ _ _ M cs s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc Φ' m' mk' hm' hmp' hmax' l hl hp h3
    exact L98A4.rank_of_three m h0 hm hmp hmax K hK hc m' hm' hmp' hmax' hl hp h3
  · intro B W _ _ _ _ _ M cs hirr s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc Φ' m' mk' hm' hmp' hmax' h3 μ hμ b1 b2 b3 b4 hb
    have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
    exact L98A4.a4_all m h0 hm hmp hmax K hK hc m' hm' hmp' hmax' hirr h3 hμ (chain_of (L98K.sim m h0) hb)

end L98DU
