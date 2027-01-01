/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SG4BR

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `ℓ_e(σ)`: the number of cycles of even length of `σ` (Mathlib's `cycleType` lists the cycle lengths `≥ 2`). -/
def le {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := (σ.cycleType.filter Even).card

/-- `ℓ_o(σ)`: the number of cycles of odd length of `σ`, the fixed points counted as cycles of length `1`. -/
def lo {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := (σ.cycleType.filter Odd).card + (n - σ.support.card)

/-- `W = S_n`: an isomorphism `ψ` of the group of the factor `Q` onto the symmetric group on `n` letters that takes every simple
reflection to a transposition. -/
def IsSymModel (Q : CoxFactor) (n : ℕ) (ψ : Q.G ≃* Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Q.B, (ψ (Q.cs.simple i)).IsSwap

/-- **The bridge S_n <-> type A** (the first two steps of the proof of Corollary 15.4): for `W = S_n`, `n ≥ 2`, the number of
non-real eigenvalues of `σ` on the reflection representation is `n - ℓ_o(σ) - 2 ℓ_e(σ)` (so `p(σ) = (n - ℓ_o(σ))/2 - ℓ_e(σ)`), and
no node of the diagram has three neighbours. -/
def BR : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (Q : CoxFactor) (ψ : Q.G ≃* Equiv.Perm (Fin n)), IsSymModel Q n ψ →
    (∀ σ : Equiv.Perm (Fin n), (RHOP.nonreal Q (ψ.symm σ) : ℤ) = (n : ℤ) - (lo σ : ℤ) - 2 * (le σ : ℤ)) ∧
    ∀ b : Q.B, ¬ DIMC.Br Q b

/-- the bridge. -/
def UNIT_SG4BR : Prop := BR

end SG4BR

namespace HXSG4BRAux

open Equiv Equiv.Perm F16 F18

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

private theorem swap_at {α : Type*} [DecidableEq α] {s : Perm α} (hs : s.IsSwap)
    {x : α} (hx : s x ≠ x) : s = swap x (s x) := by
  obtain ⟨a, b, hab, rfl⟩ := hs
  rcases eq_or_eq_of_swap_apply_ne_self hx with rfl | rfl
  · simp
  · simpa only [swap_apply_right] using swap_comm a x

private theorem commuting_swaps_eq {α : Type*} [DecidableEq α] {s t : Perm α}
    (hs : s.IsSwap) (ht : t.IsSwap) (hst : Commute s t) {x : α}
    (hxs : s x ≠ x) (hxt : t x ≠ x) : s = t := by
  have he : s (t x) = t (s x) := congrArg (fun u : Perm α => u x) hst.eq
  have hmove : t (s x) ≠ s x := he ▸ s.injective.ne hxt
  have ht' := swap_at ht hxt
  have h : swap x (t x) (s x) ≠ s x := by rwa [← ht']
  have hstx := (eq_or_eq_of_swap_apply_ne_self h).resolve_left hxs
  exact (swap_at hs hxs).trans ((congrArg (swap x) hstx).trans ht'.symm)

theorem no_branch {n : ℕ} (Q : CoxFactor) (ψ : Q.G ≃* Perm (Fin n))
    (hψ : SG4BR.IsSymModel Q n ψ) (b : Q.B) : ¬ DIMC.Br Q b := by
  classical
  let N : Set Q.B := {j | j ≠ b ∧ HXRF.bf Q (simpleRoot b) (simpleRoot j) ≠ 0}
  let s (j : Q.B) := ψ (Q.cs.simple j)
  have hn (j : N) : ¬ Commute (s b) (s j) := by
    intro hc
    apply j.property.2
    apply F70.Ncp.form_simpleRoot_eq_zero_of_commute Q.cs j.property.1.symm
    apply ψ.injective
    simpa only [map_mul] using hc.eq
  have hc (j : N) : Q.chi.colour b ≠ Q.chi.colour j := fun e =>
    hn j ((Q.chi.comm b j e).map ψ)
  have hex (j : N) : ∃ x ∈ (s b).support, x ∈ (s j).support := by
    by_contra! h
    exact hn j ((disjoint_iff_disjoint_support.mpr (Finset.disjoint_left.mpr h)).commute)
  choose a ha hj using hex
  let f (j : N) : (s b).support := ⟨a j, ha j⟩
  have hinj : Function.Injective f := by
    intro j k h
    have hx : a j = a k := congrArg Subtype.val h
    have hcol : Q.chi.colour j = Q.chi.colour k :=
      (show ∀ u v w : Bool, u ≠ v → u ≠ w → v = w by decide) _ _ _ (hc j) (hc k)
    apply Subtype.ext
    apply F16.Glue.simple_injective Q.cs
    apply ψ.injective
    exact commuting_swaps_eq (hψ j) (hψ k) ((Q.chi.comm j k hcol).map ψ)
      (mem_support.mp (hj j)) (mem_support.mp (hx ▸ hj k))
  have hle := Fintype.card_le_of_injective f hinj
  rw [Set.fintypeCard_eq_ncard, Fintype.card_coe, card_support_eq_two.mpr (hψ b)] at hle
  change N.ncard ≠ 3
  omega

private theorem reflection_iff_swap {n : ℕ} (Q : CoxFactor) (ψ : Q.G ≃* Perm (Fin n))
    (hψ : SG4BR.IsSymModel Q n ψ) (w : Q.G) : Q.cs.IsReflection w ↔ (ψ w).IsSwap := by
  constructor
  · rintro ⟨u, i, rfl⟩
    rw [map_mul, map_mul, map_inv, isSwap_iff_cycleType, cycleType_conj]
    exact isSwap_iff_cycleType.mp (hψ i)
  · intro hw
    obtain ⟨i⟩ := Q.irr.1
    have hconj : IsConj (ψ (Q.cs.simple i)) (ψ w) :=
      isConj_iff_cycleType_eq.mpr ((isSwap_iff_cycleType.mp (hψ i)).trans
        (isSwap_iff_cycleType.mp hw).symm)
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj
    refine ⟨ψ.symm u, i, ψ.injective ?_⟩
    simpa only [map_mul, map_inv, ψ.apply_symm_apply] using hu.symm

private noncomputable abbrev transLength {n : ℕ} {Q : CoxFactor} (ψ : Q.G ≃* Perm (Fin n))
    (σ : Perm (Fin n)) := F9.reflLength Q.cs (ψ.symm σ)

private theorem mul_swap_bound {n : ℕ} {Q : CoxFactor} {ψ : Q.G ≃* Perm (Fin n)}
    (hψ : SG4BR.IsSymModel Q n ψ) {t : Perm (Fin n)} (ht : t.IsSwap) (σ : Perm (Fin n)) :
    transLength ψ (t * σ) ≤ transLength ψ σ + 1 := by
  have hr := (reflection_iff_swap Q ψ hψ (ψ.symm t)).2 (by simpa using ht)
  simpa only [transLength, map_mul] using F9.Carter.reflLength_mul_le Q.cs hr (ψ.symm σ)

private theorem word_bound {n : ℕ} {Q : CoxFactor} {ψ : Q.G ≃* Perm (Fin n)}
    (hψ : SG4BR.IsSymModel Q n ψ) (l : List (Perm (Fin n))) (hl : ∀ t ∈ l, t.IsSwap) :
    transLength ψ l.prod ≤ l.length := by
  induction l with
  | nil => simp [transLength, F9.Carter.reflLength_one]
  | cons t ts ih =>
    have h₁ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    have h₂ := mul_swap_bound hψ (hl t (by simp)) ts.prod
    simpa only [List.prod_cons, List.length_cons] using h₂.trans (Nat.add_le_add_right h₁ 1)

/-- Deleting a moved letter before and after one more transposition leaves a single
transposition between the two resulting permutations. -/
private theorem delete_step {α : Type*} [DecidableEq α] {t g : Perm α} (ht : t.IsSwap)
    (x : α) (hg : g x ≠ x) (hf : t (g x) ≠ x) :
    ∃ r : Perm α, r.IsSwap ∧ swap x (t (g x)) * (t * g) = r * (swap x (g x) * g) := by
  by_cases htx : t x = x
  · refine ⟨t, ht, ?_⟩
    rw [← mul_assoc t, mul_swap_eq_swap_mul, htx, mul_assoc]
  · have he := swap_at ht htx
    have htx₂ : t (t x) = x := by
      calc t (t x) = swap x (t x) (t x) := congrArg (fun u : Perm α => u (t x)) he
           _ = x := swap_apply_right _ _
    have hne : g x ≠ t x := fun e => hf ((congrArg t e).trans htx₂)
    have hfix : t (g x) = g x :=
      (congrArg (fun u : Perm α => u (g x)) he).trans (swap_apply_of_ne_of_ne hg hne)
    let d := swap x (g x)
    refine ⟨d * t * d⁻¹, ?_, ?_⟩
    · exact ⟨d x, d (t x), d.injective.ne (fun h => htx h.symm),
        (congrArg (fun v : Perm α => d * v * d⁻¹) he).trans (swap_apply_apply d x (t x)).symm⟩
    · rw [hfix]
      change d * (t * g) = d * t * d⁻¹ * (d * g)
      simp [mul_assoc]

private theorem delete_word_bound {n : ℕ} {Q : CoxFactor} {ψ : Q.G ≃* Perm (Fin n)}
    (hψ : SG4BR.IsSymModel Q n ψ) (l : List (Perm (Fin n)))
    (hl : ∀ t ∈ l, t.IsSwap) (x : Fin n) (hx : l.prod x ≠ x) :
    transLength ψ (swap x (l.prod x) * l.prod) < l.length := by
  induction l with
  | nil => exact (hx rfl).elim
  | cons t ts ih =>
    have ht := hl t (by simp)
    have hts : ∀ u ∈ ts, IsSwap u := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    change t (ts.prod x) ≠ x at hx
    change transLength ψ (swap x (t (ts.prod x)) * (t * ts.prod)) < ts.length + 1
    by_cases hfix : ts.prod x = x
    · have htx : t x ≠ x := by rwa [hfix] at hx
      have ht' := swap_at ht htx
      have he : swap x (t (ts.prod x)) = t := by rw [hfix]; exact ht'.symm
      have hself : t * t = 1 := by
        calc t * t = swap x (t x) * swap x (t x) := congrArg (fun v : Perm (Fin n) => v * v) ht'
             _ = 1 := swap_mul_self _ _
      rw [he, ← mul_assoc, hself, one_mul]
      exact Nat.lt_succ_of_le (word_bound hψ ts hts)
    · obtain ⟨r, hr, he⟩ := delete_step ht x hfix hx
      rw [he]
      have h₁ := ih hts hfix
      have h₂ := mul_swap_bound hψ hr (swap x (ts.prod x) * ts.prod)
      omega

/-- Cutting a letter out of its nontrivial cycle decreases absolute length by one. -/
private theorem delete_length {n : ℕ} {Q : CoxFactor} {ψ : Q.G ≃* Perm (Fin n)}
    (hψ : SG4BR.IsSymModel Q n ψ) (σ : Perm (Fin n)) (x : Fin n) (hx : σ x ≠ x) :
    transLength ψ σ = transLength ψ (swap x (σ x) * σ) + 1 := by
  obtain ⟨l, hl, hr, hprod⟩ := F9.Carter.exists_list_reflLength Q.cs (ψ.symm σ)
  have he : (l.map ψ).prod = σ := by rw [← map_list_prod, hprod, ψ.apply_symm_apply]
  have hs : ∀ t ∈ l.map ψ, IsSwap t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact (reflection_iff_swap Q ψ hψ u).mp (hr u hu)
  have h₁ := delete_word_bound hψ (l.map ψ) hs x (by rwa [he])
  rw [he, List.length_map, hl] at h₁
  have h₂ := mul_swap_bound hψ (swap_isSwap_iff.mpr hx.symm) (swap x (σ x) * σ)
  rw [swap_mul_self_mul] at h₂
  exact Nat.le_antisymm h₂ h₁

private theorem disjoint_cycle_length {n : ℕ} {Q : CoxFactor} {ψ : Q.G ≃* Perm (Fin n)}
    (hψ : SG4BR.IsSymModel Q n ψ) (c g : Perm (Fin n)) (hc : c.IsCycle) (hd : c.Disjoint g) :
    transLength ψ (c * g) + 1 = transLength ψ g + c.support.card := by
  obtain ⟨x, hx⟩ := hc.nonempty_support
  have hcx := mem_support.mp hx
  have hgx := (hd x).resolve_left hcx
  have he : (c * g) x = c x := by simp only [mul_apply, hgx]
  have hlen := delete_length hψ (c * g) x (he ▸ hcx)
  rw [he, ← mul_assoc] at hlen
  by_cases hxx : c (c x) = x
  · have hswap := hc.eq_swap_of_apply_apply_eq_self hcx hxx
    have hcancel : swap x (c x) * c = 1 :=
      (congrArg (fun v : Perm (Fin n) => swap x (c x) * v) hswap).trans (swap_mul_self _ _)
    have hcard := card_support_eq_two.mpr (show c.IsSwap from ⟨x, c x, hcx.symm, hswap⟩)
    rw [hcancel, one_mul] at hlen
    omega
  · have hs := support_swap_mul_eq c x hxx
    have hsub : (swap x (c x) * c).support ⊆ c.support := hs ▸ Finset.sdiff_subset
    have ih := disjoint_cycle_length hψ (swap x (c x) * c) g (hc.swap_mul hcx hxx) (hd.mono hsub le_rfl)
    have hcard : (swap x (c x) * c).support.card + 1 = c.support.card := by
      rw [hs, Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one hx]
    omega
termination_by c.support.card
decreasing_by exact card_support_swap_mul hcx

theorem length_add_cycleType_card {n : ℕ} {Q : CoxFactor} {ψ : Q.G ≃* Perm (Fin n)}
    (hψ : SG4BR.IsSymModel Q n ψ) (σ : Perm (Fin n)) :
    transLength ψ σ + σ.cycleType.card = σ.support.card := by
  induction σ using cycle_induction_on with
  | base_one => simp [transLength, F9.Carter.reflLength_one]
  | base_cycles c hc =>
    have h := disjoint_cycle_length hψ c 1 hc (disjoint_one_right c)
    simpa [hc.cycleType, transLength, F9.Carter.reflLength_one] using h
  | induction_disjoint c g hd hc _ hg =>
    have h := disjoint_cycle_length hψ c g hc hd
    rw [hd.cycleType_mul, Multiset.card_add, hc.cycleType, Multiset.card_singleton, hd.card_support_mul]
    omega

/-- On the support of a cycle, every orbit of a given power has the order of that power. -/
private theorem cycle_power_part {α : Type*} [Fintype α] [DecidableEq α] {c : Perm α}
    (hc : c.IsCycle) (m : ℕ) {k : ℕ} (hk : k ∈ (c ^ m).cycleType) :
    k = orderOf (c ^ m) := by
  classical
  apply Nat.dvd_antisymm (dvd_of_mem_cycleType hk)
  rw [cycleType_def] at hk
  obtain ⟨d, hd, hdk⟩ := Multiset.mem_map.mp hk
  change d ∈ (c ^ m).cycleFactorsFinset at hd
  change d.support.card = k at hdk
  have hdcycle := (mem_cycleFactorsFinset_iff.mp hd).1
  obtain ⟨x, hx⟩ := hdcycle.nonempty_support
  have hcx := mem_support.mp (support_pow_le c m (mem_cycleFactorsFinset_support_le hd hx))
  have hpart := cycle_is_cycleOf hx hd
  have hfixed : ((c ^ m) ^ k) x = x := by
    rw [← cycleOf_pow_apply_self (c ^ m) x, ← hpart, ← hdk, ← hdcycle.orderOf, pow_orderOf_eq_one]
    rfl
  apply orderOf_dvd_of_pow_eq_one
  rw [← pow_mul]
  exact (hc.pow_eq_one_iff' hcx).2 (by rwa [pow_mul])

private theorem single_cycle_square {α : Type*} [Fintype α] [DecidableEq α] {c : Perm α}
    (hc : c.IsCycle) :
    (c ^ 2).support.card + (c.cycleType.filter Odd).card + 2 * (c.cycleType.filter Even).card =
      c.support.card + (c ^ 2).cycleType.card := by
  by_cases h₂ : c.support.card = 2
  · have hp : c ^ 2 = 1 := by rw [← h₂, ← hc.orderOf, pow_orderOf_eq_one]
    norm_num [hp, hc.cycleType, h₂, Multiset.filter_singleton]
  · have hgt : 2 < c.support.card := by have := hc.two_le_card_support; omega
    have hs := hc.support_pow_of_pos_of_lt_orderOf (n := 2) (by decide) (hc.orderOf ▸ hgt)
    by_cases he : Even c.support.card
    · have ho := Nat.not_odd_iff_even.mpr he
      have hdiv : 2 ∣ orderOf c := hc.orderOf ▸ even_iff_two_dvd.mp he
      have hord : orderOf (c ^ 2) = c.support.card / 2 := by
        rw [orderOf_pow_of_dvd (by decide) hdiv, hc.orderOf]
      have hr : (c ^ 2).cycleType =
          Multiset.replicate (c ^ 2).cycleType.card (orderOf (c ^ 2)) :=
        Multiset.eq_replicate_card.mpr fun _ hk => cycle_power_part hc 2 hk
      have hsum := (c ^ 2).sum_cycleType
      rw [hr, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, hs, hord] at hsum
      have hmul : 2 * (c.support.card / 2) = c.support.card := by
        have := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp he)
        omega
      have hcount := Nat.mul_right_cancel (by omega : 0 < c.support.card / 2) (hsum.trans hmul.symm)
      simp [hc.cycleType, hs, Multiset.filter_singleton, he, ho, hcount]
    · have ho := Nat.not_even_iff_odd.mp he
      have hcyc : (c ^ 2).IsCycle := hc.pow_iff.mpr (by simpa only [hc.orderOf, Nat.coprime_two_left] using ho)
      simp [hc.cycleType, hcyc.cycleType, hs, Multiset.filter_singleton, he, ho]

theorem square_cycle_count {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    (σ ^ 2).support.card + (σ.cycleType.filter Odd).card + 2 * (σ.cycleType.filter Even).card =
      σ.support.card + (σ ^ 2).cycleType.card := by
  induction σ using cycle_induction_on with
  | base_one => simp
  | base_cycles c hc => exact single_cycle_square hc
  | induction_disjoint c g hd _ hc hg =>
    have hd₂ := hd.pow_disjoint_pow 2 2
    rw [hd.commute.mul_pow, hd₂.card_support_mul, hd.cycleType_mul, hd.card_support_mul,
      hd₂.cycleType_mul]
    simp only [Multiset.filter_add, Multiset.card_add]
    omega

theorem nonreal_eq_cycle_count {n : ℕ} {Q : CoxFactor} {ψ : Q.G ≃* Perm (Fin n)}
    (hψ : SG4BR.IsSymModel Q n ψ) (σ : Perm (Fin n)) :
    (RHOP.nonreal Q (ψ.symm σ) : ℤ) = (n : ℤ) - SG4BR.lo σ - 2 * SG4BR.le σ := by
  have hs : σ.support.card ≤ n := by simpa using Finset.card_le_univ σ.support
  have hlen := length_add_cycleType_card hψ (σ ^ 2)
  have hsq := square_cycle_count σ
  have hspec : (transLength ψ (σ ^ 2) : ℤ) = RHOP.nonreal Q (ψ.symm σ) := by
    rw [pow_two]
    change (PRINTBR.reflLen Q.cs (ψ.symm (σ * σ)) : ℤ) = _
    rw [map_mul]
    exact (COR152.unitProof_C152.2.1 Q (ψ.symm σ)).2.1
  unfold SG4BR.lo SG4BR.le
  omega

end HXSG4BRAux

theorem SG4BR.unitProof_SG4BR : SG4BR.UNIT_SG4BR := by
  intro n _ Q ψ hψ
  exact ⟨HXSG4BRAux.nonreal_eq_cycle_count hψ, HXSG4BRAux.no_branch Q ψ hψ⟩
