/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.Defs
public import Library.Base007.Bridge
public import Library.Base002.CoxParabolicPort
public import Library.Base002.CoxParabolicExchange

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7.DC

open DoubleCoset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Auxiliary statement. -/
theorem isMinRepLeft_iff (cs : CoxeterSystem M W) (J : Set B) (u : W) :
    IsMinRepLeft cs J u ↔ ∀ i ∈ J, ¬ cs.IsLeftDescent u i := by
  rw [F7.Bridge.isMinRepLeft_iff_inv, F7.Bridge.isMinRep_iff_port,
    F2.CoxParabolic.isMinimalCosetRep_iff]
  constructor
  · intro h i hi hd
    apply h i hi
    rw [← cs.isLeftDescent_inv_iff, inv_inv]
    exact hd
  · intro h i hi hd
    apply h i hi
    rw [← inv_inv u, cs.isLeftDescent_inv_iff]
    exact hd

/-- Auxiliary statement. -/
theorem isMinRep_iff (cs : CoxeterSystem M W) (K : Set B) (u : W) :
    IsMinRep cs K u ↔ ∀ i ∈ K, ¬ cs.IsRightDescent u i :=
  F2.CoxParabolic.isMinimalCosetRep_iff cs

/-- if `e` is minimal in `e W_K` and `s` is
simple, then `s e` is minimal in `s e W_K`, or `s e = e s_t` for some `t ∈ K`. -/
theorem deodhar (cs : CoxeterSystem M W) (K : Set B) (e : W) (he : IsMinRep cs K e) (i : B) :
    IsMinRep cs K (cs.simple i * e) ∨ ∃ t ∈ K, cs.simple i * e = e * cs.simple t := by
  by_cases hmin : IsMinRep cs K (cs.simple i * e)
  · exact Or.inl hmin
  right
  rw [isMinRep_iff] at hmin he
  push Not at hmin
  obtain ⟨t, htK, htd⟩ := hmin
  have het : ¬ cs.IsRightDescent e t := he t htK
  rw [cs.not_isRightDescent_iff] at het
  have hset : cs.length (cs.simple i * e * cs.simple t) + 1 = cs.length (cs.simple i * e) :=
    cs.isRightDescent_iff.mp htd
  -- `ℓ (e s_t) ≤ ℓ (s_i e s_t) + 1`
  have hle : cs.length (e * cs.simple t) ≤ cs.length (cs.simple i * e * cs.simple t) + 1 := by
    have h1 : e * cs.simple t = cs.simple i * (cs.simple i * e * cs.simple t) := by
      rw [mul_assoc, cs.simple_mul_simple_cancel_left]
    rw [h1]
    calc cs.length (cs.simple i * (cs.simple i * e * cs.simple t))
        ≤ cs.length (cs.simple i) + cs.length (cs.simple i * e * cs.simple t) := cs.length_mul_le _ _
      _ = cs.length (cs.simple i * e * cs.simple t) + 1 := by rw [cs.length_simple]; ring
  rcases cs.length_simple_mul e i with hup | hdown
  · -- `ℓ (s_i e) = ℓ e + 1`: the exchange condition on the reduced word `i :: ω`.
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced e
    have hred : cs.IsReduced (i :: ω) := by
      show cs.length (cs.wordProd (i :: ω)) = (i :: ω).length
      rw [cs.wordProd_cons, hup, hω.eq, List.length_cons]
    have hd : cs.IsRightDescent (cs.wordProd (i :: ω)) t := by
      rw [cs.wordProd_cons]; exact htd
    obtain ⟨j, hj, hje, -⟩ := F2.CoxParabolic.exchangeCondition_right cs hred hd
    rw [cs.wordProd_cons] at hje
    cases j with
    | zero =>
      rw [List.eraseIdx_cons_zero] at hje
      refine ⟨t, htK, ?_⟩
      rw [← cs.simple_mul_simple_cancel_right (w := cs.simple i * cs.wordProd ω) t, hje]
    | succ j' =>
      exfalso
      rw [List.eraseIdx_cons_succ, cs.wordProd_cons] at hje
      have hj' : j' < ω.length := by simp only [List.length_cons] at hj; omega
      have h2 : cs.wordProd ω * cs.simple t = cs.wordProd (ω.eraseIdx j') := by
        have h3 := congrArg (fun w => cs.simple i * w) hje
        simp only [← mul_assoc, cs.simple_mul_simple_self, one_mul] at h3
        exact h3
      have h4 : cs.length (cs.wordProd (ω.eraseIdx j')) ≤ ω.length - 1 := by
        have := cs.length_wordProd_le (ω.eraseIdx j')
        rw [List.length_eraseIdx_of_lt hj'] at this
        exact this
      rw [← h2] at h4
      rw [hω.eq] at het
      omega
  · -- `ℓ (s_i e) + 1 = ℓ e`: then `t` would be a right descent of `e`.
    exfalso
    omega

/-- Deodhar iterated along a `J`-word (stated for the word). -/
theorem exists_mul_isMinRep_word (cs : CoxeterSystem M W) (J K : Set B) (e : W) (he : IsMinRep cs K e)
    (ω : List B) (hω : ∀ i ∈ ω, i ∈ J) :
    ∃ c ∈ parabolic cs J, IsMinRep cs K (c * e) ∧
      (cs.wordProd ω * e)⁻¹ * (c * e) ∈ parabolic cs K := by
  induction ω with
  | nil =>
    refine ⟨1, Subgroup.one_mem _, by rw [one_mul]; exact he, ?_⟩
    rw [cs.wordProd_nil, one_mul, inv_mul_cancel]
    exact Subgroup.one_mem _
  | cons i ω ih =>
    have hiJ : i ∈ J := hω i List.mem_cons_self
    obtain ⟨c', hc'J, hc'K, hc'mem⟩ := ih (fun j hj => hω j (List.mem_cons_of_mem i hj))
    have hsJ : cs.simple i ∈ parabolic cs J := F2.CoxParabolic.simple_mem_parabolic cs hiJ
    rcases deodhar cs K (c' * e) hc'K i with hmin | ⟨t, htK, hte⟩
    · refine ⟨cs.simple i * c', Subgroup.mul_mem _ hsJ hc'J, by rw [mul_assoc]; exact hmin, ?_⟩
      have heq : (cs.wordProd (i :: ω) * e)⁻¹ * (cs.simple i * c' * e) =
          (cs.wordProd ω * e)⁻¹ * (c' * e) := by
        rw [cs.wordProd_cons]; group
      rw [heq]; exact hc'mem
    · refine ⟨c', hc'J, hc'K, ?_⟩
      have htmem : cs.simple t ∈ parabolic cs K := F2.CoxParabolic.simple_mem_parabolic cs htK
      have heq : (cs.wordProd (i :: ω) * e)⁻¹ * (c' * e) =
          ((cs.wordProd ω * e)⁻¹ * (c' * e)) * cs.simple t := by
        rw [cs.wordProd_cons, mul_inv_rev, mul_inv_rev, cs.inv_simple, mul_assoc, mul_assoc,
          mul_assoc, hte]
        group
      rw [heq]
      exact Subgroup.mul_mem _ hc'mem htmem

/-- Deodhar iterated along a `J`-word: for `a ∈ W_J` and `e` minimal in `e W_K` there is
`c ∈ W_J` with `c e` minimal in `c e W_K` and `c e ∈ a e W_K`. -/
theorem exists_mul_isMinRep (cs : CoxeterSystem M W) (J K : Set B) (e : W) (he : IsMinRep cs K e)
    (a : W) (ha : a ∈ parabolic cs J) :
    ∃ c ∈ parabolic cs J, IsMinRep cs K (c * e) ∧ (a * e)⁻¹ * (c * e) ∈ parabolic cs K := by
  obtain ⟨ω, hωJ, rfl⟩ := F2.CoxParabolic.exists_wordProd_eq_of_mem_parabolic cs ha
  exact exists_mul_isMinRep_word cs J K e he ω hωJ

theorem exists_mul_minRepLeft' (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    ∃ a ∈ parabolic cs J, ∃ x' : W, x = a * x' ∧ IsMinRepLeft cs J x' ∧
      cs.length x = cs.length a + cs.length x' := by
  obtain ⟨⟨a, x'⟩, ⟨ha, hx', hx⟩, -⟩ := F2.CoxParabolic.existsUnique_mem_parabolic_mul cs J x
  refine ⟨a, ha, x', hx, (isMinRepLeft_iff cs J x').mpr hx', ?_⟩
  rw [hx]
  exact F2.CoxParabolic.length_mul_of_forall_not_isLeftDescent cs ha hx'

theorem minDoubleRep_length_le' (cs : CoxeterSystem M W) (J K : Set B) (d : W)
    (hd : IsMinDoubleRep cs J K d) :
    ∀ z ∈ doubleCoset d (parabolic cs J : Set W) (parabolic cs K : Set W),
      cs.length d ≤ cs.length z ∧ (cs.length z = cs.length d → z = d) := by
  intro z hz
  obtain ⟨hdJ, hdK⟩ := hd
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hz
  rw [SetLike.mem_coe] at ha hb
  obtain ⟨c, hcJ, hcK, hcmem⟩ := exists_mul_isMinRep cs J K d hdK a ha
  set v : W := (c * d)⁻¹ * (a * d * b) with hv_def
  have hvK : v ∈ parabolic cs K := by
    have heq : v = ((a * d)⁻¹ * (c * d))⁻¹ * b := by rw [hv_def]; group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hcmem) hb
  have hz' : a * d * b = c * d * v := by rw [hv_def]; group
  have hl1 : cs.length (c * d * v) = cs.length (c * d) + cs.length v :=
    F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hcK hvK
  have hl2 : cs.length (c * d) = cs.length c + cs.length d :=
    F2.CoxParabolic.length_mul_of_forall_not_isLeftDescent cs hcJ ((isMinRepLeft_iff cs J d).mp hdJ)
  rw [hz', hl1, hl2]
  refine ⟨by omega, fun hlen => ?_⟩
  have hc0 : cs.length c = 0 := by omega
  have hv0 : cs.length v = 0 := by omega
  rw [cs.length_eq_zero_iff] at hc0 hv0
  rw [hc0, hv0, one_mul, mul_one]

/-- an element `u` minimal in `W_J u` factors as `u = e b` with `e ∈ ^J W^K`, `b ∈ W_K`. -/
theorem exists_minDoubleRep_mul (cs : CoxeterSystem M W) (J K : Set B) (u : W)
    (hu : IsMinRepLeft cs J u) :
    ∃ e b : W, IsMinDoubleRep cs J K e ∧ b ∈ parabolic cs K ∧ u = e * b := by
  obtain ⟨⟨e, b⟩, ⟨he, hb, hue⟩, -⟩ := F2.CoxParabolic.existsUnique_isMinimalCosetRep_mul cs K u
  refine ⟨e, b, ⟨?_, he⟩, hb, hue⟩
  have hl : cs.length u = cs.length e + cs.length b := by
    rw [hue]; exact F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs he hb
  intro v hv
  have h1 : cs.length u ≤ cs.length (v * u) := hu v hv
  have h2 : cs.length (v * u) ≤ cs.length (v * e) + cs.length b := by
    rw [hue, ← mul_assoc]; exact cs.length_mul_le _ _
  omega

theorem doubleCoset_existsUnique_minDoubleRep' (cs : CoxeterSystem M W) (J K : Set B) (x : W) :
    ∃! d : W, d ∈ doubleCoset x (parabolic cs J : Set W) (parabolic cs K : Set W) ∧
      IsMinDoubleRep cs J K d := by
  obtain ⟨a, ha, u, hxu, hu, -⟩ := exists_mul_minRepLeft' cs J x
  obtain ⟨e, b, he, hb, hue⟩ := exists_minDoubleRep_mul cs J K u hu
  refine ⟨e, ⟨?_, he⟩, ?_⟩
  · refine mem_doubleCoset.mpr ⟨a⁻¹, Subgroup.inv_mem _ ha, b⁻¹, Subgroup.inv_mem _ hb, ?_⟩
    rw [hxu, hue]; group
  · rintro d ⟨hdx, hd⟩
    have hex : e ∈ doubleCoset x (parabolic cs J : Set W) (parabolic cs K : Set W) :=
      mem_doubleCoset.mpr ⟨a⁻¹, Subgroup.inv_mem _ ha, b⁻¹, Subgroup.inv_mem _ hb, by
        rw [hxu, hue]; group⟩
    have hDd : doubleCoset d (parabolic cs J : Set W) (parabolic cs K : Set W) =
        doubleCoset x (parabolic cs J : Set W) (parabolic cs K : Set W) := doubleCoset_eq_of_mem hdx
    have hDe : doubleCoset e (parabolic cs J : Set W) (parabolic cs K : Set W) =
        doubleCoset x (parabolic cs J : Set W) (parabolic cs K : Set W) := doubleCoset_eq_of_mem hex
    have hed : e ∈ doubleCoset d (parabolic cs J : Set W) (parabolic cs K : Set W) := by
      rw [hDd, ← hDe]; exact mem_doubleCoset_self _ _ e
    have hde : d ∈ doubleCoset e (parabolic cs J : Set W) (parabolic cs K : Set W) := by
      rw [hDe, ← hDd]; exact mem_doubleCoset_self _ _ d
    obtain ⟨h1, h1'⟩ := minDoubleRep_length_le' cs J K d hd e hed
    obtain ⟨h2, -⟩ := minDoubleRep_length_le' cs J K e he d hde
    exact (h1' (le_antisymm h2 h1)).symm

theorem mul_mem_of_doubleCoset_eq' (cs : CoxeterSystem M W) (J K : Set B) (u u' : W)
    (hu : IsMinRepLeft cs J u) (hu' : IsMinRepLeft cs J u')
    (h : doubleCoset u (parabolic cs J : Set W) (parabolic cs K : Set W) =
      doubleCoset u' (parabolic cs J : Set W) (parabolic cs K : Set W)) :
    u⁻¹ * u' ∈ parabolic cs K := by
  obtain ⟨e, b, he, hb, hue⟩ := exists_minDoubleRep_mul cs J K u hu
  obtain ⟨e', b', he', hb', hue'⟩ := exists_minDoubleRep_mul cs J K u' hu'
  have hmem : e ∈ doubleCoset u (parabolic cs J : Set W) (parabolic cs K : Set W) :=
    mem_doubleCoset.mpr ⟨1, Subgroup.one_mem _, b⁻¹, Subgroup.inv_mem _ hb, by rw [hue]; group⟩
  have hmem' : e' ∈ doubleCoset u (parabolic cs J : Set W) (parabolic cs K : Set W) := by
    rw [h]
    exact mem_doubleCoset.mpr ⟨1, Subgroup.one_mem _, b'⁻¹, Subgroup.inv_mem _ hb', by rw [hue']; group⟩
  have hee : e = e' :=
    (doubleCoset_existsUnique_minDoubleRep' cs J K u).unique ⟨hmem, he⟩ ⟨hmem', he'⟩
  have heq : u⁻¹ * u' = b⁻¹ * b' := by rw [hue, hue', hee]; group
  rw [heq]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hb) hb'

end F7.DC
