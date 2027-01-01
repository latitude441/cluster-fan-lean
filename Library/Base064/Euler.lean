/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Xv
public import Library.Base059.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.Euler

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Helpers

/-- `R` is periodic on `Φ_{≥-1}`: -/
private theorem rphi_period (Q : CoxFactor) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ F16.aPos Q.cs, (F16.Rphi Q.chi)^[n] x = x := by
  have hb : Set.BijOn (F16.Rphi Q.chi) (F16.aPos Q.cs : Set (Q.B →₀ ℝ)) (F16.aPos Q.cs : Set (Q.B →₀ ℝ)) :=
    F44.Bridge.rphi_bijOn Q.cs Q.chi
  let e : Equiv.Perm (F16.aPos Q.cs : Set (Q.B →₀ ℝ)) := Set.BijOn.equiv _ hb
  have hfin : IsOfFinOrder e := isOfFinOrder_of_finite e
  have key : ∀ m : ℕ, ∀ y : (F16.aPos Q.cs : Set (Q.B →₀ ℝ)),
      (((e ^ m) y : (F16.aPos Q.cs : Set (Q.B →₀ ℝ))) : Q.B →₀ ℝ) = (F16.Rphi Q.chi)^[m] (y : Q.B →₀ ℝ) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [pow_succ, Equiv.Perm.mul_apply, ih (e y), Function.iterate_succ_apply]
      rfl
  refine ⟨orderOf e, hfin.orderOf_pos, ?_⟩
  intro x hx
  have h := key (orderOf e) ⟨x, hx⟩
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h
  exact h.symm

/-- "walk back along R to the first negative simple root": -/
private theorem stretch_exists (Q : CoxFactor) (a : Q.B →₀ ℝ) (ha : a ∈ F16.aPos Q.cs) (hpos : ∀ i, 0 ≤ a i) :
    ∃ (u : Q.B) (l : ℕ), 1 ≤ l ∧ l < (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2) ∧
      (F16.Rphi Q.chi)^[l] (-F16.simpleRoot u) = a := by
  classical
  obtain ⟨n, hn, hper⟩ := rphi_period Q
  obtain ⟨k, j, hk⟩ := (F49.rot_neg Q.cs Q.chi).1 a ha
  have hP : ∃ l, 1 ≤ l ∧ ∃ u, (F16.Rphi Q.chi)^[l] (-F16.simpleRoot u) = a := by
    have hkn : k + 1 ≤ n * (k + 1) := Nat.le_mul_of_pos_left _ hn
    refine ⟨n * (k + 1) - k, by omega, j, ?_⟩
    rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    have hpt : Function.IsPeriodicPt (F16.Rphi Q.chi) n a := hper a ha
    exact (hpt.mul_const (k + 1)).eq
  obtain ⟨hl1, u, hu⟩ := Nat.find_spec hP
  refine ⟨u, Nat.find hP, hl1, ?_, hu⟩
  have hret := F59.OppAux.orbit_ret Q u
  have h2 := F59.Orb.order_ge_two Q
  revert hret
  generalize hN : (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2) = N
  intro hret
  have hN1 : 1 ≤ N := by rw [← hN]; split_ifs <;> omega
  by_contra hge
  push_neg at hge
  rcases Nat.eq_or_lt_of_le hge with heq | hlt
  · rw [← heq, hret] at hu
    have h0 := hpos (F16.opp Q.cs Set.univ u)
    rw [← hu] at h0
    norm_num [F16.simpleRoot] at h0
  · apply Nat.find_min hP (m := Nat.find hP - N) (by omega)
    refine ⟨by omega, F16.opp Q.cs Set.univ u, ?_⟩
    rw [← hret, ← Function.iterate_add_apply, Nat.sub_add_cancel hge]
    exact hu

/-- On a stretch: -/
private theorem stretch_vec (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (u : Q.B) (l : ℕ)
    (hl1 : 1 ≤ l)
    (hlN : l < (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2)) :
    (F16.Rphi Q.chi)^[l] (-F16.simpleRoot u) =
      F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ (l - 1))
          ((1 / 2 : ℝ) • ω u) -
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true * Q.chi.prod false)
          (F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ (l - 1))
            ((1 / 2 : ℝ) • ω u)) := by
  rw [← (F59.orb_a Q ω hω u l hl1 hlN).2.2]
  exact (F44.Bridge.xv_sub Q.cs Q.chi _).symm

/-- `c` commutes with its powers in `σ`. -/
private theorem cox_pow_comm (Q : CoxFactor) (n : ℕ) (y : Q.B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true * Q.chi.prod false)
        (F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ n) y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ n)
        (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true * Q.chi.prod false) y) := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply,
    ← pow_succ', ← pow_succ]

private theorem form_half_weight (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (p : Q.B →₀ ℝ)
    (u : Q.B) :
    F16.CoxeterMatrix.geometricForm Q.M p ((1 / 2 : ℝ) • ω u) = (1 / 2 : ℝ) * p u := by
  rw [LinearMap.map_smul, F44.Orth.form_weight hω p u, smul_eq_mul]

/-- `a = R^i(-α_u)`, `b = R^k(-α_v)` on their stretches with `i ≤ k`, `a ≠ b`. -/
private theorem core (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (u v : Q.B) (i k : ℕ)
    (hi1 : 1 ≤ i)
    (hiN : i < (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2))
    (hkN : k < (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour v = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2))
    (hik : i ≤ k)
    (hab : (F16.Rphi Q.chi)^[i] (-F16.simpleRoot u) ≠ (F16.Rphi Q.chi)^[k] (-F16.simpleRoot v)) :
    F16.Compat Q.chi ((F16.Rphi Q.chi)^[i] (-F16.simpleRoot u)) ((F16.Rphi Q.chi)^[k] (-F16.simpleRoot v)) ↔
      0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.xv Q.chi ((F16.Rphi Q.chi)^[i] (-F16.simpleRoot u)))
          ((F16.Rphi Q.chi)^[k] (-F16.simpleRoot v)) ∧
        0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.xv Q.chi ((F16.Rphi Q.chi)^[k] (-F16.simpleRoot v)))
          ((F16.Rphi Q.chi)^[i] (-F16.simpleRoot u)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  have hnu := F59.OppAux.neg_simple_mem_aPos Q.cs u
  have hnv := F59.OppAux.neg_simple_mem_aPos Q.cs v
  -- compatibility: `R^{-i}` maps the pair to `(-α_u, R^d(-α_v))`
  have hcomp : F16.Compat Q.chi ((F16.Rphi Q.chi)^[i] (-F16.simpleRoot u))
      ((F16.Rphi Q.chi)^[i + d] (-F16.simpleRoot v)) ↔ ((F16.Rphi Q.chi)^[d] (-F16.simpleRoot v)) u = 0 := by
    rw [Function.iterate_add_apply,
      F59.OppAux.compat_Riter Q.cs Q.chi i hnu (F59.OppAux.Riter_mem Q.cs Q.chi hnv d)]
    exact F59.OppAux.compat_neg_simple Q.cs Q.chi u (F59.OppAux.Riter_mem Q.cs Q.chi hnv d)
  rw [hcomp]
  -- vectors
  have hxa := (F59.orb_a Q ω hω u i hi1 hiN).2.2
  have hxb := (F59.orb_a Q ω hω v (i + d) (by omega) hkN).2.2
  have hb := stretch_vec Q ω hω v (i + d) (by omega) hkN
  have ha := stretch_vec Q ω hω u i hi1 hiN
  rw [hxa, hxb]
  have hid : i + d - 1 = (i - 1) + d := by omega
  rw [hid, pow_add, F16.Glue.geometricRepresentation_mul_apply, cox_pow_comm, ← map_sub] at hb
  rw [cox_pow_comm, ← map_sub] at ha
  rw [hid, pow_add, F16.Glue.geometricRepresentation_mul_apply]
  rw [hb, ha, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation]
  -- `B(x_a, b) = ½ [R^{d+1}(-α_v)]_u ≥ 0`
  have hd1N : d + 1 < (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour v = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2) := by omega
  have hp1 := stretch_vec Q ω hω v (d + 1) (by omega) hd1N
  rw [Nat.add_sub_cancel] at hp1
  rw [← hp1, F16.Glue.geometricForm_comm, form_half_weight Q ω hω]
  have hp1pos := (F59.orb_a Q ω hω v (d + 1) (by omega) hd1N).2.1 u
  rcases d with _ | e
  · -- (b) `i = k`: compatible, both numbers `≥ 0`
    have hp2 := stretch_vec Q ω hω u 1 le_rfl (by omega)
    rw [Nat.sub_self, pow_zero, F16.Glue.geometricRepresentation_one_apply] at hp2
    rw [pow_zero, F16.Glue.geometricRepresentation_one_apply, ← hp2, F16.Glue.geometricForm_comm,
      form_half_weight Q ω hω]
    have hp2pos := (F59.orb_a Q ω hω u 1 le_rfl (by omega)).2.1 v
    have huv : u ≠ v := by
      rintro rfl
      exact hab rfl
    simp only [Function.iterate_zero, id_eq, Finsupp.neg_apply, F16.simpleRoot,
      Finsupp.single_apply, if_neg huv.symm, neg_zero]
    constructor
    · intro _
      exact ⟨mul_nonneg (by norm_num) hp1pos, mul_nonneg (by norm_num) hp2pos⟩
    · intro _; trivial
  · -- (a) `i < k`
    have heN : e + 1 < (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
        else if Q.chi.colour v = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2) := by omega
    have hp3 := stretch_vec Q ω hω v (e + 1) (by omega) heN
    rw [Nat.add_sub_cancel] at hp3
    have hp3pos := (F59.orb_a Q ω hω v (e + 1) (by omega) heN).2.1 u
    rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply]
    generalize hy : F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ e)
      ((1 / 2 : ℝ) • ω v) = y at hp3
    have hE : F16.CoxeterMatrix.geometricForm Q.M
        (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true * Q.chi.prod false) y)
        ((1 / 2 : ℝ) • ω u -
          F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true * Q.chi.prod false) ((1 / 2 : ℝ) • ω u)) =
        -((1 / 2 : ℝ) * ((F16.Rphi Q.chi)^[e + 1] (-F16.simpleRoot v)) u) := by
      rw [map_sub, F16.Glue.geometricForm_geometricRepresentation, hp3, ← form_half_weight Q ω hω,
        LinearMap.map_sub₂]
      ring
    rw [hE]
    constructor
    · intro h0
      rw [h0]
      constructor
      · positivity
      · simp
    · rintro ⟨_, h0⟩
      linarith

end Helpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- no named hypothesis. -/
theorem euler_compat (Q : CoxFactor) (a b : Q.B →₀ ℝ) (ha : a ∈ F16.aPos Q.cs) (hb : b ∈ F16.aPos Q.cs)
    (hapos : ∀ i, 0 ≤ a i) (hbpos : ∀ i, 0 ≤ b i) (hab : a ≠ b) :
    ({a, b} : Finset (Q.B →₀ ℝ)) ∈ F16.gammaC Q.chi ↔
      0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.xv Q.chi a) b ∧
        0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.xv Q.chi b) a := by
  obtain ⟨ω, hω⟩ := F59.BaseApi.exists_isFundWt Q.cs
  have hmem : ({a, b} : Finset (Q.B →₀ ℝ)) ∈ F16.gammaC Q.chi ↔ F16.Compat Q.chi a b := by
    classical
    unfold F16.gammaC
    rw [Finset.filter_congr_decidable, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      exact h.2 a (Finset.mem_insert_self a {b}) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab
    · intro h
      have h' := (F59.OppAux.compat_symm Q.cs Q.chi ha hb).1 h
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact h
        · exact h'
        · exact absurd rfl hxy
  rw [hmem]
  obtain ⟨u, i, hi1, hiN, rfl⟩ := stretch_exists Q a ha hapos
  obtain ⟨v, k, hk1, hkN, rfl⟩ := stretch_exists Q b hb hbpos
  rcases le_total i k with hik | hki
  · exact core Q ω hω u v i k hi1 hiN hkN hik hab
  · rw [F59.OppAux.compat_symm Q.cs Q.chi ha hb, and_comm]
    exact core Q ω hω v u k i hk1 hkN hiN hki (Ne.symm hab)

end Exports

end F64.Euler
