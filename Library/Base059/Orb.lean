/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base016.Glue
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base044.Orth
public import Library.Base041.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.Orb

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem lev_unique (Q : CoxFactor) (hL : F44.LevelsL1 Q.chi) {a : Q.B →₀ ℝ} {i j : ℕ}
    (hi : i ≤ Q.chi.order + 1) (hj : j ≤ Q.chi.order + 1) (hai : a ∈ F16.lev Q.chi i)
    (haj : a ∈ F16.lev Q.chi j) : i = j := by
  have ha : a ∈ F16.aPos Q.cs := hL.1 i hi hai
  obtain ⟨k, _, hk⟩ := hL.2.1 a ha
  exact (hk i ⟨hi, hai⟩).trans (hk j ⟨hj, haj⟩).symm

/-- below the top two levels `R a = σ(c) a` (the third branch of `Rphi`). -/
theorem rphi_eq_cox (Q : CoxFactor) (hL : F44.LevelsL1 Q.chi) {a : Q.B →₀ ℝ} {i : ℕ}
    (hi : i ≤ Q.chi.order + 1) (hih : i ≠ Q.chi.order) (hih1 : i ≠ Q.chi.order + 1)
    (ha : a ∈ F16.lev Q.chi i) :
    F16.Rphi Q.chi a = F16.CoxeterSystem.geometricRepresentation Q.cs
      (Q.chi.prod true * Q.chi.prod false) a := by
  obtain ⟨h0, h1⟩ := F44.top_levels Q.cs Q.chi hL
  have n1 : ¬ ∃ j, Q.chi.colour j = false ∧ a = F16.simpleRoot j := by
    rintro ⟨j, hj, rfl⟩
    have hmem : F16.simpleRoot j ∈ F16.lev Q.chi Q.chi.order := by rw [h0]; exact ⟨j, hj, rfl⟩
    exact hih (lev_unique Q hL hi (Nat.le_succ _) ha hmem)
  have n2 : ¬ ∃ j, Q.chi.colour j = true ∧ a = -F16.simpleRoot j := by
    rintro ⟨j, hj, rfl⟩
    have hmem : -F16.simpleRoot j ∈ F16.lev Q.chi (Q.chi.order + 1) := by
      rw [h1]; exact ⟨j, hj, rfl⟩
    exact hih1 (lev_unique Q hL hi le_rfl ha hmem)
  unfold F16.Rphi
  simp only [n1, n2, ↓reduceIte]

/-- `R` takes level `i` into level `i + 2` while `i + 2 ≤ h + 1`. -/
theorem lev_step (Q : CoxFactor) (hL : F44.LevelsL1 Q.chi) {a : Q.B →₀ ℝ} {i : ℕ}
    (hi : i + 2 < Q.chi.order + 2) (ha : a ∈ F16.lev Q.chi i) :
    F16.Rphi Q.chi a ∈ F16.lev Q.chi (i + 2) := by
  have h := hL.2.2 i (by omega)
  rw [Nat.mod_eq_of_lt hi] at h
  rw [← h]
  exact Set.mem_image_of_mem _ ha

/-- a vector in a level `1 ≤ i ≤ h` is a positive root (not a negative simple root). -/
theorem lev_pos (Q : CoxFactor) (hL : F44.LevelsL1 Q.chi) {a : Q.B →₀ ℝ} {i : ℕ}
    (hi1 : 1 ≤ i) (hih : i ≤ Q.chi.order) (ha : a ∈ F16.lev Q.chi i) :
    a ∈ F16.aPos Q.cs ∧ F16.IsNonneg a := by
  obtain ⟨_, h1⟩ := F44.top_levels Q.cs Q.chi hL
  have hmem : a ∈ F16.aPos Q.cs := hL.1 i (by omega) ha
  refine ⟨hmem, ?_⟩
  rcases (F16.mem_aPos Q.cs a).1 hmem with hpos | ⟨j, hj⟩
  · exact hpos.2
  · exfalso
    cases hc : Q.chi.colour j
    · have hm : a ∈ F16.lev Q.chi 0 := (F44.Bridge.mem_lev_zero Q.chi a).2 ⟨j, hc, hj⟩
      have := lev_unique Q hL (by omega) (Nat.zero_le _) ha hm
      omega
    · have hm : a ∈ F16.lev Q.chi (Q.chi.order + 1) := by rw [h1]; exact ⟨j, hc, hj⟩
      have := lev_unique Q hL (by omega) le_rfl ha hm
      omega

/-- `h ≥ 2` (`c ≠ 1`: otherwise `x - c x = a` forces `a = 0`). -/
theorem order_ge_two (Q : CoxFactor) : 2 ≤ Q.chi.order := by
  have hne : Q.chi.prod true * Q.chi.prod false ≠ 1 := by
    intro h1
    obtain ⟨u⟩ := Q.irr.1
    have h2 := F44.Bridge.xv_sub Q.cs Q.chi (F16.simpleRoot u)
    rw [h1, F16.Glue.geometricRepresentation_one_apply, sub_self] at h2
    exact F16.Glue.simpleRoot_ne_zero u h2.symm
  have hpos : 0 < orderOf (Q.chi.prod true * Q.chi.prod false) := orderOf_pos _
  have hne1 : orderOf (Q.chi.prod true * Q.chi.prod false) ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
  show 2 ≤ orderOf (Q.chi.prod true * Q.chi.prod false)
  omega

/-- the iteration.  From a vector `a₁` in level `ℓ₁` with `x_{a₁} = v`: `R^k a₁` lies in level `ℓ₁ + 2 k`
and `x_{R^k a₁} = σ(c^k) v`, as long as `ℓ₁ + 2 k ≤ h`. -/
theorem iter_core (Q : CoxFactor) (hL : F44.LevelsL1 Q.chi) (v a₁ : Q.B →₀ ℝ) (ℓ₁ : ℕ)
    (ha₁ : a₁ ∈ F16.lev Q.chi ℓ₁) (hx : F16.xv Q.chi a₁ = v) :
    ∀ k : ℕ, ℓ₁ + 2 * k ≤ Q.chi.order →
      (F16.Rphi Q.chi)^[k] a₁ ∈ F16.lev Q.chi (ℓ₁ + 2 * k) ∧
        F16.xv Q.chi ((F16.Rphi Q.chi)^[k] a₁) =
          F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ k) v := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simpa using ha₁, ?_⟩
    rw [Function.iterate_zero, id_eq, pow_zero, F16.Glue.geometricRepresentation_one_apply]
    exact hx
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hstep := rphi_eq_cox Q hL (i := ℓ₁ + 2 * k) (by omega) (by omega) (by omega) ih1
    have hlev := lev_step Q hL (i := ℓ₁ + 2 * k) (by omega) ih1
    have e : ℓ₁ + 2 * (k + 1) = ℓ₁ + 2 * k + 2 := by omega
    rw [Function.iterate_succ_apply', e]
    refine ⟨hlev, ?_⟩
    rw [hstep, BaseApi.xv_cox Q.cs Q.chi, ih2, ← F16.Glue.geometricRepresentation_mul_apply, ← pow_succ']

/-- white start.  `R(-α_u)` lies in level 2 and `x_{R(-α_u)} = (1/2) ω_u` (`u` white, `h ≥ 2`). -/
theorem base_white (Q : CoxFactor) (hL : F44.LevelsL1 Q.chi) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω)
    {u : Q.B} (hu : Q.chi.colour u = false) (h2 : 2 ≤ Q.chi.order) :
    F16.Rphi Q.chi (-F16.simpleRoot u) ∈ F16.lev Q.chi 2 ∧
      F16.xv Q.chi (F16.Rphi Q.chi (-F16.simpleRoot u)) = (1 / 2 : ℝ) • ω u := by
  have h0 : -F16.simpleRoot u ∈ F16.lev Q.chi 0 := (F44.Bridge.mem_lev_zero Q.chi _).2 ⟨u, hu, rfl⟩
  refine ⟨lev_step Q hL (i := 0) (by omega) h0, ?_⟩
  rw [rphi_eq_cox Q hL (i := 0) (by omega) (by omega) (by omega) h0, BaseApi.xv_cox Q.cs Q.chi]
  have hW2 := (F41.xv_simpleRoot Q.cs (⟨Q.chi.colour, Q.chi.comm⟩ : F41.Bicolouring Q.cs) ω hω).2 u hu
  have hx : F16.xv Q.chi (-F16.simpleRoot u) =
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) ((1 / 2 : ℝ) • ω u) := hW2.2.2
  rw [hx, ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc,
    F44.Bridge.prod_mul_self Q.cs Q.chi false, mul_one, map_smul,
    F44.Orth.prod_weight_ne Q.cs Q.chi hω (b := true) (i := u) (by rw [hu]; decide)]

/-- black start.  `R(-α_u) = α_u` lies in level 1 and `x_{α_u} = (1/2) ω_u` (`u` black). -/
theorem base_black (Q : CoxFactor) (hL : F44.LevelsL1 Q.chi) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω)
    {u : Q.B} (hu : Q.chi.colour u = true) :
    F16.Rphi Q.chi (-F16.simpleRoot u) ∈ F16.lev Q.chi 1 ∧
      F16.xv Q.chi (F16.Rphi Q.chi (-F16.simpleRoot u)) = (1 / 2 : ℝ) • ω u := by
  obtain ⟨h0, h1⟩ := F44.top_levels Q.cs Q.chi hL
  have hR : F16.Rphi Q.chi (-F16.simpleRoot u) = F16.simpleRoot u := by
    have hm : -F16.simpleRoot u ∈ F16.lev Q.chi (Q.chi.order + 1) := by rw [h1]; exact ⟨u, hu, rfl⟩
    have n1 : ¬ ∃ j, Q.chi.colour j = false ∧ -F16.simpleRoot u = F16.simpleRoot j := by
      rintro ⟨j, hj, hj'⟩
      have hm' : -F16.simpleRoot u ∈ F16.lev Q.chi Q.chi.order := by rw [h0]; exact ⟨j, hj, hj'⟩
      have := lev_unique Q hL le_rfl (Nat.le_succ _) hm hm'
      omega
    have p2 : ∃ j, Q.chi.colour j = true ∧ -F16.simpleRoot u = -F16.simpleRoot j := ⟨u, hu, rfl⟩
    unfold F16.Rphi
    simp only [n1, p2, ↓reduceIte, neg_neg]
  rw [hR]
  refine ⟨(F44.Bridge.mem_lev_one Q.chi _).2 ⟨u, hu, rfl⟩, ?_⟩
  exact ((F41.xv_simpleRoot Q.cs (⟨Q.chi.colour, Q.chi.comm⟩ : F41.Bicolouring Q.cs) ω hω).1 u hu).1

/-- `R α_w = -α_w` for `w` white. -/
theorem rphi_white (Q : CoxFactor) {w : Q.B} (hw : Q.chi.colour w = false) :
    F16.Rphi Q.chi (F16.simpleRoot w) = -F16.simpleRoot w := by
  have p1 : ∃ j, Q.chi.colour j = false ∧ F16.simpleRoot w = F16.simpleRoot j := ⟨w, hw, rfl⟩
  unfold F16.Rphi
  simp only [p1, ↓reduceIte]

/-- the type step.
apply `σ(w₀ w'⁻¹)` and use `σ(w₀) ω_v = -ω_{ι v}` and the uniqueness of the type. -/
theorem type_neg (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) {u v : Q.B} {w w' : Q.G}
    (h : F16.CoxeterSystem.geometricRepresentation Q.cs w ((1 / 2 : ℝ) • ω u) =
      -F16.CoxeterSystem.geometricRepresentation Q.cs w' ((1 / 2 : ℝ) • ω v)) :
    u = F16.opp Q.cs Set.univ v := by
  obtain ⟨g, hg⟩ : ∃ g : Q.G, g = F16.longest Q.cs Set.univ * w'⁻¹ := ⟨_, rfl⟩
  have e1 : g * w' = F16.longest Q.cs Set.univ := by rw [hg, mul_assoc, inv_mul_cancel, mul_one]
  have key : F16.CoxeterSystem.geometricRepresentation Q.cs (g * w) ((1 / 2 : ℝ) • ω u) =
      (1 / 2 : ℝ) • ω (F16.opp Q.cs Set.univ v) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, h, map_neg, ← F16.Glue.geometricRepresentation_mul_apply,
      e1, map_smul, BaseApi.longest_fundWt Q.cs hω, smul_neg, neg_neg]
  exact (BaseApi.fundWt_type_unique Q.cs hω (by norm_num) (by norm_num) key).1

/-- if h is odd, N_u = (h+1)/2 for u white and (h+3)/2 for
u black.  R^l(-alpha_u) is a positive root with x = c^{l-1} om_u for 1 <= l < N_u"; for every finite irreducible `W`, either colouring and every node `u`, `R^l(-α_u)` is a positive root with
`x = σ(c^{l-1}) ((1/2) ω_u)` for `1 ≤ l < N_u`. `N_u` is the first `l ≥ 1` with
`R^l(-α_u) ∈ -Π`. -/
theorem orb_a (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (u : Q.B) (l : ℕ) (hl1 : 1 ≤ l)
    (hlN : l < (if Q.chi.order % 2 = 0 then (Q.chi.order + 2) / 2
      else if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2)) :
    (F16.Rphi Q.chi)^[l] (-F16.simpleRoot u) ∈ F16.aPos Q.cs ∧
      F16.IsNonneg ((F16.Rphi Q.chi)^[l] (-F16.simpleRoot u)) ∧
      F16.xv Q.chi ((F16.Rphi Q.chi)^[l] (-F16.simpleRoot u)) =
        F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ (l - 1))
          ((1 / 2 : ℝ) • ω u) := by
  have hL := F44.levels_L1 Q
  have h2 := order_ge_two Q
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [Function.iterate_succ_apply, Nat.add_sub_cancel]
  by_cases hc : Q.chi.colour u = false
  · have hk : 2 + 2 * k ≤ Q.chi.order := by
      split_ifs at hlN <;> omega
    obtain ⟨hl2, hx⟩ := base_white Q hL ω hω hc h2
    obtain ⟨hlev, hxk⟩ := iter_core Q hL _ _ 2 hl2 hx k hk
    obtain ⟨hp1, hp2⟩ := lev_pos Q hL (by omega) (by omega) hlev
    exact ⟨hp1, hp2, hxk⟩
  · have hc' : Q.chi.colour u = true := by simpa using hc
    have hk : 1 + 2 * k ≤ Q.chi.order := by
      split_ifs at hlN <;> omega
    obtain ⟨hl1', hx⟩ := base_black Q hL ω hω hc'
    obtain ⟨hlev, hxk⟩ := iter_core Q hL _ _ 1 hl1' hx k hk
    obtain ⟨hp1, hp2⟩ := lev_pos Q hL (by omega) (by omega) hlev
    exact ⟨hp1, hp2, hxk⟩

/-- for every finite irreducible `W` with odd `h` and either colouring, `R^{N_u}(-α_u) = -α_{θ_op u}`. -/
theorem orb_b_odd (Q : CoxFactor) (hodd : Q.chi.order % 2 = 1) (u : Q.B) :
    (F16.Rphi Q.chi)^[if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2]
        (-F16.simpleRoot u) = -F16.simpleRoot (F16.opp Q.cs Set.univ u) := by
  obtain ⟨ω, hω⟩ := BaseApi.exists_isFundWt Q.cs
  have hL := F44.levels_L1 Q
  have h2 := order_ge_two Q
  obtain ⟨htop0, htop1⟩ := F44.top_levels Q.cs Q.chi hL
  by_cases hc : Q.chi.colour u = false
  · -- `u` white: `h = 2 m + 3`, `N = (h + 1)/2 = m + 2`; `R^m (R (-α_u))` is at level `h - 1`
    obtain ⟨m, hm⟩ : ∃ m, Q.chi.order = 2 * m + 3 := ⟨(Q.chi.order - 3) / 2, by omega⟩
    have hN : (if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2) = m + 2 := by
      split_ifs
      omega
    rw [hN]
    obtain ⟨hl2, hx⟩ := base_white Q hL ω hω hc h2
    obtain ⟨hlev, hxk⟩ := iter_core Q hL _ _ 2 hl2 hx m (by omega)
    have hR : (F16.Rphi Q.chi)^[m + 2] (-F16.simpleRoot u) =
        F16.Rphi Q.chi ((F16.Rphi Q.chi)^[m] (F16.Rphi Q.chi (-F16.simpleRoot u))) := by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hstep := rphi_eq_cox Q hL (i := 2 + 2 * m) (by omega) (by omega) (by omega) hlev
    have hup := lev_step Q hL (i := 2 + 2 * m) (by omega) hlev
    have e : 2 + 2 * m + 2 = Q.chi.order + 1 := by omega
    rw [e, htop1] at hup
    obtain ⟨u', hu', hRa⟩ := hup
    have hx' : F16.xv Q.chi (F16.Rphi Q.chi ((F16.Rphi Q.chi)^[m] (F16.Rphi Q.chi (-F16.simpleRoot u)))) =
        F16.CoxeterSystem.geometricRepresentation Q.cs ((Q.chi.prod true * Q.chi.prod false) ^ (m + 1))
          ((1 / 2 : ℝ) • ω u) := by
      rw [hstep, BaseApi.xv_cox Q.cs Q.chi, hxk, ← F16.Glue.geometricRepresentation_mul_apply, ← pow_succ']
    have hxneg : F16.xv Q.chi (-F16.simpleRoot u') = -((1 / 2 : ℝ) • ω u') :=
      ((F41.xv_simpleRoot Q.cs (⟨Q.chi.colour, Q.chi.comm⟩ : F41.Bicolouring Q.cs) ω hω).1 u' hu').2
    have hty : u = F16.opp Q.cs Set.univ u' := by
      apply type_neg Q ω hω (w := (Q.chi.prod true * Q.chi.prod false) ^ (m + 1)) (w' := 1)
      rw [F16.Glue.geometricRepresentation_one_apply, ← hx', hRa, hxneg]
    have hu'eq : u' = F16.opp Q.cs Set.univ u := by
      rw [hty]; exact (BaseApi.opp_opp Q.cs Set.univ (Set.mem_univ u')).symm
    rw [hR, hRa, hu'eq]
  · -- `u` black: `h = 2 m + 1`, `N = (h + 3)/2 = m + 2`; `R^m (R (-α_u))` is at level `h`, i.e. in `Π_w`
    have hc' : Q.chi.colour u = true := by simpa using hc
    obtain ⟨m, hm⟩ : ∃ m, Q.chi.order = 2 * m + 1 := ⟨Q.chi.order / 2, by omega⟩
    have hN : (if Q.chi.colour u = false then (Q.chi.order + 1) / 2 else (Q.chi.order + 3) / 2) = m + 2 := by
      split_ifs
      omega
    rw [hN]
    obtain ⟨hl1', hx⟩ := base_black Q hL ω hω hc'
    obtain ⟨hlev, hxk⟩ := iter_core Q hL _ _ 1 hl1' hx m (by omega)
    have hR : (F16.Rphi Q.chi)^[m + 2] (-F16.simpleRoot u) =
        F16.Rphi Q.chi ((F16.Rphi Q.chi)^[m] (F16.Rphi Q.chi (-F16.simpleRoot u))) := by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have e : 1 + 2 * m = Q.chi.order := by omega
    rw [e, htop0] at hlev
    obtain ⟨w', hw', hRa⟩ := hlev
    have hxw : F16.xv Q.chi (F16.simpleRoot w') =
        -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) ((1 / 2 : ℝ) • ω w') :=
      ((F41.xv_simpleRoot Q.cs (⟨Q.chi.colour, Q.chi.comm⟩ : F41.Bicolouring Q.cs) ω hω).2 w' hw').2.1
    have hty : u = F16.opp Q.cs Set.univ w' := by
      apply type_neg Q ω hω (w := (Q.chi.prod true * Q.chi.prod false) ^ m) (w' := Q.chi.prod false)
      rw [← hxk, hRa, hxw]
    have hw'eq : w' = F16.opp Q.cs Set.univ u := by
      rw [hty]; exact (BaseApi.opp_opp Q.cs Set.univ (Set.mem_univ w')).symm
    rw [hR, hRa, rphi_white Q hw', hw'eq]

theorem orb_c (Q : CoxFactor) :
    (∀ i, Q.chi.colour (F16.opp Q.cs Set.univ i) = Q.chi.colour i) ↔ Q.chi.order % 2 = 0 := by
  have h := (F9.lemmaCC Q.cs ((F16.Glue.isIrreducible_iff_F9 Q.M).mp Q.irr) (F16.Glue.toF9 Q.chi)).1
  rw [← F16.Glue.order_eq_F9] at h
  exact h.symm.trans Nat.even_iff

end Exports

end F59.Orb
