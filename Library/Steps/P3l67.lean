/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4sg5w
public import Library.Steps.P7t53

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The earlier paper on the shellability of reflection-fixed complexes, Proposition 6.7 (the correction in type `D_n`). -/

namespace P3L67

open F1 F16 F18 LCDNE Finset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in
/-- Proposition 6.7. `W(D_n)` acts by the signed permutations `v` with an even number of signs `-1` (`T` carries the simple roots to
`e_i - e_(i+1)` and `e_(n-1) + e_n`); a cycle is positive or negative by the product of its signs. The node `n - 2` is the node with
three neighbours. -/
def UNIT_P3L67 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] Vec n), SG5BR.IsDModel Q n T →
    ∀ (w : Q.G) (v : SPerm n), InD v → (∀ x, T (F16.CoxeterSystem.geometricRepresentation Q.cs w x) = act v (T x)) → ∀ F : F16.Refl,
      (RHOP.corrJ Q F w ≠ 0 ↔ Even (qneg v) ∧ qneg v ≠ 0) ∧
      (RHOP.corrJ Q F w ≠ 0 → RHOP.corrJ Q F w = if ∃ b, DIMC.Br Q b ∧ HXRF.InJ Q F b then -2 else 2) ∧
      RHOP.fixP Q w = (((cycles v).filter fun O => ∏ j ∈ O, v.ε j = 1).card : ℤ) ∧
      RHOP.fixN Q w = ((((cycles v).filter fun O => ∏ j ∈ O, v.ε j = 1 ∧ Even O.card).card : ℕ) : ℤ) +
        ((((cycles v).filter fun O => ∏ j ∈ O, v.ε j = -1 ∧ Odd O.card).card : ℕ) : ℤ)

end P3L67

namespace HXP3L67

open F1 F16 F18 LCDNE Finset P3L67 Classical

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Cyc

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (δ : Fin n → ℝ)

/-- The orbit of `i`. -/
noncomputable def ob (i : Fin n) : Finset (Fin n) := univ.filter fun j => σ.SameCycle i j

/-- The solutions of `x(σ i) = δ_i x_i`. -/
def EE : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ i, x (σ i) = δ i * x i}
  zero_mem' := fun i => by simp
  add_mem' := fun {x y} hx hy i => by simp only [Pi.add_apply, hx i, hy i]; ring
  smul_mem' := fun c x hx i => by simp only [Pi.smul_apply, smul_eq_mul, hx i]; ring

/-- The product of `δ` along `k` steps. -/
noncomputable def PP (i : Fin n) (k : ℕ) : ℝ := ∏ l ∈ range k, δ ((σ ^ l) i)

theorem step_val {x : Fin n → ℝ} (hx : x ∈ EE σ δ) (i : Fin n) (k : ℕ) : x ((σ ^ k) i) = PP σ δ i k * x i := by
  induction k with
  | zero => simp [PP]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hx, ih, PP, PP, prod_range_succ]; ring

/-- The orbit is run through by `σ ^ k`, `k` below its size. -/
theorem ob_eq (i : Fin n) : ∃ m : ℕ, 0 < m ∧ (σ ^ m) i = i ∧ (Set.InjOn (fun k => (σ ^ k) i) (range m : Set ℕ)) ∧
    (range m).image (fun k => (σ ^ k) i) = ob σ i := by
  have hex : ∃ m : ℕ, 0 < m ∧ (σ ^ m) i = i := ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩
  let m := Nat.find hex
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have h3 : ∀ k, 0 < k → k < m → (σ ^ k) i ≠ i := fun k hk hkm h => Nat.find_min hex hkm ⟨hk, h⟩
  refine ⟨m, h1, h2, ?_, ?_⟩
  · have key : ∀ a b, a < b → b < m → (σ ^ a) i ≠ (σ ^ b) i := fun a b hab hb h => by
      refine h3 (b - a) (by omega) (by omega) ?_
      have h4 : (σ ^ a) ((σ ^ (b - a)) i) = (σ ^ a) i := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le]; exact h.symm
      exact (σ ^ a).injective h4
    intro a ha b hb h
    have ha' := mem_range.1 (mem_coe.1 ha)
    have hb' := mem_range.1 (mem_coe.1 hb)
    rcases lt_trichotomy a b with h4 | h4 | h4
    · exact absurd h (key a b h4 hb')
    · exact h4
    · exact absurd h.symm (key b a h4 ha')
  · ext j
    unfold ob
    simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k, _, rfl⟩; exact ⟨k, by simp⟩
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      refine ⟨k % m, Nat.mod_lt _ h1, ?_⟩
      have h5 : ∀ q : ℕ, (σ ^ (m * q)) i = i := fun q => by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h2, ih]
      rw [← hk]
      conv_rhs => rw [← Nat.mod_add_div k m, pow_add, Equiv.Perm.mul_apply, h5]

theorem prod_ob (i : Fin n) {m : ℕ} (hi : Set.InjOn (fun k => (σ ^ k) i) (range m : Set ℕ)) (hm : (range m).image (fun k => (σ ^ k) i) = ob σ i) :
    PP σ δ i m = ∏ j ∈ ob σ i, δ j := by
  rw [← hm, prod_image hi]; rfl

/-- On a cycle with product `1` there is a solution with value `1` at a given point and `0` off the cycle. -/
theorem eig (i : Fin n) (h : ∏ j ∈ ob σ i, δ j = 1) : ∃ x ∈ EE σ δ, x i = 1 ∧ ∀ j, j ∉ ob σ i → x j = 0 := by
  obtain ⟨m, h1, h2, h3, h4⟩ := ob_eq σ i
  have h5 := prod_ob σ δ i h3 h4
  rw [h] at h5
  let x : Fin n → ℝ := fun j => if h : ∃ k, k < m ∧ (σ ^ k) i = j then PP σ δ i h.choose else 0
  have hx : ∀ k, k < m → x ((σ ^ k) i) = PP σ δ i k := fun k hk => by
    have hex : ∃ k', k' < m ∧ (σ ^ k') i = (σ ^ k) i := ⟨k, hk, rfl⟩
    have : hex.choose = k := h3 (mem_coe.2 (mem_range.2 hex.choose_spec.1)) (mem_coe.2 (mem_range.2 hk)) hex.choose_spec.2
    change (if h : ∃ k', k' < m ∧ (σ ^ k') i = (σ ^ k) i then PP σ δ i h.choose else 0) = _
    rw [dite_eq_left hex, this]
  have hx0 : ∀ j, j ∉ ob σ i → x j = 0 := fun j hj => dite_eq_right fun h => hj (by
    obtain ⟨k, hk, rfl⟩ := h
    rw [← h4]; exact mem_image_of_mem _ (mem_range.2 hk))
  refine ⟨x, fun j => ?_, ?_, hx0⟩
  · by_cases hj : j ∈ ob σ i
    · rw [← h4] at hj
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
      have hk' := mem_range.1 hk
      have e1 : σ ((σ ^ k) i) = (σ ^ (k + 1)) i := by rw [pow_succ', Equiv.Perm.mul_apply]
      have e2 : PP σ δ i (k + 1) = δ ((σ ^ k) i) * PP σ δ i k := by unfold PP; rw [prod_range_succ, mul_comm]
      rw [e1, hx k hk', ← e2]
      by_cases h6 : k + 1 < m
      · exact hx _ h6
      · have h7 : k + 1 = m := by omega
        rw [h7, h2, h5]
        have := hx 0 h1
        simpa [PP] using this
    · have h8 : σ j ∉ ob σ i := fun h => hj (by
        unfold ob at h ⊢
        rw [mem_filter] at h ⊢
        exact ⟨mem_univ _, (Equiv.Perm.sameCycle_apply_right).1 h.2⟩)
      rw [hx0 _ hj, hx0 _ h8, mul_zero]
  · have := hx 0 h1
    simpa [PP] using this

theorem ob_mem (i : Fin n) : i ∈ ob σ i := mem_filter.2 ⟨mem_univ _, Equiv.Perm.SameCycle.refl σ i⟩

theorem ob_congr {i j : Fin n} (h : j ∈ ob σ i) : ob σ j = ob σ i := by
  have h' : σ.SameCycle i j := (mem_filter.1 h).2
  unfold ob
  ext k
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hk => h'.trans hk, fun hk => h'.symm.trans hk⟩

/-- **The dimension** of the solutions is the number of the cycles with product `1`. -/
theorem dim_EE (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    Module.finrank ℝ (EE σ δ) = ((univ.image (ob σ)).filter fun O => ∏ j ∈ O, δ j = 1).card := by
  let G := {O // O ∈ (univ.image (ob σ)).filter fun O => ∏ j ∈ O, δ j = 1}
  have hrep : ∀ O : G, ∃ i, ob σ i = O.1 := fun O => by
    obtain ⟨i, _, h⟩ := mem_image.1 (mem_filter.1 O.2).1
    exact ⟨i, h⟩
  choose r hr using hrep
  let f : EE σ δ →ₗ[ℝ] (G → ℝ) := { toFun := fun x O => x.1 (r O), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine Subtype.ext (funext fun j => ?_)
    change x.1 j = 0
    obtain ⟨m, h1, h2, h3, h4⟩ := ob_eq σ j
    have h5 := prod_ob σ δ j h3 h4
    by_cases hg : ∏ k ∈ ob σ j, δ k = 1
    · let O : G := ⟨ob σ j, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), hg⟩⟩
      have h6 : x.1 (r O) = 0 := congrFun hx O
      have h7 : j ∈ ob σ (r O) := by rw [hr O]; exact ob_mem σ j
      obtain ⟨m', _, _, _, h8⟩ := ob_eq σ (r O)
      rw [← h8] at h7
      obtain ⟨k, _, hk⟩ := mem_image.1 h7
      rw [← hk, step_val σ δ x.2, h6, mul_zero]
    · have h6 := step_val σ δ x.2 j m
      rw [h2, h5] at h6
      have h7 : ∀ s : Finset (Fin n), ∏ k ∈ s, δ k = 1 ∨ ∏ k ∈ s, δ k = -1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [prod_insert ha]; rcases hδ a with h | h <;> rcases ih with h' | h' <;> rw [h, h'] <;> simp
      rw [(h7 _).resolve_left hg] at h6
      linarith
  have hsurj : Function.Surjective f := by
    intro g
    choose e he1 he2 he3 using fun O : G => eig σ δ (r O) (by rw [hr O]; exact (mem_filter.1 O.2).2)
    refine ⟨⟨∑ O, g O • e O, Submodule.sum_mem _ fun O _ => Submodule.smul_mem _ _ (he1 O)⟩, ?_⟩
    funext O
    change (∑ O', g O' • e O') (r O) = g O
    rw [Finset.sum_apply, Finset.sum_eq_single O]
    · rw [Pi.smul_apply, he2, smul_eq_mul, mul_one]
    · intro O' _ hne
      rw [Pi.smul_apply, he3, smul_zero]
      intro h
      exact hne (Subtype.ext (by rw [← hr O', ← hr O, ob_congr σ h]))
    · intro h; exact absurd (mem_univ _) h
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end Cyc

/-- The fixed spaces of a signed permutation, as solutions. -/
theorem fix_iff {n : ℕ} (v : SPerm n) (s : ℝ) (x : Vec n) : LCDNE.act v x = s • x ↔ (s = 1 ∨ s = -1 → ∀ i, x (v.σ i) = s * v.ε i * x i) ∧ LCDNE.act v x = s • x := by
  constructor
  · intro h
    refine ⟨fun hs i => ?_, h⟩
    have h1 := congrFun h (v.σ i)
    unfold LCDNE.act at h1
    rw [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at h1
    rcases hs with rfl | rfl <;> linarith
  · exact fun h => h.2

theorem act_iff {n : ℕ} (v : SPerm n) {s : ℝ} (hs : s = 1 ∨ s = -1) (x : Vec n) :
    LCDNE.act v x = s • x ↔ x ∈ EE v.σ (fun i => s * (v.ε i : ℝ)) := by
  constructor
  · intro h; exact ((fix_iff v s x).1 h).1 hs
  · intro h
    funext k
    have h1 : x (v.σ (v.σ.symm k)) = s * (v.ε (v.σ.symm k) : ℝ) * x (v.σ.symm k) := h _
    rw [Equiv.apply_symm_apply] at h1
    unfold LCDNE.act
    rw [Pi.smul_apply, smul_eq_mul, h1]
    rcases hs with rfl | rfl <;> ring

theorem P4SG5W_A (n : ℕ) (hn : 4 ≤ n) (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] Vec n) (hT : SG5BR.IsDModel Q n T)
    (w : Q.G) (v : SPerm n) (hv : InD v) (hw : ∀ x, T (F16.CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x)) :
    RHOP.bw Q w = 1 ↔ 0 < qneg v ∧ Even (qneg v) := P4SG5W.unitProof_P4SG5W.1 n hn Q T hT w v hv hw

theorem main : UNIT_P3L67 := by
  intro n hn Q T hT w v hv hw F
  have hbw := P4SG5W_A n hn Q T hT w v hv hw
  obtain ⟨_, _, _, _, hb1, _⟩ := P7T53.unitProof_P7T53 Q w
  have hcorr : RHOP.corrJ Q F w = (RHOP.bw Q w : ℤ) * (if ∃ b, DIMC.Br Q b ∧ HXRF.InJ Q F b then -2 else 2) := rfl
  have hiff : RHOP.corrJ Q F w ≠ 0 ↔ RHOP.bw Q w = 1 := by
    rw [hcorr]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos (RHOP.bw Q w) with h0 | h0
      · exact absurd (by rw [h0]; simp) h
      · omega
    · intro h
      rw [h]; split_ifs <;> norm_num
  have hdim : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ S : Submodule ℝ (Q.B →₀ ℝ), (∀ x, x ∈ S ↔ F16.CoxeterSystem.geometricRepresentation Q.cs w x = s • x) →
      Module.finrank ℝ S = ((cycles v).filter fun O => ∏ j ∈ O, (s * (v.ε j : ℝ)) = 1).card := by
    intro s hs S hS
    have h1 : S.map T.toLinearMap = EE v.σ (fun i => s * (v.ε i : ℝ)) := by
      ext y
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine (act_iff v hs _).1 ?_
        change LCDNE.act v (T x) = s • T x
        rw [← hw, (hS x).1 hx, map_smul]
      · intro hy
        refine ⟨T.symm y, (hS _).2 (T.injective ?_), T.apply_symm_apply y⟩
        rw [hw, T.apply_symm_apply, (act_iff v hs y).2 hy, map_smul, T.apply_symm_apply]
    have h2 := dim_EE v.σ (fun i => s * (v.ε i : ℝ)) fun i => by
      rcases hs with rfl | rfl <;> rcases v.hε i with h | h <;> rw [h] <;> norm_num
    have hcy : cycles v = univ.image (ob v.σ) := by
      ext O; simp [cycles, ob]
    rw [hcy, ← h2, ← h1]
    exact (LinearEquiv.finrank_eq (T.submoduleMap S))
  have hcast : ∀ O : Finset (Fin n), ((∏ j ∈ O, v.ε j : ℤ) : ℝ) = ∏ j ∈ O, (v.ε j : ℝ) := fun O => by push_cast; rfl
  have hpm : ∀ O : Finset (Fin n), ∏ j ∈ O, v.ε j = 1 ∨ ∏ j ∈ O, v.ε j = -1 := fun O => by
    induction O using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha]; rcases v.hε a with h | h <;> rcases ih with h' | h' <;> rw [h, h'] <;> simp
  refine ⟨hiff.trans (hbw.trans ⟨fun h => ⟨h.2, h.1.ne'⟩, fun h => ⟨Nat.pos_of_ne_zero h.2, h.1⟩⟩), fun h => ?_, ?_, ?_⟩
  · rw [hcorr, hiff.1 h]; simp
  · have h1 := hdim 1 (Or.inl rfl) (LinearMap.ker (HXRF.grp Q w - LinearMap.id)) fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, one_smul]; rfl
    have e0 : RHOP.fixP Q w = (Module.finrank ℝ (LinearMap.ker (HXRF.grp Q w - LinearMap.id)) : ℤ) := rfl
    rw [e0, h1]
    congr 2
    refine filter_congr fun O _ => ?_
    simp only [one_mul]
    rw [← hcast]
    exact_mod_cast Iff.rfl
  · have h1 := hdim (-1) (Or.inr rfl) (LinearMap.ker (HXRF.grp Q w + LinearMap.id)) fun x => by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, neg_smul, one_smul, eq_neg_iff_add_eq_zero]; rfl
    have e0 : RHOP.fixN Q w = (Module.finrank ℝ (LinearMap.ker (HXRF.grp Q w + LinearMap.id)) : ℤ) := rfl
    rw [e0, h1, ← Nat.cast_add, ← card_union_of_disjoint]
    · congr 2
      ext O
      simp only [mem_filter, mem_union]
      have h2 : (∏ j ∈ O, ((-1 : ℝ) * (v.ε j : ℝ)) = 1) ↔ (∏ j ∈ O, v.ε j = 1 ∧ Even O.card) ∨ (∏ j ∈ O, v.ε j = -1 ∧ Odd O.card) := by
        rw [prod_mul_distrib, prod_const, ← hcast]
        rcases Nat.even_or_odd O.card with he | he
        · rw [he.neg_one_pow, one_mul]
          have : ¬ Odd O.card := Nat.not_odd_iff_even.2 he
          simp only [he, this, and_true, and_false, or_false]
          exact_mod_cast Iff.rfl
        · rw [he.neg_one_pow]
          have : ¬ Even O.card := Nat.not_even_iff_odd.2 he
          simp only [he, this, and_true, and_false, false_or]
          rcases hpm O with h | h <;> rw [h] <;> norm_num
      rw [h2]; tauto
    · rw [disjoint_left]
      intro O hO hO'
      have h3 := (mem_filter.1 hO).2.2
      have h4 := (mem_filter.1 hO').2.2
      exact (Nat.not_odd_iff_even.2 h3) h4

end HXP3L67

theorem P3L67.unitProof_P3L67 : P3L67.UNIT_P3L67 := HXP3L67.main
