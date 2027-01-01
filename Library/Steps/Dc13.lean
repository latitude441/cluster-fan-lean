/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4nfodd
public import Library.Steps.P4nfeven
public import Library.Steps.Sg4f

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DC13
open Finset P4TR
open scoped Classical

section count
variable {ι : Type*}

def wS (w : ι → ℕ) (S : Finset ι) : ℕ := ∑ i ∈ S, w i

def Good (w : ι → ℕ) (a : ℕ) (S : Finset ι) (p : ι → ℕ) : Prop :=
  ∀ u < a + wS w S, u < a + wS w (S.filter (fun i => p i < u))

theorem wS_sdiff (w : ι → ℕ) {S R : Finset ι} (h : R ⊆ S) : wS w R + wS w (S \ R) = wS w S := by
  unfold wS; rw [add_comm]; exact Finset.sum_sdiff h

theorem wS_mono (w : ι → ℕ) {S R : Finset ι} (h : R ⊆ S) : wS w R ≤ wS w S := by
  have := wS_sdiff w h; omega

theorem Good_lt {w : ι → ℕ} {a : ℕ} {S : Finset ι} {p : ι → ℕ} (hw : ∀ i ∈ S, 0 < w i) (h : Good w a S p)
    {i : ι} (hi : i ∈ S) : p i + 1 < a + wS w S := by
  have h1 : w i ≤ wS w S := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
  have h2 := hw i hi
  by_contra hc
  have h3 := h (a + wS w S - 1) (by omega)
  have h4 : S.filter (fun j => p j < a + wS w S - 1) ⊆ S \ {i} := by
    intro j hj
    rw [mem_filter] at hj
    rw [mem_sdiff, mem_singleton]
    refine ⟨hj.1, ?_⟩
    rintro rfl
    omega
  have h5 := wS_mono w h4
  have h6 := wS_sdiff w (Finset.singleton_subset_iff.mpr hi)
  have h7 : wS w {i} = w i := by simp [wS]
  omega

variable [Fintype ι]

noncomputable def PS (w : ι → ℕ) (a : ℕ) (S : Finset ι) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun i => if i ∈ S then range (a + wS w S) else {0}).filter (Good w a S)

theorem mem_PS {w : ι → ℕ} {a : ℕ} {S : Finset ι} (hw : ∀ i ∈ S, 0 < w i) {p : ι → ℕ} :
    p ∈ PS w a S ↔ (∀ i ∉ S, p i = 0) ∧ Good w a S p := by
  unfold PS
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, h2⟩
    have := h1 i
    rwa [if_neg hi, mem_singleton] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h2⟩
    by_cases hi : i ∈ S
    · rw [if_pos hi, mem_range]; have := Good_lt hw h2 hi; omega
    · rw [if_neg hi, mem_singleton]; exact h1 i hi

noncomputable def G (w : ι → ℕ) (a : ℕ) (S : Finset ι) : ℚ := ∑ p ∈ PS w a S, (-1 : ℚ) ^ (∑ i ∈ S, w i * p i)

theorem Good_shift {w : ι → ℕ} {a : ℕ} {S R : Finset ι} (hR : R ⊆ S) {p q : ι → ℕ} (h0 : ∀ i ∈ R, p i = 0)
    (h1 : ∀ i ∈ S \ R, p i = q i + 1) : Good w (a + 1) S p ↔ Good w (a + wS w R) (S \ R) q := by
  have hs := wS_sdiff w hR
  have key : ∀ v, wS w (S.filter (fun i => p i < v + 1)) = wS w R + wS w ((S \ R).filter (fun i => q i < v)) := by
    intro v
    have hsub : R ⊆ S.filter (fun i => p i < v + 1) := by
      intro i hi; rw [mem_filter]; exact ⟨hR hi, by rw [h0 i hi]; omega⟩
    rw [← wS_sdiff w hsub]
    congr 2
    ext i
    simp only [mem_sdiff, mem_filter]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩
      have := h1 i (mem_sdiff.mpr ⟨a1, a3⟩)
      exact ⟨⟨a1, a3⟩, by omega⟩
    · rintro ⟨⟨a1, a3⟩, a2⟩
      have := h1 i (mem_sdiff.mpr ⟨a1, a3⟩)
      exact ⟨⟨a1, by omega⟩, a3⟩
  constructor
  · intro h v hv
    have := h (v + 1) (by omega)
    rw [key] at this
    omega
  · intro h u hu
    rcases u with _ | v
    · omega
    · have := h v (by omega)
      rw [key]; omega

theorem G_rec {w : ι → ℕ} {S : Finset ι} (hw : ∀ i ∈ S, 0 < w i) (a : ℕ) :
    G w (a + 1) S = ∑ R ∈ S.powerset, (-1 : ℚ) ^ (wS w (S \ R)) * G w (a + wS w R) (S \ R) := by
  unfold G
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => S.filter (fun i => p i = 0)) (t := S.powerset)
    (fun p _ => mem_powerset.mpr (filter_subset _ _))]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [mem_powerset] at hR
  have hw' : ∀ i ∈ S \ R, 0 < w i := fun i hi => hw i (mem_sdiff.mp hi).1
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun p i => p i - 1) (fun q i => if i ∈ S \ R then q i + 1 else 0) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_filter, mem_PS hw] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have hz : ∀ i ∈ R, p i = 0 := fun i hi => by rw [← h3, mem_filter] at hi; exact hi.2
    have hn : ∀ i ∈ S \ R, p i = (p i - 1) + 1 := by
      intro i hi
      rw [mem_sdiff, ← h3, mem_filter] at hi
      have : p i ≠ 0 := fun h => hi.2 ⟨hi.1, h⟩
      omega
    rw [mem_PS hw']
    refine ⟨fun i hi => ?_, (Good_shift hR hz hn).mp h2⟩
    by_cases hS : i ∈ S
    · have : i ∈ R := by by_contra h; exact hi (mem_sdiff.mpr ⟨hS, h⟩)
      simp [hz i this]
    · simp [h1 i hS]
  · intro q hq
    rw [mem_PS hw'] at hq
    rw [mem_filter, mem_PS hw]
    refine ⟨⟨fun i hi => if_neg fun h => hi (mem_sdiff.mp h).1, ?_⟩, ?_⟩
    · refine (Good_shift hR (q := q) ?_ ?_).mpr hq.2
      · intro i hi; exact if_neg fun h => (mem_sdiff.mp h).2 hi
      · intro i hi; exact if_pos hi
    · ext i
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h
        rw [if_pos ⟨h1, h⟩] at h2
        omega
      · intro h
        exact ⟨hR h, if_neg fun h' => h'.2 h⟩
  · intro p hp
    rw [mem_filter, mem_PS hw] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    funext i
    by_cases hi : i ∈ S \ R
    · have hi' := hi
      rw [mem_sdiff, ← h3, mem_filter] at hi'
      have : p i ≠ 0 := fun h => hi'.2 ⟨hi'.1, h⟩
      simp only [if_pos hi]; omega
    · simp only [if_neg hi]
      by_cases hS : i ∈ S
      · have : i ∈ R := by by_contra h; exact hi (mem_sdiff.mpr ⟨hS, h⟩)
        rw [← h3, mem_filter] at this; exact this.2.symm
      · exact (h1 i hS).symm
  · intro q hq
    rw [mem_PS hw'] at hq
    funext i
    by_cases hi : i ∈ S \ R
    · simp only [if_pos hi]; omega
    · simp only [if_neg hi]; rw [hq.1 i hi]
  · intro p hp
    rw [mem_filter, mem_PS hw] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have hz : ∀ i ∈ R, p i = 0 := fun i hi => by rw [← h3, mem_filter] at hi; exact hi.2
    rw [← pow_add]
    congr 1
    rw [← Finset.sum_sdiff hR, Finset.sum_eq_zero (s := R) (fun i hi => by rw [hz i hi, mul_zero]), add_zero, wS,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_sdiff, ← h3, mem_filter] at hi
    obtain ⟨k, hk⟩ : ∃ k, p i = k + 1 := ⟨p i - 1, by have : p i ≠ 0 := fun h => hi.2 ⟨hi.1, h⟩; omega⟩
    simp only [hk, Nat.add_sub_cancel]; ring

theorem G_zero_empty (w : ι → ℕ) : G w 0 ∅ = 1 := by
  have : PS w 0 (∅ : Finset ι) = {fun _ => 0} := by
    ext p
    rw [mem_PS (by simp), mem_singleton]
    constructor
    · rintro ⟨h, -⟩; funext i; exact h i (by simp)
    · rintro rfl; exact ⟨fun _ _ => rfl, fun u hu => by simp [wS] at hu⟩
  unfold G; rw [this]; simp

theorem G_zero {w : ι → ℕ} {S : Finset ι} (hw : ∀ i ∈ S, 0 < w i) (hS : S.Nonempty) : G w 0 S = 0 := by
  have : PS w 0 S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_PS hw] at hp
    obtain ⟨i, hi⟩ := hS
    have h1 : w i ≤ wS w S := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
    have := hw i hi
    have h2 := hp.2 0 (by omega)
    simp [wS] at h2
  unfold G; rw [this]; simp

end count

section closed
variable {ι : Type*}

noncomputable def ev (w : ι → ℕ) (S : Finset ι) : Finset ι := S.filter (fun i => Even (w i))
noncomputable def od (w : ι → ℕ) (S : Finset ι) : Finset ι := S.filter (fun i => ¬ Even (w i))

/-- the value at a state: `a` = surplus parity, `o` = number of odd parts -/
noncomputable def st (a o : ℕ) : ℚ := if Even a then (if o = 0 then 1 else 0) else sz o

/-- the Abel factor -/
noncomputable def Ab (y X : ℚ) (r : ℕ) : ℚ := if r = 0 then 1 else y * X ^ (r - 1)

noncomputable def Cl (w : ι → ℕ) (a : ℕ) (S : Finset ι) : ℚ :=
  st a (od w S).card * Ab ((a : ℚ) + wS w (od w S)) ((a : ℚ) + wS w S) (ev w S).card

/-- `tanh = sinh * sech` -/
theorem odd_sum' {f : ℕ} (hf : ¬ Even f) :
    ∑ k ∈ range (f + 1), (f.choose k : ℚ) * (if Even k then sz k else 0) = sz f := by
  have h := ZZ.conv_choose _ (PowerSeries.sin ℚ) ZZ.sin_c f
  rw [ZZ.Z_sin, map_sub, ZZ.cos_c, if_neg hf, zero_div, sub_zero, ZZ.zz_coeff] at h
  have h2 : (f.factorial : ℚ) * (zz f / f.factorial) = zz f := by field_simp
  rw [h2] at h
  rw [show sz f = (-1) ^ (f / 2) * zz f from rfl, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ f := by simpa [Nat.lt_succ_iff] using hk
  by_cases hE : Even k
  · rw [if_pos hE, if_neg (by rw [Nat.even_sub hk']; tauto), sz]
    have : f / 2 = (f - k) / 2 + k / 2 := by
      rw [Nat.even_iff] at hE; rw [Nat.not_even_iff] at hf; omega
    have h3 : (-1 : ℚ) ^ ((f - k) / 2) * (-1) ^ ((f - k) / 2) = 1 := by rw [← mul_pow]; simp
    rw [this, pow_add]
    linear_combination (-(f.choose k : ℚ) * zz k * (-1) ^ (k / 2)) * h3
  · rw [if_neg hE, if_pos]
    · ring
    · rw [Nat.even_sub hk']; tauto

theorem split0 (f : ℕ) (g : ℕ → ℚ) (hg : ∀ k ∈ range (f + 1), k ≠ 0 → g k = 0) : ∑ k ∈ range (f + 1), g k = g 0 :=
  Finset.sum_eq_single 0 (fun k hk h => hg k hk h) (fun h => absurd (mem_range.mpr (Nat.succ_pos f)) h)

/-- the recurrence of the states -/
theorem st_rec (a o : ℕ) :
    ∑ k ∈ range (o + 1), (o.choose k : ℚ) * ((-1) ^ k * st (a + (o - k)) k) = st (a + 1) o := by
  have hA : ∀ k ∈ range (o + 1), (o.choose k : ℚ) * ((-1) ^ k * st (a + (o - k)) k) =
      (if Even (a + o) then (if k = 0 then 1 else 0) - (o.choose k : ℚ) * (if Even k then 0 else sz k)
        else (o.choose k : ℚ) * (if Even k then sz k else 0)) := by
    intro k hk
    have hk' : k ≤ o := by simpa [Nat.lt_succ_iff] using hk
    have e1 : Even (a + (o - k)) ↔ (Even (a + o) ↔ Even k) := by
      rw [show a + (o - k) = (a + o) - k by omega, Nat.even_sub (by omega)]
    unfold st
    by_cases h1 : Even (a + o) <;> by_cases h2 : Even k
    · rw [if_pos (e1.mpr (by tauto)), if_pos h1, if_pos h2, h2.neg_one_pow]
      by_cases h0 : k = 0
      · subst h0; simp
      · simp [h0]
    · rw [if_neg (by rw [e1]; tauto), if_pos h1, if_neg h2, (Nat.not_even_iff_odd.mp h2).neg_one_pow,
        if_neg (by rintro rfl; simp at h2)]
      ring
    · rw [if_neg (by rw [e1]; tauto), if_neg h1, if_pos h2, h2.neg_one_pow]; ring
    · rw [if_pos (by rw [e1]; tauto), if_neg h1, if_neg h2, if_neg (by rintro rfl; simp at h2)]; ring
  rw [Finset.sum_congr rfl hA]
  have hs1 : ∑ k ∈ range (o + 1), (if k = 0 then (1 : ℚ) else 0) = 1 := by
    rw [split0 o _ (fun k _ h => if_neg h)]; simp
  unfold st
  by_cases ho : Even o <;> by_cases ha : Even a
  · have h1 : Even (a + o) := ha.add ho
    have h2 : ¬ Even (a + 1) := by rw [Nat.even_add_one]; tauto
    simp only [if_pos h1, if_neg h2, Finset.sum_sub_distrib, hs1, ZZ.even_sum ho]; ring
  · have h1 : ¬ Even (a + o) := by rw [Nat.even_add]; tauto
    have h2 : Even (a + 1) := by rw [Nat.even_add_one]; tauto
    simp only [if_neg h1, if_pos h2]
    by_cases h0 : o = 0
    · subst h0; simp [sz, ZZ.zz_zero]
    · rw [if_neg h0, ZZ.even_sum' ho h0]
  · have h1 : ¬ Even (a + o) := by rw [Nat.even_add]; tauto
    have h2 : ¬ Even (a + 1) := by rw [Nat.even_add_one]; tauto
    simp only [if_neg h1, if_neg h2, odd_sum' ho]
  · have h1 : Even (a + o) := by rw [Nat.even_add]; tauto
    have h2 : Even (a + 1) := by rw [Nat.even_add_one]; tauto
    simp only [if_pos h1, if_pos h2, Finset.sum_sub_distrib, hs1, ZZ.odd_sum ho]
    rw [if_neg (by rintro rfl; simp at ho)]; ring

/-- the two subset sums of the even parts -/
theorem ab_sums (w : ι → ℕ) (X : ℚ) (M : Finset ι) :
    ∑ B ∈ M.powerset, X ^ (M \ B).card = (X + 1) ^ M.card ∧
    (∑ B ∈ M.powerset, (wS w B : ℚ) * X ^ (M \ B).card) * (X + 1) = wS w M * (X + 1) ^ M.card := by
  induction M using Finset.induction_on with
  | empty => simp [wS]
  | insert a M ha ih =>
    have e1 : ∀ B ∈ M.powerset, (insert a M \ B).card = (M \ B).card + 1 := by
      intro B hB
      have h : a ∉ B := fun h => ha (mem_powerset.mp hB h)
      rw [insert_sdiff_of_notMem _ h, card_insert_of_notMem (fun h' => ha (mem_sdiff.mp h').1)]
    have e2 : ∀ B ∈ M.powerset, (insert a M \ insert a B) = M \ B := by
      intro B hB
      ext i; simp only [mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1 h2
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, by rintro rfl; exact ha h1, h2⟩
    have e3 : ∀ B ∈ M.powerset, (wS w (insert a B) : ℚ) = w a + wS w B := by
      intro B hB
      have h : a ∉ B := fun h => ha (mem_powerset.mp hB h)
      unfold wS; rw [Finset.sum_insert h]; push_cast; ring
    have e4 : (wS w (insert a M) : ℚ) = w a + wS w M := e3 M (mem_powerset_self M)
    rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert ha, card_insert_of_notMem ha, e4]
    rw [Finset.sum_congr (s₁ := M.powerset) (f := fun B => X ^ (insert a M \ B).card) rfl
        (fun B hB => by rw [e1 B hB, pow_succ]),
      Finset.sum_congr (s₁ := M.powerset) (f := fun B => X ^ (insert a M \ insert a B).card) rfl
        (fun B hB => by rw [e2 B hB]),
      Finset.sum_congr (s₁ := M.powerset) (f := fun B => (wS w B : ℚ) * X ^ (insert a M \ B).card) rfl
        (fun B hB => by rw [e1 B hB, pow_succ, ← mul_assoc]),
      Finset.sum_congr (s₁ := M.powerset) (f := fun B => (wS w (insert a B) : ℚ) * X ^ (insert a M \ insert a B).card) rfl
        (fun B hB => by rw [e2 B hB, e3 B hB, add_mul]),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    obtain ⟨i1, i2⟩ := ih
    refine ⟨by rw [i1]; ring, ?_⟩
    rw [i1]
    linear_combination (X + 1) * i2

/-- the Abel recurrence of the even parts -/
theorem ab_rec (w : ι → ℕ) (M : Finset ι) (y : ℕ) (hX : y + wS w M ≠ 0 ∨ M = ∅) :
    ∑ B ∈ M.powerset, Ab ((y : ℚ) + wS w B) ((y : ℚ) + wS w M) (M \ B).card =
      Ab ((y : ℚ) + 1) ((y : ℚ) + 1 + wS w M) M.card := by
  rcases Finset.eq_empty_or_nonempty M with rfl | hM
  · simp [Ab]
  have hX0 : y + wS w M ≠ 0 := by
    rcases hX with h | h
    · exact h
    · exact absurd h hM.ne_empty
  have hx : ((y : ℚ) + wS w M) ≠ 0 := by exact_mod_cast hX0
  have hx1 : ((y : ℚ) + wS w M + 1) ≠ 0 := by positivity
  set X : ℚ := (y : ℚ) + wS w M with hXd
  obtain ⟨s1, s2⟩ := ab_sums w X M
  have h1 : ∀ B ∈ M.powerset, Ab ((y : ℚ) + wS w B) X (M \ B).card * X = ((y : ℚ) + wS w B) * X ^ (M \ B).card := by
    intro B hB
    unfold Ab
    split_ifs with h
    · have h' : M ⊆ B := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at h
      have : B = M := subset_antisymm (mem_powerset.mp hB) h'
      rw [h, this, pow_zero, one_mul, mul_one]
    · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
  have hc : M.card ≠ 0 := card_ne_zero.mpr hM
  have h2 : (∑ B ∈ M.powerset, Ab ((y : ℚ) + wS w B) X (M \ B).card) * X = ∑ B ∈ M.powerset, ((y : ℚ) + wS w B) * X ^ (M \ B).card := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl h1
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  rw [s1] at h2
  apply mul_right_cancel₀ hx
  apply mul_right_cancel₀ hx1
  rw [h2]
  unfold Ab
  rw [if_neg hc]
  have h3 : (X + 1) ^ M.card = (X + 1) ^ (M.card - 1) * (X + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)]
  have h4 : (wS w M : ℚ) = X - y := by rw [hXd]; ring
  have h5 : (y : ℚ) + 1 + wS w M = X + 1 := by rw [hXd]; ring
  rw [h5]
  rw [h4, h3] at s2
  rw [h3]
  linear_combination s2

theorem sum_od_ev (w : ι → ℕ) (S : Finset ι) (f g : Finset ι → ℚ) :
    ∑ R ∈ S.powerset, f (od w R) * g (ev w R) = (∑ A ∈ (od w S).powerset, f A) * ∑ B ∈ (ev w S).powerset, g B := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun R => (od w R, ev w R)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro R hR
    rw [mem_powerset] at hR
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨filter_subset_filter _ hR, filter_subset_filter _ hR⟩
  · intro q hq
    rw [mem_product, mem_powerset, mem_powerset] at hq
    rw [mem_powerset]
    exact union_subset (hq.1.trans (filter_subset _ _)) (hq.2.trans (filter_subset _ _))
  · intro R _
    ext i; simp only [od, ev, mem_union, mem_filter]; tauto
  · intro q hq
    rw [mem_product, mem_powerset, mem_powerset] at hq
    have h1 : ∀ i ∈ q.1, ¬ Even (w i) := fun i hi => (mem_filter.mp (hq.1 hi)).2
    have h2 : ∀ i ∈ q.2, Even (w i) := fun i hi => (mem_filter.mp (hq.2 hi)).2
    refine Prod.ext ?_ ?_ <;> ext i <;> simp only [od, ev, mem_union, mem_filter]
    · exact ⟨fun h => h.1.resolve_right fun h' => h.2 (h2 i h'), fun h => ⟨Or.inl h, h1 i h⟩⟩
    · exact ⟨fun h => h.1.resolve_left fun h' => h1 i h' h.2, fun h => ⟨Or.inr h, h2 i h⟩⟩
  · intro R _; rfl

theorem wS_split (w : ι → ℕ) (S : Finset ι) : wS w S = wS w (od w S) + wS w (ev w S) := by
  unfold wS od ev; rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not S (fun i => Even (w i)) w).symm

theorem wS_parity (w : ι → ℕ) (S : Finset ι) : Even (wS w S) ↔ Even (od w S).card := by
  induction S using Finset.induction_on with
  | empty => simp [wS, od]
  | insert a S ha ih =>
    have h1 : wS w (insert a S) = w a + wS w S := by unfold wS; rw [Finset.sum_insert ha]
    rw [h1, Nat.even_add, ih]
    unfold od
    rw [filter_insert]
    by_cases h : Even (w a)
    · rw [if_neg (by simpa using h)]; tauto
    · rw [if_pos h, card_insert_of_notMem (fun h' => ha (mem_filter.mp h').1), Nat.even_add_one]; tauto

theorem Cl_rec {w : ι → ℕ} {S : Finset ι} (hw : ∀ i ∈ S, 0 < w i) (a : ℕ) :
    Cl w (a + 1) S = ∑ R ∈ S.powerset, (-1 : ℚ) ^ (wS w (S \ R)) * Cl w (a + wS w R) (S \ R) := by
  have key : ∀ R ∈ S.powerset, (-1 : ℚ) ^ (wS w (S \ R)) * Cl w (a + wS w R) (S \ R) =
      (fun A => (-1 : ℚ) ^ (od w S \ A).card * st (a + A.card) (od w S \ A).card) (od w R) *
      (fun B => Ab (((a + wS w (od w S) : ℕ) : ℚ) + wS w B) (((a + wS w (od w S) : ℕ) : ℚ) + wS w (ev w S)) (ev w S \ B).card)
        (ev w R) := by
    intro R hR
    rw [mem_powerset] at hR
    have o1 : od w (S \ R) = od w S \ od w R := by
      ext i; simp only [od, mem_filter, mem_sdiff]; tauto
    have o2 : ev w (S \ R) = ev w S \ ev w R := by
      ext i; simp only [ev, mem_filter, mem_sdiff]; tauto
    have p1 : (-1 : ℚ) ^ (wS w (S \ R)) = (-1) ^ (od w S \ od w R).card := by
      rw [← o1]
      rcases Nat.even_or_odd (wS w (S \ R)) with h | h
      · rw [h.neg_one_pow, ((wS_parity w _).mp h).neg_one_pow]
      · rw [h.neg_one_pow, (Nat.not_even_iff_odd.mp (fun h' => (Nat.not_even_iff_odd.mpr h) ((wS_parity w _).mpr h'))).neg_one_pow]
    have p2 : ∀ o, st (a + wS w R) o = st (a + (od w R).card) o := by
      intro o; unfold st
      have : Even (a + wS w R) ↔ Even (a + (od w R).card) := by rw [Nat.even_add, Nat.even_add, wS_parity]
      simp only [this]
    have hs := wS_sdiff w hR
    have hs1 := wS_sdiff w (show od w R ⊆ od w S from filter_subset_filter _ hR)
    have hs2 := wS_split w S
    have hs3 := wS_split w R
    have q1 : ((a + wS w R : ℕ) : ℚ) + wS w (od w S \ od w R) = ((a + wS w (od w S) : ℕ) : ℚ) + wS w (ev w R) := by
      norm_cast; omega
    have q2 : ((a + wS w R : ℕ) : ℚ) + wS w (S \ R) = ((a + wS w (od w S) : ℕ) : ℚ) + wS w (ev w S) := by
      norm_cast; omega
    unfold Cl
    rw [q2, o1, o2, q1, p1, p2]
    ring
  rw [Finset.sum_congr rfl key, sum_od_ev w S
    (fun A => (-1 : ℚ) ^ (od w S \ A).card * st (a + A.card) (od w S \ A).card)
    (fun B => Ab (((a + wS w (od w S) : ℕ) : ℚ) + wS w B) (((a + wS w (od w S) : ℕ) : ℚ) + wS w (ev w S)) (ev w S \ B).card)]
  have hE : a + wS w (od w S) + wS w (ev w S) ≠ 0 ∨ ev w S = ∅ := by
    rcases Finset.eq_empty_or_nonempty (ev w S) with h | ⟨i, hi⟩
    · exact Or.inr h
    · left
      have h1 : w i ≤ wS w (ev w S) := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
      have := hw i (mem_filter.mp hi).1
      omega
  rw [ab_rec w (ev w S) _ hE]
  have hO : ∑ A ∈ (od w S).powerset, (-1 : ℚ) ^ (od w S \ A).card * st (a + A.card) (od w S \ A).card =
      st (a + 1) (od w S).card := by
    rw [← st_rec, ← Finset.sum_range_reflect]
    have h1 : ∀ A ∈ (od w S).powerset, (-1 : ℚ) ^ (od w S \ A).card * st (a + A.card) (od w S \ A).card =
        (fun k => (-1 : ℚ) ^ ((od w S).card - k) * st (a + k) ((od w S).card - k)) A.card := by
      intro A hA
      rw [card_sdiff_of_subset (mem_powerset.mp hA)]
    rw [Finset.sum_congr rfl h1, Finset.sum_powerset_apply_card
      (fun k => (-1 : ℚ) ^ ((od w S).card - k) * st (a + k) ((od w S).card - k))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ (od w S).card := by simpa [Nat.lt_succ_iff] using hk
    have e : (od w S).card + 1 - 1 - k = (od w S).card - k := by omega
    rw [e, Nat.choose_symm hk', nsmul_eq_mul, Nat.sub_sub_self hk']
  rw [hO]
  unfold Cl
  have hs2 := wS_split w S
  congr 2
  · push_cast; ring
  · rw [hs2]; push_cast; ring

/-- **The signed count, every surplus.** -/
theorem G_eq [Fintype ι] {w : ι → ℕ} : ∀ (n a : ℕ) (S : Finset ι), (∀ i ∈ S, 0 < w i) → a + wS w S = n → G w a S = Cl w a S := by
  intro n
  induction n with
  | zero =>
    intro a S hw h
    have hS : S = ∅ := by
      rcases Finset.eq_empty_or_nonempty S with h' | ⟨i, hi⟩
      · exact h'
      · have h1 : w i ≤ wS w S := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
        have := hw i hi
        omega
    have ha : a = 0 := by omega
    subst hS; subst ha
    rw [G_zero_empty]; simp [Cl, st, Ab, od, ev]
  | succ n ih =>
    intro a S hw h
    rcases a with _ | a
    · have hS : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [wS] at h
      rw [G_zero hw hS]
      unfold Cl st
      rw [if_pos (by simp)]
      by_cases ho : (od w S).card = 0
      · have ho' := card_eq_zero.mp ho
        have he : (ev w S).card ≠ 0 := by
          intro he
          have he' := card_eq_zero.mp he
          have := wS_split w S
          rw [ho', he'] at this
          simp [wS] at this
          obtain ⟨i, hi⟩ := hS
          exact absurd (this i hi) (hw i hi).ne'
        rw [ho', Ab, if_neg he]; simp [wS]
      · rw [if_neg ho, zero_mul]
    · rw [G_rec hw, Cl_rec hw]
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [mem_powerset] at hR
      have := wS_sdiff w hR
      rw [ih _ _ (fun i hi => hw i (mem_sdiff.mp hi).1) (by omega)]

end closed
end DC13

namespace DC13
open Finset P4TR
open scoped Classical

/-- The parking functions on `N` letters with entries `0, ..., N - 1` that are fixed by `σ` (constant on the cycles of `σ`):
for `u ≤ N` at least `u` of the entries are smaller than `u`. -/
noncomputable def PFix (N : ℕ) (σ : Equiv.Perm (Fin N)) : Finset (Fin N → Fin N) :=
  univ.filter fun f => (∀ u ≤ N, u ≤ (univ.filter fun i => (f i : ℕ) < u).card) ∧ ∀ i, f (σ i) = f i

/-- number of cycles of odd length, fixed points included -/
noncomputable def oN {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ := ((cycs σ).filter (fun C => Odd C.card)).card
/-- number of cycles of even length -/
noncomputable def eN {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ := ((cycs σ).filter (fun C => Even C.card)).card
/-- number of letters in the cycles of odd length -/
noncomputable def bN {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ := ∑ C ∈ (cycs σ).filter (fun C => Odd C.card), C.card

section
variable {N : ℕ} (σ : Equiv.Perm (Fin N))

theorem mem_cycs {C : Finset (Fin N)} : C ∈ cycs σ ↔ ∃ x, cyO σ x = C := by simp [cycs]

theorem cyO_mem (x : Fin N) : cyO σ x ∈ cycs σ := (mem_cycs σ).mpr ⟨x, rfl⟩

theorem self_cyO (x : Fin N) : x ∈ cyO σ x := by rw [mem_cyO]

theorem cycs_eq {C : Finset (Fin N)} (hC : C ∈ cycs σ) {x : Fin N} : x ∈ C ↔ cyO σ x = C := by
  obtain ⟨y, rfl⟩ := (mem_cycs σ).mp hC
  rw [mem_cyO]
  constructor
  · intro h; ext z; rw [mem_cyO, mem_cyO]; exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩
  · intro h
    have := self_cyO σ x
    rw [h, mem_cyO] at this; exact this

theorem cycs_pos {C : Finset (Fin N)} (hC : C ∈ cycs σ) : 0 < C.card := by
  obtain ⟨y, rfl⟩ := (mem_cycs σ).mp hC
  exact card_pos.mpr ⟨y, self_cyO σ y⟩

/-- a sum over the letters by cycles -/
theorem sum_cycs (g : Finset (Fin N) → ℕ) : ∑ x, g (cyO σ x) = ∑ C ∈ cycs σ, C.card * g C := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := cyO σ) (t := cycs σ) (fun x _ => cyO_mem σ x)]
  refine Finset.sum_congr rfl fun C hC => ?_
  have h : univ.filter (fun x => cyO σ x = C) = C := by
    ext x; rw [mem_filter, ← cycs_eq σ hC]; simp
  rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), h, Finset.sum_const, smul_eq_mul]

theorem wS_cycs : wS Finset.card (cycs σ) = N := by
  have h := sum_cycs σ (fun _ => 1)
  simp only [mul_one, Finset.sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h
  exact h.symm

theorem wS_cycs_filter (q : Finset (Fin N) → ℕ) (u : ℕ) :
    wS Finset.card ((cycs σ).filter (fun C => q C < u)) = (univ.filter fun x => q (cyO σ x) < u).card := by
  have h := sum_cycs σ (fun C => if q C < u then 1 else 0)
  rw [card_filter, h, wS, Finset.sum_filter]
  exact Finset.sum_congr rfl fun C _ => by split_ifs <;> simp

theorem good_iff (q : Finset (Fin N) → ℕ) :
    Good Finset.card 1 (cycs σ) q ↔ ∀ u ≤ N, u ≤ (univ.filter fun x => q (cyO σ x) < u).card := by
  unfold Good
  rw [wS_cycs]
  constructor
  · intro h u hu; have := h u (by omega); rw [wS_cycs_filter] at this; omega
  · intro h u hu; have := h u (by omega); rw [wS_cycs_filter]; omega

theorem fix_same {f : Fin N → Fin N} (hf : ∀ i, f (σ i) = f i) {x y : Fin N} (h : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := h
  have hz : ∀ (k : ℤ) x, f ((σ ^ k) x) = f x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ k ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
    | pred k ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hf (σ⁻¹ x)]; simp
  exact (hz k x).symm

/-- The signed count over the parking functions is the count `G` with surplus 1 over the cycles. -/
theorem park_eq_G : ∑ f ∈ PFix N σ, (-1 : ℚ) ^ (∑ i, (f i : ℕ)) = G Finset.card 1 (cycs σ) := by
  have hw : ∀ C ∈ cycs σ, 0 < C.card := fun C hC => cycs_pos σ hC
  have back : ∀ f ∈ PFix N σ, ∀ x, ((cyO σ x).sup fun i => (f i : ℕ)) = f x := by
    intro f hf x
    have h2 := (mem_filter.mp hf).2.2
    apply le_antisymm
    · exact Finset.sup_le fun y hy => by rw [fix_same σ h2 (mem_cyO.mp hy)]
    · exact Finset.le_sup (f := fun i => (f i : ℕ)) (self_cyO σ x)
  have bk2 : ∀ f ∈ PFix N σ, ∀ x,
      (if cyO σ x ∈ cycs σ then (cyO σ x).sup fun i => (f i : ℕ) else 0) = (f x : ℕ) := by
    intro f hf x; rw [if_pos (cyO_mem σ x), back f hf x]
  unfold G
  refine Finset.sum_bij (fun f _ C => if C ∈ cycs σ then C.sup fun i => (f i : ℕ) else 0) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_PS hw]
    refine ⟨fun C hC => if_neg hC, ?_⟩
    rw [good_iff]
    intro u hu
    have h1 := (mem_filter.mp hf).2.1 u hu
    simp only [bk2 f hf]; exact h1
  · intro f hf g hg h
    funext x
    have := congrFun h (cyO σ x)
    simp only [bk2 f hf, bk2 g hg] at this
    exact Fin.ext this
  · intro q hq
    have hq' := hq
    rw [mem_PS hw] at hq'
    have hlt : ∀ x, q (cyO σ x) < N := by
      intro x
      have := Good_lt hw hq'.2 (cyO_mem σ x)
      rw [wS_cycs] at this; omega
    have hf : (fun x => (⟨q (cyO σ x), hlt x⟩ : Fin N)) ∈ PFix N σ := by
      rw [PFix, mem_filter]
      refine ⟨mem_univ _, (good_iff σ q).mp hq'.2, fun i => ?_⟩
      have : cyO σ (σ i) = cyO σ i :=
        (cycs_eq σ (cyO_mem σ i)).mp (mem_cyO.mpr ⟨1, by simp⟩)
      simp only [this]
    refine ⟨_, hf, ?_⟩
    funext C
    by_cases hC : C ∈ cycs σ
    · obtain ⟨x, rfl⟩ := (mem_cycs σ).mp hC
      exact bk2 _ hf x
    · simp only [if_neg hC]; exact (hq'.1 C hC).symm
  · intro f hf
    congr 1
    rw [← sum_cycs σ (fun C => if C ∈ cycs σ then C.sup fun i => (f i : ℕ) else 0)]
    exact Finset.sum_congr rfl fun x _ => (bk2 f hf x).symm

/-- **The signed count of the parking functions fixed by `σ`.** -/
theorem park_signed :
    ∑ f ∈ PFix N σ, (-1 : ℚ) ^ (∑ i, (f i : ℕ)) =
      (-1) ^ (oN σ / 2) * zz (oN σ) * (if eN σ = 0 then 1 else ((bN σ : ℚ) + 1) * ((N : ℚ) + 1) ^ (eN σ - 1)) := by
  rw [park_eq_G, G_eq _ 1 (cycs σ) (fun C hC => cycs_pos σ hC) rfl]
  have h1 : od Finset.card (cycs σ) = (cycs σ).filter (fun C => Odd C.card) := by
    unfold od; exact Finset.filter_congr fun C _ => Nat.not_even_iff_odd
  unfold Cl st Ab
  rw [if_neg (by simp), wS_cycs, h1]
  change sz (oN σ) * (if eN σ = 0 then 1 else (((1 : ℕ) : ℚ) + (bN σ : ℕ)) * (((1 : ℕ) : ℚ) + N) ^ (eN σ - 1)) = _
  unfold sz
  push_cast
  rw [add_comm (1 : ℚ) (bN σ), add_comm (1 : ℚ) N]

/-! ### comparison with Mathlib's cycle type -/

theorem cyO_moved {x : Fin N} (hx : σ x ≠ x) : cyO σ x = (σ.cycleOf x).support := by
  ext y
  rw [mem_cyO, Equiv.Perm.mem_support_cycleOf_iff]
  exact ⟨fun h => ⟨h, Equiv.Perm.mem_support.mpr hx⟩, fun h => h.1⟩

theorem cyO_fixed {x : Fin N} (hx : σ x = x) : cyO σ x = {x} := by
  ext y
  rw [mem_cyO, mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩; exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx k
  · rintro rfl; exact Equiv.Perm.SameCycle.refl _ _

theorem cyc_count (P : ℕ → Prop) (h1 : ¬ P 1) :
    ((cycs σ).filter (fun C => P C.card)).card = (σ.cycleType.filter P).card := by
  have h : (cycs σ).filter (fun C => P C.card) =
      (σ.cycleFactorsFinset.filter (fun c => P c.support.card)).image (fun c => c.support) := by
    ext C
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hC, hP⟩
      obtain ⟨x, rfl⟩ := (mem_cycs σ).mp hC
      by_cases hx : σ x = x
      · rw [cyO_fixed σ hx, card_singleton] at hP; exact absurd hP h1
      · refine ⟨σ.cycleOf x, ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx), ?_⟩, (cyO_moved σ hx).symm⟩
        rwa [← cyO_moved σ hx]
    · rintro ⟨c, ⟨hc, hP⟩, rfl⟩
      refine ⟨?_, hP⟩
      obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have h3 := Equiv.Perm.cycle_is_cycleOf hx hc
      have h4 : σ x ≠ x := Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx)
      rw [h3, ← cyO_moved σ h4]; exact cyO_mem σ x
  rw [h, card_image_of_injOn, Equiv.Perm.cycleType_def, Multiset.filter_map, Multiset.card_map]
  · rfl
  · intro c hc d hd hcd
    simp only [coe_filter, Set.mem_setOf_eq] at hc hd
    obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc.1).1.nonempty_support
    have hx' : x ∈ d.support := by have := hcd; simp only at this; rwa [← this]
    rw [Equiv.Perm.cycle_is_cycleOf hx hc.1, Equiv.Perm.cycle_is_cycleOf hx' hd.1]

theorem eN_eq : eN σ = (σ.cycleType.filter Even).card := by
  have h := cyc_count σ Even (by decide)
  unfold eN; convert h

theorem oN_eq : oN σ = (σ.cycleType.filter Odd).card + (N - σ.support.card) := by
  have h : (cycs σ).filter (fun C => Odd C.card) =
      (cycs σ).filter (fun C => Odd C.card ∧ C.card ≠ 1) ∪ (univ.filter (fun x => σ x = x)).image (fun x => {x}) := by
    ext C
    simp only [mem_filter, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hC, hP⟩
      by_cases h : C.card = 1
      · right
        obtain ⟨x, rfl⟩ := (mem_cycs σ).mp hC
        by_cases hx : σ x = x
        · exact ⟨x, hx, (cyO_fixed σ hx).symm⟩
        · exfalso
          rw [cyO_moved σ hx] at h
          have := (Equiv.Perm.isCycle_cycleOf σ hx).two_le_card_support
          omega
      · exact Or.inl ⟨hC, hP, h⟩
    · rintro (⟨hC, hP, -⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨hC, hP⟩
      · refine ⟨?_, by simp⟩
        rw [← cyO_fixed σ hx]; exact cyO_mem σ x
  have hd : Disjoint ((cycs σ).filter (fun C => Odd C.card ∧ C.card ≠ 1)) ((univ.filter (fun x => σ x = x)).image (fun x => {x})) := by
    rw [Finset.disjoint_left]
    rintro C hC hC'
    obtain ⟨x, -, rfl⟩ := mem_image.mp hC'
    exact (mem_filter.mp hC).2.2 (card_singleton x)
  unfold oN
  have h5 := cyc_count σ (fun k => Odd k ∧ k ≠ 1) (by simp)
  rw [h, card_union_of_disjoint hd, card_image_of_injective _ (fun x y h => singleton_injective h)]
  congr 1
  · have h6 : σ.cycleType.filter (fun k => Odd k ∧ k ≠ 1) = σ.cycleType.filter Odd := by
      refine Multiset.filter_congr fun k hk => ?_
      have := Equiv.Perm.two_le_of_mem_cycleType hk
      exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    refine Eq.trans ?_ (congrArg Multiset.card h6)
    convert h5
  · have h1 : (univ.filter (fun x => σ x = x)) = univ \ σ.support := by
      ext x; simp
    rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

theorem sign_eN : ((Equiv.Perm.sign σ : ℤ) : ℚ) = (-1) ^ (eN σ) := by
  have h : ∀ s : Multiset ℕ, (((Multiset.map (fun n => -(-1 : ℤˣ) ^ n) s).prod : ℤˣ) : ℤ) = (-1) ^ (s.filter Even).card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Units.val_mul, ih]
      rcases Nat.even_or_odd a with ha | ha
      · rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons, pow_succ, ha.neg_one_pow]; simp
      · rw [Multiset.filter_cons_of_neg _ (Nat.not_even_iff_odd.mpr ha), ha.neg_one_pow]; simp
  rw [Equiv.Perm.sign_of_cycleType', eN_eq, h]; push_cast; rfl

/-- the number of odd cycles has the parity of `N` -/
theorem oN_parity : ∃ k, N = oN σ + 2 * k := by
  have h1 : wS Finset.card (cycs σ) = N := wS_cycs σ
  have h2 := wS_parity Finset.card (cycs σ)
  have h3 : od Finset.card (cycs σ) = (cycs σ).filter (fun C => Odd C.card) := by
    unfold od; exact Finset.filter_congr fun C _ => Nat.not_even_iff_odd
  have h4 : (od Finset.card (cycs σ)).card ≤ wS Finset.card (cycs σ) := by
    calc (od Finset.card (cycs σ)).card = ∑ C ∈ od Finset.card (cycs σ), 1 := by simp
      _ ≤ ∑ C ∈ od Finset.card (cycs σ), C.card := Finset.sum_le_sum fun C hC => cycs_pos σ (mem_filter.mp hC).1
      _ ≤ _ := wS_mono Finset.card (filter_subset _ _)
  rw [h1] at h2 h4
  rw [h3] at h2 h4
  change Even N ↔ Even (oN σ) at h2
  change oN σ ≤ N at h4
  refine ⟨(N - oN σ) / 2, ?_⟩
  rcases Nat.even_or_odd N with h | h
  · obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h2.mp ⟨a, ha⟩; omega
  · have h5 : Odd (oN σ) := Nat.not_even_iff_odd.mp fun h' => (Nat.not_even_iff_odd.mpr h) (h2.mpr h')
    obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h5; omega

/-- the sign of the coinvariant side: `binom(N,2) + ⌊o/2⌋ ≡ (N - o)/2` modulo 2 -/
theorem sign_exp : (-1 : ℚ) ^ (N * (N - 1) / 2) * (-1) ^ (oN σ / 2) = (-1) ^ ((N - oN σ) / 2) := by
  obtain ⟨k, hk⟩ := oN_parity σ
  have h : (N * (N - 1) / 2 + oN σ / 2) % 2 = ((N - oN σ) / 2) % 2 := by
    generalize oN σ = o at hk
    have e1 : (N - o) / 2 = k := by omega
    rw [e1]
    have h4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    obtain ⟨t, ht⟩ : ∃ t, N = 4 * t + N % 4 := ⟨N / 4, by omega⟩
    rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] at ht
    · have : N * (N - 1) / 2 = 2 * (t * (N - 1)) := by
        rw [ht, show (4 * t + 0) * (4 * t + 0 - 1) = 2 * (2 * (t * (4 * t + 0 - 1))) by ring]; omega
      omega
    · have : N * (N - 1) / 2 = 2 * (N * t) := by
        have : N - 1 = 4 * t := by omega
        rw [this, show N * (4 * t) = 2 * (2 * (N * t)) by ring]; omega
      omega
    · have : N * (N - 1) / 2 = 2 * (4 * t * t + 3 * t) + 1 := by
        have e : N - 1 = 4 * t + 1 := by omega
        have e2 : N * (N - 1) = 2 * (2 * (4 * t * t + 3 * t) + 1) := by rw [e, ht]; ring
        rw [e2]; omega
      omega
    · have : N * (N - 1) / 2 = 2 * (4 * t * t + 5 * t + 1) + 1 := by
        have e : N - 1 = 4 * t + 2 := by omega
        have e2 : N * (N - 1) = 2 * (2 * (4 * t * t + 5 * t + 1) + 1) := by rw [e, ht]; ring
        rw [e2]; omega
      omega
  rw [← pow_add]
  rw [← Nat.div_add_mod (N * (N - 1) / 2 + oN σ / 2) 2, h]
  conv_rhs => rw [← Nat.div_add_mod ((N - oN σ) / 2) 2]
  rw [pow_add, pow_add, pow_mul, pow_mul]; simp

end
end DC13

namespace DC13
open Finset P4TR MvPolynomial
open scoped Classical

/-- `C[X_1..X_N, Y_1..Y_N]`: the variable `(0, i)` is `X_i`, the variable `(1, i)` is `Y_i`. -/
abbrev Pol (N : ℕ) := MvPolynomial (Fin 2 × Fin N) ℂ

variable {N : ℕ}

/-- The matrix `M` acts on the pair `(X_i, Y_i)`, for each `i`, and `σ` moves the index: `x_(j,i) ↦ ∑ k, M k j • x_(k, σ i)`. -/
noncomputable def pact (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : Equiv.Perm (Fin N)) : Pol N →ₐ[ℂ] Pol N :=
  aeval fun p => ∑ k, M k p.1 • (X (k, σ p.2) : Pol N)

theorem pact_X (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : Equiv.Perm (Fin N)) (p : Fin 2 × Fin N) :
    pact M σ (X p) = ∑ k, M k p.1 • (X (k, σ p.2) : Pol N) := by simp [pact]

theorem pact_comp (M M' : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Equiv.Perm (Fin N)) :
    (pact M σ).comp (pact M' τ) = pact (M * M') (σ * τ) := by
  refine MvPolynomial.algHom_ext fun p => ?_
  rw [AlgHom.comp_apply, pact_X, pact_X, map_sum]
  simp only [map_smul, pact_X, Finset.smul_sum, smul_smul, Equiv.Perm.mul_apply, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

theorem pact_one : pact (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Equiv.Perm (Fin N)) = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun p => ?_
  rw [pact_X]
  simp [Matrix.one_apply, Finset.sum_ite_eq]

theorem pact_const (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : Equiv.Perm (Fin N)) (f : Pol N) :
    constantCoeff (pact M σ f) = constantCoeff f := by
  have h : ((constantCoeff : Pol N →+* ℂ).comp (pact M σ).toRingHom) = constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [pact]) fun p => ?_
    simp [pact_X, MvPolynomial.smul_eq_C_mul]
  exact congrArg (fun φ : Pol N →+* ℂ => φ f) h

/-- `I`: the ideal generated by the polynomials without constant term that are invariant under the diagonal action of `S_N`. -/
noncomputable def coinvI (N : ℕ) : Ideal (Pol N) :=
  Ideal.span {f | (∀ τ : Equiv.Perm (Fin N), pact 1 τ f = f) ∧ constantCoeff f = 0}

/-- The diagonal coinvariant ring `A/I`. -/
abbrev DC (N : ℕ) := Pol N ⧸ coinvI N

theorem pact_I (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : Equiv.Perm (Fin N)) : coinvI N ≤ (coinvI N).comap (pact M σ) := by
  unfold coinvI
  rw [Ideal.span_le]
  rintro f ⟨h1, h2⟩
  refine Ideal.subset_span ⟨fun τ => ?_, by rw [pact_const, h2]⟩
  have e : pact 1 τ (pact M σ f) = pact M σ (pact 1 (σ⁻¹ * τ * σ) f) := by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, pact_comp, pact_comp, one_mul, mul_one]
    congr 2; group
  rw [e, h1]

/-- the action on `A/I` -/
noncomputable def dact (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : Equiv.Perm (Fin N)) : DC N →ₗ[ℂ] DC N :=
  (Ideal.quotientMapₐ (coinvI N) (pact M σ) (pact_I M σ)).toLinearMap

theorem dact_mk (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : Equiv.Perm (Fin N)) (f : Pol N) :
    dact M σ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (pact M σ f) := rfl

theorem dact_mul (M M' : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Equiv.Perm (Fin N)) :
    dact M σ * dact M' τ = dact (M * M') (σ * τ) := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Module.End.mul_apply, dact_mk, dact_mk, dact_mk, ← pact_comp, AlgHom.comp_apply]

theorem dact_one : dact (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Equiv.Perm (Fin N)) = 1 := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [dact_mk, pact_one]; rfl

noncomputable def Dl (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : Equiv.Perm (Fin N)) : ℂ := LinearMap.trace ℂ (DC N) (dact M σ)

/-- conjugate matrices have the same character value -/
theorem Dl_conj (P D Q : Matrix (Fin 2) (Fin 2) ℂ) (h : Q * P = 1) (σ : Equiv.Perm (Fin N)) :
    Dl (P * D * Q) σ = Dl D σ := by
  unfold Dl
  have e : dact (P * D * Q) σ = dact P 1 * (dact D σ * dact Q 1) := by
    rw [dact_mul, dact_mul, mul_one, one_mul, mul_assoc]
  rw [e, LinearMap.trace_mul_comm, mul_assoc, dact_mul Q P, h, mul_one, dact_one, mul_one]

/-- `z = exp(2 π i / (N + 2))` -/
noncomputable def zN (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 2))

/-- the rotation `R^k`: `X_i ↦ z^k X_i`, `Y_i ↦ z^(-k) Y_i` -/
noncomputable def Rm (N k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := !![zN N ^ k, 0; 0, (zN N ^ k)⁻¹]
/-- the reflection `S`: `X_i ↔ Y_i` -/
noncomputable def Sm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Haiman, Invent. Math. 149 (2002), Theorem 3.10 with Proposition 3.13 (the value at one variable equal to 1):
up to the sign twist, `A/I` with the grading by the degree in the `Y_i` is the parking function module, a parking function `f`
(entries from 0) in degree `N(N-1)/2 - ∑ f i`. -/
def HaimanOne (N : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (t : ℂ), Dl !![1, 0; 0, t] σ =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, t ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ))

/-- Haiman's Theorem 3.10 with Garsia-Haiman, J. Algebraic Combin. 5 (1996), Theorem 3.5 (84) (the value at
`t = 1/q`): `q^(N(N-1)/2) [N+1]_q Δ(σ)(q, 1/q) = sgn(σ) ∏ [N+1]_(q^c)`, `c` over the cycle lengths of `σ`. -/
def HaimanInv (N : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (q : ℂ), q ≠ 0 →
    q ^ (N * (N - 1) / 2) * (∑ j ∈ range (N + 1), q ^ j) * Dl !![q, 0; 0, q⁻¹] σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ C ∈ cycs σ, ∑ j ∈ range (N + 1), (q ^ C.card) ^ j

theorem zN_ne (N k : ℕ) : zN N ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)

/-- every reflection has the value of `diag(1, -1)` -/
theorem Dl_refl (k : ℕ) (σ : Equiv.Perm (Fin N)) : Dl (Sm * Rm N k) σ = Dl !![1, 0; 0, -1] σ := by
  have hz := zN_ne N k
  set w := zN N ^ k with hw
  have e : Sm * Rm N k = !![1, 1; w, -w] * !![1, 0; 0, -1] * !![1 / 2, w⁻¹ / 2; 1 / 2, -w⁻¹ / 2] := by
    unfold Sm Rm; rw [← hw]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [e]
  refine Dl_conj _ _ _ ?_ σ
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- the entries of a parking function add up to at most `N(N-1)/2` -/
theorem park_le {σ : Equiv.Perm (Fin N)} {f : Fin N → Fin N} (hf : f ∈ PFix N σ) : ∑ i, (f i : ℕ) ≤ N * (N - 1) / 2 := by
  have h1 := (mem_filter.mp hf).2.1
  have h2 : ∀ i, (f i : ℕ) = ∑ u ∈ range N, if u < (f i : ℕ) then 1 else 0 := by
    intro i
    rw [← card_filter]
    have : (range N).filter (fun u => u < (f i : ℕ)) = range (f i) := by
      ext u; rw [mem_filter, mem_range, mem_range]; have := (f i).isLt; omega
    rw [this, card_range]
  rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_comm]
  have h3 : ∀ u ∈ range N, (∑ i, if u < (f i : ℕ) then 1 else 0) ≤ N - 1 - u := by
    intro u hu
    rw [mem_range] at hu
    have h4 := h1 (u + 1) (by omega)
    rw [← card_filter]
    have h5 : (univ.filter fun i => (f i : ℕ) < u + 1).card + (univ.filter fun i => ¬ (f i : ℕ) < u + 1).card = N := by
      rw [Finset.card_filter_add_card_filter_not]; simp
    have h6 : (univ.filter fun i => u < (f i : ℕ)) = univ.filter fun i => ¬ (f i : ℕ) < u + 1 := by
      ext i; simp only [mem_filter, mem_univ, true_and]; omega
    rw [h6]; omega
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_range_reflect (fun u => u) N, Finset.sum_range_id]

/-- the closed value at a reflection (`o`, `e` = numbers of odd and even cycles, `b` = letters in odd cycles) -/
noncomputable def reflVal (σ : Equiv.Perm (Fin N)) : ℚ :=
  zz (oN σ) * (if eN σ = 0 then 1 else ((bN σ : ℚ) + 1) * ((N : ℚ) + 1) ^ (eN σ - 1))

theorem Dl_refl_val (hH : HaimanOne N) (k : ℕ) (σ : Equiv.Perm (Fin N)) :
    Dl (Sm * Rm N k) σ = (((-1) ^ (eN σ + (N - oN σ) / 2) * reflVal σ : ℚ) : ℂ) := by
  rw [Dl_refl, hH σ (-1)]
  have h1 : ∀ f ∈ PFix N σ, (-1 : ℂ) ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ)) =
      (((-1 : ℚ) ^ (N * (N - 1) / 2) * (-1) ^ (∑ i, (f i : ℕ)) : ℚ) : ℂ) := by
    intro f hf
    have h2 := park_le hf
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
    rw [hd, Nat.add_sub_cancel_left, pow_add]
    push_cast
    have : ((-1 : ℂ) ^ (∑ i, (f i : ℕ))) * (-1) ^ (∑ i, (f i : ℕ)) = 1 := by rw [← mul_pow]; simp
    linear_combination (-(-1 : ℂ) ^ d) * this
  rw [Finset.sum_congr rfl h1, ← Rat.cast_sum, ← Finset.mul_sum, park_signed]
  have h3 : ((Equiv.Perm.sign σ : ℤ) : ℂ) = (((Equiv.Perm.sign σ : ℤ) : ℚ) : ℂ) := by push_cast; rfl
  rw [h3, sign_eN, ← Rat.cast_mul]
  congr 1
  unfold reflVal
  rw [pow_add, ← sign_exp]; ring

/-! ### rotations -/

/-- the multiplicity of the eigenvalue `q` of `σ` on the reflection representation: the number of cycles `C` with `q^|C| = 1`,
less one if `q = 1` -/
noncomputable def mult (q : ℂ) (σ : Equiv.Perm (Fin N)) : ℕ :=
  ((cycs σ).filter (fun C => q ^ C.card = 1)).card - (if q = 1 then 1 else 0)

theorem geom_val {ν : ℂ} (h : ν ^ (N + 2) = 1) :
    ∑ j ∈ range (N + 1), ν ^ j = if ν = 1 then ((N : ℂ) + 1) else -ν⁻¹ := by
  split_ifs with h1
  · subst h1; simp
  · have h0 : ν ≠ 0 := by rintro rfl; simp at h
    have h2 : ν - 1 ≠ 0 := sub_ne_zero.mpr h1
    apply mul_right_cancel₀ h2
    rw [geom_sum_mul]
    field_simp
    rw [show N + 2 = (N + 1) + 1 by ring, pow_succ] at h
    linear_combination h

theorem zN_pow (N : ℕ) : zN N ^ (N + 2) = 1 := by
  unfold zN
  rw [← Complex.exp_nat_mul]
  have h : ((N : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : N + 2 ≠ 0)
  rw [show ((N + 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((N : ℂ) + 2)) = 2 * Real.pi * Complex.I by push_cast; field_simp]
  exact Complex.exp_two_pi_mul_I

theorem zN_half (hN : 0 < N) : zN N ^ (N * (N - 1) / 2 + (N - 1)) = (-1) ^ (N - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h2 : 2 * ((n + 1) * (n + 1 - 1) / 2 + (n + 1 - 1)) = n * (n + 3) := by
    have h3 : 2 ∣ (n + 1) * n := by rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
    obtain ⟨c, hc⟩ := h3
    rw [Nat.add_sub_cancel, hc, Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith
  generalize (n + 1) * (n + 1 - 1) / 2 + (n + 1 - 1) = m at h2
  unfold zN
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, Nat.add_sub_cancel]
  congr 1
  have h : (((n + 1 : ℕ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : n + 1 + 2 ≠ 0)
  have h4 : (2 : ℂ) * m = n * (n + 3) := by exact_mod_cast h2
  field_simp
  push_cast
  linear_combination h4

theorem card_cycs (σ : Equiv.Perm (Fin N)) : (cycs σ).card = oN σ + eN σ := by
  unfold oN eN
  rw [add_comm, ← Finset.card_filter_add_card_filter_not (s := cycs σ) (fun C => Even C.card)]
  congr 2
  exact Finset.filter_congr fun C _ => Nat.not_even_iff_odd

/-- `Σ(R^k) (-1)^(N-1) (-N-1)^mult`, `Σ(R^k) = (-1)^(k(N-1))`. -/
theorem Dl_rot_val (hN : 0 < N) (hH : HaimanInv N) (k : ℕ) (σ : Equiv.Perm (Fin N)) :
    Dl (Rm N k) σ = (-1) ^ (k * (N - 1)) * ((-1) ^ (N - 1) * (-(N : ℂ) - 1) ^ mult (zN N ^ k) σ) := by
  have hq0 := zN_ne N k
  have hqN : (zN N ^ k) ^ (N + 2) = 1 := by rw [← pow_mul, mul_comm, pow_mul, zN_pow, one_pow]
  have hqh : (zN N ^ k) ^ (N * (N - 1) / 2) * (zN N ^ k) ^ (N - 1) = (-1) ^ (k * (N - 1)) := by
    rw [← pow_add, ← pow_mul, mul_comm k, pow_mul, zN_half hN, ← pow_mul, mul_comm]
  have hH' := hH σ (zN N ^ k) hq0
  change _ * _ * Dl (Rm N k) σ = _ at hH'
  generalize Dl (Rm N k) σ = D at hH' ⊢
  generalize zN N ^ k = q at *
  set T := (cycs σ).filter (fun C => q ^ C.card = 1) with hT
  set U := (cycs σ).filter (fun C => ¬ q ^ C.card = 1) with hU
  have hTU : T.card + U.card = (cycs σ).card := Finset.card_filter_add_card_filter_not _
  have hprod : ∏ C ∈ cycs σ, ∑ j ∈ range (N + 1), (q ^ C.card) ^ j = ((N : ℂ) + 1) ^ T.card * ((-1) ^ U.card * (q ^ N)⁻¹) := by
    have e1 : ∀ C ∈ cycs σ, ∑ j ∈ range (N + 1), (q ^ C.card) ^ j = if q ^ C.card = 1 then ((N : ℂ) + 1) else -(q ^ C.card)⁻¹ :=
      fun C _ => geom_val (by rw [← pow_mul, mul_comm, pow_mul, hqN, one_pow])
    rw [Finset.prod_congr rfl e1, Finset.prod_ite, Finset.prod_const]
    congr 1
    have e2 : ∏ C ∈ cycs σ, (q ^ C.card)⁻¹ = (q ^ N)⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2; exact wS_cycs σ
    have e3 : ∏ C ∈ T, (q ^ C.card)⁻¹ = 1 := Finset.prod_eq_one fun C hC => by rw [(mem_filter.mp hC).2, inv_one]
    rw [← Finset.prod_filter_mul_prod_filter_not (cycs σ) (fun C => q ^ C.card = 1), e3, one_mul] at e2
    rw [← e2, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun C _ => by ring
  rw [hprod, geom_val hqN] at hH'
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) = (-1) ^ eN σ := by
    have := congrArg (fun x : ℚ => (x : ℂ)) (sign_eN σ)
    push_cast at this; exact this
  rw [hs] at hH'
  obtain ⟨d, hd⟩ := oN_parity σ
  have hc := card_cycs σ
  have hNpos : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  have sgn1 : ∀ a b : ℕ, (∃ m, a + b = 2 * m) → (-1 : ℂ) ^ a = (-1) ^ b := by
    rintro a b ⟨m, hm⟩
    have h1 : (-1 : ℂ) ^ a * (-1) ^ b = 1 := by rw [← pow_add, hm, pow_mul]; simp
    have h2 : (-1 : ℂ) ^ b * (-1) ^ b = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℂ) ^ a = (-1) ^ a * ((-1) ^ b * (-1) ^ b) := by rw [h2, mul_one]
      _ = (-1) ^ b := by rw [← mul_assoc, h1, one_mul]
  have hneg : ∀ m : ℕ, (-(N : ℂ) - 1) ^ m = (-1) ^ m * ((N : ℂ) + 1) ^ m := by
    intro m; rw [← mul_pow]; congr 1; ring
  have hqpow : q ^ N = q ^ (N - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hN]
  have hA := pow_ne_zero (N * (N - 1) / 2) hq0
  have hB := pow_ne_zero (N - 1) hq0
  rw [← hqh, hneg]
  have hsq : ((-1 : ℂ) ^ (k * (N - 1))) * (-1) ^ (k * (N - 1)) = 1 := by rw [← mul_pow]; simp
  rw [← hqh] at hsq
  unfold mult
  rw [← hT]
  by_cases h1 : q = 1
  · have hU0 : U.card = 0 := by
      rw [card_eq_zero, hU, Finset.filter_eq_empty_iff]; intro C _; simp [h1]
    have hTp : 0 < T.card := by
      rw [card_pos]
      exact ⟨cyO σ ⟨0, hN⟩, mem_filter.mpr ⟨cyO_mem σ _, by simp [h1]⟩⟩
    rw [if_pos h1] at hH' ⊢
    subst h1
    simp only [one_pow, one_mul, inv_one, mul_one, hU0, pow_zero] at hH' ⊢
    obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 := ⟨T.card - 1, by omega⟩
    rw [hm, pow_succ] at hH'
    rw [hm, Nat.add_sub_cancel]
    apply mul_left_cancel₀ hNpos
    rw [hH', sgn1 (eN σ) (N - 1 + m) ⟨d + eN σ + oN σ - 1, by omega⟩, pow_add]; ring
  · rw [if_neg h1] at hH' ⊢
    rw [Nat.sub_zero]
    set A := q ^ (N * (N - 1) / 2) with hAd
    set B := q ^ (N - 1) with hBd
    rw [hqpow] at hH'
    have h5 : A * D = -((-1) ^ (eN σ) * (((N : ℂ) + 1) ^ T.card * ((-1) ^ U.card * B⁻¹))) := by
      apply mul_right_cancel₀ (inv_ne_zero hq0)
      rw [mul_inv] at hH'
      linear_combination -hH'
    have h6 : D = -((-1) ^ (eN σ) * (-1) ^ U.card) * ((N : ℂ) + 1) ^ T.card * (A * B) := by
      apply mul_left_cancel₀ hA
      rw [h5]
      have h7 : B⁻¹ = A * (A * B) := by
        rw [eq_comm]; apply eq_inv_of_mul_eq_one_left; linear_combination hsq
      rw [h7]; ring
    have h8 : -((-1 : ℂ) ^ (eN σ) * (-1) ^ U.card) = (-1) ^ (N - 1) * (-1) ^ T.card := by
      have := sgn1 (eN σ + U.card + 1) (N - 1 + T.card) ⟨d + eN σ + oN σ, by omega⟩
      rw [pow_succ, pow_add, pow_add] at this
      linear_combination this
    rw [h6, h8]; ring

end DC13

namespace DC13
open Finset F1 F16 P4TR
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the matrix by which `F` acts on the pairs `(X_i, Y_i)`: `S` swaps, `R` is `diag(z, 1/z)`, `z = exp(2 π i/(N + 2))` -/
noncomputable def Fm (N : ℕ) : Refl → Matrix (Fin 2) (Fin 2) ℂ
  | Refl.S => Sm
  | Refl.SR => Sm * Rm N 1

theorem Rm_zero (N : ℕ) : Rm N 0 = 1 := by
  unfold Rm; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `trace(φ_top) * (-1)^|J'|` is `Λ(F, w) Σ(F)`. -/
theorem refl_half {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (hH : HaimanOne (n + 1))
    (F : Refl) (w : Equiv.Perm (Fin (n + 1))) :
    (∃ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), ∀ v, (g v).1 = Tmap χ F w v.1) ∧
    ∀ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), (∀ v, (g v).1 = Tmap χ F w v.1) →
      (∃ φ, LTJ.Induced (QA hn cs χ) g φ) ∧
      ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
        ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * LTJ.sg (LTJ.nJ' (QA hn cs χ) F) : ℚ) : ℂ) = Dl (Fm (n + 1) F) w := by
  have hS := SG4F.unitProof_SG4F (n + 1) (by omega) (QA hn cs χ) (MulEquiv.refl _)
    (fun i => ⟨i.castSucc, i.succ, (Fin.castSucc_lt_succ).ne, hcs i⟩) F w
  refine ⟨hS.1, fun g hg => ⟨(hS.2 g hg).1, fun φ hφ => ?_⟩⟩
  have h1 := (hS.2 g hg).2 φ hφ
  rw [h1]
  have h2 : Dl (Fm (n + 1) F) w = Dl (Sm * Rm (n + 1) (match F with | Refl.S => 0 | Refl.SR => 1)) w := by
    cases F
    · simp only [Fm, Rm_zero, mul_one]
    · rfl
  rw [h2, Dl_refl_val hH]
  congr 1
  have h3 : SG3N.NF (QA hn cs χ) F ((MulEquiv.refl (Equiv.Perm (Fin (n + 1)))).symm w) = reflVal w := by
    have := NF_typeA hn cs hcs χ F w
    refine Eq.trans this ?_
    unfold reflVal
    push_cast
    rw [show ((n : ℚ) + 1 + 1) = (n : ℚ) + 2 by ring]
    rfl
  have h4 : SG4BR.le w = eN w := by rw [eN_eq]; unfold SG4BR.le; congr
  have h5 : SG4BR.lo w = oN w := by rw [oN_eq]; unfold SG4BR.lo; congr
  rw [h4, h5]
  refine congrArg₂ _ ?_ h3
  unfold LTJ.sg
  rw [← Nat.cast_add, zpow_natCast]
  push_cast; rfl

end DC13

namespace DC13
open Finset F1 F16 P4TR
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- for every
`k` and `w`, every vertex permutation `g = R^k ∘ w` and every induced family `φ`, the trace on the top reduced homology is
`(-1)^n (-N - 1)^(dim ker(w - z^k))`. -/
def ROT {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))) (χ : Bicolouring cs) : Prop :=
  ∀ (k : ℕ) (w : Equiv.Perm (Fin (n + 1))) (g : Equiv.Perm (LTJ.Vt (QA hn cs χ))),
    (∀ v, (g v).1 = (Rx χ)^[k] (act cs w v.1)) → ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
      ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) : ℚ) : ℂ) =
        (-1) ^ n * (-((n + 1 : ℕ) : ℂ) - 1) ^ mult (zN (n + 1) ^ k) w

/-- **Conjecture 1.3 at the rotations**: `Λ(R^k, w) Σ(R^k) = Δ(R^k, w)`, `Σ(R^k) = (-1)^(k n)`. -/
theorem rot_half {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (χ : Bicolouring cs) (hH : HaimanInv (n + 1)) (hR : ROT hn cs χ) (k : ℕ) (w : Equiv.Perm (Fin (n + 1)))
    (g : Equiv.Perm (LTJ.Vt (QA hn cs χ))) (hg : ∀ v, (g v).1 = (Rx χ)^[k] (act cs w v.1)) (φ : _)
    (hφ : LTJ.Induced (QA hn cs χ) g φ) :
    ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) : ℚ) : ℂ) * (-1) ^ (k * n) = Dl (Rm (n + 1) k) w := by
  rw [hR k w g hg φ hφ, Dl_rot_val (by omega) hH k w, Nat.add_sub_cancel]
  push_cast; ring

theorem conj13 {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs)
    (h1 : HaimanOne (n + 1)) (h2 : HaimanInv (n + 1)) (hR : ROT hn cs χ) :
    (∀ (F : Refl) (w : Equiv.Perm (Fin (n + 1))) (g : Equiv.Perm (LTJ.Vt (QA hn cs χ))), (∀ v, (g v).1 = Tmap χ F w v.1) →
      ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
        ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * LTJ.sg (LTJ.nJ' (QA hn cs χ) F) : ℚ) : ℂ) =
          Dl (Fm (n + 1) F) w) ∧
    (∀ (k : ℕ) (w : Equiv.Perm (Fin (n + 1))) (g : Equiv.Perm (LTJ.Vt (QA hn cs χ))),
      (∀ v, (g v).1 = (Rx χ)^[k] (act cs w v.1)) → ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
        ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) : ℚ) : ℂ) * (-1) ^ (k * n) = Dl (Rm (n + 1) k) w) :=
  ⟨fun F w g hg φ hφ => ((refl_half hn cs hcs χ h1 F w).2 g hg).2 φ hφ,
   fun k w g hg φ hφ => rot_half hn cs χ h2 hR k w g hg φ hφ⟩

end DC13
