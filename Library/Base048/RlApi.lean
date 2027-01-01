/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base048.Basic
public import Library.Base016.Main
public import Library.Base009.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F48.RlApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ## Exports -/

theorem reflLength_eq_F9 (cs : CoxeterSystem M W) (w : W) : reflLength cs w = F9.reflLength cs w := rfl

theorem reflLength_eq_finrank [Finite W] (cs : CoxeterSystem M W) (w : W) :
    reflLength cs w =
      Module.finrank ℝ (LinearMap.range (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) :=
  F9.carter_reflLength cs w

theorem reflLength_add_finrank_ker [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    reflLength cs w +
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) =
      Fintype.card B :=
  F9.carter_reflLength_add_finrank_ker cs w

/-- a product of `k` reflections has `l ≤ k`. -/
theorem reflLength_le_length (cs : CoxeterSystem M W) (ts : List W) (hts : ∀ t ∈ ts, cs.IsReflection t) :
    reflLength cs ts.prod ≤ ts.length :=
  F9.Carter.reflLength_le_length cs ts hts rfl

/-- a reduced reflection word exists. -/
theorem exists_list_reflLength (cs : CoxeterSystem M W) (w : W) :
    ∃ ts : List W, ts.length = reflLength cs w ∧ (∀ t ∈ ts, cs.IsReflection t) ∧ ts.prod = w :=
  F9.Carter.exists_list_reflLength cs w

theorem reflLength_one (cs : CoxeterSystem M W) : reflLength cs (1 : W) = 0 :=
  F9.Carter.reflLength_one cs

/-- `l(w) = 0` iff `w = 1`. -/
theorem reflLength_eq_zero_iff (cs : CoxeterSystem M W) (w : W) : reflLength cs w = 0 ↔ w = 1 := by
  constructor
  · intro h
    obtain ⟨ts, hl, -, hp⟩ := exists_list_reflLength cs w
    have h0 := List.eq_nil_of_length_eq_zero (hl.trans h)
    rw [← hp, h0, List.prod_nil]
  · rintro rfl
    exact reflLength_one cs

/-- the product of a conjugated list is the conjugate of the product. -/
theorem prod_map_conj_aux (g : W) (ts : List W) :
    (ts.map (fun t => g * t * g⁻¹)).prod = g * ts.prod * g⁻¹ := by
  induction ts with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    group

/-- `l(w⁻¹) = l(w)`. -/
theorem reflLength_inv (cs : CoxeterSystem M W) (w : W) : reflLength cs w⁻¹ = reflLength cs w := by
  have key : ∀ v : W, reflLength cs v⁻¹ ≤ reflLength cs v := by
    intro v
    obtain ⟨ts, hl, hts, hp⟩ := exists_list_reflLength cs v
    have h := reflLength_le_length cs ((ts.map (fun t => t⁻¹)).reverse) (by
      intro t ht
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      exact (hts t' ht').isReflection_inv)
    rw [← List.prod_inv_reverse, hp, List.length_reverse, List.length_map, hl] at h
    exact h
  refine le_antisymm (key w) ?_
  have h2 := key w⁻¹
  rwa [inv_inv] at h2

/-- `l(g w g⁻¹) = l(w)`. -/
theorem reflLength_conj (cs : CoxeterSystem M W) (g w : W) :
    reflLength cs (g * w * g⁻¹) = reflLength cs w := by
  have key : ∀ g v : W, reflLength cs (g * v * g⁻¹) ≤ reflLength cs v := by
    intro g v
    obtain ⟨ts, hl, hts, hp⟩ := exists_list_reflLength cs v
    have h := reflLength_le_length cs (ts.map (fun t => g * t * g⁻¹)) (by
      intro t ht
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact (hts t' ht').conj g)
    rw [prod_map_conj_aux, hp, List.length_map, hl] at h
    exact h
  refine le_antisymm (key g w) ?_
  have h2 := key g⁻¹ (g * w * g⁻¹)
  rwa [show g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w by group] at h2

/-- subadditivity `l(u w) ≤ l(u) + l(w)`. -/
theorem reflLength_mul_le (cs : CoxeterSystem M W) (u w : W) :
    reflLength cs (u * w) ≤ reflLength cs u + reflLength cs w := by
  obtain ⟨us, hul, hus, hup⟩ := exists_list_reflLength cs u
  obtain ⟨ws, hwl, hws, hwp⟩ := exists_list_reflLength cs w
  have := reflLength_le_length cs (us ++ ws) (by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    exacts [hus t h, hws t h])
  rw [List.prod_append, hup, hwp, List.length_append] at this
  omega

/-- A reflection has `l = 1`. -/
theorem reflLength_of_isReflection (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    reflLength cs t = 1 := by
  have h1 : reflLength cs t ≤ 1 := by
    have h := reflLength_le_length cs [t] (by simpa using ht)
    simpa using h
  have h0 : reflLength cs t ≠ 0 := by
    intro h
    rw [reflLength_eq_zero_iff] at h
    have hodd := ht.odd_length
    rw [h, cs.length_one] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  omega

/-- the Coxeter length of a product of reflections has the parity of the number
of factors. -/
theorem length_prod_mod_two_aux (cs : CoxeterSystem M W) :
    ∀ ts : List W, (∀ t ∈ ts, cs.IsReflection t) → cs.length ts.prod % 2 = ts.length % 2
  | [], _ => by simp
  | a :: l, h => by
    have ha : cs.IsReflection a := h a (by simp)
    have hl := length_prod_mod_two_aux cs l (fun t ht => h t (by simp [ht]))
    have hmul := cs.length_mul_mod_two a l.prod
    obtain ⟨k, hk⟩ := ha.odd_length
    rw [List.prod_cons, List.length_cons]
    omega

/-- Parity: `l(w) ≡ ℓ(w) (mod 2)` (Coxeter length `cs.length`). -/
theorem reflLength_mod_two (cs : CoxeterSystem M W) (w : W) :
    reflLength cs w % 2 = cs.length w % 2 := by
  obtain ⟨ts, hl, hts, hp⟩ := exists_list_reflLength cs w
  have h := length_prod_mod_two_aux cs ts hts
  rw [hp] at h
  rw [← hl]
  exact h.symm

/-- `l(t w) = l(w) ± 1` for a reflection `t`. -/
theorem reflLength_reflection_mul (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) (w : W) :
    reflLength cs (t * w) + 1 = reflLength cs w ∨ reflLength cs (t * w) = reflLength cs w + 1 := by
  have h1 : reflLength cs (t * w) ≤ reflLength cs w + 1 := by
    have h := reflLength_mul_le cs t w
    rw [reflLength_of_isReflection cs ht] at h
    omega
  have h2 : reflLength cs w ≤ reflLength cs (t * w) + 1 := by
    have h := reflLength_mul_le cs t (t * w)
    rw [reflLength_of_isReflection cs ht, ← mul_assoc, ht.mul_self, one_mul] at h
    omega
  have h3 := reflLength_mod_two cs (t * w)
  have h4 := reflLength_mod_two cs w
  have h5 := cs.length_mul_mod_two t w
  obtain ⟨k, hk⟩ := ht.odd_length
  omega

/-- `l(w t) = l(w) ± 1` for a reflection `t`. -/
theorem reflLength_mul_reflection (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) (w : W) :
    reflLength cs (w * t) + 1 = reflLength cs w ∨ reflLength cs (w * t) = reflLength cs w + 1 := by
  have h := reflLength_reflection_mul cs ht w⁻¹
  have e : w * t = (t * w⁻¹)⁻¹ := by rw [mul_inv_rev, ht.inv, inv_inv]
  rw [e, reflLength_inv cs (t * w⁻¹)]
  rw [reflLength_inv cs w] at h
  exact h

/-- `l(w) ≤ n` (Carter). -/
theorem reflLength_le_card [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    reflLength cs w ≤ Fintype.card B := by
  have := reflLength_add_finrank_ker cs w
  omega

/-- the definition of the absolute order. -/
theorem absLe_iff (cs : CoxeterSystem M W) (u w : W) :
    absLe cs u w ↔ reflLength cs u + reflLength cs (u⁻¹ * w) = reflLength cs w := Iff.rfl

theorem absLe_refl (cs : CoxeterSystem M W) (w : W) : absLe cs w w := by
  rw [absLe_iff, inv_mul_cancel, reflLength_one, add_zero]

theorem absLe_one_left (cs : CoxeterSystem M W) (w : W) : absLe cs 1 w := by
  rw [absLe_iff, reflLength_one, inv_one, one_mul, zero_add]

theorem absLe_trans (cs : CoxeterSystem M W) {u v w : W} (huv : absLe cs u v) (hvw : absLe cs v w) :
    absLe cs u w := by
  rw [absLe_iff] at huv hvw ⊢
  have h1 : reflLength cs (u⁻¹ * w) ≤ reflLength cs (u⁻¹ * v) + reflLength cs (v⁻¹ * w) := by
    have h := reflLength_mul_le cs (u⁻¹ * v) (v⁻¹ * w)
    rwa [show u⁻¹ * v * (v⁻¹ * w) = u⁻¹ * w by group] at h
  have h2 : reflLength cs w ≤ reflLength cs u + reflLength cs (u⁻¹ * w) := by
    have h := reflLength_mul_le cs u (u⁻¹ * w)
    rwa [mul_inv_cancel_left] at h
  omega

theorem absLe_antisymm (cs : CoxeterSystem M W) {u w : W} (huw : absLe cs u w) (hwu : absLe cs w u) :
    u = w := by
  rw [absLe_iff] at huw hwu
  have h0 : reflLength cs (u⁻¹ * w) = 0 := by omega
  rw [reflLength_eq_zero_iff, inv_mul_eq_one] at h0
  exact h0

/-- `u⁻¹ ≤_T w⁻¹` iff `u ≤_T w` (EX's `c⁻¹` against `c`). -/
theorem absLe_inv_iff (cs : CoxeterSystem M W) (u w : W) : absLe cs u⁻¹ w⁻¹ ↔ absLe cs u w := by
  have e : reflLength cs (u⁻¹⁻¹ * w⁻¹) = reflLength cs (u⁻¹ * w) := by
    rw [inv_inv]
    have e2 : u * w⁻¹ = (u * (u⁻¹ * w) * u⁻¹)⁻¹ := by group
    rw [e2, reflLength_inv, reflLength_conj]
  have e3 := reflLength_inv cs u
  have e4 := reflLength_inv cs w
  rw [absLe_iff, absLe_iff, e, e3, e4]

theorem reflLength_le_of_absLe (cs : CoxeterSystem M W) {u w : W} (h : absLe cs u w) :
    reflLength cs u ≤ reflLength cs w := by
  rw [absLe_iff] at h
  omega

/-- `t ≤_T w` iff `l(t w) + 1 = l(w)` for a reflection `t`. -/
theorem absLe_reflection_iff (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) (w : W) :
    absLe cs t w ↔ reflLength cs (t * w) + 1 = reflLength cs w := by
  rw [absLe_iff, reflLength_of_isReflection cs ht, ht.inv]
  omega

/-- Chain step: `u ≤_T w` and `v ≤_T u⁻¹ w` give `u v ≤_T w` with `l(u v) = l(u) + l(v)`. -/
theorem absLe_mul (cs : CoxeterSystem M W) {u v w : W} (hu : absLe cs u w) (hv : absLe cs v (u⁻¹ * w)) :
    absLe cs (u * v) w ∧ reflLength cs (u * v) = reflLength cs u + reflLength cs v := by
  rw [absLe_iff] at hu hv
  have e : (u * v)⁻¹ * w = v⁻¹ * (u⁻¹ * w) := by group
  have h1 := reflLength_mul_le cs u v
  have h2 : reflLength cs w ≤ reflLength cs (u * v) + reflLength cs (v⁻¹ * (u⁻¹ * w)) := by
    have h := reflLength_mul_le cs (u * v) (v⁻¹ * (u⁻¹ * w))
    rwa [show u * v * (v⁻¹ * (u⁻¹ * w)) = w by group] at h
  refine ⟨?_, ?_⟩
  · rw [absLe_iff, e]
    omega
  · omega

end F48.RlApi
