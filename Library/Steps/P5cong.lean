/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5CONG

/-- The orbit of `m ≥ 2` labels: the nonzero solutions of `2k = 0` and of `2k = 1` in `ZMod m`. -/
def HALF : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ k : ZMod m,
    ((k ≠ 0 ∧ 2 * k = 0) ↔ (Even m ∧ k = ((m / 2 : ℕ) : ZMod m))) ∧
    ((k ≠ 0 ∧ 2 * k = 1) ↔ (Odd m ∧ k = (((m + 1) / 2 : ℕ) : ZMod m)))

/-- The orbit of `2m` labels: `2k = 1` has no solution, and `2k = 0` exactly for `k = 0` and `k = m`. -/
def DOUBLE : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ k : ZMod (2 * m),
    2 * k ≠ 1 ∧ (2 * k = 0 ↔ (k = 0 ∨ k = ((m : ℕ) : ZMod (2 * m))))

def UNIT_P5CONG : Prop := HALF ∧ DOUBLE

end P5CONG

namespace HXP5CONGAux

private theorem eq_natCast_iff_val_eq {n : ℕ} [NeZero n] (k : ZMod n) {r : ℕ}
    (hr : r < n) : k = (r : ZMod n) ↔ k.val = r := by
  rw [← (ZMod.val_injective n).eq_iff, ZMod.val_natCast_of_lt hr]

private theorem doubled_residues {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) :
    (2 * k = 0 ↔ k.val = 0 ∨ 2 * k.val = n) ∧
    (2 * k = 1 ↔ 2 * k.val = n + 1) := by
  constructor
  · rw [ZMod.val_eq_zero k, two_mul k, ← neg_eq_iff_add_eq_zero]
    exact ZMod.neg_eq_self_iff k
  · have : NeZero n := ⟨by omega⟩
    have hk : k.val < n := ZMod.val_lt k
    have hn' : 1 < n := by omega
    rw [← ZMod.val_eq_one hn' (2 * k), two_mul k, ZMod.val_add, ← two_mul k.val]
    -- Doubling the least representative requires at most one subtraction of the modulus.
    by_cases hlt : 2 * k.val < n
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have hle : n ≤ 2 * k.val := by omega
      have hsub : 2 * k.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub]
      omega

private theorem half_congruences : P5CONG.HALF := by
  intro m hm k
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hzero, hone⟩ := doubled_residues hm k
  have hnonzero : k ≠ 0 ↔ k.val ≠ 0 := not_congr (ZMod.val_eq_zero k).symm
  have hfloor : m / 2 < m := by omega
  have hceil : (m + 1) / 2 < m := by omega
  rw [hzero, hone, hnonzero,
    eq_natCast_iff_val_eq k hfloor, eq_natCast_iff_val_eq k hceil]
  constructor
  · constructor
    · rintro ⟨hne, hk⟩
      exact ⟨⟨k.val, by omega⟩, by omega⟩
    · rintro ⟨⟨v, hv⟩, hk⟩
      exact ⟨by omega, Or.inr (by omega)⟩
  · constructor
    · rintro ⟨_, hk⟩
      exact ⟨⟨k.val - 1, by omega⟩, by omega⟩
    · rintro ⟨⟨v, hv⟩, hk⟩
      exact ⟨by omega, by omega⟩

private theorem double_congruences : P5CONG.DOUBLE := by
  intro m hm k
  have : NeZero (2 * m) := ⟨by omega⟩
  have hn : 2 ≤ 2 * m := by omega
  obtain ⟨hzero, hone⟩ := doubled_residues hn k
  have hmid : m < 2 * m := by omega
  constructor
  · exact (not_congr hone).2 (by omega)
  · rw [hzero, ← ZMod.val_eq_zero k, eq_natCast_iff_val_eq k hmid]
    omega

end HXP5CONGAux

theorem P5CONG.unitProof_P5CONG : P5CONG.UNIT_P5CONG := by
  exact ⟨HXP5CONGAux.half_congruences, HXP5CONGAux.double_congruences⟩
