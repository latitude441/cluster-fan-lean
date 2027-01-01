/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base047.Basic
public import Library.Base047.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F47

namespace HalfApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-! ### Arithmetic of the residues `(i + 2k) mod n` with a variable modulus `n = h + 2` -/

/-- No wrap: if `x mod n + 2 < n` then `(x + 2) / n = x / n`. -/
theorem div_step_low {x n : ℕ} (hn : 0 < n) (hx : x % n + 2 < n) : (x + 2) / n = x / n := by
  have h1 := Nat.div_add_mod x n
  have h2 : x + 2 = (x % n + 2) + n * (x / n) := by omega
  rw [h2, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, zero_add]

/-- Wrap: if `n ≤ x mod n + 2` (and `2 ≤ n`) then `(x + 2) / n = x / n + 1`. -/
theorem div_step_top {x n : ℕ} (hn : 2 ≤ n) (hx : n ≤ x % n + 2) : (x + 2) / n = x / n + 1 := by
  have h1 := Nat.div_add_mod x n
  have h2 := Nat.mod_lt x (by omega : 0 < n)
  have h3 : n * (x / n + 1) = n * (x / n) + n := Nat.mul_succ n (x / n)
  have h4 : x + 2 = (x % n + 2 - n) + n * (x / n + 1) := by omega
  rw [h4, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), zero_add]

/-- For `x < 2 n`: `x mod n` is `x` (if `x < n`) or `x - n`. -/
theorem mod_of_lt_two_mul {x n : ℕ} (hx : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ### The key invariant (uniform; any parity of `h`) -/

/-- any parity of `h`; no irreducibility: for `a ∈ Π^(i)`, `i ≤ h + 1`,
and `q_k = (i + 2k) / (h + 2)` (the number of top-level steps among the first `k`): `q_k ≤ k` and
`R^k a = (-1)^(q_k) σ(c^(k - q_k)) a`. Step: `R^k a ∈ Π^((i + 2k) mod (h + 2))` (`Shared.lev_iterate`); below `h`,
`R = σ(c)` (`Shared.rphi_low`) and `q` stays; on `h`, `h + 1`, `R = -1` (`Shared.rphi_top`) and `q` grows by one. -/
theorem iterate_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {i : ℕ} (hi : i ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ i) (k : ℕ) :
    (i + 2 * k) / (χ.order + 2) ≤ k ∧
      (Rphi χ)^[k] a = ((-1 : ℝ) ^ ((i + 2 * k) / (χ.order + 2))) •
        F16.CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (k - (i + 2 * k) / (χ.order + 2))) a := by
  induction k with
  | zero =>
    have h0 : (i + 2 * 0) / (χ.order + 2) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]
    refine ⟨le_rfl, ?_⟩
    rw [Function.iterate_zero_apply, pow_zero, one_smul, Nat.sub_self, pow_zero,
      F16.Glue.geometricRepresentation_one_apply]
  | succ k ih =>
    obtain ⟨hq, hk⟩ := ih
    have hmem := Shared.lev_iterate cs χ hL hi ha k
    have hn : 0 < χ.order + 2 := by omega
    have hr := Nat.mod_lt (i + 2 * k) hn
    have he : i + 2 * (k + 1) = i + 2 * k + 2 := by ring
    rw [Function.iterate_succ_apply', he]
    by_cases hlow : (i + 2 * k) % (χ.order + 2) < χ.order
    · -- a low level: `R = σ(c)` there, no wrap
      have hd := div_step_low hn (by omega : (i + 2 * k) % (χ.order + 2) + 2 < χ.order + 2)
      rw [hd]
      refine ⟨by omega, ?_⟩
      rw [Shared.rphi_low cs χ hL hlow hmem, hk, map_smul,
        ← F16.Glue.geometricRepresentation_mul_apply, ← pow_succ',
        show k + 1 - (i + 2 * k) / (χ.order + 2) = k - (i + 2 * k) / (χ.order + 2) + 1 by omega]
    · -- a top level: `R = -1` there, wrap
      have hd := div_step_top (by omega : 2 ≤ χ.order + 2)
        (by omega : χ.order + 2 ≤ (i + 2 * k) % (χ.order + 2) + 2)
      rw [hd]
      refine ⟨by omega, ?_⟩
      have htop : (Rphi χ)^[k] a ∈ lev χ χ.order ∪ lev χ (χ.order + 1) := by
        rcases (show (i + 2 * k) % (χ.order + 2) = χ.order ∨
            (i + 2 * k) % (χ.order + 2) = χ.order + 1 by omega) with h1 | h1
        · rw [h1] at hmem
          exact Or.inl hmem
        · rw [h1] at hmem
          exact Or.inr hmem
      rw [Shared.rphi_top cs χ hL htop, hk, pow_succ, mul_neg_one, neg_smul,
        show k + 1 - ((i + 2 * k) / (χ.order + 2) + 1) = k - (i + 2 * k) / (χ.order + 2) by omega]

/-- `R^k a` lies on a top level `Π^(h) ∪ Π^(h+1)` iff
`h ≤ (i + 2k) mod (h + 2)` (`Shared.lev_iterate`, `Shared.lev_unique`). -/
theorem top_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {i : ℕ} (hi : i ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ i) (k : ℕ) :
    (Rphi χ)^[k] a ∈ lev χ χ.order ∪ lev χ (χ.order + 1) ↔ χ.order ≤ (i + 2 * k) % (χ.order + 2) := by
  have hk := Shared.lev_iterate cs χ hL hi ha k
  have hr := Nat.mod_lt (i + 2 * k) (by omega : 0 < χ.order + 2)
  constructor
  · rintro (h1 | h1)
    · have h2 : (i + 2 * k) % (χ.order + 2) = χ.order :=
        Shared.lev_unique cs χ hL (by omega) (by omega) hk h1
      omega
    · have h2 : (i + 2 * k) % (χ.order + 2) = χ.order + 1 :=
        Shared.lev_unique cs χ hL (by omega) le_rfl hk h1
      omega
  · intro h1
    rcases (show (i + 2 * k) % (χ.order + 2) = χ.order ∨
        (i + 2 * k) % (χ.order + 2) = χ.order + 1 by omega) with h2 | h2
    · rw [h2] at hk
      exact Or.inl hk
    · rw [h2] at hk
      exact Or.inr hk

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `h` even; no irreducibility: for every almost positive root `a`, exactly one
`k < L = (h + 2) / 2` has `R^k a` on a top level `Π^(h) ∪ Π^(h+1)`. -/
theorem top_once [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (heven : Even χ.order) :
    ∀ a ∈ aPos cs, ∃! k, k < (χ.order + 2) / 2 ∧
      (Rphi χ)^[k] a ∈ lev χ χ.order ∪ lev χ (χ.order + 1) := by
  intro a ha
  obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL.2.1 a ha
  obtain ⟨m, hm⟩ := heven
  refine ⟨(χ.order + 1 - i) / 2, ⟨by omega, (top_iff cs χ hL hi hai _).2 ?_⟩, ?_⟩
  · rw [Nat.mod_eq_of_lt (show i + 2 * ((χ.order + 1 - i) / 2) < χ.order + 2 by omega)]
    omega
  · rintro k ⟨hk, hk2⟩
    rw [top_iff cs χ hL hi hai, mod_of_lt_two_mul (show i + 2 * k < 2 * (χ.order + 2) by omega)] at hk2
    split_ifs at hk2 <;> omega

theorem rhalf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) (heven : Even χ.order) :
    ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a =
      -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a) := by
  intro a ha
  obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL.2.1 a ha

  have hw0 : F16.longest cs Set.univ = (χ.prod true * χ.prod false) ^ (χ.order / 2) :=
    (F20.path_COR cs hirr (F20.Glue.ofF16 χ)).1 heven
  obtain ⟨m, hm⟩ := heven
  have hinv := (iterate_eq cs χ hL hi hai ((χ.order + 2) / 2)).2
  have hq : (i + 2 * ((χ.order + 2) / 2)) / (χ.order + 2) = 1 := by
    rw [show i + 2 * ((χ.order + 2) / 2) = i + (χ.order + 2) by omega,
      Nat.add_div_right _ (by omega : 0 < χ.order + 2), Nat.div_eq_of_lt (by omega : i < χ.order + 2)]
  rw [hq, show (χ.order + 2) / 2 - 1 = χ.order / 2 by omega, pow_one, neg_one_smul] at hinv
  rw [hinv, hw0]

end Exports

end HalfApi

end F47
