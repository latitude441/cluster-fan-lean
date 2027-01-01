/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.C7rec
public import Library.Steps.Fckosz
public import Library.Steps.Haim313

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Part 1. The Dunkl operators at `c = (N + 1)/N`, products, and the reduced operators. -/

namespace HAIMINV
open MvPolynomial Finset C7Rec

section dunkl
variable {N : ℕ}

theorem dd_mul {i j : Fin N} (h : i ≠ j) (f g : Po ℂ N) :
    dd i j (f * g) = dd i j f * g + sw i j f * dd i j g :=
  eq_dd h (by rw [map_mul]; linear_combination g * mul_dd h f + sw i j f * mul_dd h g)

theorem dd_X_left {i j : Fin N} (h : i ≠ j) : dd i j (X i : Po ℂ N) = 1 :=
  eq_dd h (by rw [sw_X, Equiv.swap_apply_left, mul_one])

theorem dd_X_right {i j : Fin N} (h : i ≠ j) : dd i j (X j : Po ℂ N) = -1 :=
  eq_dd h (by rw [sw_X, Equiv.swap_apply_right]; ring)

theorem dd_X_other {i j k : Fin N} (h : i ≠ j) (h1 : k ≠ i) (h2 : k ≠ j) : dd i j (X k : Po ℂ N) = 0 :=
  eq_dd h (by rw [sw_X, Equiv.swap_apply_of_ne_of_ne h1 h2]; ring)

theorem dd_self (i : Fin N) (f : Po ℂ N) : dd i i f = 0 := by simp [dd]

theorem D_mul (c : ℂ) (i : Fin N) (f g : Po ℂ N) : D c i (f * g) =
    pderiv i f * g + f * pderiv i g - c • ∑ j ∈ univ.erase i, (dd i j f * g + sw i j f * dd i j g) := by
  rw [D_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  congr 1
  · ring
  · congr 1
    exact sum_congr rfl fun j hj => dd_mul (ne_of_mem_erase hj).symm f g

theorem D_X_mul_self (c : ℂ) (i : Fin N) (g : Po ℂ N) :
    D c i (X i * g) = X i * D c i g + g - c • ∑ k ∈ univ.erase i, sw i k g := by
  rw [D_mul, D_apply, pderiv_X_self]
  have h : ∑ j ∈ univ.erase i, (dd i j (X i) * g + sw i j (X i) * dd i j g) =
      X i * ∑ j ∈ univ.erase i, dd i j g + ∑ j ∈ univ.erase i, sw i j g := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hij := (ne_of_mem_erase hj).symm
    rw [dd_X_left hij, sw_X, Equiv.swap_apply_left]
    linear_combination (-1 : Po ℂ N) * mul_dd hij g
  rw [h, smul_add, mul_sub, mul_smul_comm]; ring

theorem D_X_mul_ne (c : ℂ) {i j : Fin N} (hij : i ≠ j) (g : Po ℂ N) :
    D c i (X j * g) = X j * D c i g + c • sw i j g := by
  rw [D_mul, D_apply, pderiv_X_of_ne hij.symm]
  have h : ∑ k ∈ univ.erase i, (dd i k (X j) * g + sw i k (X j) * dd i k g) =
      X j * ∑ k ∈ univ.erase i, dd i k g - sw i j g := by
    have h1 : ∀ k ∈ univ.erase i, (dd i k (X j) * g + sw i k (X j) * dd i k g) =
        X j * dd i k g - if k = j then sw i j g else 0 := by
      intro k hk
      have hik := (ne_of_mem_erase hk).symm
      rw [sw_X]
      by_cases hkj : k = j
      · subst hkj
        rw [dd_X_right hik, Equiv.swap_apply_right, if_pos rfl]
        linear_combination mul_dd hik g
      · rw [dd_X_other hik hij.symm (Ne.symm hkj), Equiv.swap_apply_of_ne_of_ne hij.symm (Ne.symm hkj), if_neg hkj]; ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, sum_ite_eq' _ j, if_pos (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  rw [h, smul_sub, mul_sub, mul_smul_comm]; ring

/-- the sum of the Dunkl operators is the sum of the derivatives -/
theorem sum_D (c : ℂ) (f : Po ℂ N) : ∑ i, D c i f = ∑ i, pderiv i f := by
  have h0 : ∑ i : Fin N, ∑ j ∈ univ.erase i, dd i j f = 0 := by
    have h1 : ∀ i : Fin N, ∑ j ∈ univ.erase i, dd i j f = ∑ j, dd i j f := fun i => by
      rw [← add_sum_erase _ _ (mem_univ i), dd_self, zero_add]
    rw [sum_congr rfl fun i _ => h1 i]
    have h2 : ∑ i : Fin N, ∑ j, dd i j f = -∑ i : Fin N, ∑ j, dd i j f := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => dd_anti i j f
    exact self_eq_neg.mp h2
  simp only [D_apply]
  rw [sum_sub_distrib, ← smul_sum, h0, smul_zero, sub_zero]

/-- the parameter `c = (N + 1)/N` -/
noncomputable def cc (N : ℕ) : ℂ := ((N : ℂ) + 1) / N

/-- the reduced operator `d_i = D_i - (1/N) sum_k D_k` -/
noncomputable def Dt (N : ℕ) (i : Fin N) : Po ℂ N →ₗ[ℂ] Po ℂ N := D (cc N) i - (N : ℂ)⁻¹ • ∑ k, D (cc N) k

theorem Dt_apply (i : Fin N) (f : Po ℂ N) : Dt N i f = D (cc N) i f - (N : ℂ)⁻¹ • ∑ k, pderiv k f := by
  rw [Dt, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, sum_D]

theorem sum_pderiv_X_mul (j : Fin N) (g : Po ℂ N) : ∑ k, pderiv k (X j * g) = g + X j * ∑ k, pderiv k g := by
  have h : ∀ k : Fin N, pderiv k (X j * g) = (if k = j then g else 0) + X j * pderiv k g := by
    intro k
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    by_cases hk : k = j
    · subst hk; rw [pderiv_X_self, if_pos rfl]; ring
    · rw [pderiv_X_of_ne (Ne.symm hk), if_neg hk]; ring
  rw [sum_congr rfl fun k _ => h k, sum_add_distrib, sum_ite_eq' _ j, if_pos (mem_univ _), mul_sum]

theorem Dt_X_self (i : Fin N) (g : Po ℂ N) : Dt N i (X i * g) =
    X i * Dt N i g + ((1 - (N : ℂ)⁻¹) • g - cc N • ∑ k ∈ univ.erase i, sw i k g) := by
  rw [Dt_apply, Dt_apply, D_X_mul_self, sum_pderiv_X_mul, mul_sub, mul_smul_comm, smul_add, sub_smul, one_smul]; abel

theorem Dt_X_ne {i j : Fin N} (h : i ≠ j) (g : Po ℂ N) : Dt N i (X j * g) =
    X j * Dt N i g + (cc N • sw i j g - (N : ℂ)⁻¹ • g) := by
  rw [Dt_apply, Dt_apply, D_X_mul_ne _ h, sum_pderiv_X_mul, mul_sub, mul_smul_comm, smul_add]; abel

/-- the sum of the variables -/
noncomputable def pp (N : ℕ) : Po ℂ N := ∑ i, X i

theorem Dt_pp (i : Fin N) (g : Po ℂ N) : Dt N i (pp N * g) = pp N * Dt N i g := by
  have hN : (N : ℂ) ≠ 0 := by have := i.pos; exact_mod_cast (by omega : N ≠ 0)
  unfold pp
  rw [sum_mul, map_sum, sum_mul, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => X j * Dt N i g) (mem_univ i),
    Dt_X_self, sum_congr rfl fun j hj => Dt_X_ne (ne_of_mem_erase hj).symm g, sum_add_distrib, sum_sub_distrib, ← smul_sum,
    sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Nat.cast_sub i.pos, Nat.cast_one]
  have : ((N : ℂ) - 1) * (N : ℂ)⁻¹ = 1 - (N : ℂ)⁻¹ := by field_simp
  rw [this]; abel

theorem rename_Dt (σ : Equiv.Perm (Fin N)) (i : Fin N) (f : Po ℂ N) :
    rename σ (Dt N i f) = Dt N (σ i) (rename σ f) := by
  rw [Dt_apply, Dt_apply, map_sub, rename_D, map_smul, map_sum]
  congr 2
  rw [← Equiv.sum_comp σ (fun k => pderiv k (rename σ f))]
  exact sum_congr rfl fun k _ => (pderiv_rename σ.injective k f).symm

theorem Dt_comm (i j : Fin N) (f : Po ℂ N) : Dt N i (Dt N j f) = Dt N j (Dt N i f) := by
  have h : ∀ i j : Fin N, D (cc N) i * D (cc N) j = D (cc N) j * D (cc N) i := by
    intro i j; refine LinearMap.ext fun f => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply]; exact D_comm _ i j f
  have h2 : Commute (Dt N i) (Dt N j) := by
    unfold Dt
    refine Commute.sub_left (Commute.sub_right (h i j) ?_) (Commute.sub_right ?_ ?_)
    · exact (Commute.sum_right _ _ _ fun k _ => h i k).smul_right _
    · exact (Commute.sum_left _ _ _ fun k _ => h k j).smul_left _
    · exact ((Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ => h k l).smul_left _).smul_right _
  have h3 := LinearMap.congr_fun h2.eq f
  rwa [Module.End.mul_apply, Module.End.mul_apply] at h3

end dunkl
end HAIMINV

/-! Part 2. A finite-dimensional space with operators `x_i`, `d_i` and the symmetric group, with the relations of the rational Cherednik
algebra at `c = (N + 1)/N`, has dimension `(N + 1)^(N - 1)` times the multiplicity of the sign. -/

namespace HAIMINV
open Finset

structure HRep (N : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] where
  x : Fin N → Module.End ℂ E
  d : Fin N → Module.End ℂ E
  s : Equiv.Perm (Fin N) →* Module.End ℂ E
  sx : ∀ σ i, s σ * x i = x (σ i) * s σ
  sd : ∀ σ i, s σ * d i = d (σ i) * s σ
  r1 : ∀ i, d i * x i - x i * d i = (1 - (N : ℂ)⁻¹) • (1 : Module.End ℂ E) - (((N : ℂ) + 1) / N) • ∑ k ∈ univ.erase i, s (Equiv.swap i k)
  r2 : ∀ i j, i ≠ j → d i * x j - x j * d i = (((N : ℂ) + 1) / N) • s (Equiv.swap i j) - (N : ℂ)⁻¹ • (1 : Module.End ℂ E)

section count
variable {N : ℕ}

/-- the letters in the cycle of `j` -/
noncomputable def cy (σ : Equiv.Perm (Fin N)) (j : Fin N) : Finset (Fin N) := by
  classical exact univ.filter fun x => σ.SameCycle j x

theorem mem_cy {σ : Equiv.Perm (Fin N)} {j x : Fin N} : x ∈ cy σ j ↔ σ.SameCycle j x := by
  classical simp [cy]

/-- the functions with values modulo `N + 1` that are constant on the cycles -/
def Fx (σ : Equiv.Perm (Fin N)) : Finset (Fin N → Fin (N + 1)) := univ.filter fun f => ∀ x, f (σ x) = f x

theorem mem_Fx {σ : Equiv.Perm (Fin N)} {f : Fin N → Fin (N + 1)} : f ∈ Fx σ ↔ ∀ x, f (σ x) = f x := by simp [Fx]

theorem Fx_same {σ : Equiv.Perm (Fin N)} {f : Fin N → Fin (N + 1)} (hf : ∀ x, f (σ x) = f x) {x y : Fin N} (h : σ.SameCycle x y) :
    f x = f y := by
  obtain ⟨n, _, hn⟩ := h.exists_pow_eq'
  have : ∀ n : ℕ, f ((σ ^ n) x) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  rw [← hn, this]

theorem join {σ : Equiv.Perm (Fin N)} {j k : Fin N} (hk : ¬ σ.SameCycle j k) {x : Fin N} (h : σ.SameCycle j x) :
    (σ * Equiv.swap j k).SameCycle k x := by
  set τ := σ * Equiv.swap j k with hτ
  have e1 : τ k = σ j := by simp [hτ]
  have key : ∀ m : ℕ, τ.SameCycle k ((σ ^ (m + 1)) j) := by
    intro m
    induction m with
    | zero => rw [zero_add, pow_one, ← e1]; exact (Equiv.Perm.SameCycle.refl τ k).apply_right
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases h1 : (σ ^ (m + 1)) j = j
      · rw [h1, ← e1]; exact (Equiv.Perm.SameCycle.refl τ k).apply_right
      · have h2 : (σ ^ (m + 1)) j ≠ k := fun e => hk ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩
        have h3 : τ ((σ ^ (m + 1)) j) = σ ((σ ^ (m + 1)) j) := by
          rw [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [← h3]; exact ih.apply_right
  obtain ⟨n, hn, _, h4⟩ := h.exists_pow_eq''
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← h4]; exact key m

theorem cy_lt {σ : Equiv.Perm (Fin N)} {j k : Fin N} (hk : k ∉ cy σ j) : (cy σ j).card < (cy (σ * Equiv.swap j k) j).card := by
  rw [mem_cy] at hk
  have hj := join hk (Equiv.Perm.SameCycle.refl σ j)
  refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · rw [mem_cy] at hx ⊢; exact hj.symm.trans (join hk hx)
  · exact hk (mem_cy.mp (h (mem_cy.mpr hj.symm)))

theorem card_Fx {σ : Equiv.Perm (Fin N)} {j k : Fin N} (hk : k ∉ cy σ j) :
    (Fx σ).card = (N + 1) * (Fx (σ * Equiv.swap j k)).card := by
  classical
  have hk' := fun h => hk (mem_cy.mpr h)
  have hj := join hk' (Equiv.Perm.SameCycle.refl σ j)
  have hC : ∀ x, σ x ∈ cy σ j ↔ x ∈ cy σ j := fun x => by rw [mem_cy, mem_cy, Equiv.Perm.sameCycle_apply_right]
  have hjC : j ∈ cy σ j := mem_cy.mpr (Equiv.Perm.SameCycle.refl σ j)
  have hfix : ∀ f : Fin N → Fin (N + 1), f ∈ Fx (σ * Equiv.swap j k) ↔ f ∈ Fx σ ∧ f j = f k := by
    intro f
    rw [mem_Fx, mem_Fx]
    constructor
    · intro hf
      have h1 := (Fx_same hf hj).symm
      refine ⟨fun x => ?_, h1⟩
      by_cases hx : x = j
      · subst hx; have := hf k; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this; rw [this, h1]
      · by_cases hx' : x = k
        · subst hx'; have := hf j; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this; rw [this, h1]
        · have := hf x; rwa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hx'] at this
    · rintro ⟨hf, h1⟩ x
      rw [Equiv.Perm.mul_apply, hf]
      by_cases hx : x = j
      · subst hx; rw [Equiv.swap_apply_left, h1]
      · by_cases hx' : x = k
        · subst hx'; rw [Equiv.swap_apply_right, h1]
        · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
  have hcard : (N + 1) * (Fx (σ * Equiv.swap j k)).card = ((univ : Finset (Fin (N + 1))) ×ˢ Fx (σ * Equiv.swap j k)).card := by
    rw [card_product, card_univ, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_bij' (fun f _ => (f j - f k, fun x => f x - if x ∈ cy σ j then f j - f k else 0))
    (fun p _ x => p.2 x + if x ∈ cy σ j then p.1 else 0) ?_ ?_ ?_ ?_
  · intro f hf
    refine mem_product.mpr ⟨mem_univ _, (hfix _).mpr ⟨mem_Fx.mpr fun x => ?_, ?_⟩⟩
    · simp only [hC, mem_Fx.mp hf x]
    · simp only [if_pos hjC, if_neg hk]; abel
  · intro p hp
    have h := (hfix _).mp (mem_product.mp hp).2
    refine mem_Fx.mpr fun x => ?_
    simp only [hC, mem_Fx.mp h.1 x]
  · intro f _; funext x; simp
  · intro p hp
    have h := (hfix _).mp (mem_product.mp hp).2
    refine Prod.ext ?_ (funext fun x => ?_)
    · simp only [if_pos hjC, if_neg hk, h.2]; abel
    · simp only [if_pos hjC, if_neg hk, h.2]
      split_ifs <;> abel

/-- the signed count of the constant functions -/
theorem sign_count (N : ℕ) : ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Fx σ).card : ℂ) = ((N + 1).factorial : ℂ) := by
  classical
  have h1 : ∀ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Fx σ).card : ℂ) =
      ∑ f : Fin N → Fin (N + 1), if ∀ x, f (σ x) = f x then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0 := by
    intro σ
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [sum_congr rfl fun σ _ => h1 σ, sum_comm]
  have h2 : ∀ f : Fin N → Fin (N + 1), (∑ σ : Equiv.Perm (Fin N), if ∀ x, f (σ x) = f x then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0) =
      if Function.Injective f then 1 else 0 := by
    intro f
    split_ifs with hf
    · rw [sum_eq_single 1]
      · simp
      · intro σ _ hσ
        rw [if_neg]
        intro h
        exact hσ (Equiv.ext fun x => hf (h x))
      · simp
    · simp only [Function.Injective, not_forall] at hf
      obtain ⟨a, b, hab, hne⟩ := hf
      have hs : ∀ x, f (Equiv.swap a b x) = f x := by
        intro x
        by_cases hx : x = a
        · subst hx; rw [Equiv.swap_apply_left, hab]
        · by_cases hx' : x = b
          · subst hx'; rw [Equiv.swap_apply_right, hab]
          · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
      have h3 := Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b)) (fun σ : Equiv.Perm (Fin N) => if ∀ x, f (σ x) = f x then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0)
      have h4 : ∀ σ : Equiv.Perm (Fin N), (if ∀ x, f ((Equiv.mulLeft (Equiv.swap a b) σ) x) = f x then
          ((Equiv.Perm.sign (Equiv.mulLeft (Equiv.swap a b) σ) : ℤ) : ℂ) else 0) =
          -(if ∀ x, f (σ x) = f x then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0) := by
        intro σ
        simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, hs, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
        split_ifs <;> simp
      rw [sum_congr rfl fun σ _ => h4 σ, sum_neg_distrib] at h3
      exact self_eq_neg.mp h3.symm
  rw [sum_congr rfl fun f _ => h2 f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin N) (Fin (N + 1))), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin, Nat.succ_descFactorial_succ_aux N]
where
  Nat.succ_descFactorial_succ_aux (N : ℕ) : (N + 1).descFactorial N = (N + 1).factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_succ N)
    rwa [Nat.succ_sub (le_refl N), Nat.sub_self, Nat.factorial_one, one_mul] at h

end count

namespace HRep
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- the vectors that change by the sign -/
def Alt (R : HRep N E) : Submodule ℂ E where
  carrier := {v | ∀ σ, R.s σ v = ((Equiv.Perm.sign σ : ℤ) : ℂ) • v}
  zero_mem' := by intro σ; simp
  add_mem' := by intro a b ha hb σ; rw [map_add, ha σ, hb σ, smul_add]
  smul_mem' := by intro c a ha σ; rw [map_smul, ha σ, smul_comm]

theorem mem_Alt (R : HRep N E) {v : E} : v ∈ R.Alt ↔ ∀ σ, R.s σ v = ((Equiv.Perm.sign σ : ℤ) : ℂ) • v := Iff.rfl

variable [FiniteDimensional ℂ E] (R : HRep N E)

/-- the trace identity of a pair (permutation, letter) -/
theorem trace_rel (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    ((N : ℂ) - (cy σ j).card) * LinearMap.trace ℂ E (R.s σ) =
      ((N : ℂ) + 1) * ∑ k ∈ (cy σ j)ᶜ, LinearMap.trace ℂ E (R.s (σ * Equiv.swap j k)) := by
  classical
  have hN : (N : ℂ) ≠ 0 := by have := j.pos; exact_mod_cast (by omega : N ≠ 0)
  set C := cy σ j with hC
  have hjC : j ∈ C := mem_cy.mpr (Equiv.Perm.SameCycle.refl σ j)
  set y : Module.End ℂ E := ∑ i ∈ C, R.d i with hy
  have h1 : R.s σ * y = y * R.s σ := by
    rw [hy, mul_sum, sum_mul]
    refine sum_equiv σ (fun i => ?_) (fun i _ => R.sd σ i)
    rw [hC, mem_cy, mem_cy, Equiv.Perm.sameCycle_apply_right]
  have h2 : LinearMap.trace ℂ E (R.s σ * (y * R.x j - R.x j * y)) = 0 := by
    rw [mul_sub, map_sub, ← mul_assoc, h1, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, sub_self]
  have h3 : y * R.x j - R.x j * y = (1 - (C.card : ℂ) * (N : ℂ)⁻¹) • (1 : Module.End ℂ E) -
      (((N : ℂ) + 1) / N) • ∑ k ∈ Cᶜ, R.s (Equiv.swap j k) := by
    rw [hy, sum_mul, mul_sum, ← sum_sub_distrib, ← add_sum_erase _ _ hjC, R.r1,
      sum_congr rfl fun i hi => R.r2 i j (ne_of_mem_erase hi), sum_sub_distrib, ← smul_sum, sum_const, card_erase_of_mem hjC,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_sub (card_pos.mpr ⟨j, hjC⟩)]
    have h4 : ∑ k ∈ univ.erase j, R.s (Equiv.swap j k) = ∑ i ∈ C.erase j, R.s (Equiv.swap i j) + ∑ k ∈ Cᶜ, R.s (Equiv.swap j k) := by
      rw [sum_congr rfl fun i (_ : i ∈ C.erase j) => by rw [Equiv.swap_comm i j], ← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext k; simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
        constructor
        · intro h; by_cases h' : k ∈ C
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr h'
        · rintro (h | h)
          · exact h.1
          · rintro rfl; exact h hjC
      · rw [disjoint_left]; intro k hk hk'
        exact (mem_compl.mp hk') (mem_of_mem_erase hk)
    rw [h4, smul_add]
    module
  rw [h3, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, mul_sum, map_sub, map_smul, map_smul, map_sum] at h2
  simp only [← map_mul, smul_eq_mul] at h2
  field_simp at h2
  linear_combination h2

theorem trace_conj (σ τ : Equiv.Perm (Fin N)) (h : IsConj σ τ) : LinearMap.trace ℂ E (R.s σ) = LinearMap.trace ℂ E (R.s τ) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

theorem full_conj {σ τ : Equiv.Perm (Fin N)} (j : Fin N) (hσ : cy σ j = univ) (hτ : cy τ j = univ) : IsConj σ τ := by
  classical
  rcases Nat.lt_or_ge N 2 with h | h
  · have : Subsingleton (Fin N) := ⟨fun a b => Fin.ext (by omega)⟩
    rw [Subsingleton.elim σ τ]
  · have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr h
    have key : ∀ ρ : Equiv.Perm (Fin N), cy ρ j = univ → ρ.cycleType = {N} := by
      intro ρ hρ
      have h1 : ∀ x y, ρ.SameCycle x y := fun x y =>
        (mem_cy.mp (hρ ▸ mem_univ x)).symm.trans (mem_cy.mp (hρ ▸ mem_univ y))
      have h2 : ∀ x, ρ x ≠ x := by
        intro x hx
        obtain ⟨y, hy⟩ := exists_ne x
        exact hy ((h1 x y).eq_of_left hx).symm
      have h3 : ρ.IsCycle := ⟨j, h2 j, fun y _ => h1 j y⟩
      have h4 : ρ.support = univ := by ext x; simp [h2]
      rw [h3.cycleType, h4, card_univ, Fintype.card_fin]
    exact Equiv.Perm.isConj_iff_cycleType_eq.mpr ((key σ hσ).trans (key τ hτ).symm)

theorem trace_all (hN : 0 < N) : ∃ t : ℂ, ∀ σ, ((N : ℂ) + 1) * LinearMap.trace ℂ E (R.s σ) = ((Fx σ).card : ℂ) * t := by
  classical
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  let j : Fin N := ⟨0, hN⟩
  have hrot : ∃ ρ : Equiv.Perm (Fin N), cy ρ j = univ := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    refine ⟨finRotate (n + 1), eq_univ_of_forall fun x => mem_cy.mpr ⟨((x : ℕ) : ℤ), ?_⟩⟩
    rw [zpow_natCast]
    have : ∀ m : ℕ, ∀ h : m < n + 1, ((finRotate (n + 1)) ^ m) j = ⟨m, h⟩ := by
      intro m
      induction m with
      | zero => intro h; rfl
      | succ m ih =>
        intro h
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), finRotate_of_lt (by omega)]
    exact this x x.isLt
  obtain ⟨ρ, hρ⟩ := hrot
  refine ⟨LinearMap.trace ℂ E (R.s ρ), ?_⟩
  suffices h : ∀ m : ℕ, ∀ σ, N - (cy σ j).card = m →
      ((N : ℂ) + 1) * LinearMap.trace ℂ E (R.s σ) = ((Fx σ).card : ℂ) * LinearMap.trace ℂ E (R.s ρ) from fun σ => h _ σ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro σ hm
    have hle : (cy σ j).card ≤ N := by have := card_le_univ (cy σ j); rwa [Fintype.card_fin] at this
    by_cases hf : (cy σ j).card = N
    · have h1 : cy σ j = univ := eq_univ_of_card _ (by rw [hf, Fintype.card_fin])
      rw [R.trace_conj σ ρ (full_conj j h1 hρ)]
      congr 1
      have h2 : Fx σ = univ.image fun (a : Fin (N + 1)) (_ : Fin N) => a := by
        ext f
        rw [mem_Fx, mem_image]
        constructor
        · intro h
          exact ⟨f j, mem_univ _, funext fun x => Fx_same h (mem_cy.mp (h1 ▸ mem_univ x))⟩
        · rintro ⟨a, _, rfl⟩ x; rfl
      rw [h2, card_image_of_injective _ (fun a b h => congrFun h j), card_univ, Fintype.card_fin]
      push_cast; ring
    · have h3 := R.trace_rel σ j
      have h4 : ∀ k ∈ (cy σ j)ᶜ, ((N : ℂ) + 1) * (((N : ℂ) + 1) * LinearMap.trace ℂ E (R.s (σ * Equiv.swap j k))) =
          ((Fx σ).card : ℂ) * LinearMap.trace ℂ E (R.s ρ) := by
        intro k hk
        have hk' := mem_compl.mp hk
        have h5 := cy_lt hk'
        have h6 : (cy (σ * Equiv.swap j k) j).card ≤ N := by
          have := card_le_univ (cy (σ * Equiv.swap j k) j); rwa [Fintype.card_fin] at this
        rw [ih _ (by omega) (σ * Equiv.swap j k) rfl, card_Fx hk']; push_cast; ring
      have h7 : ((N : ℂ) - (cy σ j).card) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (Ne.symm hf)
      refine mul_left_cancel₀ h7 ?_
      have h8 : ((N : ℂ) + 1) * (((N : ℂ) + 1) * ∑ k ∈ (cy σ j)ᶜ, LinearMap.trace ℂ E (R.s (σ * Equiv.swap j k))) =
          ((N : ℂ) - (cy σ j).card) * (((Fx σ).card : ℂ) * LinearMap.trace ℂ E (R.s ρ)) := by
        rw [mul_sum, mul_sum, sum_congr rfl h4, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hle]
      rw [← h8, ← h3]; ring

/-- the trace of the sign projector -/
theorem trace_Alt : ((N.factorial : ℕ) : ℂ) * Module.finrank ℂ R.Alt =
    ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * LinearMap.trace ℂ E (R.s σ) := by
  classical
  have hf : ((N.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  let e : Module.End ℂ E := ((N.factorial : ℕ) : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • R.s σ
  have hs : ∀ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    intro σ; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  have hp : LinearMap.IsProj R.Alt e := by
    constructor
    · intro v τ
      simp only [e, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      rw [smul_comm]
      congr 1
      rw [smul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => ((Equiv.Perm.sign τ : ℤ) : ℂ) • ((Equiv.Perm.sign σ : ℤ) : ℂ) • (R.s σ) v)]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Equiv.coe_mulLeft]
      rw [map_mul R.s, Module.End.mul_apply, Equiv.Perm.sign_mul, smul_smul]
      congr 1
      push_cast
      rw [← mul_assoc, hs, one_mul]
    · intro v hv
      simp only [e, LinearMap.smul_apply, LinearMap.sum_apply]
      rw [sum_congr rfl fun σ _ => by rw [hv σ, smul_smul, hs, one_smul], sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hf, one_smul]
  have h1 := hp.trace
  rw [← h1, map_smul, map_sum, smul_eq_mul, mul_inv_cancel_left₀ hf]
  exact sum_congr rfl fun σ _ => by rw [map_smul, smul_eq_mul]

/-- **the dimension is `(N + 1)^(N - 1)` times the multiplicity of the sign** -/
theorem finrank_eq (hN : 0 < N) : Module.finrank ℂ E = (N + 1) ^ (N - 1) * Module.finrank ℂ R.Alt := by
  obtain ⟨t, ht⟩ := R.trace_all hN
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  have hf : ((N.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have h1 := R.trace_Alt
  have h2 : (Module.finrank ℂ R.Alt : ℂ) = t := by
    refine mul_left_cancel₀ hf (mul_left_cancel₀ hN1 ?_)
    rw [h1, mul_sum]
    have h3 : ∀ σ : Equiv.Perm (Fin N), ((N : ℂ) + 1) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * LinearMap.trace ℂ E (R.s σ)) =
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Fx σ).card : ℂ)) * t := by
      intro σ; rw [mul_left_comm, ht]; ring
    rw [sum_congr rfl fun σ _ => h3 σ, ← sum_mul, sign_count, Nat.factorial_succ]; push_cast; ring
  have h4 := ht 1
  have h5 : (Fx (1 : Equiv.Perm (Fin N))).card = (N + 1) ^ N := by
    have : Fx (1 : Equiv.Perm (Fin N)) = univ := by ext f; simp [mem_Fx]
    rw [this, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [map_one, LinearMap.trace_one, h5, ← h2] at h4
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h6 : ((n + 1 : ℕ) + 1) * Module.finrank ℂ E = (n + 1 + 1) ^ (n + 1) * Module.finrank ℂ R.Alt := by exact_mod_cast h4
  rw [pow_succ'] at h6
  rw [Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1 + 1) (by rw [h6]; ring)

end HRep
end HAIMINV

/-! Part 3. The quotient by the sum of the variables and a family of forms that the Dunkl operators kill. -/

namespace HAIMINV
open MvPolynomial Finset C7Rec

section quot
variable {N : ℕ}

/-- forms of degree `N + 1` that the Dunkl operators kill, permuted by the letters, with sum zero and no common zero on the hyperplane
of sum zero but the origin -/
structure Sing (F : Fin N → Po ℂ N) : Prop where
  hom : ∀ i, (F i).IsHomogeneous (N + 1)
  perm : ∀ (σ : Equiv.Perm (Fin N)) i, rename σ (F i) = F (σ i)
  kill : ∀ k i, D (cc N) k (F i) = 0
  sum0 : ∑ i, F i = 0
  zero : ∀ z : Fin N → ℂ, ∑ i, z i = 0 → (∀ i, eval z (F i) = 0) → z = 0

/-- the ideal of the sum of the variables and the forms -/
noncomputable def JJ (F : Fin N → Po ℂ N) : Ideal (Po ℂ N) := Ideal.span (insert (pp N) (Set.range F))

theorem pp_mem (F : Fin N → Po ℂ N) : pp N ∈ JJ F := Ideal.subset_span (Set.mem_insert _ _)
theorem F_mem (F : Fin N → Po ℂ N) (i : Fin N) : F i ∈ JJ F := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem JJ_stable (F : Fin N → Po ℂ N) (φ : Po ℂ N →ₗ[ℂ] Po ℂ N) (h1 : ∀ g, φ (pp N * g) ∈ JJ F) (h2 : ∀ i g, φ (F i * g) ∈ JJ F) :
    ∀ f ∈ JJ F, φ f ∈ JJ F := by
  have key : ∀ f ∈ JJ F, ∀ g, φ (f * g) ∈ JJ F := by
    intro f hf
    unfold JJ at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact h1
      · exact h2 i
    | zero => intro g; simp
    | add x y _ _ hx hy => intro g; rw [add_mul, map_add]; exact add_mem (hx g) (hy g)
    | smul a x _ hx => intro g; rw [smul_eq_mul, mul_right_comm, mul_comm, ← mul_comm (a * g) x, mul_comm]; first | exact hx _ | (rw [mul_comm]; exact hx _)
  intro f hf
  simpa using key f hf 1

/-- the map that a stable linear map induces on the quotient -/
noncomputable def qm (J : Ideal (Po ℂ N)) (φ : Po ℂ N →ₗ[ℂ] Po ℂ N) (h : ∀ f ∈ J, φ f ∈ J) : (Po ℂ N ⧸ J) →ₗ[ℂ] (Po ℂ N ⧸ J) :=
  (Submodule.Quotient.restrictScalarsEquiv ℂ J).toLinearMap ∘ₗ ((J.restrictScalars ℂ).mapQ (J.restrictScalars ℂ) φ h) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ J).symm.toLinearMap

theorem qm_mk (J : Ideal (Po ℂ N)) (φ : Po ℂ N →ₗ[ℂ] Po ℂ N) (h : ∀ f ∈ J, φ f ∈ J) (f : Po ℂ N) :
    qm J φ h (Ideal.Quotient.mk J f) = Ideal.Quotient.mk J (φ f) := rfl

theorem qext {J : Ideal (Po ℂ N)} {V : Type*} [AddCommGroup V] [Module ℂ V] {A B : (Po ℂ N ⧸ J) →ₗ[ℂ] V}
    (h : ∀ f, A (Ideal.Quotient.mk J f) = B (Ideal.Quotient.mk J f)) : A = B := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact h f

theorem mk_smul (J : Ideal (Po ℂ N)) (a : ℂ) (f : Po ℂ N) : Ideal.Quotient.mk J (a • f) = a • Ideal.Quotient.mk J f := rfl

theorem D_F {F : Fin N → Po ℂ N} (hF : Sing F) (k i : Fin N) (g : Po ℂ N) : D (cc N) k (F i * g) =
    F i * pderiv k g - cc N • ∑ j ∈ univ.erase k, F (Equiv.swap k j i) * dd k j g := by
  have h := hF.kill k i
  rw [D_apply] at h
  have h1 : ∀ j, sw k j (F i) = F (Equiv.swap k j i) := fun j => hF.perm _ i
  rw [D_mul, sum_add_distrib, ← sum_mul, smul_add]
  simp only [h1]
  have h2 : pderiv k (F i) * g = (cc N • ∑ j ∈ univ.erase k, dd k j (F i)) * g := by rw [sub_eq_zero.mp h]
  rw [h2, smul_mul_assoc]; abel

theorem Dt_stable {F : Fin N → Po ℂ N} (hF : Sing F) (k : Fin N) : ∀ f ∈ JJ F, Dt N k f ∈ JJ F := by
  have hs : ∀ (a : ℂ) (f : Po ℂ N), f ∈ JJ F → a • f ∈ JJ F := fun a f hf => by
    rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hf
  have h2 : ∀ k i g, D (cc N) k (F i * g) ∈ JJ F := by
    intro k i g
    rw [D_F hF]
    refine sub_mem (Ideal.mul_mem_right _ _ (F_mem F i)) (hs _ _ (sum_mem fun j _ => Ideal.mul_mem_right _ _ (F_mem F _)))
  refine JJ_stable F (Dt N k) (fun g => ?_) (fun i g => ?_)
  · rw [Dt_pp]; exact Ideal.mul_mem_right _ _ (pp_mem F)
  · rw [Dt, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    exact sub_mem (h2 k i g) (hs _ _ (sum_mem fun l _ => h2 l i g))

theorem rename_pp (σ : Equiv.Perm (Fin N)) : rename σ (pp N) = pp N := by
  unfold pp
  rw [map_sum, ← Equiv.sum_comp σ (fun i => (X i : Po ℂ N))]
  exact sum_congr rfl fun i _ => rename_X _ _

theorem rename_stable {F : Fin N → Po ℂ N} (hF : Sing F) (σ : Equiv.Perm (Fin N)) :
    ∀ f ∈ JJ F, (rename σ : Po ℂ N →ₐ[ℂ] Po ℂ N).toLinearMap f ∈ JJ F := by
  refine JJ_stable F _ (fun g => ?_) (fun i g => ?_)
  · rw [AlgHom.toLinearMap_apply, map_mul, rename_pp]; exact Ideal.mul_mem_right _ _ (pp_mem F)
  · rw [AlgHom.toLinearMap_apply, map_mul, hF.perm]; exact Ideal.mul_mem_right _ _ (F_mem F _)

theorem mulX_stable (J : Ideal (Po ℂ N)) (i : Fin N) : ∀ f ∈ J, LinearMap.mulLeft ℂ (X i : Po ℂ N) f ∈ J :=
  fun _ hf => Ideal.mul_mem_left _ _ hf

/-- multiplication by `z_i` on the quotient -/
noncomputable def qx (F : Fin N → Po ℂ N) (i : Fin N) : Module.End ℂ (Po ℂ N ⧸ JJ F) :=
  qm (JJ F) (LinearMap.mulLeft ℂ (X i)) (mulX_stable _ i)
/-- the reduced Dunkl operator on the quotient -/
noncomputable def qd {F : Fin N → Po ℂ N} (hF : Sing F) (i : Fin N) : Module.End ℂ (Po ℂ N ⧸ JJ F) := qm (JJ F) (Dt N i) (Dt_stable hF i)
/-- a permutation of the letters on the quotient -/
noncomputable def qs {F : Fin N → Po ℂ N} (hF : Sing F) (σ : Equiv.Perm (Fin N)) : Module.End ℂ (Po ℂ N ⧸ JJ F) :=
  qm (JJ F) (rename σ : Po ℂ N →ₐ[ℂ] Po ℂ N).toLinearMap (rename_stable hF σ)

theorem qx_mk (F : Fin N → Po ℂ N) (i : Fin N) (f : Po ℂ N) :
    qx F i (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (X i * f) := rfl
theorem qd_mk {F : Fin N → Po ℂ N} (hF : Sing F) (i : Fin N) (f : Po ℂ N) :
    qd hF i (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (Dt N i f) := rfl
theorem qs_mk {F : Fin N → Po ℂ N} (hF : Sing F) (σ : Equiv.Perm (Fin N)) (f : Po ℂ N) :
    qs hF σ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (rename σ f) := rfl

theorem qs_one {F : Fin N → Po ℂ N} (hF : Sing F) : qs hF 1 = 1 := by
  refine qext fun f => ?_
  rw [qs_mk, Module.End.one_apply, Equiv.Perm.coe_one, rename_id_apply]

theorem qs_mul {F : Fin N → Po ℂ N} (hF : Sing F) (σ τ : Equiv.Perm (Fin N)) : qs hF (σ * τ) = qs hF σ * qs hF τ := by
  refine qext fun f => ?_
  rw [Module.End.mul_apply, qs_mk, qs_mk, qs_mk, rename_rename, Equiv.Perm.coe_mul]

theorem qs_x {F : Fin N → Po ℂ N} (hF : Sing F) (σ : Equiv.Perm (Fin N)) (i : Fin N) : qs hF σ * qx F i = qx F (σ i) * qs hF σ := by
  refine qext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, qx_mk, qs_mk, qs_mk, qx_mk, map_mul, rename_X]

theorem qs_d {F : Fin N → Po ℂ N} (hF : Sing F) (σ : Equiv.Perm (Fin N)) (i : Fin N) : qs hF σ * qd hF i = qd hF (σ i) * qs hF σ := by
  refine qext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, qd_mk, qs_mk, qs_mk, qd_mk, rename_Dt]

theorem q_r1 {F : Fin N → Po ℂ N} (hF : Sing F) (i : Fin N) : qd hF i * qx F i - qx F i * qd hF i =
    (1 - (N : ℂ)⁻¹) • (1 : Module.End ℂ (Po ℂ N ⧸ JJ F)) - (((N : ℂ) + 1) / N) • ∑ k ∈ univ.erase i, qs hF (Equiv.swap i k) := by
  refine qext fun f => ?_
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.mul_apply, Module.End.one_apply, qx_mk, qd_mk, qd_mk, qx_mk, sum_congr rfl fun k _ => qs_mk hF _ f, ← map_sum,
    ← mk_smul, ← mk_smul, ← map_sub, ← map_sub, Dt_X_self, add_sub_cancel_left]
  rfl

theorem q_r2 {F : Fin N → Po ℂ N} (hF : Sing F) (i j : Fin N) (h : i ≠ j) : qd hF i * qx F j - qx F j * qd hF i =
    (((N : ℂ) + 1) / N) • qs hF (Equiv.swap i j) - (N : ℂ)⁻¹ • (1 : Module.End ℂ (Po ℂ N ⧸ JJ F)) := by
  refine qext fun f => ?_
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.mul_apply, Module.End.one_apply, qx_mk, qd_mk, qd_mk, qx_mk, qs_mk, ← mk_smul, ← mk_smul, ← map_sub, ← map_sub,
    Dt_X_ne h, add_sub_cancel_left]
  rfl

/-- the quotient, with the operators -/
noncomputable def QR {F : Fin N → Po ℂ N} (hF : Sing F) : HRep N (Po ℂ N ⧸ JJ F) where
  x := qx F
  d := qd hF
  s := { toFun := qs hF, map_one' := qs_one hF, map_mul' := qs_mul hF }
  sx := qs_x hF
  sd := qs_d hF
  r1 := q_r1 hF
  r2 := q_r2 hF

theorem QR_x {F : Fin N → Po ℂ N} (hF : Sing F) (i : Fin N) (f : Po ℂ N) :
    (QR hF).x i (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (X i * f) := qx_mk F i f
theorem QR_d {F : Fin N → Po ℂ N} (hF : Sing F) (i : Fin N) (f : Po ℂ N) :
    (QR hF).d i (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (Dt N i f) := qd_mk hF i f
theorem QR_s {F : Fin N → Po ℂ N} (hF : Sing F) (σ : Equiv.Perm (Fin N)) (f : Po ℂ N) :
    (QR hF).s σ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (rename σ f) := qs_mk hF σ f

theorem QR_dcomm {F : Fin N → Po ℂ N} (hF : Sing F) (i j : Fin N) : (QR hF).d i * (QR hF).d j = (QR hF).d j * (QR hF).d i := by
  refine qext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, QR_d, QR_d, QR_d, QR_d, Dt_comm]

theorem QR_xcomm {F : Fin N → Po ℂ N} (hF : Sing F) (i j : Fin N) : (QR hF).x i * (QR hF).x j = (QR hF).x j * (QR hF).x i := by
  refine qext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, QR_x, QR_x, QR_x, QR_x, mul_left_comm]

theorem QR_sumx {F : Fin N → Po ℂ N} (hF : Sing F) : ∑ i, (QR hF).x i = 0 := by
  refine qext fun f => ?_
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  simp only [QR_x]
  rw [← map_sum, ← sum_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (pp_mem F))

/-- `1` is not in the ideal: all elements have constant term zero -/
theorem JJ_const {F : Fin N → Po ℂ N} (hF : Sing F) : ∀ f ∈ JJ F, constantCoeff f = 0 := by
  intro f hf
  unfold JJ at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · simp [pp]
    · rw [constantCoeff_eq]; exact (hF.hom i).coeff_eq_zero (by simp)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

end quot
end HAIMINV

/-! Part 4. The commutator of the sum of the squares, the alternating polynomials, and the alternating part of the quotient. -/

namespace HAIMINV
open Finset

namespace HRep
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] (R : HRep N E)

theorem sx' (i j : Fin N) : R.s (Equiv.swap i j) * R.x i = R.x j * R.s (Equiv.swap i j) := by
  rw [R.sx, Equiv.swap_apply_left]
theorem sx'' (i j : Fin N) : R.s (Equiv.swap i j) * R.x j = R.x i * R.s (Equiv.swap i j) := by
  rw [R.sx, Equiv.swap_apply_right]

theorem d_sq (h0 : ∑ i, R.x i = 0) (i : Fin N) :
    R.d i * (∑ j, R.x j * R.x j) - (∑ j, R.x j * R.x j) * R.d i = (2 : ℂ) • R.x i := by
  have h1 : ∀ j, R.d i * (R.x j * R.x j) - (R.x j * R.x j) * R.d i =
      (R.d i * R.x j - R.x j * R.d i) * R.x j + R.x j * (R.d i * R.x j - R.x j * R.d i) := fun j => by noncomm_ring
  have h2 : ∀ j ∈ univ.erase i, (R.d i * R.x j - R.x j * R.d i) * R.x j + R.x j * (R.d i * R.x j - R.x j * R.d i) =
      (((N : ℂ) + 1) / N) • ((R.x i + R.x j) * R.s (Equiv.swap i j)) - (2 * (N : ℂ)⁻¹) • R.x j := by
    intro j hj
    rw [R.r2 i j (ne_of_mem_erase hj).symm, sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
      R.sx'', add_mul]
    module
  have h3 : (R.d i * R.x i - R.x i * R.d i) * R.x i + R.x i * (R.d i * R.x i - R.x i * R.d i) =
      (2 * (1 - (N : ℂ)⁻¹)) • R.x i - (((N : ℂ) + 1) / N) • ∑ j ∈ univ.erase i, (R.x i + R.x j) * R.s (Equiv.swap i j) := by
    rw [R.r1, sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one, sum_mul, mul_sum,
      sum_congr rfl fun j _ => R.sx' i j]
    have : ∑ j ∈ univ.erase i, (R.x i + R.x j) * R.s (Equiv.swap i j) = ∑ j ∈ univ.erase i, R.x j * R.s (Equiv.swap i j) +
        ∑ j ∈ univ.erase i, R.x i * R.s (Equiv.swap i j) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [add_mul, add_comm]
    rw [this]; module
  have h4 : ∑ j ∈ univ.erase i, R.x j = -R.x i := by
    rw [← add_sum_erase _ _ (mem_univ i)] at h0; exact eq_neg_of_add_eq_zero_right h0
  rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_congr rfl fun j _ => h1 j, ← add_sum_erase _ _ (mem_univ i), h3, sum_congr rfl h2,
    sum_sub_distrib, ← smul_sum, ← smul_sum, h4]
  module

/-- the operator `sum d_i^2` with `sum x_i^2`, on an alternating vector -/
theorem sl2 (hN : 0 < N) (h0 : ∑ i, R.x i = 0) (v : E) (hv : v ∈ R.Alt) :
    ((∑ i, R.d i * R.d i) * (∑ j, R.x j * R.x j) - (∑ j, R.x j * R.x j) * (∑ i, R.d i * R.d i)) v =
      (4 : ℂ) • (∑ i, R.x i * R.d i) v + (2 * ((N : ℂ) - 1) * (N + 2)) • v := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  set S := ∑ j, R.x j * R.x j with hS
  have h1 : ∀ i, R.d i * R.d i * S - S * (R.d i * R.d i) = (4 : ℂ) • (R.x i * R.d i) + (2 : ℂ) • (R.d i * R.x i - R.x i * R.d i) := by
    intro i
    have h := R.d_sq h0 i
    have e : R.d i * R.d i * S - S * (R.d i * R.d i) = R.d i * (R.d i * S - S * R.d i) + (R.d i * S - S * R.d i) * R.d i := by noncomm_ring
    rw [e, h, mul_smul_comm, smul_mul_assoc]; module
  have h2 : ∀ i, (R.d i * R.x i - R.x i * R.d i) v = (((N : ℂ) - 1) * (N + 2) / N) • v := by
    intro i
    rw [R.r1, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.one_apply]
    have h3 : ∀ k ∈ univ.erase i, R.s (Equiv.swap i k) v = (-1 : ℂ) • v := fun k hk => by
      rw [hv, Equiv.Perm.sign_swap (ne_of_mem_erase hk).symm]; simp
    rw [sum_congr rfl h3, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      Nat.cast_sub hN, smul_smul, smul_smul, ← sub_smul]
    congr 1; field_simp; push_cast; ring
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_congr rfl fun i _ => h1 i, sum_add_distrib, ← smul_sum, ← smul_sum, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply _ (fun i => R.d i * R.x i - R.x i * R.d i), sum_congr rfl fun i _ => h2 i,
    sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 2; field_simp

end HRep

open MvPolynomial C7Rec

section alt
variable {N : ℕ}

/-- alternating polynomials -/
def IsAlt (f : Po ℂ N) : Prop := ∀ σ : Equiv.Perm (Fin N), rename σ f = ((Equiv.Perm.sign σ : ℤ) : ℂ) • f

theorem irr_sub {i j : Fin N} (h : i ≠ j) : Irreducible (X i - X j : Po ℂ N) := by
  have h1 : (X i - X j : Po ℂ N) ≠ 0 := X_sub_ne h
  refine irreducible_of_totalDegree_eq_one (((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)).totalDegree h1) fun x hx => ?_
  have h2 := hx (Finsupp.single i 1)
  rw [coeff_sub, coeff_X, coeff_X', if_neg (fun e => h ((Finsupp.single_left_injective one_ne_zero) e).symm), sub_zero, if_pos rfl] at h2
  exact isUnit_of_dvd_one h2

theorem V_dvd {f : Po ℂ N} (hf : IsAlt f) : V ℂ N ∣ f := by
  classical
  have hd : ∀ i j : Fin N, i ≠ j → (X j - X i : Po ℂ N) ∣ f := by
    intro i j h
    have h1 := sub_dvd j i f
    have h2 : sw j i f = -f := by
      have := hf (Equiv.swap j i); rw [Equiv.Perm.sign_swap h.symm] at this
      change rename (Equiv.swap j i) f = _
      rw [this]; simp
    rw [h2, sub_neg_eq_add, ← two_mul] at h1
    have h3 : (2 : Po ℂ N) = C 2 := (map_ofNat C 2).symm
    rw [h3] at h1
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map (C : ℂ →+* Po ℂ N))).mp h1
  rw [V_eq, prod_sigma']
  refine Finset.prod_dvd_of_isRelPrime (fun a ha b hb hab => ?_) (fun a ha => hd _ _ (mem_Ioi.mp (mem_sigma.mp ha).2).ne)
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  have hij : i < j := mem_Ioi.mp (mem_sigma.mp ha).2
  have hkl : k < l := mem_Ioi.mp (mem_sigma.mp hb).2
  change IsRelPrime (X j - X i : Po ℂ N) (X l - X k)
  rw [(irr_sub hij.ne').isRelPrime_iff_not_dvd]
  rintro ⟨g, hg⟩
  have hz : ∀ z : Fin N → ℂ, z i = z j → z k = z l := by
    intro z hz
    have := congrArg (eval z) hg
    rw [map_sub, map_mul, map_sub, eval_X, eval_X, eval_X, eval_X, hz, sub_self, zero_mul] at this
    exact (sub_eq_zero.mp this).symm
  by_cases hl : l = i ∨ l = j
  · by_cases hk : k = i ∨ k = j
    · rcases hl with rfl | rfl <;> rcases hk with rfl | rfl
      · exact lt_irrefl _ hkl
      · exact lt_asymm hkl hij
      · exact hab rfl
      · exact lt_irrefl _ hkl
    · push Not at hk
      have := hz (Pi.single k 1) (by rw [Pi.single_eq_of_ne hk.1.symm, Pi.single_eq_of_ne hk.2.symm])
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hkl.ne'] at this
      exact one_ne_zero this
  · push Not at hl
    have := hz (Pi.single l 1) (by rw [Pi.single_eq_of_ne hl.1.symm, Pi.single_eq_of_ne hl.2.symm])
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hkl.ne] at this
    exact zero_ne_one this

theorem V_hom : (V ℂ N).IsHomogeneous (N * (N - 1) / 2) := by
  rw [V_eq]
  have h := IsHomogeneous.prod (R := ℂ) univ (fun i : Fin N => ∏ j ∈ Ioi i, ((X j : Po ℂ N) - X i)) (fun i => ∑ j ∈ Ioi i, 1)
    fun i _ => IsHomogeneous.prod _ _ _ fun j _ => (isHomogeneous_X ℂ j).sub (isHomogeneous_X ℂ i)
  convert h using 1
  simp only [sum_const, smul_eq_mul, mul_one, Fin.card_Ioi]
  rw [← sum_range (fun i => N - 1 - i), sum_range_reflect (fun i => i), Finset.sum_range_id]

theorem V_ne : V ℂ N ≠ 0 := by
  rw [V_eq]
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => X_sub_ne (mem_Ioi.mp hj).ne'

theorem V_alt : IsAlt (V ℂ N) := by
  intro σ
  have h1 : rename σ (V ℂ N) = ((Matrix.vandermonde fun i : Fin N => (X i : Po ℂ N)).submatrix σ id).det := by
    rw [V, AlgHom.map_det]
    congr 1
    ext a b
    simp [Matrix.vandermonde_apply]
  rw [h1, Matrix.det_permute, MvPolynomial.smul_eq_C_mul]
  simp [V]

/-- the degree of a homogeneous alternating polynomial, and the case of the least degree -/
theorem alt_deg {f : Po ℂ N} (hf : IsAlt f) (h0 : f ≠ 0) {n : ℕ} (hn : f.IsHomogeneous n) :
    N * (N - 1) / 2 ≤ n ∧ (n = N * (N - 1) / 2 → ∃ a : ℂ, f = a • V ℂ N) := by
  obtain ⟨g, hg⟩ := V_dvd hf
  have hg0 : g ≠ 0 := by rintro rfl; exact h0 (by rw [hg, mul_zero])
  have h1 := totalDegree_mul_of_isDomain (V_ne (N := N)) hg0
  rw [← hg, hn.totalDegree h0, V_hom.totalDegree V_ne] at h1
  refine ⟨by omega, fun h => ⟨g.coeff 0, ?_⟩⟩
  have h2 : g.totalDegree = 0 := by omega
  rw [hg, MvPolynomial.smul_eq_C_mul, mul_comm]
  congr 1
  exact totalDegree_eq_zero_iff_eq_C.mp h2

/-- `sum x_i d_i` on the class of a homogeneous alternating polynomial -/
theorem euler_alt {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) {f : Po ℂ N} (hf : IsAlt f) {n : ℕ} (hn : f.IsHomogeneous n) :
    (∑ i, (QR hF).x i * (QR hF).d i) (Ideal.Quotient.mk _ f) = ((n : ℂ) - ((N : ℂ) + 1) * (N - 1)) • Ideal.Quotient.mk (JJ F) f := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : (∑ i, (QR hF).x i * (QR hF).d i) (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk (JJ F) (∑ i, X i * Dt N i f) := by
    rw [LinearMap.sum_apply, map_sum]; rfl
  have h2 : ∑ i, X i * Dt N i f = ∑ i, X i * D (cc N) i f - pp N * ((N : ℂ)⁻¹ • ∑ k, pderiv k f) := by
    simp only [Dt_apply, mul_sub, sum_sub_distrib]; rw [pp, sum_mul]
  have h3 : ∑ i : Fin N, ∑ j ∈ univ.erase i, X i * dd i j f = ((N : ℂ) * (N - 1)) • f := by
    have e1 : ∀ i : Fin N, ∑ j ∈ univ.erase i, X i * dd i j f = ∑ j, X i * dd i j f := fun i => by
      rw [← add_sum_erase _ _ (mem_univ i), dd_self, mul_zero, zero_add]
    have e2 : ∑ i : Fin N, ∑ j, X i * dd i j f = -∑ i : Fin N, ∑ j, X j * dd i j f := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [dd_anti i j f, mul_neg]
    have e3 : ∑ i : Fin N, ∑ j, X i * dd i j f - ∑ i : Fin N, ∑ j, X j * dd i j f = (2 : ℂ) • ((N : ℂ) * (N - 1)) • f := by
      rw [← sum_sub_distrib]
      have e4 : ∀ i : Fin N, ∑ j, X i * dd i j f - ∑ j, X j * dd i j f = (((N : ℂ) - 1) * 2) • f := by
        intro i
        rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i), dd_self, mul_zero, sub_zero, zero_add]
        have e5 : ∀ j ∈ univ.erase i, X i * dd i j f - X j * dd i j f = (2 : ℂ) • f := by
          intro j hj
          have hij := (ne_of_mem_erase hj).symm
          have h4 : sw i j f = -f := by
            have := hf (Equiv.swap i j); rw [Equiv.Perm.sign_swap hij] at this
            change rename (Equiv.swap i j) f = _
            rw [this]; simp
          rw [← sub_mul, mul_dd hij, h4, two_smul, sub_neg_eq_add]
        rw [sum_congr rfl e5, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
          Nat.cast_sub hN, smul_smul, Nat.cast_one]
      rw [sum_congr rfl fun i _ => e4 i, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
      congr 1; ring
    rw [sum_congr rfl fun i _ => e1 i]
    rw [eq_neg_iff_add_eq_zero] at e2
    have e6 : (2 : ℂ) • ∑ i : Fin N, ∑ j, X i * dd i j f = (2 : ℂ) • ((N : ℂ) * (N - 1)) • f := by
      rw [← e3, two_smul]; linear_combination e2
    exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) e6
  have h4 : ∑ i, X i * D (cc N) i f = ((n : ℂ) - ((N : ℂ) + 1) * (N - 1)) • f := by
    simp only [D_apply, mul_sub, sum_sub_distrib, mul_smul_comm, mul_sum]
    rw [← smul_sum, h3, hn.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← sub_smul]
    congr 2; unfold cc; field_simp
  rw [h1, h2, map_sub, h4, mk_smul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (pp_mem F)), sub_zero]

end alt
end HAIMINV

/-! Part 5. The alternating part of the quotient is the line of the Vandermonde polynomial, and the Vandermonde polynomial generates. -/

namespace HAIMINV
open Finset MvPolynomial C7Rec

section five
variable {N : ℕ}

theorem sgn_sq (σ : Equiv.Perm (Fin N)) : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp

/-- the classes of the homogeneous alternating polynomials span the alternating part -/
theorem alt_span {F : Fin N → Po ℂ N} (hF : Sing F) (v : Po ℂ N ⧸ JJ F) (hv : v ∈ (QR hF).Alt) :
    v ∈ Submodule.span ℂ {w | ∃ f : Po ℂ N, ∃ n, IsAlt f ∧ f.IsHomogeneous n ∧ f ≠ 0 ∧ w = Ideal.Quotient.mk (JJ F) f} := by
  have hf0 : ((N.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  set f : Po ℂ N := ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • rename σ g with hf
  have h1 : IsAlt f := by
    intro τ
    rw [hf, map_sum, smul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => ((Equiv.Perm.sign τ : ℤ) : ℂ) • ((Equiv.Perm.sign σ : ℤ) : ℂ) • rename σ g)]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulLeft]
    rw [map_smul, rename_rename, Equiv.Perm.sign_mul, smul_smul, Equiv.Perm.coe_mul]
    congr 1
    push_cast
    rw [← mul_assoc, sgn_sq, one_mul]
  have h2 : Ideal.Quotient.mk (JJ F) f = ((N.factorial : ℕ) : ℂ) • Ideal.Quotient.mk (JJ F) g := by
    rw [hf, map_sum]
    have : ∀ σ : Equiv.Perm (Fin N), Ideal.Quotient.mk (JJ F) (((Equiv.Perm.sign σ : ℤ) : ℂ) • rename σ g) = Ideal.Quotient.mk (JJ F) g := by
      intro σ
      rw [mk_smul, ← QR_s hF, hv σ, smul_smul, sgn_sq, one_smul]
    rw [sum_congr rfl fun σ _ => this σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  have h3 : Ideal.Quotient.mk (JJ F) f ∈ Submodule.span ℂ {w | ∃ f : Po ℂ N, ∃ n, IsAlt f ∧ f.IsHomogeneous n ∧ f ≠ 0 ∧ w = Ideal.Quotient.mk (JJ F) f} := by
    rw [← sum_homogeneousComponent f, map_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    by_cases h0 : homogeneousComponent n f = 0
    · rw [h0, map_zero]; exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨_, n, fun σ => ?_, homogeneousComponent_isHomogeneous n f, h0, rfl⟩
      rw [rename_homogeneousComponent, h1 σ, map_smul]
  rw [h2] at h3
  have h4 := Submodule.smul_mem _ (((N.factorial : ℕ) : ℂ)⁻¹) h3
  rwa [smul_smul, inv_mul_cancel₀ hf0, one_smul] at h4

/-- an operator that commutes with the group keeps the alternating part -/
theorem alt_keep {E : Type*} [AddCommGroup E] [Module ℂ E] (R : HRep N E) (A : Module.End ℂ E) (h : ∀ σ, R.s σ * A = A * R.s σ) :
    ∀ v ∈ R.Alt, A v ∈ R.Alt := by
  intro v hv σ
  rw [← Module.End.mul_apply, h, Module.End.mul_apply, hv σ, map_smul]

theorem sum_sq_comm {E : Type*} [AddCommGroup E] [Module ℂ E] (R : HRep N E) (a : Fin N → Module.End ℂ E)
    (h : ∀ σ i, R.s σ * a i = a (σ i) * R.s σ) (σ : Equiv.Perm (Fin N)) : R.s σ * (∑ i, a i * a i) = (∑ i, a i * a i) * R.s σ := by
  rw [mul_sum, sum_mul, ← Equiv.sum_comp σ (fun i => a i * a i * R.s σ)]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc, h, mul_assoc, h, mul_assoc]

/-- **the alternating part of the quotient is the line of the Vandermonde polynomial** -/
theorem alt_line {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) [FiniteDimensional ℂ (Po ℂ N ⧸ JJ F)] :
    (QR hF).Alt ≤ Submodule.span ℂ {Ideal.Quotient.mk (JJ F) (V ℂ N)} := by
  classical
  set R := QR hF with hR
  let P : Module.End ℂ (Po ℂ N ⧸ JJ F) := ∑ i, R.d i * R.d i
  let S : Module.End ℂ (Po ℂ N ⧸ JJ F) := ∑ i, R.x i * R.x i
  have hP := alt_keep R P (sum_sq_comm R R.d R.sd)
  have hS := alt_keep R S (sum_sq_comm R R.x R.sx)
  let P' : Module.End ℂ R.Alt := P.restrict hP
  let S' : Module.End ℂ R.Alt := S.restrict hS
  have htr : LinearMap.trace ℂ R.Alt (P' * S' - S' * P') = 0 := by
    exact (map_sub (LinearMap.trace ℂ R.Alt) _ _).trans (sub_eq_zero.mpr (LinearMap.trace_mul_comm ℂ P' S'))
  let B : Set R.Alt := {w | ∃ f : Po ℂ N, ∃ n, IsAlt f ∧ f.IsHomogeneous n ∧ f ≠ 0 ∧ (w : Po ℂ N ⧸ JJ F) = Ideal.Quotient.mk (JJ F) f}
  have hB : Submodule.span ℂ B = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ -
    have h1 := alt_span hF v hv
    have h2 : {w | ∃ f : Po ℂ N, ∃ n, IsAlt f ∧ f.IsHomogeneous n ∧ f ≠ 0 ∧ w = Ideal.Quotient.mk (JJ F) f} = R.Alt.subtype '' B := by
      ext w
      constructor
      · rintro ⟨f, n, h3, h4, h5, rfl⟩
        exact ⟨⟨Ideal.Quotient.mk (JJ F) f, fun σ => by rw [hR, QR_s, h3 σ, mk_smul]⟩, ⟨f, n, h3, h4, h5, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨f, n, h3, h4, h5, h6⟩, rfl⟩
        exact ⟨f, n, h3, h4, h5, h6⟩
    rw [h2, Submodule.span_image] at h1
    obtain ⟨w, hw, e⟩ := h1
    have : w = ⟨v, hv⟩ := Subtype.ext e
    rwa [← this]
  obtain ⟨κ, a, _, hsp, hli⟩ := exists_linearIndependent' ℂ (fun w : B => (w : R.Alt))
  rw [Subtype.range_coe, hB] at hsp
  let b := Module.Basis.mk hli (by rw [hsp])
  have hb : ∀ j, b j = (a j : R.Alt) := fun j => Module.Basis.mk_apply _ _ j
  have : Finite κ := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  have hmem : ∀ j, ∃ f : Po ℂ N, ∃ n, IsAlt f ∧ f.IsHomogeneous n ∧ f ≠ 0 ∧ ((b j : R.Alt) : Po ℂ N ⧸ JJ F) = Ideal.Quotient.mk (JJ F) f := by
    intro j; rw [hb]; exact (a j).2
  choose f n h1 h2 h3 h4 using hmem
  have hK : ((N * (N - 1) / 2 : ℕ) : ℂ) * 2 = (N : ℂ) * (N - 1) := by
    have h := Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd
    have h' : (((N * (N - 1) / 2 * 2 : ℕ)) : ℂ) = ((N * (N - 1) : ℕ) : ℂ) := by rw [h]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN] at h'
    exact_mod_cast h'
  have heig : ∀ j, (P' * S' - S' * P') (b j) = (4 * ((n j - N * (N - 1) / 2 : ℕ) : ℂ)) • b j := by
    intro j
    apply Subtype.ext
    have h5 : (((P' * S' - S' * P') (b j) : R.Alt) : Po ℂ N ⧸ JJ F) = (P * S - S * P) (b j : R.Alt) := rfl
    rw [h5, R.sl2 hN (QR_sumx hF) _ (b j).2, Submodule.coe_smul, h4 j, euler_alt hF hN (h1 j) (h2 j), smul_smul, ← add_smul,
      Nat.cast_sub (alt_deg (h1 j) (h3 j) (h2 j)).1]
    congr 1
    linear_combination (2 : ℂ) * hK
  have hsum : ∑ j, 4 * (n j - N * (N - 1) / 2) = 0 := by
    have h6 : LinearMap.trace ℂ R.Alt (P' * S' - S' * P') = ∑ j, (4 * ((n j - N * (N - 1) / 2 : ℕ) : ℂ)) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, heig, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    rw [htr] at h6
    exact_mod_cast h6.symm
  intro v hv
  have h7 : (⟨v, hv⟩ : R.Alt) ∈ Submodule.span ℂ (Set.range b) := by rw [b.span_eq]; trivial
  have h8 : Submodule.span ℂ (Set.range b) ≤ (Submodule.span ℂ {Ideal.Quotient.mk (JJ F) (V ℂ N)}).comap R.Alt.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h9 := (sum_eq_zero_iff.mp hsum) j (mem_univ j)
    have h10 := alt_deg (h1 j) (h3 j) (h2 j)
    obtain ⟨c, hc⟩ := h10.2 (by omega)
    refine Submodule.mem_comap.mpr ?_
    rw [Submodule.subtype_apply, h4 j, hc, mk_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact h8 h7

theorem Q_nontrivial {F : Fin N → Po ℂ N} (hF : Sing F) : Nontrivial (Po ℂ N ⧸ JJ F) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro h
  have := JJ_const hF 1 (by rw [h]; trivial)
  simp at this

/-- the dimension of the quotient; the Vandermonde polynomial is not zero there -/
theorem Q_dim {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) [FiniteDimensional ℂ (Po ℂ N ⧸ JJ F)] :
    Module.finrank ℂ (Po ℂ N ⧸ JJ F) = (N + 1) ^ (N - 1) ∧ Ideal.Quotient.mk (JJ F) (V ℂ N) ≠ 0 := by
  have := Q_nontrivial hF
  have h1 := (QR hF).finrank_eq hN
  have h2 : 0 < Module.finrank ℂ (Po ℂ N ⧸ JJ F) := Module.finrank_pos
  have h3 := Submodule.finrank_mono (alt_line hF hN)
  have h4 : Module.finrank ℂ (QR hF).Alt ≠ 0 := by intro h; rw [h, mul_zero] at h1; omega
  have h5 : Ideal.Quotient.mk (JJ F) (V ℂ N) ≠ 0 := by
    intro h; rw [h, Submodule.span_zero_singleton, finrank_bot] at h3; omega
  rw [finrank_span_singleton h5] at h3
  exact ⟨by rw [h1, show Module.finrank ℂ (QR hF).Alt = 1 by omega, mul_one], h5⟩

/-- the operators on a stable subspace -/
noncomputable def HRep.sub {E : Type*} [AddCommGroup E] [Module ℂ E] (R : HRep N E) (M : Submodule ℂ E) (hx : ∀ i, ∀ v ∈ M, R.x i v ∈ M)
    (hd : ∀ i, ∀ v ∈ M, R.d i v ∈ M) (hs : ∀ σ, ∀ v ∈ M, R.s σ v ∈ M) : HRep N M where
  x i := (R.x i).restrict (hx i)
  d i := (R.d i).restrict (hd i)
  s := { toFun := fun σ => (R.s σ).restrict (hs σ)
         map_one' := by ext v; simp
         map_mul' := by intro σ τ; ext v; simp }
  sx σ i := by ext v; exact LinearMap.congr_fun (R.sx σ i) v
  sd σ i := by ext v; exact LinearMap.congr_fun (R.sd σ i) v
  r1 i := by
    ext v
    have h := LinearMap.congr_fun (R.r1 i) (v : E)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.one_apply, Module.End.mul_apply] at h
    simp [LinearMap.sum_apply, h]
  r2 i j hij := by
    ext v
    have h := LinearMap.congr_fun (R.r2 i j hij) (v : E)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply] at h
    simp [h]

theorem alt_pos {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (R : HRep N E) (v : E) (hv : v ∈ R.Alt) (h0 : v ≠ 0) :
    0 < Module.finrank ℂ R.Alt :=
  Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun h => h0 (congrArg Subtype.val h)⟩

/-- **the Vandermonde polynomial generates the quotient** -/
theorem generate {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) [FiniteDimensional ℂ (Po ℂ N ⧸ JJ F)] (M : Submodule ℂ (Po ℂ N ⧸ JJ F))
    (hx : ∀ i, ∀ v ∈ M, (QR hF).x i v ∈ M) (hd : ∀ i, ∀ v ∈ M, (QR hF).d i v ∈ M) (hs : ∀ σ, ∀ v ∈ M, (QR hF).s σ v ∈ M)
    (hV : Ideal.Quotient.mk (JJ F) (V ℂ N) ∈ M) : M = ⊤ := by
  obtain ⟨h1, h2⟩ := Q_dim hF hN
  have h3 := ((QR hF).sub M hx hd hs).finrank_eq hN
  have h4 := alt_pos ((QR hF).sub M hx hd hs) ⟨_, hV⟩ (fun σ => Subtype.ext (by
      change (QR hF).s σ (Ideal.Quotient.mk (JJ F) (V ℂ N)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • Ideal.Quotient.mk (JJ F) (V ℂ N)
      rw [QR_s, V_alt σ, mk_smul])) (fun h => h2 (congrArg Subtype.val h))
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le M) ?_)
  rw [h1, h3]
  exact Nat.le_mul_of_pos_right _ h4

end five
end HAIMINV

/-! Part 6. The map from the diagonal coinvariants to the quotient. -/

namespace HAIMINV
open Finset MvPolynomial C7Rec

section six
variable {N : ℕ}

/-- a polynomial in the reduced operators -/
noncomputable def actt (N : ℕ) : Po ℂ N →ₐ[ℂ] Module.End ℂ (Po ℂ N) :=
  letI : CommSemiring (Algebra.adjoin ℂ (Set.range (Dt N))) :=
    { (Algebra.adjoin ℂ (Set.range (Dt N))).toSemiring with
      mul_comm := (Algebra.isMulCommutative_adjoin ℂ (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact LinearMap.ext fun f => Dt_comm i j f)).is_comm.comm }
  (Algebra.adjoin ℂ (Set.range (Dt N))).val.comp
    (aeval (fun i => (⟨Dt N i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range (Dt N)))) :
      Po ℂ N →ₐ[ℂ] Algebra.adjoin ℂ (Set.range (Dt N)))

theorem actt_X (i : Fin N) : actt N (X i) = Dt N i := by simp [actt]

theorem rename_actt (σ : Equiv.Perm (Fin N)) (Q f : Po ℂ N) : rename σ (actt N Q f) = actt N (rename σ Q) (rename σ f) := by
  induction Q using MvPolynomial.induction_on generalizing f with
  | C r => simp [MvPolynomial.algHom_C, Module.algebraMap_end_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X Q i hQ =>
    rw [map_mul, Module.End.mul_apply, hQ, actt_X, rename_Dt, map_mul, map_mul, Module.End.mul_apply, rename_X, actt_X]

/-- the variables times `q` -/
noncomputable def sca (q : ℂ) : Po ℂ N →ₐ[ℂ] Po ℂ N := aeval fun i => C q * X i

theorem sca_X (q : ℂ) (i : Fin N) : sca q (X i : Po ℂ N) = C q * X i := by simp [sca]

theorem sca_sw (q : ℂ) (i j : Fin N) (f : Po ℂ N) : sca q (sw i j f) = sw i j (sca q f) := by
  have h : (sca q : Po ℂ N →ₐ[ℂ] Po ℂ N).comp (sw i j) = (sw i j).comp (sca q) := by
    refine MvPolynomial.algHom_ext fun m => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, sw_X, sca_X, sca_X, map_mul, sw_X, algHom_C]
    rfl
  exact DFunLike.congr_fun h f

theorem sca_dd (q : ℂ) (i j : Fin N) (f : Po ℂ N) : C q * sca q (dd i j f) = dd i j (sca q f) := by
  rcases eq_or_ne i j with rfl | h
  · simp [dd]
  · refine (eq_dd h ?_).symm
    have h1 := congrArg (sca q) (mul_dd h f)
    rw [map_mul, map_sub, map_sub, sca_X, sca_X, sca_sw] at h1
    linear_combination h1

theorem sca_pderiv (q : ℂ) (i : Fin N) (f : Po ℂ N) : C q * sca q (pderiv i f) = pderiv i (sca q f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, mul_zero, algHom_C]; exact pderiv_C.symm
  | add p r hp hr => rw [map_add, map_add, mul_add, hp, hr, map_add, map_add]
  | mul_X p j hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      ← hp, sca_X, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
    have : sca q (pderiv i (X j) : Po ℂ N) = pderiv i (X j) := by
      rw [pderiv_X]; by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_apply, h, Ne.symm h]
    rw [this]; ring

theorem sca_Dt {q : ℂ} (hq : q ≠ 0) (i : Fin N) (f : Po ℂ N) : sca q (Dt N i f) = q⁻¹ • Dt N i (sca q f) := by
  have h : C q * sca q (Dt N i f) = Dt N i (sca q f) := by
    rw [Dt_apply, Dt_apply, D_apply, D_apply]
    simp only [map_sub, map_smul, map_sum, mul_sub, mul_smul_comm, mul_sum, sca_dd, sca_pderiv]
  rw [← h, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hq, C_1, one_mul]

theorem sca_actt {q : ℂ} (hq : q ≠ 0) (Q f : Po ℂ N) : sca q (actt N Q f) = actt N (sca q⁻¹ Q) (sca q f) := by
  induction Q using MvPolynomial.induction_on generalizing f with
  | C r =>
    have h : sca q⁻¹ (C r : Po ℂ N) = C r := algHom_C _ r
    rw [h]; simp [MvPolynomial.algHom_C, Module.algebraMap_end_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X Q i hQ =>
    rw [map_mul, Module.End.mul_apply, hQ, actt_X, sca_Dt hq, map_mul, map_mul, Module.End.mul_apply, sca_X, map_mul, Module.End.mul_apply,
      actt_X, algHom_C, Module.algebraMap_end_apply]

theorem sca_hom (q : ℂ) {f : Po ℂ N} {n : ℕ} (hf : f.IsHomogeneous n) : sca q f = q ^ n • f := by
  conv_lhs => rw [as_sum f]
  conv_rhs => rw [as_sum f]
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = n := by
    have := hf (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  simp only [map_pow, sca_X, mul_pow]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, h1, MvPolynomial.smul_eq_C_mul, C_pow]
  change C _ * _ = _
  ring

/-- the monomial with exponents `k` -/
noncomputable def mon (k : Fin N → ℕ) : Po ℂ N := ∏ i, X i ^ k i

theorem mon_zero : mon (fun _ : Fin N => 0) = 1 := by simp [mon]

theorem mon_succ (k : Fin N → ℕ) (i : Fin N) : mon (fun j => (Pi.single i 1 : Fin N → ℕ) j + k j) = X i * mon k := by
  unfold mon
  simp only [pow_add, prod_mul_distrib]
  congr 1
  rw [prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem mon_hom (k : Fin N → ℕ) : (mon k).IsHomogeneous (∑ i, k i) := by
  unfold mon
  exact IsHomogeneous.prod _ _ _ fun i _ => by simpa using (isHomogeneous_X ℂ i).pow (k i)

theorem rename_mon (σ : Equiv.Perm (Fin N)) (k : Fin N → ℕ) : rename σ (mon k) = mon fun i => k (σ⁻¹ i) := by
  unfold mon
  rw [map_prod, ← Equiv.prod_comp σ (fun i => (X i : Po ℂ N) ^ k (σ⁻¹ i))]
  refine prod_congr rfl fun i _ => ?_
  rw [map_pow, rename_X, show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]

open HAIM313 DC13

/-- two linear maps that agree on the monomials `X^k Y^c` are equal -/
theorem pol_ext {W : Type*} [AddCommGroup W] [Module ℂ W] {A B : Pol N →ₗ[ℂ] W} (h : ∀ k c, A (Mm k c) = B (Mm k c)) : A = B := by
  refine (basisMonomials (Fin 2 × Fin N) ℂ).ext fun m => ?_
  rw [coe_basisMonomials]
  have := h (fun i => m (0, i)) (fun i => m (1, i))
  unfold Mm at this
  rwa [ex_eta] at this

variable (F : Fin N → Po ℂ N)

/-- `X^k Y^c` goes to the class of `z^k d^c V` -/
noncomputable def Ph : Pol N →ₗ[ℂ] (Po ℂ N ⧸ JJ F) :=
  (basisMonomials (Fin 2 × Fin N) ℂ).constr ℂ fun m =>
    Ideal.Quotient.mk (JJ F) (mon (fun i => m (0, i)) * actt N (mon fun i => m (1, i)) (V ℂ N))

theorem Ph_Mm (k c : Fin N → ℕ) : Ph F (Mm k c) = Ideal.Quotient.mk (JJ F) (mon k * actt N (mon c) (V ℂ N)) := by
  have h := (basisMonomials (Fin 2 × Fin N) ℂ).constr_basis ℂ
    (fun m => Ideal.Quotient.mk (JJ F) (mon (fun i => m (0, i)) * actt N (mon fun i => m (1, i)) (V ℂ N))) (ex k c)
  rw [coe_basisMonomials] at h
  refine h.trans ?_
  simp only [ex_zero, ex_one]

theorem X0_Mm (i : Fin N) (k c : Fin N → ℕ) : X (0, i) * Mm k c = Mm (fun j => (Pi.single i 1 : Fin N → ℕ) j + k j) c := by
  have h : (X (0, i) : Pol N) = Mm (Pi.single i 1) (fun _ => 0) := by
    rw [Mm_eq, prod_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [h, Mm_mul]; simp only [zero_add]

theorem X1_Mm (i : Fin N) (k c : Fin N → ℕ) : X (1, i) * Mm k c = Mm k (fun j => (Pi.single i 1 : Fin N → ℕ) j + c j) := by
  have h : (X (1, i) : Pol N) = Mm (fun _ => 0) (Pi.single i 1) := by
    rw [Mm_eq, prod_eq_single i (f := fun j => (X (1, j) : Pol N) ^ (Pi.single i 1 : Fin N → ℕ) j)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [h, Mm_mul]; simp only [zero_add]

variable {F} (hF : Sing F)

theorem x_Ph (i : Fin N) (p : Pol N) : (QR hF).x i (Ph F p) = Ph F (X (0, i) * p) := by
  have h : (QR hF).x i ∘ₗ Ph F = Ph F ∘ₗ LinearMap.mulLeft ℂ (X (0, i)) := by
    refine pol_ext fun k c => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, X0_Mm, Ph_Mm, Ph_Mm, QR_x, mon_succ, mul_assoc]
  exact LinearMap.congr_fun h p

theorem s_Ph (σ : Equiv.Perm (Fin N)) (p : Pol N) : (QR hF).s σ (Ph F p) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • Ph F (pact 1 σ p) := by
  have h : (QR hF).s σ ∘ₗ Ph F = ((Equiv.Perm.sign σ : ℤ) : ℂ) • (Ph F ∘ₗ (pact 1 σ).toLinearMap) := by
    refine pol_ext fun k c => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, pact_one_Mm, Ph_Mm, Ph_Mm, QR_s, map_mul,
      rename_actt, rename_mon, rename_mon, V_alt σ, map_smul, mul_smul_comm, mk_smul]
  exact LinearMap.congr_fun h p

theorem d_Ph_zero (i : Fin N) (c : Fin N → ℕ) : (QR hF).d i (Ph F (Mm (fun _ => 0) c)) = Ph F (X (1, i) * Mm (fun _ => 0) c) := by
  rw [X1_Mm, Ph_Mm, Ph_Mm, QR_d, mon_succ, mon_zero, one_mul, one_mul, map_mul, Module.End.mul_apply, actt_X]

/-- the polynomials of degree less than `n` -/
noncomputable def TT (N n : ℕ) : Submodule ℂ (Pol N) := restrictSupport ℂ {m | m.degree < n}

theorem mem_TT {n : ℕ} {p : Pol N} : p ∈ TT N n ↔ ∀ m ∈ p.support, m.degree < n := by
  unfold TT
  rw [mem_restrictSupport_iff]
  exact ⟨fun h m hm => h hm, fun h m hm => h m hm⟩

theorem TT_mono {n m : ℕ} (h : n ≤ m) : TT N n ≤ TT N m := fun p hp => by
  rw [mem_TT] at hp ⊢; exact fun k hk => (hp k hk).trans_le h

theorem deg_ex (k c : Fin N → ℕ) : (ex k c).degree = ∑ i, k i + ∑ i, c i := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

theorem mono_mem (m : Fin 2 × Fin N →₀ ℕ) {n : ℕ} (h : m.degree < n) : (monomial m 1 : Pol N) ∈ TT N n := by
  rw [mem_TT]
  intro m' hm
  have := support_monomial_subset hm
  rw [mem_singleton] at this
  rw [this]; exact h

theorem Mm_mem' (k c : Fin N → ℕ) {n : ℕ} (h : ∑ i, k i + ∑ i, c i < n) : Mm k c ∈ TT N n :=
  mono_mem _ (by rw [deg_ex]; exact h)

theorem TT_mul {n m : ℕ} {p q : Pol N} (hp : p ∈ TT N (n + 1)) (hq : q ∈ TT N m) : p * q ∈ TT N (n + m) := by
  rw [mem_TT] at hp hq ⊢
  intro k hk
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hk)
  have h1 := hp a ha
  have h2 := hq b hb
  rw [map_add]; omega

/-- a linear map sends the polynomials of degree less than `n` into a subspace if it does so for the monomials -/
theorem TT_ind {W : Type*} [AddCommGroup W] [Module ℂ W] (A : Pol N →ₗ[ℂ] W) (M : Submodule ℂ W) (n : ℕ)
    (h : ∀ k c : Fin N → ℕ, ∑ i, k i + ∑ i, c i < n → A (Mm k c) ∈ M) : ∀ p ∈ TT N n, A p ∈ M := by
  intro p hp
  rw [co_sum p, map_sum]
  refine sum_mem fun m hm => ?_
  rw [mon_smul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h1 := mem_TT.mp hp m hm
  have h2 := h (fun i => m (0, i)) (fun i => m (1, i)) (by rw [← deg_ex, ex_eta]; exact h1)
  unfold Mm at h2
  rwa [ex_eta] at h2

variable (F) in
/-- the image of the polynomials of degree less than `n` -/
noncomputable def Fl (n : ℕ) : Submodule ℂ (Po ℂ N ⧸ JJ F) := (TT N n).map (Ph F)

theorem Fl_mono {n m : ℕ} (h : n ≤ m) : Fl F n ≤ Fl F m := Submodule.map_mono (TT_mono h)

theorem Ph_mem {n : ℕ} {p : Pol N} (h : p ∈ TT N n) : Ph F p ∈ Fl F n := ⟨p, h, rfl⟩

theorem Fl_x (i : Fin N) {n : ℕ} {v : Po ℂ N ⧸ JJ F} (hv : v ∈ Fl F n) : (QR hF).x i v ∈ Fl F (n + 1) := by
  obtain ⟨p, hp, rfl⟩ := hv
  rw [x_Ph, add_comm]
  exact Ph_mem (TT_mul (mono_mem _ (by simp)) hp)

theorem Fl_s (σ : Equiv.Perm (Fin N)) {n : ℕ} {v : Po ℂ N ⧸ JJ F} (hv : v ∈ Fl F n) : (QR hF).s σ v ∈ Fl F n := by
  obtain ⟨p, hp, rfl⟩ := hv
  refine TT_ind ((QR hF).s σ ∘ₗ Ph F) _ n (fun k c h => ?_) p hp
  rw [LinearMap.comp_apply, s_Ph, pact_one_Mm]
  refine Submodule.smul_mem _ _ (Ph_mem (Mm_mem' _ _ ?_))
  rwa [Equiv.sum_comp σ⁻¹ k, Equiv.sum_comp σ⁻¹ c]

theorem d_Mm (i : Fin N) (t : ℕ) : ∀ k c : Fin N → ℕ, ∑ i, k i = t →
    (QR hF).d i (Ph F (Mm k c)) - Ph F (X (1, i) * Mm k c) ∈ Fl F (t + ∑ i, c i) := by
  induction t with
  | zero =>
    intro k c hk
    have : k = fun _ => 0 := funext fun j => (sum_eq_zero_iff.mp hk) j (mem_univ j)
    subst this
    rw [d_Ph_zero, sub_self]; exact Submodule.zero_mem _
  | succ t ih =>
    intro k c hk
    obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra h; push Not at h
      rw [sum_congr rfl fun i _ => h i, sum_const_zero] at hk; omega
    let k' : Fin N → ℕ := fun l => if l = j then k j - 1 else k l
    have hk' : k = fun l => (Pi.single j 1 : Fin N → ℕ) l + k' l := by
      funext l
      by_cases hl : l = j
      · subst hl; simp only [k', Pi.single_eq_same, ite_true]; omega
      · simp [k', hl]
    have hs : ∑ l, k' l = t := by
      have : ∑ l, k l = ∑ l, (Pi.single j 1 : Fin N → ℕ) l + ∑ l, k' l := by rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => congrFun hk' l
      rw [Finset.sum_pi_single', if_pos (mem_univ j)] at this; omega
    have h1 := ih k' c hs
    rw [hk', ← X0_Mm, mul_left_comm, ← x_Ph hF, ← x_Ph hF]
    set W := Ph F (Mm k' c) with hW
    have hWm : W ∈ Fl F (t + 1 + ∑ i, c i) := Ph_mem (Mm_mem' _ _ (by omega))
    have h2 : (QR hF).d i ((QR hF).x j W) - (QR hF).x j ((QR hF).d i W) ∈ Fl F (t + 1 + ∑ i, c i) := by
      have e : (QR hF).d i ((QR hF).x j W) - (QR hF).x j ((QR hF).d i W) = ((QR hF).d i * (QR hF).x j - (QR hF).x j * (QR hF).d i) W := rfl
      rw [e]
      by_cases hij : i = j
      · subst hij
        rw [(QR hF).r1, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.one_apply]
        exact sub_mem (Submodule.smul_mem _ _ hWm) (Submodule.smul_mem _ _ (sum_mem fun l _ => Fl_s hF _ hWm))
      · rw [(QR hF).r2 i j hij, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply]
        exact sub_mem (Submodule.smul_mem _ _ (Fl_s hF _ hWm)) (Submodule.smul_mem _ _ hWm)
    have h3 := Fl_x hF j h1
    rw [map_sub] at h3
    have h4 := add_mem h2 (Fl_mono (by omega : t + ∑ i, c i + 1 ≤ t + 1 + ∑ i, c i) h3)
    rwa [sub_add_sub_cancel] at h4

theorem d_diff (i : Fin N) {n : ℕ} {p : Pol N} (hp : p ∈ TT N (n + 1)) :
    (QR hF).d i (Ph F p) - Ph F (X (1, i) * p) ∈ Fl F n := by
  refine TT_ind ((QR hF).d i ∘ₗ Ph F - Ph F ∘ₗ LinearMap.mulLeft ℂ (X (1, i))) _ (n + 1) (fun k c h => ?_) p hp
  exact Fl_mono (by omega) (d_Mm hF i _ k c rfl)

theorem Fl_d (i : Fin N) {n : ℕ} {v : Po ℂ N ⧸ JJ F} (hv : v ∈ Fl F n) : (QR hF).d i v ∈ Fl F (n + 1) := by
  obtain ⟨p, hp, rfl⟩ := hv
  have h1 := d_diff hF i (TT_mono (Nat.le_succ n) hp)
  have h2 : Ph F (X (1, i) * p) ∈ Fl F (n + 1) := by rw [add_comm]; exact Ph_mem (TT_mul (mono_mem _ (by simp)) hp)
  have h3 := add_mem (Fl_mono (Nat.le_succ n) h1) h2
  rwa [sub_add_cancel] at h3

theorem exists_TT (p : Pol N) : ∃ n, p ∈ TT N (n + 1) :=
  ⟨p.support.sup fun m => m.degree, mem_TT.mpr fun m hm => Nat.lt_succ_of_le (Finset.le_sup (f := fun m => m.degree) hm)⟩

theorem Ph_one : Ph F 1 = Ideal.Quotient.mk (JJ F) (V ℂ N) := by
  have h : (1 : Pol N) = Mm (fun _ => 0) (fun _ => 0) := by rw [Mm_eq]; simp
  rw [h, Ph_Mm, mon_zero, one_mul, map_one, Module.End.one_apply]

include hF in
/-- the map is onto -/
theorem Ph_surj (hN : 0 < N) [FiniteDimensional ℂ (Po ℂ N ⧸ JJ F)] : Function.Surjective (Ph F) := by
  rw [← LinearMap.range_eq_top]
  refine generate hF hN _ ?_ ?_ ?_ ⟨1, Ph_one⟩
  · rintro i _ ⟨p, rfl⟩; exact ⟨_, (x_Ph hF i p).symm⟩
  · rintro i _ ⟨p, rfl⟩
    obtain ⟨n, hn⟩ := exists_TT p
    obtain ⟨r, _, hr⟩ := d_diff hF i hn
    exact ⟨r + X (1, i) * p, by rw [map_add, hr, sub_add_cancel]⟩
  · rintro σ _ ⟨p, rfl⟩; rw [s_Ph]; exact Submodule.smul_mem _ _ ⟨_, rfl⟩

include hF in
/-- a monomial acts from the left as an operator, up to lower degree -/
theorem op_mono (e : ℕ) : ∀ m : Fin 2 × Fin N →₀ ℕ, m.degree = e → ∃ A : Module.End ℂ (Po ℂ N ⧸ JJ F), ∀ j, ∀ p ∈ TT N (j + 1),
    A (Ph F p) - Ph F (monomial m 1 * p) ∈ Fl F (e + j) := by
  induction e with
  | zero =>
    intro m hm
    refine ⟨1, fun j p _ => ?_⟩
    have : m = 0 := by rwa [Finsupp.degree_eq_zero_iff] at hm
    subst this
    rw [Module.End.one_apply, show (monomial 0 1 : Pol N) = 1 from rfl, one_mul, sub_self]; exact Submodule.zero_mem _
  | succ e ih =>
    intro m hm
    obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by
      by_contra h; push Not at h
      have : m = 0 := Finsupp.ext h
      rw [this, map_zero] at hm; omega
    have hsp : Finsupp.single u 1 + (m - Finsupp.single u 1) = m :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))
    have hd : (m - Finsupp.single u 1).degree = e := by
      have := congrArg Finsupp.degree hsp
      rw [map_add, Finsupp.degree_single, hm] at this; omega
    obtain ⟨A, hA⟩ := ih _ hd
    have hm' : (monomial m 1 : Pol N) = X u * monomial (m - Finsupp.single u 1) 1 := by
      conv_lhs => rw [← hsp]
      rw [X, monomial_mul_monomial, one_mul]
    have hT : ∀ j, ∀ p ∈ TT N (j + 1), monomial (m - Finsupp.single u 1) 1 * p ∈ TT N (e + j + 1) := fun j p hp => by
      rw [add_assoc]; exact TT_mul (mono_mem _ (by omega)) hp
    obtain ⟨a, i⟩ := u
    fin_cases a
    · refine ⟨(QR hF).x i * A, fun j p hp => ?_⟩
      have h1 := Fl_x hF i (hA j p hp)
      rw [map_sub, x_Ph hF i (_ * p), ← mul_assoc] at h1
      rw [hm', Module.End.mul_apply]
      exact Fl_mono (by omega) h1
    · refine ⟨(QR hF).d i * A, fun j p hp => ?_⟩
      have h1 := Fl_d hF i (hA j p hp)
      have h2 := d_diff hF i (hT j p hp)
      rw [map_sub] at h1
      have h3 := add_mem (Fl_mono (by omega : e + j + 1 ≤ e + 1 + j) h1) (Fl_mono (by omega : e + j ≤ e + 1 + j) h2)
      rw [sub_add_sub_cancel, ← mul_assoc] at h3
      rw [hm', Module.End.mul_apply]
      exact h3

theorem pact_rename (τ : Equiv.Perm (Fin N)) (p : Pol N) : pact 1 τ p = rename (fun u : Fin 2 × Fin N => (u.1, τ u.2)) p := by
  have h : (pact 1 τ : Pol N →ₐ[ℂ] Pol N) = rename (fun u : Fin 2 × Fin N => (u.1, τ u.2)) :=
    MvPolynomial.algHom_ext fun u => by rw [rename_X]; exact pact1_X τ u.1 u.2
  rw [h]

theorem hom_TT {n : ℕ} {p : Pol N} (hp : p.IsHomogeneous n) : p ∈ TT N (n + 1) := by
  refine mem_TT.mpr fun m hm => ?_
  have h := hp (mem_support_iff.mp hm)
  rw [Finsupp.weight_one_eq_degree_aux m] at h
  omega
where
  Finsupp.weight_one_eq_degree_aux (m : Fin 2 × Fin N →₀ ℕ) : Finsupp.weight 1 m = m.degree := by
    rw [Finsupp.degree_eq_weight_one]; rfl

include hF in
/-- the relations of the diagonal coinvariants go to lower degree -/
theorem Ph_I (hN : 0 < N) [FiniteDimensional ℂ (Po ℂ N ⧸ JJ F)] (u : Pol N) (hu : u ∈ coinvI N) (n : ℕ) :
    Ph F (homogeneousComponent n u) ∈ Fl F n := by
  have key : ∀ u ∈ coinvI N, ∀ (h : Pol N) (n : ℕ), Ph F (homogeneousComponent n (h * u)) ∈ Fl F n := by
    intro u hu
    unfold coinvI at hu
    induction hu using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨hinv, hconst⟩ := hf
      intro h n
      rw [co_sum h, sum_mul, map_sum, map_sum]
      refine sum_mem fun m _ => ?_
      rw [mon_smul, smul_mul_assoc, map_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hmh : (monomial m 1 : Pol N).IsHomogeneous m.degree := isHomogeneous_monomial 1 rfl
      rcases Nat.lt_or_ge n m.degree with hlt | hge
      · rw [FCKOSZ.comp_mul_low _ _ hmh n hlt, map_zero]; exact Submodule.zero_mem _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [add_comm m.degree j, FCKOSZ.comp_mul _ _ hmh j]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [homogeneousComponent_zero, ← constantCoeff_eq, hconst, C_0, mul_zero, map_zero]; exact Submodule.zero_mem _
        · set O := homogeneousComponent j f with hO
          have hOh : O.IsHomogeneous j := homogeneousComponent_isHomogeneous j f
          have hOi : ∀ τ : Equiv.Perm (Fin N), pact 1 τ O = O := by
            intro τ; rw [pact_rename, hO, rename_homogeneousComponent, ← pact_rename, hinv τ]
          have hA : Ph F O ∈ (QR hF).Alt := fun σ => by rw [s_Ph, hOi]
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (alt_line hF hN hA)
          rw [← Ph_one] at ha
          obtain ⟨A, h1⟩ := op_mono hF _ m rfl
          have h2 := h1 j O (hom_TT hOh)
          have h3 := h1 0 1 (hom_TT (isHomogeneous_one _ _))
          have h4 : Ph F (monomial m 1 * 1) ∈ Fl F (m.degree + j) := by rw [mul_one]; exact Ph_mem (mono_mem _ (by omega))
          have h5 := add_mem (Fl_mono (by omega : m.degree + 0 ≤ m.degree + j) h3) h4
          rw [sub_add_cancel] at h5
          have h6 := sub_mem (Submodule.smul_mem _ a h5) h2
          rw [← map_smul A, ha, sub_sub_cancel] at h6
          rw [add_comm j]; exact h6
    | zero => intro h n; rw [mul_zero, map_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => intro h n; rw [mul_add, map_add, map_add]; exact add_mem (hx h n) (hy h n)
    | smul a x _ hx => intro h n; rw [smul_eq_mul, ← mul_assoc]; exact hx (h * a) n
  have := key u hu 1 n
  rwa [one_mul] at this

end six
end HAIMINV

/-! Part 7. The isomorphism of the diagonal coinvariants with the quotient, and the trace. -/

namespace HAIMINV
open Finset MvPolynomial C7Rec HAIM313 DC13

section seven
variable {N : ℕ} {F : Fin N → Po ℂ N} (hF : Sing F)

include hF in
theorem Psi_surj' (hN : 0 < N) [FiniteDimensional ℂ (Po ℂ N ⧸ JJ F)] (s : DC N →ₗ[ℂ] Pol N) (h1 : ∀ z, Ideal.Quotient.mk (coinvI N) (s z) = z)
    (h2 : ∀ a b (σ : Equiv.Perm (Fin N)) z, s (dact !![a, 0; 0, b] σ z) = pact !![a, 0; 0, b] σ (s z)) :
    Function.Surjective (Ph F ∘ₗ s) := by
  have hdeg : ∀ m : Fin 2 × Fin N →₀ ℕ, xd m + yd m = m.degree := fun m => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two]; rfl
  have heig : ∀ (p : Pol N) (n : ℕ), pact !![2, 0; 0, 2] 1 p = (2 : ℂ) ^ n • p → homogeneousComponent n p = p := by
    intro p n h
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [coeff_homogeneousComponent]
    split_ifs with hm
    · rfl
    · have h3 := congrArg (co m) h
      rw [coeff_pact, map_smul, smul_eq_mul, ← pow_add, hdeg] at h3
      have h4 : ((2 : ℂ) ^ m.degree - 2 ^ n) * co m p = 0 := by linear_combination h3
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exfalso
        have h6 : ((2 ^ m.degree : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) := by push_cast; linear_combination h5
        exact hm (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h6))
      · exact h5.symm
  have key : ∀ n : ℕ, ∀ g ∈ TT N n, Ph F g ∈ LinearMap.range (Ph F ∘ₗ s) := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have : g = 0 := by
        rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro m hm; exact absurd (mem_TT.mp hg m hm) (Nat.not_lt_zero _)
      rw [this, map_zero]; exact Submodule.zero_mem _
    | succ n ih =>
      intro g hg
      rw [co_sum g, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [mon_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_TT.mp hg m hm) with hlt | heq
      · exact ih _ (mono_mem m hlt)
      · set z : DC N := Ideal.Quotient.mk (coinvI N) (monomial m 1) with hz
        have hu : (monomial m 1 : Pol N) - s z ∈ coinvI N := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]
        have hdz : dact !![2, 0; 0, 2] 1 z = (2 : ℂ) ^ n • z := by
          rw [hz, dact_mk, pact_diag_one, ← pow_add, hdeg, heq]; rfl
        have hc : homogeneousComponent n (s z) = s z := heig _ _ (by rw [← h2, hdz, map_smul])
        have h3 := Ph_I hF hN _ hu n
        have hmh : homogeneousComponent n (monomial m 1 : Pol N) = monomial m 1 :=
          homogeneousComponent_of_mem_self_aux (isHomogeneous_monomial 1 heq)
        rw [map_sub, hc, hmh] at h3
        obtain ⟨g', hg', e'⟩ := h3
        have h4 := ih g' hg'
        rw [e', map_sub] at h4
        have h5 : Ph F (s z) ∈ LinearMap.range (Ph F ∘ₗ s) := ⟨z, rfl⟩
        have h6 := Submodule.add_mem _ h4 h5
        rwa [sub_add_cancel] at h6
  intro φ
  obtain ⟨g, rfl⟩ := Ph_surj hF hN φ
  obtain ⟨n, hn⟩ := exists_TT g
  exact key _ g hn
where
  homogeneousComponent_of_mem_self_aux {n : ℕ} {p : Pol N} (h : p.IsHomogeneous n) : homogeneousComponent n p = p := by
    rw [homogeneousComponent_of_mem h, if_pos rfl]

include hF in
theorem sca_stable (q : ℂ) (σ : Equiv.Perm (Fin N)) :
    ∀ f ∈ JJ F, ((rename σ : Po ℂ N →ₐ[ℂ] Po ℂ N).comp (sca q)).toLinearMap f ∈ JJ F := by
  refine JJ_stable F _ (fun g => ?_) (fun i g => ?_)
  · have h : (pp N).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℂ i
    rw [AlgHom.toLinearMap_apply, map_mul, AlgHom.comp_apply, sca_hom q h, map_smul, rename_pp, smul_mul_assoc, MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (pp_mem F))
  · rw [AlgHom.toLinearMap_apply, map_mul, AlgHom.comp_apply, sca_hom q (hF.hom i), map_smul, hF.perm, smul_mul_assoc, MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (F_mem F _))

/-- `z_i` goes to `q z_(σ i)` on the quotient -/
noncomputable def GG (q : ℂ) (σ : Equiv.Perm (Fin N)) : Module.End ℂ (Po ℂ N ⧸ JJ F) := qm (JJ F) _ (sca_stable hF q σ)

theorem GG_mk (q : ℂ) (σ : Equiv.Perm (Fin N)) (f : Po ℂ N) :
    GG hF q σ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (rename σ (sca q f)) := rfl

theorem GG_Ph {q : ℂ} (hq : q ≠ 0) (σ : Equiv.Perm (Fin N)) (p : Pol N) : Ph F (pact !![q, 0; 0, q⁻¹] σ p) =
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * (q ^ (N * (N - 1) / 2))⁻¹) • GG hF q σ (Ph F p) := by
  have h : Ph F ∘ₗ (pact !![q, 0; 0, q⁻¹] σ).toLinearMap =
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (q ^ (N * (N - 1) / 2))⁻¹) • (GG hF q σ ∘ₗ Ph F) := by
    refine pol_ext fun k c => ?_
    have e : rename σ (sca q (mon k * actt N (mon c) (V ℂ N))) = (q ^ (∑ i, k i) * q⁻¹ ^ (∑ i, c i) * q ^ (N * (N - 1) / 2) *
        ((Equiv.Perm.sign σ : ℤ) : ℂ)) • (mon (fun i => k (σ⁻¹ i)) * actt N (mon fun i => c (σ⁻¹ i)) (V ℂ N)) := by
      rw [map_mul, sca_actt hq, sca_hom q (mon_hom k), sca_hom q⁻¹ (mon_hom c), sca_hom q V_hom]
      simp only [map_smul, map_mul, rename_actt, rename_mon, V_alt σ, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, pact_diag, map_smul, Ph_Mm, Ph_Mm, GG_mk,
      e, mk_smul, smul_smul]
    congr 1
    have h1 := sgn_sq σ
    have h2 : q ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ hq
    field_simp
    linear_combination (-1 : ℂ) * h1
  exact LinearMap.congr_fun h p

/-- **the trace on the diagonal coinvariants is the trace on the quotient** -/
theorem Dl_trace (hN : 0 < N) [FiniteDimensional ℂ (Po ℂ N ⧸ JJ F)] {q : ℂ} (hq : q ≠ 0) (σ : Equiv.Perm (Fin N)) :
    q ^ (N * (N - 1) / 2) * Dl !![q, 0; 0, q⁻¹] σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * LinearMap.trace ℂ _ (GG hF q σ) := by
  obtain ⟨s, h1, h2⟩ := exists_section N
  have hsurj := Psi_surj' hF hN s h1 h2
  have : FiniteDimensional ℂ (DC N) := HM410.DC_finite N
  have hdim : Module.finrank ℂ (DC N) = Module.finrank ℂ (Po ℂ N ⧸ JJ F) := by rw [finrank_closed N hN, (Q_dim hF hN).1]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  let e : DC N ≃ₗ[ℂ] (Po ℂ N ⧸ JJ F) := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  have he : ∀ z, e (dact !![q, 0; 0, q⁻¹] σ z) = (((Equiv.Perm.sign σ : ℤ) : ℂ) * (q ^ (N * (N - 1) / 2))⁻¹) • GG hF q σ (e z) := by
    intro z
    change Ph F (s (dact !![q, 0; 0, q⁻¹] σ z)) = _ • GG hF q σ (Ph F (s z))
    rw [h2, GG_Ph hF hq]
  have h : (((Equiv.Perm.sign σ : ℤ) : ℂ) * (q ^ (N * (N - 1) / 2))⁻¹) • GG hF q σ = e.conj (dact !![q, 0; 0, q⁻¹] σ) := by
    refine LinearMap.ext fun φ => ?_
    rw [LinearEquiv.conj_apply_apply, he, LinearEquiv.apply_symm_apply, LinearMap.smul_apply]
  have h3 : LinearMap.trace ℂ (DC N) (dact !![q, 0; 0, q⁻¹] σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (q ^ (N * (N - 1) / 2))⁻¹ * LinearMap.trace ℂ _ (GG hF q σ) := by
    rw [← LinearMap.trace_conj' _ e, ← h, map_smul, smul_eq_mul]
  unfold Dl
  rw [h3]
  have h4 : q ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ hq
  field_simp

end seven
end HAIMINV

/-! Part 8. The forms: the coefficients of `u^(N+1)` in `(prod_j (1 - z_j u)^c) / (1 - z_i u)`, `c = (N + 1)/N`. -/

namespace HAIMINV
open Finset

section series
variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

noncomputable def ee (a : A) : PowerSeries A := 1 - PowerSeries.C a * PowerSeries.X
/-- the inverse of `1 - a u` -/
noncomputable def vv (a : A) : PowerSeries A := PowerSeries.mk fun n => a ^ n
/-- the `N`-th root of `1 - a u` -/
noncomputable def ga (N : ℕ) (a : A) : PowerSeries A := PowerSeries.rescale (-a) (PowerSeries.binomialSeries A ((N : ℂ)⁻¹))

theorem ee_vv (a : A) : ee a * vv a = 1 := by
  ext n
  unfold ee vv
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]; simp [pow_succ']

theorem ga_pow {N : ℕ} (hN : 0 < N) (a : A) : ga N a ^ N = ee a := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h : ∀ n : ℕ, PowerSeries.binomialSeries A ((N : ℂ)⁻¹) ^ n = PowerSeries.binomialSeries A ((n : ℂ) * (N : ℂ)⁻¹) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, PowerSeries.binomialSeries_zero]
    | succ n ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring
  unfold ga ee
  rw [← map_pow, h, mul_inv_cancel₀ hN0]
  have h1 := PowerSeries.binomialSeries_nat (R := ℂ) (A := A) 1
  rw [Nat.cast_one, pow_one] at h1
  rw [h1, map_add, map_one, PowerSeries.rescale_X, map_neg, neg_mul, sub_eq_add_neg]

theorem map_ee (φ : A →ₐ[ℂ] B) (a : A) : PowerSeries.map (φ : A →+* B) (ee a) = ee (φ a) := by simp [ee]
theorem map_vv (φ : A →ₐ[ℂ] B) (a : A) : PowerSeries.map (φ : A →+* B) (vv a) = vv (φ a) := by ext n; simp [vv]
theorem map_ga (N : ℕ) (φ : A →ₐ[ℂ] B) (a : A) : PowerSeries.map (φ : A →+* B) (ga N a) = ga N (φ a) := by
  ext n
  simp [ga, PowerSeries.coeff_rescale]

/-- the derivative of the root -/
theorem der_ga {R : Type*} [CommRing R] [Algebra R (PowerSeries A)] {N : ℕ} (hN : 0 < N) (Δ : Derivation R (PowerSeries A) (PowerSeries A)) (a : A) :
    (N : PowerSeries A) * Δ (ga N a) = vv a * Δ (ee a) * ga N a := by
  have h := Δ.leibniz_pow (ga N a) N
  rw [ga_pow hN, nsmul_eq_mul, smul_eq_mul] at h
  have h1 : ga N a ^ (N - 1) * ga N a = ee a := by rw [← pow_succ, Nat.sub_add_cancel hN, ga_pow hN]
  rw [h]
  linear_combination (-(N : PowerSeries A) * Δ (ga N a)) * ee_vv a - (N : PowerSeries A) * vv a * Δ (ga N a) * h1

theorem der_vv {R : Type*} [CommRing R] [Algebra R (PowerSeries A)] (Δ : Derivation R (PowerSeries A) (PowerSeries A)) (a : A) :
    Δ (vv a) = -(vv a * vv a * Δ (ee a)) := by
  have h := Δ.leibniz (ee a) (vv a)
  rw [ee_vv, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  linear_combination (-vv a) * h - Δ (vv a) * ee_vv a

theorem der_prod {R ι : Type*} [CommRing R] [Algebra R (PowerSeries A)] (Δ : Derivation R (PowerSeries A) (PowerSeries A)) (s : Finset ι)
    (h r : ι → PowerSeries A) (n : PowerSeries A) (hr : ∀ j ∈ s, n * Δ (h j) = r j * h j) : n * Δ (∏ j ∈ s, h j) = (∑ j ∈ s, r j) * ∏ j ∈ s, h j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := ih fun j hj => hr j (mem_insert_of_mem hj)
    have h2 := hr a (mem_insert_self _ _)
    linear_combination h a * h1 + (∏ j ∈ s, h j) * h2

/-- the coefficient at `u^n` has degree `n` -/
def Hg {N : ℕ} (f : PowerSeries (MvPolynomial (Fin N) ℂ)) : Prop := ∀ n, (PowerSeries.coeff n f).IsHomogeneous n

theorem Hg_mul {N : ℕ} {f g : PowerSeries (MvPolynomial (Fin N) ℂ)} (hf : Hg f) (hg : Hg g) : Hg (f * g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => ?_
  rw [← mem_antidiagonal.mp hp]; exact (hf _).mul (hg _)

theorem Hg_one {N : ℕ} : Hg (1 : PowerSeries (MvPolynomial (Fin N) ℂ)) := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · rw [h]; exact MvPolynomial.isHomogeneous_one _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem Hg_prod {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (MvPolynomial (Fin N) ℂ)) (hf : ∀ i ∈ s, Hg (f i)) : Hg (∏ i ∈ s, f i) :=
  Finset.prod_induction f Hg (fun _ _ => Hg_mul) Hg_one hf

theorem Hg_vv {N : ℕ} (i : Fin N) : Hg (vv (MvPolynomial.X i : MvPolynomial (Fin N) ℂ)) := by
  intro n; rw [vv, PowerSeries.coeff_mk]; simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow n

theorem Hg_ee {N : ℕ} (i : Fin N) : Hg (ee (MvPolynomial.X i : MvPolynomial (Fin N) ℂ)) := by
  intro n
  unfold ee
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  refine MvPolynomial.IsHomogeneous.sub (Hg_one n) ?_
  split_ifs with h
  · rw [h, mul_one]; exact MvPolynomial.isHomogeneous_X ℂ i
  · rw [mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _

theorem Hg_ga {N : ℕ} (M : ℕ) (i : Fin N) : Hg (ga M (MvPolynomial.X i : MvPolynomial (Fin N) ℂ)) := by
  intro n
  unfold ga
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, mul_smul_comm, mul_one, neg_pow, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
    show (-1 : MvPolynomial (Fin N) ℂ) = MvPolynomial.C (-1) by simp, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul]
  have h := (MvPolynomial.isHomogeneous_C (Fin N) (Ring.choose ((M : ℂ)⁻¹) n * (-1) ^ n)).mul ((MvPolynomial.isHomogeneous_X ℂ i).pow n)
  simpa using h

end series

section forms
open C7Rec
variable {N : ℕ}

theorem lift_leib (k : Fin N) (f g : PowerSeries (Po ℂ N)) :
    lift (MvPolynomial.pderiv k : Derivation ℂ (Po ℂ N) (Po ℂ N)).toLinearMap (f * g) =
      f • lift (MvPolynomial.pderiv k : Derivation ℂ (Po ℂ N) (Po ℂ N)).toLinearMap g +
        g • lift (MvPolynomial.pderiv k : Derivation ℂ (Po ℂ N) (Po ℂ N)).toLinearMap f := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, smul_eq_mul, smul_eq_mul, mul_comm g, PowerSeries.coeff_mul, PowerSeries.coeff_mul, coeff_lift, PowerSeries.coeff_mul,
    map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_lift, coeff_lift]
  change MvPolynomial.pderiv k _ = _ * MvPolynomial.pderiv k _ + MvPolynomial.pderiv k _ * _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

/-- the derivative of the coefficients -/
noncomputable def del (k : Fin N) : Derivation ℂ (PowerSeries (Po ℂ N)) (PowerSeries (Po ℂ N)) :=
  Derivation.mk' (lift (MvPolynomial.pderiv k : Derivation ℂ (Po ℂ N) (Po ℂ N)).toLinearMap) (lift_leib k)

theorem coeff_del (k : Fin N) (n : ℕ) (f : PowerSeries (Po ℂ N)) :
    PowerSeries.coeff n (del k f) = MvPolynomial.pderiv k (PowerSeries.coeff n f) := coeff_lift _ _ _

theorem del_ee (k j : Fin N) : del k (ee (MvPolynomial.X j)) = if j = k then -PowerSeries.X else 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_del]
  unfold ee
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one, map_sub]
  have h1 : MvPolynomial.pderiv k (if n = 0 then (1 : Po ℂ N) else 0) = 0 := by split_ifs <;> simp
  rw [h1, zero_sub]
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl, map_neg, PowerSeries.coeff_X]
    split_ifs <;> simp
  · rw [if_neg hj, map_zero]
    split_ifs <;> simp [MvPolynomial.pderiv_X_of_ne hj]

theorem th_ee (j : Fin N) : th (ee (MvPolynomial.X j : Po ℂ N)) = ee (MvPolynomial.X j) - 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_th]
  unfold ee
  rw [map_sub, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one]
  rcases eq_or_ne n 1 with rfl | h
  · simp
  · rw [if_neg h]; rcases eq_or_ne n 0 with rfl | h0
    · simp
    · simp [h0]

/-- `prod_j (1 - z_j u)^c` -/
noncomputable def HH (N : ℕ) : PowerSeries (Po ℂ N) := ∏ j, (ee (MvPolynomial.X j) * ga N (MvPolynomial.X j))

noncomputable def gg (N : ℕ) (i : Fin N) : PowerSeries (Po ℂ N) := vv (MvPolynomial.X i) * HH N
/-- **the forms** -/
noncomputable def FF (N : ℕ) (i : Fin N) : Po ℂ N := PowerSeries.coeff (N + 1) (gg N i)

theorem gg_hg (i : Fin N) : Hg (gg N i) := Hg_mul (Hg_vv i) (Hg_prod _ _ fun j _ => Hg_mul (Hg_ee j) (Hg_ga N j))

theorem gg_perm (σ : Equiv.Perm (Fin N)) (i : Fin N) (n : ℕ) :
    MvPolynomial.rename σ (PowerSeries.coeff n (gg N i)) = PowerSeries.coeff n (gg N (σ i)) := by
  have h : PowerSeries.map ((MvPolynomial.rename σ : Po ℂ N →ₐ[ℂ] Po ℂ N) : Po ℂ N →+* Po ℂ N) (gg N i) = gg N (σ i) := by
    unfold gg HH
    rw [map_mul, map_prod, map_vv, MvPolynomial.rename_X, ← Equiv.prod_comp σ (fun j => ee (MvPolynomial.X j : Po ℂ N) * ga N (MvPolynomial.X j))]
    congr 1
    exact prod_congr rfl fun j _ => by rw [map_mul, map_ee, map_ga, MvPolynomial.rename_X]
  rw [← h, PowerSeries.coeff_map]; rfl

theorem factor_der {R : Type*} [CommRing R] [Algebra R (PowerSeries (Po ℂ N))] (hN : 0 < N)
    (Δ : Derivation R (PowerSeries (Po ℂ N)) (PowerSeries (Po ℂ N))) :
    (N : PowerSeries (Po ℂ N)) * Δ (HH N) = (∑ j, ((N : PowerSeries (Po ℂ N)) + 1) * (vv (MvPolynomial.X j) * Δ (ee (MvPolynomial.X j)))) * HH N := by
  unfold HH
  refine der_prod Δ _ _ _ _ fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 := der_ga hN Δ (MvPolynomial.X j : Po ℂ N)
  have h2 := ee_vv (MvPolynomial.X j : Po ℂ N)
  linear_combination ee (MvPolynomial.X j : Po ℂ N) * h1 -
    (N : PowerSeries (Po ℂ N)) * ga N (MvPolynomial.X j) * Δ (ee (MvPolynomial.X j)) * h2

theorem vv_sub (a b : Po ℂ N) : vv a - vv b = PowerSeries.C (a - b) * (PowerSeries.X * vv a * vv b) := by
  have h1 := ee_vv a
  have h2 := ee_vv b
  unfold ee at h1 h2
  rw [map_sub]
  linear_combination (-vv a) * h2 + vv b * h1

theorem coeff_N_mul (n : ℕ) (f : PowerSeries (Po ℂ N)) : PowerSeries.coeff n ((N : PowerSeries (Po ℂ N)) * f) = (N : Po ℂ N) * PowerSeries.coeff n f := by
  rw [← map_natCast (PowerSeries.C : Po ℂ N →+* _), PowerSeries.coeff_C_mul]

theorem dd_gg {i j : Fin N} (hij : i ≠ j) (n : ℕ) : dd i j (PowerSeries.coeff n (gg N i)) = PowerSeries.coeff n (PowerSeries.X * vv (MvPolynomial.X j) * gg N i) := by
  refine eq_dd hij ?_
  have h : sw i j (PowerSeries.coeff n (gg N i)) = PowerSeries.coeff n (gg N j) := by
    have := gg_perm (Equiv.swap i j) i n; rwa [Equiv.swap_apply_left] at this
  rw [h, ← PowerSeries.coeff_C_mul, ← map_sub]
  congr 1
  unfold gg
  linear_combination (-HH N) * vv_sub (MvPolynomial.X i : Po ℂ N) (MvPolynomial.X j)

theorem dd_gg' {i k : Fin N} (hij : k ≠ i) (n : ℕ) : dd k i (PowerSeries.coeff n (gg N i)) = -PowerSeries.coeff n (PowerSeries.X * vv (MvPolynomial.X k) * gg N i) := by
  refine eq_dd hij ?_
  have h : sw k i (PowerSeries.coeff n (gg N i)) = PowerSeries.coeff n (gg N k) := by
    have := gg_perm (Equiv.swap k i) i n; rwa [Equiv.swap_apply_right] at this
  rw [h, mul_neg, ← PowerSeries.coeff_C_mul, ← map_sub, ← map_neg]
  congr 1
  unfold gg
  linear_combination HH N * vv_sub (MvPolynomial.X k : Po ℂ N) (MvPolynomial.X i)

theorem dd_gg_zero {i k j : Fin N} (hkj : k ≠ j) (h1 : i ≠ k) (h2 : i ≠ j) (n : ℕ) : dd k j (PowerSeries.coeff n (gg N i)) = 0 := by
  refine eq_dd hkj ?_
  have := gg_perm (Equiv.swap k j) i n
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at this
  rw [mul_zero]; change 0 = _ - MvPolynomial.rename (Equiv.swap k j) _
  rw [this, sub_self]

theorem del_gg (hN : 0 < N) (k i : Fin N) : (N : PowerSeries (Po ℂ N)) * del k (gg N i) =
    ((if i = k then (N : PowerSeries (Po ℂ N)) * (PowerSeries.X * vv (MvPolynomial.X i)) else 0) -
      ((N : PowerSeries (Po ℂ N)) + 1) * (PowerSeries.X * vv (MvPolynomial.X k))) * gg N i := by
  have h1 := factor_der hN (del k)
  have h2 : ∑ j, ((N : PowerSeries (Po ℂ N)) + 1) * (vv (MvPolynomial.X j) * del k (ee (MvPolynomial.X j))) =
      -(((N : PowerSeries (Po ℂ N)) + 1) * (PowerSeries.X * vv (MvPolynomial.X k))) := by
    rw [sum_eq_single k]
    · rw [del_ee, if_pos rfl]; ring
    · intro j _ hj; rw [del_ee, if_neg hj]; ring
    · simp
  rw [h2] at h1
  unfold gg
  rw [Derivation.leibniz, der_vv, del_ee, smul_eq_mul, smul_eq_mul]
  split_ifs with h
  · linear_combination vv (MvPolynomial.X i) * h1
  · linear_combination vv (MvPolynomial.X i) * h1

theorem th_gg (hN : 0 < N) (i : Fin N) : (N : PowerSeries (Po ℂ N)) * th (gg N i) =
    ((N : PowerSeries (Po ℂ N)) * (vv (MvPolynomial.X i) - 1) + ((N : PowerSeries (Po ℂ N)) + 1) * ((N : PowerSeries (Po ℂ N)) - ∑ j, vv (MvPolynomial.X j))) * gg N i := by
  have h1 := factor_der hN (th : Derivation (Po ℂ N) _ _)
  have h2 : ∑ j : Fin N, ((N : PowerSeries (Po ℂ N)) + 1) * (vv (MvPolynomial.X j) * th (ee (MvPolynomial.X j : Po ℂ N))) =
      ((N : PowerSeries (Po ℂ N)) + 1) * ((N : PowerSeries (Po ℂ N)) - ∑ j, vv (MvPolynomial.X j)) := by
    rw [← mul_sum]; congr 1
    have : ∀ j : Fin N, vv (MvPolynomial.X j) * th (ee (MvPolynomial.X j : Po ℂ N)) = 1 - vv (MvPolynomial.X j) := fun j => by
      rw [th_ee]; linear_combination ee_vv (MvPolynomial.X j : Po ℂ N)
    rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h2] at h1
  unfold gg
  rw [Derivation.leibniz, der_vv, th_ee, smul_eq_mul, smul_eq_mul]
  linear_combination vv (MvPolynomial.X i) * h1 - (N : PowerSeries (Po ℂ N)) * HH N * vv (MvPolynomial.X i) * ee_vv (MvPolynomial.X i : Po ℂ N)

theorem N_ne (hN : 0 < N) : (N : Po ℂ N) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)

theorem cc_smul (hN : 0 < N) (f : Po ℂ N) : (N : Po ℂ N) * (cc N • f) = ((N : Po ℂ N) + 1) * f := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h : (N : Po ℂ N) = MvPolynomial.C (N : ℂ) := by simp
  rw [h, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul, cc, mul_div_cancel₀ _ hN0, MvPolynomial.C_add, MvPolynomial.C_1]

/-- **the Dunkl operators kill the forms** -/
theorem FF_kill (k i : Fin N) : D (cc N) k (FF N i) = 0 := by
  have hN : 0 < N := i.pos
  refine mul_left_cancel₀ (N_ne hN) ?_
  rw [mul_zero, D_apply, mul_sub, cc_smul hN, FF, ← coeff_del, ← coeff_N_mul, del_gg hN]
  by_cases h : i = k
  · subst h
    rw [if_pos rfl, sum_congr rfl fun j hj => dd_gg (ne_of_mem_erase hj).symm (N + 1), ← map_sum, ← sum_mul]
    have h1 : ((N : Po ℂ N) + 1) * PowerSeries.coeff (N + 1) ((∑ j ∈ univ.erase i, PowerSeries.X * vv (MvPolynomial.X j)) * gg N i) =
        PowerSeries.coeff (N + 1) (((N : PowerSeries (Po ℂ N)) + 1) * ((∑ j ∈ univ.erase i, PowerSeries.X * vv (MvPolynomial.X j)) * gg N i)) := by
      rw [← PowerSeries.coeff_C_mul, map_add, map_natCast, map_one]
    rw [h1, ← map_sub]
    have h2 := th_gg hN i
    have h3 : ((N : PowerSeries (Po ℂ N)) * (PowerSeries.X * vv (MvPolynomial.X i)) - ((N : PowerSeries (Po ℂ N)) + 1) * (PowerSeries.X * vv (MvPolynomial.X i))) * gg N i -
        ((N : PowerSeries (Po ℂ N)) + 1) * ((∑ j ∈ univ.erase i, PowerSeries.X * vv (MvPolynomial.X j)) * gg N i) =
        PowerSeries.X * ((N : PowerSeries (Po ℂ N)) * (th (gg N i) - (N : PowerSeries (Po ℂ N)) * gg N i)) := by
      rw [← mul_sum]
      rw [← add_sum_erase _ _ (mem_univ i)] at h2
      linear_combination (-PowerSeries.X : PowerSeries (Po ℂ N)) * h2
    rw [h3, PowerSeries.coeff_succ_X_mul, coeff_N_mul, map_sub, coeff_th, coeff_N_mul, sub_self, mul_zero]
  · rw [if_neg h, sum_eq_single i]
    · rw [dd_gg' (Ne.symm h), zero_sub, mul_neg, sub_neg_eq_add, ← PowerSeries.coeff_C_mul, map_add, map_natCast, map_one, ← map_add]
      rw [neg_mul, mul_assoc, neg_add_cancel, map_zero]
    · intro j hj hji
      exact dd_gg_zero (ne_of_mem_erase hj).symm h (Ne.symm hji) _
    · intro h'; exact absurd (mem_erase.mpr ⟨h, mem_univ i⟩) h'

theorem FF_sum (hN : 0 < N) : ∑ i, FF N i = 0 := by
  have h1 := factor_der hN (th : Derivation (Po ℂ N) _ _)
  have h2 : ∀ j : Fin N, vv (MvPolynomial.X j) * th (ee (MvPolynomial.X j : Po ℂ N)) = 1 - vv (MvPolynomial.X j) := fun j => by
    rw [th_ee]; linear_combination ee_vv (MvPolynomial.X j : Po ℂ N)
  rw [← mul_sum, sum_congr rfl fun j _ => h2 j, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have h3 := congrArg (PowerSeries.coeff (N + 1)) h1
  have h4 : ((N : PowerSeries (Po ℂ N)) + 1) * ((N : PowerSeries (Po ℂ N)) - ∑ j, vv (MvPolynomial.X j)) * HH N =
      PowerSeries.C ((N : Po ℂ N) + 1) * ((N : PowerSeries (Po ℂ N)) * HH N - ∑ j, gg N j) := by
    unfold gg; rw [← sum_mul, map_add, map_natCast, map_one]; ring
  rw [h4, coeff_N_mul, coeff_th, PowerSeries.coeff_C_mul, map_sub, coeff_N_mul, map_sum] at h3
  have h5 : ((N : Po ℂ N) + 1) * ∑ i, FF N i = 0 := by
    unfold FF; push_cast at h3; linear_combination h3
  rcases mul_eq_zero.mp h5 with h | h
  · exfalso
    have : ((N + 1 : ℕ) : Po ℂ N) = 0 := by push_cast; exact h
    exact absurd (Nat.cast_eq_zero.mp this) (by omega)
  · exact h

end forms
end HAIMINV

/-! Part 9. The forms have no common zero on the hyperplane of sum zero but the origin. -/

namespace HAIMINV
open Finset

section zero
variable {N : ℕ}

/-- `u d/du` on complex power series -/
noncomputable def th0 : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ) := (PowerSeries.X : PowerSeries ℂ) • (PowerSeries.derivative : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ))

theorem coeff_th0 (m : ℕ) (f : PowerSeries ℂ) : PowerSeries.coeff m (th0 f) = (m : ℂ) * PowerSeries.coeff m f := by
  have : th0 f = PowerSeries.X * PowerSeries.derivative f := rfl
  rw [this]
  cases m with
  | zero => simp
  | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

theorem th0_ee (a : ℂ) : th0 (ee a) = ee a - 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_th0]
  unfold ee
  rw [map_sub, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one]
  rcases eq_or_ne n 1 with rfl | h
  · simp
  · rcases eq_or_ne n 0 with rfl | h0
    · simp
    · simp [h0, h]

/-- the product at a point -/
noncomputable def Hz (z : Fin N → ℂ) : PowerSeries ℂ := ∏ j, (ee (z j) * ga N (z j))

theorem eval_FF (z : Fin N → ℂ) (i : Fin N) : MvPolynomial.eval z (FF N i) = PowerSeries.coeff (N + 1) (vv (z i) * Hz z) := by
  have h : PowerSeries.map ((MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) : MvPolynomial (Fin N) ℂ →+* ℂ) (gg N i) = vv (z i) * Hz z := by
    unfold gg HH Hz
    rw [map_mul, map_prod, map_vv, MvPolynomial.aeval_X]
    congr 1
    exact prod_congr rfl fun j _ => by rw [map_mul, map_ee, map_ga, MvPolynomial.aeval_X]
  rw [← h, PowerSeries.coeff_map]
  exact (RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval z) (FF N i)).symm

theorem vv_sub' (a b : ℂ) : vv a - vv b = PowerSeries.C (a - b) * (PowerSeries.X * (vv a * vv b)) := by
  have h1 := ee_vv a
  have h2 := ee_vv b
  unfold ee at h1 h2
  rw [map_sub]
  linear_combination (-vv a) * h2 + vv b * h1

/-- divided differences: many consecutive coefficients vanish -/
theorem window (z : Fin N → ℂ) (h0 : ∀ i, PowerSeries.coeff (N + 1) (vv (z i) * Hz z) = 0) (t : ℕ) :
    ∀ T : Finset ℂ, T ⊆ univ.image z → T.card = t + 1 → ∀ m, m ≤ N + 1 → N + 1 ≤ m + t →
      PowerSeries.coeff m ((∏ a ∈ T, vv a) * Hz z) = 0 := by
  induction t with
  | zero =>
    intro T hT hc m h1 h2
    obtain ⟨a, rfl⟩ := card_eq_one.mp hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hT (mem_singleton_self a))
    rw [prod_singleton, show m = N + 1 by omega]; exact h0 i
  | succ t ih =>
    intro T hT hc m h1 h2
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < T.card)
    have ea : (∏ x ∈ T, vv x) = vv a * ∏ x ∈ T.erase a, vv x := (mul_prod_erase T _ ha).symm
    have eb : (∏ x ∈ T, vv x) = vv b * ∏ x ∈ T.erase b, vv x := (mul_prod_erase T _ hb).symm
    have hTa := ih (T.erase a) ((erase_subset _ _).trans hT) (by rw [card_erase_of_mem ha]; omega)
    have hTb := ih (T.erase b) ((erase_subset _ _).trans hT) (by rw [card_erase_of_mem hb]; omega)
    have low : ∀ m, m + 1 ≤ N + 1 → N + 1 ≤ m + 1 + t → PowerSeries.coeff m ((∏ a ∈ T, vv a) * Hz z) = 0 := by
      intro m h3 h4
      have e1 : (∏ x ∈ T.erase b, vv x) * Hz z - (∏ x ∈ T.erase a, vv x) * Hz z =
          PowerSeries.C (a - b) * (PowerSeries.X * ((∏ x ∈ T, vv x) * Hz z)) := by
        have hba : b ∈ T.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
        have hab' : a ∈ T.erase b := mem_erase.mpr ⟨hab, ha⟩
        have e2 := (mul_prod_erase (T.erase a) (fun x => (vv x : PowerSeries ℂ)) hba).symm
        have e3 := (mul_prod_erase (T.erase b) (fun x => (vv x : PowerSeries ℂ)) hab').symm
        rw [erase_right_comm] at e3
        rw [ea, e2, e3]
        linear_combination (∏ x ∈ (T.erase a).erase b, vv x) * Hz z * vv_sub' a b
      have e4 := congrArg (PowerSeries.coeff (m + 1)) e1
      rw [map_sub, hTa _ h3 h4, hTb _ h3 h4, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, sub_self] at e4
      exact (mul_eq_zero.mp e4.symm).resolve_left (sub_ne_zero.mpr hab)
    rcases Nat.lt_or_ge m (N + 1) with h | h
    · exact low m h (by omega)
    · obtain rfl : m = N + 1 := by omega
      have e1 : (∏ x ∈ T.erase b, vv x) * Hz z = (∏ x ∈ T, vv x) * Hz z - PowerSeries.C b * (PowerSeries.X * ((∏ x ∈ T, vv x) * Hz z)) := by
        have h5 := ee_vv b
        unfold ee at h5
        rw [eb]
        linear_combination (-(∏ x ∈ T.erase b, vv x) * Hz z) * h5
      have e2 := congrArg (PowerSeries.coeff (N + 1)) e1
      rw [hTb _ (le_refl _) (by omega), map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, low N (le_refl _) (by omega), mul_zero, sub_zero] at e2
      exact e2.symm

/-- the coefficients of a product of factors `1 - a u` -/
theorem prod_ee_coeff (T : Finset ℂ) : PowerSeries.coeff 0 (∏ a ∈ T, ee a) = 1 ∧ ∀ m, T.card < m → PowerSeries.coeff m (∏ a ∈ T, ee a) = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => refine ⟨by simp, fun m hm => ?_⟩; rw [prod_empty, PowerSeries.coeff_one, if_neg (by simp at hm; omega)]
  | insert a T ha ih =>
    have e : ∏ x ∈ insert a T, ee x = ∏ x ∈ T, ee x - PowerSeries.C a * (PowerSeries.X * ∏ x ∈ T, ee x) := by
      rw [prod_insert ha]; conv_lhs => rw [ee]
      ring
    rw [e, card_insert_of_notMem ha]
    constructor
    · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, ih.1]; simp
    · intro m hm
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih.2 _ (by omega), ih.2 _ (by omega)]; simp

/-- the first-order equation, and its result: all later coefficients vanish -/
theorem tail_zero (hN : 0 < N) (z : Fin N → ℂ) (h0 : ∀ i, PowerSeries.coeff (N + 1) (vv (z i) * Hz z) = 0) :
    ∀ m, N + 1 < m + (univ.image z).card → PowerSeries.coeff m ((∏ a ∈ univ.image z, vv a) * Hz z) = 0 := by
  classical
  set S := univ.image z with hS
  set K := (∏ a ∈ S, vv a) * Hz z with hK
  set e := ∏ a ∈ S, ee a with he
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hS1 : 0 < S.card := card_pos.mpr ⟨z ⟨0, hN⟩, mem_image_of_mem _ (mem_univ _)⟩
  have h1 : (N : PowerSeries ℂ) * th0 (Hz z) = (∑ j, ((N : PowerSeries ℂ) + 1) * (1 - vv (z j))) * Hz z := by
    unfold Hz
    refine der_prod th0 _ _ _ _ fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h2 := der_ga hN th0 (z j)
    have h3 := ee_vv (z j)
    rw [th0_ee] at h2 ⊢
    linear_combination ee (z j) * h2 + ga N (z j) * (ee (z j) + (N : PowerSeries ℂ)) * h3
  have h2 : (N : PowerSeries ℂ) * th0 (∏ a ∈ S, vv a) = (∑ a ∈ S, (N : PowerSeries ℂ) * (vv a - 1)) * ∏ a ∈ S, vv a := by
    refine der_prod th0 _ _ _ _ fun a _ => ?_
    rw [der_vv, th0_ee]
    linear_combination (-(N : PowerSeries ℂ) * vv a) * ee_vv a
  have h3 : (N : PowerSeries ℂ) * th0 K = (∑ a ∈ S, (N : PowerSeries ℂ) * (vv a - 1) + ∑ j, ((N : PowerSeries ℂ) + 1) * (1 - vv (z j))) * K := by
    rw [hK, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (∏ a ∈ S, vv a) * h1 + Hz z * h2
  have h4 : ∀ a ∈ S, e * vv a = ∏ b ∈ S.erase a, ee b := by
    intro a ha
    rw [he, ← mul_prod_erase S _ ha]; linear_combination (∏ b ∈ S.erase a, ee b) * ee_vv a
  set Q : PowerSeries ℂ := ∑ a ∈ S, (N : PowerSeries ℂ) * (∏ b ∈ S.erase a, ee b - e) + ∑ j, ((N : PowerSeries ℂ) + 1) * (e - ∏ b ∈ S.erase (z j), ee b) with hQ
  have h5 : (N : PowerSeries ℂ) * (e * th0 K) = Q * K := by
    have h6 : e * (∑ a ∈ S, (N : PowerSeries ℂ) * (vv a - 1) + ∑ j, ((N : PowerSeries ℂ) + 1) * (1 - vv (z j))) = Q := by
      rw [hQ, mul_add, mul_sum, mul_sum]
      congr 1
      · exact sum_congr rfl fun a ha => by rw [← h4 a ha]; ring
      · exact sum_congr rfl fun j _ => by rw [← h4 (z j) (mem_image_of_mem _ (mem_univ _))]; ring
    rw [← h6]; linear_combination e * h3
  have hcN : ∀ (m : ℕ) (f : PowerSeries ℂ), PowerSeries.coeff m ((N : PowerSeries ℂ) * f) = (N : ℂ) * PowerSeries.coeff m f := fun m f => by
    rw [← map_natCast (PowerSeries.C : ℂ →+* _), PowerSeries.coeff_C_mul]
  have hcN1 : ∀ (m : ℕ) (f : PowerSeries ℂ), PowerSeries.coeff m (((N : PowerSeries ℂ) + 1) * f) = ((N : ℂ) + 1) * PowerSeries.coeff m f := fun m f => by
    rw [add_mul, one_mul, map_add, hcN]; ring
  have he0 : PowerSeries.coeff 0 e = 1 ∧ ∀ m, S.card < m → PowerSeries.coeff m e = 0 := prod_ee_coeff S
  have heT : ∀ a, PowerSeries.coeff 0 (∏ b ∈ S.erase a, ee b) = 1 ∧ ∀ m, S.card < m → PowerSeries.coeff m (∏ b ∈ S.erase a, ee b) = 0 :=
    fun a => ⟨(prod_ee_coeff _).1, fun m hm => (prod_ee_coeff _).2 m (lt_of_le_of_lt (card_le_card (erase_subset _ _)) hm)⟩
  have hQ0 : PowerSeries.coeff 0 Q = 0 := by
    rw [hQ, map_add, map_sum, map_sum, sum_eq_zero, sum_eq_zero, add_zero]
    · intro j _; rw [hcN1, map_sub, he0.1, (heT _).1, sub_self, mul_zero]
    · intro a _; rw [hcN, map_sub, he0.1, (heT _).1, sub_self, mul_zero]
  have hQm : ∀ m, S.card < m → PowerSeries.coeff m Q = 0 := by
    intro m hm
    rw [hQ, map_add, map_sum, map_sum, sum_eq_zero, sum_eq_zero, add_zero]
    · intro j _; rw [hcN1, map_sub, he0.2 m hm, (heT _).2 m hm, sub_self, mul_zero]
    · intro a _; rw [hcN, map_sub, he0.2 m hm, (heT _).2 m hm, sub_self, mul_zero]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge (N + 1) m with h | h
    · have h6 := congrArg (PowerSeries.coeff m) h5
      have hz : ∀ p ∈ antidiagonal m, p ≠ (0, m) → p.1 ≤ S.card → PowerSeries.coeff p.2 K = 0 := by
        intro p hp hne hle
        have hp' := mem_antidiagonal.mp hp
        have h7 : p.1 ≠ 0 := by
          intro h8; exact hne (Prod.ext h8 (by simp only; omega))
        exact ih _ (by omega) (by omega)
      rw [hcN, PowerSeries.coeff_mul, PowerSeries.coeff_mul, sum_eq_single (0, m), sum_eq_single (0, m)] at h6
      · simp only [he0.1, hQ0, coeff_th0, zero_mul, one_mul] at h6
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left hN0)).resolve_left hm0
      · intro p hp hne
        rcases Nat.lt_or_ge S.card p.1 with h7 | h7
        · rw [hQm _ h7, zero_mul]
        · rw [hz p hp hne h7, mul_zero]
      · intro h7; exact absurd (mem_antidiagonal.mpr (zero_add m)) h7
      · intro p hp hne
        rcases Nat.lt_or_ge S.card p.1 with h7 | h7
        · rw [he0.2 _ h7, zero_mul]
        · rw [coeff_th0, hz p hp hne h7, mul_zero, mul_zero]
      · intro h7; exact absurd (mem_antidiagonal.mpr (zero_add m)) h7
    · exact window z h0 (S.card - 1) S (le_refl _) (by omega) m h (by omega)

/-- `1 - a u` as a polynomial -/
noncomputable def pe (a : ℂ) : Polynomial ℂ := 1 - Polynomial.C a * Polynomial.X

theorem pe_coe (a : ℂ) : ((pe a : Polynomial ℂ) : PowerSeries ℂ) = ee a := by simp [pe, ee]

theorem pe_ne (a : ℂ) : pe a ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp [pe] at this

theorem pe_count {a : ℂ} (ha : a ≠ 0) (b : ℂ) : (pe b).roots.count a⁻¹ = if b = a then 1 else 0 := by
  split_ifs with h
  · subst h
    have : pe b = Polynomial.C (-b) * (Polynomial.X - Polynomial.C b⁻¹) := by
      rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ ha]; simp [pe]; ring
    rw [this, Polynomial.roots_C_mul _ (neg_ne_zero.mpr ha), Polynomial.roots_X_sub_C, Multiset.count_singleton_self]
  · rw [Multiset.count_eq_zero, Polynomial.mem_roots (pe_ne b)]
    intro h1
    have : 1 - b * a⁻¹ = 0 := by simpa [pe, Polynomial.IsRoot] using h1
    apply h; field_simp at this; linear_combination -this

theorem FF_zero (z : Fin N → ℂ) (hs : ∑ i, z i = 0) (h0 : ∀ i, MvPolynomial.eval z (FF N i) = 0) : z = 0 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  have h1 : ∀ i, PowerSeries.coeff (N + 1) (vv (z i) * Hz z) = 0 := fun i => by rw [← eval_FF]; exact h0 i
  have h2 := tail_zero hN z h1
  set S := univ.image z with hS
  set K := (∏ a ∈ S, vv a) * Hz z with hK
  have hS1 : 0 < S.card := card_pos.mpr ⟨z ⟨0, hN⟩, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨k, hk⟩ : ∃ k : Polynomial ℂ, (k : PowerSeries ℂ) = K := by
    refine ⟨PowerSeries.trunc (N + 2) K, PowerSeries.ext fun m => ?_⟩
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · rfl
    · exact (h2 m (by omega)).symm
  have h3 : (∏ a ∈ S, ee a) * K = Hz z := by
    rw [hK, ← mul_assoc, ← prod_mul_distrib, prod_congr rfl fun a _ => ee_vv a, prod_const_one, one_mul]
  have h4 : Hz z ^ N = ∏ j, ee (z j) ^ (N + 1) := by
    unfold Hz
    rw [← prod_pow]
    exact prod_congr rfl fun j _ => by rw [mul_pow, ga_pow hN, pow_succ]
  have h5 : (∏ a ∈ S, pe a) ^ N * k ^ N = ∏ j, pe (z j) ^ (N + 1) := by
    apply Polynomial.coe_injective ℂ
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, hk, ← mul_pow]
    have h6 : ((∏ a ∈ S, pe a : Polynomial ℂ) : PowerSeries ℂ) = ∏ a ∈ S, ee a := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]; exact prod_congr rfl fun a _ => pe_coe a
    have h7 : ((∏ j, pe (z j) ^ (N + 1) : Polynomial ℂ) : PowerSeries ℂ) = ∏ j, ee (z j) ^ (N + 1) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      exact prod_congr rfl fun a _ => by rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, pe_coe]
    rw [h6, h7, h3, h4]
  by_contra hne
  obtain ⟨j0, hj0⟩ : ∃ j, z j ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  set a := z j0 with ha
  have hr : (∏ j, pe (z j) ^ (N + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (pe_ne _)
  have hl := hr
  rw [← h5] at hl
  have h6 := congrArg (fun p : Polynomial ℂ => p.roots.count a⁻¹) h5
  have hpS : (∏ a ∈ S, pe a) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pe_ne _
  rw [Polynomial.roots_mul hl, Multiset.count_add, Polynomial.roots_pow, Polynomial.roots_pow, Multiset.count_nsmul, Multiset.count_nsmul,
    Polynomial.roots_prod _ _ hpS, Polynomial.roots_prod _ _ hr, Multiset.count_bind, Multiset.count_bind] at h6
  have e1 : (Multiset.map (fun b => (pe b).roots.count a⁻¹) S.val).sum = 1 := by
    change ∑ b ∈ S, (pe b).roots.count a⁻¹ = 1
    rw [sum_congr rfl fun b _ => pe_count hj0 b, sum_ite_eq' S a, if_pos (mem_image_of_mem _ (mem_univ _))]
  have e2 : (Multiset.map (fun j => ((pe (z j)) ^ (N + 1)).roots.count a⁻¹) (univ : Finset (Fin N)).val).sum = (N + 1) * (univ.filter fun j => z j = a).card := by
    change ∑ j, ((pe (z j)) ^ (N + 1)).roots.count a⁻¹ = _
    have : ∀ j, ((pe (z j)) ^ (N + 1)).roots.count a⁻¹ = (N + 1) * if z j = a then 1 else 0 := fun j => by
      rw [Polynomial.roots_pow, Multiset.count_nsmul, pe_count hj0]
    rw [sum_congr rfl fun j _ => this j, ← mul_sum, card_filter]
  rw [e1, e2] at h6
  set M := (univ.filter fun j => z j = a).card with hM
  have hM1 : 0 < M := card_pos.mpr ⟨j0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hM2 : M ≤ N := by have := card_le_univ (univ.filter fun j => z j = a); rwa [Fintype.card_fin] at this
  have hd : N ∣ (N + 1) * M := ⟨1 + k.roots.count a⁻¹, by rw [← h6]; ring⟩
  have hd' : N ∣ M := (Nat.Coprime.dvd_mul_left (by simp)).mp hd
  have hMN : M = N := le_antisymm hM2 (Nat.le_of_dvd hM1 hd')
  have hall : ∀ j, z j = a := by
    have h7 : (univ.filter fun j => z j = a) = univ := eq_univ_of_card _ (by rw [← hM, hMN, Fintype.card_fin])
    intro j
    have h8 : j ∈ (univ.filter fun j => z j = a) := by rw [h7]; exact mem_univ j
    exact (mem_filter.mp h8).2
  rw [sum_congr rfl fun j _ => hall j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rcases mul_eq_zero.mp hs with h | h
  · exact absurd (Nat.cast_eq_zero.mp h) (by omega)
  · exact hj0 h

/-- **the forms have all the listed properties** -/
theorem FF_sing (hN : 0 < N) : Sing (FF N) where
  hom i := gg_hg i (N + 1)
  perm σ i := gg_perm σ i (N + 1)
  kill k i := FF_kill k i
  sum0 := FF_sum hN
  zero := FF_zero

end zero
end HAIMINV

/-! Part 10. The quotient has finite dimension; the quotient by `N` forms `F_i + p^(N+1)` is `N + 1` copies of it. -/

namespace HAIMINV
open Finset MvPolynomial C7Rec

section ten
variable {N : ℕ}

/-- an ideal whose only zero is the origin has a finite-dimensional quotient -/
theorem fin_of_zero (I : Ideal (Po ℂ N)) (h : ∀ z ∈ zeroLocus ℂ I, z = 0) : FiniteDimensional ℂ (Po ℂ N ⧸ I) := by
  have h1 : ∀ i, (X i : Po ℂ N) ∈ I.radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, mem_vanishingIdeal_iff]
    intro z hz
    rw [h z hz]; simp
  have h2 : ∀ f : Po ℂ N, IsIntegral ℂ (Ideal.Quotient.mk I f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (R := ℂ) (A := Po ℂ N ⧸ I) (x := a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨k, hk⟩ := h1 i
      refine IsIntegral.of_pow (n := k + 1) (Nat.succ_pos k) ?_
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hk)]
      exact isIntegral_zero
  have : Algebra.IsIntegral ℂ (Po ℂ N ⧸ I) := ⟨fun x => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x; exact h2 f⟩
  exact Algebra.IsIntegral.finite

theorem Q_finite {F : Fin N → Po ℂ N} (hF : Sing F) : FiniteDimensional ℂ (Po ℂ N ⧸ JJ F) := by
  refine fin_of_zero _ fun z hz => ?_
  rw [mem_zeroLocus_iff] at hz
  refine hF.zero z ?_ fun i => ?_
  · have := hz _ (pp_mem F); simpa [pp] using this
  · have := hz _ (F_mem F i); rwa [aeval_eq_eval] at this

/-- the sum of the derivatives -/
noncomputable def dlt (N : ℕ) : Po ℂ N →ₗ[ℂ] Po ℂ N := ∑ k, (pderiv k : Derivation ℂ (Po ℂ N) (Po ℂ N)).toLinearMap

theorem dlt_apply (f : Po ℂ N) : dlt N f = ∑ k, pderiv k f := by rw [dlt, LinearMap.sum_apply]; rfl

theorem dlt_mul (f g : Po ℂ N) : dlt N (f * g) = dlt N f * g + f * dlt N g := by
  rw [dlt_apply, dlt_apply, dlt_apply, sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem dlt_pp : dlt N (pp N) = C (N : ℂ) := by
  rw [dlt_apply, sum_congr rfl fun k _ => show pderiv k (pp N) = 1 from ?_]
  · simp
  · unfold pp
    rw [map_sum, sum_eq_single k]
    · exact pderiv_X_self k
    · intro j _ hj; exact pderiv_X_of_ne hj
    · simp

theorem dlt_F {F : Fin N → Po ℂ N} (hF : Sing F) (i : Fin N) : dlt N (F i) = 0 := by
  rw [dlt_apply, ← sum_D (cc N)]
  exact sum_eq_zero fun k _ => hF.kill k i

theorem dlt_iter (i : ℕ) (h : Po ℂ N) : (dlt N ^ i) (pp N * h) = pp N * (dlt N ^ i) h + ((i : ℂ) * N) • (dlt N ^ (i - 1)) h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, dlt_mul, dlt_pp, Module.End.mul_apply, Nat.add_sub_cancel]
    have e : ((i : ℂ) * N) • dlt N ((dlt N ^ (i - 1)) h) = ((i : ℂ) * N) • (dlt N ^ i) h := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hi]
    rw [e, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, C_mul, C_mul]
    push_cast; rw [C_add, C_1]; ring

/-- the ideal of the forms -/
noncomputable def JF (F : Fin N → Po ℂ N) : Ideal (Po ℂ N) := Ideal.span (Set.range F)

theorem JF_le (F : Fin N → Po ℂ N) : JF F ≤ JJ F := Ideal.span_mono (Set.subset_insert _ _)

theorem mem_JJ {F : Fin N → Po ℂ N} {g : Po ℂ N} : g ∈ JJ F ↔ ∃ a, ∃ b ∈ JF F, a * pp N + b = g := by
  unfold JJ JF
  rw [Ideal.span_insert, Ideal.mem_span_singleton_sup]

theorem dlt_JF {F : Fin N → Po ℂ N} (hF : Sing F) (i : ℕ) : ∀ f ∈ JF F, (dlt N ^ i) f ∈ JF F := by
  have h1 : ∀ f ∈ JF F, dlt N f ∈ JF F := by
    intro f hf
    unfold JF at hf
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; rw [dlt_F hF]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x hx' hx => rw [smul_eq_mul, dlt_mul]; exact add_mem (Ideal.mul_mem_left _ _ hx') (Ideal.mul_mem_left _ _ hx)
  induction i with
  | zero => intro f hf; simpa using hf
  | succ i ih => intro f hf; rw [pow_succ', Module.End.mul_apply]; exact h1 _ (ih f hf)

theorem smul_memI (I : Ideal (Po ℂ N)) (a : ℂ) {f : Po ℂ N} (hf : f ∈ I) : a • f ∈ I := by
  rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hf

theorem dlt_ker {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) (j : ℕ) : ∀ g : Po ℂ N, (∀ k < j, (dlt N ^ k) g ∈ JJ F) →
    ∃ h, ∃ r ∈ JF F, g = pp N ^ j * h + r := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  induction j with
  | zero => intro g _; exact ⟨g, 0, zero_mem _, by simp⟩
  | succ j ih =>
    intro g hg
    have h0 := hg 0 (Nat.succ_pos j)
    rw [pow_zero, Module.End.one_apply] at h0
    obtain ⟨a, b, hb, rfl⟩ := mem_JJ.mp h0
    obtain ⟨h, r, hr, e⟩ := ih a fun k hk => by
      have h1 := hg (k + 1) (by omega)
      rw [mul_comm a, map_add, dlt_iter, Nat.add_sub_cancel] at h1
      have h2 := sub_mem (sub_mem h1 (JF_le F (dlt_JF hF (k + 1) b hb))) (Ideal.mul_mem_right ((dlt N ^ (k + 1)) a) _ (pp_mem F))
      have h3 : pp N * (dlt N ^ (k + 1)) a + (((k + 1 : ℕ) : ℂ) * N) • (dlt N ^ k) a + (dlt N ^ (k + 1)) b - (dlt N ^ (k + 1)) b -
          pp N * (dlt N ^ (k + 1)) a = (((k + 1 : ℕ) : ℂ) * N) • (dlt N ^ k) a := by ring
      rw [h3] at h2
      have h4 : (((k + 1 : ℕ) : ℂ) * N) ≠ 0 := mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero k)) hN0
      have h5 := smul_memI _ (((k + 1 : ℕ) : ℂ) * N)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at h5
    exact ⟨h, r * pp N + b, add_mem (Ideal.mul_mem_right _ _ hr) hb, by rw [e]; ring⟩

/-- powers of `p` under the sum of the derivatives -/
theorem dlt_pow {F : Fin N → Po ℂ N} (k : ℕ) : ∀ f : Po ℂ N, (∀ i < k, (dlt N ^ i) (pp N ^ k * f) ∈ JJ F) ∧
    (dlt N ^ k) (pp N ^ k * f) - ((k.factorial : ℂ) * (N : ℂ) ^ k) • f ∈ JJ F := by
  induction k with
  | zero => intro f; refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩; simp
  | succ k ih =>
    intro f
    obtain ⟨h1, h2⟩ := ih f
    have e : pp N ^ (k + 1) * f = pp N * (pp N ^ k * f) := by ring
    rw [e]
    constructor
    · intro i hi
      rw [dlt_iter]
      refine add_mem (Ideal.mul_mem_right _ _ (pp_mem F)) ?_
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp
      · exact smul_memI _ _ (h1 _ (by omega))
    · rw [dlt_iter, Nat.add_sub_cancel]
      have h3 := smul_memI _ (((k + 1 : ℕ) : ℂ) * N) h2
      have h4 := add_mem (Ideal.mul_mem_right ((dlt N ^ (k + 1)) (pp N ^ k * f)) _ (pp_mem F)) h3
      convert h4 using 1
      have : (((k + 1).factorial : ℂ) * (N : ℂ) ^ (k + 1)) = (((k + 1 : ℕ) : ℂ) * N * ((k.factorial : ℂ) * (N : ℂ) ^ k)) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast; ring
      rw [smul_sub, smul_smul, this, add_sub_assoc]

/-- the forms `F_i + p^(N+1)` -/
noncomputable def Fh (F : Fin N → Po ℂ N) (i : Fin N) : Po ℂ N := F i + pp N ^ (N + 1)

theorem Fh_hom {F : Fin N → Po ℂ N} (hF : Sing F) (i : Fin N) : (Fh F i).IsHomogeneous (N + 1) := by
  have h : (pp N).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℂ i
  have := h.pow (N + 1)
  rw [one_mul] at this
  exact (hF.hom i).add this

theorem Fh_perm {F : Fin N → Po ℂ N} (hF : Sing F) (σ : Equiv.Perm (Fin N)) (i : Fin N) : rename σ (Fh F i) = Fh F (σ i) := by
  unfold Fh; rw [map_add, map_pow, rename_pp, hF.perm]

theorem pp_JFh {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) : pp N ^ (N + 1) ∈ JF (Fh F) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h : ∑ i, Fh F i ∈ JF (Fh F) := sum_mem fun i _ => Ideal.subset_span ⟨i, rfl⟩
  have e : ∑ i, Fh F i = (N : ℂ) • pp N ^ (N + 1) := by
    unfold Fh; rw [sum_add_distrib, hF.sum0, zero_add, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℂ]
  rw [e] at h
  have := smul_memI _ (N : ℂ)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hN0, one_smul] at this

theorem F_JFh {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) (i : Fin N) : F i ∈ JF (Fh F) := by
  have h : Fh F i ∈ JF (Fh F) := Ideal.subset_span ⟨i, rfl⟩
  have := sub_mem h (pp_JFh hF hN)
  unfold Fh at this
  rwa [add_sub_cancel_right] at this

/-- the Taylor coefficients in the direction of the sum -/
noncomputable def Ta (F : Fin N → Po ℂ N) : Po ℂ N →ₗ[ℂ] (Fin (N + 1) → Po ℂ N ⧸ JJ F) :=
  LinearMap.pi fun k => (Ideal.Quotient.mkₐ ℂ (JJ F)).toLinearMap ∘ₗ (dlt N ^ (k : ℕ))

theorem Ta_apply (F : Fin N → Po ℂ N) (f : Po ℂ N) (k : Fin (N + 1)) : Ta F f k = Ideal.Quotient.mk (JJ F) ((dlt N ^ (k : ℕ)) f) := rfl

theorem Ta_zero {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) (f : Po ℂ N) : Ta F f = 0 ↔ f ∈ JF (Fh F) := by
  constructor
  · intro h
    obtain ⟨g, r, hr, e⟩ := dlt_ker hF hN (N + 1) f fun k hk => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h ⟨k, hk⟩)
    have h1 : JF F ≤ JF (Fh F) := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact F_JFh hF hN i)
    rw [e]; exact add_mem (Ideal.mul_mem_right _ _ (pp_JFh hF hN)) (h1 hr)
  · intro h
    have key : ∀ f ∈ JF (Fh F), Ta F f = 0 := by
      intro f hf
      unfold JF at hf
      have h2 : ∀ x ∈ Ideal.span (Set.range (Fh F)), ∀ g, Ta F (x * g) = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          intro g
          funext k
          rw [Ta_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Fh, add_mul, map_add]
          exact add_mem (JF_le F (dlt_JF hF _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)))) ((dlt_pow (N + 1) g).1 k k.isLt)
        | zero => intro g; rw [zero_mul, map_zero]
        | add x y _ _ hx hy => intro g; rw [add_mul, map_add, hx, hy, add_zero]
        | smul a x _ hx => intro g; rw [smul_eq_mul, mul_right_comm, mul_comm]; exact hx _
      simpa using h2 f hf 1
    exact key f h

theorem Ta_surj {F : Fin N → Po ℂ N} (hN : 0 < N) : Function.Surjective (Ta F) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have key : ∀ m : ℕ, ∀ v : Fin (N + 1) → Po ℂ N ⧸ JJ F, (∀ i : Fin (N + 1), (i : ℕ) + m < N + 1 → v i = 0) → v ∈ LinearMap.range (Ta F) := by
    intro m
    induction m with
    | zero => intro v hv; exact ⟨0, by rw [map_zero]; exact funext fun i => (hv i (by have := i.isLt; omega)).symm⟩
    | succ m ih =>
      intro v hv
      rcases Nat.lt_or_ge N m with hm | hm
      · exact ih v fun i hi => by omega
      · let k : Fin (N + 1) := ⟨N - m, by omega⟩
        obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (v k)
        set c : ℂ := (((N - m).factorial : ℂ) * (N : ℂ) ^ (N - m)) with hc
        have hc0 : c ≠ 0 := mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _)) (pow_ne_zero _ hN0)
        obtain ⟨h1, h2⟩ := dlt_pow (F := F) (N - m) (c⁻¹ • f)
        rw [← hc, smul_smul, mul_inv_cancel₀ hc0, one_smul] at h2
        obtain ⟨g, hg⟩ := ih (v - Ta F (pp N ^ (N - m) * (c⁻¹ • f))) fun i hi => by
          rw [Pi.sub_apply, Ta_apply]
          rcases Nat.lt_or_ge (i : ℕ) (N - m) with h3 | h3
          · rw [hv i (by omega), Ideal.Quotient.eq_zero_iff_mem.mpr (h1 _ h3), sub_zero]
          · have h4 : i = k := Fin.ext (by simp only [k]; omega)
            rw [h4, ← hf, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub]; exact h2
        exact ⟨g + pp N ^ (N - m) * (c⁻¹ • f), by rw [map_add, hg, sub_add_cancel]⟩
  intro v
  exact key (N + 1) v fun i hi => by omega

/-- **the quotient by the `N` forms is `N + 1` copies of the quotient** -/
theorem hat_iso {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) : ∃ e : (Po ℂ N ⧸ JF (Fh F)) ≃ₗ[ℂ] (Fin (N + 1) → Po ℂ N ⧸ JJ F),
    ∀ f, e (Ideal.Quotient.mk _ f) = Ta F f := by
  let T : (Po ℂ N ⧸ JF (Fh F)) →ₗ[ℂ] (Fin (N + 1) → Po ℂ N ⧸ JJ F) :=
    (((JF (Fh F)).restrictScalars ℂ).liftQ (Ta F) fun f hf => (Ta_zero hF hN f).mpr hf) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℂ (JF (Fh F))).symm.toLinearMap
  have hT : ∀ f, T (Ideal.Quotient.mk _ f) = Ta F f := fun f => rfl
  refine ⟨LinearEquiv.ofBijective T ⟨?_, fun v => ?_⟩, hT⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hT, Ta_zero hF hN] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · obtain ⟨f, rfl⟩ := Ta_surj hN v; exact ⟨_, hT f⟩

theorem hat_dim {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) :
    FiniteDimensional ℂ (Po ℂ N ⧸ JF (Fh F)) ∧ Module.finrank ℂ (Po ℂ N ⧸ JF (Fh F)) = (N + 1) ^ N := by
  have := Q_finite hF
  obtain ⟨e, _⟩ := hat_iso hF hN
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, (Q_dim hF hN).1, smul_eq_mul, ← pow_succ',
    Nat.sub_add_cancel hN]

/-- `z_i` goes to `q z_(σ i)` -/
noncomputable def ph (q : ℂ) (σ : Equiv.Perm (Fin N)) : Po ℂ N →ₗ[ℂ] Po ℂ N := ((rename σ : Po ℂ N →ₐ[ℂ] Po ℂ N).comp (sca q)).toLinearMap

theorem ph_apply (q : ℂ) (σ : Equiv.Perm (Fin N)) (f : Po ℂ N) : ph q σ f = rename σ (sca q f) := rfl

theorem ph_dlt (q : ℂ) (σ : Equiv.Perm (Fin N)) (k : ℕ) (f : Po ℂ N) : (dlt N ^ k) (ph q σ f) = q ^ k • ph q σ ((dlt N ^ k) f) := by
  have h1 : ∀ f, dlt N (ph q σ f) = q • ph q σ (dlt N f) := by
    intro f
    rw [ph_apply, ph_apply, dlt_apply, dlt_apply, map_sum, map_sum, smul_sum, ← Equiv.sum_comp σ (fun k => pderiv k (rename σ (sca q f)))]
    refine sum_congr rfl fun k _ => ?_
    rw [pderiv_rename σ.injective, ← sca_pderiv, map_mul, rename_C, MvPolynomial.smul_eq_C_mul]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h1, Module.End.mul_apply, smul_smul, pow_succ]

theorem trace_block {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (n : ℕ) (q : ℂ) (G : Module.End ℂ E)
    (B : Module.End ℂ (Fin n → E)) (h : ∀ v k, B v k = q ^ (k : ℕ) • G (v k)) :
    LinearMap.trace ℂ _ B = (∑ k ∈ range n, q ^ k) * LinearMap.trace ℂ _ G := by
  classical
  have e : B = ∑ k : Fin n, (LinearMap.single ℂ (fun _ => E) k ∘ₗ (q ^ (k : ℕ) • G)) ∘ₗ LinearMap.proj k := by
    refine LinearMap.ext fun v => funext fun k => ?_
    rw [h, LinearMap.sum_apply, Finset.sum_apply, sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
    · simp
  rw [e, map_sum, sum_mul, ← Fin.sum_univ_eq_sum_range (fun k => q ^ k * LinearMap.trace ℂ _ G)]
  refine sum_congr rfl fun k _ => ?_
  rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
  have : LinearMap.proj k ∘ₗ LinearMap.single ℂ (fun _ => E) k = LinearMap.id := by ext v; simp
  rw [this, LinearMap.id_comp, map_smul, smul_eq_mul]

theorem hat_stable {F : Fin N → Po ℂ N} (hF : Sing F) (q : ℂ) (σ : Equiv.Perm (Fin N)) : ∀ f ∈ JF (Fh F), ph q σ f ∈ JF (Fh F) := by
  intro f hf
  unfold JF at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [ph_apply, sca_hom q (Fh_hom hF i), map_smul, Fh_perm hF]
    exact smul_memI _ _ (Ideal.subset_span ⟨_, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, ph_apply, map_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

/-- **the trace on the quotient by the `N` forms** -/
theorem trace_hat {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) (q : ℂ) (σ : Equiv.Perm (Fin N)) :
    LinearMap.trace ℂ _ (qm (JF (Fh F)) (ph q σ) (hat_stable hF q σ)) = (∑ k ∈ range (N + 1), q ^ k) * LinearMap.trace ℂ _ (GG hF q σ) := by
  have := Q_finite hF
  obtain ⟨e, he⟩ := hat_iso hF hN
  rw [← LinearMap.trace_conj' _ e]
  refine trace_block (N + 1) q _ _ fun v k => ?_
  obtain ⟨x, rfl⟩ := e.surjective v
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, qm_mk, he, he, Ta_apply, Ta_apply, ph_dlt, mk_smul]
  rfl

end ten
end HAIMINV

/-! Part 11. `n` forms of degree `D` in `n` variables with a quotient of dimension `D^n` are a regular sequence. -/

namespace HAIMINV
open Finset MvPolynomial C7Rec

section count
variable {n : ℕ}

/-- exponents of degree at most `K` -/
def Ex (n K : ℕ) : Set (Fin n →₀ ℕ) := {v | (v.sum fun _ e => e) ≤ K}

theorem mem_Ex {K : ℕ} {v : Fin n →₀ ℕ} : v ∈ Ex n K ↔ ∑ i, v i ≤ K := by
  change (v.sum fun _ e => e) ≤ K ↔ _
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]

/-- an exponent of degree at most `K` as a point of a box -/
def ExBox (K : ℕ) (v : Ex n K) : Fin n → Fin (K + 1) := fun i => ⟨v.1 i, by
  have h1 := mem_Ex.mp v.2
  have h2 : v.1 i ≤ ∑ i, v.1 i := single_le_sum (f := fun i => v.1 i) (fun i _ => Nat.zero_le _) (mem_univ i)
  omega⟩

theorem ExBox_inj (K : ℕ) : Function.Injective (ExBox (n := n) K) := by
  intro v w h
  apply Subtype.ext; ext i
  have := congrArg Fin.val (congrFun h i)
  simpa [ExBox] using this

instance (K : ℕ) : Finite (Ex n K) := Finite.of_injective _ (ExBox_inj K)

/-- the number of the exponents -/
noncomputable def yy (n K : ℕ) : ℕ := Nat.card (Ex n K)

theorem yy_le (K : ℕ) : yy n K ≤ (K + 1) ^ n := by
  have := Nat.card_le_card_of_injective _ (ExBox_inj (n := n) K)
  simpa [yy, Nat.card_eq_fintype_card] using this

theorem yy_pos (K : ℕ) : 0 < yy n K := by
  have : Nonempty (Ex n K) := ⟨⟨0, mem_Ex.mpr (by simp)⟩⟩
  exact Nat.card_pos

theorem yy_mono {K L : ℕ} (h : K ≤ L) : yy n K ≤ yy n L :=
  Nat.card_le_card_of_injective (fun v : Ex n K => (⟨v.1, le_trans v.2 h⟩ : Ex n L)) fun v w e => Subtype.ext (congrArg (fun x : Ex n L => x.1) e)

theorem yy_box {D : ℕ} (hD : 1 ≤ D) (K : ℕ) : D ^ n * yy n K ≤ yy n (D * (K + n)) := by
  have h1 : D ^ n * yy n K = Nat.card ((Fin n → Fin D) × Ex n K) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n → Fin D)]; simp [yy]
  rw [h1]
  let g : (Fin n → Fin D) × Ex n K → Ex n (D * (K + n)) := fun p => ⟨Finsupp.equivFunOnFinite.symm fun i => (p.1 i : ℕ) + D * p.2.1 i, by
    rw [mem_Ex]
    have h2 := mem_Ex.mp p.2.2
    have h3 : ∑ i, (p.1 i : ℕ) ≤ ∑ _i : Fin n, D := sum_le_sum fun i _ => (p.1 i).isLt.le
    have h4 : ∑ i, (Finsupp.equivFunOnFinite.symm fun i => (p.1 i : ℕ) + D * p.2.1 i) i = ∑ i, (p.1 i : ℕ) + D * ∑ i, p.2.1 i := by
      rw [mul_sum, ← sum_add_distrib]; rfl
    rw [h4]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
    have h5 := Nat.mul_le_mul_left D h2
    rw [mul_add, mul_comm D n]; omega⟩
  refine Nat.card_le_card_of_injective g ?_
  rintro ⟨r, v⟩ ⟨s, w⟩ h
  have h2 : ∀ i, (r i : ℕ) + D * v.1 i = (s i : ℕ) + D * w.1 i := fun i => DFunLike.congr_fun (congrArg Subtype.val h) i
  have h3 : ∀ i, r i = s i := fun i => by
    have := congrArg (· % D) (h2 i)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (r i).isLt, Nat.mod_eq_of_lt (s i).isLt] at this
    exact Fin.ext this
  refine Prod.ext (funext h3) (Subtype.ext (Finsupp.ext fun i => ?_))
  have h4 := h2 i
  have h5 : (r i : ℕ) = (s i : ℕ) := congrArg Fin.val (h3 i)
  rw [h5] at h4
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) (Nat.add_left_cancel h4)

/-- the count that excludes a relation -/
theorem no_rel {D : ℕ} (hD : 1 ≤ D) (e : ℕ) (h : ∀ K, e ≤ K → yy n (D * K) + yy n (K - e) ≤ D ^ n * yy n K) : False := by
  set A : ℕ := D ^ n with hA
  have hA1 : 0 < A := Nat.pow_pos (by omega)
  set t : ℕ := n + e + 1 with ht
  have h1 : ∀ K, (A + 1) * yy n K ≤ A * yy n (K + t) := by
    intro K
    have h2 := h (K + t) (by omega)
    have h3 := yy_box (n := n) hD (K + e + 1)
    have h4 : D ^ n * yy n K ≤ D ^ n * yy n (K + e + 1) := Nat.mul_le_mul_left _ (yy_mono (by omega))
    rw [show K + e + 1 + n = K + t by omega] at h3
    have h5 : yy n K ≤ yy n (K + t - e) := yy_mono (by omega)
    rw [← hA] at h3 h4
    rw [add_mul, one_mul]; omega
  have h2 : ∀ j, (A + 1) ^ j ≤ A ^ j * yy n (t * j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, one_mul]; exact yy_pos _
    | succ j ih =>
      calc (A + 1) ^ (j + 1) = (A + 1) * (A + 1) ^ j := pow_succ' _ _
        _ ≤ (A + 1) * (A ^ j * yy n (t * j)) := Nat.mul_le_mul_left _ ih
        _ = A ^ j * ((A + 1) * yy n (t * j)) := by ring
        _ ≤ A ^ j * (A * yy n (t * j + t)) := Nat.mul_le_mul_left _ (h1 _)
        _ = A ^ (j + 1) * yy n (t * (j + 1)) := by rw [mul_add, mul_one]; ring
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA1
  set r : ℝ := ((A : ℝ) + 1) / A with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div hAr]; linarith
  have h3 : ∀ j : ℕ, 1 ≤ j → r ^ j ≤ ((t : ℝ) + 1) ^ n * (j : ℝ) ^ n := by
    intro j hj
    rw [hr, div_pow, div_le_iff₀ (pow_pos hAr _), ← mul_pow]
    have h4 : ((A : ℝ) + 1) ^ j ≤ (A : ℝ) ^ j * yy n (t * j) := by exact_mod_cast h2 j
    have h5 : (yy n (t * j) : ℝ) ≤ ((t * j : ℕ) + 1 : ℝ) ^ n := by exact_mod_cast yy_le (n := n) (t * j)
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h6 : ((t * j : ℕ) + 1 : ℝ) ^ n ≤ (((t : ℝ) + 1) * j) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      push_cast; linarith
    calc _ ≤ (A : ℝ) ^ j * yy n (t * j) := h4
      _ ≤ (A : ℝ) ^ j * (((t : ℝ) + 1) * j) ^ n := mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
      _ = _ := mul_comm _ _
  have h4 := tendsto_pow_const_div_const_pow_of_one_lt n hr1
  have hc : (0 : ℝ) < (((t : ℝ) + 1) ^ n)⁻¹ := by positivity
  obtain ⟨j, hj1, hj2⟩ := ((h4.eventually (gt_mem_nhds hc)).and (Filter.eventually_ge_atTop 1)).exists
  have h5 := h3 j hj2
  have hrj : 0 < r ^ j := pow_pos (by linarith) _
  rw [div_lt_iff₀ hrj] at hj1
  have h6 : (0 : ℝ) < ((t : ℝ) + 1) ^ n := by positivity
  have h7 := mul_lt_mul_of_pos_left hj1 h6
  rw [← mul_assoc, mul_inv_cancel₀ h6.ne', one_mul] at h7
  linarith

/-- the space of polynomials of degree at most `K` -/
theorem fr_R (K : ℕ) : FiniteDimensional ℂ (restrictTotalDegree (Fin n) ℂ K) ∧ Module.finrank ℂ (restrictTotalDegree (Fin n) ℂ K) = yy n K := by
  let b := basisRestrictSupport ℂ (Ex n K)
  exact ⟨Module.Finite.of_basis b, Module.finrank_eq_nat_card_basis b⟩

end count

section free
variable {n m D : ℕ}

/-- the combinations of `b_j` with coefficients polynomials in the forms -/
noncomputable def Phi (f : Fin n → Po ℂ n) (b : Fin m → Po ℂ n) : (Fin m → Po ℂ n) →ₗ[ℂ] Po ℂ n :=
  ∑ j, LinearMap.mulLeft ℂ (b j) ∘ₗ (aeval f : Po ℂ n →ₐ[ℂ] Po ℂ n).toLinearMap ∘ₗ LinearMap.proj j

theorem Phi_apply (f : Fin n → Po ℂ n) (b : Fin m → Po ℂ n) (P : Fin m → Po ℂ n) : Phi f b P = ∑ j, b j * aeval f (P j) := by
  rw [Phi, LinearMap.sum_apply]; rfl

theorem Phi_mul (f : Fin n → Po ℂ n) (b : Fin m → Po ℂ n) (h : Po ℂ n) (P : Fin m → Po ℂ n) : Phi f b (fun j => h * P j) = aeval f h * Phi f b P := by
  rw [Phi_apply, Phi_apply, mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem Phi_surj (hD : 1 ≤ D) {f : Fin n → Po ℂ n} (hf : ∀ i, (f i).IsHomogeneous D) {b : Fin m → Po ℂ n} {e : Fin m → ℕ}
    (hb : ∀ j, (b j).IsHomogeneous (e j)) (hs : ∀ g, ∃ c : Fin m → ℂ, g - ∑ j, c j • b j ∈ JF f) (d : ℕ) :
    ∀ g : Po ℂ n, g.IsHomogeneous d → ∃ P : Fin m → Po ℂ n, (∀ j, (P j).totalDegree * D ≤ d) ∧ Phi f b P = g := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g hg
    obtain ⟨c, hc⟩ := hs g
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hc
    have h1 := congrArg (homogeneousComponent d) ha
    rw [map_sub, map_sum, map_sum, homogeneousComponent_of_mem hg, if_pos rfl] at h1
    let c' : Fin m → ℂ := fun j => if e j = d then c j else 0
    have h2 : ∀ j, homogeneousComponent d (c j • b j) = b j * C (c' j) := by
      intro j
      rw [map_smul, homogeneousComponent_of_mem (hb j), MvPolynomial.smul_eq_C_mul, mul_comm]
      by_cases h : e j = d
      · rw [if_pos h.symm]; simp only [c', if_pos h]
      · rw [if_neg (Ne.symm h)]; simp only [c', if_neg h, C_0, mul_zero, zero_mul]
    rw [sum_congr rfl fun j _ => h2 j] at h1
    rcases Nat.lt_or_ge d D with hd | hd
    · have h3 : ∑ i, homogeneousComponent d (a i * f i) = 0 := sum_eq_zero fun i _ => by
        rw [mul_comm]; exact FCKOSZ.comp_mul_low _ _ (hf i) d hd
      rw [h3] at h1
      refine ⟨fun j => C (c' j), fun j => by rw [totalDegree_C, zero_mul]; exact Nat.zero_le _, ?_⟩
      rw [Phi_apply, sum_congr rfl fun j _ => show b j * aeval f (C (c' j)) = b j * C (c' j) by rw [aeval_C]; rfl]
      exact (sub_eq_zero.mp h1.symm).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
      have h3 : ∀ i, homogeneousComponent (k + D) (a i * f i) = f i * homogeneousComponent k (a i) := fun i => by
        rw [mul_comm]; exact FCKOSZ.comp_mul _ _ (hf i) k
      rw [sum_congr rfl fun i _ => h3 i] at h1
      choose P hP1 hP2 using fun i => ih k (by omega) (homogeneousComponent k (a i)) (homogeneousComponent_isHomogeneous k (a i))
      refine ⟨(fun j => C (c' j)) + ∑ i, fun j => X i * P i j, fun j => ?_, ?_⟩
      · have h4 : ((fun j => C (c' j)) + ∑ i, fun j => X i * P i j : Fin m → Po ℂ n) j = C (c' j) + ∑ i, X i * P i j := by
          rw [Pi.add_apply, Finset.sum_apply]
        rw [h4, ← Nat.le_div_iff_mul_le (by omega)]
        refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le _) (totalDegree_finsetSum_le fun i _ => ?_))
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, Nat.le_div_iff_mul_le (by omega)]
        have := hP1 i j
        rw [add_mul, one_mul]; omega
      · rw [map_add, map_sum, sum_congr rfl fun i _ => show Phi f b (fun j => X i * P i j) = f i * homogeneousComponent k (a i) by
          rw [Phi_mul, aeval_X, hP2], h1, Phi_apply,
          sum_congr rfl fun j _ => show b j * aeval f (C (c' j)) = b j * C (c' j) by rw [aeval_C]; rfl]
        ring

theorem Phi_surj' (hD : 1 ≤ D) {f : Fin n → Po ℂ n} (hf : ∀ i, (f i).IsHomogeneous D) {b : Fin m → Po ℂ n} {e : Fin m → ℕ}
    (hb : ∀ j, (b j).IsHomogeneous (e j)) (hs : ∀ g, ∃ c : Fin m → ℂ, g - ∑ j, c j • b j ∈ JF f) (K : ℕ) (g : Po ℂ n) (hg : g.totalDegree ≤ D * K) :
    ∃ P : Fin m → Po ℂ n, (∀ j, (P j).totalDegree ≤ K) ∧ Phi f b P = g := by
  choose P h1 h2 using fun d => Phi_surj hD hf hb hs d (homogeneousComponent d g) (homogeneousComponent_isHomogeneous d g)
  refine ⟨∑ d ∈ range (g.totalDegree + 1), P d, fun j => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine totalDegree_finsetSum_le fun d hd => ?_
    have h3 := h1 d j
    have h4 := mem_range.mp hd
    exact Nat.le_of_mul_le_mul_right (by rw [mul_comm K]; omega) (by omega : 0 < D)
  · rw [map_sum, sum_congr rfl fun d _ => h2 d]; exact sum_homogeneousComponent g

theorem Phi_inj (hD : 1 ≤ D) {f : Fin n → Po ℂ n} (hf : ∀ i, (f i).IsHomogeneous D) {b : Fin m → Po ℂ n} {e : Fin m → ℕ}
    (hb : ∀ j, (b j).IsHomogeneous (e j)) (hs : ∀ g, ∃ c : Fin m → ℂ, g - ∑ j, c j • b j ∈ JF f) (hm : m = D ^ n) :
    ∀ P, Phi f b P = 0 → P = 0 := by
  intro P hP
  by_contra hne
  obtain ⟨j0, hj0⟩ : ∃ j, P j ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  set E := univ.sup fun j => (P j).totalDegree with hE
  have hE' : ∀ j, (P j).totalDegree ≤ E := fun j => le_sup (f := fun j => (P j).totalDegree) (mem_univ j)
  refine no_rel (n := n) hD E fun K hK => ?_
  let W := Fin m → restrictTotalDegree (Fin n) ℂ K
  have := (fr_R (n := n) K).1
  have := (fr_R (n := n) (D * K)).1
  have := (fr_R (n := n) (K - E)).1
  let ι : W →ₗ[ℂ] (Fin m → Po ℂ n) := LinearMap.pi fun j => (restrictTotalDegree (Fin n) ℂ K).subtype ∘ₗ LinearMap.proj j
  let T : W →ₗ[ℂ] Po ℂ n := Phi f b ∘ₗ ι
  have h1 : restrictTotalDegree (Fin n) ℂ (D * K) ≤ LinearMap.range T := by
    intro g hg
    obtain ⟨P', h2, h3⟩ := Phi_surj' hD hf hb hs K g ((mem_restrictTotalDegree _ _ _).mp hg)
    exact ⟨fun j => ⟨P' j, (mem_restrictTotalDegree _ _ _).mpr (h2 j)⟩, h3⟩
  let S : restrictTotalDegree (Fin n) ℂ (K - E) →ₗ[ℂ] LinearMap.ker T :=
    LinearMap.codRestrict _ (LinearMap.pi fun j => LinearMap.codRestrict (restrictTotalDegree (Fin n) ℂ K)
      (LinearMap.mulRight ℂ (P j) ∘ₗ (restrictTotalDegree (Fin n) ℂ (K - E)).subtype) fun h => by
        rw [mem_restrictTotalDegree]
        have h2 := (mem_restrictTotalDegree _ _ _).mp h.2
        have h3 := hE' j
        refine (totalDegree_mul (h : Po ℂ n) (P j)).trans ?_
        omega) fun h => by
      rw [LinearMap.mem_ker]
      change Phi f b (fun j => (h : Po ℂ n) * P j) = 0
      rw [Phi_mul, hP, mul_zero]
  have hS : Function.Injective S := by
    intro h h' e1
    have e2 : (h : Po ℂ n) * P j0 = (h' : Po ℂ n) * P j0 := congrArg (fun x : LinearMap.ker T => ((x.1 j0 : restrictTotalDegree (Fin n) ℂ K) : Po ℂ n)) e1
    exact Subtype.ext (mul_right_cancel₀ hj0 e2)
  have h4 := LinearMap.finrank_range_add_finrank_ker T
  have h5 : Module.finrank ℂ W = D ^ n * yy n K := by
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, (fr_R K).2, smul_eq_mul, hm]
  have h6 : yy n (D * K) ≤ Module.finrank ℂ (LinearMap.range T) := by rw [← (fr_R (n := n) (D * K)).2]; exact Submodule.finrank_mono h1
  have h7 : yy n (K - E) ≤ Module.finrank ℂ (LinearMap.ker T) := by rw [← (fr_R (n := n) (K - E)).2]; exact LinearMap.finrank_le_finrank_of_injective hS
  rw [← h5]
  exact (Nat.add_le_add h6 h7).trans_eq h4

/-- **regularity** -/
theorem isReg_of_dim (hD : 1 ≤ D) {f : Fin n → Po ℂ n} (hf : ∀ i, (f i).IsHomogeneous D) (hfin : FiniteDimensional ℂ (Po ℂ n ⧸ JF f))
    (hdim : Module.finrank ℂ (Po ℂ n ⧸ JF f) = D ^ n) : FCKOSZ.IsReg f := by
  classical
  let s : Set (Po ℂ n ⧸ JF f) := Set.range fun v : Fin n →₀ ℕ => Ideal.Quotient.mk (JF f) (monomial v 1)
  have hsp : Submodule.span ℂ s = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [g.as_sum, map_sum]
    refine sum_mem fun v _ => ?_
    have : monomial v (g.coeff v) = (g.coeff v) • (monomial v 1 : Po ℂ n) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this, mk_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  obtain ⟨β, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ s
  have hm : Module.finrank ℂ (Submodule.span ℂ s) = D ^ n := by rw [hsp, finrank_top, hdim]
  choose v hv using h1
  let b : Fin (Module.finrank ℂ (Submodule.span ℂ s)) → Po ℂ n := fun j => monomial (v j) 1
  have hb : ∀ j, (b j).IsHomogeneous (v j).degree := fun j => isHomogeneous_monomial _ rfl
  have hs : ∀ g, ∃ c : Fin (Module.finrank ℂ (Submodule.span ℂ s)) → ℂ, g - ∑ j, c j • b j ∈ JF f := by
    intro g
    have h3 : Ideal.Quotient.mk (JF f) g ∈ Submodule.span ℂ (Set.range β) := by rw [h2, hsp]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h3
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, ← hc, sub_eq_zero]
    exact sum_congr rfl fun j _ => by rw [mk_smul]; exact congrArg _ (hv j).symm
  have hinj := Phi_inj hD hf hb hs hm
  have hsurj : ∀ g, ∃ P, Phi f b P = g := fun g => by
    obtain ⟨P, _, hP⟩ := Phi_surj' hD hf hb hs g.totalDegree g (Nat.le_mul_of_pos_left _ (by omega)); exact ⟨P, hP⟩
  -- the ideal of the first forms, in coordinates
  have key : ∀ (k : ℕ) (g : Po ℂ n), g ∈ FCKOSZ.Jc f k → ∃ P, (∀ j, P j ∈ FCKOSZ.Jc (fun i : Fin n => (X i : Po ℂ n)) k) ∧ Phi f b P = g := by
    intro k g hg
    unfold FCKOSZ.Jc at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨P, hP⟩ := hsurj 1
      refine ⟨fun j => X i * P j, fun j => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩), ?_⟩
      rw [Phi_mul, hP, aeval_X, mul_one]
    | zero => exact ⟨0, fun j => zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, h1, rfl⟩ := hx
      obtain ⟨P', h1', rfl⟩ := hy
      exact ⟨P + P', fun j => add_mem (h1 j) (h1' j), map_add _ _ _⟩
    | smul a x hx hold =>
      clear hold
      -- write the generators times the coordinates of `a`
      rw [smul_eq_mul]
      have hx' : x ∈ Ideal.span {g | ∃ j : Fin n, j.val < k ∧ g = f j} := hx
      clear hx
      revert a
      induction hx' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        intro a
        obtain ⟨P, hP⟩ := hsurj a
        refine ⟨fun j => X i * P j, fun j => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩), ?_⟩
        rw [Phi_mul, hP, aeval_X, mul_comm]
      | zero => intro a; exact ⟨0, fun j => zero_mem _, by rw [map_zero, mul_zero]⟩
      | add x y _ _ hx hy =>
        intro a
        obtain ⟨P, h1, h1e⟩ := hx a
        obtain ⟨P', h1', h1e'⟩ := hy a
        exact ⟨P + P', fun j => add_mem (h1 j) (h1' j), by rw [map_add, h1e, h1e', mul_add]⟩
      | smul c x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have back : ∀ (k : ℕ) (P : Fin (Module.finrank ℂ (Submodule.span ℂ s)) → Po ℂ n),
      (∀ j, P j ∈ FCKOSZ.Jc (fun i : Fin n => (X i : Po ℂ n)) k) → Phi f b P ∈ FCKOSZ.Jc f k := by
    intro k P hP
    rw [Phi_apply]
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    have h3 : FCKOSZ.Jc (fun i : Fin n => (X i : Po ℂ n)) k ≤ (FCKOSZ.Jc f k).comap (aeval f : Po ℂ n →ₐ[ℂ] Po ℂ n) := by
      conv_lhs => unfold FCKOSZ.Jc
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, aeval_X]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    exact h3 (hP j)
  intro i x hx
  obtain ⟨P, hP⟩ := hsurj x
  obtain ⟨P', h3, h4⟩ := key i.val _ hx
  have h5 : P' = fun j => X i * P j := by
    have := hinj (P' - fun j => X i * P j) (by rw [map_sub, h4, Phi_mul, hP, aeval_X, sub_self])
    exact sub_eq_zero.mp this
  rw [← hP]
  refine back _ _ fun j => ?_
  have h6 := h3 j
  rw [h5] at h6
  exact FCKOSZ.reg_X i (P j) h6

/-- the forms `F_i + p^(N+1)` are a regular sequence -/
theorem Fh_reg {N : ℕ} {F : Fin N → Po ℂ N} (hF : Sing F) (hN : 0 < N) : FCKOSZ.IsReg (Fh F) :=
  isReg_of_dim (by omega) (Fh_hom hF) (hat_dim hF hN).1 (hat_dim hF hN).2

end free
end HAIMINV

/-! Part 12. The trace on the quotient by the `N` forms, and the premise `HaimanInv`. -/

namespace HAIMINV
open Finset MvPolynomial C7Rec

section tr
variable {n D : ℕ}

theorem gen_stable {f : Fin n → Po ℂ n} (hf : ∀ i, (f i).IsHomogeneous D) (hp : ∀ (σ : Equiv.Perm (Fin n)) i, rename σ (f i) = f (σ i))
    (q : ℂ) (σ : Equiv.Perm (Fin n)) : ∀ g ∈ JF f, ph q σ g ∈ JF f := by
  intro g hg
  unfold JF at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [ph_apply, sca_hom q (hf i), map_smul, hp]
    exact smul_memI _ _ (Ideal.subset_span ⟨_, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, ph_apply, map_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem rn_graded (σ : Equiv.Perm (Fin n)) : FCKOSZ.Graded (rename σ : Po ℂ n →ₐ[ℂ] Po ℂ n) := fun _ _ h => h.rename_isHomogeneous

theorem rn_stable {f : Fin n → Po ℂ n} (hp : ∀ (σ : Equiv.Perm (Fin n)) i, rename σ (f i) = f (σ i)) (σ : Equiv.Perm (Fin n)) :
    Ideal.span (Set.range f) ≤ (Ideal.span (Set.range f)).comap (rename σ : Po ℂ n →ₐ[ℂ] Po ℂ n) := by
  conv_lhs => rw [Ideal.span]
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, hp]
  exact Ideal.subset_span ⟨_, rfl⟩

/-- the trace on the quotient from the traces on the graded parts -/
theorem trace_parts {f : Fin n → Po ℂ n} (hf : ∀ i, (f i).IsHomogeneous D) (hp : ∀ (σ : Equiv.Perm (Fin n)) i, rename σ (f i) = f (σ i))
    (hfin : FiniteDimensional ℂ (Po ℂ n ⧸ JF f)) (q : ℂ) (σ : Equiv.Perm (Fin n)) : ∃ B, ∀ B', B ≤ B' →
    LinearMap.trace ℂ _ (qm (JF f) (ph q σ) (gen_stable hf hp q σ)) = ∑ d ∈ range B', q ^ d * FCKOSZ.gtr (rn_graded σ) (Ideal.span (Set.range f)) (rn_stable hp σ) d := by
  classical
  let A : ℕ → Submodule ℂ (Po ℂ n ⧸ JF f) := FCKOSZ.piece (JF f)
  have hq2 : ∀ (r : ℂ) (d : ℕ) (g : Po ℂ n) (τ : Equiv.Perm (Fin n)), g.IsHomogeneous d →
      qm (JF f) (ph r τ) (gen_stable hf hp r τ) (Ideal.Quotient.mk _ g) = r ^ d • Ideal.Quotient.mk (JF f) (rename τ g) := by
    intro r d g τ hg
    rw [qm_mk, ph_apply, sca_hom r hg, map_smul, mk_smul]
  have hind : iSupIndep A := by
    have h1 := (Module.End.eigenspaces_iSupIndep (qm (JF f) (ph 2 1) (gen_stable hf hp 2 1))).comp
      (f := fun d : ℕ => (2 : ℂ) ^ d) (fun a b h => by
        have h' : (2 : ℂ) ^ a = 2 ^ b := h
        have : (2 : ℕ) ^ a = 2 ^ b := by exact_mod_cast h'
        exact Nat.pow_right_injective (le_refl 2) this)
    refine h1.mono fun d x hx => ?_
    obtain ⟨g, hg, rfl⟩ := FCKOSZ.mem_piece.mp hx
    change _ ∈ Module.End.eigenspace _ _
    rw [Module.End.mem_eigenspace_iff, hq2 2 d g 1 hg]
    congr 2
    exact congrArg (fun φ : Po ℂ n →ₐ[ℂ] Po ℂ n => φ g) (rename_id (R := ℂ) (σ := Fin n))
  have htop : iSup A = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← sum_homogeneousComponent g, map_sum]
    exact sum_mem fun d _ => Submodule.mem_iSup_of_mem d (FCKOSZ.mem_piece.mpr ⟨_, homogeneousComponent_isHomogeneous d g, rfl⟩)
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  have hF : {d | A d ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hmap : ∀ d, Set.MapsTo (qm (JF f) (ph q σ) (gen_stable hf hp q σ)) (A d) (A d) := by
    intro d x hx
    obtain ⟨g, hg, rfl⟩ := FCKOSZ.mem_piece.mp hx
    rw [hq2 q d g σ hg]
    exact Submodule.smul_mem _ _ (FCKOSZ.mem_piece.mpr ⟨_, rn_graded σ d g hg, rfl⟩)
  refine ⟨hF.toFinset.sup id + 1, fun B' hB => ?_⟩
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hF hmap]
  have e1 : ∀ d, LinearMap.trace ℂ (A d) (LinearMap.restrict _ (hmap d)) =
      q ^ d * FCKOSZ.gtr (rn_graded σ) (Ideal.span (Set.range f)) (rn_stable hp σ) d := by
    intro d
    have e2 : LinearMap.restrict _ (hmap d) = (q ^ d) • (show A d →ₗ[ℂ] A d from LinearMap.restrict (FCKOSZ.act (rename σ : Po ℂ n →ₐ[ℂ] Po ℂ n) (Ideal.span (Set.range f)) (rn_stable hp σ)).toLinearMap
        (FCKOSZ.act_piece (rn_graded σ) _ (rn_stable hp σ) d)) := by
      ext ⟨x, hx⟩
      obtain ⟨g, hg, rfl⟩ := FCKOSZ.mem_piece.mp hx
      exact hq2 q d g σ hg
    rw [e2, map_smul, smul_eq_mul]; rfl
  rw [sum_congr rfl fun d _ => e1 d]
  refine sum_subset (fun d hd => mem_range.mpr ?_) fun d _ hd => ?_
  · have := le_sup (f := id) hd
    simp only [id] at this; omega
  · rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hd
    have : Subsingleton (A d) := by rw [hd]; infer_instance
    rw [← e1, Subsingleton.elim (LinearMap.restrict _ (hmap d)) 0, map_zero]

theorem perm_pow_one (σ : Equiv.Perm (Fin n)) : ∃ m, 0 < m ∧ σ ^ m = 1 := ⟨orderOf σ, orderOf_pos σ, pow_orderOf_eq_one σ⟩

/-- the graded traces of a regular sequence of permuted forms depend only on the degree -/
theorem gtr_indep (hD : 1 ≤ D) {f g : Fin n → Po ℂ n} (hf : ∀ i, (f i).IsHomogeneous D) (hg : ∀ i, (g i).IsHomogeneous D)
    (hpf : ∀ (σ : Equiv.Perm (Fin n)) i, rename σ (f i) = f (σ i)) (hpg : ∀ (σ : Equiv.Perm (Fin n)) i, rename σ (g i) = g (σ i))
    (hrf : FCKOSZ.IsReg f) (hrg : FCKOSZ.IsReg g) (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    FCKOSZ.gtr (rn_graded σ) (Ideal.span (Set.range f)) (rn_stable hpf σ) d = FCKOSZ.gtr (rn_graded σ) (Ideal.span (Set.range g)) (rn_stable hpg σ) d := by
  classical
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j => if j = σ i then 1 else 0
  have hSv : ∀ v : Fin n → ℝ, S.mulVec v = fun i => v (σ i) := by
    intro v; funext i; simp [S, Matrix.mulVec, dotProduct]
  obtain ⟨m, hm, hσ⟩ := perm_pow_one σ
  have hS : S ^ m = 1 := by
    have h1 : ∀ k : ℕ, ∀ v : Fin n → ℝ, (S ^ k).mulVec v = fun i => v ((σ ^ k) i) := by
      intro k
      induction k with
      | zero => intro v; simp
      | succ k ih => intro v; rw [pow_succ, ← Matrix.mulVec_mulVec, hSv, ih]; funext i; rw [pow_succ', Equiv.Perm.mul_apply]
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [h1, hσ, Matrix.one_mulVec]; rfl
  obtain ⟨Q, μ, hQ, hQM, -⟩ := FCKOSZ.eigen_data S m hm hS
  have hc : ∀ (h : Fin n → Po ℂ n) i, FCKOSZ.comb (S.map (algebraMap ℝ ℂ)) h i = h (σ i) := by
    intro h i
    have hSe : ∀ j, (S.map (algebraMap ℝ ℂ)) i j = if j = σ i then (1 : ℂ) else 0 := fun j => by
      rw [Matrix.map_apply]
      change algebraMap ℝ ℂ (if j = σ i then 1 else 0) = _
      split_ifs <;> simp
    unfold FCKOSZ.comb
    rw [sum_eq_single (σ i)]
    · rw [hSe, if_pos rfl, C_1, one_mul]
    · intro j _ hj; rw [hSe, if_neg hj, C_0, zero_mul]
    · intro h'; exact absurd (mem_univ _) h'
  have h1 : IsUnit (1 : Matrix (Fin n) (Fin n) ℂ).det := by rw [Matrix.det_one]; exact isUnit_one
  have ef := FCKOSZ.molien hD (rename σ) (rn_graded σ) _ 1 Q μ (fun i => by rw [hc, rename_X]) hQ hQM h1 hf hrf
    (fun i => by rw [FCKOSZ.comb_one, hc, hpf]) (rn_stable hpf σ)
  have eg := FCKOSZ.molien hD (rename σ) (rn_graded σ) _ 1 Q μ (fun i => by rw [hc, rename_X]) hQ hQM h1 hg hrg
    (fun i => by rw [FCKOSZ.comb_one, hc, hpg]) (rn_stable hpg σ)
  have hne : ∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ h => ?_
    have := congrArg (PowerSeries.coeff 0) h
    simp at this
  have e := congrArg (PowerSeries.coeff d) (mul_left_cancel₀ hne (ef.trans eg.symm))
  rwa [FCKOSZ.gser, FCKOSZ.gser, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at e

/-- the powers of the coordinates -/
noncomputable def Xp (n D : ℕ) (i : Fin n) : Po ℂ n := X i ^ D

theorem Xp_hom (i : Fin n) : (Xp n D i).IsHomogeneous D := by simpa [Xp] using (isHomogeneous_X ℂ i).pow D
theorem Xp_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) : rename σ (Xp n D i) = Xp n D (σ i) := by simp [Xp]

theorem mem_Xp {g : Po ℂ n} : g ∈ JF (Xp n D) ↔ ∀ v ∈ g.support, ∃ i, D ≤ v i := by
  have h1 : JF (Xp n D) = Ideal.span ((fun s => monomial s (1 : ℂ)) '' Set.range fun i : Fin n => Finsupp.single i D) := by
    unfold JF Xp
    rw [← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext fun i => X_pow_eq_monomial)
  rw [h1, mem_ideal_span_monomial_image]
  constructor
  · intro h v hv
    obtain ⟨_, ⟨i, rfl⟩, h2⟩ := h v hv
    exact ⟨i, Finsupp.single_le_iff.mp h2⟩
  · intro h v hv
    obtain ⟨i, hi⟩ := h v hv
    exact ⟨_, ⟨i, rfl⟩, Finsupp.single_le_iff.mpr hi⟩

/-- a point of the box as an exponent -/
noncomputable def ex (r : Fin n → Fin D) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (r i : ℕ)

theorem ex_apply (r : Fin n → Fin D) (i : Fin n) : ex r i = r i := rfl

/-- the coefficients in the box -/
noncomputable def bx (n D : ℕ) : Po ℂ n →ₗ[ℂ] ((Fin n → Fin D) → ℂ) := LinearMap.pi fun r => lcoeff ℂ (ex r)

theorem bx_apply (g : Po ℂ n) (r : Fin n → Fin D) : bx n D g r = g.coeff (ex r) := rfl

theorem bx_zero (g : Po ℂ n) : bx n D g = 0 ↔ g ∈ JF (Xp n D) := by
  rw [mem_Xp]
  constructor
  · intro h v hv
    by_contra h1
    push Not at h1
    have h2 : ex (fun i => ⟨v i, h1 i⟩ : Fin n → Fin D) = v := Finsupp.ext fun i => rfl
    have h3 := congrFun h fun i => ⟨v i, h1 i⟩
    rw [bx_apply, h2] at h3
    exact mem_support_iff.mp hv h3
  · intro h
    funext r
    rw [bx_apply]
    by_contra h1
    obtain ⟨i, hi⟩ := h _ (mem_support_iff.mpr h1)
    have := (r i).isLt
    rw [ex_apply] at hi; omega

theorem bx_surj : Function.Surjective (bx n D) := by
  classical
  intro v
  refine ⟨∑ r, monomial (ex r) (v r), funext fun r => ?_⟩
  rw [bx_apply, coeff_sum, sum_eq_single r]
  · rw [coeff_monomial, if_pos rfl]
  · intro s _ hs
    rw [coeff_monomial, if_neg]
    intro h; apply hs; funext i; exact Fin.ext (DFunLike.congr_fun h i)
  · simp

theorem box_iso (n D : ℕ) : ∃ e : (Po ℂ n ⧸ JF (Xp n D)) ≃ₗ[ℂ] ((Fin n → Fin D) → ℂ), ∀ g, e (Ideal.Quotient.mk _ g) = bx n D g := by
  let T : (Po ℂ n ⧸ JF (Xp n D)) →ₗ[ℂ] ((Fin n → Fin D) → ℂ) :=
    (((JF (Xp n D)).restrictScalars ℂ).liftQ (bx n D) fun f hf => (bx_zero f).mpr hf) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℂ (JF (Xp n D))).symm.toLinearMap
  have hT : ∀ f, T (Ideal.Quotient.mk _ f) = bx n D f := fun f => rfl
  refine ⟨LinearEquiv.ofBijective T ⟨?_, fun v => ?_⟩, hT⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hT, bx_zero] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · obtain ⟨f, rfl⟩ := bx_surj v; exact ⟨_, hT f⟩

theorem coeff_ph (q : ℂ) (σ : Equiv.Perm (Fin n)) (g : Po ℂ n) (r : Fin n → Fin D) :
    (ph q σ g).coeff (ex r) = q ^ (∑ i, (r i : ℕ)) * g.coeff (ex fun i => r (σ i)) := by
  have h1 : ex r = Finsupp.mapDomain σ (ex fun i => r (σ i)) := by
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [Finsupp.mapDomain_apply_of_injective σ.injective]; rfl
  rw [ph_apply, h1, coeff_rename_mapDomain _ σ.injective]
  induction g using MvPolynomial.induction_on' with
  | monomial v a =>
    have h2 : sca q (monomial v a) = q ^ (∑ i, v i) • monomial v a :=
      sca_hom q (isHomogeneous_monomial a (Finsupp.degree_eq_sum v))
    rw [h2, coeff_smul, smul_eq_mul, coeff_monomial]
    split_ifs with h3
    · rw [h3]; congr 2
      rw [← Equiv.sum_comp σ fun i => (r i : ℕ)]; rfl
    · rw [mul_zero, mul_zero]
  | add p p' h h' =>
    have ha : ∀ v (p p' : Po ℂ n), (p + p').coeff v = p.coeff v + p'.coeff v := fun v p p' => map_add (lcoeff ℂ v) p p'
    rw [map_add, ha, ha, h, h', mul_add]

/-- **the trace for the powers of the coordinates**: a count of the fixed points of the box -/
theorem trace_box (q : ℂ) (σ : Equiv.Perm (Fin n)) :
    LinearMap.trace ℂ _ (qm (JF (Xp n D)) (ph q σ) (gen_stable Xp_hom Xp_perm q σ)) =
      ∑ r ∈ univ.filter (fun r : Fin n → Fin D => ∀ i, r (σ i) = r i), q ^ (∑ i, (r i : ℕ)) := by
  classical
  obtain ⟨e, he⟩ := box_iso n D
  rw [← LinearMap.trace_conj' _ e, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n → Fin D)), Matrix.trace, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  obtain ⟨x, hx⟩ := e.surjective (Pi.single r 1)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← hx, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, qm_mk, he, bx_apply, coeff_ph, ← bx_apply, ← he, hx, Pi.single_apply]
  by_cases h : ∀ i, r (σ i) = r i
  · rw [if_pos h, if_pos (funext h), mul_one]
  · rw [if_neg h, if_neg fun h' => h (congrFun h'), mul_zero]

open scoped Classical in
/-- the count over the cycles -/
theorem box_cycles (q : ℂ) (σ : Equiv.Perm (Fin n)) :
    ∑ r ∈ univ.filter (fun r : Fin n → Fin D => ∀ i, r (σ i) = r i), q ^ (∑ i, (r i : ℕ)) = ∏ C ∈ P4TR.cycs σ, ∑ j ∈ range D, (q ^ C.card) ^ j := by
  have hcy : ∀ i, P4TR.cyO σ (σ i) = P4TR.cyO σ i := fun i =>
    (DC13.cycs_eq σ (DC13.cyO_mem σ i)).mp (P4TR.mem_cyO.mpr ⟨1, by simp⟩)
  have h1 : ∏ C ∈ P4TR.cycs σ, ∑ j ∈ range D, (q ^ C.card) ^ j = ∏ C : P4TR.cycs σ, ∑ j : Fin D, (q ^ C.1.card) ^ (j : ℕ) := by
    rw [← prod_coe_sort]
    exact prod_congr rfl fun C _ => (Fin.sum_univ_eq_sum_range (fun j => (q ^ C.1.card) ^ j) D).symm
  rw [h1, prod_univ_sum, Fintype.piFinset_univ]
  let up : (P4TR.cycs σ → Fin D) → (Fin n → Fin D) := fun v i => v ⟨P4TR.cyO σ i, DC13.cyO_mem σ i⟩
  have hup : ∀ v i, up v (σ i) = up v i := fun v i => congrArg v (Subtype.ext (hcy i))
  have hex : ∀ C : P4TR.cycs σ, ∃ x, P4TR.cyO σ x = C.1 := fun C => (DC13.mem_cycs σ).mp C.2
  symm
  refine sum_bij (fun v _ => up v) (fun v _ => mem_filter.mpr ⟨mem_univ _, hup v⟩) (fun v _ w _ h => ?_) (fun r hr => ?_) fun v _ => ?_
  · funext C
    obtain ⟨x, hx⟩ := hex C
    have := congrFun h x
    simp only [up] at this
    have e : (⟨P4TR.cyO σ x, DC13.cyO_mem σ x⟩ : P4TR.cycs σ) = C := Subtype.ext hx
    rwa [e] at this
  · have hr' := (mem_filter.mp hr).2
    refine ⟨fun C => r (hex C).choose, mem_univ _, funext fun i => ?_⟩
    simp only [up]
    have h2 : (hex ⟨P4TR.cyO σ i, DC13.cyO_mem σ i⟩).choose ∈ P4TR.cyO σ i :=
      (DC13.cycs_eq σ (DC13.cyO_mem σ i)).mpr (hex ⟨P4TR.cyO σ i, DC13.cyO_mem σ i⟩).choose_spec
    have h3 : σ.SameCycle i (hex ⟨P4TR.cyO σ i, DC13.cyO_mem σ i⟩).choose := P4TR.mem_cyO.mp h2
    have h4 : ∀ (k : ℕ) x, r ((σ ^ k) x) = r x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hr', ih]
    obtain ⟨k, hk⟩ := h3.exists_nat_pow_eq
    rw [← hk]; exact h4 k i
  · rw [prod_congr rfl fun C _ => (pow_mul q C.1.card (v C : ℕ)).symm, prod_pow_eq_pow_sum]
    congr 1
    have h5 := DC13.sum_cycs σ fun C => if h : C ∈ P4TR.cycs σ then (v ⟨C, h⟩ : ℕ) else 0
    rw [← sum_coe_sort (P4TR.cycs σ)] at h5
    have h6 : ∑ C : P4TR.cycs σ, C.1.card * (v C : ℕ) = ∑ C : P4TR.cycs σ, C.1.card * (if h : C.1 ∈ P4TR.cycs σ then (v ⟨C.1, h⟩ : ℕ) else 0) :=
      sum_congr rfl fun C _ => by rw [dif_pos C.2]
    rw [h6, ← h5]
    exact sum_congr rfl fun i _ => by rw [dif_pos (DC13.cyO_mem σ i)]

end tr

section final
variable {N : ℕ}

open scoped Classical in
/-- **the graded trace of the quotient by the `N` forms** -/
theorem trace_Fh (hN : 0 < N) {F : Fin N → Po ℂ N} (hF : Sing F) (q : ℂ) (σ : Equiv.Perm (Fin N)) :
    (∑ k ∈ range (N + 1), q ^ k) * LinearMap.trace ℂ _ (GG hF q σ) = ∏ C ∈ P4TR.cycs σ, ∑ j ∈ range (N + 1), (q ^ C.card) ^ j := by
  rw [← trace_hat hF hN, ← box_cycles, ← trace_box]
  have hfX : FiniteDimensional ℂ (Po ℂ N ⧸ JF (Xp N (N + 1))) := by
    obtain ⟨e, -⟩ := box_iso N (N + 1)
    exact Module.Finite.equiv e.symm
  obtain ⟨B, hB⟩ := trace_parts (Fh_hom hF) (Fh_perm hF) (hat_dim hF hN).1 q σ
  obtain ⟨B', hB'⟩ := trace_parts (Xp_hom (n := N) (D := N + 1)) Xp_perm hfX q σ
  refine (hB (max B B') (le_max_left _ _)).trans (Eq.trans ?_ (hB' (max B B') (le_max_right _ _)).symm)
  exact sum_congr rfl fun d _ => congrArg (q ^ d * ·) (gtr_indep (by omega) (Fh_hom hF) Xp_hom (Fh_perm hF) Xp_perm (Fh_reg hF hN) (FCKOSZ.reg_pow (N + 1)) σ d)

/-- **the premise of Corollary 9.44, proved for every `N`** -/
theorem haimanInv_pos (hN : 0 < N) : DC13.HaimanInv N := by
  intro σ q hq
  have := Q_finite (FF_sing hN)
  have h1 := Dl_trace (FF_sing hN) hN hq σ
  have h2 := trace_Fh hN (FF_sing hN) q σ
  rw [← h2]
  linear_combination (∑ j ∈ range (N + 1), q ^ j) * h1

end final
end HAIMINV

/-! Part 13. The value of the character at `t = 1/q` for every `N`, and Corollary 9.44 with no premise. -/

namespace HAIMINV
open Finset P4TR DC13
open scoped Classical

theorem Dl_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (σ : Equiv.Perm (Fin 0)) : Dl M σ = 1 := by
  have h1 : dact M σ = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [dact_mk, LinearMap.id_apply, MvPolynomial.eq_C_of_isEmpty f]
    congr 1
    exact (pact M σ).commutes _
  have h2 : (HAIM313.PF 0).card = 1 := by
    have : HAIM313.PF 0 = univ := filter_eq_self.mpr fun f _ u hu => by rw [Nat.le_zero.mp hu]; exact Nat.zero_le _
    rw [this]; rfl
  have h3 := HAIM313.finrank_eq 0
  unfold Dl
  have := HM410.DC_finite 0
  rw [h1, LinearMap.trace_id, h3, h2, Nat.cast_one]

theorem haimanInv (N : ℕ) : HaimanInv N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro σ q _
    have h1 : cycs σ = ∅ := eq_empty_of_forall_notMem fun C hC => by
      obtain ⟨x, _⟩ := (mem_cycs σ).mp hC; exact x.elim0
    rw [Dl_zero, h1, Subsingleton.elim σ 1]; simp
  · exact haimanInv_pos hN

/-- formula (GH) of the print -/
theorem formulaGH (N : ℕ) (w : Equiv.Perm (Fin N)) (q : ℂ) (hq : q ≠ 0) (h1 : ∀ j : ℕ, 0 < j → q ^ j ≠ 1) :
    MvPolynomial.eval ![q, q⁻¹] (JV134.BiCh w) = ((Equiv.Perm.sign w : ℤ) : ℂ) * (q ^ N.choose 2)⁻¹ * ((1 - q) / (1 - q ^ (N + 1))) *
      ∏ C ∈ cycs w, (1 - q ^ (C.card * (N + 1))) / (1 - q ^ C.card) := by
  have hg : ∀ x : ℂ, x ≠ 1 → ∑ j ∈ range (N + 1), x ^ j = (1 - x ^ (N + 1)) / (1 - x) := fun x hx => by
    rw [geom_sum_eq hx, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hs : ∀ j : ℕ, 0 < j → 1 - q ^ j ≠ 0 := fun j hj h => h1 j hj (sub_eq_zero.mp h).symm
  have h := haimanInv N w q hq
  have hq1 : q ≠ 1 := by have := h1 1 one_pos; rwa [pow_one] at this
  have e : ∏ C ∈ cycs w, (1 - q ^ (C.card * (N + 1))) / (1 - q ^ C.card) = ∏ C ∈ cycs w, ∑ j ∈ range (N + 1), (q ^ C.card) ^ j :=
    prod_congr rfl fun C hC => by rw [hg _ (h1 _ (cycs_pos w hC)), pow_mul]
  rw [JV134.BiCh_eval, e, Nat.choose_two_right]
  rw [hg q hq1] at h
  have a1 : 1 - q ≠ 0 := by have := hs 1 one_pos; rwa [pow_one] at this
  have a2 := hs (N + 1) (Nat.succ_pos N)
  have a3 : q ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ hq
  have a4 : (1 - q ^ (N + 1)) / (1 - q) ≠ 0 := div_ne_zero a2 a1
  have e2 : (1 - q) / (1 - q ^ (N + 1)) = ((1 - q ^ (N + 1)) / (1 - q))⁻¹ := (inv_div _ _).symm
  rw [e2]
  generalize (1 - q ^ (N + 1)) / (1 - q) = A at *
  generalize ∏ C ∈ cycs w, ∑ j ∈ range (N + 1), (q ^ C.card) ^ j = P at *
  generalize Dl !![q, 0; 0, q⁻¹] w = X at *
  field_simp
  linear_combination h

/-- the action of the subsection: `R(x_i) = ζ x_i`, `R(y_i) = ζ⁻¹ y_i`, `S(x_i) = y_i`, `S(y_i) = x_i` -/
theorem ring_action (N : ℕ) : JV134.rho1 N (.r 1) = !![Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 2)), 0; 0, (Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 2)))⁻¹] ∧
    JV134.rho1 N (.sr 0) = !![0, 1; 1, 0] := by
  constructor
  · change Rm N 1 ^ (1 : ZMod (N + 2)).val = _
    rw [ZMod.val_one'' (by omega), pow_one, Rm, pow_one]; rfl
  · change Sm * Rm N 1 ^ (0 : ZMod (N + 2)).val = _
    rw [ZMod.val_zero, pow_zero, mul_one]; rfl

end HAIMINV

namespace HAIMINV
open Finset F16 F18 P4TR DC13
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Corollary 9.44 of the earlier paper on twisted integral duality, with no premise** -/
theorem cor944 {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (F : DihedralGroup (n + 1 + 2)) (w : Equiv.Perm (Fin (n + 1))) (l1 l2 : ℂ)
    (hl : (JV134.rho1 (n + 1) F).charpoly = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2)) :
    (∃ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (F, w)) φ) ∧
    ∀ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (F, w)) φ →
      ((JV134.Sig cs χ F * LinearMap.trace ℚ _ (φ n) : ℚ) : ℂ) = LinearMap.trace ℂ (DC (n + 1)) (dact (JV134.rho1 (n + 1) F) w) ∧
      LinearMap.trace ℂ (DC (n + 1)) (dact (JV134.rho1 (n + 1) F) w) = MvPolynomial.eval ![l1, l2] (JV134.BiCh w) := by
  have a := HAIM313.cor944_of_inv hn cs hcs χ (haimanInv (n + 1)) F w l1 l2 ((JV134.charpoly_eq (n + 1) F).trans hl)
  refine ⟨a.1, fun φ hφ => ?_⟩
  obtain ⟨h1, h2⟩ := a.2 φ hφ
  rw [mul_comm]
  exact ⟨h1, h1.symm.trans h2⟩

theorem unitProof_HAIMINV :
    (∀ (n : ℕ) (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))),
      (∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) →
      ∀ (χ : Bicolouring cs) (F : DihedralGroup (n + 1 + 2)) (w : Equiv.Perm (Fin (n + 1))) (l1 l2 : ℂ),
        (JV134.rho1 (n + 1) F).charpoly = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) →
        (∃ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (F, w)) φ) ∧
        ∀ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (F, w)) φ →
          ((JV134.Sig cs χ F * LinearMap.trace ℚ _ (φ n) : ℚ) : ℂ) = LinearMap.trace ℂ (DC (n + 1)) (dact (JV134.rho1 (n + 1) F) w) ∧
          LinearMap.trace ℂ (DC (n + 1)) (dact (JV134.rho1 (n + 1) F) w) = MvPolynomial.eval ![l1, l2] (JV134.BiCh w)) ∧
    (∀ (N : ℕ) (w : Equiv.Perm (Fin N)) (q : ℂ), q ≠ 0 → (∀ j : ℕ, 0 < j → q ^ j ≠ 1) →
      MvPolynomial.eval ![q, q⁻¹] (JV134.BiCh w) = ((Equiv.Perm.sign w : ℤ) : ℂ) * (q ^ N.choose 2)⁻¹ * ((1 - q) / (1 - q ^ (N + 1))) *
        ∏ C ∈ cycs w, (1 - q ^ (C.card * (N + 1))) / (1 - q ^ C.card)) ∧
    (∀ (N : ℕ) (w : Equiv.Perm (Fin N)) (q : ℂ), q ≠ 0 →
      q ^ (N * (N - 1) / 2) * (∑ j ∈ range (N + 1), q ^ j) * MvPolynomial.eval ![q, q⁻¹] (JV134.BiCh w) =
        ((Equiv.Perm.sign w : ℤ) : ℂ) * ∏ C ∈ cycs w, ∑ j ∈ range (N + 1), (q ^ C.card) ^ j) ∧
    (∀ N : ℕ, HaimanInv N) ∧
    (∀ N : ℕ, JV134.rho1 N (.r 1) = !![Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 2)), 0;
        0, (Complex.exp (2 * Real.pi * Complex.I / ((N : ℂ) + 2)))⁻¹] ∧ JV134.rho1 N (.sr 0) = !![0, 1; 1, 0]) ∧
    (∀ (n : ℕ) (hn : 0 < n), ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))),
      (∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) ∧ ∀ c : Bool, ∃ χ : Bicolouring cs, χ.colour ⟨0, hn⟩ = c) ∧
    (∀ (n : ℕ) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))) (χ : Bicolouring cs),
      JV134.Sig cs χ (.sr 0) = (-1) ^ (univ.filter fun i => χ.colour i = true).card ∧
      JV134.Sig cs χ (.sr 1) = (-1) ^ (univ.filter fun i => χ.colour i = false).card) :=
  ⟨fun _ hn cs hcs χ F w l1 l2 hl => cor944 hn cs hcs χ F w l1 l2 hl, formulaGH,
    fun N w q hq => by rw [JV134.BiCh_eval]; exact haimanInv N w q hq, haimanInv, ring_action, fun _ hn => HAIM313.system_exists hn,
    fun _ cs χ => ⟨JV134.Sig_S cs χ, JV134.Sig_SR cs χ⟩⟩

end HAIMINV
