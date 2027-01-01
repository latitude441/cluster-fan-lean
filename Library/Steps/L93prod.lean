/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L93prod.Part1
public import Mathlib
public import Library.Steps.F53r
public import Library.Steps.L93marks2
public import Library.Steps.W2
public import Library.Base025.TVGraph
public import Library.Steps.P1t63
public import Library.Steps.P1k57

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped BigOperators
namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Λ" => P2FCS.YU cs

/-- The second coefficient is the number of walls. -/
theorem walls_coeff {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) {d : ℕ}
    (hd : Module.finrank ℝ X = d + 1) (u : Polynomial ℤ) (h : ∀ t : ℤ, P2T1.chiX cs μ X t = u.eval t) :
    u.coeff d = -((HXP53AAux.wallsOf cs X).card : ℤ) := by
  have hfin : {Y : 𝒮 | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite := (HXP1FLMAux.flats_finite cs).subset (fun _ hY => hY.1)
  let p : Polynomial ℤ := ∑ Y ∈ hfin.toFinset, Polynomial.C (μ X Y) * Polynomial.X ^ Module.finrank ℝ Y
  have hpu : p = u := by
    apply Polynomial.funext
    intro t
    have hsum : P2T1.chiX cs μ X t = ∑ Y ∈ hfin.toFinset, μ X Y * t ^ Module.finrank ℝ Y := by
      apply finsum_cond_eq_sum_of_cond_iff
      intro Y _
      exact hfin.mem_toFinset.symm
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hsum, h]
  rw [← hpu]
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have : HXP53AAux.wallsOf cs X = hfin.toFinset.filter (fun Y : 𝒮 => d = Module.finrank ℝ Y) := by
    ext Y
    rw [HXP53AAux.mem_wallsOf, Finset.mem_filter, hfin.mem_toFinset]
    constructor
    · rintro ⟨h3, h4, h5⟩; exact ⟨⟨h3, h4⟩, by omega⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩; exact ⟨h3, h4, by omega⟩
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_neg_distrib]
  conv_rhs => rw [this]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun Y hY => ?_)
  split_ifs with h3
  · rw [mu_wall hμ hX (by rw [this]; exact Finset.mem_filter.mpr ⟨hY, h3⟩)]; simp
  · simp

/-- **The last quadratic factor.** -/
theorem quad_of_zeros {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (T : Finset ℕ) (hT : Module.finrank ℝ X = T.card + 2) (h0 : ∀ t ∈ T, P2T1.chiX cs μ X t = 0) :
    ∃ p c : ℤ, (∀ t : ℤ, P2T1.chiX cs μ X t = (∏ x ∈ T, (t - (x : ℤ))) * (t ^ 2 - p * t + c)) ∧
      ((HXP53AAux.wallsOf cs X).card : ℤ) = p + ∑ x ∈ T, (x : ℤ) := by
  have hne : X ≠ ⊥ := by rintro rfl; simp at hT
  obtain ⟨q, hq, hdeg, he⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hne
  let p : Polynomial ℤ := (Polynomial.X - Polynomial.C 1) * q
  have hp : p.Monic := (Polynomial.monic_X_sub_C 1).mul hq
  have hpd : p.natDegree = Module.finrank ℝ X := by
    rw [(Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_mul hq, Polynomial.natDegree_X_sub_C, hdeg]; omega
  have hpe : ∀ t : ℤ, P2T1.chiX cs μ X t = p.eval t := fun t => by rw [he]; simp [p]
  let u : Polynomial ℤ := ∏ t ∈ T, (Polynomial.X - Polynomial.C (t : ℤ))
  have hu : u.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)
  have hud : u.natDegree = T.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)]
    exact (Finset.sum_congr rfl (fun t _ => Polynomial.natDegree_X_sub_C _)).trans (by simp)
  have hdvd : u ∣ p := by
    have h1 : (T.val.map (fun t : ℕ => (t : ℤ))) ≤ p.roots := by
      rw [Multiset.le_iff_subset (Multiset.Nodup.map (fun a b h => by exact_mod_cast h) T.nodup)]
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hz
      rw [Polynomial.mem_roots hp.ne_zero]
      exact (hpe t).symm.trans (h0 t ht)
    have h2 := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp.ne_zero _).mpr h1
    rw [Multiset.map_map] at h2
    exact h2
  obtain ⟨r, hr⟩ := hdvd
  have hrm : r.Monic := hu.of_mul_monic_left (hr ▸ hp)
  have hrd : r.natDegree = 2 := by
    have := hu.natDegree_mul hrm
    rw [← hr, hpd, hud] at this; omega
  have hre : ∀ t : ℤ, r.eval t = t ^ 2 - (-(r.coeff 1)) * t + r.coeff 0 := by
    intro t
    rw [Polynomial.eval_eq_sum_range, hrd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have : r.coeff 2 = 1 := by rw [← hrd]; exact hrm
    rw [this]; ring
  refine ⟨-(r.coeff 1), r.coeff 0, fun t => ?_, ?_⟩
  · rw [hpe, hr, Polynomial.eval_mul, hre]
    congr 1
    simp only [u, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  · have h1 := walls_coeff hμ hX (d := T.card + 1) (by omega) p hpe
    have h2 := hu.nextCoeff_mul hrm
    have h3 : u.nextCoeff = -∑ x ∈ T, (x : ℤ) := Polynomial.prod_X_sub_C_nextCoeff (s := T) (fun x : ℕ => (x : ℤ))
    rw [← hr, h3, Polynomial.nextCoeff_of_natDegree_pos (by omega), Polynomial.nextCoeff_of_natDegree_pos (by omega), hpd, hrd, hT] at h2
    have e : T.card + 2 - 1 = T.card + 1 := by omega
    rw [e, h1] at h2
    norm_num at h2 ⊢
    linarith

/-- The arithmetic for `s = 1`. -/
theorem arith_one (p c k r : ℤ) (hk : 3 ≤ k) (hk' : k ≤ 7) (hr : 0 ≤ r) (h1 : 16 * (1 + p + c) = k * (40 * (121 - 11 * p + c)))
    (h2 : 72 * (169 - 13 * p + c) = r * (40 * (121 - 11 * p + c))) (h3 : 0 < 121 - 11 * p + c) (h4 : 0 ≤ 289 - 17 * p + c) :
    64 - 8 * p + c = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = 121 - 11 * p + c := ⟨_, rfl⟩
  rw [← hu] at h1 h2 h3
  have hc : c = u - 121 + 11 * p := by linarith
  subst hc
  have h5 : u * (20 * r + 15 * k - 42) = 1008 := by linarith
  have hdvd : u ∣ 1008 := Dvd.intro _ h5
  have hu1 : u ≤ 336 := by
    have : 3 ≤ 20 * r + 15 * k - 42 := by omega
    nlinarith
  have hk5 : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have hun : u.toNat ∈ Nat.divisors 1008 := by
    rw [Nat.mem_divisors]
    refine ⟨?_, by norm_num⟩
    have : ((u.toNat : ℕ) : ℤ) ∣ ((1008 : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg h3.le]; exact_mod_cast hdvd
    exact_mod_cast this
  have hlist : Nat.divisors 1008 = {1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 18, 21, 24, 28, 36, 42, 48, 56, 63, 72, 84, 112, 126, 144, 168, 252, 336, 504, 1008} := by decide +kernel
  rw [hlist] at hun
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h3.le
  subst hn
  rw [show ((n : ℤ)).toNat = n from Int.toNat_natCast n] at hun
  simp only [Finset.mem_insert, Finset.mem_singleton] at hun
  rcases hun with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> push_cast at * <;> omega

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

/-- From the values at `m` and `-1`: the count of standard flats is the ratio. -/
theorem ratio {t : ℕ} [NeZero t] (ht : (t : ℤ) = 7 + 4 * A.b) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X + A.s = 4 + A.b) (hne : P2T1.chiX cs μ X t ≠ 0) :
    0 < P2T1.chiX cs μ X t ∧ (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-1) = (Cls cs X).card * P2T1.chiX cs μ X t ∧
    ∃ N : Finset B, A.Shape (fun k => k ∈ hat N) ∧ (Cls cs X).card = (Cls cs (Λ N)).card ∧ ∀ x : ℤ, P2T1.chiX cs μ (Λ N) x = P2T1.chiX cs μ X x := by
  have hb := A.hb
  have hco : ∀ i, Nat.Coprime t (mk i) := by
    have ht2 : t = 7 ∧ A.b = 0 ∨ t = 11 := by omega
    intro i
    apply Nat.isCoprime_iff_coprime.mp
    have hsb := A.hsb
    rcases ht2 with ⟨rfl, hb0⟩ | rfl
    · exact A.coprime (by norm_num) (by norm_num) (by norm_num) (some i)
    · exact A.coprime (by norm_num) (by norm_num) (by norm_num) (some i)
  have e1 := chi_eq_card m t hm hmp hmax hco hμ hX
  have hne' : ∃ y : B → ZMod t, mf cs s Φ t y = X := by
    rw [e1] at hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hne : (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).card ≠ 0))
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have k1 := count_m m I h h2 hm hmp hmax A ht hd hne'
  have k2 := at_neg hμ hX
  have hk : 0 < Nat.card {w : W // ∀ x ∈ X, σ w x = x} := by
    haveI : Nonempty {w : W // ∀ x ∈ X, σ w x = x} := ⟨⟨1, fun x _ => F16.Glue.geometricRepresentation_one_apply cs x⟩⟩
    exact Nat.card_pos
  refine ⟨lt_of_le_of_ne (by rw [e1]; positivity) hne.symm, ?_, ?_⟩
  · rw [← k1] at k2
    push_cast at k2
    rw [← e1, ← mul_assoc] at k2
    exact mul_right_cancel₀ (by exact_mod_cast hk.ne') k2
  · obtain ⟨y, hy⟩ := hne'
    obtain ⟨w, Y, _, _, _, hlt, h5, _, h7⟩ := point_form m I h h2 hm hmp hmax A ht hd hy
    refine ⟨supp Y, ?_, ?_, fun x => ?_⟩
    · have he : (fun k => aff mk t Y k = 0) = fun k => k ∈ hat (supp Y) := by
        funext k
        rcases k with _ | i
        · apply propext
          constructor
          · intro h0; change (t : ℤ) - _ = 0 at h0; omega
          · intro h0; exact absurd h0 (none_hat _)
        · apply propext
          rw [mem_hat]
          change Y i = 0 ↔ _
          constructor
          · intro h0; exact ⟨i, by simp [supp, h0], rfl⟩
          · rintro ⟨j, hj, he⟩
            rw [Option.some_inj] at he; subst he
            simpa [supp] using hj
      rw [← he]; exact h5
    · congr 1
      ext U
      simp only [Cls, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu⟩; exact ⟨w⁻¹ * u, by rw [← map_map, hu, ← h7, map_map, inv_mul_cancel, map_one]⟩
      · rintro ⟨u, hu⟩; exact ⟨w * u, by rw [← map_map, hu, h7]⟩
    · rw [← h7, chi_map hμ (std_flat _)]

/-- **The short dimension for `s = 1`.** -/
theorem pf_one (hs : A.s = 1) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 4) (h1 : P2T1.chiX cs μ X 1 = 0) (h7 : P2T1.chiX cs μ X 7 = 0) : PF cs μ X := by
  have hb : A.b = 1 := by have := A.hsb; have := A.hb; omega
  by_cases hne : P2T1.chiX cs μ X 11 = 0
  · refine factor_of_zeros hμ hX {1, 7, 11} (by rw [hd]; decide) (fun t ht => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h1
    · exact h7
    · exact hne
  · obtain ⟨p, c, hq, _⟩ := quad_of_zeros hμ hX {1, 7} (by rw [hd]; decide) (fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact h1
      · exact h7)
    have hq' : ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * (t - 7) * (t ^ 2 - p * t + c) := by
      intro t; rw [hq, Finset.prod_pair (by norm_num)]; norm_num
    obtain ⟨k1, k2, N, k3, k4, _⟩ := ratio m I h h2 hm hmp hmax A (t := 11) (by rw [hb]; norm_num) hμ hX (by omega) (by exact_mod_cast hne)
    have hN : ∀ i, i ∈ hat N ↔ 4 ≤ (ext m I h h2 hm hmp hmax).mu i := by
      rcases k3 with ⟨_, k5⟩ | ⟨k5, _⟩
      · exact k5
      · omega
    obtain ⟨k6, k7⟩ := cnt_one m I h h2 hm hmp hmax A hs hN
    rw [← k4] at k6 k7
    obtain ⟨r, k8⟩ := div_13 m I h h2 hm hmp hmax A hs hμ hX hd hne
    have c17 : ∀ i, Nat.Coprime 17 (mk i) := fun i => Nat.isCoprime_iff_coprime.mp (A.coprime (t := 17) (by norm_num) (by norm_num) (by norm_num) (some i))
    have k9 : 0 ≤ P2T1.chiX cs μ X 17 := by
      have := chi_eq_card m 17 hm hmp hmax c17 hμ hX
      push_cast at this; rw [this]; positivity
    rw [hd] at k2
    push_cast at k1 k2
    rw [hq'] at k1 k9
    rw [hq', hq'] at k2 k8
    have hz : 64 - 8 * p + c = 0 := arith_one p c (Cls cs X).card r (by exact_mod_cast k6) (by exact_mod_cast k7) (by positivity)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine factor_of_zeros hμ hX {1, 7, 8} (by rw [hd]; decide) (fun t ht => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h1
    · exact h7
    · rw [hq']; push_cast; linarith

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

omit [DecidableEq B] in
theorem val_cor_sum (Y : B → B → ℤ) (β γ : B → ℤ) : val (∑ i, β i • Y i) γ = ∑ i, β i * val (Y i) γ := by
  simp only [val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)
include m

theorem pr_expand (h : SL M s Φ) {β : B → ℤ} (hβ : β ∈ Φ.R) (γ : B → ℤ) :
    val (Φ.cor β) γ = ∑ i, β i * val (Φ.cor (Pi.single i 1)) γ := by
  rw [cor_expand m h hβ]; exact val_cor_sum (fun i => Φ.cor (Pi.single i 1)) β γ

theorem pr_le (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (hne : β ≠ γ) : val (Φ.cor β) γ ≤ 1 := by
  have h1 := pr_ge m h hβ (neg_mem Φ hγ) (by rw [← sub_eq_add_neg, sub_ne_zero]; exact hne)
  rw [val_neg] at h1; omega

/-- One value of the energy of the coroots. -/
theorem en_const (I : Irr Φ) (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) : En Φ (Φ.cor β) = En Φ (Φ.cor γ) := by
  have step : ∀ β ∈ Φ.R, ∀ γ ∈ Φ.R, val (Φ.cor β) γ ≠ 0 → En Φ (Φ.cor β) = En Φ (Φ.cor γ) := by
    intro β hβ γ hγ hne
    have h1 := pair_sum Φ hβ (Φ.cor γ)
    have h2 := pair_sum Φ hγ (Φ.cor β)
    have h3 : ∑ δ ∈ Φ.R, val (Φ.cor γ) δ * val (Φ.cor β) δ = ∑ δ ∈ Φ.R, val (Φ.cor β) δ * val (Φ.cor γ) δ :=
      Finset.sum_congr rfl (fun δ _ => mul_comm _ _)
    rw [h3, h2, pr_symm m h hγ hβ] at h1
    exact (mul_left_cancel₀ hne h1).symm
  obtain ⟨r⟩ := I.ne
  have hsimple : ∀ i, En Φ (Φ.cor (Pi.single i 1)) = En Φ (Φ.cor (Pi.single r 1)) := by
    by_contra! hc
    obtain ⟨b, hb⟩ := hc
    obtain ⟨i, hi, j, hj, h1⟩ := I.conn (Finset.univ.filter (fun i => En Φ (Φ.cor (Pi.single i 1)) = En Φ (Φ.cor (Pi.single r 1))))
      ⟨r, by simp⟩ (fun he => hb (by have : b ∈ Finset.univ.filter (fun i => En Φ (Φ.cor (Pi.single i 1)) = En Φ (Φ.cor (Pi.single r 1))) := by
                                        rw [he]; exact Finset.mem_univ b
                                     exact (Finset.mem_filter.mp this).2))
    apply hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [← (Finset.mem_filter.mp hj).2]
    exact step _ (Φ.simple_mem i) _ (Φ.simple_mem j) (by rw [val_single]; omega)
  have hroot : ∀ β ∈ Φ.R, En Φ (Φ.cor β) = En Φ (Φ.cor (Pi.single r 1)) := by
    intro β hβ
    have h1 := Φ.cor_self β hβ
    rw [val_lin] at h1
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => β i * Φ.cor β i) (by rw [h1]; norm_num)
    rw [← hsimple i]
    exact step β hβ _ (Φ.simple_mem i) (by rw [val_single]; exact right_ne_zero_of_mul hi)
  rw [hroot β hβ, hroot γ hγ]

theorem sum_R_pos (f : (B → ℤ) → ℤ) (hf : ∀ γ, f (-γ) = f γ) : ∑ γ ∈ Φ.R, f γ = 2 * ∑ γ ∈ pos Φ, f γ := by
  rw [← Finset.sum_filter_add_sum_filter_not Φ.R (fun β => ∀ i, 0 ≤ β i), two_mul]
  congr 1
  refine Finset.sum_nbij' (fun γ => -γ) (fun γ => -γ) ?_ ?_ (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun γ _ => (hf γ).symm)
  · intro γ hγ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨neg_mem Φ h1, fun i => ?_⟩
    have := ((Φ.sign γ h1).resolve_left h2) i
    simp only [Pi.neg_apply]; linarith
  · intro γ hγ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨neg_mem Φ h1, fun h3 => pos_ne_neg Φ h1 h2 (fun i => ?_)⟩
    have := h3 i
    simp only [Pi.neg_apply] at this; linarith

variable {mk : B → ℕ}

/-- **The energy is four times the sum of all marks.** -/
theorem en_marks (I : Irr Φ) (h : SL M s Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    {β : B → ℤ} (hβ : β ∈ Φ.R) : En Φ (Φ.cor β) = 4 * (1 + ∑ i, (mk i : ℤ)) := by
  rw [en_const m I h hβ hm]
  set θ : B → ℤ := fun i => (mk i : ℤ) with hθ
  have hHt : ∀ i, Ht Φ (Φ.cor (Pi.single i 1)) = 2 := by
    intro i
    have h1 := Ht_sr Φ i (Φ.cor (Pi.single i 1))
    have h2 : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
    have h3 : sr Φ i (Φ.cor (Pi.single i 1)) = -Φ.cor (Pi.single i 1) := by
      rw [sr, h2, two_smul]; abel
    have h4 : Ht Φ (-Φ.cor (Pi.single i 1)) = - Ht Φ (Φ.cor (Pi.single i 1)) := by
      simp only [Ht, val, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [h3, h4, h2] at h1; omega
  have h1 : ∑ γ ∈ pos Φ, val (Φ.cor θ) γ = 2 * ∑ i, (mk i : ℤ) := by
    have : ∀ γ ∈ pos Φ, val (Φ.cor θ) γ = ∑ i, θ i * val (Φ.cor (Pi.single i 1)) γ := fun γ _ => pr_expand m h hm γ
    rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
    have := hHt i; unfold Ht at this
    rw [this, mul_comm]
  have hdom : ∀ i, 0 ≤ val (Φ.cor (Pi.single i 1)) θ := by
    intro i
    by_contra hc
    have h1 := hmax _ (Φ.refl_mem _ (Φ.simple_mem i) _ hm) i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    have : θ i = mk i := rfl
    omega
  have hθp : θ ∈ pos Φ := Finset.mem_filter.mpr ⟨hm, fun i => by simp [hθ]⟩
  have h2 : ∀ γ ∈ pos Φ, val (Φ.cor θ) γ ^ 2 = val (Φ.cor θ) γ + if γ = θ then 2 else 0 := by
    intro γ hγ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
    by_cases hc : γ = θ
    · rw [hc, Φ.cor_self _ hm, ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hc, add_zero]
      have k1 := pr_le m h hm g1 (Ne.symm hc)
      have k2 : 0 ≤ val (Φ.cor θ) γ := by
        rw [pr_symm m h hm g1, pr_expand m h g1]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (g2 i) (hdom i))
      have : val (Φ.cor θ) γ = 0 ∨ val (Φ.cor θ) γ = 1 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
  unfold En
  rw [sum_R_pos m (fun γ => val (Φ.cor θ) γ ^ 2) (fun γ => by rw [val_neg]; ring), Finset.sum_congr rfl h2, Finset.sum_add_distrib, h1,
    Finset.sum_ite_eq' , ite_eq_left hθp]
  ring

/-- **The number of roots.** -/
theorem card_R (I : Irr Φ) (h : SL M s Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) :
    (Φ.R.card : ℤ) = Fintype.card B * (1 + ∑ i, (mk i : ℤ)) := by
  have h1 : ∀ i : B, 2 * ∑ γ ∈ Φ.R, γ i * val (Φ.cor (Pi.single i 1)) γ = 4 * (1 + ∑ i, (mk i : ℤ)) := by
    intro i
    have h2 := pair_sum Φ (Φ.simple_mem i) (Pi.single i 1)
    rw [en_marks m I h hm hmp hmax (Φ.simple_mem i), val_single, Pi.single_eq_same, one_mul] at h2
    rw [← h2]; congr 1
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    congr 1
    simp [val, Pi.single_apply]
  have h2 : ∑ i : B, 2 * ∑ γ ∈ Φ.R, γ i * val (Φ.cor (Pi.single i 1)) γ = 4 * Φ.R.card := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ γ ∈ Φ.R, ∑ i, γ i * val (Φ.cor (Pi.single i 1)) γ = 2 := fun γ hγ => by rw [← pr_expand m h hγ, Φ.cor_self γ hγ]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem pr_two (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (h2 : val (Φ.cor β) γ = 2) : β = γ := by
  by_contra hne
  have := pr_le m h hβ hγ hne; omega

end

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {i j : B}

/-- The roots with a coordinate off the edge. -/
def Rout (Φ : Datum B) (i j : B) : Finset (B → ℤ) := Φ.R.filter (fun γ => ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0)

/-- A class of roots off the edge. -/
def Rc (Φ : Datum B) (i j : B) (x : ℤ × ℤ) : Finset (B → ℤ) :=
  (Rout Φ i j).filter (fun γ => (val (Φ.cor (Pi.single i 1)) γ, val (Φ.cor (Pi.single j 1)) γ) = x)

theorem mem_Rc {x y : ℤ} {γ : B → ℤ} : γ ∈ Rc Φ i j (x, y) ↔ (γ ∈ Φ.R ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) ∧
    val (Φ.cor (Pi.single i 1)) γ = x ∧ val (Φ.cor (Pi.single j 1)) γ = y := by
  simp only [Rc, Rout, Finset.mem_filter, Prod.mk.injEq]

include m in
theorem edge_root (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) : (Pi.single i 1 + Pi.single j 1 : B → ℤ) ∈ Φ.R := by
  have h1 := Φ.refl_mem _ (Φ.simple_mem i) _ (Φ.simple_mem j)
  rw [val_single, hC, neg_one_smul, sub_neg_eq_add, add_comm] at h1; exact h1

include m in
theorem cji (h : SL M s Φ) (hC : Φ.cor (Pi.single i 1) j = -1) : Φ.cor (Pi.single j 1) i = -1 := by
  have h1 := pr_symm m h (Φ.simple_mem i) (Φ.simple_mem j)
  rw [val_single, val_single, hC] at h1; exact h1.symm

include m in
/-- The possible classes. -/
theorem classes (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) {γ : B → ℤ} (hγ : γ ∈ Rout Φ i j) :
    (val (Φ.cor (Pi.single i 1)) γ, val (Φ.cor (Pi.single j 1)) γ) ∈
      ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)) := by
  obtain ⟨hR, k, hki, hkj, hk⟩ := Finset.mem_filter.mp hγ
  have ne : ∀ β : B → ℤ, β k = 0 → β ≠ γ ∧ β + γ ≠ 0 := by
    intro β h0
    refine ⟨fun he => hk (by rw [← he, h0]), fun he => hk (by have := congrFun he k; simpa [h0] using this)⟩
  have e1 := ne (Pi.single i 1) (by simp [hki])
  have e2 := ne (Pi.single j 1) (by simp [hkj])
  have e3 := ne (Pi.single i 1 + Pi.single j 1) (by simp [hki, hkj])
  have a1 := pr_le m h (Φ.simple_mem i) hR e1.1
  have a2 := pr_ge m h (Φ.simple_mem i) hR e1.2
  have b1 := pr_le m h (Φ.simple_mem j) hR e2.1
  have b2 := pr_ge m h (Φ.simple_mem j) hR e2.2
  have hed := edge_root m h hij hC
  have c1 := pr_le m h hed hR e3.1
  have c2 := pr_ge m h hed hR e3.2
  have hs : val (Φ.cor (Pi.single i 1 + Pi.single j 1)) γ = val (Φ.cor (Pi.single i 1)) γ + val (Φ.cor (Pi.single j 1)) γ := by
    rw [pr_symm m h hed hR, val_add, pr_symm m h (Φ.simple_mem i) hR, pr_symm m h (Φ.simple_mem j) hR]
  rw [hs] at c1 c2
  generalize val (Φ.cor (Pi.single i 1)) γ = x at *
  generalize val (Φ.cor (Pi.single j 1)) γ = y at *
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | (exfalso; omega) | decide

include m in
theorem Rc_neg (x y : ℤ) : (Rc Φ i j (x, y)).card = (Rc Φ i j (-x, -y)).card := by
  refine Finset.card_nbij' (fun γ => -γ) (fun γ => -γ) ?_ ?_ (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
  · intro γ hγ
    obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp hγ
    exact mem_Rc.mpr ⟨⟨neg_mem Φ h1, k, h2, h3, by simpa using h4⟩, by rw [val_neg, h5], by rw [val_neg, h6]⟩
  · intro γ hγ
    obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp hγ
    exact mem_Rc.mpr ⟨⟨neg_mem Φ h1, k, h2, h3, by simpa using h4⟩, by rw [val_neg, h5, neg_neg], by rw [val_neg, h6, neg_neg]⟩

include m in
theorem Rc_si (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) (x y : ℤ) :
    (Rc Φ i j (x, y)).card = (Rc Φ i j (-x, y + x)).card := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have key : ∀ x y γ, γ ∈ Rc Φ i j (x, y) → rf Φ (Pi.single i 1) γ ∈ Rc Φ i j (-x, y + x) := by
    intro x y γ hγ
    obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp hγ
    refine mem_Rc.mpr ⟨⟨Φ.refl_mem _ (Φ.simple_mem i) _ h1, k, h2, h3, ?_⟩, ?_, ?_⟩
    · simpa [rf, h2] using h4
    · rw [rf, val_sub, val_smul, val_single, h5, hii]; ring
    · rw [rf, val_sub, val_smul, val_single, h5, h6, hC']; ring
  refine Finset.card_nbij' (rf Φ (Pi.single i 1)) (rf Φ (Pi.single i 1)) (fun γ hγ => key x y γ hγ) (fun γ hγ => ?_)
    (fun γ _ => rf_rf Φ (Φ.simple_mem i) γ) (fun γ _ => rf_rf Φ (Φ.simple_mem i) γ)
  have := key _ _ γ hγ
  rwa [neg_neg, add_neg_cancel_right] at this

omit m in
theorem Rc_swap (x y : ℤ) : Rc Φ i j (x, y) = Rc Φ j i (y, x) := by
  ext γ; rw [mem_Rc, mem_Rc]
  constructor
  · rintro ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩; exact ⟨⟨h1, k, h3, h2, h4⟩, h6, h5⟩
  · rintro ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩; exact ⟨⟨h1, k, h3, h2, h4⟩, h6, h5⟩

include m in
/-- All six other classes have the same size. -/
theorem Rc_six (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) :
    (Rc Φ i j (0, 1)).card = (Rc Φ i j (1, 0)).card ∧ (Rc Φ i j (-1, 0)).card = (Rc Φ i j (1, 0)).card ∧
    (Rc Φ i j (0, -1)).card = (Rc Φ i j (1, 0)).card ∧ (Rc Φ i j (1, -1)).card = (Rc Φ i j (1, 0)).card ∧
    (Rc Φ i j (-1, 1)).card = (Rc Φ i j (1, 0)).card := by
  have a1 := Rc_si m h hij hC 1 0
  have a2 := Rc_neg m (i := i) (j := j) 1 0
  have a3 := Rc_neg m (i := i) (j := j) 0 1
  have a4 := Rc_neg m (i := i) (j := j) 1 (-1)
  have a5 := Rc_si m h hij.symm (cji m h hC) 1 0
  have a6 : (Rc Φ i j (0, 1)).card = (Rc Φ i j (1, -1)).card := by
    rw [Rc_swap 0 1, Rc_swap 1 (-1)]; simpa using a5
  norm_num at a1 a2 a3 a4
  omega

include m in
/-- The six roots of the edge. -/
theorem R_in (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) :
    Φ.R.filter (fun γ => ¬ ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) =
      {Pi.single i 1, -Pi.single i 1, Pi.single j 1, -Pi.single j 1, Pi.single i 1 + Pi.single j 1, -(Pi.single i 1 + Pi.single j 1)} := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hjj : Φ.cor (Pi.single j 1) j = 2 := by have := Φ.cor_self _ (Φ.simple_mem j); rwa [val_single] at this
  have hed := edge_root m h hij hC
  ext γ
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    have h3 : γ = γ i • Pi.single i 1 + γ j • Pi.single j 1 := by
      funext k
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hij]
        · rw [h2 k hki hkj]; simp [hki, hkj]
    have h4 := Φ.cor_self γ h1
    rw [pr_expand m h h1, Finset.sum_eq_add i j hij (fun k _ hk => by rw [h2 k hk.1 hk.2, zero_mul]) (by simp) (by simp)] at h4
    have e1 : val (Φ.cor (Pi.single i 1)) γ = 2 * γ i - γ j := by
      conv_lhs => rw [h3]
      rw [val_add, val_smul, val_smul, val_single, val_single, hii, hC]; ring
    have e2 : val (Φ.cor (Pi.single j 1)) γ = 2 * γ j - γ i := by
      conv_lhs => rw [h3]
      rw [val_add, val_smul, val_smul, val_single, val_single, hjj, hC']; ring
    rw [e1, e2] at h4
    generalize γ i = x at *
    generalize γ j = y at *
    have h5 : x * x + y * y - x * y = 1 := by linarith
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (x - 2 * y)]
    have hx2 : -1 ≤ x := by nlinarith [sq_nonneg (x - 2 * y)]
    have hy1 : y ≤ 1 := by nlinarith [sq_nonneg (2 * x - y)]
    have hy2 : -1 ≤ y := by nlinarith [sq_nonneg (2 * x - y)]
    have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
      | (exfalso; norm_num at h5; done)
      | (rw [h3]; simp; done)
      | (rw [h3]; right; right; right; right; right; rw [neg_one_smul, neg_one_smul, neg_add])
  · have z : ∀ k, k ≠ i → k ≠ j → (Pi.single i 1 : B → ℤ) k = 0 ∧ (Pi.single j 1 : B → ℤ) k = 0 := fun k h1 h2 => by simp [h1, h2]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Φ.simple_mem i, fun ⟨k, h1, h2, h3⟩ => h3 (z k h1 h2).1⟩
    · exact ⟨neg_mem Φ (Φ.simple_mem i), fun ⟨k, h1, h2, h3⟩ => h3 (by rw [Pi.neg_apply, (z k h1 h2).1, neg_zero])⟩
    · exact ⟨Φ.simple_mem j, fun ⟨k, h1, h2, h3⟩ => h3 (z k h1 h2).2⟩
    · exact ⟨neg_mem Φ (Φ.simple_mem j), fun ⟨k, h1, h2, h3⟩ => h3 (by rw [Pi.neg_apply, (z k h1 h2).2, neg_zero])⟩
    · exact ⟨hed, fun ⟨k, h1, h2, h3⟩ => h3 (by rw [Pi.add_apply, (z k h1 h2).1, (z k h1 h2).2, add_zero])⟩
    · exact ⟨neg_mem Φ hed, fun ⟨k, h1, h2, h3⟩ => h3 (by rw [Pi.neg_apply, Pi.add_apply, (z k h1 h2).1, (z k h1 h2).2, add_zero, neg_zero])⟩

omit m in
/-- A sum over the six roots of the edge. -/
theorem sum_in (hij : i ≠ j) (f : (B → ℤ) → ℤ) : ∑ γ ∈ ({Pi.single i 1, -Pi.single i 1, Pi.single j 1, -Pi.single j 1, Pi.single i 1 + Pi.single j 1,
    -(Pi.single i 1 + Pi.single j 1)} : Finset (B → ℤ)), f γ = f (Pi.single i 1) + (f (-Pi.single i 1) + (f (Pi.single j 1) + (f (-Pi.single j 1) +
      (f (Pi.single i 1 + Pi.single j 1) + f (-(Pi.single i 1 + Pi.single j 1)))))) := by
  have ne : ∀ β γ : B → ℤ, (β i ≠ γ i ∨ β j ≠ γ j) → β ≠ γ := by rintro β γ h rfl; rcases h with h | h <;> exact h rfl
  have a : (Pi.single i 1 : B → ℤ) i = 1 ∧ (Pi.single i 1 : B → ℤ) j = 0 ∧ (Pi.single j 1 : B → ℤ) i = 0 ∧ (Pi.single j 1 : B → ℤ) j = 1 := by
    simp [hij, Ne.symm hij]
  obtain ⟨a1, a2, a3, a4⟩ := a
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]

    first
    | (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply ne <;> simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4] <;> norm_num; done)
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ne <;> simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4] <;> norm_num; done)
    | (refine ⟨?_, ?_, ?_⟩ <;> apply ne <;> simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4] <;> norm_num; done)
    | (refine ⟨?_, ?_⟩ <;> apply ne <;> simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4] <;> norm_num; done)
    | (apply ne; simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4]; norm_num; done)

variable {mk : B → ℕ}

include m in
/-- **The class sizes.** With `h` the sum of all marks: the six classes have `h - 3` roots each, and `n h = 6 + n00 + 6 (h - 3)`. -/
theorem class_sizes (I : Irr Φ) (h : SL M s Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) :
    ((Rc Φ i j (1, 0)).card : ℤ) = (1 + ∑ i, (mk i : ℤ)) - 3 ∧
    (Fintype.card B : ℤ) * (1 + ∑ i, (mk i : ℤ)) = 6 + (Rc Φ i j (0, 0)).card + 6 * (Rc Φ i j (1, 0)).card := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  obtain ⟨s1, s2, s3, s4, s5⟩ := Rc_six m h hij hC
  have split : ∀ f : (B → ℤ) → ℤ, ∑ γ ∈ Φ.R, f γ = ∑ γ ∈ Rout Φ i j, f γ + ∑ γ ∈ Φ.R.filter (fun γ => ¬ ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0), f γ :=
    fun f => (Finset.sum_filter_add_sum_filter_not Φ.R _ f).symm
  have fib : ∀ g : ℤ × ℤ → ℤ, ∑ γ ∈ Rout Φ i j, g (val (Φ.cor (Pi.single i 1)) γ, val (Φ.cor (Pi.single j 1)) γ) =
      ∑ x ∈ ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)), (Rc Φ i j x).card * g x := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (fun γ hγ => classes m h hij hC hγ)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_congr rfl (fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2] : ∀ γ ∈ (Rout Φ i j).filter _, _ = g x), Finset.sum_const, nsmul_eq_mul]
    rfl
  constructor
  · have h1 := en_marks m I h hm hmp hmax (Φ.simple_mem i)
    unfold En at h1
    rw [split, R_in m h hij hC, sum_in hij, fib (fun x => x.1 ^ 2)] at h1
    simp only [val_neg, val_add, val_single, hii, hC] at h1
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, s1, s2, s3, s4, s5] at h1
    norm_num at h1
    linarith
  · have h1 := card_R m I h hm hmp hmax
    rw [Finset.card_eq_sum_ones] at h1
    push_cast at h1
    rw [split, R_in m h hij hC, sum_in hij, fib (fun _ => 1)] at h1
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, s1, s2, s3, s4, s5] at h1
    linarith

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {i j : B}

/-- One representative root for each wall. -/
def Rep (Φ : Datum B) (i j : B) : Finset (B → ℤ) := Rc Φ i j (1, 0) ∪ (Rc Φ i j (0, 0)).filter (fun γ => ∀ k, 0 ≤ γ k)

include m in
theorem card_Rep : 2 * (Rep Φ i j).card = 2 * (Rc Φ i j (1, 0)).card + (Rc Φ i j (0, 0)).card := by
  have hd : Disjoint (Rc Φ i j (1, 0)) ((Rc Φ i j (0, 0)).filter (fun γ => ∀ k, 0 ≤ γ k)) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have e1 := (mem_Rc.mp h1).2.1
    have e2 := (mem_Rc.mp (Finset.mem_filter.mp h2).1).2.1
    omega
  rw [Rep, Finset.card_union_of_disjoint hd]
  have h1 := Finset.card_filter_add_card_filter_not (s := Rc Φ i j (0, 0)) (fun γ => ∀ k, 0 ≤ γ k)
  have h2 : ((Rc Φ i j (0, 0)).filter (fun γ => ¬ ∀ k, 0 ≤ γ k)).card = ((Rc Φ i j (0, 0)).filter (fun γ => ∀ k, 0 ≤ γ k)).card := by
    refine Finset.card_nbij' (fun γ => -γ) (fun γ => -γ) ?_ ?_ (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
    · intro γ hγ
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
      obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp g1
      refine Finset.mem_filter.mpr ⟨mem_Rc.mpr ⟨⟨neg_mem Φ h1, k, h2, h3, by simpa using h4⟩, by rw [val_neg, h5, neg_zero], by rw [val_neg, h6, neg_zero]⟩, fun l => ?_⟩
      have := ((Φ.sign γ h1).resolve_left g2) l
      simp only [Pi.neg_apply]; linarith
    · intro γ hγ
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
      obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp g1
      refine Finset.mem_filter.mpr ⟨mem_Rc.mpr ⟨⟨neg_mem Φ h1, k, h2, h3, by simpa using h4⟩, by rw [val_neg, h5, neg_zero], by rw [val_neg, h6, neg_zero]⟩, fun h7 => ?_⟩
      refine pos_ne_neg Φ h1 g2 (fun l => ?_)
      have := h7 l
      simp only [Pi.neg_apply] at this; linarith
  omega

/-- The kernel of a root. -/
noncomputable def ker (cs : CoxeterSystem M W) (s : B → ℝ) (γ : B → ℤ) : 𝒮 := LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s γ))

omit m in
theorem mem_ker {γ : B → ℤ} {x : B →₀ ℝ} : x ∈ ker cs s γ ↔ Bf (sv s γ) x = 0 := LinearMap.mem_ker

variable {N : Finset B} (hN : ∀ k, k ∉ N ↔ k = i ∨ k = j)

include m hN in
theorem root_off {γ : B → ℤ} (hle : ¬ Λ N ≤ ker cs s γ) : ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0 := by
  by_contra! hc
  apply hle
  intro x hx
  rw [mem_ker, sv, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : k = i ∨ k = j
  · rw [map_smul, LinearMap.smul_apply, (HXP2CFACEAux.mem_YU cs N x).mp hx k ((hN k).mpr hk), smul_zero]
  · push Not at hk
    rw [hc k hk.1 hk.2]; simp

include m hN in
theorem root_off' {γ : B → ℤ} (h : ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) : ¬ Λ N ≤ ker cs s γ := by
  obtain ⟨k, h1, h2, h3⟩ := h
  intro hle
  have hk : k ∈ N := by by_contra hc; rcases (hN k).mp hc with h | h; exacts [h1 h, h2 h]
  exact h3 (kz_std m N (fun x hx => mem_ker.mp (hle hx)) k hk)

include m hN in
/-- A root off the edge gives a wall. -/
theorem root_wall {γ : B → ℤ} (hγ : γ ∈ Φ.R) (h : ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) : Λ N ⊓ ker cs s γ ∈ HXP53AAux.wallsOf cs (Λ N) := by
  rw [HXP53AAux.mem_wallsOf]
  have hnle := root_off' m hN h
  refine ⟨?_, inf_le_left, ?_⟩
  · obtain ⟨r, h1, h2⟩ := root_mirror m hγ
    obtain ⟨T, hT, he⟩ := std_flat (cs := cs) N
    refine ⟨insert r T, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h1
      · exact hT t ht
    · have e : ker cs s γ = PRINTBR.fixSp cs r := by ext x; rw [mem_ker, h2]
      rw [e, he, Finset.iInf_insert, inf_comm]
  · let f : (Λ N) →ₗ[ℝ] ℝ := (F16.CoxeterMatrix.geometricForm M (sv s γ)).domRestrict (Λ N)
    have hf : f ≠ 0 := by
      intro h0
      apply hnle
      intro x hx
      exact mem_ker.mpr (DFunLike.congr_fun h0 ⟨x, hx⟩)
    have hr : Module.finrank ℝ (LinearMap.range f) = 1 := by
      rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hf), finrank_top, Module.finrank_self]
    have h1 := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := Λ N) (V₂ := ℝ) f
    have h2 : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (Λ N ⊓ ker cs s γ : 𝒮) := by
      have e : (LinearMap.ker f).map (Λ N).subtype = Λ N ⊓ ker cs s γ := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, mem_ker.mpr hy⟩
        · rintro ⟨hx, hx'⟩; exact ⟨⟨x, hx⟩, mem_ker.mp hx', rfl⟩
      rw [← e]
      exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
    omega

include m hN in
/-- Two roots with the same wall are proportional off the edge. -/
theorem wall_prop {γ γ' : B → ℤ} (he : Λ N ⊓ ker cs s γ = Λ N ⊓ ker cs s γ') {k l : B} (hk : k ≠ i ∧ k ≠ j) (hl : l ≠ i ∧ l ≠ j) :
    γ' l * γ k = γ' k * γ l := by
  have mk' : ∀ k, k ≠ i ∧ k ≠ j → k ∈ N := fun k hk => by
    by_contra hc; rcases (hN k).mp hc with h | h; exacts [hk.1 h, hk.2 h]
  by_cases hkl : k = l
  · subst hkl; ring
  obtain ⟨x, hx⟩ := HXP2CFACEAux.exists_dual cs (fun a => if a = l then (γ k : ℝ) * s k else if a = k then -((γ l : ℝ) * s l) else 0)
  have hxN : x ∈ Λ N := by
    rw [HXP2CFACEAux.mem_YU]
    intro a ha
    rw [hx, ite_eq_right (fun h : a = l => ha (by rw [h]; exact mk' l hl)), ite_eq_right (fun h : a = k => ha (by rw [h]; exact mk' k hk))]
  have ev : ∀ δ : B → ℤ, Bf (sv s δ) x = ((δ l * γ k - δ k * γ l : ℤ) : ℝ) * (s k * s l) := by
    intro δ
    rw [sv, map_sum, LinearMap.sum_apply]
    have e1 : ∀ a, Bf (((δ a : ℝ) * s a) • α a) x = (if a = l then (δ l * s l) * (γ k * s k) else 0) + (if a = k then -((δ k * s k) * (γ l * s l)) else 0) := by
      intro a
      rw [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
      by_cases ha : a = l
      · subst ha; simp [Ne.symm hkl]
      · by_cases hb : a = k
        · subst hb; simp [ha]
        · simp [ha, hb]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast; ring
  have h1 : x ∈ Λ N ⊓ ker cs s γ := ⟨hxN, mem_ker.mpr (by rw [ev]; simp [mul_comm])⟩
  rw [he] at h1
  have h2 := mem_ker.mp h1.2
  rw [ev] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_right (mul_pos (m.pos k) (m.pos l)).ne'
  have h4 : γ' l * γ k - γ' k * γ l = 0 := by exact_mod_cast h3
  linarith

include m hN in
/-- **One representative only.** -/
theorem rep_inj (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) {γ γ' : B → ℤ} (hγ : γ ∈ Rep Φ i j) (hγ' : γ' ∈ Rep Φ i j)
    (he : Λ N ⊓ ker cs s γ = Λ N ⊓ ker cs s γ') : γ = γ' := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hjj : Φ.cor (Pi.single j 1) j = 2 := by have := Φ.cor_self _ (Φ.simple_mem j); rwa [val_single] at this
  have cl : ∀ γ ∈ Rep Φ i j, γ ∈ Φ.R ∧ (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) ∧ val (Φ.cor (Pi.single j 1)) γ = 0 ∧
      (val (Φ.cor (Pi.single i 1)) γ = 1 ∨ (val (Φ.cor (Pi.single i 1)) γ = 0 ∧ ∀ k, 0 ≤ γ k)) := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h1 | h1
    · obtain ⟨⟨h2, h3⟩, h4, h5⟩ := mem_Rc.mp h1; exact ⟨h2, h3, h5, Or.inl h4⟩
    · obtain ⟨h1, h6⟩ := Finset.mem_filter.mp h1
      obtain ⟨⟨h2, h3⟩, h4, h5⟩ := mem_Rc.mp h1; exact ⟨h2, h3, h5, Or.inr ⟨h4, h6⟩⟩
  obtain ⟨hR, ⟨k, hki, hkj, hk⟩, hj0, hi1⟩ := cl γ hγ
  obtain ⟨hR', ⟨k', hki', hkj', hk'⟩, hj0', hi1'⟩ := cl γ' hγ'
  have hk2 : γ' k ≠ 0 := by
    intro h0
    have := wall_prop m hN he ⟨hki, hkj⟩ ⟨hki', hkj'⟩
    rw [h0, zero_mul] at this
    rcases mul_eq_zero.mp this with h | h; exacts [hk' h, hk h]
  -- the combination in the span of the edge
  have hcomb : ∃ x y : ℤ, γ k • γ' = γ' k • γ + (x • Pi.single i 1 + y • Pi.single j 1) := by
    refine ⟨γ k * γ' i - γ' k * γ i, γ k * γ' j - γ' k * γ j, ?_⟩
    funext l
    by_cases hli : l = i
    · subst hli; simp [hij]
    · by_cases hlj : l = j
      · subst hlj; simp [Ne.symm hij]
      · have := wall_prop m hN he ⟨hki, hkj⟩ ⟨hli, hlj⟩
        simp [hli, hlj]; linarith
  obtain ⟨x, y, hxy⟩ := hcomb
  have p1 := congrArg (val (Φ.cor (Pi.single i 1))) hxy
  have p2 := congrArg (val (Φ.cor (Pi.single j 1))) hxy
  have p3 := congrArg (val (Φ.cor γ)) hxy
  have p4 := congrArg (val (Φ.cor γ')) hxy
  have sy : ∀ δ ∈ Φ.R, Φ.cor δ i = val (Φ.cor (Pi.single i 1)) δ ∧ Φ.cor δ j = val (Φ.cor (Pi.single j 1)) δ := fun δ hδ => by
    rw [← pr_symm m h hδ (Φ.simple_mem i), ← pr_symm m h hδ (Φ.simple_mem j), val_single, val_single]; exact ⟨rfl, rfl⟩
  simp only [val_add, val_smul, val_single, hii, hjj, hC, hC', Φ.cor_self γ hR, Φ.cor_self γ' hR', (sy γ hR).1, (sy γ hR).2, (sy γ' hR').1, (sy γ' hR').2,
    hj0, hj0', pr_symm m h hR' hR] at p1 p2 p3 p4
  obtain ⟨z, hz⟩ : ∃ z, z = val (Φ.cor γ) γ' := ⟨_, rfl⟩
  rw [← hz] at p3 p4
  have two : z = 2 → γ = γ' := fun h2 => pr_two m h hR hR' (by rw [← hz, h2])
  obtain ⟨a, ha⟩ : ∃ a, a = γ k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = γ' k := ⟨_, rfl⟩
  rw [← ha, ← hb] at p1 p2 p3 p4
  rw [← ha] at hk; rw [← hb] at hk2
  have hxy2 : x = 2 * y := by linarith
  subst hxy2
  rcases hi1 with e | ⟨e, epos⟩ <;> rcases hi1' with e' | ⟨e', epos'⟩ <;> rw [e, e'] at p1 <;> rw [e] at p3 <;> rw [e'] at p4
  · -- both of the first class
    have q1 : a - b = 3 * y := by linarith
    have q2 : 3 * (y * (z + 2)) = 4 * y := by
      have : a * z - b * 2 + (a * 2 - b * z) = 4 * y := by linarith
      have q3 : (a - b) * (z + 2) = 4 * y := by linarith
      rw [q1] at q3; linarith
    by_cases hy : y = 0
    · subst hy
      apply two
      have : a * (z - 2) = 0 := by have : a = b := by linarith
                                   subst this; linarith
      have := (mul_eq_zero.mp this).resolve_left hk; linarith
    · exfalso
      have : y * (3 * (z + 2) - 4) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hy; omega
  · exfalso
    have q1 : b = -(3 * y) := by linarith
    have q2 : a * z = 2 * b + 2 * y := by linarith
    have q3 : a * 2 = b * z := by linarith
    have hy : y ≠ 0 := by rintro rfl; apply hk2; linarith
    have q4 : y * (3 * (z * z) - 8) = 0 := by
      have : a * 2 * z = b * z * z := by rw [q3]
      have h5 : 2 * (2 * b + 2 * y) = b * z * z := by rw [← q2]; linarith
      rw [q1] at h5; linarith
    have q5 := (mul_eq_zero.mp q4).resolve_left hy
    omega
  · exfalso
    have q1 : a = 3 * y := by linarith
    have q2 : a * z = 2 * b := by linarith
    have q3 : a * 2 = b * z + 2 * y := by linarith
    have hy : y ≠ 0 := by rintro rfl; apply hk; linarith
    have q4 : y * (3 * (z * z) - 8) = 0 := by
      have : a * z * z = 2 * b * z := by rw [q2]
      have h5 : a * z * z = 2 * (a * 2 - 2 * y) := by rw [this]; linarith
      rw [q1] at h5; linarith
    have q5 := (mul_eq_zero.mp q4).resolve_left hy
    omega
  · have hy : y = 0 := by linarith
    subst hy
    have q2 : a * z = 2 * b := by linarith
    have q3 : a * 2 = b * z := by linarith
    have q4 : a * ((z - 2) * (z + 2)) = 0 := by
      have : a * z * z = 2 * (a * 2) := by rw [q2, q3]; ring
      linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp q4).resolve_left hk) with h5 | h5
    · exact two (by linarith)
    · exfalso
      have h6 : z = -2 := by linarith
      have h7 : γ = -γ' := pr_two m h hR (neg_mem Φ hR') (by rw [val_neg, ← hz, h6]; norm_num)
      refine pos_ne_neg Φ hR epos (fun l => ?_)
      have := epos' l
      rw [h7, Pi.neg_apply]; linarith

include m hN in
/-- Each wall has a representative. -/
theorem rep_surj (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) {H : 𝒮} (hH : H ∈ HXP53AAux.wallsOf cs (Λ N)) :
    ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hjj : Φ.cor (Pi.single j 1) j = 2 := by have := Φ.cor_self _ (Φ.simple_mem j); rwa [val_single] at this
  obtain ⟨h1, h2, h3⟩ := (HXP53AAux.mem_wallsOf cs).mp hH
  -- a root
  obtain ⟨γ, hγ, hoff, hγH⟩ : ∃ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) ∧ Λ N ⊓ ker cs s γ = H := by
    obtain ⟨T, hT, he⟩ := h1
    have hex : ∃ t ∈ T, ¬ Λ N ≤ PRINTBR.fixSp cs t := by
      by_contra! hc
      have : Λ N ≤ H := by rw [he]; exact le_iInf₂ hc
      have := le_antisymm h2 this
      rw [this] at h3; omega
    obtain ⟨t, ht, hnt⟩ := hex
    obtain ⟨γ, hγ, hx⟩ := mirror_root m (hT t ht)
    have e : ker cs s γ = PRINTBR.fixSp cs t := by ext x; rw [mem_ker, hx]
    have hoff := root_off m hN (γ := γ) (by rw [e]; exact hnt)
    refine ⟨γ, hγ, hoff, ?_⟩
    have h5 := (HXP53AAux.mem_wallsOf cs).mp (root_wall m hN hγ hoff)
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · refine le_inf h2 ?_
      rw [e, he]; exact iInf₂_le t ht
    · omega
  -- moves that keep the wall
  have mv : ∀ γ : B → ℤ, γ ∈ Φ.R → (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H →
      (-γ ∈ Φ.R ∧ (∃ k, k ≠ i ∧ k ≠ j ∧ (-γ) k ≠ 0) ∧ Λ N ⊓ ker cs s (-γ) = H) ∧
      ∀ a, (a = i ∨ a = j) → (rf Φ (Pi.single a 1) γ ∈ Φ.R ∧ (∃ k, k ≠ i ∧ k ≠ j ∧ (rf Φ (Pi.single a 1) γ) k ≠ 0) ∧ Λ N ⊓ ker cs s (rf Φ (Pi.single a 1) γ) = H) := by
    intro γ g1 ⟨k, g2, g3, g4⟩ g5
    refine ⟨⟨neg_mem Φ g1, ⟨k, g2, g3, by simpa using g4⟩, ?_⟩, fun a ha => ⟨Φ.refl_mem _ (Φ.simple_mem a) _ g1, ⟨k, g2, g3, ?_⟩, ?_⟩⟩
    · rw [← g5]; ext x
      have h4 : sv s (-γ) = - sv s γ := by have := sv_smul s (-1) γ; simpa using this
      simp only [Submodule.mem_inf, mem_ker, h4, map_neg, LinearMap.neg_apply, neg_eq_zero]
    · have hka : k ≠ a := by rcases ha with rfl | rfl; exacts [g2, g3]
      simpa [rf, hka] using g4
    · rw [← g5]; ext x
      simp only [Submodule.mem_inf, mem_ker]
      refine and_congr_right (fun hx => ?_)
      have h0 := (HXP2CFACEAux.mem_YU cs N x).mp hx a ((hN a).mpr ha)
      rw [rf, sv_sub, sv_smul, sv_single, map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h0, smul_zero, smul_zero, sub_zero]
  have pv : ∀ γ : B → ℤ, val (Φ.cor (Pi.single i 1)) (rf Φ (Pi.single i 1) γ) = -val (Φ.cor (Pi.single i 1)) γ ∧
      val (Φ.cor (Pi.single j 1)) (rf Φ (Pi.single i 1) γ) = val (Φ.cor (Pi.single j 1)) γ + val (Φ.cor (Pi.single i 1)) γ ∧
      val (Φ.cor (Pi.single i 1)) (rf Φ (Pi.single j 1) γ) = val (Φ.cor (Pi.single i 1)) γ + val (Φ.cor (Pi.single j 1)) γ ∧
      val (Φ.cor (Pi.single j 1)) (rf Φ (Pi.single j 1) γ) = -val (Φ.cor (Pi.single j 1)) γ := by
    intro γ
    simp only [rf, val_sub, val_smul, val_single, hii, hjj, hC, hC']
    refine ⟨by ring, by ring, by ring, by ring⟩
  have base : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = 1 → val (Φ.cor (Pi.single j 1)) γ = 0 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := fun γ g1 g2 g3 g4 g5 => ⟨γ, Finset.mem_union_left _ (mem_Rc.mpr ⟨⟨g1, g2⟩, g4, g5⟩), g3⟩
  have bneg : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = -1 → val (Φ.cor (Pi.single j 1)) γ = 0 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨⟨k1, k2, k3⟩, _⟩ := mv γ g1 g2 g3
    exact base _ k1 k2 k3 (by rw [val_neg, g4]; norm_num) (by rw [val_neg, g5]; norm_num)
  have b1 : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = -1 → val (Φ.cor (Pi.single j 1)) γ = 1 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨_, k0⟩ := mv γ g1 g2 g3
    obtain ⟨k1, k2, k3⟩ := k0 i (Or.inl rfl)
    exact base _ k1 k2 k3 (by rw [(pv γ).1, g4]; norm_num) (by rw [(pv γ).2.1, g4, g5]; norm_num)
  have b2 : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = 1 → val (Φ.cor (Pi.single j 1)) γ = -1 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨⟨k1, k2, k3⟩, _⟩ := mv γ g1 g2 g3
    exact b1 _ k1 k2 k3 (by rw [val_neg, g4]) (by rw [val_neg, g5]; norm_num)
  have b3 : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = 0 → val (Φ.cor (Pi.single j 1)) γ = 1 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨_, k0⟩ := mv γ g1 g2 g3
    obtain ⟨k1, k2, k3⟩ := k0 j (Or.inr rfl)
    exact b2 _ k1 k2 k3 (by rw [(pv γ).2.2.1, g4, g5]; norm_num) (by rw [(pv γ).2.2.2, g5])
  have b4 : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = 0 → val (Φ.cor (Pi.single j 1)) γ = -1 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨⟨k1, k2, k3⟩, _⟩ := mv γ g1 g2 g3
    exact b3 _ k1 k2 k3 (by rw [val_neg, g4]; norm_num) (by rw [val_neg, g5]; norm_num)
  have hcl := classes m h hij hC (Finset.mem_filter.mpr ⟨hγ, hoff⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hcl
  rcases hcl with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases Φ.sign γ hγ with hp | hn
    · exact ⟨γ, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_Rc.mpr ⟨⟨hγ, hoff⟩, e1, e2⟩, hp⟩), hγH⟩
    · obtain ⟨⟨k1, k2, k3⟩, _⟩ := mv γ hγ hoff hγH
      refine ⟨-γ, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_Rc.mpr ⟨⟨k1, k2⟩, by rw [val_neg, e1, neg_zero], by rw [val_neg, e2, neg_zero]⟩, fun l => ?_⟩), k3⟩
      have := hn l; simp only [Pi.neg_apply]; linarith
  · exact base γ hγ hoff hγH e1 e2
  · exact b3 γ hγ hoff hγH e1 e2
  · exact bneg γ hγ hoff hγH e1 e2
  · exact b4 γ hγ hoff hγH e1 e2
  · exact b2 γ hγ hoff hγH e1 e2
  · exact b1 γ hγ hoff hγH e1 e2

variable {mk : B → ℕ}

include m hN in
/-- **The number of walls**: `2 N_X = n h - 4 h + 6`. -/
theorem card_walls_edge (I : Irr Φ) (h : SL M s Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) :
    2 * ((HXP53AAux.wallsOf cs (Λ N)).card : ℤ) = (Fintype.card B : ℤ) * (1 + ∑ i, (mk i : ℤ)) - 4 * (1 + ∑ i, (mk i : ℤ)) + 6 := by
  obtain ⟨h1, h2⟩ := class_sizes m I h hm hmp hmax hij hC
  have h3 := card_Rep m (i := i) (j := j)
  have h4 : (Rep Φ i j).card = (HXP53AAux.wallsOf cs (Λ N)).card := by
    refine Finset.card_nbij (fun γ => Λ N ⊓ ker cs s γ) ?_ ?_ ?_
    · intro γ hγ
      have : γ ∈ Φ.R ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0 := by
        rcases Finset.mem_union.mp hγ with h5 | h5
        · exact (mem_Rc.mp h5).1
        · exact (mem_Rc.mp (Finset.mem_filter.mp h5).1).1
      exact root_wall m hN this.1 this.2
    · intro γ hγ γ' hγ' he
      exact rep_inj m hN h hij hC hγ hγ' he
    · intro H hH
      obtain ⟨γ, hγ, he⟩ := rep_surj m hN h hij hC hH
      exact ⟨γ, hγ, he⟩
  rw [← h4]
  have h5 : (2 : ℤ) * (Rep Φ i j).card = 2 * (Rc Φ i j (1, 0)).card + (Rc Φ i j (0, 0)).card := by exact_mod_cast h3
  rw [h5]; linarith

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => P2FCS.YU cs

/-- The characteristic function fixes the dimension. -/
theorem walls_dim_aux {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X Y : 𝒮} (hX : P2T1.IsFlat cs X) (hY : P2T1.IsFlat cs Y)
    (he : ∀ t : ℤ, P2T1.chiX cs μ Y t = P2T1.chiX cs μ X t) : Module.finrank ℝ Y = Module.finrank ℝ X := by
  have key : ∀ Z : 𝒮, P2T1.IsFlat cs Z → ∃ p : Polynomial ℤ, p.natDegree = Module.finrank ℝ Z ∧ ∀ t : ℤ, P2T1.chiX cs μ Z t = p.eval t := by
    intro Z hZ
    by_cases h0 : Z = ⊥
    · subst h0
      refine ⟨1, by simp, fun t => ?_⟩
      have h1 := HXP53AAux.factor_low cs hμ hZ (by simp)
      obtain ⟨k, hk⟩ := h1
      haveI : IsEmpty (Fin (Module.finrank ℝ (⊥ : 𝒮))) := by rw [finrank_bot]; infer_instance
      rw [hk, Finset.univ_eq_empty, Finset.prod_empty]; simp
    · obtain ⟨q, hq, hdeg, hq'⟩ := HXP53AAux.exists_monic_quotient cs hμ hZ h0
      have hpos : 0 < Module.finrank ℝ Z := Nat.pos_of_ne_zero (fun h => h0 (Submodule.finrank_eq_zero.mp h))
      refine ⟨(Polynomial.X - Polynomial.C 1) * q, ?_, fun t => by rw [hq']; simp⟩
      rw [(Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_mul hq, Polynomial.natDegree_X_sub_C, hdeg]; omega
  obtain ⟨p, h1, h2⟩ := key X hX
  obtain ⟨q, h3, h4⟩ := key Y hY
  have : q = p := Polynomial.funext (fun t => by rw [← h4, ← h2, he])
  rw [← h1, ← h3, this]

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

/-- The number of walls of the short flat. -/
theorem walls_zero (hs : A.s = 0) {N : Finset B} (hN : A.Shape (fun k => k ∈ hat N)) :
    (Cls cs (Λ N)).card = 5 + A.b ∧ ((HXP53AAux.wallsOf cs (Λ N)).card : ℤ) = 15 + 15 * A.b := by
  rcases hN with ⟨h3, _⟩ | ⟨_, a, ha, hN⟩
  · omega
  have h4 : hat N = {A.c, A.y a 1} := by ext k; rw [Finset.mem_insert, Finset.mem_singleton]; exact hN k
  refine ⟨by rw [cnt_zero m I h h2 hm hmp hmax A h4, hs, add_zero], ?_⟩
  obtain ⟨i, hi, hci⟩ := mem_hat.mp ((hN A.c).mpr (Or.inl rfl))
  obtain ⟨j, hj, hyj⟩ := mem_hat.mp ((hN (A.y a 1)).mpr (Or.inr rfl))
  have hij : i ≠ j := by
    rintro rfl
    exact A.ne a 1 le_rfl (by have := A.hp a; omega) (hyj.trans hci.symm)
  have hC : Φ.cor (Pi.single i 1) j = -1 := by
    have h5 := A.adjc a
    rw [(ext m I h h2 hm hmp hmax).symm, hci, hyj] at h5
    change val (Φ.cor (Pi.single i 1)) (Pi.single j 1) = -1 at h5
    rwa [val_single] at h5
  have hN' : ∀ k, k ∉ N ↔ k = i ∨ k = j := by
    intro k
    have h6 : k ∉ N ↔ some k ∈ hat N := by
      rw [mem_hat]; constructor
      · intro h; exact ⟨k, h, rfl⟩
      · rintro ⟨l, hl, he⟩; rw [Option.some_inj] at he; rwa [he]
    rw [h6]
    have h7 := hN (some k)
    rw [hci, hyj, Option.some_inj, Option.some_inj] at h7
    exact h7
  have h8 := card_walls_edge m hN' I h hm hmp hmax hij hC
  have hc := A.card
  rw [Fintype.card_option] at hc
  have h9 : 1 + ∑ i, (mk i : ℤ) = ∑ i, (ext m I h h2 hm hmp hmax).mu i := (Fintype.sum_option (fun k => (ext m I h h2 hm hmp hmax).mu k)).symm
  have h10 := A.deficits.2.2.2
  rw [h9] at h8
  have hb := A.hb
  have hb' : A.b = 0 ∨ A.b = 1 := by omega
  have hn : (Fintype.card B : ℤ) = 6 + A.b := by rw [hs] at hc; exact_mod_cast (by omega : Fintype.card B = 6 + A.b)
  rw [hn] at h8
  rcases hb' with e | e <;> rw [hs, e] at h10 <;> rw [e] at h8 ⊢ <;> norm_num at h8 h10 ⊢ <;> linarith

/-- **The short dimension for `s = 0`.** -/
theorem pf_zero (hs : A.s = 0) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 4 + A.b) (h1 : P2T1.chiX cs μ X 1 = 0) (h5 : P2T1.chiX cs μ X 5 = 0)
    (h7 : A.b = 1 → P2T1.chiX cs μ X 7 = 0) : PF cs μ X := by
  have hb := A.hb
  have hb' : A.b = 0 ∨ A.b = 1 := by omega
  rcases hb' with e | e
  · rw [e] at hd
    by_cases hne : P2T1.chiX cs μ X 7 = 0
    · refine factor_of_zeros hμ hX {1, 5, 7} (by rw [hd]; decide) (fun t ht => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [h1, h5, hne]
    · obtain ⟨p, c, hq, hp⟩ := quad_of_zeros hμ hX {1, 5} (by rw [hd]; decide) (fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [h1, h5])
      have hq' : ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * (t - 5) * (t ^ 2 - p * t + c) := by
        intro t; rw [hq, Finset.prod_pair (by norm_num)]; norm_num
      obtain ⟨_, k2, N, k3, k4, k5⟩ := ratio m I h h2 hm hmp hmax A (t := 7) (by rw [e]; norm_num) hμ hX (by omega) (by exact_mod_cast hne)
      obtain ⟨k6, k7⟩ := walls_zero m I h h2 hm hmp hmax A hs k3
      obtain ⟨p', c', hq2, hp2⟩ := quad_of_zeros hμ (std_flat (cs := cs) N) {1, 5} (by
          have := walls_dim_aux hμ hX (std_flat (cs := cs) N) k5
          rw [this, hd]; decide) (fun t ht => by
        rw [k5]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [h1, h5])
      have hpp : p' = p ∧ c' = c := by
        have e0 := k5 0
        have e2 := k5 2
        rw [hq2, hq', Finset.prod_pair (by norm_num)] at e0 e2
        norm_num at e0 e2
        constructor <;> linarith
      rw [k7, e, hpp.1, Finset.sum_pair (by norm_num)] at hp2
      norm_num at hp2
      have hp9 : p = 9 := by linarith
      rw [k4, k6, e, hd, hq', hq', hp9] at k2
      norm_num at k2
      refine factor_of_zeros hμ hX {1, 4, 5} (by rw [hd]; decide) (fun t ht => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact h1
      · rw [hq', hp9]; push_cast; linarith
      · exact h5
  · rw [e] at hd
    by_cases hne : P2T1.chiX cs μ X 11 = 0
    · refine factor_of_zeros hμ hX {1, 5, 7, 11} (by rw [hd]; decide) (fun t ht => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [h1, h5, h7 e, hne]
    · obtain ⟨p, c, hq, hp⟩ := quad_of_zeros hμ hX {1, 5, 7} (by rw [hd]; decide) (fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [h1, h5, h7 e])
      have tri : ∀ f : ℕ → ℤ, ∏ x ∈ ({1, 5, 7} : Finset ℕ), f x = f 1 * (f 5 * f 7) := fun f => by
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      have hq' : ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * (t - 5) * (t - 7) * (t ^ 2 - p * t + c) := by
        intro t; rw [hq, tri]; push_cast; ring
      obtain ⟨_, k2, N, k3, k4, k5⟩ := ratio m I h h2 hm hmp hmax A (t := 11) (by rw [e]; norm_num) hμ hX (by omega) (by exact_mod_cast hne)
      obtain ⟨k6, k7⟩ := walls_zero m I h h2 hm hmp hmax A hs k3
      obtain ⟨p', c', hq2, hp2⟩ := quad_of_zeros hμ (std_flat (cs := cs) N) {1, 5, 7} (by
          have := walls_dim_aux hμ hX (std_flat (cs := cs) N) k5
          rw [this, hd]; decide) (fun t ht => by
        rw [k5]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [h1, h5, h7 e])
      have hpp : p' = p ∧ c' = c := by
        have e0 := k5 0
        have e2 := k5 2
        rw [hq2, hq', tri] at e0 e2
        norm_num at e0 e2
        constructor <;> linarith
      rw [k7, e, hpp.1, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)] at hp2
      norm_num at hp2
      have hp17 : p = 17 := by linarith
      rw [k4, k6, e, hd, hq', hq', hp17] at k2
      norm_num at k2
      refine factor_of_zeros hμ hX {1, 5, 7, 8} (by rw [hd]; decide) (fun t ht => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact h1
      · exact h5
      · exact h7 e
      · rw [hq', hp17]; push_cast; linarith

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical
open private powers_on_flats from Library.Steps.F53r

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

/-- Point counting with totals only below `X`. -/
theorem chi_points' {ι : Type} (P : Finset ι) (mf : ι → 𝒮) (hf : ∀ y ∈ P, P2T1.IsFlat cs (mf y)) (t : ℕ)
    {X : 𝒮} (total : ∀ Z : 𝒮, P2T1.IsFlat cs Z → Z ≤ X → (P.filter (fun y => mf y ≤ Z)).card = t ^ Module.finrank ℝ Z)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) (hX : P2T1.IsFlat cs X) :
    P2T1.chiX cs μ X t = (P.filter (fun y => mf y = X)).card := by
  let F := (HXP1FLMAux.flats_finite cs).toFinset
  have fm {Z : 𝒮} : Z ∈ F ↔ P2T1.IsFlat cs Z := (HXP1FLMAux.flats_finite cs).mem_toFinset
  let down (Z : 𝒮) := F.filter (· ≤ Z)
  have dm (Z : 𝒮) {H : 𝒮} : H ∈ down Z ↔ P2T1.IsFlat cs H ∧ H ≤ Z := by
    simp only [down, Finset.mem_filter, fm]
  have tot {Z : 𝒮} (hZ : P2T1.IsFlat cs Z) (hZX : Z ≤ X) :
      (t : ℤ) ^ Module.finrank ℝ Z = ∑ Y ∈ down Z, ((P.filter (fun y => mf y = Y)).card : ℤ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := mf) (s := P.filter (fun y => mf y ≤ Z)) (t := down Z)
      (fun y hy => (dm Z).mpr ⟨hf y (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩)
    rw [total Z hZ hZX] at h1
    have h2 : ((t ^ Module.finrank ℝ Z : ℕ) : ℤ) = _ := congrArg (fun x : ℕ => (x : ℤ)) h1
    push_cast at h2
    rw [h2]
    apply Finset.sum_congr rfl
    intro Y hY
    obtain ⟨_, hl⟩ := (dm Z).mp hY
    congr 2
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h3, _⟩, h5⟩; exact ⟨h3, h5⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4 ▸ hl⟩, h4⟩
  suffices main : ∀ m : ℕ, ∀ Z : 𝒮, P2T1.IsFlat cs Z → Z ≤ X → Module.finrank ℝ Z = m →
      P2T1.chiX cs μ Z t = (P.filter (fun y => mf y = Z)).card from main _ X hX le_rfl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Z hZ hZX hd
    have h1 := powers_on_flats cs hμ (down Z) (dm Z) (t : ℤ) Z ((dm Z).mpr ⟨hZ, le_rfl⟩)
    rw [tot hZ hZX] at h1
    have h2 : (∑ Y ∈ down Z, if Y ≤ Z then P2T1.chiX cs μ Y t else 0) = ∑ Y ∈ down Z, P2T1.chiX cs μ Y t :=
      Finset.sum_congr rfl (fun Y hY => ite_eq_left ((dm Z).mp hY).2)
    rw [h2] at h1
    have hZm : Z ∈ down Z := (dm Z).mpr ⟨hZ, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hZm, ← Finset.add_sum_erase _ _ hZm] at h1
    have h3 : ∑ Y ∈ (down Z).erase Z, ((P.filter (fun y => mf y = Y)).card : ℤ) =
        ∑ Y ∈ (down Z).erase Z, P2T1.chiX cs μ Y t := by
      apply Finset.sum_congr rfl
      intro Y hY
      obtain ⟨hne, hY'⟩ := Finset.mem_erase.mp hY
      obtain ⟨hf', hl⟩ := (dm Z).mp hY'
      have hlt : Module.finrank ℝ Y < m := by
        rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hne)
      exact (ih _ hlt Y hf' (hl.trans hZX) rfl).symm
    rw [h3] at h1
    exact (add_right_cancel h1).symm

/-- One arm of the form. -/
theorem arm_one (x z : Fin 3 → ℤ) (h : ∑ a, (x a * x a + z a * z a - x a * z a) = 1) :
    ∃ a, (∀ b, b ≠ a → x b = 0 ∧ z b = 0) ∧ x a * x a + z a * z a - x a * z a = 1 := by
  have nn : ∀ a, 0 ≤ x a * x a + z a * z a - x a * z a := fun a => by nlinarith [sq_nonneg (x a - z a), sq_nonneg (x a), sq_nonneg (z a)]
  have hz : ∀ a, x a * x a + z a * z a - x a * z a = 0 → x a = 0 ∧ z a = 0 := fun a h0 => by
    have h1 : x a * x a = 0 := by nlinarith [sq_nonneg (x a - z a), mul_self_nonneg (x a), mul_self_nonneg (z a)]
    have h2 : z a * z a = 0 := by nlinarith [sq_nonneg (x a - z a), mul_self_nonneg (x a), mul_self_nonneg (z a)]
    exact ⟨mul_self_eq_zero.mp h1, mul_self_eq_zero.mp h2⟩
  by_contra! hc
  have h0 : ∃ a, x a * x a + z a * z a - x a * z a ≠ 0 := by
    by_contra! h1
    rw [Finset.sum_eq_zero (fun a _ => h1 a)] at h; norm_num at h
  obtain ⟨a, ha⟩ := h0
  have h1 : 1 ≤ x a * x a + z a * z a - x a * z a := by have := nn a; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  have h2 : 0 ≤ ∑ b ∈ Finset.univ.erase a, (x b * x b + z b * z b - x b * z b) := Finset.sum_nonneg (fun b _ => nn b)
  have h3 : ∑ b ∈ Finset.univ.erase a, (x b * x b + z b * z b - x b * z b) = 0 := by omega
  exact hc a (fun b hb => hz b ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nn b)).mp h3 b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩))) (by omega)

theorem arm_two (x z x' z' : ℤ) (h : x * x + z * z - x * z = 1) (h' : x' * x' + z' * z' - x' * z' = 1) (h0 : 2 * x * x' + 2 * z * z' - x * z' - z * x' = 0) : False := by
  have b : ∀ x z : ℤ, x * x + z * z - x * z = 1 → (x = -1 ∨ x = 0 ∨ x = 1) ∧ (z = -1 ∨ z = 0 ∨ z = 1) := by
    intro x z h
    have h1 : x ≤ 1 := by nlinarith [sq_nonneg (x - 2 * z)]
    have h2 : -1 ≤ x := by nlinarith [sq_nonneg (x - 2 * z)]
    have h3 : z ≤ 1 := by nlinarith [sq_nonneg (z - 2 * x)]
    have h4 : -1 ≤ z := by nlinarith [sq_nonneg (z - 2 * x)]
    omega
  obtain ⟨h1, h2⟩ := b x z h
  obtain ⟨h3, h4⟩ := b x' z' h'
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;> omega

/-- No chain of three roots inside three separate arms. -/
theorem arm_three (x z : Fin 3 → Fin 3 → ℤ) (h : ∀ i, ∑ a, (x i a * x i a + z i a * z i a - x i a * z i a) = 1)
    (h01 : ∑ a, (2 * x 0 a * x 1 a + 2 * z 0 a * z 1 a - x 0 a * z 1 a - z 0 a * x 1 a) ≠ 0)
    (h02 : ∑ a, (2 * x 0 a * x 2 a + 2 * z 0 a * z 2 a - x 0 a * z 2 a - z 0 a * x 2 a) ≠ 0)
    (h12 : ∑ a, (2 * x 1 a * x 2 a + 2 * z 1 a * z 2 a - x 1 a * z 2 a - z 1 a * x 2 a) = 0) : False := by
  have key : ∀ i j, ∑ a, (2 * x i a * x j a + 2 * z i a * z j a - x i a * z j a - z i a * x j a) ≠ 0 →
      ∀ a, (∀ b, b ≠ a → x i b = 0 ∧ z i b = 0) → ∀ a', (∀ b, b ≠ a' → x j b = 0 ∧ z j b = 0) → a = a' := by
    intro i j hne a ha a' ha'
    by_contra hc
    apply hne
    refine Finset.sum_eq_zero (fun b _ => ?_)
    by_cases hb : b = a
    · rw [(ha' b (by rw [hb]; exact hc)).1, (ha' b (by rw [hb]; exact hc)).2]; ring
    · rw [(ha b hb).1, (ha b hb).2]; ring
  obtain ⟨a0, p0, q0⟩ := arm_one (x 0) (z 0) (h 0)
  obtain ⟨a1, p1, q1⟩ := arm_one (x 1) (z 1) (h 1)
  obtain ⟨a2, p2, q2⟩ := arm_one (x 2) (z 2) (h 2)
  have e1 := key 0 1 h01 a0 p0 a1 p1
  have e2 := key 0 2 h02 a0 p0 a2 p2
  subst e1; subst e2
  rw [Finset.sum_eq_single a0 (fun b _ hb => by rw [(p1 b hb).1, (p1 b hb).2]; ring) (by simp)] at h12
  exact arm_two _ _ _ _ q1 q2 h12

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)

include m in
theorem pr_ac (h : SL M s Φ) (w : W) {β γ : B → ℤ} (hβ : β ∈ Φ.R) : val (Φ.cor (ac m w β)) (ac m w γ) = val (Φ.cor β) γ := by
  obtain ⟨L, hL, hL'⟩ := h
  have h1 := pr_qf m hL hL' (ac_root m w hβ) (ac m w γ)
  rw [qf_ac, ← pr_qf m hL hL' hβ γ] at h1
  exact_mod_cast mul_right_cancel₀ hL.ne' h1

include m in
theorem kz_ac {w : W} {Z Z' : 𝒮} (hZ : Z.map (σ w) = Z') {β : B → ℤ} (hβ : β ∈ KZ M s Φ Z) : ac m w β ∈ KZ M s Φ Z' := by
  refine ⟨ac_root m w hβ.1, ?_⟩
  rw [← hZ]; rintro _ ⟨x, hx, rfl⟩
  rw [sv_ac]
  change Bf (σ w (sv s β)) (σ w x) = 0
  rw [F16.Glue.geometricForm_geometricRepresentation]; exact hβ.2 x hx

theorem finrank_mapσ (w : W) (Z : 𝒮) : Module.finrank ℝ (Z.map (σ w)) = Module.finrank ℝ Z := by
  have hi : Function.Injective (σ w) := fun x y hxy => by
    have := congrArg (σ w⁻¹) hxy
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm

include m in
/-- Each point has a normal form. -/
theorem norm_pt (h : SL M s Φ) {t : ℕ} [NeZero t] (y : B → ZMod t) : ∃ (w : W) (Y : B → ℤ), tw m t w y = red t Y ∧ (∀ i, 0 ≤ Y i) ∧
    (∀ β ∈ Φ.R, val Y β ≤ t) ∧ (mf cs s Φ t (red t Y)).map (σ w) = mf cs s Φ t y := by
  have ht0 : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hr : red t (lift t y) = y := by
    funext i; simp only [red, lift]; rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
  obtain ⟨Y, w, h1, _, h4, h5⟩ := normal m h (t := (t : ℤ)) (by exact_mod_cast ht0) (lift t y)
  have hw : tw m t w y = red t Y := by
    funext i
    have h6 := h1 (Pi.single i 1)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← zv_red, ← zv_red, hr, sub_eq_zero] at h6
    change zv t y _ = _
    rw [h6, zv_single]
  have hf := mf_tw m t w y
  rw [hw] at hf
  exact ⟨w, Y, hw, h4, h5, hf⟩

include m in
theorem mf_le_of (t : ℕ) (y : B → ZMod t) {Z : 𝒮} (hZ : P2T1.IsFlat cs Z) (h : ∀ β ∈ KZ M s Φ Z, zv t y β = 0) : mf cs s Φ t y ≤ Z := by
  obtain ⟨T, hT, he⟩ := hZ
  intro x hx
  rw [he, Submodule.mem_iInf]
  intro r
  rw [Submodule.mem_iInf]
  intro hr
  obtain ⟨γ, hγ, hx'⟩ := mirror_root m (hT r hr)
  rw [hx']
  refine (mem_mf m t y x).mp hx γ hγ (h γ ⟨hγ, fun z hz => ?_⟩)
  rw [← hx']
  rw [he, Submodule.mem_iInf] at hz
  exact (Submodule.mem_iInf _).mp (hz r) hr

variable {mk : B → ℕ}

include m in
/-- **Saturation.** A point in normal form with a node of mark one outside its zero set kills every root that vanishes on its flat. -/
theorem sat {t : ℕ} (ht0 : 0 < t) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) {Y : B → ℤ}
    (hY : ∀ i, 0 ≤ Y i) (hle : ∀ β ∈ Φ.R, val Y β ≤ t) (hz : ∑ i, (mk i : ℤ) * Y i < t ∨ ∃ a, mk a = 1 ∧ Y a ≠ 0)
    {β : B → ℤ} (hβ : ∀ x ∈ mf cs s Φ t (red t Y), Bf (sv s β) x = 0) : (t : ℤ) ∣ val Y β := by
  by_cases hlt : ∑ i, (mk i : ℤ) * Y i < t
  · rcases mf_normal m ht0 hm hmp hmax hY hle with ⟨_, h1⟩ | ⟨h1, _⟩
    · rw [h1] at hβ
      have h2 := kz_std m _ hβ
      have : val Y β = 0 := by
        rw [val_lin]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases h3 : Y i = 0
        · rw [h3, mul_zero]
        · rw [h2 i (by simp [h3]), zero_mul]
      rw [this]; exact dvd_zero _
    · omega
  · obtain ⟨a, ha, hYa⟩ := hz.resolve_left hlt
    have hθ : ∑ i, (mk i : ℤ) * Y i = t := le_antisymm (hle _ hm) (not_lt.mp hlt)
    have key : ∀ k, k ≠ a → Y k ≠ 0 → β k = β a * mk k := by
      intro k hka hk
      obtain ⟨x, hx⟩ := HXP2CFACEAux.exists_dual cs (fun i => if i = k then 1 / s k else if i = a then -(mk k : ℝ) / s a else 0)
      have ev : ∀ γ : B → ℤ, Bf (sv s γ) x = ((γ k - γ a * mk k : ℤ) : ℝ) := by
        intro γ
        rw [sv, map_sum, LinearMap.sum_apply]
        have e1 : ∀ i, Bf (((γ i : ℝ) * s i) • α i) x = (if i = k then (γ k : ℝ) else 0) + (if i = a then -((γ a : ℝ) * mk k) else 0) := by
          intro i
          rw [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
          have hs := (m.pos i).ne'
          by_cases h1 : i = k
          · subst h1; simp only [ite_true, hka, ite_false, add_zero]; field_simp
          · by_cases h2 : i = a
            · subst h2; simp only [h1, ite_true, ite_false, zero_add]; field_simp
            · simp [h1, h2]
        simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        push_cast; ring
      have hxm : x ∈ mf cs s Φ t (red t Y) := by
        rw [mem_mf m]
        have pos' : ∀ γ ∈ Φ.R, (∀ i, 0 ≤ γ i) → (t : ℤ) ∣ val Y γ → Bf (sv s γ) x = 0 := by
          intro γ hγ hp hd
          have h3 : 0 ≤ val Y γ := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hY i))
          have h4 := hle γ hγ
          have h5 : val Y γ = 0 ∨ val Y γ = t := by
            obtain ⟨c, hc⟩ := hd
            have ht : (0 : ℤ) < t := by exact_mod_cast ht0
            have hc0 : 0 ≤ c := by by_contra hc'; nlinarith
            have hc1 : c ≤ 1 := by by_contra hc'; nlinarith
            have : c = 0 ∨ c = 1 := by omega
            rcases this with rfl | rfl
            · left; rw [hc, mul_zero]
            · right; rw [hc, mul_one]
          rw [ev]
          rcases h5 with h5 | h5
          · have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hY i))).mp h5
            have e1 := (mul_eq_zero.mp (h6 k (Finset.mem_univ k))).resolve_right hk
            have e2 := (mul_eq_zero.mp (h6 a (Finset.mem_univ a))).resolve_right hYa
            rw [e1, e2]; simp
          · have h7 : ∑ i, ((mk i : ℤ) - γ i) * Y i = 0 := by
              simp only [sub_mul, Finset.sum_sub_distrib]
              rw [hθ]; change (t : ℤ) - val Y γ = 0; rw [h5, sub_self]
            have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hmax γ hγ i)) (hY i))).mp h7
            have e1 := (mul_eq_zero.mp (h6 k (Finset.mem_univ k))).resolve_right hk
            have e2 := (mul_eq_zero.mp (h6 a (Finset.mem_univ a))).resolve_right hYa
            have e3 : γ a = 1 := by rw [ha] at e2; push_cast at e2; linarith
            have e4 : γ k = mk k := by linarith
            rw [e3, e4]; simp
        intro γ hγ hz
        rw [zv_red_zero] at hz
        rcases Φ.sign γ hγ with hp | hn
        · exact pos' γ hγ hp hz
        · have h3 := pos' (-γ) (neg_mem Φ hγ) (fun i => by simp only [Pi.neg_apply]; linarith [hn i]) (by rw [val_neg]; exact (dvd_neg).mpr hz)
          have h4 : sv s (-γ) = - sv s γ := by have := sv_smul s (-1) γ; simpa using this
          rw [h4, map_neg, LinearMap.neg_apply, neg_eq_zero] at h3; exact h3
      have h8 := hβ x hxm
      rw [ev] at h8
      have h9 : β k - β a * mk k = 0 := by exact_mod_cast h8
      linarith
    have : val Y β = β a * t := by
      rw [← hθ, val_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h1 : Y i = 0
      · rw [h1]; ring
      · by_cases h2 : i = a
        · subst h2; rw [ha]; push_cast; ring
        · rw [key i h2 h1]; ring
    rw [this]; exact Dvd.intro_left _ rfl

end

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

include A in
/-- At `5`: a flat of dimension three with a point has a chain of three roots. -/
theorem chain_five (hs : A.s = 0) (hb : A.b = 0) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 3) (hne : P2T1.chiX cs μ X 5 ≠ 0) :
    ∃ β₀ β₁ β₂, β₀ ∈ KZ M s Φ X ∧ β₁ ∈ KZ M s Φ X ∧ β₂ ∈ KZ M s Φ X ∧ val (Φ.cor β₀) β₁ ≠ 0 ∧ val (Φ.cor β₀) β₂ ≠ 0 ∧ val (Φ.cor β₁) β₂ = 0 := by
  have hM : (ext m I h h2 hm hmp hmax).mu A.c = 3 := by have := A.M; rw [hs, hb] at this; simpa using this
  have hq : ∀ a, A.q a = 1 := by
    have h0 := A.q0; have h1 := A.q1; have h3 := A.q2
    rw [hs] at h1; rw [hs, hb] at h3
    intro a; fin_cases a
    · exact h0
    · simpa using h1
    · simpa using h3
  have hp : ∀ a, A.p a = 3 := by
    have h0 := A.p0; have h1 := A.p1; have h3 := A.p2
    rw [hs, hb] at h0; rw [hs, hb] at h1; rw [hb] at h3
    intro a; fin_cases a
    · simpa using h0
    · simpa using h1
    · simpa using h3
  have hmu : ∀ k, k ≠ A.c → (ext m I h h2 hm hmp hmax).mu k ≤ 2 ∧ ((ext m I h h2 hm hmp hmax).mu k = 2 → ∃ a, k = A.y a 1) := by
    intro k hk
    obtain ⟨a, j, h3, h4, rfl⟩ := A.cover k hk
    have h5 := A.mark a j h4
    rw [hM, hq a, mul_one] at h5
    refine ⟨by omega, fun h6 => ⟨a, by rw [show j = 1 by omega]⟩⟩
  have hco : ∀ i, Nat.Coprime 5 (mk i) := fun i => by
    have h3 : (mk i : ℤ) ≤ 3 := by
      change (ext m I h h2 hm hmp hmax).mu (some i) ≤ 3
      by_cases hc : some i = A.c
      · rw [hc, hM]
      · have := (hmu _ hc).1; omega
    have h4 := hmp i
    have : mk i = 1 ∨ mk i = 2 ∨ mk i = 3 := by omega
    rcases this with e | e | e <;> rw [e] <;> decide
  have e1 := chi_eq_card m 5 hm hmp hmax hco hμ hX
  push_cast at e1
  rw [e1] at hne
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hne : (Finset.univ.filter (fun y : B → ZMod 5 => mf cs s Φ 5 y = X)).card ≠ 0))
  have hy := (Finset.mem_filter.mp hy).2
  obtain ⟨w, Y, _, h4, h5, hf⟩ := norm_pt m h y
  rw [hy] at hf
  have hfd : Module.finrank ℝ (mf cs s Φ 5 (red 5 Y)) = 3 := by rw [← hd, ← hf, finrank_mapσ]
  let E := ext m I h h2 hm hmp hmax
  have hsum : ∑ k, E.mu k * aff mk 5 Y k = 5 := by
    simp only [mul_comm]
    rw [aff_sum]
    change (5 - ∑ i, (mk i : ℤ) * Y i) * 1 + ∑ i, Y i * (mk i : ℤ) = 5
    simp only [mul_comm (Y _)]; ring
  have hle : ∑ i, (mk i : ℤ) * Y i ≤ 5 := h5 _ hm
  have hnn : ∀ k, 0 ≤ aff mk 5 Y k := by
    rintro (_ | i)
    · change 0 ≤ (5 : ℤ) - _; omega
    · exact h4 i
  have hcase := mf_normal m (by norm_num : 0 < 5) hm hmp hmax h4 h5
  have hcard : 4 ≤ (Finset.univ.filter (fun k => aff mk 5 Y k ≠ 0)).card := by
    rcases hcase with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [h7] at hfd
      have h8 : Module.finrank ℝ (Λ (supp Y)) = (supp Y).card := P2DIMYU.unitProof_P2DIMYU B W M cs _
      have h9 : Finset.insertNone (supp Y) ⊆ Finset.univ.filter (fun k => aff mk 5 Y k ≠ 0) := by
        intro k hk
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        rcases k with _ | i
        · change (5 : ℤ) - _ ≠ 0; push_cast at h6; omega
        · have : i ∈ supp Y := by simpa using hk
          exact (Finset.mem_filter.mp this).2
      have h10 := Finset.card_le_card h9
      rw [Finset.card_insertNone] at h10
      change Module.finrank ℝ (Λ (supp Y)) = _ at hfd
      omega
    · have h9 : (supp Y).map Function.Embedding.some ⊆ Finset.univ.filter (fun k => aff mk 5 Y k ≠ 0) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have h10 := Finset.card_le_card h9
      rw [Finset.card_map] at h10
      change _ ≤ (supp Y).card at h7
      omega
  -- the zero set
  set R := Finset.univ.filter (fun k => aff mk 5 Y k = 0) with hR
  have hc := A.card
  have hRc : R.card ≤ 3 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Option B))) (fun k => aff mk 5 Y k = 0)
    rw [Finset.card_univ, hc] at this
    change R.card + _ = _ at this
    simp only [ne_eq] at hcard; omega
  have htot : ∑ k, E.mu k = 12 := by
    have h6 : 2 * ∑ k, E.mu k = _ := A.deficits.2.2.2
    rw [hs, hb] at h6; push_cast at h6; linarith
  have hR7 : 7 ≤ ∑ k ∈ R, E.mu k := by
    have h6 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => aff mk 5 Y k = 0) (fun k => E.mu k)
    have h7 : ∑ k ∈ Finset.univ.filter (fun k => ¬ aff mk 5 Y k = 0), E.mu k ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ aff mk 5 Y k = 0), E.mu k * aff mk 5 Y k := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have h8 := (Finset.mem_filter.mp hk).2
      have h9 := hnn k
      have h10 := E.pos k
      nlinarith [show (1 : ℤ) ≤ aff mk 5 Y k by omega]
    have h8 : ∑ k ∈ Finset.univ.filter (fun k => ¬ aff mk 5 Y k = 0), E.mu k * aff mk 5 Y k ≤ 5 := by
      refine le_of_le_of_eq ?_ hsum
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => mul_nonneg (E.pos k).le (hnn k))
    rw [htot] at h6
    have h9 : ∑ k ∈ R, E.mu k = ∑ k ∈ Finset.univ.filter (fun k => aff mk 5 Y k = 0), E.mu k := rfl
    linarith
  have bd : ∀ S : Finset (Option B), A.c ∉ S → ∑ k ∈ S, E.mu k ≤ 2 * S.card := by
    intro S hS
    have := Finset.sum_le_sum (fun k hk => (hmu k (fun he => hS (he ▸ hk))).1 : ∀ k ∈ S, E.mu k ≤ 2)
    rw [Finset.sum_const, nsmul_eq_mul] at this; linarith
  have hcR : A.c ∈ R := by
    by_contra hc'
    have := bd R hc'
    have : (R.card : ℤ) ≤ 3 := by exact_mod_cast hRc
    linarith
  have h6 := Finset.add_sum_erase R (fun k => E.mu k) hcR
  have hM' : E.mu A.c = 3 := hM
  beta_reduce at h6
  rw [hM'] at h6
  have hEc : (R.erase A.c).card ≤ 2 := by rw [Finset.card_erase_of_mem hcR]; omega
  have h7 : ∑ k ∈ R.erase A.c, E.mu k = ∑ k ∈ R.erase A.c, 2 := by
    have := bd _ (Finset.notMem_erase A.c R)
    have h8 : ((R.erase A.c).card : ℤ) ≤ 2 := by exact_mod_cast hEc
    rw [Finset.sum_const, nsmul_eq_mul]; linarith
  have h7' : (R.erase A.c).card = 2 := by
    have h9 := h7
    rw [Finset.sum_const, nsmul_eq_mul] at h9
    have h8 : ((R.erase A.c).card : ℤ) ≤ 2 := by exact_mod_cast hEc
    have : ((R.erase A.c).card : ℤ) = 2 := by linarith
    exact_mod_cast this
  have h8 := (Finset.sum_eq_sum_iff_of_le (fun k hk => (hmu k (Finset.ne_of_mem_erase hk)).1)).mp h7
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp h7'
  have hu : u ∈ R.erase A.c := by rw [he]; simp
  have hv : v ∈ R.erase A.c := by rw [he]; simp
  obtain ⟨a, rfl⟩ := (hmu u (Finset.ne_of_mem_erase hu)).2 (h8 u hu)
  obtain ⟨b, rfl⟩ := (hmu v (Finset.ne_of_mem_erase hv)).2 (h8 v hv)
  have hab : a ≠ b := fun h => huv (by rw [h])
  -- the zero nodes are finite and give roots of `X`
  have fin : ∀ k, k ∈ R → 2 ≤ E.mu k → ∃ i, k = some i ∧ ac m w (Pi.single i 1) ∈ KZ M s Φ X := by
    intro k hk h2k
    rcases k with _ | i
    · have : E.mu none = 1 := rfl
      omega
    · refine ⟨i, rfl, kz_ac m hf ⟨Φ.simple_mem i, fun x hx => ?_⟩⟩
      have h9 : Y i = 0 := (Finset.mem_filter.mp hk).2
      exact (mem_mf m 5 _ x).mp hx _ (Φ.simple_mem i) (by rw [zv_red_zero, val_single, h9]; exact dvd_zero _)
  obtain ⟨i₀, e0, k0⟩ := fin A.c hcR (by rw [hM']; norm_num)
  obtain ⟨i₁, e1', k1⟩ := fin (A.y a 1) (Finset.mem_of_mem_erase hu) (by rw [h8 _ hu])
  obtain ⟨i₂, e2, k2⟩ := fin (A.y b 1) (Finset.mem_of_mem_erase hv) (by rw [h8 _ hv])
  have pc : ∀ i j, val (Φ.cor (ac m w (Pi.single i 1))) (ac m w (Pi.single j 1)) = E.C (some i) (some j) := fun i j => by
    rw [pr_ac m h w (Φ.simple_mem i)]; rfl
  refine ⟨_, _, _, k0, k1, k2, ?_, ?_, ?_⟩
  · rw [pc, ← e0, ← e1', E.symm, A.adjc a]; norm_num
  · rw [pc, ← e0, ← e2, E.symm, A.adjc b]; norm_num
  · rw [pc, ← e1', ← e2]
    exact A.nadj' hab 1 1 le_rfl (by rw [hp a]; norm_num) le_rfl (by rw [hp b]; norm_num)

include A in
/-- At `3`: a point that kills a chain of three roots has a node of mark one outside its zero set. -/
theorem no_branch (hs : A.s = 0) (hb : A.b = 0) {Y : B → ℤ} (hY : ∀ i, 0 ≤ Y i) (hle : ∀ β ∈ Φ.R, val Y β ≤ 3)
    {β : Fin 3 → B → ℤ} (hβ : ∀ i, β i ∈ Φ.R) (hk : ∀ i, (3 : ℤ) ∣ val Y (β i)) (h01 : val (Φ.cor (β 0)) (β 1) ≠ 0)
    (h02 : val (Φ.cor (β 0)) (β 2) ≠ 0) (h12 : val (Φ.cor (β 1)) (β 2) = 0) : ∑ i, (mk i : ℤ) * Y i < 3 ∨ ∃ a, mk a = 1 ∧ Y a ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hc2⟩ := hc
  let E := ext m I h h2 hm hmp hmax
  have hθ : ∑ i, (mk i : ℤ) * Y i = 3 := le_antisymm (hle _ hm) hc1
  have hM : E.mu A.c = 3 := by have := A.M; rw [hs, hb] at this; simpa using this
  have hq : ∀ a, A.q a = 1 := by
    have h0 := A.q0; have h1 := A.q1; have h3 := A.q2
    rw [hs] at h1; rw [hs, hb] at h3
    intro a; fin_cases a
    · exact h0
    · simpa using h1
    · simpa using h3
  have hp : ∀ a, A.p a = 3 := by
    have h0 := A.p0; have h1 := A.p1; have h3 := A.p2
    rw [hs, hb] at h0; rw [hs, hb] at h1; rw [hb] at h3
    intro a; fin_cases a
    · simpa using h0
    · simpa using h1
    · simpa using h3
  have hmu : ∀ k, k ≠ A.c → E.mu k ≤ 2 := by
    intro k hk
    obtain ⟨a, j, h3, h4, rfl⟩ := A.cover k hk
    have h5 := A.mark a j h4
    change E.mu _ = E.mu _ - _ at h5
    rw [hM, hq a, mul_one] at h5
    omega
  -- only the branch node is not zero
  obtain ⟨i₀, hi₀⟩ : ∃ i, A.c = some i := by
    rcases hcc : A.c with _ | i
    · rw [hcc] at hM; change (1 : ℤ) = 3 at hM; norm_num at hM
    · exact ⟨i, rfl⟩
  have hsup : ∀ i, i ≠ i₀ → Y i = 0 := by
    intro i hi
    by_contra hYi
    have h3 : (mk i : ℤ) ≤ 2 := hmu (some i) (fun he => hi (Option.some_injective _ (he.trans hi₀)))
    have h4 := hmp i
    have h5 : mk i ≠ 1 := fun h6 => hYi (hc2 i h6)
    have h6 : (mk i : ℤ) = 2 := by omega
    have h7 := Finset.add_sum_erase Finset.univ (fun i => (mk i : ℤ) * Y i) (Finset.mem_univ i)
    beta_reduce at h7
    rw [hθ, h6] at h7
    have h8 := hY i
    have h9 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (mk j : ℤ) * Y j := Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (hY j))
    have h10 : ∑ j ∈ Finset.univ.erase i, (mk j : ℤ) * Y j = 1 := by omega
    obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h10]; norm_num : ∑ j ∈ Finset.univ.erase i, (mk j : ℤ) * Y j ≠ 0)
    have h11 := Finset.single_le_sum (f := fun j => (mk j : ℤ) * Y j) (fun j _ => mul_nonneg (by positivity) (hY j)) hj
    beta_reduce at h11
    rw [h10] at h11
    have h12 := hY j
    have h13 : Y j ≠ 0 := right_ne_zero_of_mul hj'
    have h14 := hmp j
    have h15 : mk j ≠ 1 := fun h => h13 (hc2 j h)
    nlinarith [show (2 : ℤ) ≤ mk j by omega, show (1 : ℤ) ≤ Y j by omega]
  have hY0 : Y i₀ = 1 := by
    have h3 : (mk i₀ : ℤ) = 3 := by have := hM; rw [hi₀] at this; exact this
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [hsup j hj, mul_zero]) (by simp), h3] at hθ
    linarith
  have hv : ∀ γ : B → ℤ, val Y γ = γ i₀ := fun γ => by
    rw [val_lin, Finset.sum_eq_single i₀ (fun j _ hj => by rw [hsup j hj, mul_zero]) (by simp), hY0, mul_one]
  -- coordinates
  have coord : ∀ γ ∈ Φ.R, (3 : ℤ) ∣ val Y γ → ∃ v : Option B → ℤ, v A.c = 0 ∧ γ = ∑ k, v k • nd mk k := by
    intro γ hγ hd
    rw [hv] at hd
    obtain ⟨c, hc⟩ := hd
    refine ⟨fun k => Option.elim k 0 γ - c * E.mu k, ?_, ?_⟩
    · beta_reduce
      rw [hM, hi₀]; change γ i₀ - c * 3 = 0; rw [hc]; ring
    · rw [nd_sum]
      funext i
      change γ i = (γ i - c * (mk i : ℤ)) - (0 - c * 1) * mk i
      ring
  choose! v hv0 hvs using coord
  have pair : ∀ γ ∈ Φ.R, (3 : ℤ) ∣ val Y γ → ∀ δ ∈ Φ.R, (3 : ℤ) ∣ val Y δ → val (Φ.cor γ) δ =
      ∑ a, (2 * v γ (A.y a 1) * v δ (A.y a 1) + 2 * v γ (A.y a 2) * v δ (A.y a 2) - v γ (A.y a 1) * v δ (A.y a 2) - v γ (A.y a 2) * v δ (A.y a 1)) := by
    intro γ hγ hd δ hδ hd'
    have hR : ∀ k, nd mk k ∈ Φ.R := by
      rintro (_ | i)
      · exact neg_mem Φ hm
      · exact Φ.simple_mem i
    have h3 : val (Φ.cor γ) δ = ∑ k, v δ k * val (Φ.cor γ) (nd mk k) := by
      conv_lhs => rw [hvs δ hδ hd']
      rw [val_sum_right]; simp only [val_smul]
    have h4 : ∀ k, val (Φ.cor γ) (nd mk k) = ∑ l, v γ l * E.C k l := by
      intro k
      rw [pr_symm m h hγ (hR k)]
      conv_lhs => rw [hvs γ hγ hd]
      rw [val_sum_right]; simp only [val_smul]; rfl
    have ico : Finset.Ico 1 3 = {1, 2} := by decide
    have h5 : ∀ f : Option B → ℤ, ∑ k, f k = f A.c + ∑ a, (f (A.y a 1) + f (A.y a 2)) := by
      intro f
      rw [A.sum_nodes f]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hp a, ico, Finset.sum_pair (by norm_num)]
    have ad : ∀ a, E.C (A.y a 2) (A.y a 1) = -1 := fun a => A.adj a 2 (by norm_num) (by rw [hp a]; norm_num)
    have h6 : ∀ a, ∑ l, v γ l * E.C (A.y a 1) l = 2 * v γ (A.y a 1) - v γ (A.y a 2) := by
      intro a
      rw [h5, hv0 γ hγ hd, zero_mul, zero_add, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
      · rw [E.diag, E.symm (A.y a 1) (A.y a 2), ad a]; ring
      · rw [A.nadj' hb.symm 1 1 le_rfl (by rw [hp]; norm_num) le_rfl (by rw [hp]; norm_num),
          A.nadj' hb.symm 1 2 le_rfl (by rw [hp]; norm_num) (by norm_num) (by rw [hp]; norm_num)]; ring
    have h7 : ∀ a, ∑ l, v γ l * E.C (A.y a 2) l = 2 * v γ (A.y a 2) - v γ (A.y a 1) := by
      intro a
      rw [h5, hv0 γ hγ hd, zero_mul, zero_add, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
      · rw [E.diag, ad a]; ring
      · rw [A.nadj' hb.symm 2 1 (by norm_num) (by rw [hp]; norm_num) le_rfl (by rw [hp]; norm_num),
          A.nadj' hb.symm 2 2 (by norm_num) (by rw [hp]; norm_num) (by norm_num) (by rw [hp]; norm_num)]; ring
    rw [h3, h5, hv0 δ hδ hd', zero_mul, zero_add]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [h4, h4, h6, h7]; ring
  refine arm_three (fun i a => v (β i) (A.y a 1)) (fun i a => v (β i) (A.y a 2)) (fun i => ?_) ?_ ?_ ?_
  · have h3 := Φ.cor_self _ (hβ i)
    rw [pair _ (hβ i) (hk i) _ (hβ i) (hk i)] at h3
    have h4 : 2 * ∑ a, (v (β i) (A.y a 1) * v (β i) (A.y a 1) + v (β i) (A.y a 2) * v (β i) (A.y a 2) - v (β i) (A.y a 1) * v (β i) (A.y a 2)) = 2 := by
      refine Eq.trans ?_ h3; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
    linarith
  · rw [← pair _ (hβ 0) (hk 0) _ (hβ 1) (hk 1)]; exact h01
  · rw [← pair _ (hβ 0) (hk 0) _ (hβ 2) (hk 2)]; exact h02
  · rw [← pair _ (hβ 1) (hk 1) _ (hβ 2) (hk 2)]; exact h12

/-- **Dimension three for `s = b = 0`.** -/
theorem pf_three (hs : A.s = 0) (hb : A.b = 0) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 3) (h1 : P2T1.chiX cs μ X 1 = 0) : PF cs μ X := by
  by_cases h5 : P2T1.chiX cs μ X 5 = 0
  · refine factor_of_zeros hμ hX {1, 5} (by rw [hd]; decide) (fun t ht => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [h1, h5]
  · obtain ⟨β₀, β₁, β₂, k0, k1, k2, h01, h02, h12⟩ := chain_five m I h h2 hm hmp hmax A hs hb hμ hX hd h5
    let P : Finset (B → ZMod 3) := Finset.univ.filter (fun y => ∀ β ∈ KZ M s Φ X, zv 3 y β = 0)
    have h3 := chi_points' (cs := cs) P (mf cs s Φ 3) (fun y _ => mf_flat 3 y) 3 (X := X) (fun Z hZ hZX => by
      rw [← count_flat m 3 hZ]
      congr 1
      ext y
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hy, hyZ⟩ β hβ
        obtain ⟨w, Y, g1, g2, g3, g4⟩ := norm_pt m h y
        have back : ∀ γ : B → ℤ, zv 3 (red 3 Y) (ac m w⁻¹ γ) = zv 3 y γ := fun γ => by rw [← g1, zv_tw, ac_inv]
        have hz := no_branch m I h h2 hm hmp hmax A hs hb g2 (by exact_mod_cast g3) (β := fun i => ac m w⁻¹ (![β₀, β₁, β₂] i))
          (fun i => ac_root m _ (by fin_cases i; exacts [k0.1, k1.1, k2.1]))
          (fun i => by
            have := (zv_red_zero 3 Y (ac m w⁻¹ (![β₀, β₁, β₂] i))).mp (by rw [back]; fin_cases i; exacts [hy _ k0, hy _ k1, hy _ k2])
            exact_mod_cast this)
          (by rw [pr_ac m h _ (by exact k0.1)]; exact h01) (by rw [pr_ac m h _ (by exact k0.1)]; exact h02) (by rw [pr_ac m h _ (by exact k1.1)]; exact h12)
        rw [← back, zv_red_zero]
        refine sat m (by norm_num) hm hmp hmax g2 g3 (by exact_mod_cast hz) (fun x hx => ?_)
        have h6 := hβ.2 (σ w x) (hyZ (by rw [← g4]; exact ⟨x, hx, rfl⟩))
        rw [sv_ac]
        have h7 := F16.Glue.geometricForm_geometricRepresentation cs w (σ w⁻¹ (sv s β)) x
        rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h7
        rw [← h7]; exact h6
      · intro hy
        refine ⟨fun β hβ => hy β ⟨hβ.1, fun x hx => hβ.2 x (hZX hx)⟩, mf_le_of m 3 y hZ hy⟩) hμ hX
    have h4 : P2T1.chiX cs μ X 3 = 0 := by
      push_cast at h3
      rw [h3]
      norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      obtain ⟨w, Y, _, g2, g3, g4⟩ := norm_pt m h y
      have hfd : Module.finrank ℝ (mf cs s Φ 3 (red 3 Y)) = 3 := by
        have g9 := finrank_mapσ (cs := cs) w (mf cs s Φ 3 (red 3 Y))
        rw [g4, hy, hd] at g9; exact g9.symm
      have hge : ((Finset.univ.filter (fun i => Y i ≠ 0)).card : ℤ) ≤ ∑ i, (mk i : ℤ) * Y i := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast
        refine Finset.sum_le_sum (fun i _ => ?_)
        have g5 := g2 i; have g6 := hmp i
        split_ifs with g7
        · nlinarith [show (1 : ℤ) ≤ Y i by omega, show (1 : ℤ) ≤ mk i by omega]
        · positivity
      rcases mf_normal m (by norm_num : 0 < 3) hm hmp hmax g2 g3 with ⟨g5, g6⟩ | ⟨g5, g6⟩
      · have g8 : Module.finrank ℝ (Λ (Finset.univ.filter (fun i => Y i ≠ 0))) = (Finset.univ.filter (fun i => Y i ≠ 0)).card := P2DIMYU.unitProof_P2DIMYU B W M cs _
        rw [g6, g8] at hfd
        rw [hfd] at hge; push_cast at g5 hge; omega
      · rw [hfd] at g6
        have : (4 : ℤ) ≤ (Finset.univ.filter (fun i => Y i ≠ 0)).card := by exact_mod_cast g6
        push_cast at g5; omega
    refine factor_of_zeros hμ hX {1, 3} (by rw [hd]; decide) (fun t ht => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [h1, h4]

include m in
/-- **The product form with one root length and a mark at least three.** -/
theorem pf_all (hirr : F16.IsIrreducible M) (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (h3 : ∃ i, 3 ≤ mk i)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) : PF cs μ X := by
  obtain ⟨i, hi⟩ := h3
  obtain ⟨A⟩ := exists_std (E := ext m I h h2 hm hmp hmax) ⟨some i, by change (3 : ℤ) ≤ mk i; exact_mod_cast hi⟩
  have hsb := A.hsb; have hb := A.hb
  by_cases hd0 : X = ⊥
  · exact HXP53AAux.factor_low cs hμ hX (by rw [hd0]; simp)
  have h1 : P2T1.chiX cs μ X 1 = 0 := by
    obtain ⟨q, _, _, hq⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hd0
    rw [hq]; simp
  rcases pf_out m hirr I h h2 hm hmp hmax A hμ hX with h4 | ⟨h4, h5, h6⟩ | ⟨h4, _, T, h5, h6, h7⟩
  · exact h4
  · exact pf_three m I h h2 hm hmp hmax A h4 h5 hμ hX h6 h1
  · have zero : ∀ t : ℕ, (((t : ℤ) - 1) * (t - (5 + 2 * A.s)) * (if A.b = A.s then 1 else (t : ℤ) - 7)) = 0 → P2T1.chiX cs μ X t = 0 := by
      intro t ht
      rw [← h7] at ht
      obtain ⟨x, hx, hx'⟩ := Finset.prod_eq_zero_iff.mp ht
      have : t = x := by have : (t : ℤ) = x := by linarith
                         exact_mod_cast this
      rw [this]; exact h6 x hx
    have hs : A.s = 0 ∨ A.s = 1 := by omega
    rcases hs with hs | hs
    · refine pf_zero m I h h2 hm hmp hmax A hs hμ hX (by omega) h1 (by exact_mod_cast zero 5 (by rw [hs]; norm_num)) (fun hb1 => ?_)
      exact_mod_cast zero 7 (by rw [hs, hb1]; norm_num)
    · refine pf_one m I h h2 hm hmp hmax A hs hμ hX (by omega) h1 (by exact_mod_cast zero 7 (by rw [hs]; norm_num))

end
end L93Glue

namespace L93Hvy
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

structure Gr (V : Type) [Fintype V] [DecidableEq V] where
  A : V → V → Prop
  dec : ∀ i j, Decidable (A i j)
  symm : ∀ i j, A i j → A j i
  irr : ∀ i, ¬ A i i
  conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, A i j
  x : V → ℤ
  pos : ∀ i, 1 ≤ x i
  z : V → Prop
  HL : V → Prop
  nl : ∀ i, ¬ HL i → ∑ j ∈ univ.filter (fun j => A i j), x j ≤ 2 * x i ∧ (z i ↔ ∑ j ∈ univ.filter (fun j => A i j), x j = 2 * x i)
  lf : ∀ i, HL i → ∀ j, A i j → (∀ j', A i j' → j' = j) ∧ x j ≤ x i ∧ (z i ↔ x j = x i)
  nz : ∃ k, ¬ z k
  bd : ∀ i, ¬ HL i → ¬ z i → x i ≤ 2

attribute [instance] Gr.dec

namespace Gr
variable (G : Gr V)

theorem closed (S : Finset V) (hS : S.Nonempty) (h : ∀ i ∈ S, ∀ j, G.A i j → j ∈ S) : S = univ := by
  by_contra hc
  obtain ⟨i, hi, j, hj, hA⟩ := G.conn S hS hc
  exact hi (h j hj i (G.symm _ _ hA))

/-- Neighbours in a finite set. -/
theorem sub_le (i : V) (h : ¬ G.HL i) (T : Finset V) (hT : ∀ j ∈ T, G.A i j) : ∑ j ∈ T, G.x j ≤ 2 * G.x i :=
  le_trans (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ j, hT j hj⟩) (fun j _ _ => by have := G.pos j; omega)) (G.nl i h).1

/-- **The heavy leaf has the greatest value.** -/
theorem max_leaf {e : V} (he : G.HL e) : ∀ i, G.x i ≤ G.x e := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → ∃ S : Finset V, S.card = k ∧ S.Nonempty ∧ (∀ i ∈ S, G.x i ≤ G.x e) ∧
      ∀ i ∈ S, ∑ j ∈ univ.filter (fun j => G.A i j ∧ j ∉ S), G.x j ≤ G.x i by
    obtain ⟨S, h1, _, h2, _⟩ := h (Fintype.card V) (Fintype.card_pos_iff.mpr ⟨e⟩) le_rfl
    have h3 : S = univ := (card_eq_iff_eq_univ S).mp h1
    intro i; exact h2 i (by rw [h3]; exact mem_univ i)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    refine ⟨{e}, by simp, by simp, fun i hi => by rw [mem_singleton.mp hi], fun i hi => ?_⟩
    rw [mem_singleton.mp hi]
    by_cases hf : ∃ f, G.A e f
    · obtain ⟨f, hf⟩ := hf
      obtain ⟨h1, h2, _⟩ := G.lf e he f hf
      refine le_trans (sum_le_sum_of_subset_of_nonneg (t := {f}) (fun j hj => ?_) (fun j _ _ => by have := G.pos j; omega)) (by rw [sum_singleton]; exact h2)
      exact mem_singleton.mpr (h1 j (mem_filter.mp hj).2.1)
    · push Not at hf
      rw [sum_eq_zero (fun j hj => absurd (mem_filter.mp hj).2.1 (hf j))]
      have := G.pos e; omega
  | succ k _ ih =>
    intro hk'
    obtain ⟨S, h1, h2, h3, h4⟩ := ih (by omega)
    have hU : S ≠ univ := by rintro rfl; rw [card_univ] at h1; omega
    obtain ⟨j, hj, i, hi, hA⟩ := G.conn S h2 hU
    have hji : G.x j ≤ G.x i := le_trans (single_le_sum (f := G.x) (fun j _ => by have := G.pos j; omega) (mem_filter.mpr ⟨mem_univ j, G.symm _ _ hA, hj⟩)) (h4 i hi)
    refine ⟨insert j S, by rw [card_insert_of_notMem hj, h1], ⟨j, mem_insert_self _ _⟩, fun a ha => ?_, fun a ha => ?_⟩
    · rcases mem_insert.mp ha with rfl | ha
      · exact hji.trans (h3 i hi)
      · exact h3 a ha
    · rcases mem_insert.mp ha with rfl | ha
      · by_cases hl : G.HL a
        · rw [sum_eq_zero (fun b hb => ?_)]
          · have := G.pos a; omega
          · obtain ⟨_, hb1, hb2⟩ := mem_filter.mp hb
            exact absurd (mem_insert_of_mem (by rw [(G.lf a hl i hA).1 b hb1]; exact hi)) hb2
        · have h5 := G.sub_le a hl (insert i (univ.filter (fun b => G.A a b ∧ b ∉ insert a S))) (fun b hb => by
            rcases mem_insert.mp hb with rfl | hb
            · exact hA
            · exact (mem_filter.mp hb).2.1)
          rw [sum_insert (by simp [hi])] at h5
          linarith
      · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun j _ _ => by have := G.pos j; omega)) (h4 a ha)
        obtain ⟨_, hb1, hb2⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_univ b, hb1, fun h => hb2 (mem_insert_of_mem h)⟩

/-- **With equality at the heavy leaf, all values are at most two.** -/
theorem le_two_of_z {e : V} (he : G.HL e) (hz : G.z e) (h2 : 2 ≤ Fintype.card V) : G.x e ≤ 2 := by
  by_contra hK
  have allz : ∀ S : Finset V, S.Nonempty → (∀ i ∈ S, G.z i) → (∀ i ∈ S, ∀ j, G.A i j → j ∈ S) → False := by
    intro S h1 h3 h4
    obtain ⟨k, hk⟩ := G.nz
    exact hk (h3 k (by rw [G.closed S h1 h4]; exact mem_univ k))
  suffices h : ∀ n : ℕ, 1 ≤ n → ∃ (S : Finset V) (i : V), S.card = n ∧ i ∈ S ∧ (∀ a ∈ S, G.x a = G.x e ∧ G.z a) ∧
      (∀ a ∈ S, a ≠ i → ∀ b, G.A a b → b ∈ S) ∧ ∑ j ∈ univ.filter (fun j => G.A i j ∧ j ∉ S), G.x j = G.x e by
    obtain ⟨S, _, h1, _⟩ := h (Fintype.card V + 1) (by omega)
    have := card_le_univ S; omega
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hne : ({e} : Finset V) ≠ univ := by intro h; have := congrArg card h; rw [card_univ, card_singleton] at this; omega
    obtain ⟨f, hf, e', he', hA⟩ := G.conn {e} (by simp) hne
    rw [mem_singleton.mp he'] at hA
    obtain ⟨h1, _, h3⟩ := G.lf e he f (G.symm _ _ hA)
    refine ⟨{e}, e, by simp, by simp, fun a ha => by rw [mem_singleton.mp ha]; exact ⟨rfl, hz⟩, fun a ha hc => absurd (mem_singleton.mp ha) hc, ?_⟩
    have : univ.filter (fun j => G.A e j ∧ j ∉ ({e} : Finset V)) = {f} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h; exact h1 j h.1
      · rintro rfl; exact ⟨G.symm _ _ hA, by simpa using hf⟩
    rw [this, sum_singleton]; exact h3.mp hz
  | succ n _ ih =>
    obtain ⟨S, i, h1, hi, h3, h4, h5⟩ := ih
    set N := univ.filter (fun j => G.A i j ∧ j ∉ S) with hN
    have mN : ∀ j, j ∈ N ↔ G.A i j ∧ j ∉ S := fun j => by simp [hN]
    have hKi := (h3 i hi).1
    have hne : N.Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty] at hc
      rw [hc, sum_empty] at h5; omega
    obtain ⟨g, hg⟩ := hne
    obtain ⟨hg1, hg2⟩ := (mN g).mp hg
    -- neighbours of an outer node inside `S`
    have inn : ∀ g, g ∉ S → ∀ b ∈ S, G.A g b → b = i := by
      intro g hg b hb hA
      by_contra hc
      exact hg (h4 b hb hc g (G.symm _ _ hA))
    by_cases hs : ∃ g' ∈ N, g' ≠ g
    · exfalso
      obtain ⟨g', hg', hne'⟩ := hs
      obtain ⟨hg1', hg2'⟩ := (mN g').mp hg'
      have h6 := add_sum_erase N G.x hg
      have h7 := add_sum_erase (N.erase g) G.x (mem_erase.mpr ⟨hne', hg'⟩)
      have h8 : 0 ≤ ∑ j ∈ (N.erase g).erase g', G.x j := sum_nonneg (fun j _ => by have := G.pos j; omega)
      have key : ∀ a, a ∈ N → G.x a < G.x e → ¬ G.HL a ∧ G.x e ≤ 2 * G.x a := by
        intro a ha hlt
        obtain ⟨a1, a2⟩ := (mN a).mp ha
        have hl : ¬ G.HL a := fun hl => by have := (G.lf a hl i (G.symm _ _ a1)).2.1; omega
        have := G.sub_le a hl {i} (fun j hj => by rw [mem_singleton.mp hj]; exact G.symm _ _ a1)
        rw [sum_singleton] at this
        exact ⟨hl, by omega⟩
      have p1 := G.pos g; have p2 := G.pos g'
      obtain ⟨l1, l2⟩ := key g hg (by omega)
      obtain ⟨l3, l4⟩ := key g' hg' (by omega)
      have h9 : (N.erase g).erase g' = ∅ := by
        by_contra hc
        obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hc
        have := single_le_sum (f := G.x) (fun j _ => by have := G.pos j; omega) hb
        have := G.pos b; omega
      have hNe : ∀ b ∈ N, b = g ∨ b = g' := by
        intro b hb
        by_contra hc
        push Not at hc
        have : b ∈ (N.erase g).erase g' := mem_erase.mpr ⟨hc.2, mem_erase.mpr ⟨hc.1, hb⟩⟩
        rw [h9] at this; simp at this
      -- both are leaves with equality
      have lea : ∀ a, a ∈ N → ¬ G.HL a → 2 * G.x a = G.x e → (∀ b, G.A a b → b = i) ∧ G.z a := by
        intro a ha hl h2a
        obtain ⟨a1, a2⟩ := (mN a).mp ha
        have q : ∀ b, G.A a b → b = i := by
          intro b hb
          by_contra hc
          have := G.sub_le a hl {i, b} (fun j hj => by
            rcases mem_insert.mp hj with rfl | hj
            · exact G.symm _ _ a1
            · rw [mem_singleton.mp hj]; exact hb)
          rw [sum_pair (Ne.symm hc)] at this
          have := G.pos b; omega
        refine ⟨q, (G.nl a hl).2.mpr ?_⟩
        have : univ.filter (fun j => G.A a j) = {i} := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨q j, fun h => by rw [h]; exact G.symm _ _ a1⟩
        rw [this, sum_singleton, hKi, h2a]
      obtain ⟨c1, c2⟩ := lea g hg l1 (by omega)
      obtain ⟨c3, c4⟩ := lea g' hg' l3 (by omega)
      refine allz (insert g (insert g' S)) ⟨g, by simp⟩ (fun a ha => ?_) (fun a ha b hb => ?_)
      · rcases mem_insert.mp ha with rfl | ha
        · exact c2
        rcases mem_insert.mp ha with rfl | ha
        · exact c4
        exact (h3 a ha).2
      · rw [mem_insert, mem_insert]
        rcases mem_insert.mp ha with rfl | ha
        · right; right; rw [c1 b hb]; exact hi
        rcases mem_insert.mp ha with rfl | ha
        · right; right; rw [c3 b hb]; exact hi
        by_cases hai : a = i
        · subst hai
          by_cases hbS : b ∈ S
          · exact Or.inr (Or.inr hbS)
          · rcases hNe b ((mN b).mpr ⟨hb, hbS⟩) with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (h4 a ha hai b hb))
    · push Not at hs
      have hNg : N = {g} := by ext j; rw [mem_singleton]; exact ⟨hs j, fun h => by rw [h]; exact hg⟩
      rw [hNg, sum_singleton] at h5
      have clo : ∀ a ∈ S, ∀ b, G.A a b → b ∈ insert g S := by
        intro a ha b hb
        rw [mem_insert]
        by_cases hai : a = i
        · subst hai
          by_cases hbS : b ∈ S
          · exact Or.inr hbS
          · exact Or.inl (hs b ((mN b).mpr ⟨hb, hbS⟩))
        · exact Or.inr (h4 a ha hai b hb)
      by_cases hl : G.HL g
      · exfalso
        obtain ⟨l1, _, l3⟩ := G.lf g hl i (G.symm _ _ hg1)
        refine allz (insert g S) ⟨g, by simp⟩ (fun a ha => ?_) (fun a ha b hb => ?_)
        · rcases mem_insert.mp ha with rfl | ha
          · exact l3.mpr (by rw [hKi, h5])
          · exact (h3 a ha).2
        · rcases mem_insert.mp ha with rfl | ha
          · rw [l1 b hb]; exact mem_insert_of_mem hi
          · exact clo a ha b hb
      · have hzg : G.z g := by by_contra hc; have := G.bd g hl hc; omega
        refine ⟨insert g S, g, by rw [card_insert_of_notMem hg2, h1], mem_insert_self _ _, fun a ha => ?_, fun a ha hag => ?_, ?_⟩
        · rcases mem_insert.mp ha with rfl | ha
          · exact ⟨h5, hzg⟩
          · exact h3 a ha
        · exact clo a ((mem_insert.mp ha).resolve_left hag)
        · have h6 := (G.nl g hl).2.mp hzg
          have h7 : univ.filter (fun j => G.A g j) = insert i (univ.filter (fun j => G.A g j ∧ j ∉ insert g S)) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
            constructor
            · intro hj
              by_cases hjS : j ∈ S
              · exact Or.inl (inn g hg2 j hjS hj)
              · exact Or.inr ⟨hj, fun h => G.irr g (by rw [h] at hj; exact hj), hjS⟩
            · rintro (rfl | hj)
              · exact G.symm _ _ hg1
              · exact hj.1
          rw [h7, sum_insert (by simp [hi]), hKi, h5] at h6
          linarith

/-- **With slack only at the heavy leaf of value four, there are at most four nodes.** -/
theorem card_of_four {e : V} (he : G.HL e) (h4 : G.x e = 4) (hlt : ¬ G.z e) (hz : ∀ i, i ≠ e → G.z i) (hn : 5 ≤ Fintype.card V) : False := by
  have big : ∀ S : Finset V, S.card ≤ 4 → S ≠ univ := by rintro S h rfl; rw [card_univ] at h; omega
  obtain ⟨f, hf, e', he', hA⟩ := G.conn {e} (by simp) (big _ (by simp))
  rw [mem_singleton.mp he'] at hA
  have hfe : f ≠ e := by simpa using hf
  obtain ⟨e1, e2, e3⟩ := G.lf e he f (G.symm _ _ hA)
  have hf3 : G.x f ≤ 3 := by
    have : G.x f ≠ G.x e := fun h => hlt (e3.mpr h)
    omega
  have card2 : ∀ a b : V, ({a, b} : Finset V).card ≤ 2 := fun a b => card_le_two
  have hlf : ¬ G.HL f := by
    intro hl
    have := G.closed {e, f} ⟨e, by simp⟩ (fun i hi j hj => by
      rcases mem_insert.mp hi with rfl | hi
      · rw [e1 j hj]; simp
      · rw [mem_singleton] at hi; subst hi; rw [(G.lf i hl e hA).1 j hj]; simp)
    exact big _ (by have := card2 e f; omega) this
  have ef := (G.nl f hlf).2.mp (hz f hfe)
  have tw : ∀ i, ¬ G.HL i → ∀ T : Finset V, (∀ j ∈ T, G.A i j) → ∑ j ∈ T, G.x j ≤ 2 * G.x i := G.sub_le
  -- the third node
  obtain ⟨g, hg, j, hj, hgA⟩ := G.conn {e, f} ⟨e, by simp⟩ (big _ (by have := card2 e f; omega))
  simp only [mem_insert, mem_singleton, not_or] at hg hj
  have hgf : G.A g f := by
    rcases hj with rfl | rfl
    · exact absurd (e1 g (G.symm _ _ hgA)) hg.2
    · exact hgA
  have pg := G.pos g
  have t1 := tw f hlf {e, g} (fun j hj => by
    rcases mem_insert.mp hj with rfl | hj
    · exact hA
    · rw [mem_singleton.mp hj]; exact G.symm _ _ hgf)
  rw [sum_pair (Ne.symm hg.1), h4] at t1
  have hlg : ¬ G.HL g := fun hl => by have := (G.lf g hl f hgf).2.1; omega
  have t2 := tw g hlg {f} (fun j hj => by rw [mem_singleton.mp hj]; exact hgf)
  rw [sum_singleton] at t2
  have xf : G.x f = 3 := by omega
  have xg : G.x g = 2 := by omega
  -- the fourth node
  obtain ⟨h, hh, j, hj, hhA⟩ := G.conn {e, f, g} ⟨e, by simp⟩ (big _ (by have := card_le_three (a := e) (b := f) (c := g); omega))
  simp only [mem_insert, mem_singleton, not_or] at hh hj
  have ph := G.pos h
  have noF : ∀ p, p ≠ e → p ≠ g → ¬ G.A f p := by
    intro p h1 h3 hp
    have := tw f hlf {e, g, p} (fun j hj => by
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      exacts [hA, G.symm _ _ hgf, hp])
    rw [sum_insert (by simp [Ne.symm hg.1, Ne.symm h1]), sum_pair (Ne.symm h3), h4, xg, xf] at this
    have := G.pos p; omega
  have hhg : G.A h g := by
    rcases hj with rfl | rfl | rfl
    · exact absurd (e1 h (G.symm _ _ hhA)) hh.2.1
    · exact absurd (G.symm _ _ hhA) (noF h hh.1 hh.2.2)
    · exact hhA
  have t3 := tw g hlg {f, h} (fun j hj => by
    rcases mem_insert.mp hj with rfl | hj
    · exact hgf
    · rw [mem_singleton.mp hj]; exact G.symm _ _ hhg)
  rw [sum_pair (Ne.symm hh.2.1), xf, xg] at t3
  have xh : G.x h = 1 := by omega
  have hlh : ¬ G.HL h := fun hl => by have := (G.lf h hl g hhg).2.1; omega
  -- the fifth node
  obtain ⟨p, hp, j, hj, hpA⟩ := G.conn {e, f, g, h} ⟨e, by simp⟩ (big _ card_le_four)
  simp only [mem_insert, mem_singleton, not_or] at hp hj
  have pp := G.pos p
  rcases hj with rfl | rfl | rfl | rfl
  · exact hp.2.1 (e1 p (G.symm _ _ hpA))
  · exact noF p hp.1 hp.2.2.1 (G.symm _ _ hpA)
  · have := tw j hlg {f, h, p} (fun k hk => by
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      exacts [hgf, G.symm _ _ hhg, G.symm _ _ hpA])
    rw [sum_insert (by simp [Ne.symm hh.2.1, Ne.symm hp.2.1]), sum_pair (Ne.symm hp.2.2.2), xf, xg, xh] at this
    omega
  · have := tw j hlh {g, p} (fun k hk => by
      rcases mem_insert.mp hk with rfl | hk
      · exact hhg
      · rw [mem_singleton.mp hk]; exact G.symm _ _ hpA)
    rw [sum_pair (Ne.symm hp.2.2.1), xg, xh] at this
    omega

end Gr
end L93Hvy

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

/-- Joined nodes. -/
def Adj (M : CoxeterMatrix B) (i j : B) : Prop := i ≠ j ∧ M i j ≠ 2

theorem Adj.symm' {i j : B} (h : Adj M i j) : Adj M j i := ⟨h.1.symm, by rw [M.symmetric]; exact h.2⟩

/-- One end of an edge with label four is a leaf. -/
theorem leaf_end (cs : CoxeterSystem M W) (hconn : ∀ S : Finset B, S.Nonempty → S ≠ Finset.univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, Adj M i j) (hn : 5 ≤ Fintype.card B) {u v : B} (h : M u v = 4) :
    (∀ j, Adj M u j → j = v) ∨ (∀ j, Adj M v j → j = u) := by
  have huv : u ≠ v := by rintro rfl; rw [M.diagonal] at h; norm_num at h
  have hv : M v u = 4 := by rw [M.symmetric]; exact h
  have ad : ∀ {i j : B}, Adj M i j → (F25.coxeterGraph M).Adj i j := fun h => F25.Glue.coxeterGraph_adj_iff.mpr h
  have auv : Adj M u v := ⟨huv, by rw [h]; norm_num⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨x, hx, hxv⟩, ⟨y, hy, hyu⟩⟩ := hc
  have hxu : x ≠ u := hx.1.symm
  have hyv : y ≠ v := hy.1.symm
  have hxy : x ≠ y := by
    rintro rfl
    exact F25.TVGraph.triangle_false cs (ad hx.symm') (ad auv) (ad hy.symm')
  obtain ⟨p, hp, j, hj, hA⟩ := hconn {x, u, v, y} ⟨x, by simp⟩ (by
    intro he
    have := congrArg Finset.card he
    rw [Finset.card_univ] at this
    have := Finset.card_le_four (a := x) (b := u) (c := v) (d := y); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hj
  obtain ⟨p1, p2, p3, p4⟩ := hp
  rcases hj with rfl | rfl | rfl | rfl
  · exact F25.TVGraph.heavyChain_false cs (ad hA) (ad hx.symm') h.ge (ad hy) p2 p3 p4 hxv hxy hyu.symm
  · exact F25.TVGraph.heavyBranch_false cs (ad hA) (ad hx.symm') h.ge p1 p3 hxv
  · exact F25.TVGraph.heavyBranch_false cs (ad hA) (ad hy.symm') hv.ge p4 p2 hyu
  · exact F25.TVGraph.heavyChain_false cs (ad hA) (ad hy.symm') hv.ge (ad hx) p3 p2 p1 hyu hxy.symm hxv.symm

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)
include m

theorem cor_real (i j : B) : (Φ.cor (Pi.single i 1) j : ℝ) * s i = 2 * s j * Bf (α i) (α j) := by
  have h1 := cor_form m (Φ.simple_mem i) (Pi.single j 1)
  rw [val_single] at h1
  simp only [qf, sv_single, map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self, mul_one] at h1
  have hs := m.pos i
  have : s i * ((Φ.cor (Pi.single i 1) j : ℝ) * s i - 2 * s j * Bf (α i) (α j)) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left hs.ne'
  linarith

theorem cor_prod (i j : B) : (Φ.cor (Pi.single i 1) j : ℝ) * Φ.cor (Pi.single j 1) i = 4 * (Bf (α i) (α j)) ^ 2 := by
  have h1 := cor_real m i j
  have h2 := cor_real m j i
  rw [F16.Glue.geometricForm_comm (M := M) (α j) (α i)] at h2
  have hi := m.pos i; have hj := m.pos j
  have : (s i * s j) * ((Φ.cor (Pi.single i 1) j : ℝ) * Φ.cor (Pi.single j 1) i - 4 * (Bf (α i) (α j)) ^ 2) = 0 := by
    have e : (s i * s j) * ((Φ.cor (Pi.single i 1) j : ℝ) * Φ.cor (Pi.single j 1) i) = (Φ.cor (Pi.single i 1) j * s i) * (Φ.cor (Pi.single j 1) i * s j) := by ring
    rw [mul_sub, e, h1, h2]; ring
  have := (mul_eq_zero.mp this).resolve_left (mul_pos hi hj).ne'
  linarith

/-- The entries for the labels. -/
theorem entries (I : Irr Φ) {i j : B} (hij : i ≠ j) :
    (M i j = 2 → Φ.cor (Pi.single i 1) j = 0) ∧ (M i j = 3 → Φ.cor (Pi.single i 1) j = -1) ∧
    (M i j = 4 → (Φ.cor (Pi.single i 1) j = -1 ∧ Φ.cor (Pi.single j 1) i = -2) ∨ (Φ.cor (Pi.single i 1) j = -2 ∧ Φ.cor (Pi.single j 1) i = -1)) := by
  have h1 := I.off i j hij
  have h2 := I.off j i hij.symm
  have hp := cor_prod m i j
  have hr := cor_real m i j
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot] at hp hr
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at hr
    norm_num at hr
    rcases hr with h3 | h3
    · exact_mod_cast h3
    · exact absurd h3 (m.pos i).ne'
  · rw [h] at hp
    norm_num [Real.cos_pi_div_three] at hp
    have h3 : Φ.cor (Pi.single i 1) j * Φ.cor (Pi.single j 1) i = 1 := by exact_mod_cast hp
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h3 with h4 | h4 <;> omega
  · rw [h] at hp
    have h5 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h6 : 4 * (-Real.cos (Real.pi / ((4 : ℕ) : ℝ))) ^ 2 = 2 := by
      push_cast; rw [Real.cos_pi_div_four]; nlinarith
    rw [h6] at hp
    have h3 : Φ.cor (Pi.single i 1) j * Φ.cor (Pi.single j 1) i = 2 := by exact_mod_cast hp
    generalize Φ.cor (Pi.single i 1) j = a at *
    generalize Φ.cor (Pi.single j 1) i = b at *
    have ha : -2 ≤ a := by by_contra hc; nlinarith [show b ≤ -1 by by_contra h; have : b = 0 := by omega
                                                                   rw [this] at h3; norm_num at h3]
    have : a = 0 ∨ a = -1 ∨ a = -2 := by omega
    rcases this with rfl | rfl | rfl
    · norm_num at h3
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩

/-- **A label four and rank at least five: all marks are at most two.** -/
theorem marks_le_two (I : Irr Φ) (hle : ∀ i j, M i j ≤ 4) (hpos : ∀ i j, M i j ≠ 0) (hn : 5 ≤ Fintype.card B) {u₀ v₀ : B} (h4 : M u₀ v₀ = 4)
    {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) : ∀ i, mk i ≤ 2 := by
  set θ : B → ℤ := fun i => (mk i : ℤ) with hθ
  let c (i j : B) : ℤ := Φ.cor (Pi.single i 1) j
  let v (i : B) : ℤ := val (Φ.cor (Pi.single i 1)) θ
  let w (i : B) : ℤ := Φ.cor θ i
  have hlab : ∀ {i j}, Adj M i j → M i j = 3 ∨ M i j = 4 := fun {i j} h => by
    have := M.off_diagonal i j h.1; have := h.2; have := hle i j; have := hpos i j; omega
  have hcadj : ∀ {i j : B}, i ≠ j → ¬ Adj M i j → c i j = 0 := fun {i j} hij h => (entries m I hij).1 (by by_contra h2; exact h ⟨hij, h2⟩)
  have hconn : ∀ S : Finset B, S.Nonempty → S ≠ Finset.univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, Adj M i j := by
    intro S h1 h2
    obtain ⟨i, hi, j, hj, hA⟩ := I.conn S h1 h2
    refine ⟨i, hi, j, hj, ?_⟩
    by_contra hc
    have hij : i ≠ j := by rintro rfl; exact hi hj
    have : c i j = 0 := hcadj hij hc
    change c i j < 0 at hA; omega
  have hlf : ∀ {u v : B}, M u v = 4 → (∀ j, Adj M u j → j = v) ∨ (∀ j, Adj M v j → j = u) := fun h => leaf_end cs hconn hn h
  have cii : ∀ i, c i i = 2 := fun i => by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hv0 : ∀ i, 0 ≤ v i := by
    intro i
    by_contra hc
    have h1 := hmax _ (Φ.refl_mem _ (Φ.simple_mem i) θ hm) i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    change θ i - v i ≤ θ i at h1; omega
  have hvw : ∀ i, 0 ≤ w i ∧ (w i = 0 ↔ v i = 0) := by
    intro i
    have h1 := cor_form m (Φ.simple_mem i) θ
    have h2 := cor_form m hm (Pi.single i 1)
    rw [val_single, qf_comm s θ (Pi.single i 1)] at h2
    rw [← h1] at h2
    have p1 := qf_pos m (Φ.simple_mem i)
    have p2 := qf_pos m hm
    have h3 : (w i : ℝ) * qf M s θ θ = (v i : ℝ) * qf M s (Pi.single i 1) (Pi.single i 1) := h2
    have h4 : (0 : ℝ) ≤ v i := by exact_mod_cast hv0 i
    refine ⟨?_, ?_, ?_⟩
    · have : (0 : ℝ) ≤ w i := by
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg h4 p1.le, mul_neg_of_neg_of_pos hc p2]
      exact_mod_cast this
    · intro h; rw [h] at h3; push_cast at h3; rw [zero_mul] at h3
      exact_mod_cast (mul_eq_zero.mp h3.symm).resolve_right p1.ne'
    · intro h; rw [h] at h3; push_cast at h3; rw [zero_mul] at h3
      exact_mod_cast (mul_eq_zero.mp h3).resolve_right p2.ne'
  have hsum : ∑ i, (mk i : ℤ) * w i = 2 := Φ.cor_self θ hm
  have hterm : ∀ i, (mk i : ℤ) * w i ≤ 2 := fun i => by
    rw [← hsum]; exact Finset.single_le_sum (f := fun i => (mk i : ℤ) * w i) (fun j _ => mul_nonneg (by positivity) (hvw j).1) (Finset.mem_univ i)
  have hbd : ∀ i, v i ≠ 0 → mk i ≤ 2 := by
    intro i hi
    have h1 := (hvw i).1
    have h2 : w i ≠ 0 := fun h => hi ((hvw i).2.mp h)
    have h3 := hterm i
    have : (mk i : ℤ) ≤ 2 := by nlinarith [show (1 : ℤ) ≤ w i by omega, show (0 : ℤ) ≤ mk i by positivity]
    exact_mod_cast this
  have vexp : ∀ i, v i = 2 * mk i + ∑ j ∈ Finset.univ.filter (fun j => Adj M i j), c i j * mk j := by
    intro i
    have h1 : v i = ∑ j, c i j * mk j := by change val _ _ = _; rw [val_lin]; exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cii]
    congr 1
    symm
    refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1.symm, Finset.mem_univ j⟩) (fun j hj hj' => ?_)
    rw [hcadj (Finset.ne_of_mem_erase hj).symm (fun h => hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)), zero_mul]
  let HL (i : B) : Prop := ∃ j, M i j = 4 ∧ ∀ j', Adj M i j' → j' = j
  let LL (i : B) : Prop := ∃ j, M i j = 4 ∧ (∀ j', Adj M i j' → j' = j) ∧ c j i = -2
  have adj4 : ∀ {i j : B}, M i j = 4 → Adj M i j := fun {i j} h => ⟨by rintro rfl; rw [M.diagonal] at h; norm_num at h, by rw [h]; norm_num⟩
  have LH : ∀ i, LL i → HL i := fun i ⟨j, h1, h2, _⟩ => ⟨j, h1, h2⟩
  let x (i : B) : ℤ := if LL i then 2 * mk i else mk i
  have xge : ∀ i, (mk i : ℤ) ≤ x i := fun i => by
    have : (0 : ℤ) ≤ mk i := by positivity
    change _ ≤ ite _ _ _; split_ifs <;> omega
  -- a plain node
  have hnl : ∀ i, ¬ HL i → ∑ j ∈ Finset.univ.filter (fun j => Adj M i j), x j = 2 * x i - v i := by
    intro i hi
    have hxi : x i = mk i := ite_eq_right (fun h => hi (LH i h))
    rw [hxi, vexp i]
    have : ∑ j ∈ Finset.univ.filter (fun j => Adj M i j), x j = - ∑ j ∈ Finset.univ.filter (fun j => Adj M i j), c i j * mk j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hA := (Finset.mem_filter.mp hj).2
      rcases hlab hA with h3 | h3
      · have h5 : c i j = -1 := (entries m I hA.1).2.1 h3
        have h6 : ¬ LL j := by
          rintro ⟨j', h7, h8, _⟩
          rw [← h8 i hA.symm', M.symmetric, h3] at h7; norm_num at h7
        rw [h5]; change ite _ _ _ = _; rw [ite_eq_right h6]; ring
      · have h7 : ∀ j', Adj M j j' → j' = i := (hlf h3).resolve_left (fun h => hi ⟨j, h3, h⟩)
        rcases (entries m I hA.1).2.2 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · have h8 : ¬ LL j := by
            rintro ⟨j', _, h9, h10⟩
            rw [← h9 i hA.symm'] at h10
            change c i j = -1 at h5; omega
          change _ = -(c i j * _); change c i j = -1 at h5
          rw [h5]; change ite _ _ _ = _; rw [ite_eq_right h8]; ring
        · have h8 : LL j := ⟨i, by rw [M.symmetric]; exact h3, h7, h5⟩
          change _ = -(c i j * _); change c i j = -2 at h5
          rw [h5]; change ite _ _ _ = _; rw [ite_eq_left h8]; ring
    rw [this]; ring
  -- a heavy leaf
  have hll : ∀ i, HL i → ∀ j, Adj M i j → (∀ j', Adj M i j' → j' = j) ∧ x j ≤ x i ∧ (v i = 0 ↔ x j = x i) := by
    rintro i ⟨j₀, h1, h2⟩ j hA
    obtain rfl := h2 j hA
    have hnj : ¬ HL j := by
      rintro ⟨i', _, h3⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hconn {i, j} ⟨i, by simp⟩ (by
        intro he; have := congrArg Finset.card he; rw [Finset.card_univ] at this
        have := Finset.card_le_two (a := i) (b := j); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      rcases hb with rfl | rfl
      · exact ha.2 (h2 a hab.symm')
      · exact ha.1 ((h3 a hab.symm').trans (h3 i hA.symm').symm)
    have hxj : x j = mk j := ite_eq_right (fun h => hnj (LH j h))
    have hvi : v i = 2 * mk i + c i j * mk j := by
      rw [vexp i]
      have : Finset.univ.filter (fun j => Adj M i j) = {j} := by
        ext a; rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h2 a h.2, fun h => by rw [h]; exact ⟨Finset.mem_univ j, hA⟩⟩
      rw [this, Finset.sum_singleton]
    have hv := hv0 i
    refine ⟨h2, ?_⟩
    rcases (entries m I hA.1).2.2 h1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have hxi : x i = 2 * mk i := ite_eq_left ⟨j, h1, h2, h6⟩
      change c i j = -1 at h5
      rw [h5] at hvi; rw [hxj, hxi]
      constructor
      · omega
      · omega
    · have hxi : x i = mk i := ite_eq_right (by
        rintro ⟨j', _, h7, h8⟩
        rw [← h7 j hA] at h8
        change c j i = -1 at h6; omega)
      change c i j = -2 at h5
      rw [h5] at hvi; rw [hxj, hxi]
      constructor
      · omega
      · omega
  let G : L93Hvy.Gr B :=
    { A := Adj M
      dec := fun _ _ => Classical.dec _
      symm := fun _ _ h => h.symm'
      irr := fun i h => h.1 rfl
      conn := hconn
      x := x
      pos := fun i => by have := xge i; have := hmp i; omega
      z := fun i => v i = 0
      HL := HL
      nl := fun i hi => by
        have h1 := hnl i hi
        have h2 := hv0 i
        have h3 : ∀ inst : DecidablePred (fun j => Adj M i j), ∑ j ∈ @Finset.filter _ (fun j => Adj M i j) inst Finset.univ, x j = 2 * x i - v i := fun inst => by
          rw [← h1]; congr
        rw [h3]; exact ⟨by omega, by omega⟩
      lf := hll
      nz := by
        by_contra! hc
        rw [Finset.sum_eq_zero (fun i _ => by rw [(hvw i).2.mpr (hc i), mul_zero])] at hsum
        norm_num at hsum
      bd := fun i hi hz => by
        have hxi : x i = mk i := ite_eq_right (fun h => hi (LH i h))
        rw [hxi]; exact_mod_cast hbd i hz }
  obtain ⟨e, he⟩ : ∃ e, HL e := by
    rcases hlf h4 with h | h
    · exact ⟨u₀, v₀, h4, h⟩
    · exact ⟨v₀, u₀, by rw [M.symmetric]; exact h4, h⟩
  have hmx : ∀ i, x i ≤ x e := G.max_leaf he
  suffices h : x e ≤ 2 by
    intro i
    have h1 := xge i; have h2 := hmx i
    exact_mod_cast (by omega : (mk i : ℤ) ≤ 2)
  by_cases hz : v e = 0
  · exact G.le_two_of_z he hz (by omega)
  · have h5 := hbd e hz
    have h6 := hmp e
    by_cases hL : LL e
    · have hxe : x e = 2 * mk e := ite_eq_left hL
      by_cases h7 : mk e = 1
      · rw [hxe, h7]; norm_num
      · exfalso
        have h8 : mk e = 2 := by omega
        have h9 : ∀ i, i ≠ e → v i = 0 := by
          intro i hi
          have a1 := Finset.add_sum_erase Finset.univ (fun i => (mk i : ℤ) * w i) (Finset.mem_univ e)
          have a2 := Finset.single_le_sum (f := fun i => (mk i : ℤ) * w i) (fun j _ => mul_nonneg (by positivity) (hvw j).1) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          beta_reduce at a1 a2
          rw [hsum, h8] at a1
          have a3 := (hvw e).1
          have a4 : w e ≠ 0 := fun h => hz ((hvw e).2.mp h)
          have a5 : (mk i : ℤ) * w i ≤ 0 := by push_cast at a1; omega
          have a6 := (hvw i).1
          have a7 := hmp i
          have a8 : w i = 0 := by nlinarith [show (1 : ℤ) ≤ mk i by omega]
          exact (hvw i).2.mp a8
        exact G.card_of_four he (by change x e = 4; rw [hxe, h8]; norm_num) hz h9 hn
    · have hxe : x e = mk e := ite_eq_right hL
      rw [hxe]; exact_mod_cast h5

end

/-- **The product form for every irreducible system.** -/
theorem product_form (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M) {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) : PF cs μ X := by
  by_cases hd : Module.finrank ℝ X ≤ 2
  · exact HXP53AAux.factor_low cs hμ hX hd
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by
    rw [← Module.finrank_finsupp_self (R := ℝ) (ι := B)]; exact Submodule.finrank_le X
  by_cases hn : Fintype.card B ≤ 4
  · exact pf_big hirr (by omega) hμ hX (by omega)
  have hn5 : 5 ≤ Fintype.card B := by omega
  obtain ⟨s, Φ, m⟩ := exists_model cs (P53G.high_rank cs hirr hn5)
  have I := irr_of_model m hirr
  obtain ⟨mk, h1, h2, h3⟩ := highest I
  by_cases h4 : ∀ i, mk i ≤ 2
  · exact roots_of_le_two m I h1 h2 h3 h4 hμ hX
  push Not at h4
  obtain ⟨i₀, hi₀⟩ := h4
  have hle4 := P53D.labels_le_four cs hirr hn5
  have hpos : ∀ i j, M i j ≠ 0 := by
    intro i j h
    have hp := orderOf_pos (cs.simple i * cs.simple j)
    rw [F16.Glue.orderOf_simple_mul_simple, h] at hp
    exact lt_irrefl _ hp
  have hlab : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3 := by
    intro i j
    have h5 : M i j ≠ 4 := fun h => by have := marks_le_two m I hle4 hpos hn5 h h1 h2 h3 i₀; omega
    have := hle4 i j; have := hpos i j; omega
  exact pf_all m hirr I (sl_of_labels m hirr hlab) (by omega) h1 h2 h3 ⟨i₀, by omega⟩ hμ hX

end L93Glue

namespace L93PROD
open F1 F16

/-- The exponents of all flats at the same time. -/
def EXPO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      (∃ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ) ∧
      ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
        ∃ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b

def UNIT_L93PROD : Prop :=
  P1T53R.FACT53 ∧ (P1BLC.THM53D ∧ P1H12.H12 ∧ P1T53R.FACT53) ∧ EXPO ∧ P1T63.UNIT_P1T63

end L93PROD

open private HXP1K57BAux.exists_mobius from Library.Steps.P1k57

theorem L93PROD.fact53 : P1T53R.FACT53 := by
  intro B W _ _ M _ _ _ cs hirr μ hμ X hX
  exact L93Glue.product_form cs hirr hμ hX

theorem L93PROD.unitProof_L93PROD : L93PROD.UNIT_L93PROD := by
  classical
  refine ⟨L93PROD.fact53, P1T53R.unitProof_P1T53R L93PROD.fact53, ?_, P1T63.unitProof_P1T63⟩
  intro B W _ _ M _ _ _ cs hir
  refine ⟨HXP1K57BAux.exists_mobius cs, fun μ hμ => ?_⟩
  have h (X : Submodule ℝ (B →₀ ℝ)) : ∃ e : Fin (Module.finrank ℝ X) → ℕ, P2T1.IsFlat cs X →
      ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ X), (t - (e i : ℤ)) := by
    by_cases hX : P2T1.IsFlat cs X
    · obtain ⟨e, he⟩ := L93PROD.fact53 B W M cs hir μ hμ X hX
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => (hX h).elim⟩
  choose b hb using h
  exact ⟨b, fun X hX t => hb X hX t⟩

