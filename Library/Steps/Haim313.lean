/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Hmc410
public import Library.Steps.Jv134
public import Library.Steps.Nfpos

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HAIM313
open Finset DC13
open scoped Classical

/-- the parking functions on `N` letters with entries `0, .., N - 1` -/
noncomputable def PF (N : ℕ) : Finset (Fin N → Fin N) :=
  univ.filter fun f => ∀ u ≤ N, u ≤ (univ.filter fun i => (f i : ℕ) < u).card

/-- `z` is the class of a polynomial in which every monomial has the degree `d` in the variables `x_(j,1), .., x_(j,N)`
(`j = 0`: the `X_i`; `j = 1`: the `Y_i`). The degree in the other variables is ignored. -/
def OfDegree (N : ℕ) (j : Fin 2) (d : ℕ) (z : DC N) : Prop :=
  ∃ p : Pol N, Ideal.Quotient.mk (coinvI N) p = z ∧ ∀ m ∈ p.support, ∑ i, m (j, i) = d

end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section ring
variable {N : ℕ}

theorem pact1_X (τ : Equiv.Perm (Fin N)) (j : Fin 2) (i : Fin N) :
    pact (1 : Matrix (Fin 2) (Fin 2) ℂ) τ (MvPolynomial.X (j, i)) = MvPolynomial.X (j, τ i) := by
  rw [pact_X]; fin_cases j <;> simp [Matrix.one_apply]

/-- the class of `X_i` -/
noncomputable def xc (i : Fin N) : DC N := Ideal.Quotient.mk (coinvI N) (MvPolynomial.X (0, i))
/-- the class of `Y_i` -/
noncomputable def yc (i : Fin N) : DC N := Ideal.Quotient.mk (coinvI N) (MvPolynomial.X (1, i))

theorem psum_zero (b c : ℕ) (h : 0 < b + c) : ∑ m : Fin N, xc m ^ c * yc m ^ b = 0 := by
  have h1 : (∑ m : Fin N, (MvPolynomial.X (0, m) : Pol N) ^ c * MvPolynomial.X (1, m) ^ b) ∈ coinvI N := by
    refine Ideal.subset_span ⟨fun τ => ?_, ?_⟩
    · rw [map_sum]
      simp only [map_mul, map_pow, pact1_X]
      exact Equiv.sum_comp τ (fun m => (MvPolynomial.X (0, m) : Pol N) ^ c * MvPolynomial.X (1, m) ^ b)
    · rw [map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      simp only [map_mul, map_pow, MvPolynomial.constantCoeff_X]
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · rw [zero_pow (by omega : b ≠ 0), mul_zero]
      · rw [zero_pow hc.ne', zero_mul]
  have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
  rw [map_sum] at h2
  simp only [map_mul, map_pow] at h2
  exact h2

/-- the power sums vanish, with any polynomial in the `x`-variable as a factor. -/
theorem psum_poly (b c : ℕ) (h : 0 < b + c) (Q : Polynomial (DC N)) :
    ∑ m : Fin N, xc m ^ c * yc m ^ b * Q.eval (xc m) = 0 := by
  simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun n _ => ?_
  have h1 := psum_zero (N := N) b (c + n) (by omega)
  calc _ = Q.coeff n * ∑ m : Fin N, xc m ^ (c + n) * yc m ^ b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; rw [pow_add]; ring
    _ = 0 := by rw [h1, mul_zero]

theorem esum_succ {ι B : Type*} [DecidableEq ι] [CommRing B] (y : ι → B) (T : Finset ι) (m : ι) (hm : m ∈ T) (s : ℕ) :
    ∑ S ∈ (T.powersetCard (s + 1)).filter (fun S => m ∈ S), ∏ j ∈ S, y j =
      y m * (∑ S ∈ T.powersetCard s, ∏ j ∈ S, y j - ∑ S ∈ (T.powersetCard s).filter (fun S => m ∈ S), ∏ j ∈ S, y j) := by
  have h : ∑ S ∈ T.powersetCard s, ∏ j ∈ S, y j - ∑ S ∈ (T.powersetCard s).filter (fun S => m ∈ S), ∏ j ∈ S, y j =
      ∑ S ∈ (T.powersetCard s).filter (fun S => ¬ m ∈ S), ∏ j ∈ S, y j := by
    rw [← Finset.sum_filter_add_sum_filter_not (T.powersetCard s) (fun S => m ∈ S)]; ring
  rw [h, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => S.erase m) (fun S => insert m S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS ⊢
    refine ⟨⟨(erase_subset _ _).trans hS.1.1, ?_⟩, notMem_erase _ _⟩
    rw [card_erase_of_mem hS.2, hS.1.2]; rfl
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS ⊢
    refine ⟨⟨insert_subset hm hS.1.1, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem hS.2, hS.1.2]
  · intro S hS; exact insert_erase (mem_filter.mp hS).2
  · intro S hS; exact erase_insert (mem_filter.mp hS).2
  · intro S hS; exact (mul_prod_erase S y (mem_filter.mp hS).2).symm

theorem rel_base (L : Finset (Fin N)) (b : ℕ) :
    ∑ m ∈ Lᶜ, (∏ l ∈ L, (xc m - xc l)) * yc m ^ (b + 1) = 0 := by
  have h := psum_poly (N := N) (b + 1) 0 (by omega) (∏ l ∈ L, (Polynomial.X - Polynomial.C (xc l)))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, pow_zero, one_mul] at h
  rw [← Finset.sum_add_sum_compl L] at h
  have h0 : ∑ m ∈ L, yc m ^ (b + 1) * ∏ l ∈ L, (xc m - xc l) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [Finset.prod_eq_zero hm (sub_self _), mul_zero]
  rw [h0, zero_add] at h
  rw [← h]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem rel_aux (L : Finset (Fin N)) (s : ℕ) : ∀ b : ℕ,
    ∑ m ∈ Lᶜ, (∏ l ∈ L, (xc m - xc l)) * yc m ^ b *
      ∑ S ∈ (Lᶜ.powersetCard (s + 1)).filter (fun S => m ∈ S), ∏ j ∈ S, yc j = 0 := by
  induction s with
  | zero =>
    intro b
    rw [← rel_base L b]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [esum_succ yc _ m hm 0]
    have h1 : (Lᶜ.powersetCard 0).filter (fun S => m ∈ S) = ∅ := by
      ext S; simp only [powersetCard_zero, mem_filter, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact absurd h (notMem_empty _)
    rw [h1, powersetCard_zero, sum_singleton, prod_empty, sum_empty]; ring
  | succ s ih =>
    intro b
    have h : ∀ m ∈ Lᶜ, (∏ l ∈ L, (xc m - xc l)) * yc m ^ b *
        ∑ S ∈ (Lᶜ.powersetCard (s + 1 + 1)).filter (fun S => m ∈ S), ∏ j ∈ S, yc j =
        (∑ S ∈ Lᶜ.powersetCard (s + 1), ∏ j ∈ S, yc j) * ((∏ l ∈ L, (xc m - xc l)) * yc m ^ (b + 1)) -
        (∏ l ∈ L, (xc m - xc l)) * yc m ^ (b + 1) *
          ∑ S ∈ (Lᶜ.powersetCard (s + 1)).filter (fun S => m ∈ S), ∏ j ∈ S, yc j := by
      intro m hm
      rw [esum_succ yc _ m hm (s + 1)]; ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, rel_base, ih (b + 1)]; ring

/-- the relation (R). -/
theorem rel (L : Finset (Fin N)) (s : ℕ) (hs : 0 < s) :
    ∑ S ∈ Lᶜ.powersetCard s, (∏ j ∈ S, yc j) * ∑ m ∈ S, ∏ l ∈ L, (xc m - xc l) = 0 := by
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [← rel_aux L s 0]
  simp only [Finset.mul_sum, pow_zero, mul_one]
  rw [Finset.sum_comm' (t' := Lᶜ) (s' := fun m => (Lᶜ.powersetCard (s + 1)).filter (fun S => m ∈ S))]
  · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun S _ => mul_comm _ _
  · intro S m
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, (mem_powersetCard.mp h.1).1 h.2⟩, fun h => ⟨h.1.1, h.1.2⟩⟩

end ring

section window
variable {N : ℕ}

/-- the height of a letter `k` with exponent `a k`; the root is `none` -/
def wo (a : Fin N → ℕ) : Option (Fin N) → ℤ
  | none => -((N : ℤ) + 1)
  | some k => ((N : ℤ) + 1) * (a k : ℤ) - ((k : ℕ) + 1 : ℤ)

theorem wo_ge (a : Fin N → ℕ) (k : Fin N) : -(N : ℤ) ≤ wo a (some k) := by
  have h1 := k.isLt
  have h2 : (0 : ℤ) ≤ ((N : ℤ) + 1) * (a k : ℤ) := by positivity
  simp only [wo]; omega

theorem wo_none (a : Fin N → ℕ) (k : Fin N) : wo a none < wo a (some k) := by
  have := wo_ge a k
  have h : wo a none = -((N : ℤ) + 1) := rfl
  rw [h]; omega

theorem wo_pos (a : Fin N → ℕ) (k : Fin N) (h : 1 ≤ a k) : 0 < wo a (some k) := by
  have h1 := k.isLt
  have h2 : ((N : ℤ) + 1) * 1 ≤ ((N : ℤ) + 1) * (a k : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
  simp only [wo]; omega

theorem wo_neg (a : Fin N → ℕ) (k : Fin N) (h : a k = 0) : wo a (some k) < 0 := by
  simp only [wo, h]; push_cast; have := k.isLt; omega

theorem wo_exp (a : Fin N → ℕ) (k : Fin N) (h : 0 < wo a (some k)) : 1 ≤ a k := by
  by_contra h1
  have := wo_neg a k (by omega)
  omega

/-- two heights with the same residue that are closer than `N + 1` are equal -/
theorem res_eq {n x y s t : ℤ} (hn : 0 < n) (hx : x = n * s + y) (h1 : x - y < n * (t + 1)) (h2 : n * (t - 1) < x - y) :
    s = t := by
  have h3 : n * s < n * (t + 1) := by linarith
  have h4 : n * (t - 1) < n * s := by linarith
  have h5 := lt_of_mul_lt_mul_left h3 hn.le
  have h6 := lt_of_mul_lt_mul_left h4 hn.le
  omega

theorem wo_inj (a : Fin N → ℕ) : Function.Injective (wo a) := by
  intro l l' h
  rcases l with _ | k <;> rcases l' with _ | k'
  · rfl
  · exact absurd h (wo_none a k').ne
  · exact absurd h (wo_none a k).ne'
  · have h1 := k.isLt
    have h2 := k'.isLt
    simp only [wo] at h
    have h3 : (a k : ℤ) - a k' = 0 := by
      refine res_eq (n := (N : ℤ) + 1) (x := (k : ℤ)) (y := (k' : ℤ)) (by positivity) (by linarith) ?_ ?_
      · linarith [show ((k : ℕ) : ℤ) < N by exact_mod_cast h1, show (0 : ℤ) ≤ ((k' : ℕ) : ℤ) by positivity]
      · linarith [show ((k' : ℕ) : ℤ) < N by exact_mod_cast h2, show (0 : ℤ) ≤ ((k : ℕ) : ℤ) by positivity]
    have h4 : (a k : ℤ) = a k' := by omega
    rw [h4] at h
    congr 1; apply Fin.ext; omega

/-- the measure of the induction -/
def nu (a : Fin N → ℕ) : ℤ := ∑ k, (wo a (some k)) ^ 2

theorem nu_nonneg (a : Fin N → ℕ) : 0 ≤ nu a := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- the exponent of each other term has a smaller measure. -/
theorem nu_lt (a : Fin N → ℕ) (i : Fin N) (hi : 1 ≤ a i) (S A : Finset (Fin N))
    (hA : A = univ.filter fun k => wo a (some i) ≤ wo a (some k))
    (hS : ∀ k ∈ S, k ∉ A → wo a (some k) < wo a (some i) - ((N : ℤ) + 1)) (hc : S.card = A.card) (hne : S ≠ A) :
    nu (fun k => a k - (if k ∈ A then 1 else 0) + (if k ∈ S then 1 else 0)) < nu a := by
  set b : Fin N → ℕ := fun k => a k - (if k ∈ A then 1 else 0) + (if k ∈ S then 1 else 0) with hb
  set c := wo a (some i) with hcdef
  set n : ℤ := (N : ℤ) + 1 with hn
  have hn0 : 0 < n := by positivity
  let δ : Fin N → ℤ := fun k => (if k ∈ S then 1 else 0) - (if k ∈ A then 1 else 0)
  have hw : ∀ k, wo b (some k) = wo a (some k) + n * δ k := by
    intro k
    have h1 : k ∈ A → 1 ≤ a k := fun h => wo_exp a k (by
      have h2 := wo_pos a i hi
      rw [hA] at h; have := (mem_filter.mp h).2; omega)
    have h2 : ((b k : ℕ) : ℤ) = (a k : ℤ) + δ k := by
      simp only [hb, δ]
      by_cases hk : k ∈ A
      · have := h1 hk
        simp only [hk, ite_true]; split_ifs <;> push_cast <;> omega
      · simp only [hk, ite_false]; split_ifs <;> push_cast <;> omega
    simp only [wo, h2]; ring
  have hδ : ∑ k, δ k = 0 := by
    simp only [δ, Finset.sum_sub_distrib]
    simp [hc]
  have key : ∀ k, (wo b (some k)) ^ 2 - (wo a (some k)) ^ 2 ≤ n * (2 * c - n) * δ k := by
    intro k
    rw [hw k]
    by_cases hk : k ∈ A <;> by_cases hk' : k ∈ S <;> simp only [δ, hk, hk', ite_true, ite_false]
    · simp
    · have h1 : c ≤ wo a (some k) := by rw [hA] at hk; exact (mem_filter.mp hk).2
      nlinarith
    · have h1 := hS k hk' hk
      nlinarith
    · simp
  have hex : ∃ k, k ∈ S ∧ k ∉ A := by
    by_contra h
    push Not at h
    exact hne (Finset.eq_of_subset_of_card_le h hc.ge)
  obtain ⟨k0, hk0, hk0'⟩ := hex
  have hstrict : (wo b (some k0)) ^ 2 - (wo a (some k0)) ^ 2 < n * (2 * c - n) * δ k0 := by
    rw [hw k0]
    simp only [δ, hk0, hk0', ite_true, ite_false]
    have h1 := hS k0 hk0 hk0'
    nlinarith
  have hsum : ∑ k, ((wo b (some k)) ^ 2 - (wo a (some k)) ^ 2) < ∑ k, n * (2 * c - n) * δ k :=
    Finset.sum_lt_sum (fun k _ => key k) ⟨k0, mem_univ _, hstrict⟩
  rw [← Finset.mul_sum, hδ, mul_zero, Finset.sum_sub_distrib] at hsum
  unfold nu; linarith

end window
end HAIM313

namespace HAIM313
open Finset
open scoped Classical

section span
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- `R/J` is spanned over `ℂ` by at most `n` elements -/
def Sp (J : Ideal R) (n : ℕ) : Prop :=
  ∃ s : Finset R, s.card ≤ n ∧ ∀ r : R, ∃ t ∈ Submodule.span ℂ (s : Set R), r - t ∈ J

theorem Sp_mono {J J' : Ideal R} {n : ℕ} (h : J ≤ J') (hS : Sp J n) : Sp J' n := by
  obtain ⟨s, h1, h2⟩ := hS
  exact ⟨s, h1, fun r => (h2 r).imp fun t ht => ⟨ht.1, h ht.2⟩⟩

/-- `dim R/J ≤ dim R/(J + u) + dim R/(J + v)` for `u v ∈ J` -/
theorem Sp_mul {J : Ideal R} {u v : R} {n m : ℕ} (hu : Sp (J ⊔ Ideal.span {u}) n) (hv : Sp (J ⊔ Ideal.span {v}) m)
    (h : u * v ∈ J) : Sp J (n + m) := by
  obtain ⟨s1, c1, h1⟩ := hu
  obtain ⟨s2, c2, h2⟩ := hv
  refine ⟨s1 ∪ s2.image (fun z => u * z), (card_union_le _ _).trans (Nat.add_le_add c1 (card_image_le.trans c2)), fun r => ?_⟩
  obtain ⟨t1, ht1, hr1⟩ := h1 r
  obtain ⟨j1, hj1, z1, hz1, e1⟩ := Submodule.mem_sup.mp hr1
  obtain ⟨r1, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
  obtain ⟨t2, ht2, hr2⟩ := h2 r1
  obtain ⟨j2, hj2, z2, hz2, e2⟩ := Submodule.mem_sup.mp hr2
  obtain ⟨r2, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
  refine ⟨t1 + u * t2, ?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.span_mono (by push_cast; exact Set.subset_union_left) ht1) ?_
    have h3 : u * t2 ∈ (Submodule.span ℂ (s2 : Set R)).map (LinearMap.mulLeft ℂ u) := ⟨t2, ht2, rfl⟩
    rw [Submodule.map_span] at h3
    refine Submodule.span_mono ?_ h3
    push_cast; exact Set.subset_union_right
  · have e : r - (t1 + u * t2) = j1 + u * j2 + r2 * (u * v) := by linear_combination -e1 - u * e2
    rw [e]
    exact J.add_mem (J.add_mem hj1 (J.mul_mem_left _ hj2)) (J.mul_mem_left _ h)

theorem Sp_prod {ι : Type*} (T : Finset ι) (u : ι → R) (n : ι → ℕ) : ∀ (J : Ideal R),
    (∀ l ∈ T, Sp (J ⊔ Ideal.span {u l}) (n l)) → ∏ l ∈ T, u l ∈ J → Sp J (∑ l ∈ T, n l) := by
  induction T using Finset.induction_on with
  | empty =>
    intro J _ h
    rw [prod_empty] at h
    exact ⟨∅, by simp, fun r => ⟨0, Submodule.zero_mem _, by simpa using J.mul_mem_left r h⟩⟩
  | insert l T hl ih =>
    intro J h1 h2
    rw [prod_insert hl] at h2
    rw [sum_insert hl]
    refine Sp_mul (h1 l (mem_insert_self _ _)) (ih _ (fun l' hl' => ?_) ?_) h2
    · exact Sp_mono (sup_le_sup_right le_sup_left _) (h1 l' (mem_insert_of_mem hl'))
    · exact (le_sup_right : _ ≤ J ⊔ _) (Ideal.mem_span_singleton_self _)

/-- a letter, or `0` at the root -/
def xo {ι : Type*} (x : ι → R) : Option ι → R
  | none => 0
  | some k => x k

variable {ι : Type*} [Fintype ι]

/-- the window of length `M` below the height of `i` -/
noncomputable def Lg (w : Option ι → ℤ) (M : ℤ) (i : ι) : Finset (Option ι) :=
  univ.filter fun l => w (some i) - M < w l ∧ w l < w (some i)

/-- the ring of the window relations has dimension at most the product of the window sizes. -/
theorem Sp_window (w : Option ι → ℤ) (M : ℤ) (hw : Function.Injective w) (hr : ∀ k, w none < w (some k)) (x : ι → R) :
    ∀ (n : ℕ) (Λ : Finset ι), Λ.card = n → (∀ k ∈ Λ, ∀ k', w (some k') < w (some k) → k' ∈ Λ) →
    ∀ (J : Ideal R) (m : ι → ℕ), (∀ k ∈ Λ, 0 < m k) → (∀ r : R, ∃ t ∈ Algebra.adjoin ℂ (x '' (Λ : Set ι)), r - t ∈ J) →
    (∀ i ∈ Λ, ∑ k ∈ Λ.filter (fun k => w (some i) ≤ w (some k)), (m k : R) * ∏ l ∈ Lg w M i, (x k - xo x l) ∈ J) →
    Sp J (∏ i ∈ Λ, (Lg w M i).card) := by
  intro n
  induction n with
  | zero =>
    intro Λ hc _ J m _ hg _
    rw [card_eq_zero] at hc
    subst hc
    refine ⟨{1}, by simp, fun r => ?_⟩
    obtain ⟨t, ht, h⟩ := hg r
    refine ⟨t, ?_, h⟩
    simp only [coe_empty, Set.image_empty, Algebra.adjoin_empty] at ht
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp ht
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | succ n ih =>
    intro Λ hc hd J m hm hg hrel
    obtain ⟨j, hj, hmax⟩ := Λ.exists_max_image (fun k => w (some k)) (card_pos.mp (by omega))
    have hinj : ∀ {k k' : ι}, w (some k) = w (some k') → k = k' := fun h => Option.some_injective _ (hw h)
    -- the relation of the highest letter
    have hf : Λ.filter (fun k => w (some j) ≤ w (some k)) = {j} := by
      ext k; simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hinj (le_antisymm (hmax k h.1) h.2), fun h => by rw [h]; exact ⟨hj, le_refl _⟩⟩
    have hp : ∏ l ∈ Lg w M j, (x j - xo x l) ∈ J := by
      have h1 := hrel j hj
      rw [hf, sum_singleton] at h1
      have h2 := J.mul_mem_left (algebraMap ℂ R ((m j : ℂ)⁻¹)) h1
      rw [← mul_assoc, ← map_natCast (algebraMap ℂ R), ← map_mul,
        inv_mul_cancel₀ (by exact_mod_cast (hm j hj).ne'), map_one, one_mul] at h2
      exact h2
    rw [← Finset.mul_prod_erase Λ _ hj, ← smul_eq_mul, ← Finset.sum_const]
    refine Sp_prod _ _ _ J (fun l hl => ?_) hp
    have hl' := (mem_filter.mp hl).2
    set J' := J ⊔ Ideal.span {x j - xo x l} with hJ'
    have hJ1 : J ≤ J' := le_sup_left
    have hJ2 : x j - xo x l ∈ J' := (le_sup_right : _ ≤ J') (Ideal.mem_span_singleton_self _)
    have hlin : ∀ p, l = some p → p ∈ Λ.erase j := by
      rintro p rfl
      refine mem_erase.mpr ⟨fun h => ?_, hd j hj p hl'.2⟩
      rw [h] at hl'; exact absurd hl'.2 (lt_irrefl _)
    refine ih (Λ.erase j) (by rw [card_erase_of_mem hj, hc]; rfl) ?_ J' (fun k => m k + if some k = l then m j else 0) ?_ ?_ ?_
    · intro k hk k' hk'
      refine mem_erase.mpr ⟨fun h => ?_, hd k (mem_of_mem_erase hk) k' hk'⟩
      rw [h] at hk'; exact absurd hk' (not_lt.mpr (hmax k (mem_of_mem_erase hk)))
    · intro k hk; have := hm k (mem_of_mem_erase hk); omega
    · -- the smaller ring is still generated
      intro r
      obtain ⟨t, ht, h⟩ := hg r
      have key : ∀ t ∈ Algebra.adjoin ℂ (x '' (Λ : Set ι)),
          ∃ t' ∈ Algebra.adjoin ℂ (x '' ((Λ.erase j : Finset ι) : Set ι)), t - t' ∈ J' := by
        intro t ht
        induction ht using Algebra.adjoin_induction with
        | mem z hz =>
          obtain ⟨k, hk, rfl⟩ := hz
          by_cases hkj : k = j
          · rw [hkj]
            refine ⟨xo x l, ?_, hJ2⟩
            rcases l with _ | p
            · exact Subalgebra.zero_mem _
            · exact Algebra.subset_adjoin ⟨p, hlin p rfl, rfl⟩
          · exact ⟨x k, Algebra.subset_adjoin ⟨k, mem_erase.mpr ⟨hkj, hk⟩, rfl⟩, by simp⟩
        | algebraMap c => exact ⟨algebraMap ℂ R c, Subalgebra.algebraMap_mem _ _, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨a', ha', ha''⟩ := ha
          obtain ⟨b', hb', hb''⟩ := hb
          exact ⟨a' + b', Subalgebra.add_mem _ ha' hb', by rw [add_sub_add_comm]; exact J'.add_mem ha'' hb''⟩
        | mul a b _ _ ha hb =>
          obtain ⟨a', ha', ha''⟩ := ha
          obtain ⟨b', hb', hb''⟩ := hb
          refine ⟨a' * b', Subalgebra.mul_mem _ ha' hb', ?_⟩
          have e : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
          rw [e]; exact J'.add_mem (J'.mul_mem_left _ hb'') (J'.mul_mem_left _ ha'')
      obtain ⟨t', ht', h'⟩ := key t ht
      exact ⟨t', ht', by rw [← sub_add_sub_cancel r t t']; exact J'.add_mem (hJ1 h) h'⟩
    · -- the relations with the joined weights
      intro i hi
      have hiΛ := mem_of_mem_erase hi
      have hij := hmax i hiΛ
      have h1 := hJ1 (hrel i hiΛ)
      set q : R → R := fun z => ∏ l ∈ Lg w M i, (z - xo x l) with hq
      have hins : Λ.filter (fun k => w (some i) ≤ w (some k)) =
          insert j ((Λ.erase j).filter fun k => w (some i) ≤ w (some k)) := by
        ext k; simp only [mem_filter, mem_insert, mem_erase]
        by_cases hkj : k = j
        · subst hkj; simp [hj, hij]
        · simp [hkj]
      have hnot : j ∉ (Λ.erase j).filter fun k => w (some i) ≤ w (some k) := by simp
      rw [hins, sum_insert hnot] at h1
      -- `q (x j)` and `q (xo l)` agree modulo `J'`
      have hqq : q (x j) - q (xo x l) ∈ J' := by
        rw [← Ideal.Quotient.eq] at hJ2 ⊢
        simp only [hq, map_prod, map_sub, hJ2]
      have h2 : ∑ k ∈ (Λ.erase j).filter (fun k => w (some i) ≤ w (some k)), (((if some k = l then m j else 0 : ℕ) : R)) * q (x k)
          = (m j : R) * q (xo x l) := by
        by_cases hcase : ∃ p, l = some p ∧ w (some i) ≤ w (some p)
        · obtain ⟨p, rfl, hp1⟩ := hcase
          rw [Finset.sum_eq_single p]
          · simp [xo]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (mem_filter.mpr ⟨hlin p rfl, hp1⟩) h
        · have hlL : l ∈ Lg w M i := by
            refine mem_filter.mpr ⟨mem_univ _, by linarith [hl'.1], ?_⟩
            rcases l with _ | p
            · exact hr i
            · push Not at hcase; exact hcase p rfl
          have h3 : q (xo x l) = 0 := prod_eq_zero hlL (sub_self _)
          rw [h3, mul_zero]
          refine Finset.sum_eq_zero fun k hk => ?_
          have : ¬ some k = l := fun h => hcase ⟨k, h.symm, (mem_filter.mp hk).2⟩
          simp [this]
      have h4 : ∑ k ∈ (Λ.erase j).filter (fun k => w (some i) ≤ w (some k)),
          ((m k + if some k = l then m j else 0 : ℕ) : R) * q (x k) =
          ((m j : R) * q (x j) + ∑ k ∈ (Λ.erase j).filter (fun k => w (some i) ≤ w (some k)), (m k : R) * q (x k))
            - (m j : R) * (q (x j) - q (xo x l)) := by
        have h5 : ∀ k ∈ (Λ.erase j).filter (fun k => w (some i) ≤ w (some k)),
            ((m k + if some k = l then m j else 0 : ℕ) : R) * q (x k) =
            (m k : R) * q (x k) + (((if some k = l then m j else 0 : ℕ) : R)) * q (x k) := by
          intro k _; push_cast; ring
        rw [Finset.sum_congr rfl h5, Finset.sum_add_distrib, h2]; ring
      change ∑ k ∈ (Λ.erase j).filter (fun k => w (some i) ≤ w (some k)),
          ((m k + if some k = l then m j else 0 : ℕ) : R) * q (x k) ∈ J'
      rw [h4]
      exact J'.sub_mem h1 (J'.mul_mem_left _ hqq)

end span
end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section count
variable {N : ℕ}

/-- the number of letters and root below `l` -/
noncomputable def rk (a : Fin N → ℕ) (l : Option (Fin N)) : ℕ := (univ.filter fun l' => wo a l' < wo a l).card

theorem rk_lt {a : Fin N → ℕ} {l l' : Option (Fin N)} (h : wo a l < wo a l') : rk a l < rk a l' := by
  refine card_lt_card ⟨fun z hz => ?_, fun h' => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans h
  · have h1 := h' (mem_filter.mpr ⟨mem_univ l, h⟩)
    exact absurd (mem_filter.mp h1).2 (lt_irrefl _)

theorem rk_lt_iff {a : Fin N → ℕ} {l l' : Option (Fin N)} : rk a l < rk a l' ↔ wo a l < wo a l' := by
  refine ⟨fun h => ?_, rk_lt⟩
  by_contra h1
  rcases (not_lt.mp h1).lt_or_eq with h2 | h2
  · exact absurd (rk_lt h2) (not_lt.mpr h.le)
  · unfold rk at h; rw [h2] at h; exact absurd h (lt_irrefl _)

theorem rk_inj (a : Fin N → ℕ) : Function.Injective (rk a) := by
  intro l l' h
  apply wo_inj a
  rcases lt_trichotomy (wo a l) (wo a l') with h1 | h1 | h1
  · exact absurd (rk_lt h1) (by omega)
  · exact h1
  · exact absurd (rk_lt h1) (by omega)

theorem rk_none (a : Fin N → ℕ) : rk a none = 0 := by
  unfold rk
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro (_ | k) _
  · exact lt_irrefl _
  · exact not_lt.mpr (wo_none a k).le

theorem rk_bound (a : Fin N → ℕ) (l : Option (Fin N)) : rk a l < N + 1 := by
  have h : rk a l < (univ : Finset (Option (Fin N))).card := by
    refine card_lt_card ⟨subset_univ _, fun h => ?_⟩
    exact absurd (mem_filter.mp (h (mem_univ l))).2 (lt_irrefl _)
  simpa using h

theorem rk_surj (a : Fin N → ℕ) (v : ℕ) (hv : v < N + 1) : ∃ l, rk a l = v := by
  let f : Option (Fin N) → Fin (N + 1) := fun l => ⟨rk a l, rk_bound a l⟩
  have hf : Function.Injective f := fun l l' h => rk_inj a (congrArg Fin.val h)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
  obtain ⟨l, hl⟩ := hb.2 ⟨v, hv⟩
  exact ⟨l, congrArg Fin.val hl⟩

/-- the ranks of the parents form a parking function -/
theorem tree_pf (a : Fin N → ℕ) (p : Fin N → Option (Fin N)) (hp : ∀ i, p i ∈ Lg (wo a) ((N : ℤ) + 1) i) :
    (∀ i, rk a (p i) < N) ∧ ∀ u ≤ N, u ≤ (univ.filter fun i => rk a (p i) < u).card := by
  have h1 : ∀ i, rk a (p i) < rk a (some i) := fun i => rk_lt (mem_filter.mp (hp i)).2.2
  refine ⟨fun i => by have := h1 i; have := rk_bound a (some i); omega, fun u hu => ?_⟩
  have h2 : (Icc 1 u).card ≤ (univ.filter fun i => rk a (p i) < u).card := by
    refine card_le_card_of_surjOn (fun i => rk a (some i)) ?_
    intro v hv
    rw [mem_coe, mem_Icc] at hv
    obtain ⟨l, hl⟩ := rk_surj a v (by omega)
    rcases l with _ | i
    · rw [rk_none] at hl; omega
    · exact ⟨i, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by have := h1 i; omega⟩), hl⟩
  simpa using h2

/-- the height of a letter is fixed by the height of its parent -/
theorem same_height (a a' : Fin N → ℕ) (i : Fin N) (c : ℤ) (h1 : wo a (some i) - ((N : ℤ) + 1) < c) (h2 : c < wo a (some i))
    (h3 : wo a' (some i) - ((N : ℤ) + 1) < c) (h4 : c < wo a' (some i)) : a i = a' i := by
  have h5 : (a i : ℤ) - a' i = 0 := by
    refine res_eq (n := (N : ℤ) + 1) (x := wo a (some i)) (y := wo a' (some i)) (by positivity) ?_ ?_ ?_
    · simp only [wo]; ring
    · linarith
    · linarith
  omega

/-- the parking function fixes the exponents and the parents -/
theorem tree_inj (a a' : Fin N → ℕ) (p p' : Fin N → Option (Fin N)) (hp : ∀ i, p i ∈ Lg (wo a) ((N : ℤ) + 1) i)
    (hp' : ∀ i, p' i ∈ Lg (wo a') ((N : ℤ) + 1) i) (h : ∀ i, rk a (p i) = rk a' (p' i)) : a = a' ∧ p = p' := by
  have hw := fun i => (mem_filter.mp (hp i)).2
  have hw' := fun i => (mem_filter.mp (hp' i)).2
  have step : ∀ i, p i = p' i ∧ wo a (p i) = wo a' (p' i) → a i = a' i := by
    intro i hi
    exact same_height a a' i (wo a (p i)) (hw i).1 (hw i).2 (by rw [hi.2]; exact (hw' i).1) (by rw [hi.2]; exact (hw' i).2)
  have hs : ∀ i, a i = a' i → wo a (some i) = wo a' (some i) := by
    intro i hi; simp only [wo, hi]
  have key : ∀ ρ : ℕ, ∀ l l', rk a l = ρ → rk a' l' = ρ → l = l' ∧ wo a l = wo a' l' := by
    intro ρ
    induction ρ using Nat.strong_induction_on with
    | _ ρ ih =>
      intro l l' hl hl'
      rcases Nat.eq_zero_or_pos ρ with h0 | h0
      · have e1 : l = none := rk_inj a (by rw [hl, rk_none, h0])
        have e2 : l' = none := rk_inj a' (by rw [hl', rk_none, h0])
        rw [e1, e2]; exact ⟨rfl, rfl⟩
      · rcases l with _ | i
        · rw [rk_none] at hl; omega
        rcases l' with _ | i'
        · rw [rk_none] at hl'; omega
        have r1 : rk a (p i) < ρ := by rw [← hl]; exact rk_lt (hw i).2
        have r2 : rk a' (p' i') < ρ := by rw [← hl']; exact rk_lt (hw' i').2
        have q1 : wo a (some i) = wo a' (some i) := hs i (step i (ih _ r1 _ _ rfl (h i).symm))
        have q2 : wo a (some i') = wo a' (some i') := hs i' (step i' (ih _ r2 _ _ (h i') rfl))
        -- the rank of `i` for `a'` is at least `ρ`
        have t1 : ¬ rk a' (some i) < ρ := by
          intro hlt
          obtain ⟨l1, hl1⟩ := rk_surj a (rk a' (some i)) (rk_bound a' _)
          have := (ih _ hlt l1 (some i) hl1 rfl).1
          rw [this, hl] at hl1; omega
        have t2 : ¬ rk a (some i') < ρ := by
          intro hlt
          obtain ⟨l1, hl1⟩ := rk_surj a' (rk a (some i')) (rk_bound a _)
          have := (ih _ hlt (some i') l1 rfl hl1).1
          rw [← this, hl'] at hl1; omega
        have t3 : wo a' (some i') ≤ wo a' (some i) := by
          by_contra h3
          exact t1 (by rw [← hl']; exact rk_lt (not_le.mp h3))
        have t4 : wo a (some i) ≤ wo a (some i') := by
          by_contra h3
          exact t2 (by rw [← hl]; exact rk_lt (not_le.mp h3))
        have t5 : wo a (some i) = wo a (some i') := by omega
        exact ⟨wo_inj a t5, by omega⟩
  have h1 : ∀ i, p i = p' i ∧ wo a (p i) = wo a' (p' i) := fun i => key _ _ _ rfl (h i).symm
  exact ⟨funext fun i => step i (h1 i), funext fun i => (h1 i).1⟩

end count

section spanning
variable {N : ℕ}

/-- polynomials in the `x`-variables, in the ring -/
noncomputable def psi (N : ℕ) : MvPolynomial (Fin N) ℂ →ₐ[ℂ] DC N := MvPolynomial.aeval xc

noncomputable def ymon (a : Fin N → ℕ) : DC N := ∏ k, yc k ^ a k

/-- `R_i(a)` -/
noncomputable def Rp (a : Fin N → ℕ) (i : Fin N) : MvPolynomial (Fin N) ℂ :=
  ∑ k ∈ univ.filter (fun k => wo a (some i) ≤ wo a (some k)),
    ∏ l ∈ Lg (wo a) ((N : ℤ) + 1) i, (MvPolynomial.X k - xo MvPolynomial.X l)

theorem psi_X (k : Fin N) : psi N (MvPolynomial.X k) = xc k := by simp [psi]

/-- `R_i(a) y^a` is a sum of terms with smaller measure -/
theorem lower (a : Fin N → ℕ) (i : Fin N) (U : Submodule ℂ (DC N))
    (hU : ∀ b, nu b < nu a → ∀ g, psi N g * ymon b ∈ U) (g : MvPolynomial (Fin N) ℂ) :
    psi N (g * Rp a i) * ymon a ∈ U := by
  rcases Nat.eq_zero_or_pos (a i) with h0 | h0
  · -- level zero: the relation holds in the ring
    have hneg := wo_neg a i h0
    have hL : Lg (wo a) ((N : ℤ) + 1) i = insertNone (univ.filter fun k => wo a (some k) < wo a (some i)) := by
      ext l
      rcases l with _ | k
      · simp only [Lg, mem_filter, mem_univ, true_and, none_mem_insertNone, iff_true]
        exact ⟨by change _ < -((N : ℤ) + 1); omega, wo_none a i⟩
      · simp only [Lg, mem_filter, mem_univ, true_and, some_mem_insertNone]
        exact ⟨fun h => h.2, fun h => ⟨by have := wo_ge a k; omega, h⟩⟩
    have h1 : psi N (Rp a i) = 0 := by
      have h2 := psum_poly (N := N) 0 1 (by omega)
        (∏ l ∈ univ.filter (fun k => wo a (some k) < wo a (some i)), (Polynomial.X - Polynomial.C (xc l)))
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, pow_zero, pow_one,
        mul_one] at h2
      rw [← h2]
      unfold Rp
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hL, prod_insertNone]
      split_ifs with hk
      · rw [map_mul, map_prod]
        simp only [xo, map_sub, sub_zero, psi_X]
      · have h3 : ∏ l ∈ univ.filter (fun k => wo a (some k) < wo a (some i)), (xc k - xc l) = 0 :=
          prod_eq_zero (i := k) (mem_filter.mpr ⟨mem_univ _, not_le.mp hk⟩) (sub_self _)
        rw [h3, mul_zero]
    rw [map_mul, h1, mul_zero, zero_mul]; exact U.zero_mem
  · -- level at least one
    have hpos := wo_pos a i h0
    set A : Finset (Fin N) := univ.filter (fun k => wo a (some i) ≤ wo a (some k)) with hA
    set L' : Finset (Fin N) := univ.filter (fun k => some k ∈ Lg (wo a) ((N : ℤ) + 1) i) with hL'
    have hL : Lg (wo a) ((N : ℤ) + 1) i = L'.map Function.Embedding.some := by
      ext l
      rcases l with _ | k
      · simp only [Lg, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.some_apply, reduceCtorEq, and_false,
          exists_false, iff_false]
        rintro ⟨h1, _⟩
        change _ < -((N : ℤ) + 1) at h1; omega
      · simp [hL']
    have hq : ∀ k, ∏ l ∈ Lg (wo a) ((N : ℤ) + 1) i, ((MvPolynomial.X k : MvPolynomial (Fin N) ℂ) - xo MvPolynomial.X l) =
        ∏ l ∈ L', (MvPolynomial.X k - MvPolynomial.X l) := by
      intro k; rw [hL, prod_map]; rfl
    have hiA : i ∈ A := mem_filter.mpr ⟨mem_univ _, le_refl _⟩
    have hAL : A ⊆ L'ᶜ := by
      intro k hk
      rw [mem_compl]; intro h
      have h1 := (mem_filter.mp (mem_filter.mp h).2).2.2
      exact absurd h1 (not_lt.mpr (mem_filter.mp hk).2)
    let b : Finset (Fin N) → Fin N → ℕ := fun S k => a k - (if k ∈ A then 1 else 0) + (if k ∈ S then 1 else 0)
    have hmon : ∀ S, ymon (b S) = ymon (fun k => a k - (if k ∈ A then 1 else 0)) * ∏ j ∈ S, yc j := by
      intro S
      unfold ymon
      simp only [b, pow_add, Finset.prod_mul_distrib]
      congr 1
      simp [pow_ite, Finset.prod_ite_mem]
    have hbA : b A = a := by
      funext k
      simp only [b]
      by_cases hk : k ∈ A
      · have : 1 ≤ a k := wo_exp a k (lt_of_lt_of_le hpos (mem_filter.mp hk).2)
        simp only [hk, ite_true]; omega
      · simp [hk]
    have hr := rel L' A.card (card_pos.mpr ⟨i, hiA⟩)
    have hr2 : ∑ S ∈ L'ᶜ.powersetCard A.card,
        psi N (g * ∑ m ∈ S, ∏ l ∈ L', (MvPolynomial.X m - MvPolynomial.X l)) * ymon (b S) = 0 := by
      have h1 : ∀ S ∈ L'ᶜ.powersetCard A.card,
          psi N (g * ∑ m ∈ S, ∏ l ∈ L', (MvPolynomial.X m - MvPolynomial.X l)) * ymon (b S) =
          (psi N g * ymon (fun k => a k - (if k ∈ A then 1 else 0))) *
            ((∏ j ∈ S, yc j) * ∑ m ∈ S, ∏ l ∈ L', (xc m - xc l)) := by
        intro S _
        rw [hmon S]
        simp only [map_mul, map_sum, map_prod, map_sub, psi_X]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hr, mul_zero]
    have hAmem : A ∈ L'ᶜ.powersetCard A.card := mem_powersetCard.mpr ⟨hAL, rfl⟩
    rw [← Finset.add_sum_erase _ _ hAmem, hbA] at hr2
    have hlead : psi N (g * Rp a i) * ymon a =
        psi N (g * ∑ m ∈ A, ∏ l ∈ L', (MvPolynomial.X m - MvPolynomial.X l)) * ymon a := by
      unfold Rp; rw [Finset.sum_congr rfl fun k _ => hq k]
    rw [hlead, eq_neg_of_add_eq_zero_left hr2]
    refine U.neg_mem (U.sum_mem fun S hS => ?_)
    obtain ⟨hne, hS1⟩ := mem_erase.mp hS
    obtain ⟨hS2, hS3⟩ := mem_powersetCard.mp hS1
    refine hU _ (nu_lt a i h0 S A hA (fun k hk hkA => ?_) hS3 hne) _
    have h2 := mem_compl.mp (hS2 hk)
    have h3 : wo a (some k) < wo a (some i) := by
      by_contra h; exact hkA (mem_filter.mpr ⟨mem_univ _, not_lt.mp h⟩)
    have h4 : wo a (some k) ≤ wo a (some i) - ((N : ℤ) + 1) := by
      by_contra h
      exact h2 (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, not_le.mp h, h3⟩⟩)
    refine lt_of_le_of_ne h4 fun h => ?_
    have k1 := k.isLt
    have k2 := i.isLt
    simp only [wo] at h
    have h5 : (a k : ℤ) - a i + 1 = 0 := by
      refine res_eq (n := (N : ℤ) + 1) (x := (k : ℤ)) (y := (i : ℤ)) (by positivity) (by linarith) ?_ ?_
      · linarith [show ((k : ℕ) : ℤ) < N by exact_mod_cast k1, show (0 : ℤ) ≤ ((i : ℕ) : ℤ) by positivity]
      · linarith [show ((i : ℕ) : ℤ) < N by exact_mod_cast k2, show (0 : ℤ) ≤ ((k : ℕ) : ℤ) by positivity]
    have h6 : (a k : ℤ) = a i - 1 := by omega
    rw [h6] at h
    have h7 : k = i := Fin.ext (by have : ((k : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by linarith
                                   exact_mod_cast this)
    rw [h7] at h6; omega

end spanning
end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section bound
variable {N : ℕ}

/-- few polynomials span modulo the relations `R_i(a)` -/
theorem Sp_exp (a : Fin N → ℕ) :
    Sp (Ideal.span (Set.range (Rp a))) (∏ i, (Lg (wo a) ((N : ℤ) + 1) i).card) := by
  have h := Sp_window (R := MvPolynomial (Fin N) ℂ) (wo a) ((N : ℤ) + 1) (wo_inj a) (wo_none a) MvPolynomial.X
    N univ (by simp) (fun _ _ k' _ => mem_univ k') (Ideal.span (Set.range (Rp a))) (fun _ => 1) (fun _ _ => Nat.one_pos)
    (fun r => ⟨r, by
      rw [coe_univ, Set.image_univ, MvPolynomial.adjoin_range_X]; exact Algebra.mem_top, by simp⟩)
    (fun i _ => by
      have h1 : Rp a i ∈ Ideal.span (Set.range (Rp a)) := Ideal.subset_span ⟨i, rfl⟩
      unfold Rp at h1 ⊢
      simpa only [Nat.cast_one, one_mul] using h1)
  exact h

/-- the ring is spanned by the chosen families, one for each exponent `a` -/
theorem span_all (s : (Fin N → ℕ) → Finset (MvPolynomial (Fin N) ℂ))
    (hs : ∀ a, ∀ r, ∃ t ∈ Submodule.span ℂ (s a : Set (MvPolynomial (Fin N) ℂ)), r - t ∈ Ideal.span (Set.range (Rp a))) :
    ∀ a g, psi N g * ymon a ∈
      Submodule.span ℂ (Set.range fun z : (Σ a, s a) => psi N (z.2 : MvPolynomial (Fin N) ℂ) * ymon z.1) := by
  set U := Submodule.span ℂ (Set.range fun z : (Σ a, s a) => psi N (z.2 : MvPolynomial (Fin N) ℂ) * ymon z.1) with hU
  have key : ∀ n : ℕ, ∀ a, (nu a).toNat = n → ∀ g, psi N g * ymon a ∈ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha g
      have hlow : ∀ b, nu b < nu a → ∀ g, psi N g * ymon b ∈ U := by
        intro b hb g
        refine ih (nu b).toNat ?_ b rfl g
        have := nu_nonneg b; omega
      obtain ⟨t, ht, hr⟩ := hs a g
      have h1 : ∀ t ∈ Submodule.span ℂ (s a : Set (MvPolynomial (Fin N) ℂ)), psi N t * ymon a ∈ U := by
        intro t ht
        induction ht using Submodule.span_induction with
        | mem z hz => exact Submodule.subset_span ⟨⟨a, ⟨z, hz⟩⟩, rfl⟩
        | zero => rw [map_zero, zero_mul]; exact U.zero_mem
        | add x y _ _ hx hy => rw [map_add, add_mul]; exact U.add_mem hx hy
        | smul c x _ hx => rw [map_smul, smul_mul_assoc]; exact U.smul_mem c hx
      have h2 : ∀ j ∈ Ideal.span (Set.range (Rp a)), ∀ h, psi N (h * j) * ymon a ∈ U := by
        intro j hj
        induction hj using Submodule.span_induction with
        | mem z hz => obtain ⟨i, rfl⟩ := hz; exact fun h => lower a i U hlow h
        | zero => intro h; rw [mul_zero, map_zero, zero_mul]; exact U.zero_mem
        | add x y _ _ hx hy => intro h; rw [mul_add, map_add, add_mul]; exact U.add_mem (hx h) (hy h)
        | smul c x _ hx => intro h; rw [smul_eq_mul, ← mul_assoc]; exact hx (h * c)
      have h3 := h2 _ hr 1
      rw [one_mul, map_sub, sub_mul] at h3
      have h4 := U.add_mem h3 (h1 t ht)
      rwa [sub_add_cancel] at h4
  exact fun a g => key _ a rfl g

/-- each class is a combination of the `g(x) y^a` -/
theorem mem_of_mon (U : Submodule ℂ (DC N)) (hU : ∀ a g, psi N g * ymon a ∈ U) (z : DC N) : z ∈ U := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have h := hU (fun k => m (1, k)) (MvPolynomial.C c * ∏ k, MvPolynomial.X k ^ m (0, k))
    have e : psi N (MvPolynomial.C c * ∏ k, MvPolynomial.X k ^ m (0, k)) * ymon (fun k => m (1, k)) =
        Ideal.Quotient.mk (coinvI N) (MvPolynomial.monomial m c) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type, Fin.prod_univ_two]
      simp only [map_mul, map_prod, map_pow, psi_X, ymon, xc, yc]
      rw [mul_assoc]
      congr 1
      exact MvPolynomial.aeval_C _ c
    rw [← e]; exact h
  | add p q hp hq => rw [map_add]; exact U.add_mem hp hq

/-- **Part A.** The dimension of the diagonal coinvariant ring is at most the number of parking functions. -/
theorem finrank_le (N : ℕ) : Module.finrank ℂ (DC N) ≤ (PF N).card := by
  choose s hs1 hs2 using fun a : Fin N → ℕ => Sp_exp a
  let e : (Σ a, s a) → DC N := fun z => psi N (z.2 : MvPolynomial (Fin N) ℂ) * ymon z.1
  have hspan : Submodule.span ℂ (Set.range e) = ⊤ :=
    eq_top_iff.mpr fun z _ => mem_of_mon _ (span_all s hs2) z
  -- the index set goes injectively into the parking functions
  have hemb : ∀ a, Nonempty (s a ↪ Fintype.piFinset fun i => Lg (wo a) ((N : ℤ) + 1) i) := fun a =>
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_piFinset]; exact hs1 a)
  let j := fun a => (hemb a).some
  have hj : ∀ a (z : s a) i, ((j a) z : Fin N → Option (Fin N)) i ∈ Lg (wo a) ((N : ℤ) + 1) i := fun a z =>
    Fintype.mem_piFinset.mp ((j a) z).2
  let G : (Σ a, s a) → PF N := fun z =>
    ⟨fun i => ⟨rk z.1 (((j z.1) z.2 : Fin N → Option (Fin N)) i), (tree_pf z.1 _ (hj z.1 z.2)).1 i⟩,
      mem_filter.mpr ⟨mem_univ _, (tree_pf z.1 _ (hj z.1 z.2)).2⟩⟩
  have hG : Function.Injective G := by
    rintro ⟨a, z⟩ ⟨a', z'⟩ h
    have h1 : ∀ i, rk a (((j a) z : Fin N → Option (Fin N)) i) = rk a' (((j a') z' : Fin N → Option (Fin N)) i) := by
      intro i
      have h2 := congrArg Subtype.val h
      exact congrArg Fin.val (congrFun h2 i)
    obtain ⟨h3, h4⟩ := tree_inj a a' _ _ (hj a z) (hj a' z') h1
    subst h3
    have h5 : z = z' := (j a).injective (Subtype.ext h4)
    rw [h5]
  have : Finite (Σ a, s a) := Finite.of_injective G hG
  have := Fintype.ofFinite (Σ a, s a)
  calc Module.finrank ℂ (DC N) = (Set.range e).finrank ℂ := by
        rw [Set.finrank, hspan, finrank_top]
    _ ≤ Fintype.card (Σ a, s a) := finrank_range_le_card e
    _ ≤ Fintype.card (PF N) := Fintype.card_le_of_injective G hG
    _ = (PF N).card := Fintype.card_coe _

end bound
end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section sign
variable {N : ℕ}

/-- the sign of `v` if `v` is a bijection from the letters to `0, .., N - 1`, and `0` else (a determinant of zeros and ones) -/
noncomputable def sg (v : Fin N → ℕ) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin N => if v i = (j : ℕ) then (1 : ℂ) else 0)

theorem sg_perm (v : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    sg (fun i => v (σ i)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * sg v :=
  Matrix.det_permute σ (Matrix.of fun i j : Fin N => if v i = (j : ℕ) then (1 : ℂ) else 0)

theorem sg_eq (v : Fin N → ℕ) {i k : Fin N} (h : i ≠ k) (hv : v i = v k) : sg v = 0 :=
  Matrix.det_zero_of_row_eq h (by funext j; simp [hv])

theorem sg_exists (v : Fin N → ℕ) (h : sg v ≠ 0) : ∃ u : Equiv.Perm (Fin N), ∀ i, v i = (u i : ℕ) := by
  have h1 : Function.Injective v := by
    intro i k hv
    by_contra hne
    exact h (sg_eq v hne hv)
  have h2 : ∀ i, v i < N := by
    intro i
    by_contra hi
    refine h (Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_)
    simp only [Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    have := j.isLt; omega
  let u : Fin N → Fin N := fun i => ⟨v i, h2 i⟩
  have hu : Function.Injective u := fun i k hik => h1 (congrArg Fin.val hik)
  exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu), fun i => rfl⟩

theorem sg_one : sg (fun i : Fin N => (i : ℕ)) = 1 := by
  unfold sg
  have : (Matrix.of fun i j : Fin N => if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0) = 1 := by
    ext i j; simp [Matrix.one_apply, Fin.ext_iff]
  rw [this, Matrix.det_one]

theorem sg_of_perm (u : Equiv.Perm (Fin N)) : sg (fun i => (u i : ℕ)) ≠ 0 := by
  rw [sg_perm (fun i : Fin N => (i : ℕ)) u, sg_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign u) with h | h <;> rw [h] <;> simp

theorem perm_sum (u : Equiv.Perm (Fin N)) : ∑ i, (u i : ℕ) = N * (N - 1) / 2 := by
  rw [Equiv.sum_comp u (fun i => (i : ℕ)), Fin.sum_univ_eq_sum_range (fun i => i) N, Finset.sum_range_id]

theorem sg_sum (v : Fin N → ℕ) (h : sg v ≠ 0) : ∑ i, v i = N * (N - 1) / 2 := by
  obtain ⟨u, hu⟩ := sg_exists v h
  rw [Finset.sum_congr rfl fun i _ => hu i, perm_sum]

end sign

section functional
variable {N : ℕ}

/-- the exponent of `X^k Y^c` -/
noncomputable def ex (k c : Fin N → ℕ) : Fin 2 × Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => if p.1 = 0 then k p.2 else c p.2

@[simp] theorem ex_zero (k c : Fin N → ℕ) (i : Fin N) : ex k c (0, i) = k i := by simp [ex]
@[simp] theorem ex_one (k c : Fin N → ℕ) (i : Fin N) : ex k c (1, i) = c i := by simp [ex]

theorem ex_ext {m m' : Fin 2 × Fin N →₀ ℕ} (h0 : ∀ i, m (0, i) = m' (0, i)) (h1 : ∀ i, m (1, i) = m' (1, i)) : m = m' := by
  ext ⟨j, i⟩; fin_cases j
  · exact h0 i
  · exact h1 i

theorem ex_eta (m : Fin 2 × Fin N →₀ ℕ) : ex (fun i => m (0, i)) (fun i => m (1, i)) = m :=
  ex_ext (fun i => by simp) (fun i => by simp)

theorem ex_add (k c k' c' : Fin N → ℕ) : ex k c + ex k' c' = ex (fun i => k i + k' i) (fun i => c i + c' i) :=
  ex_ext (fun i => by simp) (fun i => by simp)

/-- the monomial `X^k Y^c` -/
noncomputable def Mm (k c : Fin N → ℕ) : Pol N := MvPolynomial.monomial (ex k c) 1

theorem Mm_mul (k c k' c' : Fin N → ℕ) : Mm k c * Mm k' c' = Mm (fun i => k i + k' i) (fun i => c i + c' i) := by
  unfold Mm; rw [MvPolynomial.monomial_mul_monomial, ex_add, one_mul]

/-- `l_f(X^k Y^c) = sg(f + c) f^k` -/
noncomputable def ell (f : Fin N → ℕ) : Pol N →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials (Fin 2 × Fin N) ℂ).constr ℂ fun m => sg (fun i => f i + m (1, i)) * ∏ i, (f i : ℂ) ^ m (0, i)

theorem ell_monomial (f : Fin N → ℕ) (m : Fin 2 × Fin N →₀ ℕ) :
    ell f (MvPolynomial.monomial m 1) = sg (fun i => f i + m (1, i)) * ∏ i, (f i : ℂ) ^ m (0, i) := by
  have h := (MvPolynomial.basisMonomials (Fin 2 × Fin N) ℂ).constr_basis ℂ
    (fun m => sg (fun i => f i + m (1, i)) * ∏ i, (f i : ℂ) ^ m (0, i)) m
  rw [MvPolynomial.coe_basisMonomials] at h
  exact h

theorem ell_Mm (f k c : Fin N → ℕ) : ell f (Mm k c) = sg (fun i => f i + c i) * ∏ i, (f i : ℂ) ^ k i := by
  unfold Mm; rw [ell_monomial]; simp

/-- the `X`-variables -/
noncomputable def iX (N : ℕ) : MvPolynomial (Fin N) ℂ →ₐ[ℂ] Pol N := MvPolynomial.aeval fun i => MvPolynomial.X (0, i)

theorem prod_X (k : Fin N → ℕ) : ∏ i, (MvPolynomial.X (0, i) : Pol N) ^ k i = Mm k (fun _ => 0) := by
  unfold Mm
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type, Fin.prod_univ_two]
  simp

theorem ell_iX (f c : Fin N → ℕ) (p : MvPolynomial (Fin N) ℂ) :
    ell f (Mm (fun _ => 0) c * iX N p) = sg (fun i => f i + c i) * MvPolynomial.eval (fun i => (f i : ℂ)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    have h1 : iX N (MvPolynomial.monomial m r) = r • Mm (fun i => m i) (fun _ => 0) := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, ← prod_X,
        MvPolynomial.smul_eq_C_mul]
      congr 1
      · exact MvPolynomial.aeval_C _ r
      · exact Finset.prod_congr rfl fun i _ => by rw [map_pow]; congr 1; simp [iX]
    rw [h1, mul_smul_comm, Mm_mul, map_smul, ell_Mm, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [zero_add, add_zero, smul_eq_mul]; ring
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, map_add, mul_add]

/-- the map `Phi` to the functions on the parking functions -/
noncomputable def Phi (N : ℕ) : Pol N →ₗ[ℂ] (PF N → ℂ) := LinearMap.pi fun f => ell fun i => ((f.1 i : Fin N) : ℕ)

theorem Phi_apply (g : Pol N) (f : PF N) : Phi N g f = ell (fun i => ((f.1 i : Fin N) : ℕ)) g := rfl

/-- a parking function lies below a bijection -/
theorem PF_below (f : Fin N → Fin N) (hf : f ∈ PF N) : ∃ u : Equiv.Perm (Fin N), ∀ i, f i ≤ u i := by
  have h1 := (mem_filter.mp hf).2
  set ρ := Tuple.sort f with hρ
  have hmono : Monotone (f ∘ ρ) := Tuple.monotone_sort f
  refine ⟨ρ⁻¹, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := ρ.surjective i
  have hinv : ρ⁻¹ (ρ j) = j := ρ.symm_apply_apply j
  rw [hinv]
  by_contra h
  have h2 : j < f (ρ j) := not_le.mp h
  have h3 := h1 ((j : ℕ) + 1) j.isLt
  have h4 : (univ.filter fun i => (f i : ℕ) < (j : ℕ) + 1) ⊆ (univ.filter fun j' : Fin N => j' < j).map ρ.toEmbedding := by
    intro i hi
    obtain ⟨j', rfl⟩ := ρ.surjective i
    refine mem_map.mpr ⟨j', mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    by_contra h5
    have h6 := hmono (not_lt.mp h5)
    have h7 := (mem_filter.mp hi).2
    simp only [Function.comp] at h6
    have h8 : ((f (ρ j) : Fin N) : ℕ) ≤ (f (ρ j') : Fin N) := h6
    have h9 : ((j : Fin N) : ℕ) < (f (ρ j) : Fin N) := h2
    omega
  have h5 := card_le_card h4
  rw [card_map] at h5
  have h6 : (univ.filter fun j' : Fin N => j' < j).card = (j : ℕ) := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  omega

/-- `Phi` is onto -/
theorem Phi_surj (N : ℕ) : Function.Surjective (Phi N) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro φ _
  have hdelta : ∀ f0 : PF N, (Pi.single f0 (1 : ℂ) : PF N → ℂ) ∈ LinearMap.range (Phi N) := by
    intro f0
    obtain ⟨u, hu⟩ := PF_below f0.1 f0.2
    have hne : ∀ f : PF N, f ≠ f0 → ∃ i, f.1 i ≠ f0.1 i := by
      intro f hf
      by_contra h
      push Not at h
      exact hf (Subtype.ext (funext h))
    choose i0 hi0 using hne
    let E0 : Finset (PF N) := univ.erase f0
    let i : E0 → Fin N := fun f => i0 f.1 (mem_erase.mp f.2).1
    have hi : ∀ f : E0, f.1.1 (i f) ≠ f0.1 (i f) := fun f => hi0 f.1 (mem_erase.mp f.2).1
    let p : MvPolynomial (Fin N) ℂ := ∏ f : E0,
      (MvPolynomial.X (i f) - MvPolynomial.C (((f.1.1 (i f) : Fin N) : ℕ) : ℂ))
    let c : Fin N → ℕ := fun k => (u k : ℕ) - (f0.1 k : ℕ)
    have hval : ∀ f : PF N, Phi N (Mm (fun _ => 0) c * iX N p) f =
        sg (fun k => ((f.1 k : Fin N) : ℕ) + c k) *
          ∏ f' : E0, ((((f.1 (i f') : Fin N) : ℕ) : ℂ) - (((f'.1.1 (i f') : Fin N) : ℕ) : ℂ)) := by
      intro f
      rw [Phi_apply, ell_iX]
      simp [p, map_prod]
    set d : ℂ := Phi N (Mm (fun _ => 0) c * iX N p) f0 with hd
    have hd0 : d ≠ 0 := by
      rw [hd, hval f0]
      refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun f' hf' => ?_)
      · have : (fun k => ((f0.1 k : Fin N) : ℕ) + c k) = fun k => ((u k : Fin N) : ℕ) := by
          funext k
          have : ((f0.1 k : Fin N) : ℕ) ≤ (u k : Fin N) := hu k
          simp only [c]; omega
        rw [this]; exact sg_of_perm u
      · rw [sub_ne_zero]
        have h1 := hi f'
        intro h2
        exact h1 (Fin.ext (by exact_mod_cast h2.symm))
    refine ⟨d⁻¹ • (Mm (fun _ => 0) c * iX N p), ?_⟩
    rw [map_smul]
    funext f
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hf : f = f0
    · rw [hf, Pi.single_eq_same, ← hd, inv_mul_cancel₀ hd0]
    · have h2 : ∏ f' : E0,
          ((((f.1 (i f') : Fin N) : ℕ) : ℂ) - (((f'.1.1 (i f') : Fin N) : ℕ) : ℂ)) = 0 :=
        prod_eq_zero (i := ⟨f, mem_erase.mpr ⟨hf, mem_univ f⟩⟩) (mem_univ _) (sub_self _)
      rw [Pi.single_eq_of_ne hf, hval f, h2, mul_zero, mul_zero]
  have h1 : φ = ∑ f0, φ f0 • (Pi.single f0 (1 : ℂ) : PF N → ℂ) := by
    funext f
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  rw [h1]
  exact Submodule.sum_mem _ fun f0 _ => Submodule.smul_mem _ _ (hdelta f0)

end functional
end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section degree
variable {N : ℕ}

/-- the degree in the `X`-variables -/
def xd (m : Fin 2 × Fin N →₀ ℕ) : ℕ := ∑ i, m (0, i)
/-- the degree in the `Y`-variables -/
def yd (m : Fin 2 × Fin N →₀ ℕ) : ℕ := ∑ i, m (1, i)

theorem xd_add (m m' : Fin 2 × Fin N →₀ ℕ) : xd (m + m') = xd m + xd m' := by
  simp [xd, Finset.sum_add_distrib]

theorem xd_ex (k c : Fin N → ℕ) : xd (ex k c) = ∑ i, k i := by simp [xd]

/-- the polynomials of `X`-degree less than `n` -/
noncomputable def Pd (N n : ℕ) : Submodule ℂ (Pol N) := MvPolynomial.restrictSupport ℂ {m | xd m < n}

theorem mem_Pd {n : ℕ} {p : Pol N} : p ∈ Pd N n ↔ ∀ m ∈ p.support, xd m < n := by
  unfold Pd
  rw [MvPolynomial.mem_restrictSupport_iff]
  exact ⟨fun h m hm => h hm, fun h m hm => h m hm⟩

theorem Pd_mono {n m : ℕ} (h : n ≤ m) : Pd N n ≤ Pd N m := fun p hp => by
  rw [mem_Pd] at hp ⊢; exact fun k hk => (hp k hk).trans_le h

theorem Mm_mem (k c : Fin N → ℕ) {n : ℕ} (h : ∑ i, k i < n) : Mm k c ∈ Pd N n := by
  rw [mem_Pd]
  intro m hm
  have := MvPolynomial.support_monomial_subset hm
  rw [mem_singleton] at this
  rw [this, xd_ex]; exact h

theorem Pd_mul {n m : ℕ} {p q : Pol N} (hp : p ∈ Pd N (n + 1)) (hq : q ∈ Pd N m) : p * q ∈ Pd N (n + m) := by
  rw [mem_Pd] at hp hq ⊢
  intro k hk
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hk)
  rw [xd_add]
  have := hp a ha
  have := hq b hb
  omega

/-- `p` has the leading part `p0` in the `X`-degree `n` -/
def Near (p p0 : Pol N) (n : ℕ) : Prop := p - p0 ∈ Pd N n ∧ p0 ∈ Pd N (n + 1)

theorem Near.mem {p p0 : Pol N} {n : ℕ} (h : Near p p0 n) : p ∈ Pd N (n + 1) := by
  have := Submodule.add_mem _ (Pd_mono (Nat.le_succ n) h.1) h.2
  rwa [sub_add_cancel] at this

theorem near_one : Near (1 : Pol N) 1 0 := by
  refine ⟨by rw [sub_self]; exact Submodule.zero_mem _, ?_⟩
  have h : (1 : Pol N) = Mm (fun _ => 0) (fun _ => 0) := by
    rw [← prod_X]; simp
  rw [h]; exact Mm_mem _ _ (by simp)

theorem near_mul {p p0 q q0 : Pol N} {n m : ℕ} (h : Near p p0 n) (h' : Near q q0 m) : Near (p * q) (p0 * q0) (n + m) := by
  refine ⟨?_, ?_⟩
  · have e : p * q - p0 * q0 = q * (p - p0) + p0 * (q - q0) := by ring
    rw [e]
    refine Submodule.add_mem _ ?_ (Pd_mul h.2 h'.1)
    have := Pd_mul h'.mem h.1
    rwa [add_comm] at this
  · have := Pd_mul h.2 h'.2
    rwa [← add_assoc] at this

theorem near_X (i : Fin N) (s : ℕ) : Near (MvPolynomial.X (0, i) + MvPolynomial.C (s : ℂ) : Pol N) (MvPolynomial.X (0, i)) 1 := by
  have h1 : (MvPolynomial.C (s : ℂ) : Pol N) = (s : ℂ) • Mm (fun _ => 0) (fun _ => 0) := by
    rw [← prod_X, MvPolynomial.smul_eq_C_mul]; simp
  have h2 : (MvPolynomial.X (0, i) : Pol N) = Mm (Pi.single i 1) (fun _ => 0) := by
    rw [← prod_X, Finset.prod_eq_single i] <;> simp +contextual
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel_left, h1]; exact Submodule.smul_mem _ _ (Mm_mem _ _ (by simp))
  · rw [h2]; exact Mm_mem _ _ (by simp [Pi.single_apply])

theorem near_pow {p p0 : Pol N} {n : ℕ} (h : Near p p0 n) (k : ℕ) : Near (p ^ k) (p0 ^ k) (k * n) := by
  induction k with
  | zero => simpa using near_one
  | succ k ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact near_mul ih h

theorem near_prod (al s : Fin N → ℕ) (T : Finset (Fin N)) :
    Near (∏ i ∈ T, (MvPolynomial.X (0, i) + MvPolynomial.C (s i : ℂ) : Pol N) ^ al i)
      (∏ i ∈ T, (MvPolynomial.X (0, i) : Pol N) ^ al i) (∑ i ∈ T, al i) := by
  induction T using Finset.induction_on with
  | empty => simpa using near_one
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have h := near_pow (near_X i (s i)) (al i)
    rw [mul_one] at h
    exact near_mul h ih

end degree

section kernel
variable {N : ℕ}

/-- the orbit sum of `X^al Y^be` -/
noncomputable def Os (al be : Fin N → ℕ) : Pol N :=
  ∑ τ : Equiv.Perm (Fin N), Mm (fun i => al (τ⁻¹ i)) (fun i => be (τ⁻¹ i))

/-- the ordered value of the orbit sum -/
noncomputable def Zs (al be v : Fin N → ℕ) : ℂ :=
  ∑ τ : Equiv.Perm (Fin N), sg (fun i => v i + be (τ⁻¹ i)) * ∏ i, ((v i + be (τ⁻¹ i) : ℕ) : ℂ) ^ al (τ⁻¹ i)

theorem Zs_zero (al be v : Fin N → ℕ) (hbe : be ≠ fun _ => 0) : Zs al be v = 0 := by
  by_cases hall : ∀ τ : Equiv.Perm (Fin N), sg (fun i => v i + be (τ⁻¹ i)) = 0
  · exact Finset.sum_eq_zero fun τ _ => by rw [hall τ, zero_mul]
  push Not at hall
  obtain ⟨τ0, h0⟩ := hall
  obtain ⟨u0, hu0⟩ := sg_exists _ h0
  have hv : ∀ i, v i < N := fun i => by have := hu0 i; have := (u0 i).isLt; omega
  have hsum := sg_sum _ h0
  -- `v` has two equal values
  have hnot : ¬ Function.Injective v := by
    intro hinj
    let u : Fin N → Fin N := fun i => ⟨v i, hv i⟩
    have hu : Function.Injective u := fun i k hik => hinj (congrArg Fin.val hik)
    have h1 := perm_sum (Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu))
    have h2 : ∑ i, v i = N * (N - 1) / 2 := h1
    rw [Finset.sum_add_distrib, h2, Equiv.sum_comp τ0⁻¹ be] at hsum
    have h3 : ∑ i, be i = 0 := by omega
    exact hbe (funext fun i => (Finset.sum_eq_zero_iff.mp h3) i (mem_univ i))
  rw [Function.not_injective_iff] at hnot
  obtain ⟨i, k, hik, hne⟩ := hnot
  set ρ : Equiv.Perm (Fin N) := Equiv.swap i k with hρ
  have hvρ : ∀ j, v (ρ j) = v j := by
    intro j
    rcases eq_or_ne j i with rfl | h1
    · rw [hρ, Equiv.swap_apply_left]; exact hik.symm
    rcases eq_or_ne j k with rfl | h2
    · rw [hρ, Equiv.swap_apply_right]; exact hik
    · rw [hρ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hinv : ρ⁻¹ = ρ := by rw [hρ]; exact Equiv.swap_inv i k
  have hsign : ((Equiv.Perm.sign ρ : ℤ) : ℂ) = -1 := by rw [hρ, Equiv.Perm.sign_swap hne]; simp
  have h : Zs al be v = - Zs al be v := by
    conv_lhs => unfold Zs
    rw [← Equiv.sum_comp (Equiv.mulLeft ρ)]
    unfold Zs
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : ∀ j, (Equiv.mulLeft ρ τ)⁻¹ j = τ⁻¹ (ρ j) := by
      intro j; rw [Equiv.coe_mulLeft, mul_inv_rev, hinv]; rfl
    simp only [e]
    have e1 : (fun j => v j + be (τ⁻¹ (ρ j))) = fun j => (fun j' => v j' + be (τ⁻¹ j')) (ρ j) := by
      funext j; simp only [hvρ]
    rw [e1, sg_perm (fun j' => v j' + be (τ⁻¹ j')) ρ, hsign]
    have e2 : ∏ j, ((v j + be (τ⁻¹ (ρ j)) : ℕ) : ℂ) ^ al (τ⁻¹ (ρ j)) = ∏ j, ((v j + be (τ⁻¹ j) : ℕ) : ℂ) ^ al (τ⁻¹ j) := by
      rw [← Equiv.prod_comp ρ (fun j => ((v j + be (τ⁻¹ j) : ℕ) : ℂ) ^ al (τ⁻¹ j))]
      exact Finset.prod_congr rfl fun j _ => by rw [hvρ]
    rw [e2]; ring
  have h2 : (2 : ℂ) * Zs al be v = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem Zs_const (al v : Fin N → ℕ) :
    Zs al (fun _ => 0) v = (∑ τ : Equiv.Perm (Fin N), ∏ i, (((τ i : Fin N) : ℕ) : ℂ) ^ al i) * sg v := by
  unfold Zs
  simp only [add_zero]
  rw [← Finset.mul_sum]
  by_cases h : sg v = 0
  · rw [h, zero_mul, mul_zero]
  · obtain ⟨u, hu⟩ := sg_exists v h
    rw [mul_comm]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft u) (fun τ : Equiv.Perm (Fin N) => ∏ i, (((τ i : Fin N) : ℕ) : ℂ) ^ al i)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Equiv.prod_comp τ (fun i => ((v i : ℕ) : ℂ) ^ al (τ⁻¹ i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : τ⁻¹ (τ i) = i := τ.symm_apply_apply i
    rw [h1, hu]; rfl

/-- a product with an orbit sum has the values of a polynomial of smaller `X`-degree -/
theorem ell_low (k c al be : Fin N → ℕ) (h : ¬ (al = (fun _ => 0) ∧ be = fun _ => 0)) :
    ∃ g ∈ Pd N (∑ i, k i + ∑ i, al i), ∀ f : Fin N → ℕ, ell f (Mm k c * Os al be) = ell f g := by
  let E : Equiv.Perm (Fin N) → Pol N := fun τ => Mm k (fun i => c i + be (τ⁻¹ i)) *
    ∏ i, (MvPolynomial.X (0, i) + MvPolynomial.C ((c i + be (τ⁻¹ i) : ℕ) : ℂ) : Pol N) ^ al (τ⁻¹ i)
  have hE : ∀ (f : Fin N → ℕ) τ, ell f (E τ) = (∏ i, (f i : ℂ) ^ k i) *
      (sg (fun i => (f i + c i) + be (τ⁻¹ i)) * ∏ i, (((f i + c i) + be (τ⁻¹ i) : ℕ) : ℂ) ^ al (τ⁻¹ i)) := by
    intro f τ
    have e : E τ = Mm (fun _ => 0) (fun i => c i + be (τ⁻¹ i)) *
        iX N ((∏ i, MvPolynomial.X i ^ k i) * ∏ i, (MvPolynomial.X i + MvPolynomial.C ((c i + be (τ⁻¹ i) : ℕ) : ℂ)) ^ al (τ⁻¹ i)) := by
      have e1 : iX N (∏ i, MvPolynomial.X i ^ k i) = Mm k (fun _ => 0) := by
        rw [map_prod, ← prod_X]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow]; congr 1; simp [iX]
      have e2 : iX N (∏ i, (MvPolynomial.X i + MvPolynomial.C ((c i + be (τ⁻¹ i) : ℕ) : ℂ)) ^ al (τ⁻¹ i)) =
          ∏ i, (MvPolynomial.X (0, i) + MvPolynomial.C ((c i + be (τ⁻¹ i) : ℕ) : ℂ) : Pol N) ^ al (τ⁻¹ i) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, map_add]
        congr 2
        · simp [iX]
        · exact MvPolynomial.aeval_C _ _
      rw [map_mul, e1, e2, ← mul_assoc, Mm_mul]
      simp only [zero_add, add_zero, E]
    rw [e, ell_iX]
    simp only [map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have e3 : (fun i => f i + (c i + be (τ⁻¹ i))) = fun i => (f i + c i) + be (τ⁻¹ i) := by funext i; ring
    have e4 : ∏ i, ((f i : ℂ) + ((c i + be (τ⁻¹ i) : ℕ) : ℂ)) ^ al (τ⁻¹ i) =
        ∏ i, (((f i + c i) + be (τ⁻¹ i) : ℕ) : ℂ) ^ al (τ⁻¹ i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [e3, e4]; ring
  have hEsum : ∀ f : Fin N → ℕ, ell f (∑ τ, E τ) = (∏ i, (f i : ℂ) ^ k i) * Zs al be (fun i => f i + c i) := by
    intro f
    rw [map_sum, Finset.sum_congr rfl fun τ _ => hE f τ, ← Finset.mul_sum]; rfl
  have hdiff : Mm k c * Os al be - ∑ τ, E τ ∈ Pd N (∑ i, k i + ∑ i, al i) := by
    unfold Os
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun τ _ => ?_
    have h1 := near_prod (N := N) (fun i => al (τ⁻¹ i)) (fun i => c i + be (τ⁻¹ i)) univ
    rw [Equiv.sum_comp τ⁻¹ al] at h1
    have h2 : Mm k c * Mm (fun i => al (τ⁻¹ i)) (fun i => be (τ⁻¹ i)) =
        Mm k (fun i => c i + be (τ⁻¹ i)) * ∏ i, (MvPolynomial.X (0, i) : Pol N) ^ al (τ⁻¹ i) := by
      rw [prod_X, Mm_mul, Mm_mul]; simp
    rw [h2, ← mul_sub, ← neg_sub, mul_neg]
    exact Submodule.neg_mem _ (Pd_mul (Mm_mem _ _ (Nat.lt_succ_self _)) h1.1)
  by_cases hbe : be = fun _ => 0
  · have hal : al ≠ fun _ => 0 := fun h1 => h ⟨h1, hbe⟩
    have hpos : 0 < ∑ i, al i := by
      rw [Nat.pos_iff_ne_zero]; intro h1
      exact hal (funext fun i => (Finset.sum_eq_zero_iff.mp h1) i (mem_univ i))
    refine ⟨(Mm k c * Os al be - ∑ τ, E τ) +
      (∑ τ : Equiv.Perm (Fin N), ∏ i, (((τ i : Fin N) : ℕ) : ℂ) ^ al i) • Mm k c,
      Submodule.add_mem _ hdiff (Submodule.smul_mem _ _ (Mm_mem _ _ (by omega))), fun f => ?_⟩
    rw [map_add, map_sub, hEsum, map_smul, ell_Mm, hbe, Zs_const, smul_eq_mul]; ring
  · refine ⟨Mm k c * Os al be - ∑ τ, E τ, hdiff, fun f => ?_⟩
    rw [map_sub, hEsum, Zs_zero al be _ hbe, mul_zero, sub_zero]

end kernel
end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section comp
variable {N : ℕ}

/-- the coefficient of a monomial -/
noncomputable def co (m : Fin 2 × Fin N →₀ ℕ) : Pol N →ₗ[ℂ] ℂ where
  toFun p := AddMonoidAlgebra.coeff p m
  map_add' p q := by simp
  map_smul' c p := by simp

theorem co_monomial (m n : Fin 2 × Fin N →₀ ℕ) (a : ℂ) :
    co m (MvPolynomial.monomial n a : Pol N) = if n = m then a else 0 := MvPolynomial.coeff_monomial m n a

theorem co_ext (p q : Pol N) (h : ∀ m, co m p = co m q) : p = q := MvPolynomial.ext p q h

theorem co_sum (p : Pol N) : p = ∑ m ∈ p.support, MvPolynomial.monomial m (co m p) := MvPolynomial.as_sum p

theorem mem_supp {p : Pol N} {m : Fin 2 × Fin N →₀ ℕ} : m ∈ p.support ↔ co m p ≠ 0 := MvPolynomial.mem_support_iff

theorem mon_smul (m : Fin 2 × Fin N →₀ ℕ) (r : ℂ) :
    (MvPolynomial.monomial m r : Pol N) = r • MvPolynomial.monomial m 1 := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- the part of `X`-degree `n` -/
noncomputable def cp (N n : ℕ) : Pol N →ₗ[ℂ] Pol N :=
  (MvPolynomial.basisMonomials (Fin 2 × Fin N) ℂ).constr ℂ fun m => if xd m = n then MvPolynomial.monomial m 1 else 0

theorem cp_monomial (n : ℕ) (m : Fin 2 × Fin N →₀ ℕ) (r : ℂ) :
    cp N n (MvPolynomial.monomial m r) = if xd m = n then MvPolynomial.monomial m r else 0 := by
  have h := (MvPolynomial.basisMonomials (Fin 2 × Fin N) ℂ).constr_basis ℂ
    (fun m => if xd m = n then (MvPolynomial.monomial m 1 : Pol N) else 0) m
  rw [MvPolynomial.coe_basisMonomials] at h
  change (cp N n) _ = _ at h
  rw [mon_smul, map_smul, h]; split_ifs <;> simp

theorem coeff_cp (n : ℕ) (p : Pol N) (m : Fin 2 × Fin N →₀ ℕ) :
    co m (cp N n p) = if xd m = n then co m p else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m' r =>
    rw [cp_monomial]
    by_cases h : m' = m
    · subst h; split_ifs <;> simp
    · split_ifs <;> simp [co_monomial, h]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]; split_ifs <;> simp

theorem Mm_eq (k c : Fin N → ℕ) :
    Mm k c = (∏ i, (MvPolynomial.X (0, i) : Pol N) ^ k i) * ∏ i, (MvPolynomial.X (1, i) : Pol N) ^ c i := by
  unfold Mm
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type, Fin.prod_univ_two]
  simp

theorem pact_diag (s t : ℂ) (σ : Equiv.Perm (Fin N)) (k c : Fin N → ℕ) :
    pact !![s, 0; 0, t] σ (Mm k c) = (s ^ (∑ i, k i) * t ^ (∑ i, c i)) • Mm (fun i => k (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) := by
  have h0 : ∀ i, pact !![s, 0; 0, t] σ (MvPolynomial.X (0, i)) = s • MvPolynomial.X (0, σ i) := by
    intro i; rw [pact_X]; simp [Fin.sum_univ_two]
  have h1 : ∀ i, pact !![s, 0; 0, t] σ (MvPolynomial.X (1, i)) = t • MvPolynomial.X (1, σ i) := by
    intro i; rw [pact_X]; simp [Fin.sum_univ_two]
  have hs : ∀ i, σ⁻¹ (σ i) = i := fun i => σ.symm_apply_apply i
  rw [Mm_eq, Mm_eq, map_mul, map_prod, map_prod]
  simp only [map_pow, h0, h1, smul_pow]
  rw [Finset.prod_smul, Finset.prod_smul, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, smul_mul_smul_comm]
  congr 2
  · rw [← Equiv.prod_comp σ (fun i => (MvPolynomial.X (0, i) : Pol N) ^ k (σ⁻¹ i))]
    exact Finset.prod_congr rfl fun i _ => by rw [hs]
  · rw [← Equiv.prod_comp σ (fun i => (MvPolynomial.X (1, i) : Pol N) ^ c (σ⁻¹ i))]
    exact Finset.prod_congr rfl fun i _ => by rw [hs]

theorem one_diag : (1 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pact_one_Mm (σ : Equiv.Perm (Fin N)) (k c : Fin N → ℕ) :
    pact 1 σ (Mm k c) = Mm (fun i => k (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) := by
  rw [one_diag, pact_diag]; simp

theorem pact_diag_one (s t : ℂ) (m : Fin 2 × Fin N →₀ ℕ) :
    pact !![s, 0; 0, t] 1 (MvPolynomial.monomial m 1) = (s ^ xd m * t ^ yd m) • MvPolynomial.monomial m 1 := by
  have h := pact_diag (N := N) s t 1 (fun i => m (0, i)) (fun i => m (1, i))
  unfold Mm at h
  simp only [inv_one, Equiv.Perm.one_apply, ex_eta] at h
  exact h

theorem cp_Os (n : ℕ) (k c al be : Fin N → ℕ) :
    cp N n (Mm k c * Os al be) = if ∑ i, k i + ∑ i, al i = n then Mm k c * Os al be else 0 := by
  have h : ∀ τ : Equiv.Perm (Fin N), cp N n (Mm k c * Mm (fun i => al (τ⁻¹ i)) (fun i => be (τ⁻¹ i))) =
      if ∑ i, k i + ∑ i, al i = n then Mm k c * Mm (fun i => al (τ⁻¹ i)) (fun i => be (τ⁻¹ i)) else 0 := by
    intro τ
    rw [Mm_mul]; unfold Mm
    rw [cp_monomial, xd_ex, Finset.sum_add_distrib, Equiv.sum_comp τ⁻¹ al]
  unfold Os
  rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl fun τ _ => h τ]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

/-- an invariant is a combination of orbit sums -/
theorem inv_eq (f : Pol N) (hf : ∀ τ : Equiv.Perm (Fin N), pact 1 τ f = f) :
    ((N.factorial : ℕ) : ℂ) • f = ∑ m ∈ f.support, co m f • Os (fun i => m (0, i)) (fun i => m (1, i)) := by
  have h1 : ∑ τ : Equiv.Perm (Fin N), pact 1 τ f = ((N.factorial : ℕ) : ℂ) • f := by
    rw [Finset.sum_congr rfl fun τ _ => hf τ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
  rw [← h1]
  unfold Os
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  conv_lhs => rw [co_sum f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 : (MvPolynomial.monomial m (co m f) : Pol N) =
      co m f • Mm (fun i => m (0, i)) (fun i => m (1, i)) := by
    unfold Mm; rw [ex_eta, ← mon_smul]
  rw [h2, map_smul, pact_one_Mm]

/-- on a homogeneous element of the ideal, `Phi` has the value of a polynomial of smaller `X`-degree -/
theorem Phi_I (u : Pol N) (hu : u ∈ coinvI N) (n : ℕ) : Phi N (cp N n u) ∈ (Pd N n).map (Phi N) := by
  have key : ∀ u ∈ coinvI N, ∀ (h : Pol N) (n : ℕ), Phi N (cp N n (h * u)) ∈ (Pd N n).map (Phi N) := by
    intro u hu
    unfold coinvI at hu
    induction hu using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨hinv, hconst⟩ := hf
      intro h n
      induction h using MvPolynomial.induction_on' with
      | monomial m r =>
        have hN : ((N.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
        have h1 : f = ((N.factorial : ℕ) : ℂ)⁻¹ •
            ∑ m ∈ f.support, co m f • Os (fun i => m (0, i)) (fun i => m (1, i)) := by
          rw [← inv_eq f hinv, smul_smul, inv_mul_cancel₀ hN, one_smul]
        have h2 : (MvPolynomial.monomial m r : Pol N) = r • Mm (fun i => m (0, i)) (fun i => m (1, i)) := by
          unfold Mm; rw [ex_eta, ← mon_smul]
        rw [h1, h2, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, map_smul, map_smul, map_smul, map_smul, map_sum, map_sum]
        refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m' hm' => ?_))
        rw [mul_smul_comm, map_smul, map_smul, cp_Os]
        refine Submodule.smul_mem _ _ ?_
        split_ifs with hn
        · have hne : ¬ ((fun i => m' (0, i)) = (fun _ => 0) ∧ (fun i => m' (1, i)) = fun _ => 0) := by
            rintro ⟨e0, e1⟩
            have e2 : m' = 0 := ex_ext (fun i => congrFun e0 i) (fun i => congrFun e1 i)
            rw [e2, mem_supp] at hm'
            exact hm' hconst
          obtain ⟨g, hg, hg2⟩ := ell_low (fun i => m (0, i)) (fun i => m (1, i)) _ _ hne
          rw [hn] at hg
          exact ⟨g, hg, funext fun f => by rw [Phi_apply, Phi_apply, hg2]⟩
        · rw [map_zero]; exact Submodule.zero_mem _
      | add p q hp hq => rw [add_mul, map_add, map_add]; exact Submodule.add_mem _ hp hq
    | zero => intro h n; rw [mul_zero, map_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => intro h n; rw [mul_add, map_add, map_add]; exact Submodule.add_mem _ (hx h n) (hy h n)
    | smul a x _ hx => intro h n; rw [smul_eq_mul, ← mul_assoc]; exact hx (h * a) n
  have := key u hu 1 n
  rwa [one_mul] at this

theorem coeff_pact (s t : ℂ) (p : Pol N) (m : Fin 2 × Fin N →₀ ℕ) :
    co m (pact !![s, 0; 0, t] 1 p) = s ^ xd m * t ^ yd m * co m p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m' r =>
    rw [mon_smul, map_smul, pact_diag_one, map_smul, map_smul, map_smul, co_monomial]
    by_cases h : m' = m
    · subst h; simp; ring
    · simp [h]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]; ring

/-- an eigenvector of the torus is homogeneous -/
theorem cp_eigen (p : Pol N) (n : ℕ) (h : pact !![2, 0; 0, 1] 1 p = (2 : ℂ) ^ n • p) : cp N n p = p := by
  refine co_ext _ _ fun m => ?_
  rw [coeff_cp]
  split_ifs with hm
  · rfl
  · have h1 := congrArg (co m) h
    rw [coeff_pact, map_smul, one_pow, mul_one, smul_eq_mul] at h1
    have h2 : ((2 : ℂ) ^ xd m - 2 ^ n) * co m p = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      have h4 : ((2 ^ xd m : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) := by push_cast; linear_combination h3
      exact hm (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h4))
    · exact h3.symm

end comp

section lift
variable {N : ℕ}

theorem diag_comm (a b : ℂ) (τ : Equiv.Perm (Fin N)) :
    (pact !![a, 0; 0, b] 1).comp (pact 1 τ) = (pact 1 τ).comp (pact !![a, 0; 0, b] (1 : Equiv.Perm (Fin N))) := by
  rw [pact_comp, pact_comp, mul_one, one_mul, one_mul, mul_one]

/-- the mean of a linear section over a finite group commutes with the group, and with each operator that commutes with the
group and with the section -/
theorem mean_section {V W G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Group G] [Fintype G]
    (P : G → V →ₗ[ℂ] V) (D : G → W →ₗ[ℂ] W) (hP : ∀ g h v, P g (P h v) = P (g * h) v) (hD : ∀ g h w, D g (D h w) = D (g * h) w)
    (hD1 : ∀ w, D 1 w = w) (q : V →ₗ[ℂ] W) (hq : ∀ g v, q (P g v) = D g (q v)) (s0 : W →ₗ[ℂ] V) (h1 : ∀ w, q (s0 w) = w) :
    ∃ s : W →ₗ[ℂ] V, (∀ w, q (s w) = w) ∧ (∀ g w, s (D g w) = P g (s w)) ∧
      ∀ (A : V →ₗ[ℂ] V) (B : W →ₗ[ℂ] W), (∀ g v, A (P g v) = P g (A v)) → (∀ g w, B (D g w) = D g (B w)) →
        (∀ w, s0 (B w) = A (s0 w)) → ∀ w, s (B w) = A (s w) := by
  have hN : ((Fintype.card G : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨((Fintype.card G : ℕ) : ℂ)⁻¹ • ∑ g : G, P g ∘ₗ s0 ∘ₗ D g⁻¹, fun w => ?_, fun g w => ?_, fun A B hA hB hs w => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    have e : ∀ g, q (P g (s0 (D g⁻¹ w))) = w := fun g => by rw [hq, h1, hD, mul_inv_cancel, hD1]
    rw [Finset.sum_congr rfl fun g _ => e g, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hN, one_smul]
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Equiv.coe_mulLeft, hD, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, hP]
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hA, ← hs, hB]

/-- a linear section that commutes with the permutations and with the diagonal matrices -/
theorem exists_section (N : ℕ) : ∃ s : DC N →ₗ[ℂ] Pol N, (∀ z, Ideal.Quotient.mk (coinvI N) (s z) = z) ∧
    ∀ a b (σ : Equiv.Perm (Fin N)) z, s (dact !![a, 0; 0, b] σ z) = pact !![a, 0; 0, b] σ (s z) := by
  let v : (Fin 2 × Fin N →₀ ℕ) → DC N := fun m => Ideal.Quotient.mk (coinvI N) (MvPolynomial.monomial m 1)
  have hv : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [co_sum f, map_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    have e : (Ideal.Quotient.mk (coinvI N) (MvPolynomial.monomial m (co m f)) : DC N) = co m f • v m := by
      rw [mon_smul]; rfl
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  obtain ⟨κ, a, _, hsp, hli⟩ := exists_linearIndependent' ℂ v
  let b := Module.Basis.mk hli (by rw [hsp, hv])
  have hb : ∀ j, b j = v (a j) := fun j => Module.Basis.mk_apply _ _ j
  let s0 : DC N →ₗ[ℂ] Pol N := b.constr ℂ fun j => MvPolynomial.monomial (a j) 1
  have hs0 : ∀ j, s0 (v (a j)) = MvPolynomial.monomial (a j) 1 := fun j => by
    rw [← hb]; exact b.constr_basis ℂ _ j
  have h1 : ∀ z, Ideal.Quotient.mk (coinvI N) (s0 z) = z := by
    have h : (Ideal.Quotient.mkₐ ℂ (coinvI N)).toLinearMap ∘ₗ s0 = LinearMap.id := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, hb, hs0]; rfl
    exact fun z => LinearMap.congr_fun h z
  have h2 : ∀ p q z, s0 (dact !![p, 0; 0, q] 1 z) = pact !![p, 0; 0, q] 1 (s0 z) := by
    intro p q
    have h : s0 ∘ₗ dact !![p, 0; 0, q] 1 = (pact !![p, 0; 0, q] 1).toLinearMap ∘ₗ s0 := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hb, hs0]
      change s0 (Ideal.Quotient.mk _ (pact _ 1 (MvPolynomial.monomial (a j) 1))) = pact _ 1 (MvPolynomial.monomial (a j) 1)
      rw [pact_diag_one]
      change s0 ((p ^ xd (a j) * q ^ yd (a j)) • v (a j)) = _
      rw [map_smul, hs0]
    exact fun z => LinearMap.congr_fun h z
  have hDD : ∀ (M M' : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Equiv.Perm (Fin N)) w, dact M σ (dact M' τ w) = dact (M * M') (σ * τ) w := by
    intro M M' σ τ w; rw [← Module.End.mul_apply, dact_mul]
  have hPP : ∀ (M M' : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Equiv.Perm (Fin N)) f, pact M σ (pact M' τ f) = pact (M * M') (σ * τ) f := by
    intro M M' σ τ f; rw [← AlgHom.comp_apply, pact_comp]
  obtain ⟨s, hs1, hs2, hs3⟩ := mean_section (G := Equiv.Perm (Fin N)) (fun τ => (pact 1 τ).toLinearMap) (fun τ => dact (N := N) 1 τ)
    (fun g h v => (hPP 1 1 g h v).trans (by rw [mul_one]; rfl)) (fun g h w => (hDD 1 1 g h w).trans (by rw [mul_one]))
    (fun w => by rw [dact_one]; rfl) (Ideal.Quotient.mkₐ ℂ (coinvI N)).toLinearMap (fun g v => rfl) s0 h1
  refine ⟨s, hs1, fun p q σ z => ?_⟩
  have h3 := hs3 (pact !![p, 0; 0, q] 1).toLinearMap (dact !![p, 0; 0, q] 1)
    (fun g v => (hPP _ _ _ _ v).trans ((hPP _ _ _ _ v).trans (by rw [mul_one, one_mul, one_mul, mul_one])).symm)
    (fun g w => by rw [hDD, hDD, mul_one, one_mul, one_mul, mul_one]) (h2 p q)
  have e1 : dact !![p, 0; 0, q] σ z = dact !![p, 0; 0, q] 1 (dact 1 σ z) := by rw [hDD, mul_one, one_mul]
  have e2 : pact !![p, 0; 0, q] σ (s z) = pact !![p, 0; 0, q] 1 (pact 1 σ (s z)) := by rw [hPP, mul_one, one_mul]
  rw [e1, e2]
  exact (h3 _).trans (congrArg _ (hs2 σ z))

/-- `Phi` after the section is onto -/
theorem Psi_surj (s : DC N →ₗ[ℂ] Pol N) (h1 : ∀ z, Ideal.Quotient.mk (coinvI N) (s z) = z)
    (h2 : ∀ a b (σ : Equiv.Perm (Fin N)) z, s (dact !![a, 0; 0, b] σ z) = pact !![a, 0; 0, b] σ (s z)) :
    Function.Surjective (Phi N ∘ₗ s) := by
  have key : ∀ n : ℕ, ∀ g ∈ Pd N n, Phi N g ∈ LinearMap.range (Phi N ∘ₗ s) := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have : g = 0 := by
        rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro m hm; exact absurd (mem_Pd.mp hg m hm) (Nat.not_lt_zero _)
      rw [this, map_zero]; exact Submodule.zero_mem _
    | succ n ih =>
      intro g hg
      rw [co_sum g, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [mon_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_Pd.mp hg m hm) with hlt | heq
      · refine ih _ (mem_Pd.mpr fun m' hm' => ?_)
        have := MvPolynomial.support_monomial_subset hm'
        rw [mem_singleton] at this
        rw [this]; exact hlt
      · set z : DC N := Ideal.Quotient.mk (coinvI N) (MvPolynomial.monomial m 1) with hz
        have hu : (MvPolynomial.monomial m 1 : Pol N) - s z ∈ coinvI N := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]
        have hdz : dact !![2, 0; 0, 1] 1 z = (2 : ℂ) ^ n • z := by
          rw [hz, dact_mk, pact_diag_one, heq, one_pow, mul_one]; rfl
        have hc : cp N n (s z) = s z := cp_eigen _ _ (by rw [← h2, hdz, map_smul])
        have h3 := Phi_I _ hu n
        rw [map_sub, hc, cp_monomial, ite_eq_left heq] at h3
        obtain ⟨g', hg', e'⟩ := h3
        have h4 := ih g' hg'
        rw [e', map_sub] at h4
        have h5 : Phi N (s z) ∈ LinearMap.range (Phi N ∘ₗ s) := ⟨z, rfl⟩
        have h6 := Submodule.add_mem _ h4 h5
        rwa [sub_add_cancel] at h6
  intro φ
  obtain ⟨g, rfl⟩ := Phi_surj N φ
  exact key ((g.support.sup fun m => xd m) + 1) g
    (mem_Pd.mpr fun m hm => Nat.lt_succ_of_le (Finset.le_sup (f := fun m => xd m) hm))

end lift
end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section trace
variable {N : ℕ}

/-- the parking functions are stable under the permutations of the letters -/
theorem PF_comp (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin N) (hf : f ∈ PF N) : (fun i => f (σ i)) ∈ PF N := by
  refine mem_filter.mpr ⟨mem_univ _, fun u hu => ((mem_filter.mp hf).2 u hu).trans (le_of_eq ?_)⟩
  refine (Finset.card_equiv σ fun i => ?_).symm
  simp only [mem_filter, mem_univ, true_and]

/-- `f` composed with `σ` -/
def pfc (σ : Equiv.Perm (Fin N)) (f : PF N) : PF N := ⟨fun i => f.1 (σ i), PF_comp σ f.1 f.2⟩

/-- the operator of `(diag(1, t), σ)` on the functions on the parking functions -/
noncomputable def Tp (t : ℂ) (σ : Equiv.Perm (Fin N)) : (PF N → ℂ) →ₗ[ℂ] (PF N → ℂ) where
  toFun φ f := ((Equiv.Perm.sign σ : ℤ) : ℂ) * t ^ (N * (N - 1) / 2 - ∑ i, ((f.1 i : Fin N) : ℕ)) * φ (pfc σ f)
  map_add' φ ψ := by funext f; simp only [Pi.add_apply]; ring
  map_smul' c φ := by funext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `Phi` is equivariant -/
theorem Phi_equi (t : ℂ) (σ : Equiv.Perm (Fin N)) (g : Pol N) :
    Phi N (pact !![1, 0; 0, t] σ g) = Tp t σ (Phi N g) := by
  have hmon : ∀ k c : Fin N → ℕ, Phi N (pact !![1, 0; 0, t] σ (Mm k c)) = Tp t σ (Phi N (Mm k c)) := by
    intro k c
    funext f
    rw [pact_diag, one_pow, one_mul, map_smul, Pi.smul_apply, smul_eq_mul]
    change _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * t ^ (N * (N - 1) / 2 - ∑ i, ((f.1 i : Fin N) : ℕ)) * Phi N (Mm k c) (pfc σ f)
    rw [Phi_apply, Phi_apply, ell_Mm, ell_Mm]
    have hs : ∀ i, σ⁻¹ (σ i) = i := fun i => σ.symm_apply_apply i
    have e1 : sg (fun i => ((f.1 i : Fin N) : ℕ) + c (σ⁻¹ i)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * sg (fun i => (((pfc σ f).1 i : Fin N) : ℕ) + c i) := by
      have h := sg_perm (fun i => ((f.1 i : Fin N) : ℕ) + c (σ⁻¹ i)) σ
      simp only [hs] at h
      change _ = _ * sg (fun i => ((f.1 (σ i) : Fin N) : ℕ) + c i)
      rw [h, ← mul_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h' <;> rw [h'] <;> simp
    have e2 : ∏ i, (((f.1 i : Fin N) : ℕ) : ℂ) ^ k (σ⁻¹ i) = ∏ i, ((((pfc σ f).1 i : Fin N) : ℕ) : ℂ) ^ k i := by
      rw [← Equiv.prod_comp σ (fun i => (((f.1 i : Fin N) : ℕ) : ℂ) ^ k (σ⁻¹ i))]
      exact Finset.prod_congr rfl fun i _ => by rw [hs]; rfl
    rw [e1, e2]
    by_cases h : sg (fun i => (((pfc σ f).1 i : Fin N) : ℕ) + c i) = 0
    · rw [h]; ring
    · have h1 := sg_sum _ h
      rw [Finset.sum_add_distrib] at h1
      have h2 : ∑ i, (((pfc σ f).1 i : Fin N) : ℕ) = ∑ i, ((f.1 i : Fin N) : ℕ) :=
        Equiv.sum_comp σ (fun i => ((f.1 i : Fin N) : ℕ))
      have h3 : N * (N - 1) / 2 - ∑ i, ((f.1 i : Fin N) : ℕ) = ∑ i, c i := by omega
      rw [h3]; ring
  rw [co_sum g, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : (MvPolynomial.monomial m (co m g) : Pol N) = co m g • Mm (fun i => m (0, i)) (fun i => m (1, i)) := by
    unfold Mm; rw [ex_eta, ← mon_smul]
  rw [e, map_smul, map_smul, map_smul, map_smul, hmon]

theorem trace_Tp (t : ℂ) (σ : Equiv.Perm (Fin N)) : LinearMap.trace ℂ (PF N → ℂ) (Tp t σ) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, t ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (PF N)), Matrix.trace]
  have h : ∀ f : PF N, (LinearMap.toMatrix (Pi.basisFun ℂ (PF N)) (Pi.basisFun ℂ (PF N)) (Tp t σ)).diag f =
      if (∀ i, f.1 (σ i) = f.1 i) then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * t ^ (N * (N - 1) / 2 - ∑ i, ((f.1 i : Fin N) : ℕ)) else 0 := by
    intro f
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) * t ^ (N * (N - 1) / 2 - ∑ i, ((f.1 i : Fin N) : ℕ)) *
      (Pi.single f (1 : ℂ) : PF N → ℂ) (pfc σ f) = _
    by_cases hf : ∀ i, f.1 (σ i) = f.1 i
    · have : pfc σ f = f := Subtype.ext (funext hf)
      rw [this, Pi.single_eq_same, mul_one, ite_eq_left hf]
    · have : pfc σ f ≠ f := fun h => hf fun i => congrFun (congrArg Subtype.val h) i
      rw [Pi.single_eq_of_ne this, mul_zero, ite_eq_right hf]
  rw [Finset.sum_congr rfl fun f _ => h f,
    Finset.sum_coe_sort (PF N) (fun f => if (∀ i, f (σ i) = f i) then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * t ^ (N * (N - 1) / 2 - ∑ i, ((f i : Fin N) : ℕ)) else 0),
    ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [PF, PFix, mem_filter, mem_univ, true_and]

/-- an equivariant isomorphism of the diagonal coinvariants with the functions on the parking functions -/
theorem exists_iso (N : ℕ) : ∃ e : DC N ≃ₗ[ℂ] (PF N → ℂ), ∀ t (σ : Equiv.Perm (Fin N)) z,
    e (dact !![1, 0; 0, t] σ z) = Tp t σ (e z) := by
  obtain ⟨s, h1, h2⟩ := exists_section N
  have hsurj := Psi_surj s h1 h2
  have : FiniteDimensional ℂ (DC N) := HM410.DC_finite N
  have hle : Module.finrank ℂ (PF N → ℂ) ≤ Module.finrank ℂ (DC N) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hcard : Module.finrank ℂ (PF N → ℂ) = (PF N).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have heq : Module.finrank ℂ (DC N) = Module.finrank ℂ (PF N → ℂ) :=
    le_antisymm (hcard ▸ finrank_le N) hle
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj
  refine ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun t σ z => ?_⟩
  change Phi N (s (dact !![1, 0; 0, t] σ z)) = Tp t σ (Phi N (s z))
  rw [h2, Phi_equi]

/-- Haiman, Proposition 3.13, for every `N` -/
theorem haimanOne (N : ℕ) : HaimanOne N := by
  intro σ t
  obtain ⟨e, he⟩ := exists_iso N
  have h : Tp t σ = e.conj (dact !![1, 0; 0, t] σ) := by
    refine LinearMap.ext fun φ => ?_
    rw [LinearEquiv.conj_apply_apply, he, LinearEquiv.apply_symm_apply]
  unfold Dl
  rw [← trace_Tp, h, LinearMap.trace_conj']

/-- the dimension is the number of parking functions -/
theorem finrank_eq (N : ℕ) : Module.finrank ℂ (DC N) = (PF N).card := by
  obtain ⟨e, _⟩ := exists_iso N
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- the premise of Corollary 4.10 -/
theorem haimanMinus (N : ℕ) : HM410.HaimanMinus N := HM410.minus_of_one (haimanOne N)

end trace
end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section graded
variable {N : ℕ}

theorem two_pow_cancel {a d : ℕ} {c : ℂ} (hc : c ≠ 0) (h : (2 : ℂ) ^ a * c = 2 ^ d * c) : a = d := by
  have h6 : (2 : ℂ) ^ a = 2 ^ d := mul_right_cancel₀ hc h
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h6)

theorem ofDegree_one (d : ℕ) (z : DC N) (h : dact !![1, 0; 0, 2] 1 z = (2 : ℂ) ^ d • z) : OfDegree N 1 d z := by
  obtain ⟨s, h1, h2⟩ := exists_section N
  refine ⟨s z, h1 z, fun m hm => ?_⟩
  have h3 : pact !![1, 0; 0, 2] 1 (s z) = (2 : ℂ) ^ d • s z := by rw [← h2, h, map_smul]
  have h4 := congrArg (co m) h3
  rw [coeff_pact, map_smul, one_pow, one_mul, smul_eq_mul] at h4
  exact two_pow_cancel (mem_supp.mp hm) h4

theorem ofDegree_zero (d : ℕ) (z : DC N) (h : dact !![2, 0; 0, 1] 1 z = (2 : ℂ) ^ d • z) : OfDegree N 0 d z := by
  obtain ⟨s, h1, h2⟩ := exists_section N
  refine ⟨s z, h1 z, fun m hm => ?_⟩
  have h3 : pact !![2, 0; 0, 1] 1 (s z) = (2 : ℂ) ^ d • s z := by rw [← h2, h, map_smul]
  have h4 := congrArg (co m) h3
  rw [coeff_pact, map_smul, one_pow, mul_one, smul_eq_mul] at h4
  exact two_pow_cancel (mem_supp.mp hm) h4

theorem dact_dact (M M' : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Equiv.Perm (Fin N)) (z : DC N) :
    dact M σ (dact M' τ z) = dact (M * M') (σ * τ) z := by
  rw [← Module.End.mul_apply, dact_mul]

/-- the degree of a parking function -/
theorem deg_eq (f : PF N) : ((N * (N - 1) / 2 - ∑ i, ((f.1 i : Fin N) : ℕ) : ℕ) : ℤ) =
    ∑ i : Fin N, (((i : ℕ) : ℤ) - ((f.1 i : ℕ) : ℤ)) := by
  have hf : f.1 ∈ PFix N 1 := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp f.2).2, fun i => rfl⟩
  have h1 := park_le hf
  have h2 : ∑ i : Fin N, (i : ℕ) = N * (N - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) N, Finset.sum_range_id]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h2, Nat.cast_sub h1]

/-- **Haiman, Proposition 3.13, as an isomorphism of graded modules**: the ring has a basis `b_f`, `f` a parking function, with
`σ b_f = sgn(σ) b_(σ f)`, and `b_f` has the degree `∑ (i - f(i))` in the variables of one of the two alphabets. -/
theorem graded_basis (N : ℕ) (j : Fin 2) : ∃ b : Module.Basis (PF N) ℂ (DC N),
    (∀ (σ : Equiv.Perm (Fin N)) (f f' : PF N), (∀ i, f'.1 (σ i) = f.1 i) →
      dact 1 σ (b f) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • b f') ∧
    ∀ f : PF N, ∃ d : ℕ, (d : ℤ) = ∑ i : Fin N, (((i : ℕ) : ℤ) - ((f.1 i : ℕ) : ℤ)) ∧ OfDegree N j d (b f) := by
  obtain ⟨e, he⟩ := exists_iso N
  let b : Module.Basis (PF N) ℂ (DC N) := Module.Basis.ofEquivFun e
  have hb : ∀ f, e (b f) = Pi.single f 1 := fun f => by
    have h := congrFun (Module.Basis.coe_ofEquivFun e) f
    rw [show b f = _ from h, e.apply_symm_apply]
  have h1 : ∀ (σ : Equiv.Perm (Fin N)) (f f' : PF N), (∀ i, f'.1 (σ i) = f.1 i) →
      dact 1 σ (b f) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • b f' := by
    intro σ f f' hff
    apply e.injective
    rw [one_diag, he, map_smul, hb, hb]
    funext g
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) * 1 ^ _ * (Pi.single f (1 : ℂ) : PF N → ℂ) (pfc σ g) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Pi.single f' (1 : ℂ) : PF N → ℂ) g
    rw [one_pow, mul_one]
    congr 1
    by_cases hg : g = f'
    · have : pfc σ g = f := Subtype.ext (funext fun i => by rw [hg]; exact hff i)
      rw [this, hg, Pi.single_eq_same, Pi.single_eq_same]
    · have : pfc σ g ≠ f := fun h => hg (Subtype.ext (funext fun i => by
        obtain ⟨k, rfl⟩ := σ.surjective i
        exact (congrFun (congrArg Subtype.val h) k).trans (hff k).symm))
      rw [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hg]
  have h2 : ∀ f : PF N, dact !![1, 0; 0, 2] 1 (b f) =
      (2 : ℂ) ^ (N * (N - 1) / 2 - ∑ i, ((f.1 i : Fin N) : ℕ)) • b f := by
    intro f
    apply e.injective
    rw [he, map_smul, hb]
    funext g
    change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) : ℤ) : ℂ) * 2 ^ (N * (N - 1) / 2 - ∑ i, ((g.1 i : Fin N) : ℕ)) *
      (Pi.single f (1 : ℂ) : PF N → ℂ) (pfc 1 g) = 2 ^ (N * (N - 1) / 2 - ∑ i, ((f.1 i : Fin N) : ℕ)) * (Pi.single f (1 : ℂ) : PF N → ℂ) g
    have h3 : pfc 1 g = g := rfl
    rw [h3, Equiv.Perm.sign_one]
    by_cases hg : g = f
    · rw [hg]; simp
    · rw [Pi.single_eq_of_ne hg, mul_zero, mul_zero]
  have hj : j = 1 ∨ j = 0 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · exact ⟨b, h1, fun f => ⟨_, deg_eq f, ofDegree_one _ _ (h2 f)⟩⟩
  · have hinv : Function.Involutive (dact (N := N) !![0, 1; 1, 0] 1) := by
      intro z
      have e1 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
        ext i k; fin_cases i <;> fin_cases k <;> simp
      rw [dact_dact, e1, mul_one, dact_one]; rfl
    let w : DC N ≃ₗ[ℂ] DC N := LinearEquiv.ofInvolutive _ hinv
    have hw : ∀ f, (b.map w) f = dact !![0, 1; 1, 0] 1 (b f) := fun f => rfl
    refine ⟨b.map w, fun σ f f' hff => ?_, fun f => ⟨_, deg_eq f, ofDegree_zero _ _ ?_⟩⟩
    · rw [hw, hw, dact_dact, one_mul, mul_one, ← map_smul, ← h1 σ f f' hff, dact_dact, mul_one, one_mul]
    · have e2 : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = !![0, 1; 1, 0] * !![1, 0; 0, 2] := by
        ext i k; fin_cases i <;> fin_cases k <;> simp
      rw [hw, dact_dact, e2, ← dact_dact, h2, map_smul]

/-- the trace formula of Proposition 3.13 for the bigraded character, for each of the two degrees -/
theorem trace_formula (N : ℕ) (σ : Equiv.Perm (Fin N)) (t : ℂ) :
    MvPolynomial.eval ![1, t] (JV134.BiCh σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, t ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ)) ∧
    MvPolynomial.eval ![t, 1] (JV134.BiCh σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, t ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ)) := by
  have h1 : MvPolynomial.eval ![1, t] (JV134.BiCh σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, t ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ)) := by
    rw [JV134.BiCh_eval]; exact haimanOne N σ t
  refine ⟨h1, ?_⟩
  rw [← h1, JV134.BiCh_eval, JV134.BiCh_eval]
  have e : (!![t, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] * !![1, 0; 0, t] * !![0, 1; 1, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp
  rw [e]
  refine Dl_conj _ _ _ ?_ σ
  ext i k; fin_cases i <;> fin_cases k <;> simp

end graded
end HAIM313

namespace HAIM313
open Finset F16 F18 F48 Conj86 P4TR DC13
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the standard Coxeter system of `S_(n+1)` exists, with each of the two colourings of its diagram -/
theorem system_exists {n : ℕ} (hn : 0 < n) : ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))),
    (∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) ∧ ∀ c : Bool, ∃ χ : Bicolouring cs, χ.colour ⟨0, hn⟩ = c := by
  obtain ⟨cs, hcs⟩ := NFPOSAux.typeASystem hn
  refine ⟨cs, hcs, fun c => ⟨⟨fun i => xor c (decide ((i : ℕ) % 2 = 1)), fun i j hij => ?_⟩, by simp⟩⟩
  rw [hcs, hcs]
  have h1 : (i : ℕ) % 2 = (j : ℕ) % 2 := by
    have := Bool.xor_right_inj.mp hij
    rw [decide_eq_decide] at this
    omega
  rcases eq_or_ne i j with rfl | hne
  · exact Commute.refl _
  · have h2 : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
    refine (Equiv.Perm.disjoint_iff_disjoint_support.mpr ?_).commute
    rw [Finset.disjoint_left]
    intro x hx hy
    have h3 := Equiv.Perm.support_swap (show i.castSucc ≠ i.succ from (Fin.castSucc_lt_succ).ne)
    have h4 := Equiv.Perm.support_swap (show j.castSucc ≠ j.succ from (Fin.castSucc_lt_succ).ne)
    rw [h3] at hx
    rw [h4] at hy
    simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hx hy
    omega

/-- **Corollary 4.10 of the earlier paper on fixed complexes and reflection traces, no premise** -/
theorem cor410 {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (F : Refl) (σ : Equiv.Perm (Fin (n + 1))) :
    (∃ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), ∀ v, (g v).1 = Tmap χ F σ v.1) ∧
    ∀ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), (∀ v, (g v).1 = Tmap χ F σ v.1) →
      (∃ φ, LTJ.Induced (QA hn cs χ) g φ) ∧
      ∀ φ, LTJ.Induced (QA hn cs χ) g φ → ∀ LS : ℚ,
        LS = LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * LTJ.sg (LTJ.nJ' (QA hn cs χ) F) →
        (LS : ℂ) = MvPolynomial.eval ![1, -1] (JV134.BiCh σ) ∧
        (eN σ = 0 → LS = (-1) ^ ((n + 1 - oN σ) / 2) * zz (oN σ)) ∧
        (1 ≤ eN σ → LS = (-1) ^ (eN σ + (n + 1 - oN σ) / 2) * zz (oN σ) * ((bN σ : ℚ) + 1) *
          (((n + 1 : ℕ) : ℚ) + 1) ^ (eN σ - 1)) := by
  have h := HM410.hom_val hn cs hcs χ F σ
  refine ⟨h.1, fun g hg => ⟨((h.2 g hg).1), fun φ hφ LS hLS => ?_⟩⟩
  have h1 : LS = HM410.val410 σ := hLS.trans ((h.2 g hg).2 φ hφ)
  refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩
  · rw [h1, (trace_formula (n + 1) σ (-1)).1, HM410.park_val]
  · rw [h1]; unfold HM410.val410 reflVal; rw [h0]; simp
  · have h2 : eN σ ≠ 0 := by omega
    rw [h1]; unfold HM410.val410 reflVal; rw [ite_eq_right h2]; ring

/-- the value of the vertex map of a reflection `S R^k` of the dihedral group, no premise -/
theorem refl_dih {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (k : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    ∀ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), (∀ v, (g v).1 = RT.Dih χ true k w v.1) →
      (∃ φ, LTJ.Induced (QA hn cs χ) g φ) ∧ ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
        ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * RT.DihS (QA hn cs χ) true k : ℚ) : ℂ) =
          Dl !![1, 0; 0, -1] w := by
  have h1 := haimanOne (n + 1)
  have haut := RT.dih_aut (QA hn cs χ) true k w
  refine fun g hg => ⟨RT.induced_of haut hg, fun φ hφ => ?_⟩
  have key : ∀ (F : Refl) (i f : ℕ), k = i + (f + i) → (∀ v, Tmap χ F w v = RT.Dih χ true f w v) →
      LTJ.sg (LTJ.nJ' (QA hn cs χ) F) = RT.DihS (QA hn cs χ) true k →
      ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * RT.DihS (QA hn cs χ) true k : ℚ) : ℂ) =
        Dl !![1, 0; 0, -1] w := by
    intro F i f hk hF hs
    obtain ⟨⟨g', hg'⟩, h3⟩ := refl_half hn cs hcs χ h1 F w
    obtain ⟨⟨φ', hφ'⟩, h4⟩ := h3 g' hg'
    obtain ⟨h, hh⟩ := RT.perm_of (F52.Shared.rx_iter_isSimpAut (QA hn cs χ) i)
    have ht := RT.trace_conj haut (F52.Shared.rx_iter_isSimpAut (QA hn cs χ) i) (RT.dih_aut (QA hn cs χ) true f w) hg hh
      (fun v => (hg' v).trans (hF _)) (fun v => Subtype.ext (by
        rw [hh, hg, hg', hh, hk]
        exact (RT.dih_conj (QA hn cs χ) i f w v.2).trans (hF _).symm)) φ φ' hφ hφ'
    have h5 := h4 φ' hφ'
    rw [ht, ← hs, h5, HM410.Fm_eq, Dl_refl]
  rcases Nat.even_or_odd' k with ⟨i, hi | hi⟩
  · refine key Refl.S i 0 (by omega) (fun v => rfl) ?_
    unfold RT.DihS; rw [hi, mul_assoc, pow_mul]; simp
  · refine key Refl.SR i 1 (by omega) (fun v => rfl) ?_
    rw [RT.sg_nJ]; unfold RT.DihS; rw [hi, add_mul, one_mul, pow_add, mul_assoc 2, pow_mul]; simp

/-- **the equality of 4.10 for every reflection of the dihedral group, no premise** -/
theorem all_reflections {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (k : ZMod (n + 1 + 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    (∃ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (.sr k, σ)) φ) ∧
    ∀ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (.sr k, σ)) φ →
      ((LinearMap.trace ℚ _ (φ n) * JV134.Sig cs χ (.sr k) : ℚ) : ℂ) = MvPolynomial.eval ![1, -1] (JV134.BiCh σ) := by
  have h := refl_dih hn cs hcs χ k.val σ (JV134.cpfA hn cs χ (.sr k, σ)) (JV134.dihA_val hn cs χ true k σ)
  refine ⟨h.1, fun φ hφ => ?_⟩
  have h3 := h.2 φ hφ
  have hc : Fintype.card (QA hn cs χ).B = n := Fintype.card_fin n
  have hS : JV134.Sig cs χ (.sr k) = RT.DihS (QA hn cs χ) true k.val := JV134.Sig_val hn cs χ true k
  rw [hc, ← hS] at h3
  rw [h3, JV134.BiCh_eval]

end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

section cyclic
variable {N : ℕ}

/-- the parking condition for functions with values modulo `N + 1` -/
def Good (g : Fin N → ZMod (N + 1)) : Prop := ∀ u ≤ N, u ≤ (univ.filter fun i => (g i).val < u).card

/-- the number of letters with a value in `0, .., t - 1`, counted around the circle -/
noncomputable def Cn (g : Fin N → ZMod (N + 1)) (t : ℕ) : ℕ :=
  ∑ v ∈ range t, (univ.filter fun i => g i = (v : ZMod (N + 1))).card

theorem Cn_shift (g : Fin N → ZMod (N + 1)) (s u : ℕ) (hu : u ≤ N + 1) :
    Cn g s + (univ.filter fun i => (g i - (s : ZMod (N + 1))).val < u).card = Cn g (s + u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 : (univ.filter fun i => (g i - (s : ZMod (N + 1))).val < u + 1) =
        (univ.filter fun i => (g i - (s : ZMod (N + 1))).val < u) ∪ (univ.filter fun i => g i = ((s + u : ℕ) : ZMod (N + 1))) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union]
      have h2 : g i = ((s + u : ℕ) : ZMod (N + 1)) ↔ (g i - (s : ZMod (N + 1))).val = u := by
        constructor
        · intro h
          rw [h, Nat.cast_add, add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
        · intro h
          have h3 := ZMod.natCast_zmod_val (g i - (s : ZMod (N + 1)))
          rw [h] at h3
          rw [Nat.cast_add, h3]; ring
      rw [h2]; omega
    have h2 : Disjoint (univ.filter fun i => (g i - (s : ZMod (N + 1))).val < u) (univ.filter fun i => g i = ((s + u : ℕ) : ZMod (N + 1))) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      have h3 := (mem_filter.mp hi).2
      rw [(mem_filter.mp hi').2, Nat.cast_add, add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)] at h3
      exact lt_irrefl _ h3
    rw [h1, card_union_of_disjoint h2, ← add_assoc, ih (by omega), ← add_assoc]
    unfold Cn
    rw [Finset.sum_range_succ]

theorem Cn_period (g : Fin N → ZMod (N + 1)) (s : ℕ) : Cn g (s + (N + 1)) = Cn g s + N := by
  rw [← Cn_shift g s (N + 1) (le_refl _)]
  congr 1
  rw [Finset.filter_true_of_mem fun i _ => ZMod.val_lt _, card_univ, Fintype.card_fin]

theorem good_iff (g : Fin N → ZMod (N + 1)) (s : ℕ) :
    Good (fun i => g i - (s : ZMod (N + 1))) ↔ ∀ u ≤ N, Cn g s + u ≤ Cn g (s + u) := by
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [← Cn_shift g s u (by omega)]
  exact (Nat.add_le_add_iff_left).symm

theorem good_exists (g : Fin N → ZMod (N + 1)) : ∃ s < N + 1, Good (fun i => g i - (s : ZMod (N + 1))) := by
  have hex : ∃ s, s < N + 1 ∧ ∀ t < N + 1, (Cn g s : ℤ) - s ≤ (Cn g t : ℤ) - t := by
    obtain ⟨s, hs, h⟩ := (range (N + 1)).exists_min_image (fun t => (Cn g t : ℤ) - t) ⟨0, by simp⟩
    exact ⟨s, mem_range.mp hs, fun t ht => h t (mem_range.mpr ht)⟩
  have h1 := Nat.find_spec hex
  have h2 : ∀ t < Nat.find hex, (Cn g (Nat.find hex) : ℤ) - (Nat.find hex : ℕ) < (Cn g t : ℤ) - t := by
    intro t ht
    have h3 := Nat.find_min hex ht
    push Not at h3
    obtain ⟨t', ht', h4⟩ := h3 (ht.trans h1.1)
    exact lt_of_le_of_lt (h1.2 t' ht') h4
  generalize Nat.find hex = s at h1 h2
  refine ⟨s, h1.1, (good_iff g s).mpr fun u hu => ?_⟩
  rcases Nat.lt_or_ge (s + u) (N + 1) with h | h
  · have := h1.2 (s + u) h; push_cast at this; omega
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    have h3 := h2 t (by omega)
    have h4 := Cn_period g t
    rw [show s + u = t + (N + 1) by omega, h4]
    omega

theorem good_unique (g : Fin N → ZMod (N + 1)) {s s' : ℕ} (hs : s < N + 1) (hs' : s' < N + 1)
    (h : Good (fun i => g i - (s : ZMod (N + 1)))) (h' : Good (fun i => g i - (s' : ZMod (N + 1)))) : s = s' := by
  rw [good_iff] at h h'
  have key : ∀ {a b : ℕ}, a < b → b < N + 1 → (∀ u ≤ N, Cn g a + u ≤ Cn g (a + u)) → (∀ u ≤ N, Cn g b + u ≤ Cn g (b + u)) → False := by
    intro a b hab hb ha hb'
    have h1 := ha (b - a) (by omega)
    have h2 := hb' (N + 1 - (b - a)) (by omega)
    rw [show a + (b - a) = b by omega] at h1
    rw [show b + (N + 1 - (b - a)) = a + (N + 1) by omega, Cn_period] at h2
    omega
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact (key h1 hs' h h').elim
  · exact h1
  · exact (key h1 hs h' h).elim

theorem card_good (N : ℕ) : Fintype.card {g : Fin N → ZMod (N + 1) // Good g} * (N + 1) = (N + 1) ^ N := by
  let F : {g : Fin N → ZMod (N + 1) // Good g} × Fin (N + 1) → (Fin N → ZMod (N + 1)) :=
    fun p i => p.1.1 i + ((p.2 : ℕ) : ZMod (N + 1))
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨g, hg⟩, s⟩ ⟨⟨g', hg'⟩, s'⟩ h
      have h1 : ∀ i, g i + ((s : ℕ) : ZMod (N + 1)) = g' i + ((s' : ℕ) : ZMod (N + 1)) := fun i => congrFun h i
      have e1 : (fun i => (g i + ((s : ℕ) : ZMod (N + 1))) - ((s : ℕ) : ZMod (N + 1))) = g := by funext i; ring
      have e2 : (fun i => (g i + ((s : ℕ) : ZMod (N + 1))) - ((s' : ℕ) : ZMod (N + 1))) = g' := by funext i; rw [h1]; ring
      have h2 : (s : ℕ) = s' := good_unique (fun i => g i + ((s : ℕ) : ZMod (N + 1))) s.isLt s'.isLt (by rw [e1]; exact hg) (by rw [e2]; exact hg')
      have h3 : s = s' := Fin.ext h2
      subst h3
      have h4 : g = g' := by rw [← e1, ← e2]
      subst h4; rfl
    · intro g
      obtain ⟨s, hs, h⟩ := good_exists g
      exact ⟨⟨⟨_, h⟩, ⟨s, hs⟩⟩, funext fun i => by simp [F]⟩
  have h := Fintype.card_of_bijective hF
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact h

theorem card_PF_good (N : ℕ) : (PF N).card = Fintype.card {g : Fin N → ZMod (N + 1) // Good g} := by
  rw [← Fintype.card_coe]
  have hval : ∀ (f : Fin N → Fin N) i, (((f i : Fin N) : ℕ) : ZMod (N + 1)).val = (f i : ℕ) := fun f i =>
    ZMod.val_natCast_of_lt (by have := (f i).isLt; omega)
  refine Fintype.card_of_bijective (f := fun f : PF N => (⟨fun i => ((f.1 i : ℕ) : ZMod (N + 1)), fun u hu => by
    simp only [hval]; exact (mem_filter.mp f.2).2 u hu⟩ : {g : Fin N → ZMod (N + 1) // Good g})) ⟨fun f f' h => ?_, ?_⟩
  · refine Subtype.ext (funext fun i => Fin.ext ?_)
    have h1 := congrArg ZMod.val (congrFun (congrArg Subtype.val h) i)
    simpa only [hval] using h1
  · rintro ⟨g, hg⟩
    have h1 : ∀ i, (g i).val < N := by
      have h2 := hg N (le_refl _)
      have h3 : (univ.filter fun i => (g i).val < N) = univ :=
        Finset.eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using h2))
      intro i
      have h4 : i ∈ (univ.filter fun i => (g i).val < N) := by rw [h3]; exact mem_univ i
      exact (mem_filter.mp h4).2
    refine ⟨⟨fun i => ⟨(g i).val, h1 i⟩, mem_filter.mpr ⟨mem_univ _, hg⟩⟩, Subtype.ext (funext fun i => ?_)⟩
    exact ZMod.natCast_zmod_val (g i)

/-- the number of parking functions -/
theorem card_PF (N : ℕ) (hN : 0 < N) : (PF N).card = (N + 1) ^ (N - 1) := by
  have h := card_good N
  rw [← card_PF_good] at h
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

/-- **the dimension of the diagonal coinvariant ring** -/
theorem finrank_closed (N : ℕ) (hN : 0 < N) : Module.finrank ℂ (DC N) = (N + 1) ^ (N - 1) := by
  rw [finrank_eq, card_PF N hN]

end cyclic
end HAIM313

namespace HAIM313
open Finset F16 F18 P4TR DC13
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The earlier paper on twisted integral duality, Corollary 9.44, with ONE cited premise left (`HaimanInv`: Garsia-Haiman 1996, Theorem 3.5, with Haiman 2002, Theorem 3.10) -/
theorem cor944_of_inv {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs)
    (h2 : HaimanInv (n + 1)) (F : DihedralGroup (n + 1 + 2)) (σ : Equiv.Perm (Fin (n + 1))) (l1 l2 : ℂ)
    (hl : ((JV134.rhoR (n + 1) F).map Complex.ofRealHom).charpoly = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2)) :
    (∃ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (F, σ)) φ) ∧
    ∀ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (F, σ)) φ →
      ((LinearMap.trace ℚ _ (φ n) * JV134.Sig cs χ F : ℚ) : ℂ) = Dl (JV134.rho1 (n + 1) F) σ ∧
      ((LinearMap.trace ℚ _ (φ n) * JV134.Sig cs χ F : ℚ) : ℂ) = MvPolynomial.eval ![l1, l2] (JV134.BiCh σ) := by
  have a := JV134.jv13 hn cs hcs χ (haimanOne (n + 1)) h2 F σ
  have b := JV134.jv14 hn cs hcs χ (haimanOne (n + 1)) h2 F σ l1 l2 hl
  exact ⟨a.1, fun φ hφ => ⟨a.2 φ hφ, b.2 φ hφ⟩⟩

end HAIM313

namespace HAIM313
open Finset DC13
open scoped Classical

/-- `Δ(σ)` is symmetric in `q` and `t` -/
theorem bich_symm (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (JV134.BiCh σ) = JV134.BiCh σ := by
  have key : ∀ a b : ℂ, MvPolynomial.eval ![b, a] (JV134.BiCh σ) = MvPolynomial.eval ![a, b] (JV134.BiCh σ) := by
    intro a b
    rw [JV134.BiCh_eval, JV134.BiCh_eval]
    have e : (!![b, 0; 0, a] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] * !![a, 0; 0, b] * !![0, 1; 1, 0] := by
      ext i k; fin_cases i <;> fin_cases k <;> simp
    rw [e]
    refine Dl_conj _ _ _ ?_ σ
    ext i k; fin_cases i <;> fin_cases k <;> simp
  refine MvPolynomial.funext fun x => ?_
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  have hy : x ∘ (Equiv.swap (0 : Fin 2) 1) = ![x 1, x 0] := by funext i; fin_cases i <;> simp
  rw [MvPolynomial.eval_rename, hy]
  conv_rhs => rw [hx]
  exact key (x 0) (x 1)

/-- the right side of 4.10 as a signed count (step 2 of the printed proof) -/
theorem signed_count (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.eval ![1, -1] (JV134.BiCh σ) =
      (-1) ^ (eN σ + N.choose 2) * ∑ f ∈ PFix N σ, (-1 : ℂ) ^ (∑ i, (f i : ℕ)) := by
  have h1 : ((Equiv.Perm.sign σ : ℤ) : ℂ) = (-1) ^ (eN σ) := by exact_mod_cast sign_eN σ
  rw [(trace_formula N σ (-1)).1, h1, pow_add, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (park_le hf)
  rw [Nat.choose_two_right, hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
  simp

/-- `R^j S R^(-j) = S R^(-2j)` -/
theorem conj_S {m : ℕ} (j : ZMod m) : (.r j * .sr 0 * (.r j)⁻¹ : DihedralGroup m) = .sr (-2 * j) := by
  have h : (.r j : DihedralGroup m)⁻¹ = .r (-j) := rfl
  rw [h, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring

/-- `R^j (S R) R^(-j) = S R^(1 - 2j)` -/
theorem conj_SR {m : ℕ} (j : ZMod m) : (.r j * .sr 1 * (.r j)⁻¹ : DihedralGroup m) = .sr (1 - 2 * j) := by
  have h : (.r j : DihedralGroup m)⁻¹ = .r (-j) := rfl
  rw [h, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring

/-- every reflection of the dihedral group is conjugate in it to `S` or to `S R` -/
theorem refl_conj {m : ℕ} [NeZero m] (k : ZMod m) :
    ∃ j : ZMod m, (.sr k : DihedralGroup m) = .r j * .sr 0 * (.r j)⁻¹ ∨ (.sr k : DihedralGroup m) = .r j * .sr 1 * (.r j)⁻¹ := by
  have hk : ((k.val : ℕ) : ZMod m) = k := ZMod.natCast_zmod_val k
  rcases Nat.even_or_odd' k.val with ⟨i, hi | hi⟩
  · refine ⟨-(i : ZMod m), Or.inl ?_⟩
    rw [conj_S, ← hk, hi]; congr 1; push_cast; ring
  · refine ⟨-(i : ZMod m), Or.inr ?_⟩
    rw [conj_SR, ← hk, hi]; congr 1; push_cast; ring

/-- `ρ₁(F)` has the eigenvalues `1` and `-1` for every reflection `F` -/
theorem refl_charpoly (N : ℕ) (k : ZMod (N + 2)) :
    ((JV134.rhoR N (.sr k)).map Complex.ofRealHom).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
  have e1 : JV134.rhoR N (.sr k) = !![1, 0; 0, -1] * JV134.Rot (k.val * (2 * Real.pi / (N + 2))) :=
    congrArg (fun M => (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * M) (JV134.Rot_pow _ _)
  have h3 := Complex.sin_sq_add_cos_sq ((k.val * (2 * Real.pi / (N + 2)) : ℝ) : ℂ)
  rw [e1, Matrix.charpoly_fin_two]
  have ht : ((!![1, 0; 0, -1] * JV134.Rot (k.val * (2 * Real.pi / (N + 2)))).map Complex.ofRealHom).trace = 0 := by
    rw [Matrix.trace_fin_two]
    simp [JV134.Rot]
  have hd : ((!![1, 0; 0, -1] * JV134.Rot (k.val * (2 * Real.pi / (N + 2)))).map Complex.ofRealHom).det = -1 := by
    rw [Matrix.det_fin_two]
    simp only [JV134.Rot, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofRealHom_eq_coe]
    push_cast at h3 ⊢
    linear_combination (-1 : ℂ) * h3
  rw [ht, hd]
  simp only [map_zero, map_neg, map_one]
  ring

end HAIM313

namespace HAIM313
open Finset F16 F18 P4TR DC13
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Conjecture 1.4 for every reflection `F` of the dihedral group, no premise**: `(Λ Σ)(F, σ) = Δ(σ)` at `q = λ₁`, `t = λ₂`,
the eigenvalues of `ρ₁(F)`; these are `1` and `-1`, in either order. -/
theorem conj14_reflections {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (k : ZMod (n + 1 + 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    (∃ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (.sr k, σ)) φ) ∧
    ∀ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (.sr k, σ)) φ → ∀ l1 l2 : ℂ,
      ((JV134.rhoR (n + 1) (.sr k)).map Complex.ofRealHom).charpoly = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) →
      ((LinearMap.trace ℚ _ (φ n) * JV134.Sig cs χ (.sr k) : ℚ) : ℂ) = MvPolynomial.eval ![l1, l2] (JV134.BiCh σ) := by
  have h := all_reflections hn cs hcs χ k σ
  refine ⟨h.1, fun φ hφ l1 l2 hl => ?_⟩
  rw [h.2 φ hφ, ← JV134.Dl_eig (n + 1) (.sr k) σ l1 l2 hl]
  exact (JV134.Dl_eig (n + 1) (.sr k) σ 1 (-1) (refl_charpoly (n + 1) k)).symm

end HAIM313

namespace HAIM313
open Finset F16 F18 P4TR DC13
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the rule of Remark 8.3 for the character of the diagonal coinvariants: its value at `q = -t = 1` is not zero and has the
sign `(-1)^(r + (N - a)/2)`, `a` and `r` the numbers of the cycles of odd and of even length -/
theorem sign_rule (N : ℕ) (σ : Equiv.Perm (Fin N)) : ∃ r : ℚ, 0 < r ∧
    MvPolynomial.eval ![1, -1] (JV134.BiCh σ) = (((-1) ^ (eN σ + (N - oN σ) / 2) * r : ℚ) : ℂ) := by
  refine ⟨reflVal σ, ?_, ?_⟩
  · unfold reflVal
    have h := ZZ.zz_pos (oN σ)
    split_ifs
    · simpa using h
    · positivity
  · rw [(trace_formula N σ (-1)).1, HM410.park_val]; rfl

/-- (2) `Δ(σ)` is symmetric, its values at `q = 1`, and the
signed count of step 2; (4) the Coxeter system and both colourings exist;
(5) Corollary 4.10 for `S` and `S R`, with the two value formulas; (6) every reflection `S R^k` of the dihedral group is conjugate to
`S` or `S R`, `ρ₁` has the eigenvalues `1` and `-1` there, and the equality of Conjecture 1.4 holds there; (7) the sign rule.
No premise. -/
theorem unitProof_HAIM313 :
    (∀ (N : ℕ) (j : Fin 2), ∃ b : Module.Basis (PF N) ℂ (DC N),
      (∀ (σ : Equiv.Perm (Fin N)) (f f' : PF N), (∀ i, f'.1 (σ i) = f.1 i) →
        dact 1 σ (b f) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • b f') ∧
      ∀ f : PF N, ∃ d : ℕ, (d : ℤ) = ∑ i : Fin N, (((i : ℕ) : ℤ) - ((f.1 i : ℕ) : ℤ)) ∧ OfDegree N j d (b f)) ∧
    (∀ (N : ℕ) (σ : Equiv.Perm (Fin N)),
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (JV134.BiCh σ) = JV134.BiCh σ ∧
      (∀ t : ℂ, MvPolynomial.eval ![1, t] (JV134.BiCh σ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ f ∈ PFix N σ, t ^ (N * (N - 1) / 2 - ∑ i, (f i : ℕ))) ∧
      MvPolynomial.eval ![1, -1] (JV134.BiCh σ) =
        (-1) ^ (eN σ + N.choose 2) * ∑ f ∈ PFix N σ, (-1 : ℂ) ^ (∑ i, (f i : ℕ))) ∧
    (∀ N : ℕ, HaimanOne N ∧ HM410.HaimanMinus N) ∧
    (∀ (n : ℕ) (hn : 0 < n), ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))),
      (∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) ∧ ∀ c : Bool, ∃ χ : Bicolouring cs, χ.colour ⟨0, hn⟩ = c) ∧
    (∀ (n : ℕ) (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))),
      (∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) → ∀ (χ : Bicolouring cs) (F : Refl) (σ : Equiv.Perm (Fin (n + 1))),
        (∃ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), ∀ v, (g v).1 = Tmap χ F σ v.1) ∧
        ∀ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), (∀ v, (g v).1 = Tmap χ F σ v.1) →
          (∃ φ, LTJ.Induced (QA hn cs χ) g φ) ∧
          ∀ φ, LTJ.Induced (QA hn cs χ) g φ → ∀ LS : ℚ,
            LS = LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * LTJ.sg (LTJ.nJ' (QA hn cs χ) F) →
            (LS : ℂ) = MvPolynomial.eval ![1, -1] (JV134.BiCh σ) ∧
            (eN σ = 0 → LS = (-1) ^ ((n + 1 - oN σ) / 2) * zz (oN σ)) ∧
            (1 ≤ eN σ → LS = (-1) ^ (eN σ + (n + 1 - oN σ) / 2) * zz (oN σ) * ((bN σ : ℚ) + 1) *
              (((n + 1 : ℕ) : ℚ) + 1) ^ (eN σ - 1))) ∧
    (∀ (n : ℕ) (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))),
      (∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) → ∀ (χ : Bicolouring cs) (k : ZMod (n + 1 + 2)),
        (∃ j : ZMod (n + 1 + 2), (.sr k : DihedralGroup (n + 1 + 2)) = .r j * .sr 0 * (.r j)⁻¹ ∨
          (.sr k : DihedralGroup (n + 1 + 2)) = .r j * .sr 1 * (.r j)⁻¹) ∧
        ((JV134.rhoR (n + 1) (.sr k)).map Complex.ofRealHom).charpoly =
          (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) ∧
        ∀ σ : Equiv.Perm (Fin (n + 1)),
          (∃ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (.sr k, σ)) φ) ∧
          ∀ φ, LTJ.Induced (QA hn cs χ) (JV134.cpfA hn cs χ (.sr k, σ)) φ → ∀ l1 l2 : ℂ,
            ((JV134.rhoR (n + 1) (.sr k)).map Complex.ofRealHom).charpoly =
              (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) →
            ((LinearMap.trace ℚ _ (φ n) * JV134.Sig cs χ (.sr k) : ℚ) : ℂ) = MvPolynomial.eval ![l1, l2] (JV134.BiCh σ)) ∧
    (∀ (N : ℕ) (σ : Equiv.Perm (Fin N)), ∃ r : ℚ, 0 < r ∧
      MvPolynomial.eval ![1, -1] (JV134.BiCh σ) = (((-1) ^ (eN σ + (N - oN σ) / 2) * r : ℚ) : ℂ)) :=
  ⟨graded_basis, fun N σ => ⟨bich_symm N σ, fun t => (trace_formula N σ t).1, signed_count N σ⟩,
    fun N => ⟨haimanOne N, haimanMinus N⟩, fun _ hn => system_exists hn, fun _ hn cs hcs χ F σ => cor410 hn cs hcs χ F σ,
    fun n hn cs hcs χ k => ⟨refl_conj k, refl_charpoly (n + 1) k, fun σ => conj14_reflections hn cs hcs χ k σ⟩, sign_rule⟩

end HAIM313
