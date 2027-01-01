/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L98
open Module Polynomial

section Arr
variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq ι] [DecidableEq κ]

/-- The characteristic polynomial (Whitney sum) of the subspaces `f i`, `i ∈ I`, cut with the subspace `Z`. For hyperplanes `f i` that do not
contain `Z` this is the characteristic polynomial of the arrangement of the planes `Z ⊓ f i` in `Z`. -/
noncomputable def wh (f : ι → Submodule K V) (I : Finset ι) (Z : Submodule K V) : ℤ[X] :=
  ∑ S ∈ I.powerset, (-1) ^ S.card * X ^ finrank K (Z ⊓ S.inf f : Submodule K V)

open Classical in
/-- The part of the Whitney sum on the flats that lie in `H`. -/
noncomputable def whIn (f : ι → Submodule K V) (I : Finset ι) (Z H : Submodule K V) : ℤ[X] :=
  ∑ S ∈ I.powerset with Z ⊓ S.inf f ≤ H, (-1) ^ S.card * X ^ finrank K (Z ⊓ S.inf f : Submodule K V)

theorem finrank_inf_ker (F : Submodule K V) (lam : V →ₗ[K] K) (h : ¬ F ≤ LinearMap.ker lam) :
    finrank K (F ⊓ LinearMap.ker lam : Submodule K V) + 1 = finrank K F := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (lam.domRestrict F)
  have h2 : LinearMap.ker (lam.domRestrict F) = (LinearMap.ker lam).comap F.subtype := by
    ext x; simp
  have h3 : finrank K (LinearMap.ker (lam.domRestrict F)) = finrank K (F ⊓ LinearMap.ker lam : Submodule K V) := by
    rw [h2, ← Submodule.map_comap_subtype]
    exact (Submodule.finrank_map_subtype_eq _ _).symm
  have h4 : LinearMap.range (lam.domRestrict F) = ⊤ := by
    obtain ⟨x, hx, hx2⟩ := IsConcreteLE.not_le_iff_exists.mp h
    rw [LinearMap.range_eq_top]
    apply LinearMap.surjective
    intro h5
    exact hx2 (by have := LinearMap.congr_fun h5 ⟨x, hx⟩; simpa using this)
  rw [h4, finrank_top, finrank_self, h3] at h1
  omega

omit [DecidableEq ι] in
/-- **The section identity.** `t * chi(cut with ker lam) = chi + (t - 1) * (the part of chi on the flats in ker lam)`. -/
theorem section_identity (f : ι → Submodule K V) (I : Finset ι) (Z : Submodule K V) (lam : V →ₗ[K] K) :
    X * wh f I (Z ⊓ LinearMap.ker lam) = wh f I Z + (X - 1) * whIn f I Z (LinearMap.ker lam) := by
  classical
  unfold wh whIn
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h0 : Z ⊓ LinearMap.ker lam ⊓ S.inf f = (Z ⊓ S.inf f) ⊓ LinearMap.ker lam := by ac_rfl
  rw [h0]
  split_ifs with h
  · rw [inf_eq_left.mpr h]; ring
  · rw [← finrank_inf_ker _ lam h, pow_succ]; ring

omit [FiniteDimensional K V] in
theorem wh_insert (f : ι → Submodule K V) {I : Finset ι} {a : ι} (ha : a ∉ I) (Z : Submodule K V) :
    wh f (insert a I) Z = wh f I Z - wh f I (Z ⊓ f a) := by
  unfold wh
  rw [Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have h1 : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
  rw [Finset.card_insert_of_notMem h1, Finset.inf_insert, ← inf_assoc, pow_succ]; ring

omit [FiniteDimensional K V] in
theorem wh_zero (f : ι → Submodule K V) {I : Finset ι} {a : ι} (ha : a ∈ I) {Z : Submodule K V} (hZ : Z ≤ f a) : wh f I Z = 0 := by
  rw [← Finset.insert_erase ha, wh_insert f (Finset.notMem_erase a I), inf_eq_left.mpr hZ, sub_self]

omit [FiniteDimensional K V] in
theorem wh_image [DecidableEq (Submodule K V)] (f : ι → Submodule K V) (I : Finset ι) (Z : Submodule K V) : wh f I Z = wh id (I.image f) Z := by
  induction I using Finset.induction_on generalizing Z with
  | empty => simp only [wh, Finset.image_empty, Finset.powerset_empty, Finset.sum_singleton]; rw [Finset.inf_empty, Finset.inf_empty]; simp
  | insert a I ha ih =>
    rw [wh_insert f ha, Finset.image_insert, ih, ih]
    by_cases h : f a ∈ I.image f
    · rw [Finset.insert_eq_of_mem h, wh_zero id h (Z := Z ⊓ f a) inf_le_right, sub_zero]
    · rw [wh_insert id h]; rfl

omit [FiniteDimensional K V] in
theorem cut_inf (f : ι → Submodule K V) (Z : Submodule K V) (S : Finset ι) : Z ⊓ S.inf f = Z ⊓ S.inf (fun i => Z ⊓ f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty]
  | insert a S _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    calc Z ⊓ (f a ⊓ S.inf f) = f a ⊓ (Z ⊓ S.inf f) := by ac_rfl
      _ = f a ⊓ (Z ⊓ S.inf (fun i => Z ⊓ f i)) := by rw [ih]
      _ = Z ⊓ Z ⊓ (f a ⊓ S.inf (fun i => Z ⊓ f i)) := by rw [inf_idem]; ac_rfl
      _ = Z ⊓ ((Z ⊓ f a) ⊓ S.inf (fun i => Z ⊓ f i)) := by ac_rfl

omit [FiniteDimensional K V] in
theorem wh_cut (f : ι → Submodule K V) (I : Finset ι) (Z : Submodule K V) : wh f I Z = wh (fun i => Z ⊓ f i) I Z := by
  unfold wh
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← cut_inf]

omit [FiniteDimensional K V] in
/-- **Only the set of the cut planes counts.** -/
theorem wh_congr (f : ι → Submodule K V) (g : κ → Submodule K V) (I : Finset ι) (J : Finset κ) (Z : Submodule K V)
    (h1 : ∀ i ∈ I, ∃ j ∈ J, Z ⊓ f i = Z ⊓ g j) (h2 : ∀ j ∈ J, ∃ i ∈ I, Z ⊓ f i = Z ⊓ g j) : wh f I Z = wh g J Z := by
  classical
  rw [wh_cut f, wh_cut g, wh_image (fun i => Z ⊓ f i), wh_image (fun i => Z ⊓ g i)]
  have h3 : I.image (fun i => Z ⊓ f i) = J.image (fun j => Z ⊓ g j) := by
    ext S
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; obtain ⟨j, hj, h⟩ := h1 i hi; exact ⟨j, hj, h.symm⟩
    · rintro ⟨j, hj, rfl⟩; obtain ⟨i, hi, h⟩ := h2 j hj; exact ⟨i, hi, h⟩
  rw [h3]

end Arr

/-- **The last zero.** If `chi` of the large arrangement is `(t - 1) (t - a) (t - b) Q` and the part on the flats in the plane is a constant times `Q`, then
`chi` of the section is `(t - 1) (t - (a + b)) Q`. The constant is not an input: `t = 0` gives it. -/
theorem last_zero_sum {F C G Q : ℤ[X]} {a b c : ℤ} (h : X * G = F + (X - 1) * C) (hF : F = (X - 1) * ((X - Polynomial.C a) * (X - Polynomial.C b)) * Q)
    (hC : C = Polynomial.C c * Q) (hQ : Q.eval 0 ≠ 0) : G = (X - 1) * (X - Polynomial.C (a + b)) * Q := by
  have h1 : c = -(a * b) := by
    have h2 := congrArg (Polynomial.eval 0) h
    rw [hF, hC] at h2
    simp only [eval_mul, eval_X, zero_mul, eval_add, eval_sub, eval_one, eval_C, zero_sub] at h2
    have h3 : Q.eval 0 * (a * b + c) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hQ
    · linarith
  have h2 : X * G = X * ((X - 1) * (X - Polynomial.C (a + b)) * Q) := by
    rw [h, hF, hC, h1]; simp only [map_neg, map_mul, map_add]; ring
  exact mul_left_cancel₀ X_ne_zero h2

/-- The same with one factor `t - a` in place of two: no new zero occurs. -/
theorem last_zero_one {F C G Q : ℤ[X]} {a c : ℤ} (h : X * G = F + (X - 1) * C) (hF : F = (X - 1) * (X - Polynomial.C a) * Q)
    (hC : C = Polynomial.C c * Q) (hQ : Q.eval 0 ≠ 0) : G = (X - 1) * Q := by
  have h1 : c = a := by
    have h2 := congrArg (Polynomial.eval 0) h
    rw [hF, hC] at h2
    simp only [eval_mul, eval_X, zero_mul, eval_add, eval_sub, eval_one, eval_C, zero_sub] at h2
    have h3 : Q.eval 0 * (a - c) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hQ
    · linarith
  have h2 : X * G = X * ((X - 1) * Q) := by rw [h, hF, hC, h1]; ring
  exact mul_left_cancel₀ X_ne_zero h2

section Roots
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

/-- Roots of one length: squared length 2, integral products, closed under `γ + δ` for product `-1` and under the sign. -/
structure OneLength (Φ : Set E) : Prop where
  two : ∀ γ ∈ Φ, ⟪γ, γ⟫ = 2
  int : ∀ γ ∈ Φ, ∀ δ ∈ Φ, ∃ n : ℤ, ⟪γ, δ⟫ = n
  neg : ∀ γ ∈ Φ, -γ ∈ Φ
  add : ∀ γ ∈ Φ, ∀ δ ∈ Φ, ⟪γ, δ⟫ = -1 → γ + δ ∈ Φ

theorem OneLength.cases {Φ : Set E} (h : OneLength Φ) {γ δ : E} (hγ : γ ∈ Φ) (hδ : δ ∈ Φ) (h1 : γ ≠ δ) (h2 : γ ≠ -δ) (h3 : ⟪γ, δ⟫ ≠ 0) :
    ⟪γ, δ⟫ = 1 ∨ ⟪γ, δ⟫ = -1 := by
  obtain ⟨n, hn⟩ := h.int γ hγ δ hδ
  have e1 : 0 < ⟪γ - δ, γ - δ⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr h1)
  have e2 : 0 < ⟪γ + δ, γ + δ⟫ := real_inner_self_pos.mpr (fun h => h2 (eq_neg_of_add_eq_zero_left h))
  rw [real_inner_sub_sub_self, h.two γ hγ, h.two δ hδ, hn] at e1
  rw [real_inner_add_add_self, h.two γ hγ, h.two δ hδ, hn] at e2
  have e3 : n < 2 := by have : (n : ℝ) < 2 := by linarith
                        exact_mod_cast this
  have e4 : -2 < n := by have : (-2 : ℝ) < n := by linarith
                         exact_mod_cast this
  have e5 : n ≠ 0 := fun h => h3 (by rw [hn, h]; simp)
  have : n = 1 ∨ n = -1 := by omega
  rcases this with rfl | rfl <;> simp [hn]

/-- **The lift.** `P` is the set of the roots that vanish on the flat, `v` a vector in the span of `P`. Each root has, modulo the span of `P`, the same
restriction as a root with an even product with `v`. So the roots with an even product with `v` cut the same planes in the flat. -/
theorem lift {Φ P : Set E} (h : OneLength Φ) (hP : P ⊆ Φ) (hPn : ∀ δ ∈ P, -δ ∈ P) (hPa : ∀ γ ∈ P, ∀ δ ∈ P, ⟪γ, δ⟫ = -1 → γ + δ ∈ P) {v : E}
    (hv : v ∈ Submodule.span ℝ P) (hvi : ∀ γ ∈ Φ, ∃ n : ℤ, ⟪γ, v⟫ = n) (hc : ∀ δ ∈ P, (∃ n : ℤ, ⟪δ, v⟫ = 2 * n) → ∃ δ' ∈ P, (∃ n : ℤ, ⟪δ', v⟫ = 2 * n + 1) ∧ ⟪δ, δ'⟫ ≠ 0)
    {γ : E} (hγ : γ ∈ Φ) (hγP : γ ∉ Submodule.span ℝ P) :
    ∃ γ' ∈ Φ, (∃ n : ℤ, ⟪γ', v⟫ = 2 * n) ∧ γ' - γ ∈ Submodule.span ℝ P := by
  obtain ⟨m, hm⟩ := hvi γ hγ
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact ⟨γ, hγ, ⟨k, by rw [hm]; push_cast; ring⟩, by rw [sub_self]; exact Submodule.zero_mem _⟩
  -- some root of `P` is not orthogonal to `γ`
  have h1 : ∃ δ ∈ P, ⟪γ, δ⟫ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ x ∈ Submodule.span ℝ P, ⟪γ, x⟫ = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact hcon x hx
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
    have h3 := h2 v hv
    rw [hm] at h3
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h3
    omega
  have hne : ∀ δ ∈ P, γ ≠ δ ∧ γ ≠ -δ := fun δ hδ => ⟨fun e => hγP (e ▸ Submodule.subset_span hδ), fun e => hγP (e ▸ Submodule.subset_span (hPn δ hδ))⟩
  -- an odd one
  have h4 : ∃ δ ∈ P, ⟪γ, δ⟫ ≠ 0 ∧ ∃ n : ℤ, ⟪δ, v⟫ = 2 * n + 1 := by
    obtain ⟨δ, hδ, h5⟩ := h1
    obtain ⟨n, hn⟩ := hvi δ (hP hδ)
    rcases Int.even_or_odd' n with ⟨l, rfl | rfl⟩
    · obtain ⟨δ', hδ', ⟨n', hn'⟩, h6⟩ := hc δ hδ ⟨l, by rw [hn]; push_cast; ring⟩
      by_cases h7 : ⟪γ, δ'⟫ = 0
      · have hn2 : ⟪δ, v⟫ = 2 * (l : ℝ) := by rw [hn]; push_cast; ring
        have h8 : δ ≠ δ' := fun e => h5 (e ▸ h7)
        have h9 : δ ≠ -δ' := fun e => h5 (by rw [e, inner_neg_right, h7, neg_zero])
        rcases h.cases (hP hδ) (hP hδ') h8 h9 h6 with h10 | h10
        · refine ⟨δ + -δ', hPa δ hδ (-δ') (hPn δ' hδ') (by rw [inner_neg_right, h10]), ?_, l - n' - 1, ?_⟩
          · rw [inner_add_right, inner_neg_right, h7]; simpa using h5
          · rw [inner_add_left, inner_neg_left, hn2, hn']; push_cast; ring
        · refine ⟨δ + δ', hPa δ hδ δ' hδ' h10, ?_, l + n', ?_⟩
          · rw [inner_add_right, h7]; simpa using h5
          · rw [inner_add_left, hn2, hn']; push_cast; ring
      · exact ⟨δ', hδ', h7, n', hn'⟩
    · exact ⟨δ, hδ, h5, l, by rw [hn]; push_cast; ring⟩
  obtain ⟨δ, hδ, h5, n, hn⟩ := h4
  have hm2 : ⟪γ, v⟫ = 2 * (k : ℝ) + 1 := by rw [hm]; push_cast; ring
  rcases h.cases hγ (hP hδ) (hne δ hδ).1 (hne δ hδ).2 h5 with h6 | h6
  · refine ⟨γ + -δ, h.add γ hγ _ (h.neg δ (hP hδ)) (by rw [inner_neg_right, h6]), ⟨k - n, ?_⟩, ?_⟩
    · rw [inner_add_left, inner_neg_left, hm2, hn]; push_cast; ring
    · rw [add_sub_cancel_left]; exact Submodule.neg_mem _ (Submodule.subset_span hδ)
  · refine ⟨γ + δ, h.add γ hγ _ (hP hδ) h6, ⟨k + n + 1, ?_⟩, ?_⟩
    · rw [inner_add_left, hm2, hn]; push_cast; ring
    · rw [add_sub_cancel_left]; exact Submodule.subset_span hδ

end Roots
end L98

namespace L98
open Polynomial Finset

/-- The part of the count that belongs to the flats inside the plane `∑ c i * z i = 0`: a recursion on the number of coordinates. A coordinate of weight 0
is free but for the values that are taken; a coordinate of other weight joins one of the others. -/
noncomputable def PA : (m : ℕ) → (Fin m → ℤ) → ℤ[X]
  | 0, _ => 1
  | m + 1, c => if c 0 = 0 then (X - C (m : ℤ)) * PA m (Fin.tail c) else -∑ i : Fin m, PA m (Function.update (Fin.tail c) i (Fin.tail c i + c 0))

/-- The character sum over the points with different coordinates. -/
noncomputable def csA (t : ℕ) [NeZero t] (m : ℕ) (c : Fin m → ℤ) : ℂ :=
  open Classical in ∑ z : Fin m → ZMod t, if Function.Injective z then ZMod.stdAddChar (∑ i, (c i : ZMod t) * z i) else 0

theorem sum_update_mul {R : Type*} [CommRing R] {m : ℕ} (c z : Fin m → R) (i : Fin m) (a : R) :
    ∑ j, Function.update c i (c i + a) j * z j = ∑ j, c j * z j + a * z i := by
  have h : ∀ j, Function.update c i (c i + a) j * z j = c j * z j + if j = i then a * z i else 0 := by
    intro j; by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq' univ i]; simp

theorem csA_succ (t : ℕ) [NeZero t] (m : ℕ) (c : Fin (m + 1) → ℤ) :
    csA t (m + 1) c = if (c 0 : ZMod t) = 0 then ((t : ℂ) - m) * csA t m (Fin.tail c)
      else -∑ i : Fin m, csA t m (Function.update (Fin.tail c) i (Fin.tail c i + c 0)) := by
  classical
  have h0 : csA t (m + 1) c = ∑ z : Fin m → ZMod t, if Function.Injective z then
      ZMod.stdAddChar (∑ i, (Fin.tail c i : ZMod t) * z i) * ((∑ x : ZMod t, ZMod.stdAddChar (x * (c 0 : ZMod t))) - ∑ i, ZMod.stdAddChar ((c 0 : ZMod t) * z i)) else 0 := by
    unfold csA
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod t)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : ∀ x : ZMod t, Function.Injective (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod t) (x, z)) ↔ x ∉ univ.image z ∧ Function.Injective z := by
      intro x
      have : (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod t) (x, z)) = Fin.cons x z := rfl
      rw [this, Fin.cons_injective_iff]; simp
    split_ifs with hz
    · have h2 : ∀ x : ZMod t, ∑ i, (c i : ZMod t) * (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod t) (x, z)) i = ∑ i, (Fin.tail c i : ZMod t) * z i + x * (c 0 : ZMod t) := by
        intro x
        rw [Fin.sum_univ_succ]
        change (c 0 : ZMod t) * x + ∑ i : Fin m, (c i.succ : ZMod t) * z i = _
        rw [mul_comm, add_comm]; rfl
      simp_rw [h1, h2, AddChar.map_add_eq_mul]
      simp only [hz, and_true]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      have h3 : ∑ i, (ZMod.stdAddChar (∑ i, (Fin.tail c i : ZMod t) * z i) : ℂ) * ZMod.stdAddChar ((c 0 : ZMod t) * z i) =
          ∑ x ∈ univ.image z, (ZMod.stdAddChar (∑ i, (Fin.tail c i : ZMod t) * z i) : ℂ) * ZMod.stdAddChar (x * (c 0 : ZMod t)) := by
        rw [Finset.sum_image (fun a _ b _ h => hz h)]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (c 0 : ZMod t)]
      rw [h3, ← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∉ univ.image z), add_sub_assoc, eq_comm, add_eq_left, sub_eq_zero]
      exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
    · exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hz ((h1 x).mp h).2
  rw [h0]
  have h4 := fun b : ZMod t => AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar t)
  rw [h4]
  split_ifs with hc
  · rw [csA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · simp [hc, ZMod.card]; ring
    · simp
  · unfold csA
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rw [Nat.cast_zero, zero_sub, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      rw [← sum_update_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    · simp

theorem sum_update_le {m : ℕ} (c : Fin m → ℤ) (g : ℤ → ℤ) (hg : ∀ a b, g (a + b) ≤ g a + g b) (i : Fin m) (a : ℤ) :
    ∑ j, g (Function.update c i (c i + a) j) ≤ g a + ∑ j, g (c j) := by
  have h : ∀ j, g (Function.update c i (c i + a) j) ≤ (if j = i then g a else 0) + g (c j) := by
    intro j; by_cases h : j = i
    · subst h; simp only [Function.update_self, ite_true]; linarith [hg (c j) a]
    · simp [h]
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ i]; simp

/-- For a modulus above the positive and the negative part of the weights the character sum is the polynomial. -/
theorem csA_eq (t : ℕ) [NeZero t] : ∀ (m : ℕ) (c : Fin m → ℤ), ∑ i, max (c i) 0 < t → ∑ i, max (-c i) 0 < t → csA t m c = ((PA m c).eval (t : ℤ) : ℤ)
  | 0, c, _, _ => by
    classical
    simp [csA, PA, Function.injective_of_subsingleton]
  | m + 1, c, h1, h2 => by
    rw [csA_succ, PA]
    rw [Fin.sum_univ_succ] at h1 h2
    have g1 : ∑ i, max (Fin.tail c i) 0 = ∑ i : Fin m, max (c i.succ) 0 := rfl
    have g2 : ∑ i, max (-Fin.tail c i) 0 = ∑ i : Fin m, max (-c i.succ) 0 := rfl
    have p1 : 0 ≤ ∑ i : Fin m, max (c i.succ) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have p2 : 0 ≤ ∑ i : Fin m, max (-c i.succ) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have q1 := le_max_right (c 0) 0
    have q2 := le_max_right (-c 0) 0
    have h3 : (c 0 : ZMod t) = 0 ↔ c 0 = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · intro h
        refine Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨?_, ?_⟩)
        · have := le_max_left (-c 0) 0; omega
        · have := le_max_left (c 0) 0; omega
      · rintro h; rw [h]; exact dvd_zero _
    by_cases hc : c 0 = 0
    · rw [ite_eq_left (h3.mpr hc), ite_eq_left hc, csA_eq t m (Fin.tail c) (by omega) (by omega)]
      simp
    · rw [ite_eq_right (mt h3.mp hc), ite_eq_right hc]
      rw [Finset.sum_congr rfl fun i _ => csA_eq t m (Function.update (Fin.tail c) i (Fin.tail c i + c 0)) ?_ ?_]
      · simp [Polynomial.eval_finsetSum]
      · have := sum_update_le (Fin.tail c) (fun x => max x 0) (fun a b => by omega) i (c 0)
        omega
      · have := sum_update_le (Fin.tail c) (fun x => max (-x) 0) (fun a b => by omega) i (c 0)
        omega

/-- With more coordinates than residues there is no point. -/
theorem csA_none (t : ℕ) [NeZero t] (m : ℕ) (c : Fin m → ℤ) (h : t < m) : csA t m c = 0 := by
  classical
  refine Finset.sum_eq_zero fun z _ => ite_eq_right fun hz => ?_
  have := Fintype.card_le_of_injective z hz
  rw [ZMod.card, Fintype.card_fin] at this; omega

theorem card_update_le {m : ℕ} (c : Fin m → ℤ) (i : Fin m) (x : ℤ) : (univ.filter fun j => 0 ≤ Function.update c i x j).card ≤ (univ.filter fun j => 0 ≤ c j).card + 1 := by
  classical
  refine (Finset.card_le_card (t := insert i (univ.filter fun j => 0 ≤ c j)) fun j hj => ?_).trans (Finset.card_insert_le _ _)
  rw [Finset.mem_insert]
  by_cases h : j = i
  · exact Or.inl h
  · right; simpa [h] using hj

theorem card_succ {m : ℕ} (c : Fin (m + 1) → ℤ) : (univ.filter fun j => 0 ≤ c j).card = (if 0 ≤ c 0 then 1 else 0) + (univ.filter fun j => 0 ≤ Fin.tail c j).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]; rfl

/-- The degree is at most the number of the weights that are not negative. -/
theorem PA_deg : ∀ (m : ℕ) (c : Fin m → ℤ), (PA m c).natDegree ≤ (univ.filter fun j => 0 ≤ c j).card
  | 0, c => by simp [PA]
  | m + 1, c => by
    rw [PA, card_succ]
    split_ifs with h h1 h1
    · refine natDegree_mul_le.trans (Nat.add_le_add ?_ (PA_deg m _)); rw [natDegree_X_sub_C]
    · omega
    · rw [natDegree_neg]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => (PA_deg m _).trans ?_
      have := card_update_le (Fin.tail c) i (Fin.tail c i + c 0); omega
    · rw [natDegree_neg]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => (PA_deg m _).trans ?_
      rw [zero_add]
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases h2 : j = i
      · subst h2; rw [Function.update_self] at hj; omega
      · rwa [Function.update_of_ne h2] at hj

theorem PA_coeff_zero : ∀ (m : ℕ) (c : Fin (m + 1) → ℤ), (PA (m + 1) c).coeff 0 = 0
  | 0, c => by rw [PA]; split_ifs <;> simp [PA]
  | m + 1, c => by
    rw [PA]; split_ifs
    · rw [mul_coeff_zero, PA_coeff_zero m, mul_zero]
    · rw [coeff_neg, finsetSum_coeff, Finset.sum_eq_zero fun i _ => PA_coeff_zero m _, neg_zero]

/-- The linear coefficient does not depend on the weights, if their sum is 0. -/
theorem PA_coeff_one : ∀ (m : ℕ) (c : Fin (m + 1) → ℤ), ∑ i, c i = 0 → (PA (m + 1) c).coeff 1 = ∏ j ∈ Ico 1 (m + 1), (0 - (j : ℤ))
  | 0, c, h => by
    have h1 : c 0 = 0 := by simpa using h
    rw [PA, ite_eq_left h1]; simp [PA]
  | m + 1, c, h => by
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), PA]
    rw [Fin.sum_univ_succ] at h
    split_ifs with h1
    · rw [sub_mul, coeff_sub, coeff_X_mul, PA_coeff_zero, coeff_C_mul, PA_coeff_one m _ (by rw [h1, zero_add] at h; exact h)]; push_cast; ring
    · rw [coeff_neg, finsetSum_coeff, Finset.sum_congr rfl fun i _ => PA_coeff_one m _ ?_, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      · push_cast; ring
      · have := sum_update_mul (Fin.tail c) (fun _ => 1) i (c 0)
        simp only [mul_one] at this
        rw [this]; change ∑ j : Fin (m + 1), c j.succ + c 0 = 0; linarith

theorem eq_C_mul_prod {p : ℤ[X]} (T : Finset ℤ) (hd : p.natDegree ≤ T.card) (h0 : ∀ x ∈ T, p.eval x = 0) : p = C (p.coeff T.card) * ∏ x ∈ T, (X - C x) := by
  have hm : (∏ x ∈ T, (X - C x)).Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hn : (∏ x ∈ T, (X - C x)).natDegree = T.card := by
    rw [natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C x, Finset.sum_congr rfl fun x _ => natDegree_X_sub_C x]; simp
  rw [← sub_eq_zero]
  refine eq_zero_of_degree_lt_of_eval_finset_eq_zero T ?_ fun x hx => ?_
  · rw [degree_lt_iff_coeff_zero]
    intro n hn'
    rcases hn'.lt_or_eq with h | h
    · have e1 : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)
      have e2 : (∏ x ∈ T, (X - C x)).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hn]; exact h)
      rw [coeff_sub, coeff_C_mul, e1, e2, mul_zero, sub_zero]
    · subst h
      have := hm.coeff_natDegree
      rw [hn] at this
      rw [coeff_sub, coeff_C_mul, this, mul_one, sub_self]
  · rw [eval_sub, h0 x hx, eval_mul, eval_prod, Finset.prod_eq_zero hx (by simp), mul_zero, sub_zero]

/-- **The part on the flats in the plane.** `m` coordinates, weights with sum 0, positive part at most `k`, at most `m - k` weights that are not negative.
All zeros are known: 0 and the moduli from `k + 1` to `m - 1`, for which there is no point. The constant follows from the linear coefficient. -/
theorem PA_eq {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (c : Fin m → ℤ) (hs : ∑ i, c i = 0) (hp : ∑ i, max (c i) 0 ≤ k)
    (hc : (univ.filter fun j => 0 ≤ c j).card ≤ m - k) :
    PA m c = C (-∏ j ∈ Ico 2 (k + 1), (0 - (j : ℤ))) * (X * ∏ j ∈ Ico (k + 1) m, (X - C (j : ℤ))) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hq : ∑ i, max (-c i) 0 ≤ k := by
    have : ∑ i, max (-c i) 0 = ∑ i, max (c i) 0 - ∑ i, c i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by omega
    omega
  let T : Finset ℤ := insert 0 ((Ico (k + 1) (m + 1)).image fun j : ℕ => (j : ℤ))
  have h0 : (0 : ℤ) ∉ (Ico (k + 1) (m + 1)).image fun j : ℕ => (j : ℤ) := by simp
  have hinj : Set.InjOn (fun j : ℕ => (j : ℤ)) (Ico (k + 1) (m + 1) : Finset ℕ) := fun a _ b _ h => by simpa using h
  have hT : T.card = m + 1 - k := by rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn hinj, Nat.card_Ico]; omega
  have h1 : ∀ x ∈ T, (PA (m + 1) c).eval x = 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [← coeff_zero_eq_eval_zero, PA_coeff_zero]
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Ico] at ht
      have : NeZero t := ⟨by omega⟩
      have h2 := csA_eq t (m + 1) c (by have : (k : ℤ) < t := by exact_mod_cast ht.1
                                        omega) (by have : (k : ℤ) < t := by exact_mod_cast ht.1
                                                   omega)
      rw [csA_none t (m + 1) c ht.2] at h2
      exact_mod_cast h2.symm
  have h2 := eq_C_mul_prod T (by rw [hT]; exact (PA_deg _ c).trans hc) h1
  have h3 : ∏ x ∈ T, (X - C x : ℤ[X]) = X * ∏ j ∈ Ico (k + 1) (m + 1), (X - C (j : ℤ)) := by
    rw [Finset.prod_insert h0, Finset.prod_image hinj]; simp
  rw [h3] at h2
  set a := (PA (m + 1) c).coeff T.card
  have h4 := PA_coeff_one m c hs
  rw [h2, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod] at h4
  simp only [eval_sub, eval_X, eval_C] at h4
  have h5 : (∏ j ∈ Ico (k + 1) (m + 1), (0 - (j : ℤ))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => by rw [Finset.mem_Ico] at hj; omega
  rw [← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ m + 1), ← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ k + 1)] at h4
  have h6 := mul_right_cancel₀ h5 h4
  rw [h2, h6]
  simp

/-- The number of the points with different coordinates in the plane. -/
theorem count_eq (p : ℕ) [Fact p.Prime] (m : ℕ) (c : Fin m → ℤ) (h1 : ∑ i, max (c i) 0 < p) (h2 : ∑ i, max (-c i) 0 < p) :
    (p : ℤ) * Nat.card {z : Fin m → ZMod p // Function.Injective z ∧ ∑ i, (c i : ZMod p) * z i = 0} =
      ∏ j ∈ range m, ((p : ℤ) - j) + (p - 1) * (PA m c).eval (p : ℤ) := by
  classical
  have h3 : ∀ b : ZMod p, b ≠ 0 → (∑ z : Fin m → ZMod p, if Function.Injective z then (ZMod.stdAddChar ((∑ i, (c i : ZMod p) * z i) * b) : ℂ) else 0) = csA p m c := by
    intro b hb
    unfold csA
    symm
    rw [← (Equiv.piCongrRight fun _ : Fin m => Equiv.mulRight₀ b hb).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e1 : Function.Injective ((Equiv.piCongrRight fun _ : Fin m => Equiv.mulRight₀ b hb) z) ↔ Function.Injective z := by
      constructor
      · intro h i j hij; exact h (by simp [hij])
      · intro h i j hij; exact h (mul_right_cancel₀ hb (by simpa using hij))
    simp only [e1]
    congr 2
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have h4 : (∑ z : Fin m → ZMod p, if Function.Injective z then (1 : ℂ) else 0) = ((∏ j ∈ range m, ((p : ℤ) - j) : ℤ) : ℂ) := by
    rw [Finset.sum_boole]
    have e1 : (univ.filter fun z : Fin m → ZMod p => Function.Injective z).card = p.descFactorial m := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (ZMod p)), Fintype.card_embedding_eq, Fintype.card_fin, ZMod.card]
    rw [e1]
    have e2 : ((p.descFactorial m : ℕ) : ℤ) = ∏ j ∈ range m, ((p : ℤ) - j) := by
      clear h1 h2 h3 e1
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ← ih (fun _ => 0), Nat.descFactorial_succ, mul_comm]
        push_cast
        rcases le_or_gt m p with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    rw [← e2]; simp
  have h5 : ((p : ℂ) * Nat.card {z : Fin m → ZMod p // Function.Injective z ∧ ∑ i, (c i : ZMod p) * z i = 0}) =
      ∑ b : ZMod p, ∑ z : Fin m → ZMod p, if Function.Injective z then (ZMod.stdAddChar ((∑ i, (c i : ZMod p) * z i) * b) : ℂ) else 0 := by
    rw [Finset.sum_comm, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : Function.Injective z
    · simp only [hz, true_and, ite_true]
      have := AddChar.sum_mulShift (∑ i, (c i : ZMod p) * z i) (ZMod.isPrimitive_stdAddChar p)
      simp_rw [mul_comm (∑ i, (c i : ZMod p) * z i)]
      rw [this, ZMod.card]; split_ifs <;> simp
    · simp [hz]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), Finset.sum_congr rfl fun b hb => h3 b (Finset.ne_of_mem_erase hb)] at h5
  simp only [mul_zero, AddChar.map_zero_eq_one] at h5
  rw [h4, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, csA_eq p m c h1 h2, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le] at h5
  have h6 : ((p : ℤ) : ℂ) * ((Nat.card {z : Fin m → ZMod p // Function.Injective z ∧ ∑ i, (c i : ZMod p) * z i = 0} : ℤ) : ℂ) =
      (((∏ j ∈ range m, ((p : ℤ) - j) + (p - 1) * (PA m c).eval (p : ℤ) : ℤ)) : ℂ) := by
    push_cast at h5 ⊢; rw [h5]; ring
  exact_mod_cast h6

/-- **The section, for every size.** The points with different coordinates in the plane `∑ c i * z i = 0`, over each prime field with `p > k`. -/
theorem path_section (p : ℕ) [Fact p.Prime] {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hkp : k < p) (c : Fin m → ℤ) (hs : ∑ i, c i = 0) (hp : ∑ i, max (c i) 0 ≤ k)
    (hc : (univ.filter fun j => 0 ≤ c j).card ≤ m - k) :
    (Nat.card {z : Fin m → ZMod p // Function.Injective z ∧ ∑ i, (c i : ZMod p) * z i = 0} : ℤ) =
      (p - 1) * (∏ j ∈ Ico (k + 1) m, ((p : ℤ) - j)) * (∏ j ∈ Ico 2 (k + 1), ((p : ℤ) - j) - ∏ j ∈ Ico 2 (k + 1), (0 - (j : ℤ))) := by
  have hq : ∑ i, max (-c i) 0 ≤ k := by
    have : ∑ i, max (-c i) 0 = ∑ i, max (c i) 0 - ∑ i, c i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by omega
    omega
  have hkp' : (k : ℤ) < p := by exact_mod_cast hkp
  have h1 := count_eq p m c (by omega) (by omega)
  rw [PA_eq hk hkm c hs hp hc, Finset.range_eq_Ico, ← Finset.prod_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ m),
    ← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ m), ← Finset.prod_Ico_consecutive _ (by omega : 2 ≤ k + 1) (by omega : k + 1 ≤ m)] at h1
  have h2 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ h2
  rw [h1]
  simp [eval_prod]
  ring

/-- **The last zero is 2 + 3.** Positive part 3: a sum of three orthogonal roots `z i - z j`. -/
theorem path_section_three (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 3 < m) (hp3 : 3 < p) (c : Fin m → ℤ) (hs : ∑ i, c i = 0) (hp : ∑ i, max (c i) 0 ≤ 3)
    (hc : (univ.filter fun j => 0 ≤ c j).card ≤ m - 3) :
    (Nat.card {z : Fin m → ZMod p // Function.Injective z ∧ ∑ i, (c i : ZMod p) * z i = 0} : ℤ) = p * ((p - 1) * (p - (2 + 3)) * ∏ j ∈ Ico 4 m, ((p : ℤ) - j)) := by
  rw [path_section p (by norm_num) hm hp3 c hs (by exact_mod_cast hp) hc]
  simp [Finset.prod_Ico_succ_top]; ring

end L98

namespace L98
open Polynomial Finset

/-- The part of the count that belongs to the flats inside the plane: coordinates that are not 0 and different up to the sign. -/
noncomputable def PB : (m : ℕ) → (Fin m → ℤ) → ℤ[X]
  | 0, _ => 1
  | m + 1, c => if c 0 = 0 then (X - C (2 * (m : ℤ) + 1)) * PB m (Fin.tail c) else
      -(PB m (Fin.tail c) + ∑ i : Fin m, (PB m (Function.update (Fin.tail c) i (Fin.tail c i + c 0)) + PB m (Function.update (Fin.tail c) i (Fin.tail c i + -c 0))))

/-- Coordinates that are not 0 and different up to the sign. -/
def RegB {t m : ℕ} (z : Fin m → ZMod t) : Prop := (∀ i, z i ≠ 0) ∧ Function.Injective z ∧ ∀ i j, z i ≠ -z j

/-- The coordinates that are taken: 0, the `z i` and the `-z i`. -/
def ext0 {t m : ℕ} (z : Fin m → ZMod t) : Option (Fin m ⊕ Fin m) → ZMod t := fun o => o.elim 0 (Sum.elim z fun i => -z i)

theorem regB_iff {t m : ℕ} (z : Fin m → ZMod t) : RegB z ↔ Function.Injective (ext0 z) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ a b h
    rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp only [ext0, Option.elim, Sum.elim_inl, Sum.elim_inr] at h
    · rfl
    · exact absurd h.symm (h1 b)
    · exact absurd (neg_eq_zero.mp h.symm) (h1 b)
    · exact absurd h (h1 a)
    · rw [h2 h]
    · exact absurd h (h3 a b)
    · exact absurd (neg_eq_zero.mp h) (h1 a)
    · exact absurd h.symm (h3 b a)
    · rw [h2 (neg_injective h)]
  · intro h
    refine ⟨fun i e => ?_, fun i j e => ?_, fun i j e => ?_⟩
    · have := @h (some (Sum.inl i)) none (by simpa [ext0] using e); simp at this
    · have := @h (some (Sum.inl i)) (some (Sum.inl j)) (by simpa [ext0] using e); simpa using this
    · have := @h (some (Sum.inl i)) (some (Sum.inr j)) (by simpa [ext0] using e); simp at this

theorem regB_cons {t m : ℕ} (ht : Odd t) (x : ZMod t) (z : Fin m → ZMod t) : RegB (Fin.cons x z : Fin (m + 1) → ZMod t) ↔ x ∉ Set.range (ext0 z) ∧ RegB z := by
  have h2 : ∀ y : ZMod t, y = -y → y = 0 := by
    intro y hy
    have h3 : (2 : ZMod t) * y = 0 := by rw [two_mul]; nth_rewrite 2 [hy]; ring
    have h4 : IsUnit (2 : ZMod t) := by
      have := (ZMod.isUnit_iff_coprime 2 t).mpr (Nat.coprime_two_left.mpr ht)
      simpa using this
    exact (h4.mul_right_eq_zero).mp h3
  constructor
  · rintro ⟨h1, h3, h4⟩
    refine ⟨?_, fun i => by simpa using h1 i.succ, fun i j h => ?_, fun i j => by simpa using h4 i.succ j.succ⟩
    · rintro ⟨_ | i | i, h⟩ <;> simp only [ext0, Option.elim, Sum.elim_inl, Sum.elim_inr] at h
      · exact h1 0 (by simpa using h.symm)
      · have := @h3 0 i.succ (by simpa using h.symm); exact absurd this (Fin.succ_ne_zero i).symm
      · exact h4 0 i.succ (by simpa using h.symm)
    · have := @h3 i.succ j.succ (by simpa using h); exact Fin.succ_injective _ this
  · rintro ⟨h0, h1, h3, h4⟩
    have e0 : x ≠ 0 := fun h => h0 ⟨none, h.symm⟩
    have e1 : ∀ i, x ≠ z i := fun i h => h0 ⟨some (Sum.inl i), h.symm⟩
    have e2 : ∀ i, x ≠ -z i := fun i h => h0 ⟨some (Sum.inr i), h.symm⟩
    refine ⟨fun i => ?_, ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using e0
      · simpa using h1 i
    · rw [Fin.cons_injective_iff]; exact ⟨fun ⟨i, h⟩ => e1 i h.symm, h3⟩
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using fun h => e0 (h2 x h)
      · simpa using e2 j
      · simpa using fun h => e2 i (by rw [h, neg_neg])
      · simpa using h4 i j

/-- The character sum over the points. -/
noncomputable def csB (t : ℕ) [NeZero t] (m : ℕ) (c : Fin m → ℤ) : ℂ :=
  open Classical in ∑ z : Fin m → ZMod t, if RegB z then ZMod.stdAddChar (∑ i, (c i : ZMod t) * z i) else 0

theorem csB_succ (t : ℕ) [NeZero t] (ht : Odd t) (m : ℕ) (c : Fin (m + 1) → ℤ) :
    csB t (m + 1) c = if (c 0 : ZMod t) = 0 then ((t : ℂ) - (2 * m + 1)) * csB t m (Fin.tail c)
      else -(csB t m (Fin.tail c) + ∑ i : Fin m, (csB t m (Function.update (Fin.tail c) i (Fin.tail c i + c 0)) + csB t m (Function.update (Fin.tail c) i (Fin.tail c i + -c 0)))) := by
  classical
  have h0 : csB t (m + 1) c = ∑ z : Fin m → ZMod t, if RegB z then
      ZMod.stdAddChar (∑ i, (Fin.tail c i : ZMod t) * z i) * ((∑ x : ZMod t, ZMod.stdAddChar (x * (c 0 : ZMod t))) -
        (1 + ∑ i, (ZMod.stdAddChar ((c 0 : ZMod t) * z i) + ZMod.stdAddChar ((-c 0 : ZMod t) * z i)))) else 0 := by
    unfold csB
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod t)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : ∀ x : ZMod t, RegB (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod t) (x, z)) ↔ x ∉ univ.image (ext0 z) ∧ RegB z := by
      intro x
      have : (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod t) (x, z)) = Fin.cons x z := rfl
      rw [this, regB_cons ht]; simp
    split_ifs with hz
    · have h2 : ∀ x : ZMod t, ∑ i, (c i : ZMod t) * (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod t) (x, z)) i = ∑ i, (Fin.tail c i : ZMod t) * z i + x * (c 0 : ZMod t) := by
        intro x
        rw [Fin.sum_univ_succ]
        change (c 0 : ZMod t) * x + ∑ i : Fin m, (c i.succ : ZMod t) * z i = _
        rw [mul_comm, add_comm]; rfl
      simp_rw [h1, h2, AddChar.map_add_eq_mul]
      simp only [hz, and_true]
      have h3 : (1 : ℂ) + ∑ i, (ZMod.stdAddChar ((c 0 : ZMod t) * z i) + ZMod.stdAddChar ((-c 0 : ZMod t) * z i)) =
          ∑ x ∈ univ.image (ext0 z), (ZMod.stdAddChar (x * (c 0 : ZMod t)) : ℂ) := by
        rw [Finset.sum_image (fun a _ b _ h => (regB_iff z).mp hz h), Fintype.sum_option, Fintype.sum_sum_type, Finset.sum_add_distrib]
        simp only [ext0, Option.elim, Sum.elim_inl, Sum.elim_inr, zero_mul, AddChar.map_zero_eq_one]
        congr 2
        · exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
        · exact Finset.sum_congr rfl fun i _ => by congr 1; ring
      rw [h3, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∉ univ.image (ext0 z)), add_sub_assoc,
        eq_comm, add_eq_left, sub_eq_zero]
      exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
    · exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hz ((h1 x).mp h).2
  rw [h0]
  have h4 := fun b : ZMod t => AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar t)
  rw [h4]
  split_ifs with hc
  · rw [csB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · simp [hc, ZMod.card]; ring
    · simp
  · unfold csB
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · have h5 : ∀ (i : Fin m) (a : ℤ), (ZMod.stdAddChar (∑ j, (Function.update (Fin.tail c) i (Fin.tail c i + a) j : ZMod t) * z j) : ℂ) =
          ZMod.stdAddChar (∑ i, (Fin.tail c i : ZMod t) * z i) * ZMod.stdAddChar ((a : ZMod t) * z i) := by
        intro i a
        rw [← AddChar.map_add_eq_mul]
        congr 1
        rw [← sum_update_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      simp_rw [h5]
      rw [Nat.cast_zero, zero_sub, mul_neg, mul_add, mul_one, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add]; push_cast; ring
    · simp

theorem csB_eq (t : ℕ) [NeZero t] (ht : Odd t) : ∀ (m : ℕ) (c : Fin m → ℤ), ∑ i, |c i| < t → csB t m c = ((PB m c).eval (t : ℤ) : ℤ)
  | 0, c, _ => by
    classical
    have : ∀ z : Fin 0 → ZMod t, RegB z := fun z => ⟨fun i => i.elim0, Function.injective_of_subsingleton z, fun i => i.elim0⟩
    simp [csB, PB, this]
  | m + 1, c, h1 => by
    rw [csB_succ t ht, PB]
    rw [Fin.sum_univ_succ] at h1
    have g1 : ∑ i, |Fin.tail c i| = ∑ i : Fin m, |c i.succ| := rfl
    have p1 : 0 ≤ ∑ i : Fin m, |c i.succ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have q1 := abs_nonneg (c 0)
    have h3 : (c 0 : ZMod t) = 0 ↔ c 0 = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · intro h
        exact Int.eq_zero_of_abs_lt_dvd h (by omega)
      · rintro h; rw [h]; exact dvd_zero _
    by_cases hc : c 0 = 0
    · rw [ite_eq_left (h3.mpr hc), ite_eq_left hc, csB_eq t ht m (Fin.tail c) (by omega)]
      simp
    · rw [ite_eq_right (mt h3.mp hc), ite_eq_right hc, csB_eq t ht m (Fin.tail c) (by omega)]
      rw [Finset.sum_congr rfl fun i _ => by
        rw [csB_eq t ht m (Function.update (Fin.tail c) i (Fin.tail c i + c 0)) (by
          have := sum_update_le (Fin.tail c) (fun x => |x|) (fun a b => abs_add_le a b) i (c 0)
          omega), csB_eq t ht m (Function.update (Fin.tail c) i (Fin.tail c i + -c 0)) (by
          have := sum_update_le (Fin.tail c) (fun x => |x|) (fun a b => abs_add_le a b) i (-c 0)
          rw [abs_neg] at this
          omega)]]
      simp [Polynomial.eval_finsetSum]

theorem regB_card {t m : ℕ} [NeZero t] {z : Fin m → ZMod t} (h : RegB z) : 2 * m + 1 ≤ t := by
  have := Fintype.card_le_of_injective _ ((regB_iff z).mp h)
  rw [ZMod.card, Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at this; omega

theorem csB_none (t : ℕ) [NeZero t] (m : ℕ) (c : Fin m → ℤ) (h : t < 2 * m + 1) : csB t m c = 0 := by
  classical
  exact Finset.sum_eq_zero fun z _ => ite_eq_right fun hz => by have := regB_card hz; omega

/-- Twice the degree is at most the number of the weights plus the number of the weights 0. -/
theorem PB_deg : ∀ (m : ℕ) (c : Fin m → ℤ), 2 * (PB m c).natDegree ≤ ∑ i, if c i = 0 then 2 else 1
  | 0, c => by simp [PB]
  | m + 1, c => by
    have hu : ∀ (i : Fin m) (x : ℤ), (∑ j, if Function.update (Fin.tail c) i x j = 0 then 2 else 1) ≤ 1 + ∑ j, if Fin.tail c j = 0 then 2 else 1 := by
      intro i x
      have h : ∀ j, (if Function.update (Fin.tail c) i x j = 0 then 2 else 1) ≤ (if j = i then 1 else 0) + (if Fin.tail c j = 0 then 2 else 1) := by
        intro j; by_cases h : j = i
        · subst h; simp only [Function.update_self, ite_true]; split_ifs <;> omega
        · simp [h]
      refine (Finset.sum_le_sum fun j _ => h j).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ i]; simp
    have hs : ∑ i, (if c i = 0 then 2 else 1) = (if c 0 = 0 then 2 else 1) + ∑ j, if Fin.tail c j = 0 then 2 else 1 := by
      rw [Fin.sum_univ_succ]; rfl
    have hd : ∀ (c' : Fin m → ℤ) (N : ℕ), (∑ j, if c' j = 0 then 2 else 1) ≤ N → (PB m c').natDegree ≤ N / 2 := fun c' N h => by
      have := PB_deg m c'; omega
    rw [PB, hs]
    split_ifs with h
    · have := natDegree_mul_le (p := X - C (2 * (m : ℤ) + 1)) (q := PB m (Fin.tail c))
      rw [natDegree_X_sub_C] at this
      have := PB_deg m (Fin.tail c); omega
    · rw [natDegree_neg]
      have h1 : (PB m (Fin.tail c) + ∑ i : Fin m, (PB m (Function.update (Fin.tail c) i (Fin.tail c i + c 0)) + PB m (Function.update (Fin.tail c) i (Fin.tail c i + -c 0)))).natDegree ≤
          (1 + ∑ j, if Fin.tail c j = 0 then 2 else 1) / 2 := by
        refine natDegree_add_le_of_degree_le (hd _ _ (by omega)) (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_add_le_of_degree_le (hd _ _ (hu i _)) (hd _ _ (hu i _)))
      omega

/-- The constant term does not depend on the weights. -/
theorem PB_zero : ∀ (m : ℕ) (c : Fin m → ℤ), (PB m c).eval 0 = ∏ j ∈ range m, (0 - (2 * (j : ℤ) + 1))
  | 0, c => by simp [PB]
  | m + 1, c => by
    rw [PB, Finset.prod_range_succ]
    split_ifs
    · rw [eval_mul, PB_zero m]; simp; ring
    · rw [eval_neg, eval_add, eval_finsetSum, PB_zero m, Finset.sum_congr rfl fun i _ => by rw [eval_add, PB_zero m, PB_zero m], Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp; ring

/-- **The part on the flats in the plane.** All zeros are known: the odd moduli `2 j + 1` with `k ≤ j < m`, for which there is no point. -/
theorem PB_eq {m k : ℕ} (hkm : k ≤ m) (c : Fin m → ℤ) (hp : ∑ i, |c i| ≤ 2 * k) (hc : (∑ i, if c i = 0 then 2 else 1) ≤ 2 * (m - k) + 1) :
    PB m c = C (∏ j ∈ range k, (0 - (2 * (j : ℤ) + 1))) * ∏ j ∈ Ico k m, (X - C (2 * (j : ℤ) + 1)) := by
  classical
  let T : Finset ℤ := (Ico k m).image fun j : ℕ => 2 * (j : ℤ) + 1
  have hinj : Set.InjOn (fun j : ℕ => 2 * (j : ℤ) + 1) (Ico k m : Finset ℕ) := fun a _ b _ h => by simpa using h
  have hT : T.card = m - k := by rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  have h1 : ∀ x ∈ T, (PB m c).eval x = 0 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hj
    have h2 := csB_eq (2 * j + 1) ⟨j, rfl⟩ m c (by push_cast; have : (k : ℤ) ≤ j := by exact_mod_cast hj.1
                                                   omega)
    rw [csB_none (2 * j + 1) m c (by omega)] at h2
    have h3 : (PB m c).eval (((2 * j + 1 : ℕ)) : ℤ) = 0 := by exact_mod_cast h2.symm
    push_cast at h3; exact h3
  have h2 := eq_C_mul_prod T (by have := PB_deg m c; omega) h1
  rw [Finset.prod_image hinj] at h2
  have h4 := PB_zero m c
  rw [h2, eval_mul, eval_C, eval_prod, ← Finset.prod_range_mul_prod_Ico _ hkm] at h4
  simp only [eval_sub, eval_X, eval_C] at h4
  have h5 : (∏ j ∈ Ico k m, (0 - (2 * (j : ℤ) + 1))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by omega
  rw [h2, mul_right_cancel₀ h5 h4]

theorem countB (p : ℕ) [Fact p.Prime] (hodd : Odd p) : ∀ m : ℕ, (Nat.card {z : Fin m → ZMod p // RegB z} : ℤ) = ∏ j ∈ range m, ((p : ℤ) - (2 * j + 1)) := by
  intro m
  have h1 : csB p m 0 = (Nat.card {z : Fin m → ZMod p // RegB z} : ℂ) := by
    classical
    unfold csB
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, AddChar.map_zero_eq_one]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : csB p m 0 = ((PB m 0).eval (p : ℤ) : ℤ) := csB_eq p hodd m 0 (by simpa using (Fact.out : p.Prime).pos)
  have h3 : ∀ m : ℕ, PB m 0 = ∏ j ∈ range m, (X - C (2 * (j : ℤ) + 1)) := by
    intro m
    induction m with
    | zero => simp [PB]
    | succ m ih => rw [PB, Finset.prod_range_succ, ← ih]; simp only [Pi.zero_apply, ite_true]; rw [mul_comm]; rfl
  rw [h1, h3, eval_prod] at h2
  simp only [eval_sub, eval_X, eval_C] at h2
  exact_mod_cast h2

theorem countB_eq (p : ℕ) [Fact p.Prime] (hodd : Odd p) (m : ℕ) (c : Fin m → ℤ) (h1 : ∑ i, |c i| < p) :
    (p : ℤ) * Nat.card {z : Fin m → ZMod p // RegB z ∧ ∑ i, (c i : ZMod p) * z i = 0} = ∏ j ∈ range m, ((p : ℤ) - (2 * j + 1)) + (p - 1) * (PB m c).eval (p : ℤ) := by
  classical
  have h3 : ∀ b : ZMod p, b ≠ 0 → (∑ z : Fin m → ZMod p, if RegB z then (ZMod.stdAddChar ((∑ i, (c i : ZMod p) * z i) * b) : ℂ) else 0) = csB p m c := by
    intro b hb
    unfold csB
    symm
    rw [← (Equiv.piCongrRight fun _ : Fin m => Equiv.mulRight₀ b hb).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e0 : ∀ i, (Equiv.piCongrRight fun _ : Fin m => Equiv.mulRight₀ b hb) z i = z i * b := fun i => rfl
    have e1 : RegB ((Equiv.piCongrRight fun _ : Fin m => Equiv.mulRight₀ b hb) z) ↔ RegB z := by
      unfold RegB
      simp only [e0, ne_eq, mul_eq_zero, hb, or_false, ← neg_mul, mul_left_inj' hb]
      refine and_congr Iff.rfl (and_congr ⟨fun h i j hij => h (by rw [e0, e0, hij]), fun h i j hij => h (mul_right_cancel₀ hb (by rw [← e0, ← e0, hij]))⟩ Iff.rfl)
    simp only [e1]
    congr 2
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [e0]; ring
  have h4 : (∑ z : Fin m → ZMod p, if RegB z then (1 : ℂ) else 0) = ((∏ j ∈ range m, ((p : ℤ) - (2 * j + 1)) : ℤ) : ℂ) := by
    rw [Finset.sum_boole, ← countB p hodd m, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp
  have h5 : ((p : ℂ) * Nat.card {z : Fin m → ZMod p // RegB z ∧ ∑ i, (c i : ZMod p) * z i = 0}) =
      ∑ b : ZMod p, ∑ z : Fin m → ZMod p, if RegB z then (ZMod.stdAddChar ((∑ i, (c i : ZMod p) * z i) * b) : ℂ) else 0 := by
    rw [Finset.sum_comm, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : RegB z
    · simp only [hz, true_and, ite_true]
      have := AddChar.sum_mulShift (∑ i, (c i : ZMod p) * z i) (ZMod.isPrimitive_stdAddChar p)
      simp_rw [mul_comm (∑ i, (c i : ZMod p) * z i)]
      rw [this, ZMod.card]; split_ifs <;> simp
    · simp [hz]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), Finset.sum_congr rfl fun b hb => h3 b (Finset.ne_of_mem_erase hb)] at h5
  simp only [mul_zero, AddChar.map_zero_eq_one] at h5
  rw [h4, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, csB_eq p hodd m c h1, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le] at h5
  have h6 : ((p : ℤ) : ℂ) * ((Nat.card {z : Fin m → ZMod p // RegB z ∧ ∑ i, (c i : ZMod p) * z i = 0} : ℤ) : ℂ) =
      (((∏ j ∈ range m, ((p : ℤ) - (2 * j + 1)) + (p - 1) * (PB m c).eval (p : ℤ) : ℤ)) : ℂ) := by
    push_cast at h5 ⊢; rw [h5]; ring
  exact_mod_cast h6

/-- **The section, for every size**, coordinates not 0. -/
theorem sgn_section (p : ℕ) [Fact p.Prime] (hodd : Odd p) {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hkp : 2 * k < p) (c : Fin m → ℤ) (hp : ∑ i, |c i| ≤ 2 * k)
    (hc : (∑ i, if c i = 0 then 2 else 1) ≤ 2 * (m - k) + 1) :
    (p : ℤ) * Nat.card {z : Fin m → ZMod p // RegB z ∧ ∑ i, (c i : ZMod p) * z i = 0} =
      (p - 1) * (∏ j ∈ Ico k m, ((p : ℤ) - (2 * j + 1))) * (∏ j ∈ Ico 1 k, ((p : ℤ) - (2 * j + 1)) - ∏ j ∈ Ico 1 k, (0 - (2 * (j : ℤ) + 1))) := by
  have hkp' : 2 * (k : ℤ) < p := by exact_mod_cast hkp
  rw [countB_eq p hodd m c (by omega), PB_eq hkm c hp hc, ← Finset.prod_range_mul_prod_Ico _ hkm, ← Finset.prod_range_mul_prod_Ico _ hk, ← Finset.prod_range_mul_prod_Ico _ hk]
  simp [eval_prod]
  ring

end L98

namespace L98
open Polynomial Finset

/-- Coordinates that are different up to the sign (one coordinate may be 0). -/
def RegD {t m : ℕ} (z : Fin m → ZMod t) : Prop := ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j

theorem two_ne {p : ℕ} [Fact p.Prime] (hodd : Odd p) {y : ZMod p} (h : y = -y) : y = 0 := by
  have h3 : (2 : ZMod p) * y = 0 := by rw [two_mul]; nth_rewrite 2 [h]; ring
  have h4 : IsUnit (2 : ZMod p) := by
    have := (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hodd)
    simpa using this
  exact (h4.mul_right_eq_zero).mp h3

theorem regB_iff_D {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (z : Fin m → ZMod p) : RegB z ↔ (∀ i, z i ≠ 0) ∧ RegD z := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i j hij => ⟨fun h => hij (h2 h), h3 i j⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j h => ?_, fun i j h => ?_⟩
    · by_contra hij; exact (h2 i j hij).1 h
    · by_cases hij : i = j
      · subst hij; exact h1 i (two_ne hodd h)
      · exact (h2 i j hij).2 h

theorem regD_insert {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (i : Fin (m + 1)) (y : Fin m → ZMod p) :
    RegD (Fin.insertNth i (0 : ZMod p) y) ↔ RegB y := by
  rw [regB_iff_D hodd]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j k hjk => ?_⟩
    · have := (h i (i.succAbove j) (Fin.succAbove_ne i j).symm).1
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hj] at this
      exact this rfl
    · have := h (i.succAbove j) (i.succAbove k) (fun e => hjk (Fin.succAbove_right_injective e))
      rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at this
  · rintro ⟨h1, h2⟩ a b hab
    rcases Fin.eq_self_or_eq_succAbove i a with ha | ⟨j, ha⟩ <;> rcases Fin.eq_self_or_eq_succAbove i b with hb | ⟨k, hb⟩ <;> subst ha hb
    · exact absurd rfl hab
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact ⟨fun e => h1 k e.symm, fun e => h1 k (neg_eq_zero.mp e.symm)⟩
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact ⟨h1 j, fun e => h1 j (by rw [e, neg_zero])⟩
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact h2 j k (fun e => hab (by rw [e]))

/-- **Type D from the signed counts.** -/
theorem countD (p : ℕ) [Fact p.Prime] (hodd : Odd p) (m : ℕ) (c : Fin (m + 1) → ℤ) :
    Nat.card {z : Fin (m + 1) → ZMod p // RegD z ∧ ∑ i, (c i : ZMod p) * z i = 0} =
      Nat.card {z : Fin (m + 1) → ZMod p // RegB z ∧ ∑ i, (c i : ZMod p) * z i = 0} +
        ∑ i : Fin (m + 1), Nat.card {y : Fin m → ZMod p // RegB y ∧ ∑ j, (c (i.succAbove j) : ZMod p) * y j = 0} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S : (Fin (m + 1) → ZMod p) → Prop := fun z => ∑ i, (c i : ZMod p) * z i = 0
  have e1 : univ.filter (fun z => RegD z ∧ S z) = univ.filter (fun z => RegB z ∧ S z) ∪
      univ.biUnion (fun i => univ.filter (fun z => z i = 0 ∧ RegD z ∧ S z)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion, regB_iff_D hodd]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : ∀ i, z i ≠ 0
      · exact Or.inl ⟨⟨h, h1⟩, h2⟩
      · push Not at h; obtain ⟨i, hi⟩ := h; exact Or.inr ⟨i, hi, h1, h2⟩
    · rintro (⟨⟨_, h1⟩, h2⟩ | ⟨i, _, h1, h2⟩)
      exacts [⟨h1, h2⟩, ⟨h1, h2⟩]
  have d1 : Disjoint (univ.filter (fun z => RegB z ∧ S z)) (univ.biUnion (fun i => univ.filter (fun z => z i = 0 ∧ RegD z ∧ S z))) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hz hz'
    obtain ⟨i, hi, _⟩ := hz'
    exact hz.1.1 i hi
  have d2 : Set.PairwiseDisjoint (↑(univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) (fun i => univ.filter (fun z : Fin (m + 1) → ZMod p => z i = 0 ∧ RegD z ∧ S z)) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
    exact (hz.2.1 i j hij).1 (by rw [hz.1, hz'.1])
  rw [e1, Finset.card_union_of_disjoint d1, Finset.card_biUnion d2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_nbij' (fun z : Fin (m + 1) → ZMod p => Fin.removeNth i z) (fun y : Fin m → ZMod p => (Fin.insertNth i (0 : ZMod p) y : Fin (m + 1) → ZMod p)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    obtain ⟨h0, h1, h2⟩ := hz
    have hz : Fin.insertNth i 0 (Fin.removeNth i z) = z := by rw [← h0]; exact Fin.insertNth_self_removeNth i z
    refine ⟨(regD_insert hodd i _).mp (by rw [hz]; exact h1), ?_⟩
    have := h2
    simp only [S] at this
    rw [Fin.sum_univ_succAbove _ i, h0, mul_zero, zero_add] at this
    exact this
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    refine ⟨Fin.insertNth_apply_same _ _ _, (regD_insert hodd i y).mpr hy.1, ?_⟩
    simp only [S]
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, mul_zero, zero_add]
    simp only [Fin.insertNth_apply_succAbove]
    exact hy.2
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
    rw [← hz.1]; exact Fin.insertNth_self_removeNth i z
  · intro y _
    exact Fin.removeNth_insertNth (α := fun _ => ZMod p) i 0 y

/-- **Type D on `2 k` coordinates with the weights `± 1`.** The count is `(p - 1) (p - (2 k - 1)) (p - (2 k + 1)) ... (p - (4 k - 3))` times the
new factor `((p - 3) (p - 5) ... (p - (2 k - 1)) - (-3) (-5) ... (-(2 k - 1))) / p` of the signed coordinates. -/
theorem d_section (p : ℕ) [Fact p.Prime] (hodd : Odd p) {k n : ℕ} (hk : 1 ≤ k) (hn : n + 1 = 2 * k) (hkp : 2 * k < p) (c : Fin (n + 1) → ℤ)
    (hc : ∀ i, c i = 1 ∨ c i = -1) :
    (p : ℤ) * Nat.card {z : Fin (n + 1) → ZMod p // RegD z ∧ ∑ i, (c i : ZMod p) * z i = 0} =
      (p - 1) * (p - (2 * k - 1)) * (∏ j ∈ Ico k n, ((p : ℤ) - (2 * j + 1))) *
        (∏ j ∈ Ico 1 k, ((p : ℤ) - (2 * j + 1)) - ∏ j ∈ Ico 1 k, (0 - (2 * (j : ℤ) + 1))) := by
  have key : ∀ (m : ℕ) (c' : Fin m → ℤ), (∀ i, c' i = 1 ∨ c' i = -1) → m ≤ 2 * k → 2 * k ≤ m + 1 →
      (p : ℤ) * Nat.card {z : Fin m → ZMod p // RegB z ∧ ∑ i, (c' i : ZMod p) * z i = 0} =
        (p - 1) * (∏ j ∈ Ico k m, ((p : ℤ) - (2 * j + 1))) * (∏ j ∈ Ico 1 k, ((p : ℤ) - (2 * j + 1)) - ∏ j ∈ Ico 1 k, (0 - (2 * (j : ℤ) + 1))) := by
    intro m c' hc' h1 h2
    have a1 : ∀ i, |c' i| = 1 := fun i => by rcases hc' i with h | h <;> rw [h] <;> rfl
    have a2 : ∀ i, c' i ≠ 0 := fun i => by rcases hc' i with h | h <;> rw [h] <;> norm_num
    refine sgn_section p hodd hk (by omega) hkp c' ?_ ?_
    · rw [Finset.sum_congr rfl fun i _ => a1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; omega
    · rw [Finset.sum_congr rfl fun i _ => if_neg (a2 i), Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; omega
  have h1 : (p : ℤ) * Nat.card {z : Fin (n + 1) → ZMod p // RegD z ∧ ∑ i, (c i : ZMod p) * z i = 0} =
      (p : ℤ) * Nat.card {z : Fin (n + 1) → ZMod p // RegB z ∧ ∑ i, (c i : ZMod p) * z i = 0} +
        ∑ i : Fin (n + 1), (p : ℤ) * Nat.card {y : Fin n → ZMod p // RegB y ∧ ∑ j, ((c ∘ i.succAbove) j : ZMod p) * y j = 0} := by
    rw [countD p hodd n c]; push_cast; rw [mul_add, Finset.mul_sum]; rfl
  rw [h1, key (n + 1) c hc (by omega) (by omega), Finset.sum_congr rfl fun i _ => key n (c ∘ i.succAbove) (fun j => hc _) (by omega) (by omega),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.prod_Ico_succ_top (by omega : k ≤ n)]
  have hn' : ((n : ℤ) + 1) = 2 * k := by exact_mod_cast hn
  rw [nsmul_eq_mul]; push_cast
  have : (2 * (n : ℤ) + 1) = 4 * k - 1 := by linarith
  rw [this, hn']; ring

end L98

namespace L98
open Polynomial Finset
open scoped RealInnerProductSpace

/-- The six parts, as one proposition. -/
def UNIT_L98SEC : Prop :=
  (∀ {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : ι → Submodule K V) (I : Finset ι) (Z : Submodule K V)
      (lam : V →ₗ[K] K), X * wh f I (Z ⊓ LinearMap.ker lam) = wh f I Z + (X - 1) * whIn f I Z (LinearMap.ker lam)) ∧
  (∀ {F C G Q : ℤ[X]} {a b c : ℤ}, X * G = F + (X - 1) * C → F = (X - 1) * ((X - Polynomial.C a) * (X - Polynomial.C b)) * Q →
      C = Polynomial.C c * Q → Q.eval 0 ≠ 0 → G = (X - 1) * (X - Polynomial.C (a + b)) * Q) ∧
  (∀ {F C G Q : ℤ[X]} {a c : ℤ}, X * G = F + (X - 1) * C → F = (X - 1) * (X - Polynomial.C a) * Q →
      C = Polynomial.C c * Q → Q.eval 0 ≠ 0 → G = (X - 1) * Q) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ P : Set E}, OneLength Φ → P ⊆ Φ → (∀ δ ∈ P, -δ ∈ P) →
      (∀ γ ∈ P, ∀ δ ∈ P, ⟪γ, δ⟫ = -1 → γ + δ ∈ P) → ∀ {v : E}, v ∈ Submodule.span ℝ P → (∀ γ ∈ Φ, ∃ n : ℤ, ⟪γ, v⟫ = n) →
      (∀ δ ∈ P, (∃ n : ℤ, ⟪δ, v⟫ = 2 * n) → ∃ δ' ∈ P, (∃ n : ℤ, ⟪δ', v⟫ = 2 * n + 1) ∧ ⟪δ, δ'⟫ ≠ 0) →
      ∀ {γ : E}, γ ∈ Φ → γ ∉ Submodule.span ℝ P → ∃ γ' ∈ Φ, (∃ n : ℤ, ⟪γ', v⟫ = 2 * n) ∧ γ' - γ ∈ Submodule.span ℝ P) ∧
  (∀ (p : ℕ) [Fact p.Prime] {m k : ℕ}, 1 ≤ k → k < m → k < p → ∀ (c : Fin m → ℤ), ∑ i, c i = 0 → ∑ i, max (c i) 0 ≤ k →
      (univ.filter fun j => 0 ≤ c j).card ≤ m - k →
      (Nat.card {z : Fin m → ZMod p // Function.Injective z ∧ ∑ i, (c i : ZMod p) * z i = 0} : ℤ) =
        (p - 1) * (∏ j ∈ Ico (k + 1) m, ((p : ℤ) - j)) * (∏ j ∈ Ico 2 (k + 1), ((p : ℤ) - j) - ∏ j ∈ Ico 2 (k + 1), (0 - (j : ℤ)))) ∧
  (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ {m k : ℕ}, 1 ≤ k → k ≤ m → 2 * k < p → ∀ (c : Fin m → ℤ), ∑ i, |c i| ≤ 2 * k →
      (∑ i, if c i = 0 then 2 else 1) ≤ 2 * (m - k) + 1 →
      (p : ℤ) * Nat.card {z : Fin m → ZMod p // RegB z ∧ ∑ i, (c i : ZMod p) * z i = 0} =
        (p - 1) * (∏ j ∈ Ico k m, ((p : ℤ) - (2 * j + 1))) * (∏ j ∈ Ico 1 k, ((p : ℤ) - (2 * j + 1)) - ∏ j ∈ Ico 1 k, (0 - (2 * (j : ℤ) + 1)))) ∧
  (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ {k n : ℕ}, 1 ≤ k → n + 1 = 2 * k → 2 * k < p → ∀ (c : Fin (n + 1) → ℤ), (∀ i, c i = 1 ∨ c i = -1) →
      (p : ℤ) * Nat.card {z : Fin (n + 1) → ZMod p // RegD z ∧ ∑ i, (c i : ZMod p) * z i = 0} =
        (p - 1) * (p - (2 * k - 1)) * (∏ j ∈ Ico k n, ((p : ℤ) - (2 * j + 1))) *
          (∏ j ∈ Ico 1 k, ((p : ℤ) - (2 * j + 1)) - ∏ j ∈ Ico 1 k, (0 - (2 * (j : ℤ) + 1))))

theorem unitProof_L98SEC : UNIT_L98SEC :=
  ⟨fun f I Z lam => section_identity f I Z lam, fun h1 h2 h3 h4 => last_zero_sum h1 h2 h3 h4, fun h1 h2 h3 h4 => last_zero_one h1 h2 h3 h4,
    fun h hP hPn hPa _ hv hvi hc _ hγ hγP => lift h hP hPn hPa hv hvi hc hγ hγP,
    fun p _ _ _ hk hkm hkp c hs hp hc => path_section p hk hkm hkp c hs hp hc,
    fun p _ hodd _ _ hk hkm hkp c hp hc => sgn_section p hodd hk hkm hkp c hp hc,
    fun p _ hodd _ _ hk hn hkp c hc => d_section p hodd hk hn hkp c hc⟩

/-- k = 3 in the braid case: the new zero is 2 + 3. -/
example (p : ℕ) : ((p : ℤ) - 2) * (p - 3) - (0 - 2) * (0 - 3) = p * (p - (2 + 3)) := by ring
/-- k = 3 in the signed and type D cases: the new zero is 3 + 5. -/
example (p : ℕ) : ((p : ℤ) - 3) * (p - 5) - (0 - 3) * (0 - 5) = p * (p - (3 + 5)) := by ring

/-- Control for the lift: there is a root outside the span of `P` with an odd product with `v`. -/
theorem control_lift : ∃ (Φ P : Set (EuclideanSpace ℝ (Fin 4))) (v γ : EuclideanSpace ℝ (Fin 4)), OneLength Φ ∧ P ⊆ Φ ∧ (∀ δ ∈ P, -δ ∈ P) ∧
    (∀ γ ∈ P, ∀ δ ∈ P, ⟪γ, δ⟫ = -1 → γ + δ ∈ P) ∧ v ∈ Submodule.span ℝ P ∧ (∀ γ ∈ Φ, ∃ n : ℤ, ⟪γ, v⟫ = n) ∧
    (∀ δ ∈ P, (∃ n : ℤ, ⟪δ, v⟫ = 2 * n) → ∃ δ' ∈ P, (∃ n : ℤ, ⟪δ', v⟫ = 2 * n + 1) ∧ ⟪δ, δ'⟫ ≠ 0) ∧
    γ ∈ Φ ∧ γ ∉ Submodule.span ℝ P ∧ ∃ n : ℤ, ⟪γ, v⟫ = 2 * n + 1 := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i 1
  have he : ∀ i j, ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 := by
    intro i j; simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hi : ∀ i j k l, ⟪e i - e j, e k - e l⟫ = (if i = k then (1 : ℝ) else 0) - (if i = l then 1 else 0) - ((if j = k then 1 else 0) - (if j = l then 1 else 0)) := by
    intro i j k l; rw [inner_sub_left, inner_sub_right, inner_sub_right, he, he, he, he]
  let R : (Fin 4 → Prop) → Set (EuclideanSpace ℝ (Fin 4)) := fun q => {x | ∃ i j, q i ∧ q j ∧ i ≠ j ∧ x = e i - e j}
  have hneg : ∀ q, ∀ δ ∈ R q, -δ ∈ R q := by
    rintro q _ ⟨i, j, h1, h2, h3, rfl⟩; exact ⟨j, i, h2, h1, h3.symm, neg_sub _ _⟩
  have hadd : ∀ q, ∀ γ ∈ R q, ∀ δ ∈ R q, ⟪γ, δ⟫ = -1 → γ + δ ∈ R q := by
    rintro q _ ⟨i, j, h1, h2, h3, rfl⟩ _ ⟨k, l, h4, h5, h6, rfl⟩ h
    rw [hi] at h
    by_cases a : j = k
    · subst a
      refine ⟨i, l, h1, h5, fun b => ?_, by abel⟩
      subst b; norm_num [h3, Ne.symm h3] at h
    · by_cases b : i = l
      · subst b; exact ⟨k, j, h4, h2, Ne.symm a, by abel⟩
      · exfalso; simp only [a, b, ite_false] at h; split_ifs at h <;> norm_num at h
  have hint : ∀ q, ∀ γ ∈ R q, ∀ δ ∈ R q, ∃ n : ℤ, ⟪γ, δ⟫ = n := by
    rintro q _ ⟨i, j, -, -, -, rfl⟩ _ ⟨k, l, -, -, -, rfl⟩
    refine ⟨(if i = k then 1 else 0) - (if i = l then 1 else 0) - ((if j = k then 1 else 0) - (if j = l then 1 else 0)), ?_⟩
    rw [hi]; push_cast; rfl
  have hsub : R (· ≠ 3) ⊆ R fun _ => True := by rintro _ ⟨i, j, -, -, h, rfl⟩; exact ⟨i, j, trivial, trivial, h, rfl⟩
  have hv : e 0 - e 1 ∈ R (· ≠ 3) := ⟨0, 1, by decide, by decide, by decide, rfl⟩
  refine ⟨R fun _ => True, R (· ≠ 3), e 0 - e 1, e 1 - e 3, ⟨?_, hint _, hneg _, hadd _⟩, hsub, hneg _, hadd _, Submodule.subset_span hv,
    fun γ hγ => hint _ γ hγ _ (hsub hv), ?_, ⟨1, 3, trivial, trivial, by decide, rfl⟩, fun h => ?_, -1, ?_⟩
  · rintro _ ⟨i, j, -, -, h, rfl⟩; rw [hi]; norm_num [h, Ne.symm h]
  · rintro _ ⟨i, j, h1, h2, h3, rfl⟩ -
    by_cases a : i = 2
    · refine ⟨e 0 - e 2, ⟨0, 2, by decide, by decide, by decide, rfl⟩, ⟨0, by rw [hi]; norm_num⟩, ?_⟩
      subst a; rw [hi]; fin_cases j <;> simp_all <;> norm_num
    · by_cases b : j = 2
      · refine ⟨e 0 - e 2, ⟨0, 2, by decide, by decide, by decide, rfl⟩, ⟨0, by rw [hi]; norm_num⟩, ?_⟩
        subst b; rw [hi]; fin_cases i <;> simp_all
      · refine ⟨e 0 - e 2, ⟨0, 2, by decide, by decide, by decide, rfl⟩, ⟨0, by rw [hi]; norm_num⟩, ?_⟩
        rw [hi]; fin_cases i <;> fin_cases j <;> simp_all
  · have h1 : ∀ x ∈ Submodule.span ℝ (R (· ≠ 3)), ⟪e 3, x⟫ = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨i, j, h1, h2, -, rfl⟩ := hx; rw [inner_sub_right, he, he]; simp [Ne.symm h1, Ne.symm h2]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
    have h2 := h1 _ h
    rw [inner_sub_right, he, he] at h2; norm_num at h2
  · rw [hi]; norm_num

/-- Control for the braid count: four coordinates, `k = 2`, the prime 5. The conditions hold and the count is 40. -/
theorem control_path : (Nat.card {z : Fin 4 → ZMod 5 // Function.Injective z ∧ ∑ i, ((![1, 1, -1, -1] i : ℤ) : ZMod 5) * z i = 0} : ℤ) = 40 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [path_section 5 (k := 2) (by norm_num) (by norm_num) (by norm_num) ![1, 1, -1, -1] (by decide) (by decide) (by decide)]
  norm_num [Finset.prod_Ico_succ_top]

/-- Control for the signed count: three coordinates, `k = 2`, the prime 7. The conditions hold and the count is 12. -/
theorem control_sgn : (Nat.card {z : Fin 3 → ZMod 7 // RegB z ∧ ∑ i, ((![1, 1, 1] i : ℤ) : ZMod 7) * z i = 0} : ℤ) = 12 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := sgn_section 7 (by decide) (k := 2) (by norm_num) (by norm_num) (by norm_num) ![1, 1, 1] (by decide) (by decide)
  exact mul_left_cancel₀ (by norm_num) (h.trans (show _ = ((7 : ℕ) : ℤ) * 12 by norm_num [Finset.prod_Ico_succ_top]))

/-- Control for the type D count: four coordinates, `k = 2`, the prime 7. The conditions hold and the count is 48. -/
theorem control_D : (Nat.card {z : Fin 4 → ZMod 7 // RegD z ∧ ∑ i, ((![1, 1, 1, -1] i : ℤ) : ZMod 7) * z i = 0} : ℤ) = 48 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := d_section 7 (by decide) (k := 2) (n := 3) (by norm_num) (by norm_num) (by norm_num) ![1, 1, 1, -1] (by decide)
  exact mul_left_cancel₀ (by norm_num) (h.trans (show _ = ((7 : ℕ) : ℤ) * 48 by norm_num [Finset.prod_Ico_succ_top]))

end L98
