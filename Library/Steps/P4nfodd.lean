/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base022.Model
public import Library.Base028.GlueOpt
public import Library.Base044.OptApi
public import Library.Base044.RLift
public import Library.Base044.SLift
public import Library.Base044.Vert
public import Library.Steps.L73winx
public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4TR
open Finset Polynomial

variable {ι : Type*} [DecidableEq ι]

/-- total weight of a finite set of labels -/
def wt (w : ι → ℕ) (J : Finset ι) : ℕ := ∑ j ∈ J, w j

/-- `p m w x J = (-1)^|J| x (x + m wt J)^(|J|-1)`, and `1` for the empty set. -/
def p (m : ℕ) (w : ι → ℕ) (x : ℚ) (J : Finset ι) : ℚ :=
  if J = ∅ then 1 else (-1) ^ J.card * x * (x + (m * wt w J : ℕ)) ^ (J.card - 1)

theorem p_empty (m : ℕ) (w : ι → ℕ) (x : ℚ) : p m w x ∅ = 1 := by simp [p]

theorem p_zero (m : ℕ) (w : ι → ℕ) {J : Finset ι} (h : J ≠ ∅) : p m w 0 J = 0 := by simp [p, h]

theorem wt_empty (w : ι → ℕ) : wt w (∅ : Finset ι) = 0 := by simp [wt]

theorem wt_sdiff (w : ι → ℕ) {A J : Finset ι} (h : A ⊆ J) : wt w A + wt w (J \ A) = wt w J := by
  unfold wt; rw [add_comm]; exact Finset.sum_sdiff h

theorem wt_union (w : ι → ℕ) {A B : Finset ι} (h : Disjoint A B) : wt w (A ∪ B) = wt w A + wt w B :=
  Finset.sum_union h

theorem wt_mono (w : ι → ℕ) {A J : Finset ι} (h : A ⊆ J) : wt w A ≤ wt w J := by
  have := wt_sdiff w h; omega

theorem wt_pos (w : ι → ℕ) (hw : ∀ i, 0 < w i) {J : Finset ι} (h : J.Nonempty) : 0 < wt w J :=
  Finset.sum_pos (fun i _ => hw i) h

theorem wt_lt (w : ι → ℕ) (hw : ∀ i, 0 < w i) {A J : Finset ι} (h : A ⊂ J) : wt w A < wt w J := by
  have h1 := wt_sdiff w h.subset
  have h2 := wt_pos w hw (Finset.sdiff_nonempty.mpr h.not_subset)
  omega

theorem wt_erase (w : ι → ℕ) {J : Finset ι} {i : ι} (h : i ∈ J) : w i + wt w (J.erase i) = wt w J :=
  Finset.add_sum_erase J w h

/-- the polynomial of `p` -/
noncomputable def pp (m : ℕ) (w : ι → ℕ) (J : Finset ι) : ℚ[X] :=
  if J = ∅ then 1 else C ((-1) ^ J.card) * X * (X + C ((m * wt w J : ℕ) : ℚ)) ^ (J.card - 1)

theorem pp_eval (m : ℕ) (w : ι → ℕ) (J : Finset ι) (x : ℚ) : (pp m w J).eval x = p m w x J := by
  unfold pp p; split_ifs <;> simp

theorem pp_derivative (m : ℕ) (w : ι → ℕ) (J : Finset ι) :
    derivative (pp m w J) = -∑ i ∈ J, (pp m w (J.erase i)).comp (X + C ((m * w i : ℕ) : ℚ)) := by
  rcases Finset.eq_empty_or_nonempty J with rfl | hJ
  · simp [pp]
  obtain ⟨n, hn⟩ : ∃ n, J.card = n + 1 := ⟨J.card - 1, by have := hJ.card_pos; omega⟩
  rcases n with _ | n
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hn
    simp [pp]
  · have hterm : ∀ i ∈ J, (pp m w (J.erase i)).comp (X + C ((m * w i : ℕ) : ℚ)) =
        C ((-1) ^ (n + 1)) * (X + C ((m * w i : ℕ) : ℚ)) * (X + C ((m * wt w J : ℕ) : ℚ)) ^ n := by
      intro i hi
      have hc : (J.erase i).card = n + 1 := by rw [Finset.card_erase_of_mem hi, hn]; rfl
      have hne : J.erase i ≠ ∅ := by
        intro h; rw [h] at hc; simp at hc
      have he : X + C ((m * w i : ℕ) : ℚ) + C ((m * wt w (J.erase i) : ℕ) : ℚ) =
          X + C ((m * wt w J : ℕ) : ℚ) := by
        rw [← wt_erase w hi, add_assoc, ← C_add]; congr 2; push_cast; ring
      unfold pp
      rw [if_neg hne, hc]
      simp only [mul_comp, pow_comp, add_comp, X_comp, C_comp, Nat.add_sub_cancel]
      rw [he]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, hn]
    have hs : ∑ i ∈ J, C ((m * w i : ℕ) : ℚ) = C ((m * wt w J : ℕ) : ℚ) := by
      rw [← map_sum]; congr 1; unfold wt; push_cast; rw [Finset.mul_sum]
    rw [hs]
    have hd : ∀ (c d : ℚ) (k : ℕ), derivative (C c * X * (X + C d) ^ (k + 1)) =
        C c * (X + C d) ^ (k + 1) + C c * X * ((k + 1 : ℚ[X]) * (X + C d) ^ k) := by
      intro c d k
      rw [derivative_mul, derivative_mul, derivative_C, derivative_X, derivative_pow, derivative_add,
        derivative_X, derivative_C]
      simp
    have hg : pp m w J = C ((-1) ^ (n + 1 + 1)) * X * (X + C ((m * wt w J : ℕ) : ℚ)) ^ (n + 1) := by
      unfold pp; rw [if_neg hJ.ne_empty, hn]; rfl
    rw [hg, hd]
    generalize C ((m * wt w J : ℕ) : ℚ) = d
    have hs1 : (C ((-1) ^ (n + 1 + 1)) : ℚ[X]) = -C ((-1) ^ (n + 1)) := by rw [pow_succ]; simp
    rw [hs1, nsmul_eq_mul]
    push_cast
    ring

theorem swap_erase {M : Type*} [AddCommMonoid M] (J : Finset ι) (G : ι → Finset ι → Finset ι → M) :
    ∑ A ∈ J.powerset, ∑ i ∈ A, G i (A.erase i) (J \ A) =
      ∑ i ∈ J, ∑ A ∈ (J.erase i).powerset, G i A ((J.erase i) \ A) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1.erase x.2⟩) (fun y _ => ⟨insert y.1 y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.1 h.2, Finset.erase_subset_erase _ h.1⟩
  · rintro ⟨i, A⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨Finset.insert_subset h.1 (h.2.trans (Finset.erase_subset _ _)), Finset.mem_insert_self _ _⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨i, A⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have : i ∉ A := fun hi => by simpa using h.2 hi
    simp [Finset.erase_insert this]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have : J \ A = (J.erase i) \ (A.erase i) := by
      ext x; simp only [mem_sdiff, mem_erase, not_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun e => h2 (e ▸ h.2), h1⟩, fun _ => h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3 h1⟩
    simp only [this]

/-- Hurwitz's convolution. -/
theorem hurwitz (m : ℕ) (w : ι → ℕ) (x y : ℚ) (J : Finset ι) :
    ∑ A ∈ J.powerset, p m w x A * p m w y (J \ A) = p m w (x + y) J := by
  suffices h : ∀ n : ℕ, ∀ J : Finset ι, J.card = n →
      ∑ A ∈ J.powerset, pp m w A * C (p m w y (J \ A)) = (pp m w J).comp (X + C y) by
    have h1 := congrArg (Polynomial.eval x) (h _ J rfl)
    simpa [Polynomial.eval_finsetSum, pp_eval, Polynomial.eval_comp] using h1
  intro n
  induction n with
  | zero =>
    intro J hJ
    rw [Finset.card_eq_zero] at hJ; subst hJ
    simp [pp, p]
  | succ n ih =>
    intro J hJ
    have hne : J ≠ ∅ := by rintro rfl; simp at hJ
    have hder : derivative (∑ A ∈ J.powerset, pp m w A * C (p m w y (J \ A)) - (pp m w J).comp (X + C y)) = 0 := by
      rw [derivative_sub, derivative_sum, sub_eq_zero]
      have e1 : ∀ A ∈ J.powerset, derivative (pp m w A * C (p m w y (J \ A))) =
          ∑ i ∈ A, -((pp m w (A.erase i)).comp (X + C ((m * w i : ℕ) : ℚ)) * C (p m w y (J \ A))) := by
        intro A _
        rw [derivative_mul, derivative_C, mul_zero, add_zero, pp_derivative, neg_mul, Finset.sum_mul,
          Finset.sum_neg_distrib]
      rw [Finset.sum_congr rfl e1,
        swap_erase J (fun i A B => -((pp m w A).comp (X + C ((m * w i : ℕ) : ℚ)) * C (p m w y B))),
        derivative_comp, pp_derivative]
      simp only [derivative_add, derivative_X, derivative_C, add_zero, one_mul, neg_comp, Polynomial.sum_comp,
        Finset.sum_neg_distrib, neg_inj, mul_one]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := ih (J.erase i) (by rw [Finset.card_erase_of_mem hi, hJ]; rfl)
      have h2 := congrArg (fun q : ℚ[X] => q.comp (X + C ((m * w i : ℕ) : ℚ))) this
      simp only [Polynomial.sum_comp, mul_comp, C_comp] at h2
      rw [h2, comp_assoc, comp_assoc]
      congr 1
      simp only [add_comp, X_comp, C_comp]; ring
    have hc := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hder
    rw [Polynomial.natDegree_eq_zero] at hc
    obtain ⟨c, hc⟩ := hc
    have h0 : Polynomial.eval 0 (∑ A ∈ J.powerset, pp m w A * C (p m w y (J \ A)) - (pp m w J).comp (X + C y)) = 0 := by
      simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X, zero_add, pp_eval]
      rw [Finset.sum_eq_single ∅]
      · simp [p_empty]
      · intro A _ hA; rw [p_zero m w hA, zero_mul]
      · intro h; simp at h
    rw [← hc, eval_C] at h0
    rw [← sub_eq_zero, ← hc, h0, C_0]

theorem sum_pow_powerset (S : Finset ι) (z : ℚ) : ∑ J ∈ S.powerset, z ^ J.card = (z + 1) ^ S.card := by
  have := Finset.sum_pow_mul_eq_add_pow z 1 S
  simpa using this

theorem sum_pow_wt (w : ι → ℕ) (S : Finset ι) (z : ℚ) :
    ∑ J ∈ S.powerset, z ^ J.card * (wt w (S \ J) : ℚ) = (wt w S : ℚ) * (z + 1) ^ (S.card - 1) := by
  have h1 : ∀ J ∈ S.powerset, z ^ J.card * (wt w (S \ J) : ℚ) = ∑ i ∈ S, if i ∉ J then z ^ J.card * (w i : ℚ) else 0 := by
    intro J _
    rw [← Finset.sum_filter, wt, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, wt, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter]
  have : S.powerset.filter (fun J => i ∉ J) = (S.erase i).powerset := by
    ext J; simp only [mem_filter, mem_powerset, Finset.subset_erase]
  rw [this, ← Finset.sum_mul, sum_pow_powerset, Finset.card_erase_of_mem hi, mul_comm]

/-- `y exp(sum t y^{m w}) = 1`, in coefficients. -/
theorem sum_p_free (m : ℕ) (w : ι → ℕ) {S : Finset ι} (hS : S ≠ ∅) :
    ∑ J ∈ S.powerset, p m w ((m * wt w (S \ J) : ℕ) + 1) J = 0 := by
  set x : ℚ := (m * wt w S : ℕ) + 1 with hx
  have hx0 : x ≠ 0 := by positivity
  have h1 : ∀ J ∈ S.powerset, p m w ((m * wt w (S \ J) : ℕ) + 1) J =
      x⁻¹ * ((-x) ^ J.card + m * ((-x) ^ J.card * (wt w (S \ J) : ℚ))) := by
    intro J hJ
    have hw := wt_sdiff w (Finset.mem_powerset.mp hJ)
    have hb : (((m * wt w (S \ J) : ℕ) : ℚ) + 1) + (m * wt w J : ℕ) = x := by
      rw [hx, ← hw]; push_cast; ring
    unfold p
    split_ifs with h
    · subst h
      have : (m : ℚ) * (wt w (S \ ∅) : ℚ) + 1 = x := by rw [hx]; simp
      field_simp
      simp only [Finset.card_empty, pow_zero]
      linarith
    · rw [hb]
      obtain ⟨k, hk⟩ : ∃ k, J.card = k + 1 :=
        ⟨J.card - 1, by have := (Finset.nonempty_iff_ne_empty.mpr h).card_pos; omega⟩
      rw [hk, Nat.add_sub_cancel, neg_pow x (k + 1), pow_succ x k]
      field_simp
      push_cast; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pow_powerset, sum_pow_wt]
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 :=
    ⟨S.card - 1, by have := (Finset.nonempty_iff_ne_empty.mpr hS).card_pos; omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ]
  have : -x + 1 = -(m * wt w S : ℚ) := by rw [hx]; push_cast; ring
  rw [this]; ring

end P4TR

namespace P4TR
open Finset
open scoped Classical

variable {α : Type*}

/-- pairwise compatible -/
def Clq (C : α → α → Prop) (f : Finset α) : Prop := ∀ x ∈ f, ∀ y ∈ f, x ≠ y → C x y

/-- the signed clique sum `sum (-1)^|f|` over the pairwise compatible subsets of `V` -/
noncomputable def cl (C : α → α → Prop) (V : Finset α) : ℚ :=
  ∑ f ∈ V.powerset, if Clq C f then (-1 : ℚ) ^ f.card else 0

theorem cl_empty (C : α → α → Prop) : cl C ∅ = 1 := by simp [cl, Clq]

variable [DecidableEq α]

theorem cl_insert {C : α → α → Prop} (hC : ∀ x y, C x y → C y x) {a : α} {V : Finset α} (ha : a ∉ V) :
    cl C (insert a V) = cl C V - cl C (V.filter (C a)) := by
  unfold cl
  rw [Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  have : (V.filter (C a)).powerset = V.powerset.filter (fun f => ∀ x ∈ f, C a x) := by
    ext f; simp only [mem_powerset, mem_filter, Finset.subset_iff]
    exact ⟨fun h => ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩, fun h x hx => ⟨h.1 hx, h.2 x hx⟩⟩
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  have haf : a ∉ f := fun h => ha (Finset.mem_powerset.mp hf h)
  have key : Clq C (insert a f) ↔ (∀ x ∈ f, C a x) ∧ Clq C f := by
    constructor
    · intro h
      refine ⟨fun x hx => h a (mem_insert_self _ _) x (mem_insert_of_mem hx) ?_, fun x hx y hy =>
        h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)⟩
      rintro rfl; exact haf hx
    · rintro ⟨h1, h2⟩ x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact h1 y hy'
      · exact hC _ _ (h1 x hx')
      · exact h2 x hx' y hy' hxy
  by_cases h1 : ∀ x ∈ f, C a x <;> by_cases h2 : Clq C f
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, card_insert_of_notMem haf, pow_succ]; ring
  · rw [if_neg (fun h => h2 (key.mp h).2), if_pos h1, if_neg h2, neg_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1]

theorem cl_cone {C : α → α → Prop} (hC : ∀ x y, C x y → C y x) {a : α} {V : Finset α} (ha : a ∈ V)
    (h : ∀ y ∈ V, y ≠ a → C a y) : cl C V = 0 := by
  rw [← Finset.insert_erase ha, cl_insert hC (Finset.notMem_erase a V), Finset.filter_true_of_mem, sub_self]
  intro y hy; exact h y (mem_of_mem_erase hy) (ne_of_mem_erase hy)

theorem cl_join {C : α → α → Prop} (hC : ∀ x y, C x y → C y x) (V₁ : Finset α) :
    ∀ n : ℕ, ∀ V₂ : Finset α, V₂.card = n → Disjoint V₁ V₂ → (∀ x ∈ V₂, ∀ y ∈ V₁, C x y) →
      cl C (V₁ ∪ V₂) = cl C V₁ * cl C V₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V₂ hn hd h
    rcases V₂.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp [cl_empty]
    · have ha1 : a ∉ V₁ := fun h' => (Finset.disjoint_left.mp hd h') ha
      set V := V₂.erase a with hV
      have hVc : V.card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem ha
      have hsub : V ⊆ V₂ := Finset.erase_subset _ _
      have haV : a ∉ V := Finset.notMem_erase _ _
      have e : V₂ = insert a V := (Finset.insert_erase ha).symm
      have hdV : Disjoint V₁ V := hd.mono_right hsub
      have e2 : (V₁ ∪ V).filter (C a) = V₁ ∪ V.filter (C a) := by
        rw [Finset.filter_union, Finset.filter_true_of_mem (h a ha)]
      have hF : V.filter (C a) ⊆ V := Finset.filter_subset _ _
      rw [e, Finset.union_insert, cl_insert hC (by simp [ha1, haV]), cl_insert hC haV, e2,
        ih _ hVc V rfl hdV (fun x hx => h x (hsub hx)),
        ih _ (lt_of_le_of_lt (Finset.card_le_card hF) hVc) _ rfl (hdV.mono_right hF)
          (fun x hx => h x (hsub (hF hx)))]
      ring

/-- Split along a set `M` whose elements of equal rank are incompatible. -/
theorem cl_split {C : α → α → Prop} (hC : ∀ x y, C x y → C y x) (r : α → ℕ) (V : Finset α) :
    ∀ M : Finset α, Disjoint V M → (∀ x ∈ M, ∀ y ∈ M, x ≠ y → r x = r y → ¬ C x y) →
      cl C (V ∪ M) = cl C V - ∑ x ∈ M, cl C ((V ∪ M.filter (fun y => r y < r x)).filter (C x)) := by
  intro M
  induction M using Finset.induction_on_max_value r with
  | empty => simp
  | insert a s has hmax ih =>
    intro hd h
    have hd' : Disjoint V s := hd.mono_right (Finset.subset_insert _ _)
    have haV : a ∉ V := fun h' => (Finset.disjoint_left.mp hd h') (mem_insert_self _ _)
    rw [Finset.union_insert, cl_insert hC (by simp [haV, has]),
      ih hd' (fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)),
      Finset.sum_insert has]
    have e1 : (V ∪ s).filter (C a) = (V ∪ (insert a s).filter (fun y => r y < r a)).filter (C a) := by
      ext y
      simp only [mem_filter, mem_union, mem_insert]
      constructor
      · rintro ⟨hy | hy, hc⟩
        · exact ⟨Or.inl hy, hc⟩
        · refine ⟨Or.inr ⟨Or.inr hy, lt_of_le_of_ne (hmax y hy) fun he => ?_⟩, hc⟩
          have hne : a ≠ y := by rintro rfl; exact has hy
          exact h a (mem_insert_self _ _) y (mem_insert_of_mem hy) hne he.symm hc
      · rintro ⟨hy | ⟨rfl | hy, hr⟩, hc⟩
        · exact ⟨Or.inl hy, hc⟩
        · exact absurd hr (lt_irrefl _)
        · exact ⟨Or.inr hy, hc⟩
    have e2 : ∀ x ∈ s, (insert a s).filter (fun y => r y < r x) = s.filter (fun y => r y < r x) := by
      intro x hx
      rw [Finset.filter_insert, if_neg (not_lt.mpr (hmax x hx))]
    have e3 : ∑ x ∈ s, cl C ((V ∪ (insert a s).filter (fun y => r y < r x)).filter (C x)) =
        ∑ x ∈ s, cl C ((V ∪ s.filter (fun y => r y < r x)).filter (C x)) :=
      Finset.sum_congr rfl fun x hx => by rw [e2 x hx]
    rw [e1, e3]
    ring

/-- transport along a map that is injective on `V` and keeps compatibility -/
theorem cl_image {β : Type*} [DecidableEq β] {C : α → α → Prop} {D : β → β → Prop} (e : α → β) (V : Finset α)
    (he : Set.InjOn e V) (h : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (C x y ↔ D (e x) (e y))) :
    cl D (V.image e) = cl C V := by
  unfold cl
  symm
  refine Finset.sum_bij (fun f _ => f.image e) ?_ ?_ ?_ ?_
  · intro f hf; exact mem_powerset.mpr (Finset.image_subset_image (mem_powerset.mp hf))
  · intro f hf g hg hfg
    have hf' := mem_powerset.mp hf; have hg' := mem_powerset.mp hg
    ext x; constructor
    · intro hx
      have : e x ∈ g.image e := hfg ▸ mem_image_of_mem e hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp this
      rwa [← he (hg' hy) (hf' hx) hxy]
    · intro hx
      have : e x ∈ f.image e := hfg ▸ mem_image_of_mem e hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp this
      rwa [← he (hf' hy) (hg' hx) hxy]
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.subset_image_iff.mp (mem_powerset.mp hg)
    exact ⟨f, mem_powerset.mpr hf, rfl⟩
  · intro f hf
    have hf' := mem_powerset.mp hf
    rw [Finset.card_image_of_injOn (he.mono hf')]
    have : Clq C f ↔ Clq D (f.image e) := by
      constructor
      · intro hc x hx y hy hxy
        obtain ⟨x0, hx0, rfl⟩ := mem_image.mp hx
        obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
        have hne : x0 ≠ y0 := by rintro rfl; exact hxy rfl
        exact (h x0 (hf' hx0) y0 (hf' hy0) hne).mp (hc x0 hx0 y0 hy0 hne)
      · intro hc x hx y hy hxy
        exact (h x (hf' hx) y (hf' hy) hxy).mpr
          (hc _ (mem_image_of_mem e hx) _ (mem_image_of_mem e hy) (fun h' => hxy (he (hf' hx) (hf' hy) h')))
    by_cases hc : Clq C f
    · rw [if_pos hc, if_pos (this.mp hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (this.mpr h'))]

end P4TR

namespace P4TR
open Finset
open scoped Classical

variable {ι : Type*}

abbrev SA (ι : Type*) := ℕ × ℕ × Finset ι

/-- `A` is disjoint from `B` and from the mirror image of `B` -/
def dj (s : ι → ι) (A B : Finset ι) : Prop := Disjoint A B ∧ Disjoint A (B.image s)

theorem dj_symm {s : ι → ι} (hs : ∀ i, s (s i) = i) {A B : Finset ι} (h : dj s A B) : dj s B A := by
  refine ⟨h.1.symm, Finset.disjoint_left.mpr fun x hx hx' => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
  exact Finset.disjoint_left.mp h.2 hy (mem_image.mpr ⟨s y, hx, hs y⟩)

theorem dj_mono {s : ι → ι} {A B A' B' : Finset ι} (h : dj s A B) (h1 : A' ⊆ A) (h2 : B' ⊆ B) : dj s A' B' :=
  ⟨h.1.mono h1 h2, h.2.mono h1 (Finset.image_subset_image h2)⟩

/-- compatibility of two side arcs: disjoint arcs with unlinked labels, or nested arcs with nested labels -/
def Cs (s : ι → ι) (x y : SA ι) : Prop :=
  (x.2.1 ≤ y.1 ∧ dj s x.2.2 y.2.2) ∨ (y.2.1 ≤ x.1 ∧ dj s x.2.2 y.2.2) ∨
  (x.1 ≤ y.1 ∧ y.2.1 ≤ x.2.1 ∧ y.2.2 ⊂ x.2.2) ∨ (y.1 ≤ x.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ⊂ y.2.2)

theorem Cs_symm {s : ι → ι} (hs : ∀ i, s (s i) = i) (x y : SA ι) (h : Cs s x y) : Cs s y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
  · exact Or.inr (Or.inl ⟨h1, dj_symm hs h2⟩)
  · exact Or.inl ⟨h1, dj_symm hs h2⟩
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- the subsets of `S` that are disjoint from their mirror image -/
noncomputable def lab0 (s : ι → ι) (S : Finset ι) : Finset (Finset ι) :=
  S.powerset.filter (fun A => Disjoint A (A.image s))

theorem mem_lab0 {s : ι → ι} {S A : Finset ι} : A ∈ lab0 s S ↔ A ⊆ S ∧ Disjoint A (A.image s) := by
  simp [lab0]

/-- side arcs inside `[i, i+l]` with labels in `S` -/
noncomputable def V (m : ℕ) (w : ι → ℕ) (s : ι → ι) (i l : ℕ) (S : Finset ι) : Finset (SA ι) :=
  ((range (i + l + 1)) ×ˢ (range (i + l + 1)) ×ˢ lab0 s S).filter
    (fun x => i ≤ x.1 ∧ x.2.2 ≠ ∅ ∧ x.2.1 = x.1 + m * wt w x.2.2 + 1)

theorem mem_V {m : ℕ} {w : ι → ℕ} {s : ι → ι} {i l : ℕ} {S : Finset ι} {x : SA ι} :
    x ∈ V m w s i l S ↔ i ≤ x.1 ∧ x.2.1 ≤ i + l ∧ x.2.2 ⊆ S ∧ Disjoint x.2.2 (x.2.2.image s) ∧
      x.2.2 ≠ ∅ ∧ x.2.1 = x.1 + m * wt w x.2.2 + 1 := by
  simp only [V, mem_filter, mem_product, mem_range, mem_lab0]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩
    exact ⟨h5, by omega, h3, h4, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨by omega, by omega, h3, h4⟩, h1, h5, h6⟩

/-- the labels left after `B` and its mirror image are used -/
noncomputable def rest (s : ι → ι) (S B : Finset ι) : Finset ι := S \ (B ∪ B.image s)

theorem subset_rest {s : ι → ι} {S B A : Finset ι} : A ⊆ rest s S B ↔ A ⊆ S ∧ dj s A B := by
  unfold rest dj
  rw [Finset.subset_sdiff, Finset.disjoint_union_right]

theorem rest_card_lt {s : ι → ι} {S B : Finset ι} (hB : B ⊆ S) (hne : B ≠ ∅) : (rest s S B).card < S.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset, fun h => ?_⟩
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have := h (hB hb)
  simp [rest, hb] at this

/-- the clique sum of the arcs strictly inside an arc labelled `B` -/
noncomputable def T0 (m : ℕ) (w : ι → ℕ) (s : ι → ι) (a : ℕ) (B : Finset ι) : ℚ :=
  cl (Cs s) ((V m w s a (m * wt w B + 1) B).erase (a, a + m * wt w B + 1, B))

/-- label sets of the arcs that end at the last vertex -/
noncomputable def lab (m : ℕ) (w : ι → ℕ) (s : ι → ι) (l : ℕ) (S : Finset ι) : Finset (Finset ι) :=
  (lab0 s S).filter (fun B => B ≠ ∅ ∧ m * wt w B ≤ l)

theorem mem_lab {m : ℕ} {w : ι → ℕ} {s : ι → ι} {l : ℕ} {S B : Finset ι} :
    B ∈ lab m w s l S ↔ (B ⊆ S ∧ Disjoint B (B.image s)) ∧ B ≠ ∅ ∧ m * wt w B ≤ l := by
  simp [lab, mem_lab0]

theorem V_rec (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hm : 0 < m) (hw : ∀ i, 0 < w i) (hs : ∀ i, s (s i) = i)
    (i l : ℕ) (S : Finset ι) :
    cl (Cs s) (V m w s i (l + 1) S) = cl (Cs s) (V m w s i l S) -
      ∑ B ∈ lab m w s l S, T0 m w s (i + l - m * wt w B) B * cl (Cs s) (V m w s i (l - m * wt w B) (rest s S B)) := by
  set e : Finset ι → SA ι := fun B => (i + l - m * wt w B, i + l + 1, B) with he
  have hinj : Set.InjOn e (lab m w s l S) := by
    intro A _ B _ h; simpa [he] using (congrArg (fun x : SA ι => x.2.2) h)
  have hU : V m w s i (l + 1) S = V m w s i l S ∪ (lab m w s l S).image e := by
    ext x
    obtain ⟨a, b, A⟩ := x
    simp only [mem_union, mem_V, mem_image, mem_lab, he, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      by_cases hb : b ≤ i + l
      · exact Or.inl ⟨h1, hb, h3, h4, h5, h6⟩
      · exact Or.inr ⟨A, ⟨⟨h3, h4⟩, h5, by omega⟩, by omega, by omega, rfl⟩
    · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨B, ⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, rfl⟩)
      · exact ⟨h1, by omega, h3, h4, h5, h6⟩
      · exact ⟨by omega, by omega, h1, h2, h3, by omega⟩
  have hd : Disjoint (V m w s i l S) ((lab m w s l S).image e) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨B, _, rfl⟩ := mem_image.mp hx'
    have := (mem_V.mp hx).2.1
    simp only [he] at this; omega
  rw [hU, cl_split (Cs_symm hs) (fun x => x.2.1 - x.1) _ _ hd, Finset.sum_image hinj]
  · congr 1
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨⟨hB1, hB2⟩, hB3, hB4⟩ := mem_lab.mp hB
    set a := i + l - m * wt w B with ha
    have hab : a + m * wt w B = i + l := by omega
    have hsplit : ((V m w s i l S ∪ ((lab m w s l S).image e).filter
        (fun y => y.2.1 - y.1 < (e B).2.1 - (e B).1)).filter (Cs s (e B))) =
        ((V m w s a (m * wt w B + 1) B).erase (a, a + m * wt w B + 1, B)) ∪
          V m w s i (l - m * wt w B) (rest s S B) := by
      ext x
      obtain ⟨a', b', A⟩ := x
      simp only [mem_union, mem_filter, mem_V, mem_image, mem_lab, he, Prod.mk.injEq, mem_erase, subset_rest,
        ne_eq, not_and]
      constructor
      · rintro ⟨h | ⟨⟨A', ⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, rfl⟩, h7⟩, hc⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
          rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · simp only at c1; omega
          · right; simp only at c1 c2
            exact ⟨h1, by omega, ⟨h3, dj_symm hs c2⟩, h4, h5, h6⟩
          · left; simp only at c1 c2 c3
            refine ⟨fun _ hb => by omega, c1, by omega, c3.subset, h4, h5, h6⟩
          · simp only at c2; omega
        · rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · simp only at c1; omega
          · simp only at c1; omega
          · left; simp only at c1 c2 c3
            have := wt_lt w hw c3
            have := Nat.mul_lt_mul_of_pos_left this hm
            refine ⟨fun h => by omega, c1, by omega, c3.subset, h2, h3, by omega⟩
          · simp only at c3
            have := wt_lt w hw c3
            have := Nat.mul_lt_mul_of_pos_left this hm
            omega
      · rintro (⟨h0, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, ⟨h3, h3'⟩, h4, h5, h6⟩)
        · have hlt : A ⊂ B := by
            refine lt_of_le_of_ne h3 fun hAB => ?_
            subst hAB
            exact h0 (by omega) (by omega) rfl
          have hW := Nat.mul_lt_mul_of_pos_left (wt_lt w hw hlt) hm
          refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨h1, by simp only; omega, hlt⟩))⟩
          by_cases hb : b' ≤ i + l
          · exact Or.inl ⟨by omega, hb, h3.trans hB1, h4, h5, h6⟩
          · exact Or.inr ⟨⟨A, ⟨⟨h3.trans hB1, h4⟩, h5, by omega⟩, by omega, by omega, rfl⟩, by omega⟩
        · refine ⟨Or.inl ⟨h1, by omega, h3, h4, h5, h6⟩, Or.inr (Or.inl ⟨by simp only; omega, dj_symm hs h3'⟩)⟩
    rw [hsplit, cl_join (Cs_symm hs) _ _ _ rfl]
    · rfl
    · rw [Finset.disjoint_left]
      rintro ⟨a', b', A⟩ hx hx'
      have h1 := mem_V.mp (mem_of_mem_erase hx)
      have h2 := mem_V.mp hx'
      simp only at h1 h2; omega
    · rintro ⟨a', b', A⟩ hx ⟨a'', b'', A''⟩ hy
      have h1 := mem_V.mp hx
      have h2 := mem_V.mp (mem_of_mem_erase hy)
      simp only at h1 h2
      refine Or.inl ⟨by simp only; omega, ?_⟩
      exact dj_mono (subset_rest.mp h1.2.2.1).2 subset_rfl h2.2.2.1
  · intro x hx y hy hxy hr hc
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hy
    have hA' := (mem_lab.mp hA).2.2
    have hB' := (mem_lab.mp hB).2.2
    simp only [he] at hr hc
    rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
    · simp only at c1; omega
    · simp only at c1; omega
    · have := Nat.mul_lt_mul_of_pos_left (wt_lt w hw c3) hm; simp only at this; omega
    · have := Nat.mul_lt_mul_of_pos_left (wt_lt w hw c3) hm; simp only at this; omega

/-- choosing a label set and then a subset, or the subset first -/
theorem lab0_pairs (s : ι → ι) (hs : ∀ i, s (s i) = i) (S : Finset ι) (F : Finset ι → Finset ι → ℚ) :
    ∑ J ∈ lab0 s S, ∑ A ∈ J.powerset, F A (J \ A) = ∑ A ∈ lab0 s S, ∑ B ∈ lab0 s (rest s S A), F A B := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun y _ => ⟨y.1 ∪ y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J, A⟩ h
    simp only [mem_sigma, mem_powerset, mem_lab0, subset_rest] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨⟨h3.trans h1, (h2.mono h3 (Finset.image_subset_image h3))⟩,
      ⟨Finset.sdiff_subset.trans h1, Finset.sdiff_disjoint, h2.mono Finset.sdiff_subset (Finset.image_subset_image h3)⟩,
      h2.mono Finset.sdiff_subset (Finset.image_subset_image Finset.sdiff_subset)⟩
  · rintro ⟨A, B⟩ h
    simp only [mem_sigma, mem_powerset, mem_lab0, subset_rest] at h ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    refine ⟨⟨Finset.union_subset h1 h3, ?_⟩, Finset.subset_union_left⟩
    rw [Finset.image_union, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨h2, (dj_symm hs h4).2⟩, h4.2, h5⟩
  · rintro ⟨J, A⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨A, B⟩ h
    simp only [mem_sigma, mem_lab0, subset_rest] at h
    have : (A ∪ B) \ A = B := by
      rw [Finset.union_sdiff_cancel_left h.2.1.2.1.symm]
    simp [this]
  · rintro ⟨J, A⟩ _; rfl

/-- the closed form of the clique sum of side arcs -/
noncomputable def R (m : ℕ) (w : ι → ℕ) (s : ι → ι) (l : ℕ) (S : Finset ι) : ℚ :=
  ∑ J ∈ lab0 s S, if m * wt w J ≤ l then p m w ((l : ℚ) - (m * wt w J : ℕ)) J else 0

theorem empty_mem_lab0 (s : ι → ι) (S : Finset ι) : ∅ ∈ lab0 s S := by simp [mem_lab0]

theorem R_rec (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hs : ∀ i, s (s i) = i) (l : ℕ) (S : Finset ι) :
    R m w s (l + 1) S = R m w s l S +
      ∑ B ∈ lab m w s l S, p m w 1 B * R m w s (l - m * wt w B) (rest s S B) := by
  have h1 : R m w s (l + 1) S = ∑ J ∈ lab0 s S, ∑ A ∈ J.powerset,
      (if m * wt w A + m * wt w (J \ A) ≤ l then
        p m w 1 A * p m w ((l : ℚ) - (m * wt w A + m * wt w (J \ A) : ℕ)) (J \ A) else 0) := by
    unfold R
    refine Finset.sum_congr rfl fun J _ => ?_
    have hWA : ∀ A ∈ J.powerset, m * wt w A + m * wt w (J \ A) = m * wt w J := by
      intro A hA; rw [← mul_add, wt_sdiff w (mem_powerset.mp hA)]
    rw [Finset.sum_congr rfl (fun A hA => by rw [hWA A hA])]
    by_cases hl : m * wt w J ≤ l
    · simp only [if_pos hl, if_pos (Nat.le_succ_of_le hl)]
      rw [hurwitz]; congr 1; push_cast; ring
    · simp only [if_neg hl, Finset.sum_const_zero]
      split_ifs with h2
      · have h3 : m * wt w J = l + 1 := by omega
        have hne : J ≠ ∅ := by rintro rfl; simp [wt_empty] at h3
        rw [h3, sub_self, p_zero m w hne]
      · rfl
  rw [h1, lab0_pairs s hs S (fun A B => if m * wt w A + m * wt w B ≤ l then
        p m w 1 A * p m w ((l : ℚ) - (m * wt w A + m * wt w B : ℕ)) B else 0),
    ← Finset.add_sum_erase _ _ (empty_mem_lab0 s S)]
  congr 1
  · have : rest s S ∅ = S := by simp [rest]
    rw [this]; unfold R
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [wt_empty, p_empty]
  · have hsub : lab m w s l S ⊆ (lab0 s S).erase ∅ := by
      intro B hB
      have := mem_lab.mp hB
      exact mem_erase.mpr ⟨this.2.1, mem_lab0.mpr this.1⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun B hB => ?_
      have hBl := (mem_lab.mp hB).2.2
      unfold R
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases h : m * wt w B + m * wt w A ≤ l
      · rw [if_pos h, if_pos (by omega)]
        congr 2
        rw [Nat.cast_sub hBl]; push_cast; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]
    · intro B hB hB'
      obtain ⟨h2, h3⟩ := mem_erase.mp hB
      refine Finset.sum_eq_zero fun A _ => ?_
      rw [if_neg]
      intro h
      exact hB' (mem_lab.mpr ⟨mem_lab0.mp h3, h2, by omega⟩)

theorem R_full (m : ℕ) (w : ι → ℕ) (s : ι → ι) {S : Finset ι} (hS : S ≠ ∅) (hd : Disjoint S (S.image s)) :
    R m w s (m * wt w S + 1) S = 0 := by
  have : lab0 s S = S.powerset := by
    ext A; simp only [mem_lab0, mem_powerset, and_iff_left_iff_imp]
    exact fun h => hd.mono h (Finset.image_subset_image h)
  unfold R
  rw [this, ← sum_p_free m w hS]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have h1 := wt_sdiff w (mem_powerset.mp hJ)
  have h2 : m * wt w J + m * wt w (S \ J) = m * wt w S := by rw [← mul_add, h1]
  rw [if_pos (by omega)]
  congr 1
  rw [← h2]; push_cast; ring

theorem R_zero (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hm : 0 < m) (hw : ∀ i, 0 < w i) (S : Finset ι) :
    R m w s 0 S = 1 := by
  unfold R
  rw [Finset.sum_eq_single ∅]
  · simp [wt_empty, p_empty]
  · intro J _ hJ
    have := Nat.mul_pos hm (wt_pos w hw (Finset.nonempty_iff_ne_empty.mpr hJ))
    rw [if_neg (by omega)]
  · intro h; exact absurd (empty_mem_lab0 s S) h

theorem V_zero (m : ℕ) (w : ι → ℕ) (s : ι → ι) (i : ℕ) (S : Finset ι) : V m w s i 0 S = ∅ := by
  ext x; simp only [mem_V, notMem_empty, iff_false]
  rintro ⟨h1, h2, _, _, _, h6⟩; omega

/-- The clique sums of side arcs in closed form, and the sum `-p 1 B` strictly inside one arc. -/
theorem side_sum (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hm : 0 < m) (hw : ∀ i, 0 < w i) (hs : ∀ i, s (s i) = i) :
    ∀ n : ℕ, ∀ S : Finset ι, S.card = n →
      ((S ≠ ∅ → Disjoint S (S.image s) → ∀ a, T0 m w s a S = -p m w 1 S) ∧
        ∀ l i, cl (Cs s) (V m w s i l S) = R m w s l S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn
    have step : ∀ L : ℕ, (∀ B ∈ lab m w s L S, ∀ a, m * wt w B < L → T0 m w s a B = -p m w 1 B) →
        ∀ l, l ≤ L → ∀ i, cl (Cs s) (V m w s i l S) = R m w s l S := by
      intro L hL l
      induction l with
      | zero => intro _ i; rw [V_zero, cl_empty, R_zero m w s hm hw]
      | succ l ihl =>
        intro hl i
        rw [V_rec m w s hm hw hs, ihl (by omega), R_rec m w s hs, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun B hB => ?_
        have hB' := mem_lab.mp hB
        rw [hL B (mem_lab.mpr ⟨hB'.1, hB'.2.1, by omega⟩) _ (by omega),
          (ih _ (by rw [← hn]; exact rest_card_lt hB'.1.1 hB'.2.1) _ rfl).2]
        ring
    have hprop : ∀ B, B ⊂ S → B ≠ ∅ → Disjoint B (B.image s) → ∀ a, T0 m w s a B = -p m w 1 B := by
      intro B hB h1 h2
      exact (ih _ (by rw [← hn]; exact Finset.card_lt_card hB) B rfl).1 h1 h2
    have hT : S ≠ ∅ → Disjoint S (S.image s) → ∀ a, T0 m w s a S = -p m w 1 S := by
      intro hne hd a
      have hle : ∀ l, l ≤ m * wt w S → ∀ i, cl (Cs s) (V m w s i l S) = R m w s l S := by
        apply step
        intro B hB a hlt
        have hB' := mem_lab.mp hB
        refine hprop B (lt_of_le_of_ne hB'.1.1 ?_) hB'.2.1 hB'.1.2 a
        rintro rfl; exact lt_irrefl _ hlt
      have hmem : (a, a + m * wt w S + 1, S) ∈ V m w s a (m * wt w S + 1) S :=
        mem_V.mpr ⟨le_rfl, by simp only; omega, subset_rfl, hd, hne, rfl⟩
      have h0 : cl (Cs s) (V m w s a (m * wt w S + 1) S) = 0 := by
        refine cl_cone (Cs_symm hs) hmem ?_
        rintro ⟨a', b', A⟩ hy hne'
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_V.mp hy
        simp only at h1 h2 h3 h4 h5 h6
        refine Or.inr (Or.inr (Or.inl ⟨h1, by simp only; omega, lt_of_le_of_ne h3 ?_⟩))
        intro hAS
        simp only at hAS; subst hAS
        apply hne'
        have : a' = a := by omega
        subst this; rw [h6]
      have hSl : S ∈ lab m w s (m * wt w S) S := mem_lab.mpr ⟨⟨subset_rfl, hd⟩, hne, le_rfl⟩
      have hr : rest s S S = ∅ := by
        unfold rest; exact Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
      have e1 := V_rec m w s hm hw hs a (m * wt w S) S
      have e2 := R_rec m w s hs (m * wt w S) S
      rw [h0, hle _ le_rfl, ← Finset.add_sum_erase _ _ hSl, hr, Nat.sub_self, V_zero, cl_empty] at e1
      rw [R_full m w s hne hd, ← Finset.add_sum_erase _ _ hSl, hr, Nat.sub_self, R_zero m w s hm hw] at e2
      have e3 : ∑ B ∈ (lab m w s (m * wt w S) S).erase S, T0 m w s (a + m * wt w S - m * wt w B) B *
            cl (Cs s) (V m w s a (m * wt w S - m * wt w B) (rest s S B)) =
          -∑ B ∈ (lab m w s (m * wt w S) S).erase S, p m w 1 B * R m w s (m * wt w S - m * wt w B) (rest s S B) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun B hB => ?_
        obtain ⟨hBS, hB⟩ := mem_erase.mp hB
        have hB' := mem_lab.mp hB
        rw [hprop B (lt_of_le_of_ne hB'.1.1 hBS) hB'.2.1 hB'.1.2,
          (ih _ (by rw [← hn]; exact rest_card_lt hB'.1.1 hB'.2.1) _ rfl).2]
        ring
      rw [e3, Nat.add_sub_cancel] at e1
      linarith
    refine ⟨hT, fun l i => step l ?_ l le_rfl i⟩
    intro B hB a _
    have hB' := mem_lab.mp hB
    by_cases hBS : B = S
    · subst hBS; exact hT hB'.2.1 hB'.1.2 a
    · exact hprop B (lt_of_le_of_ne hB'.1.1 hBS) hB'.2.1 hB'.1.2 a

end P4TR

namespace P4TR
open Finset
open scoped Classical

variable {ι : Type*}

abbrev AT (ι : Type*) := SA ι ⊕ (ℕ × Finset ι)

/-- compatibility of atoms -/
def Ca (s : ι → ι) : AT ι → AT ι → Prop
  | .inl x, .inl y => Cs s x y
  | .inl x, .inr q => (x.2.1 ≤ q.1 ∧ x.2.2 ⊆ q.2) ∨ (q.1 ≤ x.1 ∧ Disjoint x.2.2 q.2)
  | .inr q, .inl x => (x.2.1 ≤ q.1 ∧ x.2.2 ⊆ q.2) ∨ (q.1 ≤ x.1 ∧ Disjoint x.2.2 q.2)
  | .inr q, .inr r => (q.1 < r.1 ∧ q.2 ⊂ r.2) ∨ (r.1 < q.1 ∧ r.2 ⊂ q.2)

theorem Ca_symm {s : ι → ι} (hs : ∀ i, s (s i) = i) (x y : AT ι) (h : Ca s x y) : Ca s y x := by
  rcases x with x | q <;> rcases y with y | r
  · exact Cs_symm hs x y h
  · exact h
  · exact h
  · exact Or.symm h

theorem mem_im {s : ι → ι} (hs : ∀ i, s (s i) = i) {B : Finset ι} {x : ι} : x ∈ B.image s ↔ s x ∈ B := by
  constructor
  · intro h; obtain ⟨y, hy, rfl⟩ := mem_image.mp h; rwa [hs]
  · intro h; exact mem_image.mpr ⟨s x, h, hs x⟩

/-- `s`-invariant -/
def Inv (s : ι → ι) (P : Finset ι) : Prop := ∀ x, s x ∈ P ↔ x ∈ P

def hf (m : ℕ) (w : ι → ℕ) (δ : ℕ) (P : Finset ι) : ℕ := (m * wt w P + δ) / 2

noncomputable def perps (m : ℕ) (w : ι → ℕ) (s : ι → ι) (δ : ℕ) (S : Finset ι) : Finset (Finset ι) :=
  S.powerset.filter (fun P => Inv s P ∧ P ≠ ∅ ∧ P ≠ S ∧ Even (m * wt w P + δ))

theorem mem_perps {m : ℕ} {w : ι → ℕ} {s : ι → ι} {δ : ℕ} {S P : Finset ι} :
    P ∈ perps m w s δ S ↔ P ⊆ S ∧ Inv s P ∧ P ≠ ∅ ∧ P ≠ S ∧ Even (m * wt w P + δ) := by
  simp [perps]

/-- the atoms: side arcs on `[0, l]` and perpendicular diagonals -/
noncomputable def At (m : ℕ) (w : ι → ℕ) (s : ι → ι) (δ l : ℕ) (S : Finset ι) : Finset (AT ι) :=
  (V m w s 0 l S).image Sum.inl ∪ (perps m w s δ S).image (fun P => Sum.inr (hf m w δ P, P))

noncomputable def Tot (m : ℕ) (w : ι → ℕ) (s : ι → ι) (δ l : ℕ) (S : Finset ι) : ℚ :=
  cl (Ca s) (At m w s δ l S)

theorem cl_inl (s : ι → ι) (X : Finset (SA ι)) : cl (Ca s) (X.image Sum.inl) = cl (Cs s) X :=
  cl_image _ _ (fun _ _ _ _ h => Sum.inl_injective h) (fun _ _ _ _ _ => Iff.rfl)

/-- the position of a perpendicular diagonal, 0 for a side arc -/
def rk : AT ι → ℕ
  | .inl _ => 0
  | .inr q => q.1

theorem Tot_rec (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hm : 0 < m) (hw : ∀ i, 0 < w i) (hs : ∀ i, s (s i) = i)
    (δ l : ℕ) (S : Finset ι) (hl : m * wt w S + δ ≤ 2 * l) :
    Tot m w s δ l S = R m w s l S -
      ∑ P ∈ perps m w s δ S, Tot m w s δ (hf m w δ P) P * R m w s (l - hf m w δ P) (S \ P) := by
  have hVR : ∀ i l S, cl (Ca s) ((V m w s i l S).image Sum.inl) = R m w s l S := by
    intro i l S; rw [cl_inl]; exact (side_sum m w s hm hw hs _ S rfl).2 l i
  set e : Finset ι → AT ι := fun P => Sum.inr (hf m w δ P, P) with he
  have hinj : Set.InjOn e (perps m w s δ S) := by
    intro A _ B _ h; simp only [he, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.2
  have hd : Disjoint ((V m w s 0 l S).image Sum.inl) ((perps m w s δ S).image e) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    obtain ⟨B, _, hB⟩ := mem_image.mp hx'
    simp [he] at hB
  have hhf : ∀ {P : Finset ι}, Even (m * wt w P + δ) → 2 * hf m w δ P = m * wt w P + δ := by
    intro P hP; unfold hf; exact Nat.two_mul_div_two_of_even hP
  have hhlt : ∀ {P Q : Finset ι}, Even (m * wt w P + δ) → Even (m * wt w Q + δ) → P ⊂ Q → hf m w δ P < hf m w δ Q := by
    intro P Q hP hQ hPQ
    have h1 := hhf hP; have h2 := hhf hQ
    have := Nat.mul_lt_mul_of_pos_left (wt_lt w hw hPQ) hm
    omega
  unfold Tot At
  rw [cl_split (Ca_symm hs) rk _ _ hd, Finset.sum_image hinj, hVR]
  · congr 1
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := mem_perps.mp hP
    have h2i := hhf hP5
    have hPl : hf m w δ P ≤ l := by
      have := Nat.mul_le_mul_left m (wt_mono w hP1)
      omega
    set i := hf m w δ P with hi
    have hsplit : (((V m w s 0 l S).image Sum.inl ∪ ((perps m w s δ S).image e).filter
        (fun y => rk y < rk (e P))).filter
          (Ca s (e P))) =
        ((V m w s 0 i P).image Sum.inl ∪ (perps m w s δ P).image e) ∪ (V m w s i (l - i) (S \ P)).image Sum.inl := by
      ext x
      rcases x with ⟨a, b, A⟩ | ⟨j, Q⟩
      · simp only [mem_union, mem_filter, mem_image, he, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
          exists_false, or_false, false_and, mem_V, Ca, subset_sdiff]
        constructor
        · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨c1, c2⟩ | ⟨c1, c2⟩⟩
          · exact Or.inl ⟨h1, by omega, c2, h4, h5, h6⟩
          · exact Or.inr ⟨c1, by omega, ⟨h3, c2⟩, h4, h5, h6⟩
        · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, ⟨h3, h3'⟩, h4, h5, h6⟩)
          · exact ⟨⟨h1, by omega, h3.trans hP1, h4, h5, h6⟩, Or.inl ⟨by omega, h3⟩⟩
          · exact ⟨⟨by omega, by omega, h3, h4, h5, h6⟩, Or.inr ⟨h1, h3'⟩⟩
      · simp only [mem_union, mem_filter, mem_image, he, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false,
          exists_false, false_or, or_false, mem_perps, Ca, rk]
        constructor
        · rintro ⟨⟨⟨Q', ⟨h1, h2, h3, h4, h5⟩, h6, rfl⟩, h7⟩, ⟨c1, c2⟩ | ⟨c1, c2⟩⟩
          · omega
          · exact ⟨Q', ⟨c2.subset, h2, h3, c2.ne, h5⟩, h6, rfl⟩
        · rintro ⟨Q', ⟨h1, h2, h3, h4, h5⟩, h6, rfl⟩
          have hlt : Q' ⊂ P := lt_of_le_of_ne h1 h4
          have := hhlt h5 hP5 hlt
          refine ⟨⟨⟨Q', ⟨h1.trans hP1, h2, h3, ?_, h5⟩, h6, rfl⟩, by omega⟩, Or.inr ⟨by omega, hlt⟩⟩
          rintro rfl; exact hlt.not_subset hP1
    rw [hsplit, cl_join (Ca_symm hs) _ _ _ rfl, hVR]
    · rw [Finset.disjoint_left]
      rintro x hx hx'
      obtain ⟨⟨a', b', A⟩, h2, rfl⟩ := mem_image.mp hx'
      rcases mem_union.mp hx with h | h
      · obtain ⟨y, h1, h3⟩ := mem_image.mp h
        obtain rfl := Sum.inl_injective h3
        have h1 := mem_V.mp h1
        have h2 := mem_V.mp h2
        simp only at h1 h2; omega
      · obtain ⟨y, _, h3⟩ := mem_image.mp h
        simp [he] at h3
    · intro x hx y hy
      obtain ⟨⟨a', b', A⟩, h2, rfl⟩ := mem_image.mp hx
      have h2 := mem_V.mp h2
      simp only [subset_sdiff] at h2
      rcases mem_union.mp hy with h | h
      · obtain ⟨⟨a, b, B⟩, h1, rfl⟩ := mem_image.mp h
        have h1 := mem_V.mp h1
        simp only at h1
        refine Or.inr (Or.inl ⟨by simp only; omega, ?_, ?_⟩)
        · exact h2.2.2.1.2.mono_right h1.2.2.1
        · refine h2.2.2.1.2.mono_right fun x hx => ?_
          exact (hP2 x).mp (h1.2.2.1 ((mem_im hs).mp hx))
      · obtain ⟨Q, hQ, rfl⟩ := mem_image.mp h
        obtain ⟨h1, _, _, h4, h5⟩ := mem_perps.mp hQ
        have := hhlt h5 hP5 (lt_of_le_of_ne h1 h4)
        exact Or.inr ⟨by simp only; omega, h2.2.2.1.2.mono_right h1⟩
  · intro x hx y hy hxy hr hc
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hy
    simp only [he, rk] at hr
    rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩
    · simp only at c1; omega
    · simp only at c1; omega

/-! ### the closed form -/

noncomputable def invsub (s : ι → ι) (S : Finset ι) : Finset (Finset ι) := S.powerset.filter (fun P => Inv s P)

theorem mem_invsub {s : ι → ι} {S P : Finset ι} : P ∈ invsub s S ↔ P ⊆ S ∧ Inv s P := by simp [invsub]

theorem mem_rest {s : ι → ι} (hs : ∀ i, s (s i) = i) {S J : Finset ι} {x : ι} :
    x ∈ rest s S J ↔ x ∈ S ∧ x ∉ J ∧ s x ∉ J := by
  simp only [rest, mem_sdiff, mem_union, mem_im hs, not_or]

theorem inv_rest {s : ι → ι} (hs : ∀ i, s (s i) = i) {S J : Finset ι} (hS : Inv s S) : Inv s (rest s S J) := by
  intro x; rw [mem_rest hs, mem_rest hs, hs, hS x]; tauto

theorem lab0_iff {s : ι → ι} (hs : ∀ i, s (s i) = i) {S J : Finset ι} :
    J ∈ lab0 s S ↔ (∀ x ∈ J, x ∈ S) ∧ ∀ x ∈ J, s x ∉ J := by
  rw [mem_lab0, Finset.disjoint_left]
  simp only [mem_im hs]; rfl

theorem wt_image (w : ι → ℕ) {s : ι → ι} (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i) (J : Finset ι) :
    wt w (J.image s) = wt w J := by
  unfold wt
  rw [Finset.sum_image (fun a _ b _ h => by rw [← hs a, h, hs])]
  exact Finset.sum_congr rfl fun i _ => hws i

theorem wt_rest (w : ι → ℕ) {s : ι → ι} (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i) {S J : Finset ι}
    (hS : Inv s S) (hJ : J ∈ lab0 s S) : wt w (rest s S J) + 2 * wt w J = wt w S := by
  obtain ⟨h1, h2⟩ := mem_lab0.mp hJ
  have h3 : J ∪ J.image s ⊆ S := by
    refine Finset.union_subset h1 fun x hx => (hS x).mp (h1 ((mem_im hs).mp hx))
  have h4 := wt_sdiff w h3
  rw [wt_union w h2, wt_image w hs hws] at h4
  unfold rest; omega

/-- the triple reindexing -/
theorem triple (s : ι → ι) (hs : ∀ i, s (s i) = i) {S : Finset ι} (hS : Inv s S)
    (G : Finset ι → Finset ι → Finset ι → Finset ι → ℚ) :
    ∑ P ∈ invsub s S, ∑ J₁ ∈ lab0 s P, ∑ J₂ ∈ lab0 s (S \ P), G (rest s P J₁) J₁ J₂ (rest s (S \ P) J₂) =
      ∑ J ∈ lab0 s S, ∑ P ∈ invsub s (rest s S J), ∑ J₁ ∈ J.powerset, G P J₁ (J \ J₁) (rest s S J \ P) := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2.1 ∪ x.2.2, ⟨rest s x.1 x.2.1, x.2.1⟩⟩)
    (fun y _ => ⟨y.2.1 ∪ (y.2.2 ∪ y.2.2.image s), ⟨y.2.2, y.1 \ y.2.2⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, J₁, J₂⟩ h
    simp only [mem_sigma, mem_invsub, lab0_iff hs, mem_powerset, Finset.subset_iff, mem_union, mem_rest hs, mem_sdiff,
      Inv, hs] at h ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro x (hx | hx); exacts [h1 (h3 x hx), (h5 x hx).1]
    · rintro x (hx | hx) (hx' | hx')
      · exact h4 x hx hx'
      · exact (h5 _ hx').2 ((h2 x).mpr (h3 x hx))
      · exact (h5 _ hx).2 ((h2 x).mp (h3 _ hx'))
      · exact h6 x hx hx'
    · rintro x ⟨hx, h7, h8⟩
      refine ⟨h1 hx, ?_, ?_⟩
      · rintro (h | h); exacts [h7 h, (h5 x h).2 hx]
      · rintro (h | h); exacts [h8 h, (h5 _ h).2 ((h2 x).mpr hx)]
    · intro x; rw [h2 x]; tauto
    · intro x hx; exact Or.inl hx
  · rintro ⟨J, P, J₁⟩ h
    simp only [mem_sigma, mem_invsub, lab0_iff hs, mem_powerset, Finset.subset_iff, mem_union, mem_rest hs, mem_sdiff,
      Inv, hs, mem_im hs] at h ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro x (hx | hx | hx)
      exacts [(h3 hx).1, h1 x (h5 hx), (hS x).mp (h1 _ (h5 hx))]
    · intro x; rw [h4 x]; tauto
    · intro x hx; exact Or.inr (Or.inl hx)
    · intro x hx hx'; exact h2 x (h5 hx) (h5 hx')
    · rintro x ⟨hx, hx'⟩
      refine ⟨h1 x hx, ?_⟩
      rintro (h | h | h)
      exacts [(h3 h).2.1 hx, hx' h, h2 x hx (h5 h)]
    · rintro x ⟨hx, _⟩ ⟨h, _⟩; exact h2 x hx h
  · rintro ⟨P, J₁, J₂⟩ h
    simp only [mem_sigma, mem_invsub, lab0_iff hs, Finset.subset_iff, mem_sdiff, Inv] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
    have e1 : rest s P J₁ ∪ (J₁ ∪ J₁.image s) = P := by
      ext x; simp only [mem_union, mem_rest hs, mem_im hs]
      have := h3 x; have := h3 (s x); have := h2 x; tauto
    have e2 : (J₁ ∪ J₂) \ J₁ = J₂ := by
      ext x; simp only [mem_union, mem_sdiff]
      have := h3 x; have := h5 x; tauto
    simp only [e1, e2]
  · rintro ⟨J, P, J₁⟩ h
    simp only [mem_sigma, mem_invsub, lab0_iff hs, mem_powerset, Finset.subset_iff, mem_rest hs, Inv] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    have e1 : J₁ ∪ J \ J₁ = J := by
      ext x; simp only [mem_union, mem_sdiff]; have := @h5 x; tauto
    have e2 : rest s (P ∪ (J₁ ∪ J₁.image s)) J₁ = P := by
      ext x; simp only [mem_union, mem_rest hs, mem_im hs]
      have := @h3 x; have := @h5 x; have := @h5 (s x); tauto
    simp only [e1, e2]
  · rintro ⟨P, J₁, J₂⟩ h
    simp only [mem_sigma, mem_invsub, lab0_iff hs, Finset.subset_iff, mem_sdiff, Inv] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
    have e2 : (J₁ ∪ J₂) \ J₁ = J₂ := by
      ext x; simp only [mem_union, mem_sdiff]
      have := h3 x; have := h5 x; tauto
    have e3 : rest s S (J₁ ∪ J₂) \ rest s P J₁ = rest s (S \ P) J₂ := by
      ext x; simp only [mem_union, mem_rest hs, mem_sdiff]
      have := h3 x; have := h3 (s x); have := h2 x; have := h5 x; have := h5 (s x); have := @h1 x; tauto
    simp only [e2, e3]

/-- half the size, as a rational number -/
def hq (m : ℕ) (w : ι → ℕ) (δ : ℕ) (F : Finset ι) : ℚ := ((m * wt w F + δ : ℕ) : ℚ) / 2

theorem R_half (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i) {δ l : ℕ}
    {S : Finset ι} (hS : Inv s S) (hl : 2 * l = m * wt w S + δ) :
    R m w s l S = ∑ J ∈ lab0 s S, p m w (hq m w δ (rest s S J)) J := by
  unfold R
  refine Finset.sum_congr rfl fun J hJ => ?_
  have h1 := wt_rest w hs hws hS hJ
  have h2 : m * wt w (rest s S J) + 2 * (m * wt w J) = m * wt w S := by rw [← h1]; ring
  rw [if_pos (by omega)]
  congr 1
  unfold hq
  have h3 : (2 : ℚ) * l = (m * wt w S + δ : ℕ) := by exact_mod_cast hl
  have h4 : ((m * wt w (rest s S J) : ℕ) : ℚ) + 2 * (m * wt w J : ℕ) = (m * wt w S : ℕ) := by exact_mod_cast h2
  push_cast at *
  linarith

/-- the closed form of the axis structure for a cell weight `κ` -/
noncomputable def Kf (m : ℕ) (w : ι → ℕ) (s : ι → ι) (δ : ℕ) (κ : Finset ι → ℚ) (S : Finset ι) : ℚ :=
  ∑ J ∈ lab0 s S, κ (rest s S J) * p m w (hq m w δ (rest s S J)) J

/-- sum of the cell weights of the admissible invariant subsets -/
noncomputable def Sk (m : ℕ) (w : ι → ℕ) (s : ι → ι) (δ : ℕ) (κ : Finset ι → ℚ) (F : Finset ι) : ℚ :=
  ∑ P ∈ invsub s F, if Even (m * wt w P + δ) then κ P else 0

theorem inv_sdiff {s : ι → ι} {S P : Finset ι} (hS : Inv s S) (hP : Inv s P) : Inv s (S \ P) := by
  intro x; rw [mem_sdiff, mem_sdiff, hS x, hP x]

theorem conv (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i) (δ δ₂ : ℕ)
    (κ : Finset ι → ℚ) {S : Finset ι} (hS : Inv s S) :
    ∑ P ∈ invsub s S, (if Even (m * wt w P + δ) then
        Kf m w s δ κ P * ∑ J ∈ lab0 s (S \ P), p m w (hq m w δ₂ (rest s (S \ P) J)) J else 0) =
      ∑ J ∈ lab0 s S, Sk m w s δ κ (rest s S J) * p m w (hq m w (δ + δ₂) (rest s S J)) J := by
  let G : Finset ι → Finset ι → Finset ι → Finset ι → ℚ := fun P' J₁ J₂ F₂ => if Even (m * wt w P' + δ) then
          κ P' * p m w (hq m w δ P') J₁ * p m w (hq m w δ₂ F₂) J₂ else 0
  have h1 : ∀ P ∈ invsub s S, (if Even (m * wt w P + δ) then
        Kf m w s δ κ P * ∑ J ∈ lab0 s (S \ P), p m w (hq m w δ₂ (rest s (S \ P) J)) J else 0) =
      ∑ J₁ ∈ lab0 s P, ∑ J₂ ∈ lab0 s (S \ P),
        G
          (rest s P J₁) J₁ J₂ (rest s (S \ P) J₂) := by
    intro P hP
    obtain ⟨_, hP2⟩ := mem_invsub.mp hP
    have hpar : ∀ J₁ ∈ lab0 s P, (Even (m * wt w (rest s P J₁) + δ) ↔ Even (m * wt w P + δ)) := by
      intro J₁ hJ
      have h := wt_rest w hs hws hP2 hJ
      have : m * wt w P + δ = m * wt w (rest s P J₁) + δ + 2 * (m * wt w J₁) := by rw [← h]; ring
      rw [this]; simp only [Nat.even_iff]; omega
    by_cases hE : Even (m * wt w P + δ)
    · rw [if_pos hE, Kf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J₁ hJ₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J₂ _ => ?_
      simp only [G, if_pos ((hpar J₁ hJ₁).mpr hE)]
    · rw [if_neg hE]
      symm
      refine Finset.sum_eq_zero fun J₁ hJ₁ => Finset.sum_eq_zero fun J₂ _ => ?_
      simp only [G, if_neg (fun h => hE ((hpar J₁ hJ₁).mp h))]
  rw [Finset.sum_congr rfl h1, triple s hs hS G]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Sk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P hP => ?_
  by_cases hE : Even (m * wt w P + δ)
  · simp only [G, if_pos hE, mul_assoc]
    rw [← Finset.mul_sum, hurwitz]
    congr 2
    have := wt_sdiff w (mem_invsub.mp hP).1
    unfold hq
    rw [← this]; push_cast; ring
  · simp only [G, if_neg hE, Finset.sum_const_zero, zero_mul]

theorem inv_empty (s : ι → ι) : Inv s (∅ : Finset ι) := by intro x; simp

theorem lab0_empty (s : ι → ι) : lab0 s (∅ : Finset ι) = {∅} := by
  ext J; simp only [mem_lab0, mem_singleton, Finset.subset_empty]
  constructor
  · exact fun h => h.1
  · rintro rfl; simp

theorem rest_empty (s : ι → ι) (S : Finset ι) : rest s S ∅ = S := by simp [rest]

/-- axis structure with second end a side: the closed form -/
theorem Tot_closed (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hm : 0 < m) (hw : ∀ i, 0 < w i) (hs : ∀ i, s (s i) = i)
    (hws : ∀ i, w (s i) = w i) (δ : ℕ) (hδ : δ ≤ 1) (κ : Finset ι → ℚ) (hκ0 : δ = 0 → κ ∅ = 1) (U : Finset ι)
    (hκ : ∀ F ⊆ U, Inv s F → F ≠ ∅ → Even (m * wt w F + δ) → Sk m w s δ κ F = if δ = 0 then 2 else 1) :
    ∀ n : ℕ, ∀ S ⊆ U, S.card = n → Inv s S → S ≠ ∅ → Even (m * wt w S + δ) →
      Tot m w s δ (hf m w δ S) S = Kf m w s δ κ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hSU hn hS hne hE
    have h2 : ∀ {P : Finset ι}, Even (m * wt w P + δ) → 2 * hf m w δ P = m * wt w P + δ := by
      intro P hP; unfold hf; exact Nat.two_mul_div_two_of_even hP
    have hR : ∀ P ∈ invsub s S, Even (m * wt w P + δ) →
        R m w s (hf m w δ S - hf m w δ P) (S \ P) = ∑ J ∈ lab0 s (S \ P), p m w (hq m w 0 (rest s (S \ P) J)) J := by
      intro P hP hPE
      obtain ⟨h3, h4⟩ := mem_invsub.mp hP
      apply R_half m w s hs hws (inv_sdiff hS h4)
      have h5 : m * wt w P + m * wt w (S \ P) = m * wt w S := by rw [← mul_add, wt_sdiff w h3]
      have := h2 hE; have := h2 hPE; omega
    have hc := conv m w s hs hws δ 0 κ hS
    have hsum : ∑ P ∈ perps m w s δ S, Tot m w s δ (hf m w δ P) P * R m w s (hf m w δ S - hf m w δ P) (S \ P) =
        ∑ P ∈ ((invsub s S).erase S).erase ∅, (if Even (m * wt w P + δ) then
          Kf m w s δ κ P * ∑ J ∈ lab0 s (S \ P), p m w (hq m w 0 (rest s (S \ P) J)) J else 0) := by
      rw [← Finset.sum_filter]
      have : perps m w s δ S = (((invsub s S).erase S).erase ∅).filter (fun P => Even (m * wt w P + δ)) := by
        ext P; simp only [mem_perps, mem_filter, mem_erase, mem_invsub]; tauto
      rw [← this]
      refine Finset.sum_congr rfl fun P hP => ?_
      obtain ⟨h3, h4, h5, h6, h7⟩ := mem_perps.mp hP
      rw [hR P (mem_invsub.mpr ⟨h3, h4⟩) h7,
        ih P.card (by rw [← hn]; exact Finset.card_lt_card (lt_of_le_of_ne h3 h6)) P (h3.trans hSU) rfl h4 h5 h7]
    have hSm : S ∈ invsub s S := mem_invsub.mpr ⟨subset_rfl, hS⟩
    have h0m : ∅ ∈ (invsub s S).erase S := mem_erase.mpr ⟨hne.symm, mem_invsub.mpr ⟨by simp, inv_empty s⟩⟩
    rw [← Finset.add_sum_erase _ _ hSm, ← Finset.add_sum_erase _ _ h0m, ← hsum, if_pos hE] at hc
    have hR0 := R_half m w s hs hws hS (h2 hE)
    have hSS : ∑ J ∈ lab0 s (S \ S), p m w (hq m w 0 (rest s (S \ S) J)) J = 1 := by
      rw [Finset.sdiff_self, lab0_empty, Finset.sum_singleton, p_empty]
    have hr : ∑ J ∈ lab0 s S, Sk m w s δ κ (rest s S J) * p m w (hq m w (δ + 0) (rest s S J)) J =
        (if δ = 0 then 2 else 1) * R m w s (hf m w δ S) S := by
      rw [hR0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => ?_
      by_cases hF : rest s S J = ∅
      · have h3 := wt_rest w hs hws hS hJ
        have hJne : J ≠ ∅ := by rintro rfl; exact hne (by rwa [rest_empty] at hF)
        by_cases hd : δ = 0
        · subst hd; rw [hF]
          have : hq m w (0 + 0) (∅ : Finset ι) = 0 := by simp [hq, wt_empty]
          have h' : hq m w 0 (∅ : Finset ι) = 0 := by simp [hq, wt_empty]
          simp only [this, h', p_zero m w hJne, mul_zero]
        · exfalso
          rw [hF, wt_empty, zero_add] at h3
          rw [← h3, Nat.even_add] at hE
          have : Even (m * (2 * wt w J)) := ⟨m * wt w J, by ring⟩
          have h1 := hE.mp this
          obtain ⟨c, hc⟩ := h1; omega
      · have h3 := wt_rest w hs hws hS hJ
        have h4 : m * wt w S + δ = m * wt w (rest s S J) + δ + 2 * (m * wt w J) := by rw [← h3]; ring
        have hE' : Even (m * wt w (rest s S J) + δ) := by
          rw [h4, Nat.even_add] at hE; exact hE.mpr ⟨m * wt w J, by ring⟩
        rw [hκ (rest s S J) (Finset.sdiff_subset.trans hSU) (inv_rest hs hS) hF hE', add_zero]
    rw [hr, hSS, mul_one] at hc
    rw [Tot_rec m w s hm hw hs δ _ S (h2 hE).ge]
    by_cases hd : δ = 0
    · rw [if_pos (by rw [hd, wt_empty]; exact ⟨0, by simp⟩), if_pos hd, Finset.sdiff_empty] at hc
      have hK0 : Kf m w s δ κ ∅ = 1 := by
        rw [Kf, lab0_empty, Finset.sum_singleton, rest_empty, p_empty, hκ0 hd, mul_one]
      have hR1 := hR0
      rw [hd] at hR1 hc hK0 ⊢
      rw [hK0, one_mul, ← hR1] at hc
      linarith
    · have hd1 : δ = 1 := by omega
      rw [if_neg (by rw [hd1, wt_empty]; simp), if_neg hd] at hc
      linarith

/-- axis structure with both ends a vertex -/
theorem Tot_VV (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hm : 0 < m) (hw : ∀ i, 0 < w i) (hs : ∀ i, s (s i) = i)
    (hws : ∀ i, w (s i) = w i) (κ : Finset ι → ℚ) (S : Finset ι)
    (hκ : ∀ F ⊆ S, Inv s F → F ≠ ∅ → Even (m * wt w F + 1) → Sk m w s 1 κ F = 1)
    (hS : Inv s S) (hE : Even (m * wt w S)) {l : ℕ} (hl : 2 * l = m * wt w S + 2) :
    Tot m w s 1 l S = ∑ J ∈ lab0 s S, (1 - Sk m w s 1 κ (rest s S J)) * p m w (hq m w 2 (rest s S J)) J := by
  have hc := conv m w s hs hws 1 1 κ hS
  have h2 : ∀ {P : Finset ι}, Even (m * wt w P + 1) → 2 * hf m w 1 P = m * wt w P + 1 := by
    intro P hP; unfold hf; exact Nat.two_mul_div_two_of_even hP
  have hsum : ∑ P ∈ perps m w s 1 S, Tot m w s 1 (hf m w 1 P) P * R m w s (l - hf m w 1 P) (S \ P) =
        ∑ P ∈ invsub s S, (if Even (m * wt w P + 1) then
          Kf m w s 1 κ P * ∑ J ∈ lab0 s (S \ P), p m w (hq m w 1 (rest s (S \ P) J)) J else 0) := by
    rw [← Finset.sum_filter]
    have : perps m w s 1 S = (invsub s S).filter (fun P => Even (m * wt w P + 1)) := by
      ext P; simp only [mem_perps, mem_filter, mem_invsub]
      constructor
      · tauto
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine ⟨h3, h4, ?_, ?_, h5⟩
        · rintro rfl; rw [wt_empty] at h5; revert h5; simp
        · rintro rfl; rw [Nat.even_add] at h5; exact absurd (h5.mp hE) (by decide)
    rw [← this]
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨h3, h4, h5, h6, h7⟩ := mem_perps.mp hP
    rw [Tot_closed m w s hm hw hs hws 1 le_rfl κ (by omega) S (by simpa using hκ) _ P h3 rfl h4 h5 h7,
      R_half m w s hs hws (δ := 1) (inv_sdiff hS h4)]
    have h8 : m * wt w P + m * wt w (S \ P) = m * wt w S := by rw [← mul_add, wt_sdiff w h3]
    have := h2 h7; omega
  rw [Tot_rec m w s hm hw hs 1 l S (by omega), hsum, hc, R_half m w s hs hws (δ := 2) hS hl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  ring

end P4TR

namespace P4TR
open Finset
open scoped Classical

/-- the Euler zigzag numbers: `sec x + tan x = sum E_n x^n / n!` -/
noncomputable def zz (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n ((1 + PowerSeries.sin ℚ) * (PowerSeries.cos ℚ)⁻¹)

/-- the signed number `(-1)^(n/2) E_n` -/
noncomputable def sz (n : ℕ) : ℚ := (-1) ^ (n / 2) * zz n

namespace ZZ
open PowerSeries

noncomputable def Z : ℚ⟦X⟧ := (1 + sin ℚ) * (cos ℚ)⁻¹

theorem cos0 : constantCoeff (cos ℚ) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]

theorem Z_cos : Z * cos ℚ = 1 + sin ℚ := by
  unfold Z; rw [mul_assoc, PowerSeries.inv_mul_cancel _ cos0, mul_one]

theorem cos_c (n : ℕ) : coeff n (cos ℚ) = (if Even n then (-1 : ℚ) ^ (n / 2) else 0) / n.factorial := by
  unfold cos; rw [coeff_mk]; split_ifs <;> simp

theorem sin_c (n : ℕ) : coeff n (sin ℚ) = (if Even n then (0 : ℚ) else (-1) ^ (n / 2)) / n.factorial := by
  unfold sin; rw [coeff_mk]; split_ifs <;> simp

theorem d_cos : d⁄dX (cos ℚ) = -sin ℚ := by
  ext n; rw [coeff_derivative, map_neg, cos_c, sin_c, Nat.factorial_succ]
  rcases Nat.even_or_odd n with hn | hn
  · rw [if_neg (by rw [Nat.even_add_one]; tauto), if_pos hn]; simp
  · rw [if_pos hn.add_one, if_neg (by rw [Nat.not_even_iff_odd]; exact hn)]
    have : (n + 1) / 2 = n / 2 + 1 := by obtain ⟨c, rfl⟩ := hn; omega
    rw [this, pow_succ]; push_cast; field_simp

theorem d_sin : d⁄dX (sin ℚ) = cos ℚ := by
  ext n; rw [coeff_derivative, cos_c, sin_c, Nat.factorial_succ]
  rcases Nat.even_or_odd n with hn | hn
  · rw [if_neg (by rw [Nat.even_add_one]; tauto), if_pos hn]
    have : (n + 1) / 2 = n / 2 := by obtain ⟨c, rfl⟩ := hn; omega
    rw [this]; push_cast; field_simp
  · rw [if_pos hn.add_one, if_neg (by rw [Nat.not_even_iff_odd]; exact hn)]; simp

theorem cos_sq_add_sin_sq : cos ℚ * cos ℚ + sin ℚ * sin ℚ = 1 := by
  apply derivative.ext
  · simp only [map_add, Derivation.leibniz, d_cos, d_sin, smul_eq_mul, derivative_one]; ring
  · have h1 : constantCoeff (cos ℚ) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]
    have h2 : constantCoeff (sin ℚ) = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [sin]
    simp [h1, h2]

theorem Z_sin : Z * sin ℚ = Z - cos ℚ := by
  have h : cos ℚ ≠ 0 := by intro h; exact cos0 (by rw [h]; simp)
  apply mul_right_cancel₀ h
  have h2 := cos_sq_add_sin_sq
  calc Z * sin ℚ * cos ℚ = (Z * cos ℚ) * sin ℚ := by ring
    _ = (1 + sin ℚ) * sin ℚ := by rw [Z_cos]
    _ = Z * cos ℚ - cos ℚ * cos ℚ := by rw [Z_cos]; linear_combination h2
    _ = (Z - cos ℚ) * cos ℚ := by ring

theorem zz_coeff (n : ℕ) : coeff n Z = zz n / n.factorial := by
  unfold zz Z; field_simp

theorem conv_choose (g : ℕ → ℚ) (P : ℚ⟦X⟧) (hP : ∀ n, coeff n P = g n / n.factorial) (n : ℕ) :
    (n.factorial : ℚ) * coeff n (Z * P) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (zz k * g (n - k)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Z * coeff j P), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [zz_coeff, hP, Nat.cast_choose ℚ hk']
  field_simp

/-- odd case -/
theorem odd_sum {f : ℕ} (hf : ¬ Even f) :
    ∑ k ∈ range (f + 1), (f.choose k : ℚ) * (if Even k then 0 else sz k) = 1 := by
  have h := conv_choose _ (cos ℚ) cos_c f
  rw [Z_cos, map_add, sin_c, if_neg hf, coeff_one, if_neg (by rintro rfl; simp at hf), zero_add] at h
  have h1 : (-1 : ℚ) ^ (f / 2) * (-1) ^ (f / 2) = 1 := by rw [← mul_pow]; simp
  have h2 : (f.factorial : ℚ) * ((-1) ^ (f / 2) / f.factorial) = (-1) ^ (f / 2) := by field_simp
  rw [h2] at h
  rw [← h1]
  conv_rhs => rw [mul_comm]; enter [1]; rw [h]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ f := by simpa [Nat.lt_succ_iff] using hk
  by_cases hE : Even k
  · rw [if_pos hE, if_neg]
    · ring
    · rw [Nat.even_sub hk']; tauto
  · rw [if_neg hE, if_pos (by rw [Nat.even_sub hk']; tauto), sz]
    have : f / 2 = (f - k) / 2 + k / 2 := by
      rw [Nat.not_even_iff] at hf hE; omega
    have h3 : (-1 : ℚ) ^ ((f - k) / 2) * (-1) ^ ((f - k) / 2) = 1 := by rw [← mul_pow]; simp
    rw [this, pow_add]
    linear_combination (-(f.choose k : ℚ) * zz k * (-1) ^ (k / 2)) * h3

/-- even case, odd subsets -/
theorem even_sum {f : ℕ} (hf : Even f) :
    ∑ k ∈ range (f + 1), (f.choose k : ℚ) * (if Even k then 0 else sz k) = 1 - sz f := by
  have h := conv_choose _ (sin ℚ) sin_c f
  rw [Z_sin, map_sub, cos_c, if_pos hf, zz_coeff] at h
  have h2 : (f.factorial : ℚ) * (zz f / f.factorial - (-1) ^ (f / 2) / f.factorial) = zz f - (-1) ^ (f / 2) := by
    field_simp
  rw [h2] at h
  have h1 : (-1 : ℚ) ^ (f / 2) * (-1) ^ (f / 2) = 1 := by rw [← mul_pow]; simp
  have h4 : 1 - sz f = -(-1) ^ (f / 2) * (zz f - (-1) ^ (f / 2)) := by
    unfold sz; linear_combination -h1
  rw [h4, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ f := by simpa [Nat.lt_succ_iff] using hk
  by_cases hE : Even k
  · rw [if_pos hE, if_pos]
    · ring
    · rw [Nat.even_sub hk']; tauto
  · rw [if_neg hE, if_neg (by rw [Nat.even_sub hk']; tauto), sz]
    have : f / 2 = (f - k) / 2 + k / 2 + 1 := by
      rw [Nat.not_even_iff] at hE; rw [Nat.even_iff] at hf; omega
    have h3 : (-1 : ℚ) ^ ((f - k) / 2) * (-1) ^ ((f - k) / 2) = 1 := by rw [← mul_pow]; simp
    rw [this, pow_add, pow_add]
    linear_combination (-(f.choose k : ℚ) * zz k * (-1) ^ (k / 2)) * h3

theorem zz_zero : zz 0 = 1 := by
  have h := congrArg constantCoeff Z_cos
  rw [map_mul, map_add] at h
  have h1 : constantCoeff (cos ℚ) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]
  have h2 : constantCoeff (sin ℚ) = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [sin]
  have h3 := zz_coeff 0
  rw [coeff_zero_eq_constantCoeff_apply] at h3
  rw [h1, h2, h3] at h
  simpa using h

/-- even case, even subsets -/
theorem even_sum' {f : ℕ} (hf : Even f) (h0 : f ≠ 0) :
    ∑ k ∈ range (f + 1), (f.choose k : ℚ) * (if Even k then sz k else 0) = 0 := by
  have h := conv_choose _ (cos ℚ) cos_c f
  rw [Z_cos, map_add, sin_c, if_pos hf, coeff_one, if_neg h0] at h
  have h' : ∑ k ∈ range (f + 1), (f.choose k : ℚ) * (zz k * if Even (f - k) then (-1) ^ ((f - k) / 2) else 0) = 0 := by
    rw [← h]; simp
  have h'' := congrArg (fun q => (-1 : ℚ) ^ (f / 2) * q) h'
  simp only [mul_zero, Finset.mul_sum] at h''
  refine Eq.trans ?_ h''
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ f := by simpa [Nat.lt_succ_iff] using hk
  by_cases hE : Even k
  · rw [if_pos hE, if_pos (by rw [Nat.even_sub hk']; tauto), sz]
    have : f / 2 = (f - k) / 2 + k / 2 := by
      rw [Nat.even_iff] at hf hE; omega
    have h3 : (-1 : ℚ) ^ ((f - k) / 2) * (-1) ^ ((f - k) / 2) = 1 := by rw [← mul_pow]; simp
    rw [this, pow_add]
    linear_combination (-(f.choose k : ℚ) * zz k * (-1) ^ (k / 2)) * h3
  · rw [if_neg hE, if_neg]
    · ring
    · rw [Nat.even_sub hk']; tauto

/-- the zigzag numbers are positive -/
theorem zz_pos (n : ℕ) : 0 < zz n := by
  have hd : (2 : ℚ⟦X⟧) * d⁄dX Z = Z * Z + 1 := by
    have h : cos ℚ ≠ 0 := by intro h; exact cos0 (by rw [h]; simp)
    have e := congrArg (fun q => d⁄dX q) Z_cos
    simp only [map_add, Derivation.leibniz, d_cos, d_sin, smul_eq_mul, derivative_one, zero_add] at e
    apply mul_right_cancel₀ h
    apply mul_right_cancel₀ h
    have h2 := cos_sq_add_sin_sq
    have h5 := Z_cos
    have h6 := Z_sin
    linear_combination (2 * cos ℚ) * e + (2 * sin ℚ - Z * cos ℚ - 1 - sin ℚ) * h5 + h2
  have hrec : ∀ n, 2 * zz (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (zz k * zz (n - k)) + if n = 0 then 1 else 0 := by
    intro n
    have h := congrArg (fun q => (n.factorial : ℚ) * coeff n q) hd
    simp only [map_add, mul_add] at h
    rw [conv_choose zz Z zz_coeff] at h
    have h2 : coeff n ((2 : ℚ⟦X⟧) * d⁄dX Z) = 2 * (coeff (n + 1) Z * (n + 1)) := by
      rw [two_mul, map_add, coeff_derivative]; ring
    rw [h2, zz_coeff, Nat.factorial_succ, coeff_one] at h
    have h3 : (n.factorial : ℚ) * (2 * (zz (n + 1) / ((n + 1) * n.factorial : ℕ) * (n + 1))) = 2 * zz (n + 1) := by
      push_cast; field_simp
    rw [h3] at h
    rw [h]; congr 1
    split_ifs with h0
    · subst h0; simp
    · simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [zz_zero]; norm_num
    · have h := hrec n
      have h1 : 0 < ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (zz k * zz (n - k)) := by
        refine Finset.sum_pos (fun k hk => ?_) ⟨0, by simp⟩
        have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
        have := Nat.choose_pos hk'
        have := ih k (by omega); have := ih (n - k) (by omega)
        positivity
      have h2 : (0 : ℚ) ≤ if n = 0 then 1 else 0 := by split_ifs <;> norm_num
      linarith

end ZZ
end P4TR

namespace P4TR
open Finset
open scoped Classical

variable {ι : Type*}

/-- the labels fixed by the mirror map -/
noncomputable def fx (s : ι → ι) (S : Finset ι) : Finset ι := S.filter (fun i => s i = i)

theorem wt_parity (w : ι → ℕ) (s : ι → ι) (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i)
    (ho : ∀ i, s i = i → Odd (w i)) {P : Finset ι} (hP : Inv s P) : Even (wt w P) ↔ Even (fx s P).card := by
  have h : ∑ i ∈ P, ((w i : ZMod 2) + if s i = i then 1 else 0) = 0 := by
    refine Finset.sum_involution (fun i _ => s i) ?_ ?_ ?_ ?_
    · intro i _
      have : (s (s i) = s i) ↔ (s i = i) := by rw [hs]; exact eq_comm
      simp only [hws, this]
      exact CharTwo.add_self_eq_zero _
    · intro i _ h1 h2
      apply h1
      rw [if_pos h2]
      obtain ⟨c, hc⟩ := ho i h2
      rw [hc]; push_cast
      have : (2 : ZMod 2) = 0 := rfl
      rw [this]; ring_nf; exact this
    · intro i hi; exact (hP i).mpr hi
    · intro i _; exact hs i
  rw [Finset.sum_add_distrib, Finset.sum_boole] at h
  have h2 : ((wt w P + (fx s P).card : ℕ) : ZMod 2) = 0 := by
    rw [← h]; unfold wt fx; push_cast; rfl
  rw [ZMod.natCast_eq_zero_iff_even, Nat.even_add] at h2
  exact h2

theorem wt_one (J : Finset ι) : wt (fun _ => 1) J = J.card := by simp [wt]

/-- the cell weight for a vertex end -/
noncomputable def κ1 (s : ι → ι) (P : Finset ι) : ℚ := if ∀ i ∈ P, s i = i then sz P.card else 0

theorem Sk1 (m : ℕ) (hmo : Odd m) (w : ι → ℕ) (s : ι → ι) (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i)
    (ho : ∀ i, s i = i → Odd (w i)) (F : Finset ι) :
    Sk m w s 1 (κ1 s) F = ∑ k ∈ range ((fx s F).card + 1), ((fx s F).card.choose k : ℚ) * (if Even k then 0 else sz k) := by
  have h1 : Sk m w s 1 (κ1 s) F = ∑ P ∈ (fx s F).powerset, (if Even P.card then 0 else sz P.card) := by
    unfold Sk
    symm
    have hsub : (fx s F).powerset ⊆ invsub s F := by
      intro P hP
      have hP' := mem_powerset.mp hP
      refine mem_invsub.mpr ⟨hP'.trans (Finset.filter_subset _ _), fun x => ?_⟩
      constructor
      · intro h; have := (mem_filter.mp (hP' h)).2; rw [hs] at this; rwa [← this] at h
      · intro h; rwa [(mem_filter.mp (hP' h)).2]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun P hP => ?_
      have hP' := mem_powerset.mp hP
      have hall : ∀ i ∈ P, s i = i := fun i hi => (mem_filter.mp (hP' hi)).2
      have hfx : fx s P = P := by unfold fx; exact Finset.filter_true_of_mem hall
      have := wt_parity w s hs hws ho (mem_invsub.mp (hsub hP)).2
      rw [hfx] at this
      have h2 : Even (m * wt w P + 1) ↔ ¬ Even P.card := by
        rw [Nat.even_add_one, Nat.even_mul, ← this]
        have := Nat.not_even_iff_odd.mpr hmo
        tauto
      unfold κ1
      rw [if_pos hall]
      by_cases hc : Even P.card
      · rw [if_pos hc, if_neg (fun h => h2.mp h hc)]
      · rw [if_neg hc, if_pos (h2.mpr hc)]
    · intro P hP hP'
      have : ¬ ∀ i ∈ P, s i = i := fun h =>
        hP' (mem_powerset.mpr fun i hi => mem_filter.mpr ⟨(mem_invsub.mp hP).1 hi, h i hi⟩)
      unfold κ1; rw [if_neg this]; simp
  rw [h1, Finset.sum_powerset_apply_card (fun k => if Even k then (0 : ℚ) else sz k)]
  exact Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]

theorem fx_rest {s : ι → ι} (hs : ∀ i, s (s i) = i) {S J : Finset ι} (hJ : J ∈ lab0 s S) :
    fx s (rest s S J) = fx s S := by
  have h := ((lab0_iff hs).mp hJ).2
  ext x; simp only [fx, mem_filter, mem_rest hs]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩
    have : x ∉ J := fun hx => h x hx (by rwa [h2])
    exact ⟨⟨h1, this, by rwa [h2]⟩, h2⟩

/-- `T` picks one label from each pair -/
structure Trans (s : ι → ι) (S T : Finset ι) : Prop where
  sub : T ⊆ S
  one : ∀ x ∈ S, s x ≠ x → (x ∈ T ↔ s x ∉ T)
  ne : ∀ x ∈ T, s x ≠ x

theorem exists_trans [Countable ι] (s : ι → ι) (hs : ∀ i, s (s i) = i) {S : Finset ι} (hS : Inv s S) :
    ∃ T, Trans s S T := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  refine ⟨S.filter (fun x => e x < e (s x)), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx hne
    have h1 : e x ≠ e (s x) := fun h => hne (he h).symm
    simp only [mem_filter, hs, hS x, hx, true_and]; omega
  · intro x hx h; have := (mem_filter.mp hx).2; rw [h] at this; exact lt_irrefl _ this

theorem Trans.lab {s : ι → ι} (hs : ∀ i, s (s i) = i) {S T : Finset ι} (h : Trans s S T) : T ∈ lab0 s S :=
  (lab0_iff hs).mpr ⟨fun _ hx => h.sub hx, fun x hx => (h.one x (h.sub hx) (h.ne x hx)).mp hx⟩

theorem Trans.rest_eq {s : ι → ι} (hs : ∀ i, s (s i) = i) {S T : Finset ι} (h : Trans s S T) : rest s S T = fx s S := by
  ext x; simp only [mem_rest hs, fx, mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    by_contra hne; exact h2 ((h.one x h1 hne).mpr h3)
  · rintro ⟨h1, h2⟩
    have : x ∉ T := fun hx => h.ne x hx h2
    exact ⟨h1, this, by rwa [h2]⟩

theorem count (w : ι → ℕ) {s : ι → ι} (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i) {S T : Finset ι}
    (hS : Inv s S) (h : Trans s S T) (g : ℕ → ℕ → ℚ) :
    ∑ J ∈ lab0 s S, g J.card (wt w J) = ∑ B ∈ T.powerset, 2 ^ B.card * g B.card (wt w B) := by
  have h0 : ∀ B ∈ T.powerset, (2 : ℚ) ^ B.card * g B.card (wt w B) = ∑ _A ∈ B.powerset, g B.card (wt w B) := by
    intro B _; rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; rfl
  have hTn : ∀ x ∈ T, s x ∉ T := ((lab0_iff hs).mp (h.lab hs)).2
  rw [Finset.sum_congr rfl h0, Finset.sum_sigma']
  symm
  have hdis : ∀ A B : Finset ι, B ⊆ T → A ⊆ B → Disjoint A ((B \ A).image s) := by
    intro A B hB hA
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := mem_sdiff.mp ((mem_im hs).mp hx')
    exact hTn x (hB (hA hx)) (hB this.1)
  refine Finset.sum_bij' (fun x _ => x.2 ∪ (x.1 \ x.2).image s)
    (fun J _ => ⟨T.filter (fun x => x ∈ J ∨ s x ∈ J), J ∩ T⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, A⟩ hx
    simp only [mem_sigma, mem_powerset] at hx
    obtain ⟨hB, hA⟩ := hx
    rw [lab0_iff hs]
    simp only [mem_union, mem_im hs, mem_sdiff, hs]
    constructor
    · rintro x (hx | ⟨hx, _⟩)
      · exact h.sub (hB (hA hx))
      · exact (hS x).mp (h.sub (hB hx))
    · rintro x (hx | ⟨hx, hx'⟩) (hy | ⟨hy, hy'⟩)
      · exact hTn x (hB (hA hx)) (hB (hA hy))
      · exact hy' hx
      · exact hx' hy
      · exact hTn x (hB hy) (hB hx)
  · intro J _
    simp only [mem_sigma, mem_powerset]
    refine ⟨Finset.filter_subset _ _, fun x hx => ?_⟩
    have := mem_inter.mp hx
    exact mem_filter.mpr ⟨this.2, Or.inl this.1⟩
  · rintro ⟨B, A⟩ hx
    simp only [mem_sigma, mem_powerset] at hx
    obtain ⟨hB, hA⟩ := hx
    have e1 : T.filter (fun x => x ∈ A ∪ (B \ A).image s ∨ s x ∈ A ∪ (B \ A).image s) = B := by
      ext x; simp only [mem_filter, mem_union, mem_im hs, mem_sdiff, hs]
      have := @hA x; have := @hA (s x); have := @hB x; have := @hB (s x); have := hTn x; tauto
    have e2 : (A ∪ (B \ A).image s) ∩ T = A := by
      ext x; simp only [mem_inter, mem_union, mem_im hs, mem_sdiff]
      have := @hA x; have := @hB x; have := @hB (s x); have := hTn x; tauto
    simp only [e1, e2]
  · intro J hJ
    obtain ⟨h1, h2⟩ := (lab0_iff hs).mp hJ
    ext x; simp only [mem_filter, mem_union, mem_im hs, mem_sdiff, mem_inter, hs]
    have := h1 x; have := h2 x; have a1 := h.one x
    have a2 : s x = x → x ∉ J := fun e hx => h2 x hx (by rwa [e])
    by_cases hx : x ∈ S
    · have := a1 hx; tauto
    · have hsx : s x ∉ S := fun h => hx ((hS x).mp h)
      have := @h.sub (s x); have := @h.sub x; tauto
  · rintro ⟨B, A⟩ hx
    simp only [mem_sigma, mem_powerset] at hx
    obtain ⟨hB, hA⟩ := hx
    have hd := hdis A B hB hA
    have e1 : wt w (A ∪ (B \ A).image s) = wt w B := by
      rw [wt_union w hd, wt_image w hs hws, wt_sdiff w hA]
    have e2 : (A ∪ (B \ A).image s).card = B.card := by
      rw [← wt_one, ← wt_one, wt_union _ hd, wt_image _ hs (fun _ => rfl), wt_sdiff _ hA]
    simp only [e1, e2]

/-- `p` as a function of the number of labels and their weight -/
def q (m : ℕ) (x : ℚ) (n W : ℕ) : ℚ := if n = 0 then 1 else (-1) ^ n * x * (x + (m * W : ℕ)) ^ (n - 1)

theorem p_eq_q (m : ℕ) (w : ι → ℕ) (x : ℚ) (J : Finset ι) : p m w x J = q m x J.card (wt w J) := by
  unfold p q; simp only [Finset.card_eq_zero]

/-- the two linear factors: `(-1)^r (m b + 1) (m N + 1)^(r-1)`, and `1` at `r = 0` -/
def Φ (m N b r : ℕ) : ℚ := if r = 0 then 1 else (-1) ^ r * (m * b + 1) * (m * N + 1) ^ (r - 1)

/-- odd size: one end of the axis is a vertex and the other a side -/
theorem eval_VM (m : ℕ) (w : ι → ℕ) (s : ι → ι) (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i)
    {S T : Finset ι} (hS : Inv s S) (hT : Trans s S T) :
    Kf m w s 1 (κ1 s) S = sz (fx s S).card * Φ m (wt w S) (wt w (fx s S)) T.card := by
  have hTr := wt_rest w hs hws hS (hT.lab hs)
  have hTc := wt_rest (fun _ => 1) hs (fun _ => rfl) hS (hT.lab hs)
  rw [hT.rest_eq hs] at hTr hTc
  rw [wt_one, wt_one, wt_one] at hTc
  let g : ℕ → ℕ → ℚ := fun n W => if n = T.card then sz (fx s S).card * q m (((m * wt w (fx s S) + 1 : ℕ) : ℚ) / 2) n (wt w T) else 0
  have h1 : ∀ J ∈ lab0 s S, κ1 s (rest s S J) * p m w (hq m w 1 (rest s S J)) J =
      g
        J.card (wt w J) := by
    intro J hJ
    have hJc := wt_rest (fun _ => 1) hs (fun _ => rfl) hS hJ
    rw [wt_one, wt_one, wt_one] at hJc
    have hsub : fx s S ⊆ rest s S J := by rw [← fx_rest hs hJ]; exact Finset.filter_subset _ _
    unfold κ1
    by_cases hall : ∀ i ∈ rest s S J, s i = i
    · have he : rest s S J = fx s S := by
        rw [← fx_rest hs hJ]; exact (Finset.filter_true_of_mem hall).symm
      have hJw := wt_rest w hs hws hS hJ
      rw [he] at hJc hJw
      rw [if_pos hall, he, p_eq_q]
      have e1 : J.card = T.card := by omega
      have e2 : wt w J = wt w T := by omega
      simp only [g, e1, e2, if_true]; rfl
    · rw [if_neg hall, zero_mul]
      have : J.card ≠ T.card := by
        intro hc
        apply hall
        have : rest s S J = fx s S := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        intro i hi; rw [this] at hi; exact (mem_filter.mp hi).2
      simp only [g, if_neg this]
  unfold Kf
  rw [Finset.sum_congr rfl h1, count w hs hws hS hT g, Finset.sum_eq_single T]
  · simp only [g, if_true]
    unfold q Φ
    split_ifs with h0
    · rw [h0]; ring
    · obtain ⟨r, hr⟩ : ∃ r, T.card = r + 1 := ⟨T.card - 1, by omega⟩
      rw [hr, Nat.add_sub_cancel]
      have h3 : ((m * wt w (fx s S) + 1 : ℕ) : ℚ) / 2 + (m * wt w T : ℕ) = (m * wt w S + 1) / 2 := by
        rw [← hTr]; push_cast; ring
      rw [h3, div_pow, pow_succ (2 : ℚ)]; push_cast; field_simp
  · intro B hB hne
    have : B.card ≠ T.card := fun hc => hne (Finset.eq_of_subset_of_card_le (mem_powerset.mp hB) hc.ge)
    simp only [g, if_neg this, mul_zero]
  · intro h; exact absurd (mem_powerset.mpr subset_rfl) h

theorem sum_pow_wt' (w : ι → ℕ) (S : Finset ι) (z : ℚ) :
    ∑ B ∈ S.powerset, z ^ B.card * (wt w B : ℚ) = z * (wt w S : ℚ) * (z + 1) ^ (S.card - 1) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [wt_empty]
  have h1 := sum_pow_wt w S z
  have h2 : ∑ B ∈ S.powerset, z ^ B.card * (wt w B : ℚ) =
      (wt w S : ℚ) * (z + 1) ^ S.card - ∑ J ∈ S.powerset, z ^ J.card * (wt w (S \ J) : ℚ) := by
    rw [← sum_pow_powerset, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [← wt_sdiff w (mem_powerset.mp hB)]; push_cast; ring
  rw [h2, h1]
  obtain ⟨r, hr⟩ : ∃ r, S.card = r + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
  rw [hr, Nat.add_sub_cancel, pow_succ]; ring

/-- the weighted sum over the pairs -/
theorem pair_sum (m : ℕ) (w : ι → ℕ) (T : Finset ι) (ε X : ℚ) (hX : X ≠ 0) (hTX : True) :
    ∑ B ∈ T.powerset, (2 : ℚ) ^ B.card * (ε ^ B.card * q m (X - (m * wt w B : ℕ)) B.card (wt w B)) =
      if T.card = 0 then 1 else (1 - 2 * ε * X + 2 * ε * m * wt w T) * (1 - 2 * ε * X) ^ (T.card - 1) := by
  have h1 : ∀ B ∈ T.powerset, (2 : ℚ) ^ B.card * (ε ^ B.card * q m (X - (m * wt w B : ℕ)) B.card (wt w B)) =
      (-2 * ε * X) ^ B.card - m * X⁻¹ * ((-2 * ε * X) ^ B.card * (wt w B : ℚ)) := by
    intro B _
    unfold q
    split_ifs with h
    · have : B = ∅ := Finset.card_eq_zero.mp h
      subst this; simp [wt_empty]
    · obtain ⟨r, hr⟩ : ∃ r, B.card = r + 1 := ⟨B.card - 1, by omega⟩
      rw [hr, Nat.add_sub_cancel, sub_add_cancel]
      have h3 : (-2 * ε * X) ^ (r + 1) = 2 ^ (r + 1) * ε ^ (r + 1) * (-1) ^ (r + 1) * (X ^ r * X) := by
        rw [← pow_succ, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
      rw [h3]; push_cast; field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pow_powerset, sum_pow_wt']
  split_ifs with h
  · have : T = ∅ := Finset.card_eq_zero.mp h
    subst this; simp [wt_empty]
  · obtain ⟨r, hr⟩ : ∃ r, T.card = r + 1 := ⟨T.card - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel, pow_succ]
    have : (-2 * ε * X + 1) = 1 - 2 * ε * X := by ring
    rw [this]; field_simp; ring

/-- even size, both ends of the axis are vertices -/
theorem eval_VV (m : ℕ) (hmo : Odd m) (w : ι → ℕ) (s : ι → ι) (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i)
    (ho : ∀ i, s i = i → Odd (w i)) {S T : Finset ι} (hS : Inv s S) (hE : Even (wt w S)) (hT : Trans s S T) :
    ∑ J ∈ lab0 s S, (1 - Sk m w s 1 (κ1 s) (rest s S J)) * p m w (hq m w 2 (rest s S J)) J =
      sz (fx s S).card * Φ m (wt w S) (wt w (fx s S)) T.card := by
  have hTr := wt_rest w hs hws hS (hT.lab hs)
  rw [hT.rest_eq hs] at hTr
  have hf : Even (fx s S).card := (wt_parity w s hs hws ho hS).mp hE
  set X : ℚ := (m * wt w S : ℚ) / 2 + 1 with hXd
  let g : ℕ → ℕ → ℚ := fun n W => sz (fx s S).card * (1 ^ n * q m (X - (m * W : ℕ)) n W)
  have h1 : ∀ J ∈ lab0 s S, (1 - Sk m w s 1 (κ1 s) (rest s S J)) * p m w (hq m w 2 (rest s S J)) J =
      g J.card (wt w J) := by
    intro J hJ
    have hJw := wt_rest w hs hws hS hJ
    rw [Sk1 m hmo w s hs hws ho, fx_rest hs hJ, ZZ.even_sum hf, p_eq_q]
    have : hq m w 2 (rest s S J) = X - (m * wt w J : ℕ) := by
      unfold hq; rw [hXd, ← hJw]; push_cast; ring
    rw [this]; simp only [g, one_pow, one_mul]; ring
  rw [Finset.sum_congr rfl h1, count w hs hws hS hT g]
  have h2 : ∀ B ∈ T.powerset, (2 : ℚ) ^ B.card * g B.card (wt w B) =
      sz (fx s S).card * (2 ^ B.card * (1 ^ B.card * q m (X - (m * wt w B : ℕ)) B.card (wt w B))) := by
    intro B _; simp only [g]; ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, pair_sum m w T 1 X (by positivity) trivial]
  congr 1
  unfold Φ
  split_ifs with h0
  · rfl
  · obtain ⟨r, hr⟩ : ∃ r, T.card = r + 1 := ⟨T.card - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    have e1 : 1 - 2 * 1 * X = -(m * wt w S + 1 : ℚ) := by rw [hXd]; ring
    have e2 : (wt w S : ℚ) = wt w (fx s S) + 2 * wt w T := by rw [← hTr]; push_cast; ring
    rw [e1, neg_pow (m * wt w S + 1 : ℚ) r, pow_succ (-1 : ℚ) r]
    have e3 : -(m * wt w S + 1 : ℚ) + 2 * 1 * m * wt w T = -(m * wt w (fx s S) + 1) := by rw [e2]; ring
    rw [e3]; ring

/-- **The clique sum of the axis structure, odd size.** -/
theorem Tot_odd [Countable ι] (m : ℕ) (hmo : Odd m) (w : ι → ℕ) (s : ι → ι) (hw : ∀ i, 0 < w i)
    (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i) (ho : ∀ i, s i = i → Odd (w i)) {S : Finset ι}
    (hS : Inv s S) (hO : Odd (wt w S)) {l : ℕ} (hl : 2 * l = m * wt w S + 1) :
    Tot m w s 1 l S = sz (fx s S).card * Φ m (wt w S) (wt w (fx s S)) ((S.card - (fx s S).card) / 2) := by
  obtain ⟨T, hT⟩ := exists_trans s hs hS
  have hTc := wt_rest (fun _ => 1) hs (fun _ => rfl) hS (hT.lab hs)
  rw [hT.rest_eq hs, wt_one, wt_one, wt_one] at hTc
  have hTc' : (S.card - (fx s S).card) / 2 = T.card := by omega
  have hne : S ≠ ∅ := by rintro rfl; simp [wt_empty] at hO
  have hE : Even (m * wt w S + 1) := (hmo.mul hO).add_one
  have hl' : l = hf m w 1 S := by unfold hf; omega
  rw [hTc', hl', Tot_closed m w s hmo.pos hw hs hws 1 le_rfl (κ1 s) (by omega) S _ _ S subset_rfl rfl hS hne hE,
    eval_VM m w s hs hws hS hT]
  intro F _ hF _ hFE
  have h1 : ¬ Even (fx s F).card := by
    rw [← wt_parity w s hs hws ho hF]
    rw [Nat.even_add_one, Nat.even_mul] at hFE
    tauto
  rw [Sk1 m hmo w s hs hws ho, ZZ.odd_sum h1]; simp

/-- **The clique sum of the axis structure, even size, axis through two vertices.** -/
theorem Tot_even [Countable ι] (m : ℕ) (hmo : Odd m) (w : ι → ℕ) (s : ι → ι) (hw : ∀ i, 0 < w i)
    (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i) (ho : ∀ i, s i = i → Odd (w i)) {S : Finset ι}
    (hS : Inv s S) (hO : Even (wt w S)) {l : ℕ} (hl : 2 * l = m * wt w S + 2) :
    Tot m w s 1 l S = sz (fx s S).card * Φ m (wt w S) (wt w (fx s S)) ((S.card - (fx s S).card) / 2) := by
  obtain ⟨T, hT⟩ := exists_trans s hs hS
  have hTc := wt_rest (fun _ => 1) hs (fun _ => rfl) hS (hT.lab hs)
  rw [hT.rest_eq hs, wt_one, wt_one, wt_one] at hTc
  have hTc' : (S.card - (fx s S).card) / 2 = T.card := by omega
  rw [hTc', Tot_VV m w s hmo.pos hw hs hws (κ1 s) S _ hS (hO.mul_left m) hl, eval_VV m hmo w s hs hws ho hS hO hT]
  intro F _ hF _ hFE
  have h1 : ¬ Even (fx s F).card := by
    rw [← wt_parity w s hs hws ho hF]
    rw [Nat.even_add_one, Nat.even_mul] at hFE
    tauto
  rw [Sk1 m hmo w s hs hws ho, ZZ.odd_sum h1]

end P4TR

namespace P4TR
open Finset
open scoped Classical

variable {α : Type*} [Fintype α]

/-- the orbits of `σ²` -/
def Orb (σ : Equiv.Perm α) := Quotient (Equiv.Perm.SameCycle.setoid (σ * σ))

instance (σ : Equiv.Perm α) : Finite (Orb σ) :=
  inferInstanceAs (Finite (Quotient (Equiv.Perm.SameCycle.setoid (σ * σ))))

noncomputable instance (σ : Equiv.Perm α) : Fintype (Orb σ) := Fintype.ofFinite _

theorem ap_inv (τ : Equiv.Perm α) (x : α) : τ (τ⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

def cla (σ : Equiv.Perm α) (x : α) : Orb σ := Quotient.mk _ x

theorem cla_eq {σ : Equiv.Perm α} {x y : α} : cla σ x = cla σ y ↔ (σ * σ).SameCycle x y :=
  Quotient.eq (r := Equiv.Perm.SameCycle.setoid (σ * σ))

theorem sq_same {σ : Equiv.Perm α} {x y : α} (h : (σ * σ).SameCycle x y) : (σ * σ).SameCycle (σ x) (σ y) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  have hc : Commute ((σ * σ) ^ i) σ := ((Commute.refl σ).mul_left (Commute.refl σ)).zpow_left i
  have := congrArg (fun f : Equiv.Perm α => f x) hc.eq
  simp only [Equiv.Perm.mul_apply] at this
  rw [this, hi]

/-- the mirror map on the orbits of `σ²` -/
def mir (σ : Equiv.Perm α) : Orb σ → Orb σ := Quotient.map σ (fun _ _ h => sq_same h)

theorem mir_cla (σ : Equiv.Perm α) (x : α) : mir σ (cla σ x) = cla σ (σ x) := rfl

theorem mir_mir (σ : Equiv.Perm α) (c : Orb σ) : mir σ (mir σ c) = c := by
  induction c using Quotient.inductionOn with
  | _ x =>
    change cla σ (σ (σ x)) = cla σ x
    rw [cla_eq]
    exact Equiv.Perm.SameCycle.symm ⟨1, by simp⟩

/-- the union of a set of orbits -/
noncomputable def pre (σ : Equiv.Perm α) (J : Finset (Orb σ)) : Finset α := univ.filter (fun x => cla σ x ∈ J)

theorem mem_pre {σ : Equiv.Perm α} {J : Finset (Orb σ)} {x : α} : x ∈ pre σ J ↔ cla σ x ∈ J := by simp [pre]

theorem cla_surj (σ : Equiv.Perm α) (c : Orb σ) : ∃ x, cla σ x = c := Quotient.exists_rep c

theorem pre_subset {σ : Equiv.Perm α} {J K : Finset (Orb σ)} : pre σ J ⊆ pre σ K ↔ J ⊆ K := by
  constructor
  · intro h c hc
    obtain ⟨x, rfl⟩ := cla_surj σ c
    exact mem_pre.mp (h (mem_pre.mpr hc))
  · intro h x hx; exact mem_pre.mpr (h (mem_pre.mp hx))

theorem pre_inj {σ : Equiv.Perm α} {J K : Finset (Orb σ)} : pre σ J = pre σ K ↔ J = K := by
  constructor
  · intro h; exact Finset.Subset.antisymm (pre_subset.mp h.subset) (pre_subset.mp h.symm.subset)
  · rintro rfl; rfl

theorem pre_ssubset {σ : Equiv.Perm α} {J K : Finset (Orb σ)} : pre σ J ⊂ pre σ K ↔ J ⊂ K := by
  rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne, pre_subset, ne_eq, ne_eq, pre_inj]

theorem pre_disjoint {σ : Equiv.Perm α} {J K : Finset (Orb σ)} : Disjoint (pre σ J) (pre σ K) ↔ Disjoint J K := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h c hc hc'
    obtain ⟨x, rfl⟩ := cla_surj σ c
    exact h (mem_pre.mpr hc) (mem_pre.mpr hc')
  · intro h x hx hx'; exact h (mem_pre.mp hx) (mem_pre.mp hx')

theorem pre_empty (σ : Equiv.Perm α) : pre σ ∅ = ∅ := by simp [pre]

theorem pre_univ (σ : Equiv.Perm α) : pre σ univ = univ := by simp [pre]

theorem pre_eq_empty {σ : Equiv.Perm α} {J : Finset (Orb σ)} : pre σ J = ∅ ↔ J = ∅ := by
  rw [← pre_empty σ, pre_inj]

/-- the size of an orbit of `σ²` -/
noncomputable def osz (σ : Equiv.Perm α) (c : Orb σ) : ℕ := (univ.filter (fun x => cla σ x = c)).card

theorem card_pre (σ : Equiv.Perm α) (J : Finset (Orb σ)) : (pre σ J).card = wt (osz σ) J := by
  unfold wt osz pre
  rw [Finset.card_eq_sum_card_fiberwise (f := cla σ) (t := J) (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨hc, rfl⟩

theorem osz_pos (σ : Equiv.Perm α) (c : Orb σ) : 0 < osz σ c := by
  obtain ⟨x, rfl⟩ := cla_surj σ c
  exact Finset.card_pos.mpr ⟨x, by simp⟩

theorem pre_image (σ : Equiv.Perm α) (J : Finset (Orb σ)) : (pre σ J).image σ = pre σ (J.image (mir σ)) := by
  ext x
  rw [mem_pre, mem_im (mir_mir σ), mir_cla, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := mir_mir σ (cla σ y)
    rw [mir_cla, mir_cla] at h
    rw [h]; exact mem_pre.mp hy
  · intro h
    refine ⟨σ⁻¹ x, mem_pre.mpr ?_, ap_inv σ x⟩
    have h2 := mir_mir σ (cla σ (σ⁻¹ x))
    rw [mir_cla, mir_cla, ap_inv] at h2
    rwa [← h2]

theorem osz_mir (σ : Equiv.Perm α) (c : Orb σ) : osz σ (mir σ c) = osz σ c := by
  have h1 := card_pre σ {c}
  have h2 := card_pre σ {mir σ c}
  have h3 := pre_image σ {c}
  rw [Finset.image_singleton] at h3
  rw [← h3, Finset.card_image_of_injective _ σ.injective, h1] at h2
  simpa [wt] using h2.symm

/-- `σ²`-invariant sets are unions of orbits -/
theorem exists_pre {σ : Equiv.Perm α} {A : Finset α} (h : (A.image σ).image σ = A) : ∃ J, pre σ J = A := by
  refine ⟨A.image (cla σ), ?_⟩
  have h1 : ∀ x, x ∈ A ↔ (σ * σ) x ∈ A := by
    intro x
    constructor
    · intro hx; rw [← h]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    · intro hx; rw [← h] at hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      have : z = x := (σ * σ).injective hxy
      rwa [← this]
  have h2 : ∀ (i : ℤ) x, x ∈ A ↔ ((σ * σ) ^ i) x ∈ A := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ n ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih, ← h1]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ← ih, h1 ((σ * σ)⁻¹ x), ap_inv]
  ext x; rw [mem_pre, mem_image]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨i, rfl⟩ := cla_eq.mp hxy
    exact (h2 i y).mp hy
  · intro hx; exact ⟨x, hx, rfl⟩

/-- the cycle of `σ` through `x` (fixed points are cycles of length 1) -/
noncomputable def cyO (σ : Equiv.Perm α) (x : α) : Finset α := univ.filter (fun y => σ.SameCycle x y)

/-- the set of the cycles of `σ`, fixed points included -/
noncomputable def cycs (σ : Equiv.Perm α) : Finset (Finset α) := univ.image (cyO σ)

theorem mem_cyO {σ : Equiv.Perm α} {x y : α} : y ∈ cyO σ x ↔ σ.SameCycle x y := by simp [cyO]

theorem cyO_eq (σ : Equiv.Perm α) (x : α) : cyO σ x = pre σ {cla σ x, mir σ (cla σ x)} := by
  ext y
  rw [mem_cyO, mem_pre, mem_insert, mem_singleton, mir_cla, cla_eq, cla_eq]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; refine Equiv.Perm.SameCycle.symm ⟨k, ?_⟩
      rw [zpow_add, (Commute.refl σ).mul_zpow]
    · right; refine Equiv.Perm.SameCycle.symm ⟨k, ?_⟩
      rw [(Commute.refl σ).mul_zpow, ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_add_one]; congr 2; ring
  · rintro (h | h)
    · obtain ⟨k, rfl⟩ := h.symm
      exact ⟨k + k, by rw [(Commute.refl σ).mul_zpow, zpow_add]⟩
    · obtain ⟨k, rfl⟩ := h.symm
      refine ⟨k + k + 1, ?_⟩
      rw [(Commute.refl σ).mul_zpow, ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_add_one]

/-- an orbit of `σ²` that is fixed by the mirror map has odd size -/
theorem osz_odd (σ : Equiv.Perm α) (c : Orb σ) (h : mir σ c = c) : Odd (osz σ c) := by
  obtain ⟨x, rfl⟩ := cla_surj σ c
  rw [mir_cla, cla_eq] at h
  obtain ⟨k, hk⟩ := h
  have h1 : (σ ^ (k + k + 1)) x = x := by
    have := hk
    rw [(Commute.refl σ).mul_zpow, ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_add_one] at this
    exact this
  have h2 : ((σ * σ) ^ (k + k + 1)) x = x := by
    rw [(Commute.refl σ).mul_zpow, Equiv.Perm.mul_apply, h1, h1]
  have h3 : osz σ (cla σ x) = Function.minimalPeriod ((σ * σ) • ·) x := by
    rw [MulAction.minimalPeriod_eq_card]
    unfold osz
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun y => ?_)
    simp only [mem_filter, mem_univ, true_and, cla_eq]
    constructor
    · rintro hy
      obtain ⟨i, rfl⟩ := hy.symm
      exact ⟨⟨(σ * σ) ^ i, i, rfl⟩, rfl⟩
    · rintro ⟨⟨_, i, rfl⟩, hy⟩
      exact Equiv.Perm.SameCycle.symm ⟨i, hy⟩
  rw [h3]
  have h4 : (Function.minimalPeriod ((σ * σ) • ·) x : ℤ) ∣ k + k + 1 := by
    rw [← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd]; exact h2
  have h5 : Odd (k + k + 1) := ⟨k, by ring⟩
  obtain ⟨d, hd⟩ := h4
  rw [hd] at h5
  exact_mod_cast (Int.odd_mul.mp h5).1

theorem inv_univ (σ : Equiv.Perm α) : Inv (mir σ) (univ : Finset (Orb σ)) := by intro x; simp

theorem card_cyO_fixed (σ : Equiv.Perm α) (x : α) (h : mir σ (cla σ x) = cla σ x) :
    (cyO σ x).card = osz σ (cla σ x) := by
  rw [cyO_eq, h, Finset.pair_eq_singleton, card_pre]; simp [wt]

theorem card_cyO_moved (σ : Equiv.Perm α) (x : α) (h : mir σ (cla σ x) ≠ cla σ x) :
    (cyO σ x).card = 2 * osz σ (cla σ x) := by
  rw [cyO_eq, card_pre, wt, Finset.sum_pair (Ne.symm h), osz_mir]; ring

theorem odd_iff (σ : Equiv.Perm α) (x : α) : Odd (cyO σ x).card ↔ mir σ (cla σ x) = cla σ x := by
  constructor
  · intro h; by_contra hne
    rw [card_cyO_moved σ x hne] at h; exact absurd h (by simp)
  · intro h; rw [card_cyO_fixed σ x h]; exact osz_odd σ _ h

/-- sums over the odd cycles -/
theorem sum_odd (σ : Equiv.Perm α) (g : ℕ → ℕ) :
    ∑ c ∈ fx (mir σ) (univ : Finset (Orb σ)), g (osz σ c) = ∑ C ∈ (cycs σ).filter (fun C => Odd C.card), g C.card := by
  refine Finset.sum_bij (fun c _ => pre σ {c}) ?_ ?_ ?_ ?_
  · intro c hc
    have hc' := (mem_filter.mp hc).2
    obtain ⟨x, rfl⟩ := cla_surj σ c
    have : pre σ {cla σ x} = cyO σ x := by rw [cyO_eq, hc', Finset.pair_eq_singleton]
    rw [this]
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x), (odd_iff σ x).mpr hc'⟩
  · intro a _ b _ h; simpa using pre_inj.mp h
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    obtain ⟨x, _, rfl⟩ := mem_image.mp h1
    have h3 := (odd_iff σ x).mp h2
    exact ⟨cla σ x, mem_filter.mpr ⟨mem_univ _, h3⟩, by rw [cyO_eq, h3, Finset.pair_eq_singleton]⟩
  · intro c _; rw [card_pre]; simp [wt]

theorem card_even (σ : Equiv.Perm α) :
    ((univ : Finset (Orb σ)).card - (fx (mir σ) (univ : Finset (Orb σ))).card) / 2 =
      ((cycs σ).filter (fun C => Even C.card)).card := by
  have h1 : (fx (mir σ) (univ : Finset (Orb σ))).card + ((univ : Finset (Orb σ)).filter (fun c => ¬ mir σ c = c)).card =
      (univ : Finset (Orb σ)).card := Finset.card_filter_add_card_filter_not _
  have h2 : ((univ : Finset (Orb σ)).filter (fun c => ¬ mir σ c = c)).card =
      2 * ((cycs σ).filter (fun C => Even C.card)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c => pre σ {c, mir σ c})
      (t := (cycs σ).filter (fun C => Even C.card)), mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    · refine Finset.sum_congr rfl fun C hC => ?_
      obtain ⟨h3, h4⟩ := mem_filter.mp hC
      obtain ⟨x, _, rfl⟩ := mem_image.mp h3
      have h5 : mir σ (cla σ x) ≠ cla σ x := fun h => by
        have := (odd_iff σ x).mpr h; exact (Nat.not_even_iff_odd.mpr this) h4
      have : (univ.filter (fun c => ¬ mir σ c = c)).filter (fun c => pre σ {c, mir σ c} = cyO σ x) =
          {cla σ x, mir σ (cla σ x)} := by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, cyO_eq, pre_inj]
        constructor
        · rintro ⟨_, h7⟩
          have : c ∈ ({c, mir σ c} : Finset (Orb σ)) := mem_insert_self _ _
          rw [h7] at this; simpa using this
        · rintro (rfl | rfl)
          · exact ⟨h5, rfl⟩
          · rw [mir_mir]; exact ⟨Ne.symm h5, Finset.pair_comm _ _⟩
      rw [this, Finset.card_pair (Ne.symm h5)]
    · intro c hc
      have hc' := (mem_filter.mp (Finset.mem_coe.mp hc)).2
      obtain ⟨x, rfl⟩ := cla_surj σ c
      refine Finset.mem_coe.mpr (mem_filter.mpr ⟨?_, ?_⟩)
      · simp only [← cyO_eq]; exact mem_image_of_mem _ (mem_univ x)
      · simp only [← cyO_eq]; rw [card_cyO_moved σ x hc']; exact even_two_mul _
  omega

end P4TR

namespace P4TR
open Finset
open scoped Classical

section orb
variable {V : Type*} [DecidableEq V]

/-- minimal nonempty invariant faces -/
noncomputable def atomsG (Y : Finset (Finset V)) (T : V → V) : Finset (Finset V) :=
  Y.filter fun s => s.Nonempty ∧ s.image T = s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → t.image T = t → t = s

theorem mem_atomsG {Y : Finset (Finset V)} {T : V → V} {s : Finset V} :
    s ∈ atomsG Y T ↔ s ∈ Y ∧ s.Nonempty ∧ s.image T = s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → t.image T = t → t = s := by
  unfold atomsG; exact mem_filter

/-- `∑ (-1)^|A|` over the faces `A` of the orbit complex (sets of atoms whose union is a face) -/
noncomputable def orbSum (Y : Finset (Finset V)) (T : V → V) : ℚ :=
  ∑ A ∈ (atomsG Y T).powerset, if A.biUnion id ∈ Y then (-1 : ℚ) ^ A.card else 0

/-- for a flag complex the orbit sum is a clique sum -/
theorem orbSum_flag {C : V → V → Prop} {Y : Finset (Finset V)} {X : Finset V}
    (hY : ∀ f, f ∈ Y ↔ f ⊆ X ∧ Clq C f) (T : V → V) :
    orbSum Y T = cl (fun s t => s ∪ t ∈ Y) (atomsG Y T) := by
  unfold orbSum cl
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' := mem_powerset.mp hA
  have hAY : ∀ s ∈ A, s ∈ Y := fun s hs => (mem_atomsG.mp (hA' hs)).1
  have : A.biUnion id ∈ Y ↔ Clq (fun s t => s ∪ t ∈ Y) A := by
    rw [hY]
    constructor
    · rintro ⟨h1, h2⟩ s hs t ht _
      have hs' : s ⊆ A.biUnion id := Finset.subset_biUnion_of_mem id hs
      have ht' : t ⊆ A.biUnion id := Finset.subset_biUnion_of_mem id ht
      have hu := Finset.union_subset hs' ht'
      exact (hY _).mpr ⟨hu.trans h1, fun x hx y hy => h2 x (hu hx) y (hu hy)⟩
    · intro h
      constructor
      · intro x hx
        obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hx
        exact ((hY s).mp (hAY s hs)).1 hxs
      · intro x hx y hy hxy
        obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hx
        obtain ⟨t, ht, hyt⟩ := mem_biUnion.mp hy
        by_cases hst : s = t
        · subst hst; exact ((hY s).mp (hAY s hs)).2 x hxs y hyt hxy
        · exact ((hY _).mp (h s hs t ht hst)).2 x (mem_union_left _ hxs) y (mem_union_right _ hyt) hxy
  by_cases hc : A.biUnion id ∈ Y
  · rw [if_pos hc, if_pos (this.mp hc)]
  · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]
end orb

variable {α : Type*} [Fintype α]

/-- a labelled diagonal: ends `i < j`, and the labels on its side `[i, j]` -/
abbrev LV (α : Type*) := ℕ × ℕ × Finset α

/-- the labelled `m`-allowable diagonals of the polygon with vertices `0, ..., 2h` -/
noncomputable def LD (α : Type*) [Fintype α] (m h : ℕ) : Finset (LV α) :=
  ((range (2 * h + 1)) ×ˢ (range (2 * h + 1)) ×ˢ (univ : Finset (Finset α))).filter
    (fun x => x.2.1 = x.1 + m * x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ univ)

theorem mem_LD {m h : ℕ} {x : LV α} :
    x ∈ LD α m h ↔ x.2.1 ≤ 2 * h ∧ x.2.1 = x.1 + m * x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ univ := by
  simp only [LD, mem_filter, mem_product, mem_range, mem_univ, and_true]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h2, h3⟩

/-- two labelled diagonals are compatible: they do not cross, and the labels are disjoint or strictly nested as the sides are -/
def CL (x y : LV α) : Prop :=
  (x.2.1 ≤ y.1 ∧ Disjoint x.2.2 y.2.2) ∨ (y.2.1 ≤ x.1 ∧ Disjoint x.2.2 y.2.2) ∨
  (x.1 ≤ y.1 ∧ y.2.1 ≤ x.2.1 ∧ y.2.2 ⊂ x.2.2) ∨ (y.1 ≤ x.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ⊂ y.2.2)

omit [Fintype α] in
theorem CL_symm (x y : LV α) (h : CL x y) : CL y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
  · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- the complex of the labelled dissections -/
noncomputable def YD (α : Type*) [Fintype α] (m h : ℕ) : Finset (Finset (LV α)) :=
  (LD α m h).powerset.filter (Clq CL)

theorem mem_YD {m h : ℕ} {f : Finset (LV α)} : f ∈ YD α m h ↔ f ⊆ LD α m h ∧ Clq CL f := by simp [YD]

/-- relabel by `σ` and reflect in the axis: `v ↦ 2h - v` -/
noncomputable def gD (σ : Equiv.Perm α) (h : ℕ) (x : LV α) : LV α := (2 * h - x.2.1, 2 * h - x.1, x.2.2.image σ)

/-- the vertex of a side arc -/
noncomputable def vx (σ : Equiv.Perm α) (h : ℕ) (x : SA (Orb σ)) : LV α := (h - x.2.1, h - x.1, pre σ x.2.2)

noncomputable def vy (σ : Equiv.Perm α) (h : ℕ) (x : SA (Orb σ)) : LV α :=
  (h + x.1, h + x.2.1, pre σ (x.2.2.image (mir σ)))

noncomputable def vq (σ : Equiv.Perm α) (h : ℕ) (q : ℕ × Finset (Orb σ)) : LV α := (h - q.1, h + q.1, pre σ q.2)

/-- the atom of `(σ, reflection)` that belongs to an atom of the half polygon -/
noncomputable def eA (σ : Equiv.Perm α) (h : ℕ) : AT (Orb σ) → Finset (LV α)
  | .inl x => {vx σ h x, vy σ h x}
  | .inr q => {vq σ h q}

theorem im_im (σ : Equiv.Perm α) (J : Finset (Orb σ)) : (J.image (mir σ)).image (mir σ) = J := by
  ext x; rw [mem_im (mir_mir σ), mem_im (mir_mir σ), mir_mir]

section main
variable {m h : ℕ} {σ : Equiv.Perm α}

theorem side_facts (hm : 0 < m) {x : SA (Orb σ)} (hx : x ∈ V m (osz σ) (mir σ) 0 h univ) :
    vx σ h x ∈ LD α m h ∧ vy σ h x ∈ LD α m h ∧ gD σ h (vx σ h x) = vy σ h x ∧ gD σ h (vy σ h x) = vx σ h x ∧
      CL (vx σ h x) (vy σ h x) := by
  obtain ⟨a, b, J⟩ := x
  obtain ⟨_, h2, _, h4, h5, h6⟩ := mem_V.mp hx
  simp only at h2 h4 h5 h6
  have hJu : J ≠ univ := by
    rintro rfl
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h5
    exact Finset.disjoint_left.mp h4 hc ((mem_im (mir_mir σ)).mpr (mem_univ _))
  have hJ' : J.image (mir σ) ≠ ∅ := by simpa using h5
  have hJu' : J.image (mir σ) ≠ univ := by
    intro he; apply hJu; rw [← im_im σ J, he]; ext c; simp [mem_im (mir_mir σ)]
  have hw := wt_image (osz σ) (mir_mir σ) (osz_mir σ) J
  have hu : ∀ {K : Finset (Orb σ)}, K ≠ univ → pre σ K ≠ univ := by
    intro K hK he; rw [← pre_univ σ] at he; exact hK (pre_inj.mp he)
  refine ⟨mem_LD.mpr ⟨?_, ?_, fun he => h5 (pre_eq_empty.mp he), hu hJu⟩,
    mem_LD.mpr ⟨?_, ?_, fun he => hJ' (pre_eq_empty.mp he), hu hJu'⟩, ?_, ?_, ?_⟩
  · simp only [vx]; omega
  · simp only [vx, card_pre]; omega
  · simp only [vy]; omega
  · simp only [vy, card_pre, hw]; omega
  · simp only [gD, vx, vy, pre_image, Prod.mk.injEq, and_true]; omega
  · simp only [gD, vx, vy, pre_image, im_im, Prod.mk.injEq, and_true]; omega
  · exact Or.inl ⟨by simp only [vx, vy]; omega, pre_disjoint.mpr h4⟩

theorem perp_facts (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 1) {P : Finset (Orb σ)}
    (hP : P ∈ perps m (osz σ) (mir σ) 1 univ) :
    vq σ h (hf m (osz σ) 1 P, P) ∈ LD α m h ∧ gD σ h (vq σ h (hf m (osz σ) 1 P, P)) = vq σ h (hf m (osz σ) 1 P, P) ∧
      2 * hf m (osz σ) 1 P = m * wt (osz σ) P + 1 ∧ hf m (osz σ) 1 P ≤ h := by
  obtain ⟨_, h2, h3, h4, h5⟩ := mem_perps.mp hP
  have h6 : 2 * hf m (osz σ) 1 P = m * wt (osz σ) P + 1 := by unfold hf; exact Nat.two_mul_div_two_of_even h5
  have h7 : hf m (osz σ) 1 P ≤ h := by
    have := Finset.card_le_univ (pre σ P)
    rw [card_pre] at this
    have := Nat.mul_le_mul_left m this
    omega
  have h8 : P.image (mir σ) = P := by ext c; rw [mem_im (mir_mir σ), h2 c]
  refine ⟨mem_LD.mpr ⟨?_, ?_, fun he => h3 (pre_eq_empty.mp he), fun he => h4 ?_⟩, ?_, h6, h7⟩
  · simp only [vq]; omega
  · simp only [vq, card_pre]; omega
  · simp only [vq] at he; rw [← pre_univ σ] at he; exact pre_inj.mp he
  · simp only [gD, vq, pre_image, h8, Prod.mk.injEq, and_true]; omega

theorem gD_inj_card (x : LV α) : (gD σ h x).2.2.card = x.2.2.card := Finset.card_image_of_injective _ σ.injective

theorem eA_atoms (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 1) :
    (At m (osz σ) (mir σ) 1 h univ).image (eA σ h) = atomsG (YD α m h) (gD σ h) := by
  ext t
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁
      obtain ⟨h1, h2, h3, h4, h5⟩ := side_facts hm hx
      refine mem_atomsG.mpr ⟨mem_YD.mpr ⟨?_, ?_⟩, ⟨vx σ h x, by simp [eA]⟩, ?_, ?_⟩
      · intro y hy; simp only [eA, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · intro y hy z hz hyz; simp only [eA, mem_insert, mem_singleton] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        · exact absurd rfl hyz
        · exact h5
        · exact CL_symm _ _ h5
        · exact absurd rfl hyz
      · simp only [eA, Finset.image_insert, Finset.image_singleton, h3, h4]; exact Finset.pair_comm _ _
      · intro t _ ht ⟨y, hy⟩ hinv
        have key : ∀ y ∈ t, gD σ h y ∈ t := fun y hy => by rw [← hinv]; exact mem_image_of_mem _ hy
        have hy' := ht hy
        simp only [eA, mem_insert, mem_singleton] at hy'
        have hk := key y hy
        refine Finset.Subset.antisymm ht ?_
        intro z hz; simp only [eA, mem_insert, mem_singleton] at hz
        rcases hy' with rfl | rfl <;> rcases hz with rfl | rfl
        · exact hy
        · rwa [h3] at hk
        · rwa [h4] at hk
        · exact hy
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx
      obtain ⟨h1, h2, _, _⟩ := perp_facts hm hh hP
      refine mem_atomsG.mpr ⟨mem_YD.mpr ⟨?_, ?_⟩, ⟨_, by simp only [eA]; exact mem_singleton_self _⟩, ?_, ?_⟩
      · simpa [eA] using h1
      · intro y hy z hz hyz; simp only [eA, mem_singleton] at hy hz
        exact absurd (hy.trans hz.symm) hyz
      · simp only [eA, Finset.image_singleton, h2]
      · intro t _ ht hne _
        simp only [eA] at ht ⊢
        exact (Finset.subset_singleton_iff.mp ht).resolve_left hne.ne_empty
  · intro ht
    obtain ⟨hY, ⟨x, hx⟩, hinv, hmin⟩ := mem_atomsG.mp ht
    obtain ⟨hL, hC⟩ := mem_YD.mp hY
    have key : ∀ y ∈ t, gD σ h y ∈ t := fun y hy => by rw [← hinv]; exact mem_image_of_mem _ hy
    have hgx := key x hx
    have hggx := key _ hgx
    obtain ⟨a1, a2, a3, a4⟩ := mem_LD.mp (hL hx)
    have hcard : ∀ {A B : Finset α}, A ⊂ B → A.card < B.card := Finset.card_lt_card
    obtain ⟨i, j, A⟩ := x
    simp only at a1 a2 a3 a4
    have hA2 : (A.image σ).image σ = A := by
      by_contra hne
      have hc := hC _ hggx _ hx (by
        intro he; apply hne
        exact congrArg (fun z : LV α => z.2.2) he)
      have e1 : ((A.image σ).image σ).card = A.card := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_image_of_injective _ σ.injective]
      rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
      · simp only [gD] at c1; omega
      · simp only [gD] at c1; omega
      · have := hcard c3; simp only [gD] at this; omega
      · have := hcard c3; simp only [gD] at this; omega
    obtain ⟨J, rfl⟩ := exists_pre hA2
    have hgg : gD σ h (gD σ h (i, j, pre σ J)) = (i, j, pre σ J) := by
      simp only [gD, hA2, Prod.mk.injEq, and_true]; omega
    have hpair : t = {(i, j, pre σ J), gD σ h (i, j, pre σ J)} := by
      symm
      have hsub : ({(i, j, pre σ J), gD σ h (i, j, pre σ J)} : Finset (LV α)) ⊆ t := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · rw [mem_singleton.mp hz]; exact hgx
      refine hmin _ (mem_YD.mpr ⟨hsub.trans hL, fun y hy z hz => hC y (hsub hy) z (hsub hz)⟩) hsub ⟨_, mem_insert_self _ _⟩ ?_
      rw [Finset.image_insert, Finset.image_singleton, hgg]; exact Finset.pair_comm _ _
    have hJ0 : J ≠ ∅ := fun he => a3 (by rw [he, pre_empty])
    have hJu : J ≠ univ := fun he => a4 (by rw [he, pre_univ])
    have hc := card_pre σ J
    rw [hc] at a2
    by_cases hfix : gD σ h (i, j, pre σ J) = (i, j, pre σ J)
    · simp only [gD, Prod.mk.injEq, pre_image, pre_inj] at hfix
      obtain ⟨b1, b2, b3⟩ := hfix
      have hInv : Inv (mir σ) J := by
        intro c; rw [← mem_im (mir_mir σ), b3]
      have hE : Even (m * wt (osz σ) J + 1) := ⟨h - i, by omega⟩
      have hhf : hf m (osz σ) 1 J = h - i := by unfold hf; omega
      refine ⟨Sum.inr (hf m (osz σ) 1 J, J), mem_union_right _ (mem_image_of_mem _
        (mem_perps.mpr ⟨Finset.subset_univ _, hInv, hJ0, hJu, hE⟩)), ?_⟩
      rw [hpair]
      have e1 : gD σ h (i, j, pre σ J) = (i, j, pre σ J) := by
        simp only [gD, Prod.mk.injEq, pre_image, pre_inj]; exact ⟨b1, b2, b3⟩
      rw [e1, Finset.pair_eq_singleton]
      simp only [eA, vq, hhf, Finset.singleton_inj, Prod.mk.injEq, and_true]; omega
    · have hcl := hC _ hx _ hgx (Ne.symm hfix)
      have e2 := wt_image (osz σ) (mir_mir σ) (osz_mir σ) J
      have hnn : ∀ {A B : Finset (Orb σ)}, wt (osz σ) A = wt (osz σ) B → ¬ A ⊂ B := by
        intro A B he hlt; have := wt_lt (osz σ) (osz_pos σ) hlt; omega
      simp only [CL, gD, pre_image, pre_disjoint, pre_ssubset] at hcl
      have hcl' : (j ≤ h ∨ h ≤ i) ∧ Disjoint J (J.image (mir σ)) := by
        rcases hcl with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
        · exact ⟨Or.inl (by omega), c2⟩
        · exact ⟨Or.inr (by omega), c2⟩
        · exact absurd c3 (hnn e2)
        · exact absurd c3 (hnn e2.symm)
      obtain ⟨hs, hdis⟩ := hcl'
      rcases hs with hs | hs
      · refine ⟨Sum.inl (h - j, h - i, J), mem_union_left _ (mem_image_of_mem _
          (mem_V.mpr ⟨Nat.zero_le _, by simp only; omega, Finset.subset_univ _, hdis, hJ0, by simp only; omega⟩)), ?_⟩
        rw [hpair]
        simp only [eA, vx, vy, gD, pre_image]
        congr 1
        · simp only [Prod.mk.injEq, and_true]; omega
        · simp only [Finset.singleton_inj, Prod.mk.injEq, and_true]; omega
      · refine ⟨Sum.inl (i - h, j - h, J.image (mir σ)), mem_union_left _ (mem_image_of_mem _
          (mem_V.mpr ⟨Nat.zero_le _, by simp only; omega, Finset.subset_univ _, ?_, ?_, ?_⟩)), ?_⟩
        · simp only; rw [im_im]; exact hdis.symm
        · simpa using hJ0
        · simp only; rw [e2]; omega
        · rw [hpair, Finset.pair_comm]
          simp only [eA, vx, vy, gD, pre_image, im_im]
          congr 1
          · simp only [Prod.mk.injEq, and_true]; omega
          · simp only [Finset.singleton_inj, Prod.mk.injEq, and_true]; omega

theorem clq_union {C : LV α → LV α → Prop} (hC : ∀ x y, C x y → C y x) {s t : Finset (LV α)} (hs : Clq C s) (ht : Clq C t)
    (hd : ∀ x ∈ s, ∀ y ∈ t, x ≠ y) : Clq C (s ∪ t) ↔ ∀ x ∈ s, ∀ y ∈ t, C x y := by
  constructor
  · intro h x hx y hy; exact h x (mem_union_left _ hx) y (mem_union_right _ hy) (hd x hx y hy)
  · intro h x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hs x hx y hy hxy
    · exact h x hx y hy
    · exact hC _ _ (h y hy x hx)
    · exact ht x hx y hy hxy

/-- compatibility of a side pair and a perpendicular diagonal -/
theorem side_perp
    (hS : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, x.2.1 ≤ h ∧ x.1 < x.2.1 ∧ Disjoint x.2.2 (x.2.2.image (mir σ)) ∧ x.2.2 ≠ ∅ ∧
      x.2.1 = x.1 + m * wt (osz σ) x.2.2 + 1)
    (hQ : ∀ P ∈ perps m (osz σ) (mir σ) 1 univ, 2 * hf m (osz σ) 1 P = m * wt (osz σ) P + 1 ∧ hf m (osz σ) 1 P ≤ h ∧
      Inv (mir σ) P)
    (hq1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ P ∈ perps m (osz σ) (mir σ) 1 univ,
      vx σ h x ≠ vq σ h (hf m (osz σ) 1 P, P) ∧ vy σ h x ≠ vq σ h (hf m (osz σ) 1 P, P))
    {x : SA (Orb σ)} {P : Finset (Orb σ)}
    (h1 : Clq CL (eA σ h (Sum.inl x))) (h2 : Clq CL (eA σ h (Sum.inr (hf m (osz σ) 1 P, P))))
    (hx : x ∈ V m (osz σ) (mir σ) 0 h univ) (hP : P ∈ perps m (osz σ) (mir σ) 1 univ) :
    ((x.2.1 ≤ hf m (osz σ) 1 P ∧ x.2.2 ⊆ P) ∨ (hf m (osz σ) 1 P ≤ x.1 ∧ Disjoint x.2.2 P)) ↔
      Clq CL (eA σ h (Sum.inl x) ∪ eA σ h (Sum.inr (hf m (osz σ) 1 P, P))) := by
  rw [clq_union CL_symm h1 h2]
  · obtain ⟨a, b, J⟩ := x
    obtain ⟨g1, g1', g2, g3, g4⟩ := hS _ hx; obtain ⟨k1, k2, k3⟩ := hQ P hP
    simp only at g1 g1' g2 g3 g4
    have hPi : P.image (mir σ) = P := by ext c; rw [mem_im (mir_mir σ), k3 c]
    have d1 : ∀ {A B : Finset (Orb σ)}, Disjoint (A.image (mir σ)) (B.image (mir σ)) ↔ Disjoint A B := by
      intro A B; exact Finset.disjoint_image (fun u v huv => by rw [← mir_mir σ u, huv, mir_mir])
    have d2 : Disjoint (J.image (mir σ)) P ↔ Disjoint J P := by
      conv_lhs => rw [← hPi]
      exact d1
    have hstr : J ⊆ P → J ⊂ P ∧ J.image (mir σ) ⊂ P := by
      intro hJ
      have hJ' : J.image (mir σ) ⊆ P := by rw [← hPi]; exact Finset.image_subset_image hJ
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr g3
      have hc' : mir σ c ∈ J.image (mir σ) := mem_image_of_mem _ hc
      refine ⟨⟨hJ, fun hh => ?_⟩, ⟨hJ', fun hh => ?_⟩⟩
      · exact Finset.disjoint_left.mp g2 (hh (hJ' hc')) hc'
      · exact Finset.disjoint_left.mp g2 hc (hh (hJ hc))
    simp only [eA, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, CL, vx, vy, vq, pre_disjoint, pre_ssubset, d2]
    constructor
    · rintro (⟨c1, c2⟩ | ⟨c1, c2⟩)
      · obtain ⟨c3, c4⟩ := hstr c2
        exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩)), Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c4⟩))⟩
      · exact ⟨Or.inl ⟨by omega, c2⟩, Or.inr (Or.inl ⟨by omega, c2⟩)⟩
    · rintro ⟨⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩, _⟩
      · exact Or.inr ⟨by omega, c2⟩
      · omega
      · omega
      · exact Or.inl ⟨by omega, c3.subset⟩
  · intro u hu v hv
    simp only [eA, mem_insert, mem_singleton] at hu hv
    rw [hv]
    rcases hu with rfl | rfl
    · exact (hq1 x hx P hP).1
    · exact (hq1 x hx P hP).2

/-- **The orbit complex of `(σ, reflection)` on the labelled dissections, odd number of letters.** -/
theorem orbSum_eq_Tot (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 1) :
    orbSum (YD α m h) (gD σ h) = Tot m (osz σ) (mir σ) 1 h univ := by
  rw [orbSum_flag (C := CL) (X := LD α m h) (fun f => mem_YD), ← eA_atoms hm hh]
  have hsV : ∀ x ∈ At m (osz σ) (mir σ) 1 h univ, eA σ h x ∈ YD α m h := by
    intro x hx
    have := mem_image_of_mem (eA σ h) hx
    rw [eA_atoms hm hh] at this; exact (mem_atomsG.mp this).1
  -- facts on one atom
  have hS : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, x.2.1 ≤ h ∧ x.1 < x.2.1 ∧ Disjoint x.2.2 (x.2.2.image (mir σ)) ∧ x.2.2 ≠ ∅ ∧
      x.2.1 = x.1 + m * wt (osz σ) x.2.2 + 1 := by
    intro x hx; obtain ⟨_, h2, _, h4, h5, h6⟩ := mem_V.mp hx
    exact ⟨by omega, by omega, h4, h5, h6⟩
  have inj1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, vx σ h x = vx σ h y → x = y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [vx, Prod.mk.injEq, pre_inj] at hxy
    obtain ⟨c1, c2, c3⟩ := hxy
    exact Prod.ext (by omega) (Prod.ext (by omega) c3)
  have inj2 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, vy σ h x = vy σ h y → x = y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [vy, Prod.mk.injEq, pre_inj] at hxy
    obtain ⟨c1, c2, c3⟩ := hxy
    refine Prod.ext (by omega) (Prod.ext (by omega) ?_)
    rw [← im_im σ x.2.2, c3, im_im]
  have hne : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, vx σ h x ≠ vy σ h y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [vx, vy, Prod.mk.injEq] at hxy; omega
  have hQ : ∀ P ∈ perps m (osz σ) (mir σ) 1 univ, 2 * hf m (osz σ) 1 P = m * wt (osz σ) P + 1 ∧ hf m (osz σ) 1 P ≤ h ∧
      Inv (mir σ) P := fun P hP => ⟨(perp_facts hm hh hP).2.2.1, (perp_facts hm hh hP).2.2.2, (mem_perps.mp hP).2.1⟩
  have hq1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ P ∈ perps m (osz σ) (mir σ) 1 univ,
      vx σ h x ≠ vq σ h (hf m (osz σ) 1 P, P) ∧ vy σ h x ≠ vq σ h (hf m (osz σ) 1 P, P) := by
    intro x hx P hP
    have h1 := hS x hx; have h2 := hQ P hP
    constructor <;> intro hxy <;> simp only [vx, vy, vq, Prod.mk.injEq] at hxy <;> omega
  apply cl_image
  · intro x hx y hy hxy
    rcases mem_union.mp (Finset.mem_coe.mp hx) with hx | hx <;> rcases mem_union.mp (Finset.mem_coe.mp hy) with hy | hy
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy; have hy := hy₁
      have : vx σ h x ∈ eA σ h (Sum.inl y) := by rw [← hxy]; simp [eA]
      simp only [eA, mem_insert, mem_singleton] at this
      rcases this with e | e
      · rw [inj1 x hx y hy e]
      · exact absurd e (hne x hx y hy)
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨P, hP, rfl⟩ := mem_image.mp hy
      have : vx σ h x ∈ eA σ h (Sum.inr (hf m (osz σ) 1 P, P)) := by rw [← hxy]; simp [eA]
      simp only [eA, mem_singleton] at this
      exact absurd this (hq1 x hx P hP).1
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hy; have hx := hx₁
      have : vx σ h x ∈ eA σ h (Sum.inr (hf m (osz σ) 1 P, P)) := by rw [hxy]; simp [eA]
      simp only [eA, mem_singleton] at this
      exact absurd this (hq1 x hx P hP).1
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨Q, hQ', rfl⟩ := mem_image.mp hy
      simp only [eA, Finset.singleton_inj, vq, Prod.mk.injEq, pre_inj] at hxy
      rw [hxy.2.2]
  · intro x hx y hy hxy
    have hxY := mem_YD.mp (hsV x hx)
    have hyY := mem_YD.mp (hsV y hy)
    have hU : (eA σ h x ∪ eA σ h y ∈ YD α m h) ↔ Clq CL (eA σ h x ∪ eA σ h y) := by
      rw [mem_YD, and_iff_right (Finset.union_subset hxY.1 hyY.1)]
    rw [hU]
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy; have hy := hy₁
      have hxy' : x ≠ y := fun he => hxy (by rw [he])
      rw [clq_union CL_symm hxY.2 hyY.2]
      · obtain ⟨a, b, J⟩ := x; obtain ⟨a', b', K⟩ := y
        obtain ⟨h1, h1', h2, h3, h4⟩ := hS _ hx; obtain ⟨k1, k1', k2, k3, k4⟩ := hS _ hy
        simp only at h1 h1' h2 h3 h4 k1 k1' k2 k3 k4
        have d1 : ∀ {A B : Finset (Orb σ)}, Disjoint (A.image (mir σ)) (B.image (mir σ)) ↔ Disjoint A B := by
          intro A B; exact Finset.disjoint_image (fun u v huv => by rw [← mir_mir σ u, huv, mir_mir])
        have d2 : Disjoint (J.image (mir σ)) K ↔ Disjoint J (K.image (mir σ)) := by
          rw [← d1, im_im]
        have d3 : ∀ {A B : Finset (Orb σ)}, A.image (mir σ) ⊂ B.image (mir σ) ↔ A ⊂ B := by
          intro A B
          have : ∀ {A B : Finset (Orb σ)}, A ⊂ B → A.image (mir σ) ⊂ B.image (mir σ) := by
            intro A B hAB
            exact Finset.image_ssubset_image (fun u v huv => by rw [← mir_mir σ u, huv, mir_mir]) |>.mpr hAB
          exact ⟨fun hh => by have := this hh; rwa [im_im, im_im] at this, this⟩
        simp only [eA, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, CL, vx, vy, pre_disjoint, pre_ssubset, d1, d2, d3,
          Ca, Cs, dj]
        constructor
        · rintro (⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
          · exact ⟨⟨Or.inr (Or.inl ⟨by omega, c2⟩), Or.inl ⟨by omega, c3⟩⟩, Or.inr (Or.inl ⟨by omega, c3⟩), Or.inl ⟨by omega, c2⟩⟩
          · exact ⟨⟨Or.inl ⟨by omega, c2⟩, Or.inl ⟨by omega, c3⟩⟩, Or.inr (Or.inl ⟨by omega, c3⟩), Or.inr (Or.inl ⟨by omega, c2⟩)⟩
          · have c4 : Disjoint J (K.image (mir σ)) := h2.mono_right (Finset.image_subset_image c3.subset)
            exact ⟨⟨Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩)), Or.inl ⟨by omega, c4⟩⟩, Or.inr (Or.inl ⟨by omega, c4⟩),
              Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩))⟩
          · have c4 : Disjoint J (K.image (mir σ)) := k2.mono_left c3.subset
            exact ⟨⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩)), Or.inl ⟨by omega, c4⟩⟩, Or.inr (Or.inl ⟨by omega, c4⟩),
              Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩))⟩
        · rintro ⟨⟨c, e⟩, _, _⟩
          have e' : Disjoint J (K.image (mir σ)) := by
            rcases e with ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _, _⟩ | ⟨_, e, _⟩
            · exact e
            · exact e
            · omega
            · omega
          rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · exact Or.inr (Or.inl ⟨by omega, c2, e'⟩)
          · exact Or.inl ⟨by omega, c2, e'⟩
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩))
      · intro u hu v hv
        simp only [eA, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact fun e => hxy' (inj1 x hx y hy e)
        · exact hne x hx y hy
        · exact fun e => hne y hy x hx e.symm
        · exact fun e => hxy' (inj2 x hx y hy e)
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨P, hP, rfl⟩ := mem_image.mp hy
      exact side_perp hS hQ hq1 hxY.2 hyY.2 hx hP
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hy; have hx := hx₁
      rw [Finset.union_comm]
      have := side_perp hS hQ hq1 hyY.2 hxY.2 hx hP
      exact this
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨Q, hQ', rfl⟩ := mem_image.mp hy
      have hPQ : P ≠ Q := fun he => hxy (by rw [he])
      obtain ⟨h1, h2, h3⟩ := hQ P hP; obtain ⟨k1, k2, k3⟩ := hQ Q hQ'
      rw [clq_union CL_symm hxY.2 hyY.2]
      · simp only [eA, mem_singleton, forall_eq, CL, vq, pre_disjoint, pre_ssubset, Ca]
        constructor
        · rintro (⟨c1, c2⟩ | ⟨c1, c2⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c2⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c2⟩))
        · rintro (⟨c1, _⟩ | ⟨c1, _⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
          · omega
          · omega
          · have := Nat.mul_lt_mul_of_pos_left (wt_lt (osz σ) (osz_pos σ) c3) hm
            exact Or.inr ⟨by omega, c3⟩
          · have := Nat.mul_lt_mul_of_pos_left (wt_lt (osz σ) (osz_pos σ) c3) hm
            exact Or.inl ⟨by omega, c3⟩
      · intro u hu v hv e
        simp only [eA, mem_singleton] at hu hv
        rw [hu, hv] at e
        simp only [vq, Prod.mk.injEq, pre_inj] at e
        exact hPQ e.2.2

theorem polygon_odd (hmo : Odd m) (hN : Odd (Fintype.card α)) (hh : 2 * h = m * Fintype.card α + 1) :
    orbSum (YD α m h) (gD σ h) =
      sz ((cycs σ).filter (fun C => Odd C.card)).card *
        Φ m (Fintype.card α) (∑ C ∈ (cycs σ).filter (fun C => Odd C.card), C.card)
          ((cycs σ).filter (fun C => Even C.card)).card := by
  have hW : wt (osz σ) (univ : Finset (Orb σ)) = Fintype.card α := by
    rw [← card_pre, pre_univ, Finset.card_univ]
  rw [orbSum_eq_Tot hmo.pos hh, Tot_odd m hmo (osz σ) (mir σ) (osz_pos σ) (mir_mir σ) (osz_mir σ) (osz_odd σ) (inv_univ σ)
    (by rw [hW]; exact hN) (by rw [hW]; exact hh), hW, card_even]
  have h1 := sum_odd σ (fun _ => 1)
  have h2 := sum_odd σ id
  simp only [Finset.sum_const, smul_eq_mul, mul_one, id] at h1 h2
  rw [h1]; congr 2

end main
end P4TR

namespace P4TR
open Finset
open scoped Classical

section lam
variable {α : Type*} [DecidableEq α]

/-- two sets of equal size are exchanged by a permutation supported on their union -/
theorem swap_sets : ∀ n : ℕ, ∀ C B : Finset α, (C \ B).card = n → C.card = B.card →
    ∃ τ : Equiv.Perm α, C.image τ = B ∧ ∀ x, x ∉ C → x ∉ B → τ x = x := by
  intro n
  induction n with
  | zero =>
    intro C B h0 hc
    have h1 : C ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have h2 := Finset.eq_of_subset_of_card_le h1 hc.ge
    exact ⟨1, by simp [h2], fun _ _ _ => rfl⟩
  | succ n ih =>
    intro C B h0 hc
    obtain ⟨c, hcC⟩ : (C \ B).Nonempty := Finset.card_pos.mp (by omega)
    have h3 : (B \ C).card = (C \ B).card := by
      have := Finset.card_sdiff_add_card_inter C B
      have := Finset.card_sdiff_add_card_inter B C
      rw [Finset.inter_comm] at this; omega
    obtain ⟨b, hbB⟩ : (B \ C).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hc1, hc2⟩ := mem_sdiff.mp hcC
    obtain ⟨hb1, hb2⟩ := mem_sdiff.mp hbB
    have hcb : c ≠ b := by rintro rfl; exact hc2 hb1
    have hCi : C.image (Equiv.swap c b) = insert b (C.erase c) := by
      ext x; simp only [mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases h : y = c
        · left; rw [h, Equiv.swap_apply_left]
        · right
          have : y ≠ b := by rintro rfl; exact hb2 hy
          rw [Equiv.swap_apply_of_ne_of_ne h this]; exact ⟨h, hy⟩
      · rintro (rfl | ⟨h, hx⟩)
        · exact ⟨c, hc1, Equiv.swap_apply_left _ _⟩
        · have : x ≠ b := by rintro rfl; exact hb2 hx
          exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne h this⟩
    have hs : (C.image (Equiv.swap c b)) \ B = (C \ B).erase c := by
      rw [hCi]; ext x; simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h, h'⟩, h2⟩
        · exact absurd hb1 h2
        · exact ⟨h, h', h2⟩
      · rintro ⟨h, h', h2⟩; exact ⟨Or.inr ⟨h, h'⟩, h2⟩
    obtain ⟨τ, h4, h5⟩ := ih (C.image (Equiv.swap c b)) B
      (by rw [hs, Finset.card_erase_of_mem hcC, h0]; rfl)
      (by rw [Finset.card_image_of_injective _ (Equiv.injective _), hc])
    refine ⟨τ * Equiv.swap c b, ?_, ?_⟩
    · rw [← h4, Finset.image_image]; rfl
    · intro x hx hx'
      have h6 : x ≠ c := by rintro rfl; exact hx hc1
      have h7 : x ≠ b := by rintro rfl; exact hx' hb1
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h6 h7]
      apply h5 x _ hx'
      rw [hCi]; simp only [mem_insert, mem_erase, not_or, not_and]
      exact ⟨h7, fun _ => hx⟩

/-- two families of sets with the same nesting pattern and the same sizes are related by a permutation -/
theorem laminar {E : Type*} : ∀ n : ℕ, ∀ s : Finset E, s.card = n → ∀ A B : E → Finset α,
    (∀ e ∈ s, (A e).card = (B e).card) →
    (∀ e ∈ s, ∀ f ∈ s, e ≠ f → (A e ⊂ A f ∧ B e ⊂ B f) ∨ (A f ⊂ A e ∧ B f ⊂ B e) ∨ (Disjoint (A e) (A f) ∧ Disjoint (B e) (B f))) →
    ∃ u : Equiv.Perm α, ∀ e ∈ s, (A e).image u = B e := by
  intro n
  induction n with
  | zero => intro s hs A B _ _; rw [Finset.card_eq_zero] at hs; subst hs; exact ⟨1, by simp⟩
  | succ n ih =>
    intro s hs A B hc hp
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image s (fun e => (A e).card) (Finset.card_pos.mp (by omega))
    obtain ⟨u, hu⟩ := ih (s.erase e) (by rw [Finset.card_erase_of_mem he, hs]; rfl) A B
      (fun f hf => hc f (mem_of_mem_erase hf)) (fun f hf g hg => hp f (mem_of_mem_erase hf) g (mem_of_mem_erase hg))
    obtain ⟨τ, h1, h2⟩ := swap_sets _ ((A e).image u) (B e) rfl
      (by rw [Finset.card_image_of_injective _ u.injective, hc e he])
    refine ⟨τ * u, fun f hf => ?_⟩
    have hcomp : ∀ S : Finset α, S.image (τ * u) = (S.image u).image τ := by
      intro S; rw [Finset.image_image]; rfl
    rw [hcomp]
    by_cases hfe : f = e
    · rw [hfe, h1]
    · have hfs : f ∈ s.erase e := mem_erase.mpr ⟨hfe, hf⟩
      rw [hu f hfs]
      have key : ∀ x ∈ B f, τ x ∈ B f := by
        intro x hx
        rcases hp e he f hf (Ne.symm hfe) with ⟨a1, a2⟩ | ⟨a1, _⟩ | ⟨a1, a2⟩
        · by_cases hx1 : x ∈ (A e).image u
          · exact a2.subset (by rw [← h1]; exact mem_image_of_mem _ hx1)
          · by_cases hx2 : x ∈ B e
            · have ha3 : (A e).image u ⊆ B f := by rw [← hu f hfs]; exact Finset.image_subset_image a1.subset
              by_contra hno
              have h3 : τ x ∉ (A e).image u := fun h => hno (ha3 h)
              have h4 : τ x ∉ B e := fun h => hno (a2.subset h)
              exact hno (by rw [τ.injective (h2 _ h3 h4)]; exact hx)
            · rw [h2 x hx1 hx2]; exact hx
        · exact absurd (Finset.card_lt_card a1) (not_lt.mpr (hmin f hf))
        · have hx1 : x ∉ (A e).image u := by
            intro h
            obtain ⟨y, hy, rfl⟩ := mem_image.mp h
            rw [← hu f hfs] at hx
            obtain ⟨z, hz, hzy⟩ := mem_image.mp hx
            rw [u.injective hzy] at hz
            exact Finset.disjoint_left.mp a1 hy hz
          have hx2 : x ∉ B e := fun h => Finset.disjoint_left.mp a2 h hx
          rw [h2 x hx1 hx2]; exact hx
      exact Finset.eq_of_subset_of_card_le (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact key x hx)
        (by rw [Finset.card_image_of_injective _ τ.injective])
end lam

section rot
variable {α : Type*} [Fintype α]

/-- the rotation `v ↦ v + 1` of the labelled polygon with vertices `0, ..., N + 1` -/
noncomputable def rotL (x : LV α) : LV α :=
  if x.2.1 + 1 ≤ Fintype.card α + 1 then (x.1 + 1, x.2.1 + 1, x.2.2) else (0, x.1 + 1, univ \ x.2.2)

theorem mem_LD1 {h : ℕ} (hh : 2 * h = Fintype.card α + 1) {x : LV α} :
    x ∈ LD α 1 h ↔ x.2.1 ≤ Fintype.card α + 1 ∧ x.2.1 = x.1 + x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ univ := by
  rw [mem_LD, hh, one_mul]

theorem rotL_mem {h : ℕ} (hh : 2 * h = Fintype.card α + 1) {x : LV α} (hx : x ∈ LD α 1 h) : rotL x ∈ LD α 1 h := by
  rw [mem_LD1 hh] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ x.2.2)
  rw [Finset.card_univ] at hc
  unfold rotL
  split_ifs with h5
  · exact ⟨h5, by simp only; omega, h3, h4⟩
  · refine ⟨by simp only; omega, by simp only; omega, ?_, ?_⟩
    · simp only; intro he; apply h4
      exact Finset.Subset.antisymm (Finset.subset_univ _) (Finset.sdiff_eq_empty_iff_subset.mp he)
    · simp only; intro he; apply h3
      have := congrArg Finset.card he
      rw [Finset.card_univ] at this
      exact Finset.card_eq_zero.mp (by omega)

theorem rotL_inj {h : ℕ} (hh : 2 * h = Fintype.card α + 1) : Set.InjOn rotL (LD α 1 h : Set (LV α)) := by
  intro x hx y hy hxy
  obtain ⟨h1, h2, h3, h4⟩ := (mem_LD1 hh).mp (Finset.mem_coe.mp hx)
  obtain ⟨k1, k2, k3, k4⟩ := (mem_LD1 hh).mp (Finset.mem_coe.mp hy)
  unfold rotL at hxy
  split_ifs at hxy with a b b
  · simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (Prod.ext (by omega) hxy.2.2)
  · simp only [Prod.mk.injEq] at hxy; omega
  · simp only [Prod.mk.injEq] at hxy; omega
  · simp only [Prod.mk.injEq] at hxy
    refine Prod.ext (by omega) (Prod.ext (by omega) ?_)
    have := congrArg (fun S => univ \ S) hxy.2.2
    simpa using this

theorem CL_rot {h : ℕ} (hh : 2 * h = Fintype.card α + 1) {x y : LV α} (hx : x ∈ LD α 1 h) (hy : y ∈ LD α 1 h)
    (hc : CL x y) : CL (rotL x) (rotL y) := by
  have key : ∀ x y : LV α, x ∈ LD α 1 h → y ∈ LD α 1 h → CL x y → ¬ x.2.1 + 1 ≤ Fintype.card α + 1 →
      y.2.1 + 1 ≤ Fintype.card α + 1 → CL (rotL x) (rotL y) := by
    intro x y hx hy hc a b
    obtain ⟨h1, h2, h3, h4⟩ := (mem_LD1 hh).mp hx
    obtain ⟨k1, k2, k3, k4⟩ := (mem_LD1 hh).mp hy
    unfold rotL
    rw [if_neg a, if_pos b]
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · omega
    · refine Or.inr (Or.inr (Or.inl ⟨by simp only; omega, by simp only; omega, ?_⟩))
      simp only
      have hs : y.2.2 ⊆ univ \ x.2.2 := fun z hz => mem_sdiff.mpr ⟨mem_univ _, fun h' => Finset.disjoint_left.mp c2 h' hz⟩
      refine lt_of_le_of_ne hs fun he => ?_
      have hcd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ x.2.2)
      rw [Finset.card_univ] at hcd
      have he' : y.2.2 = univ \ x.2.2 := he
      rw [← he'] at hcd; omega
    · refine Or.inl ⟨by simp only; omega, ?_⟩
      simp only
      exact Finset.disjoint_left.mpr fun z hz hz' => (mem_sdiff.mp hz).2 (c3.subset hz')
    · omega
  by_cases a : x.2.1 + 1 ≤ Fintype.card α + 1 <;> by_cases b : y.2.1 + 1 ≤ Fintype.card α + 1
  · unfold rotL; rw [if_pos a, if_pos b]
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · exact Or.inl ⟨by simp only; omega, c2⟩
    · exact Or.inr (Or.inl ⟨by simp only; omega, c2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp only; omega, by simp only; omega, c3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp only; omega, by simp only; omega, c3⟩))
  · exact CL_symm _ _ (key y x hy hx (CL_symm _ _ hc) b a)
  · exact key x y hx hy hc a b
  · obtain ⟨h1, h2, h3, h4⟩ := (mem_LD1 hh).mp hx
    obtain ⟨k1, k2, k3, k4⟩ := (mem_LD1 hh).mp hy
    unfold rotL; rw [if_neg a, if_neg b]
    have hcmp : ∀ {A B : Finset α}, A ⊂ B → univ \ B ⊂ univ \ A := by
      intro A B hAB
      refine ⟨Finset.sdiff_subset_sdiff subset_rfl hAB.subset, fun hh' => hAB.not_subset ?_⟩
      intro z hz; by_contra hz'
      exact (mem_sdiff.mp (hh' (mem_sdiff.mpr ⟨mem_univ z, hz'⟩))).2 hz
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr ⟨le_rfl, by simp only; omega, hcmp c3⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨le_rfl, by simp only; omega, hcmp c3⟩))

/-- the indicator function minus its mean -/
noncomputable def ind (A : Finset α) (z : α) : ℝ := (if z ∈ A then 1 else 0) - (A.card : ℝ) / Fintype.card α

theorem ind_compl (hN : 0 < Fintype.card α) (A : Finset α) : ind (univ \ A) = -ind A := by
  funext z
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  rw [Finset.card_univ] at hc
  have hN' : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have hc' : ((univ \ A).card : ℝ) = Fintype.card α - A.card := by rw [← hc]; push_cast; ring
  simp only [ind, Pi.neg_apply, mem_sdiff, mem_univ, true_and, hc']
  split_ifs <;> first | (exfalso; tauto) | (field_simp; ring)

/-- `x` is a label of the function `f`: right size of the side, and `f = ± (1_A - |A|/N)` -/
def Rep (f : α → ℝ) (x : LV α) : Prop := x.2.1 = x.1 + x.2.2.card + 1 ∧ (f = ind x.2.2 ∨ f = -ind x.2.2)

theorem ind_inj {A B : Finset α} (hc : A.card = B.card) (h : ind A = ind B) : A = B := by
  ext z
  have := congrFun h z
  simp only [ind, hc] at this
  by_cases h1 : z ∈ A <;> by_cases h2 : z ∈ B <;>
    simp only [h1, h2, if_true, if_false, iff_self, iff_true, iff_false, not_true_eq_false, not_false_eq_true] at this ⊢ <;> linarith

theorem ind_neg {A B : Finset α} (hN : Odd (Fintype.card α)) (hc : A.card = B.card) (h0 : A ≠ ∅) (hu : A ≠ univ)
    (h : ind A = -ind B) : False := by
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra hh; push Not at hh; exact hu (Finset.eq_univ_iff_forall.mpr hh)
  have h1 := congrFun h z
  have h2 := congrFun h y
  have hNp : (0 : ℝ) < Fintype.card α := by exact_mod_cast hN.pos
  have hlt : A.card < Fintype.card α := by
    rw [← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hu)
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨z, hz⟩
  have hlt' : (A.card : ℝ) < Fintype.card α := by exact_mod_cast hlt
  have hpos' : (0 : ℝ) < A.card := by exact_mod_cast hpos
  simp only [ind, Pi.neg_apply, ← hc, hz, hy, if_true, if_false] at h1 h2
  obtain ⟨k, hk⟩ := hN
  have key : (2 : ℝ) * A.card = Fintype.card α := by
    have e : (A.card : ℝ) / Fintype.card α * Fintype.card α = A.card := div_mul_cancel₀ _ hNp.ne'
    split_ifs at h1 h2 with a b b
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have : 2 * A.card = Fintype.card α := by exact_mod_cast key
  omega

theorem Rep_unique (hN : Odd (Fintype.card α)) {f : α → ℝ} {x y : LV α} (hx : Rep f x) (hy : Rep f y)
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h0 : x.2.2 ≠ ∅) (hu : x.2.2 ≠ univ) : x = y := by
  have hc : x.2.2.card = y.2.2.card := by have := hx.1; have := hy.1; omega
  refine Prod.ext h1 (Prod.ext h2 ?_)
  rcases hx.2 with a | a <;> rcases hy.2 with b | b
  · exact ind_inj hc (a.symm.trans b)
  · exact (ind_neg hN hc h0 hu (a.symm.trans b)).elim
  · refine (ind_neg hN hc h0 hu ?_).elim
    rw [← b, a, neg_neg]
  · exact ind_inj hc (neg_injective (a.symm.trans b))

theorem Rep_rot (hN : 0 < Fintype.card α) {f : α → ℝ} {x : LV α} (hx : Rep f x) (hle : x.2.1 ≤ Fintype.card α + 1) :
    Rep f (rotL x) := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ x.2.2)
  rw [Finset.card_univ] at hc
  have h1 := hx.1
  unfold rotL
  split_ifs with a
  · exact ⟨by simp only; omega, hx.2⟩
  · refine ⟨by simp only; omega, ?_⟩
    simp only [ind_compl hN, neg_neg]; exact hx.2.symm

theorem Rep_neg {f : α → ℝ} {x : LV α} (hx : Rep f x) : Rep (-f) x := by
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with a | a
  · right; rw [a]
  · left; rw [a, neg_neg]

theorem ind_perm [DecidableEq α] (u : Equiv.Perm α) (A : Finset α) (z : α) : ind A (u⁻¹ z) = ind (A.image u) z := by
  unfold ind
  rw [Finset.card_image_of_injective _ u.injective]
  have : u⁻¹ z ∈ A ↔ z ∈ A.image u := by
    rw [mem_image]
    constructor
    · intro h; exact ⟨_, h, ap_inv u z⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  by_cases h : z ∈ A.image u
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
end rot

section transport
variable {V V' : Type*} [DecidableEq V] [DecidableEq V']

/-- the orbit sum is the same for isomorphic flag complexes with corresponding maps -/
theorem orbSum_transport {C' : V' → V' → Prop} {Y : Finset (Finset V)} {Y' : Finset (Finset V')} {X : Finset V} {X' : Finset V'}
    (Θ : V → V') (hΘ : Set.InjOn Θ X) (hX : X.image Θ = X')
    (hY : ∀ f, f ∈ Y ↔ f ⊆ X ∧ Clq C' (f.image Θ)) (hY' : ∀ f, f ∈ Y' ↔ f ⊆ X' ∧ Clq C' f)
    (T : V → V) (T' : V' → V') (hT : ∀ x ∈ X, T x ∈ X ∧ Θ (T x) = T' (Θ x)) :
    orbSum Y T = orbSum Y' T' := by
  have h1 : ∀ f, f ⊆ X → (f ∈ Y ↔ f.image Θ ∈ Y') := by
    intro f hf
    rw [hY, hY', and_iff_right hf, and_iff_right]
    rw [← hX]; exact Finset.image_subset_image hf
  have h2 : ∀ f, f ⊆ X → (f.image T).image Θ = (f.image Θ).image T' := by
    intro f hf; rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x hx => (hT x (hf (Finset.mem_coe.mp hx))).2
  have hTX : ∀ f, f ⊆ X → f.image T ⊆ X := by
    intro f hf x hx; obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; exact (hT y (hf hy)).1
  have hinj : ∀ f g, f ⊆ X → g ⊆ X → (f.image Θ = g.image Θ ↔ f = g) := by
    intro f g hf hg
    constructor
    · intro h
      have := Finset.image_injOn_powerset_of_injOn hΘ (by simpa using hf) (by simpa using hg) h
      exact this
    · rintro rfl; rfl
  have h3 : ∀ f, f ⊆ X → (f.image T = f ↔ (f.image Θ).image T' = f.image Θ) := by
    intro f hf; rw [← h2 f hf, hinj _ _ (hTX f hf) hf]
  have hsub : ∀ f' ∈ Y', ∃ f, f ⊆ X ∧ f.image Θ = f' := by
    intro f' hf'
    have := ((hY' f').mp hf').1
    rw [← hX] at this
    obtain ⟨f, hf, rfl⟩ := Finset.subset_image_iff.mp this
    exact ⟨f, by exact_mod_cast hf, rfl⟩
  have hs2 : ∀ f g, f ⊆ X → g ⊆ X → (f.image Θ ⊆ g.image Θ ↔ f ⊆ g) := by
    intro f g hf hg
    constructor
    · intro h x hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp (h (mem_image_of_mem Θ hx))
      rwa [← hΘ (hg hy) (hf hx) hxy]
    · exact fun h => Finset.image_subset_image h
  have hA : atomsG Y' T' = (atomsG Y T).image (fun f => f.image Θ) := by
    ext t'; rw [mem_image]
    constructor
    · intro ht
      obtain ⟨a1, a2, a3, a4⟩ := mem_atomsG.mp ht
      obtain ⟨t, htX, rfl⟩ := hsub t' a1
      refine ⟨t, mem_atomsG.mpr ⟨(h1 t htX).mpr a1, by simpa using a2, (h3 t htX).mpr a3, ?_⟩, rfl⟩
      intro r hr hrt hne hrT
      have hrX := hrt.trans htX
      exact (hinj _ _ hrX htX).mp (a4 _ ((h1 r hrX).mp hr) (Finset.image_subset_image hrt) (hne.image _) ((h3 r hrX).mp hrT))
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a1, a2, a3, a4⟩ := mem_atomsG.mp ht
      have htX := ((hY t).mp a1).1
      refine mem_atomsG.mpr ⟨(h1 t htX).mp a1, a2.image _, (h3 t htX).mp a3, ?_⟩
      intro r' hr' hrt hne hrT
      obtain ⟨r, hrX, rfl⟩ := hsub r' hr'
      rw [a4 r ((h1 r hrX).mpr hr') ((hs2 _ _ hrX htX).mp hrt) (by simpa using hne) ((h3 r hrX).mpr hrT)]
  have hflag : ∀ f, f ∈ Y ↔ f ⊆ X ∧ Clq (fun x y => C' (Θ x) (Θ y)) f := by
    intro f
    rw [hY]
    refine and_congr_right fun hf => ?_
    constructor
    · intro h x hx y hy hxy
      exact h _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (fun e => hxy (hΘ (hf hx) (hf hy) e))
    · intro h x hx y hy hxy
      obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy
      exact h x hx₁ y hy₁ (fun e => hxy (by rw [e]))
  rw [orbSum_flag hflag, orbSum_flag hY', hA]
  symm
  have hat : ∀ t ∈ atomsG Y T, t ⊆ X := fun t ht => ((hY t).mp (mem_atomsG.mp ht).1).1
  apply cl_image
  · intro f hf g hg h; exact (hinj f g (hat f hf) (hat g hg)).mp h
  · intro f hf g hg _
    rw [h1 _ (Finset.union_subset (hat f hf) (hat g hg)), Finset.image_union]
end transport
end P4TR

namespace P4TR
open Finset F1 F16 DICTA
open scoped Classical

section coords
variable {n : ℕ}

/-- the coordinates of a vector, on the letters `0, ..., n` -/
noncomputable def E (v : Fin n →₀ ℝ) : Fin (n + 1) → ℝ := fun z => edgeCoordinates n v z.val

theorem E_inj {v v' : Fin n →₀ ℝ} (h : E v = E v') : v = v' := by
  apply edgeCoordinates_injective n
  funext z
  by_cases hz : z ≤ n
  · exact congrFun h ⟨z, by omega⟩
  · rw [coords_apply, coords_apply]
    simp only [show ¬ z < n by omega, show ¬ (0 < z ∧ z ≤ n) by omega, dite_false]

theorem E_neg (v : Fin n →₀ ℝ) : E (-v) = -E v := by funext z; simp [E]

variable (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))

theorem E_act (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (u : Equiv.Perm (Fin (n + 1))) (v : Fin n →₀ ℝ)
    (z : Fin (n + 1)) : E (F16.CoxeterSystem.geometricRepresentation cs u v) z = E v (u⁻¹ z) := by
  induction u using cs.simple_induction_left generalizing z with
  | one => rw [F16.Glue.geometricRepresentation_one_apply]; simp
  | mul_simple_left w i ih =>
    have h1 : E (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i * w) v) z =
        E (F16.CoxeterSystem.geometricRepresentation cs w v) (Equiv.swap i.castSucc i.succ z) := by
      rw [F16.Glue.geometricRepresentation_mul_apply]
      unfold E
      rw [coords_reflection]
      congr 1
      simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp
    rw [h1, ih]
    congr 1
    rw [mul_inv_rev, Equiv.Perm.mul_apply, hcs, Equiv.swap_inv]

theorem E_act_ind (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (u : Equiv.Perm (Fin (n + 1))) (v : Fin n →₀ ℝ)
    (B : Finset (Fin (n + 1))) :
    (E v = ind B → E (F16.CoxeterSystem.geometricRepresentation cs u v) = ind (B.image u)) ∧
    (E v = -ind B → E (F16.CoxeterSystem.geometricRepresentation cs u v) = -ind (B.image u)) := by
  constructor <;> intro h <;> funext z <;> rw [E_act cs hcs, h]
  · exact ind_perm u B z
  · simp only [Pi.neg_apply, ind_perm u B z]

/-- the letter `ζ(m)` -/
def zf (P n : ℕ) (m : ℤ) : Fin (n + 1) := ⟨zeta P n m, by have := zeta_le P n m; omega⟩

theorem zf_period (P n : ℕ) (m : ℤ) : zf P n (m + (n + 1)) = zf P n m := Fin.ext (zeta_add_period P n m)

theorem zf_inj (P n : ℕ) {m m' : ℤ} (h : zf P n m = zf P n m') (h1 : m ≤ m') (h2 : m' < m + (n + 1)) : m = m' := by
  have h := Fin.ext_iff.mp h
  simp only [zf] at h
  obtain ⟨r, q, hm, hr⟩ := residue n m
  obtain ⟨r', q', hm', hr'⟩ := residue n m'
  rw [zeta_of q hm hr, zeta_of q' hm' hr'] at h
  have hrr : r = r' := by split_ifs at h <;> omega
  subst hrr
  have h3 : ((n : ℤ) + 1) * (q' - q) < (n + 1) * 1 := by rw [mul_sub]; omega
  have h4 : ((n : ℤ) + 1) * 0 ≤ (n + 1) * (q' - q) := by rw [mul_sub]; omega
  have h5 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h6 := le_of_mul_le_mul_left h4 (by positivity)
  have : q' = q := by omega
  rw [hm, hm', this]

/-- the letters `ζ(x), ..., ζ(x + k - 1)` -/
def seg (P n : ℕ) (x : ℤ) (k : ℕ) : Finset (Fin (n + 1)) := (range k).image fun t : ℕ => zf P n (x + t)

theorem mem_seg {P n : ℕ} {x : ℤ} {k : ℕ} {c : Fin (n + 1)} : c ∈ seg P n x k ↔ ∃ t < k, zf P n (x + t) = c := by
  simp [seg]

theorem seg_injOn (P n : ℕ) (x : ℤ) {k : ℕ} (hk : k ≤ n + 1) :
    Set.InjOn (fun t : ℕ => zf P n (x + t)) (range k : Set ℕ) := by
  intro a ha b hb h
  have ha' : a < k := by simpa using ha
  have hb' : b < k := by simpa using hb
  rcases le_total a b with hab | hab
  · have := zf_inj P n h (by omega) (by omega); omega
  · have := zf_inj P n h.symm (by omega) (by omega); omega

theorem seg_card (P n : ℕ) (x : ℤ) {k : ℕ} (hk : k ≤ n + 1) : (seg P n x k).card = k := by
  rw [seg, Finset.card_image_of_injOn (seg_injOn P n x hk), Finset.card_range]

/-- `U_t` minus the mean of the vectors `U` -/
noncomputable def wv (P n : ℕ) (t : ℤ) : Fin n →₀ ℝ := (1 / ((n : ℝ) + 1)) • ∑ m ∈ range (n + 1), (uvec P n t - uvec P n m)

theorem wv_sub (P n : ℕ) (t t' : ℤ) : wv P n t - wv P n t' = uvec P n t - uvec P n t' := by
  unfold wv
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  simp only [sub_sub_sub_cancel_right, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have : (1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [this, one_smul]

theorem E_wv (P n : ℕ) (t : ℤ) : E (wv P n t) = if P = 0 then ind {zf P n t} else -ind {zf P n t} := by
  have hzz : ∀ m : ℕ, E (uvec P n t - uvec P n m) =
      fun z => (if P = 0 then (1 : ℝ) else -1) * ((if z = zf P n t then 1 else 0) - if z = zf P n m then 1 else 0) := by
    intro m; funext z
    unfold E; rw [coords_udiff]
    have e1 : ∀ m : ℤ, (z.val = zeta P n m) ↔ z = zf P n m := fun m => by rw [Fin.ext_iff]; rfl
    split_ifs with h0 <;> simp only [edge, Pi.sub_apply, vertex, e1] <;> first | ring1 | simp_all
  have hs : ∀ z : Fin (n + 1), ∑ m ∈ range (n + 1), (if z = zf P n (m : ℤ) then (1 : ℝ) else 0) = 1 := by
    intro z
    have hsurj : seg P n 0 (n + 1) = univ :=
      Finset.eq_univ_of_card _ (by rw [seg_card P n 0 le_rfl, Fintype.card_fin])
    obtain ⟨t, ht, hz⟩ := mem_seg.mp (hsurj ▸ mem_univ z)
    rw [zero_add] at hz
    rw [Finset.sum_eq_single t]
    · rw [if_pos hz.symm]
    · intro b hb hbt
      rw [if_neg]
      intro hz'
      have := seg_injOn P n 0 le_rfl (by simpa using hb) (by simpa using ht) (by simpa using hz'.symm.trans hz.symm)
      exact hbt this
    · intro h; exact absurd (mem_range.mpr ht) h
  funext z
  have h1 : E (wv P n t) z = (1 / ((n : ℝ) + 1)) * ∑ m ∈ range (n + 1), E (uvec P n t - uvec P n m) z := by
    unfold E wv
    rw [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [h1]
  simp only [hzz, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  split_ifs <;> simp only [ind, Pi.neg_apply, mem_singleton, Finset.card_singleton, Fintype.card_fin, *, if_true, if_false] <;>
    push_cast <;> field_simp <;> first | ring1 | (simp_all; done) | (simp_all; ring1)

theorem E_sum_wv (P n : ℕ) (x : ℤ) {k : ℕ} (hk : k ≤ n + 1) :
    E (∑ t ∈ range k, wv P n (x + t)) = if P = 0 then ind (seg P n x k) else -ind (seg P n x k) := by
  have h1 : ∀ z, E (∑ t ∈ range k, wv P n (x + t)) z = ∑ t ∈ range k, E (wv P n (x + t)) z := by
    intro z; unfold E; rw [map_sum, Finset.sum_apply]
  have h2 : ∀ z, ∑ t ∈ range k, ind {zf P n (x + t)} z = ind (seg P n x k) z := by
    intro z
    unfold ind
    rw [Finset.sum_sub_distrib, seg_card P n x hk]
    simp only [Finset.card_singleton, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mem_singleton]
    congr 1
    · by_cases hz : z ∈ seg P n x k
      · obtain ⟨t, ht, rfl⟩ := mem_seg.mp hz
        rw [if_pos hz, Finset.sum_eq_single t]
        · simp
        · intro b hb hbt; rw [if_neg]
          intro h; exact hbt (seg_injOn P n x hk (by simpa using hb) (by simpa using ht) h.symm)
        · intro h; exact absurd (mem_range.mpr ht) h
      · rw [if_neg hz]
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [if_neg]; intro h; exact hz (mem_seg.mpr ⟨t, mem_range.mp ht, h.symm⟩)
    · push_cast; ring
  funext z
  rw [h1]
  simp only [E_wv]
  split_ifs
  · exact h2 z
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, h2]

variable {cs} (χ : Bicolouring cs) (hn : 0 < n)

include hn in
theorem cox_wv (t t' : ℤ) : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (wv (wp χ) n t) =
    wv (wp χ) n (t + 1) := by
  unfold wv
  rw [map_smul, map_sum]
  congr 1
  simp only [cox_udiff χ hn]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  have h1 := Finset.sum_range_succ (fun m : ℕ => uvec (wp χ) n (m : ℤ)) (n + 1)
  have h2 := Finset.sum_range_succ' (fun m : ℕ => uvec (wp χ) n (m : ℤ)) (n + 1)
  have h3 : uvec (wp χ) n ((n + 1 : ℕ) : ℤ) = uvec (wp χ) n ((0 : ℕ) : ℤ) := by
    have := uvec_period (wp χ) n 0
    rw [zero_add] at this; push_cast; exact this
  rw [h1, h3] at h2
  have h4 := add_right_cancel h2
  rw [h4]; exact Finset.sum_congr rfl fun m _ => by push_cast; rfl

/-- the turn number of a label: `lev a = i + j + κ + z L` -/
noncomputable def tz (a : Fin n →₀ ℝ) : ℤ :=
  Classical.epsilon fun z : ℤ => (HXT41.levIdx χ a : ℤ) = (dict χ a).1 + (dict χ a).2 + kap χ + z * ((n : ℤ) + 3)

include hn in
theorem tz_spec {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) :
    (HXT41.levIdx χ a : ℤ) = (dict χ a).1 + (dict χ a).2 + kap χ + tz χ a * ((n : ℤ) + 3) :=
  Classical.epsilon_spec (exists_turn χ hn ha)

/-- the base label set of a label -/
noncomputable def bs (a : Fin n →₀ ℝ) : Finset (Fin (n + 1)) :=
  seg (wp χ) n ((dict χ a).1 + tz χ a) ((dict χ a).2 - (dict χ a).1 - 1)

theorem bs_card {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : (dict χ a).2 = (dict χ a).1 + (bs χ a).card + 1 ∧
    (bs χ a).card ≤ n ∧ 0 < (bs χ a).card := by
  obtain ⟨h1, h2, h3⟩ := dict_internal χ ha
  unfold bs
  rw [seg_card _ _ _ (by omega)]
  omega

include hn in
/-- the point `x_a` is `±` the centred indicator of the base label set -/
theorem E_xv {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : E (xv χ a) = ind (bs χ a) ∨ E (xv χ a) = -ind (bs χ a) := by
  obtain ⟨h1, h2, h3⟩ := dict_internal χ ha
  set k := (dict χ a).2 - (dict χ a).1 - 1 with hk
  set x : ℤ := (dict χ a).1 + tz χ a with hx
  have hxv : (-1 : ℝ) ^ tz χ a • ∑ t ∈ range k, wv (wp χ) n (x + t) = xv χ a := by
    apply F28.GlueOpt.eq_xv_of_sub_eq cs ⟨χ.colour, χ.comm⟩
    change (-1 : ℝ) ^ tz χ a • ∑ t ∈ range k, wv (wp χ) n (x + t) -
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        ((-1 : ℝ) ^ tz χ a • ∑ t ∈ range k, wv (wp χ) n (x + t)) = a
    rw [map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [cox_wv χ hn _ 0]
    have h4 : ∑ t ∈ range k, (wv (wp χ) n (x + t) - wv (wp χ) n (x + t + 1)) = wv (wp χ) n x - wv (wp χ) n (x + k) := by
      have := Finset.sum_range_sub' (fun t : ℕ => wv (wp χ) n (x + t)) k
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at this
      exact this
    rw [h4, wv_sub]
    conv_rhs => rw [lift_base χ hn ha (tz χ a) (tz_spec χ hn ha)]
    unfold liftZ
    have e2 : ((dict χ a).2 : ℤ) + tz χ a - 1 = x + k := by omega
    rw [e2]
  rw [← hxv]
  have h5 : ∀ (c : ℝ) (v : Fin n →₀ ℝ), E (c • v) = c • E v := by intro c v; funext z; simp [E]
  rw [h5, E_sum_wv _ _ _ (by omega)]
  have hb : bs χ a = seg (wp χ) n x k := rfl
  rw [hb]
  rcases Int.even_or_odd (tz χ a) with he | ho
  · rw [he.neg_one_zpow, one_smul]; split_ifs <;> simp
  · rw [ho.neg_one_zpow]; split_ifs <;> simp

include hn in
theorem tz_cases {a b : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (h : (dict χ a).1 + (dict χ a).2 ≤ (dict χ b).1 + (dict χ b).2) :
    tz χ b = tz χ a ∨ (tz χ b = tz χ a - 1 ∧ (dict χ a).1 + (dict χ a).2 < (dict χ b).1 + (dict χ b).2) := by
  have h1 := tz_spec χ hn ha
  have h2 := tz_spec χ hn hb
  have l1 : HXT41.levIdx χ a < n + 3 := by rw [level_eq χ hn ha]; exact Nat.mod_lt _ (by omega)
  have l2 : HXT41.levIdx χ b < n + 3 := by rw [level_eq χ hn hb]; exact Nat.mod_lt _ (by omega)
  obtain ⟨a1, a2, a3⟩ := dict_internal χ ha
  obtain ⟨b1, b2, b3⟩ := dict_internal χ hb
  have key : (tz χ b - tz χ a) * ((n : ℤ) + 3) = (HXT41.levIdx χ b : ℤ) - HXT41.levIdx χ a -
      (((dict χ b).1 + (dict χ b).2 : ℤ) - ((dict χ a).1 + (dict χ a).2)) := by rw [sub_mul]; linarith
  have hp : (0 : ℤ) < (n : ℤ) + 3 := by positivity
  have u1 : tz χ b - tz χ a < 1 := by
    by_contra hh; push Not at hh
    have := mul_le_mul_of_nonneg_right hh hp.le
    omega
  have u2 : -2 < tz χ b - tz χ a := by
    have hk : kap χ = 0 ∨ kap χ = n + 2 := by unfold kap; split_ifs <;> simp
    rcases hk with hk | hk
    · have v1 : tz χ a < 1 := by
        by_contra hh; push Not at hh
        have := mul_le_mul_of_nonneg_right hh hp.le
        omega
      have v2 : -2 < tz χ b := by
        by_contra hh; push Not at hh
        have := mul_le_mul_of_nonneg_right hh hp.le
        omega
      omega
    · have v1 : tz χ a < 0 := by
        by_contra hh; push Not at hh
        have := mul_nonneg hh hp.le
        omega
      have v2 : -3 < tz χ b := by
        by_contra hh; push Not at hh
        have := mul_le_mul_of_nonneg_right hh hp.le
        omega
      omega
  rcases (show tz χ b - tz χ a = 0 ∨ tz χ b - tz χ a = -1 by omega) with hz | hz
  · left; omega
  · right; rw [hz] at key; exact ⟨by omega, by omega⟩

include hn in
/-- the base labels of two compatible roots are nested or disjoint as the diagonals are -/
theorem base_CL {a b : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : dict χ a ≠ dict χ b)
    (hx : ¬ EarLimit.Cross (dict χ a) (dict χ b)) :
    CL ((dict χ a).1, (dict χ a).2, bs χ a) ((dict χ b).1, (dict χ b).2, bs χ b) := by
  obtain ⟨a1, a2, a3⟩ := dict_internal χ ha
  obtain ⟨b1, b2, b3⟩ := dict_internal χ hb
  have ca := bs_card χ ha
  have cb := bs_card χ hb
  have dis : ∀ {a b : Fin n →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → (dict χ a).2 ≤ (dict χ b).1 → Disjoint (bs χ a) (bs χ b) := by
    intro a b ha hb h
    obtain ⟨a1, a2, a3⟩ := dict_internal χ ha
    obtain ⟨b1, b2, b3⟩ := dict_internal χ hb
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨t, ht, h1⟩ := mem_seg.mp hc
    obtain ⟨t', ht', h2⟩ := mem_seg.mp hc'
    have hz := tz_cases χ hn ha hb (by omega)
    have := zf_inj _ _ (h1.trans h2.symm) (by omega) (by omega)
    omega
  have nes : ∀ {a b : Fin n →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → dict χ a ≠ dict χ b → (dict χ a).1 ≤ (dict χ b).1 →
      (dict χ b).2 ≤ (dict χ a).2 → bs χ b ⊂ bs χ a := by
    intro a b ha hb hne h h'
    obtain ⟨a1, a2, a3⟩ := dict_internal χ ha
    obtain ⟨b1, b2, b3⟩ := dict_internal χ hb
    have ca := bs_card χ ha
    have cb := bs_card χ hb
    have hsub : bs χ b ⊆ bs χ a := by
      intro c hc
      obtain ⟨t, ht, h1⟩ := mem_seg.mp hc
      have hr : ∃ t' : ℕ, t' < (dict χ a).2 - (dict χ a).1 - 1 ∧
          (dict χ a).1 + tz χ a + (t' : ℤ) = (dict χ b).1 + tz χ b + t := by
        rcases le_total ((dict χ a).1 + (dict χ a).2) ((dict χ b).1 + (dict χ b).2) with hs | hs
        · rcases tz_cases χ hn ha hb hs with hz | ⟨hz, hz'⟩
          · exact ⟨(dict χ b).1 - (dict χ a).1 + t, by omega, by omega⟩
          · exact ⟨(dict χ b).1 - (dict χ a).1 + t - 1, by omega, by omega⟩
        · rcases tz_cases χ hn hb ha hs with hz | ⟨hz, hz'⟩
          · exact ⟨(dict χ b).1 - (dict χ a).1 + t, by omega, by omega⟩
          · exact ⟨(dict χ b).1 - (dict χ a).1 + t + 1, by omega, by omega⟩
      obtain ⟨t', ht', h2⟩ := hr
      exact mem_seg.mpr ⟨t', ht', by rw [h2, h1]⟩
    refine lt_of_le_of_ne hsub fun he => hne ?_
    have he' := congrArg Finset.card he
    exact Prod.ext (by omega) (by omega)
  unfold EarLimit.Cross at hx
  rcases (show (dict χ a).2 ≤ (dict χ b).1 ∨ (dict χ b).2 ≤ (dict χ a).1 ∨
      ((dict χ a).1 ≤ (dict χ b).1 ∧ (dict χ b).2 ≤ (dict χ a).2) ∨
      ((dict χ b).1 ≤ (dict χ a).1 ∧ (dict χ a).2 ≤ (dict χ b).2) by omega) with h | h | h | h
  · exact Or.inl ⟨h, dis ha hb h⟩
  · exact Or.inr (Or.inl ⟨h, (dis hb ha h).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2, nes ha hb hne h.1 h.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2, nes hb ha hne.symm h.1 h.2⟩))

end coords
end P4TR

namespace P4TR
open Finset F1 F16 DICTA
open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section
variable {n : ℕ} (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))) (χ : Bicolouring cs)

/-- the ends of a labelled diagonal -/
def arc {α : Type*} (x : LV α) : EarLimit.Edge := (x.1, x.2.1)

/-- the labelled diagonal of a vertex -/
noncomputable def La (v : CPFVtx (Fin n)) : LV (Fin (n + 1)) :=
  ((dict χ v.root).1, (dict χ v.root).2,
    Classical.epsilon fun A : Finset (Fin (n + 1)) => Rep (E v.pt) ((dict χ v.root).1, (dict χ v.root).2, A))

variable {cs}

theorem LD_iff {h : ℕ} (hh : 2 * h = n + 2) {x : LV (Fin (n + 1))} : x ∈ LD (Fin (n + 1)) 1 h ↔
    x.2.1 ≤ n + 2 ∧ x.2.1 = x.1 + x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ univ := by
  rw [mem_LD1 (by rw [Fintype.card_fin]; omega), Fintype.card_fin]

theorem LD_of {h : ℕ} (hh : 2 * h = n + 2) {x : LV (Fin (n + 1))} (h1 : x.2.1 ≤ n + 2)
    (h2 : x.2.1 = x.1 + x.2.2.card + 1) (h3 : 0 < x.2.2.card) (h4 : x.2.2.card ≤ n) : x ∈ LD (Fin (n + 1)) 1 h := by
  rw [LD_iff hh]
  refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
  · rw [h] at h3; simp at h3
  · rw [h, Finset.card_univ, Fintype.card_fin] at h4; omega

theorem LD_internal {h : ℕ} (hh : 2 * h = n + 2) {x : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h) :
    EarLimit.Internal (n + 2) (arc x) := by
  obtain ⟨h1, h2, h3, h4⟩ := (LD_iff hh).mp hx
  have h5 : 0 < x.2.2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h3)
  have h6 : x.2.2.card < n + 1 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h4)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  refine ⟨?_, h1, ?_⟩ <;> simp only [arc] <;> omega

theorem base_mem (hn : 0 < n) {h : ℕ} (hh : 2 * h = n + 2) {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (u : Equiv.Perm (Fin (n + 1))) :
    ((dict χ a).1, (dict χ a).2, (bs χ a).image u) ∈ LD (Fin (n + 1)) 1 h := by
  obtain ⟨h1, h2, h3⟩ := bs_card χ ha
  have h4 := (dict_internal χ ha).2.1
  have h5 : ((bs χ a).image u).card = (bs χ a).card := Finset.card_image_of_injective _ u.injective
  exact LD_of hh h4 (by simp only [h5]; exact h1) (by simp only [h5]; exact h3) (by simp only [h5]; exact h2)

variable (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (hn : 0 < n) (hev : Even n)

include hcs hn in
theorem Rep_base {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (u : Equiv.Perm (Fin (n + 1))) :
    Rep (E (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a))) ((dict χ a).1, (dict χ a).2, (bs χ a).image u) := by
  refine ⟨?_, ?_⟩
  · simp only [Finset.card_image_of_injective _ u.injective]; exact (bs_card χ ha).1
  · rcases E_xv χ hn ha with e | e
    · exact Or.inl ((E_act_ind cs hcs u _ _).1 e)
    · exact Or.inr ((E_act_ind cs hcs u _ _).2 e)

include hev in
theorem oddN : Odd (Fintype.card (Fin (n + 1))) := by rw [Fintype.card_fin]; exact hev.add_one

include hcs hn hev in
/-- the labelled diagonal of `(a, u x_a)` -/
theorem La_eq {h : ℕ} (hh : 2 * h = n + 2) {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (u : Equiv.Perm (Fin (n + 1))) :
    La cs χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
      ((dict χ a).1, (dict χ a).2, (bs χ a).image u) := by
  have h1 := Rep_base χ hcs hn ha u
  have h2 : Rep (E (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)))
      (La cs χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩) :=
    Classical.epsilon_spec (p := fun A : Finset (Fin (n + 1)) =>
      Rep (E (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a))) ((dict χ a).1, (dict χ a).2, A)) ⟨_, h1⟩
  have h3 := (LD_iff hh).mp (base_mem χ hn hh ha u)
  exact (Rep_unique (oddN hev) h1 h2 rfl rfl h3.2.2.1 h3.2.2.2).symm

include hcs hn hev in
theorem La_mem {h : ℕ} (hh : 2 * h = n + 2) {v : CPFVtx (Fin n)} (hv : v ∈ verts (cpf cs χ)) :
    La cs χ v ∈ LD (Fin (n + 1)) 1 h ∧ Rep (E v.pt) (La cs χ v) ∧ arc (La cs χ v) = dict χ v.root := by
  obtain ⟨ha, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
  obtain ⟨a, y⟩ := v
  simp only at ha hu; subst hu
  rw [La_eq χ hcs hn hev hh ha u]
  exact ⟨base_mem χ hn hh ha u, Rep_base χ hcs hn ha u, rfl⟩

/-! ### the iterated rotation -/

theorem rot_mem {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) {x : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h) :
    rotL^[k] x ∈ LD (Fin (n + 1)) 1 h := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact rotL_mem (by rw [Fintype.card_fin]; omega) ih

theorem rot_inj {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) {x y : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h)
    (hy : y ∈ LD (Fin (n + 1)) 1 h) (hxy : rotL^[k] x = rotL^[k] y) : x = y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hxy
    exact ih (rotL_inj (by rw [Fintype.card_fin]; omega) (rot_mem hh k hx) (rot_mem hh k hy) hxy)

theorem rot_CL {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) {x y : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h)
    (hy : y ∈ LD (Fin (n + 1)) 1 h) (hxy : CL x y) : CL (rotL^[k] x) (rotL^[k] y) := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact CL_rot (by rw [Fintype.card_fin]; omega) (rot_mem hh k hx) (rot_mem hh k hy) ih

theorem rot_Rep {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) {f : Fin (n + 1) → ℝ} {x : LV (Fin (n + 1))}
    (hx : x ∈ LD (Fin (n + 1)) 1 h) (hf : Rep f x) : Rep f (rotL^[k] x) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ((LD_iff hh).mp (rot_mem hh k hx)).1
    exact Rep_rot (by rw [Fintype.card_fin]; omega) ih (by rw [Fintype.card_fin]; omega)

/-- the vertex `v + k` -/
def pk (n k v : ℕ) : ℕ := (v + k) % (n + 3)

theorem pk_lt (n k v : ℕ) : pk n k v ≤ n + 2 := by
  have := Nat.mod_lt (v + k) (show 0 < n + 3 by omega); unfold pk; omega

theorem pk_succ (n k v : ℕ) : pk n (k + 1) v = if pk n k v + 1 ≤ n + 2 then pk n k v + 1 else 0 := by
  have h := pk_lt n k v
  have e : pk n (k + 1) v = (pk n k v + 1) % (n + 3) := by unfold pk; rw [Nat.mod_add_mod, add_assoc]
  rw [e]; split_ifs with h1
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show pk n k v + 1 = n + 3 by omega, Nat.mod_self]

theorem pk_eq {k v : ℕ} (hk : k ≤ n + 2) (hv : v ≤ n + 2) : pk n k v = if v + k ≤ n + 2 then v + k else v + k - (n + 3) := by
  unfold pk; split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem rot_arc {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) {x : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h) :
    arc (rotL^[k] x) = EarLimit.edge (pk n k x.1) (pk n k x.2.1) ∧ pk n k x.1 ≠ pk n k x.2.1 := by
  induction k with
  | zero =>
    obtain ⟨h1, h2, _, _⟩ := (LD_iff hh).mp hx
    have e1 : pk n 0 x.1 = x.1 := by rw [pk_eq (by omega) (by omega), if_pos (by omega)]; rfl
    have e2 : pk n 0 x.2.1 = x.2.1 := by rw [pk_eq (by omega) (by omega), if_pos (by omega)]; rfl
    rw [e1, e2]
    refine ⟨?_, by omega⟩
    simp only [Function.iterate_zero, id, arc, EarLimit.edge, Prod.mk.injEq]; omega
  | succ k ih =>
    obtain ⟨h1, h2, _, _⟩ := (LD_iff hh).mp (rot_mem hh k hx)
    rw [Function.iterate_succ_apply', pk_succ, pk_succ]
    have b1 := pk_lt n k x.1
    have b2 := pk_lt n k x.2.1
    obtain ⟨i1, i2⟩ := ih
    simp only [arc, EarLimit.edge, Prod.mk.injEq] at i1
    obtain ⟨j1, j2⟩ := i1
    generalize rotL^[k] x = y at *
    unfold rotL
    rw [Fintype.card_fin]
    constructor
    · by_cases c : y.2.1 + 1 ≤ n + 1 + 1
      · rw [if_pos c]; simp only [arc, EarLimit.edge, Prod.mk.injEq]
        split_ifs <;> omega
      · rw [if_neg c]; simp only [arc, EarLimit.edge, Prod.mk.injEq]
        split_ifs <;> omega
    · split_ifs <;> omega

theorem CL_not_cross {h : ℕ} (hh : 2 * h = n + 2) {x y : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h)
    (hy : y ∈ LD (Fin (n + 1)) 1 h) (hc : CL x y) : ¬ EarLimit.Cross (arc x) (arc y) := by
  obtain ⟨h1, h2, _, _⟩ := (LD_iff hh).mp hx
  obtain ⟨k1, k2, _, _⟩ := (LD_iff hh).mp hy
  unfold EarLimit.Cross arc
  rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨c1, c2, _⟩ | ⟨c1, c2, _⟩ <;> simp only <;> omega

theorem CL_arc_ne {h : ℕ} (hh : 2 * h = n + 2) {x y : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h)
    (hy : y ∈ LD (Fin (n + 1)) 1 h) (hc : CL x y) : arc x ≠ arc y := by
  obtain ⟨h1, h2, _, _⟩ := (LD_iff hh).mp hx
  obtain ⟨k1, k2, _, _⟩ := (LD_iff hh).mp hy
  intro he
  simp only [arc, Prod.mk.injEq] at he
  rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
  · omega
  · omega
  · have := Finset.card_lt_card c3; omega
  · have := Finset.card_lt_card c3; omega

theorem cross_step {h : ℕ} (hh : 2 * h = n + 2) {x y : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h)
    (hy : y ∈ LD (Fin (n + 1)) 1 h) (hc : EarLimit.Cross (arc x) (arc y)) : EarLimit.Cross (arc (rotL x)) (arc (rotL y)) := by
  obtain ⟨h1, h2, _, _⟩ := (LD_iff hh).mp hx
  obtain ⟨k1, k2, _, _⟩ := (LD_iff hh).mp hy
  unfold EarLimit.Cross arc at hc
  simp only at hc
  unfold rotL EarLimit.Cross arc
  rw [Fintype.card_fin]
  split_ifs <;> simp only <;> omega

theorem cross_iter {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) {x y : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h)
    (hy : y ∈ LD (Fin (n + 1)) 1 h) (hc : EarLimit.Cross (arc x) (arc y)) :
    EarLimit.Cross (arc (rotL^[k] x)) (arc (rotL^[k] y)) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact cross_step hh (rot_mem hh k hx) (rot_mem hh k hy) ih

theorem CL_two {h : ℕ} (hh : 2 * h = n + 2) {x y x' y' : LV (Fin (n + 1))} (hx : x ∈ LD (Fin (n + 1)) 1 h)
    (hy : y ∈ LD (Fin (n + 1)) 1 h) (hx' : x' ∈ LD (Fin (n + 1)) 1 h) (hy' : y' ∈ LD (Fin (n + 1)) 1 h)
    (ex : arc x = arc x') (ey : arc y = arc y') (h1 : CL x y) (h2 : CL x' y') :
    (x.2.2 ⊂ y.2.2 ∧ x'.2.2 ⊂ y'.2.2) ∨ (y.2.2 ⊂ x.2.2 ∧ y'.2.2 ⊂ x'.2.2) ∨
      (Disjoint x.2.2 y.2.2 ∧ Disjoint x'.2.2 y'.2.2) := by
  obtain ⟨a1, a2, _, _⟩ := (LD_iff hh).mp hx
  obtain ⟨b1, b2, _, _⟩ := (LD_iff hh).mp hy
  obtain ⟨c1, c2, _, _⟩ := (LD_iff hh).mp hx'
  obtain ⟨d1, d2, _, _⟩ := (LD_iff hh).mp hy'
  simp only [arc, Prod.mk.injEq] at ex ey
  rcases h1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
    rcases h2 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;>
    first
      | exact Or.inr (Or.inr ⟨p2, q2⟩)
      | exact Or.inr (Or.inl ⟨p3, q3⟩)
      | exact Or.inl ⟨p3, q3⟩
      | (exfalso; have := Finset.card_lt_card p3; have := Finset.card_lt_card q3; omega)
      | (exfalso; omega)

/-! ### the faces -/

include hcs hn hev in
theorem Th_inj {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) :
    Set.InjOn (fun v => rotL^[k] (La cs χ v)) (verts (cpf cs χ) : Set (CPFVtx (Fin n))) := by
  intro v hv v' hv' he
  have hv := Finset.mem_coe.mp hv; have hv' := Finset.mem_coe.mp hv'
  have h1 := rot_inj hh k (La_mem χ hcs hn hev hh hv).1 (La_mem χ hcs hn hev hh hv').1 he
  obtain ⟨ha, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
  obtain ⟨ha', u', hu'⟩ := (F44.Vert.mem_verts_cpf cs χ v').1 hv'
  obtain ⟨a, y⟩ := v; obtain ⟨a', y'⟩ := v'
  simp only at ha hu ha' hu'; subst hu; subst hu'
  rw [La_eq χ hcs hn hev hh ha u, La_eq χ hcs hn hev hh ha' u'] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨e1, e2, e3⟩ := h1
  have haa : a = a' := (dict_bijOn χ).injOn (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr ha') (Prod.ext e1 e2)
  subst haa
  congr 1
  apply E_inj
  rcases E_xv χ hn ha with e | e
  · rw [(E_act_ind cs hcs u _ _).1 e, (E_act_ind cs hcs u' _ _).1 e, e3]
  · rw [(E_act_ind cs hcs u _ _).2 e, (E_act_ind cs hcs u' _ _).2 e, e3]

include hcs hn hev in
theorem Th_image {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) :
    (verts (cpf cs χ)).image (fun v => rotL^[k] (La cs χ v)) = LD (Fin (n + 1)) 1 h := by
  have hsub : (LD (Fin (n + 1)) 1 h).image rotL^[k] = LD (Fin (n + 1)) 1 h := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact rot_mem hh k hx
    · rw [Finset.card_image_of_injOn]
      intro x hx y hy hxy; exact rot_inj hh k (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy) hxy
  have h0 : (verts (cpf cs χ)).image (La cs χ) = LD (Fin (n + 1)) 1 h := by
    ext x; rw [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (La_mem χ hcs hn hev hh hv).1
    · intro hx
      obtain ⟨a, ha, hax⟩ := (dict_bijOn χ).surjOn (LD_internal hh hx)
      have ha := Finset.mem_coe.mp ha
      obtain ⟨h1, h2, h3⟩ := bs_card χ ha
      have k2 := ((LD_iff hh).mp hx).2.1
      have e1 : (dict χ a).1 = x.1 := congrArg Prod.fst hax
      have e2 : (dict χ a).2 = x.2.1 := congrArg Prod.snd hax
      obtain ⟨τ, hτ, _⟩ := swap_sets _ (bs χ a) x.2.2 rfl (by omega)
      refine ⟨⟨a, F16.CoxeterSystem.geometricRepresentation cs τ (xv χ a)⟩, F44.Vert.mk_mem_verts cs χ ha τ, ?_⟩
      rw [La_eq χ hcs hn hev hh ha τ, hτ, e1, e2]
  have : (verts (cpf cs χ)).image (fun v => rotL^[k] (La cs χ v)) = ((verts (cpf cs χ)).image (La cs χ)).image rotL^[k] := by
    rw [Finset.image_image]; rfl
  rw [this, h0, hsub]

theorem CL_image (u : Equiv.Perm (Fin (n + 1))) {i j i' j' : ℕ} {A B : Finset (Fin (n + 1))}
    (h : CL (i, j, A) (i', j', B)) : CL (i, j, A.image u) (i', j', B.image u) := by
  have hs : ∀ {A B : Finset (Fin (n + 1))}, A ⊂ B → A.image u ⊂ B.image u := by
    intro A B hAB
    refine lt_of_le_of_ne (Finset.image_subset_image hAB.subset) fun he => ?_
    exact hAB.ne (Finset.image_injective u.injective he)
  rcases h with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · exact Or.inl ⟨c1, (Finset.disjoint_image u.injective).mpr c2⟩
  · exact Or.inr (Or.inl ⟨c1, (Finset.disjoint_image u.injective).mpr c2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c1, c2, hs c3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c1, c2, hs c3⟩))

include hcs hn hev in
/-- the faces of `CPF(A_n)` are the pairwise compatible sets of labelled diagonals -/
theorem face_iff {h : ℕ} (hh : 2 * h = n + 2) (k : ℕ) (f : Finset (CPFVtx (Fin n))) :
    f ∈ cpf cs χ ↔ f ⊆ verts (cpf cs χ) ∧ Clq CL (f.image fun v => rotL^[k] (La cs χ v)) := by
  constructor
  · intro hf
    obtain ⟨F, hF, u, hu⟩ := (F16.CpfApi.mem_cpf_iff cs χ f).1 hf
    obtain ⟨hFa, hFc⟩ := (F16.CpfApi.mem_gammaC_iff χ F).1 hF
    refine ⟨fun v hv => F44.Vert.mem_verts_of_mem_face cs χ hf hv, ?_⟩
    intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hy
    obtain ⟨a, ha, rfl⟩ := (hu v).1 hv
    obtain ⟨b, hb, rfl⟩ := (hu v').1 hv'
    have hab : a ≠ b := by rintro rfl; exact hxy rfl
    have hc := (compat_iff χ hn (hFa ha) (hFa hb)).1 (hFc a ha b hb hab)
    have hdn : dict χ a ≠ dict χ b := fun e =>
      hab ((dict_bijOn χ).injOn (Finset.mem_coe.mpr (hFa ha)) (Finset.mem_coe.mpr (hFa hb)) e)
    try simp only
    rw [La_eq χ hcs hn hev hh (hFa ha) u, La_eq χ hcs hn hev hh (hFa hb) u]
    exact rot_CL hh k (base_mem χ hn hh (hFa ha) u) (base_mem χ hn hh (hFa hb) u)
      (CL_image u (base_CL χ hn (hFa ha) (hFa hb) hdn hc.2))
  · rintro ⟨hf, hC⟩
    set Θ : CPFVtx (Fin n) → LV (Fin (n + 1)) := fun v => rotL^[k] (La cs χ v) with hΘ
    set Bk : CPFVtx (Fin n) → LV (Fin (n + 1)) := fun v =>
      rotL^[k] ((dict χ v.root).1, (dict χ v.root).2, (bs χ v.root).image (1 : Equiv.Perm (Fin (n + 1)))) with hBk
    have hroot : ∀ v ∈ f, v.root ∈ aPos cs := fun v hv => ((F44.Vert.mem_verts_cpf cs χ v).1 (hf hv)).1
    have mΘ : ∀ v ∈ f, Θ v ∈ LD (Fin (n + 1)) 1 h := fun v hv => rot_mem hh k (La_mem χ hcs hn hev hh (hf hv)).1
    have mB0 : ∀ v ∈ f, ((dict χ v.root).1, (dict χ v.root).2, (bs χ v.root).image (1 : Equiv.Perm (Fin (n + 1)))) ∈
        LD (Fin (n + 1)) 1 h := fun v hv => base_mem χ hn hh (hroot v hv) 1
    have mB : ∀ v ∈ f, Bk v ∈ LD (Fin (n + 1)) 1 h := fun v hv => rot_mem hh k (mB0 v hv)
    have ear : ∀ v ∈ f, arc (Bk v) = arc (Θ v) := by
      intro v hv
      have e := (La_mem χ hcs hn hev hh (hf hv)).2.2
      have e1 : (La cs χ v).1 = (dict χ v.root).1 := congrArg Prod.fst e
      have e2 : (La cs χ v).2.1 = (dict χ v.root).2 := congrArg Prod.snd e
      rw [hΘ, hBk]; simp only
      rw [(rot_arc hh k (mB0 v hv)).1, (rot_arc hh k (La_mem χ hcs hn hev hh (hf hv)).1).1, e1, e2]
    have hCL : ∀ v ∈ f, ∀ v' ∈ f, v ≠ v' → CL (Θ v) (Θ v') := by
      intro v hv v' hv' hne
      exact hC _ (mem_image_of_mem _ hv) _ (mem_image_of_mem _ hv')
        (fun e => hne (Th_inj χ hcs hn hev hh k (Finset.mem_coe.mpr (hf hv)) (Finset.mem_coe.mpr (hf hv')) e))
    have hdn : ∀ v ∈ f, ∀ v' ∈ f, v ≠ v' → dict χ v.root ≠ dict χ v'.root ∧
        ¬ EarLimit.Cross (dict χ v.root) (dict χ v'.root) := by
      intro v hv v' hv' hne
      have c := hCL v hv v' hv' hne
      constructor
      · intro e
        apply CL_arc_ne hh (mΘ v hv) (mΘ v' hv') c
        rw [← ear v hv, ← ear v' hv', hBk]; simp only
        rw [(rot_arc hh k (mB0 v hv)).1, (rot_arc hh k (mB0 v' hv')).1, e]
      · intro e
        apply CL_not_cross hh (mΘ v hv) (mΘ v' hv') c
        rw [← ear v hv, ← ear v' hv']
        exact cross_iter hh k (mB0 v hv) (mB0 v' hv') e
    have hBCL : ∀ v ∈ f, ∀ v' ∈ f, v ≠ v' → CL (Bk v) (Bk v') := by
      intro v hv v' hv' hne
      obtain ⟨d1, d2⟩ := hdn v hv v' hv' hne
      exact rot_CL hh k (mB0 v hv) (mB0 v' hv') (CL_image 1 (base_CL χ hn (hroot v hv) (hroot v' hv') d1 d2))
    obtain ⟨u, hu⟩ := laminar _ f rfl (fun v => (Bk v).2.2) (fun v => (Θ v).2.2)
      (by
        intro v hv
        have a1 := ((LD_iff hh).mp (mB v hv)).2.1
        have a2 := ((LD_iff hh).mp (mΘ v hv)).2.1
        have e := ear v hv
        simp only [arc, Prod.mk.injEq] at e; omega)
      (fun v hv v' hv' hne => CL_two hh (mB v hv) (mB v' hv') (mΘ v hv) (mΘ v' hv') (ear v hv) (ear v' hv')
        (hBCL v hv v' hv' hne) (hCL v hv v' hv' hne))
    have hpt : ∀ v ∈ f, F16.CoxeterSystem.geometricRepresentation cs u (xv χ v.root) = v.pt := by
      intro v hv
      obtain ⟨ha, u', hu'⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 (hf hv)
      have hR := rot_Rep hh k (mB0 v hv) (Rep_base χ hcs hn ha 1)
      rw [F16.Glue.geometricRepresentation_one_apply] at hR
      have hRv := rot_Rep hh k (La_mem χ hcs hn hev hh (hf hv)).1 (La_mem χ hcs hn hev hh (hf hv)).2.1
      have hw := ((LD_iff hh).mp (mΘ v hv)).2.2
      have e := ear v hv
      simp only [arc, Prod.mk.injEq] at e
      have hsz : ∀ t : Equiv.Perm (Fin (n + 1)), (Θ v).2.1 = (Θ v).1 + (((Bk v).2.2).image t).card + 1 := by
        intro t; rw [Finset.card_image_of_injective _ t.injective, ← e.1, ← e.2]; exact ((LD_iff hh).mp (mB v hv)).2.1
      have hset : ((Bk v).2.2).image u' = (Θ v).2.2 := by
        have : Rep (E v.pt) ((Θ v).1, (Θ v).2.1, ((Bk v).2.2).image u') := by
          refine ⟨hsz u', ?_⟩
          rw [hu']
          rcases hR.2 with r | r
          · exact Or.inl ((E_act_ind cs hcs u' _ _).1 r)
          · exact Or.inr ((E_act_ind cs hcs u' _ _).2 r)
        exact (congrArg (fun z : LV (Fin (n + 1)) => z.2.2)
          (Rep_unique (oddN hev) hRv this rfl rfl hw.1 hw.2)).symm
      apply E_inj
      rw [hu']
      rcases hR.2 with r | r
      · rw [(E_act_ind cs hcs u _ _).1 r, (E_act_ind cs hcs u' _ _).1 r]; congr 1; exact (hu v hv).trans hset.symm
      · rw [(E_act_ind cs hcs u _ _).2 r, (E_act_ind cs hcs u' _ _).2 r]; congr 2; exact (hu v hv).trans hset.symm
    refine (F16.CpfApi.mem_cpf_iff cs χ f).2 ⟨f.image CPFVtx.root, ?_, u, ?_⟩
    · refine (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩
      · intro a ha; obtain ⟨v, hv, rfl⟩ := mem_image.mp ha; exact hroot v hv
      · intro a ha b hb hab
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ha; obtain ⟨v', hv', rfl⟩ := mem_image.mp hb
        have hne : v ≠ v' := by rintro rfl; exact hab rfl
        exact (compat_iff χ hn (hroot v hv) (hroot v' hv')).2 ⟨hab, (hdn v hv v' hv' hne).2⟩
    · intro v
      constructor
      · intro hv; exact ⟨v.root, mem_image_of_mem _ hv, by rw [hpt v hv]⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
        rw [hpt v hv]; exact hv

/-! ### the map `F ∘ w` -/

include hn in
theorem mirror_arc {h : ℕ} (hh : 2 * h = n + 2) {s k : ℕ} (hs : (s = 0 ∧ k = h) ∨ (s = 1 ∧ k = n + 2) ∨ (s = n + 2 ∧ k = 0))
    {v : ℕ} (hv : v ≤ n + 2) : pk n k (refl n s v) = 2 * h - pk n k v := by
  have h1 : refl n s v ≤ n + 2 := refl_le
  rw [pk_eq (by omega) h1, pk_eq (by omega) hv, refl_eq (by omega) hv]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega

theorem gD_eq {h : ℕ} (w : Equiv.Perm (Fin (n + 1))) (x : LV (Fin (n + 1))) :
    gD w h x = (2 * h - x.2.1, 2 * h - x.1, x.2.2.image w) := by
  unfold gD; congr!

include hcs hn hev in
theorem Th_map {h : ℕ} (hh : 2 * h = n + 2) (F : Refl) (w : Equiv.Perm (Fin (n + 1))) :
    ∃ k : ℕ, ∀ v ∈ verts (cpf cs χ), Tmap χ F w v ∈ verts (cpf cs χ) ∧
      rotL^[k] (La cs χ (Tmap χ F w v)) = gD w h (rotL^[k] (La cs χ v)) := by
  obtain ⟨s, k, hs, hT⟩ : ∃ s k : ℕ, ((s = 0 ∧ k = h) ∨ (s = 1 ∧ k = n + 2) ∨ (s = n + 2 ∧ k = 0)) ∧
      ∀ v ∈ verts (cpf cs χ), Fx χ F v ∈ verts (cpf cs χ) ∧ dict χ (Fx χ F v).root = reflE n s (dict χ v.root) ∧
        ((Fx χ F v).pt = v.pt ∨ (Fx χ F v).pt = -v.pt) := by
    have hL := F44.OptApi.levelsL1_at cs (path_irreducible hn) χ
    cases F with
    | S =>
      have key : ∀ v ∈ verts (cpf cs χ), Sx χ v ∈ verts (cpf cs χ) ∧ ((Sx χ v).pt = v.pt ∨ (Sx χ v).pt = -v.pt) := by
        intro v hv
        have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
        refine ⟨F44.Vert.mk_mem_verts cs χ (F44.Bridge.sphi_mem_aPos cs χ ha) _, ?_⟩
        rw [F44.SLift.slift cs χ v hv]; simp only; split_ifs <;> simp
      by_cases hP : wp χ = 0
      · refine ⟨0, h, Or.inl ⟨rfl, rfl⟩, fun v hv => ⟨(key v hv).1, ?_, (key v hv).2⟩⟩
        have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
        have := dict_sphi χ hn ha; rw [if_pos hP] at this; exact this
      · refine ⟨1, n + 2, Or.inr (Or.inl ⟨rfl, rfl⟩), fun v hv => ⟨(key v hv).1, ?_, (key v hv).2⟩⟩
        have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
        have := dict_sphi χ hn ha; rw [if_neg hP] at this; exact this
    | SR =>
      have key : ∀ v ∈ verts (cpf cs χ), SRx χ v ∈ verts (cpf cs χ) ∧ ((SRx χ v).pt = v.pt ∨ (SRx χ v).pt = -v.pt) := by
        intro v hv
        have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
        have hR := (F44.Bridge.rphi_bijOn cs χ).mapsTo (Finset.mem_coe.2 ha)
        refine ⟨F44.Vert.mk_mem_verts cs χ (F44.Bridge.sphi_mem_aPos cs χ (Finset.mem_coe.1 hR)) _, ?_⟩
        rw [(F44.RLift.rlift cs χ hL v hv).2]; simp only; split_ifs <;> simp
      by_cases hP : wp χ = 0
      · refine ⟨n + 2, 0, Or.inr (Or.inr ⟨rfl, rfl⟩), fun v hv => ⟨(key v hv).1, ?_, (key v hv).2⟩⟩
        have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
        have := dict_srphi χ hn ha; rw [if_pos hP] at this; exact this
      · refine ⟨0, h, Or.inl ⟨rfl, rfl⟩, fun v hv => ⟨(key v hv).1, ?_, (key v hv).2⟩⟩
        have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
        have := dict_srphi χ hn ha; rw [if_neg hP] at this; exact this
  refine ⟨k, fun v hv => ?_⟩
  have hw : act cs w v ∈ verts (cpf cs χ) := F44.Vert.act_mem_verts cs χ w hv
  obtain ⟨t1, t2, t3⟩ := hT _ hw
  change Fx χ F (act cs w v) ∈ _ ∧ _
  refine ⟨t1, ?_⟩
  change rotL^[k] (La cs χ (Fx χ F (act cs w v))) = _
  obtain ⟨l1, l2, l3⟩ := La_mem χ hcs hn hev hh t1
  obtain ⟨m1, m2, m3⟩ := La_mem χ hcs hn hev hh hv
  have r1 := rot_Rep hh k l1 l2
  have r2 := rot_Rep hh k m1 m2
  have d1 := (LD_iff hh).mp (rot_mem hh k l1)
  have d2 := (LD_iff hh).mp (rot_mem hh k m1)
  have a1 := (rot_arc hh k l1).1
  have a2 := (rot_arc hh k m1).1
  have hdi := dict_internal χ ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  have e1 : (La cs χ v).1 = (dict χ v.root).1 := congrArg Prod.fst m3
  have e2 : (La cs χ v).2.1 = (dict χ v.root).2 := congrArg Prod.snd m3
  have hr : (act cs w v).root = v.root := rfl
  rw [hr] at t2
  have f0 : arc (La cs χ (Fx χ F (act cs w v))) = reflE n s (dict χ v.root) := l3.trans t2
  have hma := mirror_arc hn hh hs (v := (dict χ v.root).1) (by have := hdi.1; have := hdi.2.1; omega)
  have hmb := mirror_arc hn hh hs (v := (dict χ v.root).2) hdi.2.1
  have hf : arc (rotL^[k] (La cs χ (Fx χ F (act cs w v)))) =
      EarLimit.edge (pk n k (refl n s (dict χ v.root).1)) (pk n k (refl n s (dict χ v.root).2)) := by
    rw [a1]
    have g1 : (La cs χ (Fx χ F (act cs w v))).1 = (reflE n s (dict χ v.root)).1 := congrArg Prod.fst f0
    have g2 : (La cs χ (Fx χ F (act cs w v))).2.1 = (reflE n s (dict χ v.root)).2 := congrArg Prod.snd f0
    rw [g1, g2]
    unfold reflE EarLimit.edge
    simp only
    rcases le_total (refl n s (dict χ v.root).1) (refl n s (dict χ v.root).2) with q | q
    · rw [min_eq_left q, max_eq_right q]
    · rw [min_eq_right q, max_eq_left q, min_comm, max_comm]
  rw [e1, e2] at a2
  rw [hma, hmb] at hf
  have b1 := pk_lt n k (dict χ v.root).1
  have b2 := pk_lt n k (dict χ v.root).2
  simp only [arc, EarLimit.edge, Prod.mk.injEq] at hf a2
  have hrep : Rep (E (Fx χ F (act cs w v)).pt) (gD w h (rotL^[k] (La cs χ v))) := by
    have base : Rep (E (act cs w v).pt) (gD w h (rotL^[k] (La cs χ v))) := by
      rw [gD_eq]
      refine ⟨?_, ?_⟩
      · simp only [Finset.card_image_of_injective _ w.injective]; omega
      · change E (F16.CoxeterSystem.geometricRepresentation cs w v.pt) = _ ∨
          E (F16.CoxeterSystem.geometricRepresentation cs w v.pt) = _
        rcases r2.2 with r | r
        · exact Or.inl ((E_act_ind cs hcs w _ _).1 r)
        · exact Or.inr ((E_act_ind cs hcs w _ _).2 r)
    rcases t3 with t | t
    · rw [t]; exact base
    · rw [t, E_neg]; exact Rep_neg base
  refine Rep_unique (oddN hev) r1 hrep ?_ ?_ d1.2.2.1 d1.2.2.2
  · simp only [gD]; omega
  · simp only [gD]; omega

include hcs hn hev in
/-- the orbit sum of `F ∘ w` on `CPF(A_n)`, `n` even -/
theorem orbSum_cpf (F : Refl) (w : Equiv.Perm (Fin (n + 1))) :
    orbSum (cpf cs χ) (Tmap χ F w) =
      sz ((cycs w).filter (fun C => Odd C.card)).card *
        Φ 1 (n + 1) (∑ C ∈ (cycs w).filter (fun C => Odd C.card), C.card) ((cycs w).filter (fun C => Even C.card)).card := by
  obtain ⟨h, hh'⟩ := hev
  have hh : 2 * (h + 1) = n + 2 := by omega
  obtain ⟨k, hk⟩ := Th_map χ hcs hn ⟨h, hh'⟩ hh F w
  rw [orbSum_transport (C' := CL) (Y' := YD (Fin (n + 1)) 1 (h + 1)) (X := verts (cpf cs χ)) (X' := LD (Fin (n + 1)) 1 (h + 1))
    (fun v => rotL^[k] (La cs χ v)) (Th_inj χ hcs hn ⟨h, hh'⟩ hh k) (Th_image χ hcs hn ⟨h, hh'⟩ hh k)
    (face_iff χ hcs hn ⟨h, hh'⟩ hh k) (fun f => mem_YD) (Tmap χ F w) (gD w (h + 1)) hk]
  have hp := polygon_odd (h := h + 1) (σ := w) odd_one (oddN ⟨h, hh'⟩) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hp
  convert hp using 2

attribute [local instance high] Finset.decidableDforallFinset

/-- the reduced Euler characteristic of an orbit complex is minus its orbit sum -/
theorem rchi_orbit {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V) :
    ((LCTRE.rchi (orbitC Y T) : ℤ) : ℚ) = -orbSum Y T := by
  have hat : atoms Y T = atomsG Y T := by
    unfold atoms atomsG; ext s; simp only [mem_filter]
  unfold LCTRE.rchi orbitC orbSum
  rw [← hat, Finset.sum_neg_distrib, Int.cast_neg, neg_inj, Finset.sum_filter]
  push_cast
  symm
  refine Finset.sum_bij (fun A _ => A.map (AtomOf.emb V)) ?_ ?_ ?_ ?_
  · intro A hA; exact mem_powerset.mpr (Finset.map_subset_map.mpr (mem_powerset.mp hA))
  · intro A _ B _ h; exact Finset.map_injective _ h
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.subset_map_iff.mp (mem_powerset.mp hA)
    exact ⟨B, mem_powerset.mpr hB, rfl⟩
  · intro A _
    have : (A.map (AtomOf.emb V)).biUnion AtomOf.val = A.biUnion id := by
      ext x; simp [AtomOf.emb]; rfl
    rw [this, Finset.card_map]

end

/-! ### the theorem on `N_F(w)` -/

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `S_(n+1)` with a Coxeter system of type `A_n` and a colouring, as a factor of the project -/
noncomputable def QA {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (χ : Bicolouring cs) : F18.CoxFactor where
  B := Fin n
  M := CoxeterMatrix.A n
  G := Equiv.Perm (Fin (n + 1))
  cs := cs
  chi := χ
  irr := path_irreducible hn

/-- the number of cycles of `w` of odd length, fixed points included -/
noncomputable def oddNo {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) : ℕ := ((cycs w).filter (fun C => Odd C.card)).card
/-- the number of cycles of `w` of even length -/
noncomputable def evenNo {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) : ℕ := ((cycs w).filter (fun C => Even C.card)).card
/-- the number of letters in the cycles of odd length -/
noncomputable def oddSum {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) : ℕ := ∑ C ∈ (cycs w).filter (fun C => Odd C.card), C.card

theorem abs_sg (k : ℤ) : |LTJ.sg k| = 1 := by
  unfold LTJ.sg
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;> rw [h] <;> simp

/-- **N_F(w) in type `A_n`, `n` even.**  `N_F(w) = E_f` if `w` has no even cycle, and `E_f (b + 1) (n + 2)^(r - 1)` if it has `r ≥ 1`
even cycles; `f` = number of odd cycles, `b` = number of letters in them, `sec x + tan x = ∑ E_n x^n / n!`. -/
theorem NF_typeA_even {n : ℕ} (hn : 0 < n) (hev : Even n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (F : Refl) (w : Equiv.Perm (Fin (n + 1))) :
    SG3N.NF (QA hn cs χ) F w =
      zz (oddNo w) * (if evenNo w = 0 then 1 else ((oddSum w : ℚ) + 1) * ((n : ℚ) + 2) ^ (evenNo w - 1)) := by
  have h0 : 0 ≤ SG3N.NF (QA hn cs χ) F w := SG3N.unitProof_SG3N.2 (QA hn cs χ) F w
  rw [← abs_of_nonneg h0]
  have h1 : SG3N.NF (QA hn cs χ) F w = LTJ.sg (SG3N.rJ (QA hn cs χ) F w - 1) * ((LCTRE.rchi (Kfw cs χ F w) : ℤ) : ℚ) := rfl
  have h2 : Kfw cs χ F w = orbitC (cpf cs χ) (Tmap χ F w) := rfl
  rw [h1, abs_mul, abs_sg, one_mul, h2, rchi_orbit, abs_neg, orbSum_cpf χ hcs hn hev F w, abs_mul]
  have hz := (ZZ.zz_pos (oddNo w)).le
  congr 1
  · change |sz (oddNo w)| = _
    unfold sz; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hz]
  · change |Φ 1 (n + 1) (oddSum w) (evenNo w)| = _
    unfold Φ
    split_ifs with hr
    · exact abs_one
    · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      push_cast; ring

/-- `N_F(w) > 0` for every permutation of an odd number of letters -/
theorem NF_pos_typeA_even {n : ℕ} (hn : 0 < n) (hev : Even n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (F : Refl) (w : Equiv.Perm (Fin (n + 1))) :
    0 < SG3N.NF (QA hn cs χ) F w := by
  rw [NF_typeA_even hn hev cs hcs χ F w]
  have := ZZ.zz_pos (oddNo w)
  split_ifs <;> positivity

end P4TR
