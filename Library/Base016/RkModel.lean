/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Glue
public import Library.Base016.RkFacts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F16

namespace RkModel

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `|B| = 1`: every index is `i`. -/
theorem uniq_of_card [Fintype B] (hB : Fintype.card B = 1) (i : B) : ∀ j : B, j = i := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hB
  intro j
  rw [hx j, hx i]

theorem elems_of_uniq (cs : CoxeterSystem M W) (i : B) (hu : ∀ j : B, j = i) (u : W) :
    u = 1 ∨ u = cs.simple i := by
  induction u using cs.simple_induction_left with
  | one => exact Or.inl rfl
  | mul_simple_left w j ih =>
    rw [hu j]
    rcases ih with rfl | rfl
    · right
      exact mul_one _
    · left
      exact cs.simple_mul_simple_self i

/-- `s ≠ 1` (its order is `2`). -/
theorem simple_ne_one' (cs : CoxeterSystem M W) (i : B) : cs.simple i ≠ 1 := by
  intro h
  have h2 := Glue.orderOf_simple cs i
  rw [h, orderOf_one] at h2
  exact absurd h2 (by decide)

/-- Every vector is a multiple of `α`. -/
theorem eq_smul_simpleRoot (i : B) (hu : ∀ j : B, j = i) (v : B →₀ ℝ) : v = (v i) • simpleRoot i := by
  ext j
  rw [hu j, Finsupp.smul_apply, Glue.simpleRoot_apply_self, smul_eq_mul, mul_one]

/-- `σ(s) = -id`. -/
theorem rep_simple_neg (cs : CoxeterSystem M W) (i : B) (hu : ∀ j : B, j = i) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v = -v := by
  have hB : CoxeterMatrix.geometricForm M (simpleRoot i) v = v i := by
    conv_lhs => rw [eq_smul_simpleRoot i hu v]
    rw [map_smul, Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
  rw [Glue.geometricRepresentation_simple_apply, hB]
  ext j
  rw [hu j]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.neg_apply, Glue.simpleRoot_apply_self,
    smul_eq_mul]
  ring

theorem simpleRoot_ne_neg (i : B) : simpleRoot i ≠ -simpleRoot i := by
  intro h
  have h0 := congrArg (fun f : B →₀ ℝ => f i) h
  simp only [Finsupp.neg_apply, Glue.simpleRoot_apply_self] at h0
  norm_num at h0

/-- `h₀ ≠ -h₀`. -/
theorem half_ne_neg (i : B) : (1 / 2 : ℝ) • simpleRoot i ≠ -((1 / 2 : ℝ) • simpleRoot i) := by
  intro h
  have h0 := congrArg (fun f : B →₀ ℝ => f i) h
  simp only [Finsupp.neg_apply, Finsupp.smul_apply, Glue.simpleRoot_apply_self, smul_eq_mul] at h0
  norm_num at h0

theorem bic_prod_eq' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (s : Finset B)
    (hs : Finset.univ.filter (fun i => χ.colour i = b) = s) (comm) :
    χ.prod b = s.noncommProd cs.simple comm := by
  unfold Bicolouring.prod
  exact Finset.noncommProd_congr hs (fun _ _ => rfl) _

/-- The class product of the colour of `i` is `s`. -/
theorem prod_colour' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) : χ.prod (χ.colour i) = cs.simple i :=
  (bic_prod_eq' χ (χ.colour i) {i} (by
      ext j
      rw [hu j]
      simp) _).trans
    (Finset.noncommProd_singleton _ _)

/-- The class product of the other colour is `1`. -/
theorem prod_other' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) : χ.prod (!χ.colour i) = 1 :=
  (bic_prod_eq' χ (!χ.colour i) ∅ (by
      ext j
      rw [hu j]
      simp) (by simp)).trans
    (Finset.noncommProd_empty _ _)

/-- `c = c_b c_w = s` (both colourings). -/
theorem cox_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) : χ.prod true * χ.prod false = cs.simple i := by
  have h1 := prod_colour' cs χ i hu
  have h2 := prod_other' cs χ i hu
  cases hc : χ.colour i with
  | false =>
    rw [hc] at h1 h2
    have h2' : χ.prod true = 1 := h2
    rw [h1, h2', one_mul]
  | true =>
    rw [hc] at h1 h2
    have h2' : χ.prod false = 1 := h2
    rw [h1, h2', mul_one]

theorem order_eq' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) : χ.order = 2 := by
  unfold Bicolouring.order
  rw [cox_eq cs χ i hu]
  exact Glue.orderOf_simple cs i

/-- `σ(c) = -id`. -/
theorem rep_cox [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = -x := by
  rw [cox_eq cs χ i hu]
  exact rep_simple_neg cs i hu x

/-- `x_a = a / 2` for every `a` (`1 - σ(c) = 2`). -/
theorem xv_eq' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) (a : B →₀ ℝ) : xv χ a = (1 / 2 : ℝ) • a := by
  have hspec : xv χ a -
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
    Classical.epsilon_spec (p := fun x : B →₀ ℝ =>
        x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a)
      ⟨(1 / 2 : ℝ) • a, by
        show (1 / 2 : ℝ) • a -
            CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) ((1 / 2 : ℝ) • a) = a
        rw [rep_cox cs χ i hu, sub_neg_eq_add, ← add_smul]
        norm_num⟩
  rw [rep_cox cs χ i hu, sub_neg_eq_add] at hspec
  calc xv χ a = (1 / 2 : ℝ) • (xv χ a + xv χ a) := by
        rw [← two_smul ℝ, smul_smul]
        norm_num
    _ = (1 / 2 : ℝ) • a := by rw [hspec]

/-- `R(α) = -α` (both colourings). -/
theorem rphi_pos' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) : Rphi χ (simpleRoot i) = -simpleRoot i := by
  unfold Rphi
  cases hc : χ.colour i with
  | false =>
    rw [ite_eq_left ⟨i, hc, rfl⟩]
  | true =>
    rw [ite_eq_right, ite_eq_right]
    · rw [cox_eq cs χ i hu, Glue.geometricRepresentation_simple_simpleRoot]
    · rintro ⟨j, _, h⟩
      rw [hu j] at h
      exact simpleRoot_ne_neg i h
    · rintro ⟨j, hj, _⟩
      rw [hu j, hc] at hj
      exact absurd hj (by decide)

/-- `R(-α) = α` (both colourings). -/
theorem rphi_neg' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) : Rphi χ (-simpleRoot i) = simpleRoot i := by
  unfold Rphi
  cases hc : χ.colour i with
  | false =>
    rw [ite_eq_right, ite_eq_right]
    · rw [cox_eq cs χ i hu, map_neg, Glue.geometricRepresentation_simple_simpleRoot, neg_neg]
    · rintro ⟨j, hj, _⟩
      rw [hu j, hc] at hj
      exact absurd hj (by decide)
    · rintro ⟨j, _, h⟩
      rw [hu j] at h
      exact simpleRoot_ne_neg i h.symm
  | true =>
    rw [ite_eq_right, ite_eq_left ⟨i, hc, rfl⟩, neg_neg]
    rintro ⟨j, hj, _⟩
    rw [hu j, hc] at hj
    exact absurd hj (by decide)

/-- The basics, field by field. -/
theorem base [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hB : Fintype.card B = 1) (i : B) : RkBase cs χ i where
  uniq := uniq_of_card hB i
  elems := elems_of_uniq cs i (uniq_of_card hB i)
  simple_ne_one := simple_ne_one' cs i
  rep_simple := rep_simple_neg cs i (uniq_of_card hB i)
  root_ne := simpleRoot_ne_neg i
  half_ne := half_ne_neg i
  prod_colour := prod_colour' cs χ i (uniq_of_card hB i)
  prod_other := prod_other' cs χ i (uniq_of_card hB i)
  order_eq := order_eq' cs χ i (uniq_of_card hB i)
  xv_eq := xv_eq' cs χ i (uniq_of_card hB i)
  rphi_pos := rphi_pos' cs χ i (uniq_of_card hB i)
  rphi_neg := rphi_neg' cs χ i (uniq_of_card hB i)

/-- Every root `σ(w) α_j` is `α` or `-α`. -/
theorem root_eq (cs : CoxeterSystem M W) (i : B) (hu : ∀ j : B, j = i) (w : W) (j : B) :
    CoxeterSystem.geometricRepresentation cs w (simpleRoot j) = simpleRoot i ∨
      CoxeterSystem.geometricRepresentation cs w (simpleRoot j) = -simpleRoot i := by
  rw [hu j]
  rcases elems_of_uniq cs i hu w with rfl | rfl
  · left
    exact Glue.geometricRepresentation_one_apply cs _
  · right
    exact rep_simple_neg cs i hu _

/-- `α` is nonnegative. -/
theorem nonneg_simpleRoot (i : B) (hu : ∀ j : B, j = i) : IsNonneg (simpleRoot i : B →₀ ℝ) := by
  unfold IsNonneg
  intro j
  rw [hu j, Glue.simpleRoot_apply_self]
  norm_num

/-- `-α` is not nonnegative. -/
theorem not_nonneg_neg (i : B) : ¬ IsNonneg (-simpleRoot i : B →₀ ℝ) := by
  unfold IsNonneg
  intro h
  have h0 := h i
  rw [Finsupp.neg_apply, Glue.simpleRoot_apply_self] at h0
  norm_num at h0

/-- (1) `Φ_{≥-1} = {α, -α}`. -/
theorem mem_aPos_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) (hu : ∀ j : B, j = i)
    (a : B →₀ ℝ) : a ∈ aPos cs ↔ a = simpleRoot i ∨ a = -simpleRoot i := by
  unfold aPos
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨p, hp⟩, hnn⟩ | ⟨j, hj⟩)
    · rcases root_eq cs i hu p.1 p.2 with h | h
      · left
        rw [← hp, h]
      · exfalso
        rw [← hp, h] at hnn
        exact not_nonneg_neg i hnn
    · right
      rw [← hj, hu j]
  · rintro (rfl | rfl)
    · left
      exact ⟨⟨(1, i), Glue.geometricRepresentation_one_apply cs _⟩, nonneg_simpleRoot i hu⟩
    · right
      exact ⟨i, rfl⟩

/-- The `R`-iterates of `±α` stay in `{α, -α}`. -/
theorem iter_mem [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) (k : ℕ) (a : B →₀ ℝ) (ha : a = simpleRoot i ∨ a = -simpleRoot i) :
    (Rphi χ)^[k] a = simpleRoot i ∨ (Rphi χ)^[k] a = -simpleRoot i := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h, rphi_pos' cs χ i hu]
      right
      rfl
    · rw [h, rphi_neg' cs χ i hu]
      left
      rfl

/-- Nothing is compatible with `±α`: the coefficient at `i` of every `R`-iterate of `±α` is `±1 ≠ 0`. -/
theorem not_compat [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) (a b : B →₀ ℝ) (hb : b = simpleRoot i ∨ b = -simpleRoot i) :
    ¬ Compat χ a b := by
  rintro ⟨k, j, -, hk⟩
  rw [hu j] at hk
  rcases iter_mem cs χ i hu k b hb with h | h
  · rw [h, Glue.simpleRoot_apply_self] at hk
    norm_num at hk
  · rw [h, Finsupp.neg_apply, Glue.simpleRoot_apply_self] at hk
    norm_num at hk

/-- (2) `Γ = {∅, {α}, {-α}}`. -/
theorem mem_gammaC_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f = ∅ ∨ f = {simpleRoot i} ∨ f = {-simpleRoot i} := by
  unfold gammaC
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hcomp⟩
    have hmem : ∀ x ∈ f, x = simpleRoot i ∨ x = -simpleRoot i := fun x hx =>
      (mem_aPos_iff cs i hu x).1 (hsub hx)
    by_cases hα : simpleRoot i ∈ f
    · by_cases hβ : -simpleRoot i ∈ f
      · exfalso
        exact not_compat cs χ i hu (simpleRoot i) (-simpleRoot i) (Or.inr rfl)
          (hcomp _ hα _ hβ (simpleRoot_ne_neg i))
      · right
        left
        ext x
        rw [Finset.mem_singleton]
        constructor
        · intro hx
          rcases hmem x hx with h | h
          · exact h
          · rw [h] at hx
            exact absurd hx hβ
        · rintro rfl
          exact hα
    · by_cases hβ : -simpleRoot i ∈ f
      · right
        right
        ext x
        rw [Finset.mem_singleton]
        constructor
        · intro hx
          rcases hmem x hx with h | h
          · rw [h] at hx
            exact absurd hx hα
          · exact h
        · rintro rfl
          exact hβ
      · left
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        rcases hmem x hx with h | h
        · rw [h] at hx
          exact hα hx
        · rw [h] at hx
          exact hβ hx
  · rintro (rfl | rfl | rfl)
    · refine ⟨Finset.empty_subset _, ?_⟩
      intro a ha
      exact absurd ha (Finset.notMem_empty a)
    · refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx, mem_aPos_iff cs i hu]
        left
        rfl
      · intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
    · refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx, mem_aPos_iff cs i hu]
        right
        rfl
      · intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab

/-- `∅` and the four singletons `{(±α, ±h₀)}`. -/
theorem mem_cpf_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hu : ∀ j : B, j = i) (s : Finset (CPFVtx B)) : s ∈ cpf cs χ ↔
    s = ∅ ∨ s = {CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)} ∨
      s = {CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))} ∨
      s = {CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)} ∨
      s = {CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))} := by
  have hx1 : xv χ (simpleRoot i) = (1 / 2 : ℝ) • simpleRoot i := xv_eq' cs χ i hu (simpleRoot i)
  have hx2 : xv χ (-simpleRoot i) = -((1 / 2 : ℝ) • simpleRoot i) := by
    rw [xv_eq' cs χ i hu, smul_neg]
  have hσ1 : ∀ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs 1 y = y :=
    Glue.geometricRepresentation_one_apply cs
  have hσs : ∀ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (cs.simple i) y = -y :=
    rep_simple_neg cs i hu
  unfold cpf
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, w, hf, rfl⟩
    rcases (mem_gammaC_iff cs χ i hu f).1 hf with rfl | rfl | rfl
    · left
      exact Finset.image_empty _
    · rcases elems_of_uniq cs i hu w with rfl | rfl
      · right; left
        simp only [Finset.image_singleton, hx1, hσ1]
      · right; right; left
        simp only [Finset.image_singleton, hx1, hσs]
    · rcases elems_of_uniq cs i hu w with rfl | rfl
      · right; right; right; right
        simp only [Finset.image_singleton, hx2, hσ1]
      · right; right; right; left
        simp only [Finset.image_singleton, hx2, hσs, neg_neg]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨∅, 1, (mem_gammaC_iff cs χ i hu ∅).2 (Or.inl rfl), Finset.image_empty _⟩
    · refine ⟨{simpleRoot i}, 1, (mem_gammaC_iff cs χ i hu _).2 (Or.inr (Or.inl rfl)), ?_⟩
      simp only [Finset.image_singleton, hx1, hσ1]
    · refine ⟨{simpleRoot i}, cs.simple i, (mem_gammaC_iff cs χ i hu _).2 (Or.inr (Or.inl rfl)), ?_⟩
      simp only [Finset.image_singleton, hx1, hσs]
    · refine ⟨{-simpleRoot i}, cs.simple i, (mem_gammaC_iff cs χ i hu _).2 (Or.inr (Or.inr rfl)), ?_⟩
      simp only [Finset.image_singleton, hx2, hσs, neg_neg]
    · refine ⟨{-simpleRoot i}, 1, (mem_gammaC_iff cs χ i hu _).2 (Or.inr (Or.inr rfl)), ?_⟩
      simp only [Finset.image_singleton, hx2, hσ1]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rkBase [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hB : Fintype.card B = 1) (i : B) : RkBase cs χ i := by
  exact base cs χ hB i

theorem rkCpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hB : Fintype.card B = 1) (i : B) : RkCpf cs χ i := by
  exact ⟨mem_cpf_iff cs χ i (uniq_of_card hB i)⟩

end Exports

end RkModel

end F16
