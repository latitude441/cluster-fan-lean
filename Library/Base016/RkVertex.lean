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

namespace RkVertex

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

/-! ## Internal lemmas (the rank-one computation) -/

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `R` on a vertex `(a, y)`, unfolded. -/
theorem Rx_mk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    Rx χ (CPFVtx.mk a y) =
      CPFVtx.mk (Rphi χ a)
        (CoxeterSystem.geometricRepresentation cs (chooseU χ a y * kappa χ a) (xv χ (Rphi χ a))) :=
  rfl

/-- `S` on a vertex `(a, y)`, unfolded. -/
theorem Sx_mk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    Sx χ (CPFVtx.mk a y) =
      CPFVtx.mk (Sphi χ a)
        (CoxeterSystem.geometricRepresentation cs (chooseU χ a y * lam χ a) (xv χ (Sphi χ a))) :=
  rfl

theorem mem_lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 0 ↔ ∃ j, χ.colour j = false ∧ a = -simpleRoot j := by
  simp [lev]

theorem mem_lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 1 ↔ ∃ j, χ.colour j = true ∧ a = simpleRoot j := by
  simp [lev]

/-- `f_(n)` of the singleton face `{a}` when `a` lies in level `n`. -/
theorem lvlFactor_of_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) (n : ℕ)
    (h : a ∈ lev χ n) : lvlFactor χ a n = rootRefl cs a := by
  unfold lvlFactor
  rw [ite_eq_left h]

/-- `f_(n)` of the singleton face `{a}` when `a` is not in level `n`. -/
theorem lvlFactor_of_not_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ)
    (n : ℕ) (h : a ∉ lev χ n) : lvlFactor χ a n = 1 := by
  unfold lvlFactor
  rw [ite_eq_right h]

variable [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {i : B}

/-- Every node has the colour of `i` (rank one). -/
theorem colour_eq (hb : RkBase cs χ i) (j : B) : χ.colour j = χ.colour i := by
  rw [hb.uniq j]

/-- The chosen `u` does its job: `σ(chooseU χ a y) x_a = y` whenever `y = x_a` or `y = -x_a`
(witness `1`, resp. `s`, since `σ(s) = -id`). Uniqueness of `u` is not needed. -/
theorem chooseU_spec (hb : RkBase cs χ i) (a y : B →₀ ℝ) (hy : y = xv χ a ∨ y = -xv χ a) :
    CoxeterSystem.geometricRepresentation cs (chooseU χ a y) (xv χ a) = y := by
  have hex : ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) = y := by
    rcases hy with rfl | rfl
    · exact ⟨1, Glue.geometricRepresentation_one_apply cs _⟩
    · exact ⟨cs.simple i, hb.rep_simple _⟩
  exact Classical.epsilon_spec hex

/-- The two points over `α` are `± x_α`. -/
theorem pt_cases_pos (hb : RkBase cs χ i) {y : B →₀ ℝ}
    (hy : y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) :
    y = xv χ (simpleRoot i) ∨ y = -xv χ (simpleRoot i) := by
  rw [hb.xv_eq]
  exact hy

/-- The two points over `-α` are `± x_{-α}`. -/
theorem pt_cases_neg (hb : RkBase cs χ i) {y : B →₀ ℝ}
    (hy : y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) :
    y = xv χ (-simpleRoot i) ∨ y = -xv χ (-simpleRoot i) := by
  rw [hb.xv_eq, smul_neg, neg_neg]
  exact hy.symm

/-- Every root reflection is `s` (rank one: `t = w s w⁻¹` with `w ∈ {1, s}`). -/
theorem isRootReflection_eq (hb : RkBase cs χ i) {β : B →₀ ℝ} {t : W}
    (h : IsRootReflection cs β t) : t = cs.simple i := by
  obtain ⟨w, j, -, rfl⟩ := h
  rw [hb.uniq j]
  rcases hb.elems w with rfl | rfl
  · rw [one_mul, inv_one, mul_one]
  · exact mul_inv_cancel_right _ _

/-- `t_α = s`. -/
theorem rootRefl_pos (hb : RkBase cs χ i) : rootRefl cs (simpleRoot i) = cs.simple i := by
  have hex : ∃ t : W, IsRootReflection cs (simpleRoot i) t :=
    ⟨cs.simple i, 1, i, Glue.geometricRepresentation_one_apply cs _, by rw [one_mul, inv_one, mul_one]⟩
  exact isRootReflection_eq hb (Classical.epsilon_spec hex)

/-- `t_{-α} = s`. -/
theorem rootRefl_neg (hb : RkBase cs χ i) : rootRefl cs (-simpleRoot i) = cs.simple i := by
  have hex : ∃ t : W, IsRootReflection cs (-simpleRoot i) t :=
    ⟨cs.simple i, cs.simple i, i, hb.rep_simple _, (mul_inv_cancel_right _ _).symm⟩
  exact isRootReflection_eq hb (Classical.epsilon_spec hex)

/-- `κ_{a} = f_(0) f_(1)` (`h = 2`). -/
theorem kappa_eq (hb : RkBase cs χ i) (a : B →₀ ℝ) :
    kappa χ a = lvlFactor χ a 0 * lvlFactor χ a 1 := by
  unfold kappa
  rw [hb.order_eq, show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem not_mem_lev_zero_black (hb : RkBase cs χ i) (hc : χ.colour i = true) (a : B →₀ ℝ) :
    a ∉ lev χ 0 := by
  rw [mem_lev_zero]
  rintro ⟨j, hj, -⟩
  rw [colour_eq hb j, hc] at hj
  cases hj

omit [Finite W] in
theorem mem_lev_one_black (hc : χ.colour i = true) : simpleRoot i ∈ lev χ 1 := by
  rw [mem_lev_one]
  exact ⟨i, hc, rfl⟩

theorem neg_not_mem_lev_one (hb : RkBase cs χ i) : -simpleRoot i ∉ lev χ 1 := by
  rw [mem_lev_one]
  rintro ⟨j, -, hj⟩
  rw [hb.uniq j] at hj
  exact hb.root_ne hj.symm

theorem prod_false_black (hb : RkBase cs χ i) (hc : χ.colour i = true) : χ.prod false = 1 := by
  have h := hb.prod_other
  rw [hc] at h
  exact h

theorem kappa_black_pos (hb : RkBase cs χ i) (hc : χ.colour i = true) :
    kappa χ (simpleRoot i) = cs.simple i := by
  rw [kappa_eq hb, lvlFactor_of_not_mem χ _ 0 (not_mem_lev_zero_black hb hc _),
    lvlFactor_of_mem χ _ 1 (mem_lev_one_black hc), rootRefl_pos hb, one_mul]

theorem kappa_black_neg (hb : RkBase cs χ i) (hc : χ.colour i = true) :
    kappa χ (-simpleRoot i) = 1 := by
  rw [kappa_eq hb, lvlFactor_of_not_mem χ _ 0 (not_mem_lev_zero_black hb hc _),
    lvlFactor_of_not_mem χ _ 1 (neg_not_mem_lev_one hb), one_mul]

theorem lam_black (hb : RkBase cs χ i) (hc : χ.colour i = true) (a : B →₀ ℝ) : lam χ a = 1 := by
  unfold lam
  rw [lvlFactor_of_not_mem χ _ 0 (not_mem_lev_zero_black hb hc _), prod_false_black hb hc, one_mul]

theorem no_white_of_black (hb : RkBase cs χ i) (hc : χ.colour i = true) (a : B →₀ ℝ) :
    ¬ ∃ j, χ.colour j = false ∧ a = -simpleRoot j := by
  rintro ⟨j, hj, -⟩
  rw [colour_eq hb j, hc] at hj
  cases hj

theorem sphi_black_pos (hb : RkBase cs χ i) (hc : χ.colour i = true) :
    Sphi χ (simpleRoot i) = -simpleRoot i := by
  have h2 : ∃ j, χ.colour j = true ∧ (simpleRoot i = simpleRoot j ∨ simpleRoot i = -simpleRoot j) :=
    ⟨i, hc, Or.inl rfl⟩
  unfold Sphi
  rw [ite_eq_right (no_white_of_black hb hc _), ite_eq_left h2]

theorem sphi_black_neg (hb : RkBase cs χ i) (hc : χ.colour i = true) :
    Sphi χ (-simpleRoot i) = simpleRoot i := by
  have h2 : ∃ j, χ.colour j = true ∧ (-simpleRoot i = simpleRoot j ∨ -simpleRoot i = -simpleRoot j) :=
    ⟨i, hc, Or.inr rfl⟩
  unfold Sphi
  rw [ite_eq_right (no_white_of_black hb hc _), ite_eq_left h2, neg_neg]

theorem not_mem_lev_one_white (hb : RkBase cs χ i) (hc : χ.colour i = false) (a : B →₀ ℝ) :
    a ∉ lev χ 1 := by
  rw [mem_lev_one]
  rintro ⟨j, hj, -⟩
  rw [colour_eq hb j, hc] at hj
  cases hj

theorem pos_not_mem_lev_zero (hb : RkBase cs χ i) : simpleRoot i ∉ lev χ 0 := by
  rw [mem_lev_zero]
  rintro ⟨j, -, hj⟩
  rw [hb.uniq j] at hj
  exact hb.root_ne hj

omit [Finite W] in
theorem neg_mem_lev_zero_white (hc : χ.colour i = false) : -simpleRoot i ∈ lev χ 0 := by
  rw [mem_lev_zero]
  exact ⟨i, hc, rfl⟩

theorem prod_false_white (hb : RkBase cs χ i) (hc : χ.colour i = false) : χ.prod false = cs.simple i := by
  have h := hb.prod_colour
  rw [hc] at h
  exact h

theorem prod_true_white (hb : RkBase cs χ i) (hc : χ.colour i = false) : χ.prod true = 1 := by
  have h := hb.prod_other
  rw [hc] at h
  exact h

theorem kappa_white_pos (hb : RkBase cs χ i) (hc : χ.colour i = false) :
    kappa χ (simpleRoot i) = 1 := by
  rw [kappa_eq hb, lvlFactor_of_not_mem χ _ 0 (pos_not_mem_lev_zero hb),
    lvlFactor_of_not_mem χ _ 1 (not_mem_lev_one_white hb hc _), one_mul]

theorem kappa_white_neg (hb : RkBase cs χ i) (hc : χ.colour i = false) :
    kappa χ (-simpleRoot i) = cs.simple i := by
  rw [kappa_eq hb, lvlFactor_of_mem χ _ 0 (neg_mem_lev_zero_white hc),
    lvlFactor_of_not_mem χ _ 1 (not_mem_lev_one_white hb hc _), rootRefl_neg hb, mul_one]

theorem lam_white_pos (hb : RkBase cs χ i) (hc : χ.colour i = false) :
    lam χ (simpleRoot i) = cs.simple i := by
  unfold lam
  rw [lvlFactor_of_not_mem χ _ 0 (pos_not_mem_lev_zero hb), prod_false_white hb hc, one_mul]

theorem lam_white_neg (hb : RkBase cs χ i) (hc : χ.colour i = false) :
    lam χ (-simpleRoot i) = 1 := by
  unfold lam
  rw [lvlFactor_of_mem χ _ 0 (neg_mem_lev_zero_white hc), rootRefl_neg hb, prod_false_white hb hc,
    cs.simple_mul_simple_self]

theorem no_black_of_white (hb : RkBase cs χ i) (hc : χ.colour i = false) (a : B →₀ ℝ) :
    ¬ ∃ j, χ.colour j = true ∧ (a = simpleRoot j ∨ a = -simpleRoot j) := by
  rintro ⟨j, hj, -⟩
  rw [colour_eq hb j, hc] at hj
  cases hj

theorem sphi_white_pos (hb : RkBase cs χ i) (hc : χ.colour i = false) :
    Sphi χ (simpleRoot i) = simpleRoot i := by
  have h1 : ¬ ∃ j, χ.colour j = false ∧ simpleRoot i = -simpleRoot j := by
    rintro ⟨j, -, hj⟩
    rw [hb.uniq j] at hj
    exact hb.root_ne hj
  unfold Sphi
  rw [ite_eq_right h1, ite_eq_right (no_black_of_white hb hc _), prod_true_white hb hc,
    Glue.geometricRepresentation_one_apply]

omit [Finite W] in
theorem sphi_white_neg (hc : χ.colour i = false) :
    Sphi χ (-simpleRoot i) = -simpleRoot i := by
  have h1 : ∃ j, χ.colour j = false ∧ -simpleRoot i = -simpleRoot j := ⟨i, hc, rfl⟩
  unfold Sphi
  rw [ite_eq_left h1]

/-! ### The point parts `σ(u k) x_b`, `k ∈ {1, s}` -/

/-- `k = s`, `b = -a`: `σ(u s) x_{-a} = σ(u) x_a`. -/
theorem pt_s_neg (hb : RkBase cs χ i) (u : W) (a b : B →₀ ℝ) (hab : b = -a) :
    CoxeterSystem.geometricRepresentation cs (u * cs.simple i) (xv χ b) =
      CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
  subst hab
  rw [Glue.geometricRepresentation_mul_apply, hb.rep_simple, hb.xv_eq, hb.xv_eq, smul_neg, neg_neg]

/-- `k = 1`, `b = -a`: `σ(u) x_{-a} = -σ(u) x_a`. -/
theorem pt_one_neg (hb : RkBase cs χ i) (u : W) (a b : B →₀ ℝ) (hab : b = -a) :
    CoxeterSystem.geometricRepresentation cs (u * 1) (xv χ b) =
      -CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
  subst hab
  rw [mul_one, hb.xv_eq, hb.xv_eq, smul_neg, map_neg]

/-- `k = s`, `b = a`: `σ(u s) x_a = -σ(u) x_a`. -/
theorem pt_s_self (hb : RkBase cs χ i) (u : W) (a : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (u * cs.simple i) (xv χ a) =
      -CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
  rw [Glue.geometricRepresentation_mul_apply, hb.rep_simple, map_neg]

omit [Finite W] in
/-- `k = 1`, `b = a`. -/
theorem pt_one_self (u : W) (a : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (u * 1) (xv χ a) =
      CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
  rw [mul_one]

/-! ### The eight vertex equalities -/

theorem maps_black (hb : RkBase cs χ i) (hc : χ.colour i = true) (y : B →₀ ℝ)
    (hy : y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) :
    Rx χ (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) y ∧
      Rx χ (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) ∧
      Sx χ (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) (-y) ∧
      Sx χ (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) := by
  have hu1 := chooseU_spec hb (simpleRoot i) y (pt_cases_pos hb hy)
  have hu2 := chooseU_spec hb (-simpleRoot i) y (pt_cases_neg hb hy)
  have hRn : Rphi χ (-simpleRoot i) = -(-simpleRoot i) := by rw [hb.rphi_neg, neg_neg]
  have hSn : Sphi χ (-simpleRoot i) = -(-simpleRoot i) := by rw [sphi_black_neg hb hc, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Rx_mk, kappa_black_pos hb hc, pt_s_neg hb _ _ _ hb.rphi_pos, hu1, hb.rphi_pos]
  · rw [Rx_mk, kappa_black_neg hb hc, pt_one_neg hb _ _ _ hRn, hu2, hb.rphi_neg]
  · rw [Sx_mk, lam_black hb hc, pt_one_neg hb _ _ _ (sphi_black_pos hb hc), hu1, sphi_black_pos hb hc]
  · rw [Sx_mk, lam_black hb hc, pt_one_neg hb _ _ _ hSn, hu2, sphi_black_neg hb hc]

theorem maps_white (hb : RkBase cs χ i) (hc : χ.colour i = false) (y : B →₀ ℝ)
    (hy : y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) :
    Rx χ (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) (-y) ∧
      Rx χ (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (simpleRoot i) y ∧
      Sx χ (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) ∧
      Sx χ (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) y := by
  have hu1 := chooseU_spec hb (simpleRoot i) y (pt_cases_pos hb hy)
  have hu2 := chooseU_spec hb (-simpleRoot i) y (pt_cases_neg hb hy)
  have hRn : Rphi χ (-simpleRoot i) = -(-simpleRoot i) := by rw [hb.rphi_neg, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Rx_mk, kappa_white_pos hb hc, pt_one_neg hb _ _ _ hb.rphi_pos, hu1, hb.rphi_pos]
  · rw [Rx_mk, kappa_white_neg hb hc, pt_s_neg hb _ _ _ hRn, hu2, hb.rphi_neg]
  · rw [Sx_mk, lam_white_pos hb hc, sphi_white_pos hb hc, pt_s_self hb, hu1]
  · rw [Sx_mk, lam_white_neg hb hc, sphi_white_neg hc, pt_one_self, hu2]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rkMaps [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hb : RkBase cs χ i) : RkMaps cs χ i := by
  exact ⟨fun hc y hy => maps_black hb hc y hy, fun hc y hy => maps_white hb hc y hy⟩

end Exports

end RkVertex

end F16
