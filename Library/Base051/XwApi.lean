/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base051.Coweight
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace XwApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Aux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "GR" => F16.CoxeterSystem.geometricRepresentation

theorem prod_sq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) b

theorem gr_sq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    GR cs (χ.prod b) (GR cs (χ.prod b) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, prod_sq, F16.Glue.geometricRepresentation_one_apply]

theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    GR cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 χ) b v

/-- `σ(c_b) α_i = -α_i` for `i` of colour `b`. -/
theorem prod_simpleRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (b : Bool)
    (hi : χ.colour i = b) : GR cs (χ.prod b) (simpleRoot i) = -simpleRoot i := by
  classical
  rw [prod_apply, Finset.sum_eq_single i]
  · rw [F16.Glue.geometricForm_simpleRoot_self]
    module
  · intro k hk hki
    rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hki
      ((Finset.mem_filter.mp hk).2.trans hi.symm)]
    simp
  · intro hn
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hn

theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - GR cs (χ.prod true * χ.prod false) y = a := by
  constructor
  · rintro rfl
    exact (F16.one_sub_cox_bijective cs χ).2 a
  · intro h
    apply (F16.one_sub_cox_bijective cs χ).1.1
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [(F16.one_sub_cox_bijective cs χ).2 a, h]

theorem xv_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (-a) = -xv χ a := by
  rw [xv_eq_iff]
  have h := (F16.one_sub_cox_bijective cs χ).2 a
  set x := xv χ a
  rw [map_neg, neg_sub_neg, ← h, neg_sub]

/-- (a) of XW. -/
theorem part_a [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (GR cs (χ.prod true) a) = -(GR cs (χ.prod false) (xv χ a)) := by
  rw [xv_eq_iff]
  have h := (F16.one_sub_cox_bijective cs χ).2 a
  set x := xv χ a
  rw [← h]
  simp only [map_neg, map_sub, F16.Glue.geometricRepresentation_mul_apply, gr_sq]
  abel

/-- (b) of XW. -/
theorem part_b [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (GR cs (χ.prod false) a) =
      -(GR cs (χ.prod false * χ.prod true * χ.prod false) (xv χ a)) := by
  rw [xv_eq_iff]
  have h := (F16.one_sub_cox_bijective cs χ).2 a
  set x := xv χ a
  rw [← h]
  simp only [map_neg, map_sub, F16.Glue.geometricRepresentation_mul_apply, gr_sq]
  abel

theorem xv_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (GR cs (χ.prod true * χ.prod false) a) = GR cs (χ.prod true * χ.prod false) (xv χ a) := by
  rw [xv_eq_iff]
  have h := (F16.one_sub_cox_bijective cs χ).2 a
  set x := xv χ a
  rw [← h, map_sub]

theorem form_nondeg [Finite W] (cs : CoxeterSystem M W) (d : B →₀ ℝ)
    (h : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) d = 0) : d = 0 := by
  by_contra hd
  have hpos := F16.Glue.geometricForm_pos cs d hd
  have key : ∀ u : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M u d = 0 := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
    | single j r =>
      have : Finsupp.single j r = r • simpleRoot j := by simp [simpleRoot]
      rw [this, map_smul, LinearMap.smul_apply, h j, smul_zero]
  rw [key d] at hpos
  exact lt_irrefl _ hpos

theorem eq_of_form_eq [Finite W] (cs : CoxeterSystem M W) (u v : B →₀ ℝ)
    (h : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) u =
      F16.CoxeterMatrix.geometricForm M (simpleRoot j) v) : u = v := by
  have := form_nondeg cs (u - v) (fun j => by rw [map_sub, h j, sub_self])
  exact sub_eq_zero.mp this

open Classical in
theorem negRoot_apply (i j : B) : (-simpleRoot i) j = if j = i then -1 else 0 := by
  by_cases h : j = i
  · subst h; simp [simpleRoot]
  · simp [simpleRoot, Finsupp.single_apply, Ne.symm h, h]

/-- For `i` black, `x_{-α_i}` is fixed by `c_w`. -/
theorem xblack [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = true) :
    GR cs (χ.prod false) (xv χ (-simpleRoot i)) = xv χ (-simpleRoot i) := by
  have h1 := part_a cs χ (-simpleRoot i)
  have hs : GR cs (χ.prod true) (-simpleRoot i) = simpleRoot i := by
    rw [map_neg, prod_simpleRoot cs χ i true hi, neg_neg]
  rw [hs] at h1
  have h2 : xv χ (simpleRoot i) = -xv χ (-simpleRoot i) := by rw [← xv_neg cs χ, neg_neg]
  rw [h2] at h1
  exact (neg_inj.mp h1).symm

open Classical in
/-- (c) of XW. -/
theorem part_c [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : B)
    (hi : χ.colour i = true) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (-simpleRoot i)) =
      if j = i then -1 / 2 else 0 := by
  have hF := F44.form_xv cs χ (-simpleRoot i)
  have hx := xblack cs χ i hi
  have hneg := negRoot_apply i j
  cases hj : χ.colour j
  · have hji : j ≠ i := by
      rintro rfl
      rw [hi] at hj
      exact absurd hj (by decide)
    rw [hF.1 j hj, hneg, if_neg hji, if_neg hji]
    simp
  · have h2 := hF.2 j hj
    have key : F16.CoxeterMatrix.geometricForm M (GR cs (χ.prod false) (simpleRoot j))
        (xv χ (-simpleRoot i)) = F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (-simpleRoot i)) := by
      calc F16.CoxeterMatrix.geometricForm M (GR cs (χ.prod false) (simpleRoot j)) (xv χ (-simpleRoot i))
          = F16.CoxeterMatrix.geometricForm M (GR cs (χ.prod false) (simpleRoot j))
              (GR cs (χ.prod false) (xv χ (-simpleRoot i))) := by rw [hx]
        _ = _ := F16.Glue.geometricForm_geometricRepresentation cs _ _ _
    rw [← key, h2, hneg]
    split_ifs <;> simp

open Classical in
/-- (d) of XW. -/
theorem part_d [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : B)
    (hi : χ.colour i = false) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot j) (GR cs (χ.prod false) (xv χ (-simpleRoot i))) =
      if j = i then 1 / 2 else 0 := by
  have hF := F44.form_xv cs χ (-simpleRoot i)
  have hneg := negRoot_apply i j
  have key : ∀ u : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (GR cs (χ.prod false) u) =
      F16.CoxeterMatrix.geometricForm M (GR cs (χ.prod false) (simpleRoot j)) u := by
    intro u
    calc F16.CoxeterMatrix.geometricForm M (simpleRoot j) (GR cs (χ.prod false) u)
        = F16.CoxeterMatrix.geometricForm M (GR cs (χ.prod false) (simpleRoot j))
            (GR cs (χ.prod false) (GR cs (χ.prod false) u)) :=
          (F16.Glue.geometricForm_geometricRepresentation cs _ _ _).symm
      _ = _ := by rw [gr_sq]
  rw [key]
  cases hj : χ.colour j
  · have hs := prod_simpleRoot cs χ j false hj
    rw [hs]
    simp only [map_neg, LinearMap.neg_apply]
    rw [hF.1 j hj, hneg]
    by_cases hji : j = i
    · simp [hji] <;> norm_num
    · simp [hji]
  · have hji : j ≠ i := by
      rintro rfl
      rw [hi] at hj
      exact absurd hj (by decide)
    rw [hF.2 j hj, hneg, if_neg hji, if_neg hji]
    simp

theorem exists_conj (cs : CoxeterSystem M W) (x y : B →₀ ℝ) (g : W) (ε : ℝ) (hε : ε ≠ 0)
    (hy : y = ε • GR cs g x) :
    ∃ q : W, ∀ w : W, GR cs w y = y ↔ GR cs (q⁻¹ * w * q) x = x := by
  refine ⟨g, fun w => ?_⟩
  have h1 : GR cs w y = y ↔ GR cs (w * g) x = GR cs g x := by
    rw [hy, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, smul_right_inj hε]
  have h2 : GR cs (g⁻¹ * w * g) x = GR cs g⁻¹ (GR cs (w * g) x) := by
    rw [mul_assoc]
    exact F16.Glue.geometricRepresentation_mul_apply cs g⁻¹ (w * g) x
  rw [h1, h2]
  constructor
  · intro h
    rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
  · intro h
    calc GR cs (w * g) x = GR cs g (GR cs g⁻¹ (GR cs (w * g) x)) :=
          (F16.Glue.geometricRepresentation_apply_inv_apply cs g _).symm
      _ = GR cs g x := by rw [h]

open Classical in
/-- (e) of XW. -/
theorem part_e [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (w : W) :
    GR cs w (xv χ (-simpleRoot i)) = xv χ (-simpleRoot i) ↔
      (if χ.colour i then w else χ.prod false * w * χ.prod false) ∈ F16.parabolic cs {i}ᶜ := by
  obtain ⟨ω, hω⟩ := Coweight.exists_coweights (B := B) cs
  have hst := (Coweight.stab_coweight cs ω hω i).1
  by_cases hc : χ.colour i = true
  · rw [if_pos hc]
    have hx : xv χ (-simpleRoot i) = (-1 / 2 : ℝ) • ω i := by
      apply eq_of_form_eq cs
      intro j
      rw [part_c cs χ i j hc, map_smul, hω, smul_eq_mul]
      split_ifs <;> simp
    rw [hx, map_smul, smul_right_inj (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    exact hst w
  · have hc' : χ.colour i = false := by simpa using hc
    rw [if_neg hc]
    have hy : GR cs (χ.prod false) (xv χ (-simpleRoot i)) = (1 / 2 : ℝ) • ω i := by
      apply eq_of_form_eq cs
      intro j
      rw [part_d cs χ i j hc', map_smul, hω, smul_eq_mul]
      split_ifs <;> simp
    have hx : xv χ (-simpleRoot i) = (1 / 2 : ℝ) • GR cs (χ.prod false) (ω i) := by
      rw [← gr_sq cs χ false (xv χ (-simpleRoot i)), hy, map_smul]
    rw [hx, map_smul, smul_right_inj (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    refine Iff.trans ?_ (hst _)
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
    constructor
    · intro h
      rw [h, gr_sq]
    · intro h
      apply F16.Glue.geometricRepresentation_apply_injective cs (χ.prod false)
      rw [h, gr_sq]

open Classical in
theorem sphi_cases [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = a ∨ Sphi χ a = -a ∨ Sphi χ a = GR cs (χ.prod true) a := by
  unfold Sphi
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

open Classical in
theorem rphi_cases [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = -a ∨ Rphi χ a = GR cs (χ.prod true * χ.prod false) a := by
  unfold Rphi
  split_ifs
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end Aux

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- for every finite
irreducible `W` of rank `≥ 2` and every bicolouring (`c = c_b c_w`, `x_a = (1 - c)⁻¹ a`): `x_{c_b a} = -c_w x_a`,
`x_{c_w a} = -c_w c_b c_w x_a`; `x_{-α_i} = -ω_i/2` (`i` black) and `c_w x_{-α_i} = ω_i/2` (`i` white), written with
`B(α_j, ω_i) = δ_ij`; `Stab(x_{-α_i})` is `W_{S-i}` (black) or `c_w W_{S-i} c_w` (white); and the conjugacy class of
`Stab(x_a)` is constant along `S` and `R` (the generators of `Dih`) on `Φ_{≥-1}`. -/
theorem xw [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (hrank : 2 ≤ Fintype.card B)
    (χ : Bicolouring cs) :
    (∀ a, xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a) =
        -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a))) ∧
      (∀ a, xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) =
        -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false) (xv χ a))) ∧
      (∀ i j, χ.colour i = true →
        F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (-simpleRoot i)) = if j = i then -1 / 2 else 0) ∧
      (∀ i j, χ.colour i = false →
        F16.CoxeterMatrix.geometricForm M (simpleRoot j)
            (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot i))) =
          if j = i then 1 / 2 else 0) ∧
      (∀ (i : B) (w : W),
        F16.CoxeterSystem.geometricRepresentation cs w (xv χ (-simpleRoot i)) = xv χ (-simpleRoot i) ↔
          (if χ.colour i then w else χ.prod false * w * χ.prod false) ∈ F16.parabolic cs {i}ᶜ) ∧
      ∀ a ∈ aPos cs,
        (∃ q : W, ∀ w : W,
          F16.CoxeterSystem.geometricRepresentation cs w (xv χ (Sphi χ a)) = xv χ (Sphi χ a) ↔
            F16.CoxeterSystem.geometricRepresentation cs (q⁻¹ * w * q) (xv χ a) = xv χ a) ∧
        ∃ q : W, ∀ w : W,
          F16.CoxeterSystem.geometricRepresentation cs w (xv χ (Rphi χ a)) = xv χ (Rphi χ a) ↔
            F16.CoxeterSystem.geometricRepresentation cs (q⁻¹ * w * q) (xv χ a) = xv χ a := by
  refine ⟨fun a => part_a cs χ a, fun a => part_b cs χ a, fun i j hi => part_c cs χ i j hi,
    fun i j hi => part_d cs χ i j hi, fun i w => part_e cs χ i w, fun a _ => ⟨?_, ?_⟩⟩
  · rcases sphi_cases cs χ a with h | h | h
    · rw [h]
      exact exists_conj cs _ _ 1 1 one_ne_zero (by simp [F16.Glue.geometricRepresentation_one_apply])
    · rw [h]
      exact exists_conj cs _ _ 1 (-1) (by norm_num)
        (by rw [xv_neg, F16.Glue.geometricRepresentation_one_apply]; simp)
    · rw [h]
      exact exists_conj cs _ _ (χ.prod false) (-1) (by norm_num) (by rw [part_a]; simp)
  · rcases rphi_cases cs χ a with h | h
    · rw [h]
      exact exists_conj cs _ _ 1 (-1) (by norm_num)
        (by rw [xv_neg, F16.Glue.geometricRepresentation_one_apply]; simp)
    · rw [h]
      exact exists_conj cs _ _ (χ.prod true * χ.prod false) 1 one_ne_zero (by rw [xv_cox]; simp)

end Exports

end XwApi

end F51
