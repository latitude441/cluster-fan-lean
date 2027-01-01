/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25

namespace Rec

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ(χ.prod b) ω_t = ω_t - 2 α_t` when `t` has colour `b`. -/
theorem prod_apply_omega_of_eq [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (b : Bool) (t : B) (h : χ.colour t = b) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω t) = ω t - (2 : ℝ) • simpleRoot t := by
  rw [Glue.prod_apply]
  congr 1
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)]
  · rw [hω t t, ite_eq_left rfl, mul_one]
  · intro i _ hit
    rw [hω t i, ite_eq_right hit, mul_zero, zero_smul]

/-- `σ(χ.prod b) ω_t = ω_t` when `t` does not have colour `b`. -/
theorem prod_apply_omega_of_ne [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (b : Bool) (t : B) (h : χ.colour t ≠ b) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω t) = ω t := by
  rw [Glue.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hit : i ≠ t := by
    rintro rfl
    exact h (Finset.mem_filter.mp hi).2
  rw [hω t i, ite_eq_right hit, mul_zero, zero_smul]

/-- INV-1C (a): `E ω_t = 2 ε_t α_t`. -/
theorem E_omega [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true)) (ω t) = (2 * colSign χ t) • simpleRoot t := by
  rw [LinearMap.sub_apply]
  cases h : χ.colour t with
  | false =>
    rw [prod_apply_omega_of_eq cs χ hω false t h,
      prod_apply_omega_of_ne cs χ hω true t (by simp [h]),
      Glue.colSign_white χ t h]
    module
  | true =>
    rw [prod_apply_omega_of_ne cs χ hω false t (by simp [h]),
      prod_apply_omega_of_eq cs χ hω true t h, Glue.colSign_black χ t h]
    module

/-- INV-1C (b) pointwise: `v - σ(c) v = E (σ(c_w) v)`. -/
theorem sub_coxElt_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    v - CoxeterSystem.geometricRepresentation cs (coxElt χ) v =
      (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true))
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) := by
  rw [LinearMap.sub_apply, Glue.prod_apply_prod_apply, Glue.coxElt_apply]

/-- Every vector is the sum of its coordinates times the simple roots. -/
theorem sum_coord_smul_simpleRoot [Fintype B] (v : B →₀ ℝ) : ∑ t, v t • simpleRoot t = v := by
  simp only [simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.univ_sum_single v

/-- `E` is surjective: `v = E (∑_t (v_t / (2 ε_t)) ω_t)`. -/
theorem E_surjective [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    Function.Surjective (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
      CoxeterSystem.geometricRepresentation cs (χ.prod true)) := by
  intro v
  refine ⟨∑ t, (v t / (2 * colSign χ t)) • ω t, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← sum_coord_smul_simpleRoot v]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [map_smul, E_omega cs χ hω t, smul_smul,
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (Glue.colSign_ne_zero χ t))]

/-- INV-1C (c): `E` is bijective (surjective, hence injective on the finite-dimensional space `B →₀ ℝ`). -/
theorem E_bijective [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    Function.Bijective (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
      CoxeterSystem.geometricRepresentation cs (χ.prod true)) := by
  have hs := E_surjective cs χ hω
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

/-- Each class product is self-adjoint: `⟨σ(χ.prod b) u, v⟩ = ⟨u, σ(χ.prod b) v⟩`. -/
theorem form_prod_left [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs (χ.prod b) u) v =
      CoxeterMatrix.geometricForm M u (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) := by
  rw [Glue.geometricForm_geometricRepresentation_left, Glue.prod_inv]

/-- `E` is self-adjoint: `⟨E u, v⟩ = ⟨u, E v⟩`. -/
theorem form_E_left [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M
        ((CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) u) v =
      CoxeterMatrix.geometricForm M u
        ((CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) v) := by
  simp only [LinearMap.sub_apply, map_sub]
  rw [form_prod_left cs χ false u v, form_prod_left cs χ true u v]

/-- `E σ(c) = σ(c⁻¹) E`. -/
theorem E_coxElt_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true))
        (CoxeterSystem.geometricRepresentation cs (coxElt χ) v) =
      CoxeterSystem.geometricRepresentation cs (coxElt χ)⁻¹
        ((CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) v) := by
  simp only [Glue.coxElt_inv, Glue.coxElt_apply, Glue.geometricRepresentation_mul_apply,
    LinearMap.sub_apply, map_sub, Glue.prod_apply_prod_apply]

/-- `E σ(c⁻¹) = σ(c) E`. -/
theorem E_coxElt_inv_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true))
        (CoxeterSystem.geometricRepresentation cs (coxElt χ)⁻¹ v) =
      CoxeterSystem.geometricRepresentation cs (coxElt χ)
        ((CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) v) := by
  simp only [Glue.coxElt_inv, Glue.coxElt_apply, Glue.geometricRepresentation_mul_apply,
    LinearMap.sub_apply, map_sub, Glue.prod_apply_prod_apply]

/-- `E σ(c^k) = σ(c^(-k)) E`. -/
theorem E_zpow_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℤ) :
    ∀ v : B →₀ ℝ, (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true))
        (CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) v) =
      CoxeterSystem.geometricRepresentation cs (coxElt χ ^ (-k))
        ((CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) v) := by
  induction k using Int.induction_on with
  | zero =>
    intro v
    simp only [neg_zero, zpow_zero, Glue.geometricRepresentation_one_apply]
  | succ i ih =>
    intro v
    rw [zpow_add_one, Glue.geometricRepresentation_mul_apply, ih, E_coxElt_apply,
      ← Glue.geometricRepresentation_mul_apply, ← zpow_sub_one,
      show -(i : ℤ) - 1 = -((i : ℤ) + 1) by ring]
  | pred i ih =>
    intro v
    rw [zpow_sub_one, Glue.geometricRepresentation_mul_apply, ih, E_coxElt_inv_apply,
      ← Glue.geometricRepresentation_mul_apply, ← zpow_add_one,
      show -(-(i : ℤ)) + 1 = -(-(i : ℤ) - 1) by ring]

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- 1 - c = E c_w is invertible ... where E := c_w - c_b and E omega_t =
eps_t alpha_t"; For every
Coxeter system with `B` finite, every bicolouring and fundamental weights `ω` (`⟨α_j, ω_i⟩ = δ_ij`), with
`E = σ(c_w) - σ(c_b)`: `E ω_t = 2 ε_t α_t` for every `t`; `1 - σ(c) = E ∘ σ(c_w)`; `E` is bijective. -/
theorem inv1c [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    (∀ t, (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true)) (ω t) = (2 * colSign χ t) • simpleRoot t) ∧
      (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - CoxeterSystem.geometricRepresentation cs (coxElt χ) =
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) ∘ₗ
          CoxeterSystem.geometricRepresentation cs (χ.prod false) ∧
      Function.Bijective (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true)) := by
  refine ⟨E_omega cs χ hω, ?_, E_bijective cs χ hω⟩
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  exact sub_coxElt_apply cs χ v

/-- "B(c^k alpha_s, omega_t) = eps_s eps_t B(c^k alpha_t, omega_s)". For
every Coxeter system with `B` finite, every bicolouring, fundamental weights `ω`, all nodes `s, t` and every
`k ∈ ℤ`: `ε_s ⟨c^k α_s, ω_t⟩ = ε_t ⟨c^k α_t, ω_s⟩` (the library's form times `ε_s`, `ε_s² = 1`). -/
theorem recip [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (s t : B) (k : ℤ) :
    colSign χ s * CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot s)) (ω t) =
      colSign χ t * CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot t)) (ω s) := by

  have hconj : ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k)
      ((CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true)) x) =
      (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true))
        (CoxeterSystem.geometricRepresentation cs (coxElt χ ^ (-k)) x) := by
    intro x
    rw [E_zpow_apply cs χ (-k) x, neg_neg]

  have key : CoxeterMatrix.geometricForm M
      (CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k)
        ((CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) (ω s))) (ω t) =
      CoxeterMatrix.geometricForm M
      (CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k)
        ((CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) (ω t))) (ω s) := by
    rw [hconj (ω s), form_E_left cs χ,
      Glue.geometricForm_geometricRepresentation_left cs (coxElt χ ^ (-k)) (ω s), zpow_neg, inv_inv]
    exact Glue.geometricForm_comm _ _

  rw [E_omega cs χ hω s, E_omega cs χ hω t] at key
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at key
  linear_combination (1 / 2 : ℝ) * key

end Exports

section ExportsNormX

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- every root; `x_a = A + ∑_{t white} a_t α_t`, `⟨x_a, x_a⟩ = ⟨A, A⟩` and
`⟨x_a, β⟩ = ⟨A, β⟩ + ∑_{t white} a_t ⟨α_t, β⟩` for every `β`. -/
theorem normX [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (a : B →₀ ℝ) {A : B →₀ ℝ}
    (hA : A = (1 / 2 : ℝ) • ∑ t, (colSign χ t * a t) • ω t) :
    xv χ a = A + ∑ t ∈ Finset.univ.filter (fun t => χ.colour t = false), a t • simpleRoot t ∧
      CoxeterMatrix.geometricForm M (xv χ a) (xv χ a) = CoxeterMatrix.geometricForm M A A ∧
      ∀ β : B →₀ ℝ, CoxeterMatrix.geometricForm M (xv χ a) β =
        CoxeterMatrix.geometricForm M A β + ∑ t ∈ Finset.univ.filter (fun t => χ.colour t = false),
          a t * CoxeterMatrix.geometricForm M (simpleRoot t) β := by

  have hEA : (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
      CoxeterSystem.geometricRepresentation cs (χ.prod true)) A = a := by
    rw [hA, map_smul, map_sum]
    simp only [map_smul, E_omega cs χ hω, smul_smul]
    conv_rhs => rw [← sum_coord_smul_simpleRoot a]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [smul_smul]
    congr 1
    linear_combination (a t) * Glue.colSign_mul_self χ t

  have key : ∀ v : B →₀ ℝ,
      v - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v =
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true))
          (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) :=
    fun v => sub_coxElt_apply cs χ v
  have hx₀ : CoxeterSystem.geometricRepresentation cs (χ.prod false) A -
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) A) = a := by
    rw [key, Glue.prod_apply_prod_apply, hEA]

  have hspec : xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
    Classical.epsilon_spec
      (p := fun x : B →₀ ℝ => x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a)
      ⟨_, hx₀⟩
  have hxv : xv χ a = CoxeterSystem.geometricRepresentation cs (χ.prod false) A := by
    have h1 : (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true))
          (CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) =
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true)) A := by
      rw [← key, hspec, hEA]
    have h2 : CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) = A :=
      (E_bijective cs χ hω).1 h1
    rw [← h2, Glue.prod_apply_prod_apply]

  have hformA : ∀ i : B, CoxeterMatrix.geometricForm M (simpleRoot i) A =
      (1 / 2 : ℝ) * (colSign χ i * a i) := by
    intro i
    have hωi : ∀ t : B, CoxeterMatrix.geometricForm M (simpleRoot i) (ω t) = if i = t then 1 else 0 :=
      fun t => hω t i
    rw [hA]
    simp only [map_smul, map_sum, hωi, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hcw : CoxeterSystem.geometricRepresentation cs (χ.prod false) A =
      A + ∑ t ∈ Finset.univ.filter (fun t => χ.colour t = false), a t • simpleRoot t := by
    rw [Glue.prod_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have hw : χ.colour t = false := (Finset.mem_filter.mp ht).2
    rw [hformA t, Glue.colSign_white χ t hw, ← neg_smul]
    congr 1
    ring
  refine ⟨hxv.trans hcw, ?_, ?_⟩

  · rw [hxv, Glue.geometricForm_geometricRepresentation]

  · intro β
    rw [hxv, hcw]
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]

end ExportsNormX

end Rec

end F25
