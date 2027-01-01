/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7.Par

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- an injective skew-adjoint endomorphism of a finite-dimensional real inner product space
lives in even dimension. -/
theorem even_finrank_of_skew (S : E →ₗ[ℝ] E) (hskew : ∀ x y : E, inner ℝ (S x) y = -inner ℝ x (S y))
    (hinj : Function.Injective S) : Even (Module.finrank ℝ E) := by
  let b := stdOrthonormalBasis ℝ E
  have hadj : LinearMap.adjoint S = -S := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    rw [LinearMap.neg_apply, inner_neg_left, hskew, neg_neg]
  have hdet : LinearMap.det S ≠ 0 :=
    (LinearMap.isUnit_det S ((LinearMap.isUnit_iff_ker_eq_bot S).mpr
      (LinearMap.ker_eq_bot.mpr hinj))).ne_zero
  have h1 := congrArg Matrix.det (LinearMap.toMatrix_adjoint b b S)
  rw [hadj, map_neg, Matrix.det_neg, Matrix.det_conjTranspose, LinearMap.det_toMatrix,
    Fintype.card_fin, star_trivial] at h1
  have h2 : ((-1 : ℝ) ^ Module.finrank ℝ E) * LinearMap.det S = 1 * LinearMap.det S := by
    rw [one_mul]
    exact h1
  have h3 : (-1 : ℝ) ^ Module.finrank ℝ E = 1 := mul_right_cancel₀ hdet h2
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h3

omit [FiniteDimensional ℝ E] in
/-- membership in `ker (g - 1)`. -/
theorem mem_kerSub (g : E →ₗᵢ[ℝ] E) (v : E) :
    v ∈ LinearMap.ker (g.toLinearMap - LinearMap.id) ↔ g v = v := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap,
    sub_eq_zero]

omit [FiniteDimensional ℝ E] in
/-- membership in `ker (g + 1)`. -/
theorem mem_kerAdd (g : E →ₗᵢ[ℝ] E) (v : E) :
    v ∈ LinearMap.ker (g.toLinearMap + LinearMap.id) ↔ g v = -v := by
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap,
    add_eq_zero_iff_eq_neg]

omit [FiniteDimensional ℝ E] in
/-- `ker (g - 1) ⊓ ker (g + 1) = ⊥`. -/
theorem kerSub_inf_kerAdd (g : E →ₗᵢ[ℝ] E) :
    LinearMap.ker (g.toLinearMap - LinearMap.id) ⊓ LinearMap.ker (g.toLinearMap + LinearMap.id) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf, mem_kerSub, mem_kerAdd] at hv
  obtain ⟨h1, h2⟩ := hv
  have h3 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    rw [h2, neg_add_cancel]
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

omit [FiniteDimensional ℝ E] in
/-- a vector with `g (g v) = v` lies in `ker (g - 1) ⊔ ker (g + 1)`. -/
theorem mem_sup_of_sq (g : E →ₗᵢ[ℝ] E) (v : E) (hv : g (g v) = v) :
    v ∈ LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔ LinearMap.ker (g.toLinearMap + LinearMap.id) := by
  rw [Submodule.mem_sup]
  refine ⟨(1 / 2 : ℝ) • (v + g v), ?_, (1 / 2 : ℝ) • (v - g v), ?_, ?_⟩
  · rw [mem_kerSub, map_smul, map_add, hv, add_comm]
  · rw [mem_kerAdd, map_smul, map_sub, hv, ← smul_neg, neg_sub]
  · module

omit [FiniteDimensional ℝ E] in
/-- the orthogonal complement of `ker (g - 1) ⊔ ker (g + 1)` is `g`-invariant. -/
theorem orth_invariant (g : E →ₗᵢ[ℝ] E) (x : E)
    (hx : x ∈ (LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔
      LinearMap.ker (g.toLinearMap + LinearMap.id))ᗮ) :
    g x ∈ (LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔
      LinearMap.ker (g.toLinearMap + LinearMap.id))ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hu
  have hy' := (mem_kerSub g y).mp hy
  have hz' := (mem_kerAdd g z).mp hz
  have e1 : inner ℝ y (g x) = inner ℝ y x := by
    rw [← g.inner_map_map y x, hy']
  have e2 : inner ℝ z (g x) = -inner ℝ z x := by
    have h := g.inner_map_map z x
    rw [hz', inner_neg_left] at h
    linarith
  have h0y : inner ℝ y x = 0 := hx y (Submodule.mem_sup_left hy)
  have h0z : inner ℝ z x = 0 := hx z (Submodule.mem_sup_right hz)
  rw [inner_add_left, e1, e2, h0y, h0z, neg_zero, add_zero]

/-- if a subspace `Q` is `g`-invariant and no nonzero vector of `Q` has `g (g x) = x`, then
`dim Q` is even. -/
theorem even_finrank_of_invariant (g : E →ₗᵢ[ℝ] E) (Q : Submodule ℝ E)
    (hinv : ∀ x ∈ Q, g x ∈ Q) (hfree : ∀ x ∈ Q, g (g x) = x → x = 0) :
    Even (Module.finrank ℝ Q) := by
  let gQ : Q →ₗ[ℝ] Q := g.toLinearMap.restrict hinv
  have hgQ : ∀ x : Q, ((gQ x : Q) : E) = g x := fun x => rfl
  have hiso : ∀ x y : Q, inner ℝ (gQ x) (gQ y) = inner ℝ x y := by
    intro x y
    rw [Submodule.coe_inner, Submodule.coe_inner, hgQ, hgQ]
    exact g.inner_map_map x y
  have hinjQ : Function.Injective gQ := by
    intro x y hxy
    apply Subtype.ext
    apply g.injective
    rw [← hgQ, ← hgQ, hxy]
  let e := LinearEquiv.ofInjectiveEndo gQ hinjQ
  have he : ∀ x, e x = gQ x := fun x => rfl
  let S : Q →ₗ[ℝ] Q := gQ - (e.symm : Q →ₗ[ℝ] Q)
  have hS : ∀ x, S x = gQ x - e.symm x := fun x => rfl
  apply even_finrank_of_skew S
  · intro x y
    have h1 : inner ℝ (e.symm x) y = inner ℝ x (gQ y) := by
      rw [← hiso, ← he, e.apply_symm_apply]
    have h2 : inner ℝ x (e.symm y) = inner ℝ (gQ x) y := by
      rw [← hiso, ← he (e.symm y), e.apply_symm_apply]
    rw [hS, hS, inner_sub_left, inner_sub_right, h1, h2]
    ring
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hS] at hx
    have h3 : gQ x = e.symm x := sub_eq_zero.mp hx
    have h4 : gQ (gQ x) = x := by
      rw [h3, ← he, e.apply_symm_apply]
    have h5 : g (g (x : E)) = x := congrArg Subtype.val h4
    exact (Submodule.coe_eq_zero).mp (hfree x x.2 h5)

theorem parity_finrank_ker' (g : E →ₗᵢ[ℝ] E) :
    Even ((Module.finrank ℝ E : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (g.toLinearMap - LinearMap.id)) : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (g.toLinearMap + LinearMap.id)) : ℤ)) := by
  have hdimP := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (g.toLinearMap - LinearMap.id)) (LinearMap.ker (g.toLinearMap + LinearMap.id))
  rw [kerSub_inf_kerAdd g, finrank_bot, add_zero] at hdimP
  have hdimQ := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔ LinearMap.ker (g.toLinearMap + LinearMap.id))
  have hevQ := even_finrank_of_invariant g
    (LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔ LinearMap.ker (g.toLinearMap + LinearMap.id))ᗮ
    (orth_invariant g)
    (fun x hx hsq => by
      have hP := mem_sup_of_sq g x hsq
      have hbot := Submodule.inf_orthogonal_eq_bot
        (LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔ LinearMap.ker (g.toLinearMap + LinearMap.id))
      have hmem : x ∈ (LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔
          LinearMap.ker (g.toLinearMap + LinearMap.id)) ⊓
          (LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔
            LinearMap.ker (g.toLinearMap + LinearMap.id))ᗮ :=
        Submodule.mem_inf.mpr ⟨hP, hx⟩
      rw [hbot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem)
  obtain ⟨r, hr⟩ := hevQ
  refine ⟨(r : ℤ), ?_⟩
  generalize Module.finrank ℝ E = n at hdimQ ⊢
  generalize Module.finrank ℝ ↥(LinearMap.ker (g.toLinearMap - LinearMap.id)) = kp at hdimP ⊢
  generalize Module.finrank ℝ ↥(LinearMap.ker (g.toLinearMap + LinearMap.id)) = km at hdimP ⊢
  generalize Module.finrank ℝ ↥(LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔
    LinearMap.ker (g.toLinearMap + LinearMap.id)) = p at hdimP hdimQ
  generalize Module.finrank ℝ ↥(LinearMap.ker (g.toLinearMap - LinearMap.id) ⊔
    LinearMap.ker (g.toLinearMap + LinearMap.id))ᗮ = q at hdimQ hr
  omega

theorem odd_finrank_of_fix_one' (g : E →ₗᵢ[ℝ] E)
    (h1 : Module.finrank ℝ (LinearMap.ker (g.toLinearMap - LinearMap.id)) = 1)
    (h2 : LinearMap.ker (g.toLinearMap + LinearMap.id) = ⊥) :
    Odd (Module.finrank ℝ E) := by
  have h := parity_finrank_ker' g
  rw [h1, h2, finrank_bot] at h
  obtain ⟨r, hr⟩ := h
  rcases Nat.even_or_odd (Module.finrank ℝ E) with he | ho
  · exfalso
    obtain ⟨a, ha⟩ := he
    generalize Module.finrank ℝ E = n at ha hr
    omega
  · exact ho

end F7.Par
