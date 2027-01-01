/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Bic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F9.L0

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the `k`-th coordinate of `Σ_{i ∈ S} c_i α_i` is `c_k` if `k ∈ S` and `0` otherwise. -/
theorem sum_smul_simpleRoot_apply [DecidableEq B] (S : Finset B) (c : B → ℝ) (k : B) :
    (∑ i ∈ S, c i • simpleRoot i) k = if k ∈ S then c k else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

/-- the length parity of a class product is the size of the class (every Coxeter system). -/
theorem lengthParity_prod [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    cs.lengthParity (χ.prod b) =
      Multiplicative.ofAdd (((Finset.univ.filter (fun i => χ.colour i = b)).card : ℕ) : ZMod 2) := by
  have hcomm : ((Finset.univ.filter (fun i => χ.colour i = b) : Finset B) : Set B).Pairwise
      (Function.onFun Commute cs.simple) := fun i hi j hj _ =>
    χ.comm i j ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm)
  have hP : χ.prod b = (Finset.univ.filter (fun i => χ.colour i = b)).noncommProd cs.simple hcomm := rfl
  rw [hP]
  refine ((Finset.map_noncommProd _ _ hcomm cs.lengthParity).trans
    (Finset.noncommProd_eq_pow_card _ _ _ (Multiplicative.ofAdd 1)
      (fun i _ => cs.lengthParity_simple i))).trans ?_
  rw [← ofAdd_nsmul, nsmul_one]

/-- the two colour classes partition `B`. -/
theorem card_black_add_card_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    (Finset.univ.filter (fun i => χ.colour i = true)).card +
      (Finset.univ.filter (fun i => χ.colour i = false)).card = Fintype.card B := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases χ.colour i <;> rfl

theorem lemma0_fix' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) :
    v = 0 := by
  classical
  -- `σ(c_w) v = σ(c_b) v`
  have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod false) v =
      CoxeterSystem.geometricRepresentation cs (χ.prod true) v := by
    have h := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod true)) hv
    rw [← Glue.geometricRepresentation_mul_apply, ← mul_assoc, Bic.prod_mul_self', one_mul] at h
    exact h
  rw [Bic.prod_apply', Bic.prod_apply', sub_right_inj] at h1
  -- every coordinate: `B(α_k, v) = 0`
  have hk : ∀ k, CoxeterMatrix.geometricForm M (simpleRoot k) v = 0 := by
    intro k
    have h2 := congrArg (fun f : B →₀ ℝ => f k) h1
    rw [sum_smul_simpleRoot_apply, sum_smul_simpleRoot_apply] at h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    cases hc : χ.colour k
    · have hn : ¬ χ.colour k = true := by simp [hc]
      rw [ite_eq_left hc, ite_eq_right hn] at h2
      linarith
    · have hn : ¬ χ.colour k = false := by simp [hc]
      rw [ite_eq_right hn, ite_eq_left hc] at h2
      linarith
  exact F8.CH.eq_zero_of_form_simpleRoot_eq_zero (fun u hu => Glue.geometricForm_pos cs u hu) hk

/-- if `h = orderOf (c_b c_w)` is odd then `|B|` is even. -/
theorem lemma0_even_card' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hodd : Odd χ.order) : Even (Fintype.card B) := by
  have hc : cs.lengthParity (χ.prod true * χ.prod false) =
      Multiplicative.ofAdd ((Fintype.card B : ℕ) : ZMod 2) := by
    rw [map_mul, lengthParity_prod, lengthParity_prod, ← ofAdd_add, ← Nat.cast_add,
      card_black_add_card_white]
  have h1 : cs.lengthParity ((χ.prod true * χ.prod false) ^ χ.order) = 1 := by
    rw [Bicolouring.order, pow_orderOf_eq_one, map_one]
  rw [map_pow, hc, ← ofAdd_nsmul] at h1
  have h2 : ((χ.order * Fintype.card B : ℕ) : ZMod 2) = 0 := by
    have h3 := congrArg Multiplicative.toAdd h1
    rw [toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h3
    rw [Nat.cast_mul]
    exact h3
  rcases Nat.even_mul.mp (ZMod.natCast_eq_zero_iff_even.mp h2) with h | h
  · exact absurd h (Nat.not_even_iff_odd.mpr hodd)
  · exact h

/-- Auxiliary statement. -/
theorem form_self_nonneg [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    0 ≤ CoxeterMatrix.geometricForm M x x := by
  by_cases hx : x = 0
  · rw [hx]
    simp
  · exact le_of_lt (Glue.geometricForm_pos cs x hx)

/-- a type synonym of `B →₀ ℝ`, to carry the inner product `B(-, -)` without a second norm on
`B →₀ ℝ` (only local instances, inside `odd_card_of_isometry'`). -/
def Syn (B : Type*) : Type _ := B →₀ ℝ

theorem odd_card_of_isometry' [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hg : ∀ u v, CoxeterMatrix.geometricForm M (g u) (g v) = CoxeterMatrix.geometricForm M u v)
    (hfix : Module.finrank ℝ (LinearMap.ker (g - LinearMap.id)) = 1)
    (hneg : ∀ v, g v = -v → v = 0) :
    Odd (Fintype.card B) := by
  have hcard : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B := Module.finrank_finsupp_self ℝ
  rw [← hcard]
  have hneg' : ∀ x : B →₀ ℝ, g x + x = 0 → x = 0 := fun x hx => hneg x (eq_neg_of_add_eq_zero_left hx)
  let iG : AddCommGroup (Syn B) := (inferInstance : AddCommGroup (B →₀ ℝ))
  let iM : Module ℝ (Syn B) := (inferInstance : Module ℝ (B →₀ ℝ))
  let core : InnerProductSpace.Core ℝ (Syn B) :=
    { inner := fun x y => CoxeterMatrix.geometricForm M x y
      conj_inner_symm := fun x y => by
        show (starRingEnd ℝ) (CoxeterMatrix.geometricForm M y x) = CoxeterMatrix.geometricForm M x y
        rw [conj_trivial]
        exact Glue.geometricForm_comm y x
      re_inner_nonneg := fun x => by
        show 0 ≤ RCLike.re (CoxeterMatrix.geometricForm M x x)
        rw [RCLike.re_to_real]
        exact form_self_nonneg cs x
      add_left := fun x y z => LinearMap.map_add₂ (CoxeterMatrix.geometricForm M) x y z
      smul_left := fun x y r => by
        show CoxeterMatrix.geometricForm M (r • x) y =
          (starRingEnd ℝ) r * CoxeterMatrix.geometricForm M x y
        rw [conj_trivial]
        exact LinearMap.map_smul₂ (CoxeterMatrix.geometricForm M) r x y
      definite := fun x hx => by
        by_contra hne
        exact (Glue.geometricForm_pos cs x hne).ne' hx }
  let iN : NormedAddCommGroup (Syn B) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Syn B) _ _ _ core
  let iI : InnerProductSpace ℝ (Syn B) := InnerProductSpace.ofCore core.toCore
  have iF : FiniteDimensional ℝ (Syn B) := (inferInstance : FiniteDimensional ℝ (B →₀ ℝ))
  let g₀ : Syn B →ₗ[ℝ] Syn B := g
  let g' : Syn B →ₗᵢ[ℝ] Syn B := LinearMap.isometryOfInner g₀ (fun x y => hg x y)
  have h2 : LinearMap.ker (g'.toLinearMap + LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact hneg' x hx
  exact Glue.odd_finrank_of_fix_one g' hfix h2

end F9.L0
