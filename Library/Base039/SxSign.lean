/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic
public import Library.Base039.Shared
public import Library.Base016.Main
public import Library.Base016.Opt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

namespace SxSign

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation

theorem coord_noncommProd (cs : CoxeterSystem M W) (S : Finset B)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) (k : B) (hk : k ∉ S) :
    ∀ v : B →₀ ℝ, (σ cs (S.noncommProd cs.simple comm) v) k = v k := by
  classical
  refine Finset.noncommProd_induction S cs.simple comm
    (fun g => ∀ v : B →₀ ℝ, (σ cs g v) k = v k) ?_ ?_ ?_
  · intro g h hg hh v
    have hg' : ∀ v : B →₀ ℝ, (σ cs g v) k = v k := hg
    have hh' : ∀ v : B →₀ ℝ, (σ cs h v) k = v k := hh
    show (σ cs (g * h) v) k = v k
    rw [F16.Glue.geometricRepresentation_mul_apply, hg', hh']
  · intro v
    show (σ cs 1 v) k = v k
    rw [F16.Glue.geometricRepresentation_one_apply]
  · intro j hj v
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    show (σ cs (cs.simple j) v) k = v k
    rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply]
    simp only [simpleRoot, Finsupp.single_apply, ite_eq_right hjk, smul_zero, sub_zero]

/-- `σ(χ.prod b)` leaves every coordinate of the other colour unchanged. -/
theorem coord_prod [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (k : B)
    (hk : χ.colour k ≠ b) (v : B →₀ ℝ) :
    (σ cs (χ.prod b) v) k = v k := by
  unfold Bicolouring.prod
  refine coord_noncommProd cs _ _ k ?_ v
  intro h
  exact hk (Finset.mem_filter.mp h).2

theorem noncommProd_mul_self (cs : CoxeterSystem M W) (S : Finset B)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    S.noncommProd cs.simple comm * S.noncommProd cs.simple comm = 1 := by
  rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple comm comm comm]
  refine Finset.noncommProd_induction S _ _ (fun g => g = 1) ?_ rfl ?_
  · intro g h hg hh
    have hg' : g = 1 := hg
    have hh' : h = 1 := hh
    show g * h = 1
    rw [hg', hh', one_mul]
  · intro j _
    show cs.simple j * cs.simple j = 1
    exact cs.simple_mul_simple_self j

/-- `χ.prod b * χ.prod b = 1`. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  unfold Bicolouring.prod
  exact noncommProd_mul_self cs _ _

/-- `σ(χ.prod b) (σ(χ.prod b) v) = v`. -/
theorem prod_apply_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) : σ cs (χ.prod b) (σ cs (χ.prod b) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

theorem xv_spec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - σ cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  exact (F16.Opt.one_sub_cox_bijective cs χ).2 a

/-- every solution `x` of `x - σ(c) x = a` is `x_a` (`1 - σ(c)` is injective). -/
theorem xv_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a x : B →₀ ℝ}
    (hx : x - σ cs (χ.prod true * χ.prod false) x = a) : x = xv χ a := by
  apply (F16.Opt.one_sub_cox_bijective cs χ).1.injective
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  rw [hx, xv_spec]

theorem xv_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (-a) = -xv χ a := by
  symm
  apply xv_unique cs χ
  rw [map_neg]
  calc -xv χ a - -σ cs (χ.prod true * χ.prod false) (xv χ a)
      = -(xv χ a - σ cs (χ.prod true * χ.prod false) (xv χ a)) := by abel
    _ = -a := by rw [xv_spec]

theorem xv_ne_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ≠ 0) : xv χ a ≠ 0 := by
  intro h
  apply ha
  have hs := xv_spec cs χ a
  rw [h, map_zero, sub_zero] at hs
  exact hs.symm

theorem cb_cw_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    σ cs (χ.prod true) (σ cs (χ.prod false) (xv χ a)) = xv χ a - a := by
  rw [← F16.Glue.geometricRepresentation_mul_apply]
  calc σ cs (χ.prod true * χ.prod false) (xv χ a)
      = xv χ a - (xv χ a - σ cs (χ.prod true * χ.prod false) (xv χ a)) := by abel
    _ = xv χ a - a := by rw [xv_spec]

theorem cw_xv_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    (k : B) (hk : χ.colour k = true) : (σ cs (χ.prod false) (xv χ a)) k = xv χ a k := by
  exact coord_prod cs χ false k (by simp [hk]) (xv χ a)

theorem cw_xv_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    (k : B) (hk : χ.colour k = false) : (σ cs (χ.prod false) (xv χ a)) k = xv χ a k - a k := by
  have h1 := coord_prod cs χ true k (by simp [hk]) (σ cs (χ.prod false) (xv χ a))
  rw [cb_cw_xv, Finsupp.sub_apply] at h1
  exact h1.symm

/-- Branch 2, the coordinate argument: if `a` has no white coordinate, `σ(c_w) x_a = x_a`. -/
theorem cw_xv_of_white_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a : B →₀ ℝ) (ha : ∀ k, χ.colour k = false → a k = 0) :
    σ cs (χ.prod false) (xv χ a) = xv χ a := by
  ext k
  cases hk : χ.colour k
  · rw [cw_xv_white cs χ a k hk, ha k hk, sub_zero]
  · exact cw_xv_black cs χ a k hk

/-- Branch 3: -/
theorem cw_xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    σ cs (χ.prod false) (xv χ (σ cs (χ.prod true) a)) = -xv χ a := by
  have hspec := xv_spec cs χ (σ cs (χ.prod true) a)
  have hstar : σ cs (χ.prod true) (xv χ (σ cs (χ.prod true) a)) -
      σ cs (χ.prod false) (xv χ (σ cs (χ.prod true) a)) = a := by
    have h2 := congrArg (σ cs (χ.prod true)) hspec
    rw [map_sub, prod_apply_prod_apply, ← F16.Glue.geometricRepresentation_mul_apply, ← mul_assoc,
      prod_mul_self, one_mul] at h2
    exact h2
  have hz : -σ cs (χ.prod false) (xv χ (σ cs (χ.prod true) a)) -
      σ cs (χ.prod true * χ.prod false) (-σ cs (χ.prod false) (xv χ (σ cs (χ.prod true) a))) = a := by
    rw [map_neg, F16.Glue.geometricRepresentation_mul_apply, prod_apply_prod_apply, neg_sub_neg]
    exact hstar
  have hu := xv_unique cs χ hz
  rw [← hu, neg_neg]

/-- Branch 1, step (W): for `i` white, `σ(c_w) x_{-α_i} = x_{-α_i} + α_i` (the coordinate argument). -/
theorem cw_xv_neg_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = false) :
    σ cs (χ.prod false) (xv χ (-simpleRoot i)) = xv χ (-simpleRoot i) + simpleRoot i := by
  classical
  ext k
  rw [Finsupp.add_apply]
  cases hk : χ.colour k
  · rw [cw_xv_white cs χ _ k hk, Finsupp.neg_apply, sub_neg_eq_add]
  · have hik : i ≠ k := by
      rintro rfl
      rw [hi] at hk
      exact absurd hk (by simp)
    rw [cw_xv_black cs χ _ k hk]
    simp only [simpleRoot, Finsupp.single_apply, ite_eq_right hik, add_zero]

/-- Branch 1, step (R): the chosen reflection `t_{-α_i}` acts as `s_i`: -/
theorem rootRefl_neg_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    σ cs (rootRefl cs (-simpleRoot i)) v = σ cs (cs.simple i) v := by
  have hex : ∃ t : W, IsRootReflection cs (-simpleRoot i) t :=
    ⟨cs.simple i, cs.simple i, i, F16.Glue.geometricRepresentation_simple_simpleRoot cs i,
      (mul_inv_cancel_right _ _).symm⟩
  have hspec : IsRootReflection cs (-simpleRoot i) (rootRefl cs (-simpleRoot i)) :=
    Classical.epsilon_spec hex
  obtain ⟨w, j, hw, ht⟩ := hspec
  rw [ht, F16.Glue.geometricRepresentation_conj_apply, hw, F16.Glue.geometricRepresentation_simple_apply]
  simp only [map_neg, LinearMap.neg_apply, mul_neg, neg_smul, smul_neg, neg_neg]

/-- Branch 1, step (E): -/
theorem simple_noncommProd_apply_self (cs : CoxeterSystem M W) (S : Finset B)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) (i : B) (hi : i ∈ S)
    (v : B →₀ ℝ) : (σ cs (cs.simple i) (σ cs (S.noncommProd cs.simple comm) v)) i = v i := by
  classical
  rw [← Finset.mul_noncommProd_erase S hi cs.simple comm, F16.Glue.geometricRepresentation_mul_apply,
    ← F16.Glue.geometricRepresentation_mul_apply cs (cs.simple i) (cs.simple i),
    cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
  exact coord_noncommProd cs (S.erase i) _ i (Finset.notMem_erase i S) v

/-- Branch 1, step (E) for the white class: `(σ(s_i) (σ(c_w) v))_i = v_i` for `i` white. -/
theorem simple_cw_apply_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = false) (v : B →₀ ℝ) :
    (σ cs (cs.simple i) (σ cs (χ.prod false) v)) i = v i := by
  unfold Bicolouring.prod
  exact simple_noncommProd_apply_self cs _ _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) v

/-- Branch 1 (KEY): for `i` white, `σ(t_{-α_i} c_w) x_{-α_i} = x_{-α_i}`. -/
theorem key_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = false) :
    σ cs (rootRefl cs (-simpleRoot i) * χ.prod false) (xv χ (-simpleRoot i)) = xv χ (-simpleRoot i) := by
  have hcoord := simple_cw_apply_self cs χ i hi (xv χ (-simpleRoot i))
  rw [cw_xv_neg_white cs χ i hi, F16.Glue.geometricRepresentation_simple_apply] at hcoord
  have ht : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i)
      (xv χ (-simpleRoot i) + simpleRoot i) = 1 := by
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      F16.Glue.simpleRoot_apply_self, mul_one] at hcoord
    linarith
  rw [F16.Glue.geometricRepresentation_mul_apply, rootRefl_neg_apply, cw_xv_neg_white cs χ i hi,
    F16.Glue.geometricRepresentation_simple_apply, ht, one_smul, add_sub_cancel_right]

/-- `σ(chooseU χ a (σ(u) x_a)) x_a = σ(u) x_a` (`Classical.epsilon_spec`). -/
theorem chooseU_spec [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) (u : W) :
    σ cs (chooseU χ a (σ cs u (xv χ a))) (xv χ a) = σ cs u (xv χ a) := by
  have hex : ∃ u' : W, σ cs u' (xv χ a) = σ cs u (xv χ a) := ⟨u, rfl⟩
  exact Classical.epsilon_spec hex

/-- KEY on `-Π_w`: `σ(λ_a) x_{S a} = x_a` (`S a = a`, `λ_a = t_a c_w`, branch 1). -/
theorem key_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    (ha : ∃ i, χ.colour i = false ∧ a = -simpleRoot i) :
    σ cs (lam χ a) (xv χ (Sphi χ a)) = xv χ a := by
  have hS : Sphi χ a = a := by
    unfold Sphi
    rw [ite_eq_left ha]
  rw [hS]
  obtain ⟨i, hi, rfl⟩ := ha
  unfold lam
  rw [F16.RkVertex.lvlFactor_of_mem χ (-simpleRoot i) 0
    ((F16.RkVertex.mem_lev_zero χ (-simpleRoot i)).mpr ⟨i, hi, rfl⟩)]
  exact key_white cs χ i hi

/-- KEY off `-Π_w`: `σ(λ_a) x_{S a} = -x_a` (`λ_a = c_w`; branch 2 `a = ±α_i`, `i` black, and branch 3). -/
theorem key_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    (ha : ¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i) :
    σ cs (lam χ a) (xv χ (Sphi χ a)) = -xv χ a := by
  classical
  have hlam : lam χ a = χ.prod false := by
    unfold lam
    rw [F16.RkVertex.lvlFactor_of_not_mem χ a 0 (fun h => ha ((F16.RkVertex.mem_lev_zero χ a).mp h)),
      one_mul]
  rw [hlam]
  unfold Sphi
  rw [ite_eq_right ha]
  split_ifs with hb
  · have hw : ∀ k, χ.colour k = false → a k = 0 := by
      intro k hk
      obtain ⟨i, hi, hai⟩ := hb
      have hik : i ≠ k := by
        rintro rfl
        rw [hi] at hk
        exact absurd hk (by simp)
      rcases hai with rfl | rfl
      · simp only [simpleRoot, Finsupp.single_apply, ite_eq_right hik]
      · simp only [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply, ite_eq_right hik, neg_zero]
    rw [xv_neg, map_neg, cw_xv_of_white_zero cs χ a hw]
  · exact cw_xv_cb cs χ a

end Internal

section Exports

/-- 6.1; at a root `a ∈ -Π_w` (a white negative simple root) `S` keeps
the point of a vertex `(a, σ(u) x_a)` of `CPF(W)`: `S(a, σ(u) x_a) = (S a, σ(u) x_a)` (every finite `W`, every
bicolouring, every `u`). -/
theorem sx_pos {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) (u : W)
    (ha : ∃ i, χ.colour i = false ∧ a = -simpleRoot i) :
    Sx χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
      ⟨Sphi χ a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ := by
  rw [F16.RkVertex.Sx_mk, F16.Glue.geometricRepresentation_mul_apply, key_pos cs χ a ha, chooseU_spec]

/-- 6.1: at every root (every vector) `a` outside `-Π_w`, `S` negates the point:
`S(a, σ(u) x_a) = (S a, -σ(u) x_a)` (every finite `W`, every bicolouring, every `u`). -/
theorem sx_neg {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) (u : W)
    (ha : ¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i) :
    Sx χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
      ⟨Sphi χ a, -F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ := by
  rw [F16.RkVertex.Sx_mk, F16.Glue.geometricRepresentation_mul_apply, key_neg cs χ a ha, map_neg,
    chooseU_spec]

end Exports

end SxSign

end F39
