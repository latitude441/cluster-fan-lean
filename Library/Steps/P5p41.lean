/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P41

open F16 Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a_ij = -2 cos(π / m_ij)` (`= 2` on the diagonal). -/
noncomputable def aij (M : CoxeterMatrix B) (i j : B) : ℝ := -2 * Real.cos (Real.pi / M i j)

/-- The piecewise-linear involution `τ` of Proposition 4.1. -/
noncomputable def tau [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : B →₀ ℝ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    if χ.colour i = false then x i
    else -x i - ∑ j ∈ (Finset.univ.filter fun j => χ.colour j = false), aij M i j * max (x j) 0

/-- `cone(T)`: the non-negative combinations of the vectors of `T`. -/
def coneT (T : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ b ∈ T, 0 ≤ c b) ∧ x = ∑ b ∈ T, c b • b}

/-- The relative interior of `cone(T)`: the combinations with all coefficients positive. -/
def relintT (T : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ b ∈ T, 0 < c b) ∧ x = ∑ b ∈ T, c b • b}

/-- (a) `τ` is a continuous involution and `τ(b) = F b` for every label. -/
def P41A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      Continuous (fun x : B → ℝ => ((tau χ (Finsupp.equivFunOnFinite.symm x) : B →₀ ℝ) : B → ℝ)) ∧
      (∀ x : B →₀ ℝ, tau χ (tau χ x) = x) ∧ ∀ b ∈ aPos cs, tau χ b = Sphi χ b

/-- (b) linear on every cluster cone, onto the cone of `F T`, relative interior onto relative interior. -/
def P41B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ T ∈ gammaC χ,
      (∃ L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), ∀ x ∈ coneT T, tau χ x = L x) ∧
      tau χ '' coneT T = coneT (T.image (Sphi χ)) ∧ tau χ '' relintT T = relintT (T.image (Sphi χ))

/-- (c) the fixed set, and the projection to the `J`-coordinates a bijection of it onto `ℝ^J`. -/
def P41C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      {x | tau χ x = x} = {x | ∀ i, χ.colour i = true →
        x i = -(1 / 2) * ∑ j ∈ (Finset.univ.filter fun j => χ.colour j = false), aij M i j * max (x j) 0} ∧
      ∀ y : B → ℝ, ∃! x : B →₀ ℝ, tau χ x = x ∧ ∀ j, χ.colour j = false → x j = y j

/-- Proposition 4.1 of the enumeration paper. -/
def UNIT_P5P41 : Prop := P41A ∧ P41B ∧ P41C

end P5P41

namespace HXP5P41Aux

open F16 P5P41

variable {B W : Type} [Fintype B] [Group W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem tau_coord (x : B →₀ ℝ) (i : B) :
    tau χ x i = if χ.colour i = false then x i else
      -x i - ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false), aij M i j * max (x j) 0 :=
  rfl

theorem white_sum_congr (u v : B → ℝ) (h : ∀ j, χ.colour j = false → u j = v j) (i : B) :
    (∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false), aij M i j * max (u j) 0) =
      ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false), aij M i j * max (v j) 0 := by
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_filter.mp hj).2]

theorem tau_white (x : B →₀ ℝ) (i : B) (hi : χ.colour i = false) : tau χ x i = x i := by
  rw [tau_coord, ite_eq_left hi]

theorem tau_twice (x : B →₀ ℝ) : tau χ (tau χ x) = x := by
  ext i
  by_cases hi : χ.colour i = false
  · rw [tau_white χ _ i hi, tau_white χ _ i hi]
  · rw [tau_coord, ite_eq_right hi, white_sum_congr χ _ x (tau_white χ x) i, tau_coord, ite_eq_right hi]
    ring

theorem tau_continuous :
    Continuous (fun x : B → ℝ => ((tau χ (Finsupp.equivFunOnFinite.symm x) : B →₀ ℝ) : B → ℝ)) := by
  apply continuous_pi
  intro i
  simp only [tau_coord, Finsupp.coe_equivFunOnFinite_symm]
  by_cases hi : χ.colour i = false
  · simp only [ite_eq_left hi]
    exact continuous_apply i
  · simp only [ite_eq_right hi]
    fun_prop

theorem fixed_iff (x : B →₀ ℝ) :
    tau χ x = x ↔ ∀ i, χ.colour i = true →
      x i = -(1 / 2) * ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false),
        aij M i j * max (x j) 0 := by
  constructor
  · intro h i hi
    have eqn := DFunLike.congr_fun h i
    rw [tau_coord, hi, ite_eq_right (by decide : true ≠ false)] at eqn
    linarith
  · intro h
    ext i
    cases hi : χ.colour i with
    | false => exact tau_white χ x i hi
    | true =>
      rw [tau_coord, hi, ite_eq_right (by decide : true ≠ false)]
      linarith [h i hi]

theorem fixed_part : P41C := by
  intro B W _ _ M _ _ cs _ χ
  constructor
  · exact Set.ext fun x => fixed_iff χ x
  · intro y
    let x : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i =>
      if χ.colour i = false then y i else
        -(1 / 2) * ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false), aij M i j * max (y j) 0
    have hx : ∀ j, χ.colour j = false → x j = y j := by
      intro j hj
      simp [x, hj]
    have hf : tau χ x = x := by
      apply (fixed_iff χ x).2
      intro i hi
      rw [white_sum_congr χ _ y hx i]
      simp [x, hi]
    refine ⟨x, ⟨hf, hx⟩, ?_⟩
    rintro z ⟨hz, hzy⟩
    ext i
    cases hi : χ.colour i with
    | false => exact (hzy i hi).trans (hx i hi).symm
    | true =>
      rw [(fixed_iff χ z).1 hz i hi, (fixed_iff χ x).1 hf i hi,
        white_sum_congr χ _ _ (fun j hj => (hzy j hj).trans (hx j hj).symm) i]

theorem black_row (x : B →₀ ℝ) (i : B) (hi : χ.colour i = true) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x =
      2 * x i + ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false), aij M i j * x j := by
  classical
  let g := F16.CoxeterMatrix.geometricForm M (simpleRoot i)
  calc
    2 * g x = ∑ j, 2 * g (simpleRoot j) * x j := by
      conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [g, simpleRoot, F16.Glue.geometricForm_single_single]
      ring
    _ = ∑ j, ((if j = i then 2 * x i else 0) +
          if χ.colour j = false then aij M i j * x j else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst j
        simp [g, hi, F16.Glue.geometricForm_simpleRoot_self]
      · cases hj : χ.colour j with
        | false =>
          simp [g, hji, aij, F16.Glue.geometricForm_simpleRoot_simpleRoot]
        | true =>
          simp [g, hji, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hji) (hi.trans hj.symm)]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_filter]; simp

theorem tau_eq_prod {x : B →₀ ℝ} (hn : ∀ j, χ.colour j = false → 0 ≤ x j) :
    tau χ x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) x := by
  let χ' : F22.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  ext i
  have hprod : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) x i =
      if χ.colour i = true then x i - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x else x i :=
    F22.Model.prod_apply_coord cs χ' true x i
  rw [tau_coord, hprod]
  cases hi : χ.colour i with
  | false => simp
  | true =>
    have hs := Finset.sum_congr (s₁ := Finset.univ.filter (fun j => χ.colour j = false)) rfl
      (fun j hj => congrArg (aij M i j * ·) (max_eq_left (hn j (Finset.mem_filter.mp hj).2)))
    simp only [Bool.true_eq_false, ite_false, ite_true]
    rw [hs, black_row χ x i hi]
    ring

theorem neg_coord_iff [Finite W] {b : B →₀ ℝ} (hb : b ∈ aPos cs) (j : B) :
    b j < 0 ↔ b = -simpleRoot j := by
  constructor
  · intro h
    by_contra hne
    exact h.ne (F49.C1Api.coord_eq_zero cs j hb h.le hne)
  · rintro rfl
    simp [simpleRoot]

theorem tau_on_label [Finite W] {b : B →₀ ℝ} (hb : b ∈ aPos cs) : tau χ b = Sphi χ b := by
  classical
  rw [(F49.BaseApi.tau_eq16 cs χ).1 b, F49.tauC]
  split_ifs with hexc
  · obtain ⟨k, hk, rfl⟩ := hexc
    apply (fixed_iff χ _).2
    intro i hi
    have hki : k ≠ i := by rintro rfl; exact hk hi
    have hz (j : B) : max ((-simpleRoot k : B →₀ ℝ) j) 0 = 0 := by
      by_cases h : k = j <;> simp [simpleRoot, h]
    simp only [hz, mul_zero, Finset.sum_const_zero]
    simp [simpleRoot, hki]
  · apply tau_eq_prod χ
    intro j hj
    exact le_of_not_gt fun h => hexc ⟨j, by simp [hj], (neg_coord_iff hb j).1 h⟩

open Classical in
theorem max_on_cone [Finite W] {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ)
    {x : B →₀ ℝ} (hx : x ∈ coneT T) (j : B) :
    max (x j) 0 = if -simpleRoot j ∈ T then 0 else x j := by
  classical
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨hsub, hcompat⟩ := (F16.CpfApi.mem_gammaC_iff χ T).1 hT
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hj : -simpleRoot j ∈ T
  · rw [ite_eq_left hj]
    apply max_eq_right
    apply Finset.sum_nonpos
    intro b hb
    apply mul_nonpos_of_nonneg_of_nonpos (hc b hb)
    by_cases heq : b = -simpleRoot j
    · simp [heq, simpleRoot]
    · exact ((F49.C1Api.compat_neg_simple cs χ j b (hsub hb)).1
        (hcompat _ hj _ hb (Ne.symm heq))).le
  · rw [ite_eq_right hj]
    apply max_eq_left
    apply Finset.sum_nonneg
    intro b hb
    apply mul_nonneg (hc b hb)
    exact le_of_not_gt fun h => hj ((neg_coord_iff (hsub hb) j).1 h ▸ hb)

theorem linear_on_cone [Finite W] {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ) :
    ∃ L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), ∀ x ∈ coneT T, tau χ x = L x := by
  classical
  let p (j : B) : (B →₀ ℝ) →ₗ[ℝ] ℝ := if -simpleRoot j ∈ T then 0 else Finsupp.lapply j
  let row (i : B) : (B →₀ ℝ) →ₗ[ℝ] ℝ :=
    if χ.colour i = false then Finsupp.lapply i else
      -Finsupp.lapply i - ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false), aij M i j • p j
  refine ⟨(Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm.toLinearMap.comp (LinearMap.pi row), ?_⟩
  intro x hx
  have hp (j : B) : p j x = max (x j) 0 := by
    rw [max_on_cone χ hT hx j]
    by_cases hj : -simpleRoot j ∈ T <;> simp [p, hj]
  ext i
  change tau χ x i = row i x
  rw [tau_coord]
  by_cases hi : χ.colour i = false <;>
    simp [row, hi, LinearMap.sum_apply, hp, smul_eq_mul]

open Classical in
theorem combinations_image [DecidableEq B] [Finite W] {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ)
    {L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} (hL : ∀ x ∈ coneT T, tau χ x = L x)
    (P : ℝ → Prop) (hp : ∀ {a}, P a → 0 ≤ a) :
    tau χ '' {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ b ∈ T, P (c b)) ∧ x = ∑ b ∈ T, c b • b} =
      {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ b ∈ T.image (Sphi χ), P (c b)) ∧
        x = ∑ b ∈ T.image (Sphi χ), c b • b} := by
  classical
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ T).1 hT).1
  have hlab (b) (hb : b ∈ T) : tau χ b = Sphi χ b := tau_on_label χ (hsub hb)
  have hundo (b) (hb : b ∈ T) : tau χ (Sphi χ b) = b := by
    rw [← hlab b hb, tau_twice]
  have hinj : Set.InjOn (Sphi χ) (↑T) := fun b hb d hd e =>
    (hundo b hb).symm.trans ((congrArg (tau χ) e).trans (hundo d hd))
  have hgen (b) (hb : b ∈ T) : b ∈ coneT T := by
    refine ⟨fun d => if d = b then 1 else 0, ?_, ?_⟩
    · intro d _
      by_cases hd : d = b <;> simp [hd]
    · simp [ite_smul, hb]
  have hsum (c : (B →₀ ℝ) → ℝ) (hc : ∀ b ∈ T, 0 ≤ c b) :
      tau χ (∑ b ∈ T, c b • b) = ∑ b ∈ T, c b • Sphi χ b := by
    rw [hL _ ⟨c, hc, rfl⟩, map_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [map_smul, ← hL b (hgen b hb), hlab b hb]
  ext z
  constructor
  · rintro ⟨x, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun d => c (tau χ d), ?_, ?_⟩
    · intro d hd
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      simpa only [hundo b hb] using hc b hb
    · rw [hsum c (fun b hb => hp (hc b hb)), Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun b hb => by simp only [hundo b hb]
  · rintro ⟨c, hc, rfl⟩
    have hd (b) (hb : b ∈ T) : P (c (Sphi χ b)) := hc _ (Finset.mem_image_of_mem _ hb)
    refine ⟨∑ b ∈ T, c (Sphi χ b) • b, ⟨fun b => c (Sphi χ b), hd, rfl⟩, ?_⟩
    rw [Finset.sum_image hinj]
    exact hsum _ fun b hb => hp (hd b hb)

end HXP5P41Aux

theorem P5P41.unitProof_P5P41 : P5P41.UNIT_P5P41 := by
  refine ⟨?_, ?_, HXP5P41Aux.fixed_part⟩
  · intro B W _ _ M _ _ cs _ χ
    exact ⟨HXP5P41Aux.tau_continuous χ, HXP5P41Aux.tau_twice χ,
      fun _ hb => HXP5P41Aux.tau_on_label χ hb⟩
  · intro B W _ _ M _ _ cs _ χ T hT
    obtain ⟨L, hL⟩ := HXP5P41Aux.linear_on_cone χ hT
    exact ⟨⟨L, hL⟩, HXP5P41Aux.combinations_image χ hT hL (0 ≤ ·) (fun h => h),
      HXP5P41Aux.combinations_image χ hT hL (0 < ·) (fun h => h.le)⟩
