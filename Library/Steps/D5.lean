/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E1
public import Library.Steps.D2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D5

open F16

/-- for all `x ≠ y` in `X`, `E(x, y) ≤ 0`,
`E(y, x) ≤ 0`, and one of the two is `0`. -/
def Oriented {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (e : Bool) (X : Set (B →₀ ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    E1.Eform χ e x y ≤ 0 ∧ E1.Eform χ e y x ≤ 0 ∧ (E1.Eform χ e x y = 0 ∨ E1.Eform χ e y x = 0)

/-- `a ∈ X` is a source of `X`: `E(a, y) = 0` for all `y ∈ X ∖ {a}`. -/
def IsSource {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (e : Bool) (X : Set (B →₀ ℝ)) (a : B →₀ ℝ) : Prop :=
  a ∈ X ∧ ∀ y ∈ X, y ≠ a → E1.Eform χ e a y = 0

/-- `a ∈ X` is a sink of `X`: `E(y, a) = 0` for all `y ∈ X ∖ {a}`. -/
def IsSink {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (e : Bool) (X : Set (B →₀ ℝ)) (a : B →₀ ℝ) : Prop :=
  a ∈ X ∧ ∀ y ∈ X, y ≠ a → E1.Eform χ e y a = 0

/-- `t_a X = {-a} ∪ {t_a y : -/
noncomputable def reflSet {B : Type} (M : CoxeterMatrix B) (a : B →₀ ℝ) (X : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  insert (-a) (D2.refl M a '' (X \ {a}))

/-- Lemma 11.5 (source rule), for any finite Coxeter group with a colouring `χ` and the pair
`(J, J')` given by `e`; `X` a set of roots. -/
def UNIT_D5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (e : Bool) (X : Set (B →₀ ℝ)) (a : B →₀ ℝ),
    X ⊆ F16.roots cs → Oriented χ e X →
    -- `a` a source: `t_a X` is oriented, `-a` is a sink of it, `E(t_a x, t_a y) = E(x, y)`, and another source `a'`
    -- with `(a, a') = 0` is a source of `t_a X`
    (IsSource χ e X a →
      Oriented χ e (reflSet M a X) ∧ IsSink χ e (reflSet M a X) (-a) ∧
      (∀ x ∈ X \ {a}, ∀ y ∈ X \ {a},
        E1.Eform χ e (D2.refl M a x) (D2.refl M a y) = E1.Eform χ e x y) ∧
      (∀ a' : B →₀ ℝ, IsSource χ e X a' → a' ≠ a → E1.formP M a a' = 0 →
        IsSource χ e (reflSet M a X) a')) ∧
    -- the same with source and sink exchanged
    (IsSink χ e X a →
      Oriented χ e (reflSet M a X) ∧ IsSource χ e (reflSet M a X) (-a) ∧
      (∀ x ∈ X \ {a}, ∀ y ∈ X \ {a},
        E1.Eform χ e (D2.refl M a x) (D2.refl M a y) = E1.Eform χ e x y) ∧
      (∀ a' : B →₀ ℝ, IsSink χ e X a' → a' ≠ a → E1.formP M a a' = 0 →
        IsSink χ e (reflSet M a X) a'))

end D5

namespace HXD5Aux

open F16

section Lin

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (e : Bool)

theorem E_add_left (x z y : B →₀ ℝ) :
    E1.Eform χ e (x + z) y = E1.Eform χ e x y + E1.Eform χ e z y := by
  simp only [E1.Eform, Finsupp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring

theorem E_add_right (x y z : B →₀ ℝ) :
    E1.Eform χ e x (y + z) = E1.Eform χ e x y + E1.Eform χ e x z := by
  simp only [E1.Eform, Finsupp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring

theorem E_smul_left (c : ℝ) (x y : B →₀ ℝ) : E1.Eform χ e (c • x) y = c * E1.Eform χ e x y := by
  simp only [E1.Eform, Finsupp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  · exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem E_smul_right (c : ℝ) (x y : B →₀ ℝ) : E1.Eform χ e x (c • y) = c * E1.Eform χ e x y := by
  simp only [E1.Eform, Finsupp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  · exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem E_neg_left (x y : B →₀ ℝ) : E1.Eform χ e (-x) y = -E1.Eform χ e x y := by
  have h := E_smul_left χ e (-1) x y
  rw [neg_one_smul] at h; rw [h]; ring

theorem E_neg_right (x y : B →₀ ℝ) : E1.Eform χ e x (-y) = -E1.Eform χ e x y := by
  have h := E_smul_right χ e (-1) x y
  rw [neg_one_smul] at h; rw [h]; ring

theorem E_sub_left (x z y : B →₀ ℝ) :
    E1.Eform χ e (x - z) y = E1.Eform χ e x y - E1.Eform χ e z y := by
  rw [sub_eq_add_neg, E_add_left, E_neg_left]; ring

theorem E_sub_right (x y z : B →₀ ℝ) :
    E1.Eform χ e x (y - z) = E1.Eform χ e x y - E1.Eform χ e x z := by
  rw [sub_eq_add_neg, E_add_right, E_neg_right]; ring

theorem E_refl_pair (x y a : B →₀ ℝ) (p q : ℝ) :
    E1.Eform χ e (x - p • a) (y - q • a) =
      E1.Eform χ e x y - q * E1.Eform χ e x a - p * E1.Eform χ e a y + p * q * E1.Eform χ e a a := by
  rw [E_sub_left, E_sub_right, E_sub_right, E_smul_left, E_smul_left, E_smul_right, E_smul_right]; ring

end Lin

section Root

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (e : Bool)

/-- every root has `(a, a) = 2`. -/
theorem formP_root {a : B →₀ ℝ} (ha : a ∈ F16.roots cs) : E1.formP M a a = 2 := by
  obtain ⟨w, i, rfl⟩ := ha
  unfold E1.formP
  rw [F16.Glue.geometricForm_root_self cs w i]; norm_num

/-- `E(a, a) = 1` for a root `a`. -/
theorem E_root_self {a : B →₀ ℝ} (ha : a ∈ F16.roots cs) : E1.Eform χ e a a = 1 := by
  have h := HXE1Aux.partA χ e a a
  rw [formP_root ha] at h; linarith

/-- the reflection in a root: `t_a y = y - (y, a) a`. -/
theorem refl_apply {a : B →₀ ℝ} (ha : a ∈ F16.roots cs) (y : B →₀ ℝ) :
    D2.refl M a y = y - E1.formP M y a • a := by
  have h1 : F16.CoxeterMatrix.geometricForm M a a = 1 := by
    have := formP_root ha; unfold E1.formP at this; linarith
  have hs : E1.formP M a y = E1.formP M y a := HXE1Aux.fsymm (M := M) a y
  rw [← hs]
  simp only [D2.refl, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, smul_smul, F26.Glue.geometricForm_eq_F16, h1, div_one, E1.formP]

end Root

end HXD5Aux

theorem D5.unitProof_D5 : D5.UNIT_D5 := by
  intro B W _ M _ _ cs χ e X a hX hO
  have hP : ∀ x y : B →₀ ℝ, E1.formP M x y = E1.Eform χ e x y + E1.Eform χ e y x :=
    fun x y => (HXE1Aux.partA χ e x y).symm
  have hne : ∀ {z : B →₀ ℝ}, z ∈ X \ {a} → z ≠ a := fun hz h => hz.2 (Set.mem_singleton_iff.mpr h)
  constructor
  · -- `a` a source
    intro hS
    have haX := hS.1
    have haa : E1.Eform χ e a a = 1 := HXD5Aux.E_root_self χ e (hX haX)
    have ht : ∀ y, D2.refl M a y = y - E1.formP M y a • a := fun y => HXD5Aux.refl_apply (hX haX) y
    have k1 : ∀ x ∈ X \ {a}, ∀ y ∈ X \ {a},
        E1.Eform χ e (D2.refl M a x) (D2.refl M a y) = E1.Eform χ e x y := by
      intro x hx y hy
      rw [ht, ht, HXD5Aux.E_refl_pair, hP x a, hP y a, hS.2 x hx.1 (hne hx), hS.2 y hy.1 (hne hy), haa]; ring
    have k2 : ∀ y ∈ X \ {a}, E1.Eform χ e (D2.refl M a y) (-a) = 0 := by
      intro y hy
      rw [ht, HXD5Aux.E_neg_right, HXD5Aux.E_sub_left, HXD5Aux.E_smul_left, hP y a, hS.2 y hy.1 (hne hy), haa]
      ring
    have k3 : ∀ y ∈ X \ {a}, E1.Eform χ e (-a) (D2.refl M a y) = E1.Eform χ e y a := by
      intro y hy
      rw [ht, HXD5Aux.E_neg_left, HXD5Aux.E_sub_right, HXD5Aux.E_smul_right, hP y a, hS.2 y hy.1 (hne hy), haa]
      ring
    have hOr : D5.Oriented χ e (D5.reflSet M a X) := by
      intro u hu v hv huv
      simp only [D5.reflSet, Set.mem_insert_iff, Set.mem_image] at hu hv
      rcases hu with rfl | ⟨x, hx, rfl⟩ <;> rcases hv with rfl | ⟨y, hy, rfl⟩
      · exact absurd rfl huv
      · have := (hO y hy.1 a haX (hne hy)).1
        rw [k3 y hy, k2 y hy]; exact ⟨this, le_refl 0, Or.inr rfl⟩
      · have := (hO x hx.1 a haX (hne hx)).1
        rw [k3 x hx, k2 x hx]; exact ⟨le_refl 0, this, Or.inl rfl⟩
      · have hxy : x ≠ y := fun h => huv (by rw [h])
        rw [k1 x hx y hy, k1 y hy x hx]; exact hO x hx.1 y hy.1 hxy
    have hSk : D5.IsSink χ e (D5.reflSet M a X) (-a) := by
      refine ⟨Set.mem_insert _ _, fun v hv hva => ?_⟩
      simp only [D5.reflSet, Set.mem_insert_iff, Set.mem_image] at hv
      rcases hv with rfl | ⟨y, hy, rfl⟩
      · exact absurd rfl hva
      · exact k2 y hy
    refine ⟨hOr, hSk, k1, ?_⟩
    intro a' hS' ha'a hperp
    have hperp' : E1.formP M a' a = 0 := by have := hP a' a; have := hP a a'; linarith
    have hfix : D2.refl M a a' = a' := by rw [ht, hperp', zero_smul, sub_zero]
    have h0 : E1.Eform χ e a' a = 0 := hS'.2 a haX (Ne.symm ha'a)
    refine ⟨?_, fun v hv hva => ?_⟩
    · simp only [D5.reflSet, Set.mem_insert_iff, Set.mem_image]
      exact Or.inr ⟨a', ⟨hS'.1, fun h => ha'a (Set.mem_singleton_iff.mp h)⟩, hfix⟩
    · simp only [D5.reflSet, Set.mem_insert_iff, Set.mem_image] at hv
      rcases hv with rfl | ⟨y, hy, rfl⟩
      · rw [HXD5Aux.E_neg_right, h0, neg_zero]
      · have hya' : y ≠ a' := fun h => hva (by rw [h]; exact hfix)
        rw [ht, HXD5Aux.E_sub_right, HXD5Aux.E_smul_right, hS'.2 y hy.1 hya', h0]; ring
  · -- `a` a sink
    intro hK
    have haX := hK.1
    have haa : E1.Eform χ e a a = 1 := HXD5Aux.E_root_self χ e (hX haX)
    have ht : ∀ y, D2.refl M a y = y - E1.formP M y a • a := fun y => HXD5Aux.refl_apply (hX haX) y
    have k1 : ∀ x ∈ X \ {a}, ∀ y ∈ X \ {a},
        E1.Eform χ e (D2.refl M a x) (D2.refl M a y) = E1.Eform χ e x y := by
      intro x hx y hy
      rw [ht, ht, HXD5Aux.E_refl_pair, hP x a, hP y a, hK.2 x hx.1 (hne hx), hK.2 y hy.1 (hne hy), haa]; ring
    have k2 : ∀ y ∈ X \ {a}, E1.Eform χ e (-a) (D2.refl M a y) = 0 := by
      intro y hy
      rw [ht, HXD5Aux.E_neg_left, HXD5Aux.E_sub_right, HXD5Aux.E_smul_right, hP y a, hK.2 y hy.1 (hne hy), haa]
      ring
    have k3 : ∀ y ∈ X \ {a}, E1.Eform χ e (D2.refl M a y) (-a) = E1.Eform χ e a y := by
      intro y hy
      rw [ht, HXD5Aux.E_neg_right, HXD5Aux.E_sub_left, HXD5Aux.E_smul_left, hP y a, hK.2 y hy.1 (hne hy), haa]
      ring
    have hOr : D5.Oriented χ e (D5.reflSet M a X) := by
      intro u hu v hv huv
      simp only [D5.reflSet, Set.mem_insert_iff, Set.mem_image] at hu hv
      rcases hu with rfl | ⟨x, hx, rfl⟩ <;> rcases hv with rfl | ⟨y, hy, rfl⟩
      · exact absurd rfl huv
      · have := (hO y hy.1 a haX (hne hy)).2.1
        rw [k2 y hy, k3 y hy]; exact ⟨le_refl 0, this, Or.inl rfl⟩
      · have := (hO x hx.1 a haX (hne hx)).2.1
        rw [k2 x hx, k3 x hx]; exact ⟨this, le_refl 0, Or.inr rfl⟩
      · have hxy : x ≠ y := fun h => huv (by rw [h])
        rw [k1 x hx y hy, k1 y hy x hx]; exact hO x hx.1 y hy.1 hxy
    have hSo : D5.IsSource χ e (D5.reflSet M a X) (-a) := by
      refine ⟨Set.mem_insert _ _, fun v hv hva => ?_⟩
      simp only [D5.reflSet, Set.mem_insert_iff, Set.mem_image] at hv
      rcases hv with rfl | ⟨y, hy, rfl⟩
      · exact absurd rfl hva
      · exact k2 y hy
    refine ⟨hOr, hSo, k1, ?_⟩
    intro a' hK' ha'a hperp
    have hperp' : E1.formP M a' a = 0 := by have := hP a' a; have := hP a a'; linarith
    have hfix : D2.refl M a a' = a' := by rw [ht, hperp', zero_smul, sub_zero]
    have h0 : E1.Eform χ e a a' = 0 := hK'.2 a haX (Ne.symm ha'a)
    refine ⟨?_, fun v hv hva => ?_⟩
    · simp only [D5.reflSet, Set.mem_insert_iff, Set.mem_image]
      exact Or.inr ⟨a', ⟨hK'.1, fun h => ha'a (Set.mem_singleton_iff.mp h)⟩, hfix⟩
    · simp only [D5.reflSet, Set.mem_insert_iff, Set.mem_image] at hv
      rcases hv with rfl | ⟨y, hy, rfl⟩
      · rw [HXD5Aux.E_neg_left, h0, neg_zero]
      · have hya' : y ≠ a' := fun h => hva (by rw [h]; exact hfix)
        rw [ht, HXD5Aux.E_sub_left, HXD5Aux.E_smul_left, hK'.2 y hy.1 hya', h0]; ring
