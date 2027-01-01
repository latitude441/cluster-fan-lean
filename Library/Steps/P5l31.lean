/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base044.JvS
public import Library.Base049.Main
public import Library.Base008.CH
public import Library.Base020.TauApi
public import Mathlib.Tactic.Linarith

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperThreeOne

open F16 Classical
open scoped BigOperators

noncomputable section

abbrev V (I : Type) := I →₀ ℝ
abbrev Point (I : Type) := V I × V I

section Definitions

variable {I W : Type} [Group W] {M : CoxeterMatrix I}
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

abbrev act (g : W) := F16.CoxeterSystem.geometricRepresentation cs g

/-- The class `J` has colour `false`. The geometric simple roots have norm one,
so the coroot pairing is twice the geometric form. -/
def weight [Finite W] (i : I) : V I :=
  (1 / 2 : ℝ) • (Classical.choose (F44.Bridge.exists_fundamentalWeights cs)) i

variable {cs}

/-- The map of §2, in the simple-root coordinates on its domain. -/
def lambda [Fintype I] [Finite W] (b : V I) : V I :=
  ∑ i, (if χ.colour i = false then b i else -b i) • weight cs i

def IsNegativeJ (b : V I) : Prop :=
  ∃ j, χ.colour j = false ∧ b = -simpleRoot j

/-- The truncated product of the simple reflections of `J'`. -/
def labelF [Fintype I] : V I → V I :=
  F32.tauC (F44.Bridge.to32 χ) true

def vertexF [Fintype I] (v : Point I) : Point I :=
  (labelF χ v.1, if IsNegativeJ χ v.1 then v.2 else -v.2)

def vertexAction (cs : CoxeterSystem M W) (w : W) (v : Point I) : Point I :=
  (v.1, act cs w v.2)

/-- The indices in `J \ J_T`. -/
def omitted [Fintype I] (T : Finset (V I)) : Finset I :=
  Finset.univ.filter fun j => χ.colour j = false ∧ -simpleRoot j ∉ T

/-- The product `c_(J \ J_T)` in `W`. -/
def twist [Fintype I] (T : Finset (V I)) : W :=
  (omitted χ T).noncommProd cs.simple fun i hi j hj _ =>
    χ.comm i j ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)

/-- The face `[T,g]` in the paper's weight model. -/
def face [Fintype I] [Finite W] (T : Finset (V I)) (g : W) : Finset (Point I) :=
  T.image fun b => (b, act cs g (lambda χ b))

def vertices [Fintype I] [Finite W] : Set (Point I) :=
  {v | v.1 ∈ aPos cs ∧ ∃ g : W, act cs g (lambda χ v.1) = v.2}

def CPF [Fintype I] [Finite W] : Set (Finset (Point I)) :=
  {s | ∃ T ∈ gammaC χ, ∃ g : W, s = face χ T g}

end Definitions

/-- An automorphism of a simplicial complex, given by its vertex set and faces. -/
def IsAutomorphism {A : Type} [DecidableEq A] (vertices : Set A) (faces : Set (Finset A))
    (f : A → A) : Prop :=
  Set.BijOn f vertices vertices ∧
    ∀ s : Finset A, (s : Set A) ⊆ vertices → (s ∈ faces ↔ s.image f ∈ faces)

/-- Lemma 3.1, with either choice of the distinguished colour class. -/
def Statement : Prop :=
  ∀ (I W : Type) [Fintype I] [Group W] [Finite W]
      (M : CoxeterMatrix I) (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs,
      (∀ T ∈ gammaC χ, ∀ g : W,
        (face χ T g).image (vertexF χ) = face χ (T.image (labelF χ)) (g * twist χ T) ∧
        ∀ w : W, (face χ T g).image (vertexF χ ∘ vertexAction cs w) =
          face χ (T.image (labelF χ)) (w * g * twist χ T)) ∧
      Set.MapsTo (vertexF χ) (vertices χ) (vertices χ) ∧
      IsAutomorphism (vertices χ) (CPF χ) (vertexF χ) ∧
      ∀ w : W, IsAutomorphism (vertices χ) (CPF χ) (vertexF χ ∘ vertexAction cs w)

section Proof

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

private theorem form_lambda (b : V I) (i : I) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (lambda χ b) =
      (if χ.colour i = false then b i else -b i) / 2 := by
  have hweight (k : I) :
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) (weight cs k) =
        (1 / 2 : ℝ) * (if i = k then 1 else 0) := by
    rw [weight, map_smul, smul_eq_mul,
      Classical.choose_spec (F44.Bridge.exists_fundamentalWeights cs) k i]
  rw [lambda, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, smul_eq_mul, hweight, ite_eq_left rfl, mul_one]
    ring
  · intro k _ hki
    rw [map_smul, hweight, ite_eq_right hki.symm, mul_zero, smul_zero]
  · simp

/-- The signed weight vector in terms of the library's inverse-Coxeter coordinate map. -/
private theorem lambda_eq_model (b : V I) :
    lambda χ b = -act cs (χ.prod false) (xv χ b) := by
  apply F8.CH.coordMap_injective (M := M) (F16.Glue.geometricForm_pos cs)
  funext i
  change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (lambda χ b) =
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (-act cs (χ.prod false) (xv χ b))
  rw [form_lambda, map_neg, ← F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false)]
  cases hi : χ.colour i
  · have hroot : act cs (χ.prod false) (simpleRoot i) = -simpleRoot i :=
      F20.TauApi.TauInt.prod_simpleRoot_self cs (F44.Bridge.to20 χ) hi
    rw [hroot, map_neg, LinearMap.neg_apply, neg_neg, (F44.Orth.orth cs χ b).1 i hi]
    simp
  · rw [(F44.Orth.orth cs χ b).2 i hi]
    simp [neg_div]

private theorem lambda_flip (b : V I) :
    lambda χ (act cs (χ.prod true) b) = -act cs (χ.prod false) (lambda χ b) := by
  simp only [lambda_eq_model, (F44.Bridge.x_comm cs χ b).1]

omit [Finite W] in
private theorem labelF_formula (b : V I) :
    labelF χ b = if IsNegativeJ χ b then b else act cs (χ.prod true) b := by
  change (if (∃ i, χ.colour i ≠ true ∧ b = -simpleRoot i) then b
    else act cs (χ.prod true) b) = _
  have h : (∃ i, χ.colour i ≠ true ∧ b = -simpleRoot i) ↔ IsNegativeJ χ b := by
    simp [IsNegativeJ]
  simp only [h]

private theorem labelF_eq_sphi : labelF χ = Sphi χ := by
  funext b
  exact (F44.Bridge.sphi_eq_tau cs χ b).symm

omit [Finite W] in
private theorem twist_apply (T : Finset (V I)) (v : V I) :
    act cs (twist χ T) v =
      v - ∑ i ∈ omitted χ T,
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  unfold twist
  exact F9.Bic.noncommProd_apply cs (F16.Glue.toF9 χ) false v (omitted χ T)
    (fun i hi => (Finset.mem_filter.mp hi).2.1) _

omit [Finite W] in
private theorem twist_mul_self (T : Finset (V I)) : twist χ T * twist χ T = 1 := by
  unfold twist
  exact F7.CC.noncommProd_mul_self_of_forall _ _ _ (fun i _ => cs.simple_mul_simple_self i)

private theorem twist_eq_class_on_lambda (T : Finset (V I)) (b : V I)
    (hzero : ∀ i, χ.colour i = false → -simpleRoot i ∈ T → b i = 0) :
    act cs (twist χ T) (lambda χ b) = act cs (χ.prod false) (lambda χ b) := by
  rw [twist_apply, F44.Bridge.prod_apply]
  apply congrArg (fun v : V I => lambda χ b - v)
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  · intro i hi hnot
    have hiJ := (Finset.mem_filter.mp hi).2
    have hneg : -simpleRoot i ∈ T := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ, h⟩)
    rw [form_lambda, ite_eq_left hiJ, hzero i hiJ hneg]
    simp

private theorem coeff_zero_of_compat (i : I) {b : V I}
    (hb : b ∈ aPos cs) (h : Compat χ (-simpleRoot i) b) : b i = 0 :=
  ((F49.compat_c1 cs χ).2 _ (F44.Vert.neg_simpleRoot_mem_aPos cs i) b hb 0 i rfl).mp h

private theorem twist_lambda_labelF {T : Finset (V I)} (hT : T ∈ gammaC χ)
    {b : V I} (hb : b ∈ T) :
    act cs (twist χ T) (lambda χ (labelF χ b)) =
      if IsNegativeJ χ b then lambda χ b else -lambda χ b := by
  by_cases hfixed : IsNegativeJ χ b
  · rw [ite_eq_left hfixed, labelF_formula, ite_eq_left hfixed, twist_apply,
      Finset.sum_eq_zero, sub_zero]
    intro i hi
    obtain ⟨j, _, rfl⟩ := hfixed
    obtain ⟨_, hiJ, hiT⟩ := Finset.mem_filter.mp hi
    have hne : i ≠ j := fun e => hiT (e.symm ▸ hb)
    rw [form_lambda, ite_eq_left hiJ]
    simp [simpleRoot, hne]
  · have hT' := (F44.Bridge.mem_gammaC_iff χ T).mp hT
    have hzero (i : I) (hi : χ.colour i = false) (hiT : -simpleRoot i ∈ T) : b i = 0 :=
      coeff_zero_of_compat χ i (hT'.1 hb)
        (hT'.2 _ hiT _ hb (fun he => hfixed ⟨i, hi, he.symm⟩))
    rw [ite_eq_right hfixed, labelF_formula, ite_eq_right hfixed, lambda_flip, map_neg,
      ← twist_eq_class_on_lambda χ T b hzero, ← F16.Glue.geometricRepresentation_mul_apply,
      twist_mul_self, F16.Glue.geometricRepresentation_one_apply]

private theorem vertex_image {T : Finset (V I)} (hT : T ∈ gammaC χ)
    {b : V I} (hb : b ∈ T) (g : W) :
    vertexF χ (b, act cs g (lambda χ b)) =
      (labelF χ b, act cs (g * twist χ T) (lambda χ (labelF χ b))) := by
  unfold vertexF
  rw [F16.Glue.geometricRepresentation_mul_apply, twist_lambda_labelF χ hT hb]
  by_cases h : IsNegativeJ χ b <;> simp [h]

private theorem F_face {T : Finset (V I)} (hT : T ∈ gammaC χ) (g : W) :
    (face χ T g).image (vertexF χ) = face χ (T.image (labelF χ)) (g * twist χ T) := by
  unfold face
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun b hb => vertex_image χ hT hb g

private theorem action_face (T : Finset (V I)) (g w : W) :
    (face χ T g).image (vertexAction cs w) = face χ T (w * g) := by
  unfold face
  rw [Finset.image_image]
  apply Finset.image_congr
  intro b _
  change (b, act cs w (act cs g (lambda χ b))) = (b, act cs (w * g) (lambda χ b))
  rw [F16.Glue.geometricRepresentation_mul_apply]

private theorem F_vertices : Set.MapsTo (vertexF χ) (vertices χ) (vertices χ) := by
  rintro ⟨b, y⟩ ⟨hb, g, hy⟩
  change act cs g (lambda χ b) = y at hy
  change b ∈ aPos cs at hb
  subst y
  have hT := F44.Vert.singleton_mem_gammaC cs χ hb
  rw [vertex_image χ hT (Finset.mem_singleton_self b) g]
  refine ⟨?_, g * twist χ {b}, rfl⟩
  rw [labelF_eq_sphi]
  exact F44.Bridge.sphi_mem_aPos cs χ hb

private theorem F_inverse : Set.LeftInvOn (vertexF χ) (vertexF χ) (vertices χ) := by
  rintro ⟨b, y⟩ hb
  have hlabel : labelF χ (labelF χ b) = b := by
    rw [labelF_eq_sphi]
    exact F44.Bridge.sphi_sphi cs χ hb.1
  have hfixed : IsNegativeJ χ (labelF χ b) ↔ IsNegativeJ χ b := by
    constructor
    · intro h
      have he : labelF χ (labelF χ b) = labelF χ b :=
        (labelF_formula χ (labelF χ b)).trans (ite_eq_left h)
      simpa only [he.symm.trans hlabel] using h
    · intro h
      have he : labelF χ b = b := (labelF_formula χ b).trans (ite_eq_left h)
      rwa [he]
  change (labelF χ (labelF χ b),
      if IsNegativeJ χ (labelF χ b) then (if IsNegativeJ χ b then y else -y)
        else -(if IsNegativeJ χ b then y else -y)) = (b, y)
  by_cases h : IsNegativeJ χ b
  · simp [hlabel, h, hfixed.mpr h]
  · simp [hlabel, h, mt hfixed.mp h]

private theorem F_faces (hirr : IsIrreducible M) {s : Finset (Point I)}
    (hs : s ∈ CPF χ) : s.image (vertexF χ) ∈ CPF χ := by
  rcases hs with ⟨T, hT, g, rfl⟩
  refine ⟨T.image (labelF χ), ?_, g * twist χ T, F_face χ hT g⟩
  rw [labelF_eq_sphi]
  exact F44.JvS.sphi_gammaC cs hirr χ T hT

private theorem action_vertices (w : W) :
    Set.MapsTo (vertexAction cs w) (vertices χ) (vertices χ) := by
  rintro ⟨b, y⟩ ⟨hb, g, hy⟩
  change act cs g (lambda χ b) = y at hy
  change b ∈ aPos cs at hb
  subst y
  exact ⟨hb, w * g, F16.Glue.geometricRepresentation_mul_apply cs w g (lambda χ b)⟩

private theorem action_faces (w : W) {s : Finset (Point I)}
    (hs : s ∈ CPF χ) : s.image (vertexAction cs w) ∈ CPF χ := by
  rcases hs with ⟨T, hT, g, rfl⟩
  exact ⟨T, hT, w * g, action_face χ T g w⟩

end Proof

private theorem automorphism_of_inverse {A : Type} [DecidableEq A]
    {V : Set A} {C : Set (Finset A)}
    {f g : A → A} (hf : Set.MapsTo f V V) (hg : Set.MapsTo g V V)
    (hgf : Set.LeftInvOn g f V) (hfg : Set.LeftInvOn f g V)
    (hfC : ∀ {s : Finset A}, s ∈ C → s.image f ∈ C)
    (hgC : ∀ {s : Finset A}, s ∈ C → s.image g ∈ C) : IsAutomorphism V C f := by
  refine ⟨⟨hf, hgf.injOn, hfg.surjOn hg⟩, fun s hs => ⟨hfC, fun h => ?_⟩⟩
  have he : (s.image f).image g = s := by
    rw [Finset.image_image]
    calc
      s.image (g ∘ f) = s.image id := Finset.image_congr fun a ha => hgf (hs ha)
      _ = s := Finset.image_id
  simpa only [he] using hgC h

private theorem automorphism_comp {A : Type} [DecidableEq A]
    {V : Set A} {C : Set (Finset A)}
    {f g : A → A} (hf : IsAutomorphism V C f) (hg : IsAutomorphism V C g) :
    IsAutomorphism V C (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, fun s hs => ?_⟩
  have hsubset : (s.image g : Set A) ⊆ V := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    exact hg.1.1 (hs hx)
  rw [← Finset.image_image]
  exact (hg.2 s hs).trans (hf.2 _ hsubset)

/-- Lemma 3.1 in the fundamental-weight model. -/
theorem lemma_3_1 : Statement := by
  intro I W _ _ _ M cs hirr χ
  have hF : IsAutomorphism (vertices χ) (CPF χ) (vertexF χ) :=
    automorphism_of_inverse (F_vertices χ) (F_vertices χ) (F_inverse χ) (F_inverse χ)
      (fun hs => F_faces χ hirr hs) (fun hs => F_faces χ hirr hs)
  have hW (w : W) : IsAutomorphism (vertices χ) (CPF χ) (vertexAction cs w) := by
    refine automorphism_of_inverse (action_vertices χ w) (action_vertices χ w⁻¹)
      ?_ ?_ (fun hs => action_faces χ w hs) (fun hs => action_faces χ w⁻¹ hs)
    · rintro ⟨b, y⟩ _
      change (b, act cs w⁻¹ (act cs w y)) = (b, y)
      rw [F16.Glue.geometricRepresentation_inv_apply_apply]
    · rintro ⟨b, y⟩ _
      change (b, act cs w (act cs w⁻¹ y)) = (b, y)
      rw [F16.Glue.geometricRepresentation_apply_inv_apply]
  refine ⟨fun T hT g => ⟨F_face χ hT g, fun w => ?_⟩, F_vertices χ, hF,
    fun w => automorphism_comp hF (hW w)⟩
  rw [← Finset.image_image, action_face, F_face χ hT]

end

end PaperThreeOne
