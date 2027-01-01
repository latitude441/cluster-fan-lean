/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Main
public import Library.Tools084.Main
public import Library.Base047.Shared
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace CosetBridge

open F9

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

abbrev V (B : Type*) := B →₀ ℝ
abbrev form (M : CoxeterMatrix B) := F9.CoxeterMatrix.geometricForm M
abbrev act (cs : CoxeterSystem M W) := F9.CoxeterSystem.geometricRepresentation cs

/-- A negative simple root, or a root with a colour in `1,…,m` (stored from zero). -/
abbrev Label (B : Type*) (m : ℕ) := B ⊕ (V B × Fin m)

def root {m : ℕ} : Label B m → V B
  | .inl i => -simpleRoot i
  | .inr (b, _) => b

def valid (cs : CoxeterSystem M W) {m : ℕ} : Label B m → Prop
  | .inl _ => True
  | .inr (b, _) => b ∈ positiveRoots cs

section FiniteIndex

variable [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

abbrev cJ : W := χ.prod false
abbrev cK : W := χ.prod true
abbrev gamma : W := cK χ * cJ χ

open Classical in
/-- The truncated action of one colour class on almost-positive roots. -/
def truncated (colour : Bool) (b : V B) : V B :=
  if ∃ i, χ.colour i ≠ colour ∧ b = -simpleRoot i then b
  else act cs (χ.prod colour) b

open Classical in
def firstColour {m : ℕ} (hm : 0 < m) (b : V B) : Label B m :=
  if hb : ∃ i : B, b = -simpleRoot i then .inl (Classical.choose hb)
  else .inr (b, ⟨0, hm⟩)

def rotation {m : ℕ} (hm : 0 < m) (a : Label B m) : Label B m :=
  match a with
  | .inl i => firstColour hm (truncated χ true (truncated χ false (-simpleRoot i)))
  | .inr (b, k) =>
    if hk : k.val + 1 < m then .inr (b, ⟨k.val + 1, hk⟩)
    else firstColour hm (truncated χ true (truncated χ false b))

def compatible {m : ℕ} (hm : 0 < m) (a b : Label B m) : Prop :=
  ∀ (k : ℕ) (i : B),
    (((rotation χ hm)^[k]) a = .inl i → root (((rotation χ hm)^[k]) b) i = 0) ∧
    (((rotation χ hm)^[k]) b = .inl i → root (((rotation χ hm)^[k]) a) i = 0)

def IsFace {m : ℕ} (hm : 0 < m) (f : Finset (Label B m)) : Prop :=
  (∀ a ∈ f, valid cs a) ∧ (∀ a ∈ f, ∀ b ∈ f, a ≠ b → compatible χ hm a b)

/-- The index `s` starts at zero, so the first slice consists of `J`. -/
def sliceRoot (s : ℕ) (i : B) : V B :=
  act cs (altProd (cJ χ) (cK χ) s) (simpleRoot i)

def position {m : ℕ} : Label B m → ℕ
  | .inl i => if χ.colour i then 0 else m * χ.order + 1
  | .inr (b, k) =>
    (sInf {s : ℕ | s < χ.order ∧ ∃ i, χ.colour i = (s % 2 == 1) ∧
      sliceRoot χ s i = b}) + 1 + k.val * χ.order

/-- Increasing slice and colour order, allowing any fixed ordering within a slice. -/
def ordered {m : ℕ} (f : Finset (Label B m)) : List (Label B m) :=
  f.toList.mergeSort (fun a b => decide (position χ a ≤ position χ b))

/-- The unique reflection in the root on valid labels. -/
def rootReflection (cs : CoxeterSystem M W) (b : V B) : W :=
  Classical.epsilon (IsRootReflection cs b)

def u {m : ℕ} (f : Finset (Label B m)) : W :=
  ((ordered χ f).map (fun a => rootReflection cs (root a))).prod

open Classical in
/-- The weight normalization of the paper. The canonical simple roots have square norm one. -/
def omega (M : CoxeterMatrix B) (i : B) : V B :=
  (1 / 2 : ℝ) • (Classical.epsilon (IsFundamentalWeights M)) i

def lambdaRoot (b : V B) : V B :=
  (∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false), b j • omega M j) -
  ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = true), b i • omega M i

def lambda {m : ℕ} (a : Label B m) : V B := lambdaRoot χ (root a)

def X {m : ℕ} (f : Finset (Label B m)) : Submodule ℝ (V B) :=
  Submodule.span ℝ (lambda χ '' (↑f : Set (Label B m)))

def rootSpan {m : ℕ} (f : Finset (Label B m)) : Submodule ℝ (V B) :=
  Submodule.span ℝ (root '' (↑f : Set (Label B m)))

def Fix (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (V B) :=
  LinearMap.ker (act cs w - LinearMap.id)

/-- The upper bound in absolute order. The lower bound `1` holds for every element. -/
def noncrossing (w : W) : Prop :=
  reflLength cs w + reflLength cs (w⁻¹ * gamma χ) = reflLength cs (gamma χ)

/-- The conditions on the reflection product in Definitions 2.14–2.18. -/
def IsParkingProduct {m : ℕ} (f : Finset (Label B m)) (w : W) : Prop :=
  noncrossing χ w ∧ reflLength cs w = f.card ∧
    Fix cs w = (form M).orthogonal (rootSpan f)

/-- The reflection product chosen by the cited definition. -/
def p {m : ℕ} (f : Finset (Label B m)) : W :=
  Classical.epsilon (IsParkingProduct χ f)

def pointwiseStabilizer (cs : CoxeterSystem M W) (Y : Submodule ℝ (V B)) : Subgroup W where
  carrier := {w | ∀ v ∈ Y, act cs w v = v}
  one_mem' := fun v _ => F9.Glue.geometricRepresentation_one_apply cs v
  mul_mem' := by
    intro a b ha hb v hv
    rw [F9.Glue.geometricRepresentation_mul_apply, hb v hv, ha v hv]
  inv_mem' := by
    intro a ha v hv
    calc
      act cs a⁻¹ v = act cs a⁻¹ (act cs a v) := congrArg _ (ha v hv).symm
      _ = v := F9.Glue.geometricRepresentation_inv_apply_apply cs a v

def W_f {m : ℕ} (f : Finset (Label B m)) : Subgroup W :=
  pointwiseStabilizer cs (X χ f)

def Wf {m : ℕ} (f : Finset (Label B m)) : Subgroup W :=
  pointwiseStabilizer cs (Fix cs (cK χ * p χ f * cJ χ))

end FiniteIndex

/-- The full stabilizer sentence, with the defining specification and identification of `p`. -/
def Statement : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Finite W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), IsIrreducible M →
    ∀ (m : ℕ) (hm : 0 < m) (f : Finset (Label B m)), IsFace χ hm f →
      IsParkingProduct χ f (p χ f) ∧ p χ f = u χ f ∧ Wf χ f = W_f χ f

section LinearAlgebra

variable [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "G" => form M
local notation "σ" => act cs

open Classical in
theorem omega_pair (cs : CoxeterSystem M W) (i j : B) :
    G (simpleRoot j) (omega M i) = if j = i then 1 / 2 else 0 := by
  classical
  have h : IsFundamentalWeights M (Classical.epsilon (IsFundamentalWeights M)) :=
    Classical.epsilon_spec (F9.Glue.exists_isFundamentalWeights cs)
  have hij := h i j
  change G (simpleRoot j) ((1 / 2 : ℝ) • Classical.epsilon (IsFundamentalWeights M) i) = _
  rw [map_smul, hij]
  split <;> simp

theorem lambda_pair (b : V B) (i : B) :
    G (simpleRoot i) (lambdaRoot χ b) = if χ.colour i then -b i / 2 else b i / 2 := by
  classical
  simp only [lambdaRoot, map_sub, map_sum, map_smul, omega_pair cs]
  have h (c : Bool) :
      (∑ j ∈ Finset.univ.filter (fun j => χ.colour j = c),
        b j • (if i = j then (1 / 2 : ℝ) else 0)) =
        if χ.colour i = c then b i / 2 else 0 := by
    simp only [smul_eq_mul, mul_ite, mul_zero, mul_one_div]
    rw [Finset.sum_ite_eq]
    simp
  rw [h false, h true]
  cases χ.colour i <;> simp [neg_div]

def lambdaLinear : V B →ₗ[ℝ] V B where
  toFun := lambdaRoot χ
  map_add' := by
    intro v w
    simp only [lambdaRoot, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro a v
    simp only [lambdaRoot, Finsupp.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, smul_sub, Finset.smul_sum]

/-- The linear map sending a root to the vector `x(a)` in equation (2). -/
def xLinear : V B →ₗ[ℝ] V B := (σ (cK χ)).comp (lambdaLinear χ)

theorem class_inverse (b : Bool) : (χ.prod b)⁻¹ = χ.prod b :=
  inv_eq_of_mul_eq_one_right (F9.Bic.prod_mul_self' cs χ b)

theorem gamma_inverse : (gamma χ)⁻¹ = cJ χ * cK χ := by
  rw [gamma, mul_inv_rev, class_inverse χ, class_inverse χ]

def D : V B →ₗ[ℝ] V B := LinearMap.id - σ (gamma χ)⁻¹

theorem D_x (b : V B) : D χ (xLinear χ b) = b := by
  classical
  change σ (cK χ) (lambdaRoot χ b) -
    σ (gamma χ)⁻¹ (σ (cK χ) (lambdaRoot χ b)) = b
  have hK : σ (gamma χ)⁻¹ (σ (cK χ) (lambdaRoot χ b)) =
      σ (cJ χ) (lambdaRoot χ b) := by
    rw [gamma_inverse, ← F9.Glue.geometricRepresentation_mul_apply, mul_assoc,
      F9.Bic.prod_mul_self', mul_one]
  rw [hK, F9.Bic.prod_apply', F9.Bic.prod_apply']
  ext i
  simp only [Finsupp.sub_apply, F9.L0.sum_smul_simpleRoot_apply, Finset.mem_filter,
    Finset.mem_univ, true_and, lambda_pair χ]
  cases χ.colour i <;> simp <;> ring

theorem D_injective : Function.Injective (D χ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change v - σ (gamma χ)⁻¹ v = 0 at hv
  have he := congrArg (σ (gamma χ)) (sub_eq_zero.mp hv)
  exact F9.lemma0_fix cs χ v (he.trans (F9.Glue.geometricRepresentation_apply_inv_apply cs _ v))

theorem x_D (v : V B) : xLinear χ (D χ v) = v :=
  D_injective χ (D_x χ (D χ v))

theorem x_injective : Function.Injective (xLinear χ) := fun _ _ h => by
  simpa only [D_x χ] using congrArg (D χ) h

def E (a b : V B) : ℝ := G a (xLinear χ b)

theorem inverse_x (b : V B) : σ (gamma χ)⁻¹ (xLinear χ b) = xLinear χ b - b := by
  have h : xLinear χ b - σ (gamma χ)⁻¹ (xLinear χ b) = b := D_x χ b
  exact (sub_sub_cancel (xLinear χ b) (σ (gamma χ)⁻¹ (xLinear χ b))).symm.trans
    (congrArg (fun v => xLinear χ b - v) h)

theorem E_add_swap (a b : V B) : E χ a b + E χ b a = G a b := by
  have hp := F9.Glue.geometricForm_geometricRepresentation cs (gamma χ)⁻¹
    (xLinear χ a) (xLinear χ b)
  rw [inverse_x χ, inverse_x χ] at hp
  simp only [map_sub, LinearMap.sub_apply] at hp
  unfold E
  rw [F9.Glue.geometricForm_comm (xLinear χ a) b] at hp
  linarith

theorem rootReflection_apply {b : V B} (hb : b ∈ roots cs) (v : V B) :
    σ (rootReflection cs b) v = v - (2 * G b v) • b := by
  obtain ⟨w, i, hi⟩ := hb
  have hex : ∃ t, IsRootReflection cs b t := ⟨_, w, i, hi, rfl⟩
  obtain ⟨w', i', hr, ht⟩ := Classical.epsilon_spec hex
  change σ (rootReflection cs b) v = _
  have he : rootReflection cs b = w' * cs.simple i' * w'⁻¹ := ht
  rw [he, F9.Glue.geometricRepresentation_conj_apply, hr]

theorem root_norm {b : V B} (hb : b ∈ roots cs) : G b b = 1 := by
  obtain ⟨w, i, rfl⟩ := hb
  exact F9.Glue.geometricForm_root_self cs w i

theorem E_self {b : V B} (hb : b ∈ roots cs) : E χ b b = 1 / 2 := by
  linarith [E_add_swap χ b b, root_norm hb]

theorem root_of_valid {m : ℕ} {a : Label B m} (ha : valid cs a) : root a ∈ roots cs := by
  cases a with
  | inl i => exact (F9.Glue.neg_mem_roots_iff cs _).mpr (F9.Glue.simpleRoot_mem_roots cs i)
  | inr q => exact ha.1

def reflectWord (cs : CoxeterSystem M W) (l : List (V B)) : W :=
  (l.map (rootReflection cs)).prod

def wordSpan (l : List (V B)) : Submodule ℝ (V B) :=
  Submodule.span ℝ {b | b ∈ l}

@[simp] theorem mem_Fix (w : W) (v : V B) : v ∈ Fix cs w ↔ σ w v = v := by
  simp [Fix, sub_eq_zero]

theorem reflectWord_fix (l : List (V B)) (hroot : ∀ b ∈ l, b ∈ roots cs) (v : V B)
    (hv : ∀ b ∈ l, G b v = 0) : σ (reflectWord cs l) v = v := by
  induction l with
  | nil => exact F9.Glue.geometricRepresentation_one_apply cs v
  | cons a l ih =>
    change σ (rootReflection cs a * reflectWord cs l) v = v
    rw [F9.Glue.geometricRepresentation_mul_apply,
      ih (fun b hb => hroot b (List.mem_cons_of_mem _ hb))
        (fun b hb => hv b (List.mem_cons_of_mem _ hb)),
      rootReflection_apply (hroot a (by simp)), hv a (by simp), mul_zero, zero_smul, sub_zero]

theorem word_displacement (l : List (V B)) (hroot : ∀ b ∈ l, b ∈ roots cs)
    (v : V B) : σ (reflectWord cs l) v - v ∈ wordSpan l := by
  induction l with
  | nil =>
    simp [reflectWord]
  | cons a l ih =>
    have htail : ∀ b ∈ l, b ∈ roots cs := fun b hb => hroot b (List.mem_cons_of_mem _ hb)
    have hh : a ∈ wordSpan (a :: l) := Submodule.subset_span (by simp)
    have hle : wordSpan l ≤ wordSpan (a :: l) :=
      Submodule.span_mono (fun _ hb => List.mem_cons_of_mem _ hb)
    let y := σ (reflectWord cs l) v
    change σ (rootReflection cs a * reflectWord cs l) v - v ∈ _
    rw [F9.Glue.geometricRepresentation_mul_apply, rootReflection_apply (hroot a (by simp))]
    change y - (2 * G a y) • a - v ∈ _
    rw [show y - (2 * G a y) • a - v = (y - v) - (2 * G a y) • a by abel]
    exact Submodule.sub_mem _ (hle (ih htail)) (Submodule.smul_mem _ _ hh)

/-- Applying the product to `γ⁻¹ x(b)` gives `x(b)` for every root in the word. -/
theorem word_on_x (l : List (V B)) (hroot : ∀ b ∈ l, b ∈ roots cs)
    (hE : l.Pairwise (fun a b => E χ a b = 0)) :
    ∀ b ∈ l, σ (reflectWord cs l) (σ (gamma χ)⁻¹ (xLinear χ b)) = xLinear χ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hroot a (by simp)
    have htail : ∀ b ∈ l, b ∈ roots cs := fun b hb => hroot b (List.mem_cons_of_mem _ hb)
    obtain ⟨hzero, hpair⟩ := List.pairwise_cons.mp hE
    intro b hb
    change σ (rootReflection cs a * reflectWord cs l) _ = _
    rw [F9.Glue.geometricRepresentation_mul_apply]
    rcases List.mem_cons.mp hb with he | hb
    · subst b
      rw [reflectWord_fix l htail _ (fun d hd => by
            rw [inverse_x χ, map_sub]
            change E χ d a - G d a = 0
            linarith [hzero d hd, E_add_swap χ d a]),
          rootReflection_apply ha, inverse_x χ, map_sub, root_norm ha]
      change xLinear χ a - a - (2 * (E χ a a - 1)) • a = _
      rw [E_self χ ha, show (2 : ℝ) * (1 / 2 - 1) = -1 by norm_num, neg_one_smul]
      abel
    · rw [ih htail hpair b hb, rootReflection_apply ha]
      change xLinear χ b - (2 * E χ a b) • a = _
      rw [hzero b hb, mul_zero, zero_smul, sub_zero]

theorem form_symm : (G).IsSymm := ⟨fun a b => F9.Glue.geometricForm_comm a b⟩

theorem form_eq_zero (cs : CoxeterSystem M W) {v : V B} (h : G v v = 0) : v = 0 := by
  by_contra hn
  linarith [F9.Glue.geometricForm_pos cs v hn]

theorem form_nondegenerate (cs : CoxeterSystem M W) : (G).Nondegenerate :=
  ⟨fun v h => form_eq_zero cs (h v), fun v h => form_eq_zero cs (h v)⟩

def Mov (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (V B) :=
  LinearMap.range (act cs w - LinearMap.id)

theorem Fix_eq_perp_Mov (w : W) : Fix cs w = (G).orthogonal (Mov cs w) := by
  ext v
  rw [mem_Fix, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hv
    rintro _ ⟨y, rfl⟩
    change G (σ w y - y) v = 0
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    simpa only [hv] using F9.Glue.geometricForm_geometricRepresentation cs w y v
  · intro hv
    have hd : σ w v - v ∈ Mov cs w := ⟨v, rfl⟩
    have h₁ := hv _ hd
    have h₂ := F9.Glue.geometricForm_geometricRepresentation cs w v v
    have hc := F9.Glue.geometricForm_comm (M := M) v (σ w v)
    have hz : G (σ w v - v) (σ w v - v) = 0 := by
      simp only [map_sub, LinearMap.sub_apply] at h₁ ⊢
      linarith
    exact sub_eq_zero.mp (form_eq_zero cs hz)

theorem Fix_gamma : Fix cs (gamma χ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  exact F9.lemma0_fix cs χ v ((mem_Fix (gamma χ) v).mp hv)

def actEquiv (cs : CoxeterSystem M W) (w : W) : V B ≃ₗ[ℝ] V B where
  __ := act cs w
  invFun := act cs w⁻¹
  left_inv := F9.Glue.geometricRepresentation_inv_apply_apply cs w
  right_inv := F9.Glue.geometricRepresentation_apply_inv_apply cs w

def xEquiv : V B ≃ₗ[ℝ] V B where
  __ := xLinear χ
  invFun := D χ
  left_inv := D_x χ
  right_inv := x_D χ

theorem Fix_conj (a w : W) :
    Fix cs (a * w * a⁻¹) = (Fix cs w).map (σ a) := by
  ext v
  constructor
  · intro hv
    rw [mem_Fix] at hv
    refine ⟨σ a⁻¹ v, (mem_Fix w _).2 ?_, F9.Glue.geometricRepresentation_apply_inv_apply cs a v⟩
    have h := congrArg (σ a⁻¹) hv
    rw [← F9.Glue.geometricRepresentation_mul_apply,
      show a⁻¹ * (a * w * a⁻¹) = w * a⁻¹ by group,
      F9.Glue.geometricRepresentation_mul_apply] at h
    exact h
  · rintro ⟨y, hy, rfl⟩
    rw [mem_Fix, ← F9.Glue.geometricRepresentation_mul_apply,
      show a * w * a⁻¹ * a = a * w by group,
      F9.Glue.geometricRepresentation_mul_apply, (mem_Fix w _).1 hy]

theorem complement_rank (w : W) :
    Module.finrank ℝ (Fix cs (gamma χ * w⁻¹)) =
      Module.finrank ℝ (Fix cs (w⁻¹ * gamma χ)) := by
  rw [← show gamma χ * w⁻¹ * gamma χ * (gamma χ)⁻¹ = gamma χ * w⁻¹ by group]
  rw [← show gamma χ * (w⁻¹ * gamma χ) = gamma χ * w⁻¹ * gamma χ by group, Fix_conj]
  exact LinearEquiv.finrank_map_eq (actEquiv cs (gamma χ)) _

theorem left_complement_fix (w : W) (v : V B) :
    v ∈ Fix cs (gamma χ * w⁻¹) ↔ σ w⁻¹ v = σ (gamma χ)⁻¹ v := by
  rw [mem_Fix, F9.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro h
    simpa only [F9.Glue.geometricRepresentation_inv_apply_apply] using congrArg (σ (gamma χ)⁻¹) h
  · intro h
    rw [h, F9.Glue.geometricRepresentation_apply_inv_apply]

theorem left_complement_le (w : W) :
    Fix cs (gamma χ * w⁻¹) ≤ (Mov cs w).map (xLinear χ) := by
  intro v hv
  have h := (left_complement_fix χ w v).1 hv
  refine ⟨D χ v, ⟨σ w⁻¹ v, ?_⟩, x_D χ v⟩
  change σ w (σ w⁻¹ v) - σ w⁻¹ v = v - σ (gamma χ)⁻¹ v
  rw [F9.Glue.geometricRepresentation_apply_inv_apply, h]

theorem word_Mov_and_complement (l : List (V B)) (hroot : ∀ b ∈ l, b ∈ roots cs)
    (hE : l.Pairwise (fun a b => E χ a b = 0)) :
    Mov cs (reflectWord cs l) = wordSpan l ∧
      Fix cs (gamma χ * (reflectWord cs l)⁻¹) = (wordSpan l).map (xLinear χ) := by
  have hm : Mov cs (reflectWord cs l) = wordSpan l := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact word_displacement l hroot v
    · rw [wordSpan, Submodule.span_le]
      intro b hb
      refine ⟨σ (gamma χ)⁻¹ (xLinear χ b), ?_⟩
      change σ (reflectWord cs l) (σ (gamma χ)⁻¹ (xLinear χ b)) -
          σ (gamma χ)⁻¹ (xLinear χ b) = b
      rw [word_on_x χ l hroot hE b hb, inverse_x χ]
      abel
  refine ⟨hm, le_antisymm (hm ▸ left_complement_le χ (reflectWord cs l)) ?_⟩
  rw [Submodule.map_le_iff_le_comap, wordSpan, Submodule.span_le]
  intro b hb
  change xLinear χ b ∈ Fix cs (gamma χ * (reflectWord cs l)⁻¹)
  rw [left_complement_fix]
  have he := congrArg (σ (reflectWord cs l)⁻¹) (word_on_x χ l hroot hE b hb)
  simpa only [F9.Glue.geometricRepresentation_inv_apply_apply] using he.symm

theorem triangular_independent (n : ℕ) (b : Fin n → V B)
    (hb : ∀ i, b i ∈ roots cs) (hE : ∀ i j, i < j → E χ (b i) (b j) = 0) :
    LinearIndependent ℝ b := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [← Fin.cons_self_tail b, linearIndependent_finCons]
    refine ⟨ih _ (fun i => hb i.succ) (fun i j hij => hE _ _ (Fin.succ_lt_succ_iff.mpr hij)), ?_⟩
    intro hmem
    let L := (G (b 0)).comp (xLinear χ)
    have hle : Submodule.span ℝ (Set.range (Fin.tail b)) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hE 0 j.succ (Fin.succ_pos j)
    have hz : E χ (b 0) (b 0) = 0 := hle hmem
    linarith [E_self χ (hb 0)]

theorem wordSpan_rank (l : List (V B)) (hroot : ∀ b ∈ l, b ∈ roots cs)
    (hE : l.Pairwise (fun a b => E χ a b = 0)) :
    Module.finrank ℝ (wordSpan l) = l.length := by
  have hli := triangular_independent χ l.length l.get
    (fun i => hroot _ (List.get_mem _ _)) (fun _ _ hij => hE.rel_get_of_lt hij)
  have he : {b | b ∈ l} = Set.range l.get := Set.ext fun _ => List.mem_iff_get
  rw [wordSpan, he, finrank_span_eq_card hli, Fintype.card_fin]

theorem word_noncrossing (l : List (V B)) (hroot : ∀ b ∈ l, b ∈ roots cs)
    (hE : l.Pairwise (fun a b => E χ a b = 0)) :
    noncrossing χ (reflectWord cs l) ∧ reflLength cs (reflectWord cs l) = l.length ∧
      Fix cs (reflectWord cs l) = (G).orthogonal (wordSpan l) := by
  obtain ⟨hm, hk⟩ := word_Mov_and_complement χ l hroot hE
  have hr := wordSpan_rank χ l hroot hE
  have hu : reflLength cs (reflectWord cs l) = l.length := by
    rw [F9.carter_reflLength]
    change Module.finrank ℝ (Mov cs (reflectWord cs l)) = l.length
    rw [hm, hr]
  have hg := F9.carter_reflLength_add_finrank_ker cs (gamma χ)
  change reflLength cs (gamma χ) + Module.finrank ℝ (Fix cs (gamma χ)) = _ at hg
  rw [Fix_gamma χ, finrank_bot, add_zero] at hg
  have hc := F9.carter_reflLength_add_finrank_ker cs ((reflectWord cs l)⁻¹ * gamma χ)
  change reflLength cs ((reflectWord cs l)⁻¹ * gamma χ) +
    Module.finrank ℝ (Fix cs ((reflectWord cs l)⁻¹ * gamma χ)) = _ at hc
  rw [← complement_rank χ, hk, show (wordSpan l).map (xLinear χ) =
    (wordSpan l).map (xEquiv χ).toLinearMap from rfl, LinearEquiv.finrank_map_eq, hr] at hc
  refine ⟨?_, hu, (Fix_eq_perp_Mov (cs := cs) _).trans (congrArg (G).orthogonal hm)⟩
  unfold noncrossing
  omega

theorem act_inv_of_fixed {w : W} {v : V B} (hv : σ w v = v) : σ w⁻¹ v = v :=
  (congrArg (σ w⁻¹) hv).symm.trans (F9.Glue.geometricRepresentation_inv_apply_apply cs w v)

theorem noncrossing_fixed_sum (w : W) (hw : noncrossing χ w) :
    Fix cs w ⊔ Fix cs (gamma χ * w⁻¹) = ⊤ := by
  have hbot : Fix cs w ⊓ Fix cs (gamma χ * w⁻¹) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h₁ := (mem_Fix w v).mp (Submodule.mem_inf.mp hv).1
    have h₂ := (mem_Fix (gamma χ * w⁻¹) v).mp (Submodule.mem_inf.mp hv).2
    rw [F9.Glue.geometricRepresentation_mul_apply, act_inv_of_fixed h₁] at h₂
    exact F9.lemma0_fix cs χ v h₂
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (Fix cs w) (Fix cs (gamma χ * w⁻¹))
  rw [hbot, finrank_bot, add_zero, complement_rank χ] at hd
  have h₁ := F9.carter_reflLength_add_finrank_ker cs w
  have h₂ := F9.carter_reflLength_add_finrank_ker cs (w⁻¹ * gamma χ)
  have h₃ := F9.carter_reflLength_add_finrank_ker cs (gamma χ)
  change _ + Module.finrank ℝ (Fix cs w) = _ at h₁
  change _ + Module.finrank ℝ (Fix cs (w⁻¹ * gamma χ)) = _ at h₂
  change _ + Module.finrank ℝ (Fix cs (gamma χ)) = _ at h₃
  rw [Fix_gamma χ, finrank_bot, add_zero] at h₃
  unfold noncrossing at hw
  apply Submodule.eq_top_of_finrank_eq
  rw [hd, Module.finrank_finsupp_self]
  omega

theorem noncrossing_eq_of_Fix {q q' : W} (hq : noncrossing χ q)
    (hq' : noncrossing χ q') (hF : Fix cs q = Fix cs q') : q = q' := by
  have hM : Mov cs q = Mov cs q' := by
    have h := congrArg (G).orthogonal hF
    rw [Fix_eq_perp_Mov, Fix_eq_perp_Mov,
      (G).orthogonal_orthogonal (form_nondegenerate cs) form_symm.isRefl,
      (G).orthogonal_orthogonal (form_nondegenerate cs) form_symm.isRefl] at h
    exact h
  have hd (w : W) (hw : noncrossing χ w) :
      Module.finrank ℝ (Fix cs (gamma χ * w⁻¹)) = Module.finrank ℝ (Mov cs w) := by
    rw [complement_rank χ, Mov, ← F9.carter_reflLength]
    have h₁ := F9.carter_reflLength_add_finrank_ker cs (w⁻¹ * gamma χ)
    have h₂ := F9.carter_reflLength_add_finrank_ker cs (gamma χ)
    change _ + Module.finrank ℝ (Fix cs (w⁻¹ * gamma χ)) = _ at h₁
    change _ + Module.finrank ℝ (Fix cs (gamma χ)) = _ at h₂
    rw [Fix_gamma χ, finrank_bot, add_zero] at h₂
    unfold noncrossing at hw
    omega
  have he (w : W) (hw : noncrossing χ w) :
      Fix cs (gamma χ * w⁻¹) = (Mov cs w).map (xLinear χ) := by
    apply Submodule.eq_of_le_of_finrank_le (left_complement_le χ w)
    rw [hd w hw]
    exact le_of_eq (LinearEquiv.finrank_map_eq (xEquiv χ) _)
  have hK : Fix cs (gamma χ * q⁻¹) = Fix cs (gamma χ * q'⁻¹) := by rw [he q hq, he q' hq', hM]
  apply inv_injective
  apply F9.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro v
  have hv : v ∈ Fix cs q ⊔ Fix cs (gamma χ * q⁻¹) := by rw [noncrossing_fixed_sum χ q hq]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  have ha' : a ∈ Fix cs q' := hF ▸ ha
  have hb' : b ∈ Fix cs (gamma χ * q'⁻¹) := hK ▸ hb
  rw [map_add, map_add, act_inv_of_fixed ((mem_Fix q a).mp ha),
    act_inv_of_fixed ((mem_Fix q' a).mp ha'), (left_complement_fix χ q b).1 hb,
    (left_complement_fix χ q' b).1 hb']

theorem parking_fix_iff (w : W) (v : V B) :
    v ∈ Fix cs (cK χ * w * cJ χ) ↔ σ (cK χ) v ∈ Fix cs (gamma χ * w⁻¹) := by
  have hk (z : V B) : σ (cK χ) (σ (cK χ) z) = z := by
    rw [← F9.Glue.geometricRepresentation_mul_apply, F9.Bic.prod_mul_self',
      F9.Glue.geometricRepresentation_one_apply]
  have hg : σ (gamma χ)⁻¹ (σ (cK χ) v) = σ (cJ χ) v := by
    rw [gamma_inverse, F9.Glue.geometricRepresentation_mul_apply, hk]
  rw [left_complement_fix, hg, mem_Fix, F9.Glue.geometricRepresentation_mul_apply,
    F9.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro h
    have h' := congrArg (σ (cK χ)) h
    rw [hk] at h'
    rw [← h', F9.Glue.geometricRepresentation_inv_apply_apply]
  · intro h
    rw [← h, F9.Glue.geometricRepresentation_apply_inv_apply, hk]

theorem rootSpan_map_lambda {m : ℕ} (f : Finset (Label B m)) :
    (rootSpan f).map (lambdaLinear χ) = X χ f := by
  rw [rootSpan, Submodule.map_span, Set.image_image]
  rfl

theorem parking_fix_of_complement {m : ℕ} (f : Finset (Label B m)) (w : W)
    (h : Fix cs (gamma χ * w⁻¹) = (rootSpan f).map (xLinear χ)) :
    Fix cs (cK χ * w * cJ χ) = X χ f := by
  have he : (rootSpan f).map (xLinear χ) = (X χ f).map (σ (cK χ)) := by
    rw [← rootSpan_map_lambda χ, ← Submodule.map_comp]
    rfl
  ext v
  rw [parking_fix_iff, h, he]
  constructor
  · rintro ⟨y, hy, eq⟩
    exact (F9.Glue.geometricRepresentation_apply_injective cs (cK χ) eq) ▸ hy
  · exact fun hv => ⟨v, hv, rfl⟩

theorem ordered_perm {m : ℕ} (f : Finset (Label B m)) : (ordered χ f).Perm f.toList :=
  List.mergeSort_perm _ _

theorem mem_ordered {m : ℕ} (f : Finset (Label B m)) (a : Label B m) :
    a ∈ ordered χ f ↔ a ∈ f :=
  (ordered_perm χ f).mem_iff.trans Finset.mem_toList

theorem span_ordered {m : ℕ} (f : Finset (Label B m)) :
    wordSpan ((ordered χ f).map root) = rootSpan f := by
  unfold wordSpan rootSpan
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, List.mem_map, mem_ordered χ, Set.mem_image, Finset.mem_coe]

theorem bridge_of_ordered_pairing {m : ℕ} {hm : 0 < m} (f : Finset (Label B m))
    (hf : IsFace χ hm f) (hE : ((ordered χ f).map root).Pairwise (fun a b => E χ a b = 0)) :
    IsParkingProduct χ f (p χ f) ∧ p χ f = u χ f ∧ Wf χ f = W_f χ f := by
  let l := (ordered χ f).map root
  have hr : ∀ b ∈ l, b ∈ roots cs := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact root_of_valid (hf.1 a ((mem_ordered χ f a).1 ha))
  have hl : l.length = f.card := by
    change ((ordered χ f).map root).length = _
    rw [List.length_map, (ordered_perm χ f).length_eq, Finset.length_toList]
  have huw : reflectWord cs l = u χ f := by
    simp [reflectWord, l, u, List.map_map, Function.comp_def]
  have hu : IsParkingProduct χ f (u χ f) := by
    obtain ⟨hNC, hlen, hfix⟩ := word_noncrossing χ l hr hE
    rw [← huw]
    exact ⟨hNC, hlen.trans hl, hfix.trans (congrArg (G).orthogonal (span_ordered χ f))⟩
  have hp : IsParkingProduct χ f (p χ f) := Classical.epsilon_spec ⟨u χ f, hu⟩
  have hpu := noncrossing_eq_of_Fix χ hp.1 hu.1 (hp.2.2.trans hu.2.2.symm)
  refine ⟨hp, hpu, ?_⟩
  have hcomp := (word_Mov_and_complement χ l hr hE).2
  rw [huw] at hcomp
  rw [show wordSpan l = rootSpan f from span_ordered χ f] at hcomp
  have ht := parking_fix_of_complement χ f (u χ f) hcomp
  unfold Wf W_f
  rw [hpu, ht]

end LinearAlgebra

section ColouredOrder

variable {I H : Type} [Fintype I] [Group H] [Finite H] {N : CoxeterMatrix I}
  {sys : CoxeterSystem N H} (χ : Bicolouring sys) (hirr : IsIrreducible N)

local notation "G" => form N
local notation "σ" => act sys

def flipped : F16.Bicolouring sys :=
  ⟨fun i => !χ.colour i, fun i j h => χ.comm i j (by simpa using congrArg (fun b => !b) h)⟩

theorem flipped_prod (b : Bool) : (flipped χ).prod b = χ.prod (!b) := by
  classical
  unfold F16.Bicolouring.prod F9.Bicolouring.prod
  exact Finset.noncommProd_congr (by ext i; simp [flipped, Bool.not_eq_eq_eq_not])
    (fun _ _ => rfl) _

theorem flipped_cox : (flipped χ).prod true * (flipped χ).prod false = (gamma χ)⁻¹ := by
  rw [flipped_prod, flipped_prod, gamma_inverse]
  rfl

theorem flipped_order : (flipped χ).order = χ.order := by
  unfold F16.Bicolouring.order F9.Bicolouring.order
  rw [flipped_cox, orderOf_inv]

include hirr in
theorem order_two_le : 2 ≤ χ.order := by
  have hp : 0 < χ.order := orderOf_pos (gamma χ)
  by_contra hn
  have h : orderOf (gamma χ) = 1 := by change χ.order = 1; omega
  have hγ := orderOf_eq_one_iff.mp h
  obtain ⟨i⟩ := hirr.1
  apply F9.Glue.simpleRoot_ne_zero i
  apply F9.lemma0_fix sys χ
  change σ (gamma χ) (simpleRoot i) = _
  rw [hγ, F9.Glue.geometricRepresentation_one_apply]

theorem posRoot_flip (s : ℕ) :
    HXT84.gLev (flipped χ) (s + 1) = altProd (cJ χ) (cK χ) s := by
  refine Nat.twoStepInduction ?_ ?_ (fun s hs _ => ?_) s
  · exact HXT84.gLev_one sys (flipped χ)
  · change HXT84.gLev (flipped χ) (0 + 2) = cJ χ * 1
    rw [HXT84.gLev_two, HXT84.gLev, flipped_prod χ true, flipped_prod χ false]
    simp [mul_assoc, F9.Bic.prod_mul_self']
  · rw [show s + 2 + 1 = (s + 1) + 2 by omega, HXT84.gLev_two, hs,
      flipped_prod χ true, flipped_prod χ false]
    simp [altProd, mul_assoc]

include hirr in
theorem slice_level (s : ℕ) (hs : s < χ.order) (b : V I) :
    b ∈ F16.lev (flipped χ) (s + 1) ↔
      ∃ i, χ.colour i = (s % 2 == 1) ∧ sliceRoot χ s i = b := by
  have hbound : s + 1 ≤ (flipped χ).order + 1 := by rw [flipped_order]; omega
  rw [HXT84.lev_iff_posRoot sys hirr (flipped χ) hbound]
  have hroot (i : I) : HXT84.posRoot sys (flipped χ) (s + 1) i = sliceRoot χ s i := by
    unfold HXT84.posRoot sliceRoot
    rw [posRoot_flip]
    rfl
  simp only [hroot]
  apply exists_congr
  intro i
  change ((!χ.colour i) = decide ((s + 1) % 2 = 1) ∧ b = sliceRoot χ s i) ↔ _
  rcases Nat.mod_two_eq_zero_or_one s with hs' | hs'
  · have ht : (s + 1) % 2 = 1 := by omega
    have h₁ : decide ((s + 1) % 2 = 1) = true := by simp [ht]
    have h₂ : (s % 2 == 1) = false := by simp [hs']
    rw [h₁, h₂]
    exact and_congr (by simp) eq_comm
  · have ht : (s + 1) % 2 = 0 := by omega
    have h₁ : decide ((s + 1) % 2 = 1) = false := by simp [ht]
    have h₂ : (s % 2 == 1) = true := by simp [hs']
    rw [h₁, h₂]
    exact and_congr (by simp) eq_comm

include hirr in
theorem position_pos {m : ℕ} (b : V I) (k : Fin m) (s : ℕ)
    (hs1 : 1 ≤ s) (hsh : s ≤ χ.order) (hs : b ∈ F16.lev (flipped χ) s) :
    position χ (.inr (b, k)) = s + k.val * χ.order := by
  cases s with
  | zero => omega
  | succ s =>
    have hlt : s < χ.order := by omega
    have hmem := (slice_level χ hirr s hlt b).1 hs
    let S := {t : ℕ | t < χ.order ∧ ∃ i, χ.colour i = (t % 2 == 1) ∧ sliceRoot χ t i = b}
    have hh : sInf S ∈ S := Nat.sInf_mem ⟨s, hlt, hmem⟩
    have h₂ : b ∈ F16.lev (flipped χ) (sInf S + 1) := (slice_level χ hirr _ hh.1 b).2 hh.2
    have hb₁ : sInf S + 1 ≤ (flipped χ).order + 1 := by rw [flipped_order]; have := hh.1; omega
    have hb₂ : s + 1 ≤ (flipped χ).order + 1 := by rw [flipped_order]; omega
    have he := F72.Lev.lev_unique sys hirr (flipped χ) h₂ hs hb₁ hb₂
    change sInf S + 1 + k.val * χ.order = _
    omega

abbrev R0 := F16.Rphi (F16.Glue.ofF9 χ)

theorem truncated_pair (b : V I) : truncated χ true (truncated χ false b) = R0 χ b :=
  (F20.TauApi.TauInt.Rphi_eq_tauC (F44.Bridge.to20 (F16.Glue.ofF9 χ)) b).symm

theorem R0_flip_inverse {b : V I} (hb : b ∈ F16.aPos sys) :
    R0 χ (F16.Rphi (flipped χ) b) = b := by
  classical
  let η := F44.Bridge.to20 (F16.Glue.ofF9 χ)
  let η' := F44.Bridge.to20 (flipped χ)
  have ht (e : Bool) (v : V I) : F20.tauC η' e v = F20.tauC η (!e) v := by
    have hp : η'.prod e = η.prod (!e) := flipped_prod χ e
    simp only [F20.tauC, hp]
    congr 1
    apply propext
    change (∃ i, (!χ.colour i) ≠ e ∧ v = -simpleRoot i) ↔
      ∃ i, χ.colour i ≠ !e ∧ v = -simpleRoot i
    simp [Bool.not_eq_eq_eq_not]
  change F20.Rphi η (F20.Rphi η' b) = b
  rw [F20.TauApi.TauInt.Rphi_eq_tauC η, F20.TauApi.TauInt.Rphi_eq_tauC η',
    ht true, ht false]
  simp only [Bool.not_true, Bool.not_false]
  rw [F20.TauApi.TauInt.tauC_tauC sys η false
    (F20.TauApi.TauInt.tauC_mem_aPos sys η true hb),
    F20.TauApi.TauInt.tauC_tauC sys η true hb]

include hirr in
theorem R0_low {b : V I} {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ χ.order + 1)
    (hb : b ∈ F16.lev (flipped χ) s) :
    R0 χ b = σ (gamma χ) b ∧ R0 χ b ∈ F16.lev (flipped χ) (s - 2) := by
  classical
  have hbound : s ≤ (flipped χ).order + 1 := by simpa only [flipped_order] using hs
  have hw : ¬ ∃ i, χ.colour i = false ∧ b = simpleRoot i := by
    rintro ⟨i, hi, he⟩
    have hmem : b ∈ F16.lev (flipped χ) 1 :=
      (F44.Bridge.mem_lev_one _ _).2 ⟨i, by simp [flipped, hi], he⟩
    have := F72.Lev.lev_unique sys hirr (flipped χ) hb hmem hbound (by omega)
    omega
  have hk : ¬ ∃ i, χ.colour i = true ∧ b = -simpleRoot i := by
    rintro ⟨i, hi, he⟩
    have hmem : b ∈ F16.lev (flipped χ) 0 :=
      (F44.Bridge.mem_lev_zero _ _).2 ⟨i, by simp [flipped, hi], he⟩
    have := F72.Lev.lev_unique sys hirr (flipped χ) hb hmem hbound (Nat.zero_le _)
    omega
  refine ⟨?_, ?_⟩
  · unfold R0 F16.Rphi
    change ¬ ∃ i, (F16.Glue.ofF9 χ).colour i = false ∧ b = F16.simpleRoot i at hw
    change ¬ ∃ i, (F16.Glue.ofF9 χ).colour i = true ∧ b = -F16.simpleRoot i at hk
    rw [ite_eq_right hw, ite_eq_right hk]
    rfl
  · have hmem : b ∈ F16.Rphi (flipped χ) '' F16.lev (flipped χ) (s - 2) := by
      rw [F44.OptApi.l1_image_lev, Nat.sub_add_cancel h2]
      exact hb
    obtain ⟨a, ha, rfl⟩ := hmem
    have hA := F44.OptApi.levels_sub sys (flipped χ) (s - 2) (by omega) ha
    rwa [R0_flip_inverse χ hA]

theorem firstColour_neg {m : ℕ} (hm : 0 < m) (i : I) :
    firstColour hm (-simpleRoot i) = .inl i := by
  unfold firstColour
  rw [dite_eq_left ⟨i, rfl⟩]
  congr 1
  exact (F20.OrbApi.neg_simpleRoot_inj _ _).mp (Classical.choose_spec (show ∃ j : I,
    -simpleRoot i = -simpleRoot j from ⟨i, rfl⟩)).symm

theorem firstColour_pos {m : ℕ} (hm : 0 < m) {b : V I} (hb : b ∈ positiveRoots sys) :
    firstColour hm b = .inr (b, ⟨0, hm⟩) := by
  unfold firstColour
  apply dite_eq_right
  rintro ⟨i, hi⟩
  have hz := hb.2 i
  rw [hi, Finsupp.neg_apply, F9.Glue.simpleRoot_apply_self] at hz
  norm_num at hz

theorem rotate_colour {m : ℕ} (hm : 0 < m) (b : V I) (k : Fin m) (d : ℕ)
    (hd : k.val + d < m) :
    (rotation χ hm)^[d] (.inr (b, k)) = .inr (b, ⟨k.val + d, hd⟩) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have he : k.val + d + 1 < m := by omega
    simp only [rotation]
    rw [dite_eq_left he]
    exact congrArg (fun j : Fin m => (Sum.inr (b, j) : Label I m))
      (Fin.ext (Nat.add_assoc k.val d 1))

theorem rotate_to_wrap {m : ℕ} (hm : 0 < m) (b : V I) (k : Fin m) :
    (rotation χ hm)^[m - k.val] (.inr (b, k)) = firstColour hm (R0 χ b) := by
  have hk := k.isLt
  rw [show m - k.val = (m - 1 - k.val) + 1 by omega, Function.iterate_succ_apply',
    rotate_colour χ hm b k _ (by omega)]
  have he : ¬ k.val + (m - 1 - k.val) + 1 < m := by omega
  simp only [rotation]
  rw [dite_eq_right he, truncated_pair]

theorem rotate_block_pos {m : ℕ} (hm : 0 < m) {b : V I} (k : Fin m)
    (hb : R0 χ b ∈ positiveRoots sys) :
    (rotation χ hm)^[m] (.inr (b, k)) = .inr (R0 χ b, k) := by
  have hk := k.isLt
  have hs := Function.iterate_add_apply (rotation χ hm) k.val (m - k.val) (.inr (b, k))
  rw [show k.val + (m - k.val) = m by omega] at hs
  rw [hs, rotate_to_wrap, firstColour_pos hm hb, rotate_colour χ hm _ _ _ (by simp)]
  simp

theorem rotate_block_neg_zero {m : ℕ} (hm : 0 < m) {b : V I} {i : I}
    (hb : R0 χ b = -simpleRoot i) :
    (rotation χ hm)^[m] (.inr (b, ⟨0, hm⟩)) = .inl i := by
  have h := rotate_to_wrap χ hm b ⟨0, hm⟩
  simpa only [Nat.sub_zero, hb, firstColour_neg] using h

theorem rotate_block_neg_succ {m : ℕ} (hm : 0 < m) {b : V I} {i : I} (k : Fin m)
    (hk : 0 < k.val) (hb : R0 χ b = -simpleRoot i) (hi : R0 χ (-simpleRoot i) ∈ positiveRoots sys) :
    (rotation χ hm)^[m] (.inr (b, k)) =
      .inr (R0 χ (-simpleRoot i), ⟨k.val - 1, by have := k.isLt; omega⟩) := by
  have hkm := k.isLt
  have hs := Function.iterate_add_apply (rotation χ hm) (k.val - 1 + 1) (m - k.val) (.inr (b, k))
  rw [show (k.val - 1 + 1) + (m - k.val) = m by omega] at hs
  rw [hs, rotate_to_wrap, hb, firstColour_neg, Function.iterate_succ_apply]
  change (rotation χ hm)^[k.val - 1] (firstColour hm (truncated χ true
    (truncated χ false (-simpleRoot i)))) = _
  rw [truncated_pair, firstColour_pos hm hi, rotate_colour χ hm _ _ _ (by dsimp; omega)]
  simp

theorem x_eq_xv (b : V I) : xLinear χ b = F16.xv (flipped χ) b := by
  symm
  apply (F44.Bridge.xv_eq_iff sys (flipped χ) b _).2
  change xLinear χ b - σ ((flipped χ).prod true * (flipped χ).prod false) (xLinear χ b) = b
  rw [flipped_cox]
  exact D_x χ b

theorem E_rho (i : I) (b : V I) :
    E χ (F72.rhoLev (flipped χ) i) b = -(1 / 2 : ℝ) * (σ (gamma χ) b) i := by
  unfold E
  rw [x_eq_xv]
  have h := F72.pair_identity sys (flipped χ) i b
  change _ = -(1 / 2 : ℝ) * (σ ((flipped χ).prod true * (flipped χ).prod false)⁻¹ b) i at h
  rwa [flipped_cox, inv_inv] at h

theorem E_simple_K {i : I} (hi : χ.colour i = true) (b : V I) :
    E χ (simpleRoot i) b = b i / 2 := by
  unfold E
  rw [x_eq_xv]
  exact (F44.form_xv sys (flipped χ) b).1 i (by simp [flipped, hi])

theorem E_simple_J {i : I} (hi : χ.colour i = false) (b : V I) :
    E χ b (simpleRoot i) = b i / 2 := by
  have hr := E_rho χ i b
  rw [show F72.rhoLev (flipped χ) i = simpleRoot i by
    simp [F72.rhoLev, flipped, hi, F16.simpleRoot, F9.simpleRoot]] at hr
  have h := F48.EdgeAux.cox_apply_of_white sys (F16.Glue.ofF9 χ) hi b
  change (σ (gamma χ) b) i = b i - 2 * G (simpleRoot i) b at h
  linarith [E_add_swap χ b (simpleRoot i), F9.Glue.geometricForm_comm (M := N) b (simpleRoot i)]

@[simp] theorem E_neg_left (a b : V I) : E χ (-a) b = -E χ a b := by
  simp [E, LinearMap.neg_apply]

@[simp] theorem E_neg_right (a b : V I) : E χ a (-b) = -E χ a b := by simp [E]

theorem E_gamma (a b : V I) : E χ (σ (gamma χ) a) (σ (gamma χ) b) = E χ a b := by
  have hx : xLinear χ (σ (gamma χ) b) = σ (gamma χ) (xLinear χ b) := by
    apply D_injective χ
    rw [D_x]
    change σ (gamma χ) b = σ (gamma χ) (xLinear χ b) - σ (gamma χ)⁻¹ (σ (gamma χ) (xLinear χ b))
    rw [F9.Glue.geometricRepresentation_inv_apply_apply]
    have h := congrArg (σ (gamma χ)) (D_x χ b)
    change σ (gamma χ) (xLinear χ b - σ (gamma χ)⁻¹ (xLinear χ b)) = _ at h
    rw [map_sub, F9.Glue.geometricRepresentation_apply_inv_apply] at h
    exact h.symm
  unfold E
  rw [hx]
  exact F9.Glue.geometricForm_geometricRepresentation sys _ _ _

include hirr in
theorem first_two_slices {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ 2)
    {b : V I} (hb : b ∈ F16.lev (flipped χ) s) :
    ∃ i, χ.colour i = (s == 2) ∧ b = F72.rhoLev (flipped χ) i ∧ R0 χ b = -simpleRoot i := by
  have hh := order_two_le χ hirr
  have hcases : s = 1 ∨ s = 2 := by omega
  rcases hcases with rfl | rfl
  · obtain ⟨i, hi, rfl⟩ := (F44.Bridge.mem_lev_one (flipped χ) b).1 hb
    have hi' : χ.colour i = false := by simpa [flipped] using hi
    refine ⟨i, by simpa, by simp [F72.rhoLev, hi], ?_⟩
    exact F47.Shared.rphi_simpleRoot_white (F16.Glue.ofF9 χ) hi'
  · obtain ⟨i, hi, rfl⟩ := (slice_level χ hirr 1 (by omega) b).1 hb
    have hi' : χ.colour i = true := by simpa using hi
    have hroot : sliceRoot χ 1 i = σ (cJ χ) (simpleRoot i) := by simp [sliceRoot, altProd]
    refine ⟨i, by simpa, ?_, ?_⟩
    · rw [hroot, F72.rhoLev]
      have hf : (flipped χ).colour i = false := by simp [flipped, hi']
      rw [hf]
      simp only [Bool.false_eq_true, ite_false, flipped_prod χ true, Bool.not_true]
      rfl
    · rw [(R0_low χ hirr (by omega) (by omega) hb).1, hroot]
      change σ (cK χ * cJ χ) (σ (cJ χ) (simpleRoot i)) = _
      rw [← F9.Glue.geometricRepresentation_mul_apply, mul_assoc, F9.Bic.prod_mul_self', mul_one]
      exact F20.TauApi.TauInt.prod_simpleRoot_self sys
        (F44.Bridge.to20 (F16.Glue.ofF9 χ)) hi'

include hirr in
theorem post_boundary {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ 2) {b : V I} {i : I}
    (hb : b ∈ F16.lev (flipped χ) s) (hi : χ.colour i = (s == 2))
    (hr : b = F72.rhoLev (flipped χ) i) (hneg : R0 χ b = -simpleRoot i) :
    R0 χ (-simpleRoot i) ∈ F16.lev (flipped χ) (χ.order + s - 2) ∧
      R0 χ (-simpleRoot i) = -σ (gamma χ) b := by
  have hh := order_two_le χ hirr
  have ht := F44.top_levels sys (flipped χ) (F44.OptApi.levelsL1_at sys hirr (flipped χ))
  rw [flipped_order χ] at ht
  have hcases : s = 1 ∨ s = 2 := by omega
  rcases hcases with rfl | rfl
  · have hi' : χ.colour i = false := by simpa using hi
    have hmem : -simpleRoot i ∈ F16.lev (flipped χ) (χ.order + 1) := by
      rw [ht.2]
      exact ⟨i, by simp [flipped, hi'], rfl⟩
    obtain ⟨hy, hz⟩ := R0_low χ hirr (by omega) le_rfl hmem
    refine ⟨hz, ?_⟩
    have hb' : b = simpleRoot i := hr.trans (by
      simp [F72.rhoLev, flipped, hi', F16.simpleRoot, F9.simpleRoot])
    rw [hy, hb', map_neg]
  · have hi' : χ.colour i = true := by simpa using hi
    have hy : R0 χ (-simpleRoot i) = simpleRoot i :=
      F47.Shared.rphi_neg_simpleRoot_black (F16.Glue.ofF9 χ) hi'
    have hγ := (R0_low χ hirr (by omega) (by omega) hb).1
    rw [hneg] at hγ
    refine ⟨?_, ?_⟩
    · rw [hy, Nat.add_sub_cancel, ht.1]
      exact ⟨i, by simp [flipped, hi'], rfl⟩
    · rw [hy, ← hγ, neg_neg]

include hirr in
theorem colour_zero_of_small_position {m : ℕ} {b : V I} {k : Fin m}
    {s : ℕ} (hs₁ : 1 ≤ s) (hsh : s ≤ χ.order) (hb : b ∈ F16.lev (flipped χ) s)
    (hp : position χ (.inr (b, k)) ≤ 2) : k.val = 0 := by
  have hh := order_two_le χ hirr
  rw [position_pos χ hirr b k s hs₁ hsh hb] at hp
  by_contra hk
  have hk' : 1 ≤ k.val := by omega
  have hmul := Nat.mul_le_mul_right χ.order hk'
  simp only [one_mul] at hmul
  omega

include hirr in
theorem rotate_positive_block {m : ℕ} (hm : 0 < m) {b : V I} (k : Fin m)
    (hb : b ∈ positiveRoots sys) (hp : 2 < position χ (.inr (b, k))) :
    ∃ (d : V I) (j : Fin m), (rotation χ hm)^[m] (.inr (b, k)) = .inr (d, j) ∧
      d ∈ positiveRoots sys ∧ position χ (.inr (d, j)) + 2 = position χ (.inr (b, k)) ∧
      (d = σ (gamma χ) b ∨ d = -σ (gamma χ) b) := by
  obtain ⟨s, hs₁, hsh, hs⟩ := F72.Lev.exists_lev sys hirr (flipped χ) hb
  rw [flipped_order χ] at hsh
  have hsrc := position_pos χ hirr b k s hs₁ hsh hs
  by_cases hlo : 2 < s
  · obtain ⟨hr, hd⟩ := R0_low χ hirr (by omega) (by omega) hs
    have hm' : s - 2 ≤ χ.order := by omega
    have hpos := F72.Lev.lev_pos sys hirr (flipped χ) hd (by omega)
      (by simpa only [flipped_order] using hm')
    refine ⟨R0 χ b, k, rotate_block_pos χ hm k hpos, hpos, ?_, Or.inl hr⟩
    rw [hsrc, position_pos χ hirr _ _ _ (by omega) hm' hd]
    omega
  · obtain ⟨i, hi, hr, hn⟩ := first_two_slices χ hirr hs₁ (by omega) hs
    obtain ⟨hd, hsign⟩ := post_boundary χ hirr hs₁ (by omega) hs hi hr hn
    have hh := order_two_le χ hirr
    have hb₁ : 1 ≤ χ.order + s - 2 := by omega
    have hb₂ : χ.order + s - 2 ≤ χ.order := by omega
    have hpos := F72.Lev.lev_pos sys hirr (flipped χ) hd hb₁
      (by simpa only [flipped_order] using hb₂)
    have hk : 0 < k.val := by
      rw [hsrc] at hp
      by_contra hn
      rw [show k.val = 0 by omega, zero_mul, add_zero] at hp
      omega
    let j : Fin m := ⟨k.val - 1, by have := k.isLt; omega⟩
    refine ⟨R0 χ (-simpleRoot i), j, rotate_block_neg_succ χ hm k hk hn hpos, hpos, ?_, Or.inr hsign⟩
    rw [hsrc, position_pos χ hirr _ _ _ hb₁ hb₂ hd]
    have he : (k.val - 1) * χ.order + χ.order = k.val * χ.order := by
      rw [← Nat.succ_mul]
      exact congrArg (fun n => n * χ.order) (by omega)
    change χ.order + s - 2 + (k.val - 1) * χ.order + 2 = _
    omega

include hirr in
theorem R0_coord {s : ℕ} (hs₁ : 1 ≤ s) (hsh : s ≤ χ.order) {b : V I}
    (hb : b ∈ F16.lev (flipped χ) s) (i : I) (hi : 2 ≤ s ∨ χ.colour i = false) :
    (R0 χ b) i = (σ (gamma χ) b) i := by
  by_cases hs : 2 ≤ s
  · rw [(R0_low χ hirr hs (by omega) hb).1]
  have he : s = 1 := by omega
  subst s
  obtain ⟨j, hj, rfl⟩ := (F44.Bridge.mem_lev_one (flipped χ) b).1 hb
  have hj' : χ.colour j = false := by simpa [flipped] using hj
  have hR : R0 χ (F16.simpleRoot j) = -F16.simpleRoot j :=
    F47.Shared.rphi_simpleRoot_white (F16.Glue.ofF9 χ) hj'
  rw [hR]
  change (-simpleRoot j) i = σ (cK χ * cJ χ) (simpleRoot j) i
  have hJ : σ (cJ χ) (simpleRoot j) = -simpleRoot j :=
    F20.TauApi.TauInt.prod_simpleRoot_self sys (F44.Bridge.to20 (F16.Glue.ofF9 χ)) hj'
  rw [F9.Glue.geometricRepresentation_mul_apply, hJ]
  have hi' : χ.colour i ≠ true := by simp [hi.resolve_left (by omega)]
  exact (F20.TauApi.TauInt.prod_apply_of_colour_ne sys
    (F44.Bridge.to20 (F16.Glue.ofF9 χ)) true (-simpleRoot j) hi').symm

theorem root_firstColour {m : ℕ} (hm : 0 < m) (b : V I) :
    root (firstColour hm b) = b := by
  unfold firstColour
  split
  · rename_i h
    exact (Classical.choose_spec h).symm
  · rfl

theorem compatible_shift {m : ℕ} (hm : 0 < m) {a b : Label I m}
    (h : compatible χ hm a b) (t : ℕ) :
    compatible χ hm ((rotation χ hm)^[t] a) ((rotation χ hm)^[t] b) := by
  intro k i
  simpa only [Function.iterate_add_apply] using h (k + t) i

include hirr in
theorem E_positive_small {m : ℕ} (hm : 0 < m) {a b : V I} (k l : Fin m)
    (ha : a ∈ positiveRoots sys) (hb : b ∈ positiveRoots sys)
    (hord : position χ (.inr (a, k)) ≤ position χ (.inr (b, l)))
    (hsmall : position χ (.inr (a, k)) ≤ 2)
    (hcompat : compatible χ hm (.inr (a, k)) (.inr (b, l))) : E χ a b = 0 := by
  obtain ⟨s, hs₁, hsh, hs⟩ := F72.Lev.exists_lev sys hirr (flipped χ) ha
  rw [flipped_order χ] at hsh
  have hk := colour_zero_of_small_position χ hirr hs₁ hsh hs hsmall
  have hposa : position χ (.inr (a, k)) = s := by
    rw [position_pos χ hirr a k s hs₁ hsh hs, hk, zero_mul, add_zero]
  have hs₂ : s ≤ 2 := by omega
  obtain ⟨i, hi, harho, hn⟩ := first_two_slices χ hirr hs₁ hs₂ hs
  have hrot : (rotation χ hm)^[m] (.inr (a, k)) = .inl i := by
    rw [show k = ⟨0, hm⟩ from Fin.ext hk]
    exact rotate_block_neg_zero χ hm hn
  have hz := (hcompat m i).1 hrot
  have hg : (σ (gamma χ) b) i = 0 := by
    by_cases hlo : 2 < position χ (.inr (b, l))
    · obtain ⟨d, j, hd, -, -, hh⟩ := rotate_positive_block χ hirr hm l hb hlo
      rw [hd] at hz
      change d i = 0 at hz
      rcases hh with h | h <;> rw [h] at hz <;> simpa using hz
    · obtain ⟨t, ht₁, hth, ht⟩ := F72.Lev.exists_lev sys hirr (flipped χ) hb
      rw [flipped_order χ] at hth
      have hl := colour_zero_of_small_position χ hirr (k := l) ht₁ hth ht (by omega)
      have hposb : position χ (.inr (b, l)) = t := by
        rw [position_pos χ hirr b l t ht₁ hth ht, hl, zero_mul, add_zero]
      have hrotb := rotate_to_wrap χ hm b l
      rw [hl, Nat.sub_zero] at hrotb
      rw [hrotb, root_firstColour] at hz
      have hi' : 2 ≤ t ∨ χ.colour i = false := by
        by_cases ht₂ : 2 ≤ t
        · exact Or.inl ht₂
        · have he : s = 1 := by omega
          exact Or.inr (by simpa [he] using hi)
      rwa [R0_coord χ hirr ht₁ hth ht i hi'] at hz
  rw [harho, E_rho, hg, mul_zero]

include hirr in
theorem E_positive {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∀ (a b : V I) (k l : Fin m), a ∈ positiveRoots sys → b ∈ positiveRoots sys →
      position χ (.inr (a, k)) = n → position χ (.inr (a, k)) ≤ position χ (.inr (b, l)) →
      compatible χ hm (.inr (a, k)) (.inr (b, l)) → E χ a b = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b k l ha hb hn hord hcompat
    by_cases hsmall : n ≤ 2
    · exact E_positive_small χ hirr hm k l ha hb hord (by omega) hcompat
    · obtain ⟨a', k', hra, ha', hpa, hsa⟩ :=
        rotate_positive_block χ hirr hm k ha (by omega)
      obtain ⟨b', l', hrb, hb', hpb, hsb⟩ :=
        rotate_positive_block χ hirr hm l hb (by omega)
      have hc := compatible_shift χ hm hcompat m
      rw [hra, hrb] at hc
      have h := ih (position χ (.inr (a', k'))) (by omega)
        a' b' k' l' ha' hb' rfl (by omega) hc
      rcases hsa with h₁ | h₁ <;> rcases hsb with h₂ | h₂ <;>
        rw [h₁, h₂] at h <;> simpa only [E_neg_left, E_neg_right, E_gamma, neg_neg, neg_eq_zero] using h

include hirr in
theorem positive_position_bounds {m : ℕ} {b : V I} (k : Fin m) (hb : b ∈ positiveRoots sys) :
    0 < position χ (.inr (b, k)) ∧ position χ (.inr (b, k)) ≤ m * χ.order := by
  obtain ⟨s, hs₁, hsh, hs⟩ := F72.Lev.exists_lev sys hirr (flipped χ) hb
  rw [flipped_order χ] at hsh
  rw [position_pos χ hirr b k s hs₁ hsh hs]
  have he := Nat.mul_le_mul_right χ.order k.isLt
  rw [Nat.succ_mul] at he
  omega

theorem neg_K_pair {m : ℕ} {hm : 0 < m} {i : I} (hi : χ.colour i = true) {b : Label I m}
    (hc : compatible χ hm (.inl i) b) : E χ (root (.inl i : Label I m)) (root b) = 0 := by
  have he : root b i = 0 := (hc 0 i).1 rfl
  change E χ (-simpleRoot i) (root b) = 0
  rw [E_neg_left, E_simple_K χ hi, he, zero_div, neg_zero]

theorem neg_J_pair {m : ℕ} {hm : 0 < m} {i : I} (hi : χ.colour i = false) {a : Label I m}
    (hc : compatible χ hm a (.inl i)) : E χ (root a) (root (.inl i : Label I m)) = 0 := by
  have he : root a i = 0 := (hc 0 i).2 rfl
  change E χ (root a) (-simpleRoot i) = 0
  rw [E_neg_right, E_simple_J χ hi, he, zero_div, neg_zero]

include hirr in
theorem compatible_E {m : ℕ} (hm : 0 < m) {a b : Label I m}
    (ha : valid sys a) (hb : valid sys b) (hord : position χ a ≤ position χ b)
    (hc : compatible χ hm a b) : E χ (root a) (root b) = 0 := by
  cases a with
  | inl i =>
    cases hi : χ.colour i
    · cases b with
      | inl j =>
        cases hj : χ.colour j
        · exact neg_J_pair χ hj hc
        · simp [position, hi, hj] at hord
      | inr q =>
        obtain ⟨b, k⟩ := q
        have h := (positive_position_bounds χ hirr k hb).2
        rw [show position χ (.inl i : Label I m) = m * χ.order + 1 by simp [position, hi]] at hord
        omega
    · exact neg_K_pair χ hi hc
  | inr q =>
    obtain ⟨a, k⟩ := q
    cases b with
    | inl j =>
      cases hj : χ.colour j
      · exact neg_J_pair χ hj hc
      · have h := (positive_position_bounds χ hirr k ha).1
        rw [show position χ (.inl j : Label I m) = 0 by simp [position, hj]] at hord
        omega
    | inr r =>
      exact E_positive χ hirr hm _ a r.1 k r.2 ha hb rfl hord hc

theorem ordered_positions {m : ℕ} (f : Finset (Label I m)) :
    (ordered χ f).Pairwise (fun a b => position χ a ≤ position χ b) := by
  let r (a b : Label I m) := position χ a ≤ position χ b
  let _ : IsTrans (Label I m) r := ⟨fun _ _ _ => Nat.le_trans⟩
  let _ : Std.Total r := ⟨fun a b => Nat.le_total (position χ a) (position χ b)⟩
  exact List.pairwise_mergeSort' r f.toList

include hirr in
theorem face_ordered_pairing {m : ℕ} {hm : 0 < m} {f : Finset (Label I m)}
    (hf : IsFace χ hm f) : ((ordered χ f).map root).Pairwise (fun a b => E χ a b = 0) := by
  rw [List.pairwise_map, List.pairwise_iff_get]
  intro i j hij
  have hi := (mem_ordered χ f _).1 (List.get_mem _ i)
  have hj := (mem_ordered χ f _).1 (List.get_mem _ j)
  have hn := (ordered_perm χ f).nodup_iff.2 (Finset.nodup_toList f)
  exact compatible_E χ hirr hm (hf.1 _ hi) (hf.1 _ hj)
    ((ordered_positions χ f).rel_get_of_lt hij)
    (hf.2 _ hi _ hj (fun h => (ne_of_lt hij) ((List.nodup_iff_injective_get.1 hn) h)))

end ColouredOrder

theorem coset_bridge : Statement := by
  intro B W _ _ _ M cs χ hirr m hm f hf
  exact bridge_of_ordered_pairing χ f hf (face_ordered_pairing χ hirr hf)

section DefinitionChecks

variable [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- The signed weight formula is equivariant for rescaling the simple roots and the label root. -/
theorem lambda_rescale (b : V B) (r : ℝ) (t : B → ℝ) (ht : ∀ i, t i ≠ 0) :
    (∑ j ∈ Finset.univ.filter (fun j => χ.colour j = false),
      (r * b j / t j) • (t j • omega M j)) -
    (∑ i ∈ Finset.univ.filter (fun i => χ.colour i = true),
      (r * b i / t i) • (t i • omega M i)) = r • lambdaRoot χ b := by
  simp only [lambdaRoot, smul_sub, Finset.smul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ (ht i)]

open Classical in
theorem rescaled_weight_pair (cs : CoxeterSystem M W) (t : B → ℝ) (i j : B) :
    form M (t j • simpleRoot j) (t i • omega M i) =
      if j = i then form M (t i • simpleRoot i) (t i • simpleRoot i) / 2 else 0 := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, omega_pair cs]
  split
  · rename_i h
    subst j
    rw [F9.Glue.geometricForm_simpleRoot_self]
    ring
  · simp

/-- Rescaling the individual roots or label vectors by nonzero scalars preserves their span. -/
theorem span_rescale {A : Type*} (s : Set A) (v : A → V B) (t : A → ℝ)
    (ht : ∀ a ∈ s, t a ≠ 0) :
    Submodule.span ℝ ((fun a => t a • v a) '' s) = Submodule.span ℝ (v '' s) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, ha, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩
    have h : t a • v a ∈ Submodule.span ℝ ((fun a => t a • v a) '' s) :=
      Submodule.subset_span ⟨a, ha, rfl⟩
    have h' := Submodule.smul_mem _ (t a)⁻¹ h
    change v a ∈ Submodule.span ℝ ((fun a => t a • v a) '' s)
    simpa only [smul_smul, inv_mul_cancel₀ (ht a ha), one_smul] using h'

end DefinitionChecks

section ColouredDefinitionChecks

variable {I H : Type} [Fintype I] [Group H] [Finite H] {N : CoxeterMatrix I}
  {sys : CoxeterSystem N H} (χ : Bicolouring sys) (hirr : IsIrreducible N)

include hirr in
/-- The orbit tests in the compatibility definition reach a negative simple label. -/
theorem rotation_hits_negative {m : ℕ} (hm : 0 < m) {a : Label I m} (ha : valid sys a) :
    ∃ k i, (rotation χ hm)^[k] a = .inl i := by
  classical
  by_contra hn
  have h : compatible χ hm a a := fun k i =>
    ⟨fun he => (hn ⟨k, i, he⟩).elim, fun he => (hn ⟨k, i, he⟩).elim⟩
  linarith [compatible_E χ hirr hm ha ha le_rfl h, E_self χ (root_of_valid ha)]

include hirr in
/-- Tied compatible labels have commuting reflections. -/
theorem tied_reflections_commute {m : ℕ} (hm : 0 < m) {a b : Label I m}
    (ha : valid sys a) (hb : valid sys b) (ht : position χ a = position χ b)
    (hc : compatible χ hm a b) :
    Commute (rootReflection sys (root a)) (rootReflection sys (root b)) := by
  have h₁ := compatible_E χ hirr hm ha hb ht.le hc
  have h₂ := compatible_E χ hirr hm hb ha ht.ge (fun k i => (hc k i).symm)
  have h₀ : form N (root a) (root b) = 0 := by
    linarith [E_add_swap χ (root a) (root b)]
  have h₀' : form N (root b) (root a) = 0 := by
    rwa [F9.Glue.geometricForm_comm]
  change rootReflection sys (root a) * rootReflection sys (root b) =
    rootReflection sys (root b) * rootReflection sys (root a)
  apply F9.Glue.geometricRepresentation_injective sys
  apply LinearMap.ext
  intro v
  simp only [F9.Glue.geometricRepresentation_mul_apply, rootReflection_apply (root_of_valid ha),
    rootReflection_apply (root_of_valid hb), map_sub, map_smul, smul_eq_mul, mul_zero, sub_zero, h₀, h₀']
  abel

end ColouredDefinitionChecks

end CosetBridge
