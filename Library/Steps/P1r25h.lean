/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Bic
public import Library.Base009.L0
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Extension.Linear

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The half-step on parking faces and prescribed restriction faces

The realization is the canonical real Coxeter representation, with
`(αᵢ, αᵢ) = 1` and hence `dᵢ = 1/2`. The colour count is `m + 1`,
so `Fin (m + 1)` represents the printed colours by adding one.
In a bicolouring, `false` is the first class and `true` the second.
-/

open scoped BigOperators
open F9

namespace ParkingShelling

noncomputable section

universe u v

variable {B : Type u} {W : Type v} [Fintype B] [Group W]
variable {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "V" => B →₀ ℝ
local notation "α" => F9.simpleRoot
local notation "act" => F9.CoxeterSystem.geometricRepresentation
local notation "pair" => F9.CoxeterMatrix.geometricForm

set_option linter.unusedSectionVars false

abbrev Label (B : Type u) (m : ℕ) := B ⊕ ((B →₀ ℝ) × Fin (m + 1))
abbrev Point (B : Type u) (m : ℕ) := Label B m × (B →₀ ℝ)

def root {m : ℕ} : Label B m → V
  | .inl i => -α i
  | .inr (b, _) => b

def IsPositiveLabel {m : ℕ} : Label B m → Prop
  | .inl _ => False
  | .inr _ => True

def IsLabel (cs : CoxeterSystem M W) {m : ℕ} : Label B m → Prop
  | .inl _ => True
  | .inr (b, _) => b ∈ F9.positiveRoots cs

def exchange (χ : F9.Bicolouring cs) : F9.Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all)

open Classical in
def half (χ : F9.Bicolouring cs) {m : ℕ} : Label B m → Label B m
  | .inl i => if χ.colour i = false then .inr (α i, Fin.last m) else .inl i
  | .inr (b, k) =>
      if h : ∃ j, χ.colour j = false ∧ b = α j then
        if k.val = 0 then .inl h.choose
        else .inr (b, ⟨k.val - 1, by omega⟩)
      else .inr (act cs (χ.prod false) b, k)

open Classical in
def epsilon (χ : F9.Bicolouring cs) {m : ℕ} : Label B m → ℝ
  | .inl i => if χ.colour i = true then -1 else 1
  | .inr (b, k) => if (∃ j, χ.colour j = false ∧ b = α j) ∧ 0 < k.val then -1 else 1

def classPart (χ : F9.Bicolouring cs) (e : Bool) (S : Finset B) : Finset B :=
  S.filter (fun i => χ.colour i = e)

def classProduct (χ : F9.Bicolouring cs) (e : Bool) (S : Finset B) : W :=
  (classPart χ e S).noncommProd cs.simple
    (fun i hi j hj _ =>
      χ.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))

open Classical in
def P {m : ℕ} (f : Finset (Label B m)) : Finset B :=
  Finset.univ.filter (fun i => Sum.inl i ∈ f)

open Classical in
/-- The filter in `classProduct` restricts the excluded negative simples to the second class. -/
def xi (χ : F9.Bicolouring cs) {m : ℕ} (f : Finset (Label B m)) : W :=
  classProduct χ true (Finset.univ \ P f)

variable [Finite W]

open Classical in
def omega (cs : CoxeterSystem M W) (i : B) : V :=
  (1 / 2 : ℝ) • (F9.Glue.exists_isFundamentalWeights cs).choose i

def colourSign (χ : F9.Bicolouring cs) (i : B) : ℝ :=
  if χ.colour i = false then 1 else -1

def lambdaRoot (χ : F9.Bicolouring cs) (b : V) : V :=
  ∑ i, (colourSign χ i * b i) • omega cs i

def lambda (χ : F9.Bicolouring cs) {m : ℕ} (a : Label B m) : V :=
  lambdaRoot χ (root a)

def xRoot (χ : F9.Bicolouring cs) (b : V) : V :=
  act cs (χ.prod true) (lambdaRoot χ b)

def E (χ : F9.Bicolouring cs) (a b : V) : ℝ :=
  pair M a (xRoot χ b)

/-- The negative-simple rule and the positive bilinear criterion of Lemma 2.2. -/
def Compatible (χ : F9.Bicolouring cs) {m : ℕ} : Label B m → Label B m → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr (b, _) => b i = 0
  | .inr (a, _), .inl j => a j = 0
  | .inr (a, k), .inr (b, l) =>
      (k < l → E χ a b = 0) ∧
      (l < k → E χ b a = 0) ∧
      (k = l → 0 ≤ E χ a b ∧ 0 ≤ E χ b a)

def LabelFace (χ : F9.Bicolouring cs) {m : ℕ} (f : Finset (Label B m)) : Prop :=
  (∀ a ∈ f, IsLabel cs a) ∧ (∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compatible χ a b)

def Positive {m : ℕ} (f : Finset (Label B m)) : Prop :=
  ∀ a ∈ f, IsPositiveLabel a

open Classical in
def pointFace (χ : F9.Bicolouring cs) {m : ℕ} (f : Finset (Label B m)) (w : W) :
    Finset (Point B m) :=
  f.image (fun a => (a, act cs w (lambda χ a)))

def parking (χ : F9.Bicolouring cs) (positivePart : Bool) (m : ℕ) :
    Set (Finset (Point B m)) :=
  {Q | ∃ f : Finset (Label B m), ∃ w : W,
    LabelFace χ f ∧ (positivePart = true → Positive f) ∧ Q = pointFace χ f w}

def vertices {A : Type*} (K : Set (Finset A)) : Set A :=
  {a | ∃ f ∈ K, a ∈ f}

def vertexHalf (χ : F9.Bicolouring cs) {m : ℕ} (p : Point B m) : Point B m :=
  (half χ p.1, epsilon χ p.1 • p.2)

def vertexAct (cs : CoxeterSystem M W) {m : ℕ} (w : W) (p : Point B m) : Point B m :=
  (p.1, act cs w p.2)

open Classical in
def translate (cs : CoxeterSystem M W) {m : ℕ} (w : W) (Q : Finset (Point B m)) :
    Finset (Point B m) :=
  Q.image (vertexAct cs w)

def stabilizer (χ : F9.Bicolouring cs) {m : ℕ} (f : Finset (Label B m)) : Set W :=
  {w | ∀ a ∈ f, act cs w (lambda χ a) = lambda χ a}

def parkingCoset (χ : F9.Bicolouring cs) {m : ℕ} (f : Finset (Label B m)) (w : W) :
    Set W :=
  (fun g => w * g) '' stabilizer χ f

open Classical in
def HalfStepStatement (χ : F9.Bicolouring cs) (m : ℕ) : Prop :=
  Set.BijOn (vertexHalf χ) (vertices (parking χ false m))
    (vertices (parking (exchange χ) false m)) ∧
  (∀ (f : Finset (Label B m)) (w : W), LabelFace χ f →
    (pointFace χ f w).image (vertexHalf χ) =
      pointFace (exchange χ) (f.image (half χ)) (w * xi χ f)) ∧
  (∀ a b : Label B m, IsLabel cs a → IsLabel cs b → a ≠ b →
    (Compatible (exchange χ) (half χ a) (half χ b) ↔ Compatible χ a b)) ∧
  Set.BijOn (fun f : Finset (Label B m) => f.image (half χ))
    {f | LabelFace χ f} {f | LabelFace (exchange χ) f} ∧
  (∀ f : Finset (Label B m), LabelFace χ f →
    xi χ f * xi χ f = 1 ∧
    (∀ a ∈ f, epsilon χ a = 1 ∨ epsilon χ a = -1) ∧
    (∀ a ∈ f, lambda (exchange χ) (half χ a) =
      epsilon χ a • act cs (xi χ f) (lambda χ a)) ∧
    stabilizer (exchange χ) (f.image (half χ)) =
      (fun g => xi χ f * g * xi χ f) '' stabilizer χ f ∧
    (∀ w : W, (fun g => g * xi χ f) '' parkingCoset χ f w =
      parkingCoset (exchange χ) (f.image (half χ)) (w * xi χ f))) ∧
  (∀ Q : Finset (Point B m), (∀ p ∈ Q, p ∈ vertices (parking χ false m)) →
    (Q ∈ parking χ false m ↔ Q.image (vertexHalf χ) ∈ parking (exchange χ) false m)) ∧
  (∀ (w : W) (p : Point B m), vertexHalf χ (vertexAct cs w p) =
    vertexAct cs w (vertexHalf χ p)) ∧
  (∀ f : Finset (Label B m), LabelFace χ f → Positive f → xi χ f = χ.prod true)

section Shellings

variable {A : Type*}

def IsFacet (K : Set (Finset A)) (Q : Finset A) : Prop :=
  Q ∈ K ∧ ∀ T ∈ K, Q ⊆ T → T = Q

def PureOfDimension (K : Set (Finset A)) (d : ℤ) : Prop :=
  (∃ Q, IsFacet K Q) ∧ ∀ Q, IsFacet K Q → (Q.card : ℤ) - 1 = d

def IsFirst (K : Set (Finset A)) (before : Finset A → Finset A → Prop)
    (Q T : Finset A) : Prop :=
  IsFacet K Q ∧ T ⊆ Q ∧ ¬ ∃ Q', IsFacet K Q' ∧ before Q' Q ∧ T ⊆ Q'

structure Shelling (K : Set (Finset A)) (before : Finset A → Finset A → Prop)
    (d : ℤ) : Prop where
  empty : ∅ ∈ K
  closed : ∀ Q ∈ K, ∀ T ⊆ Q, T ∈ K
  pureDimension : PureOfDimension K d
  irreflexive : ∀ Q, IsFacet K Q → ¬before Q Q
  transitive : ∀ Q₁ Q₂ Q₃, IsFacet K Q₁ → IsFacet K Q₂ → IsFacet K Q₃ →
    before Q₁ Q₂ → before Q₂ Q₃ → before Q₁ Q₃
  total : ∀ Q₁ Q₂, IsFacet K Q₁ → IsFacet K Q₂ → Q₁ ≠ Q₂ →
    before Q₁ Q₂ ∨ before Q₂ Q₁
  covered : ∀ T ∈ K, ∃ Q, IsFirst K before Q T
  intervals : ∀ Q, IsFacet K Q → ∃ R ⊆ Q, ∀ T ⊆ Q,
    IsFirst K before Q T ↔ R ⊆ T

def IsRestriction (K : Set (Finset A)) (before : Finset A → Finset A → Prop)
    (Q R : Finset A) : Prop :=
  R ⊆ Q ∧ ∀ T ⊆ Q, IsFirst K before Q T ↔ R ⊆ T

def Costar (K : Set (Finset A)) (σ : Finset A) : Set (Finset A) :=
  {τ ∈ K | ¬ σ ⊆ τ}

end Shellings

section LengthLex

variable {m : ℕ}

def inComponent (i : B) (a : Label B m) : Prop :=
  ∀ j, root a j ≠ 0 → (F9.coxeterGraph M).Reachable i j

open Classical in
def component (i : B) : Finset B :=
  Finset.univ.filter ((F9.coxeterGraph M).Reachable i)

def componentCoxeterNumber (χ : F9.Bicolouring cs) (i : B) : ℕ :=
  orderOf (classProduct χ true (component (M := M) i) *
    classProduct χ false (component (M := M) i))

/-- Bipartite slices in the component containing the index `i`. -/
def slice (χ : F9.Bicolouring cs) (i : B) (r : V) : ℕ :=
  sInf {s | 1 ≤ s ∧ s ≤ componentCoxeterNumber χ i ∧
    ∃ j ∈ component (M := M) i, χ.colour j = (s % 2 == 0) ∧
      act cs (F9.altProd (classProduct χ false (component (M := M) i))
        (classProduct χ true (component (M := M) i)) (s - 1)) (α j) = r}

def position (χ : F9.Bicolouring cs) (i : B) : Label B m → ℕ
  | .inl j => if χ.colour j = true then 0 else (m + 1) * componentCoxeterNumber χ i + 1
  | .inr (r, k) => slice χ i r + k.val * componentCoxeterNumber χ i

def frame (χ : F9.Bicolouring cs) (positivePart : Bool) : F9.Bicolouring cs :=
  if positivePart then exchange χ else χ

open Classical in
def frameLabels (χ : F9.Bicolouring cs) (positivePart : Bool) (C : Finset (Label B m)) :
    Finset (Label B m) :=
  if positivePart then C.image (half χ) else C

def frameSheet (χ : F9.Bicolouring cs) (positivePart : Bool) (w : W) : W :=
  if positivePart then w * χ.prod true else w

def LabelFamily (χ : F9.Bicolouring cs) (positivePart : Bool) (m : ℕ) :
    Set (Finset (Label B m)) :=
  {f | LabelFace χ f ∧ (positivePart = true → Positive f)}

def IsCluster (χ : F9.Bicolouring cs) (positivePart : Bool) (C : Finset (Label B m)) : Prop :=
  IsFacet (LabelFamily χ positivePart m) C

def IsLabelOrder (χ : F9.Bicolouring cs) (o : LinearOrder (Label B m)) : Prop :=
  ∀ i a b, IsLabel cs a → IsLabel cs b → inComponent (M := M) i a → inComponent (M := M) i b →
    position χ i a < position χ i b → o.lt a b

open Classical in
def componentList (o : LinearOrder (Label B m)) (i : B) (C : Finset (Label B m))
    (M : CoxeterMatrix B) : List (Label B m) :=
  letI := o
  (C.filter (inComponent (M := M) i)).sort

/-- The order of clusters is a linear extension of the component orders. -/
def IsClusterOrder (χ : F9.Bicolouring cs) (positivePart : Bool)
    (labels : LinearOrder (Label B m)) (clusters : LinearOrder (Finset (Label B m))) : Prop :=
  ∀ C D, IsCluster χ positivePart C → IsCluster χ positivePart D →
    let x := frameLabels χ positivePart C
    let y := frameLabels χ positivePart D
    x ≠ y →
    (∀ i, componentList labels i x M = componentList labels i y M ∨
      List.Lex labels.lt (componentList labels i x M) (componentList labels i y M)) →
    clusters.lt x y

/-- Ambient Coxeter length, which is the sum of the component lengths for products. -/
def IsSheetOrder (cs : CoxeterSystem M W) (o : LinearOrder W) : Prop :=
  ∀ w z, cs.length w < cs.length z → o.lt w z

def lengthLex (χ : F9.Bicolouring cs) (positivePart : Bool)
    (sheets : LinearOrder W) (clusters : LinearOrder (Finset (Label B m)))
    (Q Q' : Finset (Point B m)) : Prop :=
  ∃ C D w z, IsCluster χ positivePart C ∧ IsCluster χ positivePart D ∧
    Q = pointFace χ C w ∧ Q' = pointFace χ D z ∧
    let x := frameSheet χ positivePart w
    let y := frameSheet χ positivePart z
    sheets.lt x y ∨ (x = y ∧
      clusters.lt (frameLabels χ positivePart C) (frameLabels χ positivePart D))

def translatedLengthLex (χ : F9.Bicolouring cs) (positivePart : Bool)
    (sheets : LinearOrder W) (clusters : LinearOrder (Finset (Label B m)))
    (ρ : W) (Q Q' : Finset (Point B m)) : Prop :=
  lengthLex χ positivePart sheets clusters (translate cs ρ⁻¹ Q) (translate cs ρ⁻¹ Q')

def PrescribedStatement (χ : F9.Bicolouring cs) (m : ℕ) : Prop :=
  ∀ (positivePart : Bool) (labels : LinearOrder (Label B m))
    (sheets : LinearOrder W) (clusters : LinearOrder (Finset (Label B m))),
    IsLabelOrder (frame χ positivePart) labels →
    IsSheetOrder cs sheets →
    IsClusterOrder χ positivePart labels clusters →
    ∀ σ ∈ parking χ positivePart m, σ.Nonempty →
      let K := parking χ positivePart m
      let d : ℤ := (Fintype.card B : ℤ) - 1
      (∃ ρ : W, Shelling K (translatedLengthLex χ positivePart sheets clusters ρ) d ∧
        ∀ Q, IsFacet K Q → σ ⊆ Q →
          ∃ R, IsRestriction K (translatedLengthLex χ positivePart sheets clusters ρ) Q R ∧
            σ ⊆ R) ∧
      PureOfDimension (Costar K σ) d ∧
      (∃ before, Shelling (Costar K σ) before d)

end LengthLex

/-- Remark 2.5 and Theorem 6.2 of the paper. -/
def PrintedStatements : Prop :=
  ∀ {B : Type u} {W : Type v} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F9.Bicolouring cs) (m : ℕ),
    HalfStepStatement χ m ∧ PrescribedStatement χ m

section CostarProof

variable {A : Type*}

theorem IsFirst.eq_of_total {K : Set (Finset A)} {before : Finset A → Finset A → Prop}
    {Q Q' T : Finset A}
    (total : ∀ X Y, IsFacet K X → IsFacet K Y → X ≠ Y → before X Y ∨ before Y X)
    (h : IsFirst K before Q T) (h' : IsFirst K before Q' T) : Q = Q' := by
  by_contra hn
  rcases total Q Q' h.1 h'.1 hn with hlt | hlt
  · exact h'.2.2 ⟨Q, h.1, hlt, h.2.1⟩
  · exact h.2.2 ⟨Q', h'.1, hlt, h'.2.1⟩

/-- Keep the original order and intervals on all facets avoiding the prescribed face. -/
theorem shelling_costar {K : Set (Finset A)} {before : Finset A → Finset A → Prop}
    {σ : Finset A} {d : ℤ} (h : Shelling K before d) (hn : σ.Nonempty)
    (hσ : ∀ Q, IsFacet K Q → σ ⊆ Q →
      ∃ R, IsRestriction K before Q R ∧ σ ⊆ R) :
    Shelling (Costar K σ) before d := by
  have avoidEmpty : (∅ : Finset A) ∈ Costar K σ := by
    refine ⟨h.empty, ?_⟩
    obtain ⟨a, ha⟩ := hn
    exact fun hs => Finset.notMem_empty a (hs ha)
  have retained (T : Finset A) (hT : T ∈ Costar K σ) :
      ∃ Q, IsFirst K before Q T ∧ ¬ σ ⊆ Q := by
    obtain ⟨Q, hQ⟩ := h.covered T hT.1
    refine ⟨Q, hQ, ?_⟩
    intro hs
    obtain ⟨R, hR, hsr⟩ := hσ Q hQ.1 hs
    exact hT.2 (hsr.trans ((hR.2 T hQ.2.1).mp hQ))
  have facet_iff (Q : Finset A) :
      IsFacet (Costar K σ) Q ↔ IsFacet K Q ∧ ¬ σ ⊆ Q := by
    constructor
    · intro hQ
      obtain ⟨T, hT, hav⟩ := retained Q hQ.1
      have heq := hQ.2 T ⟨hT.1.1, hav⟩ hT.2.1
      simpa [heq] using And.intro hT.1 hav
    · rintro ⟨hQ, hav⟩
      exact ⟨⟨hQ.1, hav⟩, fun T hT hQT => hQ.2 T hT.1 hQT⟩
  have total (Q Q' : Finset A) (hQ : IsFacet (Costar K σ) Q)
      (hQ' : IsFacet (Costar K σ) Q') (hne : Q ≠ Q') :
      before Q Q' ∨ before Q' Q :=
    h.total Q Q' ((facet_iff Q).mp hQ).1 ((facet_iff Q').mp hQ').1 hne
  have first_retained (Q T : Finset A) (hQ : IsFirst K before Q T) (hav : ¬ σ ⊆ Q) :
      IsFirst (Costar K σ) before Q T :=
    ⟨(facet_iff Q).mpr ⟨hQ.1, hav⟩, hQ.2.1, fun ⟨Q', hQ', hlt, hsub⟩ =>
      hQ.2.2 ⟨Q', ((facet_iff Q').mp hQ').1, hlt, hsub⟩⟩
  have first_iff (Q T : Finset A) (hQ : IsFacet (Costar K σ) Q) (hT : T ⊆ Q) :
      IsFirst (Costar K σ) before Q T ↔ IsFirst K before Q T := by
    constructor
    · intro hfirst
      obtain ⟨Q', hQ', hav⟩ := retained T
        ⟨h.closed Q hQ.1.1 T hT, fun hst => hQ.1.2 (hst.trans hT)⟩
      have eq := hfirst.eq_of_total total (first_retained Q' T hQ' hav)
      rw [eq]
      exact hQ'
    · exact fun hf => first_retained Q T hf ((facet_iff Q).mp hQ).2
  obtain ⟨Q₀, hQ₀, hQ₀avoid⟩ := retained ∅ avoidEmpty
  refine {
    empty := avoidEmpty
    closed := fun Q hQ T hT => ⟨h.closed Q hQ.1 T hT, fun hst => hQ.2 (hst.trans hT)⟩
    pureDimension := ⟨⟨Q₀, (facet_iff Q₀).mpr ⟨hQ₀.1, hQ₀avoid⟩⟩,
      fun Q hQ => h.pureDimension.2 Q ((facet_iff Q).mp hQ).1⟩
    irreflexive := fun Q hQ => h.irreflexive Q ((facet_iff Q).mp hQ).1
    transitive := fun Q₁ Q₂ Q₃ h₁ h₂ h₃ =>
      h.transitive Q₁ Q₂ Q₃ ((facet_iff Q₁).mp h₁).1 ((facet_iff Q₂).mp h₂).1
        ((facet_iff Q₃).mp h₃).1
    total := total
    covered := fun T hT => ?_
    intervals := fun Q hQ => ?_ }
  · obtain ⟨Q, hQ, hav⟩ := retained T hT
    exact ⟨Q, first_retained Q T hQ hav⟩
  · obtain ⟨R, hRQ, hR⟩ := h.intervals Q ((facet_iff Q).mp hQ).1
    exact ⟨R, hRQ, fun T hT => (first_iff Q T hQ hT).trans (hR T hT)⟩

end CostarProof

section ReflectionLemmas

omit [Fintype B] in
open Classical in
private theorem omega_pair (cs : CoxeterSystem M W) (i j : B) :
    pair M (α j) (omega cs i) = if j = i then (1 / 2 : ℝ) else 0 := by
  classical
  unfold omega
  rw [map_smul, (F9.Glue.exists_isFundamentalWeights cs).choose_spec i j]
  split <;> simp

omit [Finite W] in
private theorem simple_expansion (b : V) : (∑ i, b i • α i) = b := by
  classical
  ext i
  simp [F9.simpleRoot, smul_eq_mul]

omit [Finite W] in
private theorem pair_expand_left (a b : V) :
    pair M a b = ∑ i, a i * pair M (α i) b := by
  calc
    _ = pair M (∑ i, a i • α i) b := by rw [simple_expansion]
    _ = _ := by simp [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem ext_simple_pair (cs : CoxeterSystem M W) (a b : V)
    (h : ∀ i, pair M (α i) a = pair M (α i) b) : a = b := by
  by_contra hn
  have hz : pair M (a - b) (a - b) = 0 := by
    rw [pair_expand_left]
    simp [map_sub, h]
  exact (F9.Glue.geometricForm_pos cs (a - b) (sub_ne_zero.mpr hn)).ne' hz

private theorem lambda_pair (χ : F9.Bicolouring cs) (b : V) (i : B) :
    pair M (α i) (lambdaRoot χ b) = colourSign χ i * b i / 2 := by
  classical
  simp [lambdaRoot, map_sum, map_smul, smul_eq_mul, omega_pair, mul_ite, div_eq_mul_inv]

omit [Finite W] in
private theorem classProduct_univ (χ : F9.Bicolouring cs) (b : Bool) :
    classProduct χ b Finset.univ = χ.prod b := rfl

omit [Finite W] [Fintype B] in
private theorem class_apply (χ : F9.Bicolouring cs) (e : Bool) (S : Finset B) (v : V) :
    act cs (classProduct χ e S) v =
      v - ∑ i ∈ classPart χ e S, (2 * pair M (α i) v) • α i := by
  unfold classProduct
  exact F9.Bic.noncommProd_apply cs χ e v _ (fun i hi => (Finset.mem_filter.mp hi).2) _

omit [Finite W] [Fintype B] in
private theorem class_sq (χ : F9.Bicolouring cs) (e : Bool) (S : Finset B) :
    classProduct χ e S * classProduct χ e S = 1 := by
  classical
  let T := classPart χ e S
  let hc : (T : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    fun i hi j hj _ => χ.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  change T.noncommProd cs.simple hc * T.noncommProd cs.simple hc = 1
  rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple hc hc hc]
  calc
    _ = (1 : W) ^ T.card := Finset.noncommProd_eq_pow_card _ _ _ _
      (fun i _ => cs.simple_mul_simple_self i)
    _ = 1 := one_pow _

omit [Finite W] [Fintype B] in
open Classical in
private theorem class_apply_coord (χ : F9.Bicolouring cs) (e : Bool) (S : Finset B)
    (b : V) (i : B) :
    (act cs (classProduct χ e S) b) i =
      b i - if i ∈ classPart χ e S then 2 * pair M (α i) b else 0 := by
  classical
  rw [class_apply]
  simp [F9.simpleRoot, Finsupp.single_apply, smul_eq_mul]

private theorem negative_wall_frame (cs : CoxeterSystem M W) (v : V) :
    ∃ ρ : W, ∀ r ∈ F9.roots cs, pair M r v < 0 →
      -(act cs ρ⁻¹ r) ∈ F9.positiveRoots cs := by
  obtain ⟨z, hz⟩ := F9.Glue.exists_mem_closedChamber cs v
  refine ⟨z⁻¹, fun r hr hn => ?_⟩
  rw [inv_inv]
  let r' := act cs z r
  have hroot : r' ∈ F9.roots cs := F9.Glue.geometricRepresentation_mem_roots cs z hr
  have hpair : pair M r' (act cs z v) < 0 := by
    exact (F9.Glue.geometricForm_geometricRepresentation cs z r v).symm ▸ hn
  rcases (F9.Glue.root_nonneg_or_nonpos cs r' hroot).1 with hp | hm
  · have hb : 0 ≤ pair M r' (act cs z v) := by
      rw [pair_expand_left]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hz i))
    exact (not_lt_of_ge hb hpair).elim
  · exact ⟨(F9.Glue.neg_mem_roots_iff cs r').mpr hroot, fun i => by
      rw [Finsupp.neg_apply]
      exact neg_nonneg.mpr (hm i)⟩

end ReflectionLemmas

section HalfTransport

variable {m : ℕ} (χ : F9.Bicolouring cs)

private theorem simple_inj {i j : B} (h : (α i : V) = α j) : i = j := by
  classical
  by_contra hne
  have hval := congrArg (fun b : V => b i) h
  simp [F9.simpleRoot, Ne.symm hne] at hval

private theorem half_neg_first {i : B} (hi : χ.colour i = false) :
    half χ (Sum.inl i : Label B m) = Sum.inr (α i, Fin.last m) := by
  simp [half, hi]

private theorem half_neg_second {i : B} (hi : χ.colour i = true) :
    half χ (Sum.inl i : Label B m) = Sum.inl i := by
  simp [half, hi]

private theorem half_simple_first_zero {i : B} (hi : χ.colour i = false)
    (k : Fin (m + 1)) (hk : k.val = 0) :
    half χ (Sum.inr (α i, k)) = Sum.inl i := by
  classical
  have hex : ∃ j, χ.colour j = false ∧ α i = α j := ⟨i, hi, rfl⟩
  simp only [half, dite_eq_left hex, ite_eq_left hk, Sum.inl.injEq]
  exact (simple_inj hex.choose_spec.2).symm

private theorem half_simple_first_succ {i : B} (hi : χ.colour i = false)
    (k : Fin (m + 1)) (hk : 0 < k.val) :
    half χ (Sum.inr (α i, k)) = Sum.inr (α i, ⟨k.val - 1, by omega⟩) := by
  classical
  simp [half, show ∃ j, χ.colour j = false ∧ α i = α j from ⟨i, hi, rfl⟩, hk.ne']

private theorem half_ordinary {b : V} (k : Fin (m + 1))
    (hb : ¬ ∃ j, χ.colour j = false ∧ b = α j) :
    half χ (Sum.inr (b, k)) = Sum.inr (act cs (χ.prod false) b, k) := by
  simp [half, hb]

private theorem product_act_twice (e : Bool) (b : V) :
    act cs (χ.prod e) (act cs (χ.prod e) b) = b := by
  rw [← F9.Glue.geometricRepresentation_mul_apply, F9.Bic.prod_mul_self',
    F9.Glue.geometricRepresentation_one_apply]

private theorem classProduct_adjoint (e : Bool) (S : Finset B) (a b : V) :
    pair M a (act cs (classProduct χ e S) b) = pair M (act cs (classProduct χ e S) a) b := by
  calc
    _ = pair M (act cs (classProduct χ e S) (act cs (classProduct χ e S) a))
          (act cs (classProduct χ e S) b) := by
      rw [← F9.Glue.geometricRepresentation_mul_apply, class_sq, F9.Glue.geometricRepresentation_one_apply]
    _ = _ := F9.Glue.geometricForm_geometricRepresentation cs _ _ _

private theorem prod_simple_eq_neg {e : Bool} {i : B} (hi : χ.colour i = e) :
    act cs (χ.prod e) (α i) = -(α i) := by
  classical
  rw [← classProduct_univ, class_apply, Finset.sum_eq_single i]
  · rw [F9.Glue.geometricForm_simpleRoot_self]
    module
  · intro j hj hji
    have hz := F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji
      ((Finset.mem_filter.mp hj).2.trans hi.symm)
    simp [hz]
  · simp [classPart, hi]

private theorem prod_coord_ne (e : Bool) (b : V) {i : B} (hi : χ.colour i ≠ e) :
    (act cs (χ.prod e) b) i = b i := by
  classical
  rw [← classProduct_univ, class_apply_coord]
  simp [classPart, hi]

private theorem prod_preserves_ordinary {b : V} (hb : b ∈ F9.positiveRoots cs)
    (hn : ¬ ∃ j, χ.colour j = false ∧ b = α j) :
    act cs (χ.prod false) b ∈ F9.positiveRoots cs ∧
    ¬ ∃ j, χ.colour j = false ∧ act cs (χ.prod false) b = α j := by
  constructor
  · have hr := F9.Glue.geometricRepresentation_mem_roots cs (χ.prod false) hb.1
    refine ⟨hr, ?_⟩
    rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with hp | hm
    · exact hp
    · exfalso
      classical
      have hout (i : B) (hi : χ.colour i ≠ false) : b i = 0 := by
        have hmi := hm i
        change (act cs (χ.prod false) b) i ≤ 0 at hmi
        rw [prod_coord_ne χ false b hi] at hmi
        exact le_antisymm hmi (hb.2 i)
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
        by_contra! h
        exact F9.Glue.root_ne_zero cs hb.1 (Finsupp.ext fun i => h i)
      have hic : χ.colour i = false := by
        by_contra hcon
        exact hi (hout i hcon)
      have hpair : pair M (α i) b = b i := by
        rw [F9.Glue.geometricForm_comm, pair_expand_left, Finset.sum_eq_single i]
        · simp [F9.Glue.geometricForm_simpleRoot_self]
        · intro j _ hj
          by_cases hjc : χ.colour j = false
          · rw [F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hj (hjc.trans hic.symm),
              mul_zero]
          · rw [hout j hjc, zero_mul]
        · simp
      have hneg : (act cs (cs.simple i) b) i < 0 := by
        rw [F9.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
          F9.Glue.simpleRoot_apply_self, hpair, smul_eq_mul]
        have hpi : 0 < b i := lt_of_le_of_ne (hb.2 i) (Ne.symm hi)
        linarith
      have hnonpos : F9.IsNonpos (act cs (cs.simple i) b) :=
        ((F9.Glue.root_nonneg_or_nonpos cs _
          (F9.Glue.geometricRepresentation_mem_roots cs (cs.simple i) hb.1)).1).resolve_left
          (fun hp => (not_lt_of_ge (hp i)) hneg)
      apply hn
      refine ⟨i, hic, F8.Inv.eq_simpleRoot_of_support cs hb.1 hb.2 i (fun j hj => ?_)⟩
      have hnj := hnonpos j
      change (act cs (cs.simple i) b) j ≤ 0 at hnj
      have hcoord : (act cs (cs.simple i) b) j = b j := F8.Inv.simple_apply_apply_of_ne cs i b hj
      rw [hcoord] at hnj
      exact le_antisymm hnj (hb.2 j)
  · rintro ⟨i, hi, heq⟩
    have h := congrArg (act cs (χ.prod false)) heq
    rw [product_act_twice χ, prod_simple_eq_neg χ hi] at h
    exact F8.Inv.not_isNonneg_neg_simpleRoot i (h ▸ hb.2)

private theorem pair_first_split {i : B} (hi : χ.colour i = false) (b : V) :
    pair M (α i) b = b i +
      ∑ j ∈ classPart χ true Finset.univ, b j * pair M (α j) (α i) := by
  classical
  rw [F9.Glue.geometricForm_comm (α i) b, pair_expand_left, classPart, Finset.sum_filter]
  calc
    _ = ∑ j, ((if j = i then b i else 0) +
        if χ.colour j = true then b j * pair M (α j) (α i) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [hi, F9.Glue.geometricForm_simpleRoot_self]
      · cases hj : χ.colour j
        · have hz := F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji (hj.trans hi.symm)
          simp [hji, hz]
        · simp [hji]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem lambda_class_transport (b : V) :
    lambdaRoot (exchange χ) (act cs (χ.prod false) b) =
      act cs (χ.prod true) (lambdaRoot χ b) := by
  classical
  apply ext_simple_pair cs
  intro i
  rw [lambda_pair, ← classProduct_univ χ true, classProduct_adjoint]
  cases hi : χ.colour i
  · have hcoord := class_apply_coord (M := M) χ false Finset.univ b i
    rw [classProduct_univ, ite_eq_left (by simp [classPart, hi])] at hcoord
    rw [hcoord, class_apply]
    simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, lambda_pair]
    rw [pair_first_split χ hi b]
    have hsum :
        (∑ j ∈ classPart χ true Finset.univ,
          2 * pair M (α j) (α i) * (colourSign χ j * b j / 2)) =
        -(∑ j ∈ classPart χ true Finset.univ, b j * pair M (α j) (α i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hc := (Finset.mem_filter.mp hj).2
      simp [colourSign, hc]
      ring
    rw [hsum]
    simp [colourSign, exchange, hi]
    ring
  · rw [classProduct_univ, prod_simple_eq_neg χ hi, map_neg, LinearMap.neg_apply, lambda_pair]
    have hcoord := prod_coord_ne χ false b (show χ.colour i ≠ false by simp [hi])
    rw [hcoord]
    simp [colourSign, exchange, hi]
    ring

private theorem lambda_simple (i : B) :
    lambdaRoot χ (α i) = colourSign χ i • omega cs i := by
  classical
  simp [lambdaRoot, F9.simpleRoot, Finsupp.single_apply, mul_ite, ite_smul]

private theorem lambda_neg_simple (i : B) :
    lambdaRoot χ (-α i) = -(colourSign χ i • omega cs i) := by
  classical
  simp [lambdaRoot, F9.simpleRoot, Finsupp.single_apply, mul_ite, ite_smul, Finset.sum_neg_distrib]

private theorem class_fixes_weight (e : Bool) (S : Finset B) (i : B)
    (hi : i ∉ classPart χ e S) : act cs (classProduct χ e S) (omega cs i) = omega cs i := by
  classical
  rw [class_apply, Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [omega_pair, hji]

private theorem xi_weight_first {f : Finset (Label B m)} {i : B}
    (hi : χ.colour i = false) : act cs (xi χ f) (omega cs i) = omega cs i := by
  classical
  exact class_fixes_weight χ true _ i (by simp [classPart, hi])

private theorem xi_weight_member {f : Finset (Label B m)} {i : B}
    (hi : Sum.inl i ∈ f) : act cs (xi χ f) (omega cs i) = omega cs i := by
  classical
  exact class_fixes_weight χ true _ i (by simp [classPart, P, hi])

private theorem xi_on_positive {f : Finset (Label B m)} {b : V} {k : Fin (m + 1)}
    (hf : LabelFace χ f) (ha : Sum.inr (b, k) ∈ f) :
    act cs (xi χ f) (lambdaRoot χ b) = act cs (χ.prod true) (lambdaRoot χ b) := by
  classical
  rw [xi, ← classProduct_univ χ true, class_apply, class_apply]
  congr 1
  apply Finset.sum_subset
  · intro j hj
    simpa [classPart] using (Finset.mem_filter.mp hj).2
  · intro j hj hn
    have hjc := (Finset.mem_filter.mp hj).2
    have hneg : Sum.inl j ∈ f := by
      by_contra hnot
      exact hn (by simp [classPart, P, hnot, hjc])
    have hb : b j = 0 := hf.2 _ hneg _ ha (by simp)
    simp [lambda_pair, hb]

private theorem epsilon_cases (a : Label B m) : epsilon χ a = 1 ∨ epsilon χ a = -1 := by
  classical
  cases a with
  | inl i => cases h : χ.colour i <;> simp [epsilon, h]
  | inr a =>
      obtain ⟨b, k⟩ := a
      by_cases h : (∃ j, χ.colour j = false ∧ b = α j) ∧ 0 < k.val
      · exact Or.inr (by simp only [epsilon, ite_eq_left h])
      · exact Or.inl (by simp only [epsilon, ite_eq_right h])

private theorem transport_lambda {f : Finset (Label B m)} (hf : LabelFace χ f)
    {a : Label B m} (ha : a ∈ f) :
    lambda (exchange χ) (half χ a) = epsilon χ a • act cs (xi χ f) (lambda χ a) := by
  classical
  cases a with
  | inl i =>
      cases hi : χ.colour i
      · rw [half_neg_first χ hi]
        simp [lambda, root, lambda_simple, lambda_neg_simple, epsilon, colourSign, exchange, hi,
          xi_weight_first χ hi]
      · rw [half_neg_second χ hi]
        simp [lambda, root, lambda_neg_simple, epsilon, colourSign, exchange, hi, xi_weight_member χ ha]
  | inr a =>
      obtain ⟨b, k⟩ := a
      by_cases hn : ∃ j, χ.colour j = false ∧ b = α j
      · obtain ⟨i, hi, rfl⟩ := hn
        have hex : ∃ j, χ.colour j = false ∧ α i = α j := ⟨i, hi, rfl⟩
        by_cases hk : k.val = 0
        · rw [half_simple_first_zero χ hi k hk]
          simp [lambda, root, lambda_simple, lambda_neg_simple, epsilon, colourSign, exchange, hi, hk,
            xi_weight_first χ hi]
        · rw [half_simple_first_succ χ hi k (Nat.pos_of_ne_zero hk)]
          simp [lambda, root, lambda_simple, epsilon, colourSign, exchange, hi, hex,
            Nat.pos_of_ne_zero hk, xi_weight_first χ hi]
      · rw [half_ordinary χ k hn]
        simp [lambda, root, epsilon, hn, lambda_class_transport χ, xi_on_positive χ hf ha]

end HalfTransport

section LabelTransport

variable {m : ℕ} (χ : F9.Bicolouring cs)

private def FirstSimple (b : V) : Prop :=
  ∃ i, χ.colour i = false ∧ b = α i

open Classical in
private def undoHalf : Label B m → Label B m
  | .inl i => if χ.colour i = false then .inr (α i, 0) else .inl i
  | .inr (b, k) => if h : FirstSimple χ b then
      if hLast : k.val = m then .inl h.choose
      else .inr (b, ⟨k.val + 1, by omega⟩)
    else .inr (act cs (χ.prod false) b, k)

private theorem undo_half {a : Label B m} (ha : IsLabel cs a) :
    undoHalf χ (half χ a) = a := by
  classical
  cases a with
  | inl i =>
      cases hi : χ.colour i
      · rw [half_neg_first χ hi]
        have hx : FirstSimple χ (α i) := ⟨i, hi, rfl⟩
        simp only [undoHalf, dite_eq_left hx, Fin.val_last, dite_true, Sum.inl.injEq]
        exact (simple_inj hx.choose_spec.2).symm
      · rw [half_neg_second χ hi]
        simp [undoHalf, hi]
  | inr a =>
      obtain ⟨b, k⟩ := a
      by_cases hx : FirstSimple χ b
      · obtain ⟨i, hi, rfl⟩ := hx
        by_cases hk : k.val = 0
        · rw [half_simple_first_zero χ hi k hk]
          have hzero : k = 0 := Fin.ext hk
          simp [undoHalf, hi, hzero]
        · rw [half_simple_first_succ χ hi k (Nat.pos_of_ne_zero hk)]
          have hx : FirstSimple χ (α i) := ⟨i, hi, rfl⟩
          have hm : k.val - 1 ≠ m := by omega
          simp only [undoHalf, dite_eq_left hx, dite_eq_right hm, Sum.inr.injEq, Prod.mk.injEq, true_and]
          apply Fin.ext
          change k.val - 1 + 1 = k.val
          omega
      · rw [half_ordinary χ k hx]
        have hn := (prod_preserves_ordinary χ ha hx).2
        simp [undoHalf, show ¬ FirstSimple χ (act cs (χ.prod false) b) from hn, product_act_twice χ]

private theorem half_label_bijOn (m : ℕ) :
    Set.BijOn (half χ) {a : Label B m | IsLabel cs a} {a | IsLabel cs a} := by
  classical
  have hmap : Set.MapsTo (half χ) {a : Label B m | IsLabel cs a} {a | IsLabel cs a} := by
    intro a ha
    change IsLabel cs a at ha
    change IsLabel cs (half χ a)
    cases a with
    | inl i =>
        cases hi : χ.colour i
        · rw [half_neg_first χ hi]
          exact F8.Inv.simpleRoot_mem_positiveRoots cs i
        · rw [half_neg_second χ hi]
          trivial
    | inr a =>
        obtain ⟨b, k⟩ := a
        by_cases hex : FirstSimple χ b
        · obtain ⟨i, hi, rfl⟩ := hex
          by_cases hk : k.val = 0
          · rw [half_simple_first_zero χ hi k hk]
            trivial
          · rw [half_simple_first_succ χ hi k (Nat.pos_of_ne_zero hk)]
            exact ha
        · rw [half_ordinary χ k hex]
          exact (prod_preserves_ordinary χ ha hex).1
  let fromOrbit : B ⊕ ((W × B) × Fin (m + 1)) → Label B m
    | .inl i => .inl i
    | .inr ((w, i), k) => .inr (act cs w (α i), k)
  have hfin : {a : Label B m | IsLabel cs a}.Finite := by
    refine (Set.finite_range fromOrbit).subset ?_
    intro a ha
    change IsLabel cs a at ha
    cases a with
    | inl i => exact ⟨Sum.inl i, rfl⟩
    | inr a =>
        obtain ⟨b, k⟩ := a
        change b ∈ F9.positiveRoots cs at ha
        obtain ⟨w, i, rfl⟩ := ha.1
        exact ⟨Sum.inr ((w, i), k), rfl⟩
  apply (hfin.injOn_iff_bijOn_of_mapsTo hmap).mp
  intro a ha b hb h
  rw [← undo_half χ ha, ← undo_half χ hb, h]

private theorem exchange_prod (e : Bool) : (exchange χ).prod e = χ.prod (!e) := by
  classical
  unfold F9.Bicolouring.prod
  apply Finset.noncommProd_congr
  · ext i
    cases e <;> cases hi : χ.colour i <;> simp [exchange, hi]
  · simp

private theorem pair_weight (b : V) (i : B) : pair M b (omega cs i) = b i / 2 := by
  classical
  rw [pair_expand_left]
  simp [omega_pair, mul_ite, div_eq_mul_inv]

private theorem E_first_left {i : B} (hi : χ.colour i = false) (b : V) :
    E χ (α i) b = -(act cs (χ.prod false) b) i / 2 := by
  rw [E, xRoot, ← lambda_class_transport χ, lambda_pair]
  simp [colourSign, exchange, hi, neg_mul]

private theorem E_first_right {i : B} (hi : χ.colour i = false) (b : V) :
    E χ b (α i) = b i / 2 := by
  rw [E, xRoot, lambda_simple, show colourSign χ i = 1 by simp [colourSign, hi], one_smul,
    ← classProduct_univ, class_fixes_weight χ true _ i (by simp [classPart, hi]), pair_weight]

private theorem E_second_left {i : B} (hi : χ.colour i = true) (b : V) :
    E χ (α i) b = b i / 2 := by
  rw [E, xRoot, ← classProduct_univ, classProduct_adjoint, classProduct_univ,
    prod_simple_eq_neg χ hi, map_neg, LinearMap.neg_apply, lambda_pair]
  simp [colourSign, hi, neg_mul]
  ring

private theorem E_second_right {i : B} (hi : χ.colour i = true) (b : V) :
    E χ b (α i) = -(act cs (χ.prod true) b) i / 2 := by
  rw [E, xRoot, lambda_simple, show colourSign χ i = -1 by simp [colourSign, hi], neg_one_smul,
    ← classProduct_univ, classProduct_adjoint, classProduct_univ, map_neg, pair_weight, neg_div]

private theorem E_half_ordinary (a b : V) :
    E (exchange χ) (act cs (χ.prod false) a) (act cs (χ.prod false) b) = E χ a b := by
  rw [E, xRoot, lambda_class_transport χ, exchange_prod]
  exact F9.Glue.geometricForm_geometricRepresentation cs (χ.prod false) a _

end LabelTransport

section CompatibilityTransport

variable {m : ℕ} (χ : F9.Bicolouring cs)

private def simpleLabel (i : B) : Option (Fin (m + 1)) → Label B m
  | none => .inl i
  | some k => .inr (α i, k)

private def previousColour : Option (Fin (m + 1)) → Option (Fin (m + 1))
  | none => some (Fin.last m)
  | some k => if k.val = 0 then none else some ⟨k.val - 1, by omega⟩

private theorem simple_label_valid (i : B) (t : Option (Fin (m + 1))) :
    IsLabel cs (simpleLabel i t) := by
  cases t with
  | none => trivial
  | some k => exact F8.Inv.simpleRoot_mem_positiveRoots cs i

private theorem half_simpleLabel {i : B} (hi : χ.colour i = false)
    (t : Option (Fin (m + 1))) :
    half χ (simpleLabel i t) = simpleLabel i (previousColour t) := by
  cases t with
  | none => exact half_neg_first χ hi
  | some k =>
      by_cases hk : k.val = 0
      · simpa [simpleLabel, previousColour, hk] using half_simple_first_zero χ hi k hk
      · simpa [simpleLabel, previousColour, hk] using
          half_simple_first_succ χ hi k (Nat.pos_of_ne_zero hk)

private inductive LabelCase : Label B m → Prop
  | secondNegative (i : B) (hi : χ.colour i = true) : LabelCase (.inl i)
  | firstSimple (i : B) (hi : χ.colour i = false) (t : Option (Fin (m + 1))) :
      LabelCase (simpleLabel i t)
  | ordinary (b : V) (k : Fin (m + 1)) (hb : b ∈ F9.positiveRoots cs)
      (hn : ¬ FirstSimple χ b) : LabelCase (.inr (b, k))

private theorem label_case {a : Label B m} (ha : IsLabel cs a) : LabelCase χ a := by
  classical
  cases a with
  | inl i =>
      cases hi : χ.colour i
      · exact .firstSimple i hi none
      · exact .secondNegative i hi
  | inr a =>
      obtain ⟨b, k⟩ := a
      by_cases hd : FirstSimple χ b
      · obtain ⟨i, hi, rfl⟩ := hd
        exact .firstSimple i hi (some k)
      · exact .ordinary b k ha hd

private theorem compatible_comm (a b : Label B m) :
    Compatible χ a b ↔ Compatible χ b a := by
  rcases a with i | ⟨a, k⟩ <;> rcases b with j | ⟨b, l⟩
  · exact ne_comm
  · rfl
  · rfl
  · simp only [Compatible]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₂, h₁, fun h => (h₃ h.symm).symm⟩

private theorem compatible_negative_other {i j : B} (h : i ≠ j) (t : Option (Fin (m + 1))) :
    Compatible χ (.inl i) (simpleLabel j t) := by
  cases t with
  | none => exact h
  | some k => exact F8.Inv.simpleRoot_apply_of_ne h

private theorem E_simple_same_class {i j : B} (h : χ.colour i = χ.colour j) :
    E χ (α i) (α j) = α j i / 2 := by
  cases hi : χ.colour i
  · rw [E_first_left χ hi, prod_simple_eq_neg χ (h.symm.trans hi), Finsupp.neg_apply, neg_neg]
  · exact E_second_left χ hi _

private theorem compatible_simple_same_class {i j : B}
    (hcolour : χ.colour i = χ.colour j) (t s : Option (Fin (m + 1)))
    (hne : simpleLabel i t ≠ simpleLabel j s) :
    Compatible χ (simpleLabel i t) (simpleLabel j s) ↔ i ≠ j := by
  classical
  cases t with
  | none =>
      cases s with
      | none => rfl
      | some l =>
          simpa [simpleLabel, Compatible, F9.simpleRoot, Finsupp.single_apply] using
            (ne_comm : j ≠ i ↔ i ≠ j)
  | some k =>
      cases s with
      | none => simp [simpleLabel, Compatible, F9.simpleRoot, Finsupp.single_apply, eq_comm]
      | some l =>
          simp only [simpleLabel, Compatible, E_simple_same_class χ hcolour,
            E_simple_same_class χ hcolour.symm]
          by_cases h : i = j
          · subst j
            have hk : k ≠ l := fun eq => hne (by simp [eq])
            rcases lt_or_gt_of_ne hk with hlt | hgt
            · simp [hlt, F9.Glue.simpleRoot_apply_self]
            · simp [hgt, F9.Glue.simpleRoot_apply_self]
          · have hz : (α j : V) i = 0 := F8.Inv.simpleRoot_apply_of_ne h
            have hz' : (α i : V) j = 0 := F8.Inv.simpleRoot_apply_of_ne (Ne.symm h)
            simp [h, hz, hz']

private theorem compatible_first_ordinary {i : B} (hi : χ.colour i = false)
    (t : Option (Fin (m + 1))) (b : V) (k : Fin (m + 1))
    (hb : 0 ≤ b i) (hb' : 0 ≤ (act cs (χ.prod false) b) i) :
    Compatible χ (simpleLabel i t) (.inr (b, k)) ↔
      match t with
      | none => b i = 0
      | some l => if l ≤ k then (act cs (χ.prod false) b) i = 0 else b i = 0 := by
  cases t with
  | none => rfl
  | some l =>
      change ((l < k → E χ (α i) b = 0) ∧
        (k < l → E χ b (α i) = 0) ∧
        (l = k → 0 ≤ E χ (α i) b ∧ 0 ≤ E χ b (α i))) ↔
        if l ≤ k then (act cs (χ.prod false) b) i = 0 else b i = 0
      rw [E_first_left χ hi, E_first_right χ hi]
      rcases lt_trichotomy l k with h | h | h
      · simp [h, h.ne, h.le, not_lt_of_ge h.le]
      · subst l
        have hright : 0 ≤ b i / 2 := by positivity
        have hleft : 0 ≤ -(act cs (χ.prod false) b) i / 2 ↔
            (act cs (χ.prod false) b) i = 0 := by
          constructor <;> intro h <;> linarith
        simp [hright, hleft]
      · simp [h, h.ne', not_le_of_gt h, not_lt_of_ge h.le]

private theorem compatible_second_ordinary {i : B} (hi : χ.colour i = true)
    (t : Option (Fin (m + 1))) (b : V) (k : Fin (m + 1))
    (hb : 0 ≤ b i) (hb' : 0 ≤ (act cs (χ.prod true) b) i) :
    Compatible χ (simpleLabel i t) (.inr (b, k)) ↔
      match t with
      | none => b i = 0
      | some l => if l < k then b i = 0 else (act cs (χ.prod true) b) i = 0 := by
  cases t with
  | none => rfl
  | some l =>
      change ((l < k → E χ (α i) b = 0) ∧
        (k < l → E χ b (α i) = 0) ∧
        (l = k → 0 ≤ E χ (α i) b ∧ 0 ≤ E χ b (α i))) ↔
        if l < k then b i = 0 else (act cs (χ.prod true) b) i = 0
      rw [E_second_left χ hi, E_second_right χ hi]
      rcases lt_trichotomy l k with h | h | h
      · simp [h, h.ne, not_lt_of_ge h.le]
      · subst l
        have hleft : 0 ≤ b i / 2 := by positivity
        have hright : 0 ≤ -(act cs (χ.prod true) b) i / 2 ↔
            (act cs (χ.prod true) b) i = 0 := by
          constructor <;> intro h <;> linarith
        simp [hleft, hright]
      · simp [h, h.ne', not_lt_of_ge h.le]

private theorem compatible_half_with_secondNegative {i : B} (hi : χ.colour i = true)
    {b : Label B m} (hb : IsLabel cs b) :
    Compatible (exchange χ) (half χ (.inl i)) (half χ b) ↔ Compatible χ (.inl i) b := by
  cases label_case χ hb with
  | secondNegative j hj => rw [half_neg_second χ hi, half_neg_second χ hj]; rfl
  | firstSimple j hj t =>
      rw [half_neg_second χ hi, half_simpleLabel χ hj t]
      have hne : i ≠ j := by
        intro h
        subst j
        simp_all
      exact iff_of_true (compatible_negative_other (exchange χ) hne _) (compatible_negative_other χ hne _)
  | ordinary b k hpos hn =>
      rw [half_neg_second χ hi, half_ordinary χ k hn]
      change (act cs (χ.prod false) b) i = 0 ↔ b i = 0
      rw [prod_coord_ne χ false b (by simp [hi])]

private theorem compatible_half_first_ordinary {i : B} (hi : χ.colour i = false)
    (t : Option (Fin (m + 1))) (b : V) (k : Fin (m + 1))
    (hb : b ∈ F9.positiveRoots cs) (hn : ¬ FirstSimple χ b) :
    Compatible (exchange χ) (half χ (simpleLabel i t)) (half χ (.inr (b, k))) ↔
      Compatible χ (simpleLabel i t) (.inr (b, k)) := by
  have hb' := (prod_preserves_ordinary χ hb hn).1
  have hback : act cs ((exchange χ).prod true) (act cs (χ.prod false) b) = b := by
    rw [exchange_prod]
    exact product_act_twice χ false b
  rw [half_simpleLabel χ hi t, half_ordinary χ k hn]
  rw [compatible_first_ordinary χ hi t b k (hb.2 i) (hb'.2 i)]
  rw [compatible_second_ordinary (exchange χ) (show (exchange χ).colour i = true by
    simp [exchange, hi]) (previousColour t) _ k (hb'.2 i) (hback.symm ▸ hb.2 i)]
  cases t with
  | none => simp [previousColour, not_lt_of_ge (Fin.le_last k), hback]
  | some l =>
      by_cases hl : l.val = 0
      · have hle : l ≤ k := by change l.val ≤ k.val; omega
        simp [previousColour, hl, hle]
      · have hlt : (⟨l.val - 1, by omega⟩ : Fin (m + 1)) < k ↔ l ≤ k := by
          change l.val - 1 < k.val ↔ l.val ≤ k.val
          omega
        simp [previousColour, hl, hlt, hback]

private theorem compatible_half_with_firstSimple {i : B} (hi : χ.colour i = false)
    (t : Option (Fin (m + 1))) {b : Label B m} (hb : IsLabel cs b) (hne : simpleLabel i t ≠ b) :
    Compatible (exchange χ) (half χ (simpleLabel i t)) (half χ b) ↔
      Compatible χ (simpleLabel i t) b := by
  cases label_case χ hb with
  | secondNegative j hj =>
      rw [compatible_comm (exchange χ) (half χ (simpleLabel i t)) _,
        compatible_comm χ (simpleLabel i t) _]
      exact compatible_half_with_secondNegative χ hj (simple_label_valid (cs := cs) i t)
  | firstSimple j hj s =>
      have noeq : half χ (simpleLabel i t) ≠ half χ (simpleLabel j s) :=
        fun h => hne ((half_label_bijOn χ m).injOn (simple_label_valid i t)
          (simple_label_valid j s) h)
      rw [half_simpleLabel χ hi t, half_simpleLabel χ hj s] at noeq ⊢
      rw [compatible_simple_same_class χ (hi.trans hj.symm) t s hne,
        compatible_simple_same_class (exchange χ) (by simp [exchange, hi, hj]) _ _ noeq]
  | ordinary b k hp hn =>
      exact compatible_half_first_ordinary χ hi t b k hp hn

private theorem compatible_half {a b : Label B m} (ha : IsLabel cs a) (hb : IsLabel cs b)
    (hne : a ≠ b) :
    Compatible (exchange χ) (half χ a) (half χ b) ↔ Compatible χ a b := by
  cases label_case χ ha with
  | secondNegative i hi => exact compatible_half_with_secondNegative χ hi hb
  | firstSimple i hi t => exact compatible_half_with_firstSimple χ hi t hb hne
  | ordinary a k hp hn =>
      cases label_case χ hb with
      | secondNegative i hi =>
          rw [compatible_comm (exchange χ) _ (half χ (.inl i)), compatible_comm χ _ (.inl i)]
          exact compatible_half_with_secondNegative χ hi hp
      | firstSimple i hi t =>
          rw [compatible_comm (exchange χ) _ (half χ (simpleLabel i t)),
            compatible_comm χ _ (simpleLabel i t)]
          exact compatible_half_first_ordinary χ hi t a k hp hn
      | ordinary b l hbp hbn =>
          rw [half_ordinary χ k hn, half_ordinary χ l hbn]
          simp [Compatible, E_half_ordinary χ]

end CompatibilityTransport

section ParkingTransport

variable {m : ℕ} (χ : F9.Bicolouring cs)

private theorem xi_sq (f : Finset (Label B m)) : xi χ f * xi χ f = 1 :=
  class_sq χ true _

private theorem xi_positive {f : Finset (Label B m)} (hf : Positive f) :
    xi χ f = χ.prod true := by
  classical
  have hP : P f = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    exact hf _ ((Finset.mem_filter.mp hi).2)
  simp only [xi, hP, Finset.sdiff_empty, classProduct_univ]

open Classical in
private theorem half_label_face_iff {f : Finset (Label B m)}
    (hv : ∀ a ∈ f, IsLabel cs a) :
    LabelFace (exchange χ) (f.image (half χ)) ↔ LabelFace χ f := by
  classical
  have hbij := half_label_bijOn χ m
  constructor
  · intro h
    refine ⟨hv, fun a ha b hb hne => ?_⟩
    have hh : half χ a ≠ half χ b := fun e => hne (hbij.injOn (hv _ ha) (hv _ hb) e)
    exact (compatible_half χ (hv _ ha) (hv _ hb) hne).mp
      (h.2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hh)
  · intro h
    constructor
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hbij.mapsTo (hv a ha)
    · intro a ha b hb hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hn : x ≠ y := fun e => hne (congrArg (half χ) e)
      exact (compatible_half χ (hv _ hx) (hv _ hy) hn).mpr (h.2 _ hx _ hy hn)

open Classical in
private theorem label_face_half_bijOn :
    Set.BijOn (fun f : Finset (Label B m) => f.image (half χ))
      {f | LabelFace χ f} {f | LabelFace (exchange χ) f} := by
  classical
  have hbij := half_label_bijOn χ m
  refine ⟨fun f hf => (half_label_face_iff χ hf.1).mpr hf, ?_, ?_⟩
  · intro f hf g hg heq
    change LabelFace χ f at hf
    change LabelFace χ g at hg
    have sub (X Y : Finset (Label B m)) (hx : LabelFace χ X) (hy : LabelFace χ Y)
        (h : X.image (half χ) = Y.image (half χ)) : X ⊆ Y := by
      intro a ha
      have hmem := Finset.mem_image_of_mem (half χ) ha
      rw [h] at hmem
      obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hmem
      rwa [hbij.injOn (hy.1 _ hb) (hx.1 _ ha) hEq] at hb
    exact Finset.Subset.antisymm (sub f g hf hg heq) (sub g f hg hf heq.symm)
  · intro g hg
    change LabelFace (exchange χ) g at hg
    let f := g.image (undoHalf χ)
    have preimage (b : Label B m) (hb : b ∈ g) :
        IsLabel cs (undoHalf χ b) ∧ half χ (undoHalf χ b) = b := by
      obtain ⟨a, ha, rfl⟩ := hbij.surjOn (hg.1 b hb)
      rw [undo_half χ ha]
      exact ⟨ha, rfl⟩
    have heq : f.image (half χ) = g := by
      unfold f
      rw [Finset.image_image]
      ext b
      constructor
      · intro hb
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hb
        change half χ (undoHalf χ a) = b at he
        rw [(preimage a ha).2] at he
        rwa [← he]
      · intro hb
        exact Finset.mem_image.mpr ⟨b, hb, (preimage b hb).2⟩
    have hv : ∀ a ∈ f, IsLabel cs a := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact (preimage b hb).1
    exact ⟨f, (half_label_face_iff χ hv).mp (heq.symm ▸ hg), heq⟩

private theorem vertex_half_equivariant (w : W) (p : Point B m) :
    vertexHalf χ (vertexAct cs w p) = vertexAct cs w (vertexHalf χ p) := by
  simp [vertexHalf, vertexAct, map_smul]

open Classical in
private theorem point_face_half (f : Finset (Label B m)) (w : W) (hf : LabelFace χ f) :
    (pointFace χ f w).image (vertexHalf χ) = pointFace (exchange χ) (f.image (half χ)) (w * xi χ f) := by
  classical
  simp only [pointFace, Finset.image_image]
  apply Finset.image_congr
  intro a ha
  refine Prod.ext ?_ ?_
  · rfl
  change epsilon χ a • act cs w (lambda χ a) =
    act cs (w * xi χ f) (lambda (exchange χ) (half χ a))
  rw [transport_lambda χ hf ha, map_smul, ← F9.Glue.geometricRepresentation_mul_apply,
    mul_assoc, xi_sq χ f, mul_one]

private theorem epsilon_injective (a : Label B m) :
    Function.Injective (fun v : V => epsilon χ a • v) := by
  rcases epsilon_cases χ a with h | h
  · simp [h, Function.Injective]
  · simp [h, Function.Injective]

private theorem vertex_valid {p : Point B m} (hp : p ∈ vertices (parking χ false m)) :
    IsLabel cs p.1 := by
  classical
  obtain ⟨Q, ⟨f, w, hf, _, rfl⟩, hp⟩ := hp
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  exact hf.1 _ ha

private theorem half_point_inj {p q : Point B m}
    (hp : IsLabel cs p.1) (hq : IsLabel cs q.1) (h : vertexHalf χ p = vertexHalf χ q) :
    p = q := by
  have hlabel := (half_label_bijOn χ m).injOn hp hq (congrArg Prod.fst h)
  apply Prod.ext hlabel
  have he := congrArg Prod.snd h
  change epsilon χ p.1 • p.2 = epsilon χ q.1 • q.2 at he
  rw [← hlabel] at he
  exact epsilon_injective χ p.1 he

open Classical in
private theorem half_point_face_bijOn :
    Set.BijOn (fun Q : Finset (Point B m) => Q.image (vertexHalf χ))
      (parking χ false m) (parking (exchange χ) false m) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro Q ⟨f, w, hf, _, rfl⟩
    exact ⟨f.image (half χ), w * xi χ f, (label_face_half_bijOn χ).mapsTo hf, by simp,
      point_face_half χ f w hf⟩
  · intro Q hQ Q' hQ' hEq
    have sub (X Y : Finset (Point B m)) (hx : X ∈ parking χ false m) (hy : Y ∈ parking χ false m)
        (h : X.image (vertexHalf χ) = Y.image (vertexHalf χ)) : X ⊆ Y := by
      intro a ha
      have hm := Finset.mem_image_of_mem (vertexHalf χ) ha
      rw [h] at hm
      obtain ⟨b, hb, eq⟩ := Finset.mem_image.mp hm
      have hab := half_point_inj χ (vertex_valid χ ⟨Y, hy, hb⟩)
        (vertex_valid χ ⟨X, hx, ha⟩) eq
      rwa [hab] at hb
    exact Finset.Subset.antisymm (sub Q Q' hQ hQ' hEq) (sub Q' Q hQ' hQ hEq.symm)
  · rintro Q ⟨f', z, hf', _, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (label_face_half_bijOn χ).surjOn hf'
    refine ⟨pointFace χ f (z * xi χ f), ⟨f, z * xi χ f, hf, by simp, rfl⟩, ?_⟩
    change (pointFace χ f (z * xi χ f)).image (vertexHalf χ) =
      pointFace (exchange χ) (f.image (half χ)) z
    rw [point_face_half χ f (z * xi χ f) hf, mul_assoc, xi_sq χ f, mul_one]

private theorem half_vertex_bijOn :
    Set.BijOn (vertexHalf χ) (vertices (parking χ false m))
      (vertices (parking (exchange χ) false m)) := by
  classical
  have hfaces := half_point_face_bijOn χ (m := m)
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨Q, hQ, hp⟩
    exact ⟨Q.image (vertexHalf χ), hfaces.mapsTo hQ, Finset.mem_image_of_mem _ hp⟩
  · intro p hp q hq h
    exact half_point_inj χ (vertex_valid χ hp) (vertex_valid χ hq) h
  · rintro p ⟨Q, hQ, hp⟩
    obtain ⟨R, hR, rfl⟩ := hfaces.surjOn hQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, ⟨R, hR, hq⟩, rfl⟩

open Classical in
private theorem point_face_half_iff (Q : Finset (Point B m))
    (hv : ∀ p ∈ Q, p ∈ vertices (parking χ false m)) :
    Q ∈ parking χ false m ↔ Q.image (vertexHalf χ) ∈ parking (exchange χ) false m := by
  classical
  have hfaces := half_point_face_bijOn χ (m := m)
  refine ⟨fun hQ => hfaces.mapsTo hQ, fun h => ?_⟩
  obtain ⟨R, hR, hEq⟩ := hfaces.surjOn h
  change R.image (vertexHalf χ) = Q.image (vertexHalf χ) at hEq
  suffices R = Q by rwa [← this]
  apply Finset.Subset.antisymm
  · intro p hp
    have hm := Finset.mem_image_of_mem (vertexHalf χ) hp
    rw [hEq] at hm
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hm
    have eq := half_point_inj χ (vertex_valid χ (hv _ hq)) (vertex_valid χ ⟨R, hR, hp⟩) he
    rwa [eq] at hq
  · intro p hp
    have hm := Finset.mem_image_of_mem (vertexHalf χ) hp
    rw [← hEq] at hm
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hm
    have eq := half_point_inj χ (vertex_valid χ ⟨R, hR, hq⟩) (vertex_valid χ (hv _ hp)) he
    rwa [eq] at hq

private theorem conjugation_twice {x : W} (hx : x * x = 1) (g : W) : x * (x * g * x) * x = g := by
  calc
    _ = (x * x) * g * (x * x) := by simp [mul_assoc]
    _ = g := by simp [hx]

open Classical in
private theorem half_stabilizer {f : Finset (Label B m)} (hf : LabelFace χ f) :
    stabilizer (exchange χ) (f.image (half χ)) =
      (fun g => xi χ f * g * xi χ f) '' stabilizer χ f := by
  classical
  ext g
  constructor
  · intro hg
    refine ⟨xi χ f * g * xi χ f, ?_, conjugation_twice (xi_sq χ f) g⟩
    intro a ha
    have he := hg _ (Finset.mem_image_of_mem (half χ) ha)
    rw [transport_lambda χ hf ha, map_smul] at he
    have he' := epsilon_injective χ a he
    simp only [F9.Glue.geometricRepresentation_mul_apply]
    rw [he', ← F9.Glue.geometricRepresentation_mul_apply, xi_sq χ f,
      F9.Glue.geometricRepresentation_one_apply]
  · rintro ⟨r, hr, rfl⟩ b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [transport_lambda χ hf ha, map_smul]
    simp only [F9.Glue.geometricRepresentation_mul_apply]
    rw [← F9.Glue.geometricRepresentation_mul_apply (cs := cs) (xi χ f) (xi χ f),
      xi_sq χ f, F9.Glue.geometricRepresentation_one_apply, hr a ha]

open Classical in
private theorem half_coset {f : Finset (Label B m)} (hf : LabelFace χ f) (w : W) :
    (fun g => g * xi χ f) '' parkingCoset χ f w =
      parkingCoset (exchange χ) (f.image (half χ)) (w * xi χ f) := by
  simp only [parkingCoset, half_stabilizer χ hf, Set.image_image]
  congr 1
  funext g
  calc
    _ = (w * (xi χ f * xi χ f)) * g * xi χ f := by rw [xi_sq χ f, mul_one]
    _ = _ := by simp only [mul_assoc]

theorem remark25 : HalfStepStatement χ m := by
  classical
  refine ⟨half_vertex_bijOn χ, point_face_half χ, fun a b ha hb hne => compatible_half χ ha hb hne,
    label_face_half_bijOn χ, ?_, fun Q hQ => point_face_half_iff χ Q hQ, vertex_half_equivariant χ,
    fun f _ hp => xi_positive χ hp⟩
  intro f hf
  exact ⟨xi_sq χ f, fun a _ => epsilon_cases χ a, fun _ ha => transport_lambda χ hf ha,
    half_stabilizer χ hf, half_coset χ hf⟩

end ParkingTransport

section ShellingTransport

variable {A : Type*} {K : Set (Finset A)} {before : Finset A → Finset A → Prop}

private theorem facet_equiv (e : Finset A ≃ Finset A)
    (hmem : ∀ Q, e Q ∈ K ↔ Q ∈ K)
    (hsub : ∀ T Q, e T ⊆ e Q ↔ T ⊆ Q) (Q : Finset A) :
    IsFacet K (e Q) ↔ IsFacet K Q := by
  constructor
  · intro h
    refine ⟨(hmem Q).mp h.1, fun T hT hQT => ?_⟩
    exact e.injective (h.2 (e T) ((hmem T).mpr hT) ((hsub Q T).mpr hQT))
  · intro h
    refine ⟨(hmem Q).mpr h.1, fun T hT hQT => ?_⟩
    have ht : e.symm T ∈ K := (hmem _).mp (by simpa using hT)
    have hq : Q ⊆ e.symm T := (hsub _ _).mp (by simpa using hQT)
    simpa using congrArg e (h.2 (e.symm T) ht hq)

private theorem first_equiv (e : Finset A ≃ Finset A)
    (hmem : ∀ Q, e Q ∈ K ↔ Q ∈ K)
    (hsub : ∀ T Q, e T ⊆ e Q ↔ T ⊆ Q) (Q T : Finset A) :
    IsFirst K (fun X Y => before (e X) (e Y)) Q T ↔
      IsFirst K before (e Q) (e T) := by
  have hfacet := facet_equiv e hmem hsub
  constructor
  · intro h
    refine ⟨(hfacet Q).mpr h.1, (hsub T Q).mpr h.2.1, ?_⟩
    rintro ⟨X, hx, hlt, ht⟩
    have hxfac : IsFacet K (e.symm X) := (hfacet _).mp (by simpa using hx)
    exact h.2.2 ⟨e.symm X, hxfac, by simpa using hlt, (hsub _ _).mp (by simpa using ht)⟩
  · intro h
    exact ⟨(hfacet Q).mp h.1, (hsub T Q).mp h.2.1, fun ⟨X, hx, hlt, ht⟩ =>
      h.2.2 ⟨e X, (hfacet X).mpr hx, hlt, (hsub T X).mpr ht⟩⟩

private theorem pullback_shelling {d : ℤ} (h : Shelling K before d)
    (e : Finset A ≃ Finset A)
    (hmem : ∀ Q, e Q ∈ K ↔ Q ∈ K)
    (hsub : ∀ T Q, e T ⊆ e Q ↔ T ⊆ Q) :
    Shelling K (fun X Y => before (e X) (e Y)) d := by
  have hfacet := facet_equiv e hmem hsub
  refine {
    empty := h.empty
    closed := h.closed
    pureDimension := h.pureDimension
    irreflexive := fun Q hQ => h.irreflexive (e Q) ((hfacet Q).mpr hQ)
    transitive := fun X Y Z hx hy hz =>
      h.transitive (e X) (e Y) (e Z) ((hfacet X).mpr hx) ((hfacet Y).mpr hy) ((hfacet Z).mpr hz)
    total := fun X Y hx hy hn =>
      h.total (e X) (e Y) ((hfacet X).mpr hx) ((hfacet Y).mpr hy) (fun he => hn (e.injective he))
    covered := fun T ht => ?_
    intervals := fun Q hQ => ?_ }
  · obtain ⟨Q, hQ⟩ := h.covered (e T) ((hmem T).mpr ht)
    exact ⟨e.symm Q, (first_equiv (before := before) e hmem hsub _ _).mpr (by simpa using hQ)⟩
  · obtain ⟨R, hRQ, hR⟩ := h.intervals (e Q) ((hfacet Q).mpr hQ)
    refine ⟨e.symm R, (hsub _ _).mp (by simpa using hRQ), ?_⟩
    intro T ht
    rw [first_equiv e hmem hsub, hR (e T) ((hsub T Q).mpr ht)]
    simpa using (hsub (e.symm R) T)

end ShellingTransport

section ChamberTranslate

variable {m : ℕ} (χ : F9.Bicolouring cs)

private theorem vertexAct_mul (x y : W) (p : Point B m) :
    vertexAct cs x (vertexAct cs y p) = vertexAct cs (x * y) p := by
  simp [vertexAct]

private theorem vertexAct_one (p : Point B m) : vertexAct cs 1 p = p := by
  simp [vertexAct]

private theorem vertexAct_injective (w : W) : Function.Injective (vertexAct cs (m := m) w) :=
  fun a b h => calc
    a = vertexAct cs w⁻¹ (vertexAct cs w a) := by rw [vertexAct_mul, inv_mul_cancel, vertexAct_one]
    _ = vertexAct cs w⁻¹ (vertexAct cs w b) := congrArg (vertexAct cs w⁻¹) h
    _ = b := by rw [vertexAct_mul, inv_mul_cancel, vertexAct_one]

private theorem translate_mul (x y : W) (Q : Finset (Point B m)) :
    translate cs x (translate cs y Q) = translate cs (x * y) Q := by
  classical
  simp [translate, Finset.image_image, Function.comp_def, vertexAct_mul]

private theorem translate_one (Q : Finset (Point B m)) : translate cs 1 Q = Q := by
  classical
  have he : vertexAct cs (m := m) 1 = id := funext vertexAct_one
  simp [translate, he]

private def translateEquiv (cs : CoxeterSystem M W) (ρ : W) :
    Finset (Point B m) ≃ Finset (Point B m) where
  toFun := translate cs ρ⁻¹
  invFun := translate cs ρ
  left_inv Q := by rw [translate_mul, mul_inv_cancel, translate_one]
  right_inv Q := by rw [translate_mul, inv_mul_cancel, translate_one]

private theorem translate_subset (w : W) (Q T : Finset (Point B m)) :
    translate cs w Q ⊆ translate cs w T ↔ Q ⊆ T := by
  classical
  exact Finset.image_subset_image_iff (vertexAct_injective w)

private theorem translate_pointFace (f : Finset (Label B m)) (x y : W) :
    translate cs x (pointFace χ f y) = pointFace χ f (x * y) := by
  classical
  simp [translate, pointFace, Finset.image_image, Function.comp_def, vertexAct]

private theorem translate_into_parking {positivePart : Bool} {Q : Finset (Point B m)}
    (hQ : Q ∈ parking χ positivePart m) (w : W) :
    translate cs w Q ∈ parking χ positivePart m := by
  obtain ⟨f, z, hf, hp, rfl⟩ := hQ
  exact ⟨f, w * z, hf, hp, translate_pointFace χ f w z⟩

private theorem translate_parking_iff {positivePart : Bool} (w : W) (Q : Finset (Point B m)) :
    translate cs w Q ∈ parking χ positivePart m ↔ Q ∈ parking χ positivePart m := by
  refine ⟨fun h => ?_, fun h => translate_into_parking χ h w⟩
  have hh := translate_into_parking χ h w⁻¹
  rwa [translate_mul, inv_mul_cancel, translate_one] at hh

/-- Positions in the frame of the length–LEX order, expressed on the original point faces. -/
def frameVector (positivePart : Bool) (p : Point B m) : V :=
  if positivePart then epsilon χ p.1 • p.2 else p.2

private theorem frameVector_act (positivePart : Bool) (w : W) (p : Point B m) :
    frameVector χ positivePart (vertexAct cs w p) = act cs w (frameVector χ positivePart p) := by
  cases positivePart <;> simp [frameVector, vertexAct, map_smul]

/-- At a vertex omitted by the restriction face, the positive wall annihilates the
other vertices of the facet and pairs positively with the omitted one. -/
def PositiveFreeWalls (positivePart : Bool) (m : ℕ)
    (before : Finset (Point B m) → Finset (Point B m) → Prop) : Prop :=
  ∀ Q, IsFacet (parking χ positivePart m) Q →
    ∀ R, IsRestriction (parking χ positivePart m) before Q R →
      ∀ p ∈ Q, p ∉ R →
        ∃ g ∈ F9.positiveRoots cs, 0 < pair M g (frameVector χ positivePart p) ∧
          ∀ q ∈ Q, q ≠ p → pair M g (frameVector χ positivePart q) = 0

/-- Translate any parking-complex shelling whose free walls have the printed orientation. -/
theorem prescribed_of_positive_walls (positivePart : Bool) {d : ℤ}
    {before : Finset (Point B m) → Finset (Point B m) → Prop}
    (h : Shelling (parking χ positivePart m) before d)
    (hw : PositiveFreeWalls χ positivePart m before) {σ : Finset (Point B m)} :
    ∃ ρ : W,
      let K := parking χ positivePart m
      let tr := fun Q Q' => before (translate cs ρ⁻¹ Q) (translate cs ρ⁻¹ Q')
      Shelling K tr d ∧
        ∀ Q, IsFacet K Q → σ ⊆ Q → ∃ R, IsRestriction K tr Q R ∧ σ ⊆ R := by
  classical
  let v := -(∑ p ∈ σ, frameVector χ positivePart p)
  obtain ⟨ρ, hρ⟩ := negative_wall_frame cs v
  let e : Finset (Point B m) ≃ Finset (Point B m) := translateEquiv cs ρ
  have hmem (Q : Finset (Point B m)) : e Q ∈ parking χ positivePart m ↔ Q ∈ parking χ positivePart m :=
    translate_parking_iff χ _ _
  have hsub (T Q : Finset (Point B m)) : e T ⊆ e Q ↔ T ⊆ Q := translate_subset _ _ _
  refine ⟨ρ, pullback_shelling h e hmem hsub, ?_⟩
  intro Q hQ hσ
  have hfac := (facet_equiv e hmem hsub Q).mpr hQ
  obtain ⟨S, hSQ, hS⟩ := h.intervals (e Q) hfac
  refine ⟨e.symm S, ⟨(hsub _ _).mp (by simpa using hSQ), ?_⟩, ?_⟩
  · intro T ht
    change IsFirst _ (fun X Y => before (e X) (e Y)) Q T ↔ e.symm S ⊆ T
    rw [first_equiv e hmem hsub, hS (e T) ((hsub T Q).mpr ht)]
    simpa using (hsub (e.symm S) T)
  · intro p hp
    let p₀ := vertexAct cs ρ⁻¹ p
    have hp₀σ : p₀ ∈ e σ := Finset.mem_image_of_mem _ hp
    have hp₀Q : p₀ ∈ e Q := ((hsub σ Q).mpr hσ) hp₀σ
    have hpS : p₀ ∈ S := by
      by_contra hnot
      obtain ⟨g, hg, hpos, horth⟩ := hw (e Q) hfac S ⟨hSQ, hS⟩ p₀ hp₀Q hnot
      have hsum : (∑ q ∈ e σ, frameVector χ positivePart q) =
          act cs ρ⁻¹ (∑ q ∈ σ, frameVector χ positivePart q) := by
        change (∑ q ∈ σ.image (vertexAct cs ρ⁻¹), frameVector χ positivePart q) = _
        rw [Finset.sum_image (fun a _ b _ eq => vertexAct_injective _ eq)]
        simp only [map_sum, frameVector_act]
      have hlt : pair M g (act cs ρ⁻¹ v) < 0 := by
        rw [show v = -(∑ q ∈ σ, frameVector χ positivePart q) from rfl, map_neg, ← hsum,
          map_neg, map_sum, Finset.sum_eq_single p₀]
        · exact neg_lt_zero.mpr hpos
        · intro q hq hne
          exact horth q (((hsub σ Q).mpr hσ) hq) hne
        · exact fun hn => False.elim (hn hp₀σ)
      let r := act cs ρ g
      have hr : r ∈ F9.roots cs := F9.Glue.geometricRepresentation_mem_roots cs ρ hg.1
      have hltr : pair M r v < 0 := by
        calc
          pair M r v = pair M r (act cs ρ (act cs ρ⁻¹ v)) := by
            rw [F9.Glue.geometricRepresentation_apply_inv_apply]
          _ = pair M g (act cs ρ⁻¹ v) :=
            F9.Glue.geometricForm_geometricRepresentation cs ρ g _
          _ < 0 := hlt
      have hneg : -g ∈ F9.positiveRoots cs := by
        simpa only [r, F9.Glue.geometricRepresentation_inv_apply_apply] using hρ r hr hltr
      exact (F9.Glue.root_nonneg_or_nonpos cs g hg.1).2
        ⟨hg.2, fun i => by have hi := hneg.2 i; simpa using hi⟩
    have heq : e (e.symm S) = S := e.apply_symm_apply _
    have hmem' : p₀ ∈ e (e.symm S) := heq.symm ▸ hpS
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hmem'
    have hqp := vertexAct_injective ρ⁻¹ he
    rwa [hqp] at hq

/-- The remaining inputs are the base length–LEX shelling and its free-wall rule. -/
def LengthLexInputs (m : ℕ) : Prop :=
  ∀ (positivePart : Bool) (labels : LinearOrder (Label B m))
    (sheets : LinearOrder W) (clusters : LinearOrder (Finset (Label B m))),
    IsLabelOrder (frame χ positivePart) labels →
    IsSheetOrder cs sheets →
    IsClusterOrder χ positivePart labels clusters →
    Shelling (parking χ positivePart m) (lengthLex χ positivePart sheets clusters)
      ((Fintype.card B : ℤ) - 1) ∧
    PositiveFreeWalls χ positivePart m (lengthLex χ positivePart sheets clusters)

theorem prescribed62_of_lengthLexInputs (h : LengthLexInputs χ m) :
    PrescribedStatement χ m := by
  intro positivePart labels sheets clusters hl hs hc σ _ hσ
  obtain ⟨hbase, hwall⟩ := h positivePart labels sheets clusters hl hs hc
  obtain ⟨ρ, ht, hr⟩ := prescribed_of_positive_walls χ positivePart hbase hwall (σ := σ)
  have hcostar := shelling_costar ht hσ hr
  exact ⟨⟨ρ, ht, hr⟩, hcostar.pureDimension, ⟨_, hcostar⟩⟩

end ChamberTranslate

section SeparatingRoots

variable {m : ℕ}

private def HasSeparatingRoot (χ : F9.Bicolouring cs) (f : Finset (Label B m))
    (a : Label B m) : Prop :=
  ∃ g ∈ F9.roots cs, pair M g (lambda χ a) ≠ 0 ∧
    ∀ b ∈ f, b ≠ a → pair M g (lambda χ b) = 0

private theorem negative_simple_separates (χ : F9.Bicolouring cs) {f : Finset (Label B m)}
    (hf : LabelFace χ f) {i : B} (hi : Sum.inl i ∈ f) :
    HasSeparatingRoot χ f (.inl i) := by
  refine ⟨α i, F9.Glue.simpleRoot_mem_roots cs i, ?_, ?_⟩
  · rw [lambda, lambda_pair]
    cases hc : χ.colour i <;> norm_num [colourSign, root, hc, F9.Glue.simpleRoot_apply_self]
  · intro b hb hne
    have hcomp := hf.2 _ hi _ hb (Ne.symm hne)
    have hz : root b i = 0 := by
      rcases b with j | ⟨r, k⟩
      · have hij : i ≠ j := hcomp
        have hcoord : (α j : V) i = 0 := F8.Inv.simpleRoot_apply_of_ne hij
        simp [root, hcoord]
      · exact hcomp
    rw [lambda, lambda_pair, hz, mul_zero, zero_div]

open Classical in
private theorem separating_root_pullback (χ : F9.Bicolouring cs) {f : Finset (Label B m)}
    (hf : LabelFace χ f) {a : Label B m} (ha : a ∈ f)
    (h : HasSeparatingRoot (exchange χ) (f.image (half χ)) (half χ a)) :
    HasSeparatingRoot χ f a := by
  classical
  obtain ⟨g, hg, hdiag, horth⟩ := h
  let x := xi χ f
  have hpair (c : Label B m) (hc : c ∈ f) :
      pair M g (lambda (exchange χ) (half χ c)) =
        epsilon χ c * pair M (act cs x g) (lambda χ c) := by
    rw [transport_lambda χ hf hc, map_smul, smul_eq_mul]
    exact congrArg (epsilon χ c * ·) (classProduct_adjoint χ true _ g (lambda χ c))
  refine ⟨act cs x g, F9.Glue.geometricRepresentation_mem_roots cs x hg, ?_, ?_⟩
  · intro hz
    exact hdiag (by rw [hpair a ha, hz, mul_zero])
  · intro b hb hne
    have hhn : half χ b ≠ half χ a :=
      fun he => hne ((half_label_bijOn χ m).injOn (hf.1 _ hb) (hf.1 _ ha) he)
    have hzero := horth _ (Finset.mem_image_of_mem _ hb) hhn
    rw [hpair b hb] at hzero
    have hsign : epsilon χ b ≠ 0 := by
      rcases epsilon_cases χ b with h | h <;> simp [h]
    exact (mul_eq_zero.mp hzero).resolve_left hsign

private theorem exchange_twice (χ : F9.Bicolouring cs) : exchange (exchange χ) = χ := by
  cases χ with
  | mk colour comm =>
      have h : (fun i => !(!colour i)) = colour := by funext i; simp
      unfold exchange
      congr 1

private theorem coxeter_orbit_not_all_positive (χ : F9.Bicolouring cs) (b : V)
    (hb : b ≠ 0) :
    ¬ ∀ j : ℕ, F9.IsNonneg (act cs ((χ.prod true * χ.prod false) ^ j) b) := by
  classical
  intro horbit
  let γ := χ.prod true * χ.prod false
  let u (j : ℕ) := act cs (γ ^ j) b
  let N := orderOf γ
  have hN : 0 < N := orderOf_pos γ
  have hu0 : u 0 = b := by simp [u]
  have hperiod : u N = u 0 := by
    change act cs (γ ^ orderOf γ) b = u 0
    rw [pow_orderOf_eq_one, F9.Glue.geometricRepresentation_one_apply, hu0]
  have hsum : (∑ j ∈ Finset.range N, u (j + 1)) = ∑ j ∈ Finset.range N, u j := by
    have he : (∑ j ∈ Finset.range N, u (j + 1)) + u 0 = (∑ j ∈ Finset.range N, u j) + u 0 := by
      calc
        _ = ∑ j ∈ Finset.range (N + 1), u j := by rw [Finset.sum_range_succ']
        _ = _ := by rw [Finset.sum_range_succ, hperiod]
    exact add_right_cancel he
  have hfix : act cs γ (∑ j ∈ Finset.range N, u j) = ∑ j ∈ Finset.range N, u j := by
    rw [map_sum, ← hsum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [u, pow_succ']
  have hzero : (∑ j ∈ Finset.range N, u j) = 0 := F9.L0.lemma0_fix' cs χ _ hfix
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact hb (Finsupp.ext fun i => h i)
  have hpos : 0 < b i := by
    apply lt_of_le_of_ne _ (Ne.symm hi)
    have h : 0 ≤ u 0 i := horbit 0 i
    rwa [hu0] at h
  have hn : ∀ j ∈ Finset.range N, 0 ≤ u j i := fun j _ => horbit j i
  have hu0pos : 0 < u 0 i := by rwa [hu0]
  have hsum_pos : 0 < ∑ j ∈ Finset.range N, u j i :=
    (Finset.sum_pos_iff_of_nonneg hn).mpr ⟨0, Finset.mem_range.mpr hN, hu0pos⟩
  have hz := congrArg (fun b' : V => b' i) hzero
  simp only [Finsupp.finsetSum_apply, Finsupp.zero_apply] at hz
  exact (ne_of_gt hsum_pos) hz

/-- The separating root of Lemma 2.3, for any face and any one of its labels. -/
theorem separating_root (χ : F9.Bicolouring cs) {f : Finset (Label B m)}
    (hf : LabelFace χ f) {a : Label B m} (ha : a ∈ f) :
    HasSeparatingRoot χ f a := by
  classical
  by_contra hbad
  let BadColour (j : ℕ) : Prop :=
    ∃ (ψ : F9.Bicolouring cs) (F : Finset (Label B m)) (b : V) (k : Fin (m + 1)),
      k.val = j ∧ LabelFace ψ F ∧ Sum.inr (b, k) ∈ F ∧ ¬ HasSeparatingRoot ψ F (.inr (b, k))
  have hex : ∃ j, BadColour j := by
    rcases a with i | ⟨b, k⟩
    · exact (hbad (negative_simple_separates χ hf ha)).elim
    · exact ⟨k.val, χ, f, b, k, rfl, hf, ha, hbad⟩
  obtain ⟨ψ, G, b, k, hk, hG, hbk, hbadG⟩ := Nat.find_spec hex
  have advance (τ : F9.Bicolouring cs) (F : Finset (Label B m)) (r : V)
      (hF : LabelFace τ F) (hr : Sum.inr (r, k) ∈ F)
      (hn : ¬ HasSeparatingRoot τ F (.inr (r, k))) :
      ∃ F', LabelFace (exchange τ) F' ∧ Sum.inr (act cs (τ.prod false) r, k) ∈ F' ∧
        ¬ HasSeparatingRoot (exchange τ) F' (.inr (act cs (τ.prod false) r, k)) := by
    let F' := F.image (half τ)
    have hF' : LabelFace (exchange τ) F' := (half_label_face_iff τ hF.1).mpr hF
    have hm : half τ (Sum.inr (r, k)) ∈ F' := Finset.mem_image_of_mem _ hr
    have hbad' : ¬ HasSeparatingRoot (exchange τ) F' (half τ (.inr (r, k))) :=
      fun h => hn (separating_root_pullback τ hF hr h)
    have hord : ¬ FirstSimple τ r := by
      rintro ⟨i, hi, rfl⟩
      by_cases hk0 : k.val = 0
      · rw [half_simple_first_zero τ hi k hk0] at hm hbad'
        exact hbad' (negative_simple_separates (exchange τ) hF' hm)
      · have hkpos := Nat.pos_of_ne_zero hk0
        rw [half_simple_first_succ τ hi k hkpos] at hm hbad'
        have hmin : Nat.find hex ≤ k.val - 1 :=
          Nat.find_min' hex (show BadColour (k.val - 1) from
            ⟨exchange τ, F', α i, ⟨k.val - 1, by omega⟩, rfl, hF', hm, hbad'⟩)
        omega
    rw [half_ordinary τ k hord] at hm hbad'
    exact ⟨F', hF', hm, hbad'⟩
  let γ := ψ.prod true * ψ.prod false
  have horbit (n : ℕ) :
      ∃ F, LabelFace ψ F ∧ Sum.inr (act cs (γ ^ n) b, k) ∈ F ∧
        ¬ HasSeparatingRoot ψ F (.inr (act cs (γ ^ n) b, k)) := by
    induction n with
    | zero =>
        simp only [pow_zero, F9.Glue.geometricRepresentation_one_apply]
        exact ⟨G, hG, hbk, hbadG⟩
    | succ n ih =>
        obtain ⟨F, hF, hm, hn⟩ := ih
        obtain ⟨F', hf', hm', hn'⟩ := advance ψ F _ hF hm hn
        obtain ⟨F'', hf'', hm'', hn''⟩ := advance (exchange ψ) F' _ hf' hm' hn'
        rw [exchange_twice ψ] at hf'' hn''
        have he :
            act cs ((exchange ψ).prod false) (act cs (ψ.prod false) (act cs (γ ^ n) b)) =
              act cs (γ ^ (n + 1)) b := by
          rw [exchange_prod]
          change act cs (ψ.prod true) (act cs (ψ.prod false) (act cs (γ ^ n) b)) = _
          rw [← F9.Glue.geometricRepresentation_mul_apply, ← F9.Glue.geometricRepresentation_mul_apply,
            pow_succ']
        rw [he] at hm'' hn''
        exact ⟨F'', hf'', hm'', hn''⟩
  have hb : b ∈ F9.positiveRoots cs := hG.1 _ hbk
  apply coxeter_orbit_not_all_positive ψ b (F9.Glue.root_ne_zero cs hb.1)
  intro n
  obtain ⟨F, hF, hm, _⟩ := horbit n
  exact (show act cs (γ ^ n) b ∈ F9.positiveRoots cs from hF.1 _ hm).2

theorem label_face_independent (χ : F9.Bicolouring cs) {f : Finset (Label B m)}
    (hf : LabelFace χ f) :
    LinearIndependent ℝ (fun a : ↥f => lambda χ a.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  obtain ⟨g, _, hdiag, horth⟩ := separating_root χ hf a.property
  have he := congrArg (pair M g) hc
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at he
  rw [Finset.sum_eq_single a] at he
  · exact (mul_eq_zero.mp he).resolve_right hdiag
  · intro b _ hne
    rw [horth _ b.property (fun h => hne (Subtype.ext h)), mul_zero]
  · simp

/-- After transporting to a sheet, a vertex still has a positive perpendicular
root separating it from the other vertices of the face. -/
theorem positive_point_wall (χ : F9.Bicolouring cs) (positivePart : Bool)
    {Q : Finset (Point B m)} (hQ : Q ∈ parking χ positivePart m) {p : Point B m} (hp : p ∈ Q) :
    ∃ r ∈ F9.positiveRoots cs, pair M r (frameVector χ positivePart p) ≠ 0 ∧
      ∀ q ∈ Q, q ≠ p → pair M r (frameVector χ positivePart q) = 0 := by
  classical
  obtain ⟨f, w, hf, _, rfl⟩ := hQ
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨g, hg, hga, hgf⟩ := separating_root χ hf ha
  let coeff (b : Label B m) := if positivePart then epsilon χ b else (1 : ℝ)
  have hcoeff (b : Label B m) : coeff b ≠ 0 := by
    cases positivePart
    · simp [coeff]
    · rcases epsilon_cases χ b with h | h <;> simp [coeff, h]
  have hpair (b : Label B m) :
      pair M (act cs w g) (frameVector χ positivePart (b, act cs w (lambda χ b))) =
        coeff b * pair M g (lambda χ b) := by
    have he := F9.Glue.geometricForm_geometricRepresentation cs w g (lambda χ b)
    cases positivePart <;> simp [frameVector, coeff, map_smul, smul_eq_mul, he]
  have hroot := F9.Glue.geometricRepresentation_mem_roots cs w hg
  have hdiag : pair M (act cs w g)
      (frameVector χ positivePart (a, act cs w (lambda χ a))) ≠ 0 := by
    rw [hpair]
    exact mul_ne_zero (hcoeff a) hga
  have horth : ∀ q ∈ pointFace χ f w, q ≠ (a, act cs w (lambda χ a)) →
      pair M (act cs w g) (frameVector χ positivePart q) = 0 := by
    intro q hq hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    have hba : b ≠ a := fun h => hne (by rw [h])
    rw [hpair, hgf b hb hba, mul_zero]
  rcases (F9.Glue.root_nonneg_or_nonpos cs _ hroot).1 with hpos | hneg
  · exact ⟨act cs w g, ⟨hroot, hpos⟩, hdiag, horth⟩
  · refine ⟨-(act cs w g), ⟨(F9.Glue.neg_mem_roots_iff cs _).mpr hroot, fun i => ?_⟩, ?_, ?_⟩
    · rw [Finsupp.neg_apply]
      exact neg_nonneg.mpr (hneg i)
    · intro hn
      exact hdiag (by simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero] using hn)
    · intro q hq hne
      simp [map_neg, LinearMap.neg_apply, horth q hq hne]

end SeparatingRoots

theorem printedStatements_of_lengthLexInputs
    (h : ∀ {B : Type u} {W : Type v} [Fintype B] [Group W] [Finite W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F9.Bicolouring cs) (m : ℕ),
      LengthLexInputs χ m) : PrintedStatements.{u, v} := by
  intro B W _ _ _ M cs χ m
  exact ⟨remark25 χ, prescribed62_of_lengthLexInputs χ (h cs χ m)⟩

section BipartiteSlices

private theorem sum_coord_zero {I : Type u} (S : Finset I) (c : I → ℝ) (g : I → B →₀ ℝ)
    (hc : ∀ j ∈ S, 0 ≤ c j) (hg : ∀ j ∈ S, F9.IsNonneg (g j))
    {r : B →₀ ℝ} (hr : r = ∑ j ∈ S, c j • g j) {i : B} (hi : r i = 0)
    {j : I} (hj : j ∈ S) : c j * g j i = 0 := by
  have he := congrArg (fun u : B →₀ ℝ => u i) hr
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hi] at he
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg (hc j hj) (hg j hj i))).mp he.symm j hj

private theorem class_neg (τ : F9.Bicolouring cs) {e : Bool} {S : Finset B} {i : B}
    (hi : i ∈ classPart τ e S) :
    act cs (classProduct τ e S) (α i) = -α i := by
  classical
  rw [class_apply, Finset.sum_eq_single_of_mem i hi]
  · rw [F9.Glue.geometricForm_simpleRoot_self]
    module
  · intro j hj hne
    rw [F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq τ hne
      ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm), mul_zero, zero_smul]

private theorem class_positive (τ : F9.Bicolouring cs) (e : Bool) (S : Finset B)
    {r : B →₀ ℝ} (hr : r ∈ F9.positiveRoots cs)
    (hno : ∀ i ∈ classPart τ e S, r ≠ α i) :
    act cs (classProduct τ e S) r ∈ F9.positiveRoots cs := by
  classical
  have hs := F9.Glue.geometricRepresentation_mem_roots cs (classProduct τ e S) hr.1
  refine ⟨hs, ?_⟩
  rcases (F9.Glue.root_nonneg_or_nonpos cs _ hs).1 with hp | hn
  · exact hp
  · exfalso
    let U := classPart τ e S
    have hout (i : B) (hi : i ∉ U) : r i = 0 := by
      have hh := hn i
      change (act cs (classProduct τ e S) r) i ≤ 0 at hh
      rw [class_apply_coord, ite_eq_right hi, sub_zero] at hh
      exact le_antisymm hh (hr.2 i)
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra! h
      exact F9.Glue.root_ne_zero cs hr.1 (Finsupp.ext fun j => h j)
    have hiU : i ∈ U := by_contra fun h => hi (hout i h)
    have hpair : pair M (α i) r = r i := by
      rw [F9.Glue.geometricForm_comm, pair_expand_left, Finset.sum_eq_single i]
      · simp [F9.Glue.geometricForm_simpleRoot_self]
      · intro j _ hj
        by_cases hjU : j ∈ U
        · rw [F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq τ hj
            ((Finset.mem_filter.mp hjU).2.trans (Finset.mem_filter.mp hiU).2.symm), mul_zero]
        · rw [hout j hjU, zero_mul]
      · simp
    have hneg : (act cs (cs.simple i) r) i < 0 := by
      rw [F9.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
        F9.Glue.simpleRoot_apply_self, hpair, smul_eq_mul]
      have hpi := lt_of_le_of_ne (hr.2 i) (Ne.symm hi)
      linarith
    have hn' : F9.IsNonpos (act cs (cs.simple i) r) :=
      ((F9.Glue.root_nonneg_or_nonpos cs _
        (F9.Glue.geometricRepresentation_mem_roots cs (cs.simple i) hr.1)).1).resolve_left
        (fun hp => (not_lt_of_ge (hp i)) hneg)
    apply hno i hiU
    apply F8.Inv.eq_simpleRoot_of_support cs hr.1 hr.2 i
    intro j hj
    have hnj := hn' j
    change (act cs (cs.simple i) r) j ≤ 0 at hnj
    have hcoord : (act cs (cs.simple i) r) j = r j := F8.Inv.simple_apply_apply_of_ne cs i r hj
    rw [hcoord] at hnj
    exact le_antisymm hnj (hr.2 j)

private theorem simple_form_cross {i j : B} (h : ¬ (F9.coxeterGraph M).Reachable i j) : pair M (α i) (α j) = 0 := by
  have hne : i ≠ j := fun he => h (he ▸ SimpleGraph.Reachable.refl i)
  have hm : M i j = 2 := by
    by_contra hn
    have ha : (F9.coxeterGraph M).Adj i j := by
      change (SimpleGraph.fromRel (fun a b => M a b ≠ 2)).Adj i j
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl hn⟩
    exact h ha.reachable
  simp [F9.Glue.geometricForm_simpleRoot_simpleRoot, hm, Real.cos_pi_div_two]

private theorem exchange_class (τ : F9.Bicolouring cs) (e : Bool) (S : Finset B) :
    classProduct (exchange τ) e S = classProduct τ (!e) S := by
  classical
  unfold classProduct
  congr 1
  ext i
  cases e <;> cases hc : τ.colour i <;> simp [classPart, exchange, hc]

private theorem drag (a b : W) (n : ℕ) : (a * b) ^ n * a = a * (b * a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (a * b) ^ n * a * (b * a) := by simp only [pow_succ, mul_assoc]
      _ = a * (b * a) ^ (n + 1) := by rw [ih, pow_succ, mul_assoc]

private theorem number_exchange (τ : F9.Bicolouring cs) (i : B) :
    componentCoxeterNumber (exchange τ) i = componentCoxeterNumber τ i := by
  unfold componentCoxeterNumber
  simp only [exchange_class, Bool.not_true, Bool.not_false]
  have swap_dvd (a b : W) : orderOf (b * a) ∣ orderOf (a * b) := by
    apply orderOf_dvd_of_pow_eq_one
    have he := drag a b (orderOf (a * b))
    rw [pow_orderOf_eq_one, one_mul] at he
    exact mul_left_cancel (by simpa only [mul_one] using he.symm)
  exact Nat.dvd_antisymm (swap_dvd _ _) (swap_dvd _ _)

private def alternating (τ : F9.Bicolouring cs) (i : B) (k : ℕ) :=
  F9.altProd (classProduct τ false (component (M := M) i))
    (classProduct τ true (component (M := M) i)) k

private theorem alternating_append (a b : W) (k l : ℕ) :
    F9.altProd a b (k + l) = F9.altProd a b k *
      (if k % 2 = 0 then F9.altProd a b l else F9.altProd b a l) := by
  induction k generalizing a b with
  | zero => simp [F9.altProd]
  | succ k ih =>
    have hs : k + 1 + l = (k + l) + 1 := by omega
    rw [hs, F9.Glue.altProd_succ, F9.Glue.altProd_succ, ih, mul_assoc]
    by_cases h : k % 2 = 0
    · have h' : (k + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h, h']

private theorem prefix_append (τ : F9.Bicolouring cs) (i : B) (k l : ℕ) :
    alternating τ i (k + l) = alternating τ i k *
      alternating (if k % 2 = 0 then τ else exchange τ) i l := by
  unfold alternating
  rw [alternating_append]
  split_ifs with h <;> simp only [exchange_class, Bool.not_true, Bool.not_false]

private theorem prefix_succ (τ : F9.Bicolouring cs) (i : B) (k : ℕ) :
    alternating τ i (k + 1) = alternating τ i k *
      classProduct τ ((k + 1) % 2 == 0) (component (M := M) i) := by
  rw [prefix_append]
  by_cases h : k % 2 = 0
  · have h' : (k + 1) % 2 = 1 := by omega
    simp [h, h', alternating, F9.altProd]
  · have h' : (k + 1) % 2 = 0 := by omega
    simp [h, h', alternating, F9.altProd, exchange_class]

/-- Comparing the two alternating words measures a power of the product. -/
private theorem alt_ratio (a b : W) (ha : a * a = 1) (hb : b * b = 1) (k : ℕ) :
    F9.altProd a b k * (F9.altProd b a k)⁻¹ = (a * b) ^ k := by
  induction k generalizing a b with
  | zero => simp [F9.altProd]
  | succ k ih =>
    rw [F9.Glue.altProd_succ, F9.Glue.altProd_succ, mul_inv_rev,
      inv_eq_of_mul_eq_one_left hb, ← mul_assoc, mul_assoc a, ih b a hb ha,
      ← drag, pow_succ, mul_assoc]

/-- The sum of the two involutions interchanges the alternating words. -/
private theorem alt_intertwine (a b : W) (ha : a * a = 1) (hb : b * b = 1)
    (k : ℕ) (x : V) :
    act cs (F9.altProd a b k) (act cs a x + act cs b x) =
      act cs a (act cs (F9.altProd b a k) x) + act cs b (act cs (F9.altProd b a k) x) := by
  induction k generalizing a b with
  | zero => simp [F9.altProd]
  | succ k ih =>
    rw [F9.Glue.altProd_succ, F9.Glue.altProd_succ,
      F9.Glue.geometricRepresentation_mul_apply, F9.Glue.geometricRepresentation_mul_apply,
      add_comm (act cs a x), ih b a hb ha, map_add,
      ← F9.Glue.geometricRepresentation_mul_apply cs a a, ha,
      ← F9.Glue.geometricRepresentation_mul_apply cs b b, hb,
      F9.Glue.geometricRepresentation_one_apply]

private theorem edge_pair_neg {j l : B} (h : (F9.coxeterGraph M).Adj j l) :
    pair M (α l) (α j) < 0 := by
  change (SimpleGraph.fromRel (fun a b => M a b ≠ 2)).Adj j l at h
  rw [SimpleGraph.fromRel_adj] at h
  have hne : M l j ≠ 2 := h.2.elim (fun hn he => hn ((M.isSymm.apply j l).symm.trans he)) id
  have h1 := M.off_diagonal l j (Ne.symm h.1)
  rw [F9.Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases hz : M l j = 0
  · simp [hz]
  have ht : (2 : ℝ) < (M l j : ℝ) := by exact_mod_cast (show 2 < M l j by omega)
  have hcos : 0 < Real.cos (Real.pi / (M l j : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by
      have hp : 0 < Real.pi / (M l j : ℝ) := div_pos Real.pi_pos (by linarith)
      linarith [Real.pi_pos], div_lt_div_of_pos_left Real.pi_pos (by norm_num) ht⟩
  exact neg_lt_zero.mpr hcos

private theorem other_class_sum (τ : F9.Bicolouring cs) (S : Finset B) {j : B}
    (hj : j ∈ S) (e : Bool) (hc : τ.colour j ≠ e) :
    act cs (classProduct τ false S) (α j) + act cs (classProduct τ true S) (α j) =
      ∑ l ∈ classPart τ e S, (-(2 * pair M (α l) (α j))) • α l := by
  have ho : j ∈ classPart τ (!e) S := Finset.mem_filter.mpr
    ⟨hj, by cases h : τ.colour j <;> cases e <;> simp_all⟩
  have he := class_neg τ ho
  rw [show (∑ l ∈ classPart τ e S, (-(2 * pair M (α l) (α j))) • α l) =
      -(∑ l ∈ classPart τ e S, (2 * pair M (α l) (α j)) • α l) by
    simp only [neg_smul, Finset.sum_neg_distrib]]
  cases e
  · change act cs (classProduct τ true S) (α j) = -α j at he
    rw [he, class_apply]
    abel
  · change act cs (classProduct τ false S) (α j) = -α j at he
    rw [he, class_apply]
    abel

private theorem other_class_nonneg (τ : F9.Bicolouring cs) (S : Finset B) {j : B}
    (e : Bool) (hc : τ.colour j ≠ e) (l : B) (hl : l ∈ classPart τ e S) :
    0 ≤ -(2 * pair M (α l) (α j)) := by
  have hne (p : B) (hp : p ∈ classPart τ e S) : j ≠ p :=
    fun hjp => hc (hjp.symm ▸ (Finset.mem_filter.mp hp).2)
  have hh := (class_positive τ e S (F8.Inv.simpleRoot_mem_positiveRoots cs j)
    (fun p hp he => hne p hp (simple_inj he))).2 l
  change 0 ≤ act cs (classProduct τ e S) (α j) l at hh
  have hz : (α j : V) l = 0 := F8.Inv.simpleRoot_apply_of_ne (hne l hl).symm
  rw [class_apply_coord, ite_eq_left hl, hz, zero_sub] at hh
  exact hh

/-- If the alternating words agree on one simple root, agreement passes to
a neighbour whenever their differences have a common sign on its colour class. -/
private theorem agree_neighbor (τ : F9.Bicolouring cs) (i : B) (n : ℕ) {j l : B}
    (hj : j ∈ component (M := M) i) (hl : l ∈ component (M := M) i)
    (hadj : (F9.coxeterGraph M).Adj j l)
    (heq : act cs (alternating τ i n) (α j) = act cs (alternating (exchange τ) i n) (α j))
    (hsign : ∀ p ∈ classPart τ (τ.colour l) (component (M := M) i),
      F9.IsNonneg (act cs (alternating τ i n) (α p) -
        act cs (alternating (exchange τ) i n) (α p))) :
    act cs (alternating τ i n) (α l) = act cs (alternating (exchange τ) i n) (α l) := by
  classical
  let S := component (M := M) i
  let a := classProduct τ false S
  let b := classProduct τ true S
  let U := act cs (alternating τ i n)
  let Z := act cs (alternating (exchange τ) i n)
  let c (p : B) := -(2 * pair M (α p) (α j))
  let T := classPart τ (τ.colour l) S
  have hlT : l ∈ T := Finset.mem_filter.mpr ⟨hl, rfl⟩
  have hneg := edge_pair_neg hadj
  have hc : τ.colour j ≠ τ.colour l := fun h =>
    hneg.ne (F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq τ hadj.ne.symm h.symm)
  have hab : alternating (exchange τ) i n = F9.altProd b a n := by
    simp only [alternating, exchange_class, Bool.not_true, Bool.not_false]
    rfl
  have ha : a * a = 1 := class_sq τ false S
  have hb : b * b = 1 := class_sq τ true S
  have hsum : U (act cs a (α j) + act cs b (α j)) =
      Z (act cs a (α j) + act cs b (α j)) := by
    change act cs (F9.altProd a b n) _ = act cs (alternating (exchange τ) i n) _
    change act cs (F9.altProd a b n) (α j) = _ at heq
    rw [hab] at heq ⊢
    rw [alt_intertwine a b ha hb, add_comm (act cs a (α j)), alt_intertwine b a hb ha,
      heq, add_comm]
  have hh : (0 : V) = ∑ p ∈ T, c p • (U (α p) - Z (α p)) := by
    have ht : act cs a (α j) + act cs b (α j) = ∑ p ∈ T, c p • α p :=
      other_class_sum τ S hj _ hc
    rw [ht] at hsum
    simp only [smul_sub, Finset.sum_sub_distrib]
    simp only [map_sum, map_smul] at hsum
    exact (sub_eq_zero.mpr hsum).symm
  apply sub_eq_zero.mp
  apply Finsupp.ext
  intro q
  have hq := sum_coord_zero T c (fun p => U (α p) - Z (α p))
    (other_class_nonneg τ S _ hc) hsign hh (i := q) (by rfl) hlT
  have hcl : 0 < c l := neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) hneg)
  exact (mul_eq_zero.mp hq).resolve_left hcl.ne'

private theorem fixed_outside (τ : F9.Bicolouring cs) (i : B) {j : B}
    (hj : j ∉ component (M := M) i) (n : ℕ) : act cs (alternating τ i n) (α j) = α j := by
  classical
  induction n with
  | zero => simp [alternating, F9.altProd]
  | succ n ih =>
    have hz (e : Bool) : act cs (classProduct τ e (component (M := M) i)) (α j) = α j := by
      rw [class_apply, Finset.sum_eq_zero, sub_zero]
      intro l hl
      have hr : (F9.coxeterGraph M).Reachable i l :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      have hnr : ¬ (F9.coxeterGraph M).Reachable l j :=
        fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans h⟩)
      rw [simple_form_cross hnr, mul_zero, zero_smul]
    rw [prefix_succ, F9.Glue.geometricRepresentation_mul_apply, hz, ih]

private theorem agree_period (τ : F9.Bicolouring cs) (i : B) (n : ℕ) (hn : 0 < n)
    (heq : ∀ j ∈ component (M := M) i,
      act cs (alternating τ i n) (α j) = act cs (alternating (exchange τ) i n) (α j)) :
    componentCoxeterNumber τ i ≤ n := by
  classical
  have hall (j : B) :
      act cs (alternating τ i n) (α j) = act cs (alternating (exchange τ) i n) (α j) := by
    by_cases hj : j ∈ component (M := M) i
    · exact heq j hj
    · rw [fixed_outside τ i hj, fixed_outside (exchange τ) i hj]
  have he : alternating τ i n = alternating (exchange τ) i n := by
    apply F9.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    rw [← simple_expansion x]
    simp only [map_sum, map_smul, hall]
  apply Nat.le_of_dvd hn
  apply orderOf_dvd_of_pow_eq_one
  unfold alternating at he
  simp only [exchange_class, Bool.not_true, Bool.not_false] at he
  rw [← alt_ratio _ _ (class_sq τ true _) (class_sq τ false _), he, mul_inv_cancel]

/-- Agreement at a single vertex extends to its whole connected component. -/
private theorem component_propagation (i : B) (P : B → Prop)
    (step : ∀ a ∈ component (M := M) i, ∀ b ∈ component (M := M) i,
      (F9.coxeterGraph M).Adj a b → P a → P b)
    {j : B} (hj : j ∈ component (M := M) i) (hp : P j) :
    ∀ l ∈ component (M := M) i, P l := by
  classical
  have along {a b : B} (w : (F9.coxeterGraph M).Walk a b) :
      a ∈ component (M := M) i → P a → P b := by
    induction w with
    | nil => exact fun _ h => h
    | @cons a b c h w ih =>
      intro ha hpa
      have hb : b ∈ component (M := M) i := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans h.reachable⟩
      exact ih hb (step a ha b hb h hpa)
  intro l hl
  obtain ⟨w⟩ := (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hl).2
  exact along w hj hp

/-- Up to the order of the component Coxeter element, each new simple
root in the alternating word has positive image under its prefix. -/
theorem bipartite_prefix_positive (k : ℕ) :
    ∀ (τ : F9.Bicolouring cs) (i : B), k < componentCoxeterNumber τ i →
      ∀ j ∈ component (M := M) i, τ.colour j = ((k + 1) % 2 == 0) →
        act cs (alternating τ i k) (α j) ∈ F9.positiveRoots cs := by
  classical
  induction k with
  | zero =>
    intro τ i _ j _ _
    simpa [alternating, F9.altProd] using
      (show (α j : V) ∈ F9.positiveRoots cs from F8.Inv.simpleRoot_mem_positiveRoots cs j)
  | succ k ih =>
    intro τ i hk j hj hcol
    let S := component (M := M) i
    let e := ((k + 1 + 1) % 2 == 0)
    have parity : (!e) = ((k + 1) % 2 == 0) := by
      by_cases h : (k + 1) % 2 = 0
      · simp [e, h, show (k + 1 + 1) % 2 = 1 by omega]
      · simp [e, h, show (k + 1 + 1) % 2 = 0 by omega]
    -- On the next class, the opposite word has negative image. The
    -- current word either agrees with it or has positive image.
    have dichotomy (σ : F9.Bicolouring cs) (hs : k + 1 < componentCoxeterNumber σ i)
        (p : B) (hp : p ∈ S) (hc : σ.colour p = e) :
        (act cs (alternating σ i (k + 1)) (α p) ∈ F9.positiveRoots cs ∨
          act cs (alternating σ i (k + 1)) (α p) =
            act cs (alternating (exchange σ) i (k + 1)) (α p)) ∧
        F9.IsNonneg (act cs (alternating σ i (k + 1)) (α p) -
          act cs (alternating (exchange σ) i (k + 1)) (α p)) := by
      have hc' : (exchange σ).colour p = ((k + 1) % 2 == 0) := by
        change (!σ.colour p) = _
        rw [hc, parity]
      let r := act cs (alternating (exchange σ) i k) (α p)
      have hr : r ∈ F9.positiveRoots cs :=
        ih (exchange σ) i (by rw [number_exchange]; omega) p hp hc'
      have hneg : act cs (alternating (exchange σ) i (k + 1)) (α p) = -r := by
        have hm : p ∈ classPart (exchange σ) ((k + 1) % 2 == 0) S :=
          Finset.mem_filter.mpr ⟨hp, hc'⟩
        rw [prefix_succ, F9.Glue.geometricRepresentation_mul_apply, class_neg _ hm, map_neg]
      have hw : alternating σ i (k + 1) =
          classProduct σ false S * alternating (exchange σ) i k := by
        simp only [alternating, F9.Glue.altProd_succ, exchange_class, Bool.not_true, Bool.not_false]
        rfl
      rw [hneg, hw, F9.Glue.geometricRepresentation_mul_apply]
      by_cases ht : ∃ l ∈ classPart σ false S, r = α l
      · obtain ⟨l, hl, he⟩ := ht
        have hf : act cs (classProduct σ false S) r = -r := by rw [he, class_neg _ hl]
        refine ⟨Or.inr hf, ?_⟩
        change F9.IsNonneg (act cs (classProduct σ false S) r - -r)
        rw [hf, sub_self]
        intro q
        simp
      · have hpos := class_positive σ false S hr (fun l hl he => ht ⟨l, hl, he⟩)
        refine ⟨Or.inl hpos, fun q => ?_⟩
        rw [Finsupp.sub_apply, Finsupp.neg_apply, sub_neg_eq_add]
        exact add_nonneg (hpos.2 q) (hr.2 q)
    by_contra hbad
    have heq := (dichotomy τ hk j hj hcol).1.resolve_left hbad
    let P (l : B) := act cs (alternating τ i (k + 1)) (α l) =
      act cs (alternating (exchange τ) i (k + 1)) (α l)
    apply (Nat.not_le_of_lt hk)
    apply agree_period τ i (k + 1) (Nat.succ_pos k)
    refine component_propagation (M := M) i P ?_ hj heq
    intro a ha b hb hab hpa
    by_cases hcb : τ.colour b = e
    · apply agree_neighbor τ i (k + 1) ha hb hab hpa
      intro p hp
      obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
      exact (dichotomy τ hk p hp (hc.trans hcb)).2
    · have hcb' : (exchange τ).colour b = e := by
        change (!τ.colour b) = e
        cases he : e <;> cases hc : τ.colour b <;> simp [hc, he] at hcb ⊢
      have hpa' : act cs (alternating (exchange τ) i (k + 1)) (α a) =
          act cs (alternating (exchange (exchange τ)) i (k + 1)) (α a) := by
        rw [exchange_twice]
        exact Eq.symm hpa
      have he := agree_neighbor (exchange τ) i (k + 1) ha hb hab hpa' (fun p hp => by
        obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
        exact (dichotomy (exchange τ) (by rw [number_exchange]; exact hk) p hp (hc.trans hcb')).2)
      rw [exchange_twice] at he
      exact he.symm

end BipartiteSlices

section OrderExistence

/-- A linear order breaking ties and preserving all strict comparisons of a key. -/
private theorem refine_key {X : Type*} {Y : Type*} [Preorder Y] (key : X → Y) :
    ∃ o : LinearOrder X, ∀ x y, key x < key y → o.lt x y := by
  classical
  let r (x y : X) := x = y ∨ key x < key y
  let _ : IsPartialOrder X r :=
    { refl := fun _ => Or.inl rfl
      trans := by
        rintro a b c (rfl | h) h'
        · exact h'
        rcases h' with rfl | h'
        · exact Or.inr h
        · exact Or.inr (lt_trans h h')
      antisymm := by
        rintro a b (h | h) (h' | h')
        · exact h
        · exact h
        · exact h'.symm
        · exact (lt_asymm h h').elim }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  let o : LinearOrder X :=
    { le := s
      le_refl := hs.refl
      le_trans := hs.trans
      le_antisymm := hs.antisymm
      le_total := hs.total
      toDecidableLE := Classical.decRel _ }
  refine ⟨o, fun x y h => @lt_of_le_of_ne _ o.toPartialOrder x y ?_ ?_⟩
  · exact hrs x y (Or.inr h)
  · exact fun he => h.ne (congrArg key he)

/-- Both frames have orders with the prescribed length and component priorities. -/
def HasLengthLexOrders (χ : F9.Bicolouring cs) (m : ℕ) : Prop :=
  ∀ positivePart : Bool, ∃ (labels : LinearOrder (Label B m))
    (sheets : LinearOrder W) (clusters : LinearOrder (Finset (Label B m))),
    IsLabelOrder (frame χ positivePart) labels ∧ IsSheetOrder cs sheets ∧
    IsClusterOrder χ positivePart labels clusters

private theorem orders_of_priority (χ : F9.Bicolouring cs) (m : ℕ)
    (priority : F9.Bicolouring cs → Label B m → ℕ)
    (hpriority : ∀ τ {a}, IsLabel cs a → ∀ {i}, inComponent (M := M) i a →
      priority τ a = position τ i a)
    (hsupport : ∀ a : Label B m, IsLabel cs a → ∃ i, inComponent (M := M) i a) :
    HasLengthLexOrders χ m := by
  classical
  intro positivePart
  obtain ⟨sheets, hsheets⟩ := refine_key cs.length
  obtain ⟨labels, hlabels⟩ := refine_key (priority (frame χ positivePart))
  let _ := labels
  let key (C : Finset (Label B m)) (i : B) := componentList labels i C M
  obtain ⟨clusters, hclusters⟩ := refine_key key
  refine ⟨labels, sheets, clusters, ?_, hsheets, ?_⟩
  · intro i a b ha hb hia hib hlt
    apply hlabels
    rw [hpriority _ ha hia, hpriority _ hb hib]
    exact hlt
  have members {C : Finset (Label B m)} (hC : IsCluster χ positivePart C) (a : Label B m) :
      a ∈ frameLabels χ positivePart C ↔ ∃ i, a ∈ key (frameLabels χ positivePart C) i := by
    constructor
    · intro ha
      have hvalid : IsLabel cs a := by
        unfold frameLabels at ha
        split at ha
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact (half_label_bijOn χ m).mapsTo (hC.1.1.1 _ hb)
        · exact hC.1.1.1 _ ha
      obtain ⟨i, hi⟩ := hsupport a hvalid
      exact ⟨i, (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨ha, hi⟩)⟩
    · rintro ⟨i, hi⟩
      exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).1
  intro C D hC hD x y hne hcmp
  apply hclusters
  refine lt_of_le_of_ne ?_ ?_
  · intro i
    rcases hcmp i with he | hl
    · exact le_of_eq he
    · exact le_of_lt hl
  · intro he
    apply hne
    ext a
    rw [members hC, members hD]
    exact exists_congr fun i => by rw [show key (frameLabels χ positivePart C) i =
      key (frameLabels χ positivePart D) i from congrFun he i]

end OrderExistence

set_option maxHeartbeats 2000000 in
/-- The length–LEX orders exist, and every such choice shells both frames
with positive free walls. -/
theorem lengthLex_setup :
    ∀ {B : Type u} {W : Type v} [Fintype B] [Group W] [Finite W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F9.Bicolouring cs) (m : ℕ),
      HasLengthLexOrders χ m ∧ LengthLexInputs χ m := by
  intro B W _ _ _ M cs χ m
  classical
  have notBoth {r : B →₀ ℝ} (hp : r ∈ F9.positiveRoots cs) : ¬ F9.IsNonpos r :=
    fun hn => (F9.Glue.root_nonneg_or_nonpos cs r hp.1).2 ⟨hp.2, hn⟩
  have negOfNonpos {r : B →₀ ℝ} (hr : r ∈ F9.roots cs) (hn : F9.IsNonpos r) :
      -r ∈ F9.positiveRoots cs := by
    refine ⟨(F9.Glue.neg_mem_roots_iff cs r).mpr hr, fun i => ?_⟩
    rw [Finsupp.neg_apply]
    exact neg_nonneg.mpr (hn i)
  have rootReflectionAction {r : B →₀ ℝ} {t : W} (ht : F9.IsRootReflection cs r t)
      (x : B →₀ ℝ) : act cs t x = x - (2 * pair M r x) • r := by
    obtain ⟨w, i, rfl, rfl⟩ := ht
    exact F9.Glue.geometricRepresentation_conj_apply cs w i x
  have rootReflectionNeg {r : B →₀ ℝ} {t : W} (ht : F9.IsRootReflection cs r t) :
      act cs t r = -r := by
    obtain ⟨w, i, rfl, rfl⟩ := ht
    rw [F9.Glue.geometricRepresentation_conj_apply,
      F9.Glue.geometricForm_root_self cs w i]
    module
  have negative_in_right_sequence (L : List B) (r : B →₀ ℝ) (hr : r ∈ F9.positiveRoots cs)
      (t : W) (ht : F9.IsRootReflection cs r t)
      (hn : F9.IsNonpos (act cs (cs.wordProd L) r)) : t ∈ cs.rightInvSeq L := by
    induction L with
    | nil =>
        rw [cs.wordProd_nil, F9.Glue.geometricRepresentation_one_apply] at hn
        exact (notBoth hr hn).elim
    | cons i L ih =>
        let z := cs.wordProd L
        let δ := act cs z r
        have hδ : δ ∈ F9.roots cs := F9.Glue.geometricRepresentation_mem_roots cs z hr.1
        change F9.IsNonpos (act cs (cs.wordProd (i :: L)) r) at hn
        rw [cs.wordProd_cons, F9.Glue.geometricRepresentation_mul_apply] at hn
        change F9.IsNonpos (act cs (cs.simple i) δ) at hn
        rw [CoxeterSystem.rightInvSeq, List.mem_cons]
        rcases (F9.Glue.root_nonneg_or_nonpos cs δ hδ).1 with hd | hd
        · have he : δ = α i := by
            by_contra hne
            have hT : F8.TitsFacts cs :=
              ⟨F8.nonneg_of_length_lt cs, F8.nonpos_of_length_gt cs, F8.root_nonneg_or_nonpos cs⟩
            have hp : act cs (cs.simple i) δ ∈ F9.positiveRoots cs :=
              (F8.Inv.simple_apply_mem_positiveRoots cs hT i ⟨hδ, hd⟩ hne).1
            exact notBoth hp hn
          obtain ⟨u, j, hu, rfl⟩ := ht
          left
          have he' : act cs u (α j) = act cs z⁻¹ (α i) := by
            rw [hu, ← he]
            exact (F9.Glue.geometricRepresentation_inv_apply_apply cs z r).symm
          simpa only [inv_inv] using F9.Glue.conj_eq_of_root_eq cs he'
        · exact Or.inr (ih hd)
  have negative_shortens {r : B →₀ ℝ} {t w : W}
      (hr : r ∈ F9.positiveRoots cs) (ht : F9.IsRootReflection cs r t)
      (hn : F9.IsNonpos (act cs w r)) : cs.IsRightInversion w t := by
    obtain ⟨L, hred, rfl⟩ := cs.exists_isReduced w
    exact cs.isRightInversion_of_mem_rightInvSeq hred (negative_in_right_sequence L r hr t ht hn)
  have right_inversion_sign {r : B →₀ ℝ} {t w : W}
      (hr : r ∈ F9.positiveRoots cs) (ht : F9.IsRootReflection cs r t) :
      cs.IsRightInversion w t ↔ F9.IsNonpos (act cs w r) := by
    refine ⟨fun hinv => ?_, negative_shortens hr ht⟩
    have hroot := F9.Glue.geometricRepresentation_mem_roots cs w hr.1
    rcases (F9.Glue.root_nonneg_or_nonpos cs _ hroot).1 with hp | hp
    · have hn : F9.IsNonpos (act cs (w * t) r) := by
        intro i
        rw [F9.Glue.geometricRepresentation_mul_apply, rootReflectionNeg ht, map_neg, Finsupp.neg_apply]
        exact neg_nonpos.mpr (hp i)
      have hlt := (negative_shortens hr ht hn).2
      change cs.length (w * t * t) < cs.length (w * t) at hlt
      rw [mul_assoc, hinv.1.mul_self, mul_one] at hlt
      exact False.elim ((not_lt_of_ge (le_of_lt hinv.2)) hlt)
    · exact hp
  have minimizeLength (P : W → Prop) (hne : ∃ w, P w) :
      ∃ w, P w ∧ ∀ u, P u → cs.length w ≤ cs.length u := by
    have hex : ∃ n : ℕ, ∃ w, P w ∧ cs.length w = n := by
      obtain ⟨w, hw⟩ := hne
      exact ⟨cs.length w, w, hw, rfl⟩
    obtain ⟨w, hw, he⟩ := Nat.find_spec hex
    refine ⟨w, hw, fun u hu => ?_⟩
    rw [he]
    exact Nat.find_min' hex ⟨u, hu, rfl⟩
  have genericPoint (F : Submodule ℝ (B →₀ ℝ)) :
      ∃ x ∈ F, ∀ r ∈ F9.roots cs, pair M r x = 0 → ∀ y ∈ F, pair M r y = 0 := by
    let _ : Fintype W := Fintype.ofFinite W
    let roots₀ := (Finset.univ : Finset (W × B)).image (fun p => act cs p.1 (α p.2))
    let S := roots₀.filter (fun r => ∃ x : F, pair M r (x : B →₀ ℝ) ≠ 0)
    have choosePoint (L : Finset (B →₀ ℝ))
        (hL : ∀ r ∈ L, ∃ x : F, pair M r (x : B →₀ ℝ) ≠ 0) :
        ∃ x : F, ∀ r ∈ L, pair M r (x : B →₀ ℝ) ≠ 0 := by
      induction L using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert r L hnot ih =>
          obtain ⟨x, hx⟩ := ih (fun r' hr' => hL r' (Finset.mem_insert_of_mem hr'))
          obtain ⟨y, hy⟩ := hL r (Finset.mem_insert_self _ _)
          let excluded := (insert r L).image (fun r' => -pair M r' (x : B →₀ ℝ) / pair M r' (y : B →₀ ℝ))
          obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset excluded
          refine ⟨x + s • y, fun r' hr' hzero => ?_⟩
          change pair M r' ((x : B →₀ ℝ) + s • (y : B →₀ ℝ)) = 0 at hzero
          rw [map_add, map_smul, smul_eq_mul] at hzero
          by_cases hdeg : pair M r' (y : B →₀ ℝ) = 0
          · have hh : r' ∈ L := (Finset.mem_insert.mp hr').resolve_left (fun eq => hy (eq ▸ hdeg))
            exact hx r' hh (by simpa only [hdeg, mul_zero, add_zero] using hzero)
          · apply hs
            exact Finset.mem_image.mpr ⟨r', hr', (div_eq_iff hdeg).mpr (by linarith)⟩
    obtain ⟨x, hx⟩ := choosePoint S (fun r hr => (Finset.mem_filter.mp hr).2)
    refine ⟨x, x.property, fun r hr hn y hy => ?_⟩
    by_contra hne
    obtain ⟨w, i, rfl⟩ := hr
    exact hx _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(w, i), Finset.mem_univ _, rfl⟩, ⟨⟨y, hy⟩, hne⟩⟩) hn
  let Perp (G : Finset (B →₀ ℝ)) (r : B →₀ ℝ) := ∀ y ∈ G, pair M r y = 0
  let Fixes (G : Finset (B →₀ ℝ)) (h : W) := ∀ y ∈ G, act cs h y = y
  let Orients (G : Finset (B →₀ ℝ)) (w : W) :=
    ∀ r ∈ F9.positiveRoots cs, Perp G r → act cs w r ∈ F9.positiveRoots cs
  have orth_span {G : Finset (B →₀ ℝ)} {r x : B →₀ ℝ} (hr : Perp G r)
      (hx : x ∈ Submodule.span ℝ (↑G : Set (B →₀ ℝ))) : pair M r x = 0 := by
    have hle : Submodule.span ℝ (↑G : Set (B →₀ ℝ)) ≤ LinearMap.ker (pair M r) :=
      Submodule.span_le.mpr (fun y hy => LinearMap.mem_ker.mpr (hr y hy))
    exact LinearMap.mem_ker.mp (hle hx)
  have fix_span {G : Finset (B →₀ ℝ)} {h : W} {x : B →₀ ℝ} (hh : Fixes G h)
      (hx : x ∈ Submodule.span ℝ (↑G : Set (B →₀ ℝ))) : act cs h x = x := by
    have hle : Submodule.span ℝ (↑G : Set (B →₀ ℝ)) ≤
        LinearMap.ker (act cs h - LinearMap.id) :=
      Submodule.span_le.mpr (fun y hy =>
        LinearMap.mem_ker.mpr (by simpa only [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] using hh y hy))
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] using hle hx
  have perp_neg {G : Finset (B →₀ ℝ)} {r : B →₀ ℝ} (hr : Perp G r) : Perp G (-r) := by
    intro y hy
    simp [map_neg, LinearMap.neg_apply, hr y hy]
  have perp_fixed_image {G : Finset (B →₀ ℝ)} {h : W} {r : B →₀ ℝ}
      (hh : Fixes G h) (hr : Perp G r) : Perp G (act cs h r) := by
    intro y hy
    calc
      _ = pair M (act cs h r) (act cs h y) := by rw [hh y hy]
      _ = pair M r y := F9.Glue.geometricForm_geometricRepresentation cs h r y
      _ = 0 := hr y hy
  have adapted_chamber (G : Finset (B →₀ ℝ)) :
      ∃ (e : W) (x : B →₀ ℝ), x ∈ Submodule.span ℝ (↑G : Set (B →₀ ℝ)) ∧
        act cs e x ∈ F9.closedChamber M ∧ Orients G e ∧
        ∀ r ∈ F9.roots cs, pair M r x = 0 → Perp G r := by
    obtain ⟨x, hx, hgen⟩ := genericPoint (Submodule.span ℝ (↑G : Set (B →₀ ℝ)))
    let Dominates (e : W) := act cs e x ∈ F9.closedChamber M
    obtain ⟨e, he, hmin⟩ := minimizeLength Dominates (F9.Glue.exists_mem_closedChamber cs x)
    have heo : Orients G e := by
      intro r hp hperp
      have hroot := F9.Glue.geometricRepresentation_mem_roots cs e hp.1
      refine ⟨hroot, ?_⟩
      rcases (F9.Glue.root_nonneg_or_nonpos cs _ hroot).1 with hpos | hneg
      · exact hpos
      · exfalso
        obtain ⟨t, ht, _⟩ := (F9.Glue.rootReflection_bijective cs).1 r hp
        have hfix : act cs t x = x := by
          rw [rootReflectionAction ht, orth_span hperp hx, mul_zero, zero_smul, sub_zero]
        have hd : Dominates (e * t) := by
          change act cs (e * t) x ∈ F9.closedChamber M
          rwa [F9.Glue.geometricRepresentation_mul_apply, hfix]
        exact (not_lt_of_ge (hmin (e * t) hd)) (negative_shortens hp ht hneg).2
    exact ⟨e, x, hx, he, heo, fun r hr hzero y hy => hgen r hr hzero y (Submodule.subset_span hy)⟩
  have oriented_fixer_trivial (G : Finset (B →₀ ℝ)) (h : W)
      (hh : Fixes G h) (hori : Orients G h) : h = 1 := by
    obtain ⟨e, x, hx, he, heo, hgen⟩ := adapted_chamber G
    by_contra hne
    let w := e * h * e⁻¹
    have hw : w ≠ 1 := by
      intro heq
      apply hne
      calc
        h = e⁻¹ * w * e := by dsimp [w]; group
        _ = 1 := by rw [heq, mul_one, inv_mul_cancel]
    have hfix : act cs w (act cs e x) = act cs e x := by
      dsimp [w]
      rw [F9.Glue.geometricRepresentation_mul_apply, F9.Glue.geometricRepresentation_mul_apply,
        F9.Glue.geometricRepresentation_inv_apply_apply, fix_span hh hx]
    have hpar := (F9.Glue.fix_iff_mem_parabolic cs he w).mp hfix
    rw [F9.Glue.parabolic_eq_F8, F8.Bridge.parabolic_eq_port] at hpar
    obtain ⟨i, hi, hid⟩ := F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hpar hw
    let r := act cs e⁻¹ (α i)
    have hr : r ∈ F9.roots cs := ⟨e⁻¹, i, rfl⟩
    have her : act cs e r = α i := F9.Glue.geometricRepresentation_apply_inv_apply cs e (α i)
    have hrx : pair M r x = 0 := by
      rw [← F9.Glue.geometricForm_geometricRepresentation cs e r x, her]
      exact hi
    have ho : Perp G r := hgen r hr hrx
    have hp : r ∈ F9.positiveRoots cs := by
      refine ⟨hr, ?_⟩
      rcases (F9.Glue.root_nonneg_or_nonpos cs r hr).1 with hp | hn
      · exact hp
      · exfalso
        have he' := (heo (-r) (negOfNonpos hr hn) (perp_neg ho)).2
        have hw' : act cs e (-r) = -α i := by rw [map_neg, her]
        rw [hw'] at he'
        exact F8.Inv.not_isNonneg_neg_simpleRoot i he'
    have hs := heo _ (hori r hp ho) (perp_fixed_image hh ho)
    have hn : F9.IsNonpos (act cs e (act cs h r)) := by
      change F9.IsNonpos (act cs e (act cs h (act cs e⁻¹ (α i))))
      rw [← F9.Glue.geometricRepresentation_mul_apply, ← F9.Glue.geometricRepresentation_mul_apply]
      exact F9.Glue.nonpos_of_length_gt cs w i hid
    exact notBoth hs hn
  have min_sheet_orients (G : Finset (B →₀ ℝ)) (w : W)
      (hmin : ∀ t, Fixes G t → cs.length w ≤ cs.length (w * t)) : Orients G w := by
    intro r hr hp
    have hroot := F9.Glue.geometricRepresentation_mem_roots cs w hr.1
    refine ⟨hroot, ?_⟩
    rcases (F9.Glue.root_nonneg_or_nonpos cs _ hroot).1 with hpos | hn
    · exact hpos
    · exfalso
      obtain ⟨t, ht, _⟩ := (F9.Glue.rootReflection_bijective cs).1 r hr
      have hfix : Fixes G t := by
        intro y hy
        rw [rootReflectionAction ht, hp y hy, mul_zero, zero_smul, sub_zero]
      exact (not_lt_of_ge (hmin t hfix)) (negative_shortens hr ht hn).2
  have orients_unique (G : Finset (B →₀ ℝ)) (w t : W)
      (ht : Fixes G t) (hp : Orients G w) (hpt : Orients G (w * t)) : t = 1 := by
    apply oriented_fixer_trivial G t ht
    intro r hr hperp
    have hroot := F9.Glue.geometricRepresentation_mem_roots cs t hr.1
    refine ⟨hroot, ?_⟩
    rcases (F9.Glue.root_nonneg_or_nonpos cs _ hroot).1 with hpos | hn
    · exact hpos
    · exfalso
      have hneg := hp _ (negOfNonpos hroot hn) (perp_neg (perp_fixed_image ht hperp))
      rw [map_neg, ← F9.Glue.geometricRepresentation_mul_apply] at hneg
      exact (notBoth (hpt r hr hperp)) (fun i => by simpa only [Finsupp.neg_apply, neg_nonneg] using hneg.2 i)
  have through_negative {A : Type u} {U : Type v} [Fintype A] [Group U] [Finite U]
      {N : CoxeterMatrix A} {cs₀ : CoxeterSystem N U} {k : ℕ}
      (P₀ : F9.Bicolouring cs₀ → Finset (Label A k) → Prop)
      (at_negative : ∀ ψ F, LabelFace ψ F →
        (F = ∅ ∨ ∃ i : A, Sum.inl i ∈ F) → P₀ ψ F)
      (pullback : ∀ ψ F, LabelFace ψ F → P₀ (exchange ψ) (F.image (half ψ)) → P₀ ψ F)
      (ψ : F9.Bicolouring cs₀) (F : Finset (Label A k)) (hF : LabelFace ψ F) : P₀ ψ F := by
    by_contra hbad
    let Bad (j : ℕ) : Prop :=
      ∃ (τ : F9.Bicolouring cs₀) (G : Finset (Label A k)) (b : A →₀ ℝ) (l : Fin (k + 1)),
        l.val = j ∧ LabelFace τ G ∧ Sum.inr (b, l) ∈ G ∧ ¬ P₀ τ G
    have hex : ∃ j, Bad j := by
      have hn : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun heq => hbad (at_negative ψ F hF (Or.inl heq)))
      obtain ⟨a, ha⟩ := hn
      rcases a with i | ⟨b, l⟩
      · exact (hbad (at_negative ψ F hF (Or.inr ⟨i, ha⟩))).elim
      · exact ⟨l.val, ψ, F, b, l, rfl, hF, ha, hbad⟩
    obtain ⟨τ, G, b, l, hl, hG, hb, hbadG⟩ := Nat.find_spec hex
    have step (η : F9.Bicolouring cs₀) (H : Finset (Label A k)) (r : A →₀ ℝ)
        (hH : LabelFace η H) (hr : Sum.inr (r, l) ∈ H) (hn : ¬ P₀ η H) :
        ∃ H', LabelFace (exchange η) H' ∧ Sum.inr (act cs₀ (η.prod false) r, l) ∈ H' ∧
          ¬ P₀ (exchange η) H' := by
      let H' := H.image (half η)
      have hh : LabelFace (exchange η) H' := (half_label_face_iff η hH.1).mpr hH
      have hm : half η (Sum.inr (r, l)) ∈ H' := Finset.mem_image_of_mem _ hr
      have hbad' : ¬ P₀ (exchange η) H' := fun h => hn (pullback η H hH h)
      have hord : ¬ FirstSimple η r := by
        rintro ⟨i, hi, rfl⟩
        by_cases hz : l.val = 0
        · rw [half_simple_first_zero η hi l hz] at hm
          exact hbad' (at_negative _ _ hh (Or.inr ⟨i, hm⟩))
        · have hz' := Nat.pos_of_ne_zero hz
          rw [half_simple_first_succ η hi l hz'] at hm
          have hmin : Nat.find hex ≤ l.val - 1 :=
            Nat.find_min' hex (show Bad (l.val - 1) from
              ⟨exchange η, H', α i, ⟨l.val - 1, by omega⟩, rfl, hh, hm, hbad'⟩)
          omega
      rw [half_ordinary η l hord] at hm
      exact ⟨H', hh, hm, hbad'⟩
    let c := τ.prod true * τ.prod false
    have track (n : ℕ) :
        ∃ H, LabelFace τ H ∧ Sum.inr (act cs₀ (c ^ n) b, l) ∈ H ∧ ¬ P₀ τ H := by
      induction n with
      | zero =>
          simp only [pow_zero, F9.Glue.geometricRepresentation_one_apply]
          exact ⟨G, hG, hb, hbadG⟩
      | succ n ih =>
          obtain ⟨H, hH, hm, hn⟩ := ih
          obtain ⟨H', hh', hm', hn'⟩ := step τ H _ hH hm hn
          obtain ⟨H'', hh'', hm'', hn''⟩ := step (exchange τ) H' _ hh' hm' hn'
          rw [exchange_twice τ] at hh'' hn''
          have he : act cs₀ ((exchange τ).prod false) (act cs₀ (τ.prod false) (act cs₀ (c ^ n) b)) =
              act cs₀ (c ^ (n + 1)) b := by
            rw [exchange_prod]
            change act cs₀ (τ.prod true) (act cs₀ (τ.prod false) (act cs₀ (c ^ n) b)) = _
            rw [← F9.Glue.geometricRepresentation_mul_apply, ← F9.Glue.geometricRepresentation_mul_apply,
              pow_succ']
          rw [he] at hm''
          exact ⟨H'', hh'', hm'', hn''⟩
    have hbpos : b ∈ F9.positiveRoots cs₀ := hG.1 _ hb
    apply coxeter_orbit_not_all_positive τ b (F9.Glue.root_ne_zero cs₀ hbpos.1)
    intro n
    obtain ⟨H, hH, hm, _⟩ := track n
    exact (show act cs₀ (c ^ n) b ∈ F9.positiveRoots cs₀ from hH.1 _ hm).2
  let TwoAdds {A : Type u} {U : Type v} [Fintype A] [Group U] [Finite U]
      {N : CoxeterMatrix A} {cs₀ : CoxeterSystem N U} {m : ℕ}
      (ψ : F9.Bicolouring cs₀) (F : Finset (Label A m)) : Prop :=
    ∃ a b, a ∉ F ∧ b ∉ F ∧ a ≠ b ∧ LabelFace ψ (insert a F) ∧ LabelFace ψ (insert b F)
  have pullback_adds {A : Type u} {U : Type v} [Fintype A] [Group U] [Finite U]
      {N : CoxeterMatrix A} {cs₀ : CoxeterSystem N U} {k : ℕ}
      (ψ : F9.Bicolouring cs₀) (F : Finset (Label A k)) (hF : LabelFace ψ F)
      (h : TwoAdds (exchange ψ) (F.image (half ψ))) : TwoAdds ψ F := by
    obtain ⟨a', b', ha', hb', hne, hfa, hfb⟩ := h
    have hH := half_label_bijOn ψ k
    obtain ⟨a, ha, rfl⟩ := hH.surjOn (hfa.1 _ (Finset.mem_insert_self _ _))
    obtain ⟨b, hb, rfl⟩ := hH.surjOn (hfb.1 _ (Finset.mem_insert_self _ _))
    have addition (c : Label A k) (hc : IsLabel cs₀ c)
        (hf : LabelFace (exchange ψ) (insert (half ψ c) (F.image (half ψ)))) :
        LabelFace ψ (insert c F) := by
      have hv : ∀ a ∈ insert c F, IsLabel cs₀ a := by
        intro a ha
        rcases Finset.mem_insert.mp ha with h | h
        · exact h.symm ▸ hc
        · exact hF.1 a h
      exact (half_label_face_iff ψ hv).mp (by simpa [Finset.image_insert] using hf)
    exact ⟨a, b, fun h => ha' (Finset.mem_image_of_mem _ h),
      fun h => hb' (Finset.mem_image_of_mem _ h), fun h => hne (congrArg (half ψ) h),
      addition a ha hfa, addition b hb hfb⟩
  have additions_below_rank (n : ℕ) :
      ∀ {A : Type u} {U : Type v} [Fintype A] [Group U] [Finite U],
        Fintype.card A = n → ∀ {N : CoxeterMatrix A} {cs₀ : CoxeterSystem N U}
          (ψ : F9.Bicolouring cs₀) {k : ℕ} (F : Finset (Label A k)),
          LabelFace ψ F → F.card < n → TwoAdds ψ F := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro A U _ _ _ hn N cs₀ ψ k F hF
      refine through_negative (fun τ G => G.card < n → TwoAdds τ G) ?_ ?_ ψ F hF
      · intro τ G hG hcase hs
        rcases hcase with rfl | ⟨i, hiG⟩
        · have hA : Nonempty A := Fintype.card_pos_iff.mp (hn.symm ▸ (by simpa using hs : 0 < n))
          let i := Classical.choice hA
          exact ⟨Sum.inl i, Sum.inr (α i, 0), by simp, by simp, by simp,
            by simp [LabelFace, IsLabel],
            by simpa [LabelFace, simpleLabel] using
              (simple_label_valid (cs := cs₀) i (some (0 : Fin (k + 1))))⟩
        · let S := (Finset.univ : Finset A).erase i
          let D := ↥S
          let N' : CoxeterMatrix D :=
            ⟨fun j l => N j.val l.val, N.isSymm.submatrix _,
              fun j => N.diagonal j.val, fun j l h => N.off_diagonal _ _ (fun e => h (Subtype.ext e))⟩
          let base := N'.toCoxeterSystem
          let φ₀ : N'.Group →* U := base.lift
            ⟨fun j : D => cs₀.simple j.val, fun j l => cs₀.simple_mul_simple_pow j.val l.val⟩
          have φ₀_simple (j : D) : φ₀ (base.simple j) = cs₀.simple j.val :=
            base.lift_apply_simple _ j
          let E₀ : (D →₀ ℝ) →ₗ[ℝ] (A →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (Subtype.val : D → A)
          have embed_at (x : D →₀ ℝ) (j : D) : E₀ x j.val = x j :=
            Finsupp.mapDomain_apply_of_injective Subtype.val_injective x j
          have embed_outside (x : D →₀ ℝ) (j : A) (hj : j ∉ S) : E₀ x j = 0 := by
            apply Finsupp.notMem_support_iff.mp
            intro hm
            have him : j ∈ x.support.image (Subtype.val : D → A) :=
              Finsupp.mapDomain_support hm
            obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp him
            exact hj l.property
          have embed_inj : Function.Injective E₀ := by
            intro a b he
            ext j
            rw [← embed_at a j, ← embed_at b j, he]
          have embed_simple (j : D) : E₀ (α j) = α j.val := by
            simp [E₀, F9.simpleRoot]
          have form_simple (j : D) (x : D →₀ ℝ) :
              pair N (α j.val) (E₀ x) = pair N' (α j) x := by
            induction x using Finsupp.induction_linear with
            | zero => simp
            | add a b ha hb => simp only [map_add, ha, hb]
            | single l t =>
                rw [← Finsupp.smul_single_one l t]
                change pair N (α j.val) (E₀ (t • α l)) = pair N' (α j) (t • α l)
                rw [map_smul, embed_simple, map_smul, map_smul,
                  F9.Glue.geometricForm_simpleRoot_simpleRoot, F9.Glue.geometricForm_simpleRoot_simpleRoot]
          have lift_action (w : N'.Group) (x : D →₀ ℝ) :
              act cs₀ (φ₀ w) (E₀ x) = E₀ (act base w x) := by
            apply base.simple_induction_left w
            · simp
            · intro w j h
              rw [map_mul, φ₀_simple, F9.Glue.geometricRepresentation_mul_apply, h,
                F9.Glue.geometricRepresentation_mul_apply,
                F9.Glue.geometricRepresentation_simple_apply, form_simple,
                F9.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, embed_simple]
          have lift_inj : Function.Injective φ₀ := by
            apply (injective_iff_map_eq_one φ₀).2
            intro w hw
            apply F9.Glue.geometricRepresentation_injective base
            apply LinearMap.ext
            intro x
            apply embed_inj
            have h := lift_action w x
            rw [hw, F9.Glue.geometricRepresentation_one_apply] at h
            simpa using h.symm
          let intoRange : N'.Group → φ₀.range := fun w => ⟨φ₀ w, ⟨w, rfl⟩⟩
          have ontoRange : Function.Bijective intoRange := by
            constructor
            · intro a b h
              exact lift_inj (congrArg Subtype.val h)
            · rintro ⟨w, a, rfl⟩
              exact ⟨a, rfl⟩
          let equiv : N'.Group ≃* φ₀.range :=
            { Equiv.ofBijective intoRange ontoRange with
              map_mul' := fun a b => Subtype.ext (map_mul φ₀ a b) }
          let restr := base.map equiv
          have restr_simple (j : D) : (restr.simple j : U) = cs₀.simple j.val := by
            change ((equiv (base.simple j) : φ₀.range) : U) = cs₀.simple j.val
            exact φ₀_simple j
          let τ' : F9.Bicolouring restr :=
            ⟨fun j => τ.colour j.val, fun a b h =>
              show restr.simple a * restr.simple b = restr.simple b * restr.simple a from
              Subtype.ext (by change ((restr.simple a : U) * (restr.simple b : U)) =
                (restr.simple b : U) * (restr.simple a : U)
                              rw [restr_simple, restr_simple]
                              exact (τ.comm a.val b.val h).eq)⟩
          have restrict_action (w : φ₀.range) (x : D →₀ ℝ) :
              act cs₀ (w : U) (E₀ x) = E₀ (act restr w x) := by
            apply restr.simple_induction_left w
            · simp
            · intro w j h
              change act cs₀ ((restr.simple j : U) * (w : U)) (E₀ x) =
                E₀ (act restr (restr.simple j * w) x)
              rw [restr_simple, F9.Glue.geometricRepresentation_mul_apply, h,
                F9.Glue.geometricRepresentation_mul_apply,
                F9.Glue.geometricRepresentation_simple_apply, form_simple,
                F9.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, embed_simple]
          have write_embed {b : A →₀ ℝ} (hb : ∀ j ∉ S, b j = 0) :
              E₀ (b.subtypeDomain (· ∈ S)) = b := by
            ext j
            by_cases hj : j ∈ S
            · exact embed_at _ ⟨j, hj⟩
            · rw [embed_outside _ j hj, hb j hj]
          have positive_up {a : D →₀ ℝ} (ha : a ∈ F9.positiveRoots restr) :
              E₀ a ∈ F9.positiveRoots cs₀ := by
            refine ⟨?_, fun j => ?_⟩
            · obtain ⟨w, j, rfl⟩ := ha.1
              refine ⟨w.val, j.val, ?_⟩
              rw [← embed_simple, restrict_action]
            · by_cases hj : j ∈ S
              · exact (embed_at a ⟨j, hj⟩).symm ▸ ha.2 ⟨j, hj⟩
              · rw [embed_outside a j hj]
          have positive_down {b : A →₀ ℝ} (hb : b ∈ F9.positiveRoots cs₀)
              (hsupp : ∀ j ∉ S, b j = 0) :
              ∃ a ∈ F9.positiveRoots restr, E₀ a = b := by
            let a := b.subtypeDomain (· ∈ S)
            have ha : E₀ a = b := write_embed hsupp
            let F₀ (v : A →₀ ℝ) : ℝ := ∑ j, v j
            let _ : Fintype φ₀.range := Fintype.ofFinite _
            let Pos := (Finset.univ : Finset φ₀.range).filter
              (fun (w : φ₀.range) => act cs₀ (w : U) b ∈ F9.positiveRoots cs₀)
            have h1 : (1 : φ₀.range) ∈ Pos := by simp [Pos, hb]
            obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image Pos
              (fun w => F₀ (act cs₀ (w : U) b)) ⟨1, h1⟩
            let c := act cs₀ (w : U) b
            have hc : c ∈ F9.positiveRoots cs₀ := (Finset.mem_filter.mp hw).2
            have hcEmb : c = E₀ (act restr w a) := by
              dsimp [c]
              rw [← ha, restrict_action]
            have hcOutside (j : A) (hj : j ∉ S) : c j = 0 := by
              rw [hcEmb]
              exact embed_outside _ j hj
            have hex : ∃ j : D, 0 < c j.val ∧ 0 < pair N (α j.val) c := by
              by_contra! hn
              have hh := F9.Glue.geometricForm_pos cs₀ c (F9.Glue.root_ne_zero cs₀ hc.1)
              rw [pair_expand_left] at hh
              apply (not_lt_of_ge (Finset.sum_nonpos (fun j _ => ?_))) hh
              by_cases hj : j ∈ S
              · by_cases hp : 0 < c j
                · exact mul_nonpos_of_nonneg_of_nonpos (hc.2 j) (hn ⟨j, hj⟩ hp)
                · have hz := le_antisymm (le_of_not_gt hp) (hc.2 j)
                  rw [hz, zero_mul]
              · rw [hcOutside _ hj, zero_mul]
            obtain ⟨j, hcoord, hpair⟩ := hex
            have he : c = α j.val := by
              by_contra hne
              have hT : F8.TitsFacts cs₀ :=
                ⟨F8.nonneg_of_length_lt cs₀, F8.nonpos_of_length_gt cs₀, F8.root_nonneg_or_nonpos cs₀⟩
              have hpos : act cs₀ (cs₀.simple j.val) c ∈ F9.positiveRoots cs₀ :=
                (F8.Inv.simple_apply_mem_positiveRoots cs₀ hT j.val hc hne).1
              let x := restr.simple j * w
              have hx : act cs₀ (x : U) b = act cs₀ (cs₀.simple j.val) c := by
                change act cs₀ ((restr.simple j : U) * (w : U)) b = _
                rw [restr_simple, F9.Glue.geometricRepresentation_mul_apply]
              have hxPos : x ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.symm ▸ hpos⟩
              have hle := hmin x hxPos
              change F₀ c ≤ F₀ (act cs₀ (x : U) b) at hle
              rw [hx, F9.Glue.geometricRepresentation_simple_apply] at hle
              have hcalc : F₀ (c - (2 * pair N (α j.val) c) • α j.val) =
                  F₀ c - (2 * pair N (α j.val) c) := by
                simp [F₀, Finsupp.sub_apply, Finset.sum_sub_distrib,
                  smul_eq_mul, F9.simpleRoot, Finsupp.single_apply]
              rw [hcalc] at hle
              linarith
            have hEq : E₀ (act restr w⁻¹ (α j)) = b := by
              rw [← restrict_action, embed_simple, ← he]
              exact F9.Glue.geometricRepresentation_inv_apply_apply cs₀ w.val b
            refine ⟨act restr w⁻¹ (α j), ⟨⟨w⁻¹, j, rfl⟩, fun l => ?_⟩, hEq⟩
            have hz := hb.2 l.val
            rwa [← hEq, embed_at] at hz
          have positive_equiv (a : D →₀ ℝ) :
              E₀ a ∈ F9.positiveRoots cs₀ ↔ a ∈ F9.positiveRoots restr := by
            refine ⟨fun h => ?_, positive_up⟩
            obtain ⟨b, hb, he⟩ := positive_down h (embed_outside a)
            exact (embed_inj he) ▸ hb
          have E_simple_restr (j : D) (b : D →₀ ℝ) :
              E τ (α j.val) (E₀ b) = E τ' (α j) b := by
            have hcol : τ'.colour j = τ.colour j.val := rfl
            cases hc : τ.colour j.val
            · have hc' : τ'.colour j = false := hcol.trans hc
              rw [E_first_left τ hc, E_first_left τ' hc']
              have ha := class_apply_coord τ false Finset.univ (E₀ b) j.val
              have hb := class_apply_coord τ' false Finset.univ b j
              rw [classProduct_univ, ite_eq_left (by simp [classPart, hc])] at ha
              rw [classProduct_univ, ite_eq_left (by simp [classPart, hc'])] at hb
              rw [ha, hb, form_simple, embed_at]
            · rw [E_second_left τ hc, E_second_left τ' (hcol.trans hc), embed_at]
          have E_restr (a b : D →₀ ℝ) : E τ (E₀ a) (E₀ b) = E τ' a b := by
            have hE (j : D) := E_simple_restr j b
            induction a using Finsupp.induction_linear with
            | zero => simp [E]
            | add a a' ha ha' =>
                rw [map_add]
                simp only [E, map_add, LinearMap.add_apply] at ha ha' ⊢
                rw [ha, ha']
            | single j t =>
                rw [← Finsupp.smul_single_one j t]
                change E τ (E₀ (t • α j)) (E₀ b) = E τ' (t • α j) b
                rw [map_smul, embed_simple]
                have h₁ : E τ (t • α j.val) (E₀ b) = t * E τ (α j.val) (E₀ b) := by
                  simp [E, map_smul, LinearMap.smul_apply, smul_eq_mul]
                have h₂ : E τ' (t • α j) b = t * E τ' (α j) b := by
                  simp [E, map_smul, LinearMap.smul_apply, smul_eq_mul]
                rw [h₁, h₂, hE]
          let up : Label D k → Label A k
            | .inl j => .inl j.val
            | .inr (a, t) => .inr (E₀ a, t)
          have up_inj : Function.Injective up := by
            rintro (j | ⟨a,t⟩) (l | ⟨b,s⟩) h
            · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
            · cases h
            · cases h
            · obtain ⟨hab, hts⟩ := Prod.mk.inj (Sum.inr.inj h)
              exact congrArg Sum.inr (Prod.ext (embed_inj hab) hts)
          have compatibility (a b : Label D k) : Compatible τ (up a) (up b) ↔ Compatible τ' a b := by
            rcases a with j | ⟨a,t⟩ <;> rcases b with l | ⟨b,s⟩
            · exact not_congr Subtype.ext_iff.symm
            · simp [up, Compatible, embed_at]
            · simp [up, Compatible, embed_at]
            · simp [up, Compatible, E_restr]
          have validity (a : Label D k) : IsLabel cs₀ (up a) ↔ IsLabel restr a := by
            rcases a with j | ⟨a,t⟩
            · rfl
            · exact positive_equiv a
          have avoid (a : Label D k) : up a ≠ .inl i := by
            rcases a with j | ⟨a,t⟩
            · have hj : j.val ≠ i := (Finset.mem_erase.mp j.property).1
              exact fun h => hj (Sum.inl.inj h)
            · simp [up]
          have coord_avoid (a : Label D k) : root (up a) i = 0 := by
            rcases a with j | ⟨a,t⟩
            · have hji : j.val ≠ i := (Finset.mem_erase.mp j.property).1
              have hz : (α j.val : A →₀ ℝ) i = 0 := F8.Inv.simpleRoot_apply_of_ne (Ne.symm hji)
              simp [up, root, hz]
            · exact embed_outside a i (by simp [S])
          let G' := (G.erase (Sum.inl i)).preimage up up_inj.injOn
          have member (a : Label D k) : a ∈ G' ↔ up a ∈ G := by
            simp [G', Finset.mem_preimage, avoid a]
          have cover : G'.image up = G.erase (Sum.inl i) := by
            ext b
            constructor
            · rintro hb
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
              exact Finset.mem_erase.mpr ⟨avoid a, (member a).mp ha⟩
            · intro hb
              obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
              have hcomp := hG.2 _ hiG _ hb (Ne.symm hne)
              rcases b with j | ⟨b,t⟩
              · have hj : j ∈ S := Finset.mem_erase.mpr ⟨fun he => hne (congrArg Sum.inl he), Finset.mem_univ _⟩
                exact Finset.mem_image.mpr ⟨.inl ⟨j, hj⟩, (member _).mpr hb, rfl⟩
              · have hc : b i = 0 := hcomp
                have hout (j : A) (hj : j ∉ S) : b j = 0 := by
                  have hji : j = i := by simpa [S] using hj
                  simpa [hji] using hc
                obtain ⟨a, _, he⟩ := positive_down (hG.1 _ hb) hout
                exact Finset.mem_image.mpr ⟨.inr (a,t), (member _).mpr (by simpa [up, he] using hb),
                  by simp [up, he]⟩
          have hG' : LabelFace τ' G' := by
            refine ⟨fun a ha => (validity a).mp (hG.1 _ ((member a).mp ha)), ?_⟩
            intro a ha b hb hne
            exact (compatibility a b).mp
              (hG.2 _ ((member a).mp ha) _ ((member b).mp hb) (fun h => hne (up_inj h)))
          have hcard' : G'.card + 1 = G.card := by
            have he := Finset.card_image_of_injective G' up_inj
            rw [cover, Finset.card_erase_of_mem hiG] at he
            have hne := Finset.card_pos.mpr ⟨_, hiG⟩
            omega
          have hd : Fintype.card D = n - 1 := by
            have hS : S.card = Fintype.card A - 1 := by simp [S]
            simpa [D, hn] using hS
          obtain ⟨a, b, ha, hb, hne, hfa, hfb⟩ :=
            ih (n - 1) (by omega) hd τ' G' hG' (by omega)
          have add_up (a : Label D k) (h : LabelFace τ' (insert a G')) :
              LabelFace τ (insert (up a) G) := by
            have hG_eq : G = insert (.inl i) (G'.image up) := by
              rw [cover, Finset.insert_erase hiG]
            rw [hG_eq, Finset.insert_comm, ← Finset.image_insert]
            refine ⟨?_, ?_⟩
            · intro b hb
              rcases Finset.mem_insert.mp hb with rfl | hb
              · trivial
              · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
                exact (validity c).mpr (h.1 _ hc)
            · intro b hb c hc hbc
              rcases Finset.mem_insert.mp hb with rfl | hb
              · rcases Finset.mem_insert.mp hc with rfl | hc
                · exact (hbc rfl).elim
                · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
                  cases d with
                  | inl j => exact fun he => avoid (Sum.inl j) (congrArg Sum.inl he.symm)
                  | inr d => exact coord_avoid (Sum.inr d)
              · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
                rcases Finset.mem_insert.mp hc with rfl | hc
                · cases d with
                  | inl j => exact fun he => avoid (Sum.inl j) (congrArg Sum.inl he)
                  | inr d => exact coord_avoid (Sum.inr d)
                · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
                  exact (compatibility d e).mpr (h.2 d hd e he (fun heq => hbc (congrArg up heq)))
          have normalize_insert {d d' : DecidableEq (Label D k)} (x : Label D k) :
              LabelFace τ' (@insert _ _ (@Finset.instInsert _ d) x G') →
                LabelFace τ' (@insert _ _ (@Finset.instInsert _ d') x G') := by
            rw [Subsingleton.elim d d']
            exact id
          exact ⟨up a, up b, fun h => ha ((member a).mpr h), fun h => hb ((member b).mpr h),
            fun h => hne (up_inj h), add_up a (normalize_insert a hfa),
            add_up b (normalize_insert b hfb)⟩
      · intro τ G hG hstep hs
        have hc : (G.image (half τ)).card = G.card :=
          Finset.card_image_iff.mpr (fun a ha b hb he =>
            (half_label_bijOn τ k).injOn (hG.1 _ ha) (hG.1 _ hb) he)
        exact pullback_adds τ G hG (hstep (hc.symm ▸ hs))
  have subface {ψ : F9.Bicolouring cs} {F G : Finset (Label B m)}
      (hF : LabelFace ψ F) (hGF : G ⊆ F) : LabelFace ψ G :=
    ⟨fun a ha => hF.1 a (hGF ha), fun a ha b hb h => hF.2 a (hGF ha) b (hGF hb) h⟩
  have cardBound {ψ : F9.Bicolouring cs} {F : Finset (Label B m)}
      (hF : LabelFace ψ F) : F.card ≤ Fintype.card B := by
    have h := (label_face_independent ψ hF).fintype_card_le_finrank
    simpa only [Fintype.card_coe, Module.finrank_finsupp_self] using h
  have extend_full (ψ : F9.Bicolouring cs) (d : ℕ) :
      ∀ F : Finset (Label B m), LabelFace ψ F → Fintype.card B - F.card = d →
        ∃ C, LabelFace ψ C ∧ F ⊆ C ∧ C.card = Fintype.card B := by
    induction d with
    | zero =>
      intro F hF h
      have hb := cardBound hF
      exact ⟨F, hF, fun _ ha => ha, by omega⟩
    | succ d ih =>
      intro F hF h
      have hl : F.card < Fintype.card B := by omega
      obtain ⟨a, b, ha, hb, hab, haF, hbF⟩ :=
        additions_below_rank (Fintype.card B) rfl ψ F hF hl
      obtain ⟨C, hC, hFC, hcard⟩ := ih (insert a F) haF (by
        rw [Finset.card_insert_of_notMem ha]
        omega)
      exact ⟨C, hC, (Finset.subset_insert _ _).trans hFC, hcard⟩
  have join_two {ψ : F9.Bicolouring cs} {F : Finset (Label B m)} {a b : Label B m}
      (ha : LabelFace ψ (insert a F)) (hb : LabelFace ψ (insert b F))
      (hab : Compatible ψ a b) : LabelFace ψ (insert a (insert b F)) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
    · rcases Finset.mem_insert.mp hx with he | hx
      · rw [he]
        exact ha.1 a (Finset.mem_insert_self _ _)
      · exact hb.1 x hx
    · rcases Finset.mem_insert.mp hx with he | hx
      · subst x
        rcases Finset.mem_insert.mp hy with he | hy
        · subst y
          exact (hne rfl).elim
        · rcases Finset.mem_insert.mp hy with he | hy
          · subst y
            exact hab
          · exact ha.2 a (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) hne
      · rcases Finset.mem_insert.mp hy with he | hy
        · subst y
          refine (compatible_comm ψ _ _).mp ?_
          rcases Finset.mem_insert.mp hx with he | hx
          · subst x
            exact hab
          · exact ha.2 a (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx) (Ne.symm hne)
        · exact hb.2 x hx y hy hne
  have extend_positive (F : Finset (Label B m)) (hF : LabelFace χ F) (hP : Positive F) :
      ∃ C, LabelFace χ C ∧ Positive C ∧ F ⊆ C ∧ C.card = Fintype.card B := by
    let score (C : Finset (Label B m)) := (C.filter (fun a => ¬ IsPositiveLabel a)).card
    let test (d : ℕ) := ∃ C, LabelFace χ C ∧ F ⊆ C ∧ C.card = Fintype.card B ∧ score C = d
    have hex : ∃ d, test d := by
      obtain ⟨C, hC, hsub, hc⟩ := extend_full χ _ F hF rfl
      exact ⟨score C, C, hC, hsub, hc, rfl⟩
    obtain ⟨C, hC, hsub, hCcard, hscore⟩ := Nat.find_spec hex
    refine ⟨C, hC, ?_, hsub, hCcard⟩
    intro a ha
    by_contra hneg
    let G := C.erase a
    have hG : LabelFace χ G := subface hC (Finset.erase_subset _ _)
    have hGa : a ∉ G := Finset.notMem_erase _ _
    have hCa : insert a G = C := Finset.insert_erase ha
    have hcardG : G.card + 1 = Fintype.card B := by
      have h := Finset.card_insert_of_notMem hGa
      rw [hCa, hCcard] at h
      omega
    obtain ⟨b, c, hb, hc, hbc, hGb, hGc⟩ :=
      additions_below_rank (Fintype.card B) rfl χ G hG (by omega)
    have halt : ∃ b, b ∉ G ∧ b ≠ a ∧ LabelFace χ (insert b G) := by
      by_cases h : b = a
      · exact ⟨c, hc, h ▸ Ne.symm hbc, hGc⟩
      · exact ⟨b, hb, h, hGb⟩
    obtain ⟨b, hb, hba, hGb⟩ := halt
    have hbpos : IsPositiveLabel b := by
      by_contra hbn
      have hab : Compatible χ a b := by
        cases a <;> cases b <;> first
        | exact (hneg trivial).elim
        | exact (hbn trivial).elim
        | exact fun h => hba (congrArg Sum.inl h.symm)
      have hbig := cardBound (join_two (hCa.symm ▸ hC) hGb hab)
      have hax : a ∉ insert b G := by
        simp [Ne.symm hba, hGa]
      rw [Finset.card_insert_of_notMem hax, Finset.card_insert_of_notMem hb] at hbig
      omega
    have hFC : F ⊆ insert b G := by
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun e => hneg (e ▸ hP x hx), hsub hx⟩)
    have hfilter : (insert b G).filter (fun x => ¬ IsPositiveLabel x) =
        (C.filter (fun x => ¬ IsPositiveLabel x)).erase a := by
      ext x
      by_cases h : x = b
      · subst x
        simp [G, hbpos]
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, G, h, false_or]
        tauto
    have hlt : score (insert b G) < score C := by
      change ((insert b G).filter (fun x => ¬ IsPositiveLabel x)).card < _
      rw [hfilter]
      exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨ha, hneg⟩)
    exact (Nat.not_lt_of_ge (Nat.find_min' hex
      ⟨insert b G, hGb, hFC, by rw [Finset.card_insert_of_notMem hb]; omega, rfl⟩))
      (hscore ▸ hlt)
  have label_extension (positivePart : Bool) (F : Finset (Label B m))
      (hF : F ∈ LabelFamily χ positivePart m) :
      ∃ C, C ∈ LabelFamily χ positivePart m ∧ F ⊆ C ∧ C.card = Fintype.card B := by
    cases positivePart
    · obtain ⟨C, hC, hsub, hc⟩ := extend_full χ _ F hF.1 rfl
      exact ⟨C, ⟨hC, fun h => Bool.noConfusion h⟩, hsub, hc⟩
    · obtain ⟨C, hC, hp, hsub, hc⟩ := extend_positive F hF.1 (hF.2 rfl)
      exact ⟨C, ⟨hC, fun _ => hp⟩, hsub, hc⟩
  have cluster_iff (positivePart : Bool) (C : Finset (Label B m)) :
      IsCluster χ positivePart C ↔ C ∈ LabelFamily χ positivePart m ∧ C.card = Fintype.card B := by
    constructor
    · intro hC
      obtain ⟨D, hD, hsub, hc⟩ := label_extension positivePart C hC.1
      exact ⟨hC.1, (hC.2 D hD hsub) ▸ hc⟩
    · rintro ⟨hC, hcard⟩
      exact ⟨hC, fun D hD hsub => (Finset.eq_of_subset_of_card_le hsub (hcard ▸ cardBound hD.1)).symm⟩
  have point_labels {ψ : F9.Bicolouring cs} (F : Finset (Label B m)) (w : W) :
      (pointFace ψ F w).image Prod.fst = F := by
    simp [pointFace, Finset.image_image, Function.comp_def]
  have point_card {ψ : F9.Bicolouring cs} (F : Finset (Label B m)) (w : W) :
      (pointFace ψ F w).card = F.card :=
    Finset.card_image_of_injective F (fun _ _ h => congrArg Prod.fst h)
  have point_inc {ψ : F9.Bicolouring cs} {F C : Finset (Label B m)} {w z : W} :
      pointFace ψ F w ⊆ pointFace ψ C z ↔
        F ⊆ C ∧ ∀ a ∈ F, act cs w (lambda ψ a) = act cs z (lambda ψ a) := by
    constructor
    · intro h
      have hpoint (a : Label B m) (ha : a ∈ F) :
          a ∈ C ∧ act cs w (lambda ψ a) = act cs z (lambda ψ a) := by
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ ha))
        have hab : b = a := congrArg Prod.fst hba
        subst b
        exact ⟨hb, (congrArg Prod.snd hba).symm⟩
      exact ⟨fun a ha => (hpoint a ha).1, fun a ha => (hpoint a ha).2⟩
    · rintro ⟨hsub, hact⟩ x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨a, hsub ha, Prod.ext rfl (hact a ha).symm⟩
  have point_subface {ψ : F9.Bicolouring cs} {C : Finset (Label B m)} {w : W}
      {T : Finset (Point B m)} (hT : T ⊆ pointFace ψ C w) :
      T = pointFace ψ (T.image Prod.fst) w := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hT hp)
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hT hq)
      exact hq
  have facet_point (positivePart : Bool) (C : Finset (Label B m)) (w : W) :
      IsCluster χ positivePart C → IsFacet (parking χ positivePart m) (pointFace χ C w) := by
    intro hC
    refine ⟨⟨C, w, hC.1.1, hC.1.2, rfl⟩, ?_⟩
    rintro Q ⟨D, z, hD, hP, rfl⟩ hsub
    have hh := point_inc.mp hsub
    have he := hC.2 D ⟨hD, hP⟩ hh.1
    subst D
    exact Finset.Subset.antisymm (point_inc.mpr ⟨fun _ h => h, fun a ha => (hh.2 a ha).symm⟩) hsub
  have facet_repr (positivePart : Bool) (Q : Finset (Point B m)) :
      IsFacet (parking χ positivePart m) Q →
        ∃ C w, IsCluster χ positivePart C ∧ Q = pointFace χ C w := by
    rintro ⟨⟨F, w, hF, hP, rfl⟩, hmax⟩
    obtain ⟨C, hC, hsub, hcard⟩ := label_extension positivePart F ⟨hF, hP⟩
    exact ⟨C, w, (cluster_iff _ _).mpr ⟨hC, hcard⟩,
      (hmax (pointFace χ C w) ⟨C, w, hC.1, hC.2, rfl⟩
        (point_inc.mpr ⟨hsub, fun _ _ => rfl⟩)).symm⟩
  have face_span {ψ : F9.Bicolouring cs} {C : Finset (Label B m)}
      (hC : LabelFace ψ C) (hcard : C.card = Fintype.card B) :
      Submodule.span ℝ (Set.range (fun a : C => lambda ψ a.val)) = ⊤ := by
      apply Submodule.eq_of_le_of_finrank_eq le_top
      rw [finrank_top, Module.finrank_finsupp_self]
      rw [finrank_span_eq_card (label_face_independent ψ hC), Fintype.card_coe, hcard]
  have point_coordinates {ψ : F9.Bicolouring cs} {C D : Finset (Label B m)} {w z : W}
      (hC : LabelFace ψ C) (hcard : C.card = Fintype.card B)
      (he : pointFace ψ C w = pointFace ψ D z) : C = D ∧ w = z := by
    have hCD : C = D := by simpa only [point_labels] using congrArg (fun x => x.image Prod.fst) he
    subst D
    refine ⟨rfl, F9.Glue.geometricRepresentation_injective cs ?_⟩
    apply LinearMap.ext
    intro x
    have hx : x ∈ Submodule.span ℝ (Set.range (fun a : C => lambda ψ a.val)) := by
      rw [face_span hC hcard]
      trivial
    have hh : pointFace ψ C w ⊆ pointFace ψ C z := he ▸ Finset.Subset.refl (pointFace ψ C w)
    have hs := (point_inc.mp hh).2
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hs a.val a.property
    | zero => simp
    | add y t hy ht ihy iht => simp only [map_add, ihy, iht]
    | smul r y hy ihy => simp only [map_smul, ihy]
  let labelVectors (τ : F9.Bicolouring cs) (F : Finset (Label B m)) :=
    F.image (lambda τ)
  let pairingsNonneg (τ : F9.Bicolouring cs) (C F : Finset (Label B m)) :=
    ∀ r ∈ F9.positiveRoots cs, Perp (labelVectors τ F) r →
      ∀ a ∈ C, 0 ≤ pair M r (lambda τ a)
  have simple_positive (i : B) : (α i : B →₀ ℝ) ∈ F9.positiveRoots cs :=
    simple_label_valid (cs := cs) i (some (0 : Fin (m + 1)))
  have neg_compat_zero (τ : F9.Bicolouring cs) (i : B) (a : Label B m) (ha : a ≠ .inl i) :
      Compatible τ (.inl i) a ↔ pair M (α i) (lambda τ a) = 0 := by
    cases a with
    | inl j =>
      have hji : j ≠ i := fun h => ha (congrArg Sum.inl h)
      have hz : (α j : B →₀ ℝ) i = 0 := F8.Inv.simpleRoot_apply_of_ne hji.symm
      simp [Compatible, Ne.symm hji, lambda, root, lambda_pair, Finsupp.neg_apply, hz]
    | inr b =>
      rcases b with ⟨r, k⟩
      change r i = 0 ↔ pair M (α i) (lambdaRoot τ r) = 0
      rw [lambda_pair]
      cases hc : τ.colour i <;> simp [colourSign, hc]
  have simple_pair_second (τ : F9.Bicolouring cs) {i : B} (hi : τ.colour i = true)
      (r : B →₀ ℝ) : pair M r (lambda τ (.inl i : Label B m)) = r i / 2 := by
    change pair M r (lambdaRoot τ (-α i)) = r i / 2
    rw [lambda_neg_simple τ, colourSign, ite_eq_right (by simp [hi]), neg_one_smul, neg_neg, pair_weight]
  have simple_pair_first (τ : F9.Bicolouring cs) {i : B} (hi : τ.colour i = false)
      (r : B →₀ ℝ) (k : Fin (m + 1)) :
      pair M r (lambda τ (.inr (α i, k))) = r i / 2 := by
    change pair M r (lambdaRoot τ (α i)) = r i / 2
    rw [lambda_simple τ, colourSign, ite_eq_left hi, one_smul, pair_weight]
  have choose_positive_walls (τ : F9.Bicolouring cs) (C : Finset (Label B m))
      (hC : LabelFace τ C) : ∃ g : Label B m → B →₀ ℝ,
      ∀ a ∈ C, g a ∈ F9.positiveRoots cs ∧ pair M (g a) (lambda τ a) ≠ 0 ∧
        ∀ b ∈ C, b ≠ a → pair M (g a) (lambda τ b) = 0 := by
    have h (a : Label B m) : ∃ r : B →₀ ℝ, a ∈ C → r ∈ F9.positiveRoots cs ∧
        pair M r (lambda τ a) ≠ 0 ∧ ∀ b ∈ C, b ≠ a → pair M r (lambda τ b) = 0 := by
      by_cases ha : a ∈ C
      · obtain ⟨r, hr, hp, horth⟩ := separating_root τ hC ha
        rcases (F9.Glue.root_nonneg_or_nonpos cs r hr).1 with hn | hn
        · exact ⟨r, fun _ => ⟨⟨hr, hn⟩, hp, horth⟩⟩
        · exact ⟨-r, fun _ => ⟨negOfNonpos hr hn,
            by simpa only [map_neg, LinearMap.neg_apply, neg_ne_zero] using hp,
            fun b hb hne => by simp [map_neg, LinearMap.neg_apply, horth b hb hne]⟩⟩
      · exact ⟨0, fun h => (ha h).elim⟩
    choose g hg using h
    exact ⟨g, hg⟩
  have wall_expansion (τ : F9.Bicolouring cs) {C F : Finset (Label B m)}
      (hC : LabelFace τ C) (hc : C.card = Fintype.card B) {g : Label B m → B →₀ ℝ}
      (hg : ∀ a ∈ C \ F, pair M (g a) (lambda τ a) ≠ 0 ∧
        ∀ b ∈ C, b ≠ a → pair M (g a) (lambda τ b) = 0)
      (r : B →₀ ℝ) (hr : Perp (labelVectors τ F) r) :
      r = ∑ a ∈ C \ F, (pair M r (lambda τ a) / pair M (g a) (lambda τ a)) • g a := by
    let v (a : Label B m) := pair M r (lambda τ a) / pair M (g a) (lambda τ a)
    let s := ∑ a ∈ C \ F, v a • g a
    change r = s
    have hann : ∀ a ∈ C, pair M (r - s) (lambda τ a) = 0 := by
      intro a ha
      have hsum : pair M s (lambda τ a) = ∑ b ∈ C \ F, v b * pair M (g b) (lambda τ a) := by
        simp only [s, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hsum]
      by_cases hf : a ∈ F
      · rw [hr _ (Finset.mem_image_of_mem _ hf)]
        symm
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [(hg b hb).2 a ha (fun he => (Finset.mem_sdiff.mp hb).2 (he ▸ hf)), mul_zero]
      · have ha' := Finset.mem_sdiff.mpr ⟨ha, hf⟩
        rw [Finset.sum_eq_single_of_mem a ha' (fun b hb hne => by
          rw [(hg b hb).2 a ha (Ne.symm hne), mul_zero])]
        exact (div_mul_cancel₀ _ (hg a ha').1).symm
    have hle : Submodule.span ℝ (Set.range (fun a : C => lambda τ a.val)) ≤
        LinearMap.ker (pair M (r - s)) := by
      apply Submodule.span_le.mpr
      rintro x ⟨a, he⟩
      rw [← he]
      exact LinearMap.mem_ker.mpr (hann a.val a.property)
    have hz : pair M (r - s) (r - s) = 0 := LinearMap.mem_ker.mp
      (hle (show r - s ∈ Submodule.span ℝ (Set.range (fun a : C => lambda τ a.val)) by
        rw [face_span hC hc]; trivial))
    by_contra hn
    exact (ne_of_gt (F9.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hn))) hz
  have simple_term {I : Type u} (S : Finset I) (c : I → ℝ) (g : I → B →₀ ℝ)
      (hc : ∀ j ∈ S, 0 ≤ c j) (hg : ∀ j ∈ S, F9.IsNonneg (g j))
      {i : B} (hr : α i = ∑ j ∈ S, c j • g j) {j : I} (hj : j ∈ S) (hpos : 0 < c j) :
      g j = g j i • α i := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [F9.Glue.simpleRoot_apply_self]
    · have hz : (α i : B →₀ ℝ) k = 0 := F8.Inv.simpleRoot_apply_of_ne hki
      have hp := (mul_eq_zero.mp (sum_coord_zero S c g hc hg hr hz hj)).resolve_left hpos.ne'
      simp [hp, hz]
  have chamber_basis (G : Finset (B →₀ ℝ)) :
      ∃ (e : W) (S : Finset B), (∀ i ∈ S, act cs e⁻¹ (α i) ∈ F9.positiveRoots cs ∧
        Perp G (act cs e⁻¹ (α i))) ∧
        ∀ r ∈ F9.positiveRoots cs, Perp G r →
          act cs e r ∈ F9.positiveRoots cs ∧ r = ∑ i ∈ S, (act cs e r) i • act cs e⁻¹ (α i) := by
    obtain ⟨e, x₀, hx, he, hor, hgen⟩ := adapted_chamber G
    let S := (Finset.univ : Finset B).filter (fun i => pair M (α i) (act cs e x₀) = 0)
    let s (i : B) := act cs e⁻¹ (α i)
    refine ⟨e, S, ?_, ?_⟩
    · intro i hi
      have hr : s i ∈ F9.roots cs := ⟨e⁻¹, i, rfl⟩
      have hes : act cs e (s i) = α i :=
        F9.Glue.geometricRepresentation_apply_inv_apply cs e (α i)
      have hzero : pair M (s i) x₀ = 0 := by
        rw [← F9.Glue.geometricForm_geometricRepresentation cs e, hes]
        exact (Finset.mem_filter.mp hi).2
      have hperp := hgen _ hr hzero
      refine ⟨⟨hr, ?_⟩, hperp⟩
      rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with hp | hn
      · exact hp
      · exfalso
        have hh := (hor (-(s i)) (negOfNonpos hr hn) (perp_neg hperp)).2
        rw [map_neg, hes] at hh
        exact F8.Inv.not_isNonneg_neg_simpleRoot i hh
    · intro r hr hperp
      let b := act cs e r
      have hb : b ∈ F9.positiveRoots cs := hor r hr hperp
      have hz : pair M b (act cs e x₀) = 0 :=
        (F9.Glue.geometricForm_geometricRepresentation cs e r x₀).trans (orth_span hperp hx)
      have hsum : ∑ i, b i * pair M (α i) (act cs e x₀) = 0 := by
        rw [← pair_expand_left, hz]
      have nonneg (i : B) : 0 ≤ b i * pair M (α i) (act cs e x₀) :=
        mul_nonneg (hb.2 i) (he i)
      have hout (i : B) (hi : i ∉ S) : b i = 0 := by
        have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp hsum i (Finset.mem_univ i)
        exact (mul_eq_zero.mp hz').resolve_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      refine ⟨hb, ?_⟩
      have hrestrict : (∑ i ∈ S, b i • α i) = b := by
        calc
          _ = ∑ i, b i • α i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hout i hi, zero_smul])
          _ = b := simple_expansion b
      calc
        r = act cs e⁻¹ b := (F9.Glue.geometricRepresentation_inv_apply_apply cs e r).symm
        _ = act cs e⁻¹ (∑ i ∈ S, b i • α i) := congrArg (fun y => act cs e⁻¹ y) hrestrict.symm
        _ = ∑ i ∈ S, b i • s i := by simp only [s, map_sum, map_smul]
  let Front (τ : F9.Bicolouring cs) (a : Label B m) := ∃ i, a = .inl i ∧ τ.colour i = true
  have half_card (τ : F9.Bicolouring cs) {F : Finset (Label B m)} (hF : LabelFace τ F) :
      (F.image (half τ)).card = F.card :=
    Finset.card_image_iff.mpr (fun a ha b hb he =>
      (half_label_bijOn τ m).injOn (hF.1 _ ha) (hF.1 _ hb) he)
  have half_face (τ : F9.Bicolouring cs) {F : Finset (Label B m)} (hF : LabelFace τ F) :
      LabelFace (exchange τ) (F.image (half τ)) := (half_label_face_iff τ hF.1).mpr hF
  have half_sdiff (τ : F9.Bicolouring cs) {F C : Finset (Label B m)}
      (hC : LabelFace τ C) (hFC : F ⊆ C) :
      (C.image (half τ)) \ (F.image (half τ)) = (C \ F).image (half τ) := by
    ext a
    constructor
    · rintro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp h).1
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
        ⟨hb, fun hf => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ hf)⟩)
    · rintro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hc, hf⟩ := Finset.mem_sdiff.mp hb
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hc, fun he => ?_⟩
      obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp he
      exact hf ((half_label_bijOn τ m).injOn (hC.1 _ (hFC hd)) (hC.1 _ hc) heq ▸ hd)
  have half_pair (τ : F9.Bicolouring cs) {C : Finset (Label B m)} (hC : LabelFace τ C)
      (r : B →₀ ℝ) (a : Label B m) (ha : a ∈ C) :
      pair M (act cs (xi τ C) r) (lambda (exchange τ) (half τ a)) =
        epsilon τ a * pair M r (lambda τ a) := by
    rw [transport_lambda τ hC ha, map_smul, smul_eq_mul,
      F9.Glue.geometricForm_geometricRepresentation]
  have half_perp (τ : F9.Bicolouring cs) {F : Finset (Label B m)} (hF : LabelFace τ F)
      {r : B →₀ ℝ} (hr : Perp (labelVectors τ F) r) :
      Perp (labelVectors (exchange τ) (F.image (half τ))) (act cs (xi τ F) r) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [half_pair τ hF r a ha, hr _ (Finset.mem_image_of_mem _ ha), mul_zero]
  have xi_eq_of_no_front (τ : F9.Bicolouring cs) {C F : Finset (Label B m)}
      (hFC : F ⊆ C) (h : ∀ a ∈ C \ F, ¬ Front τ a) : xi τ C = xi τ F := by
    unfold xi classProduct
    congr 1
    ext i
    simp only [classPart, P, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases hi : τ.colour i = true
    · have he : (.inl i : Label B m) ∈ C ↔ (.inl i : Label B m) ∈ F := by
        refine ⟨fun hC => ?_, fun hF => hFC hF⟩
        by_contra hF
        exact h _ (Finset.mem_sdiff.mpr ⟨hC, hF⟩) ⟨i, rfl, hi⟩
      simp [he, hi]
    · simp [hi]
  have front_pair_nonneg (τ : F9.Bicolouring cs) {i : B} (hi : τ.colour i = true)
      {C : Finset (Label B m)} (hC : LabelFace τ C) (hic : (.inl i : Label B m) ∈ C)
      (a : Label B m) (ha : a ∈ C) : 0 ≤ pair M (α i) (lambda τ a) := by
    by_cases he : a = .inl i
    · rw [he, simple_pair_second τ hi, F9.Glue.simpleRoot_apply_self]
      norm_num
    · rw [(neg_compat_zero τ i a he).mp (hC.2 _ hic _ ha (Ne.symm he))]
  have extend_pairings_at_front (τ : F9.Bicolouring cs) {C F : Finset (Label B m)}
      (hC : LabelFace τ C) (hc : C.card = Fintype.card B) (hFC : F ⊆ C)
      {i : B} (hi : τ.colour i = true) (hic : (.inl i : Label B m) ∈ C \ F)
      (hpair : pairingsNonneg τ C (insert (.inl i) F)) : pairingsNonneg τ C F := by
    let a₀ : Label B m := .inl i
    obtain ⟨haC, haF⟩ := Finset.mem_sdiff.mp hic
    change a₀ ∈ C at haC
    change a₀ ∉ F at haF
    obtain ⟨e, S, hbasis, hr⟩ := chamber_basis (labelVectors τ F)
    let s (j : B) := act cs e⁻¹ (α j)
    have hs (j : B) (hj : j ∈ S) : s j ∈ F9.positiveRoots cs ∧ Perp (labelVectors τ F) (s j) :=
      hbasis j hj
    have ha0 : Perp (labelVectors τ F) (α i) := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have hn : b ≠ a₀ := fun he => haF (he ▸ hb)
      exact (neg_compat_zero τ i b hn).mp (hC.2 _ haC _ (hFC hb) hn.symm)
    obtain ⟨haPos, haExpand⟩ := hr (α i) (simple_positive i) ha0
    obtain ⟨j₀, hj₀, hjPos⟩ : ∃ j ∈ S, 0 < (act cs e (α i)) j := by
      by_contra! h
      have hzero : (α i : B →₀ ℝ) = 0 := by
        rw [haExpand]
        exact Finset.sum_eq_zero (fun j hj => by
          rw [le_antisymm (h j hj) (haPos.2 j), zero_smul])
      exact F9.Glue.simpleRoot_ne_zero i hzero
    have hs₀ : s j₀ = s j₀ i • α i :=
      simple_term S (fun j => (act cs e (α i)) j) s
        (fun j _ => haPos.2 j) (fun j hj => (hs j hj).1.2) haExpand hj₀ hjPos
    have hs₀pos : 0 < s j₀ i := by
      refine lt_of_le_of_ne ((hs j₀ hj₀).1.2 i) (fun h => ?_)
      exact F9.Glue.root_ne_zero cs (hs j₀ hj₀).1.1 (by rw [hs₀, ← h, zero_smul])
    have proj₀ (j : B) (hj : j ≠ j₀) : (act cs e (α i)) j = 0 := by
      have h := congrArg (fun v => (act cs e v) j) hs₀
      have he : act cs e (s j₀) = α j₀ :=
        F9.Glue.geometricRepresentation_apply_inv_apply cs e (α j₀)
      have hz : (α j₀ : B →₀ ℝ) j = 0 := F8.Inv.simpleRoot_apply_of_ne hj
      rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul, hz] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hs₀pos.ne'
    obtain ⟨g, hg⟩ := choose_positive_walls τ C hC
    let wall (b : Label B m) := if b = a₀ then α i else g b
    have hg' (b : Label B m) (hb : b ∈ C) : wall b ∈ F9.positiveRoots cs ∧
        pair M (wall b) (lambda τ b) ≠ 0 ∧ ∀ d ∈ C, d ≠ b → pair M (wall b) (lambda τ d) = 0 := by
      by_cases he : b = a₀
      · subst b
        simp only [wall, ite_true]
        refine ⟨simple_positive i, ?_, fun d hd hne => ?_⟩
        · rw [simple_pair_second τ hi, F9.Glue.simpleRoot_apply_self]
          norm_num
        · exact (neg_compat_zero τ i d hne).mp (hC.2 _ haC _ hd (Ne.symm hne))
      · simpa only [wall, ite_eq_right he] using hg b hb
    have hsSupport (j : B) (hj : j ∈ S) (hne : j ≠ j₀) : s j i = 0 := by
      by_contra hjne
      have hproj (b : Label B m) (hb : b ∈ C \ F) : (act cs e (wall b)) j = 0 := by
        by_cases he : b = a₀
        · simpa only [wall, ite_eq_left he] using proj₀ j hne
        · obtain ⟨hbC, hbF⟩ := Finset.mem_sdiff.mp hb
          have hw := hg' b hbC
          have hperp : Perp (labelVectors τ F) (wall b) := by
            intro v hv
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
            exact hw.2.2 d (hFC hd) (fun h => hbF (h ▸ hd))
          have hcoord := hw.2.2 a₀ haC (Ne.symm he)
          change pair M (wall b) (lambda τ (.inl i)) = 0 at hcoord
          rw [simple_pair_second τ hi] at hcoord
          have hcoord' : wall b i = 0 := by linarith
          have hh := hr _ hw.1 hperp
          exact (mul_eq_zero.mp (sum_coord_zero S (fun k => (act cs e (wall b)) k) s
            (fun k _ => hh.1.2 k) (fun k hk => (hs k hk).1.2) hh.2 hcoord' hj)).resolve_right hjne
      have h := wall_expansion τ hC hc (g := wall) (F := F)
        (fun b hb => (hg' b (Finset.mem_sdiff.mp hb).1).2) (s j) (hs j hj).2
      have hh := congrArg (fun v => (act cs e v) j) h
      have he : act cs e (s j) = α j :=
        F9.Glue.geometricRepresentation_apply_inv_apply cs e (α j)
      simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
        smul_eq_mul, he, F9.Glue.simpleRoot_apply_self] at hh
      have hzero : (∑ b ∈ C \ F, (pair M (s j) (lambda τ b) /
          pair M (wall b) (lambda τ b)) * (act cs e (wall b)) j) = 0 :=
        Finset.sum_eq_zero (fun b hb => by rw [hproj b hb, mul_zero])
      rw [hzero] at hh
      exact one_ne_zero hh
    intro r hrpos hrorth a ha
    obtain ⟨hb, he⟩ := hr r hrpos hrorth
    rw [he, map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonneg fun j hj => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine mul_nonneg (hb.2 j) ?_
    change 0 ≤ pair M (s j) (lambda τ a)
    by_cases hj0 : j = j₀
    · subst j
      rw [hs₀, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg hs₀pos.le (front_pair_nonneg τ hi hC haC a ha)
    · apply hpair _ (hs j hj).1 (fun v hv => ?_) a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      rcases Finset.mem_insert.mp hb with h | h
      · rw [h, simple_pair_second τ hi, hsSupport j hj hj0, zero_div]
      · exact (hs j hj).2 _ (Finset.mem_image_of_mem _ h)
  have add_compatible (τ : F9.Bicolouring cs) {F : Finset (Label B m)} {a : Label B m}
      (hF : LabelFace τ F) (ha : IsLabel cs a)
      (hcomp : ∀ b ∈ F, b ≠ a → Compatible τ a b) : LabelFace τ (insert a F) := by
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with h | h
      · exact h.symm ▸ ha
      · exact hF.1 _ h
    · intro b hb c hc hne
      rcases Finset.mem_insert.mp hb with h | h
      · subst b
        exact hcomp c ((Finset.mem_insert.mp hc).resolve_left hne.symm) hne.symm
      · rcases Finset.mem_insert.mp hc with h' | h'
        · subst c
          exact (compatible_comm τ a b).mp (hcomp b h hne)
        · exact hF.2 _ h _ h' hne
  have alternate_incompatible (τ : F9.Bicolouring cs) {C : Finset (Label B m)}
      (hC : LabelFace τ C) (hc : C.card = Fintype.card B) {a b : Label B m}
      (ha : a ∈ C) (hb : b ∉ C) (h : LabelFace τ (insert b (C.erase a))) :
      ¬ Compatible τ a b := by
    intro hh
    have haF : LabelFace τ (insert a (C.erase a)) := by rwa [Finset.insert_erase ha]
    have hz := cardBound (join_two haF h hh)
    have hb' : b ∉ C.erase a := fun h => hb (Finset.erase_subset _ _ h)
    have ha' : a ∉ insert b (C.erase a) := by
      intro hm
      rcases Finset.mem_insert.mp hm with he | he
      · exact hb (he ▸ ha)
      · exact (Finset.mem_erase.mp he).1 rfl
    rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb',
      Finset.card_erase_of_mem ha, hc] at hz
    have hp := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have missed_front_exchange (τ : F9.Bicolouring cs) {C F : Finset (Label B m)}
      (hC : LabelFace τ C) (hc : C.card = Fintype.card B) (hFC : F ⊆ C)
      (hfree : ∀ a ∈ C \ F, ¬ Front τ a)
      (hgood : pairingsNonneg (exchange τ) (C.image (half τ)) (F.image (half τ)))
      {i : B} (hi : τ.colour i = true) (hiF : (.inl i : Label B m) ∉ F)
      (hperp : Perp (labelVectors τ F) (α i)) :
      ∃ a ∈ C \ F, LabelFace τ (insert (.inl i) (C.erase a)) := by
    let C' := C.image (half τ)
    let F' := F.image (half τ)
    let τ' := exchange τ
    have hiC : (.inl i : Label B m) ∉ C := fun h =>
      hfree _ (Finset.mem_sdiff.mpr ⟨h, hiF⟩) ⟨i, rfl, hi⟩
    have hs : i ∈ classPart τ true (Finset.univ \ P F) := by simp [classPart, P, hi, hiF]
    have hflip : act cs (xi τ F) (α i) = -α i := class_neg τ hs
    have hξ := xi_eq_of_no_front τ hFC hfree
    have ht : Perp (labelVectors τ' F') (α i) := by
      have hp := half_perp τ (subface hC hFC) hperp
      rw [hflip] at hp
      simpa only [neg_neg] using perp_neg hp
    obtain ⟨g, hg⟩ := choose_positive_walls τ' C' (half_face τ hC)
    have hdiag (b : Label B m) (hb : b ∈ C' \ F') : 0 < pair M (g b) (lambda τ' b) := by
      obtain ⟨hbc, hbf⟩ := Finset.mem_sdiff.mp hb
      have hp : Perp (labelVectors τ' F') (g b) := by
        intro v hv
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
        exact (hg b hbc).2.2 _ (Finset.mem_image_of_mem _ (hFC ha))
          (fun he => hbf (he ▸ Finset.mem_image_of_mem _ ha))
      exact lt_of_le_of_ne (hgood _ (hg b hbc).1 hp b hbc) (Ne.symm (hg b hbc).2.1)
    let v (b : Label B m) := pair M (α i) (lambda τ' b) / pair M (g b) (lambda τ' b)
    have hv (b : Label B m) (hb : b ∈ C' \ F') : 0 ≤ v b :=
      div_nonneg (hgood _ (simple_positive i) ht b (Finset.mem_sdiff.mp hb).1) (hdiag b hb).le
    have hExpand : (α i : B →₀ ℝ) = ∑ b ∈ C' \ F', v b • g b :=
      wall_expansion τ' (half_face τ hC) ((half_card τ hC).trans hc)
        (fun b hb => (hg b (Finset.mem_sdiff.mp hb).1).2) _ ht
    obtain ⟨a', ha', hapos⟩ : ∃ b ∈ C' \ F', 0 < v b := by
      by_contra! h
      have hz : (α i : B →₀ ℝ) = 0 :=
        hExpand.trans (Finset.sum_eq_zero (fun b hb => by
          rw [le_antisymm (h b hb) (hv b hb), zero_smul]))
      exact F9.Glue.simpleRoot_ne_zero i hz
    have hsimple := simple_term (C' \ F') v g hv
      (fun b hb => (hg b (Finset.mem_sdiff.mp hb).1).1.2) hExpand ha' hapos
    have hcoef : g a' i ≠ 0 := by
      intro h
      exact F9.Glue.root_ne_zero cs (hg a' (Finset.mem_sdiff.mp ha').1).1.1
        (by rw [hsimple, h, zero_smul])
    change a' ∈ (C.image (half τ)) \ (F.image (half τ)) at ha'
    rw [half_sdiff τ hC hFC] at ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    refine ⟨a, ha, add_compatible τ (subface hC (Finset.erase_subset _ _)) trivial ?_⟩
    intro b hb hbi
    obtain ⟨hba, hbC⟩ := Finset.mem_erase.mp hb
    have haC := (Finset.mem_sdiff.mp ha).1
    have hh := (hg (half τ a) (Finset.mem_image_of_mem _ haC)).2.2 (half τ b)
      (Finset.mem_image_of_mem _ hbC)
      (fun h => hba ((half_label_bijOn τ m).injOn (hC.1 _ hbC) (hC.1 _ haC) h))
    rw [hsimple, map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
    have hh' := (mul_eq_zero.mp hh).resolve_left hcoef
    apply (neg_compat_zero τ i b hbi).mpr
    have h := half_pair τ hC (α i) b hbC
    rw [hξ, hflip, map_neg, LinearMap.neg_apply, hh', neg_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by
      rcases epsilon_cases τ b with ht | ht <;> simp [ht])
  have pull_pairings (τ : F9.Bicolouring cs) {C F : Finset (Label B m)}
      (hC : LabelFace τ C) (hFC : F ⊆ C)
      (hfree : ∀ a ∈ C \ F, ¬ Front τ a)
      (hforbid : ∀ i, τ.colour i = true → (.inl i : Label B m) ∉ F →
        ¬ Perp (labelVectors τ F) (α i))
      (hgood : pairingsNonneg (exchange τ) (C.image (half τ)) (F.image (half τ))) :
      pairingsNonneg τ C F := by
    intro r hr hz a ha
    by_cases haf : a ∈ F
    · rw [hz _ (Finset.mem_image_of_mem _ haf)]
    · have hp : act cs (xi τ F) r ∈ F9.positiveRoots cs := by
        apply class_positive τ true _ hr
        intro i hi he
        have hic := (Finset.mem_filter.mp hi).2
        have hiF : (.inl i : Label B m) ∉ F := by
          simpa [classPart, P, hic] using hi
        exact hforbid i hic hiF (he ▸ hz)
      have hs := hgood _ hp (half_perp τ (subface hC hFC) hz) _ (Finset.mem_image_of_mem _ ha)
      have hξ := xi_eq_of_no_front τ hFC hfree
      have h := half_pair τ hC r a ha
      rw [hξ] at h
      rw [h] at hs
      cases a with
      | inl j =>
        have hj : τ.colour j ≠ true :=
          fun he => hfree _ (Finset.mem_sdiff.mpr ⟨ha, haf⟩) ⟨j, rfl, he⟩
        simpa [epsilon, hj] using hs
      | inr a =>
        obtain ⟨b,k⟩ := a
        by_cases he : ∃ j, τ.colour j = false ∧ b = α j
        · obtain ⟨j, hj, rfl⟩ := he
          rw [simple_pair_first τ hj]
          exact div_nonneg (hr.2 j) (by norm_num)
        · simpa [epsilon, he] using hs
  have complete_front (τ : F9.Bicolouring cs) (F : Finset (Label B m)) (hF : LabelFace τ F) :
      ∃ E, LabelFace τ E ∧ E.card = Fintype.card B ∧ F ⊆ E ∧
        ∀ i, τ.colour i = true → Perp (labelVectors τ F) (α i) → (.inl i : Label B m) ∈ E := by
    let Z := ((Finset.univ : Finset B).filter
      (fun i => τ.colour i = true ∧ Perp (labelVectors τ F) (α i))).image (Sum.inl : B → Label B m)
    have hU : LabelFace τ (F ∪ Z) := by
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Finset.mem_union.mp ha with h | h
        · exact hF.1 _ h
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
          trivial
      · intro a ha b hb hn
        rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · exact hF.2 _ ha _ hb hn
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          apply (compatible_comm τ _ _).mpr
          exact (neg_compat_zero τ j a hn).mpr
            ((Finset.mem_filter.mp hj).2.2 _ (Finset.mem_image_of_mem _ ha))
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          exact (neg_compat_zero τ i b hn.symm).mpr
            ((Finset.mem_filter.mp hi).2.2 _ (Finset.mem_image_of_mem _ hb))
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          exact fun h => hn (congrArg Sum.inl h)
    obtain ⟨E, hE, hEU, hc⟩ := extend_full τ _ _ hU rfl
    exact ⟨E, hE, hc, fun a ha => hEU (Finset.mem_union_left _ ha), fun i hi hp =>
      hEU (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hi, hp⟩)))⟩
  have front_perp (τ : F9.Bicolouring cs) {D F : Finset (Label B m)} (hD : LabelFace τ D)
      (hFD : F ⊆ D) {i : B} (hiD : (.inl i : Label B m) ∈ D) (hiF : (.inl i : Label B m) ∉ F) :
      Perp (labelVectors τ F) (α i) := by
    intro u hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    have hne : b ≠ .inl i := fun h => hiF (h ▸ hb)
    exact (neg_compat_zero τ i b hne).mp (hD.2 _ hiD _ (hFD hb) hne.symm)
  let NoSmaller (p : F9.Bicolouring cs → Label B m → ℕ) (τ : F9.Bicolouring cs)
      (C F : Finset (Label B m)) :=
    ∀ a ∈ C \ F, ∀ b ∉ C, LabelFace τ (insert b (C.erase a)) → p τ a ≤ p τ b
  let Earlier (p : F9.Bicolouring cs → Label B m → ℕ) (τ : F9.Bicolouring cs)
      (C D : Finset (Label B m)) :=
    ∃ a ∈ C \ D, ∀ b ∈ D \ C, p τ a < p τ b
  let FirstBy (p : F9.Bicolouring cs → Label B m → ℕ) (τ : F9.Bicolouring cs)
      (C F : Finset (Label B m)) :=
    ∀ D, LabelFace τ D → D.card = Fintype.card B → F ⊆ D → D ≠ C → Earlier p τ C D
  have first_cluster_by_rank (p : F9.Bicolouring cs → Label B m → ℕ)
      (hzero : ∀ τ a, p τ a = 0 ↔ Front τ a)
      (hstep : ∀ τ a, IsLabel cs a → 0 < p τ a → p (exchange τ) (half τ a) + 1 = p τ a)
      (hwrap : ∀ τ a b, IsLabel cs a → IsLabel cs b → ¬ Compatible τ a b →
        0 < p τ a → Front τ b → p (exchange τ) (half τ a) ≤ p (exchange τ) (half τ b)) :
      ∀ τ C F, LabelFace τ C → C.card = Fintype.card B → F ⊆ C →
        NoSmaller p τ C F → FirstBy p τ C F ∧ pairingsNonneg τ C F := by
    have halferase (τ : F9.Bicolouring cs) (C : Finset (Label B m)) (hC : LabelFace τ C)
        (a : Label B m) (ha : a ∈ C) :
        (C.erase a).image (half τ) = (C.image (half τ)).erase (half τ a) := by
      have h := half_sdiff τ hC (show ({a} : Finset (Label B m)) ⊆ C from Finset.singleton_subset_iff.mpr ha)
      simpa only [Finset.sdiff_singleton_eq_erase, Finset.image_singleton] using h.symm
    have descend (τ : F9.Bicolouring cs) {C F : Finset (Label B m)}
        (hC : LabelFace τ C) (hc : C.card = Fintype.card B) (hFC : F ⊆ C)
        (hL : NoSmaller p τ C F) (hfree : ∀ a ∈ C \ F, ¬ Front τ a) :
        NoSmaller p (exchange τ) (C.image (half τ)) (F.image (half τ)) := by
      intro a' ha' b' hb' hface
      rw [half_sdiff τ hC hFC] at ha'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      have hvb := hface.1 b' (Finset.mem_insert_self _ _)
      obtain ⟨b, hb, rfl⟩ := (half_label_bijOn τ m).surjOn hvb
      have haC := (Finset.mem_sdiff.mp ha).1
      have hbC : b ∉ C := fun h => hb' (Finset.mem_image_of_mem _ h)
      have hva := hC.1 _ haC
      have hF' : LabelFace τ (insert b (C.erase a)) := by
        have hl : ∀ d ∈ insert b (C.erase a), IsLabel cs d := by
          intro d hd
          rcases Finset.mem_insert.mp hd with h | h
          · exact h.symm ▸ hb
          · exact hC.1 _ (Finset.erase_subset _ _ h)
        apply (half_label_face_iff τ hl).mp
        rw [Finset.image_insert, halferase τ C hC a haC]
        exact hface
      have hpos : 0 < p τ a := Nat.pos_of_ne_zero (fun hz => hfree a ha ((hzero _ _).mp hz))
      by_cases hf : Front τ b
      · exact hwrap τ a b hva hb (alternate_incompatible τ hC hc haC hbC hF') hpos hf
      · have hpos' : 0 < p τ b := Nat.pos_of_ne_zero (fun h => hf ((hzero _ _).mp h))
        have ha' := hstep τ a hva hpos
        have hb'' := hstep τ b hb hpos'
        have hle := hL a ha b hbC hF'
        omega
    have main (d : ℕ) : ∀ k (τ : F9.Bicolouring cs) (C F : Finset (Label B m)),
        LabelFace τ C → C.card = Fintype.card B → F ⊆ C → NoSmaller p τ C F →
        (C \ F).card = d →
        ((C \ F).Nonempty → ∃ a ∈ C \ F, p τ a ≤ k) →
        FirstBy p τ C F ∧ pairingsNonneg τ C F := by
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro k
        induction k using Nat.strongRecOn with
        | ind k ik =>
          intro τ C F hC hc hFC hL hd hk
          by_cases hnon : (C \ F).Nonempty
          · by_cases hf : ∃ a ∈ C \ F, Front τ a
            · obtain ⟨a, ha, i, rfl, hic⟩ := hf
              let a : Label B m := .inl i
              let G := insert a F
              have haC := (Finset.mem_sdiff.mp ha).1
              have haF := (Finset.mem_sdiff.mp ha).2
              have hGC : G ⊆ C := by
                intro b hb
                rcases Finset.mem_insert.mp hb with h | h
                · exact h.symm ▸ haC
                · exact hFC h
              have hdiff : C \ G = (C \ F).erase a := by
                ext b
                simp [G, and_comm, and_assoc]
              have hlt : (C \ G).card < d := by
                rw [hdiff, ← hd]
                exact Finset.card_erase_lt_of_mem ha
              let K' := ∑ q ∈ C \ G, p τ q
              have hbudget : (C \ G).Nonempty → ∃ b ∈ C \ G, p τ b ≤ K' := by
                rintro ⟨b, hb⟩
                exact ⟨b, hb, Finset.single_le_sum (fun q _ => Nat.zero_le (p τ q)) hb⟩
              obtain ⟨hfirst, hpair⟩ := ih (C \ G).card hlt K' τ C G hC hc hGC
                (fun b hb => hL b (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1,
                  fun hh => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem hh)⟩)) rfl hbudget
              refine ⟨?_, extend_pairings_at_front τ hC hc hFC hic ha hpair⟩
              obtain ⟨E, hE, hec, hFE, hefront⟩ := complete_front τ F (subface hC hFC)
              have front_in_E {D : Finset (Label B m)} (hD : LabelFace τ D) (hFD : F ⊆ D)
                  {b : Label B m} (hb : b ∈ D) (hbfront : Front τ b) : b ∈ E := by
                obtain ⟨j, rfl, hj⟩ := hbfront
                by_cases hf : (.inl j : Label B m) ∈ F
                · exact hFE hf
                · exact hefront j hj (front_perp τ hD hFD hb hf)
              have front_in_C {D : Finset (Label B m)} (hD : LabelFace τ D) (hFD : F ⊆ D)
                  {b : Label B m} (hb : b ∈ D) (hbfront : Front τ b) : b ∈ C := by
                by_contra hn
                have hbe := front_in_E hD hFD hb hbfront
                have hGE : G ⊆ E := by
                  intro q hq
                  rcases Finset.mem_insert.mp hq with h | h
                  · rw [h]
                    exact front_in_E hC hFC haC ⟨i, rfl, hic⟩
                  · exact hFE h
                have hne : E ≠ C := fun h => hn (h ▸ hbe)
                obtain ⟨q, hq, hcmp⟩ := hfirst E hE hec hGE hne
                have hlt := hcmp b (Finset.mem_sdiff.mpr ⟨hbe, hn⟩)
                rw [(hzero _ _).mpr hbfront] at hlt
                omega
              intro D hD hdc hFD hne
              by_cases haD : a ∈ D
              · exact hfirst D hD hdc (fun b hb => by
                  rcases Finset.mem_insert.mp hb with he | he
                  · exact he.symm ▸ haD
                  · exact hFD he) hne
              · refine ⟨a, Finset.mem_sdiff.mpr ⟨haC, haD⟩, fun b hb => ?_⟩
                have hnot : ¬ Front τ b := fun he =>
                  (Finset.mem_sdiff.mp hb).2 (front_in_C hD hFD (Finset.mem_sdiff.mp hb).1 he)
                rw [(hzero _ _).mpr ⟨i, rfl, hic⟩]
                exact Nat.pos_of_ne_zero (fun he => hnot ((hzero _ _).mp he))
            · have hfree (a : Label B m) (ha : a ∈ C \ F) : ¬ Front τ a :=
                fun h => hf ⟨a, ha, h⟩
              obtain ⟨a, ha, haBound⟩ := hk hnon
              have haPos : 0 < p τ a := Nat.pos_of_ne_zero (fun h => hfree a ha ((hzero _ _).mp h))
              let C' := C.image (half τ)
              let F' := F.image (half τ)
              let k' := p (exchange τ) (half τ a)
              have hstep' := hstep τ a (hC.1 _ (Finset.mem_sdiff.mp ha).1) haPos
              have hk' : k' < k := by dsimp [k']; omega
              have hcard' : (C' \ F').card = d := by
                change ((C.image (half τ)) \ (F.image (half τ))).card = d
                rw [half_sdiff τ hC hFC, half_card τ (subface hC Finset.sdiff_subset), hd]
              have hBudget' : (C' \ F').Nonempty →
                  ∃ b ∈ C' \ F', p (exchange τ) b ≤ k' := by
                intro _
                refine ⟨half τ a, ?_, le_rfl⟩
                change half τ a ∈ (C.image (half τ)) \ (F.image (half τ))
                rw [half_sdiff τ hC hFC]
                exact Finset.mem_image_of_mem _ ha
              obtain ⟨hfirst, hpair⟩ := ik k' hk' (exchange τ) C' F' (half_face τ hC)
                ((half_card τ hC).trans hc) (Finset.image_subset_image hFC)
                (descend τ hC hc hFC hL hfree) hcard' hBudget'
              have hblocked (i : B) (hi : τ.colour i = true) (hiF : (.inl i : Label B m) ∉ F) :
                  ¬ Perp (labelVectors τ F) (α i) := by
                intro hp
                obtain ⟨b, hb, hbface⟩ := missed_front_exchange τ hC hc hFC hfree hpair hi hiF hp
                have hn : (.inl i : Label B m) ∉ C :=
                  fun h => hfree _ (Finset.mem_sdiff.mpr ⟨h, hiF⟩) ⟨i, rfl, hi⟩
                have hle := hL b hb _ hn hbface
                rw [(hzero _ _).mpr ⟨i, rfl, hi⟩] at hle
                exact hfree _ hb ((hzero _ _).mp (Nat.eq_zero_of_le_zero hle))
              refine ⟨?_, pull_pairings τ hC hFC hfree hblocked hpair⟩
              intro D hD hd' hFD hne
              have hne' : D.image (half τ) ≠ C' :=
                fun h => hne ((label_face_half_bijOn τ (m := m)).injOn hD hC h)
              obtain ⟨b', hb', hcmp⟩ := hfirst (D.image (half τ)) (half_face τ hD)
                ((half_card τ hD).trans hd') (Finset.image_subset_image hFD) hne'
              obtain ⟨hbC', hbD'⟩ := Finset.mem_sdiff.mp hb'
              obtain ⟨b, hbC, rfl⟩ := Finset.mem_image.mp hbC'
              have hbD : b ∉ D := fun h => hbD' (Finset.mem_image_of_mem _ h)
              have hbPos : 0 < p τ b := Nat.pos_of_ne_zero
                (fun h => hfree b (Finset.mem_sdiff.mpr ⟨hbC, fun hh => hbD (hFD hh)⟩) ((hzero _ _).mp h))
              refine ⟨b, Finset.mem_sdiff.mpr ⟨hbC, hbD⟩, fun c hcd => ?_⟩
              obtain ⟨hcD, hcC⟩ := Finset.mem_sdiff.mp hcd
              have hcF : c ∉ F := fun h => hcC (hFC h)
              have hcPos : 0 < p τ c := by
                by_contra hn
                obtain ⟨j, rfl, hj⟩ := (hzero _ _).mp (Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hn))
                exact hblocked j hj hcF (front_perp τ hD hFD hcD hcF)
              have hc' : half τ c ∈ D.image (half τ) \ C' := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hcD, fun h => ?_⟩
                obtain ⟨q, hqC, he⟩ := Finset.mem_image.mp h
                exact hcC ((half_label_bijOn τ m).injOn (hC.1 _ hqC) (hD.1 _ hcD) he ▸ hqC)
              have hlt := hcmp _ hc'
              have hps := hstep τ b (hC.1 _ hbC) hbPos
              have hqs := hstep τ c (hD.1 _ hcD) hcPos
              omega
          · have heq : F = C := Finset.Subset.antisymm hFC
              (fun a ha => by_contra fun h => hnon ⟨a, Finset.mem_sdiff.mpr ⟨ha, h⟩⟩)
            subst F
            refine ⟨fun E hE heC hCE hn => ?_, fun r hr hp a ha => ?_⟩
            · exact (hn (Finset.eq_of_subset_of_card_le hCE (by rw [heC, hc])).symm).elim
            · rw [hp _ (Finset.mem_image_of_mem _ ha)]
    intro τ C F hC hc hFC hL
    exact main (C \ F).card (∑ a ∈ C \ F, p τ a) τ C F hC hc hFC hL rfl
      (fun ⟨a, ha⟩ => ⟨a, ha, Finset.single_le_sum (fun b _ => Nat.zero_le (p τ b)) ha⟩)
  let G := F9.coxeterGraph M
  let supported (i : B) (v : B →₀ ℝ) := ∀ j, v j ≠ 0 → G.Reachable i j
  have simple_supported (i : B) : supported i (α i) := by
    intro j hj
    by_cases h : j = i
    · exact h.symm ▸ SimpleGraph.Reachable.refl i
    · exact (hj (F8.Inv.simpleRoot_apply_of_ne h)).elim
  have supported_neg {i : B} {v : B →₀ ℝ} (hv : supported i v) : supported i (-v) :=
    fun j hj => hv j (fun h => hj (by simp [h]))
  have form_cross {i j : B} {v : B →₀ ℝ} (h : ¬ G.Reachable i j) (hv : supported j v) :
      pair M (α i) v = 0 := by
    rw [F9.Glue.geometricForm_comm, pair_expand_left]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : v k = 0
    · rw [hk, zero_mul]
    · have hnk : ¬ G.Reachable k i := fun he => h (he.symm.trans (hv k hk).symm)
      rw [simple_form_cross hnk, mul_zero]
  have act_supported {i : B} {v : B →₀ ℝ} (hv : supported i v) (w : W) :
      supported i (act cs w v) := by
    apply cs.simple_induction_left w
    · simpa only [F9.Glue.geometricRepresentation_one_apply] using hv
    · intro w j hw k hk
      rw [F9.Glue.geometricRepresentation_mul_apply, F9.Glue.geometricRepresentation_simple_apply] at hk
      by_contra hnk
      have hz : (act cs w v) k = 0 := by_contra fun h => hnk (hw k h)
      by_cases hj : G.Reachable i j
      · have hkj : k ≠ j := fun he => hnk (he.symm ▸ hj)
        have hh : (α j : B →₀ ℝ) k = 0 := F8.Inv.simpleRoot_apply_of_ne hkj
        exact hk (by simp [Finsupp.sub_apply, Finsupp.smul_apply, hz, hh])
      · have hzero := form_cross (fun h => hj h.symm) hw
        exact hk (by simp [hzero, hz])
  have label_supported (a : Label B m) (ha : IsLabel cs a) : ∃ i, inComponent (M := M) i a := by
    rcases a with i | ⟨b,k⟩
    · exact ⟨i, supported_neg (simple_supported i)⟩
    · obtain ⟨w, i, rfl⟩ := ha.1
      exact ⟨i, act_supported (simple_supported i) w⟩
  have label_nonzero (a : Label B m) (ha : IsLabel cs a) : root a ≠ 0 := by
    rcases a with i | ⟨b,k⟩
    · exact neg_ne_zero.mpr (F9.Glue.simpleRoot_ne_zero i)
    · exact F9.Glue.root_ne_zero cs ha.1
  have support_unique {i j : B} {a : Label B m} (ha : IsLabel cs a)
      (hi : inComponent (M := M) i a) (hj : inComponent (M := M) j a) : G.Reachable i j := by
    obtain ⟨k, hk⟩ : ∃ k, root a k ≠ 0 := by
      by_contra! h
      exact label_nonzero a ha (Finsupp.ext fun k => h k)
    exact (hi k hk).trans (hj k hk).symm
  have component_same {i j : B} (hij : G.Reachable i j) :
      component (M := M) i = component (M := M) j := by
    ext k
    simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hij.symm.trans h, fun h => hij.trans h⟩
  have half_supported (τ : F9.Bicolouring cs) {i : B} {a : Label B m}
      (ha : IsLabel cs a) (hi : inComponent (M := M) i a) :
      inComponent (M := M) i (half τ a) := by
    rcases a with j | ⟨r,k⟩
    · cases hc : τ.colour j
      · rw [half_neg_first τ hc]
        change supported i (α j)
        exact fun l hl => hi l (neg_ne_zero.mpr hl)
      · rwa [half_neg_second τ hc]
    · by_cases hx : ∃ j, τ.colour j = false ∧ r = α j
      · obtain ⟨j, hj, rfl⟩ := hx
        by_cases hk : k.val = 0
        · rw [half_simple_first_zero τ hj k hk]
          exact supported_neg hi
        · rw [half_simple_first_succ τ hj k (Nat.pos_of_ne_zero hk)]
          exact hi
      · rw [half_ordinary τ k hx]
        exact act_supported hi _
  have component_half_iff (τ : F9.Bicolouring cs) {i : B} {a : Label B m}
      (ha : IsLabel cs a) :
      inComponent (M := M) i (half τ a) ↔ inComponent (M := M) i a := by
    refine ⟨fun hi => ?_, half_supported τ ha⟩
    obtain ⟨j, hj⟩ := label_supported a ha
    have h := support_unique ((half_label_bijOn τ m).mapsTo ha) hi (half_supported τ ha hj)
    exact fun k hk => h.trans (hj k hk)
  have material_component (τ : F9.Bicolouring cs) (e : Bool) {i : B} {v : B →₀ ℝ}
      (hv : supported i v) :
      act cs (classProduct τ e (component (M := M) i)) v = act cs (τ.prod e) v := by
    rw [← classProduct_univ, class_apply, class_apply]
    congr 1
    exact Finset.sum_subset (fun k hk => by simp [classPart, (Finset.mem_filter.mp hk).2])
      (fun k hk hkn => by
        have hnr : ¬ G.Reachable i k := by
          intro h
          apply hkn
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
            (Finset.mem_filter.mp hk).2⟩
        rw [form_cross (fun h => hnr h.symm) hv, mul_zero, zero_smul])
  have component_E_zero (τ : F9.Bicolouring cs) {i j : B} {a b : B →₀ ℝ}
      (ha : supported i a) (hb : supported j b) (hij : ¬ G.Reachable i j) : E τ a b = 0 := by
    change pair M a (xRoot τ b) = 0
    rw [pair_expand_left]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : a k = 0
    · rw [hk, zero_mul]
    · have hkj : ¬ G.Reachable k j := fun he => hij ((ha k hk).trans he)
      have h₀ : b k = 0 := by_contra fun hn => hkj (hb k hn).symm
      have hp : (act cs (τ.prod false) b) k = 0 :=
        by_contra fun hn => hkj ((act_supported hb (τ.prod false)) k hn).symm
      change a k * E τ (α k) b = 0
      cases hcol : τ.colour k
      · rw [E_first_left τ hcol, hp]
        ring
      · rw [E_second_left τ hcol, h₀]
        ring
  have compatible_components (τ : F9.Bicolouring cs) {i j : B} {a b : Label B m}
      (ha : inComponent (M := M) i a) (hb : inComponent (M := M) j b)
      (hij : ¬ G.Reachable i j) : Compatible τ a b := by
    rcases a with a | ⟨v,k⟩ <;> rcases b with b | ⟨r,l⟩
    · intro h
      subst b
      have hne : (root (.inl a : Label B m)) a ≠ 0 := by
        simp [root, F9.Glue.simpleRoot_apply_self]
      exact hij ((ha a hne).trans (hb a hne).symm)
    · change r a = 0
      by_contra hn
      have hne : (root (.inl a : Label B m)) a ≠ 0 := by
        simp [root, F9.Glue.simpleRoot_apply_self]
      exact hij ((ha a hne).trans (hb a hn).symm)
    · change v b = 0
      by_contra hn
      have hne : (root (.inl b : Label B m)) b ≠ 0 := by
        simp [root, F9.Glue.simpleRoot_apply_self]
      exact hij ((ha b hn).trans (hb b hne).symm)
    · have h₁ := component_E_zero τ ha hb hij
      have h₂ := component_E_zero τ hb ha (fun h => hij h.symm)
      exact ⟨fun _ => h₁, fun _ => h₂, fun _ => ⟨h₁.ge, h₂.ge⟩⟩
  have compatible_outside (τ : F9.Bicolouring cs) {i : B} {a b : Label B m}
      (ha : inComponent (M := M) i a) (hb : IsLabel cs b)
      (h : ¬ inComponent (M := M) i b) : Compatible τ a b := by
    obtain ⟨j, hj⟩ := label_supported b hb
    exact compatible_components τ ha hj (fun he => h (fun k hk => he.trans (hj k hk)))
  choose anchor hAnchor using label_supported
  let priority (τ : F9.Bicolouring cs) (a : Label B m) : ℕ :=
    if ha : IsLabel cs a then position τ (anchor a ha) a else 1
  have position_component {i j : B} (hij : G.Reachable i j) (τ : F9.Bicolouring cs) (a : Label B m) :
      position τ i a = position τ j a := by
    cases a <;> simp [position, slice, componentCoxeterNumber, component_same hij]
  have priority_at (τ : F9.Bicolouring cs) {a : Label B m} (ha : IsLabel cs a)
      {i : B} (hi : inComponent (M := M) i a) : priority τ a = position τ i a := by
    unfold priority
    rw [dite_eq_left ha]
    exact position_component (support_unique ha (hAnchor a ha) hi) τ a
  let SliceAt (τ : F9.Bicolouring cs) (i : B) (t : ℕ) (r : B →₀ ℝ) :=
    1 ≤ t ∧ t ≤ componentCoxeterNumber τ i ∧
      ∃ j ∈ component (M := M) i, τ.colour j = (t % 2 == 0) ∧
        act cs (F9.altProd (classProduct τ false (component (M := M) i))
          (classProduct τ true (component (M := M) i)) (t - 1)) (α j) = r
  let PositiveSlices :=
    (∀ τ i r, r ∈ F9.positiveRoots cs → supported i r → ∃ t, SliceAt τ i t r) ∧
    (∀ τ i t r, SliceAt τ i t r → r ∈ F9.positiveRoots cs)
  let track (τ : F9.Bicolouring cs) (i : B) (r : B →₀ ℝ) (k : ℕ) :=
    act cs ((alternating τ i k)⁻¹) r
  have track_succ (τ : F9.Bicolouring cs) (i : B) (r : B →₀ ℝ) (k : ℕ) :
      track τ i r (k + 1) =
        act cs (classProduct τ ((k + 1) % 2 == 0) (component (M := M) i)) (track τ i r k) := by
    unfold track
    rw [prefix_succ, mul_inv_rev,
      inv_eq_of_mul_eq_one_left (class_sq τ _ _), F9.Glue.geometricRepresentation_mul_apply]
  have track_even (τ : F9.Bicolouring cs) (i : B) (r : B →₀ ℝ) (k : ℕ) :
      track τ i r (2 * k) = act cs
        ((classProduct τ true (component (M := M) i) * classProduct τ false (component (M := M) i)) ^ k) r := by
    unfold track alternating
    rw [F9.Glue.altProd_eq_F7, F7.Bridge.altProd_two_mul, ← inv_pow, mul_inv_rev,
      inv_eq_of_mul_eq_one_left (class_sq τ _ _), inv_eq_of_mul_eq_one_left (class_sq τ _ _)]
  have tracks_covered
      (hPos : ∀ τ i t r, SliceAt τ i t r → r ∈ F9.positiveRoots cs) :
      ∀ τ i r, r ∈ F9.positiveRoots cs → supported i r → ∃ t, SliceAt τ i t r := by
    have no_rise (τ : F9.Bicolouring cs) (i : B) {r : B →₀ ℝ}
        (hr : r ∈ F9.positiveRoots cs) {k : ℕ} (hk : k < componentCoxeterNumber τ i)
        (hn : F9.IsNonpos (track τ i r k)) : F9.IsNonpos (track τ i r (k + 1)) := by
      have hrt : track τ i r k ∈ F9.roots cs :=
        F9.Glue.geometricRepresentation_mem_roots cs _ hr.1
      have hrt' : track τ i r (k + 1) ∈ F9.roots cs :=
        F9.Glue.geometricRepresentation_mem_roots cs _ hr.1
      rcases (F9.Glue.root_nonneg_or_nonpos cs _ hrt').1 with hp | hp
      · exfalso
        let e := ((k + 1) % 2 == 0)
        obtain ⟨j, hj, he⟩ : ∃ j ∈ classPart τ e (component (M := M) i), -(track τ i r k) = α j := by
          by_contra! hh
          have h := (class_positive τ e _ (negOfNonpos hrt hn) hh).2
          rw [map_neg, ← track_succ] at h
          exact notBoth ⟨hrt', hp⟩ (fun j => by simpa only [Finsupp.neg_apply, neg_nonneg] using h j)
        have heq : act cs (alternating τ i k) (α j) = -r := by
          rw [← he, map_neg]
          exact congrArg Neg.neg (F9.Glue.geometricRepresentation_apply_inv_apply cs (alternating τ i k) r)
        have hz : SliceAt τ i (k + 1) (-r) :=
          ⟨by omega, by omega, j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2,
            by rwa [Nat.add_sub_cancel]⟩
        exact notBoth hr (fun l => by simpa only [Finsupp.neg_apply, neg_nonneg] using (hPos _ _ _ _ hz).2 l)
      · exact hp
    have stay_nonpos (τ : F9.Bicolouring cs) (i : B) {r : B →₀ ℝ}
        (hr : r ∈ F9.positiveRoots cs) (d k : ℕ) (hle : k + d ≤ componentCoxeterNumber τ i)
        (hn : F9.IsNonpos (track τ i r k)) : F9.IsNonpos (track τ i r (k + d)) := by
      induction d with
      | zero => simpa using hn
      | succ d ih =>
        rw [Nat.add_succ]
        exact no_rise τ i hr (by omega) (ih (by omega))
    have all_before (τ : F9.Bicolouring cs) (i : B) {r : B →₀ ℝ}
        (hr : r ∈ F9.positiveRoots cs) (hend : track τ i r (componentCoxeterNumber τ i) ∈ F9.positiveRoots cs)
        {k : ℕ} (hk : k ≤ componentCoxeterNumber τ i) : F9.IsNonneg (track τ i r k) := by
      rcases (F9.Glue.root_nonneg_or_nonpos cs _
        (F9.Glue.geometricRepresentation_mem_roots cs (alternating τ i k)⁻¹ hr.1)).1 with hp | hn
      · exact hp
      · have h := stay_nonpos τ i hr (componentCoxeterNumber τ i - k) k (by omega) hn
        rw [Nat.add_sub_of_le hk] at h
        exact (notBoth hend h).elim
    intro τ i r hr hri
    let H := componentCoxeterNumber τ i
    let τ' := if H % 2 = 0 then τ else exchange τ
    let γ := classProduct τ true (component (M := M) i) * classProduct τ false (component (M := M) i)
    have hH : 0 < H := orderOf_pos γ
    have hH' : componentCoxeterNumber τ' i = H := by
      dsimp [τ']
      split_ifs
      · rfl
      · exact number_exchange τ i
    have track_append (l : ℕ) : track τ i r (H + l) = track τ' i (track τ i r H) l := by
      unfold track
      rw [prefix_append, mul_inv_rev, F9.Glue.geometricRepresentation_mul_apply]
    have hperiod : track τ i r (2 * H) = r := by
      rw [track_even]
      change act cs (γ ^ orderOf γ) r = r
      rw [pow_orderOf_eq_one, F9.Glue.geometricRepresentation_one_apply]
    have global_act (k : ℕ) :
        act cs (γ ^ k) r = act cs ((τ.prod true * τ.prod false) ^ k) r := by
      induction k with
      | zero => simp
      | succ k ih =>
        let v := act cs (γ ^ k) r
        have hv := act_supported hri (γ ^ k)
        have hv' := act_supported hv (classProduct τ false (component (M := M) i))
        simp only [pow_succ', γ, F9.Glue.geometricRepresentation_mul_apply]
        rw [← ih, material_component τ true hv', material_component τ false hv]
    have end_neg : F9.IsNonpos (track τ i r H) := by
      rcases (F9.Glue.root_nonneg_or_nonpos cs _
        (F9.Glue.geometricRepresentation_mem_roots cs (alternating τ i H)⁻¹ hr.1)).1 with hp | hn
      · exfalso
        have hp' : track τ i r H ∈ F9.positiveRoots cs :=
          ⟨F9.Glue.geometricRepresentation_mem_roots cs _ hr.1, hp⟩
        have hp'' : track τ' i (track τ i r H) (componentCoxeterNumber τ' i) ∈ F9.positiveRoots cs := by
          rw [hH', ← track_append, ← two_mul, hperiod]
          exact hr
        apply coxeter_orbit_not_all_positive τ r (F9.Glue.root_ne_zero cs hr.1)
        intro k
        let k' := k % H
        have hk' : k' < H := Nat.mod_lt _ hH
        have he : act cs ((τ.prod true * τ.prod false) ^ k) r = track τ i r (2 * k') := by
          rw [track_even, ← global_act k]
          change act cs (γ ^ k) r = act cs (γ ^ (k % orderOf γ)) r
          rw [pow_mod_orderOf]
        rw [he]
        by_cases hk : 2 * k' ≤ H
        · exact all_before τ i hr hp' hk
        · have hle : 2 * k' - H ≤ componentCoxeterNumber τ' i := by rw [hH']; omega
          have hh := all_before τ' i hp' hp'' hle
          rw [← track_append, show H + (2 * k' - H) = 2 * k' by omega] at hh
          exact hh
      · exact hn
    let test (n : ℕ) := F9.IsNonpos (track τ i r n)
    have hex : ∃ n, test n := ⟨H, end_neg⟩
    let n := Nat.find hex
    have hn : test n := Nat.find_spec hex
    have hnH : n ≤ H := Nat.find_min' hex end_neg
    have hpos : 0 < n := by
      by_contra hh
      have hn0 : n = 0 := by omega
      rw [hn0] at hn
      have he : track τ i r 0 = r := by simp [track, alternating, F9.altProd]
      exact notBoth hr (he ▸ hn)
    let k := n - 1
    have hk : k + 1 = n := Nat.sub_add_cancel hpos
    have hp : track τ i r k ∈ F9.positiveRoots cs := by
      have ht : track τ i r k ∈ F9.roots cs := F9.Glue.geometricRepresentation_mem_roots cs _ hr.1
      exact ⟨ht, ((F9.Glue.root_nonneg_or_nonpos cs _ ht).1).resolve_right (Nat.find_min hex (by omega))⟩
    let e := ((k + 1) % 2 == 0)
    obtain ⟨j, hj, he⟩ : ∃ j ∈ classPart τ e (component (M := M) i), track τ i r k = α j := by
      by_contra! hh
      have h := class_positive τ e _ hp hh
      rw [← track_succ, hk] at h
      exact notBoth h hn
    refine ⟨k + 1, by omega, by omega, j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, ?_⟩
    rw [Nat.add_sub_cancel, ← he]
    exact F9.Glue.geometricRepresentation_apply_inv_apply cs (alternating τ i k) r
  have component_step (τ : F9.Bicolouring cs) (i : B) {r : B →₀ ℝ} {t : ℕ}
      (ht : 1 ≤ t) (hu : t < componentCoxeterNumber τ i) :
      SliceAt τ i (t + 1) r ↔ SliceAt (exchange τ) i t
        (act cs (classProduct τ false (component (M := M) i)) r) := by
    let S := component (M := M) i
    let J := classProduct τ false S
    let K' := classProduct τ true S
    have htime : t + 1 - 1 = (t - 1) + 1 := by omega
    have hparity : (!((t + 1) % 2 == 0)) = (t % 2 == 0) := by
      by_cases h : t % 2 = 0
      · have hh : (t + 1) % 2 = 1 := by omega
        simp [h, hh]
      · have hh : (t + 1) % 2 = 0 := by omega
        simp [h, hh]
    have hgroup (j : B) :
        act cs J (act cs (F9.altProd J K' (t + 1 - 1)) (α j)) =
          act cs (F9.altProd K' J (t - 1)) (α j) := by
      rw [htime, F9.Glue.altProd_succ, F9.Glue.geometricRepresentation_mul_apply,
        ← F9.Glue.geometricRepresentation_mul_apply, class_sq, F9.Glue.geometricRepresentation_one_apply]
    constructor
    · rintro ⟨_, _, j, hj, hcol, he⟩
      refine ⟨ht, (number_exchange τ i).symm ▸ hu.le, j, hj, ?_, ?_⟩
      · change (!(τ.colour j)) = (t % 2 == 0)
        rw [hcol, hparity]
      · simp only [exchange_class, Bool.not_true, Bool.not_false]
        exact (hgroup j).symm.trans (congrArg (act cs J) he)
    · rintro ⟨_, _, j, hj, hcol, he⟩
      refine ⟨by omega, by omega, j, hj, ?_, ?_⟩
      · change (!(τ.colour j)) = (t % 2 == 0) at hcol
        rw [← hparity] at hcol
        have hh := congrArg (fun b : Bool => !b) hcol
        simpa only [Bool.not_not] using hh
      · simp only [exchange_class, Bool.not_true, Bool.not_false] at he
        exact F9.Glue.geometricRepresentation_apply_injective cs J ((hgroup j).trans he)
  have attained_slice (h : PositiveSlices) (τ : F9.Bicolouring cs) {i : B} {r : B →₀ ℝ}
      (hr : r ∈ F9.positiveRoots cs) (hi : supported i r) :
      SliceAt τ i (slice τ i r) r :=
    Nat.sInf_mem (show {t | SliceAt τ i t r}.Nonempty from h.1 τ i r hr hi)
  have slice_min (τ : F9.Bicolouring cs) {i : B} {r : B →₀ ℝ} {t : ℕ} (ht : SliceAt τ i t r) :
      slice τ i r ≤ t :=
    Nat.sInf_le (s := {u | SliceAt τ i u r}) ht
  have slice_first (h : PositiveSlices) (τ : F9.Bicolouring cs) {i j : B}
      (hj : G.Reachable i j) (hcol : τ.colour j = false) : slice τ i (α j) = 1 := by
    have hjS : j ∈ component (M := M) i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hp := attained_slice h τ (simple_positive j)
      (show supported i (α j) from fun k hk => hj.trans (simple_supported j k hk))
    have ht : SliceAt τ i 1 (α j) :=
      ⟨le_rfl, hp.1.trans hp.2.1, j, hjS, by simp [hcol],
        by simp⟩
    exact le_antisymm (slice_min τ ht) hp.1
  have slice_last (h : PositiveSlices) (τ : F9.Bicolouring cs) {i j : B}
      (hj : G.Reachable i j) (hcol : τ.colour j = true) :
      slice τ i (α j) = componentCoxeterNumber τ i := by
    have hjS : j ∈ classPart τ true (component (M := M) i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hcol⟩
    let t := slice τ i (α j)
    have hp : SliceAt τ i t (α j) := attained_slice h τ (simple_positive j)
      (show supported i (α j) from fun k hk => hj.trans (simple_supported j k hk))
    apply le_antisymm hp.2.1
    by_contra hn
    have hlt : t < componentCoxeterNumber (exchange τ) i := by
      rw [number_exchange]
      exact Nat.lt_of_not_ge hn
    have he : act cs (classProduct (exchange τ) false (component (M := M) i)) (-α j) = α j := by
      rw [exchange_class, Bool.not_false, map_neg, class_neg τ hjS, neg_neg]
    have hp' : SliceAt (exchange (exchange τ)) i t
      (act cs (classProduct (exchange τ) false (component (M := M) i)) (-α j)) := by
      rw [exchange_twice, he]
      exact hp
    have hh := h.2 _ _ _ _ ((component_step (exchange τ) i hp.1 hlt).mpr hp')
    exact F8.Inv.not_isNonneg_neg_simpleRoot j hh.2
  have ordinary_slice (h : PositiveSlices) (τ : F9.Bicolouring cs) {i : B} {r : B →₀ ℝ}
      (hr : r ∈ F9.positiveRoots cs) (hi : supported i r)
      (ho : ¬ ∃ j, τ.colour j = false ∧ r = α j) :
      slice (exchange τ) i (act cs (τ.prod false) r) + 1 = slice τ i r := by
    let t := slice τ i r
    let u := slice (exchange τ) i (act cs (τ.prod false) r)
    have ht : SliceAt τ i t r := attained_slice h τ hr hi
    have hne : t ≠ 1 := by
      intro he
      obtain ⟨_, _, j, hj, hc, hr'⟩ := ht
      apply ho
      refine ⟨j, ?_, ?_⟩
      · simpa [he] using hc
      · simpa [he, F9.altProd, F9.Glue.geometricRepresentation_one_apply] using hr'.symm
    have h1 : 1 ≤ t - 1 := by have := ht.1; omega
    have h2 : t - 1 < componentCoxeterNumber τ i := by have := ht.2.1; omega
    have hstep' := component_step τ i (r := r) h1 h2
    rw [material_component τ false hi] at hstep'
    have hold : SliceAt τ i (t - 1 + 1) r := by
      rw [Nat.sub_add_cancel ht.1]
      exact ht
    have upper : u ≤ t - 1 := slice_min (exchange τ) (hstep'.mp hold)
    have lower : t - 1 ≤ u := by
      by_contra hn
      have hh : u < componentCoxeterNumber τ i := by omega
      have huu : SliceAt (exchange τ) i u (act cs (τ.prod false) r) :=
        attained_slice h (exchange τ) (prod_preserves_ordinary τ hr ho).1 (act_supported hi _)
      have he := component_step τ i (r := r) huu.1 hh
      rw [material_component τ false hi] at he
      have hle : t ≤ u + 1 := slice_min τ (he.mpr huu)
      omega
    change u + 1 = t
    omega
  have position_bound (h : PositiveSlices) (τ : F9.Bicolouring cs) {i : B} {a : Label B m}
      (ha : IsLabel cs a) (hi : inComponent (M := M) i a) :
      position τ i a ≤ (m + 1) * componentCoxeterNumber τ i + 1 := by
    rcases a with j | ⟨r,k⟩
    · cases hf : τ.colour j <;> simp [position, hf]
    · have hs := (attained_slice h τ ha hi).2.1
      have hk := Nat.mul_le_mul_right (componentCoxeterNumber τ i)
        (Nat.le_of_lt_succ k.isLt)
      have he : (m + 1) * componentCoxeterNumber τ i =
          m * componentCoxeterNumber τ i + componentCoxeterNumber τ i := by ring
      rw [position, he]
      omega
  have positive_position_bound (h : PositiveSlices) (τ : F9.Bicolouring cs) {i : B} {a : Label B m}
      (ha : IsLabel cs a) (hp : IsPositiveLabel a) (hi : inComponent (M := M) i a) :
      position τ i a ≤ (m + 1) * componentCoxeterNumber τ i := by
    rcases a with j | ⟨r,k⟩
    · exact hp.elim
    · have hs := (attained_slice h τ ha hi).2.1
      have hk := Nat.mul_le_mul_right (componentCoxeterNumber τ i)
        (Nat.le_of_lt_succ k.isLt)
      rw [position, Nat.add_mul, one_mul]
      omega
  have priority_zero (h : PositiveSlices) (τ : F9.Bicolouring cs) (a : Label B m) :
      priority τ a = 0 ↔ Front τ a := by
    by_cases ha : IsLabel cs a
    · obtain ⟨i, hi⟩ : ∃ j, inComponent (M := M) j a := ⟨anchor a ha, hAnchor a ha⟩
      rw [priority_at τ ha hi]
      rcases a with j | ⟨r,k⟩
      · cases hc : τ.colour j <;> simp [position, Front, hc]
      · have hh := (attained_slice h τ ha hi).1
        constructor
        · intro he
          change slice τ i r + k.val * componentCoxeterNumber τ i = 0 at he
          omega
        · rintro ⟨j, h, _⟩
          cases h
    · unfold priority
      simp only [dite_eq_right ha, one_ne_zero, false_iff]
      rintro ⟨i, rfl, _⟩
      exact ha trivial
  have priority_step (h : PositiveSlices) (τ : F9.Bicolouring cs) {a : Label B m}
      (ha : IsLabel cs a) (hp : 0 < priority τ a) :
      priority (exchange τ) (half τ a) + 1 = priority τ a := by
    obtain ⟨i, hi⟩ : ∃ j, inComponent (M := M) j a := ⟨anchor a ha, hAnchor a ha⟩
    have hvalid := (half_label_bijOn τ m).mapsTo ha
    have hs := half_supported τ ha hi
    rw [priority_at τ ha hi] at hp ⊢
    rw [priority_at (exchange τ) hvalid hs]
    rcases a with j | ⟨r,k⟩
    · have hj : G.Reachable i j := hi j (by simp [root, F9.Glue.simpleRoot_apply_self])
      cases hc : τ.colour j
      · rw [half_neg_first τ hc, position, position, ite_eq_right (by simp [hc]),
          slice_last h (exchange τ) hj (by simp [exchange, hc]), number_exchange]
        simp only [Fin.val_last]
        ring
      · simp [position, hc] at hp
    · by_cases ho : ∃ j, τ.colour j = false ∧ r = α j
      · obtain ⟨j, hj, rfl⟩ := ho
        have hij : G.Reachable i j := hi j (by simp [root, F9.Glue.simpleRoot_apply_self])
        by_cases hk : k.val = 0
        · rw [half_simple_first_zero τ hj k hk, position, ite_eq_left (by simp [exchange, hj]),
            position, slice_first h τ hij hj, hk, zero_mul, add_zero, zero_add]
        · have hk' := Nat.pos_of_ne_zero hk
          rw [half_simple_first_succ τ hj k hk', position, position, slice_first h τ hij hj,
            slice_last h (exchange τ) hij (by simp [exchange, hj]), number_exchange]
          change componentCoxeterNumber τ i + (k.val - 1) * componentCoxeterNumber τ i + 1 =
            1 + k.val * componentCoxeterNumber τ i
          have he : componentCoxeterNumber τ i + (k.val - 1) * componentCoxeterNumber τ i =
              ((k.val - 1) + 1) * componentCoxeterNumber τ i := by ring
          rw [he, Nat.sub_add_cancel hk']
          omega
      · rw [half_ordinary τ k ho, position, position, number_exchange]
        have hh := ordinary_slice h τ ha hi ho
        omega
  have priority_wrap (h : PositiveSlices) (τ : F9.Bicolouring cs) {a b : Label B m}
      (ha : IsLabel cs a) (hb : IsLabel cs b) (hcomp : ¬ Compatible τ a b)
      (hfront : Front τ b) :
      priority (exchange τ) (half τ a) ≤ priority (exchange τ) (half τ b) := by
    obtain ⟨j, rfl, hj⟩ := hfront
    have hjb : inComponent (M := M) j (.inl j : Label B m) :=
      supported_neg (simple_supported j)
    have hja : inComponent (M := M) j a := by
      by_contra hn
      exact hcomp ((compatible_comm τ _ _).mpr (compatible_outside τ hjb ha hn))
    have ha' := half_supported τ ha hja
    have hv := (half_label_bijOn τ m).mapsTo ha
    rw [priority_at (exchange τ) hv ha', priority_at (exchange τ) ((half_label_bijOn τ m).mapsTo hb)
      (half_supported τ hb hjb), half_neg_second τ hj, position, ite_eq_right (by simp [exchange, hj])]
    exact position_bound h (exchange τ) hv ha'
  have lex_diff (o : LinearOrder (Label B m)) (l l' : List (Label B m))
      (hl : l.Pairwise o.lt) (hl' : l'.Pairwise o.lt) (hlen : l.length = l'.length)
      (h : ∃ a ∈ l, a ∉ l' ∧ ∀ b ∈ l', b ∉ l → o.lt a b) : List.Lex o.lt l l' := by
    let _ : LinearOrder (Label B m) := o
    induction l generalizing l' with
    | nil =>
      obtain ⟨a, ha, _⟩ := h
      simp at ha
    | cons x xs ih =>
      cases l' with
      | nil => simp at hlen
      | cons y ys =>
        obtain ⟨hxs, hs⟩ := List.pairwise_cons.mp hl
        obtain ⟨hys, ht⟩ := List.pairwise_cons.mp hl'
        rcases lt_trichotomy x y with hxy | he | hyx
        · exact List.Lex.rel hxy
        · subst y
          apply List.Lex.cons
          refine ih ys hs ht (Nat.succ.inj hlen) ?_
          obtain ⟨a, ha, hn, hlt⟩ := h
          have hax : a ≠ x := fun h => hn (List.mem_cons.mpr (Or.inl h))
          refine ⟨a, (List.mem_cons.mp ha).resolve_left hax,
            fun h => hn (List.mem_cons.mpr (Or.inr h)), fun b hb hn' => ?_⟩
          have hbx : b ≠ x := fun he => (lt_irrefl x) (he ▸ hys b hb)
          exact hlt b (List.mem_cons.mpr (Or.inr hb)) (fun h =>
            hn' ((List.mem_cons.mp h).resolve_left hbx))
        · obtain ⟨a, ha, hn, hlt⟩ := h
          have hy : y ∉ x :: xs := by
            intro hyn
            rcases List.mem_cons.mp hyn with he | he
            · exact (lt_irrefl y) (he.symm ▸ hyx)
            · exact (lt_asymm hyx) (hxs y he)
          have hay := hlt y List.mem_cons_self hy
          rcases List.mem_cons.mp ha with he | he
          · exact (lt_asymm hyx (he ▸ hay)).elim
          · exact (lt_asymm (lt_trans hyx (hxs a he)) hay).elim
  have sort_diff (o : LinearOrder (Label B m)) (S T : Finset (Label B m))
      (hcard : S.card = T.card) (h : ∃ a ∈ S \ T, ∀ b ∈ T \ S, o.lt a b) :
      letI := o
      List.Lex o.lt S.sort T.sort := by
    let _ : LinearOrder (Label B m) := o
    have hs : (S.sort).Pairwise o.lt := (Finset.sortedLT_sort S).pairwise
    have ht : (T.sort).Pairwise o.lt := (Finset.sortedLT_sort T).pairwise
    refine lex_diff o _ _ hs ht (by simpa only [Finset.length_sort] using hcard) ?_
    obtain ⟨a, ha, hlt⟩ := h
    obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
    exact ⟨a, (Finset.mem_sort _).mpr haS, fun hp => haT ((Finset.mem_sort _).mp hp), fun b hb hn =>
      hlt b (Finset.mem_sdiff.mpr ⟨(Finset.mem_sort _).mp hb, fun he => hn ((Finset.mem_sort _).mpr he)⟩)⟩
  let inside (i : B) (C : Finset (Label B m)) := C.filter (inComponent (M := M) i)
  let outside (i : B) (C : Finset (Label B m)) := C.filter (fun a => ¬ inComponent (M := M) i a)
  let splice (i : B) (C D : Finset (Label B m)) := inside i D ∪ outside i C
  have splice_face (τ : F9.Bicolouring cs) (i : B) {C D : Finset (Label B m)}
      (hC : LabelFace τ C) (hD : LabelFace τ D) : LabelFace τ (splice i C D) := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hD.1 _ (Finset.mem_filter.mp ha).1
      · exact hC.1 _ (Finset.mem_filter.mp ha).1
    · intro a ha b hb hne
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hD.2 _ (Finset.mem_filter.mp ha).1 _ (Finset.mem_filter.mp hb).1 hne
      · exact compatible_outside τ (Finset.mem_filter.mp ha).2
          (hC.1 _ (Finset.mem_filter.mp hb).1) (Finset.mem_filter.mp hb).2
      · exact (compatible_comm τ _ _).mpr (compatible_outside τ (Finset.mem_filter.mp hb).2
          (hC.1 _ (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2)
      · exact hC.2 _ (Finset.mem_filter.mp ha).1 _ (Finset.mem_filter.mp hb).1 hne
  have splice_count (i : B) (C D : Finset (Label B m)) :
      (splice i C D).card = (inside i D).card + (outside i C).card := by
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    exact fun a ha hb => (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have component_count (τ : F9.Bicolouring cs) {C D : Finset (Label B m)}
      (hC : LabelFace τ C) (hc : C.card = Fintype.card B) (hD : LabelFace τ D)
      (hd : D.card = Fintype.card B) (i : B) : (inside i C).card = (inside i D).card := by
    have h₁ := cardBound (splice_face τ i hC hD)
    have h₂ := cardBound (splice_face τ i hD hC)
    rw [splice_count] at h₁ h₂
    have hc' : (inside i C).card + (outside i C).card = C.card :=
      Finset.card_filter_add_card_filter_not _
    have hd' : (inside i D).card + (outside i D).card = D.card :=
      Finset.card_filter_add_card_filter_not _
    omega
  have splice_card (τ : F9.Bicolouring cs) (i : B) {C D : Finset (Label B m)}
      (hC : LabelFace τ C) (hc : C.card = Fintype.card B) (hD : LabelFace τ D)
      (hd : D.card = Fintype.card B) : (splice i C D).card = Fintype.card B := by
    rw [splice_count, ← component_count τ hC hc hD hd, ← hc]
    exact Finset.card_filter_add_card_filter_not _
  have splice_keeps (i : B) {F C D : Finset (Label B m)} (hFC : F ⊆ C) (hFD : F ⊆ D) :
      F ⊆ splice i C D := by
    intro a ha
    by_cases hi : inComponent (M := M) i a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hFD ha, hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hFC ha, hi⟩)
  have splice_mem (i : B) (C D : Finset (Label B m)) (a : Label B m) :
      a ∈ splice i C D ↔ if inComponent (M := M) i a then a ∈ D else a ∈ C := by
    by_cases h : inComponent (M := M) i a <;> simp [splice, inside, outside, h]
  have earlier_in_component (τ : F9.Bicolouring cs) {C D : Finset (Label B m)}
      (hC : LabelFace τ C) (hc : C.card = Fintype.card B)
      (hD : LabelFace τ D) (hd : D.card = Fintype.card B) (i : B)
      (o : LinearOrder (Label B m)) (ho : IsLabelOrder τ o)
      (he : Earlier priority τ C (splice i C D)) :
      List.Lex o.lt (componentList o i C M) (componentList o i D M) := by
    apply sort_diff o (inside i C) (inside i D) (component_count τ hC hc hD hd i)
    obtain ⟨a, ha, hlt⟩ := he
    obtain ⟨haC, han⟩ := Finset.mem_sdiff.mp ha
    have hai : inComponent (M := M) i a := by
      by_contra h
      exact han ((splice_mem i C D a).mpr (by simpa [h] using haC))
    have haD : a ∉ D := fun hb => han ((splice_mem i C D a).mpr (by simpa [hai] using hb))
    refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haC, hai⟩, fun h =>
      haD (Finset.mem_filter.mp h).1⟩, fun b hb => ?_⟩
    obtain ⟨hbD, hbn⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbd, hbi⟩ := Finset.mem_filter.mp hbD
    have hbC : b ∉ C := fun h => hbn (Finset.mem_filter.mpr ⟨h, hbi⟩)
    have hh := hlt b (Finset.mem_sdiff.mpr
      ⟨(splice_mem i C D b).mpr (by simpa [hbi] using hbd), hbC⟩)
    rw [priority_at τ (hC.1 _ haC) hai, priority_at τ (hD.1 _ hbd) hbi] at hh
    exact ho i a b (hC.1 _ haC) (hD.1 _ hbd) hai hbi hh
  have replacement_lists (τ : F9.Bicolouring cs) (o : LinearOrder (Label B m))
      (ho : IsLabelOrder τ o) {C : Finset (Label B m)} (hC : LabelFace τ C)
      (hc : C.card = Fintype.card B) {a b : Label B m} (ha : a ∈ C) (hb : b ∉ C)
      (hD : LabelFace τ (insert b (C.erase a))) (hlt : priority τ b < priority τ a) :
      ∀ i, componentList o i (insert b (C.erase a)) M = componentList o i C M ∨
        List.Lex o.lt (componentList o i (insert b (C.erase a)) M) (componentList o i C M) := by
    let D := insert b (C.erase a)
    have hvb := hD.1 _ (Finset.mem_insert_self _ _)
    have hva := hC.1 _ ha
    have hn := alternate_incompatible τ hC hc ha hb hD
    have hd : D.card = Fintype.card B := by
      have hb' : b ∉ C.erase a := fun h => hb (Finset.erase_subset _ _ h)
      change (insert b (C.erase a)).card = _
      rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem ha]
      have hc' := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    intro i
    have same : inComponent (M := M) i a ↔ inComponent (M := M) i b := by
      constructor
      · intro h
        by_contra hh
        exact hn (compatible_outside τ h hvb hh)
      · intro h
        by_contra hh
        exact hn ((compatible_comm τ _ _).mpr (compatible_outside τ h hva hh))
    by_cases hia : inComponent (M := M) i a
    · have hib := same.mp hia
      right
      apply sort_diff o (inside i D) (inside i C) (component_count τ hD hd hC hc i)
      refine ⟨b, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hib⟩, fun h => hb (Finset.mem_filter.mp h).1⟩,
        fun c h => ?_⟩
      obtain ⟨hci, hcn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hcC, hcI⟩ := Finset.mem_filter.mp hci
      have he : c = a := by
        by_contra hne
        exact hcn (Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hcC⟩), hcI⟩)
      subst c
      rw [priority_at τ hvb hib, priority_at τ hva hia] at hlt
      exact ho i b a hvb hva hib hia hlt
    · have hib := fun h => hia (same.mpr h)
      left
      have he : inside i D = inside i C := by
        ext c
        by_cases hi : inComponent (M := M) i c
        · have hca : c ≠ a := fun h => hia (h ▸ hi)
          have hcb : c ≠ b := fun h => hib (h ▸ hi)
          simp [inside, D, hi, hca, hcb]
        · simp [inside, hi]
      change (letI := o; (inside i D).sort) = (letI := o; (inside i C).sort)
      rw [he]
  refine ⟨orders_of_priority χ m priority priority_at
    (fun a ha => ⟨anchor a ha, hAnchor a ha⟩), ?_⟩
  intro positivePart labels sheets clusters hlabels hsheets hclusters
  let _ : LinearOrder W := sheets
  let _ : LinearOrder (Finset (Label B m)) := clusters
  let _ : Fintype W := Fintype.ofFinite W
  let K := parking χ positivePart m
  let prior := lengthLex χ positivePart sheets clusters
  let x := frameSheet χ positivePart
  let y := frameLabels (m := m) χ positivePart
  have sheetInj : Function.Injective x := by
    intro a b he
    cases positivePart
    · exact he
    · change a * χ.prod true = b * χ.prod true at he
      exact mul_right_cancel he
  have clusterInj {C D : Finset (Label B m)} (hC : IsCluster χ positivePart C)
      (hD : IsCluster χ positivePart D) (he : y C = y D) : C = D := by
    cases positivePart
    · exact he
    · exact (label_face_half_bijOn χ (m := m)).injOn hC.1.1 hD.1.1 he
  have compare_points {C D : Finset (Label B m)} {w z : W}
      (hC : IsCluster χ positivePart C) (hD : IsCluster χ positivePart D) :
      prior (pointFace χ C w) (pointFace χ D z) ↔
        x w < x z ∨ (x w = x z ∧ clusters.lt (y C) (y D)) := by
    constructor
    · rintro ⟨C', D', w', z', hC', hD', he, he', hlt⟩
      obtain ⟨rfl, rfl⟩ := point_coordinates hC.1.1 ((cluster_iff _ _).mp hC).2 he
      obtain ⟨rfl, rfl⟩ := point_coordinates hD.1.1 ((cluster_iff _ _).mp hD).2 he'
      exact hlt
    · intro h
      exact ⟨C, D, w, z, hC, hD, rfl, rfl, h⟩
  have emptyK : (∅ : Finset (Point B m)) ∈ K := by
    refine ⟨∅, (1 : W), ?_, ?_, by simp [pointFace]⟩
    · simp [LabelFace]
    · simp [Positive]
  have closedK (Q : Finset (Point B m)) (hQ : Q ∈ K) (T : Finset (Point B m))
      (hT : T ⊆ Q) : T ∈ K := by
    obtain ⟨C, w, hC, hp, rfl⟩ := hQ
    let F := T.image Prod.fst
    have he : T = pointFace χ F w := point_subface hT
    have hs : F ⊆ C := (point_inc.mp (he ▸ hT)).1
    exact ⟨F, w, subface hC hs, fun h a ha => hp h a (hs ha), he⟩
  have pureK : PureOfDimension K ((Fintype.card B : ℤ) - 1) := by
    constructor
    · have hempty : (∅ : Finset (Label B m)) ∈ LabelFamily χ positivePart m := by
        simp [LabelFamily, LabelFace, Positive]
      obtain ⟨C, hC, _, hcard⟩ := label_extension positivePart ∅ hempty
      exact ⟨pointFace χ C (1 : W), facet_point _ _ _ ((cluster_iff _ _).mpr ⟨hC, hcard⟩)⟩
    · intro Q hQ
      obtain ⟨C, w, hC, rfl⟩ := facet_repr _ _ hQ
      rw [point_card, ((cluster_iff _ _).mp hC).2]
  have irreflK (Q : Finset (Point B m)) (hQ : IsFacet K Q) : ¬ prior Q Q := by
    obtain ⟨C, w, hC, rfl⟩ := facet_repr _ _ hQ
    rw [compare_points hC hC]
    simp
  have transK (Q Q' Q'' : Finset (Point B m)) (hQ : IsFacet K Q)
      (hQ' : IsFacet K Q') (hQ'' : IsFacet K Q'') :
      prior Q Q' → prior Q' Q'' → prior Q Q'' := by
    obtain ⟨C, w, hC, rfl⟩ := facet_repr _ _ hQ
    obtain ⟨D, z, hD, rfl⟩ := facet_repr _ _ hQ'
    obtain ⟨E, t, hE, rfl⟩ := facet_repr _ _ hQ''
    rw [compare_points hC hD, compare_points hD hE, compare_points hC hE]
    rintro (h | ⟨he, hp⟩) (h' | ⟨he', hp'⟩)
    · exact Or.inl (lt_trans h h')
    · exact Or.inl (he' ▸ h)
    · exact Or.inl (he.symm ▸ h')
    · exact Or.inr ⟨he.trans he', @lt_trans _ clusters.toPreorder _ _ _ hp hp'⟩
  have totalK (Q Q' : Finset (Point B m)) (hQ : IsFacet K Q)
      (hQ' : IsFacet K Q') (hne : Q ≠ Q') : prior Q Q' ∨ prior Q' Q := by
    obtain ⟨C, w, hC, rfl⟩ := facet_repr _ _ hQ
    obtain ⟨D, z, hD, rfl⟩ := facet_repr _ _ hQ'
    rw [compare_points hC hD, compare_points hD hC]
    rcases lt_trichotomy (x w) (x z) with h | he | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy (y C) (y D) with h | he' | h
      · exact Or.inl (Or.inr ⟨he, h⟩)
      · exact (hne (by rw [sheetInj he, clusterInj hC hD he'])).elim
      · exact Or.inr (Or.inr ⟨he.symm, h⟩)
    · exact Or.inr (Or.inl h)
  let allRoots : Finset (B →₀ ℝ) :=
    (Finset.univ : Finset (W × B)).image (fun p => act cs p.1 (α p.2))
  let allLabels : Finset (Label B m) :=
    (Finset.univ.image (Sum.inl : B → Label B m)) ∪
      ((allRoots.product Finset.univ).image Sum.inr)
  have memberLabel (a : Label B m) (ha : IsLabel cs a) : a ∈ allLabels := by
    rcases a with i | ⟨r, k⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · obtain ⟨w, j, rfl⟩ := ha.1
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (w, j)), Finset.mem_univ k⟩))
  have leastCluster (F : Finset (Label B m)) (hF : F ∈ LabelFamily χ positivePart m) :
      ∃ C, IsCluster χ positivePart C ∧ F ⊆ C ∧ ∀ D, IsCluster χ positivePart D →
        F ⊆ D → clusters.le (y C) (y D) := by
    let S := (allLabels.powerset.filter (fun C => IsCluster χ positivePart C ∧ F ⊆ C)).image y
    have member (D : Finset (Label B m)) (hD : IsCluster χ positivePart D) (hsub : F ⊆ D) :
        D ∈ allLabels.powerset.filter (fun C => IsCluster χ positivePart C ∧ F ⊆ C) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun a ha => memberLabel a (hD.1.1.1 a ha)), hD, hsub⟩
    obtain ⟨D, hD, hsub, hc⟩ := label_extension positivePart F hF
    have hn : S.Nonempty := ⟨y D, Finset.mem_image_of_mem _ (member D ((cluster_iff _ _).mpr ⟨hD, hc⟩) hsub)⟩
    obtain ⟨C, hC, he⟩ := Finset.mem_image.mp (Finset.min'_mem S hn)
    have hh := (Finset.mem_filter.mp hC).2
    exact ⟨C, hh.1, hh.2, fun E hE hs => he ▸ Finset.min'_le S _ (Finset.mem_image_of_mem _ (member E hE hs))⟩
  have coveredK (T : Finset (Point B m)) (hT : T ∈ K) : ∃ Q, IsFirst K prior Q T := by
    obtain ⟨F, w, hF, hp, he⟩ := hT
    obtain ⟨C, hC, hs, hmin⟩ := leastCluster F ⟨hF, hp⟩
    let S := ((Finset.univ : Finset W).filter
      (fun z => T = pointFace χ F z)).image x
    have member {z : W} (hz : T = pointFace χ F z) : x z ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    have hn : S.Nonempty := ⟨x w, member he⟩
    obtain ⟨z, hz, hkey⟩ := Finset.mem_image.mp (Finset.min'_mem S hn)
    have htz := (Finset.mem_filter.mp hz).2
    refine ⟨pointFace χ C z, facet_point _ _ _ hC,
      htz.symm ▸ point_inc.mpr ⟨hs, fun _ _ => rfl⟩, ?_⟩
    rintro ⟨Q, hQ, hprior, hsub⟩
    obtain ⟨D, t, hD, rfl⟩ := facet_repr _ _ hQ
    have hdt := point_inc.mp (htz ▸ hsub)
    have hft : T = pointFace χ F t :=
      htz.trans (Finset.Subset.antisymm
        (point_inc.mpr ⟨fun _ ha => ha, hdt.2⟩)
        (point_inc.mpr ⟨fun _ ha => ha, fun a ha => (hdt.2 a ha).symm⟩))
    rcases (compare_points hD hC).mp hprior with hlt | ⟨heq, hlt⟩
    · have hle : x z ≤ x t := hkey ▸ Finset.min'_le S _ (member hft)
      exact (not_lt_of_ge hle) hlt
    · exact (@not_lt_of_ge _ clusters.toPreorder _ _ (hmin D hD hdt.1)) hlt
  let ψ := frame χ positivePart
  let vectors (F : Finset (Label B m)) := (y F).image (lambda ψ)
  let Least (F C : Finset (Label B m)) :=
    ∀ D, IsCluster χ positivePart D → F ⊆ D → ¬clusters.lt (y D) (y C)
  have frame_face_eq {F : Finset (Label B m)} (hF : F ∈ LabelFamily χ positivePart m)
      (w z : W) :
      pointFace χ F w = pointFace χ F z ↔
        pointFace ψ (y F) (x w) = pointFace ψ (y F) (x z) := by
    cases positivePart
    · rfl
    · have hxi := xi_positive χ (hF.2 rfl)
      have hw := point_face_half χ F w hF.1
      have hz := point_face_half χ F z hF.1
      rw [hxi] at hw hz
      change _ ↔ pointFace (exchange χ) (F.image (half χ)) (w * χ.prod true) =
        pointFace (exchange χ) (F.image (half χ)) (z * χ.prod true)
      rw [← hw, ← hz]
      exact ⟨congrArg (fun Q : Finset (Point B m) => Q.image (vertexHalf χ)),
        fun h => (half_point_face_bijOn χ (m := m)).injOn
          ⟨F, w, hF.1, fun ht => Bool.noConfusion ht, rfl⟩
          ⟨F, z, hF.1, fun ht => Bool.noConfusion ht, rfl⟩ h⟩
  have frame_fixes {F : Finset (Label B m)} (hF : F ∈ LabelFamily χ positivePart m)
      (w z : W) : pointFace χ F w = pointFace χ F z ↔ Fixes (vectors F) ((x w)⁻¹ * x z) := by
    rw [frame_face_eq hF]
    constructor
    · rintro h b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have he := (point_inc.mp (show pointFace ψ (y F) (x w) ⊆ pointFace ψ (y F) (x z) by rw [h])).2 a ha
      rw [F9.Glue.geometricRepresentation_mul_apply, ← he,
        F9.Glue.geometricRepresentation_inv_apply_apply]
    · intro h
      have he (a : Label B m) (ha : a ∈ y F) :
          act cs (x w) (lambda ψ a) = act cs (x z) (lambda ψ a) := by
        have ha' := h _ (Finset.mem_image_of_mem _ ha)
        have hh := congrArg (fun b => act cs (x w) b) ha'
        rw [← F9.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left] at hh
        exact hh.symm
      exact Finset.Subset.antisymm (point_inc.mpr ⟨fun _ h => h, he⟩)
        (point_inc.mpr ⟨fun _ h => h, fun a ha => (he a ha).symm⟩)
  have sheetSurj : Function.Surjective x := by
    intro w
    cases positivePart
    · exact ⟨w, rfl⟩
    · refine ⟨w * (χ.prod true)⁻¹, ?_⟩
      change (w * (χ.prod true)⁻¹) * χ.prod true = w
      simp
  have sheet_characterization {F : Finset (Label B m)} (hF : F ∈ LabelFamily χ positivePart m)
      (w : W) : (∀ z, pointFace χ F w = pointFace χ F z → ¬x z < x w) ↔ Orients (vectors F) (x w) := by
    let G := vectors F
    let coset (s : W) := Fixes G ((x w)⁻¹ * s)
    have hm1 : coset (x w) := by
      intro b hb
      rw [inv_mul_cancel, F9.Glue.geometricRepresentation_one_apply]
    have mult {t : W} (ht : coset t) {s : W} (hs : Fixes G s) : coset (t * s) := by
      intro b hb
      rw [← mul_assoc, F9.Glue.geometricRepresentation_mul_apply, hs b hb]
      exact ht b hb
    constructor
    · intro h
      refine min_sheet_orients G (x w) (fun t ht => ?_)
      obtain ⟨z, hz⟩ := sheetSurj (x w * t)
      have hcoset := mult hm1 ht
      rw [← hz] at hcoset ⊢
      exact le_of_not_gt (fun hl => h z ((frame_fixes hF w z).mpr hcoset) (hsheets _ _ hl))
    · intro h z he
      have hz := (frame_fixes hF w z).mp he
      obtain ⟨t, ht, hmin⟩ := minimizeLength coset ⟨x w, hm1⟩
      have oriented {r : W} (hr : coset r) (hlen : cs.length r = cs.length t) :
          Orients G r :=
        min_sheet_orients G r (fun s hs => hlen.symm ▸ hmin (r * s) (mult hr hs))
      have unique {r : W} (hr : coset r) (hor : Orients G r) : r = x w := by
        have hor' : Orients G (x w * ((x w)⁻¹ * r)) := by simpa using hor
        have hh := orients_unique G (x w) ((x w)⁻¹ * r) hr h hor'
        rw [inv_mul_eq_one] at hh
        exact hh.symm
      have htw := unique ht (oriented ht rfl)
      have hle : cs.length (x w) ≤ cs.length (x z) := htw ▸ hmin (x z) hz
      rcases lt_or_eq_of_le hle with hlt | hEq
      · exact not_lt_of_ge (hsheets _ _ hlt).le
      · rw [unique hz (oriented hz (hEq.symm.trans (congrArg cs.length htw).symm))]
        exact lt_irrefl _
  have first_split {F C : Finset (Label B m)} {w : W}
      (hC : IsCluster χ positivePart C) (hFC : F ⊆ C) :
      IsFirst K prior (pointFace χ C w) (pointFace χ F w) ↔
        Least F C ∧ Orients (vectors F) (x w) := by
    have hF : F ∈ LabelFamily χ positivePart m :=
      ⟨subface hC.1.1 hFC, fun ht a ha => hC.1.2 ht a (hFC ha)⟩
    constructor
    · intro h
      refine ⟨fun D hD hs hlt => ?_, (sheet_characterization hF w).mp (fun z hz hlt => ?_)⟩
      · exact h.2.2 ⟨pointFace χ D w, facet_point _ _ _ hD,
          (compare_points hD hC).mpr (Or.inr ⟨rfl, hlt⟩), point_inc.mpr ⟨hs, fun _ _ => rfl⟩⟩
      · exact h.2.2 ⟨pointFace χ C z, facet_point _ _ _ hC,
          (compare_points hC hC).mpr (Or.inl hlt), hz ▸ point_inc.mpr ⟨hFC, fun _ _ => rfl⟩⟩
    · rintro ⟨hmin, hor⟩
      refine ⟨facet_point _ _ _ hC, point_inc.mpr ⟨hFC, fun _ _ => rfl⟩, ?_⟩
      rintro ⟨Q, hQ, hlt, hsub⟩
      obtain ⟨D, z, hD, rfl⟩ := facet_repr _ _ hQ
      have hh := point_inc.mp hsub
      have he : pointFace χ F w = pointFace χ F z :=
        Finset.Subset.antisymm (point_inc.mpr ⟨fun _ h => h, hh.2⟩)
          (point_inc.mpr ⟨fun _ h => h, fun a ha => (hh.2 a ha).symm⟩)
      rcases (compare_points hD hC).mp hlt with hlt | ⟨_, hlt⟩
      · exact (sheet_characterization hF w).mpr hor z he hlt
      · exact hmin D hD hh.1 hlt
  have vector_frame {C : Finset (Label B m)} (hC : IsCluster χ positivePart C)
      (w : W) (a : Label B m) (ha : a ∈ C) :
      frameVector χ positivePart (a, act cs w (lambda χ a)) =
        act cs (x w) (lambda ψ (if positivePart then half χ a else a)) := by
    cases positivePart
    · rfl
    · have ht := transport_lambda χ hC.1.1 ha
      rw [xi_positive χ (hC.1.2 rfl)] at ht
      change epsilon χ a • act cs w (lambda χ a) =
        act cs (w * χ.prod true) (lambda (exchange χ) (half χ a))
      rw [ht, F9.Glue.geometricRepresentation_mul_apply, map_smul, product_act_twice, map_smul]
  let value (a : Label B m) := lambda ψ (if positivePart then half χ a else a)
  have vector_mem (F : Finset (Label B m)) (b : B →₀ ℝ) :
      b ∈ vectors F ↔ ∃ a ∈ F, value a = b := by
    cases positivePart <;>
      simp [vectors, value, y, frameLabels, Finset.image_image, Function.comp_def, Finset.mem_image]
  let Walls (C D : Finset (Label B m)) (g : Label B m → B →₀ ℝ) :=
    ∀ a ∈ C \ D, g a ∈ F9.positiveRoots cs ∧ 0 < pair M (g a) (value a) ∧
      ∀ b ∈ C, b ≠ a → pair M (g a) (value b) = 0
  let Cone (F C : Finset (Label B m)) (g : Label B m → B →₀ ℝ) :=
    ∀ r ∈ F9.positiveRoots cs, Perp (vectors F) r →
      ∃ v : Label B m → ℝ, (∀ a ∈ C \ F, 0 ≤ v a) ∧ r = ∑ a ∈ C \ F, v a • g a
  have wall_perp {F C D : Finset (Label B m)} {g : Label B m → B →₀ ℝ}
      (hwall : Walls C D g) (hs : F ⊆ C) (hd : D ⊆ F) {a : Label B m}
      (ha : a ∈ C \ F) : g a ∈ F9.positiveRoots cs ∧ Perp (vectors F) (g a) := by
    obtain ⟨hac, haf⟩ := Finset.mem_sdiff.mp ha
    have hw := hwall a (Finset.mem_sdiff.mpr ⟨hac, fun h => haf (hd h)⟩)
    refine ⟨hw.1, fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (vector_mem F b).mp hb
    exact hw.2.2 i (hs hi) (fun h => haf (h ▸ hi))
  have sign_test {F C D : Finset (Label B m)} {g : Label B m → B →₀ ℝ}
      (hwall : Walls C D g) (hs : F ⊆ C) (hd : D ⊆ F) (hcone : Cone F C g) (w : W) :
      Orients (vectors F) (x w) ↔ ∀ a ∈ C \ F, act cs (x w) (g a) ∈ F9.positiveRoots cs := by
    constructor
    · intro h a ha
      obtain ⟨hp, hh⟩ := wall_perp hwall hs hd ha
      exact h _ hp hh
    · intro h r hr hperp
      obtain ⟨v, hv, he⟩ := hcone r hr hperp
      refine ⟨F9.Glue.geometricRepresentation_mem_roots cs (x w) hr.1, fun i => ?_⟩
      rw [he, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg (fun a ha => ?_)
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (hv a ha) ((h a ha).2 i)
  have framed_full {C : Finset (Label B m)} (hC : IsCluster χ positivePart C) :
      LabelFace ψ (y C) ∧ (y C).card = Fintype.card B := by
    have hc := ((cluster_iff _ _).mp hC).2
    cases positivePart
    · exact ⟨hC.1.1, hc⟩
    · refine ⟨(half_label_face_iff χ hC.1.1.1).mpr hC.1.1, ?_⟩
      calc
        (y C).card = C.card := Finset.card_image_iff.mpr
          (fun a ha b hb he => (half_label_bijOn χ m).injOn
            (hC.1.1.1 a ha) (hC.1.1.1 b hb) he)
        _ = _ := hc
  have vectors_span {C : Finset (Label B m)} (hC : IsCluster χ positivePart C) :
      Submodule.span ℝ (↑(vectors C) : Set (B →₀ ℝ)) = ⊤ := by
    have he : (↑(vectors C) : Set (B →₀ ℝ)) =
        Set.range (fun a : y C => lambda ψ a.val) := by
      ext b
      change b ∈ (y C).image (lambda ψ) ↔ _
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, he⟩
        exact ⟨⟨a, ha⟩, he⟩
      · rintro ⟨⟨a, ha⟩, he⟩
        exact ⟨a, ha, he⟩
    rw [he, face_span (framed_full hC).1 (framed_full hC).2]
  have positive_separators {C : Finset (Label B m)} (hC : IsCluster χ positivePart C) :
      ∃ g : Label B m → B →₀ ℝ, ∀ a ∈ C, g a ∈ F9.positiveRoots cs ∧
        pair M (g a) (value a) ≠ 0 ∧ ∀ b ∈ C, b ≠ a → pair M (g a) (value b) = 0 := by
    let a' (a : Label B m) := if positivePart then half χ a else a
    have amem {a : Label B m} (ha : a ∈ C) : a' a ∈ y C := by
      cases positivePart
      · exact ha
      · exact Finset.mem_image_of_mem _ ha
    have ainj {a b : Label B m} (ha : a ∈ C) (hb : b ∈ C) (he : a' a = a' b) : a = b := by
      cases positivePart
      · exact he
      · exact (half_label_bijOn χ m).injOn (hC.1.1.1 a ha) (hC.1.1.1 b hb) he
    have h (a : Label B m) : ∃ r : B →₀ ℝ, a ∈ C → r ∈ F9.positiveRoots cs ∧
        pair M r (value a) ≠ 0 ∧ ∀ b ∈ C, b ≠ a → pair M r (value b) = 0 := by
      by_cases ha : a ∈ C
      · obtain ⟨g, hg, hga, horth⟩ := separating_root ψ (framed_full hC).1 (amem ha)
        have hall (b : Label B m) (hb : b ∈ C) (hne : b ≠ a) : pair M g (value b) = 0 :=
          horth (a' b) (amem hb) (fun he => hne (ainj hb ha he))
        rcases (F9.Glue.root_nonneg_or_nonpos cs g hg).1 with hp | hn
        · exact ⟨g, fun _ => ⟨⟨hg, hp⟩, hga, hall⟩⟩
        · refine ⟨-g, fun _ => ⟨negOfNonpos hg hn, ?_, fun b hb hne => ?_⟩⟩
          · simpa only [map_neg, LinearMap.neg_apply, neg_ne_zero] using hga
          · simp only [map_neg, LinearMap.neg_apply, hall b hb hne, neg_zero]
      · exact ⟨0, fun h => (ha h).elim⟩
    choose g hg using h
    exact ⟨g, hg⟩
  have wall_cone {C D F : Finset (Label B m)} {g : Label B m → B →₀ ℝ}
      (hC : IsCluster χ positivePart C) (hwall : Walls C D g) (hs : F ⊆ C) (hd : D ⊆ F)
      (hpair : ∀ r ∈ F9.positiveRoots cs, Perp (vectors F) r → ∀ a ∈ C, 0 ≤ pair M r (value a)) :
      Cone F C g := by
    intro r hr hperp
    let v (a : Label B m) := pair M r (value a) / pair M (g a) (value a)
    let s := ∑ a ∈ C \ F, v a • g a
    have wall (a : Label B m) (ha : a ∈ C \ F) := hwall a (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp ha).1, fun hn => (Finset.mem_sdiff.mp ha).2 (hd hn)⟩)
    refine ⟨v, fun a ha => div_nonneg (hpair r hr hperp a (Finset.mem_sdiff.mp ha).1)
      (wall a ha).2.1.le, ?_⟩
    change r = s
    have horth : Perp (vectors C) (r - s) := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := (vector_mem C b).mp hb
      have hsum : pair M s (value a) = ∑ i ∈ C \ F, v i * pair M (g i) (value a) := by
        simp only [s, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hsum]
      by_cases hf : a ∈ F
      · rw [hperp _ ((vector_mem F _).mpr ⟨a, hf, rfl⟩)]
        symm
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [(wall i hi).2.2 a ha (fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ hf)), mul_zero]
      · have hai : a ∈ C \ F := Finset.mem_sdiff.mpr ⟨ha, hf⟩
        rw [Finset.sum_eq_single_of_mem a hai (fun i hi hne => by
          rw [(wall i hi).2.2 a ha (Ne.symm hne), mul_zero])]
        exact (div_mul_cancel₀ _ (ne_of_gt (wall a hai).2.1)).symm
    have hself := orth_span horth
      (show r - s ∈ Submodule.span ℝ (↑(vectors C) : Set (B →₀ ℝ)) by rw [vectors_span hC]; trivial)
    by_contra hn
    exact (ne_of_gt (F9.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hn))) hself
  have residual_generators (F : Finset (Label B m)) :
      ∃ (S : Finset B) (s : B → B →₀ ℝ),
        (∀ i ∈ S, s i ∈ F9.positiveRoots cs ∧ Perp (vectors F) (s i)) ∧
        ∀ r ∈ F9.positiveRoots cs, Perp (vectors F) r →
          ∃ c : B → ℝ, (∀ i ∈ S, 0 ≤ c i) ∧ r = ∑ i ∈ S, c i • s i := by
    obtain ⟨e, x₀, hx, he, hor, hgen⟩ := adapted_chamber (vectors F)
    let S := (Finset.univ : Finset B).filter (fun i => pair M (α i) (act cs e x₀) = 0)
    let s (i : B) := act cs e⁻¹ (α i)
    refine ⟨S, s, ?_, ?_⟩
    · intro i hi
      have hr : s i ∈ F9.roots cs := ⟨e⁻¹, i, rfl⟩
      have hes : act cs e (s i) = α i :=
        F9.Glue.geometricRepresentation_apply_inv_apply cs e (α i)
      have hzero : pair M (s i) x₀ = 0 := by
        rw [← F9.Glue.geometricForm_geometricRepresentation cs e, hes]
        exact (Finset.mem_filter.mp hi).2
      have hperp := hgen _ hr hzero
      refine ⟨⟨hr, ?_⟩, hperp⟩
      rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with hp | hn
      · exact hp
      · exfalso
        have hh := (hor (-(s i)) (negOfNonpos hr hn) (perp_neg hperp)).2
        rw [map_neg, hes] at hh
        exact F8.Inv.not_isNonneg_neg_simpleRoot i hh
    · intro r hr hperp
      let b := act cs e r
      have hb : b ∈ F9.positiveRoots cs := hor r hr hperp
      have hz : pair M b (act cs e x₀) = 0 :=
        (F9.Glue.geometricForm_geometricRepresentation cs e r x₀).trans (orth_span hperp hx)
      have hsum : ∑ i, b i * pair M (α i) (act cs e x₀) = 0 := by
        rw [← pair_expand_left, hz]
      have nonneg (i : B) : 0 ≤ b i * pair M (α i) (act cs e x₀) :=
        mul_nonneg (hb.2 i) (he i)
      have hout (i : B) (hi : i ∉ S) : b i = 0 := by
        have hle := Finset.single_le_sum
          (f := fun j => b j * pair M (α j) (act cs e x₀))
          (fun j _ => nonneg j) (Finset.mem_univ i)
        rw [hsum] at hle
        rcases mul_eq_zero.mp (le_antisymm hle (nonneg i)) with h | h
        · exact h
        · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
      refine ⟨fun i => b i, fun i _ => hb.2 i, ?_⟩
      have hrestrict : (∑ i ∈ S, b i • α i) = b := by
        calc
          _ = ∑ i, b i • α i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hout i hi, zero_smul])
          _ = b := simple_expansion b
      calc
        r = act cs e⁻¹ b := (F9.Glue.geometricRepresentation_inv_apply_apply cs e r).symm
        _ = act cs e⁻¹ (∑ i ∈ S, b i • α i) := congrArg (fun y => act cs e⁻¹ y) hrestrict.symm
        _ = ∑ i ∈ S, b i • s i := by simp only [s, map_sum, map_smul]
  choose residualIndex residualRoot hResidual using residual_generators
  have from_residual {F C : Finset (Label B m)}
      (h : ∀ i ∈ residualIndex F, ∀ a ∈ C \ F, 0 ≤ pair M (residualRoot F i) (value a)) :
      ∀ r ∈ F9.positiveRoots cs, Perp (vectors F) r → ∀ a ∈ C, 0 ≤ pair M r (value a) := by
    intro r hr hp a ha
    by_cases haf : a ∈ F
    · exact (hp _ ((vector_mem F _).mpr ⟨a, haf, rfl⟩)).symm ▸ le_rfl
    · obtain ⟨c, hc, he⟩ := (hResidual F).2 r hr hp
      rw [he, map_sum, LinearMap.sum_apply]
      refine Finset.sum_nonneg (fun i hi => ?_)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (hc i hi) (h i hi a (Finset.mem_sdiff.mpr ⟨ha, haf⟩))
  let emit (a : Label B m) := if positivePart then half χ a else a
  have emit_bij : Set.BijOn emit {a | IsLabel cs a} {a | IsLabel cs a} := by
    cases positivePart
    · exact Set.bijOn_id _
    · exact half_label_bijOn χ m
  have emit_eq (F : Finset (Label B m)) : y F = F.image emit := by
    cases positivePart <;> simp [y, frameLabels, emit]
  let Admitted (a : Label B m) :=
    ∃ b, IsLabel cs b ∧ (positivePart = true → IsPositiveLabel b) ∧ emit b = a
  have cluster_admitted {C : Finset (Label B m)} (hC : IsCluster χ positivePart C)
      {a : Label B m} (ha : a ∈ y C) : Admitted a := by
    rw [emit_eq] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b, hC.1.1.1 _ hb, fun h => hC.1.2 h _ hb, rfl⟩
  have recover_framed (T : Finset (Label B m)) (hT : LabelFace ψ T)
      (hc : T.card = Fintype.card B) (hg : ∀ a ∈ T, Admitted a) :
      ∃ C, IsCluster χ positivePart C ∧ y C = T := by
    cases positivePart
    · exact ⟨T, (cluster_iff _ _).mpr ⟨⟨hT, fun he => Bool.noConfusion he⟩, hc⟩, rfl⟩
    · obtain ⟨C, hC, he⟩ := (label_face_half_bijOn χ (m := m)).surjOn hT
      have he' : y C = T := he
      have hcp : Positive C := by
        intro a ha
        have ha' : emit a ∈ T := by
          rw [← he', emit_eq]
          exact Finset.mem_image_of_mem _ ha
        obtain ⟨b, hb, hp, heq⟩ := hg _ ha'
        exact ((emit_bij.injOn hb (hC.1 _ ha) heq) ▸ hp rfl)
      have hcard : C.card = Fintype.card B := (half_card χ hC).symm.trans
        ((congrArg Finset.card he').trans hc)
      exact ⟨C, (cluster_iff _ _).mpr ⟨⟨hC, fun _ => hcp⟩, hcard⟩, he'⟩
  have admitted_lower (h : PositiveSlices) {i : B} {a b : Label B m}
      (ha : Admitted a) (hb : IsLabel cs b)
      (hai : inComponent (M := M) i a) (hbi : inComponent (M := M) i b)
      (hlt : priority ψ b < priority ψ a) : Admitted b := by
    cases positivePart
    · exact ⟨b, hb, fun hf => Bool.noConfusion hf, rfl⟩
    · obtain ⟨u, hu, hup, rfl⟩ := ha
      have hui : inComponent (M := M) i u := (component_half_iff χ hu).mp hai
      have hPos : 0 < priority χ u := by
        refine Nat.pos_of_ne_zero (fun he => ?_)
        obtain ⟨j, rfl, _⟩ := (priority_zero h χ u).mp he
        exact hup rfl
      have hstep := priority_step h χ hu hPos
      have htop := positive_position_bound h χ hu (hup rfl) hui
      rw [← priority_at χ hu hui] at htop
      change priority (exchange χ) b < priority (exchange χ) (half χ u) at hlt
      obtain ⟨v, hv, rfl⟩ := (half_label_bijOn χ m).surjOn hb
      have hvi : inComponent (M := M) i v := (component_half_iff χ hv).mp hbi
      refine ⟨v, hv, fun _ => ?_, rfl⟩
      cases v with
      | inr _ => trivial
      | inl j =>
        exfalso
        cases hj : χ.colour j
        · have hval : priority χ (.inl j : Label B m) = (m + 1) * componentCoxeterNumber χ i + 1 := by
            rw [priority_at χ hv hvi, position, ite_eq_right (by simp [hj])]
          have hvpos : 0 < priority χ (.inl j : Label B m) := by rw [hval]; omega
          have hvs := priority_step h χ hv hvpos
          rw [hval] at hvs
          omega
        · have hval : priority (exchange χ) (half χ (.inl j : Label B m)) =
              (m + 1) * componentCoxeterNumber χ i + 1 := by
            rw [priority_at (exchange χ) hb hbi, half_neg_second χ hj, position,
              ite_eq_right (by simp [exchange, hj]), number_exchange]
          omega
  have current_local (h : PositiveSlices) {C F : Finset (Label B m)}
      (hC : IsCluster χ positivePart C) (hFC : F ⊆ C)
      (hridge : ∀ a ∈ C \ F, Least (C.erase a) C) :
      NoSmaller priority ψ (y C) (y F) := by
    intro a ha b hb halt
    obtain ⟨haC, haF⟩ := Finset.mem_sdiff.mp ha
    have hvb := halt.1 _ (Finset.mem_insert_self _ _)
    have hva := (framed_full hC).1.1 _ haC
    have hn := alternate_incompatible ψ (framed_full hC).1 (framed_full hC).2 haC hb halt
    let i := anchor a hva
    have hai := hAnchor a hva
    have hbi : inComponent (M := M) i b := by
      by_contra hh
      exact hn (compatible_outside ψ hai hvb hh)
    by_contra hnot
    have hlt := Nat.lt_of_not_ge hnot
    have hbA := admitted_lower h (cluster_admitted hC haC) hvb hai hbi hlt
    let D' := insert b ((y C).erase a)
    have hd : D'.card = Fintype.card B := by
      have hb' : b ∉ (y C).erase a := fun h => hb (Finset.erase_subset _ _ h)
      change (insert b ((y C).erase a)).card = _
      rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem haC]
      have h := (framed_full hC).2
      have hp := Finset.card_pos.mpr ⟨a, haC⟩
      omega
    have had (d : Label B m) (hh : d ∈ D') : Admitted d := by
      rcases Finset.mem_insert.mp hh with he | he
      · exact he.symm ▸ hbA
      · exact cluster_admitted hC (Finset.erase_subset _ _ he)
    obtain ⟨D, hD, hDy⟩ := recover_framed D' halt hd had
    have hne : y D ≠ y C := fun h => hb (h ▸ (hDy.symm ▸ Finset.mem_insert_self b ((y C).erase a)))
    have hcmp : clusters.lt (y D) (y C) := by
      apply hclusters D C hD hC hne
      change ∀ i, componentList labels i (y D) M = componentList labels i (y C) M ∨
        List.Lex labels.lt (componentList labels i (y D) M) (componentList labels i (y C) M)
      rw [hDy]
      exact replacement_lists ψ labels hlabels (framed_full hC).1 (framed_full hC).2 haC hb halt hlt
    have haC' : a ∈ C.image emit := (emit_eq C) ▸ haC
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp haC'
    have hnotF : a₀ ∉ F := fun h => haF ((emit_eq F).symm ▸ Finset.mem_image_of_mem _ h)
    have hsub : C.erase a₀ ⊆ D := by
      intro d hd
      obtain ⟨hne', hdC⟩ := Finset.mem_erase.mp hd
      have hvd := hC.1.1.1 _ hdC
      have he : emit d ∈ D.image emit := by
        rw [← emit_eq D, hDy]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun he => hne' (emit_bij.injOn hvd (hC.1.1.1 _ ha₀) he),
            (emit_eq C).symm ▸ Finset.mem_image_of_mem _ hdC⟩)
      obtain ⟨e, hE, heq⟩ := Finset.mem_image.mp he
      exact (emit_bij.injOn (hD.1.1.1 _ hE) hvd heq) ▸ hE
    exact hridge a₀ (Finset.mem_sdiff.mpr ⟨ha₀, hnotF⟩) D hD hsub hcmp
  have current_winner {C F : Finset (Label B m)} (hC : IsCluster χ positivePart C)
      (hFC : F ⊆ C) (hfirst : FirstBy priority ψ (y C) (y F)) : Least F C := by
    intro D hD hFD hnot
    have hne : y C ≠ y D := fun he =>
      (@lt_irrefl _ clusters.toPreorder (y C)) (he.symm ▸ hnot)
    have hcmp : clusters.lt (y C) (y D) := by
      apply hclusters C D hC hD hne
      intro i
      by_cases he : inside i (y C) = inside i (y D)
      · left
        change (letI := labels; (inside i (y C)).sort) = (letI := labels; (inside i (y D)).sort)
        rw [he]
      · right
        let E := splice i (y C) (y D)
        have hn : E ≠ y C := by
          intro hh
          apply he
          ext a
          by_cases ha : inComponent (M := M) i a
          · have hp := (splice_mem i (y C) (y D) a)
            rw [show splice i (y C) (y D) = y C from hh, ite_eq_left ha] at hp
            simpa [inside, ha] using hp
          · simp [inside, ha]
        have h₁ : y F ⊆ y C := by
          rw [emit_eq, emit_eq]
          exact Finset.image_subset_image hFC
        have h₂ : y F ⊆ y D := by
          rw [emit_eq, emit_eq]
          exact Finset.image_subset_image hFD
        exact earlier_in_component ψ (framed_full hC).1 (framed_full hC).2
          (framed_full hD).1 (framed_full hD).2 i labels hlabels
          (hfirst E (splice_face ψ i (framed_full hC).1 (framed_full hD).1)
            (splice_card ψ i (framed_full hC).1 (framed_full hC).2
              (framed_full hD).1 (framed_full hD).2) (splice_keeps i h₁ h₂) hn)
    exact (@lt_asymm _ clusters.toPreorder _ _ hcmp) hnot
  suffices local_cluster :
      ∀ C, IsCluster χ positivePart C → ∀ F ⊆ C,
        (∀ a ∈ C \ F, Least (C.erase a) C) →
        Least F C ∧ ∀ i ∈ residualIndex F, ∀ a ∈ C \ F,
          0 ≤ pair M (residualRoot F i) (value a) by
    have first_clusters (C : Finset (Label B m)) (hC : IsCluster χ positivePart C) :
        ∃ (D : Finset (Label B m)) (g : Label B m → B →₀ ℝ),
          D ⊆ C ∧ Walls C D g ∧ ∀ F ⊆ C, (Least F C ↔ D ⊆ F) ∧ (D ⊆ F → Cone F C g) := by
      let D := C.filter (fun a => ¬ Least (C.erase a) C)
      have hD : D ⊆ C := Finset.filter_subset _ _
      have from_subset (F : Finset (Label B m)) (hFC : F ⊆ C) (hd : D ⊆ F) :
          Least F C ∧ ∀ r ∈ F9.positiveRoots cs, Perp (vectors F) r →
            ∀ a ∈ C, 0 ≤ pair M r (value a) := by
        obtain ⟨hL, hR⟩ := local_cluster C hC F hFC (fun a ha => by
          by_contra hn
          exact (Finset.mem_sdiff.mp ha).2 (hd (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hn⟩)))
        exact ⟨hL, from_residual hR⟩
      obtain ⟨g, hg⟩ := positive_separators hC
      have hw : Walls C D g := by
        intro a ha
        obtain ⟨hac, had⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hp, hn, ho⟩ := hg a hac
        have hperp : Perp (vectors D) (g a) := by
          intro b hb
          obtain ⟨i, hi, rfl⟩ := (vector_mem D b).mp hb
          exact ho i (hD hi) (fun e => had (e ▸ hi))
        refine ⟨hp, lt_of_le_of_ne ?_ (Ne.symm hn), ho⟩
        exact (from_subset D hD (fun _ h => h)).2 _ hp hperp a hac
      refine ⟨D, g, hD, hw, fun F hFC => ⟨?_, ?_⟩⟩
      · refine ⟨fun h a ha => ?_, fun hd => (from_subset F hFC hd).1⟩
        obtain ⟨hac, hn⟩ := Finset.mem_filter.mp ha
        by_contra haf
        exact hn (fun E hE hs => h E hE (fun i hi => hs (Finset.mem_erase.mpr
          ⟨fun e => haf (e ▸ hi), hFC hi⟩)))
      · intro hd
        exact wall_cone hC hw hFC hd (from_subset F hFC hd).2
    constructor
    · refine { empty := emptyK, closed := closedK, pureDimension := pureK
               irreflexive := irreflK, transitive := transK, total := totalK, covered := coveredK
               intervals := ?_ }
      intro Q hQ
      obtain ⟨C, w, hC, rfl⟩ := facet_repr _ _ hQ
      obtain ⟨D, g, hD, hwall, hcluster⟩ := first_clusters C hC
      let R := C.filter (fun a => a ∈ D ∨ act cs (x w) (g a) ∉ F9.positiveRoots cs)
      refine ⟨pointFace χ R w, point_inc.mpr ⟨Finset.filter_subset _ _, fun _ _ => rfl⟩,
        fun T hT => ?_⟩
      let F := T.image Prod.fst
      have hTf : T = pointFace χ F w := point_subface hT
      have hFC := (point_inc.mp (hTf ▸ hT)).1
      rw [hTf, first_split hC hFC, (hcluster F hFC).1]
      have hp : pointFace χ R w ⊆ pointFace χ F w ↔ R ⊆ F :=
        ⟨fun h => (point_inc.mp h).1, fun h => point_inc.mpr ⟨h, fun _ _ => rfl⟩⟩
      rw [hp]
      constructor
      · rintro ⟨hd, hor⟩ a ha
        obtain ⟨hac, had | han⟩ := Finset.mem_filter.mp ha
        · exact hd had
        · by_contra hnot
          exact han ((sign_test hwall hFC hd ((hcluster F hFC).2 hd) w).mp hor a
            (Finset.mem_sdiff.mpr ⟨hac, hnot⟩))
      · intro hsub
        have hd : D ⊆ F := fun a ha => hsub (Finset.mem_filter.mpr ⟨hD ha, Or.inl ha⟩)
        refine ⟨hd, (sign_test hwall hFC hd ((hcluster F hFC).2 hd) w).mpr ?_⟩
        intro a ha
        by_contra hn
        exact (Finset.mem_sdiff.mp ha).2 (hsub (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, Or.inr hn⟩))
    · intro Q hQ R hR p hp hnot
      obtain ⟨C, w, hC, rfl⟩ := facet_repr _ _ hQ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨D, g, hD, hwall, hcluster⟩ := first_clusters C hC
      let F := C.erase a
      have hFC : F ⊆ C := Finset.erase_subset _ _
      have hpf : pointFace χ F w ⊆ pointFace χ C w := point_inc.mpr ⟨hFC, fun _ _ => rfl⟩
      have hridgesub : R ⊆ pointFace χ F w := by
        intro q hq
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hR.1 hq)
        refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨?_, hb⟩)
        exact fun e => hnot (e ▸ hq)
      have hh := (first_split (w := w) hC hFC).mp ((hR.2 _ hpf).mpr hridgesub)
      have hd := (hcluster F hFC).1.mp hh.1
      have haf : a ∉ F := Finset.notMem_erase _ _
      have haw := hwall a (Finset.mem_sdiff.mpr ⟨ha, fun hh => haf (hd hh)⟩)
      obtain ⟨hpos, hperp⟩ := wall_perp hwall hFC hd (Finset.mem_sdiff.mpr ⟨ha, haf⟩)
      refine ⟨act cs (x w) (g a), hh.2 _ hpos hperp, ?_, ?_⟩
      · rw [vector_frame hC w a ha, F9.Glue.geometricForm_geometricRepresentation]
        exact haw.2.1
      · intro q hq hne
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
        rw [vector_frame hC w b hb, F9.Glue.geometricForm_geometricRepresentation]
        exact haw.2.2 b hb (fun h => hne (by rw [h]))
  suffices hSlices : PositiveSlices by
    intro C hC F hFC hridge
    have hFC' : y F ⊆ y C := by
      rw [emit_eq, emit_eq]
      exact Finset.image_subset_image hFC
    obtain ⟨hfirst, hpair⟩ := first_cluster_by_rank priority (priority_zero hSlices)
      (fun τ a ha hp => priority_step hSlices τ ha hp)
      (fun τ a b ha hb ho _ hf => priority_wrap hSlices τ ha hb ho hf)
      ψ (y C) (y F) (framed_full hC).1 (framed_full hC).2 hFC'
      (current_local hSlices hC hFC hridge)
    refine ⟨current_winner hC hFC hfirst, fun i hi a ha => ?_⟩
    obtain ⟨hr, ho⟩ := (hResidual F).1 i hi
    have ham := (emit_eq C).symm ▸ Finset.mem_image_of_mem emit (Finset.mem_sdiff.mp ha).1
    exact hpair _ hr ho _ ham
  suffices hPos : ∀ τ i t r, SliceAt τ i t r → r ∈ F9.positiveRoots cs from
    ⟨tracks_covered hPos, hPos⟩
  rintro τ i t _ ⟨ht, hh, j, hj, hcol, rfl⟩
  have htime : t - 1 + 1 = t := Nat.sub_add_cancel ht
  exact bipartite_prefix_positive (t - 1) τ i (by omega) j hj (by rw [htime, hcol])

/-- Remark 2.5 and Theorem 6.2, including products of finite Coxeter systems. -/
theorem printedStatements : PrintedStatements.{u, v} := by
  apply printedStatements_of_lengthLexInputs
  intro B W _ _ _ M cs χ m
  exact (lengthLex_setup cs χ m).2

/-- Theorem 6.2 in both frames, for any finite Coxeter system. -/
theorem prescribed62 (χ : F9.Bicolouring cs) (m : ℕ) : PrescribedStatement χ m :=
  (printedStatements cs χ m).2

/-- In particular, no orders have to be supplied to obtain a translated
length–LEX shelling and a full-dimensional shelling of the costar. -/
theorem prescribed62_exists (χ : F9.Bicolouring cs) (m : ℕ) (positivePart : Bool) :
    ∃ (labels : LinearOrder (Label B m)) (sheets : LinearOrder W)
      (clusters : LinearOrder (Finset (Label B m))),
      IsLabelOrder (frame χ positivePart) labels ∧ IsSheetOrder cs sheets ∧
      IsClusterOrder χ positivePart labels clusters ∧
      let K := parking χ positivePart m
      let d : ℤ := (Fintype.card B : ℤ) - 1
      Shelling K (lengthLex χ positivePart sheets clusters) d ∧
      ∀ σ ∈ K, σ.Nonempty →
        (∃ ρ : W, Shelling K (translatedLengthLex χ positivePart sheets clusters ρ) d ∧
          ∀ Q, IsFacet K Q → σ ⊆ Q →
            ∃ R, IsRestriction K (translatedLengthLex χ positivePart sheets clusters ρ) Q R ∧
              σ ⊆ R) ∧
        PureOfDimension (Costar K σ) d ∧ (∃ before, Shelling (Costar K σ) before d) := by
  obtain ⟨orders, base⟩ := lengthLex_setup cs χ m
  obtain ⟨labels, sheets, clusters, hl, hs, hc⟩ := orders positivePart
  exact ⟨labels, sheets, clusters, hl, hs, hc,
    (base positivePart labels sheets clusters hl hs hc).1,
    prescribed62 χ m positivePart labels sheets clusters hl hs hc⟩

end

end ParkingShelling
