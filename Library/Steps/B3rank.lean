/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.B3rank.Part1
public import Library.Base001.Bridge
public import Library.Base001.Chain
public import Library.Base001.Rows
public import Library.Base011.Iso
public import Library.Base011.Main
public import Library.Base013.Para
public import Library.Base015.Deg0
public import Library.Base016.Glue
public import Library.Base002.JoinChain
public import Library.Base002.JoinLinks
public import Library.Base037.Glue
public import Library.Base004.RelChain
public import Library.Base048.XApi
public import Library.Base005.Cone
public import Library.Base064.MainOpt
public import Library.Steps.P1r25h
public import Library.Steps.P1s9iii
public import Library.Steps.P4t22h
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true
section

noncomputable section
namespace B3Deletion.Parking
open F1 Module Parabolic
open scoped Classical Kronecker
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] {χ : F9.Bicolouring cs}
  {R C H T I J : Type} {D : Matrix R C ℤ} {E : Matrix H T ℤ}

def units (R : Type) : Matrix R (Option R) ℤ :=
  Matrix.of fun i j ↦ match j with
    | none => 1
    | some k => if i = k then 1 else 0

structure SignedProjection (χ : F9.Bicolouring cs) {R C : Type} (D : Matrix R C ℤ) where
  signs : R → ℤ
  square : ∀ i, signs i * signs i = 1
  realization : Projection χ (signRows signs D)

namespace SignedProjection

def tensor {K L : Set B} (h : Split M K L)
    (A : SignedProjection (col χ K) D) (P : SignedProjection (col χ L) E) :
    SignedProjection χ (D ⊗ₖ E) where
  signs i := A.signs i.1 * P.signs i.2
  square i := by rw [mul_mul_mul_comm, A.square, P.square, one_mul]
  realization := by
    rw [← signRows_tensor]
    exact Projection.tensor h A.realization P.realization

variable (χ : F9.Bicolouring cs) {d : ℕ} [Fintype J]

def unitColumns (hd : Fintype.card B = d + 1) (b : FacetBasis (complex χ) d J)
    (r : R ↪ J) (t : faces (complex χ) d)
    (h : ∀ i, b.basis.equivFun (facetEval _ _ t) (r i) = 1 ∨
      b.basis.equivFun (facetEval _ _ t) (r i) = -1) :
    SignedProjection χ (units R) := by
  let s (i : R) := b.basis.equivFun (facetEval _ _ t) (r i)
  let f : Option R → faces (complex χ) d
    | none => t
    | some i => b.face (r i)
  let neg : Option R → Bool
    | none => false
    | some i => decide (s i = -1)
  have he : facetMatrix b r f neg = signRows s (units R) := by
    ext i j
    cases j with
    | none => simp [facetMatrix, signRows, units, f, neg, s]
    | some j =>
      by_cases hij : i = j
      · subst j
        rcases (show s i = 1 ∨ s i = -1 from h i) with hp | hm <;>
          simp [facetMatrix, signRows, units, f, neg, ← b.basis_eq,
            *]
      · simp [facetMatrix, signRows, units, f, neg, ← b.basis_eq,
          hij, r.injective.ne hij]
  refine ⟨s, fun i ↦ ?_, ?_⟩
  · rcases (show s i = 1 ∨ s i = -1 from h i) with hp | hm <;> simp [*]
  · rw [← he]
    exact Projection.leaf χ hd b r f neg

def ofRelation (hd : Fintype.card B = d + 1) (b : FacetBasis (complex χ) d J)
    (r : R ↪ J) (t : faces (complex χ) d) (coeff : J → ℤ)
    (he : facetEval _ _ t = ∑ j, coeff j • b.basis j)
    (h : ∀ i, coeff (r i) = 1 ∨ coeff (r i) = -1) :
    SignedProjection χ (units R) := by
  refine unitColumns χ hd b r t (fun i ↦ ?_)
  have hcoord : b.basis.equivFun (facetEval _ _ t) (r i) = coeff (r i) := by
    rw [he]
    simp [map_sum, Finset.sum_apply, Finsupp.single_apply]
  rw [hcoord]
  exact h i

variable [Fintype I] [DecidableEq I]

theorem completeSigned (hd : Fintype.card B = d + 1) (S : Finset B) (hn : S.Nonempty)
    (A : SignedProjection (col χ (retained S)) D)
    (rows : I ↪ R) (cols : I ↪ C) (hD : (D.submatrix rows cols).det ≠ 0) :
    ∃ T, GivesDeletion (complex χ) T d (D.submatrix rows cols) := by
  obtain ⟨hnz, ⟨e⟩⟩ := signQuotient (A.signs ∘ rows) (fun i ↦ A.square (rows i)) _ hD
  obtain ⟨T, _, hs, hc, hf, ⟨v⟩, hv⟩ := fullCompletion χ hd S hn A.realization rows cols hnz
  exact ⟨T, hs, hc, hf, ⟨v.trans e⟩, hv⟩

end SignedProjection
end B3Deletion.Parking
end
end

section

noncomputable section
namespace B3Deletion.Parking
open F1 ParkingShelling Parabolic
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs)
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation

def simpleLabel (i : B) : Bool → Label B 0
  | false => .inl i
  | true => .inr (F9.simpleRoot i, 0)

omit [Fintype B] [Finite W] in
theorem validSimple (cs : CoxeterSystem M W) (i : B) (a : Bool) :
    IsLabel cs (simpleLabel i a) := by
  cases a
  · trivial
  · exact ⟨F9.Glue.simpleRoot_mem_roots cs i, fun j ↦ by
      simp [F9.simpleRoot, Finsupp.single_apply]; split <;> simp⟩

theorem weight_moves (i : B) (a : Bool) :
    ρ cs (cs.simple i) (lambda χ (simpleLabel i a)) ≠ lambda χ (simpleLabel i a) := by
  rw [lambda, F9.Glue.geometricRepresentation_simple_apply, pair_lambda]
  intro he
  have h1 := sub_eq_self.mp he
  have hx : root (simpleLabel i a) i ≠ 0 := by
    cases a <;> simp [simpleLabel, root, F9.Glue.simpleRoot_apply_self]
  have hs : colourSign χ i ≠ 0 := by unfold colourSign; split <;> norm_num
  exact (smul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    (div_ne_zero (mul_ne_zero hs hx) (by norm_num))) (F9.Glue.simpleRoot_ne_zero i)) h1

theorem simple_point (i : B) (a : Bool) (w : W) :
    {sheet χ w (simpleLabel i a)} ∈ parking χ false 0 := by
  refine ⟨{simpleLabel i a}, w, ?_, by simp, by rw [← sheet_map, Finset.map_singleton]⟩
  simp [LabelFace, validSimple]

def simpleVertex (i : B) (a : Bool) (w : W) : Vertex χ :=
  ⟨sheet χ w (simpleLabel i a), _, simple_point χ i a w, Finset.mem_singleton_self _⟩

def simpleFace (i : B) (a : Bool) (w : W) : faces (complex χ) 0 :=
  ⟨{simpleVertex χ i a w}, (Bridge.mem_faces' _ _ _).mpr ⟨by
    apply (finiteModel_mem _ _ _).mpr
    rw [Finset.map_singleton]
    exact simple_point χ i a w, by simp⟩⟩

def fourPoints (i : B) : Bool × Bool ↪ faces (complex χ) 0 where
  toFun p := simpleFace χ i p.1 (if p.2 then cs.simple i else 1)
  inj' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ he
    have hv : simpleVertex χ i a (if b then cs.simple i else 1) =
        simpleVertex χ i c (if d then cs.simple i else 1) :=
      Finset.singleton_inj.mp (congrArg Subtype.val he)
    have ha : simpleLabel i a = simpleLabel i c :=
      congrArg (fun v : Vertex χ ↦ v.point.1) hv
    have hac : a = c := by
      cases a <;> cases c <;> simp [simpleLabel] at ha ⊢
    subst c
    have hw : ρ cs (if b then cs.simple i else 1) (lambda χ (simpleLabel i a)) =
        ρ cs (if d then cs.simple i else 1) (lambda χ (simpleLabel i a)) :=
      congrArg (fun v : Vertex χ ↦ v.point.2) hv
    cases b <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte,
      F9.Glue.geometricRepresentation_one_apply] at hw
    · rfl
    · exact False.elim (weight_moves χ i a hw.symm)
    · exact False.elim (weight_moves χ i a hw)
    · rfl

theorem rankOne (h : Fintype.card B = 1) {q : ℕ} (hq : q ≤ 3) :
    Nonempty (SignedProjection χ (units (Fin q))) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
  have hc := Fintype.card_le_of_embedding (fourPoints χ i)
  have hq' : Fintype.card (Fin (q + 1)) ≤ Fintype.card (faces (complex χ) 0) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at *
    omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hq'
  let t := a 0
  let r : Fin q ↪ Others t :=
    ⟨fun j ↦ ⟨a j.succ, fun he ↦ Fin.succ_ne_zero j (a.injective he)⟩,
      fun _ _ he ↦ Fin.succ_injective _ (a.injective (congrArg Subtype.val he))⟩
  exact ⟨SignedProjection.unitColumns χ (d := 0) h (zeroBasis (isComplex χ) t) r t
    (fun j ↦ Or.inr (omitted_coefficient (isComplex χ) t (r j)))⟩

end B3Deletion.Parking
end
end

section

noncomputable section
namespace B3Deletion.Parking
open F1 ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs)

omit [Finite W] in
theorem oneGenerator (cs : CoxeterSystem M W) (h : Fintype.card B = 1) (i : B) (w : W) :
    w = 1 ∨ w = cs.simple i := by
  have hu := Fintype.card_le_one_iff.mp h.le
  induction w using cs.simple_induction with
  | simple j => exact Or.inr (congrArg cs.simple (hu j i))
  | one => exact Or.inl rfl
  | mul x y hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [cs.simple_mul_simple_self]

omit [Finite W] in
theorem rankOneLabels (cs : CoxeterSystem M W) (h : Fintype.card B = 1) (i : B)
    (a : Label B 0) (ha : IsLabel cs a) : ∃ b, simpleLabel i b = a := by
  have hu := Fintype.card_le_one_iff.mp h.le
  rcases a with j | ⟨v, k⟩
  · exact ⟨false, congrArg Sum.inl (hu i j)⟩
  · change v ∈ F9.positiveRoots cs at ha
    obtain ⟨⟨w, j, rfl⟩, hv⟩ := ha
    have he : j = i := hu j i
    subst j
    have hk : k = 0 := by omega
    subst k
    rcases oneGenerator cs h i w with rfl | rfl
    · exact ⟨true, by rw [F9.Glue.geometricRepresentation_one_apply]; rfl⟩
    · have hneg := hv i
      simp [F9.Glue.geometricRepresentation_simple_simpleRoot, F9.Glue.simpleRoot_apply_self] at hneg
      exact (not_le_of_gt zero_lt_one hneg).elim

theorem fourPoints_onto (h : Fintype.card B = 1) (i : B) :
    Function.Surjective (fourPoints χ i) := by
  intro x
  obtain ⟨_, hc⟩ := (Bridge.mem_faces' _ _ _).mp x.property
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show x.val.card = 1 by omega)
  obtain ⟨Q, ⟨g, w, hg, _, rfl⟩, hp⟩ := v.valid
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hp
  obtain ⟨b, rfl⟩ := rankOneLabels cs h i a (hg.1 a ha)
  have he' : simpleVertex χ i b w = v := (embed χ).injective he
  rcases oneGenerator cs h i w with rfl | rfl
  · exact ⟨(b, false), Subtype.ext
      ((congrArg (fun p ↦ ({p} : Finset (Vertex χ))) he').trans hv.symm)⟩
  · exact ⟨(b, true), Subtype.ext
      ((congrArg (fun p ↦ ({p} : Finset (Vertex χ))) he').trans hv.symm)⟩

theorem four_card (h : Fintype.card B = 1) : Fintype.card (faces (complex χ) 0) = 4 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
  let e := Equiv.ofBijective (fourPoints χ i) ⟨(fourPoints χ i).injective, fourPoints_onto χ h i⟩
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]

theorem other_card (h : Fintype.card B = 1) (t : faces (complex χ) 0) :
    Fintype.card (Others t) = 3 := by
  have hc := Fintype.card_subtype_compl (fun x ↦ x = t)
  rw [Fintype.card_subtype_eq, four_card χ h] at hc
  exact hc

end B3Deletion.Parking
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical

theorem single : Single := by
  intro B W iB iW M cs iF χ h
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
  rw [Set.ncard_eq_two]
  refine ⟨{simpleLabel i false},{simpleLabel i true},by simp [simpleLabel],?_⟩
  ext f
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hf
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (hf.2.1.trans h)
    obtain ⟨b,rfl⟩ := rankOneLabels cs h i a (hf.1.1 a (Finset.mem_singleton_self _))
    cases b <;> simp
  · rintro (rfl|rfl) <;>
      exact ⟨by simp [LabelFace,validSimple], by simp [h],Finset.empty_subset _⟩

variable {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : F9.Bicolouring cs) {d : ℕ}

theorem thin : Thin χ := thin_of_single χ single

def pairFace (hd : Fintype.card B = d+1) (D : Cluster χ) (p : Bool × W) :=
  lift χ hd p.2 (if p.1 then D else neg χ)

def weight (D : Cluster χ) (e : ℤ) (p : Bool × W) : ℤ :=
  if p.1 then -(e * sgn χ D.val D.property.1 p.2)
    else sgn χ (neg χ).val (neg χ).property.1 p.2

theorem weight_sq (D : Cluster χ) (e : ℤ) (he : e*e = 1) (p : Bool × W) :
    weight χ D e p * weight χ D e p = 1 := by
  rcases p with ⟨b,w⟩
  cases b
  · exact sgn_sq χ _ _ _
  · simp only [weight,ite_true,neg_mul_neg]
    rw [mul_mul_mul_comm,he,sgn_sq,one_mul]

variable {χ}
namespace Schedule
variable [LinearOrder W] {m : ℕ} (S : Schedule χ d m)

theorem pair_balance (D : Cluster χ) :
    ∃ e : ℤ, e * e = 1 ∧ IsRelation (pairFace χ S.hd D) (weight χ D e) := by
  obtain ⟨e,he,hu⟩ := S.sums (thin χ) (neg χ) D
  refine ⟨e,he,fun x ↦ ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h0 := hu x
  unfold total at h0
  simp only [weight,pairFace,ite_true,Bool.false_eq_true,ite_false,neg_mul,
    mul_assoc,Finset.sum_neg_distrib,← Finset.mul_sum]
  change - (e * (∑ w, read x w D)) + (∑ w, read x w (neg χ)) = 0
  rw [h0,neg_add_cancel]

theorem paired (D : Cluster χ) (hp : Positive D.val) :
    ∃ b : FacetBasis (complex χ) d S.J,
      Nonempty (Circuit b (pairFace χ S.hd D) (false,1)) := by
  obtain ⟨r,hr,hn⟩ := S.two_roots (thin χ) D hp
  obtain ⟨b,hb⟩ := S.prefix_basis (thin χ) r
  have choices (i : {p : Bool × W // p ≠ (false,1)}) :
      ∃ j : S.J, S.w j = i.val.2 ∧ r.pick j = (if i.val.1 then D else neg χ) := by
    rcases i with ⟨⟨b,w⟩,hi⟩
    cases b
    · exact hn w (fun h ↦ hi (Prod.ext rfl h))
    · exact hr w
  choose k hw hk using choices
  have neq : D ≠ neg χ := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by have := S.hd; omega)
    intro h
    exact hp (.inl i) (by rw [h]; exact neg_has χ i)
  have hinj : Function.Injective k := by
    intro i j he
    have h₁ : i.val.2 = j.val.2 := by rw [← hw,← hw,he]
    have h₂ := (hk i).symm.trans ((congrArg r.pick he).trans (hk j))
    apply Subtype.ext
    refine Prod.ext ?_ h₁
    cases hi : i.val.1 <;> cases hj : j.val.1 <;> simp_all only
      [ite_true,Bool.false_eq_true,ite_false,neq.symm]
  obtain ⟨e,he,hu⟩ := S.pair_balance D
  refine ⟨b, ⟨⟨⟨k,hinj⟩,?_,weight χ D e,weight_sq χ D e he,hu⟩⟩⟩
  intro i
  change b.face (k i) = _
  rw [hb,Roots.selected,hw,hk]
  rfl
end Schedule

variable (χ)

theorem two_clusters (hd : Fintype.card B = d+1) (D : Cluster χ) (hp : Positive D.val) :
    ∃ J : Type, Finite J ∧ ∃ b : FacetBasis (complex χ) d J,
      Nonempty (Circuit b (pairFace χ hd D) (false,1)) := by
  obtain ⟨o,m,⟨S⟩⟩ := scheduled χ hd
  let : LinearOrder W := o
  exact ⟨S.J,inferInstance,S.paired D hp⟩

theorem sole_relation (hd : Fintype.card B = d+1) (D : Cluster χ) (hp : Positive D.val) :
    ∃ c, IsRelation (pairFace χ hd D) c ∧ (∀ i, c i * c i = 1) ∧
      ∀ a, IsRelation (pairFace χ hd D) a → ∃ n : ℤ, ∀ i, a i = n * c i := by
  obtain ⟨J,hJ,b,⟨C⟩⟩ := two_clusters χ hd D hp
  let : Fintype J := Fintype.ofFinite _
  exact ⟨C.c,C.relation,C.unit,fun _ h ↦ C.unique h⟩

theorem every_omission (hd : Fintype.card B = d+1) (D : Cluster χ) (hp : Positive D.val)
    (o : Bool × W) :
    ∃ J : Type, Finite J ∧ ∃ b : FacetBasis (complex χ) d J,
      ∀ i, i ≠ o → ∃ j, b.face j = pairFace χ hd D i := by
  obtain ⟨J,hJ,b,⟨C⟩⟩ := two_clusters χ hd D hp
  let : Fintype J := Fintype.ofFinite _
  exact ⟨J,hJ,C.omitAny o⟩

theorem all_ones (hd : Fintype.card B = d+1) {q : ℕ} (hq : q ≤ 2 * Fintype.card W - 1) :
    Nonempty (SignedProjection χ (units (Fin q))) := by
  obtain ⟨D,hD⟩ := positive χ
  obtain ⟨J,hJ,b,⟨C⟩⟩ := two_clusters χ hd D hD
  let : Fintype J := Fintype.ofFinite _
  have h : Fintype.card (Fin q) ≤ Fintype.card {i : Bool × W // i ≠ (false,1)} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl (fun i : Bool × W ↦ i = (false,1)),
      Fintype.card_subtype_eq, Fintype.card_prod,Fintype.card_bool]
    exact hq
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨SignedProjection.unitColumns χ hd b (k.trans C.idx) (pairFace χ hd D (false,1)) ?_⟩
  intro i
  exact (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp (C.unitCoord (k i))

theorem perm_ones {t : ℕ} {sys : CoxeterSystem (CoxeterMatrix.A (t+1)) (Equiv.Perm (Fin (t+2)))}
    (ψ : F9.Bicolouring sys) {q : ℕ} (hq : q ≤ 2 * Nat.factorial (t+2) - 1) :
    Nonempty (SignedProjection ψ (units (Fin q))) := by
  apply all_ones ψ (d := t) (Fintype.card_fin _)
  rwa [Fintype.card_perm,Fintype.card_fin]

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
variable {B W R C J : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs} {d : ℕ}

theorem absorb [Fintype J] (b : FacetBasis (complex χ) d J) (r : R ↪ J)
    (D : Matrix R C ℤ) (s : R → ℤ)
    (h : ∀ c, ∃ f : faces (complex χ) d, ∃ u : ℤ, u*u = 1 ∧ ∀ i,
      b.basis.equivFun (facetEval _ _ f) (r i) = u * (s i * D i c)) :
    ∃ f n, facetMatrix b r f n = signRows s D := by
  choose f u hu he using h
  refine ⟨f,fun c ↦ decide (u c = -1),?_⟩
  ext i c
  rcases mul_self_eq_one_iff.mp (hu c) with hp | hp <;>
    simp [facetMatrix,signRows,he,hp]

variable (χ)
theorem binary_readings (hd : Fintype.card B = d+1) (r : R ↪ B)
    (D : Matrix R C ℤ) (hb : ∀ i j, D i j = 0 ∨ D i j = 1) :
    ∃ (J : Type) (_ : Fintype J) (b : FacetBasis (complex χ) d J) (k : R ↪ J)
      (s : R → ℤ), (∀ i, s i * s i = 1) ∧ ∃ f n, facetMatrix b k f n = signRows s D := by
  obtain ⟨o,m,⟨S⟩⟩ := scheduled χ hd
  let : LinearOrder W := o
  obtain ⟨a,⟨K⟩⟩ := S.marking (thin χ)
  obtain ⟨b,he⟩ := S.prefix_basis (thin χ) a
  let s (i : R) := sgn χ (neg χ).val (neg χ).property.1 (cs.simple (r i))
  refine ⟨S.J,inferInstance,b,r.trans K.rows,s,fun i ↦ sgn_sq χ _ _ _,?_⟩
  apply absorb
  intro c
  let T : Finset B := Finset.univ.filter fun x ↦ ∃ i, r i = x ∧ D i c = 1
  obtain ⟨A,hA⟩ := support χ Tᶜ
  obtain ⟨u,hu,hc⟩ := K.identity_column he (thin χ) A
  refine ⟨lift χ hd 1 A,u,hu,fun i ↦ ?_⟩
  have hi : Sum.inl (r i) ∈ A.val ↔ D i c ≠ 1 := by
    rw [hA]
    simp [T,r.injective.eq_iff]
  have hd' : (if Sum.inl (r i) ∈ A.val then (0:ℤ) else 1) = D i c := by
    rcases hb i c with h|h <;> simp [hi,h]
  exact (hc (r i)).trans (by rw [hd'])

theorem binary (hd : Fintype.card B = d+1) (r : R ↪ B)
    (D : Matrix R C ℤ) (hb : ∀ i j, D i j = 0 ∨ D i j = 1) :
    Nonempty (SignedProjection χ D) := by
  obtain ⟨J,hJ,b,k,s,hs,f,n,h⟩ := binary_readings χ hd r D hb
  refine ⟨⟨s,hs,?_⟩⟩
  rw [← h]
  exact Projection.leaf χ hd b k f n

theorem binary_deletion [Fintype R] [DecidableEq R] (hd : Fintype.card B = d+1)
    (r : R ↪ B) (D : Matrix R R ℤ) (hb : ∀ i j, D i j = 0 ∨ D i j = 1)
    (hD : D.det ≠ 0) : ∃ T, GivesDeletion (complex χ) T d D := by
  obtain ⟨J,hJ,b,k,s,hs,f,n,h⟩ := binary_readings χ hd r D hb
  obtain ⟨hn,⟨e⟩⟩ := signQuotient s hs D hD
  rw [← h] at hn
  have ha : ∃ T, GivesDeletion (complex χ) T d (facetMatrix b k f n) :=
    ⟨_,(oneFactor χ hd b k f n (Function.Embedding.refl R) (Function.Embedding.refl R) hn).2⟩
  rw [h] at ha
  obtain ⟨T,ht,hc,hf,⟨v⟩,hv⟩ := ha
  exact ⟨T,ht,hc,hf,⟨v.trans e⟩,hv⟩

theorem rank_three {G : Type} [Group G] [Finite G]
    {sys : CoxeterSystem (CoxeterMatrix.A 3) G} (ψ : F9.Bicolouring sys) :
    ∃ T, OnlyNext (complex ψ) T 2 ∧
      Nonempty (homology (complex ψ \ T) 1 ≃ₗ[ℤ] ZMod 2) := by
  let : Fintype G := Fintype.ofFinite _
  have hb (i j : Fin 3) : Three.triangle i j = 0 ∨ Three.triangle i j = 1 := by
    by_cases h : i = j <;> simp [Three.triangle,h]
  obtain ⟨T,ht,hc,hf,⟨v⟩,hv⟩ := binary_deletion ψ (d := 2) (Fintype.card_fin _)
    (Function.Embedding.refl _) Three.triangle hb (by rw [Three.determinant]; norm_num)
  obtain ⟨e⟩ := Three.cokernel
  exact ⟨T,⟨ht,hc,hf,hv⟩,⟨v.trans e⟩⟩

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling F13.Para
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
variable {B W R C J : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs} {d m : ℕ}

theorem flip_ne (χ : F9.Bicolouring cs) (i : B) : flip χ i ≠ neg χ := by
  intro e
  exact (flip_has χ i i).mp (e.symm ▸ neg_has χ i) rfl

theorem flip_wall (χ : F9.Bicolouring cs) (i : B) :
    Wall χ (neg χ) (flip χ i) (negLabels (Finset.univ.erase i)) := by
  refine ⟨flip_ne χ i,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact neg_has χ j
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact (flip_has χ i j).mpr (Finset.mem_erase.mp hj).1
  · rw [count_neg, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]

theorem fibre_pair [DecidableEq W] (χ : F9.Bicolouring cs) (i : B) (w : W) :
    fibre (flip_wall χ i).valid w = {w, w * cs.simple i} := by
  let S : Finset B := Finset.univ.erase i
  have hi : i ∈ retained S := by simp [retained,S]
  have hc : Fintype.card (retained S) = 1 := by
    have h := countRetained S
    have he : S.card + 1 = Fintype.card B := by
      unfold S
      rw [Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ]
    omega
  ext z
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hz
    have hg := (copy_eq χ _ _).mp ((fibre_mem _ _ _).mp hz)
    have hp : w⁻¹*z ∈ F13.parabolic cs (retained S) := by
      apply (fixes_iff χ S _).mp
      intro j hj
      have h : ρ cs z (lambda χ (Sum.inl j : Label B 0)) = ρ cs w (lambda χ (Sum.inl j : Label B 0)) :=
        congrArg Prod.snd (hg _ (Finset.mem_image_of_mem Sum.inl hj))
      rw [F9.Glue.geometricRepresentation_mul_apply,h,
        ← F9.Glue.geometricRepresentation_mul_apply,inv_mul_cancel,
        F9.Glue.geometricRepresentation_one_apply]
    let u : F13.parabolic cs (retained S) := ⟨_,hp⟩
    rcases oneGenerator (paraSystem cs (retained S)) hc ⟨i,hi⟩ u with hu|hu
    · have h : w⁻¹*z = 1 := congrArg Subtype.val hu
      exact Or.inl (inv_mul_eq_one.mp h).symm
    · have h := congrArg Subtype.val hu
      rw [paraSystem_simple] at h
      exact Or.inr (inv_mul_eq_iff_eq_mul.mp h)
  · rintro (rfl|rfl)
    · exact (fibre_mem _ _ _).mpr rfl
    · exact flips_share (A := neg χ) i (neg_has χ i) _ (flip_wall χ i).left
        (by simp [negLabels]) w

def delta (z w : W) : ℤ := if z = w then 1 else 0

def rowSign (χ : F9.Bicolouring cs) (z : W) :=
  sgn χ (neg χ).val (neg χ).property.1 z

omit [Fintype B] [Fintype W] in
theorem ascending (cs : CoxeterSystem M W) (w : W) (i : B) :
    ∃ v, cs.IsRightDescent (v * cs.simple i) i ∧
      ∀ z, delta z v + delta z (v * cs.simple i) = delta z w + delta z (w * cs.simple i) := by
  rcases lt_or_gt_of_ne (cs.length_mul_simple_ne w i) with h|h
  · refine ⟨w * cs.simple i,?_,?_⟩
    · rw [mul_assoc,cs.simple_mul_simple_self,mul_one]
      exact h
    · intro z
      rw [mul_assoc,cs.simple_mul_simple_self,mul_one,add_comm]
  · refine ⟨w,?_,fun _ ↦ rfl⟩
    unfold CoxeterSystem.IsRightDescent
    rwa [mul_assoc,cs.simple_mul_simple_self,mul_one]

namespace Schedule.Marked
variable [LinearOrder W] {S : Schedule χ d m} {r : S.Roots}
  (K : S.Marked r) {b : FacetBasis (complex χ) d S.J} (hb : b.face = r.selected)

include hb in
theorem basis_at (w : W) : b.face (K.row w) = lift χ S.hd w (neg χ) := by
  rw [hb,Roots.selected,K.sheet,K.negAt]

include hb in
theorem at_unit (z w : W) :
    read (b.unitCycle (K.row z)) w (neg χ) = rowSign χ z * delta z w := by
  have h := b.unitCycle_apply (K.row z) (K.row w)
  rw [K.basis_at hb] at h
  change (b.unitCycle _).val (copy χ (neg χ).val (neg χ).property.1 w) =
      if K.row z = K.row w then 1 else 0 at h
  rw [read,h]
  by_cases he : z = w
  · subst z
    simp [rowSign,delta]
  · simp [delta,he,K.row_inj.ne he]

include hb in
theorem at_extra (z w : W) (i : B) (hi : cs.IsRightDescent w i) :
    read (b.unitCycle (K.row z)) w (flip χ i) = 0 := by
  obtain ⟨j,hw,hj⟩ := K.extra w i hi
  have hn : K.row z ≠ j := fun h ↦ flip_ne χ i
    (hj.symm.trans ((congrArg r.pick h.symm).trans (K.negAt z)))
  have h := b.unitCycle_apply (K.row z) j
  rw [hb,Roots.selected,hw,hj,ite_eq_right hn] at h
  exact (read_zero _ _ _).mpr h

include hb in
theorem edge (w : W) (i : B) :
    ∃ f : faces (complex χ) d, ∃ u : ℤ, u*u = 1 ∧ ∀ z,
      b.basis.equivFun (facetEval _ _ f) (K.row z) =
      u * (rowSign χ z * (delta z w + delta z (w * cs.simple i))) := by
  obtain ⟨v,hi,hv⟩ := ascending cs w i
  have hn : v ≠ v * cs.simple i := fun h ↦ cs.length_mul_simple_ne v i (congrArg cs.length h.symm)
  let t := flip_wall χ i
  let e := sgn χ (flip χ i).val (flip χ i).property.1 v
  have hsq : e*e = 1 := sgn_sq χ _ _ _
  refine ⟨lift χ S.hd v (flip χ i),e * t.twist,by
    rw [mul_mul_mul_comm,hsq,t.twist_sq,one_mul],?_⟩
  intro z
  let x := b.unitCycle (K.row z)
  have h := t.solve (t.fibre_eq (thin χ) S.hd x v)
  rw [fibre_pair,Finset.sum_pair hn,Finset.sum_pair hn,
    K.at_extra hb z _ i hi,add_zero,K.at_unit hb,K.at_unit hb,← mul_add,hv] at h
  rw [b.coefficient,h]
  change x.val (copy χ (flip χ i).val (flip χ i).property.1 v) =
    (e * t.twist) * (t.twist * (e * x.val (copy χ (flip χ i).val (flip χ i).property.1 v)))
  rw [mul_assoc,← mul_assoc t.twist,t.twist_sq,one_mul,← mul_assoc,hsq,one_mul]
end Schedule.Marked

theorem simultaneous (χ : F9.Bicolouring cs) (hd : Fintype.card B = d+1) :
    ∃ (J : Type) (_ : Fintype J) (b : FacetBasis (complex χ) d J) (k : W ↪ J),
      (∀ w, b.face (k w) = lift χ hd w (neg χ)) ∧
      (∀ w i, ∃ f : faces (complex χ) d, ∃ u : ℤ, u*u = 1 ∧ ∀ z,
        b.basis.equivFun (facetEval _ _ f) (k z) =
          u * (rowSign χ z * (delta z w + delta z (w * cs.simple i)))) ∧
      (∀ A, ∃ u : ℤ, u*u = 1 ∧ ∀ i,
        b.basis.equivFun (facetEval _ _ (lift χ hd 1 A)) (k (cs.simple i)) =
          u * (rowSign χ (cs.simple i) * (if Sum.inl i ∈ A.val then 0 else 1))) := by
  obtain ⟨o,m,⟨S⟩⟩ := scheduled χ hd
  let : LinearOrder W := o
  obtain ⟨a,⟨K⟩⟩ := S.marking (thin χ)
  obtain ⟨b,he⟩ := S.prefix_basis (thin χ) a
  exact ⟨S.J,inferInstance,b,⟨K.row,K.row_inj⟩,K.basis_at he,K.edge he,
    K.identity_column he (thin χ)⟩

theorem adjacent (χ : F9.Bicolouring cs) (hd : Fintype.card B = d+1)
    (r : R ↪ W) (D : Matrix R C ℤ)
    (h : ∀ c, (∃ j, ∀ i, D i c = delta i j) ∨
      (∃ j k a, r j * cs.simple a = r k ∧ ∀ i, D i c = delta i j + delta i k)) :
    Nonempty (SignedProjection χ D) := by
  obtain ⟨J,hJ,b,k,_,ha,_⟩ := simultaneous χ hd
  let s : R → ℤ := rowSign χ ∘ r
  have hs (i) : s i*s i = 1 := sgn_sq χ _ _ _
  have hg (c) : ∃ f : faces (complex χ) d, ∃ u : ℤ, u*u = 1 ∧ ∀ i,
      b.basis.equivFun (facetEval _ _ f) ((r.trans k) i) = u * (s i * D i c) := by
    rcases h c with ⟨j,hj⟩|⟨j,l,a,he,hj⟩
    · refine ⟨b.face (k (r j)), s j, hs j,?_⟩
      intro i
      by_cases e : i = j
      · subst i
        simp [← b.basis_eq,hj,delta,hs]
      · simp [← b.basis_eq,hj,delta,e,Ne.symm e]
    · obtain ⟨f,u,hu,hf⟩ := ha (r j) a
      refine ⟨f,u,hu,fun i ↦ (hf (r i)).trans ?_⟩
      rw [he,hj]
      simp [delta,r.injective.eq_iff,s]
  obtain ⟨f,n,he⟩ := absorb b (r.trans k) D s hg
  refine ⟨⟨s,hs,?_⟩⟩
  rw [← he]
  exact Projection.leaf χ hd b _ f n

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion
open F1
open scoped Classical

theorem Circuit.off {V J I : Type} [LinearOrder V] [Fintype V] {X : Finset (Finset V)}
    {p : ℤ} [Fintype I] [Fintype J] {b : FacetBasis X p J} {f : I → faces X p} {o : I}
    (C : Circuit b f o) (j : J) (hj : j ∉ Set.range C.idx) :
    b.basis.equivFun (facetEval X p (f o)) j = 0 := by
  have h := C.relation (b.unitCycle j)
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _)] at h
  · rw [b.coefficient]
    exact (mul_eq_zero.mp h).resolve_left (fun he ↦ by simpa [he] using C.unit o)
  · intro i _ hi
    let k : {i // i ≠ o} := ⟨i,hi⟩
    have hn : j ≠ C.idx k := fun he ↦ hj ⟨k,he.symm⟩
    change C.c i * (b.unitCycle j).val (f k.val).val = 0
    rw [← C.contains k,b.unitCycle_apply,ite_eq_right hn,mul_zero]

namespace Parking.Sheet
open Parabolic ParkingShelling
variable {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs} {d : ℕ}

structure Coherent (χ : F9.Bicolouring cs) (d : ℕ) where
  s : Cluster χ → ℤ
  sq : ∀ A, s A * s A = 1
  normalize : ∀ A (x : Cy χ d), total x A = s A * total x (neg χ)
  exchange : ∀ {A D f} (h : Wall χ A D f), s A = h.twist * s D

theorem coherent (χ : F9.Bicolouring cs) (hd : Fintype.card B = d+1) :
    Nonempty (Coherent χ d) := by
  obtain ⟨o,m,⟨S⟩⟩ := scheduled χ hd
  let : LinearOrder W := o
  obtain ⟨r,⟨K⟩⟩ := S.marking (thin χ)
  obtain ⟨b,hb⟩ := S.prefix_basis (thin χ) r
  let x := b.unitCycle (K.row 1)
  have hu : total x (neg χ) = rowSign χ 1 := by
    simp [total,x,K.at_unit hb,delta]
  have hn : total x (neg χ) ≠ 0 := by
    rw [hu]
    intro e
    have h : rowSign χ 1 * rowSign χ 1 = 1 := sgn_sq χ _ _ _
    simp [e] at h
  choose s hs he using fun A ↦ S.sums (thin χ) A (neg χ)
  refine ⟨⟨s,hs,he,?_⟩⟩
  intro A D f h
  have h₀ : total x A = h.twist * total x D := h.solve (h.total_eq (thin χ) hd x)
  rw [he A,he D,← mul_assoc] at h₀
  exact mul_right_cancel₀ hn h₀

namespace Coherent
variable (O : Coherent χ d)

def orient (A : Cluster χ) (w : W) := O.s A * sgn χ A.val A.property.1 w

def value (A : Cluster χ) (w : W) (x : Cy χ d) :=
  O.orient A w * x.val (copy χ A.val A.property.1 w)

theorem unit (A : Cluster χ) (w : W) : O.orient A w * O.orient A w = 1 := by
  rw [orient,mul_mul_mul_comm,O.sq,sgn_sq,one_mul]

theorem constant (A : Cluster χ) (x : Cy χ d) :
    ∑ w, O.value A w x = total x (neg χ) := by
  simp only [value,orient,mul_assoc,← Finset.mul_sum]
  change O.s A * total x A = _
  rw [O.normalize A,← mul_assoc,O.sq,one_mul]

theorem ridge (hd : Fintype.card B = d+1) {A D f} (h : Wall χ A D f) (w : W) (x : Cy χ d) :
    ∑ z ∈ fibre h.valid w, O.value A z x = ∑ z ∈ fibre h.valid w, O.value D z x := by
  simp only [value,orient,mul_assoc,← Finset.mul_sum]
  change O.s A * (∑ z ∈ fibre h.valid w,read x z A) =
    O.s D * (∑ z ∈ fibre h.valid w,read x z D)
  rw [O.exchange h,h.solve (h.fibre_eq (thin χ) hd x w),mul_mul_mul_comm,h.twist_sq,one_mul]

def Balanced (D : Cluster χ) (a : Bool × W → ℤ) : Prop :=
  ∀ x : Cy χ d, ∑ w, a (false,w) * O.value (neg χ) w x =
    ∑ w, a (true,w) * O.value D w x

theorem sole (hd : Fintype.card B = d+1) (D : Cluster χ) (hp : Positive D.val)
    (a : Bool × W → ℤ) : O.Balanced D a ↔ ∃ n, ∀ p, a p = n := by
  constructor
  · intro ha
    obtain ⟨J,hJ,b,⟨C⟩⟩ := two_clusters χ hd D hp
    let : Fintype J := Fintype.ofFinite _
    let n := a (false,1)
    let u (p : Bool × W) := if p.1 then -O.orient D p.2 else O.orient (neg χ) p.2
    let c (p : Bool × W) := (a p - n) * u p
    have hr : IsRelation (pairFace χ hd D) c := by
      intro x
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [c,u,pairFace,ite_true,Bool.false_eq_true,ite_false,mul_neg,neg_mul,mul_assoc,
        Finset.sum_neg_distrib,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
      change (-(∑ w, a (true,w) * O.value D w x) - -(n * ∑ w, O.value D w x)) +
        ((∑ w, a (false,w) * O.value (neg χ) w x) - n * ∑ w, O.value (neg χ) w x) = 0
      rw [ha x,O.constant,O.constant]
      omega
    refine ⟨n,fun p ↦ ?_⟩
    by_cases h : p = (false,1)
    · rw [h]
    have he : c (false,1) = 0 := by simp [c,n]
    have hz := C.test hr ⟨p,h⟩
    rw [he,zero_mul,zero_add] at hz
    have hu : u p * u p = 1 := by
      unfold u
      split <;> simp [O.unit]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (fun h₀ : u p = 0 ↦ by simp [h₀] at hu))
  · rintro ⟨n,hn⟩ x
    simp only [hn,← Finset.mul_sum,O.constant]

end Coherent
end Parking.Sheet
end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion.Diagram
open Parabolic Parking F1
open scoped Classical
variable {B C W H R T : Type} [Group W] [Group H] {M : CoxeterMatrix B} {N : CoxeterMatrix C}
  {cs : CoxeterSystem M W} {ds : CoxeterSystem N H}
  [Fintype B] [Fintype C] [Finite W] [Finite H]
  {χ : F9.Bicolouring cs} {ψ : F9.Bicolouring ds}
  {p d : ℕ}

def Match.project (A : Match cs ds) (hc : ∀ i, ψ.colour (A.e i) = χ.colour i)
    {D : Matrix R T ℤ} (x : Projection χ D) : Projection ψ D where
  data := x.data
  e := x.e.trans (A.onVertex hc)
  image := by
    rw [A.image hc,x.image,Finset.image_image]
    simp only [Function.comp_def,Finset.map_map]
  degree := by rw [x.degree,Fintype.card_congr A.e]

def Match.signed (A : Match cs ds) (hc : ∀ i, ψ.colour (A.e i) = χ.colour i)
    {D : Matrix R T ℤ} (x : SignedProjection χ D) : SignedProjection ψ D :=
  ⟨x.signs,x.square,A.project hc x.realization⟩

theorem relabelled_link (χ : F9.Bicolouring cs) (ψ : F9.Bicolouring ds)
    (S : Finset C) (A : Match cs (F13.Para.paraSystem ds (retained S)))
    (hc : ∀ i, ψ.colour (A.e i).val = χ.colour i) :
    F11.SimpIso (complex χ) (link (complex ψ) (separator ψ S)) := by
  have he : ∀ i, (col ψ (retained S)).colour (A.e i) = χ.colour i := hc
  rw [link_image,A.image he,Finset.image_image]
  simp only [Function.comp_def,Finset.map_map]
  exact F11.Iso.simpIso_image _ _ (isComplex _)

theorem larger (χ : F9.Bicolouring cs) (ψ : F9.Bicolouring ds)
    (hp : Fintype.card B = p+1) (hd : Fintype.card C = d+1)
    (S : Finset C) (hs : S.Nonempty) (A : Match cs (F13.Para.paraSystem ds (retained S)))
    (hc : ∀ i, ψ.colour (A.e i).val = χ.colour i)
    (D : Finset (Finset (Vertex χ))) (hD : OnlyNext (complex χ) D p) :
    ∃ T, OnlyNext (complex ψ) T d ∧
      Nonempty (homology (complex ψ \ T) ((d : ℤ) - 1) ≃ₗ[ℤ]
        homology (complex χ \ D) ((p : ℤ) - 1)) := by
  have hσ : (separator ψ S).Nonempty :=
    Finset.card_pos.mp (by rw [separator_card]; exact Finset.card_pos.mpr hs)
  have h := Fintype.card_congr A.e
  have hr := countRetained S
  exact enlarge (orders ψ hd).1 hσ ((orders ψ hd).2 _ (separator_face ψ S) hσ)
    (orders χ hp).1 (relabelled_link χ ψ S A hc) (by rw [separator_card]; omega) D hD

variable {n : ℕ}

def initial (n : ℕ) : Fin (n+1) ≃ retained {Fin.last (n+1)} where
  toFun i := ⟨i.castSucc,by simp [retained]⟩
  invFun j := ⟨j.val.val,by
    have he : j.val ≠ Fin.last (n+1) := by simpa [retained] using j.property
    have : j.val.val ≠ n+1 := fun h ↦ he (Fin.ext h)
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem initial_matrix (i j : Fin (n+1)) :
    F13.restrictMatrix (CoxeterMatrix.A (n+2)) (retained {Fin.last (n+1)})
      (initial n i) (initial n j) = CoxeterMatrix.A (n+1) i j := by
  change CoxeterMatrix.A (n+2) i.castSucc j.castSucc = _
  simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc]

theorem standard_up {s : CoxeterSystem (CoxeterMatrix.A (n+1)) W}
    {t : CoxeterSystem (CoxeterMatrix.A (n+2)) H}
    (χ : F9.Bicolouring s) (ψ : F9.Bicolouring t)
    (hc : ∀ i, ψ.colour i.castSucc = χ.colour i)
    (D : Finset (Finset (Vertex χ))) (hD : OnlyNext (complex χ) D n) :
    ∃ T, OnlyNext (complex ψ) T (n+1 : ℕ) ∧
      Nonempty (homology (complex ψ \ T) (((n+1 : ℕ) : ℤ) - 1) ≃ₗ[ℤ]
        homology (complex χ \ D) ((n : ℤ) - 1)) :=
  larger χ ψ (Fintype.card_fin _) (Fintype.card_fin _) _ (Finset.singleton_nonempty _)
    (identify s (F13.Para.paraSystem t _) (initial n) initial_matrix) hc D hD

end B3Deletion.Diagram
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [LinearOrder W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d m : ℕ} {A D : Cluster χ} {f : Labs B}

theorem rank_one : OneGenerator := by
  intro B W iB iW M cs h i w
  exact oneGenerator cs h i w

theorem gamma (S : Schedule χ d m) (O : Coherent χ d) (h : Wall χ A D f) :
    ∃ u : W, ∃ i : B, ∀ w,
      let s := u * cs.simple i * u⁻¹
      fibre h.valid w = {w,w*s} ∧
      (Fresh h.valid w ↔ cs.length w < cs.length (w*s)) ∧
      ∀ x : Cy χ d, O.value A w x + O.value A (w*s) x =
        O.value D w x + O.value D (w*s) x := by
  obtain ⟨u,i,he⟩ := walls S h.valid (pair_fix χ rank_one _ h.valid h.rank)
  refine ⟨u,i,fun w ↦ ⟨(he w).1,(he w).2,fun x ↦ ?_⟩⟩
  have hn : w ≠ w * (u * cs.simple i * u⁻¹) := fun hh ↦
    opposite cs u w i (congrArg cs.length hh.symm)
  have hv := O.ridge S.hd h w x
  rwa [(he w).1, Finset.sum_pair hn,Finset.sum_pair hn] at hv

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d m : ℕ} {A D : Cluster χ} {f : Labs B}

def Edge (w : W) (A D : Cluster χ) : Prop :=
  ∃ f, ∃ h : Wall χ A D f, ∃ z ∈ fibre h.valid w, cs.length w < cs.length z

def component (w : W) (A D : Cluster χ) : Prop :=
  ∀ P : Cluster χ → Prop,
    (∀ U V, Edge w U V → (P U ↔ P V)) → (P A ↔ P D)

theorem ridgePair (hd : Fintype.card B = d+1) (O : Coherent χ d)
    (h : Wall χ A D f) :
    ∃ u : W, ∃ i : B, ∀ w,
      let s := u * cs.simple i * u⁻¹
      fibre h.valid w = {w,w*s} ∧
      (∀ x : Cy χ d, O.value A w x + O.value A (w*s) x =
        O.value D w x + O.value D (w*s) x) ∧
      ((∃ z ∈ fibre h.valid w, cs.length w < cs.length z) ↔
        cs.length w < cs.length (w*s)) := by
  obtain ⟨o,m,⟨S⟩⟩ := scheduled χ hd
  let : LinearOrder W := o
  obtain ⟨u,i,e⟩ := gamma S O h
  refine ⟨u,i,fun w ↦ ⟨?_,(e w).2.2,?_⟩⟩
  · rw [(e w).1]
    ext z
    simp
  rw [(e w).1]
  simp

theorem components [LinearOrder W] (S : Schedule χ d m) (w : W) (A D : Cluster χ) :
    component w A D ↔ Joined w A D := by
  constructor
  · intro hp P hi
    apply hp
    rintro U V ⟨g,h,z,hz,hlt⟩
    obtain ⟨u,i,e⟩ := walls S h.valid (pair_fix χ rank_one _ h.valid h.rank)
    apply hi h
    apply (e w).2.mpr
    rw [(e w).1,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (lt_irrefl _ hlt).elim
    · exact hlt
  · intro hp P hi
    apply hp
    intro U V g h hf
    obtain ⟨u,i,e⟩ := walls S h.valid (pair_fix χ rank_one _ h.valid h.rank)
    apply hi U V
    refine ⟨g,h,_,?_,(e w).2.mp hf⟩
    rw [(e w).1]
    simp

theorem gammaBasis (hd : Fintype.card B = d+1) (P : W → Cluster χ → Prop)
    (pick : ∀ w A, ∃! D, P w D ∧ component w A D) :
    ∃ J : Type, ∃ b : FacetBasis (complex χ) d J,
      ∀ w A, P w A ↔ lift χ hd w A ∈ Set.range b.face := by
  obtain ⟨o,m,⟨S⟩⟩ := scheduled χ hd
  let : LinearOrder W := o
  choose root hroot unique using pick
  let r : S.Roots := ⟨fun j ↦ root (S.w j) (S.a j),
    fun j ↦ (components S _ _ _).mp (hroot _ _).2⟩
  obtain ⟨b,hb⟩ := S.prefix_basis (thin χ) r
  refine ⟨S.J,b,fun w A ↦ ?_⟩
  rw [hb]
  constructor
  · intro h
    obtain ⟨j,rfl,hj⟩ := S.pivot (thin χ) w A
    have hr : A = r.pick j := unique _ _ A ⟨h,(components S _ _ _).mpr hj.symm⟩
    exact ⟨j,by rw [hr]; rfl⟩
  · rintro ⟨j,hj⟩
    have he : (S.w j,r.pick j) = (w,A) := (pair_bijective χ hd).1 hj
    have hw : S.w j = w := congrArg Prod.fst he
    have ha : r.pick j = A := congrArg Prod.snd he
    rw [← hw,← ha]
    exact (hroot (S.w j) (S.a j)).1

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d L C : ℕ}

theorem clusterFinite (χ : F9.Bicolouring cs) (hd : Fintype.card B = d+1) :
    Finite (Cluster χ) := by
  let : Finite (W × Cluster χ) := Finite.of_injective _ (pair_bijective χ hd).1
  exact Finite.of_injective (fun A : Cluster χ ↦ ((1 : W),A))
    (fun _ _ he ↦ congrArg Prod.snd he)

theorem Coherent.absValue (O : Coherent χ d) (hd : Fintype.card B = d+1)
    (w : W) (A : Cluster χ) (x : Cy χ d) :
    |O.value A w x| = |x.val (lift χ hd w A).val| := by
  rcases mul_self_eq_one_iff.mp (O.unit A w) with h|h <;>
    simp [Coherent.value,h,lift]

theorem Coherent.edgeStep (O : Coherent χ d) (hd : Fintype.card B = d+1)
    {w : W} {A D : Cluster χ} (e : Edge w A D) :
    ∃ z, cs.length w < cs.length z ∧ ∀ x : Cy χ d,
      O.value A w x + O.value A z x = O.value D w x + O.value D z x := by
  obtain ⟨f,h,he⟩ := e
  obtain ⟨u,i,k⟩ := ridgePair hd O h
  exact ⟨_,(k w).2.2.mp he,(k w).2.1⟩

theorem Coherent.propagate (O : Coherent χ d) (hd : Fintype.card B = d+1)
    (hl : ∀ w, cs.length w ≤ L) (hc : Nat.card (Cluster χ) ≤ C)
    (x : Cy χ d) (root : ∀ w A, ∃ D, component w A D ∧ |O.value D w x| ≤ 1)
    (k : ℕ) (w : W) (hw : L ≤ cs.length w + k) (A : Cluster χ) :
    |O.value A w x| ≤ ((2*C-1 : ℕ) : ℤ)^k := by
  let := clusterFinite χ hd
  let := Fintype.ofFinite (Cluster χ)
  rw [Nat.card_eq_fintype_card] at hc
  have cp := (Fintype.card_pos_iff.mpr ⟨A⟩).trans_le hc
  induction k generalizing w A with
  | zero =>
    rw [pow_zero]
    obtain ⟨D,hD,hr⟩ := root w A
    refine (hD (fun T ↦ |O.value T w x| ≤ 1) ?_).mpr hr
    rintro U V ⟨f,h,z,_,hz⟩
    have := hl z
    omega
  | succ k ih =>
    let m : ℤ := ((2*C-1 : ℕ) : ℤ)^k
    have hm : 1 ≤ m := one_le_pow₀ (by omega)
    have step (U V : Cluster χ) (e : Edge w U V) :
        |O.value U w x| ≤ |O.value V w x| + 2*m ∧
        |O.value V w x| ≤ |O.value U w x| + 2*m := by
      obtain ⟨z,hz,hs⟩ := O.edgeStep hd e
      have hu : |O.value U z x| ≤ m := ih z (by omega) U
      have hv : |O.value V z x| ≤ m := ih z (by omega) V
      have he := hs x
      rw [abs_le] at hu hv
      constructor
      · rw [abs_le]
        have hdv := abs_le.mp (le_refl |O.value V w x|)
        omega
      · rw [abs_le]
        have hdu := abs_le.mp (le_refl |O.value U w x|)
        omega
    obtain ⟨D,hD,hr⟩ := root w A
    rw [pow_succ']
    have ce : ((2*C-1 : ℕ) : ℤ) = 2*(C:ℤ)-1 := by omega
    conv_rhs => lhs; rw [ce]
    exact oscillation (Edge w) (fun T ↦ |O.value T w x|) hm step A D
      (hr.trans hm) hD hc

theorem generalRows (χ : F9.Bicolouring cs) (hd : Fintype.card B = d+1)
    (hl : ∀ w, cs.length w ≤ L) :
    RowBound (complex χ) d ((2 * Nat.card (Cluster χ) - 1)^L) := by
  obtain ⟨o,m,⟨S⟩⟩ := scheduled χ hd
  let : LinearOrder W := o
  obtain ⟨b,hb⟩ := S.prefix_basis (thin χ) S.usual
  obtain ⟨O⟩ := coherent χ hd
  refine ⟨S.J,inferInstance,b,fun x hx f ↦ ?_⟩
  have root (w : W) (A : Cluster χ) : ∃ D, component w A D ∧ |O.value D w x| ≤ 1 := by
    obtain ⟨j,rfl,hj⟩ := S.pivot (thin χ) w A
    refine ⟨_,(components S _ _ _).mpr hj,?_⟩
    rw [O.absValue hd]
    rw [hb] at hx
    exact hx j
  obtain ⟨⟨w,A⟩,rfl⟩ := (pair_bijective χ hd).2 f
  have h := O.propagate hd hl le_rfl x root L w (by omega) A
  rw [O.absValue hd] at h
  rw [Nat.cast_pow]
  exact h

theorem pathRows (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j) :
    RowBound (complex χ) d
      ((2 * Nat.card (Cluster χ) - 1)^((d+1+1).choose 2)) :=
  generalRows χ ((Fintype.card_congr e.symm).trans (Fintype.card_fin _))
    (B3Address.lengthBound cs e he)

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Address
open F1 B3Deletion B3Deletion.Parking B3Deletion.Parabolic ParkingShelling
open scoped Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : ℕ}

def halfMap (χ : F9.Bicolouring cs) : Vertex χ ↪ Vertex (exchange χ) where
  toFun v := ⟨vertexHalf χ v.point,(remark25 (m := 0) χ).1.mapsTo v.valid⟩
  inj' := fun x y h ↦ (embed χ).injective
    ((remark25 (m := 0) χ).1.injOn x.valid y.valid (congrArg Vertex.point h))

theorem halfImage (χ : F9.Bicolouring cs) :
    complex (exchange χ) = (complex χ).image (Finset.map (halfMap χ)) := by
  have onto (v : Vertex (exchange χ)) : v ∈ Set.range (halfMap χ) := by
    obtain ⟨p,hp,he⟩ := (remark25 (m := 0) χ).1.surjOn v.valid
    exact ⟨⟨p,hp⟩,(embed (exchange χ)).injective he⟩
  ext s
  obtain ⟨t,rfl⟩ := map_exists (halfMap χ) s (fun v _ ↦ onto v)
  rw [Finset.mem_image]
  have he : (t.map (halfMap χ)).map (embed (exchange χ)) =
      (t.map (embed χ)).image (vertexHalf χ) := by
    ext p
    simp only [Finset.mem_image,Finset.mem_map]
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
  have hv : ∀ p ∈ t.map (embed χ), p ∈ vertices (parking χ false 0) := by
    intro p hp
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hp
    exact v.valid
  rw [complex,finiteModel_mem,he,← (remark25 (m := 0) χ).2.2.2.2.2.1 _ hv]
  constructor
  · exact fun h ↦ ⟨t,(finiteModel_mem _ _ _).mpr h,rfl⟩
  · rintro ⟨u,hu,heq⟩
    have hh := Finset.map_injective (halfMap χ) heq
    subst u
    exact (finiteModel_mem _ _ _).mp hu

theorem halfIso (χ : F9.Bicolouring cs) :
    F11.SimpIso (complex χ) (complex (exchange χ)) := by
  rw [halfImage]
  exact F11.Iso.simpIso_image _ _ (isComplex χ)

omit [Finite W] [Fintype B] in
theorem alternates (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j) (i : Fin d) :
    χ.colour (e i.succ) ≠ χ.colour (e i.castSucc) := by
  intro hc
  have hn : e i.succ ≠ e i.castSucc := e.injective.ne (by simp [Fin.ext_iff])
  have hh := F9.Glue.coxeterMatrix_eq_two_of_colour_eq χ hn hc
  rw [M.symmetric,he] at hh
  simp [CoxeterMatrix.A,Fin.ext_iff] at hh

theorem canonicalIso (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j)
    (ψ : F9.Bicolouring (standardSystem (d+1))) :
    F11.SimpIso (complex ψ) (complex χ) := by
  have aux (ρ : F9.Bicolouring (standardSystem (d+1)))
      (h0 : χ.colour (e 0) = ρ.colour 0) : F11.SimpIso (complex ρ) (complex χ) := by
    apply (Diagram.identify _ _ e he).iso
    intro i
    change χ.colour (e i) = ρ.colour i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have hx := alternates χ e he i
      have hy : ρ.colour i.succ ≠ ρ.colour i.castSucc :=
        alternates ρ (Equiv.refl _) (fun _ _ ↦ rfl) i
      rw [ih] at hx
      cases h : ρ.colour i.castSucc <;> simp [h] at hx hy <;> simp [hx,hy]
  by_cases h : χ.colour (e 0) = ψ.colour 0
  · exact aux ψ h
  · apply F11.Iso.simpIso_trans (halfIso ψ)
    apply aux
    change χ.colour (e 0) = !ψ.colour 0
    cases h1 : χ.colour (e 0) <;> cases h2 : ψ.colour 0 <;> simp_all

theorem canonicalTop (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j)
    (ψ : F9.Bicolouring (standardSystem (d+1))) :
    Nonempty (homology (complex χ) d ≃ₗ[ℤ] homology (complex ψ) d) := by
  have hd := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  obtain ⟨_,_,_,H⟩ := (orders χ hd).1
  obtain ⟨_,_,_,K⟩ := (orders ψ (Fintype.card_fin _)).1
  obtain ⟨u⟩ := topHomology H.complex (chain_top H.dimension.le)
  obtain ⟨v⟩ := topHomology K.complex (chain_top K.dimension.le)
  obtain ⟨_,f,_⟩ := signedIso K.complex (canonicalIso χ e he ψ) d
  exact ⟨(u.trans f.symm).trans v.symm⟩

end B3Address
end
end

section

noncomputable section
namespace B3Address
open B3Deletion B3Deletion.Parking F1 Module
open scoped Classical

def DJV : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ ψ : F9.Bicolouring (standardSystem (d+1)),
    Nonempty (homology (complex ψ) d ≃ₗ[ℤ] (Fin ((d+1+2)^(d+1)) → ℤ))

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : ℕ}

theorem rankOneBetti (χ : F9.Bicolouring cs) (hc : Fintype.card B = 1) :
    Nonempty (homology (complex χ) 0 ≃ₗ[ℤ] (Fin 3 → ℤ)) := by
  obtain ⟨_,_,_,H⟩ := (orders χ (d := 0) hc).1
  obtain ⟨u⟩ := topHomology H.complex (chain_top H.dimension.le)
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (faces (complex χ) 0) by
    rw [four_card χ hc]; decide)
  let b := zeroBasis (isComplex χ) t
  let e := Fintype.equivFinOfCardEq (other_card χ hc t)
  exact ⟨(u.trans b.readout).trans (LinearEquiv.funCongrLeft ℤ ℤ e.symm)⟩

theorem topPresentation (H : DJV) (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j) :
    Nonempty (homology (complex χ) d ≃ₗ[ℤ] (Fin ((d+1+2)^(d+1)) → ℤ)) := by
  cases d with
  | zero =>
    exact rankOneBetti χ ((Fintype.card_congr e.symm).trans (Fintype.card_fin _))
  | succ d =>
    obtain ⟨ψ,⟨v⟩⟩ := H (d+1) (by omega)
    obtain ⟨u⟩ := canonicalTop χ e he ψ
    exact ⟨u.trans v⟩

theorem numberedBetti (H : DJV) (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j) :
    finrank ℤ (homology (complex χ) d) = (d+1+2)^(d+1) := by
  obtain ⟨u⟩ := topPresentation H χ e he
  rw [u.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 B3Deletion B3Deletion.Parking B3Deletion.Parabolic B3Deletion.Parking.TypeA
open scoped Classical Kronecker

variable {G : Type*} [AddCommGroup G] {W : Type} [Group W] [Finite W] {n d : ℕ}

def OnModel (G : Type*) [AddCommGroup G] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : F9.Bicolouring cs) : Prop :=
  ∃ T, OnlyNext (complex χ) T ((n : ℤ) - 1) ∧
    Nonempty (homology (complex χ \ T) ((n : ℤ) - 2) ≃+ G)

def Occurs (G : Type*) [AddCommGroup G] (n : ℕ) : Prop :=
  ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem (CoxeterMatrix.A n) W)
    (χ : F9.Bicolouring cs), OnModel G χ

section Runs
variable {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : F9.Bicolouring cs) (c : Fin n)

def leftRun := col (col χ (retained {c})) ((retainedOrder {c}).before c)
def rightRun := col (col χ (retained {c})) ((retainedOrder {c}).after c)

theorem leftSize (c : Fin n) :
    Fintype.card ((retainedOrder {c}).before c) = c.val :=
  (Fintype.card_congr (leftIndex c)).symm.trans (Fintype.card_fin _)

theorem rightSize (c : Fin n) :
    Fintype.card ((retainedOrder {c}).after c) = n - (c.val + 1) :=
  (Fintype.card_congr (rightIndex c)).symm.trans (Fintype.card_fin _)
end Runs

variable {cs : CoxeterSystem (CoxeterMatrix.A (d + 1)) W} (χ : F9.Bicolouring cs)
  {I R C R' C' : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℤ}

theorem twoSigned (c : Fin (d + 1)) {D : Matrix R C ℤ} {E : Matrix R' C' ℤ}
    (A : SignedProjection (leftRun χ c) D) (B : SignedProjection (rightRun χ c) E)
    (rows : I ↪ R × R') (cols : I ↪ C × C') (he : (D ⊗ₖ E).submatrix rows cols = M)
    (hd : M.det ≠ 0) : ∃ T, GivesDeletion (complex χ) T d M := by
  have hp := SignedProjection.tensor (χ := col χ (retained {c}))
    ((retainedOrder {c}).split c (Finset.mem_singleton_self _)) A B
  have hs := SignedProjection.completeSigned χ (d := d) (Fintype.card_fin _)
    {c} (Finset.singleton_nonempty _) hp rows cols (by rw [he]; exact hd)
  rw [he] at hs
  exact hs

omit [DecidableEq I] in
theorem prescribed (hd : ∃ T, GivesDeletion (complex χ) T d M)
    (e : ((I → ℤ) ⧸ LinearMap.range M.mulVecLin) ≃+ G) : OnModel G χ := by
  obtain ⟨T, hs, hc, hf, ⟨v⟩, hv⟩ := hd
  refine ⟨T, ?_, ?_⟩
  · rw [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega]
    exact ⟨hs, hc, hf, hv⟩
  · rw [show ((d + 1 : ℕ) : ℤ) - 2 = (d : ℤ) - 1 by omega]
    exact ⟨v.toAddEquiv.trans e⟩

end B3Address
end
end

section

noncomputable section
namespace B3Deletion
open F1 Module LinearMap Finset
open scoped Classical

theorem boxSquares {I J : Type} [Fintype J] [DecidableEq J]
    (f : (J → ℤ) →ₗ[ℤ] (I → ℤ)) {H : ℕ}
    (h : ∀ y, (∀ j, |y j| ≤ 1) → ∀ i, |f y i| ≤ H) (i : I) :
    ∑ j, (f (Pi.single j 1) i)^2 ≤ ((H^2 : ℕ):ℤ) := by
  let c (j : J) := f (Pi.single j 1) i
  let y (j : J) : ℤ := if 0 ≤ c j then 1 else -1
  have hy (j) : |y j| ≤ 1 := by simp [y]; split <;> decide
  have eq : ∑ j, |c j| = f y i := by
    have he : ∑ j, y j • (Pi.single j 1 : J → ℤ) = y := by
      ext k
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← he,map_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change |c j| = y j * c j
    dsimp [y]
    split_ifs with hj
    · rw [abs_of_nonneg hj,one_mul]
    · rw [abs_of_neg (lt_of_not_ge hj),neg_one_mul]
  have hu := (le_abs_self _).trans (h y hy i)
  have hs := sum_sq_le_sq_sum_of_nonneg (s := univ) (fun j _ ↦ abs_nonneg (c j))
  simp only [sq_abs] at hs
  rw [Nat.cast_pow]
  exact hs.trans (pow_le_pow_left₀ (by positivity) (eq.le.trans hu) _)

variable {V : Type} [LinearOrder V] [Fintype V] {X D : Finset (Finset V)} {p : ℤ} {H : ℕ}
  {G : Type*} [AddCommGroup G]

theorem RowBound.subgroup (R : RowBound X p H) (hH : 1 ≤ H)
    (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hs : D ⊆ faces X p) (hv : Subsingleton (homology X (p-1)))
    (a : G →+ homology (X \ D) (p-1)) (ha : Function.Injective a)
    (hg : ∀ g : G, IsOfFinAddOrder g) :
    Finite G ∧ Nat.card G ≤ H ^ finrank ℤ (homology X p) := by
  obtain ⟨J,hJ,b,hb⟩ := R
  let := Fintype.ofFinite J
  let f := (readCycles X D p).comp b.readout.symm.toLinearMap
  have hf (y : J → ℤ) (hy : ∀ j, |y j| ≤ 1) (i : D) : |f y i| ≤ H := by
    apply hb (b.readout.symm y) _ ⟨i.val,hs i.property⟩
    intro j
    rw [← b.readout_apply,LinearEquiv.apply_symm_apply]
    exact hy j
  have hr : range f = range (readCycles X D p) :=
    range_comp_of_range_eq_top _ (range_eq_top.mpr b.readout.symm.surjective)
  obtain ⟨_,_,he,_⟩ := deletion hX hd hp hs hv
  rw [← hr] at he
  obtain ⟨e⟩ := he
  let u := e.toAddEquiv.toAddMonoidHom.comp a
  have hu : Function.Injective u := e.injective.comp ha
  have ht (g : G) : IsOfFinAddOrder (u g) := by
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hg g)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [← map_nsmul,he,map_zero]⟩
  obtain ⟨fin,s,hc,hh⟩ := torsion_row_bound f (K := H^2)
    (one_le_pow₀ hH) (boxSquares f hf) u hu ht
  obtain ⟨top⟩ := topHomology hX (chain_top hd)
  rw [top.finrank_eq,b.readout.finrank_eq,Module.finrank_fintype_fun_eq_card]
  rw [← pow_mul,mul_comm,pow_mul] at hh
  exact ⟨fin,((Nat.pow_le_pow_iff_left two_ne_zero).mp hh).trans (Nat.pow_le_pow_right hH hc)⟩

theorem RowBound.torsion (R : RowBound X p H) (hH : 1 ≤ H)
    (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hs : D ⊆ faces X p) (hv : Subsingleton (homology X (p-1))) :
    Finite (AddCommGroup.torsion (homology (X \ D) (p-1))) ∧
    Nat.card (AddCommGroup.torsion (homology (X \ D) (p-1))) ≤
      H ^ finrank ℤ (homology X p) :=
  R.subgroup hH hX hd hp hs hv (AddCommGroup.torsion _).subtype
    Subtype.val_injective (fun g ↦ by
      obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
        (show IsOfFinAddOrder g.val from g.property)
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,Subtype.ext he⟩)

theorem RowBound.finite [Finite G] (R : RowBound X p H) (hH : 1 ≤ H)
    (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hs : D ⊆ faces X p) (hv : Subsingleton (homology X (p-1)))
    (e : homology (X \ D) (p-1) ≃+ G) :
    Nat.card G ≤ H ^ finrank ℤ (homology X p) :=
  (R.subgroup hH hX hd hp hs hv e.symm.toAddMonoidHom
    e.symm.injective isOfFinAddOrder_of_finite).2

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open F1 ParkingShelling Module
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : ℕ}

theorem pathHeight (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j)
    (D : Finset (Finset (Vertex χ))) (hs : D ⊆ faces (complex χ) d) :
    Finite (AddCommGroup.torsion (homology (complex χ \ D) ((d:ℤ)-1))) ∧
    Nat.card (AddCommGroup.torsion (homology (complex χ \ D) ((d:ℤ)-1))) ≤
      (2 * Nat.card (Cluster χ) - 1) ^
        ((d+1+1).choose 2 * finrank ℤ (homology (complex χ) d)) := by
  have hc : Fintype.card B = d+1 := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  obtain ⟨_,_,_,H⟩ := (orders χ hc).1
  let := clusterFinite χ hc
  let : Nonempty (Cluster χ) := ⟨neg χ⟩
  have hp : 0 < Nat.card (Cluster χ) := Nat.card_pos
  rw [pow_mul]
  exact (pathRows χ e he).torsion (one_le_pow₀ (by omega)) H.complex H.dimension.le
    (by omega) hs (H.vanish _ (by omega))

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open F1 Module ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : ℕ}

theorem clusterEstimate (χ : F9.Bicolouring cs) (hd : Fintype.card B = d+1) :
    Nat.card (Cluster χ) ≤ finrank ℤ (homology (complex χ) d) := by
  obtain ⟨o,m,⟨S⟩⟩ := scheduled χ hd
  let : LinearOrder W := o
  let := clusterFinite χ hd
  let := Fintype.ofFinite (Cluster χ)
  obtain ⟨w,_,hl⟩ := Finset.exists_max_image Finset.univ cs.length Finset.univ_nonempty
  have aux (A : Cluster χ) : ∃ j : S.J, S.a j = A := by
    obtain ⟨j,hw,hj⟩ := S.pivot (thin χ) w A
    have eq := (components S _ _ _).mpr hj
    refine ⟨j,(eq (fun T ↦ T = A) ?_).mp rfl⟩
    rintro U V ⟨g,h,z,_,hz⟩
    exact (hz.not_ge (hl z (Finset.mem_univ z))).elim
  choose j hj using aux
  have hinj : Function.Injective j := fun A D he ↦
    (hj A).symm.trans ((congrArg (fun k : S.J ↦ S.a k) he).trans (hj D))
  obtain ⟨e⟩ := topHomology S.intervals.complex (chain_top S.intervals.dimension.le)
  rw [Nat.card_eq_fintype_card,e.finrank_eq,S.b.readout.finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_le_of_injective j hinj

theorem intrinsicHeight (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j)
    (D : Finset (Finset (Vertex χ))) (hs : D ⊆ faces (complex χ) d) :
    let b := finrank ℤ (homology (complex χ) d)
    Nat.card (AddCommGroup.torsion (homology (complex χ \ D) ((d:ℤ)-1))) ≤
      (2*b)^((d+1+1).choose 2 * b) := by
  have ht := clusterEstimate χ ((Fintype.card_congr e.symm).trans (Fintype.card_fin _))
  exact (pathHeight χ e he D hs).2.trans (Nat.pow_le_pow_left (by omega) _)

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open F1 ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d N : ℕ}

structure Parallel (χ : F9.Bicolouring cs) (N : ℕ) where
  keep : W → Cluster χ → Prop
  select : ∀ w A, ∃! D, keep w D ∧ component w A D
  time : W → Cluster χ → ℕ
  cap : ∀ w A, time w A ≤ N
  prior : ∀ w A, ¬keep w A → ∃ D f, ∃ h : Wall χ A D f, ∃ z ∈ fibre h.valid w,
    cs.length w < cs.length z ∧ time w D < time w A ∧
      time z A < time w A ∧ time z D < time w A

theorem Parallel.rows (R : Parallel χ N) (hd : Fintype.card B = d+1) :
    RowBound (complex χ) d (3^N) := by
  obtain ⟨J,b,hb⟩ := gammaBasis hd R.keep R.select
  obtain ⟨O⟩ := coherent χ hd
  have hj : Function.Injective b.face := by
    intro a c he
    apply b.basis.injective
    rw [b.basis_eq,b.basis_eq,he]
  refine ⟨J,Finite.of_injective _ hj,b,fun x hx t ↦ ?_⟩
  have bound (k : ℕ) (w : W) (A : Cluster χ) (hk : R.time w A ≤ k) :
      |O.value A w x| ≤ (3:ℤ)^k := by
    induction k generalizing w A with
    | zero =>
      have hp : R.keep w A := by
        by_contra h
        obtain ⟨D,_,_,_,_,_,hu,_⟩ := R.prior w A h
        omega
      obtain ⟨j,hj⟩ := (hb w A).mp hp
      rw [O.absValue hd,← hj,pow_zero]
      exact hx j
    | succ k ih =>
      by_cases hp : R.keep w A
      · obtain ⟨j,hj⟩ := (hb w A).mp hp
        rw [O.absValue hd,← hj]
        exact (hx j).trans (one_le_pow₀ (by norm_num))
      obtain ⟨D,f,h,z,hz,hl,ht,hu,hv⟩ := R.prior w A hp
      obtain ⟨u,i,he⟩ := ridgePair hd O h
      rw [(he w).1,Finset.mem_insert,Finset.mem_singleton] at hz
      have hq : O.value A w x + O.value A z x = O.value D w x + O.value D z x := by
        rw [hz.resolve_left (fun h ↦ hl.ne (congrArg cs.length h.symm))]
        exact (he w).2.1 x
      have ha := abs_le.mp (ih w D (by omega))
      have hb := abs_le.mp (ih z A (by omega))
      have hc := abs_le.mp (ih z D (by omega))
      rw [pow_succ,abs_le]
      omega
  obtain ⟨⟨w,A⟩,rfl⟩ := (pair_bijective χ hd).2 t
  have h := bound N w A (R.cap w A)
  rw [O.absValue hd] at h
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact h

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion
open F1
open scoped Classical
variable {V W : Type} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]
  {X : Finset (Finset V)} {Y : Finset (Finset W)} {p : ℤ} {H : ℕ}

theorem RowBound.transport (R : RowBound X p H) (hx : IsComplex X)
    (hi : F11.SimpIso X Y) : RowBound Y p H := by
  obtain ⟨J,hJ,b,hb⟩ := R
  let := Fintype.ofFinite J
  obtain ⟨f,a,ha⟩ := signedIso hx hi p
  have habs (x : cycles X p) (t : faces X p) : |(a x).val (f t).val| = |x.val t.val| := by
    rcases ha t with h|h <;> simp [h]
  have signs (j : J) : ∃ s : ℤ, s*s = 1 ∧
      ∀ x, (a x).val (f (b.face j)).val = s * b.readout x j := by
    rcases ha (b.face j) with h|h
    · exact ⟨1,rfl,fun x ↦ by rw [one_mul,b.readout_apply,h]⟩
    · exact ⟨-1,by norm_num,fun x ↦ by rw [neg_one_mul,b.readout_apply,h]⟩
  choose s hs he using signs
  let z (x : J → ℤ) := fun j ↦ s j * x j
  have zz : Function.Involutive z := fun x ↦ funext fun j ↦ by
    simp only [z,← mul_assoc,hs,one_mul]
  let T : (J → ℤ) ≃ₗ[ℤ] (J → ℤ) := {
    toFun := z
    invFun := z
    left_inv := zz
    right_inv := zz
    map_add' := fun x y ↦ funext fun j ↦ by simp [z,mul_add]
    map_smul' := fun k x ↦ funext fun j ↦ by simp [z,mul_left_comm] }
  let q := (a.symm.trans b.readout).trans T
  have hq (x : cycles Y p) (j : J) : q x j = x.val (f (b.face j)).val := by
    change s j * b.readout (a.symm x) j = _
    rw [← he,a.apply_symm_apply]
  let c := FacetBasis.ofReadout (f ∘ b.face) q hq
  refine ⟨J,hJ,c,fun y hy t ↦ ?_⟩
  obtain ⟨x,rfl⟩ := a.surjective y
  obtain ⟨g,rfl⟩ := f.surjective t
  rw [habs]
  apply hb
  exact fun j ↦ (habs x (b.face j)).ge.trans (hy j)

end B3Deletion
end
end

section

noncomputable section
namespace B3Address
open F1 Module B3Deletion B3Deletion.Parking B3Deletion.Parking.Sheet
open scoped Classical

def PolygonInput : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ψ : F9.Bicolouring (standardSystem (d+1)),
    Nonempty (Parallel ψ ((d+1+1).choose 2))

variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : ℕ}

theorem modelRows (R : PolygonInput) (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j) (hd : 2 ≤ d) :
    RowBound (complex χ) d (3^((d+1+1).choose 2)) := by
  obtain ⟨ψ,⟨p⟩⟩ := R d hd
  exact (p.rows (Fintype.card_fin _)).transport (isComplex ψ) (canonicalIso χ e he ψ)

theorem heightOnPath (H : DJV) (R : PolygonInput) (χ : F9.Bicolouring cs)
    (e : Fin (d+1) ≃ B) (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j)
    (hd : 2 ≤ d) (D : Finset (Finset (Vertex χ))) (hs : D ⊆ faces (complex χ) d) :
    Nat.card (AddCommGroup.torsion (homology (complex χ \ D) ((d:ℤ)-1))) ≤
      3 ^ ((d+1+1).choose 2 * (d+1+2)^(d+1)) := by
  have hc := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  obtain ⟨_,_,_,K⟩ := (orders χ hc).1
  rw [pow_mul,← numberedBetti H χ e he]
  exact ((modelRows R χ e he hd).torsion (one_le_pow₀ (by omega))
    K.complex K.dimension.le (by omega) hs (K.vanish _ (by omega))).2

theorem generalOnPath (H : DJV) (χ : F9.Bicolouring cs)
    (e : Fin (d+1) ≃ B) (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j)
    (FZ : Nat.card (Cluster χ) = catalan (d+1+1))
    (D : Finset (Finset (Vertex χ))) (hs : D ⊆ faces (complex χ) d) :
    B3Rank.generalHeight
      (Nat.card (AddCommGroup.torsion (homology (complex χ \ D) ((d:ℤ)-1)))) (d+1) := by
  have ha := (pathHeight χ e he D hs).2
  rw [FZ,numberedBetti H χ e he,pow_mul] at ha
  unfold B3Rank.generalHeight
  refine (Nat.cast_le (α := ℝ) |>.mpr ha).trans ?_
  rw [Nat.cast_pow,Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply le_mul_of_one_le_left (by positivity)
  exact Real.one_le_sqrt.mpr (one_le_pow₀ (by push_cast; linarith))

end B3Address
end
end

section

namespace B2.Binary

open Matrix Sum

structure Stage (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  M : Matrix ι ι ℤ
  x : ι
  carry : ι
  level : ι → ℕ
  seat : ι → Fin 3
  bounded : ∀ i, level i ≤ Nat.log 2 m
  top : level carry = Nat.log 2 m
  narrow : ∀ i j, level i = level j → seat i = seat j → i = j
  binary : ∀ i j, M i j = 0 ∨ M i j = 1
  localize : ∀ i j, M i j ≠ 0 →
    if j = x then level i = Nat.log 2 m else i = j ∨ level i + 1 = level j
  E : (ι → ℤ) →ₗ[ℤ] ℤ
  unit : E (Pi.single carry 1) = 1
  value : ∀ v, E (M *ᵥ v) = (m:ℤ) * v x
  lifts : ∀ w t, E w = (m:ℤ)*t → ∃ v, v x = t ∧ M *ᵥ v = w
  zero : ∀ v, M *ᵥ v = 0 → v = 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

def stageOne : Stage Unit 1 where
  M := 1
  x := ()
  carry := ()
  level := fun _ => 0
  seat := fun _ => 0
  bounded := by simp
  top := by simp
  narrow := by simp
  binary := by simp
  localize := by simp
  E := LinearMap.proj ()
  unit := by simp
  value := by simp
  lifts := by
    intro w t e
    exact ⟨w,by simpa using e,by simp⟩
  zero := by simp

def digit (b : ℕ) (k : Fin 3) : ℤ := if k = 2 then b else 1

def expanded (A : Stage ι m) (b : ℕ) : Matrix (ι ⊕ Fin 3) (ι ⊕ Fin 3) ℤ :=
  Matrix.of fun i j => match i,j with
    | inl u,inl v => if v = A.x then 0 else A.M u v
    | inl u,inr k => if k = 2 then (Pi.single A.carry 1 : ι → ℤ) u else A.M u A.x
    | inr k,inl v => if v = A.x then digit b k else 0
    | inr k,inr l => if k = l then 1 else 0

def oldCols (A : Stage ι m) (v : ι ⊕ Fin 3 → ℤ) : ι → ℤ :=
  Function.update (fun i => v (inl i)) A.x (v (inr 0) + v (inr 1))

theorem old_output (A : Stage ι m) (b : ℕ) (v : ι ⊕ Fin 3 → ℤ) :
    (fun i => (expanded A b *ᵥ v) (inl i)) =
      A.M *ᵥ oldCols A v + v (inr 2) • Pi.single A.carry (1:ℤ) := by
  funext i
  have h : ∀ j, A.M i j * oldCols A v j =
      (if j = A.x then 0 else A.M i j) * v (inl j) +
      if j = A.x then A.M i A.x * (v (inr 0) + v (inr 1)) else 0 := by
    intro j
    by_cases e : j = A.x
    · subst j
      simp [oldCols]
    · simp [oldCols,e]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply,Pi.smul_apply,
    smul_eq_mul, h, Finset.sum_add_distrib, Fin.sum_univ_three,expanded,Matrix.of_apply]
  simp
  ring

theorem new_output (A : Stage ι m) (b : ℕ) (v : ι ⊕ Fin 3 → ℤ) (k : Fin 3) :
    (expanded A b *ᵥ v) (inr k) = v (inr k) + digit b k * v (inl A.x) := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,expanded,Matrix.of_apply]
  simp [ite_mul,add_comm]

def nextEval (A : Stage ι m) : ((ι ⊕ Fin 3) → ℤ) →ₗ[ℤ] ℤ where
  toFun w := (m:ℤ) * (w (inr 0)+w (inr 1)) + w (inr 2) - A.E (fun i => w (inl i))
  map_add' v w := by
    rw [show (fun i => (v+w) (inl i)) =
      (fun i => v (inl i)) + (fun i => w (inl i)) from rfl, map_add]
    simp only [Pi.add_apply]
    ring
  map_smul' r v := by
    rw [show (fun i => (r • v) (inl i)) = r • (fun i => v (inl i)) from rfl,map_smul]
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul]
    ring

theorem next_unit (A : Stage ι m) :
    nextEval A (Pi.single (inr 2) 1) = 1 := by
  simp [nextEval]
  exact map_zero A.E

theorem next_value (A : Stage ι m) (b : ℕ) (v : ι ⊕ Fin 3 → ℤ) :
    nextEval A (expanded A b *ᵥ v) = ((2*m+b:ℕ):ℤ) * v (inl A.x) := by
  simp only [nextEval,LinearMap.coe_mk, AddHom.coe_mk,new_output,old_output,
    map_add,map_smul, A.unit, A.value, smul_eq_mul]
  simp [oldCols,digit]
  ring

theorem next_lifts (A : Stage ι m) (b : ℕ) (w : ι ⊕ Fin 3 → ℤ) (t : ℤ)
    (e : nextEval A w = ((2*m+b:ℕ):ℤ) * t) :
    ∃ v, v (inl A.x) = t ∧ expanded A b *ᵥ v = w := by
  let u := fun k => w (inr k) - digit b k * t
  let z := fun i => w (inl i)
  have h : A.E (z - u 2 • Pi.single A.carry 1) = (m:ℤ)*(u 0 + u 1) := by
    rw [map_sub,map_smul,A.unit,smul_eq_mul]
    simp [nextEval] at e
    simp [u,z,digit]
    linear_combination -e
  obtain ⟨v,hv,hm⟩ := A.lifts _ _ h
  let y : ι ⊕ Fin 3 → ℤ := Sum.elim (Function.update v A.x t) u
  have hy : y (inl A.x) = t := Function.update_self _ _ _
  have hcols : oldCols A y = v := by
    change Function.update (Function.update v A.x t) A.x (u 0 + u 1) = v
    rw [← hv]
    funext i
    by_cases hi : i = A.x
    · subst i
      rw [Function.update_self]
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]
  refine ⟨y,hy,?_⟩
  funext i
  cases i with
  | inl i =>
    have hs := old_output A b y
    rw [hcols,hm] at hs
    change _ = z i
    have h2 : y (inr 2) = u 2 := rfl
    rw [h2, sub_add_cancel] at hs
    exact congrFun hs i
  | inr k =>
    rw [new_output,hy]
    exact sub_add_cancel _ _

theorem next_zero (A : Stage ι m) (b : ℕ) (hp : 0 < 2*m+b)
    (v : ι ⊕ Fin 3 → ℤ) (e : expanded A b *ᵥ v = 0) : v = 0 := by
  have hv := next_value A b v
  rw [e,map_zero] at hv
  have ht := (mul_eq_zero.mp hv.symm).resolve_left
    (by exact_mod_cast (show 2*m+b ≠ 0 by omega))
  have hu : ∀ k, v (inr k) = 0 := by
    intro k
    have h := new_output A b v k
    rw [e,ht,mul_zero,add_zero] at h
    exact h.symm
  have hz := old_output A b v
  rw [e,hu,zero_smul,add_zero] at hz
  have hx := A.zero (oldCols A v) hz.symm
  funext i
  cases i with
  | inl i =>
    by_cases hi : i = A.x
    · subst i
      exact ht
    · simpa [oldCols,hi] using congrFun hx i
  | inr k => exact hu k

end B2.Binary
end

section

namespace B2.Binary

open Matrix Sum Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m b : ℕ}

def level (A : Stage ι m) : ι ⊕ Fin 3 → ℕ :=
  Sum.elim A.level (fun _ => Nat.log 2 m + 1)

def seat (A : Stage ι m) : ι ⊕ Fin 3 → Fin 3 := Sum.elim A.seat id

theorem next_narrow (A : Stage ι m) (i j : ι ⊕ Fin 3)
    (hl : level A i = level A j) (hs : seat A i = seat A j) : i = j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg inl (A.narrow i j hl hs)
    | inr j =>
      change A.level i = Nat.log 2 m + 1 at hl
      have := A.bounded i
      omega
  | inr i =>
    cases j with
    | inr j => exact congrArg inr (show i = j from hs)
    | inl j =>
      change Nat.log 2 m + 1 = A.level j at hl
      have := A.bounded j
      omega

theorem next_binary (A : Stage ι m) (hb : b < 2) (i j : ι ⊕ Fin 3) :
    expanded A b i j = 0 ∨ expanded A b i j = 1 := by
  rcases i with i|k <;> rcases j with j|l <;> simp only [expanded,of_apply]
  · split
    · exact Or.inl rfl
    · exact A.binary _ _
  · split
    · by_cases h : i = A.carry <;> simp [h]
    · exact A.binary _ _
  · unfold digit
    split_ifs <;> omega
  · split <;> simp

theorem next_localize (A : Stage ι m) (he : Nat.log 2 (2*m+b) = Nat.log 2 m + 1)
    (i j : ι ⊕ Fin 3) (hn : expanded A b i j ≠ 0) :
    if j = inl A.x then level A i = Nat.log 2 (2*m+b)
    else i = j ∨ level A i + 1 = level A j := by
  rcases i with i|k <;> rcases j with j|l <;> simp only [expanded,of_apply] at hn
  · by_cases hx : j = A.x
    · simp [hx] at hn
    · rw [ite_eq_right hx] at hn
      simpa [level,hx] using A.localize i j hn
  · simp only [reduceCtorEq, ↓reduceIte, false_or, level, Sum.elim_inl, Sum.elim_inr]
    by_cases hk : l = 2
    · have hc : i = A.carry := by
        by_contra e
        simp [hk,e] at hn
      rw [hc,A.top]
    · rw [ite_eq_right hk] at hn
      have hu := A.localize i A.x hn
      simpa using hu
  · by_cases hx : j = A.x
    · simp [hx,level,he]
    · simp [hx] at hn
  · have hk : k = l := by by_contra e; simp [e] at hn
    simp [hk]

def extend (A : Stage ι m) (hp : 0 < 2*m+b) (hb : b < 2)
    (he : Nat.log 2 (2*m+b) = Nat.log 2 m + 1) : Stage (ι ⊕ Fin 3) (2*m+b) where
  M := expanded A b
  x := inl A.x
  carry := inr 2
  level := level A
  seat := seat A
  bounded := by
    intro i
    rw [he]
    cases i with
    | inl i => exact (A.bounded i).trans (Nat.le_succ _)
    | inr k => exact le_rfl
  top := he.symm
  narrow := next_narrow A
  binary := next_binary A hb
  localize := next_localize A he
  E := nextEval A
  unit := next_unit A
  value := next_value A b
  lifts := next_lifts A b
  zero := next_zero A b hp

theorem stage (m : ℕ) (hm : 0 < m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Nonempty (Stage ι m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      exact ⟨Unit,inferInstance,inferInstance,⟨stageOne⟩⟩
    obtain ⟨ι,fi,di,⟨A⟩⟩ := ih (m/2) (by omega) (by omega)
    have he : 2*(m/2)+m%2 = m := by omega
    have hl : Nat.log 2 (2*(m/2)+m%2) = Nat.log 2 (m/2)+1 := by
      rw [he,Nat.log_div_base]
      have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ m by omega)
      omega
    have e := extend A (by omega : 0 < 2*(m/2)+m%2) (by omega) hl
    rw [he] at e
    exact ⟨ι ⊕ Fin 3,inferInstance,inferInstance,⟨e⟩⟩

def Layout (L : ℕ) (M : Matrix ι ι ℤ) : Prop :=
  ∃ row : ι → ℕ, (∀ i, row i < L) ∧
    (∀ a : ℕ, (univ.filter (fun i => row i = a)).card ≤ 3) ∧
    ∀ j, (univ.filter (fun i => M i j ≠ 0)).card ≤ 4 ∧
      ∃ a < L, ∀ i, M i j ≠ 0 → row i = a ∨ row i = a+1

theorem width (A : Stage ι m) (a : ℕ) :
    (univ.filter (fun i => A.level i = a)).card ≤ 3 := by
  let s := univ.filter (fun i => A.level i = a)
  have h : s.card ≤ (univ : Finset (Fin 3)).card := by
    apply card_le_card_of_injOn A.seat (fun i _ => mem_univ _)
    intro i hi j hj he
    exact A.narrow _ _ ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
  simpa only [card_univ,Fintype.card_fin] using h

theorem stage_layout (A : Stage ι m) (hm : 0 < m) :
    Layout (1 + (Nat.digits 2 m).length) A.M := by
  rw [Nat.length_digits _ _ (by decide) hm.ne']
  refine ⟨A.level,fun i => by have := A.bounded i; omega,width A,?_⟩
  intro j
  let a := if j = A.x then Nat.log 2 m else A.level j - 1
  have hshape : ∀ i, A.M i j ≠ 0 → A.level i = a ∨ (i = j ∧ A.level i = a+1) := by
    intro i hi
    have h := A.localize i j hi
    unfold a
    by_cases hj : j = A.x
    · rw [ite_eq_left hj] at h ⊢
      exact Or.inl h
    · rw [ite_eq_right hj] at h ⊢
      rcases h with e|e
      · subst i
        by_cases hz : A.level j = 0
        · exact Or.inl (by omega)
        · exact Or.inr ⟨rfl,by omega⟩
      · omega
  constructor
  · have hs : univ.filter (fun i => A.M i j ≠ 0) ⊆
        insert j (univ.filter (fun i => A.level i = a)) := by
      intro i hi
      rcases hshape i (mem_filter.mp hi).2 with e | ⟨e,_⟩
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e⟩)
      · exact mem_insert.mpr (Or.inl e)
    exact (card_le_card hs).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (width A a) 1))
  · exact ⟨a,by unfold a; have := A.bounded j; split <;> omega,
      fun i h => (hshape i h).imp_right And.right⟩

end B2.Binary
end

section

namespace B2.Binary

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

def Presents (M : Matrix ι ι ℤ) (L : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  M.det ≠ 0 ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧ Layout L M ∧
  Nonempty (((ι → ℤ) ⧸ LinearMap.range M.mulVecLin) ≃+ G)

theorem nonsingular {M : Matrix ι ι ℤ} (hz : ∀ v, M *ᵥ v = 0 → v = 0) : M.det ≠ 0 := by
  rw [← LinearMap.det_toLin']
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
    (Matrix.ker_toLin'_eq_bot_iff.mpr hz)

omit [DecidableEq ι] in
theorem column_quotient (M : Matrix ι ι ℤ)
    {G : Type*} [AddCommGroup G] (f : (ι → ℤ) →ₗ[ℤ] G)
    (hs : Function.Surjective f) (he : ∀ w, f w = 0 ↔ ∃ v, M *ᵥ v = w) :
    Nonempty (((ι → ℤ) ⧸ LinearMap.range M.mulVecLin) ≃+ G) := by
  have eq : LinearMap.range M.mulVecLin = LinearMap.ker f := by
    ext w
    exact (he w).symm
  rw [eq]
  exact ⟨(LinearMap.quotKerEquivOfSurjective f hs).toAddEquiv⟩

def modMap (A : Stage ι m) : (ι → ℤ) →ₗ[ℤ] ZMod m where
  toFun w := A.E w
  map_add' u v := by rw [map_add,Int.cast_add]
  map_smul' r v := by rw [map_smul,smul_eq_mul,Int.cast_mul,RingHom.id_apply,zsmul_eq_mul]

theorem mod_onto (A : Stage ι m) : Function.Surjective (modMap A) := by
  intro y
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective y
  refine ⟨t • Pi.single A.carry 1,?_⟩
  change ((A.E _ : ℤ) : ZMod m) = y
  rw [map_smul,A.unit,smul_eq_mul,mul_one,ht]

theorem mod_exact (A : Stage ι m) (w : ι → ℤ) :
    modMap A w = 0 ↔ ∃ v, A.M *ᵥ v = w := by
  change ((A.E w : ℤ) : ZMod m) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨v,_,he⟩ := A.lifts w t ht
    exact ⟨v,he⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v A.x,A.value v⟩

theorem cyclic (m : ℕ) (hm : 0 < m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : Matrix ι ι ℤ),
      Presents M (1+(Nat.digits 2 m).length) (ZMod m) := by
  obtain ⟨ι,fi,di,⟨A⟩⟩ := stage m hm
  exact ⟨ι,fi,di,A.M,nonsingular A.zero,A.binary,stage_layout A hm,
    column_quotient _ (modMap A) (mod_onto A) (mod_exact A)⟩

end B2.Binary
end

section

namespace B2.Binary

open Matrix Finset
open scoped DirectSum

section Layout

variable {κ : Type} [Fintype κ] [LinearOrder κ] (L : κ → ℕ)

def offset (i : κ) : ℕ := ∑ j ∈ univ.filter (fun j => j < i), L j

theorem offset_last (i : κ) : offset L i + L i ≤ ∑ j, L j := by
  unfold offset
  rw [add_comm,← sum_insert (by simp : i ∉ univ.filter (fun j => j < i))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)

theorem offset_strict {i j : κ} (h : i < j) : offset L i + L i ≤ offset L j := by
  unfold offset
  rw [add_comm,← sum_insert (by simp : i ∉ univ.filter (fun k => k < i))]
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
  intro k hk
  rcases mem_insert.mp hk with rfl | he
  · exact mem_filter.mpr ⟨mem_univ _,h⟩
  · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp he).2 h⟩

theorem offset_unique {i j : κ} {u v : ℕ}
    (hu : u < L i) (hv : v < L j) (he : offset L i + u = offset L j + v) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := offset_strict L h
    omega
  · exact h
  · have := offset_strict L h
    omega

variable {α : κ → Type} [∀ i, Fintype (α i)]

theorem block_layout (M : ∀ i, Matrix (α i) (α i) ℤ) (hs : ∀ i, Layout (L i) (M i)) :
    Layout (∑ i, L i) (Matrix.blockDiagonal' M) := by
  classical
  choose row hb hw hc using hs
  let r : (Σ i, α i) → ℕ := fun x => offset L x.1 + row x.1 x.2
  refine ⟨r,?_,?_,?_⟩
  · rintro ⟨i,x⟩
    exact lt_of_lt_of_le (Nat.add_lt_add_left (hb i x) (offset L i)) (offset_last L i)
  · intro a
    let s := univ.filter (fun x => r x = a)
    by_cases hn : s.Nonempty
    · obtain ⟨⟨i,x⟩,hx⟩ := hn
      have hi : offset L i + row i x = a := (mem_filter.mp hx).2
      have he : s ⊆ (univ.filter (fun y => row i y = row i x)).image (Sigma.mk i) := by
        rintro ⟨j,y⟩ hy
        have hj : offset L j + row j y = a := (mem_filter.mp hy).2
        have e := offset_unique L (hb i x) (hb j y) (hi.trans hj.symm)
        subst j
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
      exact (card_le_card he).trans (card_image_le.trans (hw i _))
    · change s.card ≤ 3
      rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      omega
  · rintro ⟨i,x⟩
    obtain ⟨h4,a,ha,hcol⟩ := hc i x
    constructor
    · have he : univ.filter (fun z => blockDiagonal' M z ⟨i,x⟩ ≠ 0) ⊆
            (univ.filter (fun y => M i y x ≠ 0)).image (Sigma.mk i) := by
        rintro ⟨j,y⟩ hy
        have hn := (mem_filter.mp hy).2
        by_cases eq : j = i
        · subst j
          rw [blockDiagonal'_apply_eq] at hn
          exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
        · exact (hn (blockDiagonal'_apply_ne M y x eq)).elim
      exact (card_le_card he).trans (card_image_le.trans h4)
    · refine ⟨offset L i + a,lt_of_lt_of_le (Nat.add_lt_add_left ha _) (offset_last L i),?_⟩
      rintro ⟨j,y⟩ hn
      by_cases eq : j = i
      · subst j
        rw [blockDiagonal'_apply_eq] at hn
        change offset L i + row i y = _ ∨ offset L i + row i y = _
        rcases hcol y hn with h | h <;> omega
      · exact (hn (blockDiagonal'_apply_ne M y x eq)).elim

end Layout

section Sum

variable {κ : Type} [Fintype κ] [LinearOrder κ] {α : κ → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {m : κ → ℕ}
  (A : ∀ i, Stage (α i) (m i))

def joined : Matrix (Σ i, α i) (Σ i, α i) ℤ :=
  blockDiagonal' (fun i => (A i).M)

theorem block_row (v : (Σ i, α i) → ℤ) (i : κ) (x : α i) :
    (joined A *ᵥ v) ⟨i,x⟩ = ((A i).M *ᵥ fun y => v ⟨i,y⟩) x := by
  simp only [joined,mulVec,dotProduct,Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ he
    exact Finset.sum_eq_zero fun y _ => by rw [blockDiagonal'_apply_ne _ _ _ he.symm,zero_mul]
  · simp

theorem joined_zero (v : (Σ i, α i) → ℤ) (h : joined A *ᵥ v = 0) : v = 0 := by
  funext ⟨i,x⟩
  have he : (A i).M *ᵥ (fun y => v ⟨i,y⟩) = 0 := by
    funext y
    rw [← block_row A v i y,h]
    rfl
  exact congrFun ((A i).zero _ he) x

omit [Fintype κ] in
theorem joined_binary (x y : Σ i, α i) : joined A x y = 0 ∨ joined A x y = 1 := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  by_cases e : i = j
  · subst j
    rw [joined,blockDiagonal'_apply_eq]
    exact (A i).binary _ _
  · exact Or.inl (blockDiagonal'_apply_ne _ _ _ e)

def productMap : ((Σ i, α i) → ℤ) →ₗ[ℤ] ((i : κ) → ZMod (m i)) :=
  LinearMap.pi (fun i => (modMap (A i)).comp (LinearMap.funLeft ℤ ℤ (Sigma.mk i)))

omit [Fintype κ] [LinearOrder κ] in
theorem product_onto : Function.Surjective (productMap A) := by
  intro y
  choose v hv using fun i => mod_onto (A i) (y i)
  exact ⟨fun x => v x.1 x.2, funext hv⟩

theorem product_exact (w : (Σ i, α i) → ℤ) :
    productMap A w = 0 ↔ ∃ v, joined A *ᵥ v = w := by
  constructor
  · intro h
    have he : ∀ i, ∃ v, (A i).M *ᵥ v = (fun y => w ⟨i,y⟩) :=
      fun i => (mod_exact (A i) _).mp (congrFun h i)
    choose v hv using he
    refine ⟨fun x => v x.1 x.2,?_⟩
    funext ⟨i,x⟩
    rw [block_row]
    exact congrFun (hv i) x
  · rintro ⟨v,rfl⟩
    funext i
    apply (mod_exact (A i) (fun y => (joined A *ᵥ v) ⟨i,y⟩)).mpr
    exact ⟨fun x => v ⟨i,x⟩,funext (fun x => (block_row A v i x).symm)⟩

theorem joined_presents (hm : ∀ i, 0 < m i) :
    Presents (joined A) (∑ i, (1 + (Nat.digits 2 (m i)).length)) (⨁ i, ZMod (m i)) := by
  obtain ⟨e⟩ := column_quotient (joined A) (productMap A) (product_onto A) (product_exact A)
  exact ⟨nonsingular (joined_zero A), joined_binary A,
    block_layout _ (fun i => (A i).M) (fun i => stage_layout (A i) (hm i)),
    ⟨e.trans (DirectSum.addEquivProd _).symm⟩⟩

end Sum

open scoped DirectSum in
theorem presentation {κ : Type} [Fintype κ] (m : κ → ℕ) (hm : ∀ i, 2 ≤ m i) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : Matrix ι ι ℤ),
      Presents M (∑ i, (1 + (Nat.digits 2 (m i)).length)) (⨁ i, ZMod (m i)) := by
  let e := Fintype.equivFin κ
  let : LinearOrder κ := LinearOrder.lift' e e.injective
  have hp : ∀ i, 0 < m i := fun i => (by have := hm i; omega)
  choose α fi di ha using fun i => stage (m i) (hp i)
  let : ∀ i, Fintype (α i) := fi
  let : ∀ i, DecidableEq (α i) := di
  let A : ∀ i, Stage (α i) (m i) := fun i => Classical.choice (ha i)
  exact ⟨Σ i, α i,inferInstance,inferInstance,joined A,joined_presents A hp⟩

end B2.Binary
end

section

namespace B3Address
open B2.Binary Finset
open scoped DirectSum

theorem sizedStage (m : ℕ) (hm : 0 < m) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
      Nonempty (Stage I m) ∧ Fintype.card I = 3 * (1 + Nat.log 2 m) - 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · subst m
      exact ⟨Unit, inferInstance, inferInstance, ⟨stageOne⟩, by simp⟩
    obtain ⟨I, fi, di, ⟨A⟩, hI⟩ := ih (m / 2) (by omega) (by omega)
    have hd : 2 * (m / 2) + m % 2 = m := by omega
    have hl : Nat.log 2 m = Nat.log 2 (m / 2) + 1 := by
      rw [Nat.log_div_base]
      have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ m by omega)
      omega
    have B := extend A (by omega : 0 < 2 * (m / 2) + m % 2) (by omega)
      (by rw [hd, hl])
    rw [hd] at B
    refine ⟨I ⊕ Fin 3, inferInstance, inferInstance, ⟨B⟩, ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, hI, hl]
    omega

theorem tightLayout {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : Stage I m) (hm : 0 < m) : Layout (1 + Nat.log 2 m) A.M := by
  obtain ⟨_, _, _, hsize⟩ := stage_layout A hm
  refine ⟨A.level, fun i ↦ by have := A.bounded i; omega, width A, ?_⟩
  intro j
  refine ⟨(hsize j).1, if j = A.x then Nat.log 2 m else A.level j - 1,
    by have := A.bounded j; split <;> omega, ?_⟩
  intro i hi
  have h := A.localize i j hi
  by_cases hj : j = A.x
  · rw [ite_eq_left hj] at h ⊢
    exact Or.inl h
  · rw [ite_eq_right hj] at h ⊢
    rcases h with rfl | e <;> omega

theorem binary {J : Type} [Fintype J] (m : J → ℕ) (hm : ∀ j, 2 ≤ m j) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (M : Matrix I I ℤ),
      Fintype.card I = (∑ j, (3 * (1 + Nat.log 2 (m j)) - 2)) ∧
      Presents M (∑ j, (1 + Nat.log 2 (m j))) (⨁ j, ZMod (m j)) := by
  let e := Fintype.equivFin J
  let : LinearOrder J := LinearOrder.lift' e e.injective
  have hp : ∀ j, 0 < m j := fun j ↦ by have := hm j; omega
  choose α fi di h using fun j ↦ sizedStage (m j) (hp j)
  let : ∀ j, Fintype (α j) := fi
  let : ∀ j, DecidableEq (α j) := di
  let A : ∀ j, Stage (α j) (m j) := fun j ↦ Classical.choice (h j).1
  obtain ⟨hd, hb, _, hc⟩ := joined_presents A hp
  refine ⟨Σ j, α j, inferInstance, inferInstance, joined A, ?_,
    hd, hb, block_layout _ (fun j ↦ (A j).M) (fun j ↦ tightLayout (A j) (hp j)), hc⟩
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun j _ ↦ (h j).2

end B3Address
end

section

noncomputable section
namespace B3Address.Example
open B2.Binary Finset Sum Matrix
open scoped DirectSum

abbrev X := Unit ⊕ Fin 3

def rows : Fin 4 ≃ X :=
  Equiv.ofBijective ![inl (), inr 0, inr 1, inr 2] (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide, by simp [X]⟩)

def cols : Fin 4 ≃ X :=
  Equiv.ofBijective ![inr 0, inr 1, inr 2, inl ()] (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide, by simp [X]⟩)

theorem table (b : ℕ) : (expanded stageOne b).submatrix rows cols =
    !![(1 : ℤ),1,1,0; 1,0,0,1; 0,1,0,1; 0,0,1,(b : ℤ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def stage2 (b : ℕ) (hb : b < 2) : Stage X (2 + b) :=
  extend stageOne (b := b) (by omega) hb (by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide)

theorem twoBits (b : ℕ) (hb : b < 2) :
    Presents (expanded stageOne b) 2 (ZMod (2 + b)) := by
  let A := stage2 b hb
  have hl := tightLayout A (by omega)
  rw [show 1 + Nat.log 2 (2 + b) = 2 by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide] at hl
  exact ⟨nonsingular A.zero, A.binary, hl,
    column_quotient _ (modMap A) (mod_onto A) (mod_exact A)⟩

variable {s : ℕ}

abbrev Copies (s : ℕ) := Σ _ : Fin s, X

def row (i : Copies s) : ℕ := 2 * i.1.val + (stage2 0 (by decide)).level i.2

def blocks (s : ℕ) : Matrix (Copies s) (Copies s) ℤ :=
  blockDiagonal' (fun _ : Fin s ↦ expanded stageOne 0)

theorem elementary (s : ℕ) :
    Presents (blocks s) (2 * s) (⨁ _ : Fin s, ZMod 2) := by
  let A : Fin s → Stage X 2 := fun _ ↦ stage2 0 (by decide)
  obtain ⟨hd, hb, _, hc⟩ := joined_presents A (fun _ ↦ by decide)
  have hl := block_layout (fun _ : Fin s ↦ 2) (fun _ ↦ expanded stageOne 0)
    (fun _ ↦ (twoBits 0 (by decide)).2.2.1)
  rw [show (∑ _ : Fin s, (2 : ℕ)) = 2 * s by simp [Nat.mul_comm]] at hl
  exact ⟨hd, hb, hl, hc⟩

theorem short (x : X) : (stage2 0 (by decide)).level x ≤ 1 := by
  exact ((stage2 0 (by decide)).bounded x).trans (by decide)

theorem occupied (s : ℕ) :
    (∀ a < 2 * s, ∃ i : Copies s, row i = a) ∧
    (∀ i : Copies s, row i < 2 * s) ∧
    (∀ a, (univ.filter fun i : Copies s ↦ row i = a).card ≤ 3) ∧
    ∀ j : Copies s, ∃ a < 2 * s,
      ∀ i, blocks s i j ≠ 0 → row i = a ∨ row i = a + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    let j : Fin s := ⟨a / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one a with he | he
    · refine ⟨⟨j, inl ()⟩, ?_⟩
      change 2 * (a / 2) + 0 = a
      omega
    · refine ⟨⟨j, inr 0⟩, ?_⟩
      change 2 * (a / 2) + (Nat.log 2 1 + 1) = a
      rw [Nat.log_one_right]
      omega
  · rintro ⟨j, x⟩
    change 2 * j.val + (stage2 0 (by decide)).level x < _
    have := short x
    omega
  · intro a
    let A := stage2 0 (by decide)
    refine le_trans ?_ (show (univ : Finset (Fin 3)).card ≤ 3 by simp)
    apply card_le_card_of_injOn (fun i : Copies s ↦ A.seat i.2) (fun _ _ ↦ mem_univ _)
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy he
    have hi : 2 * i.val + A.level x = a := (mem_filter.mp hx).2
    have hj : 2 * j.val + A.level y = a := (mem_filter.mp hy).2
    have hx' : A.level x ≤ 1 := short x
    have hy' : A.level y ≤ 1 := short y
    have eq : i = j := by omega
    subst j
    exact congrArg (Sigma.mk i) (A.narrow x y (by omega) he)
  · rintro ⟨j, y⟩
    refine ⟨2 * j.val, by omega, ?_⟩
    rintro ⟨i, x⟩ h
    have he : i = j := by
      by_contra hn
      exact h (blockDiagonal'_apply_ne _ _ _ hn)
    subst i
    change 2 * j.val + (stage2 0 (by decide)).level x = _ ∨
      2 * j.val + (stage2 0 (by decide)).level x = _
    have := short x
    omega

end B3Address.Example
end
end

section

namespace B2.Encoding

open Finset
abbrev Bit := Fin 11 ⊕ (Fin 2 × Fin 3)
abbrev Tag := Finset Bit
abbrev Pattern := Bit → Fin 3

theorem bit_count : Fintype.card Bit = 17 := by simp [Bit]
def literal (U : Tag) (i : Bit) : Fin 3 := if i ∈ U then 1 else 0
def wild (W : Tag) (i : Bit) : Fin 3 := if i ∈ W then 2 else 0
def triple (U : Tag) (i : Bit) (b : Fin 3) : ℤ :=
  if b = 2 then -1 else if b = literal U i then 1 else 0
def discrete (U : Tag) (v : Pattern) : ℤ := ∏ i, triple U i (v i)

theorem literal_eval (U V : Tag) : discrete U (literal V) = if U = V then 1 else 0 := by
  unfold discrete
  split
  next h =>
    subst V
    exact prod_eq_one fun i _ => by by_cases hi : i ∈ U <;> simp [triple,literal,hi]
  next h =>
    have h' : ¬ ∀ i, i ∈ U ↔ i ∈ V := fun e => h (ext e)
    obtain ⟨i,hi⟩ := not_forall.mp h'
    apply prod_eq_zero (f:=fun j => triple U j (literal V j)) (mem_univ i)
    by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;> simp [triple,literal,hu,hv] at hi ⊢

theorem wild_eval (U W : Tag) :
    discrete U (wild W) = if U ⊆ W then (-1)^W.card else 0 := by
  unfold discrete
  split
  next h =>
    calc
      _ = ∏ i : Bit, (if i ∈ W then (-1 : ℤ) else 1) := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ W
        · simp [wild,triple,hi]
        · have hu : i ∉ U := fun hu => hi (h hu)
          simp [wild,triple,literal,hi,hu]
      _ = _ := by rw [prod_ite_mem univ W (fun _ => (-1 : ℤ)),univ_inter,prod_const]
  next h =>
    obtain ⟨i,hu,hw⟩ := not_subset.mp h
    exact prod_eq_zero (f:=fun j => triple U j (wild W j)) (mem_univ i) (by simp [triple,wild,literal,hu,hw])

def parity (i : ℕ) : Fin 2 := ⟨i%2,Nat.mod_lt _ (by decide)⟩
def mark (c : Fin 11) (i : ℕ) (a : Fin 3) : Tag := {Sum.inl c,Sum.inr (parity i,a)}

theorem mark_left {c d : Fin 11} {i : ℕ} {a : Fin 3} :
    Sum.inl d ∈ mark c i a ↔ d = c := by simp [mark]

theorem mark_right {c : Fin 11} {i j : ℕ} {a b : Fin 3} :
    Sum.inr (parity j,b) ∈ mark c i a ↔ parity j = parity i ∧ b = a := by simp [mark]

theorem seats {ι : Type} [Fintype ι] (ρ : ι → ℕ)
    (h : ∀ i, (univ.filter fun k => ρ k = i).card ≤ 3) :
    ∃ seat : ι → Fin 3, ∀ i j, ρ i = ρ j → seat i = seat j → i = j := by
  let A (i : ℕ) := univ.filter fun k => ρ k = i
  have he (i : ℕ) : Nonempty (↥(A i) ↪ Fin 3) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact h i)
  let f (i : ℕ) := Classical.choice (he i)
  let seat (k : ι) := f (ρ k) ⟨k,by simp [A]⟩
  have eq (k : ι) (i : ℕ) (hk : ρ k = i) :
      seat k = f i ⟨k,by simp [A,hk]⟩ := by subst i; rfl
  refine ⟨seat,?_⟩
  intro i j e ha
  rw [eq i _ e,eq j _ rfl] at ha
  exact congrArg Subtype.val ((f _).injective ha)

end B2.Encoding
end

section

namespace B3Address
open Finset B2.Encoding
open scoped Kronecker

variable {I R C C' : Type} {L p : ℕ}

def Layered [Fintype I] (L p : ℕ) (M : Matrix I I ℤ) : Prop :=
  ∃ row : I → ℕ, (∀ i, row i < L) ∧
    (∀ a, (univ.filter fun i ↦ row i = a).card ≤ p) ∧
    ∀ j, ∃ a < L, ∀ i, M i j ≠ 0 → row i = a ∨ row i = a + 1

def Windows (L : ℕ) (D : Matrix R C ℤ) : Prop :=
  ∃ e : Fin L ↪ R, ∀ a < L, ∃ c, ∀ x : Fin L,
    D (e x) c = if x.val = a ∨ x.val = a + 1 then 1 else 0

def AllSubsets {n : ℕ} (E : Matrix (Fin n) C' ℤ) : Prop :=
  ∀ S : Finset (Fin n), ∃ c, ∀ x, E x c = if x ∈ S then 1 else 0

theorem layerSeats [Fintype I] (row : I → ℕ)
    (h : ∀ a, (univ.filter fun i ↦ row i = a).card ≤ p) :
    ∃ f : I → Fin p, ∀ i j, row i = row j → f i = f j → i = j := by
  let A (a : ℕ) := univ.filter fun i ↦ row i = a
  have emb (a : ℕ) : Nonempty (↥(A a) ↪ Fin p) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe, Fintype.card_fin]; exact h a)
  let e (a : ℕ) := Classical.choice (emb a)
  let f (i : I) := e (row i) ⟨i, by simp [A]⟩
  have atLayer (i : I) (a : ℕ) (hi : row i = a) :
      f i = e a ⟨i, by simp [A, hi]⟩ := by subst a; rfl
  refine ⟨f, ?_⟩
  intro i j hij he
  rw [atLayer i _ hij, atLayer j _ rfl] at he
  exact congrArg Subtype.val ((e _).injective he)

def tag (row : I → ℕ) (f : I → Fin p) (i : I) : Fin (2 * p) :=
  finProdFinEquiv (parity (row i), f i)

theorem tag_injective {row : I → ℕ} {f : I → Fin p}
    (hf : ∀ i j, row i = row j → f i = f j → i = j) {a : ℕ} {i j : I}
    (hi : row i = a ∨ row i = a + 1) (hj : row j = a ∨ row j = a + 1)
    (he : tag row f i = tag row f j) : i = j := by
  have e := finProdFinEquiv.injective he
  have ep : row i % 2 = row j % 2 := congrArg (fun x ↦ x.1.val) e
  exact hf _ _ (by omega) (congrArg Prod.snd e)

theorem windowMinor [Fintype I] [DecidableEq I] {M : Matrix I I ℤ}
    {D : Matrix R C ℤ} {E : Matrix (Fin (2 * p)) C' ℤ}
    (hd : M.det ≠ 0) (hb : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hl : Layered L p M) (hw : Windows L D) (hs : AllSubsets E) :
    ∃ (rows : I ↪ R × Fin (2 * p)) (cols : I ↪ C × C'),
      (D ⊗ₖ E).submatrix rows cols = M := by
  obtain ⟨row, hr, hp, hc⟩ := hl
  obtain ⟨f, hf⟩ := layerSeats row hp
  obtain ⟨e, hw⟩ := hw
  let addr (i : I) : Fin L := ⟨row i, hr i⟩
  let rows : I ↪ R × Fin (2 * p) :=
    ⟨fun i ↦ (e (addr i), tag row f i), by
      intro i j h
      have he : row i = row j := congrArg Fin.val (e.injective (congrArg Prod.fst h))
      exact tag_injective hf (Or.inl he) (Or.inl rfl) (congrArg Prod.snd h)⟩
  have column (j : I) : ∃ c : C × C', ∀ i, (D ⊗ₖ E) (rows i) c = M i j := by
    obtain ⟨a, ha, supp⟩ := hc j
    obtain ⟨c, hD⟩ := hw a ha
    let S := (univ.filter fun k ↦ M k j ≠ 0).image (tag row f)
    obtain ⟨d, hE⟩ := hs S
    refine ⟨(c, d), ?_⟩
    intro i
    change D (e (addr i)) c * E (tag row f i) d = M i j
    rw [hD, hE]
    change (if row i = a ∨ row i = a + 1 then (1 : ℤ) else 0) * _ = _
    by_cases hi : row i = a ∨ row i = a + 1
    · have mem : tag row f i ∈ S ↔ M i j ≠ 0 := by
        constructor
        · intro ht
          obtain ⟨k, hk, he⟩ := mem_image.mp ht
          have hn := (mem_filter.mp hk).2
          have eq := tag_injective hf (supp k hn) hi he
          exact eq ▸ hn
        · intro hn
          exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
      simp only [ite_eq_left hi, one_mul, mem]
      rcases hb i j with h | h <;> simp [h]
    · rw [ite_eq_right hi, zero_mul]
      exact (show M i j = 0 by by_contra hn; exact hi (supp i hn)).symm
  choose col he using column
  have hinj : Function.Injective col := by
    intro i j h
    by_contra hn
    apply hd
    apply Matrix.det_zero_of_column_eq hn
    intro k
    rw [← he i k, ← he j k, h]
  exact ⟨rows, ⟨col, hinj⟩, Matrix.ext fun i j ↦ he j i⟩

end B3Address
end

section

namespace B3Address
open Equiv
open scoped Kronecker

variable {I R C C' : Type} {t p L : ℕ}

def UnitPairs (t : ℕ) (D : Matrix R C ℤ) : Prop :=
  ∃ e : Perm (Fin (t + 1)) ↪ R, ∀ σ,
    (∃ c, ∀ ρ, D (e ρ) c = if ρ = σ then 1 else 0) ∧
    ∀ τ, Adjacent σ τ → ∃ c, ∀ ρ, D (e ρ) c = if ρ = σ ∨ ρ = τ then 1 else 0

theorem permutationWindows {D : Matrix R C ℤ} (hL : L ≤ (t + 1).factorial)
    (hp : UnitPairs t D) : Windows L D := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨π, hπ⟩ := listing t
  let f : Fin L ↪ Perm (Fin (t + 1)) :=
    ⟨fun x ↦ π (x.castLE hL), fun _ _ h ↦ Fin.ext (congrArg (@Fin.val (t + 1).factorial) (π.injective h))⟩
  refine ⟨f.trans u, ?_⟩
  intro a ha
  let i : Fin L := ⟨a, ha⟩
  by_cases hj : a + 1 < L
  · let j : Fin L := ⟨a + 1, hj⟩
    have hs : Adjacent (f i) (f j) := hπ (i.castLE hL) (j.castLE hL) rfl
    obtain ⟨c, hc⟩ := (hu (f i)).2 _ hs
    refine ⟨c, fun x ↦ ?_⟩
    change D (u (f x)) c = _
    simp only [hc, f.injective.eq_iff]
    simp only [i, j, Fin.ext_iff]
  · obtain ⟨c, hc⟩ := (hu (f i)).1
    refine ⟨c, fun x ↦ ?_⟩
    have hn : x.val ≠ a + 1 := by omega
    change D (u (f x)) c = _
    simp only [hc, f.injective.eq_iff]
    simp only [i, Fin.ext_iff, hn, or_false]

variable [Fintype I] [DecidableEq I] {M : Matrix I I ℤ}

theorem permutationMinor {D : Matrix R C ℤ} {E : Matrix (Fin (2 * p)) C' ℤ}
    (hd : M.det ≠ 0) (hb : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hl : Layered L p M) (hL : L ≤ (t + 1).factorial)
    (hD : UnitPairs t D) (hE : AllSubsets E) :
    ∃ (rows : I ↪ R × Fin (2 * p)) (cols : I ↪ C × C'),
      (D ⊗ₖ E).submatrix rows cols = M :=
  windowMinor hd hb hl (permutationWindows hL hD) hE

omit [DecidableEq I] in
theorem layered_of_layout (hl : B2.Binary.Layout L M) : Layered L 3 M := by
  obtain ⟨r, hr, hw, hc⟩ := hl
  exact ⟨r, hr, hw, fun j ↦ (hc j).2⟩

end B3Address
end

section

noncomputable section
namespace B3Address
open F1 B3Deletion B3Deletion.Parking
open scoped Classical DirectSum

section Projections
variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {A : CoxeterMatrix B} {cs : CoxeterSystem A W} (χ : F9.Bicolouring cs)

def PairProjection (t : ℕ) : Prop :=
  ∃ (R C : Type) (D : Matrix R C ℤ), Nonempty (SignedProjection χ D) ∧ UnitPairs t D

def BinaryProjection (n : ℕ) : Prop :=
  ∃ (C : Type) (E : Matrix (Fin n) C ℤ), Nonempty (SignedProjection χ E) ∧ AllSubsets E

theorem binaryProjection_of_masks {n : ℕ}
    (h : Nonempty (SignedProjection χ
      (Matrix.of fun (i : Fin n) (S : Finset (Fin n)) ↦ if i ∈ S then (1 : ℤ) else 0))) :
    BinaryProjection χ n :=
  ⟨_, _, h, fun S ↦ ⟨S, fun _ ↦ rfl⟩⟩

theorem rankOnePairs (h : Fintype.card B = 1) : PairProjection χ 1 := by
  obtain ⟨P⟩ := rankOne χ h (by decide : 2 ≤ 3)
  let e : Equiv.Perm (Fin 2) ≃ Fin 2 := Fintype.equivOfCardEq (by
    rw [Fintype.card_perm, Fintype.card_fin]; decide)
  refine ⟨_, _, _, ⟨P⟩, e.toEmbedding, ?_⟩
  intro σ
  constructor
  · exact ⟨some (e σ), fun ρ ↦ by simp [units]⟩
  · rintro τ ⟨i, j, hij, rfl⟩
    have ne : σ ≠ σ * Equiv.swap i j := by
      intro hσ
      have he : σ i = σ j := by
        simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
          congrArg (fun π : Equiv.Perm (Fin 2) ↦ π i) hσ
      have eq := σ.injective he
      omega
    refine ⟨none, fun ρ ↦ ?_⟩
    have cover : ρ = σ ∨ ρ = σ * Equiv.swap i j := by
      have hne := e.injective.ne ne
      have he : e ρ = e σ ∨ e ρ = e (σ * Equiv.swap i j) := by omega
      exact he.imp (fun h ↦ e.injective h) (fun h ↦ e.injective h)
    simp [units, cover]

end Projections

def pivot (t u : ℕ) : Fin (t + u + 1) := ⟨t, by omega⟩

variable {W : Type} [Group W] [Finite W] {t p L : ℕ}

theorem address {cs : CoxeterSystem (CoxeterMatrix.A (t + 2 * p + 1)) W}
    (χ : F9.Bicolouring cs) (ht : 1 ≤ t)
    (ha : 2 ≤ t → PairProjection (leftRun χ (pivot t (2 * p))) t)
    (he : BinaryProjection (rightRun χ (pivot t (2 * p))) (2 * p))
    {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℤ}
    (hd : M.det ≠ 0) (hb : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hl : Layered L p M) (hL : L ≤ (t + 1).factorial) :
    ∃ T, GivesDeletion (complex χ) T (t + 2 * p : ℕ) M := by
  have h : PairProjection (leftRun χ (pivot t (2 * p))) t := by
    by_cases h : t = 1
    · subst t
      exact rankOnePairs _ (leftSize _)
    · exact ha (by omega)
  obtain ⟨R, C, D, ⟨A⟩, hD⟩ := h
  obtain ⟨C', E, ⟨B⟩, hE⟩ := he
  obtain ⟨rows, cols, hM⟩ := permutationMinor hd hb hl hL hD hE
  exact twoSigned χ (pivot t (2 * p)) A B rows cols hM hd

theorem binaryDeletion {G : Type*} [AddCommGroup G] {J : Type} [Fintype J]
    (m : J → ℕ) (hm : ∀ j, 2 ≤ m j) (e : G ≃+ ⨁ j, ZMod (m j))
    {cs : CoxeterSystem (CoxeterMatrix.A (t + 7)) W}
    (χ : F9.Bicolouring cs) (ht : 1 ≤ t)
    (ha : 2 ≤ t → PairProjection (leftRun χ (pivot t 6)) t)
    (he : BinaryProjection (rightRun χ (pivot t 6)) 6)
    (hL : (∑ j, (1 + Nat.log 2 (m j))) ≤ (t + 1).factorial) :
    OnModel G χ := by
  obtain ⟨I, fi, di, M, _, hd, hb, hl, ⟨hq⟩⟩ := binary m hm
  have h := address (p := 3) χ ht ha he hd hb (layered_of_layout hl) hL
  exact prescribed χ h (hq.trans e.symm)

end B3Address
end
end

section

noncomputable section
namespace B3Address
open B3Deletion.Parking Equiv
open scoped Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {A : CoxeterMatrix B}
  {cs : CoxeterSystem A W} (χ : F9.Bicolouring cs) {t : ℕ}

theorem pairViaPerm (ht : 1 ≤ t) (hc : Fintype.card B = t)
    (e : W ≃* Perm (Fin (t + 1)))
    (he : ∀ i : Fin t, ∃ b, e (cs.simple b) = swap i.castSucc i.succ) :
    PairProjection χ t := by
  let := Fintype.ofFinite W
  let P := Perm (Fin (t + 1))
  let C := {p : P × P // Adjacent p.1 p.2}
  let D : Matrix P (P ⊕ C) ℤ := Matrix.of fun x c ↦ Sum.elim (Sheet.delta x)
    (fun a : C ↦ Sheet.delta x a.val.1 + Sheet.delta x a.val.2) c
  have hD : Nonempty (SignedProjection χ D) := by
    apply Sheet.adjacent χ (d := t - 1) (by omega) e.symm.toEquiv.toEmbedding
    rintro (σ|⟨⟨σ, τ⟩, i, j, hij, h⟩)
    · exact Or.inl ⟨σ, fun _ ↦ rfl⟩
    · let a : Fin t := ⟨i.val, by omega⟩
      obtain ⟨b, hb⟩ := he a
      refine Or.inr ⟨σ, τ, b, ?_, fun _ ↦ rfl⟩
      change e.symm σ * _ = e.symm τ
      apply e.injective
      change τ = σ * swap i j at h
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hb,
        show a.castSucc = i from Fin.ext rfl, show a.succ = j from Fin.ext hij, h]
  refine ⟨P, P ⊕ C, D, hD, Function.Embedding.refl _, fun σ ↦ ?_⟩
  constructor
  · refine ⟨Sum.inl σ, fun x ↦ ?_⟩
    change Sheet.delta x σ = _
    simp [Sheet.delta]
  · intro τ h
    refine ⟨Sum.inr ⟨(σ, τ), h⟩, fun x ↦ ?_⟩
    have ne : σ ≠ τ := by
      obtain ⟨i, j, hij, rfl⟩ := h
      intro eq
      have h' : σ i = σ j := by
        simpa only [Perm.mul_apply, swap_apply_left] using
          congrArg (fun p : Perm (Fin (t + 1)) ↦ p i) eq
      have := σ.injective h'
      omega
    change Sheet.delta x σ + Sheet.delta x τ = _
    by_cases hx : x = σ
    · subst x
      simp [Sheet.delta, ne]
    · simp [Sheet.delta, hx]

theorem masks (ht : 1 ≤ t) (hc : Fintype.card B = t) : BinaryProjection χ t := by
  let := Fintype.ofFinite W
  obtain ⟨r⟩ : Nonempty (Fin t ↪ B) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, hc])
  apply binaryProjection_of_masks
  apply Sheet.binary χ (d := t - 1) (by omega) r
  intro i j
  simp only [Matrix.of_apply]
  split <;> simp

end B3Address
end
end

section

namespace B3Address
open Matrix Finset B2.Binary
open scoped DirectSum

def offDiagonal (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of 1 - 1

theorem completeGraph (m : ℕ) :
    offDiagonal m = (SimpleGraph.completeGraph (Fin (m + 1))).adjMatrix ℤ :=
  (SimpleGraph.adjMatrix_completeGraph_eq_of_one_sub_one _ _).symm

theorem offDiagonal_apply {m : ℕ} (i j : Fin (m + 1)) :
    offDiagonal m i j = if i = j then 0 else 1 := by
  simp only [offDiagonal, Matrix.sub_apply, Matrix.of_apply, Pi.one_apply, Matrix.one_apply]
  split <;> simp

theorem offDiagonal_vec {m : ℕ} (x : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    (offDiagonal m *ᵥ x) i = (∑ j, x j) - x i := by
  rw [offDiagonal, sub_mulVec, one_mulVec]
  simp [mulVec, dotProduct]

theorem offDiagonal_sum {m : ℕ} (x : Fin (m + 1) → ℤ) :
    ∑ i, (offDiagonal m *ᵥ x) i = (m : ℤ) * ∑ i, x i := by
  simp only [offDiagonal_vec, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem offDiagonal_zero {m : ℕ} (hm : 0 < m) (x : Fin (m + 1) → ℤ)
    (h : offDiagonal m *ᵥ x = 0) : x = 0 := by
  have he := (offDiagonal_sum x).symm
  rw [h] at he
  have hs : ∑ j, x j = 0 := (mul_eq_zero.mp (show (m : ℤ) * ∑ i, x i = 0 by
    simpa using he)).resolve_left (by omega)
  funext i
  have hi := offDiagonal_vec x i
  rw [h, hs] at hi
  simpa using hi.symm

def residue (m : ℕ) : (Fin (m + 1) → ℤ) →ₗ[ℤ] ZMod m where
  toFun x := ((∑ i, x i : ℤ) : ZMod m)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [zsmul_eq_mul, ← Finset.mul_sum]

theorem residue_onto (m : ℕ) : Function.Surjective (residue m) := by
  intro y
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective y
  exact ⟨Pi.single 0 k, by simp [residue, Pi.single_apply, hk]⟩

theorem residue_exact {m : ℕ} (y : Fin (m + 1) → ℤ) :
    residue m y = 0 ↔ ∃ x, offDiagonal m *ᵥ x = y := by
  change ((∑ i, y i : ℤ) : ZMod m) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨fun i ↦ k - y i, ?_⟩
    funext i
    rw [offDiagonal_vec, sum_sub_distrib, hk, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  · rintro ⟨x, rfl⟩
    exact ⟨∑ i, x i, offDiagonal_sum x⟩

theorem cyclicQuotient {m : ℕ} (hm : 0 < m) :
    (offDiagonal m).det ≠ 0 ∧
    Nonempty (((Fin (m + 1) → ℤ) ⧸ LinearMap.range (offDiagonal m).mulVecLin) ≃+ ZMod m) :=
  ⟨nonsingular (offDiagonal_zero hm), column_quotient _ _ (residue_onto m) residue_exact⟩

section Families
variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type}
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {G : J → Type*} [∀ j, AddCommGroup (G j)]
  (D : ∀ j, Matrix (I j) (I j) ℤ)

omit [∀ j, DecidableEq (I j)] in
theorem blockProduct (x : (Σ j, I j) → ℤ) (j : J) (i : I j) :
    (blockDiagonal' D *ᵥ x) ⟨j, i⟩ = (D j *ᵥ fun a ↦ x ⟨j, a⟩) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hne
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [blockDiagonal'_apply_ne _ _ _ hne.symm, zero_mul]
  · simp

theorem blockQuotient (f : ∀ j, (I j → ℤ) →ₗ[ℤ] G j)
    (hz : ∀ j x, D j *ᵥ x = 0 → x = 0)
    (ho : ∀ j, Function.Surjective (f j))
    (he : ∀ j y, f j y = 0 ↔ ∃ x, D j *ᵥ x = y) :
    (blockDiagonal' D).det ≠ 0 ∧
    Nonempty ((((Σ j, I j) → ℤ) ⧸ LinearMap.range (blockDiagonal' D).mulVecLin) ≃+ ⨁ j, G j) := by
  let F : ((Σ j, I j) → ℤ) →ₗ[ℤ] ((j : J) → G j) :=
    LinearMap.pi (fun j ↦ (f j).comp (LinearMap.funLeft ℤ ℤ (Sigma.mk j)))
  constructor
  · apply nonsingular
    intro x hx
    funext ⟨j, i⟩
    have h : D j *ᵥ (fun a ↦ x ⟨j, a⟩) = 0 := by
      funext a
      rw [← blockProduct D x j a, hx]
      rfl
    exact congrFun (hz j _ h) i
  · have onto : Function.Surjective F := by
      intro y
      choose x hx using fun j ↦ ho j (y j)
      exact ⟨fun i ↦ x i.1 i.2, funext hx⟩
    have ker (w : (Σ j, I j) → ℤ) : F w = 0 ↔ ∃ x, blockDiagonal' D *ᵥ x = w := by
      constructor
      · intro h
        have hj (j : J) : ∃ x, D j *ᵥ x = fun i ↦ w ⟨j, i⟩ :=
          (he j _).mp (congrFun h j)
        choose x hx using hj
        refine ⟨fun i ↦ x i.1 i.2, ?_⟩
        funext ⟨j, i⟩
        rw [blockProduct]
        exact congrFun (hx j) i
      · rintro ⟨x, rfl⟩
        funext j
        apply (he j (fun i ↦ (blockDiagonal' D *ᵥ x) ⟨j, i⟩)).mpr
        exact ⟨fun i ↦ x ⟨j, i⟩, funext fun i ↦ (blockProduct D x j i).symm⟩
    obtain ⟨e⟩ := column_quotient _ F onto ker
    exact ⟨e.trans (DirectSum.addEquivProd _).symm⟩

abbrev cyclicMatrix (m : J → ℕ) := blockDiagonal' fun j ↦ offDiagonal (m j)

theorem cyclicBlocks (m : J → ℕ) (hm : ∀ j, 0 < m j) :
    (cyclicMatrix m).det ≠ 0 ∧
    Nonempty ((((Σ j, Fin (m j + 1)) → ℤ) ⧸ LinearMap.range (cyclicMatrix m).mulVecLin)
      ≃+ ⨁ j, ZMod (m j)) :=
  blockQuotient _ (fun j ↦ residue (m j)) (fun j ↦ offDiagonal_zero (hm j))
    (fun j ↦ residue_onto (m j)) (fun _ ↦ residue_exact)

end Families

end B3Address
end

section

namespace B3Address
open Finset
open scoped Kronecker
variable {J C : Type} {u : ℕ} {m : J → ℕ}

def blockRows (h : ∀ j, m j + 1 ≤ u) : (Σ j, Fin (m j + 1)) ↪ J × Fin u where
  toFun x := (x.1, x.2.castLE (h x.1))
  inj' := by
    rintro ⟨j, x⟩ ⟨k, y⟩ he
    have eq : j = k := congrArg Prod.fst he
    subst k
    have hxy : x.val = y.val := congrArg (fun z : J × Fin u ↦ z.2.val) he
    exact congrArg (Sigma.mk j) (Fin.ext hxy)

theorem blockMinor [Fintype J] [DecidableEq J] {E : Matrix (Fin u) C ℤ}
    (hm : ∀ j, 0 < m j) (h : ∀ j, m j + 1 ≤ u) (hE : AllSubsets E) :
    ∃ cols : (Σ j, Fin (m j + 1)) ↪ J × C,
      ((1 : Matrix J J ℤ) ⊗ₖ E).submatrix (blockRows h) cols = cyclicMatrix m := by
  let T := (1 : Matrix J J ℤ) ⊗ₖ E
  have pick (b : Σ j, Fin (m j + 1)) : ∃ c, ∀ a, T (blockRows h a) c = cyclicMatrix m a b := by
    rcases b with ⟨j, y⟩
    obtain ⟨c, hc⟩ := hE (univ.erase (y.castLE (h j)))
    refine ⟨(j, c), ?_⟩
    rintro ⟨k, x⟩
    change (1 : Matrix J J ℤ) k j * E (x.castLE (h k)) c = _
    by_cases hk : k = j
    · subst k
      rw [cyclicMatrix, Matrix.blockDiagonal'_apply_eq, offDiagonal_apply, hc]
      simp [Fin.ext_iff]
    · rw [cyclicMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ hk]
      simp [hk]
  choose f hf using pick
  have hinj : Function.Injective f := by
    intro a b e
    by_contra hn
    apply (cyclicBlocks m hm).1
    apply Matrix.det_zero_of_column_eq hn
    intro i
    rw [← hf a i, ← hf b i, e]
  exact ⟨⟨f, hinj⟩, Matrix.ext fun i j ↦ hf j i⟩

end B3Address
end

section

noncomputable section
open Filter Real Asymptotics
open scoped Topology
namespace B3Rank

theorem threshold_exists (k : ℕ) : ∃ t : ℕ, k ≤ (t+1).factorial :=
  ⟨k, (Nat.le_succ k).trans (Nat.self_le_factorial _)⟩

/-- Least t ≥ 0 for which k ≤ (t+1)!. It is positive for k ≥ 2. -/
def threshold (k : ℕ) : ℕ := Nat.find (threshold_exists k)

theorem threshold_upper (k : ℕ) : k ≤ (threshold k + 1).factorial :=
  Nat.find_spec (threshold_exists k)

theorem threshold_le {k t : ℕ} (ht : k ≤ (t+1).factorial) : threshold k ≤ t :=
  Nat.find_min' (threshold_exists k) ht

theorem threshold_pos {k : ℕ} (hk : 2 ≤ k) : 1 ≤ threshold k := by
  have h := threshold_upper k
  by_contra! ht
  rw [show threshold k = 0 by omega] at h
  norm_num at h
  omega

theorem threshold_lower {k : ℕ} (hk : 2 ≤ k) : (threshold k).factorial < k := by
  have h := threshold_pos hk
  by_contra! hf
  have he : k ≤ (threshold k - 1 + 1).factorial := by
    rwa [Nat.sub_add_cancel h]
  have := threshold_le he
  omega

theorem tendsto_threshold : Tendsto threshold atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (b + 1).factorial] with k hk
  by_contra! h
  exact hk.not_ge ((threshold_upper k).trans (Nat.factorial_le (by omega)))

theorem factorial_log :
    Tendsto (fun n : ℕ => ((n : ℝ) * log n - log n.factorial) / n) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop hn
  have h2 := (tendsto_const_nhds (x := log 2)).div_atTop hn
  have hlog : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).sub
    ((h2.add hlog).div_const 2)
  simp only [sub_zero, add_zero, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  rw [Stirling.log_stirlingSeq_formula, log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne',
      log_div hp.ne' (exp_pos 1).ne', log_exp]
  field_simp
  ring

theorem threshold_log :
    Tendsto (fun k : ℕ => ((threshold k : ℝ) * log (threshold k) - log k) / threshold k)
      atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hnext : Tendsto (fun n : ℕ => log (n + 1 : ℝ) / n) atTop (𝓝 0) := by
    have hsum := (Real.tendsto_log_nat_add_one_sub_log.div_atTop hn).add hlog
    simp only [add_zero] at hsum
    exact hsum.congr' (Eventually.of_forall fun n => by rw [← add_div, sub_add_cancel])
  have hupper := factorial_log.comp tendsto_threshold
  have hlower := hupper.sub (hnext.comp tendsto_threshold)
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    let t := threshold k
    have hh : (k : ℝ) ≤ ((t + 1).factorial : ℝ) := by exact_mod_cast threshold_upper k
    have hkc : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hln := log_le_log hkc hh
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      log_mul (by positivity) (by positivity)] at hln
    change ((t : ℝ) * log t - log t.factorial) / t - log (t + 1 : ℝ) / t ≤
      ((t : ℝ) * log t - log k) / t
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hl : ((threshold k).factorial : ℝ) ≤ k := by exact_mod_cast (threshold_lower hk).le
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (log_le_log (by positivity) hl) _) (by positivity)

variable {ι : Type*} {l : Filter ι}

/-- Invert a normalized difference of u log u to second order. -/
theorem invert_gap {t x : ι → ℝ} (ht : Tendsto t l atTop) (hx : Tendsto x l atTop)
    (hgap : Tendsto (fun i => (t i * log (t i) - x i * log (x i)) / t i) l (𝓝 1)) :
    Tendsto (fun i => x i / t i) l (𝓝 1) ∧
    Tendsto (fun i => (t i - x i) * log (x i) / x i) l (𝓝 1) := by
  have hxt : ∀ᶠ i in l, x i < t i := by
    filter_upwards [ht.eventually_gt_atTop 1, hx.eventually_gt_atTop 1,
      hgap.eventually (lt_mem_nhds zero_lt_one)] with i hti hxi hi
    have hpos := (div_pos_iff_of_pos_right (zero_lt_one.trans hti)).mp hi
    exact (strictMulLog.lt_iff_lt hxi.le hti.le).mp (sub_pos.mp hpos)
  have hsmall : Tendsto (fun i => (t i - x i) / t i) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hgap.div_atTop (tendsto_log_atTop.comp ht)) ?_ ?_
    · filter_upwards [hxt, ht.eventually_gt_atTop 0] with i hi hti
      exact div_nonneg (sub_nonneg.mpr hi.le) hti.le
    · filter_upwards [hxt, ht.eventually_gt_atTop 1, hx.eventually_gt_atTop 0] with i hi hti hxi
      have hti' := zero_lt_one.trans hti
      rw [Function.comp_apply, le_div_iff₀ (log_pos hti), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left (log_le_log hxi hi.le) hxi.le]) hti'.le
  have hratio : Tendsto (fun i => x i / t i) l (𝓝 1) := by
    have he := (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
    rw [sub_zero] at he
    refine he.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with i hti
    rw [sub_div, div_self hti.ne', sub_sub_cancel]
  refine ⟨hratio, ?_⟩
  have hlim := (hgap.add (hratio.log one_ne_zero)).div hratio one_ne_zero
  rw [log_one, add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with i hti hxi
  simp only [Pi.div_apply, log_div hxi.ne' hti.ne']
  field_simp
  ring

variable {h k : ι → ℕ}

theorem threshold_scale (hh : Tendsto h l atTop)
    (hk : ∀ᶠ i in l, log (h i) ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ 4 * log (h i)) :
    Tendsto (fun i => scale (h i) / threshold (k i)) l (𝓝 1) ∧
    Tendsto (fun i => ((threshold (k i) : ℝ) - scale (h i)) * log (scale (h i)) /
      scale (h i)) l (𝓝 1) := by
  have hlog : Tendsto (fun i => log (h i)) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hh)
  have hkt : Tendsto k l atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hk, hlog.eventually_ge_atTop (a : ℝ)] with i hi ha
    exact_mod_cast ha.trans hi.1
  have ht : Tendsto (fun i => (threshold (k i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_threshold.comp hkt)
  apply invert_gap ht (tendsto_scale hh)
  have hsmall : Tendsto (fun i => (log (k i) - log (log (h i))) / threshold (k i)) l (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := log 4) ?_ ?_ ht
    · filter_upwards [hk, hlog.eventually_gt_atTop 0] with i hi hpos
      exact sub_nonneg.mpr (log_le_log hpos hi.1)
    · filter_upwards [hk, hlog.eventually_gt_atTop 0] with i hi hpos
      have hle := log_le_log (hpos.trans_le hi.1) hi.2
      rw [log_mul (by norm_num) hpos.ne'] at hle
      exact sub_le_iff_le_add.mpr hle
  have hlim := (threshold_log.comp hkt).add hsmall
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hh.eventually_ge_atTop 3] with i hi
  simp only [Function.comp_apply, (scale_spec hi).2, ← add_div, sub_add_sub_cancel]

end B3Rank
end
end

section

noncomputable section
open Filter Real Asymptotics Finset
open scoped Topology
namespace B3Rank

variable {J : Type*} [Fintype J]

/-- Sum of the bit lengths of the cyclic factors. -/
def binaryLength (m : J → ℕ) : ℕ := ∑ j, (1 + Nat.log 2 (m j))

theorem binaryLength_floor (m : J → ℕ) :
    binaryLength m = ∑ j, (1 + ⌊log (m j) / log 2⌋₊) := by
  have h (a : ℕ) : ⌊log a / log 2⌋₊ = Nat.log 2 a := by
    simpa only [Real.logb, Nat.cast_ofNat] using Real.natFloor_logb_natCast 2 a
  simp only [binaryLength, h]

theorem length_bounds {h : ℕ} (m : J → ℕ) (hm : ∀ j, 2 ≤ m j) (hh : h = ∏ j, m j) :
    log h / log 2 ≤ binaryLength m ∧
    (binaryLength m : ℝ) ≤ log h / log 2 + Fintype.card J ∧
    (Fintype.card J : ℝ) ≤ log h / log 2 := by
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hm' (j : J) : (2 : ℝ) ≤ m j := by exact_mod_cast hm j
  have hmin (j : J) : 1 ≤ log (m j) / log 2 := by
    rw [le_div_iff₀ h2, one_mul]
    exact log_le_log (by norm_num) (hm' j)
  have hsum : log h / log 2 = ∑ j, log (m j) / log 2 := by
    rw [hh, Nat.cast_prod, log_prod, Finset.sum_div]
    intro j _
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (hm' j))
  rw [hsum, binaryLength_floor, Nat.cast_sum]
  simp only [Nat.cast_add, Nat.cast_one]
  have hc : (Fintype.card J : ℝ) = ∑ _ : J, (1 : ℝ) := by simp
  rw [hc, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_,
    Finset.sum_le_sum fun j _ => hmin j⟩
  · rw [add_comm]
    exact (Nat.lt_floor_add_one _).le
  · rw [add_comm]
    exact add_le_add_left (Nat.floor_le (zero_le_one.trans (hmin j))) _

/-- One integer budget for every decomposition of an order h. -/
def budget (h : ℕ) : ℕ := ⌊2 * (log h / log 2)⌋₊

theorem length_le_budget {h : ℕ} (m : J → ℕ) (hm : ∀ j, 2 ≤ m j) (hh : h = ∏ j, m j) :
    binaryLength m ≤ budget h := by
  obtain ⟨_, hup, hs⟩ := length_bounds m hm hh
  exact Nat.le_floor (by linarith : (binaryLength m : ℝ) ≤ 2 * (log h / log 2))

theorem budget_bounds {h : ℕ} (hh : 3 ≤ h) :
    log h ≤ (budget h : ℝ) ∧ (budget h : ℝ) ≤ 4 * log h ∧ 2 ≤ budget h := by
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hl := (lt_log_iff_exp_lt (by linarith : (0 : ℝ) < h)).mpr
    (exp_one_lt_three.trans_le hh')
  have htwo := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlow : log h ≤ log h / log 2 := by
    rw [le_div_iff₀ htwo]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hup : log h / log 2 ≤ 2 * log h := by
    rw [div_le_iff₀ htwo]
    nlinarith [log_two_gt_d9]
  unfold budget
  refine ⟨?_, ?_, ?_⟩
  · linarith [Nat.lt_floor_add_one (2 * (log h / log 2))]
  · linarith [Nat.floor_le (show 0 ≤ 2 * (log h / log 2) by linarith)]
  · apply Nat.le_floor
    push_cast
    linarith

/-- Universal upper envelope from the factorial construction. -/
def upper (h : ℕ) : ℕ := threshold (budget h) + 7

theorem rank_le_upper {h n : ℕ} (hh : 3 ≤ h)
    (m : J → ℕ) (hm : ∀ j, 2 ≤ m j) (hp : h = ∏ j, m j)
    (hfac : ∀ t : ℕ, 1 ≤ t → binaryLength m ≤ (t + 1).factorial → n ≤ t + 7) :
    n ≤ upper h :=
  hfac _ (threshold_pos (budget_bounds hh).2.2)
    ((length_le_budget m hm hp).trans (threshold_upper _))

theorem rank_lt_bounded {h n E : ℕ} (hh : 3 ≤ h)
    (m : J → ℕ) (hm : ∀ j, 2 ≤ m j) (hp : h = ∏ j, m j) (hE : ∀ j, m j ≤ E)
    (hpow : ∀ t : ℕ, 1 ≤ t → Fintype.card J ≤ (t + 2)^t → n ≤ t + 2 + univ.sup m) :
    (n : ℝ) < scale h + E + 4 := by
  have hs := (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp (length_bounds m hm hp).2.2
  obtain ⟨t, ht, hst, htx⟩ := ceil_capacity hh hs
  have hn : n ≤ t + 2 + E :=
    (hpow t ht hst).trans (Nat.add_le_add_left (Finset.sup_le fun j _ => hE j) _)
  have hn' : (n : ℝ) ≤ t + 2 + E := by exact_mod_cast hn
  linarith

theorem upper_second :
    Tendsto (fun h : ℕ => ((upper h : ℝ) - scale h) * log (scale h) / scale h) atTop (𝓝 1) := by
  have he : ∀ᶠ h : ℕ in atTop, log h ≤ (budget h : ℝ) ∧ (budget h : ℝ) ≤ 4 * log h := by
    filter_upwards [eventually_ge_atTop 3] with h hh
    exact ⟨(budget_bounds hh).1, (budget_bounds hh).2.1⟩
  have hlim := (threshold_scale tendsto_id he).2
  have hsmall : Tendsto (fun h => log (scale h) / scale h) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_scale tendsto_id)
  have hsum := hlim.add (hsmall.const_mul 7)
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun h => ?_)
  simp only [id_eq, upper, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Error depending only on the order h. -/
def error (h : ℕ) : ℝ := ((upper h : ℝ) - scale h) * log (scale h) / scale h - 1

theorem tendsto_error : Tendsto error atTop (𝓝 0) := by
  unfold error
  simpa only [sub_self] using upper_second.sub (tendsto_const_nhds (x := (1 : ℝ)))

theorem upper_eq {h : ℕ} (hh : 3 ≤ h) :
    (upper h : ℝ) = scale h + (1 + error h) * (scale h / log (scale h)) := by
  have hx := (scale_spec hh).1
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  unfold error
  field_simp
  ring

theorem upper_ratio :
    Tendsto (fun h : ℕ => (upper h : ℝ) / scale h) atTop (𝓝 1) := by
  have hl := tendsto_log_atTop.comp (tendsto_scale tendsto_id)
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add (upper_second.div_atTop hl)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with h hh
  have hx := (scale_spec hh).1
  have hx0 := zero_lt_one.trans hx
  have hlog := log_pos hx
  simp only [Function.comp_apply, id_eq]
  field_simp
  ring

theorem rank_equiv {ι : Type*} {l : Filter ι} {h n : ι → ℕ}
    (hh : Tendsto h l atTop)
    (hb : ∀ᶠ i in l, scale (h i) - 2 < n i ∧ n i ≤ upper (h i)) :
    (fun i => (n i : ℝ)) ~[l] (fun i => log (log (h i)) / log (log (log (h i)))) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_scale hh))
  rw [sub_zero] at hlim
  refine IsEquivalent.trans ?_ (scale_equiv hh)
  apply isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim (upper_ratio.comp hh) ?_ ?_
  · filter_upwards [hb, hh.eventually_ge_atTop 3] with i hi hhi
    have hp := zero_lt_one.trans (scale_spec hhi).1
    simp only [Pi.div_apply]
    rw [← div_self hp.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hi.1.le hp.le
  · filter_upwards [hb, hh.eventually_ge_atTop 3] with i hi hhi
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.2)
      (zero_lt_one.trans (scale_spec hhi).1).le

end B3Rank
end
end

section

noncomputable section
open Filter Real Asymptotics Finset
open scoped Topology DirectSum Classical
namespace B3Rank

/-- The least admissible rank attaining the prescribed property. -/
def least (P : ℕ → Prop) : ℕ :=
  if h : ∃ n, 3 ≤ n ∧ P n then Nat.find h else 0

theorem least_spec {P : ℕ → Prop} (h : ∃ n, 3 ≤ n ∧ P n) :
    3 ≤ least P ∧ P (least P) := by
  rw [least, dite_eq_left h]
  exact Nat.find_spec h

theorem least_le {P : ℕ → Prop} {n : ℕ} (hn : 3 ≤ n) (h : P n) : least P ≤ n := by
  have hex : ∃ n, 3 ≤ n ∧ P n := ⟨n, hn, h⟩
  rw [least, dite_eq_left hex]
  exact Nat.find_min' hex ⟨hn, h⟩

theorem least_eq_three {P : ℕ → Prop} (h : P 3) : least P = 3 :=
  le_antisymm (least_le le_rfl h) (least_spec ⟨3, le_rfl, h⟩).1

theorem attained_iff {P : ℕ → Prop} (h : ∃ n, 3 ≤ n ∧ P n)
    (up : ∀ n, 3 ≤ n → P n → P (n + 1)) (n : ℕ) :
    3 ≤ n ∧ P n ↔ least P ≤ n := by
  obtain ⟨hl, hp⟩ := least_spec h
  refine ⟨fun hn => least_le hn.1 hn.2, fun hn => ⟨hl.trans hn, ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => exact hp
  | succ n hn ih => exact up n (hl.trans hn) ih

variable {G : Type*} [AddCommGroup G] {P : ℕ → Prop}

/-- The two numerical invariants of any cyclic decomposition. -/
theorem decomposition_invariants {J : Type*} [Fintype J] {m : J → ℕ}
    (e : G ≃+ ⨁ j, ZMod (m j)) :
    Nat.card G = ∏ j, m j ∧ AddMonoid.exponent G = univ.lcm m := by
  let ep := e.trans (DirectSum.addEquivProd (fun j => ZMod (m j)))
  constructor
  · rw [Nat.card_congr ep.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
  · rw [AddMonoid.exponent_eq_of_addEquiv ep, AddMonoid.exponent_pi]
    simp only [ZMod.exponent]

variable [Finite G]

theorem factor_le_exponent {J : Type*} [Fintype J] {m : J → ℕ}
    (e : G ≃+ ⨁ j, ZMod (m j)) (j : J) : m j ≤ AddMonoid.exponent G := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite)
  rw [(decomposition_invariants e).2]
  exact dvd_lcm (mem_univ j)

/-- For fixed G, P n means occurrence in rank n. All data here are finite. -/
structure FiniteInputs (G : Type*) [AddCommGroup G] [Finite G] (P : ℕ → Prop) : Prop where
  small : Nat.card G ≤ 2 → P 3
  up : ∀ n, 3 ≤ n → P n → P (n + 1)
  height : ∀ n, 3 ≤ n → P n → Nat.card G ≤ 3 ^ ((n + 1).choose 2 * (n + 2)^n)
  factorial : 2 ≤ Nat.card G → ∀ {J : Type} [Fintype J] (m : J → ℕ),
    (∀ j, 2 ≤ m j) → (G ≃+ ⨁ j, ZMod (m j)) →
    ∀ t : ℕ, 1 ≤ t → binaryLength m ≤ (t + 1).factorial → P (t + 7)
  power : 2 ≤ Nat.card G → ∀ {J : Type} [Fintype J] (m : J → ℕ),
    (∀ j, 2 ≤ m j) → (G ≃+ ⨁ j, ZMod (m j)) →
    ∀ t : ℕ, 1 ≤ t → Fintype.card J ≤ (t + 2)^t → P (t + 2 + univ.sup m)

namespace FiniteInputs

variable (S : FiniteInputs G P)
include S

theorem occurrence_upper (hh : 3 ≤ Nat.card G) : P (upper (Nat.card G)) := by
  obtain ⟨J, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have hb := length_le_budget m hm (decomposition_invariants e).1
  exact S.factorial (by omega) m hm e _ (threshold_pos (budget_bounds hh).2.2)
    (hb.trans (threshold_upper _))

theorem finite : ∃ n, 3 ≤ n ∧ P n := by
  by_cases h : Nat.card G ≤ 2
  · exact ⟨3, le_rfl, S.small h⟩
  exact ⟨upper (Nat.card G), by unfold upper; omega, S.occurrence_upper (by omega)⟩

theorem least_attained : 3 ≤ least P ∧ P (least P) := least_spec S.finite

theorem all_ranks (n : ℕ) : 3 ≤ n ∧ P n ↔ least P ≤ n := attained_iff S.finite S.up n

theorem small_rank (hh : Nat.card G ≤ 2) : least P = 3 :=
  least_eq_three (S.small hh)

theorem bounds (hh : 3 ≤ Nat.card G) :
    scale (Nat.card G) - 2 < least P ∧ least P ≤ upper (Nat.card G) := by
  obtain ⟨hr, hp⟩ := S.least_attained
  exact ⟨height_lower hh (S.height _ hr hp),
    least_le (by unfold upper; omega) (S.occurrence_upper hh)⟩

theorem sharp (hh : 3 ≤ Nat.card G) :
    scale (Nat.card G) - 2 < least P ∧
    (least P : ℝ) ≤ scale (Nat.card G) + (1 + error (Nat.card G)) *
      (scale (Nat.card G) / log (scale (Nat.card G))) := by
  rw [← upper_eq hh]
  exact ⟨(S.bounds hh).1, Nat.cast_le.mpr (S.bounds hh).2⟩

theorem bounded (hh : 3 ≤ Nat.card G) {E : ℕ} (hE : AddMonoid.exponent G ≤ E) :
    scale (Nat.card G) - 2 < least P ∧ (least P : ℝ) < scale (Nat.card G) + E + 4 := by
  obtain ⟨J, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  refine ⟨(S.bounds hh).1, rank_lt_bounded hh m hm (decomposition_invariants e).1
    (fun j => (factor_le_exponent e j).trans hE) ?_⟩
  intro t ht hst
  exact least_le (by omega) (S.power (by omega) m hm e t ht hst)

end FiniteInputs

section Family

variable {ι : Type*} {l : Filter ι} {A : ι → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] {O : ι → ℕ → Prop}

theorem uniform_equivalent (S : ∀ i, FiniteInputs (A i) (O i))
    (hh : Tendsto (fun i => Nat.card (A i)) l atTop) :
    (fun i => (least (O i) : ℝ)) ~[l]
      (fun i => log (log (Nat.card (A i))) / log (log (log (Nat.card (A i))))) := by
  apply rank_equiv hh
  filter_upwards [hh.eventually_ge_atTop 3] with i hi
  exact (S i).bounds hi

theorem uniform_second (S : ∀ i, FiniteInputs (A i) (O i))
    (hh : Tendsto (fun i => Nat.card (A i)) l atTop) :
    Tendsto (fun i => error (Nat.card (A i))) l (𝓝 0) ∧
    ∀ᶠ i in l, (least (O i) : ℝ) ≤ scale (Nat.card (A i)) +
      (1 + error (Nat.card (A i))) * (scale (Nat.card (A i)) / log (scale (Nat.card (A i)))) := by
  refine ⟨tendsto_error.comp hh, ?_⟩
  filter_upwards [hh.eventually_ge_atTop 3] with i hi
  exact ((S i).sharp hi).2

theorem bounded_exponent (S : ∀ i, FiniteInputs (A i) (O i))
    (hh : Tendsto (fun i => Nat.card (A i)) l atTop) (E : ℕ)
    (hE : ∀ᶠ i in l, AddMonoid.exponent (A i) ≤ E) :
    (fun i => (least (O i) : ℝ) - scale (Nat.card (A i))) =O[l] (fun _ => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨E + 4, ?_⟩
  filter_upwards [hh.eventually_ge_atTop 3, hE] with i hi he
  obtain ⟨hl, hu⟩ := (S i).bounded hi he
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  constructor <;> linarith

end Family

end B3Rank
end
end

section

noncomputable section
namespace B3Address
open B3Rank
open scoped Classical DirectSum

def FactorialData : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem (CoxeterMatrix.A (t + 7)) W)
      (χ : F9.Bicolouring cs),
      (2 ≤ t → PairProjection (leftRun χ (pivot t 6)) t) ∧
      BinaryProjection (rightRun χ (pivot t 6)) 6

variable {G : Type*} [AddCommGroup G] {J : Type} [Fintype J]

theorem factorial (H : FactorialData) (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hL : binaryLength m ≤ (t + 1).factorial) : Occurs G (t + 7) := by
  obtain ⟨W, g, f, cs, χ, ha, he⟩ := H t ht
  exact ⟨W, g, f, cs, χ, binaryDeletion m hm e χ ht ha he hL⟩

theorem factorial_bound (H : FactorialData) (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hL : binaryLength m ≤ (t + 1).factorial) : least (Occurs G) ≤ t + 7 :=
  least_le (by omega) (factorial H m hm e t ht hL)

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 B3Deletion B3Deletion.Parking B3Rank Finset Module
open scoped Classical DirectSum

section Identity
variable {B W J : Type} [Fintype B] [Fintype J] [DecidableEq J] [Group W] [Finite W]
  {A : CoxeterMatrix B} {cs : CoxeterSystem A W} (χ : F9.Bicolouring cs) {d : ℕ}

theorem identityProjection (hd : Fintype.card B = d + 1)
    (h : Fintype.card J ≤ finrank ℤ (homology (complex χ) d)) :
    Nonempty (SignedProjection χ (1 : Matrix J J ℤ)) := by
  obtain ⟨k, F, R, H⟩ := (orders χ hd).1
  let b := H.homologyBasis
  obtain ⟨e⟩ := topHomology H.complex (chain_top H.dimension.le)
  have hc : Fintype.card J ≤ Fintype.card {i : Fin k // R i = F i} := by
    rw [← Module.finrank_eq_card_basis b.basis]
    change _ ≤ finrank ℤ (cycles (complex χ) d →ₗ[ℤ] ℤ)
    rw [Module.finrank_linearMap_self, ← e.finrank_eq]
    exact h
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le hc
  have he : facetMatrix b r (b.face ∘ r) (fun _ ↦ false) =
      signRows (fun _ ↦ 1) (1 : Matrix J J ℤ) := by
    ext i j
    simp [facetMatrix, signRows, ← b.basis_eq, Matrix.one_apply,
      r.injective.eq_iff, eq_comm]
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ one_mul _, ?_⟩⟩
  rw [← he]
  exact Projection.leaf χ hd b r (b.face ∘ r) (fun _ ↦ false)

end Identity

variable {G : Type*} [AddCommGroup G] {J : Type} [Fintype J]
  {W : Type} [Group W] [Finite W] {t M : ℕ}

theorem powerDeletion (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (hM : ∀ j, m j ≤ M)
    {cs : CoxeterSystem (CoxeterMatrix.A (t + (M + 1) + 1)) W}
    (χ : F9.Bicolouring cs) (ht : 1 ≤ t)
    (hc : Fintype.card J ≤ finrank ℤ
      (homology (complex (leftRun χ (pivot t (M + 1)))) (t - 1 : ℕ)))
    (he : BinaryProjection (rightRun χ (pivot t (M + 1))) (M + 1)) :
    OnModel G χ := by
  have hsize := leftSize (pivot t (M + 1))
  have hs : (pivot t (M + 1)).val = (t - 1) + 1 := by
    change t = _
    omega
  rw [hs] at hsize
  obtain ⟨U⟩ := identityProjection (leftRun χ (pivot t (M + 1))) hsize hc
  obtain ⟨C, E, ⟨P⟩, hE⟩ := he
  have hp : ∀ j, 0 < m j := fun j ↦ by have := hm j; omega
  have le : ∀ j, m j + 1 ≤ M + 1 := fun j ↦ Nat.succ_le_succ (hM j)
  obtain ⟨cols, hcols⟩ := blockMinor hp le hE
  obtain ⟨hd, ⟨hq⟩⟩ := cyclicBlocks m hp
  have h := twoSigned χ (pivot t (M + 1)) U P (blockRows le) cols hcols hd
  exact prescribed χ h (hq.trans e.symm)

def PowerData : Prop :=
  ∀ t M : ℕ, 1 ≤ t → 2 ≤ M →
    ∃ (W : Type) (_ : Group W) (_ : Finite W)
      (cs : CoxeterSystem (CoxeterMatrix.A (t + (M + 1) + 1)) W) (χ : F9.Bicolouring cs),
      (t + 2) ^ t ≤ finrank ℤ
        (homology (complex (leftRun χ (pivot t (M + 1)))) (t - 1 : ℕ)) ∧
      BinaryProjection (rightRun χ (pivot t (M + 1))) (M + 1)

variable [Finite G]

omit [Finite G] in
theorem power (H : PowerData) (hG : 2 ≤ Nat.card G) (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : Fintype.card J ≤ (t + 2) ^ t) : Occurs G (t + 2 + univ.sup m) := by
  have hM : ∀ j, m j ≤ univ.sup m := fun j ↦ le_sup (mem_univ j)
  have h2 : 2 ≤ univ.sup m := by
    cases isEmpty_or_nonempty J with
    | inl h =>
      rw [(decomposition_invariants e).1] at hG
      simp at hG
    | inr h =>
      obtain ⟨j⟩ := h
      exact (hm j).trans (hM j)
  obtain ⟨W, g, f, cs, χ, hc, he⟩ := H t (univ.sup m) ht h2
  rw [show t + 2 + univ.sup m = t + (univ.sup m + 1) + 1 by omega]
  exact ⟨W, g, f, cs, χ, powerDeletion m hm e hM χ ht (hk.trans hc) he⟩

omit [Finite G] in
theorem power_bound (H : PowerData) (hG : 2 ≤ Nat.card G) (m : J → ℕ)
    (hm : ∀ j, 2 ≤ m j) (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : Fintype.card J ≤ (t + 2) ^ t) : least (Occurs G) ≤ t + 2 + univ.sup m :=
  least_le (by omega) (power H hG m hm e t ht hk)

theorem exponent_bound (H : PowerData) (hG : 2 ≤ Nat.card G) (m : J → ℕ)
    (hm : ∀ j, 2 ≤ m j) (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : Fintype.card J ≤ (t + 2) ^ t) :
    least (Occurs G) ≤ t + 2 + AddMonoid.exponent G :=
  (power_bound H hG m hm e t ht hk).trans (Nat.add_le_add_left
    (Finset.sup_le fun j _ ↦ factor_le_exponent e j) _)

theorem finiteInputs (A : FactorialData) (B : PowerData)
    (small : Nat.card G ≤ 2 → Occurs G 3)
    (up : ∀ n, 3 ≤ n → Occurs G n → Occurs G (n + 1))
    (height : ∀ n, 3 ≤ n → Occurs G n → Nat.card G ≤ 3 ^ ((n + 1).choose 2 * (n + 2)^n)) :
    B3Rank.FiniteInputs G (Occurs G) where
  small := small
  up := up
  height := height
  factorial := by
    intro _ J _ m hm e t ht hk
    exact factorial A m hm e t ht hk
  power := by
    intro h J _ m hm e t ht hk
    exact power B h m hm e t ht hk

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 B3Deletion B3Deletion.Parking B3Deletion.Parking.TypeA Module
open scoped Classical

variable {B W : Type} [Group W] {n t u p L : ℕ}

def parityColour (cs : CoxeterSystem (CoxeterMatrix.A n) W) : F9.Bicolouring cs where
  colour i := decide (i.val % 2 = 0)
  comm i j h := by
    have par : i.val % 2 = j.val % 2 := by
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
        simp [hi,hj] at h <;> omega
    have hR := numberedRelations cs (Equiv.refl _) (fun _ _ ↦ rfl)
    rcases lt_trichotomy i.val j.val with hlt | he | hlt
    · have hc := hR.far (show i.val+1 < j.val by omega) j.isLt
      rw [generator_eq _ _ i.isLt, generator_eq _ _ j.isLt] at hc
      exact hc
    · rw [Fin.ext he]
    · have hc := hR.far (show j.val+1 < i.val by omega) i.isLt
      rw [generator_eq _ _ j.isLt, generator_eq _ _ i.isLt] at hc
      exact hc.symm

variable [Finite W]

theorem numberedPairs [Fintype B] {A : CoxeterMatrix B} {cs : CoxeterSystem A W}
    (χ : F9.Bicolouring cs) (e : Fin t ≃ B)
    (he : ∀ i j, A (e i) (e j) = CoxeterMatrix.A t i j) (ht : 1 ≤ t) :
    PairProjection χ t := by
  obtain ⟨f,hf⟩ := simpleEquiv cs e he
  exact pairViaPerm χ ht ((Fintype.card_congr e.symm).trans (Fintype.card_fin _)) f
    (fun i ↦ ⟨e i,hf i⟩)

theorem leftProjection {cs : CoxeterSystem (CoxeterMatrix.A (t + u + 1)) W}
    (χ : F9.Bicolouring cs) (ht : 1 ≤ t) : PairProjection (leftRun χ (pivot t u)) t :=
  numberedPairs _ (leftIndex (pivot t u)) (leftMatrix (pivot t u)) ht

theorem rightProjection {cs : CoxeterSystem (CoxeterMatrix.A (t + u + 1)) W}
    (χ : F9.Bicolouring cs) (hu : 1 ≤ u) : BinaryProjection (rightRun χ (pivot t u)) u := by
  apply masks _ hu
  rw [rightSize]
  change t + u + 1 - (t + 1) = u
  omega

theorem addressOnModel {cs : CoxeterSystem (CoxeterMatrix.A (t + 2 * p + 1)) W}
    (χ : F9.Bicolouring cs) (ht : 1 ≤ t) (hp : 1 ≤ p)
    {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℤ}
    (hd : M.det ≠ 0) (hb : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hl : Layered L p M) (hL : L ≤ (t + 1).factorial) :
    ∃ T, GivesDeletion (complex χ) T (t + 2 * p : ℕ) M :=
  address χ ht (fun _ ↦ leftProjection χ ht) (rightProjection χ (by omega)) hd hb hl hL

theorem factorialData : FactorialData := by
  intro t ht
  let cs := standardSystem (t+7)
  let χ := parityColour cs
  exact ⟨_, inferInstance, inferInstance, cs, χ,
    fun _ ↦ leftProjection (u := 6) χ ht,
    rightProjection (t := t) (u := 6) χ (by decide)⟩

def TopLower : Prop :=
  ∀ t M : ℕ, 1 ≤ t → 2 ≤ M →
    (t+2)^t ≤ finrank ℤ (homology
      (complex (leftRun (parityColour (standardSystem (t + (M + 1) + 1))) (pivot t (M+1))))
      (t-1 : ℕ))

theorem powerData (h : TopLower) : PowerData := by
  intro t M ht hM
  let cs := standardSystem (t + (M+1) + 1)
  let χ := parityColour cs
  exact ⟨_, inferInstance, inferInstance, cs, χ, h t M ht hM, rightProjection χ (by omega)⟩

end B3Address
end
end

section

noncomputable section
namespace B3Address
open B3Deletion B3Deletion.Parking
open scoped Classical

variable {W : Type} [Group W] [Finite W] {m n : ℕ}

theorem cyclicModel {cs : CoxeterSystem (CoxeterMatrix.A (n + 1)) W}
    (χ : F9.Bicolouring cs) (hm : 0 < m) (hn : m ≤ n) : OnModel (ZMod m) χ := by
  let := Fintype.ofFinite W
  obtain ⟨hd, ⟨e⟩⟩ := cyclicQuotient hm
  have hb (i j : Fin (m + 1)) : offDiagonal m i j = 0 ∨ offDiagonal m i j = 1 := by
    rw [offDiagonal_apply]
    split <;> simp
  let r : Fin (m + 1) ↪ Fin (n + 1) :=
    ⟨fun i ↦ i.castLE (Nat.succ_le_succ hn), fun _ _ h ↦ Fin.ext (congrArg (@Fin.val (n+1)) h)⟩
  exact prescribed χ (Sheet.binary_deletion χ (Fintype.card_fin _) r _ hb hd) e

theorem smallModel {cs : CoxeterSystem (CoxeterMatrix.A 3) W}
    (χ : F9.Bicolouring cs) (G : Type*) [AddCommGroup G] [Finite G]
    (h : Nat.card G ≤ 2) : OnModel G χ := by
  have cyc : IsAddCyclic G := by
    by_cases h₂ : Nat.card G = 2
    · exact isAddCyclic_of_prime_card h₂
    · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
      infer_instance
  obtain ⟨T, hT, ⟨u⟩⟩ := cyclicModel (n := 2) χ Finite.card_pos h
  exact ⟨T, hT, ⟨u.trans (zmodAddCyclicAddEquiv cyc)⟩⟩

end B3Address
end
end

section

noncomputable section
namespace B3Address
open B3Rank
open scoped Classical DirectSum

variable {G : Type*} [AddCommGroup G] {J : Type} [Fintype J]

theorem factorialOccurs (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : binaryLength m ≤ (t+1).factorial) : Occurs G (t+7) :=
  factorial factorialData m hm e t ht hk

theorem firstBound (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : binaryLength m ≤ (t+1).factorial) : least (Occurs G) ≤ t+7 :=
  factorial_bound factorialData m hm e t ht hk

theorem cyclicRank {m : ℕ} (hm : 2 ≤ m) : least (Occurs (ZMod m)) ≤ m+1 := by
  let cs := standardSystem (m + 1)
  let χ := parityColour cs
  exact least_le (by omega)
    ⟨_, inferInstance, inferInstance, cs, χ, cyclicModel χ (by omega) le_rfl⟩

variable [Finite G]

theorem smallOccurs (h : Nat.card G ≤ 2) : Occurs G 3 := by
  let cs := standardSystem 3
  let χ := parityColour cs
  exact ⟨_, inferInstance, inferInstance, cs, χ, smallModel χ G h⟩

theorem smallRank (h : Nat.card G ≤ 2) : least (Occurs G) = 3 :=
  least_eq_three (smallOccurs h)

theorem rankTwo : least (Occurs (ZMod 2)) = 3 :=
  smallRank (by rw [Nat.card_zmod])

theorem upperOccurs (h : 3 ≤ Nat.card G) : Occurs G (upper (Nat.card G)) := by
  obtain ⟨J, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have hb := length_le_budget m hm (decomposition_invariants e).1
  exact factorialOccurs m hm e _ (threshold_pos (budget_bounds h).2.2)
    (hb.trans (threshold_upper _))

theorem finiteRank (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ n, 3 ≤ n ∧ Occurs G n := by
  by_cases h : Nat.card G ≤ 2
  · exact ⟨3, le_rfl, smallOccurs h⟩
  exact ⟨upper (Nat.card G), by unfold upper; omega, upperOccurs (by omega)⟩

theorem leastAttained (G : Type*) [AddCommGroup G] [Finite G] :
    3 ≤ least (Occurs G) ∧ Occurs G (least (Occurs G)) :=
  least_spec (finiteRank G)

theorem firstUpper (h : 3 ≤ Nat.card G) : least (Occurs G) ≤ upper (Nat.card G) :=
  least_le (by unfold upper; omega) (upperOccurs h)

theorem secondOrderUpper (h : 3 ≤ Nat.card G) :
    (least (Occurs G) : ℝ) ≤ scale (Nat.card G) + (1 + B3Rank.error (Nat.card G)) *
      (scale (Nat.card G) / Real.log (scale (Nat.card G))) := by
  rw [← upper_eq h]
  exact Nat.cast_le.mpr (firstUpper h)

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 B3Deletion.Parking B3Rank Module Filter Asymptotics
open scoped Classical DirectSum Topology

variable {G : Type*} [AddCommGroup G] {J : Type} [Fintype J] {t p L M : ℕ}

theorem binaryPresentation (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (D : Matrix I I ℤ),
      Fintype.card I = (∑ j, (3 * (1 + Nat.log 2 (m j)) - 2)) ∧
      B2.Binary.Presents D (binaryLength m) G := by
  obtain ⟨I,fi,di,D,hc,hd,hb,hl,⟨u⟩⟩ := binary m hm
  exact ⟨I,fi,di,D,hc,hd,hb,hl,⟨u.trans e.symm⟩⟩

section Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℤ}

theorem binaryMatrixRank (hn : 3 ≤ Fintype.card I) (hd : D.det ≠ 0)
    (hb : ∀ i j, D i j = 0 ∨ D i j = 1) :
    least (Occurs ((I → ℤ) ⧸ LinearMap.range D.mulVecLin)) ≤ Fintype.card I := by
  apply least_le hn
  generalize h : Fintype.card I = n at hn ⊢
  cases n with
  | zero => omega
  | succ d =>
    let cs := standardSystem (d+1)
    let χ := parityColour cs
    obtain ⟨r⟩ : Nonempty (I ↪ Fin (d+1)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,h])
    exact ⟨_,inferInstance,inferInstance,cs,χ,prescribed χ
      (Sheet.binary_deletion χ (Fintype.card_fin _) r D hb hd) (AddEquiv.refl _)⟩

theorem addressRank (ht : 1 ≤ t) (hp : 1 ≤ p) (hd : D.det ≠ 0)
    (hb : ∀ i j, D i j = 0 ∨ D i j = 1)
    (hl : Layered L p D) (hL : L ≤ (t + 1).factorial) :
    least (Occurs ((I → ℤ) ⧸ LinearMap.range D.mulVecLin)) ≤ t + 2*p + 1 := by
  let cs := standardSystem (t + 2*p + 1)
  let χ := parityColour cs
  exact least_le (by omega) ⟨_,inferInstance,inferInstance,cs,χ,prescribed χ
    (addressOnModel χ ht hp hd hb hl hL) (AddEquiv.refl _)⟩

end Matrix

theorem powerAtTop (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (hM : ∀ j, m j ≤ M)
    {W : Type} [Group W] [Finite W]
    {cs : CoxeterSystem (CoxeterMatrix.A (t + (M+1) + 1)) W}
    (χ : F9.Bicolouring cs) (ht : 1 ≤ t)
    (hc : Fintype.card J ≤ finrank ℤ
      (homology (complex (leftRun χ (pivot t (M+1)))) (t-1 : ℕ))) :
    OnModel G χ :=
  powerDeletion m hm e hM χ ht hc (rightProjection χ (by omega))

def Height (G : Type*) [AddCommGroup G] : Prop :=
  ∀ n, 3 ≤ n → Occurs G n → Nat.card G ≤ 3 ^ ((n + 1).choose 2 * (n + 2)^n)

theorem rankLower [Finite G] (H : Height G) (h : 3 ≤ Nat.card G) :
    scale (Nat.card G) - 2 < least (Occurs G) :=
  height_lower h (H _ (leastAttained G).1 (leastAttained G).2)

variable {ι : Type*} {l : Filter ι} {A : ι → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]

theorem uniformSecond (hh : Tendsto (fun i ↦ Nat.card (A i)) l atTop) :
    Tendsto (fun i ↦ B3Rank.error (Nat.card (A i))) l (𝓝 0) ∧
    ∀ᶠ i in l, (least (Occurs (A i)) : ℝ) ≤ scale (Nat.card (A i)) +
      (1 + B3Rank.error (Nat.card (A i))) *
      (scale (Nat.card (A i)) / Real.log (scale (Nat.card (A i)))) := by
  refine ⟨tendsto_error.comp hh, ?_⟩
  filter_upwards [hh.eventually_ge_atTop 3] with i hi
  exact secondOrderUpper hi

theorem rankEquivalent (H : ∀ i, Height (A i))
    (hh : Tendsto (fun i ↦ Nat.card (A i)) l atTop) :
    (fun i ↦ (least (Occurs (A i)) : ℝ)) ~[l]
      (fun i ↦ Real.log (Real.log (Nat.card (A i))) /
        Real.log (Real.log (Real.log (Nat.card (A i))))) := by
  apply rank_equiv hh
  filter_upwards [hh.eventually_ge_atTop 3] with i hi
  exact ⟨rankLower (H i) hi, firstUpper hi⟩

end B3Address
end
end

section

noncomputable section
namespace B3Address
open Module
open scoped Classical DirectSum

def dropUnits {I : Type} (m : I → ℕ) :
    (∀ i, ZMod (m i)) ≃+ (∀ i : {a // m a ≠ 1}, ZMod (m i.val)) where
  toFun x i := x i.val
  invFun y i := if h : m i ≠ 1 then y ⟨i,h⟩ else 0
  left_inv x := by
    funext i
    change (if h : m i ≠ 1 then x i else 0) = x i
    split
    · rfl
    · rename_i h
      have eq : m i = 1 := by omega
      have : Subsingleton (ZMod (m i)) := by rw [eq]; infer_instance
      exact Subsingleton.elim _ _
  right_inv y := by
    funext i
    simp [i.property]
  map_add' _ _ := rfl

variable (G : Type*) [AddCommGroup G] [Finite G]

theorem shortDecomposition :
    ∃ (J : Type) (_ : Fintype J) (m : J → ℕ), (∀ j, 2 ≤ m j) ∧
      Fintype.card J ≤ AddGroup.rank G ∧ Nonempty (G ≃+ ⨁ j, ZMod (m j)) := by
  obtain ⟨S,hS,hgen⟩ := AddGroup.rank_spec G
  let I := Fin (AddGroup.rank G)
  let α : I ≃ ↥S := Fintype.equivOfCardEq (by simp [I,hS])
  let b := Pi.basisFun ℤ I
  let f : (I → ℤ) →ₗ[ℤ] G := b.constr ℤ (fun i ↦ (α i).val)
  have hf : Function.Surjective f := by
    have hh : (↑S : Set G) ⊆ (LinearMap.range f).toAddSubgroup := by
      intro x hx
      refine ⟨b (α.symm ⟨x,hx⟩), ?_⟩
      simp [f]
    have h := (AddSubgroup.closure_le (LinearMap.range f).toAddSubgroup).mpr hh
    rw [hgen] at h
    exact fun x ↦ h (AddSubgroup.mem_top x)
  let e := f.quotKerEquivOfSurjective hf
  have hq := (Submodule.finiteQuotient_iff (LinearMap.ker f)).mp
    (Finite.of_equiv G e.symm.toEquiv)
  let m (i : I) := (Submodule.smithNormalFormCoeffs b hq i).natAbs
  have hm (i : I) : m i ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Submodule.smithNormalFormCoeffs_ne_zero b hq i)
  let J := {i : I // m i ≠ 1}
  refine ⟨J, inferInstance, fun j ↦ m j.val, ?_, ?_, ?_⟩
  · intro j
    change 2 ≤ m j.val
    have := hm j.val
    have := j.property
    omega
  · exact (Fintype.card_le_of_embedding (Function.Embedding.subtype (fun i : I ↦ m i ≠ 1))).trans
      (Fintype.card_fin _).le
  · let u := (LinearMap.ker f).quotientEquivPiZMod b hq
    exact ⟨((e.symm.toAddEquiv.trans u).trans (dropUnits m)).trans
      (DirectSum.addEquivProd _).symm⟩

theorem generatorBudget :
    ∃ t : ℕ, 1 ≤ t ∧ AddGroup.rank G ≤ (t + 2)^t := by
  refine ⟨AddGroup.rank G + 1, by omega, ?_⟩
  rw [pow_succ]
  exact le_trans (show AddGroup.rank G ≤ AddGroup.rank G + 1 + 2 by omega)
    (Nat.le_mul_of_pos_left _ (by positivity))

def generatorThreshold : ℕ := Nat.find (generatorBudget G)

theorem generatorThreshold_spec :
    1 ≤ generatorThreshold G ∧
      AddGroup.rank G ≤ (generatorThreshold G + 2)^(generatorThreshold G) :=
  Nat.find_spec (generatorBudget G)

theorem generatorThreshold_min (t : ℕ) (ht : 1 ≤ t)
    (hk : AddGroup.rank G ≤ (t+2)^t) : generatorThreshold G ≤ t :=
  Nat.find_min' (generatorBudget G) ⟨ht,hk⟩

end B3Address
end
end

section

noncomputable section
namespace B3Address
open B3Deletion B3Deletion.Parking B3Rank
open scoped Classical

variable {W : Type} [Group W] {n : ℕ}

def extendColour {s : CoxeterSystem (CoxeterMatrix.A (n+1)) W}
    (χ : F9.Bicolouring s) : F9.Bicolouring (standardSystem (n+2)) where
  colour := Fin.lastCases (!(χ.colour (Fin.last n))) χ.colour
  comm := by
    let t := standardSystem (n+2)
    have far (a b : Fin (n+2)) (h : CoxeterMatrix.A (n+2) a b = 2) :
        Commute (t.simple a) (t.simple b) := by
      have e := t.wordProd_braidWord_eq a b
      unfold CoxeterSystem.braidWord at e
      rw [← (CoxeterMatrix.A (n+2)).symmetric a b, h] at e
      change t.simple a * t.simple b = t.simple b * t.simple a
      simpa [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd] using e
    have last (i : Fin (n+1)) (h : χ.colour i = !(χ.colour (Fin.last n))) :
        Commute (t.simple i.castSucc) (t.simple (Fin.last (n+1))) := by
      have ne : i.val ≠ n := by
        intro he
        have hi : i = Fin.last n := Fin.ext he
        subst i
        cases h' : χ.colour (Fin.last n) <;> simp [h'] at h
      apply far
      simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    intro i
    induction i using Fin.lastCases
    · intro j
      induction j using Fin.lastCases
      · exact fun _ ↦ Commute.refl _
      · rename_i j
        intro h
        exact (last j (by simpa using h.symm)).symm
    · rename_i i
      intro j
      induction j using Fin.lastCases
      · intro h
        exact last i (by simpa using h)
      · rename_i j
        intro h
        by_cases he : i = j
        · subst j
          exact Commute.refl _
        have h' := F9.Glue.coxeterMatrix_eq_two_of_colour_eq χ he (by simpa using h)
        apply far
        simpa only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc] using h'

theorem extension_agrees {s : CoxeterSystem (CoxeterMatrix.A (n+1)) W}
    (χ : F9.Bicolouring s) (i : Fin (n+1)) :
    (extendColour χ).colour i.castSucc = χ.colour i := by
  simp [extendColour]

variable {G : Type*} [AddCommGroup G]

theorem upward (n : ℕ) (hn : 3 ≤ n) (h : Occurs G n) : Occurs G (n+1) := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨W,g,f,s,χ,D,hD,⟨u⟩⟩ := h
    rw [show ((d+1 : ℕ) : ℤ) - 1 = d by omega] at hD
    rw [show ((d+1 : ℕ) : ℤ) - 2 = (d : ℤ) - 1 by omega] at u
    obtain ⟨T,hT,⟨e⟩⟩ := Diagram.standard_up χ (extendColour χ) (extension_agrees χ) D hD
    refine ⟨_, inferInstance, inferInstance, standardSystem (d+2), extendColour χ, T, ?_, ?_⟩
    · rw [show ((d+2 : ℕ) : ℤ) - 1 = ((d+1 : ℕ) : ℤ) by omega]
      exact hT
    · rw [show ((d+2 : ℕ) : ℤ) - 2 = ((d+1 : ℕ) : ℤ) - 1 by omega]
      exact ⟨e.toAddEquiv.trans u⟩

theorem allRanks (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) :
    3 ≤ n ∧ Occurs G n ↔ least (Occurs G) ≤ n :=
  attained_iff (finiteRank G) upward n

end B3Address
end
end

section

noncomputable section
namespace B3Address
open B3Rank Finset
open scoped Classical DirectSum

variable {G : Type*} [AddCommGroup G] [Finite G] {J : Type} [Fintype J]

omit [Finite G] in
theorem secondBound (H : TopLower) (hG : 2 ≤ Nat.card G) (m : J → ℕ)
    (hm : ∀ j, 2 ≤ m j) (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : Fintype.card J ≤ (t+2)^t) :
    least (Occurs G) ≤ t + 2 + univ.sup m :=
  power_bound (powerData H) hG m hm e t ht hk

theorem thresholdUpper (H : TopLower) (hG : 2 ≤ Nat.card G) :
    least (Occurs G) ≤ generatorThreshold G + 2 + AddMonoid.exponent G := by
  obtain ⟨I, fi, m, hm, hc, ⟨e⟩⟩ := shortDecomposition G
  obtain ⟨ht, hk⟩ := generatorThreshold_spec G
  exact exponent_bound (powerData H) hG m hm e _ ht (hc.trans hk)

theorem rankInputs (H : TopLower)
    (height : ∀ n, 3 ≤ n → Occurs G n → Nat.card G ≤ 3 ^ ((n + 1).choose 2 * (n + 2)^n)) :
    FiniteInputs G (Occurs G) :=
  finiteInputs factorialData (powerData H) smallOccurs upward height

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 B3Deletion B3Deletion.Parking B3Deletion.Parking.TypeA Module B3Rank
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Finite G]

theorem quotientRank {I : Type} [Fintype I] (N : Submodule ℤ (I → ℤ))
    (e : ((I → ℤ) ⧸ N) ≃+ G) : AddGroup.rank G ≤ Fintype.card I := by
  let b := Pi.basisFun ℤ I
  let f := e.toAddMonoidHom.comp N.mkQ.toAddMonoidHom
  let S := Finset.univ.image (fun i ↦ f (b i))
  have gen : AddSubgroup.closure (↑S : Set G) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := N.mkQ_surjective (e.symm x)
    have hx : f y = x := by
      change e (N.mkQ y) = x
      rw [hy,e.apply_symm_apply]
    rw [← hx, ← b.sum_repr y, map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [map_zsmul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : f (b i) ∈ S)) _
  exact (AddGroup.rank_le gen).trans (Finset.card_image_le.trans (Finset.card_univ.le))

theorem onModelRank {W : Type} [Group W] [Finite W] {d : ℕ}
    {cs : CoxeterSystem (CoxeterMatrix.A (d+1)) W} {χ : F9.Bicolouring cs}
    (h : OnModel G χ) : AddGroup.rank G ≤ finrank ℤ (homology (complex χ) d) := by
  obtain ⟨D,hD,⟨u⟩⟩ := h
  rw [show ((d+1 : ℕ) : ℤ) - 1 = d by omega] at hD
  rw [show ((d+1 : ℕ) : ℤ) - 2 = (d : ℤ) - 1 by omega] at u
  obtain ⟨hs,_,hf,hv⟩ := hD
  obtain ⟨_,_,_,H⟩ := (orders χ (Fintype.card_fin _)).1
  have h' := H.vanish ((d : ℤ) - 1) (by omega)
  obtain ⟨_,_,⟨e⟩,_⟩ := deletion H.complex H.dimension.le (by omega) hs h'
  have hc := deletionCount H.complex H.dimension.le (by omega) hs h' (hv _ (by omega)) hf
  rw [← hc, ← Fintype.card_coe]
  exact quotientRank _ (e.symm.toAddEquiv.trans u)

def TopRanks : Prop :=
  ∀ {B W : Type} [Fintype B] [Group W] [Finite W] {A : CoxeterMatrix B}
    {s : CoxeterSystem A W} {d : ℕ} (χ : F9.Bicolouring s) (e : Fin (d+1) ≃ B),
    (∀ i j, A (e i) (e j) = CoxeterMatrix.A (d+1) i j) →
    finrank ℤ (homology (complex χ) d) = (d+1+2)^(d+1)

theorem leftLower (h : TopRanks) : TopLower := by
  intro t M ht _
  cases t with
  | zero => omega
  | succ d =>
    let c := pivot (d+1) (M+1)
    exact (h (leftRun (parityColour (standardSystem (d+1+(M+1)+1))) c)
      (leftIndex c) (leftMatrix c)).ge

theorem thresholdLower (G : Type*) [AddCommGroup G] [Finite G] (h : TopRanks) :
    generatorThreshold G ≤ least (Occurs G) := by
  obtain ⟨ha,hb⟩ := leastAttained G
  generalize least (Occurs G) = n at *
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨_,_,_,_,χ,hχ⟩ := hb
    have hG := onModelRank hχ
    rw [h χ (Equiv.refl _) (fun _ _ ↦ rfl)] at hG
    exact generatorThreshold_min G (d+1) (by omega) hG

theorem bounded (h : TopRanks) (hg : 2 ≤ Nat.card G) :
    generatorThreshold G ≤ least (Occurs G) ∧
    least (Occurs G) ≤ generatorThreshold G + 2 + AddMonoid.exponent G :=
  ⟨thresholdLower G h, thresholdUpper (leftLower h) hg⟩

end B3Address
end
end

section

noncomputable section
namespace B3Address
open B3Rank Filter Asymptotics
open scoped Classical

theorem boundedExponent {ι : Type*} {l : Filter ι} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    (h : TopLower) (H : ∀ i, Height (A i))
    (hh : Tendsto (fun i ↦ Nat.card (A i)) l atTop) (E : ℕ)
    (hE : ∀ᶠ i in l, AddMonoid.exponent (A i) ≤ E) :
    (fun i ↦ (least (Occurs (A i)) : ℝ) - scale (Nat.card (A i))) =O[l] (fun _ ↦ (1 : ℝ)) :=
  B3Rank.bounded_exponent (O := fun i ↦ Occurs (A i)) (fun i ↦ rankInputs h (H i)) hh E hE

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 Module B3Deletion B3Deletion.Parking B3Deletion.Parking.TypeA B3Rank Finset
open scoped Classical DirectSum

theorem modelTarget {W : Type} [Group W] [Finite W] {d : ℕ}
    {cs : CoxeterSystem (CoxeterMatrix.A (d+1)) W} (χ : F9.Bicolouring cs)
    (D : Finset (Finset (Vertex χ))) (hD : OnlyNext (complex χ) D d) :
    rationalBasis (evaluations (readCycles (complex χ) D d)) ∧
    D.card = finrank ℤ (homology (complex χ) d) := by
  obtain ⟨hs,_,hf,hv⟩ := hD
  obtain ⟨_,_,_,H⟩ := (orders χ (Fintype.card_fin _)).1
  have h' := H.vanish ((d : ℤ) - 1) (by omega)
  exact ⟨(deletionCriterion H.complex H.dimension.le (by omega) hs h').mpr
    ⟨hv _ (by omega),hf⟩, deletionCount H.complex H.dimension.le (by omega)
    hs h' (hv _ (by omega)) hf⟩

variable (b : Bool)

def fixedColour (n : ℕ) : F9.Bicolouring (standardSystem n) where
  colour i := if b then (parityColour (standardSystem n)).colour i
    else !((parityColour (standardSystem n)).colour i)
  comm i j h := by
    apply (parityColour (standardSystem n)).comm i j
    cases b <;> simpa using h

theorem firstColour (n : ℕ) : (fixedColour b (n+1)).colour 0 = b := by
  cases b <;> simp [fixedColour,parityColour]

theorem sameColour (n : ℕ) (i : Fin (n+1)) :
    (fixedColour b (n+2)).colour i.castSucc = (fixedColour b (n+1)).colour i := rfl

def Fixed (G : Type*) [AddCommGroup G] (n : ℕ) : Prop := OnModel G (fixedColour b n)

variable {G : Type*} [AddCommGroup G] {J : Type} [Fintype J]

theorem fixedOccurs {n : ℕ} (h : Fixed b G n) : Occurs G n :=
  ⟨_,inferInstance,inferInstance,standardSystem n,fixedColour b n,h⟩

theorem fixedUp (n : ℕ) (hn : 3 ≤ n) (h : Fixed b G n) : Fixed b G (n+1) := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨D,hD,⟨u⟩⟩ := h
    rw [show ((d+1 : ℕ) : ℤ) - 1 = d by omega] at hD
    rw [show ((d+1 : ℕ) : ℤ) - 2 = (d : ℤ) - 1 by omega] at u
    obtain ⟨T,hT,⟨e⟩⟩ := Diagram.standard_up (fixedColour b (d+1)) (fixedColour b (d+2)) (sameColour b d) D hD
    refine ⟨T, ?_, ?_⟩
    · rw [show ((d+2 : ℕ) : ℤ) - 1 = ((d+1 : ℕ) : ℤ) by omega]
      exact hT
    · rw [show ((d+2 : ℕ) : ℤ) - 2 = ((d+1 : ℕ) : ℤ) - 1 by omega]
      exact ⟨e.toAddEquiv.trans u⟩

theorem fixedFactorial (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : binaryLength m ≤ (t+1).factorial) : Fixed b G (t+7) :=
  binaryDeletion m hm e (fixedColour b (t+7)) ht
    (fun _ ↦ leftProjection (u := 6) (fixedColour b (t+7)) ht)
    (rightProjection (t := t) (u := 6) (fixedColour b (t+7)) (by decide)) hk

theorem fixedFirst (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : binaryLength m ≤ (t+1).factorial) : least (Fixed b G) ≤ t+7 :=
  least_le (by omega) (fixedFactorial b m hm e t ht hk)

theorem fixedPower (H : TopRanks) (m : J → ℕ) (hm : ∀ j, 2 ≤ m j)
    (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : Fintype.card J ≤ (t+2)^t) : Fixed b G (t+2+univ.sup m) := by
  let M := univ.sup m
  have hM : ∀ j, m j ≤ M := fun j ↦ le_sup (mem_univ j)
  rw [show t+2+univ.sup m = t+(M+1)+1 by unfold M; omega]
  refine powerAtTop m hm e hM (fixedColour b (t+(M+1)+1)) ht ?_
  apply hk.trans
  cases t with
  | zero => omega
  | succ d =>
    let c := pivot (d+1) (M+1)
    exact (H (leftRun (fixedColour b (d+1+(M+1)+1)) c)
      (leftIndex c) (leftMatrix c)).ge

variable [Finite G]

theorem fixedSmall (h : Nat.card G ≤ 2) : Fixed b G 3 :=
  smallModel (fixedColour b 3) G h

theorem fixedSmallRank (h : Nat.card G ≤ 2) : least (Fixed b G) = 3 :=
  least_eq_three (fixedSmall b h)

theorem fixedUpper (h : 3 ≤ Nat.card G) : Fixed b G (upper (Nat.card G)) := by
  obtain ⟨J, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have hb := length_le_budget m hm (decomposition_invariants e).1
  exact fixedFactorial b m hm e _ (threshold_pos (budget_bounds h).2.2)
    (hb.trans (threshold_upper _))

theorem fixedFinite (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ n, 3 ≤ n ∧ Fixed b G n := by
  by_cases h : Nat.card G ≤ 2
  · exact ⟨3, le_rfl, fixedSmall b h⟩
  exact ⟨upper (Nat.card G), by unfold upper; omega, fixedUpper b (by omega)⟩

theorem fixedAll (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) :
    3 ≤ n ∧ Fixed b G n ↔ least (Fixed b G) ≤ n :=
  attained_iff (fixedFinite b G) (fixedUp b) n

theorem fixedSecond (h : 3 ≤ Nat.card G) :
    (least (Fixed b G) : ℝ) ≤ scale (Nat.card G) + (1 + B3Rank.error (Nat.card G)) *
      (scale (Nat.card G) / Real.log (scale (Nat.card G))) := by
  rw [← upper_eq h]
  exact Nat.cast_le.mpr (least_le (by unfold upper; omega) (fixedUpper b h))

theorem fixedInputs (H : TopRanks)
    (height : ∀ n, 3 ≤ n → Fixed b G n → Nat.card G ≤ 3 ^ ((n+1).choose 2 * (n+2)^n)) :
    FiniteInputs G (Fixed b G) where
  small := fixedSmall b
  up := fixedUp b
  height := height
  factorial := by
    intro _ J _ m hm e t ht hk
    exact fixedFactorial b m hm e t ht hk
  power := by
    intro _ J _ m hm e t ht hk
    exact fixedPower b H m hm e t ht hk

end B3Address
end
end

section

noncomputable section
namespace B3Rank
open Real Filter Asymptotics
open scoped Topology

theorem intrinsicLower {h n : ℕ} (hh : 3 ≤ h)
    (hb : h ≤ (2*(n+2)^n)^((n+1).choose 2 * (n+2)^n)) :
    scale h - 4 < n := by
  have hh' : (3:ℝ) ≤ h := by exact_mod_cast hh
  have hn : (0:ℝ) ≤ n := by positivity
  have hcast : (h:ℝ) ≤ (2*(n+2:ℝ)^n)^((n+1).choose 2 * (n+2)^n) := by
    exact_mod_cast hb
  have h1 := log_le_log (by linarith : (0:ℝ) < h) hcast
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow] at h1
  push_cast at h1
  have hc : ((n+1).choose 2 : ℝ) ≤ (n+4:ℝ)^2 := by
    have hu : ((n+1).choose 2 : ℝ) ≤ (n+1:ℝ)*n := by
      exact_mod_cast (show (n+1).choose 2 ≤ (n+1)*n by
        rw [Nat.choose_two_right,Nat.add_sub_cancel]
        exact Nat.div_le_self _ _)
    nlinarith
  have hl : log 2 + n * log (n+2:ℝ) < (n+4:ℝ)^2 := by
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have h3 := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by positivity : (0:ℝ) < n+2)) hn
    nlinarith
  have h2 : log h < (n+4:ℝ)^(n+4) := by
    refine h1.trans_lt ?_
    have hu : ((n+1).choose 2 : ℝ) * (n+2:ℝ)^n ≤ (n+4:ℝ)^2 * (n+4:ℝ)^n := by
      gcongr
      linarith
    calc
      _ ≤ (n+4:ℝ)^2 * (n+4:ℝ)^n * (log 2 + n * log (n+2:ℝ)) :=
        mul_le_mul_of_nonneg_right hu (add_nonneg (log_nonneg (by norm_num))
          (mul_nonneg hn (log_nonneg (by linarith))))
      _ < (n+4:ℝ)^2 * (n+4:ℝ)^n * (n+4:ℝ)^2 := mul_lt_mul_of_pos_left hl (by positivity)
      _ = _ := by rw [pow_add]; ring
  have h3 := log_lt_log (log_pos (by linarith : (1:ℝ) < h)) h2
  rw [log_pow] at h3
  push_cast at h3
  obtain ⟨hx,he⟩ := scale_spec hh
  rw [← he] at h3
  rw [sub_lt_iff_lt_add]
  exact (strictMulLog.lt_iff_lt hx.le (show (1:ℝ) ≤ n+4 by linarith)).mp h3

theorem offsetEquivalent {ι : Type*} {l : Filter ι} {h n : ι → ℕ}
    (hh : Tendsto h l atTop) (a : ℝ)
    (hb : ∀ᶠ i in l, scale (h i) - a < n i ∧ n i ≤ upper (h i)) :
    (fun i => (n i : ℝ)) ~[l] (fun i => log (log (h i)) / log (log (log (h i)))) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := a)).div_atTop (tendsto_scale hh))
  rw [sub_zero] at hlim
  refine IsEquivalent.trans ?_ (scale_equiv hh)
  apply isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim (upper_ratio.comp hh) ?_ ?_
  · filter_upwards [hb, hh.eventually_ge_atTop 3] with i hi hhi
    have hp := zero_lt_one.trans (scale_spec hhi).1
    simp only [Pi.div_apply]
    rw [← div_self hp.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hi.1.le hp.le
  · filter_upwards [hb, hh.eventually_ge_atTop 3] with i hi hhi
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.2)
      (zero_lt_one.trans (scale_spec hhi).1).le

end B3Rank
end
end

section

noncomputable section
namespace B3Address
open F1 Module B3Deletion B3Deletion.Parking B3Deletion.Parking.Sheet B3Rank
open Filter Asymptotics
open scoped Classical DirectSum

theorem DJV.topRanks (H : DJV) : TopRanks := by
  intro B W fb gw fw M cs d χ e he
  exact numberedBetti H χ e he

theorem DJV.capacity (H : DJV) : TopLower := leftLower H.topRanks

variable {G : Type*} [AddCommGroup G] {W : Type} [Group W] [Finite W] {d : ℕ}
  {cs : CoxeterSystem (CoxeterMatrix.A (d+1)) W}

theorem targetCount (H : DJV) (χ : F9.Bicolouring cs)
    (D : Finset (Finset (Vertex χ))) (hD : OnlyNext (complex χ) D d) :
    rationalBasis (evaluations (readCycles (complex χ) D d)) ∧
      D.card = (d+1+2)^(d+1) := by
  rw [← H.topRanks χ (Equiv.refl _) (fun _ _ ↦ rfl)]
  exact modelTarget χ D hD

theorem powerRank (H : DJV) {J : Type} [Fintype J] (m : J → ℕ)
    (hm : ∀ j, 2 ≤ m j) (e : G ≃+ ⨁ j, ZMod (m j)) (t : ℕ) (ht : 1 ≤ t)
    (hk : Fintype.card J ≤ (t+2)^t) :
    least (Occurs G) ≤ t + 2 + Finset.univ.sup m :=
  least_le (by omega) (fixedOccurs true (fixedPower true H.topRanks m hm e t ht hk))

variable [Finite G]

theorem orderOnModel {χ : F9.Bicolouring cs} (h : OnModel G χ)
    {k : ℕ} (hk : 1 ≤ k) (R : RowBound (complex χ) d k) :
    Nat.card G ≤ k ^ finrank ℤ (homology (complex χ) d) := by
  obtain ⟨D,hD,⟨u⟩⟩ := h
  rw [show ((d+1 : ℕ) : ℤ) - 1 = d by omega] at hD
  rw [show ((d+1 : ℕ) : ℤ) - 2 = (d : ℤ) - 1 by omega] at u
  obtain ⟨_,_,_,K⟩ := (orders χ (Fintype.card_fin _)).1
  exact R.finite hk K.complex K.dimension.le (by omega) hD.1 (K.vanish _ (by omega)) u

theorem coarseHeight (H : DJV) {n : ℕ} (hn : 3 ≤ n) (h : Occurs G n) :
    Nat.card G ≤ (2*(n+2)^n)^((n+1).choose 2 * (n+2)^n) := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨W,gW,fW,cs,χ,hχ⟩ := h
    let := Fintype.ofFinite W
    let := clusterFinite χ (Fintype.card_fin _)
    let : Nonempty (Cluster χ) := ⟨neg χ⟩
    have hc : 0 < Nat.card (Cluster χ) := Nat.card_pos
    have hc' := clusterEstimate χ (Fintype.card_fin _)
    have hu := orderOnModel hχ (one_le_pow₀ (by omega))
      (pathRows χ (Equiv.refl _) (fun _ _ ↦ rfl))
    have he := H.topRanks χ (Equiv.refl _) (fun _ _ ↦ rfl)
    rw [he] at hc' hu
    rw [← pow_mul] at hu
    exact hu.trans (Nat.pow_le_pow_left (by omega) _)

theorem leastOffset (H : DJV) (hh : 3 ≤ Nat.card G) :
    scale (Nat.card G) - 4 < least (Occurs G) :=
  intrinsicLower hh (coarseHeight H (leastAttained G).1 (leastAttained G).2)

theorem sharpHeight (H : DJV) (R : PolygonInput) (G : Type*) [AddCommGroup G] [Finite G] :
    Height G := by
  intro n hn h
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨W,gW,fW,cs,χ,hχ⟩ := h
    let := Fintype.ofFinite W
    rw [pow_mul,← H.topRanks χ (Equiv.refl _) (fun _ _ ↦ rfl)]
    exact orderOnModel hχ (one_le_pow₀ (by omega))
      (modelRows R χ (Equiv.refl _) (fun _ _ ↦ rfl) (by omega))

theorem sharpInputs (H : DJV) (R : PolygonInput) (G : Type*) [AddCommGroup G] [Finite G] :
    FiniteInputs G (Occurs G) := rankInputs H.capacity (sharpHeight H R G)

theorem fixedSharpInputs (H : DJV) (R : PolygonInput) (b : Bool)
    (G : Type*) [AddCommGroup G] [Finite G] : FiniteInputs G (Fixed b G) :=
  fixedInputs b H.topRanks (fun n hn h ↦ sharpHeight H R G n hn (fixedOccurs b h))

theorem sharpLower (H : DJV) (R : PolygonInput) (hh : 3 ≤ Nat.card G) :
    scale (Nat.card G) - 2 < least (Occurs G) := rankLower (sharpHeight H R G) hh

theorem exponentOffset (H : DJV) (hh : 3 ≤ Nat.card G) {E : ℕ}
    (he : AddMonoid.exponent G ≤ E) :
    scale (Nat.card G) - 4 < least (Occurs G) ∧
    (least (Occurs G) : ℝ) < scale (Nat.card G) + E + 4 := by
  obtain ⟨J, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  exact ⟨leastOffset H hh, rank_lt_bounded hh m hm (decomposition_invariants e).1
    (fun j ↦ (factor_le_exponent e j).trans he) (powerRank H m hm e)⟩

variable {ι : Type*} {l : Filter ι} {A : ι → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]

theorem equivalent (H : DJV) (hh : Tendsto (fun i ↦ Nat.card (A i)) l atTop) :
    (fun i ↦ (least (Occurs (A i)) : ℝ)) ~[l]
      (fun i ↦ Real.log (Real.log (Nat.card (A i))) /
        Real.log (Real.log (Real.log (Nat.card (A i))))) := by
  apply offsetEquivalent hh 4
  filter_upwards [hh.eventually_ge_atTop 3] with i hi
  exact ⟨leastOffset H hi, firstUpper hi⟩

theorem boundedFamily (H : DJV) (hh : Tendsto (fun i ↦ Nat.card (A i)) l atTop)
    (E : ℕ) (hE : ∀ᶠ i in l, AddMonoid.exponent (A i) ≤ E) :
    (fun i ↦ (least (Occurs (A i)) : ℝ) - scale (Nat.card (A i))) =O[l] (fun _ ↦ (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨E + 4, ?_⟩
  filter_upwards [hh.eventually_ge_atTop 3,hE] with i hi he
  obtain ⟨h1,h2⟩ := exponentOffset H hi he
  rw [Real.norm_eq_abs,norm_one,mul_one,abs_le]
  constructor <;> linarith

end B3Address
end
end

section

noncomputable section
namespace B3Address
open Equiv

/-- The colouring of the path by parity: `false` on the even nodes. -/
def pathColour (n : ℕ) : F9.Bicolouring (standardSystem n) where
  colour i := decide (i.val % 2 = 1)
  comm i j h := by
    rw [standard_simple, standard_simple]
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    have hp : i.val % 2 = 1 ↔ j.val % 2 = 1 := by simpa using h
    have hv : i.val ≠ j.val := fun e ↦ hij (Fin.ext e)
    apply Equiv.Perm.Disjoint.commute
    apply Equiv.Perm.disjoint_swap_swap
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, List.nodup_nil, not_false_eq_true, and_true]
    omega

variable {n : ℕ}

theorem classFix (S : Finset (Fin n)) (comm) (x : Fin (n+1))
    (h : ∀ j ∈ S, x ≠ j.castSucc ∧ x ≠ j.succ) :
    S.noncommProd (standardSystem n).simple comm x = x := by
  have hm := (MulAction.stabilizer (Perm (Fin (n+1))) x).noncommProd_mem comm
    (t := S) (f := (standardSystem n).simple) (fun j hj ↦ by
      rw [MulAction.mem_stabilizer_iff, standard_simple]
      exact swap_apply_of_ne_of_ne (h j hj).1 (h j hj).2)
  exact MulAction.mem_stabilizer_iff.mp hm

theorem classMove (S : Finset (Fin n)) (comm) (i : Fin n) (hi : i ∈ S)
    (h : ∀ j ∈ S, j ≠ i → j.val + 1 ≠ i.val ∧ i.val + 1 ≠ j.val) :
    S.noncommProd (standardSystem n).simple comm i.castSucc = i.succ ∧
      S.noncommProd (standardSystem n).simple comm i.succ = i.castSucc := by
  have key : ∀ x : Fin (n+1), (x = i.castSucc ∨ x = i.succ) →
      S.noncommProd (standardSystem n).simple comm x = swap i.castSucc i.succ x := by
    intro x hx
    have hf := classFix (S.erase i) (fun a ha b hb hab ↦ comm (Finset.mem_of_mem_erase ha)
      (Finset.mem_of_mem_erase hb) hab) x ?_
    · rw [← Finset.mul_noncommProd_erase S hi (standardSystem n).simple comm, ← standard_simple]
      exact congrArg ((standardSystem n).simple i) hf
    intro j hj
    obtain ⟨hji,hjS⟩ := Finset.mem_erase.mp hj
    have hh := h j hjS hji
    have hv : j.val ≠ i.val := fun e ↦ hji (Fin.ext e)
    rcases hx with rfl | rfl <;>
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  exact ⟨(key _ (.inl rfl)).trans (swap_apply_left _ _),
    (key _ (.inr rfl)).trans (swap_apply_right _ _)⟩

/-- The product of the even class. -/
theorem even_move (i : Fin n) (hi : i.val % 2 = 0) :
    (pathColour n).prod false i.castSucc = i.succ ∧
      (pathColour n).prod false i.succ = i.castSucc := by
  apply classMove
  · simp [pathColour]; omega
  · intro j hj _
    have : j.val % 2 = 0 := by simpa [pathColour] using hj
    omega

theorem odd_move (i : Fin n) (hi : i.val % 2 = 1) :
    (pathColour n).prod true i.castSucc = i.succ ∧
      (pathColour n).prod true i.succ = i.castSucc := by
  apply classMove
  · simp [pathColour]; omega
  · intro j hj _
    have : j.val % 2 = 1 := by simpa [pathColour] using hj
    omega

theorem odd_zero : (pathColour n).prod true 0 = 0 := by
  apply classFix
  intro j hj
  have : j.val % 2 = 1 := by simpa [pathColour] using hj
  simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  omega

/-- One cycle: every point of the path lies on the cycle of the first point. -/
theorem path_sameCycle (hn : 1 ≤ n) (x : Fin (n+1)) :
    Perm.SameCycle ((pathColour n).prod false * (pathColour n).prod true) 0 x := by
  obtain ⟨k,hk⟩ := x
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact Perm.SameCycle.refl _ _
      · have h : ((pathColour n).prod false * (pathColour n).prod true) 0 = ⟨1,hk⟩ := by
          rw [Perm.mul_apply, odd_zero]
          exact (even_move ⟨0,hn⟩ rfl).1
        rw [← h]
        exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    · have hs := ih (k-2) (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one k with he | ho
      · have h : ((pathColour n).prod false * (pathColour n).prod true) ⟨k,hk⟩ =
            ⟨k-2,by omega⟩ := by
          have h1 := (odd_move (n := n) ⟨k-1,by omega⟩ (show (k-1) % 2 = 1 by omega)).2
          have h2 := (even_move (n := n) ⟨k-2,by omega⟩ (show (k-2) % 2 = 0 by omega)).2
          have e1 : (⟨k-1,by omega⟩ : Fin n).succ = ⟨k,hk⟩ := Fin.ext (show k-1+1 = k by omega)
          have e2 : (⟨k-2,by omega⟩ : Fin n).succ = (⟨k-1,by omega⟩ : Fin n).castSucc :=
            Fin.ext (show k-2+1 = k-1 by omega)
          rw [e1] at h1
          rw [e2] at h2
          rw [Perm.mul_apply, h1, h2]
          rfl
        rw [← h] at hs
        exact Perm.sameCycle_apply_right.mp hs
      · have h : ((pathColour n).prod false * (pathColour n).prod true) ⟨k-2,by omega⟩ =
            ⟨k,hk⟩ := by
          have h1 := (odd_move (n := n) ⟨k-2,by omega⟩ (show (k-2) % 2 = 1 by omega)).1
          have h2 := (even_move (n := n) ⟨k-1,by omega⟩ (show (k-1) % 2 = 0 by omega)).1
          have e1 : (⟨k-2,by omega⟩ : Fin n).castSucc = ⟨k-2,by omega⟩ := rfl
          have e2 : (⟨k-2,by omega⟩ : Fin n).succ = (⟨k-1,by omega⟩ : Fin n).castSucc :=
            Fin.ext (show k-2+1 = k-1 by omega)
          rw [e1, e2] at h1
          rw [Perm.mul_apply, h1, h2]
          exact Fin.ext (show k-1+1 = k by omega)
        rw [← h]
        exact Perm.sameCycle_apply_right.mpr hs

/-- The order of the product of the two colour classes of the path with `n` nodes is `n + 1`. -/
theorem path_order (hn : 1 ≤ n) :
    orderOf ((pathColour n).prod false * (pathColour n).prod true) = n + 1 := by
  set c := (pathColour n).prod false * (pathColour n).prod true with hc
  have h0 : c 0 ≠ 0 := by
    rw [hc, Perm.mul_apply, odd_zero]
    have h := (even_move (n := n) ⟨0,hn⟩ rfl).1
    have e : (⟨0,hn⟩ : Fin n).castSucc = 0 := rfl
    rw [e] at h
    rw [h]
    exact Fin.succ_ne_zero _
  have hs : c.support = Finset.univ := by
    ext y
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    exact fun hy ↦ h0 ((path_sameCycle hn y).apply_eq_self_iff.mpr hy)
  have hcyc : c.IsCycle := ⟨0,h0,fun y _ ↦ path_sameCycle hn y⟩
  rw [hcyc.orderOf, hs, Finset.card_univ, Fintype.card_fin]

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 ParkingShelling B3Deletion B3Deletion.Parking

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}

/-- The library colouring with the two classes exchanged. -/
def flipColour (χ : F9.Bicolouring cs) : F16.Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

omit [Finite W] in
theorem flip_prod (χ : F9.Bicolouring cs) (b : Bool) :
    (flipColour χ).prod b = χ.prod (!b) := by
  unfold F16.Bicolouring.prod F9.Bicolouring.prod
  apply Finset.noncommProd_congr _ (fun _ _ ↦ rfl)
  ext i
  cases b <;> cases h : χ.colour i <;> simp [flipColour, h]

theorem weightPair (χ : F9.Bicolouring cs) (b : B →₀ ℝ) (i : B) :
    2 * F9.CoxeterMatrix.geometricForm M (F9.simpleRoot i) (lambdaRoot χ b) =
      colourSign χ i * b i := by
  classical
  have hw (j) : F9.CoxeterMatrix.geometricForm M (F9.simpleRoot i) (omega cs j) =
      (1 / 2 : ℝ) * if i = j then 1 else 0 := by
    have h := (F9.Glue.exists_isFundamentalWeights cs).choose_spec j i
    unfold omega
    rw [map_smul, smul_eq_mul]
    congr 1
  simp only [lambdaRoot, map_sum, map_smul, smul_eq_mul, hw, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- The point of a label, moved by the second class product, is the library point. -/
theorem xRoot_eq (χ : F9.Bicolouring cs) (b : B →₀ ℝ) :
    xRoot χ b = F16.xv (flipColour χ) b := by
  classical
  symm
  rw [F48.XApi.xv_eq_iff]
  have hf : (flipColour χ).prod false = χ.prod true := flip_prod χ false
  have ht : (flipColour χ).prod true = χ.prod false := flip_prod χ true
  rw [hf, ht, xRoot]
  change _ - F9.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) _ = _
  rw [← F9.Glue.geometricRepresentation_mul_apply, mul_assoc, F9.Bic.prod_mul_self' cs χ true,
    mul_one, F9.Bic.prod_apply' cs χ true, F9.Bic.prod_apply' cs χ false]
  simp only [weightPair]
  rw [Finset.sum_filter, Finset.sum_filter, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  conv_rhs => rw [← Finsupp.univ_sum_single b]
  apply Finset.sum_congr rfl
  intro i _
  cases h : χ.colour i <;> simp [colourSign, h, F9.simpleRoot]

theorem sheetPoint (χ : F9.Bicolouring cs) (a : Label B 0) (w : W) :
    F9.CoxeterSystem.geometricRepresentation cs w (ParkingShelling.lambda χ a) =
      F16.CoxeterSystem.geometricRepresentation cs (w * χ.prod true)
        (F16.xv (flipColour χ) (ParkingShelling.root a)) := by
  rw [← xRoot_eq, xRoot]
  change _ = F9.CoxeterSystem.geometricRepresentation cs (w * χ.prod true) _
  rw [← F9.Glue.geometricRepresentation_mul_apply, mul_assoc, F9.Bic.prod_mul_self' cs χ true,
    mul_one]
  rfl

theorem label_root (a : Label B 0) (ha : IsLabel cs a) :
    ParkingShelling.root a ∈ F16.aPos cs := by
  rcases a with i | ⟨b,k⟩
  · exact (F16.mem_aPos cs _).mpr (Or.inr ⟨i,rfl⟩)
  · exact (F16.mem_aPos cs _).mpr (Or.inl ha)

omit [Fintype B] [Finite W] in
theorem positive_ne (b : B →₀ ℝ) (hb : b ∈ F9.positiveRoots cs) (i : B) :
    b ≠ -F9.simpleRoot i := by
  rintro rfl
  have h := hb.2 i
  simp [F9.simpleRoot] at h
  linarith

omit [Fintype B] [Finite W] in
theorem root_inj (a b : Label B 0) (ha : IsLabel cs a) (hb : IsLabel cs b)
    (h : ParkingShelling.root a = ParkingShelling.root b) : a = b := by
  rcases a with i | ⟨a,k⟩ <;> rcases b with j | ⟨b,l⟩
  · have hij : (F9.simpleRoot i : B →₀ ℝ) = F9.simpleRoot j := neg_injective h
    exact congrArg Sum.inl (Finsupp.single_left_injective one_ne_zero hij)
  · exact absurd h.symm (positive_ne b hb i)
  · exact absurd h (positive_ne a ha j)
  · have hk : k = l := by omega
    subst hk
    exact congrArg (fun x ↦ Sum.inr (x,k)) h

/-- The bundled factor of an irreducible system with the exchanged colouring. -/
def factorOf [DecidableEq B] (χ : F9.Bicolouring cs) (irr : F16.IsIrreducible M) :
    F18.CoxFactor where
  B := B
  M := M
  G := W
  cs := cs
  chi := flipColour χ
  irr := irr

theorem compatIff (χ : F9.Bicolouring cs) (irr : F16.IsIrreducible M) (a b : Label B 0)
    (ha : IsLabel cs a) (hb : IsLabel cs b) (hne : a ≠ b) :
    Compatible χ a b ↔
      F16.Compat (flipColour χ) (ParkingShelling.root a) (ParkingShelling.root b) := by
  classical
  have ra := label_root a ha
  have rb := label_root b hb
  rcases a with i | ⟨a,k⟩ <;> rcases b with j | ⟨b,l⟩
  · refine Iff.trans ?_ (F59.OppAux.compat_neg_simple cs (flipColour χ) i rb).symm
    have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
    simp [Compatible, ParkingShelling.root, F9.simpleRoot, hij]
  · exact (F59.OppAux.compat_neg_simple cs (flipColour χ) i rb).symm
  · exact ((F59.OppAux.compat_symm cs (flipColour χ) ra rb).trans
      (F59.OppAux.compat_neg_simple cs (flipColour χ) j ra)).symm
  · have hk : k = l := by omega
    subst hk
    have hab : a ≠ b := fun h ↦ hne (by rw [h])
    have he := F64.euler_compat (factorOf χ irr) a b ra rb ha.2 hb.2 hab
    have hm : ({a,b} : Finset (B →₀ ℝ)) ∈ F16.gammaC (flipColour χ) ↔
        F16.Compat (flipColour χ) a b := by
      unfold F16.gammaC
      rw [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro h
        exact h.2 a (by simp) b (by simp) hab
      · intro h
        have h' := (F59.OppAux.compat_symm cs (flipColour χ) ra rb).mp h
        refine ⟨?_,?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ra
          · exact (Finset.mem_singleton.mp hx) ▸ rb
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact h
          · exact h'
          · exact absurd rfl hxy
    have hE : Compatible χ (Sum.inr (a,k) : Label B 0) (Sum.inr (b,k)) ↔
        0 ≤ E χ a b ∧ 0 ≤ E χ b a := by simp [Compatible]
    rw [hE]
    refine Iff.trans ?_ (he.symm.trans ?_)
    · unfold E
      rw [xRoot_eq, xRoot_eq, F9.Glue.geometricForm_comm (M := M) a,
        F9.Glue.geometricForm_comm (M := M) b]
      exact and_comm
    · exact hm

/-- The library vertex of a vertex of the finite parking model. -/
def toVertex (χ : F9.Bicolouring cs) : Vertex χ ↪ F16.CPFVtx B where
  toFun v := ⟨ParkingShelling.root v.point.1, v.point.2⟩
  inj' := by
    classical
    rintro ⟨⟨a,x⟩,hx⟩ ⟨⟨b,y⟩,hy⟩ h
    have valid : ∀ p : Point B 0, p ∈ vertices (parking χ false 0) → IsLabel cs p.1 := by
      rintro p ⟨_,⟨f,w,hf,_,rfl⟩,hp⟩
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
      exact hf.1 c hc
    have h1 : a = b := root_inj a b (valid _ hx) (valid _ hy) (congrArg F16.CPFVtx.root h)
    have h2 : x = y := congrArg F16.CPFVtx.pt h
    subst h1; subst h2; rfl

/-- The label of an almost positive root. -/
def labelOf (r : B →₀ ℝ) : Label B 0 :=
  open Classical in if h : ∃ i, r = -F9.simpleRoot i then .inl h.choose else .inr (r,0)

theorem root_labelOf (r : B →₀ ℝ) : ParkingShelling.root (labelOf r) = r := by
  unfold labelOf
  split_ifs with h
  · exact h.choose_spec.symm
  · rfl

theorem labelOf_valid (r : B →₀ ℝ) (hr : r ∈ F16.aPos cs) : IsLabel cs (labelOf r) := by
  unfold labelOf
  split_ifs with h
  · trivial
  · exact ((F16.mem_aPos cs r).mp hr).resolve_right h

theorem face_gamma (χ : F9.Bicolouring cs) (irr : F16.IsIrreducible M) (f : Finset (Label B 0)) :
    (∀ a ∈ f, IsLabel cs a) →
    (LabelFace χ f ↔ open Classical in f.image ParkingShelling.root ∈ F16.gammaC (flipColour χ)) := by
  classical
  intro hv
  unfold F16.gammaC
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro hf
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact label_root a (hv a ha)
    · intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      have hab : a ≠ b := fun h ↦ hxy (congrArg _ h)
      exact (compatIff χ irr a b (hv a ha) (hv b hb) hab).mp (hf.2 a ha b hb hab)
  · intro hg
    refine ⟨hv,?_⟩
    intro a ha b hb hab
    exact (compatIff χ irr a b (hv a ha) (hv b hb) hab).mpr
      (hg.2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
        (fun h ↦ hab (root_inj a b (hv a ha) (hv b hb) h)))

theorem map_toVertex (χ : F9.Bicolouring cs) (s : Finset (Vertex χ)) (f : Finset (Label B 0))
    (w : W) (h : s.map (embed χ) = pointFace χ f w) :
    s.map (toVertex χ) = open Classical in (f.image ParkingShelling.root).image fun a ↦
      (⟨a, F16.CoxeterSystem.geometricRepresentation cs (w * χ.prod true)
        (F16.xv (flipColour χ) a)⟩ : F16.CPFVtx B) := by
  classical
  let ρ : Point B 0 → F16.CPFVtx B := fun p ↦ ⟨ParkingShelling.root p.1, p.2⟩
  have h1 : s.map (toVertex χ) = (s.map (embed χ)).image ρ := by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    rfl
  rw [h1, h, pointFace, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro a _
  exact congrArg (F16.CPFVtx.mk (ParkingShelling.root a)) (sheetPoint χ a w)

/-- The two models are the same complex on the vertices of the first one. -/
theorem modelImage (χ : F9.Bicolouring cs) (irr : F16.IsIrreducible M) :
    (complex χ).image (Finset.map (toVertex χ)) = F16.cpf cs (flipColour χ) := by
  classical
  ext S
  rw [Finset.mem_image]
  simp only [F16.cpf, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨f,w,hf,_,he⟩ := (finiteModel_mem _ _ _).mp hs
    refine ⟨f.image ParkingShelling.root, w * χ.prod true, ?_, ?_⟩
    · convert (face_gamma χ irr f hf.1).mp hf
    · rw [map_toVertex χ s f w he]
  · rintro ⟨g,w,hg,rfl⟩
    have hv : ∀ a ∈ g.image labelOf, IsLabel cs a := by
      intro a ha
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
      have hs : g ⊆ F16.aPos cs := by
        unfold F16.gammaC at hg
        exact Finset.mem_powerset.mp (Finset.mem_filter.mp hg).1
      exact labelOf_valid r (hs hr)
    have hi : (g.image labelOf).image ParkingShelling.root = g := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := g)]
      exact Finset.image_congr fun r _ ↦ root_labelOf r
    have hf : LabelFace χ (g.image labelOf) := by
      refine (face_gamma χ irr _ hv).mpr ?_
      convert hg
    obtain ⟨s,hs⟩ := represent χ _ (show pointFace χ (g.image labelOf) (w * χ.prod true) ∈
      parking χ false 0 from ⟨_,_,hf,by simp,rfl⟩)
    refine ⟨s, (finiteModel_mem _ _ _).mpr ?_, ?_⟩
    · rw [hs]
      exact ⟨_,_,hf,by simp,rfl⟩
    · rw [map_toVertex χ s _ _ hs]
      have hw : w * χ.prod true * χ.prod true = w := by
        rw [mul_assoc, F9.Bic.prod_mul_self' cs χ true, mul_one]
      rw [hw, hi]

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 B3Deletion B3Deletion.Parking Module
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder

theorem pathConnected (d : ℕ) : F16.IsIrreducible (CoxeterMatrix.A (d+1)) := by
  have reach : ∀ z : Fin (d+1),
      (F16.coxeterGraph (CoxeterMatrix.A (d+1))).Reachable 0 z := by
    intro z
    induction z using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [F16.coxeterGraph, SimpleGraph.fromRel_adj]
      refine ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
      simp [CoxeterMatrix.A, Fin.ext_iff]
  exact ⟨⟨0⟩, { preconnected := fun u v ↦ (reach u).symm.trans (reach v), nonempty := ⟨0⟩ }⟩

section General
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}

/-- The top homology of the finite parking model for every finite irreducible system. -/
theorem modelTop (χ : F9.Bicolouring cs) (irr : F16.IsIrreducible M) {d : ℕ}
    (hd : Fintype.card B = d + 1) :
    Nonempty (homology (complex χ) d ≃ₗ[ℤ]
      (Fin ((orderOf (χ.prod false * χ.prod true) + 1) ^ (d+1)) → ℤ)) := by
  let Q : F18.CoxFactor := factorOf χ irr
  have hs : F11.SimpIso (complex χ) (F16.cpf cs (flipColour χ)) := by
    have h := F11.Iso.simpIso_image (toVertex χ) (complex χ) (isComplex χ)
    rwa [modelImage χ irr] at h
  obtain ⟨u⟩ := (F11.simpIso_homIso _ _ hs).2 d
  obtain ⟨_,hdim,hfree,hfin,hrank⟩ := P4T22H.unitProof_P4T22H Q
  have hn : @Fintype.card Q.B Q.instFintype = d + 1 := hd
  rw [hn] at hdim
  have hd' : dim (F16.cpf cs (flipColour χ)) = (d : ℤ) := by
    refine Eq.trans hdim ?_
    push_cast; ring
  change Module.Free ℤ (homology (F16.cpf cs (flipColour χ)) (dim (F16.cpf cs (flipColour χ)))) at hfree
  change Module.Finite ℤ (homology (F16.cpf cs (flipColour χ)) (dim (F16.cpf cs (flipColour χ)))) at hfin
  change finrank ℤ (homology (F16.cpf cs (flipColour χ)) (dim (F16.cpf cs (flipColour χ)))) =
    (orderOf ((flipColour χ).prod true * (flipColour χ).prod false) + 1) ^ _ at hrank
  rw [hd'] at hfree hfin hrank
  rw [hn] at hrank
  have ho : (flipColour χ).prod true * (flipColour χ).prod false =
      χ.prod false * χ.prod true := by
    rw [flip_prod, flip_prod]
    rfl
  rw [ho] at hrank
  let : Module.Free ℤ (homology (F16.cpf cs (flipColour χ)) d) := hfree
  let : Module.Finite ℤ (homology (F16.cpf cs (flipColour χ)) d) := hfin
  exact ⟨u.trans (LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; exact hrank))⟩

end General

/-- The named input of the least-rank theorem, with no hypothesis. -/
theorem djv : DJV := by
  intro d _
  obtain ⟨u⟩ := modelTop (pathColour (d+1)) (pathConnected d) (d := d) (Fintype.card_fin _)
  rw [path_order (by omega)] at u
  exact ⟨pathColour (d+1), ⟨u⟩⟩

section Numbered
variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : ℕ}

/-- The rank for every colouring and every numbered model of type A. -/
theorem numberedRank (χ : F9.Bicolouring cs) (e : Fin (d+1) ≃ B)
    (he : ∀ i j, M (e i) (e j) = CoxeterMatrix.A (d+1) i j) :
    finrank ℤ (homology (complex χ) d) = (d+1+2)^(d+1) :=
  numberedBetti djv χ e he

end Numbered

/-- the same statement with `n + 1` in place of `n + 2` is false. -/
theorem plant_base_false : ¬ ∀ d : ℕ, 1 ≤ d → ∃ ψ : F9.Bicolouring (standardSystem (d+1)),
    Nonempty (homology (complex ψ) d ≃ₗ[ℤ] (Fin ((d+1+1)^(d+1)) → ℤ)) := by
  intro h
  obtain ⟨ψ,⟨u⟩⟩ := h 1 le_rfl
  have h1 := numberedRank (d := 1) ψ (Equiv.refl _) (fun _ _ ↦ rfl)
  have h2 := u.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
  have h3 := h1.symm.trans h2
  norm_num at h3

end B3Address
end
end

section

noncomputable section
namespace B3Address
open F1 Module B3Deletion B3Deletion.Parking B3Rank
open Filter Asymptotics

/-- The rank of the top homology for every colouring and every numbered model of type A. -/
theorem topRanks_free : TopRanks := djv.topRanks

theorem capacity_free : TopLower := djv.capacity

variable {G : Type*} [AddCommGroup G] [Finite G]

theorem leastOffset_free (hh : 3 ≤ Nat.card G) :
    scale (Nat.card G) - 4 < least (Occurs G) := leastOffset djv hh

theorem exponentOffset_free (hh : 3 ≤ Nat.card G) {E : ℕ} (he : AddMonoid.exponent G ≤ E) :
    scale (Nat.card G) - 4 < least (Occurs G) ∧
    (least (Occurs G) : ℝ) < scale (Nat.card G) + E + 4 := exponentOffset djv hh he

variable {ι : Type*} {l : Filter ι} {A : ι → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]

/-- The growth law of the least rank, with no hypothesis on the complex. -/
theorem equivalent_free (hh : Tendsto (fun i ↦ Nat.card (A i)) l atTop) :
    (fun i ↦ (least (Occurs (A i)) : ℝ)) ~[l]
      (fun i ↦ Real.log (Real.log (Nat.card (A i))) /
        Real.log (Real.log (Real.log (Nat.card (A i))))) := equivalent djv hh

/-- Bounded error for groups of bounded exponent, with no hypothesis on the complex. -/
theorem boundedFamily_free (hh : Tendsto (fun i ↦ Nat.card (A i)) l atTop)
    (E : ℕ) (hE : ∀ᶠ i in l, AddMonoid.exponent (A i) ≤ E) :
    (fun i ↦ (least (Occurs (A i)) : ℝ) - scale (Nat.card (A i))) =O[l] (fun _ ↦ (1 : ℝ)) :=
  boundedFamily djv hh E hE

end B3Address
end
end

