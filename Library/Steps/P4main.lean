/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.Steps.P4dmex
public import Library.Base048.RlApi
public import Library.Steps.P4dimb
public import Library.Steps.P4l31c
public import Library.Steps.P4p51ni
public import Library.Steps.P4t52
public import Library.Steps.P4rk2z
public import Library.Steps.P4dmex
public import Library.Steps.P4d5p
public import Library.Steps.P4dkd
public import Library.Steps.P4l31w
public import Library.Steps.P4l31d
public import Library.Steps.P4djz
public import Library.Base073.Tripod
public import Library.Base073.Main
public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped BigOperators Classical

namespace PaperIV

open F16
open scoped Matrix
noncomputable section

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

abbrev V (B : Type) := B →₀ ℝ

abbrev rho (cs : CoxeterSystem M W) (w : W) : Module.End ℝ (V B) :=
  F16.CoxeterSystem.geometricRepresentation cs w

def fixed (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (V B) :=
  LinearMap.ker (rho cs w - 1)

def moved (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (V B) :=
  LinearMap.range (rho cs w - 1)

def realFixedRank (cs : CoxeterSystem M W) (w : W) : ℕ :=
  Module.finrank ℝ (fixed cs (w ^ 2))

noncomputable def colourClass [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Refl → Finset B
  | .S => Finset.univ.filter (fun i => χ.colour i = false)
  | .SR => Finset.univ.filter (fun i => χ.colour i = true)

def paritySign (a : ℤ) : ℤ := if a % 2 = 0 then 1 else -1

def reducedEuler {α : Type*} (X : Finset (Finset α)) : ℤ :=
  ∑ f ∈ X, paritySign ((f.card : ℤ) - 1)

noncomputable def sphereCount [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (w : W) : ℤ :=
  paritySign (F1.dim (Kfw cs χ F w)) * reducedEuler (Kfw cs χ F w)

/-- Each conjugate eigenvalue pair is counted once, with its multiplicity. -/
def nonrealPairs [Fintype B] (cs : CoxeterSystem M W) (w : W) : ℕ :=
  (((rho cs w).charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z => 0 < z.im)).card

def NoRealEigenvalue (cs : CoxeterSystem M W) (w : W) : Prop :=
  ∀ t : ℝ, (rho cs w).eigenspace t = ⊥

def ParabolicPresentation (cs : CoxeterSystem M W) (P : Subgroup W)
    (x : W) (I : Set B) : Prop :=
  ∀ u : W, u ∈ P ↔ x⁻¹ * u * x ∈ F16.parabolic cs I

def parabolicClosure (cs : CoxeterSystem M W) (w : W) : Subgroup W :=
  sInf {P | w ∈ P ∧ ∃ x I, ParabolicPresentation cs P x I}

def parabolicRoots (cs : CoxeterSystem M W) (w : W) : Set (V B) :=
  {a | a ∈ F16.roots cs ∧ F16.rootRefl cs a ∈ parabolicClosure cs (w ^ 2)}

def residualRoots (cs : CoxeterSystem M W) (w : W) : Set (V B) :=
  {a | a ∈ F16.roots cs ∧ ∀ v ∈ (rho cs w).eigenspace 1 ⊔ (rho cs w).eigenspace (-1),
    F16.CoxeterMatrix.geometricForm M a v = 0}

/-- The labelled diagram D_r has a path on the first r - 1 nodes, with the last node
attached to node r - 3, using zero-based indices. -/
def dLabel {r : ℕ} (i j : Fin r) : ℕ :=
  let x := min i.val j.val
  let y := max i.val j.val
  if i = j then 1
  else if (x + 1 = y ∧ y + 1 < r) ∨ (x + 3 = r ∧ y + 1 = r) then 3
  else 2

def IsTypeDOn (M : CoxeterMatrix B) (I : Set B) (r : ℕ) : Prop :=
  4 ≤ r ∧ ∃ e : I ≃ Fin r, ∀ i j : I, M i.val j.val = dLabel (e i) (e j)

def IsDiagramComponent (M : CoxeterMatrix B) (I C : Set B) : Prop :=
  C ⊆ I ∧ ((F16.coxeterGraph M).induce C).Connected ∧
    ∀ i ∈ C, ∀ j ∈ I, (F16.coxeterGraph M).Adj i j → j ∈ C

/-- A standard parabolic presentation identifies the component and its reflection group
inside W. Equality on the simple roots is equality of the actions on its span. -/
def HasInnerEvenDComponent (cs : CoxeterSystem M W) (w : W) : Prop :=
  ∃ x I C k, ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I ∧
    IsDiagramComponent M I C ∧ 2 ≤ k ∧ IsTypeDOn M C (2 * k) ∧
    ∃ u ∈ F16.parabolic cs C,
      ∀ i ∈ C, rho cs w (rho cs x (F16.simpleRoot i)) = rho cs (x * u) (F16.simpleRoot i)

def obstruction (cs : CoxeterSystem M W) (w : W) : ℕ :=
  if HasInnerEvenDComponent cs w then 1 else 0

def IsBranchNode (M : CoxeterMatrix B) (i : B) : Prop :=
  ∃ a b c : B, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (F16.coxeterGraph M).Adj i a ∧ (F16.coxeterGraph M).Adj i b ∧
    (F16.coxeterGraph M).Adj i c

def branchSign [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) : ℤ :=
  if ∃ i ∈ colourClass χ F, IsBranchNode M i then 1 else -1

def SameClosureType (cs : CoxeterSystem M W) (u v : W) : Prop :=
  ∃ (x y : W) (I J : Set B) (e : I ≃ J),
    ParabolicPresentation cs (parabolicClosure cs (u ^ 2)) x I ∧
    ParabolicPresentation cs (parabolicClosure cs (v ^ 2)) y J ∧
    ∀ i j : I, M i.val j.val = M (e i).val (e j).val

def movingDet (cs : CoxeterSystem M W) (w : W) : ℝ :=
  LinearMap.det (M := ↥(moved cs (w ^ 2))) ((1 - rho cs w).restrict (p := moved cs (w ^ 2))
    (q := moved cs (w ^ 2)) (by
      intro v hv
      obtain ⟨u, rfl⟩ := hv
      refine ⟨(1 - rho cs w) u, ?_⟩
      have hp : rho cs (w ^ 2) = (rho cs w) ^ 2 :=
        map_pow (F16.CoxeterSystem.geometricRepresentation cs) w 2
      have hc : Commute (rho cs (w ^ 2)) (rho cs w) := by
        rw [hp]
        exact (Commute.refl (rho cs w)).pow_left 2
      have he : rho cs (w ^ 2) (rho cs w u) = rho cs w (rho cs (w ^ 2) u) :=
        DFunLike.congr_fun hc.eq u
      change (rho cs (w ^ 2) - 1) ((1 - rho cs w) u) =
        (1 - rho cs w) ((rho cs (w ^ 2) - 1) u)
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, he]
      abel))

def valuationBit (cs : CoxeterSystem M W) (w : W) : ℕ :=
  padicValNat 2 (Nat.floor (movingDet cs w)) % 2

def dSimpleRoot {r : ℕ} (i : Fin r) (j : Fin r) : ℝ :=
  if i.val + 1 = r then
    if j.val + 1 = r ∨ j.val + 2 = r then 1 else 0
  else if j = i then 1 else if j.val = i.val + 1 then -1 else 0

def negativeEvenCycles {r : ℕ} (π : Equiv.Perm (Fin r)) (signs : Fin r → ℝ) : ℕ :=
  (π.cycleFactorsFinset.filter (fun c => Even c.support.card ∧
    (∏ i ∈ c.support, signs i) = -1)).card

def TypeDConclusions [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  let n := Fintype.card B
  ∀ labels : B ≃ Fin n, 4 ≤ n → (∀ i j, M i j = dLabel (labels i) (labels j)) →
    (∃ frame : V B ≃ₗ[ℝ] (Fin n → ℝ),
      (∀ i, frame (F16.simpleRoot i) = (Real.sqrt 2)⁻¹ • dSimpleRoot (labels i)) ∧
      ∀ w : W, ∃ (π : Equiv.Perm (Fin n)) (signs : Fin n → ℝ),
        (∀ i, signs i = -1 ∨ signs i = 1) ∧
        (∀ v j, frame (rho cs w v) j = signs (π.symm j) * frame v (π.symm j)) ∧
        (obstruction cs w = 1 ↔
          0 < negativeEvenCycles π signs ∧ Even (negativeEvenCycles π signs))) ∧
    (∀ w : W, ∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w) ∧
    (∀ u v : W, SameClosureType cs u v →
      nonrealPairs cs u = nonrealPairs cs v ∧
      (valuationBit cs u = valuationBit cs v →
        obstruction cs u = obstruction cs v ∧
          ∀ F, F1.dim (Kfw cs χ F u) = F1.dim (Kfw cs χ F v)))

def TypeD5Witness : Prop :=
  ∃ M₅ : CoxeterMatrix (Fin 5), (∀ i j, M₅ i j = dLabel i j) ∧
    ∃ _ : Finite M₅.Group, ∃ u v : M₅.Group,
      SameClosureType M₅.toCoxeterSystem u v ∧
      obstruction M₅.toCoxeterSystem u ≠ obstruction M₅.toCoxeterSystem v

/-- The chain action sends the oriented face to its image, with the orientation
sign of the induced vertex permutation. -/
def chainAction {α : Type*} [LinearOrder α] (X : Finset (Finset α))
    (g : α → α) (a : ℤ) : Module.End ℤ (F1.Chains X a) :=
  Matrix.mulVecLin (fun t s : F1.faces X a =>
    if s.val.image g = t.val then
      (-1 : ℤ) ^ ((s.val ×ˢ s.val).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card
    else 0)

/-- The induced endomorphism, expressed by its action on every cycle class. -/
def IsInduced {α : Type*} [LinearOrder α] (X : Finset (Finset α)) (g : α → α) (a : ℤ)
    (T : Module.End ℤ (F1.homology X a)) : Prop :=
  ∀ z : LinearMap.ker (F1.bd X a (a - 1)),
    ∃ z' : LinearMap.ker (F1.bd X a (a - 1)),
      z'.val = chainAction X g a z.val ∧ T (Submodule.Quotient.mk z) = Submodule.Quotient.mk z'

abbrev topDegree (B : Type) [Fintype B] : ℤ := (Fintype.card B : ℤ) - 1

abbrev topHomology [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :=
  F1.homology (cpf cs χ) (topDegree B)

def signCharacter [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) : ℤ :=
  let other := match F with | .S => Refl.SR | .SR => Refl.S
  (-1) ^ (colourClass χ other).card

def twistedTrace [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl)
    (T : Module.End ℤ (topHomology cs χ)) : ℤ :=
  LinearMap.trace ℤ _ T * signCharacter χ F

def aLabel {r : ℕ} (i j : Fin r) : ℕ :=
  if i = j then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3 else 2

def typeASign {r : ℕ} (π : Equiv.Perm (Fin r)) : ℤ :=
  let e := (π.cycleType.filter Even).card
  let o := (π.cycleType.filter Odd).card + (r - π.support.card)
  (-1) ^ (e + (r - o) / 2)

def TypeAConclusions [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  let n := Fintype.card B
  ∀ labels : B ≃ Fin n, (∀ i j, M i j = aLabel (labels i) (labels j)) →
    ∃ ψ : W ≃* Equiv.Perm (Fin (n + 1)),
      (∀ i, ψ (cs.simple i) = Equiv.swap (labels i).castSucc (labels i).succ) ∧
      ∀ (w : W) (F : Refl) (T : Module.End ℤ (topHomology cs χ)),
        IsInduced (cpf cs χ) (Tmap χ F w) (topDegree B) T →
        twistedTrace χ F T = typeASign (ψ w) * sphereCount cs χ F w

def IsDihedralType (M : CoxeterMatrix B) (k : ℕ) : Prop :=
  ∃ e : B ≃ Fin 2, ∀ i j : B, M i j = if e i = e j then 1 else k

def IsRotation [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w : W) : Prop :=
  ∃ r : ℕ, w = (χ.prod true * χ.prod false) ^ r

abbrev Lattice (N c : ℕ) := Sum (Fin N) (Fin c × Bool) → ℤ

/-- Diagonal rank-one action and the swap on each free C₂ summand. -/
def latticeAction (s : ℤ) (N c : ℕ) : Module.End ℤ (Lattice N c) :=
  LinearMap.pi (fun
    | .inl i => s • LinearMap.proj (.inl i)
    | .inr (i, b) => LinearMap.proj (.inr (i, !b)))

def HasLatticeModel {H : Type*} [AddCommGroup H] (T : Module.End ℤ H)
    (s : ℤ) (N c : ℕ) : Prop :=
  ∃ e : H ≃ₗ[ℤ] Lattice N c, ∀ v, e (T v) = latticeAction s N c (e v)

def RankInDegree {α : Type*} [LinearOrder α] (X : Finset (Finset α)) (d : ℤ) (N : ℕ) : Prop :=
  Nonempty (F1.homology X d ≃ₗ[ℤ] (Fin N → ℤ)) ∧
    ∀ j : ℤ, j ≠ d → Subsingleton (F1.homology X j)

def subdivision {α : Type*} [DecidableEq α] (X : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (X.erase ∅).powerset.filter (fun c =>
    ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s)

def GeneralInvolutionConclusions : Prop :=
  (∀ (α : Type) [LinearOrder α] (X : Finset (Finset α)) (g : Equiv.Perm α),
    F1.IsComplex X → (∀ s ∈ X, s.image g ∈ X) → g ^ 2 = 1 →
    ∀ a z : ℤ, ∀ L N : ℕ,
      (∀ s ∈ X, s.image g = s → ∀ v ∈ s, g v = v) →
      RankInDegree X a L → RankInDegree (X.filter (fun s => s.image g = s)) z N →
      ∃ T : Module.End ℤ (F1.homology X a), IsInduced X g a T ∧
        L = N + 2 * ((L - N) / 2) ∧
        HasLatticeModel T (paritySign (a - z)) N ((L - N) / 2)) ∧
  (∀ (α : Type) [DecidableEq α] (X : Finset (Finset α)) (g : Equiv.Perm α),
    ∀ c ∈ subdivision X, c.image (fun s => s.image g) = c → ∀ s ∈ c, s.image g = s)

def DimensionConclusions [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (w : W) (F : Refl), F1.dim (Kfw cs χ F w) =
    ((colourClass χ F).card : ℤ) - 1 - nonrealPairs cs w + branchSign χ F * obstruction cs w) ∧
  (∀ w : W, F1.dim (Kfw cs χ .S w) + F1.dim (Kfw cs χ .SR w) = (realFixedRank cs w : ℤ) - 2 ∧
    (realFixedRank cs w : ℤ) - 2 = (Fintype.card B : ℤ) - 2 - F48.reflLength cs (w ^ 2)) ∧
  (∀ w : W, Module.finrank ℝ (Submodule.span ℝ (parabolicRoots cs w)) = 2 * nonrealPairs cs w ∧
    residualRoots cs w = parabolicRoots cs w ∧
    (obstruction cs w = 1 ↔ HasInnerEvenDComponent cs w)) ∧
  (∀ w : W, w ^ 2 = 1 → ∀ F, F1.dim (Kfw cs χ F w) + 1 = (colourClass χ F).card) ∧
  TypeDConclusions cs χ

def TraceConclusions [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  let h := χ.order
  (∀ (w : W) (F : Refl),
    let N := sphereCount cs χ F w
    let s := (-1 : ℤ) ^ (nonrealPairs cs w + obstruction cs w)
    ∃ T : Module.End ℤ (topHomology cs χ), IsInduced (cpf cs χ) (Tmap χ F w) (topDegree B) T ∧
      twistedTrace χ F T = s * N ∧ 0 ≤ N ∧ obstruction cs w ∈ ({0, 1} : Set ℕ) ∧
      N ≡ ((h + 1 : ℕ) ^ realFixedRank cs w : ℤ) [ZMOD 2] ∧
      (Even h → twistedTrace χ F T ≠ 0 ∧ Int.sign (twistedTrace χ F T) = s) ∧
      (Odd h → NoRealEigenvalue cs w → N = 1) ∧
      (Odd h → ¬ NoRealEigenvalue cs w → Even N)) ∧
  (∀ k : ℕ, 3 ≤ k → Odd k → IsDihedralType M k → ∀ F : Refl,
    sphereCount cs χ F 1 = (k : ℤ) - 1 ∧
    (∀ w : W, cs.IsReflection w → sphereCount cs χ F w = 2) ∧
    (∀ w : W, w ≠ 1 → IsRotation χ w → sphereCount cs χ F w = 1)) ∧
  TypeAConclusions cs χ

def IntegralConclusions [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (w : W), w ^ 2 = 1 → ∀ F : Refl,
    let N := (sphereCount cs χ F w).toNat
    let L := (χ.order + 1) ^ Fintype.card B
    let c := (L - N) / 2
    ∃ T : Module.End ℤ (topHomology cs χ), IsInduced (cpf cs χ) (Tmap χ F w) (topDegree B) T ∧
      T ^ 2 = 1 ∧ (N : ℤ) = sphereCount cs χ F w ∧ L = N + 2 * c ∧
      HasLatticeModel (signCharacter χ F • T) 1 N c ∧
      sphereCount cs χ F w = (L : ℤ) -
        2 * Module.finrank (ZMod 2) (LinearMap.range ((T - 1).baseChange (ZMod 2)))

/-- The three headline theorems in the introduction, conjoined as one proposition. -/
def MainStatement : Prop :=
  (∀ (B W : Type) [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
      (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    F16.IsIrreducible M → 2 ≤ Fintype.card B →
    DimensionConclusions cs χ ∧ TraceConclusions cs χ ∧ IntegralConclusions cs χ) ∧
  TypeD5Witness ∧ GeneralInvolutionConclusions

/-- The fixed space of a square splits into the two real eigenspaces. -/
theorem ker_sq_sub_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) :
    LinearMap.ker (T ^ 2 - 1) = T.eigenspace 1 ⊔ T.eigenspace (-1) := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    pow_two, Module.End.mul_apply, Submodule.mem_sup, Module.End.mem_eigenspace_iff,
    one_smul, neg_smul]
  constructor
  · intro hx
    refine ⟨(1 / 2 : ℝ) • (x + T x), ?_, (1 / 2 : ℝ) • (x - T x), ?_, ?_⟩
    · rw [map_smul, map_add, hx, add_comm (T x)]
    · rw [map_smul, map_sub, hx, ← smul_neg, neg_sub]
    · calc
        _ = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x := by
          rw [smul_add, smul_sub]
          abel
        _ = x := by rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  · rintro ⟨u, hu, v, hv, rfl⟩
    simp [map_add, hu, hv]

theorem eigenspace_one_inf_neg_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) : T.eigenspace 1 ⊓ T.eigenspace (-1) = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot, Module.End.mem_eigenspace_iff,
    one_smul, neg_smul]
  constructor
  · rintro ⟨hu, hv⟩
    have h : (2 : ℝ) • x = 0 := by
      calc
        (2 : ℝ) • x = x + x := two_smul ℝ x
        _ = -x + x := congrArg (· + x) (hu.symm.trans hv)
        _ = 0 := neg_add_cancel x
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  · rintro rfl
    simp

theorem finrank_fixed_sq [Fintype B] (cs : CoxeterSystem M W) (w : W) :
    realFixedRank cs w = Module.finrank ℝ ((rho cs w).eigenspace 1) +
      Module.finrank ℝ ((rho cs w).eigenspace (-1)) := by
  unfold realFixedRank fixed
  rw [show rho cs (w ^ 2) = (rho cs w) ^ 2 from
    map_pow (F16.CoxeterSystem.geometricRepresentation cs) w 2, ker_sq_sub_one]
  have h := Submodule.finrank_sup_add_finrank_inf_eq ((rho cs w).eigenspace 1)
    ((rho cs w).eigenspace (-1))
  rw [eigenspace_one_inf_neg_one (rho cs w)] at h
  simpa using h

theorem fixed_sq_add_reflection_length [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) :
    F48.reflLength cs (w ^ 2) + realFixedRank cs w = Fintype.card B :=
  F48.RlApi.reflLength_add_finrank_ker cs (w ^ 2)

theorem mem_fixed_iff (cs : CoxeterSystem M W) (w : W) (v : V B) :
    v ∈ fixed cs w ↔ rho cs w v = v := by
  simp only [fixed, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

/-- The intersection of the reflecting hyperplanes indexed by I. -/
def wallSpace (M : CoxeterMatrix B) (I : Set B) : Submodule ℝ (V B) :=
  ⨅ i : I, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i.val))

theorem mem_wallSpace_iff (I : Set B) (v : V B) :
    v ∈ wallSpace M I ↔ ∀ i ∈ I, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) v = 0 := by
  simp [wallSpace, LinearMap.mem_ker, Subtype.forall]

theorem parabolic_is_fixer [Finite W] (cs : CoxeterSystem M W)
    {P : Subgroup W} {x : W} {I : Set B} (hP : ParabolicPresentation cs P x I) :
    P = F73.fixer cs ((wallSpace M I).map (rho cs x)) := by
  ext u
  rw [hP u, ← F49.stab_perp cs I, F73.RootApi.mem_fixer_iff]
  have hconj (v : V B) : rho cs (x⁻¹ * u * x) v = rho cs x⁻¹ (rho cs u (rho cs x v)) := by
    simp only [rho, F16.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro h v hv
    obtain ⟨z, hz, rfl⟩ := hv
    have hh := h z ((mem_wallSpace_iff I z).mp hz)
    rw [hconj] at hh
    exact (F16.Glue.geometricRepresentation_apply_injective cs x⁻¹)
      (hh.trans (F16.Glue.geometricRepresentation_inv_apply_apply cs x z).symm)
  · intro h v hv
    have hh := h (rho cs x v) (Submodule.mem_map_of_mem ((mem_wallSpace_iff I v).mpr hv))
    change rho cs u (rho cs x v) = rho cs x v at hh
    rw [hconj, hh]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs x v

theorem parabolicClosure_eq_fixer [Fintype B] [Finite W] (cs : CoxeterSystem M W) (u : W) :
    parabolicClosure cs u = F73.fixer cs (fixed cs u) := by
  apply le_antisymm
  · apply sInf_le
    obtain ⟨x, I, h⟩ := (F73.Fix.fixer_conj_parabolic cs (fixed cs u)).1
    refine ⟨?_, x, I, ?_⟩
    · exact (F73.RootApi.mem_fixer_iff cs _ u).2 (fun v hv => (mem_fixed_iff cs u v).mp hv)
    · intro v
      rw [h, F73.RootApi.mem_map_conj]
  · apply le_sInf
    intro P hP
    obtain ⟨hu, x, I, hI⟩ := hP
    rw [parabolic_is_fixer cs hI] at hu ⊢
    intro v hv z hz
    exact hv z ((mem_fixed_iff cs u z).mpr (hu z hz))

theorem residualRoots_eq_parabolicRoots [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) : residualRoots cs w = parabolicRoots cs w := by
  have hp : rho cs (w ^ 2) = (rho cs w) ^ 2 :=
    map_pow (F16.CoxeterSystem.geometricRepresentation cs) w 2
  have hf : fixed cs (w ^ 2) = (rho cs w).eigenspace 1 ⊔ (rho cs w).eigenspace (-1) := by
    rw [fixed, hp, ker_sq_sub_one]
  ext a
  change (a ∈ F16.roots cs ∧ _) ↔ a ∈ F16.roots cs ∧ _
  rw [← hf, parabolicClosure_eq_fixer]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, (F73.RootApi.rootRefl_mem_fixer_iff cs ha _).mpr h⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, (F73.RootApi.rootRefl_mem_fixer_iff cs ha _).mp h⟩

theorem parabolicRootSpan [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    Submodule.span ℝ (parabolicRoots cs w) =
      (F16.CoxeterMatrix.geometricForm M).orthogonal (fixed cs (w ^ 2)) := by
  unfold parabolicRoots
  rw [parabolicClosure_eq_fixer]
  exact (F73.Fix.fixer_rootspan cs (w ^ 2)).2

theorem parabolicRank_eq_reflectionLength [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ (Submodule.span ℝ (parabolicRoots cs w)) = F48.reflLength cs (w ^ 2) := by
  rw [parabolicRootSpan, LinearMap.BilinForm.finrank_orthogonal
    (F73.RootApi.geometricForm_nondegenerate cs), Module.finrank_finsupp_self]
  have h := fixed_sq_add_reflection_length cs w
  change F48.reflLength cs (w ^ 2) + Module.finrank ℝ (fixed cs (w ^ 2)) = Fintype.card B at h
  exact (Nat.eq_sub_of_add_eq h).symm

theorem obstruction_eq_one_iff (cs : CoxeterSystem M W) (w : W) :
    obstruction cs w = 1 ↔ HasInnerEvenDComponent cs w := by
  by_cases h : HasInnerEvenDComponent cs w <;> simp [obstruction, h]

theorem obstruction_binary (cs : CoxeterSystem M W) (w : W) :
    obstruction cs w ∈ ({0, 1} : Set ℕ) := by
  by_cases h : HasInnerEvenDComponent cs w <;> simp [obstruction, h]

theorem real_eigenvalue_eq_one_or_neg_one [Finite W] (cs : CoxeterSystem M W) (w : W)
    {t : ℝ} (ht : (rho cs w).HasEigenvalue t) : t = 1 ∨ t = -1 := by
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  have hp := F16.Glue.geometricForm_pos cs v hv.2
  have he := F16.Glue.geometricForm_geometricRepresentation cs w v v
  change F16.CoxeterMatrix.geometricForm M (rho cs w v) (rho cs w v) = _ at he
  simp only [hv.apply_eq_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at he
  have ht2 : t * t = 1 := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_assoc, he, one_mul]
  have hzero : (t - 1) * (t + 1) = 0 := by nlinarith only [ht2]
  rcases mul_eq_zero.mp hzero with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linarith only [h]

theorem finrank_eigenspace_eq_rootMultiplicity [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) (t : ℝ) :
    Module.finrank ℝ ((rho cs w).eigenspace t) = (rho cs w).charpoly.rootMultiplicity t := by
  let m := orderOf w
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (orderOf_pos w).ne'
  have hpow : (rho cs w) ^ m = 1 := by
    rw [← map_pow (F16.CoxeterSystem.geometricRepresentation cs), pow_orderOf_eq_one, map_one]
  have hsep := Polynomial.separable_X_pow_sub_C (1 : ℝ) hm one_ne_zero
  have hss : (rho cs w).IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree (by simp [hpow])
  rw [← hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace t]
  exact LinearMap.finrank_maxGenEigenspace_eq (rho cs w) t

theorem card_upper_roots_add_fixed [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) :
    2 * nonrealPairs cs w + realFixedRank cs w = Fintype.card B := by
  let P := (rho cs w).charpoly
  let Q := P.map (algebraMap ℝ ℂ)
  have hQcard : Q.roots.card = Fintype.card B := by
    rw [(IsAlgClosed.splits Q).natDegree_eq_card_roots.symm,
      show Q.natDegree = P.natDegree from P.natDegree_map_eq_of_injective Complex.ofReal_injective]
    rw [show P.natDegree = Module.finrank ℝ (V B) from LinearMap.charpoly_natDegree _]
    exact Module.finrank_finsupp_self ℝ
  have hQconj : Q.map (starRingEnd ℂ) = Q := by
    unfold Q
    rw [Polynomial.map_map]
    congr 1
    ext t
    simp
  have hconj : Q.roots.map (starRingEnd ℂ) = Q.roots := by
    rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm, hQconj]
  have hupperLower : (Q.roots.filter (fun z => z.im < 0)).card = nonrealPairs cs w := by
    have h := congrArg (fun s : Multiset ℂ => (s.filter (fun z => 0 < z.im)).card) hconj
    change _ = nonrealPairs cs w at h
    simpa [Multiset.filter_map, Function.comp_def, Complex.star_def] using h
  have hreal {z : ℂ} (hz : z ∈ Q.roots) (him : z.im = 0) : z = 1 ∨ z = -1 := by
    have hre : (algebraMap ℝ ℂ z.re) = z := by
      apply Complex.ext <;> simp [him]
    have hrQ : Q.IsRoot (algebraMap ℝ ℂ z.re) := by
      rw [hre]
      exact (Polynomial.mem_roots'.mp hz).2
    have hrP : P.IsRoot z.re := (Polynomial.isRoot_map_iff Complex.ofReal_injective).mp hrQ
    have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly (rho cs w) z.re).mpr hrP
    rcases real_eigenvalue_eq_one_or_neg_one cs w he with h | h
    · left
      rw [← hre, h, map_one]
    · right
      rw [← hre, h, map_neg, map_one]
  have hzero : Q.roots.filter (fun z => z.im = 0) =
      Q.roots.filter (fun z => z = 1) + Q.roots.filter (fun z => z = -1) := by
    apply Multiset.ext.mpr
    intro z
    by_cases hz : z ∈ Q.roots
    · by_cases him : z.im = 0
      · have hne : (1 : ℂ) ≠ -1 := by norm_num
        rcases hreal hz him with rfl | rfl <;> simp [hne, hne.symm]
      · have h₁ : z ≠ 1 := by rintro rfl; exact him (by simp)
        have h₂ : z ≠ -1 := by rintro rfl; exact him (by simp)
        simp [him, h₁, h₂]
    · have h : Q.roots.count z = 0 := Multiset.count_eq_zero_of_notMem hz
      simp [Multiset.count_filter, h]
  have hrealCard : (Q.roots.filter (fun z => z.im = 0)).card = realFixedRank cs w := by
    have hmul (t : ℝ) : Q.rootMultiplicity (algebraMap ℝ ℂ t) = P.rootMultiplicity t :=
      (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective t).symm
    have hplus : Q.rootMultiplicity 1 = P.rootMultiplicity 1 := by simpa using hmul 1
    have hminus : Q.rootMultiplicity (-1) = P.rootMultiplicity (-1) := by simpa using hmul (-1)
    have hcount (t : ℂ) : (Q.roots.filter (fun z => z = t)).card = Q.rootMultiplicity t := by
      have he : Q.roots.filter (fun z => z = t) = Q.roots.filter (fun z => t = z) :=
        Multiset.filter_congr (fun _ _ => eq_comm)
      rw [he, ← Multiset.count_eq_card_filter_eq, Polynomial.count_roots]
    simp only [hzero, Multiset.card_add, hcount, hplus, hminus, finrank_fixed_sq,
      finrank_eigenspace_eq_rootMultiplicity, P]
  have hsplit : Q.roots = Q.roots.filter (fun z => 0 < z.im) +
      Q.roots.filter (fun z => z.im < 0) + Q.roots.filter (fun z => z.im = 0) := by
    apply Multiset.ext.mpr
    intro z
    rcases lt_trichotomy z.im 0 with h | h | h
    · simp [h, not_lt_of_gt h, ne_of_lt h]
    · simp [h]
    · simp [h, not_lt_of_gt h, ne_of_gt h]
  have hcard := congrArg Multiset.card hsplit
  rw [hQcard, Multiset.card_add, Multiset.card_add, hupperLower, hrealCard] at hcard
  change Fintype.card B = nonrealPairs cs w + nonrealPairs cs w + realFixedRank cs w at hcard
  omega

theorem parabolicRank_eq_twice_nonrealPairs [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ (Submodule.span ℝ (parabolicRoots cs w)) = 2 * nonrealPairs cs w := by
  rw [parabolicRank_eq_reflectionLength]
  exact Nat.add_right_cancel ((fixed_sq_add_reflection_length cs w).trans
    (card_upper_roots_add_fixed cs w).symm)

theorem nonrealPairs_eq_zero_of_square_one [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) (hw : w ^ 2 = 1) : nonrealPairs cs w = 0 := by
  have h := card_upper_roots_add_fixed cs w
  have hr := fixed_sq_add_reflection_length cs w
  rw [hw, F48.RlApi.reflLength_one, zero_add] at hr
  omega

theorem parabolicClosure_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    parabolicClosure cs (1 : W) = ⊥ := by
  apply le_antisymm _ bot_le
  apply sInf_le
  refine ⟨Subgroup.one_mem _, 1, ∅, ?_⟩
  intro u
  simp [F16.parabolic]

theorem obstruction_eq_zero_of_square_one [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (w : W) (hw : w ^ 2 = 1) : obstruction cs w = 0 := by
  have hinner : ¬ HasInnerEvenDComponent cs w := by
    rintro ⟨x, I, C, k, hpres, hcomp, hk, htype, -⟩
    obtain ⟨_, e, _⟩ := htype
    let i := e.symm ⟨0, by omega⟩
    have hi : cs.simple i.val ∈ F16.parabolic cs I :=
      Subgroup.subset_closure ⟨i.val, hcomp.1 i.property, rfl⟩
    rw [hw, parabolicClosure_one] at hpres
    have hcancel : x⁻¹ * (x * cs.simple i.val * x⁻¹) * x = cs.simple i.val := by group
    have hu := (hpres (x * cs.simple i.val * x⁻¹)).mpr (by rwa [hcancel])
    have he : x * cs.simple i.val * x⁻¹ = 1 := by simpa using hu
    have he' : cs.simple i.val = 1 := by rw [← hcancel, he]; simp
    have hlength := cs.length_simple i.val
    rw [he', cs.length_one] at hlength
    exact Nat.zero_ne_one hlength
  simp [obstruction, hinner]

theorem parabolicRank_eq_card_presentation [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    {P : Subgroup W} {x : W} {I : Set B} (hP : ParabolicPresentation cs P x I) :
    Module.finrank ℝ (Submodule.span ℝ (F73.rootsIn cs P)) = Nat.card I := by
  have hconj : P = (F16.parabolic cs I).map (MulAut.conj x).toMonoidHom := by
    ext u
    rw [hP u, F73.RootApi.mem_map_conj]
  have hset : F73.rootsIn cs P = rho cs x '' F73.rootsIn cs (F16.parabolic cs I) := by
    ext a
    rw [hconj, F73.RootApi.mem_rootsIn_map_conj]
    constructor
    · intro ha
      exact ⟨rho cs x⁻¹ a, ha, F16.Glue.geometricRepresentation_apply_inv_apply cs x a⟩
    · rintro ⟨b, hb, rfl⟩
      simpa only [rho, F16.Glue.geometricRepresentation_inv_apply_apply] using hb
  have hspan : Submodule.span ℝ (F73.rootsIn cs (F16.parabolic cs I)) =
      Submodule.span ℝ (F16.simpleRoot '' I) := by
    apply le_antisymm <;> rw [Submodule.span_le]
    · intro a ha
      exact (F73.RootApi.mem_span_simpleRoot_iff I a).mpr
        ((F73.root_support_iff cs I a ha.1).mpr ha)
    · rintro _ ⟨i, hi, rfl⟩
      apply Submodule.subset_span
      refine ⟨⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _⟩, ?_⟩
      rw [F73.RootApi.rootRefl_simpleRoot]
      exact Subgroup.subset_closure ⟨i, hi, rfl⟩
  have hlin : LinearIndependent ℝ (fun i : I => F16.simpleRoot i.val) :=
    (Finsupp.linearIndependent_single_one ℝ B).comp Subtype.val Subtype.val_injective
  have hI : F16.simpleRoot '' I = Set.range (fun i : I => F16.simpleRoot i.val) := by
    ext a
    simp [Set.mem_image, Set.mem_range]
  let e := LinearEquiv.ofBijective (rho cs x)
    ⟨F16.Glue.geometricRepresentation_apply_injective cs x,
      fun v => ⟨rho cs x⁻¹ v, F16.Glue.geometricRepresentation_apply_inv_apply cs x v⟩⟩
  let _ := Fintype.ofFinite I
  rw [hset, ← Submodule.map_span, hspan, hI]
  change Module.finrank ℝ ((Submodule.span ℝ _).map e.toLinearMap) = Nat.card I
  rw [LinearEquiv.finrank_map_eq, finrank_span_eq_card hlin, Nat.card_eq_fintype_card]

theorem nonrealPairs_eq_of_sameClosureType [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    {u v : W} (h : SameClosureType cs u v) : nonrealPairs cs u = nonrealPairs cs v := by
  obtain ⟨x, y, I, J, e, hu, hv, -⟩ := h
  have hru := parabolicRank_eq_card_presentation cs hu
  have hrv := parabolicRank_eq_card_presentation cs hv
  change Module.finrank ℝ (Submodule.span ℝ (parabolicRoots cs u)) = Nat.card I at hru
  change Module.finrank ℝ (Submodule.span ℝ (parabolicRoots cs v)) = Nat.card J at hrv
  rw [parabolicRank_eq_twice_nonrealPairs] at hru hrv
  have hcard := Nat.card_congr e
  omega

theorem coxeterGraph_adj_of_label_three {i j : B} (h : M i j = 3) : (F16.coxeterGraph M).Adj i j := by
  have hne : i ≠ j := by rintro rfl; simp at h
  rw [F16.coxeterGraph, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl (by simp [h])⟩

theorem typeD_has_branch {I : Set B} {r : ℕ} (h : IsTypeDOn M I r) : ∃ i, IsBranchNode M i := by
  obtain ⟨hr, e, hlabel⟩ := h
  let i : Fin r := ⟨r - 3, by omega⟩
  let a : Fin r := ⟨r - 4, by omega⟩
  let b : Fin r := ⟨r - 2, by omega⟩
  let c : Fin r := ⟨r - 1, by omega⟩
  have hlt₁ : a < i := by change r - 4 < r - 3; omega
  have hlt₂ : i < b := by change r - 3 < r - 2; omega
  have hlt₃ : b < c := by change r - 2 < r - 1; omega
  have label₁ : dLabel i a = 3 := by
    have hle : a.val ≤ i.val := hlt₁.le
    simp only [dLabel, ite_eq_right hlt₁.ne', min_eq_right hle, max_eq_left hle,
      show a.val + 1 = i.val by dsimp [a, i]; omega,
      show i.val + 1 < r by dsimp [i]; omega, true_and, true_or, ite_true]
  have label₂ : dLabel i b = 3 := by
    have hle : i.val ≤ b.val := hlt₂.le
    simp only [dLabel, ite_eq_right hlt₂.ne, min_eq_left hle, max_eq_right hle,
      show i.val + 1 = b.val by dsimp [i, b]; omega,
      show b.val + 1 < r by dsimp [b]; omega, true_and, true_or, ite_true]
  have label₃ : dLabel i c = 3 := by
    have hlt := hlt₂.trans hlt₃
    have hle : i.val ≤ c.val := hlt.le
    simp only [dLabel, ite_eq_right hlt.ne, min_eq_left hle, max_eq_right hle,
      show i.val + 3 = r by dsimp [i]; omega,
      show c.val + 1 = r by dsimp [c]; omega, and_true, or_true, ite_true]
  have hj : Function.Injective (fun j : Fin r => (e.symm j).val) :=
    Subtype.val_injective.comp e.symm.injective
  refine ⟨(e.symm i).val, (e.symm a).val, (e.symm b).val, (e.symm c).val,
    hj.ne (hlt₁.trans hlt₂).ne, hj.ne (hlt₁.trans (hlt₂.trans hlt₃)).ne, hj.ne hlt₃.ne, ?_, ?_, ?_⟩
  · apply coxeterGraph_adj_of_label_three
    simpa only [hlabel, Equiv.apply_symm_apply] using label₁
  · apply coxeterGraph_adj_of_label_three
    simpa only [hlabel, Equiv.apply_symm_apply] using label₂
  · apply coxeterGraph_adj_of_label_three
    simpa only [hlabel, Equiv.apply_symm_apply] using label₃

theorem ambient_branch_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : F16.IsIrreducible M) {i j : B} (hi : IsBranchNode M i) (hj : IsBranchNode M j) : i = j := by
  have hinj : Function.Injective (F16.simpleRoot : B → V B) := Finsupp.single_left_injective one_ne_zero
  have htop : F73.fixer cs ⊥ = ⊤ := by
    ext u
    simp [F73.RootApi.mem_fixer_iff]
  have hcanon : F73.canonSimple cs (F73.fixer cs ⊥) = Set.range (F16.simpleRoot : B → V B) := by
    rw [htop, F73.canonSimple_top]
  have hc (i : B) : F16.simpleRoot i ∈ F73.canonSimple cs (F73.fixer cs ⊥) := by
    rw [hcanon]
    exact ⟨i, rfl⟩
  have key (k : B) (h : IsBranchNode M k) :
      3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs ⊥) ∧ c ≠ F16.simpleRoot k ∧
        F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) c ≠ 0}.ncard := by
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hcc⟩ := h
    let S : Finset (V B) := {F16.simpleRoot a, F16.simpleRoot b, F16.simpleRoot c}
    have adjacent (t : B) (ht : (F16.coxeterGraph M).Adj k t) :
        F16.simpleRoot t ∈ {c | c ∈ F73.canonSimple cs (F73.fixer cs ⊥) ∧
          c ≠ F16.simpleRoot k ∧ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) c ≠ 0} := by
      have hne := ht.ne
      have hl : M k t ≠ 2 := by
        rw [F16.coxeterGraph, SimpleGraph.fromRel_adj] at ht
        rcases ht.2 with h | h
        · exact h
        · simpa only [M.symmetric t k] using h
      exact ⟨hc t, hinj.ne hne.symm, (F73.RootApi.form_simpleRoot_eq_zero_iff k t hne).not.mpr hl⟩
    have hsub : (S : Set (V B)) ⊆ {v | v ∈ F73.canonSimple cs (F73.fixer cs ⊥) ∧
        v ≠ F16.simpleRoot k ∧ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v ≠ 0} := by
      intro z hz
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact adjacent a ha
      · exact adjacent b hb
      · exact adjacent c hcc
    have hf : (F73.canonSimple cs (F73.fixer cs ⊥)).Finite := hcanon.symm ▸ Set.finite_range _
    have hcard := Set.ncard_le_ncard hsub (hf.subset (fun _ h => h.1))
    simpa [S, hinj.ne hab, hinj.ne hac, hinj.ne hbc] using hcard
  exact hinj (F73.Tripod.para_one_branch cs hirr ⊥ _ _ (hc i) (hc j) (key i hi) (key j hj))

theorem obstruction_eq_zero_of_no_branch (cs : CoxeterSystem M W) (w : W)
    (h : ∀ i, ¬ IsBranchNode M i) : obstruction cs w = 0 := by
  have hinner : ¬ HasInnerEvenDComponent cs w := by
    rintro ⟨x, I, C, k, _, _, _, ht, _⟩
    obtain ⟨i, hi⟩ := typeD_has_branch ht
    exact h i hi
  simp [obstruction, hinner]

theorem branch_corrections_cancel [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) (w : W) :
    branchSign χ .S * obstruction cs w + branchSign χ .SR * obstruction cs w = 0 := by
  by_cases h : HasInnerEvenDComponent cs w
  · have hb := (obstruction_eq_one_iff cs w).mpr h
    obtain ⟨x, I, C, k, _, _, _, ht, _⟩ := h
    obtain ⟨i, hi⟩ := typeD_has_branch ht
    have hcol (F : Refl) : (∃ j ∈ colourClass χ F, IsBranchNode M j) ↔ i ∈ colourClass χ F := by
      constructor
      · rintro ⟨j, hj, hb⟩
        rwa [ambient_branch_unique cs hirr hb hi] at hj
      · exact fun hmem => ⟨i, hmem, hi⟩
    simp only [hb, Nat.cast_one, mul_one, branchSign, hcol]
    cases hc : χ.colour i <;> norm_num [colourClass, hc]
  · simp [obstruction, h]

theorem colour_card_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    (colourClass χ .S).card + (colourClass χ .SR).card = Fintype.card B := by
  have hc : colourClass χ .S = (colourClass χ .SR)ᶜ := by
    ext i
    cases h : χ.colour i <;> simp [colourClass, h]
  rw [hc, Finset.card_compl]
  have h := Finset.card_le_univ (colourClass χ .SR)
  omega

theorem dimension_sum_from_individual [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) (w : W)
    (hd : ∀ F : Refl, F1.dim (Kfw cs χ F w) =
      ((colourClass χ F).card : ℤ) - 1 - nonrealPairs cs w + branchSign χ F * obstruction cs w) :
    F1.dim (Kfw cs χ .S w) + F1.dim (Kfw cs χ .SR w) = (realFixedRank cs w : ℤ) - 2 ∧
      (realFixedRank cs w : ℤ) - 2 = (Fintype.card B : ℤ) - 2 - F48.reflLength cs (w ^ 2) := by
  have hcolors : ((colourClass χ .S).card : ℤ) + (colourClass χ .SR).card = Fintype.card B := by
    exact_mod_cast colour_card_add χ
  have heig : 2 * (nonrealPairs cs w : ℤ) + realFixedRank cs w = Fintype.card B := by
    exact_mod_cast card_upper_roots_add_fixed cs w
  have hr : (F48.reflLength cs (w ^ 2) : ℤ) + realFixedRank cs w = Fintype.card B := by
    exact_mod_cast fixed_sq_add_reflection_length cs w
  constructor
  · rw [hd .S, hd .SR]
    linarith only [hcolors, heig, branch_corrections_cancel cs hirr χ w]
  · linarith only [hr]

theorem involution_dim_from_individual [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (w : W) (hw : w ^ 2 = 1) (F : Refl)
    (hd : F1.dim (Kfw cs χ F w) =
      ((colourClass χ F).card : ℤ) - 1 - nonrealPairs cs w + branchSign χ F * obstruction cs w) :
    F1.dim (Kfw cs χ F w) + 1 = (colourClass χ F).card := by
  rw [hd, nonrealPairs_eq_zero_of_square_one cs w hw, obstruction_eq_zero_of_square_one cs w hw]
  simp

theorem dimension_from_face_bounds {α : Type*} [LinearOrder α] (X : Finset (Finset α))
    (r : ℤ) (hupper : ∀ f ∈ X, (f.card : ℤ) ≤ r)
    (hattains : ∃ f ∈ X, (f.card : ℤ) = r) : F1.dim X = r - 1 := by
  obtain ⟨f, hf, rfl⟩ := hattains
  have hle : X.sup Finset.card ≤ f.card := Finset.sup_le (fun g hg => by exact_mod_cast hupper g hg)
  have hge : f.card ≤ X.sup Finset.card := Finset.le_sup (f := Finset.card) hf
  rw [F1.dim, le_antisymm hle hge]

theorem empty_face_only_of_dim_neg_one {α : Type*} [LinearOrder α] (X : Finset (Finset α))
    (hX : F1.IsComplex X) (hd : F1.dim X = -1) : X = {∅} := by
  have hsup : X.sup Finset.card = 0 := by
    unfold F1.dim at hd
    omega
  ext f
  constructor
  · intro hf
    have hle : f.card ≤ X.sup Finset.card := Finset.le_sup (f := Finset.card) hf
    rw [hsup] at hle
    simpa only [Finset.mem_singleton] using Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  · intro hf
    rw [Finset.mem_singleton] at hf
    exact hf.symm ▸ hX.1

theorem no_real_eigenvalue_consequences_from_sum [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (w : W) (h : NoRealEigenvalue cs w)
    (hsum : F1.dim (Kfw cs χ .S w) + F1.dim (Kfw cs χ .SR w) = (realFixedRank cs w : ℤ) - 2) :
    ∀ F : Refl, Kfw cs χ F w = {∅} ∧ sphereCount cs χ F w = 1 := by
  have hz : realFixedRank cs w = 0 := by rw [finrank_fixed_sq, h 1, h (-1)]; simp
  have hl (F : Refl) : -1 ≤ F1.dim (Kfw cs χ F w) := by unfold F1.dim; omega
  have hS := hl .S
  have hSR := hl .SR
  intro F
  have hd : F1.dim (Kfw cs χ F w) = -1 := by cases F <;> rw [hz] at hsum <;> omega
  have he := empty_face_only_of_dim_neg_one _ (F16.Kfw_isComplex cs χ F w) hd
  refine ⟨he, ?_⟩
  rw [sphereCount, he]
  norm_num [F1.dim, reducedEuler, paritySign]

theorem orbit_faces_are_fixed_faces [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (F : Refl) (w : W) :
    (Kfw cs χ F w).image (fun A => A.biUnion AtomOf.val) =
      (cpf cs χ).filter (fun face => face.image (Tmap χ F w) = face) ∧
    Set.InjOn (fun A : Finset (AtomOf (CPFVtx B)) => A.biUnion AtomOf.val)
      ↑(Kfw cs χ F w) := by
  classical
  exact F16.orbitC_faces _ _ (F16.cpf_isComplex cs χ)

theorem trace_sq_mod_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) : (A ^ 2).trace ≡ A.trace [ZMOD 2] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  let reduction : ℤ →+* ZMod 2 := Int.castRingHom _
  change reduction (Matrix.trace (A ^ 2)) = reduction (Matrix.trace A)
  rw [AddMonoidHom.map_trace reduction, AddMonoidHom.map_trace reduction]
  change Matrix.trace (reduction.mapMatrix (A ^ 2)) = Matrix.trace (reduction.mapMatrix A)
  rw [map_pow, ZMod.trace_pow_card, ZMod.pow_card]

theorem linear_trace_sq_mod_two {H : Type*} [AddCommGroup H] (T : Module.End ℤ H) :
    LinearMap.trace ℤ H (T ^ 2) ≡ LinearMap.trace ℤ H T [ZMOD 2] := by
  by_cases hb : ∃ s : Finset H, Nonempty (Module.Basis s ℤ H)
  · obtain ⟨s, ⟨b⟩⟩ := hb
    rw [LinearMap.trace_eq_matrix_trace ℤ b, LinearMap.trace_eq_matrix_trace ℤ b,
      pow_two, LinearMap.toMatrix_mul, ← pow_two]
    exact trace_sq_mod_two _
  · simp [LinearMap.trace, hb]

theorem parity_from_trace {H : Type*} [AddCommGroup H] (T : Module.End ℤ H)
    {s N t : ℤ} (hs : s = 1 ∨ s = -1) (hTrace : LinearMap.trace ℤ H T = s * N)
    (hSquare : LinearMap.trace ℤ H (T ^ 2) = t) : N ≡ t [ZMOD 2] := by
  have hs' : (s : ZMod 2) = 1 := by
    rcases hs with h | h <;> rw [h]
    · exact Int.cast_one
    · exact (ZMod.intCast_eq_intCast_iff (-1) 1 2).mpr (by decide)
  have h := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (linear_trace_sq_mod_two T)
  rw [hTrace, hSquare, Int.cast_mul, hs', one_mul] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).mp h.symm

theorem paritySign_add (a b : ℤ) : paritySign (a + b) = paritySign a * paritySign b := by
  unfold paritySign
  split_ifs <;> omega

theorem paritySign_nat (a : ℕ) : paritySign (a : ℤ) = (-1 : ℤ) ^ a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.cast_succ, paritySign_add, ih, pow_succ]; rfl

theorem paritySign_sq (a : ℤ) : paritySign a * paritySign a = 1 := by
  unfold paritySign
  split <;> norm_num

theorem trace_sign_arithmetic {n j j' d s t E : ℤ} {p b : ℕ}
    (hsize : j + j' = n) (hs : s = 1 ∨ s = -1)
    (hd : d = j - 1 - p + s * b) (hEuler : paritySign (n - 1) * t = E) :
    t * paritySign j' = (-1 : ℤ) ^ (p + b) * (paritySign d * E) := by
  have hmod : (n - 1 + j') % 2 = (d + ((p + b : ℕ) : ℤ)) % 2 := by
    rcases hs with h | h <;> rw [h] at hd <;> simp only [one_mul, neg_one_mul] at hd <;> omega
  have hsign : paritySign (n - 1 + j') = paritySign (d + ((p + b : ℕ) : ℤ)) := by
    unfold paritySign
    rw [hmod]
  have ht : t = paritySign (n - 1) * E := by
    rw [← hEuler, ← mul_assoc, paritySign_sq, one_mul]
  calc
    t * paritySign j' = paritySign (n - 1 + j') * E := by rw [ht, paritySign_add]; ring
    _ = (-1 : ℤ) ^ (p + b) * (paritySign d * E) := by
      rw [hsign, paritySign_add, paritySign_nat]
      ring

def otherSide : Refl → Refl
  | .S => .SR
  | .SR => .S

theorem colour_cards_opposite [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) :
    ((colourClass χ F).card : ℤ) + (colourClass χ (otherSide F)).card = Fintype.card B := by
  cases F
  · exact_mod_cast colour_card_add χ
  · rw [add_comm]
    exact_mod_cast colour_card_add χ

theorem twist_sign_from_euler [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (F : Refl) (w : W) (T : Module.End ℤ (topHomology cs χ))
    (hEuler : paritySign (topDegree B) * LinearMap.trace ℤ (topHomology cs χ) T =
      reducedEuler (Kfw cs χ F w))
    (hd : F1.dim (Kfw cs χ F w) = ((colourClass χ F).card : ℤ) - 1 - nonrealPairs cs w +
      branchSign χ F * obstruction cs w) :
    twistedTrace (cs := cs) χ F T =
      (-1 : ℤ) ^ (nonrealPairs cs w + obstruction cs w) * sphereCount cs χ F w := by
  have hsign : branchSign χ F = 1 ∨ branchSign χ F = -1 := by
    unfold branchSign
    split <;> simp
  have hχ : signCharacter χ F = paritySign (colourClass χ (otherSide F)).card :=
    (paritySign_nat _).symm
  unfold twistedTrace sphereCount
  rw [hχ]
  exact trace_sign_arithmetic (colour_cards_opposite χ F) hsign hd hEuler

theorem modTwo_swap_rank (N c : ℕ) :
    let G : Module.End (ZMod 2) (Sum (Fin N) (Fin c × Bool) → ZMod 2) :=
      LinearMap.pi (fun
        | .inl i => LinearMap.proj (.inl i)
        | .inr (i, b) => LinearMap.proj (.inr (i, !b)))
    Module.finrank (ZMod 2) (LinearMap.range (G - 1)) = c := by
  intro G
  let E : (Fin c → ZMod 2) →ₗ[ZMod 2] (Sum (Fin N) (Fin c × Bool) → ZMod 2) :=
    LinearMap.pi (fun | .inl _ => 0 | .inr (i, _) => LinearMap.proj i)
  have hE : Function.Injective E := by
    intro f g h
    funext i
    exact congrFun h (.inr (i, false))
  have hneg (x : ZMod 2) : -x = x := by
    have hx : x + x = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    calc
      -x = -x + (x + x) := by rw [hx, add_zero]
      _ = x := by abel
  have he : LinearMap.range (G - 1) = LinearMap.range E := by
    ext v
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨fun i => f (.inr (i, true)) + f (.inr (i, false)), ?_⟩
      funext j
      rcases j with i | ⟨i, b⟩
      · simp [E, G, LinearMap.sub_apply]
      · cases b <;> simp [E, G, sub_eq_add_neg, hneg, add_comm]
    · rintro ⟨f, rfl⟩
      refine ⟨fun | .inl _ => 0 | .inr (i, b) => if b then f i else 0, ?_⟩
      funext j
      rcases j with i | ⟨i, b⟩
      · simp [G, E, LinearMap.sub_apply]
      · cases b <;> simp [G, E, LinearMap.sub_apply, hneg]
  rw [he, LinearMap.finrank_range_of_inj hE, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem fixes_faces_of_fixed_chain {α : Type*} [DecidableEq α]
    (X : Finset (Finset α)) (g : Equiv.Perm α) (c : Finset (Finset α))
    (hc : c ∈ subdivision X) (hg : c.image (fun s => s.image g) = c) :
    ∀ s ∈ c, s.image g = s := by
  intro s hs
  have hgs : s.image g ∈ c := hg ▸ Finset.mem_image_of_mem _ hs
  have hcmp := (Finset.mem_filter.mp hc).2 s hs (s.image g) hgs
  have hcard := Finset.card_image_of_injective s g.injective
  rcases hcmp with h | h
  · exact (Finset.eq_of_subset_of_card_le h hcard.le).symm
  · exact Finset.eq_of_subset_of_card_le h hcard.ge

open scoped Polynomial
open private HXP4DMEXAux.extendGram HXP4DMEXAux.transportedSimple HXP4DMEXAux.dRoot_dot
  HXP4DMEXAux.surjectiveFromForkRoots HXP4DMEXAux.signedOn HXP4DMEXAux.signedOn_even
  HXP4DMEXAux.signedOn_empty HXP4DMEXAux.signedCompose HXP4DMEXAux.signedCompose_even
  HXP4DMEXAux.signedCompose_act HXP4DMEXAux.reflectDifference HXP4DMEXAux.reflectSum
  HXP4DMEXAux.existsDMatrix HXP4DMEXAux.signedPermutationFinite HXP4DMEXAux.colourFromMatrix
  HXP4DMEXAux.pathMap HXP4DMEXAux.pathMap_simple HXP4DMEXAux.pathRoot HXP4DMEXAux.pathGram
  HXP4DMEXAux.permute HXP4DMEXAux.permute_mul HXP4DMEXAux.permute_path_faithful
  HXP4DMEXAux.castSucc_ne_succ HXP4DMEXAux.pathMap_injective
  from Library.Steps.P4dmex
open private realizes_signed from Library.Steps.Sg5br
open private HXP4L31WAux.chamber_lift from Library.Steps.P4l31w
open private HXP4THIVAux.cycle_trace from Library.Steps.P4thiv
open private HXP4DKDAux.geom_charpoly from Library.Steps.P4dkd
open private model_form roots_forward signed_positive_or_negative positive_iff from Library.Steps.Sg5br
open HXP4DMEXAux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instGroup F18.CoxFactor.instFinite

set_option maxHeartbeats 4000000 in
theorem main : MainStatement := by
  have hEven (k : ℤ) : Even k ↔ k % 2 = 0 := by
    constructor
    · rintro ⟨a, ha⟩
      omega
    · intro h
      exact ⟨k / 2, by omega⟩
  have hsg (k : ℤ) : LTJ.sg k = (paritySign k : ℚ) := by
    change (((k.negOnePow : ℤ) : ℚ)) = _
    by_cases h : Even k
    · rw [Int.negOnePow_even _ h]
      simp [paritySign, (hEven k).mp h]
    · rw [Int.negOnePow_odd _ (by
        have hh : k % 2 ≠ 0 := fun e => h ((hEven k).mpr e)
        exact ⟨k / 2, by omega⟩)]
      simp [paritySign, show k % 2 ≠ 0 from fun e => h ((hEven k).mpr e)]
  have hLabel {n : ℕ} (i j : Fin n) : dLabel i j =
      if i = j then 1 else if P4L31E.DAdj n i j then 3 else 2 := by
    have he : ((min i.val j.val + 1 = max i.val j.val ∧ max i.val j.val + 1 < n) ∨
        (min i.val j.val + 3 = n ∧ max i.val j.val + 1 = n)) ↔ P4L31E.DAdj n i j := by
      unfold P4L31E.DAdj
      rcases le_total i.val j.val with h | h <;>
        simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, h] <;> omega
    simp only [dLabel, he]
  have hGramD {B' : Type} (M' : CoxeterMatrix B') {n : ℕ} (labels : B' ≃ Fin n)
      (h : ∀ i j, M' i j = dLabel (labels i) (labels j)) (i j : B') :
      CoxeterMatrix.geometricForm M' (simpleRoot i) (simpleRoot j) =
        P4L31E.DGram n (labels i) (labels j) := by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h, hLabel]
    unfold P4L31E.DGram
    split_ifs <;> norm_num [Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three]
  have hGramInj {m n : ℕ} (h : Real.cos (Real.pi / m) = Real.cos (Real.pi / n)) : m = n := by
    have hm (k : ℕ) : Real.pi / (k : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using Real.pi_pos.le
      · exact div_le_self Real.pi_pos.le (by exact_mod_cast hk)
    have he := Real.injOn_cos (hm m) (hm n) h
    by_cases hm0 : m = 0
    · subst m
      by_contra hn0
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Ne.symm hn0)
      have hh : Real.pi / (n : ℝ) ≠ 0 := div_ne_zero Real.pi_ne_zero hnR
      exact hh (by simpa using he.symm)
    · by_cases hn0 : n = 0
      · subst n
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
        exact (div_ne_zero Real.pi_ne_zero hmR (by simpa using he)).elim
      · have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
        have hv := (div_eq_div_iff hmR hnR).mp he
        exact_mod_cast ((mul_left_cancel₀ Real.pi_ne_zero hv).symm)
  have hRP (Q : F18.CoxFactor) (w : Q.G) :
      DIMC.RP Q {x | HXRF.grp Q w x = x ∨ HXRF.grp Q w x = -x} =
        F73.rootsIn Q.cs (parabolicClosure Q.cs (w ^ 2)) := by
    rw [P4L31D.unitProof_P4L31D, parabolicClosure_eq_fixer]
    ext r
    change (r ∈ roots Q.cs ∧ (∀ x, HXRF.grp Q (w * w) x = x → HXRF.bf Q r x = 0)) ↔
      r ∈ roots Q.cs ∧ rootRefl Q.cs r ∈ F73.fixer Q.cs (fixed Q.cs (w ^ 2))
    refine and_congr_right fun hr => ?_
    rw [F73.RootApi.rootRefl_mem_fixer_iff Q.cs hr]
    exact ⟨fun h v hv => h v (by simpa only [pow_two, HXRF.grp] using (mem_fixed_iff Q.cs _ v).mp hv),
      fun h v hv => h v ((mem_fixed_iff Q.cs _ v).mpr (by simpa only [pow_two, HXRF.grp] using hv))⟩
  have hLocal (Q : F18.CoxFactor) (x : Q.G) (I : Set Q.B) (u : Q.G) :
      x⁻¹ * u * x ∈ parabolic Q.cs I ↔
        ∀ v, (∀ c ∈ rho Q.cs x '' (simpleRoot '' I), HXRF.bf Q c v = 0) → rho Q.cs u v = v := by
    let P := (parabolic Q.cs I).map (MulAut.conj x).toMonoidHom
    have hp : ParabolicPresentation Q.cs P x I := F73.RootApi.mem_map_conj _ _
    rw [← hp u, parabolic_is_fixer Q.cs hp, F73.RootApi.mem_fixer_iff]
    have hmem (v : V Q.B) : v ∈ (wallSpace Q.M I).map (rho Q.cs x) ↔
        ∀ c ∈ rho Q.cs x '' (simpleRoot '' I), HXRF.bf Q c v = 0 := by
      constructor
      · rintro ⟨y, hy, rfl⟩ _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        rw [show HXRF.bf Q (rho Q.cs x (simpleRoot i)) (rho Q.cs x y) =
          HXRF.bf Q (simpleRoot i) y from F16.Glue.geometricForm_geometricRepresentation Q.cs x _ _]
        exact (mem_wallSpace_iff I y).mp hy i hi
      · intro h
        refine ⟨rho Q.cs x⁻¹ v, (mem_wallSpace_iff I _).mpr (fun i hi => ?_),
          F16.Glue.geometricRepresentation_apply_inv_apply Q.cs x v⟩
        have h' := h _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        rw [← F16.Glue.geometricRepresentation_apply_inv_apply Q.cs x v] at h'
        simpa only [HXRF.bf, F16.Glue.geometricForm_geometricRepresentation] using h'
    simp only [hmem]
  have hChart (Q : F18.CoxFactor) (w x : Q.G) (I : Set Q.B)
      (hp : ParabolicPresentation Q.cs (parabolicClosure Q.cs (w ^ 2)) x I) :
      ∃ t : Q.G, t ∈ parabolicClosure Q.cs (w ^ 2) ∧
        ParabolicPresentation Q.cs (parabolicClosure Q.cs (w ^ 2)) (t⁻¹ * x) I ∧
        RHOP.Zs Q w = (fun i => rho Q.cs (t⁻¹ * x) (simpleRoot i)) '' I := by
    let X : Set (V Q.B) := {v | HXRF.grp Q w v = v ∨ HXRF.grp Q w v = -v}
    let P := DIMC.PS Q x (DIMC.RP Q X)
    let f (i : Q.B) := rho Q.cs x (simpleRoot i)
    have hconj : parabolicClosure Q.cs (w ^ 2) =
        (parabolic Q.cs I).map (MulAut.conj x).toMonoidHom := by
      ext u
      rw [hp u, F73.RootApi.mem_map_conj]
    have hP (r : V Q.B) : r ∈ P ↔
        rho Q.cs x⁻¹ r ∈ F73.rootsIn Q.cs (parabolic Q.cs I) ∧ ∀ i, 0 ≤ rho Q.cs x⁻¹ r i := by
      change (r ∈ DIMC.RP Q X ∧ (_ ∧ _)) ↔ _
      rw [show DIMC.RP Q X = F73.rootsIn Q.cs (parabolicClosure Q.cs (w ^ 2)) from hRP Q w,
        hconj, F73.RootApi.mem_rootsIn_map_conj]
      refine ⟨fun ⟨h, _, hh⟩ => ⟨h, hh⟩, fun ⟨h, hh⟩ => ⟨h, h.1, hh⟩⟩
    have hsimple : f '' I ⊆ P := by
      rintro _ ⟨i, hi, rfl⟩
      rw [hP, show rho Q.cs x⁻¹ (f i) = simpleRoot i from
          F16.Glue.geometricRepresentation_inv_apply_apply Q.cs x _]
      refine ⟨⟨⟨1, i, F16.Glue.geometricRepresentation_one_apply Q.cs _⟩, ?_⟩, fun j => ?_⟩
      · rw [F73.RootApi.rootRefl_simpleRoot]
        exact Subgroup.subset_closure ⟨i, hi, rfl⟩
      · by_cases h : j = i <;> simp [simpleRoot, h, eq_comm]
    have hsub : DIMC.Smp Q P ⊆ f '' I := by
      rintro r ⟨hr, hn⟩
      by_contra h
      let y := rho Q.cs x⁻¹ r
      have hy := (hP r).mp hr
      have hys := (F73.root_support_iff Q.cs I y hy.1.1).mpr hy.1
      have hySum : r = ∑ i ∈ y.support, y i • f i := by
        have hy' : y = ∑ i ∈ y.support, y i • simpleRoot i := by
          conv_lhs => rw [← Finsupp.sum_single y]
          unfold Finsupp.sum
          congr 1
          funext i
          simp [simpleRoot, Finsupp.smul_single]
        have hh := congrArg (rho Q.cs x) hy'
        rw [F16.Glue.geometricRepresentation_apply_inv_apply] at hh
        simpa only [map_sum, map_smul, f] using hh
      apply hn
      have hsum : (∑ i ∈ y.support, y i • f i) ∈ Submodule.span NNReal (P \ {r}) := by
        apply Submodule.sum_mem
        intro i hi
        have hI : i ∈ I := by
          by_contra hi'
          exact (Finsupp.mem_support_iff.mp hi) (hys i hi')
        have hm : f i ∈ f '' I := ⟨i, hI, rfl⟩
        have hii := (Submodule.span NNReal (P \ {r})).smul_mem (⟨y i, hy.2 i⟩ : NNReal)
          (Submodule.subset_span (show f i ∈ P \ {r} from
            ⟨hsimple hm, fun he => h ((Set.mem_singleton_iff.mp he) ▸ hm)⟩))
        exact hii
      exact hySum.symm ▸ hsum
    have hExt : DIMC.Smp Q P = f '' I := by
      refine Set.Subset.antisymm hsub ?_
      obtain ⟨g, J, hS, hexp⟩ := HXDSYSAux.simple_system Q X x
      rintro _ ⟨i, hi, rfl⟩
      by_contra hn
      obtain ⟨c, _, hc⟩ := hexp (f i) (hsimple ⟨i, hi, rfl⟩)
      have hz (j : Q.B) (hj : j ∈ J) : rho Q.cs x⁻¹ (rho Q.cs g (simpleRoot j)) i = 0 := by
        have hj' : rho Q.cs g (simpleRoot j) ∈ DIMC.Smp Q P := by
          change _ ∈ DIMC.Smp Q (DIMC.PS Q x (DIMC.RP Q X))
          rw [hS]
          exact ⟨j, hj, rfl⟩
        obtain ⟨k, hk, he⟩ := hsub hj'
        have hki : k ≠ i := fun h => by subst k; exact hn (he.symm ▸ hj')
        rw [← he, show rho Q.cs x⁻¹ (f k) = simpleRoot k from
          F16.Glue.geometricRepresentation_inv_apply_apply Q.cs x _]
        simp [simpleRoot, hki]
      let eval : V Q.B →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp (rho Q.cs x⁻¹)
      have hh : eval (f i) = ∑ j ∈ J, c j • eval (rho Q.cs g (simpleRoot j)) := by
        conv_lhs => rw [hc]
        simp only [HXRF.grp, map_sum, map_smul]
      have hzero : (∑ j ∈ J, c j • eval (rho Q.cs g (simpleRoot j))) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          change c j * rho Q.cs x⁻¹ (rho Q.cs g (simpleRoot j)) i = 0
          rw [hz j hj, mul_zero]
      rw [hzero] at hh
      change rho Q.cs x⁻¹ (f i) i = 0 at hh
      rw [show rho Q.cs x⁻¹ (f i) = simpleRoot i from
        F16.Glue.geometricRepresentation_inv_apply_apply Q.cs x _] at hh
      simpa [simpleRoot] using hh
    obtain ⟨t, ht, he⟩ := HXP4L31WAux.chamber_lift Q X x
    have htP : t ∈ parabolicClosure Q.cs (w ^ 2) := by
      rw [parabolicClosure_eq_fixer, F73.RootApi.mem_fixer_iff]
      intro v hv
      change v ∈ LinearMap.ker (rho Q.cs (w ^ 2) - 1) at hv
      rw [show rho Q.cs (w ^ 2) = (rho Q.cs w) ^ 2 from map_pow
        (F16.CoxeterSystem.geometricRepresentation Q.cs) w 2, ker_sq_sub_one] at hv
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
      have hy' : y ∈ X := Or.inl (by simpa [X, HXRF.grp, Module.End.mem_eigenspace_iff] using hy)
      have hz' : z ∈ X := Or.inr (by simpa [X, HXRF.grp, Module.End.mem_eigenspace_iff] using hz)
      change HXRF.grp Q t (y + z) = y + z
      rw [map_add, ht y hy', ht z hz']
    refine ⟨t, htP, ?_, ?_⟩
    · intro u
      rw [show (t⁻¹ * x)⁻¹ * u * (t⁻¹ * x) = x⁻¹ * (t * u * t⁻¹) * x by group, ← hp]
      let P₀ := parabolicClosure Q.cs (w ^ 2)
      exact ⟨fun hu => P₀.mul_mem (P₀.mul_mem htP hu) (P₀.inv_mem htP), fun hu => by
        have h := P₀.mul_mem (P₀.mul_mem (P₀.inv_mem htP) hu) htP
        rwa [show t⁻¹ * (t * u * t⁻¹) * t = u by group] at h⟩
    · change _ = (fun i => rho Q.cs (t⁻¹ * x) (simpleRoot i)) '' I
      change DIMC.Smp Q P = rho Q.cs t '' RHOP.Zs Q w at he
      have hf (v : V Q.B) : rho Q.cs t⁻¹ (rho Q.cs t v) = v :=
        F16.Glue.geometricRepresentation_inv_apply_apply Q.cs t v
      have hh := congrArg (fun S : Set (V Q.B) => rho Q.cs t⁻¹ '' S) (hExt.symm.trans he)
      rw [Set.image_image, Set.image_image] at hh
      simpa only [Function.comp_def, F16.Glue.geometricRepresentation_mul_apply, f, hf, Set.image_id'] using hh.symm
  have hComp (Q : F18.CoxFactor) (x : Q.G) (I C : Set Q.B) :
      let f := fun i => rho Q.cs x (simpleRoot i)
      IsDiagramComponent Q.M I C ↔ DIMC.IsCompS Q (f '' I) (f '' C) := by
    dsimp only
    let f := fun i : Q.B => rho Q.cs x (simpleRoot i)
    let G := F16.coxeterGraph Q.M
    change IsDiagramComponent Q.M I C ↔ DIMC.IsCompS Q (f '' I) (f '' C)
    have hf : Function.Injective f := (F16.Glue.geometricRepresentation_apply_injective Q.cs x).comp
      (Finsupp.single_left_injective one_ne_zero)
    have hj (i j : Q.B) : DIMC.Jn Q (f i) (f j) ↔ G.Adj i j := by
      change (f i ≠ f j ∧ HXRF.bf Q (f i) (f j) ≠ 0) ↔ _
      rw [hf.ne_iff, show HXRF.bf Q (f i) (f j) = HXRF.bf Q (simpleRoot i) (simpleRoot j) from
        F16.Glue.geometricForm_geometricRepresentation Q.cs x _ _]
      exact (and_congr (Finsupp.single_left_injective (α := Q.B) (one_ne_zero : (1 : ℝ) ≠ 0)).ne_iff.symm Iff.rfl).trans
        (HXP4L31CAux.simpleRoot_joined_iff_adj Q i j)
    constructor
    · rintro ⟨hCI, hConn, hClosed⟩
      obtain ⟨c⟩ := hConn.nonempty
      refine ⟨Set.image_mono hCI, ⟨f c, c, c.property, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hjI, rfl⟩ h
        exact ⟨j, hClosed i hi j hjI ((hj i j).mp h), rfl⟩
      · intro D hD hN hcl
        obtain ⟨z, hz⟩ := hN
        obtain ⟨i, hi, rfl⟩ := hD hz
        refine Set.Subset.antisymm hD ?_
        rintro _ ⟨j, hjC, rfl⟩
        have h := hConn.preconnected ⟨i, hi⟩ ⟨j, hjC⟩
        have hwalk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
        have transfer (v : C) (p : Relation.ReflTransGen (G.induce C).Adj ⟨i, hi⟩ v) : f v ∈ D := by
          induction p with
          | refl => exact hz
          | @tail u v _ huv ih =>
            exact hcl _ ih _ ⟨v, v.property, rfl⟩ ((hj _ _).mpr huv)
        exact transfer _ hwalk
    · intro h
      have hCI : C ⊆ I := fun i hi => hf.mem_set_image.mp (h.1 ⟨i, hi, rfl⟩)
      obtain ⟨_, ⟨c, hc, rfl⟩⟩ := h.2.1
      refine ⟨hCI, { preconnected := ?_, nonempty := ⟨⟨c, hc⟩⟩ }, ?_⟩
      · intro i j
        let D : Set (V Q.B) := {z | ∃ k : C, (G.induce C).Reachable i k ∧ f k = z}
        have hD := h.2.2.2 D (fun _ ⟨k, _, hk⟩ => ⟨k, k.property, hk⟩)
          ⟨f i, i, SimpleGraph.Reachable.refl _, rfl⟩ (by
            rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hkl
            have he : (G.induce C).Adj k ⟨l, hl⟩ := (hj _ _).mp hkl
            exact ⟨⟨l, hl⟩, hk.trans he.reachable, rfl⟩)
        have hm : f j ∈ D := by rw [hD]; exact ⟨j, j.property, rfl⟩
        obtain ⟨l, hl, he⟩ := hm
        rwa [Subtype.ext (hf he)] at hl
      · intro i hi j hjI hij
        exact hf.mem_set_image.mp (h.2.2.1 _ ⟨i, hi, rfl⟩ _ ⟨j, hjI, rfl⟩ ((hj _ _).mpr hij))
  have hOb (Q : F18.CoxFactor) (w : Q.G) : RHOP.bw Q w = obstruction Q.cs w := by
    have he : (∃ C b, DIMC.OddAt Q (RHOP.Zs Q w) C w b) ↔ HasInnerEvenDComponent Q.cs w := by
      constructor
      · rintro ⟨Z, b, hb⟩
        obtain ⟨x, I, hI⟩ := (F73.Fix.fixer_conj_parabolic Q.cs (fixed Q.cs (w ^ 2))).1
        have hp : ParabolicPresentation Q.cs (parabolicClosure Q.cs (w ^ 2)) x I := by
          intro v
          rw [parabolicClosure_eq_fixer, hI, F73.RootApi.mem_map_conj]
        obtain ⟨t, _, ht, hZ⟩ := hChart Q w x I hp
        let y := t⁻¹ * x
        let f (i : Q.B) := rho Q.cs y (simpleRoot i)
        let C : Set Q.B := {i ∈ I | f i ∈ Z}
        have hf : Function.Injective f := (F16.Glue.geometricRepresentation_apply_injective Q.cs y).comp
          (Finsupp.single_left_injective one_ne_zero)
        have hCZ : f '' C = Z := by
          refine Set.Subset.antisymm (fun _ ⟨i, hi, he⟩ => he ▸ hi.2) ?_
          intro z hz
          have h := hb.1.1.1 hz
          rw [hZ] at h
          obtain ⟨i, hi, he⟩ := h
          change f i = z at he
          exact ⟨i, ⟨hi, he.symm ▸ hz⟩, he⟩
        have hCd : IsDiagramComponent Q.M I C := (hComp Q y I C).mpr (by rw [hCZ, ← hZ]; exact hb.1.1)
        obtain ⟨k, hk, e, hGram⟩ := P4L31E.unitProof_P4L31E Q w Z ⟨b, hb⟩
        let E : C ≃ Z := Equiv.ofBijective (fun i => ⟨f i, i.property.2⟩)
          ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)), fun z => by
            have hm : z.val ∈ f '' C := by rw [hCZ]; exact z.property
            obtain ⟨i, hi, h⟩ := hm
            exact ⟨⟨i, hi⟩, Subtype.ext h⟩⟩
        let labels := E.trans e.symm
        have htD : IsTypeDOn Q.M C (2 * k) := by
          refine ⟨by omega, labels, fun i j => ?_⟩
          have h := hGram (labels i) (labels j)
          change HXRF.bf Q ((e (e.symm (E i)) : Z) : V Q.B) ((e (e.symm (E j)) : Z) : V Q.B) = _ at h
          rw [e.apply_symm_apply, e.apply_symm_apply] at h
          change HXRF.bf Q (f i) (f j) = _ at h
          rw [show HXRF.bf Q (f i) (f j) = HXRF.bf Q (simpleRoot i.val) (simpleRoot j.val) from
            F16.Glue.geometricForm_geometricRepresentation Q.cs y _ _] at h
          apply hGramInj
          rw [← neg_inj, ← F16.Glue.geometricForm_simpleRoot_simpleRoot]
          change HXRF.bf Q (simpleRoot i.val) (simpleRoot j.val) = _
          rw [h, hLabel]
          unfold P4L31E.DGram
          split_ifs <;> norm_num [Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three]
        obtain ⟨v, hv, hAct⟩ := hb.2
        have hu : y⁻¹ * v * y ∈ parabolic Q.cs C := (hLocal Q y C v).mpr (by
          intro r hr
          exact hv r (fun c hc => hr c (by rw [Set.image_image]; exact hCZ.symm ▸ hc)))
        refine ⟨y, I, C, k, ht, hCd, hk, htD, y⁻¹ * v * y, hu, fun i hi => ?_⟩
        rw [show y * (y⁻¹ * v * y) = v * y by group]
        rw [F16.Glue.geometricRepresentation_mul_apply Q.cs v y]
        exact hAct (f i) hi.2
      · rintro ⟨x, I, C, k, hp, hC, hk, ⟨_, labels, hlabels⟩, u, hu, hAct⟩
        obtain ⟨t, htP, _, hZ⟩ := hChart Q w x I hp
        let y := t⁻¹ * x
        let f (i : Q.B) := rho Q.cs x (simpleRoot i)
        let g (i : Q.B) := rho Q.cs y (simpleRoot i)
        have hg (i : Q.B) : g i = rho Q.cs t⁻¹ (f i) := F16.Glue.geometricRepresentation_mul_apply Q.cs _ _ _
        have hCY : DIMC.IsCompS Q (RHOP.Zs Q w) (g '' C) := hZ.symm ▸ (hComp Q y I C).mp hC
        let e : C ≃ (g '' C : Set (V Q.B)) := Equiv.ofBijective (fun i => ⟨g i, ⟨i, i.property, rfl⟩⟩)
          ⟨fun _ _ h => Subtype.ext (Finsupp.single_left_injective one_ne_zero
            (F16.Glue.geometricRepresentation_apply_injective Q.cs y (congrArg Subtype.val h))),
            fun ⟨_, ⟨i, hi, rfl⟩⟩ => ⟨⟨i, hi⟩, rfl⟩⟩
        have hGR (i j : Fin (2 * k)) :
            HXRF.bf Q (e (labels.symm i)) (e (labels.symm j)) = P4L31E.DGram (2 * k) i j := by
          change HXRF.bf Q (g (labels.symm i)) (g (labels.symm j)) = _
          rw [show HXRF.bf Q (g (labels.symm i)) (g (labels.symm j)) =
              HXRF.bf Q (simpleRoot (labels.symm i).val) (simpleRoot (labels.symm j).val) from
            F16.Glue.geometricForm_geometricRepresentation Q.cs y _ _, HXRF.bf,
            F16.Glue.geometricForm_simpleRoot_simpleRoot, hlabels, labels.apply_symm_apply,
            labels.apply_symm_apply, hLabel]
          unfold P4L31E.DGram
          split_ifs <;> norm_num [Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three]
        have hSpan : Submodule.span ℝ (g '' C) = Submodule.span ℝ (f '' C) := by
          have htInv : t⁻¹ ∈ parabolicClosure Q.cs (w ^ 2) := Subgroup.inv_mem _ htP
          have hl := (hLocal Q x I t⁻¹).mp ((hp t⁻¹).mp htInv)
          have hl' : HXDZSMAux.LocalAt Q (f '' I) t⁻¹ := by
            intro v hv
            exact hl v (by simpa only [Set.image_image, f] using hv)
          have hF : f '' I = (fun i => HXRF.grp Q x (simpleRoot i)) '' (I.toFinset : Set Q.B) := by
            simp only [Set.coe_toFinset, f, HXRF.grp]
          obtain ⟨_, _, hh⟩ := HXDZSMAux.restrict_to_component x I.toFinset hF ((hComp Q x I C).mp hC) t⁻¹ hl'
          have hle : Submodule.span ℝ (g '' C) ≤ Submodule.span ℝ (f '' C) := by
            rw [Submodule.span_le]
            rintro _ ⟨i, hi, rfl⟩
            obtain ⟨he, hv⟩ := hh (f i) (Submodule.subset_span ⟨i, hi, rfl⟩)
            change rho Q.cs t⁻¹ (f i) = _ at he
            rw [hg, he]
            exact hv
          let T := LinearEquiv.ofBijective (rho Q.cs t⁻¹)
            ⟨F16.Glue.geometricRepresentation_apply_injective Q.cs t⁻¹,
              fun v => ⟨rho Q.cs t v, F16.Glue.geometricRepresentation_inv_apply_apply Q.cs t v⟩⟩
          apply Submodule.eq_of_le_of_finrank_le hle
          have he : Submodule.span ℝ (g '' C) = (Submodule.span ℝ (f '' C)).map T.toLinearMap := by
            rw [Submodule.map_span, Set.image_image]
            exact congrArg _ (Set.image_congr (fun i _ => hg i))
          rw [he, LinearEquiv.finrank_map_eq]
        let v := x * u * x⁻¹
        have hv : x⁻¹ * v * x ∈ parabolic Q.cs C := by
          rwa [show x⁻¹ * v * x = u by dsimp [v]; group]
        have hV := (hLocal Q x C v).mp hv
        have hEq : Set.EqOn (rho Q.cs w) (rho Q.cs v) (f '' C) := by
          rintro _ ⟨i, hi, rfl⟩
          rw [show rho Q.cs v (f i) = rho Q.cs (x * u) (simpleRoot i) by
            rw [← F16.Glue.geometricRepresentation_mul_apply]; congr 2; dsimp [v]; group]
          exact hAct i hi
        have hEqSpan : Set.EqOn (rho Q.cs w) (rho Q.cs v) (Submodule.span ℝ (f '' C) : Set (V Q.B)) :=
          LinearMap.eqOn_span hEq
        have hodd := P4SGBC.unitProof_P4SGBC Q w (g '' C) hCY ⟨k, hk, labels.symm.trans e, hGR⟩
          ⟨v, fun r hr => hV r (by
            have hK : Submodule.span ℝ (g '' C) ≤ LinearMap.ker ((F16.CoxeterMatrix.geometricForm Q.M).flip r) :=
              Submodule.span_le.mpr (fun a ha => LinearMap.mem_ker.mpr (hr a ha))
            rw [hSpan] at hK
            intro a ha
            have hfa : a ∈ f '' C := by simpa only [Set.image_image, f, Function.comp_def] using ha
            exact LinearMap.mem_ker.mp (hK (Submodule.subset_span hfa))),
          fun r hr => hEqSpan (by rw [← hSpan]; exact Submodule.subset_span hr)⟩
        obtain ⟨b, hb⟩ := hodd
        exact ⟨g '' C, b, hb⟩
    rcases HXRHOPAux.bw_cases Q w with ⟨h0, hn⟩ | ⟨h1, hh⟩
    · have hn' : ¬ HasInnerEvenDComponent Q.cs w := fun hh => hn (he.mpr hh)
      simp [obstruction, h0, hn']
    · simp [obstruction, h1, he.mp hh]
  have hDframe {B' G' : Type} [Group G'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' G') {n : ℕ} (labels : B' ≃ Fin n) (hn : 4 ≤ n)
      (hM : ∀ i j, M' i j = dLabel (labels i) (labels j)) :
      ∃ T : V B' ≃ₗ[ℝ] LCDNE.Vec n,
        (∀ i, T (simpleRoot i) = dSimpleRoot (labels i)) ∧
        (∀ i, T (simpleRoot i) ∈ SG5BR.DSimple n) ∧
        ∀ w : G', ∃ v : LCDNE.SPerm n, LCDNE.InD v ∧
          ∀ x, T (rho cs' w x) = LCDNE.act v (T x) := by
    let a : Fin n := ⟨n - 2, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
    let r : Fin n → LCDNE.Vec n := dSimpleRoot
    have hchain (j : Fin n) (h : j.val + 1 < n) :
        r j = Pi.single j 1 - Pi.single ⟨j.val + 1, h⟩ 1 := by
      funext k
      have hne : j.val + 1 ≠ n := by omega
      change dSimpleRoot j k = _
      have hk : k = (⟨j.val + 1, h⟩ : Fin n) ↔ k.val = j.val + 1 := Fin.ext_iff
      by_cases hkj : k = j
      · subst k
        simp [dSimpleRoot, Pi.single_apply, hne, hk]
      · by_cases hk' : k.val = j.val + 1 <;> simp [dSimpleRoot, Pi.single_apply, hne, hkj, hk, hk']
    have hfork : r b = Pi.single a 1 + Pi.single b 1 := by
      have hb : b.val + 1 = n := by dsimp [b]; omega
      funext j
      have hja : j = a ↔ j.val + 2 = n := by rw [Fin.ext_iff]; dsimp [a]; omega
      have hjb : j = b ↔ j.val + 1 = n := by rw [Fin.ext_iff]; dsimp [b]; omega
      have hj : ¬ (j.val + 2 = n ∧ j.val + 1 = n) := by omega
      change dSimpleRoot b j = _
      by_cases ha : j.val + 2 = n <;> by_cases hb' : j.val + 1 = n <;>
        simp [dSimpleRoot, hb, Pi.single_apply, hja, hjb, ha, hb'] at *
    let R : (Fin n →₀ ℝ) →ₗ[ℝ] LCDNE.Vec n := Finsupp.linearCombination ℝ r
    have hR (i : Fin n) : R (simpleRoot i) = r i := by simp [R, simpleRoot]
    have hRsurj : Function.Surjective R :=
      HXP4DMEXAux.surjectiveFromForkRoots hn R (fun i hi => (hR i).trans (hchain i hi)) ((hR b).trans hfork)
    have hRinj : Function.Injective R :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).finrank_eq).mpr hRsurj
    let E : V B' ≃ₗ[ℝ] (Fin n →₀ ℝ) := Finsupp.domLCongr labels
    let L := R.comp E.toLinearMap
    let T := E.trans (LinearEquiv.ofBijective R ⟨hRinj, hRsurj⟩)
    have hL (i : B') : L (simpleRoot i) = r (labels i) := by
      simp [L, E, Finsupp.domLCongr_apply, F16.simpleRoot, R]
    have hdot := HXP4DMEXAux.extendGram L (M := M') (fun i j => by
      rw [hL, hL, hGramD M' labels hM]
      exact HXP4DMEXAux.dRoot_dot hn r hchain hfork _ _)
    have hsimple (i : B') : ∃ v : LCDNE.SPerm n, LCDNE.InD v ∧ ∀ x,
        L (rho cs' (cs'.simple i) x) = LCDNE.act v (L x) := by
      by_cases hi : (labels i).val + 1 < n
      · let j : Fin n := ⟨(labels i).val + 1, hi⟩
        have hij : labels i ≠ j := Fin.ne_of_val_ne (by dsimp [j]; omega)
        refine ⟨HXP4DMEXAux.signedOn (Equiv.swap (labels i) j) ∅, HXP4DMEXAux.signedOn_even _ _ (by simp), fun x => ?_⟩
        rw [HXP4DMEXAux.transportedSimple cs' L hdot, hL, hchain _ hi, HXP4DMEXAux.signedOn_empty]
        exact HXP4DMEXAux.reflectDifference (labels i) j hij (L x)
      · have hh : labels i = b := Fin.ext (by have := (labels i).isLt; dsimp [b]; omega)
        refine ⟨HXP4DMEXAux.signedOn (Equiv.swap a b) {a, b}, HXP4DMEXAux.signedOn_even _ _ (by simp [hab]), fun x => ?_⟩
        rw [HXP4DMEXAux.transportedSimple cs' L hdot, hL, hh, hfork]
        exact HXP4DMEXAux.reflectSum a b hab (L x)
    refine ⟨T, hL, ?_, ?_⟩
    · intro i
      change L (simpleRoot i) ∈ SG5BR.DSimple n
      rw [hL]
      by_cases hi : (labels i).val + 1 < n
      · exact Or.inl ⟨labels i, ⟨_, hi⟩, rfl, hchain _ hi⟩
      · have hh : labels i = b := Fin.ext (by have := (labels i).isLt; dsimp [b]; omega)
        exact Or.inr ⟨a, b, by dsimp [a]; omega, by dsimp [b]; omega, hh.symm ▸ hfork⟩
    · intro w
      change ∃ v : LCDNE.SPerm n, LCDNE.InD v ∧ ∀ x, L (rho cs' w x) = LCDNE.act v (L x)
      induction w using cs'.simple_induction_left with
      | one => exact ⟨HXP4DMEXAux.signedOn 1 ∅, HXP4DMEXAux.signedOn_even _ _ (by simp), fun x => by
          simp [HXP4DMEXAux.signedOn_empty, HXP4DMEXAux.permute, F16.Glue.geometricRepresentation_one_apply]⟩
      | mul_simple_left w i ih =>
        obtain ⟨v, hv, h⟩ := ih
        obtain ⟨u, hu, hi⟩ := hsimple i
        exact ⟨HXP4DMEXAux.signedCompose u v, HXP4DMEXAux.signedCompose_even hu hv, fun x => by
          rw [F16.Glue.geometricRepresentation_mul_apply, hi, h, HXP4DMEXAux.signedCompose_act]⟩
  have hNeg {n : ℕ} (v : LCDNE.SPerm n) :
      LCDNE.qneg v = negativeEvenCycles v.σ (fun i => (v.ε i : ℝ)) := by
    let F := v.σ.cycleFactorsFinset.filter (fun p => Even p.support.card ∧ (∏ i ∈ p.support, v.ε i) = -1)
    let C := (LCDNE.cycles v).filter (fun O => Even O.card ∧ (∏ i ∈ O, v.ε i) = -1)
    have hneg : negativeEvenCycles v.σ (fun i => (v.ε i : ℝ)) = F.card := by
      unfold negativeEvenCycles
      congr 1
      apply Finset.filter_congr
      intro p _
      refine and_congr_right fun _ => ?_
      change (∏ i ∈ p.support, (v.ε i : ℝ)) = (-1 : ℝ) ↔ _
      rw [← Int.cast_prod, ← show ((-1 : ℤ) : ℝ) = -1 by norm_num, Int.cast_inj]
    have hSupp (i : Fin n) (hi : v.σ i ≠ i) :
        (v.σ.cycleOf i).support = Finset.univ.filter (v.σ.SameCycle i) := by
      ext j
      simp [Equiv.Perm.mem_support_cycleOf_iff' hi]
    have hImg : F.image Equiv.Perm.support = C := by
      ext O
      constructor
      · rintro h
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hp, hcond⟩ := Finset.mem_filter.mp hp
        obtain ⟨i, hi⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp).1.nonempty_support
        have he := Equiv.Perm.cycle_is_cycleOf hi hp
        have hmov : v.σ i ≠ i := by
          intro hi'
          exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp).1.ne_one
            (he.trans ((Equiv.Perm.cycleOf_eq_one_iff v.σ).mpr hi'))
        refine Finset.mem_filter.mpr ⟨?_, hcond⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (hSupp i hmov).symm.trans (congrArg _ he.symm)⟩
      · intro h
        obtain ⟨hm, hcond⟩ := Finset.mem_filter.mp h
        obtain ⟨i, _, hO⟩ := Finset.mem_image.mp hm
        have hs : O = Finset.univ.filter (v.σ.SameCycle i) := hO.symm
        have hmov : v.σ i ≠ i := by
          intro hfix
          have he : O = {i} := by
            rw [hs]
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            refine ⟨fun ⟨m, hm⟩ => hm.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix m),
              fun h => h ▸ Equiv.Perm.SameCycle.refl _ _⟩
          have heven := hcond.1
          rw [he, Finset.card_singleton] at heven
          exact Nat.not_even_one heven
        have hps : (v.σ.cycleOf i).support = O := (hSupp i hmov).trans hs.symm
        refine Finset.mem_image.mpr ⟨v.σ.cycleOf i, Finset.mem_filter.mpr ⟨?_, ?_⟩, hps⟩
        · exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hmov)
        · simpa only [hps] using hcond
    have hinj : Set.InjOn (Equiv.Perm.support : Equiv.Perm (Fin n) → Finset (Fin n)) F := by
      intro p hp q hq h
      have hp' := (Finset.mem_filter.mp hp).1
      have hq' := (Finset.mem_filter.mp hq).1
      obtain ⟨i, hi⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp').1.nonempty_support
      exact (Equiv.Perm.cycle_is_cycleOf hi hp').trans (Equiv.Perm.cycle_is_cycleOf (h ▸ hi) hq').symm
    rw [hneg, ← Finset.card_image_of_injOn hinj, hImg]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro B W _ _ _ M cs χ hirr hRank
    let Q : F18.CoxFactor :=
      { B := B, instFintype := inferInstance, instDecEq := Classical.decEq B,
        M := M, G := W, instGroup := inferInstance, instFinite := inferInstance,
        cs := cs, chi := χ, irr := hirr }
    have hnonreal (w : W) : RHOP.nonreal Q w / 2 = nonrealPairs cs w := by
      have hP : LinearMap.ker (HXRF.grp Q w - LinearMap.id) = (rho cs w).eigenspace 1 := by
        ext x
        simp [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mem_eigenspace_iff, sub_eq_zero, Q, HXRF.grp]
      have hN : LinearMap.ker (HXRF.grp Q w + LinearMap.id) = (rho cs w).eigenspace (-1) := by
        ext x
        simp [LinearMap.mem_ker, LinearMap.add_apply, Module.End.mem_eigenspace_iff,
          eq_neg_iff_add_eq_zero, Q, HXRF.grp]
      have h := HXRHOPAux.spectral Q w
      rw [RHOP.fixP, RHOP.fixN, hP, hN, ← Nat.cast_add, ← finrank_fixed_sq cs w] at h
      change (Fintype.card B : ℤ) = (realFixedRank cs w : ℤ) + (RHOP.nonreal Q w : ℤ) at h
      have hc := card_upper_roots_add_fixed cs w
      omega
    have hJ (F : Refl) (i : B) : HXRF.InJ Q F i ↔ i ∈ colourClass χ F := by
      cases F <;> simp [HXRF.InJ, colourClass, Q]
    have hsize (F : Refl) : RHOP.sizeJ Q F = (colourClass χ F).card := by
      have h : (Finset.univ.filter fun i => HXRF.InJ Q F i) = colourClass χ F := by
        ext i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hJ F i
      unfold RHOP.sizeJ
      rw [h]
    have hej (F : Refl) : P4DIMB.epsJ Q F = branchSign χ F := by
      have hbr (i : B) : DIMC.Br Q i ↔ IsBranchNode M i := by
        have hset : {j : B | j ≠ i ∧ HXRF.bf Q (simpleRoot i) (simpleRoot j) ≠ 0} =
            (F16.coxeterGraph M).neighborSet i := by
          ext j
          have hinj : Function.Injective (simpleRoot : B → V B) :=
            Finsupp.single_left_injective one_ne_zero
          change (_ ∧ _) ↔ (F16.coxeterGraph M).Adj i j
          rw [← show DIMC.Jn Q (simpleRoot i) (simpleRoot j) ↔ (F16.coxeterGraph M).Adj i j
            from HXP4L31CAux.simpleRoot_joined_iff_adj Q i j]
          change (_ ∧ _) ↔ (_ ∧ _)
          exact and_congr (by rw [ne_comm, hinj.ne_iff]) Iff.rfl
        have hle := (HXDKITAux.partT Q).2.1 i
        change {j : B | j ≠ i ∧ HXRF.bf Q (simpleRoot i) (simpleRoot j) ≠ 0}.ncard = 3 ↔ _
        rw [hset] at hle ⊢
        have he : 2 < ((F16.coxeterGraph M).neighborSet i).ncard ↔ IsBranchNode M i := by
          rw [Set.two_lt_ncard_iff]
          exact ⟨fun ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ =>
            ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩,
            fun ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ =>
              ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩⟩
        rw [← he]
        omega
      unfold P4DIMB.epsJ branchSign
      congr 1
      apply propext
      constructor
      · rintro ⟨i, hi, hc⟩
        exact ⟨i, (hJ F i).mp hc, (hbr i).mp hi⟩
      · rintro ⟨i, hi, hc⟩
        exact ⟨i, (hbr i).mpr hc, (hJ F i).mpr hi⟩
    have hEuler {α : Type} [LinearOrder α] (X : Finset (Finset α)) :
        reducedEuler X = LCTRE.rchi X := by
      unfold reducedEuler LCTRE.rchi
      apply Finset.sum_congr rfl
      intro f _
      rw [← paritySign_nat, show (f.card : ℤ) - 1 = (f.card : ℤ) + (-1) by ring, paritySign_add]
      norm_num [paritySign]
    have hNF (w : W) (F : Refl) : (sphereCount cs χ F w : ℚ) = SG3N.NF Q F w := by
      have hdim := HXSG3NAux.two_dim CC.unitProof_CC Q F w
      have hr : SG3N.rJ Q F w - 1 = F1.dim (Kfw Q.cs Q.chi F w) := by
        unfold SG3N.rJ
        omega
      rw [SG3N.NF, hr]
      change _ = LTJ.sg (F1.dim (Kfw cs χ F w)) * (LCTRE.rchi (Kfw cs χ F w) : ℚ)
      rw [sphereCount, Int.cast_mul, hEuler, hsg]
    have hd (w : W) (F : Refl) : F1.dim (Kfw cs χ F w) =
        ((colourClass χ F).card : ℤ) - 1 - nonrealPairs cs w + branchSign χ F * obstruction cs w := by
      have h := (P4DIMB.unitProof_P4DIMB Q F w).1
      rw [hsize, hnonreal, hej] at h
      simpa only [hOb Q w] using h
    refine ⟨⟨hd, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact fun w => dimension_sum_from_individual cs hirr χ w (hd w)
    · intro w
      exact ⟨parabolicRank_eq_twice_nonrealPairs cs w, residualRoots_eq_parabolicRoots cs w,
        obstruction_eq_one_iff cs w⟩
    · exact fun w hw F => involution_dim_from_individual cs χ w hw F (hd w F)
    · dsimp only [TypeDConclusions]
      intro labels hn hlabels
      obtain ⟨frame, hroot, hsimple, haction⟩ := hDframe cs labels hn hlabels
      have hmodel : SG5BR.IsDModel Q (Fintype.card B) frame := ⟨hsimple, haction⟩
      have hDet (w : W) (v : LCDNE.SPerm (Fintype.card B))
          (hv : ∀ x, frame (rho cs w x) = LCDNE.act v (frame x)) :
          (P4P34.DdetW v : ℝ) = movingDet cs w ∧ 0 < P4P34.DdetW v := by
        let f := rho cs w
        let U := moved cs (w ^ 2)
        let K := fixed cs (w ^ 2)
        let P := f.eigenspace 1
        let N := f.eigenspace (-1)
        letI : AddCommGroup ↥U := Submodule.addCommGroup (p := U)
        letI : AddCommGroup ↥P := Submodule.addCommGroup (p := P)
        letI : AddCommGroup ↥N := Submodule.addCommGroup (p := N)
        letI : FiniteDimensional ℝ ↥U := FiniteDimensional.finiteDimensional_submodule U
        letI : FiniteDimensional ℝ ↥P := FiniteDimensional.finiteDimensional_submodule P
        letI : FiniteDimensional ℝ ↥N := FiniteDimensional.finiteDimensional_submodule N
        have hsq : rho cs (w ^ 2) = f ^ 2 := map_pow (F16.CoxeterSystem.geometricRepresentation cs) w 2
        have hK : K = P ⊔ N := by unfold K fixed; rw [hsq, ker_sq_sub_one]
        have horth : ∀ z ∈ K, ∀ y ∈ U, CoxeterMatrix.geometricForm M z y = 0 := by
          intro z hz y hy
          obtain ⟨u, rfl⟩ := hy
          have hz' := (mem_fixed_iff cs (w ^ 2) z).mp hz
          change CoxeterMatrix.geometricForm M z (rho cs (w ^ 2) u - u) = 0
          have hh := F16.Glue.geometricForm_geometricRepresentation cs (w ^ 2) z u
          rw [show F16.CoxeterSystem.geometricRepresentation cs (w ^ 2) z = z from hz'] at hh
          rw [map_sub, hh, sub_self]
        have hdisj : Disjoint K U := by
          rw [Submodule.disjoint_def]
          intro z hz hu
          by_contra hnz
          exact (ne_of_gt (F16.Glue.geometricForm_pos cs z hnz)) (horth z hz z hu)
        have hcomp : IsCompl K U := (Submodule.isCompl_iff_disjoint K U (by
          have h := LinearMap.finrank_range_add_finrank_ker (rho cs (w ^ 2) - 1)
          exact le_of_eq (h.symm.trans (add_comm _ _)))).mpr hdisj
        have hPN : Disjoint P N := by
          rw [disjoint_iff_inf_le]
          exact (eigenspace_one_inf_neg_one f).le
        have hfU : ∀ y ∈ U, f y ∈ U := by
          rintro _ ⟨u, rfl⟩
          refine ⟨f u, ?_⟩
          have he : rho cs (w ^ 2) (f u) = f (rho cs (w ^ 2) u) := by
            rw [hsq]
            change (f ^ 2) (f u) = f ((f ^ 2) u)
            exact DFunLike.congr_fun ((Commute.refl f).pow_left 2).eq u
          change (rho cs (w ^ 2) - 1) (f u) = f ((rho cs (w ^ 2) - 1) u)
          simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, he]
        let A : Module.End ℝ U := f.restrict hfU
        let movingPolynomial : ℝ[X] := LinearMap.charpoly (M := ↥U) A
        have hno (m : ℝ) (hm : movingPolynomial.IsRoot m) : False := by
          obtain ⟨z, hz, hnz⟩ :=
            ((Module.End.hasEigenvalue_iff_isRoot_charpoly (M := ↥U) A m).mpr hm).exists_hasEigenvector
          have he : f (z : V B) = m • (z : V B) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hz)
          have hne : z.val ≠ 0 := fun h => hnz (Subtype.ext h)
          have hval : (rho cs w).HasEigenvalue m :=
            Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hne⟩
          have hmem : z.val ∈ K := by
            rw [hK]
            rcases real_eigenvalue_eq_one_or_neg_one cs w hval with rfl | rfl
            · exact Submodule.mem_sup_left (Module.End.mem_eigenspace_iff.mpr he)
            · exact Submodule.mem_sup_right (Module.End.mem_eigenspace_iff.mpr he)
          exact hne (Submodule.disjoint_def.mp hdisj z.val hmem z.property)
        let join : ((P × N) × U) →ₗ[ℝ] V B := (P.subtype.coprod N.subtype).coprod U.subtype
        have hJoin : Function.Bijective join := by
          constructor
          · apply (LinearMap.ker_eq_bot (f := join)).mp
            apply eq_bot_iff.mpr
            rintro ⟨⟨p, n⟩, u⟩ h
            change (p.val + n.val) + u.val = 0 at h
            have hsum : p.val + n.val = 0 := by
              apply Submodule.disjoint_def.mp hdisj
              · rw [hK]
                exact Submodule.mem_sup.mpr ⟨_, p.property, _, n.property, rfl⟩
              · rw [eq_neg_iff_add_eq_zero.mpr h]
                exact U.neg_mem u.property
            have hp : p.val = 0 := Submodule.disjoint_def.mp hPN _ p.property (by
              rw [eq_neg_iff_add_eq_zero.mpr hsum]; exact N.neg_mem n.property)
            simp only [hsum, zero_add] at h
            have hn : n.val = 0 := by simpa [hp] using hsum
            exact (Submodule.mem_bot ℝ).mpr (Prod.ext (Prod.ext (Subtype.ext hp) (Subtype.ext hn)) (Subtype.ext h))
          · intro z
            have hz : z ∈ K ⊔ U := by rw [hcomp.sup_eq_top]; trivial
            obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
            rw [hK] at hk
            obtain ⟨p, hp, n, hn, rfl⟩ := Submodule.mem_sup.mp hk
            exact ⟨((⟨p, hp⟩, ⟨n, hn⟩), ⟨u, hu⟩), rfl⟩
        let E := LinearEquiv.ofBijective join hJoin
        let D := ((1 : Module.End ℝ P).prodMap (-1 : Module.End ℝ N)).prodMap A
        have hfD : E.conj D = f := by
          apply LinearMap.ext
          intro z
          obtain ⟨⟨⟨p, n⟩, u⟩, rfl⟩ := E.surjective z
          rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
          change p.val + -n.val + f u.val = f (p.val + n.val + u.val)
          rw [map_add, map_add, Module.End.mem_eigenspace_iff.mp p.property,
            Module.End.mem_eigenspace_iff.mp n.property, one_smul, neg_one_smul]
        let i := Module.finrank ℝ P
        let j := Module.finrank ℝ N
        have hminus : (-1 : Module.End ℝ N).charpoly = (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ j := by
          simpa [j, Polynomial.pow_comp, sub_neg_eq_add] using
            LinearMap.charpoly_sub_smul (0 : Module.End ℝ N) (1 : ℝ)
        have hfactor : f.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ i *
            (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ j * A.charpoly := by
          rw [← hfD, E.charpoly_conj]
          change (((1 : Module.End ℝ P).prodMap (-1 : Module.End ℝ N)).prodMap A).charpoly = _
          rw [LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap,
            LinearMap.charpoly_one, hminus, Polynomial.C_1]
        let C := (P4P34.matV v).charpoly
        let G := (Polynomial.X - Polynomial.C (1 : ℤ)) ^ i * (Polynomial.X - Polynomial.C (-1 : ℤ)) ^ j
        have hG : G.Monic := ((Polynomial.monic_X_sub_C _).pow _).mul ((Polynomial.monic_X_sub_C _).pow _)
        have hC : C.map (Int.castRingHom ℝ) = f.charpoly := (HXP4DKDAux.geom_charpoly Q frame w v hv).symm
        have hGmap : G.map (Int.castRingHom ℝ) = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ i *
            (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ j := by simp [G]
        have hQuot : (C /ₘ G).map (Int.castRingHom ℝ) = A.charpoly := by
          rw [Polynomial.map_divByMonic _ hG, hC, hfactor, ← hGmap,
            Polynomial.mul_divByMonic_cancel_left _ (hG.map _)]
        have hMult (t : ℤ) : C.rootMultiplicity t = f.charpoly.rootMultiplicity (t : ℝ) := by
          rw [← hC]
          exact Polynomial.eq_rootMultiplicity_map (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ)) t
        have hi : C.rootMultiplicity 1 = i := by
          calc
            C.rootMultiplicity 1 = f.charpoly.rootMultiplicity 1 := by simpa using hMult 1
            _ = i := (finrank_eigenspace_eq_rootMultiplicity cs w 1).symm
        have hj : C.rootMultiplicity (-1) = j := by
          calc
            C.rootMultiplicity (-1) = f.charpoly.rootMultiplicity (-1) := by simpa using hMult (-1)
            _ = j := (finrank_eigenspace_eq_rootMultiplicity cs w (-1)).symm
        have hEval : A.charpoly.eval 1 = movingDet cs w := by
          rw [LinearMap.eval_charpoly, map_one]
          unfold movingDet
          congr 1
        have hEvalInt : (↑((C /ₘ G).eval (1 : ℤ)) : ℝ) = A.charpoly.eval 1 := by
          simpa only [Polynomial.eval_map, Polynomial.eval₂_at_one, Int.coe_castRingHom] using
            congrArg (Polynomial.eval (1 : ℝ)) hQuot
        have hdet : ↑(P4P34.DdetW v) = movingDet cs w := by
          change (↑((C /ₘ ((Polynomial.X - Polynomial.C 1) ^ C.rootMultiplicity 1 *
            (Polynomial.X - Polynomial.C (-1)) ^ C.rootMultiplicity (-1))).eval (1 : ℤ)) : ℝ) = _
          rw [hi, hj]
          exact hEvalInt.trans hEval
        refine ⟨hdet, ?_⟩
        have hpos : 0 < A.charpoly.eval 1 := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
          (fun m hm => (hno m hm).elim) (by simp [LinearMap.charpoly_monic A |>.leadingCoeff])
        rw [hEval, ← hdet] at hpos
        exact_mod_cast hpos
      refine ⟨?_, ?_, ?_⟩
      · let scale : ℝ := (Real.sqrt 2)⁻¹
        have hnz : scale ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
        let f := scale • frame.toLinearMap
        have hbij : Function.Bijective f := by
          constructor
          · intro u v huv
            exact frame.injective (smul_right_injective _ hnz huv)
          · intro y
            obtain ⟨x, hx⟩ := frame.surjective (scale⁻¹ • y)
            exact ⟨x, by change scale • frame x = y; rw [hx, smul_inv_smul₀ hnz]⟩
        refine ⟨LinearEquiv.ofBijective f hbij, fun i => ?_, fun w => ?_⟩
        · change scale • frame (simpleRoot i) = _
          rw [hroot]
        · obtain ⟨v, hv, h⟩ := haction w
          refine ⟨v.σ, fun i => (v.ε i : ℝ), ?_, ?_, ?_⟩
          · intro i
            rcases v.hε i with hi | hi <;> simp [hi]
          · intro x j
            change scale * frame (rho cs w x) j = (v.ε (v.σ.symm j) : ℝ) * (scale * frame x (v.σ.symm j))
            rw [h]
            change scale * ((v.ε (v.σ.symm j) : ℝ) * frame x (v.σ.symm j)) = _
            ring
          · have hb := SG5F.unitProof_S5A (Fintype.card B) hn Q frame hmodel w v hv h
            rw [hOb Q w, hNeg v] at hb
            exact hb
      · intro w
        obtain ⟨v, _, hv⟩ := haction w
        obtain ⟨he, hp⟩ := hDet w v hv
        refine ⟨(P4P34.DdetW v).toNat, by omega, ?_⟩
        exact (congrArg (fun m : ℤ => (m : ℝ)) (Int.toNat_of_nonneg hp.le)).trans he
      · intro u v huv
        have hp := nonrealPairs_eq_of_sameClosureType cs huv
        refine ⟨hp, fun hbit => ?_⟩
        obtain ⟨x, y, I, J, e, hx, hy, hmat⟩ := huv
        obtain ⟨su, hsu, hu⟩ := haction u
        obtain ⟨sv, hsv, hv⟩ := haction v
        have hStd (S : Set B) : F13.Para.embed S '' roots (F13.restrictMatrix M S).toCoxeterSystem =
            F73.rootsIn cs (parabolic cs S) := by
          let sub := (F13.restrictMatrix M S).toCoxeterSystem
          let F := F13.Para.embed S
          have hpos : ∀ z ∈ positiveRoots cs, (∀ i, i ∉ S → z i = 0) → z ∈ F '' roots sub := by
            apply F73.RootApi.posRoot_induction cs
            · intro i hi
              have hiS : i ∈ S := by
                by_contra h
                exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [simpleRoot] using hi i h)
              exact ⟨simpleRoot ⟨i, hiS⟩, F16.Glue.simpleRoot_mem_roots sub _, F13.Para.embed_single S ⟨i, hiS⟩ 1⟩
            · intro z _ i hzi _ _ ih hz
              have hiS : i ∈ S := by
                by_contra hi
                exact hzi.ne' (hz _ hi)
              have hS : ∀ j, j ∉ S → rho cs (cs.simple i) z j = 0 := by
                intro j hj
                have hij : i ≠ j := fun h => hj (h ▸ hiS)
                rw [F16.Glue.geometricRepresentation_simple_apply]
                simp [Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot, hij, hz j hj]
              obtain ⟨r, hr, he⟩ := ih hS
              refine ⟨rho sub (sub.simple ⟨i, hiS⟩) r,
                F16.Glue.geometricRepresentation_mem_roots sub _ hr, ?_⟩
              have hEmb : F (rho sub (sub.simple ⟨i, hiS⟩) r) = rho cs (cs.simple i) (F r) :=
                (F13.Para.simple_embed cs S ⟨i, hiS⟩ r).symm
              rw [hEmb, he,
                ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
                F16.Glue.geometricRepresentation_one_apply]
          ext z
          constructor
          · rintro ⟨_, ⟨g, i, rfl⟩, rfl⟩
            have hEmb : F (rho sub g (simpleRoot i)) = rho cs (F13.Para.psi cs S g) (F (simpleRoot i)) :=
              (F13.Para.psi_embed cs S g (simpleRoot i)).symm
            have hSimple : F (simpleRoot i) = simpleRoot i.val := F13.Para.embed_single S i 1
            change F (rho sub g (simpleRoot i)) ∈ _
            rw [hEmb, hSimple]
            have hr : rho cs (F13.Para.psi cs S g) (simpleRoot i.val) ∈ roots cs := ⟨_, _, rfl⟩
            apply (F73.root_support_iff cs S _ hr).mp
            rw [← hSimple, ← hEmb]
            exact fun j hj => Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hj)
          · intro hz
            have hS := (F73.root_support_iff cs S z hz.1).mpr hz
            rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hz.1 with ht | ht
            · exact hpos z ht hS
            · obtain ⟨r, hr, he⟩ := hpos (-z) ht (by intro j hj; simp [hS j hj])
              refine ⟨-r, (F16.Glue.neg_mem_roots_iff sub r).mpr hr, ?_⟩
              change F (-r) = z
              rw [map_neg, he, neg_neg]
        have hRel {S T : Type} (A : CoxeterMatrix S) (D : CoxeterMatrix T) (e' : S ≃ T)
            (he : ∀ i j, A i j = D (e' i) (e' j)) :
            let E : V S ≃ₗ[ℝ] V T := Finsupp.domLCongr e'
            (∀ p q, CoxeterMatrix.geometricForm D (E p) (E q) = CoxeterMatrix.geometricForm A p q) ∧
            (∀ r ∈ roots A.toCoxeterSystem, E r ∈ roots D.toCoxeterSystem) := by
          dsimp only
          let E : V S ≃ₗ[ℝ] V T := Finsupp.domLCongr e'
          have hE (i : S) (a : ℝ) : E (Finsupp.single i a) = Finsupp.single (e' i) a := by
            simp [E]
          have hEform (p q : V S) : CoxeterMatrix.geometricForm D (E p) (E q) = CoxeterMatrix.geometricForm A p q := by
            induction p using Finsupp.induction_linear with
            | zero => simp
            | add p r hp hr =>
              rw [map_add E, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_left, hp, hr]
            | single i a =>
              induction q using Finsupp.induction_linear with
              | zero => simp
              | add q r hq hr =>
                rw [map_add E, LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right, hq, hr]
              | single j b =>
                rw [hE, hE, F16.Glue.geometricForm_single_single, F16.Glue.geometricForm_single_single, he]
          refine ⟨hEform, ?_⟩
          rintro _ ⟨w, i, rfl⟩
          induction w using A.toCoxeterSystem.simple_induction_left with
          | one =>
            rw [F16.Glue.geometricRepresentation_one_apply, show E (simpleRoot i) = simpleRoot (e' i) from hE i 1]
            exact F16.Glue.simpleRoot_mem_roots D.toCoxeterSystem _
          | mul_simple_left w j ih =>
            rw [F16.Glue.geometricRepresentation_mul_apply,
              F16.Glue.geometricRepresentation_simple_apply A.toCoxeterSystem,
              map_sub, map_smul, ← hEform,
              show E (simpleRoot j) = simpleRoot (e' j) from hE j 1,
              ← F16.Glue.geometricRepresentation_simple_apply D.toCoxeterSystem (e' j)]
            exact F16.Glue.geometricRepresentation_mem_roots D.toCoxeterSystem _ ih
        have hZr (w : W) (s : LCDNE.SPerm (Fintype.card B))
            (hs : ∀ r, frame (rho cs w r) = LCDNE.act s (frame r)) :
            frame '' parabolicRoots cs w = LCDNE.Zr s := by
          change frame '' F73.rootsIn Q.cs (parabolicClosure Q.cs (w ^ 2)) = _
          rw [← hRP Q w]
          ext z
          obtain ⟨r, rfl⟩ := frame.surjective z
          rw [frame.injective.mem_set_image]
          change (r ∈ roots Q.cs ∧ (∀ t, (HXRF.grp Q w t = t ∨ HXRF.grp Q w t = -t) → HXRF.bf Q r t = 0)) ↔
            (frame r ∈ LCDNE.Roots (Fintype.card B) ∧
              ∀ t, (LCDNE.act s t = t ∨ LCDNE.act s t = -t) → LCDNE.dot (frame r) t = 0)
          have hr : r ∈ roots Q.cs ↔ frame r ∈ LCDNE.Roots (Fintype.card B) := by
            refine ⟨roots_forward hmodel, fun h => ?_⟩
            rcases signed_positive_or_negative h with h | h
            · exact ((positive_iff hn hmodel r).mpr h).1
            · rw [← map_neg] at h
              exact (F16.Glue.neg_mem_roots_iff Q.cs r).mp ((positive_iff hn hmodel (-r)).mpr h).1
          have hfix (t : V B) :
              (HXRF.grp Q w t = t ∨ HXRF.grp Q w t = -t) ↔
                (LCDNE.act s (frame t) = frame t ∨ LCDNE.act s (frame t) = -frame t) := by
            rw [← hs, ← map_neg, frame.injective.eq_iff, frame.injective.eq_iff]
            rfl
          refine and_congr hr ⟨fun ha t ht => ?_, fun ha t ht => ?_⟩
          · obtain ⟨b, rfl⟩ := frame.surjective t
            change dotProduct (frame r) (frame b) = 0
            rw [model_form hmodel, ha b ((hfix b).mpr ht), mul_zero]
          · have hh := ha (frame t) ((hfix t).mp ht)
            change dotProduct (frame r) (frame t) = 0 at hh
            rw [model_form hmodel] at hh
            linarith
        have chart (w a : W) (S : Set B) (h : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) a S)
            (s : LCDNE.SPerm (Fintype.card B)) (hs : ∀ r, frame (rho cs w r) = LCDNE.act s (frame r)) :
            ∃ E : roots (F13.restrictMatrix M S).toCoxeterSystem ≃ LCDNE.Zr s,
              ∀ r t : roots (F13.restrictMatrix M S).toCoxeterSystem,
              LCDNE.dot (E r).val (E t).val = 2 * CoxeterMatrix.geometricForm (F13.restrictMatrix M S) r.val t.val := by
          let F (r : V S) := frame (rho cs a (F13.Para.embed S r))
          have hi : Function.Injective F := frame.injective.comp
            ((F16.Glue.geometricRepresentation_apply_injective cs a).comp (F13.Para.embed_injective S))
          have hP : parabolicClosure cs (w ^ 2) = (parabolic cs S).map (MulAut.conj a).toMonoidHom := by
            ext t
            rw [h t, F73.RootApi.mem_map_conj]
          have hset : parabolicRoots cs w = rho cs a '' F73.rootsIn cs (parabolic cs S) := by
            ext r
            change r ∈ F73.rootsIn cs (parabolicClosure cs (w ^ 2)) ↔ _
            rw [hP, F73.RootApi.mem_rootsIn_map_conj]
            exact ⟨fun hr => ⟨_, hr, F16.Glue.geometricRepresentation_apply_inv_apply cs a r⟩,
              fun ⟨t, ht, he⟩ => by rw [← he, F16.Glue.geometricRepresentation_inv_apply_apply]; exact ht⟩
          have hF : F '' roots (F13.restrictMatrix M S).toCoxeterSystem = LCDNE.Zr s := by
            rw [← hZr w s hs, hset, ← hStd S]
            simp only [Set.image_image, Function.comp_def, F]
          let E : roots (F13.restrictMatrix M S).toCoxeterSystem ≃ LCDNE.Zr s :=
            Equiv.ofBijective (fun r => ⟨F r, by rw [← hF]; exact ⟨r, r.property, rfl⟩⟩)
              ⟨fun r t hh => Subtype.ext (hi (congrArg Subtype.val hh)), fun z => by
                obtain ⟨r, hr, hh⟩ := hF.ge z.property
                exact ⟨⟨r, hr⟩, Subtype.ext hh⟩⟩
          refine ⟨E, fun r t => ?_⟩
          change dotProduct (frame (rho cs a (F13.Para.embed S r.val)))
            (frame (rho cs a (F13.Para.embed S t.val))) = _
          rw [model_form hmodel, HXRF.bf, F16.Glue.geometricForm_geometricRepresentation]
          exact congrArg (fun value : ℝ => 2 * value) (F13.Para.form_embed M S r.val t.val)
        let A := F13.restrictMatrix M I
        let B' := F13.restrictMatrix M J
        let E : V I ≃ₗ[ℝ] V J := Finsupp.domLCongr e
        have hE := hRel A B' e hmat
        have hE' := hRel B' A e.symm (fun i j => by
          change M i.val j.val = M (e.symm i).val (e.symm j).val
          simpa only [e.apply_symm_apply] using (hmat (e.symm i) (e.symm j)).symm)
        let Eroot : roots A.toCoxeterSystem ≃ roots B'.toCoxeterSystem :=
          Equiv.ofBijective (fun r => ⟨E r, hE.2 r r.property⟩)
            ⟨fun _ _ hh => Subtype.ext (E.injective (congrArg Subtype.val hh)), fun t => by
              have ht := hE'.2 t t.property
              exact ⟨⟨E.symm t, ht⟩, Subtype.ext (E.apply_symm_apply _)⟩⟩
        obtain ⟨Eu, hEu⟩ := chart u x I hx su hu
        obtain ⟨Ev, hEv⟩ := chart v y J hy sv hv
        let eZ := Eu.symm.trans (Eroot.trans Ev)
        have hType : P4P34R.SameType su sv := by
          refine ⟨eZ, fun a b => ?_⟩
          obtain ⟨a, rfl⟩ := Eu.surjective a
          obtain ⟨b, rfl⟩ := Eu.surjective b
          change LCDNE.dot (Ev (Eroot (Eu.symm (Eu a)))).val (Ev (Eroot (Eu.symm (Eu b)))).val = _
          rw [Eu.symm_apply_apply, Eu.symm_apply_apply, hEu, hEv]
          rw [show CoxeterMatrix.geometricForm B' (Eroot a).val (Eroot b).val =
            CoxeterMatrix.geometricForm A a.val b.val from hE.1 _ _]
        have hb (w : W) (s : LCDNE.SPerm (Fintype.card B))
            (hs : ∀ r, frame (rho cs w r) = LCDNE.act s (frame r)) :
            P4P34R.kappa s = (valuationBit cs w : ℤ) := by
          obtain ⟨he, hz⟩ := hDet w s hs
          let d := (P4P34.DdetW s).toNat
          have hcast : (d : ℤ) = P4P34.DdetW s := Int.toNat_of_nonneg hz.le
          have hfloor : Nat.floor (movingDet cs w) = d := by
            rw [← he, ← hcast, Int.cast_natCast, Nat.floor_natCast]
          have hval : padicValInt 2 (P4P34.DdetW s) = padicValNat 2 d := by
            rw [← hcast, padicValInt.of_nat]
          rw [P4P34R.kappa, valuationBit, hfloor, hval, Int.natCast_mod]
          rfl
        have hbss := (P4P34R.unitProof_P4P34R.2.2.1 _ su sv hn hsu hsv hType) (by rw [hb u su hu, hb v sv hv, hbit])
        have hbU := SG5BR.unitProof_SG5BR _ hn Q frame hmodel u su hu
        have hbV := SG5BR.unitProof_SG5BR _ hn Q frame hmodel v sv hv
        change P4P34R.bD su = P4P34R.bD sv at hbss
        rw [hOb Q u] at hbU
        rw [hOb Q v] at hbV
        have hob : obstruction cs u = obstruction cs v := hbU.trans (hbss.trans hbV.symm)
        exact ⟨hob, fun F => by rw [hd u, hd v, hp, hob]⟩
    · have hTop : F1.dim (cpf Q.cs Q.chi) = topDegree B := P4THIVLat.cpfDim Q
      let X := cpf cs χ
      let a := topDegree B
      let H := LinearMap.ker (F1.bd X a (a - 1))
      have hAbove : IsEmpty (F1.faces X (a + 1)) := by
        refine ⟨fun ⟨f, hf⟩ => ?_⟩
        obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hf
        have hh : f.card ≤ X.sup Finset.card := Finset.le_sup hm
        change ((X.sup Finset.card : ℕ) : ℤ) - 1 = a at hTop
        omega
      have hz : F1.bd X (a + 1) a = 0 := by
        apply LinearMap.ext
        intro v
        have hv : v = 0 := Subsingleton.elim _ _
        simp [hv]
      let bounds := (LinearMap.range (F1.bd X (a + 1) a)).comap (LinearMap.ker (F1.bd X a (a - 1))).subtype
      have hb : bounds = ⊥ := by simp [bounds, hz, Submodule.comap_bot]
      let q : F1.homology X a ≃ₗ[ℤ] H := bounds.quotEquivOfEqBot hb
      have hq (v : H) : q (Submodule.Quotient.mk v) = v := rfl
      have hexists (w : W) (F : Refl) : ∃ T, IsInduced X (Tmap χ F w) a T := by
        let A : Module.End ℤ H := (chainAction X (Tmap χ F w) a).restrict (by
          intro z hz
          apply LinearMap.mem_ker.mpr
          change F1.bd X a (a - 1) (P4THIV.pushC X a (Tmap χ F w) z) = 0
          exact (HXP4THIVAux.boundary_pushC Q F w a (a - 1) z).trans (by rw [LinearMap.mem_ker.mp hz, map_zero]))
        refine ⟨q.symm.conj A, fun z => ⟨A z, rfl, q.injective ?_⟩⟩
        change q (q.symm (A (q (Submodule.Quotient.mk z)))) = q (Submodule.Quotient.mk (A z))
        rw [q.apply_symm_apply, hq, hq]
      have hTrace (w : W) (F : Refl) (T : Module.End ℤ (topHomology cs χ))
          (hT : IsInduced X (Tmap χ F w) a T) : twistedTrace χ F T =
            (-1 : ℤ) ^ (nonrealPairs cs w + obstruction cs w) * sphereCount cs χ F w := by
        let A : Module.End ℤ H := q.conj T
        have hA (z : H) : (A z).val = P4THIV.pushC X a (Tmap χ F w) z.val := by
          obtain ⟨z', hz', he⟩ := hT z
          have hs : q.symm z = Submodule.Quotient.mk z := q.injective (by rw [q.apply_symm_apply, hq])
          change (q (T (q.symm z))).val = _
          rw [hs, he, hq]
          exact hz'
        let k := Fintype.card B - 1
        have hk : Fintype.card Q.B = k + 1 := by
          change Fintype.card B = k + 1
          dsimp [k]
          omega
        have hka : (k : ℤ) = a := by dsimp [k, a, topDegree]; omega
        have hr := HXP4THIVAux.cycle_trace Q F w k hk
        rw [hka] at hr
        have ht := hr A hA
        rw [show LinearMap.trace ℤ H A = LinearMap.trace ℤ (F1.homology X a) T from LinearMap.trace_conj' T q,
          ← hNF] at ht
        change (_ : ℚ) = (if Even (a - F1.dim (Kfw cs χ F w)) then 1 else -1) * _ at ht
        have hsign : (if Even (a - F1.dim (Kfw cs χ F w)) then (1 : ℚ) else -1) =
            (paritySign (a - F1.dim (Kfw cs χ F w)) : ℚ) := by
          unfold paritySign
          by_cases hh : Even (a - F1.dim (Kfw cs χ F w)) <;> simp [← hEven, hh]
        rw [hsign] at ht
        have he : LinearMap.trace ℤ (F1.homology X a) T =
            paritySign (a - F1.dim (Kfw cs χ F w)) * sphereCount cs χ F w := by exact_mod_cast ht
        apply twist_sign_from_euler cs χ F w T _ (hd w F)
        unfold sphereCount at he
        rw [← mul_assoc, ← paritySign_add, show paritySign (a - F1.dim (Kfw cs χ F w) + F1.dim (Kfw cs χ F w)) =
          paritySign a from congrArg _ (sub_add_cancel _ _)] at he
        change paritySign a * LinearMap.trace ℤ (F1.homology X a) T = _
        rw [he, ← mul_assoc, paritySign_sq, one_mul]
      refine ⟨?_, ?_, ?_⟩
      · intro w F
        obtain ⟨T, hT⟩ := hexists w F
        have htrace := hTrace w F T hT
        have hnonneg : 0 ≤ sphereCount cs χ F w := by
          have h := SG3N.unitProof_SG3N.2 Q F w
          rw [← hNF] at h
          exact_mod_cast h
        refine ⟨T, hT, htrace, hnonneg, obstruction_binary cs w, ?_, ?_, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := P4DJZ.unitProof_P4DJZ.2.1 Q F w
          rw [← hNF] at hm
          have hker : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1) =
              fixed cs (w ^ 2) := by simp only [fixed, pow_two, Q]
          rw [hker] at hm
          change (sphereCount cs χ F w : ℚ) -
            (((χ.order + 1) ^ realFixedRank cs w : ℕ) : ℚ) = 2 * (m : ℚ) at hm
          have he : sphereCount cs χ F w - ((χ.order : ℤ) + 1) ^ realFixedRank cs w = 2 * m := by
            exact_mod_cast hm
          exact Int.modEq_iff_dvd.mpr ⟨-m, by
            change ((χ.order : ℤ) + 1) ^ realFixedRank cs w - sphereCount cs χ F w = _
            omega⟩
        · intro hh
          have hpos := (P4DJZ.unitProof_P4DJZ.2.2.2 Q F w hh).2
          rw [← hNF] at hpos
          have hN : 0 < sphereCount cs χ F w := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hpos)
          let p := nonrealPairs cs w + obstruction cs w
          change twistedTrace χ F T ≠ 0 ∧ Int.sign (twistedTrace χ F T) = (-1 : ℤ) ^ p
          rw [htrace]
          change (-1 : ℤ) ^ p * sphereCount cs χ F w ≠ 0 ∧ _
          have hsp (t : ℤ) (ht : 0 < t) : t.sign = 1 := by
            cases t with
            | ofNat n => cases n <;> simp [Int.sign] at *
            | negSucc n => omega
          have hsn (t : ℤ) (ht : t < 0) : t.sign = -1 := by
            cases t with
            | ofNat n => exact (not_lt_of_ge (Int.natCast_nonneg n) ht).elim
            | negSucc n => rfl
          by_cases hp : Even p
          · rw [neg_one_pow_eq_ite, if_pos hp, one_mul]
            exact ⟨hN.ne', hsp _ hN⟩
          · rw [neg_one_pow_eq_ite, if_neg hp, neg_one_mul]
            exact ⟨by omega, hsn _ (by omega)⟩
        · intro hodd hnone
          have ho := (P4DJZ.unitProof_P4DJZ.2.2.1 Q F w).2.1 (Nat.not_even_iff_odd.mpr hodd) (by
            intro μ v hv
            have hv' := (Module.End.mem_eigenspace_iff.mpr (show rho cs w v = μ • v from hv))
            rwa [hnone μ, Submodule.mem_bot] at hv')
          rw [← hNF] at ho
          exact_mod_cast ho.1
        · intro hodd hex
          have hx : ∃ (μ : ℝ) (v : V B), v ≠ 0 ∧ rho cs w v = μ • v := by
            simp only [NoRealEigenvalue, not_forall] at hex
            obtain ⟨μ, hμ⟩ := hex
            obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
            exact ⟨μ, v, hn, Module.End.mem_eigenspace_iff.mp hv⟩
          obtain ⟨m, hm⟩ := (P4DJZ.unitProof_P4DJZ.2.2.1 Q F w).2.2 (Nat.not_even_iff_odd.mpr hodd) hx
          rw [← hNF] at hm
          have hm' : sphereCount cs χ F w = 2 * m := by exact_mod_cast hm
          exact ⟨m, by omega⟩
      · intro k hk hodd ⟨labels, hlabels⟩ F
        have hdih : P4P47.IsOddDihedral Q k := by
          refine ⟨(Fintype.card_congr labels).trans (Fintype.card_fin _), hk, hodd, fun i j hne => ?_⟩
          change M i j = k
          simpa [labels.injective.ne hne] using hlabels i j
        have ht := P4P47.unitProof_P4P47 Q k hdih F
        refine ⟨?_, ?_, ?_⟩
        · have he := (hNF 1 F).trans ht.1
          exact_mod_cast he
        · intro w hw
          have he := (hNF w F).trans (ht.2.1 w hw)
          exact_mod_cast he
        · intro w hw ⟨r, hr⟩
          have hc : Function.Injective χ.colour := by
            intro i j hij
            by_contra hne
            have htwo := F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hne hij
            have he := hdih.2.2.2 i j hne
            change M i j = k at he
            omega
          have hCard : Fintype.card B = 2 := hdih.1
          have hsurj : Function.Surjective χ.colour := (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨hc, by simp [hCard]⟩ |>.2
          have hprod (b : Bool) : ∃ i, χ.prod b = cs.simple i := by
            obtain ⟨i, hi⟩ := hsurj b
            refine ⟨i, ?_⟩
            have he : Finset.univ.filter (fun j => χ.colour j = b) = {i} := by
              ext j
              simp [← hi, hc.eq_iff]
            unfold Bicolouring.prod
            simp only [he, Finset.noncommProd_singleton]
          obtain ⟨i, hi⟩ := hprod true
          obtain ⟨j, hj⟩ := hprod false
          have heven : ∀ t : ℕ, Even (cs.length ((cs.simple i * cs.simple j) ^ t)) := by
            intro t
            induction t with
            | zero => simp
            | succ t ih =>
              rw [Nat.even_iff] at ih ⊢
              rw [pow_succ, cs.length_mul_mod_two, Nat.add_mod, ih, cs.length_mul_mod_two,
                cs.length_simple, cs.length_simple]
          have hrot : Even (cs.length w) := by rw [hr, hi, hj]; exact heven r
          have he := (hNF w F).trans (ht.2.2.1 w hw hrot)
          exact_mod_cast he
      · dsimp only [TypeAConclusions]
        intro labels hlabels
        let n := Fintype.card B
        let AdjSwap (i : Fin n) := Equiv.swap i.castSucc i.succ
        have hReindex : M.reindex labels = CoxeterMatrix.A n := by
          ext i j
          rw [CoxeterMatrix.reindex_apply, hlabels, labels.apply_symm_apply, labels.apply_symm_apply]
          change aLabel i j = if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2
          simp only [aLabel, or_comm]
        have hA {N : CoxeterMatrix (Fin n)} (he : N = CoxeterMatrix.A n) :
            ∃ p : N.Group ≃* Equiv.Perm (Fin (n + 1)), ∀ i, p (N.simple i) = AdjSwap i := by
          subst N
          let M₀ := CoxeterMatrix.A n
          let cs₀ := M₀.toCoxeterSystem
          let L := HXP4DMEXAux.pathMap n
          let perm := @HXP4DMEXAux.permute (n + 1)
          have hs (i : Fin n) (x : V (Fin n)) : L (rho cs₀ (cs₀.simple i) x) = perm (AdjSwap i) (L x) := by
            rw [HXP4DMEXAux.transportedSimple cs₀ L (HXP4DMEXAux.extendGram L (fun i j => by
              simpa [L, HXP4DMEXAux.pathMap_simple] using HXP4DMEXAux.pathGram i j))]
            simpa [L, AdjSwap, perm, HXP4DMEXAux.pathMap_simple, HXP4DMEXAux.pathRoot] using
              HXP4DMEXAux.reflectDifference i.castSucc i.succ (HXP4DMEXAux.castSucc_ne_succ i) (L x)
          have hex (w : M₀.Group) : ∃ p, ∀ x, L (rho cs₀ w x) = perm p (L x) := by
            induction w using cs₀.simple_induction_left with
            | one => exact ⟨1, fun x => by simp [perm]⟩
            | mul_simple_left w i ih =>
              obtain ⟨p, hp⟩ := ih
              exact ⟨AdjSwap i * p, fun x => by rw [F16.Glue.geometricRepresentation_mul_apply, hs, hp]; rfl⟩
          let p (w : M₀.Group) := (hex w).choose
          have hp (w : M₀.Group) : ∀ x, L (rho cs₀ w x) = perm (p w) (L x) := (hex w).choose_spec
          have unique (w : M₀.Group) (u : Equiv.Perm (Fin (n + 1)))
              (hu : ∀ x, L (rho cs₀ w x) = perm u (L x)) : p w = u :=
            HXP4DMEXAux.permute_path_faithful (by change 1 ≤ Fintype.card B; omega)
              (fun x => (hp w x).symm.trans (hu x))
          let f : M₀.Group →* Equiv.Perm (Fin (n + 1)) :=
            { toFun := p
              map_one' := unique 1 1 (fun x => by simp [perm])
              map_mul' := fun u v => unique (u * v) (p u * p v) (fun x => by
                rw [F16.Glue.geometricRepresentation_mul_apply, hp u, hp v]; rfl) }
          have hf (i : Fin n) : f (cs₀.simple i) = AdjSwap i := unique _ _ (hs i)
          have hinj : Function.Injective f := by
            intro u v huv
            apply F16.Glue.geometricRepresentation_injective cs₀
            apply LinearMap.ext
            intro x
            apply HXP4DMEXAux.pathMap_injective n
            exact (hp u x).trans ((congrArg (fun u => perm u (L x)) huv).trans (hp v x).symm)
          have hsurj : Function.Surjective f := by
            apply MonoidHom.mrange_eq_top.mp
            apply top_unique
            rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
            rintro _ ⟨i, rfl⟩
            exact ⟨cs₀.simple i, hf i⟩
          exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩
        obtain ⟨p, hp⟩ := hA hReindex
        let ψ := cs.mulEquiv.trans ((M.reindexGroupEquiv labels).symm.trans p)
        have hψ (i : B) : ψ (cs.simple i) = AdjSwap (labels i) := by
          change p ((M.reindexGroupEquiv labels).symm (cs.mulEquiv (cs.simple i))) = _
          rw [show cs.mulEquiv (cs.simple i) = M.simple i from cs.mulEquiv.apply_symm_apply _,
            CoxeterMatrix.reindexGroupEquiv_symm_apply_simple, hp]
        have hs : SG4BR.IsSymModel Q (n + 1) ψ := by
          intro i
          change (ψ (cs.simple i)).IsSwap
          rw [hψ]
          exact ⟨_, _, HXP4DMEXAux.castSucc_ne_succ (labels i), rfl⟩
        have hr := SG4BR.unitProof_SG4BR (n + 1) (by dsimp [n]; omega) Q ψ hs
        refine ⟨ψ, hψ, fun w F T hT => ?_⟩
        rw [hTrace w F T hT]
        have hb0 := (SG1.unitProof_SG1 Q F w).2.2.2 hr.2
        rw [hOb Q w] at hb0
        change obstruction cs w = 0 at hb0
        rw [hb0, add_zero]
        have he := hr.1 (ψ w)
        rw [ψ.symm_apply_apply] at he
        have hn' := hnonreal w
        have hEven' := (SG1.unitProof_SG1 Q F w).1.1
        have hq : 2 * nonrealPairs cs w + 2 * SG4BR.le (ψ w) + SG4BR.lo (ψ w) = n + 1 := by
          rcases hEven' with ⟨m, hm⟩
          omega
        unfold typeASign
        change _ = (-1 : ℤ) ^ (SG4BR.le (ψ w) + (n + 1 - SG4BR.lo (ψ w)) / 2) * _
        have hExp : SG4BR.le (ψ w) + (n + 1 - SG4BR.lo (ψ w)) / 2 =
            nonrealPairs cs w + 2 * SG4BR.le (ψ w) := by omega
        rw [hExp, pow_add, pow_mul]
        norm_num
    · intro w hw F
      let X := cpf cs χ
      let a := topDegree B
      let s := signCharacter χ F
      let L := (χ.order + 1) ^ Fintype.card B
      have hDim : F1.dim (cpf Q.cs Q.chi) = a := P4THIVLat.cpfDim Q
      have hsign : C62PIVg.sgnF Q F = s := by cases F <;> rfl
      have hraw := C62PIVg.paperIV_5_2_sign Q F w (by simpa only [pow_two] using hw)
      rw [hDim, hsign] at hraw
      obtain ⟨hstab, N, c, hN, hL, ⟨e, he⟩, ⟨et, het⟩⟩ := hraw
      have hNint : (N : ℤ) = sphereCount cs χ F w := by
        exact_mod_cast hN.trans (hNF w F).symm
      have hn : (sphereCount cs χ F w).toNat = N := by rw [← hNint, Int.toNat_natCast]
      change N + 2 * c = L at hL
      have hc : (L - N) / 2 = c := by omega
      dsimp only
      change ∃ T : Module.End ℤ (F1.homology X a), _
      rw [hn, show (χ.order + 1) ^ Fintype.card B = L from rfl, hc]
      let H := LinearMap.ker (F1.bd X a (a - 1))
      let A : Module.End ℤ H := (chainAction X (Tmap χ F w) a).restrict hstab
      have hA (z : H) : e (A z) = ((fun i => s * (e z).1 i), (fun j => ((e z).2 j).swap)) :=
        he z (hstab z.1 z.2)
      have hAt (z : H) : et (s • A z) = ((et z).1, fun j => ((et z).2 j).swap) :=
        het z (hstab z.1 z.2)
      have hs : s * s = 1 := by unfold s signCharacter; rw [← mul_pow]; simp
      have hAA (z : H) : A (A z) = z := by
        apply e.injective
        rw [hA]
        simp only [hA, ← mul_assoc, hs, one_mul, Prod.swap_swap]
      have hAbove : IsEmpty (F1.faces X (a + 1)) := by
        refine ⟨fun ⟨f, hf⟩ => ?_⟩
        obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hf
        have hh : f.card ≤ X.sup Finset.card := Finset.le_sup hm
        change ((X.sup Finset.card : ℕ) : ℤ) - 1 = a at hDim
        omega
      have hz : F1.bd X (a + 1) a = 0 := by
        apply LinearMap.ext
        intro v
        have hv : v = 0 := Subsingleton.elim _ _
        simp [hv]
      let bounds := (LinearMap.range (F1.bd X (a + 1) a)).comap (LinearMap.ker (F1.bd X a (a - 1))).subtype
      have hb : bounds = ⊥ := by simp [bounds, hz, Submodule.comap_bot]
      let q : F1.homology X a ≃ₗ[ℤ] H := bounds.quotEquivOfEqBot hb
      have hq (v : H) : q (Submodule.Quotient.mk v) = v := rfl
      let T : Module.End ℤ (F1.homology X a) := q.symm.toLinearMap.comp (A.comp q.toLinearMap)
      have hT (v : F1.homology X a) : q (T v) = A (q v) := q.apply_symm_apply _
      refine ⟨T, ?_, ?_, hNint, hL.symm, ?_, ?_⟩
      · intro z
        refine ⟨A z, rfl, q.injective ?_⟩
        rw [hT, hq, hq]
      · apply LinearMap.ext
        intro z
        apply q.injective
        change q (T (T z)) = q z
        rw [hT, hT, hAA]
      · let pack : ((Fin N → ℤ) × (Fin c → ℤ × ℤ)) ≃ₗ[ℤ] Lattice N c :=
          { toFun := fun p i => match i with
              | .inl j => p.1 j
              | .inr (j, false) => (p.2 j).1
              | .inr (j, true) => (p.2 j).2
            invFun := fun p => ((fun j => p (.inl j)), (fun j => (p (.inr (j, false)), p (.inr (j, true)))))
            left_inv := fun _ => rfl
            right_inv := fun p => funext (fun | .inl _ | .inr (_, false) | .inr (_, true) => rfl)
            map_add' := fun _ _ => funext (fun | .inl _ | .inr (_, false) | .inr (_, true) => rfl)
            map_smul' := fun _ _ => funext (fun | .inl _ | .inr (_, false) | .inr (_, true) => rfl) }
        refine ⟨q.trans (et.trans pack), fun v => ?_⟩
        change pack (et (q (s • T v))) = latticeAction 1 N c (pack (et (q v)))
        rw [map_smul, hT, hAt]
        funext i
        rcases i with j | ⟨j, b⟩
        · simp [latticeAction, pack]
        · cases b <;> rfl
      · have hSign : s = 1 ∨ s = -1 := by
          change (-1 : ℤ) ^ (colourClass χ (otherSide F)).card = 1 ∨
            (-1 : ℤ) ^ (colourClass χ (otherSide F)).card = -1
          rw [neg_one_pow_eq_ite]
          split <;> simp
        have hRank := HXP4RK2Aux.finrank_baseChange_sub_id_of_swap_pairs T (q.trans e)
          (fun v => by change e (q (T v)) = _; rw [hT]; exact hA (q v)) hSign
        change Module.finrank (ZMod 2) (LinearMap.range ((T - 1).baseChange (ZMod 2))) = c at hRank
        rw [hRank, ← hNint, ← hL]
        push_cast
        ring
  · obtain ⟨M5, hM5⟩ := HXP4DMEXAux.existsDMatrix 5
    have hM : ∀ i j, M5 i j = dLabel i j := fun i j => (hM5 i j).trans (hLabel i j).symm
    let cs := M5.toCoxeterSystem
    obtain ⟨frame, _, hsimple, hact⟩ := hDframe cs (Equiv.refl _) (by norm_num) hM
    have inst : Finite M5.Group := by
      let _ := HXP4DMEXAux.signedPermutationFinite 5
      let f (w : M5.Group) := (hact w).choose
      apply Finite.of_injective f
      intro u v h
      apply F16.Glue.geometricRepresentation_injective cs
      apply LinearMap.ext
      intro z
      apply frame.injective
      exact ((hact u).choose_spec.2 z).trans ((congrArg (fun p => LCDNE.act p (frame z)) h).trans
        ((hact v).choose_spec.2 z).symm)
    let col (i : Fin 5) : Bool := decide (i.val = 0 ∨ i.val = 2)
    have hc : ∀ (i j : Fin 5), i ≠ j → col i = col j → dLabel i j = 2 := by decide
    have hconn : (F16.coxeterGraph M5).Connected := by
      have h01 : (F16.coxeterGraph M5).Adj 0 1 := coxeterGraph_adj_of_label_three ((hM 0 1).trans (by decide))
      have h12 : (F16.coxeterGraph M5).Adj 1 2 := coxeterGraph_adj_of_label_three ((hM 1 2).trans (by decide))
      have h23 : (F16.coxeterGraph M5).Adj 2 3 := coxeterGraph_adj_of_label_three ((hM 2 3).trans (by decide))
      have h24 : (F16.coxeterGraph M5).Adj 2 4 := coxeterGraph_adj_of_label_three ((hM 2 4).trans (by decide))
      have h0 (j : Fin 5) : (F16.coxeterGraph M5).Reachable 0 j := by
        fin_cases j
        · rfl
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
        · exact h01.reachable.trans (h12.reachable.trans h24.reachable)
      exact { preconnected := fun i j => (h0 i).symm.trans (h0 j), nonempty := inferInstance }
    let Q : F18.CoxFactor :=
      { B := Fin 5, M := M5, G := M5.Group, instFinite := inst, cs := cs,
        chi := HXP4DMEXAux.colourFromMatrix cs col (fun i j h he => (hM i j).trans (hc i j h he)),
        irr := ⟨inferInstance, hconn⟩ }
    have hd : SG5BR.IsDModel Q 5 frame := ⟨hsimple, hact⟩
    have hW := P4D5P.unitProof_P4D5P
    obtain ⟨u, hu⟩ := realizes_signed (by norm_num : 4 ≤ 5) hd P4D5P.V1 hW.1
    obtain ⟨v, hv⟩ := realizes_signed (by norm_num : 4 ≤ 5) hd P4D5P.V2 hW.2.1
    obtain ⟨_, hu0, hv1⟩ := hW.2.2.2.2.2.2 Q frame hd u v hu hv
    have hUV (z : V (Fin 5)) :
        (rho cs u z = z ∨ rho cs u z = -z) ↔ (rho cs v z = z ∨ rho cs v z = -z) := by
      exact (HXP4D5PAux.coxSide Q frame u P4D5P.V1 hu z).trans
        ((HXP4D5PAux.eig1 (frame z)).trans ((HXP4D5PAux.eig2 (frame z)).symm.trans
          (HXP4D5PAux.coxSide Q frame v P4D5P.V2 hv z).symm))
    have hf (w : M5.Group) : fixed cs (w ^ 2) =
        Submodule.span ℝ {z | rho cs w z = z ∨ rho cs w z = -z} := by
      rw [fixed, show rho cs (w ^ 2) = (rho cs w) ^ 2 from
        map_pow (F16.CoxeterSystem.geometricRepresentation cs) w 2, ker_sq_sub_one]
      have he : {z | rho cs w z = z ∨ rho cs w z = -z} =
          ((rho cs w).eigenspace 1 : Set (V (Fin 5))) ∪ ((rho cs w).eigenspace (-1) : Set (V (Fin 5))) := by
        ext z
        simp [Module.End.mem_eigenspace_iff]
      rw [he, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
    have hfix : fixed cs (u ^ 2) = fixed cs (v ^ 2) := by
      rw [hf, hf, show {z | rho cs u z = z ∨ rho cs u z = -z} =
        {z | rho cs v z = z ∨ rho cs v z = -z} from Set.ext hUV]
    have hP : parabolicClosure cs (u ^ 2) = parabolicClosure cs (v ^ 2) := by
      rw [parabolicClosure_eq_fixer, parabolicClosure_eq_fixer, hfix]
    obtain ⟨x, I, hx⟩ := (F73.Fix.fixer_conj_parabolic cs (fixed cs (u ^ 2))).1
    have hp : ParabolicPresentation cs (parabolicClosure cs (u ^ 2)) x I := by
      intro z
      rw [parabolicClosure_eq_fixer, hx, F73.RootApi.mem_map_conj]
    refine ⟨M5, hM, inst, u, v, ⟨x, x, I, I, Equiv.refl _, hp, hP ▸ hp, fun _ _ => rfl⟩, ?_⟩
    rw [hOb Q u] at hu0
    rw [hOb Q v] at hv1
    change obstruction Q.cs u ≠ obstruction Q.cs v
    rw [hu0, hv1]
    decide
  · refine ⟨?_, ?_⟩
    · intro α _ X g hX hg hg2 a z L N hfixed hL hN
      have hmap (s : Finset α) : s.map g.toEmbedding = s.image g := Finset.map_eq_image _ _
      let gi : LLLATL.SimplicialInvolution X :=
        { perm := g
          twice := fun x => by
            have h := congrArg (fun p : Equiv.Perm α => p x) hg2
            simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
          preserves := fun s hs => by rw [hmap]; exact hg s hs }
      have hfix : P4P51NI.fixedSub gi = X.filter (fun s => s.image g = s) := by
        ext s
        simp only [P4P51NI.fixedSub, Finset.mem_filter]
        exact and_congr_right fun hs => ⟨fun hv =>
          (Finset.image_congr hv).trans Finset.image_id, hfixed s hs⟩
      obtain ⟨⟨eL⟩, hL⟩ := hL
      have hFree : Module.Free ℤ (F1.homology X a) := Module.Free.of_equiv eL.symm
      have hFinite : Module.Finite ℤ (F1.homology X a) :=
        Module.Finite.of_surjective eL.symm.toLinearMap eL.symm.surjective
      rcases hfix.symm ▸ hN with ⟨hN, hZ⟩
      have hrank : Module.finrank ℤ (F1.homology X a) = L :=
        eL.finrank_eq.trans (by simp [Module.finrank_fintype_fun_eq_card])
      have hmodel := P4P51NI.unitProof_P4P51NI X gi a z N hX
        (fun s hs h => hfixed s hs ((hmap s).symm.trans h)) hL hFree hFinite hZ hN
      rw [hrank] at hmodel
      obtain ⟨e, he⟩ := hmodel
      let c := (L - N) / 2
      let pack : ((Fin N → ℤ) × ((Fin c → ℤ) × (Fin c → ℤ))) ≃ₗ[ℤ] Lattice N c :=
        { toFun := fun p i => match i with
            | .inl j => p.1 j
            | .inr (j, false) => p.2.1 j
            | .inr (j, true) => p.2.2 j
          invFun := fun p => ((fun j => p (.inl j)), ((fun j => p (.inr (j, false))),
            (fun j => p (.inr (j, true)))))
          left_inv := fun _ => rfl
          right_inv := fun p => funext (fun | .inl _ | .inr (_, false) | .inr (_, true) => rfl)
          map_add' := fun _ _ => funext (fun | .inl _ | .inr (_, false) | .inr (_, true) => rfl)
          map_smul' := fun _ _ => funext (fun | .inl _ | .inr (_, false) | .inr (_, true) => rfl) }
      refine ⟨(LLLATL.homologyAction gi a).act, ?_, ?_, ⟨e.trans pack, ?_⟩⟩
      · intro v
        refine ⟨LLLATL.cycleAction gi a v, ?_, rfl⟩
        funext t
        let s := LLLATL.facePerm gi a t
        have hst : s.val.image g = t.val := by
          rw [← hmap]
          exact congrArg Subtype.val (LLLATL.facePerm_twice gi a t)
        have hone (u : F1.faces X a) (h : u.val.image g = t.val) : u = s := by
          apply Subtype.ext
          apply Finset.map_injective g.toEmbedding
          exact (hmap u.val).trans (h.trans hst.symm) |>.trans (hmap s.val).symm
        have horient : LLLATL.orientation gi s.val =
            (-1 : ℤ) ^ ((s.val ×ˢ s.val).filter
              (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card := by
          unfold LLLATL.orientation
          rw [← Finset.prod_product']
          simp [LLLATL.inversionFactor, gi, Finset.prod_ite]
        change LLLATL.orientation gi t.val * v.val s =
          ∑ u : F1.faces X a, (if u.val.image g = t.val then
            (-1 : ℤ) ^ ((u.val ×ˢ u.val).filter
              (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card else 0) * v.val u
        rw [Finset.sum_eq_single s]
        · rw [if_pos hst, ← horient]
          rw [show s.val = t.val.map gi.perm.toEmbedding from rfl, LLLATL.orientation_map]
        · intro u _ hu
          simp [show ¬ u.val.image g = t.val from fun h => hu (hone u h)]
        · simp
      · have hr := (e.trans pack).finrank_eq
        simpa [hrank, Lattice, Module.finrank_fintype_fun_eq_card, Nat.mul_comm] using hr
      · intro v
        change pack (e ((LLLATL.homologyAction gi a).act v)) = _
        rw [he]
        have hpar := hEven (a - z)
        funext i
        rcases i with j | ⟨j, b⟩
        · by_cases h : Even (a - z) <;>
            simp [LLLATL.productAction, LLLATL.signedCopies, pack, latticeAction, paritySign, ← hpar, h]
        · cases b <;> rfl
    · intro α _ X g c hc hg
      exact fixes_faces_of_fixed_chain X g c hc hg

end

end PaperIV
