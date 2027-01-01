/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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
namespace B3Deletion
open F1 LinearMap

section Comparison
variable {R A C D : Type*} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- The quotient maps out of a common source have the same fibers. -/
theorem quotientComparison (f : A →ₗ[R] C) (g : A →ₗ[R] D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (P : Submodule R C) (Q : Submodule R D) (h : ∀ x, f x ∈ P ↔ g x ∈ Q) :
    Nonempty ((C ⧸ P) ≃ₗ[R] (D ⧸ Q)) := by
  let u := P.mkQ.comp f
  let v := Q.mkQ.comp g
  have huv : ker u = ker v := by
    ext x
    simp only [mem_ker, u, v, comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact h x
  exact ⟨(u.quotKerEquivOfSurjective (P.mkQ_surjective.comp hf)).symm.trans
    ((Submodule.quotEquivOfEq _ _ huv).trans
      (v.quotKerEquivOfSurjective (Q.mkQ_surjective.comp hg)))⟩

end Comparison

variable {V : Type*} [LinearOrder V] [Fintype V]
variable {X B : Finset (Finset V)} {p : ℤ}

abbrev supported (X : Finset (Finset V)) (p : ℤ) := supp X ⊓ gradeC V p
abbrev cycles (X : Finset (Finset V)) (p : ℤ) := supported X p ⊓ ker gbd

/-- Extension by zero identifies oriented cycles with supported cycles. -/
theorem coordinateBridge (hX : IsComplex X) (p : ℤ) :
    Nonempty (ker (bd X p (p - 1)) ≃ₗ[ℤ] cycles X p) := by
  let f := (Bridge.extZ X p).comp (ker (bd X p (p - 1))).subtype
  have hp : p = p - 1 + 1 := by omega
  have h : ∀ x, f x ∈ cycles X p := by
    intro x
    refine ⟨Bridge.extZ_mem X p x.val, mem_ker.mpr ?_⟩
    change gbd (Bridge.extZ X p x.val) = 0
    rw [← Bridge.extZ_bd X hX p (p - 1) hp, mem_ker.mp x.property, map_zero]
  refine ⟨LinearEquiv.ofBijective (f.codRestrict _ h) ⟨?_, ?_⟩⟩
  · intro x y he
    exact Subtype.ext (Bridge.extZ_injective X p (congrArg Subtype.val he))
  · intro y
    let c : Chains X p := fun t ↦ y.val t.val
    have hy : Bridge.extZ X p c = y.val := Bridge.extZ_surj y.property.1
    have hc : c ∈ ker (bd X p (p - 1)) := by
      apply mem_ker.mpr
      apply Bridge.extZ_injective X (p - 1)
      rw [Bridge.extZ_bd X hX p (p - 1) hp, hy, mem_ker.mp y.property.2, map_zero]
    exact ⟨⟨c, hc⟩, Subtype.ext hy⟩

def readings (X B : Finset (Finset V)) (p : ℤ) : supported X p →ₗ[ℤ] (B → ℤ) :=
  LinearMap.pi fun b ↦ (LinearMap.proj b.val).comp (supported X p).subtype

def readCycles (X B : Finset (Finset V)) (p : ℤ) : cycles X p →ₗ[ℤ] (B → ℤ) :=
  LinearMap.pi fun b ↦ (LinearMap.proj b.val).comp (cycles X p).subtype

theorem eval_apply (z : cycles X p) (b : B) : readCycles X B p z b = z.val b.val :=
  rfl

omit [Fintype V] [LinearOrder V] in
theorem card_le_of_dim (hd : dim X ≤ p) {s : Finset V} (hs : s ∈ X) :
    (s.card : ℤ) ≤ p + 1 := by
  have := Finset.le_sup (f := Finset.card) hs
  unfold dim at hd
  omega

omit [Fintype V] in
theorem deleteComplex (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hB : B ⊆ faces X p) : IsComplex (X \ B) := by
  refine ⟨Finset.mem_sdiff.mpr ⟨hX.1, ?_⟩, ?_⟩
  · intro hb
    have := ((Bridge.mem_faces' _ _ _).mp (hB hb)).2
    simp only [Finset.card_empty] at this
    omega
  · intro s hs t hts
    obtain ⟨hsX, hsB⟩ := Finset.mem_sdiff.mp hs
    refine Finset.mem_sdiff.mpr ⟨hX.2 _ hsX _ hts, ?_⟩
    intro htB
    have ht := ((Bridge.mem_faces' _ _ _).mp (hB htB)).2
    have hs' := card_le_of_dim hd hsX
    have he : t = s := Finset.eq_of_subset_of_card_le hts (by omega)
    exact hsB (he ▸ htB)

omit [Fintype V] in
theorem chain_same (hB : B ⊆ faces X p) {n : ℤ} (hn : n ≠ p) :
    supported (X \ B) n = supported X n := by
  have he : faces (X \ B) n = faces X n := by
    ext s
    rw [Bridge.mem_faces', Bridge.mem_faces', Finset.mem_sdiff]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
    intro hs
    have := ((Bridge.mem_faces' _ _ _).mp (hB hs)).2
    omega
  ext x
  rw [supported, supported, Bridge.mem_suppGrade, Bridge.mem_suppGrade, he]

omit [Fintype V] in
theorem chain_top (hd : dim X ≤ p) :
    supported X (p + 1) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  funext s
  apply (Bridge.mem_suppGrade X (p + 1) x).mp hx
  intro hs
  obtain ⟨hsX, hs'⟩ := (Bridge.mem_faces' _ _ _).mp hs
  have := card_le_of_dim hd hsX
  omega

omit [Fintype V] in
theorem supported_delete_iff (x : Finset V → ℤ) :
    x ∈ supported (X \ B) p ↔ x ∈ supported X p ∧ ∀ b : B, x b.val = 0 := by
  simp only [supported, Submodule.mem_inf, Bridge.mem_supp_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨h, hg⟩
    exact ⟨⟨fun s hs ↦ h s (fun h' ↦ hs h'.1), hg⟩,
      fun b ↦ h b.val (fun h' ↦ h'.2 b.property)⟩
  · rintro ⟨⟨h, hg⟩, hz⟩
    refine ⟨fun s hs ↦ ?_, hg⟩
    by_cases hb : s ∈ B
    · exact hz ⟨s, hb⟩
    · exact h s (fun h' ↦ hs ⟨h', hb⟩)

omit [Fintype V] in
theorem readings_surjective (hB : B ⊆ faces X p) :
    Function.Surjective (readings X B p) := by
  intro y
  let x : Finset V → ℤ := fun s ↦ if hs : s ∈ B then y ⟨s, hs⟩ else 0
  have hx : x ∈ supported X p := by
    apply (Bridge.mem_suppGrade _ _ _).mpr
    intro s hs
    exact dite_eq_right (fun h ↦ hs (hB h))
  refine ⟨⟨x, hx⟩, ?_⟩
  funext b
  change x b.val = y b
  simp [x, b.property]

theorem topHomology (hX : IsComplex X) (h : supported X (p + 1) = ⊥) :
    Nonempty (homology X p ≃ₗ[ℤ] cycles X p) := by
  obtain ⟨e⟩ := Bridge.homology_equiv X p hX
  refine ⟨e.trans (Submodule.quotEquivOfEqBot _ ?_)⟩
  change ((supported X (p + 1)).map gbd).comap (cycles X p).subtype = ⊥
  rw [h, Submodule.map_bot, Submodule.comap_bot, Submodule.ker_subtype]

theorem deletedTop (hY : IsComplex (X \ B)) (hd : dim X ≤ p)
    (hB : B ⊆ faces X p) :
    Nonempty (homology (X \ B) p ≃ₗ[ℤ] ker (readCycles X B p)) := by
  obtain ⟨e⟩ := topHomology hY ((chain_same hB (show p + 1 ≠ p by omega)).trans
    (chain_top hd))
  have h : cycles (X \ B) p ≤ cycles X p := by
    intro x hx
    exact ⟨((supported_delete_iff _).mp hx.1).1, hx.2⟩
  let i := Submodule.inclusion h
  have hi : ∀ x, i x ∈ ker (readCycles X B p) := by
    intro x
    exact mem_ker.mpr (funext ((supported_delete_iff _).mp x.property.1).2)
  refine ⟨e.trans (LinearEquiv.ofBijective (i.codRestrict _ hi) ⟨?_, ?_⟩)⟩
  · intro x y he
    exact Subtype.ext (congrArg (fun z : ker (readCycles X B p) ↦ z.val.val) he)
  · intro z
    have hz := mem_ker.mp z.property
    exact ⟨⟨z.val.val, (supported_delete_iff _).mpr
      ⟨z.val.property.1, fun b ↦ congrFun hz b⟩, z.val.property.2⟩, rfl⟩

theorem deletedBelow (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) {n : ℤ} (hn : n < p - 1) :
    Nonempty (homology (X \ B) n ≃ₗ[ℤ] homology X n) := by
  obtain ⟨e⟩ := Bridge.homology_equiv X n hX
  obtain ⟨f⟩ := Bridge.homology_equiv (X \ B) n hY
  suffices h : Nonempty (GH gbd (gradeC V) (supp (X \ B)) n ≃ₗ[ℤ]
      GH gbd (gradeC V) (supp X) n) by
    exact h.elim fun g ↦ ⟨f.trans (g.trans e.symm)⟩
  unfold GH
  have h1 := chain_same hB (show n ≠ p by omega)
  have h2 := chain_same hB (show n + 1 ≠ p by omega)
  unfold supported at h1 h2
  rw [h1, h2]
  exact ⟨LinearEquiv.refl _ _⟩

def boundaryToCycles (hX : IsComplex X) (p : ℤ) :
    supported X p →ₗ[ℤ] cycles X (p - 1) :=
  (gbd.comp (supported X p).subtype).codRestrict _ fun c ↦
    ⟨⟨Chain.gbd_supp X hX c.val c.property.1,
      Chain.gbd_grade (p - 1) c.val (by rw [sub_add_cancel]; exact c.property.2)⟩,
      mem_ker.mpr (Chain.gbd_gbd c.val)⟩

theorem boundary_onto (hX : IsComplex X) (hv : Subsingleton (homology X (p - 1))) :
    Function.Surjective (boundaryToCycles hX p) := by
  intro z
  obtain ⟨x, hx, he⟩ := (Bridge.vanish_iff X (p - 1) hX).mp hv
    z.val z.property.1 (mem_ker.mp z.property.2)
  rw [sub_add_cancel] at hx
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem deletedNext (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1))) :
    Nonempty (homology (X \ B) (p - 1) ≃ₗ[ℤ] ((B → ℤ) ⧸ range (readCycles X B p))) := by
  obtain ⟨e⟩ := Bridge.homology_equiv (X \ B) (p - 1) hY
  suffices h : Nonempty (GH gbd (gradeC V) (supp (X \ B)) (p - 1) ≃ₗ[ℤ]
      ((B → ℤ) ⧸ range (readCycles X B p))) by
    exact h.elim fun f ↦ ⟨e.trans f⟩
  have h1 := chain_same hB (show p - 1 ≠ p by omega)
  unfold supported at h1
  unfold GH
  rw [sub_add_cancel, h1]
  apply quotientComparison (boundaryToCycles hX p) (readings X B p)
    (boundary_onto hX hv) (readings_surjective hB)
  intro x
  change gbd x.val ∈ (supported (X \ B) p).map gbd ↔ _
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨hyX, hyB⟩ := (supported_delete_iff _).mp hy
    have hz : x.val - y ∈ cycles X p :=
      ⟨(supported X p).sub_mem x.property hyX, mem_ker.mpr (by rw [map_sub, he, sub_self])⟩
    refine ⟨⟨_, hz⟩, ?_⟩
    funext b
    change x.val b.val - y b.val = x.val b.val
    rw [hyB b, sub_zero]
  · rintro ⟨z, he⟩
    refine ⟨x.val - z.val, (supported_delete_iff _).mpr
      ⟨(supported X p).sub_mem x.property z.property.1, ?_⟩, ?_⟩
    · intro b
      exact sub_eq_zero.mpr (congrFun he b).symm
    · rw [map_sub, mem_ker.mp z.property.2, sub_zero]

/-- Integral deletion for arbitrary sets of top faces, including p = 0. -/
theorem deletion (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1))) :
    IsComplex (X \ B) ∧
    Nonempty (homology (X \ B) p ≃ₗ[ℤ] ker (readCycles X B p)) ∧
    Nonempty (homology (X \ B) (p - 1) ≃ₗ[ℤ] ((B → ℤ) ⧸ range (readCycles X B p))) ∧
    ∀ n : ℤ, n < p - 1 → Nonempty (homology (X \ B) n ≃ₗ[ℤ] homology X n) := by
  have hY := deleteComplex hX hd hp hB
  exact ⟨hY, deletedTop hY hd hB, deletedNext hX hY hB hv,
    fun _ hn ↦ deletedBelow hX hY hB hn⟩

end B3Deletion
end

noncomputable section
namespace B3Deletion
open LinearMap Module
open scoped TensorProduct

section Diagonal
variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem diagonalCokernel {ι : Type*} [Finite ι] (f : M →ₗ[R] N)
    (b : Basis ι R M) (c : Basis ι R N) (d : ι → R) (h : ∀ i, f (b i) = d i • c i) :
    Nonempty ((N ⧸ range f) ≃ₗ[R] (Dual R M ⧸ range f.dualMap)) := by
  classical
  let e := c.equiv b.dualBasis (Equiv.refl _)
  let a := b.equiv c.dualBasis (Equiv.refl _)
  have he : e.toLinearMap.comp f = f.dualMap.comp a.toLinearMap := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    simp only [comp_apply, LinearEquiv.coe_coe, h, map_smul, e, a, Basis.equiv_apply,
      Equiv.refl_apply, LinearMap.smul_apply, Basis.dualBasis_apply_self, dualMap_apply]
    by_cases hij : j = i
    · subst j
      simp
    · simp [hij]
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  rw [← range_comp, he, range_comp_of_range_eq_top _ (range_eq_top.mpr a.surjective)]

theorem dualCokernel [IsDomain R] [IsPrincipalIdealRing R] [Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (hr : finrank R M = finrank R N) :
    Nonempty ((N ⧸ range f) ≃ₗ[R] (Dual R M ⧸ range f.dualMap)) := by
  have hr' : finrank R (range f) = finrank R N := (finrank_range_of_inj hf).trans hr
  obtain ⟨c, d, b, hd⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq (Free.chooseBasis R N) hr'
  let a := LinearEquiv.ofInjective f hf
  refine diagonalCokernel f (b.map a.symm) c d ?_
  intro i
  rw [Basis.map_apply]
  exact (congrArg Subtype.val (a.apply_symm_apply (b i))).trans (hd i)

end Diagonal

section Lattices
variable {M N ι : Type*} [AddCommGroup M]
  [AddCommGroup N] [Fintype ι]

/-- This uses the original family, without rescaling or reindexing. -/
def rationalBasis (v : ι → M) : Prop :=
  ∃ b : Basis ι ℚ (ℚ ⊗[ℤ] M), ∀ i, b i = (1 : ℚ) ⊗ₜ[ℤ] v i

def evaluations (f : M →ₗ[ℤ] (ι → ℤ)) (i : ι) : Dual ℤ M :=
  (LinearMap.proj i).comp f

abbrev evaluationSpan (f : M →ₗ[ℤ] (ι → ℤ)) :=
  Submodule.span ℤ (Set.range (evaluations f))

omit [Fintype ι] in
theorem evaluations_apply (f : M →ₗ[ℤ] (ι → ℤ)) (i : ι) (x : M) :
    evaluations f i x = f x i := rfl

theorem evaluationSpan_eq (f : M →ₗ[ℤ] (ι → ℤ)) :
    evaluationSpan f = range f.dualMap := by
  classical
  let b := (Pi.basisFun ℤ ι).dualBasis
  have hb : evaluations f = f.dualMap ∘ b := by
    funext i
    apply LinearMap.ext
    intro x
    rw [evaluations_apply, Function.comp_apply, dualMap_apply]
    exact (Basis.dualBasis_apply (Pi.basisFun ℤ ι) i (f x) |>.trans
      (Pi.basisFun_repr _ _ _ _)).symm
  unfold evaluationSpan
  rw [hb, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]

variable [Free ℤ M] [Module.Finite ℤ M]

theorem rationalBasis_iff (v : ι → M) :
    rationalBasis v ↔ Fintype.card ι = finrank ℤ M ∧
      Finite (M ⧸ Submodule.span ℤ (Set.range v)) := by
  let w : ι → ℚ ⊗[ℤ] M := fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i
  rw [Submodule.finiteQuotient_iff (Submodule.span ℤ (Set.range v))]
  constructor
  · rintro ⟨b, hb⟩
    have he : (b : ι → ℚ ⊗[ℤ] M) = w := funext hb
    have hi : LinearIndependent ℚ w := he ▸ b.linearIndependent
    have hz : LinearIndependent ℤ v :=
      LinearIndependent.of_comp (TensorProduct.mk ℤ ℚ M 1) (hi.restrict_scalars' ℤ)
    have hc : Fintype.card ι = finrank ℤ M :=
      (Module.finrank_eq_card_basis b).symm.trans Module.finrank_baseChange
    exact ⟨hc, (finrank_span_eq_card hz).trans hc⟩
  · rintro ⟨hc, hr⟩
    have hz : LinearIndependent ℤ v :=
      linearIndependent_iff_card_eq_finrank_span.mpr (hc.trans hr.symm)
    have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
    have hi : LinearIndependent ℚ w := Module.Flat.linearIndependent_one_tmul hz
    have hc' : Fintype.card ι = finrank ℚ (ℚ ⊗[ℤ] M) :=
      hc.trans Module.finrank_baseChange.symm
    exact ⟨basisOfLinearIndependentOfCardEqFinrank' w hi hc',
      fun i ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' w hi hc') i⟩

omit [Module.Finite ℤ M] in
/-- The universal annihilator of the dual cokernel clears denominators. -/
theorem injective_of_finite_dual (f : M →ₗ[ℤ] N)
    (h : Finite (Dual ℤ M ⧸ range f.dualMap)) : Function.Injective f := by
  let Q := range f.dualMap
  let n := Nat.card (Dual ℤ M ⧸ Q)
  have hn : (n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨0⟩, h⟩)
  intro x y hxy
  apply (Free.chooseBasis ℤ M).eval_injective
  apply LinearMap.ext
  intro u
  have hu : (n : ℤ) • u ∈ Q := by
    simpa using! AddSubgroup.nsmul_index_mem Q.toAddSubgroup u
  obtain ⟨w, hw⟩ := hu
  have hs : ((n : ℤ) • u) x = ((n : ℤ) • u) y := by
    rw [← hw, dualMap_apply, dualMap_apply, hxy]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hs
  exact mul_left_cancel₀ hn hs

theorem finiteTarget (f : M →ₗ[ℤ] (ι → ℤ)) :
    rationalBasis (evaluations f) ↔
      Function.Injective f ∧ Finite ((ι → ℤ) ⧸ range f) := by
  rw [rationalBasis_iff]
  change (Fintype.card ι = finrank ℤ (M →ₗ[ℤ] ℤ) ∧ Finite (Dual ℤ M ⧸ evaluationSpan f)) ↔ _
  rw [evaluationSpan_eq, Module.finrank_linearMap_self, Submodule.finiteQuotient_iff (range f)]
  constructor
  · rintro ⟨hc, hq⟩
    have hi := injective_of_finite_dual f hq
    exact ⟨hi, (finrank_range_of_inj hi).trans
      (hc.symm.trans (Module.finrank_fintype_fun_eq_card ℤ).symm)⟩
  · rintro ⟨hi, hr⟩
    have he := (finrank_range_of_inj hi).symm.trans hr
    obtain ⟨e⟩ := dualCokernel f hi he
    have := (Submodule.finiteQuotient_iff (range f)).mpr hr
    exact ⟨(Module.finrank_fintype_fun_eq_card ℤ).symm.trans he.symm,
      Finite.of_equiv _ e.toEquiv⟩

theorem evaluationCokernel (f : M →ₗ[ℤ] (ι → ℤ))
    (hb : rationalBasis (evaluations f)) :
    Nonempty (((ι → ℤ) ⧸ range f) ≃ₗ[ℤ] (Dual ℤ M ⧸ evaluationSpan f)) := by
  obtain ⟨hi, hq⟩ := (finiteTarget f).mp hb
  have he := (finrank_range_of_inj hi).symm.trans ((Submodule.finiteQuotient_iff _).mp hq)
  rw [evaluationSpan_eq]
  exact dualCokernel f hi he

end Lattices

open F1
variable {V : Type*} [LinearOrder V] [Fintype V]
variable {X B : Finset (Finset V)} {p : ℤ}

theorem facet_eval (b : B) (z : cycles X p) :
    evaluations (readCycles X B p) b z = z.val b.val := rfl

theorem deletionCriterion (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1))) :
    rationalBasis (evaluations (readCycles X B p)) ↔
      Subsingleton (homology (X \ B) p) ∧ Finite (homology (X \ B) (p - 1)) := by
  obtain ⟨_, ⟨u⟩, ⟨v⟩, _⟩ := deletion hX hd hp hB hv
  rw [finiteTarget, u.toEquiv.subsingleton_congr, Submodule.subsingleton_iff_eq_bot,
    ker_eq_bot]
  exact and_congr_right fun _ ↦ ⟨fun _ ↦ Finite.of_equiv _ v.symm.toEquiv,
    fun _ ↦ Finite.of_equiv _ v.toEquiv⟩

theorem deletionCount (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1)))
    (ht : Subsingleton (homology (X \ B) p)) (hq : Finite (homology (X \ B) (p - 1))) :
    B.card = finrank ℤ (homology X p) := by
  have hb := (deletionCriterion hX hd hp hB hv).mpr ⟨ht, hq⟩
  have hc := ((rationalBasis_iff _).mp hb).1
  obtain ⟨e⟩ := topHomology hX (chain_top hd)
  rw [e.finrank_eq]
  change Fintype.card B = finrank ℤ (cycles X p →ₗ[ℤ] ℤ) at hc
  rwa [Fintype.card_coe, Module.finrank_linearMap_self] at hc

/-- The basis case of Lemma 3.1, with a finite quotient and unchanged lower groups. -/
theorem deletionByBasis (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1)))
    (hb : rationalBasis (evaluations (readCycles X B p))) :
    Subsingleton (homology (X \ B) p) ∧
    Finite (homology (X \ B) (p - 1)) ∧
    Nonempty (homology (X \ B) (p - 1) ≃ₗ[ℤ]
      (Dual ℤ (cycles X p) ⧸ evaluationSpan (readCycles X B p))) ∧
    ∀ n : ℤ, n < p - 1 → Nonempty (homology (X \ B) n ≃ₗ[ℤ] homology X n) := by
  obtain ⟨ht, hq⟩ := (deletionCriterion hX hd hp hB hv).mp hb
  obtain ⟨_, _, ⟨e⟩, hl⟩ := deletion hX hd hp hB hv
  obtain ⟨d⟩ := evaluationCokernel _ hb
  exact ⟨ht, hq, ⟨e.trans d⟩, hl⟩

end B3Deletion
end

noncomputable section
namespace B3Deletion
open LinearMap Module

def integer : ℤ →ₗ[ℤ] ℚ := (Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap
def modOne : ℚ →ₗ[ℤ] AddCircle (1 : ℚ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

theorem integer_injective : Function.Injective integer := by
  change Function.Injective (fun z : ℤ ↦ (z : ℚ))
  exact Int.cast_injective

theorem modOne_surjective : Function.Surjective modOne :=
  QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))

theorem modOne_zero_iff (z : ℚ) : modOne z = 0 ↔ z ∈ range integer := by
  change ((z : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ ∃ n : ℤ, (n : ℚ) = z
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]

theorem modOne_integer (z : ℤ) : modOne (integer z) = 0 :=
  (modOne_zero_iff _).mpr ⟨z, rfl⟩

section Pairing
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

theorem integralFactor (g : N →ₗ[ℤ] ℚ) (h : ∀ y, modOne (g y) = 0) :
    ∃ w : Dual ℤ N, ∀ y, integer (w y) = g y := by
  let e := LinearEquiv.ofInjective integer integer_injective
  let g' := g.codRestrict (range integer) fun y ↦ (modOne_zero_iff _).mp (h y)
  exact ⟨e.symm.toLinearMap.comp g', fun y ↦
    congrArg Subtype.val (e.apply_symm_apply (g' y))⟩

variable (f : M →ₗ[ℤ] N) (hf : Function.Injective f)

theorem multipleInRange (y : N) : (Nat.card (N ⧸ range f) : ℤ) • y ∈ range f := by
  simpa using! AddSubgroup.nsmul_index_mem (range f).toAddSubgroup y

def clearDenominator : N →ₗ[ℤ] M :=
  (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    ((LinearMap.lsmul ℤ N (Nat.card (N ⧸ range f) : ℤ)).codRestrict _ (multipleInRange f))

theorem clearDenominator_spec (y : N) :
    f (clearDenominator f hf y) = (Nat.card (N ⧸ range f) : ℤ) • y := by
  let e := LinearEquiv.ofInjective f hf
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, multipleInRange f y⟩)

theorem clearDenominator_image (x : M) :
    clearDenominator f hf (f x) = (Nat.card (N ⧸ range f) : ℤ) • x := by
  apply hf
  rw [clearDenominator_spec, map_smul]

def extendFunctional : Dual ℤ M →ₗ[ℤ] (N →ₗ[ℤ] ℚ) where
  toFun u := (Nat.card (N ⧸ range f) : ℚ)⁻¹ •
    (integer.comp (u.comp (clearDenominator f hf)))
  map_add' u v := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, comp_apply, map_add, smul_add]
  map_smul' r u := by
    apply LinearMap.ext
    intro y
    simp only [RingHom.id_apply, LinearMap.smul_apply, comp_apply, map_smul]
    rw [smul_comm]

variable (hq : Finite (N ⧸ range f))

include hq in
theorem denominator_ne : (Nat.card (N ⧸ range f) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨0⟩, hq⟩)

include hq in
theorem extendFunctional_image (u : Dual ℤ M) (x : M) :
    extendFunctional f hf u (f x) = integer (u x) := by
  change (Nat.card (N ⧸ range f) : ℚ)⁻¹ • integer (u (clearDenominator f hf (f x))) = _
  rw [clearDenominator_image, map_smul, map_smul, zsmul_eq_mul, Int.cast_natCast,
    smul_eq_mul, inv_mul_cancel_left₀ (denominator_ne f hq)]

include hq in
theorem extendFunctional_unique (u : Dual ℤ M) (g : N →ₗ[ℤ] ℚ)
    (hg : ∀ x, g (f x) = integer (u x)) : extendFunctional f hf u = g := by
  apply LinearMap.ext
  intro y
  have he := (extendFunctional_image f hf hq u (clearDenominator f hf y)).trans
    (hg (clearDenominator f hf y)).symm
  rw [clearDenominator_spec, map_smul, map_smul, zsmul_eq_mul, zsmul_eq_mul,
    Int.cast_natCast] at he
  exact mul_left_cancel₀ (denominator_ne f hq) he

def toCharacter : Dual ℤ M →ₗ[ℤ] ((N ⧸ range f) →ₗ[ℤ] AddCircle (1 : ℚ)) where
  toFun u := (range f).liftQ (modOne.comp (extendFunctional f hf u)) <| by
    rintro _ ⟨x, rfl⟩
    rw [mem_ker, comp_apply, extendFunctional_image f hf hq, modOne_integer]
  map_add' u v := by
    apply Submodule.quot_hom_ext
    intro y
    change modOne (extendFunctional f hf (u + v) y) =
      modOne (extendFunctional f hf u y) + modOne (extendFunctional f hf v y)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' r u := by
    apply Submodule.quot_hom_ext
    intro y
    change modOne (extendFunctional f hf (r • u) y) =
      r • modOne (extendFunctional f hf u y)
    rw [map_smul, LinearMap.smul_apply, map_smul]

theorem toCharacter_apply (u : Dual ℤ M) (y : N) :
    toCharacter f hf hq u ((range f).mkQ y) = modOne (extendFunctional f hf u y) :=
  rfl

theorem character_kernel :
    ker (toCharacter f hf hq) = range f.dualMap := by
  ext u
  rw [mem_ker]
  constructor
  · intro hu
    have hg : ∀ y, modOne (extendFunctional f hf u y) = 0 := by
      intro y
      rw [← toCharacter_apply f hf hq, hu, LinearMap.zero_apply]
    obtain ⟨w, hw⟩ := integralFactor _ hg
    refine ⟨w, ?_⟩
    apply LinearMap.ext
    intro x
    apply integer_injective
    rw [dualMap_apply, hw, extendFunctional_image f hf hq]
  · rintro ⟨w, rfl⟩
    have he := extendFunctional_unique f hf hq (f.dualMap w) (integer.comp w)
      (fun _ ↦ rfl)
    apply Submodule.quot_hom_ext
    intro y
    change modOne (extendFunctional f hf (f.dualMap w) y) = 0
    rw [he, comp_apply, modOne_integer]

variable [Projective ℤ N]

theorem character_onto : Function.Surjective (toCharacter f hf hq) := by
  intro χ
  obtain ⟨g, hg⟩ := Module.projective_lifting_property modOne
    (χ.comp (range f).mkQ) modOne_surjective
  have hi : ∀ x, modOne ((g.comp f) x) = 0 := by
    intro x
    change (modOne.comp g) (f x) = 0
    rw [hg, comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (range f)).mpr
      (show f x ∈ range f from ⟨x, rfl⟩), map_zero]
  obtain ⟨u, hu⟩ := integralFactor _ hi
  refine ⟨u, ?_⟩
  have he := extendFunctional_unique f hf hq u g (fun x ↦ (hu x).symm)
  apply Submodule.quot_hom_ext
  intro y
  change modOne (extendFunctional f hf u y) = χ ((range f).mkQ y)
  rw [he]
  exact LinearMap.congr_fun hg y

def characterEquiv : (Dual ℤ M ⧸ range f.dualMap) ≃ₗ[ℤ]
    ((N ⧸ range f) →ₗ[ℤ] AddCircle (1 : ℚ)) :=
  (Submodule.quotEquivOfEq _ _ (character_kernel f hf hq).symm).trans
    ((toCharacter f hf hq).quotKerEquivOfSurjective (character_onto f hf hq))

/-- The formula holds for every representative and every denominator. -/
theorem character_formula (u : Dual ℤ M) (y : N) (x : M) (d : ℤ)
    (hd : d ≠ 0) (hx : f x = d • y) :
    characterEquiv f hf hq ((range f.dualMap).mkQ u) ((range f).mkQ y) =
      modOne ((u x : ℚ) / d) := by
  change modOne (extendFunctional f hf u y) = _
  congr 1
  apply (eq_div_iff (Int.cast_ne_zero.mpr hd)).mpr
  have he := extendFunctional_image f hf hq u x
  rw [hx, map_smul, zsmul_eq_mul, mul_comm] at he
  exact he

theorem separates_right (v : N ⧸ range f)
    (h : ∀ u, characterEquiv f hf hq u v = 0) : v = 0 := by
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  let g : (N ⧸ range f) →ₗ[ℤ] AddCircle (1 : ℚ) :=
    (show (N ⧸ range f) →+ AddCircle (1 : ℚ) from c).toIntLinearMap
  obtain ⟨u, hu⟩ := (characterEquiv f hf hq).surjective g
  exact (LinearMap.congr_fun hu v).symm.trans (h u)

end Pairing

open F1
variable {V : Type*} [LinearOrder V] [Fintype V]
variable {X B : Finset (Finset V)} {p : ℤ}

theorem deletionCharacter (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1)))
    (hb : rationalBasis (evaluations (readCycles X B p))) :
    Nonempty ((Dual ℤ (cycles X p) ⧸ evaluationSpan (readCycles X B p)) ≃ₗ[ℤ]
      (homology (X \ B) (p - 1) →ₗ[ℤ] AddCircle (1 : ℚ))) := by
  obtain ⟨hi, hq⟩ := (finiteTarget _).mp hb
  obtain ⟨_, _, ⟨e⟩, _⟩ := deletion hX hd hp hB hv
  rw [evaluationSpan_eq]
  exact ⟨(characterEquiv _ hi hq).trans (e.symm.arrowCongr (LinearEquiv.refl ℤ _))⟩

end B3Deletion
end

noncomputable section
namespace B3Deletion
open Module LinearMap

section Completion
variable {M N ι κ : Type*} [AddCommGroup M] [AddCommGroup N]
  (π : M →ₗ[ℤ] N) (v : ι → M) (b : Basis κ ℤ (ker π))

def completed : ι ⊕ κ → M :=
  Sum.elim v ((ker π).subtype ∘ b)

theorem span_completed :
    Submodule.span ℤ (Set.range (completed π v b)) =
      (Submodule.span ℤ (Set.range (π ∘ v))).comap π := by
  have h : Set.range (completed π v b) =
      Set.range v ∪ Set.range ((ker π).subtype ∘ b) := by
    ext x
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  rw [h, Submodule.span_union, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_subtype_top, Set.range_comp, ← Submodule.map_span, Submodule.comap_map_eq]

theorem quotient_completed (hπ : Function.Surjective π) :
    Nonempty ((M ⧸ Submodule.span ℤ (Set.range (completed π v b))) ≃ₗ[ℤ]
      (N ⧸ Submodule.span ℤ (Set.range (π ∘ v)))) := by
  apply quotientComparison (LinearMap.id : M →ₗ[ℤ] M) π Function.surjective_id hπ
  intro x
  rw [span_completed]
  rfl

variable [Fintype ι] [Fintype κ] [Free ℤ M] [Module.Finite ℤ M]
  [Free ℤ N] [Module.Finite ℤ N]

theorem basis_completed (hπ : Function.Surjective π) :
    rationalBasis (completed π v b) ↔ rationalBasis (π ∘ v) := by
  obtain ⟨e⟩ := quotient_completed π v b hπ
  have hr := (ker π).finrank_quotient_add_finrank
  rw [(π.quotKerEquivOfSurjective hπ).finrank_eq, Module.finrank_eq_card_basis b] at hr
  rw [rationalBasis_iff, rationalBasis_iff, Fintype.card_sum, ← hr, Nat.add_right_cancel_iff]
  exact and_congr_right fun _ ↦ ⟨fun _ ↦ Finite.of_equiv _ e.toEquiv,
    fun _ ↦ Finite.of_equiv _ e.symm.toEquiv⟩

end Completion

theorem rationalBasis_injective {M ι : Type*} [AddCommGroup M] {v : ι → M}
    (h : rationalBasis v) : Function.Injective v := by
  obtain ⟨b, hb⟩ := h
  intro i j he
  apply b.injective
  rw [hb, hb, he]

open F1
variable {V ι κ : Type*} [LinearOrder V] [Fintype V]
  {X : Finset (Finset V)} {p : ℤ}

def choiceFaces (s : ι → faces X p) (t : κ → faces X p) (i : ι ⊕ κ) : Finset V :=
  (Sum.elim s t i).val

variable [Fintype ι] [Fintype κ]

def selection (s : ι → faces X p) (t : κ → faces X p) : Finset (Finset V) :=
  Finset.univ.image (choiceFaces s t)

omit [Fintype V] in
theorem selection_subset (s : ι → faces X p) (t : κ → faces X p) :
    selection s t ⊆ faces X p := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact (Sum.elim s t i).property

theorem selection_range (s : ι → faces X p) (t : κ → faces X p) :
    Set.range (evaluations (readCycles X (selection s t) p)) =
      Set.range (evaluations (readCycles X (faces X p) p) ∘ Sum.elim s t) := by
  ext u
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    refine ⟨i, LinearMap.ext fun x ↦ ?_⟩
    change x.val (choiceFaces s t i) = x.val z
    rw [hi]
  · rintro ⟨i, rfl⟩
    exact ⟨⟨choiceFaces s t i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, rfl⟩

variable {N : Type*} [AddCommGroup N] [Free ℤ N] [Module.Finite ℤ N]

/-- The choice need not be known to be injective in advance. -/
theorem projectionDeletion (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hv : Subsingleton (homology X (p - 1)))
    (π : Dual ℤ (cycles X p) →ₗ[ℤ] N) (hπ : Function.Surjective π)
    (s : ι → faces X p) (t : κ → faces X p) (b : Basis κ ℤ (ker π))
    (ht : ∀ j, evaluations (readCycles X (faces X p) p) (t j) = (b j).val)
    (hs : rationalBasis (π ∘ (evaluations (readCycles X (faces X p) p) ∘ s))) :
    Function.Injective (choiceFaces s t) ∧
    (selection s t).card = Fintype.card ι + Fintype.card κ ∧
    rationalBasis (evaluations (readCycles X (selection s t) p)) ∧
    Subsingleton (homology (X \ selection s t) p) ∧
    Finite (homology (X \ selection s t) (p - 1)) ∧
    Nonempty (homology (X \ selection s t) (p - 1) ≃ₗ[ℤ]
      (N ⧸ Submodule.span ℤ (Set.range
        (π ∘ (evaluations (readCycles X (faces X p) p) ∘ s))))) ∧
    ∀ n : ℤ, n < p - 1 → Nonempty (homology (X \ selection s t) n ≃ₗ[ℤ] homology X n) := by
  let E := evaluations (readCycles X (faces X p) p)
  let v := E ∘ s
  have hcomp : E ∘ Sum.elim s t = completed π v b := by
    funext a
    cases a with
    | inl i => rfl
    | inr j => exact ht j
  have hc := (basis_completed π v b hπ).mpr hs
  have hi : Function.Injective (choiceFaces s t) := by
    intro i j he
    apply rationalBasis_injective hc
    rw [← hcomp]
    exact congrArg E (Subtype.ext he)
  have hcard : (selection s t).card = Fintype.card (ι ⊕ κ) := by
    unfold selection
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
  have hrange : Set.range (evaluations (readCycles X (selection s t) p)) =
      Set.range (completed π v b) := (selection_range s t).trans (congrArg Set.range hcomp)
  have hr : rationalBasis (evaluations (readCycles X (selection s t) p)) := by
    rw [rationalBasis_iff, hrange, Fintype.card_coe, hcard]
    exact (rationalBasis_iff _).mp hc
  obtain ⟨hz, hfin, ⟨e⟩, hlo⟩ :=
    deletionByBasis hX hd hp (selection_subset s t) hv hr
  obtain ⟨a⟩ := quotient_completed π v b hπ
  have hspan : evaluationSpan (readCycles X (selection s t) p) =
      Submodule.span ℤ (Set.range (completed π v b)) := congrArg (Submodule.span ℤ) hrange
  exact ⟨hi, hcard.trans Fintype.card_sum, hr, hz, hfin,
    ⟨e.trans ((Submodule.quotEquivOfEq _ _ hspan).trans a)⟩, hlo⟩

section Signed
variable {A I : Type*} [AddCommGroup A]

theorem span_signed {v w : I → A} (h : ∀ i, v i = w i ∨ v i = -w i) :
    Submodule.span ℤ (Set.range v) = Submodule.span ℤ (Set.range w) := by
  have aux : ∀ (x y : I → A), (∀ i, x i = y i ∨ x i = -y i) →
      Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range y) := by
    intro x y hxy
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hy : y i ∈ Submodule.span ℤ (Set.range y) := Submodule.subset_span ⟨i, rfl⟩
    rcases hxy i with he | he
    · rw [he]
      exact hy
    · rw [he]
      exact Submodule.neg_mem _ hy
  apply le_antisymm (aux v w h)
  apply aux w v
  intro i
  rcases h i with he | he
  · exact Or.inl he.symm
  · exact Or.inr (by rw [he, neg_neg])

theorem matrixColumnBasis [Fintype I] [DecidableEq I] (D : Matrix I I ℤ)
    (hd : D.det ≠ 0) (v : I → I → ℤ)
    (hs : ∀ i, v i = D.col i ∨ v i = -D.col i) :
    rationalBasis v ∧ Submodule.span ℤ (Set.range v) = range D.mulVecLin := by
  have he := (span_signed hs).trans D.range_mulVecLin.symm
  have hi : Function.Injective D.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hd
  refine ⟨?_, he⟩
  rw [rationalBasis_iff, he, Submodule.finiteQuotient_iff (range D.mulVecLin)]
  exact ⟨(Module.finrank_fintype_fun_eq_card ℤ).symm, finrank_range_of_inj hi⟩

end Signed

theorem vanishesAbove {Y : Finset (Finset V)} (hY : IsComplex Y) (h : Y ⊆ X)
    (hd : dim X ≤ p) {n : ℤ} (hn : p < n) : Subsingleton (homology Y n) := by
  apply (Bridge.vanish_iff Y n hY).mpr
  intro z hz _
  have he : z = 0 := by
    funext s
    apply (Bridge.mem_suppGrade _ _ _).mp hz
    intro hs
    obtain ⟨hsY, hs'⟩ := (Bridge.mem_faces' _ _ _).mp hs
    have := card_le_of_dim hd (h hsY)
    omega
  exact ⟨0, Submodule.zero_mem _, by rw [map_zero, he]⟩

/-- Integral completion for a selected square minor, relative to its geometric inputs. -/
theorem matrixDeletion [DecidableEq ι]
    (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hv : ∀ n : ℤ, n < p → Subsingleton (homology X n))
    (π : Dual ℤ (cycles X p) →ₗ[ℤ] (ι → ℤ)) (hπ : Function.Surjective π)
    (s : ι → faces X p) (t : κ → faces X p) (b : Basis κ ℤ (ker π))
    (ht : ∀ j, evaluations (readCycles X (faces X p) p) (t j) = (b j).val)
    (D : Matrix ι ι ℤ) (hD : D.det ≠ 0)
    (hs : ∀ i, π (evaluations (readCycles X (faces X p) p) (s i)) = D.col i ∨
      π (evaluations (readCycles X (faces X p) p) (s i)) = -D.col i) :
    IsComplex (X \ selection s t) ∧
    Function.Injective (choiceFaces s t) ∧
    (selection s t).card = Fintype.card ι + Fintype.card κ ∧
    Finite (homology (X \ selection s t) (p - 1)) ∧
    Nonempty (homology (X \ selection s t) (p - 1) ≃ₗ[ℤ] ((ι → ℤ) ⧸ range D.mulVecLin)) ∧
    ∀ n : ℤ, n ≠ p - 1 → Subsingleton (homology (X \ selection s t) n) := by
  obtain ⟨hr, he⟩ := matrixColumnBasis D hD
    (π ∘ (evaluations (readCycles X (faces X p) p) ∘ s)) hs
  obtain ⟨hi, hc, _, hz, hf, ⟨e⟩, hl⟩ :=
    projectionDeletion hX hd hp (hv (p - 1) (by omega)) π hπ s t b ht hr
  have hY := deleteComplex hX hd hp (selection_subset s t)
  refine ⟨hY, hi, hc, hf, ⟨e.trans (Submodule.quotEquivOfEq _ _ he)⟩, ?_⟩
  intro n hn
  rcases lt_trichotomy n p with hlt | rfl | hgt
  · obtain ⟨a⟩ := hl n (by omega)
    exact a.toEquiv.subsingleton_congr.mpr (hv n hlt)
  · exact hz
  · exact vanishesAbove hY Finset.sdiff_subset hd hgt

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open Module LinearMap F1
open scoped Classical

section Coordinates
variable {M J I : Type*} [AddCommGroup M] [Fintype J]
  (b : Basis J ℤ M) (r : I ↪ J)

abbrev OffRows (r : I ↪ J) := {j : J // j ∉ Set.range r}

def keepRows : M →ₗ[ℤ] (I → ℤ) :=
  LinearMap.pi fun i ↦ (LinearMap.proj (r i)).comp b.equivFun.toLinearMap

theorem keepRows_apply (x : M) (i : I) : keepRows b r x i = b.equivFun x (r i) := rfl

theorem keepRows_onto : Function.Surjective (keepRows b r) := by
  intro y
  refine ⟨b.equivFun.symm (Function.extend r y 0), funext fun i ↦ ?_⟩
  rw [keepRows_apply, LinearEquiv.apply_symm_apply, r.injective.extend_apply]

def remaining : ker (keepRows b r) →ₗ[ℤ] (OffRows r → ℤ) :=
  LinearMap.pi fun j ↦ ((LinearMap.proj j.val).comp b.equivFun.toLinearMap).comp
    (ker (keepRows b r)).subtype

theorem remaining_apply (x : ker (keepRows b r)) (j : OffRows r) :
    remaining b r x j = b.equivFun x.val j.val := rfl

theorem remaining_bijective : Function.Bijective (remaining b r) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply b.equivFun.injective
    funext j
    by_cases hj : j ∈ Set.range r
    · obtain ⟨i, rfl⟩ := hj
      exact (congrFun (mem_ker.mp x.property) i).trans (congrFun (mem_ker.mp y.property) i).symm
    · exact congrFun h ⟨j, hj⟩
  · intro y
    let v : J → ℤ := fun j ↦ if h : j ∈ Set.range r then 0 else y ⟨j, h⟩
    have hv : b.equivFun.symm v ∈ ker (keepRows b r) := by
      apply mem_ker.mpr
      funext i
      rw [keepRows_apply, LinearEquiv.apply_symm_apply]
      exact dite_eq_left (Set.mem_range_self i)
    refine ⟨⟨_, hv⟩, funext fun j ↦ ?_⟩
    change b.equivFun (b.equivFun.symm v) j.val = _
    rw [LinearEquiv.apply_symm_apply]
    exact dite_eq_right j.property

def remainingBasis : Basis (OffRows r) ℤ (ker (keepRows b r)) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective _ (remaining_bijective b r))

theorem remainingBasis_val (j : OffRows r) : (remainingBasis b r j).val = b j.val := by
  have h : b j.val ∈ ker (keepRows b r) := by
    apply mem_ker.mpr
    funext i
    have hne : j.val ≠ r i := fun he ↦ j.property ⟨i, he.symm⟩
    rw [keepRows_apply, Basis.equivFun_self, ite_eq_right hne]
    rfl
  let v : ker (keepRows b r) := ⟨_, h⟩
  suffices remainingBasis b r j = v from congrArg Subtype.val this
  apply (remainingBasis b r).equivFun.injective
  funext k
  rw [Basis.equivFun_self]
  unfold remainingBasis
  rw [Basis.equivFun_ofEquivFun]
  change _ = b.equivFun (b j.val) k.val
  rw [Basis.equivFun_self]
  simp [Subtype.ext_iff]

end Coordinates

variable {V J I R C : Type*} [LinearOrder V] [Fintype V] {X : Finset (Finset V)} {p : ℤ}

abbrev facetEval (X : Finset (Finset V)) (p : ℤ) :=
  evaluations (readCycles X (faces X p) p)

structure FacetBasis (X : Finset (Finset V)) (p : ℤ) (J : Type*) where
  face : J → faces X p
  basis : Basis J ℤ (Dual ℤ (cycles X p))
  basis_eq : ∀ j, basis j = facetEval X p (face j)

def offFaces (b : FacetBasis X p J) (r : I ↪ J) (j : OffRows r) : faces X p :=
  b.face j.val

variable [Fintype J]

def facetMatrix (b : FacetBasis X p J) (marked : R ↪ J) (f : C → faces X p)
    (neg : C → Bool) : Matrix R C ℤ :=
  Matrix.of fun r c ↦ if neg c then -b.basis.equivFun (facetEval X p (f c)) (marked r)
    else b.basis.equivFun (facetEval X p (f c)) (marked r)

variable [Fintype I] [DecidableEq I]

theorem rowsDeletion (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hv : ∀ n : ℤ, n < p → Subsingleton (homology X n))
    (b : FacetBasis X p J) (r : I ↪ J) (s : I → faces X p)
    (D : Matrix I I ℤ) (hD : D.det ≠ 0)
    (hs : ∀ i, keepRows b.basis r (facetEval X p (s i)) = D.col i ∨
      keepRows b.basis r (facetEval X p (s i)) = -D.col i) :
    let t := offFaces b r
    IsComplex (X \ selection s t) ∧
    Function.Injective (choiceFaces s t) ∧
    (selection s t).card = Fintype.card I + Fintype.card (OffRows r) ∧
    Finite (homology (X \ selection s t) (p - 1)) ∧
    Nonempty (homology (X \ selection s t) (p - 1) ≃ₗ[ℤ] ((I → ℤ) ⧸ range D.mulVecLin)) ∧
    ∀ n : ℤ, n ≠ p - 1 → Subsingleton (homology (X \ selection s t) n) := by
  apply matrixDeletion hX hd hp hv _ (keepRows_onto b.basis r) s (offFaces b r)
    (remainingBasis b.basis r) _ D hD hs
  intro j
  rw [remainingBasis_val, b.basis_eq]
  rfl

theorem minorDeletion (hX : IsComplex X) (hd : dim X ≤ p) (hp : 0 ≤ p)
    (hv : ∀ n : ℤ, n < p → Subsingleton (homology X n))
    (b : FacetBasis X p J) (marked : R ↪ J) (f : C → faces X p) (neg : C → Bool)
    (rows : I ↪ R) (cols : I ↪ C)
    (hD : ((facetMatrix b marked f neg).submatrix rows cols).det ≠ 0) :
    let D := (facetMatrix b marked f neg).submatrix rows cols
    let s := f ∘ cols
    let t := offFaces b (rows.trans marked)
    IsComplex (X \ selection s t) ∧
    Function.Injective (choiceFaces s t) ∧
    (selection s t).card = Fintype.card I + Fintype.card (OffRows (rows.trans marked)) ∧
    Finite (homology (X \ selection s t) (p - 1)) ∧
    Nonempty (homology (X \ selection s t) (p - 1) ≃ₗ[ℤ] ((I → ℤ) ⧸ range D.mulVecLin)) ∧
    ∀ n : ℤ, n ≠ p - 1 → Subsingleton (homology (X \ selection s t) n) := by
  apply rowsDeletion hX hd hp hv b (rows.trans marked) (f ∘ cols) _ hD
  intro i
  by_cases h : neg (cols i) = true
  · right
    funext k
    simp [Matrix.col, facetMatrix, keepRows_apply, h]
  · left
    funext k
    simp [Matrix.col, facetMatrix, keepRows_apply, h]

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open Module LinearMap F1
variable {V J : Type*} [LinearOrder V] [Fintype V] {X : Finset (Finset V)} {p : ℤ}

def FacetBasis.readout (b : FacetBasis X p J) : cycles X p ≃ₗ[ℤ] (J → ℤ) :=
  (Module.evalEquiv ℤ (cycles X p)).trans (b.basis.constr ℤ).symm

theorem FacetBasis.readout_apply (b : FacetBasis X p J) (x : cycles X p) (j : J) :
    b.readout x j = x.val (b.face j).val := by
  change b.basis j x = _
  rw [b.basis_eq]
  rfl

variable [Fintype J] [DecidableEq J]

def FacetBasis.ofReadout (f : J → faces X p) (e : cycles X p ≃ₗ[ℤ] (J → ℤ))
    (he : ∀ x j, e x j = x.val (f j).val) : FacetBasis X p J where
  face := f
  basis := (Basis.ofEquivFun e).dualBasis
  basis_eq j := by
    apply LinearMap.ext
    intro x
    rw [Basis.dualBasis_apply, Basis.ofEquivFun_repr_apply, he]
    rfl

def FacetBasis.unitCycle (b : FacetBasis X p J) (i : J) : cycles X p :=
  b.readout.symm (Pi.single i 1)

omit [Fintype J] in
theorem FacetBasis.unitCycle_apply (b : FacetBasis X p J) (i j : J) :
    (b.unitCycle i).val (b.face j).val = if i = j then 1 else 0 := by
  rw [← b.readout_apply, unitCycle, LinearEquiv.apply_symm_apply]
  by_cases h : i = j
  · subst j
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm h), ite_eq_right h]

theorem FacetBasis.coordinate (b : FacetBasis X p J) (u : Dual ℤ (cycles X p)) (i : J) :
    b.basis.equivFun u i = u (b.unitCycle i) := by
  have he := congrArg (fun f : Dual ℤ (cycles X p) ↦ f (b.unitCycle i))
    (b.basis.sum_equivFun u)
  change (∑ j, b.basis.equivFun u j • b.basis j) (b.unitCycle i) = _ at he
  rw [← he, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [LinearMap.smul_apply, b.basis_eq]
    change _ = _ • (b.unitCycle i).val (b.face i).val
    simp [unitCycle_apply]
  · intro j _ hji
    rw [LinearMap.smul_apply, b.basis_eq]
    change _ • (b.unitCycle i).val (b.face j).val = _
    simp [unitCycle_apply, Ne.symm hji]

theorem FacetBasis.coefficient (b : FacetBasis X p J) (f : faces X p) (i : J) :
    b.basis.equivFun (facetEval X p f) i = (b.unitCycle i).val f.val :=
  b.coordinate _ _

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1 LinearMap
variable {V : Type*} [LinearOrder V] [Fintype V]
  {X : Finset (Finset V)} {σ : Finset V} {p : ℤ}

def costar (X : Finset (Finset V)) (σ : Finset V) :=
  X.filter (fun t ↦ ¬ σ ⊆ t)

omit [Fintype V] in
theorem costarComplex (hX : IsComplex X) (hσ : σ.Nonempty) : IsComplex (costar X σ) := by
  refine ⟨Finset.mem_filter.mpr ⟨hX.1, fun h ↦ hσ.ne_empty (Finset.subset_empty.mp h)⟩, ?_⟩
  intro s hs t ht
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hX.2 _ ha _ ht, fun h ↦ hb (h.trans ht)⟩

omit [Fintype V] in
theorem theta_sign (σ t : Finset V) : theta σ t = 1 ∨ theta σ t = -1 := by
  unfold theta
  generalize ((σ ×ˢ t).filter (fun a ↦ a.2 < a.1)).card = k
  induction k with
  | zero => simp
  | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]

omit [Fintype V] in
theorem theta_twice (σ t : Finset V) (x : ℤ) : theta σ t * (theta σ t * x) = x := by
  rcases theta_sign σ t with h | h <;> simp [h]

def restrictChain (σ : Finset V) : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun c := slant c σ σ
  map_add' c d := by
    funext t
    by_cases hd : Disjoint σ t <;> simp [slant, hd, mul_add]
  map_smul' k c := by
    funext t
    by_cases hd : Disjoint σ t <;> simp [slant, hd, mul_left_comm]

omit [Fintype V] in
theorem restrictChain_apply (σ t : Finset V) (c : Finset V → ℤ) (hd : Disjoint σ t) :
    restrictChain σ c t = theta σ t * c (σ ∪ t) := Chain.slant_self c σ t hd

omit [Fintype V] in
theorem restrictChain_zero (σ : Finset V) (c : Finset V → ℤ) :
    restrictChain σ c = 0 ↔ ∀ s, σ ⊆ s → c s = 0 := by
  constructor
  · intro h s hs
    have he := congrFun h (s \ σ)
    rw [restrictChain_apply σ _ _ Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs] at he
    rw [← theta_twice σ (s \ σ) (c s), he, Pi.zero_apply, mul_zero]
  · intro h
    funext t
    by_cases hd : Disjoint σ t
    · rw [restrictChain_apply _ _ _ hd, h _ Finset.subset_union_left, mul_zero]
      rfl
    · exact Chain.slant_of_not_disjoint c σ σ t hd

omit [Fintype V] in
theorem costar_support {c : Finset V → ℤ} (hc : c ∈ supp X) :
    c ∈ supp (costar X σ) ↔ restrictChain σ c = 0 := by
  rw [restrictChain_zero, Chain.mem_supp]
  constructor
  · exact fun h t ht ↦ h t fun hx ↦ (Finset.mem_filter.mp hx).2 ht
  · intro h t ht
    by_cases hx : t ∈ X
    · exact h _ (Classical.byContradiction fun hn ↦ ht (Finset.mem_filter.mpr ⟨hx, hn⟩))
    · exact (Chain.mem_supp.mp hc) _ hx

def restrictLink (hX : IsComplex X) (σ : Finset V) (p : ℤ) :
    cycles X p →ₗ[ℤ] cycles (link X σ) (p - σ.card) :=
  ((restrictChain σ).comp (cycles X p).subtype).codRestrict _ fun x ↦ by
    refine ⟨(Bridge.mem_suppGrade _ _ _).mpr ?_, mem_ker.mpr ?_⟩
    · intro t ht
      change restrictChain σ x.val t = _
      by_cases hd : Disjoint σ t
      · rw [restrictChain_apply _ _ _ hd]
        have hn : σ ∪ t ∉ faces X p := by
          intro he
          obtain ⟨hs, hc⟩ := (Bridge.mem_faces' _ _ _).mp he
          rw [Finset.card_union_of_disjoint hd] at hc
          exact ht ((Bridge.mem_faces' _ _ _).mpr
            ⟨(Rows.mem_link_iff' hX).mpr ⟨hd, hs⟩, by omega⟩)
        rw [(Bridge.mem_suppGrade _ _ _).mp x.property.1 _ hn, mul_zero]
      · exact Chain.slant_of_not_disjoint x.val σ σ t hd
    · exact congrFun (Chain.slant_cycle x.val σ (mem_ker.mp x.property.2)) σ

theorem restrictLink_kernel (hX : IsComplex X) (σ : Finset V) (z : cycles X p) :
    restrictLink hX σ p z = 0 ↔ z.val ∈ cycles (costar X σ) p := by
  constructor
  · intro h
    exact ⟨⟨(costar_support z.property.1.1).mpr (congrArg
      (fun y : cycles (link X σ) (p - σ.card) ↦ y.val) h), z.property.1.2⟩, z.property.2⟩
  · intro h
    exact Subtype.ext ((costar_support z.property.1.1).mp h.1.1)

def liftLinkChain (σ : Finset V) (z : Finset V → ℤ) (s : Finset V) :=
  if σ ⊆ s then theta σ (s \ σ) * z (s \ σ) else 0

omit [Fintype V] in
theorem liftLink_mem (hX : IsComplex X) {z : Finset V → ℤ}
    (hz : z ∈ supported (link X σ) (p - σ.card)) :
    liftLinkChain σ z ∈ supported X p := by
  apply (Bridge.mem_suppGrade _ _ _).mpr
  intro s hs
  unfold liftLinkChain
  split_ifs with h
  · have hn : s \ σ ∉ faces (link X σ) (p - σ.card) := by
      intro ht
      obtain ⟨hm, hc⟩ := (Bridge.mem_faces' _ _ _).mp ht
      obtain ⟨hd, he⟩ := (Rows.mem_link_iff' hX).mp hm
      have heq := Finset.card_union_of_disjoint hd
      rw [Finset.union_sdiff_of_subset h] at heq he
      exact hs ((Bridge.mem_faces' _ _ _).mpr ⟨he, by omega⟩)
    rw [(Bridge.mem_suppGrade _ _ _).mp hz _ hn, mul_zero]
  · rfl

omit [Fintype V] in
theorem restrict_lift (hX : IsComplex X) {z : Finset V → ℤ}
    (hz : z ∈ supp (link X σ)) : restrictChain σ (liftLinkChain σ z) = z := by
  funext t
  by_cases hd : Disjoint σ t
  · rw [restrictChain_apply _ _ _ hd, liftLinkChain, ite_eq_left Finset.subset_union_left,
      Finset.union_sdiff_cancel_left hd, theta_twice]
  · have ht : t ∉ link X σ := fun h ↦ hd ((Rows.mem_link_iff' hX).mp h).1
    rw [(Chain.mem_supp.mp hz) _ ht]
    exact Chain.slant_of_not_disjoint _ _ _ _ hd

theorem lift_boundary (hX : IsComplex X) (z : cycles (link X σ) (p - σ.card)) :
    gbd (liftLinkChain σ z.val) ∈ supported (costar X σ) (p - 1) := by
  have hc := liftLink_mem hX z.property.1
  refine ⟨(costar_support (Chain.gbd_supp X hX _ hc.1)).mpr ?_,
    Chain.gbd_grade (p - 1) _ (by rw [sub_add_cancel]; exact hc.2)⟩
  rw [restrictChain_zero]
  intro s hs
  have he := Chain.idcH_slant (liftLinkChain σ z.val) σ (s \ σ) Finset.disjoint_sdiff
  rw [Chain.idcH_apply, Finset.union_sdiff_of_subset hs] at he
  change gbd (restrictChain σ (liftLinkChain σ z.val)) (s \ σ) = _ at he
  rw [restrict_lift hX z.property.1.1, mem_ker.mp z.property.2, Pi.zero_apply] at he
  have ht : theta σ (s \ σ) ≠ 0 := by
    unfold theta
    exact pow_ne_zero _ (by decide)
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero ht (pow_ne_zero _ (by decide)))

theorem restrictLink_onto (hX : IsComplex X) (hσ : σ.Nonempty)
    (hv : Subsingleton (homology (costar X σ) (p - 1))) :
    Function.Surjective (restrictLink hX σ p) := by
  intro z
  obtain ⟨y, hy, he⟩ := (Bridge.vanish_iff _ _ (costarComplex hX hσ)).mp hv
    _ (lift_boundary hX z) (Chain.gbd_gbd _)
  rw [sub_add_cancel] at hy
  have hyX : y ∈ supp X := by
    intro t ht
    exact (Chain.mem_supp.mp hy.1) _ fun h ↦ ht (Finset.mem_filter.mp h).1
  have hc : liftLinkChain σ z.val - y ∈ cycles X p :=
    ⟨(supported X p).sub_mem (liftLink_mem hX z.property.1) ⟨hyX, hy.2⟩,
     mem_ker.mpr (by rw [map_sub, he, sub_self])⟩
  refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
  change restrictChain σ (liftLinkChain σ z.val - y) = z.val
  rw [map_sub, restrict_lift hX z.property.1.1, (costar_support hyX).mp hy.1, sub_zero]

def liftFace (hX : IsComplex X) (σ : Finset V) (p : ℤ)
    (t : faces (link X σ) (p - σ.card)) : faces X p :=
  ⟨σ ∪ t.val, by
    obtain ⟨hm, he⟩ := (Bridge.mem_faces' _ _ _).mp t.property
    obtain ⟨hd, hh⟩ := (Rows.mem_link_iff' hX).mp hm
    rw [Bridge.mem_faces', Finset.card_union_of_disjoint hd]
    exact ⟨hh, by omega⟩⟩

theorem restrictLink_apply (hX : IsComplex X) (σ : Finset V) (p : ℤ)
    (t : faces (link X σ) (p - σ.card)) (z : cycles X p) :
    (restrictLink hX σ p z).val t.val = theta σ t.val * z.val (liftFace hX σ p t).val :=
  restrictChain_apply _ _ _ ((Rows.mem_link_iff' hX).mp
    ((Bridge.mem_faces' _ _ _).mp t.property).1).1

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open Module LinearMap F1

section Split
variable {M N P J : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  (e : M ≃ₗ[ℤ] N × P)

def firstDual : Dual ℤ M →ₗ[ℤ] Dual ℤ N :=
  (e.symm.toLinearMap.comp (LinearMap.inl ℤ N P)).dualMap

def secondDual : ker (firstDual e) →ₗ[ℤ] Dual ℤ P :=
  (e.symm.toLinearMap.comp (LinearMap.inr ℤ N P)).dualMap.comp (ker (firstDual e)).subtype

theorem firstDual_onto : Function.Surjective (firstDual e) := by
  intro u
  refine ⟨u.comp ((LinearMap.fst ℤ N P).comp e.toLinearMap), LinearMap.ext fun x ↦ ?_⟩
  change u (e (e.symm (x, 0))).1 = _
  rw [LinearEquiv.apply_symm_apply]

theorem secondDual_bijective : Function.Bijective (secondDual e) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h₁ := LinearMap.congr_fun (mem_ker.mp u.property) (e x).1
    have h₂ := LinearMap.congr_fun hu (e x).2
    change u.val (e.symm ((e x).1, 0)) = 0 at h₁
    change u.val (e.symm (0, (e x).2)) = 0 at h₂
    have he : x = e.symm ((e x).1, 0) + e.symm (0, (e x).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
        LinearEquiv.symm_apply_apply]
    change u.val x = 0
    rw [he]
    rw [map_add, h₁, h₂, add_zero]
  · intro u
    let v := u.comp ((LinearMap.snd ℤ N P).comp e.toLinearMap)
    have hv : v ∈ ker (firstDual e) := by
      apply mem_ker.mpr
      apply LinearMap.ext
      intro x
      change u (e (e.symm (x, 0))).2 = 0
      rw [LinearEquiv.apply_symm_apply]
      exact map_zero _
    refine ⟨⟨_, hv⟩, LinearMap.ext fun y ↦ ?_⟩
    change u (e (e.symm (0, y))).2 = _
    rw [LinearEquiv.apply_symm_apply]

def secondBasis (b : Basis J ℤ (Dual ℤ P)) : Basis J ℤ (ker (firstDual e)) :=
  b.map (LinearEquiv.ofBijective _ (secondDual_bijective e)).symm

theorem secondBasis_eq (b : Basis J ℤ (Dual ℤ P)) (j : J) (u : Dual ℤ M)
    (h : ∀ x, u x = b j (e x).2) : u = (secondBasis e b j).val := by
  have hu : u ∈ ker (firstDual e) := by
    apply mem_ker.mpr
    apply LinearMap.ext
    intro y
    change u (e.symm (y, 0)) = 0
    rw [h, LinearEquiv.apply_symm_apply]
    exact map_zero _
  suffices (⟨_, hu⟩ : ker (firstDual e)) = secondBasis e b j from congrArg Subtype.val this
  rw [secondBasis, Basis.map_apply, LinearEquiv.eq_symm_apply]
  apply LinearMap.ext
  intro y
  change u (e.symm (0, y)) = _
  rw [h, LinearEquiv.apply_symm_apply]

end Split

variable {V I J : Type*} [LinearOrder V] [Fintype V]
  {X : Finset (Finset V)} {σ : Finset V} {p : ℤ}

def costarFace (σ : Finset V) (f : faces (costar X σ) p) : faces X p :=
  ⟨f.val, by
    obtain ⟨hs, he⟩ := (Bridge.mem_faces' _ _ _).mp f.property
    exact (Bridge.mem_faces' _ _ _).mpr ⟨(Finset.mem_filter.mp hs).1, he⟩⟩

def costarInclusion (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) :
    cycles (costar X σ) p →ₗ[ℤ] cycles X p :=
  Submodule.inclusion fun _ hz ↦ ⟨⟨fun t ht ↦ (Chain.mem_supp.mp hz.1.1) t fun h ↦
    ht (Finset.mem_filter.mp h).1, hz.1.2⟩, hz.2⟩

def costarPart (b : FacetBasis (costar X σ) p J) : cycles X p →ₗ[ℤ] cycles (costar X σ) p :=
  b.readout.symm.toLinearMap.comp (LinearMap.pi fun j ↦ facetEval X p (costarFace σ (b.face j)))

theorem costarPart_apply (b : FacetBasis (costar X σ) p J) (x : cycles X p) (j : J) :
    b.basis j (costarPart b x) = facetEval X p (costarFace σ (b.face j)) x := by
  change b.readout (b.readout.symm _) j = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem costarPart_inclusion (b : FacetBasis (costar X σ) p J) (y : cycles (costar X σ) p) :
    costarPart b (costarInclusion X σ p y) = y := by
  apply b.readout.injective
  funext j
  change b.basis j _ = _
  rw [costarPart_apply, b.readout_apply]
  rfl

theorem restrictLink_inclusion (hX : IsComplex X) (y : cycles (costar X σ) p) :
    restrictLink hX σ p (costarInclusion X σ p y) = 0 :=
  (restrictLink_kernel hX σ _).mpr y.property

def splitLink (hX : IsComplex X) (hσ : σ.Nonempty)
    (hv : Subsingleton (homology (costar X σ) (p - 1)))
    (b : FacetBasis (costar X σ) p J) :
    cycles X p ≃ₗ[ℤ] cycles (link X σ) (p - σ.card) × cycles (costar X σ) p :=
  LinearEquiv.ofBijective ((restrictLink hX σ p).prod (costarPart b)) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x he
      have hz : restrictLink hX σ p x = 0 := congrArg Prod.fst he
      have hy : costarPart b x = 0 := congrArg Prod.snd he
      let y : cycles (costar X σ) p := ⟨x.val, (restrictLink_kernel hX σ _).mp hz⟩
      have hy' : y = 0 := (costarPart_inclusion b y).symm.trans hy
      exact Subtype.ext (congrArg (fun z : cycles (costar X σ) p ↦ z.val) hy')
    · rintro ⟨z, y⟩
      obtain ⟨x, hx⟩ := restrictLink_onto hX hσ hv z
      refine ⟨x + costarInclusion X σ p (y - costarPart b x), Prod.ext ?_ ?_⟩
      · change restrictLink _ _ _ _ = z
        rw [map_add, hx, restrictLink_inclusion, add_zero]
      · change costarPart b _ = y
        rw [map_add, costarPart_inclusion, add_sub_cancel])

variable (hX : IsComplex X) (hσ : σ.Nonempty)
  (hv : Subsingleton (homology (costar X σ) (p - 1)))
  (b : FacetBasis (costar X σ) p J)

theorem costar_eval (j : J) :
    facetEval X p (costarFace σ (b.face j)) =
      (secondBasis (splitLink hX hσ hv b) b.basis j).val :=
  secondBasis_eq _ _ _ _ fun x ↦ (costarPart_apply b x j).symm

theorem link_eval (t : faces (link X σ) (p - σ.card)) :
    firstDual (splitLink hX hσ hv b) (facetEval X p (liftFace hX σ p t)) =
      theta σ t.val • facetEval (link X σ) (p - σ.card) t := by
  let e := splitLink hX hσ hv b
  apply LinearMap.ext
  intro z
  have h : restrictLink hX σ p (e.symm (z, 0)) = z := congrArg Prod.fst
    (e.apply_symm_apply (z, 0))
  have he := restrictLink_apply hX σ p t (e.symm (z, 0))
  rw [h] at he
  change (e.symm (z, 0)).val (liftFace hX σ p t).val = theta σ t.val * z.val t.val
  rw [he, theta_twice]

variable [Fintype I] [Fintype J]

theorem extendFromLink (s : I → faces (link X σ) (p - σ.card))
    (hs : rationalBasis (facetEval (link X σ) (p - σ.card) ∘ s))
    (hX : IsComplex X) (hσ : σ.Nonempty) (hv : Subsingleton (homology (costar X σ) (p - 1)))
    (b : FacetBasis (costar X σ) p J) :
    let a := liftFace hX σ p ∘ s
    let t := costarFace σ ∘ b.face
    let B := selection a t
    Function.Injective (choiceFaces a t) ∧ B ⊆ faces X p ∧
    rationalBasis (evaluations (readCycles X B p)) ∧
    Nonempty ((Dual ℤ (cycles X p) ⧸ evaluationSpan (readCycles X B p)) ≃ₗ[ℤ]
      (Dual ℤ (cycles (link X σ) (p - σ.card)) ⧸ Submodule.span ℤ
        (Set.range (facetEval (link X σ) (p - σ.card) ∘ s)))) := by
  let e := splitLink hX hσ hv b
  let π := firstDual e
  let k := secondBasis e b.basis
  let a := liftFace hX σ p ∘ s
  let t := costarFace σ ∘ b.face
  let w := facetEval X p ∘ a
  let v := facetEval (link X σ) (p - σ.card) ∘ s
  have he : Submodule.span ℤ (Set.range (π ∘ w)) = Submodule.span ℤ (Set.range v) := by
    apply span_signed
    intro i
    change firstDual (splitLink hX hσ hv b) (facetEval X p (liftFace hX σ p (s i))) = v i ∨
      firstDual (splitLink hX hσ hv b) (facetEval X p (liftFace hX σ p (s i))) = -v i
    rw [link_eval]
    rcases theta_sign σ (s i).val with h | h
    · exact Or.inl (by rw [h, one_smul]; rfl)
    · exact Or.inr (by rw [h, neg_smul, one_smul]; rfl)
  have hb : rationalBasis (π ∘ w) := by
    rw [rationalBasis_iff, he]
    exact (rationalBasis_iff _).mp hs
  have hfull := (basis_completed π w k (firstDual_onto e)).mpr hb
  have hc : facetEval X p ∘ Sum.elim a t = completed π w k := by
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact costar_eval hX hσ hv b j
  have hi : Function.Injective (choiceFaces a t) := by
    intro i j hij
    apply rationalBasis_injective hfull
    rw [← hc]
    exact congrArg (facetEval X p) (Subtype.ext hij)
  have hcard : (selection a t).card = Fintype.card (I ⊕ J) := by
    unfold selection
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
  have hr : Set.range (evaluations (readCycles X (selection a t) p)) =
      Set.range (completed π w k) := (selection_range a t).trans (congrArg Set.range hc)
  refine ⟨hi, selection_subset a t, ?_, ?_⟩
  · rw [rationalBasis_iff, hr, Fintype.card_coe, hcard]
    exact (rationalBasis_iff _).mp hfull
  · obtain ⟨u⟩ := quotient_completed π w k (firstDual_onto e)
    exact ⟨(Submodule.quotEquivOfEq _ _ (congrArg (Submodule.span ℤ) hr)).trans
      (u.trans (Submodule.quotEquivOfEq _ _ he))⟩

end B3Deletion
end
end

section

open LinearMap Module
noncomputable section
namespace B4Weighted

variable {K : Type*} [Field K]

section Triangular

variable {U V X Y : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  (A : U →ₗ[K] X) (B : V →ₗ[K] X) (C : V →ₗ[K] Y)

def triangular : U × V →ₗ[K] X × Y :=
  (A.coprod B).prod (C.comp (LinearMap.snd K U V))

theorem mem_ker_triangular (p : U × V) :
    p ∈ ker (triangular A B C) ↔ A p.1 + B p.2 = 0 ∧ C p.2 = 0 := by
  rw [mem_ker, Prod.ext_iff]
  rfl

def includeCycles : ker A →ₗ[K] ker (triangular A B C) :=
  ((LinearMap.inl K U V).comp (ker A).subtype).codRestrict _ fun x ↦ by
    apply (mem_ker_triangular A B C _).mpr
    change A x.val + B 0 = 0 ∧ C 0 = 0
    simp [mem_ker.mp x.property]

def projectCycles : ker (triangular A B C) →ₗ[K] ker C :=
  ((LinearMap.snd K U V).comp (ker (triangular A B C)).subtype).codRestrict _ fun x ↦
    mem_ker.mpr ((mem_ker_triangular A B C _).mp x.property).2

def obstruction : ker C →ₗ[K] X ⧸ LinearMap.range A :=
  (LinearMap.range A).mkQ.comp (B.comp (ker C).subtype)

theorem includeCycles_injective : Function.Injective (includeCycles A B C) := by
  intro x y h
  exact Subtype.ext (congrArg (fun p : ker (triangular A B C) ↦ p.val.1) h)

theorem range_includeCycles :
    LinearMap.range (includeCycles A B C) = ker (projectCycles A B C) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_ker.mpr (Subtype.ext rfl)
  · intro hp
    have hzero : p.val.2 = 0 := congrArg Subtype.val (mem_ker.mp hp)
    have h := ((mem_ker_triangular A B C _).mp p.property).1
    rw [hzero, map_zero, add_zero] at h
    exact ⟨⟨p.val.1, mem_ker.mpr h⟩, Subtype.ext (Prod.ext rfl hzero.symm)⟩

theorem mem_ker_obstruction (z : ker C) :
    z ∈ ker (obstruction A B C) ↔ B z.val ∈ LinearMap.range A := by
  change B z.val ∈ ker (LinearMap.range A).mkQ ↔ _
  rw [Submodule.ker_mkQ]

theorem range_projectCycles :
    LinearMap.range (projectCycles A B C) = ker (obstruction A B C) := by
  ext z
  rw [mem_ker_obstruction]
  constructor
  · rintro ⟨p, rfl⟩
    have h := ((mem_ker_triangular A B C _).mp p.property).1
    refine ⟨-p.val.1, ?_⟩
    change A (-p.val.1) = B p.val.2
    rw [map_neg, eq_neg_of_add_eq_zero_left h, neg_neg]
  · rintro ⟨x, hx⟩
    refine ⟨⟨(-x,z.val), (mem_ker_triangular A B C _).mpr ⟨?_, mem_ker.mp z.property⟩⟩, rfl⟩
    change A (-x) + B z.val = 0
    rw [map_neg, hx, neg_add_cancel]

theorem nullity_triangular [FiniteDimensional K U] [FiniteDimensional K V] :
    finrank K (ker (triangular A B C)) + finrank K (LinearMap.range (obstruction A B C)) =
      finrank K (ker A) + finrank K (ker C) := by
  have hp := (projectCycles A B C).finrank_range_add_finrank_ker
  rw [range_projectCycles, ← range_includeCycles, finrank_range_of_inj
    (includeCycles_injective A B C)] at hp
  have hb := (obstruction A B C).finrank_range_add_finrank_ker
  omega

end Triangular

section Graph

variable {R F W : Type*} [AddCommGroup W] [Module K W]

def ConnectedIncidence (I : R → F → Prop) : Prop :=
  ∀ p : R → Prop, (∀ e r s, I r e → I s e → p r → p s) → ∀ r, p r → ∀ s, p s

variable [DecidableEq R] (C : (F → W) →ₗ[K] (R → W))

def EndpointRelations (I : R → F → Prop) (M : R → F → W ≃ₗ[K] W) : Prop :=
  ∀ e r s, I r e → I s e → ∀ x : W,
    Pi.single r (M r e x) - Pi.single s (M s e x) ∈ LinearMap.range C

def rowEval (r : R) : ker C.dualMap →ₗ[K] Dual K W :=
  (LinearMap.single K (fun _ : R ↦ W) r).dualMap.comp (ker C.dualMap).subtype

variable {C} {I : R → F → Prop} {M : R → F → W ≃ₗ[K] W}

theorem rowEval_transport (hcol : EndpointRelations C I M)
    (y : ker C.dualMap) (e : F) (r s : R) (hr : I r e) (hs : I s e) (x : W) :
    rowEval C r y (M r e x) = rowEval C s y (M s e x) := by
  obtain ⟨w, hw⟩ := hcol e r s hr hs x
  have hy : y.val (C w) = 0 := LinearMap.congr_fun (mem_ker.mp y.property) w
  rw [hw, map_sub] at hy
  exact sub_eq_zero.mp hy

theorem rowEval_injective [Finite R] (hconn : ConnectedIncidence I)
    (hcol : EndpointRelations C I M) (r : R) : Function.Injective (rowEval C r) := by
  intro y z h
  have hall : ∀ s, rowEval C s y = rowEval C s z := by
    refine hconn (fun t ↦ rowEval C t y = rowEval C t z) ?_ r h
    intro e u v hu hv hu'
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := (M v e).surjective x
    rw [← rowEval_transport hcol y e u v hu hv, ← rowEval_transport hcol z e u v hu hv, hu']
  exact Subtype.ext (LinearMap.pi_ext fun i x ↦ LinearMap.congr_fun (hall i) x)

variable [Fintype R] [FiniteDimensional K W]

theorem leftKernel_le (hconn : ConnectedIncidence I) (hcol : EndpointRelations C I M)
    (r : R) : finrank K (ker C.dualMap) ≤ finrank K W := by
  have h := finrank_le_finrank_of_injective (rowEval_injective hconn hcol r)
  rw [Subspace.dual_finrank_eq] at h
  exact h

def defect (C : (F → W) →ₗ[K] (R → W)) : ℕ :=
  finrank K W - finrank K (ker C.dualMap)

theorem factors_of_defect_zero (hconn : ConnectedIncidence I)
    (hcol : EndpointRelations C I M) (r : R) (hδ : defect C = 0) :
    ∃ Y : R → W ≃ₗ[K] W, ∀ e u v, I u e → I v e → Y u * M u e = Y v * M v e := by
  have hd : finrank K (ker C.dualMap) = finrank K (Dual K W) := by
    rw [Subspace.dual_finrank_eq]
    exact le_antisymm (leftKernel_le hconn hcol r) (Nat.sub_eq_zero_iff_le.mp hδ)
  let E (v : R) : ker C.dualMap ≃ₗ[K] Dual K W :=
    LinearMap.linearEquivOfInjective (K := K) (V := ↥(ker C.dualMap)) (V₂ := Dual K W)
      (rowEval C v) (rowEval_injective hconn hcol v) hd
  let T (v : R) : W ≃ₗ[K] Dual K (ker C.dualMap) :=
    (Module.evalEquiv K W).trans (E v).dualMap
  refine ⟨fun v ↦ (T v).trans (T r).symm, ?_⟩
  intro e u v hu hv
  apply LinearEquiv.ext
  intro x
  change (T r).symm (T u (M u e x)) = (T r).symm (T v (M v e x))
  apply congrArg (T r).symm
  exact LinearMap.ext fun y ↦ rowEval_transport hcol y e u v hu hv x

theorem fibre_finrank (K W R : Type*) [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Fintype R] :
    finrank K (R → W) = finrank K W * Fintype.card R := by
  rw [Module.finrank_pi_fintype]
  simp [Nat.mul_comm]

theorem graph_nullity [Fintype F] (hconn : ConnectedIncidence I)
    (hcol : EndpointRelations C I M) (r : R) :
    finrank K (ker C) + defect C + finrank K W * Fintype.card R =
      finrank K W * Fintype.card F + finrank K W := by
  have h := C.finrank_range_add_finrank_ker
  have h' := C.dualMap.finrank_range_add_finrank_ker
  rw [finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq, fibre_finrank] at h'
  rw [fibre_finrank] at h
  have he := leftKernel_le hconn hcol r
  unfold defect
  omega

end Graph

section Loss

variable {U X R F W : Type*} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup W] [Module K W]
  [FiniteDimensional K U] [FiniteDimensional K W] [Fintype R] [DecidableEq R] [Fintype F]
  (A : U →ₗ[K] X) (B : (F → W) →ₗ[K] X) {C : (F → W) →ₗ[K] (R → W)}
  {I : R → F → Prop} {M : R → F → W ≃ₗ[K] W} {d d₀ : ℕ}

theorem loss_balance (hconn : ConnectedIncidence I) (hcol : EndpointRelations C I M)
    (r : R) (hd : d + Fintype.card R = d₀ + Fintype.card F + 1) :
    finrank K (ker (triangular A B C)) + defect C + finrank K W * d₀ +
        finrank K (LinearMap.range (obstruction A B C)) =
      finrank K W * d + finrank K (ker A) := by
  have he := congrArg (fun n ↦ finrank K W * n) hd
  simp only [Nat.mul_add, Nat.mul_one] at he
  have hg := graph_nullity hconn hcol r
  have hb := nullity_triangular A B C
  omega

theorem loss_bound (hconn : ConnectedIncidence I) (hcol : EndpointRelations C I M)
    (r : R) (hd : d + Fintype.card R = d₀ + Fintype.card F + 1)
    (ha : finrank K (ker A) ≤ finrank K W * d₀) :
    finrank K (ker (triangular A B C)) + defect C ≤ finrank K W * d := by
  have := loss_balance A B hconn hcol r hd
  omega

theorem loss_eq (hconn : ConnectedIncidence I) (hcol : EndpointRelations C I M)
    (r : R) (hd : d + Fintype.card R = d₀ + Fintype.card F + 1)
    (ha : finrank K (ker A) ≤ finrank K W * d₀) :
    finrank K W * d - finrank K (ker (triangular A B C)) =
      defect C + (finrank K W * d₀ - finrank K (ker A)) +
        finrank K (LinearMap.range (obstruction A B C)) := by
  have := loss_balance A B hconn hcol r hd
  omega

theorem equality_iff (hconn : ConnectedIncidence I) (hcol : EndpointRelations C I M)
    (r : R) (hd : d + Fintype.card R = d₀ + Fintype.card F + 1)
    (ha : finrank K (ker A) ≤ finrank K W * d₀) :
    finrank K (ker (triangular A B C)) = finrank K W * d ↔
      defect C = 0 ∧ finrank K (ker A) = finrank K W * d₀ ∧
        finrank K (LinearMap.range (obstruction A B C)) = 0 := by
  have := loss_balance A B hconn hcol r hd
  omega

end Loss

section Transport

variable {U V X Y : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {A : U →ₗ[K] X} {T : V →ₗ[K] Y}
  (e : U ≃ₗ[K] V) (p : X ≃ₗ[K] Y)

def cycleEquiv (h : ∀ x, p (A x) = T (e x)) : ker A ≃ₗ[K] ker T where
  toFun x := ⟨e x.val, mem_ker.mpr (by rw [← h, mem_ker.mp x.property, map_zero])⟩
  invFun y := ⟨e.symm y.val, mem_ker.mpr (by
    apply p.injective
    rw [h, LinearEquiv.apply_symm_apply, mem_ker.mp y.property, map_zero])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' a x := Subtype.ext (map_smul e a x.val)

theorem nullity_transport (h : ∀ x, p (A x) = T (e x)) :
    finrank K (ker A) = finrank K (ker T) :=
  (cycleEquiv e p h).finrank_eq

end Transport

section Boundary

variable {F R W : Type*} [Fintype F] [AddCommGroup W] [Module K W]

def boundary {S : Type*} [CommRing S] {U : Type*} [AddCommGroup U] [Module S U]
    (a : R → F → S) (M : R → F → U ≃ₗ[S] U) :
    (F → U) →ₗ[S] (R → U) where
  toFun x r := ∑ f, a r f • M r f (x f)
  map_add' x y := by
    funext r
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext r
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ smul_comm (a r f) c _

def scalarBoundary {S : Type*} [CommRing S] (a : R → F → S) : (F → S) →ₗ[S] (R → S) :=
  boundary a (fun _ _ ↦ LinearEquiv.refl S S)

variable {a : R → F → K} {M : R → F → W ≃ₗ[K] W}

theorem factor_transport (P : R → W ≃ₗ[K] W) (Q : F → W ≃ₗ[K] W)
    (h : ∀ r f, a r f ≠ 0 → P r * M r f = Q f) (x : F → W) :
    LinearEquiv.piCongrRight P (boundary a M x) =
      boundary a (fun _ _ ↦ LinearEquiv.refl K W) (LinearEquiv.piCongrRight Q x) := by
  funext r
  change P r (∑ f, a r f • M r f (x f)) = ∑ f, a r f • Q f (x f)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases haz : a r f = 0
  · simp [haz]
  · rw [map_smul, ← h r f haz]
    rfl

theorem factor_nullity (P : R → W ≃ₗ[K] W) (Q : F → W ≃ₗ[K] W)
    (h : ∀ r f, a r f ≠ 0 → P r * M r f = Q f) :
    finrank K (ker (boundary a M)) =
      finrank K (ker (boundary a (fun _ _ ↦ LinearEquiv.refl K W))) :=
  nullity_transport (LinearEquiv.piCongrRight Q) (LinearEquiv.piCongrRight P)
    (factor_transport P Q h)

variable {J : Type*}

theorem mem_unweighted_iff (a : R → F → K) (x : F → J → K) :
    x ∈ ker (boundary a (fun _ _ ↦ LinearEquiv.refl K (J → K))) ↔
      ∀ j, (fun f ↦ x f j) ∈ ker (scalarBoundary a) := by
  simp only [mem_ker]
  constructor
  · intro h j
    funext r
    have h' := congrFun (congrFun h r) j
    simpa [scalarBoundary, boundary, Finset.sum_apply] using h'
  · intro h
    funext r j
    simpa [scalarBoundary, boundary, Finset.sum_apply] using congrFun (h j) r

def coordinateCycles (a : R → F → K) (J : Type*) :
    ker (boundary a (fun _ _ ↦ LinearEquiv.refl K (J → K))) ≃ₗ[K]
      (J → ker (scalarBoundary a)) where
  toFun x j := ⟨fun f ↦ x.val f j, (mem_unweighted_iff a x.val).mp x.property j⟩
  invFun y := ⟨fun f j ↦ (y j).val f, (mem_unweighted_iff a _).mpr fun j ↦ (y j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem factor_nullity_eq [Fintype J] {M : R → F → (J → K) ≃ₗ[K] (J → K)}
    (P : R → (J → K) ≃ₗ[K] (J → K)) (Q : F → (J → K) ≃ₗ[K] (J → K))
    (h : ∀ r f, a r f ≠ 0 → P r * M r f = Q f) :
    finrank K (ker (boundary a M)) = Fintype.card J * finrank K (ker (scalarBoundary a)) := by
  rw [factor_nullity P Q h, (coordinateCycles a J).finrank_eq, fibre_finrank, Nat.mul_comm]

end Boundary

section Local

variable {U X R F W D E : Type*} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup W] [Module K W]
  [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
  [FiniteDimensional K U] [FiniteDimensional K W] [Fintype R] [DecidableEq R] [Fintype F]

theorem local_factors_of_equality {L : D →ₗ[K] E} {A : U →ₗ[K] X}
    {B : (F → W) →ₗ[K] X} {C : (F → W) →ₗ[K] (R → W)}
    {I : R → F → Prop} {M : R → F → W ≃ₗ[K] W} {d d₀ : ℕ}
    (e : D ≃ₗ[K] U × (F → W)) (p : E ≃ₗ[K] X × (R → W))
    (hp : ∀ x, p (L x) = triangular A B C (e x))
    (hconn : ConnectedIncidence I) (hcol : EndpointRelations C I M)
    (r : R) (hd : d + Fintype.card R = d₀ + Fintype.card F + 1)
    (ha : finrank K (ker A) ≤ finrank K W * d₀)
    (he : finrank K (ker L) = finrank K W * d) :
    ∃ Y : R → W ≃ₗ[K] W, ∀ f u v, I u f → I v f → Y u * M u f = Y v * M v f := by
  rw [nullity_transport e p hp] at he
  exact factors_of_defect_zero hconn hcol r ((equality_iff A B hconn hcol r hd ha).mp he).1

end Local

section Glue

variable {R F G : Type*} [LinearOrder F] {I : R → F → Prop}

def Attaches (I : R → F → Prop) (T : R → Prop) : Prop :=
  ∀ g f, g < f → (∃ u, T u ∧ I u g) → (∃ v, T v ∧ I v f) →
    ∃ h, h < f ∧ ∃ w, T w ∧ I w h ∧ I w f

theorem prefix_propagation [Fintype F] {T : R → Prop} (ha : Attaches I T)
    (cut : F → Prop) (hc : ∀ g f, g < f → cut f → cut g)
    (p : R → Prop)
    (he : ∀ f, cut f → ∀ r s, T r → T s → I r f → I s f → p r → p s)
    (r s : R) (hr : T r) (hs : T s)
    (hr' : ∃ f, cut f ∧ I r f) (hs' : ∃ f, cut f ∧ I s f) (hp : p r) : p s := by
  classical
  by_contra hn
  let visible (q : R → Prop) := Finset.univ.filter fun f ↦
    cut f ∧ ∃ u, T u ∧ I u f ∧ q u
  have first (q : R → Prop) (u : R) (hu : T u) (hu' : ∃ f, cut f ∧ I u f)
      (hq : q u) : ∃ f, (cut f ∧ ∃ v, T v ∧ I v f ∧ q v) ∧
        ∀ g, g < f → cut g → ∀ w, T w → I w g → ¬q w := by
    obtain ⟨f,hf,huf⟩ := hu'
    have hne : (visible q).Nonempty :=
      ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, u, hu, huf, hq⟩⟩
    refine ⟨(visible q).min' hne, (Finset.mem_filter.mp (Finset.min'_mem (visible q) hne)).2, ?_⟩
    intro g hg hcg w hw hwg hqw
    exact (not_le.mpr hg) (Finset.min'_le (visible q) g
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcg, w, hw, hwg, hqw⟩))
  obtain ⟨f, ⟨hf,u,hu,huf,hpu⟩, hmin⟩ := first p r hr hr' hp
  obtain ⟨g, ⟨hg,v,hv,hvg,hnv⟩, gmin⟩ := first (fun a ↦ ¬ p a) s hs hs' hn
  rcases lt_trichotomy f g with h | h | h
  · obtain ⟨j,hj,w,hw,hwj,hwg⟩ := ha f g h ⟨u,hu,huf⟩ ⟨v,hv,hvg⟩
    exact gmin j hj (hc _ _ hj hg) w hw hwj (fun hpw ↦ hnv (he g hg w v hw hv hwg hvg hpw))
  · subst g
    exact hnv (he f hf u v hu hv huf hvg hpu)
  · obtain ⟨j,hj,w,hw,hwj,hwf⟩ := ha g f h ⟨v,hv,hvg⟩ ⟨u,hu,huf⟩
    exact hmin j hj (hc _ _ hj hf) w hw hwj (he f hf u w hu hw huf hwf hpu)

variable [Group G] {M : R → F → G}

theorem glue [Fintype F]
    (charts : ∀ f r s, I r f → I s f → r ≠ s →
      ∃ (T : R → Prop) (Y : R → G), T r ∧ T s ∧ Attaches I T ∧
        ∀ g u v, T u → T v → I u g → I v g → Y u * M u g = Y v * M v g) :
    ∃ (P : R → G) (Q : F → G), ∀ f r, I r f → P r * M r f = Q f := by
  classical
  suffices aux : ∀ S : Finset F, (∀ g f, g < f → f ∈ S → g ∈ S) →
      ∃ (P : R → G) (Q : F → G), ∀ f ∈ S, ∀ r, I r f → P r * M r f = Q f by
    obtain ⟨P,Q,h⟩ := aux Finset.univ (fun _ _ _ _ ↦ Finset.mem_univ _)
    exact ⟨P,Q,fun f ↦ h f (Finset.mem_univ f)⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hdown
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      exact ⟨1,1,by simp⟩
    let f := S.max' h
    have hf : f ∈ S := Finset.max'_mem _ _
    have hprev (g : F) : g ∈ S.erase f ↔ g < f := by
      rw [Finset.mem_erase]
      exact ⟨fun ⟨hne,hg⟩ ↦ lt_of_le_of_ne (Finset.le_max' S g hg) hne,
        fun hgf ↦ ⟨hgf.ne, hdown g f hgf hf⟩⟩
    obtain ⟨P,Q,hold⟩ := ih (S.erase f) (Finset.erase_ssubset hf)
      (fun i j h' hj ↦ (hprev i).mpr (h'.trans ((hprev j).mp hj)))
    let old (r : R) := ∃ g, g < f ∧ I r g
    have agree (r s : R) (hr : I r f) (hs : I s f) (hor : old r) (hos : old s) :
        P r * M r f = P s * M s f := by
      by_cases hrs : r = s
      · subst s
        rfl
      obtain ⟨T,Y,htr,hts,ha,hy⟩ := charts f r s hr hs hrs
      let ratio (u : R) := P u * (Y u)⁻¹
      have key (g : F) (u : R) :
          ratio u = P u * M u g * (Y u * M u g)⁻¹ := by
        simp [ratio, mul_assoc]
      have hs' : ratio s = ratio r := by
        refine prefix_propagation ha (· < f) (fun _ _ a b ↦ a.trans b)
          (fun u ↦ ratio u = ratio r) ?_ r s htr hts hor hos rfl
        intro g hg u v hu hv hug hvg hup
        have hgf := (hprev g).mpr hg
        rw [← show ratio u = ratio r from hup, key g v, key g u, hold g hgf v hvg,
          hold g hgf u hug, hy g u v hu hv hug hvg]
      have he := congrArg (fun a ↦ a * (Y r * M r f)) hs'
      rw [hy f r s htr hts hr hs] at he
      have : ratio r * (Y s * M s f) = P r * M r f := by
        rw [← hy f r s htr hts hr hs]
        simp [ratio, ← mul_assoc]
      rw [this] at he
      simpa [ratio, ← mul_assoc] using he.symm
    obtain ⟨q,hq⟩ : ∃ q : G, ∀ r, I r f → old r → P r * M r f = q := by
      by_cases hsome : ∃ r, I r f ∧ old r
      · obtain ⟨r,hr,hor⟩ := hsome
        exact ⟨P r * M r f, fun s hs hos ↦ agree s r hs hr hos hor⟩
      · exact ⟨1, fun r hr hor ↦ (hsome ⟨r,hr,hor⟩).elim⟩
    refine ⟨(fun r ↦ if old r then P r else q * (M r f)⁻¹),
      (fun g ↦ if g = f then q else Q g), ?_⟩
    intro g hg r hr
    by_cases hgf : g = f
    · subst g
      by_cases hor : old r
      · simpa [hor] using hq r hr hor
      · simp [hor]
    · have hm := Finset.mem_erase.mpr ⟨hgf,hg⟩
      have hor : old r := ⟨g, (hprev g).mp hm, hr⟩
      simpa only [ite_eq_left hor, ite_eq_right hgf] using hold g hm r hr

end Glue

open ParkingPaper

section Pivots

variable {S : Type*} [CommRing S] {U : Type*} [AddCommGroup U] [Module S U]
  {F R V : Type*} [LinearOrder F] [Fintype F] [LinearOrder V]

def freeRows (p : F → Prop) (A : (F → U) →ₗ[S] (R → U)) :
    ker A →ₗ[S] ({f // p f} → U) where
  toFun x f := x.val f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem freeRows_injective (p : F → Prop) (a : R → F → S) (M : R → F → U ≃ₗ[S] U)
    (hp : ∀ f, ¬ p f → ∃ r, IsUnit (a r f) ∧ ∀ g, g < f → ¬p g → a r g = 0) :
    Function.Injective (freeRows p (boundary a M)) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply Subtype.ext
  change x.val = 0
  by_contra hn
  let supp := Finset.univ.filter (fun f ↦ x.val f ≠ 0)
  have hne : supp.Nonempty := by
    obtain ⟨f,hf⟩ := Function.ne_iff.mp hn
    exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  let f := supp.max' hne
  have hnf : x.val f ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hne)).2
  have hnf' (g : F) (hg : x.val g ≠ 0) : ¬p g :=
    fun h ↦ hg (congrFun hx ⟨g,h⟩)
  obtain ⟨r,hu,hrow⟩ := hp f (hnf' f hnf)
  have he : ∑ g, a r g • M r g (x.val g) = 0 :=
    congrFun (mem_ker.mp x.property) r
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ _)] at he
  · exact hnf ((M r f).injective (by rw [map_zero]; exact hu.smul_eq_zero.mp he))
  · intro g _ hgf
    by_cases hnz : x.val g = 0
    · simp [hnz]
    · have hg : g ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnz⟩
      rw [hrow g (lt_of_le_of_ne (Finset.le_max' supp g hg) hgf) (hnf' g hnz), zero_smul]

def oriented (S : Type*) [CommRing S] (fac : F → Finset V) : Finset V → F → S :=
  fun t j ↦ (incidence t (fac j) : S)

variable {fac res : F → Finset V}

omit [Fintype F] [LinearOrder V] in
theorem choosePivot (sh : ShellingIntervals fac res) :
    ∃ v : PivotIndex fac res → V, ∀ j, v j ∈ fac j.val ∧ v j ∉ res j.val := by
  apply Classical.axiomOfChoice (α := PivotIndex fac res) (β := fun _ ↦ V)
    (r := fun j t ↦ t ∈ fac j.val ∧ t ∉ res j.val)
  intro j
  exact Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sh.subset _,j.property⟩)

theorem shelling_injective (sh : ShellingIntervals fac res)
    (M : Finset V → F → U ≃ₗ[S] U) :
    Function.Injective (freeRows (fun j ↦ res j = fac j) (boundary (oriented S fac) M)) := by
  obtain ⟨v,hv⟩ := choosePivot sh
  obtain ⟨htri,hdiag⟩ := ParkingPaper.shellingPivotRows _ _ fac res sh v hv
  apply freeRows_injective
  intro j hj
  let q : PivotIndex fac res := ⟨j,hj⟩
  refine ⟨(fac j).erase (v q), ?_, ?_⟩
  · change IsUnit (pivotMatrix fac res v q q : S)
    rcases hdiag q with h | h <;> rw [h] <;> simp
  · intro k hk hnk
    let w : PivotIndex fac res := ⟨k,hnk⟩
    change (pivotMatrix fac res v q w : S) = 0
    rw [htri (i := q) (j := w) hk, Int.cast_zero]

theorem shelling_bound {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (sh : ShellingIntervals fac res) (M : Finset V → F → W ≃ₗ[K] W) :
    finrank K (ker (boundary (oriented K fac) M)) ≤
      finrank K W * Fintype.card {j // res j = fac j} := by
  have h := finrank_le_finrank_of_injective (shelling_injective sh M)
  rw [fibre_finrank] at h
  exact h

theorem incidence_support (f t : Finset V) :
    (incidence t f : K) ≠ 0 ↔ ∃ x ∈ f, f.erase x = t := by
  constructor
  · intro h
    by_contra! hn
    exact h (by
      have hz : incidence t f = 0 := Finset.sum_eq_zero fun x hx ↦ ite_eq_right (hn x hx)
      rw [hz,Int.cast_zero])
  · rintro ⟨x,hx,rfl⟩
    have eq : incidence (f.erase x) f = deletionSign f x := by
      unfold incidence
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp
      · intro y hy hne
        apply ite_eq_right
        intro he
        have hmem : y ∈ f.erase x := Finset.mem_erase.mpr ⟨hne,hy⟩
        exact Finset.notMem_erase y f (he.symm ▸ hmem)
    rw [eq, deletionSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

omit [Fintype F] in
theorem attaches_through (sh : ShellingIntervals fac res) {n : ℕ}
    (size : ∀ j, (fac j).card = n) (σ : Finset V) :
    Attaches (fun t j ↦ oriented K fac t j ≠ 0) (fun t ↦ σ ⊆ t) := by
  rintro g f hgf ⟨r,hr,hg⟩ ⟨s,hs,hf⟩
  obtain ⟨x,_,rfl⟩ := (incidence_support (K := K) _ _).mp hg
  obtain ⟨y,_,rfl⟩ := (incidence_support (K := K) _ _).mp hf
  have hσg := hr.trans (Finset.erase_subset _ _)
  have hσf := hs.trans (Finset.erase_subset _ _)
  have hmiss : ¬ res f ⊆ σ := fun h ↦ (sh.first f σ hσf).mpr h g hgf hσg
  obtain ⟨z,hz,hnz⟩ := Finset.not_subset.mp hmiss
  have hzf := sh.subset f hz
  have hold : ¬ (∀ j < f, ¬ (fac f).erase z ⊆ fac j) := by
    intro h
    exact Finset.notMem_erase z (fac f) (((sh.first f _ (Finset.erase_subset _ _)).mp h) hz)
  push Not at hold
  obtain ⟨j,hj,hsub⟩ := hold
  have hsj : (fac f).erase z ⊆ fac j := hsub
  have hcard : (fac j).card = (fac f).card := (size j).trans (size f).symm
  obtain ⟨w, hw, he⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsj,by
      intro h
      have h' := congrArg Finset.card h
      rw [Finset.card_erase_of_mem hzf,hcard] at h'
      have := Finset.card_pos.mpr ⟨z,hzf⟩
      omega⟩)
  refine ⟨j,hj,(fac f).erase z,Finset.subset_erase.mpr ⟨hσf,hnz⟩,
    (incidence_support (K := K) _ _).mpr ⟨w,hw,?_⟩,
    (incidence_support (K := K) _ _).mpr ⟨z,hzf,rfl⟩⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hsj,he⟩)
  rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hzf, hcard]

end Pivots

section Cut

variable {F R W : Type*} [AddCommGroup W] [Module K W]

def splitRows (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    (q : R → Prop) [DecidablePred q] (s : Subtype q → K) (hs : ∀ r, s r ≠ 0) :
    (R → W) ≃ₗ[K] ({r // ¬q r} → W) × (Subtype q → W) :=
  let e : (R → W) ≃ₗ[K] ({r // ¬q r} → W) × (Subtype q → W) :=
    { toEquiv := (Equiv.piEquivPiSubtypeProd q (fun _ ↦ W)).trans (Equiv.prodComm _ _)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let scale (r : Subtype q) : W ≃ₗ[K] W :=
    { toFun := fun x ↦ s r • x
      invFun := fun x ↦ (s r)⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul₀ (hs r) x
      right_inv := fun x ↦ smul_inv_smul₀ (hs r) x
      map_add' := fun x y ↦ smul_add _ _ _
      map_smul' := fun c x ↦ smul_comm _ _ _ }
  e.trans (LinearEquiv.prodCongr (LinearEquiv.refl K _) (LinearEquiv.piCongrRight scale))

variable [Fintype F] (a : R → F → K) (M : R → F → W ≃ₗ[K] W)
  (q : R → Prop) (p : F → Prop) [DecidablePred p]

def cutA : ({f // ¬p f} → W) →ₗ[K] ({r // ¬q r} → W) :=
  boundary (fun r f ↦ a r.val f.val) (fun r f ↦ M r.val f.val)

def cutB : (Subtype p → W) →ₗ[K] ({r // ¬q r} → W) :=
  boundary (fun r f ↦ a r.val f.val) (fun r f ↦ M r.val f.val)

def cutC (s : Subtype q → K) : (Subtype p → W) →ₗ[K] (Subtype q → W) :=
  boundary (fun r f ↦ s r * a r.val f.val) (fun r f ↦ M r.val f.val)

theorem cut_square [DecidablePred q] (s : Subtype q → K) (hs : ∀ r, s r ≠ 0)
    (hz : ∀ r f, q r → ¬p f → a r f = 0) (x : F → W) :
    splitRows K W q s hs (boundary a M x) =
      triangular (cutA a M q p) (cutB a M q p) (cutC a M q p s)
        (splitRows K W p (fun _ ↦ 1) (fun _ ↦ one_ne_zero) x) := by
  have he (r : R) :
      boundary a M x r =
        (∑ f : {f // ¬p f}, a r f.val • M r f.val (x f.val)) +
        (∑ f : Subtype p, a r f.val • M r f.val (x f.val)) := by
    rw [add_comm]
    exact (Fintype.sum_subtype_add_sum_subtype p (fun f ↦ a r f • M r f (x f))).symm
  apply Prod.ext
  · funext r
    change boundary a M x r.val = _ + (∑ f : Subtype p,
      a r.val f.val • M r.val f.val ((1 : K) • x f.val))
    simp only [one_smul, he]
    rfl
  · funext r
    change s r • boundary a M x r.val = ∑ f : Subtype p,
      (s r * a r.val f.val) • M r.val f.val ((1 : K) • x f.val)
    have hzero : ∑ f : {f // ¬p f}, a r.val f.val • M r.val f.val (x f.val) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ by rw [hz _ _ r.property f.property, zero_smul]
    rw [he, hzero, zero_add, Finset.smul_sum]
    simp only [mul_smul, one_smul]

theorem boundary_single [DecidableEq F] (r : R) (f : F) (x : W) :
    boundary a M (Pi.single f x) r = a r f • M r f x := by
  change ∑ g, a r g • M r g ((Pi.single f x : F → W) g) = _
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ _)]
  · simp
  · intro g _ h
    simp [Pi.single_eq_of_ne h]

theorem endpointRelations_of_signed [DecidableEq R] (I : R → F → Prop)
    (hsupp : ∀ r f, I r f ↔ a r f ≠ 0)
    (hedge : ∀ f r s, I r f → I s f → r ≠ s →
      a r f + a s f = 0 ∧ ∀ t, I t f → t = r ∨ t = s) :
    EndpointRelations (boundary a M) I M := by
  classical
  intro f r s hr hs x
  by_cases hrs : r = s
  · subst s
    rw [sub_self]
    exact Submodule.zero_mem _
  have hn := (hsupp r f).mp hr
  obtain ⟨hopp,htwo⟩ := hedge f r s hr hs hrs
  refine ⟨Pi.single f ((a r f)⁻¹ • x), ?_⟩
  funext t
  rw [boundary_single, Pi.sub_apply]
  by_cases htr : t = r
  · subst t
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hrs, sub_zero, map_smul, smul_inv_smul₀ hn]
  by_cases hts : t = s
  · subst t
    rw [Pi.single_eq_of_ne htr, Pi.single_eq_same, zero_sub, map_smul,
      eq_neg_of_add_eq_zero_right hopp, neg_smul, smul_inv_smul₀ hn]
  have ht : a t f = 0 := by
    by_contra h
    exact (htwo t ((hsupp t f).mpr h)).elim htr hts
  rw [ht, zero_smul, Pi.single_eq_of_ne htr, Pi.single_eq_of_ne hts, sub_zero]

end Cut

section CutFactors

variable {R F W : Type*} [LinearOrder F] [Fintype F]
  {I : R → F → Prop} {q : R → Prop} {p : F → Prop}

theorem connected_cut (ha : Attaches I q) (hv : ∀ r, q r → ∃ f, I r f)
    (hz : ∀ r f, q r → I r f → p f) :
    ConnectedIncidence (fun (r : Subtype q) (f : Subtype p) ↦ I r.val f.val) := by
  intro test h r hr s
  have seen (u : Subtype q) : ∃ f, True ∧ I u.val f := by
    obtain ⟨f,hf⟩ := hv _ u.property
    exact ⟨f,trivial,hf⟩
  refine prefix_propagation ha (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun t ↦ ∀ ht : q t, test ⟨t,ht⟩) ?_ r.val s.val r.property s.property
      (seen r) (seen s) (fun _ ↦ hr) s.property
  intro f _ u v hu hv' huf hvf hh _
  exact h ⟨f,hz _ _ hu huf⟩ ⟨u,hu⟩ ⟨v,hv'⟩ huf hvf (hh hu)

variable [Fintype R] [DecidablePred q] [DecidablePred p]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

set_option maxHeartbeats 700000 in
theorem factors_at_cut (a : R → F → K) (M : R → F → W ≃ₗ[K] W)
    {d d₀ : ℕ} (ha : Attaches (fun r f ↦ a r f ≠ 0) q)
    (hv : ∀ r, q r → ∃ f, a r f ≠ 0) (hz : ∀ r f, q r → a r f ≠ 0 → p f)
    (r₀ : Subtype q) (s : R → K) (hs : ∀ r, q r → s r ≠ 0)
    (hedge : ∀ f r t, q r → q t → a r f ≠ 0 → a t f ≠ 0 → r ≠ t →
      s r * a r f + s t * a t f = 0 ∧
        ∀ u, q u → a u f ≠ 0 → u = r ∨ u = t)
    (hd : d + Fintype.card (Subtype q) = d₀ + Fintype.card (Subtype p) + 1)
    (hb : finrank K (ker (cutA a M q p)) ≤ finrank K W * d₀)
    (he : finrank K (ker (boundary a M)) = finrank K W * d) :
    ∃ Y : R → W ≃ₗ[K] W, ∀ g u v, q u → q v → a u g ≠ 0 → a v g ≠ 0 →
      Y u * M u g = Y v * M v g := by
  classical
  let I (r : Subtype q) (f : Subtype p) := a r.val f.val ≠ 0
  let t (r : Subtype q) := s r.val
  have ht (r : Subtype q) : t r ≠ 0 := hs _ r.property
  have hzero (r : R) (f : F) (hr : q r) (hn : ¬p f) : a r f = 0 :=
    Classical.byContradiction fun h ↦ hn (hz _ _ hr h)
  have hconn : ConnectedIncidence I := connected_cut ha hv hz
  have hcol : EndpointRelations (cutC a M q p t) I
      (fun r f ↦ M r.val f.val) := by
    refine endpointRelations_of_signed (R := Subtype q) (F := Subtype p)
      (fun r f ↦ t r * a r.val f.val) (fun r f ↦ M r.val f.val) I ?_ ?_
    · intro r f
      exact ⟨fun h ↦ mul_ne_zero (ht r) h, fun h ↦ right_ne_zero_of_mul h⟩
    · intro f r u hr hu hru
      obtain ⟨hsum,htwo⟩ := hedge _ _ _ r.property u.property hr hu (mt Subtype.ext hru)
      exact ⟨hsum,fun w hw ↦ (htwo _ w.property hw).imp Subtype.ext Subtype.ext⟩
  obtain ⟨Y,hY⟩ := local_factors_of_equality
    (splitRows K W p (fun _ ↦ 1) (fun _ ↦ one_ne_zero)) (splitRows K W q t ht)
    (cut_square a M q p t ht hzero) hconn hcol r₀ hd hb he
  refine ⟨fun r ↦ if h : q r then Y ⟨r,h⟩ else 1, ?_⟩
  intro g u v hu hv' hug hvg
  simpa only [dite_eq_left hu, dite_eq_left hv'] using
    hY ⟨g,hz _ _ hu hug⟩ ⟨u,hu⟩ ⟨v,hv'⟩ hug hvg

end CutFactors

section BaseChange

variable {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ} {fac res : Fin m → Finset V}
  (S : Type*) [CommRing S]

omit [Fintype V] in
theorem scalar_single (fac : Fin m → Finset V) (j : Fin m) (t : Finset V) :
    scalarBoundary (oriented S fac) (Pi.single j 1) t = (incidence t (fac j) : S) := by
  unfold scalarBoundary
  change ∑ k, oriented S fac t k • ((Pi.single j (1 : S) : Fin m → S) k) = _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [oriented]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]

theorem free_cycle (sh : ShellingIntervals fac res) (size : ∀ j, (fac j).card = n + 1)
    (j : {i // res i = fac i}) :
    ∃ x : ker (scalarBoundary (oriented S fac)),
      freeRows (fun i ↦ res i = fac i) (scalarBoundary (oriented S fac)) x =
        Pi.single j 1 := by
  classical
  obtain ⟨v,hv⟩ := choosePivot sh
  obtain ⟨z,hz⟩ := (nonpivot_expansion sh n size v hv j.val j.property).2
  let y : Fin m → S := Pi.single j.val 1 -
    ∑ w, (z w : S) • (Pi.single w.val.val 1 : Fin m → S)
  have hy : y ∈ ker (scalarBoundary (oriented S fac)) := by
    apply mem_ker.mpr
    funext t
    simp only [y, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, scalar_single, Pi.zero_apply, smul_eq_mul]
    rw [sub_eq_zero, hz t, Int.cast_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [Int.cast_mul, mul_comm]
  refine ⟨⟨y,hy⟩, ?_⟩
  funext i
  change y i.val = (Pi.single j (1 : S) : {i // res i = fac i} → S) i
  have hne (w : PrefixPivot fac res j.val) : i.val ≠ w.val.val := by
    intro h
    exact w.val.property (h ▸ i.property)
  simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne (hne _),
    smul_zero, Finset.sum_const_zero, sub_zero]
  by_cases hij : i = j
  · subst i
    simp
  · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (mt Subtype.ext hij)]

def scalarCyclesEquiv (sh : ShellingIntervals fac res) (size : ∀ j, (fac j).card = n + 1) :
    ker (scalarBoundary (oriented S fac)) ≃ₗ[S] ({i // res i = fac i} → S) := by
  classical
  let L := freeRows (fun i ↦ res i = fac i) (scalarBoundary (oriented S fac))
  refine LinearEquiv.ofBijective L ⟨shelling_injective sh (fun _ _ ↦ LinearEquiv.refl S S), ?_⟩
  choose x hx using free_cycle S sh size
  intro c
  refine ⟨∑ j, c j • x j, ?_⟩
  rw [map_sum]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [L, map_smul, hx]
  · intro j _ hji
    simp [L, map_smul, hx, Pi.single_eq_of_ne (Ne.symm hji)]

def integralRank (fac : Fin m → Finset V) : ℕ :=
  finrank ℤ (ker (scalarBoundary (oriented ℤ fac)))

theorem ordinary_rank [StrongRankCondition S] (sh : ShellingIntervals fac res)
    (size : ∀ j, (fac j).card = n + 1) :
    finrank S (ker (scalarBoundary (oriented S fac))) =
      Fintype.card {j // res j = fac j} := by
  rw [(scalarCyclesEquiv S sh size).finrank_eq, Module.finrank_pi]

theorem ordinary_base_change (sh : ShellingIntervals fac res)
    (size : ∀ j, (fac j).card = n + 1) :
    finrank K (ker (scalarBoundary (oriented K fac))) = integralRank fac := by
  rw [ordinary_rank K sh size, integralRank, ordinary_rank ℤ sh size]

theorem weighted_bound {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (sh : ShellingIntervals fac res) (size : ∀ j, (fac j).card = n + 1)
    (M : Finset V → Fin m → W ≃ₗ[K] W) :
    finrank K (ker (boundary (oriented K fac) M)) ≤ finrank K W * integralRank fac := by
  rw [integralRank, ordinary_rank ℤ sh size]
  exact shelling_bound sh M

end BaseChange

end B4Weighted
end
end

section

noncomputable section
namespace B3Deletion
open F1 LinearMap Module ParkingPaper
variable {V : Type*} [LinearOrder V] [Fintype V] {m d : ℕ}
  {X : Finset (Finset V)} {fac res : Fin m → Finset V}

/-- An enumeration, its actual intervals and the common facet size. -/
structure PureIntervals (X : Finset (Finset V)) (d : ℕ)
    (fac res : Fin m → Finset V) : Prop where
  intervals : ShellingIntervals fac res
  size : ∀ i, (fac i).card = d + 1
  cover : ∀ t, t ∈ X ↔ ∃ i, t ⊆ fac i
  nonempty : 0 < m

namespace PureIntervals
variable (S : PureIntervals X d fac res)
include S

omit [LinearOrder V] [Fintype V] in
theorem complex : IsComplex X := by
  refine ⟨(S.cover _).mpr ⟨⟨0, S.nonempty⟩, Finset.empty_subset _⟩, ?_⟩
  intro s hs t ht
  obtain ⟨i, hi⟩ := (S.cover _).mp hs
  exact (S.cover _).mpr ⟨i, ht.trans hi⟩

omit [LinearOrder V] [Fintype V] in
theorem member (i : Fin m) : fac i ∈ X := (S.cover _).mpr ⟨i, Finset.Subset.refl _⟩

omit [LinearOrder V] [Fintype V] in
theorem dimension : dim X = d := by
  have h : X.sup Finset.card = d + 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro t ht
      obtain ⟨i, hi⟩ := (S.cover _).mp ht
      exact (Finset.card_le_card hi).trans_eq (S.size i)
    · let i : Fin m := ⟨0, S.nonempty⟩
      rw [← S.size i]
      exact Finset.le_sup (f := Finset.card) (S.member i)
  unfold dim
  rw [h]
  omega

omit [LinearOrder V] [Fintype V] in
theorem inj : Function.Injective fac := by
  have h (i j : Fin m) (hij : i < j) : ¬ fac j ⊆ fac i :=
    ((S.intervals.first j _ (Finset.Subset.refl _)).mpr (S.intervals.subset j)) i hij
  intro i j he
  exact le_antisymm (le_of_not_gt fun hji ↦ h _ _ hji he.subset)
    (le_of_not_gt fun hij ↦ h _ _ hij he.symm.subset)

omit [Fintype V] in
theorem top_faces : faces X d = Finset.univ.image fac := by
  ext t
  rw [Bridge.mem_faces', Finset.mem_image]
  constructor
  · rintro ⟨hm, hc⟩
    obtain ⟨i, hi⟩ := (S.cover _).mp hm
    exact ⟨i, Finset.mem_univ _, (Finset.eq_of_subset_of_card_le hi
      (by rw [S.size]; omega)).symm⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨S.member i, by rw [S.size]; omega⟩

def face (i : Fin m) : faces X d :=
  ⟨fac i, by rw [S.top_faces]; exact Finset.mem_image_of_mem fac (Finset.mem_univ _)⟩

theorem boundary (x : Finset V → ℤ) (hx : x ∈ supported X d) :
    B4Weighted.scalarBoundary (B4Weighted.oriented ℤ fac) (x ∘ fac) = gbd x := by
  funext t
  rw [Bridge.gbd_eq_sum]
  change (∑ i, (incidence t (fac i) : ℤ) • x (fac i)) =
    ∑ s : Finset V, incidence t s * x s
  have hsum : ∑ s ∈ faces X d, incidence t s * x s =
      ∑ s : Finset V, incidence t s * x s := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ hs
    rw [(Bridge.mem_suppGrade _ _ _).mp hx _ hs, mul_zero]
  rw [← hsum, S.top_faces, Finset.sum_image S.inj.injOn]
  simp

def indexedCycles :
    cycles X d ≃ₗ[ℤ] ker (B4Weighted.scalarBoundary (B4Weighted.oriented ℤ fac)) :=
  let f := LinearMap.pi fun i ↦ facetEval X d (S.face i)
  let L := f.codRestrict (ker (B4Weighted.scalarBoundary (B4Weighted.oriented ℤ fac)))
    (fun x ↦ mem_ker.mpr ((S.boundary x.val x.property.1).trans (mem_ker.mp x.property.2)))
  LinearEquiv.ofBijective L (by
    constructor
    · intro x y h
      apply Subtype.ext
      funext t
      by_cases ht : t ∈ faces X d
      · rw [S.top_faces] at ht
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact congrArg (fun z : ker (B4Weighted.scalarBoundary
          (B4Weighted.oriented ℤ fac)) ↦ z.val i) h
      · rw [(Bridge.mem_suppGrade _ _ _).mp x.property.1 _ ht,
          (Bridge.mem_suppGrade _ _ _).mp y.property.1 _ ht]
    · intro y
      let x := Function.extend fac y.val (0 : Finset V → ℤ)
      have hx : x ∈ supported X d := by
        apply (Bridge.mem_suppGrade _ _ _).mpr
        intro t ht
        exact Function.extend_apply' _ _ _ (by
          rintro ⟨i, rfl⟩
          exact ht (S.face i).property)
      have he : x ∘ fac = y.val := funext fun i ↦ S.inj.extend_apply _ _ i
      have hc : x ∈ cycles X d :=
        ⟨hx, mem_ker.mpr (by rw [← S.boundary x hx, he]; exact mem_ker.mp y.property)⟩
      exact ⟨⟨_, hc⟩, Subtype.ext he⟩)

def homologyBasis : FacetBasis X d {i // res i = fac i} :=
  FacetBasis.ofReadout (fun i ↦ S.face i.val)
    (S.indexedCycles.trans (B4Weighted.scalarCyclesEquiv ℤ S.intervals S.size))
    (fun _ _ ↦ rfl)

theorem homologyBasis_face (j : {i // res i = fac i}) :
    (S.homologyBasis.face j).val = fac j.val := rfl

end PureIntervals
end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1 LinearMap
variable {V : Type} [LinearOrder V] [Fintype V] {m d : ℕ}
  {X : Finset (Finset V)} {fac res : Fin m → Finset V}

def prefixFaces (fac : Fin m → Finset V) (k : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun t ↦ ∃ i, (i : Fin m).val < k ∧ t ⊆ fac i)

theorem mem_prefixFaces (k : ℕ) (t : Finset V) :
    t ∈ prefixFaces fac k ↔ ∃ i, (i : Fin m).val < k ∧ t ⊆ fac i := by
  simp [prefixFaces]

theorem prefix_step (i : Fin m) (t : Finset V) :
    t ∈ prefixFaces fac (i.val + 1) ↔ t ∈ prefixFaces fac i.val ∨ t ⊆ fac i := by
  rw [mem_prefixFaces, mem_prefixFaces]
  constructor
  · rintro ⟨j, hj, ht⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact Or.inl ⟨j, h, ht⟩
    · exact Or.inr ((show j = i from Fin.ext h) ▸ ht)
  · rintro (⟨j, hj, ht⟩ | ht)
    · exact ⟨j, by omega, ht⟩
    · exact ⟨i, Nat.lt_succ_self _, ht⟩

theorem prefix_complex {k : ℕ} (h : 0 < k) (hk : k ≤ m) :
    IsComplex (prefixFaces fac k) := by
  refine ⟨(mem_prefixFaces _ _).mpr ⟨⟨0, by omega⟩, h, Finset.empty_subset _⟩, ?_⟩
  intro s hs t ht
  obtain ⟨i, hi, hsub⟩ := (mem_prefixFaces _ _).mp hs
  exact (mem_prefixFaces _ _).mpr ⟨i, hi, ht.trans hsub⟩

theorem prefix_support {k : ℕ} (x : Finset V → ℤ) (hx : x ∈ supp (prefixFaces fac k)) :
    x ∈ supp (prefixFaces fac (k + 1)) := by
  apply Chain.mem_supp.mpr
  intro t ht
  apply (Chain.mem_supp.mp hx) t
  intro he
  obtain ⟨i, hi, hsub⟩ := (mem_prefixFaces _ _).mp he
  exact ht ((mem_prefixFaces _ _).mpr ⟨i, by omega, hsub⟩)

theorem erase_new (S : PureIntervals X d fac res) (i : Fin m)
    {a : V} (ha : a ∉ res i) {t : Finset V} (ht : t ⊆ fac i)
    (hn : t ∉ prefixFaces fac i.val) : t.erase a ∉ prefixFaces fac i.val := by
  have hr : res i ⊆ t := (S.intervals.first i t ht).mp
    (fun j hj hs ↦ hn ((mem_prefixFaces _ _).mpr ⟨j, hj, hs⟩))
  have hne := (S.intervals.first i (t.erase a) ((Finset.erase_subset _ _).trans ht)).mpr
    (Finset.subset_erase.mpr ⟨hr, ha⟩)
  intro he
  obtain ⟨j, hj, hs⟩ := (mem_prefixFaces _ _).mp he
  exact hne j hj hs

theorem new_face_zero (S : PureIntervals X d fac res) (i : Fin m)
    {a : V} (ha : a ∉ res i) {n : ℤ} (z : cycles (prefixFaces fac (i.val + 1)) n)
    (h : ∀ t, t ⊆ fac i → a ∉ t → z.val t = 0) :
    z.val ∈ supp (prefixFaces fac i.val) := by
  apply Chain.mem_supp.mpr
  intro t ht
  by_cases ht' : t ∈ prefixFaces fac (i.val + 1)
  · have hs := ((prefix_step _ _).mp ht').resolve_left ht
    by_cases hat : a ∈ t
    · have hn := erase_new S i ha hs ht
      have he := congrFun (mem_ker.mp z.property.2) (t.erase a)
      rw [Chain.gbd_apply, Finset.sum_eq_single_of_mem a
        (Finset.mem_compl.mpr (Finset.notMem_erase _ _)), Finset.insert_erase hat] at he
      · exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by decide))
      · intro v _ hv
        have hzero : z.val (insert v (t.erase a)) = 0 := by
          by_cases hmem : insert v (t.erase a) ∈ prefixFaces fac (i.val + 1)
          · rcases (prefix_step _ _).mp hmem with hold | hcur
            · obtain ⟨j, hj, hsub⟩ := (mem_prefixFaces _ _).mp hold
              exact False.elim (hn ((mem_prefixFaces _ _).mpr
                ⟨j, hj, (Finset.subset_insert _ _).trans hsub⟩))
            · exact h _ hcur (by simp [Ne.symm hv])
          · exact (Chain.mem_supp.mp z.property.1.1) _ hmem
        rw [hzero, mul_zero]
    · exact h _ hs hat
  · exact (Chain.mem_supp.mp z.property.1.1) _ ht'

theorem cone_step (S : PureIntervals X d fac res) (i : Fin m)
    {n : ℤ} (hn : n < d) (z : cycles (prefixFaces fac (i.val + 1)) n) :
    ∃ y ∈ supported (prefixFaces fac (i.val + 1)) (n + 1),
      z.val - gbd y ∈ supp (prefixFaces fac i.val) := by
  by_cases he : res i = fac i
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, sub_zero]
    apply Chain.mem_supp.mpr
    intro t ht
    by_cases hm : t ∈ prefixFaces fac (i.val + 1)
    · have hs := ((prefix_step _ _).mp hm).resolve_left ht
      have hr : res i ⊆ t := (S.intervals.first i t hs).mp
        (fun j hj h ↦ ht ((mem_prefixFaces _ _).mpr ⟨j, hj, h⟩))
      rw [he] at hr
      exact (Chain.mem_gradeC.mp z.property.1.2) _ (by
        rw [Finset.Subset.antisymm hs hr, S.size]; omega)
    · exact (Chain.mem_supp.mp z.property.1.1) _ hm
  · obtain ⟨a, ha, hr⟩ := Finset.not_subset.mp
      (show ¬fac i ⊆ res i from fun hh ↦ he (Finset.Subset.antisymm (S.intervals.subset i) hh))
    let c : Finset V → ℤ := fun t ↦ if t ⊆ fac i ∧ a ∉ t then z.val t else 0
    have hc : c ∈ gradeC V n := by
      apply Chain.mem_gradeC.mpr
      intro t ht
      simp [c, (Chain.mem_gradeC.mp z.property.1.2) _ ht]
    have havoid : ∀ t : Finset V, a ∈ t → c t = 0 := by intro t ht; simp [c, ht]
    let y := F5.capCone a c
    have hys : y ∈ supp (prefixFaces fac (i.val + 1)) := by
      apply Chain.mem_supp.mpr
      intro t ht
      change F5.capCone a c t = 0
      rw [F5.Cone.capCone_apply]
      split_ifs with hat
      · have hns : ¬t.erase a ⊆ fac i := fun hh ↦ ht ((prefix_step _ _).mpr
          (Or.inr ((Finset.erase_subset_iff_of_mem ha).mp hh)))
        simp [c, hns]
      · rfl
    have hyg : y ∈ gradeC V (n + 1) := F5.Cone.coneFacts.cone_grade a n c hc
    have hK := prefix_complex (fac := fac) (Nat.succ_pos i.val) i.isLt
    have hw : z.val - gbd y ∈ cycles (prefixFaces fac (i.val + 1)) n :=
      ⟨(supported _ n).sub_mem z.property.1
        ⟨Chain.gbd_supp _ hK _ hys, Chain.gbd_grade n _ hyg⟩,
        mem_ker.mpr (by rw [map_sub, mem_ker.mp z.property.2, Chain.gbd_gbd, sub_zero])⟩
    refine ⟨y, ⟨hys, hyg⟩, new_face_zero S i hr ⟨_, hw⟩ ?_⟩
    intro t ht hat
    change (z.val - gbd (F5.capCone a c)) t = 0
    rw [F5.Cone.coneFacts.cone_bd a c havoid, Pi.sub_apply, Pi.sub_apply,
      F5.Cone.capCone_apply, ite_eq_right hat, sub_zero]
    simp [c, ht, hat]

theorem prefix_fill (S : PureIntervals X d fac res) {n : ℤ} (hn : n < d)
    (k : ℕ) (hk : k ≤ m) (z : cycles (prefixFaces fac k) n) :
    ∃ y ∈ supported (prefixFaces fac k) (n + 1), gbd y = z.val := by
  induction k with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    exact funext fun t ↦ ((Chain.mem_supp.mp z.property.1.1) t (by simp [mem_prefixFaces])).symm
  | succ k ih =>
    let i : Fin m := ⟨k, hk⟩
    obtain ⟨c, hc, hres⟩ := cone_step S i hn z
    have hw : z.val - gbd c ∈ cycles (prefixFaces fac k) n :=
      ⟨⟨hres, (gradeC V n).sub_mem z.property.1.2 (Chain.gbd_grade n _ hc.2)⟩,
        mem_ker.mpr (by rw [map_sub, mem_ker.mp z.property.2, Chain.gbd_gbd, sub_zero])⟩
    obtain ⟨y, hy, he⟩ := ih (by omega) ⟨_, hw⟩
    refine ⟨y + c, (supported _ _).add_mem ⟨prefix_support _ hy.1, hy.2⟩ hc, ?_⟩
    change gbd y = z.val - gbd c at he
    rw [map_add, he, sub_add_cancel]

theorem prefix_vanish (S : PureIntervals X d fac res) {n : ℤ} (hn : n < d)
    (k : ℕ) (hk : k ≤ m) (hp : 0 < k) : Subsingleton (homology (prefixFaces fac k) n) := by
  apply (Bridge.vanish_iff _ _ (prefix_complex hp hk)).mpr
  intro z hz hc
  exact prefix_fill S hn k hk ⟨z, hz, mem_ker.mpr hc⟩

theorem PureIntervals.vanish (S : PureIntervals X d fac res) (n : ℤ) (hn : n < d) :
    Subsingleton (homology X n) := by
  have he : prefixFaces fac m = X := by
    ext t
    rw [mem_prefixFaces, S.cover]
    exact ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, i.isLt, h⟩⟩
  rw [← he]
  exact prefix_vanish S hn m le_rfl S.nonempty

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1 LinearMap Module
open scoped Classical

variable {V : Type} [LinearOrder V] [Fintype V] {X : Finset (Finset V)} {p : ℤ}
  {I J R C A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype A]

def Presents (s : A → faces X p) (D : Matrix I I ℤ) : Prop :=
  rationalBasis (facetEval X p ∘ s) ∧
  Nonempty ((Dual ℤ (cycles X p) ⧸ Submodule.span ℤ (Set.range (facetEval X p ∘ s))) ≃ₗ[ℤ]
    ((I → ℤ) ⧸ range D.mulVecLin))

def GivesDeletion (X B : Finset (Finset V)) (p : ℤ) (D : Matrix I I ℤ) : Prop :=
  B ⊆ faces X p ∧ IsComplex (X \ B) ∧
  Finite (homology (X \ B) (p - 1)) ∧
  Nonempty (homology (X \ B) (p - 1) ≃ₗ[ℤ] ((I → ℤ) ⧸ range D.mulVecLin)) ∧
  ∀ n : ℤ, n ≠ p - 1 → Subsingleton (homology (X \ B) n)

def minorFaces (b : FacetBasis X p J) (marked : R ↪ J) (f : C → faces X p)
    (rows : I ↪ R) (cols : I ↪ C) :=
  Sum.elim (f ∘ cols) (offFaces b (rows.trans marked))

theorem minorPresents (b : FacetBasis X p J) (marked : R ↪ J) (f : C → faces X p)
    (neg : C → Bool) (rows : I ↪ R) (cols : I ↪ C)
    (hD : ((facetMatrix b marked f neg).submatrix rows cols).det ≠ 0) :
    Presents (minorFaces b marked f rows cols) ((facetMatrix b marked f neg).submatrix rows cols) := by
  let r := rows.trans marked
  let π := keepRows b.basis r
  let v := facetEval X p ∘ f ∘ cols
  let D := (facetMatrix b marked f neg).submatrix rows cols
  let k := remainingBasis b.basis r
  have hs : ∀ i, (π ∘ v) i = D.col i ∨ (π ∘ v) i = -D.col i := by
    intro i
    by_cases h : neg (cols i) = true
    · right
      funext j
      simp [π, r, v, D, Matrix.col, facetMatrix, keepRows_apply, h]
    · left
      funext j
      simp [π, r, v, D, Matrix.col, facetMatrix, keepRows_apply, h]
  have hc : facetEval X p ∘ minorFaces b marked f rows cols = completed π v k := by
    funext i
    cases i with
    | inl i => rfl
    | inr j =>
      change facetEval X p (b.face j.val) = (remainingBasis b.basis r j).val
      rw [remainingBasis_val, b.basis_eq]
  obtain ⟨hr, he⟩ := matrixColumnBasis D hD _ hs
  obtain ⟨e⟩ := quotient_completed π v k (keepRows_onto b.basis r)
  unfold Presents
  rw [hc]
  exact ⟨(basis_completed π v k (keepRows_onto b.basis r)).mpr hr,
    ⟨e.trans (Submodule.quotEquivOfEq _ _ he)⟩⟩

variable {m l d : ℕ} {F R₀ : Fin m → Finset V} {G T : Fin l → Finset V} {σ : Finset V}

theorem shellExtension (hX : IsComplex X) (hσ : σ.Nonempty)
    (S : PureIntervals (costar X σ) d G T)
    (s : A → faces (link X σ) ((d : ℤ) - σ.card))
    (hs : rationalBasis (facetEval (link X σ) ((d : ℤ) - σ.card) ∘ s)) :
    let a := liftFace hX σ d ∘ s
    let t := costarFace σ ∘ S.homologyBasis.face
    let B := selection a t
    Function.Injective (choiceFaces a t) ∧ B ⊆ faces X d ∧
    rationalBasis (evaluations (readCycles X B d)) ∧
    Nonempty ((Dual ℤ (cycles X d) ⧸ evaluationSpan (readCycles X B d)) ≃ₗ[ℤ]
      (Dual ℤ (cycles (link X σ) ((d : ℤ) - σ.card)) ⧸ Submodule.span ℤ
        (Set.range (facetEval (link X σ) ((d : ℤ) - σ.card) ∘ s)))) :=
  extendFromLink s hs hX hσ (S.vanish _ (by omega)) S.homologyBasis

omit [DecidableEq I] in
theorem linkPresentation (H : PureIntervals X d F R₀)
    (hσ : σ.Nonempty) (S : PureIntervals (costar X σ) d G T)
    (s : A → faces (link X σ) ((d : ℤ) - σ.card))
    (D : Matrix I I ℤ) (hs : Presents s D) :
    let a := liftFace H.complex σ d ∘ s
    let t := costarFace σ ∘ S.homologyBasis.face
    Function.Injective (choiceFaces a t) ∧ GivesDeletion X (selection a t) d D := by
  obtain ⟨hi, hsub, hb, ⟨e⟩⟩ := shellExtension H.complex hσ S s hs.1
  obtain ⟨g⟩ := hs.2
  have hv := H.vanish ((d : ℤ) - 1) (by omega)
  have hd := H.dimension.le
  have hY := deleteComplex H.complex hd (by omega) hsub
  obtain ⟨ht, hf, ⟨u⟩, hlo⟩ := deletionByBasis H.complex hd (by omega) hsub hv hb
  refine ⟨hi, hsub, hY, hf, ⟨u.trans (e.trans g)⟩, ?_⟩
  intro n hn
  rcases lt_trichotomy n (d : ℤ) with hlt | he | hgt
  · obtain ⟨j⟩ := hlo n (by omega)
    exact j.toEquiv.subsingleton_congr.mpr (H.vanish _ hlt)
  · subst n
    exact ht
  · exact vanishesAbove hY Finset.sdiff_subset hd hgt

theorem singleFactor (H : PureIntervals X d F R₀)
    (b : FacetBasis X d J) (marked : R ↪ J) (f : C → faces X d) (neg : C → Bool)
    (rows : I ↪ R) (cols : I ↪ C)
    (hD : ((facetMatrix b marked f neg).submatrix rows cols).det ≠ 0) :
    let D := (facetMatrix b marked f neg).submatrix rows cols
    let s := f ∘ cols
    let t := offFaces b (rows.trans marked)
    Function.Injective (choiceFaces s t) ∧ GivesDeletion X (selection s t) d D := by
  obtain ⟨hY, hi, _, hf, hu, hv⟩ := minorDeletion H.complex H.dimension.le (by omega)
    H.vanish b marked f neg rows cols hD
  exact ⟨hi, selection_subset _ _, hY, hf, hu, hv⟩

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1 LinearMap Module

variable {V : Type*} [LinearOrder V] [Fintype V] {X B : Finset (Finset V)} {p n : ℤ}

def restrictCycle (hX : IsComplex X) (n : ℤ) :
    cycles X n →ₗ[ℤ] ker (bd X n (n - 1)) :=
  ((LinearMap.pi fun t : faces X n ↦ (LinearMap.proj t.val).comp
    (cycles X n).subtype) : cycles X n →ₗ[ℤ] Chains X n).codRestrict _ fun x ↦ by
      apply mem_ker.mpr
      apply Bridge.extZ_injective X (n - 1)
      change Bridge.extZ X (n - 1) (bd _ _ _ (fun t ↦ x.val t.val)) = _
      rw [Bridge.extZ_bd _ hX _ _ (by omega), Bridge.extZ_surj x.property.1,
        mem_ker.mp x.property.2, map_zero]

abbrev ordinaryBoundaries (X : Finset (Finset V)) (n : ℤ) :=
  (range (bd X (n + 1) n)).comap (ker (bd X n (n - 1))).subtype

def cycleClass (hX : IsComplex X) (n : ℤ) : cycles X n →ₗ[ℤ] homology X n :=
  (ordinaryBoundaries X n).mkQ.comp (restrictCycle hX n)

theorem cycleClass_onto (hX : IsComplex X) (n : ℤ) :
    Function.Surjective (cycleClass hX n) := by
  apply (ordinaryBoundaries X n).mkQ_surjective.comp
  intro z
  have hc : Bridge.extZ X n z.val ∈ cycles X n := by
    refine ⟨Bridge.extZ_mem _ _ _, mem_ker.mpr ?_⟩
    rw [← Bridge.extZ_bd _ hX _ _ (show n = n - 1 + 1 by omega),
      mem_ker.mp z.property, map_zero]
  refine ⟨⟨_, hc⟩, Subtype.ext (funext fun t ↦ ?_)⟩
  exact Bridge.extZ_of_mem z.val t.property

theorem cycleClass_zero (hX : IsComplex X) (z : cycles X n) :
    cycleClass hX n z = 0 ↔ ∃ c : supported X (n + 1), gbd c.val = z.val := by
  rw [cycleClass, comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (∃ c, bd X (n + 1) n c = fun t ↦ z.val t.val) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨_, Bridge.extZ_mem X (n + 1) c⟩, ?_⟩
    change gbd (Bridge.extZ X (n + 1) c) = _
    rw [← Bridge.extZ_bd _ hX _ _ rfl, hc, Bridge.extZ_surj z.property.1]
  · rintro ⟨c, hc⟩
    refine ⟨fun t ↦ c.val t.val, Bridge.extZ_injective X n ?_⟩
    rw [Bridge.extZ_bd _ hX _ _ rfl, Bridge.extZ_surj c.property, hc,
      Bridge.extZ_surj z.property.1]

def topClass (hX : IsComplex X) (hd : dim X ≤ p) :
    cycles X p ≃ₗ[ℤ] homology X p :=
  LinearEquiv.ofBijective (cycleClass hX p) ⟨by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨c, hc⟩ := (cycleClass_zero hX z).mp hz
    have h : c.val = 0 := by
      have h0 : c.val ∈ (⊥ : Submodule ℤ (Finset V → ℤ)) := (le_of_eq (chain_top hd)) c.property
      simpa using h0
    exact Subtype.ext (hc.symm.trans (by rw [h, map_zero]; rfl)), cycleClass_onto hX p⟩

omit [Fintype V] in
theorem deletedDim (B : Finset (Finset V)) (hd : dim X ≤ p) : dim (X \ B) ≤ p := by
  unfold dim at *
  have h : (X \ B).sup Finset.card ≤ X.sup Finset.card := Finset.sup_mono Finset.sdiff_subset
  omega

def survivingCycles (X B : Finset (Finset V)) (p : ℤ) :
    cycles (X \ B) p →ₗ[ℤ] cycles X p :=
  Submodule.inclusion fun _ hx ↦ ⟨((supported_delete_iff _).mp hx.1).1, hx.2⟩

def topInclusion (hY : IsComplex (X \ B)) (hd : dim X ≤ p) :
    homology (X \ B) p →ₗ[ℤ] cycles X p :=
  (survivingCycles X B p).comp (topClass hY (deletedDim B hd)).symm.toLinearMap

theorem topInclusion_class (hY : IsComplex (X \ B)) (hd : dim X ≤ p)
    (z : cycles (X \ B) p) :
    (topInclusion hY hd (cycleClass hY p z)).val = z.val := by
  change ((topClass hY (deletedDim B hd)).symm (topClass hY (deletedDim B hd) z)).val = _
  rw [LinearEquiv.symm_apply_apply]

variable (hX : IsComplex X) (hY : IsComplex (X \ B)) (hB : B ⊆ faces X p)
  (hv : Subsingleton (homology X (p - 1)))

def deletedBoundary (hX : IsComplex X) (hB : B ⊆ faces X p) :
    supported X p →ₗ[ℤ] cycles (X \ B) (p - 1) :=
  (gbd.comp (supported X p).subtype).codRestrict _ fun x ↦ by
    have h := (boundaryToCycles hX p x).property
    exact ⟨by rw [chain_same hB (by omega)]; exact h.1, h.2⟩

def boundaryClass (hX : IsComplex X) (hY : IsComplex (X \ B)) (hB : B ⊆ faces X p) :
    supported X p →ₗ[ℤ] homology (X \ B) (p - 1) :=
  (cycleClass hY _).comp (deletedBoundary hX hB)

theorem boundaryClass_onto (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1))) :
    Function.Surjective (boundaryClass hX hY hB) := by
  apply (cycleClass_onto hY _).comp
  intro z
  have hz : z.val ∈ cycles X (p - 1) :=
    ⟨by rw [← chain_same hB (show p - 1 ≠ p by omega)]; exact z.property.1, z.property.2⟩
  obtain ⟨c, hc⟩ := boundary_onto hX hv ⟨_, hz⟩
  exact ⟨c, Subtype.ext (congrArg (fun z : cycles X (p - 1) ↦ z.val) hc)⟩

theorem boundaryClass_zero (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (c : supported X p) :
    boundaryClass hX hY hB c = 0 ↔ readings X B p c ∈ range (readCycles X B p) := by
  rw [boundaryClass, comp_apply, cycleClass_zero]
  change (∃ y : supported (X \ B) (p - 1 + 1), gbd y.val = gbd c.val) ↔ _
  rw [sub_add_cancel]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hyX, hyB⟩ := (supported_delete_iff _).mp y.property
    have hz : c.val - y.val ∈ cycles X p :=
      ⟨(supported X p).sub_mem c.property hyX, mem_ker.mpr (by rw [map_sub, hy, sub_self])⟩
    refine ⟨⟨_, hz⟩, funext fun b ↦ ?_⟩
    change c.val b.val - y.val b.val = c.val b.val
    rw [hyB b, sub_zero]
  · rintro ⟨z, he⟩
    have h : c.val - z.val ∈ supported (X \ B) p :=
      (supported_delete_iff _).mpr ⟨(supported X p).sub_mem c.property z.property.1,
        fun b ↦ sub_eq_zero.mpr (congrFun he b).symm⟩
    refine ⟨⟨_, h⟩, ?_⟩
    change gbd (c.val - z.val) = _
    rw [map_sub, mem_ker.mp z.property.2, sub_zero]

def readClass (X B : Finset (Finset V)) (p : ℤ) :=
  (range (readCycles X B p)).mkQ.comp (readings X B p)

theorem readClass_onto (hB : B ⊆ faces X p) :
    Function.Surjective (readClass X B p) :=
  (range (readCycles X B p)).mkQ_surjective.comp (readings_surjective hB)

theorem sameKernel (hX : IsComplex X) (hY : IsComplex (X \ B)) (hB : B ⊆ faces X p) :
    ker (readClass X B p) = ker (boundaryClass hX hY hB) := by
  ext c
  rw [mem_ker, mem_ker, boundaryClass_zero, readClass, comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

def connectingEquiv (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1))) :
    ((B → ℤ) ⧸ range (readCycles X B p)) ≃ₗ[ℤ] homology (X \ B) (p - 1) :=
  ((readClass X B p).quotKerEquivOfSurjective (readClass_onto hB)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (sameKernel hX hY hB)).trans
      ((boundaryClass hX hY hB).quotKerEquivOfSurjective (boundaryClass_onto hX hY hB hv)))

theorem connecting_lift (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1))) (c : supported X p) :
    connectingEquiv hX hY hB hv ((range (readCycles X B p)).mkQ (readings X B p c)) =
      cycleClass hY _ (deletedBoundary hX hB c) := by
  change connectingEquiv hX hY hB hv (readClass X B p c) = _
  rw [connectingEquiv, LinearEquiv.trans_apply, quotKerEquivOfSurjective_symm_apply]
  rfl

def connecting (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1))) :=
  (connectingEquiv hX hY hB hv).toLinearMap.comp (range (readCycles X B p)).mkQ

theorem deletionExact (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1))) (hd : dim X ≤ p) :
    Function.Injective (topInclusion hY hd) ∧
    range (topInclusion hY hd) = ker (readCycles X B p) ∧
    range (readCycles X B p) = ker (connecting hX hY hB hv) ∧
    Function.Surjective (connecting hX hY hB hv) := by
  refine ⟨?_, ?_, ?_, (connectingEquiv hX hY hB hv).surjective.comp
    (range (readCycles X B p)).mkQ_surjective⟩
  · intro a b he
    apply (topClass hY (deletedDim B hd)).symm.injective
    exact Subtype.ext (congrArg (fun z : cycles X p ↦ z.val) he)
  · ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact mem_ker.mpr (funext ((supported_delete_iff _).mp
        ((topClass hY (deletedDim B hd)).symm a).property.1).2)
    · intro hz
      have hy : z.val ∈ cycles (X \ B) p :=
        ⟨(supported_delete_iff _).mpr ⟨z.property.1,
          fun b ↦ congrFun (mem_ker.mp hz) b⟩, z.property.2⟩
      exact ⟨cycleClass hY p ⟨_, hy⟩, Subtype.ext (topInclusion_class hY hd _)⟩
  · ext y
    rw [mem_ker, connecting, comp_apply, LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

def homologyCharacter (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1)))
    (hb : rationalBasis (evaluations (readCycles X B p))) :
    (Dual ℤ (cycles X p) ⧸ evaluationSpan (readCycles X B p)) ≃ₗ[ℤ]
      (homology (X \ B) (p - 1) →ₗ[ℤ] AddCircle (1 : ℚ)) :=
  (Submodule.quotEquivOfEq _ _ (evaluationSpan_eq _)).trans
    ((characterEquiv _ ((finiteTarget _).mp hb).1 ((finiteTarget _).mp hb).2).trans
      ((connectingEquiv hX hY hB hv).arrowCongr (LinearEquiv.refl ℤ _)))

theorem homologyCharacter_formula (hX : IsComplex X) (hY : IsComplex (X \ B))
    (hB : B ⊆ faces X p) (hv : Subsingleton (homology X (p - 1)))
    (hb : rationalBasis (evaluations (readCycles X B p)))
    (u : Dual ℤ (cycles X p)) (c : supported X p) (x : cycles X p) (d : ℤ)
    (hd : d ≠ 0) (hx : readCycles X B p x = d • readings X B p c) :
    homologyCharacter hX hY hB hv hb ((evaluationSpan (readCycles X B p)).mkQ u)
      (cycleClass hY _ (deletedBoundary hX hB c)) = modOne ((u x : ℚ) / d) := by
  rw [← connecting_lift hX hY hB hv]
  change characterEquiv _ ((finiteTarget _).mp hb).1 ((finiteTarget _).mp hb).2
    ((range (readCycles X B p).dualMap).mkQ u)
      ((connectingEquiv hX hY hB hv).symm (connectingEquiv hX hY hB hv _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact character_formula _ _ _ u _ x d hd hx

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1 LinearMap Module
variable {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]
  [Fintype V] [Fintype W] [Fintype U]
  {X : Finset (Finset V)} {Y : Finset (Finset W)} {Z : Finset (Finset U)} {p : ℤ}

def restrictEquiv (hX : IsComplex X) (n : ℤ) :
    cycles X n ≃ₗ[ℤ] ker (bd X n (n - 1)) :=
  LinearEquiv.ofBijective (restrictCycle hX n) ⟨by
    intro x y h
    have hh : (fun t : faces X n ↦ x.val t.val) = (fun t : faces X n ↦ y.val t.val) :=
      congrArg Subtype.val h
    exact Subtype.ext ((Bridge.extZ_surj x.property.1).symm.trans
      ((congrArg (Bridge.extZ X n) hh).trans (Bridge.extZ_surj y.property.1))), by
    intro z
    have hc : Bridge.extZ X n z.val ∈ cycles X n := by
      refine ⟨Bridge.extZ_mem _ _ _, mem_ker.mpr ?_⟩
      rw [← Bridge.extZ_bd _ hX _ _ (show n = n - 1 + 1 by omega),
        mem_ker.mp z.property, map_zero]
    exact ⟨⟨_, hc⟩, Subtype.ext (funext fun t ↦ Bridge.extZ_of_mem z.val t.property)⟩⟩

def SignedFaces (X : Finset (Finset V)) (Y : Finset (Finset W)) (p : ℤ) : Prop :=
  ∃ (f : faces X p ≃ faces Y p) (a : cycles X p ≃ₗ[ℤ] cycles Y p),
    ∀ t, (∀ x, (a x).val (f t).val = x.val t.val) ∨
      (∀ x, (a x).val (f t).val = -x.val t.val)

theorem SignedFaces.trans (h : SignedFaces X Y p) (k : SignedFaces Y Z p) :
    SignedFaces X Z p := by
  obtain ⟨f, a, h⟩ := h
  obtain ⟨g, b, k⟩ := k
  refine ⟨f.trans g, a.trans b, fun t ↦ ?_⟩
  rcases h t with hp | hm <;> rcases k (f t) with kp | km
  · exact Or.inl (fun x ↦ (kp _).trans (hp x))
  · exact Or.inr (fun x ↦ (km _).trans (congrArg Neg.neg (hp x)))
  · exact Or.inr (fun x ↦ (kp _).trans (hm x))
  · exact Or.inl (fun x ↦ (km _).trans ((congrArg Neg.neg (hm x)).trans (neg_neg _)))

theorem SignedFaces.symm (h : SignedFaces X Y p) : SignedFaces Y X p := by
  obtain ⟨f, a, h⟩ := h
  refine ⟨f.symm, a.symm, fun t ↦ ?_⟩
  rcases h (f.symm t) with hp | hm
  · exact Or.inl fun y ↦ by simpa using (hp (a.symm y)).symm
  · exact Or.inr fun y ↦ by simpa using (congrArg Neg.neg (hm (a.symm y))).symm

theorem signedOfChains (hX : IsComplex X) (hY : IsComplex Y)
    (f : faces X p ≃ faces Y p) (c : Chains X p ≃ₗ[ℤ] Chains Y p)
    (g : Chains X (p - 1) ≃ₗ[ℤ] Chains Y (p - 1))
    (h : ∀ x, bd Y p (p - 1) (c x) = g (bd X p (p - 1) x))
    (hs : ∀ t, (∀ x, c x (f t) = x t) ∨ (∀ x, c x (f t) = -x t)) :
    SignedFaces X Y p := by
  let C := ker (bd X p (p - 1))
  let D := ker (bd Y p (p - 1))
  let m : C →ₗ[ℤ] D := (c.toLinearMap.comp C.subtype).codRestrict D fun z ↦ by
    apply mem_ker.mpr
    change bd Y p (p - 1) (c z.val) = 0
    rw [h, mem_ker.mp z.property, map_zero]
  have hm : Function.Bijective m := by
    refine ⟨fun _ _ he ↦ Subtype.ext (c.injective (congrArg Subtype.val he)), ?_⟩
    intro z
    obtain ⟨y, hy⟩ := c.surjective z.val
    have hy' : y ∈ C := by
      apply mem_ker.mpr
      apply g.injective
      rw [← h, hy, mem_ker.mp z.property, map_zero]
    exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩
  let a := ((restrictEquiv hX p).trans (LinearEquiv.ofBijective m hm)).trans
    (restrictEquiv hY p).symm
  have ha (x) : (restrictEquiv hY p (a x)).val = c (restrictEquiv hX p x).val := by
    simp only [a, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨f, a, fun t ↦ ?_⟩
  rcases hs t with hp | hn
  · exact Or.inl (fun x ↦ (congrFun (ha x) (f t)).trans (hp _))
  · exact Or.inr (fun x ↦ (congrFun (ha x) (f t)).trans (hn _))

open F10.Stellar F4.RelChain

theorem signedPush (f : V ↪o W) (hX : IsComplex X) (n : ℤ) :
    SignedFaces (F10.push f X) X n := by
  apply signedOfChains ((push_isComplex_iff f X).mpr hX) hX
    (pfaceEquiv f X n).symm (pchainEquiv f X n) (pchainEquiv f X (n - 1))
    (fun x ↦ (bd_pchainEquiv f X n (n - 1) x).symm)
  intro t
  left
  intro x
  exact congrArg x ((pfaceEquiv f X n).apply_symm_apply t)

theorem signedRelabel (e : V ≃ W) (hX : IsComplex X)
    (hY : IsComplex (F4.relabel e X)) (n : ℤ) :
    SignedFaces X (F4.relabel e X) n := by
  apply signedOfChains hX hY (faceEquiv e X n) (chainEquiv e X n)
    (chainEquiv e X (n - 1)) (bd_chainEquiv e X n (n - 1))
  intro t
  rcases mul_self_eq_one_iff.mp (relSign_mul_self e t.val) with hp | hm
  · left
    intro x
    rw [chainEquiv_apply_fe, hp, one_mul]
  · right
    intro x
    rw [chainEquiv_apply_fe, hm, neg_one_mul]

theorem signedIso (hX : IsComplex X) (h : F11.SimpIso X Y) (n : ℤ) :
    SignedFaces X Y n := by
  obtain ⟨e, he⟩ := h
  have hY := (F11.Iso.isComplex_of_map X Y e he).mp hX
  obtain ⟨hx, hy, eq⟩ := (F11.Iso.isSimpIsoMap_iff_relabel X Y e).mp he
  have reduce {T : Type} [LinearOrder T] [Fintype T] (K : Finset (Finset T))
      (hK : IsComplex K) (hk : ∀ t ∈ K, t ⊆ F11.verts K) :
      IsComplex (F11.Iso.res K) ∧ SignedFaces K (F11.Iso.res K) n := by
    let f := OrderEmbedding.subtype (fun x ↦ x ∈ F11.verts K)
    have hm : F10.push f (F11.Iso.res K) = K := F11.Iso.push_res K hk
    have hc := (push_isComplex_iff f (F11.Iso.res K)).mp (by rw [hm]; exact hK)
    exact ⟨hc, by simpa only [hm] using signedPush f hc n⟩
  obtain ⟨cx, sx⟩ := reduce X hX hx
  obtain ⟨cy, sy⟩ := reduce Y hY hy
  refine sx.trans (SignedFaces.trans ?_ sy.symm)
  rw [← eq]
  exact signedRelabel e cx (by rw [eq]; exact cy) n

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1 LinearMap Module F2 F2.JoinChain
variable {V W J H : Type*} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
  {K : Finset (Finset V)} {L : Finset (Finset W)} {p q : ℤ}

def joinFacet (s : faces K p) (t : faces L q) : faces (F2.join K L) (p + q + 1) :=
  ⟨joinFace s.val t.val, by
    obtain ⟨hs, hc⟩ := (Bridge.mem_faces' _ _ _).mp s.property
    obtain ⟨ht, hd⟩ := (Bridge.mem_faces' _ _ _).mp t.property
    rw [Bridge.mem_faces', joinFace_mem_join, card_joinFace]
    exact ⟨⟨hs, ht⟩, by omega⟩⟩

def joinCycle (x : cycles K p) (y : cycles L q) : cycles (F2.join K L) (p + q + 1) :=
  ⟨joinChain x.val y.val, by
    refine ⟨mem_sg.mpr ?_, mem_ker.mpr ?_⟩
    · intro u hu
      obtain ⟨hx, hc⟩ := mem_sg.mp x.property.1 (joinL u) (left_ne_zero_of_mul hu)
      obtain ⟨hy, hd⟩ := mem_sg.mp y.property.1 (joinR u) (right_ne_zero_of_mul hu)
      have h := card_joinL_add u
      exact ⟨(mem_join K L u).mpr ⟨hx, hy⟩, by omega⟩
    · rw [gbd_joinChain, mem_ker.mp x.property.2, mem_ker.mp y.property.2]
      funext u
      simp [joinChain]⟩

theorem joinCycle_apply (x : cycles K p) (y : cycles L q) (s : Finset V) (t : Finset W) :
    (joinCycle x y).val (joinFace s t) = x.val s * y.val t := by
  change joinChain x.val y.val (joinFace s t) = _
  rw [joinChain, joinL_joinFace, joinR_joinFace]

variable (hK : dim K ≤ p) (hL : dim L ≤ q)
  (z : cycles (F2.join K L) (p + q + 1))

include hK hL in
theorem joinSupport (s : Finset V) (t : Finset W) (h : z.val (joinFace s t) ≠ 0) :
    (s ∈ K ∧ (s.card : ℤ) = p + 1) ∧ (t ∈ L ∧ (t.card : ℤ) = q + 1) := by
  obtain ⟨he, hc⟩ := mem_sg.mp z.property.1 _ h
  obtain ⟨hs, ht⟩ := (joinFace_mem_join _ _ _ _).mp he
  rw [card_joinFace] at hc
  have := card_le_of_dim hK hs
  have := card_le_of_dim hL ht
  exact ⟨⟨hs, by omega⟩, ⟨ht, by omega⟩⟩

include hK hL in
theorem joinBoundary (s : Finset V) (t : Finset W) :
    gbd (fun u ↦ z.val (joinFace u t)) s = 0 ∧ gbd (fun v ↦ z.val (joinFace s v)) t = 0 := by
  have he := congrFun (mem_ker.mp z.property.2) (joinFace s t)
  rw [gbd_joinFace, Pi.zero_apply] at he
  by_cases h : (t.card : ℤ) = q + 1
  · have hr : gbd (fun v ↦ z.val (joinFace s v)) t = 0 := by
      rw [Chain.gbd_apply]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      suffices hz : z.val (joinFace s (insert v t)) = 0 by rw [hz, mul_zero]
      by_contra hn
      have hc := (joinSupport hK hL z _ _ hn).2.2
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hv)] at hc
      omega
    rw [hr, mul_zero, add_zero] at he
    exact ⟨he, hr⟩
  · have hl : gbd (fun u ↦ z.val (joinFace u t)) s = 0 := by
      rw [Chain.gbd_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      suffices hz : z.val (joinFace (insert u s) t) = 0 by rw [hz, mul_zero]
      by_contra hn
      exact h (joinSupport hK hL z _ _ hn).2.2
    rw [hl, zero_add] at he
    exact ⟨hl, (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by decide))⟩

def leftSlice (hK : dim K ≤ p) (hL : dim L ≤ q)
    (z : cycles (F2.join K L) (p + q + 1)) (t : Finset W) : cycles K p :=
  ⟨fun s ↦ z.val (joinFace s t), mem_sg.mpr (fun s h ↦ (joinSupport hK hL z s t h).1),
    mem_ker.mpr (funext fun s ↦ (joinBoundary hK hL z s t).1)⟩

def rightSlice (hK : dim K ≤ p) (hL : dim L ≤ q)
    (z : cycles (F2.join K L) (p + q + 1)) (s : Finset V) : cycles L q :=
  ⟨fun t ↦ z.val (joinFace s t), mem_sg.mpr (fun t h ↦ (joinSupport hK hL z s t h).2),
    mem_ker.mpr (funext fun t ↦ (joinBoundary hK hL z s t).2)⟩

variable (a : FacetBasis K p J) (b : FacetBasis L q H)
def joinReadings : cycles (F2.join K L) (p + q + 1) →ₗ[ℤ] (J × H → ℤ) :=
  LinearMap.pi fun i ↦ facetEval _ _ (joinFacet (a.face i.1) (b.face i.2))

theorem joinReadings_apply (i : J × H) :
    joinReadings a b z i = z.val (joinFace (a.face i.1).val (b.face i.2).val) := rfl

include hK hL in
theorem joinReadings_inj : Function.Injective (joinReadings a b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have hl (j : H) : leftSlice hK hL c (b.face j).val = 0 := by
    apply a.readout.injective
    rw [map_zero]
    funext i
    rw [a.readout_apply]
    exact congrFun hc (i, j)
  have hr (s : Finset V) : rightSlice hK hL c s = 0 := by
    apply b.readout.injective
    rw [map_zero]
    funext j
    rw [b.readout_apply]
    exact congrArg (fun u : cycles K p ↦ u.val s) (hl j)
  apply Subtype.ext
  funext t
  change c.val t = 0
  rw [← joinFace_joinL_joinR t]
  exact congrArg (fun u : cycles L q ↦ u.val (joinR t)) (hr (joinL t))

variable [Fintype J] [Fintype H] [DecidableEq J] [DecidableEq H]

omit [Fintype J] [Fintype H] in
theorem joinReadings_unit (i : J × H) :
    joinReadings a b (joinCycle (a.unitCycle i.1) (b.unitCycle i.2)) = Pi.single i 1 := by
  funext j
  rw [joinReadings_apply, joinCycle_apply, FacetBasis.unitCycle_apply,
    FacetBasis.unitCycle_apply]
  by_cases he : i = j
  · subst j
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm he)]
    by_cases hl : i.1 = j.1
    · have hr : i.2 ≠ j.2 := fun h ↦ he (Prod.ext hl h)
      simp [hr]
    · simp [hl]

theorem joinReadings_onto : Function.Surjective (joinReadings a b) := by
  intro y
  refine ⟨∑ i : J × H, y i • joinCycle (a.unitCycle i.1) (b.unitCycle i.2), ?_⟩
  rw [map_sum]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul, joinReadings_unit a b i]
    simp
  · intro j _ hj
    rw [map_smul, joinReadings_unit a b j]
    simp [Pi.single_eq_of_ne (Ne.symm hj)]

def productBasis (hK : dim K ≤ p) (hL : dim L ≤ q)
    (a : FacetBasis K p J) (b : FacetBasis L q H) :
    FacetBasis (F2.join K L) (p + q + 1) (J × H) :=
  FacetBasis.ofReadout (fun i ↦ joinFacet (a.face i.1) (b.face i.2))
    (LinearEquiv.ofBijective _ ⟨joinReadings_inj hK hL a b, joinReadings_onto a b⟩)
    (fun _ _ ↦ rfl)

theorem product_unit (i : J × H) :
    (productBasis hK hL a b).unitCycle i = joinCycle (a.unitCycle i.1) (b.unitCycle i.2) := by
  apply joinReadings_inj hK hL a b
  rw [joinReadings_unit]
  have he := (productBasis hK hL a b).readout.apply_symm_apply (Pi.single i 1)
  funext j
  rw [joinReadings_apply]
  exact ((FacetBasis.readout_apply _ _ j).symm.trans (congrFun he j))

theorem product_coefficient (s : faces K p) (t : faces L q) (i : J × H) :
    (productBasis hK hL a b).basis.equivFun (facetEval _ _ (joinFacet s t)) i =
      a.basis.equivFun (facetEval _ _ s) i.1 * b.basis.equivFun (facetEval _ _ t) i.2 := by
  rw [FacetBasis.coefficient, FacetBasis.coefficient, FacetBasis.coefficient, product_unit]
  exact joinCycle_apply _ _ _ _

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1
open scoped Classical Kronecker

structure Realization {R C : Type} (M : Matrix R C ℤ) where
  V : Type
  [order : LinearOrder V]
  [finiteV : Fintype V]
  X : Finset (Finset V)
  p : ℤ
  complex : IsComplex X
  dimension : dim X = p
  J : Type
  [finiteJ : Fintype J]
  b : FacetBasis X p J
  mark : R ↪ J
  f : C → faces X p
  neg : C → Bool
  matrix : facetMatrix b mark f neg = M

attribute [instance] Realization.order Realization.finiteV Realization.finiteJ

namespace Realization
variable {R C S D : Type} {M : Matrix R C ℤ} {N : Matrix S D ℤ}
  (A : Realization M) (B : Realization N)

def tensor : Realization (M ⊗ₖ N) where
  V := A.V ⊕ₗ B.V
  X := F2.join A.X B.X
  p := A.p + B.p + 1
  complex := F2.JoinLinks.isComplex_join' A.X B.X A.complex B.complex
  dimension := by
    rw [F2.JoinLinks.dim_join _ _ A.complex.1 B.complex.1, A.dimension, B.dimension]
  J := A.J × B.J
  b := productBasis A.dimension.le B.dimension.le A.b B.b
  mark := A.mark.prodMap B.mark
  f := fun i ↦ joinFacet (A.f i.1) (B.f i.2)
  neg := fun i ↦ xor (A.neg i.1) (B.neg i.2)
  matrix := by
    ext ⟨r, s⟩ ⟨c, d⟩
    rw [Matrix.kronecker_apply, ← congrFun (congrFun A.matrix r) c,
      ← congrFun (congrFun B.matrix s) d]
    cases hc : A.neg c <;> cases hd : B.neg d <;>
      simp [facetMatrix, product_coefficient, hc, hd]

theorem tensor_complex : (A.tensor B).X = F2.join A.X B.X := rfl

theorem tensor_degree : (A.tensor B).p = A.p + B.p + 1 := rfl

end Realization
end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1 ParkingShelling
open scoped Classical

def HasIntervals {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (fac res : Fin m → Finset V), PureIntervals X d fac res

section Transfer
variable {A V : Type} [LinearOrder V] [Fintype V]

def finiteModel (e : V ↪ A) (K : Set (Finset A)) : Finset (Finset V) :=
  Finset.univ.filter fun t ↦ t.map e ∈ K

omit [LinearOrder V] in
theorem finiteModel_mem (e : V ↪ A) (K : Set (Finset A)) (t : Finset V) :
    t ∈ finiteModel e K ↔ t.map e ∈ K := by simp [finiteModel]

theorem finiteModel_costar (e : V ↪ A) (K : Set (Finset A)) (σ : Finset V) :
    finiteModel e (Costar K (σ.map e)) = costar (finiteModel e K) σ := by
  ext t
  rw [finiteModel_mem, costar, Finset.mem_filter, finiteModel_mem]
  simp [Costar, Finset.map_subset_map]

theorem enumerateOrder {P : Type} [Fintype P] (r : P → P → Prop)
    [IsStrictTotalOrder P r] :
    ∃ u : Fin (Fintype.card P) ≃ P, ∀ i j, r (u i) (u j) ↔ i < j := by
  let : LinearOrder P := linearOrderOfSTO r
  let u := monoEquivOfFin P rfl
  exact ⟨u.toEquiv, fun i j ↦ show u i < u j ↔ i < j from u.lt_iff_lt⟩

theorem shellingModel {K : Set (Finset A)} {before : Finset A → Finset A → Prop}
    {d : ℕ} (H : Shelling K before d) (e : V ↪ A)
    (cover : ∀ t ∈ K, ∃ s : Finset V, s.map e = t) : HasIntervals (finiteModel e K) d := by
  let P := {s : Finset V // IsFacet K (s.map e)}
  let r : P → P → Prop := fun s t ↦ before (s.val.map e) (t.val.map e)
  let : IsStrictTotalOrder P r := {
    irrefl := fun s ↦ H.irreflexive _ s.property
    trans := fun s t u ↦ H.transitive _ _ _ s.property t.property u.property
    toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {s t} ↦ by
      by_cases h : s = t
      · exact Or.inr (Or.inl h)
      exact (H.total _ _ s.property t.property
        (fun he ↦ h (Subtype.ext (Finset.map_injective _ he)))).imp_right Or.inr }
  let : Fintype P := Fintype.ofFinite P
  obtain ⟨u, hu⟩ := enumerateOrder r
  let fac (i : Fin (Fintype.card P)) := (u i).val
  have hfac (i) : IsFacet K ((fac i).map e) := (u i).property
  have hbefore (i j) : before ((fac i).map e) ((fac j).map e) ↔ i < j :=
    hu i j
  have hall (t) (ht : IsFacet K t) : ∃ i, (fac i).map e = t := by
    obtain ⟨s, hs⟩ := cover t ht.1
    obtain ⟨i, hi⟩ := u.surjective ⟨s, by rw [hs]; exact ht⟩
    exact ⟨i, by simp only [fac, hi]; exact hs⟩
  have hres (i) : ∃ s : Finset V, s ⊆ fac i ∧ ∀ t ⊆ fac i,
      IsFirst K before ((fac i).map e) (t.map e) ↔ s ⊆ t := by
    obtain ⟨R, hs, hr⟩ := H.intervals _ (hfac i)
    obtain ⟨s, rfl⟩ := cover R (H.closed _ (hfac i).1 R hs)
    exact ⟨s, Finset.map_subset_map.mp hs, fun t ht ↦
      (hr _ (Finset.map_subset_map.mpr ht)).trans Finset.map_subset_map⟩
  choose res hsub hfirst using hres
  refine ⟨_, fac, res, ⟨⟨hsub, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro i t ht
    rw [← hfirst i t ht]
    constructor
    · intro hn
      refine ⟨hfac i, Finset.map_subset_map.mpr ht, ?_⟩
      rintro ⟨q, hq, hb, hqt⟩
      obtain ⟨j, rfl⟩ := hall _ hq
      exact hn j ((hbefore j i).mp hb) (Finset.map_subset_map.mp hqt)
    · intro he j hj h
      exact he.2.2 ⟨_, hfac j, (hbefore j i).mpr hj, Finset.map_subset_map.mpr h⟩
  · intro i
    have h := H.pureDimension.2 _ (hfac i)
    rw [Finset.card_map] at h
    omega
  · intro t
    rw [finiteModel_mem]
    constructor
    · intro ht
      obtain ⟨Q, hQ, htQ, _⟩ := H.covered _ ht
      obtain ⟨i, rfl⟩ := hall _ hQ
      exact ⟨i, Finset.map_subset_map.mp htQ⟩
    · rintro ⟨i, ht⟩
      exact H.closed _ (hfac i).1 _ (Finset.map_subset_map.mpr ht)
  · obtain ⟨Q, hQ⟩ := H.pureDimension.1
    obtain ⟨i, _⟩ := hall _ hQ
    exact Nat.zero_lt_of_lt i.isLt

end Transfer
namespace Parking
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs)

theorem ordinary_colours : Fintype.card (Fin (0 + 1)) = 1 := Fintype.card_fin _

theorem ordinary_compatibility (a b : B →₀ ℝ) (k l : Fin (0 + 1)) :
    Compatible χ (Sum.inr (a, k) : Label B 0) (.inr (b, l)) ↔
      0 ≤ E χ a b ∧ 0 ≤ E χ b a := by
  have he : k = l := by omega
  simp [Compatible, he]

structure Vertex (χ : F9.Bicolouring cs) where
  point : Point B 0
  valid : point ∈ vertices (parking χ false 0)

def embed : Vertex χ ↪ Point B 0 :=
  ⟨Vertex.point, by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl⟩

theorem pointsFinite : (vertices (parking χ false 0)).Finite := by
  let lab : B ⊕ (W × B × Fin (0 + 1)) → Label B 0 := Sum.elim Sum.inl
    fun u ↦ Sum.inr (F9.CoxeterSystem.geometricRepresentation cs u.1
      (F9.simpleRoot u.2.1), u.2.2)
  let imagePoint (u : W × (B ⊕ (W × B × Fin (0 + 1)))) : Point B 0 :=
    (lab u.2, F9.CoxeterSystem.geometricRepresentation cs u.1 (ParkingShelling.lambda χ (lab u.2)))
  apply (Set.finite_range imagePoint).subset
  rintro p ⟨Q, ⟨f, w, hf, _, rfl⟩, hp⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  have h := hf.1 a ha
  rcases a with i | ⟨v, k⟩
  · exact ⟨(w, Sum.inl i), rfl⟩
  · change v ∈ F9.positiveRoots cs at h
    obtain ⟨u, i, rfl⟩ := h.1
    exact ⟨(w, Sum.inr (u, i, k)), rfl⟩

instance vertexFinite : Finite (Vertex χ) := by
  let : Finite (vertices (parking χ false 0)) := (pointsFinite χ).to_subtype
  exact Finite.of_injective (fun v : Vertex χ ↦
    (⟨v.point, v.valid⟩ : vertices (parking χ false 0))) fun _ _ h ↦
      (embed χ).injective (congrArg Subtype.val h)

instance vertexFintype : Fintype (Vertex χ) := Fintype.ofFinite _
instance vertexOrder : LinearOrder (Vertex χ) :=
  LinearOrder.lift' (Fintype.equivFin (Vertex χ)) (Fintype.equivFin _).injective

def complex := finiteModel (embed χ) (parking χ false 0)

theorem represent (Q : Finset (Point B 0)) (hQ : Q ∈ parking χ false 0) :
    ∃ s : Finset (Vertex χ), s.map (embed χ) = Q := by
  let f : Q ↪ Vertex χ :=
    ⟨fun p ↦ ⟨p.val, Q, hQ, p.property⟩, fun _ _ h ↦ Subtype.ext (congrArg Vertex.point h)⟩
  refine ⟨Q.attach.map f, ?_⟩
  rw [Finset.map_map]
  ext p
  rw [Finset.mem_map]
  exact ⟨fun ⟨q, _, h⟩ ↦ (show q.val = p from h) ▸ q.property,
    fun hp ↦ ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩

theorem orders {d : ℕ} (hd : Fintype.card B = d + 1) :
    HasIntervals (complex χ) d ∧ ∀ σ ∈ complex χ, σ.Nonempty →
      HasIntervals (costar (complex χ) σ) d := by
  obtain ⟨_, _, _, _, _, _, H, hcost⟩ := prescribed62_exists χ 0 false
  have he : (Fintype.card B : ℤ) - 1 = d := by omega
  rw [he] at H
  refine ⟨shellingModel H (embed χ) (represent χ), ?_⟩
  intro σ hσ hn
  have hm := (finiteModel_mem _ _ _).mp hσ
  obtain ⟨_, _, _, hs⟩ := hcost _ hm hn.map
  rw [he] at hs
  rw [complex, ← finiteModel_costar]
  exact shellingModel hs (embed χ) (fun Q hQ ↦ represent χ _ hQ.1)

def negLabels (S : Finset B) : Finset (Label B 0) := S.image Sum.inl

theorem negativeFace (S : Finset B) : LabelFace χ (negLabels S) := by
  constructor
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    trivial
  · intro a ha b hb h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact fun hij ↦ h (congrArg Sum.inl hij)

theorem negMem (S : Finset B) : pointFace χ (negLabels S) 1 ∈ parking χ false 0 :=
  ⟨_, _, negativeFace χ S, by simp, rfl⟩

def separator (S : Finset B) := (represent χ _ (negMem χ S)).choose

theorem separator_map (S : Finset B) :
    (separator χ S).map (embed χ) = pointFace χ (negLabels S) 1 :=
  (represent χ _ (negMem χ S)).choose_spec

theorem separator_face (S : Finset B) : separator χ S ∈ complex χ :=
  (finiteModel_mem _ _ _).mpr (by rw [separator_map]; exact negMem χ S)

theorem separator_card (S : Finset B) : (separator χ S).card = S.card := by
  rw [← Finset.card_map (f := embed χ), separator_map, pointFace,
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), negLabels,
    Finset.card_image_of_injective _ Sum.inl_injective]

end Parking
end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion
open F1 LinearMap Module
open scoped Classical Kronecker
variable {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
  {X : Finset (Finset V)} {Y : Finset (Finset W)} {p q : ℤ}
  {I A : Type} [Fintype I] [Fintype A]

theorem transferFamily (hX : IsComplex X) (h : F11.SimpIso X Y) (hp : p = q)
    {s : A → faces X p} (hb : rationalBasis (facetEval X p ∘ s)) :
    ∃ f : faces X p ≃ faces Y q, rationalBasis (facetEval Y q ∘ f ∘ s) ∧
      Nonempty ((Dual ℤ (cycles Y q) ⧸ Submodule.span ℤ (Set.range (facetEval Y q ∘ f ∘ s)))
        ≃ₗ[ℤ] (Dual ℤ (cycles X p) ⧸ Submodule.span ℤ (Set.range (facetEval X p ∘ s)))) := by
  subst q
  obtain ⟨f, a, ha⟩ := signedIso hX h p
  let e := a.dualMap
  let v := facetEval X p ∘ s
  let w := facetEval Y p ∘ f ∘ s
  let P := Submodule.span ℤ (Set.range w)
  let Q := Submodule.span ℤ (Set.range v)
  have hmap : P.map e.toLinearMap = Q := by
    rw [show P = Submodule.span ℤ (Set.range w) from rfl,
      Submodule.map_span, ← Set.range_comp]
    apply span_signed
    intro i
    rcases ha (s i) with hpos | hneg
    · exact Or.inl (LinearMap.ext (fun x ↦ hpos x))
    · exact Or.inr (LinearMap.ext (fun x ↦ hneg x))
  have hiff (x) : x ∈ P ↔ e x ∈ Q := by
    rw [← hmap]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ ↦ (e.injective he) ▸ hy⟩
  obtain ⟨u⟩ := quotientComparison LinearMap.id e.toLinearMap
    Function.surjective_id e.surjective P Q hiff
  refine ⟨f, ?_, ⟨u⟩⟩
  obtain ⟨hr, hf⟩ := (rationalBasis_iff v).mp hb
  exact (rationalBasis_iff w).mpr
    ⟨hr.trans e.finrank_eq.symm, Finite.of_injective u u.injective⟩

theorem transferPresents (hX : IsComplex X) (h : F11.SimpIso X Y) (hp : p = q)
    {s : A → faces X p} {D : Matrix I I ℤ} (hs : Presents s D) :
    ∃ f : faces X p ≃ faces Y q, Presents (f ∘ s) D := by
  obtain ⟨f, hb, ⟨u⟩⟩ := transferFamily hX h hp hs.1
  obtain ⟨g⟩ := hs.2
  exact ⟨f, hb, ⟨u.trans g⟩⟩

def Selected (X : Finset (Finset V)) (σ : Finset V) (B : Finset (Finset V))
    (d : ℕ) (s : A → faces Y p) : Prop :=
  ∃ (hX : IsComplex X) (m : ℕ) (F T : Fin m → Finset V)
    (S : PureIntervals (costar X σ) d F T)
    (f : faces Y p ≃ faces (link X σ) ((d : ℤ) - σ.card)),
    let u := liftFace hX σ d ∘ f ∘ s
    let v := costarFace σ ∘ S.homologyBasis.face
    B = selection u v ∧ Function.Injective (choiceFaces u v)

variable {R C R' C' J : Type} [Fintype J] [DecidableEq I]
  {M : Matrix R C ℤ} {N : Matrix R' C' ℤ}

theorem Realization.minor {d : ℕ} {σ : Finset V} (H : HasIntervals X d)
    (hn : σ.Nonempty) (S : HasIntervals (costar X σ) d)
    (A : Realization M) (hp : A.p = (d : ℤ) - σ.card)
    (h : F11.SimpIso A.X (link X σ)) (rows : I ↪ R) (cols : I ↪ C)
    (hD : (M.submatrix rows cols).det ≠ 0) :
    ∃ B, Selected X σ B d (minorFaces A.b A.mark A.f rows cols) ∧
      GivesDeletion X B d (M.submatrix rows cols) := by
  obtain ⟨_, _, _, H⟩ := H
  obtain ⟨_, _, _, S⟩ := S
  have hs := minorPresents A.b A.mark A.f A.neg rows cols (by rw [A.matrix]; exact hD)
  rw [A.matrix] at hs
  obtain ⟨f, ht⟩ := transferPresents A.complex h hp hs
  obtain ⟨hi, hg⟩ := linkPresentation H hn S _ _ ht
  exact ⟨_, ⟨H.complex, _, _, _, S, f, rfl, hi⟩, hg⟩

namespace Parking
variable {T G : Type} [Fintype T] [Group G] {K : CoxeterMatrix T}
  {cs : CoxeterSystem K G} [Finite G] (χ : F9.Bicolouring cs) {d : ℕ}

theorem dimension (hd : Fintype.card T = d + 1) :
    IsComplex (complex χ) ∧ dim (complex χ) = d := by
  obtain ⟨_, _, _, H⟩ := (orders χ hd).1
  exact ⟨H.complex, H.dimension⟩

def realization (hd : Fintype.card T = d + 1) (b : FacetBasis (complex χ) d J)
    (marked : R ↪ J) (f : C → faces (complex χ) d) (neg : C → Bool) :
    Realization (facetMatrix b marked f neg) where
  V := Vertex χ
  X := complex χ
  p := d
  complex := (dimension χ hd).1
  dimension := (dimension χ hd).2
  J := J
  b := b
  mark := marked
  f := f
  neg := neg
  matrix := rfl

theorem oneFactor (hd : Fintype.card T = d + 1) (b : FacetBasis (complex χ) d J)
    (marked : R ↪ J) (f : C → faces (complex χ) d) (neg : C → Bool)
    (rows : I ↪ R) (cols : I ↪ C)
    (hD : ((facetMatrix b marked f neg).submatrix rows cols).det ≠ 0) :
    let D := (facetMatrix b marked f neg).submatrix rows cols
    let s := f ∘ cols
    let t := offFaces b (rows.trans marked)
    Function.Injective (choiceFaces s t) ∧ GivesDeletion (complex χ) (selection s t) d D := by
  obtain ⟨_, _, _, H⟩ := (orders χ hd).1
  exact singleFactor H b marked f neg rows cols hD

theorem complete (hd : Fintype.card T = d + 1) (S : Finset T) (hn : S.Nonempty)
    (A : Realization M) (hp : A.p = (d : ℤ) - S.card)
    (h : F11.SimpIso A.X (link (complex χ) (separator χ S)))
    (rows : I ↪ R) (cols : I ↪ C) (hD : (M.submatrix rows cols).det ≠ 0) :
    ∃ B, Selected (complex χ) (separator χ S) B d (minorFaces A.b A.mark A.f rows cols) ∧
      GivesDeletion (complex χ) B d (M.submatrix rows cols) := by
  have hσ : (separator χ S).Nonempty :=
    Finset.card_pos.mp (by rw [separator_card]; exact Finset.card_pos.mpr hn)
  exact A.minor (orders χ hd).1 hσ ((orders χ hd).2 _ (separator_face χ S) hσ)
    (by rw [separator_card]; exact hp) h rows cols hD

theorem twoFactors (hd : Fintype.card T = d + 1) (S : Finset T) (hn : S.Nonempty)
    (A : Realization M) (B : Realization N)
    (hp : A.p + B.p + 1 = (d : ℤ) - S.card)
    (h : F11.SimpIso (F2.join A.X B.X) (link (complex χ) (separator χ S)))
    (rows : I ↪ R × R') (cols : I ↪ C × C')
    (hD : ((M ⊗ₖ N).submatrix rows cols).det ≠ 0) :
    ∃ E, GivesDeletion (complex χ) E d ((M ⊗ₖ N).submatrix rows cols) := by
  obtain ⟨E, _, hg⟩ := complete χ hd S hn (A.tensor B) hp h rows cols hD
  exact ⟨E, hg⟩

end Parking
end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion.Parabolic
open ParkingShelling F13.Para
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
local notation "α" => F9.simpleRoot
local notation "gform" => F9.CoxeterMatrix.geometricForm
variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

def col (χ : F9.Bicolouring cs) (K : Set B) : F9.Bicolouring (paraSystem cs K) where
  colour i := χ.colour i.val
  comm i j h := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, paraSystem_simple]
    exact χ.comm i.val j.val h

variable (K : Set B)

theorem emb_simple (i : K) : embed K (α i) = α i.val :=
  embed_single _ _ _

theorem emb_at (u : K →₀ ℝ) (i : K) : embed K u i.val = u i :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective u i

theorem emb_off (u : K →₀ ℝ) {i : B} (hi : i ∉ K) : embed K u i = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := Subtype.val) u i
    (by rintro ⟨j, rfl⟩; exact hi j.property)

theorem emb_form (u v : K →₀ ℝ) :
    gform M (embed K u) (embed K v) = gform (F13.restrictMatrix M K) u v :=
  form_embed M K u v

theorem emb_act (cs : CoxeterSystem M W) (w : F13.parabolic cs K) :
    ∀ u : K →₀ ℝ, ρ cs w.val (embed K u) = embed K (ρ (paraSystem cs K) w u) := by
  refine (paraSystem cs K).simple_induction (p := fun v ↦ ∀ u : K →₀ ℝ,
    ρ cs v.val (embed K u) = embed K (ρ (paraSystem cs K) v u)) w ?_ ?_ ?_
  · intro i u
    rw [paraSystem_simple, F9.Glue.geometricRepresentation_simple_apply,
      F9.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, ← emb_simple K i,
      emb_form]
  · intro u
    rw [Subgroup.coe_one, F9.Glue.geometricRepresentation_one_apply,
      F9.Glue.geometricRepresentation_one_apply]
  · intro x y hx hy u
    rw [Subgroup.coe_mul, F9.Glue.geometricRepresentation_mul_apply,
      F9.Glue.geometricRepresentation_mul_apply, hy, hx]

variable [Finite W]

omit [Finite W] in
theorem emb_positive (cs : CoxeterSystem M W) {u : K →₀ ℝ}
    (hu : u ∈ F9.positiveRoots (paraSystem cs K)) :
    embed K u ∈ F9.positiveRoots cs := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, i, rfl⟩ := hu.1
    exact ⟨w.val, i.val, by rw [← emb_simple K i, emb_act]⟩
  · intro i
    by_cases hi : i ∈ K
    · rw [emb_at K u ⟨i, hi⟩]
      exact hu.2 _
    · rw [emb_off K u hi]

theorem positive_iff (cs : CoxeterSystem M W) (u : B →₀ ℝ) :
    u ∈ F9.positiveRoots cs ∧ (∀ i, u i ≠ 0 → i ∈ K) ↔
    ∃ v ∈ F9.positiveRoots (paraSystem cs K), embed K v = u := by
  constructor
  · rintro ⟨⟨⟨w, i, rfl⟩, hpos⟩, hsup⟩
    obtain ⟨x, hx, j, hj, he⟩ := F37.Glue.root_mem_parabolic_of_support cs K w i hsup
    let v := ρ (paraSystem cs K) ⟨x, hx⟩ (α (⟨j, hj⟩ : K))
    have h : embed K v = ρ cs w (α i) := by
      unfold v
      rw [← emb_act, emb_simple]
      exact he
    exact ⟨v, ⟨⟨⟨x, hx⟩, ⟨j, hj⟩, rfl⟩,
      fun k ↦ by rw [← emb_at K v k, h]; exact hpos _⟩, h⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨emb_positive K cs hv, fun i hi ↦ by
      by_contra h
      exact hi (emb_off K v h)⟩

variable [Fintype B] (χ : F9.Bicolouring cs)

theorem lambda_negative (i : B) :
    lambda χ (Sum.inl i : Label B 0) =
      (-colourSign χ i / 2) • (F9.Glue.exists_isFundamentalWeights cs).choose i := by
  simp [lambda, root, lambdaRoot, F9.simpleRoot, Finsupp.single_apply,
    mul_ite, ite_smul, omega, smul_smul, div_eq_mul_inv]

theorem fixes_iff (S : Finset B) (w : W) :
    (∀ i ∈ S, ρ cs w (lambda χ (Sum.inl i : Label B 0)) =
      lambda χ (Sum.inl i : Label B 0)) ↔ w ∈ F13.parabolic cs (↑S : Set B)ᶜ := by
  let ω := (F9.Glue.exists_isFundamentalWeights cs).choose
  have hfix : (∀ i ∈ S, ρ cs w (ω i) = ω i) ↔ w ∈ F13.parabolic cs (↑S : Set B)ᶜ :=
    F37.Glue.fixer_fundamentalWeights cs (F9.Glue.exists_isFundamentalWeights cs).choose_spec S w
  rw [← hfix]
  apply forall_congr'
  intro i
  have hn : -colourSign χ i / 2 ≠ 0 := by
    unfold colourSign
    split <;> norm_num
  simp only [lambda_negative, map_smul, smul_right_inj hn, ω]

end B3Deletion.Parabolic
end
end

section

noncomputable section
namespace B3Deletion.Parabolic
open ParkingShelling F13.Para
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
local notation "α" => F9.simpleRoot
local notation "gform" => F9.CoxeterMatrix.geometricForm

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : F9.Bicolouring cs) (K : Set B)

omit [Fintype B] in
theorem pair_omega (cs : CoxeterSystem M W) (i j : B) :
    gform M (α j) (ParkingShelling.omega cs i) = if j = i then (1 / 2 : ℝ) else 0 := by
  rw [ParkingShelling.omega, map_smul, (F9.Glue.exists_isFundamentalWeights cs).choose_spec i j]
  split <;> simp

theorem pair_lambda (b : B →₀ ℝ) (i : B) :
    gform M (α i) (lambdaRoot χ b) = colourSign χ i * b i / 2 := by
  simp [lambdaRoot, map_sum, map_smul, smul_eq_mul, pair_omega, mul_ite, div_eq_mul_inv]

theorem pair_restrict (a b : K →₀ ℝ) :
    gform M (embed K a) (lambdaRoot χ (embed K b)) =
      gform (F13.restrictMatrix M K) a (lambdaRoot (col χ K) b) := by
  have ht (i : K) : gform M (embed K (α i)) (lambdaRoot χ (embed K b)) =
      gform (F13.restrictMatrix M K) (α i) (lambdaRoot (col χ K) b) := by
    rw [emb_simple, pair_lambda, emb_at, pair_lambda]
    rfl
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_left, hx, hy]
  | single i r =>
    have h : Finsupp.single i r = r • α i := by simp [F9.simpleRoot]
    rw [h, map_smul, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left, ht]

def normal (b : K →₀ ℝ) :=
  lambdaRoot χ (embed K b) - embed K (lambdaRoot (col χ K) b)

theorem orthogonal (a b : K →₀ ℝ) :
    gform M (embed K a) (normal χ K b) = 0 := by
  rw [normal, map_sub, pair_restrict, emb_form, sub_self]

theorem normal_fixed (w : F13.parabolic cs K) (b : K →₀ ℝ) :
    ρ cs w.val (normal χ K b) = normal χ K b := by
  refine (paraSystem cs K).simple_induction (p := fun v ↦
    ρ cs v.val (normal χ K b) = normal χ K b) w ?_ ?_ ?_
  · intro i
    rw [paraSystem_simple, F9.Glue.geometricRepresentation_simple_apply, ← emb_simple K i,
      orthogonal, mul_zero, zero_smul, sub_zero]
  · exact F9.Glue.geometricRepresentation_one_apply cs _
  · intro x y hx hy
    rw [Subgroup.coe_mul, F9.Glue.geometricRepresentation_mul_apply, hy, hx]

theorem lift_formula (w : F13.parabolic cs K) (b : K →₀ ℝ) :
    ρ cs w.val (lambdaRoot χ (embed K b)) =
      normal χ K b + embed K (ρ (paraSystem cs K) w (lambdaRoot (col χ K) b)) := by
  have h := normal_fixed χ K w b
  unfold normal at *
  rw [map_sub, emb_act] at h
  exact sub_eq_iff_eq_add.mp h

def shift (b : B →₀ ℝ) :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ χ.colour i = true),
    (2 * gform M (α i) (lambdaRoot χ b)) • α i

theorem shift_at (b : B →₀ ℝ) (i : B) :
    shift χ b i = if χ.colour i then 2 * (colourSign χ i * b i / 2) else 0 := by
  simp only [shift, pair_lambda]
  simp [F9.simpleRoot, Finsupp.single_apply]

theorem shift_embed (b : K →₀ ℝ) : shift χ (embed K b) = embed K (shift (col χ K) b) := by
  ext i
  by_cases h : i ∈ K
  · rw [shift_at, emb_at K b ⟨i, h⟩, emb_at K _ ⟨i, h⟩, shift_at]
    rfl
  · simp [shift_at, emb_off K _ h]

theorem E_formula (a b : B →₀ ℝ) :
    E χ a b = gform M a (lambdaRoot χ b) - gform M a (shift χ b) := by
  rw [E, xRoot, F9.Bic.prod_apply', map_sub]
  rfl

theorem emb_E (a b : K →₀ ℝ) : E χ (embed K a) (embed K b) = E (col χ K) a b := by
  rw [E_formula, E_formula, shift_embed, pair_restrict, emb_form]

end B3Deletion.Parabolic
end
end

section

noncomputable section
namespace B3Deletion.Parabolic
open ParkingShelling F13.Para
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem map_exists {A D : Type} (e : A ↪ D) (s : Finset D)
    (h : ∀ a ∈ s, a ∈ Set.range e) : ∃ t, Finset.map e t = s := by
  refine ⟨s.preimage e e.injective.injOn, ?_⟩
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact Finset.mem_preimage.mp ha
  · intro hx
    obtain ⟨b, rfl⟩ := h x hx
    exact ⟨b, Finset.mem_preimage.mpr hx, rfl⟩

variable (K : Set B)

def lab : Label K 0 ↪ Label B 0 :=
  (Function.Embedding.subtype (fun i : B ↦ i ∈ K)).sumMap
    ((⟨embed K, embed_injective K⟩ : (K →₀ ℝ) ↪ (B →₀ ℝ)).prodMap (Function.Embedding.refl (Fin (0 + 1))))

def Supported : Label B 0 → Prop
  | .inl i => i ∈ K
  | .inr (u, _) => ∀ i, u i ≠ 0 → i ∈ K

theorem lab_supported (a : Label K 0) : Supported K (lab K a) := by
  rcases a with i | ⟨u, k⟩
  · exact i.property
  · exact fun i hi ↦ by
      by_contra h
      exact hi (emb_off K u h)

theorem lab_root (a : Label K 0) : root (lab K a) = embed K (root a) := by
  rcases a with i | ⟨u, k⟩
  · change -F9.simpleRoot i.val = embed K (-F9.simpleRoot i)
    rw [map_neg, emb_simple]
  · rfl

variable [Finite W]

theorem lab_range {a : Label B 0} (ha : IsLabel cs a) (hk : Supported K a) :
    a ∈ Set.range (lab K) := by
  rcases a with i | ⟨u, k⟩
  · exact ⟨Sum.inl ⟨i, hk⟩, rfl⟩
  · obtain ⟨v, _, rfl⟩ := (positive_iff K cs u).mp ⟨ha, hk⟩
    exact ⟨Sum.inr (v, k), rfl⟩

theorem lab_valid (cs : CoxeterSystem M W) (a : Label K 0) :
    IsLabel cs (lab K a) ↔ IsLabel (paraSystem cs K) a := by
  rcases a with i | ⟨u, k⟩
  · exact Iff.rfl
  · refine ⟨fun h ↦ ?_, emb_positive K cs⟩
    obtain ⟨v, hv, he⟩ := (positive_iff K cs (embed K u)).mp
      ⟨h, lab_supported K (.inr (u, k))⟩
    exact (embed_injective K he) ▸ hv

variable [Fintype B] (χ : F9.Bicolouring cs)

theorem lab_compatible (a b : Label K 0) :
    Compatible χ (lab K a) (lab K b) ↔ Compatible (col χ K) a b := by
  rcases a with i | ⟨u, k⟩ <;> rcases b with j | ⟨v, l⟩
  · exact not_congr Subtype.val_inj
  · exact (congrArg (· = 0) (emb_at K v i)).to_iff
  · exact (congrArg (· = 0) (emb_at K u j)).to_iff
  · change Compatible χ (.inr (embed K u, k)) (.inr (embed K v, l)) ↔ _
    simp only [Compatible, emb_E]

theorem lab_face (f : Finset (Label K 0)) :
    LabelFace χ (f.map (lab K)) ↔ LabelFace (col χ K) f := by
  constructor
  · rintro ⟨hv, hp⟩
    exact ⟨fun a ha ↦ (lab_valid K cs a).mp (hv _ (Finset.mem_map_of_mem _ ha)),
      fun a ha b hb h ↦ (lab_compatible K χ a b).mp
        (hp _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb)
          (fun he ↦ h ((lab K).injective he)))⟩
  · rintro ⟨hv, hp⟩
    constructor
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact (lab_valid K cs a).mpr (hv a ha)
    · intro x hx y hy h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact (lab_compatible K χ a b).mpr (hp a ha b hb (fun he ↦ h (congrArg _ he)))

def point : Point K 0 ↪ Point B 0 where
  toFun x := (lab K x.1, normal χ K (root x.1) + embed K x.2)
  inj' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have e : a = b := (lab K).injective (congrArg Prod.fst h)
    subst b
    have hxy : normal χ K (root a) + embed K x = normal χ K (root a) + embed K y :=
      congrArg Prod.snd h
    exact Prod.ext rfl (embed_injective K (add_left_cancel hxy))

def sheet (w : W) : Label B 0 ↪ Point B 0 where
  toFun a := (a, ρ cs w (lambda χ a))
  inj' := fun _ _ h ↦ congrArg Prod.fst h

theorem sheet_map (f : Finset (Label B 0)) (w : W) :
    f.map (sheet χ w) = pointFace χ f w := Finset.map_eq_image _ _

theorem map_pointFace (f : Finset (Label K 0)) (w : F13.parabolic cs K) :
    (pointFace (col χ K) f w).map (point K χ) =
      pointFace χ (f.map (lab K)) w.val := by
  rw [← sheet_map, ← sheet_map, Finset.map_map, Finset.map_map]
  congr 1
  ext a : 1
  refine Prod.ext rfl ?_
  change normal χ K (root a) + embed K (ρ _ w (lambdaRoot (col χ K) (root a))) =
    ρ cs w.val (lambdaRoot χ (root (lab K a)))
  rw [lab_root, lift_formula]

theorem label_sub {f g : Finset (Label B 0)} (hf : LabelFace χ f) (hg : g ⊆ f) :
    LabelFace χ g :=
  ⟨fun a ha ↦ hf.1 a (hg ha), fun a ha b hb h ↦ hf.2 a (hg ha) b (hg hb) h⟩

theorem label_union {f g : Finset (Label B 0)} (hf : LabelFace χ f) (hg : LabelFace χ g)
    (h : ∀ a ∈ f, ∀ b ∈ g, Compatible χ a b ∧ Compatible χ b a) :
    LabelFace χ (f ∪ g) := by
  constructor
  · intro a ha
    exact (Finset.mem_union.mp ha).elim (hf.1 a) (hg.1 a)
  · intro a ha b hb hn
    rcases Finset.mem_union.mp ha with x | y <;> rcases Finset.mem_union.mp hb with z | t
    · exact hf.2 a x b z hn
    · exact (h _ x _ t).1
    · exact (h _ z _ y).2
    · exact hg.2 a y b t hn

end B3Deletion.Parabolic
end
end

section

noncomputable section
namespace B3Deletion.Parking
open F1 ParkingShelling Parabolic
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs)

theorem isComplex : IsComplex (complex χ) := by
  obtain ⟨_, _, _, _, _, _, H, _⟩ := prescribed62_exists χ 0 false
  constructor
  · apply (finiteModel_mem _ _ _).mpr
    rw [Finset.map_empty]
    exact ⟨∅, 1, by simp [LabelFace], by simp, by simp [pointFace]⟩
  · intro f hf g hg
    exact (finiteModel_mem _ _ _).mpr (H.closed _ ((finiteModel_mem _ _ _).mp hf)
      _ (Finset.map_subset_map.mpr hg))

theorem ambient (K : Set B) {Q : Finset (Point K 0)}
    (h : Q ∈ parking (col χ K) false 0) :
    Q.map (point K χ) ∈ parking χ false 0 := by
  obtain ⟨f, w, hf, _, rfl⟩ := h
  exact ⟨_, _, (lab_face K χ f).mpr hf, by simp, map_pointFace K χ f w⟩

def vertex (K : Set B) : Vertex (col χ K) ↪ Vertex χ where
  toFun p := ⟨point K χ p.point, by
    obtain ⟨Q, hQ, hp⟩ := p.valid
    exact ⟨_, ambient χ K hQ, Finset.mem_map_of_mem _ hp⟩⟩
  inj' := fun _ _ h ↦ (embed _).injective ((point K χ).injective (congrArg Vertex.point h))

theorem vertex_map (K : Set B) (s : Finset (Vertex (col χ K))) :
    (s.map (vertex χ K)).map (embed χ) = (s.map (embed _)).map (point K χ) := by
  rw [Finset.map_map, Finset.map_map]
  rfl

variable (S : Finset B)
def retained (S : Finset B) : Set B := (↑S : Set B)ᶜ

theorem holds_separator {w : W} {f : Finset (Label B 0)}
    (h : pointFace χ (negLabels S) 1 ⊆ pointFace χ f w) :
    negLabels S ⊆ f ∧ w ∈ F13.parabolic cs (retained S) := by
  have ha (a) (ha : a ∈ negLabels S) :
      a ∈ f ∧ F9.CoxeterSystem.geometricRepresentation cs w (lambda χ a) = lambda χ a := by
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ ha))
    have e : b = a := congrArg Prod.fst he
    subst b
    exact ⟨hb, (congrArg Prod.snd he).trans (F9.Glue.geometricRepresentation_one_apply cs _)⟩
  exact ⟨fun a h ↦ (ha a h).1, (fixes_iff χ S w).mp fun i hi ↦
    (ha _ (Finset.mem_image_of_mem Sum.inl hi)).2⟩

theorem fixed_separator (w : F13.parabolic cs (retained S)) :
    pointFace χ (negLabels S) w.val = pointFace χ (negLabels S) 1 := by
  apply Finset.image_congr
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  refine Prod.ext rfl ?_
  exact ((fixes_iff χ S w.val).mpr w.property i hi).trans
    (F9.Glue.geometricRepresentation_one_apply cs _).symm

theorem cut_labels {f : Finset (Label B 0)} (hf : LabelFace χ f)
    (h : negLabels S ⊆ f) :
    ∃ g, LabelFace (col χ (retained S)) g ∧ g.map (lab (retained S)) = f \ negLabels S := by
  have hvalid := label_sub χ hf (Finset.sdiff_subset (t := negLabels S))
  suffices hh : ∀ a ∈ f \ negLabels S, a ∈ Set.range (lab (retained S)) by
    obtain ⟨g, hg⟩ := map_exists _ _ hh
    exact ⟨g, (lab_face (retained S) χ g).mp (hg.symm ▸ hvalid), hg⟩
  intro a ha
  apply lab_range (retained S) (hvalid.1 _ ha)
  obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp ha
  rcases a with i | ⟨u, k⟩
  · exact fun hi ↦ hn (Finset.mem_image_of_mem _ hi)
  · intro i hi hmem
    exact hi (hf.2 _ (h (Finset.mem_image_of_mem Sum.inl hmem)) _ ha (by simp))

theorem append_labels {g : Finset (Label (retained S) 0)} (hg : LabelFace (col χ (retained S)) g) :
    Disjoint (negLabels S) (g.map (lab (retained S))) ∧
    LabelFace χ (negLabels S ∪ g.map (lab (retained S))) := by
  have cross : ∀ a ∈ negLabels S, ∀ b ∈ g.map (lab (retained S)), a ≠ b ∧
      Compatible χ a b ∧ Compatible χ b a := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hb
    have hs := lab_supported (retained S) x
    generalize lab (retained S) x = z at *
    rcases z with j | ⟨u, k⟩
    · have h : i ≠ j := fun e ↦ hs (e ▸ hi)
      exact ⟨fun e ↦ h (Sum.inl.inj e), h, Ne.symm h⟩
    · have h : u i = 0 := by by_contra hn; exact hs i hn hi
      exact ⟨by simp, h, h⟩
  exact ⟨Finset.disjoint_left.mpr (fun _ ha hb ↦ (cross _ ha _ hb).1 rfl),
    label_union χ (negativeFace χ S) ((lab_face (retained S) χ g).mpr hg)
      (fun a ha b hb ↦ (cross a ha b hb).2)⟩

theorem rawLink (T : Finset (Point B 0)) :
    (Disjoint (pointFace χ (negLabels S) 1) T ∧
      pointFace χ (negLabels S) 1 ∪ T ∈ parking χ false 0) ↔
    ∃ Q ∈ parking (col χ (retained S)) false 0, Q.map (point (retained S) χ) = T := by
  constructor
  · rintro ⟨hd, f, w, hf, _, he⟩
    obtain ⟨hsub, hw⟩ := holds_separator χ S (w := w) (f := f)
      (by rw [← he]; exact Finset.subset_union_left)
    obtain ⟨g, hg, hcut⟩ := cut_labels χ S hf hsub
    let v : F13.parabolic cs (retained S) := ⟨w, hw⟩
    refine ⟨_, ⟨g, v, hg, by simp, rfl⟩, ?_⟩
    rw [map_pointFace, hcut, ← sheet_map, Finset.map_sdiff, sheet_map, sheet_map,
      fixed_separator χ S v]
    change pointFace χ f w \ _ = T
    rw [← he, Finset.union_sdiff_cancel_left hd]
  · rintro ⟨Q, ⟨g, v, hg, _, rfl⟩, rfl⟩
    obtain ⟨hd, hf⟩ := append_labels χ S hg
    rw [map_pointFace, ← fixed_separator χ S v, ← sheet_map, ← sheet_map,
      Finset.disjoint_map, ← Finset.map_union, sheet_map]
    exact ⟨hd, _, _, hf, by simp, rfl⟩

theorem link_image :
    link (complex χ) (separator χ S) =
      (complex (col χ (retained S))).image (Finset.map (vertex χ (retained S))) := by
  ext t
  rw [F1.Rows.mem_link_iff' (isComplex χ), ← Finset.disjoint_map (embed χ),
    complex, finiteModel_mem, Finset.map_union, separator_map, rawLink, Finset.mem_image]
  constructor
  · rintro ⟨Q, hQ, he⟩
    obtain ⟨s, rfl⟩ := represent _ _ hQ
    exact ⟨s, (finiteModel_mem _ _ _).mpr hQ,
      Finset.map_injective (embed χ) ((vertex_map χ (retained S) s).trans he)⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, (finiteModel_mem _ _ _).mp hs, (vertex_map χ (retained S) s).symm⟩

theorem separator_iso :
    F11.SimpIso (complex (col χ (retained S))) (link (complex χ) (separator χ S)) := by
  rw [link_image]
  exact F11.Iso.simpIso_image _ _ (isComplex _)

end B3Deletion.Parking
end
end

section

noncomputable section
namespace B3Deletion.Parabolic
open ParkingShelling F13.Para
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
local notation "α" => F9.simpleRoot
local notation "gform" => F9.CoxeterMatrix.geometricForm
variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {K J : Set B}

structure Split (M : CoxeterMatrix B) (K J : Set B) : Prop where
  disjoint : Disjoint K J
  cover : ∀ i, i ∈ K ∨ i ∈ J
  separated : ∀ i ∈ K, ∀ j ∈ J, M i j = 2

namespace Split
variable (h : Split M K J)
include h

theorem symm : Split M J K where
  disjoint := h.disjoint.symm
  cover i := (h.cover i).symm
  separated i hi j hj := (M.symmetric i j).trans (h.separated j hj i hi)

theorem outside {i : B} (hi : i ∈ K) : i ∉ J :=
  fun hj ↦ Set.disjoint_left.mp h.disjoint hi hj

theorem edge {i : B} (hi : i ∈ K) (j : B) (hj : j ∈ J) :
    ¬(F37.coxeterGraph M).Adj i j :=
  fun e ↦ (F37.Glue.coxeterGraph_adj_iff.mp e).2 (h.separated i hi j hj)

theorem on_side (cs : CoxeterSystem M W) (w : W) (i : B) (hi : i ∈ K) :
    ∀ k, ρ cs w (α i) k ≠ 0 → k ∈ K := by
  have hw : w ∈ F9.parabolic cs Set.univ := by rw [F9.Glue.parabolic_univ]; trivial
  apply F37.Glue.parabolic_apply_support cs
    (fun j _ hj ↦ h.symm.edge ((h.cover j).resolve_left hj)) hw
  intro k hk
  by_contra hn
  have hne : k ≠ i := fun e ↦ hn (e.symm ▸ hi)
  exact hk (by simp [F9.simpleRoot, Finsupp.single_eq_of_ne hne])

theorem total {a : Label B 0} (ha : IsLabel cs a) : Supported K a ∨ Supported J a := by
  rcases a with i | ⟨u, k⟩
  · exact h.cover i
  · change u ∈ F9.positiveRoots cs at ha
    obtain ⟨w, i, rfl⟩ := ha.1
    exact (h.cover i).imp (h.on_side cs w i) (h.symm.on_side cs w i)

theorem exclusive {a : Label B 0} (ha : IsLabel cs a)
    (hk : Supported K a) (hj : Supported J a) : False := by
  rcases a with i | ⟨u, k⟩
  · exact h.outside hk hj
  · change u ∈ F9.positiveRoots cs at ha
    apply F9.Glue.root_ne_zero cs ha.1
    ext i
    by_contra hn
    exact h.outside (hk i hn) (hj i hn)

theorem pair_off (i : K) (b : J →₀ ℝ) :
    gform M (α i.val) (embed J b) = 0 :=
  F37.Glue.form_simpleRoot_eq_zero_of_support
    (fun k hk ↦ by by_contra hn; exact hk (emb_off J b hn))
    (h.outside i.property) (h.edge i.property)

variable [Fintype B] [Finite W] (χ : F9.Bicolouring cs)

theorem cross_E (a : K →₀ ℝ) (b : J →₀ ℝ) :
    E χ (embed K a) (embed J b) = 0 := by
  rw [E_formula, shift_embed]
  have hz (u : B →₀ ℝ) (hu : ∀ i : K, gform M (α i.val) u = 0) :
      gform M (embed K a) u = 0 := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.BilinForm.add_left, hx, hy, zero_add]
    | single i r =>
      have he : Finsupp.single i r = r • α i := by simp [F9.simpleRoot]
      rw [he, map_smul, emb_simple, LinearMap.BilinForm.smul_left, hu, mul_zero]
  rw [hz _ (fun i ↦ by rw [pair_lambda, emb_off J b (h.outside i.property), mul_zero, zero_div]),
    hz _ (fun i ↦ h.pair_off i _), sub_zero]

theorem compatible (a : Label K 0) (b : Label J 0) :
    Compatible χ (lab K a) (lab J b) := by
  rcases a with i | ⟨u, k⟩ <;> rcases b with j | ⟨v, l⟩
  · change i.val ≠ j.val
    exact fun e ↦ h.outside i.property (e.symm ▸ j.property)
  · exact emb_off J v (h.outside i.property)
  · exact emb_off K u (h.symm.outside j.property)
  · change Compatible χ (.inr (embed K u, k)) (.inr (embed J v, l))
    simp [Compatible, h.cross_E χ, h.symm.cross_E χ]

theorem simple_fixed {i : B} (hi : i ∈ K) (t : F13.parabolic cs J) (a : Label J 0) :
    ρ cs (cs.simple i) (ρ cs t.val (lambda χ (lab J a))) =
      ρ cs t.val (lambda χ (lab J a)) := by
  rw [F9.Glue.geometricRepresentation_simple_apply, lambda, lab_root, lift_formula, normal,
    map_add, map_sub, pair_lambda, emb_off J _ (h.outside hi), h.pair_off ⟨i, hi⟩,
    h.pair_off ⟨i, hi⟩]
  simp

theorem fixed (w : F13.parabolic cs K) (t : F13.parabolic cs J) (a : Label J 0) :
    ρ cs w.val (ρ cs t.val (lambda χ (lab J a))) = ρ cs t.val (lambda χ (lab J a)) := by
  refine (paraSystem cs K).simple_induction (p := fun u ↦
    ρ cs u.val (ρ cs t.val (lambda χ (lab J a))) = ρ cs t.val (lambda χ (lab J a))) w ?_ ?_ ?_
  · intro i
    rw [paraSystem_simple]
    exact h.simple_fixed χ i.property t a
  · exact F9.Glue.geometricRepresentation_one_apply cs _
  · intro x y hx hy
    rw [Subgroup.coe_mul, F9.Glue.geometricRepresentation_mul_apply, hy, hx]

theorem factor (w : W) :
    ∃ v : F13.parabolic cs K, ∀ (t : F13.parabolic cs K) (a : Label K 0),
      ρ cs w (ρ cs t.val (lambda χ (lab K a))) =
      ρ cs v.val (ρ cs t.val (lambda χ (lab K a))) := by
  induction w using cs.simple_induction with
  | simple i =>
    rcases h.cover i with hi | hi
    · exact ⟨(paraSystem cs K).simple ⟨i, hi⟩, fun _ _ ↦ by rw [paraSystem_simple]⟩
    · exact ⟨1, fun t a ↦ by rw [Subgroup.coe_one, F9.Glue.geometricRepresentation_one_apply,
        h.symm.simple_fixed χ hi t a]⟩
  | one => exact ⟨1, fun _ _ ↦ rfl⟩
  | mul x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u * v, fun t a ↦ ?_⟩
    rw [Subgroup.coe_mul, F9.Glue.geometricRepresentation_mul_apply,
      F9.Glue.geometricRepresentation_mul_apply, hv]
    simpa only [Subgroup.coe_mul, F9.Glue.geometricRepresentation_mul_apply] using hu (v * t) a

theorem act_factor (w : W) :
    ∃ v : F13.parabolic cs K, ∀ a : Label K 0,
      ρ cs w (lambda χ (lab K a)) = ρ cs v.val (lambda χ (lab K a)) := by
  obtain ⟨v, hv⟩ := h.factor χ w
  refine ⟨v, fun a ↦ ?_⟩
  simpa only [Subgroup.coe_one, F9.Glue.geometricRepresentation_one_apply] using hv 1 a

end Split
end B3Deletion.Parabolic
end
end

section

noncomputable section
namespace B3Deletion.Parabolic
open ParkingShelling
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {K J : Set B}
  (χ : F9.Bicolouring cs)

theorem support_part (K : Set B) {f : Finset (Label B 0)} (hf : LabelFace χ f) :
    ∃ g, LabelFace (col χ K) g ∧ g.map (lab K) = f.filter (Supported K) := by
  have hsub := label_sub χ hf (Finset.filter_subset (Supported K) f)
  obtain ⟨g, hg⟩ := map_exists (lab K) _ (fun a ha ↦
    lab_range K (hsub.1 _ ha) (Finset.mem_filter.mp ha).2)
  exact ⟨g, (lab_face K χ g).mp (hg.symm ▸ hsub), hg⟩

theorem lift_agrees (K : Set B) (g : Finset (Label K 0)) (u : F13.parabolic cs K)
    (w : W) (h : ∀ a : Label K 0,
      ρ cs w (lambda χ (lab K a)) = ρ cs u.val (lambda χ (lab K a))) :
    pointFace χ (g.map (lab K)) w = (pointFace (col χ K) g u).map (point K χ) := by
  rw [map_pointFace]
  apply Finset.image_congr
  intro a ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
  exact Prod.ext rfl (h b)

namespace Split
variable (h : Split M K J)
include h

theorem split_labels {f : Finset (Label B 0)} (hf : LabelFace χ f) :
    ∃ (g : Finset (Label K 0)) (l : Finset (Label J 0)),
      LabelFace (col χ K) g ∧ LabelFace (col χ J) l ∧
      f = g.map (lab K) ∪ l.map (lab J) := by
  obtain ⟨g, hg, he⟩ := support_part χ K hf
  obtain ⟨l, hl, he'⟩ := support_part χ J hf
  refine ⟨g, l, hg, hl, ?_⟩
  rw [he, he']
  ext a
  simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
  exact ⟨fun ha ↦ ⟨ha, h.total (hf.1 a ha)⟩, And.left⟩

theorem join_labels {g : Finset (Label K 0)} {l : Finset (Label J 0)}
    (hg : LabelFace (col χ K) g) (hl : LabelFace (col χ J) l) :
    LabelFace χ (g.map (lab K) ∪ l.map (lab J)) := by
  apply label_union χ ((lab_face K χ g).mpr hg) ((lab_face J χ l).mpr hl)
  intro a ha b hb
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb
  exact ⟨h.compatible χ x y, h.symm.compatible χ y x⟩

theorem faces (T : Finset (Point B 0)) :
    T ∈ parking χ false 0 ↔
    ∃ P ∈ parking (col χ K) false 0, ∃ Q ∈ parking (col χ J) false 0,
      P.map (point K χ) ∪ Q.map (point J χ) = T := by
  constructor
  · rintro ⟨f, w, hf, _, rfl⟩
    obtain ⟨g, l, hg, hl, rfl⟩ := h.split_labels χ hf
    obtain ⟨u, hu⟩ := h.act_factor χ w
    obtain ⟨v, hv⟩ := h.symm.act_factor χ w
    refine ⟨_, ⟨g, u, hg, by simp, rfl⟩, _, ⟨l, v, hl, by simp, rfl⟩, ?_⟩
    rw [← lift_agrees χ K g u w hu, ← lift_agrees χ J l v w hv]
    simp only [pointFace, Finset.image_union]
  · rintro ⟨P, ⟨g, u, hg, _, rfl⟩, Q, ⟨l, v, hl, _, rfl⟩, rfl⟩
    refine ⟨_, u.val * v.val, h.join_labels χ hg hl, by simp, ?_⟩
    have hu (a : Label K 0) :
        ρ cs (u.val * v.val) (lambda χ (lab K a)) = ρ cs u.val (lambda χ (lab K a)) := by
      have hh := h.symm.fixed χ v 1 a
      rw [Subgroup.coe_one, F9.Glue.geometricRepresentation_one_apply] at hh
      rw [F9.Glue.geometricRepresentation_mul_apply, hh]
    have hv (a : Label J 0) :
        ρ cs (u.val * v.val) (lambda χ (lab J a)) = ρ cs v.val (lambda χ (lab J a)) := by
      rw [F9.Glue.geometricRepresentation_mul_apply, h.fixed χ u v a]
    rw [← lift_agrees χ K g u _ hu, ← lift_agrees χ J l v _ hv]
    simp only [pointFace, Finset.image_union]

end Split
end B3Deletion.Parabolic
end
end

section

noncomputable section
namespace B3Deletion
open LinearMap
open scoped Kronecker
variable {R S C H I : Type} (s : R → ℤ)

def signRows (D : Matrix R C ℤ) : Matrix R C ℤ := Matrix.of fun r c ↦ s r * D r c

theorem signRows_tensor (t : S → ℤ) (D : Matrix R C ℤ) (E : Matrix S H ℤ) :
    signRows s D ⊗ₖ signRows t E = signRows (fun i ↦ s i.1 * t i.2) (D ⊗ₖ E) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [signRows, Matrix.kronecker_apply, Matrix.of_apply]
  ring

variable [Fintype I] [DecidableEq I] (u : I → ℤ) (hu : ∀ i, u i * u i = 1)

theorem signRows_eq (D : Matrix I I ℤ) : signRows u D = Matrix.diagonal u * D := by
  ext i j
  rw [Matrix.diagonal_mul]
  rfl

include hu in
theorem signQuotient (D : Matrix I I ℤ) (hD : D.det ≠ 0) :
    (signRows u D).det ≠ 0 ∧
      Nonempty (((I → ℤ) ⧸ range (signRows u D).mulVecLin) ≃ₗ[ℤ]
        ((I → ℤ) ⧸ range D.mulVecLin)) := by
  let A := Matrix.diagonal u
  have hA : A * A = (1 : Matrix I I ℤ) := by
    ext i j
    rw [show A = Matrix.diagonal u from rfl, Matrix.diagonal_mul]
    by_cases h : i = j
    · subst j
      simp [hu]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hi (x) : A.mulVecLin (A.mulVecLin x) = x := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  rw [signRows_eq]
  change (A * D).det ≠ 0 ∧ _
  constructor
  · have h : A.det ≠ 0 := by
      have hh := congrArg Matrix.det hA
      rw [Matrix.det_mul, Matrix.det_one] at hh
      exact left_ne_zero_of_mul (hh.trans_ne one_ne_zero)
    rw [Matrix.det_mul]
    exact mul_ne_zero h hD
  · apply quotientComparison LinearMap.id A.mulVecLin Function.surjective_id
      (fun x ↦ ⟨_, hi x⟩)
    intro x
    constructor
    · rintro ⟨y, hy⟩
      change (A * D).mulVecLin y = x at hy
      refine ⟨y, ?_⟩
      rw [← hy]
      have e : (A * D).mulVecLin y = A.mulVecLin (D.mulVecLin y) := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [e, hi]
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change (A * D).mulVecLin y = x
      have e : (A * D).mulVecLin y = A.mulVecLin (D.mulVecLin y) := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [e, hy, hi]

end B3Deletion
end
end

section
set_option synthInstance.maxHeartbeats 100000

noncomputable section
namespace B3Deletion
open F1 LinearMap
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] {X : Finset (Finset V)}

abbrev Others (t : faces X 0) := {s : faces X 0 // s ≠ t}

def zeroReadings (t : faces X 0) : cycles X 0 →ₗ[ℤ] (Others t → ℤ) :=
  LinearMap.pi fun i ↦ facetEval X 0 i.val

theorem aug (hX : IsComplex X) (x : cycles X 0) :
    ∑ s : faces X 0, x.val s.val = 0 :=
  (F15.Deg0.mem_ker_bd0_iff X hX.1 _).mp (restrictEquiv hX 0 x).property

theorem zeroReadings_bijective (hX : IsComplex X) (t : faces X 0) :
    Function.Bijective (zeroReadings t) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    have hz (s : faces X 0) (hs : s ≠ t) : x.val s.val = 0 :=
      congrFun h ⟨s, hs⟩
    apply (restrictEquiv hX 0).injective
    rw [map_zero]
    refine Subtype.ext (funext fun s ↦ ?_)
    change x.val s.val = 0
    by_cases he : s = t
    · subst s
      have hc := aug hX x
      rw [Finset.sum_eq_single t (fun j _ hj ↦ hz j hj) (by simp)] at hc
      exact hc
    · exact hz s he
  · intro u
    let g (s : faces X 0) : ℤ := if h : s = t then 0 else u ⟨s, h⟩
    let c : Chains X 0 := g - Pi.single t (∑ s, g s)
    have hc : c ∈ ker (bd X 0 (0 - 1)) := by
      apply (F15.Deg0.mem_ker_bd0_iff X hX.1 c).mpr
      simp [c, Finset.sum_sub_distrib, Pi.single_apply]
    obtain ⟨x, hx⟩ := (restrictEquiv hX 0).surjective ⟨c, hc⟩
    refine ⟨x, funext fun i ↦ ?_⟩
    change (restrictEquiv hX 0 x).val i.val = u i
    rw [hx]
    change c i.val = u i
    simp [c, g, i.property]

def zeroBasis (hX : IsComplex X) (t : faces X 0) : FacetBasis X 0 (Others t) :=
  FacetBasis.ofReadout Subtype.val
    (LinearEquiv.ofBijective (zeroReadings t) (zeroReadings_bijective hX t)) (fun _ _ ↦ rfl)

theorem omitted_coefficient (hX : IsComplex X) (t : faces X 0) (i : Others t) :
    (zeroBasis hX t).basis.equivFun (facetEval _ _ t) i = -1 := by
  let b := zeroBasis hX t
  let x := b.unitCycle i
  have hx (j : Others t) : x.val j.val.val = if i = j then 1 else 0 :=
    b.unitCycle_apply i j
  have hc := aug hX x
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)] at hc
  have h1 : ∑ j ∈ Finset.univ.erase t, x.val j.val = 1 := by
    rw [Finset.sum_eq_single i.val]
    · exact (hx i).trans (ite_eq_left rfl)
    · intro j hj he
      have hn := (Finset.mem_erase.mp hj).1
      exact (hx ⟨j, hn⟩).trans (ite_eq_right (fun e ↦ he (congrArg Subtype.val e.symm)))
    · simp [i.property]
  rw [h1] at hc
  rw [FacetBasis.coefficient]
  change x.val t.val = -1
  omega

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion.Three
open LinearMap

def triangle : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1

theorem determinant : triangle.det = 2 := by
  norm_num [Matrix.det_fin_three, triangle]

theorem principal :
    (triangle.submatrix (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc).det = -1 := by
  norm_num [Matrix.det_fin_two, Matrix.submatrix_apply, triangle, Fin.ext_iff]

def parity : (Fin 3 → ℤ) →ₗ[ℤ] ZMod 2 where
  toFun x := ((x 0 + x 1 + x 2 : ℤ) : ZMod 2)
  map_add' x y := by simp; ring
  map_smul' r x := by simp [zsmul_eq_mul]

theorem parity_onto : Function.Surjective parity := by
  intro z
  exact ⟨![(z.val : ℤ), 0, 0], by simp [parity]⟩

theorem parity_ker : ker parity = range triangle.mulVecLin := by
  ext y
  rw [mem_ker]
  change ((y 0 + y 1 + y 2 : ℤ) : ZMod 2) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    norm_num at hk
    refine ⟨fun i ↦ k - y i, ?_⟩
    funext i
    fin_cases i <;> norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, triangle] <;> omega
  · rintro ⟨x, rfl⟩
    refine ⟨x 0 + x 1 + x 2, ?_⟩
    norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, triangle]
    ring

theorem cokernel :
    Nonempty (((Fin 3 → ℤ) ⧸ range triangle.mulVecLin) ≃ₗ[ℤ] ZMod 2) := by
  rw [← parity_ker]
  exact ⟨quotKerEquivOfSurjective parity parity_onto⟩

end B3Deletion.Three
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open ParkingShelling
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs)

theorem half_inj {a b : Label B 0} (ha : IsLabel cs a) (hb : IsLabel cs b)
    (he : half χ a = half χ b) : a = b := by
  have hs := (remark25 (m := 0) χ).2.2.2.1.injOn
  have hm (x : Label B 0) (h : IsLabel cs x) : LabelFace χ {x} := by
    simp [LabelFace, h]
  exact Finset.singleton_inj.mp (hs (hm _ ha) (hm _ hb) (by simp [he]))

theorem half_size {f : Finset (Label B 0)} (hf : LabelFace χ f) :
    (f.image (half χ)).card = f.card :=
  Finset.card_image_of_injOn fun _ ha _ hb ↦ half_inj χ (hf.1 _ ha) (hf.1 _ hb)

theorem half_subset {f g : Finset (Label B 0)} (hf : LabelFace χ f) (hg : LabelFace χ g)
    (h : f.image (half χ) ⊆ g.image (half χ)) : f ⊆ g := by
  intro a ha
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ ha))
  exact half_inj χ (hg.1 _ hb) (hf.1 _ ha) e ▸ hb

omit [Finite W] in
theorem swap_class : (exchange χ).prod false = χ.prod true := by
  unfold F9.Bicolouring.prod
  apply Finset.noncommProd_congr
  · ext i
    cases hi : χ.colour i <;> simp [exchange, hi]
  · simp

omit [Fintype B] [Finite W] in
theorem swap_twice : exchange (exchange χ) = χ := by
  cases χ with
  | mk c _ =>
    have h : (fun i ↦ !(!c i)) = c := by funext i; simp
    unfold exchange
    congr 1

theorem exits_cone (b : B →₀ ℝ) (hb : b ≠ 0) :
    ¬ ∀ n : ℕ, F9.IsNonneg (ρ cs ((χ.prod true * χ.prod false) ^ n) b) := by
  intro h
  let c := χ.prod true * χ.prod false
  let u (n : ℕ) := ρ cs (c ^ n) b
  let N := orderOf c
  have hu : u 0 = b := by simp [u]
  have he : u N = u 0 := by
    change ρ cs (c ^ orderOf c) b = u 0
    rw [pow_orderOf_eq_one, F9.Glue.geometricRepresentation_one_apply, hu]
  have hsum : ρ cs c (∑ n ∈ Finset.range N, u n) = ∑ n ∈ Finset.range N, u n := by
    rw [map_sum]
    have ha (n) : ρ cs c (u n) = u (n+1) := by simp [u, pow_succ']
    simp only [ha]
    suffices (∑ n ∈ Finset.range N, u (n+1)) + u 0 = (∑ n ∈ Finset.range N, u n) + u 0 from add_right_cancel this
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, he]
  have hz := F9.L0.lemma0_fix' cs χ _ hsum
  apply hb
  ext i
  have he' : ∑ n ∈ Finset.range N, u n i = 0 := by
    simpa only [Finsupp.finsetSum_apply, Finsupp.zero_apply] using congrArg (fun x ↦ x i) hz
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ show 0 ≤ u n i from h n i)).mp he' 0
    (Finset.mem_range.mpr (orderOf_pos c))
  change u 0 i = 0 at hi
  rwa [hu] at hi

theorem through_simple
    (P : F9.Bicolouring cs → Finset (Label B 0) → Prop)
    (neg : ∀ ψ f, LabelFace ψ f → ∀ i, Sum.inl i ∈ f → P ψ f)
    (step : ∀ ψ f, LabelFace ψ f → P (exchange ψ) (f.image (half ψ)) → P ψ f)
    (f : Finset (Label B 0)) (hf : LabelFace χ f) (hne : f.Nonempty) : P χ f := by
  by_contra hn
  obtain ⟨a, ha⟩ := hne
  rcases a with i | ⟨b,k⟩
  · exact hn (neg χ f hf i ha)
  have advance (ψ : F9.Bicolouring cs) (g : Finset (Label B 0)) (r : B →₀ ℝ)
      (hg : LabelFace ψ g) (hr : Sum.inr (r,k) ∈ g) (bad : ¬ P ψ g) :
      ∃ t, LabelFace (exchange ψ) t ∧
        Sum.inr (ρ cs (ψ.prod false) r,k) ∈ t ∧ ¬ P (exchange ψ) t := by
    have ht : LabelFace (exchange ψ) (g.image (half ψ)) := (remark25 (m := 0) ψ).2.2.2.1.mapsTo hg
    have bn := mt (step ψ g hg) bad
    have hm := Finset.mem_image_of_mem (half ψ) hr
    refine ⟨_, ht, ?_, bn⟩
    by_cases h : ∃ j, ψ.colour j = false ∧ r = F9.simpleRoot j
    · rw [half, dite_eq_left h, ite_eq_left (show k.val = 0 by omega)] at hm
      exact (bn (neg _ _ ht h.choose hm)).elim
    · rw [half, dite_eq_right h] at hm
      exact hm
  have hv : b ∈ F9.positiveRoots cs := hf.1 _ ha
  apply exits_cone χ b (F9.Glue.root_ne_zero cs hv.1)
  intro n
  let c := χ.prod true * χ.prod false
  suffices ∃ g, LabelFace χ g ∧ Sum.inr (ρ cs (c ^ n) b,k) ∈ g ∧ ¬ P χ g by
    obtain ⟨g,hg,hm,_⟩ := this
    exact (show ρ cs (c ^ n) b ∈ F9.positiveRoots cs from hg.1 _ hm).2
  induction n with
  | zero => exact ⟨f,hf,by simpa using ha,hn⟩
  | succ n ih =>
    obtain ⟨g,hg,hm,bad⟩ := ih
    obtain ⟨t,ht,htm,bt⟩ := advance χ g _ hg hm bad
    obtain ⟨u,hu,hum,bu⟩ := advance (exchange χ) t _ ht htm bt
    rw [swap_twice] at hu bu
    rw [swap_class, ← F9.Glue.geometricRepresentation_mul_apply,
      ← F9.Glue.geometricRepresentation_mul_apply] at hum
    exact ⟨u,hu,by rw [pow_succ']; exact hum,bu⟩

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open F1 ParkingShelling Parabolic
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs) {d : ℕ}

abbrev Labs (B : Type) := Finset (Label B 0)

def uppers (f : Labs B) : Set (Labs B) :=
  {A | LabelFace χ A ∧ A.card = Fintype.card B ∧ f ⊆ A}

abbrev Cluster := {A : Labs B // LabelFace χ A ∧ A.card = Fintype.card B}

def neg : Cluster χ := ⟨negLabels Finset.univ, negativeFace χ _, by
  rw [negLabels, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]⟩

theorem neg_has (i : B) : Sum.inl i ∈ (neg χ).val :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem label_bound {f : Labs B} (hf : LabelFace χ f) : f.card ≤ Fintype.card B := by
  have h := (label_face_independent χ hf).fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_finsupp_self] at h

theorem full (A : Cluster χ) : IsCluster χ false A.val := by
  refine ⟨⟨A.property.1, by simp⟩, fun T hT h ↦ (Finset.eq_of_subset_of_card_le h ?_).symm⟩
  rw [A.property.2]
  exact label_bound χ hT.1

theorem lift_max (w : W) (A : Cluster χ) :
    IsFacet (parking χ false 0) (pointFace χ A.val w) := by
  refine ⟨⟨_, _, A.property.1, by simp, rfl⟩, ?_⟩
  rintro _ ⟨f, z, hf, _, rfl⟩ h
  apply (Finset.eq_of_subset_of_card_le h _).symm
  rw [← sheet_map, ← sheet_map, Finset.card_map, Finset.card_map, A.property.2]
  exact label_bound χ hf

def copy (f : Labs B) (hf : LabelFace χ f) (w : W) : Finset (Vertex χ) :=
  (represent χ (pointFace χ f w) ⟨_, _, hf, by simp, rfl⟩).choose

theorem copy_map (f : Labs B) (hf : LabelFace χ f) (w : W) :
    (copy χ f hf w).map (embed χ) = f.map (sheet χ w) := by
  rw [sheet_map]
  exact (represent χ _ ⟨_, _, hf, by simp, rfl⟩).choose_spec

theorem copy_card (f : Labs B) (hf : LabelFace χ f) (w : W) :
    (copy χ f hf w).card = f.card := by
  rw [← Finset.card_map (f := embed χ), copy_map, Finset.card_map]

theorem copy_sub {f g : Labs B} {hf : LabelFace χ f} {hg : LabelFace χ g} {w z : W} :
    copy χ f hf w ⊆ copy χ g hg z ↔ f ⊆ g ∧ ∀ a ∈ f, sheet χ w a = sheet χ z a := by
  rw [← Finset.map_subset_map (f := embed χ), copy_map, copy_map]
  constructor
  · intro h
    have he a (ha : a ∈ f) : a ∈ g ∧ sheet χ w a = sheet χ z a := by
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp (h (Finset.mem_map_of_mem _ ha))
      have hn : b = a := congrArg Prod.fst he
      subst b
      exact ⟨hb, he.symm⟩
    exact ⟨fun a ha ↦ (he a ha).1, fun a ha ↦ (he a ha).2⟩
  · rintro ⟨h, e⟩ _ hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨a, h ha, (e a ha).symm⟩

theorem copy_eq {f : Labs B} {hf : LabelFace χ f} (w z : W) :
    copy χ f hf w = copy χ f hf z ↔ ∀ a ∈ f, sheet χ w a = sheet χ z a :=
  ⟨fun h ↦ ((copy_sub χ).mp h.subset).2, fun h ↦
    Finset.eq_of_subset_of_card_le ((copy_sub χ).mpr ⟨Finset.Subset.refl _, h⟩)
      (by rw [copy_card, copy_card])⟩

def lift (hd : Fintype.card B = d + 1) (w : W) (A : Cluster χ) : faces (complex χ) d :=
  ⟨copy χ A.val A.property.1 w, (Bridge.mem_faces' _ _ _).mpr ⟨by
    apply (finiteModel_mem _ _ _).mpr
    rw [copy_map, sheet_map]
    exact (lift_max χ w A).1, by rw [copy_card, A.property.2]; omega⟩⟩

theorem lift_map (hd : Fintype.card B = d + 1) (w : W) (A : Cluster χ) :
    (lift χ hd w A).val.map (embed χ) = pointFace χ A.val w := by
  rw [← sheet_map]
  exact copy_map χ _ A.property.1 w

theorem pair_bijective (hd : Fintype.card B = d + 1) :
    Function.Bijective (fun p : W × Cluster χ ↦ lift χ hd p.1 p.2) := by
  constructor
  · rintro ⟨w, A⟩ ⟨z, D⟩ (he : lift χ hd w A = lift χ hd z D)
    have h := congrArg Subtype.val he
    have hAD : A = D := Subtype.ext (Finset.eq_of_subset_of_card_le
      ((copy_sub χ (hf := A.property.1) (hg := D.property.1)).mp h.subset).1 (by rw [A.property.2, D.property.2]))
    subst D
    have hp := congrArg (fun s : faces (complex χ) d ↦ s.val.map (embed χ)) he
    simp only [lift_map] at hp
    obtain ⟨_, o, _, _, _, _, H, _⟩ := prescribed62_exists χ 0 false
    let : LinearOrder W := o
    have hn (a b : W) (he : pointFace χ A.val a = pointFace χ A.val b) (h : a < b) :
        False := H.irreflexive _ (lift_max χ a A)
      ⟨_, _, a, b, full χ A, full χ A, rfl, he, Or.inl h⟩
    exact Prod.ext (le_antisymm (le_of_not_gt (hn z w hp.symm))
      (le_of_not_gt (hn w z hp))) rfl
  · rintro ⟨s, hs⟩
    obtain ⟨hm, hc⟩ := (Bridge.mem_faces' _ _ _).mp hs
    obtain ⟨f, w, hf, _, he⟩ := (finiteModel_mem _ _ _).mp hm
    have hk : f.card = Fintype.card B := by
      rw [← sheet_map] at he
      have hh := congrArg Finset.card he
      rw [Finset.card_map, Finset.card_map] at hh
      omega
    exact ⟨(w, ⟨f, hf, hk⟩), Subtype.ext (Finset.map_injective (embed χ)
      ((lift_map χ hd _ _).trans he.symm))⟩

structure Schedule (d : ℕ) [LinearOrder W] (m : ℕ) where
  hd : Fintype.card B = d + 1
  order : IsSheetOrder cs (inferInstance : LinearOrder W)
  slot : Fin m ≃ W × Cluster χ
  res : Fin m → Finset (Vertex χ)
  intervals : PureIntervals (complex χ) d
    (fun i ↦ (lift χ hd (slot i).1 (slot i).2).val) res
  mono : ∀ i j, i < j → (slot i).1 ≤ (slot j).1

theorem scheduled (hd : Fintype.card B = d + 1) :
    ∃ o : LinearOrder W, ∃ m : ℕ, Nonempty (@Schedule B W _ _ M cs _ χ d o m) := by
  obtain ⟨_, o, c, _, hs, _, H, _⟩ := prescribed62_exists χ 0 false
  let : LinearOrder W := o
  let : Finite (W × Cluster χ) := Finite.of_injective _ (pair_bijective χ hd).1
  let : Fintype (W × Cluster χ) := Fintype.ofFinite _
  let raw (p : W × Cluster χ) := pointFace χ p.2.val p.1
  let r (p q) := lengthLex χ false o c (raw p) (raw q)
  have hx (p) : IsFacet (parking χ false 0) (raw p) := lift_max χ _ _
  have he (p q) (h : raw p = raw q) : p = q :=
    (pair_bijective χ hd).1 (Subtype.ext (Finset.map_injective (embed χ)
      ((lift_map χ hd _ _).trans (h.trans (lift_map χ hd _ _).symm))))
  let : IsStrictTotalOrder (W × Cluster χ) r := {
    irrefl := fun p ↦ H.irreflexive _ (hx p)
    trans := fun p q u ↦ H.transitive _ _ _ (hx p) (hx q) (hx u)
    toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {p q} ↦ by
      by_cases h : p = q
      · exact Or.inr (Or.inl h)
      exact (H.total _ _ (hx p) (hx q) (fun e ↦ h (he _ _ e))).imp_right Or.inr }
  obtain ⟨u, hu⟩ := enumerateOrder r
  let F (i) := (lift χ hd (u i).1 (u i).2).val
  have hm (i) : (F i).map (embed χ) = raw (u i) := lift_map χ _ _ _
  have hall (Q) (hQ : IsFacet (parking χ false 0) Q) : ∃ i, raw (u i) = Q := by
    obtain ⟨⟨f,w,hf,_,rfl⟩, hmax⟩ := hQ
    have hh := H.pureDimension.2 _ ⟨⟨_, _, hf, by simp, rfl⟩, hmax⟩
    rw [← sheet_map, Finset.card_map] at hh
    obtain ⟨i, hi⟩ := u.surjective (w, ⟨f,hf,by omega⟩)
    exact ⟨i, by rw [hi]⟩
  have hr (i) : ∃ t ⊆ F i, ∀ s ⊆ F i, (∀ j, j < i → ¬s ⊆ F j) ↔ t ⊆ s := by
    obtain ⟨R,hR,hfirst⟩ := H.intervals _ (hx (u i))
    obtain ⟨t,rfl⟩ := represent χ _ (H.closed _ (hx (u i)).1 R hR)
    rw [← hm] at hR
    refine ⟨t, Finset.map_subset_map.mp hR, fun s hs ↦ ?_⟩
    have hsub : s.map (embed χ) ⊆ raw (u i) := by rw [← hm]; exact Finset.map_subset_map.mpr hs
    rw [← Finset.map_subset_map (f := embed χ), ← hfirst _ hsub]
    constructor
    · intro no
      refine ⟨hx _, hsub, ?_⟩
      rintro ⟨Q,hQ,hb,hh⟩
      obtain ⟨j,rfl⟩ := hall Q hQ
      rw [← hm] at hh
      exact no j ((hu j i).mp hb) (Finset.map_subset_map.mp hh)
    · intro h j hj ha
      exact h.2.2 ⟨_, hx _, (hu j i).mpr hj, by rw [← hm]; exact Finset.map_subset_map.mpr ha⟩
  choose res hsub hi using hr
  refine ⟨o, _, ⟨⟨hd, hs, u, res, ⟨⟨hsub, hi⟩, ?_, ?_, ?_⟩, ?_⟩⟩⟩
  · intro i
    change (copy χ _ (u i).2.property.1 (u i).1).card = _
    rw [copy_card, (u i).2.property.2, hd]
  · intro t
    constructor
    · intro h
      replace h := (finiteModel_mem (embed χ) (parking χ false 0) t).mp h
      obtain ⟨Q,hQ,hq,_⟩ := H.covered _ h
      obtain ⟨i,rfl⟩ := hall Q hQ
      rw [← hm] at hq
      exact ⟨i,Finset.map_subset_map.mp hq⟩
    · rintro ⟨i,h⟩
      apply (finiteModel_mem (embed χ) (parking χ false 0) t).mpr
      exact H.closed _ (hx (u i)).1 _ (by rw [← hm]; exact Finset.map_subset_map.mpr h)
  · exact Nat.zero_lt_of_lt (u.symm (1, neg χ)).isLt
  · intro i j hij
    apply le_of_not_gt
    intro h
    apply (not_lt.mpr hij.le) ((hu j i).mp _)
    exact ⟨_, _, (u j).1, (u i).1, full χ (u j).2, full χ (u i).2, rfl, rfl, Or.inl h⟩

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open ParkingShelling Parabolic
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs)

theorem step_count (f : Labs B) (hf : LabelFace χ f) :
    (uppers χ f).ncard = (uppers (exchange χ) (f.image (half χ))).ncard := by
  have h := (remark25 (m := 0) χ).2.2.2.1
  apply Set.ncard_congr (fun t _ ↦ t.image (half χ))
  · intro t ht
    exact ⟨h.mapsTo ht.1, (half_size χ ht.1).trans ht.2.1, Finset.image_mono _ ht.2.2⟩
  · intro t u ht hu he
    exact h.injOn ht.1 hu.1 he
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := h.surjOn hu.1
    exact ⟨t, ⟨ht, (half_size χ ht).symm.trans hu.2.1,
      half_subset χ hf ht hu.2.2⟩, rfl⟩

variable (S : Finset B)

omit [Fintype B] in
theorem count_neg : (negLabels S).card = S.card :=
  Finset.card_image_of_injective _ Sum.inl_injective

theorem count_complement :
    Fintype.card (retained S) = Fintype.card B - S.card := by
  have e : (retained S) ≃ {x : B // ¬x ∈ S} := Equiv.refl _
  rw [Fintype.card_congr e]
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

theorem cut_count {f : Labs B} (hs : negLabels S ⊆ f)
    {g : Labs (retained S)} (hcut : g.map (lab (retained S)) = f \ negLabels S) :
    (uppers (col χ (retained S)) g).ncard = (uppers χ f).ncard := by
  let e := lab (retained S)
  apply Set.ncard_congr (fun t _ ↦ negLabels S ∪ t.map e)
  · intro t ht
    obtain ⟨hd, ha⟩ := append_labels χ S ht.1
    refine ⟨ha, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, count_neg, Finset.card_map, ht.2.1, count_complement]
      have h := S.card_le_univ
      omega
    · have h : f = negLabels S ∪ g.map e := by rw [show g.map e = _ from hcut,
        Finset.union_sdiff_of_subset hs]
      rw [h]
      exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.map_subset_map.mpr ht.2.2)
  · intro t u ht hu he
    have h := congrArg (fun s ↦ s \ negLabels S) he
    rw [Finset.union_sdiff_cancel_left (append_labels χ S ht.1).1,
      Finset.union_sdiff_cancel_left (append_labels χ S hu.1).1] at h
    exact Finset.map_injective _ h
  · intro u hu
    have hsu := hs.trans hu.2.2
    obtain ⟨t,ht,hm⟩ := cut_labels χ S hu.1 hsu
    have hc := Finset.card_sdiff_add_card_eq_card hsu
    rw [← hm, Finset.card_map, count_neg, hu.2.1] at hc
    refine ⟨t, ⟨ht, by rw [count_complement]; omega, ?_⟩, ?_⟩
    · rw [← Finset.map_subset_map (f := lab (retained S)), hm, hcut]
      exact Finset.sdiff_subset_sdiff hu.2.2 (Finset.Subset.refl _)
    · rw [show t.map e = _ from hm, Finset.union_sdiff_of_subset hsu]

theorem positive : ∃ A : Cluster χ, Positive A.val := by
  obtain ⟨_,_,_,_,_,_,H,_⟩ := prescribed62_exists χ 0 true
  obtain ⟨Q,hQ⟩ := H.pureDimension.1
  have h := H.pureDimension.2 Q hQ
  obtain ⟨f,w,hf,hp,rfl⟩ := hQ.1
  rw [← sheet_map, Finset.card_map] at h
  exact ⟨⟨f,hf,by omega⟩,hp rfl⟩

theorem support : ∃ A : Cluster χ, ∀ i, Sum.inl i ∈ A.val ↔ i ∈ S := by
  obtain ⟨t,hp⟩ := positive (col χ (retained S))
  obtain ⟨hd,ha⟩ := append_labels χ S t.property.1
  have hc : (negLabels S ∪ t.val.map (lab (retained S))).card = Fintype.card B := by
    rw [Finset.card_union_of_disjoint hd, count_neg, Finset.card_map, t.property.2,
      count_complement]
    have h := S.card_le_univ
    omega
  refine ⟨⟨_,ha,hc⟩, fun i ↦ ?_⟩
  change Sum.inl i ∈ negLabels S ∪ t.val.map (lab (retained S)) ↔ _
  rw [Finset.mem_union]
  refine ⟨fun h ↦ ?_, fun hi ↦ Or.inl (Finset.mem_image_of_mem _ hi)⟩
  rcases h with hn | hm
  · simpa [negLabels] using hn
  · obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hm
    rcases a with j | ⟨v,k⟩
    · exact False.elim (hp (.inl j) ha)
    · cases he

def Single : Prop :=
  ∀ {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs),
    Fintype.card B = 1 → (uppers χ ∅).ncard = 2

def Thin : Prop :=
  ∀ f : Labs B, LabelFace χ f → f.card + 1 = Fintype.card B → (uppers χ f).ncard = 2

theorem thin_of_single (base : Single) : Thin χ := by
  suffices all : ∀ (n : ℕ) {A U : Type} [Fintype A] [Group U] {N : CoxeterMatrix A}
      {sys : CoxeterSystem N U} [Finite U] (ψ : F9.Bicolouring sys)
      (f : Labs A), LabelFace ψ f → f.card = n → f.card + 1 = Fintype.card A →
      (uppers ψ f).ncard = 2 from fun f h ↦ all f.card χ f h rfl
  intro n
  induction n with
  | zero =>
    intro A U iA iU N sys iF ψ f _ hn hd
    rw [Finset.card_eq_zero.mp hn]
    exact base ψ (by omega)
  | succ n ih =>
    intro A U iA iU N sys iF ψ f hf hn hd
    let P (τ : F9.Bicolouring sys) (g : Labs A) :=
      g.card = n+1 → g.card + 1 = Fintype.card A → (uppers τ g).ncard = 2
    refine through_simple ψ P ?_ ?_ f hf (Finset.card_pos.mp (by omega)) hn hd
    · intro τ g hg i hi hc he
      have h : negLabels {i} ⊆ g := by simpa [negLabels] using hi
      obtain ⟨t,ht,hm⟩ := cut_labels τ {i} hg h
      rw [← cut_count τ {i} h hm]
      have hj := Finset.card_sdiff_add_card_eq_card h
      rw [← hm, Finset.card_map, count_neg, Finset.card_singleton] at hj
      exact ih _ _ ht (by omega) (by rw [count_complement, Finset.card_singleton]; omega)
    · intro τ g hg h hc he
      rw [step_count τ g hg]
      exact h ((half_size τ hg).trans hc) (by rw [half_size τ hg]; exact he)

theorem other (thin : Thin χ) (A : Cluster χ) {f : Labs B}
    (hs : f ⊆ A.val) (hc : f.card + 1 = Fintype.card B) :
    ∃ D : Cluster χ, D ≠ A ∧ f ⊆ D.val ∧ ∀ E : Cluster χ, f ⊆ E.val → E = A ∨ E = D := by
  have h := thin f (label_sub χ A.property.1 hs) hc
  have hm : A.val ∈ uppers χ f := ⟨A.property.1,A.property.2,hs⟩
  obtain ⟨x,y,hxy,he⟩ := Set.ncard_eq_two.mp h
  obtain ⟨z,hz,h⟩ : ∃ z, z ≠ A.val ∧ uppers χ f = {A.val,z} := by
    rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hx | hy
    · exact ⟨y,by rw [hx]; exact hxy.symm,by rw [hx,he]⟩
    · exact ⟨x,by rw [hy]; exact hxy,by rw [hy,he,Set.pair_comm]⟩
  have hu : z ∈ uppers χ f := by rw [h]; simp
  refine ⟨⟨z,hu.1,hu.2.1⟩, fun h ↦ hz (congrArg Subtype.val h), hu.2.2, fun E hE ↦ ?_⟩
  have hv : E.val ∈ uppers χ f := ⟨E.property.1,E.property.2,hE⟩
  rw [h,Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  exact hv.imp Subtype.ext Subtype.ext

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open ParkingShelling F1 Parabolic ParkingPaper F4.RelChain
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] (χ : F9.Bicolouring cs)

def move (w : W) (x : Vertex χ) : Vertex χ :=
  ⟨vertexAct cs w x.point, by
    obtain ⟨_,⟨f,z,hf,_,rfl⟩,hx⟩ := x.valid
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
    refine ⟨_, ⟨f,w*z,hf,by simp,rfl⟩, Finset.mem_image.mpr ⟨a,ha,?_⟩⟩
    rw [← he]
    exact Prod.ext rfl (F9.Glue.geometricRepresentation_mul_apply cs w z _)⟩

def perm (w : W) : Equiv.Perm (Vertex χ) where
  toFun := move χ w
  invFun := move χ w⁻¹
  left_inv x := (embed χ).injective (Prod.ext rfl
    (F9.Glue.geometricRepresentation_inv_apply_apply cs w x.point.2))
  right_inv x := by
    apply (embed χ).injective
    refine Prod.ext rfl ?_
    change ρ cs w (ρ cs w⁻¹ x.point.2) = _
    rw [← F9.Glue.geometricRepresentation_mul_apply,mul_inv_cancel,
      F9.Glue.geometricRepresentation_one_apply]
    rfl

theorem in_copy {f : Labs B} {hf : LabelFace χ f} {w : W} {x : Vertex χ}
    (hx : x ∈ copy χ f hf w) :
    x.point.1 ∈ f ∧ sheet χ w x.point.1 = x.point := by
  have h := Finset.mem_map_of_mem (embed χ) hx
  rw [copy_map] at h
  obtain ⟨a,ha,he⟩ := Finset.mem_map.mp h
  have he' : sheet χ w a = x.point := he
  rw [← he']
  exact ⟨ha,rfl⟩

theorem perm_at {f : Labs B} {hf : LabelFace χ f} {x : Vertex χ}
    (hx : x ∈ copy χ f hf 1) (w : W) : (perm χ w x).point = sheet χ w x.point.1 := by
  have he := (in_copy χ hx).2
  change (x.point.1, ρ cs 1 (lambda χ x.point.1)) = x.point at he
  rw [F9.Glue.geometricRepresentation_one_apply] at he
  exact Prod.ext rfl (congrArg (ρ cs w) (congrArg Prod.snd he.symm))

theorem perm_copy (f : Labs B) (hf : LabelFace χ f) (w : W) :
    (copy χ f hf 1).map (perm χ w).toEmbedding = copy χ f hf w := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    rw [← Finset.mem_map' (f := embed χ)]
    rw [copy_map]
    exact Finset.mem_map.mpr ⟨x.point.1, (in_copy χ hx).1, (perm_at χ hx w).symm⟩
  · rw [Finset.card_map, copy_card, copy_card]

def sgn (f : Labs B) (hf : LabelFace χ f) (w : W) : ℤ :=
  relSign (perm χ w) (copy χ f hf 1)

theorem sgn_sq (f : Labs B) (hf : LabelFace χ f) (w : W) :
    sgn χ f hf w * sgn χ f hf w = 1 := relSign_mul_self _ _

theorem same_sign {f : Labs B} {hf : LabelFace χ f} {w z : W}
    (he : copy χ f hf w = copy χ f hf z) : sgn χ f hf w = sgn χ f hf z := by
  have h (x) (hx : x ∈ copy χ f hf 1) : perm χ w x = perm χ z x :=
    (embed χ).injective ((perm_at χ hx w).trans
      (((copy_eq χ w z).mp he _ (in_copy χ hx).1).trans (perm_at χ hx z).symm))
  unfold sgn relSign
  congr 2
  apply Finset.filter_congr
  intro p hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  rw [h _ ha,h _ hb]

variable {V : Type} [LinearOrder V]

theorem inc_zero {s t : Finset V} (h : ¬ t ⊆ s) : incidence t s = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  exact ite_eq_right (fun e : s.erase a = t ↦ h (e ▸ Finset.erase_subset a s))

theorem inc_erase {s : Finset V} {a : V} (ha : a ∈ s) :
    incidence (s.erase a) s = sign s a := by
  unfold incidence
  rw [Finset.sum_eq_single_of_mem a ha]
  · exact ite_eq_left rfl
  · intro b hb hn
    exact ite_eq_right (fun e : s.erase b = s.erase a ↦ Finset.notMem_erase b s
      (e.symm ▸ (Finset.mem_erase.mpr ⟨hn,hb⟩ : b ∈ s.erase a)))

theorem erased {s t : Finset V} (h : t ⊆ s) (hc : t.card + 1 = s.card) :
    ∃ a ∈ s, s.erase a = t := by
  obtain ⟨a,ha⟩ := Finset.sdiff_nonempty_of_card_lt_card (show t.card < s.card by omega)
  obtain ⟨ha,hna⟩ := Finset.mem_sdiff.mp ha
  exact ⟨a,ha,(Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨h,hna⟩)
    (by rw [Finset.card_erase_of_mem ha]; omega)).symm⟩

theorem inc_sq {s t : Finset V} (h : t ⊆ s) (hc : t.card + 1 = s.card) :
    incidence t s * incidence t s = 1 := by
  obtain ⟨_,ha,rfl⟩ := erased h hc
  rw [inc_erase ha,Chain.sign_mul_self]

theorem inc_perm (e : Equiv.Perm V) {s t : Finset V} (h : t ⊆ s)
    (hc : t.card + 1 = s.card) :
    relSign e s * incidence (t.map e.toEmbedding) (s.map e.toEmbedding) =
      incidence t s * relSign e t := by
  obtain ⟨a,ha,rfl⟩ := erased h hc
  rw [Finset.map_erase,inc_erase (Finset.mem_map_of_mem _ ha),inc_erase ha]
  exact relSign_sign e s a ha

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open F1 Parabolic ParkingPaper ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs} {d : ℕ}

structure Wall (χ : F9.Bicolouring cs) (A D : Cluster χ) (f : Labs B) : Prop where
  ne : D ≠ A
  left : f ⊆ A.val
  right : f ⊆ D.val
  rank : f.card + 1 = Fintype.card B

variable {A D : Cluster χ} {f : Labs B}

theorem Wall.valid (h : Wall χ A D f) : LabelFace χ f :=
  label_sub χ A.property.1 h.left

theorem Wall.only (h : Wall χ A D f) (thin : Thin χ) (E : Cluster χ) (hs : f ⊆ E.val) :
    E = A ∨ E = D := by
  obtain ⟨T,_,_,hh⟩ := other χ thin A h.left h.rank
  rw [(hh D h.right).resolve_left h.ne]
  exact hh E hs

abbrev Cy (χ : F9.Bicolouring cs) (d : ℕ) := cycles (complex χ) d

def read (x : Cy χ d) (w : W) (A : Cluster χ) : ℤ :=
  sgn χ A.val A.property.1 w * x.val (copy χ A.val A.property.1 w)

theorem read_abs (x : Cy χ d) (w : W) (A : Cluster χ) :
    |read x w A| = |x.val (copy χ A.val A.property.1 w)| := by
  rcases mul_self_eq_one_iff.mp (sgn_sq χ A.val A.property.1 w) with e | e <;>
    simp [read, e]

theorem read_zero (x : Cy χ d) (w : W) (A : Cluster χ) :
    read x w A = 0 ↔ x.val (copy χ A.val A.property.1 w) = 0 := by
  rw [← abs_eq_zero, read_abs, abs_eq_zero]

def base (hf : LabelFace χ f) (A : Cluster χ) :=
  incidence (copy χ f hf 1) (copy χ A.val A.property.1 1)

theorem base_sq (hf : LabelFace χ f) (A : Cluster χ) (hs : f ⊆ A.val)
    (hc : f.card + 1 = Fintype.card B) : base hf A * base hf A = 1 := by
  apply inc_sq
  · exact (copy_sub χ).mpr ⟨hs, fun _ _ ↦ rfl⟩
  · rw [copy_card, copy_card, A.property.2,hc]

theorem inc_read (hf : LabelFace χ f) (A : Cluster χ) (hs : f ⊆ A.val)
    (hc : f.card + 1 = Fintype.card B) (x : Cy χ d) (w : W) :
    let u := copy χ A.val A.property.1 w
    incidence (copy χ f hf w) u * x.val u = sgn χ f hf w * (base hf A * read x w A) := by
  have hu : copy χ f hf 1 ⊆ copy χ A.val A.property.1 1 :=
    (copy_sub χ).mpr ⟨hs, fun _ _ ↦ rfl⟩
  have he := inc_perm (perm χ w) hu (by rw [copy_card,copy_card,A.property.2,hc])
  rw [perm_copy, perm_copy] at he
  let u := copy χ A.val A.property.1 w
  let s := sgn χ A.val A.property.1 w
  change s * incidence (copy χ f hf w) u = base hf A * sgn χ f hf w at he
  have hsq : s*s = 1 := sgn_sq χ _ _ _
  change incidence (copy χ f hf w) u * x.val u =
    sgn χ f hf w * (base hf A * (s * x.val u))
  calc
    _ = (s * incidence (copy χ f hf w) u) * (s * x.val u) := by
      rw [mul_mul_mul_comm,hsq,one_mul]
    _ = _ := by rw [he]; ac_rfl

def fibre (hf : LabelFace χ f) (w : W) :=
  Finset.univ.filter fun z ↦ copy χ f hf z = copy χ f hf w

theorem fibre_mem (hf : LabelFace χ f) (w z : W) :
    z ∈ fibre hf w ↔ copy χ f hf z = copy χ f hf w := by simp [fibre]

theorem Wall.fibre_eq (h : Wall χ A D f) (thin : Thin χ)
    (hd : Fintype.card B = d + 1) (x : Cy χ d) (w : W) :
    base h.valid A * (∑ z ∈ fibre h.valid w, read x z A) +
      base h.valid D * (∑ z ∈ fibre h.valid w, read x z D) = 0 := by
  let t := copy χ f h.valid w
  let u (z : W) (E : Cluster χ) := copy χ E.val E.property.1 z
  let g (s : Finset (Vertex χ)) := incidence t s * x.val s
  let L := fibre h.valid w
  have hall (z : W) (E : Cluster χ) (hs : g (u z E) ≠ 0) :
      z ∈ L ∧ (E = A ∨ E = D) := by
    have hsub : t ⊆ u z E := by
      by_contra hn
      exact hs (by unfold g; rw [inc_zero hn,zero_mul])
    obtain ⟨he, ha⟩ := (copy_sub χ).mp hsub
    exact ⟨(fibre_mem _ _ _).mpr ((copy_eq χ _ _).mpr fun a hm ↦ (ha a hm).symm),
      h.only thin E he⟩
  have pair := pair_bijective χ hd
  let : Finite (Cluster χ) := Finite.of_injective (lift χ hd 1)
    (fun A D he ↦ congrArg Prod.snd (pair.1 (a₁ := (1,A)) (a₂ := (1,D)) he))
  let : Fintype (Cluster χ) := Fintype.ofFinite _
  let e := Equiv.ofBijective _ pair
  have hz : ∑ z : W, ∑ E : Cluster χ, g (u z E) = 0 := by
    rw [← Fintype.sum_prod_type' (fun z E ↦ g (u z E))]
    change ∑ p, g (e p).val = 0
    rw [Equiv.sum_comp e (fun s ↦ g s.val), Bridge.sum_faces_eq _ _ g]
    · have hb := congrFun (LinearMap.mem_ker.mp x.property.2) t
      rw [Bridge.gbd_eq_sum] at hb
      exact hb
    · intro s hs
      unfold g
      rw [(Bridge.mem_suppGrade _ _ _).mp x.property.1 s hs, mul_zero]
  have he : ∑ z ∈ L, (g (u z A) + g (u z D)) = 0 := by
    rw [← hz]
    have hu : ∑ z ∈ L, ∑ E : Cluster χ, g (u z E) = ∑ z : W, ∑ E : Cluster χ, g (u z E) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      exact fun z _ hn ↦ Finset.sum_eq_zero (fun E _ ↦ Classical.byContradiction fun hne ↦ hn (hall z E hne).1)
    rw [← hu]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_pair (f := fun E ↦ g (u z E)) (Ne.symm h.ne)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro E _ hn
    by_contra hne
    exact hn (by simpa using (hall z E hne).2)
  have ht (E : Cluster χ) (hs : f ⊆ E.val) (z) (hz : z ∈ L) :
      g (u z E) = sgn χ f h.valid w * (base h.valid E * read x z E) := by
    have eq := (fibre_mem h.valid w z).mp hz
    unfold g t
    rw [← eq, ← same_sign χ eq]
    exact inc_read _ E hs h.rank x z
  have hs : sgn χ f h.valid w ≠ 0 := by
    intro hn
    have := sgn_sq χ f h.valid w
    rw [hn,zero_mul] at this
    contradiction
  apply mul_left_cancel₀ hs
  rw [mul_zero]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← he]
  apply Finset.sum_congr rfl
  intro z hz
  rw [mul_add, ht A h.left z hz,ht D h.right z hz]

theorem Wall.total_eq (h : Wall χ A D f) (thin : Thin χ)
    (hd : Fintype.card B = d + 1) (x : Cy χ d) :
    base h.valid A * (∑ z, read x z A) +
      base h.valid D * (∑ z, read x z D) = 0 := by
  let u := copy χ f h.valid
  let t := Finset.univ.image u
  have hp (z) (_ : z ∈ (Finset.univ : Finset W)) : u z ∈ t :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to hp (fun z ↦ read x z A),
    ← Finset.sum_fiberwise_of_maps_to hp (fun z ↦ read x z D),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
  exact h.fibre_eq thin hd x w

def Wall.twist (h : Wall χ A D f) := - (base h.valid A * base h.valid D)

theorem Wall.twist_sq (h : Wall χ A D f) : h.twist * h.twist = 1 := by
  unfold twist
  rw [neg_mul_neg,mul_mul_mul_comm,base_sq _ _ h.left h.rank,
    base_sq _ _ h.right h.rank,one_mul]

theorem Wall.solve (h : Wall χ A D f) {a b : ℤ}
    (he : base h.valid A * a + base h.valid D * b = 0) : a = h.twist * b := by
  calc
    a = base h.valid A * (base h.valid A * a) := by
      rw [← mul_assoc,base_sq _ _ h.left h.rank,one_mul]
    _ = h.twist * b := by rw [eq_neg_of_add_eq_zero_left he,twist,mul_neg,neg_mul,mul_assoc]

end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion
open Module F1
open scoped Classical
variable {V J W : Type} [LinearOrder V] [Fintype V] {X : Finset (Finset V)} {p : ℤ}
  [Fintype J] (b : FacetBasis X p J) [LinearOrder W] [Finite W]

theorem FacetBasis.triangular (ord : J → W) (f : J → faces X p)
    (diag : ∀ i, |b.basis.equivFun (facetEval X p (f i)) i| = 1)
    (below : ∀ i j, i ≠ j → ord j ≤ ord i → b.basis.equivFun (facetEval X p (f i)) j = 0) :
    ∃ c : FacetBasis X p J, c.face = f := by
  let v := fun i ↦ facetEval X p (f i)
  let S := Submodule.span ℤ (Set.range v)
  have incl : ∀ i, b.basis i ∈ S := by
    suffices aux : ∀ w, ∀ i, ord i = w → b.basis i ∈ S from fun i ↦ aux _ i rfl
    intro w
    induction w using (wellFounded_gt (α := W)).induction with
    | h w ih =>
      rintro i rfl
      let a := b.basis.equivFun (v i)
      have hm : ∑ j ∈ Finset.univ.erase i, a j • b.basis j ∈ S := by
        apply Submodule.sum_mem
        intro j hj
        by_cases h : ord i < ord j
        · exact S.smul_mem _ (ih _ h j rfl)
        · have hz : a j = 0 := below _ _ (Finset.mem_erase.mp hj).1.symm (le_of_not_gt h)
          rw [hz,zero_smul]
          exact S.zero_mem
      have he := b.basis.sum_equivFun (v i)
      change ∑ j, a j • b.basis j = v i at he
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at he
      have hv : v i ∈ S := Submodule.subset_span ⟨i,rfl⟩
      have hu : a i • b.basis i ∈ S := by
        simpa [← he] using S.sub_mem hv hm
      have ha : |a i| = 1 := diag i
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha with h | h <;> simpa [h] using hu
  have span : ⊤ ≤ S := by
    rw [← b.basis.span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr incl)
  have ind := linearIndependent_of_top_le_span_of_card_eq_finrank (b := v) span
    (Module.finrank_eq_card_basis b.basis).symm
  exact ⟨⟨f, Basis.mk ind span, fun i ↦ Basis.mk_apply _ _ _⟩,rfl⟩

theorem FacetBasis.filtered (ord : J → W) (f : J → faces X p)
    (h : ∀ i (x : cycles X p), (∀ j, ord i < ord j → x.val (b.face j).val = 0) →
      |x.val (f i).val| = |x.val (b.face i).val|) :
    ∃ c : FacetBasis X p J, c.face = f := by
  have he (i j) (hji : ord j ≤ ord i) :
      |b.basis.equivFun (facetEval X p (f i)) j| = |if j = i then (1:ℤ) else 0| := by
    rw [b.coefficient, h i _ (fun k hk ↦ ?_), b.unitCycle_apply]
    rw [b.unitCycle_apply, ite_eq_right (fun e : j = k ↦ ne_of_lt (hji.trans_lt hk) (congrArg ord e))]
  exact b.triangular ord f (fun i ↦ by simpa using he i i le_rfl)
    (fun i j hn hj ↦ by simpa [hn.symm] using he i j hj)

theorem FacetBasis.exchange (i : J) (t : faces X p)
    (h : |b.basis.equivFun (facetEval X p t) i| = 1) :
    ∃ c : FacetBasis X p J, c.face i = t ∧ ∀ j, j ≠ i → c.face j = b.face j := by
  let f := Function.update b.face i t
  have hx : ∃ c : FacetBasis X p J, c.face = f := by
    apply b.triangular (fun j ↦ if j = i then (0 : Fin 2) else 1) f
    · intro j
      by_cases he : j = i
      · subst j; simpa [f] using h
      simp [f,he,← b.basis_eq]
    · intro j k hn hk
      by_cases he : j = i
      · subst j; simp [hn.symm] at hk
      simp [f,he,← b.basis_eq,hn]
  obtain ⟨c,hc⟩ := hx
  exact ⟨c,by simp [hc,f],fun j hj ↦ by simp [hc,f,hj]⟩

end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [LinearOrder W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d m : ℕ} {f : Labs B} {A D : Cluster χ}

def Fresh (hf : LabelFace χ f) (w : W) : Prop :=
  ∀ z ∈ fibre hf w, w ≤ z

def Invariant (w : W) (P : Cluster χ → Prop) : Prop :=
  ∀ {A D : Cluster χ} {f : Labs B} (h : Wall χ A D f), Fresh h.valid w → (P A ↔ P D)

def Joined (w : W) (A D : Cluster χ) : Prop :=
  ∀ P, Invariant w P → (P A ↔ P D)

theorem Joined.refl (w : W) (A : Cluster χ) : Joined w A A := fun _ _ ↦ Iff.rfl

theorem Joined.symm {w : W} (h : Joined w A D) : Joined w D A :=
  fun _ hp ↦ (h _ hp).symm

theorem Joined.trans {w : W} {E : Cluster χ} (h : Joined w A D) (k : Joined w D E) :
    Joined w A E := fun _ hp ↦ (h _ hp).trans (k _ hp)

theorem Wall.joined (h : Wall χ A D f) {w : W} (hf : Fresh h.valid w) :
    Joined w A D := fun _ hp ↦ hp h hf

def Later (x : Cy χ d) (w : W) : Prop := ∀ z, w < z → ∀ A, read x z A = 0

theorem Wall.leading (h : Wall χ A D f) (thin : Thin χ) (hd : Fintype.card B = d + 1)
    (x : Cy χ d) (w : W) (hf : Fresh h.valid w) (zero : Later x w) :
    read x w A = h.twist * read x w D := by
  have e (T : Cluster χ) : ∑ z ∈ fibre h.valid w, read x z T = read x w T := by
    rw [Finset.sum_eq_single_of_mem w ((fibre_mem _ _ _).mpr rfl)]
    exact fun z hz hn ↦ zero z (lt_of_le_of_ne (hf _ hz) hn.symm) T
  simpa only [e] using h.solve (h.fibre_eq thin hd x w)

theorem Joined.abs_eq {w : W} (h : Joined w A D) (thin : Thin χ)
    (hd : Fintype.card B = d + 1) (x : Cy χ d) (zero : Later x w) :
    |read x w A| = |read x w D| := by
  refine (h (fun T ↦ |read x w A| = |read x w T|) ?_).mp rfl
  intro E F g wall hf
  dsimp only
  rw [wall.leading thin hd x w hf zero]
  rcases mul_self_eq_one_iff.mp wall.twist_sq with e | e <;> simp [e]

namespace Schedule
variable (S : Schedule χ d m)

abbrev w (i : Fin m) := (S.slot i).1
abbrev a (i : Fin m) := (S.slot i).2
abbrev fac (i : Fin m) := (lift χ S.hd (S.w i) (S.a i)).val
abbrev J := {i // S.res i = S.fac i}
abbrev b := S.intervals.homologyBasis

theorem locate (w : W) (A : Cluster χ) : ∃ i, S.w i = w ∧ S.a i = A := by
  obtain ⟨i,e⟩ := S.slot.surjective (w,A)
  exact ⟨i,congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem face_read (x : Cy χ d) (j : S.J) :
    |read x (S.w j) (S.a j)| = |x.val (S.b.face j).val| := read_abs _ _ _

theorem pivot_at (thin : Thin χ) (i : Fin m) :
    ∃ j : S.J, S.w j = S.w i ∧ Joined (S.w i) (S.a i) (S.a j) := by
  induction i using (wellFounded_gt (α := Fin m)).induction with
  | h i ih =>
    by_cases he : S.res i = S.fac i
    · exact ⟨⟨i,he⟩,rfl,Joined.refl _ _⟩
    have hsub : S.res i ⊆ S.fac i := S.intervals.intervals.subset i
    obtain ⟨x,hx,hn⟩ : ∃ x ∈ S.fac i, x ∉ S.res i := by
      by_contra! h
      exact he (Finset.Subset.antisymm hsub fun _ hu ↦ h _ hu)
    let A := S.a i
    let w := S.w i
    let f := A.val.erase x.point.1
    have hm : x.point.1 ∈ A.val := (in_copy χ (hf := A.property.1) (w := w) hx).1
    have hfa : f ⊆ A.val := Finset.erase_subset _ _
    have hf := label_sub χ A.property.1 hfa
    have hc : f.card + 1 = Fintype.card B := by
      rw [← A.property.2]
      exact Finset.card_erase_add_one hm
    have hss : copy χ f hf w ⊆ S.fac i :=
      (copy_sub χ (hg := A.property.1) (z := w)).mpr ⟨hfa, fun _ _ ↦ rfl⟩
    have hn' : x ∉ copy χ f hf w :=
      fun ha ↦ Finset.notMem_erase _ _ (in_copy χ ha).1
    have hu : copy χ f hf w = (S.fac i).erase x := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hss,hn'⟩)
      rw [Finset.card_erase_of_mem hx,copy_card,show (S.fac i).card = _ from S.intervals.size i]
      have := S.hd
      omega
    have first : ∀ j, j < i → ¬ copy χ f hf w ⊆ S.fac j :=
      (S.intervals.intervals.first i _ hss).mpr (by rw [hu]; exact Finset.subset_erase.mpr ⟨hsub,hn⟩)
    obtain ⟨D,hD,hd,_⟩ := other χ thin A hfa hc
    have hw : Wall χ A D f := ⟨hD,hfa,hd,hc⟩
    have late (z : W) (hz : z ∈ fibre hf w) :
        ∃ k, i < k ∧ S.w k = z ∧ S.a k = D := by
      obtain ⟨k,hk,ha⟩ := S.locate z D
      refine ⟨k,lt_of_le_of_ne (le_of_not_gt ?_) ?_,hk,ha⟩
      · intro hki
        apply first k hki
        rw [← (fibre_mem _ _ _).mp hz]
        unfold fac
        rw [hk,ha]
        exact (copy_sub χ (hg := D.property.1) (z := z)).mpr ⟨hd,fun _ _ ↦ rfl⟩
      · intro h
        subst k
        exact hD ha.symm
    have fresh : Fresh hw.valid w := by
      intro z hz
      obtain ⟨k, hik, rfl,_⟩ := late z hz
      exact S.mono _ _ hik
    obtain ⟨k,hik,hk,ha⟩ := late w ((fibre_mem _ _ _).mpr rfl)
    obtain ⟨j,hj,he⟩ := ih k hik
    rw [hk,ha] at he
    exact ⟨j,hj.trans hk,(hw.joined fresh).trans he⟩

theorem pivot (thin : Thin χ) (w : W) (A : Cluster χ) :
    ∃ j : S.J, S.w j = w ∧ Joined w A (S.a j) := by
  obtain ⟨i,rfl,rfl⟩ := S.locate w A
  exact S.pivot_at thin i

structure Roots where
  pick : S.J → Cluster χ
  path : ∀ j : S.J, Joined (S.w j) (S.a j) (pick j)

variable {S}
namespace Roots
variable (r : S.Roots)

theorem covers (thin : Thin χ) (w : W) (A : Cluster χ) :
    ∃ j : S.J, S.w j = w ∧ Joined w A (r.pick j) := by
  obtain ⟨j,rfl,hj⟩ := S.pivot thin w A
  exact ⟨j,rfl,hj.trans (r.path j)⟩

theorem vanish (thin : Thin χ) (x : Cy χ d) (w : W)
    (h : ∀ j : S.J, w < S.w j → read x (S.w j) (r.pick j) = 0) : Later x w := by
  intro z
  induction z using (wellFounded_gt (α := W)).induction with
  | h z ih =>
    intro hwz A
    obtain ⟨j,rfl,hj⟩ := r.covers thin z A
    have zero : Later x (S.w j) := fun t ht ↦ ih t ht (hwz.trans ht)
    rw [← abs_eq_zero,hj.abs_eq thin S.hd x zero,h j hwz,abs_zero]

def selected (j : S.J) := lift χ S.hd (S.w j) (r.pick j)
end Roots

variable (S)
def usual : S.Roots := ⟨fun j ↦ S.a j,fun _ ↦ Joined.refl _ _⟩

theorem pivot_unique (thin : Thin χ) (j k : S.J) (hw : S.w j = S.w k)
    (h : Joined (S.w j) (S.a j) (S.a k)) : j = k := by
  by_contra hn
  let x := S.b.unitCycle j
  have zero : Later x (S.w j) := by
    apply S.usual.vanish thin
    intro i hi
    change read x (S.w i) (S.a i) = 0
    rw [← abs_eq_zero,S.face_read]
    unfold x
    rw [S.b.unitCycle_apply,ite_eq_right (show j ≠ i by rintro rfl; exact lt_irrefl _ hi),abs_zero]
  have e := h.abs_eq thin S.hd x zero
  rw [S.face_read,hw,S.face_read] at e
  simp [x,FacetBasis.unitCycle_apply,hn] at e

theorem prefix_basis (thin : Thin χ) (r : S.Roots) :
    ∃ b : FacetBasis (complex χ) d S.J, b.face = r.selected := by
  apply S.b.filtered (fun j ↦ S.w j)
  intro i x hx
  have hz : Later x (S.w i) := by
    apply S.usual.vanish thin
    intro j hj
    change read x (S.w j) (S.a j) = 0
    rw [← abs_eq_zero, S.face_read,hx j hj,abs_zero]
  exact (read_abs x (S.w i) (r.pick i)).symm.trans
    (((r.path i).abs_eq thin S.hd x hz).symm.trans (S.face_read x i))

theorem choose_roots (P : W → Cluster χ → Prop)
    (sep : ∀ w A D, P w A → P w D → Joined w A D → A = D) (thin : Thin χ) :
    ∃ r : S.Roots, ∀ w A, P w A → ∃ j : S.J, S.w j = w ∧ r.pick j = A := by
  have choice (j : S.J) : ∃ E, Joined (S.w j) (S.a j) E ∧
      ∀ D, P (S.w j) D → Joined (S.w j) (S.a j) D → E = D := by
    by_cases h : ∃ E, P (S.w j) E ∧ Joined (S.w j) (S.a j) E
    · obtain ⟨E,hp,he⟩ := h
      exact ⟨E,he,fun _ hq hh ↦ sep _ _ _ hp hq (he.symm.trans hh)⟩
    · exact ⟨_,Joined.refl _ _,fun D hq hh ↦ (h ⟨D,hq,hh⟩).elim⟩
  choose pick path matchP using choice
  refine ⟨⟨pick,path⟩,fun w A hA ↦ ?_⟩
  obtain ⟨j,rfl,hj⟩ := S.pivot thin w A
  exact ⟨j,rfl,matchP j A hA hj.symm⟩

end Schedule
end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
local notation "α" => F9.simpleRoot
variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d m : ℕ} {f : Labs B} {A D : Cluster χ}

theorem simple_fix (i : B) (hi : Sum.inl i ∈ A.val) (a : Label B 0)
    (ha : a ∈ A.val) (hne : a ≠ Sum.inl i) :
    ρ cs (cs.simple i) (lambda χ a) = lambda χ a := by
  have hc := A.property.1.2 _ hi _ ha hne.symm
  have hz : root a i = 0 := by
    rcases a with j | ⟨v,k⟩
    · have hij : i ≠ j := hc
      simp only [root,Finsupp.neg_apply,neg_eq_zero]
      exact F8.Inv.simpleRoot_apply_of_ne hij
    · exact hc
  rw [lambda, F9.Glue.geometricRepresentation_simple_apply,pair_lambda,
    hz,mul_zero,zero_div,mul_zero,zero_smul,sub_zero]

theorem flips_share (i : B) (hi : Sum.inl i ∈ A.val) (hf : LabelFace χ f)
    (hs : f ⊆ A.val) (hn : Sum.inl i ∉ f) (w : W) : w * cs.simple i ∈ fibre hf w := by
  rw [fibre_mem,copy_eq]
  intro a ha
  have hne : a ≠ Sum.inl i := fun he ↦ hn (he ▸ ha)
  refine Prod.ext rfl ?_
  change ρ cs (w * cs.simple i) (lambda χ a) = ρ cs w (lambda χ a)
  rw [F9.Glue.geometricRepresentation_mul_apply,simple_fix (A := A) i hi a (hs ha) hne]

variable [LinearOrder W]
namespace Schedule
variable (S : Schedule χ d m)

include S in
theorem separates {w : W} (i : B) (h : cs.IsRightDescent w i) :
    Invariant (χ := χ) w (fun A ↦ Sum.inl i ∈ A.val) := by
  intro A D f t hf
  have hlt : w * cs.simple i < w := S.order _ _ h
  have force (E : Cluster χ) (hs : f ⊆ E.val) (hi : Sum.inl i ∈ E.val) :
      Sum.inl i ∈ f := by
    by_contra hn
    exact (not_le_of_gt hlt) (hf _ (flips_share (A := E) i hi t.valid hs hn w))
  exact ⟨fun hi ↦ t.right (force A t.left hi),fun hi ↦ t.left (force D t.right hi)⟩

theorem two_roots (thin : Thin χ) (D : Cluster χ) (hp : Positive D.val) :
    ∃ r : S.Roots, (∀ w, ∃ j : S.J, S.w j = w ∧ r.pick j = D) ∧
      ∀ w, w ≠ 1 → ∃ j : S.J, S.w j = w ∧ r.pick j = neg χ := by
  let P (w : W) (A : Cluster χ) := A = D ∨ (w ≠ 1 ∧ A = neg χ)
  have bad (w : W) (hw : w ≠ 1) (h : Joined w (neg χ) D) : False := by
    obtain ⟨i,hi⟩ := cs.exists_rightDescent_of_ne_one hw
    exact hp (.inl i) ((h _ (S.separates i hi)).mp (neg_has χ i))
  have sep : ∀ w A E, P w A → P w E → Joined w A E → A = E := by
    rintro w A E (rfl|⟨hn,rfl⟩) (rfl|⟨hk,rfl⟩) hj
    · rfl
    · exact (bad _ hk hj.symm).elim
    · exact (bad _ hn hj).elim
    · rfl
  obtain ⟨r,hr⟩ := S.choose_roots P sep thin
  exact ⟨r,fun w ↦ hr w D (Or.inl rfl),fun w hw ↦ hr w _ (Or.inr ⟨hw,rfl⟩)⟩

end Schedule
end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [LinearOrder W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d m : ℕ} {f : Labs B} {A D : Cluster χ}

def total (x : Cy χ d) (A : Cluster χ) := ∑ z, read x z A

namespace Schedule
variable (S : Schedule χ d m)

theorem drop (i : Fin m) (x : Vertex χ) (hx : x ∈ S.fac i) :
    ∃ f : Labs B, ∃ hf : LabelFace χ f, f ⊆ (S.a i).val ∧
      f.card + 1 = Fintype.card B ∧ copy χ f hf (S.w i) = (S.fac i).erase x := by
  let A := S.a i
  let w := S.w i
  let f := A.val.erase x.point.1
  have hm : x.point.1 ∈ A.val := (in_copy χ (hf := A.property.1) (w := w) hx).1
  have hfa : f ⊆ A.val := Finset.erase_subset _ _
  have hf := label_sub χ A.property.1 hfa
  have hc : f.card + 1 = Fintype.card B := by
    rw [← A.property.2]
    exact Finset.card_erase_add_one hm
  have hss : copy χ f hf w ⊆ S.fac i :=
    (copy_sub χ (hg := A.property.1) (z := w)).mpr ⟨hfa, fun _ _ ↦ rfl⟩
  have hn' : x ∉ copy χ f hf w :=
    fun ha ↦ Finset.notMem_erase _ _ (in_copy χ ha).1
  refine ⟨f,hf,hfa,hc,Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hss,hn'⟩) ?_⟩
  rw [Finset.card_erase_of_mem hx,copy_card,show (S.fac i).card = _ from S.intervals.size i]
  have := S.hd
  omega

theorem over_first (w : W) (s : Finset (Vertex χ))
    (early : ∀ i, s ⊆ S.fac i → w ≤ S.w i) (A D : Cluster χ)
    (hA : s ⊆ copy χ A.val A.property.1 w) (hD : s ⊆ copy χ D.val D.property.1 w) :
    Joined w A D := by
  let R := {i : Fin m | s ⊆ S.fac i}
  obtain ⟨a,ha,he⟩ := S.locate w A
  obtain ⟨b,hb,hf⟩ := S.locate w D
  have am : a ∈ R := by change s ⊆ S.fac a; unfold fac; rw [ha,he]; exact hA
  have bm : b ∈ R := by change s ⊆ S.fac b; unfold fac; rw [hb,hf]; exact hD
  obtain ⟨k,hk,hmin⟩ := (wellFounded_lt (α := Fin m)).has_min R ⟨a,am⟩
  have aux (i : Fin m) (hi : i ∈ R) (hw : S.w i = w) :
      Joined w (S.a i) (S.a k) := by
    induction i using (wellFounded_lt (α := Fin m)).induction with
    | h i ih =>
      by_cases hik : i = k
      · subst i; exact Joined.refl _ _
      have hki : k < i := lt_of_le_of_ne (le_of_not_gt (hmin i hi)) (Ne.symm hik)
      have hres : ¬ S.res i ⊆ s := fun h ↦
        (S.intervals.intervals.first i _ hi).mpr h k hki hk
      obtain ⟨x,hx,hn⟩ : ∃ x ∈ S.res i, x ∉ s := by
        by_contra! h
        exact hres (fun _ hm ↦ h _ hm)
      obtain ⟨f,hf,hs,hc,hm⟩ := S.drop i x (S.intervals.intervals.subset i hx)
      have hss : s ⊆ copy χ f hf (S.w i) := by rw [hm]; exact Finset.subset_erase.mpr ⟨hi,hn⟩
      have hn' : ¬ S.res i ⊆ copy χ f hf (S.w i) := by
        rw [hm]; exact fun h ↦ Finset.notMem_erase x _ (h hx)
      obtain ⟨j,hj,hsub⟩ : ∃ j, j < i ∧ copy χ f hf (S.w i) ⊆ S.fac j := by
        by_contra! h
        exact hn' ((S.intervals.intervals.first i _ (by rw [hm]; exact Finset.erase_subset ..)).mp h)
      have hs' := hss.trans hsub
      have hwj : S.w j = w := le_antisymm ((S.mono _ _ hj).trans_eq hw) (early _ hs')
      have hne : S.a j ≠ S.a i := fun e ↦ (ne_of_lt hj)
        (S.slot.injective (Prod.ext (hwj.trans hw.symm) e))
      have wall : Wall χ (S.a i) (S.a j) f := ⟨hne,hs,
        ((copy_sub χ (hg := (S.a j).property.1) (z := S.w j)).mp hsub).1,hc⟩
      have fresh : Fresh wall.valid w := by
        intro z hz
        obtain ⟨l,hl,hel⟩ := S.locate z (S.a i)
        rw [← hl]
        apply early
        unfold fac
        rw [hl,hel]
        have heq := (fibre_mem _ _ _).mp hz
        rw [hw,← heq] at hss
        exact hss.trans ((copy_sub χ (hg := (S.a i).property.1) (z := z)).mpr ⟨hs,fun _ _ ↦ rfl⟩)
      exact (wall.joined fresh).trans (ih j hj hs' hwj)
  rw [← he,← hf]
  exact (aux a am ha).trans (aux b bm hb).symm

include S in
theorem one_le (w : W) : (1 : W) ≤ w := by
  by_cases h : w = 1
  · rw [h]
  · have hpos := Nat.pos_of_ne_zero (mt (cs.length_eq_zero_iff).mp h)
    exact le_of_lt (S.order 1 w (by simpa using hpos))

include S in
theorem entire (A D : Cluster χ) : Joined (1:W) A D :=
  S.over_first 1 ∅ (fun _ _ ↦ S.one_le _) A D (Finset.empty_subset _) (Finset.empty_subset _)

include S in
theorem sums (thin : Thin χ) (A D : Cluster χ) :
    ∃ ε : ℤ, ε * ε = 1 ∧ ∀ x : Cy χ d, total x A = ε * total x D := by
  let P (E : Cluster χ) := ∃ ε : ℤ, ε * ε = 1 ∧ ∀ x : Cy χ d, total x A = ε * total x E
  refine ((S.entire A D) P ?_).mp ⟨1,by simp,by simp⟩
  intro E F g wall _
  have he (x : Cy χ d) : total x E = wall.twist * total x F :=
    wall.solve (wall.total_eq thin S.hd x)
  constructor
  · rintro ⟨e,hs,hu⟩
    exact ⟨e * wall.twist,by rw [mul_mul_mul_comm,hs,wall.twist_sq,one_mul],
      fun x ↦ by rw [hu,he,mul_assoc]⟩
  · rintro ⟨e,hs,hu⟩
    exact ⟨e * wall.twist,by rw [mul_mul_mul_comm,hs,wall.twist_sq,one_mul],
      fun x ↦ by rw [hu,he,mul_assoc,← mul_assoc wall.twist,wall.twist_sq,one_mul]⟩

end Schedule
end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
local notation "α" => F9.simpleRoot
variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d m : ℕ} {f : Labs B} {A D : Cluster χ}

def flip (χ : F9.Bicolouring cs) (i : B) : Cluster χ :=
  (support χ (Finset.univ.erase i)).choose

theorem flip_has (χ : F9.Bicolouring cs) (i j : B) :
    Sum.inl j ∈ (flip χ i).val ↔ j ≠ i := by
  simpa [flip] using (support χ (Finset.univ.erase i)).choose_spec j

omit [Fintype B] [Fintype W] in
theorem simple_agree {i j : B} (hne : i ≠ j) (v : B →₀ ℝ)
    (h : ρ cs (cs.simple i) v = ρ cs (cs.simple j) v) :
    ρ cs (cs.simple i) v = v := by
  rw [F9.Glue.geometricRepresentation_simple_apply,
    F9.Glue.geometricRepresentation_simple_apply] at h
  have hz := congrArg (fun x : B →₀ ℝ ↦ x i) h
  have hi : (α j : B →₀ ℝ) i = 0 := F8.Inv.simpleRoot_apply_of_ne hne
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,F9.Glue.simpleRoot_apply_self,
    hi,mul_one,mul_zero,sub_zero] at hz
  rw [F9.Glue.geometricRepresentation_simple_apply,sub_eq_self.mp hz,zero_smul,sub_zero]

theorem neg_moves (χ : F9.Bicolouring cs) (i : B) :
    ρ cs (cs.simple i) (lambda χ (.inl i : Label B 0)) ≠ lambda χ (.inl i : Label B 0) := by
  rw [lambda,F9.Glue.geometricRepresentation_simple_apply,pair_lambda]
  intro he
  have hn : colourSign χ i ≠ 0 := by unfold colourSign; split <;> norm_num
  have h := sub_eq_self.mp he
  simp [root,F9.Glue.simpleRoot_apply_self,hn,F9.Glue.simpleRoot_ne_zero] at h

variable [LinearOrder W]
namespace Schedule
variable (S : Schedule χ d m)

structure Marked (r : S.Roots) where
  row : W → S.J
  sheet : ∀ w, S.w (row w) = w
  negAt : ∀ w, r.pick (row w) = neg χ
  extra : ∀ w i, cs.IsRightDescent w i → ∃ j : S.J, S.w j = w ∧ r.pick j = flip χ i

theorem marking (thin : Thin χ) : ∃ r : S.Roots, Nonempty (S.Marked r) := by
  let P (w : W) (T : Cluster χ) := T = neg χ ∨ ∃ i, cs.IsRightDescent w i ∧ T = flip χ i
  have diff (w) (i) (hi : cs.IsRightDescent w i) (E : Cluster χ)
      (hj : Joined w E (flip χ i)) (he : Sum.inl i ∈ E.val) : False :=
    (flip_has χ i i).mp ((hj _ (S.separates i hi)).mp he) rfl
  have hs : ∀ w A D, P w A → P w D → Joined w A D → A = D := by
    rintro w A D (rfl|⟨i,hi,rfl⟩) (rfl|⟨j,hj,rfl⟩) h
    · rfl
    · exact (diff w j hj _ h (neg_has χ j)).elim
    · exact (diff w i hi _ h.symm (neg_has χ i)).elim
    · by_cases e : i = j
      · rw [e]
      · exact (diff w i hi _ h.symm ((flip_has χ j i).mpr e)).elim
  obtain ⟨r,h⟩ := S.choose_roots P hs thin
  choose k hw hn using fun w ↦ h w (neg χ) (Or.inl rfl)
  exact ⟨r,⟨⟨k,hw,hn,fun w i hi ↦ h w _ (Or.inr ⟨i,hi,rfl⟩)⟩⟩⟩

include S in
theorem simple_early {w : W} (i : B) (hw : w < cs.simple i) :
    w = 1 ∨ ∃ j, i ≠ j ∧ w = cs.simple j := by
  have h : cs.length w ≤ 1 := le_of_not_gt fun hn ↦
    (not_lt.mpr hw.le) (S.order _ _ (by rwa [cs.length_simple]))
  by_cases he : cs.length w = 0
  · exact Or.inl (cs.length_eq_zero_iff.mp he)
  obtain ⟨j, h⟩ := cs.length_eq_one_iff.mp (show cs.length w = 1 by omega)
  exact Or.inr ⟨j,fun e ↦ hw.ne (h.trans (congrArg cs.simple e.symm)),h⟩

include S in
theorem simple_connected (i : B) (ha : Sum.inl i ∈ A.val) :
    Joined (cs.simple i) (neg χ) A := by
  have hf := label_sub χ (neg χ).property.1 (Finset.singleton_subset_iff.mpr (neg_has χ i))
  let s := copy χ {Sum.inl i} hf (cs.simple i)
  apply S.over_first (cs.simple i) s
  · intro j hj
    have he := ((copy_sub χ (hg := (S.a j).property.1) (z := S.w j)).mp hj).2
      _ (Finset.mem_singleton_self _)
    have h : ρ cs (cs.simple i) (lambda χ (.inl i : Label B 0)) =
        ρ cs (S.w j) (lambda χ (.inl i : Label B 0)) := congrArg Prod.snd he
    apply le_of_not_gt
    intro hn
    apply neg_moves χ i
    rcases S.simple_early i hn with e | ⟨k,hk,e⟩
    · rw [h,e,F9.Glue.geometricRepresentation_one_apply]
    · rw [e] at h
      exact simple_agree hk _ h
  · exact (copy_sub χ).mpr ⟨Finset.singleton_subset_iff.mpr (neg_has χ i),fun _ _ ↦ rfl⟩
  · exact (copy_sub χ).mpr ⟨Finset.singleton_subset_iff.mpr ha,fun _ _ ↦ rfl⟩

include S in
theorem simple_higher (i : B) (hf : LabelFace χ f) (fresh : Fresh hf (cs.simple i))
    (z : W) (hz : z ∈ fibre hf (cs.simple i)) (hn : z ≠ cs.simple i) : 1 < cs.length z := by
  have h1 : 1 ∉ fibre hf (cs.simple i) := fun h ↦
    (not_le_of_gt (show (1:W) < cs.simple i from S.order _ _ (by simp))) (fresh _ h)
  by_contra! h
  have hp : cs.length z ≠ 0 := fun he ↦ h1 ((cs.length_eq_zero_iff.mp he) ▸ hz)
  obtain ⟨j,rfl⟩ := cs.length_eq_one_iff.mp (show cs.length z = 1 by omega)
  apply h1
  rw [fibre_mem,copy_eq]
  intro a ha
  have he := (copy_eq χ _ _).mp ((fibre_mem _ _ _).mp hz) a ha
  refine Prod.ext rfl ?_
  change ρ cs 1 (lambda χ a) = ρ cs (cs.simple i) (lambda χ a)
  rw [F9.Glue.geometricRepresentation_one_apply]
  exact (simple_agree (fun e : i = j ↦ hn (congrArg cs.simple e.symm)) _
    (congrArg Prod.snd he.symm)).symm

end Schedule
end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [LinearOrder W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d m : ℕ} {f : Labs B} {A D : Cluster χ}

def AboveOne (x : Cy χ d) := ∀ z, 1 < cs.length z → ∀ E, read x z E = 0

namespace Schedule
variable (S : Schedule χ d m)

include S in
theorem on_simple (thin : Thin χ) (i : B) (x : Cy χ d) (hz : AboveOne x)
    (h : Wall χ A D f) (hf : Fresh h.valid (cs.simple i)) :
    read x (cs.simple i) A = h.twist * read x (cs.simple i) D := by
  have e (T : Cluster χ) :
      ∑ z ∈ fibre h.valid (cs.simple i), read x z T = read x (cs.simple i) T := by
    rw [Finset.sum_eq_single_of_mem _ ((fibre_mem _ _ _).mpr rfl)]
    exact fun z hm hn ↦ hz z (S.simple_higher i h.valid hf z hm hn) T
  simpa only [e] using h.solve (h.fibre_eq thin S.hd x (cs.simple i))

include S in
theorem simple_zero (thin : Thin χ) (i : B) (x : Cy χ d) (hz : AboveOne x)
    (h : Joined (cs.simple i) A D) :
    read x (cs.simple i) A = 0 ↔ read x (cs.simple i) D = 0 := by
  refine h (fun E ↦ read x (cs.simple i) E = 0) ?_
  intro E F g wall hf
  dsimp only
  rw [S.on_simple thin i x hz wall hf]
  rcases mul_self_eq_one_iff.mp wall.twist_sq with he | he <;> simp [he]

include S in
theorem simple_total (thin : Thin χ) (i : B) (x : Cy χ d) (hz : AboveOne x)
    (h : Joined (cs.simple i) A D) :
    total x A = read x (cs.simple i) A ↔ total x D = read x (cs.simple i) D := by
  refine h (fun E ↦ total x E = read x (cs.simple i) E) ?_
  intro E F g wall hf
  have he : total x E = wall.twist * total x F := wall.solve (wall.total_eq thin S.hd x)
  dsimp only
  rw [he,S.on_simple thin i x hz wall hf]
  rcases mul_self_eq_one_iff.mp wall.twist_sq with he | he <;> simp [he]

variable {S} {r : S.Roots}
namespace Marked
variable (M' : S.Marked r) {b : FacetBasis (complex χ) d S.J}
  (hb : b.face = r.selected)

theorem row_inj : Function.Injective M'.row :=
  fun i j e ↦ (M'.sheet i).symm.trans ((congrArg S.w (congrArg Subtype.val e)).trans (M'.sheet j))

def rows : B ↪ S.J := ⟨fun i ↦ M'.row (cs.simple i), M'.row_inj.comp (F9.Glue.simple_injective cs)⟩

include hb in
theorem unit_abs (i : B) (j : S.J) :
    |read (b.unitCycle (M'.rows i)) (S.w j) (r.pick j)| =
      |if M'.rows i = j then (1 : ℤ) else 0| := by
  rw [← b.unitCycle_apply, hb]
  exact read_abs _ _ _

include hb in
theorem longer (thin : Thin χ) (i : B) : AboveOne (b.unitCycle (M'.rows i)) := by
  have hu : Later (b.unitCycle (M'.rows i)) (cs.simple i) := by
    apply r.vanish thin
    intro j hj
    have hn : M'.rows i ≠ j := by
      intro e
      subst j
      change cs.simple i < S.w (M'.row (cs.simple i)) at hj
      rw [M'.sheet] at hj
      exact lt_irrefl _ hj
    rw [← abs_eq_zero,M'.unit_abs hb,ite_eq_right hn,abs_zero]
  exact fun z hz ↦ hu z (S.order _ _ (by rwa [cs.length_simple]))

include hb in
theorem support_simple (thin : Thin χ) (i j : B) (A : Cluster χ)
    (h : read (b.unitCycle (M'.rows i)) (cs.simple j) A ≠ 0) :
    i = j ∧ Sum.inl i ∈ A.val := by
  obtain ⟨k,hk,he⟩ := r.covers thin (cs.simple j) A
  have e : M'.rows i = k := by
    by_contra hn
    apply h
    apply (S.simple_zero thin j _ (M'.longer hb thin i) he).mpr
    rw [← hk,← abs_eq_zero,M'.unit_abs hb,ite_eq_right hn,abs_zero]
  subst k
  have heq : i = j := (F9.Glue.simple_injective cs) ((M'.sheet _).symm.trans hk)
  subst j
  have hi : cs.IsRightDescent (cs.simple i) i := by
    unfold CoxeterSystem.IsRightDescent
    rw [cs.simple_mul_simple_self, cs.length_simple]
    simp
  refine ⟨rfl,(he _ (S.separates i hi)).mpr ?_⟩
  change Sum.inl i ∈ (r.pick (M'.row (cs.simple i))).val
  rw [M'.negAt]
  exact neg_has _ _

include hb in
theorem at_neg (i : B) (w : W) :
    read (b.unitCycle (M'.rows i)) w (neg χ) =
      if cs.simple i = w then sgn χ (neg χ).val (neg χ).property.1 (cs.simple i) else 0 := by
  have h := b.unitCycle_apply (M'.rows i) (M'.row w)
  rw [hb, Roots.selected, M'.sheet, M'.negAt] at h
  change (b.unitCycle _).val (copy χ (neg χ).val (neg χ).property.1 w) =
      if M'.row (cs.simple i) = M'.row w then 1 else 0 at h
  simp only [M'.row_inj.eq_iff] at h
  unfold read
  rw [h]
  split
  · rename_i e
    rw [e,mul_one]
  · exact mul_zero _

include hb in
theorem sum_axis (thin : Thin χ) (i : B) (A : Cluster χ) :
    total (b.unitCycle (M'.rows i)) A =
      read (b.unitCycle (M'.rows i)) 1 A + read (b.unitCycle (M'.rows i)) (cs.simple i) A := by
  have hn : (1:W) ≠ cs.simple i := by
    intro e
    have := congrArg cs.length e
    simp at this
  unfold total
  rw [← Finset.sum_subset (Finset.subset_univ ({1,cs.simple i} : Finset W)) ?_,
    Finset.sum_pair hn]
  intro z _ hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  by_cases hl : 1 < cs.length z
  · exact M'.longer hb thin i z hl A
  have he : cs.length z ≠ 0 := fun h ↦ hz.1 (cs.length_eq_zero_iff.mp h)
  obtain ⟨j,rfl⟩ := cs.length_eq_one_iff.mp (show cs.length z = 1 by omega)
  by_contra h
  exact hz.2 (congrArg cs.simple (M'.support_simple hb thin i j A h).1.symm)

include hb in
theorem neg_total (i : B) :
    total (b.unitCycle (M'.rows i)) (neg χ) =
      sgn χ (neg χ).val (neg χ).property.1 (cs.simple i) := by
  simp [total,M'.at_neg hb]

include hb in
theorem identity_column (thin : Thin χ) (A : Cluster χ) :
    ∃ u : ℤ, u * u = 1 ∧ ∀ i,
      b.basis.equivFun (facetEval _ _ (lift χ S.hd 1 A)) (M'.rows i) =
      u * (sgn χ (neg χ).val (neg χ).property.1 (cs.simple i) *
        (if Sum.inl i ∈ A.val then 0 else 1)) := by
  obtain ⟨e,he,ht⟩ := S.sums thin A (neg χ)
  refine ⟨sgn χ A.val A.property.1 1 * e, by rw [mul_mul_mul_comm,sgn_sq,he,mul_one],?_⟩
  intro i
  let x := b.unitCycle (M'.rows i)
  have htot := ht x
  rw [M'.neg_total hb] at htot
  have h : read x 1 A = e * (sgn χ (neg χ).val (neg χ).property.1 (cs.simple i) *
      (if Sum.inl i ∈ A.val then 0 else 1)) := by
    have ha := M'.sum_axis hb thin i A
    split
    · rename_i hi
      have hc : total x A = read x (cs.simple i) A :=
        (S.simple_total thin i x (M'.longer hb thin i) (S.simple_connected i hi)).mp
          (by rw [M'.neg_total hb,M'.at_neg hb,ite_eq_left rfl])
      rw [mul_zero,mul_zero]
      exact add_right_cancel (ha.symm.trans (hc.trans (zero_add _).symm))
    · rename_i hi
      have hz : read x (cs.simple i) A = 0 := by
        by_contra hn
        exact hi (M'.support_simple hb thin i i A hn).2
      rw [hz,add_zero] at ha
      rw [mul_one]
      exact ha.symm.trans htot
  rw [b.coefficient, mul_assoc, ← h]
  change x.val (copy χ A.val A.property.1 1) = _
  rw [read, ← mul_assoc,sgn_sq,one_mul]

end Marked
end Schedule
end B3Deletion.Parking.Sheet
end
end

section

noncomputable section
namespace B3Deletion
open F1
open scoped Classical
variable {V J I : Type} [LinearOrder V] [Fintype V] {X : Finset (Finset V)}
  {p : ℤ} [Fintype I] [Fintype J] {b : FacetBasis X p J} {f : I → faces X p} {o : I}

def IsRelation (f : I → faces X p) (c : I → ℤ) :=
  ∀ x : cycles X p, ∑ i, c i * x.val (f i).val = 0

structure Circuit (b : FacetBasis X p J) (f : I → faces X p) (o : I) where
  idx : {i // i ≠ o} ↪ J
  contains : ∀ i, b.face (idx i) = f i.val
  c : I → ℤ
  unit : ∀ i, c i * c i = 1
  relation : IsRelation f c

namespace Circuit
variable (C : Circuit b f o)

theorem test {a : I → ℤ} (ha : IsRelation f a) (k : {i // i ≠ o}) :
    a o * b.basis.equivFun (facetEval X p (f o)) (C.idx k) + a k.val = 0 := by
  let x := b.unitCycle (C.idx k)
  have eval (i : {i // i ≠ o}) : x.val (f i.val).val = if k = i then 1 else 0 := by
    rw [← C.contains i]
    simp [x,FacetBasis.unitCycle_apply]
  have h := ha x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o),
    Finset.sum_eq_single_of_mem k.val (Finset.mem_erase.mpr ⟨k.property,Finset.mem_univ _⟩)] at h
  · rw [eval k,ite_eq_left rfl,mul_one] at h
    rw [b.coefficient]
    exact h
  · intro i hi hne
    let j : {i // i ≠ o} := ⟨i,(Finset.mem_erase.mp hi).1⟩
    have he : x.val (f i).val = 0 := (eval j).trans (ite_eq_right
      (show k ≠ j from fun h ↦ hne (congrArg Subtype.val h.symm)))
    rw [he,mul_zero]

theorem unitCoord (i : {i // i ≠ o}) :
    |b.basis.equivFun (facetEval X p (f o)) (C.idx i)| = 1 := by
  have h := C.test C.relation i
  rcases mul_self_eq_one_iff.mp (C.unit o) with ho | ho <;>
    rcases mul_self_eq_one_iff.mp (C.unit i.val) with hi | hi <;>
      rw [ho,hi] at h <;> apply (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mpr <;> omega

theorem unique {a : I → ℤ} (ha : IsRelation f a) :
    ∃ n : ℤ, ∀ i, a i = n * C.c i := by
  let n := a o * C.c o
  have h : a o = n * C.c o := by unfold n; rw [mul_assoc,C.unit,mul_one]
  refine ⟨n,fun i ↦ ?_⟩
  by_cases hi : i = o
  · subst i; exact h
  let j : {i // i ≠ o} := ⟨i,hi⟩
  have he := C.test ha j
  rw [h,mul_assoc] at he
  have he' := C.test C.relation j
  change _ + C.c i = 0 at he'
  rw [eq_neg_of_add_eq_zero_left he', mul_neg] at he
  change _ + a i = 0 at he
  omega

include C in
theorem omitAny (k : I) :
    ∃ b' : FacetBasis X p J, ∀ i, i ≠ k → ∃ j, b'.face j = f i := by
  by_cases hk : k = o
  · subst k; exact ⟨b,fun i hi ↦ ⟨_, C.contains ⟨i,hi⟩⟩⟩
  let j : {i // i ≠ o} := ⟨k,hk⟩
  obtain ⟨b',he,hu⟩ := b.exchange (C.idx j) (f o) (C.unitCoord j)
  refine ⟨b',fun i hi ↦ ?_⟩
  by_cases h : i = o
  · subst i; exact ⟨_,he⟩
  let l : {i // i ≠ o} := ⟨i,h⟩
  exact ⟨C.idx l,(hu _ (C.idx.injective.ne (fun h ↦ hi (congrArg Subtype.val h)))).trans
    (C.contains l)⟩

end Circuit
end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion.Diagram
open Parabolic ParkingShelling
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
local notation "α" => F9.simpleRoot
local notation "gform" => F9.CoxeterMatrix.geometricForm
variable {B C W H : Type} [Group W] [Group H] {M : CoxeterMatrix B} {N : CoxeterMatrix C}
  {cs : CoxeterSystem M W} {ds : CoxeterSystem N H}

structure Match (cs : CoxeterSystem M W) (ds : CoxeterSystem N H) where
  e : B ≃ C
  entries : ∀ i j, N (e i) (e j) = M i j
  g : W ≃* H
  simple : ∀ i, g (cs.simple i) = ds.simple (e i)

theorem corresponding (cs : CoxeterSystem M W) (ds : CoxeterSystem N H) (e : B ≃ C)
    (he : ∀ i j, N (e i) (e j) = M i j) : ∃ g : W ≃* H, ∀ i, g (cs.simple i) = ds.simple (e i) := by
  have h : M = N.reindex e.symm := by
    ext i j
    exact (he i j).symm
  subst M
  let t := ds.reindex e.symm
  refine ⟨cs.mulEquiv.trans t.mulEquiv.symm,fun i ↦ ?_⟩
  exact congrArg t.mulEquiv.symm (cs.mulEquiv.apply_symm_apply ((N.reindex e.symm).simple i))

def identify (cs : CoxeterSystem M W) (ds : CoxeterSystem N H) (e : B ≃ C)
    (he : ∀ i j, N (e i) (e j) = M i j) : Match cs ds :=
  ⟨e,he,(corresponding cs ds e he).choose,(corresponding cs ds e he).choose_spec⟩

namespace Match
variable (A : Match cs ds)

def vec : (B →₀ ℝ) ≃ₗ[ℝ] (C →₀ ℝ) := Finsupp.domLCongr A.e

theorem at_e (v : B →₀ ℝ) (i : B) : A.vec v (A.e i) = v i := by
  change v (A.e.symm (A.e i)) = _
  rw [Equiv.symm_apply_apply]

theorem single (i : B) (a : ℝ) :
    A.vec (Finsupp.single i a) = Finsupp.single (A.e i) a :=
  Finsupp.domLCongr_single _ _ _

theorem root (i : B) : A.vec (α i) = α (A.e i) := A.single i 1

theorem form (x y : B →₀ ℝ) : gform N (A.vec x) (A.vec y) = gform M x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add A.vec, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_left,hx,hy]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add A.vec, LinearMap.BilinForm.add_right,LinearMap.BilinForm.add_right,hx,hy]
    | single j b =>
      rw [A.single,A.single,F9.Glue.geometricForm_single_single,
        F9.Glue.geometricForm_single_single,A.entries]

theorem action (w : W) :
    ∀ v : B →₀ ℝ, ρ ds (A.g w) (A.vec v) = A.vec (ρ cs w v) := by
  refine cs.simple_induction (p := fun w ↦ ∀ v : B →₀ ℝ,
    ρ ds (A.g w) (A.vec v) = A.vec (ρ cs w v)) w ?_ ?_ ?_
  · intro i v
    rw [A.simple,F9.Glue.geometricRepresentation_simple_apply,
      F9.Glue.geometricRepresentation_simple_apply,map_sub,map_smul,← A.root,A.form]
  · intro v
    rw [map_one,F9.Glue.geometricRepresentation_one_apply,
      F9.Glue.geometricRepresentation_one_apply]
  · intro x y hx hy v
    rw [map_mul,F9.Glue.geometricRepresentation_mul_apply,
      F9.Glue.geometricRepresentation_mul_apply,hy,hx]

theorem positive (v : B →₀ ℝ) : A.vec v ∈ F9.positiveRoots ds ↔ v ∈ F9.positiveRoots cs := by
  constructor
  · rintro ⟨⟨w,j,he⟩,hp⟩
    obtain ⟨u,rfl⟩ := A.g.surjective w
    obtain ⟨i,rfl⟩ := A.e.surjective j
    rw [← A.root,A.action] at he
    exact ⟨⟨u,i,A.vec.injective he⟩,fun k ↦ by rw [← A.at_e v k]; exact hp _⟩
  · rintro ⟨⟨w,i,rfl⟩,hp⟩
    refine ⟨⟨A.g w,A.e i,by rw [← A.root,A.action]⟩,?_⟩
    intro j
    obtain ⟨k,rfl⟩ := A.e.surjective j
    rw [A.at_e]
    exact hp _

theorem determined [Finite H] (ds : CoxeterSystem N H) (x y : C →₀ ℝ)
    (h : ∀ j, gform N (α j) x = gform N (α j) y) : x = y := by
  have hz (v : C →₀ ℝ) : gform N v (x-y) = 0 := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [LinearMap.BilinForm.add_left,hu,hv,zero_add]
    | single j a =>
      have hj : Finsupp.single j a = a • α j := by simp [F9.simpleRoot]
      rw [hj,LinearMap.BilinForm.smul_left,map_sub,h j,sub_self,mul_zero]
  by_contra e
  exact (F9.Glue.geometricForm_pos ds (x-y) (sub_ne_zero.mpr e)).ne' (hz _)

variable [Fintype B] [Fintype C] [Finite W] [Finite H]
  {χ : F9.Bicolouring cs} {ψ : F9.Bicolouring ds}
  (colours : ∀ i, ψ.colour (A.e i) = χ.colour i)

include colours in
theorem weights (v : B →₀ ℝ) : lambdaRoot ψ (A.vec v) = A.vec (lambdaRoot χ v) := by
  apply determined ds
  intro j
  obtain ⟨i,rfl⟩ := A.e.surjective j
  rw [pair_lambda,A.at_e,← A.root,A.form,pair_lambda]
  simp only [colourSign,colours]

include colours in
theorem shifts (v : B →₀ ℝ) : shift ψ (A.vec v) = A.vec (shift χ v) := by
  ext j
  obtain ⟨i,rfl⟩ := A.e.surjective j
  rw [shift_at,A.at_e,A.at_e,shift_at]
  simp only [colourSign,colours]

include colours in
theorem preserves_E (x y : B →₀ ℝ) : E ψ (A.vec x) (A.vec y) = E χ x y := by
  rw [E_formula,E_formula,A.weights colours,A.shifts colours,A.form,A.form]

end Match
end B3Deletion.Diagram
end
end

section

noncomputable section
namespace B3Deletion.Diagram.Match
open Parabolic Parking ParkingShelling
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
variable {B C W H : Type} [Group W] [Group H] {M : CoxeterMatrix B} {N : CoxeterMatrix C}
  {cs : CoxeterSystem M W} {ds : CoxeterSystem N H} (A : Match cs ds)

def labels : Label B 0 ≃ Label C 0 :=
  Equiv.sumCongr A.e (Equiv.prodCongr A.vec.toEquiv (Equiv.refl _))

theorem roots (a : Label B 0) :
    ParkingShelling.root (A.labels a) = A.vec (ParkingShelling.root a) := by
  rcases a with i | ⟨x,k⟩
  · change -F9.simpleRoot (A.e i) = A.vec (-F9.simpleRoot i)
    rw [map_neg,A.root]
  · rfl

theorem valid (a : Label B 0) : IsLabel ds (A.labels a) ↔ IsLabel cs a := by
  rcases a with i | ⟨x,k⟩
  · rfl
  · exact A.positive x

variable [Fintype B] [Fintype C] [Finite W] [Finite H]
  {χ : F9.Bicolouring cs} {ψ : F9.Bicolouring ds}
  (colours : ∀ i, ψ.colour (A.e i) = χ.colour i)

include colours in
theorem compatible (a b : Label B 0) :
    Compatible ψ (A.labels a) (A.labels b) ↔ Compatible χ a b := by
  rcases a with i|⟨u,k⟩ <;> rcases b with j|⟨v,l⟩
  · exact not_congr A.e.injective.eq_iff
  · exact (congrArg (· = 0) (A.at_e v i)).to_iff
  · exact (congrArg (· = 0) (A.at_e u j)).to_iff
  · change Compatible ψ (.inr (A.vec u,k)) (.inr (A.vec v,l)) ↔ _
    simp only [Compatible,A.preserves_E colours]

include colours in
theorem label_face (f : Finset (Label B 0)) :
    LabelFace ψ (f.map A.labels.toEmbedding) ↔ LabelFace χ f := by
  constructor
  · rintro ⟨hv,hp⟩
    exact ⟨fun a ha ↦ (A.valid a).mp (hv _ (Finset.mem_map_of_mem _ ha)),
      fun a ha b hb h ↦ (A.compatible colours a b).mp
        (hp _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb)
          (fun he ↦ h (A.labels.injective he)))⟩
  · rintro ⟨hv,hp⟩
    constructor
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact (A.valid a).mpr (hv a ha)
    · intro x hx y hy h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact (A.compatible colours a b).mpr (hp a ha b hb (fun he ↦ h (congrArg _ he)))

def points : Point B 0 ↪ Point C 0 :=
  A.labels.toEmbedding.prodMap A.vec.toEquiv.toEmbedding

include colours in
theorem across (f : Finset (Label B 0)) (w : W) :
    (pointFace χ f w).map A.points =
      pointFace ψ (f.map A.labels.toEmbedding) (A.g w) := by
  rw [← sheet_map,← sheet_map, Finset.map_map,Finset.map_map]
  congr 1
  ext a : 1
  refine Prod.ext rfl ?_
  change A.vec (ρ cs w (lambdaRoot χ (ParkingShelling.root a))) =
    ρ ds (A.g w) (lambdaRoot ψ (ParkingShelling.root (A.labels a)))
  rw [A.roots,A.weights colours,A.action]

include colours in
theorem image_raw (T : Finset (Point C 0)) :
    T ∈ parking ψ false 0 ↔ ∃ Q ∈ parking χ false 0, Q.map A.points = T := by
  constructor
  · rintro ⟨f,w,hf,_,rfl⟩
    obtain ⟨g,rfl⟩ := map_exists A.labels.toEmbedding f (fun x _ ↦ A.labels.surjective x)
    obtain ⟨z,rfl⟩ := A.g.surjective w
    exact ⟨_,⟨g,z,(A.label_face colours _).mp hf,by simp,rfl⟩,A.across colours g z⟩
  · rintro ⟨_,⟨g,z,hg,_,rfl⟩,rfl⟩
    exact ⟨_,_,(A.label_face colours g).mpr hg,by simp,A.across colours g z⟩

def onVertex (h : ∀ i, ψ.colour (A.e i) = χ.colour i) : Vertex χ ↪ Vertex ψ where
  toFun p := ⟨A.points p.point, by
    obtain ⟨Q,hQ,hp⟩ := p.valid
    exact ⟨_,(A.image_raw h _).mpr ⟨_,hQ,rfl⟩,Finset.mem_map_of_mem _ hp⟩⟩
  inj' := fun _ _ h ↦ (embed _).injective (A.points.injective (congrArg Vertex.point h))

theorem onVertex_map (s : Finset (Vertex χ)) :
    (s.map (A.onVertex colours)).map (embed ψ) = (s.map (embed χ)).map A.points := by
  rw [Finset.map_map,Finset.map_map]
  rfl

theorem image :
    complex ψ = (complex χ).image (Finset.map (A.onVertex colours)) := by
  ext t
  rw [complex,finiteModel_mem,A.image_raw colours,Finset.mem_image]
  constructor
  · rintro ⟨Q,hQ,he⟩
    obtain ⟨s,rfl⟩ := represent _ _ hQ
    exact ⟨s,(finiteModel_mem _ _ _).mpr hQ,Finset.map_injective (embed ψ)
      ((A.onVertex_map colours s).trans he)⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨_,(finiteModel_mem _ _ _).mp hs,(A.onVertex_map colours s).symm⟩

include colours in
theorem iso : F11.SimpIso (complex χ) (complex ψ) := by
  rw [A.image colours]
  exact F11.Iso.simpIso_image _ _ (isComplex _)

end B3Deletion.Diagram.Match
end
end

section

namespace B3Address
open Finset

variable {W B : Type} [Group W] {s : ℕ → W} {n i j : ℕ}

structure PathRelations (s : ℕ → W) (n : ℕ) : Prop where
  invol : ∀ i, i < n → s i * s i = 1
  far : ∀ {i j : ℕ}, i + 1 < j → j < n → Commute (s i) (s j)
  braid : ∀ {i : ℕ}, i + 1 < n → s (i+1) * s i * s (i+1) = s i * s (i+1) * s i

def suffix (s : ℕ → W) (n i : ℕ) : W :=
  if i < n then suffix s n (i+1) * s i else 1
termination_by n - i

theorem suffix_step (hi : i < n) : suffix s n i = suffix s n (i+1) * s i := by
  rw [suffix, ite_eq_left hi]

theorem suffix_last (s : ℕ → W) (n : ℕ) : suffix s n n = 1 := by
  rw [suffix, ite_eq_right (by omega)]

theorem passBelow (h : PathRelations s n) {i : ℕ} (hji : j+1 < i) :
    suffix s n i * s j = s j * suffix s n i := by
  by_cases hi : i < n
  · rw [suffix_step hi, mul_assoc, (h.far hji hi).eq.symm, ← mul_assoc,
      passBelow h (show j+1 < i+1 by omega), mul_assoc]
  · rw [suffix, ite_eq_right hi, one_mul, mul_one]
termination_by n - i

theorem passAbove (h : PathRelations s n) {i : ℕ} (hj : j + 1 < n) (hij : i ≤ j) :
    suffix s n i * s (j+1) = s j * suffix s n i := by
  have hi : i < n := by omega
  by_cases hs : i = j
  · subst j
    rw [suffix_step hi, suffix_step hj]
    calc
      _ = suffix s n (i+1+1) * (s (i+1) * s i * s (i+1)) := by simp only [mul_assoc]
      _ = suffix s n (i+1+1) * (s i * s (i+1) * s i) := by rw [h.braid hj]
      _ = (suffix s n (i+1+1) * s i) * s (i+1) * s i := by simp only [mul_assoc]
      _ = _ := by
        rw [passBelow h (show i+1 < i+1+1 by omega)]
        simp only [mul_assoc]
  · rw [suffix_step hi, mul_assoc, (h.far (show i+1 < j+1 by omega) hj).eq, ← mul_assoc,
      passAbove h hj (show i+1 ≤ j by omega), mul_assoc]
termination_by n - i

theorem pathCover (h : PathRelations s n) :
    ∃ S : Finset W, 1 ∈ S ∧ (∀ w ∈ S, ∀ j < n, w * s j ∈ S) ∧
      S.card ≤ (n+1).factorial := by
  classical
  induction n with
  | zero => exact ⟨{1}, by simp, by simp, by simp⟩
  | succ n ih =>
    have prior : PathRelations s n :=
      ⟨fun i hi ↦ h.invol i (by omega), fun h₁ h₂ ↦ h.far h₁ (by omega),
        fun hi ↦ h.braid (by omega)⟩
    obtain ⟨S, h1, hs, hsize⟩ := ih prior
    let f (p : W × ℕ) := p.1 * suffix s (n+1) p.2
    let T := (S ×ˢ range (n+2)).image f
    have mem (w : W) (hw : w ∈ S) (i : ℕ) (hi : i < n+2) :
        w * suffix s (n+1) i ∈ T :=
      mem_image.mpr ⟨(w,i), mem_product.mpr ⟨hw, mem_range.mpr hi⟩, rfl⟩
    refine ⟨T, ?_, ?_, ?_⟩
    · simpa only [suffix_last, mul_one] using mem 1 h1 (n+1) (by omega)
    · intro z hz j hj
      obtain ⟨⟨w,i⟩, hprod, rfl⟩ := mem_image.mp hz
      obtain ⟨hw, hi⟩ := mem_product.mp hprod
      change w ∈ S at hw
      have hi : i < n+2 := mem_range.mp hi
      change w * suffix s (n+1) i * s j ∈ T
      rw [mul_assoc]
      rcases lt_trichotomy j i with hj' | rfl | hj'
      · by_cases hji : j+1 = i
        · rw [← hji, ← suffix_step hj]
          exact mem w hw j (by omega)
        · rw [passBelow h (show j+1 < i by omega), ← mul_assoc]
          exact mem _ (hs w hw j (by omega)) _ hi
      · rw [suffix_step hj, mul_assoc, h.invol _ hj, mul_one]
        exact mem w hw _ (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
        rw [passAbove h hj (show i ≤ k by omega), ← mul_assoc]
        exact mem _ (hs w hw k (by omega)) _ hi
    · apply card_image_le.trans
      rw [card_product, card_range, Nat.factorial_succ, mul_comm (n+1+1)]
      exact Nat.mul_le_mul_right _ hsize

variable {A : CoxeterMatrix B} (cs : CoxeterSystem A W) (e : Fin n ≃ B)

def generator (i : ℕ) : W := if hi : i < n then cs.simple (e ⟨i,hi⟩) else 1

theorem generator_eq (hi : i < n) : generator cs e i = cs.simple (e ⟨i,hi⟩) := by
  rw [generator, dite_eq_left hi]

theorem numberedRelations (he : ∀ i j, A (e i) (e j) = CoxeterMatrix.A n i j) :
    PathRelations (generator cs e) n := by
  constructor
  · intro i hi
    rw [generator_eq cs e hi, cs.simple_mul_simple_self]
  · intro i j hij hj
    have hi : i < n := by omega
    rw [generator_eq cs e hi, generator_eq cs e hj]
    have eq : CoxeterMatrix.A n ⟨i,hi⟩ ⟨j,hj⟩ = 2 := by
      simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    have h := cs.wordProd_braidWord_eq (e ⟨i,hi⟩) (e ⟨j,hj⟩)
    unfold CoxeterSystem.braidWord at h
    rw [← A.symmetric (e ⟨i,hi⟩) (e ⟨j,hj⟩), he, eq] at h
    change cs.simple (e ⟨i,hi⟩) * cs.simple (e ⟨j,hj⟩) = cs.simple (e ⟨j,hj⟩) * cs.simple (e ⟨i,hi⟩)
    simpa [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd] using h
  · intro i hj
    have hi : i < n := by omega
    rw [generator_eq cs e hi, generator_eq cs e hj]
    have eq : CoxeterMatrix.A n ⟨i,hi⟩ ⟨i+1,hj⟩ = 3 := by
      simp [CoxeterMatrix.A, Fin.ext_iff]
    have h := cs.wordProd_braidWord_eq (e ⟨i,hi⟩) (e ⟨i+1,hj⟩)
    unfold CoxeterSystem.braidWord at h
    rw [← A.symmetric (e ⟨i,hi⟩) (e ⟨i+1,hj⟩), he, eq] at h
    simpa [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd, mul_assoc] using h

include cs in
theorem numberedBound (he : ∀ i j, A (e i) (e j) = CoxeterMatrix.A n i j) :
    ∃ F : Fintype W, @Fintype.card W F ≤ (n+1).factorial := by
  obtain ⟨S, h1, hs, hc⟩ := pathCover (numberedRelations cs e he)
  have hall (w : W) : w ∈ S := by
    refine cs.simple_induction_right w h1 ?_
    intro z b hz
    obtain ⟨i, rfl⟩ := e.surjective b
    have h := hs z hz i.val i.isLt
    rwa [generator_eq cs e i.isLt] at h
  exact ⟨⟨S, hall⟩, hc⟩

end B3Address
end

section

noncomputable section
namespace B3Address
open Equiv Equiv.Perm

variable {n k : ℕ}

def LeftStep (σ τ : Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, i.val + 1 = j.val ∧ τ = swap i j * σ

def Adjacent (σ τ : Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, i.val + 1 = j.val ∧ τ = σ * swap i j

theorem LeftStep.symm {σ τ : Perm (Fin n)} (h : LeftStep σ τ) : LeftStep τ σ := by
  obtain ⟨i, j, hij, rfl⟩ := h
  exact ⟨i, j, hij, (swap_mul_self_mul _ _ _).symm⟩

theorem slide {p q : Fin (n + 2)} (hpq : p.val + 1 = q.val)
    (σ : Perm (Fin (n + 1))) : LeftStep (decomposeFin'Symm p σ) (decomposeFin'Symm q σ) := by
  refine ⟨p, q, hpq, ?_⟩
  ext x : 1
  induction x using Fin.cases with
  | zero => simp [Perm.mul_apply]
  | succ x =>
    simp only [Perm.mul_apply, decomposeFin'Symm_succ]
    have hc : (σ x).castSucc.val = (σ x).val := rfl
    have hs : (σ x).succ.val = (σ x).val + 1 := rfl
    rcases lt_trichotomy (σ x).val p.val with h | h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by omega),
        Fin.succAbove_of_castSucc_lt _ _ (by omega), swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by omega),
        Fin.succAbove_of_le_castSucc _ _ (by omega)]
      have he : (σ x).succ = q := by omega
      rw [he, swap_apply_right]
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (by omega),
        Fin.succAbove_of_le_castSucc _ _ (by omega), swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem atEnd {p : Fin (n + 2)} (hp : p = 0 ∨ p = Fin.last (n + 1))
    {σ τ : Perm (Fin (n + 1))} (h : LeftStep σ τ) :
    LeftStep (decomposeFin'Symm p σ) (decomposeFin'Symm p τ) := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine ⟨p.succAbove i, p.succAbove j, ?_, ?_⟩
  · rcases hp with rfl | rfl <;> simp only [Fin.succAbove_zero, Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc] <;> omega
  ext x : 1
  induction x using Fin.cases with
  | zero =>
    rw [Perm.mul_apply, decomposeFin'Symm_zero, decomposeFin'Symm_zero,
      swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _).symm (Fin.succAbove_ne _ _).symm]
  | succ x =>
    simp only [Perm.mul_apply, decomposeFin'Symm_succ, swap_apply_def, Fin.succAbove_right_inj]
    split_ifs <;> rfl

def sweep (u : ℕ) (x : Fin n) := if u % 2 = 0 then x.rev else x

theorem sweep_twice (u : ℕ) (x : Fin n) : sweep u (sweep u x) = x := by
  by_cases hu : u % 2 = 0 <;> simp [sweep, hu]

def zigzag (k n : ℕ) : Fin k × Fin n ≃ Fin k × Fin n where
  toFun r := (r.1, sweep r.1.val r.2)
  invFun r := (r.1, sweep r.1.val r.2)
  left_inv _ := Prod.ext rfl (sweep_twice _ _)
  right_inv _ := Prod.ext rfl (sweep_twice _ _)

theorem rowCases {u v : Fin k} {x y : Fin n}
    (h : x.val + n * u.val + 1 = y.val + n * v.val) :
    (u = v ∧ x.val + 1 = y.val) ∨
      (u.val + 1 = v.val ∧ x.val + 1 = n ∧ y.val = 0) := by
  rcases lt_trichotomy u.val v.val with he | he | he
  · have hb := Nat.mul_le_mul_left n (show u.val + 1 ≤ v.val by omega)
    rw [Nat.mul_succ] at hb
    have hn : u.val + 1 = v.val := by
      by_contra hne
      have hh := Nat.mul_le_mul_left n (show u.val + 1 + 1 ≤ v.val by omega)
      rw [Nat.mul_succ, Nat.mul_succ] at hh
      omega
    exact Or.inr ⟨hn, by omega, by omega⟩
  · rw [he] at h
    exact Or.inl ⟨Fin.ext he, by omega⟩
  · have hb := Nat.mul_le_mul_left n (show v.val + 1 ≤ u.val by omega)
    rw [Nat.mul_succ] at hb
    omega

theorem sweepStep (e : Fin k ≃ Perm (Fin (n + 1)))
    (he : ∀ i j : Fin k, i.val + 1 = j.val → LeftStep (e i) (e j))
    {u v : Fin k} {x y : Fin (n + 2)}
    (h : x.val + (n + 2) * u.val + 1 = y.val + (n + 2) * v.val) :
    LeftStep (decomposeFin'Symm (sweep u.val x) (e u))
      (decomposeFin'Symm (sweep v.val y) (e v)) := by
  rcases rowCases h with ⟨rfl, hxy⟩ | ⟨huv, hx, hy⟩
  · by_cases hu : u.val % 2 = 0
    · simp only [sweep, ite_eq_left hu]
      exact (slide (p := y.rev) (q := x.rev) (by simp only [Fin.val_rev]; omega) _).symm
    · simp only [sweep, ite_eq_right hu]
      exact slide hxy _
  · have eq : sweep u.val x = sweep v.val y := by
      apply Fin.ext
      unfold sweep
      split_ifs <;> (try simp only [Fin.val_rev]) <;> omega
    have last : sweep v.val y = 0 ∨ sweep v.val y = Fin.last (n + 1) := by
      unfold sweep
      split <;> simp only [Fin.ext_iff, Fin.val_rev, Fin.val_zero, Fin.val_last] <;> omega
    rw [eq]
    exact atEnd last (he u v huv)

theorem leftListing (n : ℕ) :
    ∃ e : Fin (n + 1).factorial ≃ Perm (Fin (n + 1)),
      ∀ i j, i.val + 1 = j.val → LeftStep (e i) (e j) := by
  induction n with
  | zero =>
    refine ⟨Fintype.equivOfCardEq (by simp), ?_⟩
    intro i j hij
    have hj : j.val < 1 := by simpa using j.isLt
    omega
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    let k := (n + 1).factorial
    let g : Fin (k * (n + 2)) ≃ Perm (Fin (n + 2)) :=
      finProdFinEquiv.symm.trans <| (zigzag k (n + 2)).trans <|
        (Equiv.prodComm _ _).trans <|
          (Equiv.prodCongr (Equiv.refl _) e).trans decomposeFin'.symm
    rw [Nat.factorial_succ (n + 1), Nat.mul_comm (n + 2)]
    refine ⟨g, ?_⟩
    intro i j
    obtain ⟨⟨u, x⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨v, y⟩, rfl⟩ := finProdFinEquiv.surjective j
    intro h
    simp only [g, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact sweepStep e he (u := u) (v := v) (x := x) (y := y) h

theorem listing (n : ℕ) :
    ∃ e : Fin (n + 1).factorial ≃ Perm (Fin (n + 1)),
      ∀ i j, i.val + 1 = j.val → Adjacent (e i) (e j) := by
  obtain ⟨e, he⟩ := leftListing n
  let f : Perm (Fin (n + 1)) ≃ Perm (Fin (n + 1)) :=
    ⟨fun w ↦ w⁻¹, fun w ↦ w⁻¹, inv_inv, inv_inv⟩
  refine ⟨e.trans f, ?_⟩
  intro i j h
  obtain ⟨a, b, hab, eq⟩ := he i j h
  refine ⟨a, b, hab, ?_⟩
  change (e j)⁻¹ = (e i)⁻¹ * swap a b
  rw [eq, mul_inv_rev, swap_inv]

end B3Address
end
end

section

namespace B3Address
open Equiv

variable {t : ℕ} {B W : Type} [Group W] {A : CoxeterMatrix B}

theorem cube (a b c : Fin (t + 1)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (swap a b * swap b c)^3 = 1 := by
  have h := swap_mul_swap_mul_swap hbc.symm hac.symm
  rw [swap_comm b a, swap_comm c b, swap_comm a c] at h
  calc
    _ = (swap a b * swap b c * swap a b) * (swap b c * swap a b * swap b c) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = 1 := by rw [h, swap_mul_swap_mul_swap hab hac, swap_mul_self]

theorem simpleRelations (i j : Fin t) :
    (swap i.castSucc i.succ * swap j.castSucc j.succ) ^ (CoxeterMatrix.A t i j) = 1 := by
  simp only [CoxeterMatrix.A, Matrix.of_apply]
  split
  · subst j
    rw [pow_one, swap_mul_self]
  split
  · rename_i h
    rcases h with h | h
    · rw [swap_comm i.castSucc i.succ, swap_comm j.castSucc j.succ,
        show j.succ = i.castSucc from Fin.ext h]
      apply cube <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
    · rw [show i.succ = j.castSucc from Fin.ext h]
      apply cube <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  · have distinct : [i.castSucc, i.succ, j.castSucc, j.succ].Nodup := by
      simp [Fin.ext_iff]
      repeat' first | constructor | omega
    rw [(Perm.disjoint_swap_swap distinct).commute.mul_pow, pow_two, pow_two,
      swap_mul_self, swap_mul_self, one_mul]

theorem simpleMap (cs : CoxeterSystem A W) (e : Fin t ≃ B)
    (he : ∀ i j, A (e i) (e j) = CoxeterMatrix.A t i j) :
    ∃ φ : W →* Perm (Fin (t + 1)), ∀ i : Fin t,
      φ (cs.simple (e i)) = swap i.castSucc i.succ := by
  let f : B → Perm (Fin (t + 1)) := fun b ↦ swap (e.symm b).castSucc (e.symm b).succ
  have hf : A.IsLiftable f := by
    intro a b
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    simp only [f, e.symm_apply_apply, he]
    exact simpleRelations i j
  refine ⟨cs.lift ⟨f, hf⟩, fun i ↦ ?_⟩
  rw [cs.lift_apply_simple hf]
  simp only [f, e.symm_apply_apply]

theorem addressWalk (cs : CoxeterSystem A W) (e : Fin t ≃ B)
    (he : ∀ i j, A (e i) (e j) = CoxeterMatrix.A t i j) :
    ∃ k : Fin (t + 1).factorial ↪ W,
      ∀ i j, i.val + 1 = j.val → ∃ b, k i * cs.simple b = k j := by
  classical
  obtain ⟨φ, hφ⟩ := simpleMap cs e he
  obtain ⟨π, hπ⟩ := listing t
  have step : ∀ a : ℕ, ∀ ha : a + 1 < (t + 1).factorial, ∃ b,
      π ⟨a + 1, ha⟩ = π ⟨a, by omega⟩ * φ (cs.simple b) := by
    intro a ha
    obtain ⟨i, j, hij, h⟩ := hπ ⟨a, by omega⟩ ⟨a+1, ha⟩ rfl
    let x : Fin t := ⟨i.val, by omega⟩
    refine ⟨e x, ?_⟩
    rw [hφ, show x.castSucc = i from Fin.ext rfl, show x.succ = j from Fin.ext hij, h]
  choose b hb using step
  let g : ℕ → W := fun a ↦ if ha : a + 1 < (t + 1).factorial then cs.simple (b a ha) else 1
  let f : ℕ → W := Nat.rec 1 fun a w ↦ w * g a
  let o : Fin (t+1).factorial := ⟨0, Nat.factorial_pos _⟩
  have img (a : ℕ) (ha : a < (t + 1).factorial) : π o * φ (f a) = π ⟨a, ha⟩ := by
    induction a with
    | zero =>
      change π o * φ 1 = π o
      rw [map_one, mul_one]
    | succ a ih =>
      change π o * φ (f a * g a) = _
      rw [map_mul, ← mul_assoc, ih (by omega), hb a ha]
      simp only [g, dite_eq_left ha]
  have inj : Function.Injective (fun i : Fin (t+1).factorial ↦ f i.val) := by
    intro i j h
    apply π.injective
    exact (img i.val i.isLt).symm.trans
      ((congrArg (fun w ↦ π o * φ w) h).trans (img j.val j.isLt))
  refine ⟨⟨_, inj⟩, ?_⟩
  intro i j hij
  have hi : i.val + 1 < (t + 1).factorial := by omega
  refine ⟨b i.val hi, ?_⟩
  change f i.val * _ = f j.val
  rw [← hij]
  change _ = f i.val * g i.val
  simp only [g, dite_eq_left hi]

end B3Address
end

section

noncomputable section
namespace B3Address
open Equiv

variable {B W : Type} [Group W] {A : CoxeterMatrix B} {n : ℕ}

theorem simpleOnto (cs : CoxeterSystem A W) (e : Fin n ≃ B)
    (φ : W →* Perm (Fin (n+1)))
    (he : ∀ i : Fin n, φ (cs.simple (e i)) = swap i.castSucc i.succ) :
    Function.Surjective φ := by
  obtain ⟨π, hπ⟩ := listing n
  let o : Fin (n+1).factorial := ⟨0, Nat.factorial_pos _⟩
  have reach (a : ℕ) (ha : a < (n+1).factorial) :
      ∃ w, π o * φ w = π ⟨a,ha⟩ := by
    induction a with
    | zero => exact ⟨1, by rw [map_one, mul_one]⟩
    | succ a ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      obtain ⟨i,j,hij,h⟩ := hπ ⟨a,by omega⟩ ⟨a+1,ha⟩ rfl
      let x : Fin n := ⟨i.val, by omega⟩
      refine ⟨w * cs.simple (e x), ?_⟩
      rw [map_mul, ← mul_assoc, hw, he, show x.castSucc = i from Fin.ext rfl,
        show x.succ = j from Fin.ext hij, h]
  intro σ
  obtain ⟨a,ha⟩ := π.surjective (π o * σ)
  obtain ⟨w,hw⟩ := reach a.val a.isLt
  exact ⟨w, mul_left_cancel (hw.trans ha)⟩

theorem simpleEquiv (cs : CoxeterSystem A W) (e : Fin n ≃ B)
    (he : ∀ i j, A (e i) (e j) = CoxeterMatrix.A n i j) :
    ∃ f : W ≃* Perm (Fin (n+1)), ∀ i : Fin n,
      f (cs.simple (e i)) = swap i.castSucc i.succ := by
  obtain ⟨F,hcard⟩ := numberedBound cs e he
  obtain ⟨φ,hφ⟩ := simpleMap cs e he
  have onto := simpleOnto cs e φ hφ
  have bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨onto, le_antisymm ?_ (Fintype.card_le_of_surjective φ onto)⟩
    rw [Fintype.card_perm, Fintype.card_fin]
    exact hcard
  exact ⟨MulEquiv.ofBijective φ bij,hφ⟩

def standardSystem (n : ℕ) : CoxeterSystem (CoxeterMatrix.A n) (Perm (Fin (n+1))) :=
  (CoxeterMatrix.A n).toCoxeterSystem.map (Classical.choose
    (simpleEquiv (CoxeterMatrix.A n).toCoxeterSystem (Equiv.refl _) (fun _ _ ↦ rfl)))

theorem standard_simple (n : ℕ) (i : Fin n) :
    (standardSystem n).simple i = swap i.castSucc i.succ :=
  Classical.choose_spec (simpleEquiv (CoxeterMatrix.A n).toCoxeterSystem
    (Equiv.refl _) (fun _ _ ↦ rfl)) i

end B3Address
end
end

section

noncomputable section
open Filter Real Asymptotics
open scoped Topology
namespace B3Rank

theorem strictMulLog : StrictMonoOn (fun u : ℝ => u * log u) (Set.Ici 1) :=
  Real.mul_log_strictMonoOn.mono (Set.Ici_subset_Ici.mpr (exp_le_one_iff.mpr (by norm_num)))

theorem exists_mulLog {y : ℝ} (hy : 0 < y) :
    ∃ x : ℝ, 1 < x ∧ x * log x = y := by
  have ht : Tendsto (fun u : ℝ => u * log u) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop
  obtain ⟨x, hx, he⟩ := intermediate_value_Ici (a := (1 : ℝ))
    continuous_mul_log.continuousOn ht (show 1 * log 1 ≤ y by simpa using hy.le)
  refine ⟨x, lt_of_le_of_ne hx ?_, he⟩
  intro h
  subst x
  simp at he
  exact hy.ne he

/-- The inverse on [1,∞), extended by one at negative arguments. -/
def invMulLog (y : ℝ) : ℝ :=
  if hy : 0 < y then (exists_mulLog hy).choose else 1

theorem invMulLog_spec {y : ℝ} (hy : 0 < y) :
    1 < invMulLog y ∧ invMulLog y * log (invMulLog y) = y := by
  rw [invMulLog, dite_eq_left hy]
  exact (exists_mulLog hy).choose_spec

theorem invMulLog_unique {y z : ℝ} (hy : 0 < y) (hz : 1 < z) (he : z * log z = y) :
    z = invMulLog y :=
  strictMulLog.injOn hz.le (invMulLog_spec hy).1.le (he.trans (invMulLog_spec hy).2.symm)

theorem tendsto_invMulLog : Tendsto invMulLog atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (b * log b)] with y hy hb
  obtain ⟨hx, he⟩ := invMulLog_spec hy
  by_contra! h
  have hle : invMulLog y * log (invMulLog y) ≤ b * log b :=
    strictMulLog.monotoneOn hx.le (hx.trans h).le h.le
  exact hb.not_ge (he ▸ hle)

def scale (h : ℕ) : ℝ := invMulLog (log (log h))

theorem doubleLog_pos {h : ℕ} (hh : 3 ≤ h) : 0 < log (log h) := by
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  exact log_pos ((lt_log_iff_exp_lt (by linarith : (0 : ℝ) < h)).mpr
    (exp_one_lt_three.trans_le hh'))

theorem scale_spec {h : ℕ} (hh : 3 ≤ h) :
    1 < scale h ∧ scale h * log (scale h) = log (log h) :=
  invMulLog_spec (doubleLog_pos hh)

theorem scale_unique {h : ℕ} (hh : 3 ≤ h) {z : ℝ} (hz : 1 < z)
    (he : z * log z = log (log h)) : z = scale h :=
  invMulLog_unique (doubleLog_pos hh) hz he

variable {ι : Type*} {l : Filter ι} {h : ι → ℕ}

theorem tendsto_scale (hh : Tendsto h l atTop) :
    Tendsto (fun i => scale (h i)) l atTop :=
  tendsto_invMulLog.comp (tendsto_log_atTop.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hh)))

theorem scale_equiv (hh : Tendsto h l atTop) :
    (fun i => scale (h i)) ~[l] (fun i => log (log (h i)) / log (log (log (h i)))) := by
  have hl : Tendsto (fun i => log (scale (h i))) l atTop :=
    tendsto_log_atTop.comp (tendsto_scale hh)
  have hsmall : Tendsto (fun i => log (log (scale (h i))) / log (scale (h i))) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have Htop : Tendsto (fun i => log (log (h i))) l atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hh))
  apply isEquivalent_of_tendsto_one
  have hsum := tendsto_const_nhds (x := (1 : ℝ)) (f := l) |>.add hsmall
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hh.eventually_ge_atTop 3, Htop.eventually_gt_atTop 1] with i hi hH
  obtain ⟨hx, he⟩ := scale_spec hi
  have hp := zero_lt_one.trans hx
  have hlog := log_pos hx
  have hlogH := log_pos hH
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div, ← he, log_mul hp.ne' hlog.ne']
  field_simp

theorem height_lower {h n : ℕ} (hh : 3 ≤ h)
    (height : h ≤ 3 ^ ((n + 1).choose 2 * (n + 2) ^ n)) : scale h - 2 < n := by
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hlog := log_pos (show (1 : ℝ) < h by linarith)
  have hcast : (h : ℝ) ≤ 3 ^ ((n + 1).choose 2 * (n + 2) ^ n) := by exact_mod_cast height
  have h1 := log_le_log (show 0 < (h : ℝ) by linarith) hcast
  rw [log_pow] at h1
  push_cast at h1
  have hc : ((n + 1).choose 2 : ℝ) * 2 ≤ (n + 1 : ℝ) * n := by
    exact_mod_cast (show (n + 1).choose 2 * 2 ≤ (n + 1) * n by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_le_self _ _)
  have he : ((n + 1).choose 2 : ℝ) * log 3 < (n + 2 : ℝ)^2 := by
    have hl : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [mul_le_mul_of_nonneg_left hl
      (Nat.cast_nonneg (α := ℝ) ((n + 1).choose 2))]
  have h2 : log h < (n + 2 : ℝ) ^ (n + 2) := by
    refine h1.trans_lt ?_
    rw [pow_add, mul_comm _ (log 3)]
    calc
      _ = (n + 2 : ℝ)^n * (((n + 1).choose 2 : ℝ) * log 3) := by ring
      _ < _ := mul_lt_mul_of_pos_left he (by positivity)
  have h3 := log_lt_log hlog h2
  rw [log_pow] at h3
  push_cast at h3
  obtain ⟨hx, hx'⟩ := scale_spec hh
  rw [← hx'] at h3
  rw [sub_lt_iff_lt_add]
  exact (strictMulLog.lt_iff_lt hx.le (show (1 : ℝ) ≤ n + 2 by linarith)).mp h3

theorem power_capacity {h s t : ℕ} (hh : 3 ≤ h)
    (hs : (s : ℝ) * log 2 ≤ log h) (ht : scale h + 1 ≤ t) :
    s ≤ (t + 2) ^ t := by
  obtain ⟨hx, hx'⟩ := scale_spec hh
  have hx0 := zero_lt_one.trans hx
  have ht2 : (2 : ℝ) ≤ t := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hlt := log_pos (show (1 : ℝ) < t by linarith)
  have hle : log 2 + log (log h) ≤ (t : ℝ) * log t := by
    rw [← hx']
    nlinarith [log_le_log (by norm_num : (0 : ℝ) < 2) ht2,
      mul_le_mul_of_nonneg_left (log_le_log hx0 (by linarith : scale h ≤ t)) hx0.le,
      mul_le_mul_of_nonneg_right ht hlt.le]
  have he := Real.exp_le_exp.mpr hle
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2),
      exp_log (log_pos (by linarith : (1 : ℝ) < h)), ← log_pow, exp_log (by positivity)] at he
  have hst : (s : ℝ) ≤ (t : ℝ) ^ t := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show (1 : ℝ) / 2 ≤ log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) s)]
  exact le_trans (by exact_mod_cast hst : s ≤ t ^ t) (Nat.pow_le_pow_left (by omega) _)

theorem ceil_capacity {h s : ℕ} (hh : 3 ≤ h) (hs : (s : ℝ) * log 2 ≤ log h) :
    ∃ t : ℕ, 1 ≤ t ∧ s ≤ (t + 2)^t ∧ (t : ℝ) < scale h + 2 := by
  refine ⟨⌈scale h⌉₊ + 1, Nat.le_add_left _ _, power_capacity hh hs ?_, ?_⟩
  · push_cast
    linarith [Nat.le_ceil (scale h)]
  · push_cast
    linarith [Nat.ceil_lt_add_one (zero_lt_one.trans (scale_spec hh).1).le]

end B3Rank
end
end

section

noncomputable section
open Real
namespace B3Rank

theorem polynomial_height_log {n h d : ℕ} (hn : 3 ≤ n) (hh : 2 ≤ h)
    (hbound : log h ≤ (n + 2 : ℝ) ^ n * (n : ℝ) ^ d) :
    log (log h) ≤ (n : ℝ) * log n + (d + 2 : ℝ) * log n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hl := log_le_log (log_pos (show (1 : ℝ) < h by linarith)) hbound
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hl
  have hw := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n + 2 : ℝ) / n)
  rw [log_div (by positivity) hn0.ne'] at hw
  have he := mul_le_mul_of_nonneg_right hw hn0.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn0.ne'] at he
  have hlog : 1 < log n := (lt_log_iff_exp_lt hn0).mpr (exp_one_lt_three.trans_le hn3)
  linarith

theorem column_log_bound {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * log (n + 2 : ℝ) / 2 +
      ((n + 1).choose 2 : ℝ) * (log 2 + (n + 1 : ℝ) * log 4) ≤ (n : ℝ)^5 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hbeta : (n : ℝ) * log (n + 2 : ℝ) / 2 ≤ (n : ℝ)^2 := by
    have hu := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 2)
    nlinarith [mul_le_mul_of_nonneg_left hu hn0]
  have hc : ((n + 1).choose 2 : ℝ) ≤ (n : ℝ)^2 := by
    have hj : ((n + 1).choose 2 : ℝ) * 2 ≤ (n + 1 : ℝ) * n := by
      exact_mod_cast (show (n + 1).choose 2 * 2 ≤ (n + 1) * n by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.div_mul_le_self _ _)
    nlinarith
  have hd : log 2 + (n + 1 : ℝ) * log 4 ≤ 3 * n + 4 := by
    have hf := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_le_mul_of_nonneg_left hf hn0]
  have he : (3 : ℝ) * n + 5 ≤ (n : ℝ)^3 := by
    have hs : (9 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs hn0]
  calc
    _ ≤ (n : ℝ)^2 + (n : ℝ)^2 * (3 * n + 4) :=
      add_le_add hbeta ((mul_le_mul_of_nonneg_left hd (by positivity)).trans
        (mul_le_mul_of_nonneg_right hc (by positivity)))
    _ = (n : ℝ)^2 * (3 * n + 5) := by ring
    _ ≤ (n : ℝ)^2 * (n : ℝ)^3 := by gcongr
    _ = _ := by ring

def generalHeight (h n : ℕ) : Prop :=
  (h : ℝ) ≤ (√((n + 2 : ℝ)^n) * ((2 * catalan (n + 1) - 1 : ℕ) : ℝ) ^
    ((n + 1).choose 2)) ^ ((n + 2)^n)

theorem general_height_log {n h : ℕ} (hn : 3 ≤ n) (hh : 2 ≤ h) (hb : generalHeight h n) :
    log (log h) ≤ (n : ℝ) * log n + 7 * log n := by
  have hd : ((2 * catalan (n + 1) - 1 : ℕ) : ℝ) ≤ 2 * (4 : ℝ)^(n + 1) := by
    have hc : catalan (n + 1) ≤ 4 ^ (n + 1) := by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _)
    exact_mod_cast (Nat.sub_le _ 1).trans (Nat.mul_le_mul_left 2 hc)
  have h2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have haux : (h : ℝ) ≤ (√((n + 2 : ℝ)^n) *
      (2 * (4 : ℝ)^(n + 1)) ^ ((n + 1).choose 2)) ^ ((n + 2)^n) := by
    refine le_trans hb ?_
    gcongr
  have hlog := log_le_log (by linarith : (0 : ℝ) < h) haux
  rw [log_pow, log_mul (by positivity) (by positivity), log_sqrt (by positivity), log_pow,
      log_pow, log_mul (by positivity) (by positivity), log_pow] at hlog
  push_cast at hlog
  have hcost : log h ≤ (n + 2 : ℝ)^n * (n : ℝ)^5 :=
    hlog.trans (mul_le_mul_of_nonneg_left (column_log_bound hn) (by positivity))
  simpa only [Nat.cast_ofNat, show (5 : ℝ) + 2 = 7 by norm_num] using
    polynomial_height_log hn hh hcost

theorem general_height_lower {n h : ℕ} (hn : 3 ≤ n) (hh : 3 ≤ h) (hb : generalHeight h n) :
    scale h ≤ (n : ℝ) + 7 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := general_height_log hn (by omega : 2 ≤ h) hb
  obtain ⟨hx, he⟩ := scale_spec hh
  apply (strictMulLog.le_iff_le hx.le (show (1 : ℝ) ≤ n + 7 by linarith)).mp
  change scale h * log (scale h) ≤ (n + 7 : ℝ) * log (n + 7 : ℝ)
  rw [he]
  refine hl.trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by linarith)) (by positivity)

end B3Rank
end
end

section

noncomputable section
namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling F13.Para
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F9.Bicolouring cs)

def PairFix (f : Labs B) := ∃ u : W, ∃ i : B, ∀ z : W,
  z ∈ stabilizer χ f ↔ z = 1 ∨ z = u * cs.simple i * u⁻¹

theorem pull_fix (f : Labs B) (hf : LabelFace χ f)
    (h : PairFix (exchange χ) (f.image (half χ))) : PairFix χ f := by
  obtain ⟨u,i,hu⟩ := h
  obtain ⟨hs,_,_,he,_⟩ := (remark25 (m := 0) χ).2.2.2.2.1 f hf
  let a := xi χ f
  have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_right hs
  refine ⟨a * u,i,fun z ↦ ?_⟩
  have hz := hu (a * z * a)
  rw [he] at hz
  have hinj : Function.Injective (fun g : W ↦ a * g * a) :=
    fun _ _ e ↦ mul_left_cancel (mul_right_cancel e)
  have h1 : (1:W) = a * 1 * a := by rw [mul_one]; exact hs.symm
  have h2 : u * cs.simple i * u⁻¹ = a * (a * u * cs.simple i * (a * u)⁻¹) * a := by
    have h0 : a*a = 1 := hs
    rw [mul_inv_rev,ha]
    simp only [← mul_assoc,h0,one_mul]
    rw [mul_assoc _ a a,h0,mul_one]
  have hmem : z ∈ stabilizer χ f ↔ a*z*a ∈ (fun g ↦ a*g*a) '' stabilizer χ f :=
    (hinj.mem_set_image).symm
  rw [hmem,hz]
  apply or_congr
  · exact ⟨fun h ↦ hinj (h.trans h1),fun h ↦ by rw [h]; exact h1.symm⟩
  · exact ⟨fun h ↦ hinj (h.trans h2),fun h ↦ by rw [h]; exact h2.symm⟩

theorem fixes_label (K : Set B) (w : F13.parabolic cs K) (a : Label K 0) :
    ρ cs w.val (lambda χ (lab K a)) = lambda χ (lab K a) ↔
    ρ (paraSystem cs K) w (lambda (col χ K) a) = lambda (col χ K) a := by
  let b := root a
  have h := lift_formula χ K 1 b
  rw [Subgroup.coe_one,F9.Glue.geometricRepresentation_one_apply,
    F9.Glue.geometricRepresentation_one_apply] at h
  rw [lambda,lab_root,lift_formula]
  change normal χ K b + F13.Para.embed K (ρ (paraSystem cs K) w (lambdaRoot (col χ K) b)) =
    lambdaRoot χ (F13.Para.embed K b) ↔ _
  rw [h,add_right_inj]
  exact (embed_injective K).eq_iff

theorem descend_fix (S : Finset B) (f : Labs B) (hs : negLabels S ⊆ f)
    (t : Labs (retained S)) (hm : t.map (lab (retained S)) = f \ negLabels S)
    (h : PairFix (col χ (retained S)) t) : PairFix χ f := by
  let K := retained S
  obtain ⟨u,i,hu⟩ := h
  have hmem (z : F13.parabolic cs K) : z.val ∈ stabilizer χ f ↔ z ∈ stabilizer (col χ K) t := by
    constructor
    · intro hz a ha
      exact (fixes_label χ K z a).mp (hz _ (Finset.sdiff_subset
        (show lab K a ∈ f \ negLabels S by rw [← hm]; exact Finset.mem_map_of_mem _ ha)))
    · intro hz a ha
      by_cases hn : a ∈ negLabels S
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
        exact (fixes_iff χ S _).mpr z.property j hj
      have : a ∈ t.map (lab K) := by
        rw [show t.map (lab K) = _ from hm]
        exact Finset.mem_sdiff.mpr ⟨ha,hn⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp this
      exact (fixes_label χ K z x).mpr (hz _ hx)
  have eq : (u * (paraSystem cs K).simple i * u⁻¹).val =
      u.val * cs.simple i.val * u.val⁻¹ := by
    rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,paraSystem_simple]
  refine ⟨u.val,i.val,fun z ↦ ?_⟩
  constructor
  · intro hz
    have h : z ∈ F13.parabolic cs K := (fixes_iff χ S z).mp fun j hj ↦
      hz _ (hs (Finset.mem_image_of_mem Sum.inl hj))
    rcases (hu ⟨z,h⟩).mp ((hmem ⟨z,h⟩).mp hz) with e|e
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr ((congrArg Subtype.val e).trans eq)
  · rintro (rfl|rfl)
    · exact (hmem 1).mpr ((hu 1).mpr (Or.inl rfl))
    · rw [← eq]
      exact (hmem _).mpr ((hu _).mpr (Or.inr rfl))

def OneGenerator : Prop :=
  ∀ {A U : Type} [Fintype A] [Group U] {N : CoxeterMatrix A} (sys : CoxeterSystem N U),
    Fintype.card A = 1 → ∀ i : A, ∀ w : U, w = 1 ∨ w = sys.simple i

theorem pair_fix (base : OneGenerator) (f : Labs B) (hf : LabelFace χ f)
    (hc : f.card + 1 = Fintype.card B) : PairFix χ f := by
  suffices all : ∀ (n : ℕ) {A U : Type} [Fintype A] [Group U] {N : CoxeterMatrix A}
      {sys : CoxeterSystem N U} [Finite U] (ψ : F9.Bicolouring sys)
      (f : Labs A), LabelFace ψ f → f.card = n → f.card + 1 = Fintype.card A →
      PairFix ψ f from all f.card χ f hf rfl hc
  intro n
  induction n with
  | zero =>
    intro A U iA iU N sys iF ψ g _ hn hd
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
    rw [Finset.card_eq_zero.mp hn]
    refine ⟨1,i,fun z ↦ ?_⟩
    simp only [one_mul,inv_one,mul_one]
    exact ⟨fun _ ↦ base sys (by omega) i z,fun _ a ha ↦ (Finset.notMem_empty a ha).elim⟩
  | succ n ih =>
    intro A U iA iU N sys iF ψ g hg hn hd
    let P (τ : F9.Bicolouring sys) (t : Labs A) :=
      t.card = n+1 → t.card + 1 = Fintype.card A → PairFix τ t
    refine through_simple ψ P ?_ ?_ g hg (Finset.card_pos.mp (by omega)) hn hd
    · intro τ f hv i hi hk he
      have h : negLabels {i} ⊆ f := by simpa [negLabels] using hi
      obtain ⟨t,ht,hm⟩ := cut_labels τ {i} hv h
      have hj := Finset.card_sdiff_add_card_eq_card h
      rw [← hm,Finset.card_map,count_neg,Finset.card_singleton] at hj
      exact descend_fix τ {i} f h t hm
        (ih _ _ ht (by omega) (by rw [count_complement,Finset.card_singleton]; omega))
    · intro τ f hv h hk he
      exact pull_fix τ f hv (h ((half_size τ hv).trans hk) (by rw [half_size τ hv]; exact he))

omit [Fintype B] [Finite W] in
theorem opposite (cs : CoxeterSystem M W) (u w : W) (i : B) :
    cs.length (w * (u * cs.simple i * u⁻¹)) ≠ cs.length w := by
  have h := cs.length_mul_mod_two w (u * cs.simple i * u⁻¹)
  have k := cs.length_mul_mod_two (u * cs.simple i) u⁻¹
  have l := cs.length_mul_mod_two u (cs.simple i)
  rw [cs.length_inv] at k
  rw [cs.length_simple] at l
  omega

end B3Deletion.Parking.Sheet

namespace B3Deletion.Parking.Sheet
open Parabolic F1 ParkingShelling
open scoped Classical
local notation "ρ" => F9.CoxeterSystem.geometricRepresentation
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [LinearOrder W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F9.Bicolouring cs}
  {d m : ℕ} {f : Labs B}

theorem walls (S : Schedule χ d m) (hf : LabelFace χ f) (h : PairFix χ f) :
    ∃ u : W, ∃ i : B, ∀ w,
      fibre hf w = {w,w * (u * cs.simple i * u⁻¹)} ∧
      (Fresh hf w ↔ cs.length w < cs.length (w * (u * cs.simple i * u⁻¹))) := by
  obtain ⟨u,i,he⟩ := h
  refine ⟨u,i,fun w ↦ ?_⟩
  let r := u * cs.simple i * u⁻¹
  have hp : fibre hf w = {w,w*r} := by
    ext z
    rw [Finset.mem_insert,Finset.mem_singleton,fibre_mem,copy_eq]
    have hh : (∀ a ∈ f, sheet χ z a = sheet χ w a) ↔ w⁻¹*z ∈ stabilizer χ f := by
      constructor
      · intro hy a ha
        have e : ρ cs z (lambda χ a) = ρ cs w (lambda χ a) := congrArg Prod.snd (hy a ha)
        change ρ cs (w⁻¹*z) (lambda χ a) = _
        rw [F9.Glue.geometricRepresentation_mul_apply,e,
          ← F9.Glue.geometricRepresentation_mul_apply,inv_mul_cancel,
          F9.Glue.geometricRepresentation_one_apply]
      · intro hz a ha
        refine Prod.ext rfl ?_
        have e : ρ cs (w⁻¹*z) (lambda χ a) = lambda χ a := hz a ha
        have eq := congrArg (ρ cs w) e
        rwa [← F9.Glue.geometricRepresentation_mul_apply,mul_inv_cancel_left] at eq
    rw [hh,he,inv_mul_eq_one,eq_comm (a := w) (b := z),inv_mul_eq_iff_eq_mul]
  refine ⟨hp,?_⟩
  rw [Fresh,hp]
  constructor
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt fun he ↦
      (not_lt_of_ge (h _ (by simp [r]))) (S.order _ _ he)) (Ne.symm (opposite cs u w i))
  · intro hl z hz
    rcases Finset.mem_insert.mp hz with rfl|he
    · exact le_rfl
    · rw [Finset.mem_singleton.mp he]
      exact (S.order _ _ hl).le

end B3Deletion.Parking.Sheet
end
end

section

namespace B3Deletion

theorem oscillation {V : Type} [Fintype V] (E : V → V → Prop)
    (v : V → ℤ) {M : ℤ} (hm : 1 ≤ M)
    (step : ∀ x y, E x y → v x ≤ v y + 2*M ∧ v y ≤ v x + 2*M)
    (x r : V) (hr : v r ≤ M)
    (path : ∀ P : V → Prop, (∀ a b, E a b → (P a ↔ P b)) → (P x ↔ P r))
    {C : ℕ} (hc : Fintype.card V ≤ C) : v x ≤ (2*(C : ℤ)-1)*M := by
  by_contra! h
  let cut (i : Fin (C+1)) : ℤ := (2*(i.val : ℤ)-1)*M
  have hit (i : Fin (C+1)) : ∃ a, cut i < v a ∧ v a ≤ cut i + 2*M := by
    by_contra! no
    have avoid (a : V) (ha : v a ≤ cut i + 2*M) : v a ≤ cut i :=
      le_of_not_gt fun hh ↦ (no a hh).not_ge ha
    have below : v r ≤ cut i := by
      apply avoid
      dsimp [cut]
      have hi : (0 : ℤ) ≤ i.val := by omega
      nlinarith [mul_nonneg hi (show 0 ≤ M by omega)]
    have large : cut i < v x := by
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (by omega)) h
    apply large.not_ge
    apply (path (fun a ↦ v a ≤ cut i) ?_).mpr below
    intro a b he
    obtain ⟨ha,hb⟩ := step a b he
    exact ⟨fun h ↦ avoid b (hb.trans (by omega)),fun h ↦ avoid a (ha.trans (by omega))⟩
  choose f hf hg using hit
  have sep {i j : Fin (C+1)} (hij : i < j) : v (f i) < v (f j) := by
    have hs : cut i + 2*M ≤ cut j := by
      dsimp [cut]
      have hh : (2*(i.val : ℤ)+1)*M ≤ (2*(j.val : ℤ)-1)*M :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    exact lt_of_le_of_lt ((hg i).trans hs) (hf j)
  have inj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hl|heq|hg
    · exact ((sep hl).ne (congrArg v he)).elim
    · exact heq
    · exact ((sep hg).ne (congrArg v he.symm)).elim
  have nh := (Fintype.card_le_of_injective f inj).trans hc
  rw [Fintype.card_fin] at nh
  omega

end B3Deletion
end

section

namespace B3Deletion
open F1
def RowBound {V : Type} [LinearOrder V] [Fintype V] (X : Finset (Finset V))
    (p : ℤ) (H : ℕ) : Prop :=
  ∃ J : Type, Finite J ∧ ∃ b : FacetBasis X p J, ∀ x : cycles X p,
    (∀ j, |x.val (b.face j).val| ≤ 1) → ∀ f : faces X p, |x.val f.val| ≤ H

end B3Deletion
end

section

namespace B3Address
variable {W B : Type} [Group W] {A : CoxeterMatrix B}
  (cs : CoxeterSystem A W) {s : ℕ → W} {n : ℕ}

theorem suffixLength (hlen : ∀ j < n, cs.length (s j) = 1) (i : ℕ) (hi : i ≤ n) :
    cs.length (suffix s n i) ≤ n - i := by
  by_cases hi' : i = n
  · subst i
    simp [suffix_last]
  have hlt : i < n := by omega
  rw [suffix_step hlt]
  apply (cs.length_mul_le _ _).trans
  rw [hlen _ hlt]
  have := suffixLength hlen (i+1) hlt
  omega
termination_by n - i

theorem lengthCover (h : PathRelations s n) (hlen : ∀ j < n, cs.length (s j) = 1) :
    ∃ P : W → Prop, P 1 ∧ (∀ w, P w → ∀ j < n, P (w * s j)) ∧
      ∀ w, P w → cs.length w ≤ (n+1).choose 2 := by
  induction n with
  | zero =>
    exact ⟨fun w ↦ w = 1, rfl, fun _ _ j hj ↦ by omega, by rintro _ rfl; simp⟩
  | succ n ih =>
    have prior : PathRelations s n :=
      ⟨fun i hi ↦ h.invol i (by omega), fun h₁ h₂ ↦ h.far h₁ (by omega),
        fun hi ↦ h.braid (by omega)⟩
    obtain ⟨P,h1,hp,hl⟩ := ih prior (fun j hj ↦ hlen j (by omega))
    let Q (z : W) := ∃ w i, P w ∧ i ≤ n+1 ∧ z = w * suffix s (n+1) i
    refine ⟨Q,⟨1,n+1,h1,le_rfl,by rw [suffix_last,mul_one]⟩,?_,?_⟩
    · rintro _ ⟨w,i,hw,hi,rfl⟩ j hj
      rw [mul_assoc]
      rcases lt_trichotomy j i with hj' | rfl | hj'
      · by_cases hji : j+1 = i
        · rw [← hji, ← suffix_step hj]
          exact ⟨w,j,hw,by omega,rfl⟩
        · rw [passBelow h (show j+1 < i by omega), ← mul_assoc]
          exact ⟨_,i,hp w hw j (by omega),hi,rfl⟩
      · rw [suffix_step hj, mul_assoc, h.invol _ hj, mul_one]
        exact ⟨w,_,hw,hj,rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
        rw [passAbove h hj (show i ≤ k by omega), ← mul_assoc]
        exact ⟨_,i,hp w hw k (by omega),hi,rfl⟩
    · rintro _ ⟨w,i,hw,hi,rfl⟩
      apply (cs.length_mul_le _ _).trans
      rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right]
      rw [add_comm]
      exact Nat.add_le_add ((suffixLength cs hlen i hi).trans (Nat.sub_le _ _)) (hl w hw)

theorem lengthBound (e : Fin n ≃ B) (he : ∀ i j, A (e i) (e j) = CoxeterMatrix.A n i j)
    (w : W) : cs.length w ≤ (n+1).choose 2 := by
  have hlen (j : ℕ) (hj : j < n) : cs.length (generator cs e j) = 1 := by
    rw [generator_eq cs e hj,cs.length_simple]
  obtain ⟨P,h1,hp,hl⟩ := lengthCover cs (numberedRelations cs e he) hlen
  apply hl
  refine cs.simple_induction_right w h1 ?_
  intro z b hz
  obtain ⟨i,rfl⟩ := e.surjective b
  have h := hp z hz i.val i.isLt
  rwa [generator_eq cs e i.isLt] at h

end B3Address
end

section

namespace B2.Obstruction

open Matrix Finset

variable {ι : Type*} [Fintype ι]

theorem product_bound {f : ι → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ Fintype.card ι * k) :
    ∏ i, f i ≤ k ^ Fintype.card ι := by
  have hsum : ∑ i, (f i / k - 1) ≤ 0 := by
    rw [sum_sub_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact sub_nonpos.mpr ((div_le_iff₀ hk).mpr hs)
  have h : ∏ i, (f i / k) ≤ 1 := by
    refine (prod_le_prod₀ (fun i _ => div_nonneg (hf i) hk.le)
      (g:=fun i => Real.exp (f i / k - 1)) (fun i _ => ?_)).trans ?_
    · simpa using Real.add_one_le_exp (f i / k - 1)
    rw [← Real.exp_sum]
    exact Real.exp_le_one_iff.mpr hsum
  rw [prod_div_distrib,prod_const,card_univ] at h
  exact (div_le_one (by positivity)).mp h

variable [DecidableEq ι]

theorem trace_bound (A : Matrix ι ι ℝ) (h : A.PosSemidef)
    {k : ℝ} (hk : 0 < k) (ht : A.trace ≤ Fintype.card ι * k) :
    A.det ≤ k ^ Fintype.card ι := by
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  rw [h.isHermitian.trace_eq_sum_eigenvalues] at ht
  simpa using product_bound hk h.eigenvalues_nonneg (by simpa using ht)

theorem gram_bound (A : Matrix ι ι ℝ) {k : ℝ} (hk : 0 < k)
    (h : ∀ j, ∑ i, (A i j)^2 ≤ k) :
    A.det^2 ≤ k ^ Fintype.card ι := by
  have hp : (Aᵀ * A).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    apply (isHermitian_conjTranspose_mul_self A).posSemidef_iff_eigenvalues_nonneg.mpr
    exact eigenvalues_conjTranspose_mul_self_nonneg A
  have ht : (Aᵀ * A).trace ≤ Fintype.card ι * k := by
    calc
      _ ≤ ∑ _j : ι, k := by
        apply sum_le_sum
        intro j _
        simpa only [diag_apply,Matrix.mul_apply,transpose_apply,pow_two] using h j
      _ = _ := by simp
  have hh := trace_bound _ hp hk ht
  rwa [det_mul,det_transpose,← pow_two] at hh

theorem squared_det (A : Matrix ι ι ℤ) {k : ℤ} (hk : 0 < k)
    (h : ∀ j, ∑ i, (A i j)^2 ≤ k) :
    A.det^2 ≤ k ^ Fintype.card ι := by
  have ht : (A.det:ℝ)^2 ≤ (k:ℝ) ^ Fintype.card ι := by
    rw [Int.cast_det]
    apply gram_bound _ (by exact_mod_cast hk)
    intro j
    simp only [Matrix.map_apply]
    exact_mod_cast h j
  exact_mod_cast ht

end B2.Obstruction
end

section

namespace B2.Obstruction

open LinearMap

variable {V : Type*} [AddCommGroup V]
  {G : Type*} [AddCommGroup G]

theorem divisor (P S : Submodule ℤ V)
    (clean : ∀ x ∈ S, ∀ k : ℕ, 0 < k → k • x ∈ P → x ∈ P)
    (i : G →+ V ⧸ P) (hi : Function.Injective i)
    (ht : ∀ g, IsOfFinAddOrder (i g)) :
    Nat.card G ∣ Nat.card (V ⧸ S) := by
  let f := Submodule.factor (show P ≤ P ⊔ S from le_sup_left)
  let q := Submodule.factor (show S ≤ P ⊔ S from le_sup_right)
  have hf : Function.Injective (f.toAddMonoidHom.comp i) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro g hg
    have h : f (i g) = 0 := hg
    apply hi
    rw [map_zero]
    obtain ⟨k,hk,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (ht g)
    obtain ⟨z,hz⟩ := P.mkQ_surjective (i g)
    rw [← hz,← map_nsmul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
    rw [← hz] at h ⊢
    change (P ⊔ S).mkQ z = 0 at h
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h ⊢
    obtain ⟨p,hp,s,hs,rfl⟩ := Submodule.mem_sup.mp h
    refine P.add_mem hp (clean s hs k hk ?_)
    rw [smul_add] at he
    simpa using P.sub_mem he (P.nsmul_mem hp k)
  exact dvd_trans (AddSubgroup.card_dvd_of_injective _ hf)
    (AddSubgroup.card_dvd_of_surjective (f:=q.toAddMonoidHom)
      (Submodule.factor_surjective le_sup_right))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem index_matrix (A : Matrix ι ι ℤ) (ha : A.det ≠ 0) :
    A.det.natAbs = Nat.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
  let e := LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero ha)
  rw [← LinearMap.det_toLin']
  exact Submodule.natAbs_det_equiv _ e

theorem matrix_divisor (P : Submodule ℤ (ι → ℤ))
    (A : Matrix ι ι ℤ) (ha : A.det ≠ 0)
    (clean : ∀ x ∈ LinearMap.range A.mulVecLin, ∀ k : ℕ, 0 < k → k • x ∈ P → x ∈ P)
    (i : G →+ ((ι → ℤ) ⧸ P)) (hi : Function.Injective i)
    (ht : ∀ g, IsOfFinAddOrder (i g)) :
    Finite G ∧ Nat.card G ∣ A.det.natAbs := by
  have h : Nat.card G ∣ A.det.natAbs := by
    rw [index_matrix A ha]
    exact divisor _ _ clean i hi ht
  exact ⟨Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (Int.natAbs_ne_zero.mpr ha) h),h⟩

end B2.Obstruction
end

section

namespace B2.Obstruction

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Chooses (f : (κ → ℤ) →ₗ[ℤ] (ι → ℤ)) (s : Finset ι) (A : Matrix ι ι ℤ) : Prop :=
  A.det ≠ 0 ∧ (∀ j ∈ s, ∃ t, (fun i => A i j) = f (Pi.single t 1)) ∧
    ∀ j ∉ s, (fun i => A i j) = Pi.single j 1

omit [Fintype κ] in
theorem maximal_columns (f : (κ → ℤ) →ₗ[ℤ] (ι → ℤ)) :
    ∃ (s : Finset ι) (A : Matrix ι ι ℤ), Chooses f s A ∧
      ∀ j ∉ s, ∀ t, A.cramer (f (Pi.single t 1)) j = 0 := by
  classical
  let u := univ.filter (fun s : Finset ι => ∃ A, Chooses f s A)
  have hu : u.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,1,by simp,by simp,?_⟩⟩
    intro j _
    funext i
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  obtain ⟨s,hs,hm⟩ := exists_max_image u Finset.card hu
  obtain ⟨A,ha⟩ := (mem_filter.mp hs).2
  refine ⟨s,A,ha,?_⟩
  intro j hj t
  rw [cramer_apply]
  by_contra h
  have hc : insert j s ∈ u := by
    refine mem_filter.mpr ⟨mem_univ _,_,h,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk'
      · exact ⟨t,funext fun i => updateCol_self⟩
      have hn : k ≠ j := fun he => hj (he ▸ hk')
      simp only [updateCol_ne hn]
      exact ha.2.1 k hk'
    intro k hk
    have hn : k ≠ j := fun he => hk (mem_insert.mpr (.inl he))
    simp only [updateCol_ne hn]
    exact ha.2.2 k (fun hk' => hk (mem_insert_of_mem hk'))
  have hle := hm _ hc
  rw [card_insert_of_notMem hj] at hle
  omega

theorem clean_columns (f : (κ → ℤ) →ₗ[ℤ] (ι → ℤ)) {s : Finset ι}
    {A : Matrix ι ι ℤ} (ha : Chooses f s A)
    (hc : ∀ j ∉ s, ∀ t, A.cramer (f (Pi.single t 1)) j = 0) :
    ∀ x ∈ LinearMap.range A.mulVecLin, ∀ k : ℕ, 0 < k →
      k • x ∈ LinearMap.range f → x ∈ LinearMap.range f := by
  rintro _ ⟨x,rfl⟩ k hk ⟨y,hy⟩
  have hx (j : ι) (hj : j ∉ s) : x j = 0 := by
    have hzero : A.cramer (f y) j = 0 := by
      have he : y = ∑ i, y i • (Pi.single i 1 : κ → ℤ) := by
        funext i
        simp [Finset.sum_apply,Pi.single_apply]
      rw [he,map_sum,map_sum,Finset.sum_apply]
      apply sum_eq_zero
      intro t _
      rw [map_smul,map_smul,Pi.smul_apply,hc j hj,smul_zero]
    rw [hy,map_nsmul,Matrix.mulVecLin_apply,cramer_eq_adjugate_mulVec,mulVec_mulVec,
      adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,Pi.smul_apply,
      nsmul_eq_mul,smul_eq_mul] at hzero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity))).resolve_left ha.1
  have hs : A.mulVecLin x = ∑ i, x i • (fun r => A r i) := by
    ext r
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [hs]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ s
  · obtain ⟨t,ht⟩ := ha.2.1 i hi
    rw [ht]
    exact Submodule.smul_mem _ _ ⟨_,rfl⟩
  rw [hx i hi,zero_smul]
  exact Submodule.zero_mem _

theorem torsion_minor (f : (κ → ℤ) →ₗ[ℤ] (ι → ℤ))
    {G : Type*} [AddCommGroup G]
    (i : G →+ ((ι → ℤ) ⧸ LinearMap.range f)) (hi : Function.Injective i)
    (ht : ∀ g, IsOfFinAddOrder (i g)) :
    ∃ (s : Finset ι) (A : Matrix ι ι ℤ), Chooses f s A ∧
      Finite G ∧ Nat.card G ∣ A.det.natAbs := by
  obtain ⟨s,A,ha,hc⟩ := maximal_columns f
  exact ⟨s,A,ha,matrix_divisor _ A ha.1 (clean_columns f ha hc) i hi ht⟩

end B2.Obstruction
end

section

namespace B3Deletion
open Matrix Finset B2.Obstruction
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem chosen_det {f : (J → ℤ) →ₗ[ℤ] (I → ℤ)} {s : Finset I}
    {A : Matrix I I ℤ} (ha : Chooses f s A) :
    A.det = (Aᵀ.submatrix Subtype.val Subtype.val : Matrix s s ℤ).det := by
  rw [← det_piecewise_one_eq_submatrix_det, ← det_transpose A]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Finset.piecewise]
  split_ifs with h
  · rfl
  · have he : A j i = (Pi.single i 1 : I → ℤ) j := congrFun (ha.2.2 i h) j
    change A j i = (1 : Matrix I I ℤ) i j
    rw [he]
    simp [Pi.single_apply, Matrix.one_apply,eq_comm]

theorem torsion_row_bound (f : (J → ℤ) →ₗ[ℤ] (I → ℤ)) {K : ℕ} (hk : 1 ≤ K)
    (hf : ∀ i, ∑ j, (f (Pi.single j 1) i)^2 ≤ (K:ℤ))
    {G : Type*} [AddCommGroup G] (u : G →+ ((I → ℤ) ⧸ LinearMap.range f))
    (hu : Function.Injective u) (ht : ∀ g, IsOfFinAddOrder (u g)) :
    Finite G ∧ ∃ s : Finset I, s.card ≤ Fintype.card J ∧
      Nat.card G ^ 2 ≤ K ^ s.card := by
  obtain ⟨s,A,ha,hfin,hd⟩ := torsion_minor f u hu ht
  choose t he using fun j : s ↦ ha.2.1 _ j.property
  have inj : Function.Injective t := by
    intro i j hij
    by_contra h
    apply ha.1
    apply det_zero_of_column_eq (show i.val ≠ j.val from mt Subtype.ext h)
    intro k
    have e := he i
    rw [hij, ← he j] at e
    exact congrFun e k
  refine ⟨hfin,s,by simpa using Fintype.card_le_of_injective t inj,?_⟩
  let D : Matrix s s ℤ := Aᵀ.submatrix Subtype.val Subtype.val
  have hb (i : s) : ∑ j, (D j i)^2 ≤ (K : ℤ) := by
    let g (a : J) := (f (Pi.single a 1) i.val)^2
    calc
      _ = ∑ j : s, g (t j) := by
        apply sum_congr rfl
        intro j _
        have hij : A i.val j.val = f (Pi.single (t j) 1) i.val := congrFun (he j) _
        exact congrArg (fun z : ℤ ↦ z^2) hij
      _ = ∑ j ∈ univ.image t, g j := (sum_image inj.injOn).symm
      _ ≤ ∑ j, g j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ _ := hf _
  have hh := squared_det D (k := (K:ℤ)) (by omega) hb
  have heq : A.det = D.det := chosen_det ha
  rw [← heq,Fintype.card_coe] at hh
  apply (Nat.pow_le_pow_left (Nat.le_of_dvd (Int.natAbs_pos.mpr ha.1) hd) 2).trans
  have hh' : (A.det.natAbs : ℤ)^2 ≤ (K:ℤ)^s.card := by
    rw [Int.natCast_natAbs,sq_abs]
    exact hh
  exact_mod_cast hh'

end B3Deletion
end

section

noncomputable section
namespace B3Deletion
open F1 F2 ParkingShelling Parabolic
open scoped Classical

variable {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]

def sumInjection (e : V ↪ U) (f : W ↪ U) (h : ∀ x y, e x ≠ f y) :
    (V ⊕ₗ W) ↪ U where
  toFun x := Sum.elim e f (ofLex x)
  inj' := by
    intro x y he
    apply ofLex.injective
    change Sum.elim e f (ofLex x) = Sum.elim e f (ofLex y) at he
    generalize ofLex x = a at *
    generalize ofLex y = b at *
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (e.injective he)
    · exact False.elim (h _ _ he)
    · exact False.elim (h _ _ he.symm)
    · exact congrArg Sum.inr (f.injective he)

omit [LinearOrder V] [LinearOrder W] in
theorem sum_map (e : V ↪ U) (f : W ↪ U) (h : ∀ x y, e x ≠ f y)
    (s : Finset V) (t : Finset W) :
    (joinFace s t).map (sumInjection e f h) = s.map e ∪ t.map f := by
  rw [joinFace, Finset.map_map]
  ext x
  rw [Finset.mem_map, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨a | b, ha, rfl⟩
    · exact Or.inl ⟨a, Finset.inl_mem_disjSum.mp ha, rfl⟩
    · exact Or.inr ⟨b, Finset.inr_mem_disjSum.mp ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨Sum.inl a, Finset.inl_mem_disjSum.mpr ha, rfl⟩
    · exact ⟨Sum.inr b, Finset.inr_mem_disjSum.mpr hb, rfl⟩

theorem sum_image (e : V ↪ U) (f : W ↪ U) (h : ∀ x y, e x ≠ f y)
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (t : Finset U) :
    t ∈ (F2.join X Y).image (Finset.map (sumInjection e f h)) ↔
    ∃ s ∈ X, ∃ u ∈ Y, s.map e ∪ u.map f = t := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨⟨s, u⟩, hm, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨s, (Finset.mem_product.mp hm).1, u, (Finset.mem_product.mp hm).2,
      (sum_map e f h s u).symm⟩
  · rintro ⟨s, hs, u, hu, rfl⟩
    exact ⟨joinFace s u, Finset.mem_image.mpr ⟨(s, u), Finset.mem_product.mpr ⟨hs, hu⟩, rfl⟩,
      sum_map e f h s u⟩

namespace Parking
variable {B G : Type} [Fintype B] [Group G] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M G} [Finite G] (χ : F9.Bicolouring cs)
  {K J : Set B}

theorem valid_first (p : Vertex χ) : IsLabel cs p.point.1 := by
  obtain ⟨Q, ⟨g, w, hg, _, rfl⟩, hp⟩ := p.valid
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hp
  rw [← he]
  exact hg.1 _ ha

theorem separate_vertices (h : Split M K J) (x : Vertex (col χ K)) (y : Vertex (col χ J)) :
    vertex χ K x ≠ vertex χ J y := by
  intro he
  have e : lab K x.point.1 = lab J y.point.1 :=
    congrArg (fun p : Vertex χ ↦ p.point.1) he
  exact h.exclusive ((lab_valid K cs _).mpr (valid_first _ x))
    (lab_supported K _) (e.symm ▸ lab_supported J _)

theorem split_criterion (h : Split M K J) (T : Finset (Vertex χ)) :
    T ∈ complex χ ↔ ∃ P ∈ complex (col χ K), ∃ Q ∈ complex (col χ J),
      P.map (vertex χ K) ∪ Q.map (vertex χ J) = T := by
  rw [complex, finiteModel_mem, h.faces χ]
  constructor
  · rintro ⟨P, hP, Q, hQ, he⟩
    obtain ⟨s, rfl⟩ := represent _ _ hP
    obtain ⟨t, rfl⟩ := represent _ _ hQ
    refine ⟨s, (finiteModel_mem _ _ _).mpr hP, t, (finiteModel_mem _ _ _).mpr hQ,
      Finset.map_injective (embed χ) ?_⟩
    rw [Finset.map_union, vertex_map, vertex_map, he]
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, (finiteModel_mem _ _ _).mp hs, _, (finiteModel_mem _ _ _).mp ht,
      by rw [Finset.map_union, vertex_map, vertex_map]⟩

def joinVertex (h : Split M K J) :=
  sumInjection (vertex χ K) (vertex χ J) (separate_vertices χ h)

theorem split_image (h : Split M K J) :
    complex χ = (F2.join (complex (col χ K)) (complex (col χ J))).image
      (Finset.map (joinVertex χ h)) := by
  ext t
  rw [split_criterion χ h, joinVertex, sum_image]

theorem split_iso (h : Split M K J) :
    F11.SimpIso (F2.join (complex (col χ K)) (complex (col χ J))) (complex χ) := by
  rw [split_image χ h]
  exact F11.Iso.simpIso_image _ _ (F2.JoinLinks.isComplex_join' _ _ (isComplex _) (isComplex _))

theorem join_iso (S : Finset B) {K J : Set (retained S)}
    (h : Split (F13.restrictMatrix M (retained S)) K J) :
    F11.SimpIso (F2.join (complex (col (col χ (retained S)) K))
      (complex (col (col χ (retained S)) J))) (link (complex χ) (separator χ S)) :=
  F11.Iso.simpIso_trans (split_iso _ h) (separator_iso χ S)

end Parking
end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion.Parking
open F1 Parabolic
open scoped Classical Kronecker
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} [Finite W] {χ : F9.Bicolouring cs}
  {R C R' C' I J : Type} {D : Matrix R C ℤ} {E : Matrix R' C' ℤ}

theorem countParts (K L : Set B) (h : Disjoint K L) (hc : ∀ i, i ∈ K ∨ i ∈ L) :
    Fintype.card K + Fintype.card L = Fintype.card B := by
  let f : K ⊕ L → B := Sum.elim Subtype.val Subtype.val
  have hb : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · have e : a.val = b.val := he
        exact False.elim (Set.disjoint_left.mp h a.property (e.symm ▸ b.property))
      · have e : a.val = b.val := he
        exact False.elim (Set.disjoint_left.mp h b.property (e ▸ a.property))
      · exact congrArg Sum.inr (Subtype.ext he)
    · intro i
      rcases hc i with hi | hi
      · exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.ofBijective f hb)

theorem countSet (L : Set B) (S : Finset B) (h : ∀ x, x ∈ L ↔ x ∈ S) :
    Fintype.card L = S.card := by
  rw [← Fintype.card_coe S]
  exact Fintype.card_congr (Equiv.subtypeEquivRight h)

theorem countRetained (S : Finset B) : Fintype.card (retained S) + S.card = Fintype.card B := by
  have h := countParts (retained S) (↑S : Set B)
    (Set.disjoint_left.mpr (fun _ hx hy ↦ hx hy)) (fun i ↦ or_iff_not_imp_left.mpr
      (fun hi ↦ by by_contra hn; exact hi hn))
  have he := countSet (↑S : Set B) S (fun _ ↦ Iff.rfl)
  exact (congrArg (Fintype.card (retained S) + ·) he.symm).trans h

structure Projection (χ : F9.Bicolouring cs) {R C : Type} (D : Matrix R C ℤ) where
  data : Realization D
  e : data.V ↪ Vertex χ
  image : complex χ = data.X.image (Finset.map e)
  degree : data.p = (Fintype.card B : ℤ) - 1

namespace Projection
def leaf (χ : F9.Bicolouring cs) {d : ℕ} (hd : Fintype.card B = d + 1)
    [Fintype J] (b : FacetBasis (complex χ) d J) (mark : R ↪ J)
    (f : C → faces (complex χ) d) (neg : C → Bool) :
    Projection χ (facetMatrix b mark f neg) where
  data := realization χ hd b mark f neg
  e := Function.Embedding.refl _
  image := by
    change complex χ = (complex χ).image (Finset.map (Function.Embedding.refl _))
    have he : Finset.map (Function.Embedding.refl (Vertex χ)) = id := by
      funext s
      simp
    rw [he, Finset.image_id]
  degree := by
    change (d : ℤ) = (Fintype.card B : ℤ) - 1
    omega

variable {K L : Set B} (h : Split M K L) (A : Projection (col χ K) D)
  (P : Projection (col χ L) E)

def tensor : Projection χ (D ⊗ₖ E) where
  data := A.data.tensor P.data
  e := sumInjection (A.e.trans (vertex χ K)) (P.e.trans (vertex χ L))
    (fun x y ↦ separate_vertices χ h (A.e x) (P.e y))
  image := by
    ext t
    rw [split_criterion χ h, A.image, P.image]
    refine Iff.trans ?_ (sum_image (A.e.trans (vertex χ K)) (P.e.trans (vertex χ L))
      (fun x y ↦ separate_vertices χ h (A.e x) (P.e y)) A.data.X P.data.X t).symm
    constructor
    · rintro ⟨_, hs, _, hu, he⟩
      obtain ⟨s, hsmall, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨u, hother, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨s, hsmall, u, hother, by simpa only [Finset.map_map] using he⟩
    · rintro ⟨s, hs, u, hu, he⟩
      exact ⟨_, Finset.mem_image_of_mem _ hs, _, Finset.mem_image_of_mem _ hu,
        by simpa only [Finset.map_map] using he⟩
  degree := by
    have hc := countParts K L h.disjoint h.cover
    rw [Realization.tensor_degree, A.degree, P.degree]
    omega

theorem iso (A : Projection χ D) : F11.SimpIso A.data.X (complex χ) := by
  rw [A.image]
  exact F11.Iso.simpIso_image _ _ A.data.complex

end Projection

variable (χ : F9.Bicolouring cs) {d : ℕ} [Fintype I] [DecidableEq I]

theorem fullCompletion (hd : Fintype.card B = d + 1) (S : Finset B) (hn : S.Nonempty)
    (A : Projection (col χ (retained S)) D)
    (rows : I ↪ R) (cols : I ↪ C) (hD : (D.submatrix rows cols).det ≠ 0) :
    ∃ T, Selected (complex χ) (separator χ S) T d
        (minorFaces A.data.b A.data.mark A.data.f rows cols) ∧
      GivesDeletion (complex χ) T d (D.submatrix rows cols) := by
  have hp : A.data.p = (d : ℤ) - S.card := by
    have hc := countRetained S
    rw [A.degree]
    omega
  exact complete χ hd S hn A.data hp
    (F11.Iso.simpIso_trans A.iso (separator_iso χ S)) rows cols hD

theorem tensorCompletion (hd : Fintype.card B = d + 1) (S : Finset B) (hn : S.Nonempty)
    {K L : Set (retained S)} (h : Split (F13.restrictMatrix M (retained S)) K L)
    (A : Projection (col (col χ (retained S)) K) D)
    (P : Projection (col (col χ (retained S)) L) E)
    (rows : I ↪ R × R') (cols : I ↪ C × C') (hD : ((D ⊗ₖ E).submatrix rows cols).det ≠ 0) :
    ∃ T, GivesDeletion (complex χ) T d ((D ⊗ₖ E).submatrix rows cols) := by
  obtain ⟨T, _, hg⟩ := fullCompletion χ hd S hn (Projection.tensor h A P) rows cols hD
  exact ⟨T, hg⟩

end B3Deletion.Parking
end
end

section

noncomputable section
namespace B3Deletion
open F1 Module
open scoped Classical
variable {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
  {X : Finset (Finset V)} {Y : Finset (Finset W)} {d e : ℕ}

def OnlyNext (X B : Finset (Finset V)) (p : ℤ) : Prop :=
  B ⊆ faces X p ∧ IsComplex (X \ B) ∧ Finite (homology (X \ B) (p - 1)) ∧
    ∀ n : ℤ, n ≠ p - 1 → Subsingleton (homology (X \ B) n)

theorem enlarge {σ : Finset V} (H : HasIntervals X d) (hσ : σ.Nonempty)
    (S : HasIntervals (costar X σ) d) (G : HasIntervals Y e)
    (h : F11.SimpIso Y (link X σ)) (hp : (e : ℤ) = (d : ℤ) - σ.card)
    (D : Finset (Finset W)) (hD : OnlyNext Y D e) :
    ∃ B, OnlyNext X B d ∧
      Nonempty (homology (X \ B) ((d : ℤ) - 1) ≃ₗ[ℤ] homology (Y \ D) ((e : ℤ) - 1)) := by
  obtain ⟨_, _, _, H⟩ := H
  obtain ⟨_, _, _, S⟩ := S
  obtain ⟨_, _, _, G⟩ := G
  obtain ⟨hd, _, hf, hg⟩ := hD
  let s : D → faces Y e := fun x ↦ ⟨x.val, hd x.property⟩
  have hv := G.vanish ((e : ℤ) - 1) (by omega)
  have hb := (deletionCriterion G.complex G.dimension.le (by omega) hd hv).mpr
    ⟨hg _ (by omega), hf⟩
  obtain ⟨_, _, ⟨u⟩, _⟩ := deletionByBasis G.complex G.dimension.le (by omega) hd hv hb
  have hs : rationalBasis (facetEval Y e ∘ s) := hb
  obtain ⟨f, hr, ⟨v⟩⟩ := transferFamily G.complex h hp hs
  obtain ⟨_, ht, ha, ⟨w⟩⟩ := shellExtension H.complex hσ S (f ∘ s) hr
  have hB := deleteComplex H.complex H.dimension.le (by omega) ht
  obtain ⟨htop, hfin, ⟨r⟩, hlo⟩ := deletionByBasis H.complex H.dimension.le
    (by omega) ht (H.vanish _ (by omega)) ha
  refine ⟨_, ⟨ht, hB, hfin, ?_⟩, ⟨r.trans (w.trans (v.trans u.symm))⟩⟩
  intro n hn
  rcases lt_trichotomy n (d : ℤ) with hlt | he | hgt
  · obtain ⟨j⟩ := hlo n (by omega)
    exact j.toEquiv.subsingleton_congr.mpr (H.vanish _ hlt)
  · subst n
    exact htop
  · exact vanishesAbove hB Finset.sdiff_subset H.dimension.le hgt

namespace Parking
open Parabolic
variable {B G : Type} [Fintype B] [Group G] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M G} [Finite G]

theorem rankLift (χ : F9.Bicolouring cs) (hd : Fintype.card B = d + 1)
    (S : Finset B) (hn : S.Nonempty) (he : d = e + S.card)
    (D : Finset (Finset (Vertex (col χ (retained S)))))
    (hD : OnlyNext (complex (col χ (retained S))) D e) :
    ∃ T, OnlyNext (complex χ) T d ∧
      Nonempty (homology (complex χ \ T) ((d : ℤ) - 1) ≃ₗ[ℤ]
        homology (complex (col χ (retained S)) \ D) ((e : ℤ) - 1)) := by
  have hσ : (separator χ S).Nonempty :=
    Finset.card_pos.mp (by rw [separator_card]; exact Finset.card_pos.mpr hn)
  have hc := countRetained S
  exact enlarge (orders χ hd).1 hσ ((orders χ hd).2 _ (separator_face χ S) hσ)
    (orders _ (show Fintype.card (retained S) = e + 1 by omega)).1
    (separator_iso χ S) (by rw [separator_card]; omega) D hD

theorem up {n : ℕ} {cs : CoxeterSystem (CoxeterMatrix.A (n + 2)) G}
    (χ : F9.Bicolouring cs)
    (D : Finset (Finset (Vertex (col χ (retained {Fin.last (n + 1)})))))
    (hD : OnlyNext (complex (col χ (retained {Fin.last (n + 1)}))) D n) :
    ∃ T, OnlyNext (complex χ) T (n + 1 : ℕ) ∧
      Nonempty (homology (complex χ \ T) (((n + 1 : ℕ) : ℤ) - 1) ≃ₗ[ℤ]
        homology (complex (col χ (retained {Fin.last (n + 1)})) \ D) ((n : ℤ) - 1)) :=
  rankLift χ (Fintype.card_fin _) _ (Finset.singleton_nonempty _) (by simp) D hD

end Parking
end B3Deletion
end
end

section

noncomputable section
namespace B3Deletion.Parking.TypeA
open F1 Parabolic
open scoped Classical Kronecker

variable {n : ℕ} {B W : Type} {M : CoxeterMatrix B} {S : Finset (Fin n)}

structure Numbering (M : CoxeterMatrix B) (S : Finset (Fin n)) where
  pos : B ↪ Fin n
  avoids : ∀ i, pos i ∉ S
  matrix : ∀ i j, M i j = CoxeterMatrix.A n (pos i) (pos j)

def retainedOrder (S : Finset (Fin n)) :
    Numbering (F13.restrictMatrix (CoxeterMatrix.A n) (retained S)) S where
  pos := Function.Embedding.subtype _
  avoids i := i.property
  matrix _ _ := rfl

namespace Numbering
variable (r : Numbering M S)

def restrict (K : Set B) : Numbering (F13.restrictMatrix M K) S where
  pos := (Function.Embedding.subtype _).trans r.pos
  avoids i := r.avoids i.val
  matrix i j := r.matrix i.val j.val

def before (c : Fin n) : Set B := {i | r.pos i < c}
def after (c : Fin n) : Set B := {i | c < r.pos i}

theorem split (c : Fin n) (hc : c ∈ S) : Split M (r.before c) (r.after c) where
  disjoint := Set.disjoint_left.mpr (fun x hi hj ↦
    lt_asymm (show r.pos x < c from hi) (show c < r.pos x from hj))
  cover i := (lt_or_gt_of_ne (fun he : r.pos i = c ↦ r.avoids i (he.symm ▸ hc)))
  separated i hi j hj := by
    change r.pos i < c at hi
    change c < r.pos j at hj
    rw [r.matrix, CoxeterMatrix.A]
    simp only [Matrix.of_apply]
    split_ifs <;> omega

variable [Fintype B] [Group W] [Finite W] {cs : CoxeterSystem M W}
  {R C R' C' : Type} {D : Matrix R C ℤ} {E : Matrix R' C' ℤ}

def merge (χ : F9.Bicolouring cs) (c : Fin n) (hc : c ∈ S)
    (X : Projection (col χ (r.before c)) D)
    (Y : Projection (col χ (r.after c)) E) : Projection χ (D ⊗ₖ E) :=
  Projection.tensor (r.split c hc) X Y

end Numbering

def leftIndex (c : Fin n) : Fin c.val ≃ (retainedOrder {c}).before c where
  toFun i := ⟨⟨⟨i.val, Nat.lt_trans i.isLt c.isLt⟩, by
    change (⟨i.val, _⟩ : Fin n) ∉ ({c} : Finset (Fin n))
    simp only [Finset.mem_singleton, Fin.ext_iff]
    omega⟩, i.isLt⟩
  invFun i := ⟨i.val.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rightIndex (c : Fin n) : Fin (n - (c.val + 1)) ≃ (retainedOrder {c}).after c where
  toFun i := ⟨⟨⟨i.val + (c.val + 1), by omega⟩, by
    change (⟨i.val + (c.val + 1), _⟩ : Fin n) ∉ ({c} : Finset (Fin n))
    simp only [Finset.mem_singleton, Fin.ext_iff]
    omega⟩, by change c.val < i.val + (c.val + 1); omega⟩
  invFun i := ⟨i.val.val.val - (c.val + 1), by
    have hi : c.val < i.val.val.val := i.property
    omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel _ _)
  right_inv i := by
    have hi : c.val < i.val.val.val := i.property
    apply Subtype.ext
    apply Subtype.ext
    exact Fin.ext (Nat.sub_add_cancel hi)

theorem leftMatrix (c : Fin n) (i j : Fin c.val) :
    (F13.restrictMatrix (F13.restrictMatrix (CoxeterMatrix.A n) (retained {c}))
      ((retainedOrder {c}).before c)) (leftIndex c i) (leftIndex c j) =
      CoxeterMatrix.A c.val i j := by
  change CoxeterMatrix.A n (leftIndex c i).val.val (leftIndex c j).val.val = _
  simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff]
  rfl

theorem rightMatrix (c : Fin n) (i j : Fin (n - (c.val + 1))) :
    (F13.restrictMatrix (F13.restrictMatrix (CoxeterMatrix.A n) (retained {c}))
      ((retainedOrder {c}).after c)) (rightIndex c i) (rightIndex c j) =
      CoxeterMatrix.A (n - (c.val + 1)) i j := by
  change CoxeterMatrix.A n (rightIndex c i).val.val (rightIndex c j).val.val = _
  have h (x y z : ℕ) :
      (if x + z = y + z then 1 else
        if y + z + 1 = x + z ∨ x + z + 1 = y + z then 3 else 2) =
      (if x = y then 1 else if y + 1 = x ∨ x + 1 = y then 3 else 2) := by
    split_ifs <;> omega
  simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff]
  exact h i.val j.val (c.val + 1)

variable [Group W] [Finite W] {a b : ℕ}
  {cs : CoxeterSystem (CoxeterMatrix.A (a + b + 3)) W} (χ : F9.Bicolouring cs)
  {R C R' C' H H' I : Type} [Fintype H] [Fintype H'] [Fintype I] [DecidableEq I]

def cut (a b : ℕ) : Fin (a + b + 3) := ⟨a + 1, by omega⟩

def leftCol := col (col χ (retained {cut a b})) ((retainedOrder {cut a b}).before (cut a b))
def rightCol := col (col χ (retained {cut a b})) ((retainedOrder {cut a b}).after (cut a b))

theorem twoRuns
    (u : FacetBasis (complex (leftCol (a := a) (b := b) χ)) a H)
    (r : R ↪ H) (f : C → faces (complex (leftCol (a := a) (b := b) χ)) a) (neg : C → Bool)
    (v : FacetBasis (complex (rightCol (a := a) (b := b) χ)) b H')
    (s : R' ↪ H') (g : C' → faces (complex (rightCol (a := a) (b := b) χ)) b) (neg' : C' → Bool)
    (rows : I ↪ R × R') (cols : I ↪ C × C')
    (hD : ((facetMatrix u r f neg ⊗ₖ facetMatrix v s g neg').submatrix rows cols).det ≠ 0) :
    ∃ T, GivesDeletion (complex χ) T (a + b + 2 : ℕ)
      ((facetMatrix u r f neg ⊗ₖ facetMatrix v s g neg').submatrix rows cols) := by
  have hl : Fintype.card ((retainedOrder {cut a b}).before (cut a b)) = a + 1 :=
    (Fintype.card_congr (leftIndex (cut a b))).symm.trans (Fintype.card_fin _)
  have hr : Fintype.card ((retainedOrder {cut a b}).after (cut a b)) = b + 1 := by
    rw [← Fintype.card_congr (rightIndex (cut a b)), Fintype.card_fin]
    simp only [cut]
    omega
  exact tensorCompletion χ (Fintype.card_fin _) _ (Finset.singleton_nonempty _)
    ((retainedOrder {cut a b}).split (cut a b) (Finset.mem_singleton_self _))
    (Projection.leaf (leftCol (a := a) (b := b) χ) hl u r f neg)
    (Projection.leaf (rightCol (a := a) (b := b) χ) hr v s g neg') rows cols hD

end B3Deletion.Parking.TypeA
end
end

