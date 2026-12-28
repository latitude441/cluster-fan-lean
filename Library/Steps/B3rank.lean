/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Base001.Bridge
import Library.Base001.Chain
import Library.Base001.Rows
import Library.Base011.Iso
import Library.Base011.Main
import Library.Base013.Para
import Library.Base015.Deg0
import Library.Base016.Glue
import Library.Base002.JoinChain
import Library.Base002.JoinLinks
import Library.Base037.Glue
import Library.Base004.RelChain
import Library.Base048.XApi
import Library.Base005.Cone
import Library.Base064.MainOpt
import Library.Steps.P1r25h
import Library.Steps.P1s9iii
import Library.Steps.P4t22h
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
