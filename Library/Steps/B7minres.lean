/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Base001.Basic
import Library.Base001.Bridge
import Library.Base001.Chain
import Library.Base049.BaseApi
import Library.Base060.Sconn
import Library.Base008.BR
import Library.Steps.C153
import Library.Steps.G1d
import Library.Steps.Latfu
import Library.Steps.Lflat
import Library.Steps.Ltj
import Library.Steps.O1b
import Library.Steps.P1c
import Library.Steps.P1t73np
import Library.Steps.P6deg
import Library.Steps.P6ju
import Library.Steps.P6rdg
import Library.StepsL3s.Endt
import Library.StepsTwo.Fc2
import Library.StepsTwo.R2a1
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Library.Steps.C235
import Library.Steps.P6herdfull

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

section

noncomputable section
open Module LinearMap F1
open scoped TensorProduct
namespace B7Change
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module.Free ℤ N] [Module.Finite ℤ N] [Module.Free ℤ P] [Module.Finite ℤ P]
  (R : Type) [CommRing R] (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P)

def into : (R ⊗[ℤ] ker f) →ₗ[R] ker (f.baseChange R) :=
  ((ker f).subtype.baseChange R).codRestrict _ (by
    intro x
    rw [mem_ker,← LinearMap.comp_apply,← baseChange_comp]
    rw [show f.comp (ker f).subtype = 0 from LinearMap.ext fun y ↦ mem_ker.mp y.property,
      baseChange_zero,LinearMap.zero_apply])

omit [Module.Free ℤ N] [Module.Finite ℤ N] in
theorem onto (hg : g.comp f = 0) (he : ker g ≤ range f) :
    Function.Surjective (into R f) := by
  intro x
  have hz : f.comp (ker f).subtype = 0 :=
    LinearMap.ext fun z ↦ mem_ker.mp z.property
  have hi := HXLFLATAux.lTensor_ker_le_range R (ker f).subtype f g hz hg
    (by rw [Submodule.range_subtype]) he
  obtain ⟨z,hz⟩ := hi x.property
  exact ⟨z,Subtype.ext hz⟩

theorem inj : Function.Injective (into R f) := by
  obtain ⟨r,hr⟩ := HXLFLATAux.exists_proj (ker f) f (fun _ hx ↦ mem_ker.mp hx) le_rfl
  have h : r.comp (ker f).subtype = LinearMap.id := LinearMap.ext hr
  have hl (x : R ⊗[ℤ] ker f) : r.baseChange R (into R f x).val = x := by
    change r.baseChange R ((ker f).subtype.baseChange R x) = x
    rw [← LinearMap.comp_apply,← baseChange_comp,h,baseChange_id,id_apply]
  intro x y h
  exact (hl x).symm.trans ((congrArg (fun z : ker (f.baseChange R) ↦ r.baseChange R z.val) h).trans (hl y))

def tensorKer (hg : g.comp f = 0) (he : ker g ≤ range f) :
    (R ⊗[ℤ] ker f) ≃ₗ[R] ker (f.baseChange R) :=
  LinearEquiv.ofBijective _ ⟨inj R f,onto R f g hg he⟩

theorem tensorKer_natural {f' : M →ₗ[ℤ] N} {g' : N →ₗ[ℤ] P}
    (hg : g.comp f = 0) (he : ker g ≤ range f)
    (hg' : g'.comp f' = 0) (he' : ker g' ≤ range f')
    (u : M →ₗ[ℤ] M) (v : ker f →ₗ[ℤ] ker f')
    (hv : ∀ y, (v y).val = u y.val) (x : R ⊗[ℤ] ker f) :
    (tensorKer R f' g' hg' he' (v.baseChange R x)).val =
      u.baseChange R (tensorKer R f g hg he x).val := by
  change (ker f').subtype.baseChange R (v.baseChange R x) =
    u.baseChange R ((ker f).subtype.baseChange R x)
  rw [← LinearMap.comp_apply,← baseChange_comp,
    show (ker f').subtype.comp v = u.comp (ker f).subtype from LinearMap.ext hv,
    baseChange_comp]
  rfl

section
variable {V : Type} [LinearOrder V] {X : Finset (Finset V)} {p : ℤ}
  (hX : IsComplex X) (hp : dim X = p)
  (hz : Subsingleton (homology X (p-1)))

def topCycle (hp : dim X = p) :
    homology X p ≃ₗ[ℤ] ker (bd X p (p-1)) :=
  Submodule.quotEquivOfEqBot _ (HXLATFUAux.Lattice.top_boundaries_eq_bot X hp)

theorem basis (hp : dim X = p) :
    Nonempty (homology X p ≃ₗ[ℤ] (Fin (finrank ℤ (homology X p)) → ℤ)) := by
  let e := topCycle hp
  have : Module.Free ℤ (homology X p) := Module.Free.of_equiv e.symm
  have : Module.Finite ℤ (homology X p) := Module.Finite.of_surjective _ e.symm.surjective
  exact ⟨(Module.finBasis ℤ _).equivFun⟩

def top (hX : IsComplex X) (hp : dim X = p)
    (hz : Subsingleton (homology X (p-1))) :
    (R ⊗[ℤ] homology X p) ≃ₗ[R] ker ((bd X p (p-1)).baseChange R) :=
  ((topCycle hp).baseChange ℤ R _ _).trans
    (tensorKer R _ (bd X (p-1) (p-1-1))
      (LinearMap.ext fun x ↦ HXLATFUAux.Lattice.bd_squared hX (sub_add_cancel _ _).symm x)
      (by
        have h := HXLFLATAux.ker_le_range_of_subsingleton
          (bd X ((p-1)+1) (p-1)) (bd X (p-1) (p-1-1)) hz
        rwa [sub_add_cancel] at h))

include hX hp hz in
theorem dimension [Nontrivial R] :
    finrank R (ker ((bd X p (p-1)).baseChange R)) = finrank ℤ (homology X p) := by
  have : Module.Free ℤ (homology X p) := Module.Free.of_equiv (topCycle hp).symm
  rw [← (top R hX hp hz).finrank_eq,Module.finrank_baseChange]
end
set_option pp.fullNames true
end B7Change
end
end

section

noncomputable section
namespace B7Rel
open Finset F1
variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}
  {σ τ υ : Finset V} {p q m l : ℤ}

abbrev I (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) :=
  {s : faces X p // σ ⊆ s.val}

abbrev C (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) := I X σ p → ℤ

def d (X : Finset (Finset V)) (σ : Finset V) (p q : ℤ) :
    C X σ p →ₗ[ℤ] C X σ q :=
  (Matrix.of (fun (t : I X σ q) (s : I X σ p) ↦ bdMatrix X p q t.val s.val)).mulVecLin

theorem entry (z : C X σ p) (t : I X σ q) :
    d X σ p q z t = ∑ s : I X σ p, bdMatrix X p q t.val s.val * z s := rfl

def down (h : σ ⊆ τ) : I X τ p → I X σ p := fun s ↦ ⟨s.val,h.trans s.property⟩

def project (X : Finset (Finset V)) (p : ℤ) (h : σ ⊆ τ) :
    C X σ p →ₗ[ℤ] C X τ p where
  toFun z s := z (down h s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto (X : Finset (Finset V)) (p : ℤ) (h : σ ⊆ τ) :
    Function.Surjective (project X p h) := by
  intro z
  refine ⟨fun s ↦ if ht : τ ⊆ s.val.val then z ⟨s.val,ht⟩ else 0,?_⟩
  funext s
  change (if ht : τ ⊆ s.val.val then z ⟨s.val,ht⟩ else 0) = _
  exact dif_pos s.property

theorem comp (X : Finset (Finset V)) (p : ℤ) (h : σ ⊆ τ) (k : τ ⊆ υ) :
    (project X p k).comp (project X p h) = project X p (h.trans k) := rfl

theorem discarded (t : faces X q) (s : faces X p) (ht : τ ⊆ t.val) (hs : ¬τ ⊆ s.val) :
    bdMatrix X p q t s = 0 := by
  apply sum_eq_zero
  intro v _
  exact if_neg (fun e : s.val.erase v = t.val ↦ hs (ht.trans (e ▸ erase_subset v s.val)))

theorem projects (X : Finset (Finset V)) (p q : ℤ) (h : σ ⊆ τ) :
    (d X τ p q).comp (project X p h) = (project X q h).comp (d X σ p q) := by
  apply LinearMap.ext
  intro z
  funext t
  change d X τ p q (project X p h z) t = d X σ p q z (down h t)
  rw [entry,entry]
  apply Fintype.sum_of_injective (down h) (fun _ _ e ↦ Subtype.ext (congrArg (fun s : I X σ p ↦ s.val) e))
  · intro s hs
    change bdMatrix X p q t.val s.val * z s = 0
    rw [discarded _ _ t.property (fun hh ↦ hs ⟨⟨s.val,hh⟩,rfl⟩),zero_mul]
  · intro i
    rfl

def restrict (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) :
    Chains X p →ₗ[ℤ] C X σ p where
  toFun z s := z s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_bd (X : Finset (Finset V)) (σ : Finset V) (p q : ℤ) :
    (d X σ p q).comp (restrict X σ p) = (restrict X σ q).comp (bd X p q) := by
  apply LinearMap.ext
  intro z
  funext t
  change (∑ s : I X σ p, bdMatrix X p q t.val s.val * z s.val) =
    ∑ s : faces X p, bdMatrix X p q t.val s * z s
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro s hs
    rw [discarded _ _ t.property (fun hh ↦ hs ⟨⟨s,hh⟩,rfl⟩),zero_mul]
  · intro i
    rfl

theorem face (s : faces (link X σ) m) :
    s.val ∈ X ∧ Disjoint s.val σ ∧ s.val ∪ σ ∈ X :=
  mem_filter.mp (mem_filter.mp s.property).1

def append (hX : IsComplex X) (hm : p = m + σ.card) :
    faces (link X σ) m ≃ I X σ p where
  toFun s := ⟨⟨s.val ∪ σ,mem_filter.mpr ⟨(face s).2.2,by
    rw [card_union_of_disjoint (face s).2.1]
    have := (mem_filter.mp s.property).2
    omega⟩⟩,subset_union_right⟩
  invFun s := ⟨s.val.val \ σ,mem_filter.mpr ⟨mem_filter.mpr ⟨
    hX.2 _ (mem_filter.mp s.val.property).1 _ sdiff_subset,disjoint_sdiff.symm,
    by rw [sdiff_union_of_subset s.property]; exact (mem_filter.mp s.val.property).1⟩,by
    rw [card_sdiff_of_subset s.property]
    have := (mem_filter.mp s.val.property).2
    have := card_le_card s.property
    omega⟩⟩
  left_inv s := Subtype.ext (union_sdiff_cancel_right (face s).2.1)
  right_inv s := Subtype.ext (Subtype.ext (sdiff_union_of_subset s.property))

theorem theta_sq (s t : Finset V) : theta s t * theta s t = 1 := by
  rw [Chain.theta_eq_prod,← prod_mul_distrib]
  exact prod_eq_one fun _ _ ↦ Chain.sign_mul_self _ _

def pad (hX : IsComplex X) (hm : p = m + σ.card) :
    Chains (link X σ) m ≃ₗ[ℤ] C X σ p where
  toFun z t :=
    let s := (append hX hm).symm t
    theta s.val σ * z s
  invFun z s := theta s.val σ * z (append hX hm s)
  map_add' := by intro z w; funext t; exact mul_add _ _ _
  map_smul' := by intro a z; funext t; exact mul_left_comm _ _ _
  left_inv z := by
    funext s
    simp only [Equiv.symm_apply_apply,← mul_assoc,theta_sq,one_mul]
  right_inv z := by
    funext t
    simp only [Equiv.apply_symm_apply,← mul_assoc,theta_sq,one_mul]

theorem pad_apply (hX : IsComplex X) (hm : p = m + σ.card)
    (z : Chains (link X σ) m) (s : faces (link X σ) m) :
    pad hX hm z (append hX hm s) = theta s.val σ * z s := by
  change theta ((append hX hm).symm _).val σ * z _ = _
  rw [Equiv.symm_apply_apply]

theorem erase_join {s t : Finset V} {v : V}
    (hs : Disjoint s σ) (ht : Disjoint t σ) (hv : v ∈ s) :
    (s ∪ σ).erase v = t ∪ σ ↔ s.erase v = t := by
  have hn := disjoint_left.mp hs hv
  rw [erase_union_distrib,erase_eq_of_notMem hn]
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
  have he := congrArg (fun u ↦ u \ σ) h
  simpa only [union_sdiff_cancel_right ht,
    union_sdiff_cancel_right (disjoint_of_subset_left (erase_subset _ _) hs)] using he

theorem coef (hX : IsComplex X) (hm : p = m + σ.card) (hl : q = l + σ.card)
    (s : faces (link X σ) m) (t : faces (link X σ) l) :
    bdMatrix X p q (append hX hl t).val (append hX hm s).val * theta s.val σ =
    theta t.val σ * bdMatrix (link X σ) m l t s := by
  change (∑ v ∈ s.val ∪ σ, if (s.val ∪ σ).erase v = t.val ∪ σ then
    F1.sign (s.val ∪ σ) v else 0) * _ =
    _ * (∑ v ∈ s.val, if s.val.erase v = t.val then F1.sign s.val v else 0)
  rw [sum_union (face s).2.1,sum_eq_zero (s := σ) (by
    intro v hv
    exact if_neg (fun h : (s.val ∪ σ).erase v = t.val ∪ σ ↦
      notMem_erase v (s.val ∪ σ) (h.symm ▸ mem_union_right t.val hv))),
    add_zero,sum_mul,mul_sum]
  apply sum_congr rfl
  intro v hv
  simp only [erase_join (face s).2.1 (face t).2.1 hv]
  by_cases he : s.val.erase v = t.val
  · rw [if_pos he,if_pos he,Chain.sign_union _ _ _ (face s).2.1,← he]
    have hh := Chain.theta_insert_left (s.val.erase v) σ v (notMem_erase _ _)
    rw [insert_erase hv] at hh
    rw [hh]
    calc
      _ = F1.sign s.val v * (F1.sign σ v * F1.sign σ v) * theta (s.val.erase v) σ := by ring
      _ = _ := by rw [Chain.sign_mul_self,mul_one,mul_comm]
  · rw [if_neg he,if_neg he,zero_mul,mul_zero]

theorem shift (hX : IsComplex X) (hm : p = m + σ.card) (hl : q = l + σ.card) :
    (d X σ p q).comp (pad hX hm).toLinearMap =
    (pad hX hl).toLinearMap.comp (bd (link X σ) m l) := by
  apply LinearMap.ext
  intro z
  funext r
  obtain ⟨t,rfl⟩ := (append hX hl).surjective r
  change d X σ p q (pad hX hm z) _ = pad hX hl (bd (link X σ) m l z) _
  rw [pad_apply,entry]
  change _ = theta t.val σ * ∑ s : faces (link X σ) m, bdMatrix (link X σ) m l t s * z s
  rw [mul_sum]
  symm
  apply Fintype.sum_equiv (append hX hm)
  intro i
  rw [pad_apply,← mul_assoc,← mul_assoc,coef]

set_option pp.fullNames true
end B7Rel
end
end

section

noncomputable section
open Module LinearMap F1
open scoped TensorProduct
namespace B7Rel

section Transport
variable {R L M N P : Type} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {f : L →ₗ[R] M} {g : N →ₗ[R] P} {a : L →ₗ[R] N} {b : M →ₗ[R] P}

def kerMap (h : g.comp a = b.comp f) : ker f →ₗ[R] ker g :=
  a.restrict fun x hx ↦ mem_ker.mpr (by
    rw [← LinearMap.comp_apply,h,LinearMap.comp_apply,mem_ker.mp hx,map_zero])

def kerIso {a : L ≃ₗ[R] N} {b : M ≃ₗ[R] P}
    (h : g.comp a.toLinearMap = b.toLinearMap.comp f) : ker f ≃ₗ[R] ker g :=
  LinearEquiv.ofBijective (kerMap h) (by
    constructor
    · exact fun x y e ↦ Subtype.ext (a.injective (congrArg Subtype.val e))
    · intro y
      obtain ⟨x,hx⟩ := a.surjective y.val
      refine ⟨⟨x,mem_ker.mpr (b.injective ?_)⟩,Subtype.ext hx⟩
      change (b.toLinearMap.comp f) x = b 0
      rw [← h,LinearMap.comp_apply,LinearEquiv.coe_coe,hx,mem_ker.mp y.property,map_zero])

end Transport

variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}
  {σ τ υ : Finset V} {p m : ℤ} (R : Type) [CommRing R]

abbrev Top (R : Type) [CommRing R] (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) :=
  ker ((d X σ p (p-1)).baseChange R)

def arrow (X : Finset (Finset V)) (p : ℤ) (h : σ ⊆ τ) :
    Top R X σ p →ₗ[R] Top R X τ p :=
  kerMap (a := (project X p h).baseChange R) (b := (project X (p-1) h).baseChange R) (by
    rw [← baseChange_comp,← baseChange_comp,projects])

theorem arrow_apply (h : σ ⊆ τ) (z : Top R X σ p) :
    (arrow R X p h z).val = (project X p h).baseChange R z.val := rfl

theorem arrow_id (X : Finset (Finset V)) (p : ℤ) (σ : Finset V) :
    arrow R X p (Finset.Subset.refl σ) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [arrow_apply, show project X p (Finset.Subset.refl σ) = LinearMap.id from rfl,
    baseChange_id,id_apply,id_apply]

theorem arrow_comp (X : Finset (Finset V)) (p : ℤ) (h : σ ⊆ τ) (k : τ ⊆ υ) :
    (arrow R X p k).comp (arrow R X p h) = arrow R X p (h.trans k) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [LinearMap.comp_apply,arrow_apply,arrow_apply,arrow_apply,
    ← LinearMap.comp_apply,← baseChange_comp,B7Rel.comp]

theorem higher (hp : dim X ≤ p) (σ : Finset V) :
    Subsingleton (R ⊗[ℤ] C X σ (p+1)) := by
  have : IsEmpty (I X σ (p+1)) := by
    refine ⟨fun s ↦ ?_⟩
    obtain ⟨hx,hc⟩ := Finset.mem_filter.mp s.val.property
    have : s.val.val.card ≤ X.sup Finset.card := Finset.le_sup hx
    unfold F1.dim at hp
    omega
  infer_instance

def linkIso (hX : IsComplex X) (hm : p = m + σ.card) :
    ker ((bd (link X σ) m (m-1)).baseChange R) ≃ₗ[R] Top R X σ p :=
  kerIso (a := (pad hX hm).baseChange ℤ R _ _)
    (b := (pad hX (show p-1 = m-1 + σ.card by omega)).baseChange ℤ R _ _) (by
    rw [LinearEquiv.coe_baseChange,LinearEquiv.coe_baseChange,
      ← baseChange_comp,← baseChange_comp,shift])

variable (hX : IsComplex X) (hL : IsComplex (link X σ))
  (hd : dim (link X σ) = p-σ.card)
  (hz : Subsingleton (homology (link X σ) (p-σ.card-1)))

def extension (hX : IsComplex X) (hL : IsComplex (link X σ))
    (hd : dim (link X σ) = p-σ.card)
    (hz : Subsingleton (homology (link X σ) (p-σ.card-1))) :
    (R ⊗[ℤ] homology (link X σ) (p-σ.card)) ≃ₗ[R] Top R X σ p :=
  (B7Change.top R hL hd hz).trans (linkIso R hX (sub_add_cancel p _).symm)

include hX hL hd hz in
theorem rank [Nontrivial R] :
    finrank R (Top R X σ p) = finrank ℤ (homology (link X σ) (p-σ.card)) := by
  rw [← (linkIso R hX (show p = p-σ.card + σ.card by omega)).finrank_eq]
  exact B7Change.dimension R hL hd hz

set_option pp.fullNames true
end B7Rel
end
end

section
attribute [-instance] Nat.fact_prime_two

noncomputable section
open Module
namespace B7Tate
abbrev k := ZMod 2
variable {M N P : Type} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

structure Action (M : Type) [AddCommGroup M] [Module k M] where
  g : End k M
  inv : ∀ x, g (g x) = x

def norm (a : Action M) : End k M := 1 + a.g

theorem double (x : M) : x+x=0 := by
  have h : (1:k)+1=0 := by decide
  simpa only [add_smul,one_smul,zero_smul] using congrArg (fun c : k ↦ c • x) h

theorem norm_apply (a : Action M) (x : M) : norm a x = x+a.g x := rfl

theorem fixed (a : Action M) (x : M) : x ∈ LinearMap.ker (norm a) ↔ a.g x = x := by
  rw [LinearMap.mem_ker,norm_apply]
  exact ⟨fun h ↦ add_left_cancel (h.trans (double x).symm),fun h ↦ by rw [h,double]⟩

theorem contained (a : Action M) : LinearMap.range (norm a) ≤ LinearMap.ker (norm a) := by
  rintro _ ⟨x,rfl⟩
  rw [fixed,norm_apply,map_add,a.inv,add_comm]

abbrev images (a : Action M) :=
  (LinearMap.range (norm a)).comap (LinearMap.ker (norm a)).subtype

abbrev Value (a : Action M) := (LinearMap.ker (norm a)) ⧸ images a

def cls (a : Action M) (x : LinearMap.ker (norm a)) : Value a := (images a).mkQ x

def respects (a : Action M) (b : Action N) (f : M →ₗ[k] N) :=
  ∀ x, f (a.g x) = b.g (f x)

variable {a : Action M} {b : Action N} {c : Action P}
  {f : M →ₗ[k] N} {u : N →ₗ[k] P}

theorem sends_norm (h : respects a b f) (x : M) : f (norm a x) = norm b (f x) := by
  rw [norm_apply,norm_apply,map_add,h]

def onFixed (h : respects a b f) : LinearMap.ker (norm a) →ₗ[k] LinearMap.ker (norm b) :=
  f.restrict (fun x hx ↦ (fixed b _).mpr ((h x).symm.trans
    (congrArg f ((fixed a x).mp hx))))

def map (h : respects a b f) : Value a →ₗ[k] Value b :=
  (images a).mapQ (images b) (onFixed h) (by
    intro x hx
    change x.val ∈ LinearMap.range (norm a) at hx
    obtain ⟨y,hy⟩ := hx
    change f x.val ∈ LinearMap.range (norm b)
    exact ⟨f y,by rw [← sends_norm h,hy]⟩)

theorem map_cls (h : respects a b f) (x : LinearMap.ker (norm a)) :
    map h (cls a x) = cls b (onFixed h x) := rfl

theorem identity (a : Action M) :
    map (show respects a a LinearMap.id from fun _ ↦ rfl) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (images a).mkQ_surjective x
  rfl

theorem compose (h : respects a b f) (h' : respects b c u) :
    (map h').comp (map h) =
      map (show respects a c (u.comp f) from fun x ↦
        (congrArg u (h x)).trans (h' (f x))) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (images a).mkQ_surjective x
  rfl

theorem natural (h : respects a b f) {s : End k M} {t : End k N}
    (hs : respects a a s) (ht : respects b b t) (hf : ∀ x, f (s x) = t (f x)) :
    (map h).comp (map hs) = (map ht).comp (map h) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (images a).mkQ_surjective x
  exact congrArg (cls b) (show onFixed h (onFixed hs y) = onFixed ht (onFixed h y)
    from Subtype.ext (hf y.val))

def swap (M : Type) [AddCommGroup M] [Module k M] : Action (M × M) where
  g := (LinearEquiv.prodComm k M M).toLinearMap
  inv _ := rfl

theorem freePair (M : Type) [AddCommGroup M] [Module k M] :
    Subsingleton (Value (swap M)) := by
  have hz (x : Value (swap M)) : x = 0 := by
    obtain ⟨y,rfl⟩ := (images (swap M)).mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change y.val ∈ LinearMap.range (norm (swap M))
    have he := (fixed (swap M) y.val).mp y.property
    have hy : y.val.1 = y.val.2 := congrArg Prod.snd he
    refine ⟨(y.val.1,0),?_⟩
    change (y.val.1,0) + ((0:M),y.val.1) = y.val
    exact Prod.ext (add_zero _) ((zero_add _).trans hy)
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

set_option pp.fullNames true
end B7Tate
end
end

section

noncomputable section
open Finset F1 B7Rel B7Tate TensorProduct
open scoped TensorProduct
namespace B7Rows
variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}
  {σ τ : Finset V} {p : ℤ}

def reduce (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) :
    (k ⊗[ℤ] C X σ p) ≃ₗ[k] (I X σ p → k) := piScalarRight ℤ k k _

theorem pure (r : k) (x : C X σ p) (s : I X σ p) :
    reduce X σ p (r ⊗ₜ[ℤ] x) s = (x s : k) * r := by
  rw [reduce,piScalarRight_apply,piScalarRightHom_tmul]
  exact zsmul_eq_mul _ _

theorem sign (s : Finset V) (a : V) : (F1.sign s a : k) = 1 := by
  simp only [F1.sign,Int.cast_pow,Int.cast_neg,Int.cast_one,
    show -(1:k) = 1 by decide,one_pow]

theorem unsigned (t : I X σ (p-1)) (s : I X σ p) :
    (bdMatrix X p (p-1) t.val s.val : k) =
      if t.val.val ⊆ s.val.val then 1 else 0 := by
  change ((∑ a ∈ s.val.val, if s.val.val.erase a = t.val.val then
    F1.sign s.val.val a else 0 : ℤ) : k) = _
  by_cases h : t.val.val ⊆ s.val.val
  · have hs := (mem_filter.mp s.val.property).2
    have ht := (mem_filter.mp t.val.property).2
    obtain ⟨a,ha,he⟩ := exists_eq_insert_iff.mpr ⟨h,by omega⟩
    have hm : a ∈ s.val.val := he ▸ mem_insert_self _ _
    have hd : s.val.val.erase a = t.val.val := by simp [← he,ha]
    rw [ite_eq_left h,sum_eq_single_of_mem a hm,ite_eq_left hd,sign]
    intro b _ hn
    apply ite_eq_right
    intro e
    apply ha
    rw [← e]
    exact mem_erase.mpr ⟨Ne.symm hn,hm⟩
  · rw [ite_eq_right h,sum_eq_zero (by
      intro b _
      apply ite_eq_right
      intro e
      apply h
      rw [← e]
      exact erase_subset b s.val.val),Int.cast_zero]

def row (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) :
    (I X σ p → k) →ₗ[k] (I X σ (p-1) → k) :=
  (Matrix.of fun (t : I X σ (p-1)) (s : I X σ p) ↦
    if t.val.val ⊆ s.val.val then (1:k) else 0).mulVecLin

theorem test (x : I X σ p → k) :
    x ∈ LinearMap.ker (row X σ p) ↔ ∀ t : I X σ (p-1),
      ∑ s : I X σ p, (if t.val.val ⊆ s.val.val then x s else 0) = 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  apply forall_congr'
  intro t
  change (∑ s : I X σ p, (if t.val.val ⊆ s.val.val then (1:k) else 0) * x s) = 0 ↔ _
  simp only [ite_mul,one_mul,zero_mul]

theorem square (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) :
    (row X σ p).comp (reduce X σ p).toLinearMap =
    (reduce X σ (p-1)).toLinearMap.comp ((d X σ p (p-1)).baseChange k) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul r z =>
    funext t
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.baseChange_tmul,pure,entry]
    change (∑ s : I X σ p, (if t.val.val ⊆ s.val.val then (1:k) else 0) *
      reduce X σ p (r ⊗ₜ[ℤ] z) s) = _
    simp only [pure,Int.cast_sum,Int.cast_mul,unsigned,sum_mul,mul_assoc]

def equiv (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) :
    Top k X σ p ≃ₗ[k] LinearMap.ker (row X σ p) :=
  kerIso (square X σ p)

theorem apply (x : Top k X σ p) : (equiv X σ p x).val = reduce X σ p x.val := rfl

theorem projection (h : σ ⊆ τ) (x : Top k X σ p) (s : I X τ p) :
    (equiv X τ p (arrow k X p h x)).val s = (equiv X σ p x).val (down h s) := by
  rw [apply,arrow_apply,apply]
  generalize x.val = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul r x => rw [LinearMap.baseChange_tmul,pure,pure]; rfl

set_option pp.fullNames true
end B7Rows
end
end

section

noncomputable section
open Finset F1 B7Rel B7Tate
namespace B7End
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
abbrev Face (T : Finset (Finset V)) := {s // s ∈ T}
abbrev Index (T : Finset (Finset V)) (a : Face T) := I T a.val (dim T)
abbrev H (T : Finset (Finset V)) (a : Face T) := Top k T a.val (dim T)

abbrev facet {a : Face T} (i : Index T a) : Face T :=
  ⟨i.val.val,(mem_filter.mp i.val.property).1⟩

abbrev only {a : Face T} (i : Index T a) : Index T (facet i) :=
  ⟨i.val,Subset.rfl⟩

theorem single {a : Face T} (i : Index T a) (j : Index T (facet i)) : j = only i := by
  apply Subtype.ext
  apply Subtype.ext
  have h : i.val.val ⊆ j.val.val := j.property
  have hi := (mem_filter.mp i.val.property).2
  have hj := (mem_filter.mp j.val.property).2
  exact (eq_of_subset_of_card_le h (by omega)).symm

def array (a : Face T) : H T a →ₗ[k] (Index T a → k) :=
  (LinearMap.ker (B7Rows.row T a.val (dim T))).subtype.comp
    (B7Rows.equiv T a.val (dim T)).toLinearMap

theorem ext {a : Face T} {x y : H T a} (h : ∀ i, array a x i = array a y i) :
    x = y := (B7Rows.equiv _ _ _).injective (Subtype.ext (funext h))

theorem quotient {a b : Face T} (h : a.val ⊆ b.val) (x : H T a) (i : Index T b) :
    array b (arrow k T (dim T) h x) i = array a x (down h i) :=
  B7Rows.projection h x i

theorem detection {a : Face T} (i : Index T a) (x : H T (facet i)) :
    array (facet i) x (only i) = 0 ↔ x = 0 := by
  constructor
  · intro hx
    apply ext
    intro j
    rw [single i j,hx,map_zero]
    rfl
  · intro hx
    rw [hx,map_zero]
    rfl

theorem bit {b c : k} (h : b = 0 ↔ c = 0) : b = c := by
  have hh : ∀ x y : k, (x = 0 ↔ y = 0) → x = y := by decide
  exact hh b c h

variable {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

structure Data (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)] where
  move : ∀ {a b : Face T}, a.val ⊆ b.val → M a →ₗ[k] M b
  same : ∀ (a : Face T) (z : M a), move (Subset.refl a.val) z = z
  trans : ∀ {a b c : Face T} (h : a.val ⊆ b.val) (j : b.val ⊆ c.val) (z : M a),
    move j (move h z) = move (h.trans j) z
  size : ∀ a, Nonempty (M a ≃ₗ[k] H T a)

variable (D : Data M)
abbrev Family (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)] :=
  ∀ a, M a ≃ₗ[k] H T a
def Natural (e : Family M) : Prop :=
  ∀ {a b : Face T} (h : a.val ⊆ b.val) (x : M a),
    e b (D.move h x) = arrow k T (dim T) h (e a x)

def readings (a : Face T) : M a →ₗ[k] (Index T a → k) :=
  LinearMap.pi fun i ↦
    (LinearMap.proj (only i)).comp ((array (facet i)).comp
      (((D.size (facet i)).some.toLinearMap).comp (D.move i.property)))

theorem zero_iff {a : Face T} (x : M a) (i : Index T a) :
    readings D a x i = 0 ↔ D.move (b := facet i) i.property x = 0 := by
  change array (facet i) ((D.size (facet i)).some (D.move i.property x)) (only i) = 0 ↔ _
  rw [detection,map_eq_zero_iff _ (D.size (facet i)).some.injective]

theorem restrict_readings {a b : Face T} (h : a.val ⊆ b.val) (x : M a) (i : Index T b) :
    readings D b (D.move h x) i = readings D a x (down h i) := by
  apply bit
  rw [zero_iff,zero_iff,D.trans]
  exact Iff.rfl

theorem forced {e : Family M} (he : Natural D e) (a : Face T) (x : M a) (i : Index T a) :
    array a (e a x) i = readings D a x i := by
  apply bit
  rw [zero_iff]
  have h := he (b := facet i) i.property x
  rw [← map_eq_zero_iff (e (facet i)) (e (facet i)).injective,h,
    ← detection i,quotient]
  exact Iff.rfl

theorem unique {e f : Family M} (he : Natural D e) (hf : Natural D f) : e = f := by
  funext a
  apply LinearEquiv.ext
  intro x
  apply ext
  intro i
  rw [forced D he,forced D hf]

structure Tests : Prop where
  separate : ∀ (a : Face T) (x : M a), (∀ i : Index T a, D.move (b := facet i) i.property x = 0) → x = 0
  rows : ∀ (a : Face T) (x : M a) (t : I T a.val (dim T - 1)),
    ∑ i : Index T a, (if t.val.val ⊆ i.val.val then readings D a x i else 0) = 0

theorem necessary {e : Family M} (he : Natural D e) : Tests D := by
  constructor
  · intro a x hx
    apply (e a).injective
    rw [map_zero]
    apply ext
    intro i
    rw [forced D he,map_zero]
    exact (zero_iff D x i).mpr (hx i)
  · intro a x t
    have h := (B7Rows.test _).mp ((B7Rows.equiv T a.val (dim T)) (e a x)).property t
    have hh : (B7Rows.equiv T a.val (dim T) (e a x)).val = readings D a x :=
      funext (forced D he a x)
    rw [hh] at h
    exact h

def into (h : Tests D) (a : Face T) : M a →ₗ[k] H T a :=
  (B7Rows.equiv T a.val (dim T)).symm.toLinearMap.comp
    ((readings D a).codRestrict (LinearMap.ker (B7Rows.row T a.val (dim T)))
      fun x ↦ (B7Rows.test _).mpr (h.rows a x))

theorem into_array (h : Tests D) (a : Face T) (x : M a) :
    array a (into D h a x) = readings D a x := by
  simp [array,into]

theorem bijective (h : Tests D) (a : Face T) : Function.Bijective (into D h a) := by
  have hi : Function.Injective (into D h a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply h.separate a x
    intro i
    rw [← zero_iff,← into_array D h,hx,map_zero]
    rfl
  let e := (D.size a).some
  have : Finite (H T a) := Finite.of_injective (array a)
    (fun _ _ hy ↦ ext (congrFun hy))
  have hsur := (Finite.injective_iff_bijective.mp
    (hi.comp e.symm.injective : Function.Injective ((into D h a) ∘ e.symm))).2
  refine ⟨hi,fun y ↦ ?_⟩
  obtain ⟨z,hz⟩ := hsur y
  exact ⟨e.symm z,hz⟩

def assemble (h : Tests D) : Family M :=
  fun a ↦ LinearEquiv.ofBijective _ (bijective D h a)

theorem commutes (h : Tests D) : Natural D (assemble D h) := by
  intro a b j x
  change into D h b (D.move j x) = arrow k T (dim T) j (into D h a x)
  apply ext
  intro i
  rw [quotient,into_array,into_array,restrict_readings]

theorem criterion : (∃ e : Family M, Natural D e) ↔ Tests D :=
  ⟨fun ⟨_,he⟩ ↦ necessary D he, fun h ↦ ⟨assemble D h,commutes D h⟩⟩

set_option pp.fullNames true
end B7End
end
end

section

noncomputable section
open Finset F1 B7Rel B7Tate
namespace B7End
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}

structure Rename (T : Finset (Finset V)) where
  f : Face T → Face T
  le : ∀ {a b : Face T}, (f a).val ⊆ (f b).val ↔ a.val ⊆ b.val
  size : ∀ a, (f a).val.card = a.val.card

variable (r : Rename T)

theorem Rename.bijective : Function.Bijective r.f := by
  apply Finite.injective_iff_bijective.mp
  intro a b h
  apply Subtype.ext
  exact Subset.antisymm (r.le.mp (by rw [h])) (r.le.mp (by rw [h]))

def relabel (a : Face T) (p : ℤ) : I T a.val p ≃ I T (r.f a).val p := by
  let j : I T a.val p → Face T := fun i ↦ ⟨i.val.val, (mem_filter.mp i.val.property).1⟩
  let f : I T a.val p → I T (r.f a).val p := fun i ↦
    ⟨⟨(r.f (j i)).val,mem_filter.mpr ⟨(r.f (j i)).property,by
      rw [r.size]; exact (mem_filter.mp i.val.property).2⟩⟩, r.le.mpr i.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro i u e
    have h : r.f (j i) = r.f (j u) := Subtype.ext
      (congrArg (fun y : I T (r.f a).val p ↦ y.val.val) e)
    exact Subtype.ext (Subtype.ext (congrArg (fun y : Face T ↦ y.val) (r.bijective.1 h)))
  · intro i
    obtain ⟨s,hs⟩ := r.bijective.2 ⟨i.val.val,(mem_filter.mp i.val.property).1⟩
    have h : (r.f s).val = i.val.val := congrArg Subtype.val hs
    refine ⟨⟨⟨s.val,mem_filter.mpr ⟨s.property,?_⟩⟩,r.le.mp ?_⟩,Subtype.ext (Subtype.ext h)⟩
    · rw [← r.size s,h]
      exact (mem_filter.mp i.val.property).2
    · rw [h]; exact i.property

theorem relabel_le {a : Face T} {p q : ℤ} (i : I T a.val p) (j : I T a.val q) :
    (relabel r a p i).val.val ⊆ (relabel r a q j).val.val ↔ i.val.val ⊆ j.val.val :=
  r.le (a := ⟨i.val.val,(mem_filter.mp i.val.property).1⟩)
    (b := ⟨j.val.val,(mem_filter.mp j.val.property).1⟩)

theorem transfer {a : Face T} {p : ℤ} {x : I T a.val p → k} {y : I T (r.f a).val p → k}
    (h : ∀ i, y (relabel r a p i) = x i) :
    y ∈ LinearMap.ker (B7Rows.row T (r.f a).val p) ↔
      x ∈ LinearMap.ker (B7Rows.row T a.val p) := by
  rw [B7Rows.test,B7Rows.test,(relabel r a (p-1)).surjective.forall]
  apply forall_congr'
  intro t
  rw [← (relabel r a p).sum_comp]
  simp only [relabel_le,h]

def renameRows (a : Face T) (p : ℤ) :
    LinearMap.ker (B7Rows.row T a.val p) ≃ₗ[k]
    LinearMap.ker (B7Rows.row T (r.f a).val p) where
  toFun x := ⟨fun i ↦ x.val ((relabel r a p).symm i),
    (transfer r (a := a) (p := p) (x := x.val) (fun i ↦ by simp)).mpr x.property⟩
  invFun y := ⟨fun i ↦ y.val (relabel r a p i),
    (transfer r (a := a) (p := p) (y := y.val) (fun _ ↦ rfl)).mp y.property⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv y := by apply Subtype.ext; funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def renameTop (a : Face T) : H T a ≃ₗ[k] H T (r.f a) :=
  (B7Rows.equiv _ _ _).trans ((renameRows r a _).trans (B7Rows.equiv _ _ _).symm)

theorem rename_apply (a : Face T) (x : H T a) (i : Index T a) :
    array (r.f a) (renameTop r a x) (relabel r a (dim T) i) = array a x i := by
  simp [array,renameTop,renameRows]

variable {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M)

structure Symmetry (D : Data M) (r : Rename T) where
  iso : ∀ a, M a ≃ₗ[k] M (r.f a)
  comm : ∀ {a b : Face T} (h : a.val ⊆ b.val) (x : M a),
    iso b (D.move h x) = D.move (r.le.mpr h) (iso a x)

theorem symmetry (u : Symmetry D r) (a : Face T) (x : M a) (i : Index T a) :
    readings D (r.f a) (u.iso a x) (relabel r a (dim T) i) = readings D a x i := by
  apply bit
  rw [zero_iff,zero_iff]
  change D.move (r.le.mpr (show a.val ⊆ (facet i).val from i.property)) (u.iso a x) = 0 ↔ _
  rw [← u.comm (b := facet i),map_eq_zero_iff _ (u.iso (facet i)).injective]

theorem equivariant {e : Family M} (he : Natural D e)
    (u : Symmetry D r) (a : Face T) (x : M a) :
    e (r.f a) (u.iso a x) = renameTop r a (e a x) := by
  apply ext
  intro j
  obtain ⟨i,rfl⟩ := (relabel r a (dim T)).surjective j
  rw [rename_apply,forced D he,forced D he,symmetry r D u]

set_option pp.fullNames true
end B7End
end
end

section

open Finset LCTRO Classical
open HXLTJAux (mem_atomsT mem_KT)
open LFR2A1 (costar)
noncomputable section
namespace B7Relative

section Orbits
variable {V : Type} [Fintype V] {X : Finset (Finset V)} {g : Equiv.Perm V}
  {A C : Finset (Finset V)}

omit [Fintype V] in
theorem union_mono (h : A ⊆ C) : U A ⊆ U C := by
  intro x hx
  obtain ⟨O,hO,hxO⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨O,h hO,hxO⟩

theorem orbit_faces (hX : IsCx X) : IsCx (K X g) := by
  intro B hB T hT
  obtain ⟨h1,h2⟩ := mem_KT.mp hB
  exact mem_KT.mpr ⟨hT.trans h1, hX _ h2 _ (union_mono hT)⟩

theorem orbit_of_member (hA : A ∈ K X g) {x : V} (hx : x ∈ U A) : orbit g x ∈ A := by
  obtain ⟨O,hO,hxO⟩ := mem_biUnion.mp hx
  obtain ⟨⟨y,rfl⟩,_⟩ := mem_atomsT.mp ((mem_KT.mp hA).1 hO)
  have hxy : g.SameCycle y x := (mem_filter.mp hxO).2
  have he : orbit g x = orbit g y := by
    ext z
    simp only [orbit, mem_filter, mem_univ, true_and]
    exact ⟨hxy.trans, hxy.symm.trans⟩
  rwa [he]

theorem union_reflects (hA : A ∈ K X g) (hC : C ∈ K X g) : U A ⊆ U C ↔ A ⊆ C := by
  refine ⟨?_, union_mono⟩
  intro h O hO
  obtain ⟨⟨x,rfl⟩,_⟩ := mem_atomsT.mp ((mem_KT.mp hA).1 hO)
  exact orbit_of_member hC (h (mem_biUnion.mpr ⟨_, hO,
    mem_filter.mpr ⟨mem_univ x, Equiv.Perm.SameCycle.rfl⟩⟩))

theorem union_stable (hA : A ∈ K X g) : (U A).map g.toEmbedding = U A := by
  have hsub : (U A).map g.toEmbedding ⊆ U A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_biUnion.mpr ⟨_, orbit_of_member hA hy, mem_filter.mpr
      ⟨mem_univ _, Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl⟩⟩
  exact eq_of_subset_of_card_le hsub (by rw [card_map])

omit [Fintype V] in
theorem member_subset_union {O : Finset V} (h : O ∈ A) : O ⊆ U A :=
  fun _ hx ↦ mem_biUnion.mpr ⟨O,h,hx⟩

variable [LinearOrder V]

omit [Fintype V] in
theorem costar_closed (hX : IsCx X) (s : Finset V) : IsCx (costar X s) := by
  intro a ha b hb
  obtain ⟨ha,hn⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hX _ ha _ hb, fun h ↦ hn (h.trans hb)⟩

theorem costar_stable (hA : A ∈ K X g) (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X) :
    ∀ s ∈ costar X (U A), s.map g.toEmbedding ∈ costar X (U A) := by
  intro s hs
  obtain ⟨hs,hn⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨hg _ hs, fun h ↦ hn ?_⟩
  exact (map_subset_map (f := g.toEmbedding)).mp (by rw [union_stable hA]; exact h)

/-- The orbit construction commutes with deleting all cofaces of a mark. -/
theorem orbit_costar (hA : A ∈ K X g) :
    K (costar X (U A)) g = (K X g).filter fun C ↦ ¬ A ⊆ C := by
  ext C
  rw [mem_KT, mem_filter]
  constructor
  · rintro ⟨hC,hU⟩
    obtain ⟨hUX,hnot⟩ := mem_filter.mp hU
    refine ⟨mem_KT.mpr ⟨?_,hUX⟩,fun h ↦ hnot (union_mono h)⟩
    intro O hO
    obtain ⟨hex,hmem⟩ := mem_atomsT.mp (hC hO)
    exact mem_atomsT.mpr ⟨hex,(mem_filter.mp hmem).1⟩
  · rintro ⟨hC,hn⟩
    have hnot := mt (union_reflects hA hC).mp hn
    obtain ⟨hs,hU⟩ := mem_KT.mp hC
    refine ⟨?_,mem_filter.mpr ⟨hU,hnot⟩⟩
    intro O hO
    obtain ⟨hex,hmem⟩ := mem_atomsT.mp (hs hO)
    refine mem_atomsT.mpr ⟨hex,mem_filter.mpr ⟨hmem, fun h ↦ hnot ?_⟩⟩
    exact h.trans (member_subset_union hO)

theorem relative_euler (hA : A ∈ K X g) :
    rchiK X g - rchiK (costar X (U A)) g =
      ∑ C ∈ K X g with A ⊆ C, -((-1 : ℚ) ^ C.card) := by
  rw [rchiK, rchiK, orbit_costar hA, sub_eq_iff_eq_add]
  exact (sum_filter_add_sum_filter_not (K X g) (fun C ↦ A ⊆ C)
    (fun C ↦ -((-1 : ℚ) ^ C.card))).symm

end Orbits

section Traces
variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}
  {g : Equiv.Perm V} {A : Finset (Finset V)}

def Induces (X : Finset (Finset V)) (g : Equiv.Perm V)
    (u : (k : ℕ) → Module.End ℚ (H V X k)) : Prop :=
  ∀ k (z z' : Z V X k), (z' : Fc V X k → ℚ) = gC X g k z →
    u k (hcls V X k z) = hcls V X k z'

def supertrace (X : Finset (Finset V)) (u : (k : ℕ) → Module.End ℚ (H V X k)) : ℚ :=
  ∑ k ∈ range (Fintype.card V + 1), (-1 : ℚ) ^ (k+1) * LinearMap.trace ℚ _ (u k)

theorem relative_hopf (hX : IsCx X) (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X)
    (hA : A ∈ K X g) {u : (k : ℕ) → Module.End ℚ (H V X k)}
    {v : (k : ℕ) → Module.End ℚ (H V (costar X (U A)) k)}
    (hu : Induces X g u) (hv : Induces (costar X (U A)) g v) :
    supertrace X u - supertrace (costar X (U A)) v =
      ∑ C ∈ K X g with A ⊆ C, -((-1 : ℚ) ^ C.card) := by
  have h1 : supertrace X u = rchiK X g := (unitProof_TRO V X g hX hg).2 u hu
  have h2 : supertrace (costar X (U A)) v = rchiK (costar X (U A)) g :=
    (unitProof_TRO V _ g (costar_closed hX _) (costar_stable hA hg)).2 v hv
  rw [h1, h2, relative_euler hA]

end Traces

set_option pp.fullNames true
end B7Relative
end
end

section

noncomputable section
open Finset F1 F16 F18 LTJ HXLTJAux B7End
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1000000
namespace B7Geo
variable {Q : CoxFactor} {F : Refl} {w u : Q.G} {g : Equiv.Perm (Vt Q)}
  (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hu : u*w = w*u)

abbrev T (Q : CoxFactor) (F : Refl) (w : Q.G) := Kfw Q.cs Q.chi F w
abbrev Orb (Q : CoxFactor) (F : Refl) (w : Q.G) := Face (T Q F w)

include hg in
theorem lifts (a : Orb Q F w) :
    ∃ A, A ∈ LCTRO.K (Xc Q) g ∧ A.map (psi0 Q) = a.val := by
  have h : a.val ∈ Kfw Q.cs Q.chi F w := a.property
  rw [kfw_eq_map Q F w g hg] at h
  exact mem_map.mp h

def lift (a : Orb Q F w) := (lifts hg a).choose
theorem member (a : Orb Q F w) : lift hg a ∈ LCTRO.K (Xc Q) g := (lifts hg a).choose_spec.1
theorem image (a : Orb Q F w) : (lift hg a).map (psi0 Q) = a.val := (lifts hg a).choose_spec.2

theorem mono {a b : Orb Q F w} : lift hg a ⊆ lift hg b ↔ a.val ⊆ b.val := by
  rw [← map_subset_map (f := psi0 Q),image,image]

def mark (a : Orb Q F w) : Face (Xc Q) :=
  ⟨LCTRO.U (lift hg a),(mem_KT.mp (member hg a)).2⟩

theorem order {a b : Orb Q F w} : (mark hg a).val ⊆ (mark hg b).val ↔ a.val ⊆ b.val :=
  (B7Relative.union_reflects (member hg a) (member hg b)).trans (mono hg)

def rel (f : Equiv.Perm (Vt Q)) (h : ∀ s ∈ Xc Q, s.map f.toEmbedding ∈ Xc Q) :
    Rename (Xc Q) where
  f s := ⟨s.val.map f.toEmbedding,h _ s.property⟩
  le := map_subset_map
  size _ := card_map _

def generator := rel g (xc_map Q F w g hg)

theorem stable (a : Orb Q F w) : (generator hg).f (mark hg a) = mark hg a :=
  Subtype.ext (B7Relative.union_stable (member hg a))

def vertex (Q : CoxFactor) (u : Q.G) : Equiv.Perm (Vt Q) := by
  let f : Vt Q → Vt Q := fun v ↦ ⟨act Q.cs u v.val,F52.Shared.act_mem_verts Q u v.property⟩
  have hi : Function.Injective f := by
    intro v z h
    apply Subtype.ext
    exact (F52.Shared.act_isSimpAut Q u).1.injOn (mem_coe.mpr v.property)
      (mem_coe.mpr z.property) (congrArg (fun x : Vt Q ↦ x.val) h)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)

theorem vertex_apply (u : Q.G) (v : Vt Q) :
    (vertex Q u v).val = act Q.cs u v.val := rfl

theorem preserves (u : Q.G) : ∀ s ∈ Xc Q, s.map (vertex Q u).toEmbedding ∈ Xc Q := by
  intro s hs
  rw [mem_xc] at hs ⊢
  have h := ((F52.Shared.act_isSimpAut Q u).2 _ (sub_verts Q s)).mp hs
  rw [map_map,map_eq_image]
  rw [map_eq_image,image_image] at h
  exact h

def ambient (Q : CoxFactor) (u : Q.G) := rel (vertex Q u) (preserves u)

include hg hu in
theorem commutes (v : Vt Q) : vertex Q u (g v) = g (vertex Q u v) := by
  apply Subtype.ext
  rw [vertex_apply,hg,hg,vertex_apply]
  unfold Tmap
  rw [F52.Shared.fx_act Q F w v.property,← F52.Shared.act_mul,hu,
    F52.Shared.fx_act Q F w (F52.Shared.act_mem_verts Q u v.property),
    F52.Shared.fx_act Q F u v.property,← F52.Shared.act_mul]

include hu in
theorem commute (a : Face (Xc Q)) :
    (ambient Q u).f ((generator hg).f a) = (generator hg).f ((ambient Q u).f a) := by
  apply Subtype.ext
  change (a.val.map g.toEmbedding).map (vertex Q u).toEmbedding =
    (a.val.map (vertex Q u).toEmbedding).map g.toEmbedding
  rw [map_map,map_map]
  congr 1
  ext x : 1
  exact commutes hg hu x

include hg hu in
theorem orbit (v : Vt Q) :
    (LCTRO.orbit g v).map (vertex Q u).toEmbedding = LCTRO.orbit g (vertex Q u v) := by
  have pow (n : ℕ) : vertex Q u ((g^n) v) = (g^n) (vertex Q u v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,commutes hg hu,ih,Equiv.Perm.mul_apply]
  have steps (x : Vt Q) (n : ℕ) : (g^n) x ∈ LCTRO.orbit g x := by
    rw [mem_orbit]
    induction n with
    | zero => rw [pow_zero,Equiv.Perm.one_apply]
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.sameCycle_apply_right]; exact ih
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    obtain ⟨n,rfl⟩ := (mem_orbit.mp hz).exists_nat_pow_eq
    change vertex Q u ((g^n) v) ∈ _
    rw [pow]
    exact steps _ _
  · intro hy
    obtain ⟨n,rfl⟩ := (mem_orbit.mp hy).exists_nat_pow_eq
    exact mem_map.mpr ⟨_,steps v n,pow n⟩

def moved (u : Q.G) (a : Orb Q F w) :=
  (lift hg a).map (mapEmbedding (vertex Q u).toEmbedding).toEmbedding

theorem map_union {V : Type} (d : Equiv.Perm V) (A : Finset (Finset V)) :
    LCTRO.U (A.map (mapEmbedding d.toEmbedding).toEmbedding) =
    (LCTRO.U A).map d.toEmbedding := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨O,hO,hx⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hO
    obtain ⟨v,hv,rfl⟩ := mem_map.mp (show x ∈ s.map d.toEmbedding from hx)
    exact mem_map.mpr ⟨v,mem_biUnion.mpr ⟨_,hs,hv⟩,rfl⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    obtain ⟨s,hs,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨_,mem_map.mpr ⟨_,hs,rfl⟩,mem_map.mpr ⟨_,hv,rfl⟩⟩

theorem union (u : Q.G) (a : Orb Q F w) :
    LCTRO.U (moved hg u a) = (mark hg a).val.map (vertex Q u).toEmbedding :=
  map_union (vertex Q u) (lift hg a)

include hu in
theorem moves (a : Orb Q F w) : moved hg u a ∈ LCTRO.K (Xc Q) g := by
  apply mem_KT.mpr
  refine ⟨?_,by rw [union]; exact preserves u _ (mark hg a).property⟩
  intro O hO
  obtain ⟨s,hs,rfl⟩ := mem_map.mp hO
  obtain ⟨⟨v,rfl⟩,hs⟩ := mem_atomsT.mp ((mem_KT.mp (member hg a)).1 hs)
  exact mem_atomsT.mpr ⟨⟨_,(orbit hg hu v).symm⟩,preserves u _ hs⟩

def translate (hu : u*w=w*u) : Rename (T Q F w) where
  f a := ⟨(moved hg u a).map (psi0 Q),by
    unfold T
    rw [kfw_eq_map Q F w g hg]
    exact mem_map.mpr ⟨_,moves hg hu a,rfl⟩⟩
  le := (map_subset_map.trans map_subset_map).trans (mono hg)
  size a := by
    change ((moved hg u a).map (psi0 Q)).card = a.val.card
    rw [card_map,moved,card_map,← card_map (f := psi0 Q) (s := lift hg a),image]

theorem compatible (a : Orb Q F w) :
    (ambient Q u).f (mark hg a) = mark hg ((translate hg hu).f a) := by
  have he : lift hg ((translate hg hu).f a) = moved hg u a :=
    map_injective (psi0 Q) (image hg _)
  apply Subtype.ext
  change (mark hg a).val.map (vertex Q u).toEmbedding =
    LCTRO.U (lift hg ((translate hg hu).f a))
  rw [he,union]

set_option pp.fullNames true
end B7Geo
end
end

section

noncomputable section
open Finset F1 B7Rel B7Tate B7End
namespace B7Lift

section Tate
variable {L N : Type} [AddCommGroup L] [Module k L] [AddCommGroup N] [Module k N]
  {a : Action L} {b : Action N}

theorem inverse (e : L ≃ₗ[k] N) (he : respects a b e.toLinearMap) :
    respects b a e.symm.toLinearMap := by
  intro y
  apply e.injective
  change e (e.symm (b.g y)) = e (a.g (e.symm y))
  rw [e.apply_symm_apply,show e (a.g (e.symm y)) = b.g (e (e.symm y)) from he _,
    e.apply_symm_apply]

def along (e : L ≃ₗ[k] N) (he : respects a b e.toLinearMap) : Value a ≃ₗ[k] Value b :=
  LinearEquiv.ofLinear (B7Tate.map he) (B7Tate.map (inverse e he)) (by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (images b).mkQ_surjective z
    exact congrArg (cls b) (show onFixed he (onFixed (inverse e he) x) = x from
      Subtype.ext (e.apply_symm_apply x.val))) (by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (images a).mkQ_surjective z
    exact congrArg (cls a) (show onFixed (inverse e he) (onFixed he x) = x from
      Subtype.ext (e.symm_apply_apply x.val)))
end Tate

variable {V W : Type} [LinearOrder V] [LinearOrder W]
  {X : Finset (Finset V)} {T : Finset (Finset W)} {p : ℤ}

abbrev Rows (X : Finset (Finset V)) (p : ℤ) (a : Face X) :=
  LinearMap.ker (B7Rows.row X a.val p)

def face {a : Face X} (i : I X a.val p) : Face X :=
  ⟨i.val.val,(mem_filter.mp i.val.property).1⟩

def index (r : Rename X) {a b : Face X} (h : r.f a = b) :
    I X a.val p ≃ I X b.val p := by subst b; exact relabel r a p

theorem index_face (r : Rename X) {a b : Face X} (h : r.f a = b) (i : I X a.val p) :
    face (a := b) (index r h i) = r.f (face (a := a) i) := by subst b; rfl

def alongRows (r : Rename X) {a b : Face X} (h : r.f a = b) :
    Rows X p a ≃ₗ[k] Rows X p b := by subst b; exact renameRows r a p

theorem along_apply (r : Rename X) {a b : Face X} (h : r.f a = b)
    (x : Rows X p a) (i : I X a.val p) :
    (alongRows r h x).val (index r h i) = x.val i := by
  subst b
  change x.val ((relabel r a p).symm (relabel r a p i)) = x.val i
  rw [Equiv.symm_apply_apply]

variable {B : Face T → Type} [∀ a, AddCommGroup (B a)] [∀ a, Module k (B a)]
structure Presentation (X : Finset (Finset V)) (p : ℤ)
    (B : Face T → Type) [∀ a, AddCommGroup (B a)] [∀ a, Module k (B a)] where
  mark : Face T → Face X
  mono : ∀ {a b : Face T}, a.val ⊆ b.val → (mark a).val ⊆ (mark b).val
  gen : Rename X
  stable : ∀ a, gen.f (mark a) = mark a
  op : ∀ a, Action (B a)
  coords : ∀ a, B a ≃ₗ[k] Rows X p (mark a)
  project : ∀ {a b : Face T}, a.val ⊆ b.val → B a →ₗ[k] B b
  proj : ∀ {a b : Face T} (h : a.val ⊆ b.val) (x : B a) (i : I X (mark b).val p),
    (coords b (project h x)).val i = (coords a x).val (down (mono h) i)
  perm : ∀ a (x : B a) (i : I X (mark a).val p),
    (coords a ((op a).g x)).val (index gen (stable a) i) = (coords a x).val i
  dim : ∀ a, Nonempty (Value (op a) ≃ₗ[k] H T a)

variable (P : Presentation X p B)

theorem equiv {a b : Face T} (h : a.val ⊆ b.val) :
    respects (P.op a) (P.op b) (P.project h) := by
  intro x
  apply (P.coords b).injective
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl⟩ := (index P.gen (P.stable b) (p := p)).surjective j
  have hd : down (P.mono h) (index P.gen (P.stable b) i) =
      index P.gen (P.stable a) (down (P.mono h) i) :=
    Subtype.ext (Subtype.ext ((congrArg Subtype.val (index_face P.gen (P.stable b) i)).trans
      (congrArg Subtype.val (index_face P.gen (P.stable a) (down (P.mono h) i))).symm))
  rw [P.proj,P.perm,hd,P.perm,P.proj]

abbrev U (a : Face T) := Value (P.op a)

def data : Data (U P) where
  move h := B7Tate.map (equiv P h)
  same a z := by
    obtain ⟨x,rfl⟩ := (images (P.op a)).mkQ_surjective z
    apply congrArg (cls (P.op a))
    apply Subtype.ext
    apply (P.coords a).injective
    apply Subtype.ext
    funext i
    exact P.proj (Subset.refl a.val) x.val i
  trans := by
    intro a b c h j z
    obtain ⟨x,rfl⟩ := (images (P.op a)).mkQ_surjective z
    apply congrArg (cls (P.op c))
    apply Subtype.ext
    apply (P.coords c).injective
    apply Subtype.ext
    funext i
    change (P.coords c (P.project j (P.project h x.val))).val i =
      (P.coords c (P.project (h.trans j) x.val)).val i
    rw [P.proj,P.proj,P.proj]
    rfl
  size := P.dim

structure Motion (P : Presentation X p B) (r : Rename T) where
  f : Rename X
  compat : ∀ a, f.f (P.mark a) = P.mark (r.f a)
  commute : ∀ s, f.f (P.gen.f s) = P.gen.f (f.f s)

variable {r : Rename T} (u : Motion P r)

def rename (a : Face T) : B a ≃ₗ[k] B (r.f a) :=
  (P.coords a).trans ((alongRows u.f (u.compat a)).trans (P.coords (r.f a)).symm)

theorem rename_apply (a : Face T) (x : B a) (i : I X (P.mark a).val p) :
    (P.coords (r.f a) (rename P u a x)).val (index u.f (u.compat a) i) =
    (P.coords a x).val i := by
  rw [rename,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    along_apply]

theorem compatible (a : Face T) :
    respects (P.op a) (P.op (r.f a)) (rename P u a).toLinearMap := by
  intro x
  apply (P.coords _).injective
  apply Subtype.ext
  funext j
  obtain ⟨l,rfl⟩ := (index u.f (u.compat a) (p := p)).surjective j
  obtain ⟨i,rfl⟩ := (index P.gen (P.stable a) (p := p)).surjective l
  have hi : index u.f (u.compat a) (index P.gen (P.stable a) i) =
      index P.gen (P.stable (r.f a)) (index u.f (u.compat a) i) := by
    apply Subtype.ext
    apply Subtype.ext
    have hi : face (a := P.mark (r.f a)) (index u.f (u.compat a) (index P.gen (P.stable a) i)) =
        face (a := P.mark (r.f a)) (index P.gen (P.stable (r.f a)) (index u.f (u.compat a) i)) := by
      rw [index_face,index_face,index_face,index_face,u.commute]
    exact congrArg (fun z : Face X ↦ z.val) hi
  simp only [LinearEquiv.coe_coe,rename_apply,P.perm]
  rw [hi,P.perm,rename_apply]

theorem projections {a b : Face T} (h : a.val ⊆ b.val) (x : B a) :
    rename P u b (P.project h x) = P.project (r.le.mpr h) (rename P u a x) := by
  apply (P.coords _).injective
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl⟩ := (index u.f (u.compat b) (p := p)).surjective j
  have hd : down (P.mono (r.le.mpr h)) (index u.f (u.compat b) i) =
      index u.f (u.compat a) (down (P.mono h) i) :=
    Subtype.ext (Subtype.ext ((congrArg Subtype.val (index_face u.f (u.compat b) i)).trans
      (congrArg Subtype.val (index_face u.f (u.compat a) (down (P.mono h) i))).symm))
  rw [rename_apply,P.proj,P.proj,hd,rename_apply]

def symmetry : Symmetry (data P) r where
  iso a := along (rename P u a) (compatible P u a)
  comm := by
    intro a b h z
    obtain ⟨x,rfl⟩ := (images (P.op a)).mkQ_surjective z
    exact congrArg (cls (P.op (r.f b))) (show
      onFixed (compatible P u b) (onFixed (equiv P h) x) =
      onFixed (equiv P (r.le.mpr h)) (onFixed (compatible P u a) x)
      from Subtype.ext (projections P u h x.val))

set_option pp.fullNames true
end B7Lift
end
end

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

open Module
open scoped TensorProduct
noncomputable section
namespace B7Lattice
variable {L : Type} [AddCommGroup L] [Module ℤ L] {I J K : Type}

def realDual (L : Type) [AddCommGroup L] [Module ℤ L] :
    Dual ℤ L →ₗ[ℤ] Dual ℝ (ℝ ⊗[ℤ] L) where
  toFun f := f.baseChange ℝ
  map_add' f g := by
    ext z
    simp [Dual.baseChange_apply_tmul]
  map_smul' n f := by
    ext z
    simp [Dual.baseChange_apply_tmul,zsmul_eq_mul]

def spanReal (e : I → Dual ℤ L) :=
  Submodule.span ℝ (Set.range (fun i ↦ realDual L (e i)))

def saturation (e : I → Dual ℤ L) : Submodule ℤ (Dual ℤ L) :=
  ((spanReal e).restrictScalars ℤ).comap (realDual L)

theorem mem (e : I → Dual ℤ L) (f : Dual ℤ L) :
    f ∈ saturation e ↔ f.baseChange ℝ ∈ spanReal e := Iff.rfl

theorem generators (e : I → Dual ℤ L) (i : I) : e i ∈ saturation e :=
  (Submodule.subset_span (R := ℝ) (s := Set.range (fun j ↦ realDual L (e j))) ⟨i,rfl⟩ : realDual L (e i) ∈ spanReal e)

theorem saturated (e : I → Dual ℤ L) {n : ℤ} (hn : n ≠ 0)
    {f : Dual ℤ L} (h : n • f ∈ saturation e) : f ∈ saturation e := by
  change realDual L (n • f) ∈ spanReal e at h
  rw [map_smul, ← Int.cast_smul_eq_zsmul ℝ] at h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have h' := (spanReal e).smul_mem (n:ℝ)⁻¹ h
  rw [inv_smul_smul₀ hn'] at h'
  exact h'

theorem mono {e : I → Dual ℤ L} {f : J → Dual ℤ L} (h : Set.range f ⊆ Set.range e) :
    saturation f ≤ saturation e := by
  intro x hx
  have h' : Set.range (fun j ↦ realDual L (f j)) ⊆ Set.range (fun i ↦ realDual L (e i)) := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := h (Set.mem_range_self j)
    exact ⟨i,congrArg (realDual L) hi⟩
  exact (Submodule.span_mono h' : spanReal f ≤ spanReal e) hx

def quotient (e : I → Dual ℤ L) : L →ₗ[ℤ] Dual ℤ (saturation e) :=
  (saturation e).subtype.dualMap.comp (Module.Dual.eval ℤ L)

theorem quotient_apply (e : I → Dual ℤ L) (x : L) (f : saturation e) :
    quotient e x f = f.val x := rfl

def restrict {e : I → Dual ℤ L} {f : J → Dual ℤ L} (h : saturation f ≤ saturation e) :
    Dual ℤ (saturation e) →ₗ[ℤ] Dual ℤ (saturation f) :=
  (Submodule.inclusion h).dualMap

theorem natural {e : I → Dual ℤ L} {f : J → Dual ℤ L} (h : saturation f ≤ saturation e) (x : L) :
    restrict h (quotient e x) = quotient f x := rfl

theorem compose {e : I → Dual ℤ L} {f : J → Dual ℤ L} {g : K → Dual ℤ L}
    (h : saturation f ≤ saturation e) (k : saturation g ≤ saturation f) :
    (restrict k).comp (restrict h) = restrict (k.trans h) := rfl

theorem identity (e : I → Dual ℤ L) : restrict (le_refl (saturation e)) = LinearMap.id := by
  ext x f
  rfl

theorem kernel (e : I → Dual ℤ L) (x : L) :
    quotient e x = 0 ↔ ∀ i, e i x = 0 := by
  constructor
  · intro h i
    exact LinearMap.congr_fun h ⟨_,generators e i⟩
  · intro h
    let ev := Module.Dual.eval ℝ (ℝ ⊗[ℤ] L) ((1:ℝ) ⊗ₜ[ℤ] x)
    have hv : spanReal e ≤ LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ((e i).baseChange ℝ) ((1:ℝ) ⊗ₜ[ℤ] x) = 0
      simp [Dual.baseChange_apply_tmul,h]
    ext f
    have hz : f.val.baseChange ℝ ((1:ℝ) ⊗ₜ[ℤ] x) = 0 := hv f.property
    simpa [Dual.baseChange_apply_tmul,quotient_apply] using hz

set_option pp.fullNames true
end B7Lattice
end
end

section

open Module
open scoped TensorProduct
noncomputable section
namespace B7Lattice
variable {L : Type} [AddCommGroup L] [Module ℤ L] [Free ℤ L] [Module.Finite ℤ L]
  {I J : Type}

theorem retract (e : I → Dual ℤ L) :
    ∃ p : Dual ℤ L →ₗ[ℤ] saturation e, ∀ f : saturation e, p f.val = f := by
  let u := ((spanReal e).mkQ.restrictScalars ℤ).comp (realDual L)
  let v := u.rangeRestrict
  have hv (f : Dual ℤ L) : v f = 0 ↔ f ∈ saturation e := by
    rw [← Subtype.val_inj]
    exact Submodule.Quotient.mk_eq_zero _
  have hsur : Function.Surjective v := by
    rintro ⟨_,f,rfl⟩
    exact ⟨f,rfl⟩
  have hfin : Module.Finite ℤ (LinearMap.range u) := Module.Finite.of_surjective v hsur
  have htor : Module.IsTorsionFree ℤ (LinearMap.range u) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro n m h
    by_cases hn : n = 0
    · exact Or.inl hn
    obtain ⟨x,rfl⟩ := hsur m
    rw [← map_smul] at h
    exact Or.inr ((hv x).mpr (saturated e hn ((hv _).mp h)))
  have hfree : Free ℤ (LinearMap.range u) := Module.free_of_finite_type_torsion_free' ..
  obtain ⟨s,hs⟩ := v.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  let p := (LinearMap.id : Dual ℤ L →ₗ[ℤ] Dual ℤ L) - s.comp v
  have hp (f : Dual ℤ L) : p f ∈ saturation e := by
    apply (hv _).mp
    change v (f - s (v f)) = 0
    rw [map_sub,show v (s (v f)) = v f from LinearMap.congr_fun hs (v f),sub_self]
  refine ⟨p.codRestrict _ hp,fun f ↦ Subtype.ext ?_⟩
  change f.val - s (v f.val) = f.val
  rw [(hv _).mpr f.property,map_zero,sub_zero]

theorem onto (e : I → Dual ℤ L) : Function.Surjective (quotient e) := by
  intro g
  obtain ⟨p,hp⟩ := retract e
  obtain ⟨x,hx⟩ := (Module.evalEquiv ℤ L).surjective (g.comp p)
  refine ⟨x,LinearMap.ext fun f ↦ ?_⟩
  have he := LinearMap.congr_fun hx f.val
  rw [LinearMap.comp_apply,hp] at he
  exact he

theorem restrict_onto {e : I → Dual ℤ L} {f : J → Dual ℤ L} (h : saturation f ≤ saturation e) :
    Function.Surjective (restrict h) := by
  intro g
  obtain ⟨x,rfl⟩ := onto f g
  exact ⟨quotient e x,natural h x⟩

set_option pp.fullNames true
end B7Lattice
end
end

section

noncomputable section
namespace B7Pair
open F1 B3Deletion LinearMap Module
variable {V : Type} [Fintype V] [LinearOrder V]
  {X Y Z : Finset (Finset V)} {p : ℤ}

def relCycles (X Y : Finset (Finset V)) (p : ℤ) :=
  supported X p ⊓ (supp Y).comap gbd

def relBoundaries (X Y : Finset (Finset V)) (p : ℤ) :=
  (supported Y p).comap (relCycles X Y p).subtype

abbrev relative (X Y : Finset (Finset V)) (p : ℤ) :=
  (relCycles X Y p) ⧸ relBoundaries X Y p

theorem no_higher (hd : dim X ≤ p) (z : supported X (p+1)) : z.val = 0 := by
  have hz := z.property
  replace hz : z.val ∈ (⊥ : Submodule ℤ (Finset V → ℤ)) := (le_of_eq (chain_top hd)) hz
  exact hz

omit [Fintype V] [LinearOrder V] in
theorem supported_mono (h : Y ⊆ Z) : supported Y p ≤ supported Z p := by
  intro x hx
  exact ⟨fun t ht ↦ hx.1 t (fun hy ↦ ht (h hy)),hx.2⟩

theorem rel_mono (h : Y ⊆ Z) : relCycles X Y p ≤ relCycles X Z p := by
  intro x hx
  refine ⟨hx.1,?_⟩
  have hm : gbd x ∈ supp Y := hx.2
  change gbd x ∈ supp Z
  exact fun t ht ↦ hm t (fun hy ↦ ht (h hy))

def liftCycle (X Y : Finset (Finset V)) (p : ℤ) :
    cycles X p →ₗ[ℤ] relCycles X Y p :=
  Submodule.inclusion (by
    intro x hx
    refine ⟨hx.1,?_⟩
    change gbd x ∈ supp Y
    rw [mem_ker.mp hx.2]
    exact zero_mem _)

def project (X Y : Finset (Finset V)) (p : ℤ) :
    cycles X p →ₗ[ℤ] relative X Y p :=
  (relBoundaries X Y p).mkQ.comp (liftCycle X Y p)

theorem vanishes (z : cycles X p) :
    project X Y p z = 0 ↔ z.val ∈ supp Y := by
  change Submodule.Quotient.mk (p := relBoundaries X Y p) (liftCycle X Y p z) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,z.property.1.2⟩⟩

def LowZero (Y : Finset (Finset V)) (p : ℤ) : Prop :=
  Y = ∅ ∨ (IsComplex Y ∧ Subsingleton (homology Y (p-1)))

theorem filling (hv : LowZero Y p) (z : relCycles X Y p) :
    ∃ y : supported Y p, gbd y.val = gbd z.val := by
  have hs : gbd z.val ∈ supp Y := z.property.2
  rcases hv with he | ⟨hY,hv⟩
  · have hz : gbd z.val = 0 := funext fun t ↦ hs t (by simp [he])
    exact ⟨0,(map_zero gbd).trans hz.symm⟩
  · have hgrade : gbd z.val ∈ gradeC V (p - 1) :=
      Chain.gbd_grade _ z.val (by rw [sub_add_cancel]; exact z.property.1.2)
    let c : cycles Y (p-1) := ⟨gbd z.val,⟨hs,hgrade⟩,mem_ker.mpr (Chain.gbd_gbd z.val)⟩
    obtain ⟨y,hy⟩ := boundary_onto hY hv c
    exact ⟨y,congrArg Subtype.val hy⟩

theorem onto (h : Y ⊆ X) (hv : LowZero Y p) : Function.Surjective (project X Y p) := by
  intro u
  obtain ⟨z,rfl⟩ := (relBoundaries X Y p).mkQ_surjective u
  obtain ⟨y,hy⟩ := filling hv z
  have hm : z.val - y.val ∈ cycles X p :=
    ⟨(supported X p).sub_mem z.property.1 (supported_mono h y.property),
      mem_ker.mpr (by rw [map_sub,hy,sub_self])⟩
  let x : cycles X p := ⟨_,hm⟩
  refine ⟨x,?_⟩
  symm
  apply (Submodule.Quotient.eq _).mpr
  change z.val - (z.val - y.val) ∈ supported Y p
  rw [sub_sub_cancel]
  exact y.property

def transition (X : Finset (Finset V)) (p : ℤ) (h : Y ⊆ Z) :
    relative X Y p →ₗ[ℤ] relative X Z p :=
  (relBoundaries X Y p).mapQ (relBoundaries X Z p)
    (Submodule.inclusion (rel_mono h)) (fun _ hx ↦ supported_mono h hx)

theorem transition_project (h : Y ⊆ Z) (x : cycles X p) :
    transition X p h (project X Y p x) = project X Z p x := rfl

section Equiv
variable {L M N : Type} [AddCommGroup L] [Module ℤ L] [AddCommGroup M] [Module ℤ M]
  [AddCommGroup N] [Module ℤ N] {f : L →ₗ[ℤ] M} {g : L →ₗ[ℤ] N}

def identify (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ker f = ker g) : M ≃ₗ[ℤ] N :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (g.quotKerEquivOfSurjective hg))

theorem identify_apply (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ker f = ker g) (x : L) :
    identify hf hg he (f x) = g x := by
  have h : (f.quotKerEquivOfSurjective hf).symm (f x) = (ker f).mkQ x :=
    (f.quotKerEquivOfSurjective hf).symm_apply_eq.mpr rfl
  rw [identify,LinearEquiv.trans_apply,h]
  rfl
end Equiv
set_option pp.fullNames true
end B7Pair
end
end

section

noncomputable section
namespace B7Marked
open F1 B3Deletion LCTRO Finset Module
open LFR2A1 (costar)
variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}
  {n : ℕ} {σ τ : Finset V} (t : Fc V X n → ℤ)

abbrev C (X : Finset (Finset V)) (n : ℕ) := cycles X ((n:ℤ)-1)
abbrev Idx (X : Finset (Finset V)) (n : ℕ) (σ : Finset V) :=
  {s : Fc V X n // σ ⊆ s.val}

def ell (σ : Finset V) (i : Idx X n σ) : Dual ℤ (C X n) :=
  t i.val • (LinearMap.proj i.val.val).comp (C X n).subtype

theorem ell_apply (i : Idx X n σ) (z : C X n) :
    ell t σ i z = t i.val * z.val i.val.val := rfl

omit [Fintype V] in
theorem subset : costar X σ ⊆ X := filter_subset _ _

omit [Fintype V] in
theorem increasing (h : σ ⊆ τ) : costar X σ ⊆ costar X τ := by
  intro s hs
  obtain ⟨hx,hy⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hx,fun ht ↦ hy (h.trans ht)⟩

theorem decreasing (h : σ ⊆ τ) :
    B7Lattice.saturation (ell t τ) ≤ B7Lattice.saturation (ell t σ) := by
  apply B7Lattice.mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,h.trans i.property⟩,rfl⟩

theorem free (X : Finset (Finset V)) (n : ℕ) : Free ℤ (C X n) := by
  have : Module.Finite ℤ (C X n) := Module.Finite.of_injective _ (C X n).subtype_injective
  exact Module.free_of_finite_type_torsion_free' ..

theorem onto (σ : Finset V) : Function.Surjective (B7Lattice.quotient (ell t σ)) := by
  have : Module.Finite ℤ (C X n) := Module.Finite.of_injective _ (C X n).subtype_injective
  have : Free ℤ (C X n) := free X n
  exact B7Lattice.onto _

theorem support (ht : ∀ s, t s ≠ 0) (σ : Finset V) (z : C X n) :
    z.val ∈ supp (costar X σ) ↔ ∀ i, ell t σ i z = 0 := by
  constructor
  · intro hz i
    rw [ell_apply,hz i.val.val (fun hm ↦ (mem_filter.mp hm).2 i.property),mul_zero]
  · intro hz s hs
    by_cases hm : s ∈ faces X ((n:ℤ)-1)
    · obtain ⟨hx,hc⟩ := (Bridge.mem_faces' _ _ _).mp hm
      have hh : σ ⊆ s := Classical.byContradiction fun hn ↦ hs (mem_filter.mpr ⟨hx,hn⟩)
      let i : Idx X n σ := ⟨⟨s,hx,by omega⟩,hh⟩
      exact (mul_eq_zero.mp ((ell_apply t i z).symm.trans (hz i))).resolve_left (ht i.val)
    · exact (Bridge.mem_suppGrade _ _ _).mp z.property.1 _ hm

theorem kernels (ht : ∀ s, t s ≠ 0) (σ : Finset V) :
    LinearMap.ker (B7Pair.project X (costar X σ) ((n:ℤ)-1)) =
      LinearMap.ker (B7Lattice.quotient (ell t σ)) := by
  ext z
  rw [LinearMap.mem_ker,LinearMap.mem_ker,B7Pair.vanishes,B7Lattice.kernel,support t ht]

def iso (ht : ∀ s, t s ≠ 0) (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1)) :
    B7Pair.relative X (costar X σ) ((n:ℤ)-1) ≃ₗ[ℤ]
      Dual ℤ (B7Lattice.saturation (ell t σ)) :=
  B7Pair.identify (B7Pair.onto subset hv) (onto t σ) (kernels t ht σ)

theorem iso_apply (ht : ∀ s, t s ≠ 0) (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))
    (z : C X n) :
    iso t ht hv (B7Pair.project X (costar X σ) _ z) = B7Lattice.quotient (ell t σ) z :=
  B7Pair.identify_apply _ _ _ z

theorem square (ht : ∀ s, t s ≠ 0) (h : σ ⊆ τ)
    (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))
    (hw : B7Pair.LowZero (costar X τ) ((n:ℤ)-1))
    (z : B7Pair.relative X (costar X σ) ((n:ℤ)-1)) :
    iso t ht hw (B7Pair.transition X _ (increasing h) z) =
      B7Lattice.restrict (decreasing t h) (iso t ht hv z) := by
  obtain ⟨x,rfl⟩ := B7Pair.onto subset hv z
  rw [B7Pair.transition_project,iso_apply,iso_apply,B7Lattice.natural]

set_option pp.fullNames true
end B7Marked
end
end

section

noncomputable section
open F1 B7Rel LinearMap Module Finset
open LFR2A1 (costar)
namespace B7Join
variable {V : Type} [LinearOrder V] [Fintype V] {X : Finset (Finset V)}
  {σ τ : Finset V} {p m : ℤ}

abbrev Z (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) := ker (d X σ p (p-1))

theorem support_iff (z : Chains X p) :
    Bridge.extZ X p z ∈ supp (costar X σ) ↔ B7Rel.restrict X σ p z = 0 := by
  constructor
  · intro h
    funext s
    change z s.val = 0
    rw [← Bridge.extZ_of_mem z s.val.property]
    exact h _ fun hm ↦ (mem_filter.mp hm).2 s.property
  · intro h s hs
    by_cases he : s ∈ faces X p
    · have hk : σ ⊆ s := Classical.byContradiction fun hn ↦ hs
        (mem_filter.mpr ⟨(mem_filter.mp he).1,hn⟩)
      rw [Bridge.extZ_of_mem z he]
      exact congrFun h ⟨⟨s,he⟩,hk⟩
    · exact Bridge.extZ_of_notMem _ he

theorem relative_iff (hX : IsComplex X) (z : Chains X p) :
    gbd (Bridge.extZ X p z) ∈ supp (costar X σ) ↔
      B7Rel.restrict X σ p z ∈ Z X σ p := by
  rw [← Bridge.extZ_bd X hX p (p-1) (by omega),support_iff,mem_ker,
    ← LinearMap.comp_apply,← restrict_bd,LinearMap.comp_apply]

def keep (hX : IsComplex X) :
    B7Pair.relCycles X (costar X σ) p →ₗ[ℤ] Z X σ p where
  toFun z := ⟨fun s ↦ z.val s.val.val, by
    have h := (relative_iff (σ := σ) (p := p) hX (fun i ↦ z.val i.val)).mp
      (by rw [Bridge.extZ_surj z.property.1]; exact z.property.2)
    exact h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto (hX : IsComplex X) :
    Function.Surjective (keep (σ := σ) (p := p) hX) := by
  intro z
  let x : Chains X p := fun s ↦ if h : σ ⊆ s.val then z.val ⟨s,h⟩ else 0
  have he : B7Rel.restrict X σ p x = z.val := by
    funext s
    exact dif_pos s.property
  have hc : Bridge.extZ X p x ∈ B7Pair.relCycles X (costar X σ) p :=
    ⟨Bridge.extZ_mem X p x,(relative_iff hX x).mpr (by rw [he]; exact z.property)⟩
  refine ⟨⟨_,hc⟩,Subtype.ext ?_⟩
  funext s
  exact (Bridge.extZ_of_mem x s.val.property).trans (congrFun he s)

theorem kernel (hX : IsComplex X) :
    ker (B7Pair.relBoundaries X (costar X σ) p).mkQ = ker (keep hX) := by
  ext z
  rw [mem_ker,mem_ker,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have he : z.val ∈ supp (costar X σ) ↔ keep hX z = 0 := by
    have h := support_iff (σ := σ) (X := X) (p := p) (fun i ↦ z.val i.val)
    rw [Bridge.extZ_surj z.property.1] at h
    exact h.trans ⟨fun e ↦ Subtype.ext e,fun e ↦ congrArg Subtype.val e⟩
  exact ⟨fun h ↦ he.mp h.1, fun e ↦ ⟨he.mpr e,z.property.1.2⟩⟩

def restrictIso (hX : IsComplex X) :
    B7Pair.relative X (costar X σ) p ≃ₗ[ℤ] Z X σ p :=
  B7Pair.identify (Submodule.mkQ_surjective _) (onto hX) (kernel hX)

theorem restrictIso_apply (hX : IsComplex X) (z : B3Deletion.cycles X p)
    (i : I X σ p) :
    (restrictIso hX (B7Pair.project X (costar X σ) p z)).val i = z.val i.val.val := by
  have he := B7Pair.identify_apply (Submodule.mkQ_surjective _) (onto hX)
    (kernel hX) (B7Pair.liftCycle X (costar X σ) p z)
  exact congrArg (fun t : Z X σ p ↦ t.val i) he

def linkZ (hX : IsComplex X) (hm : p = m + σ.card) :
    ker (bd (link X σ) m (m-1)) ≃ₗ[ℤ] Z X σ p :=
  kerIso (shift hX hm (show p-1 = m-1+σ.card by omega))

theorem linkRead (hX : IsComplex X) (hm : p = m + σ.card)
    (z : ker (bd (link X σ) m (m-1))) (s : faces (link X σ) m) :
    (linkZ hX hm z).val (B7Rel.append hX hm s) = theta s.val σ * z.val s :=
  pad_apply hX hm _ _

variable {n : ℕ} (t : LCTRO.Fc V X n → ℤ) (ht : ∀ s, t s ≠ 0)
  (hX : IsComplex X) (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))

abbrev DualZ (t : LCTRO.Fc V X n → ℤ) (σ : Finset V) :=
  Dual ℤ (B7Lattice.saturation (B7Marked.ell t σ))

def fromDual (ht : ∀ s, t s ≠ 0) (hX : IsComplex X)
    (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1)) :
    DualZ t σ ≃ₗ[ℤ] Z X σ ((n:ℤ)-1) :=
  (B7Marked.iso t ht hv).symm.trans (restrictIso hX)

theorem fromDual_apply (ht : ∀ s, t s ≠ 0) (hX : IsComplex X)
    (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1)) (z : B7Marked.C X n)
    (i : I X σ ((n:ℤ)-1)) :
    (fromDual t ht hX hv (B7Lattice.quotient (B7Marked.ell t σ) z)).val i = z.val i.val.val := by
  rw [← B7Marked.iso_apply t ht hv z,fromDual,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,restrictIso_apply]

include ht hX hv in
theorem commutes (hh : B7Pair.LowZero (costar X τ) ((n:ℤ)-1)) (h : σ ⊆ τ)
    (x : DualZ t σ) :
    (fromDual t ht hX hh (B7Lattice.restrict (B7Marked.decreasing t h) x)).val =
      project X _ h (fromDual t ht hX hv x).val := by
  obtain ⟨z,rfl⟩ := B7Marked.onto t σ x
  rw [B7Lattice.natural]
  funext i
  exact (fromDual_apply t ht hX hh z i).trans (fromDual_apply t ht hX hv z (down h i)).symm

set_option pp.fullNames true
end B7Join
end
end

section

noncomputable section
open Module LinearMap F1 B7Rel B7Join
open scoped TensorProduct
open LFR2A1 (costar)
namespace B7Reduction
variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}
  {σ τ : Finset V} {p : ℤ} (R : Type) [CommRing R]

structure Good (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) : Prop where
  link : IsComplex (F1.link X σ)
  degree : dim (F1.link X σ) = p-σ.card
  lower : Subsingleton (homology (F1.link X σ) (p-σ.card-1))

def via (hX : IsComplex X) (h : Good X σ p) :
    Z X σ p ≃ₗ[ℤ] homology (link X σ) (p-σ.card) :=
  (linkZ hX (show p = p-σ.card + σ.card by omega)).symm.trans
    (B7Change.topCycle h.degree).symm

def scalar (hX : IsComplex X) (h : Good X σ p) :
    (R ⊗[ℤ] Z X σ p) ≃ₗ[R] Top R X σ p :=
  ((via hX h).baseChange ℤ R _ _).trans (B7Rel.extension R hX h.link h.degree h.lower)

theorem tmul (hX : IsComplex X) (h : Good X σ p) (r : R) (x : Z X σ p) :
    (scalar R hX h (r ⊗ₜ[ℤ] x)).val = r ⊗ₜ[ℤ] x.val := by
  let hm : p = p-σ.card + σ.card := (sub_add_cancel p _).symm
  change r ⊗ₜ[ℤ] (linkZ hX hm ((B7Change.topCycle h.degree) (via hX h x))).val = _
  rw [via,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

theorem coe (hX : IsComplex X) (h : Good X σ p) (x : R ⊗[ℤ] Z X σ p) :
    (scalar R hX h x).val = (Z X σ p).subtype.baseChange R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r x => exact tmul R hX h r x
  | add x y hx hy => simp only [map_add,Submodule.coe_add,hx,hy]

variable [Fintype V] {n : ℕ} (t : LCTRO.Fc V X n → ℤ) (ht : ∀ i, t i ≠ 0)
  (hX : IsComplex X)
  (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))
  (h : Good X σ ((n:ℤ)-1))

def dual (ht : ∀ i, t i ≠ 0) (hX : IsComplex X)
    (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))
    (h : Good X σ ((n:ℤ)-1)) :
    (R ⊗[ℤ] DualZ t σ) ≃ₗ[R] Top R X σ ((n:ℤ)-1) :=
  ((fromDual t ht hX hv).baseChange ℤ R _ _).trans (scalar R hX h)

include ht hX hv h in
theorem dual_apply (r : R) (x : DualZ t σ) :
    (dual R t ht hX hv h (r ⊗ₜ[ℤ] x)).val = r ⊗ₜ[ℤ] (fromDual t ht hX hv x).val :=
  tmul R hX h r _

include ht hX hv h in
theorem natural (hw : B7Pair.LowZero (costar X τ) ((n:ℤ)-1))
    (k : Good X τ ((n:ℤ)-1)) (le : σ ⊆ τ) (x : R ⊗[ℤ] DualZ t σ) :
    dual R t ht hX hw k ((B7Lattice.restrict (B7Marked.decreasing t le)).baseChange R x) =
      arrow R X _ le (dual R t ht hX hv h x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r y =>
    apply Subtype.ext
    rw [LinearMap.baseChange_tmul,dual_apply,arrow_apply,dual_apply,baseChange_tmul,
      B7Join.commutes t ht hX hv hw le]

set_option pp.fullNames true
end B7Reduction
end
end

section

namespace B7Ext

open Finset LCTRO Classical
noncomputable section

variable {V : Type} [LinearOrder V]

def posSign (s : Finset V) (x : V) : ℚ :=
  (-1 : ℚ) ^ (s.filter (· < x)).card

def pairSign (g : Equiv.Perm V) (x y : V) : ℚ :=
  if x < y ∧ g y < g x then -1 else 1

theorem pow_filter {T : Type*} (s : Finset T) (p : T → Prop) [DecidablePred p] :
    (-1 : ℚ) ^ (s.filter p).card = ∏ x ∈ s, if p x then -1 else 1 := by
  rw [← Finset.prod_filter]
  simp

theorem osign_prod (g : Equiv.Perm V) (s : Finset V) :
    osign g s = ∏ x ∈ s, ∏ y ∈ s, pairSign g x y := by
  rw [osign, pow_filter, Finset.prod_product]
  rfl

theorem posSign_erase_mul (s : Finset V) {x : V} (hx : x ∈ s) (y : V) :
    (if x < y then (-1 : ℚ) else 1) * posSign (s.erase x) y = posSign s y := by
  simp only [posSign, pow_filter]
  exact Finset.mul_prod_erase s (fun a => if a < y then (-1 : ℚ) else 1) hx

theorem osign_insert_delete (g : Equiv.Perm V) (s : Finset V) (x : V) (hx : x ∉ s) :
    osign g (insert x s) * posSign ((insert x s).map g.toEmbedding) (g x) =
      posSign (insert x s) x * osign g s := by
  classical
  simp only [osign_prod, Finset.prod_insert hx, Finset.prod_mul_distrib, posSign,
    pow_filter, Finset.prod_map, Equiv.toEmbedding_apply]
  simp only [Finset.prod_insert hx, lt_self_iff_false, if_false, one_mul,
    show pairSign g x x = 1 by simp [pairSign]]
  have h : (∏ y ∈ s, pairSign g x y) * (∏ y ∈ s, pairSign g y x) *
      (∏ y ∈ s, if g y < g x then (-1 : ℚ) else 1) =
      ∏ y ∈ s, if y < x then (-1 : ℚ) else 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro y hy
    have hn : y ≠ x := fun h => hx (h ▸ hy)
    have hgn := g.injective.ne hn
    rcases lt_or_gt_of_ne hn with h₁ | h₁ <;> rcases lt_or_gt_of_ne hgn with h₂ | h₂ <;>
      simp [pairSign, h₁, h₂, not_lt_of_gt, *]
  linear_combination (∏ a ∈ s, ∏ b ∈ s, pairSign g a b) * h

theorem osign_delete (g : Equiv.Perm V) (s : Finset V) {x : V} (hx : x ∈ s) :
    osign g s * posSign (s.map g.toEmbedding) (g x) =
      posSign s x * osign g (s.erase x) := by
  simpa only [Finset.insert_erase hx] using
    osign_insert_delete g (s.erase x) x (Finset.notMem_erase x s)

theorem bcoef_sum (s t : Finset V) (hc : t.card + 1 = s.card) :
    bcoef s t = ∑ x ∈ s, if t = s.erase x then posSign s x else 0 := by
  classical
  by_cases ht : t ⊆ s
  · rw [bcoef, if_pos ⟨ht, hc⟩]
    have he : s \ t = s.filter (fun x => x ∉ t) := by ext; simp
    rw [he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    have hh : x ∉ t ↔ t = s.erase x := by
      constructor
      · intro h
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          exact Finset.mem_erase.mpr ⟨fun hxy => h (hxy ▸ hy), ht hy⟩
        · rw [Finset.card_erase_of_mem hx]; omega
      · rintro rfl
        exact Finset.notMem_erase _ _
    simp only [hh, posSign]
  · rw [bcoef, if_neg (by tauto)]
    symm
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    rintro rfl
    exact ht (Finset.erase_subset _ _)

variable [Fintype V] {X : Finset (Finset V)}

def faceVec (X : Finset (Finset V)) (k : ℕ) (s : Finset V) (t : Fc V X k) : ℚ :=
  if t.val = s then 1 else 0

theorem faceVec_single {k} (σ : Fc V X k) :
    faceVec X k σ.val = Pi.single σ 1 := by
  classical
  funext t
  by_cases ht : t = σ
  · subst t; simp [faceVec]
  · have hn : t.val ≠ σ.val := fun e => ht (Subtype.ext e)
    simp [faceVec, hn, Pi.single_eq_of_ne ht]

theorem bd_face {k : ℕ} {s : Finset V} (hs : s ∈ X) (hc : s.card = k+1) :
    bd V X k (faceVec X (k+1) s) =
      ∑ x ∈ s, posSign s x • faceVec X k (s.erase x) := by
  classical
  let σ : Fc V X (k+1) := ⟨s, hs, hc⟩
  rw [show faceVec X (k+1) s = Pi.single σ 1 from faceVec_single σ]
  unfold bd
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  funext τ
  simp only [Matrix.col_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceVec, σ]
  change bcoef s τ.val = _
  rw [bcoef_sum _ _ (by rw [τ.property.2, hc])]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem gC_face (g : Equiv.Perm V) {k : ℕ} {s : Finset V} (hs : s ∈ X) (hc : s.card = k) :
    gC X g k (faceVec X k s) = osign g s • faceVec X k (s.map g.toEmbedding) := by
  classical
  let σ : Fc V X k := ⟨s, hs, hc⟩
  rw [show faceVec X k s = Pi.single σ 1 from faceVec_single σ]
  unfold gC
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  funext τ
  simp only [Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, faceVec, σ]
  change (if τ.val = s.map g.toEmbedding then osign g s else 0) = _
  split_ifs <;> simp

theorem face_ext {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    {a b : (Fc V X k → ℚ) →ₗ[ℚ] M}
    (h : ∀ s : Fc V X k, a (faceVec X k s.val) = b (faceVec X k s.val)) : a = b := by
  classical
  apply (Pi.basisFun ℚ (Fc V X k)).ext
  intro s
  simpa only [faceVec_single, Pi.basisFun_apply] using h s

theorem chain_commute (g : Equiv.Perm V) (hX : IsCx X)
    (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X) (k : ℕ) :
    bd V X k ∘ₗ gC X g (k+1) = gC X g k ∘ₗ bd V X k := by
  classical
  apply face_ext
  intro σ
  have hs := σ.property.1
  have hc := σ.property.2
  simp only [LinearMap.comp_apply, gC_face g hs hc, bd_face hs hc, map_smul, map_sum,
    bd_face (hg _ hs) (by simpa using hc), Finset.sum_map, Equiv.toEmbedding_apply,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hcard : (σ.val.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hc]; omega
  rw [gC_face g (hX _ hs _ (Finset.erase_subset _ _)) hcard, smul_smul, smul_smul,
    osign_delete g _ hx, Finset.map_erase] <;> rfl

section Homology

variable (g : Equiv.Perm V) (hX : IsCx X) (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X)

include hX hg in
theorem bd_gC (k) (u : Fc V X (k+1) → ℚ) :
    bd V X k (gC X g (k+1) u) = gC X g k (bd V X k u) :=
  LinearMap.congr_fun (chain_commute g hX hg k) u

include hX hg in
theorem keepZ (k) {u : Fc V X k → ℚ} (hu : u ∈ Z V X k) : gC X g k u ∈ Z V X k := by
  cases k with
  | zero => exact Submodule.mem_top
  | succ k =>
    change bd V X k u = 0 at hu
    change bd V X k (gC X g (k+1) u) = 0
    rw [bd_gC g hX hg, hu, map_zero]

end Homology

variable {Y : Finset (Finset V)} {k : ℕ} (h : Y ⊆ X)

/-- Regard a small face as an ambient face. -/
def incl (h : Y ⊆ X) (s : Fc V Y k) : Fc V X k := ⟨s.val,h s.property.1,s.property.2⟩

def extend (h : Y ⊆ X) (k : ℕ) : (Fc V Y k → ℚ) →ₗ[ℚ] (Fc V X k → ℚ) where
  toFun x t := if ht : t.val ∈ Y then x ⟨t.val,ht,t.property.2⟩ else 0
  map_add' x y := by funext t; by_cases ht : t.val ∈ Y <;> simp [ht] <;> rfl
  map_smul' c x := by funext t; by_cases ht : t.val ∈ Y <;> simp [ht] <;> rfl

theorem extend_incl (x : Fc V Y k → ℚ) (s : Fc V Y k) :
    extend h k x (incl h s) = x s := by
  simp [extend,incl,s.property.1]
  rfl

omit [Fintype V] in
theorem extend_missing (x : Fc V Y k → ℚ) (s : Fc V X k) (hs : s.val ∉ Y) :
    extend h k x s = 0 := by
  simp [extend,hs]

theorem extend_injective : Function.Injective (extend h k) := by
  intro x y he
  funext s
  rw [← extend_incl h x s, he, extend_incl]

omit [Fintype V] in
theorem extend_face {s : Finset V} (hs : s ∈ Y) :
    extend h k (faceVec Y k s) = faceVec X k s := by
  funext t
  by_cases ht : t.val ∈ Y
  · simp [extend,faceVec,ht]
  · have hn : t.val ≠ s := fun e ↦ ht (e.symm ▸ hs)
    simp [extend,faceVec,ht,hn]

theorem boundary (hY : IsCx Y) (k : ℕ) :
    bd V X k ∘ₗ extend h (k+1) = extend h k ∘ₗ bd V Y k := by
  apply face_ext
  intro s
  have hs := s.property.1
  have hc := s.property.2
  rw [LinearMap.comp_apply,LinearMap.comp_apply,extend_face h hs,bd_face (h hs) hc,
    bd_face hs hc,map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_smul,extend_face h (hY _ hs _ (erase_subset _ _))]

theorem equivariant (g : Equiv.Perm V) (hg : ∀ s ∈ Y, s.map g.toEmbedding ∈ Y) (k : ℕ) :
    gC X g k ∘ₗ extend h k = extend h k ∘ₗ gC Y g k := by
  apply face_ext
  intro s
  have hs := s.property.1
  have hc := s.property.2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extend_face h hs, gC_face g (h hs) hc,
    gC_face g hs hc,map_smul,extend_face h (hg _ hs)]

theorem isCycle (hY : IsCx Y) (x : Fc V Y k → ℚ) :
    extend h k x ∈ Z V X k ↔ x ∈ Z V Y k := by
  cases k with
  | zero => exact iff_of_true Submodule.mem_top Submodule.mem_top
  | succ k =>
    change bd V X k (extend h _ x) = 0 ↔ bd V Y k x = 0
    rw [show bd V X k (extend h _ x) = extend h _ (bd V Y k x) from
        LinearMap.congr_fun (boundary h hY k) x, ← map_zero (extend h k)]
    exact (extend_injective h).eq_iff

def cycles (h : Y ⊆ X) (hY : IsCx Y) (k : ℕ) : Z V Y k →ₗ[ℚ] Z V X k :=
  (extend h k).restrict (fun x hx ↦ (isCycle h hY x).mpr hx)

theorem cycle_injective (hY : IsCx Y) : Function.Injective (cycles h hY k) := by
  intro x y he
  exact Subtype.ext (extend_injective h (congrArg Subtype.val he))

theorem range_iff (hY : IsCx Y) (z : Z V X k) :
    z ∈ LinearMap.range (cycles h hY k) ↔ ∀ s : Fc V X k, s.val ∉ Y → z.val s = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ s hs
    exact extend_missing h y.val s hs
  · intro hz
    let x : Fc V Y k → ℚ := fun t ↦ z.val (incl h t)
    have he : extend h k x = z.val := by
      funext s
      by_cases hs : s.val ∈ Y
      · exact extend_incl h x ⟨s.val,hs,s.property.2⟩
      · rw [extend_missing h x s hs,hz s hs]
    exact ⟨⟨x,(isCycle h hY x).mp (he.symm ▸ z.property)⟩,Subtype.ext he⟩

end
end B7Ext
end

section

noncomputable section
namespace B7Integral
open F1 B3Deletion LCTRO Finset
variable {V : Type} [Fintype V] [LinearOrder V]
  {X : Finset (Finset V)} {n : ℕ}

abbrev deg (n : ℕ) : ℤ := (n : ℤ) - 1

omit [Fintype V] [LinearOrder V] in
theorem face (s : Finset V) :
    s ∈ faces X (deg n) ↔ s ∈ X ∧ s.card = n := by
  rw [Bridge.mem_faces',deg,sub_add_cancel,Nat.cast_inj]

theorem row (z : Finset V → ℤ) (hz : z ∈ supported X (deg n))
    (E : Finset V) (hE : E.card+1 = n) :
    (gbd z E : ℚ) = ∑ s : Fc V X n, bcoef s.val E * (z s.val : ℚ) := by
  rw [Bridge.gbd_eq_sum,Int.cast_sum]
  let f : Finset V → ℚ := fun s ↦
    (((∑ v ∈ s, if s.erase v = E then F1.sign s v else 0) * z s : ℤ) : ℚ)
  have hs : ∑ s ∈ faces X (deg n), f s = ∑ s, f s := by
    apply sum_subset (subset_univ _)
    intro s _ h
    unfold f
    rw [(Bridge.mem_suppGrade _ _ _).mp hz s h,mul_zero,Int.cast_zero]
  change ∑ s, f s = _
  rw [← hs]
  symm
  refine sum_bij (fun s _ ↦ s.val) (fun s _ ↦ (face _).mpr s.property)
    (fun a _ b _ h ↦ Subtype.ext h) ?_ ?_
  · intro s h
    exact ⟨⟨s,(face _).mp h⟩,mem_univ _,rfl⟩
  · intro s _
    unfold f
    rw [B7Ext.bcoef_sum _ _ (hE.trans s.property.2.symm),Int.cast_mul,Int.cast_sum]
    congr 1
    apply sum_congr rfl
    intro v _
    simp [eq_comm,B7Ext.posSign,F1.sign]

theorem rows (x : Fc V X n → ℚ) :
    x ∈ LCTRO.Z V X n ↔
      ∀ E ∈ X, E.card+1 = n → ∑ s, bcoef s.val E * x s = 0 := by
  cases n with
  | zero =>
    rw [LCTRO.Z]
    exact ⟨fun _ _ _ h ↦ by omega,fun _ ↦ Submodule.mem_top⟩
  | succ k =>
    rw [LCTRO.Z,LinearMap.mem_ker]
    constructor
    · intro h E he hc
      exact congrFun h ⟨E,he,Nat.succ.inj hc⟩
    · intro h
      funext E
      exact h E.val E.property.1 (congrArg Nat.succ E.property.2)

def j (X : Finset (Finset V)) (n : ℕ) :
    cycles X (deg n) →ₗ[ℤ] LCTRO.Z V X n where
  toFun z := ⟨fun s ↦ z.val s.val,(rows _).mpr (by
    intro E _ hc
    rw [← row z.val z.property.1 E hc,LinearMap.mem_ker.mp z.property.2]
    simp)⟩
  map_add' x y := Subtype.ext (funext fun _ ↦ Int.cast_add _ _)
  map_smul' k x := by
    apply Subtype.ext
    funext s
    change ((k * x.val s.val : ℤ) : ℚ) = k • (x.val s.val : ℚ)
    rw [Int.cast_mul,zsmul_eq_mul]

theorem apply_j (z : cycles X (deg n)) (s : Fc V X n) :
    (j X n z).val s = (z.val s.val : ℚ) := rfl

theorem injective (X : Finset (Finset V)) (n : ℕ) :
    Function.Injective (j X n) := by
  intro z y h
  apply Subtype.ext
  funext t
  by_cases ht : t ∈ faces X (deg n)
  · let s : Fc V X n := ⟨t,(face t).mp ht⟩
    exact Int.cast_injective (α := ℚ) (congrArg (fun c : LCTRO.Z V X n ↦ c.val s) h)
  · rw [(Bridge.mem_suppGrade _ _ _).mp z.property.1 _ ht,
        (Bridge.mem_suppGrade _ _ _).mp y.property.1 _ ht]

theorem integral (hX : IsComplex X) (x : LCTRO.Z V X n)
    (h : ∀ s, ∃ a : ℤ, (a : ℚ) = x.val s) :
    ∃ z, j X n z = x := by
  choose a ha using h
  let y : Finset V → ℤ := fun t ↦ if ht : t ∈ X ∧ t.card = n then a ⟨t,ht⟩ else 0
  have hy : y ∈ supported X (deg n) := by
    apply (Bridge.mem_suppGrade _ _ _).mpr
    intro s hs
    exact dite_eq_right (fun hh ↦ hs ((face _).mpr hh))
  have he : ∀ s : Fc V X n, (y s.val : ℚ) = x.val s := by
    intro s
    unfold y
    rw [dite_eq_left s.property]
    exact ha s
  have hb : gbd y = 0 := by
    funext E
    by_cases h₁ : E ∈ X
    · by_cases h₂ : E.card + 1 = n
      · apply Int.cast_injective (α := ℚ)
        rw [row y hy E h₂]
        simp only [he,(rows _).mp x.property E h₁ h₂,Pi.zero_apply,Int.cast_zero]
      · exact Chain.gbd_grade (deg n - 1) y (by rw [sub_add_cancel]; exact hy.2)
          E (by unfold deg; omega)
    · exact Chain.gbd_supp X hX y hy.1 E h₁
  exact ⟨⟨y,hy,LinearMap.mem_ker.mpr hb⟩,Subtype.ext (funext he)⟩

theorem full (hX : IsComplex X) (x : LCTRO.Z V X n) :
    ∃ (m : ℤ) (z : cycles X (deg n)), m ≠ 0 ∧ j X n z = m • x := by
  let d : Fc V X n → ℕ := fun s ↦ (x.val s).den
  let N := ∏ s, d s
  have hN : N ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ ↦ Rat.den_ne_zero _)
  refine ⟨N,?_⟩
  have h : ∀ s, ∃ a : ℤ, (a : ℚ) = ((N : ℤ) • x).val s := by
    intro s
    obtain ⟨k,hk⟩ : d s ∣ N := dvd_prod_of_mem d (mem_univ s)
    refine ⟨(k : ℤ) * (x.val s).num,?_⟩
    change _ = (N : ℤ) • x.val s
    rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,hk,Nat.cast_mul,
      mul_comm ((d s : ℕ) : ℚ),mul_assoc]
    rw [← Rat.den_mul_eq_num]
  obtain ⟨z,hz⟩ := integral hX _ h
  exact ⟨z,by exact_mod_cast hN,hz⟩

set_option pp.fullNames true
end B7Integral
end
end

section

noncomputable section
open Finset Module
namespace B7Cyclic

section Average
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def average (f : End K V) (r : ℕ) : End K V :=
  (r : K)⁻¹ • ∑ i ∈ range r, f ^ i

def fixedRank (f : End K V) (e : ℕ) : ℕ :=
  finrank K (LinearMap.ker (f ^ e - 1))

theorem isProj_average {f : End K V} {r : ℕ} (hr : 0 < r) (hf : f ^ r = 1) :
    LinearMap.IsProj (LinearMap.ker (f - 1)) (average f r) := by
  have nz : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  constructor
  · intro x
    rw [LinearMap.mem_ker, ← End.mul_apply, average, mul_smul_comm, mul_geom_sum,
      hf, sub_self, smul_zero, LinearMap.zero_apply]
  · intro x hx
    have h : f x = x := by
      simpa only [LinearMap.mem_ker, LinearMap.sub_apply, End.one_apply, sub_eq_zero] using hx
    rw [average, LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [End.pow_apply, Function.iterate_fixed h, sum_const, card_range,
      ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ nz]

theorem sum_trace_pow [FiniteDimensional K V] {f : End K V} {r : ℕ}
    (hr : 0 < r) (hf : f ^ r = 1) :
    ∑ a ∈ range r, LinearMap.trace K V (f ^ a) =
      (r : K) * (finrank K (LinearMap.ker (f - 1)) : K) := by
  have h := (isProj_average hr hf).trace
  rw [average, map_smul, map_sum, smul_eq_mul] at h
  exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hr.ne')).mp h

end Average

section Fourier
variable {K : Type*} [Field K] {r : ℕ} {z : K}

theorem phase_sum (hz : IsPrimitiveRoot z r) {a b : ℕ} (ha : a < r) (hb : b < r) :
    ∑ i ∈ range r, ((z ^ a)⁻¹) ^ i * (z ^ b) ^ i = if b = a then (r : K) else 0 := by
  have nz : z ≠ 0 := hz.ne_zero (by omega)
  simp_rw [← mul_pow]
  split
  next e =>
    subst b
    simp [inv_mul_cancel₀ (pow_ne_zero a nz)]
  next h =>
    have ne : (z ^ a)⁻¹ * z ^ b ≠ 1 := by
      intro he
      apply h
      apply hz.pow_inj hb ha
      simpa using (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero a nz)).mp he
    have hp (j : ℕ) : (z ^ j) ^ r = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have h0 := geom_sum_mul ((z ^ a)⁻¹ * z ^ b) r
    rw [mul_pow, inv_pow, hp, hp, inv_one, one_mul, sub_self] at h0
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr ne)

theorem fourier_recover (hz : IsPrimitiveRoot z r) (t : ℕ → K) {a : ℕ} (ha : a < r) :
    ∑ i ∈ range r, ((z ^ a)⁻¹) ^ i * (∑ j ∈ range r, (z ^ j) ^ i * t j) =
      (r : K) * t a := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
  · rw [phase_sum hz ha ha, ite_eq_left rfl]
  · intro j hj hne
    rw [phase_sum hz ha (mem_range.mp hj), ite_eq_right hne, zero_mul]

variable [CharZero K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem weighted_trace {f : End K V} (hr : 0 < r) (hf : f ^ r = 1)
    (hz : IsPrimitiveRoot z r) (i : ℕ) :
    ∑ j ∈ range r, (z ^ j) ^ i * LinearMap.trace K V (f ^ j) =
      (r : K) * (finrank K (LinearMap.ker (z ^ i • f - 1)) : K) := by
  have hp : (z ^ i • f) ^ r = 1 := by
    rw [smul_pow, hf, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, one_smul]
  rw [← sum_trace_pow hr hp]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [smul_pow, map_smul, smul_eq_mul, ← pow_mul, Nat.mul_comm j i, pow_mul]

theorem trace_pow_of_phase [Algebra ℚ K] {f : End K V}
    (hr : 1 < r) (hf : f ^ r = 1) (hz : IsPrimitiveRoot z r)
    (σ : K ≃ₐ[ℚ] K) {a : ℕ} (ha : a < r) (hs : σ z = z ^ a) :
    LinearMap.trace K V (f ^ a) = σ (LinearMap.trace K V f) := by
  let t := fun j : ℕ ↦ LinearMap.trace K V (f ^ j)
  have h1 := fourier_recover hz t hr
  have h2 := fourier_recover hz t ha
  dsimp only [t] at h1 h2
  simp_rw [weighted_trace (by omega) hf hz] at h1 h2
  apply mul_left_cancel₀ (show (r : K) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
  rw [← h2]
  simpa only [map_sum, map_mul, map_inv₀, map_pow, map_natCast, pow_one, hs] using
    congrArg σ h1

end Fourier

section Rational
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem trace_pow_coprime {f : End ℚ V} {r a : ℕ} (hr : 0 < r) (hf : f ^ r = 1)
    (ha : a < r) (hc : Nat.Coprime r a) :
    LinearMap.trace ℚ V (f ^ a) = LinearMap.trace ℚ V f := by
  by_cases h : r = 1
  · subst r
    rw [pow_one] at hf
    rw [hf, one_pow]
  let : NeZero r := ⟨hr.ne'⟩
  let L := CyclotomicField r ℚ
  have : NeZero (r : ℚ) := ⟨Nat.cast_ne_zero.mpr hr.ne'⟩
  have : IsCyclotomicExtension {r} ℚ L := CyclotomicField.isCyclotomicExtension r ℚ
  have ir := Polynomial.cyclotomic.irreducible_rat hr
  let u := ZMod.unitOfCoprime a hc.symm
  let σ := (IsCyclotomicExtension.autEquivPow L ir).symm u
  have hs := IsCyclotomicExtension.autEquivPow_symm_apply_zeta L ir u
  rw [show (u : ZMod r) = (a : ZMod r) from ZMod.coe_unitOfCoprime _ _,
    ZMod.val_natCast_of_lt ha] at hs
  have hp : (f.baseChange L) ^ r = 1 := by
    rw [← LinearMap.baseChange_pow, hf, LinearMap.baseChange_one]
  have ht := trace_pow_of_phase (by omega) hp (IsCyclotomicExtension.zeta_spec r ℚ L) σ ha hs
  rw [← LinearMap.baseChange_pow, LinearMap.trace_baseChange, LinearMap.trace_baseChange,
    σ.commutes] at ht
  exact (algebraMap ℚ L).injective ht

end Rational

section Sieve

theorem multiples {r e : ℕ} (he : 0 < e) (hed : e ∣ r) (t : ℕ → ℚ) :
    ∑ i ∈ range (r / e), t (e * i) = ∑ a ∈ range r with e ∣ a, t a := by
  have h (i : ℕ) : e * i < r ↔ i < r / e := by
    calc
      e * i < r ↔ e * i < e * (r / e) := by rw [Nat.mul_div_cancel' hed]
      _ ↔ _ := Nat.mul_lt_mul_left he
  refine sum_bij (fun i _ ↦ e * i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((h i).mpr (mem_range.mp hi)), dvd_mul_right _ _⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left he hij
  · intro a ha
    obtain ⟨h1, i, rfl⟩ := mem_filter.mp ha
    exact ⟨i, mem_range.mpr ((h i).mp (mem_range.mp h1)), rfl⟩

theorem mobius_indicator {r : ℕ} (hr : 0 < r) (a : ℕ) :
    ∑ e ∈ r.divisors with e ∣ a, (ArithmeticFunction.moebius e : ℚ) =
      if Nat.Coprime r a then 1 else 0 := by
  have hdiv : r.divisors.filter (· ∣ a) = (Nat.gcd r a).divisors := by
    ext e
    simp [Nat.mem_divisors, hr.ne', (Nat.gcd_pos_of_pos_left a hr).ne', Nat.dvd_gcd_iff]
  rw [hdiv, ← Int.cast_sum]
  have h := ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius)
    (x := Nat.gcd r a)
  rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [Nat.Coprime]

theorem mobius_sieve {r : ℕ} (hr : 0 < r) (t : ℕ → ℚ) :
    ∑ e ∈ r.divisors, (ArithmeticFunction.moebius e : ℚ) *
      (∑ i ∈ range (r / e), t (e * i)) =
        ∑ a ∈ range r with Nat.Coprime r a, t a := by
  calc
    _ = ∑ e ∈ r.divisors, ∑ a ∈ range r,
        (if e ∣ a then (ArithmeticFunction.moebius e : ℚ) else 0) * t a := by
      refine sum_congr rfl fun e he ↦ ?_
      rw [multiples (Nat.pos_of_mem_divisors he) (Nat.dvd_of_mem_divisors he), mul_sum, sum_filter]
      simp only [ite_mul, zero_mul]
    _ = _ := by
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_mul, ← sum_filter, mobius_indicator hr, ite_mul, one_mul, zero_mul]

def recover (r : ℕ) (q : ℕ → ℕ) : ℚ :=
  (∑ e ∈ r.divisors, (ArithmeticFunction.moebius e : ℚ) * (↑(r / e) * (q e : ℚ))) /
    (r.totient : ℚ)

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem trace_eq_recover {f : End ℚ V} {r : ℕ} (hr : 0 < r) (hf : f ^ r = 1) :
    LinearMap.trace ℚ V f = recover r (fixedRank f) := by
  unfold recover
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hr).ne'), mul_comm]
  let t := fun a : ℕ ↦ LinearMap.trace ℚ V (f ^ a)
  have hp (e : ℕ) (he : e ∈ r.divisors) :
      ∑ i ∈ range (r / e), t (e * i) = (↑(r / e) : ℚ) * (fixedRank f e : ℚ) := by
    have hn := Nat.pos_of_mem_divisors he
    have hd := Nat.dvd_of_mem_divisors he
    have hfe : (f ^ e) ^ (r / e) = 1 := by rw [← pow_mul, Nat.mul_div_cancel' hd, hf]
    simp only [t, pow_mul, fixedRank]
    exact sum_trace_pow (Nat.div_pos (Nat.le_of_dvd hr hd) hn) hfe
  calc
    _ = ∑ a ∈ range r with Nat.Coprime r a, t a := by
      rw [Nat.totient_eq_card_coprime, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun a ha ↦ ?_
      exact (trace_pow_coprime hr hf (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2).symm
    _ = _ := by
      rw [← mobius_sieve hr]
      refine sum_congr rfl fun e he ↦ ?_
      rw [hp e he]

end Sieve

end B7Cyclic
end
end

section

noncomputable section
open Module Finset
open scoped TensorProduct
namespace B7Cyclic

section Affine
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem level_one_dimension [FiniteDimensional ℝ V] {s : Set V} (hn : s.Nonempty)
    (l : V →ₗ[ℝ] ℝ) (hl : ∀ x ∈ s, l x = 1) :
    finrank ℝ (Submodule.span ℝ s) = finrank ℝ (vectorSpan ℝ s) + 1 := by
  obtain ⟨p,hp⟩ := hn
  have v_le (P : Submodule ℝ V) (hP : ∀ x ∈ s, x - p ∈ P) : vectorSpan ℝ s ≤ P := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact hP x hx
  have hker : vectorSpan ℝ s ≤ LinearMap.ker l := by
    apply v_le
    intro x hx
    rw [LinearMap.mem_ker, map_sub, hl x hx, hl p hp, sub_self]
  have hne : p ∉ vectorSpan ℝ s := by
    intro h
    exact one_ne_zero ((hl p hp).symm.trans (LinearMap.mem_ker.mp (hker h)))
  have heq : Submodule.span ℝ s = vectorSpan ℝ s ⊔ Submodule.span ℝ {p} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ (Submodule.span_mono
      (Set.singleton_subset_iff.mpr hp)))
    · intro x hx
      exact Submodule.mem_sup.mpr ⟨x - p, vsub_mem_vectorSpan ℝ hx hp, p,
        Submodule.subset_span (Set.mem_singleton _), sub_add_cancel x p⟩
    · exact v_le _ fun x hx ↦ Submodule.sub_mem _ (Submodule.subset_span hx)
        (Submodule.subset_span hp)
  rw [heq, Submodule.finrank_sup_span_singleton hne]

structure Mark (V : Type*) [AddCommGroup V] [Module ℝ V] where
  carrier : Set V
  nonempty : carrier.Nonempty
  convex : Convex ℝ carrier
  spanning : Submodule.span ℝ carrier = ⊤
  level : V →ₗ[ℝ] ℝ
  level_one : ∀ x ∈ carrier, level x = 1

namespace Mark

variable (B : Mark V) {g : End ℝ V} {r : ℕ}

def slice (g : End ℝ V) : Set V := {x | x ∈ B.carrier ∧ g x = x}

def q (g : End ℝ V) (e : ℕ) : ℕ := finrank ℝ (vectorSpan ℝ (B.slice (g ^ e))) + 1

theorem slice_image (hr : 0 < r) (hg : g ^ r = 1) (hs : Set.MapsTo g B.carrier B.carrier) :
    B.slice g = (average g r) '' B.carrier := by
  have h := isProj_average hr hg
  ext x
  constructor
  · rintro ⟨hx,hfx⟩
    refine ⟨x,hx,h.map_id x ?_⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, End.one_apply, hfx, sub_self]
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_, ?_⟩
    · rw [average, LinearMap.smul_apply, LinearMap.sum_apply, smul_sum]
      apply B.convex.sum_mem
      · intro i _
        exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')]
      · intro i _
        rw [End.pow_apply]
        exact hs.iterate i hy
    · simpa only [LinearMap.mem_ker, LinearMap.sub_apply, End.one_apply, sub_eq_zero] using
        h.map_mem y

theorem span_slice (hr : 0 < r) (hg : g ^ r = 1) (hs : Set.MapsTo g B.carrier B.carrier) :
    Submodule.span ℝ (B.slice g) = LinearMap.ker (g - 1) := by
  rw [B.slice_image hr hg hs, ← Submodule.map_span, B.spanning, Submodule.map_top,
    (isProj_average hr hg).range]

theorem fixedRank_eq_q [FiniteDimensional ℝ V] (hr : 0 < r) (hg : g ^ r = 1)
    (hs : Set.MapsTo g B.carrier B.carrier) (e : ℕ) : fixedRank g e = B.q g e := by
  have hp : (g ^ e) ^ r = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hg, one_pow]
  have he : Set.MapsTo (g ^ e) B.carrier B.carrier := by
    intro x hx
    rw [End.pow_apply]
    exact hs.iterate e hx
  have hn : (B.slice (g ^ e)).Nonempty := by
    rw [B.slice_image hr hp he]
    exact B.nonempty.image _
  rw [fixedRank, ← B.span_slice hr hp he, q]
  exact level_one_dimension hn B.level fun x hx ↦ B.level_one x hx.1

end Mark
end Affine

section Extension

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {f : End ℚ V} {g : End ℝ W} {r : ℕ}

omit [FiniteDimensional ℚ V] [FiniteDimensional ℝ W] in
theorem transported_period (E : ℝ ⊗[ℚ] V ≃ₗ[ℝ] W)
    (hE : g = E.conjRingEquiv (f.baseChange ℝ)) (hf : f ^ r = 1) : g ^ r = 1 := by
  rw [hE, ← map_pow, ← LinearMap.baseChange_pow, hf, LinearMap.baseChange_one, map_one]

omit [FiniteDimensional ℝ W] in
theorem transported_trace (E : ℝ ⊗[ℚ] V ≃ₗ[ℝ] W)
    (hE : g = E.conjRingEquiv (f.baseChange ℝ)) (a : ℕ) :
    LinearMap.trace ℝ W (g ^ a) = algebraMap ℚ ℝ (LinearMap.trace ℚ V (f ^ a)) := by
  rw [hE, ← map_pow, ← LinearMap.baseChange_pow, ← LinearMap.trace_baseChange]
  exact LinearMap.trace_conj' _ E

theorem transported_rank (E : ℝ ⊗[ℚ] V ≃ₗ[ℝ] W)
    (hE : g = E.conjRingEquiv (f.baseChange ℝ)) (hr : 0 < r) (hf : f ^ r = 1) (e : ℕ) :
    fixedRank f e = fixedRank g e := by
  have hp : (f ^ e) ^ r = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hf, one_pow]
  have hEe : g ^ e = E.conjRingEquiv ((f ^ e).baseChange ℝ) := by
    rw [hE, ← map_pow, LinearMap.baseChange_pow]
  have hm := congrArg (algebraMap ℚ ℝ) (sum_trace_pow hr hp)
  simp only [map_sum, map_mul, map_natCast, ← transported_trace E hEe] at hm
  rw [sum_trace_pow hr (transported_period E hEe hp)] at hm
  exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne') hm.symm)

theorem Mark.trace_eq_affine (B : Mark W) (E : ℝ ⊗[ℚ] V ≃ₗ[ℝ] W)
    (hE : g = E.conjRingEquiv (f.baseChange ℝ)) (hr : 0 < r) (hf : f ^ r = 1)
    (hs : Set.MapsTo g B.carrier B.carrier) :
    LinearMap.trace ℚ V f = recover r (B.q g) := by
  have heq : fixedRank f = B.q g := funext fun e ↦
    (transported_rank E hE hr hf e).trans (B.fixedRank_eq_q hr (transported_period E hE hf) hs e)
  rw [trace_eq_recover hr hf, heq]

end Extension

/-- The Möbius transform for a two-power period only uses q₁ and q₂. -/
theorem recover_two_power (k : ℕ) (q : ℕ → ℕ) :
    recover (2 ^ (k + 1)) q = 2 * (q 1 : ℚ) - (q 2 : ℚ) := by
  have h0 (x : ℕ) : ArithmeticFunction.moebius (2 ^ (x + 1 + 1)) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by omega), ite_eq_right (by omega)]
  have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
  have nz : ((2 ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  rw [recover, Nat.sum_divisors_prime_pow Nat.prime_two, sum_range_succ', sum_range_succ',
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp only [h0, Int.cast_zero, zero_mul, sum_const_zero, zero_add, pow_zero, pow_one,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    Nat.div_one, h2, Int.cast_neg, Int.cast_one, one_mul, show 2 - 1 = 1 by decide, Nat.mul_one]
  rw [div_eq_iff nz]
  push_cast
  ring

theorem sign_sq (d : ℤ) : (-1 : ℚ) ^ d * (-1 : ℚ) ^ d = 1 := by
  rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]

theorem calibrate (d : ℤ) (aFacet a delta : ℚ)
    (hF : aFacet = (-1 : ℚ) ^ d * 1) (h : a = (-1 : ℚ) ^ d * delta) :
    (aFacet = 1 ∨ aFacet = -1) ∧ delta = aFacet * a := by
  rw [hF, mul_one, h, ← mul_assoc, sign_sq, one_mul]
  refine ⟨?_, rfl⟩
  rcases Int.even_or_odd d with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

namespace Mark
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {f : End ℚ V} {g : End ℝ W} {r D j delta : ℕ}

theorem trace_formula (B : Mark W) (E : ℝ ⊗[ℚ] V ≃ₗ[ℝ] W)
    (hE : g = E.conjRingEquiv (f.baseChange ℝ)) (hr : 0 < r) (hf : f ^ r = 1)
    (hs : Set.MapsTo g B.carrier B.carrier)
    (ht : LinearMap.trace ℚ V f = (-1 : ℚ) ^ ((D : ℤ) - j) * (delta : ℚ)) :
    (delta : ℚ) = (-1 : ℚ) ^ ((D : ℤ) - j) * recover r (B.q g) := by
  rw [← B.trace_eq_affine E hE hr hf hs, ht, ← mul_assoc, sign_sq, one_mul]

theorem two_power (B : Mark W) (E : ℝ ⊗[ℚ] V ≃ₗ[ℝ] W)
    (hE : g = E.conjRingEquiv (f.baseChange ℝ)) (k : ℕ) (hf : f ^ (2 ^ (k + 1)) = 1)
    (hs : Set.MapsTo g B.carrier B.carrier)
    (ht : LinearMap.trace ℚ V f = (-1 : ℚ) ^ ((D : ℤ) - j) * (delta : ℚ)) :
    (delta : ℚ) = (-1 : ℚ) ^ ((D : ℤ) - j) * (2 * (B.q g 1 : ℚ) - (B.q g 2 : ℚ)) := by
  rw [B.trace_formula E hE (pow_pos (by decide) _) hf hs ht, recover_two_power]

theorem involution (B : Mark W) (E : ℝ ⊗[ℚ] V ≃ₗ[ℝ] W)
    (hE : g = E.conjRingEquiv (f.baseChange ℝ)) (hf : f ^ 2 = 1)
    (hs : Set.MapsTo g B.carrier B.carrier)
    (ht : LinearMap.trace ℚ V f = (-1 : ℚ) ^ ((D : ℤ) - j) * (delta : ℚ)) (hDj : D = j) :
    (delta : ℚ) = 2 * (finrank ℝ (vectorSpan ℝ (B.slice g)) : ℚ) -
      (finrank ℝ (vectorSpan ℝ B.carrier) : ℚ) + 1 := by
  have h2 : B.slice (g ^ 2) = B.carrier := by
    rw [transported_period E hE hf]
    ext
    simp [slice]
  have h := B.two_power E hE 0 hf hs ht
  rw [hDj, sub_self, zpow_zero, one_mul, q, pow_one, q, h2] at h
  rw [h]
  push_cast
  ring

theorem calibrated {V' W' : Type*} [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
    [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W']
    (B : Mark W) (C : Mark W') (E : ℝ ⊗[ℚ] V ≃ₗ[ℝ] W) (E' : ℝ ⊗[ℚ] V' ≃ₗ[ℝ] W')
    {f' : End ℚ V'} {g' : End ℝ W'} (hr : 0 < r)
    (hE : g = E.conjRingEquiv (f.baseChange ℝ)) (hf : f ^ r = 1)
    (hs : Set.MapsTo g B.carrier B.carrier)
    (hE' : g' = E'.conjRingEquiv (f'.baseChange ℝ)) (hf' : f' ^ r = 1)
    (hs' : Set.MapsTo g' C.carrier C.carrier)
    (ht : LinearMap.trace ℚ V f = (-1 : ℚ) ^ ((D : ℤ) - j) * (delta : ℚ))
    (ht' : LinearMap.trace ℚ V' f' = (-1 : ℚ) ^ ((D : ℤ) - j) * (1 : ℚ)) :
    (recover r (C.q g') = 1 ∨ recover r (C.q g') = -1) ∧
      (delta : ℚ) = recover r (C.q g') * recover r (B.q g) := by
  rw [← B.trace_eq_affine E hE hr hf hs, ← C.trace_eq_affine E' hE' hr hf' hs']
  exact calibrate _ _ _ _ ht' ht

end Mark

end B7Cyclic
end
end

section

noncomputable section
open F1 Finset LLLATL
namespace B7Fixed
variable {V W : Type} [LinearOrder V] [LinearOrder W]
  {X : Finset (Finset V)} {T : Finset (Finset W)} {A : Finset W} {σ : Finset V}

def onLink (g : SimplicialInvolution X) (h : σ.map g.perm.toEmbedding = σ) :
    SimplicialInvolution (link X σ) where
  perm := g.perm
  twice := g.twice
  preserves := by
    intro s hs
    obtain ⟨hx,hd,hu⟩ : s ∈ X ∧ Disjoint s σ ∧ s ∪ σ ∈ X := mem_filter.mp hs
    have he := g.preserves _ hu
    rw [map_union,h] at he
    refine mem_filter.mpr ⟨g.preserves _ hx,?_,he⟩
    simpa only [h] using (Finset.disjoint_map g.perm.toEmbedding).mpr hd

theorem erase_mark {s : Finset V} (hX : IsComplex X) (hs : s ∈ X) (hl : σ ⊂ s) :
    s \ σ ∈ link X σ ∧ (s \ σ).Nonempty :=
  ⟨mem_filter.mpr ⟨hX.2 _ hs _ sdiff_subset, disjoint_sdiff.symm, by
     rw [sdiff_union_of_subset hl.1]; exact hs⟩, sdiff_nonempty.mpr hl.2⟩

theorem add_mark (s : FacePoset (link T A)) :
    s.val ∪ A ∈ T ∧ A ⊂ s.val ∪ A := by
  obtain ⟨_,hd,hu⟩ : s.val ∈ T ∧ Disjoint s.val A ∧ s.val ∪ A ∈ T :=
    mem_filter.mp s.property.1
  obtain ⟨a,ha⟩ := s.property.2
  exact ⟨hu,subset_union_right, fun h ↦ disjoint_left.mp hd ha (h (mem_union_left _ ha))⟩

theorem shift_order {s t : Finset V} (hs : σ ⊆ s) (ht : σ ⊆ t) :
    s \ σ ⊆ t \ σ ↔ s ⊆ t := by
  refine ⟨fun h ↦ ?_,fun h ↦ sdiff_subset_sdiff h Subset.rfl⟩
  have e := union_subset_union h (Subset.refl σ)
  rwa [sdiff_union_of_subset hs,sdiff_union_of_subset ht] at e

theorem join_order (s t : FacePoset (link T A)) :
    s.val ∪ A ⊆ t.val ∪ A ↔ s ≤ t := by
  have e := shift_order (show A ⊆ s.val ∪ A from subset_union_right)
    (show A ⊆ t.val ∪ A from subset_union_right)
  rw [union_sdiff_cancel_right (mem_filter.mp s.property.1).2.1,
    union_sdiff_cancel_right (mem_filter.mp t.property.1).2.1] at e
  exact e.symm

theorem order (hX : IsComplex X) (hT : IsComplex T)
    (g : SimplicialInvolution X) (h : σ.map g.perm.toEmbedding = σ)
    (R : Finset W → Finset V → Prop)
    (rl : R A σ) (fwd : ∀ s ∈ T, ∃ t, t ∈ X ∧ t.map g.perm.toEmbedding = t ∧ R s t)
    (rev : ∀ t ∈ X, t.map g.perm.toEmbedding = t → ∃ s ∈ T, R s t)
    (mono : ∀ {s t S U}, R s S → R t U → (s ⊆ t ↔ S ⊆ U)) :
    Nonempty (FacePoset (link T A) ≃o StableFacePoset (onLink g h)) := by
  choose b hb using fun s : FacePoset (link T A) ↦ fwd _ (add_mark s).1
  have strict (s) : σ ⊂ b s :=
    ⟨(mono rl (hb s).2.2).mp (add_mark s).2.1,
      fun e ↦ (add_mark s).2.2 ((mono (hb s).2.2 rl).mpr e)⟩
  let f (s : FacePoset (link T A)) : StableFacePoset (onLink g h) :=
    ⟨b s \ σ,(erase_mark hX (hb s).1 (strict s)).1,
      (erase_mark hX (hb s).1 (strict s)).2,by
        change (b s \ σ).map g.perm.toEmbedding = _
        rw [Finset.map_sdiff,(hb s).2.1,h]⟩
  have inc (s t) : f s ≤ f t ↔ s ≤ t := by
    change b s \ σ ⊆ b t \ σ ↔ s ≤ t
    rw [shift_order (strict s).1 (strict t).1,← mono (hb s).2.2 (hb t).2.2,
      join_order]
  have inj : Function.Injective f := fun x y e ↦
    le_antisymm ((inc x y).mp e.le) ((inc y x).mp e.ge)
  have surj : Function.Surjective f := by
    intro t
    let z : FacePoset (link X σ) := ⟨t.val,t.property.1,t.property.2.1⟩
    have ez : t.val.map g.perm.toEmbedding = t.val := t.property.2.2
    obtain ⟨s,hs,hrs⟩ := rev (t.val ∪ σ) (add_mark z).1 (by rw [map_union,ez,h])
    have lt : A ⊂ s := ⟨(mono rl hrs).mpr (add_mark z).2.1,
      fun e ↦ (add_mark z).2.2 ((mono hrs rl).mp e)⟩
    let x : FacePoset (link T A) := ⟨s \ A,erase_mark hT hs lt⟩
    have e : x.val ∪ A = s := sdiff_union_of_subset lt.1
    have be : b x = t.val ∪ σ := Finset.Subset.antisymm
      ((mono (hb x).2.2 hrs).mp e.le) ((mono hrs (hb x).2.2).mp e.ge)
    refine ⟨x,Subtype.ext ?_⟩
    change b x \ σ = t.val
    rw [be,union_sdiff_cancel_right (mem_filter.mp t.property.1).2.1]
  exact ⟨{toEquiv := Equiv.ofBijective f ⟨inj,surj⟩, map_rel_iff' := fun {a b} ↦ inc a b}⟩
open LCTRO B7Relative
section
variable [Fintype V]

theorem presents (hX : IsComplex X) (hT : IsComplex T)
    (g : SimplicialInvolution X) (e : Finset V ↪ W)
    (he : T = (K X g.perm).map (mapEmbedding e).toEmbedding)
    {A : Finset (Finset V)} (ha : A ∈ K X g.perm)
    (hs : ∀ t ∈ X, t.map g.perm.toEmbedding = t →
      ∃ B, B ∈ K X g.perm ∧ U B = t) :
    PresentsFixedComplex (onLink g (union_stable ha)) (link T (A.map e)) := by
  have ham : A.map e ∈ T := by
    rw [he]
    exact mem_map.mpr ⟨_,ha,rfl⟩
  constructor
  · constructor
    · exact mem_filter.mpr ⟨hT.1, disjoint_empty_left _, by rw [empty_union]; exact ham⟩
    · intro s ht t h
      obtain ⟨hx,hd,hu⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hT.2 _ hx _ h,disjoint_of_subset_left h hd,
        hT.2 _ hu _ (union_subset_union h Subset.rfl)⟩
  · let R (s : Finset W) (t : Finset V) := ∃ B ∈ K X g.perm, B.map e = s ∧ U B = t
    refine order hX hT g _ R ⟨A,ha,rfl,rfl⟩ ?_ ?_ ?_
    · intro s h
      rw [he] at h
      obtain ⟨B,hB,rfl⟩ := mem_map.mp h
      exact ⟨U B,(HXLTJAux.mem_KT.mp hB).2,union_stable hB, B,hB,rfl,rfl⟩
    · intro t ht h
      obtain ⟨B,hB,rfl⟩ := hs _ ht h
      exact ⟨B.map e,by rw [he]; exact mem_map.mpr ⟨_,hB,rfl⟩,B,hB,rfl,rfl⟩
    · rintro _ _ _ _ ⟨B,hB,rfl,rfl⟩ ⟨C,hC,rfl,rfl⟩
      rw [map_subset_map,union_reflects hB hC]
end

set_option pp.fullNames true
end B7Fixed
end
end

section

noncomputable section
open F1 Finset LLLATL B7Relative
namespace B7Parity
variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}
  (g : SimplicialInvolution X) {s t σ : Finset V}

theorem cast (s : Finset V) :
    (orientation g s : ℚ) = LCTRO.osign g.perm s := by
  rw [B7Ext.osign_prod,orientation]
  simp only [Int.cast_prod,inversionFactor,B7Ext.pairSign,apply_ite,Int.cast_neg,Int.cast_one]

theorem shuffle (hd : Disjoint s t) :
    orientation g (s ∪ t) =
    orientation g s * orientation g t * theta s t *
      theta (s.map g.perm.toEmbedding) (t.map g.perm.toEmbedding) := by
  induction s using Finset.induction_on with
  | empty => simp [theta,orientation]
  | @insert v s hv ih =>
    obtain ⟨ht,hd⟩ := disjoint_insert_left.mp hd
    have hn : g.perm v ∉ s.map g.perm.toEmbedding := by
      simpa only [mem_map_equiv,Equiv.symm_apply_apply] using hv
    rw [insert_union,orientation_insert _ _ _ (by simp [hv,ht]),ih hd,
      map_union,Chain.sign_union s t v hd,Chain.sign_union _ _ _
        ((disjoint_map _).mpr hd),orientation_insert _ _ _ hv,
      Chain.theta_insert_left _ _ _ hv,map_insert]
    rw [show g.perm.toEmbedding v = g.perm v from rfl,Chain.theta_insert_left _ _ _ hn]
    ring

theorem stable_mul (hd : Disjoint s t)
    (hs : s.map g.perm.toEmbedding = s) (ht : t.map g.perm.toEmbedding = t) :
    orientation g (s ∪ t) = orientation g s * orientation g t := by
  rw [shuffle g hd,hs,ht,mul_assoc _ (theta _ _) _,B7Rel.theta_sq,mul_one]

theorem link_factor (hσ : σ.map g.perm.toEmbedding = σ) (hd : Disjoint s σ) :
    orientation g (s ∪ σ) * theta (s.map g.perm.toEmbedding) σ =
      orientation g σ * (theta s σ * orientation (B7Fixed.onLink g hσ) s) := by
  rw [shuffle g hd,hσ,mul_assoc _ (theta _ _) _,B7Rel.theta_sq,mul_one]
  change _ = orientation g σ * (theta s σ * orientation g s)
  ring

section
open LCTRO
variable [Fintype V] {A : Finset (Finset V)}

theorem single (x : V) : orientation g {x} = 1 := by simp [orientation,inversionFactor]

theorem orbit_eq (x : V) : orbit g.perm x = {x,g.perm x} := by
  ext y
  simp only [orbit,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with e|e
      · exact Or.inr (congrArg g.perm e)
      · exact Or.inl ((congrArg g.perm e).trans (g.twice _))
  · rintro (rfl|rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl

theorem on_orbit (x : V) :
    orientation g (orbit g.perm x) =
      ((Int.negOnePow ((orbit g.perm x).card - (1 : ℤ))) : ℤ) := by
  rw [orbit_eq]
  by_cases h : x = g.perm x
  · rw [← h]
    simp [single]
  · have e := g.twice x
    have hc : ({x,g.perm x} : Finset V).card = 2 := by simp [h]
    rw [hc,orientation_insert _ _ _ (by simp [h]),single,map_singleton,
      show g.perm.toEmbedding (g.perm x) = x from e]
    rcases lt_or_gt_of_ne h with hx|hx <;>
      norm_num [sign_as_prod,hx,hx.asymm,Int.negOnePow]

theorem on_union (hX : IsComplex X) (hA : A ∈ K X g.perm) :
    orientation g (U A) = (Int.negOnePow ((U A).card - (A.card : ℤ)) : ℤ) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [U,orientation]
  | @insert O A hn ih =>
    have ha := orbit_faces (g := g.perm) hX.2 _ hA _ (subset_insert O A)
    have ho := orbit_faces (g := g.perm) hX.2 _ hA _ (singleton_subset_iff.mpr (mem_insert_self O A))
    have hO : O.map g.perm.toEmbedding = O := by
      simpa [U] using union_stable ho
    have hd : Disjoint O (U A) := by
      obtain ⟨⟨x,rfl⟩,_⟩ := HXLTJAux.mem_atomsT.mp ((HXLTJAux.mem_KT.mp ho).1 (mem_singleton_self _))
      apply disjoint_left.mpr
      intro y hy he
      have e := orbit_of_member ha he
      have hxy : g.perm.SameCycle x y := by
        simpa only [orbit,mem_filter,mem_univ,true_and] using hy
      have hq : orbit g.perm y = orbit g.perm x := by
        ext z
        simp only [orbit,mem_filter,mem_univ,true_and]
        exact ⟨hxy.trans,hxy.symm.trans⟩
      exact hn (hq ▸ e)
    have hu : U (insert O A) = O ∪ U A := by
      ext x
      rw [mem_union]
      simp [U]
    obtain ⟨⟨x,hx⟩,_⟩ := HXLTJAux.mem_atomsT.mp ((HXLTJAux.mem_KT.mp ho).1 (mem_singleton_self _))
    rw [hu,stable_mul g hd hO (union_stable ha),ih ha,card_union_of_disjoint hd,card_insert_of_notMem hn]
    rw [← hx,on_orbit]
    rw [show ((↑((orbit g.perm x).card + (U A).card) : ℤ) - ↑(A.card+1)) =
      ((orbit g.perm x).card - (1 : ℤ)) + ((U A).card - (A.card : ℤ)) by omega,
      Int.negOnePow_add]
    rfl

end

theorem cancel (n j c b : ℕ) :
    (Int.negOnePow ((n:ℤ)-j) : ℤ) * (Int.negOnePow ((c:ℤ)-b) : ℤ) =
    (Int.negOnePow (((n:ℤ)-1-c)-((j:ℤ)-1-b)) : ℤ) := by
  rw [show ((n:ℤ)-1-c)-((j:ℤ)-1-b) = ((n:ℤ)-j)-((c:ℤ)-b) by omega,
    Int.negOnePow_sub ((n:ℤ)-j) ((c:ℤ)-b)]
  rfl

set_option pp.fullNames true
end B7Parity
end
end

section

open Finset LCTRO
open HXLTJAux (mem_atomsT mem_KT)
open LFR2A1 (costar)
open LFFC2 (link)
noncomputable section
namespace B7Relative

section Euler
variable {V : Type} [DecidableEq V] {Y : Finset (Finset V)}

theorem link_sum (hY : IsCx Y) (A : Finset V) :
    ∑ C ∈ Y with A ⊆ C, -((-1 : ℚ) ^ C.card) =
      (-1 : ℚ) ^ A.card * (LCTRE.rchi (link Y A) : ℚ) := by
  unfold LCTRE.rchi
  push_cast
  rw [mul_sum]
  refine (sum_bij' (fun B _ ↦ B ∪ A) (fun C _ ↦ C \ A) ?_ ?_ ?_ ?_ ?_).symm
  · intro B hB
    exact mem_filter.mpr ⟨(mem_filter.mp hB).2.2, subset_union_right⟩
  · intro C hC
    obtain ⟨hC, hAC⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨hY _ hC _ sdiff_subset, sdiff_disjoint, by
      rwa [sdiff_union_of_subset hAC]⟩
  · intro B hB
    exact union_sdiff_cancel_right (mem_filter.mp hB).2.1
  · intro C hC
    exact sdiff_union_of_subset (mem_filter.mp hC).2
  · intro B hB
    rw [card_union_of_disjoint (mem_filter.mp hB).2.1, add_comm, pow_add, mul_neg]

end Euler

section Identity
variable {V : Type} [Fintype V] {Y : Finset (Finset V)}

def single (V : Type) : V ↪ Finset V := ⟨fun v ↦ {v}, Finset.singleton_injective⟩

theorem one_orbit (v : V) : orbit (1 : Equiv.Perm V) v = {v} := by
  ext y
  simp [orbit, eq_comm]

omit [Fintype V] in
theorem union_singles (B : Finset V) : U (B.map (single V)) = B := by
  classical
  ext x
  simp [U, single]

theorem singles_face (hY : IsCx Y) {B : Finset V} (hB : B ∈ Y) :
    B.map (single V) ∈ K Y 1 := by
  refine mem_KT.mpr ⟨?_, by rwa [union_singles]⟩
  intro O hO
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hO
  exact mem_atomsT.mpr ⟨⟨x,one_orbit x⟩, hY _ hB _ (singleton_subset_iff.mpr hx)⟩

theorem rchi_one (hY : IsCx Y) : rchiK Y 1 = (LCTRE.rchi Y : ℚ) := by
  unfold rchiK LCTRE.rchi
  push_cast
  refine (sum_bij (fun B _ ↦ B.map (single V)) (fun _ h ↦ singles_face hY h) ?_ ?_ ?_).symm
  · intro B _ C _ h
    exact (map_injective _ h)
  · intro C hC
    have hB := (mem_KT.mp hC).2
    have h := singles_face hY hB
    exact ⟨U C,hB,Subset.antisymm ((union_reflects h hC).mp (union_singles _).le)
      ((union_reflects hC h).mp (union_singles _).ge)⟩
  · intro B _
    rw [card_map]

variable [LinearOrder V]

omit [Fintype V] in
theorem osign_one (s : Finset V) : osign 1 s = 1 := by
  unfold osign
  refine (congrArg ((-1 : ℚ) ^ ·) (card_eq_zero.mpr ?_)).trans (pow_zero _)
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨h1,h2⟩ := (mem_filter.mp hx).2
  exact (not_lt_of_ge h1.le) h2

omit [Fintype V] [LinearOrder V] in
theorem map_one (s : Finset V) : s.map (1 : Equiv.Perm V).toEmbedding = s :=
  Finset.map_refl

theorem identity_induces (Y : Finset (Finset V)) :
    Induces Y 1 (fun _ ↦ 1) := by
  classical
  intro k z z' he
  have hmat : gC Y 1 k = 1 := by
    have h : (Matrix.of fun τ σ : Fc V Y k ↦
        if τ.val = σ.val.map (1 : Equiv.Perm V).toEmbedding then osign 1 σ.val else (0 : ℚ)) =
        (1 : Matrix (Fc V Y k) (Fc V Y k) ℚ) := by
      ext i j
      simp only [Matrix.of_apply, map_one, osign_one, Matrix.one_apply]
      by_cases hij : i = j
      · subst j
        simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
        rw [ite_eq_right hne, ite_eq_right hij]
    unfold gC
    rw [h]
    ext x i
    simp
  rw [hmat, Module.End.one_apply] at he
  rw [Module.End.one_apply, Subtype.ext he]

end Identity

section Concentration
variable {V : Type} [Fintype V]

def Concentrated [LinearOrder V] (X : Finset (Finset V)) (n : ℕ) : Prop :=
  ∀ k, k ≠ n → Subsingleton (H V X k)

def TopRank (X : Finset (Finset V)) (n b : ℕ) : Prop :=
  ∃ o : LinearOrder V, letI := o
    Concentrated X n ∧ Module.finrank ℚ (H V X n) = b

variable [LinearOrder V] {X : Finset (Finset V)} {n : ℕ}

theorem supertrace_top (h : Concentrated X n) (u : (k : ℕ) → Module.End ℚ (H V X k)) :
    supertrace X u = (-1 : ℚ) ^ (n+1) * LinearMap.trace ℚ _ (u n) := by
  rw [supertrace, sum_eq_single n]
  · intro k _ hk
    have := h k hk
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]
  · intro hn
    have hlt : Fintype.card V < n := by simp only [mem_range] at hn; omega
    have : IsEmpty (Fc V X n) := ⟨fun s ↦ by
      have h1 := s.val.card_le_univ
      have h2 := s.property.2
      omega⟩
    have : Subsingleton (H V X n) := by
      unfold H
      infer_instance
    rw [HXLTJAux.trace_zero_of_sub, mul_zero]

omit [LinearOrder V] in
theorem euler_rank {b : ℕ} (hX : IsCx X) (ht : TopRank X n b) :
    (LCTRE.rchi X : ℚ) = (-1 : ℚ) ^ (n+1) * (b : ℚ) := by
  obtain ⟨ord,hcon,hb⟩ := ht
  have : FiniteDimensional ℚ (H V X n) := by unfold H; infer_instance
  have hg : ∀ s ∈ X, s.map (1 : Equiv.Perm V).toEmbedding ∈ X := fun s h ↦ by rwa [map_one]
  have heu : supertrace X (fun _ ↦ 1) = rchiK X 1 :=
    (unitProof_TRO V X 1 hX hg).2 _ (identity_induces X)
  rw [← rchi_one hX, ← heu, supertrace_top hcon, LinearMap.trace_one, hb]

theorem relative_rank {g : Equiv.Perm V} {A : Finset (Finset V)} {b d : ℕ}
    (hX : IsCx X) (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X) (hA : A ∈ K X g)
    {u : (k : ℕ) → Module.End ℚ (H V X k)}
    {v : (k : ℕ) → Module.End ℚ (H V (costar X (U A)) k)}
    (hu : Induces X g u) (hv : Induces (costar X (U A)) g v)
    (hx : Concentrated X n) (hc : Concentrated (costar X (U A)) n)
    (hl : TopRank (link (K X g) A) d b) :
    (-1 : ℚ) ^ (n+1) * (LinearMap.trace ℚ _ (u n) - LinearMap.trace ℚ _ (v n)) =
      (-1 : ℚ) ^ (A.card + d + 1) * (b : ℚ) := by
  have hY : IsCx (K X g) := orbit_faces hX
  have hY' : F1.IsComplex (K X g) := ⟨hY _ hA _ (empty_subset _),hY⟩
  have he := euler_rank (LFFC2.isComplex_link hY' hA).2 hl
  rw [mul_sub, ← supertrace_top hx, ← supertrace_top hc, relative_hopf hX hg hA hu hv,
    link_sum hY, he, ← mul_assoc, ← pow_add, add_assoc]

end Concentration

end B7Relative
end
end

section

open Module Finset LCTRO
open LFR2A1 (costar)
open LFFC2 (link)
open scoped TensorProduct
noncomputable section
namespace B7Relative

section Exact
variable {K A B C : Type*} [Field K]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]

/-- Trace additivity on an equivariant short exact sequence, over any field. -/
theorem trace_exact_difference (i : A →ₗ[K] B) (p : B →ₗ[K] C)
    (a : End K A) (b : End K B) (c : End K C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hker : LinearMap.range i = LinearMap.ker p)
    (hi' : ∀ x, i (a x) = b (i x)) (hp' : ∀ y, p (b y) = c (p y)) :
    LinearMap.trace K B b - LinearMap.trace K A a = LinearMap.trace K C c := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hps (x : C) : p (s x) = x := LinearMap.congr_fun hs x
  have hpi (x : A) : p (i x) = 0 := LinearMap.mem_ker.mp (hker ▸ LinearMap.mem_range_self i x)
  let q : End K B := 1 - s ∘ₗ p
  have hq (x : B) : q x ∈ LinearMap.range i := by
    rw [hker, LinearMap.mem_ker]
    change p (x - s (p x)) = 0
    rw [map_sub, hps, sub_self]
  let j := (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ q.codRestrict _ hq
  have hij (x : B) : i (j x) = x - s (p x) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply (q.codRestrict _ hq x))
  have hji (x : A) : j (i x) = x := hi (by rw [hij, hpi, map_zero, sub_zero])
  have hb : b = (b ∘ₗ i) ∘ₗ j + (b ∘ₗ s) ∘ₗ p := by
    ext x
    change b x = b (i (j x)) + b (s (p x))
    rw [hij, map_sub, sub_add_cancel]
  have ha : j ∘ₗ (b ∘ₗ i) = a := by
    ext x
    change j (b (i x)) = a x
    rw [← hi', hji]
  have hc : p ∘ₗ (b ∘ₗ s) = c := by
    ext x
    change p (b (s x)) = c x
    rw [hp', hps]
  rw [hb, map_add, LinearMap.trace_comp_comm' j, LinearMap.trace_comp_comm' p,
    ha, hc, add_sub_cancel_left]

end Exact

section Pairing
variable {A B V : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup V] [Module ℚ V]

structure SignedPairing (a : End ℚ A) (b : End ℚ B) (f : End ℚ V) (ε : ℚ) where
  inclusion : A →ₗ[ℚ] B
  evaluation : B →ₗ[ℚ] Dual ℚ V
  injective : Function.Injective inclusion
  surjective : Function.Surjective evaluation
  exactness : LinearMap.range inclusion = LinearMap.ker evaluation
  natural : ∀ x, inclusion (a x) = b (inclusion x)
  pairing : ∀ x y, evaluation (b x) (f y) = ε * evaluation x y

variable {a : End ℚ A} {b : End ℚ B} {f : End ℚ V} {ε : ℚ} {r : ℕ}

theorem SignedPairing.dual_action (P : SignedPairing a b f ε) (hr : 0 < r)
    (hf : f ^ r = 1) (x : B) :
    P.evaluation (b x) = (ε • Dual.transpose (f ^ (r - 1))) (P.evaluation x) := by
  have hinv : f * f ^ (r - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hr, hf]
  ext y
  have h := P.pairing x ((f ^ (r - 1)) y)
  rw [← End.mul_apply, hinv, End.one_apply] at h
  exact h

theorem SignedPairing.trace [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    [FiniteDimensional ℚ V] (P : SignedPairing a b f ε) (hr : 0 < r) (hf : f ^ r = 1) :
    LinearMap.trace ℚ B b - LinearMap.trace ℚ A a = ε * LinearMap.trace ℚ V f := by
  have hcop : Nat.Coprime r (r-1) := (Nat.coprime_self_sub_right hr).mpr (Nat.coprime_one_right _)
  rw [trace_exact_difference P.inclusion P.evaluation a b _ P.injective P.surjective P.exactness
      P.natural (P.dual_action hr hf), map_smul, smul_eq_mul, LinearMap.trace_transpose',
    B7Cyclic.trace_pow_coprime hr hf (by omega) hcop]

end Pairing

theorem sg_eq_zpow (k : ℤ) : LTJ.sg k = (-1 : ℚ) ^ k := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      (HXLTJAux.negpow_eq_sg n).symm
  | negSucc n =>
    rw [HXLTJAux.sg_congr (b := ((n+1 : ℕ) : ℤ)) (by omega), ← HXLTJAux.negpow_eq_sg,
      show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    simp

theorem cancel_signs {n j D : ℕ} {t b : ℚ}
    (h : (-1 : ℚ) ^ (n+1) * (LTJ.sg ((n : ℤ) - j) * t) = (-1 : ℚ) ^ (D+1) * b) :
    t = (-1 : ℚ) ^ ((D : ℤ) - j) * b := by
  rw [HXLTJAux.negpow_eq_sg, HXLTJAux.negpow_eq_sg, ← mul_assoc, ← HXLTJAux.sg_add] at h
  let a : ℤ := ((n+1 : ℕ) : ℤ) + ((n : ℤ) - j)
  calc
    t = LTJ.sg a * (LTJ.sg a * t) := by rw [← mul_assoc, HXLTJAux.sg_sq, one_mul]
    _ = LTJ.sg a * (LTJ.sg ((D+1 : ℕ) : ℤ) * b) := congrArg (LTJ.sg a * ·) h
    _ = _ := by
      rw [← mul_assoc, ← HXLTJAux.sg_add,
        HXLTJAux.sg_congr (b := (D : ℤ) - j) (by dsimp [a]; omega), sg_eq_zpow]

section Main
variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}
  {g : Equiv.Perm V} {A : Finset (Finset V)}
  {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
  {f : End ℚ M} {r n D j b : ℕ}

structure LocalData (X : Finset (Finset V)) (g : Equiv.Perm V) (A : Finset (Finset V))
    (f : End ℚ M) (n j : ℕ) where
  complex : IsCx X
  simplicial : ∀ s ∈ X, s.map g.toEmbedding ∈ X
  face : A ∈ K X g
  ambient : (k : ℕ) → End ℚ (H V X k)
  sub : (k : ℕ) → End ℚ (H V (costar X (U A)) k)
  ambient_map : Induces X g ambient
  sub_map : Induces (costar X (U A)) g sub
  ambient_vanish : Concentrated X n
  sub_vanish : Concentrated (costar X (U A)) n
  pair : SignedPairing (sub n) (ambient n) f (LTJ.sg ((n : ℤ) - j))

theorem local_trace (P : LocalData X g A f n j) (hr : 0 < r) (hf : f ^ r = 1)
    (hd : A.card ≤ D) (hl : TopRank (link (K X g) A) (D - A.card) b) :
    LinearMap.trace ℚ M f = (-1 : ℚ) ^ ((D : ℤ) - j) * (b : ℚ) := by
  have : FiniteDimensional ℚ (H V X n) := by unfold H; infer_instance
  have : FiniteDimensional ℚ (H V (costar X (U A)) n) := by unfold H; infer_instance
  have h := relative_rank P.complex P.simplicial P.face P.ambient_map P.sub_map
    P.ambient_vanish P.sub_vanish hl
  rw [Nat.add_sub_of_le hd, P.pair.trace hr hf] at h
  exact cancel_signs h

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {u : End ℝ W}

/-- Theorem B (3) with the marked-pair and homology inputs visible. -/
theorem reconstruction (P : LocalData X g A f n j) (hr : 0 < r) (hf : f ^ r = 1)
    (hd : A.card ≤ D) (hl : TopRank (link (K X g) A) (D - A.card) b)
    (B : B7Cyclic.Mark W) (E : ℝ ⊗[ℚ] M ≃ₗ[ℝ] W)
    (hE : u = E.conjRingEquiv (f.baseChange ℝ)) (hs : Set.MapsTo u B.carrier B.carrier) :
    (b : ℚ) = (-1 : ℚ) ^ ((D : ℤ) - j) * B7Cyclic.recover r (B.q u) :=
  B.trace_formula E hE hr hf hs (local_trace P hr hf hd hl)

theorem reconstruction_involution (P : LocalData X g A f n j) (hf : f ^ 2 = 1)
    (hd : A.card ≤ D) (hl : TopRank (link (K X g) A) (D - A.card) b) (hDj : D = j)
    (B : B7Cyclic.Mark W) (E : ℝ ⊗[ℚ] M ≃ₗ[ℝ] W)
    (hE : u = E.conjRingEquiv (f.baseChange ℝ)) (hs : Set.MapsTo u B.carrier B.carrier) :
    (b : ℚ) = 2 * (finrank ℝ (vectorSpan ℝ (B.slice u)) : ℚ) -
      (finrank ℝ (vectorSpan ℝ B.carrier) : ℚ) + 1 :=
  B.involution E hE hf hs (local_trace P (by decide) hf hd hl) hDj

end Main

end B7Relative
end
end

section

open Module
open scoped TensorProduct
noncomputable section
namespace B7Coordinates

variable {X : Type*} [AddCommGroup X] [Module ℚ X] {I : Type*}
  (e : I → Dual ℚ X)

abbrev space := Submodule.span ℚ (Set.range e)

def point (i : I) : space e := ⟨e i, Submodule.subset_span ⟨i,rfl⟩⟩

theorem spans : Submodule.span ℚ (Set.range (point e)) = ⊤ := by
  apply Submodule.map_injective_of_injective (space e).subtype_injective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
  rfl

def evaluate : X →ₗ[ℚ] Dual ℚ (space e) :=
  (space e).dualRestrict.comp (Dual.eval ℚ X)

theorem evaluate_point (x : X) (i : I) : evaluate e x (point e i) = e i x := rfl

theorem evaluate_zero (x : X) : evaluate e x = 0 ↔ ∀ i, e i x = 0 := by
  constructor
  · intro h i
    rw [← evaluate_point, h]
    rfl
  · intro h
    exact LinearMap.ext_on_range (spans e) h

theorem evaluate_onto [FiniteDimensional ℚ X] : Function.Surjective (evaluate e) :=
  Subspace.dualRestrict_surjective.comp (evalEquiv ℚ X).surjective

variable {e} {f : End ℚ (space e)} {π : Equiv.Perm I}
  (step : ∀ i, f (point e i) = point e (π i))

include step in
theorem periodic {r : ℕ} (hr : π ^ r = 1) : f ^ r = 1 := by
  apply LinearMap.ext_on_range (spans e)
  intro i
  have h (k : ℕ) : (f ^ k) (point e i) = point e ((π ^ k) i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', End.mul_apply, ih, step, pow_succ', Equiv.Perm.mul_apply]
  rw [h, hr, Equiv.Perm.one_apply, End.one_apply]

section Exact
variable {Y : Type*} [AddCommGroup Y] [Module ℚ Y] {a : End ℚ Y} {b : End ℚ X}
  {ε : ℚ} (i : Y →ₗ[ℚ] X)
  (hi : Function.Injective i) (hz : ∀ x, x ∈ LinearMap.range i ↔ ∀ k, e k x = 0)
  (hn : ∀ y, i (a y) = b (i y)) (hs : ∀ x k, e (π k) (b x) = ε * e k x)

include step hi hz hn hs in
theorem pairing [FiniteDimensional ℚ X] :
    Nonempty (B7Relative.SignedPairing a b f ε) := by
  refine ⟨⟨i,evaluate e,hi,evaluate_onto e,?_,hn,?_⟩⟩
  · ext x
    rw [LinearMap.mem_ker, evaluate_zero, hz]
  · intro x
    have h : (evaluate e (b x)).comp f = ε • evaluate e x := by
      apply LinearMap.ext_on_range (spans e)
      intro k
      rw [LinearMap.comp_apply, step, evaluate_point, LinearMap.smul_apply, evaluate_point]
      exact hs x k
    intro y
    exact DFunLike.congr_fun h y

include step hi hz hn hs in
theorem signed_trace [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    {r : ℕ} (hr : 0 < r) (hp : π ^ r = 1) :
    LinearMap.trace ℚ X b - LinearMap.trace ℚ Y a = ε * LinearMap.trace ℚ (space e) f := by
  obtain ⟨p⟩ := pairing step i hi hz hn hs
  exact p.trace hr (periodic step hp)

end Exact

variable (e)

def realPoint (i : I) : ℝ ⊗[ℚ] (space e) := (1 : ℝ) ⊗ₜ[ℚ] point e i

theorem spans_real : Submodule.span ℝ (Set.range (realPoint e)) = ⊤ := by
  have h := congrArg (fun S : Submodule ℚ (space e) ↦ S.baseChange ℝ) (spans e)
  rw [Submodule.baseChange_span, ← Set.range_comp, Submodule.baseChange_top] at h
  exact h

def level (x : X) : (ℝ ⊗[ℚ] (space e)) →ₗ[ℝ] ℝ :=
  (evaluate e x).baseChange ℝ

theorem level_one (x : X) (hx : ∀ i, e i x = 1) (i : I) : level e x (realPoint e i) = 1 := by
  simp only [level, realPoint, Dual.baseChange_apply_tmul, evaluate_point, hx, one_smul]

def mark [Nonempty I] (x : X) (hx : ∀ i, e i x = 1) : B7Cyclic.Mark (ℝ ⊗[ℚ] (space e)) where
  carrier := convexHull ℝ (Set.range (realPoint e))
  nonempty := (Set.range_nonempty _).mono (subset_convexHull ℝ _)
  convex := convex_convexHull ℝ _
  spanning := top_unique ((spans_real e).symm.le.trans
    (Submodule.span_mono (subset_convexHull ℝ _)))
  level := level e x
  level_one := by
    intro z hz
    exact convexHull_min (Set.forall_mem_range.mpr (level_one e x hx))
      (convex_hyperplane (level e x).isLinear 1) hz

variable {e}

include step in
theorem preserves [Nonempty I] (x : X) (hx : ∀ i, e i x = 1) :
    Set.MapsTo (f.baseChange ℝ) (mark e x hx).carrier (mark e x hx).carrier := by
  change Set.MapsTo _ (convexHull ℝ (Set.range (realPoint e)))
    (convexHull ℝ (Set.range (realPoint e)))
  rw [Set.mapsTo_iff_image_subset, LinearMap.image_convexHull]
  apply convexHull_mono
  rintro _ ⟨_, ⟨i,rfl⟩, rfl⟩
  exact ⟨π i, by rw [realPoint,realPoint,LinearMap.baseChange_tmul,step]⟩

end B7Coordinates
end
end

section

open Finset Module LCTRO B7Coordinates B7Relative
noncomputable section
namespace B7Chains

section Chains
variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}
  {n : ℕ} (hd : X.sup card ≤ n)

include hd in
theorem no_boundaries : Submodule.comap (Z V X n).subtype (LCTRO.B V X n) = ⊥ := by
  have : IsEmpty (Fc V X (n+1)) := ⟨fun s ↦ by
    have h : s.val.card ≤ n := (le_sup s.property.1).trans hd
    have hs := s.property.2
    omega⟩
  apply eq_bot_iff.mpr
  intro z hz
  change z.val ∈ LinearMap.range (bd V X n) at hz
  obtain ⟨v,hv⟩ := hz
  rw [Subsingleton.elim v 0,map_zero] at hv
  change z = 0
  exact Subtype.ext hv.symm

def cycles (hd : X.sup card ≤ n) : H V X n ≃ₗ[ℚ] (Z V X n) :=
  Submodule.quotEquivOfEqBot _ (no_boundaries hd)

theorem cycles_class (z : Z V X n) : cycles hd (hcls V X n z) = z := rfl

def coeff (hd : X.sup card ≤ n) (ω : Fc V X n → ℚ) (s : Fc V X n) : Dual ℚ (H V X n) :=
  ω s • ((LinearMap.proj s).comp ((Z V X n).subtype.comp (cycles hd).toLinearMap))

theorem coeff_apply (ω : Fc V X n → ℚ) (s : Fc V X n) (x : H V X n) :
    coeff hd ω s x = ω s * (cycles hd x).val s := rfl

theorem coeff_unit (ω : Fc V X n → ℚ) (hz : ω ∈ Z V X n) (hω : ∀ i, ω i * ω i = 1)
    (s : Fc V X n) : coeff hd ω s (hcls V X n ⟨ω,hz⟩) = 1 :=
  hω s

variable {g : Equiv.Perm V} {s t : Fc V X n} (hst : t.val = s.val.map g.toEmbedding)

include hst in
theorem moved_entry (x : Fc V X n → ℚ) :
    gC X g n x t = osign g s.val * x s := by
  simp only [gC, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [sum_eq_single s]
  · rw [ite_eq_left hst]
  · intro j _ hj
    have hn : t.val ≠ j.val.map g.toEmbedding :=
      fun h ↦ hj (Subtype.ext (Finset.map_injective _ (h.symm.trans hst)))
    rw [ite_eq_right hn,zero_mul]
  · simp

include hst in
theorem signed_coordinate (ω : Fc V X n → ℚ) {ε : ℚ}
    (hsign : ω t * osign g s.val = ε * ω s)
    (hz : ∀ z : Z V X n, gC X g n z.val ∈ Z V X n)
    {u : (k : ℕ) → End ℚ (H V X k)} (hu : Induces X g u) (x : H V X n) :
    coeff hd ω t (u n x) = ε * coeff hd ω s x := by
  obtain ⟨z,rfl⟩ := (cycles hd).symm.surjective x
  change coeff hd ω t (u n (hcls V X n z)) = ε * coeff hd ω s (hcls V X n z)
  rw [hu n z ⟨_,hz z⟩ rfl, coeff_apply, coeff_apply, cycles_class, cycles_class]
  change ω t * gC X g n z.val t = ε * (ω s * z.val s)
  rw [moved_entry hst, ← mul_assoc, hsign, mul_assoc]

end Chains

section Unsigned

variable {X : Type*} [AddCommGroup X] [Module ℚ X] {I : Type*}
  {e : I → Dual ℚ X} {π : Equiv.Perm I} {b : End ℚ X} {ε : ℚ}

theorem unsigned_exists {r : ℕ} (hr : 0 < r) (hp : π ^ r = 1) (hε : ε * ε = 1)
    (hs : ∀ x i, e (π i) (b x) = ε * e i x) :
    ∃ f : End ℚ (space e), ∀ i, f (point e i) = point e (π i) := by
  let back : End ℚ (Dual ℚ X) := ε • b.dualMap
  have hb (i : I) : back (e (π i)) = e i := by
    ext x
    change ε * e (π i) (b x) = e i x
    rw [hs,← mul_assoc,hε,one_mul]
  have hm : space e ≤ (space e).comap back := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change back (e i) ∈ space e
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [hb]
    exact (point e j).property
  let T : End ℚ (space e) := back.restrict (fun x hx ↦ hm hx)
  have ht (i : I) : T (point e (π i)) = point e i := Subtype.ext (hb i)
  have ht' (i : I) : T (point e i) = point e (π⁻¹ i) := by
    simpa using ht (π⁻¹ i)
  have hT : T ^ r = 1 := periodic ht' (by rw [inv_pow,hp,inv_one])
  refine ⟨T ^ (r-1),fun i ↦ ?_⟩
  rw [← ht i, ← End.mul_apply, ← pow_succ, Nat.sub_add_cancel hr, hT, End.one_apply]

end Unsigned

end B7Chains
end
end

section

noncomputable section
open Module B7Marked LCTRO Finset
open LFR2A1 (costar)
namespace B7Move

theorem descend {R L H : Type} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup H] [Module R H] {p : L →ₗ[R] H} (hp : Function.Surjective p) (c : End R L)
    (hc : ∀ x, p x = 0 → p (c x) = 0) :
    ∃ d : End R H, ∀ x, d (p x) = p (c x) := by
  let f := (LinearMap.ker p).liftQ (p.comp c)
    (fun x hx ↦ LinearMap.mem_ker.mpr (hc x (LinearMap.mem_ker.mp hx)))
  refine ⟨f.comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap,fun x ↦ ?_⟩
  have h : (p.quotKerEquivOfSurjective hp).symm (p x) = (LinearMap.ker p).mkQ x :=
    (p.quotKerEquivOfSurjective hp).symm_apply_eq.mpr rfl
  change f ((p.quotKerEquivOfSurjective hp).symm (p x)) = _
  rw [h]
  rfl

variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}
  {n : ℕ} {σ : Finset V} {g : Equiv.Perm V}

def Signed (g : Equiv.Perm V) (c : End ℤ (C X n)) : Prop :=
  ∀ (x : C X n) (a b : Fc V X n), b.val = a.val.map g.toEmbedding →
    ((c x).val b.val : ℚ) = osign g a.val * (x.val a.val : ℚ)

theorem signed (n : ℕ) (hX : F1.IsComplex X) (hx : IsCx X)
    (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X) :
    ∃ c : End ℤ (C X n), Signed g c := by
  let p : Fc V X n → Fc V X n := fun s ↦ ⟨s.val.map g.toEmbedding,
      hg _ s.property.1,(card_map _).trans s.property.2⟩
  have hp : Function.Injective p := fun _ _ h ↦
    Subtype.ext (map_injective g.toEmbedding (congrArg Subtype.val h))
  let f : C X n →ₗ[ℤ] (Fc V X n → ℚ) :=
    ((gC X g n).restrictScalars ℤ).comp
      ((((Z V X n).subtype).restrictScalars ℤ).comp (B7Integral.j X n))
  have he (x : C X n) (a b : Fc V X n) (hab : b.val = a.val.map g.toEmbedding) :
      f x b = osign g a.val * (x.val a.val : ℚ) :=
    B7Chains.moved_entry hab (B7Integral.j X n x).val
  have hy (x : C X n) : ∃ y : C X n, (B7Integral.j X n y).val = f x := by
    let z : Z V X n := ⟨f x,B7Ext.keepZ g hx hg n (B7Integral.j X n x).property⟩
    have hi : ∀ s, ∃ a : ℤ, (a : ℚ) = z.val s := by
      intro b
      obtain ⟨a,rfl⟩ := (Finite.injective_iff_bijective.mp hp).surjective b
      refine ⟨(-1 : ℤ) ^ ((a.val ×ˢ a.val).filter (fun q ↦ q.1 < q.2 ∧ g q.2 < g q.1)).card *
        x.val a.val,?_⟩
      change _ = f x (p a)
      rw [he x a (p a) rfl,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
      rfl
    obtain ⟨y,h⟩ := B7Integral.integral hX z hi
    exact ⟨y,congrArg Subtype.val h⟩
  choose y hy using hy
  let c : End ℤ (C X n) := {
    toFun := y
    map_add' := fun a b ↦ by
      apply B7Integral.injective X n
      rw [map_add]
      apply Subtype.ext
      change (B7Integral.j X n (y (a+b))).val =
        (B7Integral.j X n (y a)).val + (B7Integral.j X n (y b)).val
      rw [hy,hy,hy,map_add]
    map_smul' := fun k a ↦ by
      apply B7Integral.injective X n
      rw [RingHom.id_apply,map_smul]
      apply Subtype.ext
      change (B7Integral.j X n (y (k • a))).val = k • (B7Integral.j X n (y a)).val
      rw [hy,hy,map_smul] }
  refine ⟨c,fun x a b hab ↦ ?_⟩
  exact (congrFun (hy x) b).trans (he x a b hab)

variable (t : Fc V X n → ℤ)

def read (σ : Finset V) (a : Dual ℤ (B7Lattice.saturation (ell t σ))) (i : Idx X n σ) :=
  a ⟨ell t σ i,B7Lattice.generators _ _⟩

theorem detect {a b : Dual ℤ (B7Lattice.saturation (ell t σ))}
    (h : ∀ i, read t σ a i = read t σ b i) : a = b := by
  obtain ⟨x,rfl⟩ := onto t σ a
  obtain ⟨y,rfl⟩ := onto t σ b
  have hh : B7Lattice.quotient (ell t σ) (x-y) = 0 := by
    apply (B7Lattice.kernel _ _).mpr
    intro i
    rw [map_sub]
    exact sub_eq_zero.mpr (h i)
  rw [map_sub] at hh
  exact sub_eq_zero.mp hh

variable {π : Equiv.Perm (Idx X n σ)} {δ : ℤ} {c : End ℤ (C X n)}

theorem moves (hc : Signed g c)
    (hπ : ∀ i, (π i).val.val = i.val.val.map g.toEmbedding)
    (hs : ∀ i, (t (π i).val : ℚ) * osign g i.val.val = (δ : ℚ) * t i.val)
    (x : C X n) (i : Idx X n σ) :
    ell t σ (π i) (c x) = δ * ell t σ i x := by
  apply Int.cast_injective (α := ℚ)
  rw [ell_apply,ell_apply,Int.cast_mul,Int.cast_mul,Int.cast_mul,
    hc x _ _ (hπ i),← mul_assoc,hs,mul_assoc]

theorem relative (ht : ∀ s, t s ≠ 0) (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))
    (hc : Signed g c) (hπ : ∀ i, (π i).val.val = i.val.val.map g.toEmbedding)
    (hs : ∀ i, (t (π i).val : ℚ) * osign g i.val.val = (δ : ℚ) * t i.val)
    (hd : δ * δ = 1) :
    ∃ (d : End ℤ (B7Pair.relative X (costar X σ) ((n:ℤ)-1)))
      (u : End ℤ (Dual ℤ (B7Lattice.saturation (ell t σ)))),
      (∀ x, d (B7Pair.project X (costar X σ) _ x) =
        B7Pair.project X (costar X σ) _ (c x)) ∧
      (∀ a i, read t σ (u a) (π i) = read t σ a i) ∧
      ∀ z, iso t ht hv (d z) = δ • u (iso t ht hv z) := by
  let p := B7Pair.project X (costar X σ) ((n:ℤ)-1)
  have hp := B7Pair.onto (X := X) B7Marked.subset hv
  have hk : ∀ x, p x = 0 → p (c x) = 0 := by
    intro x hx
    unfold p at hx ⊢
    rw [B7Pair.vanishes,support t ht] at hx ⊢
    intro j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [moves t hc hπ hs,hx,mul_zero]
  obtain ⟨d,hdp⟩ := descend hp c hk
  let e := iso t ht hv
  let u := δ • (e.toLinearMap.comp (d.comp e.symm.toLinearMap))
  have hu (z) : u (e z) = δ • e (d z) := by simp [u]
  refine ⟨d,u,hdp,?_,?_⟩
  · intro a i
    obtain ⟨z,rfl⟩ := e.surjective a
    obtain ⟨x,rfl⟩ := hp z
    rw [hu,hdp]
    change read t σ (δ • iso t ht hv _) (π i) = read t σ (iso t ht hv _) i
    rw [iso_apply,iso_apply]
    change δ * ell t σ (π i) (c x) = ell t σ i x
    rw [moves t hc hπ hs,← mul_assoc,hd,one_mul]
  · intro z
    change e (d z) = δ • u (e z)
    rw [hu,smul_smul,hd,one_smul]

set_option pp.fullNames true
end B7Move
end
end

section

noncomputable section
open Module F1 B7Tate B7Rel B7Join B7Reduction B7Marked
open scoped TensorProduct
open LFR2A1 (costar)
namespace B7Read
variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}
  {n : ℕ} {σ τ : Finset V} (t : LCTRO.Fc V X n → ℤ) (ht : ∀ i, t i ≠ 0)
  (hX : IsComplex X) (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))
  (h : Good X σ ((n:ℤ)-1))

def coords (ht : ∀ i, t i ≠ 0) (hX : IsComplex X)
    (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1)) (h : Good X σ ((n:ℤ)-1)) :
    (k ⊗[ℤ] DualZ t σ) ≃ₗ[k] LinearMap.ker (B7Rows.row X σ ((n:ℤ)-1)) :=
  (dual k t ht hX hv h).trans (B7Rows.equiv _ _ _)

def idx (i : I X σ ((n:ℤ)-1)) : Idx X n σ :=
  ⟨⟨i.val.val,(B7Integral.face _).mp i.val.property⟩,i.property⟩

include ht hX hv h in
theorem projection (hw : B7Pair.LowZero (costar X τ) ((n:ℤ)-1))
    (j : Good X τ ((n:ℤ)-1)) (l : σ ⊆ τ)
    (x : k ⊗[ℤ] DualZ t σ) (i : I X τ ((n:ℤ)-1)) :
    (coords t ht hX hw j ((B7Lattice.restrict (decreasing t l)).baseChange k x)).val i =
      (coords t ht hX hv h x).val (down l i) := by
  unfold coords
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  exact (congrArg (fun y : Top k X τ ((n:ℤ)-1) ↦ (B7Rows.equiv _ _ _ y).val i)
    (natural k t ht hX hv h hw j l x)).trans (B7Rows.projection l _ i)

variable (hu : ∀ i, t i * t i = 1)

include ht hX hv h hu in
theorem reading (r : k) (y : DualZ t σ) (i : I X σ ((n:ℤ)-1)) :
    (coords t ht hX hv h (r ⊗ₜ[ℤ] y)).val i = (B7Move.read t σ y (idx i) : k) * r := by
  obtain ⟨z,rfl⟩ := B7Marked.onto t σ y
  have hh : (t (idx i).val : k) = 1 :=
    (show ∀ a : k, a*a=1 → a=1 by decide) _ (by rw [← Int.cast_mul,hu,Int.cast_one])
  rw [coords,LinearEquiv.trans_apply,B7Rows.apply,dual_apply,B7Rows.pure,fromDual_apply]
  change _ = ((t (idx i).val * z.val i.val.val : ℤ) : k) * r
  rw [Int.cast_mul,hh,one_mul]

include ht hX hv h hu in
theorem permutation {u : End ℤ (DualZ t σ)} (i j : I X σ ((n:ℤ)-1))
    (he : ∀ y, B7Move.read t σ (u y) (idx j) = B7Move.read t σ y (idx i))
    (x : k ⊗[ℤ] DualZ t σ) :
    (coords t ht hX hv h (u.baseChange k x)).val j = (coords t ht hX hv h x).val i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Submodule.coe_add,Pi.add_apply,hx,hy]
  | tmul r y => rw [LinearMap.baseChange_tmul,reading t ht hX hv h hu,
      reading t ht hX hv h hu,he]

set_option pp.fullNames true
end B7Read
end
end

section

noncomputable section
open Module B7Tate
open scoped TensorProduct
namespace B7Split
variable {M L P Q : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup L] [Module ℤ L]
  [AddCommGroup P] [Module ℤ P] [AddCommGroup Q] [Module ℤ Q]

structure Retract (u : End ℤ M) (L : Type) [AddCommGroup L] [Module ℤ L] where
  p : M →ₗ[ℤ] L
  j : L →ₗ[ℤ] M
  r : End ℤ M
  pj : ∀ x, p (j x) = x
  pg : ∀ x, p (u x) = p x
  gj : ∀ x, u (j x) = j x
  split : ∀ x, j (p x) + (r (u x) + u (r x)) = x

variable {u : End ℤ M} {v : End ℤ P} (s : Retract u L)
  (a : Action (k ⊗[ℤ] M)) (ha : a.g = u.baseChange k)
  (t : Retract v Q) (b : Action (k ⊗[ℤ] P)) (hb : b.g = v.baseChange k)

include ha in
theorem reduce (x : k ⊗[ℤ] M) :
    (s.p.baseChange k) (a.g x) = (s.p.baseChange k) x ∧
    (s.j.baseChange k) (s.p.baseChange k x) +
      ((s.r.baseChange k) (a.g x) + a.g (s.r.baseChange k x)) = x := by
  rw [ha]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    exact ⟨congrArg₂ (· + ·) hx.1 hy.1, by
      conv_rhs => rw [← hx.2, ← hy.2]
      abel⟩
  | tmul c x =>
    simp only [LinearMap.baseChange_tmul,s.pg,← TensorProduct.tmul_add,s.split,and_self]

include ha in
theorem section_eq (x : k ⊗[ℤ] L) :
    s.p.baseChange k (s.j.baseChange k x) = x ∧ a.g (s.j.baseChange k x) = s.j.baseChange k x := by
  rw [ha]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx.1,hx.2,hy.1,hy.2,and_self]
  | tmul c x => simp only [LinearMap.baseChange_tmul,s.pj,s.gj,and_self]

def project (ha : a.g = u.baseChange k) : Value a →ₗ[k] k ⊗[ℤ] L :=
  (images a).liftQ ((s.p.baseChange k).comp (LinearMap.ker (norm a)).subtype) (by
    intro y hy
    change y.val ∈ LinearMap.range (norm a) at hy
    obtain ⟨x,hx⟩ := hy
    change s.p.baseChange k y.val = 0
    rw [← hx,norm_apply,map_add,(reduce s a ha x).1,double])

theorem project_cls (ha : a.g = u.baseChange k) (x : LinearMap.ker (norm a)) :
    project s a ha (cls a x) = s.p.baseChange k x.val := rfl

theorem bijective (ha : a.g = u.baseChange k) : Function.Bijective (project s a ha) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (images a).mkQ_surjective x
    change s.p.baseChange k y.val = 0 at hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change y.val ∈ LinearMap.range (norm a)
    have he := (reduce s a ha y.val).2
    rw [(fixed a y.val).mp y.property,hx,map_zero,zero_add] at he
    exact ⟨s.r.baseChange k y.val,he⟩
  · intro x
    obtain ⟨hp,hf⟩ := section_eq s a ha x
    exact ⟨cls a ⟨_,(fixed _ _).mpr hf⟩,hp⟩

def equiv (ha : a.g = u.baseChange k) : Value a ≃ₗ[k] k ⊗[ℤ] L :=
  LinearEquiv.ofBijective _ (bijective s a ha)

theorem natural (ha : a.g = u.baseChange k) (hb : b.g = v.baseChange k)
    {f : M →ₗ[ℤ] P} {w : L →ₗ[ℤ] Q}
    (hf : B7Tate.respects a b (f.baseChange k))
    (hp : ∀ x, t.p (f x) = w (s.p x)) (x : Value a) :
    equiv t b hb (B7Tate.map hf x) = w.baseChange k (equiv s a ha x) := by
  obtain ⟨y,rfl⟩ := (images a).mkQ_surjective x
  change t.p.baseChange k (f.baseChange k y.val) = w.baseChange k (s.p.baseChange k y.val)
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,
    show t.p.comp f = w.comp s.p from LinearMap.ext hp,LinearMap.baseChange_comp]
  rfl

section
variable {M L P : Type} [AddCommGroup M] [AddCommGroup L] [AddCommGroup P] {u : End ℤ M}
def ofBlock (e : M ≃ₗ[ℤ] L × (P × P))
    (h : ∀ x, e (u x) = ((e x).1,(e x).2.2,(e x).2.1)) : Retract u L where
  p := (LinearMap.fst ℤ L (P × P)).comp e.toLinearMap
  j := e.symm.toLinearMap.comp (LinearMap.inl ℤ L (P × P))
  r := e.symm.toLinearMap.comp ((LinearMap.inr ℤ L (P × P)).comp
      ((LinearMap.inr ℤ P P).comp ((LinearMap.fst ℤ P P).comp
      ((LinearMap.snd ℤ L (P × P)).comp e.toLinearMap))))
  pj x := by change (e (e.symm (x,0))).1 = x; simp
  pg x := by change (e (u x)).1 = (e x).1; rw [h]
  gj x := by change u (e.symm (x,0)) = e.symm (x,0); apply e.injective; simp [h]
  split x := by
    change e.symm ((e x).1,0) + (e.symm (0,0,(e (u x)).2.1) + u (e.symm (0,0,(e x).2.1))) = x
    apply e.injective
    simp [h]

end
set_option pp.fullNames true
end B7Split
end
end

section

noncomputable section
open F1 LLLATL Module B7Tate
open scoped TensorProduct
namespace B7Block
abbrev Vec (a : ℕ) := Fin a → ℤ
abbrev Block (a c : ℕ) := Vec a × Vec c × Vec c

variable {M : Type} [AddCommGroup M]

def Permutes (u : End ℤ M) (a c : ℕ) : Prop :=
  ∃ e : M ≃ₗ[ℤ] Block a c, ∀ x, e (u x) = ((e x).1,(e x).2.2,(e x).2.1)

def flip (ε : ℤ) (hε : ε * ε = 1) (a c : ℕ) :
    Block a c ≃ₗ[ℤ] Block a c where
  toFun x := (x.1,x.2.1,ε • x.2.2)
  invFun x := (x.1,x.2.1,ε • x.2.2)
  left_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change ε • (ε • x.2.2) = x.2.2
    rw [smul_smul,hε,one_smul]
  right_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change ε • (ε • x.2.2) = x.2.2
    rw [smul_smul,hε,one_smul]
  map_add' x y := by simp [smul_add]
  map_smul' r x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact smul_comm ε r x.2.2

theorem eps_sq (j : ℤ) : (Int.negOnePow j : ℤ) * (Int.negOnePow j : ℤ) = 1 := by
  rcases Int.even_or_odd j with h | h
  · rw [Int.negOnePow_even j h]; rfl
  · rw [Int.negOnePow_odd j h]; rfl

theorem untwist {u : End ℤ M} {a c : ℕ} {j : ℤ}
    (e : M ≃ₗ[ℤ] Block a c)
    (h : ∀ x, e (u x) = (Int.negOnePow j : ℤ) •
      (productAction (signedCopies (decide (Even j)) a) (regularCopies c)).act (e x)) :
    Permutes u a c := by
  refine ⟨e.trans (flip _ (eps_sq j) a c),fun x ↦ ?_⟩
  simp only [LinearEquiv.trans_apply,h]
  rcases Int.even_or_odd j with hj | hj
  · simp [Int.negOnePow_even _ hj,flip,productAction,signedCopies,regularCopies,hj]
    rfl
  · simp [Int.negOnePow_odd _ hj,flip,productAction,signedCopies,regularCopies,
      Int.not_even_iff_odd.mpr hj]

theorem count {u : End ℤ M} {a c : ℕ} (h : Permutes u a c) :
    finrank ℤ M = a + 2*c := by
  obtain ⟨e,_⟩ := h
  rw [e.finrank_eq]
  simp [Block,Vec,Module.finrank_prod]
  omega

variable {V W : Type} [LinearOrder V] [LinearOrder W] {X : Finset (Finset V)}
  {K : Finset (Finset W)} {m d : ℤ} {u : End ℤ M}

theorem of_fixed (g : SimplicialInvolution X)
    (hX : IsComplex X) (hm : dim X = m) (hK : PresentsFixedComplex g K)
    (hd : dim K = d) (hle : d ≤ m)
    (hx : ∀ i, i ≠ m → Subsingleton (homology X i))
    (hk : ∀ i, i ≠ d → Subsingleton (homology K i))
    (e : M ≃ₗ[ℤ] homology X m)
    (he : ∀ x, e (u x) = (Int.negOnePow (m-d) : ℤ) • (homologyAction g m).act (e x)) :
    Permutes u (finrank ℤ (homology K d))
      ((finrank ℤ M - finrank ℤ (homology K d)) / 2) := by
  have hlow : -1 ≤ d := by rw [← hd]; unfold dim; omega
  have hlat : LLLATL.STMT_LATL.{0,0} := LULATFU.unitProof_LATFU
  obtain ⟨b,hb⟩ := hlat X g K m d _ hX hm hK hlow hle hx hk (B7Change.basis hd)
  rw [e.finrank_eq]
  apply untwist (j := m-d) (e.trans b)
  intro x
  rw [LinearEquiv.trans_apply,he,map_smul,hb]
  rfl

theorem tate {a c : ℕ} (h : Permutes u a c)
    (b : Action (k ⊗[ℤ] M)) (hb : b.g = u.baseChange k) :
    Nonempty (Value b ≃ₗ[k] (k ⊗[ℤ] Vec a)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨B7Split.equiv (B7Split.ofBlock e he) b hb⟩

set_option pp.fullNames true
end B7Block
end
end

section

noncomputable section
open Module F1 Finset LLLATL B7Join B7Rel
open LFR2A1 (costar)
namespace B7Motion
variable {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V]
  {X : Finset (Finset V)} {σ : Finset V} {n : ℕ} {m : ℤ}
  (t : LCTRO.Fc V X n → ℤ) (ht : ∀ i, t i ≠ 0)
  (hX : IsComplex X) (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))
  (hm : (n:ℤ)-1 = m + σ.card)

def coord (ht : ∀ i, t i ≠ 0) (hX : IsComplex X)
    (hv : B7Pair.LowZero (costar X σ) ((n:ℤ)-1))
    (hm : (n:ℤ)-1 = m + σ.card) :
    DualZ t σ ≃ₗ[ℤ] LLLATL.cycles (link X σ) m :=
  (fromDual t ht hX hv).trans (linkZ hX hm).symm

include ht hX hv hm in
theorem formula (x : B7Marked.C X n) (s : faces (link X σ) m) :
    (coord t ht hX hv hm (B7Lattice.quotient (B7Marked.ell t σ) x)).val s =
      theta s.val σ * x.val (s.val ∪ σ) := by
  let a := B7Lattice.quotient (B7Marked.ell t σ) x
  have he : linkZ hX hm (coord t ht hX hv hm a) = fromDual t ht hX hv a := by
    rw [coord,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  have h := linkRead hX hm (coord t ht hX hv hm a) s
  rw [he] at h
  unfold a at h
  rw [fromDual_apply] at h
  change x.val (s.val ∪ σ) = theta s.val σ * _ at h
  rw [h,← mul_assoc,theta_sq,one_mul]

variable (g : SimplicialInvolution X) (hs : σ.map g.perm.toEmbedding = σ)
  {c : End ℤ (B7Marked.C X n)} (hc : B7Move.Signed g.perm c)
  {u : End ℤ (DualZ t σ)} {δ : ℤ}
  (hu : ∀ x, B7Lattice.quotient (B7Marked.ell t σ) (c x) =
    δ • u (B7Lattice.quotient (B7Marked.ell t σ) x))

include hc hm hs in
theorem moved (x : B7Marked.C X n) (s : faces (link X σ) m) :
    (c x).val (s.val ∪ σ) =
    orientation g (s.val ∪ σ) * x.val ((s.val.map g.perm.toEmbedding) ∪ σ) := by
  let b : LCTRO.Fc V X n := ⟨s.val ∪ σ,(B7Rel.face s).2.2,by
    rw [card_union_of_disjoint (B7Rel.face s).2.1]
    have h := (mem_filter.mp s.property).2
    omega⟩
  let a : LCTRO.Fc V X n := ⟨b.val.map g.perm.toEmbedding,
    g.preserves _ b.property.1,(card_map _).trans b.property.2⟩
  have h := hc x a b (map_twice g b.val).symm
  rw [← B7Parity.cast g, show orientation g a.val = orientation g b.val from
    orientation_map g b.val] at h
  have ha : a.val = s.val.map g.perm.toEmbedding ∪ σ := by
    change (s.val ∪ σ).map g.perm.toEmbedding = _
    rw [map_union,hs]
  rw [ha] at h
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul]
  exact h

include ht hX hv hm hs hc in
theorem signed (x : B7Marked.C X n) :
    coord t ht hX hv hm (B7Lattice.quotient (B7Marked.ell t σ) (c x)) =
    orientation g σ • cycleAction (B7Fixed.onLink g hs) m
      (coord t ht hX hv hm (B7Lattice.quotient (B7Marked.ell t σ) x)) := by
  apply Subtype.ext
  funext s
  change _ = orientation g σ * (orientation (B7Fixed.onLink g hs) s.val *
    (coord t ht hX hv hm (B7Lattice.quotient (B7Marked.ell t σ) x)).val
      (facePerm (B7Fixed.onLink g hs) m s))
  rw [formula,formula,moved hm g hs hc x s,B7Parity.shuffle g (B7Rel.face s).2.1,hs]
  change theta s.val σ * ((orientation g s.val * orientation g σ * theta s.val σ *
      theta (s.val.map g.perm.toEmbedding) σ) * x.val _) =
    orientation g σ * (orientation g s.val * (theta (s.val.map g.perm.toEmbedding) σ *
      x.val (s.val.map g.perm.toEmbedding ∪ σ)))
  linear_combination (orientation g σ * orientation g s.val *
    theta (s.val.map g.perm.toEmbedding) σ * x.val (s.val.map g.perm.toEmbedding ∪ σ)) *
    theta_sq s.val σ

include ht hX hv hm hs hc hu in
theorem action (hd : dim (link X σ) = m) {j : ℤ}
    (he : δ * orientation g σ = (Int.negOnePow j : ℤ)) (hδ : δ * δ = 1)
    (x : DualZ t σ) :
    let e := (coord t ht hX hv hm).trans (B7Change.topCycle hd).symm
    e (u x) = (Int.negOnePow j : ℤ) •
      (homologyAction (B7Fixed.onLink g hs) m).act (e x) := by
  obtain ⟨y,rfl⟩ := B7Marked.onto t σ x
  have h := signed t ht hX hv hm g hs hc y
  rw [hu,map_smul] at h
  have h' := congrArg (fun z : LLLATL.cycles (link X σ) m ↦ δ • z) h
  rw [smul_smul,hδ,one_smul,smul_smul,he] at h'
  dsimp only [LinearEquiv.trans_apply]
  rw [h',map_smul]
  rfl

include ht hX hv hm hs hc hu in
theorem blocks {K : Finset (Finset W)} {d : ℤ}
    (hl : IsComplex (link X σ)) (hd : dim (link X σ) = m)
    (hK : PresentsFixedComplex (B7Fixed.onLink g hs) K)
    (hdk : dim K = d) (hle : d ≤ m)
    (hx : ∀ i, i ≠ m → Subsingleton (homology (link X σ) i))
    (hk : ∀ i, i ≠ d → Subsingleton (homology K i))
    (he : δ * orientation g σ = (Int.negOnePow (m-d) : ℤ)) (hδ : δ * δ = 1) :
    B7Block.Permutes u (finrank ℤ (homology K d))
      ((finrank ℤ (DualZ t σ) - finrank ℤ (homology K d))/2) :=
  B7Block.of_fixed (B7Fixed.onLink g hs) hl hd hK hdk hle hx hk
    ((coord t ht hX hv hm).trans (B7Change.topCycle hd).symm)
    (action t ht hX hv hm g hs hc hu hd he hδ)

set_option pp.fullNames true
end B7Motion
end
end

section

open Module Finset LCTRO
open LFR2A1 (costar)
noncomputable section
namespace B7Relative

section Integral
variable {V : Type} [LinearOrder V] {Y : Finset (Finset V)} {A : Finset V}

def delta (Y : Finset (Finset V)) (A : Finset V) : ℕ :=
  finrank ℤ (F1.homology (F1.link Y A) (F1.dim Y - A.card))

theorem link_eq (Y : Finset (Finset V)) (A : Finset V) : LFFC2.link Y A = F1.link Y A := by
  ext T
  simp only [LFFC2.link, F1.link, mem_filter]

omit [LinearOrder V] in
theorem redEuler_eq (Y : Finset (Finset V)) : LeanExpC235.redEuler Y = LCTRE.rchi Y := by
  simp only [LeanExpC235.redEuler, LCTRE.rchi, sum_neg_distrib]

theorem pure_of_shelling (hs : SHL.Shellable Y) : LFFC2.IsPureN Y (Y.sup card) := by
  obtain ⟨N,F,hN,hF,hsize,_⟩ := hs
  refine ⟨fun _ h ↦ le_sup h,?_⟩
  intro C hC
  obtain ⟨i,hi,hCi⟩ := (hF _).mp hC
  refine ⟨F i,(hF _).mpr ⟨i,hi,Subset.rfl⟩,hCi,?_⟩
  have h := hsize i hi
  unfold F1.dim at h
  omega

theorem delta_euler (hs : SHL.Shellable Y) (hA : A ∈ Y) :
    (delta Y A : ℚ) = LTJ.sg (F1.dim Y - A.card) * (LCTRE.rchi (LFFC2.link Y A) : ℚ) := by
  have hcm : F1.IsCM Y := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs
  have hd := LFFC2.dim_link hcm.1 (pure_of_shelling hs) hA
  have hc := LFFC2.isComplex_link hcm.1 hA
  rw [link_eq] at hd hc
  have he := LeanExpC235.top_betti_of_acyclic (F1.link Y A) _ hc hd (by
    intro i hi
    exact hcm.2 A hA i (hd.symm ▸ hi))
  rw [redEuler_eq] at he
  have heq := congrArg (fun x : ℤ ↦ (x : ℚ)) he
  rw [link_eq]
  simpa only [delta, LTJ.sg, Int.negOnePow, Int.cast_mul, Int.cast_natCast] using heq

theorem cofaces_integral (hs : SHL.Shellable Y) (hA : A ∈ Y) :
    ∑ C ∈ Y with A ⊆ C, -((-1 : ℚ) ^ C.card) =
      (-1 : ℚ) ^ (Y.sup card + 1) * (delta Y A : ℚ) := by
  have hc : F1.IsCM Y := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs
  rw [link_sum hc.1.2, delta_euler hs hA, HXLTJAux.negpow_eq_sg, HXLTJAux.negpow_eq_sg,
    ← mul_assoc, ← HXLTJAux.sg_add]
  congr 1
  apply HXLTJAux.sg_congr
  unfold F1.dim
  omega

end Integral

section Map
variable {I J : Type} [DecidableEq I] [DecidableEq J]

theorem cofaces_map (T : Finset (Finset I)) (A : Finset I) (e : I ↪ J) :
    ∑ C ∈ T with A ⊆ C, -((-1 : ℚ) ^ C.card) =
      ∑ C ∈ T.map (Finset.mapEmbedding e).toEmbedding with A.map e ⊆ C, -((-1 : ℚ) ^ C.card) := by
  rw [sum_filter, sum_filter, sum_map]
  refine sum_congr rfl fun C _ ↦ ?_
  change _ = if A.map e ⊆ C.map e then -((-1 : ℚ) ^ (C.map e).card) else 0
  simp only [map_subset_map, card_map]

end Map

theorem integral_trace {V J : Type} [Fintype V] [LinearOrder V] [LinearOrder J]
    {X : Finset (Finset V)} {g : Equiv.Perm V} {A : Finset (Finset V)}
    {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    {f : End ℚ M} {r n j : ℕ}
    (P : LocalData X g A f n j) (hr : 0 < r) (hf : f ^ r = 1)
    {Y : Finset (Finset J)} (e : Finset V ↪ J)
    (he : Y = (K X g).map (Finset.mapEmbedding e).toEmbedding)
    (hs : SHL.Shellable Y) :
    LinearMap.trace ℚ M f = (-1 : ℚ) ^ (((Y.sup card : ℕ) : ℤ) - j) * (delta Y (A.map e) : ℚ) := by
  have hA : A.map e ∈ Y := by rw [he]; exact mem_map.mpr ⟨A,P.face,rfl⟩
  have h := relative_hopf P.complex P.simplicial P.face P.ambient_map P.sub_map
  have : FiniteDimensional ℚ (H V X n) := by unfold H; infer_instance
  have : FiniteDimensional ℚ (H V (costar X (U A)) n) := by unfold H; infer_instance
  rw [supertrace_top P.ambient_vanish, supertrace_top P.sub_vanish, ← mul_sub,
    P.pair.trace hr hf, cofaces_map _ _ e, ← he, cofaces_integral hs hA] at h
  exact cancel_signs h

end B7Relative
end
end

section

noncomputable section
open F1 Finset F16 F18 Module B7Relative B7Rel
open scoped TensorProduct
namespace B7Orbit
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)} {A : Finset V}
  (hs : SHL.Shellable T) (ha : A ∈ T)

include hs ha in
theorem link_data :
    IsComplex T ∧ IsComplex (link T A) ∧ dim (link T A) = dim T-A.card ∧
    (∀ i : ℤ, i ≠ dim T-A.card → Subsingleton (homology (link T A) i)) := by
  have hcm : IsCM T := SHCM.unitProof_SHCM.{0,0}.2.1 _ _ hs
  have hd := LFFC2.dim_link hcm.1 (pure_of_shelling hs) ha
  have hc := LFFC2.isComplex_link hcm.1 ha
  rw [B7Relative.link_eq] at hd hc
  refine ⟨hcm.1,hc,hd,?_⟩
  intro i hi
  rw [← hd] at hi
  rcases lt_or_gt_of_ne hi with h | h
  · exact hcm.2 A ha i h
  · exact HXG1DAux.subsingleton_homology_high _ h

variable (R : Type) [CommRing R]

def coefficients (hs : SHL.Shellable T) (ha : A ∈ T) :
    (R ⊗[ℤ] homology (link T A) (dim T - A.card)) ≃ₗ[R] Top R T A (dim T) :=
  let h := link_data hs ha
  B7Rel.extension R h.1 h.2.1 h.2.2.1 (h.2.2.2 _ (by omega))

include hs ha in
theorem free :
    Nonempty (Top R T A (dim T) ≃ₗ[R] (R ⊗[ℤ] (Fin (delta T A) → ℤ))) := by
  obtain ⟨e⟩ := B7Change.basis (link_data hs ha).2.2.1
  exact ⟨(coefficients R hs ha).symm.trans (e.baseChange ℤ R _ _)⟩

include hs ha in
theorem top_rank [Nontrivial R] :
    finrank R (Top R T A (dim T)) = delta T A := by
  obtain ⟨hx,hl,hd,hz⟩ := link_data hs ha
  exact B7Rel.rank R hx hl hd (hz _ (by omega))

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable {Q : CoxFactor} {F : Refl} {w : Q.G} {Θ : Finset (AtomOf (CPFVtx Q.B))}

abbrev orbit (Q : CoxFactor) (F : Refl) (w : Q.G) := Kfw Q.cs Q.chi F w

theorem parking (hΘ : Θ ∈ orbit Q F w) :
    Nonempty (Top R (orbit Q F w) Θ (dim (orbit Q F w)) ≃ₗ[R]
      (R ⊗[ℤ] (Fin (delta (orbit Q F w) Θ) → ℤ))) :=
  free (ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w) hΘ R

theorem binary (hΘ : Θ ∈ orbit Q F w) :
    finrank (ZMod 2) (Top (ZMod 2) (orbit Q F w) Θ (dim (orbit Q F w))) =
      delta (orbit Q F w) Θ :=
  top_rank (ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w) hΘ (ZMod 2)

set_option pp.fullNames true
end B7Orbit
end
end

section

noncomputable section
open F1 Finset LLLATL Module LCTRO B7Relative B7Join
open scoped TensorProduct
open LFR2A1 (costar)
namespace B7Compare
variable {V W : Type} [LinearOrder V] [LinearOrder W]
  {X : Finset (Finset V)} {T : Finset (Finset W)}

theorem dim_le (g : SimplicialInvolution X) (h : PresentsFixedComplex g T) :
    dim T ≤ dim X := by
  obtain ⟨ht,⟨e⟩⟩ := h
  have bound (s : Finset W) (hs : s ∈ T) (hn : s.Nonempty) :
      s.card ≤ (e ⟨s,hs,hn⟩).val.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [card_insert_of_notMem ha]
      by_cases h : s.Nonempty
      · have hs' := ht.2 _ hs _ (subset_insert a s)
        have he : (e ⟨s,hs',h⟩).val ⊂ (e ⟨insert a s,hs,hn⟩).val :=
          e.strictMono (show (⟨s,hs',h⟩ : FacePoset T) < ⟨insert a s,hs,hn⟩
            from ssubset_insert ha)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hs' h) (card_lt_card he))
      · have := card_pos.mpr (e ⟨insert a s,hs,hn⟩).property.2.1
        have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
        omega
  have le : T.sup card ≤ X.sup card := by
    apply Finset.sup_le
    intro s hs
    by_cases h : s.Nonempty
    · exact (bound s hs h).trans (le_sup (e ⟨s,hs,h⟩).property.1)
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      exact Nat.zero_le _
  unfold F1.dim
  omega

variable [Fintype V] {A : Finset (Finset V)} {n j : ℕ}

theorem change (hs : SHL.Shellable X) {σ : Finset V} (hσ : σ ∈ X)
    (hd : dim X = (n:ℤ)-1) : B7Reduction.Good X σ ((n:ℤ)-1) := by
  obtain ⟨_,hl,he,hz⟩ := B7Orbit.link_data hs hσ
  rw [hd] at he hz
  exact ⟨hl,he,hz _ (by omega)⟩

theorem split (g : SimplicialInvolution X) (e : Finset V ↪ W)
    (he : T = (K X g.perm).map (mapEmbedding e).toEmbedding)
    (ha : A ∈ K X g.perm)
    (hs : ∀ z ∈ X, z.map g.perm.toEmbedding = z → ∃ B, B ∈ K X g.perm ∧ U B = z)
    (hX : SHL.Shellable X) (hT : SHL.Shellable T)
    (hd : dim X = (n:ℤ)-1) (hj : dim T = (j:ℤ)-1)
    (t : Fc V X n → ℤ) (ht : ∀ i, t i ≠ 0)
    (hv : B7Pair.LowZero (costar X (U A)) ((n:ℤ)-1))
    {c : End ℤ (B7Marked.C X n)} (hc : B7Move.Signed g.perm c)
    {u : End ℤ (DualZ t (U A))}
    (hu : ∀ x, B7Lattice.quotient (B7Marked.ell t (U A)) (c x) =
      (Int.negOnePow ((n:ℤ)-j) : ℤ) • u (B7Lattice.quotient (B7Marked.ell t (U A)) x)) :
    B7Block.Permutes u (delta T (A.map e))
      ((finrank ℤ (DualZ t (U A)) - delta T (A.map e))/2) := by
  have hat : A.map e ∈ T := by rw [he]; exact mem_map.mpr ⟨_,ha,rfl⟩
  obtain ⟨cx,cl,dl,hx⟩ := B7Orbit.link_data hX (HXLTJAux.mem_KT.mp ha).2
  obtain ⟨ct,_,dk,hk⟩ := B7Orbit.link_data hT hat
  have hpres := B7Fixed.presents cx ct g e he ha hs
  have hle := dim_le _ hpres
  rw [dk,dl] at hle
  apply B7Motion.blocks t ht cx hv
    (show (n:ℤ)-1 = dim X - (U A).card + (U A).card by omega)
    g (union_stable ha) hc hu cl dl hpres dk hle hx hk
  · rw [B7Parity.on_union g cx ha,hd,hj,card_map]
    exact B7Parity.cancel _ _ _ _
  · exact B7Block.eps_sq _

theorem object {M : Type} [AddCommGroup M] {u : End ℤ M} {a : Finset W} {c : ℕ}
    (ht : SHL.Shellable T) (ha : a ∈ T)
    (hs : B7Block.Permutes u (delta T a) c)
    (b : B7Tate.Action (B7Tate.k ⊗[ℤ] M)) (hb : b.g = u.baseChange B7Tate.k) :
    Nonempty (B7Tate.Value b ≃ₗ[B7Tate.k] B7Rel.Top B7Tate.k T a (dim T)) := by
  obtain ⟨p⟩ := B7Block.tate hs b hb
  obtain ⟨q⟩ := B7Orbit.free ht ha B7Tate.k
  exact ⟨p.trans q.symm⟩

set_option pp.fullNames true
end B7Compare
end
end

section

namespace B7Rank
section Degree
open F16
open scoped BigOperators

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}

omit [DecidableEq B] in
theorem linear_apply_eq_sum (L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (x : B →₀ ℝ) :
    L x = ∑ j : B, x j • L (simpleRoot j) := by
  have hx : (∑ j : B, x j • simpleRoot j) = x := by
    simp only [simpleRoot, Finsupp.smul_single_one, Finsupp.univ_sum_single]
  calc
    L x = L (∑ j : B, x j • simpleRoot j) := congrArg L hx.symm
    _ = _ := by simp only [map_sum, map_smul]

theorem det_map_columns (L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (v : B → B →₀ ℝ) :
    (Matrix.of fun i k => L (v k) i).det =
      (Matrix.of fun i j => L (simpleRoot j) i).det * (Matrix.of fun i k => v k i).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i k
  change L (v k) i = ∑ j : B, L (simpleRoot j) i * v k j
  rw [linear_apply_eq_sum L (v k), Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- If the off-diagonal entries go only from the complement of `p` to `p`,
only the identity permutation contributes to the determinant. -/
theorem det_of_two_blocks (A : Matrix B B ℝ) (p : B → Prop)
    (hcol : ∀ i j, p j → i ≠ j → A i j = 0)
    (hrow : ∀ i j, ¬ p i → i ≠ j → A i j = 0) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm B)]
  · simp
  · intro π _ hπ
    obtain ⟨k, hk⟩ : ∃ k, π k ≠ k := by
      by_contra! h
      apply hπ
      ext k
      exact h k
    obtain ⟨j, hj⟩ : ∃ j, A (π j) j = 0 := by
      by_cases hp : p k
      · exact ⟨k, hcol _ _ hp hk⟩
      · obtain ⟨j, hj⟩ := π.surjective k
        have hkj : k ≠ j := by
          rintro rfl
          exact hk hj
        exact ⟨j, by rw [hj]; exact hrow _ _ hp hkj⟩
    have hz : (∏ i, A (π i) i) = 0 :=
      Finset.prod_eq_zero (f := fun i => A (π i) i) (Finset.mem_univ j) hj
    rw [hz, smul_zero]
  · simp

variable [Finite W]
/-- On a face, the truncated action is represented by the colour product with
the columns at the fixed negative simple roots replaced by identity columns. -/
theorem det_tau_on_face (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (C : Finset (B →₀ ℝ)) (hC : C ∈ gammaC χ) (σ : B ≃ C) :
    (Matrix.of fun i k => TWU.lamV χ (F49.tauC χ e (σ k : B →₀ ℝ)) i).det =
      (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = e).card *
        (Matrix.of fun i k => TWU.lamV χ (σ k : B →₀ ℝ) i).det := by
  classical
  obtain ⟨hCsub, hCpair⟩ := (F16.CpfApi.mem_gammaC_iff χ C).mp hC
  let ρ : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation cs (χ.prod e)
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    Finsupp.linearCombination ℝ fun j =>
      if χ.colour j ≠ e ∧ -simpleRoot j ∈ C then simpleRoot j else ρ (simpleRoot j)
  have hL (j : B) : L (simpleRoot j) =
      if χ.colour j ≠ e ∧ -simpleRoot j ∈ C then simpleRoot j else ρ (simpleRoot j) := by
    simp only [L, simpleRoot, Finsupp.linearCombination_single, one_smul]
  have haction (a : B →₀ ℝ) (ha : a ∈ C) : L a = F49.tauC χ e a := by
    by_cases h : ∃ j, χ.colour j ≠ e ∧ a = -simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := h
      rw [F49.tauC, ite_eq_left ⟨j, hj, rfl⟩, map_neg, hL, ite_eq_left ⟨hj, ha⟩]
    · rw [F49.tauC, ite_eq_right h]
      change L a = ρ a
      rw [linear_apply_eq_sum L a, linear_apply_eq_sum ρ a]
      apply Finset.sum_congr rfl
      intro j _
      rw [hL]
      split
      · rename_i hj
        have hne : a ≠ -simpleRoot j := fun h' => h ⟨j, hj.1, h'⟩
        have hz := (F49.C1Api.compat_neg_simple cs χ j a (hCsub ha)).mp
          (hCpair (-simpleRoot j) hj.2 a ha hne.symm)
        simp [hz]
      · rfl
  have hactive (j : B) (hj : χ.colour j = e) : L (simpleRoot j) = -simpleRoot j := by
    rw [hL, ite_eq_right (fun h => h.1 hj)]
    exact F20.TauApi.TauInt.prod_simpleRoot_self cs (F20.Glue.ofF16 χ) hj
  have hother (i : B) (hi : χ.colour i ≠ e) (j : B) :
      L (simpleRoot j) i = simpleRoot j i := by
    rw [hL]
    split
    · rfl
    · exact F20.TauApi.TauInt.prod_apply_of_colour_ne cs (F20.Glue.ofF16 χ) e (simpleRoot j) hi
  let A : Matrix B B ℝ := Matrix.of fun i j => L (simpleRoot j) i
  have hdet : A.det = (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = e).card := by
    calc
      A.det = ∏ i, A i i := by
        apply det_of_two_blocks A (fun j => χ.colour j = e)
        · intro i j hj hij
          change L (simpleRoot j) i = 0
          rw [hactive j hj]
          simp [simpleRoot, hij.symm]
        · intro i j hi hij
          change L (simpleRoot j) i = 0
          rw [hother i hi j]
          simp [simpleRoot, hij.symm]
      _ = _ := by
        have hdiag (j : B) : A j j = if χ.colour j = e then -1 else 1 := by
          change L (simpleRoot j) j = _
          by_cases hj : χ.colour j = e
          · rw [hactive j hj, ite_eq_left hj, Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self]
          · rw [hother j hj j, ite_eq_right hj, F16.Glue.simpleRoot_apply_self]
        simp_rw [hdiag]
        rw [← Finset.prod_filter (s := Finset.univ) (fun j => χ.colour j = e) (fun _ => (-1 : ℝ))]
        simp
  let Λ : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    Finsupp.linearCombination ℝ fun j => TWU.epsCol χ j • TWM.fundW M j
  have hΛ (a : B →₀ ℝ) : TWU.lamV χ a = Λ a := by
    change a.sum (fun j r => (r * TWU.epsCol χ j) • TWM.fundW M j) = _
    simp only [Λ, Finsupp.linearCombination_apply, smul_smul]
  let v : B → B →₀ ℝ := fun k => σ k
  have hτ : (fun k => F49.tauC χ e (v k)) = fun k => L (v k) := by
    funext k
    exact (haction _ (σ k).property).symm
  simp_rw [hΛ]
  change (Matrix.of fun i k => Λ ((fun k => F49.tauC χ e (v k)) k) i).det =
    (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = e).card *
      (Matrix.of fun i k => Λ (v k) i).det
  rw [hτ, det_map_columns Λ (fun k => L (v k)), det_map_columns L v, det_map_columns Λ v]
  change _ * (A.det * _) = _ * (_ * _)
  rw [hdet]
  ring

end Degree
section Wall

open Classical F16 P1OD3
open scoped BigOperators

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "L" => TWU.lamV χ
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

omit [DecidableEq B] in
theorem clusterSpans {C : Finset V} (hC : C ∈ gammaC χ)
    (hcard : C.card = Fintype.card B) :
    Submodule.span ℝ (Set.range fun a : C => L a.val) = ⊤ := by
  have hi : LinearIndependent ℝ (fun a : C => L a.val) := by
    simpa [yM] using HXP1L34Aux.face_independent χ hC
  apply hi.span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_coe, Module.finrank_finsupp_self, hcard]

omit [Fintype B] in
theorem singletonComplement {E C : Finset V} (hEC : E ⊆ C)
    (hcard : E.card + 1 = C.card) : ∃ x, C \ E = {x} := by
  apply Finset.card_eq_one.mp
  rw [Finset.card_sdiff_of_subset hEC]
  omega

theorem wallPairingNeZero {E C : Finset V} {x r : V}
    (hC : C ∈ gammaC χ) (hcard : C.card = Fintype.card B)
    (hother : ∀ a ∈ C, a ≠ x → a ∈ E) (hr : r ∈ roots cs)
    (hperp : ∀ a ∈ E, G r (L a) = 0) : G r (L x) ≠ 0 := by
  intro hx
  have hzero : G r = 0 := by
    apply LinearMap.ext_on_range (clusterSpans χ hC hcard)
    intro a
    change G r (L a.val) = 0
    by_cases ha : a.val = x
    · rwa [ha]
    · exact hperp _ (hother _ a.property ha)
  have h := DFunLike.congr_fun hzero r
  rw [F73.RootApi.form_root_self cs hr, LinearMap.zero_apply] at h
  exact one_ne_zero h

/-- A ridge has one cluster on each side and a common positive wall root. -/
theorem adjacentClusters {D D' : Finset V}
    (hD : D ∈ gammaC χ) (hDc : D.card = Fintype.card B)
    (hD' : D' ∈ gammaC χ) (hD'c : D'.card = Fintype.card B)
    (hcard : (D ∩ D').card + 1 = Fintype.card B) :
    (∀ C ∈ gammaC χ, C.card = Fintype.card B → D ∩ D' ⊆ C → C = D ∨ C = D') ∧
    ∃ r ∈ roots cs, (∀ a ∈ D ∩ D', G r (L a) = 0) ∧
      ∀ x ∈ D \ D', ∀ x' ∈ D' \ D,
        (0 < G r (L x) ∧ G r (L x') < 0) ∨ (G r (L x) < 0 ∧ 0 < G r (L x')) := by
  let E := D ∩ D'
  let y := yM χ false
  let sign := wallSign cs y
  let wall := wallR cs y
  let onSide (C : Finset V) (ε : ℤ) :=
    (C ∈ gammaC χ ∧ C.card = Fintype.card B) ∧ E ⊆ C ∧
      ∀ a ∈ C, a ∉ E → sign C a = ε
  have hED : E ⊆ D := Finset.inter_subset_left
  have hED' : E ⊆ D' := Finset.inter_subset_right
  have hE := (F16.gammaC_isComplex cs χ).2 D hD E hED
  have hne : D ≠ D' := by
    intro h
    subst D'
    rw [Finset.inter_self] at hcard
    omega
  have sole {C : Finset V} {x : V} (h : C \ E = {x}) {a : V}
      (ha : a ∈ C) (hne : a ∉ E) : a = x := by
    have hm := Finset.mem_sdiff.mpr ⟨ha, hne⟩
    rw [h, Finset.mem_singleton] at hm
    exact hm
  have other {C : Finset V} {x : V} (h : C \ E = {x}) {a : V}
      (ha : a ∈ C) (hne : a ≠ x) : a ∈ E := by
    by_contra hout
    exact hne (sole h ha hout)
  have side {C : Finset V} (hC : C ∈ gammaC χ) (hCc : C.card = Fintype.card B)
      (hEC : E ⊆ C) {x : V} (hx : C \ E = {x}) : onSide C (sign C x) := by
    refine ⟨⟨hC, hCc⟩, hEC, ?_⟩
    intro a ha hout
    rw [sole hx ha hout]
  have signCases (C : Finset V) (x : V) : sign C x = 1 ∨ sign C x = -1 := by
    change (if 0 < G (wall C x) (y x) then (1 : ℤ) else -1) = 1 ∨
      (if 0 < G (wall C x) (y x) then (1 : ℤ) else -1) = -1
    split <;> simp
  have twoSides (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :=
    P1L34.unitProof_P1L34 B W M cs χ E hE ε hε
  have unique {C C' : Finset V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
      (hC : onSide C ε) (hC' : onSide C' ε) : C = C' := by
    obtain ⟨A, _, hu⟩ := (twoSides ε hε).1
    exact (hu C hC).trans (hu C' hC').symm
  obtain ⟨x, hx⟩ := singletonComplement hED (hcard.trans hDc.symm)
  obtain ⟨x', hx'⟩ := singletonComplement hED' (hcard.trans hD'c.symm)
  have hs := side hD hDc hED hx
  have hs' := side hD' hD'c hED' hx'
  have hsign_ne : sign D x ≠ sign D' x' := by
    intro he
    apply hne
    exact unique (signCases D x) hs (he.symm ▸ hs')
  have walls {C : Finset V} {t : V} (ht : C \ E = {t}) (hC : onSide C (sign C t)) :
      ({wall C t} : Set V) = PiY cs y E := by
    have hw := (twoSides _ (signCases C t)).2 C hC.1 hC.2.1 hC.2.2
    change (↑((C \ E).image (wall C)) : Set V) = PiY cs y E at hw
    rwa [ht, Finset.image_singleton, Finset.coe_singleton] at hw
  let r := wall D x
  have hrPi : r ∈ PiY cs y E := by
    rw [← walls hx hs]
    exact Set.mem_singleton _
  have hrPhi : r ∈ PhiY cs y E := hrPi.1
  have hr : r ∈ roots cs := hrPhi.1.1
  have hperp : ∀ a ∈ E, G r (L a) = 0 := by
    simpa [y, yM] using hrPhi.2
  have hrEq : r = wall D' x' := by
    rw [← walls hx' hs'] at hrPi
    exact Set.mem_singleton_iff.mp hrPi
  have hxne := wallPairingNeZero χ hD hDc (fun a ha hn => other hx ha hn) hr hperp
  have hx'ne := wallPairingNeZero χ hD' hD'c (fun a ha hn => other hx' ha hn) hr hperp
  have hsign :
      (if 0 < G r (L x) then (1 : ℤ) else -1) ≠
        (if 0 < G r (L x') then (1 : ℤ) else -1) := by
    change (if 0 < G r (y x) then (1 : ℤ) else -1) ≠
      (if 0 < G (wall D' x') (y x') then (1 : ℤ) else -1) at hsign_ne
    rw [← hrEq] at hsign_ne
    simpa [y, yM] using hsign_ne
  refine ⟨?_, r, hr, hperp, ?_⟩
  · intro C hC hCc hEC
    obtain ⟨t, ht⟩ := singletonComplement hEC (hcard.trans hCc.symm)
    have hCt := side hC hCc hEC ht
    by_cases he : sign C t = sign D x
    · exact Or.inl (unique (signCases C t) hCt (he.symm ▸ hs))
    · have he' : sign C t = sign D' x' := by
        rcases signCases C t with ht | ht <;> rcases signCases D x with hd | hd <;>
          rcases signCases D' x' with hd' | hd' <;>
          first
          | exact ht.trans hd'.symm
          | exact (he (ht.trans hd.symm)).elim
          | exact (hsign_ne (hd.trans hd'.symm)).elim
      exact Or.inr (unique (signCases C t) hCt (he'.symm ▸ hs'))
  · intro a ha a' ha'
    obtain ⟨haD, haD'⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨ha'D', ha'D⟩ := Finset.mem_sdiff.mp ha'
    have he := sole hx haD (fun h => haD' (Finset.mem_inter.mp h).2)
    have he' := sole hx' ha'D' (fun h => ha'D (Finset.mem_inter.mp h).1)
    rw [he, he']
    by_cases hpos : 0 < G r (L x)
    · have hnpos : ¬ 0 < G r (L x') := by
        intro hp
        exact hsign (by simp [hpos, hp])
      exact Or.inl ⟨hpos, lt_of_le_of_ne (le_of_not_gt hnpos) hx'ne⟩
    · have hpos' : 0 < G r (L x') := by
        by_contra hn
        exact hsign (by simp [hpos, hn])
      exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt hpos) hxne, hpos'⟩

/-- The ridge normal spans the perpendicular line, so a fixer acts on it by a sign. -/
theorem ridgeFixers {E C : Finset V} {x r : V}
    (hC : C ∈ gammaC χ) (hcard : C.card = Fintype.card B)
    (hother : ∀ a ∈ C, a ≠ x → a ∈ E)
    (hr : r ∈ roots cs) (hperp : ∀ a ∈ E, G r (L a) = 0) :
    ∃ s : W, s ≠ 1 ∧ (∀ a ∈ E, ρ s (L a) = L a) ∧
      ∀ g : W, (∀ a ∈ E, ρ g (L a) = L a) ↔ g = 1 ∨ g = s := by
  have hspan := clusterSpans χ hC hcard
  have hx := wallPairingNeZero χ hC hcard hother hr hperp
  have hr2 := F73.RootApi.form_root_self cs hr
  let s := F16.rootRefl cs r
  have hsE (a) (ha : a ∈ E) : ρ s (L a) = L a :=
    (F73.RootApi.rootRefl_fix_iff cs hr _).2 (hperp a ha)
  have hsr : ρ s r = -r := F73.RootApi.rootRefl_self cs hr
  have hsne : s ≠ 1 := by
    intro hs
    rw [hs, F16.Glue.geometricRepresentation_one_apply] at hsr
    have h := congrArg (G r) hsr
    rw [map_neg, hr2] at h
    norm_num at h
  have normal {v : V} (hv : ∀ a ∈ E, G v (L a) = 0) : ∃ c : ℝ, v = c • r := by
    let c := G v (L x) / G r (L x)
    refine ⟨c, ?_⟩
    have hform : G v = c • G r := by
      apply LinearMap.ext_on_range hspan
      intro a
      change G v (L a.val) = c * G r (L a.val)
      by_cases ha : a.val = x
      · rw [ha]
        exact (div_mul_cancel₀ _ hx).symm
      · have he := hother _ a.property ha
        rw [hv _ he, hperp _ he, mul_zero]
    by_contra hne
    have hzeroForm : G (v - c • r) = 0 := by
      rw [map_sub, map_smul, ← hform, sub_self]
    have hzero : G (v - c • r) (v - c • r) = 0 := by
      rw [hzeroForm, LinearMap.zero_apply]
    exact (ne_of_gt (F16.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hne))) hzero
  have preserved := F16.Glue.geometricForm_geometricRepresentation cs
  have applyMul := F16.Glue.geometricRepresentation_mul_apply cs
  have oneApply := F16.Glue.geometricRepresentation_one_apply cs
  have invApply := F16.Glue.geometricRepresentation_inv_apply_apply cs
  have eqOne {g : W} (hg : ∀ a ∈ E, ρ g (L a) = L a) (hgr : ρ g r = r) : g = 1 := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro v
    rw [oneApply]
    obtain ⟨c, hc⟩ := normal (v := ρ g v - v) (by
      intro a ha
      have h := preserved g v (L a)
      rw [hg a ha] at h
      rw [LinearMap.BilinForm.sub_left, h, sub_self])
    have h := preserved g v r
    rw [hgr] at h
    have hc0 : c = 0 := by
      have hz : G (ρ g v - v) r = 0 := by
        rw [LinearMap.BilinForm.sub_left, h, sub_self]
      rwa [hc, LinearMap.BilinForm.smul_left, hr2, mul_one] at hz
    exact sub_eq_zero.mp (by simpa [hc0] using hc)
  refine ⟨s, hsne, hsE, fun g => ⟨?_, ?_⟩⟩
  · intro hg
    obtain ⟨c, hc⟩ := normal (v := ρ g r) (by
      intro a ha
      have h := preserved g r (L a)
      rwa [hg a ha, hperp a ha] at h)
    have hq := preserved g r r
    rw [hc, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hr2, mul_one] at hq
    have hz : (c - 1) * (c + 1) = 0 := by nlinarith [hq]
    rcases mul_eq_zero.mp hz with h | h
    · left
      apply eqOne hg
      simpa [sub_eq_zero.mp h] using hc
    · right
      have hcneg : c = -1 := by linarith
      have hgr : ρ g r = -r := by simpa [hcneg] using hc
      have hsg : s⁻¹ * g = 1 := eqOne (by
        intro a ha
        rw [applyMul, hg a ha]
        exact (congrArg (ρ s⁻¹) (hsE a ha).symm).trans (invApply s _))
        (by rw [applyMul, hgr, ← hsr, invApply])
      calc
        g = s * (s⁻¹ * g) := by simp
        _ = s := by rw [hsg, mul_one]
  · rintro (rfl | rfl) a ha
    · exact oneApply _
    · exact hsE a ha

/-- The determinant with a replaced column scales by that column's coordinate in the old basis. -/
theorem determinantOpposite {D E : Finset V} {r : V}
    (hD : D ∈ gammaC χ) (hED : E ⊆ D) (hperp : ∀ a ∈ E, G r (L a) = 0)
    (i0 : B) (τ : B → V) (hinj : Function.Injective τ)
    (hτ : τ i0 ∈ D) (hrest : ∀ i, i ≠ i0 → τ i ∈ E) (x' : V)
    (hside : (0 < G r (L (τ i0)) ∧ G r (L x') < 0) ∨
      (G r (L (τ i0)) < 0 ∧ 0 < G r (L x'))) :
    Matrix.det (Matrix.of fun (i k : B) => L (τ k) i) *
      Matrix.det (Matrix.of fun (i k : B) => L (Function.update τ i0 x' k) i) < 0 := by
  let v : B → V := fun i => L (τ i)
  have hmem (i : B) : τ i ∈ D := by
    by_cases hi : i = i0
    · rwa [hi]
    · exact hED (hrest i hi)
  have hiD : LinearIndependent ℝ (fun a : D => L a.val) := by
    simpa [yM] using HXP1L34Aux.face_independent χ hD
  have hi : LinearIndependent ℝ v :=
    hiD.comp (fun i => ⟨τ i, hmem i⟩) (fun _ _ hij => hinj (congrArg Subtype.val hij))
  have hspan := hi.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_finsupp_self])
  have hmem' : L x' ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem'
  have hp : G r (L x') = c i0 * G r (v i0) := by
    rw [← hc, map_sum]
    simp only [LinearMap.BilinForm.smul_right]
    exact Finset.sum_eq_single i0
      (fun i _ hi => by simp [v, hperp _ (hrest i hi)])
      (fun hn => (hn (Finset.mem_univ i0)).elim)
  have hcneg : c i0 < 0 := by
    by_contra! hn
    rcases hside with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · change 0 < G r (v i0) at hpos
      rw [hp] at hneg
      exact (not_lt_of_ge (mul_nonneg hn hpos.le)) hneg
    · change G r (v i0) < 0 at hneg
      rw [hp] at hpos
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn hneg.le)) hpos
  let A : Matrix B B ℝ := Matrix.of fun i k => v k i
  have hcols : LinearIndependent ℝ A.col := by
    let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
    change LinearIndependent ℝ (e.toLinearMap ∘ v)
    exact hi.map' e.toLinearMap (LinearMap.ker_eq_bot_of_injective e.injective)
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_col_iff_isUnit.mp hcols))
  have hupdate : (Matrix.of fun (i k : B) => L (Function.update τ i0 x' k) i) =
      A.updateCol i0 (fun j => ∑ i, c i • A j i) := by
    apply Matrix.ext
    intro i k
    by_cases hk : k = i0
    · subst k
      rw [Matrix.updateCol_self]
      have h := congrArg (Finsupp.lapply i : V →ₗ[ℝ] ℝ) hc
      simp only [map_sum, map_smul] at h
      change (∑ k, c k • v k i) = L x' i at h
      simpa only [Matrix.of_apply, Function.update_self, A] using h.symm
    · rw [Matrix.updateCol_ne hk]
      simp only [Matrix.of_apply, Function.update_of_ne hk, A, v]
  change A.det * _ < 0
  rw [hupdate, Matrix.det_updateCol_sum]
  change A.det * (c i0 * A.det) < 0
  calc
    A.det * (c i0 * A.det) = c i0 * A.det ^ 2 := by ring
    _ < 0 := mul_neg_of_neg_of_pos hcneg (sq_pos_of_ne_zero hdet)

end Wall
open F16
open Classical in
theorem ridge :
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    ∀ (χ : Bicolouring cs) (D D' : Finset (B →₀ ℝ)),
      D ∈ gammaC χ → D.card = Fintype.card B → D' ∈ gammaC χ → D'.card = Fintype.card B →
      (D ∩ D').card + 1 = Fintype.card B →
      (∃ s : W, s ≠ 1 ∧ (∀ a ∈ D ∩ D', CoxeterSystem.geometricRepresentation cs s (TWU.lamV χ a) = TWU.lamV χ a) ∧
        ∀ (z w : W) (C : Finset (B →₀ ℝ)),
          (C ∈ gammaC χ ∧ C.card = Fintype.card B ∧ D ∩ D' ⊆ C ∧
            ∀ a ∈ D ∩ D', CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ a) =
              CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ a)) ↔
          ((C = D ∨ C = D') ∧ (w = z ∨ w = z * s))) ∧
      ∀ (i0 : B) (τ : B → (B →₀ ℝ)), Function.Injective τ → τ i0 ∈ D \ D' → (∀ i, i ≠ i0 → τ i ∈ D ∩ D') →
        ∀ x' ∈ D' \ D,
          Matrix.det (Matrix.of fun (i k : B) => TWU.lamV χ (τ k) i) *
            Matrix.det (Matrix.of fun (i k : B) => TWU.lamV χ (Function.update τ i0 x' k) i) < 0 := by

  classical
  intro B W _ _ M _ _ cs χ D D' hD hDc hD' hD'c hcard
  obtain ⟨clusters, r, hr, hperp, sides⟩ :=
    adjacentClusters χ hD hDc hD' hD'c hcard
  obtain ⟨x, hx⟩ := singletonComplement
    (E := D ∩ D') Finset.inter_subset_left (hcard.trans hDc.symm)
  have hother (a) (ha : a ∈ D) (hax : a ≠ x) : a ∈ D ∩ D' := by
    by_contra hn
    have hm := Finset.mem_sdiff.mpr ⟨ha, hn⟩
    rw [hx, Finset.mem_singleton] at hm
    exact hax hm
  obtain ⟨s, hs, hsE, fixers⟩ := ridgeFixers χ hD hDc hother hr hperp
  constructor
  · refine ⟨s, hs, hsE, ?_⟩
    intro z w C
    have hcancel : z * (z⁻¹ * w) = w := by simp
    constructor
    · rintro ⟨hC, hCc, hEC, hfix⟩
      refine ⟨clusters C hC hCc hEC, ?_⟩
      have hg := (fixers (z⁻¹ * w)).mp (by
        intro a ha
        rw [F16.Glue.geometricRepresentation_mul_apply, hfix a ha,
          F16.Glue.geometricRepresentation_inv_apply_apply])
      rcases hg with h | h
      · exact Or.inl (by rw [← hcancel, h, mul_one])
      · exact Or.inr (by rw [← hcancel, h])
    · rintro ⟨hC, hw⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hC with rfl | rfl
        · exact hD
        · exact hD'
      · rcases hC with rfl | rfl
        · exact hDc
        · exact hD'c
      · rcases hC with rfl | rfl
        · exact Finset.inter_subset_left
        · exact Finset.inter_subset_right
      · intro a ha
        rcases hw with rfl | rfl
        · rfl
        · rw [F16.Glue.geometricRepresentation_mul_apply, hsE a ha]
  · intro i0 τ hinj hi0 hrest x' hx'
    exact determinantOpposite χ hD Finset.inter_subset_left hperp i0 τ hinj
      (Finset.mem_sdiff.mp hi0).1 hrest x' (sides _ hi0 _ hx')
end B7Rank
end

section

open Finset
noncomputable section
namespace B7Sorted
variable {V B : Type} [LinearOrder V] [Fintype B] [DecidableEq B] {n : ℕ}

def det (e : B ≃ Fin n) (L : V → B → ℝ) (f : Fin n → V) : ℝ :=
  (Matrix.of fun i j : B ↦ L (f (e j)) i).det

def weight (e : B ≃ Fin n) (L : V → B → ℝ) (s : Finset V) (hs : s.card = n) : ℚ :=
  ((SignType.sign (det e L (s.orderEmbOfFin hs)) : ℤ) : ℚ)

theorem unit (e : B ≃ Fin n) (L : V → B → ℝ) (s : Finset V) (hs : s.card = n)
    (h : det e L (s.orderEmbOfFin hs) ≠ 0) :
    weight e L s hs * weight e L s hs = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [weight,sign_neg h]
  · simp [weight,sign_pos h]

omit [LinearOrder V] in
theorem reindex (e : B ≃ Fin n) (L : V → B → ℝ) (f : Fin n → V) (p : Equiv.Perm (Fin n)) :
    det e L (f ∘ p) = ((p.sign : ℤ) : ℝ) * det e L f := by
  let q := e.symm.permCongr p
  let M : Matrix B B ℝ := Matrix.of fun i j ↦ L (f (e j)) i
  have h : M.submatrix id q = Matrix.of (fun (i j : B) ↦ L ((f ∘ p) (e j)) i) := by
    ext i j
    simp [M,q, Matrix.submatrix_apply]
  unfold det
  rw [← h, Matrix.det_permute']
  simp [q,M]

def castUnit : ℤˣ →* ℝ := (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)

theorem cast_neg : castUnit (-1) = -1 := by
  change (((-1 : ℤˣ) : ℤ) : ℝ) = _
  norm_num

theorem inversions (p : Equiv.Perm (Fin n)) :
    castUnit p.sign = ∏ i, ∏ j, if i < j ∧ p j < p i then (-1 : ℝ) else 1 := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi,map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_prod,show Finset.Ioi i = univ.filter (i < ·) by ext j; simp,Finset.prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases hij : i < j
  · have hne := p.injective.ne hij.ne
    rcases lt_or_gt_of_ne hne with h | h <;> simp [not_lt_of_gt,cast_neg, *]
  · simp [hij]

def invCount (g : Equiv.Perm V) (s : Finset V) :=
  ((s ×ˢ s).filter (fun p ↦ p.1 < p.2 ∧ g p.2 < g p.1)).card

theorem reorder (g : Equiv.Perm V) {s t : Finset V} (hs : s.card = n) (ht : t.card = n)
    (hst : t = s.map g.toEmbedding) :
    ∃ p : Equiv.Perm (Fin n),
      (t.orderEmbOfFin ht : Fin n → V) ∘ p = g ∘ (s.orderEmbOfFin hs) ∧
      castUnit p.sign = (-1 : ℝ) ^ invCount g s := by
  let a := s.orderEmbOfFin hs
  let b := t.orderEmbOfFin ht
  let i : Fin n → Fin n := fun k ↦ (t.orderIsoOfFin ht).symm
    ⟨g (a k),by rw [hst]; exact mem_map.mpr ⟨_,orderEmbOfFin_mem _ hs k,rfl⟩⟩
  have hi (k) : b (i k) = g (a k) :=
    congrArg Subtype.val ((t.orderIsoOfFin ht).apply_symm_apply _)
  have hinj : Function.Injective i := by
    intro j k he
    apply a.injective
    apply g.injective
    rw [← hi, ← hi, he]
  let p := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hinj)
  have hp (k) : b (p k) = g (a k) := hi k
  refine ⟨p,funext hp,?_⟩
  have hprod {ι : Type} (u : Finset ι) (P : ι → Prop) [DecidablePred P] :
      (-1 : ℝ) ^ (u.filter P).card = ∏ x ∈ u, if P x then -1 else 1 := by
    rw [← prod_filter]
    simp
  have hen (f : V → ℝ) : ∏ x ∈ s, f x = ∏ k, f (a k) := calc
    _ = ∏ x ∈ univ.map a.toEmbedding, f x :=
      congrArg (fun u : Finset V ↦ ∏ x ∈ u, f x) (s.map_orderEmbOfFin_univ hs).symm
    _ = _ := prod_map _ _ _
  rw [inversions,invCount,hprod,Finset.prod_product]
  simp_rw [hen]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro k _
  simp only [← hp,a.lt_iff_lt,b.lt_iff_lt]

theorem transport (e : B ≃ Fin n) (L : V → B → ℝ) (g : Equiv.Perm V)
    {s t : Finset V} (hs : s.card = n) (ht : t.card = n)
    (hst : t = s.map g.toEmbedding) {d : ℕ}
    (h : det e L (g ∘ s.orderEmbOfFin hs) =
      (-1 : ℝ) ^ d * det e L (s.orderEmbOfFin hs)) :
    weight e L t ht * LCTRO.osign g s = (-1 : ℚ) ^ d * weight e L s hs := by
  obtain ⟨p,hp,hsign⟩ := reorder g hs ht hst
  change ((p.sign : ℤ) : ℝ) = _ at hsign
  rw [← hp,reindex,hsign] at h
  have hu := congrArg (fun x : ℝ ↦ ((SignType.sign x : ℤ) : ℚ)) h
  simp only [sign_mul,sign_pow,sign_neg (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)),
    SignType.coe_mul,SignType.coe_pow,SignType.coe_neg_one,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one] at hu
  rw [mul_comm]
  exact hu

end B7Sorted
end
end

section

noncomputable section
namespace B7Sheets
open F16 F18 LTJ Finset
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable {Q : CoxFactor} {A C : Finset (Q.B →₀ ℝ)} {s t : Finset (Vt Q)} {z w : Q.G}

def label (v : Vt Q) := v.val.root
def labels (s : Finset (Vt Q)) := s.image label
def raw (s : Finset (Vt Q)) := s.map (Function.Embedding.subtype _)
def lifted (z : Q.G) (s : Finset (Vt Q)) : Prop :=
  ∀ v ∈ s, P6V.vtx Q.chi z (label v) = v.val

theorem raw_card (s : Finset (Vt Q)) : (raw s).card = s.card := card_map _
theorem raw_injective : Function.Injective (raw (Q := Q)) := Finset.map_injective _
theorem raw_labels (s : Finset (Vt Q)) : (raw s).image CPFVtx.root = labels s := by
  ext a
  simp [raw,labels,label]
theorem labels_mono (h : s ⊆ t) : labels s ⊆ labels t := image_mono label h
theorem lifted_mono (h : s ⊆ t) (ht : lifted z t) : lifted z s :=
  fun v hv ↦ ht v (h hv)

theorem face_model (Q : CoxFactor) (f : Finset (CPFVtx Q.B)) :
    f ∈ cpf Q.cs Q.chi ↔ ∃ C ∈ gammaC Q.chi, ∃ z : Q.G, P6V.cfacet Q.chi C z = f := by
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨C,hC,w,hw⟩
    refine ⟨C,hC,w * (Q.chi.prod false)⁻¹,?_⟩
    ext v
    simpa [P6V.cfacet,mem_image,P6V.vtx,P6V.lpt,Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply] using (hw v).symm
  · rintro ⟨C,hC,u,rfl⟩
    refine ⟨C,hC,u * Q.chi.prod false,fun v ↦ ?_⟩
    simp [P6V.cfacet,mem_image,P6V.vtx,P6V.lpt]

theorem projected (C : Finset (Q.B →₀ ℝ)) (z : Q.G) :
    (P6V.cfacet Q.chi C z).image CPFVtx.root = C := by
  ext a
  simp [P6V.cfacet,P6V.vtx]

theorem of_raw (h : P6V.cfacet Q.chi C z = raw s) : labels s = C ∧ lifted z s := by
  refine ⟨by rw [← raw_labels,← h,projected],?_⟩
  intro v hv
  have hm : v.val ∈ P6V.cfacet Q.chi C z := by
    rw [h]
    exact mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨a,_,ha⟩ := mem_image.mp hm
  have he : a = label v := congrArg CPFVtx.root ha
  exact he ▸ ha

theorem on_sheet (hs : s ∈ Xc Q) : labels s ∈ gammaC Q.chi ∧ ∃ z : Q.G, lifted z s := by
  obtain ⟨C,hC,z,hz⟩ := (face_model Q (raw s)).mp (mem_filter.mp hs).2
  obtain ⟨he,hl⟩ := of_raw hz
  exact ⟨he.symm ▸ hC,z,hl⟩

theorem label_inj (hs : s ∈ Xc Q) : Set.InjOn label (↑s : Set (Vt Q)) := by
  obtain ⟨z,hz⟩ := (on_sheet hs).2
  intro v hv u hu he
  exact Subtype.ext ((hz v hv).symm.trans ((congrArg (P6V.vtx Q.chi z) he).trans (hz u hu)))

theorem labels_card (hs : s ∈ Xc Q) : (labels s).card = s.card :=
  card_image_of_injOn (label_inj hs)

theorem label_mem {v : Vt Q} (hv : v ∈ s) : label v ∈ labels s := mem_image_of_mem _ hv

theorem lifted_subset (hs : lifted z s) (ht : lifted z t) (h : labels s ⊆ labels t) :
    s ⊆ t := by
  intro v hv
  obtain ⟨u,hu,he⟩ := mem_image.mp (h (label_mem hv))
  have huv : u = v :=
    Subtype.ext ((ht u hu).symm.trans ((congrArg (P6V.vtx Q.chi z) he).trans (hs v hv)))
  exact huv ▸ hu

theorem realize (hC : C ∈ gammaC Q.chi) (z : Q.G) :
    ∃ s ∈ Xc Q, labels s = C ∧ lifted z s := by
  have hm := (face_model Q _).mpr ⟨C,hC,z,rfl⟩
  rw [← HXG1DAux.xc_image] at hm
  obtain ⟨s,hs,he⟩ := mem_image.mp hm
  exact ⟨s,hs,of_raw he.symm⟩

theorem cluster (hs : s ∈ Xc Q) (hc : s.card = Fintype.card Q.B) :
    labels s ∈ P6V.clusters Q.chi := by
  let : LinearOrder (Q.B →₀ ℝ) := P6V.rootOrder Q.B
  apply F1.Glue.mem_facets_iff.mpr
  refine ⟨(on_sheet hs).1,fun D hD hsub ↦ eq_of_subset_of_card_le hsub ?_⟩
  rw [labels_card hs,hc]
  exact (F60.gamma_pure Q.cs Q.chi D hD).1

theorem unique_sheet (hs : s ∈ Xc Q) (hc : s.card = Fintype.card Q.B)
    (hz : lifted z s) (hw : lifted w s) : z = w := by
  apply HXP6JUAux.eq_of_action_on_cluster Q.irr (cluster hs hc)
  intro a ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact congrArg CPFVtx.pt ((hz v hv).trans (hw v hv).symm)

end B7Sheets
end
end

section

noncomputable section
open F16 F18 LTJ Finset B7Sheets
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

namespace B7Det
variable {Q : CoxFactor} {F : Refl} {g : Equiv.Perm (Vt Q)} {w : Q.G}

abbrev Tops (Q : CoxFactor) := LCTRO.Fc (Vt Q) (Xc Q) (Fintype.card Q.B)
def L (v : Vt Q) (i : Q.B) : ℝ := TWU.lamV Q.chi (label v) i
def numbering (Q : CoxFactor) := Fintype.equivFin Q.B
def orient (s : Tops Q) : ℚ := B7Sorted.weight (numbering Q) L s.val s.property.2

def projectedOrder (s : Tops Q) : Q.B ≃ labels s.val := by
  let f : s.val → labels s.val := fun v ↦ ⟨label v.val,label_mem v.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro v u he
      exact Subtype.ext (label_inj s.property.1 v.property u.property
        (congrArg Subtype.val he))
    · rintro ⟨a,ha⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact ⟨⟨v,hv⟩,rfl⟩
  exact ((numbering Q).trans (s.val.orderIsoOfFin s.property.2).toEquiv).trans
    (Equiv.ofBijective f hf)

theorem projected_apply (s : Tops Q) (i : Q.B) :
    (projectedOrder s i).val = label (s.val.orderEmbOfFin s.property.2 (numbering Q i)) := rfl

theorem det_ne (s : Tops Q) :
    B7Sorted.det (numbering Q) L (s.val.orderEmbOfFin s.property.2) ≠ 0 := by
  let e := projectedOrder s
  let A : Matrix Q.B Q.B ℝ := Matrix.of fun i j ↦ TWU.lamV Q.chi (e j).val i
  have h := (HXP1L34Aux.face_independent Q.chi (on_sheet s.property.1).1).comp e e.injective
  have hcol : LinearIndependent ℝ A.col :=
    h.map' (Finsupp.lcoeFun : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B → ℝ))
      (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ Finsupp.ext fun i ↦ congrFun h i)
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_col_iff_isUnit.mp hcol)).ne_zero

theorem unit (s : Tops Q) : orient s * orient s = 1 :=
  B7Sorted.unit _ _ _ _ (det_ne s)

def moving : Refl → Bool
  | .S => true
  | .SR => false

theorem colour_count (Q : CoxFactor) (F : Refl) :
    (univ.filter (fun i ↦ Q.chi.colour i = moving F)).card = nJ' Q F := by
  classical
  unfold nJ'
  congr 1
  ext i
  rw [mem_filter,mem_filter]
  cases F <;> cases h : Q.chi.colour i <;> simp [moving,InJ,h]

theorem label_moves (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (s : Tops Q) (v : Vt Q) (hv : v ∈ s.val) :
    label (g v) = F49.tauC Q.chi (moving F) (label v) := by
  have ha := (CpfApi.mem_gammaC_iff Q.chi _).mp (on_sheet s.property.1).1
  have hm := ha.1 (label_mem hv)
  have hf := F49.BaseApi.tau_eq16 Q.cs Q.chi
  unfold label
  rw [hg]
  cases F with
  | S => exact hf.1 _
  | SR => exact hf.2.2.1 _ hm

theorem determinant_moves (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (s : Tops Q) :
    B7Sorted.det (numbering Q) L (g ∘ s.val.orderEmbOfFin s.property.2) =
      (-1 : ℝ) ^ nJ' Q F * B7Sorted.det (numbering Q) L (s.val.orderEmbOfFin s.property.2) := by
  have h := B7Rank.det_tau_on_face Q.cs Q.chi (moving F) _ (on_sheet s.property.1).1
    (projectedOrder s)
  rw [colour_count] at h
  have he : (fun j ↦ label (g (s.val.orderEmbOfFin s.property.2 (numbering Q j)))) =
      fun j ↦ F49.tauC Q.chi (moving F) (projectedOrder s j).val := by
    funext j
    exact label_moves hg s _ (orderEmbOfFin_mem _ _ _)
  unfold B7Sorted.det L
  simp only [Function.comp_apply]
  simp_rw [show ∀ j, label (g (s.val.orderEmbOfFin s.property.2 (numbering Q j))) =
    F49.tauC Q.chi (moving F) (projectedOrder s j).val from congrFun he]
  exact h

theorem degree (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    {s t : Tops Q} (ht : t.val = s.val.map g.toEmbedding) :
    orient t * LCTRO.osign g s.val =
      LTJ.sg ((Fintype.card Q.B : ℤ) - nJ Q F) * orient s := by
  have h := HXLTJAux.n_eq Q F
  have he : (Fintype.card Q.B : ℤ) - nJ Q F = (nJ' Q F : ℤ) := by omega
  rw [he,← HXLTJAux.negpow_eq_sg]
  exact B7Sorted.transport (numbering Q) L g s.property.2 t.property.2 ht
    (determinant_moves hg s)
set_option pp.fullNames true
end B7Det
end
end

section

noncomputable section
open F16 F18 LTJ Finset B7Sheets
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

namespace B7Sheets
variable {Q : CoxFactor} {E : Finset (Vt Q)}
local notation "Fac" => LCTRO.Fc (Vt Q) (Xc Q) (Fintype.card Q.B)

def mate (s t : LCTRO.Fc (Vt Q) (Xc Q) (Fintype.card Q.B)) : Prop :=
  labels s.val ≠ labels t.val ∧ ∃ z : Q.G, lifted z s.val ∧ lifted z t.val

theorem mate_symm {s t : Fac} (h : mate s t) : mate t s := by
  obtain ⟨hne,z,hs,ht⟩ := h
  exact ⟨Ne.symm hne,z,ht,hs⟩

def completions (E : Finset (Vt Q)) :=
  (gammaC Q.chi).filter (fun C ↦ labels E ⊆ C ∧ C.card = Fintype.card Q.B)

theorem completion {s : Fac} (hs : E ⊆ s.val) : labels s.val ∈ completions E :=
  mem_filter.mpr ⟨(on_sheet s.property.1).1,labels_mono hs,
    (labels_card s.property.1).trans s.property.2⟩

theorem other_cluster (hE : E ∈ Xc Q) (hk : E.card + 1 = Fintype.card Q.B)
    {s : Fac} (hs : E ⊆ s.val) :
    ∃! C, C ∈ completions E ∧ labels s.val ≠ C := by
  have hn : (completions E).card = 2 := by
    have h := F60.gamma_ridge2 Q.cs Q.chi (labels E) (on_sheet hE).1 (by rw [labels_card hE,hk])
    convert h using 2
    ext C
    simp only [completions,mem_filter]
  have hm := completion hs
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp hn
  rw [hpair] at hm ⊢
  simp only [mem_insert,mem_singleton] at hm ⊢
  rcases hm with he|he
  · rw [he]
    exact ⟨b,⟨Or.inr rfl,hab⟩,fun y hy ↦ hy.1.resolve_left (Ne.symm hy.2)⟩
  · rw [he]
    exact ⟨a,⟨Or.inl rfl,Ne.symm hab⟩,fun y hy ↦ hy.1.resolve_right (Ne.symm hy.2)⟩

theorem other_facet (hE : E ∈ Xc Q) (hk : E.card + 1 = Fintype.card Q.B)
    {s : Fac} (hs : E ⊆ s.val) :
    ∃! t : Fac, E ⊆ t.val ∧ mate s t := by
  obtain ⟨C,⟨hC,hne⟩,huniq⟩ := other_cluster hE hk hs
  obtain ⟨hbase,hEC,hcard⟩ := mem_filter.mp hC
  obtain ⟨z,hz⟩ := (on_sheet s.property.1).2
  obtain ⟨t,ht,he,htz⟩ := realize hbase z
  have hc : t.card = Fintype.card Q.B := by rw [← labels_card ht,he,hcard]
  have hsub : E ⊆ t := lifted_subset (lifted_mono hs hz) htz (by rw [he]; exact hEC)
  refine ⟨⟨t,ht,hc⟩,⟨hsub,fun h ↦ hne (h.trans he),z,hz,htz⟩,?_⟩
  rintro u ⟨hu,hne',w,hw,huw⟩
  have hwz := unique_sheet s.property.1 s.property.2 hw hz
  subst w
  have heq : labels u.val = labels t := (huniq _ ⟨completion hu,hne'⟩).trans he.symm
  exact Subtype.ext (Subset.antisymm (lifted_subset huw htz heq.le)
    (lifted_subset htz huw heq.ge))

theorem sum_paired {I : Type} (D : Finset I) (R : I → I → Prop)
    (f : I → ℚ) (sym : ∀ x y, R x y → R y x)
    (irr : ∀ x, ¬ R x x) (ex : ∀ x ∈ D, ∃! y, y ∈ D ∧ R x y)
    (opp : ∀ x ∈ D, ∀ y ∈ D, R x y → f x + f y = 0) :
    ∑ x ∈ D, f x = 0 := by
  let u := fun x hx ↦ (ex x hx).choose
  have hu (x) (hx : x ∈ D) : u x hx ∈ D ∧ R x (u x hx) := (ex x hx).choose_spec.1
  refine sum_involution u ?_ ?_ (fun x hx ↦ (hu x hx).1) ?_
  · exact fun x hx ↦ opp x hx _ (hu x hx).1 (hu x hx).2
  · intro x hx _ he
    have hr := (hu x hx).2
    rw [he] at hr
    exact irr x hr
  · intro x hx
    exact (ex (u x hx) (hu x hx).1).choose_eq_iff.mpr ⟨hx,sym x _ (hu x hx).2⟩

theorem cancel_pairs (hE : E ∈ Xc Q) (hk : E.card + 1 = Fintype.card Q.B)
    (f : Fac → ℚ) (off : ∀ s : Fac, ¬ E ⊆ s.val → f s = 0)
    (opp : ∀ s t : Fac, E ⊆ s.val → E ⊆ t.val → mate s t → f s + f t = 0) :
    ∑ s, f s = 0 := by
  classical
  let I := univ.filter (fun s : Fac ↦ E ⊆ s.val)
  have hi (s : Fac) : s ∈ I ↔ E ⊆ s.val := by simp [I]
  have he : ∑ s ∈ I, f s = ∑ s, f s := by
    apply sum_subset (subset_univ I)
    exact fun s _ hn ↦ off s (mt (hi s).mpr hn)
  rw [← he]
  refine sum_paired I mate f (fun _ _ ↦ mate_symm) (fun _ h ↦ h.1 rfl) ?_ ?_
  · intro s hs
    simp only [hi]
    exact other_facet hE hk ((hi s).mp hs)
  · exact fun s hs t ht ↦ opp s t ((hi s).mp hs) ((hi t).mp ht)

set_option pp.fullNames true
end B7Sheets
end
end

section

noncomputable section
open Finset
namespace B7Sorted

variable {B V : Type} [LinearOrder V] [Fintype B] [DecidableEq B] {n : ℕ}

theorem ordered_erase {C E : Finset V} (hc : C.card = n + 1) (he : E.card = n)
    (p : Fin (n + 1)) (hErase : C.erase (C.orderEmbOfFin hc p) = E) :
    p.removeNth (C.orderEmbOfFin hc : Fin (n + 1) → V) = (E.orderEmbOfFin he : Fin n → V) := by
  let f := C.orderEmbOfFin hc
  apply Finset.orderEmbOfFin_unique he
  · intro j
    rw [← hErase]
    exact Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne p j (f.injective h),
      Finset.orderEmbOfFin_mem C hc _⟩
  · exact f.strictMono.comp (Fin.strictMono_succAbove p)

theorem count_smaller (s : Finset V) (hs : s.card = n) (p : Fin n) :
    (s.filter (fun x ↦ x < s.orderEmbOfFin hs p)).card = p.val := by
  let f := s.orderEmbOfFin hs
  have h : s.filter (fun a ↦ a < f p) = (Finset.Iio p).map f.toEmbedding := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨ha, hp⟩
      obtain ⟨i, hi⟩ := (s.orderIsoOfFin hs).surjective ⟨a, ha⟩
      have hi' : f i = a := congrArg Subtype.val hi
      exact ⟨i, f.lt_iff_lt.mp (hi'.symm ▸ hp), hi'⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s hs i, f.strictMono hi⟩
  rw [h, Finset.card_map, Fin.card_Iio]

theorem front (e : B ≃ Fin (n+1)) (L : V → B → ℝ) {s E : Finset V}
    (hs : s.card = n+1) (he : E.card = n)
    {x : V} (hx : x ∈ s) (hErase : s.erase x = E) :
    Function.Injective (Fin.cons x (E.orderEmbOfFin he)) ∧
      ((SignType.sign (det e L (Fin.cons x (E.orderEmbOfFin he))) : ℤ) : ℚ) =
        LCTRO.bcoef s E * weight e L s hs := by
  let f := s.orderEmbOfFin hs
  let k := (s.orderIsoOfFin hs).toEquiv
  obtain ⟨p,hp⟩ := k.surjective ⟨x,hx⟩
  have hp' : f p = x := congrArg Subtype.val hp
  have htail : p.removeNth (⇑f) = (E.orderEmbOfFin he : Fin n → V) := by
    apply ordered_erase hs he p
    change s.erase (f p) = E
    rw [hp',hErase]
  have hlist : Fin.cons x (E.orderEmbOfFin he) = ⇑f ∘ p.cycleRange.symm := by
    rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm,htail,hp']
  have hinc : LCTRO.bcoef s E = (-1 : ℚ) ^ p.val := by
    have hsub : E ⊆ s := hErase ▸ erase_subset x s
    have hd : s \ E = {x} := by
      rw [← hErase]
      ext y
      by_cases h : y = x
      · simp [h,hx]
      · simp [h]
    rw [LCTRO.bcoef,ite_eq_left ⟨hsub,by omega⟩,hd,sum_singleton,← hp',count_smaller s hs]
  constructor
  · rw [hlist]
    exact f.injective.comp p.cycleRange.symm.injective
  · have hshift : det e L (⇑f ∘ p.cycleRange.symm) = (-1 : ℝ) ^ p.val * det e L f := by
      rw [reindex]
      simp [Fin.sign_cycleRange]
    rw [hlist,hshift,hinc,weight,sign_mul,sign_pow]
    simp only [f,sign_neg (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)),
      SignType.coe_mul,SignType.coe_pow,SignType.coe_neg_one,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one]

theorem incident (e : B ≃ Fin (n+1)) (L : V → B → ℝ) {s E : Finset V}
    (hs : s.card = n+1) (he : E.card = n) (hsub : E ⊆ s) :
    ∃ x ∈ s, x ∉ E ∧ s.erase x = E ∧
      Function.Injective (Fin.cons x (E.orderEmbOfFin he)) ∧
      ((SignType.sign (det e L (Fin.cons x (E.orderEmbOfFin he))) : ℤ) : ℚ) =
        LCTRO.bcoef s E * weight e L s hs := by
  obtain ⟨x,hx,hins⟩ := exists_eq_insert_iff.mpr ⟨hsub,by omega⟩
  have hm : x ∈ s := hins ▸ mem_insert_self _ _
  have hd : s.erase x = E := by simp [← hins,hx]
  exact ⟨x,hm,hx,hd,front e L hs he hm hd⟩

theorem opposite {a b : ℝ} (h : a*b < 0) :
    ((SignType.sign a : ℤ) : ℚ) + ((SignType.sign b : ℤ) : ℚ) = 0 := by
  rcases mul_neg_iff.mp h with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [sign_pos h,sign_neg h']
    norm_num
  · rw [sign_neg h,sign_pos h']
    norm_num
set_option pp.fullNames true
end B7Sorted
end
end

section

noncomputable section
open F16 F18 LTJ Finset B7Sheets
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

namespace B7Det
variable {Q : CoxFactor} {E : Finset (Vt Q)} {s t : Tops Q}

def numberingAt (Q : CoxFactor) {m : ℕ} (hm : Fintype.card Q.B = m) : Q.B ≃ Fin m :=
  hm ▸ numbering Q

theorem orient_at (s : Tops Q) {m : ℕ} (hm : Fintype.card Q.B = m) :
    orient s = B7Sorted.weight (numberingAt Q hm) L s.val (s.property.2.trans hm) := by
  subst m
  rfl

theorem common (hE : E ∈ Xc Q) (hk : E.card + 1 = Fintype.card Q.B)
    (hs : E ⊆ s.val) (ht : E ⊆ t.val) (hne : labels s.val ≠ labels t.val) :
    labels s.val ∩ labels t.val = labels E := by
  have h1 := (labels_card s.property.1).trans s.property.2
  have h2 := (labels_card t.property.1).trans t.property.2
  have h3 := labels_card hE
  have hlt : (labels s.val ∩ labels t.val).card < (labels s.val).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
    intro he
    exact hne (eq_of_subset_of_card_le (he ▸ inter_subset_right) (by omega))
  exact (eq_of_subset_of_card_le (subset_inter (labels_mono hs) (labels_mono ht))
    (by omega)).symm

theorem outside (hs : E ⊆ s.val) {x : Vt Q} (hx : x ∈ s.val) (hxE : x ∉ E) :
    label x ∉ labels E := by
  intro hm
  obtain ⟨v,hv,he⟩ := mem_image.mp hm
  have hvx : v = x := label_inj s.property.1 (hs hv) hx he
  exact hxE (hvx ▸ hv)

theorem negative {n : ℕ} (e : Q.B ≃ Fin (n+1))
    (hE : E ∈ Xc Q) (hc : E.card = n) (hk : E.card + 1 = Fintype.card Q.B)
    (hs : E ⊆ s.val) (ht : E ⊆ t.val) (hne : labels s.val ≠ labels t.val)
    {x y : Vt Q} (hx : x ∈ s.val) (hxE : x ∉ E) (hy : y ∈ t.val) (hyE : y ∉ E)
    (hi : Function.Injective (Fin.cons x (E.orderEmbOfFin hc))) :
    B7Sorted.det e L (Fin.cons x (E.orderEmbOfFin hc)) *
      B7Sorted.det e L (Fin.cons y (E.orderEmbOfFin hc)) < 0 := by
  let f : Fin (n+1) → Vt Q := Fin.cons x (E.orderEmbOfFin hc)
  let f' : Fin (n+1) → Vt Q := Fin.cons y (E.orderEmbOfFin hc)
  let τ : Q.B → (Q.B →₀ ℝ) := label ∘ f ∘ e
  have hcap := common hE hk hs ht hne
  have hfront : label x ∈ labels s.val \ labels t.val :=
    mem_sdiff.mpr ⟨label_mem hx,fun h ↦ outside hs hx hxE
      (hcap ▸ mem_inter.mpr ⟨label_mem hx,h⟩)⟩
  have hfront' : label y ∈ labels t.val \ labels s.val :=
    mem_sdiff.mpr ⟨label_mem hy,fun h ↦ outside ht hy hyE
      (hcap ▸ mem_inter.mpr ⟨h,label_mem hy⟩)⟩
  have hmem (i) : f i ∈ s.val := by
    cases i using Fin.cases with
    | zero => simpa [f] using hx
    | succ i => simpa only [f,Fin.cons_succ] using hs (orderEmbOfFin_mem E hc i)
  have hiτ : Function.Injective τ := by
    intro i j he
    exact e.injective (hi (label_inj s.property.1 (hmem (e i)) (hmem (e j)) he))
  have htail (j : Q.B) (hj : j ≠ e.symm 0) : ∃ i : Fin n, i.succ = e j :=
    Fin.exists_succ_eq_of_ne_zero (fun h ↦ hj (e.injective (by simpa using h)))
  have hrest (j : Q.B) (hj : j ≠ e.symm 0) : τ j ∈ labels s.val ∩ labels t.val := by
    obtain ⟨i,hi'⟩ := htail j hj
    rw [hcap]
    simpa only [τ,Function.comp_apply,← hi',f,Fin.cons_succ] using
      label_mem (orderEmbOfFin_mem E hc i)
  have hupdate : Function.update τ (e.symm 0) (label y) = label ∘ f' ∘ e := by
    funext j
    by_cases hj : j = e.symm 0
    · subst j
      simp [f']
    · obtain ⟨i,hi'⟩ := htail j hj
      simp only [Function.update_of_ne hj,τ,Function.comp_apply,← hi',f,f',Fin.cons_succ]
  have hrdg := (B7Rank.ridge Q.B Q.G Q.M Q.cs Q.chi _ _
    (on_sheet s.property.1).1 ((labels_card s.property.1).trans s.property.2)
    (on_sheet t.property.1).1 ((labels_card t.property.1).trans t.property.2)
    (by rw [hcap,labels_card hE,hk])).2
  have h := hrdg (e.symm 0) τ hiτ (by simpa [τ,f] using hfront) hrest _ hfront'
  rw [hupdate] at h
  exact h

theorem cancellation (hE : E ∈ Xc Q) (hk : E.card + 1 = Fintype.card Q.B)
    (hs : E ⊆ s.val) (ht : E ⊆ t.val) (hm : mate s t) :
    LCTRO.bcoef s.val E * orient s + LCTRO.bcoef t.val E * orient t = 0 := by
  let e := numberingAt Q hk.symm
  obtain ⟨x,hx,hxE,_,hi,h1⟩ :=
    B7Sorted.incident e L (s.property.2.trans hk.symm) rfl hs
  obtain ⟨y,hy,hyE,_,_,h2⟩ :=
    B7Sorted.incident e L (t.property.2.trans hk.symm) rfl ht
  rw [orient_at s hk.symm,orient_at t hk.symm,← h1,← h2]
  exact B7Sorted.opposite (negative e hE rfl hk hs ht hm.1 hx hxE hy hyE hi)

theorem by_rows {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)} {n : ℕ}
    (z : LCTRO.Fc V X n → ℚ) (h : ∀ E ∈ X, E.card + 1 = n →
      ∑ s, LCTRO.bcoef s.val E * z s = 0) : z ∈ LCTRO.Z V X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    change LCTRO.bd V X n z = 0
    funext E
    exact h E.val E.property.1 (congrArg Nat.succ E.property.2)

theorem cycle (Q : CoxFactor) :
    orient ∈ LCTRO.Z (Vt Q) (Xc Q) (Fintype.card Q.B) := by
  apply by_rows
  intro E hE hk
  apply cancel_pairs hE hk
  · intro s h
    rw [LCTRO.bcoef,ite_eq_right (fun h' ↦ h h'.1),zero_mul]
  · exact fun _ _ hs ht hm ↦ cancellation hE hk hs ht hm
set_option pp.fullNames true
end B7Det
end
end

section

noncomputable section
open F16 F18 LTJ Finset B7Sheets
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open F1 Module B7Det
open LFR2A1 (costar)
namespace B7Z
variable {Q : CoxFactor} {σ : Finset (Vt Q)}

abbrev D (Q : CoxFactor) := B7Marked.C (Xc Q) (Fintype.card Q.B)
abbrev idx (Q : CoxFactor) (σ : Finset (Vt Q)) :=
  B7Marked.Idx (Xc Q) (Fintype.card Q.B) σ

def weight (s : Tops Q) : ℤ :=
  (SignType.sign (B7Sorted.det (numbering Q) B7Det.L
    (s.val.orderEmbOfFin s.property.2)) : ℤ)

def ell (Q : CoxFactor) (σ : Finset (Vt Q)) : idx Q σ → Dual ℤ (D Q) :=
  B7Marked.ell weight σ

abbrev lattice (Q : CoxFactor) (σ : Finset (Vt Q)) :=
  B7Lattice.saturation (ell Q σ)

theorem cast (s : Tops Q) : (weight s : ℚ) = orient s := rfl

theorem unit (s : Tops Q) : weight s * weight s = 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul,Int.cast_one,cast,B7Det.unit]

theorem nonzero (s : Tops Q) : weight s ≠ 0 := by
  intro h
  simpa [h] using unit s

theorem complex (Q : CoxFactor) : IsComplex (Xc Q) := by
  have h : IsCM (Xc Q) := SHCM.unitProof_SHCM.{0,0}.2.1 _ _ (HXG1DAux.xc_shellable Q)
  exact h.1

theorem ones (Q : CoxFactor) : ∃ z : D Q, ∀ s : Tops Q, z.val s.val = weight s := by
  let x : LCTRO.Z (Vt Q) (Xc Q) (Fintype.card Q.B) := ⟨orient,B7Det.cycle Q⟩
  obtain ⟨z,hz⟩ := B7Integral.integral (complex Q) x (fun s ↦ ⟨weight s,cast s⟩)
  refine ⟨z,fun s ↦ Int.cast_injective (α := ℚ) ?_⟩
  rw [← B7Integral.apply_j z s,hz]
  rfl

theorem all_ones (Q : CoxFactor) :
    ∃ z : D Q, ∀ σ : Finset (Vt Q), ∀ i, ell Q σ i z = 1 := by
  obtain ⟨z,hz⟩ := ones Q
  refine ⟨z,fun σ i ↦ ?_⟩
  rw [ell,B7Marked.ell_apply,hz,unit]

theorem no_higher (Q : CoxFactor)
    (z : B3Deletion.supported (Xc Q) (((Fintype.card Q.B : ℤ)-1)+1)) :
    z.val = 0 := by
  have hd : dim (Xc Q) ≤ (Fintype.card Q.B : ℤ) - 1 := by
    have he := HXG1DAux.xc_dim Q
    omega
  exact B7Pair.no_higher hd z

theorem vanishes (hs : σ.Nonempty → SHL.Shellable (costar (Xc Q) σ) ∧
    dim (costar (Xc Q) σ) = dim (Xc Q)) :
    B7Pair.LowZero (costar (Xc Q) σ) ((Fintype.card Q.B : ℤ)-1) := by
  by_cases hσ : σ.Nonempty
  · obtain ⟨hsh,hd⟩ := hs hσ
    have hcm : IsCM (costar (Xc Q) σ) := SHCM.unitProof_SHCM.{0,0}.2.1 _ _ hsh
    refine Or.inr ⟨hcm.1,?_⟩
    apply HXG1DAux.homology_ne_dim _ hcm
    have h := HXG1DAux.xc_dim Q
    omega
  · left
    rw [not_nonempty_iff_eq_empty.mp hσ]
    ext
    simp [costar]

set_option pp.fullNames true
end B7Z
end
end

section

noncomputable section
open Module
open scoped TensorProduct
namespace B7Lattice
variable {L : Type} [AddCommGroup L] [Module ℤ L] {I : Type}
  (e : I → Dual ℤ L)

def extendSpan : (ℝ ⊗[ℤ] saturation e) →ₗ[ℝ] Dual ℝ (ℝ ⊗[ℤ] L) :=
  ((realDual L).comp (saturation e).subtype).liftBaseChange ℝ

theorem extendSpan_tmul (a : ℝ) (v : saturation e) :
    extendSpan e (a ⊗ₜ[ℤ] v) = a • realDual L v.val := rfl

theorem span_range : LinearMap.range (extendSpan e) = spanReal e := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a v =>
      rw [extendSpan_tmul]
      exact (spanReal e).smul_mem _ v.property
    | add x y hx hy => rw [map_add]; exact (spanReal e).add_mem hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨(1 : ℝ) ⊗ₜ[ℤ] (⟨e i,generators e i⟩ : saturation e),
      (extendSpan_tmul e _ _).trans (one_smul _ _)⟩

variable [Free ℤ L] [Module.Finite ℤ L]

theorem inj : Function.Injective (extendSpan e) := by
  have : Module.Finite ℤ (saturation e) :=
    Module.Finite.of_injective _ (saturation e).subtype_injective
  have : Free ℤ (saturation e) := Module.free_of_finite_type_torsion_free' ..
  let b := Free.chooseBasis ℤ (saturation e)
  let b' := b.baseChange ℝ
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply b'.repr.injective
  ext i
  obtain ⟨x,hx⟩ := onto e (b.coord i)
  let ev := Dual.eval ℝ (ℝ ⊗[ℤ] L) ((1:ℝ) ⊗ₜ[ℤ] x)
  have he : ev.comp (extendSpan e) = b'.coord i := by
    apply b'.ext
    intro k
    have h : (b k).val x = b.coord i (b k) := LinearMap.congr_fun hx (b k)
    rw [LinearMap.comp_apply,show b' k = (1:ℝ) ⊗ₜ[ℤ] b k from b.baseChange_apply ℝ k,
      extendSpan_tmul,one_smul]
    change (b k).val.baseChange ℝ ((1:ℝ) ⊗ₜ[ℤ] x) = _
    rw [Dual.baseChange_apply_tmul,h]
    simp [b',Module.Basis.coord_apply,Module.Basis.baseChange_repr_tmul,zsmul_eq_mul]
  rw [map_zero]
  exact (show b'.coord i z = 0 by rw [← he,LinearMap.comp_apply,hz,map_zero])

theorem rank : finrank ℤ (saturation e) = finrank ℝ (spanReal e) := by
  have : Module.Finite ℤ (saturation e) :=
    Module.Finite.of_injective _ (saturation e).subtype_injective
  have : Free ℤ (saturation e) := Module.free_of_finite_type_torsion_free' ..
  rw [← span_range,LinearMap.finrank_range_of_inj (inj e),Module.finrank_baseChange]

theorem affine [Nonempty I] (x : L) (hx : ∀ i, e i x = 1) :
    finrank ℤ (saturation e) = finrank ℝ (vectorSpan ℝ
      (convexHull ℝ (Set.range (fun i ↦ realDual L (e i))))) + 1 := by
  let S := Set.range (fun i ↦ realDual L (e i))
  have hs : Submodule.span ℝ (convexHull ℝ S) = spanReal e :=
    le_antisymm (Submodule.span_le.mpr
      (convexHull_min (Submodule.subset_span (R := ℝ)) (spanReal e).convex))
      (Submodule.span_mono (subset_convexHull ℝ S))
  rw [rank,← hs]
  let ev := Dual.eval ℝ (ℝ ⊗[ℤ] L) ((1:ℝ) ⊗ₜ[ℤ] x)
  apply B7Cyclic.level_one_dimension ((Set.range_nonempty _).mono (subset_convexHull ℝ S)) ev
  intro y hy
  refine convexHull_min ?_ (convex_hyperplane ev.isLinear 1) hy
  rintro _ ⟨i,rfl⟩
  change (e i).baseChange ℝ ((1:ℝ) ⊗ₜ[ℤ] x) = 1
  simp [Dual.baseChange_apply_tmul,hx]

set_option pp.fullNames true
end B7Lattice
end
end

section

noncomputable section
open F16 F18 LTJ Finset B7Sheets
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open Module B7Relative
namespace B7Z
variable {Q : CoxFactor} {σ : Finset (Vt Q)} {g : Equiv.Perm (Vt Q)}

theorem incident (hσ : σ ∈ Xc Q) : Nonempty (idx Q σ) := by
  obtain ⟨s,hs,hu,hc⟩ := (pure_of_shelling (HXG1DAux.xc_shellable Q)).2 _ hσ
  have hd := HXG1DAux.xc_dim Q
  unfold F1.dim at hd
  exact ⟨⟨⟨s,hs,by omega⟩,hu⟩⟩

theorem affine (hσ : σ ∈ Xc Q) :
    finrank ℤ (lattice Q σ) = finrank ℝ (vectorSpan ℝ
      (convexHull ℝ (Set.range (fun i ↦ B7Lattice.realDual (D Q) (ell Q σ i))))) + 1 := by
  have : Free ℤ (D Q) := B7Marked.free _ _
  have : Module.Finite ℤ (D Q) := Module.Finite.of_injective _ (D Q).subtype_injective
  have : Nonempty (idx Q σ) := incident hσ
  obtain ⟨z,hz⟩ := all_ones Q
  exact B7Lattice.affine (ell Q σ) z (hz σ)

theorem belongs {V : Type} {A : Finset (Finset V)} {x : V} :
    x ∈ LCTRO.U A ↔ ∃ s ∈ A, x ∈ s := by
  classical
  exact mem_biUnion

theorem stable (hσ : σ ∈ Xc Q) (hs : σ.map g.toEmbedding = σ) :
    σ.image (LCTRO.orbit g) ∈ LCTRO.K (Xc Q) g ∧ LCTRO.U (σ.image (LCTRO.orbit g)) = σ := by
  have ho {x : Vt Q} (hx : x ∈ σ) : LCTRO.orbit g x ⊆ σ := by
    intro y hy
    obtain ⟨k,rfl⟩ := (HXLTJAux.mem_orbit.mp hy).exists_nat_pow_eq
    clear hy
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      have hm : g ((g ^ k) x) ∈ σ.map g.toEmbedding := mem_map.mpr ⟨_,ih,rfl⟩
      rw [hs] at hm
      exact hm
  have he : LCTRO.U (σ.image (LCTRO.orbit g)) = σ := by
    ext x
    constructor
    · intro hx
      obtain ⟨O,hO,hx⟩ := belongs.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hO
      exact ho hy hx
    · intro hx
      exact belongs.mpr ⟨_,mem_image_of_mem _ hx,
        HXLTJAux.mem_orbit.mpr Equiv.Perm.SameCycle.rfl⟩
  refine ⟨HXLTJAux.mem_KT.mpr ⟨?_,by rw [he]; exact hσ⟩,he⟩
  intro O hO
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hO
  exact HXLTJAux.mem_atomsT.mpr ⟨⟨x,rfl⟩,HXLTJAux.xc_isCx Q _ hσ _ (ho hx)⟩

theorem unique_mark (hσ : σ ∈ Xc Q) (hs : σ.map g.toEmbedding = σ) :
    ∃! A, A ∈ LCTRO.K (Xc Q) g ∧ LCTRO.U A = σ := by
  obtain ⟨ha,he⟩ := stable hσ hs
  refine ⟨_,⟨ha,he⟩,fun B hb ↦ ?_⟩
  exact Finset.Subset.antisymm ((union_reflects hb.1 ha).mp (le_of_eq (hb.2.trans he.symm)))
    ((union_reflects ha hb.1).mp (le_of_eq (he.trans hb.2.symm)))

set_option pp.fullNames true
end B7Z
end
end

section

noncomputable section
open Module B7Marked B7Move B7Tate LCTRO Finset
open scoped TensorProduct
namespace B7Binary
variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}
  {n : ℕ} {σ τ : Finset V} {g : Equiv.Perm V}
  (t : Fc V X n → ℤ)

abbrev M (t : Fc V X n → ℤ) (σ : Finset V) := Dual ℤ (B7Lattice.saturation (ell t σ))

variable {π : Equiv.Perm (Idx X n σ)} {ρ : Equiv.Perm (Idx X n τ)}
  {u : End ℤ (M t σ)} {v : End ℤ (M t τ)}
  (hu : ∀ a i, read t σ (u a) (π i) = read t σ a i)
  (hv : ∀ a i, read t τ (v a) (ρ i) = read t τ a i)
  (hπ : ∀ i, (π i).val.val = i.val.val.map g.toEmbedding)
  (hρ : ∀ i, (ρ i).val.val = i.val.val.map g.toEmbedding)

include hu in
theorem period {r : ℕ} (hp : π ^ r = 1) : u ^ r = 1 := by
  apply LinearMap.ext
  intro a
  apply detect
  intro i
  have h (k : ℕ) : read t σ ((u ^ k) a) ((π ^ k) i) = read t σ a i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',End.mul_apply,pow_succ',Equiv.Perm.mul_apply,hu,ih]
  have hr := h r
  rw [hp,Equiv.Perm.one_apply] at hr
  exact hr

include hπ in
theorem facet_sq (hg : g^2 = 1) : π^2 = 1 := by
  ext i : 1
  apply Subtype.ext
  apply Subtype.ext
  have h (r : ℕ) : (((π ^ r) i).val.val) = i.val.val.map (g ^ r).toEmbedding := by
    induction r with
    | zero => rw [pow_zero,pow_zero,Equiv.Perm.one_apply,B7Relative.map_one]
    | succ r ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,hπ,ih,map_map,pow_succ']
      rfl
  rw [h,hg,B7Relative.map_one,Equiv.Perm.one_apply]

def restrictTo (h : σ ⊆ τ) : Idx X n τ → Idx X n σ :=
  fun i ↦ ⟨i.val,h.trans i.property⟩

include hu hv hπ hρ in
theorem natural (h : σ ⊆ τ) (a : M t σ) :
    B7Lattice.restrict (decreasing t h) (u a) =
      v (B7Lattice.restrict (decreasing t h) a) := by
  apply detect
  intro j
  obtain ⟨i,rfl⟩ := ρ.surjective j
  have he : restrictTo h (ρ i) = π (restrictTo h i) :=
    Subtype.ext (Subtype.ext ((hρ i).trans (hπ (restrictTo h i)).symm))
  rw [hv]
  change read t σ (u a) (restrictTo h (ρ i)) = read t σ a (restrictTo h i)
  rw [he,hu]

def reduction (hu : ∀ a i, read t σ (u a) (π i) = read t σ a i)
    (hπ : ∀ i, (π i).val.val = i.val.val.map g.toEmbedding)
    (hg : g^2 = 1) : Action (k ⊗[ℤ] M t σ) where
  g := u.baseChange k
  inv := by
    have hp : (u.baseChange k)^2 = 1 := by
      rw [← LinearMap.baseChange_pow,period t hu (facet_sq hπ hg),LinearMap.baseChange_one]
    rw [pow_two] at hp
    exact fun x ↦ LinearMap.congr_fun hp x

theorem respects (hg : g^2 = 1) (h : σ ⊆ τ) :
    B7Tate.respects (reduction t hu hπ hg) (reduction t hv hρ hg)
      ((B7Lattice.restrict (decreasing t h)).baseChange k) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x =>
    simp only [reduction,LinearMap.baseChange_tmul,natural t hu hv hπ hρ h]

def arrow (hg : g^2 = 1) (h : σ ⊆ τ) :
    Value (reduction t hu hπ hg) →ₗ[k] Value (reduction t hv hρ hg) :=
  B7Tate.map (respects t hu hv hπ hρ hg h)

theorem arrow_cls (hg : g^2 = 1) (h : σ ⊆ τ)
    (x : LinearMap.ker (norm (reduction t hu hπ hg))) :
    arrow t hu hv hπ hρ hg h (cls _ x) =
      cls _ (onFixed (respects t hu hv hπ hρ hg h) x) := rfl

set_option pp.fullNames true
end B7Binary
end
end

section

open F1 F16 F18 LTJ Finset Module B7Relative
open LFR2A1 (costar)
open scoped TensorProduct
noncomputable section
namespace B7Parking

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem every_face (Q : CoxFactor) (F : Refl) (w : Q.G)
    {Θ : Finset (AtomOf (CPFVtx Q.B))} (hΘ : Θ ∈ Kfw Q.cs Q.chi F w) :
    ∃ (g : Equiv.Perm (Vt Q)) (A : Finset (Finset (Vt Q))),
      (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧ A ∈ LCTRO.K (Xc Q) g ∧
      A.map (HXLTJAux.psi0 Q) = Θ := by
  obtain ⟨g,hg⟩ := HXLTJAux.exists_g Q F w
  rw [HXLTJAux.kfw_eq_map Q F w g hg, mem_map] at hΘ
  obtain ⟨A,hA,he⟩ := hΘ
  exact ⟨g,A,hg,hA,he⟩

def FullCostar (Q : CoxFactor) (σ : Finset (Vt Q)) : Prop :=
  σ.Nonempty → SHL.Shellable (costar (Xc Q) σ) ∧ dim (costar (Xc Q) σ) = dim (Xc Q)

theorem costar_vanish {Q : CoxFactor} {σ : Finset (Vt Q)} (hs : FullCostar Q σ) :
    Concentrated (costar (Xc Q) σ) (Fintype.card Q.B) := by
  intro k hk
  by_cases hσ : σ.Nonempty
  · obtain ⟨hsh,hd⟩ := hs hσ
    have hcm : IsCM (costar (Xc Q) σ) := SHCM.unitProof_SHCM.{0,0}.2.1 _ _ hsh
    apply HXG1DAux.hq_of_hz
    apply HXG1DAux.homology_ne_dim _ hcm
    have h := HXG1DAux.xc_dim Q
    omega
  · have he : costar (Xc Q) σ = ∅ := by
      rw [not_nonempty_iff_eq_empty.mp hσ]
      ext
      simp [costar]
    rw [he]
    have : IsEmpty (LCTRO.Fc (Vt Q) ∅ k) := ⟨fun s ↦ notMem_empty _ s.property.1⟩
    unfold LCTRO.H
    infer_instance

theorem involution_rank (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w * w = 1) :
    (Kfw Q.cs Q.chi F w).sup card = nJ Q F := by
  have h := (COR153.unitProof_C153.2.2 Q w hw).2.2
  apply Int.ofNat_inj.mp
  simp only [F1.dim, sub_add_cancel] at h
  cases F
  · rw [h.1]
    unfold nJ
    congr 2
    ext i
    simp only [mem_filter,mem_univ,true_and]
    simp only [InJ]
  · rw [h.2]
    unfold nJ
    congr 2
    ext i
    simp only [mem_filter,mem_univ,true_and]
    simp only [InJ]

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def Pairing (Q : CoxFactor) (F : Refl) (g : Equiv.Perm (Vt Q))
    (A : Finset (Finset (Vt Q))) (f : End ℚ M) : Prop :=
  ∀ (u : (k : ℕ) → End ℚ (LCTRO.H (Vt Q) (Xc Q) k))
    (v : (k : ℕ) → End ℚ (LCTRO.H (Vt Q) (costar (Xc Q) (LCTRO.U A)) k)),
    LTJ.Induced Q g u → Induces (costar (Xc Q) (LCTRO.U A)) g v →
    Nonempty (SignedPairing (v (Fintype.card Q.B)) (u (Fintype.card Q.B)) f
      (LTJ.sg ((Fintype.card Q.B : ℤ) - nJ Q F)))

variable {Q : CoxFactor} {F : Refl} {w : Q.G} {g : Equiv.Perm (Vt Q)}
  {A : Finset (Finset (Vt Q))} {f : End ℚ M} {r : ℕ}
  (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hA : A ∈ LCTRO.K (Xc Q) g) (hc : FullCostar Q (LCTRO.U A)) (hp : Pairing Q F g A f)

include hg hA hc hp in
theorem data : Nonempty (LocalData (Xc Q) g A f (Fintype.card Q.B) (nJ Q F)) := by
  have hX := HXLTJAux.xc_isCx Q
  have hm := HXLTJAux.xc_map Q F w g hg
  obtain ⟨u,hu⟩ := (LCTRO.unitProof_TRO (Vt Q) (Xc Q) g hX hm).1
  obtain ⟨v,hv⟩ := (LCTRO.unitProof_TRO (Vt Q) _ g (costar_closed hX (LCTRO.U A))
    (costar_stable hA hm)).1
  obtain ⟨p⟩ := hp u v hu hv
  exact ⟨⟨hX,hm,hA,u,v,hu,hv,(show LTJ.G1 from G1D.unitProof_G1D) Q,costar_vanish hc,p⟩⟩

variable [FiniteDimensional ℚ M]

include hg hA hc hp in
theorem marked_trace (hr : 0 < r) (hf : f ^ r = 1) :
    LinearMap.trace ℚ M f = (-1 : ℚ) ^ ((((Kfw Q.cs Q.chi F w).sup card : ℕ) : ℤ) - nJ Q F) *
      (delta (Kfw Q.cs Q.chi F w) (A.map (HXLTJAux.psi0 Q)) : ℚ) := by
  obtain ⟨P⟩ := data hg hA hc hp
  exact integral_trace P hr hf (HXLTJAux.psi0 Q) (HXLTJAux.kfw_eq_map Q F w g hg)
    (ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w)

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {u : End ℝ W} (B : B7Cyclic.Mark W) (E : ℝ ⊗[ℚ] M ≃ₗ[ℝ] W)
  (hE : u = E.conjRingEquiv (f.baseChange ℝ)) (hs : Set.MapsTo u B.carrier B.carrier)

include hg hA hc hp E hE hs

theorem formula (hr : 0 < r) (hf : f ^ r = 1) :
    (delta (Kfw Q.cs Q.chi F w) (A.map (HXLTJAux.psi0 Q)) : ℚ) =
    (-1 : ℚ) ^ ((((Kfw Q.cs Q.chi F w).sup card : ℕ) : ℤ) - nJ Q F) *
      B7Cyclic.recover r (B.q u) :=
  B.trace_formula E hE hr hf hs (marked_trace hg hA hc hp hr hf)

theorem two_power (k : ℕ) (hf : f ^ (2 ^ (k + 1)) = 1) :
    (delta (Kfw Q.cs Q.chi F w) (A.map (HXLTJAux.psi0 Q)) : ℚ) =
    (-1 : ℚ) ^ ((((Kfw Q.cs Q.chi F w).sup card : ℕ) : ℤ) - nJ Q F) *
      (2 * (B.q u 1 : ℚ) - (B.q u 2 : ℚ)) :=
  B.two_power E hE k hf hs (marked_trace hg hA hc hp (pow_pos (by decide) _) hf)

theorem involution (hw : w * w = 1) (hf : f ^ 2 = 1) :
    (delta (Kfw Q.cs Q.chi F w) (A.map (HXLTJAux.psi0 Q)) : ℚ) =
      2 * (finrank ℝ (vectorSpan ℝ (B.slice u)) : ℚ) -
      (finrank ℝ (vectorSpan ℝ B.carrier) : ℚ) + 1 :=
  B.involution E hE hf hs (marked_trace hg hA hc hp (by decide) hf) (involution_rank Q F w hw)

end B7Parking

end
end

section

open F1 F16 F18 LTJ Finset Module FUSS B7Relative
open LFR2A1 (costar)
open P1OF (cpfL pf gammaP)
noncomputable section
namespace B7Parking

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Transfer
variable {V J : Type} [LinearOrder V] [LinearOrder J]
  (X : Finset (Finset V)) (e : V ↪ J)

theorem costar_map (σ : Finset V) :
    costar (X.image (Finset.map e)) (σ.map e) = (costar X σ).image (Finset.map e) := by
  ext S
  constructor
  · intro h
    obtain ⟨hS,hn⟩ := mem_filter.mp h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨hT,fun hc ↦ hn (map_subset_map.mpr hc)⟩,rfl⟩
  · intro h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨hX,hn⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_image_of_mem _ hX,fun hc ↦ hn (map_subset_map.mp hc)⟩

omit [LinearOrder V] in
theorem dim_map : dim (X.image (Finset.map e)) = dim X := by
  unfold dim
  rw [sup_image]
  have he : Finset.card ∘ Finset.map e = Finset.card := by funext s; simp
  rw [he]

theorem shelling_pullback {Y : Finset (Finset J)} (he : X.image (Finset.map e) = Y)
    (hy : ∀ τ ∈ Y, τ.Nonempty → SHL.Shellable (costar Y τ) ∧ dim (costar Y τ) = dim Y)
    (σ : Finset V) (hσ : σ ∈ X) (hne : σ.Nonempty) :
    SHL.Shellable (costar X σ) ∧ dim (costar X σ) = dim X := by
  subst Y
  obtain ⟨hs,hd⟩ := hy (σ.map e) (mem_image_of_mem _ hσ) hne.map
  rw [costar_map] at hs hd
  rw [dim_map,dim_map] at hd
  exact ⟨(HXSHCMAux.shellable_map_iff _ _).mp hs,hd⟩

end Transfer

def addColour (B : Type) : CPFVtx B ↪ FussVtx B where
  toFun v := ⟨v.root,1,v.pt⟩
  inj' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have ha : a = b := congrArg FussVtx.root he
    have hx : x = y := congrArg FussVtx.pt he
    cases ha
    cases hx
    rfl

open Classical in
theorem labels_one (Q : CoxFactor) :
    gammaP Q.chi 1 = (gammaC Q.chi).image (fun f ↦ f.image fun a ↦ (a,1)) := by
  have hs : gammaC (P1F1.swapC Q.chi) = gammaC Q.chi := HXP1CAux.gamma_swap Q.cs Q.chi
  rw [P1F1.gammaP_eq_gammaM_swap, HXII2Aux.gamma_one, hs]

open Classical in
theorem sheet_one (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (w : Q.G) :
    pf Q.chi (f.image fun a ↦ (a,1)) w =
      (f.image (fun a ↦ (⟨a,CoxeterSystem.geometricRepresentation Q.cs
        (w * Q.chi.prod false) (xv Q.chi a)⟩ : CPFVtx Q.B))).map (addColour Q.B) := by
  simp only [pf, map_eq_image, image_image]
  apply image_congr
  intro a _
  exact congrArg (fun x ↦ (⟨a,1,x⟩ : FussVtx Q.B)) (HXII2Aux.lam_pt Q.cs Q.chi w a)

theorem cpf_lift (Q : CoxFactor) :
    (cpf Q.cs Q.chi).image (Finset.map (addColour Q.B)) = cpfL Q.cs Q.chi 1 := by
  classical
  ext S
  unfold cpfL cpf
  rw [labels_one]
  simp only [mem_image,mem_product,mem_univ,and_true,Prod.exists]
  constructor
  · rintro ⟨_,⟨f,w,hf,rfl⟩,rfl⟩
    refine ⟨_, w * (Q.chi.prod false)⁻¹, ⟨f,hf,rfl⟩, ?_⟩
    rw [sheet_one, inv_mul_cancel_right]
  · rintro ⟨_,w,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨_,⟨f,w * Q.chi.prod false,hf,rfl⟩,(sheet_one Q f w).symm⟩

theorem full_costar_of_paper (Q : CoxFactor)
    (hp : ∀ τ ∈ cpfL Q.cs Q.chi 1, τ.Nonempty →
      SHL.Shellable (costar (cpfL Q.cs Q.chi 1) τ) ∧
      dim (costar (cpfL Q.cs Q.chi 1) τ) = dim (cpfL Q.cs Q.chi 1))
    (σ : Finset (Vt Q)) (hσ : σ ∈ Xc Q) : FullCostar Q σ :=
  shelling_pullback _ _ (HXG1DAux.xc_image Q)
    (shelling_pullback _ _ (cpf_lift Q) hp) σ hσ

end B7Parking
end
end

section

open F1 F16 F18 LTJ Finset Module FUSS B7Relative
open LFR2A1 (costar)
open P1OF (cpfL pf gammaP)
noncomputable section
namespace B7Parking

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem full_costar (Q : CoxFactor) (σ : Finset (Vt Q)) (hσ : σ ∈ Xc Q) :
    FullCostar Q σ := by
  refine full_costar_of_paper Q ?_ σ hσ
  intro τ hτ hn
  exact (P1T73NP.unitProof_P1T73NP Q.B Q.G Q.M Q.cs Q.chi 1 le_rfl τ hτ hn).2.2.2

theorem orbit_costar {Q : CoxFactor} {g : Equiv.Perm (Vt Q)}
    {A : Finset (Finset (Vt Q))} (hA : A ∈ LCTRO.K (Xc Q) g) :
    FullCostar Q (LCTRO.U A) :=
  full_costar Q _ (HXLTJAux.mem_KT.mp hA).2

theorem trace_of_pairing {Q : CoxFactor} {F : Refl} {w : Q.G} {g : Equiv.Perm (Vt Q)}
    {A : Finset (Finset (Vt Q))} {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] {f : End ℚ M} {r : ℕ}
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (hA : A ∈ LCTRO.K (Xc Q) g) (hp : Pairing Q F g A f) (hr : 0 < r) (hf : f ^ r = 1) :
    LinearMap.trace ℚ M f = (-1 : ℚ) ^ ((((Kfw Q.cs Q.chi F w).sup card : ℕ) : ℤ) - nJ Q F) *
      (delta (Kfw Q.cs Q.chi F w) (A.map (HXLTJAux.psi0 Q)) : ℚ) :=
  marked_trace hg hA (orbit_costar hA) hp hr hf

end B7Parking
end
end

section

open F1 F16 F18 LTJ Finset Module B7Relative
open LFR2A1 (costar)
noncomputable section
namespace B7Parking

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem delta_facet {J : Type} [LinearOrder J] {Y : Finset (Finset J)} {Φ : Finset J}
    (hs : SHL.Shellable Y) (hΦ : Φ ∈ Y) (ht : Φ.card = Y.sup card) :
    delta Y Φ = 1 := by
  have he : (Y.filter fun C ↦ Φ ⊆ C) = {Φ} := by
    ext C
    rw [mem_filter, mem_singleton]
    exact ⟨fun h ↦ (eq_of_subset_of_card_le h.2 (by rw [ht]; exact le_sup h.1)).symm, by
      rintro rfl
      exact ⟨hΦ,Subset.rfl⟩⟩
  have h := cofaces_integral hs hΦ
  rw [he, sum_singleton, ht, pow_succ, mul_neg_one] at h
  have hq : (delta Y Φ : ℚ) = 1 :=
    mul_left_cancel₀ (by simp : -((-1 : ℚ) ^ Y.sup card) ≠ 0) (h.symm.trans (mul_one _).symm)
  exact_mod_cast hq

variable {Q : CoxFactor} {F : Refl} {w : Q.G} {g : Equiv.Perm (Vt Q)}
  {A : Finset (Finset (Vt Q))}

abbrev Incident (Q : CoxFactor) (A : Finset (Finset (Vt Q))) :=
  {s : LCTRO.Fc (Vt Q) (Xc Q) (Fintype.card Q.B) // LCTRO.U A ⊆ s.val}

theorem exists_incident (hA : A ∈ LCTRO.K (Xc Q) g) : Nonempty (Incident Q A) := by
  obtain ⟨s,hs,hu,hc⟩ := (pure_of_shelling (HXG1DAux.xc_shellable Q)).2 _
    (HXLTJAux.mem_KT.mp hA).2
  have hd := HXG1DAux.xc_dim Q
  unfold dim at hd
  exact ⟨⟨⟨s,hs,by omega⟩,hu⟩⟩

variable (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hA : A ∈ LCTRO.K (Xc Q) g)

def facet_action (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (hA : A ∈ LCTRO.K (Xc Q) g) : Equiv.Perm (Incident Q A) := by
  let p : Incident Q A → Incident Q A := fun s ↦
    ⟨⟨s.val.val.map g.toEmbedding,HXLTJAux.xc_map Q F w g hg _ s.val.property.1,
      (card_map _).trans s.val.property.2⟩, by
      have h := map_subset_map (f := g.toEmbedding) |>.mpr s.property
      rw [union_stable hA] at h
      exact h⟩
  have hi : Function.Injective p := by
    intro s t h
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.map_injective g.toEmbedding (congrArg (fun u : Incident Q A ↦ u.val.val) h)
  exact Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)

theorem facet_action_apply (s : Incident Q A) :
    (facet_action hg hA s).val.val = s.val.val.map g.toEmbedding := rfl

theorem facet_period {r : ℕ} (hp : g ^ r = 1) : (facet_action hg hA) ^ r = 1 := by
  ext s : 1
  apply Subtype.ext
  apply Subtype.ext
  have h (k : ℕ) : (((facet_action hg hA) ^ k) s).val.val =
      s.val.val.map (g ^ k).toEmbedding := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Equiv.Perm.one_apply, B7Relative.map_one]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, facet_action_apply, ih, map_map, pow_succ']
      rfl
  rw [h,hp,B7Relative.map_one,Equiv.Perm.one_apply]

include hg in
theorem involution_period (hw : w * w = 1) : g ^ 2 = 1 := by
  ext v : 1
  apply Subtype.ext
  rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hg, hg]
  unfold Tmap
  rw [F52.Shared.fx_act Q F w v.property, ← F52.Shared.act_mul, hw, F52.Shared.act_one,
    F52.Shared.fx_fx Q F v.property]

end B7Parking
end
end

section

noncomputable section
open F16 F18 LTJ Finset Module B7Parking B7Z
open scoped TensorProduct
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500

namespace B7Object
variable {Q : CoxFactor} {F : Refl} {w : Q.G} {g : Equiv.Perm (Vt Q)}
  {A : Finset (Finset (Vt Q))}
  (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hA : A ∈ LCTRO.K (Xc Q) g)
  (hw : w*w = 1)

abbrev M (Q : CoxFactor) (A : Finset (Finset (Vt Q))) :=
  Dual ℤ (lattice Q (LCTRO.U A))

abbrev Δ (Q : CoxFactor) (F : Refl) (w : Q.G) (A : Finset (Finset (Vt Q))) :=
  B7Relative.delta (Kfw Q.cs Q.chi F w) (A.map (HXLTJAux.psi0 Q))

structure Model (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (hA : A ∈ LCTRO.K (Xc Q) g) where
  op : End ℤ (M Q A)
  reads : ∀ x i, B7Move.read weight (LCTRO.U A) (op x) (facet_action hg hA i) =
    B7Move.read weight (LCTRO.U A) x i

def bin (hw : w*w = 1) (P : Model hg hA) :
    B7Tate.Action (B7Tate.k ⊗[ℤ] M Q A) :=
  B7Binary.reduction weight P.reads (facet_action_apply hg hA) (involution_period hg hw)

theorem unique (P R : Model hg hA) : P.op = R.op := by
  apply LinearMap.ext
  intro x
  apply B7Move.detect
  intro j
  obtain ⟨i,rfl⟩ := (facet_action hg hA).surjective j
  rw [P.reads,R.reads]

include hg hA in
theorem exists_model :
    ∃ (P : Model hg hA) (c : End ℤ (D Q)), B7Move.Signed g c ∧
      ∀ x, B7Lattice.quotient (ell Q (LCTRO.U A)) (c x) =
        (Int.negOnePow ((Fintype.card Q.B:ℤ)-nJ Q F) : ℤ) •
          P.op (B7Lattice.quotient (ell Q (LCTRO.U A)) x) := by
  obtain ⟨c,hc⟩ := B7Move.signed (Fintype.card Q.B) (complex Q) (HXLTJAux.xc_isCx Q)
    (HXLTJAux.xc_map Q F w g hg)
  have hv := vanishes (B7Parking.orbit_costar hA)
  obtain ⟨d,u,hdu,hu,hd⟩ := B7Move.relative (@weight Q) nonzero hv hc
    (π := facet_action hg hA) (facet_action_apply hg hA)
    (δ := (Int.negOnePow ((Fintype.card Q.B:ℤ)-nJ Q F) : ℤ))
    (fun i ↦ B7Det.degree hg (facet_action_apply hg hA i)) (B7Block.eps_sq _)
  refine ⟨⟨u,hu⟩,c,hc,fun x ↦ ?_⟩
  have h := hd (B7Pair.project (Xc Q) (LFR2A1.costar (Xc Q) (LCTRO.U A)) _ x)
  rw [hdu,B7Marked.iso_apply,B7Marked.iso_apply] at h
  exact h

def invol (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) (hw : w*w = 1) :
    LLLATL.SimplicialInvolution (Xc Q) where
  perm := g
  preserves := HXLTJAux.xc_map Q F w g hg
  twice := by
    intro v
    have h := involution_period hg hw
    rw [pow_two] at h
    exact DFunLike.congr_fun h v

include hw in
theorem permutation (P : Model hg hA) :
    B7Block.Permutes P.op (Δ Q F w A)
      ((finrank ℤ (M Q A) - Δ Q F w A)/2) := by
  obtain ⟨P',c,hc,hu⟩ := exists_model hg hA
  rw [unique hg hA P P']
  have ht := ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  exact B7Compare.split (invol hg hw) (HXLTJAux.psi0 Q)
    (HXLTJAux.kfw_eq_map Q F w g hg) hA
    (fun z hz he ↦ ⟨_,B7Z.stable hz he⟩)
    (HXG1DAux.xc_shellable Q) ht (eq_sub_iff_add_eq.mpr (HXG1DAux.xc_dim Q))
    (j := nJ Q F) (by unfold F1.dim; rw [involution_rank Q F w hw])
    weight nonzero (vanishes (B7Parking.orbit_costar hA)) hc hu

theorem compare (P : Model hg hA) (hw : w*w = 1) :
    Nonempty (B7Tate.Value (bin hg hA hw P) ≃ₗ[B7Tate.k]
      B7Rel.Top B7Tate.k (Kfw Q.cs Q.chi F w) (A.map (HXLTJAux.psi0 Q))
        (F1.dim (Kfw Q.cs Q.chi F w))) := by
  have ht := ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  have ha : A.map (HXLTJAux.psi0 Q) ∈ Kfw Q.cs Q.chi F w := by
    rw [HXLTJAux.kfw_eq_map Q F w g hg]
    exact mem_map.mpr ⟨_,hA,rfl⟩
  exact B7Compare.object ht ha (permutation hg hA hw P) _ rfl

theorem every_face (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w*w = 1)
    {Θ : Finset (AtomOf (CPFVtx Q.B))} (hΘ : Θ ∈ Kfw Q.cs Q.chi F w) :
    ∃ (g : Equiv.Perm (Vt Q)) (A : Finset (Finset (Vt Q)))
      (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
      (hA : A ∈ LCTRO.K (Xc Q) g) (P : Model hg hA),
      A.map (HXLTJAux.psi0 Q) = Θ ∧
      Nonempty (B7Tate.Value (bin hg hA hw P) ≃ₗ[B7Tate.k]
        B7Rel.Top B7Tate.k (Kfw Q.cs Q.chi F w) Θ (F1.dim (Kfw Q.cs Q.chi F w))) := by
  obtain ⟨g,A,hg,hA,rfl⟩ := B7Parking.every_face Q F w hΘ
  obtain ⟨P,_⟩ := exists_model hg hA
  exact ⟨g,A,hg,hA,P,rfl,compare hg hA P hw⟩

def coefficients (R : Type) [CommRing R] (Q : CoxFactor)
    {σ : Finset (Vt Q)} (hσ : σ ∈ Xc Q) :
    (R ⊗[ℤ] Dual ℤ (lattice Q σ)) ≃ₗ[R]
      B7Rel.Top R (Xc Q) σ ((Fintype.card Q.B:ℤ)-1) :=
  B7Reduction.dual R weight nonzero (complex Q) (vanishes (full_costar Q σ hσ))
    (B7Compare.change (HXG1DAux.xc_shellable Q) hσ (eq_sub_iff_add_eq.mpr (HXG1DAux.xc_dim Q)))

set_option pp.fullNames true
end B7Object
end
end

section

noncomputable section
open Finset F16 F18 LTJ B7End B7Geo B7Tate
open scoped TensorProduct
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
namespace B7Actual
variable {Q : CoxFactor} {F : Refl} {w u : Q.G} {g : Equiv.Perm (Vt Q)}
  (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hw : w*w = 1)
  (hu : u*w = w*u)

abbrev p (Q : CoxFactor) := (Fintype.card Q.B:ℤ)-1
abbrev B (a : Orb Q F w) := k ⊗[ℤ] B7Join.DualZ B7Z.weight (mark hg a).val
def model (a : Orb Q F w) : B7Object.Model hg (member hg a) :=
  (B7Object.exists_model hg (member hg a)).choose

def op (hw : w*w=1) (a : Orb Q F w) : Action (B hg a) :=
  B7Object.bin hg (member hg a) hw (model hg a)

theorem good (a : Orb Q F w) : B7Reduction.Good (Xc Q) (mark hg a).val (p Q) :=
  B7Compare.change (HXG1DAux.xc_shellable Q) (mark hg a).property
    (eq_sub_iff_add_eq.mpr (HXG1DAux.xc_dim Q))

theorem vanish (a : Orb Q F w) :
    B7Pair.LowZero (LFR2A1.costar (Xc Q) (mark hg a).val) (p Q) :=
  B7Z.vanishes (B7Parking.orbit_costar (member hg a))

theorem size (a : Orb Q F w) :
    Nonempty (Value (op hg hw a) ≃ₗ[k] H (T Q F w) a) := by
  have h := B7Object.compare hg (member hg a) (model hg a) hw
  rw [B7Geo.image hg a] at h
  exact h

abbrev coordinate (a : Orb Q F w) :=
  B7Read.coords B7Z.weight B7Z.nonzero (B7Z.complex Q) (vanish hg a) (good hg a)

theorem acts (a : Orb Q F w) (x : B hg a) (i : B7Rel.I (Xc Q) (mark hg a).val (p Q)) :
    (coordinate hg a ((op hg hw a).g x)).val
      (B7Lift.index (generator hg) (stable hg a) i) = (coordinate hg a x).val i := by
  let j := B7Lift.index (generator hg) (stable hg a) i
  have he : j.val.val = i.val.val.map g.toEmbedding :=
    congrArg (fun s : Face (Xc Q) ↦ s.val) (B7Lift.index_face (generator hg) (stable hg a) i)
  have hj : B7Read.idx j = B7Parking.facet_action hg (member hg a) (B7Read.idx i) :=
    Subtype.ext (Subtype.ext (he.trans
      (B7Parking.facet_action_apply hg (member hg a) (B7Read.idx i)).symm))
  refine B7Read.permutation B7Z.weight B7Z.nonzero (B7Z.complex Q)
    (vanish hg a) (good hg a) B7Z.unit (u := (model hg a).op) i j ?_ x
  intro y
  exact (congrArg (B7Move.read B7Z.weight _ ((model hg a).op y)) hj).trans
    ((model hg a).reads y (B7Read.idx i))

def presentation (hw : w*w=1) : B7Lift.Presentation (Xc Q) (p Q) (B hg) where
  mark := mark hg
  mono h := (B7Geo.order hg).mpr h
  gen := generator hg
  stable := stable hg
  op := op hg hw
  coords := coordinate hg
  project h := (B7Lattice.restrict (B7Marked.decreasing B7Z.weight ((B7Geo.order hg).mpr h))).baseChange k
  proj := by
    intro a b h x i
    exact B7Read.projection B7Z.weight B7Z.nonzero (B7Z.complex Q) (vanish hg a)
      (good hg a) (vanish hg b) (good hg b) ((B7Geo.order hg).mpr h) x i
  perm := acts hg hw
  dim := size hg hw

abbrev U (a : Orb Q F w) := Value (op hg hw a)
def diagram (hw : w*w=1) : Data (U hg hw) := B7Lift.data (presentation hg hw)

theorem arrow {a b : Orb Q F w} (h : a.val ⊆ b.val) :
    (diagram hg hw).move h =
      B7Binary.arrow B7Z.weight (model hg a).reads (model hg b).reads
        (B7Parking.facet_action_apply hg (member hg a))
        (B7Parking.facet_action_apply hg (member hg b)) (B7Parking.involution_period hg hw)
        ((B7Geo.order hg).mpr h) := rfl

def motion (hu : u*w=w*u) :
    B7Lift.Motion (presentation hg hw) (translate hg hu) where
  f := ambient Q u
  compat := compatible hg hu
  commute := commute hg hu

def transport (hu : u*w=w*u) : Symmetry (diagram hg hw) (translate hg hu) :=
  B7Lift.symmetry (presentation hg hw) (motion hg hw hu)

theorem moved_reading (a : Orb Q F w) (r : k) (y : B7Join.DualZ B7Z.weight (mark hg a).val)
    (i : B7Rel.I (Xc Q) (mark hg a).val (p Q)) :
    (coordinate hg ((translate hg hu).f a)
      (B7Lift.rename (presentation hg hw) (motion hg hw hu) a (r ⊗ₜ[ℤ] y))).val
      (B7Lift.index (ambient Q u) (compatible hg hu a) i) =
    (B7Move.read B7Z.weight (mark hg a).val y (B7Read.idx i) : k) * r :=
  (B7Lift.rename_apply (presentation hg hw) (motion hg hw hu) a _ i).trans
    (B7Read.reading B7Z.weight B7Z.nonzero (B7Z.complex Q) (vanish hg a)
       (good hg a) B7Z.unit r y i)

theorem canonical {e : Family (U hg hw)} (he : Natural (diagram hg hw) e)
    (a : Orb Q F w) (x : U hg hw a) :
    e ((translate hg hu).f a) ((transport hg hw hu).iso a x) =
      renameTop (translate hg hu) a (e a x) :=
  equivariant _ _ he (transport hg hw hu) a x

theorem characterization :
    (∃! e : Family (U hg hw), Natural (diagram hg hw) e ∧
      ∀ (v : Q.G) (hv : v*w=w*v) (a : Orb Q F w) (x : U hg hw a),
        e ((translate hg hv).f a) ((transport hg hw hv).iso a x) =
          renameTop (translate hg hv) a (e a x)) ↔ Tests (diagram hg hw) := by
  constructor
  · rintro ⟨e,he,_⟩
    exact necessary _ he.1
  · intro h
    have hc : Natural (diagram hg hw) (assemble (diagram hg hw) h) := B7End.commutes (diagram hg hw) h
    exact ⟨assemble _ h,⟨hc,fun _ hv ↦ canonical hg hw hv hc⟩,
      fun _ he ↦ B7End.unique _ he.1 hc⟩

set_option pp.fullNames true
end B7Actual
end
end

section

noncomputable section
open Module B7Tate
namespace B7Total

variable {C : ℤ → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] {p : ℤ}

structure Mixed (C : ℤ → Type) [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] where
  d : ∀ i j, C i →ₗ[k] C j
  g : ∀ i, Action (C i)
  sq : ∀ i j l, i = j+1 → j = l+1 → ∀ x, d j l (d i j x) = 0
  comm : ∀ i j, i = j+1 → respects (g i) (g j) (d i j)

variable (c : Mixed C)

def turn : End k (∀ i, C i) where
  toFun x i := (c.g i).g (x i) + c.d (i+1) i (x (i+1))
  map_add' x y := by funext i; simp only [Pi.add_apply,map_add]; abel
  map_smul' a x := by funext i; simp only [Pi.smul_apply,map_smul,smul_add]; rfl

theorem turn_apply (x : ∀ i, C i) (i : ℤ) :
    turn c x i = (c.g i).g (x i) + c.d (i+1) i (x (i+1)) := rfl

theorem square (x : ∀ i, C i) : turn c (turn c x) = x := by
  funext i
  rw [turn_apply,turn_apply,turn_apply,map_add,map_add,(c.g i).inv,
    c.sq _ _ _ rfl rfl,c.comm _ _ rfl,add_zero,add_assoc,double,add_zero]

def periodic : Action (∀ i, C i) := ⟨turn c,square c⟩

abbrev D := norm (periodic c)

theorem entry (x : ∀ i, C i) (i : ℤ) :
    D c x i = x i + ((c.g i).g (x i) + c.d (i+1) i (x (i+1))) := rfl

theorem squared (x : ∀ i, C i) : D c (D c x) = 0 :=
  LinearMap.mem_ker.mp (contained (periodic c) (show D c x ∈ LinearMap.range (D c) from ⟨x,rfl⟩))

structure Bounded (c : Mixed C) (p : ℤ) : Prop where
  low : ∀ i, i < -1 → ∀ x : C i, x = 0
  high : ∀ i, p < i → ∀ x : C i, x = 0
  fill : ∀ i, i < p → ∀ x : C i, c.d i (i-1) x = 0 → ∃ y, c.d (i+1) i y = x

theorem lower {x : ∀ i, C i} {i : ℤ} (h : D c x (i-1) = 0) (hz : x (i-1) = 0) :
    c.d i (i-1) (x i) = 0 := by
  rw [entry,hz,map_zero,zero_add,zero_add] at h
  rwa [sub_add_cancel] at h

theorem clean (b : Bounded c p) (x : ∀ i, C i) (h : ∀ i, i < p → D c x i = 0)
    (m : ℕ) : ∃ y, D c y = D c x ∧ (∃ z, y = x - D c z) ∧
      ∀ i : ℤ, i < (m:ℤ)-1 → i ≤ p-1 → y i = 0 := by
  induction m with
  | zero =>
    refine ⟨x,rfl,⟨0,by simp⟩,fun i hi _ ↦ b.low _ (by omega) _⟩
  | succ m ih =>
    obtain ⟨y,hy,⟨z,hz⟩,hl⟩ := ih
    let i : ℤ := (m:ℤ)-1
    by_cases hi : i < p
    · have hc := lower c (i := i) (x := y) (by rw [hy,h _ (by omega)])
        (hl _ (by omega) (by omega))
      obtain ⟨v,hv⟩ := b.fill i hi (y i) hc
      let u : ∀ j, C j := Pi.single (i+1) v
      refine ⟨y-D c u,by rw [map_sub,squared,sub_zero,hy],⟨z+u,by rw [map_add,hz,sub_add_eq_sub_sub]⟩,?_⟩
      intro j hj _
      have hu : u j = 0 := Pi.single_eq_of_ne (by omega) _
      rw [Pi.sub_apply,entry,hu,map_zero,zero_add,zero_add]
      rcases (show j ≤ i by omega).eq_or_lt with he | he
      · subst j
        have he : u (i+1) = v := Pi.single_eq_same _ _
        rw [he,hv,sub_self]
      · have he' : u (j+1) = 0 := Pi.single_eq_of_ne (by omega) _
        rw [he',map_zero,sub_zero,hl _ (by omega) (by omega)]
    · exact ⟨y,hy,⟨z,hz⟩,fun j _ hj ↦ hl _ (by omega) hj⟩

variable {M : Type} [AddCommGroup M] [Module k M] {a : Action M}

structure Top (c : Mixed C) (p : ℤ) (a : Action M) where
  incl : M →ₗ[k] C p
  inj : Function.Injective incl
  cycles : ∀ x, c.d p (p-1) x = 0 ↔ ∃ z, incl z = x
  equiv : respects a (c.g p) incl

variable (t : Top c p a)

def point : M →ₗ[k] (∀ i, C i) :=
  (LinearMap.single k C p).comp t.incl

theorem here (x : M) : point c t x p = t.incl x := Pi.single_eq_same _ _

theorem away (x : M) {i : ℤ} (h : i ≠ p) : point c t x i = 0 := Pi.single_eq_of_ne h _

theorem point_inj : Function.Injective (point c t) := by
  intro x y h
  apply t.inj
  rw [← here c t,← here c t,h]

theorem intertwines : respects a (periodic c) (point c t) := by
  intro x
  funext i
  change _ = turn c (point c t x) i
  rw [turn_apply]
  by_cases hi : i = p
  · subst i
    rw [here,here,away c t x (by omega),map_zero,add_zero,t.equiv]
  rw [away _ _ _ hi,away _ _ _ hi,map_zero,zero_add]
  by_cases h : i+1 = p
  · have he : i = p-1 := by omega
    subst i
    have hv : c.d p (p-1) (point c t x p) = 0 :=
      (t.cycles _).mpr ⟨x,(here c t x).symm⟩
    rw [sub_add_cancel,hv]
  rw [away _ _ _ h,map_zero]

theorem represent (b : Bounded c p) (x : ∀ i, C i) (h : ∀ i, i < p → D c x i = 0) :
    ∃ y : M, ∃ z, point c t y = x - D c z := by
  obtain ⟨u,hu,⟨z,hz⟩,hl⟩ := clean c b x h (p+1).toNat
  have hc := lower c (x := u) (i := p)
    (by rw [hu,h _ (by omega)]) (hl _ (by omega) (by omega))
  obtain ⟨y,hy⟩ := (t.cycles _).mp hc
  refine ⟨y,z,?_⟩
  rw [← hz]
  funext i
  rcases lt_trichotomy i p with hi|rfl|hi
  · rw [away c t _ hi.ne,hl _ (by omega) (by omega)]
  · rw [here,hy]
  · rw [away c t _ hi.ne',b.high _ hi (u i)]

def verticalMap : Value a →ₗ[k] Value (periodic c) := B7Tate.map (intertwines c t)

theorem injective (b : Bounded c p) : Function.Injective (verticalMap c t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨x,rfl⟩ := (images a).mkQ_surjective v
  change cls (periodic c) (onFixed (intertwines c t) x) = 0 at hv
  have hx : point c t x.val ∈ LinearMap.range (D c) :=
    show onFixed (intertwines c t) x ∈ images (periodic c) from (Submodule.Quotient.mk_eq_zero _).mp hv
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,u,hy⟩ := represent c t b z (fun i hi ↦ by rw [hz,away c t _ hi.ne])
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change x.val ∈ LinearMap.range (norm a)
  refine ⟨y,point_inj c t ?_⟩
  rw [sends_norm (intertwines c t),hy,map_sub]
  exact (show D c z - D c (D c u) = _ by rw [squared,sub_zero,hz])

theorem surjective (b : Bounded c p) : Function.Surjective (verticalMap c t) := by
  intro v
  obtain ⟨x,rfl⟩ := (images (periodic c)).mkQ_surjective v
  have hx : D c x.val = 0 := LinearMap.mem_ker.mp x.property
  obtain ⟨y,u,hy⟩ := represent c t b x.val (fun i _ ↦ by rw [hx]; rfl)
  have hfix : y ∈ LinearMap.ker (norm a) := by
    rw [LinearMap.mem_ker]
    apply point_inj c t
    rw [sends_norm (intertwines c t),hy,map_sub,map_zero]
    exact (show D c x.val - D c (D c u) = 0 by rw [hx,squared,sub_zero])
  refine ⟨(images a).mkQ ⟨y,hfix⟩,?_⟩
  change (images (periodic c)).mkQ (onFixed (intertwines c t) ⟨y,hfix⟩) = _
  symm
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change x.val - point c t y ∈ LinearMap.range (D c)
  exact ⟨u,by rw [hy,sub_sub_cancel]⟩

def vertical (b : Bounded c p) : Value a ≃ₗ[k] Value (periodic c) :=
  LinearEquiv.ofBijective (verticalMap c t) ⟨injective c t b,surjective c t b⟩

variable {C' : ℤ → Type} [∀ i, AddCommGroup (C' i)] [∀ i, Module k (C' i)]
  {M' : Type} [AddCommGroup M'] [Module k M'] {a' : Action M'} (c' : Mixed C') (t' : Top c' p a')

theorem natural {f : M →ₗ[k] M'} {l : (∀ i, C i) →ₗ[k] (∀ i, C' i)}
    (hf : respects a a' f) (hl : respects (periodic c) (periodic c') l)
    (h : ∀ x, l (point c t x) = point c' t' (f x)) (x : Value a) :
    B7Tate.map hl (verticalMap c t x) = verticalMap c' t' (B7Tate.map hf x) := by
  obtain ⟨y,rfl⟩ := (images a).mkQ_surjective x
  exact congrArg (cls (periodic c')) (show
    onFixed hl (onFixed (intertwines c t) y) =
      onFixed (intertwines c' t') (onFixed hf y) from Subtype.ext (h y.val))

set_option pp.fullNames true
end B7Total
end
end

section

noncomputable section
open Finset F1 B7Rel B7Rows B7Tate LinearMap
open scoped TensorProduct
namespace B7Exact
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000
variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}
  {σ : Finset V} {i j l p : ℤ}
abbrev C (X : Finset (Finset V)) (σ : Finset V) (i : ℤ) := I X σ i → k

def rows (X : Finset (Finset V)) (σ : Finset V) (i j : ℤ) :
    C X σ i →ₗ[k] C X σ j :=
  (Matrix.of fun (t : I X σ j) (s : I X σ i) ↦
    if t.val.val ⊆ s.val.val then (1:k) else 0).mulVecLin

theorem rows_apply (x : C X σ i) (t : I X σ j) :
    rows X σ i j x t = ∑ s : I X σ i, if t.val.val ⊆ s.val.val then x s else 0 := by
  change (∑ s : I X σ i, (if t.val.val ⊆ s.val.val then (1:k) else 0) * x s) = _
  simp only [ite_mul,one_mul,zero_mul]

variable (hX : IsComplex X)

def change (hX : IsComplex X) (σ : Finset V) (i : ℤ) :
    (k ⊗[ℤ] Chains (link X σ) (i-σ.card)) ≃ₗ[k] C X σ i :=
  ((pad hX (show i = i-σ.card+σ.card by omega)).baseChange ℤ k _ _).trans
    (reduce X σ i)

abbrev f (X : Finset (Finset V)) (σ : Finset V) (i j : ℤ) :=
  bd (link X σ) (i-σ.card) (j-σ.card)

theorem boundary (h : i = j+1) (x : k ⊗[ℤ] Chains (link X σ) (i-σ.card)) :
    rows X σ i j (change hX σ i x) =
      change hX σ j ((f X σ i j).baseChange k x) := by
  have hq : (rows X σ i j).comp (reduce X σ i).toLinearMap =
      (reduce X σ j).toLinearMap.comp ((d X σ i j).baseChange k) := by
    have e : j = i-1 := by omega
    subst j
    exact square X σ i
  have hh := shift hX (σ := σ) (show i = i-σ.card+σ.card by omega)
    (show j = j-σ.card+σ.card by omega)
  have he := congrArg (fun u ↦ LinearMap.baseChange k u) hh
  rw [baseChange_comp,baseChange_comp] at he
  have h1 := LinearMap.congr_fun he x
  simp only [LinearMap.comp_apply] at h1
  unfold change
  simp only [LinearEquiv.trans_apply]
  exact (LinearMap.congr_fun hq _).trans (congrArg (reduce X σ j) h1)

variable (hL : IsComplex (link X σ))

include hL in
theorem bd2 (h : i = j+1) : (f X σ j l).comp (f X σ i j) = 0 :=
  LinearMap.ext fun x ↦ HXLATFUAux.Lattice.bd_squared hL (by omega :
    i - (σ.card : ℤ) = j - σ.card + 1) x

include hX hL in
theorem boundary_sq (h : i = j+1) (h' : j = l+1) (x : C X σ i) :
    rows X σ j l (rows X σ i j x) = 0 := by
  obtain ⟨z,rfl⟩ := (change hX σ i).surjective x
  rw [boundary hX h,boundary hX h',← LinearMap.comp_apply,← baseChange_comp,
    bd2 hL h,baseChange_zero,LinearMap.zero_apply,map_zero]

def Below (X : Finset (Finset V)) (σ : Finset V) (p : ℤ) : Prop :=
  ∀ m, m < p-σ.card → Subsingleton (homology (link X σ) m)

variable (hz : Below X σ p)
include hz in
theorem exact_int (hi : i < p) :
    ker (f X σ i (i-1)) ≤ range (f X σ (i+1) i) := by
  have h := HXLFLATAux.ker_le_range_of_subsingleton
    (bd (link X σ) (i-σ.card+1) (i-σ.card))
    (bd (link X σ) (i-σ.card) (i-σ.card-1)) (hz (i-σ.card) (by omega))
  rw [show i-σ.card+1 = i+1-σ.card by omega,
      show i-σ.card-1 = i-1-σ.card by omega] at h
  exact h

include hX hL hz in
theorem fill (hi : i < p) (x : C X σ i) (hx : rows X σ i (i-1) x = 0) :
    ∃ y, rows X σ (i+1) i y = x := by
  obtain ⟨z,rfl⟩ := (change hX σ i).surjective x
  rw [boundary hX (show i = i-1+1 by omega)] at hx
  have hzz : (f X σ i (i-1)).baseChange k z = 0 :=
    (change hX σ (i-1)).injective (hx.trans (map_zero (change hX σ (i-1))).symm)
  have h0 := exact_int hz (show i-1 < p by omega)
  rw [sub_add_cancel] at h0
  have h := HXLFLATAux.lTensor_ker_le_range k
    (f X σ (i+1) i) (f X σ i (i-1)) (f X σ (i-1) (i-1-1))
    (bd2 hL rfl) (bd2 hL (by omega)) (exact_int hz hi) h0
  obtain ⟨y,hy⟩ := h (show z ∈ ker ((f X σ i (i-1)).lTensor k) from mem_ker.mpr hzz)
  refine ⟨change hX σ (i+1) y,?_⟩
  rw [boundary hX rfl]
  exact congrArg (change hX σ i) hy

set_option pp.fullNames true
end B7Exact
end
end

section

noncomputable section
open Finset F1 B7Rel B7End B7Tate B7Exact B7Lift
namespace B7Spin
variable {V W : Type} [LinearOrder V] [LinearOrder W]
  {X : Finset (Finset V)} {T : Finset (Finset W)} {p : ℤ}
  (r : Rename X) (hr : ∀ s, r.f (r.f s) = s)
  {a : Face X} (ha : r.f a = a)
  (hX : IsComplex X) (hL : IsComplex (link X a.val))

abbrev R (X : Finset (Finset V)) (a : Face X) := B7Exact.C X a.val

include hr in
theorem twice (i : I X a.val p) : index r ha (index r ha i) = i := by
  have hi : face (a := a) (index r ha (index r ha i)) = face (a := a) i := by
    rw [index_face,index_face,hr]
  exact Subtype.ext (Subtype.ext (congrArg (fun t : Face X ↦ t.val) hi))

theorem inclusion {i j : ℤ} (s : I X a.val i) (t : I X a.val j) :
    (index r ha t).val.val ⊆ (index r ha s).val.val ↔ t.val.val ⊆ s.val.val := by
  change (face (a := a) (index r ha t)).val ⊆ (face (a := a) (index r ha s)).val ↔ _
  rw [index_face,index_face,r.le]
  rfl

def op (hr : ∀ s, r.f (r.f s) = s) (ha : r.f a = a) (i : ℤ) : Action (R X a i) where
  g := {
    toFun x s := x (index r ha s)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  inv x := funext fun s ↦ congrArg x (twice r hr ha s)

def complex (hr : ∀ s, r.f (r.f s) = s) (ha : r.f a = a)
    (hX : IsComplex X) (hL : IsComplex (link X a.val)) : B7Total.Mixed (R X a) where
  d := rows X a.val
  g := op r hr ha
  sq _ _ _ h h' := boundary_sq hX hL h h'
  comm := by
    intro i j _ x
    funext t
    change rows X a.val i j (fun s ↦ x (index r ha s)) t =
      rows X a.val i j x (index r ha t)
    rw [rows_apply,rows_apply,← (index r ha (p := i)).sum_comp
      (fun s ↦ if (index r ha t).val.val ⊆ s.val.val then x s else 0)]
    simp only [inclusion r ha]

theorem bounded (hp : dim X ≤ p) (hz : Below X a.val p) :
    B7Total.Bounded (complex r hr ha hX hL) p where
  low i hi x := by
    funext s
    have := (mem_filter.mp s.val.property).2
    omega
  high i hi x := by
    funext s
    obtain ⟨hs,hc⟩ := mem_filter.mp s.val.property
    have h : s.val.val.card ≤ X.sup card := le_sup hs
    unfold dim at hp
    omega
  fill _ hi := fill hX hL hz hi

variable {B : Face T → Type} [∀ s, AddCommGroup (B s)] [∀ s, Module k (B s)]
  (P : Presentation X p B) (hg : ∀ s, P.gen.f (P.gen.f s) = s) (b : Face T)
  (hl : IsComplex (link X (P.mark b).val))

def top (hg : ∀ s, P.gen.f (P.gen.f s) = s) (hX : IsComplex X)
    (hl : IsComplex (link X (P.mark b).val)) :
    B7Total.Top (complex P.gen hg (P.stable b) hX hl) p (P.op b) where
  incl := (LinearMap.ker (B7Rows.row X (P.mark b).val p)).subtype.comp
    (P.coords b).toLinearMap
  inj := fun _ _ h ↦ (P.coords b).injective (Subtype.ext h)
  cycles x := by
    change B7Rows.row X (P.mark b).val p x = 0 ↔ ∃ z, (P.coords b z).val = x
    rw [← LinearMap.mem_ker]
    exact ⟨fun h ↦ ⟨(P.coords b).symm ⟨x,h⟩,by rw [LinearEquiv.apply_symm_apply]⟩,
      by rintro ⟨z,rfl⟩; exact (P.coords b z).property⟩
  equiv := by
    intro x
    funext i
    change (P.coords b ((P.op b).g x)).val i = (P.coords b x).val (index P.gen (P.stable b) i)
    have h := P.perm b x (index P.gen (P.stable b) i)
    rw [twice P.gen hg (P.stable b)] at h
    exact h

def isom (hg : ∀ s, P.gen.f (P.gen.f s) = s) (hX : IsComplex X)
    (hl : IsComplex (link X (P.mark b).val)) (hp : dim X ≤ p)
    (hz : Below X (P.mark b).val p) :
    U P b ≃ₗ[k] Value (B7Total.periodic (complex P.gen hg (P.stable b) hX hl)) :=
  B7Total.vertical _ (top P b hg hX hl) (bounded _ _ _ _ _ hp hz)

set_option pp.fullNames true
end B7Spin
end
end

section
attribute [-instance] Nat.fact_prime_two

noncomputable section
open Finset B7Tate Module
namespace B7Cone

section Cancel
variable {W M : Type} [AddCommGroup M] [Module k M]

theorem paired (s : Finset W) (f : W → W → M) (h : ∀ a b, f a b = f b a)
    (hz : ∀ a, f a a = 0) : ∑ a ∈ s, ∑ b ∈ s, f a b = 0 := by
  rw [← sum_product']
  apply sum_involution (fun z _ ↦ Prod.swap z)
  · intro z _
    change f z.1 z.2 + f z.2 z.1 = 0
    rw [h z.1 z.2,double]
  · rintro ⟨a,b⟩ _ hn e
    have : b = a := congrArg Prod.fst e
    subst b
    exact hn (hz _)
  · intro z hm
    exact mem_product.mpr ⟨(mem_product.mp hm).2,(mem_product.mp hm).1⟩
  · intro z _
    rfl

theorem twice_remove [DecidableEq W] (s : Finset W) (f : Finset W → M) :
    ∑ v ∈ s, ∑ w ∈ s.erase v, f ((s.erase v).erase w) = 0 := by
  let g : W → W → M := fun v w ↦ if v=w then 0 else f ((s.erase v).erase w)
  have h (v) (hv : v ∈ s) :
      ∑ w ∈ s.erase v, f ((s.erase v).erase w) = ∑ w ∈ s, g v w := by
    rw [← add_sum_erase s (g v) hv]
    simp only [g,ite_true,zero_add]
    exact sum_congr rfl fun w hw ↦ (ite_eq_right (ne_of_mem_erase hw).symm).symm
  rw [sum_congr rfl h]
  apply paired
  · intro a b
    simp only [g,eq_comm (a := a) (b := b),erase_right_comm]
  · intro a
    simp [g]
end Cancel

variable {V : Type} [Fintype V] [DecidableEq V] (g : Equiv.Perm V)
  (hg : ∀ v, g (g v) = v)
abbrev A (V : Type) := Finset V → k

def boundary : End k (A V) where
  toFun x t := ∑ v : V, if v ∈ t then 0 else x (insert v t)
  map_add' x y := by funext t; simp [← sum_add_distrib,ite_add_ite]
  map_smul' r x := by funext t; simp [mul_sum,mul_ite]

def rev : End k (A V) where
  toFun x t := x (t.map g.toEmbedding)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def total : End k (A V) := LinearMap.id + rev g + boundary

theorem entry (x : A V) (s : Finset V) :
    total g x s = x s + x (s.map g.toEmbedding) +
      ∑ v : V, if v ∈ s then 0 else x (insert v s) := rfl

theorem bd2 (x : A V) : boundary (boundary x) = 0 := by
  funext t
  let f : V → V → k := fun a b ↦
    if a ∈ t then 0 else if b ∈ insert a t then 0 else x (insert b (insert a t))
  have he : boundary (boundary x) t = ∑ a, ∑ b, f a b := by
    apply sum_congr rfl
    intro a _
    by_cases ha : a ∈ t <;> simp [boundary,ha,f]
  rw [he]
  apply paired
  · intro a b
    by_cases h : a = b
    · rw [h]
    by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;>
      simp [f,h,Ne.symm h,ha,hb,insert_comm]
  · intro a
    simp [f]

include hg in
theorem «over» (s : Finset V) : (s.map g.toEmbedding).map g.toEmbedding = s := by
  rw [map_map]
  have h : g.toEmbedding.trans g.toEmbedding = Function.Embedding.refl V :=
    Function.Embedding.ext hg
  rw [h,map_refl]

include hg in
theorem inv (x : A V) : rev g (rev g x) = x :=
  funext fun s ↦ congrArg x («over» g hg s)

theorem comm (x : A V) : boundary (rev g x) = rev g (boundary x) := by
  funext t
  change (∑ a, if a ∈ t then 0 else x ((insert a t).map g.toEmbedding)) =
    ∑ b, if b ∈ t.map g.toEmbedding then 0 else x (insert b (t.map g.toEmbedding))
  rw [← Equiv.sum_comp g (fun b ↦ if b ∈ t.map g.toEmbedding then 0 else x (insert b (t.map g.toEmbedding)))]
  simp

theorem total_apply (x : A V) : total g x = x + rev g x + boundary x := rfl

include hg in
theorem total_sq (x : A V) : total g (total g x) = 0 := by
  rw [total_apply,total_apply,map_add,map_add,map_add,map_add,inv g hg,comm g,bd2]
  have h := double (x + rev g x + boundary x + rev g (boundary x))
  convert h using 1 <;> abel

def push (a : V) : End k (A V) where
  toFun x s := if a ∈ s then x (s.erase a) else 0
  map_add' x y := by funext t; by_cases h : a ∈ t <;> simp [h]
  map_smul' r x := by funext t; by_cases h : a ∈ t <;> simp [h]

theorem cone (x : A V) (a : V) :
    boundary (push a x) + push a (boundary x) = x := by
  funext t
  by_cases ha : a ∈ t
  · change (∑ b, if b ∈ t then 0 else push a x (insert b t)) +
      (if a ∈ t then boundary x (t.erase a) else 0) = x t
    rw [ite_eq_left ha]
    change _ + (∑ b, if b ∈ t.erase a then 0 else x (insert b (t.erase a))) = _
    rw [← sum_add_distrib,sum_eq_single_of_mem a (mem_univ a)]
    · simp [ha]
    intro b _ h
    by_cases hb : b ∈ t <;> simp [push,ha,h,h.symm,hb,erase_insert_of_ne h,double]
  · change (∑ b, if b ∈ t then 0 else push a x (insert b t)) +
      (if a ∈ t then boundary x (t.erase a) else 0) = x t
    rw [ite_eq_right ha,add_zero,sum_eq_single_of_mem a (mem_univ a)]
    · simp [push,ha]
    intro b _ h
    simp [push,h.symm,ha]

theorem pushed (a : V) (x : A V) : push a (push a x) = 0 := by
  funext t
  simp [push]

theorem commute (a b : V) (x : A V) : push a (push b x) = push b (push a x) := by
  funext t
  by_cases h : a=b
  · rw [h]
  by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;> simp [h,Ne.symm h,push,ha,hb,erase_right_comm]

theorem pushed_rev (a : V) (x : A V) :
    rev g (push (g a) x) = push a (rev g x) := by
  funext s
  change (if g a ∈ s.map g.toEmbedding then x ((s.map g.toEmbedding).erase (g a)) else 0) =
    if a ∈ s then x ((s.erase a).map g.toEmbedding) else 0
  simp [map_erase]

def error (a : V) : End k (A V) :=
  (push a + push (g a)).comp (rev g)

include hg in
theorem error_sq (a : V) (x : A V) : error g a (error g a x) = 0 := by
  have h (y : A V) : rev g (push a y) = push (g a) (rev g y) := by
    simpa only [hg] using pushed_rev g (g a) y
  simp only [error,LinearMap.comp_apply,LinearMap.add_apply,map_add,h,pushed_rev,
    inv g hg,pushed,add_zero,zero_add,commute a (g a),double]

include hg in
theorem defect (a : V) (x : A V) :
    total g (push a x) + push a (total g x) = x + error g a x := by
  have h : rev g (push a x) = push (g a) (rev g x) := by
    simpa only [hg] using pushed_rev g (g a) x
  rw [total_apply,total_apply,map_add,map_add,h]
  have he : error g a x = push a (rev g x) + push (g a) (rev g x) := rfl
  rw [he]
  calc
    _ = boundary (push a x) + push a (boundary x) +
          (push a (rev g x) + push (g a) (rev g x)) + (push a x + push a x) := by abel
    _ = _ := by rw [cone,double,add_zero]

def Carried (S : Finset V) (x : A V) : Prop := ∀ t, ¬ t ⊆ S → x t = 0

variable {S : Finset V} {x : A V}

theorem pushed_support {a : V} (ha : a ∈ S) (hx : Carried S x) : Carried S (push a x) := by
  intro t ht
  change (if a ∈ t then x (t.erase a) else 0) = 0
  split
  · apply hx
    intro h
    exact ht fun b hb ↦ by
      by_cases e : b=a
      · rwa [e]
      · exact h (mem_erase.mpr ⟨e,hb⟩)
  · rfl

theorem add_support {y : A V} (hx : Carried S x) (hy : Carried S y) : Carried S (x+y) :=
  fun t ht ↦ by rw [Pi.add_apply,hx t ht,hy t ht,add_zero]

include hg in
theorem fill (hS : S.map g.toEmbedding = S) (hn : S.Nonempty) (hx : Carried S x)
    (hz : total g x = 0) : ∃ y, Carried S y ∧ total g y = x := by
  obtain ⟨a,ha⟩ := hn
  have hr : Carried S (rev g x) := by
    intro t ht
    apply hx (t.map g.toEmbedding)
    rw [← hS,map_subset_map]
    exact ht
  have he : Carried S (error g a x) := add_support (pushed_support ha hr)
    (pushed_support (show g a ∈ S by rw [← hS]; exact mem_map.mpr ⟨_,ha,rfl⟩) hr)
  have hd := defect g hg a x
  rw [hz,map_zero,add_zero] at hd
  have hde : total g (error g a x) = 0 := by
    have h := total_sq g hg (push a x)
    rwa [hd,map_add,hz,zero_add] at h
  refine ⟨push a x + push a (error g a x),
    add_support (pushed_support ha hx) (pushed_support ha he),?_⟩
  have hh := defect g hg a (error g a x)
  rw [hde,map_zero,add_zero,error_sq g hg,add_zero] at hh
  rw [map_add,hd,hh,add_assoc,double,add_zero]

set_option pp.fullNames true
end B7Cone
end
end

section

noncomputable section
open Finset F1 B7Rel B7End B7Tate B7Exact B7Lift B7Spin
namespace B7Cut
variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}
  {a b : Face X} {i j : ℤ}

def project (h : a.val ⊆ b.val) : (∀ i, R X a i) →ₗ[k] (∀ i, R X b i) where
  toFun z _ s := z _ (down h s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_row (h : a.val ⊆ b.val) (z : R X a i) (t : I X b.val j) :
    rows X b.val i j (fun s ↦ z (down h s)) t = rows X a.val i j z (down h t) := by
  rw [rows_apply,rows_apply,← sum_filter,← sum_filter]
  refine sum_bij (fun u _ ↦ down h u) (fun _ hu ↦ mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hu).2⟩) ?_ ?_ (fun _ _ ↦ rfl)
  · intro u _ v _ e
    exact Subtype.ext (congrArg (fun z : I X a.val i ↦ z.val) e)
  · intro u hu
    have hm : t.val.val ⊆ u.val.val := (mem_filter.mp hu).2
    exact ⟨⟨u.val,t.property.trans hm⟩,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩

variable (r : Rename X) (hr : ∀ s, r.f (r.f s) = s)
  (ha : r.f a = a) (hb : r.f b = b)
  (hX : IsComplex X) (hL : IsComplex (link X a.val)) (hL' : IsComplex (link X b.val))

theorem natural (h : a.val ⊆ b.val) (z : ∀ i, R X a i) :
    project h (B7Total.D (complex r hr ha hX hL) z) =
    B7Total.D (complex r hr hb hX hL') (project h z) := by
  funext i t
  have he : down h (index r hb t) = index r ha (down h t) :=
    Subtype.ext (Subtype.ext ((congrArg (fun s : Face X ↦ s.val) (index_face r hb t)).trans
      (congrArg (fun s : Face X ↦ s.val) (index_face r ha (down h t))).symm))
  change z i (down h t) + (z i (index r ha (down h t)) + rows X a.val (i+1) i (z (i+1)) (down h t)) =
    z i (down h t) + (z i (down h (index r hb t)) +
    rows X b.val (i+1) i (fun s ↦ z (i+1) (down h s)) t)
  rw [he,project_row h (z (i+1)) t]

def cut (a : Face X) (x : B7Cone.A V) : ∀ i, R X a i := fun _ s ↦ x s.val.val

variable [Fintype V] {g : Equiv.Perm V} (hg : ∀ u : Face X, (r.f u).val = u.val.map g.toEmbedding)
  {x : B7Cone.A V} (hx : ∀ t, t ∉ X → x t = 0)

include hx in
theorem coface (t : I X a.val i) :
    rows X a.val (i+1) i (cut a x (i+1)) t = B7Cone.boundary x t.val.val := by
  let s := t.val.val
  let U := univ.filter (fun v ↦ v ∉ s ∧ insert v s ∈ X)
  have he : B7Cone.boundary x s = ∑ v ∈ U, x (insert v s) := by
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ s
    · simp [hv]
    by_cases hi : insert v s ∈ X
    · simp [hv,hi]
    · simp [hv,hi,hx _ hi]
  rw [rows_apply,← sum_filter,he]
  symm
  have hc : (s.card:ℤ) = i+1 := (mem_filter.mp t.val.property).2
  have hj (v) (hv : v ∈ U) : insert v s ∈ faces X (i+1) := by
    obtain ⟨hn,hm⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨hm,by rw [card_insert_of_notMem hn]; omega⟩
  refine sum_bij (fun v hv ↦ (⟨⟨insert v s,hj v hv⟩,t.property.trans (subset_insert v s)⟩ :
    I X a.val (i+1))) (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _,subset_insert _ _⟩)
    ?_ ?_ (fun _ _ ↦ rfl)
  · intro u hu v _ e
    have he : insert u s = insert v s := congrArg (fun z : I X a.val (i+1) ↦ z.val.val) e
    exact (mem_insert.mp (he ▸ mem_insert_self u s)).resolve_right (mem_filter.mp hu).2.1
  · intro u hu
    have hm : s ⊆ u.val.val := (mem_filter.mp hu).2
    have hcard := (mem_filter.mp u.val.property).2
    obtain ⟨v,hv,hv'⟩ := exists_eq_insert_iff.mpr ⟨hm,by omega⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv,by rw [hv'];exact (mem_filter.mp u.val.property).1⟩,
      Subtype.ext (Subtype.ext hv')⟩

include hg hx in
theorem coefficient (t : I X a.val i) :
    B7Total.D (complex r hr ha hX hL) (cut a x) i t = B7Cone.total g x t.val.val := by
  have e : (index r ha t).val.val = t.val.val.map g.toEmbedding :=
    (congrArg (fun s : Face X ↦ s.val) (index_face r ha t)).trans (hg _)
  change x t.val.val + (x (index r ha t).val.val + rows X a.val (i+1) i (cut a x (i+1)) t) = _
  rw [e,coface hx t,← add_assoc]
  rfl

set_option pp.fullNames true
end B7Cut
end
end

section

noncomputable section
open Finset F1 B7Rel B7End B7Tate B7Exact B7Lift B7Spin
namespace B7Detect
variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}
  (r : Rename X) (hr : ∀ s, r.f (r.f s) = s)
  {a : Face X} (ha : r.f a = a)
  (hX : IsComplex X) (hL : IsComplex (link X a.val)) {p j i : ℤ}

theorem preimage (h : ∀ s : I X a.val i, index r ha s ≠ s)
    (x : R X a i) (hx : norm (op r hr ha i) x = 0) : ∃ y, norm (op r hr ha i) y = x := by
  let d := index r ha (p := i)
  let e := Fintype.equivFin (I X a.val i)
  let y : R X a i := fun s ↦ if e s < e (d s) then x s else 0
  refine ⟨y,?_⟩
  funext s
  have hi : d (d s) = s := twice r hr ha s
  have hne : e (d s) ≠ e s := fun he ↦ h s (e.injective he)
  have hfix : x (d s) = x s :=
    congrFun ((fixed _ x).mp (LinearMap.mem_ker.mpr hx)) s
  change y s + y (d s) = x s
  rcases lt_or_gt_of_ne hne with he|he <;> simp [y,hi,he,not_lt_of_ge he.le,hfix]

variable (hp : dim X ≤ p) (free : ∀ i, j < i → ∀ s : I X a.val i, index r ha s ≠ s)
  (x : ∀ i, R X a i) (hz : ∀ i, j < i → B7Total.D (complex r hr ha hX hL) x i = 0)

include hp free hz in
theorem strip (m : ℕ) : ∃ y,
    B7Total.D (complex r hr ha hX hL) y = B7Total.D (complex r hr ha hX hL) x ∧
    ∀ i : ℤ, p-(m:ℤ) < i → j < i → y i = 0 := by
  let c := complex r hr ha hX hL
  induction m with
  | zero =>
    refine ⟨x,rfl,?_⟩
    intro i hi _
    funext s
    obtain ⟨hs,hc⟩ := mem_filter.mp s.val.property
    have h : s.val.val.card ≤ X.sup card := le_sup hs
    unfold dim at hp
    omega
  | succ m ih =>
    obtain ⟨y,hy,hl⟩ := ih
    let i := p-(m:ℤ)
    by_cases hi : j < i
    · have hx : norm (op r hr ha i) (y i) = 0 := by
        have h : B7Total.D c y i = 0 := (congrFun hy i).trans (hz i hi)
        rw [B7Total.entry,hl (i+1) (by omega) (by omega),map_zero,add_zero] at h
        exact h
      obtain ⟨z,hz'⟩ := preimage r hr ha (free i hi) (y i) hx
      let u : ∀ t, R X a t := Pi.single i z
      refine ⟨y - B7Total.D c u,?_,?_⟩
      · change B7Total.D c (y-B7Total.D c u) = _
        rw [map_sub,B7Total.squared,sub_zero]
        exact hy
      intro t ht hj
      have hti : i ≤ t := by omega
      have hu : u (t+1) = 0 := Pi.single_eq_of_ne (by omega) _
      rw [Pi.sub_apply,B7Total.entry,hu,map_zero,add_zero]
      rcases hti.eq_or_lt with he|he
      · subst t
        have hi' : u i = z := Pi.single_eq_same _ _
        rw [hi']
        exact sub_eq_zero.mpr hz'.symm
      · have ht' : u t = 0 := Pi.single_eq_of_ne he.ne' _
        rw [hl t he hj,ht',map_zero,add_zero,sub_zero]
    · exact ⟨y,hy,fun t _ hj ↦ hl _ (by omega) hj⟩

include hp free hz in
theorem zero (s : I X a.val j) (hs : index r ha s = s) :
    B7Total.D (complex r hr ha hX hL) x j s = 0 := by
  obtain ⟨y,hy,hl⟩ := strip r hr ha hX hL hp free x hz (p-j).toNat
  rw [← hy,B7Total.entry,hl (j+1) (by omega) (by omega),map_zero,add_zero]
  change y j s + y j (index r ha s) = 0
  rw [hs,double]

set_option pp.fullNames true
end B7Detect
end
end

section

noncomputable section
open Finset B7Tate B7Cone
open scoped Classical
namespace B7Carrier
variable {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
  {g : Equiv.Perm V} {T : Finset (Finset W)}
  {m : Finset W → Finset V} {x : A V} {s : Finset W}

structure Orbits (g : Equiv.Perm V) (T : Finset (Finset W)) (m : Finset W → Finset V) : Prop where
  inv : ∀ v, g (g v) = v
  down : ∀ s ∈ T, ∀ t, t ⊆ s → t ∈ T
  stable : ∀ s ∈ T, (m s).map g.toEmbedding = m s
  mono : ∀ {s t}, s ∈ T → t ∈ T → (m s ⊆ m t ↔ s ⊆ t)
  empty : m ∅ = ∅
  step : ∀ s ∈ T, ∀ v ∈ s, ∃ a, a ∉ m (s.erase v) ∧ g a ∉ m (s.erase v) ∧
    m s = insert a (insert (g a) (m (s.erase v)))

def start (V : Type) [DecidableEq V] : A V := fun t ↦ if t = ∅ then 1 else 0

theorem empty (g : Equiv.Perm V) : total g (start V) = 0 := by
  funext t
  rw [entry]
  simp [start,double]

def pick (g : Equiv.Perm V) (S : Finset V) (x : A V) : A V :=
  if h : ∃ y, Carried S y ∧ total g y = x then h.choose else 0

def lift (g : Equiv.Perm V) (m : Finset W → Finset V) (s : Finset W) : A V :=
  if s = ∅ then start V else pick g (m s)
    (∑ i ∈ s.attach, lift g m (s.erase i.val))
termination_by s.card
decreasing_by exact card_erase_lt_of_mem i.property

theorem recursion (hn : s.Nonempty) : lift g m s =
    pick g (m s) (∑ i ∈ s, lift g m (s.erase i)) := by
  rw [lift,ite_eq_right hn.ne_empty]
  congr 1
  exact sum_attach s (fun i ↦ lift g m (s.erase i))

variable (o : Orbits g T m)
include o in
theorem lifted (hs : s ∈ T) :
    Carried (m s) (lift g m s) ∧ total g (lift g m s) = ∑ i ∈ s, lift g m (s.erase i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [lift,ite_eq_left rfl,o.empty,sum_empty,empty]
      refine ⟨?_,rfl⟩
      intro t ht
      exact if_neg (show t ≠ ∅ from fun h ↦ ht (le_of_eq h))
    have hl (v) (hv : v ∈ s) := ih (s.erase v) (erase_ssubset hv)
      (o.down s hs _ (erase_subset _ _))
    have hx : Carried (m s) (∑ v ∈ s, lift g m (s.erase v)) := by
      intro t ht
      rw [Finset.sum_apply]
      apply sum_eq_zero
      intro v hv
      exact (hl v hv).1 _ (fun h ↦ ht (h.trans ((o.mono
        (o.down s hs _ (erase_subset v s)) hs).mpr (erase_subset v s))))
    have hz : total g (∑ v ∈ s, lift g m (s.erase v)) = 0 := by
      rw [map_sum]
      exact (sum_congr rfl (fun v hv ↦ (hl v hv).2)).trans (twice_remove s (lift g m))
    obtain ⟨v,hv⟩ := hn
    obtain ⟨a,_,_,he⟩ := o.step s hs v hv
    have e := fill g o.inv (o.stable s hs) (show (m s).Nonempty by rw [he]; simp) hx hz
    rw [recursion (show s.Nonempty from ⟨v,hv⟩),pick,dite_eq_left e]
    exact e.choose_spec

include o in
theorem incident (hs : s ∈ T) {v : W} (hv : v ∈ s) {t : Finset V}
    (ht : m (s.erase v) ⊆ t) :
    total g (lift g m s) t = lift g m (s.erase v) t := by
  rw [(lifted o hs).2,Finset.sum_apply,sum_eq_single_of_mem v hv]
  intro w _ hw
  apply (lifted o (o.down s hs _ (erase_subset w s))).1
  intro h
  have hsub := (o.mono (o.down s hs _ (erase_subset v s))
    (o.down s hs _ (erase_subset w s))).mp (ht.trans h)
  exact notMem_erase w s (hsub (mem_erase.mpr ⟨hw,‹w ∈ s›⟩))

theorem one_entry {S : Finset V} {a : V} (ha : a ∉ S)
    (hx : Carried (insert a S) x) :
    total g x S = x S + x (S.map g.toEmbedding) + x (insert a S) := by
  rw [entry,sum_eq_single_of_mem a (mem_univ a),ite_eq_right ha]
  intro v _ hv
  by_cases h : v ∈ S
  · exact ite_eq_left h
  rw [ite_eq_right h]
  exact hx _ fun he ↦ h ((mem_insert.mp (he (mem_insert_self v S))).resolve_left hv)

theorem two_entry {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (h : a ≠ b)
    (hx : Carried (insert a (insert b S)) x) :
    total g x S = x S + x (S.map g.toEmbedding) + (x (insert a S) + x (insert b S)) := by
  rw [entry,← add_sum_erase _ _ (mem_univ a),sum_eq_single_of_mem b
    (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩),ite_eq_right ha,ite_eq_right hb]
  intro v hv he
  by_cases hm : v ∈ S
  · exact ite_eq_left hm
  rw [ite_eq_right hm]
  exact hx _ fun H ↦ hm ((mem_insert.mp ((mem_insert.mp (H (mem_insert_self v S))).resolve_left
    (ne_of_mem_erase hv))).resolve_left he)

include o in
theorem leading (hs : s ∈ T) : lift g m s (m s) = 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [lift,ite_eq_left rfl,o.empty]
      simp [start]
    obtain ⟨v,hv⟩ := hn
    have ht := o.down s hs _ (erase_subset v s)
    let t := m (s.erase v)
    obtain ⟨a,ha,hb,he⟩ := o.step s hs v hv
    have e : total g (lift g m s) t = 1 :=
      (incident o hs hv Subset.rfl).trans (ih _ (erase_ssubset hv) ht)
    have hx := (lifted o hs).1
    have hst : t.map g.toEmbedding = t := o.stable _ ht
    rw [he] at hx ⊢
    by_cases h : a = g a
    · rw [← h,insert_idem] at hx ⊢
      rw [one_entry ha hx,hst,double,zero_add] at e
      exact e
    · rw [two_entry ha hb h hx,hst,double,zero_add] at e
      have hi : total g (lift g m s) (insert a t) = 0 :=
        (incident o hs hv (subset_insert a t)).trans
          ((lifted o ht).1 _ fun h' ↦ ha (h' (mem_insert_self a t)))
      have hba : g a ∉ insert a t := by simp [t,hb,Ne.symm h]
      rw [insert_comm a] at hx ⊢
      rw [one_entry hba hx,map_insert,hst,Equiv.toEmbedding_apply,e] at hi
      exact add_left_cancel (hi.trans (double (1:k)).symm)

set_option pp.fullNames true
end B7Carrier
end
end

section

noncomputable section
open Finset F1 B7Tate B7Rel B7End B7Cone B7Carrier
namespace B7OrbitCycle
variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W]
  {g : Equiv.Perm V} {T : Finset (Finset W)} {m : Finset W → Finset V}
  {a : Face T}

abbrev Ridge (T : Finset (Finset W)) (a : Face T) := I T a.val (dim T - 1)
def chain (g : Equiv.Perm V) (m : Finset W → Finset V) (a : Face T) (y : H T a) : A V :=
  ∑ i : Index T a, array a y i • lift g m i.val.val

variable (o : Orbits g T m)
include o in
theorem terms (i : Index T a) (t : Finset V) (ht : m a.val ⊆ t) :
    total g (lift g m i.val.val) t =
    ∑ j : Ridge T a, if j.val.val ⊆ i.val.val then lift g m j.val.val t else 0 := by
  let s := i.val.val
  have hs : s ∈ T := (mem_filter.mp i.val.property).1
  have hc := (mem_filter.mp i.val.property).2
  rw [(lifted o hs).2,Finset.sum_apply,← sum_filter]
  let E := s.filter (fun v ↦ a.val ⊆ s.erase v)
  have he (v) (h : v ∈ E) : s.erase v ∈ faces T (dim T - 1) := by
    have hd := card_erase_add_one (mem_filter.mp h).1
    change (s.card:ℤ) = dim T + 1 at hc
    exact mem_filter.mpr ⟨o.down _ hs _ (erase_subset _ _),by omega⟩
  have hsE : ∑ v ∈ s, lift g m (s.erase v) t = ∑ v ∈ E, lift g m (s.erase v) t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro v hv hn
    have h := o.down _ hs _ (erase_subset v s)
    exact (lifted o h).1 _ (fun e ↦ hn (mem_filter.mpr ⟨hv,(o.mono a.property h).mp (ht.trans e)⟩))
  rw [hsE]
  refine sum_bij (fun v hv ↦ (⟨⟨s.erase v,he v hv⟩,(mem_filter.mp hv).2⟩ : Ridge T a))
    (fun v _ ↦ mem_filter.mpr ⟨mem_univ _,erase_subset v s⟩) ?_ ?_ (fun _ _ ↦ rfl)
  · intro v hv w hw e
    have eq : s.erase v = s.erase w := congrArg (fun z : Ridge T a ↦ z.val.val) e
    by_contra hne
    have hmem := mem_erase.mpr (show v ≠ w ∧ v ∈ s from ⟨hne,(mem_filter.mp hv).1⟩)
    rw [← eq] at hmem
    exact notMem_erase v s hmem
  · intro j hj
    have hlt : j.val.val ⊆ s := (mem_filter.mp hj).2
    have hjc := (mem_filter.mp j.val.property).2
    have hcard : s.card = j.val.val.card + 1 := by unfold s; omega
    obtain ⟨v,hv,hv'⟩ := exists_eq_insert_iff.mpr ⟨hlt,hcard.symm⟩
    have hu : s.erase v = j.val.val := by simp [← hv',hv]
    refine ⟨v,mem_filter.mpr ⟨?_,by rw [hu]; exact j.property⟩,Subtype.ext (Subtype.ext hu)⟩
    rw [← hv']
    exact mem_insert_self _ _

include o in
theorem cycle (y : H T a) (t : Finset V) (ht : m a.val ⊆ t) :
    total g (chain g m a y) t = 0 := by
  rw [chain,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,terms o _ t ht,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h : ∑ i : Index T a, (if j.val.val ⊆ i.val.val then array a y i else 0) = 0 :=
    (B7Rows.test _).mp ((B7Rows.equiv _ _ _ y).property) j
  suffices he : (∑ i : Index T a, array a y i * (if j.val.val ⊆ i.val.val then lift g m j.val.val t else 0)) =
      (∑ i : Index T a, (if j.val.val ⊆ i.val.val then array a y i else 0)) * lift g m j.val.val t by
    rw [he,h,zero_mul]
  rw [sum_mul]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul]

theorem equal_facet {i j : Index T a} (h : i.val.val ⊆ j.val.val) : i = j := by
  have hi := (mem_filter.mp i.val.property).2
  have hj := (mem_filter.mp j.val.property).2
  exact Subtype.ext (Subtype.ext (eq_of_subset_of_card_le h (by omega)))

include o in
theorem over_facet (y : H T a) (i : Index T a) (t : Finset V) (ht : m i.val.val ⊆ t) :
    chain g m a y t = array a y i * lift g m i.val.val t := by
  rw [chain,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rfl
  intro j _ hj
  have hi' := (mem_filter.mp i.val.property).1
  have hj' := (mem_filter.mp j.val.property).1
  have he : ¬ t ⊆ m j.val.val := fun e ↦ hj (equal_facet ((o.mono hi' hj').mp (ht.trans e))).symm
  simp [(lifted o hj').1 t he]

include o in
theorem at_facet (y : H T a) (i : Index T a) :
    chain g m a y (m i.val.val) = array a y i := by
  rw [over_facet o y i _ Subset.rfl,leading o (mem_filter.mp i.val.property).1,mul_one]

include o in
theorem support {X : Finset (Finset V)} (hX : IsComplex X) (hm : ∀ s ∈ T, m s ∈ X)
    (y : H T a) {t : Finset V} (ht : t ∉ X) : chain g m a y t = 0 := by
  rw [chain,Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  have hi := (mem_filter.mp i.val.property).1
  have he : ¬ t ⊆ m i.val.val := fun e ↦ ht (hX.2 _ (hm _ hi) t e)
  simp [(lifted o hi).1 t he]

set_option pp.fullNames true
end B7OrbitCycle
end
end

section

noncomputable section
open Finset F1 B7Rel B7Tate
namespace B7End
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M)

theorem lifting (h : ∀ (a : Face T) (y : H T a), ∃ x : M a, ∀ i : Index T a,
    D.move (b := facet i) i.property x = 0 ↔ array a y i = 0) : Tests D := by
  let L (a : Face T) (y : H T a) := (h a y).choose
  have r (a : Face T) (y : H T a) (i : Index T a) : readings D a (L a y) i = array a y i :=
    bit ((zero_iff D _ _).trans ((h a y).choose_spec i))
  have bi (a : Face T) : Function.Bijective (L a) := by
    have hi : Function.Injective (L a) := by
      intro y z e
      apply ext
      intro i
      rw [← r,← r,e]
    let e := (D.size a).some
    have : Finite (H T a) := Finite.of_injective (array a) (fun _ _ hy ↦ ext (congrFun hy))
    have hsur := (Finite.injective_iff_bijective.mp (e.injective.comp hi)).2
    refine ⟨hi,fun x ↦ ?_⟩
    obtain ⟨y,hy⟩ := hsur (e x)
    exact ⟨y,e.injective hy⟩
  constructor
  · intro a x hx
    obtain ⟨y,rfl⟩ := (bi a).2 x
    obtain ⟨z,hz⟩ := (bi a).2 0
    rw [← hz]
    apply congrArg (L a)
    apply ext
    intro i
    rw [← r,← r,hz,map_zero,(zero_iff D _ i).mpr (hx i)]
    rfl
  · intro a x t
    obtain ⟨y,rfl⟩ := (bi a).2 x
    simp only [r]
    exact (B7Rows.test _).mp ((B7Rows.equiv _ _ _ y).property) t

set_option pp.fullNames true
end B7End
end
end

section

noncomputable section
open Finset F1 B7Rel B7End B7Tate B7Exact B7Lift B7Spin B7Cut
namespace B7Smith
variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W]
  {X : Finset (Finset V)} {T : Finset (Finset W)} {p : ℤ}
  {B : Face T → Type} [∀ s, AddCommGroup (B s)] [∀ s, Module k (B s)]
  {P : Presentation X p B} {g : Equiv.Perm V} {m : Finset W → Finset V}

structure System (P : Presentation X p B) (g : Equiv.Perm V) (m : Finset W → Finset V) : Prop where
  orbits : B7Carrier.Orbits g T m
  marks : ∀ a, (P.mark a).val = m a.val
  gen : ∀ s, (P.gen.f s).val = s.val.map g.toEmbedding
  covers : ∀ s ∈ X, s.map g.toEmbedding = s → ∃ t ∈ T, m t = s
  ambient : IsComplex X
  link : ∀ a, IsComplex (F1.link X (P.mark a).val)
  cap : dim X ≤ p
  vanish : ∀ a, Below X (P.mark a).val p

variable (S : System P g m)
include S in
theorem squared (s : Face X) : P.gen.f (P.gen.f s) = s := by
  apply Subtype.ext
  rw [S.gen,S.gen,B7Cone.over g S.orbits.inv]

abbrev C (P : Presentation X p B) (a : Face T) := R X (P.mark a)
abbrev mixed (a : Face T) := complex P.gen (squared S) (P.stable a) S.ambient (S.link a)
abbrev tip (a : Face T) := top P a (squared S) S.ambient (S.link a)
abbrev D (a : Face T) := B7Total.D (mixed S a)
abbrev put (a : Face T) := B7Total.point (mixed S a) (tip S a)

include S in
theorem supported (s : Finset W) (hs : s ∈ T) : m s ∈ X := by
  rw [← show (P.mark ⟨s,hs⟩).val = m s from S.marks _]
  exact (P.mark _).property

include S in
theorem bound (a : Face T) : B7Total.Bounded (mixed S a) p :=
  bounded _ _ _ _ _ S.cap (S.vanish a)

theorem representative (a : Face T) (y : H T a) :
    ∃ x : LinearMap.ker (norm (P.op a)), ∃ z : ∀ i, C P a i,
      put S a x.val = cut (P.mark a) (B7OrbitCycle.chain g m a y) - D S a z := by
  let v := cut (P.mark a) (B7OrbitCycle.chain g m a y)
  have hv : D S a v = 0 := by
    funext i t
    exact (coefficient (x := B7OrbitCycle.chain g m a y) P.gen (squared S) (P.stable a) S.ambient (S.link a) S.gen
      (fun _ ht ↦ B7OrbitCycle.support S.orbits S.ambient (supported S) y ht) t).trans
      (B7OrbitCycle.cycle S.orbits y _ (by rw [← S.marks a]; exact t.property))
  obtain ⟨x,z,hz⟩ := B7Total.represent (mixed S a) (tip S a) (bound S a) v
    (fun i _ ↦ by exact congrFun hv i)
  have hx : x ∈ LinearMap.ker (norm (P.op a)) := by
    rw [LinearMap.mem_ker]
    apply B7Total.point_inj (mixed S a) (tip S a)
    rw [sends_norm (B7Total.intertwines _ _),hz,map_sub,map_zero]
    exact (show D S a v - D S a (D S a z) = 0 by
      rw [hv,B7Total.squared,sub_zero])
  exact ⟨⟨x,hx⟩,z,hz⟩

theorem project_point {a b : Face T} (h : a.val ⊆ b.val) (x : B a) :
    project (P.mono h) (put S a x) = put S b (P.project h x) := by
  funext i t
  change put S a x i (down (P.mono h) t) = _
  by_cases hi : i = p
  · subst i
    rw [put,put,B7Total.here,B7Total.here]
    exact (P.proj h x t).symm
  · rw [put,put,B7Total.away _ _ _ hi,B7Total.away _ _ _ hi]
    rfl

theorem restricted {a b : Face T} (h : a.val ⊆ b.val) {x : B a} {z : ∀ i, C P a i}
    {v : B7Cone.A V} (hz : put S a x = cut (P.mark a) v - D S a z) :
    put S b (P.project h x) = cut (P.mark b) v - D S b (project (P.mono h) z) := by
  rw [← project_point S h,hz,map_sub]
  exact congrArg (fun u ↦ cut (P.mark b) v - u)
    (B7Cut.natural P.gen (squared S) (P.stable a) (P.stable b) S.ambient
      (S.link a) (S.link b) (P.mono h) z)

def rank (P : Presentation X p B) (b : Face T) := ((P.mark b).val.card:ℤ) - 1
def self (P : Presentation X p B) (b : Face T) : I X (P.mark b).val (rank P b) :=
  ⟨⟨(P.mark b).val,mem_filter.mpr ⟨(P.mark b).property,by unfold rank; omega⟩⟩,Subset.rfl⟩

include S in
theorem no_fixed {a : Face T} (i : Index T a) (j : ℤ) (hj : rank P (facet i) < j)
    (s : I X (P.mark (facet i)).val j) : index P.gen (P.stable (facet i)) s ≠ s := by
  intro he
  have eq : s.val.val.map g.toEmbedding = s.val.val :=
    (S.gen (B7Lift.face (a := P.mark (facet i)) s)).symm.trans
      ((congrArg (fun z : Face X ↦ z.val) (index_face P.gen (P.stable (facet i)) s)).symm.trans
        (congrArg (fun u : I X (P.mark (facet i)).val j ↦ u.val.val) he))
  obtain ⟨t,ht,ht'⟩ := S.covers _ (mem_filter.mp s.val.property).1 eq
  have hh : (facet i).val ⊆ t := (S.orbits.mono (facet i).property ht).mp (by
    rw [ht',← S.marks (facet i)]
    exact s.property)
  have hc := (mem_filter.mp i.val.property).2
  unfold F1.dim at hc
  have hle : t.card ≤ T.sup card := le_sup ht
  have ht2 : t = (facet i).val := (eq_of_subset_of_card_le hh (by
    change t.card ≤ i.val.val.card; omega)).symm
  rw [ht2,← S.marks (facet i)] at ht'
  have he' := (mem_filter.mp s.val.property).2
  unfold rank at hj
  rw [ht'] at hj
  omega

theorem detect {a : Face T} (i : Index T a) (y : H T a)
    {z : ∀ j, C P (facet i) j}
    (h : D S (facet i) z = cut (P.mark (facet i)) (B7OrbitCycle.chain g m a y)) :
    array a y i = 0 := by
  have hh : ∀ j, rank P (facet i) < j → D S (facet i) z j = 0 := by
    intro j hj
    rw [h]
    funext t
    have hs : m i.val.val ⊆ t.val.val := by
      rw [← show (P.mark (facet i)).val = m i.val.val from S.marks _]
      exact t.property
    have hn : ¬ t.val.val ⊆ m i.val.val := by
      intro he
      have hle := card_le_card he
      have hc := (mem_filter.mp t.val.property).2
      unfold rank at hj
      rw [S.marks] at hj
      change ((m i.val.val).card:ℤ) - 1 < j at hj
      omega
    change B7OrbitCycle.chain g m a y t.val.val = 0
    rw [B7OrbitCycle.over_facet S.orbits y i _ hs,
      (B7Carrier.lifted S.orbits (facet i).property).1 _ hn,mul_zero]
  have hs : index P.gen (P.stable (facet i)) (self P (facet i)) = self P (facet i) := by
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (fun z : Face X ↦ z.val)
      (index_face P.gen (P.stable (facet i)) (self P (facet i)))).trans
      (congrArg (fun z : Face X ↦ z.val) (P.stable (facet i)))
  have hz := B7Detect.zero P.gen (squared S) (P.stable (facet i)) S.ambient (S.link (facet i))
    S.cap (no_fixed S i) z hh _ hs
  rw [← B7OrbitCycle.at_facet S.orbits y i,← show (P.mark (facet i)).val = m i.val.val from S.marks _]
  exact (congrFun (congrFun h _ ) (self P (facet i))).symm.trans hz

set_option pp.fullNames true
end B7Smith
end
end

section

noncomputable section
open Finset F1 B7Rel B7End B7Tate B7Exact B7Lift B7Spin B7Cut
namespace B7Smith
variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W]
  {X : Finset (Finset V)} {T : Finset (Finset W)} {p : ℤ}
  {B : Face T → Type} [∀ s, AddCommGroup (B s)] [∀ s, Module k (B s)]
  {P : Presentation X p B} {g : Equiv.Perm V} {m : Finset W → Finset V}
  (S : System P g m)

theorem class_zero {M : Type} [AddCommGroup M] [Module k M] {a : Action M}
    (x : LinearMap.ker (norm a)) : cls a x = 0 ↔ ∃ v, norm a v = x.val :=
  Submodule.Quotient.mk_eq_zero (images a)

theorem point_norm (b : Face T) (v : B b) :
    D S b (put S b v) = put S b (norm (P.op b) v) :=
  (sends_norm (B7Total.intertwines (mixed S b) (tip S b)) v).symm

theorem point_zero (b : Face T) (x : LinearMap.ker (norm (P.op b))) (z : ∀ i, C P b i)
    (h : put S b x.val = D S b z) : cls (P.op b) x = 0 := by
  apply B7Total.injective (mixed S b) (tip S b) (bound S b)
  rw [map_zero]
  change cls _ (onFixed (B7Total.intertwines (mixed S b) (tip S b)) x) = 0
  exact (class_zero _).mpr ⟨z,h.symm⟩

include S in
theorem lift_cycle (a : Face T) (y : H T a) :
    ∃ v : U P a, ∀ i : Index T a,
      (data P).move (b := facet i) i.property v = 0 ↔ array a y i = 0 := by
  obtain ⟨x,z,hz⟩ := representative S a y
  refine ⟨cls _ x,fun i ↦ ?_⟩
  let b := facet i
  let h : a.val ⊆ b.val := i.property
  let u := onFixed (B7Lift.equiv P h) x
  let f := project (P.mono h) z
  let w := B7OrbitCycle.chain g m a y
  have he : put S b u.val = cut (P.mark b) w - D S b f := restricted S h hz
  change cls (P.op b) u = 0 ↔ _
  constructor
  · intro hc
    obtain ⟨v,hv⟩ := (class_zero u).mp hc
    apply detect S i y (z := put S b v + f)
    change D S b (put S b v + f) = cut (P.mark b) w
    rw [map_add,point_norm,hv,he,sub_add_cancel]
  · intro hc
    have hw : cut (P.mark b) w = 0 := by
      funext j t
      have ht : m i.val.val ⊆ t.val.val := by
        rw [← show (P.mark b).val = m i.val.val from S.marks b]
        exact t.property
      change B7OrbitCycle.chain g m a y t.val.val = 0
      rw [B7OrbitCycle.over_facet S.orbits y i _ ht,hc,zero_mul]
    apply point_zero S b u (-f)
    rw [he,hw,zero_sub,map_neg]

include S in
theorem tests : Tests (data P) := lifting _ (lift_cycle S)

def compare : Family (U P) := assemble (data P) (tests S)

theorem naturality : Natural (data P) (compare S) := B7End.commutes _ _

theorem central {r : Rename T} (u : Symmetry (data P) r) (a : Face T) (x : U P a) :
    compare S (r.f a) (u.iso a x) = renameTop r a (compare S a x) :=
  equivariant _ _ (naturality S) u a x

set_option pp.fullNames true
end B7Smith
end
end

section

noncomputable section
open Finset F16 F18 LTJ HXLTJAux B7End B7Geo
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1200000
namespace B7Atom
variable {Q : CoxFactor} {F : Refl} {w : Q.G} {g : Equiv.Perm (Vt Q)}
  (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hi : ∀ v, g (g v) = v)

abbrev At (Q : CoxFactor) := AtomOf (CPFVtx Q.B)

def unionOf (g : Equiv.Perm (Vt Q)) (s : Finset (At Q)) : Finset (Vt Q) :=
  univ.filter (fun v ↦ psi0 Q (LCTRO.orbit g v) ∈ s)

theorem membership {s : Finset (At Q)} {v : Vt Q} :
    v ∈ unionOf g s ↔ psi0 Q (LCTRO.orbit g v) ∈ s := by
  simp [unionOf]

theorem mark_eq (a : Orb Q F w) : (mark hg a).val = unionOf g a.val := by
  ext x
  rw [membership]
  constructor
  · intro h
    have hO := B7Relative.orbit_of_member (member hg a) h
    rw [← B7Geo.image hg a]
    exact mem_map.mpr ⟨_,hO,rfl⟩
  · intro h
    rw [← B7Geo.image hg a] at h
    obtain ⟨s,hs,he⟩ := mem_map.mp h
    have e := (psi0 Q).injective he
    subst s
    exact B7Relative.member_subset_union hs (mem_orbit.mpr Equiv.Perm.SameCycle.rfl)

include hi in
theorem pair (x y : Vt Q) : y ∈ LCTRO.orbit g x ↔ y = x ∨ y = g x := by
  rw [mem_orbit]
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Or.inl (by simp)
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with e|e
      · exact Or.inr (congrArg g e)
      · exact Or.inl ((congrArg g e).trans (hi x))
  · rintro (rfl|rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl

include hi hg in
theorem remove (s : Finset (At Q)) (hs : s ∈ T Q F w) (v : At Q) (hv : v ∈ s) :
    ∃ a, a ∉ unionOf g (s.erase v) ∧ g a ∉ unionOf g (s.erase v) ∧
    unionOf g s = insert a (insert (g a) (unionOf g (s.erase v))) := by
  let b : Orb Q F w := ⟨s,hs⟩
  have hv' : v ∈ (B7Geo.lift hg b).map (psi0 Q) := by rw [B7Geo.image]; exact hv
  obtain ⟨O,hO,rfl⟩ := mem_map.mp hv'
  obtain ⟨⟨a,rfl⟩,_⟩ := mem_atomsT.mp ((mem_KT.mp (member hg b)).1 hO)
  have he (x : Vt Q) :
      psi0 Q (LCTRO.orbit g x) = psi0 Q (LCTRO.orbit g a) ↔ x = a ∨ x = g a := by
    rw [(psi0 Q).injective.eq_iff,← pair hi a x]
    constructor
    · intro e
      rw [← e]
      exact (pair hi _ _).mpr (Or.inl rfl)
    · intro e
      rcases (pair hi _ _).mp e with rfl|rfl
      · rfl
      · ext y
        rw [pair hi,pair hi,hi,or_comm]
  refine ⟨a,?_,?_,?_⟩
  · rw [membership]; exact notMem_erase _ _
  · rw [membership,(he (g a)).mpr (Or.inr rfl)]
    exact notMem_erase _ _
  ext x
  rw [membership,mem_insert,mem_insert,membership,mem_erase]
  by_cases e : psi0 Q (LCTRO.orbit g x) = psi0 Q (LCTRO.orbit g a)
  · exact iff_of_true (e.symm ▸ hv) (Or.imp_right Or.inl ((he x).mp e))
  · have h := mt (he x).mpr e
    exact ⟨fun hmem ↦ Or.inr (Or.inr ⟨e,hmem⟩),by
      rintro (ha|ha|hmem)
      · exact (h (Or.inl ha)).elim
      · exact (h (Or.inr ha)).elim
      · exact hmem.2⟩

include hi hg in
theorem orbits (ht : F1.IsComplex (T Q F w)) :
    B7Carrier.Orbits g (T Q F w) (unionOf g) where
  inv := hi
  down := ht.2
  stable s hs := by
    rw [← show (mark hg ⟨s,hs⟩).val = unionOf g s from mark_eq hg _]
    exact B7Relative.union_stable (member hg _)
  mono := by
    intro s t hs ht'
    rw [← show (mark hg ⟨s,hs⟩).val = unionOf g s from mark_eq hg _,
      ← show (mark hg ⟨t,ht'⟩).val = unionOf g t from mark_eq hg _]
    exact B7Geo.order hg
  empty := by ext x; simp [membership]
  step := remove hg hi

set_option pp.fullNames true
end B7Atom
end
end

section

noncomputable section
open Finset F16 F18 LTJ HXLTJAux B7End B7Geo B7Actual B7Tate
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5500
namespace B7Diagram
variable {Q : CoxFactor} {F : Refl} {w u : Q.G} {g : Equiv.Perm (Vt Q)}
  (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hw : w*w=1)

theorem orbit_complex (Q : CoxFactor) (F : Refl) (w : Q.G) :
    F1.IsComplex (T Q F w) := by
  have h : F1.IsCM (T Q F w) := SHCM.unitProof_SHCM.{0,0}.2.1 _ _
    (ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w)
  exact h.1

include hg in
theorem covers (s : Finset (Vt Q)) (hs : s ∈ Xc Q) (he : s.map g.toEmbedding = s) :
    ∃ t ∈ T Q F w, B7Atom.unionOf g t = s := by
  obtain ⟨A,ha,hu⟩ := (B7Z.unique_mark hs he).exists
  have ht : A.map (psi0 Q) ∈ T Q F w := by
    unfold T
    rw [kfw_eq_map Q F w g hg]
    exact mem_map.mpr ⟨A,ha,rfl⟩
  let a : Orb Q F w := ⟨_,ht⟩
  have hA : B7Geo.lift hg a = A := Finset.map_injective (psi0 Q) (B7Geo.image hg a)
  refine ⟨_,ht,?_⟩
  change B7Atom.unionOf g a.val = s
  rw [← B7Atom.mark_eq hg a]
  exact (congrArg LCTRO.U hA).trans hu

theorem align {X Y : Type} {d e : DecidableEq X} {r : DecidableEq Y}
    {u : Equiv.Perm X} {T : Finset (Finset Y)} {m : Finset Y → Finset X}
    (ho : @B7Carrier.Orbits X Y d r u T m) :
    @B7Carrier.Orbits X Y e r u T m := by
  have he : d = e := Subsingleton.elim d e
  subst e
  exact ho

theorem system : B7Smith.System (presentation hg hw) g (B7Atom.unionOf g) where
  orbits := align (B7Atom.orbits hg (B7Object.invol hg hw).twice (orbit_complex Q F w))
  marks := B7Atom.mark_eq hg
  gen _ := rfl
  covers := covers hg
  ambient := B7Z.complex Q
  link a := (good hg a).link
  cap := le_of_eq (eq_sub_iff_add_eq.mpr (HXG1DAux.xc_dim Q))
  vanish := by
    intro a j hj
    have hh := (B7Orbit.link_data (HXG1DAux.xc_shellable Q) (mark hg a).property).2.2.2
    have hdim : F1.dim (Xc Q) = p Q := eq_sub_iff_add_eq.mpr (HXG1DAux.xc_dim Q)
    rw [hdim] at hh
    exact hh j (ne_of_lt hj)

theorem verified : Tests (diagram hg hw) := B7Smith.tests (system hg hw)
def comparison : Family (U hg hw) := assemble (diagram hg hw) (verified hg hw)
theorem natural : Natural (diagram hg hw) (comparison hg hw) :=
  B7End.commutes (diagram hg hw) (verified hg hw)

theorem inclusion {a b : Orb Q F w} (h : a.val ⊆ b.val) (x : U hg hw a) :
    comparison hg hw b (B7Binary.arrow B7Z.weight (model hg a).reads (model hg b).reads
      (B7Parking.facet_action_apply hg (member hg a))
      (B7Parking.facet_action_apply hg (member hg b)) (B7Parking.involution_period hg hw)
      ((B7Geo.order hg).mpr h) x) =
    B7Rel.arrow k (T Q F w) (F1.dim (T Q F w)) h (comparison hg hw a x) :=
  natural hg hw h x

theorem centralizer (hu : u*w=w*u) (a : Orb Q F w) (x : U hg hw a) :
    comparison hg hw ((translate hg hu).f a) ((transport hg hw hu).iso a x) =
    renameTop (translate hg hu) a (comparison hg hw a x) :=
  canonical hg hw hu (natural hg hw) a x

theorem evaluation (a : Orb Q F w) (x : U hg hw a) (i : Index (T Q F w) a) :
    array a (comparison hg hw a x) i = 0 ↔
      (diagram hg hw).move (b := facet i) i.property x = 0 := by
  rw [forced (diagram hg hw) (natural hg hw)]
  exact zero_iff _ _ _

theorem theoremC (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w*w=1) :
    ∃ (g : Equiv.Perm (Vt Q)) (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v),
    ∃! e : Family (U hg hw), Natural (diagram hg hw) e ∧
      ∀ (u : Q.G) (hu : u*w=w*u) (a : Orb Q F w) (x : U hg hw a),
        e ((translate hg hu).f a) ((transport hg hw hu).iso a x) =
          renameTop (translate hg hu) a (e a x) := by
  obtain ⟨g,hg⟩ := exists_g Q F w
  exact ⟨g,hg,(characterization hg hw).mpr (verified hg hw)⟩

set_option pp.fullNames true
end B7Diagram
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct
namespace B7Poly
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) (hT : IsComplex T)

def verts (T : Finset (Finset V)) := T.biUnion id
abbrev Vertex (T : Finset (Finset V)) := {x // x ∈ verts T}
abbrev Ring (T : Finset (Finset V)) := MvPolynomial (Vertex T) k

def variableOf (T : Finset (Finset V)) (v : V) : Ring T :=
  if h : v ∈ verts T then MvPolynomial.X ⟨v,h⟩ else 0

theorem variable_eq (a : Face T) (v : V) (hv : v ∈ a.val) :
    variableOf T v = MvPolynomial.X (⟨v,mem_biUnion.mpr ⟨_,a.property,hv⟩⟩ : Vertex T) :=
  dif_pos (show v ∈ verts T from mem_biUnion.mpr ⟨_,a.property,hv⟩)

theorem constant_zero (T : Finset (Finset V)) (v : V) :
    MvPolynomial.constantCoeff (variableOf T v) = 0 := by
  unfold variableOf
  split <;> simp

abbrev Terms (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)] :=
  ∀ a, Ring T ⊗[k] M a

def sub (hT : IsComplex T) (b : Face T) (s : Finset V) (h : s ⊆ b.val) : Face T :=
  ⟨s,hT.2 b.val b.property s h⟩

def fromFace (hT : IsComplex T) (b : Face T) (x : Terms M) (s : Finset V) (h : s ⊆ b.val) :
    Ring T ⊗[k] M b :=
  (D.move (a := sub hT b s h) (b := b) h).baseChange (Ring T) (x (sub hT b s h))

def boundary (hT : IsComplex T) : Terms M →ₗ[Ring T] Terms M where
  toFun x b := ∑ v ∈ b.val, variableOf T v • fromFace D hT b x (b.val.erase v) (erase_subset _ _)
  map_add' x y := by
    funext b
    simp only [Pi.add_apply,fromFace,map_add,smul_add,sum_add_distrib]
  map_smul' r x := by
    funext b
    simp only [Pi.smul_apply,fromFace,map_smul,smul_sum,RingHom.id_apply]
    exact sum_congr rfl (fun v _ ↦ smul_comm _ _ _)

theorem step {a b c : Face T} (h : a.val ⊆ b.val) (j : b.val ⊆ c.val)
    (x : Ring T ⊗[k] M a) :
    (D.move j).baseChange (Ring T) ((D.move h).baseChange (Ring T) x) =
      (D.move (h.trans j)).baseChange (Ring T) x := by
  have he : (D.move j).comp (D.move h) = D.move (h.trans j) := LinearMap.ext (D.trans h j)
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,he]

theorem boundary_apply (b : Face T) (x : Terms M) :
    boundary D hT x b = ∑ v ∈ b.val, variableOf T v •
      fromFace D hT b x (b.val.erase v) (erase_subset _ _) := rfl

theorem sameSource (b : Face T) (x : Terms M) {s t : Finset V} (h : s ⊆ b.val) (j : t ⊆ b.val)
    (he : s = t) : fromFace D hT b x s h = fromFace D hT b x t j := by
  subst t
  rfl

theorem squared (x : Terms M) : boundary D hT (boundary D hT x) = 0 := by
  funext b
  let f (v w : V) := (variableOf T v * variableOf T w) •
    fromFace D hT b x ((b.val.erase v).erase w) ((erase_subset _ _).trans (erase_subset _ _))
  let q (v w : V) := if v=w then 0 else f v w
  have hq : ∑ v ∈ b.val, ∑ w ∈ b.val, q v w = 0 := by
    apply B7Cone.paired
    · intro v w
      by_cases e : v=w
      · rw [e]
      simp only [q,ite_eq_right e,ite_eq_right (Ne.symm e),f,mul_comm (variableOf T v)]
      have hd : (b.val.erase v).erase w = (b.val.erase w).erase v := by
        ext u; simp [and_left_comm]
      exact congrArg ((variableOf T w * variableOf T v) • ·) (sameSource D hT b x _ _ hd)
    · intro v; simp [q]
  rw [boundary_apply]
  change _ = (0 : Ring T ⊗[k] M b)
  rw [← hq]
  apply sum_congr rfl
  intro v hv
  rw [← add_sum_erase b.val (q v) hv, show q v v = 0 by simp [q],zero_add]
  unfold fromFace
  rw [boundary_apply,map_sum,smul_sum]
  apply sum_congr rfl
  intro w hw
  rw [map_smul,smul_smul]
  have hn : v ≠ w := (ne_of_mem_erase hw).symm
  rw [show q v w = f v w by simp [q,hn]]
  exact congrArg ((variableOf T v * variableOf T w) • ·)
    (step D (a := sub hT (sub hT b _ (erase_subset v b.val)) _ (erase_subset w (b.val.erase v)))
      (b := sub hT b _ (erase_subset v b.val)) (c := b) (erase_subset w (b.val.erase v))
      (erase_subset v b.val) _)

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct
namespace B7Poly
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) (hT : IsComplex T)

abbrev Fac (T : Finset (Finset V)) := ↥(faces T (dim T))
abbrev Rid (T : Finset (Finset V)) := ↥(faces T (dim T-1))

abbrev topFace (f : Fac T) : Face T := ⟨f.val,(mem_filter.mp f.property).1⟩
abbrev ridge (r : Rid T) : Face T := ⟨r.val,(mem_filter.mp r.property).1⟩
abbrev one (f : Fac T) : Index T (topFace f) := ⟨f,Subset.rfl⟩

def monomial (T : Finset (Finset V)) (s : Finset V) : Ring T :=
  ∏ v ∈ verts T \ s, variableOf T v

theorem product (a : Face T) (v : V) (hv : v ∈ a.val) :
    monomial T (a.val.erase v) = monomial T a.val * variableOf T v := by
  have hm : v ∈ verts T := mem_biUnion.mpr ⟨_,a.property,hv⟩
  have he : verts T \ a.val.erase v = insert v (verts T \ a.val) := by
    ext x
    by_cases e : x = v
    · simp [e,hm]
    simp [e]
  rw [monomial,he,prod_insert (by simp [hv]),mul_comm]
  rfl

def coefficient (a : Face T) (i : Index T a) : (Ring T ⊗[k] M a) →ₗ[Ring T] Ring T :=
  (TensorProduct.AlgebraTensorModule.rid k (Ring T) (Ring T)).toLinearMap.comp
    (((LinearMap.proj i).comp (readings D a)).baseChange (Ring T))

theorem pure (a : Face T) (i : Index T a) (r : Ring T) (x : M a) :
    coefficient D a i (r ⊗ₜ[k] x) = readings D a x i • r := by
  rw [coefficient,LinearMap.comp_apply,LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe,TensorProduct.AlgebraTensorModule.rid_tmul]
  rfl

theorem along_cover {a b : Face T} (h : a.val ⊆ b.val) (i : Index T b)
    (x : Ring T ⊗[k] M a) :
    coefficient D b i ((D.move h).baseChange (Ring T) x) =
      coefficient D a (B7Rel.down h i) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r x => rw [LinearMap.baseChange_tmul,pure,pure,restrict_readings]

def entry (a : Face T) (f : Fac T) (x : Ring T ⊗[k] M a) : Ring T :=
  if h : a.val ⊆ f.val then coefficient D a ⟨f,h⟩ x else 0

def augmentation : Terms M →ₗ[Ring T] Ring T :=
  ∑ f : Fac T, monomial T f.val •
    ((coefficient D (topFace f) (one f)).comp (LinearMap.proj (topFace f)))

theorem augment_apply (x : Terms M) : augmentation D x =
    ∑ f : Fac T, monomial T f.val * coefficient D (topFace f) (one f) (x (topFace f)) := by
  simp [augmentation,LinearMap.sum_apply]

theorem facet_generator (f : Fac T) (x : M (topFace f)) (hx : x ≠ 0) :
    augmentation D (Pi.single (topFace f) ((1 : Ring T) ⊗ₜ[k] x)) =
      monomial T f.val := by
  rw [augment_apply,sum_eq_single_of_mem f (mem_univ _),Pi.single_eq_same,pure]
  · have he : readings D (topFace f) x (one f) = 1 := by
      apply bit
      rw [zero_iff]
      change D.move (Subset.refl (topFace f).val) x = 0 ↔ _
      rw [D.same]
      simp [hx]
    rw [he,one_smul,mul_one]
  · intro g _ h
    have hn : topFace g ≠ topFace f := fun e ↦ h (Subtype.ext (congrArg
      (fun z : Face T ↦ z.val) e))
    rw [Pi.single_eq_of_ne hn,map_zero,mul_zero]

theorem ridge_sum (ht : Tests D) (r : Rid T) (x : Ring T ⊗[k] M (ridge r)) :
    ∑ f : Fac T, entry D (ridge r) f x = 0 := by
  have he : ∑ i : Index T (ridge r), coefficient D (ridge r) i x = 0 := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,sum_add_distrib,hx,hy,add_zero]
    | tmul c x =>
      have h := ht.rows (ridge r) x ⟨r,Subset.rfl⟩
      have hs : ∑ i : Index T (ridge r), readings D (ridge r) x i = 0 := by
        refine (sum_congr rfl (fun i _ ↦ (ite_eq_left i.property).symm)).trans h
      simp only [pure,← sum_smul,hs,zero_smul]
  rw [← he]
  symm
  let s := univ.filter fun f : Fac T ↦ r.val ⊆ f.val
  have hf : ∑ f : Fac T, entry D (ridge r) f x = ∑ f ∈ s, entry D (ridge r) f x := by
    symm
    exact sum_subset (filter_subset _ _) (fun f _ h ↦
      dif_neg (fun hle ↦ h (mem_filter.mpr ⟨mem_univ _,hle⟩)))
  rw [hf]
  refine sum_bij (fun i _ ↦ i.val) (fun i _ ↦ mem_filter.mpr ⟨mem_univ _,i.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun f h ↦ ⟨⟨f,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩) ?_
  intro i _
  rw [entry,dif_pos i.property]

theorem at_facet (x : Terms M) (f : Fac T) :
    monomial T f.val * coefficient D (topFace f) (one f) (boundary D hT x (topFace f)) =
    ∑ r : Rid T, monomial T r.val * entry D (ridge r) f (x (ridge r)) := by
  rw [boundary_apply,map_sum,mul_sum]
  let s := univ.filter fun r : Rid T ↦ r.val ⊆ f.val
  have hef : ∑ r : Rid T, monomial T r.val * entry D (ridge r) f (x (ridge r)) =
      ∑ r ∈ s, monomial T r.val * entry D (ridge r) f (x (ridge r)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r _ h
    rw [entry,dif_neg (fun e ↦ h (mem_filter.mpr ⟨mem_univ _,e⟩)),mul_zero]
  rw [hef]
  have hfc := (mem_filter.mp f.property).2
  have hr (v) (hv : v ∈ f.val) : f.val.erase v ∈ faces T (dim T - 1) := by
    have hc := card_erase_add_one hv
    exact mem_filter.mpr ⟨hT.2 f.val (topFace f).property _ (erase_subset _ _),by omega⟩
  refine sum_bij (fun v hv ↦ (⟨f.val.erase v,hr v hv⟩ : Rid T))
    (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _,erase_subset _ _⟩) ?_ ?_ ?_
  · intro v hv w hw he
    exact erase_injOn f.val hv hw (congrArg Subtype.val he)
  · intro r h
    have hr' := (mem_filter.mp r.property).2
    obtain ⟨v,hv,e⟩ := exists_eq_insert_iff.mpr ⟨(mem_filter.mp h).2,by omega⟩
    refine ⟨v,by rw [← e]; exact mem_insert_self _ _,Subtype.ext ?_⟩
    change f.val.erase v = _
    simp [← e,hv]
  · intro v hv
    let a := sub hT (topFace f) (f.val.erase v) (erase_subset _ _)
    have hh : a.val ⊆ f.val := erase_subset _ _
    change monomial T f.val * coefficient D (topFace f) (one f)
      (variableOf T v • (D.move (a := a) (b := topFace f) hh).baseChange (Ring T) (x a)) =
      monomial T ((topFace f).val.erase v) * entry D a f (x a)
    rw [map_smul,smul_eq_mul,along_cover,entry,dif_pos hh,product _ v hv,mul_assoc]
    rfl

theorem augmented (ht : Tests D) (x : Terms M) : augmentation D (boundary D hT x) = 0 := by
  rw [augment_apply]
  simp_rw [at_facet D hT x]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [← mul_sum,ridge_sum D ht,mul_zero]

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct
namespace B7Poly
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M)

def dualIdeal (T : Finset (Finset V)) : Ideal (Ring T) :=
  Ideal.span (Set.range (fun f : Fac T ↦ monomial T f.val))

include D in
theorem nonzero (f : Fac T) : ∃ x : M (topFace f), x ≠ 0 := by
  have hr : (fun _ : Index T (topFace f) ↦ (1:k)) ∈
      LinearMap.ker (B7Rows.row T f.val (dim T)) := by
    apply (B7Rows.test _).mpr
    intro t
    have hi := (mem_filter.mp t.val.property).2
    have hj := (mem_filter.mp f.property).2
    have := card_le_card t.property
    omega
  let e := (D.size (topFace f)).some.trans (B7Rows.equiv T f.val (dim T))
  obtain ⟨x,hx⟩ := e.surjective ⟨_,hr⟩
  refine ⟨x,fun h ↦ ?_⟩
  rw [h,map_zero] at hx
  exact zero_ne_one (congrFun (congrArg Subtype.val hx) (one f))

theorem image_ideal :
    LinearMap.range (augmentation D) = (dualIdeal T : Submodule (Ring T) (Ring T)) := by
  change LinearMap.range (augmentation D) =
    Submodule.span (Ring T) (Set.range (fun f : Fac T ↦ monomial T f.val))
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [augment_apply]
    apply Submodule.sum_mem
    intro f _
    rw [mul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self f))
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    obtain ⟨x,hx⟩ := nonzero D f
    exact ⟨_,facet_generator D f x hx⟩

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct
namespace B7Poly
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  {D : Data M} (hT : IsComplex T)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
abbrev RelSpace (T : Finset (Finset V)) (a : Face T) : Type := H T a

def relative (T : Finset (Finset V)) : Data (RelSpace T) where
  move h := B7Rel.arrow k T (dim T) h
  same _ x := by simp only [B7Rel.arrow_id,LinearMap.id_apply]
  trans := by
    intro a b c h j z
    rw [← LinearMap.comp_apply,B7Rel.arrow_comp]
  size _ := ⟨LinearEquiv.refl _ _⟩

def change (e : Family M) : Terms M ≃ₗ[Ring T] Terms (RelSpace T) :=
  LinearEquiv.piCongrRight (fun a ↦ (e a).baseChange k (Ring T) _ _)

variable {e : Family M} (he : Natural D e)
include he in
theorem along {a b : Face T} (h : a.val ⊆ b.val) (x : Ring T ⊗[k] M a) :
    (e b).baseChange k (Ring T) _ _ ((D.move h).baseChange (Ring T) x) =
    ((relative T).move h).baseChange (Ring T) ((e a).baseChange k (Ring T) _ _ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r x =>
    simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul,he h]
    rfl

include he in
theorem transport (x : Terms M) :
    change e (boundary D hT x) = boundary (relative T) hT (change e x) := by
  funext b
  change (e b).baseChange k (Ring T) _ _ (boundary D hT x b) = _
  rw [boundary_apply,boundary_apply,map_sum]
  apply sum_congr rfl
  intro v _
  rw [map_smul]
  exact congrArg (variableOf T v • ·) (along he
    (a := sub hT b _ (erase_subset v b.val)) (b := b) (erase_subset v b.val) _)

def degree (a : Face T) : ℕ := T.sup card - a.val.card

def Piece (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
    (j : ℕ) : Submodule (Ring T) (Terms M) where
  carrier := {x | ∀ a, degree a ≠ j → x a = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy a ha
    rw [Pi.add_apply,hx a ha,hy a ha,add_zero]
  smul_mem' := by
    intro r x hx a ha
    rw [Pi.smul_apply,hx a ha,smul_zero]

theorem lower (D : Data M) {j : ℕ} (x : Terms M) (hx : x ∈ Piece M (j+1)) :
    boundary D hT x ∈ Piece M j := by
  intro b hb
  rw [boundary_apply]
  apply sum_eq_zero
  intro v hv
  have hne : degree (sub hT b _ (erase_subset v b.val)) ≠ j+1 := by
    have hle : b.val.card ≤ T.sup card := le_sup b.property
    have hc := card_erase_add_one hv
    unfold degree at hb ⊢
    change T.sup card - (b.val.erase v).card ≠ _
    omega
  rw [fromFace,hx _ hne,map_zero,smul_zero]

theorem bottom (D : Data M) (x : Terms M) (hx : x ∈ Piece M 0) :
    boundary D hT x = 0 := by
  funext b
  rw [boundary_apply]
  apply sum_eq_zero
  intro v hv
  have hne : degree (sub hT b _ (erase_subset v b.val)) ≠ 0 := by
    have hle : b.val.card ≤ T.sup card := le_sup b.property
    have hc := card_erase_add_one hv
    change T.sup card - (b.val.erase v).card ≠ _
    omega
  rw [fromFace,hx _ hne,map_zero,smul_zero]

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct Pointwise
namespace B7Poly
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

abbrev Level (T : Finset (Finset V)) (j : ℕ) := {a : Face T // degree a = j}
abbrev LevelTerms (j : ℕ) := ∀ a : Level T j, Ring T ⊗[k] M a.val

def sectionMap (j : ℕ) : Piece M j →ₗ[Ring T] LevelTerms M j where
  toFun x a := x.val a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pieceEquiv (j : ℕ) : Piece M j ≃ₗ[Ring T] LevelTerms M j := by
  apply LinearEquiv.ofBijective (sectionMap M j)
  constructor
  · intro x y h
    apply Subtype.ext
    funext a
    by_cases ha : degree a = j
    · exact congrFun h ⟨a,ha⟩
    rw [x.property a ha,y.property a ha]
  · intro x
    let y : Terms M := fun a ↦ if h : degree a = j then x ⟨a,h⟩ else 0
    have hy : y ∈ Piece M j := fun a ha ↦ dif_neg ha
    refine ⟨⟨y,hy⟩,?_⟩
    funext a
    change y a.val = x a
    exact dif_pos a.property

theorem freePiece (j : ℕ) : Module.Free (Ring T) (Piece M j) :=
  Module.Free.of_equiv (pieceEquiv M j).symm

variable {M} (D : Data M) (hT : IsComplex T)

def delta (j : ℕ) : Piece M (j+1) →ₗ[Ring T] Piece M j where
  toFun x := ⟨boundary D hT x.val,lower hT D x.val x.property⟩
  map_add' _ _ := Subtype.ext (map_add (boundary D hT) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (boundary D hT) _ _)

theorem zeroComp (j : ℕ) (x : Piece M (j+2)) : delta D hT j (delta D hT (j+1) x) = 0 :=
  Subtype.ext (squared D hT x.val)

theorem positive (x : Terms M) (a : Face T) :
    boundary D hT x a ∈ RingHom.ker (MvPolynomial.constantCoeff : Ring T →+* k) •
      (⊤ : Submodule (Ring T) (Ring T ⊗[k] M a)) := by
  rw [boundary_apply]
  apply Submodule.sum_mem
  intro v hv
  apply Submodule.smul_mem_smul
  · exact RingHom.mem_ker.mpr (constant_zero T v)
  exact Submodule.mem_top

def epsilon : Piece M 0 →ₗ[Ring T] Ring T := (augmentation D).comp (Piece M 0).subtype

theorem first (ht : Tests D) (x : Piece M 1) : epsilon D (delta D hT 0 x) = 0 :=
  augmented D hT ht x.val

theorem range_epsilon :
    LinearMap.range (epsilon D) = (dualIdeal T : Submodule (Ring T) (Ring T)) := by
  rw [← image_ideal D]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  rintro _ ⟨x,rfl⟩
  let y : Terms M := fun a ↦ if degree a = 0 then x a else 0
  have hy : y ∈ Piece M 0 := fun a ha ↦ ite_eq_right ha
  refine ⟨⟨y,hy⟩,?_⟩
  change augmentation D y = _
  rw [augment_apply,augment_apply]
  apply sum_congr rfl
  intro f _
  have he : degree (topFace f) = 0 := by
    have hh := (mem_filter.mp f.property).2
    unfold dim at hh
    change T.sup card - f.val.card = 0
    omega
  rw [show y (topFace f) = x (topFace f) from ite_eq_left he]

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F16 F18 LTJ B7End B7Geo B7Actual B7Tate B7Poly
open scoped TensorProduct Pointwise
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5500
namespace B7Resolution
variable {Q : CoxFactor} {F : Refl} {w : Q.G} {g : Equiv.Perm (Vt Q)}
  (hg : ∀ x, (g x : CPFVtx Q.B) = Tmap Q.chi F w x)
  (hw : w*w=1)

abbrev P (i : ℕ) := Piece (U hg hw) i
abbrev d (i : ℕ) := delta (diagram hg hw) (B7Diagram.orbit_complex Q F w) i
abbrev aug := epsilon (diagram hg hw)

theorem free (i : ℕ) : Module.Free (B7Poly.Ring (T Q F w)) (P hg hw i) :=
  freePiece (U hg hw) i

theorem squared (i : ℕ) (x : P hg hw (i+2)) :
    d hg hw i (d hg hw (i+1) x) = 0 :=
  zeroComp (diagram hg hw) (B7Diagram.orbit_complex Q F w) i x

theorem incidence (i : ℕ) (x : P hg hw (i+1)) (b : Orb Q F w) :
    (d hg hw i x).val b = ∑ v ∈ b.val, variableOf (T Q F w) v •
      fromFace (diagram hg hw) (B7Diagram.orbit_complex Q F w) b x.val (b.val.erase v)
        (erase_subset _ _) := rfl

theorem comparison (i : ℕ) (x : P hg hw (i+1)) :
    B7Poly.change (B7Diagram.comparison hg hw) (d hg hw i x).val =
    boundary (relative (T Q F w)) (B7Diagram.orbit_complex Q F w)
      (B7Poly.change (B7Diagram.comparison hg hw) x.val) :=
  B7Poly.transport (B7Diagram.orbit_complex Q F w) (B7Diagram.natural hg hw) x.val

theorem augmented (x : P hg hw 1) : aug hg hw (d hg hw 0 x) = 0 :=
  B7Poly.first (diagram hg hw) (B7Diagram.orbit_complex Q F w) (B7Diagram.verified hg hw) x

theorem image : LinearMap.range (aug hg hw) =
    (dualIdeal (T Q F w) : Submodule (B7Poly.Ring (T Q F w)) (B7Poly.Ring (T Q F w))) :=
  range_epsilon (diagram hg hw)

theorem generator (f : Fac (T Q F w)) (x : U hg hw (topFace f)) (hx : x ≠ 0) :
    augmentation (diagram hg hw)
      (Pi.single (topFace f) ((1 : B7Poly.Ring (T Q F w)) ⊗ₜ[k] x)) =
      monomial (T Q F w) f.val :=
  facet_generator (diagram hg hw) f x hx

set_option pp.fullNames true
end B7Resolution
end
end

section

open Finset F1 F1.Chain
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {B t s : Finset V} {v : V}

def Allowed (B t s : Finset V) := B ⊆ s ∧ s ⊆ t

def d (B : Finset V) (x : Finset V → A) (s : Finset V) : A :=
  ∑ w ∈ s \ B, F1.sign s w • x (s.erase w)

def contract (v : V) (x : Finset V → A) (s : Finset V) : A :=
  if v ∈ s then 0 else F1.sign s v • x (insert v s)

theorem local_d {x y : Finset V → A} (h : ∀ a, Allowed B t a → x a = y a)
    (hs : Allowed B t s) : d B x s = d B y s := by
  apply sum_congr rfl
  intro w hw
  have hn := (mem_sdiff.mp hw).2
  have he : B ⊆ s.erase w := by
    intro u hu
    exact mem_erase.mpr ⟨fun e ↦ hn (e ▸ hu),hs.1 hu⟩
  rw [h _ ⟨he,(erase_subset _ _).trans hs.2⟩]

theorem local_contract (hv : v ∈ t) {x y : Finset V → A}
    (h : ∀ a, Allowed B t a → x a = y a)
    (hs : Allowed B t s) : contract v x s = contract v y s := by
  unfold contract
  rw [h _ ⟨hs.1.trans (subset_insert _ _),insert_subset hv hs.2⟩]

theorem paired (S : Finset V) (f : V → V → A)
    (h : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = -f w v) :
    ∑ v ∈ S, ∑ w ∈ S.erase v, f v w = 0 := by
  let g : V → V → A := fun v w ↦ if v = w then 0 else f v w
  have he (v) (hv : v ∈ S) : ∑ w ∈ S.erase v, f v w = ∑ w ∈ S, g v w := by
    rw [← add_sum_erase S (g v) hv]
    simp only [g,ite_true,zero_add]
    exact sum_congr rfl fun w hw ↦ (ite_eq_right (ne_of_mem_erase hw).symm).symm
  rw [sum_congr rfl he, ← sum_product']
  apply sum_involution (fun z _ ↦ Prod.swap z)
  · rintro ⟨a,b⟩ hm
    change g a b + g b a = 0
    by_cases e : a = b
    · simp [g,e]
    simp only [g,ite_eq_right e,ite_eq_right (Ne.symm e)]
    rw [h a (mem_product.mp hm).1 b (mem_product.mp hm).2 e,neg_add_cancel]
  · rintro ⟨a,b⟩ _ hn e
    have : b = a := congrArg Prod.fst e
    subst b
    exact hn (show g a a = 0 by simp [g])
  · intro z hm
    exact mem_product.mpr ⟨(mem_product.mp hm).2,(mem_product.mp hm).1⟩
  · intro z _
    rfl

theorem squared (B : Finset V) (x : Finset V → A) (s : Finset V) : d B (d B x) s = 0 := by
  let f (v w : V) := (F1.sign s v * F1.sign (s.erase v) w) • x ((s.erase v).erase w)
  have h (v) (hv : v ∈ s \ B) :
      F1.sign s v • d B x (s.erase v) = ∑ w ∈ (s \ B).erase v, f v w := by
    have he : s.erase v \ B = (s \ B).erase v := by ext w; simp [and_assoc]
    simp only [d,he,smul_sum,smul_smul,f]
  rw [d,sum_congr rfl h]
  apply paired
  intro v hv w hw hne
  have he : (s.erase v).erase w = (s.erase w).erase v := by ext z; simp [and_left_comm]
  unfold f
  rw [he,sign_erase_swap s v w (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1 hne,neg_smul]

theorem mixed (hv : v ∉ s) {w : V} (hw : w ∈ s) :
    F1.sign s w * F1.sign (s.erase w) v =
      -(F1.sign s v * F1.sign (insert v s) w) := by
  have hn : v ≠ w := fun e ↦ hv (e ▸ hw)
  rcases lt_or_gt_of_ne hn with h | h
  · rw [sign_insert_of_lt s hv h,sign_erase_of_not_lt s hw (not_lt.2 h.le)]
    ring
  rw [sign_insert_of_not_lt s (not_lt.2 h.le),sign_erase_of_lt s hw h]
  ring

theorem contract_at (v : V) (x : Finset V → A) (s : Finset V) :
    contract v x s = if v ∈ s then 0 else F1.sign s v • x (insert v s) := rfl

theorem d_at (B : Finset V) (x : Finset V → A) (s : Finset V) :
    d B x s = ∑ w ∈ s \ B, F1.sign s w • x (s.erase w) := rfl

theorem contracts (hv : v ∉ B) (x : Finset V → A) (s : Finset V) :
    d B (contract v x) s + contract v (d B x) s = x s := by
  by_cases hs : v ∈ s
  · rw [contract_at v (d B x),ite_eq_left hs,add_zero,d,
      sum_eq_single_of_mem v (mem_sdiff.mpr ⟨hs,hv⟩)]
    · rw [contract,ite_eq_right (notMem_erase _ _),insert_erase hs,
        sign_erase_of_not_lt s hs (lt_irrefl v),smul_smul,Chain.sign_mul_self,one_smul]
    intro w _ hw
    rw [contract,ite_eq_left (mem_erase.mpr ⟨hw.symm,hs⟩),smul_zero]
  have he : insert v s \ B = insert v (s \ B) := by
    ext z
    by_cases e : z = v
    · simp [e,hv]
    simp [e]
  have hn : v ∉ s \ B := fun h ↦ hs (mem_sdiff.mp h).1
  rw [contract_at v (d B x),ite_eq_right hs,d_at B x,he,sum_insert hn,
    sign_insert_self,erase_insert hs,smul_add,smul_smul,Chain.sign_mul_self,one_smul,
    add_left_comm,add_eq_left,d,smul_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro w hw
  have hw' := (mem_sdiff.mp hw).1
  have neq : v ≠ w := fun e ↦ hs (e ▸ hw')
  have hn' : v ∉ s.erase w := fun h ↦ hs (mem_erase.mp h).2
  rw [contract,ite_eq_right hn',erase_insert_of_ne neq,smul_smul,smul_smul,
    mixed hs hw',neg_smul,neg_add_cancel]

theorem strict (h : B ⊂ t) (x : Finset V → A) (hx : ∀ s, Allowed B t s → d B x s = 0) :
    ∃ y : Finset V → A, ∀ s, Allowed B t s → d B y s = x s := by
  obtain ⟨v,hv,hb⟩ := exists_of_ssubset h
  refine ⟨contract v x,fun s hs ↦ ?_⟩
  have hz := hx (insert v s) ⟨hs.1.trans (subset_insert _ _),insert_subset hv hs.2⟩
  have hh := contracts hb x s
  rw [contract_at v (d B x),hz,smul_zero,ite_self,add_zero] at hh
  exact hh

theorem diagonal (x : Finset V → A) (hs : Allowed t t s) : s = t ∧ d t x s = 0 := by
  have e := Subset.antisymm hs.2 hs.1
  exact ⟨e,by simp [e,d]⟩

theorem impossible_interval (h : ¬ B ⊆ t) : ¬ Allowed B t s := fun hs ↦ h (hs.1.trans hs.2)

set_option pp.fullNames true
end B7Strand
end

section

noncomputable section
open Finset
open scoped Classical
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {B t s : Finset V}
  {x : Finset V → Finset V → A} {i j : ℕ}

abbrev Table (V A : Type*) := Finset V → Finset V → A

def Good (T : Finset (Finset V)) (B : Finset V) (i j : ℕ) (t s : Finset V) :=
  t ∈ T ∧ Allowed B t s ∧ s.card = i ∧ t.card = j

def cell (T : Finset (Finset V)) (B : Finset V) (i j : ℕ) (x : Table V A) :=
  ∀ t s, ¬ Good T B i j t s → x t s = 0

theorem cell_add {y : Table V A} (hx : cell T B i j x) (hy : cell T B i j y) :
    cell T B i j (x + y) := by
  intro t s h
  rw [Pi.add_apply,Pi.add_apply,hx t s h,hy t s h,add_zero]

def horizontal (T : Finset (Finset V)) (B : Finset V) :
    Table V A →+ Table V A where
  toFun z t s := if t ∈ T ∧ Allowed B t s then d B (z t) s else 0
  map_zero' := by funext t s; simp [d]
  map_add' := by
    intro x y
    funext t s
    by_cases h : t ∈ T ∧ Allowed B t s
    · simp [h,d,smul_add,sum_add_distrib]
    simp [h]

theorem h_apply (T : Finset (Finset V)) (B : Finset V) (z : Table V A)
    (t s : Finset V) : horizontal T B z t s =
      if t ∈ T ∧ Allowed B t s then d B (z t) s else 0 := rfl

theorem h_square (T : Finset (Finset V)) (B : Finset V) (x : Table V A) :
    horizontal T B (horizontal T B x) = 0 := by
  funext t s
  rw [h_apply]
  split
  · rename_i hs
    have h (a) (ha : Allowed B t a) : horizontal T B x t a = d B (x t) a := by
      rw [h_apply,ite_eq_left ⟨hs.1,ha⟩]
    exact (local_d h hs.2).trans (squared B (x t) s)
  rfl

theorem erase_allowed (hs : Allowed B t s) {v : V} (hv : v ∈ s \ B) :
    Allowed B t (s.erase v) := by
  refine ⟨?_,(erase_subset _ _).trans hs.2⟩
  intro w hw
  exact mem_erase.mpr ⟨fun e ↦ (mem_sdiff.mp hv).2 (e ▸ hw),hs.1 hw⟩

theorem image (hx : cell T B i j x) : cell T B (i+1) j (horizontal T B x) := by
  intro t s hn
  rw [h_apply]
  split
  · rename_i hs
    apply sum_eq_zero
    intro v hv
    have h : ¬ Good T B i j t (s.erase v) := by
      intro he
      exact hn ⟨hs.1,hs.2,(card_erase_add_one (mem_sdiff.mp hv).1).symm.trans
        (congrArg (·+1) he.2.2.1),he.2.2.2⟩
    rw [hx _ _ h,smul_zero]
  rfl

theorem primitive (hx : cell T B i j x) (hi : i < j ∨ B.card < j) (hz : horizontal T B x = 0)
    (t : Finset V) : ∃ y : Finset V → A, ∀ s, Allowed B t s → d B y s = x t s := by
  by_cases ht : t ∈ T
  · by_cases hbt : B ⊂ t
    · apply strict hbt
      intro s hs
      have hh := congrFun (congrFun hz t) s
      rw [h_apply,ite_eq_left ⟨ht,hs⟩] at hh
      exact hh
    refine ⟨0,fun s hs ↦ ?_⟩
    have he : B = t := Subset.antisymm (hs.1.trans hs.2)
      (by by_contra hn; exact hbt ⟨hs.1.trans hs.2,hn⟩)
    have es : s = t := Subset.antisymm hs.2 (he ▸ hs.1)
    have hn : ¬ Good T B i j t s := by
      intro hh
      have h1 := hh.2.2.1
      have h2 := hh.2.2.2
      have h3 : B.card = t.card := congrArg card he
      rw [es] at h1
      omega
    rw [hx _ _ hn]
    simp [d]
  refine ⟨0,fun s _ ↦ ?_⟩
  rw [hx _ _ (fun h ↦ ht h.1)]
  simp [d]

theorem exact_rows (hx : cell T B (i+1) j x) (hi : i+1 < j ∨ B.card < j) (hz : horizontal T B x = 0) :
    ∃ y, cell T B i j y ∧ horizontal T B y = x := by
  choose z hz' using primitive hx hi hz
  let y : Table V A := fun t s ↦ if Good T B i j t s then z t s else 0
  have hy : cell T B i j y := fun _ _ h ↦ ite_eq_right h
  refine ⟨y,hy,?_⟩
  funext t s
  by_cases hs : Good T B (i+1) j t s
  · rw [h_apply,ite_eq_left ⟨hs.1,hs.2.1⟩,← hz' t s hs.2.1]
    apply sum_congr rfl
    intro v hv
    have he : Good T B i j t (s.erase v) := by
      have hc := card_erase_add_one (mem_sdiff.mp hv).1
      have hm := hs.2.2.1
      exact ⟨hs.1,erase_allowed hs.2.1 hv,by omega,hs.2.2.2⟩
    rw [show y t (s.erase v) = z t (s.erase v) from ite_eq_left he]
  rw [image hy _ _ hs,hx _ _ hs]

theorem first_column (hx : cell T B 0 j x) (hi : 0 < j) (hz : horizontal T B x = 0) :
    x = 0 := by
  funext t s
  by_cases hs : Good T B 0 j t s
  · obtain ⟨y,hy⟩ := primitive hx (Or.inl hi) hz t
    rw [← hy s hs.2.1]
    simp [d,card_eq_zero.mp hs.2.2.1]
  exact hx _ _ hs

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {B : Finset V} {D : ℕ}

structure Column (T : Finset (Finset V)) (B : Finset V) (D : ℕ)
    (v : Table V A →+ Table V A) : Prop where
  square : ∀ x, v (v x) = 0
  anti : ∀ x, v (horizontal T B x) = -horizontal T B (v x)
  lower : ∀ {i j x}, cell T B i (j+1) x → cell T B i j (v x)
  exact : ∀ {i j x}, j < D → cell T B i j x → v x = 0 →
    ∃ y, cell T B i (j+1) y ∧ v y = x

variable {v : Table V A →+ Table V A} (c : Column T B D v)
include c

theorem fill {i j : ℕ} {x : Table V A} (hi : i+1 < j) (hj : j ≤ D)
    (hx : cell T B (i+1) j x) (hv : v x = 0) (hh : horizontal T B x = 0) :
    ∃ y, cell T B i j y ∧ v y = 0 ∧ horizontal T B y = x := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨y,hy,he⟩ := exact_rows hx (Or.inl hi) hh
      refine ⟨y,hy,first_column (c.lower hy) (by omega) ?_,he⟩
      have h := c.anti y
      rw [he,hv] at h
      exact neg_eq_zero.mp h.symm
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨y,hy,he⟩ := exact_rows hx (Or.inl hi) hh
      have h := c.anti y
      rw [he,hv] at h
      obtain ⟨u,hu,huv,huh⟩ := ih (j := j) (by omega) (by omega)
        (c.lower hy) (c.square y) (neg_eq_zero.mp h.symm)
      obtain ⟨z,hz,hzv⟩ := c.exact (by omega) hu huv
      refine ⟨y + horizontal T B z,cell_add hy (image hz),?_,?_⟩
      · rw [map_add,c.anti,hzv,huh,add_neg_cancel]
      rw [map_add,h_square,he,add_zero]

theorem positive {i : ℕ} {x : Table V A} (hi : i+1 < D)
    (hx : cell T B (i+1) D x) (hv : v x = 0) (hh : horizontal T B x = 0) :
    ∃ y, cell T B i D y ∧ v y = 0 ∧ horizontal T B y = x :=
  fill c hi le_rfl hx hv hh

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {B : Finset V} {D i : ℕ}
  {x : Table V A} {v : Table V A →+ Table V A}

def mass (T : Finset (Finset V)) (x : Table V A) : A := ∑ t ∈ T, x t t

def Edge (T : Finset (Finset V)) (B : Finset V) (v : Table V A →+ Table V A) : Prop :=
  ∀ {j x}, cell T B j (j+1) x → ∀ s ∈ T,
    v x s s = (-1:ℤ)^j • ∑ t ∈ T, ∑ w ∈ t,
      if t.erase w = s then F1.sign t w • x t s else 0

theorem diag_h (hx : cell T B i (i+1) x) {t : Finset V} (ht : t ∈ T) :
    horizontal T B x t t = ∑ w ∈ t, F1.sign t w • x t (t.erase w) := by
  rw [h_apply]
  split
  · rename_i hs
    apply sum_subset (sdiff_subset)
    intro w hw hn
    have h0 : ¬ Good T B i (i+1) t (t.erase w) := by
      intro he
      exact hn (mem_sdiff.mpr ⟨hw,fun hb ↦ notMem_erase w t (he.2.1.1 hb)⟩)
    rw [hx _ _ h0,smul_zero]
  rename_i hs
  symm
  apply sum_eq_zero
  intro w _
  have h0 : ¬ Good T B i (i+1) t (t.erase w) := by
    intro he
    exact hs ⟨ht,he.2.1.1.trans (erase_subset _ _),Subset.rfl⟩
  rw [hx _ _ h0,smul_zero]

variable (hT : ∀ t ∈ T, ∀ s, s ⊆ t → s ∈ T) (e : Edge T B v)
include hT e in
theorem transfer_mass (hx : cell T B i (i+1) x) :
    mass T (v x) = (-1:ℤ)^i • mass T (horizontal T B x) := by
  unfold mass
  rw [sum_congr rfl (e hx),← smul_sum,sum_comm]
  apply congrArg ((-1:ℤ)^i • ·)
  apply sum_congr rfl
  intro t ht
  rw [diag_h hx ht,sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [sum_eq_single_of_mem (t.erase w) (hT _ ht _ (erase_subset _ _)),ite_eq_left rfl]
  intro s _ hn
  exact ite_eq_right hn.symm

theorem small (hi : i ≤ B.card) (hx : cell T B i i x) (h : mass T x = 0) : x = 0 := by
  have same (t s : Finset V) (hs : Good T B i i t s) : B = t ∧ B = s :=
    ⟨eq_of_subset_of_card_le (hs.2.1.1.trans hs.2.1.2) (hs.2.2.2.le.trans hi),
      eq_of_subset_of_card_le hs.2.1.1 (hs.2.2.1.le.trans hi)⟩
  funext t s
  by_cases hs : Good T B i i t s
  · obtain ⟨ht,he⟩ := same t s hs
    have hst : s = t := he.symm.trans ht
    rw [hst]
    rw [mass,sum_eq_single_of_mem t hs.1] at h
    · exact h
    intro u _ hn
    exact hx u u fun h' ↦ hn ((same u u h').1.symm.trans ht)
  exact hx _ _ hs

theorem diag_closed (hx : cell T B i i x) : horizontal T B x = 0 := by
  funext t s
  apply image hx
  intro he
  have : s.card ≤ t.card := card_le_card he.2.1.2
  rw [he.2.2.1,he.2.2.2] at this
  omega

include hT e in
theorem last (c : Column T B D v) (hi : i+1 ≤ D) (hx : cell T B (i+1) (i+1) x)
    (hv : v x = 0) (hm : mass T x = 0) :
    ∃ y, cell T B i (i+1) y ∧ v y = 0 ∧ horizontal T B y = x := by
  induction i generalizing x with
  | zero =>
    by_cases h : B.card < 1
    · obtain ⟨y,hy,he⟩ := exact_rows hx (Or.inr h) (diag_closed hx)
      have hz := transfer_mass hT e hy
      rw [he,hm,smul_zero] at hz
      exact ⟨y,hy,small (Nat.zero_le _) (c.lower hy) hz,he⟩
    have hh := small (le_of_not_gt h) hx hm
    exact ⟨0,fun _ _ _ ↦ rfl,map_zero _,(map_zero _).trans hh.symm⟩
  | succ i ih =>
    by_cases h : B.card < i+1+1
    · obtain ⟨y,hy,he⟩ := exact_rows hx (Or.inr h) (diag_closed hx)
      have hz := transfer_mass hT e hy
      rw [he,hm,smul_zero] at hz
      obtain ⟨u,hu,huv,huh⟩ := ih (by omega) (c.lower hy) (c.square y) hz
      obtain ⟨z,ha,hb⟩ := c.exact (by omega) hu huv
      refine ⟨y + horizontal T B z,cell_add hy (image ha),?_,?_⟩
      · rw [map_add,c.anti,hb,huh,add_neg_cancel]
      rw [map_add,h_square,he,add_zero]
    have hh := small (le_of_not_gt h) hx hm
    exact ⟨0,fun _ _ _ ↦ rfl,map_zero _,(map_zero _).trans hh.symm⟩

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset F1.Chain
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {t : Finset V}
def entry (u t : Finset V) : ℤ :=
  ∑ w ∈ u, if u.erase w = t then F1.sign u w else 0

def coface (T : Finset (Finset V)) (t : Finset V) : (Finset V → A) →+ A where
  toFun x := ∑ u ∈ T, entry u t • x u
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,sum_add_distrib]

theorem coface_apply (T : Finset (Finset V)) (t : Finset V) (x : Finset V → A) :
    coface T t x = ∑ u ∈ T, ∑ w ∈ u,
      if u.erase w = t then F1.sign u w • x u else 0 := by
  change ∑ u ∈ T, entry u t • x u = _
  simp [entry,sum_smul,ite_smul]

theorem coface_congr {x y : Finset V → A} (h : ∀ u ∈ T, t ⊆ u → x u = y u) :
    coface T t x = coface T t y := by
  rw [coface_apply,coface_apply]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro w hw
  by_cases he : u.erase w = t
  · rw [h u hu (he ▸ erase_subset _ _)]
  rw [ite_eq_right he,ite_eq_right he]

variable (hT : ∀ t ∈ T, ∀ s, s ⊆ t → s ∈ T)
include hT

theorem reorder (f : Finset V → ℤ) (x : Finset V → A) :
    ∑ t ∈ T, f t • coface T t x =
      ∑ u ∈ T, ∑ w ∈ u, (f (u.erase w) * F1.sign u w) • x u := by
  simp_rw [coface_apply,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [sum_eq_single_of_mem (u.erase w) (hT _ hu _ (erase_subset _ _)),
    ite_eq_left rfl,smul_smul]
  intro t _ hn
  rw [ite_eq_right hn.symm,smul_zero]

theorem coface_sq (x : Finset V → A) (t : Finset V) :
    coface T t (fun s ↦ coface T s x) = 0 := by
  change ∑ s ∈ T, entry s t • coface T s x = 0
  rw [reorder hT (fun s ↦ entry s t) x]
  apply sum_eq_zero
  intro u hu
  simp only [entry,sum_mul,sum_smul]
  apply paired
  intro v hv w hw hn
  have he : (u.erase v).erase w = (u.erase w).erase v := by ext z; simp [and_left_comm]
  rw [he]
  by_cases h : (u.erase w).erase v = t
  · rw [ite_eq_left h,ite_eq_left h,mul_comm _ (F1.sign u v),mul_comm _ (F1.sign u w),
      sign_erase_swap u v w hv hw hn,neg_smul]
  simp [h]

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset
open scoped Classical
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {B t s : Finset V}
  {x : Table V A} {D i j : ℕ}

def vertical (T : Finset (Finset V)) (B : Finset V) :
    Table V A →+ Table V A where
  toFun z t s := if t ∈ T ∧ Allowed B t s then
    (-1:ℤ)^s.card • coface T t (fun u ↦ z u s) else 0
  map_zero' := by
    funext t s
    have he : (fun u : Finset V ↦ (0 : Table V A) u s) = 0 := rfl
    simp only [he,map_zero,smul_zero,ite_self]
    rfl
  map_add' := by
    intro y z
    funext t s
    have he : (fun u ↦ (y + z) u s) = (fun u ↦ y u s) + (fun u ↦ z u s) := rfl
    simp only [he,map_add,smul_add]
    simp only [Pi.add_apply]
    split <;> simp

theorem v_apply (T : Finset (Finset V)) (B : Finset V) (z : Table V A)
    (t s : Finset V) : vertical T B z t s =
      if t ∈ T ∧ Allowed B t s then
        (-1:ℤ)^s.card • coface T t (fun u ↦ z u s) else 0 := rfl

theorem lower (hx : cell T B i (j+1) x) : cell T B i j (vertical T B x) := by
  intro t s hn
  rw [v_apply]
  split
  · rename_i hs
    suffices h : coface T t (fun u ↦ x u s) = 0 by rw [h,smul_zero]
    rw [coface_apply]
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro w hw
    split
    · rename_i he
      have h0 : ¬ Good T B i (j+1) u s := by
        intro hg
        have hc := card_erase_add_one hw
        rw [he,hg.2.2.2] at hc
        exact hn ⟨hs.1,hs.2,hg.2.2.1,by omega⟩
      rw [hx _ _ h0,smul_zero]
    rfl
  rfl

theorem v_square (hT : ∀ t ∈ T, ∀ s, s ⊆ t → s ∈ T) (B : Finset V) (x : Table V A) :
    vertical T B (vertical T B x) = 0 := by
  funext t s
  rw [v_apply]
  split
  · rename_i hs
    have he : coface T t (fun u ↦ vertical T B x u s) =
        coface T t ((-1:ℤ)^s.card • (fun u ↦ coface T u (fun a ↦ x a s))) := by
      apply coface_congr
      intro u hu htu
      rw [v_apply,ite_eq_left ⟨hu,hs.2.1,hs.2.2.trans htu⟩]
      rfl
    rw [he,map_zsmul,coface_sq hT,smul_zero,smul_zero]
    rfl
  rfl

theorem anti (T : Finset (Finset V)) (B : Finset V) (x : Table V A) :
    vertical T B (horizontal T B x) = -horizontal T B (vertical T B x) := by
  funext t s
  rw [v_apply,Pi.neg_apply,Pi.neg_apply,h_apply]
  split
  · rename_i hs
    have he : coface T t (fun u ↦ horizontal T B x u s) =
        coface T t (∑ w ∈ s \ B, F1.sign s w • (fun u ↦ x u (s.erase w))) := by
      apply coface_congr
      intro u hu htu
      rw [h_apply,ite_eq_left ⟨hu,hs.2.1,hs.2.2.trans htu⟩]
      simp only [d,Finset.sum_apply,Pi.smul_apply]
    rw [he,map_sum,smul_sum,d,← sum_neg_distrib]
    apply sum_congr rfl
    intro w hw
    have hc := card_erase_add_one (mem_sdiff.mp hw).1
    rw [v_apply,ite_eq_left ⟨hs.1,erase_allowed hs.2 hw⟩,map_zsmul,
      ← hc,pow_succ,mul_neg_one,neg_smul,smul_comm]
  exact (neg_zero).symm

theorem edge (T : Finset (Finset V)) (B : Finset V) :
    Edge T B (vertical T B : Table V A →+ Table V A) := by
  intro i z hz s hs
  rw [v_apply,← coface_apply T s (fun t ↦ z t s)]
  by_cases h : B ⊆ s ∧ s.card = i
  · rw [ite_eq_left ⟨hs,h.1,Subset.rfl⟩,h.2]
  have he : (fun t ↦ z t s) = 0 := by
    funext t
    exact hz t s (fun hg ↦ h ⟨hg.2.1.1,hg.2.2.1⟩)
  rw [he,map_zero,smul_zero,smul_zero,ite_self]

def BelowTop (T : Finset (Finset V)) (B : Finset V) (D : ℕ) (A : Type*) [AddCommGroup A] :=
  ∀ {i j} {x : Table V A}, j < D → cell T B i j x → vertical T B x = 0 →
    ∃ y, cell T B i (j+1) y ∧ vertical T B y = x

variable (hT : ∀ t ∈ T, ∀ s, s ⊆ t → s ∈ T) (hc : BelowTop T B D A)
include hT hc

theorem columns : Column T B D (vertical T B : Table V A →+ Table V A) where
  square := v_square hT B
  anti := anti T B
  lower := lower
  exact := hc

theorem strand (hi : i+1 < D) (hx : cell T B (i+1) D x)
    (hv : vertical T B x = 0) (hh : horizontal T B x = 0) :
    ∃ y, cell T B i D y ∧ vertical T B y = 0 ∧ horizontal T B y = x :=
  positive (columns hT hc) hi hx hv hh

theorem augmentation_kernel (he : i+1 = D) (hx : cell T B (i+1) (i+1) x)
    (hv : vertical T B x = 0) (hm : mass T x = 0) :
    ∃ y, cell T B i (i+1) y ∧ vertical T B y = 0 ∧ horizontal T B y = x :=
  last hT (edge T B) (columns hT hc) he.le hx hv hm

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset F1 B7Rel B7Tate
open scoped Classical
namespace B7Strand
set_option maxHeartbeats 1200000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {B s : Finset V} {x : Table V k} {i j : ℕ} {p q : ℤ}

def read (T : Finset (Finset V)) (x : Table V k) (s : Finset V) (p : ℤ) :
    B7Exact.C T s p := fun t ↦ x t.val.val s

theorem signs (n : ℕ) (x : k) : (-1:ℤ)^n • x = x := by
  rw [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,show -(1:k) = 1 by decide,
    one_pow,one_mul]

theorem deletion {t u : Finset V} (hc : t.card + 1 = u.card) (x : k) :
    (∑ w ∈ u, if u.erase w = t then F1.sign u w • x else 0) =
      if t ⊆ u then x else 0 := by
  by_cases h : t ⊆ u
  · obtain ⟨w,hw,he⟩ := exists_eq_insert_iff.mpr ⟨h,hc⟩
    have hm : w ∈ u := he ▸ mem_insert_self _ _
    have hh : u.erase w = t := by rw [← he,erase_insert hw]
    rw [ite_eq_left h,sum_eq_single_of_mem w hm,ite_eq_left hh,zsmul_eq_mul,
      B7Rows.sign,one_mul]
    intro z hz hn
    exact ite_eq_right (fun e ↦ hn (erase_injOn u hz hm (e.trans hh.symm)))
  rw [ite_eq_right h]
  exact sum_eq_zero fun z _ ↦ ite_eq_right (fun (e : u.erase z = t) ↦ h (e ▸ erase_subset z u))

theorem read_vertical (hx : cell T B i j x) (hs : B ⊆ s)
    (hj : (j:ℤ) = p+1) (hp : p = q+1) (t : I T s q) :
    vertical T B x t.val.val s = B7Exact.rows T s p q (read T x s p) t := by
  have ht := (mem_filter.mp t.val.property).2
  rw [v_apply,ite_eq_left ⟨(mem_filter.mp t.val.property).1,hs,t.property⟩,signs,
    coface_apply,B7Exact.rows_apply]
  let U := T.filter (fun u ↦ s ⊆ u ∧ u.card = j)
  let f (u : Finset V) := ∑ w ∈ u, if u.erase w = t.val.val then F1.sign u w • x u s else 0
  have hsum : ∑ u ∈ U, f u = ∑ u ∈ T, f u := by
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    have he : x u s = 0 := hx _ _ fun h ↦ hn (mem_filter.mpr ⟨hu,h.2.1.2,h.2.2.2⟩)
    simp [f,he]
  change ∑ u ∈ T, f u = _
  rw [← hsum]
  symm
  refine sum_bij (fun u _ ↦ u.val.val) ?_ ?_ ?_ ?_
  · intro u _
    have hm := mem_filter.mp u.val.property
    exact mem_filter.mpr ⟨hm.1,u.property,by have := hm.2; omega⟩
  · intro a _ b _ h
    exact Subtype.ext (Subtype.ext h)
  · intro u hu
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hu
    exact ⟨⟨⟨u,mem_filter.mpr ⟨h1,by omega⟩⟩,h2⟩,mem_univ _,rfl⟩
  · intro u _
    have h := (mem_filter.mp u.val.property).2
    exact (deletion (t := t.val.val) (u := u.val.val) (by omega) (x _ s)).symm

theorem binary (hT : IsComplex T)
    (hl : ∀ s ∈ T, IsComplex (link T s) ∧ B7Exact.Below T s (dim T)) (B : Finset V) :
    BelowTop T B (T.sup card) k := by
  intro i j x hj hx hv
  let l : ℤ := (j:ℤ)-1
  have hp : l < dim T := by unfold l dim; omega
  have hget (s : Finset V) : ∃ y : B7Exact.C T s (l+1),
      s ∈ T → B ⊆ s → B7Exact.rows T s (l+1) l y = read T x s l := by
    by_cases h : s ∈ T ∧ B ⊆ s
    · obtain ⟨hL,hz⟩ := hl s h.1
      have hr : B7Exact.rows T s l (l-1) (read T x s l) = 0 := by
        funext t
        rw [← read_vertical hx h.2 (by unfold l; omega) (by omega) t,hv]
        rfl
      obtain ⟨y,hy⟩ := B7Exact.fill hT hL hz hp _ hr
      exact ⟨y,fun _ _ ↦ hy⟩
    exact ⟨0,fun hs hb ↦ (h ⟨hs,hb⟩).elim⟩
  choose y hy using hget
  let z : Table V k := fun t s ↦ if h : Good T B i (j+1) t s then
    y s ⟨⟨t,mem_filter.mpr ⟨h.1,by have := h.2.2.2; unfold l; omega⟩⟩,h.2.1.2⟩ else 0
  have hz : cell T B i (j+1) z := fun _ _ h ↦ dite_eq_right h
  refine ⟨z,hz,?_⟩
  funext t s
  by_cases h : Good T B i j t s
  · have ht : t ∈ faces T l := mem_filter.mpr ⟨h.1,by have := h.2.2.2; unfold l; omega⟩
    let u : I T s l := ⟨⟨t,ht⟩,h.2.1.2⟩
    have he : read T z s (l+1) = y s := by
      funext a
      obtain ⟨ha,hc⟩ := mem_filter.mp a.val.property
      have hg : Good T B i (j+1) a.val.val s :=
        ⟨ha,⟨h.2.1.1,a.property⟩,h.2.2.1,by unfold l at hc; omega⟩
      change z a.val.val s = _
      unfold z
      rw [dite_eq_left hg]
    exact (read_vertical hz h.2.1.1 (p := l+1) (by unfold l; omega) rfl u).trans
      (by rw [he,hy s (hT.2 t h.1 s h.2.1.2) h.2.1.1]; rfl)
  rw [lower hz _ _ h,hx _ _ h]

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open F1 Finset F16 F18 B7Strand B7Tate
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
namespace B7Orbit
variable {Q : CoxFactor} {F : Refl} {w : Q.G}
  {B : Finset (AtomOf (CPFVtx Q.B))} {i : ℕ}
  {x : Table (AtomOf (CPFVtx Q.B)) k}

theorem tables (Q : CoxFactor) (F : Refl) (w : Q.G) (B : Finset (AtomOf (CPFVtx Q.B))) :
    IsComplex (orbit Q F w) ∧ BelowTop (orbit Q F w) B ((orbit Q F w).sup card) k := by
  have hs : SHL.Shellable (orbit Q F w) :=
    ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  have hc := (SHCM.unitProof_SHCM.{0,0}.2.1 _ _ hs).1
  refine ⟨hc,B7Strand.binary hc ?_ B⟩
  intro s h
  obtain ⟨_,hl,_,hz⟩ := link_data hs h
  exact ⟨hl,fun m hm ↦ hz m (ne_of_lt hm)⟩

theorem strand_exact (hi : i+1 < (orbit Q F w).sup card)
    (hx : cell (orbit Q F w) B (i+1) ((orbit Q F w).sup card) x)
    (hv : vertical (orbit Q F w) B x = 0) (hh : horizontal (orbit Q F w) B x = 0) :
    ∃ y, cell (orbit Q F w) B i ((orbit Q F w).sup card) y ∧
      vertical (orbit Q F w) B y = 0 ∧ horizontal (orbit Q F w) B y = x :=
  strand (tables Q F w B).1.2 (tables Q F w B).2 hi hx hv hh

theorem last_exact (hi : i+1 = (orbit Q F w).sup card)
    (hx : cell (orbit Q F w) B (i+1) (i+1) x)
    (hv : vertical (orbit Q F w) B x = 0) (hm : mass (orbit Q F w) x = 0) :
    ∃ y, cell (orbit Q F w) B i (i+1) y ∧ vertical (orbit Q F w) B y = 0 ∧
      horizontal (orbit Q F w) B y = x :=
  augmentation_kernel (tables Q F w B).1.2 (tables Q F w B).2 hi hx hv hm

theorem left_edge (hi : 0 < (orbit Q F w).sup card)
    (hx : cell (orbit Q F w) B 0 ((orbit Q F w).sup card) x)
    (hh : horizontal (orbit Q F w) B x = 0) : x = 0 :=
  first_column hx hi hh

theorem rank_zero (hx : cell (orbit Q F w) B 0 0 x)
    (hm : mass (orbit Q F w) x = 0) : x = 0 :=
  small (Nat.zero_le _) hx hm

set_option pp.fullNames true
end B7Orbit
end
end

section
attribute [-instance] MvPolynomial.instModuleSelf MvPolynomial.instModule

noncomputable section
open Finset MvPolynomial
open scoped TensorProduct
namespace B7Tensor
set_option maxHeartbeats 900000
variable {R σ M N : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def extract (b : σ →₀ ℕ) : MvPolynomial σ R ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp ((lcoeff R b).rTensor M)

theorem tmul (b : σ →₀ ℕ) (p : MvPolynomial σ R) (x : M) :
    extract b (p ⊗ₜ[R] x) = p.coeff b • x := by
  rw [extract,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe,TensorProduct.lid_tmul]
  rfl

theorem unit [DecidableEq σ] (a b : σ →₀ ℕ) (x : M) :
    extract b (monomial a 1 ⊗ₜ[R] x) = if a = b then x else 0 := by
  rw [tmul,coeff_monomial]
  split <;> simp

theorem expansion (x : MvPolynomial σ R ⊗[R] M) :
    ∃ S : Finset (σ →₀ ℕ), (∀ b, b ∉ S → extract b x = 0) ∧
      ∀ U : Finset (σ →₀ ℕ), S ⊆ U → (∑ b ∈ U, monomial b 1 ⊗ₜ[R] extract b x) = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨S,hs,hu⟩ := hx
    obtain ⟨T,ht,hv⟩ := hy
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro b hb
      rw [map_add,hs b (fun h ↦ hb (mem_union_left _ h)),
        ht b (fun h ↦ hb (mem_union_right _ h)),add_zero]
    intro U h
    simp only [map_add,TensorProduct.tmul_add,sum_add_distrib,
      hu U (subset_union_left.trans h),hv U (subset_union_right.trans h)]
  | tmul p x =>
    refine ⟨p.support, ?_, ?_⟩
    · intro b hb
      rw [tmul,notMem_support_iff.mp hb,zero_smul]
    intro U hu
    have he : (∑ b ∈ U, monomial b (p.coeff b)) = p :=
      (sum_subset hu (fun b _ hb ↦ by rw [notMem_support_iff.mp hb,monomial_zero])).symm.trans
        (as_sum p).symm
    calc
      _ = (∑ b ∈ U, monomial b (p.coeff b)) ⊗ₜ[R] x := by
        rw [TensorProduct.sum_tmul]
        apply sum_congr rfl
        intro b _
        rw [tmul,← TensorProduct.smul_tmul,smul_monomial,smul_eq_mul,mul_one]
      _ = _ := by rw [he]

theorem ext {x y : MvPolynomial σ R ⊗[R] M} (h : ∀ b, extract b x = extract b y) : x = y := by
  classical
  obtain ⟨S,_,hs⟩ := expansion x
  obtain ⟨T,_,ht⟩ := expansion y
  have he := hs (S ∪ T) subset_union_left
  simp_rw [h] at he
  exact he.symm.trans (ht _ subset_union_right)

theorem shifted (a b : σ →₀ ℕ) (x : MvPolynomial σ R ⊗[R] M) :
    extract (a+b) ((monomial a 1 : MvPolynomial σ R) • x) = extract b x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy]
  | tmul p x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,tmul,tmul,coeff_monomial_mul,one_mul]

theorem supported {a b : σ →₀ ℕ} (h : ¬a ≤ b) (x : MvPolynomial σ R ⊗[R] M) :
    extract b ((monomial a 1 : MvPolynomial σ R) • x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,add_zero]
  | tmul p x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,tmul,coeff_monomial_mul',ite_eq_right h,zero_smul]

theorem through (b : σ →₀ ℕ) (f : M →ₗ[R] N) (x : MvPolynomial σ R ⊗[R] M) :
    extract b (f.baseChange (MvPolynomial σ R) x) = f (extract b x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul p x => rw [LinearMap.baseChange_tmul,tmul,tmul,map_smul]

set_option pp.fullNames true
end B7Tensor
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly B7Tensor
open scoped TensorProduct
namespace B7Grade
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

abbrev Exp (T : Finset (Finset V)) := Vertex T →₀ ℕ

def step (T : Finset (Finset V)) (v : V) : Exp T :=
  if h : v ∈ verts T then Finsupp.single ⟨v,h⟩ 1 else 0

def shift (a : Face T) : Exp T := ∑ v ∈ verts T \ a.val, step T v

def missing (α : Exp T) : Finset V :=
  (verts T).filter fun v ↦ ∀ h : v ∈ verts T, α ⟨v,h⟩ = 0

theorem mono (a : Face T) :
    monomial T a.val = MvPolynomial.monomial (shift a) 1 := by
  rw [shift,MvPolynomial.monomial_sum_one]
  apply prod_congr rfl
  intro v hv
  have h := (mem_sdiff.mp hv).1
  rw [step,dif_pos h,variableOf,dif_pos h]
  rfl

theorem squarefree (a : Face T) (v : Vertex T) :
    shift a v = if v.val ∈ a.val then 0 else 1 := by
  rw [shift,Finsupp.finsetSum_apply]
  have hh (u) (hu : u ∈ verts T \ a.val) (hn : u ≠ v.val) : step T u v = 0 := by
    rw [step,dif_pos (mem_sdiff.mp hu).1,Finsupp.single_eq_of_ne]
    exact fun h ↦ hn (congrArg Subtype.val h.symm)
  by_cases h : v.val ∈ a.val
  · rw [ite_eq_left h]
    exact sum_eq_zero (fun u hu ↦ hh u hu (fun e ↦ (mem_sdiff.mp hu).2 (e.symm ▸ h)))
  rw [ite_eq_right h,sum_eq_single_of_mem v.val (mem_sdiff.mpr ⟨v.property,h⟩) hh,
    step,dif_pos v.property]
  exact Finsupp.single_eq_same

theorem fits (a : Face T) (α : Exp T) : shift a ≤ α ↔ missing α ⊆ a.val := by
  constructor
  · intro h v hv
    obtain ⟨hm,hz⟩ := mem_filter.mp hv
    by_contra hn
    have hh := h (⟨v,hm⟩ : Vertex T)
    rw [squarefree,ite_eq_right hn,hz hm] at hh
    omega
  intro h v
  rw [squarefree]
  split
  · exact Nat.zero_le _
  rename_i hn
  exact Nat.one_le_iff_ne_zero.mpr (fun hz ↦
    hn (h (mem_filter.mpr ⟨v.property,fun _ ↦ hz⟩)))

abbrev Values (M : Face T → Type) := ∀ a, M a

def sample (α : Exp T) : Terms M →+ Values M where
  toFun x a := extract α (monomial T a.val • x a)
  map_zero' := by funext a; simp
  map_add' := by intro x y; funext a; simp only [Pi.add_apply,smul_add,map_add]

theorem atMark (α : Exp T) (x : Terms M) (a : Face T) :
    sample α x a = extract α (monomial T a.val • x a) := rfl

theorem absent (α : Exp T) (x : Terms M) (a : Face T) (h : ¬missing α ⊆ a.val) :
    sample α x a = 0 := by
  rw [atMark,mono]
  exact supported (fun e ↦ h ((fits a α).mp e)) _

theorem cancel (a : Face T) (β : Exp T) (x : Terms M) :
    sample (shift a + β) x a = extract β (x a) := by
  rw [atMark,mono,shifted]

theorem separate {x y : Terms M} (h : ∀ α, sample α x = sample α y) : x = y := by
  funext a
  apply B7Tensor.ext
  intro β
  rw [← cancel a β x,← cancel a β y,h]

theorem finite (x : Terms M) :
    ∃ S : Finset (Exp T), ∀ α, α ∉ S → sample α x = 0 := by
  classical
  choose s hs using fun a ↦ expansion (monomial T a.val • x a)
  refine ⟨univ.biUnion s, fun α h ↦ ?_⟩
  funext a
  exact (hs a).1 α (fun e ↦ h (mem_biUnion.mpr ⟨a,mem_univ _,e⟩))

def Homogeneous (α : Exp T) (x : Terms M) := ∀ β, β ≠ α → sample β x = 0

def Fits (α : Exp T) (y : Values M) := ∀ a, ¬missing α ⊆ a.val → y a = 0

def place (α : Exp T) (y : Values M) : Terms M :=
  fun a ↦ MvPolynomial.monomial (α - shift a) 1 ⊗ₜ[k] y a

theorem sample_place (α β : Exp T) (y : Values M) (hy : Fits α y) :
    sample β (place α y) = if α = β then y else 0 := by
  funext a
  rw [atMark,mono,place]
  by_cases h : missing α ⊆ a.val
  · rw [TensorProduct.smul_tmul',smul_eq_mul,MvPolynomial.monomial_mul_monomial,
      one_mul,add_tsub_cancel_of_le ((fits a α).mpr h),B7Tensor.unit]
    split <;> rfl
  rw [hy a h,TensorProduct.tmul_zero,smul_zero,map_zero]
  split
  · exact (hy a h).symm
  rfl

theorem here (α : Exp T) (y : Values M) (hy : Fits α y) :
    sample α (place α y) = y := by rw [sample_place α α y hy,ite_eq_left rfl]

theorem pure_degree (α : Exp T) (y : Values M) (hy : Fits α y) :
    Homogeneous α (place α y) := by
  intro β hn
  rw [sample_place α β y hy,ite_eq_right (Ne.symm hn)]

theorem homogeneous_ext {α : Exp T} {x y : Terms M} (hx : Homogeneous α x)
    (hy : Homogeneous α y) (h : sample α x = sample α y) : x = y := by
  apply separate
  intro β
  rcases eq_or_ne β α with e|e
  · exact e.symm ▸ h
  rw [hx β e,hy β e]

theorem recover {α : Exp T} {x : Terms M} (h : Homogeneous α x) :
    place α (sample α x) = x :=
  homogeneous_ext (pure_degree α _ (absent α x)) h (here α _ (absent α x))

theorem decompose (x : Terms M) : ∃ S : Finset (Exp T),
    (∑ α ∈ S, place α (sample α x)) = x := by
  obtain ⟨S,hs⟩ := finite x
  refine ⟨S, separate ?_⟩
  intro β
  rw [map_sum]
  by_cases h : β ∈ S
  · rw [sum_eq_single_of_mem β h,here β _ (absent β x)]
    intro α _ hn
    exact pure_degree α _ (absent α x) β hn.symm
  rw [hs β h]
  exact sum_eq_zero fun α hα ↦ pure_degree α _ (absent α x) β (ne_of_mem_of_not_mem hα h).symm

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly
open scoped TensorProduct Pointwise
namespace B7Grade
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

theorem contained (a : Face T) : a.val ⊆ verts T :=
  fun _ hv ↦ mem_biUnion.mpr ⟨_,a.property,hv⟩

theorem total (a : Face T) :
    (shift a).degree = (verts T).card - T.sup card + degree a := by
  have h : T.sup card ≤ (verts T).card :=
    Finset.sup_le fun s hs ↦ card_le_card (contained (T := T) ⟨s,hs⟩)
  have ha : a.val.card ≤ T.sup card := le_sup a.property
  rw [shift,map_sum]
  calc
    _ = ∑ _ ∈ verts T \ a.val, (1:ℕ) := by
      apply sum_congr rfl
      intro v hv
      rw [step,dite_eq_left (mem_sdiff.mp hv).1,Finsupp.degree_single]
    _ = _ := by
      rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (contained a)]
      unfold degree
      omega

theorem generator (a : Face T) (y : M a) :
    Homogeneous (shift a)
      (Pi.single a ((1 : B7Poly.Ring T) ⊗ₜ[k] y) : Terms M) := by
  intro β hn
  funext b
  rw [atMark]
  by_cases he : b = a
  · subst b
    rw [Pi.single_eq_same,mono,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
      B7Tensor.unit,ite_eq_right (Ne.symm hn)]
    rfl
  rw [Pi.single_eq_of_ne he,smul_zero,map_zero]
  rfl

abbrev origin (T : Finset (Finset V)) : Ideal (B7Poly.Ring T) :=
  RingHom.ker (MvPolynomial.constantCoeff : B7Poly.Ring T →+* k)

def slot (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
    (i : ℕ) (a : Level T i) :
    (B7Poly.Ring T ⊗[k] M a.val) →ₗ[B7Poly.Ring T] Piece M i :=
  (pieceEquiv M i).symm.toLinearMap.comp
    (LinearMap.single _ (fun b : Level T i ↦ B7Poly.Ring T ⊗[k] M b.val) a)

theorem sum_slot (i : ℕ) (x : Piece M i) :
    ∑ a : Level T i, slot M i a (x.val a.val) = x := by
  apply (pieceEquiv M i).injective
  rw [map_sum]
  simp only [slot,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearMap.single_apply]
  exact LinearMap.sum_single_apply (fun b : Level T i ↦ B7Poly.Ring T ⊗[k] M b.val) (pieceEquiv M i x)

theorem minimal (D : Data M) (hT : IsComplex T) (i : ℕ) :
    LinearMap.range (delta D hT i) ≤
      origin T • (⊤ : Submodule (B7Poly.Ring T) (Piece M i)) := by
  rintro _ ⟨x,rfl⟩
  have hs := sum_slot i (delta D hT i x)
  rw [← hs]
  apply Submodule.sum_mem
  intro a _
  have hh := B7Poly.positive D hT x.val a.val
  apply Submodule.smul_induction_on (p := fun u ↦ slot M i a u ∈
    origin T • (⊤ : Submodule (B7Poly.Ring T) (Piece M i))) hh
  · intro r hr y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  intro y z hy hz
  rw [map_add]
  exact Submodule.add_mem _ hy hz

theorem all_facets (h : IsPure T) : faces T (dim T) = facets T := by
  ext s
  constructor
  · intro hs
    obtain ⟨hm,hc⟩ := mem_filter.mp hs
    unfold dim at hc
    refine mem_filter.mpr ⟨hm,fun t ht hl ↦ eq_of_subset_of_card_le hl ?_⟩
    have hh : t.card ≤ T.sup card := le_sup ht
    omega
  intro hs
  have hh := h s hs
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,by omega⟩

theorem actual_ideal (h : IsPure T) :
    dualIdeal T = Ideal.span (Set.range (fun f : ↥(facets T) ↦ monomial T f.val)) := by
  unfold dualIdeal Fac
  rw [all_facets h]

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly B7Strand
open scoped TensorProduct Classical
namespace B7Grade
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) {α : Exp T} {x : Terms M} {i n : ℕ}

def tab : Values M →+ Table V k where
  toFun y t s :=
    if h : t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t then
      readings D ⟨s,h.2.1⟩ (y ⟨s,h.2.1⟩) ⟨⟨t,h.1⟩,h.2.2⟩ else 0
  map_zero' := by funext t s; split <;> simp
  map_add' := by
    intro y z
    funext t s
    simp only [Pi.add_apply]
    split <;> simp

theorem inside (y : Values M) (a : Face T) (j : Index T a) :
    tab D y j.val.val a.val = readings D a (y a) j :=
  dite_eq_left ⟨j.val.property,a.property,j.property⟩

theorem outside (y : Values M) (t s : Finset V)
    (h : ¬(t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t)) : tab D y t s = 0 :=
  dite_eq_right h

theorem column (y : Values M) (a : Face T) :
    B7Strand.read T (tab D y) a.val (dim T) = readings D a (y a) :=
  funext (inside D y a)

theorem table_cell (α : Exp T) (hx : x ∈ Piece M i) :
    cell T (missing α) (T.sup card - i) (T.sup card) (tab D (sample α x)) := by
  intro t s hn
  by_cases h : t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t
  · let a : Face T := ⟨s,h.2.1⟩
    let j : Index T a := ⟨⟨t,h.1⟩,h.2.2⟩
    have he : sample α x a = 0 := by
      by_cases hm : missing α ⊆ s
      · have hc := (mem_filter.mp h.1).2
        unfold dim at hc
        have hl : s.card ≤ T.sup card := le_sup h.2.1
        have hg : degree a ≠ i := fun e ↦ hn ⟨(mem_filter.mp h.1).1,⟨hm,h.2.2⟩,
          by change T.sup card - s.card = i at e; omega,by omega⟩
        rw [atMark,hx a hg,smul_zero,map_zero]
      exact absent _ _ _ hm
    exact (inside D (sample α x) a j).trans (by rw [he,map_zero]; rfl)
  exact outside D _ _ _ h

variable (hT : IsComplex T) (ht : Tests D)

include ht in
theorem injective : Function.Injective (tab D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  funext a
  apply ht.separate a
  intro i
  rw [← zero_iff,← inside D y a i,hy]
  rfl

include hT ht in
theorem closed (α : Exp T) (hx : x ∈ Piece M i) :
    vertical T (missing α) (tab D (sample α x)) = 0 := by
  have hz := table_cell D α hx
  let y := sample α x
  funext t s
  change vertical T (missing α) (tab D y) t s = (0:k)
  by_cases h : t ∈ T ∧ Allowed (missing α) t s
  · by_cases he : t.card + 1 = T.sup card
    · let a : Face T := ⟨s,hT.2 t h.1 s h.2.2⟩
      let u : B7Rel.I T a.val (dim T - 1) :=
        ⟨⟨t,mem_filter.mpr ⟨h.1, by unfold dim; omega⟩⟩,h.2.2⟩
      have hv := read_vertical hz (s := a.val) h.2.1
        (p := dim T) (by unfold dim; omega) (by omega) u
      rw [column D y a,B7Exact.rows_apply] at hv
      exact hv.trans (ht.rows a (y a) u)
    rw [v_apply,ite_eq_left h,signs,coface_apply]
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro w hw
    split
    · rename_i e
      have hn : ¬Good T (missing α) (T.sup card-i) (T.sup card) u s := by
        intro hg
        exact he ((congrArg (fun z : Finset V ↦ z.card + 1) e.symm).trans
          ((card_erase_add_one hw).trans hg.2.2.2))
      rw [show tab D y u s = 0 from hz _ _ hn,smul_zero]
    rfl
  rw [v_apply,ite_eq_right h]

include hT ht in
theorem realize (α : Exp T) (hn : n+i = T.sup card) {z : Table V k}
    (hz : cell T (missing α) n (T.sup card) z) (hv : vertical T (missing α) z = 0) :
    ∃ y : Terms M, y ∈ Piece M i ∧ Homogeneous α y ∧ tab D (sample α y) = z := by
  have hr (a : Face T) : B7Strand.read T z a.val (dim T) ∈
      LinearMap.ker (B7Rows.row T a.val (dim T)) := by
    by_cases h : missing α ⊆ a.val
    · rw [LinearMap.mem_ker]
      funext u
      have hh := read_vertical hz h (p := dim T) (by unfold dim; omega)
        (q := dim T - 1) (by omega) u
      rw [hv] at hh
      exact hh.symm
    have he : B7Strand.read T z a.val (dim T) = 0 :=
      funext fun t ↦ hz _ _ (fun e ↦ h e.2.1.1)
    rw [he]
    exact Submodule.zero_mem _
  let e := assemble D ht
  let y : Values M := fun a ↦ (e a).symm
    ((B7Rows.equiv T a.val (dim T)).symm ⟨_,hr a⟩)
  have hy (a : Face T) : readings D a (y a) = B7Strand.read T z a.val (dim T) := by
    funext j
    rw [← forced D (commutes D ht) a (y a) j]
    change array a (e a ((e a).symm _)) j = _
    rw [LinearEquiv.apply_symm_apply]
    simp [array]
  have hzero (a : Face T) (h : ¬(missing α ⊆ a.val ∧ a.val.card = n)) : y a = 0 := by
    apply ht.separate
    intro j
    rw [← zero_iff,hy]
    exact hz _ _ (fun f ↦ h ⟨f.2.1.1,f.2.2.1⟩)
  have hf : Fits α y := fun a h ↦ hzero a (fun f ↦ h f.1)
  refine ⟨place α y,?_,pure_degree α y hf,?_⟩
  · intro a h
    have he := hzero a (fun f ↦ h (by unfold degree; have := f.2; omega))
    rw [place,he,TensorProduct.tmul_zero]
  rw [here α y hf]
  funext t s
  by_cases h : t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t
  · let a : Face T := ⟨s,h.2.1⟩
    let j : Index T a := ⟨⟨t,h.1⟩,h.2.2⟩
    exact (inside D y a j).trans (congrFun (hy a) j)
  rw [outside D y t s h]
  symm
  apply hz
  intro f
  exact h ⟨mem_filter.mpr ⟨f.1,by unfold dim; have := f.2.2.2; omega⟩,
    hT.2 t f.1 s f.2.1.2,f.2.1.2⟩

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly B7Strand
open scoped TensorProduct Classical
namespace B7Grade
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) (hT : IsComplex T) (α : Exp T) (x : Terms M)

theorem step_sample (b : Face T) :
    sample α (boundary D hT x) b = ∑ v ∈ b.val,
      D.move (a := sub hT b _ (erase_subset v b.val)) (b := b) (erase_subset v b.val)
        (sample α x (sub hT b _ (erase_subset v b.val))) := by
  rw [atMark,boundary_apply,smul_sum,map_sum]
  apply sum_congr rfl
  intro v hv
  rw [smul_smul,← B7Poly.product b v hv,fromFace,← map_smul,B7Tensor.through]
  rfl

theorem homogeneous_boundary (hx : Homogeneous α x) :
    Homogeneous α (boundary D hT x) := by
  intro β hn
  funext b
  rw [step_sample,hx β hn]
  exact sum_eq_zero fun _ _ ↦ map_zero _

theorem cover (b : Face T) (j : Index T b) :
    tab D (sample α (boundary D hT x)) j.val.val b.val =
      ∑ v ∈ b.val, F1.sign b.val v • tab D (sample α x) j.val.val (b.val.erase v) := by
  rw [inside D _ b j,step_sample,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro v _
  let a := sub hT b _ (erase_subset v b.val)
  let i : Index T a := B7Rel.down (erase_subset v b.val) j
  have he (y : k) : F1.sign b.val v • y = y := by
    rw [zsmul_eq_mul,B7Rows.sign,one_mul]
  exact (restrict_readings D (a := a) (b := b) (erase_subset v b.val) (sample α x a) j).trans
    ((inside D (sample α x) a i).symm.trans (he _).symm)

include hT in
theorem horizontal_sample :
    tab D (sample α (boundary D hT x)) =
      horizontal T (missing α) (tab D (sample α x)) := by
  funext t s
  rw [h_apply]
  by_cases h : t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t
  · let b : Face T := ⟨s,h.2.1⟩
    let j : Index T b := ⟨⟨t,h.1⟩,h.2.2⟩
    by_cases ha : missing α ⊆ s
    · rw [ite_eq_left ⟨(mem_filter.mp h.1).1,ha,h.2.2⟩]
      refine (cover D hT α x b j).trans ?_
      symm
      apply sum_subset sdiff_subset
      intro v hv hn
      have hm : v ∈ missing α := by
        by_contra hnv
        exact hn (mem_sdiff.mpr ⟨hv,hnv⟩)
      let a := sub hT b _ (erase_subset v b.val)
      let i : Index T a := B7Rel.down (erase_subset v b.val) j
      have he : tab D (sample α x) t (s.erase v) = 0 :=
        (inside D (sample α x) a i).trans (by
          rw [absent α x a (fun e ↦ notMem_erase v s (e hm)),map_zero]; rfl)
      rw [he,smul_zero]
    rw [ite_eq_right (fun e ↦ ha e.2.1)]
    exact (inside D _ b j).trans (by
      rw [absent α _ b ha,map_zero]; rfl)
  rw [outside D _ _ _ h]
  split
  · rename_i ha
    symm
    apply sum_eq_zero
    intro v _
    rw [outside D _ _ _ (fun e ↦ h ⟨e.1,hT.2 t ha.1 s ha.2.2,ha.2.2⟩),smul_zero]
  rfl

theorem bit_sample (a : Face T) (j : Index T a) (u : B7Poly.Ring T ⊗[k] M a) :
    (coefficient D a j u).coeff α = readings D a (B7Tensor.extract α u) j := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,MvPolynomial.coeff_add,Pi.add_apply,hu,hv]
  | tmul r y =>
    rw [B7Poly.pure,MvPolynomial.coeff_smul,B7Tensor.tmul,map_smul,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_comm]

theorem augment_sample :
    (augmentation D x).coeff α = mass T (tab D (sample α x)) := by
  rw [augment_apply,MvPolynomial.coeff_sum,mass]
  have hs : (∑ t ∈ faces T (dim T), tab D (sample α x) t t) =
      ∑ t ∈ T, tab D (sample α x) t t := by
    apply sum_subset (filter_subset _ _)
    intro t _ hn
    exact outside D _ t t (fun h ↦ hn h.1)
  rw [← hs]
  refine sum_bij (fun f _ ↦ f.val) (fun f _ ↦ f.property)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun t ht ↦ ⟨⟨t,ht⟩,mem_univ _,rfl⟩) ?_
  intro f _
  rw [← smul_eq_mul,← map_smul,bit_sample]
  exact (inside D (sample α x) (topFace f) (B7Poly.one f)).symm

theorem homogeneous_augmentation (hx : Homogeneous α x) :
    augmentation D x = MvPolynomial.monomial α (mass T (tab D (sample α x))) := by
  apply MvPolynomial.ext
  intro β
  rw [augment_sample,MvPolynomial.coeff_monomial]
  split
  · rename_i he
    rw [he]
  rename_i hn
  rw [hx β (Ne.symm hn),map_zero]
  simp [mass]

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly B7Strand
namespace B7Grade
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) (hT : IsComplex T) (ht : Tests D)
  (hc : ∀ B, BelowTop T B (T.sup card) k)
  {α : Exp T} {x : Terms M} {i n : ℕ}

include hT ht hc in
theorem local_fill (α : Exp T) (hn : n+i = T.sup card) {z : Table V k}
    (hz : cell T (missing α) n (T.sup card) z) (hv : vertical T (missing α) z = 0)
    (hh : i ≠ 0 → horizontal T (missing α) z = 0) (hm : i = 0 → mass T z = 0) :
    ∃ y : Terms M, y ∈ Piece M (i+1) ∧ Homogeneous α y ∧
      tab D (sample α (boundary D hT y)) = z := by
  cases n with
  | zero =>
    have he : z = 0 := by
      by_cases hi : i = 0
      · rw [show T.sup card = 0 by omega] at hz
        exact small (Nat.zero_le _) hz (hm hi)
      exact first_column hz (by omega) (hh hi)
    exact ⟨0,Submodule.zero_mem _,fun _ _ ↦ map_zero _,by rw [map_zero,map_zero,map_zero,he]⟩
  | succ n =>
    have hp : ∃ t, cell T (missing α) n (T.sup card) t ∧
        vertical T (missing α) t = 0 ∧ horizontal T (missing α) t = z := by
      by_cases hi : i = 0
      · have he : n+1 = T.sup card := by omega
        rw [← he] at hz ⊢
        exact augmentation_kernel hT.2 (hc _) he hz hv (hm hi)
      exact strand hT.2 (hc _) (by omega) hz hv (hh hi)
    obtain ⟨t,htc,htv,hth⟩ := hp
    obtain ⟨y,hy,he,hg⟩ := realize D hT ht α (i := i+1) (by omega) htc htv
    exact ⟨y,hy,he,by rw [horizontal_sample,hg,hth]⟩

include hT ht hc in
theorem lift_degree (α : Exp T) (hx : x ∈ Piece M i)
    (hb : i ≠ 0 → boundary D hT x = 0) (ha : i = 0 → augmentation D x = 0) :
    ∃ y : Terms M, y ∈ Piece M (i+1) ∧ Homogeneous α y ∧
      boundary D hT y = place α (sample α x) := by
  by_cases hi : i ≤ T.sup card
  · have hh (he : i ≠ 0) : horizontal T (missing α) (tab D (sample α x)) = 0 := by
      rw [← horizontal_sample D hT,hb he,map_zero,map_zero]
    have hm (he : i = 0) : mass T (tab D (sample α x)) = 0 := by
      rw [← augment_sample,ha he,AddMonoidAlgebra.coeff_zero]
      rfl
    obtain ⟨y,hy,he,hg⟩ := local_fill D hT ht hc α (Nat.sub_add_cancel hi)
      (table_cell D α hx) (closed D hT ht α hx) hh hm
    refine ⟨y,hy,he,homogeneous_ext (homogeneous_boundary D hT α y he)
      (pure_degree α _ (absent α x)) ?_⟩
    rw [here α _ (absent α x)]
    exact injective D ht hg
  have he : x = 0 := by
    funext a
    exact hx a (fun e ↦ hi (e ▸ (show degree a ≤ T.sup card from Nat.sub_le _ _)))
  refine ⟨0,Submodule.zero_mem _,fun _ _ ↦ map_zero _,?_⟩
  rw [he,map_zero,map_zero]
  funext a
  simp [place]

include hT ht hc in
theorem reassemble (hx : x ∈ Piece M i)
    (hb : i ≠ 0 → boundary D hT x = 0) (ha : i = 0 → augmentation D x = 0) :
    ∃ y : Terms M, y ∈ Piece M (i+1) ∧ boundary D hT y = x := by
  obtain ⟨S,hs⟩ := decompose x
  choose y hy using fun α ↦ lift_degree D hT ht hc α hx hb ha
  refine ⟨∑ α ∈ S, y α,Submodule.sum_mem _ (fun α _ ↦ (hy α).1),?_⟩
  rw [map_sum]
  exact (sum_congr rfl (fun α _ ↦ (hy α).2.2)).trans hs

include ht hc in
theorem positive_exact (i : ℕ) :
    LinearMap.range (delta D hT (i+1)) = LinearMap.ker (delta D hT i) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (zeroComp D hT i x)
  intro x hx
  have hh : boundary D hT x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  obtain ⟨y,hy,he⟩ := reassemble D hT ht hc x.property (fun _ ↦ hh) (by omega)
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

include ht hc in
theorem last_exact :
    LinearMap.range (delta D hT 0) = LinearMap.ker (epsilon D) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (first D hT ht x)
  intro x hx
  have hh : augmentation D x.val = 0 := LinearMap.mem_ker.mp hx
  obtain ⟨y,hy,he⟩ := reassemble D hT ht hc x.property (by simp) (fun _ ↦ hh)
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

def idealAug : Piece M 0 →ₗ[B7Poly.Ring T] dualIdeal T :=
  (epsilon D).codRestrict (dualIdeal T) (fun x ↦ by
    rw [← range_epsilon D]
    exact ⟨x,rfl⟩)

theorem onto : Function.Surjective (idealAug D) := by
  intro z
  have h : z.val ∈ LinearMap.range (epsilon D) := by
    rw [range_epsilon D]
    exact z.property
  obtain ⟨x,hx⟩ := h
  exact ⟨x,Subtype.ext hx⟩

include ht hc in
theorem exact_ideal :
    LinearMap.range (delta D hT 0) = LinearMap.ker (idealAug D) := by
  rw [last_exact D hT ht hc]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly
open scoped TensorProduct Pointwise
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace B7Grade

/-- `P n → ... → P 1 → P 0 → I → 0` is a finite free resolution of the ideal `I`, of length at most
`n`, and it is minimal for the ideal `m`: the image of each differential lies in `m` times its target. -/
structure IsMinimalResolution {R : Type} [CommRing R] (m I : Ideal R) (n : ℕ)
    (P : ℕ → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (d : ∀ i, P (i+1) →ₗ[R] P i) (e : P 0 →ₗ[R] I) : Prop where
  free : ∀ i, Module.Free R (P i)
  finite : ∀ i, Module.Finite R (P i)
  length : ∀ i, n < i → Subsingleton (P i)
  onto : Function.Surjective e
  exact_zero : LinearMap.range (d 0) = LinearMap.ker e
  exact_succ : ∀ i, LinearMap.range (d (i+1)) = LinearMap.ker (d i)
  minimal : ∀ i, LinearMap.range (d i) ≤ m • (⊤ : Submodule R (P i))

/-- The same resolution with the ideal written in another way. -/
theorem IsMinimalResolution.change {R : Type} [CommRing R] {m I J : Ideal R} {n : ℕ}
    {P : ℕ → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    {d : ∀ i, P (i+1) →ₗ[R] P i} {e : P 0 →ₗ[R] I} (h : IsMinimalResolution m I n P d e)
    (hj : I = J) :
    IsMinimalResolution m J n P d ((LinearEquiv.ofEq I J hj).toLinearMap.comp e) := by
  subst hj
  exact h

variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

theorem finitePiece (D : Data M) (i : ℕ) : Module.Finite (B7Poly.Ring T) (Piece M i) := by
  have h (a : Face T) : Module.Finite k (M a) := by
    let e := (D.size a).some.trans (B7Rows.equiv T a.val (dim T))
    have : Finite (M a) := Finite.of_equiv _ e.symm.toEquiv
    exact Module.Finite.of_finite
  have hl : Module.Finite (B7Poly.Ring T) (LevelTerms M i) := Module.Finite.pi
  exact Module.Finite.equiv (pieceEquiv M i).symm

theorem pastEnd (i : ℕ) (hi : T.sup card < i) : Subsingleton (Piece M i) := by
  refine ⟨fun x y ↦ Subtype.ext (funext fun a ↦ ?_)⟩
  have ha : degree a ≠ i := by
    unfold degree
    omega
  rw [x.property a ha,y.property a ha]

theorem assembled (D : Data M) (hT : IsComplex T) (ht : Tests D)
    (hc : ∀ B, B7Strand.BelowTop T B (T.sup card) k) :
    IsMinimalResolution (origin T) (dualIdeal T) (T.sup card)
      (fun i ↦ Piece M i) (delta D hT) (idealAug D) where
  free := freePiece M
  finite := finitePiece D
  length := pastEnd
  onto := onto D
  exact_zero := exact_ideal D hT ht hc
  exact_succ := positive_exact D hT ht hc
  minimal := minimal D hT

/-- The part of the differential from the face `a` to the face `a` with the vertex `v` added. -/
theorem coverTerm (D : Data M) (hT : IsComplex T) {a b : Face T} {v : V} (hv : v ∉ a.val)
    (hb : b.val = insert v a.val) (h : a.val ⊆ b.val) (r : B7Poly.Ring T) (y : M a) :
    boundary D hT (Pi.single a (r ⊗ₜ[k] y)) b = (variableOf T v * r) ⊗ₜ[k] D.move h y := by
  rw [boundary_apply,sum_eq_single_of_mem v (hb ▸ mem_insert_self v _)]
  · have he : sub hT b (b.val.erase v) (erase_subset _ _) = a :=
      Subtype.ext (by change b.val.erase v = a.val; rw [hb,erase_insert hv])
    subst he
    rw [fromFace,Pi.single_eq_same,LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul]
  intro u hu hn
  have he : sub hT b (b.val.erase u) (erase_subset _ _) ≠ a := by
    intro e
    have e' : b.val.erase u = a.val := congrArg Subtype.val e
    exact hv (e' ▸ mem_erase.mpr ⟨hn.symm,hb ▸ mem_insert_self v _⟩)
  rw [fromFace,Pi.single_eq_of_ne he,map_zero,smul_zero]

/-- The differential has no part from `a` to `b` when `b` is not `a` with one vertex added. -/
theorem offCover (D : Data M) (hT : IsComplex T) {a b : Face T}
    (h : ∀ v ∉ a.val, b.val ≠ insert v a.val) (t : B7Poly.Ring T ⊗[k] M a) :
    boundary D hT (Pi.single a t) b = 0 := by
  rw [boundary_apply]
  apply sum_eq_zero
  intro v hv
  have he : sub hT b (b.val.erase v) (erase_subset _ _) ≠ a := by
    intro e
    have e' : b.val.erase v = a.val := congrArg Subtype.val e
    exact h v (e' ▸ notMem_erase v _) (by rw [← e',insert_erase hv])
  rw [fromFace,Pi.single_eq_of_ne he,map_zero,smul_zero]

theorem pureOf (h : LFFC2.IsPureN T (T.sup card)) : IsPure T := by
  intro s hs
  obtain ⟨hm,hc⟩ := mem_filter.mp hs
  obtain ⟨t,ht,hl,he⟩ := h.2 s hm
  rw [hc t ht hl,he]
  rfl
end B7Grade

open F16 F18 LTJ HXLTJAux B7Geo B7Actual B7Grade
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5500
namespace B7Resolution

theorem shelled (Q : CoxFactor) (F : Refl) (w : Q.G) : SHL.Shellable (T Q F w) :=
  ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w

theorem pure (Q : CoxFactor) (F : Refl) (w : Q.G) : IsPure (T Q F w) :=
  pureOf (B7Relative.pure_of_shelling (shelled Q F w))

/-- For `w * w = 1` the Tate quotients and the maps between them give a minimal free resolution of the
ideal of the complements of the facets of the orbit complex, over the field with two elements. -/
theorem resolution (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w*w=1) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) :
    -- free, finite, of length at most the rank, onto the ideal, exact, minimal
    IsMinimalResolution (origin (T Q F w)) (dualIdeal (T Q F w)) ((T Q F w).sup card)
      (fun i ↦ P hg hw i) (d hg hw) (idealAug (diagram hg hw)) ∧
    -- the ideal is generated by the complements of all facets
    dualIdeal (T Q F w) =
      Ideal.span (Set.range fun f : ↥(facets (T Q F w)) ↦ monomial (T Q F w) f.val) ∧
    -- the terms: the product over the faces with rank minus i vertices
    (∀ i, ∃ e : P hg hw i ≃ₗ[B7Poly.Ring (T Q F w)]
        (∀ a : {a : Orb Q F w // (T Q F w).sup card - a.val.card = i},
          B7Poly.Ring (T Q F w) ⊗[k] U hg hw a.val),
      ∀ x a, e x a = x.val a.val) ∧
    -- the differential from a to a with v added is the variable of v times the induced map
    (∀ (a b : Orb Q F w) (v : _) (_ : v ∉ a.val) (_ : b.val = insert v a.val)
        (h : a.val ⊆ b.val) (r : B7Poly.Ring (T Q F w)) (y : U hg hw a),
      boundary (diagram hg hw) (B7Diagram.orbit_complex Q F w) (Pi.single a (r ⊗ₜ[k] y)) b =
        (variableOf (T Q F w) v * r) ⊗ₜ[k] (diagram hg hw).move h y) ∧
    -- and there is no other part
    (∀ (a b : Orb Q F w), (∀ v ∉ a.val, b.val ≠ insert v a.val) →
      ∀ t : B7Poly.Ring (T Q F w) ⊗[k] U hg hw a,
        boundary (diagram hg hw) (B7Diagram.orbit_complex Q F w) (Pi.single a t) b = 0) ∧
    (∀ i x, (d hg hw i x).val =
      boundary (diagram hg hw) (B7Diagram.orbit_complex Q F w) x.val) ∧
    -- the nonzero class of a facet goes to the monomial of its complement
    (∀ (f : Fac (T Q F w)) (y : U hg hw (topFace f)), y ≠ 0 →
      augmentation (diagram hg hw) (Pi.single (topFace f) ((1 : B7Poly.Ring (T Q F w)) ⊗ₜ[k] y)) =
        monomial (T Q F w) f.val) ∧
    -- degrees: the generators at a have the squarefree degree of the complement of a
    (∀ (a : Orb Q F w) (y : U hg hw a),
      Homogeneous (shift a) (Pi.single a ((1 : B7Poly.Ring (T Q F w)) ⊗ₜ[k] y) : Terms (U hg hw))) ∧
    (∀ (a : Orb Q F w) (v : Vertex (T Q F w)), shift a v = if v.val ∈ a.val then 0 else 1) ∧
    (∀ a : Orb Q F w, (shift a).degree =
      (B7Poly.verts (T Q F w)).card - (T Q F w).sup card + ((T Q F w).sup card - a.val.card)) ∧
    (∀ (i : ℕ) (α : Exp (T Q F w)) (x : P hg hw (i+1)), Homogeneous α x.val →
      Homogeneous α (d hg hw i x).val) := by
  have hT := B7Diagram.orbit_complex Q F w
  have ht := B7Diagram.verified hg hw
  refine ⟨assembled (diagram hg hw) hT ht (fun B ↦ (B7Orbit.tables Q F w B).2),
    actual_ideal (pure Q F w),fun i ↦ ⟨pieceEquiv (U hg hw) i,fun _ _ ↦ rfl⟩,?_,?_,
    fun _ _ ↦ rfl,fun f y hy ↦ facet_generator (diagram hg hw) f y hy,
    fun a y ↦ B7Grade.generator a y,fun a v ↦ squarefree a v,fun a ↦ total a,
    fun i α x hx ↦ homogeneous_boundary (diagram hg hw) hT α x.val hx⟩
  · intro a b v hv hb h r y
    exact coverTerm (diagram hg hw) hT hv hb h r y
  intro a b h t
  exact offCover (diagram hg hw) hT h t

/-- The same with the vertex permutation supplied. -/
theorem lead (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w*w=1) :
    ∃ (g : Equiv.Perm (Vt Q)) (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v),
      IsMinimalResolution (origin (T Q F w))
        (Ideal.span (Set.range fun f : ↥(facets (T Q F w)) ↦ monomial (T Q F w) f.val))
        ((T Q F w).sup card) (fun i ↦ P hg hw i) (d hg hw)
        ((LinearEquiv.ofEq _ _ (actual_ideal (pure Q F w))).toLinearMap.comp
          (idealAug (diagram hg hw))) := by
  obtain ⟨g,hg⟩ := exists_g Q F w
  exact ⟨g,hg,(resolution Q F w hw g hg).1.change (actual_ideal (pure Q F w))⟩

set_option pp.fullNames true
end B7Resolution
end
end

/-- The field with two elements of this file is the library one. -/
theorem B7Tate.k_bridge : B7Tate.k = P6Species.k := rfl
