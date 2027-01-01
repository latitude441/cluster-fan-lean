/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P5p71
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P81K

open MvPolynomial F1

/-- The face ideal of `Δ` over `R`: spanned by the monomials whose support is not a face. -/
noncomputable def faceIdeal (R : Type) [CommRing R] {V : Type} (Δ : Finset (Finset V)) : Ideal (MvPolynomial V R) :=
  Ideal.span {p : MvPolynomial V R | ∃ s : V →₀ ℕ, s.support ∉ Δ ∧ p = monomial s 1}

/-- The face ring `R[Δ]`. -/
abbrev FaceRing (R : Type) [CommRing R] {V : Type} (Δ : Finset (Finset V)) : Type :=
  MvPolynomial V R ⧸ faceIdeal R Δ

/-- The class map `R[x_v] → R[Δ]`. -/
noncomputable abbrev cls (R : Type) [CommRing R] {V : Type} (Δ : Finset (Finset V)) :
    MvPolynomial V R →ₐ[R] FaceRing R Δ :=
  Ideal.Quotient.mkₐ R (faceIdeal R Δ)

/-- The degree-`d` piece `R[Δ]_d`: the image of the homogeneous polynomials of degree `d`. -/
noncomputable def piece (R : Type) [CommRing R] {V : Type} (Δ : Finset (Finset V)) (d : ℕ) :
    Submodule R (FaceRing R Δ) :=
  (homogeneousSubmodule V R d).map (cls R Δ).toLinearMap

/-- The exponents `a` of degree `d` whose support is a face (the monomials of the basis). -/
abbrev FaceMon {V : Type} (Δ : Finset (Finset V)) (d : ℕ) : Type :=
  {a : V →₀ ℕ // a.support ∈ Δ ∧ a.degree = d}

/-- Proposition 8.1, the field step: the action of `φ` permutes the monomial basis of each graded piece, and its
trace on the degree-`d` piece is the image in `R` of the number of `φ`-fixed monomials of degree `d`. -/
def UNIT_P5P81K : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (Δ : Finset (Finset V)) (φ : Equiv.Perm V),
    IsComplex Δ → (∀ s ∈ Δ, s.image φ ∈ Δ) → ∀ (R : Type) [CommRing R],
    (∃ f : FaceRing R Δ →ₐ[R] FaceRing R Δ, ∀ v, f (cls R Δ (X v)) = cls R Δ (X (φ v))) ∧
    ∀ f : FaceRing R Δ →ₐ[R] FaceRing R Δ, (∀ v, f (cls R Δ (X v)) = cls R Δ (X (φ v))) → ∀ d : ℕ,
      ∃ (b : Module.Basis (FaceMon Δ d) R (piece R Δ d)) (π : FaceMon Δ d ≃ FaceMon Δ d)
        (h : ∀ x ∈ piece R Δ d, f x ∈ piece R Δ d),
        (∀ a, (b a : FaceRing R Δ) = cls R Δ (monomial a.1 1)) ∧
        (∀ a, (π a).1 = a.1.mapDomain φ) ∧
        (∀ a, f (b a) = b (π a)) ∧
        LinearMap.trace R (piece R Δ d) (f.toLinearMap.restrict h) = (P5P71.fixedMonomials Δ φ d : R)

end P5P81K

namespace P5P81K

open MvPolynomial F1 Classical

section Aux

variable {V : Type}

/-- Membership in the face ideal: every monomial of the support has a non-face support. -/
theorem mem_faceIdeal_iff {R : Type} [CommRing R] (Δ : Finset (Finset V))
    (hcl : ∀ s ∈ Δ, ∀ t, t ⊆ s → t ∈ Δ) (p : MvPolynomial V R) :
    p ∈ faceIdeal R Δ ↔ ∀ a ∈ p.support, a.support ∉ Δ := by
  have hset : {p : MvPolynomial V R | ∃ s : V →₀ ℕ, s.support ∉ Δ ∧ p = monomial s 1} =
      (fun s => monomial s (1 : R)) '' {s | s.support ∉ Δ} :=
    Set.ext fun p => ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, e.symm⟩, fun ⟨s, hs, e⟩ => ⟨s, hs, e.symm⟩⟩
  rw [faceIdeal, hset, mem_ideal_span_monomial_image]
  constructor
  · intro h a ha haΔ
    obtain ⟨s, hs, hle⟩ := h a ha
    have hsub : s.support ⊆ a.support := by
      intro v hv
      rw [Finsupp.mem_support_iff] at hv ⊢
      intro h0
      apply hv
      have := Finsupp.le_def.1 hle v
      rw [h0] at this
      exact Nat.eq_zero_of_le_zero this
    exact hs (hcl _ haΔ _ hsub)
  · intro h a ha
    exact ⟨a, h a ha, le_rfl⟩

/-- A face-preserving permutation of a finite complex reflects faces. -/
theorem mem_of_image_mem [DecidableEq V] {Δ : Finset (Finset V)} (φ : Equiv.Perm V)
    (hφ : ∀ s ∈ Δ, s.image φ ∈ Δ) {S : Finset V} (h : S.image φ ∈ Δ) : S ∈ Δ := by
  have hinj : Function.Injective (fun s : Finset V => s.image φ) := Finset.image_injective φ.injective
  have hsub : Δ.image (fun s => s.image φ) ⊆ Δ := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact hφ s hs
  have heq : Δ.image (fun s => s.image φ) = Δ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj])
  rw [← heq] at h
  obtain ⟨s, hs, hst⟩ := Finset.mem_image.1 h
  rwa [← hinj hst]

/-- The action exists. -/
theorem exists_act [DecidableEq V] {R : Type} [CommRing R] {Δ : Finset (Finset V)} (φ : Equiv.Perm V)
    (hφ : ∀ s ∈ Δ, s.image φ ∈ Δ) :
    ∃ f : FaceRing R Δ →ₐ[R] FaceRing R Δ, ∀ v, f (cls R Δ (X v)) = cls R Δ (X (φ v)) := by
  have hle : faceIdeal R Δ ≤ (faceIdeal R Δ).comap (rename φ) := by
    rw [faceIdeal, Ideal.span_le]
    rintro p ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, rename_monomial]
    apply Ideal.subset_span
    refine ⟨s.mapDomain φ, ?_, rfl⟩
    rw [Finsupp.mapDomain_support_of_injective φ.injective]
    exact fun h => hs (mem_of_image_mem φ hφ h)
  refine ⟨Ideal.Quotient.liftₐ (faceIdeal R Δ) ((cls R Δ).comp (rename φ)) ?_, ?_⟩
  · intro a ha
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hle ha
  · intro v
    show ((cls R Δ).comp (rename φ)) (X v) = _
    rw [AlgHom.comp_apply, rename_X]

/-- Any such map acts on classes by renaming. -/
theorem act_cls {R : Type} [CommRing R] {Δ : Finset (Finset V)} (φ : Equiv.Perm V)
    (f : FaceRing R Δ →ₐ[R] FaceRing R Δ) (hf : ∀ v, f (cls R Δ (X v)) = cls R Δ (X (φ v)))
    (p : MvPolynomial V R) : f (cls R Δ p) = cls R Δ (rename φ p) := by
  have h : f.comp (cls R Δ) = (cls R Δ).comp (rename φ) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
    exact hf v
  exact congrArg (fun F : MvPolynomial V R →ₐ[R] FaceRing R Δ => F p) h

/-- The classes of the face monomials of degree `d` are linearly independent. -/
theorem li_w {R : Type} [CommRing R] (Δ : Finset (Finset V)) (hcl : ∀ s ∈ Δ, ∀ t, t ⊆ s → t ∈ Δ) (d : ℕ) :
    LinearIndependent R (fun a : FaceMon Δ d => cls R Δ (monomial a.1 (1 : R))) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hq : (∑ j ∈ s, monomial j.1 (g j) : MvPolynomial V R) ∈ faceIdeal R Δ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, map_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hg
    show _ = g j • cls R Δ (monomial j.1 1)
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  by_contra hne
  have hcoeff : (∑ j ∈ s, monomial j.1 (g j) : MvPolynomial V R).coeff i.1 = g i := by
    rw [coeff_sum, Finset.sum_eq_single i]
    · rw [coeff_monomial, if_pos rfl]
    · intro j _ hji
      rw [coeff_monomial, if_neg]
      intro h
      exact hji (Subtype.ext h)
    · intro h
      exact absurd hi h
  have hmem : i.1 ∈ (∑ j ∈ s, monomial j.1 (g j) : MvPolynomial V R).support := by
    rw [mem_support_iff, hcoeff]
    exact hne
  exact (mem_faceIdeal_iff Δ hcl _).1 hq i.1 hmem i.2.1

/-- They span the degree-`d` piece. -/
theorem span_w {R : Type} [CommRing R] (Δ : Finset (Finset V)) (d : ℕ) :
    Submodule.span R (Set.range (fun a : FaceMon Δ d => cls R Δ (monomial a.1 (1 : R)))) = piece R Δ d := by
  unfold piece
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_map_of_mem ((mem_homogeneousSubmodule d _).2 (isHomogeneous_monomial 1 a.2.2))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hx
    rw [AlgHom.toLinearMap_apply, as_sum p, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [show (monomial a (p.coeff a) : MvPolynomial V R) = p.coeff a • monomial a 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hface : a.support ∈ Δ
    · have hdeg : a.degree = d := by
        by_contra hne
        exact (mem_support_iff.1 ha) (((mem_homogeneousSubmodule d p).1 hp).coeff_eq_zero hne)
      exact Submodule.subset_span ⟨⟨a, hface, hdeg⟩, rfl⟩
    · have h0 : cls R Δ (monomial a (1 : R)) = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨a, hface, rfl⟩
      rw [h0]
      exact Submodule.zero_mem _

theorem finite_faceMon [Finite V] (Δ : Finset (Finset V)) (d : ℕ) : Finite (FaceMon Δ d) := by
  have : Finite ({f : V →₀ ℕ | f.degree = d} : Set (V →₀ ℕ)) := (Finsupp.finite_of_degree_eq d).to_subtype
  exact Finite.of_injective (fun a : FaceMon Δ d => (⟨a.1, a.2.2⟩ : ({f : V →₀ ℕ | f.degree = d} : Set (V →₀ ℕ))))
    (fun a b h => Subtype.ext (by have := congrArg Subtype.val h; exact this))

theorem mapDomain_fix_iff (φ : Equiv.Perm V) (a : V →₀ ℕ) : a.mapDomain φ = a ↔ ∀ v, a (φ v) = a v := by
  constructor
  · intro h v
    have := congrArg (fun x : V →₀ ℕ => x (φ v)) h
    simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply] at this
    exact this.symm
  · intro h
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    have := h (φ.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

theorem mapDomain_mem [Fintype V] [DecidableEq V] {Δ : Finset (Finset V)} {d : ℕ} (φ : Equiv.Perm V)
    (hφ : ∀ s ∈ Δ, s.image φ ∈ Δ) (a : FaceMon Δ d) :
    (a.1.mapDomain φ).support ∈ Δ ∧ (a.1.mapDomain φ).degree = d := by
  constructor
  · rw [Finsupp.mapDomain_support_of_injective φ.injective]
    exact hφ _ a.2.1
  · have h2 := a.2.2
    rw [Finsupp.degree_eq_sum] at h2 ⊢
    simp only [Finsupp.mapDomain_equiv_apply]
    exact (Equiv.sum_comp φ.symm (fun i => a.1 i)).trans h2

end Aux

theorem unitProof_P5P81K : UNIT_P5P81K := by
  intro V _ _ Δ φ hΔ hφ R _
  refine ⟨exists_act φ hφ, ?_⟩
  intro f hf d
  have hcl : ∀ s ∈ Δ, ∀ t, t ⊆ s → t ∈ Δ := hΔ.2
  have hφinv : ∀ s ∈ Δ, s.image φ.symm ∈ Δ := by
    intro s hs
    apply mem_of_image_mem φ hφ
    rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    exact hs
  have hli := li_w (R := R) Δ hcl d
  have hsp := span_w (R := R) Δ d
  let b : Module.Basis (FaceMon Δ d) R (piece R Δ d) := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
  have hb : ∀ a, (b a : FaceRing R Δ) = cls R Δ (monomial a.1 1) := by
    intro a
    rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  let π : FaceMon Δ d ≃ FaceMon Δ d :=
    { toFun := fun a => ⟨a.1.mapDomain φ, mapDomain_mem φ hφ a⟩
      invFun := fun a => ⟨a.1.mapDomain φ.symm, mapDomain_mem φ.symm hφinv a⟩
      left_inv := fun a => Subtype.ext (Finsupp.ext fun i => by
        simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, Equiv.symm_apply_apply])
      right_inv := fun a => Subtype.ext (Finsupp.ext fun i => by
        simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, Equiv.apply_symm_apply]) }
  have hact := act_cls φ f hf
  have hmaps : ∀ x ∈ piece R Δ d, f x ∈ piece R Δ d := by
    intro x hx
    unfold piece at hx ⊢
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hx
    refine Submodule.mem_map.2 ⟨rename φ p, ?_, ?_⟩
    · exact (mem_homogeneousSubmodule d _).2 (((mem_homogeneousSubmodule d p).1 hp).rename_isHomogeneous)
    · simp only [AlgHom.toLinearMap_apply]
      exact (hact p).symm
  have hfb : ∀ a, f (b a) = b (π a) := by
    intro a
    rw [hb, hb, hact, rename_monomial]
    all_goals rfl
  haveI : Finite (FaceMon Δ d) := finite_faceMon Δ d
  haveI : Fintype (FaceMon Δ d) := Fintype.ofFinite _
  have hcard : (Finset.univ.filter fun a : FaceMon Δ d => π a = a).card = P5P71.fixedMonomials Δ φ d := by
    have hinj : Function.Injective (fun a : FaceMon Δ d => (⇑a.1 : V → ℕ)) :=
      fun a a' h => Subtype.ext (DFunLike.coe_injective h)
    have hS : P5P71.fixedMonomials Δ φ d =
        Set.ncard ((fun a : FaceMon Δ d => (⇑a.1 : V → ℕ)) '' {a | π a = a}) := by
      unfold P5P71.fixedMonomials
      congr 1
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨hface, hsum, hfix⟩
        let a : V →₀ ℕ := Finsupp.equivFunOnFinite.symm g
        have hag : ∀ v, a v = g v := fun v => rfl
        have hsupp : a.support = Finset.univ.filter fun v => g v ≠ 0 := by
          ext v
          rw [Finsupp.mem_support_iff, Finset.mem_filter, hag]
          simp
        have hdeg : a.degree = d := by
          rw [Finsupp.degree_eq_sum]
          simp only [hag]
          exact hsum
        refine ⟨⟨a, by rw [hsupp]; exact hface, hdeg⟩, ?_, ?_⟩
        · apply Subtype.ext
          show a.mapDomain φ = a
          rw [mapDomain_fix_iff]
          intro v
          rw [hag, hag]
          exact hfix v
        · funext v
          exact hag v
      · rintro ⟨a, hfix, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · have hs : (Finset.univ.filter fun v => (⇑a.1 : V → ℕ) v ≠ 0) = a.1.support := by
            ext v
            rw [Finsupp.mem_support_iff, Finset.mem_filter]
            simp
          rw [hs]
          exact a.2.1
        · rw [← Finsupp.degree_eq_sum]
          exact a.2.2
        · have h2 : a.1.mapDomain φ = a.1 := congrArg Subtype.val hfix
          exact (mapDomain_fix_iff φ a.1).1 h2
    rw [hS, Set.ncard_image_of_injective _ hinj, ← Set.ncard_coe_finset]
    congr 1
    ext a
    simp
  refine ⟨b, π, hmaps, hb, fun a => rfl, hfb, ?_⟩
  have hdiag : ∀ a, (LinearMap.toMatrix b b (f.toLinearMap.restrict hmaps)) a a = if π a = a then 1 else 0 := by
    intro a
    rw [LinearMap.toMatrix_apply]
    have hr : (f.toLinearMap.restrict hmaps) (b a) = b (π a) := by
      apply Subtype.ext
      show f.toLinearMap (b a : FaceRing R Δ) = _
      rw [AlgHom.toLinearMap_apply]
      exact hfb a
    rw [hr, Module.Basis.repr_self, Finsupp.single_apply]
  rw [LinearMap.trace_eq_matrix_trace (b := b)]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag]
  rw [Finset.sum_boole]
  have := congrArg (Nat.cast : ℕ → R) hcard
  convert this

end P5P81K
