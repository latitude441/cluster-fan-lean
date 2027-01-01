/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The proof of `exists_regular_list` is a changed copy of the proof of `exists_isRegular_of_exists_subsingleton_ext` in Mathlib:
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: Nailin Guan.
Source: github.com/leanprover-community/mathlib4, file Mathlib/RingTheory/Depth/Rees.lean, commit 957aaac3eedba59f06dde6e25469a7a0c556097c.
Changed: the members of the sequence are taken from a linear space that generates the ideal.
-/
module

public import Mathlib
public import Library.Steps.Fckosz
public import Library.Steps.Vi96mod
public import Library.Steps.Vi96tr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section
open CategoryTheory Abelian RingTheory.Sequence MvPolynomial FCKOSZ
open scoped Pointwise

namespace VI97

section Gen
variable {k R : Type} [Field k] [Infinite k] [CommRing R] [Algebra k R] [IsNoetherianRing R]

/-- if the ideal of a linear space `V` holds a non zero divisor on `M`, then `V` holds one -/
theorem exists_regular_mem (V : Submodule k R) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] {r : R}
    (hr : r ∈ Ideal.span (V : Set R)) (h : IsSMulRegular M r) : ∃ v ∈ V, IsSMulRegular M v := by
  by_contra hcon
  push Not at hcon
  have hfin : (associatedPrimes R M).Finite := associatedPrimes.finite R M
  have hF : Finite (associatedPrimes R M) := hfin
  let p : associatedPrimes R M → Subspace k V := fun P => (P.1.restrictScalars k).comap V.subtype
  have hc : ⋃ P, (p P : Set V) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro v
    have h1 : (v : R) ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]; exact hcon v v.2
    simp only [Set.mem_iUnion] at h1 ⊢
    obtain ⟨P, hP, hv⟩ := h1
    exact ⟨⟨P, hP⟩, hv⟩
  obtain ⟨P, hP⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
  have h2 : Ideal.span (V : Set R) ≤ P.1 := by
    rw [Ideal.span_le]
    intro v hv
    have h3 : (⟨v, hv⟩ : V) ∈ p P := by rw [hP]; trivial
    exact h3
  have h4 : r ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
    simp only [Set.mem_iUnion]; exact ⟨P.1, P.2, h2 hr⟩
  rw [biUnion_associatedPrimes_eq_compl_regular] at h4
  exact h4 h

theorem quot_ne_top {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R} {x : R} (hx : x ∈ I) (h : I • (⊤ : Submodule R M) ≠ ⊤) :
    I • (⊤ : Submodule R (QuotSMulTop x M)) ≠ ⊤ := by
  intro h1
  apply h
  rw [eq_top_iff]
  intro y _
  have h2 : Submodule.mkQ (x • (⊤ : Submodule R M)) y ∈ I • (⊤ : Submodule R (QuotSMulTop x M)) := by rw [h1]; trivial
  have h3 : (I • (⊤ : Submodule R M)).map (Submodule.mkQ (x • (⊤ : Submodule R M))) = I • (⊤ : Submodule R (QuotSMulTop x M)) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [← h3] at h2
  obtain ⟨z, hz, h4⟩ := h2
  have h5 : z - y ∈ x • (⊤ : Submodule R M) := (Submodule.Quotient.eq _).mp h4
  have h6 : x • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M) := by
    rintro _ ⟨t, -, rfl⟩; exact Submodule.smul_mem_smul hx trivial
  have h7 := Submodule.sub_mem _ hz (h6 h5)
  rwa [sub_sub_cancel] at h7

/-- the theorem of Rees with the members of the sequence in a linear space `V` that generates the ideal -/
theorem exists_regular_list (V : Submodule k R) (I : Ideal R) (hI : I = Ideal.span (V : Set R)) (n : ℕ) (M : ModuleCat.{0} R) [Module.Finite R M]
    (smul_lt : I • (⊤ : Submodule R M) < ⊤) (N : ModuleCat.{0} R) [Module.Finite R N]
    (h_supp : Module.support R N = PrimeSpectrum.zeroLocus I) (h_ext : ∀ i < n, Subsingleton (Ext N M i)) :
    ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ V) ∧ IsRegular M rs := by
  induction n generalizing M with
  | zero =>
    have : Nontrivial M := (Submodule.nontrivial_iff R).mp (nontrivial_of_lt _ _ smul_lt)
    use []
    simp [isRegular_iff]
  | succ n ih =>
    have h_supp' := h_supp
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_eq_iff] at h_supp'
    have : Subsingleton (N ⟶ M) := Ext.addEquiv₀.subsingleton_congr.mp (h_ext 0 n.zero_lt_succ)
    have : Subsingleton (N →ₗ[R] M) := ModuleCat.homAddEquiv.symm.subsingleton
    obtain ⟨y, mem_ann, hy⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp this
    obtain ⟨m, hm⟩ := le_of_le_of_eq Ideal.le_radical h_supp' mem_ann
    obtain ⟨x, hxV, hx⟩ := exists_regular_mem V M (hI ▸ hm) (hy.pow m)
    have hxI : x ∈ I := hI ▸ Ideal.subset_span hxV
    have h_ext' : ∀ i < n, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) i) := by
      intro i hi
      have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext i (by omega))
      have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext (i + 1) (by omega))
      exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
        ((Ext.covariant_sequence_exact₃' N hx.smulShortComplex_shortExact) i (i + 1) rfl)
        (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
    obtain ⟨rs, len, mem, reg⟩ := ih (ModuleCat.of R (QuotSMulTop x M))
      (quot_ne_top hxI smul_lt.ne).lt_top h_ext'
    refine ⟨x :: rs, by simp [len], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hxV
      · exact mem r hr
    · exact (isRegular_cons_iff M x rs).mpr ⟨hx, reg⟩
end Gen

theorem ex_ofFn {α : Type} (rs : List α) {n : ℕ} (h : rs.length = n) : ∃ f : Fin n → α, List.ofFn f = rs := by
  subst h; exact ⟨rs.get, List.ofFn_get rs⟩

section Conv
variable {n : ℕ} {V k : Type} [Field k]

theorem ofList_take (f : Fin n → MvPolynomial V k) (i : ℕ) : Ideal.ofList ((List.ofFn f).take i) = Jc f i := by
  unfold Ideal.ofList Jc
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, by omega⟩, by simp only; omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.1, by have := j.2; omega, rfl⟩

theorem smulReg_iff {R : Type} [CommRing R] (J : Ideal R) (r : R) : IsSMulRegular (R ⧸ (J • ⊤ : Submodule R R)) r ↔ ∀ x, r * x ∈ J → x ∈ J := by
  have e : (J • ⊤ : Submodule R R) = J := by rw [smul_eq_mul, Ideal.mul_top]
  rw [e]
  constructor
  · intro h x hx
    have h1 : r • (Submodule.Quotient.mk x : R ⧸ J) = r • (Submodule.Quotient.mk 0 : R ⧸ J) := by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_zero, Submodule.Quotient.mk_zero, Submodule.Quotient.mk_eq_zero]; exact hx
    have h2 := h h1
    rwa [Submodule.Quotient.mk_zero, Submodule.Quotient.mk_eq_zero] at h2
  · intro h a b hab
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change r • _ = r • _ at hab
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab
    rw [Submodule.Quotient.eq]
    apply h
    rw [mul_sub]; exact hab

theorem isReg_iff (f : Fin n → MvPolynomial V k) : IsReg f ↔ IsWeaklyRegular (MvPolynomial V k) (List.ofFn f) := by
  have key : ∀ (i : ℕ) (hi : i < (List.ofFn f).length), IsSMulRegular (MvPolynomial V k ⧸ (Ideal.ofList ((List.ofFn f).take i) • ⊤ : Submodule (MvPolynomial V k) (MvPolynomial V k))) (List.ofFn f)[i] ↔
      ∀ x, f ⟨i, by simpa using hi⟩ * x ∈ Jc f i → x ∈ Jc f i := by
    intro i hi
    rw [smulReg_iff, ofList_take, List.getElem_ofFn]
  rw [isWeaklyRegular_iff]
  exact ⟨fun h i hi => (key i hi).mpr (h ⟨i, by simpa using hi⟩), fun h i => (key i.1 (by simp)).mp (h i.1 (by simp))⟩
end Conv

variable {n D : ℕ} {θ : Fin n → MvPolynomial (Fin n) ℂ}

theorem eval_zero_of_hom (hD : 1 ≤ D) {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous D) : eval 0 f = 0 := by
  rw [MvPolynomial.eval_zero, constantCoeff_eq]
  exact hf.coeff_eq_zero (d := 0) (by simp; omega)

theorem isReg_of_zero (hD : 1 ≤ D) (hθ : ∀ i, (θ i).IsHomogeneous D) (h0 : ∀ x : Fin n → ℂ, (∀ i, eval x (θ i) = 0) → x = 0) : IsReg θ := by
  set I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range θ) with hI
  set m : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range X) with hm
  have zI : zeroLocus ℂ I = {0} := by
    ext x
    rw [hI, zeroLocus_span, Set.mem_singleton_iff]
    constructor
    · intro h; exact h0 x fun i => by simpa [aeval_eq_eval] using h _ ⟨i, rfl⟩
    · rintro rfl _ ⟨i, rfl⟩; simpa [aeval_eq_eval] using eval_zero_of_hom hD (hθ i)
  have zm : zeroLocus ℂ m = {0} := by
    ext x
    rw [hm, zeroLocus_span, Set.mem_singleton_iff]
    constructor
    · intro h; funext i; simpa using h _ ⟨i, rfl⟩
    · rintro rfl _ ⟨i, rfl⟩; simp
  have hrad : I.radical = m.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) m, zI, zm]
  have hmtop : m ≠ ⊤ := by
    intro h
    have h1 : zeroLocus ℂ m = ∅ := by rw [h]; ext x; simp
    rw [zm] at h1; exact Set.singleton_ne_empty _ h1
  have hItop : I ≠ ⊤ := by
    intro h; rw [h, Ideal.radical_top, eq_comm, Ideal.radical_eq_top] at hrad; exact hmtop hrad
  have hs : PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ)) = PrimeSpectrum.zeroLocus (m : Set (MvPolynomial (Fin n) ℂ)) :=
    PrimeSpectrum.zeroLocus_eq_iff.mpr hrad
  let N : ModuleCat.{0} (MvPolynomial (Fin n) ℂ) := ModuleCat.of _ (MvPolynomial (Fin n) ℂ ⧸ I)
  let M : ModuleCat.{0} (MvPolynomial (Fin n) ℂ) := ModuleCat.of _ (MvPolynomial (Fin n) ℂ)
  have hN : Module.support (MvPolynomial (Fin n) ℂ) N = PrimeSpectrum.zeroLocus I := by
    rw [Module.support_eq_zeroLocus]
    change PrimeSpectrum.zeroLocus ((Module.annihilator (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I) : Ideal (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ)) = _
    rw [Ideal.annihilator_quotient]
  have lt : ∀ J : Ideal (MvPolynomial (Fin n) ℂ), J ≠ ⊤ → J • (⊤ : Submodule (MvPolynomial (Fin n) ℂ) M) < ⊤ := by
    intro J hJ
    have : J • (⊤ : Submodule (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) = J := by rw [smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.mpr (this.trans_ne hJ)
  -- the coordinates are a regular sequence, so the groups `Ext^i(ℂ[x]/I, ℂ[x])` are zero for `i < n`
  have regX : IsRegular M (List.ofFn (X : Fin n → MvPolynomial (Fin n) ℂ)) := by
    refine ⟨(isReg_iff _).mp reg_X, fun h => ?_⟩
    have h1 : Ideal.ofList (List.ofFn (X : Fin n → MvPolynomial (Fin n) ℂ)) = m := by
      unfold Ideal.ofList; rw [hm]; congr 1; ext g; simp [List.mem_ofFn]
    rw [h1] at h
    exact (lt m hmtop).ne h.symm
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular m N (hN.trans hs).le M (lt m hmtop) (List.ofFn X)
    (fun r hr => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact Ideal.subset_span ⟨i, rfl⟩) regX
  rw [List.length_ofFn] at hext
  -- a regular sequence of linear combinations of the forms
  let V : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ (Set.range θ)
  have hVI : I = Ideal.span (V : Set (MvPolynomial (Fin n) ℂ)) := by
    refine le_antisymm (Ideal.span_mono Submodule.subset_span) (Ideal.span_le.mpr ?_)
    have : V ≤ I.restrictScalars ℂ := Submodule.span_le.mpr Ideal.subset_span
    exact this
  obtain ⟨rs, hlen, hmem, hreg⟩ := exists_regular_list V I hVI n M (lt I hItop) N hN hext
  obtain ⟨f, hf⟩ := ex_ofFn rs hlen
  have fV : ∀ i, f i ∈ V := fun i => hmem _ (hf ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
  have freg : IsReg f := (isReg_iff f).mpr (hf ▸ hreg.toIsWeaklyRegular)
  have fhom : ∀ i, (f i).IsHomogeneous D := fun i => by
    have : V ≤ homogeneousSubmodule (Fin n) ℂ D := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hθ j)
    exact this (fV i)
  have JI : ∀ i, Jc f i ≤ I := fun i => Ideal.span_le.mpr (by rintro _ ⟨j, -, rfl⟩; rw [hVI]; exact Ideal.subset_span (fV j))
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0⟩ := hcon
    let S := Finset.univ.filter fun i => c i ≠ 0
    have hS : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
    set i := S.max' hS with hi
    have hci : c i ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have h1 : f i ∈ Jc f i.val := by
      have h2 : c i • f i = -∑ j ∈ Finset.univ.erase i, c j • f j := by
        rw [eq_neg_iff_add_eq_zero]; exact (Finset.add_sum_erase Finset.univ (fun j => c j • f j) (Finset.mem_univ i)).trans hc
      have h3 : c i • f i ∈ Jc f i.val := by
        rw [h2]
        refine (Jc f i.val).neg_mem (Ideal.sum_mem _ fun j hj => ?_)
        by_cases hcj : c j = 0
        · rw [hcj, zero_smul]; exact Ideal.zero_mem _
        · have h4 : j ≤ i := S.le_max' j (by simp [S, hcj])
          have h5 : j < i := lt_of_le_of_ne h4 (Finset.ne_of_mem_erase hj)
          rw [smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, h5, rfl⟩)
      have h6 : f i = C (c i)⁻¹ * (c i • f i) := by rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hci, C_1, one_mul]
      rw [h6]; exact Ideal.mul_mem_left _ _ h3
    have h7 := freg i 1 (by rw [mul_one]; exact h1)
    exact hItop ((Ideal.eq_top_iff_one _).mpr (JI _ h7))
  have hfd : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range θ)
  have hspan : Submodule.span ℂ (Set.range f) = V := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact fV i)) ?_
    rw [finrank_span_eq_card hli]
    exact finrank_range_le_card θ
  have hJ : Jc f n = Jc θ n := by
    rw [Jc_range, Jc_range]
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · rw [← Jc_range]; exact JI _
    · rintro _ ⟨i, rfl⟩
      have h1 : θ i ∈ Submodule.span ℂ (Set.range f) := by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
      have h2 : Submodule.span ℂ (Set.range f) ≤ (Ideal.span (Set.range f)).restrictScalars ℂ := Submodule.span_le.mpr Ideal.subset_span
      exact h2 h1
  exact reg_change hD fhom hθ hJ freg

/-- the number of the forms cannot be larger than the number of the variables: `x, x` in one variable have the only common zero `0`, and
they are not a regular sequence. -/
theorem plant_reg : (∀ i : Fin 2, ((fun _ => X 0 : Fin 2 → MvPolynomial (Fin 1) ℂ) i).IsHomogeneous 1) ∧
    (∀ x : Fin 1 → ℂ, (∀ i : Fin 2, eval x ((fun _ => X 0 : Fin 2 → MvPolynomial (Fin 1) ℂ) i) = 0) → x = 0) ∧
    ¬ IsReg (fun _ => X 0 : Fin 2 → MvPolynomial (Fin 1) ℂ) := by
  refine ⟨fun _ => isHomogeneous_X ℂ 0, fun x h => ?_, fun h => ?_⟩
  · funext i; have := h 0; rw [Subsingleton.elim i 0]; simpa using this
  · have h1 := h 1 1 (Ideal.subset_span ⟨0, by simp, by simp⟩)
    have h2 : Jc (fun _ => X 0 : Fin 2 → MvPolynomial (Fin 1) ℂ) (1 : Fin 2).val ≤ RingHom.ker (eval (0 : Fin 1 → ℂ)) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, -, rfl⟩
      simp [RingHom.mem_ker]
    have h3 := h2 h1
    simp [RingHom.mem_ker] at h3

end VI97
end

section
/-! The trace on the space of the intertwining maps. -/
open Module
namespace VI97
variable {G k V U : Type} [Group G] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

/-- `f ↦ T ∘ f` on the space `Hom_G(V, U)`, for a map `T` that commutes with `G` -/
def postHom (ρ : Representation k G V) (σ : Representation k G U) (T : U →ₗ[k] U) (hT : ∀ g, T ∘ₗ σ g = σ g ∘ₗ T) :
    Representation.IntertwiningMap ρ σ →ₗ[k] Representation.IntertwiningMap ρ σ where
  toFun f := LinearMap.intertwiningMap_of_isIntertwiningMap ρ σ (T ∘ₗ f.toLinearMap) (fun g v => by
    have h1 := LinearMap.congr_fun (f.isIntertwining' g) v
    have h2 := LinearMap.congr_fun (hT g) (f.toLinearMap v)
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    rw [h1, h2])
  map_add' f g := Representation.IntertwiningMap.ext (LinearMap.ext fun v => map_add T _ _)
  map_smul' c f := Representation.IntertwiningMap.ext (LinearMap.ext fun v => map_smul T c _)

theorem postHom_apply (ρ : Representation k G V) (σ : Representation k G U) (T : U →ₗ[k] U) (hT : ∀ g, T ∘ₗ σ g = σ g ∘ₗ T)
    (f : Representation.IntertwiningMap ρ σ) (v : V) : (postHom ρ σ T hT f).toLinearMap v = T (f.toLinearMap v) := rfl

variable [FiniteDimensional k V] [FiniteDimensional k U]

/-- the trace of `f ↦ T f A` on `Hom(V, U)` -/
theorem trace_sandwich (A : V →ₗ[k] V) (T : U →ₗ[k] U) :
    LinearMap.trace k (V →ₗ[k] U) (LinearMap.llcomp k V U U T ∘ₗ LinearMap.lcomp k U A) = LinearMap.trace k V A * LinearMap.trace k U T := by
  have h1 : (dualTensorHomEquiv k V U).conj (TensorProduct.map (Dual.transpose (R := k) A) T) = LinearMap.llcomp k V U U T ∘ₗ LinearMap.lcomp k U A := by
    refine LinearMap.ext fun f => ?_
    obtain ⟨x, rfl⟩ := (dualTensorHomEquiv k V U).surjective f
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul φ u => ext v; simp [dualTensorHomEquiv]; rfl
  rw [← h1]
  refine (LinearMap.trace_conj' (R := k) (M := TensorProduct k (Dual k V) U) (N := V →ₗ[k] U) (TensorProduct.map (Dual.transpose (R := k) A) T) (dualTensorHomEquiv k V U)).trans ?_
  rw [LinearMap.trace_tensorProduct', LinearMap.trace_transpose']

theorem trace_postHom [Fintype G] (hG : (Nat.card G : k) ≠ 0) (ρ : Representation k G V) (σ : Representation k G U) (T : U →ₗ[k] U) (hT : ∀ g, T ∘ₗ σ g = σ g ∘ₗ T) :
    LinearMap.trace k _ (postHom ρ σ T hT) = (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character g⁻¹ * LinearMap.trace k U (T ∘ₗ σ g) := by
  -- the projection on the intertwining maps
  let L := V →ₗ[k] U
  let A : G → (L →ₗ[k] L) := fun g => LinearMap.llcomp k V U U (σ g) ∘ₗ LinearMap.lcomp k U (ρ g⁻¹)
  have hA : ∀ g (f : L), A g f = σ g ∘ₗ f ∘ₗ ρ g⁻¹ := fun g f => rfl
  let i : Representation.IntertwiningMap ρ σ →ₗ[k] L :=
    { toFun := fun f => f.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinv : ∀ (f : L) (h : G), (∑ g, A g f) ∘ₗ ρ h = σ h ∘ₗ ∑ g, A g f := by
    intro f h
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    change σ g (f (ρ g⁻¹ (ρ h v))) = σ h (σ (h⁻¹ * g) (f (ρ (h⁻¹ * g)⁻¹ v)))
    rw [← Module.End.mul_apply (σ h), ← map_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  let P : L →ₗ[k] Representation.IntertwiningMap ρ σ :=
    { toFun := fun f => LinearMap.intertwiningMap_of_isIntertwiningMap ρ σ ((Nat.card G : k)⁻¹ • ∑ g, A g f) (fun h v => by
        have := LinearMap.congr_fun (hinv f h) v
        simp only [LinearMap.comp_apply] at this
        rw [LinearMap.smul_apply, LinearMap.smul_apply, this, map_smul])
      map_add' := fun f g => Representation.IntertwiningMap.ext (by
        change (Nat.card G : k)⁻¹ • ∑ h, A h (f + g) = (Nat.card G : k)⁻¹ • ∑ h, A h f + (Nat.card G : k)⁻¹ • ∑ h, A h g
        simp only [map_add, Finset.sum_add_distrib, smul_add])
      map_smul' := fun c f => Representation.IntertwiningMap.ext (by
        change (Nat.card G : k)⁻¹ • ∑ h, A h (c • f) = c • ((Nat.card G : k)⁻¹ • ∑ h, A h f)
        simp only [map_smul, ← Finset.smul_sum]; rw [smul_comm]) }
  have hPi : ∀ f, P (i f) = f := by
    intro f
    refine Representation.IntertwiningMap.ext ?_
    change (Nat.card G : k)⁻¹ • ∑ g, A g f.toLinearMap = f.toLinearMap
    have h1 : ∀ g, A g f.toLinearMap = f.toLinearMap := by
      intro g
      rw [hA, f.isIntertwining' g⁻¹, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hG, one_smul]
  have h2 : postHom ρ σ T hT = P ∘ₗ (LinearMap.llcomp k V U U T ∘ₗ i) := by
    refine LinearMap.ext fun f => ?_
    have h3 := hPi (postHom ρ σ T hT f)
    exact h3.symm
  have h4 : (LinearMap.llcomp k V U U T ∘ₗ i) ∘ₗ P = (Nat.card G : k)⁻¹ • ∑ g, (LinearMap.llcomp k V U U (T ∘ₗ σ g) ∘ₗ LinearMap.lcomp k U (ρ g⁻¹)) := by
    refine LinearMap.ext fun f => ?_
    change T ∘ₗ ((Nat.card G : k)⁻¹ • ∑ g, A g f) = _
    refine LinearMap.ext fun v => ?_
    change T (((Nat.card G : k)⁻¹ • ∑ g, A g f) v) = _
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  rw [h2, LinearMap.trace_comp_comm', h4, map_smul, map_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun g _ => trace_sandwich _ _
end VI97
end

section
/-! The group `W` and the rotation on the top homology of `X = CPF(W)`, as a representation and a map that commutes with it. -/
namespace VI97
open Finset F16 F18

section Sign
variable {V : Type} [LinearOrder V]
open private HXTROAux.osign_delete HXTROAux.posSign from Library.Steps.Ltj

theorem osign_mul (g g' : Equiv.Perm V) (s : Finset V) : LCTRO.osign (g * g') s = LCTRO.osign g (s.map g'.toEmbedding) * LCTRO.osign g' s := by
  induction hc : s.card generalizing s with
  | zero => rw [Finset.card_eq_zero.mp hc]; simp [LCTRO.osign]
  | succ m ih =>
    obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have h0 := ih (s.erase x) (by rw [Finset.card_erase_of_mem hx]; omega)
    have h1 := HXTROAux.osign_delete g' s hx
    have h2 := HXTROAux.osign_delete g (s.map g'.toEmbedding) (x := g' x) (Finset.mem_map_of_mem g'.toEmbedding hx)
    have h3 := HXTROAux.osign_delete (g * g') s hx
    have e1 : (s.map g'.toEmbedding).map g.toEmbedding = s.map (g * g').toEmbedding := by rw [Finset.map_map]; rfl
    have e2 : (s.map g'.toEmbedding).erase (g' x) = (s.erase x).map g'.toEmbedding := (Finset.map_erase g'.toEmbedding s x).symm
    rw [e1, e2] at h2
    rw [h0] at h3
    have n1 : ∀ (t : Finset V) (y : V), HXTROAux.posSign t y * HXTROAux.posSign t y = 1 := by
      intro t y; unfold HXTROAux.posSign; rw [← mul_pow]; simp
    change _ * HXTROAux.posSign _ (g (g' x)) = _ at h3
    set a := HXTROAux.posSign (s.map (g * g').toEmbedding) (g (g' x))
    set b := HXTROAux.posSign (s.map g'.toEmbedding) (g' x)
    set c := HXTROAux.posSign s x
    have ha := n1 (s.map (g * g').toEmbedding) (g (g' x))
    have hb := n1 (s.map g'.toEmbedding) (g' x)
    change a * a = 1 at ha
    change b * b = 1 at hb
    set A := LCTRO.osign (g * g') s
    set G := LCTRO.osign g (s.map g'.toEmbedding)
    set G' := LCTRO.osign g' s
    set U := LCTRO.osign g ((s.erase x).map g'.toEmbedding)
    set U' := LCTRO.osign g' (s.erase x)
    calc A = A * a * a := by rw [mul_assoc, ha, mul_one]
      _ = (c * U') * U * a := by rw [h3]; ring
      _ = (G' * b) * U * a := by rw [h1]
      _ = G' * (b * U) * a := by ring
      _ = G' * (G * a) * a := by rw [h2]
      _ = G * G' * (a * a) := by ring
      _ = G * G' := by rw [ha, mul_one]

theorem osign_one (s : Finset V) : LCTRO.osign (1 : Equiv.Perm V) s = 1 := by
  unfold LCTRO.osign
  rw [Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
  rintro p - ⟨h1, h2⟩
  exact lt_asymm h1 h2
end Sign

section Hom
variable {V : Type} [Fintype V] [LinearOrder V] {X : Finset (Finset V)}

/-- the value of the image chain on the image face -/
theorem pu_map (g : Equiv.Perm V) (k : ℕ) (z : LCTRO.Fc V X k → ℚ) (s : LCTRO.Fc V X k) (t : LCTRO.Fc V X k) (h : t.1 = s.1.map g.toEmbedding) :
    VI96.pu g X X k z t = LCTRO.osign g s.1 * z s := by
  rw [VI96.pu_apply]
  refine (Finset.sum_eq_single s ?_ ?_).trans ?_
  · intro u _ hu
    rw [ite_eq_right, zero_mul]
    intro h1; exact hu (Subtype.ext (Finset.map_injective _ (h1.symm.trans h)))
  · intro h1; exact absurd (Finset.mem_univ _) h1
  · rw [ite_eq_left h]

theorem pu_mul (g g' : Equiv.Perm V) (hg : ∀ s, s ∈ X ↔ s.map g.toEmbedding ∈ X) (hg' : ∀ s, s ∈ X ↔ s.map g'.toEmbedding ∈ X) (k : ℕ) (z : LCTRO.Fc V X k → ℚ) :
    VI96.pu (g * g') X X k z = VI96.pu g X X k (VI96.pu g' X X k z) := by
  funext t
  have pre : ∀ (p : Equiv.Perm V), (∀ s, s ∈ X ↔ s.map p.toEmbedding ∈ X) → ∀ t : LCTRO.Fc V X k, ∃ s : LCTRO.Fc V X k, t.1 = s.1.map p.toEmbedding := by
    intro p hp t
    have h1 : t.1 = (t.1.map p.symm.toEmbedding).map p.toEmbedding := by rw [Finset.map_map]; ext a; simp
    exact ⟨⟨t.1.map p.symm.toEmbedding, (hp _).mpr (h1 ▸ t.2.1), by rw [Finset.card_map]; exact t.2.2⟩, h1⟩
  obtain ⟨s, hs⟩ := pre g hg t
  obtain ⟨u, hu⟩ := pre g' hg' s
  have h2 : t.1 = u.1.map (g * g').toEmbedding := by rw [hs, hu, Finset.map_map]; rfl
  rw [pu_map (g * g') k z u t h2, pu_map g k _ s t hs, pu_map g' k z u s hu, osign_mul, hu, mul_assoc]

theorem pu_one (k : ℕ) (z : LCTRO.Fc V X k → ℚ) : VI96.pu (1 : Equiv.Perm V) X X k z = z := by
  funext t
  rw [pu_map 1 k z t t (by ext a; simp; rfl), osign_one, one_mul]

theorem puH_mul (g g' : Equiv.Perm V) (hg : ∀ s, s ∈ X ↔ s.map g.toEmbedding ∈ X) (hg' : ∀ s, s ∈ X ↔ s.map g'.toEmbedding ∈ X)
    (h : ∀ s, s ∈ X ↔ s.map (g * g').toEmbedding ∈ X) (k : ℕ) : VI96.puH (g * g') h k = VI96.puH g hg k ∘ₗ VI96.puH g' hg' k := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ : ∃ z, LCTRO.hcls V X k z = x := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.comp_apply, VI96.puH_cls, VI96.puH_cls, VI96.puH_cls]
  congr 1
  exact Subtype.ext (pu_mul g g' hg hg' k z)

theorem puH_one (h : ∀ s, s ∈ X ↔ s.map (1 : Equiv.Perm V).toEmbedding ∈ X) (k : ℕ) : VI96.puH (1 : Equiv.Perm V) h k = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ : ∃ z, LCTRO.hcls V X k z = x := Submodule.Quotient.mk_surjective _ x
  rw [VI96.puH_cls]
  exact congrArg _ (Subtype.ext (pu_one k z.1))
end Hom

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : F18.CoxFactor)

theorem haut (k : ℕ) (w : Q.G) : IsSimpAut (cpf Q.cs Q.chi) ((F16.Rx Q.chi)^[k] ∘ act Q.cs w) := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q w)

/-- the permutation `v ↦ R^k (w v)` of the vertices of `X` -/
noncomputable def gw (k : ℕ) (w : Q.G) : Equiv.Perm (LTJ.Vt Q) := (RT.perm_of (haut Q k w)).choose
theorem gw_val (k : ℕ) (w : Q.G) (v : LTJ.Vt Q) : (gw Q k w v).1 = (F16.Rx Q.chi)^[k] (act Q.cs w v.1) := (RT.perm_of (haut Q k w)).choose_spec v

theorem gw_iff (k : ℕ) (w : Q.G) (s : Finset (LTJ.Vt Q)) : s ∈ LTJ.Xc Q ↔ s.map (gw Q k w).toEmbedding ∈ LTJ.Xc Q := (RT.map_iff (haut Q k w) (gw_val Q k w) s).symm

/-- the top reduced rational homology of `X` -/
abbrev HX : Type := LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (Fintype.card Q.B)

/-- the map that `v ↦ R^k (w v)` gives on the top homology of `X` -/
noncomputable def hw (k : ℕ) (w : Q.G) : HX Q →ₗ[ℚ] HX Q := VI96.puH (gw Q k w) (gw_iff Q k w) (Fintype.card Q.B)

theorem hw_induced (k : ℕ) (w : Q.G) : LTJ.Induced Q (gw Q k w) (fun m => VI96.puH (gw Q k w) (gw_iff Q k w) m) := by
  intro m z z' hz
  dsimp only
  rw [VI96.puH_cls]
  exact congrArg _ (Subtype.ext hz.symm)

theorem hw_congr {g g' : Equiv.Perm (LTJ.Vt Q)} (e : g = g') (h h') (k : ℕ) : VI96.puH (X := LTJ.Xc Q) (X' := LTJ.Xc Q) g h k = VI96.puH g' h' k := by subst e; rfl

theorem gw_one : gw Q 0 1 = 1 := Equiv.ext fun v => Subtype.ext (by rw [gw_val, F52.Shared.act_one]; rfl)
theorem gw_mul (k : ℕ) (w u : Q.G) : gw Q k (w * u) = gw Q k w * gw Q 0 u := Equiv.ext fun v => Subtype.ext (by
  rw [Equiv.Perm.mul_apply, gw_val, gw_val, gw_val, F52.Shared.act_mul]; rfl)
theorem gw_comm (k : ℕ) (w : Q.G) : gw Q k w = gw Q 0 w * gw Q k 1 := Equiv.ext fun v => Subtype.ext (by
  rw [Equiv.Perm.mul_apply, gw_val, gw_val, gw_val, F52.Shared.act_one, F52.Shared.rx_iter_act Q k w v.1 v.2]; rfl)

theorem hw_mul (k : ℕ) (w u : Q.G) : hw Q k (w * u) = hw Q k w ∘ₗ hw Q 0 u := by
  unfold hw
  rw [← puH_mul _ _ (gw_iff Q k w) (gw_iff Q 0 u) (gw_mul Q k w u ▸ gw_iff Q k (w * u))]
  exact hw_congr Q (gw_mul Q k w u) _ _ _
theorem hw_comm (k : ℕ) (w : Q.G) : hw Q k w = hw Q 0 w ∘ₗ hw Q k 1 := by
  unfold hw
  rw [← puH_mul _ _ (gw_iff Q 0 w) (gw_iff Q k 1) (gw_comm Q k w ▸ gw_iff Q k w)]
  exact hw_congr Q (gw_comm Q k w) _ _ _

/-- `H ⊗ ℂ` as a representation of `W` -/
noncomputable def HC : Representation ℂ Q.G (TensorProduct ℚ ℂ (HX Q)) where
  toFun w := (hw Q 0 w).baseChange ℂ
  map_one' := by
    have : hw Q 0 1 = LinearMap.id := by
      unfold hw; rw [hw_congr Q (gw_one Q) (gw_iff Q 0 1) (gw_one Q ▸ gw_iff Q 0 1), puH_one]
    rw [this, LinearMap.baseChange_id]; rfl
  map_mul' w u := by rw [hw_mul, LinearMap.baseChange_comp]; rfl

/-- `R^k` on `H ⊗ ℂ` -/
noncomputable def RC (k : ℕ) : TensorProduct ℚ ℂ (HX Q) →ₗ[ℂ] TensorProduct ℚ ℂ (HX Q) := (hw Q k 1).baseChange ℂ

theorem RC_HC (k : ℕ) (w : Q.G) : RC Q k ∘ₗ HC Q w = (hw Q k w).baseChange ℂ := by
  change (hw Q k 1).baseChange ℂ ∘ₗ (hw Q 0 w).baseChange ℂ = _
  rw [← LinearMap.baseChange_comp, ← hw_mul, one_mul]

theorem RC_comm (k : ℕ) (w : Q.G) : RC Q k ∘ₗ HC Q w = HC Q w ∘ₗ RC Q k := by
  rw [RC_HC]
  change _ = (hw Q 0 w).baseChange ℂ ∘ₗ (hw Q k 1).baseChange ℂ
  rw [← LinearMap.baseChange_comp, ← hw_comm]

theorem RC_trace (k : ℕ) (w : Q.G) : LinearMap.trace ℂ _ (RC Q k ∘ₗ HC Q w) = ((LinearMap.trace ℚ _ (hw Q k w) : ℚ) : ℂ) := by
  rw [RC_HC, LinearMap.trace_baseChange]; rfl

end VI97
end

section
/-! The `q`-Kirkman polynomial of a matrix representation, and its invariance under a real change of the coordinates. -/
namespace VI97
open MvPolynomial FCKOSZ Matrix VI96

variable {n : ℕ} {G : Type} [Group G]

theorem _root_.Representation.char_iso_of {k V U : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    {ρ : Representation k G V} {σ : Representation k G U} (e : V ≃ₗ[k] U) {g : G} (h : ∀ x, e (ρ g x) = σ g (e x)) : ρ.character g = σ.character g := by
  have : σ g = e.conj (ρ g) := LinearMap.ext fun y => by rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]
  unfold Representation.character
  rw [this]
  exact (LinearMap.trace_conj' _ _).symm

/-- `Λ^j V_ℂ` for a real matrix representation -/
noncomputable def extG (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : Representation ℂ G (⋀[ℂ]^j (Fin n → ℂ)) where
  toFun w := exteriorPower.map j (Matrix.toLin' ((ρ w).map (algebraMap ℝ ℂ)))
  map_one' := by
    rw [map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one, exteriorPower.map_id]; rfl
  map_mul' a b := by
    rw [map_mul, Matrix.map_mul, Matrix.toLin'_mul, exteriorPower.map_comp]; rfl

theorem extG_char (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (w : G) : (extG ρ j).character w = ((el (ρ w) j : ℝ) : ℂ) := by
  rw [← el_map, ← trace_ext]; rfl

/-- `f_i(q) = ∑_d dim Hom_G(Λ^(n-i) V_ℂ, (ℂ[V]/(Θ))_d) q^d` -/
noncomputable def kirkG (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → MvPolynomial (Fin n) ℂ)
    (h : ∀ g, Id θ ≤ (Id θ).comap (pact ρ g)) (i : ℕ) (q : ℂ) : ℂ :=
  ∑ᶠ d : ℕ, (Module.finrank ℂ (Representation.IntertwiningMap (extG ρ (n - i)) (pieR ρ (Id θ) h d)) : ℂ) * q ^ d

theorem sub_X (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : FCKOSZ.sub A (X i) = comb A X i := aeval_X _ i
theorem sub_sub' (A B : Matrix (Fin n) (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) : FCKOSZ.sub A (FCKOSZ.sub B p) = FCKOSZ.sub (B * A) p := by
  have : (FCKOSZ.sub A).comp (FCKOSZ.sub B) = FCKOSZ.sub (B * A) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, sub_X, sub_X, map_comb, ← comb_comb]
    congr 1; funext j; exact sub_X A j
  exact DFunLike.congr_fun this p
theorem sub_one' (p : MvPolynomial (Fin n) ℂ) : FCKOSZ.sub 1 p = p := by
  have : FCKOSZ.sub (1 : Matrix (Fin n) (Fin n) ℂ) = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => by rw [sub_X, comb_one]; rfl
  rw [this]; rfl
theorem sub_eval (A : Matrix (Fin n) (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) : eval v (FCKOSZ.sub A p) = eval (A *ᵥ v) p := by
  have : (aeval v : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).comp (FCKOSZ.sub A) = aeval (A *ᵥ v) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, sub_X, aeval_X]
    simp [comb, mulVec, dotProduct]
  have h := DFunLike.congr_fun this p
  simpa [aeval_eq_eval] using h

/-- the change of the coordinates on the quotient -/
theorem piece_equiv {A B : Matrix (Fin n) (Fin n) ℂ} (hAB : A * B = 1) (hBA : B * A = 1) (I J : Ideal (MvPolynomial (Fin n) ℂ))
    (h1 : ∀ p ∈ I, FCKOSZ.sub A p ∈ J) (h2 : ∀ p ∈ J, FCKOSZ.sub B p ∈ I) (d : ℕ) :
    ∃ e : piece I d ≃ₗ[ℂ] piece J d, ∀ (p : MvPolynomial (Fin n) ℂ) (hp : p.IsHomogeneous d),
      e ⟨Ideal.Quotient.mk I p, p, hp, rfl⟩ = ⟨Ideal.Quotient.mk J (FCKOSZ.sub A p), _, sub_graded A d p hp, rfl⟩ := by
  have mk : ∀ (C : Matrix (Fin n) (Fin n) ℂ) (I J : Ideal (MvPolynomial (Fin n) ℂ)) (h : ∀ p ∈ I, FCKOSZ.sub C p ∈ J), ∃ f : piece I d →ₗ[ℂ] piece J d,
      ∀ (p : MvPolynomial (Fin n) ℂ) (hp : p.IsHomogeneous d), f ⟨Ideal.Quotient.mk I p, p, hp, rfl⟩ = ⟨Ideal.Quotient.mk J (FCKOSZ.sub C p), _, sub_graded C d p hp, rfl⟩ := by
    intro C I J h
    let F : (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ J) := Ideal.quotientMapₐ J (FCKOSZ.sub C) h
    have hF : ∀ x ∈ piece I d, F.toLinearMap x ∈ piece J d := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
      exact mem_piece.2 ⟨_, sub_graded C d f hf, rfl⟩
    exact ⟨F.toLinearMap.restrict hF, fun p hp => rfl⟩
  obtain ⟨f, hf⟩ := mk A I J h1
  obtain ⟨g, hg⟩ := mk B J I h2
  refine ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext ?_) (LinearMap.ext ?_), hf⟩
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
    rw [LinearMap.comp_apply, hg p hp, hf _ (sub_graded B d p hp)]
    refine Subtype.ext ?_
    change Ideal.Quotient.mk J (FCKOSZ.sub A (FCKOSZ.sub B p)) = Ideal.Quotient.mk J p
    rw [sub_sub', hBA, sub_one']
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
    rw [LinearMap.comp_apply, hf p hp, hg _ (sub_graded A d p hp)]
    refine Subtype.ext ?_
    change Ideal.Quotient.mk I (FCKOSZ.sub B (FCKOSZ.sub A p)) = Ideal.Quotient.mk I p
    rw [sub_sub', hAB, sub_one']

variable {ρ ρ' : G →* Matrix (Fin n) (Fin n) ℝ} {P P' : Matrix (Fin n) (Fin n) ℝ}

theorem cmul {A B : Matrix (Fin n) (Fin n) ℝ} : (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := Matrix.map_mul
theorem cone : (1 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem el_conjP (hP : P * P' = 1) (hP' : P' * P = 1) (hρ : ∀ g, ρ' g * P = P * ρ g) (g : G) (j : ℕ) : el (ρ' g) j = el (ρ g) j := by
  refine el_congr (fun s => ?_) j
  have h1 : ρ' g = P * ρ g * P' := by rw [← hρ, Matrix.mul_assoc, hP, Matrix.mul_one]
  have h2 : 1 + s • ρ' g = P * (1 + s • ρ g) * P' := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hP, h1, Matrix.mul_smul, Matrix.smul_mul]
  have h3 : P.det * P'.det = 1 := by rw [← Matrix.det_mul, hP, Matrix.det_one]
  rw [h2, Matrix.det_mul, Matrix.det_mul]
  linear_combination (1 + s • ρ g).det * h3

theorem pieR_mk (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (h : ∀ g, I ≤ I.comap (pact ρ g)) (d : ℕ) (g : G) (p : MvPolynomial (Fin n) ℂ)
    (hp : p.IsHomogeneous d) : pieR ρ I h d g ⟨Ideal.Quotient.mk I p, p, hp, rfl⟩ = ⟨Ideal.Quotient.mk I (pact ρ g p), _, pact_graded ρ g d p hp, rfl⟩ := rfl

theorem pact_sub (hρ : ∀ g, ρ' g * P = P * ρ g) (g : G) (p : MvPolynomial (Fin n) ℂ) :
    FCKOSZ.sub (P.map (algebraMap ℝ ℂ)) (pact ρ' g p) = pact ρ g (FCKOSZ.sub (P.map (algebraMap ℝ ℂ)) p) := by
  unfold pact
  rw [sub_sub', sub_sub', ← cmul, ← cmul, hρ]

theorem piece_char (hP : P * P' = 1) (hP' : P' * P = 1) (hρ : ∀ g, ρ' g * P = P * ρ g) (θ θ' : Fin n → MvPolynomial (Fin n) ℂ)
    (hθ : ∀ i, θ' i = FCKOSZ.sub (P.map (algebraMap ℝ ℂ)) (θ i))
    (h : ∀ g, Id θ ≤ (Id θ).comap (pact ρ' g)) (h' : ∀ g, Id θ' ≤ (Id θ').comap (pact ρ g)) (d : ℕ) (g : G) :
    (pieR ρ' (Id θ) h d).character g = (pieR ρ (Id θ') h' d).character g := by
  have a1 : P.map (algebraMap ℝ ℂ) * P'.map (algebraMap ℝ ℂ) = 1 := by rw [← cmul, hP, cone]
  have a2 : P'.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) = 1 := by rw [← cmul, hP', cone]
  have b1 : Id θ ≤ (Id θ').comap (FCKOSZ.sub (P.map (algebraMap ℝ ℂ))) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j, hθ j⟩
  have b2 : Id θ' ≤ (Id θ).comap (FCKOSZ.sub (P'.map (algebraMap ℝ ℂ))) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine Ideal.subset_span ⟨j, ?_⟩
    rw [hθ, sub_sub', a1, sub_one']
  obtain ⟨e, he⟩ := piece_equiv a1 a2 (Id θ) (Id θ') (fun p hp => b1 hp) (fun p hp => b2 hp) d
  have key : ∀ x, e (pieR ρ' (Id θ) h d g x) = pieR ρ (Id θ') h' d g (e x) := by
    rintro ⟨x, hx⟩
    obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
    rw [he p hp, pieR_mk ρ' (Id θ) h d g p hp, pieR_mk ρ (Id θ') h' d g _ (sub_graded _ d p hp), he _ (pact_graded ρ' g d p hp)]
    exact Subtype.ext (congrArg (Ideal.Quotient.mk (Id θ')) (pact_sub hρ g p))
  exact Representation.char_iso_of e key

theorem dim_char [Fintype G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (h : ∀ g, I ≤ I.comap (pact ρ g)) (j d : ℕ) :
    (Module.finrank ℂ (Representation.IntertwiningMap (extG ρ j) (pieR ρ I h d)) : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, (pieR ρ I h d).character g * ((el (ρ g⁻¹) j : ℝ) : ℂ) := by
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  rw [extG_char]

/-- **the invariance**: `ρ' = P ρ P⁻¹`, `Θ' = Θ ∘ P`: the two `q`-Kirkman polynomials are equal -/
theorem kirk_conj [Finite G] (hP : P * P' = 1) (hP' : P' * P = 1) (hρ : ∀ g, ρ' g * P = P * ρ g) (θ θ' : Fin n → MvPolynomial (Fin n) ℂ)
    (hθ : ∀ i, θ' i = FCKOSZ.sub (P.map (algebraMap ℝ ℂ)) (θ i))
    (h : ∀ g, Id θ ≤ (Id θ).comap (pact ρ' g)) (h' : ∀ g, Id θ' ≤ (Id θ').comap (pact ρ g)) (i : ℕ) (q : ℂ) : kirkG ρ' θ h i q = kirkG ρ θ' h' i q := by
  have := Fintype.ofFinite G
  have key : ∀ d, (Module.finrank ℂ (Representation.IntertwiningMap (extG ρ' (n - i)) (pieR ρ' (Id θ) h d)) : ℂ) =
      (Module.finrank ℂ (Representation.IntertwiningMap (extG ρ (n - i)) (pieR ρ (Id θ') h' d)) : ℂ) := by
    intro d
    rw [dim_char ρ' (Id θ) h, dim_char ρ (Id θ') h']
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [el_conjP hP hP' hρ, piece_char hP hP' hρ θ θ' hθ h h']
  unfold kirkG
  exact finsum_congr fun d => by rw [key d]

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
theorem kirk_eq (Q : F18.CoxFactor) (θ h i q) : VI96.kirk Q θ h i q = kirkG (VI96.rF Q) θ h i q := rfl
end VI97
end

section
namespace VI97
open MvPolynomial Matrix FCKOSZ F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Gen
variable {n : ℕ} {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

/-- the clauses (1) and (2) of Theorem 9.3 with a matrix representation: forms of one degree, `0` the only common zero, equivariant -/
def Equi (θ : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ g (x : Fin n → ℂ) i, eval ((ρ g).map (algebraMap ℝ ℂ) *ᵥ x) (θ i) = ∑ j, (ρ g).map (algebraMap ℝ ℂ) i j * eval x (θ j)

variable {ρ} {θ : Fin n → MvPolynomial (Fin n) ℂ}

theorem Equi.pact (h : Equi ρ θ) (g : G) (i : Fin n) : FCKOSZ.pact ρ g (θ i) = comb ((ρ g⁻¹).map (algebraMap ℝ ℂ)) θ i := by
  refine MvPolynomial.funext fun x => ?_
  rw [actP, h]
  simp [comb]

theorem Equi.stable (h : Equi ρ θ) (g : G) : VI96.Id θ ≤ (VI96.Id θ).comap (FCKOSZ.pact ρ g) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  change FCKOSZ.pact ρ g (θ i) ∈ VI96.Id θ
  rw [h.pact]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem cmulVec_zero {P P' : Matrix (Fin n) (Fin n) ℝ} (hP' : P' * P = 1) {x : Fin n → ℂ} (h : P.map (algebraMap ℝ ℂ) *ᵥ x = 0) : x = 0 := by
  have h1 := congrArg (fun y => P'.map (algebraMap ℝ ℂ) *ᵥ y) h
  simp only [mulVec_mulVec, mulVec_zero] at h1
  rwa [← cmul, hP', cone, one_mulVec] at h1

/-- the pull-back of an equivariant system by a real change of the coordinates is dual to the coordinates -/
theorem Equi.dual {ρ' : G →* Matrix (Fin n) (Fin n) ℝ} {P P' : Matrix (Fin n) (Fin n) ℝ} (hP : P * P' = 1) (hP' : P' * P = 1) (hρ : ∀ g, ρ' g * P = P * ρ g)
    (h : Equi ρ' θ) : IsDual ρ (fun i => FCKOSZ.sub (P.map (algebraMap ℝ ℂ)) (θ i)) := by
  have hd : (P'.map (algebraMap ℝ ℂ)).det * (P.map (algebraMap ℝ ℂ)).det = 1 := by rw [← Matrix.det_mul, ← cmul, hP', cone, Matrix.det_one]
  refine ⟨P'.map (algebraMap ℝ ℂ), IsUnit.of_mul_eq_one _ hd, fun g i => ?_⟩
  have e1 : (fun j => FCKOSZ.pact ρ g (FCKOSZ.sub (P.map (algebraMap ℝ ℂ)) (θ j))) =
      comb ((ρ' g⁻¹).map (algebraMap ℝ ℂ)) (fun j => FCKOSZ.sub (P.map (algebraMap ℝ ℂ)) (θ j)) := by
    funext j
    rw [← pact_sub hρ, h.pact, map_comb]
  rw [map_comb, e1, comb_comb, comb_comb, ← cmul, ← cmul]
  have e2 : P' * ρ' g⁻¹ = ρ g⁻¹ * P' := by
    calc P' * ρ' g⁻¹ = P' * (ρ' g⁻¹ * P) * P' := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hP, Matrix.mul_one]
      _ = ρ g⁻¹ * P' := by rw [hρ, ← Matrix.mul_assoc, hP', Matrix.one_mul]
  rw [e2]
end Gen

variable (Q : F18.CoxFactor)

/-- `W` in the orthonormal coordinates of a realization `R` as a group of isometries of `ℝ^n` -/
noncomputable def rhoR {Q : F18.CoxFactor} {n : ℕ} (R : C86.Rlz Q.cs n) : Q.G →* Matrix (Fin n) (Fin n) ℝ :=
  (NCL.matH R.G).comp R.e.toMonoidHom

variable {Q}
theorem rhoR_apply (R : C86.Rlz Q.cs (Fintype.card Q.B)) (w : Q.G) : rhoR R w = NCL.mat (R.f w) := rfl

/-- the change of the coordinates: from the simple roots to the orthonormal basis -/
theorem exists_P (R : C86.Rlz Q.cs (Fintype.card Q.B)) : ∃ P P' : Matrix (Fin (Fintype.card Q.B)) (Fin (Fintype.card Q.B)) ℝ, P * P' = 1 ∧ P' * P = 1 ∧
    ∀ w, rhoR R w * P = P * VI96.rF Q w := by
  let e := Fintype.equivFin Q.B
  let L : (Fin (Fintype.card Q.B) → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card Q.B) → ℝ) :=
    ((LinearEquiv.funCongrLeft ℝ ℝ e).trans (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm).trans (R.φ.trans (WithLp.linearEquiv 2 ℝ (Fin (Fintype.card Q.B) → ℝ)))
  have hL : ∀ v : Q.B →₀ ℝ, L (fun i => v (e.symm i)) = (R.φ v).ofLp := by
    intro v
    change (R.φ ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm _)).ofLp = _
    congr 2
    ext b
    simp [LinearMap.funLeft]
  refine ⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap, ?_, ?_, fun w => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨v, hv⟩ : ∃ v : Q.B →₀ ℝ, (fun i => v (e.symm i)) = (Pi.single i 1 : Fin (Fintype.card Q.B) → ℝ) :=
      ⟨Finsupp.equivFunOnFinite.symm fun b => (Pi.single i 1 : Fin (Fintype.card Q.B) → ℝ) (e b), by funext j; simp⟩
    rw [← hv, ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 : ∀ u : Q.B →₀ ℝ, LinearMap.toMatrix' L.toLinearMap *ᵥ (fun i => u (e.symm i)) = (R.φ u).ofLp := fun u => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; exact hL u
    have h2 : VI96.rF Q w *ᵥ (fun i => v (e.symm i)) = fun i => (F16.CoxeterSystem.geometricRepresentation Q.cs w v : Q.B →₀ ℝ) (e.symm i) := by
      funext j
      have := congrFun (VI96.sM_vec w v) (e.symm j)
      rw [← this]
      change ∑ x, VI96.sM w (e.symm j) (e.symm x) * v (e.symm x) = ∑ x, VI96.sM w (e.symm j) x * v x
      exact Equiv.sum_comp e.symm fun x => VI96.sM w (e.symm j) x * v x
    rw [h1, h2, h1, rhoR_apply, NCL.mat_ofLp, R.apply]

/-- in orthonormal coordinates `w⁻¹` is the transpose of `w`, so the characters of `Λ^i V` are the same at `w` and `w⁻¹` -/
theorem rhoR_inv (R : C86.Rlz Q.cs (Fintype.card Q.B)) (w : Q.G) (j : ℕ) : VI96.el (rhoR R w⁻¹) j = VI96.el (rhoR R w) j := by
  have h1 : (rhoR R w)ᵀ * rhoR R w = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => dotProduct_eq _ _ fun u => ?_
    rw [← mulVec_mulVec, one_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
    have h2 := (R.f w).inner_map_map (WithLp.toLp 2 u) (WithLp.toLp 2 (Pi.single i 1))
    rw [NCL.inner_dot, NCL.inner_dot] at h2
    rw [rhoR_apply, NCL.mat_mulVec, NCL.mat_mulVec, dotProduct_comm _ u]
    exact h2
  have h3 : rhoR R w⁻¹ = (rhoR R w)ᵀ := by
    have h4 : rhoR R w * rhoR R w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc rhoR R w⁻¹ = ((rhoR R w)ᵀ * rhoR R w) * rhoR R w⁻¹ := by rw [h1, Matrix.one_mul]
      _ = (rhoR R w)ᵀ := by rw [Matrix.mul_assoc, h4, Matrix.mul_one]
  rw [h3]
  refine VI96.el_congr (fun s => ?_) j
  rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_one]

theorem trace_eq_mean [Fintype Q.G] (R : C86.Rlz Q.cs (Fintype.card Q.B)) (k i : ℕ) :
    LinearMap.trace ℂ _ (postHom (extG (rhoR R) i) (HC Q) (RC Q k) (RC_comm Q k)) =
      (Nat.card Q.G : ℂ)⁻¹ * ∑ w : Q.G, (extG (rhoR R) i).character w * ((LinearMap.trace ℚ _ (hw Q k w) : ℚ) : ℂ) := by
  rw [trace_postHom (by exact_mod_cast Nat.card_pos.ne')]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  rw [RC_trace, extG_char, extG_char, rhoR_inv]

theorem trace_formula [LinearOrder (VI96.La Q)] (R : C86.Rlz Q.cs (Fintype.card Q.B)) (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ)
    (h1 : ∀ i, (θ i).IsHomogeneous (Q.chi.order + 1)) (h2 : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0) (h3 : Equi (rhoR R) θ) (k i : ℕ) (hi : i ≤ Fintype.card Q.B) :
    ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) = VI96.mu Q k ^ (Fintype.card Q.B - i) * kirkG (rhoR R) θ h3.stable i (VI96.mu Q k) ∧
    LinearMap.trace ℂ _ (postHom (extG (rhoR R) i) (HC Q) (RC Q k) (RC_comm Q k)) = VI96.mu Q k ^ Fintype.card Q.B * kirkG (rhoR R) θ h3.stable i (VI96.mu Q k) := by
  obtain ⟨P, P', hP, hP', hρ⟩ := exists_P R
  let θ' : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ := fun i => FCKOSZ.sub (P.map (algebraMap ℝ ℂ)) (θ i)
  have hom : ∀ i, (θ' i).IsHomogeneous (Q.chi.order + 1) := fun i => sub_graded _ _ _ (h1 i)
  have zero : ∀ x, (∀ i, eval x (θ' i) = 0) → x = 0 := fun x hx =>
    cmulVec_zero hP' (h2 _ fun i => by rw [← sub_eval]; exact hx i)
  have hpar : VI96.Par1 Q θ' := ⟨hom, isReg_of_zero (by omega) hom zero, h3.dual hP hP' hρ⟩
  obtain ⟨h, hh⟩ := VI96.unit_VI96MEAN Q θ' hpar
  obtain ⟨h', hh'⟩ := VI96.unit_VI96TR Q θ' hpar
  have e : kirkG (rhoR R) θ h3.stable i (VI96.mu Q k) = VI96.kirk Q θ' h i (VI96.mu Q k) := kirk_conj hP hP' hρ θ θ' (fun _ => rfl) h3.stable h i _
  refine ⟨by rw [e]; exact hh' k i hi, ?_⟩
  have h4 := (hh k i hi (gw Q k) (gw_val Q k) (fun w m => VI96.puH (gw Q k w) (gw_iff Q k w) m) (hw_induced Q k)).2
  have : Fintype Q.G := Fintype.ofFinite _
  rw [e, ← h4, trace_eq_mean]
  refine congrArg _ (Finset.sum_congr (by ext; simp) fun w _ => ?_)
  rw [extG_char, VI96.extR_char, el_conjP hP hP' hρ, VI96.el_rF]
  rfl

/-- Then
`tr(R^k | U_i) = μ^(n-i) f_i(μ)` and `tr(R^k | Hom_W(Λ^i V_ℂ, H ⊗ ℂ)) = μ^n f_i(μ)`, `μ = exp(2πik/(h+2))`. -/
theorem unit_VI97 (Q : F18.CoxFactor) [LinearOrder (VI96.La Q)] (R : C86.Rlz Q.cs (Fintype.card Q.B)) (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ)
    (hθ : VI96.Sys R.G (R.e (Q.chi.prod true * Q.chi.prod false)) 0 θ) :
    ∃ h : ∀ w, VI96.Id θ ≤ (VI96.Id θ).comap (FCKOSZ.pact (rhoR R) w), ∀ k i, i ≤ Fintype.card Q.B →
      ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) = VI96.mu Q k ^ (Fintype.card Q.B - i) * kirkG (rhoR R) θ h i (VI96.mu Q k) ∧
      LinearMap.trace ℂ _ (postHom (extG (rhoR R) i) (HC Q) (RC Q k) (RC_comm Q k)) = VI96.mu Q k ^ Fintype.card Q.B * kirkG (rhoR R) θ h i (VI96.mu Q k) := by
  obtain ⟨h1, h2, -, h3, -, -⟩ := hθ
  have ho : orderOf (R.e (Q.chi.prod true * Q.chi.prod false)) = Q.chi.order := MulEquiv.orderOf_eq R.e _
  have h3' : Equi (rhoR R) θ := fun g x i => by
    have h4 : (rhoR R g).map (algebraMap ℝ ℂ) = C86.cM R.G (R.e g) := (C86.cM_eq (R.e g)).symm
    rw [h4]; exact h3 (R.e g) x i
  refine ⟨h3'.stable, fun k i hi => trace_formula R θ (fun i => ?_) h2 h3' k i hi⟩
  have := h1 i
  rwa [ho, zero_add, one_mul] at this

/-- a realization and a system of Theorem 9.3 exist, for every finite irreducible Coxeter system with a two-colouring -/
theorem unit_VI97_exists (Q : F18.CoxFactor) : ∃ (R : C86.Rlz Q.cs (Fintype.card Q.B)) (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ),
    VI96.Sys R.G (R.e (Q.chi.prod true * Q.chi.prod false)) 0 θ ∧ VI96.Bij R.G (R.e (Q.chi.prod true * Q.chi.prod false)) 0 θ := by
  obtain ⟨R⟩ := C86.exists_real Q.cs
  obtain ⟨θ, h1, h2, -⟩ := VI96.unit_VI96MOD _ R.G (R.e (Q.chi.prod true * Q.chi.prod false)) 0 (R.irr Q.irr) (R.cox rfl Q.chi)
  exact ⟨R, θ, h1, h2⟩
end VI97
end

section
namespace VI97
open MvPolynomial Matrix FCKOSZ F16 F18 NCCount
open scoped RealInnerProductSpace
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- all Coxeter elements of `W` have one order `h`: `2 ∑ d_j = n (h + 2)` for the degrees `d_j` of `W` -/
theorem order_eq {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hW : IsFinIrrRefl W) {c c' : W} (hc : IsCoxeterElt W c) (hc' : IsCoxeterElt W c') :
    orderOf c = orderOf c' := by
  obtain ⟨p, d, hp⟩ := NCL.chevalleyThm n W hW
  have h1 := (NCL.coxeterThm n W c p d hW hc hp).2.1
  have h2 := (NCL.coxeterThm n W c' p d hW hc' hp).2.1
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd hW.nontriv (not_nontrivial_iff_subsingleton.mpr inferInstance)
    · exact h
  have h3 := Nat.eq_of_mul_eq_mul_left hn (h1.symm.trans h2)
  omega

/-- every group of Theorem 9.3 is the group of a realization of a Coxeter system with a two-colouring -/
theorem exists_real_of {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hW : IsFinIrrRefl W) {c : W} (hc : IsCoxeterElt W c) :
    ∃ (Q : F18.CoxFactor) (R : C86.Rlz Q.cs n), n = Fintype.card Q.B ∧ R.G = W := by
  classical
  have := hW.fin
  obtain ⟨α, s, hs, -⟩ := NCL.cox_sys hc
  obtain ⟨cs, h1, h2⟩ := hs.exists_cs
  let col := (F28.Glue.coxeterGraph_isAcyclic cs).coloringTwo
  let chi : F16.Bicolouring cs :=
    { colour := fun i => decide (col i = 0)
      comm := fun i j hij => by
        by_cases h : i = j
        · subst h; exact Commute.refl _
        · refine F16.Opt.commute_simple_of_eq_two cs ?_
          by_contra h3
          have h4 := col.valid (F28.Glue.coxeterGraph_adj_iff.mpr ⟨h, h3⟩)
          have h5 : col i = 0 ↔ col j = 0 := by simpa using hij
          omega }
  have hirr : F16.IsIrreducible hs.M := by
    have hne : Nonempty (Fin n) := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact absurd hW.nontriv (not_nontrivial_iff_subsingleton.mpr inferInstance)
    refine ⟨hne, ⟨fun i j => ?_⟩⟩
    have h3 := hs.A_irr hW {j | (F16.coxeterGraph hs.M).Reachable i j} ⟨i, SimpleGraph.Reachable.refl i⟩ (fun a ha b hab => by
      have hne : a ≠ b := fun h => hab (h ▸ hs.A_self a)
      refine SimpleGraph.Reachable.trans ha (SimpleGraph.Adj.reachable (F28.Glue.coxeterGraph_adj_iff.mpr ⟨hne, fun h4 => hab ?_⟩))
      have h5 : orderOf (s a * s b) = 2 := h4
      rw [hs.A_ne hne, hs.gram a b hne, h5]
      simp)
    have h4 : j ∈ {j | (F16.coxeterGraph hs.M).Reachable i j} := by rw [h3]; trivial
    exact h4
  let Q : F18.CoxFactor := { B := Fin n, M := hs.M, G := W, cs := cs, chi := chi, irr := hirr }
  let R : C86.Rlz Q.cs n :=
    { φ := α.repr.symm
      f := W.subtype
      inner := fun x y => (hs.form x y).symm
      apply := fun w v => (h2 w v).symm }
  exact ⟨Q, R, (Fintype.card_fin n).symm, W.range_subtype⟩

theorem unit_VI97_all (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c)
    (θ : Fin n → MvPolynomial (Fin n) ℂ) (hθ : VI96.Sys W c 0 θ) :
    (∃ (Q : F18.CoxFactor) (R : C86.Rlz Q.cs n), n = Fintype.card Q.B ∧ R.G = W) ∧
    ∀ (Q : F18.CoxFactor) [LinearOrder (VI96.La Q)] (R : C86.Rlz Q.cs n), n = Fintype.card Q.B → R.G = W →
      ∃ h : ∀ w, VI96.Id θ ≤ (VI96.Id θ).comap (FCKOSZ.pact (rhoR R) w), ∀ k i, i ≤ n →
        ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) = VI96.mu Q k ^ (n - i) * kirkG (rhoR R) θ h i (VI96.mu Q k) ∧
        LinearMap.trace ℂ _ (postHom (extG (rhoR R) i) (HC Q) (RC Q k) (RC_comm Q k)) = VI96.mu Q k ^ n * kirkG (rhoR R) θ h i (VI96.mu Q k) := by
  refine ⟨exists_real_of hW hc, ?_⟩
  intro Q _ R hn hG
  subst hn
  subst hG
  refine unit_VI97 Q R θ ?_
  obtain ⟨h1, h2, h2', h3, h4, h5⟩ := hθ
  have ho := order_eq hW hc (R.cox rfl Q.chi)
  rw [ho] at h1 h4
  exact ⟨h1, h2, h2', h3, h4, h5⟩
/-- with the exponent `n - i` of the first display in the second display, the second display is true at `(k, i)` only if the trace is `0` or
`μ^i = 1`. -/
theorem plant_VI97 (Q : F18.CoxFactor) [LinearOrder (VI96.La Q)] (R : C86.Rlz Q.cs (Fintype.card Q.B)) (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ)
    (hθ : VI96.Sys R.G (R.e (Q.chi.prod true * Q.chi.prod false)) 0 θ) :
    ∃ h : ∀ w, VI96.Id θ ≤ (VI96.Id θ).comap (FCKOSZ.pact (rhoR R) w), ∀ k i, i ≤ Fintype.card Q.B →
      (LinearMap.trace ℂ _ (postHom (extG (rhoR R) i) (HC Q) (RC Q k) (RC_comm Q k)) = VI96.mu Q k ^ (Fintype.card Q.B - i) * kirkG (rhoR R) θ h i (VI96.mu Q k) ↔
        LinearMap.trace ℂ _ (postHom (extG (rhoR R) i) (HC Q) (RC Q k) (RC_comm Q k)) = 0 ∨ VI96.mu Q k ^ i = 1) := by
  obtain ⟨h, hh⟩ := unit_VI97 Q R θ hθ
  refine ⟨h, fun k i hi => ?_⟩
  obtain ⟨-, h2⟩ := hh k i hi
  have h0 : VI96.mu Q k ≠ 0 := VI96.mu_ne Q k
  have h3 : VI96.mu Q k ^ Fintype.card Q.B = VI96.mu Q k ^ i * VI96.mu Q k ^ (Fintype.card Q.B - i) := by rw [← pow_add]; congr 1; omega
  rw [h2, h3]
  set y := VI96.mu Q k ^ (Fintype.card Q.B - i) * kirkG (rhoR R) θ h i (VI96.mu Q k) with hy
  rw [mul_assoc, ← hy]
  constructor
  · intro h4
    by_cases h5 : y = 0
    · left; rw [h5, mul_zero]
    · right; exact mul_right_cancel₀ h5 (h4.trans (one_mul y).symm)
  · rintro (h4 | h4)
    · rw [h4]; exact ((mul_eq_zero.mp h4).resolve_left (pow_ne_zero _ h0)).symm
    · rw [h4, one_mul]
end VI97
end
