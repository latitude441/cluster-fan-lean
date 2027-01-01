/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective
public import Library.StepsL3s.Endcm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LFLAT

open F1 LinearMap

/-- one module `C n` per integer degree, maps `D m n : C m → C n` used with `m = n + 1`, homology in
degree `i` written as `ker D i (i-1)` modulo the boundaries whose homology vanishes in every degree `i < d` stays
exact in every degree `i < d` after tensoring with any commutative ring `k` (`lTensor k`, i.e. `k ⊗_ℤ -`).
(2) The mechanism: in every degree `i` the cycles `ker D i (i-1)` are a direct summand of `C i` (in particular in
every degree below `d`).
(3) The same as (1) for the library's own complex: for a finite simplicial complex `Δ` with `H~_i(Δ; ℤ) = 0` for all
`i < d`, the complex `k ⊗_ℤ C~(Δ; ℤ)` has zero homology in every degree `i < d`. -/
def UNIT_LFLAT : Prop :=
  (∀ (C : ℤ → Type) [∀ n, AddCommGroup (C n)]
      [∀ n, Module.Free ℤ (C n)] [∀ n, Module.Finite ℤ (C n)]
      (D : (m n : ℤ) → C m →ₗ[ℤ] C n),
      (∀ n : ℤ, (D n (n - 1)) ∘ₗ (D (n + 1) n) = 0) →
      ∀ d : ℤ,
      (∀ i : ℤ, i < d → Subsingleton (ker (D i (i - 1)) ⧸
          (range (D (i + 1) i)).comap (ker (D i (i - 1))).subtype)) →
      ∀ (k : Type) [CommRing k] (i : ℤ), i < d →
        Subsingleton (ker ((D i (i - 1)).lTensor k) ⧸
          (range ((D (i + 1) i).lTensor k)).comap (ker ((D i (i - 1)).lTensor k)).subtype)) ∧
  (∀ (C : ℤ → Type) [∀ n, AddCommGroup (C n)]
      [∀ n, Module.Free ℤ (C n)] [∀ n, Module.Finite ℤ (C n)]
      (D : (m n : ℤ) → C m →ₗ[ℤ] C n) (i : ℤ),
      ∃ W : Submodule ℤ (C i), IsCompl (ker (D i (i - 1))) W) ∧
  (∀ (V : Type) [LinearOrder V] (Δ : Finset (Finset V)), IsComplex Δ →
      ∀ d : ℤ, (∀ i : ℤ, i < d → Subsingleton (homology Δ i)) →
      ∀ (k : Type) [CommRing k] (i : ℤ), i < d →
        Subsingleton (ker ((bd Δ i (i - 1)).lTensor k) ⧸
          (range ((bd Δ (i + 1) i).lTensor k)).comap (ker ((bd Δ i (i - 1)).lTensor k)).subtype))

end LFLAT

namespace HXLFLATAux

open LinearMap TensorProduct Function

section Quot

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P]

/-- Zero homology (the library's quotient form) means `ker g ≤ range f`. -/
theorem ker_le_range_of_subsingleton (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (h : Subsingleton (ker g ⧸ (range f).comap (ker g).subtype)) : ker g ≤ range f := by
  intro x hx
  have h0 : (Submodule.Quotient.mk (⟨x, hx⟩ : ker g) : ker g ⧸ (range f).comap (ker g).subtype) = 0 :=
    Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at h0
  exact Submodule.mem_comap.mp h0

/-- Conversely, `ker g ≤ range f` gives zero homology. -/
theorem subsingleton_of_ker_le_range (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : ker g ≤ range f) :
    Subsingleton (ker g ⧸ (range f).comap (ker g).subtype) := by
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H x =>
    induction b using Submodule.Quotient.induction_on with
    | H y =>
      rw [Submodule.Quotient.eq]
      exact Submodule.mem_comap.mpr (h (x - y).2)

end Quot

section PID

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {M₂ M₁ M₀ M₃ : Type*} [AddCommGroup M₂] [AddCommGroup M₁] [AddCommGroup M₀] [AddCommGroup M₃]
  [Module R M₂] [Module R M₁] [Module R M₀] [Module R M₃]
  [Module.Free R M₃] [Module.Finite R M₃]

/-- A submodule `p` of `M₀` equal to the kernel of a map `h` to a finite free module over a PID has a linear
projection onto it: `range h` is free, so `M₀ → range h` has a section `s`, and `x ↦ x - s (h x)` projects onto `p`. -/
theorem exists_proj (p : Submodule R M₀) (h : M₀ →ₗ[R] M₃) (h1 : ∀ x ∈ p, h x = 0) (h2 : ker h ≤ p) :
    ∃ r : M₀ →ₗ[R] p, ∀ x : p, r x = x := by
  have : Module.Free R (range h) := inferInstance
  have : Module.Projective R (range h) := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property h.rangeRestrict LinearMap.id
    h.surjective_rangeRestrict
  have key : ∀ y : range h, h (s y) = y := by
    intro y
    have e := LinearMap.congr_fun hs y
    rw [LinearMap.comp_apply, LinearMap.id_apply] at e
    calc h (s y) = ((h.rangeRestrict (s y) : range h) : M₃) := rfl
      _ = y := by rw [e]
  let r0 : M₀ →ₗ[R] M₀ := LinearMap.id - s ∘ₗ h.rangeRestrict
  have hr0 : ∀ x, r0 x = x - s (h.rangeRestrict x) := fun x => rfl
  have hmem : ∀ x, r0 x ∈ p := by
    intro x
    apply h2
    rw [mem_ker, hr0, map_sub, key]
    exact sub_self _
  refine ⟨r0.codRestrict p hmem, fun y => Subtype.ext ?_⟩
  have h0 : h.rangeRestrict (y : M₀) = 0 := Subtype.ext (h1 y y.2)
  show r0 y = y
  rw [hr0, h0, map_zero, sub_zero]

/-- The kernel of a map to a finite free module over a PID is a direct summand. -/
theorem ker_isCompl (h : M₀ →ₗ[R] M₃) : ∃ W : Submodule R M₀, IsCompl (ker h) W := by
  obtain ⟨r, hr⟩ := exists_proj (ker h) h (fun x hx => mem_ker.mp hx) le_rfl
  exact ⟨ker r, LinearMap.isCompl_of_proj hr⟩

/-- The core: for `M₂ →f M₁ →g M₀ →h M₃` with `g ∘ f = 0`, `h ∘ g = 0`, exact at `M₁` and at `M₀`, and `M₃`
finite free over a PID, the sequence stays exact at `M₁` after tensoring with any module `Q`. -/
theorem lTensor_ker_le_range (Q : Type*) [AddCommGroup Q] [Module R Q]
    (f : M₂ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₀) (h : M₀ →ₗ[R] M₃)
    (hgf : g ∘ₗ f = 0) (hhg : h ∘ₗ g = 0)
    (hex1 : ker g ≤ range f) (hex0 : ker h ≤ range g) :
    ker (g.lTensor Q) ≤ range (f.lTensor Q) := by
  obtain ⟨r, hr0⟩ := exists_proj (range g) h
    (fun x hx => by obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx; exact LinearMap.congr_fun hhg y) hex0
  have hr : r ∘ₗ (range g).subtype = LinearMap.id := LinearMap.ext hr0
  have hexact : Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff, ker_rangeRestrict]
    apply le_antisymm hex1
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    rw [mem_ker]
    exact LinearMap.congr_fun hgf y
  have hT := _root_.lTensor_exact Q hexact g.surjective_rangeRestrict
  have hinj : Injective ((range g).subtype.lTensor Q) := by
    have hc : (r.lTensor Q) ∘ₗ ((range g).subtype.lTensor Q) = LinearMap.id := by
      rw [← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id]
    intro a b hab
    have := congrArg (r.lTensor Q) hab
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hc, LinearMap.id_apply,
      LinearMap.id_apply] at this
  intro x hx
  rw [mem_ker] at hx
  have hx' : g.rangeRestrict.lTensor Q x = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, subtype_comp_rangeRestrict]
    exact hx
  obtain ⟨y, hy⟩ := (hT x).mp hx'
  exact LinearMap.mem_range.mpr ⟨y, hy⟩

end PID

theorem general (C : ℤ → Type) [∀ n, AddCommGroup (C n)]
    [∀ n, Module.Free ℤ (C n)] [∀ n, Module.Finite ℤ (C n)]
    (D : (m n : ℤ) → C m →ₗ[ℤ] C n)
    (hD : ∀ n : ℤ, (D n (n - 1)) ∘ₗ (D (n + 1) n) = 0) (d : ℤ)
    (hZ : ∀ i : ℤ, i < d → Subsingleton (ker (D i (i - 1)) ⧸
          (range (D (i + 1) i)).comap (ker (D i (i - 1))).subtype))
    (k : Type) [CommRing k] (i : ℤ) (hi : i < d) :
    Subsingleton (ker ((D i (i - 1)).lTensor k) ⧸
          (range ((D (i + 1) i).lTensor k)).comap (ker ((D i (i - 1)).lTensor k)).subtype) := by
  apply subsingleton_of_ker_le_range
  have e : i - 1 + 1 = i := by omega
  have h1 := hD (i - 1)
  rw [e] at h1
  have h2 := hZ (i - 1) (by omega)
  rw [e] at h2
  exact lTensor_ker_le_range k (D (i + 1) i) (D i (i - 1)) (D (i - 1) (i - 1 - 1)) (hD i) h1
    (ker_le_range_of_subsingleton _ _ (hZ i hi)) (ker_le_range_of_subsingleton _ _ h2)

end HXLFLATAux

open F1 in
theorem LFLAT.unitProof_LFLAT : LFLAT.UNIT_LFLAT := by
  refine ⟨fun C _ _ _ D hD d hZ k _ i hi => HXLFLATAux.general C D hD d hZ k i hi,
    fun C _ _ _ D i => HXLFLATAux.ker_isCompl (D i (i - 1)), ?_⟩
  intro V _ Δ hΔ d hZ k _ i hi
  have hD : ∀ n : ℤ, (bd Δ n (n - 1)) ∘ₗ (bd Δ (n + 1) n) = 0 := by
    intro n
    refine LinearMap.ext fun c => ?_
    exact HXG2JAux.PairHomology.RelChain.bdBd Δ hΔ.2 (n + 1) n (n - 1) c
  exact HXLFLATAux.general (fun n => Chains Δ n) (bd Δ) hD d hZ k i hi
