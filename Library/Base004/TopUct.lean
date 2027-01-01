/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Defs
public import Library.Base001.Main
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4.TopUct

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- (suggested): vanishing of the statement's homology as an inclusion of submodules. -/
theorem subsingleton_homology_iff (Δ : Finset (Finset V)) (n : ℤ) :
    Subsingleton (homology Δ n) ↔
      LinearMap.ker (bd Δ n (n - 1)) ≤ LinearMap.range (bd Δ (n + 1) n) := by
  show Subsingleton (_ ⧸ _) ↔ _
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]

/-- (proved here; the index trick): `range (bd Δ m n)` is a submodule of `Chains Δ n` whatever `m` is,
so an index equation `m = q` can be used on it (e.g. `m = q - 1 + 1`). -/
theorem range_bd_congr (Δ : Finset (Finset V)) (m q n : ℤ) (h : m = q) :
    LinearMap.range (bd Δ m n) = LinearMap.range (bd Δ q n) := by
  subst h; rfl

/-- (suggested): the kernel of a map out of a finite free `ℤ`-module `ι → ℤ` is finite and free. -/
theorem ker_finite_free {ι : Type*} [Fintype ι] {N : Type*} [AddCommGroup N] [Module ℤ N]
    (f : (ι → ℤ) →ₗ[ℤ] N) :
    Module.Finite ℤ (LinearMap.ker f) ∧ Module.Free ℤ (LinearMap.ker f) := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) (LinearMap.ker f)
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩

/-- (suggested): every functional on the kernel of a map between finite free `ℤ`-modules extends
(the kernel is a direct summand: the image is free, so the map onto it has a section). -/
theorem extend_from_ker {ι κ : Type*} [Fintype ι] [Fintype κ] (f : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (φ : LinearMap.ker f →ₗ[ℤ] ℤ) :
    ∃ ψ : (ι → ℤ) →ₗ[ℤ] ℤ, ψ ∘ₗ (LinearMap.ker f).subtype = φ := by
  -- the image `range f ⊆ κ → ℤ` is free (a submodule of a finite free module over the PID `ℤ`)
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) (LinearMap.range f)
  have : Module.Free ℤ (LinearMap.range f) := Module.Free.of_basis b
  -- so the corestriction `f : (ι → ℤ) → range f` has a section `s`
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict f)
  have hrs : ∀ z, f.rangeRestrict (s z) = z := fun z => LinearMap.congr_fun hs z
  have hfs : ∀ z, f (s z) = (z : κ → ℤ) := fun z => congrArg Subtype.val (hrs z)
  -- `x ↦ x - s (f x)` is a projection onto `ker f`
  let p : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - s ∘ₗ f.rangeRestrict
  have hmem : ∀ x, p x ∈ LinearMap.ker f := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      hfs]
    exact sub_eq_zero.mpr rfl
  let π : (ι → ℤ) →ₗ[ℤ] LinearMap.ker f := p.codRestrict (LinearMap.ker f) hmem
  refine ⟨φ ∘ₗ π, LinearMap.ext fun x => ?_⟩
  have h0 : f.rangeRestrict (x : ι → ℤ) = 0 := Subtype.ext (LinearMap.mem_ker.mp x.2)
  have hπ : π x = x := by
    apply Subtype.ext
    show (x : ι → ℤ) - s (f.rangeRestrict (x : ι → ℤ)) = x
    rw [h0, map_zero, sub_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, hπ]

/-- (suggested): If `range f = ker g` (exactness at the middle), then the
cokernel of `fᵀ` is the dual of `ker f`. -/
theorem dual_coker_equiv {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (f : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (g : (κ → ℤ) →ₗ[ℤ] (μ → ℤ))
    (hex : LinearMap.range f = LinearMap.ker g) :
    Nonempty ((Module.Dual ℤ (ι → ℤ) ⧸ LinearMap.range f.dualMap) ≃ₗ[ℤ]
      Module.Dual ℤ (LinearMap.ker f)) := by
  -- restriction of functionals to `ker f`
  let R : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (LinearMap.ker f) :=
    (LinearMap.ker f).subtype.dualMap
  have hR : ∀ ψ x, R ψ x = ψ (x : ι → ℤ) := fun _ _ => rfl
  have hsurj : Function.Surjective R := by
    intro φ
    obtain ⟨ψ, hψ⟩ := extend_from_ker f φ
    exact ⟨ψ, hψ⟩
  have hker : LinearMap.ker R = LinearMap.range f.dualMap := by
    apply le_antisymm
    · intro ψ hψ
      have hv : ∀ x ∈ LinearMap.ker f, ψ x = 0 := fun x hx => by
        have h1 := LinearMap.congr_fun (LinearMap.mem_ker.mp hψ) ⟨x, hx⟩
        rwa [hR] at h1
      -- `ψ` factors through `f` onto its range
      have hle : LinearMap.ker f ≤ LinearMap.ker ψ := fun x hx => hv x hx
      let θ : LinearMap.range f →ₗ[ℤ] ℤ :=
        (LinearMap.ker f).liftQ ψ hle ∘ₗ f.quotKerEquivRange.symm.toLinearMap
      have hθ : ∀ x, θ (f.rangeRestrict x) = ψ x := by
        intro x
        have e : f.rangeRestrict x = f.quotKerEquivRange (Submodule.Quotient.mk x) := rfl
        show (LinearMap.ker f).liftQ ψ hle (f.quotKerEquivRange.symm (f.rangeRestrict x)) = ψ x
        rw [e, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
      -- `range f = ker g` is a kernel, so `θ` extends to `κ → ℤ`
      let θ' : LinearMap.ker g →ₗ[ℤ] ℤ := θ ∘ₗ (LinearEquiv.ofEq _ _ hex.symm).toLinearMap
      obtain ⟨χ, hχ⟩ := extend_from_ker g θ'
      refine ⟨χ, LinearMap.ext fun x => ?_⟩
      have hfx : f x ∈ LinearMap.ker g := hex ▸ LinearMap.mem_range_self f x
      have h2 := LinearMap.congr_fun hχ ⟨f x, hfx⟩
      have h3 : (LinearEquiv.ofEq _ _ hex.symm) ⟨f x, hfx⟩ = f.rangeRestrict x := Subtype.ext rfl
      rw [LinearMap.comp_apply, Submodule.subtype_apply] at h2
      rw [LinearMap.dualMap_apply, h2]
      show θ ((LinearEquiv.ofEq _ _ hex.symm) ⟨f x, hfx⟩) = ψ x
      rw [h3, hθ]
    · rintro ψ ⟨χ, rfl⟩
      refine LinearMap.mem_ker.mpr (LinearMap.ext fun x => ?_)
      rw [hR, LinearMap.dualMap_apply, LinearMap.mem_ker.mp x.2, map_zero, LinearMap.zero_apply]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (R.quotKerEquivOfSurjective hsurj)⟩

/-- the top-degree universal-coefficient step for every complex on `V`. -/
theorem topUCTProp [Fintype V] : TopUCTProp V := by
  intro L q hL hcard hsub
  -- (1) no face of `L` has `q + 2` vertices
  have hE : IsEmpty (faces L (q + 1)) := ⟨fun ⟨s, hs⟩ => by
    rw [F1.Glue.mem_faces_iff] at hs
    have := hcard s hs.1
    omega⟩
  have hC : Subsingleton (Chains L (q + 1)) := inferInstance
  -- `H~_q(L) ≅ ker ∂_q`
  have hrange : LinearMap.range (bd L (q + 1) q) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, LinearMap.zero_apply]
  have hbot : (LinearMap.range (bd L (q + 1) q)).comap
      (LinearMap.ker (bd L q (q - 1))).subtype = ⊥ := by
    rw [hrange, Submodule.comap_bot, Submodule.ker_subtype]
  let e1 : homology L q ≃ₗ[ℤ] LinearMap.ker (bd L q (q - 1)) := Submodule.quotEquivOfEqBot _ hbot
  obtain ⟨hfin, hfree⟩ := ker_finite_free (bd L q (q - 1))
  refine ⟨Module.Finite.equiv e1.symm, Module.Free.of_equiv e1.symm, ?_⟩
  -- (2) `H~^q(L) ≅ C^q / im ∂_qᵀ`
  have hD : Subsingleton (Cochains L (q + 1)) := F1.Glue.dual_subsingleton _
  have htop : LinearMap.ker (cobd L q (q + 1)) = ⊤ := by
    ext φ
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _
  let e2 : cohomology L q ≃ₗ[ℤ]
      (Module.Dual ℤ (faces L q → ℤ) ⧸ LinearMap.range (bd L q (q - 1)).dualMap) :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ htop) (by
      ext φ
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [LinearEquiv.coe_coe, LinearEquiv.ofTop_apply]
        exact hy
      · intro hφ
        exact ⟨⟨φ, htop ▸ Submodule.mem_top⟩, hφ, rfl⟩)
  -- (6) exactness at `C_{q-1}`: `im ∂_q = ker ∂_{q-1}`
  have hex : LinearMap.range (bd L q (q - 1)) = LinearMap.ker (bd L (q - 1) (q - 1 - 1)) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      apply F1.Bridge.extZ_injective L (q - 1 - 1)
      rw [map_zero, F1.Bridge.extZ_bd L hL (q - 1) (q - 1 - 1) (by ring),
        F1.Bridge.extZ_bd L hL q (q - 1) (by ring), F1.Chain.gbd_gbd]
    · have h1 := (subsingleton_homology_iff L (q - 1)).1 hsub
      rwa [range_bd_congr L (q - 1 + 1) q (q - 1) (by ring)] at h1
  -- (3) + (7)
  obtain ⟨e3⟩ := dual_coker_equiv (bd L q (q - 1)) (bd L (q - 1) (q - 1 - 1)) hex
  exact ⟨e2.trans (e3.trans e1.dualMap)⟩

end F4.TopUct
