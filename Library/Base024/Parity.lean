/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace Parity

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

private theorem parity_of_form {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, Q u v = Q v u)
    (hpos : ∀ v, v ≠ 0 → 0 < Q v v) (f : V →ₗ[ℝ] V) (hf : ∀ u v, Q (f u) (f v) = Q u v) :
    Even ((Module.finrank ℝ V : ℤ) - (Module.finrank ℝ (LinearMap.ker (f - LinearMap.id)) : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (f + LinearMap.id)) : ℤ)) := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun u v => Q u v
      conj_inner_symm := fun u v => by
        show (starRingEnd ℝ) (Q v u) = Q u v
        rw [RCLike.conj_to_real, hsymm]
      re_inner_nonneg := fun u => by
        show 0 ≤ RCLike.re (Q u u)
        rw [RCLike.re_to_real]
        by_cases hu : u = 0
        · rw [hu]
          simp
        · exact (hpos u hu).le
      add_left := fun u v w => by
        show Q (u + v) w = Q u w + Q v w
        rw [map_add, LinearMap.add_apply]
      smul_left := fun u v r => by
        show Q (r • u) v = (starRingEnd ℝ) r * Q u v
        rw [RCLike.conj_to_real, map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun u hu => by
        by_contra hne
        have h1 := hpos u hne
        have h2 : Q u u = 0 := hu
        linarith }
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore _
  exact Glue.parity_finrank_ker (f.isometryOfInner fun u v => hf u v)

private theorem map_ker_restrict_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Module.End ℝ E)
    (U : Submodule ℝ E) (hU : ∀ u ∈ U, g u ∈ U) :
    Submodule.map U.subtype (LinearMap.ker (g.restrict hU - LinearMap.id)) =
      U ⊓ LinearMap.ker (g - 1) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, Module.End.one_apply, Submodule.subtype_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.2, ?_⟩
    have h := congrArg Subtype.val hu
    rwa [Submodule.coe_sub, LinearMap.coe_restrict_apply, Submodule.coe_zero] at h
  · rintro ⟨hx, hgx⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    apply Subtype.ext
    rw [Submodule.coe_sub, LinearMap.coe_restrict_apply, Submodule.coe_zero]
    exact hgx

private theorem map_ker_restrict_add {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Module.End ℝ E)
    (U : Submodule ℝ E) (hU : ∀ u ∈ U, g u ∈ U) :
    Submodule.map U.subtype (LinearMap.ker (g.restrict hU + LinearMap.id)) =
      U ⊓ LinearMap.ker (g + 1) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.id_apply, Module.End.one_apply, Submodule.subtype_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.2, ?_⟩
    have h := congrArg Subtype.val hu
    rwa [Submodule.coe_add, LinearMap.coe_restrict_apply, Submodule.coe_zero] at h
  · rintro ⟨hx, hgx⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    apply Subtype.ext
    rw [Submodule.coe_add, LinearMap.coe_restrict_apply, Submodule.coe_zero]
    exact hgx

private theorem finrank_ker_restrict_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Module.End ℝ E)
    (U : Submodule ℝ E) (hU : ∀ u ∈ U, g u ∈ U) :
    Module.finrank ℝ (LinearMap.ker (g.restrict hU - LinearMap.id)) =
      Module.finrank ℝ ↥(U ⊓ LinearMap.ker (g - 1)) := by
  rw [← map_ker_restrict_sub g U hU]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype _)

private theorem finrank_ker_restrict_add {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Module.End ℝ E)
    (U : Submodule ℝ E) (hU : ∀ u ∈ U, g u ∈ U) :
    Module.finrank ℝ (LinearMap.ker (g.restrict hU + LinearMap.id)) =
      Module.finrank ℝ ↥(U ⊓ LinearMap.ker (g + 1)) := by
  rw [← map_ker_restrict_add g U hU]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype _)

end Internal

section Exports

/-- its own interface: `Bf` a
symmetric positive definite bilinear form on a real vector space `E`, `g` an endomorphism of `E` preserving `Bf`, and
`U` a finite-dimensional `g`-invariant subspace. Then `dim U - dim (U ⊓ ker (g - 1)) - dim (U ⊓ ker (g + 1))` is
even. (Route). -/
theorem even_finrank_sub_ker {E : Type*} [AddCommGroup E] [Module ℝ E] (Bf : LinearMap.BilinForm ℝ E)
    (hsymm : ∀ u v, Bf u v = Bf v u) (hpos : ∀ v, v ≠ 0 → 0 < Bf v v) (g : Module.End ℝ E)
    (hg : ∀ u v, Bf (g u) (g v) = Bf u v) (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (hU : ∀ u ∈ U, g u ∈ U) :
    Even ((Module.finrank ℝ U : ℤ) - (Module.finrank ℝ ↥(U ⊓ LinearMap.ker (g - 1)) : ℤ) -
      (Module.finrank ℝ ↥(U ⊓ LinearMap.ker (g + 1)) : ℤ)) := by
  have h := parity_of_form (Bf.compl₁₂ U.subtype U.subtype)
    (fun u v => hsymm u v)
    (fun v hv => hpos v (fun h0 => hv (Subtype.ext h0)))
    (g.restrict hU) (fun u v => hg u v)
  rw [finrank_ker_restrict_sub g U hU, finrank_ker_restrict_add g U hU] at h
  exact h

end Exports

end Parity

end F24
