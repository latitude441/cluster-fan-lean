/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.Basic
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base050.Main
public import Library.Base052.LpApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67.SpanLin

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- an element of the `k`-th factor moves every vector by an element of `V_k`:
`σ_W(ι_k q) x - x ∈ V_k` (induction on `q`). -/
theorem move_mem {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (k : Fin pres.r) (q : (pres.Q k).G) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota k q) x - x ∈
      Submodule.span ℝ (Set.range fun i : (pres.Q k).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e k i))) := by
  revert x
  refine CoxeterSystem.simple_induction_left (p := fun q : (pres.Q k).G => ∀ x : B →₀ ℝ,
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota k q) x - x ∈
      Submodule.span ℝ (Set.range fun i : (pres.Q k).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e k i))))
    (pres.Q k).cs q ?_ ?_
  · intro x
    rw [map_one, F16.Glue.geometricRepresentation_one_apply, sub_self]
    exact Submodule.zero_mem _
  · intro w i ih x
    rw [map_mul, F16.Glue.geometricRepresentation_mul_apply,
      F50.BetaRefl.rep_iota_simple cs χ σ pres hP k i]
    have h1 := ih x
    have h2 : F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e k i)) ∈
        Submodule.span ℝ (Set.range fun i : (pres.Q k).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e k i))) :=
      Submodule.subset_span ⟨i, rfl⟩
    have h3 := Submodule.sub_mem _ h1 (Submodule.smul_mem _
      (2 * F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e k i)))
        (F16.CoxeterSystem.geometricRepresentation cs (pres.iota k w) x)) h2)
    convert h3 using 1
    abel

/-- (INV): `V_j` is invariant under the `j`-th factor. -/
theorem iota_mem {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (j : Fin pres.r) (q : (pres.Q j).G) {x : B →₀ ℝ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun i : (pres.Q j).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota j q) x ∈
      Submodule.span ℝ (Set.range fun i : (pres.Q j).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) := by
  have h := Submodule.add_mem _ (move_mem cs χ σ pres hP j q x) hx
  rwa [sub_add_cancel] at h

theorem form_span_span {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    {a b : Fin pres.r} (hab : a ≠ b) {u v : B →₀ ℝ}
    (hu : u ∈ Submodule.span ℝ (Set.range fun i : (pres.Q a).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e a i))))
    (hv : v ∈ Submodule.span ℝ (Set.range fun i : (pres.Q b).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e b i)))) :
    F16.CoxeterMatrix.geometricForm M u v = 0 := by
  rw [F16.Glue.geometricForm_comm]
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [F16.Glue.geometricForm_comm]
    exact F50.SqInherit.form_cross_span cs χ σ pres hP hab i hv
  | zero => exact map_zero _
  | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- (SUP): -/
theorem root_mem_iSup {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (w : W) (l : B) (hw : w * cs.simple l * w⁻¹ ∈ stabF cs σ) :
    F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l) ∈
      ⨆ j : Fin pres.r, Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) := by
  have hw' := hw
  rw [hP.2.2.2.2.2.2, Subgroup.mem_map] at hw'
  obtain ⟨u, hu, hut⟩ := hw'
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hut
  have heq : (pres.y⁻¹ * w) * cs.simple l * (pres.y⁻¹ * w)⁻¹ = u := by
    calc (pres.y⁻¹ * w) * cs.simple l * (pres.y⁻¹ * w)⁻¹
        = pres.y⁻¹ * (w * cs.simple l * w⁻¹) * pres.y := by
          simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = pres.y⁻¹ * (pres.y * u * pres.y⁻¹) * pres.y := by rw [hut]
      _ = u := by simp [mul_assoc]
  have hu' : (pres.y⁻¹ * w) * cs.simple l * (pres.y⁻¹ * w)⁻¹ ∈
      F16.parabolic cs (⋃ j, Set.range (pres.e j)) := by
    rw [heq]
    exact hu
  have hsupp := F52.LpApi.root_mem_supported cs _ (pres.y⁻¹ * w) l hu'
  have hβ : F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l) =
      F16.CoxeterSystem.geometricRepresentation cs pres.y
        (F16.CoxeterSystem.geometricRepresentation cs (pres.y⁻¹ * w) (F16.simpleRoot l)) := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
  have hle : Finsupp.supported ℝ ℝ (⋃ j, Set.range (pres.e j)) ≤
      (⨆ j : Fin pres.r, Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i')))).comap
        (F16.CoxeterSystem.geometricRepresentation cs pres.y) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨j, i, rfl⟩ := Set.mem_iUnion.mp hk
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have hmem : F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) :=
      Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem j hmem
  rw [hβ]
  exact Submodule.mem_comap.mp (hle hsupp)

end Internal

/-- the root of a reflection of `Stab_W(σ)` lies in ONE factor span `V_j`. -/
theorem refl_mem {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (w : W) (l : B) (hw : w * cs.simple l * w⁻¹ ∈ stabF cs σ) :
    ∃ j : Fin pres.r, F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l) ∈
      Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) := by
  -- (A) `β := σ(w) α_l` lies in `⨆ j, V_j`
  have hA := root_mem_iSup cs χ σ pres hP w l hw

  obtain ⟨g, hg⟩ : w * cs.simple l * w⁻¹ ∈ Set.range (pelt pres) := by
    rw [(F18.pelt_injective_range cs χ σ pres hP).2]
    exact hw

  have hdich : ∀ j : Fin pres.r, ∀ v ∈ Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))),
      F16.CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l)) v ≠ 0 →
        F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l) ∈
          Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
            F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) := by
    intro j v hv hne
    have h1 : F16.CoxeterSystem.geometricRepresentation cs (w * cs.simple l * w⁻¹) v ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) := by
      rw [← hg, F50.SqInherit.pelt_apply_span cs χ σ pres hP g j hv]
      exact iota_mem cs χ σ pres hP j (g j) hv
    rw [F16.Glue.geometricRepresentation_conj_apply] at h1
    have h2 := Submodule.sub_mem _ hv h1
    rw [sub_sub_cancel] at h2
    have hc : (2 * F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l)) v) ≠ 0 :=
      mul_ne_zero two_ne_zero hne
    have h3 := Submodule.smul_mem _ (2 * F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l)) v)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
  -- (D) otherwise `β ⊥ V_j` for every `j`, so `β ⊥ ⨆ j, V_j ∋ β`, against `B(β, β) = 1`
  by_contra hnone
  have hle : (⨆ j : Fin pres.r, Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i')))) ≤
      LinearMap.ker (F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l))) := by
    refine iSup_le fun j => ?_
    intro v hv
    rw [LinearMap.mem_ker]
    by_contra hne
    exact hnone ⟨j, hdich j v hv hne⟩
  have h0 := hle hA
  rw [LinearMap.mem_ker, F16.Glue.geometricForm_root_self] at h0
  exact one_ne_zero h0

/-- a tuple whose product is a reflection with root in `V_j` is trivial off `j`. -/
theorem eq_one_of_refl {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (w : W) (l : B) (j : Fin pres.r)
    (hj : F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot l) ∈
      Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))))
    (g : ∀ k, (pres.Q k).G) (hg : pelt pres g = w * cs.simple l * w⁻¹) :
    ∀ k, k ≠ j → g k = 1 := by
  intro k hk
  -- (1) the reflection fixes `V_k` pointwise (`β ∈ V_j ⊥ V_k`), and on `V_k` it acts as `ι_k (g k)`
  have hfixk : ∀ v ∈ Submodule.span ℝ (Set.range fun i' : (pres.Q k).B =>
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e k i'))),
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota k (g k)) v = v := by
    intro v hv
    rw [← F50.SqInherit.pelt_apply_span cs χ σ pres hP g k hv, hg,
      F16.Glue.geometricRepresentation_conj_apply,
      form_span_span cs χ σ pres hP (Ne.symm hk) hj hv, mul_zero, zero_smul, sub_zero]
  -- (2) so `σ_W(ι_k (g k))` is the identity: `d := σ_W(ι_k (g k)) x - x ∈ V_k` has `B(d, d) = 0`
  have hall : ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (pres.iota k (g k)) x = x := by
    intro x
    have hd := move_mem cs χ σ pres hP k (g k) x
    have hBd : F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs (pres.iota k (g k)) x - x)
        (F16.CoxeterSystem.geometricRepresentation cs (pres.iota k (g k)) x - x) = 0 := by
      have hinv := F16.Glue.geometricForm_geometricRepresentation cs (pres.iota k (g k)) x
        (F16.CoxeterSystem.geometricRepresentation cs (pres.iota k (g k)) x - x)
      rw [hfixk _ hd] at hinv
      rw [LinearMap.map_sub₂ (F16.CoxeterMatrix.geometricForm M) _ x, hinv, sub_self]
    by_contra hne
    exact (F16.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hne)).ne' hBd
  -- (3) faithfulness of `σ_W` and injectivity of `ι_k` (`hP`)
  have h1 : pres.iota k (g k) = 1 := by
    apply F16.Glue.geometricRepresentation_injective cs
    rw [map_one]
    exact LinearMap.ext fun x => (hall x).trans (Module.End.one_apply x).symm
  exact hP.2.2.2.2.2.1 k (by rw [h1, map_one])

end F67.SpanLin
