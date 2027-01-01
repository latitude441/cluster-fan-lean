/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP13C

open RSV2
open scoped InnerProductSpace

/-- `cd(v) = det(1 - v | Mov v)`. -/
noncomputable def cd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : V ≃ₗᵢ[ℝ] V) : ℝ :=
  LinearMap.det ((1 - v.toLinearEquiv.toLinearMap).restrict (p := movSp v) (q := movSp v)
    (fun x _ => ⟨-x, by simp [sub_eq_add_neg, add_comm]⟩))

/-- Proposition 1.3 (c): at a cover v ⋖ v t_α, cd(v t_α) = 2 cd(v) |P_{Fix v} α|² / |α|². -/
def UNIT_CAP13C : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : V ≃ₗᵢ[ℝ] V) (α : V),
    α ≠ 0 → Module.finrank ℝ (movSp (v * tR α)) = Module.finrank ℝ (movSp v) + 1 →
      cd (v * tR α) = 2 * cd v * ‖(fixSp v).starProjection α‖ ^ 2 / ‖α‖ ^ 2

end CAP13C

namespace HXCAP13CAux

open RSV2
open scoped InnerProductSpace

private theorem mov_eq_orthogonal_fix {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : V ≃ₗᵢ[ℝ] V) :
    movSp v = (fixSp v)ᗮ := by
  have hle : movSp v ≤ (fixSp v)ᗮ := by
    rintro _ ⟨x, rfl⟩
    refine ((fixSp v).mem_orthogonal _).2 ?_
    intro y hy
    have hy' := (RSV2.mem_fixSp v y).mp hy
    have hinner : ⟪y, v x⟫_ℝ = ⟪y, x⟫_ℝ := by
      simpa only [hy'] using v.inner_map_map y x
    change ⟪y, v x - x⟫_ℝ = 0
    rw [inner_sub_right, hinner, sub_self]
  have hr := LinearMap.finrank_range_add_finrank_ker (v.toLinearEquiv.toLinearMap - 1)
  change Module.finrank ℝ (movSp v) + Module.finrank ℝ (fixSp v) = Module.finrank ℝ V at hr
  have hf := Submodule.finrank_add_finrank_orthogonal (fixSp v)
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- Factor the map on the product into an upper shear and a lower block triangular map. -/
private theorem det_rank_one_blocks {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (A : Module.End ℝ M) (b : M) (d : M × ℝ →ₗ[ℝ] ℝ)
    (F : Module.End ℝ (M × ℝ)) (hF : ∀ x, F x = (A x.1 + d x • b, d x)) :
    F.det = A.det * d (0, 1) := by
  classical
  let fst := LinearMap.fst ℝ M ℝ
  let snd := LinearMap.snd ℝ M ℝ
  let U := (fst + snd.smulRight b).prod snd
  let L := (A.comp fst).prod d
  have hU (x : M × ℝ) : U x = (x.1 + x.2 • b, x.2) := rfl
  have hL (x : M × ℝ) : L x = (A x.1, d x) := rfl
  have hcomp : F = U.comp L := LinearMap.ext hF
  let B := Module.finBasis ℝ M
  let R := Module.Basis.singleton Unit ℝ
  let P := B.prod R
  have upper : LinearMap.toMatrix P P U =
      Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) => B.repr b i) 0 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [P, R, LinearMap.toMatrix_apply, hU, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have lower : LinearMap.toMatrix P P L =
      Matrix.fromBlocks (LinearMap.toMatrix B B A) 0
        (Matrix.of fun (_ : Unit) j => d (B j, 0))
        (Matrix.of fun (_ _ : Unit) => d (0, 1)) := by
    ext i j
    cases i <;> cases j <;> simp [P, R, LinearMap.toMatrix_apply, hL]
  rw [hcomp, LinearMap.det_comp, ← LinearMap.det_toMatrix P U, upper,
    ← LinearMap.det_toMatrix P L, lower, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one, one_mul,
    LinearMap.det_toMatrix, Matrix.det_unique]
  rfl

end HXCAP13CAux

theorem CAP13C.unitProof_CAP13C : CAP13C.UNIT_CAP13C := by
  classical
  intro V _ _ _ v α _ hcover
  exact (open RSV2 in by
    let w := v * tR α
    let p := (fixSp v).starProjection α
    have horth := HXCAP13CAux.mov_eq_orthogonal_fix v
    have hp : p ∈ fixSp v := Submodule.starProjection_apply_mem _ _
    have hp_fixed : v p = p := (RSV2.mem_fixSp v p).mp hp
    have hmove (x : V) : v x - x ∈ movSp v := ⟨x, rfl⟩
    have hq : α - p ∈ movSp v := by
      rw [horth]
      exact Submodule.sub_starProjection_mem_orthogonal (K := fixSp v) α
    let b : movSp v := ⟨v α - p, by
      rw [show v α - p = (v α - α) + (α - p) by abel]
      exact (movSp v).add_mem (hmove α) hq⟩
    have hb : v α = (b : V) + p := (sub_add_cancel (v α) p).symm
    let f : V →ₗ[ℝ] ℝ := (2 / ‖α‖ ^ 2) • (innerSL ℝ α).toLinearMap
    have hf (x : V) : f x = 2 * inner ℝ α x / ‖α‖ ^ 2 := by
      change (2 / ‖α‖ ^ 2) * inner ℝ α x = _
      ring
    have hw (x : V) : w x = v x - f x • v α := by
      change v (tR α x) = _
      rw [RSV2.tR_apply, hf, map_sub, map_smul]

    let g : movSp v × ℝ →ₗ[ℝ] V :=
      (movSp v).subtype.comp (LinearMap.fst ℝ (movSp v) ℝ) +
        (LinearMap.snd ℝ (movSp v) ℝ).smulRight p
    have hg (x : movSp v × ℝ) : g x = (x.1 : V) + x.2 • p := rfl
    have hle : movSp w ≤ LinearMap.range g := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(⟨v x - x, hmove x⟩ - f x • b, -f x), ?_⟩
      change (v x - x) - f x • (b : V) + (-f x) • p = w x - x
      rw [hw, hb, smul_add, neg_smul]
      abel
    have hp_ne : p ≠ 0 := by
      intro hp_zero
      have hsmall : movSp w ≤ movSp v := by
        intro x hx
        obtain ⟨y, rfl⟩ := hle hx
        simpa only [hg, hp_zero, smul_zero, add_zero] using y.1.property
      have hsmall_dim := Submodule.finrank_mono hsmall
      change Module.finrank ℝ (movSp w) = Module.finrank ℝ (movSp v) + 1 at hcover
      omega
    have hp_proj : (fixSp v).starProjection p = p :=
      Submodule.starProjection_eq_self_iff.mpr hp
    have hzero_proj (x : movSp v) : (fixSp v).starProjection (x : V) = 0 := by
      change (x : V) ∈ (fixSp v).starProjection.ker
      rw [Submodule.ker_starProjection, ← horth]
      exact x.property
    have hginj : Function.Injective g := by
      apply (injective_iff_map_eq_zero g).mpr
      intro x hx
      have hs : x.2 • p = 0 := by
        simpa only [hg, map_add, map_smul, hzero_proj, hp_proj, zero_add, map_zero] using
          congrArg ((fixSp v).starProjection) hx
      have hs_zero : x.2 = 0 := (smul_eq_zero.mp hs).resolve_right hp_ne
      have hm_zero : x.1 = 0 := Subtype.ext (by
        simpa only [hg, hs_zero, zero_smul, add_zero, Submodule.coe_zero] using hx)
      exact Prod.ext hm_zero hs_zero
    let eRange := LinearEquiv.ofInjective g hginj
    have hdim : Module.finrank ℝ (movSp w) = Module.finrank ℝ (LinearMap.range g) := by
      rw [← eRange.finrank_eq, Module.finrank_prod, Module.finrank_self]
      exact hcover
    have hT := Submodule.eq_of_le_of_finrank_eq hle hdim
    let e : (movSp v × ℝ) ≃ₗ[ℝ] movSp w :=
      eRange.trans (LinearEquiv.ofEq _ _ hT.symm)
    have he (x : movSp v × ℝ) : (e x : V) = (x.1 : V) + x.2 • p := hg x

    let A (u : V ≃ₗᵢ[ℝ] V) : Module.End ℝ (movSp u) :=
      (1 - u.toLinearEquiv.toLinearMap).restrict
        (fun x _ => ⟨-x, by simp [sub_eq_add_neg, add_comm]⟩)
    have hA (u : V ≃ₗᵢ[ℝ] V) (x : movSp u) : (A u x : V) = (x : V) - u x := rfl
    have hcd (u : V ≃ₗᵢ[ℝ] V) : CAP13C.cd u = (A u).det := rfl
    let D : Module.End ℝ (movSp v × ℝ) :=
      (e.symm : movSp w →ₗ[ℝ] _) ∘ₗ A w ∘ₗ (e : _ →ₗ[ℝ] movSp w)
    let d := f.comp g
    have hd (x : movSp v × ℝ) : d x = f ((x.1 : V) + x.2 • p) := congrArg f (hg x)
    have hD (x : movSp v × ℝ) : D x = (A v x.1 + d x • b, d x) := by
      apply e.injective
      apply Subtype.ext
      change (e (e.symm (A w (e x))) : V) = (e (A v x.1 + d x • b, d x) : V)
      simp only [e.apply_symm_apply, hA w, he]
      change (x.1 : V) + x.2 • p - w ((x.1 : V) + x.2 • p) =
        (A v x.1 : V) + d x • (b : V) + d x • p
      rw [hw, hA, hd, map_add, map_smul, hp_fixed, hb, smul_add]
      abel
    have hinner : inner ℝ α p = ‖p‖ ^ 2 := by
      have h := Submodule.starProjection_inner_eq_zero (K := fixSp v) α p hp
      change inner ℝ (α - p) p = 0 at h
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
      exact sub_eq_zero.mp h
    calc
      CAP13C.cd w = D.det := (LinearMap.det_conj (A w) e.symm).symm
      _ = (A v).det * d (0, 1) := HXCAP13CAux.det_rank_one_blocks _ _ _ _ hD
      _ = 2 * CAP13C.cd v * ‖p‖ ^ 2 / ‖α‖ ^ 2 := by
        have hdp : d (0, 1) = f p := by rw [hd]; simp
        rw [hdp, hf, hinner, ← hcd v]
        ring)
