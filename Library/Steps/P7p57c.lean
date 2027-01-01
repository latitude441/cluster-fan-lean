/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7smod
public import Library.Steps.Sg3n
public import Library.Steps.P7vant
public import Library.Steps.Rotho
public import Library.Steps.P4l32w

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P57C

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The boundary map over `ℂ`: -/
noncomputable def bdC {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) :
    ((faces Δ m) → ℂ) →ₗ[ℂ] ((faces Δ n) → ℂ) :=
  ((bdMatrix Δ m n).map (Int.cast : ℤ → ℂ)).mulVecLin

/-- The chain map over `ℂ` of a vertex map `φ`: -/
noncomputable def pushMapC {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) :
    ((faces Δ k) → ℂ) →ₗ[ℂ] ((faces Δ k) → ℂ) :=
  ((P4THIV.pushMatrix Δ k φ).map (Int.cast : ℤ → ℂ)).mulVecLin

/-- `U = H^{R = (-1)^(n+1)}`: the top cycles `z` over `ℂ` with `R z = (-1)^(n+1) z`, `n` the rank. -/
noncomputable def Uall (Q : CoxFactor) : Submodule ℂ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  LinearMap.ker (bdC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) ⊓
    LinearMap.ker (pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi) -
      ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) • LinearMap.id)

/-- The chain map of the vertex action of `w ∈ W`. -/
noncomputable def wAct (Q : CoxFactor) (w : Q.G) :
    ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) →ₗ[ℂ] ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (act Q.cs w)

/-- `w S`: `S` first, then `w`. -/
noncomputable def wS (Q : CoxFactor) (w : Q.G) :
    ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) →ₗ[ℂ] ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  wAct Q w * pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi)

/-- `w S` maps `U` into `U`, for every factor of rank at least 2 and every `w`. -/
def Preserve : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → ∀ w : Q.G, ∀ x ∈ Uall Q, wS Q w x ∈ Uall Q

/-- The printed Proposition 5.7 (One vanishing trace) over `ℂ`: -/
def VANISH : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → ∀ w : Q.G, ∀ hU : ∀ x ∈ Uall Q, wS Q w x ∈ Uall Q,
    (SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w ↔ LinearMap.trace ℂ (Uall Q) ((wS Q w).restrict hU) = 0)

/-- **Proposition 5.7 of the earlier paper on parabolic geometry and homology, One vanishing trace, over `ℂ`.** -/
def UNIT_P7P57C : Prop := Preserve ∧ VANISH

end P7P57C

namespace HXP7P57CAux

open Finset F1 F16 F18
open P7P57C (bdC pushMapC Uall wS)
open scoped TensorProduct

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private orientation_agrees signed_push_product from Library.Steps.P7smod
open private boundary_pushC_of_isSimpAut from Library.Steps.Rotho
open private cycle_trace from Library.Steps.P4thiv
open private trace_add_trace_mul_of_fixed from Library.Steps.P7vant

private theorem coordinates_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (x : ι → ℤ) :
    TensorProduct.piScalarRight ℤ ℂ ℂ ι (c ⊗ₜ[ℤ] x) =
      c • ((Int.castRingHom ℂ) ∘ x) := by
  funext i
  simp [Algebra.smul_def, mul_comm]

private theorem matrix_baseChange {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix κ ι ℤ) (x : ℂ ⊗[ℤ] (ι → ℤ)) :
    TensorProduct.piScalarRight ℤ ℂ ℂ κ (D.mulVecLin.baseChange ℂ x) =
      (D.map (Int.castRingHom ℂ)).mulVecLin (TensorProduct.piScalarRight ℤ ℂ ℂ ι x) := by
  induction x with
  | tmul c z =>
    simp only [LinearMap.baseChange_tmul, coordinates_tmul, map_smul]
    congr 1
    funext i
    exact RingHom.map_mulVec (Int.castRingHom ℂ) D z i
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem trace_kernel_cast {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix κ ι ℤ) (A : Matrix ι ι ℤ)
    (hZ : ∀ x ∈ D.mulVecLin.ker, A.mulVecLin x ∈ D.mulVecLin.ker)
    (hC : ∀ x ∈ (D.map (Int.castRingHom ℂ)).mulVecLin.ker,
      (A.map (Int.castRingHom ℂ)).mulVecLin x ∈ (D.map (Int.castRingHom ℂ)).mulVecLin.ker) :
    LinearMap.trace ℂ _ ((A.map (Int.castRingHom ℂ)).mulVecLin.restrict hC) =
      algebraMap ℤ ℂ (LinearMap.trace ℤ _ (A.mulVecLin.restrict hZ)) := by
  let b := D.mulVecLin
  let bC := (D.map (Int.castRingHom ℂ)).mulVecLin
  let f := A.mulVecLin
  let fC := (A.map (Int.castRingHom ℂ)).mulVecLin
  let e := TensorProduct.piScalarRight ℤ ℂ ℂ ι
  let e' := TensorProduct.piScalarRight ℤ ℂ ℂ κ
  have hmap : (b.baseChange ℂ).ker.map e.toLinearMap = bC.ker := by
    ext y : 1
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hz : b.baseChange ℂ x = 0 := LinearMap.mem_ker.mp hx
      change bC (e x) = 0
      have hh : e' (b.baseChange ℂ x) = bC (e x) := matrix_baseChange D x
      rw [← hh, hz, map_zero]
    · intro hy
      have hz : bC y = 0 := LinearMap.mem_ker.mp hy
      refine ⟨e.symm y, LinearMap.mem_ker.mpr (e'.injective ?_), e.apply_symm_apply y⟩
      have hh : e' (b.baseChange ℂ (e.symm y)) = bC (e (e.symm y)) :=
        matrix_baseChange D (e.symm y)
      rw [hh, e.apply_symm_apply, hz, map_zero]
  let E : ℂ ⊗[ℤ] b.ker ≃ₗ[ℂ] bC.ker :=
    (LinearMap.tensorKerEquiv ℂ ℂ b).trans (e.ofSubmodules _ _ hmap)
  have hE (c : ℂ) (x : b.ker) :
      (E (c ⊗ₜ[ℤ] x) : ι → ℂ) = e (c ⊗ₜ[ℤ] (x : ι → ℤ)) := by
    rfl
  let g := f.restrict hZ
  let gC := fC.restrict hC
  have hcomm : gC.comp E.toLinearMap = E.toLinearMap.comp (g.baseChange ℂ) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c x
    apply Subtype.ext
    change fC (E (c ⊗ₜ[ℤ] x)).val = (E (g.baseChange ℂ (c ⊗ₜ[ℤ] x))).val
    rw [LinearMap.baseChange_tmul, hE, hE]
    exact (matrix_baseChange A (c ⊗ₜ[ℤ] (x : ι → ℤ))).symm
  have hconj : gC = E.conj (g.baseChange ℂ) := by
    apply LinearMap.ext
    intro y
    simpa [LinearEquiv.conj_apply] using DFunLike.congr_fun hcomm (E.symm y)
  change LinearMap.trace ℂ bC.ker gC = algebraMap ℤ ℂ (LinearMap.trace ℤ b.ker g)
  rw [hconj, LinearMap.trace_conj', LinearMap.trace_baseChange]

private theorem pushMapC_comp {V : Type} [LinearOrder V]
    {Δ : Finset (Finset V)} {f g : V → V}
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) (hf : IsSimpAut Δ f) (hg : IsSimpAut Δ g) (d : ℤ) :
    pushMapC Δ d (f ∘ g) = (pushMapC Δ d f).comp (pushMapC Δ d g) := by
  change ((P4THIV.pushMatrix Δ d (f ∘ g)).map (Int.castRingHom ℂ)).mulVecLin =
    ((P4THIV.pushMatrix Δ d f).map (Int.castRingHom ℂ)).mulVecLin.comp
      ((P4THIV.pushMatrix Δ d g).map (Int.castRingHom ℂ)).mulVecLin
  rw [signed_push_product hfaces hf hg, Matrix.map_mul, Matrix.mulVecLin_mul]

private theorem pushMapC_agrees {V : Type} [LinearOrder V]
    {Δ : Finset (Finset V)} {f g : V → V}
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) (d : ℤ) (h : ∀ v ∈ verts Δ, f v = g v) :
    pushMapC Δ d f = pushMapC Δ d g := by
  have hm : P4THIV.pushMatrix Δ d f = P4THIV.pushMatrix Δ d g := by
    ext t s : 1
    have hs : ∀ v ∈ s.val, f v = g v := fun v hv =>
      h v (hfaces s.val (Finset.mem_filter.mp s.property).1 hv)
    simp only [P4THIV.pushMatrix, Finset.image_congr hs, orientation_agrees hs]
  simp only [pushMapC, hm]

private theorem pushMapC_id {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (d : ℤ) :
    pushMapC Δ d id = 1 := by
  classical
  have hm : (P4THIV.pushMatrix Δ d id).map (Int.castRingHom ℂ) = 1 := by
    ext t s : 1
    simp only [Matrix.map_apply, P4THIV.pushMatrix, Finset.image_id, Matrix.one_apply]
    by_cases hs : t = s
    · subst t
      have hbad (p : V × V) : ¬ (p.1 < p.2 ∧ p.2 < p.1) := fun h => lt_asymm h.1 h.2
      simp [P4THIV.isgn, hbad]
    · have hst : s.val ≠ t.val := fun h => hs (Subtype.ext h.symm)
      simp [hs, hst]
  change ((P4THIV.pushMatrix Δ d id).map (Int.castRingHom ℂ)).mulVecLin = _
  rw [hm, Matrix.mulVecLin_one]
  rfl

private theorem ws_as_reflection (Q : CoxFactor) (w : Q.G) :
    let Δ := cpf Q.cs Q.chi
    wS Q w = pushMapC Δ (dim Δ) (Tmap Q.chi Refl.S w) := by
  let Δ := cpf Q.cs Q.chi
  have hf : ∀ s ∈ Δ, s ⊆ verts Δ := fun _ hs => HXLTJAux.face_sub_verts Q hs
  have hS : IsSimpAut Δ (Sx Q.chi) := F52.Shared.fx_isSimpAut Q Refl.S
  change (pushMapC Δ (dim Δ) (act Q.cs w)).comp (pushMapC Δ (dim Δ) (Sx Q.chi)) = _
  rw [← pushMapC_comp hf (F52.Shared.act_isSimpAut Q w) hS]
  exact pushMapC_agrees hf _ (fun _ hv => (F52.Shared.sx_act Q w hv).symm)

private theorem ws_rotate (Q : CoxFactor) (w : Q.G) :
    let Δ := cpf Q.cs Q.chi
    wS Q w * pushMapC Δ (dim Δ) (Rx Q.chi) =
      pushMapC Δ (dim Δ) (Tmap Q.chi Refl.SR w) := by
  let Δ := cpf Q.cs Q.chi
  have hf : ∀ s ∈ Δ, s ⊆ verts Δ := fun _ hs => HXLTJAux.face_sub_verts Q hs
  rw [ws_as_reflection Q w]
  change (pushMapC Δ (dim Δ) (Tmap Q.chi Refl.S w)).comp
    (pushMapC Δ (dim Δ) (Rx Q.chi)) = _
  rw [← pushMapC_comp hf (HXLTJAux.tmap_isSimpAut Q Refl.S w) (F52.Shared.rx_isSimpAut Q)]
  apply pushMapC_agrees hf
  intro v hv
  change Sx Q.chi (act Q.cs w (Rx Q.chi v)) = Sx Q.chi (Rx Q.chi (act Q.cs w v))
  rw [F52.Shared.rx_act Q w hv]

private theorem rotation_sandwich (Q : CoxFactor) (w : Q.G) :
    let Δ := cpf Q.cs Q.chi
    let R := pushMapC Δ (dim Δ) (Rx Q.chi)
    R * wS Q w * R = wS Q w := by
  let Δ := cpf Q.cs Q.chi
  let d := dim Δ
  let r := Rx Q.chi
  let f := Tmap Q.chi Refl.S w
  have hf : ∀ s ∈ Δ, s ⊆ verts Δ := fun _ hs => HXLTJAux.face_sub_verts Q hs
  have hr := F52.Shared.rx_isSimpAut Q
  have ht := HXLTJAux.tmap_isSimpAut Q Refl.S w
  rw [ws_as_reflection Q w]
  change ((pushMapC Δ d r).comp (pushMapC Δ d f)).comp (pushMapC Δ d r) = pushMapC Δ d f
  rw [← pushMapC_comp hf hr ht, ← pushMapC_comp hf (F52.Shared.isSimpAut_comp Δ hr ht) hr]
  apply pushMapC_agrees hf
  intro v hv
  change Rx Q.chi (Sx Q.chi (act Q.cs w (Rx Q.chi v))) = Sx Q.chi (act Q.cs w v)
  rw [← F52.Shared.rx_act Q w hv]
  exact F52.Shared.rx_sx_rx Q (F52.Shared.act_mem_verts Q w hv)

private theorem rotation_period (Q : CoxFactor) :
    let Δ := cpf Q.cs Q.chi
    pushMapC Δ (dim Δ) (Rx Q.chi) ^ (Q.chi.order + 2) = 1 := by
  let Δ := cpf Q.cs Q.chi
  let d := dim Δ
  let r := Rx Q.chi
  let R := pushMapC Δ d r
  have hf : ∀ s ∈ Δ, s ⊆ verts Δ := fun _ hs => HXLTJAux.face_sub_verts Q hs
  have hp (m : ℕ) : pushMapC Δ d (r^[m]) = R ^ m := by
    induction m with
    | zero => simpa only [Function.iterate_zero, pow_zero] using pushMapC_id Δ d
    | succ m ih =>
      rw [Function.iterate_succ', pushMapC_comp hf (F52.Shared.rx_isSimpAut Q)
        (F52.Shared.rx_iter_isSimpAut Q m) d, ih, pow_succ']
      rfl
  change R ^ (Q.chi.order + 2) = 1
  rw [← hp]
  exact (pushMapC_agrees hf d (f := r^[Q.chi.order + 2]) (g := id)
    (fun _ hv => F52.Shared.rx_period Q hv)).trans (pushMapC_id Δ d)

private theorem complex_boundary_push {V : Type} [LinearOrder V]
    (Δ : Finset (Finset V)) (f : V → V) (hf : IsSimpAut Δ f)
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) (m n : ℤ) (z : faces Δ m → ℂ) :
    bdC Δ m n (pushMapC Δ m f z) = pushMapC Δ n f (bdC Δ m n z) := by
  let D := bdMatrix Δ m n
  let A := P4THIV.pushMatrix Δ m f
  let B := P4THIV.pushMatrix Δ n f
  have h : D * A = B * D := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx := boundary_pushC_of_isSimpAut Δ f hf hfaces m n x
    change D.mulVec (A.mulVec x) = B.mulVec (D.mulVec x) at hx
    simpa only [Matrix.mulVec_mulVec] using hx
  change (D.map (Int.castRingHom ℂ)).mulVec ((A.map (Int.castRingHom ℂ)).mulVec z) =
    (B.map (Int.castRingHom ℂ)).mulVec ((D.map (Int.castRingHom ℂ)).mulVec z)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, h]

private theorem push_preserves_cycles {V : Type} [LinearOrder V]
    (Δ : Finset (Finset V)) (f : V → V) (hf : IsSimpAut Δ f)
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) (d : ℤ) :
    ∀ z ∈ (bdC Δ d (d - 1)).ker, pushMapC Δ d f z ∈ (bdC Δ d (d - 1)).ker := by
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  rw [complex_boundary_push Δ f hf hfaces, hz, map_zero]

private theorem mem_Uall_iff (Q : CoxFactor)
    (z : faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) → ℂ) :
    let Δ := cpf Q.cs Q.chi
    let d := dim Δ
    z ∈ Uall Q ↔ z ∈ (bdC Δ d (d - 1)).ker ∧
      pushMapC Δ d (Rx Q.chi) z = (-1 : ℂ) ^ (Fintype.card Q.B + 1) • z := by
  simp [Uall, LinearMap.mem_ker, sub_eq_zero]

theorem preserve_eigenspace (Q : CoxFactor) (w : Q.G) :
    ∀ z ∈ Uall Q, wS Q w z ∈ Uall Q := by
  let Δ := cpf Q.cs Q.chi
  let d := dim Δ
  let R := pushMapC Δ d (Rx Q.chi)
  let A := wS Q w
  let e := (-1 : ℂ) ^ (Fintype.card Q.B + 1)
  have he : e * e = 1 := by
    dsimp only [e]
    rw [← mul_pow]
    norm_num
  intro z hz
  obtain ⟨hzH, hzR⟩ := (mem_Uall_iff Q z).mp hz
  change R z = e • z at hzR
  apply (mem_Uall_iff Q (A z)).mpr
  refine ⟨?_, ?_⟩
  · change wS Q w z ∈ (bdC Δ d (d - 1)).ker
    rw [ws_as_reflection Q w]
    exact push_preserves_cycles Δ _ (HXLTJAux.tmap_isSimpAut Q Refl.S w)
      (fun _ hs => HXLTJAux.face_sub_verts Q hs) d z hzH
  · change R (A z) = e • A z
    have h := DFunLike.congr_fun (rotation_sandwich Q w) z
    change R (A (R z)) = A z at h
    calc
      R (A z) = e • (e • R (A z)) := by rw [smul_smul, he, one_smul]
      _ = e • R (A (R z)) := by rw [hzR, map_smul, map_smul]
      _ = e • A z := by rw [h]

set_option maxHeartbeats 800000 in
private theorem trace_reflection (Q : CoxFactor) (hn : 2 ≤ Fintype.card Q.B)
    (F : Refl) (w : Q.G) (d : ℤ) (hd : d = (Fintype.card Q.B : ℤ) - 1) :
    let Δ := cpf Q.cs Q.chi
    let H := (bdC Δ d (d - 1)).ker
    let T := pushMapC Δ d (Tmap Q.chi F w)
    ∀ hmap : ∀ z ∈ H, T z ∈ H,
      LinearMap.trace ℂ H (T.restrict hmap) =
        algebraMap ℚ ℂ (LTJ.sg ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w))) *
          algebraMap ℚ ℂ (SG3N.NF Q F w) := by
  let k := Fintype.card Q.B - 1
  have hk : Fintype.card Q.B = k + 1 := by dsimp only [k]; omega
  have hdk : d = (k : ℤ) := by rw [hd, hk]; push_cast; ring
  clear hd
  subst d
  let Δ := cpf Q.cs Q.chi
  let f := Tmap Q.chi F w
  let H := (bdC Δ (k : ℤ) ((k : ℤ) - 1)).ker
  let L := (bd Δ (k : ℤ) ((k : ℤ) - 1)).ker
  let T := pushMapC Δ (k : ℤ) f
  change ∀ hmap : ∀ z ∈ H, T z ∈ H, LinearMap.trace ℂ H (T.restrict hmap) = _
  intro hmap
  have hj : ∀ z ∈ L, P4THIV.pushC Δ (k : ℤ) f z ∈ L := by
    intro z hz
    change bd Δ (k : ℤ) ((k : ℤ) - 1) (P4THIV.pushC Δ (k : ℤ) f z) = 0
    rw [HXP4THIVAux.boundary_pushC Q F w, show bd Δ (k : ℤ) ((k : ℤ) - 1) z = 0 from hz,
      map_zero]
  let j := (P4THIV.pushC Δ (k : ℤ) f).restrict hj
  have hcast : LinearMap.trace ℂ H (T.restrict hmap) = (LinearMap.trace ℤ L j : ℂ) :=
    trace_kernel_cast (bdMatrix Δ (k : ℤ) ((k : ℤ) - 1)) (P4THIV.pushMatrix Δ (k : ℤ) f) hj hmap
  let s := (Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)
  have hsign : (if Even s then (1 : ℚ) else -1) = LTJ.sg s := by
    split_ifs with hs
    · rw [HXLTJAux.sg_congr (b := 0) (by simpa using Int.even_iff.mp hs), HXLTJAux.sg_zero]
    · rw [HXLTJAux.sg_congr (b := 1) (by simpa using Int.not_even_iff.mp hs)]
      norm_num [LTJ.sg]
  have h := cycle_trace Q F w k hk j (fun _ => rfl)
  change (LinearMap.trace ℤ L j : ℚ) = (if Even s then 1 else -1) * SG3N.NF Q F w at h
  rw [hsign] at h
  rw [hcast]
  simpa only [map_mul, map_intCast] using congrArg (algebraMap ℚ ℂ) h

private theorem fold_sign_at_rank (Q : CoxFactor) (w : Q.G) :
    let n := Fintype.card Q.B
    let a (F : Refl) := (n : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)
    (-1 : ℂ) ^ (n + 1) * algebraMap ℚ ℂ (LTJ.sg (a Refl.SR)) =
      -algebraMap ℚ ℂ (LTJ.sg (a Refl.S)) := by
  classical
  let n := Fintype.card Q.B
  let a (F : Refl) := (n : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)
  have hj : RHOP.sizeJ Q Refl.S + RHOP.sizeJ Q Refl.SR = (n : ℤ) := by
    rw [← COR152Aux.sJsum Q Refl.S]
    congr 1
    unfold RHOP.sizeJ RHOP.sizeJ'
    refine congrArg (fun u : Finset Q.B => (u.card : ℤ)) ?_
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Q.chi.colour b = true ↔ ¬ Q.chi.colour b = false
    cases Q.chi.colour b <;> simp
  have hs := (SG1Aux.partA Q Refl.S w).2
  have ht := (SG1Aux.partA Q Refl.SR w).2
  have hc := (P4L32W.unitProof_P4L32W Q w).2.2.2 Refl.S |>.2.1
  have hds := HXSG3NAux.two_dim CC.unitProof_CC Q Refl.S w
  have hdt := HXSG3NAux.two_dim CC.unitProof_CC Q Refl.SR w
  have hpar : (a Refl.S + a Refl.SR) % 2 = (n : ℤ) % 2 := by
    dsimp only [a]
    omega
  have hsign : LTJ.sg (a Refl.S) * LTJ.sg (a Refl.SR) = (-1 : ℚ) ^ n := by
    rw [← HXLTJAux.sg_add, HXLTJAux.sg_congr hpar, ← HXLTJAux.negpow_eq_sg]
  have hQ : (-1 : ℚ) ^ (n + 1) * LTJ.sg (a Refl.SR) = -LTJ.sg (a Refl.S) := by
    calc
      _ = -(LTJ.sg (a Refl.S)) * (LTJ.sg (a Refl.SR) * LTJ.sg (a Refl.SR)) := by
        rw [pow_succ, ← hsign]
        ring
      _ = _ := by rw [HXLTJAux.sg_sq, mul_one]
  simpa only [map_mul, map_pow, map_neg, map_one] using congrArg (algebraMap ℚ ℂ) hQ

set_option maxHeartbeats 1200000 in
theorem trace_vanishing (Q : CoxFactor) (hn : 2 ≤ Fintype.card Q.B) (w : Q.G) :
    ∀ hmap : ∀ z ∈ Uall Q, wS Q w z ∈ Uall Q,
      SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w ↔
        LinearMap.trace ℂ (Uall Q) ((wS Q w).restrict hmap) = 0 := by
  intro hmap
  let Δ := cpf Q.cs Q.chi
  let d := dim Δ
  let e := (-1 : ℂ) ^ (Fintype.card Q.B + 1)
  let H := (bdC Δ d (d - 1)).ker
  let U := Uall Q
  let R := pushMapC Δ d (Rx Q.chi)
  let A := wS Q w
  have hf : ∀ s ∈ Δ, s ⊆ verts Δ := fun _ hs => HXLTJAux.face_sub_verts Q hs
  have hR : ∀ z ∈ H, R z ∈ H :=
    push_preserves_cycles Δ _ (F52.Shared.rx_isSimpAut Q) hf d
  have hT (F : Refl) : ∀ z ∈ H, pushMapC Δ d (Tmap Q.chi F w) z ∈ H :=
    push_preserves_cycles Δ _ (HXLTJAux.tmap_isSimpAut Q F w) hf d
  have hA : ∀ z ∈ H, A z ∈ H := by
    intro z hz
    change wS Q w z ∈ H
    rw [ws_as_reflection Q w]
    exact hT Refl.S z hz
  let r : Module.End ℂ H := R.restrict hR
  let a : Module.End ℂ H := A.restrict hA
  let l := Q.chi.order + 2
  have hrpow (k : ℕ) (z : H) : ((r ^ k) z).val = (R ^ k) z.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' r, pow_succ' R]
      change R (((r ^ k) z).val) = R ((R ^ k) z.val)
      rw [ih]
  have hr : r ^ l = 1 := by
    have h := rotation_period Q
    change R ^ l = 1 at h
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    rw [hrpow, h]
    rfl
  have har : r * a * r = a := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (R * A * R) z.val = A z.val
    exact DFunLike.congr_fun (rotation_sandwich Q w) z.val
  have he : e * e = 1 := by
    dsimp only [e]
    rw [← mul_pow]
    norm_num
  let q : Module.End ℂ H := e • r
  have hq2 : q ^ 2 = r ^ 2 := by
    simp only [q, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, he, one_smul]
  have hq : q ^ (2 * l) = 1 := by
    rw [pow_mul, hq2, ← pow_mul, Nat.mul_comm 2 l, pow_mul, hr, one_pow]
  have hqa : q * a * q = a := by
    simp only [q, smul_mul_assoc, mul_smul_comm, smul_smul, he, har, one_smul]
  let E : Submodule ℂ H := U.comap H.subtype
  let iso : E ≃ₗ[ℂ] U := Submodule.comapSubtypeEquivOfLe (show U ≤ H from inf_le_left)
  have hfixed (x : H) : x ∈ E ↔ q x = x := by
    constructor
    · intro hx
      have hxU : x.val ∈ Uall Q := hx
      have hxR : R x.val = e • x.val := ((mem_Uall_iff Q x.val).mp hxU).2
      apply Subtype.ext
      change e • R x.val = x.val
      rw [hxR, smul_smul, he, one_smul]
    · intro hx
      have hx' : e • R x.val = x.val := congrArg Subtype.val hx
      change x.val ∈ Uall Q
      apply (mem_Uall_iff Q x.val).mpr
      refine ⟨x.property, ?_⟩
      change R x.val = e • x.val
      calc
        R x.val = e • (e • R x.val) := by rw [smul_smul, he, one_smul]
        _ = e • x.val := by rw [hx']
  have hE : ∀ x ∈ E, a x ∈ E := fun x hx => hmap x.val hx
  have htraceU : LinearMap.trace ℂ U (A.restrict hmap) =
      LinearMap.trace ℂ E (a.restrict hE) := by
    let f : E →ₗ[ℂ] U := iso.toLinearMap.comp (a.restrict hE)
    let g : U →ₗ[ℂ] E := iso.symm.toLinearMap
    have hfg : f.comp g = A.restrict hmap := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl
    have hgf : g.comp f = a.restrict hE := by
      apply LinearMap.ext
      intro x
      exact iso.symm_apply_apply ((a.restrict hE) x)
    let basis := (Module.finBasis ℂ ↥U).map iso.symm
    letI : Module.Free ℂ ↥E := Module.Free.of_basis basis
    letI : Module.Finite ℂ ↥E := Module.Finite.of_basis basis
    rw [← hfg, ← hgf]
    exact LinearMap.trace_comp_comm' (R := ℂ) (M := ↥U) (N := ↥E) g f
  have htrace := trace_add_trace_mul_of_fixed q a l (by dsimp only [l]; omega)
    hq hqa E hfixed hE
  have hscale : a * q = e • (a * r) := mul_smul_comm _ _ _
  rw [hscale, map_smul, smul_eq_mul, ← htraceU] at htrace
  let s (F : Refl) :=
    algebraMap ℚ ℂ (LTJ.sg ((Fintype.card Q.B : ℤ) - 1 - dim (Kfw Q.cs Q.chi F w)))
  have hS : LinearMap.trace ℂ H a = s Refl.S * algebraMap ℚ ℂ (SG3N.NF Q Refl.S w) := by
    have h : a = (pushMapC Δ d (Tmap Q.chi Refl.S w)).restrict (hT Refl.S) := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact DFunLike.congr_fun (ws_as_reflection Q w) z.val
    rw [h]
    exact trace_reflection Q hn Refl.S w d (P4THIVLat.cpfDim Q) (hT Refl.S)
  have hSR : LinearMap.trace ℂ H (a * r) =
      s Refl.SR * algebraMap ℚ ℂ (SG3N.NF Q Refl.SR w) := by
    have h : a * r = (pushMapC Δ d (Tmap Q.chi Refl.SR w)).restrict (hT Refl.SR) := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact DFunLike.congr_fun (ws_rotate Q w) z.val
    rw [h]
    exact trace_reflection Q hn Refl.SR w d (P4THIVLat.cpfDim Q) (hT Refl.SR)
  have hsign : e * s Refl.SR = -s Refl.S := fold_sign_at_rank Q w
  rw [hS, hSR, ← mul_assoc, hsign] at htrace
  have hs : s Refl.S ≠ 0 := by
    have hsq : s Refl.S * s Refl.S = 1 := by
      dsimp only [s]
      rw [← map_mul, HXLTJAux.sg_sq, map_one]
    intro hz
    rw [hz, zero_mul] at hsq
    exact zero_ne_one hsq
  change _ ↔ LinearMap.trace ℂ U (A.restrict hmap) = 0
  constructor
  · intro heq
    rw [heq, neg_mul, add_neg_cancel] at htrace
    exact (mul_eq_zero.mp htrace.symm).resolve_left (by norm_num)
  · intro hz
    rw [hz, mul_zero, neg_mul, ← sub_eq_add_neg, ← mul_sub] at htrace
    apply (algebraMap ℚ ℂ).injective
    exact sub_eq_zero.mp ((mul_eq_zero.mp htrace).resolve_left hs)

end HXP7P57CAux

theorem P7P57C.unitProof_P7P57C : P7P57C.UNIT_P7P57C := by
  exact ⟨fun Q _ w => HXP7P57CAux.preserve_eigenspace Q w, HXP7P57CAux.trace_vanishing⟩
