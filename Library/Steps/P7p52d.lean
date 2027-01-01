/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7smod

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P52D

open Finset F1 F16 F18 P7SMOD

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Proposition 5.2 (d) of the earlier paper on parabolic geometry and homology**: for a finite irreducible Coxeter factor of rank `n ≥ 2` and `0 < k < h + 2`,
the chain map of `R^k` maps the top cycles `H` into themselves, and its restriction to `H` has trace `(-1)^n`. -/
def UNIT_P7P52D : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 →
      (∀ z ∈ topQ Q,
        pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) ((Rx Q.chi)^[k]) z ∈ topQ Q) ∧
      (∀ f : topQ Q →ₗ[ℚ] topQ Q,
        (∀ z : topQ Q, ((f z : topQ Q) : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℚ) =
          pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) ((Rx Q.chi)^[k]) (z : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℚ)) →
        LinearMap.trace ℚ (topQ Q) f = ((-1 : ℚ) ^ Fintype.card Q.B))

end P7P52D

namespace HXP7P52DAux

open Finset F1 F16 F18 P7SMOD

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private HXP4THIVAux.faceIndex HXP4THIVAux.rationalTop from Library.Steps.P4thiv
open private HXTROAux.keepZ HXTROAux.union_in_fixed from Library.Steps.Ltj

private theorem face_map (Q : CoxFactor) {a : CPFVtx Q.B → CPFVtx Q.B}
    {g : Equiv.Perm (LTJ.Vt Q)} (hg : ∀ v, (g v : CPFVtx Q.B) = a v)
    (s : Finset (LTJ.Vt Q)) :
    (s.map g.toEmbedding).map (Function.Embedding.subtype _) =
      (s.map (Function.Embedding.subtype _)).image a := by
  rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro v _
  simpa only [Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
    Equiv.coe_toEmbedding, Function.comp_apply] using hg v

private theorem boundary_coordinates (Q : CoxFactor) (n : ℕ) (d : ℤ)
    (hd : d + 1 = (n + 1 : ℕ)) (hb : d - 1 + 1 = (n : ℤ))
    (z : faces (cpf Q.cs Q.chi) d → ℚ) (t : LCTRO.Fc (LTJ.Vt Q) (LTJ.Xc Q) n) :
    LCTRO.bd (LTJ.Vt Q) (LTJ.Xc Q) n (fun s => z (HXP4THIVAux.faceIndex Q (n + 1) d hd s)) t =
      bdQ (cpf Q.cs Q.chi) d (d - 1) z (HXP4THIVAux.faceIndex Q n (d - 1) hb t) := by
  simp only [LCTRO.bd, bdQ, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
    Matrix.of_apply, Matrix.map_apply]
  rw [← (HXP4THIVAux.faceIndex Q (n + 1) d hd).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [← HXG1DAux.entry_eq s.1 t.1 (by rw [s.2.2, t.2.2])]
  exact congrArg (Int.cast : ℤ → ℚ)
    (F10.Stellar.bdSum_map (OrderEmbedding.subtype (· ∈ verts (cpf Q.cs Q.chi))) s.1 t.1).symm

private theorem action_coordinates (Q : CoxFactor) {a : CPFVtx Q.B → CPFVtx Q.B}
    {g : Equiv.Perm (LTJ.Vt Q)} (hg : ∀ v, (g v : CPFVtx Q.B) = a v)
    (m : ℕ) (d : ℤ) (hd : d + 1 = (m : ℤ))
    (z : faces (cpf Q.cs Q.chi) d → ℚ) (t : LCTRO.Fc (LTJ.Vt Q) (LTJ.Xc Q) m) :
    LCTRO.gC (LTJ.Xc Q) g m (fun s => z (HXP4THIVAux.faceIndex Q m d hd s)) t =
      pushQ (cpf Q.cs Q.chi) d a z (HXP4THIVAux.faceIndex Q m d hd t) := by
  simp only [LCTRO.gC, pushQ, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
    Matrix.of_apply, Matrix.map_apply]
  rw [← (HXP4THIVAux.faceIndex Q m d hd).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have hindex (u : LCTRO.Fc (LTJ.Vt Q) (LTJ.Xc Q) m) :
      (HXP4THIVAux.faceIndex Q m d hd u).val = u.1.map (Function.Embedding.subtype _) := rfl
  simp only [P4THIV.pushMatrix, hindex, ← face_map Q hg, Finset.map_inj]
  by_cases h : t.1 = s.1.map g.toEmbedding
  · simp only [h, ↓reduceIte]
    unfold LCTRO.osign P4THIV.isgn
    push_cast
    congr 1
    simp only [Finset.card_filter, Finset.sum_product, Finset.sum_map,
      Function.Embedding.subtype_apply, ← hg, Subtype.coe_lt_coe]
  · simp [h, Ne.symm h]

private theorem homology_trace (Q : CoxFactor) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ σ ∈ LTJ.Xc Q, σ.map g.toEmbedding ∈ LTJ.Xc Q)
    (hfree : ∀ σ ∈ LTJ.Xc Q, σ.Nonempty → σ.map g.toEmbedding ≠ σ)
    (φ : (m : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) m →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) m)
    (hφ : LTJ.Induced Q g φ) :
    LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = (-1 : ℚ) ^ Fintype.card Q.B := by
  have hempty : (∅ : Finset (LTJ.Vt Q)) ∈ LTJ.Xc Q :=
    HXLTJAux.mem_xc.mpr (by simpa using (cpf_isComplex Q.cs Q.chi).1)
  have hK : LCTRO.K (LTJ.Xc Q) g = {∅} := by
    ext A
    simp only [Finset.mem_singleton]
    constructor
    · intro hA
      obtain ⟨hface, hfixed, horbits⟩ := HXTROAux.union_in_fixed g hA
      have hU : LCTRO.U A = ∅ := by
        by_contra h
        exact hfree _ hface (Finset.nonempty_iff_ne_empty.mpr h) hfixed.symm
      simpa only [hU, Finset.image_empty] using horbits.symm
    · rintro rfl
      exact HXLTJAux.mem_KT.mpr ⟨Finset.empty_subset _, by simpa [LCTRO.U] using hempty⟩
  have hchi : LCTRO.rchiK (LTJ.Xc Q) g = -1 := by simp [LCTRO.rchiK, hK]
  have hsum : ∑ m ∈ Finset.range (Fintype.card (LTJ.Vt Q) + 1),
      (-1 : ℚ) ^ (m + 1) * LinearMap.trace ℚ _ (φ m) =
        (-1 : ℚ) ^ (Fintype.card Q.B + 1) * LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) := by
    apply Finset.sum_eq_single (Fintype.card Q.B)
    · intro m _ hm
      let _ := G1D.unitProof_G1D Q m hm
      rw [HXLTJAux.trace_zero_of_sub, mul_zero]
    · intro hm
      have hlt : Fintype.card (LTJ.Vt Q) < Fintype.card Q.B := by
        simp only [Finset.mem_range] at hm
        omega
      let _ := HXLTJAux.H_sub_of_gt Q _ hlt
      rw [HXLTJAux.trace_zero_of_sub, mul_zero]
  have h := (LCTRO.unitProof_TRO _ _ g (HXLTJAux.xc_isCx Q) hg).2 φ hφ
  rw [hsum, hchi, pow_succ] at h
  let p := (-1 : ℚ) ^ Fintype.card Q.B
  let t := LinearMap.trace ℚ _ (φ (Fintype.card Q.B))
  have hp : p * p = 1 := by
    dsimp [p]
    rw [← mul_pow]
    norm_num
  change p * (-1) * t = -1 at h
  change t = p
  calc
    t = (p * p) * t := by rw [hp, one_mul]
    _ = -p * (p * (-1) * t) := by ring
    _ = p := by rw [h]; ring

set_option maxHeartbeats 2000000 in
private theorem trace_of_face_free (Q : CoxFactor) (hQ : 2 ≤ Fintype.card Q.B)
    {a : CPFVtx Q.B → CPFVtx Q.B} (ha : IsSimpAut (cpf Q.cs Q.chi) a)
    (hfree : ∀ S ∈ cpf Q.cs Q.chi, S.Nonempty → S.image a ≠ S) :
    let Δ := cpf Q.cs Q.chi
    let C := pushQ Δ (dim Δ) a
    (∀ z ∈ topQ Q, C z ∈ topQ Q) ∧
      (∀ f : topQ Q →ₗ[ℚ] topQ Q, (∀ z : topQ Q, (f z).val = C z.val) →
        LinearMap.trace ℚ _ f = (-1 : ℚ) ^ Fintype.card Q.B) := by
  classical
  let Δ := cpf Q.cs Q.chi
  let d := dim Δ
  let C := pushQ Δ d a
  change (∀ z ∈ topQ Q, C z ∈ topQ Q) ∧
    (∀ f : topQ Q →ₗ[ℚ] topQ Q, (∀ z : topQ Q, (f z).val = C z.val) →
      LinearMap.trace ℚ _ f = (-1 : ℚ) ^ Fintype.card Q.B)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card Q.B ≠ 0 by omega)
  have hd : d + 1 = (n + 1 : ℕ) := by
    have h := P4THIVLat.cpfDim Q
    dsimp [d, Δ]
    omega
  have hb : d - 1 + 1 = (n : ℤ) := by omega
  let g : Equiv.Perm (LTJ.Vt Q) := Set.BijOn.equiv a ha.1
  have hg (v : LTJ.Vt Q) : (g v : CPFVtx Q.B) = a v := rfl
  have hgX (s : Finset (LTJ.Vt Q)) (hs : s ∈ LTJ.Xc Q) : s.map g.toEmbedding ∈ LTJ.Xc Q := by
    rw [HXLTJAux.mem_xc, face_map Q hg]
    exact (ha.2 _ (HXLTJAux.sub_verts Q s)).mp (HXLTJAux.mem_xc.mp hs)
  have hfreeX (s : Finset (LTJ.Vt Q)) (hs : s ∈ LTJ.Xc Q) (hsne : s.Nonempty) :
      s.map g.toEmbedding ≠ s := by
    intro he
    have he' := congrArg (Finset.map (Function.Embedding.subtype _)) he
    rw [face_map Q hg] at he'
    exact hfree _ (HXLTJAux.mem_xc.mp hs) hsne.map he'
  let Z := LCTRO.Z (LTJ.Vt Q) (LTJ.Xc Q) (n + 1)
  let T := LinearEquiv.funCongrLeft ℚ ℚ (HXP4THIVAux.faceIndex Q (n + 1) d hd)
  have hmem (z : faces Δ d → ℚ) : T z ∈ Z ↔ z ∈ topQ Q := by
    change LCTRO.bd (LTJ.Vt Q) (LTJ.Xc Q) n (T z) = 0 ↔ bdQ Δ d (d - 1) z = 0
    constructor
    · intro hz
      funext s
      obtain ⟨t, rfl⟩ := (HXP4THIVAux.faceIndex Q n (d - 1) hb).surjective s
      exact (boundary_coordinates Q n d hd hb z t).symm.trans (congrFun hz t)
    · intro hz
      funext t
      exact (boundary_coordinates Q n d hd hb z t).trans (congrFun hz _)
  have hact (z : faces Δ d → ℚ) : LCTRO.gC (LTJ.Xc Q) g (n + 1) (T z) = T (C z) := by
    funext t
    exact action_coordinates Q hg (n + 1) d hd z t
  refine ⟨fun z hz => (hmem (C z)).mp ?_, ?_⟩
  · rw [← hact]
    exact HXTROAux.keepZ g (HXLTJAux.xc_isCx Q) hgX _ ((hmem z).mpr hz)
  · intro f hf
    have hT : (topQ Q).map T.toLinearMap = Z := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hmem x).mpr hx
      · intro hz
        obtain ⟨x, rfl⟩ := T.surjective z
        exact ⟨x, (hmem x).mp hz, rfl⟩
    let E := T.ofSubmodules (topQ Q) Z hT
    obtain ⟨Etop, hcls⟩ := HXP4THIVAux.rationalTop Q n hn
    let I := E.trans Etop.symm
    have hI (z : topQ Q) : I z = LCTRO.hcls (LTJ.Vt Q) (LTJ.Xc Q) (n + 1) (E z) :=
      hcls (E z)
    obtain ⟨φ, hφ⟩ := (LCTRO.unitProof_TRO _ _ g (HXLTJAux.xc_isCx Q) hgX).1
    have hconj : I.conj f = φ (n + 1) := by
      apply LinearMap.ext
      intro y
      obtain ⟨z, rfl⟩ := I.surjective y
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hI (f z), hI z]
      symm
      apply hφ (n + 1) (E z) (E (f z))
      change T (f z).val = LCTRO.gC (LTJ.Xc Q) g (n + 1) (T z.val)
      rw [hf z, hact]
    rw [← LinearMap.trace_conj' f I, hconj]
    exact (congrArg (fun m => LinearMap.trace ℚ _ (φ m)) hn.symm).trans
      (homology_trace Q g hgX hfreeX φ hφ)

end HXP7P52DAux

theorem P7P52D.unitProof_P7P52D : P7P52D.UNIT_P7P52D := by
  intro Q hQ k hk hlt
  exact HXP7P52DAux.trace_of_face_free Q hQ (F56.Rot.iterate_rx_isSimpAut Q k)
    ((CAP52.unitProof_CAP52 Q).2 k hk hlt).2
