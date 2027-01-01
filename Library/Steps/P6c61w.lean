/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6thb
public import Library.Steps.P6c61a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6C61W

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B : Type}

/-- The coboundary of a cochain `ψ` on the ridges, evaluated on a face `s`. -/
noncomputable def cob (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) : ℤ :=
  ∑ v ∈ s, F1.sign s v * ψ (s.erase v)

/-- The sign of the re-sorting of the vertices of `s` under the vertex map `g`. -/
noncomputable def vsign (g : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card

/-- Theorem A in existence form. -/
def DUALITY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs),
      ∃ Φ : (Finset (CPFVtx B) → ℤ) →ₗ[ℤ] (Finset (CPFVtx B) → ℤ),
      (∀ φ : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => Φ φ s.1) = 0) ∧
      (∀ φ : Finset (CPFVtx B) → ℤ,
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), Φ φ s = 0) ↔
          ∃ ψ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = cob ψ s) ∧
      (∀ c : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
        ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), c s = Φ φ s) ∧
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Φ φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
            (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ F16.Refl.S) s * Φ φ s))

/-- Corollary 6.1 relative to Theorem A. -/
def UNIT_P6C61W : Prop := DUALITY → P6THB.CHAR61

end P6C61W

namespace HXP6C61WAux

open Finset F1 F16 F18 LTJ LCTRO Matrix
open scoped Matrix

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable section

private def rationalMap {I : Type} [Fintype I] [DecidableEq I]
    (P : (I → ℤ) →ₗ[ℤ] (I → ℤ)) : (I → ℚ) →ₗ[ℚ] (I → ℚ) :=
  (Matrix.of fun i j => (P (Pi.single j 1) i : ℚ)).mulVecLin

private theorem rationalMap_scale {I : Type} [Fintype I] [DecidableEq I]
    (P : (I → ℤ) →ₗ[ℤ] (I → ℤ)) {x : I → ℚ} {z : I → ℤ} {d : ℚ}
    (hz : ∀ i, (z i : ℚ) = d * x i) (i : I) :
    (P z i : ℚ) = d * rationalMap P x i := by
  have hdecomp : (∑ j : I, z j • Pi.single j (1 : ℤ)) = z := by
    funext j
    simp [Pi.single_apply]
  calc
    (P z i : ℚ) = ∑ j : I, (P (Pi.single j 1) i : ℚ) * (z j : ℚ) := by
      conv_lhs => rw [← hdecomp]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sum, Int.cast_mul, mul_comm]
    _ = d * rationalMap P x i := by
      simp only [rationalMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hz]
      ring

private theorem mulVec_scale {I J : Type} [Fintype I]
    (D : Matrix J I ℤ) (Dq : Matrix J I ℚ) (hD : ∀ j i, (D j i : ℚ) = Dq j i)
    {x : I → ℚ} {z : I → ℤ} {d : ℚ} (hz : ∀ i, (z i : ℚ) = d * x i) (j : J) :
    ((D *ᵥ z) j : ℚ) = d * (Dq *ᵥ x) j := by
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hD, hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem transpose_pair {I J : Type} [Fintype I] [Fintype J]
    (D : Matrix J I ℚ) (x : J → ℚ) (z : I → ℚ) :
    (Dᵀ *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (D *ᵥ z) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private theorem sign_square (n : ℕ) : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

/-- The rational extension of duality restricts to an isomorphism on cycles. -/
private theorem trace_on_cycles {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (n : ℕ) (D : Matrix J I ℤ) (Dq : Matrix J I ℚ) (hD : ∀ j i, (D j i : ℚ) = Dq j i)
    (P : (I → ℤ) →ₗ[ℤ] (I → ℤ))
    (hcycle : ∀ x, D *ᵥ P x = 0)
    (hkernel : ∀ x, P x = 0 ↔ ∃ y : J → ℤ, Dᵀ *ᵥ y = x)
    (S R : (I → ℚ) →ₗ[ℚ] (I → ℚ)) (eS eR : Equiv.Perm I) (a b : I → ℤ)
    (ha : ∀ i, (a i : ℚ) * (a i : ℚ) = 1)
    (hb : ∀ i, (b i : ℚ) * (b i : ℚ) = 1)
    (hS : ∀ x i, S x (eS i) = (a i : ℚ) * x i)
    (hR : ∀ x i, R x (eR i) = (b i : ℚ) * x i)
    (hP : ∀ (x y : I → ℤ), (∀ i, y (eR i) = b i * x i) →
      ∀ i, P y (eS i) = (-1 : ℤ) ^ n * (a i * P x i)) :
    let Z := LinearMap.ker Dq.mulVecLin
    ∃ A B : Z →ₗ[ℚ] Z,
      (∀ z, (A z : I → ℚ) = S z) ∧ (∀ z, (B z : I → ℚ) = R z) ∧
      LinearMap.trace ℚ Z A = (-1 : ℚ) ^ n * LinearMap.trace ℚ Z B := by
  classical
  let Z := LinearMap.ker Dq.mulVecLin
  let F := rationalMap P
  let c : ℚ := (-1 : ℚ) ^ n
  have hc : c * c = 1 := sign_square n
  have hDtr : ∀ i j, (Dᵀ i j : ℚ) = Dqᵀ i j := fun i j => hD j i
  have hFcycle (x : I → ℚ) : F x ∈ Z := by
    obtain ⟨d, z, hd, hz⟩ := HXG1DAux.clear_den x
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    change Dq *ᵥ F x = 0
    funext j
    have h := mulVec_scale D Dq hD (rationalMap_scale P hz) j
    rw [hcycle z] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd0
  have hFkernel (x : I → ℚ) : F x = 0 ↔ ∃ y : J → ℚ, Dqᵀ *ᵥ y = x := by
    constructor
    · intro hx
      apply HXG1DAux.lift_boundary Dqᵀ Dᵀ hDtr x
      intro d z _ hz
      apply (hkernel z).mp
      funext i
      apply (Int.cast_injective (α := ℚ))
      rw [rationalMap_scale P hz i]
      change (d : ℚ) * F x i = 0
      rw [hx]
      simp
    · rintro ⟨y, rfl⟩
      obtain ⟨d, z, hd, hz⟩ := HXG1DAux.clear_den y
      have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      have hzero := (hkernel (Dᵀ *ᵥ z)).mpr ⟨z, rfl⟩
      funext i
      have h := rationalMap_scale P (mulVec_scale Dᵀ Dqᵀ hDtr hz) i
      rw [hzero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hd0
  have hF (x : I → ℚ) : F (R x) = c • S (F x) := by
    obtain ⟨d, z, hd, hz⟩ := HXG1DAux.clear_den x
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    let w : I → ℤ := fun j => b (eR.symm j) * z (eR.symm j)
    have hw (i : I) : w (eR i) = b i * z i := by simp [w]
    have hwr (j : I) : (w j : ℚ) = d * R x j := by
      obtain ⟨i, rfl⟩ := eR.surjective j
      rw [hw, hR, Int.cast_mul, hz]
      ring
    funext j
    obtain ⟨i, rfl⟩ := eS.surjective j
    apply mul_left_cancel₀ hd0
    change d * rationalMap P (R x) (eS i) = d * (c * S (F x) (eS i))
    rw [← rationalMap_scale P hwr, hP z w hw, hS]
    push_cast
    change c * ((a i : ℚ) * (P z i : ℚ)) = _
    rw [rationalMap_scale P hz]
    ring
  have hSinj : Function.Injective S := by
    intro x y h
    funext i
    have hi := congrFun h (eS i)
    rw [hS, hS] at hi
    apply mul_left_cancel₀ _ hi
    intro hzero
    simpa [hzero] using ha i
  have hRpair (x y : I → ℚ) : R x ⬝ᵥ R y = x ⬝ᵥ y := by
    change (∑ i, R x i * R y i) = ∑ i, x i * y i
    rw [← Equiv.sum_comp eR (fun i => R x i * R y i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hR, hR]
    calc
      _ = ((b i : ℚ) * (b i : ℚ)) * (x i * y i) := by ring
      _ = _ := by rw [hb, one_mul]
  let FZ : Z →ₗ[ℚ] Z := F.restrict fun x _ => hFcycle x
  have hFZ : Function.Injective FZ := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hzero : F z = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    obtain ⟨w, hw⟩ := (hFkernel z).mp hzero
    have hdz : Dq *ᵥ (z : I → ℚ) = 0 := z.property
    apply dotProduct_self_eq_zero.mp
    calc
      (z : I → ℚ) ⬝ᵥ z = (Dqᵀ *ᵥ w) ⬝ᵥ z := by rw [hw]
      _ = 0 := by rw [transpose_pair, hdz, dotProduct_zero]
  let E : Z ≃ₗ[ℚ] Z :=
    LinearEquiv.ofBijective FZ ⟨hFZ, LinearMap.surjective_of_injective hFZ⟩
  have hZS (z : I → ℚ) (hz : z ∈ Z) : S z ∈ Z := by
    obtain ⟨v, hv⟩ := E.surjective ⟨z, hz⟩
    have he : F v = z := congrArg Subtype.val hv
    have hil : S (F v) = c • F (R v) := by rw [hF, smul_smul, hc, one_smul]
    rw [← he, hil]
    exact Z.smul_mem c (hFcycle _)
  have hZR (z : I → ℚ) (hz : z ∈ Z) : R z ∈ Z := by
    change Dq *ᵥ R z = 0
    have hdZ : Dq *ᵥ z = 0 := hz
    have hall (y : J → ℚ) : y ⬝ᵥ (Dq *ᵥ R z) = 0 := by
      let w := Dqᵀ *ᵥ y
      let x : I → ℚ := fun i => (b i : ℚ) * w (eR i)
      have hrx : R x = w := by
        funext j
        obtain ⟨i, rfl⟩ := eR.surjective j
        rw [hR]
        change (b i : ℚ) * ((b i : ℚ) * w (eR i)) = _
        rw [← mul_assoc, hb, one_mul]
      have hFw : F w = 0 := (hFkernel w).mpr ⟨y, rfl⟩
      have hx : S (F x) = 0 := by
        have h := hF x
        rw [hrx, hFw] at h
        rw [← one_smul ℚ (S (F x)), ← hc, ← smul_smul, ← h, smul_zero]
      obtain ⟨v, hv⟩ := (hFkernel x).mp (hSinj (hx.trans S.map_zero.symm))
      calc
        _ = w ⬝ᵥ R z := (transpose_pair Dq y (R z)).symm
        _ = x ⬝ᵥ z := hrx ▸ hRpair x z
        _ = 0 := by rw [← hv, transpose_pair, hdZ, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp (hall _)
  let A : Z →ₗ[ℚ] Z := S.restrict hZS
  let B : Z →ₗ[ℚ] Z := R.restrict hZR
  refine ⟨A, B, fun _ => rfl, fun _ => rfl, ?_⟩
  have hconj : A = c • E.conj B := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change S z = c • F (R (E.symm z))
    have he : F (E.symm z) = (z : I → ℚ) := congrArg Subtype.val (E.apply_symm_apply z)
    rw [hF, he, smul_smul, hc, one_smul]
  rw [hconj, map_smul, smul_eq_mul, LinearMap.trace_conj']

private abbrev vertexEmbedding (Q : CoxFactor) : Vt Q ↪ CPFVtx Q.B :=
  Function.Embedding.subtype _

private def faceIndex (Q : CoxFactor) (k : ℕ) (d : ℤ) (hd : d + 1 = k) :
    LCTRO.Fc (Vt Q) (Xc Q) k ≃ ↥(F1.faces (cpf Q.cs Q.chi) d) := by
  classical
  let f : LCTRO.Fc (Vt Q) (Xc Q) k → ↥(F1.faces (cpf Q.cs Q.chi) d) :=
    fun s => ⟨s.1.map (vertexEmbedding Q), by
      simp only [F1.faces, Finset.mem_filter, Finset.card_map]
      exact ⟨HXLTJAux.mem_xc.mp s.2.1, by rw [s.2.2, hd]⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t h
    exact Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  · intro t
    have ht := t.property
    simp only [F1.faces, Finset.mem_filter] at ht
    let s := t.1.subtype (fun v => v ∈ verts (cpf Q.cs Q.chi))
    have he : s.map (vertexEmbedding Q) = t.1 :=
      Finset.subtype_map_of_mem (HXLTJAux.face_sub_verts Q ht.1)
    have hs : s ∈ Xc Q := HXLTJAux.mem_xc.mpr (he.symm ▸ ht.1)
    have hc : s.card = t.1.card := by rw [← he, Finset.card_map]
    refine ⟨⟨s, hs, ?_⟩, Subtype.ext he⟩
    rw [hc]
    exact_mod_cast ht.2.trans hd

private def extendOnFaces {V I : Type} [LinearOrder V] {K : Finset (Finset V)}
    {d : ℤ} (e : I ≃ ↥(F1.faces K d)) : (I → ℤ) →ₗ[ℤ] (Finset V → ℤ) := by
  classical
  exact
    { toFun := fun x s => if h : s ∈ F1.faces K d then x (e.symm ⟨s, h⟩) else 0
      map_add' := by
        intro x y
        funext s
        by_cases h : s ∈ F1.faces K d <;> simp [h]
      map_smul' := by
        intro a x
        funext s
        by_cases h : s ∈ F1.faces K d <;> simp [h] }

private theorem extendOnFaces_at {V I : Type} [LinearOrder V] {K : Finset (Finset V)}
    {d : ℤ} (e : I ≃ ↥(F1.faces K d)) (x : I → ℤ) (i : I) :
    extendOnFaces e x (e i).1 = x i := by
  classical
  simp [extendOnFaces, (e i).property]

private theorem transpose_cob {B : Type} (K : Finset (Finset (CPFVtx B)))
    (hK : F1.IsComplex K) (m d : ℤ) (hd : d + 1 = m)
    (s : ↥(F1.faces K m)) (ψ : Finset (CPFVtx B) → ℤ) :
    ((F1.bdMatrix K m d)ᵀ *ᵥ (fun t => ψ t.1)) s = P6C61W.cob ψ s.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, F1.bdMatrix, P6C61W.cob]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  have hs := s.property
  simp only [F1.faces, Finset.mem_filter] at hs
  let t : ↥(F1.faces K d) := ⟨s.1.erase v, by
    simp only [F1.faces, Finset.mem_filter]
    refine ⟨hK.2 _ hs.1 _ (Finset.erase_subset _ _), ?_⟩
    change ((s.1.erase v).card : ℤ) = d + 1
    have hc := Finset.card_erase_add_one hv
    have hs' : (s.1.card : ℤ) = m + 1 := hs.2
    omega⟩
  rw [Finset.sum_eq_single t]
  · simp [t]
  · intro r _ hr
    have hne : s.1.erase v ≠ r.1 := fun h => hr (Subtype.ext h.symm)
    simp [hne]
  · simp

private theorem icoef_on_vertices (Q : CoxFactor) (s t : Finset (Vt Q)) :
    HXG1DAux.icoef (s.map (vertexEmbedding Q)) (t.map (vertexEmbedding Q)) =
      HXG1DAux.icoef s t := by
  classical
  let _ : DecidableEq (Vt Q) := (inferInstance : LinearOrder (Vt Q)).toDecidableEq
  let _ : DecidableEq (CPFVtx Q.B) := (inferInstance : LinearOrder (CPFVtx Q.B)).toDecidableEq
  unfold HXG1DAux.icoef
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  let e := vertexEmbedding Q
  have hsign : F1.sign (s.map e) (e x) = F1.sign s x := by
    unfold F1.sign
    rw [Finset.filter_map, Finset.card_map]
    apply congrArg (fun T : Finset (Vt Q) => (-1 : ℤ) ^ T.card)
    apply Finset.filter_congr
    intro y _
    rfl
  have herase : ((s.map e).erase (e x) = t.map e) ↔ s.erase x = t := by
    have he : (s.map e).erase (e x) = (s.erase x).map e := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun h => hne (congrArg e h), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
        exact ⟨fun h => hne (e.injective h), y, hy, rfl⟩
    rw [he]
    exact (Finset.map_injective e).eq_iff
  change (if (s.map e).erase (e x) = t.map e then F1.sign (s.map e) (e x) else 0) =
    (if s.erase x = t then F1.sign s x else 0)
  by_cases h : s.erase x = t
  · exact (ite_eq_left (herase.mpr h)).trans (hsign.trans (ite_eq_left h).symm)
  · exact (ite_eq_right (fun he => h (herase.mp he))).trans (ite_eq_right h).symm

private def permutationOnFaces {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V))
    (g : Equiv.Perm V) (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X) (k : ℕ) :
    Equiv.Perm (LCTRO.Fc V X k) := by
  let f : LCTRO.Fc V X k → LCTRO.Fc V X k :=
    fun s => ⟨s.1.map g.toEmbedding, hg _ s.2.1, by simp [s.2.2]⟩
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp ?_)
  intro s t h
  exact Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

private theorem gC_on_face {V : Type} [Fintype V] [LinearOrder V]
    (X : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X) (k : ℕ) (x : LCTRO.Fc V X k → ℚ)
    (i : LCTRO.Fc V X k) :
    LCTRO.gC X g k x (permutationOnFaces X g hg k i) = LCTRO.osign g i.1 * x i := by
  classical
  simp only [LCTRO.gC, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  change (∑ j, (if i.1.map g.toEmbedding = j.1.map g.toEmbedding
    then LCTRO.osign g j.1 else 0) * x j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : i.1.map g.toEmbedding ≠ j.1.map g.toEmbedding :=
      fun h => hj (Subtype.ext ((Finset.map_injective _ h).symm))
    simp [hne]
  · simp

private theorem face_image (Q : CoxFactor) (F : Refl) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F u v)
    (k : ℕ) (d : ℤ) (hd : d + 1 = k) (i : LCTRO.Fc (Vt Q) (Xc Q) k) :
    (faceIndex Q k d hd (permutationOnFaces (Xc Q) g (HXLTJAux.xc_map Q F u g hg) k i)).1 =
      (faceIndex Q k d hd i).1.image (act Q.cs u ∘ Fx Q.chi F) := by
  classical
  change (i.1.map g.toEmbedding).map (vertexEmbedding Q) =
    (i.1.map (vertexEmbedding Q)).image (act Q.cs u ∘ Fx Q.chi F)
  rw [HXLTJAux.map_g_eq Q F u g hg]
  apply Finset.image_congr
  intro v hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
  exact F52.Shared.fx_act Q F u x.property

private theorem vsign_on_vertices (Q : CoxFactor) (F : Refl) (u : Q.G)
    (g : Equiv.Perm (Vt Q)) (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F u v)
    (s : Finset (Vt Q)) :
    (P6C61W.vsign (act Q.cs u ∘ Fx Q.chi F) (s.map (vertexEmbedding Q)) : ℚ) =
      LCTRO.osign g s := by
  classical
  have he (v : Vt Q) : (g v : CPFVtx Q.B) =
      (act Q.cs u ∘ Fx Q.chi F) (v : CPFVtx Q.B) :=
    (hg v).trans (F52.Shared.fx_act Q F u v.property)
  simp only [P6C61W.vsign, LCTRO.osign, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← Finset.prodMap_map_product, Finset.filter_map, Finset.card_map]
  congr 1
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  change (p.1.1 < p.2.1 ∧
    (act Q.cs u ∘ Fx Q.chi F) p.2.1 < (act Q.cs u ∘ Fx Q.chi F) p.1.1) ↔ _
  rw [← he p.2, ← he p.1]
  rfl

private theorem top_boundaries_zero (Q : CoxFactor) (k : ℕ)
    (hk : k + 1 = Fintype.card Q.B) : LCTRO.B (Vt Q) (Xc Q) (k + 1) = ⊥ := by
  classical
  have hEmpty : IsEmpty (LCTRO.Fc (Vt Q) (Xc Q) (k + 1 + 1)) := ⟨fun x => by
    have hle : x.1.card ≤ (Xc Q).sup Finset.card := Finset.le_sup x.2.1
    have hdim := HXG1DAux.xc_dim Q
    unfold F1.dim at hdim
    rw [x.2.2] at hle
    omega⟩
  have hb : LCTRO.bd (Vt Q) (Xc Q) (k + 1) = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x = 0 := by
      funext i
      exact (hEmpty.false i).elim
    rw [hx, map_zero, LinearMap.zero_apply]
  simp [LCTRO.B, hb]

private theorem trace_induced (Q : CoxFactor) (k : ℕ) (hk : k + 1 = Fintype.card Q.B)
    (g : Equiv.Perm (Vt Q)) (φ : (j : ℕ) → LCTRO.H (Vt Q) (Xc Q) j →ₗ[ℚ]
      LCTRO.H (Vt Q) (Xc Q) j) (hφ : LTJ.Induced Q g φ)
    (A : LCTRO.Z (Vt Q) (Xc Q) (k + 1) →ₗ[ℚ] LCTRO.Z (Vt Q) (Xc Q) (k + 1))
    (hA : ∀ z, (A z : LCTRO.Fc (Vt Q) (Xc Q) (k + 1) → ℚ) =
      LCTRO.gC (Xc Q) g (k + 1) z) :
    LinearMap.trace ℚ _ (φ (k + 1)) = LinearMap.trace ℚ _ A := by
  let Z := LCTRO.Z (Vt Q) (Xc Q) (k + 1)
  have hb : (LCTRO.B (Vt Q) (Xc Q) (k + 1)).comap Z.subtype = ⊥ := by
    rw [top_boundaries_zero Q k hk]
    ext z
    simp
  let e : LCTRO.H (Vt Q) (Xc Q) (k + 1) ≃ₗ[ℚ] Z := Submodule.quotEquivOfEqBot _ hb
  have he (z : Z) : e.symm z = LCTRO.hcls (Vt Q) (Xc Q) (k + 1) z := rfl
  have heq : e.conj (φ (k + 1)) = A := by
    apply LinearMap.ext
    intro z
    change e (φ (k + 1) (e.symm z)) = A z
    rw [he z, hφ _ z (A z) (hA z), ← he, e.apply_symm_apply]
  rw [← heq]
  exact (LinearMap.trace_conj' _ _).symm

private theorem character (dual : P6C61W.DUALITY) : P6THB.CHAR61 := by
  classical
  intro Q hCryst hRank u gS gR hgS hgR φS φR hφS hφR
  obtain ⟨Φ, hcycles, hkernel, _, hEquiv⟩ :=
    dual Q.B Q.G Q.M Q.cs Q.irr hCryst hRank Q.chi
  let k := Fintype.card Q.B - 1
  have hk : k + 1 = Fintype.card Q.B := by dsimp [k]; omega
  let I := LCTRO.Fc (Vt Q) (Xc Q) (k + 1)
  let J := LCTRO.Fc (Vt Q) (Xc Q) k
  let K := cpf Q.cs Q.chi
  let m : ℤ := (Fintype.card Q.B : ℤ) - 1
  let d : ℤ := (Fintype.card Q.B : ℤ) - 2
  let top := faceIndex Q (k + 1) m (by dsimp [m]; omega)
  let ridge := faceIndex Q k d (by dsimp [d]; omega)
  let D : Matrix J I ℤ := fun j i => F1.bdMatrix K m d (ridge j) (top i)
  let Dq : Matrix J I ℚ := Matrix.of fun j i => LCTRO.bcoef i.1 j.1
  let P : (I → ℤ) →ₗ[ℤ] (I → ℤ) :=
    { toFun := fun x i => Φ (extendOnFaces top x) (top i).1
      map_add' := by intro x y; funext i; simp
      map_smul' := by
        intro a x
        funext i
        change Φ (extendOnFaces top (a • x)) (top i).1 =
          (a • Φ (extendOnFaces top x)) (top i).1
        rw [map_smul, map_smul] }
  have hD (j : J) (i : I) : (D j i : ℚ) = Dq j i := by
    change (HXG1DAux.icoef (i.1.map (vertexEmbedding Q)) (j.1.map (vertexEmbedding Q)) : ℚ) =
      LCTRO.bcoef i.1 j.1
    rw [icoef_on_vertices]
    exact HXG1DAux.entry_eq _ _ (by simp [i.2.2, j.2.2])
  have hPcycle (x : I → ℤ) : D *ᵥ P x = 0 := by
    funext j
    change (∑ i : I, D j i * Φ (extendOnFaces top x) (top i).1) = 0
    have h := congrFun (hcycles (extendOnFaces top x)) (ridge j)
    change (∑ s : ↥(F1.faces K m), F1.bdMatrix K m d (ridge j) s *
      Φ (extendOnFaces top x) s.1) = 0 at h
    rw [← Equiv.sum_comp top] at h
    exact h
  have hCob (ψ : Finset (CPFVtx Q.B) → ℤ) (i : I) :
      (Dᵀ *ᵥ (fun j => ψ (ridge j).1)) i = P6C61W.cob ψ (top i).1 := by
    have h := transpose_cob K (cpf_isComplex Q.cs Q.chi) m d (by dsimp [m, d]; omega) (top i) ψ
    change (∑ t : ↥(F1.faces K d), F1.bdMatrix K m d t (top i) * ψ t.1) =
      P6C61W.cob ψ (top i).1 at h
    rw [← Equiv.sum_comp ridge] at h
    exact h
  have hPker (x : I → ℤ) : P x = 0 ↔ ∃ y : J → ℤ, Dᵀ *ᵥ y = x := by
    have hr : P x = 0 ↔ ∀ s ∈ F1.faces K m, Φ (extendOnFaces top x) s = 0 := by
      constructor
      · intro h s hs
        obtain ⟨i, hi⟩ := top.surjective ⟨s, hs⟩
        have he := congrFun h i
        change Φ (extendOnFaces top x) (top i).1 = 0 at he
        rw [hi] at he
        exact he
      · intro h
        funext i
        exact h (top i).1 (top i).2
    rw [hr, hkernel]
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨fun j => ψ (ridge j).1, ?_⟩
      funext i
      rw [hCob, ← hψ _ (top i).2, extendOnFaces_at]
    · rintro ⟨y, hy⟩
      refine ⟨extendOnFaces ridge y, ?_⟩
      intro s hs
      obtain ⟨i, hi⟩ := top.surjective ⟨s, hs⟩
      have hsi : (top i).1 = s := congrArg Subtype.val hi
      have hre : (fun j => extendOnFaces ridge y (ridge j).1) = y :=
        funext (extendOnFaces_at ridge y)
      rw [← hsi, extendOnFaces_at, ← hCob, hre, hy]
  let s := act Q.cs u ∘ Fx Q.chi Refl.S
  let r := act Q.cs u ∘ Fx Q.chi Refl.SR
  let eS := permutationOnFaces (Xc Q) gS (HXLTJAux.xc_map Q .S u gS hgS) (k + 1)
  let eR := permutationOnFaces (Xc Q) gR (HXLTJAux.xc_map Q .SR u gR hgR) (k + 1)
  let a : I → ℤ := fun i => P6C61W.vsign s (top i).1
  let b : I → ℤ := fun i => P6C61W.vsign r (top i).1
  have himS (i : I) : (top (eS i)).1 = (top i).1.image s :=
    face_image Q .S u gS hgS (k + 1) m _ i
  have himR (i : I) : (top (eR i)).1 = (top i).1.image r :=
    face_image Q .SR u gR hgR (k + 1) m _ i
  have ha (i : I) : (a i : ℚ) = LCTRO.osign gS i.1 :=
    vsign_on_vertices Q .S u gS hgS i.1
  have hb (i : I) : (b i : ℚ) = LCTRO.osign gR i.1 :=
    vsign_on_vertices Q .SR u gR hgR i.1
  have hP (x y : I → ℤ) (hy : ∀ i, y (eR i) = b i * x i) (i : I) :
      P y (eS i) = (-1 : ℤ) ^ Fintype.card Q.B * (a i * P x i) := by
    have hy' (t : Finset (CPFVtx Q.B)) (ht : t ∈ F1.faces K m) :
        extendOnFaces top y (t.image r) = P6C61W.vsign r t * extendOnFaces top x t := by
      obtain ⟨j, hj⟩ := top.surjective ⟨t, ht⟩
      have htj : (top j).1 = t := congrArg Subtype.val hj
      rw [← htj, ← himR, extendOnFaces_at, extendOnFaces_at]
      exact hy j
    have h := hEquiv u (extendOnFaces top x) (extendOnFaces top y) hy' (top i).1 (top i).2
    rw [← himS i] at h
    exact h
  obtain ⟨A, B, hA, hB, htrace⟩ := trace_on_cycles (Fintype.card Q.B) D Dq hD P hPcycle hPker
    (LCTRO.gC (Xc Q) gS (k + 1)) (LCTRO.gC (Xc Q) gR (k + 1)) eS eR a b
    (fun i => by rw [ha, LCTRO.osign]; exact sign_square _)
    (fun i => by rw [hb, LCTRO.osign]; exact sign_square _)
    (fun x i => by rw [ha]; exact gC_on_face _ _ _ _ x i)
    (fun x i => by rw [hb]; exact gC_on_face _ _ _ _ x i)
    hP
  have hSdeg := congrArg (fun j => LinearMap.trace ℚ _ (φS j)) hk
  have hRdeg := congrArg (fun j => LinearMap.trace ℚ _ (φR j)) hk
  rw [← HXLTJAux.negpow_eq_sg, ← hSdeg, ← hRdeg,
    trace_induced Q k hk gS φS hφS A hA, trace_induced Q k hk gR φR hφR B hB]
  exact htrace

end

end HXP6C61WAux

theorem P6C61W.unitProof_P6C61W : P6C61W.UNIT_P6C61W := by
  exact HXP6C61WAux.character
