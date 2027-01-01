/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Qg
public import Library.Steps.P6tr2
public import Library.Steps.P6c61w
public import Library.Steps.P6a1
public import Library.Steps.Sg3n
public import Library.Steps.Sphk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- definition, a rank of homology. The theorem sphereNumber_eq proves that it equals that absolute value.

namespace P6THMB

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `N_F(u)`: the rank of the reduced homology of `K(F, u)` in its top dimension. -/
noncomputable def sphereNumber (Q : CoxFactor) (F : Refl) (u : Q.G) : ℕ :=
  Module.finrank ℤ (F1.homology (Kfw Q.cs Q.chi F u) (F1.dim (Kfw Q.cs Q.chi F u)))

/-- Theorem B of the earlier paper on twisted integral duality. For every finite irreducible bicoloured Coxeter system of rank `n` and every `u`: -/
def UNIT_P6THMB : Prop :=
  ∀ (Q : CoxFactor) (u : Q.G),
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) =
        (-1 : ℤ) ^ Fintype.card Q.B * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) ∧
      sphereNumber Q Refl.S u = sphereNumber Q Refl.SR u ∧
      SG3N.NF Q Refl.S u = SG3N.NF Q Refl.SR u

end P6THMB

namespace HXP6THMBAux

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder

/-! ### The integral duality of QG on functions of faces -/

section Duality

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}

omit [Fintype B] [DecidableEq B] in
/-- The sign of an inverse vertex map on the image face. -/
theorem inverseSign (f r : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B))
    (hr : ∀ v ∈ s, r (f v) = v) : P6THAW.vsign r (s.image f) = P6THAW.vsign f s := by
  classical
  let inv (g : CPFVtx B → CPFVtx B) (t : Finset (CPFVtx B)) :=
    (t ×ˢ t).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)
  have hri (v : CPFVtx B) (hv : v ∈ s.image f) : r v ∈ s ∧ f (r v) = v := by
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    simp [hr _ hv', hv']
  have hc : (inv f s).card = (inv r (s.image f)).card := by
    refine Finset.card_nbij' (fun p => (f p.2, f p.1)) (fun p => (r p.2, r p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      change p ∈ inv f s at hp
      change (f p.2, f p.1) ∈ inv r (s.image f)
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Finset.mem_filter.mp hp |>.imp Finset.mem_product.mp id
      simp only [inv, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h1⟩, h4, by
        simpa only [hr _ h1, hr _ h2] using h3⟩
    · intro p hp
      change p ∈ inv r (s.image f) at hp
      change (r p.2, r p.1) ∈ inv f s
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Finset.mem_filter.mp hp |>.imp Finset.mem_product.mp id
      simp only [inv, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(hri _ h2).1, (hri _ h1).1⟩, h4, by
        simpa only [(hri _ h1).2, (hri _ h2).2] using h3⟩
    · intro p hp
      change p ∈ inv f s at hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact Prod.ext (hr _ h1) (hr _ h2)
    · intro p hp
      change p ∈ inv r (s.image f) at hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact Prod.ext (hri _ h1).2 (hri _ h2).2
  change (-1 : ℤ) ^ (inv r (s.image f)).card = (-1 : ℤ) ^ (inv f s).card
  rw [hc]

omit [DecidableEq B] in
/-- Two vertex maps that agree on the vertices of the parking complex have the same signed push-forward. -/
theorem push_congr (χ : Bicolouring cs) (d : ℤ) (f g : CPFVtx B → CPFVtx B)
    (hf : ∀ v ∈ F16.verts (cpf cs χ), f v = g v) :
    PaperVII.pushChains (cpf cs χ) d f = P6DUALH.push (cpf cs χ) g d := by
  classical
  have hSub (s : F1.faces (cpf cs χ) d) : s.val ⊆ F16.verts (cpf cs χ) :=
    F16.cpf_face_subset_verts cs χ _ (F1.Glue.mem_faces_iff.mp s.property).1
  unfold PaperVII.pushChains P6DUALH.push P6THAW.vsign
  congr 1
  ext t s
  have himage : s.val.image f = s.val.image g := Finset.image_congr (fun v hv => hf v (hSub s hv))
  have hinv : ((s.val ×ˢ s.val).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)) =
      ((s.val ×ˢ s.val).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)) := by
    apply Finset.filter_congr
    intro p hp
    rw [hf _ (hSub s (Finset.mem_product.mp hp).1), hf _ (hSub s (Finset.mem_product.mp hp).2)]
  simp only [Matrix.of_apply, himage, hinv]

omit [DecidableEq B] in
/-- The two actions of the integral comparison, written with the library reflections. -/
theorem actions (hirr : IsIrreducible M) (χ : Bicolouring cs) (d : ℤ) (u : W) :
    PaperVII.pushChains (cpf cs χ) d (PaperVII.cpAction χ u false) =
        P6DUALH.push (cpf cs χ) (act cs u ∘ Fx χ Refl.S) d ∧
      PaperVII.pushChains (cpf cs χ) d (PaperVII.cpAction χ u true) =
        P6DUALH.push (cpf cs χ) (Fx χ Refl.SR ∘ act cs u⁻¹) d := by
  constructor
  · apply push_congr
    intro v hv
    exact congrArg (F16.act cs u) (PaperVII.reflectVertex_actions χ hirr v hv).1
  · apply push_congr
    intro v hv
    exact (PaperVII.reflectVertex_actions χ hirr _ (F18.OptApi.act_mem_verts cs χ u⁻¹ _ hv)).2

/-- The integral duality for one irreducible system, read on functions of finite vertex sets. No crystallographic
condition and no classification. -/
theorem dualityAt (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∃ Φ : (Finset (CPFVtx B) → ℤ) →ₗ[ℤ] (Finset (CPFVtx B) → ℤ),
      (∀ φ : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => Φ φ s.1) = 0) ∧
      (∀ φ : Finset (CPFVtx B) → ℤ,
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), Φ φ s = 0) ↔
          ∃ ψ : Finset (CPFVtx B) → ℤ,
            ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = P6C61W.cob ψ s) ∧
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ Refl.SR)) = P6C61W.vsign (act cs u ∘ Fx χ Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Φ φ' (s.image (act cs u ∘ Fx χ Refl.S)) =
            (-1) ^ Fintype.card B * (P6C61W.vsign (act cs u ∘ Fx χ Refl.S) s * Φ φ s)) := by
  classical
  have hInt : PaperVII.IntegralDuality χ := (PaperVII.question6_5 B W M cs χ).2
  have hTop := (PaperVII.cpCriterion χ).mp hInt
  have hd2 : (Fintype.card B : ℤ) - 2 = (Fintype.card B : ℤ) - 1 - 1 := by ring
  rw [hd2]
  let K := cpf cs χ
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (Fintype.card B : ℤ) - 1 := ⟨_, rfl⟩
  rw [← hd] at hTop ⊢
  obtain ⟨L, _, hker, hequiv⟩ := hTop
  let c : ℤ := (-1 : ℤ) ^ Fintype.card B
  have hc : c * c = 1 := by
    change (-1 : ℤ) ^ Fintype.card B * (-1 : ℤ) ^ Fintype.card B = 1
    rw [← mul_pow]
    norm_num
  have hAdd (x y : Finset (CPFVtx B) → ℤ) :
      HXP6DUALHAux.ofFun K d (x + y) = HXP6DUALHAux.ofFun K d x + HXP6DUALHAux.ofFun K d y := by
    simp only [HXP6DUALHAux.ofFun, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hSmul (a : ℤ) (x : Finset (CPFVtx B) → ℤ) :
      HXP6DUALHAux.ofFun K d (a • x) = a • HXP6DUALHAux.ofFun K d x := by
    simp only [HXP6DUALHAux.ofFun, Pi.smul_apply, smul_assoc, Finset.smul_sum]
  let Φ : (Finset (CPFVtx B) → ℤ) →ₗ[ℤ] (Finset (CPFVtx B) → ℤ) :=
    { toFun := fun x s => if h : s ∈ F1.faces K d then (L (HXP6DUALHAux.ofFun K d x)).val ⟨s, h⟩ else 0
      map_add' := by
        intro x y
        funext s
        by_cases h : s ∈ F1.faces K d
        · simp only [Pi.add_apply, dite_eq_left h, hAdd, map_add, Submodule.coe_add]
        · simp only [Pi.add_apply, dite_eq_right h, add_zero]
      map_smul' := by
        intro a x
        funext s
        by_cases h : s ∈ F1.faces K d
        · simp only [Pi.smul_apply, dite_eq_left h, hSmul, map_smul, Submodule.coe_smul, RingHom.id_apply]
        · simp only [Pi.smul_apply, dite_eq_right h, smul_zero] }
  have hΦ (x : Finset (CPFVtx B) → ℤ) (s : F1.faces K d) :
      Φ x s.1 = (L (HXP6DUALHAux.ofFun K d x)).val s := by
    change (if h : s.1 ∈ F1.faces K d then (L (HXP6DUALHAux.ofFun K d x)).val ⟨s.1, h⟩ else 0) = _
    rw [dite_eq_left s.2]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x
    have he : (fun s : F1.faces K d => Φ x s.1) = (L (HXP6DUALHAux.ofFun K d x)).val :=
      funext (hΦ x)
    change F1.bd K d (d - 1) (fun s : F1.faces K d => Φ x s.1) = 0
    rw [he]
    exact LinearMap.mem_ker.mp (L (HXP6DUALHAux.ofFun K d x)).property
  · intro x
    have hzero : (∀ s ∈ F1.faces K d, Φ x s = 0) ↔ L (HXP6DUALHAux.ofFun K d x) = 0 := by
      constructor
      · intro h
        apply Subtype.ext
        funext s
        rw [← hΦ]
        exact h s.1 s.2
      · intro h s hs
        rw [hΦ x ⟨s, hs⟩, h]
        rfl
    have hdown := (F16.cpf_isComplex cs χ).2
    change (∀ s ∈ F1.faces K d, Φ x s = 0) ↔
      ∃ ψ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces K d, x s = P6C61W.cob ψ s
    rw [hzero, ← LinearMap.mem_ker, hker]
    constructor
    · rintro ⟨θ, hθ⟩
      refine ⟨P6DUALH.coch K (d - 1) θ, fun s hs => ?_⟩
      have h1 := HXP6DUALHAux.coch_cobd (m := d) hdown (by ring) θ ⟨s, hs⟩
      rw [hθ, HXP6DUALHAux.coch_ofFun x ⟨s, hs⟩] at h1
      exact h1
    · rintro ⟨ψ, hψ⟩
      refine ⟨HXP6DUALHAux.ofFun K (d - 1) ψ, ?_⟩
      apply HXP6DUALHAux.cochain_ext
      intro s
      rw [HXP6DUALHAux.coch_cobd (m := d) hdown (by ring), HXP6DUALHAux.coch_ofFun, hψ s.1 s.2]
      unfold P6THAW.cob P6C61W.cob
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨hs, hcard⟩ := F1.Glue.mem_faces_iff.mp s.2
      have hmem : s.1.erase v ∈ F1.faces K (d - 1) := by
        refine F1.Glue.mem_faces_iff.mpr ⟨hdown _ hs _ (Finset.erase_subset _ _), ?_⟩
        have := Finset.card_erase_add_one hv
        omega
      rw [HXP6DUALHAux.coch_ofFun ψ ⟨s.1.erase v, hmem⟩]
  · intro u x x' hx s hs
    let f := act cs u ∘ Fx χ Refl.SR
    let r := Fx χ Refl.SR ∘ act cs u⁻¹
    have aR : HXP6DUALHAux.FaceAut K f r := HXP6DUALHAux.uR_aut hirr u Refl.SR
    have aS : HXP6DUALHAux.FaceAut K (act cs u ∘ Fx χ Refl.S) (Fx χ Refl.S ∘ act cs u⁻¹) :=
      HXP6DUALHAux.uR_aut hirr u Refl.S
    have hcochain : (P6DUALH.push K r d).dualMap (HXP6DUALHAux.ofFun K d x) =
        HXP6DUALHAux.ofFun K d x' := by
      apply HXP6DUALHAux.cochain_ext
      intro t
      obtain ⟨t', rfl⟩ : ∃ t', t = HXP6DUALHAux.img aR t' :=
        ⟨HXP6DUALHAux.img aR.symm t, (HXP6DUALHAux.img_img aR t).symm⟩
      have hback : HXP6DUALHAux.img aR.symm (HXP6DUALHAux.img aR t') = t' :=
        HXP6DUALHAux.img_img aR.symm t'
      have hleft (v : CPFVtx B) (hv : v ∈ t'.val) : r (f v) = v := by
        change Fx χ Refl.SR (act cs u⁻¹ (act cs u (Fx χ Refl.SR v))) = v
        rw [F18.OptApi.act_inv_act]
        exact (F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)).2.2 _
          (F16.cpf_face_subset_verts cs χ _ (F1.Glue.mem_faces_iff.mp t'.property).1 hv)
      have hsign : P6THAW.vsign r (HXP6DUALHAux.img aR t').val = P6THAW.vsign f t'.val :=
        inverseSign f r t'.val hleft
      have hx1 : x' (HXP6DUALHAux.img aR t').val = P6THAW.vsign f t'.val * x t'.val :=
        hx t'.val t'.property
      rw [HXP6DUALHAux.coch_ofFun, HXP6DUALHAux.coch_of_mem, hx1]
      change HXP6DUALHAux.ofFun K d x (P6DUALH.push K r d (Pi.single (HXP6DUALHAux.img aR t') 1)) = _
      rw [HXP6DUALHAux.push_single aR.symm, map_smul, smul_eq_mul, hsign, hback,
        ← HXP6DUALHAux.coch_of_mem, HXP6DUALHAux.coch_ofFun]
    have h := hequiv u (HXP6DUALHAux.ofFun K d x)
    rw [(actions hirr χ d u).1, (actions hirr χ d u).2] at h
    have h' : P6DUALH.push K (act cs u ∘ Fx χ Refl.S) d (L (HXP6DUALHAux.ofFun K d x)).val =
        c • (L (HXP6DUALHAux.ofFun K d x')).val := by
      rw [← hcochain]
      exact h
    have h1 := congrFun h' (HXP6DUALHAux.img aS ⟨s, hs⟩)
    rw [HXP6DUALHAux.push_apply_img aS, Pi.smul_apply, smul_eq_mul, ← hΦ, ← hΦ] at h1
    change P6C61W.vsign (act cs u ∘ Fx χ Refl.S) s * Φ x s =
      c * Φ x' (s.image (act cs u ∘ Fx χ Refl.S)) at h1
    change Φ x' (s.image (act cs u ∘ Fx χ Refl.S)) =
      c * (P6C61W.vsign (act cs u ∘ Fx χ Refl.S) s * Φ x s)
    rw [h1, ← mul_assoc, hc, one_mul]

end Duality

/-! ### The character identity, the Euler characteristics and the sphere numbers -/

section Character

open Finset F18 LTJ LCTRO Matrix
open scoped Matrix

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private sign_square trace_on_cycles vertexEmbedding faceIndex extendOnFaces extendOnFaces_at
  transpose_cob icoef_on_vertices permutationOnFaces gC_on_face face_image vsign_on_vertices
  trace_induced from Library.Steps.P6c61w

/-- The character identity: `tr(uS | H) = (-1)^n tr(uSR | H)` on `H = H~_(n-1)(CPF(W); ℚ)`, every type of rank at least 2. -/
theorem character (Q : CoxFactor) (hRank : 2 ≤ Fintype.card Q.B) (u : Q.G)
    (gS gR : Equiv.Perm (Vt Q))
    (hgS : ∀ v, (gS v : CPFVtx Q.B) = Tmap Q.chi Refl.S u v)
    (hgR : ∀ v, (gR v : CPFVtx Q.B) = Tmap Q.chi Refl.SR u v)
    (φS φR : (k : ℕ) → LCTRO.H (Vt Q) (Xc Q) k →ₗ[ℚ] LCTRO.H (Vt Q) (Xc Q) k)
    (hφS : LTJ.Induced Q gS φS) (hφR : LTJ.Induced Q gR φR) :
    LinearMap.trace ℚ _ (φS (Fintype.card Q.B)) =
      LTJ.sg (Fintype.card Q.B : ℤ) * LinearMap.trace ℚ _ (φR (Fintype.card Q.B)) := by
  classical
  obtain ⟨Φ, hcycles, hkernel, hEquiv⟩ := dualityAt Q.cs Q.irr Q.chi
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

theorem rankOne_euler (Q : CoxFactor) (hRank : Fintype.card Q.B = 1) (u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) =
      (-1 : ℤ) ^ Fintype.card Q.B * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) := by
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hRank
  have euler_points (F : Refl) :
      LCTRE.rchi (Kfw Q.cs Q.chi F u) =
        (((verts (cpf Q.cs Q.chi)).filter (fun v => Tmap Q.chi F u v = v)).card : ℤ) - 1 := by
    have singleton_atoms : ∀ a ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F u), a.card = 1 := by
      intro a ha
      obtain ⟨hface, hnonempty, _⟩ := atoms_spec _ _ a ha
      have hle := HXP6A1Aux.face_card Q.cs Q.chi i Q.irr hi hface
      have hpos := hnonempty.card_pos
      omega
    have no_edge (A : Finset _) (hA : A ∈ Kfw Q.cs Q.chi F u) : A.card ≠ 2 := by
      have hle := (P6A1.unitProof_P6A1 Q hRank F u).1 A hA
      omega
    rw [HXP6A1Aux.rchi_of_no_edge _ (Kfw_isComplex Q.cs Q.chi F u) no_edge,
      HXP6A1Aux.card_verts_Kfw, HXP6A1Aux.card_atoms_of_singletons _ _ singleton_atoms]
  rw [euler_points Refl.S, euler_points Refl.SR, hRank]
  cases hc : Q.chi.colour i
  · rw [HXP6A1Aux.rootfix Q.cs Q.chi i hi u (HXP6A1Aux.caseS_white Q.cs Q.chi i hi hc u),
      HXP6A1Aux.rootswap Q.cs Q.chi i hi (HXP6A1Aux.caseSR_white Q.cs Q.chi i hi hc u)]
    norm_num
  · rw [HXP6A1Aux.rootswap Q.cs Q.chi i hi (HXP6A1Aux.caseS_black Q.cs Q.chi i hi hc u),
      HXP6A1Aux.rootfix Q.cs Q.chi i hi u (HXP6A1Aux.caseSR_black Q.cs Q.chi i hi Q.irr hc u)]
    norm_num

/-- The first display of Theorem B in every rank. -/
theorem euler_symmetry (Q : CoxFactor) (u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) =
      (-1 : ℤ) ^ Fintype.card Q.B * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) := by
  by_cases hOne : Fintype.card Q.B = 1
  · exact rankOne_euler Q hOne u
  have hPos : 0 < Fintype.card Q.B := Fintype.card_pos_iff.mpr Q.irr.1
  have hRank : 2 ≤ Fintype.card Q.B := by omega
  obtain ⟨⟨gS, hgS⟩, hS⟩ := P6TR2.unitProof_P6TR2 Q Refl.S u hRank
  obtain ⟨⟨gR, hgR⟩, hR⟩ := P6TR2.unitProof_P6TR2 Q Refl.SR u hRank
  obtain ⟨⟨φS, hφS⟩, hTS⟩ := hS gS hgS
  obtain ⟨⟨φR, hφR⟩, hTR⟩ := hR gR hgR
  have h := character Q hRank u gS gR hgS hgR φS φR hφS hφR
  have hq : ((LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) : ℤ) : ℚ) =
      (-1 : ℚ) ^ Fintype.card Q.B * ((LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) : ℤ) : ℚ) := by
    rw [hTS φS hφS, hTR φR hφR, h, HXLTJAux.negpow_eq_sg]
    ring
  exact_mod_cast hq

/-- `N_F(u) = |χ̃(K(F, u))|`: a shelling exists, its number of homology facets is the rank of the top homology. -/
theorem sphereNumber_eq (Q : CoxFactor) (F : Refl) (u : Q.G) :
    P6THMB.sphereNumber Q F u = (LCTRE.rchi (Kfw Q.cs Q.chi F u)).natAbs := by
  obtain ⟨⟨N, Fc, hsh⟩, hrank⟩ := SPHK.unitProof_SPHK Q.B Q.G Q.M Q.cs Q.irr Q.chi F u
  obtain ⟨hinj, hcard, hgen, hshel⟩ := HXLTJAux.tre_hyps _ N Fc hsh
  have hTRE := LCTRE.unitProof_TRE (AtomOf (CPFVtx Q.B)) N (fun k : Fin N => Fc k)
    (Kfw Q.cs Q.chi F u) (F1.dim (Kfw Q.cs Q.chi F u)) hsh.1 hinj hcard hgen hshel
  have hN : P6THMB.sphereNumber Q F u = LCTRE.Nsph (fun k : Fin N => Fc k) := hrank N Fc hsh
  rw [hN, hTRE, Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_natCast]

theorem sphere_symmetry (Q : CoxFactor) (u : Q.G) :
    P6THMB.sphereNumber Q Refl.S u = P6THMB.sphereNumber Q Refl.SR u := by
  rw [sphereNumber_eq, sphereNumber_eq, euler_symmetry, Int.natAbs_mul, Int.natAbs_pow]
  simp

theorem signed_symmetry (Q : CoxFactor) (u : Q.G) :
    SG3N.NF Q Refl.S u = SG3N.NF Q Refl.SR u := by
  have sphere_sq (F : Refl) :
      SG3N.NF Q F u ^ 2 = ((LCTRE.rchi (Kfw Q.cs Q.chi F u) : ℤ) : ℚ) ^ 2 := by
    rw [SG3N.NF, mul_pow, pow_two (LTJ.sg _), HXLTJAux.sg_sq, one_mul]
  have hq : ((LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) : ℤ) : ℚ) =
      (-1 : ℚ) ^ Fintype.card Q.B * ((LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) : ℤ) : ℚ) := by
    exact_mod_cast euler_symmetry Q u
  have parity_sq : ((-1 : ℚ) ^ Fintype.card Q.B) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  apply (pow_left_inj₀ (SG3N.unitProof_SG3N.2 Q Refl.S u)
    (SG3N.unitProof_SG3N.2 Q Refl.SR u) two_ne_zero).mp
  rw [sphere_sq Refl.S, sphere_sq Refl.SR, hq, mul_pow, parity_sq, one_mul]

end Character

end HXP6THMBAux

theorem P6THMB.unitProof_P6THMB : P6THMB.UNIT_P6THMB := by
  intro Q u
  exact ⟨HXP6THMBAux.euler_symmetry Q u, HXP6THMBAux.sphere_symmetry Q u,
    HXP6THMBAux.signed_symmetry Q u⟩
