/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6thaout
public import Library.Steps.P6l43w

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6QPHI

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The top cochain `φ` as a function on finite vertex sets: its value on the dual basis at a top face, `0` elsewhere. -/
noncomputable def val (χ : Bicolouring cs) [Finite W] (d : ℤ) (φ : F1.Cochains (cpf cs χ) d)
    (s : Finset (CPFVtx B)) : ℤ :=
  if h : s ∈ F1.faces (cpf cs χ) d then φ (Pi.single ⟨s, h⟩ 1) else 0

/-- `Uh` is the action of the vertex map `g` on homology: `(g z)(g t) = sign * z(t)`. -/
def ActsH [Finite W] (χ : Bicolouring cs) (d : ℤ) (g : CPFVtx B → CPFVtx B)
    (Uh : F1.homology (cpf cs χ) d →ₗ[ℤ] F1.homology (cpf cs χ) d) : Prop :=
  ∀ z : LinearMap.ker (F1.bd (cpf cs χ) d (d - 1)), ∃ z' : LinearMap.ker (F1.bd (cpf cs χ) d (d - 1)),
    (∀ t t' : F1.faces (cpf cs χ) d, t'.1 = t.1.image g → z'.1 t' = P6L43B.vsign g t.1 * z.1 t) ∧
    Uh (Submodule.Quotient.mk z) = Submodule.Quotient.mk z'

/-- `Uc` is the action `g . φ = φ ∘ g^(-1)` of the vertex map `g` on cohomology: `(g φ)(g t) = sign * φ(t)`. -/
def ActsC [Finite W] (χ : Bicolouring cs) (d : ℤ) (g : CPFVtx B → CPFVtx B)
    (Uc : F1.cohomology (cpf cs χ) d →ₗ[ℤ] F1.cohomology (cpf cs χ) d) : Prop :=
  ∀ φ : LinearMap.ker (F1.cobd (cpf cs χ) d (d + 1)), ∃ φ' : LinearMap.ker (F1.cobd (cpf cs χ) d (d + 1)),
    (∀ t ∈ F1.faces (cpf cs χ) d, val χ d φ'.1 (t.image g) = P6L43B.vsign g t * val χ d φ.1 t) ∧
    Uc (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ'

/-- the link map induces an isomorphism `Phi : H^(n-1) -> H_(n-1)` of abelian groups, with
`Phi [φ] = [Σ φ(o[D,z]) LK(D,z)]`; every `u ∈ W`, `uS`, `uSR` permutes the top faces and acts on both groups;
`u Phi = Phi u` and `(uS) Phi = (-1)^n Phi (uSR)`. -/
def UNIT_P6QPHI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ),
      P6V.IsTopCycle χ o → (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      ∃ Φ : F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ]
          F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        -- Φ is the map induced by the link map
        (∀ φ : LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)),
          ∃ z : LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)),
            (∀ t : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
              z.1 t = P6THAW.Phi χ o (val χ ((Fintype.card B : ℤ) - 1) φ.1) t.1) ∧
            Φ (Submodule.Quotient.mk φ) = Submodule.Quotient.mk z) ∧
        -- u Φ = Φ u
        (∀ u : W,
          Set.BijOn (Finset.image (act cs u)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
            ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) ∧
          ∃ Uc Uh, ActsC χ ((Fintype.card B : ℤ) - 1) (act cs u) Uc ∧
            ActsH χ ((Fintype.card B : ℤ) - 1) (act cs u) Uh ∧ ∀ x, Uh (Φ x) = Φ (Uc x)) ∧
        -- (uS) Φ = (-1)^n Φ (uSR)
        (∀ u : W,
          (Set.BijOn (Finset.image (act cs u ∘ Fx χ F16.Refl.SR)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
              ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) ∧
            Set.BijOn (Finset.image (act cs u ∘ Fx χ F16.Refl.S)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
              ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))) ∧
          ∃ Ac Bh, ActsC χ ((Fintype.card B : ℤ) - 1) (act cs u ∘ Fx χ F16.Refl.SR) Ac ∧
            ActsH χ ((Fintype.card B : ℤ) - 1) (act cs u ∘ Fx χ F16.Refl.S) Bh ∧
            ∀ x, Bh (Φ x) = (-1 : ℤ) ^ Fintype.card B • Φ (Ac x))

end P6QPHI

namespace HXP6QPHIAux

open F1 F16 P6V Classical P6QPHI

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem cfacet_card (C : Finset (B →₀ ℝ)) (z : W) : (cfacet χ C z).card = C.card :=
  Finset.card_image_of_injective _ fun _ _ h => congrArg CPFVtx.root h

theorem cluster_iff {C : Finset (B →₀ ℝ)} : C ∈ clusters χ ↔ C ∈ gammaC χ ∧ C.card = Fintype.card B := by
  change (C ∈ F1.facets (gammaC χ)) ↔ _
  constructor
  · intro hC
    exact ⟨(F1.Glue.mem_facets_iff.mp hC).1, HXP6S3Aux.card_of_mem_clusters hC⟩
  · rintro ⟨hC, hc⟩
    apply F1.Glue.mem_facets_iff.mpr
    refine ⟨hC, fun D hD hsub => ?_⟩
    exact Finset.eq_of_subset_of_card_le hsub (hc ▸ (F60.gamma_pure cs χ D hD).1)

theorem cpf_iff {s : Finset (CPFVtx B)} : s ∈ cpf cs χ ↔ ∃ C ∈ gammaC χ, ∃ z : W, cfacet χ C z = s := by
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨C, hC, w, hw⟩
    refine ⟨C, hC, w * (χ.prod false)⁻¹, ?_⟩
    ext v
    simpa [cfacet, Finset.mem_image, vtx, lpt, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply] using (hw v).symm
  · rintro ⟨C, hC, z, rfl⟩
    refine ⟨C, hC, z * χ.prod false, fun v => ?_⟩
    simp [cfacet, Finset.mem_image, vtx, lpt, F16.Glue.geometricRepresentation_mul_apply]

theorem cfacet_mem_top {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (z : W) :
    cfacet χ C z ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := by
  rw [F1.Glue.mem_faces_iff, cfacet_card, (cluster_iff.mp hC).2]
  exact ⟨cpf_iff.mpr ⟨C, (cluster_iff.mp hC).1, z, rfl⟩, by omega⟩

theorem no_higher : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp hs
  obtain ⟨C, hC, z, rfl⟩ := cpf_iff.mp hs
  rw [cfacet_card] at hc
  have := (F60.gamma_pure cs χ C hC).1
  omega

theorem lower_face {t : Finset (CPFVtx B)} (ht : t ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
    {v : CPFVtx B} (hv : v ∈ t) : t.erase v ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1 - 1) := by
  obtain ⟨ht, hc⟩ := F1.Glue.mem_faces_iff.mp ht
  obtain ⟨C, hC, z, rfl⟩ := cpf_iff.mp ht
  refine F1.Glue.mem_faces_iff.mpr ⟨?_, ?_⟩
  · refine cpf_iff.mpr ⟨C.erase v.root, ?_, z, ?_⟩
    · exact ((F16.CpfApi.mem_gammaC_iff χ _).mpr
        ⟨(Finset.erase_subset _ _).trans ((F16.CpfApi.mem_gammaC_iff χ C).mp hC).1,
          fun a ha b hb hab => ((F16.CpfApi.mem_gammaC_iff χ C).mp hC).2 a (Finset.mem_of_mem_erase ha) b
            (Finset.mem_of_mem_erase hb) hab⟩)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      change (C.erase a).image (vtx χ z) = (C.image (vtx χ z)).erase (vtx χ z a)
      exact Finset.image_erase (fun _ _ h => congrArg CPFVtx.root h) C a
  · rw [Finset.card_erase_of_mem hv]
    have := Finset.card_pos.mpr ⟨v, hv⟩
    omega

/-! ### The vertex maps permute the top faces -/

theorem fx_aut (hirr : IsIrreducible M) (F : F16.Refl) :
    F18.IsSimpAut (cpf cs χ) (Fx χ F) ∧ ∀ v ∈ F16.verts (cpf cs χ), Fx χ F (Fx χ F v) = v := by
  cases F
  · have h := F44.JvS.jvS_amb cs hirr χ
    exact ⟨h.1, h.2.2⟩
  · have h := F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)
    exact ⟨h.1, h.2.2⟩

/-- A vertex map which is one to one on the faces and sends top faces to top faces. -/
def Good (χ : Bicolouring cs) (g : CPFVtx B → CPFVtx B) : Prop :=
  (∀ s ∈ cpf cs χ, Set.InjOn g s) ∧
  (∀ s ∈ cpf cs χ, ∀ s' ∈ cpf cs χ, s.image g = s'.image g → s = s') ∧
  ∀ t ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
    t.image g ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)

theorem good_fx (hirr : IsIrreducible M) (F : F16.Refl) : Good χ (Fx χ F) := by
  have inj : ∀ s ∈ cpf cs χ, Set.InjOn (Fx χ F) s := fun s hs =>
    (fx_aut hirr F (χ := χ)).1.1.injOn.mono (F16.cpf_face_subset_verts cs χ s hs)
  have inv : ∀ s ∈ cpf cs χ, (s.image (Fx χ F)).image (Fx χ F) = s := by
    intro s hs
    rw [Finset.image_image]
    calc
      _ = s.image id := Finset.image_congr fun v hv =>
        (fx_aut hirr F (χ := χ)).2 v (F16.cpf_face_subset_verts cs χ s hs hv)
      _ = _ := Finset.image_id
  refine ⟨inj, fun s hs s' hs' h => ?_, fun t ht => ?_⟩
  · rw [← inv s hs, ← inv s' hs', h]
  · obtain ⟨ht, hc⟩ := F1.Glue.mem_faces_iff.mp ht
    refine F1.Glue.mem_faces_iff.mpr ⟨((fx_aut hirr F (χ := χ)).1.2 t
      (F16.cpf_face_subset_verts cs χ t ht)).mp ht, ?_⟩
    rwa [Finset.card_image_of_injOn (inj t ht)]

theorem act_injective (u : W) : Function.Injective (act cs u) :=
  (show Function.LeftInverse (act cs u⁻¹) (act cs u) from F18.OptApi.act_inv_act cs u).injective

theorem act_face (u : W) {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) : s.image (act cs u) ∈ cpf cs χ := by
  obtain ⟨C, hC, z, rfl⟩ := cpf_iff.mp hs
  refine cpf_iff.mpr ⟨C, hC, u * z, ?_⟩
  have h : ∀ a : B →₀ ℝ, act cs u (vtx χ z a) = vtx χ (u * z) a := fun a => by
    simp [act, vtx, F16.Glue.geometricRepresentation_mul_apply]
  simp [cfacet, Finset.image_image, Function.comp_def, h]

theorem good_act (u : W) : Good χ (act cs u) := by
  refine ⟨fun s _ => (act_injective u).injOn, fun s _ s' _ h => Finset.image_injective (act_injective u) h,
    fun t ht => ?_⟩
  obtain ⟨ht, hc⟩ := F1.Glue.mem_faces_iff.mp ht
  refine F1.Glue.mem_faces_iff.mpr ⟨act_face u ht, ?_⟩
  rwa [Finset.card_image_of_injective _ (act_injective u)]

theorem good_comp (u : W) {f : CPFVtx B → CPFVtx B} (hf : Good χ f) (hface : ∀ s ∈ cpf cs χ, s.image f ∈ cpf cs χ) :
    Good χ (act cs u ∘ f) := by
  refine ⟨fun s hs a ha b hb h => hf.1 s hs ha hb (act_injective u h), fun s hs s' hs' h => ?_, fun t ht => ?_⟩
  · rw [← Finset.image_image, ← Finset.image_image] at h
    exact hf.2.1 s hs s' hs' (Finset.image_injective (act_injective u) h)
  · rw [← Finset.image_image]
    exact (good_act u).2.2 _ (hf.2.2 t ht)

theorem good_refl (hirr : IsIrreducible M) (u : W) (F : F16.Refl) : Good χ (act cs u ∘ Fx χ F) :=
  good_comp u (good_fx hirr F) fun s hs => ((fx_aut hirr F (χ := χ)).1.2 s
    (F16.cpf_face_subset_verts cs χ s hs)).mp hs

/-! ### The actions on chains -/

section Action

variable {g : CPFVtx B → CPFVtx B} (hg : Good χ g)

noncomputable def faceMap (t : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
  ⟨t.1.image g, hg.2.2 t.1 t.2⟩

noncomputable def faceEquiv :
    F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
  Equiv.ofBijective (faceMap hg) (Finite.injective_iff_bijective.mp fun a b h =>
    Subtype.ext (hg.2.1 a.1 (F1.Glue.mem_faces_iff.mp a.2).1 b.1 (F1.Glue.mem_faces_iff.mp b.2).1
      (congrArg Subtype.val h)))

theorem bij_top (hg : Good χ g) : Set.BijOn (Finset.image g) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
    ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) := by
  refine ⟨fun t ht => hg.2.2 t ht, fun a ha b hb h => ?_, fun t ht => ?_⟩
  · exact hg.2.1 a (F1.Glue.mem_faces_iff.mp ha).1 b (F1.Glue.mem_faces_iff.mp hb).1 h
  · obtain ⟨s, hs⟩ := (faceEquiv hg).surjective ⟨t, ht⟩
    exact ⟨s.1, s.2, congrArg Subtype.val hs⟩

theorem vsign_sq (g : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) :
    P6L43B.vsign g s * P6L43B.vsign g s = 1 := by
  unfold P6L43B.vsign
  rw [← mul_pow]
  norm_num

/-- `(g c)(g t) = sign * c(t)`. -/
noncomputable def push : F1.Chains (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ]
    F1.Chains (cpf cs χ) ((Fintype.card B : ℤ) - 1) where
  toFun c t := P6L43B.vsign g ((faceEquiv hg).symm t).1 * c ((faceEquiv hg).symm t)
  invFun c t := P6L43B.vsign g t.1 * c (faceEquiv hg t)
  map_add' a b := funext fun t => by simp [mul_add]
  map_smul' r a := funext fun t => by simp [mul_left_comm]
  left_inv c := funext fun t => by
    simp only [Equiv.symm_apply_apply]
    rw [← mul_assoc, vsign_sq, one_mul]
  right_inv c := funext fun t => by
    simp only [Equiv.apply_symm_apply]
    rw [← mul_assoc, vsign_sq, one_mul]

theorem push_apply (c : F1.Chains (cpf cs χ) ((Fintype.card B : ℤ) - 1))
    (t t' : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) (h : t'.1 = t.1.image g) :
    push hg c t' = P6L43B.vsign g t.1 * c t := by
  have ht : (faceEquiv hg).symm t' = t := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext h
  change P6L43B.vsign g ((faceEquiv hg).symm t').1 * c ((faceEquiv hg).symm t') = _
  rw [ht]

theorem push_symm_single (t : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    (push hg).symm (Pi.single (faceEquiv hg t) 1) = P6L43B.vsign g t.1 • Pi.single t 1 := by
  funext s
  change P6L43B.vsign g s.1 * (Pi.single (faceEquiv hg t) (1 : ℤ) : _ → ℤ) (faceEquiv hg s) =
    P6L43B.vsign g t.1 * (Pi.single t (1 : ℤ) : _ → ℤ) s
  by_cases h : s = t
  · subst h; simp
  · have h' : faceEquiv hg s ≠ faceEquiv hg t := fun e => h ((faceEquiv hg).injective e)
    simp [h, h']

theorem val_push (φ : F1.Cochains (cpf cs χ) ((Fintype.card B : ℤ) - 1)) {t : Finset (CPFVtx B)}
    (ht : t ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    val χ ((Fintype.card B : ℤ) - 1) (φ.comp (push hg).symm.toLinearMap) (t.image g) =
      P6L43B.vsign g t * val χ ((Fintype.card B : ℤ) - 1) φ t := by
  have h1 := push_symm_single hg ⟨t, ht⟩
  unfold val
  rw [dif_pos (hg.2.2 t ht), dif_pos ht]
  change φ ((push hg).symm (Pi.single (faceEquiv hg ⟨t, ht⟩) 1)) = _
  rw [h1, map_smul, smul_eq_mul]

end Action

/-! ### The link map on cochains -/

variable (χ) in
/-- The link map from top cochains to top chains. -/
noncomputable def L (o : Finset (B →₀ ℝ) → ℤ) : F1.Cochains (cpf cs χ) ((Fintype.card B : ℤ) - 1) →ₗ[ℤ]
    F1.Chains (cpf cs χ) ((Fintype.card B : ℤ) - 1) where
  toFun φ t := P6THAW.Phi χ o (val χ ((Fintype.card B : ℤ) - 1) φ) t.1
  map_add' φ ψ := funext fun t => by
    have hv : ∀ s, val χ ((Fintype.card B : ℤ) - 1) (φ + ψ) s =
        val χ ((Fintype.card B : ℤ) - 1) φ s + val χ ((Fintype.card B : ℤ) - 1) ψ s := by
      intro s
      unfold val
      split <;> simp
    simp only [Pi.add_apply, P6THAW.Phi, hv, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r φ := funext fun t => by
    have hv : ∀ s, val χ ((Fintype.card B : ℤ) - 1) (r • φ) s = r * val χ ((Fintype.card B : ℤ) - 1) φ s := by
      intro s
      unfold val
      split <;> simp
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, P6THAW.Phi, hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun z _ => ?_
    ring

theorem Phi_congr (o : Finset (B →₀ ℝ) → ℤ) (φ ψ : Finset (CPFVtx B) → ℤ)
    (h : ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = ψ s) (s : Finset (CPFVtx B)) :
    P6THAW.Phi χ o φ s = P6THAW.Phi χ o ψ s := by
  unfold P6THAW.Phi
  refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => ?_
  rw [h _ (cfacet_mem_top hD z)]

/-- Every function on the top faces is the value function of a cochain. -/
theorem exists_cochain (d : ℤ) (f : Finset (CPFVtx B) → ℤ) :
    ∃ φ : F1.Cochains (cpf cs χ) d, ∀ s ∈ F1.faces (cpf cs χ) d, val χ d φ s = f s := by
  refine ⟨∑ t : F1.faces (cpf cs χ) d, f t.1 • LinearMap.proj t, fun s hs => ?_⟩
  unfold val
  rw [dif_pos hs, LinearMap.sum_apply]
  rw [Finset.sum_eq_single (⟨s, hs⟩ : F1.faces (cpf cs χ) d)]
  · simp
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem cochain_ext (d : ℤ) (φ ψ : F1.Cochains (cpf cs χ) d)
    (h : ∀ s ∈ F1.faces (cpf cs χ) d, val χ d φ s = val χ d ψ s) : φ = ψ := by
  refine LinearMap.pi_ext' fun t => LinearMap.ext_ring ?_
  have := h t.1 t.2
  unfold val at this
  rw [dif_pos t.2, dif_pos t.2] at this
  simpa using this

theorem cobd_val (ψ : F1.Cochains (cpf cs χ) ((Fintype.card B : ℤ) - 1 - 1)) {t : Finset (CPFVtx B)}
    (ht : t ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    val χ ((Fintype.card B : ℤ) - 1) (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1 - 1) ((Fintype.card B : ℤ) - 1) ψ) t
      = P6THAW.cob (val χ ((Fintype.card B : ℤ) - 1 - 1) ψ) t := by
  have key : F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) (Pi.single ⟨t, ht⟩ 1)
      = ∑ v ∈ t.attach, F1.sign t v.1 • Pi.single (⟨t.erase v.1, lower_face ht v.2⟩ :
          F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1 - 1)) 1 := by
    funext r
    have h1 : F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) (Pi.single ⟨t, ht⟩ 1) r
        = ∑ v ∈ t, if t.erase v = r.1 then F1.sign t v else 0 := by
      change (F1.bdMatrix _ _ _).mulVec (Pi.single _ 1) r = _
      rw [Matrix.mulVec_single_one]
      rfl
    rw [h1, Finset.sum_apply, ← Finset.sum_attach t]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : t.erase v.1 = r.1
    · have h' : r = ⟨t.erase v.1, lower_face ht v.2⟩ := Subtype.ext h.symm
      subst h'
      simp
    · have h' : r ≠ ⟨t.erase v.1, lower_face ht v.2⟩ := fun e => h (congrArg Subtype.val e).symm
      simp [h, h']
  unfold val P6THAW.cob
  rw [dif_pos ht]
  change ψ (F1.bd (cpf cs χ) _ _ (Pi.single ⟨t, ht⟩ 1)) = _
  rw [key, map_sum, ← Finset.sum_attach t]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, smul_eq_mul]
  refine congrArg _ ?_
  change _ = val χ ((Fintype.card B : ℤ) - 1 - 1) ψ (t.erase v.1)
  unfold val
  rw [dif_pos (lower_face ht v.2)]

/-- The theorem. -/
theorem main (hirr : IsIrreducible M) (hcr : P6V.IsCryst M) (hn : 2 ≤ Fintype.card B)
    (o : Finset (B →₀ ℝ) → ℤ) (ho : P6V.IsTopCycle χ o) (hpm : ∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) :
    ∃ Φ : F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ]
        F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      (∀ φ : LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)),
        ∃ z : LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)),
          (∀ t : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
            z.1 t = P6THAW.Phi χ o (val χ ((Fintype.card B : ℤ) - 1) φ.1) t.1) ∧
          Φ (Submodule.Quotient.mk φ) = Submodule.Quotient.mk z) ∧
      (∀ u : W,
        Set.BijOn (Finset.image (act cs u)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
            ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) ∧
        ∃ Uc Uh, ActsC χ ((Fintype.card B : ℤ) - 1) (act cs u) Uc ∧
          ActsH χ ((Fintype.card B : ℤ) - 1) (act cs u) Uh ∧ ∀ x, Uh (Φ x) = Φ (Uc x)) ∧
      (∀ u : W,
        (Set.BijOn (Finset.image (act cs u ∘ Fx χ F16.Refl.SR)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
              ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) ∧
            Set.BijOn (Finset.image (act cs u ∘ Fx χ F16.Refl.S)) ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))
              ↑(F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1))) ∧
        ∃ Ac Bh, ActsC χ ((Fintype.card B : ℤ) - 1) (act cs u ∘ Fx χ F16.Refl.SR) Ac ∧
          ActsH χ ((Fintype.card B : ℤ) - 1) (act cs u ∘ Fx χ F16.Refl.S) Bh ∧
          ∀ x, Bh (Φ x) = (-1 : ℤ) ^ Fintype.card B • Φ (Ac x)) := by
  obtain ⟨hcyc, hker, honto, hequiv⟩ :=
    P6THAOUT.unitProof_P6THAOUT B W M cs hirr hcr hn χ o ho hpm
  obtain ⟨_, _, _, _, h3b, _⟩ := P6L43W.unitProof_P6L43W B W M cs hirr hcr hn χ o ho hpm
  have e2 : (Fintype.card B : ℤ) - 2 = (Fintype.card B : ℤ) - 1 - 1 := by ring
  rw [e2] at hcyc honto
  have hL : ∀ φ, L χ o φ ∈ LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)) :=
    fun φ => hcyc _
  -- the kernel of the link map is the coboundaries
  have hkerL : ∀ φ, L χ o φ = 0 ↔ φ ∈ LinearMap.range
      (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1 - 1) ((Fintype.card B : ℤ) - 1)) := by
    intro φ
    have h0 : L χ o φ = 0 ↔ ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        P6THAW.Phi χ o (val χ ((Fintype.card B : ℤ) - 1) φ) s = 0 :=
      ⟨fun h s hs => congrFun h ⟨s, hs⟩, fun h => funext fun t => h t.1 t.2⟩
    rw [h0, hker]
    constructor
    · rintro ⟨ψ, hψ⟩
      obtain ⟨ψ', hψ'⟩ := exists_cochain (χ := χ) ((Fintype.card B : ℤ) - 1 - 1) ψ
      refine ⟨ψ', cochain_ext _ _ _ fun s hs => ?_⟩
      rw [cobd_val ψ' hs, hψ s hs]
      unfold P6THAW.cob
      exact Finset.sum_congr rfl fun v hv => by rw [hψ' _ (lower_face hs hv)]
    · rintro ⟨ψ', rfl⟩
      exact ⟨val χ ((Fintype.card B : ℤ) - 1 - 1) ψ', fun s hs => cobd_val ψ' hs⟩
  -- the isomorphism
  have noB : LinearMap.range (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1) ((Fintype.card B : ℤ) - 1)) = ⊥ := by
    have : IsEmpty (F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1)) :=
      ⟨fun t => Finset.notMem_empty t.1 (no_higher (cs := cs) (χ := χ) ▸ t.2)⟩
    refine LinearMap.range_eq_bot.mpr (LinearMap.ext fun c => ?_)
    have : c = 0 := Subsingleton.elim _ _
    rw [this, map_zero, LinearMap.zero_apply]
  have allZ : ∀ φ : F1.Cochains (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ ∈ LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)) := by
    intro φ
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun c => ?_)
    have h : F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1) ((Fintype.card B : ℤ) - 1) c = 0 := by
      have hm := LinearMap.mem_range_self
        (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1 + 1) ((Fintype.card B : ℤ) - 1)) c
      rw [noB] at hm
      exact (Submodule.mem_bot ℤ).mp hm
    change φ (F1.bd (cpf cs χ) _ _ c) = 0
    rw [h, map_zero]
  let f : LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)) →ₗ[ℤ]
      F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
    (Submodule.mkQ _).comp (((L χ o).comp (Submodule.subtype _)).codRestrict _ fun φ => hL φ.1)
  have hf0 : ∀ φ, f φ = 0 ↔ L χ o φ.1 = 0 := by
    intro φ
    change Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, noB, Submodule.mem_bot]
    rfl
  have hfk : LinearMap.ker f = (LinearMap.range
      (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1 - 1) ((Fintype.card B : ℤ) - 1))).comap
      (LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1))).subtype := by
    ext φ
    rw [LinearMap.mem_ker, hf0, hkerL]
    rfl
  have honL : ∀ c ∈ LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)),
      ∃ φ, L χ o φ = c := by
    intro c hc
    let c' : Finset (CPFVtx B) → ℤ := fun s =>
      if h : s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) then c ⟨s, h⟩ else 0
    have hc' : (fun s : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => c' s.1) = c :=
      funext fun s => dif_pos s.2
    obtain ⟨φ0, hφ0⟩ := honto c' (by rw [hc']; exact hc)
    obtain ⟨φ, hφ⟩ := exists_cochain (χ := χ) ((Fintype.card B : ℤ) - 1) φ0
    refine ⟨φ, funext fun t => ?_⟩
    change P6THAW.Phi χ o (val χ _ φ) t.1 = c t
    rw [Phi_congr o _ φ0 hφ, ← hφ0 t.1 t.2]
    exact dif_pos t.2
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨φ, hφ⟩ := honL z.1 z.2
    refine ⟨⟨φ, allZ φ⟩, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
    exact congrArg _ (Subtype.ext hφ)
  let Φ : F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ]
      F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
    (Submodule.quotEquivOfEq _ _ hfk.symm).trans (f.quotKerEquivOfSurjective hfs)
  have hΦ : ∀ φ, Φ (Submodule.Quotient.mk φ) = f φ := fun φ => rfl
  -- the actions: every pair of vertex maps under which the link map is equivariant up to a sign
  have acts : ∀ (g1 g2 : CPFVtx B → CPFVtx B) (hg1 : Good χ g1) (hg2 : Good χ g2) (ε : ℤ), ε * ε = 1 →
      (∀ φ, push hg2 (L χ o φ) = ε • L χ o (φ.comp (push hg1).symm.toLinearMap)) →
      ∃ Uc Uh, ActsC χ ((Fintype.card B : ℤ) - 1) g1 Uc ∧ ActsH χ ((Fintype.card B : ℤ) - 1) g2 Uh ∧
        ∀ x, Uh (Φ x) = ε • Φ (Uc x) := by
    intro g1 g2 hg1 hg2 ε hε heq
    let Tc : LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)) →ₗ[ℤ]
        LinearMap.ker (F1.cobd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 + 1)) :=
      (((push hg1).symm.toLinearMap.dualMap).comp (Submodule.subtype _)).codRestrict _ fun φ => allZ _
    have hzero : ∀ φ, L χ o φ = 0 → L χ o (φ.comp (push hg1).symm.toLinearMap) = 0 := by
      intro φ h
      have h1 := heq φ
      rw [h, map_zero] at h1
      have h2 := congrArg (fun c => ε • c) h1
      simp only [smul_zero, smul_smul, hε, one_smul] at h2
      exact h2.symm
    have hTc : ∀ φ, L χ o φ.1 = 0 → L χ o (Tc φ).1 = 0 := fun φ h => hzero φ.1 h
    have hcyc2 : ∀ c ∈ LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)),
        push hg2 c ∈ LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)) := by
      intro c hc
      obtain ⟨φ, rfl⟩ := honL c hc
      rw [heq]
      exact Submodule.smul_mem _ _ (hL _)
    let Th : LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)) →ₗ[ℤ]
        LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)) :=
      (((push hg2).toLinearMap).comp (Submodule.subtype _)).codRestrict _ fun c => hcyc2 c.1 c.2
    let Uc : F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) →ₗ[ℤ]
        F1.cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
      Submodule.mapQ _ _ Tc (by
        intro φ hφ
        rw [← hfk] at hφ
        rw [Submodule.mem_comap, ← hfk, LinearMap.mem_ker, hf0]
        exact hTc φ ((hf0 φ).mp hφ))
    let Uh : F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) →ₗ[ℤ]
        F1.homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
      Submodule.mapQ _ _ Th (by
        intro c hc
        rw [Submodule.mem_comap, noB, Submodule.mem_bot] at hc
        have hc0 : c = 0 := Subtype.ext hc
        rw [hc0]
        exact Submodule.zero_mem _)
    refine ⟨Uc, Uh, ?_, ?_, ?_⟩
    · intro φ
      refine ⟨Tc φ, fun t ht => val_push hg1 φ.1 ht, rfl⟩
    · intro z
      exact ⟨Th z, fun t t' h => push_apply hg2 z.1 t t' h, rfl⟩
    · intro x
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h1 : Uc (Submodule.Quotient.mk φ) = Submodule.Quotient.mk (Tc φ) := rfl
      rw [h1, hΦ, hΦ]
      change Submodule.Quotient.mk (Th _) = ε • Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext (heq φ.1))
  refine ⟨Φ, fun φ => ?_, fun u => ?_, fun u => ?_⟩
  · exact ⟨⟨L χ o φ.1, hL _⟩, fun t => rfl, rfl⟩
  · have hg := good_act (χ := χ) u
    refine ⟨bij_top hg, ?_⟩
    have heq : ∀ φ, push hg (L χ o φ) = (1 : ℤ) • L χ o (φ.comp (push hg).symm.toLinearMap) := by
      intro φ
      rw [one_smul]
      funext t'
      obtain ⟨t, rfl⟩ := (faceEquiv hg).surjective t'
      rw [push_apply hg _ t (faceEquiv hg t) rfl]
      exact (h3b u (val χ _ φ) (val χ _ (φ.comp (push hg).symm.toLinearMap))
        (fun s hs => val_push hg φ hs) t.1 t.2).symm
    obtain ⟨Uc, Uh, h1, h2, h3⟩ := acts _ _ hg hg 1 (one_mul 1) heq
    exact ⟨Uc, Uh, h1, h2, fun x => by rw [h3, one_smul]⟩
  · have hR := good_refl (χ := χ) hirr u F16.Refl.SR
    have hS := good_refl (χ := χ) hirr u F16.Refl.S
    refine ⟨⟨bij_top hR, bij_top hS⟩, ?_⟩
    have hε : (-1 : ℤ) ^ Fintype.card B * (-1) ^ Fintype.card B = 1 := by
      rw [← mul_pow]; norm_num
    have heq : ∀ φ, push hS (L χ o φ) =
        (-1 : ℤ) ^ Fintype.card B • L χ o (φ.comp (push hR).symm.toLinearMap) := by
      intro φ
      funext t'
      obtain ⟨t, rfl⟩ := (faceEquiv hS).surjective t'
      rw [push_apply hS _ t (faceEquiv hS t) rfl]
      have h := hequiv u (val χ _ φ) (val χ _ (φ.comp (push hR).symm.toLinearMap))
        (fun s hs => val_push hR φ hs) t.1 t.2
      change P6L43B.vsign _ t.1 * P6THAW.Phi χ o (val χ _ φ) t.1 =
        (-1 : ℤ) ^ Fintype.card B * P6THAW.Phi χ o (val χ _ (φ.comp (push hR).symm.toLinearMap))
          (t.1.image (act cs u ∘ Fx χ F16.Refl.S))
      rw [h, ← mul_assoc, hε, one_mul]
      rfl
    exact acts _ _ hR hS _ hε heq

end HXP6QPHIAux

theorem P6QPHI.unitProof_P6QPHI : P6QPHI.UNIT_P6QPHI := by
  intro B W _ _ M _ _ cs hirr hcr hn χ o ho hpm
  exact HXP6QPHIAux.main hirr hcr hn o ho hpm
