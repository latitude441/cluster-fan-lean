/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs
public import Library.Base072.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_dimAux

variable {Q Q' : CoxFactor} {δ : Equiv.Perm Q.B}
    {orb : Q'.B → Finset Q.B} {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)}
    {ψ : Q'.G →* Q.G}

theorem diagram_form (hδ : IsColDiag Q δ) (i : Q.B) (y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot (δ i)) (dV δ y) =
      F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) y := by
  change F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot (δ i))
      (Finsupp.lmapDomain ℝ ℝ δ y) = _
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single j x =>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    simp only [F16.simpleRoot, F16.Glue.geometricForm_single_single, hδ.1]

theorem pulled_form (hF : IsFold Q δ Q' orb Lm ψ) (b : Q'.B) (z : Q'.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (Lm (F16.simpleRoot b)) (Lm z) =
      F16.CoxeterMatrix.geometricForm Q'.M (F16.simpleRoot b) z *
        F16.CoxeterMatrix.geometricForm Q.M (Lm (F16.simpleRoot b)) (Lm (F16.simpleRoot b)) := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs (ψ (Q'.cs.simple b))
    (Lm (F16.simpleRoot b)) (Lm z)
  change F16.CoxeterMatrix.geometricForm Q.M (sig Q (ψ (Q'.cs.simple b)) (Lm (F16.simpleRoot b)))
    (sig Q (ψ (Q'.cs.simple b)) (Lm z)) = _ at h
  rw [← hF.equivar, ← hF.equivar] at h
  unfold sig at h
  rw [F16.Glue.geometricRepresentation_simple_simpleRoot,
    F16.Glue.geometricRepresentation_simple_apply] at h
  simp only [map_neg, map_sub, map_smul, LinearMap.neg_apply, smul_eq_mul] at h
  linarith

theorem flat_iff (hδ : IsColDiag Q δ) (hF : IsFold Q δ Q' orb Lm ψ)
    (J : Finset Q.B) (hJ : J.image δ = J) (z : Q'.B →₀ ℝ) :
    (∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Lm z) = 0) ↔
      ∀ b ∈ foldJ orb J, F16.CoxeterMatrix.geometricForm Q'.M (F16.simpleRoot b) z = 0 := by
  have hFixed := (hF.lm_range (Lm z)).1 ⟨z, rfl⟩
  have hOrbit (b : Q'.B) (i : Q.B) (hi : i ∈ orb b) :
      (F16.CoxeterMatrix.geometricForm Q.M (Lm (F16.simpleRoot b)) (Lm z) = 0) ↔
        F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Lm z) = 0 := by
    have hc (j : Q.B) (hj : j ∈ orb b) :
        F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot j) (Lm z) =
          F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Lm z) := by
      rw [hF.orb_eq b i hi] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rfl
      · simpa only [hFixed] using diagram_form hδ i (Lm z)
    have hn : (0 : ℝ) < (orb b).card := by
      exact_mod_cast (hF.orb_ne b).card_pos
    rw [hF.lm_simple, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum]
    simp only [LinearMap.sum_apply]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    simp [ne_of_gt hn, Real.sqrt_ne_zero'.2 hn]
  have hCompare (b : Q'.B) (i : Q.B) (hi : i ∈ orb b) :
      (F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Lm z) = 0) ↔
        F16.CoxeterMatrix.geometricForm Q'.M (F16.simpleRoot b) z = 0 := by
    have hne : Lm (F16.simpleRoot b) ≠ 0 := by
      intro h
      exact F16.Glue.simpleRoot_ne_zero b (hF.lm_inj (h.trans Lm.map_zero.symm))
    have hp := F16.Glue.geometricForm_pos Q.cs (Lm (F16.simpleRoot b)) hne
    rw [← hOrbit b i hi, pulled_form hF]
    simp [ne_of_gt hp]
  constructor
  · intro h b hb
    obtain ⟨i, hi⟩ := hF.orb_ne b
    exact (hCompare b i hi).1 (h i ((Finset.mem_filter.1 hb).2 hi))
  · intro h i hi
    obtain ⟨b, hib⟩ := hF.orb_cover i
    have hb : b ∈ foldJ orb J := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hF.orb_eq b i hib]
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hi
      · rw [← hJ]
        exact Finset.mem_image_of_mem δ hi
    exact (hCompare b i hib).2 (h b hb)

end fold_dimAux

theorem fold_dim (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (u : Q.G) (J : Finset Q.B) (hJ : IsNF Q u δ J) :
    dTw Q u δ = dE Q' (foldJ orb J) := by
  classical
  let E' : Submodule ℝ (Q'.B →₀ ℝ) :=
    ⨅ b ∈ foldJ orb J, LinearMap.ker (F16.CoxeterMatrix.geometricForm Q'.M (F16.simpleRoot b))
  have hE' (z : Q'.B →₀ ℝ) : z ∈ E' ↔
      ∀ b ∈ foldJ orb J, F16.CoxeterMatrix.geometricForm Q'.M (F16.simpleRoot b) z = 0 := by
    simp only [E', Submodule.mem_iInf, LinearMap.mem_ker]
  have hmap : E'.map Lm = fixTw Q u δ := by
    ext y
    rw [Submodule.mem_map, hJ.2.2]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(fold_dimAux.flat_iff hδ hF J hJ.1 z).2 ((hE' z).1 hz),
        (hF.lm_range (Lm z)).1 ⟨z, rfl⟩⟩
    · rintro ⟨hyJ, hyδ⟩
      obtain ⟨z, rfl⟩ := (hF.lm_range y).2 hyδ
      exact ⟨z, (hE' z).2 ((fold_dimAux.flat_iff hδ hF J hJ.1 z).1 hyJ), rfl⟩
  have hGamma : ([] : List (Q'.B →₀ ℝ)).toFinset ∈ gammaC Q'.chi := by
    rw [List.toFinset_nil]
    obtain ⟨f, hf, w, hw⟩ :=
      (HXT487Aux.mem_cpf_iff Q'.cs Q'.chi ∅).1 (F16.cpf_isComplex Q'.cs Q'.chi).1
    rw [Finset.image_eq_empty] at hw
    exact hw ▸ hf
  obtain ⟨h₁, h₂⟩ := F72.pos_face_fix_on Q'.cs Q'.irr Q'.chi (foldJ orb J) []
    List.nodup_nil (fun r hr => by simp at hr) (fun r hr => by simp at hr) hGamma List.Pairwise.nil
  rw [h₁] at h₂
  have hspan : Submodule.span ℝ (xv Q'.chi '' {r | r ∈ ([] : List (Q'.B →₀ ℝ))}) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨r, hr, -⟩
    simp at hr
  rw [hspan, sup_bot_eq, List.length_nil, add_zero] at h₂
  have hFin := (Submodule.equivMapOfInjective Lm hF.lm_inj E').finrank_eq
  rw [hmap] at hFin
  unfold dTw dE
  rw [← hFin, show Module.finrank ℝ E' = _ from h₂]
  have hcard := Finset.card_le_univ (foldJ orb J)
  omega

end HXTW25
