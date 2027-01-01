/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs
public import Library.Base049.MainOpt
public import Library.StepsRd.Tw25main.Unitfoldstab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_invfAux

theorem sig_mul (Q : CoxFactor) (g h : Q.G) (x : Q.B →₀ ℝ) :
    sig Q (g * h) x = sig Q g (sig Q h x) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h x

theorem delta_twice (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ2 : δ * δ = 1)
    (x : Q.B →₀ ℝ) : dV δ (dV δ x) = x := by
  have hd : (δ : Q.B → Q.B) ∘ δ = id :=
    congrArg (fun p : Equiv.Perm Q.B => (p : Q.B → Q.B)) hδ2
  unfold dV
  rw [← Finsupp.mapDomain_comp, hd, Finsupp.mapDomain_id]

theorem span_agree (Q : CoxFactor) (S : Set (Q.B →₀ ℝ))
    (f g : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (h : ∀ x ∈ S, f x = g x)
    (x : Q.B →₀ ℝ) (hx : x ∈ Submodule.span ℝ S) : f x = g x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul r y _ hy => rw [map_smul, map_smul, hy]

noncomputable def chamberScore (Q : CoxFactor) : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Q.B, Finsupp.lapply i

theorem score_simple (Q : CoxFactor) (i : Q.B) : chamberScore Q (simpleRoot i) = 1 := by
  simp [chamberScore, F16.simpleRoot, Finsupp.single_apply]

theorem score_reflect (Q : CoxFactor) (i : Q.B) (x : Q.B →₀ ℝ) :
    chamberScore Q (sig Q (Q.cs.simple i) x) =
      chamberScore Q x - 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x := by
  unfold sig
  rw [F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
    score_simple, smul_eq_mul, mul_one]

/-- A negative simple wall allows a strict increase using the reflections in its diagram orbit. -/
theorem wall_improvement (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1)
    (y : Q.B →₀ ℝ) (hy : dV δ y = y) (i : Q.B)
    (hi : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y < 0) :
    ∃ s : Q.G, (∀ v, dV δ (sig Q s v) = sig Q s (dV δ v)) ∧
      chamberScore Q y < chamberScore Q (sig Q s y) := by
  obtain ⟨φ, hφ, hφsig⟩ := HXT487Aux.exists_dhom Q δ hδ
  have hcentral (s : Q.G) (hs : φ s = s) (v : Q.B →₀ ℝ) :
      dV δ (sig Q s v) = sig Q s (dV δ v) := by
    simpa only [dV, sig, hs] using hφsig s v
  by_cases he : δ i = i
  · refine ⟨Q.cs.simple i, hcentral _ (by rw [hφ, he]), ?_⟩
    rw [score_reflect]
    linarith
  · have hd : δ (δ i) = i := congrArg (fun p : Equiv.Perm Q.B => p i) hδ2
    have hcomm := Q.chi.comm i (δ i) (hδ.2 i).symm
    have hj : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) y =
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y := by
      have h := HXT489Aux.form_mapDomain δ hδ.1 (simpleRoot i) y
      rw [HXT489Aux.mapDomain_simpleRoot] at h
      change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (δ i)) (dV δ y) = _ at h
      rwa [hy] at h
    have horth : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot (δ i)) = 0 :=
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (Ne.symm he) (hδ.2 i).symm
    have hwall : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (sig Q (Q.cs.simple (δ i)) y) =
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y := by
      unfold sig
      rw [F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, horth, smul_zero, sub_zero]
    refine ⟨Q.cs.simple i * Q.cs.simple (δ i), hcentral _ ?_, ?_⟩
    · rw [map_mul, hφ, hφ, hd, hcomm.eq]
    · rw [sig_mul, score_reflect, score_reflect, hwall, hj]
      linarith

/-- A diagram-fixed vector can be moved into the closed chamber by a diagram-fixed element. -/
theorem exists_fixed_chamber (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))
    (ψ : Q'.G →* Q.G) (hF : IsFold Q δ Q' orb Lm ψ) (x : Q.B →₀ ℝ) (hx : dV δ x = x) :
    ∃ g : Q'.G, ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (sig Q (ψ g) x) := by
  let _ : Fintype Q'.G := Fintype.ofFinite _
  obtain ⟨g, -, hg⟩ := Finset.exists_max_image (Finset.univ : Finset Q'.G)
    (fun g => chamberScore Q (sig Q (ψ g) x)) Finset.univ_nonempty
  refine ⟨g, fun i => ?_⟩
  by_contra! hi
  have hy : dV δ (sig Q (ψ g) x) = sig Q (ψ g) x := by
    rw [(hF.psi_range _).1 ⟨g, rfl⟩ x, hx]
  obtain ⟨s, hs, hlt⟩ := wall_improvement Q δ hδ hδ2 _ hy i hi
  obtain ⟨t, ht⟩ := (hF.psi_range s).2 hs
  have hmax := hg (t * g) (Finset.mem_univ _)
  change chamberScore Q (sig Q (ψ (t * g)) x) ≤ chamberScore Q (sig Q (ψ g) x) at hmax
  rw [map_mul, ht, sig_mul] at hmax
  exact (not_lt_of_ge hmax) hlt

end fold_invfAux

/-- a `δ`-invariant face `{(a, σ(w) x_a) : a ∈ T}` of `CPF(Q)` has a
representative in `Q^δ = ψ(Q')`. -/
theorem fold_invf (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (hTδ : T.image (dV δ) = T)
    (w : Q.G) (hinv : (T.image (vtx Q w)).image (dact δ) = T.image (vtx Q w)) :
    ∃ g : Q'.G, T.image (vtx Q w) = T.image (vtx Q (ψ g)) := by

  let D : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ δ
  have hx (a : Q.B →₀ ℝ) : dV δ (xv Q.chi a) = xv Q.chi (dV δ a) :=
    (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).1 a
  have hd (a : Q.B →₀ ℝ) (ha : a ∈ T) : dV δ a ∈ T := by
    rw [← hTδ]
    exact Finset.mem_image_of_mem _ ha
  have hpt (a : Q.B →₀ ℝ) (ha : a ∈ T) :
      D (sig Q w (xv Q.chi a)) = sig Q w (xv Q.chi (dV δ a)) := by
    have hv : dact δ (vtx Q w a) ∈ T.image (vtx Q w) := by
      rw [← hinv]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hv
    have hr : b = dV δ a := congrArg CPFVtx.root hb
    have hp : sig Q w (xv Q.chi b) = D (sig Q w (xv Q.chi a)) := congrArg CPFVtx.pt hb
    rw [hr] at hp
    exact hp.symm
  let S : Set (Q.B →₀ ℝ) := (fun a => piD δ (xv Q.chi a)) '' (T : Set (Q.B →₀ ℝ))
  let U := Submodule.span ℝ S
  obtain ⟨y, hyU, hygen⟩ := F49.OptStab.exists_generic Q.cs U
  have hy : dV δ y = y := by
    change D y = (LinearMap.id : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) y
    refine fold_invfAux.span_agree Q S D LinearMap.id ?_ y hyU
    rintro _ ⟨a, ha, rfl⟩
    change D ((1 / 2 : ℝ) • (xv Q.chi a + dV δ (xv Q.chi a))) = piD δ (xv Q.chi a)
    rw [map_smul, map_add]
    change (1 / 2 : ℝ) • (dV δ (xv Q.chi a) + dV δ (dV δ (xv Q.chi a))) =
      piD δ (xv Q.chi a)
    rw [fold_invfAux.delta_twice Q δ hδ2, add_comm]
    rfl
  have hwy : dV δ (sig Q w y) = sig Q w y := by
    change (D.comp (sig Q w)) y = sig Q w y
    refine fold_invfAux.span_agree Q S (D.comp (sig Q w)) (sig Q w) ?_ y hyU
    rintro _ ⟨a, ha, rfl⟩
    change D (sig Q w ((1 / 2 : ℝ) • (xv Q.chi a + dV δ (xv Q.chi a)))) =
      sig Q w ((1 / 2 : ℝ) • (xv Q.chi a + dV δ (xv Q.chi a)))
    simp only [hx a, map_smul, map_add, hpt a ha, hpt (dV δ a) (hd a ha),
      fold_invfAux.delta_twice Q δ hδ2, add_comm]
  obtain ⟨g₁, hg₁⟩ := fold_invfAux.exists_fixed_chamber Q δ hδ hδ2 Q' orb Lm ψ hF y hy
  obtain ⟨g₂, hg₂⟩ := fold_invfAux.exists_fixed_chamber Q δ hδ hδ2 Q' orb Lm ψ hF _ hwy
  let u : Q.G := ψ g₂ * w * (ψ g₁)⁻¹
  have hu : sig Q u (sig Q (ψ g₁) y) = sig Q (ψ g₂) (sig Q w y) := by
    simp only [u, sig, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply]
  have hu_chamber (i : Q.B) : 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i)
      (sig Q u (sig Q (ψ g₁) y)) := by
    rw [hu]
    exact hg₂ i
  have heq : sig Q (ψ g₂) (sig Q w y) = sig Q (ψ g₁) y :=
    hu.symm.trans (HXT489Aux.eq_chamber Q.cs (w := u) hg₁ hu_chamber)
  let g : Q'.G := g₂⁻¹ * g₁
  have hgy : sig Q (ψ g) y = sig Q w y := by
    change sig Q (ψ (g₂⁻¹ * g₁)) y = _
    rw [map_mul, map_inv, fold_invfAux.sig_mul, ← heq]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs (ψ g₂) _
  let k : Q.G := w⁻¹ * ψ g
  have hky : sig Q k y = y := by
    change sig Q (w⁻¹ * ψ g) y = y
    rw [fold_invfAux.sig_mul, hgy]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs w y
  have hgen := F49.OptStab.fix_point Q.cs y k hky
  have hfixU : ∀ x ∈ U, sig Q k x = x :=
    F49.OptStab.closure_fix Q.cs {t : Q.G | Q.cs.IsReflection t ∧ sig Q t y = y}
      (U : Set (Q.B →₀ ℝ))
      (fun t ht => hygen t ht.1 ht.2) k hgen
  have hfixT := (fold_stab Q δ hδ hδ2 hδ1 T hT hTδ k).1
    (fun a ha => hfixU _ (Submodule.subset_span (s := S) ⟨a, ha, rfl⟩))
  refine ⟨g, Finset.image_congr ?_⟩
  intro a ha
  apply congrArg (CPFVtx.mk a)
  have h := congrArg (sig Q w) (hfixT a ha)
  change sig Q w (sig Q k (xv Q.chi a)) = sig Q w (xv Q.chi a) at h
  rw [← fold_invfAux.sig_mul] at h
  change sig Q (w * (w⁻¹ * ψ g)) (xv Q.chi a) = sig Q w (xv Q.chi a) at h
  rw [← mul_assoc, mul_inv_cancel, one_mul] at h
  exact h.symm

end HXTW25
