/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.T487main.Help
public import Library.Base024.OptV4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT489Aux

open F1 F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Geo

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A permutation of the nodes keeping the Coxeter matrix is an isometry of the geometric form under
`Finsupp.mapDomain`. -/
theorem form_mapDomain (δ : Equiv.Perm B) (hδ : ∀ i i', M (δ i) (δ i') = M i i') (x x' : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (Finsupp.mapDomain δ x) (Finsupp.mapDomain δ x') =
      F16.CoxeterMatrix.geometricForm M x x' := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply]
  | single i c =>
    induction x' using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb, map_add]
    | single i' c' =>
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, F16.Glue.geometricForm_single_single,
        F16.Glue.geometricForm_single_single, hδ i i']

/-- `δ α_i = α_{δ i}`. -/
theorem mapDomain_simpleRoot (δ : Equiv.Perm B) (i : B) :
    Finsupp.mapDomain δ (F16.simpleRoot i) = F16.simpleRoot (δ i) := by
  unfold F16.simpleRoot
  rw [Finsupp.mapDomain_single]

/-- every vector has a translate in the closed chamber. -/
theorem exists_chamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w x) := by
  obtain ⟨w, hw⟩ := F24.Glue.exists_mem_closedChamber cs x
  exact ⟨w, (F24.Glue.mem_closedChamber_iff M _).1 hw⟩

/-- two points of the closed chamber in one orbit are equal. -/
theorem eq_chamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x)
    (hwx : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w x)) :
    F16.CoxeterSystem.geometricRepresentation cs w x = x :=
  F24.Glue.eq_of_mem_closedChamber cs hx hwx

/-- the stabiliser of a point of the closed chamber lies in the standard
parabolic subgroup of its walls. -/
theorem fix_chamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x) (w : W)
    (h : F16.CoxeterSystem.geometricRepresentation cs w x = x) :
    w ∈ F16.parabolic cs {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x = 0} :=
  (F24.Glue.fix_iff_mem_parabolic cs hx w).1 h

theorem generic [Finite W] (cs : CoxeterSystem M W) (Z : Submodule ℝ (B →₀ ℝ)) :
    ∃ v ∈ Z, ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β v = 0 →
      ∀ z ∈ Z, F16.CoxeterMatrix.geometricForm M β z = 0 :=
  F24.OptV4.exists_generic cs Z

/-- The walls of `p`: `{i : (α_i, p) = 0}` as a `Finset`. -/
noncomputable def walls [Fintype B] (M : CoxeterMatrix B) (p : B →₀ ℝ) : Finset B := by
  classical
  exact Finset.univ.filter fun i => F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) p = 0

theorem mem_walls [Fintype B] (p : B →₀ ℝ) (i : B) :
    i ∈ walls M p ↔ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) p = 0 := by
  unfold walls
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

end Geo

noncomputable def fixT (Q : CoxFactor) (g : Q.G) (δ : Equiv.Perm Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  LinearMap.ker ((F16.CoxeterSystem.geometricRepresentation Q.cs g).comp (Finsupp.lmapDomain ℝ ℝ δ) -
    LinearMap.id)

/-- Membership in `Fix(g δ)`. -/
theorem mem_fixT (Q : CoxFactor) (g : Q.G) (δ : Equiv.Perm Q.B) (y : Q.B →₀ ℝ) :
    y ∈ fixT Q g δ ↔
      F16.CoxeterSystem.geometricRepresentation Q.cs g (Finsupp.mapDomain δ y) = y := by
  rw [fixT, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- **Lemma 2.1 (normal form)**, for every factor `Q`, every `u` and every permutation `δ` of the nodes keeping the
Coxeter matrix (no colour, involution or `δ ≠ 1` hypothesis): some `q` and `J` put `q u δ(q)⁻¹` in normal form. -/
theorem twNF_gen (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (hM : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') :
    ∃ (q : Q.G) (J : Finset Q.B), ∀ q' : Q.G,
      (∀ y : Q.B →₀ ℝ, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q y) =
        F16.CoxeterSystem.geometricRepresentation Q.cs q' (Finsupp.mapDomain δ y)) →
      J.image δ = J ∧ q * u * q'⁻¹ ∈ F16.parabolic Q.cs (↑J : Set Q.B) ∧
        ∀ y : Q.B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation Q.cs (q * u * q'⁻¹) (Finsupp.mapDomain δ y) = y ↔
          ((∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) y = 0) ∧
            Finsupp.mapDomain δ y = y) := by
  obtain ⟨v0, hv0E, hgen⟩ := generic Q.cs (fixT Q u δ)
  obtain ⟨q, hq⟩ := exists_chamber Q.cs v0
  refine ⟨q, walls Q.M (F16.CoxeterSystem.geometricRepresentation Q.cs q v0), ?_⟩
  intro q' hq'
  -- conjugation: `σ(w) δ σ(q) z = σ(q) σ(u) δ z` for `w = q u q'⁻¹`
  have hconj : ∀ z : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs (q * u * q'⁻¹)
          (Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q z)) =
        F16.CoxeterSystem.geometricRepresentation Q.cs q
          (F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ z)) := by
    intro z
    rw [hq' z, F16.Glue.geometricRepresentation_mul_apply Q.cs (q * u) q'⁻¹,
      F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_mul_apply]
  have hv0 := (mem_fixT Q u δ v0).1 hv0E
  have hup : F16.CoxeterSystem.geometricRepresentation Q.cs (q * u * q'⁻¹)
      (Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q v0)) =
        F16.CoxeterSystem.geometricRepresentation Q.cs q v0 := by
    rw [hconj, hv0]
  generalize hpd : F16.CoxeterSystem.geometricRepresentation Q.cs q v0 = p at hq hup
  -- `δ` keeps the closed chamber
  have hsr : ∀ i, F16.simpleRoot i = Finsupp.mapDomain δ (F16.simpleRoot (δ.symm i)) := by
    intro i
    rw [mapDomain_simpleRoot, Equiv.apply_symm_apply]
  have hDch : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Finsupp.mapDomain δ p) := by
    intro i
    rw [hsr i, form_mapDomain δ hM]
    exact hq _
  -- `δ p = p` and `w p = p`
  have hDp : Finsupp.mapDomain δ p = p := by
    have h1 := eq_chamber Q.cs (w := q * u * q'⁻¹) hDch (by rw [hup]; exact hq)
    rw [hup] at h1
    exact h1.symm
  have hfixp : F16.CoxeterSystem.geometricRepresentation Q.cs (q * u * q'⁻¹) p = p := by
    have h := hup
    rw [hDp] at h
    exact h
  -- `w ∈ W_J`
  have hcoe : (↑(walls Q.M p) : Set Q.B) =
      {i | F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) p = 0} := by
    ext i
    rw [Finset.mem_coe, mem_walls]
    rfl
  have hpar : q * u * q'⁻¹ ∈ F16.parabolic Q.cs (↑(walls Q.M p) : Set Q.B) := by
    rw [hcoe]
    exact fix_chamber Q.cs hq _ hfixp
  -- `δ(J) = J`
  have hδJ : ∀ i ∈ walls Q.M p, δ i ∈ walls Q.M p := by
    intro i hi
    rw [mem_walls] at hi ⊢
    rw [← hDp, ← mapDomain_simpleRoot, form_mapDomain δ hM]
    exact hi
  have himg : (walls Q.M p).image δ = walls Q.M p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact hδJ i hi
    · rw [Finset.card_image_of_injective _ δ.injective]
  have hδJ' : ∀ i ∈ walls Q.M p, δ.symm i ∈ walls Q.M p := by
    intro i hi
    rw [← himg] at hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    rw [Equiv.symm_apply_apply]
    exact hj
  refine ⟨himg, hpar, ?_⟩
  intro y
  constructor
  · intro hy
    have hy' := hy
    -- `z = σ(q)⁻¹ y ∈ Fix(u δ)`
    have hz : F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹ y ∈ fixT Q u δ := by
      rw [mem_fixT]
      have h := hconj (F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹ y)
      rw [F16.Glue.geometricRepresentation_apply_inv_apply, hy'] at h
      have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹) h
      rw [F16.Glue.geometricRepresentation_inv_apply_apply] at h2
      exact h2.symm
    have horth : ∀ i ∈ walls Q.M p, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) y = 0 := by
      intro i hi
      rw [mem_walls] at hi
      have hβ : F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹ (F16.simpleRoot i) ∈ F16.roots Q.cs :=
        ⟨q⁻¹, i, rfl⟩
      have h1 : F16.CoxeterMatrix.geometricForm Q.M
          (F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹ (F16.simpleRoot i)) v0 = 0 := by
        rw [← F16.Glue.geometricForm_geometricRepresentation Q.cs q,
          F16.Glue.geometricRepresentation_apply_inv_apply, hpd]
        exact hi
      have h2 := hgen _ hβ h1 _ hz
      rw [F16.Glue.geometricForm_geometricRepresentation] at h2
      exact h2
    refine ⟨horth, ?_⟩
    have horthD : ∀ i ∈ walls Q.M p,
        F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Finsupp.mapDomain δ y) = 0 := by
      intro i hi
      rw [hsr i, form_mapDomain δ hM]
      exact horth _ (hδJ' i hi)
    have hfD := HXT487Aux.parabolic_fix Q.cs (walls Q.M p) _ hpar _ horthD
    rw [hy'] at hfD
    exact hfD.symm
  · rintro ⟨horth, hD⟩
    rw [hD]
    exact HXT487Aux.parabolic_fix Q.cs (walls Q.M p) _ hpar _ horth

end HXT489Aux
