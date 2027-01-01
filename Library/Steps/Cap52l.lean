/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Rot
public import Library.StepsTwo.Cvlayer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP52L

open F16

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Proposition 5.2 (b) of the capstone paper, the first clause. -/
def UNIT_CAP52L : Prop :=
  ∀ Q : F18.CoxFactor, ∀ L : Submodule ℝ (Q.B →₀ ℝ),
    (Module.finrank ℝ L = 1 ∧
      (letI : Fintype Q.G := Fintype.ofFinite Q.G; letI : DecidableEq Q.G := Classical.decEq Q.G; P2T1.IsFlat Q.cs L)) ↔
      ∃ v ∈ verts (cpf Q.cs Q.chi), L = Submodule.span ℝ {v.pt}

end CAP52L

namespace HXCAP52LAux

open F16 Function

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : F18.CoxFactor)

local notation "V" => (Q.B →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm Q.M

/-- A negative simple label gives a nonzero scalar multiple of a translated fundamental weight. -/
private theorem negative_simple_point (weights : Q.B → V)
    (hw : F9.IsFundamentalWeights Q.M weights) (i : Q.B) :
    ∃ (b : Q.G) (a : ℝ), a ≠ 0 ∧ xv Q.chi (-simpleRoot i) = a • ρ b (weights i) := by
  cases hi : Q.chi.colour i
  · exact ⟨Q.chi.prod false, 1 / 2, by norm_num,
      F20.VecApi.xv_negSimple_white Q.cs (F44.Bridge.to20 Q.chi) weights hw i hi⟩
  · refine ⟨1, -(1 / 2), by norm_num, ?_⟩
    rw [Glue.geometricRepresentation_one_apply, neg_smul]
    exact F20.VecApi.xv_negSimple_black Q.cs (F44.Bridge.to20 Q.chi) weights hw i hi

/-- The hyperplane of a conjugate simple reflection is the corresponding translated wall. -/
private theorem mem_conjugate_wall (u : Q.G) (j : Q.B) (x : V) :
    x ∈ PRINTBR.fixSp Q.cs (u * Q.cs.simple j * u⁻¹) ↔
      Bf (simpleRoot j) (ρ u⁻¹ x) = 0 := by
  have hroot : ρ u (simpleRoot j) ≠ 0 :=
    Glue.root_ne_zero Q.cs ⟨u, j, rfl⟩
  have hform := Glue.geometricForm_geometricRepresentation Q.cs u (simpleRoot j) (ρ u⁻¹ x)
  rw [Glue.geometricRepresentation_apply_inv_apply] at hform
  rw [PRINTBR.fixSp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    Glue.geometricRepresentation_conj_apply, sub_sub_cancel_left, neg_eq_zero, smul_eq_zero, hform]
  simp [hroot]

/-- A translated fundamental weight spans the intersection of the other translated walls. -/
private theorem weight_line_is_flat [Fintype Q.G] [DecidableEq Q.G] (weights : Q.B → V)
    (hw : F9.IsFundamentalWeights Q.M weights) (i : Q.B) (u : Q.G) :
    P2T1.IsFlat Q.cs (Submodule.span ℝ {ρ u (weights i)}) := by
  change (∀ i j, Bf (simpleRoot j) (weights i) = if j = i then 1 else 0) at hw
  let A := (Finset.univ.erase i).image (fun j => u * Q.cs.simple j * u⁻¹)
  refine ⟨A, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u, j, rfl⟩
  ext x
  have hwall : x ∈ (⨅ t ∈ A, PRINTBR.fixSp Q.cs t) ↔
      ∀ j, j ≠ i → Bf (simpleRoot j) (ρ u⁻¹ x) = 0 := by
    simp only [Submodule.mem_iInf]
    constructor
    · intro hx j hj
      apply (mem_conjugate_wall Q u j x).1
      exact hx _ (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
    · intro hx t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_conjugate_wall Q u j x).2 (hx j (Finset.mem_erase.mp hj).1)
  rw [hwall, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩ j hj
    rw [map_smul, Glue.geometricRepresentation_inv_apply_apply, map_smul, hw i j, ite_eq_right hj,
      smul_zero]
  · intro hx
    let y := ρ u⁻¹ x
    let a := Bf (simpleRoot i) y
    have hy : y = a • weights i := by
      apply sub_eq_zero.mp
      apply F9.EO.eq_zero_of_form_eq_zero Q.cs
      intro j
      change Bf (simpleRoot j) (y - a • weights i) = 0
      rw [map_sub, map_smul, hw i j]
      by_cases hj : j = i
      · subst j
        simp [a]
      · rw [ite_eq_right hj, smul_zero, sub_zero]
        exact hx j hj
    refine ⟨a, ?_⟩
    have hy' := congrArg (ρ u) hy
    rw [map_smul] at hy'
    exact hy'.symm.trans (Glue.geometricRepresentation_apply_inv_apply Q.cs u x)

/-- Every translated weight line has a vertex with a negative simple label. -/
private theorem weight_line_has_vertex (weights : Q.B → V)
    (hw : F9.IsFundamentalWeights Q.M weights) (i : Q.B) (u : Q.G) :
    ∃ v ∈ verts (cpf Q.cs Q.chi), Submodule.span ℝ {v.pt} = Submodule.span ℝ {ρ u (weights i)} := by
  obtain ⟨b, a, ha, hx⟩ := negative_simple_point Q weights hw i
  let g := u * b⁻¹
  refine ⟨⟨-simpleRoot i, ρ g (xv Q.chi (-simpleRoot i))⟩,
    F44.Vert.mk_mem_verts Q.cs Q.chi (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) g, ?_⟩
  change Submodule.span ℝ {ρ g (xv Q.chi (-simpleRoot i))} = _
  rw [hx, map_smul, ← Glue.geometricRepresentation_mul_apply, show g * b = u by simp [g]]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha) _

/-- Rotation reduces the line of any vertex to the line of a vertex with a negative simple label. -/
private theorem vertex_line_is_flat [Fintype Q.G] [DecidableEq Q.G] (weights : Q.B → V)
    (hw : F9.IsFundamentalWeights Q.M weights) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    P2T1.IsFlat Q.cs (Submodule.span ℝ {v.pt}) := by
  let χ := F44.Bridge.to20 Q.chi
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
  obtain ⟨n, i, hi⟩ := F20.OrbApi.Rphi_orbit Q.cs Q.irr χ
    (F32.Glue.hred20 Q.cs Q.irr χ) (F32.Glue.hsc20 Q.cs) v.root ha
  let w := (Rx Q.chi)^[n] v
  have hwv : w ∈ verts (cpf Q.cs Q.chi) := F56.Base.iterate_rx_mem_verts Q n hv
  have hlabel : w.root = -simpleRoot i :=
    (F47.OptApi.iterate_rx_root Q.chi v n).trans hi
  obtain ⟨-, u, hpt⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi w).1 hwv
  obtain ⟨b, a, ha0, hx⟩ := negative_simple_point Q weights hw i
  have hweight : Submodule.span ℝ {w.pt} = Submodule.span ℝ {ρ (u * b) (weights i)} := by
    rw [hpt, hlabel, hx, map_smul, ← Glue.geometricRepresentation_mul_apply]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha0) _
  have hline : Submodule.span ℝ {w.pt} = Submodule.span ℝ {v.pt} := by
    rcases F56.Rot.iterate_rx_pt Q n hv with h | h
    · rw [show w.pt = v.pt from h]
    · rw [show w.pt = -v.pt from h, ← neg_one_smul ℝ v.pt]
      exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) _
  rw [← hline, hweight]
  exact weight_line_is_flat Q weights hw i (u * b)

/-- A nonzero point of a flat determines a weight line contained in the flat. -/
private theorem flat_contains_weight_line [Fintype Q.G] [DecidableEq Q.G] (weights : Q.B → V)
    (hw : F9.IsFundamentalWeights Q.M weights) {L : Submodule ℝ V} (hflat : P2T1.IsFlat Q.cs L)
    {x : V} (hx : x ∈ L) (hx0 : x ≠ 0) :
    ∃ (i : Q.B) (u : Q.G), ρ u (weights i) ∈ L ∧ ρ u (weights i) ≠ 0 := by
  obtain ⟨u, hchamber⟩ := F9.Glue.exists_mem_closedChamber Q.cs x
  obtain ⟨i, hi⟩ : ∃ i, Bf (simpleRoot i) (ρ u x) ≠ 0 := by
    by_contra! hz
    have hzero := F9.EO.eq_zero_of_form_eq_zero Q.cs hz
    exact hx0 (Glue.geometricRepresentation_apply_injective Q.cs u (hzero.trans (map_zero (ρ u)).symm))
  have hle : F9.parabolic Q.cs (F9.wallIndices Q.M (ρ u x)) ≤
      F9.parabolic Q.cs ({i} : Set Q.B)ᶜ := by
    apply (F9.Glue.parabolic_le_iff Q.cs).2
    intro j hj
    apply F9.Glue.simple_mem_parabolic Q.cs
    change j ≠ i
    intro hij
    subst j
    exact hi hj
  refine ⟨i, u⁻¹, ?_, ?_⟩
  · obtain ⟨A, -, rfl⟩ := hflat
    simp only [Submodule.mem_iInf] at hx ⊢
    intro t ht
    have htx : ρ t x = x := by
      simpa only [PRINTBR.fixSp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        sub_eq_zero] using hx t ht
    have hfix : ρ (u * t * u⁻¹) (ρ u x) = ρ u x := by
      simp only [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply, htx]
    have hpar := (F9.Glue.fix_iff_mem_parabolic Q.cs hchamber _).1 hfix
    have hwfix := (F9.Glue.fixer_fundamentalWeights Q.cs hw ({i} : Set Q.B) _).2
      (hle hpar) i (by simp)
    change ρ (u * t * u⁻¹) (weights i) = weights i at hwfix
    rw [PRINTBR.fixSp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    apply Glue.geometricRepresentation_apply_injective Q.cs u
    simpa only [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply]
      using hwfix
  · intro hzero
    have hz : weights i = 0 :=
      Glue.geometricRepresentation_apply_injective Q.cs u⁻¹ (hzero.trans (map_zero (ρ u⁻¹)).symm)
    have h := hw i i
    simp [hz] at h

end HXCAP52LAux

theorem CAP52L.unitProof_CAP52L : CAP52L.UNIT_CAP52L := by
  intro Q L
  let : Group Q.G := Q.instGroup
  let : Finite Q.G := Q.instFinite
  let : Fintype Q.B := Q.instFintype
  let : DecidableEq Q.B := Q.instDecEq
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let : DecidableEq Q.G := Classical.decEq Q.G
  obtain ⟨weights, hw⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  constructor
  · rintro ⟨hdim, hflat⟩
    have hL : L ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hdim
      exact Nat.zero_ne_one hdim
    obtain ⟨x, hx, hx0⟩ := L.ne_bot_iff.mp hL
    obtain ⟨i, u, hu, hu0⟩ := HXCAP52LAux.flat_contains_weight_line Q weights hw hflat hx hx0
    obtain ⟨v, hv, hvline⟩ := HXCAP52LAux.weight_line_has_vertex Q weights hw i u
    exact ⟨v, hv, (eq_span_singleton_of_mem_of_finrank_eq_one hdim hu hu0).trans hvline.symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨finrank_span_singleton (F56.Rot.pt_ne_zero Q hv),
      HXCAP52LAux.vertex_line_is_flat Q weights hw hv⟩
