/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E2
public import Library.Steps.W4e
public import Library.Steps.Lyr
public import Library.Steps.F1c
public import Library.Steps.E4a2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G1

open F26

/-- A plane: the set `Ψ` of all roots in a two-dimensional subspace `U` of `V` that contains two
non-proportional (linearly independent) roots. -/
def IsPlane {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (Ψ : Set (B →₀ ℝ)) : Prop :=
  ∃ U : Submodule ℝ (B →₀ ℝ), Module.finrank ℝ U = 2 ∧
    (∃ α ∈ roots cs, ∃ β ∈ roots cs, α ∈ U ∧ β ∈ U ∧ LinearIndependent ℝ ![α, β]) ∧
    Ψ = {γ | γ ∈ roots cs ∧ γ ∈ U}

/-- The basic roots of a plane `Ψ`: the simple roots of the positive system `Ψ ∩ Φ⁺`, written as its
indecomposable elements: `γ ∈ Ψ ∩ Φ⁺` that is no combination with coefficients `≥ 0` of elements of `Ψ ∩ Φ⁺` other
than `γ`. -/
def IsBasic {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (Ψ : Set (B →₀ ℝ)) (γ : B →₀ ℝ) : Prop :=
  γ ∈ Ψ ∧ γ ∈ positiveRoots cs ∧
    ¬ ∃ (T : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (∀ β ∈ T, β ∈ Ψ ∧ β ∈ positiveRoots cs ∧ β ≠ γ ∧ 0 ≤ c β) ∧ γ = ∑ β ∈ T, c β • β

/-- The non-basic roots of a plane `Ψ`: the positive roots of `Ψ` that are not basic. -/
def IsNonBasic {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (Ψ : Set (B →₀ ℝ)) (γ : B →₀ ℝ) : Prop :=
  γ ∈ Ψ ∧ γ ∈ positiveRoots cs ∧ ¬ IsBasic cs Ψ γ

/-- let the plane `Ψ` have a non-basic root.  Then `Ψ` has exactly two basic
roots `β₁ ≠ β₂`, with `E(β₂, β₁) < 0` and `E(β₁, β₂) ≥ 0` (so `β₁` is the only basic root `β` with `E(β', β) < 0` for
the other basic root `β'`); all roots of `Ψ` lie in one component of `W` (their supports lie in one connected
component of the Coxeter graph); and, for irreducible `W`, `ly(β₁) < ly(β₂)`. -/
def UNIT_G1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (Ψ : Set (B →₀ ℝ)),
      IsPlane (cs := cs) Ψ → (∃ γ, IsNonBasic cs Ψ γ) →
        ∃ β₁ β₂ : B →₀ ℝ, β₁ ≠ β₂ ∧ (∀ γ, IsBasic cs Ψ γ ↔ γ = β₁ ∨ γ = β₂) ∧
          E1.Eform (Glue.toF16 χ) e β₂ β₁ < 0 ∧ 0 ≤ E1.Eform (Glue.toF16 χ) e β₁ β₂ ∧
          (∃ k : B, ∀ γ ∈ Ψ, ∀ i : B, γ i ≠ 0 → (coxeterGraph M).Reachable k i) ∧
          (IsIrreducible M → ∀ s t : ℕ, W4B.IsLayer χ e β₁ s → W4B.IsLayer χ e β₂ t → s < t)

end G1

namespace HXG1Aux

open F26

section Basic

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- A two-coordinate chart: a vector of `U` with coordinates `i` and `j` zero is zero. -/
def Zero2 (U : Submodule ℝ (B →₀ ℝ)) (i j : B) : Prop :=
  ∀ u ∈ U, u i = 0 → u j = 0 → u = 0

/-- The positive roots lying in `U`. -/
def PosIn (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ roots cs ∧ γ ∈ U ∧ IsNonneg γ}

theorem root_self {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) : CoxeterMatrix.geometricForm M γ γ = 1 := by
  obtain ⟨w, k, rfl⟩ := hγ
  rw [F26.Glue.geometricForm_geometricRepresentation, F26.Glue.geometricForm_simpleRoot_self]

theorem refl_root {γ x : B →₀ ℝ} (hγ : γ ∈ roots cs) (hx : x ∈ roots cs) :
    x - (2 * CoxeterMatrix.geometricForm M γ x) • γ ∈ roots cs := by
  obtain ⟨w, k, rfl⟩ := hγ
  have hinv : CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot k)) x =
      CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs w⁻¹ x) := by
    have := F26.Glue.geometricForm_geometricRepresentation cs w (simpleRoot k)
      (CoxeterSystem.geometricRepresentation cs w⁻¹ x)
    rwa [F26.Glue.geometricRepresentation_apply_inv_apply] at this
  have h := F26.Glue.geometricRepresentation_mem_roots cs (w * cs.simple k * w⁻¹) hx
  have e : CoxeterSystem.geometricRepresentation cs (w * cs.simple k * w⁻¹) x =
      x - (2 * CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot k)) x) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot k) := by
    rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply,
      F26.Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
      F26.Glue.geometricRepresentation_apply_inv_apply, hinv]
  rwa [e] at h

theorem pos_or_neg {ρ : B →₀ ℝ} (hρ : ρ ∈ roots cs) : IsNonneg ρ ∨ IsNonneg (-ρ) := by
  rcases (F26.Glue.root_nonneg_or_nonpos cs ρ hρ).1 with h | h
  · exact Or.inl h
  · exact Or.inr (fun k => by simpa using h k)

theorem pos_rep {U : Submodule ℝ (B →₀ ℝ)} {ρ : B →₀ ℝ} (hρ : ρ ∈ roots cs) (hU : ρ ∈ U) :
    ∃ ρ', ρ' ∈ PosIn cs U ∧ (ρ' = ρ ∨ ρ' = -ρ) := by
  rcases pos_or_neg hρ with h | h
  · exact ⟨ρ, ⟨hρ, hU, h⟩, Or.inl rfl⟩
  · exact ⟨-ρ, ⟨(F26.Glue.neg_mem_roots_iff cs ρ).2 hρ, U.neg_mem hU, h⟩, Or.inr rfl⟩

theorem prop_eq {b γ : B →₀ ℝ} {c : ℝ} (hb : b ∈ roots cs) (hγ : γ ∈ roots cs) (hc : 0 ≤ c)
    (h : γ = c • b) : γ = b := by
  have h1 := root_self hγ
  have h2 := root_self hb
  rw [h] at h1
  simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, h2] at h1
  have hcc : c * c = 1 := by linarith
  have hc1 : c = 1 := by
    rcases mul_self_eq_one_iff.1 hcc with h' | h'
    · exact h'
    · linarith
  rw [h, hc1, one_smul]

theorem plane_span (U : Submodule ℝ (B →₀ ℝ)) (hU : Module.finrank ℝ U = 2) {α β : B →₀ ℝ}
    (hα : α ∈ U) (hβ : β ∈ U) (hli : LinearIndependent ℝ ![α, β]) :
    ∀ u ∈ U, ∃ x y : ℝ, u = x • α + y • β := by
  intro u hu
  have key : ¬ LinearIndependent ℝ ![α, β, u] := by
    intro h
    have hrange : Set.range ![α, β, u] ⊆ (U : Set (B →₀ ℝ)) := by
      rintro _ ⟨k, rfl⟩
      match k with
      | 0 => exact hα
      | 1 => exact hβ
      | 2 => exact hu
    have hle : Submodule.span ℝ (Set.range ![α, β, u]) ≤ U := Submodule.span_le.2 hrange
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card h, hU, Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 key
  rw [Fin.sum_univ_three] at hg
  have h3 : g 0 • α + g 1 • β + g 2 • u = 0 := by simpa using hg
  by_cases h2 : g 2 = 0
  · rw [h2, zero_smul, add_zero] at h3
    have h01 := (LinearIndependent.pair_iff.1 hli) (g 0) (g 1) h3
    exfalso
    have hall : ∀ k : Fin 3, g k = 0 := by
      intro k
      match k with
      | 0 => exact h01.1
      | 1 => exact h01.2
      | 2 => exact h2
    exact hi0 (hall i0)
  · refine ⟨-(g 0) / g 2, -(g 1) / g 2, ?_⟩
    apply smul_right_injective (B →₀ ℝ) h2
    simp only [smul_add, smul_smul]
    have c1 : g 2 * (-(g 0) / g 2) = -(g 0) := by field_simp
    have c2 : g 2 * (-(g 1) / g 2) = -(g 1) := by field_simp
    rw [c1, c2, neg_smul, neg_smul, ← neg_add, eq_neg_iff_add_eq_zero, add_comm]
    exact h3

theorem exists_ij {α β : B →₀ ℝ} (hα0 : α ≠ 0) (hli : LinearIndependent ℝ ![α, β]) :
    ∃ i j : B, α i * β j - α j * β i ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hα0 (Finsupp.ext h)
  refine ⟨i, ?_⟩
  by_contra hall
  push_neg at hall
  have h0 := (LinearIndependent.pair_iff.1 hli) (β i / α i) (-1) (by
    ext j
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
    have := hall j
    field_simp
    linarith)
  norm_num at h0

theorem zero2 {U : Submodule ℝ (B →₀ ℝ)} {α β : B →₀ ℝ}
    (hspan : ∀ u ∈ U, ∃ x y : ℝ, u = x • α + y • β) {i j : B}
    (hD : α i * β j - α j * β i ≠ 0) : Zero2 U i j := by
  intro u hu hi hj
  obtain ⟨x, y, rfl⟩ := hspan u hu
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hi hj
  have hx : x * (α i * β j - α j * β i) = 0 := by linear_combination β j * hi - β i * hj
  have hy : y * (α i * β j - α j * β i) = 0 := by linear_combination α i * hj - α j * hi
  have hx' : x = 0 := (mul_eq_zero.1 hx).resolve_right hD
  have hy' : y = 0 := (mul_eq_zero.1 hy).resolve_right hD
  rw [hx', hy']
  simp

theorem comb {U : Submodule ℝ (B →₀ ℝ)} {i j : B} (hz : Zero2 U i j) {b1 b2 γ : B →₀ ℝ}
    (hb1 : b1 ∈ U) (hb2 : b2 ∈ U) (hγ : γ ∈ U) (hD : b1 i * b2 j - b1 j * b2 i ≠ 0) :
    ∃ c1 c2 : ℝ, γ = c1 • b1 + c2 • b2 ∧
      c1 * (b1 i * b2 j - b1 j * b2 i) = γ i * b2 j - γ j * b2 i ∧
      c2 * (b1 i * b2 j - b1 j * b2 i) = b1 i * γ j - b1 j * γ i := by
  have hc : (b1 i * b2 j - b1 j * b2 i) * (b1 i * b2 j - b1 j * b2 i)⁻¹ = 1 := mul_inv_cancel₀ hD
  refine ⟨(γ i * b2 j - γ j * b2 i) * (b1 i * b2 j - b1 j * b2 i)⁻¹,
    (b1 i * γ j - b1 j * γ i) * (b1 i * b2 j - b1 j * b2 i)⁻¹, ?_, ?_, ?_⟩
  · have hr : γ - (((γ i * b2 j - γ j * b2 i) * (b1 i * b2 j - b1 j * b2 i)⁻¹) • b1 +
        ((b1 i * γ j - b1 j * γ i) * (b1 i * b2 j - b1 j * b2 i)⁻¹) • b2) = 0 := by
      apply hz _ (U.sub_mem hγ (U.add_mem (U.smul_mem _ hb1) (U.smul_mem _ hb2)))
      · simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        linear_combination (-(γ i)) * hc
      · simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        linear_combination (-(γ j)) * hc
    exact sub_eq_zero.1 hr
  · linear_combination (γ i * b2 j - γ j * b2 i) * hc
  · linear_combination (b1 i * γ j - b1 j * γ i) * hc

end Basic

end HXG1Aux

namespace HXG1Aux

open F26

section Plane

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem extremal [Finite W] {U : Submodule ℝ (B →₀ ℝ)} {i j : B} (hz : Zero2 U i j)
    {α' β' : B →₀ ℝ} (hα : α' ∈ PosIn cs U) (hβ : β' ∈ PosIn cs U)
    (hdet : α' i * β' j - α' j * β' i ≠ 0) :
    ∃ b1 b2 : B →₀ ℝ, b1 ∈ PosIn cs U ∧ b2 ∈ PosIn cs U ∧ 0 < b1 i * b2 j - b1 j * b2 i ∧
      ∀ γ ∈ PosIn cs U, 0 ≤ b1 i * γ j - b1 j * γ i ∧ 0 ≤ γ i * b2 j - γ j * b2 i := by
  have hfin : (PosIn cs U).Finite :=
    (F26.Glue.positiveRoots_finite cs).subset (fun γ h => ⟨h.1, h.2.2⟩)
  have hpos : ∀ γ ∈ PosIn cs U, 0 < γ i + γ j := by
    intro γ hγ
    by_contra hcon
    have hle := not_lt.mp hcon
    have h0 : γ i = 0 := le_antisymm (by linarith [hγ.2.2 j]) (hγ.2.2 i)
    have h1 : γ j = 0 := le_antisymm (by linarith [hγ.2.2 i]) (hγ.2.2 j)
    have hg : γ = 0 := hz γ hγ.2.1 h0 h1
    have := root_self hγ.1
    rw [hg] at this
    simp at this
  obtain ⟨b1, hb1, hmin⟩ := Set.exists_min_image (PosIn cs U)
    (fun γ : B →₀ ℝ => γ j / (γ i + γ j)) hfin ⟨α', hα⟩
  obtain ⟨b2, hb2, hmax⟩ := Set.exists_min_image (PosIn cs U)
    (fun γ : B →₀ ℝ => -(γ j / (γ i + γ j))) hfin ⟨α', hα⟩
  have h1 : ∀ γ ∈ PosIn cs U, 0 ≤ b1 i * γ j - b1 j * γ i := by
    intro γ hγ
    have h : b1 j / (b1 i + b1 j) ≤ γ j / (γ i + γ j) := hmin γ hγ
    rw [div_le_div_iff₀ (hpos b1 hb1) (hpos γ hγ)] at h
    nlinarith
  have h2 : ∀ γ ∈ PosIn cs U, 0 ≤ γ i * b2 j - γ j * b2 i := by
    intro γ hγ
    have h : -(b2 j / (b2 i + b2 j)) ≤ -(γ j / (γ i + γ j)) := hmax γ hγ
    have h' : γ j / (γ i + γ j) ≤ b2 j / (b2 i + b2 j) := by linarith
    rw [div_le_div_iff₀ (hpos γ hγ) (hpos b2 hb2)] at h'
    nlinarith
  refine ⟨b1, b2, hb1, hb2, ?_, fun γ hγ => ⟨h1 γ hγ, h2 γ hγ⟩⟩
  refine lt_of_le_of_ne (h1 b2 hb2) (fun h0 => hdet ?_)
  have hk : b2 j / (b2 i + b2 j) = b1 j / (b1 i + b1 j) := by
    rw [div_eq_div_iff (hpos b2 hb2).ne' (hpos b1 hb1).ne']
    linarith
  have hmaxa : α' j / (α' i + α' j) ≤ b2 j / (b2 i + b2 j) := by
    have := hmax α' hα
    have h' : -(b2 j / (b2 i + b2 j)) ≤ -(α' j / (α' i + α' j)) := this
    linarith
  have hmaxb : β' j / (β' i + β' j) ≤ b2 j / (b2 i + b2 j) := by
    have := hmax β' hβ
    have h' : -(b2 j / (b2 i + b2 j)) ≤ -(β' j / (β' i + β' j)) := this
    linarith
  have ka : α' j / (α' i + α' j) = b1 j / (b1 i + b1 j) :=
    le_antisymm (le_trans hmaxa hk.le) (hmin α' hα)
  have kb : β' j / (β' i + β' j) = b1 j / (b1 i + b1 j) :=
    le_antisymm (le_trans hmaxb hk.le) (hmin β' hβ)
  rw [← kb, div_eq_div_iff (hpos α' hα).ne' (hpos β' hβ).ne'] at ka
  linarith

theorem basic_aux [Finite W] {U : Submodule ℝ (B →₀ ℝ)} {i j : B} {b : B →₀ ℝ} (hb : b ∈ PosIn cs U)
    (p q : ℝ) (hb0 : p * b j - q * b i = 0)
    (hnn : ∀ β ∈ PosIn cs U, 0 ≤ p * β j - q * β i)
    (hpar : ∀ β ∈ PosIn cs U, p * β j - q * β i = 0 → β = b) :
    G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} b := by
  refine ⟨⟨hb.1, hb.2.1⟩, ⟨hb.1, hb.2.2⟩, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  have hTP : ∀ β ∈ T, β ∈ PosIn cs U :=
    fun β hβ => ⟨(hT β hβ).1.1, (hT β hβ).1.2, (hT β hβ).2.1.2⟩
  have h0 : p * (∑ β ∈ T, c β • β) j - q * (∑ β ∈ T, c β • β) i = 0 := by
    rw [← hsum]; exact hb0
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h0
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at h0
  have hs : ∑ β ∈ T, c β * (p * β j - q * β i) = 0 := by
    rw [← h0]
    apply Finset.sum_congr rfl
    intro β _
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun β hβ => mul_nonneg (hT β hβ).2.2.2 (hnn β (hTP β hβ)))).1 hs
  have hc0 : ∀ β ∈ T, c β = 0 := by
    intro β hβ
    rcases mul_eq_zero.1 (hz β hβ) with h | h
    · exact h
    · exact absurd (hpar β (hTP β hβ) h) (hT β hβ).2.2.1
  have hb00 : b = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero (fun β hβ => by rw [hc0 β hβ, zero_smul])
  have h1 := root_self hb.1
  rw [hb00] at h1
  simp at h1

theorem plane_core [Finite W] {U : Submodule ℝ (B →₀ ℝ)} {i j : B} (hz : Zero2 U i j)
    {α' β' : B →₀ ℝ} (hα : α' ∈ PosIn cs U) (hβ : β' ∈ PosIn cs U)
    (hdet : α' i * β' j - α' j * β' i ≠ 0)
    (hnb : ∃ γ, G1.IsNonBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} γ) :
    ∃ b1 b2 : B →₀ ℝ, b1 ∈ PosIn cs U ∧ b2 ∈ PosIn cs U ∧ b1 ≠ b2 ∧
      (∀ γ, G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} γ ↔ γ = b1 ∨ γ = b2) ∧
      CoxeterMatrix.geometricForm M b1 b2 < 0 ∧ (∀ u ∈ U, ∃ x y : ℝ, u = x • b1 + y • b2) := by
  obtain ⟨b1, b2, hb1, hb2, hD, hext⟩ := extremal hz hα hβ hdet
  have hDne : b1 i * b2 j - b1 j * b2 i ≠ 0 := hD.ne'
  have hcomb : ∀ γ ∈ U, ∃ c1 c2 : ℝ, γ = c1 • b1 + c2 • b2 ∧
      c1 * (b1 i * b2 j - b1 j * b2 i) = γ i * b2 j - γ j * b2 i ∧
      c2 * (b1 i * b2 j - b1 j * b2 i) = b1 i * γ j - b1 j * γ i :=
    fun γ hγ => comb hz hb1.2.1 hb2.2.1 hγ hDne
  have hb12 : b1 ≠ b2 := by
    intro h
    rw [← h] at hD
    nlinarith [hD]
  have hnn : ∀ x : ℝ, 0 ≤ x * (b1 i * b2 j - b1 j * b2 i) → 0 ≤ x := by
    intro x hx
    by_contra h
    push_neg at h
    nlinarith [mul_neg_of_neg_of_pos h hD]
  have hpc : ∀ γ ∈ PosIn cs U, ∃ c1 c2 : ℝ, γ = c1 • b1 + c2 • b2 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧
      c1 * (b1 i * b2 j - b1 j * b2 i) = γ i * b2 j - γ j * b2 i ∧
      c2 * (b1 i * b2 j - b1 j * b2 i) = b1 i * γ j - b1 j * γ i := by
    intro γ hγ
    obtain ⟨c1, c2, he, e1, e2⟩ := hcomb γ hγ.2.1
    refine ⟨c1, c2, he, hnn c1 ?_, hnn c2 ?_, e1, e2⟩
    · rw [e1]; exact (hext γ hγ).2
    · rw [e2]; exact (hext γ hγ).1
  have par1 : ∀ β ∈ PosIn cs U, b1 i * β j - b1 j * β i = 0 → β = b1 := by
    intro β hβ h0
    obtain ⟨c1, c2, he, hc1, hc2, e1, e2⟩ := hpc β hβ
    have hc2z : c2 = 0 := by
      have : c2 * (b1 i * b2 j - b1 j * b2 i) = 0 := by rw [e2]; exact h0
      exact (mul_eq_zero.1 this).resolve_right hDne
    rw [hc2z, zero_smul, add_zero] at he
    exact prop_eq hb1.1 hβ.1 hc1 he
  have par2 : ∀ β ∈ PosIn cs U, β i * b2 j - β j * b2 i = 0 → β = b2 := by
    intro β hβ h0
    obtain ⟨c1, c2, he, hc1, hc2, e1, e2⟩ := hpc β hβ
    have hc1z : c1 = 0 := by
      have : c1 * (b1 i * b2 j - b1 j * b2 i) = 0 := by rw [e1]; exact h0
      exact (mul_eq_zero.1 this).resolve_right hDne
    rw [hc1z, zero_smul, zero_add] at he
    exact prop_eq hb2.1 hβ.1 hc2 he
  have basic1 : G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} b1 :=
    basic_aux (i := i) (j := j) hb1 (b1 i) (b1 j) (by ring)
      (fun β hβ => (hext β hβ).1) par1
  have basic2 : G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} b2 :=
    basic_aux (i := i) (j := j) hb2 (-(b2 i)) (-(b2 j)) (by ring)
      (fun β hβ => by nlinarith [(hext β hβ).2])
      (fun β hβ h => par2 β hβ (by linarith))
  have hbasic : ∀ γ, G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} γ ↔ γ = b1 ∨ γ = b2 := by
    intro γ
    constructor
    · intro hγ
      by_contra hne
      push_neg at hne
      have hγP : γ ∈ PosIn cs U := ⟨hγ.1.1, hγ.1.2, hγ.2.1.2⟩
      obtain ⟨c1, c2, he, hc1, hc2, -, -⟩ := hpc γ hγP
      apply hγ.2.2
      classical
      refine ⟨{b1, b2}, fun β => if β = b1 then c1 else c2, ?_, ?_⟩
      · intro β hβ
        rw [Finset.mem_insert, Finset.mem_singleton] at hβ
        rcases hβ with h | h
        · rw [h]
          exact ⟨⟨hb1.1, hb1.2.1⟩, ⟨hb1.1, hb1.2.2⟩, hne.1.symm, by simp [hc1]⟩
        · rw [h]
          exact ⟨⟨hb2.1, hb2.2.1⟩, ⟨hb2.1, hb2.2.2⟩, hne.2.symm, by simp [hb12.symm, hc2]⟩
      · rw [Finset.sum_pair hb12]
        simpa [hb12.symm] using he
    · rintro (h | h)
      · rw [h]; exact basic1
      · rw [h]; exact basic2
  have hsign : ∀ r ∈ roots cs, r ∈ U →
      0 ≤ r i * b2 j - r j * b2 i ∨ b1 i * r j - b1 j * r i ≤ 0 := by
    intro r hr hrU
    rcases pos_or_neg hr with h | h
    · exact Or.inl (hext r ⟨hr, hrU, h⟩).2
    · right
      have := (hext (-r) ⟨(F26.Glue.neg_mem_roots_iff cs r).2 hr, U.neg_mem hrU, h⟩).1
      simp only [Finsupp.neg_apply] at this
      linarith
  have hsignG : ∀ γ ∈ roots cs, γ ∈ U →
      0 ≤ (γ i * b2 j - γ j * b2 i) - 2 * CoxeterMatrix.geometricForm M b1 γ *
        (b1 i * b2 j - b1 j * b2 i) ∨ b1 i * γ j - b1 j * γ i ≤ 0 := by
    intro γ hγ hγU
    have hr := refl_root hb1.1 hγ
    have hrU : γ - (2 * CoxeterMatrix.geometricForm M b1 γ) • b1 ∈ U :=
      U.sub_mem hγU (U.smul_mem _ hb1.2.1)
    rcases hsign _ hr hrU with h | h
    · left
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h
      nlinarith [h]
    · right
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h
      nlinarith [h]
  have hg0 : CoxeterMatrix.geometricForm M b1 b2 ≤ 0 := by
    rcases hsignG b2 hb2.1 hb2.2.1 with h | h
    · by_contra hg
      push_neg at hg
      nlinarith [mul_pos hg hD]
    · nlinarith [hD]
  obtain ⟨γ0, hγ0Ψ, hγ0pos, hγ0nb⟩ := hnb
  have hne0 : γ0 ≠ b1 ∧ γ0 ≠ b2 := by
    constructor
    · intro h; exact hγ0nb ((hbasic γ0).2 (Or.inl h))
    · intro h; exact hγ0nb ((hbasic γ0).2 (Or.inr h))
  have hγ0P : γ0 ∈ PosIn cs U := ⟨hγ0Ψ.1, hγ0Ψ.2, hγ0pos.2⟩
  obtain ⟨c1, c2, he, hc1, hc2, e1, e2⟩ := hpc γ0 hγ0P
  have hc1p : 0 < c1 := by
    rcases hc1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, zero_add] at he
      exact hne0.2 (prop_eq hb2.1 hγ0P.1 hc2 he)
  have hc2p : 0 < c2 := by
    rcases hc2.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, add_zero] at he
      exact hne0.1 (prop_eq hb1.1 hγ0P.1 hc1 he)
  have hG : CoxeterMatrix.geometricForm M b1 γ0 =
      c1 + c2 * CoxeterMatrix.geometricForm M b1 b2 := by
    have e := congrArg (CoxeterMatrix.geometricForm M b1) he
    rw [map_add, map_smul, map_smul, root_self hb1.1] at e
    simpa using e
  have hg1 : CoxeterMatrix.geometricForm M b1 b2 ≠ 0 := by
    intro hg
    rcases hsignG γ0 hγ0P.1 hγ0P.2.1 with h | h
    · rw [← e1, hG, hg] at h
      nlinarith [mul_pos hc1p hD]
    · nlinarith [mul_pos hc2p hD, e2]
  refine ⟨b1, b2, hb1, hb2, hb12, hbasic, lt_of_le_of_ne hg0 hg1, ?_⟩
  intro u hu
  obtain ⟨x, y, hxy, -, -⟩ := hcomb u hu
  exact ⟨x, y, hxy⟩

end Plane

end HXG1Aux

namespace HXG1Aux

open F26

section Reach

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem adj_of_form {j l : B}
    (h : CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot l) ≠ 0) :
    j = l ∨ (coxeterGraph M).Adj j l := by
  by_cases hjl : j = l
  · exact Or.inl hjl
  · right
    have hM : M j l ≠ 2 := by
      intro h2
      apply h
      rw [F26.Glue.geometricForm_simpleRoot_simpleRoot, h2]
      norm_num [Real.cos_pi_div_two]
    unfold coxeterGraph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hjl, Or.inl hM⟩

theorem reach_act (k0 : B) (w : W) : ∀ v : B →₀ ℝ,
    (∀ i, v i ≠ 0 → (coxeterGraph M).Reachable k0 i) →
    ∀ i, CoxeterSystem.geometricRepresentation cs w v i ≠ 0 → (coxeterGraph M).Reachable k0 i := by
  refine cs.simple_induction_left (p := fun w => ∀ v : B →₀ ℝ,
    (∀ i, v i ≠ 0 → (coxeterGraph M).Reachable k0 i) →
    ∀ i, CoxeterSystem.geometricRepresentation cs w v i ≠ 0 → (coxeterGraph M).Reachable k0 i) w ?_ ?_
  · intro v hv i hi
    rw [F26.Glue.geometricRepresentation_one_apply] at hi
    exact hv i hi
  · intro w k ih v hv i hi
    have hu := ih v hv
    rw [F26.Glue.geometricRepresentation_mul_apply,
      F26.Glue.geometricRepresentation_simple_apply] at hi
    generalize CoxeterSystem.geometricRepresentation cs w v = u at hu hi
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hi
    by_cases hik : i = k
    · subst hik
      by_cases ht : CoxeterMatrix.geometricForm M (simpleRoot i) u = 0
      · simp [ht] at hi
        exact hu i hi
      · have hs : ∑ j ∈ u.support, u j * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) ≠ 0 := by
          rw [← F26.Glue.form_eq_sum, F26.Glue.geometricForm_comm]
          exact ht
        obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        have hjr := hu j (Finsupp.mem_support_iff.1 hj)
        have hG : CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) ≠ 0 :=
          fun h => hjne (by rw [h, mul_zero])
        rcases adj_of_form hG with h | h
        · rw [← h]; exact hjr
        · exact hjr.trans h.reachable
    · have h0 : simpleRoot k i = 0 := F26.Glue.simpleRoot_apply_of_ne hik
      rw [h0, mul_zero, sub_zero] at hi
      exact hu i hi

theorem root_reach {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) :
    ∃ k0 : B, ∀ i, γ i ≠ 0 → (coxeterGraph M).Reachable k0 i := by
  obtain ⟨w, k, rfl⟩ := hγ
  refine ⟨k, reach_act (cs := cs) k w (simpleRoot k) ?_⟩
  intro i hi
  have hki : k = i := by
    by_contra h
    apply hi
    simp [simpleRoot, Finsupp.single_apply, h]
  subst hki
  exact SimpleGraph.Reachable.refl _

theorem join_reach {b1 b2 : B →₀ ℝ} {k1 k2 : B}
    (hne : CoxeterMatrix.geometricForm M b1 b2 ≠ 0)
    (h1 : ∀ i, b1 i ≠ 0 → (coxeterGraph M).Reachable k1 i)
    (h2 : ∀ i, b2 i ≠ 0 → (coxeterGraph M).Reachable k2 i) :
    ∀ i, b2 i ≠ 0 → (coxeterGraph M).Reachable k1 i := by
  have hs : ∑ j ∈ b1.support, b1 j * CoxeterMatrix.geometricForm M (simpleRoot j) b2 ≠ 0 := by
    rw [← F26.Glue.form_eq_sum]
    exact hne
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hj1 := h1 j (Finsupp.mem_support_iff.1 hj)
  have hG : CoxeterMatrix.geometricForm M (simpleRoot j) b2 ≠ 0 :=
    fun h => hjne (by rw [h, mul_zero])
  have hs2 : ∑ l ∈ b2.support, b2 l * CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot j) ≠ 0 := by
    rw [← F26.Glue.form_eq_sum, F26.Glue.geometricForm_comm]
    exact hG
  obtain ⟨l, hl, hlne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs2
  have hl2 := h2 l (Finsupp.mem_support_iff.1 hl)
  have hGl : CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot j) ≠ 0 :=
    fun h => hlne (by rw [h, mul_zero])
  have hjl : (coxeterGraph M).Reachable j l := by
    rcases adj_of_form hGl with h | h
    · subst h
      exact SimpleGraph.Reachable.refl _
    · exact h.reachable.symm
  intro i hi
  exact hj1.trans (hjl.trans (hl2.symm.trans (h2 i hi)))

end Reach

end HXG1Aux

namespace HXG1Aux

section Ord

theorem restrict_pos {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') (i0 : B) (e' : B' → B)
    (he : Function.Injective e') (hrange : ∀ k, k ≠ i0 ↔ ∃ k', e' k' = k)
    (hM : ∀ k l, M' k l = M (e' k) (e' l))
    {γ : B →₀ ℝ} (hγ : γ ∈ F16.positiveRoots cs) (hi : γ i0 = 0) :
    ∃ g' ∈ F16.positiveRoots cs', Finsupp.mapDomain e' g' = γ := by
  have ha : γ ∈ F16.aPos cs := (F16.CpfApi.mem_aPos cs γ).2 (Or.inl hγ)
  obtain ⟨b', hb', hbe⟩ := (F49.ParaApi.aPos_restrict_iff cs i0 cs' e' he hrange hM γ ha).1 hi
  refine ⟨b', ⟨HXF1CAux.aPos_root hb', fun k => ?_⟩, hbe⟩
  have := Finsupp.mapDomain_apply_of_injective he b' k
  rw [hbe] at this
  rw [← this]
  exact hγ.2 (e' k)

theorem eord_gen : ∀ (n : ℕ) (B W : Type) [Fintype B] [Group W] [Finite W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (o : Bool), Fintype.card B = n →
    ∀ (b1 b2 : B →₀ ℝ), b1 ∈ F16.positiveRoots cs → b2 ∈ F16.positiveRoots cs → b1 ≠ b2 →
      E1.Eform χ o b1 b2 + E1.Eform χ o b2 b1 < 0 →
      ∀ k0 : B, (∀ i, b1 i ≠ 0 → (F16.coxeterGraph M).Reachable k0 i) →
        (∀ i, b2 i ≠ 0 → (F16.coxeterGraph M).Reachable k0 i) →
        0 ≤ E1.Eform χ o b1 b2 ∨ 0 ≤ E1.Eform χ o b2 b1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ _ M cs χ o hn b1 b2 hb1 hb2 hne hsum k0 hr1 hr2
    by_cases hall : ∀ i, (F16.coxeterGraph M).Reachable k0 i
    · -- connected: layers
      haveI : Nonempty B := ⟨k0⟩
      have hirr : F26.IsIrreducible M :=
        ⟨inferInstance, ⟨fun a b => (hall a).symm.trans (hall b)⟩⟩
      let χ26 : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
      have hb1' : b1 ∈ F26.positiveRoots cs := hb1
      have hb2' : b2 ∈ F26.positiveRoots cs := hb2
      obtain ⟨-, -, hlay, -⟩ := LYR.unitProof_LYR B W M cs hirr χ26 o
      obtain ⟨s, hs, -⟩ := hlay b1 hb1'
      obtain ⟨t, ht, -⟩ := hlay b2 hb2'
      have hw4e := (W4E.unitProof_W4E B W M cs hirr χ26 o).2.1
      have hE2 := E2.unitProof_E2 B W M cs hirr χ26 o
      have hpart := HXE1Aux.partA χ o b1 b2
      rcases lt_trichotomy s t with hst | hst | hst
      · left
        exact (hE2 b1 hb1' b2 hb2' hne s t hs ht hst.le).1
      · exfalso
        subst hst
        have h0 := hw4e b1 b2 s hs ht hne
        have h2 : E1.formP M b1 b2 = 0 := by
          unfold E1.formP
          have : F16.CoxeterMatrix.geometricForm M b1 b2 = 0 := h0
          rw [this, mul_zero]
        linarith
      · right
        exact (hE2 b2 hb2' b1 hb1' hne.symm t s ht hs hst.le).1
    · -- reducible: delete a node outside the component
      push_neg at hall
      obtain ⟨i0, hi0⟩ := hall
      have hz1 : b1 i0 = 0 := by
        by_contra h; exact hi0 (hr1 i0 h)
      have hz2 : b2 i0 = 0 := by
        by_contra h; exact hi0 (hr2 i0 h)
      refine F60.Rot.exists_link cs χ i0 _ ?_
      intro B' W' _ _ _ M' cs' χ' e' ι he hrange hM hc _ hιs hcard
      obtain ⟨b1', hb1', hbe1⟩ := restrict_pos cs cs' i0 e' he hrange hM hb1 hz1
      obtain ⟨b2', hb2', hbe2⟩ := restrict_pos cs cs' i0 e' he hrange hM hb2 hz2
      have hno : ∀ x, (F16.coxeterGraph M).Reachable k0 x → x ≠ i0 :=
        fun x hx h => hi0 (h ▸ hx)
      obtain ⟨k0', hk0'⟩ := (hrange k0).1 (hno k0 (SimpleGraph.Reachable.refl _))
      have htr : ∀ x, (F16.coxeterGraph M).Reachable k0 x → ∀ k', e' k' = x →
          (F16.coxeterGraph M').Reachable k0' k' := by
        intro x hx
        rw [SimpleGraph.reachable_iff_reflTransGen] at hx
        induction hx with
        | refl =>
          intro k' hk'
          have : k' = k0' := he (hk'.trans hk0'.symm)
          subst this
          exact SimpleGraph.Reachable.refl _
        | @tail b c hab hbc ihb =>
          intro k' hk'
          have hbr : (F16.coxeterGraph M).Reachable k0 b :=
            (SimpleGraph.reachable_iff_reflTransGen _ _).2 hab
          obtain ⟨kb, hkb⟩ := (hrange b).1 (hno b hbr)
          have hbc' := hbc
          unfold F16.coxeterGraph at hbc'
          rw [SimpleGraph.fromRel_adj] at hbc'
          have hadj : (F16.coxeterGraph M').Adj kb k' := by
            unfold F16.coxeterGraph
            rw [SimpleGraph.fromRel_adj]
            refine ⟨?_, ?_⟩
            · intro hkk
              apply hbc'.1
              rw [← hkb, ← hk', hkk]
            · rcases hbc'.2 with h | h
              · left
                show M' kb k' ≠ 2
                rw [hM, hkb, hk']
                exact h
              · right
                show M' k' kb ≠ 2
                rw [hM, hkb, hk']
                exact h
          exact (ihb kb hkb).trans hadj.reachable
      have hne' : b1' ≠ b2' := by
        intro h
        apply hne
        rw [← hbe1, ← hbe2, h]
      have hsum' : E1.Eform χ' o b1' b2' + E1.Eform χ' o b2' b1' < 0 := by
        have hE := (E4A2.unitProof_E4A2 B W M cs χ B' W' M' cs' χ' e' he hM hc o).2.1
        rw [hE b1' b2', hE b2' b1', hbe1, hbe2]
        exact hsum
      have hres := ih (Fintype.card B') (by omega) B' W' M' cs' χ' o rfl b1' b2' hb1' hb2' hne' hsum'
        k0'
        (fun i' hi' => htr (e' i') (hr1 (e' i') (by
          have := Finsupp.mapDomain_apply_of_injective he b1' i'
          rw [hbe1] at this
          rw [this]; exact hi')) i' rfl)
        (fun i' hi' => htr (e' i') (hr2 (e' i') (by
          have := Finsupp.mapDomain_apply_of_injective he b2' i'
          rw [hbe2] at this
          rw [this]; exact hi')) i' rfl)
      have hE := (E4A2.unitProof_E4A2 B W M cs χ B' W' M' cs' χ' e' he hM hc o).2.1
      rw [hE b1' b2', hE b2' b1', hbe1, hbe2] at hres
      exact hres

end Ord

end HXG1Aux

theorem G1.unitProof_G1 : G1.UNIT_G1 := by
  intro B W _ M _ _ cs χ e Ψ hpl hnb
  obtain ⟨U, hU2, ⟨α, hα, β, hβ, hαU, hβU, hli⟩, hΨeq⟩ := hpl
  have hspan := HXG1Aux.plane_span U hU2 hαU hβU hli
  obtain ⟨i, j, hD⟩ := HXG1Aux.exists_ij (F26.Glue.root_ne_zero cs hα) hli
  have hz := HXG1Aux.zero2 hspan hD
  obtain ⟨α', hα', hαe⟩ := HXG1Aux.pos_rep (cs := cs) hα hαU
  obtain ⟨β', hβ', hβe⟩ := HXG1Aux.pos_rep (cs := cs) hβ hβU
  have hdet : α' i * β' j - α' j * β' i ≠ 0 := by
    rcases hαe with h1 | h1 <;> rcases hβe with h2 | h2 <;> rw [h1, h2] <;>
      (try simp only [Finsupp.neg_apply]) <;> intro h <;> apply hD <;> linarith
  subst hΨeq
  obtain ⟨b1, b2, hb1, hb2, hb12, hbasic, hG, hspan2⟩ := HXG1Aux.plane_core hz hα' hβ' hdet hnb
  have hb1pos : b1 ∈ F26.positiveRoots cs := ⟨hb1.1, hb1.2.2⟩
  have hb2pos : b2 ∈ F26.positiveRoots cs := ⟨hb2.1, hb2.2.2⟩
  have hform : E1.formP M b1 b2 = 2 * F26.CoxeterMatrix.geometricForm M b1 b2 := rfl
  have hsumE : E1.Eform (F26.Glue.toF16 χ) e b1 b2 + E1.Eform (F26.Glue.toF16 χ) e b2 b1 < 0 := by
    rw [HXE1Aux.partA (F26.Glue.toF16 χ) e b1 b2, hform]
    linarith
  obtain ⟨k1, hk1⟩ := HXG1Aux.root_reach (cs := cs) hb1.1
  obtain ⟨k2, hk2⟩ := HXG1Aux.root_reach (cs := cs) hb2.1
  have hk21 : ∀ i, b2 i ≠ 0 → (F26.coxeterGraph M).Reachable k1 i :=
    HXG1Aux.join_reach hG.ne hk1 hk2
  have hord := HXG1Aux.eord_gen (Fintype.card B) B W M cs (F26.Glue.toF16 χ) e rfl b1 b2 hb1pos hb2pos
    hb12 hsumE k1 hk1 hk21
  have final : ∀ x y : B →₀ ℝ, ((x = b1 ∧ y = b2) ∨ (x = b2 ∧ y = b1)) →
      0 ≤ E1.Eform (F26.Glue.toF16 χ) e x y →
      ∃ β₁ β₂ : B →₀ ℝ, β₁ ≠ β₂ ∧
        (∀ γ, G1.IsBasic cs {γ | γ ∈ F26.roots cs ∧ γ ∈ U} γ ↔ γ = β₁ ∨ γ = β₂) ∧
        E1.Eform (F26.Glue.toF16 χ) e β₂ β₁ < 0 ∧ 0 ≤ E1.Eform (F26.Glue.toF16 χ) e β₁ β₂ ∧
        (∃ k : B, ∀ γ ∈ {γ | γ ∈ F26.roots cs ∧ γ ∈ U}, ∀ i : B, γ i ≠ 0 → (F26.coxeterGraph M).Reachable k i) ∧
        (F26.IsIrreducible M → ∀ s t : ℕ, W4B.IsLayer χ e β₁ s → W4B.IsLayer χ e β₂ t → s < t) := by
    intro x y hxy hxy0
    have hxyE : E1.Eform (F26.Glue.toF16 χ) e x y + E1.Eform (F26.Glue.toF16 χ) e y x < 0 := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hsumE
      · rw [h1, h2]; linarith
    have hxpos : x ∈ F26.positiveRoots cs ∧ y ∈ F26.positiveRoots cs := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨hb1pos, hb2pos⟩
      · rw [h1, h2]; exact ⟨hb2pos, hb1pos⟩
    have hxyne : x ≠ y := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hb12
      · rw [h1, h2]; exact hb12.symm
    have hGxy : F26.CoxeterMatrix.geometricForm M x y < 0 := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hG
      · rw [h1, h2, F26.Glue.geometricForm_comm]; exact hG
    refine ⟨x, y, hxyne, ?_, by linarith, hxy0, ?_, ?_⟩
    · intro γ
      rw [hbasic γ]
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    · refine ⟨k1, fun γ hγ i hi => ?_⟩
      obtain ⟨u, v, he⟩ := hspan2 γ hγ.2
      by_cases h1 : b1 i = 0
      · by_cases h2 : b2 i = 0
        · exfalso
          apply hi
          rw [he]
          simp [h1, h2]
        · exact hk21 i h2
      · exact hk1 i h1
    · intro hirr s t hs ht
      rcases lt_trichotomy s t with h | h | h
      · exact h
      · exfalso
        subst h
        have h0 : F26.CoxeterMatrix.geometricForm M x y = 0 :=
          (W4E.unitProof_W4E B W M cs hirr χ e).2.1 x y s hs ht hxyne
        linarith
      · exfalso
        have h0 := (E2.unitProof_E2 B W M cs hirr χ e y hxpos.2 x hxpos.1 hxyne.symm t s ht hs h.le).1
        linarith
  rcases hord with h | h
  · exact final b1 b2 (Or.inl ⟨rfl, rfl⟩) h
  · exact final b2 b1 (Or.inr ⟨rfl, rfl⟩) h
