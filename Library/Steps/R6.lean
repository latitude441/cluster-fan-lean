/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R2
public import Library.Steps.R3
public import Library.Steps.R5
public import Library.Steps.R4
public import Library.Steps.W2
public import Library.Steps.F2a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R6

open F26

/-- the relative interior of the cell of a free face `S` at `g`: -/
def CellInt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (g : W) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {y | ∃ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ R3.atoms χ e S, 0 < k o) ∧
    y = ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)}

/-- the cell of a free face `S` realised at `g`: the combinations `Σ_o k_o g M_o` over the atoms `o` of `S` with
all coefficients `k_o ≥ 0`. -/
def Cell {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (g : W) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {y | ∃ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ R3.atoms χ e S, 0 ≤ k o) ∧
    y = ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)}

/-- `v ∈ D_q` and `v = h y` for some
`h ∈ G` (this point is unique). -/
def IsHat {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q y v : B →₀ ℝ) : Prop :=
  v ∈ R2.Dq χ e q ∧ ∃ h ∈ R0B.Stab cs q, v = CoxeterSystem.geometricRepresentation cs h y

/-- the face of the fan of `Φ_q` with `y` in its relative interior: -/
noncomputable def FaceAt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q y : B →₀ ℝ) :
    Set (B →₀ ℝ) :=
  R5.FanFaceOf cs q (fun γ => SignType.sign (E1.formP M γ y))

/-- a chart cone: a face `C ⊆ L = Fix(-u)` of the fan of `Φ_q` with `Ĉ ⊆ C_0`, where `Ĉ = h⁻¹ C` for an `h ∈ G`
with `h⁻¹ C ⊆ D_q` (such an `h` exists and `Ĉ` does not depend on it). -/
def IsChartCone {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) : Prop :=
  R5.IsFanFace cs q C ∧ C ⊆ R0B.Lfix cs u ∧
    ∃ h ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs h⁻¹) '' C ⊆ R2.Dq χ e q ∧
      (CoxeterSystem.geometricRepresentation cs h⁻¹) '' C ⊆ R0.C0 χ e

/-- let `S` be a free face realised at `g ∈ G` and `y` a point
of the relative interior of its cell.  Then `ŷ = g⁻¹ y`, `g⁻¹ y ∈ C_0` and `S = S(g⁻¹ y)`; the face `B` of the fan of `Φ_q`
with `y` in its relative interior is a chart cone and contains the cell; and every free face `S'` realised at `g' ∈ G` with
`y` in the relative interior of its cell has `S' = S` and `g' λ_b = g λ_b` for all `b ∈ S`. -/
def UNIT_R6 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ S : Finset (B →₀ ℝ), R0.IsFree χ e S → ∀ g ∈ R0B.Stab cs q, R0B.IsRealised χ e u g S →
    ∀ y ∈ CellInt χ e g S,
      IsHat χ e q y (CoxeterSystem.geometricRepresentation cs g⁻¹ y) ∧
      CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R0.C0 χ e ∧
      G4.IsCarrier χ e (CoxeterSystem.geometricRepresentation cs g⁻¹ y) S ∧
      IsChartCone χ e q u (FaceAt cs q y) ∧
      Cell χ e g S ⊆ FaceAt cs q y ∧
      (∀ S' : Finset (B →₀ ℝ), R0.IsFree χ e S' → ∀ g' ∈ R0B.Stab cs q, R0B.IsRealised χ e u g' S' →
        y ∈ CellInt χ e g' S' →
          S' = S ∧ ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
            CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b))

end R6

namespace HXR6

open F26

section Gen

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem mnp {a k : ℝ} (hk : 0 ≤ k) (ha : a ≤ 0) : k * a ≤ 0 := by nlinarith

theorem sign_cases {ι : Type} (T : Finset ι) (a k c : ι → ℝ) (hk : ∀ o ∈ T, 0 < k o) (hc : ∀ o ∈ T, 0 ≤ c o)
    (ha : (∀ o ∈ T, 0 ≤ a o) ∨ (∀ o ∈ T, a o ≤ 0)) :
    (∑ o ∈ T, k o * a o = 0 → ∑ o ∈ T, c o * a o = 0) ∧
    (0 < ∑ o ∈ T, k o * a o → 0 ≤ ∑ o ∈ T, c o * a o) ∧
    (∑ o ∈ T, k o * a o < 0 → ∑ o ∈ T, c o * a o ≤ 0) := by
  rcases ha with ha | ha
  · refine ⟨fun h => ?_, fun _ => ?_, fun h => ?_⟩
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun o ho => mul_nonneg (hk o ho).le (ha o ho))).1 h
      refine Finset.sum_eq_zero (fun o ho => ?_)
      have h1 := h0 o ho
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hk o ho).ne'
      · rw [h2, mul_zero]
    · exact Finset.sum_nonneg (fun o ho => mul_nonneg (hc o ho) (ha o ho))
    · exfalso
      have := Finset.sum_nonneg (fun o ho => mul_nonneg (hk o ho).le (ha o ho))
      linarith
  · refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
    · have h0 := (Finset.sum_eq_zero_iff_of_nonpos (fun o ho => mnp (hk o ho).le (ha o ho))).1 h
      refine Finset.sum_eq_zero (fun o ho => ?_)
      have h1 := h0 o ho
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hk o ho).ne'
      · rw [h2, mul_zero]
    · exfalso
      have := Finset.sum_nonpos (fun o ho => mnp (hk o ho).le (ha o ho))
      linarith
    · exact Finset.sum_nonpos (fun o ho => mnp (hc o ho) (ha o ho))

theorem neg_phiq {q δ : B →₀ ℝ} (hδ : δ ∈ R0.PhiQ cs q) : -δ ∈ R0.PhiQ cs q := by
  obtain ⟨h1, h2⟩ := hδ
  exact ⟨(F26.Glue.neg_mem_roots_iff cs δ).2 h1, by rw [HXR4Aux.formP_neg_left, h2, neg_zero]⟩

theorem Dq_char (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) {q : B →₀ ℝ}
    (hq : R0.IsBlockVec χ e q) :
    ∃ rg ∈ R0.VQ cs q, (∀ γ ∈ R0.PhiQ cs q, E1.formP M γ rg ≠ 0) ∧
      ∀ x, x ∈ R2.Dq χ e q ↔ x ∈ R0.VQ cs q ∧ ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ rg → 0 ≤ E1.formP M γ x := by
  obtain ⟨⟨rg, hrgV, hreg, hPos, hDq⟩, -, -⟩ := R2.unitProof_R2 B W M cs hirr hcard χ e q hq
  refine ⟨rg, hrgV, hreg, fun x => ?_⟩
  rw [hDq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun γ hγ hp => h2 γ (by rw [hPos]; exact ⟨hγ, hp⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun γ hγ => by rw [hPos] at hγ; exact h2 γ hγ.1 hγ.2⟩

theorem dq_dich {q rg : B →₀ ℝ} (hreg : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ rg ≠ 0)
    {D : Set (B →₀ ℝ)}
    (hD : ∀ x, x ∈ D ↔ x ∈ R0.VQ cs q ∧ ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ rg → 0 ≤ E1.formP M γ x)
    {δ : B →₀ ℝ} (hδ : δ ∈ R0.PhiQ cs q) :
    (∀ x ∈ D, 0 ≤ E1.formP M δ x) ∨ (∀ x ∈ D, E1.formP M δ x ≤ 0) := by
  rcases lt_or_gt_of_ne (hreg δ hδ) with h | h
  · right
    intro x hx
    have h1 : 0 < E1.formP M (-δ) rg := by rw [HXR4Aux.formP_neg_left]; linarith
    have h2 := ((hD x).1 hx).2 (-δ) (neg_phiq hδ) h1
    rw [HXR4Aux.formP_neg_left] at h2
    linarith
  · left
    intro x hx
    exact ((hD x).1 hx).2 δ hδ h

theorem Dq_sum {q rg : B →₀ ℝ} {D : Set (B →₀ ℝ)}
    (hD : ∀ x, x ∈ D ↔ x ∈ R0.VQ cs q ∧ ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ rg → 0 ≤ E1.formP M γ x)
    {ι : Type} (T : Finset ι) (m : ι → B →₀ ℝ) (c : ι → ℝ) (hm : ∀ o ∈ T, m o ∈ D) (hc : ∀ o ∈ T, 0 ≤ c o) :
    ∑ o ∈ T, c o • m o ∈ D := by
  rw [hD]
  refine ⟨Submodule.sum_mem _ (fun o ho => Submodule.smul_mem _ _ ((hD _).1 (hm o ho)).1), fun γ hγ hp => ?_⟩
  rw [HXR5.fP_sum_right]
  exact Finset.sum_nonneg (fun o ho => mul_nonneg (hc o ho) (((hD _).1 (hm o ho)).2 γ hγ hp))

theorem C0_sum (χ : Bicolouring cs) (e : Bool) {ι : Type} (T : Finset ι) (m : ι → B →₀ ℝ) (c : ι → ℝ)
    (hm : ∀ o ∈ T, m o ∈ R0.C0 χ e) (hc : ∀ o ∈ T, 0 ≤ c o) : ∑ o ∈ T, c o • m o ∈ R0.C0 χ e := by
  classical
  refine Finset.sum_induction _ (fun x => x ∈ R0.C0 χ e) ?_ ?_ ?_
  · rintro a b ⟨t1, h1, rfl⟩ ⟨t2, h2, rfl⟩
    refine ⟨fun j => t1 j + t2 j, fun j => add_nonneg (h1 j) (h2 j), ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [add_smul]
  · exact ⟨fun _ => 0, fun _ => le_refl _, by simp⟩
  · intro o ho
    obtain ⟨t, ht, hm'⟩ := hm o ho
    refine ⟨fun j => c o * t j, fun j => mul_nonneg (hc o ho) (ht j), ?_⟩
    rw [hm', Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul]

theorem free_basic (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hfree : R0.IsFree χ e S) :
    (∀ b ∈ S, b ∈ F16.aPos cs) ∧ (∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S) ∧
    (∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = b) ∧
    (∀ b ∈ S, b ∈ positiveRoots cs) := by
  obtain ⟨hSg, hFS, hnJ⟩ := hfree
  have hsub : ∀ b ∈ S, b ∈ F16.aPos cs := fun b hb => HXR4Aux.gammaC_sub hSg hb
  have hclo : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S := by
    intro b hb
    have : E3A.Flab (Glue.toF16 χ) e b ∈ E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
    rw [hFS] at this
    exact this
  have hinv : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = b :=
    fun b hb => HXR4Aux.Flab_invol (Glue.toF16 χ) e (hsub b hb)
  refine ⟨hsub, hclo, hinv, fun b hb => ?_⟩
  refine HXR4Aux.pos_of_aPos (hsub b hb) (fun i hi => ?_)
  have hcase : χ.colour i = e ∨ χ.colour i = !e := by
    cases e <;> cases hc : χ.colour i <;> simp
  rcases hcase with h | h
  · rw [hi] at hb
    exact hnJ i h hb
  · rw [hi] at hb
    exact HXR4Aux.no_negJ' χ e hSg hclo h hb

open Classical in
theorem MoOf_eq (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) :
    R3.MoOf χ e ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) = R1.Mo χ e b := by
  unfold R3.MoOf R1.Mo
  by_cases h : E3A.Flab (Glue.toF16 χ) e b = b
  · rw [h]
    have h1 : ({b, b} : Finset (B →₀ ℝ)) = {b} := Finset.insert_eq_of_mem (Finset.mem_singleton_self b)
    rw [h1, Finset.card_singleton, Finset.sum_singleton]
    ext i
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    push_cast
    ring
  · rw [Finset.card_pair (Ne.symm h), Finset.sum_pair (Ne.symm h)]
    norm_num

theorem Mo_C0 (χ : Bicolouring cs) (e : Bool) {b : B →₀ ℝ} (hbA : b ∈ F16.aPos cs) (hb : b ∈ positiveRoots cs)
    (hbj : ¬ ∃ j : B, χ.colour j = e ∧ b = -simpleRoot j) : R1.Mo χ e b ∈ R0.C0 χ e := by
  obtain ⟨-, -, -, -, -, hF, -, hJ, -⟩ := W3.unitProof_W3 B W M cs (Glue.toF16 χ) e
  refine ⟨fun j => b j / 2, fun j => div_nonneg (hb.2 j) (by norm_num), ?_⟩
  have h1 : E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod e) (E1.lamP (Glue.toF16 χ) e b) := hF b hbA hbj
  unfold R1.Mo
  rw [h1, F26.Glue.prod_apply cs χ e (E1.lamP (Glue.toF16 χ) e b)]
  have hX : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e b)) • simpleRoot i =
      ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e), b i • simpleRoot i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h2 : 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) = b i :=
      hJ b i (Finset.mem_filter.mp hi).2
    rw [h2]
  rw [hX]
  have h3 : E1.lamP (Glue.toF16 χ) e b + -(E1.lamP (Glue.toF16 χ) e b - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e), b i • simpleRoot i) = ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e), b i • simpleRoot i := by
    abel
  rw [h3, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul]
  congr 1
  ring

theorem conj_Mo (χ : Bicolouring cs) (e : Bool) {u g : W} {S : Finset (B →₀ ℝ)}
    (hreal : R0B.IsRealised χ e u g S) (hclo : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S)
    (hinv : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = b) {b : B →₀ ℝ} (hb : b ∈ S) :
    CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (R1.Mo χ e b) = -R1.Mo χ e b := by
  have h1 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (E1.lamP (Glue.toF16 χ) e b) =
      -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) := hreal b hb
  have h2 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g)
      (E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) =
      -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) :=
    hreal _ (hclo b hb)
  rw [hinv b hb] at h2
  unfold R1.Mo
  rw [map_smul, map_add, h1, h2]
  ext i
  simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.neg_apply, smul_eq_mul]
  ring

open Classical in
theorem atoms_basic (χ : Bicolouring cs) (e : Bool) {u g : W} {S : Finset (B →₀ ℝ)} (hfree : R0.IsFree χ e S)
    (hreal : R0B.IsRealised χ e u g S) :
    ∀ o ∈ R3.atoms χ e S, ∃ b ∈ S, R3.MoOf χ e o = R1.Mo χ e b ∧ R1.Mo χ e b ∈ R0.C0 χ e ∧
      CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (R1.Mo χ e b) = -R1.Mo χ e b := by
  obtain ⟨hsub, hclo, hinv, hpos⟩ := free_basic χ e hfree
  intro o ho
  obtain ⟨b, hbS, -, hoeq⟩ := HXR3Aux.atom_rep χ e ho
  refine ⟨b, hbS, ?_, ?_, conj_Mo χ e hreal hclo hinv hbS⟩
  · rw [hoeq]
    exact MoOf_eq χ e b
  · refine Mo_C0 χ e (hsub b hbS) (hpos b hbS) ?_
    rintro ⟨j, hj, rfl⟩
    exact hfree.2.2 j hj hbS

end Gen

end HXR6

namespace HXR6

open F26

section Gen2

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem cell_data (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {u : W} (hu : R0B.IsElliptic cs q u) {S : Finset (B →₀ ℝ)}
    (hfree : R0.IsFree χ e S) {g : W} (hg : g ∈ R0B.Stab cs q) (hreal : R0B.IsRealised χ e u g S)
    {y : B →₀ ℝ} (hy : y ∈ R6.CellInt χ e g S) :
    CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R2.Dq χ e q ∧
    CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R0.C0 χ e ∧
    G4.IsCarrier χ e (CoxeterSystem.geometricRepresentation cs g⁻¹ y) S ∧
    CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (CoxeterSystem.geometricRepresentation cs g⁻¹ y) =
      -CoxeterSystem.geometricRepresentation cs g⁻¹ y ∧
    y ∈ R0B.Lfix cs u ∧ (∀ o ∈ R3.atoms χ e S, R3.MoOf χ e o ∈ R2.Dq χ e q) := by
  classical
  obtain ⟨k, hk, hyeq⟩ := hy
  obtain ⟨hsub, hclo, hinv, hpos⟩ := free_basic χ e hfree
  have hbas := atoms_basic (cs := cs) (u := u) (g := g) χ e hfree hreal
  have hC0o : ∀ o ∈ R3.atoms χ e S, R3.MoOf χ e o ∈ R0.C0 χ e := by
    intro o ho
    obtain ⟨b, _, h1, h2, _⟩ := hbas o ho
    rw [h1]
    exact h2
  have hcjo : ∀ o ∈ R3.atoms χ e S, CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (R3.MoOf χ e o) =
      -R3.MoOf χ e o := by
    intro o ho
    obtain ⟨b, _, h1, _, h3⟩ := hbas o ho
    rw [h1]
    exact h3
  have hvk : CoxeterSystem.geometricRepresentation cs g⁻¹ y = ∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o := by
    rw [hyeq, map_sum]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [map_smul, HXR5.rep_inv_rep]
  have hv0 : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R0.C0 χ e := by
    rw [hvk]
    exact C0_sum χ e (R3.atoms χ e S) (fun o => R3.MoOf χ e o) k hC0o (fun o ho => (hk o ho).le)
  have hvcar : G4.IsCarrier χ e (CoxeterSystem.geometricRepresentation cs g⁻¹ y) S := by
    rw [hvk]
    exact (R3.unitProof_R3 B W M cs hirr hcard χ e).2 S k hfree hk
  have hugv : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (CoxeterSystem.geometricRepresentation cs g⁻¹ y) =
      -CoxeterSystem.geometricRepresentation cs g⁻¹ y := by
    rw [hvk, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun o ho => ?_)
    rw [map_smul, hcjo o ho, smul_neg]
  have HP := ((R4.unitProof_R4 B W M cs hirr hcard χ e q hq u hu _ hv0 S hvcar g hg hugv).1).mp hreal
  have hMD : ∀ o ∈ R3.atoms χ e S, R3.MoOf χ e o ∈ R2.Dq χ e q := by
    intro o ho
    obtain ⟨b, hbS, h1, -, -⟩ := hbas o ho
    rw [h1]
    exact (R2.unitProof_R2 B W M cs hirr hcard χ e q hq).2.1 b (hpos b hbS) (hpos _ (hclo b hbS))
      (fun δ hδ => HP b hbS δ hδ)
  obtain ⟨rg, hrgV, hreg, hD⟩ := Dq_char hirr hcard χ e hq
  have hvD : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R2.Dq χ e q := by
    rw [hvk]
    exact Dq_sum hD (R3.atoms χ e S) (fun o => R3.MoOf χ e o) k hMD (fun o ho => (hk o ho).le)
  have hyL : y ∈ R0B.Lfix cs u := by
    show CoxeterSystem.geometricRepresentation cs u y = -y
    rw [hyeq, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun o ho => ?_)
    have hug : u * g = g * R0B.conj u g := by
      unfold R0B.conj
      group
    rw [map_smul, ← HXR5.rep_mul, hug, HXR5.rep_mul, hcjo o ho, map_neg, smul_neg]
  exact ⟨hvD, hv0, hvcar, hugv, hyL, hMD⟩

theorem hat_face (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {u : W} (hu : R0B.IsElliptic cs q u) {g : W}
    (hg : g ∈ R0B.Stab cs q) {y v w z : B →₀ ℝ}
    (hv : v = CoxeterSystem.geometricRepresentation cs g⁻¹ y) (hw : w = CoxeterSystem.geometricRepresentation cs g⁻¹ z)
    (hvD : v ∈ R2.Dq χ e q) (hv0 : v ∈ R0.C0 χ e)
    (hugv : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) v = -v) (hyL : y ∈ R0B.Lfix cs u)
    (hz : z ∈ R5.FanFaceOf cs q (fun γ => SignType.sign (E1.formP M γ y))) :
    w ∈ R2.Dq χ e q ∧ w ∈ R0.C0 χ e := by
  classical
  obtain ⟨hzV, hzc⟩ := hz
  have hzL : z ∈ R0B.Lfix cs u := HXR5.ownFace_sub cs q hu hyL ⟨hzV, hzc⟩
  have hwV : w ∈ R0.VQ cs q := by
    rw [hw]
    exact HXR5.stab_VQ cs q (HXR5.stab_inv cs q hg) hzV
  have hrel : ∀ δ ∈ R0.PhiQ cs q, (E1.formP M δ v = 0 → E1.formP M δ w = 0) ∧
      (0 < E1.formP M δ v → 0 ≤ E1.formP M δ w) ∧ (E1.formP M δ v < 0 → E1.formP M δ w ≤ 0) := by
    intro δ hδ
    have hδ' : CoxeterSystem.geometricRepresentation cs g δ ∈ R0.PhiQ cs q := HXR5.stab_PhiQ cs q hg hδ
    have e1 : E1.formP M δ v = E1.formP M (CoxeterSystem.geometricRepresentation cs g δ) y := by
      rw [hv, HXR5.fP_rep_inv_right]
    have e2 : E1.formP M δ w = E1.formP M (CoxeterSystem.geometricRepresentation cs g δ) z := by
      rw [hw, HXR5.fP_rep_inv_right]
    obtain ⟨c0, c1, c2⟩ := hzc (CoxeterSystem.geometricRepresentation cs g δ) hδ'
    rw [e1, e2]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact c0 (sign_eq_zero_iff.2 h)
    · exact c1 (sign_eq_one_iff.2 h)
    · exact c2 (sign_eq_neg_one_iff.2 h)
  have hwD : w ∈ R2.Dq χ e q := by
    obtain ⟨rg, hrgV, hreg, hD⟩ := Dq_char hirr hcard χ e hq
    rw [hD]
    refine ⟨hwV, fun δ hδ hp => ?_⟩
    have hvδ := ((hD v).1 hvD).2 δ hδ hp
    obtain ⟨r0, r1, -⟩ := hrel δ hδ
    rcases hvδ.eq_or_lt with h | h
    · exact (r0 h.symm).ge
    · exact r1 h
  have hUw : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) w = -w := by
    have h1 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) w =
        CoxeterSystem.geometricRepresentation cs g⁻¹
          (CoxeterSystem.geometricRepresentation cs u (CoxeterSystem.geometricRepresentation cs g w)) := by
      unfold R0B.conj
      rw [HXR5.rep_mul, HXR5.rep_mul]
    have h2 : CoxeterSystem.geometricRepresentation cs g w = z := by
      rw [hw, HXR5.rep_rep_inv]
    have h3 : CoxeterSystem.geometricRepresentation cs u z = -z := hzL
    rw [h1, h2, h3, map_neg, hw]
  have hcJq : χ.prod e ∈ R0B.Stab cs q := HXR4Aux.cJ_stab χ e hq
  have hzs : R0B.conj u g ∈ R0B.Stab cs q :=
    HXR4Aux.stab_mul (HXR4Aux.stab_mul (HXR4Aux.stab_inv hg) hu.1) hg
  have hhq : CoxeterSystem.geometricRepresentation cs (χ.prod e * R0B.conj u g) q = q :=
    HXR4Aux.stab_mul hcJq hzs
  have hhv : CoxeterSystem.geometricRepresentation cs (χ.prod e * R0B.conj u g) v = v := by
    rw [HXR5.rep_mul, hugv, map_neg, HXR4Aux.cJ_neg χ e hv0, neg_neg]
  have hW2 := W2.unitProof_W2 B W M cs
  have hmem := (hW2.2 ({q, v} : Set (B →₀ ℝ)) (χ.prod e * R0B.conj u g)).mp (by
    intro x hx
    rcases hx with rfl | hx
    · exact hhq
    · rcases hx with rfl
      exact hhv)
  have hfix : CoxeterSystem.geometricRepresentation cs (χ.prod e * R0B.conj u g) w = w := by
    refine Subgroup.closure_induction
      (p := fun x _ => CoxeterSystem.geometricRepresentation cs x w = w) ?_ ?_ ?_ ?_ hmem
    · intro t ht
      obtain ⟨γ, hγ, hrefl, hx⟩ := ht
      have hq0 : W2.formP M γ q = 0 := hx q (Set.mem_insert _ _)
      have hv0' : W2.formP M γ v = 0 := hx v (Set.mem_insert_of_mem _ rfl)
      have hΦq : γ ∈ R0.PhiQ cs q := ⟨hγ, hq0⟩
      have h0 : E1.formP M γ w = 0 := (hrel γ hΦq).1 hv0'
      have h1 : CoxeterSystem.geometricRepresentation cs t w = w - W2.formP M γ w • γ := hW2.1 γ t hγ hrefl _
      have h2 : W2.formP M γ w = 0 := h0
      rw [h1, h2, zero_smul, sub_zero]
    · exact F26.Glue.geometricRepresentation_one_apply cs _
    · intro s s' hs hs' ihs ihs'
      show CoxeterSystem.geometricRepresentation cs (s * s') w = _
      rw [F26.Glue.geometricRepresentation_mul_apply, ihs', ihs]
    · intro s hs ih
      show CoxeterSystem.geometricRepresentation cs s⁻¹ w = _
      calc CoxeterSystem.geometricRepresentation cs s⁻¹ w
          = CoxeterSystem.geometricRepresentation cs s⁻¹ (CoxeterSystem.geometricRepresentation cs s w) := by rw [ih]
        _ = w := F26.Glue.geometricRepresentation_inv_apply_apply cs s _
  have hcJw : CoxeterSystem.geometricRepresentation cs (χ.prod e) w = -w := by
    have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod e * R0B.conj u g) w =
        CoxeterSystem.geometricRepresentation cs (χ.prod e) (-w) := by
      rw [HXR5.rep_mul, hUw]
    rw [hfix, map_neg] at h1
    exact neg_eq_iff_eq_neg.1 h1.symm
  have hprod := F26.Glue.prod_apply cs χ e w
  rw [hcJw] at hprod
  have hR2c := (R2.unitProof_R2 B W M cs hirr hcard χ e q hq).2.2
  have hX : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) w) • simpleRoot i = (2 : ℝ) • w := by
    calc ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
          (2 * CoxeterMatrix.geometricForm M (simpleRoot i) w) • simpleRoot i
        = w - (w - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
          (2 * CoxeterMatrix.geometricForm M (simpleRoot i) w) • simpleRoot i) := by abel
      _ = w - (-w) := by rw [← hprod]
      _ = (2 : ℝ) • w := by rw [sub_neg_eq_add, two_smul]
  refine ⟨hwD, ⟨fun j => if χ.colour j = e then E1.formP M (simpleRoot j) w / 2 else 0, fun j => ?_, ?_⟩⟩
  · by_cases hj : χ.colour j = e
    · simp only [hj, if_true]
      exact div_nonneg (hR2c w hwD j hj) (by norm_num)
    · simp only [hj, if_false]
      exact le_refl _
  · have hsumeq : ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e),
          (if χ.colour j = e then E1.formP M (simpleRoot j) w / 2 else 0) • simpleRoot j =
        (1 / 2 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
          (2 * CoxeterMatrix.geometricForm M (simpleRoot i) w) • simpleRoot i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [if_pos (Finset.mem_filter.mp hj).2, smul_smul]
      congr 1
      show 2 * CoxeterMatrix.geometricForm M (simpleRoot j) w / 2 =
        1 / 2 * (2 * CoxeterMatrix.geometricForm M (simpleRoot j) w)
      ring
    rw [hsumeq, hX, smul_smul]
    norm_num

theorem cell_in_face (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {g : W} (hg : g ∈ R0B.Stab cs q) {S : Finset (B →₀ ℝ)}
    {k c : Finset (B →₀ ℝ) → ℝ} {y z : B →₀ ℝ}
    (hk : ∀ o ∈ R3.atoms χ e S, 0 < k o) (hc : ∀ o ∈ R3.atoms χ e S, 0 ≤ c o)
    (hyeq : y = ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o))
    (hzeq : z = ∑ o ∈ R3.atoms χ e S, c o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o))
    (hMD : ∀ o ∈ R3.atoms χ e S, R3.MoOf χ e o ∈ R2.Dq χ e q) :
    z ∈ R5.FanFaceOf cs q (fun γ => SignType.sign (E1.formP M γ y)) := by
  classical
  obtain ⟨rg, hrgV, hreg, hD⟩ := Dq_char hirr hcard χ e hq
  have hmD : ∑ o ∈ R3.atoms χ e S, c o • R3.MoOf χ e o ∈ R2.Dq χ e q :=
    Dq_sum hD (R3.atoms χ e S) (fun o => R3.MoOf χ e o) c hMD hc
  have hzg : z = CoxeterSystem.geometricRepresentation cs g (∑ o ∈ R3.atoms χ e S, c o • R3.MoOf χ e o) := by
    rw [hzeq, map_sum]
    exact Finset.sum_congr rfl (fun o _ => by rw [map_smul])
  have hzV : z ∈ R0.VQ cs q := by
    rw [hzg]
    exact HXR5.stab_VQ cs q hg ((hD _).1 hmD).1
  refine ⟨hzV, fun γ hγ => ?_⟩
  have hγ' : CoxeterSystem.geometricRepresentation cs g⁻¹ γ ∈ R0.PhiQ cs q :=
    HXR5.stab_PhiQ cs q (HXR5.stab_inv cs q hg) hγ
  have ez : E1.formP M γ z = ∑ o ∈ R3.atoms χ e S,
      c o * E1.formP M (CoxeterSystem.geometricRepresentation cs g⁻¹ γ) (R3.MoOf χ e o) := by
    rw [hzeq, HXR5.fP_sum_right]
    exact Finset.sum_congr rfl (fun o _ => by rw [HXR5.fP_rep_right])
  have ey : E1.formP M γ y = ∑ o ∈ R3.atoms χ e S,
      k o * E1.formP M (CoxeterSystem.geometricRepresentation cs g⁻¹ γ) (R3.MoOf χ e o) := by
    rw [hyeq, HXR5.fP_sum_right]
    exact Finset.sum_congr rfl (fun o _ => by rw [HXR5.fP_rep_right])
  have ha : (∀ o ∈ R3.atoms χ e S, 0 ≤ E1.formP M (CoxeterSystem.geometricRepresentation cs g⁻¹ γ) (R3.MoOf χ e o)) ∨
      (∀ o ∈ R3.atoms χ e S, E1.formP M (CoxeterSystem.geometricRepresentation cs g⁻¹ γ) (R3.MoOf χ e o) ≤ 0) :=
    (dq_dich hreg hD hγ').imp (fun h o ho => h _ (hMD o ho)) (fun h o ho => h _ (hMD o ho))
  obtain ⟨s0, s1, s2⟩ := sign_cases (R3.atoms χ e S)
    (fun o => E1.formP M (CoxeterSystem.geometricRepresentation cs g⁻¹ γ) (R3.MoOf χ e o)) k c hk hc ha
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := sign_eq_zero_iff.1 h
    rw [ey] at h1
    rw [ez]
    exact s0 h1
  · have h1 := sign_eq_one_iff.1 h
    rw [ey] at h1
    rw [ez]
    exact s1 h1
  · have h1 := sign_eq_neg_one_iff.1 h
    rw [ey] at h1
    rw [ez]
    exact s2 h1

theorem Dq_isFan (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) : R5.IsFanFace cs q (R2.Dq χ e q) := by
  obtain ⟨rg, hrgV, hreg, hD⟩ := Dq_char hirr hcard χ e hq
  refine ⟨fun γ => SignType.sign (E1.formP M γ rg), ⟨rg, hrgV, fun γ _ => rfl⟩, Set.ext (fun x => ?_)⟩
  rw [hD]
  constructor
  · rintro ⟨hxV, hx⟩
    refine ⟨hxV, fun γ hγ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · exact absurd (sign_eq_zero_iff.1 h) (hreg γ hγ)
    · exact hx γ hγ (sign_eq_one_iff.1 h)
    · have h1 := sign_eq_neg_one_iff.1 h
      have h2 : 0 < E1.formP M (-γ) rg := by
        rw [HXR4Aux.formP_neg_left]
        linarith
      have h3 := hx (-γ) (neg_phiq hγ) h2
      rw [HXR4Aux.formP_neg_left] at h3
      linarith
  · rintro ⟨hxV, hx⟩
    refine ⟨hxV, fun γ hγ hp => ?_⟩
    exact (hx γ hγ).2.1 (sign_pos hp)

end Gen2

end HXR6

open F26

theorem R6.unitProof_R6 : R6.UNIT_R6 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu S hfree g hg hreal y hy
  have hy' := hy
  obtain ⟨hvD, hv0, hvcar, hugv, hyL, hMD⟩ := HXR6.cell_data hirr hcard χ e hq hu hfree hg hreal hy
  refine ⟨⟨hvD, g⁻¹, HXR5.stab_inv cs q hg, rfl⟩, hv0, hvcar, ?_, ?_, ?_⟩
  · refine ⟨HXR5.ownFace_isFanFace cs q hu hyL, HXR5.ownFace_sub cs q hu hyL, g, hg, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (HXR6.hat_face hirr hcard χ e hq hu hg rfl rfl hvD hv0 hugv hyL hz).1
    · rintro _ ⟨z, hz, rfl⟩
      exact (HXR6.hat_face hirr hcard χ e hq hu hg rfl rfl hvD hv0 hugv hyL hz).2
  · intro z hz
    obtain ⟨c, hc, hzeq⟩ := hz
    obtain ⟨k, hk, hyeq⟩ := hy'
    exact HXR6.cell_in_face hirr hcard χ e hq hg hk hc hyeq hzeq hMD
  · intro S' hfree' g' hg' hreal' hy2
    obtain ⟨hvD', hv0', hvcar', hugv', -, -⟩ := HXR6.cell_data hirr hcard χ e hq hu hfree' hg' hreal' hy2
    have hyv : CoxeterSystem.geometricRepresentation cs g (CoxeterSystem.geometricRepresentation cs g⁻¹ y) = y :=
      HXR5.rep_rep_inv cs g y
    have hv'eq : CoxeterSystem.geometricRepresentation cs g'⁻¹ y = CoxeterSystem.geometricRepresentation cs g⁻¹ y := by
      have hh : g'⁻¹ * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.stab_inv hg') hg
      have hmem : CoxeterSystem.geometricRepresentation cs (g'⁻¹ * g)
          (CoxeterSystem.geometricRepresentation cs g⁻¹ y) ∈ R2.Dq χ e q := by
        rw [HXR5.rep_mul, hyv]
        exact hvD'
      have h1 := HXR5.face_fix cs q (HXR6.Dq_isFan hirr hcard χ e hq) hh hvD hmem
      rw [HXR5.rep_mul, hyv] at h1
      exact h1
    have hvcar0 := hvcar
    rw [hv'eq] at hvcar'
    obtain ⟨hSg, t, ht, hsum⟩ := hvcar
    obtain ⟨hSg', t', ht', hsum'⟩ := hvcar'
    have hF2A := (F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).2 S hSg S' hSg' t t' ht ht'
      (hsum.symm.trans hsum')
    refine ⟨hF2A.1.symm, fun b hb => ?_⟩
    have hR4 := (((R4.unitProof_R4 B W M cs hirr hcard χ e q hq u hu _ hv0 S hvcar0 g hg hugv).2 hreal).2)
    have hw : g⁻¹ * g' ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.stab_inv hg) hg'
    have hwv : CoxeterSystem.geometricRepresentation cs (g⁻¹ * g')
        (CoxeterSystem.geometricRepresentation cs g⁻¹ y) = CoxeterSystem.geometricRepresentation cs g⁻¹ y := by
      have h2 : CoxeterSystem.geometricRepresentation cs (g⁻¹ * g')
          (CoxeterSystem.geometricRepresentation cs g⁻¹ y) =
          CoxeterSystem.geometricRepresentation cs g⁻¹
            (CoxeterSystem.geometricRepresentation cs g' (CoxeterSystem.geometricRepresentation cs g'⁻¹ y)) := by
        rw [HXR5.rep_mul, hv'eq]
      rw [h2, HXR5.rep_rep_inv]
    have h3 := hR4 (g⁻¹ * g') hw hwv b hb
    rw [HXR5.rep_mul] at h3
    calc CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b)
        = CoxeterSystem.geometricRepresentation cs g
            (CoxeterSystem.geometricRepresentation cs g⁻¹
              (CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b))) :=
          (HXR5.rep_rep_inv cs g _).symm
      _ = CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b) := by rw [h3]
