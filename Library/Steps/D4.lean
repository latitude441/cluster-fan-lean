/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D3
public import Library.Steps.R7
public import Library.Steps.G5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D4

open F26

/-- the simple roots of a positive system `P` of a finite root system (here `P = Ψ ∩ Φ⁺`), written as the
indecomposable elements: `γ ∈ P` that is no combination with coefficients `≥ 0` of elements of `P` other than `γ` (in a finite
root system the simple roots of a positive system are exactly these). -/
def SimpleOf {B : Type} (P : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ P ∧ ¬ ∃ (T : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (∀ β ∈ T, β ∈ P ∧ β ≠ γ ∧ 0 ≤ c β) ∧ γ = ∑ β ∈ T, c β • β}

open Classical in
/-- the roots index themselves: -δ_i has the layer m}` for even `h`); the situation of Lemma 11.3 (d): `D` a chamber of `L`, `g ∈ G` with
`g⁻¹ D ⊆ D_q`, so that `g⁻¹ D` is the cone on the `e_i`, `i ∈ T`, `T ⊆ Δ` (the hypothesis on `T`), and `Z = Δ \ T`.  Let `C` (the
paper's `B`) `⊆ D` be a chart cone that holds a new realised cell in its relative interior, of the face `S`: `S` a free face,
new, realised at some `g' ∈ G`, every point `y` of the relative interior of its cell has `C` as the face of the fan of `Φ_q` with
`y` in its relative interior; and let `v = ŷ` for a point `y` of the relative interior of this cell.  Then `S` is realised at
`g`, `v = g⁻¹ y ∈ D_q`, and with `Ψ = {γ ∈ Φ_q : (γ, v) = 0}` and `Δ_Ψ = {δ_i : (δ_i, v) = 0}`:
(a) `Ψ = Φ_q ∩ Φ_S`, and `Δ_Ψ` is the simple system of the positive system `Ψ ∩ xx_m Φ⁺` of `Ψ` (`Δ_Ψ ⊆ Ψ ∩ xx_m Φ⁺`, linearly
    independent, every root of `Ψ ∩ xx_m Φ⁺` a combination of `Δ_Ψ` with coefficients `≥ 0`);
(b) `δ_i ∈ Δ_Ψ` for all `i ∈ Z` and all `i ∈ Δ₀`;
(c) the simple roots `Π_Ψ` of `Ψ ∩ Φ⁺` are contained in `Π_S`. -/
def UNIT_D4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)),
    S4.IsSimpleOfDq χ e q Δ → (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) →
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) →
    let Δ₀ : Finset (B →₀ ℝ) :=
      if χ.order % 2 = 1 then ∅ else Δ.filter (fun i => W4B.IsLayer χ e (-i) (χ.order / 2))
    -- the situation of Lemma 11.3 (d)
    ∀ D : Set (B →₀ ℝ), D3.IsLChamber cs q u D →
    ∀ g ∈ R0B.Stab cs q, ∀ T ⊆ Δ,
    (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D =
      {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ c i) ∧ x = ∑ i ∈ T, c i • ev i} →
    let Z : Finset (B →₀ ℝ) := Δ \ T
    -- the chart cone `C` (the paper's `B`) and its new realised cell
    ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C → C ⊆ D →
    ∀ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S → R7.IsNew χ e q S →
    g' ∈ R0B.Stab cs q → R0B.IsRealised χ e u g' S →
    (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) →
    ∀ y ∈ R6.CellInt χ e g' S, ∀ v : B →₀ ℝ, R6.IsHat χ e q y v →
    let Ψ : Set (B →₀ ℝ) := {γ | γ ∈ R0.PhiQ cs q ∧ E1.formP M γ v = 0}
    let ΔΨ : Finset (B →₀ ℝ) := Δ.filter (fun i => E1.formP M i v = 0)
    R0B.IsRealised χ e u g S ∧
    v = CoxeterSystem.geometricRepresentation cs g⁻¹ y ∧ v ∈ R2.Dq χ e q ∧
    -- item (a)
    Ψ = R0.PhiQ cs q ∩ G3.PhiS χ e S ∧
    ((↑ΔΨ : Set (B →₀ ℝ)) ⊆ Ψ ∩ R2.PosSys χ e q ∧ LinearIndependent ℝ (fun x : ΔΨ => (x : B →₀ ℝ)) ∧
      ∀ γ ∈ Ψ ∩ R2.PosSys χ e q, ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ ΔΨ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ ΔΨ, c δ • δ) ∧
    -- item (b)
    (∀ i ∈ Z, i ∈ ΔΨ) ∧ (∀ i ∈ Δ₀, i ∈ ΔΨ) ∧
    -- item (c)
    SimpleOf (Ψ ∩ positiveRoots cs) ⊆ G5.PiS χ e S

end D4

open F26

namespace HXD4Lib

section Gen

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `(Σ c δ • δ, z) = Σ c δ (δ, z)`. -/
theorem fP_sum_left (z : B →₀ ℝ) (K : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) :
    E1.formP M (∑ δ ∈ K, c δ • δ) z = ∑ δ ∈ K, c δ * E1.formP M δ z := by
  rw [HXR5.fP_symm (M := M) (∑ δ ∈ K, c δ • δ) z, HXR5.fP_sum_right]
  exact Finset.sum_congr rfl (fun δ _ => by rw [HXR5.fP_symm (M := M) z δ])

theorem Dq_unique (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {x1 x2 : B →₀ ℝ} (h1 : x1 ∈ R2.Dq χ e q) (h2 : x2 ∈ R2.Dq χ e q)
    {h : W} (hh : h ∈ R0B.Stab cs q) (hx : x2 = CoxeterSystem.geometricRepresentation cs h x1) : x2 = x1 := by
  have key := HXR5.face_fix cs q (HXR6.Dq_isFan hirr hcard χ e hq) hh h1 (by rw [← hx]; exact h2)
  rw [hx]
  exact key

/-- the cone on the dual vectors `e_i`, `i ∈ T ⊆ Δ`, lies in `D_q` (`D_q = {x ∈ V_q : (γ, x) ≥ 0 on the positive system}`). -/
theorem cone_sub_Dq (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) (Δ : Finset (B →₀ ℝ)) (hΔ : S4.IsSimpleOfDq χ e q Δ)
    (ev : (B →₀ ℝ) → (B →₀ ℝ)) (hev : ∀ i ∈ Δ, ev i ∈ R0.VQ cs q)
    (hd1 : ∀ i ∈ Δ, E1.formP M i (ev i) = 1) (hd0 : ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → E1.formP M i (ev l) = 0)
    (T : Finset (B →₀ ℝ)) (hT : T ⊆ Δ) (c : (B →₀ ℝ) → ℝ) (hc : ∀ i ∈ T, 0 ≤ c i) :
    ∑ i ∈ T, c i • ev i ∈ R2.Dq χ e q := by
  obtain ⟨ρ, hρV, hreg, hPosIff, hDqIff⟩ := HXD3Items.R2a hirr hcard χ e hq
  rw [hDqIff]
  refine ⟨Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (hev i (hT hi))), fun γ hγ => ?_⟩
  obtain ⟨a, ha, hsum⟩ := hΔ.2.2 γ hγ
  rw [hsum, fP_sum_left]
  refine Finset.sum_nonneg (fun δ hδ => mul_nonneg (ha δ hδ) ?_)
  rw [HXR5.fP_sum_right]
  refine Finset.sum_nonneg (fun i hi => mul_nonneg (hc i hi) ?_)
  by_cases hδi : δ = i
  · rw [hδi, hd1 i (hT hi)]
    norm_num
  · rw [hd0 δ hδ i (hT hi) hδi]

/-- a point of the carrier cell: `γ ∈ Φ_S` is orthogonal to `v` when `S` is the carrier of `v`. -/
theorem phiS_orth {χ : Bicolouring cs} {e : Bool} {v : B →₀ ℝ} {S : Finset (B →₀ ℝ)} {γ : B →₀ ℝ}
    (hcar : G4.IsCarrier χ e v S) (hγ : γ ∈ G3.PhiS χ e S) : E1.formP M γ v = 0 := by
  obtain ⟨-, t, -, hsum⟩ := hcar
  rw [hsum, HXR5.fP_sum_right]
  exact Finset.sum_eq_zero (fun b hb => by rw [hγ.2 b hb, mul_zero])

/-- `u^h` negates `h⁻¹ y` when `u y = -y` (the conjugation step of Theorem 7.7). -/
theorem conj_neg {u : W} {y : B →₀ ℝ} (hy : CoxeterSystem.geometricRepresentation cs u y = -y) (h : W) :
    CoxeterSystem.geometricRepresentation cs (R0B.conj u h) (CoxeterSystem.geometricRepresentation cs h⁻¹ y) =
      -(CoxeterSystem.geometricRepresentation cs h⁻¹ y) := by
  show CoxeterSystem.geometricRepresentation cs (h⁻¹ * u * h) (CoxeterSystem.geometricRepresentation cs h⁻¹ y) = _
  rw [HXR5.rep_mul, HXR5.rep_mul, HXR5.rep_rep_inv, hy, map_neg]

end Gen

end HXD4Lib

theorem D4.unitProof_D4 : D4.UNIT_D4 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu Δ ev hΔ hev hdual Δ₀ D hD g hg T hT himg Z C hC hCD S g' hfree hnew hg' hreal hface y hy v hv
  classical
  have hd1 : ∀ i ∈ Δ, E1.formP M i (ev i) = 1 := fun i hi => by
    have h := hdual i hi i hi
    rwa [if_pos rfl] at h
  have hd0 : ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → E1.formP M i (ev l) = 0 := fun i hi l hl hne => by
    have h := hdual i hi l hl
    rwa [if_neg hne] at h
  obtain ⟨ρ, hρV, hreg, hPosIff, hDqIff⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R2.PosSys χ e q := fun δ hδ => hΔ.1 (Finset.mem_coe.2 hδ)
  have hΔ₀def : Δ₀ = if χ.order % 2 = 1 then ∅ else Δ.filter (fun i => W4B.IsLayer χ e (-i) (χ.order / 2)) := rfl
  have hZdef : Z = Δ \ T := rfl
  -- the cone on `ev T` is inside `D_q`
  have hconeD : ∀ x ∈ D, CoxeterSystem.geometricRepresentation cs g⁻¹ x ∈ R2.Dq χ e q := by
    intro x hx
    have hx' : CoxeterSystem.geometricRepresentation cs g⁻¹ x ∈ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D :=
      ⟨x, hx, rfl⟩
    rw [himg] at hx'
    obtain ⟨c, hc, hxc⟩ := hx'
    rw [hxc]
    exact HXD4Lib.cone_sub_Dq hirr hcard χ e hq Δ hΔ ev hev hd1 hd0 T hT c hc
  -- Theorem 7.6 for `S` at `g'`
  obtain ⟨hR6hat, hR6C0, hR6car, hR6chart, hR6cell, -⟩ :=
    R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S hfree g' hg' hreal y hy
  have hyCell : y ∈ R6.Cell χ e g' S := by
    obtain ⟨k, hk, hyk⟩ := hy
    exact ⟨k, fun o ho => (hk o ho).le, hyk⟩
  have hyC : y ∈ C := by
    have h := hR6cell hyCell
    rw [hface y hy] at h
    exact h
  have hyD : y ∈ D := hCD hyC
  have hyL : CoxeterSystem.geometricRepresentation cs u y = -y := hC.2.1 hyC
  obtain ⟨hvDq, h, hh, hvh⟩ := hv
  have hyg : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R2.Dq χ e q := hconeD y hyD
  have hvg : v = CoxeterSystem.geometricRepresentation cs g⁻¹ y :=
    HXD4Lib.Dq_unique hirr hcard χ e hq hyg hvDq (HXR4Aux.stab_mul hh hg)
      (by rw [HXR5.rep_mul, HXR5.rep_rep_inv]; exact hvh)
  have hv' : CoxeterSystem.geometricRepresentation cs g'⁻¹ y = CoxeterSystem.geometricRepresentation cs g⁻¹ y :=
    HXD4Lib.Dq_unique hirr hcard χ e hq hyg hR6hat.1 (HXR4Aux.stab_mul (HXR4Aux.stab_inv hg') hg)
      (by rw [HXR5.rep_mul, HXR5.rep_rep_inv])
  have hvC0 : v ∈ R0.C0 χ e := by rw [hvg, ← hv']; exact hR6C0
  have hvcar : G4.IsCarrier χ e v S := by rw [hvg, ← hv']; exact hR6car
  have hugv : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) v = -v := by
    rw [hvg]; exact HXD4Lib.conj_neg hyL g
  have hugv' : CoxeterSystem.geometricRepresentation cs (R0B.conj u g') (CoxeterSystem.geometricRepresentation cs g'⁻¹ y) =
      -(CoxeterSystem.geometricRepresentation cs g'⁻¹ y) := HXD4Lib.conj_neg hyL g'
  obtain ⟨hR4iff, hR4b⟩ := R4.unitProof_R4 B W M cs hirr hcard χ e q hq u hu v hvC0 S hvcar g hg hugv
  obtain ⟨hR4iff', -⟩ := R4.unitProof_R4 B W M cs hirr hcard χ e q hq u hu _ hR6C0 S hR6car g' hg' hugv'
  have hrealg : R0B.IsRealised χ e u g S := hR4iff.2 (hR4iff'.1 hreal)
  have hvpos : ∀ δ ∈ Δ, 0 ≤ E1.formP M δ v := fun δ hδ => ((hDqIff v).1 hvDq).2 δ (hΔP δ hδ)
  intro Ψ ΔΨ
  have hΨdef : ∀ γ, γ ∈ Ψ ↔ γ ∈ R0.PhiQ cs q ∧ E1.formP M γ v = 0 := fun γ => Iff.rfl
  have hΔΨdef : ∀ i, i ∈ ΔΨ ↔ i ∈ Δ ∧ E1.formP M i v = 0 := fun i => Finset.mem_filter
  have hΨiff : ∀ γ, γ ∈ Ψ ↔ γ ∈ R0.PhiQ cs q ∧ γ ∈ G3.PhiS χ e S := by
    intro γ
    constructor
    · intro hγ
      obtain ⟨hγq, hγv⟩ := (hΨdef γ).1 hγ
      exact ⟨hγq, (hR4b hrealg).1 γ hγq hγv⟩
    · rintro ⟨hγq, hγS⟩
      exact (hΨdef γ).2 ⟨hγq, HXD4Lib.phiS_orth hvcar hγS⟩
  have hΔΨsub : ΔΨ ⊆ Δ := fun i hi => ((hΔΨdef i).1 hi).1
  refine ⟨hrealg, hvg, hvDq, Set.ext (fun γ => hΨiff γ), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro δ hδ
    have hδ' := (hΔΨdef δ).1 (Finset.mem_coe.1 hδ)
    exact ⟨(hΨdef δ).2 ⟨(hΔP δ hδ'.1).1, hδ'.2⟩, hΔP δ hδ'.1⟩
  · exact hΔ.2.1.comp (fun x : ΔΨ => (⟨x.1, hΔΨsub x.2⟩ : Δ)) (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
  · intro γ hγ
    obtain ⟨hγΨ, hγP⟩ := hγ
    obtain ⟨a, ha, hsum⟩ := hΔ.2.2 γ hγP
    have hγv : E1.formP M γ v = 0 := ((hΨdef γ).1 hγΨ).2
    have hnn : ∀ δ ∈ Δ, 0 ≤ a δ * E1.formP M δ v := fun δ hδ => mul_nonneg (ha δ hδ) (hvpos δ hδ)
    have hz : ∑ δ ∈ Δ, a δ * E1.formP M δ v = 0 := by
      have h := HXD4Lib.fP_sum_left (M := M) v Δ a
      rw [← hsum] at h
      rw [← h]
      exact hγv
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
    refine ⟨a, fun δ hδ => ha δ (hΔΨsub hδ), ?_⟩
    rw [hsum]
    refine (Finset.sum_subset hΔΨsub (fun x hx hxn => ?_)).symm
    have hne : E1.formP M x v ≠ 0 := fun h0 => hxn ((hΔΨdef x).2 ⟨hx, h0⟩)
    rcases mul_eq_zero.1 (hz' x hx) with h0 | h0
    · rw [h0, zero_smul]
    · exact absurd h0 hne
  · intro i hi
    have hi' : i ∈ Δ \ T := by rw [← hZdef]; exact hi
    obtain ⟨hiΔ, hiT⟩ := Finset.mem_sdiff.1 hi'
    refine (hΔΨdef i).2 ⟨hiΔ, ?_⟩
    have hmem : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D :=
      ⟨y, hyD, rfl⟩
    rw [himg] at hmem
    obtain ⟨c, hc, hyc⟩ := hmem
    rw [hvg, hyc, HXR5.fP_sum_right]
    exact Finset.sum_eq_zero (fun j hj => by
      rw [hd0 i hiΔ j (hT hj) (fun h => hiT (by rw [h]; exact hj)), mul_zero])
  · intro i hi
    by_cases hodd : χ.order % 2 = 1
    · exfalso
      have h0 : Δ₀ = ∅ := by rw [hΔ₀def, if_pos hodd]
      rw [h0] at hi
      simp at hi
    · have heven : χ.order % 2 = 0 := by omega
      have hΔ₀e : Δ₀ = Δ.filter (fun i => W4B.IsLayer χ e (-i) (χ.order / 2)) := by rw [hΔ₀def, if_neg hodd]
      obtain ⟨horth, himgeq⟩ := HXD3Items.item1_even hirr hcard χ e hq Δ hΔ heven
      have horth' : ∀ a ∈ Δ₀, ∀ b ∈ Δ₀, a ≠ b → E1.formP M a b = 0 := by rw [hΔ₀e]; exact horth
      have himgeq' : (fun v => -(CoxeterSystem.geometricRepresentation cs (χ.prod e) v)) '' R2.Dq χ e q =
          (fun v => (Δ₀.toList.map (D2.refl M)).prod v) '' R2.Dq χ e q := by rw [hΔ₀e]; exact himgeq
      have hΔ₀sub : Δ₀ ⊆ Δ := by rw [hΔ₀e]; exact Finset.filter_subset _ _
      have hroot : ∀ γ ∈ Δ₀, γ ∈ roots cs := fun γ hγ => (hΔP γ (hΔ₀sub hγ)).1.1
      have hQ : ∀ γ ∈ Δ₀.toList, γ ∈ R0.PhiQ cs q :=
        fun γ hγ => (hΔP γ (hΔ₀sub (Finset.mem_toList.1 hγ))).1
      obtain ⟨τ, hτ, hτv⟩ := HXD3Lib.listProd_elem q Δ₀.toList hQ
      have hvim : v ∈ (fun v => -(CoxeterSystem.geometricRepresentation cs (χ.prod e) v)) '' R2.Dq χ e q :=
        ⟨v, hvDq, by
          show -(CoxeterSystem.geometricRepresentation cs (χ.prod e) v) = v
          rw [HXR4Aux.cJ_neg χ e hvC0, neg_neg]⟩
      rw [himgeq'] at hvim
      obtain ⟨d, hd, hdv⟩ := hvim
      have htv : (Δ₀.toList.map (D2.refl M)).prod v = d := by
        rw [← hdv]
        exact HXD3Lib.tProd_invol Δ₀ hroot horth' d
      have hfix : CoxeterSystem.geometricRepresentation cs τ v = v :=
        HXR5.face_fix cs q (HXR6.Dq_isFan hirr hcard χ e hq) hτ hvDq (by rw [hτv, htv]; exact hd)
      have hv0 : (Δ₀.toList.map (D2.refl M)).prod v = v := (hτv v).symm.trans hfix
      rw [HXD3Lib.tProd_apply Δ₀ hroot horth' v] at hv0
      have hsum0 : ∑ γ ∈ Δ₀, E1.formP M γ v • γ = 0 := sub_eq_self.1 hv0
      have hli₀ : LinearIndependent ℝ (fun x : Δ₀ => (x : B →₀ ℝ)) :=
        hΔ.2.1.comp (fun x : Δ₀ => (⟨x.1, hΔ₀sub x.2⟩ : Δ)) (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
      have hcoef := HXD3Lib.coef_zero Δ₀ hli₀ (fun γ => E1.formP M γ v) hsum0
      exact (hΔΨdef i).2 ⟨hΔ₀sub hi, hcoef i hi⟩
  · intro γ hγ
    obtain ⟨hmem, hnot⟩ := hγ
    obtain ⟨hγΨ, hγpos⟩ := hmem
    obtain ⟨hγQ, hγS⟩ := (hΨiff γ).1 hγΨ
    refine ⟨hγS, hγpos, ?_⟩
    rintro ⟨T', c, hT'c, hsum⟩
    apply hnot
    have hγq : E1.formP M γ q = 0 := hγQ.2
    have hnn : ∀ β ∈ T', 0 ≤ c β * E1.formP M β q := by
      intro β hβ
      obtain ⟨hβS, hβpos, -, hc0⟩ := hT'c β hβ
      refine mul_nonneg hc0 ?_
      by_contra hlt
      exact hnew β ⟨hβpos, not_le.1 hlt⟩ hβS
    have hz : ∑ β ∈ T', c β * E1.formP M β q = 0 := by
      have h := HXD4Lib.fP_sum_left (M := M) q T' c
      rw [← hsum] at h
      rw [← h]
      exact hγq
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
    refine ⟨T'.filter (fun β => 0 < c β), c, ?_, ?_⟩
    · intro β hβ
      obtain ⟨hβT, hcβ⟩ := Finset.mem_filter.1 hβ
      obtain ⟨hβS, hβpos, hβne, hc0⟩ := hT'c β hβT
      have hβq : E1.formP M β q = 0 := by
        rcases mul_eq_zero.1 (hz' β hβT) with h0 | h0
        · exact absurd h0 hcβ.ne'
        · exact h0
      exact ⟨⟨(hΨiff β).2 ⟨⟨hβS.1, hβq⟩, hβS⟩, hβpos⟩, hβne, hc0⟩
    · rw [Finset.sum_filter]
      refine hsum.trans (Finset.sum_congr rfl (fun β hβ => ?_))
      by_cases h0 : 0 < c β
      · rw [if_pos h0]
      · have hc00 : c β = 0 := le_antisymm (not_lt.1 h0) (hT'c β hβ).2.2.2
        rw [if_neg h0, hc00, zero_smul]
