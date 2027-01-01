/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C2
public import Library.Steps.R0
public import Library.Steps.E1
public import Library.Steps.G4
public import Library.Steps.G5
public import Library.Steps.H5
public import Library.Steps.H6
public import Library.Steps.S1
public import Library.Steps.S2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace S3

open F26

def UNIT_S3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (N Y : Set (B →₀ ℝ)),
    N = R0.NQ cs q → C2.IsPiece χ e N Y →
    ∃ p ∈ Y, G5.Ro χ e p ∩ R0.PhiQ cs q = C2.NZero χ e N Y ∩ R0.PhiQ cs q ∧
      ∀ γ ∈ R0.PhiQpos cs q, (∃ y ∈ Y, y ∈ G2.Wall χ e γ) → E1.formP M γ p = 0

end S3

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace S3Aux

open F26

section Gen

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a vector `ρ` with `(γ, ρ) > 0` for every positive root: `ρ = Σ_k ω_k`, `(γ, ρ) = Σ_k γ_k`. -/
theorem exists_rho (cs : CoxeterSystem M W) :
    ∃ ρ : B →₀ ℝ, ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ := by
  refine ⟨∑ k, TWM.fundW M k, fun γ hγ => ?_⟩
  have h2 : ∀ k, E1.formP M γ (TWM.fundW M k) = γ k := fun k => by
    rw [S2Aux.formP_comm M γ]
    exact HXE1Aux.weight_pair cs k γ
  have h1 : E1.formP M γ (∑ k, TWM.fundW M k) = ∑ k, γ k := by
    have h3 : E1.formP M γ (∑ k, TWM.fundW M k) = ∑ k, E1.formP M γ (TWM.fundW M k) := by
      unfold E1.formP
      rw [map_sum, Finset.mul_sum]
    rw [h3]
    exact Finset.sum_congr rfl (fun k _ => h2 k)
  have hnn : ∀ k, 0 ≤ γ k := fun k => hγ.2 k
  rw [h1]
  have hsum : 0 ≤ ∑ k, γ k := Finset.sum_nonneg fun k _ => hnn k
  rcases hsum.lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).1 h.symm
    apply F16.Glue.root_ne_zero cs hγ.1
    ext k
    simpa using hz k (Finset.mem_univ k)

/-- `ε > 0` with `N(q - ε ρ) = N(q) ∪ Φ_q⁺`. -/
theorem exists_eps (cs : CoxeterSystem M W) (q ρ : B →₀ ℝ)
    (hρ : ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) :
    ∃ ε : ℝ, 0 < ε ∧ R0.NQ cs (q - ε • ρ) = R0.NQ cs q ∪ R0.PhiQpos cs q := by
  classical
  obtain ⟨A, hA⟩ := S1Aux.exists_fin cs {γ | γ ∈ positiveRoots cs ∧ 0 < E1.formP M γ q} (fun γ h => h.1)
  obtain ⟨t, ht, hlt⟩ := S2Aux.small_t A (fun γ => E1.formP M γ q) (fun γ => E1.formP M γ ρ)
    (fun γ hγ => ⟨((hA γ).1 hγ).2, (hρ γ ((hA γ).1 hγ).1).le⟩)
  refine ⟨t, ht, ?_⟩
  ext γ
  have key : E1.formP M γ (q - t • ρ) = E1.formP M γ q - t * E1.formP M γ ρ :=
    S2Aux.formP_sub_smul_right M γ q ρ t
  simp only [R0.NQ, R0.PhiQpos, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hneg⟩
    rw [key] at hneg
    have hle : E1.formP M γ q ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have h1 := hlt γ ((hA γ).2 ⟨hp, hcon⟩)
      linarith
    rcases hle.lt_or_eq with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, hneg⟩ | ⟨hp, hz⟩)
    · have := mul_pos ht (hρ γ hp)
      refine ⟨hp, ?_⟩
      rw [key]; linarith
    · have := mul_pos ht (hρ γ hp)
      refine ⟨hp, ?_⟩
      rw [key]; linarith

theorem piece_mem {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hY : C2.IsPiece χ e N Y) :
    ∃ x, x ∈ Y := by
  obtain ⟨x, hx, rfl⟩ := hY
  refine ⟨x, ?_⟩
  show (x : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ)
  exact mem_connectedComponentIn ⟨x, hx, rfl⟩

theorem piece_eq {χ : Bicolouring cs} {e : Bool} {N Y Y' : Set (B →₀ ℝ)} (hY : C2.IsPiece χ e N Y)
    (hY' : C2.IsPiece χ e N Y') {z : B →₀ ℝ} (hz : z ∈ Y) (hz' : z ∈ Y') : Y = Y' := by
  obtain ⟨x, hx, rfl⟩ := hY
  obtain ⟨x', hx', rfl⟩ := hY'
  have h1 := connectedComponentIn_eq (show (z : B → ℝ) ∈
    connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) from hz)
  have h2 := connectedComponentIn_eq (show (z : B → ℝ) ∈
    connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x' : B → ℝ) from hz')
  ext y
  show (y : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) ↔
    (y : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x' : B → ℝ)
  rw [h1, h2]

theorem Ro_span {χ : Bicolouring cs} {e : Bool} (p : B →₀ ℝ) {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs)
    (hs : γ ∈ Submodule.span ℝ (G5.Ro χ e p)) : γ ∈ G5.Ro χ e p := by
  obtain ⟨S, hS⟩ := S2Aux.exists_carrier χ e p
  rw [S2Aux.Ro_iff hS hγ]
  refine ⟨hγ.1, fun b hb => ?_⟩
  have hker : Submodule.span ℝ (G5.Ro χ e p) ≤
      LinearMap.ker (S1Aux.fl M (E1.lamP (Glue.toF16 χ) e b)) := by
    rw [Submodule.span_le]
    intro δ hδ
    have hδS := (S2Aux.Ro_iff hS hδ.1).1 hδ
    rw [SetLike.mem_coe, LinearMap.mem_ker, S1Aux.fl_apply]
    exact hδS.2 b hb
  have h := hker hs
  rwa [LinearMap.mem_ker, S1Aux.fl_apply] at h

theorem c2parts (χ : Bicolouring cs) (e : Bool) {N Y : Set (B →₀ ℝ)} (hcc : C1.IsCoClosed cs N)
    (hY : C2.IsPiece χ e N Y) :
    (∀ y : B →₀ ℝ, y ∈ Y ↔
      (∀ γ ∈ C2.NPlus χ e N Y, 0 < E1.formP M γ y) ∧ ∀ γ ∈ C2.NMinus χ e N Y, E1.formP M γ y < 0) ∧
    (∀ x ∈ C2.Cl Y, ∀ γ ∈ C2.NPlus χ e N Y ∪ C2.NMinus χ e N Y, E1.formP M γ x = 0 → γ ∈ G5.Ro χ e x) ∧
    (∀ y ∈ Y, G5.Ro χ e y ⊆ C2.NZero χ e N Y) := by
  obtain ⟨-, -, -, -, -, -, -, -, h1, -, h3, -, h5⟩ := C2.unitProof_C2 B W M cs χ e N Y hcc hY
  exact ⟨h1, h3, h5⟩

theorem Em_sum_left (χ : Bicolouring cs) (e : Bool) (A : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (y : B →₀ ℝ) :
    E1.Eform (Glue.toF16 χ) e (∑ γ ∈ A, c γ • γ) y = ∑ γ ∈ A, c γ * E1.Eform (Glue.toF16 χ) e γ y := by
  simp only [← S1Aux.Em_apply]
  simp [map_sum, map_smul, LinearMap.sum_apply]

theorem Em_sum_right (χ : Bicolouring cs) (e : Bool) (A : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (x : B →₀ ℝ) :
    E1.Eform (Glue.toF16 χ) e x (∑ γ ∈ A, c γ • γ) = ∑ γ ∈ A, c γ * E1.Eform (Glue.toF16 χ) e x γ := by
  simp only [← S1Aux.Em_apply]
  simp [map_sum, map_smul]

theorem Em_add_right (χ : Bicolouring cs) (e : Bool) (x y z : B →₀ ℝ) :
    E1.Eform (Glue.toF16 χ) e x (y + z) = E1.Eform (Glue.toF16 χ) e x y + E1.Eform (Glue.toF16 χ) e x z := by
  simp only [← S1Aux.Em_apply]
  exact map_add _ _ _

end Gen

end S3Aux

namespace S3Aux

open F26

section Step1

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- paper step 1: `Y` has a point `y` with `(γ, y) < 0` for all `γ ∈ N_q^0(Y)`. -/
theorem step1 (χ : Bicolouring cs) (e : Bool) (q ρ : B →₀ ℝ)
    (hρ : ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) (Y : Set (B →₀ ℝ))
    (hY : C2.IsPiece χ e (R0.NQ cs q) Y) :
    ∃ y ∈ Y, ∀ γ ∈ C2.NZero χ e (R0.NQ cs q) Y ∩ R0.PhiQ cs q, E1.formP M γ y < 0 := by
  classical
  have hcc : C1.IsCoClosed cs (R0.NQ cs q) := HXH6Aux.nq_cc χ e q
  obtain ⟨hd1, -, -⟩ := c2parts χ e hcc hY
  obtain ⟨z, hz⟩ := piece_mem hY
  have hNpos : ∀ γ ∈ R0.NQ cs q, γ ∈ positiveRoots cs := fun γ h => h.1
  obtain ⟨Ap, hAp⟩ := S1Aux.exists_fin cs (C2.NPlus χ e (R0.NQ cs q) Y) (fun γ h => hNpos γ h.1)
  obtain ⟨A1, hA1⟩ := S1Aux.exists_fin cs (C2.NMinus χ e (R0.NQ cs q) Y) (fun γ h => hNpos γ h.1)
  obtain ⟨A2, hA2⟩ := S1Aux.exists_fin cs (C2.NZero χ e (R0.NQ cs q) Y ∩ R0.PhiQ cs q) (fun γ h => h.1.1)
  have hd12 : Disjoint A1 A2 := Finset.disjoint_left.2 fun a ha1 ha2 =>
    ((hA2 a).1 ha2).1.2.1 ((hA1 a).1 ha1).1
  have hd : Disjoint Ap (A1 ∪ A2) := by
    rw [Finset.disjoint_left]
    intro a haP haU
    have haP' := (hAp a).1 haP
    rcases Finset.mem_union.1 haU with h1 | h2
    · have h1' := (hA1 a).1 h1
      have hp1 := haP'.2.2 z hz
      have hp2 := h1'.2.2 z hz
      linarith
    · exact ((hA2 a).1 h2).1.2.1 haP'.1
  have hpd : ∀ v : B →₀ ℝ, v ≠ 0 → 0 < E1.formP M v v := S1Aux.pdP χ e
  rcases S1Aux.gordanPN M hpd Ap (A1 ∪ A2) ∅ hd with
    ⟨u, hu1, hu2, -⟩ | ⟨c, hc0, ⟨a0, ha0, hca0⟩, x, hx, heq⟩
  · refine ⟨u, (hd1 u).2 ⟨fun γ hγ => hu1 γ ((hAp γ).2 hγ),
      fun γ hγ => hu2 γ (Finset.mem_union_left _ ((hA1 γ).2 hγ))⟩, fun γ hγ => ?_⟩
    exact hu2 γ (Finset.mem_union_right _ ((hA2 γ).2 hγ))
  · exfalso
    have hx0 : x = 0 := by simpa using hx
    rw [Finset.sum_union hd12, hx0] at heq
    set a := ∑ γ ∈ Ap, c γ • γ with ha_def
    set a1 := ∑ γ ∈ A1, c γ • γ with ha1_def
    set a2 := ∑ γ ∈ A2, c γ • γ with ha2_def
    have hax : a = a1 + a2 := by
      have : a - (a1 + a2) = 0 := heq
      exact sub_eq_zero.1 this
    have ha_span : a ∈ Submodule.span ℝ (C2.NPlus χ e (R0.NQ cs q) Y) :=
      Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (Submodule.subset_span ((hAp γ).1 hγ))
    have ha1_span : a1 ∈ Submodule.span ℝ (C2.NMinus χ e (R0.NQ cs q) Y) :=
      Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (Submodule.subset_span ((hA1 γ).1 hγ))
    have hE1 : E1.Eform (Glue.toF16 χ) e a a1 = 0 :=
      S1Aux.Em_span χ e _ _ (fun γ hγ β hβ => H6.unitProof_H6 B W M cs χ e q Y hY γ hγ β hβ) a ha_span a1 ha1_span
    have hH5 := (H5.unitProof_H5 B W M cs χ e (R0.NQ cs q) Y hcc hY).1
    have hE2 : E1.Eform (Glue.toF16 χ) e a a2 ≤ 0 := by
      rw [ha2_def, Em_sum_right, ha_def]
      refine Finset.sum_nonpos fun δ hδ => ?_
      have hcδ : 0 ≤ c δ := hc0 δ (Finset.mem_union_right _ (Finset.mem_union_right _ hδ))
      rw [Em_sum_left]
      refine mul_nonpos_of_nonneg_of_nonpos hcδ (Finset.sum_nonpos fun γ hγ => ?_)
      have hcγ : 0 ≤ c γ := hc0 γ (Finset.mem_union_left _ hγ)
      exact mul_nonpos_of_nonneg_of_nonpos hcγ
        (hH5 γ ((hAp γ).1 hγ) δ (Or.inl ((hA2 δ).1 hδ).1))
    have hEa : E1.Eform (Glue.toF16 χ) e a a ≤ 0 := by
      have : E1.Eform (Glue.toF16 χ) e a a = E1.Eform (Glue.toF16 χ) e a a1 + E1.Eform (Glue.toF16 χ) e a a2 := by
        have h := Em_add_right χ e a a1 a2
        rw [← hax] at h
        exact h
      rw [this, hE1]; linarith
    have ha0' : a = 0 := by
      by_contra hne
      have := S1Aux.pdE χ e a hne
      linarith
    have ha12 : a1 + a2 = 0 := by rw [← hax]; exact ha0'
    -- the coefficients vanish
    have hApz : ∀ γ ∈ Ap, c γ = 0 := by
      refine S1Aux.pos_comb_zero M Ap c ρ (fun γ hγ => hρ γ (hNpos γ ((hAp γ).1 hγ).1)) (fun γ hγ =>
        hc0 γ (Finset.mem_union_left _ hγ)) ?_
      rw [← ha_def, ha0', S1Aux.formP_zero_left]
    have hAnz : ∀ γ ∈ A1 ∪ A2, c γ = 0 := by
      refine S1Aux.pos_comb_zero M (A1 ∪ A2) c ρ (fun γ hγ => ?_) (fun γ hγ =>
        hc0 γ (Finset.mem_union_right _ hγ)) ?_
      · rcases Finset.mem_union.1 hγ with h1 | h2
        · exact hρ γ (hNpos γ ((hA1 γ).1 h1).1)
        · exact hρ γ ((hA2 γ).1 h2).1.1
      · rw [Finset.sum_union hd12, ← ha1_def, ← ha2_def, ha12, S1Aux.formP_zero_left]
    rcases Finset.mem_union.1 ha0 with h | h
    · have := hApz a0 h
      linarith
    · have := hAnz a0 h
      linarith

end Step1

end S3Aux

theorem S3.unitProof_S3 : S3.UNIT_S3 := by
  intro B W _ M _ _ cs χ e q N Y hN hY
  classical
  subst hN
  have hcc : C1.IsCoClosed cs (R0.NQ cs q) := HXH6Aux.nq_cc χ e q
  obtain ⟨ρ, hρ⟩ := S3Aux.exists_rho cs
  obtain ⟨ε, hε, h2b⟩ := S3Aux.exists_eps cs q ρ hρ
  obtain ⟨y, hyY, hy⟩ := S3Aux.step1 χ e q ρ hρ Y hY
  have hccN2 : C1.IsCoClosed cs (R0.NQ cs (q - ε • ρ)) := HXH6Aux.nq_cc χ e (q - ε • ρ)
  have hS2 := S2.unitProof_S2 B W M cs χ e q ρ ε (R0.NQ cs q) (R0.NQ cs (q - ε • ρ)) Y rfl hY hρ hε rfl h2b
  have hS1 := fun R => S1.unitProof_S1 B W M cs χ e q ρ ε (R0.NQ cs q) (R0.NQ cs (q - ε • ρ)) Y R rfl hY hρ hε rfl h2b
  obtain ⟨hdN, -, hroN⟩ := S3Aux.c2parts χ e hcc hY
  have hyN := (hdN y).1 hyY
  -- step 2: every region with N_0^+ = ∅ contains y
  have hreg : ∀ R : Set (B →₀ ℝ), C2.IsPiece χ e (R0.NQ cs (q - ε • ρ)) R → R ⊆ Y →
      C2.NPlus χ e (R0.NQ cs (q - ε • ρ)) R ∩ R0.PhiQ cs q = ∅ → y ∈ R := by
    intro R hR hRY hR0
    obtain ⟨ha1, ha2, ha3, -⟩ := (hS1 R hR hRY).1
    obtain ⟨hdN2, -, -⟩ := S3Aux.c2parts χ e hccN2 hR
    refine (hdN2 y).2 ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · have hγN2 : γ ∈ R0.NQ cs (q - ε • ρ) := hγ.1
      rw [h2b] at hγN2
      rcases hγN2 with hN' | hQ
      · exact hyN.1 γ (ha1 ⟨hγ, hN'⟩)
      · exfalso
        have hmem : γ ∈ C2.NPlus χ e (R0.NQ cs (q - ε • ρ)) R ∩ R0.PhiQ cs q := ⟨hγ, hQ.1.1, hQ.2⟩
        rw [hR0] at hmem
        exact hmem
    · have hγN2 : γ ∈ R0.NQ cs (q - ε • ρ) := hγ.1
      rw [h2b] at hγN2
      rcases hγN2 with hN' | hQ
      · exact hyN.2 γ (ha2 ⟨hγ, hN'⟩)
      · exact hy γ (ha3 (Or.inr ⟨hγ, hQ.1.1, hQ.2⟩))
  -- the region R* of y
  obtain ⟨R1, ⟨hR1p, hR1Y⟩, -⟩ := hS2.1 y hyY
  obtain ⟨Rs, ⟨hRs, hRsY⟩, hRs0, -⟩ := hS2.2 R1 hR1p hR1Y
  have hyRs : y ∈ Rs := hreg Rs hRs hRsY hRs0

  obtain ⟨p, ⟨hpY, hpCl⟩, -, -, hpZ⟩ := (hS1 Rs hRs hRsY).2.2.1
  obtain ⟨-, hclN2, -⟩ := S3Aux.c2parts χ e hccN2 hRs
  have hRo : ∀ β ∈ C2.NMinus χ e (R0.NQ cs (q - ε • ρ)) Rs ∩ R0.PhiQ cs q, β ∈ G5.Ro χ e p := fun β hβ =>
    hclN2 p hpCl β (Or.inr hβ.1) (hpZ β hβ)
  have hsub : ∀ γ ∈ C2.NZero χ e (R0.NQ cs q) Y ∩ R0.PhiQ cs q, γ ∈ G5.Ro χ e p := by
    intro γ hγ
    obtain ⟨hγZ, hγQ⟩ := hγ
    obtain ⟨v, hvY, hvW⟩ := hγZ.2.2
    have hγRo : γ ∈ G5.Ro χ e v := ⟨hγZ.1, hvW⟩
    obtain ⟨Rv, ⟨hRvp, hRvY⟩, hspan⟩ := hS2.1 v hvY
    obtain ⟨Rt, ⟨hRtp, hRtY⟩, hRt0, hspan2⟩ := hS2.2 Rv hRvp hRvY
    have hyRt := hreg Rt hRtp hRtY hRt0
    have hEq : Rt = Rs := S3Aux.piece_eq hRtp hRs hyRt hyRs
    rw [hEq] at hspan2
    have hmem := hspan2 (hspan ⟨hγRo, hγQ⟩)
    have hle : Submodule.span ℝ (C2.NMinus χ e (R0.NQ cs (q - ε • ρ)) Rs ∩ R0.PhiQ cs q) ≤
        Submodule.span ℝ (G5.Ro χ e p) := Submodule.span_mono hRo
    exact S3Aux.Ro_span p hγZ.1 (hle hmem)
  refine ⟨p, hpY, Set.ext fun γ => ⟨fun h => ⟨hroN p hpY h.1, h.2⟩, fun h => ⟨hsub γ h, h.2⟩⟩, ?_⟩
  rintro γ hγ ⟨v, hvY, hvW⟩
  have hnotN : γ ∉ R0.NQ cs q := fun hh => by
    have h1 := hh.2
    rw [hγ.2] at h1
    exact lt_irrefl _ h1
  have hZ : γ ∈ C2.NZero χ e (R0.NQ cs q) Y := ⟨hγ.1, hnotN, v, hvY, hvW⟩
  exact (hsub γ ⟨hZ, hγ.1.1, hγ.2⟩).2.1
