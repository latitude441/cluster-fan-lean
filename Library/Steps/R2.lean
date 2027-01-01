/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0
public import Library.Steps.R1
public import Library.Steps.W4b
public import Library.Steps.E1
public import Library.Steps.Lyr
public import Library.Steps.W3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R2

open F26

/-- `D_q = {v ∈ V_q : -/
def Dq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {v | v ∈ R0.VQ cs q ∧ ∀ γ ∈ R0.PhiQpos cs q, ∀ s : ℕ, W4B.IsLayer χ e γ s →
      (s ≤ χ.order / 2 → E1.formP M γ v ≤ 0) ∧ (χ.order / 2 < s → 0 ≤ E1.formP M γ v)}

/-- the set `Φ_q ∩ xx_m Φ⁺ = {γ ∈ Φ_q : -/
def PosSys {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {γ | γ ∈ R0.PhiQ cs q ∧
    CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))⁻¹ γ ∈ positiveRoots cs}

/--
(a) `D_q` is a closed chamber of the reflection group of `Φ_q` on `V_q` and its positive system is `Φ_q ∩ xx_m Φ⁺`: there is a
regular vector `ρ ∈ V_q` (`(γ, ρ) ≠ 0` for every `γ ∈ Φ_q`) with `Φ_q ∩ xx_m Φ⁺ = {γ ∈ Φ_q : (γ, ρ) > 0}` and
`D_q = {v ∈ V_q : (γ, v) ≥ 0 for every γ ∈ Φ_q ∩ xx_m Φ⁺}`, the closed chamber that contains `ρ`.
(b) `M_o ∈ D_q` for every orbit `o = {b, F b}` of `F` of positive roots with `P_o` orthogonal to `Φ_q`.
(c) `(α_j, v) ≥ 0` for `v ∈ D_q` and `j ∈ J`. -/
def UNIT_R2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
      (∃ ρ ∈ R0.VQ cs q, (∀ γ ∈ R0.PhiQ cs q, E1.formP M γ ρ ≠ 0) ∧
        PosSys χ e q = {γ | γ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M γ ρ} ∧
        Dq χ e q = {v | v ∈ R0.VQ cs q ∧ ∀ γ ∈ PosSys χ e q, 0 ≤ E1.formP M γ v}) ∧
      (∀ b : B →₀ ℝ, b ∈ positiveRoots cs → E3A.Flab (Glue.toF16 χ) e b ∈ positiveRoots cs →
        (∀ δ ∈ R0.PhiQ cs q, E1.formP M δ (R1.Po χ e b) = 0) → R1.Mo χ e b ∈ Dq χ e q) ∧
      (∀ v ∈ Dq χ e q, ∀ j : B, χ.colour j = e → 0 ≤ E1.formP M (simpleRoot j) v)

end R2

namespace HXR2Aux

open F26

section Gen

variable {B : Type} {M : CoxeterMatrix B}

theorem formP_zero_right (x : B →₀ ℝ) : E1.formP M x 0 = 0 := by
  unfold E1.formP
  rw [map_zero]
  ring

theorem formP_neg_right (x u : B →₀ ℝ) : E1.formP M x (-u) = -E1.formP M x u := by
  unfold E1.formP
  rw [map_neg]
  ring

theorem formP_neg_left (u v : B →₀ ℝ) : E1.formP M (-u) v = -E1.formP M u v := by
  unfold E1.formP
  rw [LinearMap.BilinForm.neg_left]
  ring

theorem formP_symm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by
  unfold E1.formP
  rw [F16.Glue.geometricForm_comm]

/-- the form `(x, y)` as a bilinear form. -/
noncomputable def Bf (M : CoxeterMatrix B) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  (2 : ℝ) • F16.CoxeterMatrix.geometricForm M

theorem Bf_apply (x y : B →₀ ℝ) : Bf M x y = E1.formP M x y := by
  simp [Bf, E1.formP]

theorem sum_pos_of_nonneg [Fintype B] (z : B →₀ ℝ) (hz : z ≠ 0) (h : ∀ k, 0 ≤ z k) : 0 < ∑ k, z k := by
  obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hz (Finsupp.ext (fun k => by simpa using hcon k))
  have hk' : 0 < z k := lt_of_le_of_ne (h k) (Ne.symm hk)
  exact Finset.sum_pos' (fun i _ => h i) ⟨k, Finset.mem_univ _, hk'⟩

theorem sum_neg_of_nonpos [Fintype B] (z : B →₀ ℝ) (hz : z ≠ 0) (h : ∀ k, z k ≤ 0) : ∑ k, z k < 0 := by
  have := sum_pos_of_nonneg (-z) (neg_ne_zero.2 hz) (fun k => by simpa using h k)
  simpa [Finset.sum_neg_distrib] using this

end Gen

/-- Riesz representation on a subspace for a symmetric positive definite form on a finite dimensional space. -/
theorem exists_rep {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ v, v ≠ 0 → 0 < Bf v v)
    (U : Submodule ℝ V) (y : V) : ∃ ρ ∈ U, ∀ u ∈ U, Bf u ρ = Bf u y := by
  let Br : LinearMap.BilinForm ℝ U := Bf.restrict U
  have hBr : ∀ x n : U, Br x n = Bf (x : V) (n : V) := fun x n => rfl
  have key : ∀ x : U, (∀ n : U, Br x n = 0) → x = 0 := by
    intro x hx
    by_contra hne
    have hx0 : (x : V) ≠ 0 := fun h => hne (Subtype.ext (by simpa using h))
    have h1 := hpos (x : V) hx0
    have h2 := hx x
    rw [hBr] at h2
    linarith
  have hnd : Br.Nondegenerate :=
    ⟨key, fun n hn => key n (fun m => by rw [hBr, hsymm, ← hBr]; exact hn m)⟩
  let f : Module.Dual ℝ U := (Bf.flip y).comp U.subtype
  refine ⟨((Br.toDual hnd).symm f : U), ((Br.toDual hnd).symm f).2, fun u hu => ?_⟩
  have h := LinearMap.BilinForm.apply_toDual_symm_apply (B := Br) (hB := hnd) f ⟨u, hu⟩
  rw [hsymm]
  exact h

section Cox

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

theorem form_rep (cs : CoxeterSystem M W) (w : W) (a b : B →₀ ℝ) :
    E1.formP M (CoxeterSystem.geometricRepresentation cs w a) (CoxeterSystem.geometricRepresentation cs w b) =
      E1.formP M a b := by
  unfold E1.formP
  exact congrArg (fun t => (2 : ℝ) * t) (F26.Glue.geometricForm_geometricRepresentation cs w a b)

theorem form_sum_fund [Finite W] (cs : CoxeterSystem M W) (y : B →₀ ℝ) :
    E1.formP M y (∑ k, TWM.fundW M k) = ∑ k, y k := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h2 : E1.formP M y (TWM.fundW M k) = y k := by
    rw [formP_symm]
    exact HXE1Aux.weight_pair cs k y
  exact h2

theorem form_rep_rho0 [Finite W] (cs : CoxeterSystem M W) (w : W) (γ : B →₀ ℝ) :
    E1.formP M γ (CoxeterSystem.geometricRepresentation cs w (∑ k, TWM.fundW M k)) =
      ∑ k, (CoxeterSystem.geometricRepresentation cs w⁻¹ γ) k := by
  have h := form_rep cs w⁻¹ γ (CoxeterSystem.geometricRepresentation cs w (∑ k, TWM.fundW M k))
  rw [F26.Glue.geometricRepresentation_inv_apply_apply] at h
  rw [← h]
  exact form_sum_fund cs _

theorem posroot_def {cs : CoxeterSystem M W} {b : B →₀ ℝ} (h : b ∈ positiveRoots cs) :
    b ∈ roots cs ∧ IsNonneg b := h

theorem mk_posroot {cs : CoxeterSystem M W} {b : B →₀ ℝ} (h1 : b ∈ roots cs) (h2 : IsNonneg b) :
    b ∈ positiveRoots cs := ⟨h1, h2⟩

theorem mem_PhiQ_def {cs : CoxeterSystem M W} {q γ : B →₀ ℝ} :
    γ ∈ R0.PhiQ cs q ↔ γ ∈ roots cs ∧ E1.formP M γ q = 0 := Iff.rfl

theorem mem_PhiQpos_def {cs : CoxeterSystem M W} {q γ : B →₀ ℝ} :
    γ ∈ R0.PhiQpos cs q ↔ γ ∈ positiveRoots cs ∧ E1.formP M γ q = 0 := Iff.rfl

theorem mem_Dq_def {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (q v : B →₀ ℝ) :
    v ∈ R2.Dq χ e q ↔ v ∈ R0.VQ cs q ∧ ∀ γ ∈ R0.PhiQpos cs q, ∀ s : ℕ, W4B.IsLayer χ e γ s →
      (s ≤ χ.order / 2 → E1.formP M γ v ≤ 0) ∧ (χ.order / 2 < s → 0 ≤ E1.formP M γ v) := Iff.rfl

theorem mem_PosSys_def {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (q γ : B →₀ ℝ) :
    γ ∈ R2.PosSys χ e q ↔ γ ∈ R0.PhiQ cs q ∧
      CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))⁻¹ γ ∈
        positiveRoots cs := Iff.rfl

/-- a root is nonnegative or its negative is, and not both. -/
theorem root_split [Finite W] {cs : CoxeterSystem M W} {β : B →₀ ℝ} (h : β ∈ roots cs) :
    (IsNonneg β ∨ IsNonneg (-β)) ∧ ¬ (IsNonneg β ∧ IsNonneg (-β)) := by
  obtain ⟨h1, h2⟩ := F26.Glue.root_nonneg_or_nonpos cs β h
  have e1 : IsNonneg (-β) ↔ ∀ i, β i ≤ 0 := by
    unfold IsNonneg
    constructor
    · intro hh i
      have := hh i
      simp only [Finsupp.coe_neg, Pi.neg_apply] at this
      linarith
    · intro hh i
      have := hh i
      simp only [Finsupp.coe_neg, Pi.neg_apply]
      linarith
  rw [e1]
  exact ⟨h1, h2⟩

theorem mem_aPos_of_pos [Finite W] (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) :
    b ∈ F16.aPos cs := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  have hb' : b ∈ F16.positiveRoots cs := hb
  obtain ⟨⟨w, i, hwi⟩, hnn⟩ := hb'
  unfold F16.aPos
  apply Finset.mem_union_left
  rw [Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨(w, i), Finset.mem_univ _, hwi⟩, hnn⟩

theorem Mo_mem_VQ [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (b : B →₀ ℝ) (hb : b ∈ positiveRoots cs) : R1.Mo χ e b ∈ R0.VQ cs q := by
  classical
  have hW3 := (W3.unitProof_W3 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.1
  have hbA : b ∈ F16.aPos cs := mem_aPos_of_pos cs hb
  have hbn : ¬ ∃ j : B, (Glue.toF16 χ).colour j = e ∧ b = -simpleRoot j := by
    rintro ⟨j, -, hj⟩
    have h1 := (posroot_def hb).2 j
    rw [hj] at h1
    have h2 : (simpleRoot j : B →₀ ℝ) j = 1 := F26.Glue.simpleRoot_apply_self j
    simp only [Finsupp.coe_neg, Pi.neg_apply, h2] at h1
    linarith
  have h6 := hW3 b hbA hbn
  have h6' : E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) =
      -(CoxeterSystem.geometricRepresentation cs (χ.prod e) (E1.lamP (Glue.toF16 χ) e b)) := h6
  have key : ∀ (a S : B →₀ ℝ), a + -(a - S) = S := fun a S => by abel
  have hMo : R1.Mo χ e b = (1 / 2 : ℝ) • (∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e),
      E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e b) • simpleRoot j) := by
    unfold R1.Mo
    rw [h6', F26.Glue.prod_apply cs χ e, key]
    rfl
  rw [hMo]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ ?_))
  apply Submodule.subset_span
  exact (show simpleRoot j ∈ roots cs ∧ E1.formP M (simpleRoot j) q = 0 from
    ⟨F26.Glue.simpleRoot_mem_roots cs j, hq j (Finset.mem_filter.1 hj).2⟩)

end Cox

end HXR2Aux

theorem R2.unitProof_R2 : R2.UNIT_R2 := by
  intro B W _ M _ _ cs hirr hn χ e q hq
  classical
  have hLYR := LYR.unitProof_LYR B W M cs hirr χ e
  have hlay : ∀ γ ∈ F26.positiveRoots cs, ∃ s : ℕ, W4B.IsLayer χ e γ s :=
    fun γ hγ => (hLYR.2.2.1 γ hγ).exists
  have hiff : ∀ γ : B →₀ ℝ, ∀ t : ℕ, W4B.IsLayer χ e γ t →
      (t ≤ χ.order / 2 ↔ F26.IsNonneg (-(F26.CoxeterSystem.geometricRepresentation cs
        (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))⁻¹ γ))) :=
    fun γ t ht => hLYR.2.2.2 γ t ht (χ.order / 2) (Nat.div_le_self _ _)
  -- the vector rho0 and y = xx_m rho0
  set g : (B →₀ ℝ) → (B →₀ ℝ) := fun γ => F26.CoxeterSystem.geometricRepresentation cs
    (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))⁻¹ γ with hg
  have hgroot : ∀ γ ∈ F26.roots cs, g γ ∈ F26.roots cs :=
    fun γ hγ => F26.Glue.geometricRepresentation_mem_roots cs _ hγ
  have hgneg : ∀ γ, g (-γ) = -g γ := fun γ => map_neg _ γ
  -- the vector rho
  obtain ⟨ρ, hρU, hρ⟩ := HXR2Aux.exists_rep (HXR2Aux.Bf M)
    (fun x y => by rw [HXR2Aux.Bf_apply, HXR2Aux.Bf_apply, HXR2Aux.formP_symm])
    (fun v hv => by
      rw [HXR2Aux.Bf_apply]
      unfold E1.formP
      have := F26.Glue.geometricForm_pos cs v hv
      have h2 : (0 : ℝ) < F16.CoxeterMatrix.geometricForm M v v := this
      linarith)
    (R0.VQ cs q)
    (F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))
      (∑ k, TWM.fundW M k))
  have hρ' : ∀ u ∈ R0.VQ cs q, E1.formP M u ρ = E1.formP M u
      (F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))
        (∑ k, TWM.fundW M k)) := by
    intro u hu
    have := hρ u hu
    rwa [HXR2Aux.Bf_apply, HXR2Aux.Bf_apply] at this
  have hPhiQ_VQ : ∀ γ ∈ R0.PhiQ cs q, γ ∈ R0.VQ cs q := fun γ hγ => Submodule.subset_span hγ
  -- pairing of a point of Phi_q with rho
  have hpair : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ ρ = ∑ k, (g γ) k := by
    intro γ hγ
    rw [hρ' γ (hPhiQ_VQ γ hγ)]
    exact HXR2Aux.form_rep_rho0 cs _ γ
  have hsign : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ ρ ≠ 0 ∧ (0 < E1.formP M γ ρ ↔ F26.IsNonneg (g γ)) := by
    intro γ hγ
    have hr : g γ ∈ F26.roots cs := hgroot γ ((HXR2Aux.mem_PhiQ_def.1 hγ).1)
    have hne : g γ ≠ 0 := F26.Glue.root_ne_zero cs hr
    obtain ⟨hs1, hs2⟩ := F26.Glue.root_nonneg_or_nonpos cs (g γ) hr
    rw [hpair γ hγ]
    rcases hs1 with hnn | hnp
    · have := HXR2Aux.sum_pos_of_nonneg (g γ) hne hnn
      exact ⟨ne_of_gt this, ⟨fun _ => hnn, fun _ => this⟩⟩
    · have := HXR2Aux.sum_neg_of_nonpos (g γ) hne hnp
      refine ⟨ne_of_lt this, ⟨fun h => absurd h (not_lt.2 this.le), fun hnn => absurd ⟨hnn, hnp⟩ hs2⟩⟩
  -- the positive system
  have hPos : R2.PosSys χ e q = {γ | γ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M γ ρ} := by
    ext γ
    rw [HXR2Aux.mem_PosSys_def]
    show γ ∈ R0.PhiQ cs q ∧ g γ ∈ F26.positiveRoots cs ↔ γ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M γ ρ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ((hsign γ h1).2).2 (HXR2Aux.posroot_def h2).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, HXR2Aux.mk_posroot (hgroot γ (HXR2Aux.mem_PhiQ_def.1 h1).1) (((hsign γ h1).2).1 h2)⟩
  refine ⟨⟨ρ, hρU, fun γ hγ => (hsign γ hγ).1, hPos, ?_⟩, ?_, ?_⟩
  · -- D_q as the closed chamber of the positive system
    ext v
    rw [HXR2Aux.mem_Dq_def]
    show _ ↔ v ∈ R0.VQ cs q ∧ ∀ γ ∈ R2.PosSys χ e q, 0 ≤ E1.formP M γ v
    constructor
    · rintro ⟨hvU, hv⟩
      refine ⟨hvU, fun γ hγ => ?_⟩
      obtain ⟨hγQ, hγp⟩ := (HXR2Aux.mem_PosSys_def χ e q γ).1 hγ
      obtain ⟨hγr, hγq⟩ := HXR2Aux.mem_PhiQ_def.1 hγQ
      have hgp : F26.IsNonneg (g γ) := (HXR2Aux.posroot_def hγp).2
      rcases (HXR2Aux.root_split hγr).1 with hnn | hneg
      · -- gamma positive
        have hmem : γ ∈ R0.PhiQpos cs q := HXR2Aux.mem_PhiQpos_def.2 ⟨HXR2Aux.mk_posroot hγr hnn, hγq⟩
        obtain ⟨s, hs⟩ := hlay γ (HXR2Aux.mk_posroot hγr hnn)
        have hv' := hv γ hmem s hs
        by_cases hsm : s ≤ χ.order / 2
        · exfalso
          have h1 := (hiff γ s hs).1 hsm
          have hr : g γ ∈ F26.roots cs := hgroot γ hγr
          have hsp := (F26.Glue.root_nonneg_or_nonpos cs (g γ) hr).2
          refine hsp ⟨hgp, fun i => ?_⟩
          have := h1 i
          simp only [Finsupp.coe_neg, Pi.neg_apply] at this
          linarith
        · exact hv'.2 (by omega)
      · -- gamma negative
        have hnr : -γ ∈ F26.roots cs := (F26.Glue.neg_mem_roots_iff cs γ).2 hγr
        have hnq : E1.formP M (-γ) q = 0 := by rw [HXR2Aux.formP_neg_left, hγq]; ring
        have hmem : -γ ∈ R0.PhiQpos cs q := HXR2Aux.mem_PhiQpos_def.2 ⟨HXR2Aux.mk_posroot hnr hneg, hnq⟩
        obtain ⟨s, hs⟩ := hlay (-γ) (HXR2Aux.mk_posroot hnr hneg)
        have hv' := hv (-γ) hmem s hs
        by_cases hsm : s ≤ χ.order / 2
        · have := hv'.1 hsm
          rw [HXR2Aux.formP_neg_left] at this
          linarith
        · exfalso
          have h1 := (hiff (-γ) s hs)
          have h2 : ¬ F26.IsNonneg (-(g (-γ))) := fun h => hsm (h1.2 h)
          apply h2
          rw [hgneg, neg_neg]
          exact hgp
    · rintro ⟨hvU, hv⟩
      refine ⟨hvU, fun γ hγ s hs => ?_⟩
      obtain ⟨hγp, hγq⟩ := HXR2Aux.mem_PhiQpos_def.1 hγ
      obtain ⟨hγr, hγn⟩ := HXR2Aux.posroot_def hγp
      have hQ : γ ∈ R0.PhiQ cs q := HXR2Aux.mem_PhiQ_def.2 ⟨hγr, hγq⟩
      refine ⟨fun hsm => ?_, fun hsm => ?_⟩
      · have h1 := (hiff γ s hs).1 hsm
        have hnr : -γ ∈ F26.roots cs := (F26.Glue.neg_mem_roots_iff cs γ).2 hγr
        have hnq : E1.formP M (-γ) q = 0 := by rw [HXR2Aux.formP_neg_left, hγq]; ring
        have hmem : -γ ∈ R2.PosSys χ e q := by
          rw [HXR2Aux.mem_PosSys_def]
          refine ⟨HXR2Aux.mem_PhiQ_def.2 ⟨hnr, hnq⟩, ?_⟩
          have e1 : g (-γ) = -g γ := hgneg γ
          have e2 : F26.CoxeterSystem.geometricRepresentation cs
              (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2))⁻¹ (-γ) ∈ F26.positiveRoots cs := by
            show g (-γ) ∈ F26.positiveRoots cs
            rw [e1]
            exact HXR2Aux.mk_posroot (by simpa using hgroot γ hγr |> (F26.Glue.neg_mem_roots_iff cs _).2) h1
          exact e2
        have := hv (-γ) hmem
        rw [HXR2Aux.formP_neg_left] at this
        linarith
      · have h1 : ¬ F26.IsNonneg (-(g γ)) := fun h => (not_le.2 hsm) ((hiff γ s hs).2 h)
        have hr : g γ ∈ F26.roots cs := hgroot γ hγr
        rcases (HXR2Aux.root_split hr).1 with hnn | hneg
        · have hmem : γ ∈ R2.PosSys χ e q := by
            rw [HXR2Aux.mem_PosSys_def]
            exact ⟨hQ, HXR2Aux.mk_posroot hr hnn⟩
          exact hv γ hmem
        · exact absurd hneg h1
  · -- (b)
    intro b hb hFb hPo
    refine (HXR2Aux.mem_Dq_def χ e q _).2 ⟨HXR2Aux.Mo_mem_VQ cs χ e q hq b hb, ?_⟩
    intro γ hγ s hs
    obtain ⟨hγp, hγq⟩ := HXR2Aux.mem_PhiQpos_def.1 hγ
    have hQ : γ ∈ R0.PhiQ cs q := HXR2Aux.mem_PhiQ_def.2 ⟨(HXR2Aux.posroot_def hγp).1, hγq⟩
    exact R1.unitProof_R1 B W M cs hirr hn χ e b hb hFb γ hγp (hPo γ hQ) s hs
  · -- (c)
    intro v hv j hj
    simp only [R2.Dq, Set.mem_ofPred_eq] at hv
    have hL : W4B.IsLayer χ e (F26.simpleRoot j) χ.order := (W4B.unitProof_W4B B W M cs hirr χ e).2.2 j hj
    have hpos : F26.simpleRoot j ∈ R0.PhiQpos cs q := by
      simp only [R0.PhiQpos, Set.mem_ofPred_eq]
      exact ⟨F26.Glue.simpleRoot_mem_positiveRoots cs j, hq j hj⟩
    have h1 : 1 ≤ χ.order := hL.1
    exact (hv.2 _ hpos _ hL).2 (by omega)
