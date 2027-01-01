/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Conj
public import Library.Base070.ParaSet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70.ConjFix

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "𝔰" => F16.CoxeterSystem.geometricRepresentation
local notation "𝔅" => F16.CoxeterMatrix.geometricForm M

open F70.Conj in

theorem conj_core_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (x vX y0 ψ : B →₀ ℝ) (t cX cT : W)
    (hy0 : ∀ i, 0 < 𝔅 (F16.simpleRoot i) y0)
    (htt : t * t = 1) (hcTT : cT * cT = 1)
    (hcTx : 𝔰 cs cT x = -x) (hw1x : 𝔰 cs (t * cX * t) x = -x) (htvX : 𝔰 cs t vX = -x)
    (hcTψ : 𝔰 cs cT ψ = ψ) (hw1ψ : 𝔰 cs (t * cX * t) ψ = ψ)
    (hsT : ∀ β ∈ F16.roots cs, 𝔅 β x = 0 → (0 < 𝔅 (𝔰 cs cT β) y0 ↔ 0 < 𝔅 β y0))
    (hsX : ∀ β ∈ F16.roots cs, 𝔅 β vX = 0 → (0 < 𝔅 (𝔰 cs cX β) y0 ↔ 0 < 𝔅 β y0)) :
    ∃ h : W, 𝔰 cs h ψ = ψ ∧ 𝔰 cs h x = x ∧ t * cX * t = h * cT * h⁻¹ := by
  have hσtt : ∀ v, 𝔰 cs t (𝔰 cs t v) = v := fun v => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, htt, F16.Glue.geometricRepresentation_one_apply]
  have hroot : ∀ (g : W) {β : B →₀ ℝ}, β ∈ F16.roots cs → 𝔰 cs g β ∈ F16.roots cs :=
    fun g _ hβ => F16.Glue.geometricRepresentation_mem_roots cs g hβ
  have hU : ∀ β : B →₀ ℝ, (∀ v ∈ ({ψ, x} : Set (B →₀ ℝ)), 𝔅 β v = 0) ↔ 𝔅 β ψ = 0 ∧ 𝔅 β x = 0 := by
    intro β
    constructor
    · intro hb
      exact ⟨hb ψ (Set.mem_insert ψ {x}), hb x (Set.mem_insert_of_mem ψ rfl)⟩
    · rintro ⟨h1, h2⟩ v hv
      rcases hv with rfl | hv
      · exact h1
      · rw [Set.mem_singleton_iff.mp hv]
        exact h2
  have hUfix : ∀ g : W, (∀ v ∈ ({ψ, x} : Set (B →₀ ℝ)), 𝔰 cs g v = v) ↔ 𝔰 cs g ψ = ψ ∧ 𝔰 cs g x = x := by
    intro g
    constructor
    · intro hg
      exact ⟨hg ψ (Set.mem_insert ψ {x}), hg x (Set.mem_insert_of_mem ψ rfl)⟩
    · rintro ⟨h1, h2⟩ v hv
      rcases hv with rfl | hv
      · exact h1
      · rw [Set.mem_singleton_iff.mp hv]
        exact h2
  have hy0ne : ∀ β ∈ F16.roots cs, (∀ v ∈ ({ψ, x} : Set (B →₀ ℝ)), 𝔅 β v = 0) → 𝔅 β y0 ≠ 0 :=
    fun β hβ _ => form_ne_zero_of_open cs hy0 hβ
  have hy1ne : ∀ β ∈ F16.roots cs, (∀ v ∈ ({ψ, x} : Set (B →₀ ℝ)), 𝔅 β v = 0) → 𝔅 β (𝔰 cs t y0) ≠ 0 := by
    intro β hβ _
    rw [F59.BaseApi.bh_form_sigma_right]
    exact form_ne_zero_of_open cs hy0 (hroot _ hβ)
  obtain ⟨h, ⟨hhU, hhs⟩, -⟩ :=
    F70.ParaSet.stab_posSys_simply_transitive_set cs {ψ, x} y0 (𝔰 cs t y0) hy0ne hy1ne
  obtain ⟨hhψ, hhx⟩ := (hUfix h).mp hhU
  have hhinv : ∀ {v : B →₀ ℝ}, 𝔰 cs h v = v → 𝔰 cs h⁻¹ v = v := by
    intro v hv
    conv_lhs => rw [← hv]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs h v
  -- w1 = t cX t preserves the sign of y1 = σ(t) y0 on Φ ∩ x^⊥
  have hsw : ∀ γ ∈ F16.roots cs, 𝔅 γ x = 0 →
      (0 < 𝔅 (𝔰 cs (t * cX * t) γ) (𝔰 cs t y0) ↔ 0 < 𝔅 γ (𝔰 cs t y0)) := by
    intro γ hγ hγx
    have e1 : 𝔅 (𝔰 cs (t * cX * t) γ) (𝔰 cs t y0) = 𝔅 (𝔰 cs cX (𝔰 cs t γ)) y0 := by
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricForm_geometricRepresentation]
    have e2 : 𝔅 γ (𝔰 cs t y0) = 𝔅 (𝔰 cs t γ) y0 := by
      conv_lhs => rw [← hσtt γ]
      rw [F16.Glue.geometricForm_geometricRepresentation]
    have hv : 𝔅 (𝔰 cs t γ) vX = 0 := by
      rw [← hσtt vX, F16.Glue.geometricForm_geometricRepresentation, htvX, map_neg, hγx, neg_zero]
    rw [e1, e2]
    exact hsX _ (hroot t hγ) hv
  set g1 : W := cT * (h⁻¹ * ((t * cX * t) * h)) with hg1
  have hg1v : ∀ v : B →₀ ℝ, 𝔰 cs g1 v = 𝔰 cs cT (𝔰 cs h⁻¹ (𝔰 cs (t * cX * t) (𝔰 cs h v))) := by
    intro v
    rw [hg1, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_mul_apply]
  have hg1x : 𝔰 cs g1 x = x := by
    rw [hg1v, hhx, hw1x, map_neg, hhinv hhx, map_neg, hcTx, neg_neg]
  have hg1ψ : 𝔰 cs g1 ψ = ψ := by
    rw [hg1v, hhψ, hw1ψ, hhinv hhψ, hcTψ]
  have hg1s : ∀ β ∈ F16.roots cs, (∀ v ∈ ({ψ, x} : Set (B →₀ ℝ)), 𝔅 β v = 0) →
      (0 < 𝔅 (𝔰 cs g1 β) y0 ↔ 0 < 𝔅 β y0) := by
    intro β hβ hβU
    obtain ⟨hβψ, hβx⟩ := (hU β).mp hβU
    have h1x : 𝔅 (𝔰 cs h β) x = 0 := by rw [form_fix cs h hhx, hβx]
    have h1ψ : 𝔅 (𝔰 cs h β) ψ = 0 := by rw [form_fix cs h hhψ, hβψ]
    have h2x : 𝔅 (𝔰 cs (t * cX * t) (𝔰 cs h β)) x = 0 := by rw [form_neg cs _ hw1x, h1x, neg_zero]
    have h2ψ : 𝔅 (𝔰 cs (t * cX * t) (𝔰 cs h β)) ψ = 0 := by rw [form_fix cs _ hw1ψ, h1ψ]
    have h3x : 𝔅 (𝔰 cs h⁻¹ (𝔰 cs (t * cX * t) (𝔰 cs h β))) x = 0 := by rw [form_fix cs _ (hhinv hhx), h2x]
    have h3ψ : 𝔅 (𝔰 cs h⁻¹ (𝔰 cs (t * cX * t) (𝔰 cs h β))) ψ = 0 := by
      rw [form_fix cs _ (hhinv hhψ), h2ψ]
    have hβ1 := hroot h hβ
    have hβ2 := hroot (t * cX * t) hβ1
    have hβ3 := hroot h⁻¹ hβ2
    rw [hg1v, hsT _ hβ3 h3x, ← hhs _ hβ3 ((hU _).mpr ⟨h3ψ, h3x⟩),
      F16.Glue.geometricRepresentation_apply_inv_apply, hsw _ hβ1 h1x, hhs _ hβ hβU]
  have hone : (∀ v ∈ ({ψ, x} : Set (B →₀ ℝ)), 𝔰 cs 1 v = v) ∧
      ∀ β ∈ F16.roots cs, (∀ v ∈ ({ψ, x} : Set (B →₀ ℝ)), 𝔅 β v = 0) → (0 < 𝔅 (𝔰 cs 1 β) y0 ↔ 0 < 𝔅 β y0) :=
    ⟨fun v _ => F16.Glue.geometricRepresentation_one_apply cs v, fun β _ _ => by
      rw [F16.Glue.geometricRepresentation_one_apply]⟩
  have hg1one : g1 = 1 :=
    (F70.ParaSet.stab_posSys_simply_transitive_set cs {ψ, x} y0 y0 hy0ne hy0ne).unique
      ⟨(hUfix g1).mpr ⟨hg1ψ, hg1x⟩, hg1s⟩ hone
  refine ⟨h, hhψ, hhx, ?_⟩
  have hinv : cT⁻¹ = cT := inv_eq_of_mul_eq_one_right hcTT
  have h2 : h⁻¹ * ((t * cX * t) * h) = cT⁻¹ := eq_inv_of_mul_eq_one_right hg1one
  rw [hinv] at h2
  calc t * cX * t = h * (h⁻¹ * ((t * cX * t) * h)) * h⁻¹ := by group
    _ = h * cT * h⁻¹ := by rw [h2]

theorem cap_conj_fix [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hcap : F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j))
    (ψ : B →₀ ℝ)
    (hψT : F16.CoxeterSystem.geometricRepresentation cs
        ((Finset.univ.filter fun j => χ.colour j = !b ∧ u j ≠ 0).noncommProd cs.simple
          (fun i hi j hj _ => χ.comm i j
            ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
              (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm))) ψ = ψ)
    (hψ1 : F16.CoxeterSystem.geometricRepresentation cs
        (F16.rootRefl cs u *
          (Finset.univ.filter fun j => χ.colour j = b ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)) *
          F16.rootRefl cs u) ψ = ψ) :
    ∃ h : W, F16.CoxeterSystem.geometricRepresentation cs h ψ = ψ ∧
      F16.CoxeterSystem.geometricRepresentation cs h
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) =
        (Finset.univ.filter fun j => χ.colour j = !b).sum (fun j => u j • F16.simpleRoot j) ∧
      F16.rootRefl cs u *
          (Finset.univ.filter fun j => χ.colour j = b ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)) *
          F16.rootRefl cs u =
        h * (Finset.univ.filter fun j => χ.colour j = !b ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)) * h⁻¹ := by
  have hsplit := F70.Conj.split_u χ b u
  have huu : 𝔅 u u = 1 := F70.Ncp.form_root_self cs hu
  have hsum : 𝔅 u ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) +
      𝔅 u ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) = 1 := by
    rw [← map_add, ← hsplit]
    exact huu
  have hhalfX : 𝔅 u ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) = 1 / 2 := by
    linarith
  have hhalfY : 𝔅 u ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) = 1 / 2 := by
    linarith
  have hone : (2 * (1 / 2 : ℝ)) • u = u := by norm_num
  have key : ∀ a c : B →₀ ℝ, u = a + c → a - u = -c := fun a c h => by rw [h]; abel
  have htvX : 𝔰 cs (F16.rootRefl cs u)
      ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) =
      -((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) := by
    rw [F44.Vert.rootRefl_apply cs hu, hhalfX, hone]
    exact key _ _ hsplit
  have htvY : 𝔰 cs (F16.rootRefl cs u)
      ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) =
      -((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) := by
    rw [F44.Vert.rootRefl_apply cs hu, hhalfY, hone]
    exact key _ _ (hsplit.trans (add_comm _ _))
  obtain ⟨y0, hy0⟩ := F70.Ncp.exists_openChamber cs
  refine conj_core_fix cs _ _ y0 ψ _ _ _ hy0 (F44.Vert.rootRefl_mul_self cs hu)
    (F70.Ncp.noncommProd_mul_self cs _ _) (F70.Conj.ncp_part cs χ (!b) u) ?_ htvX hψT hψ1
    (fun β hβ hβx => F70.Conj.ncp_sign cs χ (!b) u hy0 hβ hβx)
    (fun β hβ hβx => F70.Conj.ncp_sign cs χ b u hy0 hβ hβx)
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, htvY, map_neg,
    F70.Conj.ncp_part cs χ b u, neg_neg, htvX]

end F70.ConjFix
