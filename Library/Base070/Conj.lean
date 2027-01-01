/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Para
public import Library.Base044.Main
public import Library.Base059.BaseApi
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70.Conj

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "𝔰" => F16.CoxeterSystem.geometricRepresentation
local notation "𝔅" => F16.CoxeterMatrix.geometricForm M

/-- `B(σ g β, x) = B(β, x)` when `σ g` fixes `x`. -/
theorem form_fix (cs : CoxeterSystem M W) (g : W) {x : B →₀ ℝ} (hx : 𝔰 cs g x = x) (β : B →₀ ℝ) :
    𝔅 (𝔰 cs g β) x = 𝔅 β x := by
  conv_lhs => rw [← hx]
  exact F16.Glue.geometricForm_geometricRepresentation cs g β x

/-- `B(σ g β, x) = -B(β, x)` when `σ g` negates `x`. -/
theorem form_neg (cs : CoxeterSystem M W) (g : W) {x : B →₀ ℝ} (hx : 𝔰 cs g x = -x) (β : B →₀ ℝ) :
    𝔅 (𝔰 cs g β) x = -𝔅 β x := by
  have h : x = -(𝔰 cs g x) := by rw [hx, neg_neg]
  conv_lhs => rw [h]
  rw [map_neg, F16.Glue.geometricForm_geometricRepresentation]

/-- An open point pairs non-trivially with every root. -/
theorem form_ne_zero_of_open [Fintype B] (cs : CoxeterSystem M W) {z : B →₀ ℝ}
    (hz : ∀ i, 0 < 𝔅 (F16.simpleRoot i) z) {β : B →₀ ℝ} (hβ : β ∈ F16.roots cs) : 𝔅 β z ≠ 0 := by
  intro h0
  rcases (F8.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
  · have h1 := (F70.Para.mem_positiveRoots_iff_form_pos cs hz hβ).mp ⟨hβ, hnn⟩
    linarith
  · have hβ' : -β ∈ F16.roots cs := (F16.Glue.neg_mem_roots_iff cs β).mpr hβ
    have hnn : F16.IsNonneg (-β) := fun i => by
      have := hnp i
      rw [Finsupp.neg_apply]
      linarith
    have h1 := (F70.Para.mem_positiveRoots_iff_form_pos cs hz hβ').mp ⟨hβ', hnn⟩
    rw [map_neg, LinearMap.neg_apply, h0] at h1
    linarith

/-- Sign transfer: if `g` maps the `z`-positive roots of `Φ ∩ v^⊥` to `z`-positive vectors, it preserves the `z`-sign on
`Φ ∩ v^⊥`. -/
theorem sign_iff_of_pos [Fintype B] (cs : CoxeterSystem M W) {z : B →₀ ℝ}
    (hz : ∀ i, 0 < 𝔅 (F16.simpleRoot i) z) (v : B →₀ ℝ) (g : W)
    (hg : ∀ γ ∈ F16.roots cs, 𝔅 γ v = 0 → 0 < 𝔅 γ z → 0 < 𝔅 (𝔰 cs g γ) z)
    {β : B →₀ ℝ} (hβ : β ∈ F16.roots cs) (hβv : 𝔅 β v = 0) :
    (0 < 𝔅 (𝔰 cs g β) z ↔ 0 < 𝔅 β z) := by
  constructor
  · intro hpos
    by_contra hn
    have hne := form_ne_zero_of_open cs hz hβ
    have hlt : 𝔅 β z < 0 := lt_of_le_of_ne (not_lt.mp hn) hne
    have hβ' : -β ∈ F16.roots cs := (F16.Glue.neg_mem_roots_iff cs β).mpr hβ
    have h1 := hg (-β) hβ' (by rw [map_neg, LinearMap.neg_apply, hβv, neg_zero])
      (by rw [map_neg, LinearMap.neg_apply]; linarith)
    rw [map_neg, map_neg, LinearMap.neg_apply] at h1
    linarith
  · exact hg β hβ hβv

/-- `B(α_k, Σ_{colour j = c} u_j α_j) = u_k` for `k` of colour `c`. -/
theorem form_simpleRoot_part [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool)
    (u : B →₀ ℝ) {k : B} (hk : χ.colour k = c) :
    𝔅 (F16.simpleRoot k) ((Finset.univ.filter fun j => χ.colour j = c).sum fun j => u j • F16.simpleRoot j) = u k := by
  rw [map_sum, Finset.sum_eq_single k]
  · rw [map_smul, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
  · intro j hj hjk
    rw [map_smul, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hjk)
      (hk.trans (Finset.mem_filter.mp hj).2.symm), smul_zero]
  · intro hk'
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hk'

/-- Dropping the zero coefficients. -/
theorem part_eq_sum_supp [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool)
    (u : B →₀ ℝ) :
    ((Finset.univ.filter fun j => χ.colour j = c ∧ u j ≠ 0).sum fun j => u j • F16.simpleRoot j) =
      (Finset.univ.filter fun j => χ.colour j = c).sum fun j => u j • F16.simpleRoot j := by
  rw [← Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_smul]

/-- `σ(c_{c,u}) u_c = -u_c`. -/
theorem ncp_part [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)
    (u : B →₀ ℝ) :
    𝔰 cs ((Finset.univ.filter fun j => χ.colour j = c ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)))
      ((Finset.univ.filter fun j => χ.colour j = c).sum fun j => u j • F16.simpleRoot j) =
    -((Finset.univ.filter fun j => χ.colour j = c).sum fun j => u j • F16.simpleRoot j) := by
  refine (F70.Ncp.noncommProd_apply cs _ _ _).trans ?_
  have hs : (∑ k ∈ (Finset.univ.filter fun j => χ.colour j = c ∧ u j ≠ 0),
      (2 * 𝔅 (F16.simpleRoot k)
        ((Finset.univ.filter fun j => χ.colour j = c).sum fun j => u j • F16.simpleRoot j)) • F16.simpleRoot k) =
      (2 : ℝ) • ((Finset.univ.filter fun j => χ.colour j = c).sum fun j => u j • F16.simpleRoot j) := by
    conv_rhs => rw [← part_eq_sum_supp χ c u, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [form_simpleRoot_part χ c u (Finset.mem_filter.mp hk).2.1, mul_smul]
  rw [hs, two_smul]
  abel

/-- The `c`-coloured product `c_{c,u}` preserves the sign of an open point on `Φ ∩ u_c^⊥` (PT-3). -/
theorem ncp_sign [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)
    (u : B →₀ ℝ) {z : B →₀ ℝ} (hz : ∀ i, 0 < 𝔅 (F16.simpleRoot i) z)
    {β : B →₀ ℝ} (hβ : β ∈ F16.roots cs)
    (hβv : 𝔅 β ((Finset.univ.filter fun j => χ.colour j = c).sum fun j => u j • F16.simpleRoot j) = 0) :
    (0 < 𝔅 (𝔰 cs ((Finset.univ.filter fun j => χ.colour j = c ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm))) β) z ↔ 0 < 𝔅 β z) := by
  refine sign_iff_of_pos cs hz _ _ ?_ hβ hβv
  intro γ hγ hγv hγz
  have hγpos : γ ∈ F16.positiveRoots cs := (F70.Para.mem_positiveRoots_iff_form_pos cs hz hγ).mpr hγz
  have hroot := F16.Glue.geometricRepresentation_mem_roots cs
    ((Finset.univ.filter fun j => χ.colour j = c ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm))) hγ
  rcases (F8.root_nonneg_or_nonpos cs _ hroot).1 with hnn | hnp
  · exact (F70.Para.mem_positiveRoots_iff_form_pos cs hz hroot).mp ⟨hroot, hnn⟩
  · exfalso
    obtain ⟨k, hk, rfl⟩ := (F70.Para.neg_of_commuting_simples' cs _ _ γ hγpos).mp (fun i => hnp i)
    have hk' := Finset.mem_filter.mp hk
    rw [form_simpleRoot_part χ c u hk'.2.1] at hγv
    exact hk'.2.2 hγv

/--  With `y₁ = σ(t) y₀`, PT-2 existence at
`(x, y₀, y₁)` gives `h`; `g₁ = c_T h⁻¹ w₁ h` (`w₁ = t c_X t`) and `1` both fix `x` and keep the `y₀`-signs on `Φ ∩ x^⊥`, so PT-2
uniqueness at `(x, y₀, y₀)` gives `g₁ = 1`, i.e. `w₁ = h c_T h⁻¹`. -/
theorem conj_core [Fintype B] [Finite W] (cs : CoxeterSystem M W) (x vX y0 : B →₀ ℝ) (t cX cT : W)
    (hy0 : ∀ i, 0 < 𝔅 (F16.simpleRoot i) y0)
    (htt : t * t = 1) (hcTT : cT * cT = 1)
    (hcTx : 𝔰 cs cT x = -x) (hw1x : 𝔰 cs (t * cX * t) x = -x) (htvX : 𝔰 cs t vX = -x)
    (hsT : ∀ β ∈ F16.roots cs, 𝔅 β x = 0 → (0 < 𝔅 (𝔰 cs cT β) y0 ↔ 0 < 𝔅 β y0))
    (hsX : ∀ β ∈ F16.roots cs, 𝔅 β vX = 0 → (0 < 𝔅 (𝔰 cs cX β) y0 ↔ 0 < 𝔅 β y0)) :
    ∃ h : W, 𝔰 cs h x = x ∧ t * cX * t = h * cT * h⁻¹ := by
  have hσtt : ∀ v, 𝔰 cs t (𝔰 cs t v) = v := fun v => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, htt, F16.Glue.geometricRepresentation_one_apply]
  have hroot : ∀ (g : W) {β : B →₀ ℝ}, β ∈ F16.roots cs → 𝔰 cs g β ∈ F16.roots cs :=
    fun g _ hβ => F16.Glue.geometricRepresentation_mem_roots cs g hβ
  have hy0ne : ∀ β ∈ F16.roots cs, 𝔅 β x = 0 → 𝔅 β y0 ≠ 0 :=
    fun β hβ _ => form_ne_zero_of_open cs hy0 hβ
  have hy1ne : ∀ β ∈ F16.roots cs, 𝔅 β x = 0 → 𝔅 β (𝔰 cs t y0) ≠ 0 := by
    intro β hβ _
    rw [F59.BaseApi.bh_form_sigma_right]
    exact form_ne_zero_of_open cs hy0 (hroot _ hβ)
  obtain ⟨h, ⟨hhx, hhs⟩, -⟩ := F70.Para.stab_posSys_simply_transitive cs x y0 (𝔰 cs t y0) hy0ne hy1ne
  have hhinvx : 𝔰 cs h⁻¹ x = x := by
    conv_lhs => rw [← hhx]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs h x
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
  have hg1x : 𝔰 cs g1 x = x := by
    rw [hg1, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_mul_apply, hhx, hw1x, map_neg, hhinvx, map_neg, hcTx, neg_neg]
  have hg1s : ∀ β ∈ F16.roots cs, 𝔅 β x = 0 → (0 < 𝔅 (𝔰 cs g1 β) y0 ↔ 0 < 𝔅 β y0) := by
    intro β hβ hβx
    have h1x : 𝔅 (𝔰 cs h β) x = 0 := by rw [form_fix cs h hhx, hβx]
    have h2x : 𝔅 (𝔰 cs (t * cX * t) (𝔰 cs h β)) x = 0 := by rw [form_neg cs _ hw1x, h1x, neg_zero]
    have h3x : 𝔅 (𝔰 cs h⁻¹ (𝔰 cs (t * cX * t) (𝔰 cs h β))) x = 0 := by rw [form_fix cs _ hhinvx, h2x]
    have hβ1 := hroot h hβ
    have hβ2 := hroot (t * cX * t) hβ1
    have hβ3 := hroot h⁻¹ hβ2
    have e : 𝔰 cs g1 β = 𝔰 cs cT (𝔰 cs h⁻¹ (𝔰 cs (t * cX * t) (𝔰 cs h β))) := by
      rw [hg1, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_mul_apply]
    rw [e, hsT _ hβ3 h3x, ← hhs _ hβ3 h3x, F16.Glue.geometricRepresentation_apply_inv_apply, hsw _ hβ1 h1x,
      hhs _ hβ hβx]
  have hone : 𝔰 cs 1 x = x ∧ ∀ β ∈ F16.roots cs, 𝔅 β x = 0 → (0 < 𝔅 (𝔰 cs 1 β) y0 ↔ 0 < 𝔅 β y0) :=
    ⟨F16.Glue.geometricRepresentation_one_apply cs x, fun β _ _ => by
      rw [F16.Glue.geometricRepresentation_one_apply]⟩
  have hg1one : g1 = 1 :=
    (F70.Para.stab_posSys_simply_transitive cs x y0 y0 hy0ne hy0ne).unique ⟨hg1x, hg1s⟩ hone
  refine ⟨h, hhx, ?_⟩
  have hinv : cT⁻¹ = cT := inv_eq_of_mul_eq_one_right hcTT
  have h2 : h⁻¹ * ((t * cX * t) * h) = cT⁻¹ := eq_inv_of_mul_eq_one_right hg1one
  rw [hinv] at h2
  calc t * cX * t = h * (h⁻¹ * ((t * cX * t) * h)) * h⁻¹ := by group
    _ = h * cT * h⁻¹ := by rw [h2]

/-- `u = u_b + u_{!b}`: the two coloured parts of a vector in the basis of simple roots. -/
theorem split_u [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (u : B →₀ ℝ) :
    u = ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) +
      ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) := by
  have h1 : u = ∑ j, u j • F16.simpleRoot j := by
    conv_lhs => rw [← Finsupp.univ_sum_single u]
    exact Finset.sum_congr rfl (fun j _ => F59.BaseApi.bh_single_eq_smul j (u j))
  have hf : (Finset.univ.filter fun j => ¬ χ.colour j = b) = Finset.univ.filter fun j => χ.colour j = !b :=
    Finset.filter_congr (fun j _ => by cases χ.colour j <;> cases b <;> simp)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => χ.colour j = b), hf] at h1
  exact h1

theorem cap_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hcap : F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j)) :
    ∃ h : W, F16.CoxeterSystem.geometricRepresentation cs h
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
  have hsplit := split_u χ b u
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
  refine conj_core cs _ _ y0 _ _ _ hy0 (F44.Vert.rootRefl_mul_self cs hu) (F70.Ncp.noncommProd_mul_self cs _ _)
    (ncp_part cs χ (!b) u) ?_ htvX (fun β hβ hβx => ncp_sign cs χ (!b) u hy0 hβ hβx)
    (fun β hβ hβx => ncp_sign cs χ b u hy0 hβ hβx)
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, htvY, map_neg,
    ncp_part cs χ b u, neg_neg, htvX]

/-- `tr σ(c_T) = |B| - 2|T|` for pairwise commuting simple reflections. -/
theorem trace_ncp [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (T : Finset B)
    (comm : (T : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    LinearMap.trace ℝ (B →₀ ℝ) (𝔰 cs (T.noncommProd cs.simple comm)) = (Fintype.card B : ℝ) - 2 * T.card := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Finsupp.basisSingleOne, Matrix.trace]
  have hc : ∀ i, LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (𝔰 cs (T.noncommProd cs.simple comm)) i i = 1 - if i ∈ T then 2 else 0 := by
    intro i
    rw [LinearMap.toMatrix_apply, Finsupp.basisSingleOne_repr, Finsupp.coe_basisSingleOne, LinearEquiv.refl_apply,
      F70.Ncp.noncommProd_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply]
    have hs : ∀ k ∈ T, ((2 * 𝔅 (F16.simpleRoot k) (Finsupp.single i 1)) • F16.simpleRoot k) i =
        if k = i then 2 else 0 := by
      intro k _
      rw [Finsupp.smul_apply, smul_eq_mul]
      unfold F16.simpleRoot
      rw [Finsupp.single_apply]
      split_ifs with hki
      · subst hki
        have := F16.Glue.geometricForm_simpleRoot_self (M := M) k
        unfold F16.simpleRoot at this
        rw [this]
        ring
      · ring
    rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq', Finsupp.single_eq_same]
  simp only [Matrix.diag, hc]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The trace of `σ` is a class function. -/
theorem trace_conj (cs : CoxeterSystem M W) [Fintype B] (a c : W) :
    LinearMap.trace ℝ (B →₀ ℝ) (𝔰 cs (a * c * a⁻¹)) = LinearMap.trace ℝ (B →₀ ℝ) (𝔰 cs c) := by
  rw [mul_assoc, map_mul, LinearMap.trace_mul_comm, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- ... and so is it under conjugation by an involution. -/
theorem trace_conj_self (cs : CoxeterSystem M W) [Fintype B] {t : W} (htt : t * t = 1) (c : W) :
    LinearMap.trace ℝ (B →₀ ℝ) (𝔰 cs (t * c * t)) = LinearMap.trace ℝ (B →₀ ℝ) (𝔰 cs c) := by
  have ht : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
  calc LinearMap.trace ℝ (B →₀ ℝ) (𝔰 cs (t * c * t)) = LinearMap.trace ℝ (B →₀ ℝ) (𝔰 cs (t * c * t⁻¹)) := by
        rw [ht]
    _ = LinearMap.trace ℝ (B →₀ ℝ) (𝔰 cs c) := trace_conj cs t c

theorem cap_pivot_balanced [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hcap : F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = true).sum fun j => u j • F16.simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = false).sum fun j => u j • F16.simpleRoot j)) :
    (Finset.univ.filter fun j => χ.colour j = true ∧ u j ≠ 0).card =
      (Finset.univ.filter fun j => χ.colour j = false ∧ u j ≠ 0).card := by
  obtain ⟨h, -, heq⟩ := cap_conj cs χ true u hu hcap
  have h1 := congrArg (LinearMap.trace ℝ (B →₀ ℝ)) (congrArg (𝔰 cs) heq)
  rw [trace_conj_self cs (F44.Vert.rootRefl_mul_self cs hu), trace_conj] at h1
  erw [trace_ncp, trace_ncp] at h1
  simp only [Bool.not_true] at h1
  have h3 : ((Finset.univ.filter fun j => χ.colour j = true ∧ u j ≠ 0).card : ℝ) =
      (Finset.univ.filter fun j => χ.colour j = false ∧ u j ≠ 0).card := by
    linarith
  exact_mod_cast h3

end F70.Conj
