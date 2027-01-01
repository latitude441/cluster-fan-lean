/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.A3polygen
public import Library.Steps.A3polycomb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! # Type A_3: the Fuss fan of each level `m ≥ 2` is the fan of the faces of a convex polytope -/

namespace A3POLY

open F1 F16 F74 FUSSNP
open FUSSRED (Cop)
open FUSSFIX (lz wS Ar av bv Adm)
open ROTCM (rotL)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- the height `b` for the middle node and `1` for the two end nodes -/
noncomputable def hgt (b : ℝ) (i : Fin 3) : ℝ := if i = 1 then b else 1

/-- the vector `ζ^k g ω_i` of `V ⊗ ℂ = V × V`, `ζ = exp(πi/(4m+2))`, `ω_i` the fundamental weights of type `A_3` -/
noncomputable def zv {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (m : ℕ) (k : ℤ) (g : W) (i : Fin 3) : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) :=
  rotL (Fin 3) (k * (Real.pi / (4 * m + 2))) (F16.CoxeterSystem.geometricRepresentation cs g (TWM.fundW (CoxeterMatrix.A 3) i), 0)

section Main
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs)

local notation "Z4" => ZMod (3 + 1)
local notation "V" => (Fin 3 →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bil" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3)
local notation "Vx" => FUSS.FussVtx (Fin 3)

theorem p3 : 0 < 3 := by norm_num
theorem irr3 : IsIrreducible (CoxeterMatrix.A 3) := FUSSFIX.irr_typeA p3

/-- the weight of the set `S` -/
noncomputable def ws (S : Finset (ZMod (3 + 1))) : Fin 3 →₀ ℝ := wS cs χ p3 S

theorem ord4 : χ.order = 4 := FUSSFIX.order_A cs χ p3

/-! ### The places of the library as arcs -/

/-- a place given by its time and its node, in the form of the model of the vertices -/
noncomputable def pl (x : ℤ × Fin 3) : ℤ × (Fin 3 →₀ ℝ) := (x.1, SGINST.rt cs χ x.1 x.2)

theorem isPl_pl (x : ℤ × Fin 3) : FUSSP1.IsPl cs χ (pl cs χ x) ↔ FUSSPL.IsPl χ x := by
  constructor
  · rintro ⟨i, h1, h2⟩
    have : x.2 = i := SGINST.rt_inj cs χ _ h2
    unfold FUSSPL.IsPl; rw [this]; exact h1
  · intro h; exact ⟨x.2, h, rfl⟩

theorem ex_pl {y : ℤ × V} (hy : FUSSP1.IsPl cs χ y) : ∃ x, FUSSPL.IsPl χ x ∧ y = pl cs χ x := by
  obtain ⟨i, h1, h2⟩ := hy
  exact ⟨(y.1, i), h1, Prod.ext rfl h2⟩

theorem pl_snd (x : ℤ × Fin 3) : (pl cs χ x).2 = ρ (χ.prod false) (FUSSPL.dv χ x) := by
  unfold pl SGINST.rt FUSSPL.dv
  dsimp only
  rw [FUSSFAN.gT_F, F16.Glue.geometricRepresentation_mul_apply]

theorem lw_pl {x : ℤ × Fin 3} (hx : FUSSPL.IsPl χ x) : FUSSP1.lw χ (pl cs χ x) = ρ (χ.prod false) (FUSSPL.lv χ x) := by
  unfold FUSSP1.lw
  refine FUSSFAN.xv_of cs χ irr3 ?_
  rw [pl_snd]
  have h1 : ρ (SGINST.cox cs χ) (ρ (χ.prod false) (FUSSPL.lv χ x)) = ρ (χ.prod false) (FUSSPL.lv χ (x.1 + 2, x.2)) := by
    unfold SGINST.cox FUSSPL.lv
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    congr 2
    unfold FUSSPL.Fw
    dsimp only
    rw [show (x.1 + 2) / 2 = 1 + x.1 / 2 by omega, show (x.1 + 2) % 2 = x.1 % 2 by omega, zpow_one_add]
    have hK := HXT190.colour_prod_sq cs χ false
    simp only [mul_assoc]
    rw [← mul_assoc (χ.prod false) (χ.prod false) (_ * _), hK, one_mul]
    rw [← mul_assoc (χ.prod false) (χ.prod false) (_ * _), hK, one_mul]
  rw [h1, ← map_sub]
  congr 1
  have hx2 : FUSSPL.IsPl χ (x.1 + 2, x.2) := by unfold FUSSPL.IsPl at hx ⊢; dsimp only; rw [hx]; exact decide_eq_decide.2 (by omega)
  have hp := (FUSSFIX.isPl_iff cs χ p3 x).1 hx
  have h3 := (FUSSFIX.mesh cs χ p3 x.1 x.2 hp).2
  unfold FUSSPL.dv FUSSPL.lv
  rw [h3]
  unfold FUSSFIX.Lt
  rw [FUSSFIX.om'_nat]

/-! ### Equal rays -/

theorem ws_compl (S : Finset Z4) : ws cs χ Sᶜ = -ws cs χ S := (FUSSFIX.neg_wS cs χ p3 S).symm

theorem ws_ne {S : Finset Z4} (h : S.Nonempty) (h' : S ≠ Finset.univ) : ws cs χ S ≠ 0 := by
  intro h0
  have h1 := FUSSFIX.wS_inj cs χ p3 h h' (T := Sᶜ) (by rw [Finset.nonempty_iff_ne_empty]; intro e; exact h' (Finset.compl_eq_empty_iff _ |>.1 e))
    (by intro e; exact h.ne_empty (Finset.compl_eq_univ_iff _ |>.1 e)) (by
      change ws cs χ S = ws cs χ Sᶜ
      rw [ws_compl, h0, neg_zero])
  obtain ⟨x, hx⟩ := h
  have : x ∈ Sᶜ := h1 ▸ hx
  exact Finset.mem_compl.1 this hx

/-- equal rays have sets of the same type -/
theorem ray_card {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (hT : T.Nonempty) (hT' : T ≠ Finset.univ) {θ η : ℝ}
    (h : rotL (Fin 3) θ (ws cs χ S, 0) = rotL (Fin 3) η (ws cs χ T, 0)) : S.card = 2 ↔ T.card = 2 := by
  have h1 : (ws cs χ S, (0 : V)) = rotL (Fin 3) (η - θ) (ws cs χ T, 0) := by
    have h2 := congrArg (rotL (Fin 3) (-θ)) h
    rw [← ROTCM.rotL_add, ← ROTCM.rotL_add, neg_add_cancel] at h2
    rw [show η - θ = -θ + η by ring, ← h2, ROTCM.rotL_apply]; simp
  rw [ROTCM.rotL_apply] at h1
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg Prod.snd h1
  simp only [smul_zero, sub_zero, add_zero] at e1 e2
  have hs : Real.sin (η - θ) = 0 := (smul_eq_zero.1 e2.symm).resolve_right (ws_ne cs χ hT hT')
  have hc : Real.cos (η - θ) = 1 ∨ Real.cos (η - θ) = -1 := by
    have := Real.sin_sq_add_cos_sq (η - θ)
    rw [hs] at this
    exact mul_self_eq_one_iff.1 (by nlinarith)
  have hcc := c_compl T
  rcases hc with hc | hc
  · rw [hc, one_smul] at e1
    rw [FUSSFIX.wS_inj cs χ p3 hS hS' hT hT' e1]
  · rw [hc, neg_one_smul, ← ws_compl] at e1
    rw [FUSSFIX.wS_inj cs χ p3 hS hS' (T := Tᶜ) (by rw [Finset.nonempty_iff_ne_empty]; intro e; exact hT' (Finset.compl_eq_empty_iff _ |>.1 e))
      (by intro e; exact hT.ne_empty (Finset.compl_eq_univ_iff _ |>.1 e)) e1]
    omega

/-! ### The vertices of the fan in letters -/

variable {m : ℕ} (hm : 2 ≤ m) {vt : ℤ × (Fin 3 →₀ ℝ) → (Fin 3 →₀ ℝ) → FUSS.FussVtx (Fin 3)} (hV : FUSSFAN.Mdl cs χ m vt)

/-- the angle of a phase -/
noncomputable def ag (m : ℕ) (k : ℤ) : ℝ := k * (Real.pi / (4 * m + 2))

theorem ag_eq (t : ℤ) (b : Bool) : Real.pi * ((m : ℝ) * (t : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = ag m (m * t + if b then 1 else 0) := by
  rw [ord4 cs χ]; unfold ag
  have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
  cases b <;> simp <;> field_simp

/-- `v` is the vertex of the place `x` and the set `S` -/
def Is (vt : ℤ × (Fin 3 →₀ ℝ) → (Fin 3 →₀ ℝ) → FUSS.FussVtx (Fin 3)) (v : FUSS.FussVtx (Fin 3)) (x : ℤ × Fin 3) (S : Finset (ZMod (3 + 1))) : Prop :=
  FUSSPL.IsPl χ x ∧ S.card = (x.2 : ℕ) + 1 ∧ ∃ g : W, v = vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x))) ∧ ρ g (FUSSP1.lw χ (pl cs χ x)) = ws cs χ S

theorem card_pp {x : ℤ × Fin 3} {S : Finset Z4} (h : S.card = (x.2 : ℕ) + 1) : S.Nonempty ∧ S ≠ Finset.univ := by
  have := x.2.2
  exact ⟨Finset.card_pos.1 (by omega), fun e => by rw [e, Finset.card_univ, ZMod.card] at h; omega⟩

include hV in
theorem Is_ray {v : Vx} {x : ℤ × Fin 3} {S : Finset Z4} (h : Is cs χ vt v x S) (b : Bool) :
    rays χ m ⟨b, v⟩ = rotL (Fin 3) (ag m (m * x.1 + if b then 1 else 0)) (ws cs χ S, 0) := by
  obtain ⟨h1, -, g, rfl, h2⟩ := h
  have := hV.ray _ ((isPl_pl cs χ x).2 h1) g b
  rw [h2] at this ⊢
  rw [show rays χ m ⟨b, _⟩ = FUSSRAY.ray χ m b _ from rfl, this, ← ag_eq cs χ]; rfl

theorem Is_mk {x : ℤ × Fin 3} (hx : FUSSPL.IsPl χ x) (g : W) : ∃ S, Is cs χ vt (vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x)))) x S := by
  obtain ⟨σ, hσ⟩ := FUSSFIX.perm_of cs χ p3 (g * χ.prod false)
  refine ⟨(Ar cs χ p3 x).image σ, hx, (FUSSFIX.Ar_prop cs χ p3 x σ).2.2, g, rfl, ?_⟩
  rw [lw_pl cs χ hx, ← F16.Glue.geometricRepresentation_mul_apply, FUSSFIX.lv_arc cs χ p3 hx, FUSSFIX.act_wS cs χ p3 hσ]; rfl

/-- a place and a set of the right size give a vertex -/
theorem Is_ex {x : ℤ × Fin 3} (hx : FUSSPL.IsPl χ x) {S : Finset Z4} (hS : S.card = (x.2 : ℕ) + 1) : ∃ g : W, ρ g (FUSSP1.lw χ (pl cs χ x)) = ws cs χ S := by
  obtain ⟨σ, h1, -⟩ := two_sets (A := Ar cs χ p3 x) (B := ∅) (S := S) (T := ∅) (by rw [FUSSFIX.card_Ar, hS]) rfl (by simp)
  obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ p3 σ
  refine ⟨w * (χ.prod false)⁻¹, ?_⟩
  rw [lw_pl cs χ hx, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, FUSSFIX.lv_arc cs χ p3 hx, FUSSFIX.act_wS cs χ p3 hw, h1]; rfl

include hV hm in
/-- each vertex has a place in each window -/
theorem Is_win {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (s : ℤ) : ∃ x S, Is cs χ vt v x S ∧ s ≤ x.1 ∧ x.1 < s + (4 * m + 2) := by
  obtain ⟨y, g, hy, rfl⟩ := (hV.vert v).1 hv
  have hper : FUSSP1.per χ m = 4 * m + 2 := by unfold FUSSP1.per; rw [ord4 cs χ]; push_cast; ring
  set k := -((y.1 - s) / (4 * (m : ℤ) + 2)) with hk
  have h1 := FUSSFAN.vt_sh cs χ irr3 hV hy.1 g (g * (SGINST.cox cs χ ^ k)⁻¹) k (by
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right])
  obtain ⟨x, hx, he⟩ := ex_pl cs χ (FUSSFAN.sh_pl cs χ irr3 hy.1 (m := m) k)
  rw [h1, he]
  obtain ⟨S, hS⟩ := Is_mk cs χ (vt := vt) hx (g * (SGINST.cox cs χ ^ k)⁻¹)
  refine ⟨x, S, hS, ?_⟩
  have e : x.1 = y.1 + k * (4 * m + 2) := by
    have := congrArg Prod.fst he
    unfold FUSSP1.sh pl at this
    dsimp only at this
    rw [← this, hper]
  have e1 := Int.ediv_mul_le (y.1 - s) (show (4 * (m : ℤ) + 2) ≠ 0 by omega)
  have e2 := Int.lt_ediv_add_one_mul_self (y.1 - s) (show (0 : ℤ) < 4 * (m : ℤ) + 2 by omega)
  rw [e, hk]
  constructor <;> linarith

include hV hm in
theorem Is_vert {v : Vx} {x : ℤ × Fin 3} {S : Finset Z4} (h : Is cs χ vt v x S) : v ∈ verts (P1OF.cpfL cs χ m) := by
  obtain ⟨h1, -, g, rfl, -⟩ := h
  have := hV.win {pl cs χ x} x.1 g (fun y hy => by
    rw [Finset.mem_singleton.1 hy]
    exact ⟨(isPl_pl cs χ x).2 h1, le_rfl, by have := FUSSP1.per_pos cs χ m; change x.1 < _; linarith⟩)
    (fun y hy z hz hne => absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hne)
  exact FUSSFAN.fa_vert cs χ irr3 hV (by omega) this (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))

/-! ### Heights and linear functions -/

open Classical in
/-- the height of a vertex of a copy: `b` if its ray belongs to a set of two letters, else `1` -/
noncomputable def Ht (m : ℕ) (b : ℝ) (a : Cop Bool (FUSS.FussVtx (Fin 3))) : ℝ :=
  if ∃ (S : Finset (ZMod (3 + 1))) (θ : ℝ), S.card = 2 ∧ rays χ m a = rotL (Fin 3) θ (ws cs χ S, 0) then b else 1

theorem Ht_eq {b : ℝ} {a : Cop Bool Vx} {S : Finset Z4} {θ : ℝ} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (h : rays χ m a = rotL (Fin 3) θ (ws cs χ S, 0)) :
    Ht cs χ m b a = hh b S := by
  unfold Ht hh
  by_cases h2 : S.card = 2
  · rw [if_pos ⟨S, θ, h2, h⟩, if_pos h2]
  rw [if_neg ?_, if_neg h2]
  rintro ⟨T, η, h3, h4⟩
  exact h2 <| (ray_card cs χ hS hS' (Finset.card_pos.1 (by omega)) (fun e => by rw [e, Finset.card_univ, ZMod.card] at h3; omega) (h.symm.trans h4)).2 h3

/-- half of the angle `π/(4m+2)` -/
noncomputable def tt (m : ℕ) : ℝ := Real.pi / (8 * m + 4)

/-- the coefficients of a linear function -/
noncomputable def ca (L : ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) →ₗ[ℝ] ℝ) (p : ZMod (3 + 1)) : ℝ := L (lz cs χ p3 p, 0)
noncomputable def cb (L : ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) →ₗ[ℝ] ℝ) (p : ZMod (3 + 1)) : ℝ := L (0, lz cs χ p3 p)

theorem ca_sum (L : (V × V) →ₗ[ℝ] ℝ) (S : Finset Z4) : ∑ p ∈ S, ca cs χ L p = L (ws cs χ S, 0) := by
  unfold ca ws wS
  rw [← map_sum]; congr 1
  ext1
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

theorem cb_sum (L : (V × V) →ₗ[ℝ] ℝ) (S : Finset Z4) : ∑ p ∈ S, cb cs χ L p = L (0, ws cs χ S) := by
  unfold cb ws wS
  rw [← map_sum]; congr 1
  ext1
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

theorem L_FF (L : (V × V) →ₗ[ℝ] ℝ) (S : Finset Z4) (k : ℤ) : L (rotL (Fin 3) (ag m k) (ws cs χ S, 0)) = FF (tt m) (ca cs χ L) (cb cs χ L) S k := by
  unfold FF wv
  rw [ca_sum, cb_sum, ROTCM.rotL_apply]
  have e : 2 * (k : ℝ) * tt m = ag m k := by
    unfold tt ag
    have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    have : (8 * (m : ℝ) + 4) ≠ 0 := by positivity
    field_simp; ring
  rw [e]
  dsimp only
  rw [smul_zero, smul_zero, sub_zero, add_zero]
  have : (Real.cos (ag m k) • ws cs χ S, Real.sin (ag m k) • ws cs χ S) = Real.cos (ag m k) • ((ws cs χ S, 0) : V × V) + Real.sin (ag m k) • ((0, ws cs χ S) : V × V) := by
    ext1 <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

theorem zer (L : (V × V) →ₗ[ℝ] ℝ) : Zer (ca cs χ L) (cb cs χ L) := by
  have h : ws cs χ Finset.univ = 0 := FUSSFIX.sum_lz cs χ p3
  constructor
  · rw [ca_sum, h]; exact map_zero L
  · rw [cb_sum, h]; exact map_zero L

/-- the vertices of the two copies -/
noncomputable def VS (m : ℕ) : Finset (Cop Bool (FUSS.FussVtx (Fin 3))) :=
  (verts (P1OF.cpfL cs χ m)).image (Cop.mk false) ∪ (verts (P1OF.cpfL cs χ m)).image (Cop.mk true)

theorem mem_VS {a : Cop Bool Vx} : a ∈ VS cs χ m ↔ a.vx ∈ verts (P1OF.cpfL cs χ m) := by
  obtain ⟨c, v⟩ := a
  unfold VS
  cases c <;> simp

/-- the phases of the vertices of the two copies are all phases -/
theorem phases (S : Finset Z4) (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (k : ℤ) : ∃ (x : ℤ × Fin 3) (c : Bool) (j : ℤ), FUSSPL.IsPl χ x ∧ (FUSSFIX.cpl j S).card = (x.2 : ℕ) + 1 ∧
    (m : ℤ) * x.1 + (if c then 1 else 0) = k - j * (4 * m + 2) := by
  have h1 := Finset.card_pos.2 hS
  have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS')
  rw [Finset.card_univ, ZMod.card] at h2
  have hcc := c_compl S
  set e : ℤ := FUSSFIX.c0 cs χ p3 + S.card - 1 with he
  set c := (k - m * e) / 2 with hc
  have h3 : 1 ≤ (FUSSFIX.cpl c S).card ∧ (FUSSFIX.cpl c S).card ≤ 3 ∧ (((FUSSFIX.cpl c S).card : ℤ) - S.card) % 2 = 0 := by
    by_cases h : Even c
    · rw [FUSSFIX.cpl_even h]; omega
    · rw [FUSSFIX.cpl_odd h]; omega
  refine ⟨(e - 4 * c, ⟨(FUSSFIX.cpl c S).card - 1, by omega⟩), decide ((k - m * e) % 2 = 1), c, ?_, by simp only; omega, ?_⟩
  · rw [FUSSFIX.isPl_iff cs χ p3]; simp only; omega
  · simp only [decide_eq_true_eq]
    have e1 : (m : ℤ) * (e - 4 * c) = m * e - 4 * (m * c) := by ring
    have e2 : c * (4 * (m : ℤ) + 2) = 4 * (m * c) + 2 * c := by ring
    rw [e1, e2]
    generalize (m : ℤ) * e = u at *
    split_ifs <;> omega

include hV hm in
theorem lows {b : ℝ} (P : Dat m (tt m) b) {L : (V × V) →ₗ[ℝ] ℝ} (hL : Low (rays χ m) (VS cs χ m) (Ht cs χ m b) L) : Lows (tt m) b (ca cs χ L) (cb cs χ L) := by
  refine { zer cs χ L with le := fun S hS hS' k => ?_ }
  obtain ⟨x, c, j, h1, h2, h3⟩ := phases cs χ (m := m) S hS hS' k
  obtain ⟨g1, g2, g3⟩ := cpl_prop (β := b) hS hS' j
  obtain ⟨g, hg⟩ := Is_ex cs χ h1 h2
  have hI : Is cs χ vt (vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x)))) x (FUSSFIX.cpl j S) := ⟨h1, h2, g, rfl, hg⟩
  have h4 := hL ⟨c, _⟩ (mem_VS cs χ |>.2 (Is_vert cs χ hm hV hI))
  rw [Ht_eq cs χ g1 g2 (Is_ray cs χ hV hI c), Is_ray cs χ hV hI c, L_FF, h3, g3] at h4
  rwa [← FF_cpl P (zer cs χ L) S k j]

/-! ### Tight pairs -/

section Pairs
variable {b : ℝ} (P : Dat m (tt m) b) {L : ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Low (rays χ m) (VS cs χ m) (Ht cs χ m b) L)

include hV hm P hL in
theorem tight_tab {v v' : Vx} {x x' : ℤ × Fin 3} {S S' : Finset Z4} (h : Is cs χ vt v x S) (h' : Is cs χ vt v' x' S') {c c' : Bool}
    (hT : (⟨c, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L) (hT' : (⟨c', v'⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L) :
    Tab m S S' (((m : ℤ) * x'.1 + if c' then 1 else 0) - (m * x.1 + if c then 1 else 0)) := by
  obtain ⟨g1, g2⟩ := card_pp h.2.1
  obtain ⟨g1', g2'⟩ := card_pp h'.2.1
  have e := (mem_Tt.1 hT).2
  have e' := (mem_Tt.1 hT').2
  rw [Ht_eq cs χ g1 g2 (Is_ray cs χ hV h c), Is_ray cs χ hV h c, L_FF] at e
  rw [Ht_eq cs χ g1' g2' (Is_ray cs χ hV h' c'), Is_ray cs χ hV h' c', L_FF] at e'
  exact tab P (lows cs χ hm hV P hL) g1 g2 g1' g2' e e'

include hV hm P hL in
/-- tight vertices of different copies are linked -/
theorem tight_link {v v' : Vx} (hT : (⟨false, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L)
    (hT' : (⟨true, v'⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L) : FUSSFAN.LK cs χ m vt v v' := by
  obtain ⟨x, S, h, -⟩ := Is_win cs χ hm hV ((mem_VS cs χ).1 (mem_Tt.1 hT).1) 0
  obtain ⟨x', S', h', w1, w2⟩ := Is_win cs χ hm hV ((mem_VS cs χ).1 (mem_Tt.1 hT').1) x.1
  have ht := tight_tab cs χ hm hV P hL h h' hT hT'
  obtain ⟨g1, g2⟩ := card_pp h.2.1
  obtain ⟨g1', g2'⟩ := card_pp h'.2.1
  have a1 := FUSSFIX.ab_sum cs χ p3 h.1
  have a2 := FUSSFIX.ab_len cs χ p3 x
  have b1 := FUSSFIX.ab_sum cs χ p3 h'.1
  have b2 := FUSSFIX.ab_len cs χ p3 x'
  have c1 := h.2.1
  have c2 := h'.2.1
  obtain ⟨m1, m2⟩ := arcs_match (m := m) (by omega) g1 g2 g1' g2' (a := av cs χ p3 x) (a' := av cs χ p3 x') (τ := x'.1 - x.1) (by omega) (by omega) (by omega) (by
    convert ht using 1; simp; ring)
  have r1 : Ar cs χ p3 x = ac (av cs χ p3 x : Z4) S.card := arc_ac _ _ _ (by rw [c1]; omega)
  have r2 : Ar cs χ p3 x' = ac (av cs χ p3 x' : Z4) S'.card := arc_ac _ _ _ (by rw [c2]; omega)
  rw [← r1, ← r2] at m1
  rw [← r2, show av cs χ p3 x + (S.card : ℤ) = bv cs χ p3 x by omega, ← FUSSFIX.form_dl cs χ p3 h.1 h'.1] at m2
  obtain ⟨σ, s1, s2⟩ := two_sets (A := Ar cs χ p3 x) (B := Ar cs χ p3 x') (S := S) (T := S') (by rw [FUSSFIX.card_Ar, c1]) (by rw [FUSSFIX.card_Ar, c2]) m1.symm
  obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ p3 σ
  have hh1 : ∀ {y : ℤ × Fin 3}, FUSSPL.IsPl χ y → ρ (w * (χ.prod false)⁻¹) (FUSSP1.lw χ (pl cs χ y)) = ws cs χ ((Ar cs χ p3 y).image σ) := fun {y} hy => by
    rw [lw_pl cs χ hy, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, FUSSFIX.lv_arc cs χ p3 hy, FUSSFIX.act_wS cs χ p3 hw]; rfl
  obtain ⟨k1, -, g, k2, k3⟩ := h
  obtain ⟨k1', -, g', k2', k3'⟩ := h'
  refine ⟨pl cs χ x, pl cs χ x', w * (χ.prod false)⁻¹, (isPl_pl cs χ x).2 k1, (isPl_pl cs χ x').2 k1', by change 0 ≤ x'.1 - x.1; omega, ?_, ?_, ?_, ?_⟩
  · unfold FUSSP1.per; rw [ord4 cs χ]; change x'.1 - x.1 < _; push_cast; linarith
  · refine m2.imp (fun h => by rw [ord4 cs χ]; exact h) fun h => ?_
    rw [pl_snd, lw_pl cs χ k1', F16.Glue.geometricForm_geometricRepresentation]; exact h
  · change v = _ at k2; rw [k2, k3, hh1 k1, s1]
  · change v' = _ at k2'; rw [k2', k3', hh1 k1', s2]

include hV hm P hL in
/-- the tight vertices of one copy are a face -/
theorem tight_face (c : Bool) (f : Finset Vx) (hf : ∀ v ∈ f, (⟨c, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L) : f ∈ P1OF.cpfL cs χ m := by
  obtain ⟨U, hU1, -, hU3, -⟩ := FUSSFIX.letter_model cs χ p3 (m := m) (by omega)
  have hfv : ∀ v ∈ f, v ∈ verts (P1OF.cpfL cs χ m) := fun v hv => (mem_VS cs χ).1 (mem_Tt.1 (hf v hv)).1
  have inj := (FUSSRAY.unitProof_FUSSRAY (Fin 3) W (CoxeterMatrix.A 3) cs irr3 χ m (by omega)).2.1
  refine (hU3 f).2 ⟨hfv, fun S t S' t' ha ha' h1 h2 hne => ?_⟩
  have mk : ∀ {S t}, Adm cs χ p3 S t → ∃ x : ℤ × Fin 3, x.1 = t ∧ Is cs χ vt (U S t) x S := by
    intro S t ha
    have hx := FUSSFIX.adm_pl cs χ p3 ha
    have hc : S.card = ((FUSSFIX.nd p3 S : Fin 3) : ℕ) + 1 := by
      obtain ⟨q1, q2⟩ := FUSSFIX.nd_val p3 ha.1 ha.2.1; omega
    obtain ⟨g, hg⟩ := Is_ex cs χ hx hc
    have hI : Is cs χ vt (vt (pl cs χ (t, FUSSFIX.nd p3 S)) (ρ g (FUSSP1.lw χ (pl cs χ (t, FUSSFIX.nd p3 S))))) (t, FUSSFIX.nd p3 S) S := ⟨hx, hc, g, rfl, hg⟩
    have e : U S t = vt (pl cs χ (t, FUSSFIX.nd p3 S)) (ρ g (FUSSP1.lw χ (pl cs χ (t, FUSSFIX.nd p3 S)))) := by
      refine ((inj _ (hU1 S t ha).1 false).2 _ (Is_vert cs χ hm hV hI) false 1 one_pos ?_).2
      have e1 := Is_ray cs χ hV hI false
      rw [show rays χ m ⟨false, _⟩ = FUSSRAY.ray χ m false _ from rfl] at e1
      rw [one_smul, e1, (hU1 S t ha).2 false, ← ag_eq cs χ, ord4 cs χ]
      norm_num [ws]
    exact ⟨_, rfl, e ▸ hI⟩
  obtain ⟨x, e1, hI⟩ := mk ha
  obtain ⟨x', e2, hI'⟩ := mk ha'
  have ht := tight_tab cs χ hm hV P hL hI hI' (hf _ h1) (hf _ h2)
  rw [e1, e2] at ht
  refine rule_of_tab (by omega) (c := FUSSFIX.c0 cs χ p3) ha.2.2 ha'.2.2 (by convert ht using 1; ring) fun j hj1 hj2 => hne ?_
  refine ((inj _ (hU1 S t ha).1 false).2 _ (hU1 S' t' ha').1 false 1 one_pos ?_).2
  have r1 := Is_ray cs χ hV hI false
  have r2 := Is_ray cs χ hV hI' false
  rw [show rays χ m ⟨false, _⟩ = FUSSRAY.ray χ m false _ from rfl] at r1 r2
  rw [one_smul, r1, r2, e1, e2, hj1]
  have e3 : ag m (m * t' + if false then 1 else 0) = ag m (m * t + if false then 1 else 0) + j * Real.pi := by
    have h5 : (m : ℝ) * (t' - t) = j * (4 * m + 2) := by exact_mod_cast hj2
    unfold ag
    have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    simp only [Bool.false_eq_true, if_false, add_zero]
    push_cast
    field_simp
    linear_combination h5
  rw [e3, ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  by_cases hj : Even j
  · rw [FUSSFIX.cpl_even hj, hj.neg_one_zpow, one_mul, one_mul]
  · rw [FUSSFIX.cpl_odd hj, (Int.not_even_iff_odd.1 hj).neg_one_zpow, ws_compl]; simp

include hV hm P hL in
/-- if the tight rays span, they are a cone of the fan -/
theorem tight_mem (hs : Submodule.span ℝ (rays χ m '' (Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L : Set (Cop Bool Vx))) = ⊤) :
    Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L ∈ FUSSFAN.Xi cs χ m vt := by
  classical
  set T := Tt (rays χ m) (VS cs χ m) (Ht cs χ m b) L with hTdef
  let A : Bool → Finset Vx := fun c => (T.filter fun a => a.cp = c).image Cop.vx
  have hA : ∀ c v, v ∈ A c ↔ (⟨c, v⟩ : Cop Bool Vx) ∈ T := by
    intro c v
    simp only [A, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨c', v'⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2 h3
      subst h2 h3; exact h1
    · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩
  have hface : ∀ c, A c ∈ P1OF.cpfL cs χ m := fun c => tight_face cs χ hm hV P hL c (A c) fun v hv => (hA c v).1 hv
  have hle : ∀ c, (A c).card ≤ 3 := fun c => by
    obtain ⟨f, -, h1, h2⟩ := hV.pure _ (hface c)
    have := Finset.card_le_card h1
    rwa [h2, Fintype.card_fin] at this
  have hTcc : T = FUSSFAN.cc (A false) (A true) := by
    ext a
    obtain ⟨c, v⟩ := a
    rw [FUSSFAN.mem_cc]
    cases c <;> simp [hA]
  have hcard : 6 ≤ T.card := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (rays χ m '' (T : Set (Cop Bool Vx)))) = 6 := by
      rw [hs, finrank_top]; simp [Module.finrank_prod]
    have h2 := finrank_span_finset_le_card (R := ℝ) (T.image (rays χ m))
    rw [Finset.coe_image] at h2
    have h3 : (T.image (rays χ m)).card ≤ T.card := Finset.card_image_le
    have h4 : Set.finrank ℝ (rays χ m '' (T : Set (Cop Bool Vx))) = 6 := h1
    omega
  have h6 : T.card = (A false).card + (A true).card := by
    conv_lhs => rw [hTcc]
    exact FUSSFAN.cc_card _ _
  have h7 := hle false
  have h8 := hle true
  rw [FUSSFAN.mem_Xi]
  refine ⟨A false, A true, ⟨⟨hface _, by rw [Fintype.card_fin]; omega⟩, ⟨hface _, by rw [Fintype.card_fin]; omega⟩, fun v hv v' hv' => ?_⟩, hTcc.le⟩
  exact tight_link cs χ hm hV P hL ((hA _ _).1 hv) ((hA _ _).1 hv')

end Pairs

end Main
end A3POLY
