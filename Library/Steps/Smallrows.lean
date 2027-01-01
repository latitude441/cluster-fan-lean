/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11m
public import Library.Steps.Fanplace
public import Library.Steps.Rem8
public import Library.Steps.Viii11j

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace SMALLROWS

open F1 F16 F74 FUSSPL VIII11M

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `C` is the window form `C_s` of an `m`-cluster: `n` places in `[s, s + L)` with (c1). -/
def WCl (χ : Bicolouring cs) (m : ℕ) (s : ℤ) (C : Finset (ℤ × B)) : Prop := Cmp χ m s C ∧ C.card = Fintype.card B

/-- Condition (c2) between two sets of places: for `a ∈ C`, `b ∈ F`: `E(a,b) = 0` if `t_b - t_a ≥ h + 1`, and `E(b,a) = 0` if `t_b < t_a`. -/
def C2 (χ : Bicolouring cs) (C F : Finset (ℤ × B)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ F, (χ.order + 1 ≤ b.1 - a.1 → bk χ a b = 0) ∧ (b.1 < a.1 → bk χ b a = 0)

/-- `{x}` satisfies (c2) with `C`. -/
def Adm (χ : Bicolouring cs) (m : ℕ) (s : ℤ) (C : Finset (ℤ × B)) (x : ℤ × B) : Prop :=
  IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + Lp χ m - 1 ∧ ∀ a ∈ C, (χ.order + 1 ≤ x.1 - a.1 → bk χ a x = 0) ∧ (x.1 < a.1 → bk χ x a = 0)

/-- `Δ_s(C)`: the sets of admissible places that satisfy (c1). -/
def Del (χ : Bicolouring cs) (m : ℕ) (s : ℤ) (C F : Finset (ℤ × B)) : Prop := Cmp χ m s F ∧ ∀ x ∈ F, Adm χ m s C x

end Defs

section Adms
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem del_iff {s : ℤ} {C F : Finset (ℤ × B)} : Del χ m s C F ↔ Cmp χ m s F ∧ C2 χ C F := by
  constructor
  · exact fun h => ⟨h.1, fun a ha b hb => (h.2 b hb).2.2.2 a ha⟩
  · exact fun h => ⟨h.1, fun x hx => ⟨(((Cmp_def χ).1 h.1).1 x hx).1, (((Cmp_def χ).1 h.1).1 x hx).2.1, (((Cmp_def χ).1 h.1).1 x hx).2.2, fun a ha => h.2 a ha x hx⟩⟩

include cs in
theorem om_fw : IsFundamentalWeights M (fun i => (2 : ℝ) • TWM.fundW M i) := by
  intro i j
  have h := HXE1Aux.weight_pair cs i (simpleRoot j)
  unfold E1.formP at h
  dsimp only
  rw [map_smul, F16.Glue.geometricForm_comm, smul_eq_mul, h]
  unfold simpleRoot
  rw [Finsupp.single_apply]

theorem Fs_Fw (t : ℤ) : FANPLACE.Fs χ t = Fw χ t := by
  unfold FANPLACE.Fs
  rw [FUSSFAN.gT_F cs χ t, ← mul_assoc, HXT190.colour_prod_sq, one_mul]

include hM in
/-- Lemma 2A.1 (iii): `E(x, y) ≤ 0` for `1 ≤ t_y - t_x ≤ h + 1` -/
theorem bk_nonpos {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h0 : 1 ≤ y.1 - x.1) (h1 : y.1 - x.1 ≤ χ.order + 1) : bk χ x y ≤ 0 := by
  have h := FANPLACE.n2 cs χ hM (om_fw (cs := cs)) (x := x) (y := y) hx hy h0 h1
  have e1 : FANPLACE.dd χ x = dv χ x := by unfold FANPLACE.dd dv; rw [Fs_Fw]
  have e2 : FANPLACE.ll χ (fun i => (2 : ℝ) • TWM.fundW M i) y = lv χ y := by
    unfold FANPLACE.ll lv; rw [Fs_Fw, smul_smul]; norm_num
  rw [e1, e2] at h
  exact h

/-! ### window forms are windows of clusters -/

include hM hm hst in
theorem wcl_cl {s : ℤ} {C : Finset (ℤ × B)} (h : WCl χ m s C) : IsCl χ st m (orb χ st m C) ∧ Wn χ m (orb χ st m C) s = C := by
  have h1 := Wn_orb hM χ hm hst h.1
  exact ⟨cl_of_card hM χ hm hst (orb_PC hM χ hm hst h.1) s (by rw [h1]; exact h.2), h1⟩

include hM hm hst in
/-- the window forms are exactly the sets of the lifts of the `m`-clusters in the window -/
theorem wcl_iff {s : ℤ} {C : Finset (ℤ × B)} : WCl χ m s C ↔ ∃ D, IsCl χ st m D ∧ C = Wn χ m D s := by
  constructor
  · exact fun h => ⟨_, (wcl_cl hM χ hm hst h).1, (wcl_cl hM χ hm hst h).2.symm⟩
  · rintro ⟨D, hD, rfl⟩; exact ⟨Wn_Cmp hM χ hD.1 s, cl_card hM χ hm hst hD s⟩

include hM hm hst in
theorem w_span {s : ℤ} {C : Finset (ℤ × B)} (h : WCl χ m s C) (v : V) : ∃ c : ℤ × B → ℝ, v = ∑ a ∈ C, c a • lv χ a := by
  obtain ⟨h1, h2⟩ := wcl_cl hM χ hm hst h
  obtain ⟨c, hc⟩ := l_span hM χ hm hst h1 s v
  rw [h2] at hc; exact ⟨c, hc⟩

include hM hm hst in
/-- **Lemma 2A.2**: the coordinates of `l_x`, `x` admissible, are `0` unless `t_x - h ≤ t_a ≤ t_x` -/
theorem support {s : ℤ} {C : Finset (ℤ × B)} (hC : WCl χ m s C) {x : ℤ × B} (hx : Adm χ m s C x) :
    ∃ P : ℤ × B → ℝ, lv χ x = ∑ a ∈ C, P a • lv χ a ∧ ∀ a ∈ C, P a ≠ 0 → x.1 - χ.order ≤ a.1 ∧ a.1 ≤ x.1 := by
  obtain ⟨P, hP⟩ := w_span hM χ hm hst hC (lv χ x)
  have hpl := ((Cmp_def χ).1 hC.1).1
  have hd : dv χ x = ∑ a ∈ C, P a • dv χ a := by
    have : ∑ a ∈ C, P a • dv χ a = (∑ a ∈ C, P a • lv χ a) - ρ cs gg (∑ a ∈ C, P a • lv χ a) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z hz => by rw [dl hM χ (hpl z hz).1, map_smul, smul_sub]
    rw [this, ← hP, dl hM χ hx.1]
  refine ⟨P, hP, fun a ha hne => ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, hmin⟩ := (C.filter fun z => P z ≠ 0).exists_min_image (fun z => z.1) ⟨a, by simp [ha, hne]⟩
    have h3 := hmin a (by simp [ha, hne])
    rw [Finset.mem_filter] at hc
    by_contra h5
    refine hc.2 ?_
    rw [coef_lo hM χ hC.1 P hc.1 fun z hz h6 => by_contra fun h7 => absurd (hmin z (by simp [hz, h7])) (not_le.2 h6), ← hd,
      e3 hM χ (hpl c hc.1).1 hx.1, neg_neg]
    exact (hx.2.2.2 c hc.1).1 (by omega)
  · obtain ⟨c, hc, hmax⟩ := (C.filter fun z => P z ≠ 0).exists_max_image (fun z => z.1) ⟨a, by simp [ha, hne]⟩
    have h3 := hmax a (by simp [ha, hne])
    rw [Finset.mem_filter] at hc
    by_contra h5
    refine hc.2 ?_
    rw [coef_hi hM χ hC.1 P hc.1 fun z hz h6 => by_contra fun h7 => absurd (hmax z (by simp [hz, h7])) (not_le.2 h6), ← hd]
    exact (hx.2.2.2 c hc.1).2 (by omega)

include hM hm hst in
/-- **Lemma 2A.3**: `E(y, x) ≤ 0` for admissible `y` before `x`, and `E(y, x) = 0` if `t_x - t_y ≥ h + 1` -/
theorem sign {s : ℤ} {C : Finset (ℤ × B)} (hC : WCl χ m s C) {x y : ℤ × B} (hx : Adm χ m s C x) (hy : Adm χ m s C y) (h : y.1 < x.1) :
    bk χ y x ≤ 0 ∧ (χ.order + 1 ≤ x.1 - y.1 → bk χ y x = 0) := by
  have h2 : χ.order + 1 ≤ x.1 - y.1 → bk χ y x = 0 := by
    intro h1
    obtain ⟨P, hP, hs⟩ := support hM χ hm hst hC hx
    unfold bk
    rw [hP, map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [map_smul, smul_eq_mul]
    by_cases h0 : P a = 0
    · rw [h0, zero_mul]
    · have h3 := hs a ha h0
      have h4 := (hy.2.2.2 a ha).2 (by omega)
      unfold bk at h4
      rw [h4, mul_zero]
  refine ⟨?_, h2⟩
  by_cases h1 : χ.order + 1 ≤ x.1 - y.1
  · exact (h2 h1).le
  · exact bk_nonpos hM χ hy.1 hx.1 (by omega) (by omega)

include hM hm hst in
theorem uniq_aux {s : ℤ} {C F F' : Finset (ℤ × B)} (hC : WCl χ m s C) (hF : Del χ m s C F) (hF' : Del χ m s C F') {c c' : ℤ × B → ℝ}
    (h0 : ∀ z, 0 ≤ c z) (h0' : ∀ z, 0 ≤ c' z) (h1 : ∀ z, z ∉ F → c z = 0) (h1' : ∀ z, z ∉ F' → c' z = 0)
    (he : ∑ z ∈ F, c z • lv χ z = ∑ z ∈ F', c' z • lv χ z) {x : ℤ × B} (hmax : ∀ z, x.1 < z.1 → c z = c' z) : ¬ c' x < c x := by
  intro hlt
  have hxF : x ∈ F := by by_contra h; rw [h1 x h] at hlt; exact absurd hlt (not_lt.2 (h0' x))
  have hxA := hF.2 x hxF
  have e1' : ∑ z ∈ F ∪ F', c z • lv χ z = ∑ z ∈ F, c z • lv χ z :=
    (Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [h1 z hz, zero_smul]).symm
  have e2' : ∑ z ∈ F ∪ F', c' z • lv χ z = ∑ z ∈ F', c' z • lv χ z :=
    (Finset.sum_subset Finset.subset_union_right fun z _ hz => by rw [h1' z hz, zero_smul]).symm
  have e3' : ∑ z ∈ F ∪ F', (c z - c' z) • lv χ z = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [e1', e2', he, sub_self]
  have hpl : ∀ z ∈ F ∪ F', IsPl χ z := fun z hz => by
    rcases Finset.mem_union.1 hz with h | h
    · exact (hF.2 z h).1
    · exact (hF'.2 z h).1
  have e4' : ∑ z ∈ F ∪ F', (c z - c' z) • dv χ z = 0 := by
    have : ∑ z ∈ F ∪ F', (c z - c' z) • dv χ z = (∑ z ∈ F ∪ F', (c z - c' z) • lv χ z) - ρ cs gg (∑ z ∈ F ∪ F', (c z - c' z) • lv χ z) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z hz => by rw [dl hM χ (hpl z hz), map_smul, smul_sub]
    rw [this, e3', map_zero, sub_zero]
  have e5' : ∑ z ∈ F ∪ F', (c z - c' z) * bk χ z x = 0 := by
    have := congrArg (fun v => ip M v (lv χ x)) e4'
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at this
    exact this
  have hpos : 0 < ∑ z ∈ F ∪ F', (c z - c' z) * bk χ z x := by
    refine Finset.sum_pos' (fun z hz => ?_) ⟨x, Finset.mem_union_left _ hxF, ?_⟩
    · by_cases hzx : z = x
      · subst hzx; rw [e1 hM χ rfl, if_pos rfl, mul_one]; linarith
      rcases lt_trichotomy z.1 x.1 with h | h | h
      · have a1 : c z * bk χ z x = 0 := by
          by_cases hzF : z ∈ F
          · rw [((Cmp_def χ).1 hF.1).2 z hzF x hxF hzx h.le, mul_zero]
          · rw [h1 z hzF, zero_mul]
        have a2 : c' z * bk χ z x ≤ 0 := by
          by_cases hzF : z ∈ F'
          · exact mul_nonpos_of_nonneg_of_nonpos (h0' z) (sign hM χ hm hst hC hxA (hF'.2 z hzF) h).1
          · rw [h1' z hzF, zero_mul]
        rw [sub_mul]; linarith
      · rw [e1 hM χ h.symm, if_neg hzx, mul_zero]
      · rw [hmax z h, sub_self, zero_mul]
    · rw [e1 hM χ rfl, if_pos rfl, mul_one]; linarith
  exact absurd e5' hpos.ne'

include hM hm hst in
/-- **Lemma 2A.4 (uniqueness)** -/
theorem uniq {s : ℤ} {C F F' : Finset (ℤ × B)} (hC : WCl χ m s C) (hF : Del χ m s C F) (hF' : Del χ m s C F') {c c' : ℤ × B → ℝ}
    (h0 : ∀ z, 0 ≤ c z) (h0' : ∀ z, 0 ≤ c' z) (h1 : ∀ z, z ∉ F → c z = 0) (h1' : ∀ z, z ∉ F' → c' z = 0)
    (he : ∑ z ∈ F, c z • lv χ z = ∑ z ∈ F', c' z • lv χ z) : c = c' := by
  by_contra hne
  obtain ⟨z0, hz0⟩ := Function.ne_iff.1 hne
  have hsub : ∀ z, c z ≠ c' z → z ∈ F ∪ F' := fun z hz => by
    by_contra h; rw [Finset.mem_union, not_or] at h; exact hz (by rw [h1 z h.1, h1' z h.2])
  obtain ⟨x, hx, hmax⟩ := ((F ∪ F').filter fun z => c z ≠ c' z).exists_max_image (fun z => z.1) ⟨z0, Finset.mem_filter.2 ⟨hsub z0 hz0, hz0⟩⟩
  have hm' : ∀ z, x.1 < z.1 → c z = c' z := fun z hz => by
    by_contra h; exact absurd (hmax z (Finset.mem_filter.2 ⟨hsub z h, h⟩)) (not_le.2 hz)
  rcases lt_or_gt_of_ne (Finset.mem_filter.1 hx).2 with h | h
  · exact uniq_aux hM χ hm hst hC hF' hF h0' h0 h1' h1 he.symm (fun z hz => (hm' z hz).symm) h
  · exact uniq_aux hM χ hm hst hC hF hF' h0 h0' h1 h1' he hm' h

theorem del_sub {s : ℤ} {C F G : Finset (ℤ × B)} (hF : Del χ m s C F) (h : G ⊆ F) : Del χ m s C G :=
  ⟨(Cmp_def χ).2 ⟨fun x hx => ((Cmp_def χ).1 hF.1).1 x (h hx), fun x hx y hy => ((Cmp_def χ).1 hF.1).2 x (h hx) y (h hy)⟩, fun x hx => hF.2 x (h hx)⟩

/-- the four statements on the admissible places of one time window. -/
def ADM (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∀ (s : ℤ) (C : Finset (ℤ × B)), WCl χ m s C →
    (∀ x, Adm χ m s C x → ∃! P : ℤ × B → ℝ, (∀ a, a ∉ C → P a = 0) ∧ lv χ x = ∑ a ∈ C, P a • lv χ a) ∧
    (∀ x, Adm χ m s C x → ∀ P : ℤ × B → ℝ, lv χ x = ∑ a ∈ C, P a • lv χ a → ∀ a ∈ C, P a ≠ 0 → x.1 - χ.order ≤ a.1 ∧ a.1 ≤ x.1) ∧
    (∀ x y, Adm χ m s C x → Adm χ m s C y → y.1 < x.1 → bk χ y x ≤ 0 ∧ (χ.order + 1 ≤ x.1 - y.1 → bk χ y x = 0)) ∧
    (Del χ m s C C ∧ (∀ F G, Del χ m s C F → G ⊆ F → Del χ m s C G) ∧
      (∀ F, Del χ m s C F → LinearIndependent ℝ fun x : F => lv χ (x : ℤ × B)) ∧
      ∀ F F', Del χ m s C F → Del χ m s C F' → F75.coneOf (lv χ) F ∩ F75.coneOf (lv χ) F' = F75.coneOf (lv χ) (F ∩ F'))

include hM hm hst in
theorem adm : ADM χ m := by
  intro s C hC
  have hself : Del χ m s C C := (del_iff χ).2 ⟨hC.1, fun a ha b hb =>
    ⟨fun h => ((Cmp_def χ).1 hC.1).2 a ha b hb (by rintro rfl; omega) (by omega), fun h => ((Cmp_def χ).1 hC.1).2 b hb a ha (by rintro rfl; omega) h.le⟩⟩
  have hz : ∀ P P' : ℤ × B → ℝ, ∑ a ∈ C, P a • lv χ a = ∑ a ∈ C, P' a • lv χ a → ∀ a ∈ C, P a = P' a := fun P P' h a ha => by
    have := l_zero hM χ hC.1 (fun a => P a - P' a) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [h, sub_self]) a ha
    exact sub_eq_zero.1 this
  refine ⟨fun x hx => ?_, fun x hx P hP a ha hne => ?_, fun x y hx hy h => sign hM χ hm hst hC hx hy h, hself, fun F G hF h => del_sub χ hF h,
    fun F hF => l_li hM χ hF.1, fun F F' hF hF' => ?_⟩
  · obtain ⟨P, hP, -⟩ := support hM χ hm hst hC hx
    refine ⟨fun a => if a ∈ C then P a else 0, ⟨fun a ha => if_neg ha, ?_⟩, fun P' hP' => ?_⟩
    · rw [hP]; exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [if_pos ha]
    · funext a
      by_cases ha : a ∈ C
      · rw [if_pos ha]; exact hz P' P (by rw [← hP'.2, ← hP]) a ha
      · rw [if_neg ha]; exact hP'.1 a ha
  · obtain ⟨P', hP', hs⟩ := support hM χ hm hst hC hx
    exact hs a ha (by rw [← hz P P' (by rw [← hP, ← hP']) a ha]; exact hne)
  · ext v; constructor
    · rintro ⟨⟨l, hl, e⟩, ⟨l', hl', e'⟩⟩
      have key := uniq hM χ hm hst hC hF hF' (c := fun z => if z ∈ F then l z else 0) (c' := fun z => if z ∈ F' then l' z else 0)
        (fun z => by split_ifs with h; exacts [hl z h, le_rfl]) (fun z => by split_ifs with h; exacts [hl' z h, le_rfl])
        (fun z h => if_neg h) (fun z h => if_neg h) (by
          have k1 : ∑ z ∈ F, (if z ∈ F then l z else 0) • lv χ z = v := by rw [e]; exact Finset.sum_congr rfl fun z hz => by rw [if_pos hz]
          have k2 : ∑ z ∈ F', (if z ∈ F' then l' z else 0) • lv χ z = v := by rw [e']; exact Finset.sum_congr rfl fun z hz => by rw [if_pos hz]
          rw [k1, k2])
      refine ⟨l, fun a ha => hl a (Finset.mem_inter.1 ha).1, ?_⟩
      rw [e]; symm
      refine Finset.sum_subset Finset.inter_subset_left fun z hz hz' => ?_
      have h2 := congrFun key z
      rw [if_pos hz, if_neg fun h => hz' (Finset.mem_inter.2 ⟨hz, h⟩)] at h2
      rw [h2, zero_smul]
    · rintro ⟨l, hl, e⟩
      have k : ∀ G : Finset (ℤ × B), F ∩ F' ⊆ G → v ∈ F75.coneOf (lv χ) G := fun G hG =>
        ⟨fun z => if z ∈ F ∩ F' then l z else 0, fun a _ => by dsimp only; split_ifs with h; exacts [hl a h, le_rfl], by
          rw [e]
          rw [← Finset.sum_subset hG fun z _ hz => by beta_reduce; rw [if_neg hz, zero_smul]]
          exact Finset.sum_congr rfl fun z hz => by beta_reduce; rw [if_pos hz]⟩
      exact ⟨k F Finset.inter_subset_left, k F' Finset.inter_subset_right⟩

end Adms

end SMALLROWS

namespace SMALLROWS

open F1 F16 F74 FUSSPL VIII11M

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

def Lift (χ : Bicolouring cs) (st : B → B) (m : ℕ) (F : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x : ℤ × B) : Prop := IsPl χ x ∧ ∃ y, cl χ st m x y ∈ F

/-- The pair `(A, F)` of sets of vertices is CUT AT `s`: `E(a,b) = 0` for all lifts `a` of `A` and `b` of `F` with `t_a < s ≤ t_b` and `t_b - t_a ≤ h`. -/
def CutAt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A F : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (s : ℤ) : Prop :=
  ∀ a b, Lift χ st m A a → Lift χ st m F b → a.1 < s → s ≤ b.1 → b.1 - a.1 ≤ χ.order → bk χ a b = 0

open Classical in
/-- The integers `s` of one period `[s₀, s₀ + L)` at which `(A, F)` is not cut. -/
noncomputable def Unc (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A F : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (s₀ : ℤ) : Finset ℤ :=
  (Finset.Ico s₀ (s₀ + Lp χ m)).filter fun s => ¬ CutAt χ st m A F s

/-- `F` is a face with `j` vertices of the link complex `Lk(A)`: it lies in a facet linked with `A`. -/
def LkF (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A F : Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop := ∃ A' ∈ Fcs χ st m, Linked χ st m A A' ∧ F ⊆ A'

/-- the integers of one period at which the pair is not cut are at most `j h` (this is the total length of the gaps that are not cut, modulo `L`);
so for `j ≤ m` each window of `L` integers contains a time cut. -/
def TCUT (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ A ∈ Fcs χ st m, ∀ F, LkF χ st m A F → F.Finite ∧ ∀ s₀ : ℤ,
    ((Unc χ st m A F s₀).card ≤ F.ncard * χ.order) ∧ (F.ncard ≤ m → ∃ s, s₀ ≤ s ∧ s < s₀ + Lp χ m ∧ CutAt χ st m A F s)

def FLAGCUT (χ : Bicolouring cs) (m : ℕ) (s : ℤ) : Prop :=
  ∀ C F : Finset (ℤ × B), WCl χ m s C → Cmp χ m s F → C2 χ C F → ∃ D : Finset (ℤ × B), F ⊆ D ∧ WCl χ m s D ∧ C2 χ C D

/-- a face `F` of `K = CPF^(m)(W)` each of whose vertices is linked with each vertex of a facet `A`, and which is cut at some time, lies in a facet linked with `A`. -/
def FLAGW (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ A ∈ Fcs χ st m, ∀ F, (∃ A₀ ∈ Fcs χ st m, F ⊆ A₀) → (∀ v ∈ A, ∀ v' ∈ F, LkV χ st m v v') → (∃ s, CutAt χ st m A F s) → LkF χ st m A F

open Classical in
/-- The entry of the matrix `G^(A,B)` in the row of the label of `a` and the column of the lift `b`, for `a`, `b` in one window of `L` integers: -/
noncomputable def colG (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (a b : ℤ × B) : ℝ :=
  if a ∈ Wn χ m C (b.1 - Lp χ m + 1) then G a b else G (shk χ st m (-1) a) b

/-- for each facet `A = [C,1]` (window `[s, s+L)`) and each set `F` of `Δ_s(C)` there is a facet `A'` over an `m`-cluster `D`, linked with `A`
and cut at `s`, such that the point `p_F = Σ_F l_x` lies in the local-fan cone `G^(A,A')(R^D_(≥0))`, written in the basis `l_a`, `a ∈ C_s`: it is a combination with coefficients `q_b ≥ 0` of the columns
`Σ_(a ∈ C_s) G_ab l_a`, `b ∈ D_s`. -/
def SUPPORT (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) : Prop :=
  ∀ C, IsCl χ st m C → ∀ F, Del χ m s (Wn χ m C s) F →
    ∃ D g G, IsCl χ st m D ∧ Linked χ st m (fac χ st m C 1 s) (fac χ st m D g s) ∧ CutAt χ st m (fac χ st m C 1 s) (fac χ st m D g s) s ∧ IsG χ m C D G ∧
      ∃ q : ℤ × B → ℝ, (∀ b, 0 ≤ q b) ∧ ∑ x ∈ F, lv χ x = ∑ b ∈ Wn χ m D s, q b • ∑ a ∈ Wn χ m C s, colG χ st m C G a b • lv χ a

end Defs

section Tc
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
/-- the uncut times: each lies in `(t_b - h, t_b]` for a lift `b` of `F` -/
theorem unc_card (A F : Set Cl) (hF : F.Finite) (s₀ : ℤ) : (Unc χ st m A F s₀).card ≤ F.ncard * χ.order := by
  have hL := L_pos hM χ (m := m)
  choose! r hr using fun (v : Cl) (h : ∃ x y, v = cl χ st m x y) => (show ∃ t : ℤ, ∃ x y, v = cl χ st m x y ∧ x.1 = t from by obtain ⟨x, y, h⟩ := h; exact ⟨x.1, x, y, h, rfl⟩)
  let T : Finset (Cl × ℕ) := hF.toFinset ×ˢ Finset.range χ.order
  let φ : Cl × ℕ → ℤ := fun p => s₀ + (r p.1 - p.2 - s₀) % LL
  have h1 : Unc χ st m A F s₀ ⊆ T.image φ := by
    intro s hs
    unfold Unc at hs
    rw [Finset.mem_filter, Finset.mem_Ico] at hs
    obtain ⟨⟨a1, a2⟩, h2⟩ := hs
    unfold CutAt at h2
    push_neg at h2
    obtain ⟨a, b, ha, ⟨hb, y, hy⟩, h3, h4, h5, -⟩ := h2
    obtain ⟨x', y', hy', hx'⟩ := hr _ ⟨b, y, rfl⟩
    obtain ⟨k, hk, -⟩ := (cl_iff hM χ hst).1 hy'
    rw [Finset.mem_image]
    refine ⟨(cl χ st m b y, (b.1 - s).toNat), ?_, ?_⟩
    · simp only [T, Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_range]
      exact ⟨hy, by omega⟩
    · simp only [φ]
      rw [← hx', hk, sh_fst', Int.toNat_of_nonneg (by omega)]
      rw [show b.1 + k * LL - (b.1 - s) - s₀ = (s - s₀) + LL * k by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      ring
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  simp only [T, Finset.card_product, Finset.card_range]
  rw [Set.ncard_eq_toFinset_card F hF]

include hM hm hst in
theorem fcs_fin {A : Set Cl} (hA : A ∈ Fcs χ st m) : A.Finite := by
  obtain ⟨C, g, -, rfl⟩ := hA
  refine ((Wn χ m C 0).finite_toSet.image fun a => cl χ st m a (ρ cs g (lv χ a))).subset ?_
  rintro v ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

include hM hm hst in
theorem tcut : TCUT χ st m := by
  rintro A hA F ⟨A', hA', -, hF⟩
  have hfin := (fcs_fin hM χ hm hst hA').subset hF
  refine ⟨hfin, fun s₀ => ⟨unc_card hM χ hst A F hfin s₀, fun hj => ?_⟩⟩
  by_contra h
  push_neg at h
  have h1 : Unc χ st m A F s₀ = Finset.Ico s₀ (s₀ + LL) := by
    unfold Unc
    refine Finset.filter_true_of_mem fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    exact h s hs.1 hs.2
  have h2 := unc_card hM χ (m := m) hst A F hfin s₀
  rw [h1, Int.card_Ico] at h2
  have h3 : F.ncard * χ.order ≤ m * χ.order := Nat.mul_le_mul_right _ hj
  have h4 : ((m * χ.order : ℕ) : ℤ) = LL - 2 := by unfold Lp; push_cast; ring
  omega

/-! ### raising the level -/

theorem Lp_succ : Lp χ (m + 1) = LL + χ.order := by unfold Lp; push_cast; ring

include hM hst in
theorem up_inj {x y : ℤ × B} (h : up χ st x = up χ st y) : x = y := by rw [← dn_up hM χ hst x, h, dn_up hM χ hst y]

include hM hst in
theorem dn_inj {x y : ℤ × B} (h : dn χ st x = dn χ st y) : x = y := by rw [← up_dn hM χ hst x, h, up_dn hM χ hst y]

include hM hm hst in
/-- **Lemma 2A.6**: -/
theorem level {s : ℤ} (h : FLAGCUT χ (m + 1) s) : FLAGCUT χ m s := by
  intro C F hC hF h2
  have hC1 := (Cmp_def χ).1 hC.1
  have hF1 := (Cmp_def χ).1 hF
  have hh := ord_pos hM χ
  have huf : ∀ x : ℤ × B, (up χ st x).1 = x.1 + χ.order := fun x => rfl
  have hdf : ∀ x : ℤ × B, (dn χ st x).1 = x.1 - χ.order := fun x => rfl
  have hup : ∀ G : Finset (ℤ × B), Cmp χ m s G → Cmp χ (m + 1) s (G.image (up χ st)) := by
    intro G hG
    have hG := (Cmp_def χ).1 hG
    refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      have := hG.1 z hz
      refine ⟨up_pl' hM χ hst this.1, ?_, ?_⟩ <;> rw [huf]
      · omega
      · rw [Lp_succ]; omega
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rw [bk_up hM χ hst]
      rw [huf, huf] at hle
      exact hG.2 z hz w hw (fun e => hne (by rw [e])) (by omega)
  have hC' : WCl χ (m + 1) s (C.image (up χ st)) := ⟨hup C hC.1, by
    rw [Finset.card_image_of_injective _ fun x y h => up_inj hM χ hst h]; exact hC.2⟩
  obtain ⟨D', h3, h4, h5⟩ := h (C.image (up χ st)) (F.image (up χ st)) hC' (hup F hF) (by
    intro a ha b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    have := h2 z hz w hw
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [bk_up hM χ hst] <;> rw [huf, huf] at h
    · exact this.1 (by omega)
    · exact this.2 (by omega))
  have hD1 := (Cmp_def χ).1 h4.1
  -- no place of `D'` is before `s + h`
  have hlow : ∀ b ∈ D', s + χ.order ≤ b.1 := by
    intro b hb
    by_contra hlt
    have h0 : ∀ v : V, ip M (dv χ b) v = 0 := by
      intro v
      obtain ⟨c, rfl⟩ := w_span hM χ (by omega : 1 ≤ m + 1) hst hC' v
      rw [map_sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [map_smul, smul_eq_mul]
      have h6 := (h5 a ha b hb).2 (by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
        have := (hC1.1 z hz).2.1
        rw [huf]; omega)
      unfold bk at h6
      rw [h6, mul_zero]
    have h7 := e1 hM χ (rfl : b.1 = b.1)
    unfold bk at h7
    rw [h0, if_pos rfl] at h7
    exact absurd h7 (by norm_num)
  refine ⟨D'.image (dn χ st), fun x hx => ?_, ⟨(Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩, ?_⟩, fun a ha b hb => ?_⟩
  · exact Finset.mem_image.2 ⟨_, h3 (Finset.mem_image_of_mem _ hx), dn_up hM χ hst x⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have a1 := hD1.1 z hz
    have a2 := hlow z hz
    rw [Lp_succ] at a1
    refine ⟨dn_pl hM χ hst a1.1, ?_, ?_⟩ <;> rw [hdf] <;> omega
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    rw [bk_dn hM χ hst]
    rw [hdf, hdf] at hle
    exact hD1.2 z hz w hw (fun e => hne (by rw [e])) (by omega)
  · rw [Finset.card_image_of_injective _ fun x y h => dn_inj hM χ hst h]; exact h4.2
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    have := h5 _ (Finset.mem_image_of_mem _ ha) w hw
    have e1' : bk χ a (dn χ st w) = bk χ (up χ st a) w := by rw [← bk_up hM χ hst a, up_dn hM χ hst]
    have e2' : bk χ (dn χ st w) a = bk χ w (up χ st a) := by rw [← bk_up hM χ hst _ a, up_dn hM χ hst]
    rw [huf] at this
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hdf] at h
    · rw [e1']; exact this.1 (by omega)
    · rw [e2']; exact this.2 (by omega)

/-! ### Lemma 5: linking and cutting in one window -/

include hM hm hst in
theorem lift_cl {F : Set Cl} {x : ℤ × B} {y : V} (hx : IsPl χ x) (h : cl χ st m x y ∈ F) (k : ℤ) : Lift χ st m F (shk χ st m k x) :=
  ⟨sh_pl' hM χ hst hx k, sgv ((m : ℤ) * k) y, by rw [cl_sh hM χ hst]; exact h⟩

include hM hm hst in
/-- Lemma 5 (a) for one pair of places of the window -/
theorem c2_pair {s : ℤ} {a b : ℤ × B} (ha : IsPl χ a) (hb : IsPl χ b) (wa : s ≤ a.1 ∧ a.1 ≤ s + LL - 1) (wb : s ≤ b.1 ∧ b.1 ≤ s + LL - 1) {u u' : V}
    (hl : LkV χ st m (cl χ st m a u) (cl χ st m b u')) (hcut : a.1 - LL < s → b.1 - (a.1 - LL) ≤ χ.order → bk χ (shk χ st m (-1) a) b = 0) :
    (χ.order + 1 ≤ b.1 - a.1 → bk χ a b = 0) ∧ (b.1 < a.1 → bk χ b a = 0) ∧ ip M u u' = ip M (lv χ a) (lv χ b) := by
  by_cases hab : b.1 < a.1
  · have h1 : LkV χ st m (cl χ st m a u) (cl χ st m (shk χ st m 1 b) (sgv ((m : ℤ) * 1) u')) := by rw [cl_sh hM χ hst]; exact hl
    obtain ⟨g, e1', e2', h2⟩ := (LkV_iff hM χ hm hst ha (sh_pl' hM χ hst hb 1) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega) _ _).1 h1
    have h3 : bk χ b a = 0 := by
      rw [← e4' hM χ hm hst ha hb]
      rcases h2 with h2 | h2
      · rw [sh_fst'] at h2
        have h4 := hcut (by omega) (by omega)
        have h5 : shk χ st m 1 (shk χ st m (-1) a) = a := by rw [sh_sh' hM χ hst, show (1 : ℤ) + -1 = 0 by norm_num, sh_zero']
        rw [← h5, bk_sh hM χ hm hst]; exact h4
      · exact h2
    refine ⟨fun h => by omega, fun _ => h3, ?_⟩
    have h6 : sg m * ip M u u' = sg m * ip M (lv χ a) (lv χ b) := by
      have h7 : ip M u (sgv ((m : ℤ) * 1) u') = ip M (lv χ a) (lv χ (shk χ st m 1 b)) := by rw [e1', e2', ip_rho]
      rw [lv_sh hM χ hm hst, mul_one, zpow_one, sgv_sg, sgv_sg, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h7
      rw [h7, show ρ cs gg (lv χ b) = lv χ b - dv χ b by rw [dl hM χ hb]; abel, map_sub, ip_symm (lv χ a) (dv χ b), show ip M (dv χ b) (lv χ a) = 0 from h3, sub_zero]
    exact sg_cancel h6
  · obtain ⟨g, rfl, rfl, h2⟩ := (LkV_iff hM χ hm hst ha hb (by omega) (by omega) _ _).1 hl
    exact ⟨fun h => h2.resolve_left (by omega), fun h => absurd h hab, ip_rho cs g _ _⟩

include hM hm hst in
/-- the converse of Lemma 7 of the count proof: window forms with (c2) give linked facets -/
theorem linked_of {s : ℤ} {C D : Set (ℤ × B)} (hC : IsCl χ st m C) (hD : IsCl χ st m D) (h : C2 χ (Wn χ m C s) (Wn χ m D s)) (g : W) :
    Linked χ st m (fac χ st m C g s) (fac χ st m D g s) := by
  rintro v ⟨a, ha, rfl⟩ v' ⟨b, hb, rfl⟩
  have a1 := (mem_Wn χ).1 ha
  have b1 := (mem_Wn χ).1 hb
  have hpa := hC.1.pl a a1.1
  have hpb := hD.1.pl b b1.1
  have h2 := h a ha b hb
  by_cases hab : b.1 < a.1
  · exact flipL hM χ hm hst hpa hpb (h2.2 hab) g (by omega) (by omega)
  · refine (LkV_iff hM χ hm hst hpa hpb (by omega) (by omega) _ _).2 ⟨g, rfl, rfl, ?_⟩
    by_cases h3 : b.1 - a.1 ≤ χ.order
    · exact Or.inl h3
    · exact Or.inr (h2.1 (by omega))

include hM hm hst in

theorem flagw_of (h : ∀ s, FLAGCUT χ m s) : FLAGW χ st m := by
  rintro A hA F ⟨A₀, hA₀, hFA⟩ hl ⟨s, hs⟩
  obtain ⟨C, y, f, hy⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨D₀, y₀, f₀, hy₀⟩ := fcs_ex hM χ hm hst hA₀
  let Fs : Finset (ℤ × B) := (Wn χ m D₀ s).filter fun b => cl χ st m b (y₀ b) ∈ F
  have hFs : ∀ b, b ∈ Fs ↔ b ∈ Wn χ m D₀ s ∧ cl χ st m b (y₀ b) ∈ F := fun b => Finset.mem_filter
  have key : ∀ a ∈ Wn χ m C s, ∀ b ∈ Fs, (χ.order + 1 ≤ b.1 - a.1 → bk χ a b = 0) ∧ (b.1 < a.1 → bk χ b a = 0) ∧ ip M (y a) (y₀ b) = ip M (lv χ a) (lv χ b) := by
    intro a ha b hb
    have a1 := (mem_Wn χ).1 ha
    have b0 := (hFs b).1 hb
    have b1 := (mem_Wn χ).1 b0.1
    have hpa := hy.clu.1.pl a a1.1
    have hpb := hy₀.clu.1.pl b b1.1
    have hA' : cl χ st m a (y a) ∈ A := (hy.vec _).2 ⟨a, a1.1, rfl⟩
    refine c2_pair hM χ hm hst hpa hpb a1.2 b1.2 (hl _ hA' _ b0.2) fun h1 h2 => ?_
    refine hs _ _ (lift_cl hM χ hm hst hpa hA' (-1)) ⟨hpb, _, b0.2⟩ ?_ b1.2.1 ?_ <;> rw [sh_fst'] <;> omega
  have hy0 : ∀ b ∈ Fs, y₀ b = ρ cs (f s) (lv χ b) := by
    intro b hb
    refine ip_ext cs fun w => ?_
    obtain ⟨c, hc⟩ := l_span hM χ hm hst hy.clu s (ρ cs (f s)⁻¹ w)
    have hw : w = ∑ a ∈ Wn χ m C s, c a • y a := by
      rw [← rho_inv' (cs := cs) (f s) w, hc, map_sum]
      exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hy.el _ a ha]
    rw [hw, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, ip_symm _ (y a), (key a ha b hb).2.2, ip_symm _ (y a), hy.el _ a ha, ip_rho]
  have hcF : Cmp χ m s Fs := by
    have := (Cmp_def χ).1 (Wn_Cmp hM χ hy₀.clu.1 s)
    exact (Cmp_def χ).2 ⟨fun x hx => this.1 x ((hFs x).1 hx).1, fun x hx z hz => this.2 x ((hFs x).1 hx).1 z ((hFs z).1 hz).1⟩
  obtain ⟨Ds, h1, h2, h3⟩ := h s (Wn χ m C s) Fs ⟨Wn_Cmp hM χ hy.clu.1 s, cl_card hM χ hm hst hy.clu s⟩ hcF fun a ha b hb => ⟨(key a ha b hb).1, (key a ha b hb).2.1⟩
  obtain ⟨h4, h5⟩ := wcl_cl hM χ hm hst h2
  refine ⟨fac χ st m (orb χ st m Ds) (f s) s, fac_mem hM χ hm hst h4 _ _, ?_, fun v hv => ?_⟩
  · rw [fct_fac hM χ hm hst hy s]
    exact linked_of hM χ hm hst hy.clu h4 (by rw [h5]; exact h3) _
  · obtain ⟨x, hx, rfl⟩ := (hy₀.vec v).1 (hFA hv)
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s x
    have e : cl χ st m x (y₀ x) = cl χ st m (shk χ st m k x) (y₀ (shk χ st m k x)) := by
      rw [tw_all hM χ hst hy₀.clu.1 hy₀.tw hx, cl_sh hM χ hst]
    have hb : shk χ st m k x ∈ Fs := (hFs _).2 ⟨(mem_Wn χ).2 ⟨hy₀.clu.1.sh x hx k, hk⟩, by rw [← e]; exact hv⟩
    exact ⟨_, by rw [h5]; exact h1 hb, by rw [e, hy0 _ hb]⟩

include hM hm hst in

theorem flagcut_of {s : ℤ} (h : SUPPORT χ st m s) : FLAGCUT χ m s := by
  intro C F hC hF h2
  obtain ⟨hC1, hC2⟩ := wcl_cl hM χ hm hst hC
  have hDF : Del χ m s C F := (del_iff χ).2 ⟨hF, h2⟩
  obtain ⟨D, g, G, hD, hl, hcut, hG, q, hq, hp⟩ := h (orb χ st m C) hC1 F (by rw [hC2]; exact hDF)
  have mA : ∀ a ∈ Wn χ m (orb χ st m C) s, cl χ st m a (ρ cs 1 (lv χ a)) ∈ fac χ st m (orb χ st m C) 1 s := fun a ha => ⟨a, ha, rfl⟩
  have mB : ∀ b ∈ Wn χ m D s, cl χ st m b (ρ cs g (lv χ b)) ∈ fac χ st m D g s := fun b hb => ⟨b, hb, rfl⟩
  have key : C2 χ C (Wn χ m D s) := by
    intro a ha b hb
    rw [← hC2] at ha
    have a1 := (mem_Wn χ).1 ha
    have b1 := (mem_Wn χ).1 hb
    have hpa := hC1.1.pl a a1.1
    have hpb := hD.1.pl b b1.1
    have := c2_pair hM χ hm hst hpa hpb a1.2 b1.2 (hl _ (mA a ha) _ (mB b hb)) fun h1 h2 => by
      refine hcut _ _ (lift_cl hM χ hm hst hpa (mA a ha) (-1)) ⟨hpb, _, mB b hb⟩ ?_ b1.2.1 ?_ <;> rw [sh_fst'] <;> omega
    exact ⟨this.1, this.2.1⟩
  have hDD : Del χ m s C (Wn χ m D s) := (del_iff χ).2 ⟨Wn_Cmp hM χ hD.1 s, key⟩
  -- the columns of `G` are the vectors `l_b`
  have hcol : ∀ b ∈ Wn χ m D s, ∑ a ∈ Wn χ m (orb χ st m C) s, colG χ st m (orb χ st m C) G a b • lv χ a = lv χ b := by
    intro b hb
    have b1 := (mem_Wn χ).1 hb
    obtain ⟨P, hP, hs⟩ := support hM χ hm hst hC (hDD.2 b hb)
    set Wb := Wn χ m (orb χ st m C) (b.1 - LL + 1) with hWb
    have hh := ord_pos hM χ
    have hhL := h_le hM χ hm
    have hin : ∀ a ∈ C, P a ≠ 0 → a ∈ Wb := fun a ha hne => by
      have := hs a ha hne
      rw [← hC2] at ha
      exact (mem_Wn χ).2 ⟨((mem_Wn χ).1 ha).1, by omega, by omega⟩
    have e1' : lv χ b = ∑ a ∈ Wb, G a b • lv χ a :=
      d_to_l hM χ hm hst (hD.1.pl b b1.1) (fun a ha => hC1.1.pl a ((mem_Wn χ).1 ha).1) (fun a => G a b) (hG b b1.1)
    have e2' : lv χ b = ∑ a ∈ Wb, (if a ∈ C then P a else 0) • lv χ a := by
      rw [hP, ← Finset.sum_filter_ne_zero (s := C)]
      rw [← Finset.sum_filter_ne_zero (s := Wb)]
      refine Finset.sum_congr ?_ fun a ha => ?_
      · ext a
        rw [Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨hin a h1 fun h0 => h2 (by rw [h0, zero_smul]), by rw [if_pos h1]; exact h2⟩
        · rintro ⟨h1, h2⟩
          by_cases h3 : a ∈ C
          · rw [if_pos h3] at h2; exact ⟨h3, h2⟩
          · rw [if_neg h3, zero_smul] at h2; exact absurd rfl h2
      · have h3 : a ∈ C := by
          by_contra h3
          have h4 := (Finset.mem_filter.1 ha).2
          rw [if_neg h3, zero_smul] at h4; exact h4 rfl
        rw [if_pos h3]
    have e3' : ∀ a ∈ Wb, G a b = if a ∈ C then P a else 0 := fun a ha => by
      have := l_zero hM χ (Wn_Cmp hM χ hC1.1 _) (fun a => G a b - if a ∈ C then P a else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hWb, ← e1', ← e2', sub_self]) a ha
      exact sub_eq_zero.1 this
    rw [hP, hC2]
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    have ha' := ha
    rw [← hC2] at ha'
    have a1 := (mem_Wn χ).1 ha'
    unfold colG
    split_ifs with h1
    · rw [e3' a h1, if_pos ha]
    · have h0 : P a = 0 := by by_contra hne; exact h1 (hin a ha hne)
      rw [h0]
      have h3 : ¬ a.1 ≤ b.1 := fun h3 => h1 ((mem_Wn χ).2 ⟨a1.1, by omega, h3.trans (by omega)⟩)
      have h4 : shk χ st m (-1) a ∈ Wb := (mem_Wn χ).2 ⟨hC1.1.sh a a1.1 _, by rw [sh_fst']; omega, by rw [sh_fst']; omega⟩
      have h5 : shk χ st m (-1) a ∉ C := fun h5 => by
        rw [← hC2] at h5
        have := ((mem_Wn χ).1 h5).2.1
        rw [sh_fst'] at this; omega
      rw [e3' _ h4, if_neg h5]
  refine ⟨Wn χ m D s, ?_, ⟨Wn_Cmp hM χ hD.1 s, cl_card hM χ hm hst hD s⟩, key⟩
  have hu := uniq hM χ hm hst hC hDF hDD (c := fun z => if z ∈ F then 1 else 0) (c' := fun z => if z ∈ Wn χ m D s then q z else 0)
    (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs; exacts [hq z, le_rfl]) (fun z h => if_neg h) (fun z h => if_neg h) (by
      have k1 : ∑ z ∈ F, (if z ∈ F then (1 : ℝ) else 0) • lv χ z = ∑ x ∈ F, lv χ x := Finset.sum_congr rfl fun z hz => by rw [if_pos hz, one_smul]
      rw [k1, hp]
      exact Finset.sum_congr rfl fun z hz => by rw [if_pos hz, hcol z hz])
  intro x hx
  by_contra hn
  have := congrFun hu x
  rw [if_pos hx, if_neg hn] at this
  exact one_ne_zero this

def RAISE (χ : Bicolouring cs) (st : B → B) : Prop :=
  (∀ m s, 1 ≤ m → SUPPORT χ st m s → FLAGCUT χ m s) ∧ (∀ m, 1 ≤ m → (∀ s, FLAGCUT χ m s) → FLAGW χ st m) ∧ (∀ m s, 1 ≤ m → FLAGCUT χ (m + 1) s → FLAGCUT χ m s) ∧
  ((∀ m s, 2 ≤ m → SUPPORT χ st m s) → ∀ m, 1 ≤ m → (∀ s, FLAGCUT χ m s) ∧ FLAGW χ st m)

include hM hst in
theorem raise : RAISE χ st := by
  refine ⟨fun m s hm h => flagcut_of hM χ hm hst h, fun m hm h => flagw_of hM χ hm hst h, fun m s hm h => level hM χ hm hst h, fun h m hm => ?_⟩
  have h1 : ∀ s, FLAGCUT χ m s := fun s => level hM χ hm hst (flagcut_of hM χ (by omega : 1 ≤ m + 1) hst (h (m + 1) s (by omega)))
  exact ⟨h1, flagw_of hM χ hm hst h1⟩

end Tc

end SMALLROWS

/-! ## Part 3: complete simplicial fans (Lemma 2, Corollary 3) -/
namespace SMALLROWS

open F1 F16

section Nums
variable {ι : Type} [LinearOrder ι]

/-- `f_(l-1)`: the number of the faces with `l` vertices. -/
def fnum (Φ : Finset (Finset ι)) (l : ℕ) : ℕ := (Φ.filter fun c => c.card = l).card

/-- (1.1): `h_i = Σ_(l ≤ i) (-1)^(i-l) binom(d-l, i-l) f_(l-1)` for the numbers `f` (`f l` = the number of the faces with `l` vertices). -/
def hnum (d : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℤ := ∑ l ∈ Finset.range (i + 1), (-1) ^ (i - l) * ((d - l).choose (i - l) : ℤ) * (f l : ℤ)

/-- The numbers `c_(n,j)` of (1.2): `c_(2k+1,j) = 2 (-1)^(k-j) binom(2k-j, k-j)`, `c_(2k,j) = (-1)^(k-j) (binom(2k-j-1, k-j) - binom(2k-j-1, k-j-1))`, where `binom(·, -1) = 0`. -/
def cnum (n j : ℕ) : ℤ :=
  if n % 2 = 1 then 2 * ((-1) ^ (n / 2 - j) * ((2 * (n / 2) - j).choose (n / 2 - j) : ℤ))
  else (-1) ^ (n / 2 - j) * (((2 * (n / 2) - j - 1).choose (n / 2 - j) : ℤ) - if j < n / 2 then ((2 * (n / 2) - j - 1).choose (n / 2 - j - 1) : ℤ) else 0)

/-- partial sums of the `h`-numbers -/
theorem sum_hnum (d : ℕ) (f : ℕ → ℕ) (K : ℕ) (hK : K < d) :
    ∑ i ∈ Finset.range (K + 1), hnum d f i = ∑ l ∈ Finset.range (K + 1), (-1) ^ (K - l) * ((d - l - 1).choose (K - l) : ℤ) * (f l : ℤ) := by
  induction K with
  | zero => simp [hnum]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    unfold hnum
    rw [Finset.sum_range_succ (fun l => (-1 : ℤ) ^ (K + 1 - l) * ((d - l).choose (K + 1 - l) : ℤ) * (f l : ℤ)), Finset.sum_range_succ (fun l => (-1 : ℤ) ^ (K + 1 - l) * ((d - l - 1).choose (K + 1 - l) : ℤ) * (f l : ℤ)),
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      obtain ⟨e, he⟩ : ∃ e, d - l = e + 1 := ⟨d - l - 1, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, K - l = r := ⟨_, rfl⟩
      rw [show K + 1 - l = r + 1 by omega, he, hr, Nat.add_sub_cancel, Nat.choose_succ_succ]
      push_cast; ring
    · simp

/-- **Corollary 3** from the symmetry of the `h`-numbers -/
theorem top_num (d : ℕ) (f : ℕ → ℕ) (hs : ∀ i ≤ d, hnum d f i = hnum d f (d - i)) :
    ∑ i ∈ Finset.range (d + 1), hnum d f i = ∑ j ∈ Finset.range (d / 2 + 1), cnum d j * (f j : ℤ) := by
  obtain ⟨k, hk⟩ : ∃ k, d / 2 = k := ⟨_, rfl⟩
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · have hd : d = 2 * k := by omega
    have hrefl : ∀ K ≤ k, ∑ i ∈ Finset.range K, hnum d f (d - i) = ∑ i ∈ Finset.range K, hnum d f i := fun K hK =>
      Finset.sum_congr rfl fun i hi => (hs i (by rw [Finset.mem_range] at hi; omega)).symm
    have h2 : ∑ i ∈ Finset.range (d + 1), hnum d f i = 2 * ∑ i ∈ Finset.range k, hnum d f i + hnum d f k := by
      rw [show d + 1 = (k + 1) + k by omega, Finset.sum_range_add, Finset.sum_range_succ]
      have : ∑ x ∈ Finset.range k, hnum d f (k + 1 + x) = ∑ i ∈ Finset.range k, hnum d f i := by
        rw [← Finset.sum_range_reflect, ← hrefl k le_rfl]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        congr 1; omega
      rw [this]; ring
    rw [h2, hk]
    have h3 : 2 * ∑ i ∈ Finset.range k, hnum d f i + hnum d f k = (∑ i ∈ Finset.range (k + 1), hnum d f i) + ∑ i ∈ Finset.range k, hnum d f i := by
      rw [Finset.sum_range_succ]; ring
    rw [h3]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      obtain rfl : d = 0 := by omega
      simp [hnum, cnum]
    · obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
      rw [sum_hnum d f (p + 1) (by omega), sum_hnum d f p (by omega), Finset.sum_range_succ, Finset.sum_range_succ (fun j => cnum d j * (f j : ℤ)), add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_range] at hl
        unfold cnum
        rw [if_neg (by omega), hk, if_pos (by omega)]
        obtain ⟨r, hr⟩ : ∃ r, p - l = r := ⟨_, rfl⟩
        rw [show p + 1 - l = r + 1 by omega, hr, show 2 * (p + 1) - l - 1 = d - l - 1 by omega, Nat.add_sub_cancel]
        ring
      · unfold cnum
        rw [if_neg (by omega), hk, if_neg (by omega)]
        simp
  · have hd : d = 2 * k + 1 := by omega
    have h2 : ∑ i ∈ Finset.range (d + 1), hnum d f i = 2 * ∑ i ∈ Finset.range (k + 1), hnum d f i := by
      rw [show d + 1 = (k + 1) + (k + 1) by omega, Finset.sum_range_add]
      have : ∑ x ∈ Finset.range (k + 1), hnum d f (k + 1 + x) = ∑ i ∈ Finset.range (k + 1), hnum d f i := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [hs i (by omega)]; congr 1; omega
      rw [this]; ring
    rw [h2, sum_hnum d f k (by omega), hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    unfold cnum
    rw [if_pos h1, hk, show d - l - 1 = 2 * k - l by omega]
    ring

end Nums

section Fan
variable {U ι : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)}

theorem li_eq {E : Type} [AddCommGroup E] [Module ℝ E] {f : ι → E} {c : Finset ι} (h : LinearIndependent ℝ fun a : c => f (a : ι)) {g g' : ι → ℝ}
    (he : ∑ a ∈ c, g a • f a = ∑ a ∈ c, g' a • f a) : ∀ a ∈ c, g a = g' a := by
  intro a ha
  have h1 := Fintype.linearIndependent_iff.1 h (fun a => g a - g' a) (by
    rw [Finset.sum_coe_sort c fun a => (g a - g' a) • f a]
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [he, sub_self]) ⟨a, ha⟩
  exact sub_eq_zero.1 h1

/-- the maximal cones -/
def tops (d : ℕ) (Φ : Finset (Finset ι)) : Finset (Finset ι) := Φ.filter fun c => c.card = d

variable (hF : F75.IsCompleteFan (⊤ : Submodule ℝ U) r Φ)

include hF in
/-- each vector has coordinates in each maximal cone -/
theorem crd_ex (v : U) : ∃ C : Finset ι → ι → ℝ, ∀ σ ∈ tops (Module.finrank ℝ U) Φ, v = ∑ a ∈ σ, C σ a • r a := by
  have key : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, ∃ c : ι → ℝ, v = ∑ a ∈ σ, c a • r a := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
    have hli := hF.2.2.1 σ h1
    have h3 := hli.span_eq_top_of_card_eq_finrank' (by simpa using h2)
    have h4 : v ∈ Submodule.span ℝ (Set.range fun a : σ => r (a : ι)) := by rw [h3]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h4
    refine ⟨fun a => if h : a ∈ σ then c ⟨a, h⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort σ]
    exact Finset.sum_congr rfl fun a _ => by simp
  choose! C hC using key
  exact ⟨C, hC⟩

include hF in
/-- a vector whose coordinates in all maximal cones are not zero -/
theorem gen_ex : ∃ v : U, ∀ σ ∈ tops (Module.finrank ℝ U) Φ, ∀ c : ι → ℝ, v = ∑ a ∈ σ, c a • r a → ∀ a ∈ σ, c a ≠ 0 := by
  classical
  let S : Finset (Subspace ℝ U) := (tops (Module.finrank ℝ U) Φ).biUnion fun σ => σ.image fun a => Submodule.span ℝ (r '' ((σ.erase a : Finset ι) : Set ι))
  have hS : (⊤ : Subspace ℝ U) ∉ S := by
    intro h
    obtain ⟨σ, hσ, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨a, ha, h⟩ := Finset.mem_image.1 h
    have h2 := (Finset.mem_filter.1 hσ).2
    have h3 : Module.finrank ℝ (Submodule.span ℝ (r '' ((σ.erase a : Finset ι) : Set ι))) ≤ (σ.erase a).card := by
      rw [← Finset.coe_image]
      exact (finrank_span_finset_le_card _).trans Finset.card_image_le
    have h4 : Module.finrank ℝ (Submodule.span ℝ (r '' ((σ.erase a : Finset ι) : Set ι))) = Module.finrank ℝ U := by
      have := congrArg (fun p : Submodule ℝ U => Module.finrank ℝ p) h
      rw [this, finrank_top]
    rw [Finset.card_erase_of_mem ha] at h3
    have := Finset.card_pos.2 ⟨a, ha⟩
    omega
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hS)
  refine ⟨v, fun σ hσ c hc a ha h0 => hv ?_⟩
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_image_of_mem _ ha⟩)) ?_
  rw [hc, ← Finset.add_sum_erase σ _ ha, h0, zero_smul, zero_add]
  exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)

variable (hp : ∀ c ∈ Φ, ∃ σ ∈ tops (Module.finrank ℝ U) Φ, c ⊆ σ)

set_option maxHeartbeats 1600000 in
include hF hp in
/-- **Lemma 2, the partition**: each cone `γ` lies between the face of the negative coordinates and `σ` for exactly one maximal cone `σ` -/
theorem interval {v : U} {C : Finset ι → ι → ℝ} (hC : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, v = ∑ a ∈ σ, C σ a • r a)
    (hg : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, ∀ a ∈ σ, C σ a ≠ 0) {γ : Finset ι} (hγ : γ ∈ Φ) :
    ∃! σ, σ ∈ tops (Module.finrank ℝ U) Φ ∧ γ ⊆ σ ∧ ∀ a ∈ σ, a ∉ γ → 0 < C σ a := by
  classical
  obtain ⟨-, hL⟩ := REM8.linkfan U ι r Φ hF γ hγ
  set N := Submodule.span ℝ (r '' (γ : Set ι)) with hN
  have hq0 : ∀ a ∈ γ, N.mkQ (r a) = 0 := fun a ha => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span ⟨a, ha, rfl⟩
  have hlk : ∀ c, c ∈ link Φ γ ↔ c ∈ Φ ∧ Disjoint c γ ∧ c ∪ γ ∈ Φ := fun c => by unfold link; rw [Finset.mem_filter]
  have hΦ : ∀ {σ}, σ ∈ tops (Module.finrank ℝ U) Φ → σ ∈ Φ := fun h => (Finset.mem_filter.1 h).1
  have hsd : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, γ ⊆ σ → σ \ γ ∈ link Φ γ := fun σ hσ h =>
    (hlk _).2 ⟨hF.1.2 σ (hΦ hσ) _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset h]; exact hΦ hσ⟩
  have hvq : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, γ ⊆ σ → N.mkQ v = ∑ a ∈ σ \ γ, C σ a • N.mkQ (r a) := fun σ hσ h => by
    conv_lhs => rw [hC σ hσ]
    rw [map_sum, ← Finset.sum_sdiff h, Finset.sum_eq_zero (s := γ) fun a ha => by rw [map_smul, hq0 a ha, smul_zero], add_zero]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hind := hL.2.2.1
  obtain ⟨c, hc, l, hl, hle⟩ := hL.2.2.2.2 (N.mkQ v) trivial
  obtain ⟨h1, h2, h3⟩ := (hlk c).1 hc
  obtain ⟨σ, hσ, hs⟩ := hp _ h3
  have hγσ : γ ⊆ σ := Finset.subset_union_right.trans hs
  have hcσ : c ⊆ σ \ γ := fun a ha => Finset.mem_sdiff.2 ⟨hs (Finset.mem_union_left _ ha), Finset.disjoint_left.1 h2 ha⟩
  refine ⟨σ, ⟨hσ, hγσ, fun a ha hna => ?_⟩, ?_⟩
  · have ha' : a ∈ σ \ γ := Finset.mem_sdiff.2 ⟨ha, hna⟩
    have e : ∑ a ∈ σ \ γ, C σ a • N.mkQ (r a) = ∑ a ∈ σ \ γ, (if a ∈ c then l a else 0) • N.mkQ (r a) := by
      rw [← hvq σ hσ hγσ, hle, ← Finset.sum_subset hcσ fun a _ hn => by rw [if_neg hn, zero_smul]]
      exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]
    have h4 := li_eq (hind _ (hsd σ hσ hγσ)) e a ha'
    refine lt_of_le_of_ne ?_ (hg σ hσ a ha).symm
    rw [h4]; split_ifs with h; exacts [hl a h, le_rfl]
  · have hsub : ∀ σ₁ σ₂, (σ₁ ∈ tops (Module.finrank ℝ U) Φ ∧ γ ⊆ σ₁ ∧ ∀ a ∈ σ₁, a ∉ γ → 0 < C σ₁ a) → (σ₂ ∈ tops (Module.finrank ℝ U) Φ ∧ γ ⊆ σ₂ ∧ ∀ a ∈ σ₂, a ∉ γ → 0 < C σ₂ a) → σ₁ ⊆ σ₂ := by
      rintro σ₁ σ₂ ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ a ha
      by_cases hag : a ∈ γ
      · exact b2 hag
      have m1 : N.mkQ v ∈ F75.coneOf (fun a => N.mkQ (r a)) (σ₁ \ γ) := ⟨C σ₁, fun a ha => (a3 a (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 ha).2).le, hvq _ a1 a2⟩
      have m2 : N.mkQ v ∈ F75.coneOf (fun a => N.mkQ (r a)) (σ₂ \ γ) := ⟨C σ₂, fun a ha => (b3 a (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 ha).2).le, hvq _ b1 b2⟩
      have m3 : N.mkQ v ∈ F75.coneOf (fun a => N.mkQ (r a)) ((σ₁ \ γ) ∩ (σ₂ \ γ)) := by
        have := hL.2.2.2.1 _ (hsd σ₁ a1 a2) _ (hsd σ₂ b1 b2)
        exact (show F75.coneOf (fun a => N.mkQ (r a)) (σ₁ \ γ) ∩ F75.coneOf (fun a => N.mkQ (r a)) (σ₂ \ γ) = F75.coneOf (fun a => N.mkQ (r a)) ((σ₁ \ γ) ∩ (σ₂ \ γ)) from this) ▸ ⟨m1, m2⟩
      obtain ⟨l', -, hl'⟩ := m3
      by_contra hn
      have e : ∑ a ∈ σ₁ \ γ, C σ₁ a • N.mkQ (r a) = ∑ a ∈ σ₁ \ γ, (if a ∈ (σ₁ \ γ) ∩ (σ₂ \ γ) then l' a else 0) • N.mkQ (r a) := by
        rw [← hvq σ₁ a1 a2, hl', ← Finset.sum_subset (Finset.inter_subset_left (s₁ := σ₁ \ γ) (s₂ := σ₂ \ γ)) fun a _ hn => by rw [if_neg hn, zero_smul]]
        exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]
      have h4 := li_eq (hind _ (hsd σ₁ a1 a2)) e a (Finset.mem_sdiff.2 ⟨ha, hag⟩)
      rw [if_neg fun h => hn (Finset.mem_sdiff.1 (Finset.mem_inter.1 h).2).1] at h4
      exact absurd h4 (a3 a ha hag).ne'
    intro σ' h'
    have hh : σ ∈ tops (Module.finrank ℝ U) Φ ∧ γ ⊆ σ ∧ ∀ a ∈ σ, a ∉ γ → 0 < C σ a := by
      refine ⟨hσ, hγσ, fun a ha hna => ?_⟩
      have ha' : a ∈ σ \ γ := Finset.mem_sdiff.2 ⟨ha, hna⟩
      have e : ∑ a ∈ σ \ γ, C σ a • N.mkQ (r a) = ∑ a ∈ σ \ γ, (if a ∈ c then l a else 0) • N.mkQ (r a) := by
        rw [← hvq σ hσ hγσ, hle, ← Finset.sum_subset hcσ fun a _ hn => by rw [if_neg hn, zero_smul]]
        exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]
      have h4 := li_eq (hind _ (hsd σ hσ hγσ)) e a ha'
      refine lt_of_le_of_ne ?_ (hg σ hσ a ha).symm
      rw [h4]; split_ifs with h; exacts [hl a h, le_rfl]
    exact Finset.Subset.antisymm (hsub _ _ h' hh) (hsub _ _ hh h')

include hF hp in
/-- the sum over all cones, by the partition of `interval` -/
theorem sum_cones {R : Type} [CommRing R] (x : R) {v : U} {C : Finset ι → ι → ℝ} (hC : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, v = ∑ a ∈ σ, C σ a • r a)
    (hg : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, ∀ a ∈ σ, C σ a ≠ 0) :
    ∑ γ ∈ Φ, x ^ (Module.finrank ℝ U - γ.card) = ∑ σ ∈ tops (Module.finrank ℝ U) Φ, (x + 1) ^ (σ.filter fun a => 0 < C σ a).card := by
  classical
  have h1 : ∑ γ ∈ Φ, x ^ (Module.finrank ℝ U - γ.card) = ∑ γ ∈ Φ, ∑ σ ∈ tops (Module.finrank ℝ U) Φ, if γ ⊆ σ ∧ ∀ a ∈ σ, a ∉ γ → 0 < C σ a then x ^ (Module.finrank ℝ U - γ.card) else 0 := by
    refine Finset.sum_congr rfl fun γ hγ => ?_
    obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := interval hF hp hC hg hγ
    rw [Finset.sum_eq_single σ]
    · rw [if_pos h2]
    · intro σ' hσ' hne; exact if_neg fun h => hne (h3 σ' ⟨hσ', h⟩)
    · exact fun h => absurd h1 h
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hσ
  rw [← Finset.sum_filter, ← Finset.sum_pow_mul_eq_add_pow]
  refine Finset.sum_bij' (fun γ _ => σ \ γ) (fun τ _ => σ \ τ) ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hγ
    refine Finset.mem_powerset.2 fun a ha => ?_
    obtain ⟨h6, h7⟩ := Finset.mem_sdiff.1 ha
    exact Finset.mem_filter.2 ⟨h6, h5 a h6 h7⟩
  · intro τ hτ
    have hτ := Finset.mem_powerset.1 hτ
    refine Finset.mem_filter.2 ⟨hF.1.2 σ h2 _ Finset.sdiff_subset, Finset.sdiff_subset, fun a ha hna => ?_⟩
    have : a ∈ τ := by by_contra h; exact hna (Finset.mem_sdiff.2 ⟨ha, h⟩)
    exact (Finset.mem_filter.1 (hτ this)).2
  · intro γ hγ
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_filter.1 hγ).2.1
  · intro τ hτ
    exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.1 hτ).trans (Finset.filter_subset _ _))
  · intro γ hγ
    have h4 := (Finset.mem_filter.1 hγ).2.1
    rw [one_pow, mul_one, Finset.card_sdiff_of_subset h4, h3]

include hF hp in
/-- the coefficients: `h_i` is the number of the maximal cones with `d - i` positive coordinates -/
theorem hnum_eq {v : U} {C : Finset ι → ι → ℝ} (hC : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, v = ∑ a ∈ σ, C σ a • r a)
    (hg : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, ∀ a ∈ σ, C σ a ≠ 0) {i : ℕ} (hi : i ≤ Module.finrank ℝ U) :
    hnum (Module.finrank ℝ U) (fnum Φ) i = (((tops (Module.finrank ℝ U) Φ).filter fun σ => (σ.filter fun a => 0 < C σ a).card = Module.finrank ℝ U - i).card : ℤ) := by
  classical
  set d := Module.finrank ℝ U with hd
  have h1 := congrArg (fun p : Polynomial ℤ => p.coeff (d - i)) (sum_cones hF hp (Polynomial.X + Polynomial.C (-1) : Polynomial ℤ) hC hg)
  simp only [← Polynomial.lcoeff_apply, map_sum] at h1
  simp only [Polynomial.lcoeff_apply] at h1
  rw [show (Polynomial.X + Polynomial.C (-1) + 1 : Polynomial ℤ) = Polynomial.X by simp] at h1
  simp only [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_pow] at h1
  have hcard : ∀ γ ∈ Φ, γ.card ≤ d := fun γ hγ => by
    obtain ⟨σ, hσ, h⟩ := hp γ hγ
    exact (Finset.card_le_card h).trans (Finset.mem_filter.1 hσ).2.le
  have h2 : ∑ γ ∈ Φ, (-1 : ℤ) ^ (d - γ.card - (d - i)) * ((d - γ.card).choose (d - i) : ℤ) = hnum d (fnum Φ) i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Φ) (t := Finset.range (d + 1)) (g := Finset.card) fun γ hγ => Finset.mem_range.2 (Nat.lt_succ_of_le (hcard γ hγ))]
    unfold hnum
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi) : Finset.range (i + 1) ⊆ Finset.range (d + 1))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2], Finset.sum_const, nsmul_eq_mul]
      unfold fnum
      rw [show d - l - (d - i) = i - l by omega, ← Nat.choose_symm (show i - l ≤ d - l by omega), show d - l - (i - l) = d - i by omega]
      ring
    · intro l hl hn
      rw [Finset.mem_range] at hl hn
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [(Finset.mem_filter.1 hγ).2, Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [← h2]
  refine Eq.trans ?_ (h1.trans ?_)
  · exact Finset.sum_congr rfl fun γ _ => by push_cast; rfl
  · rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun σ _ => by simp only [eq_comm]

include hF hp in
/-- **Lemma 2 (Dehn-Sommerville) and Corollary 3** for a complete simplicial fan -/
theorem dehn_sommerville : (∀ i ≤ Module.finrank ℝ U, hnum (Module.finrank ℝ U) (fnum Φ) i = hnum (Module.finrank ℝ U) (fnum Φ) (Module.finrank ℝ U - i)) ∧
    (fnum Φ (Module.finrank ℝ U) : ℤ) = ∑ j ∈ Finset.range (Module.finrank ℝ U / 2 + 1), cnum (Module.finrank ℝ U) j * (fnum Φ j : ℤ) := by
  classical
  obtain ⟨v, hv⟩ := gen_ex hF
  obtain ⟨C, hC⟩ := crd_ex hF v
  have hg : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, ∀ a ∈ σ, C σ a ≠ 0 := fun σ hσ => hv σ hσ _ (hC σ hσ)
  have hC' : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, -v = ∑ a ∈ σ, (fun σ a => -C σ a) σ a • r a := fun σ hσ => by
    simp only [neg_smul, Finset.sum_neg_distrib]; rw [← hC σ hσ]
  have hg' : ∀ σ ∈ tops (Module.finrank ℝ U) Φ, ∀ a ∈ σ, (fun σ a => -C σ a) σ a ≠ 0 := fun σ hσ a ha => neg_ne_zero.2 (hg σ hσ a ha)
  have hs : ∀ i ≤ Module.finrank ℝ U, hnum (Module.finrank ℝ U) (fnum Φ) i = hnum (Module.finrank ℝ U) (fnum Φ) (Module.finrank ℝ U - i) := by
    intro i hi
    rw [hnum_eq hF hp hC hg hi, hnum_eq hF hp hC' hg' (Nat.sub_le _ _)]
    congr 2
    refine Finset.filter_congr fun σ hσ => ?_
    have h1 : (σ.filter fun a => 0 < C σ a).card + (σ.filter fun a => 0 < -C σ a).card = Module.finrank ℝ U := by
      rw [← (Finset.mem_filter.1 hσ).2, ← Finset.card_filter_add_card_filter_not (s := σ) (fun a => 0 < C σ a)]
      congr 2
      refine Finset.filter_congr fun a ha => ?_
      have := hg σ hσ a ha
      constructor
      · intro h; linarith
      · intro h; push_neg at h; linarith [lt_of_le_of_ne h this]
    omega
  refine ⟨hs, ?_⟩
  rw [← top_num _ _ hs]
  have h2 : ∀ i ∈ Finset.range (Module.finrank ℝ U + 1), hnum (Module.finrank ℝ U) (fnum Φ) i =
      (((tops (Module.finrank ℝ U) Φ).filter fun σ => Module.finrank ℝ U - (σ.filter fun a => 0 < C σ a).card = i).card : ℤ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hnum_eq hF hp hC hg (by omega)]
    congr 2
    refine Finset.filter_congr fun σ hσ => ?_
    have := (Finset.card_filter_le σ fun a => 0 < C σ a).trans (Finset.mem_filter.1 hσ).2.le
    omega
  rw [Finset.sum_congr rfl h2]
  rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise fun σ _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le _ _)))]
  rfl

end Fan

end SMALLROWS

namespace SMALLROWS

open F1 F16 F74 FUSSPL VIII11M

section Tr
variable {U ι κ : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder κ] [Nonempty κ]

/-- a complete simplicial fan, with other names for its rays -/
theorem fan_tr {r : ι → U} {Λ : Finset (Finset ι)} (hL : F75.IsCompleteFan (⊤ : Submodule ℝ U) r Λ) (φ : κ → ι) (r' : κ → U) (S : Set κ) (hφ : Set.InjOn φ S)
    (hr : ∀ a ∈ S, r' a = r (φ a)) (hsur : ∀ c ∈ Λ, ∀ w ∈ c, ∃ a ∈ S, φ a = w) :
    ∃ Φ : Finset (Finset κ), (∀ F : Finset κ, F ∈ Φ ↔ (F : Set κ) ⊆ S ∧ F.image φ ∈ Λ) ∧ F75.IsCompleteFan (⊤ : Submodule ℝ U) r' Φ := by
  let ψ := Function.invFunOn φ S
  have h1 : ∀ a ∈ S, ψ (φ a) = a := fun a ha => hφ (Function.invFunOn_mem ⟨a, ha, rfl⟩) ha (Function.invFunOn_eq ⟨a, ha, rfl⟩)
  have hS : ∀ c ∈ Λ, ((c.image ψ : Finset κ) : Set κ) ⊆ S := fun c hc a ha => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    exact Function.invFunOn_mem (hsur c hc w hw)
  have hi : ∀ c ∈ Λ, (c.image ψ).image φ = c := fun c hc => by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := c)]
    exact Finset.image_congr fun w hw => Function.invFunOn_eq (hsur c hc w hw)
  have hj : ∀ F : Finset κ, (F : Set κ) ⊆ S → (F.image φ).image ψ = F := fun F hF => by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := F)]
    exact Finset.image_congr fun a ha => h1 a (hF ha)
  have hΦ : ∀ F : Finset κ, F ∈ Λ.image (fun c => c.image ψ) ↔ (F : Set κ) ⊆ S ∧ F.image φ ∈ Λ := by
    intro F
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨hS c hc, by rw [hi c hc]; exact hc⟩
    · rintro ⟨h2, h3⟩; exact ⟨_, h3, hj F h2⟩
  have hc : ∀ F : Finset κ, (F : Set κ) ⊆ S → F75.coneOf r' F = F75.coneOf r (F.image φ) := by
    intro F hF
    ext u
    constructor
    · rintro ⟨l, h2, rfl⟩
      refine ⟨fun w => l (ψ w), fun w hw => ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
        dsimp only; rw [h1 a (hF ha)]; exact h2 a ha
      · rw [Finset.sum_image fun a ha b hb e => hφ (hF ha) (hF hb) e]
        exact Finset.sum_congr rfl fun a ha => by beta_reduce; rw [h1 a (hF ha), hr a (hF ha)]
    · rintro ⟨l, h2, rfl⟩
      refine ⟨fun a => l (φ a), fun a ha => h2 _ (Finset.mem_image_of_mem φ ha), ?_⟩
      rw [Finset.sum_image fun a ha b hb e => hφ (hF ha) (hF hb) e]
      exact Finset.sum_congr rfl fun a ha => by rw [hr a (hF ha)]
  refine ⟨Λ.image fun c => c.image ψ, hΦ, ⟨?_, ?_⟩, fun _ _ _ _ => trivial, ?_, ?_, ?_⟩
  · exact (hΦ ∅).2 ⟨by simp, by rw [Finset.image_empty]; exact hL.1.1⟩
  · intro F hF T hT
    obtain ⟨h2, h3⟩ := (hΦ F).1 hF
    exact (hΦ T).2 ⟨fun a ha => h2 (hT ha), hL.1.2 _ h3 _ (Finset.image_subset_image hT)⟩
  · intro F hF
    obtain ⟨h2, h3⟩ := (hΦ F).1 hF
    have h4 := hL.2.2.1 _ h3
    have h5 := h4.comp (fun a : F => (⟨φ a, Finset.mem_image_of_mem φ a.2⟩ : (F.image φ : Finset ι))) fun a b e => Subtype.ext (hφ (h2 a.2) (h2 b.2) (congrArg Subtype.val e))
    rwa [show (fun a : F => r' (a : κ)) = (fun a : (F.image φ : Finset ι) => r (a : ι)) ∘ (fun a : F => (⟨φ a, Finset.mem_image_of_mem φ a.2⟩ : (F.image φ : Finset ι))) from funext fun a => hr a (h2 a.2)]
  · intro F hF F' hF'
    obtain ⟨h2, h3⟩ := (hΦ F).1 hF
    obtain ⟨h4, h5⟩ := (hΦ F').1 hF'
    rw [hc F h2, hc F' h4, hc (F ∩ F') (fun a ha => h2 (Finset.mem_inter.1 (Finset.mem_coe.1 ha)).1), hL.2.2.2.1 _ h3 _ h5]
    congr 1
    ext w
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩
      obtain rfl := hφ (h4 hb) (h2 ha) e
      exact ⟨b, Finset.mem_inter.2 ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, (Finset.mem_inter.1 ha).1, rfl⟩, ⟨a, (Finset.mem_inter.1 ha).2, rfl⟩⟩
  · intro x _
    obtain ⟨c, h2, h3⟩ := hL.2.2.2.2 x trivial
    exact ⟨c.image ψ, (hΦ _).2 ⟨hS c h2, by rw [hi c h2]; exact h2⟩, by rw [hc _ (hS c h2), hi c h2]; exact h3⟩

end Tr

/-- the order plays no part in it. -/
@[instance_reducible] noncomputable def ordCl (B : Type) : LinearOrder (Set ((ℤ × B) × (B →₀ ℝ))) := by
  classical exact linearOrderOfSTO WellOrderingRel

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `f_(j-1)(Lk A)`: the number of the faces with `j` vertices of the link complex `Lk(A)`. -/
noncomputable def fLk (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (j : ℕ) : ℕ := {F | LkF χ st m A F ∧ F.ncard = j}.ncard

attribute [local instance] ordCl in
/-- For each facet `A`: (1) the faces of `Lk(A)` are the cones of a complete simplicial fan in the quotient of `V × V` by the span of the
vectors of `A` in the first copy; the ray of a vertex `v` is the image of its vector in the second copy; this space has dimension `n`; (2) `h_i = h_(n-i)`; (3) the number of the facets linked with `A` is
`Σ_(j ≤ n/2) c_(n,j) f_(j-1)(Lk A)`; (4) for odd `n` this number is even. -/
def LKSPH (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ A ∈ Fcs χ st m,
    (∃ Φ : Finset (Finset (Set ((ℤ × B) × (B →₀ ℝ)))), (∀ F : Finset (Set ((ℤ × B) × (B →₀ ℝ))), F ∈ Φ ↔ LkF χ st m A (F : Set (Set ((ℤ × B) × (B →₀ ℝ))))) ∧
      F75.IsCompleteFan (⊤ : Submodule ℝ (((B →₀ ℝ) × (B →₀ ℝ)) ⧸ Submodule.span ℝ (rv χ m false '' A))) (fun v => (Submodule.span ℝ (rv χ m false '' A)).mkQ (rv χ m true v)) Φ) ∧
    Module.finrank ℝ (((B →₀ ℝ) × (B →₀ ℝ)) ⧸ Submodule.span ℝ (rv χ m false '' A)) = Fintype.card B ∧
    (∀ F, LkF χ st m A F → F.Finite) ∧
    (∀ i ≤ Fintype.card B, hnum (Fintype.card B) (fLk χ st m A) i = hnum (Fintype.card B) (fLk χ st m A) (Fintype.card B - i)) ∧
    ({A' | A' ∈ Fcs χ st m ∧ Linked χ st m A A'}.ncard : ℤ) = ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), cnum (Fintype.card B) j * (fLk χ st m A j : ℤ) ∧
    (Odd (Fintype.card B) → Even {A' | A' ∈ Fcs χ st m ∧ Linked χ st m A A'}.ncard)

end Defs

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Lk
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
set_option quotPrecheck false in
local notation "RR" => fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the numbers `h_i` depend on the values `f_l`, `l ≤ i`, only -/
theorem hnum_congr {d : ℕ} {f f' : ℕ → ℕ} (h : ∀ j, f j = f' j) (i : ℕ) : hnum d f i = hnum d f' i := by
  obtain rfl : f = f' := funext h
  rfl

theorem cnum_even {n : ℕ} (h : Odd n) (j : ℕ) : Even (cnum n j) := by
  unfold cnum
  rw [if_pos (Nat.odd_iff.1 h)]
  exact even_two_mul _

attribute [local instance] ordCl in
include hM hm hst in
theorem lksph_fan {A : Set Cl} (hA : A ∈ Fcs χ st m) :
    (∃ Φ : Finset (Finset Cl), (∀ F : Finset Cl, F ∈ Φ ↔ LkF χ st m A (F : Set Cl)) ∧
      F75.IsCompleteFan (⊤ : Submodule ℝ ((V × V) ⧸ Submodule.span ℝ (rv χ m false '' A))) (fun v => (Submodule.span ℝ (rv χ m false '' A)).mkQ (rv χ m true v)) Φ) ∧
    Module.finrank ℝ ((V × V) ⧸ Submodule.span ℝ (rv χ m false '' A)) = Fintype.card B := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hω : IsFundamentalWeights M (VIII11J.om M) := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm1
  obtain ⟨hcert⟩ := FUSSFAN.cert cs χ hM hV hm
  have hF : F75.IsCompleteFan ⊤ RR (FUSSFAN.Xi cs χ m vt) :=
    F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hcert

  obtain ⟨A0, hA0, kA⟩ : ∃ A0, FUSSFAN.Fa cs χ m A0 ∧ VIII11C.Co cs χ (VIII11J.om M) st m vt A A0 := by
    obtain ⟨C, g, h1, rfl⟩ := hA
    rw [← VIII11J.fct_fac]
    exact VIII11C.fct_fa cs χ hM hω hst' hm hV ((VIII11J.mcl_cl hM χ hst hm1 C).2 h1) g 0
  have hu : ∀ {A1 : Set Cl} {c c' : Finset (FUSS.FussVtx B)}, VIII11C.Co cs χ (VIII11J.om M) st m vt A1 c → VIII11C.Co cs χ (VIII11J.om M) st m vt A1 c' → c = c' := fun h h' => by
    ext w; rw [h.2, h'.2]
  have hu' : ∀ {A1 A2 : Set Cl} {c : Finset (FUSS.FussVtx B)}, VIII11C.Co cs χ (VIII11J.om M) st m vt A1 c → VIII11C.Co cs χ (VIII11J.om M) st m vt A2 c → A1 ⊆ A2 := fun h h' v hv => by
    obtain ⟨v', h1, h2⟩ := (h'.2 _).1 ((h.2 _).2 ⟨v, hv, rfl⟩)
    rwa [VIII11C.Ps_inj cs χ hM hω hst' hV (h'.1 v' h1) (h.1 v hv) h2] at h1
  let Af : Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)) := A0.image (FUSSRED.Cop.mk false)
  have hAf : Af ∈ FUSSFAN.Xi cs χ m vt := (FUSSFAN.halves cs χ hM hV hm1 false A0).2 hA0.1
  obtain ⟨g1, g2⟩ := REM8.linkfan (V × V) _ RR (FUSSFAN.Xi cs χ m vt) hF Af hAf
  have hN : Submodule.span ℝ (RR '' (Af : Set (FUSSRED.Cop Bool (FUSS.FussVtx B)))) = Submodule.span ℝ (rv χ m false '' A) := by
    congr 1
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      obtain ⟨v, hv, rfl⟩ := (kA.2 x).1 hx
      exact ⟨v, hv, by rw [← VIII11J.rv_rv]; exact VIII11C.rv_Ps cs χ hM hω hst' hV (kA.1 v hv) false⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((kA.2 _).2 ⟨v, hv, rfl⟩)), by rw [← VIII11J.rv_rv]; exact (VIII11C.rv_Ps cs χ hM hω hst' hV (kA.1 v hv) false).symm⟩
  rw [hN] at g1 g2
  have hAc : Af.card = Fintype.card B := by
    rw [← hA0.2]; exact Finset.card_image_of_injective _ fun a b h => (FUSSRED.Cop.mk.inj h).2
  refine ⟨?_, ?_⟩
  swap
  · have h3 : Module.finrank ℝ (V × V) = 2 * Fintype.card B := by rw [Module.finrank_prod, Module.finrank_finsupp_self, two_mul]
    rw [h3, hAc] at g1; omega
  -- the faces of the link of `A × {1}` are the faces of `Lk(A)` in the second copy
  have hlk : ∀ c, c ∈ link (FUSSFAN.Xi cs χ m vt) Af ↔ ∃ A' A1, A' ∈ Fcs χ st m ∧ Linked χ st m A A' ∧ VIII11C.Co cs χ (VIII11J.om M) st m vt A' A1 ∧ c ⊆ A1.image (FUSSRED.Cop.mk true) := by
    intro c
    unfold link
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      obtain ⟨A1, A1', hP, h3⟩ := (FUSSFAN.mem_Xi cs χ).1 h2
      have h4 : A0 ⊆ A1 := fun v hv => by
        rcases FUSSFAN.mem_cc.1 (h3 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))) with h | h
        · exact h.2
        · exact absurd h.1 (by simp)
      obtain rfl := Finset.eq_of_subset_of_card_le h4 (by rw [hA0.2, hP.1.2])
      obtain ⟨C, D, E, E', k1, k2, k3⟩ := VIII11C.pr_lkp cs χ hM hω hst' hm hV hP
      obtain ⟨k4, k5, k6⟩ := (VIII11J.lkp_iff hM χ hst hm1 E E').1 ⟨C, D, k1⟩
      obtain rfl : E = A := Set.Subset.antisymm (hu' k2 kA) (hu' kA k2)
      refine ⟨E', A1', k5, k6, k3, fun w hw => ?_⟩
      rcases FUSSFAN.mem_cc.1 (h3 (Finset.mem_union_left _ hw)) with h | h
      · refine absurd ?_ (Finset.disjoint_left.1 h1 hw)
        exact Finset.mem_image.2 ⟨w.vx, h.2, by rw [← h.1]⟩
      · exact Finset.mem_image.2 ⟨w.vx, h.2, by rw [← h.1]⟩
    · rintro ⟨A', A1, h1, h2, h3, h4⟩
      obtain ⟨C, D, k1⟩ := (VIII11J.lkp_iff hM χ hst hm1 A A').2 ⟨hA, h1, h2⟩
      obtain ⟨E, E', hP, k2, k3⟩ := VIII11C.lkp_pr cs χ hM hω hst' hm hV k1
      obtain rfl := hu k2 kA
      obtain rfl := hu k3 h3
      have h5 : c ∪ Af ∈ FUSSFAN.Xi cs χ m vt := (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, hP, Finset.union_subset (h4.trans Finset.subset_union_right) Finset.subset_union_left⟩
      refine ⟨hF.1.2 _ h5 _ Finset.subset_union_left, Finset.disjoint_left.2 fun w hw hw' => ?_, h5⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (h4 hw)
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hw'
      exact absurd (FUSSRED.Cop.mk.inj hy).1 (by simp)
  have : Nonempty Cl := ⟨∅⟩
  have hφ : Set.InjOn (fun v : Cl => FUSSRED.Cop.mk true (VIII11C.Ps cs χ vt v)) {v | VIII11C.IsV cs χ (VIII11J.om M) st m v} := fun v hv v' hv' e =>
    VIII11C.Ps_inj cs χ hM hω hst' hV hv hv' (FUSSRED.Cop.mk.inj e).2
  obtain ⟨Φ, h1, h2⟩ := fan_tr g2 (fun v : Cl => FUSSRED.Cop.mk true (VIII11C.Ps cs χ vt v)) (fun v => (Submodule.span ℝ (rv χ m false '' A)).mkQ (rv χ m true v))
    {v | VIII11C.IsV cs χ (VIII11J.om M) st m v} hφ (fun v hv => by
      dsimp only
      rw [← VIII11J.rv_rv, VIII11C.rv_Ps cs χ hM hω hst' hV hv true]) (fun c hc w hw => by
      obtain ⟨A', A1, -, -, k1, k2⟩ := (hlk c).1 hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (k2 hw)
      obtain ⟨v, hv, rfl⟩ := (k1.2 x).1 hx
      exact ⟨v, k1.1 v hv, rfl⟩)
  refine ⟨Φ, fun F => ?_, h2⟩
  rw [h1, hlk]
  constructor
  · rintro ⟨h3, A', A1, k1, k2, k3, k4⟩
    refine ⟨A', k1, k2, fun v hv => ?_⟩
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (k4 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hv)))
    obtain ⟨v', hv', rfl⟩ := (k3.2 x).1 hx
    rwa [VIII11C.Ps_inj cs χ hM hω hst' hV (k3.1 v' hv') (h3 hv) (FUSSRED.Cop.mk.inj e).2] at hv'
  · rintro ⟨A', k1, k2, k3⟩
    obtain ⟨C, D, k4⟩ := (VIII11J.lkp_iff hM χ hst hm1 A A').2 ⟨hA, k1, k2⟩
    obtain ⟨E, E', hP, k5, k6⟩ := VIII11C.lkp_pr cs χ hM hω hst' hm hV k4
    refine ⟨fun v hv => k6.1 v (k3 hv), A', E', k1, k2, k6, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_image_of_mem _ ((k6.2 _).2 ⟨v, k3 (Finset.mem_coe.2 hv), rfl⟩)

include hM hm hst in
/-- each facet has `n` vertices -/
theorem fcs_card {A : Set Cl} (hA : A ∈ Fcs χ st m) : A.ncard = Fintype.card B := by
  have hm1 : 1 ≤ m := by omega
  have hω : IsFundamentalWeights M (VIII11J.om M) := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm1
  obtain ⟨C, g, h1, rfl⟩ := hA
  rw [← VIII11J.fct_fac]
  obtain ⟨A0, hA0, kA⟩ := VIII11C.fct_fa cs χ hM hω hst' hm hV ((VIII11J.mcl_cl hM χ hst hm1 C).2 h1) g 0
  rw [← hA0.2, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun v _ => VIII11C.Ps cs χ vt v) (fun v hv => (kA.2 _).2 ⟨v, hv, rfl⟩) (fun v v' hv hv' e => VIII11C.Ps_inj cs χ hM hω hst' hV (kA.1 v hv) (kA.1 v' hv') e) fun w hw => ?_
  obtain ⟨v, h1, h2⟩ := (kA.2 w).1 hw
  exact ⟨v, h1, h2⟩

include hM hm hst in
/-- the facets linked with `A` are the faces of `Lk(A)` with `n` vertices -/
theorem lk_top {A : Set Cl} : {A' | A' ∈ Fcs χ st m ∧ Linked χ st m A A'} = {F | LkF χ st m A F ∧ F.ncard = Fintype.card B} := by
  ext F; constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨F, h1, h2, le_rfl⟩, fcs_card hM χ hm hst h1⟩
  · rintro ⟨⟨A', h1, h2, h3⟩, h4⟩
    obtain rfl := Set.eq_of_subset_of_ncard_le h3 (by rw [h4, fcs_card hM χ hm hst h1]) (fcs_fin hM χ (by omega) hst h1)
    exact ⟨h1, h2⟩

attribute [local instance] ordCl in
include hM hm hst in
theorem lksph : LKSPH χ st m := by
  intro A hA
  obtain ⟨⟨Φ, h1, h2⟩, h3⟩ := lksph_fan hM χ hm hst hA
  have hfin : ∀ F, LkF χ st m A F → F.Finite := fun F ⟨A', k1, k2, k3⟩ => (fcs_fin hM χ (by omega) hst k1).subset k3
  have hf : ∀ j, fnum Φ j = fLk χ st m A j := by
    intro j
    unfold fnum fLk
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective]
    congr 1
    ext F; constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
      exact ⟨(h1 c).1 k1, by rw [Set.ncard_coe_finset]; exact k2⟩
    · rintro ⟨k1, k2⟩
      have e : ((hfin F k1).toFinset : Set Cl) = F := (hfin F k1).coe_toFinset
      refine ⟨(hfin F k1).toFinset, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(h1 _).2 (by rw [e]; exact k1), ?_⟩), e⟩
      rw [← Set.ncard_coe_finset, e]; exact k2
  have hp : ∀ c ∈ Φ, ∃ σ ∈ tops (Module.finrank ℝ ((V × V) ⧸ Submodule.span ℝ (rv χ m false '' A))) Φ, c ⊆ σ := by
    intro c hc
    obtain ⟨A', k1, k2, k3⟩ := (h1 c).1 hc
    have k4 := fcs_fin hM χ (by omega) hst k1
    have e : (k4.toFinset : Set Cl) = A' := k4.coe_toFinset
    refine ⟨k4.toFinset, Finset.mem_filter.2 ⟨(h1 _).2 (by rw [e]; exact ⟨A', k1, k2, le_rfl⟩), ?_⟩, fun v hv => k4.mem_toFinset.2 (k3 hv)⟩
    rw [← Set.ncard_coe_finset, e, h3]; exact fcs_card hM χ hm hst k1
  obtain ⟨h4, h5⟩ := dehn_sommerville h2 hp
  rw [h3] at h4 h5
  have h6 : ({A' | A' ∈ Fcs χ st m ∧ Linked χ st m A A'}.ncard : ℤ) = ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), cnum (Fintype.card B) j * (fLk χ st m A j : ℤ) := by
    rw [lk_top hM χ hm hst]
    change ((fLk χ st m A (Fintype.card B) : ℕ) : ℤ) = _
    rw [← hf, h5]
    exact Finset.sum_congr rfl fun j _ => by rw [hf]
  refine ⟨⟨Φ, h1, h2⟩, h3, hfin, fun i hi => ?_, h6, fun ho => ?_⟩
  · rw [← hnum_congr hf, ← hnum_congr hf]; exact h4 i hi
  · rw [← Int.even_coe_nat, h6]
    exact Finset.even_sum _ fun j _ => (cnum_even ho j).mul_right _

end Lk

end SMALLROWS

/-! ## Part 5: the number of linked pairs -/
namespace SMALLROWS

open F1 F16 F74 FUSSPL VIII11M

section Cnt

theorem ncard_fib {α β : Type} {S : Set α} (hS : S.Finite) {T : α → Set β} (hT : ∀ a ∈ S, (T a).Finite) :
    {p : α × β | p.1 ∈ S ∧ p.2 ∈ T p.1}.ncard = ∑ a ∈ hS.toFinset, (T a).ncard := by
  classical
  let t : α → Finset β := fun a => if h : (T a).Finite then h.toFinset else ∅
  have ht : ∀ a ∈ S, ((t a : Finset β) : Set β) = T a := fun a ha => by
    have : t a = (hT a ha).toFinset := dif_pos (hT a ha)
    rw [this]; exact (hT a ha).coe_toFinset
  have h1 : ∑ a ∈ hS.toFinset, (T a).ncard = (hS.toFinset.sigma t).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun a ha => by rw [← ht a (hS.mem_toFinset.1 ha), Set.ncard_coe_finset]
  rw [h1, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ => (⟨p.1, p.2⟩ : Σ _ : α, β)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨h2, h3⟩
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hS.mem_toFinset.2 h2, ?_⟩)
    rw [← Finset.mem_coe, ht a h2]; exact h3
  · rintro ⟨a, b⟩ ⟨a', b'⟩ - - e
    obtain ⟨rfl, h⟩ := Sigma.mk.inj e
    obtain rfl := eq_of_heq h
    rfl
  · rintro ⟨a, b⟩ h
    obtain ⟨h2, h3⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 h)
    have h2 := hS.mem_toFinset.1 h2
    refine ⟨(a, b), ⟨h2, ?_⟩, rfl⟩
    change b ∈ T a
    rw [← ht a h2]; exact h3

end Cnt

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `N(W,m)`: the number of the linked pairs of facets of `CPF^(m)(W)`. -/
noncomputable def NW (χ : Bicolouring cs) (st : B → B) (m : ℕ) : ℕ :=
  {p : Set (Set ((ℤ × B) × (B →₀ ℝ))) × Set (Set ((ℤ × B) × (B →₀ ℝ))) | p.1 ∈ Fcs χ st m ∧ p.2 ∈ Fcs χ st m ∧ Linked χ st m p.1 p.2}.ncard

/-- `F_j(W,m)`: the number of the pairs `(C, F)`, `C` an `m`-cluster, `F` a face of `Lk([C,1])` with `j` vertices. -/
noncomputable def FW (χ : Bicolouring cs) (st : B → B) (m j : ℕ) : ℕ :=
  {p : Set (ℤ × B) × Set (Set ((ℤ × B) × (B →₀ ℝ))) | IsCl χ st m p.1 ∧ LkF χ st m (fac χ st m p.1 1 0) p.2 ∧ p.2.ncard = j}.ncard

/-- `N(W,m) = #W Σ_(j ≤ n/2) c_(n,j) F_j(W,m)`; for odd `n` the number `N(W,m)/#W` is even. -/
def TOTAL (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  (NW χ st m : ℤ) = (Nat.card W : ℤ) * ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), cnum (Fintype.card B) j * (FW χ st m j : ℤ) ∧
    (Odd (Fintype.card B) → ∃ P : ℕ, Even P ∧ NW χ st m = Nat.card W * P)

/-- the point map `[x; y] ↦ [x; g y]` -/
noncomputable def Pg (cs : CoxeterSystem M W) (g : W) (v : Set ((ℤ × B) × (B →₀ ℝ))) : Set ((ℤ × B) × (B →₀ ℝ)) :=
  (fun p : (ℤ × B) × (B →₀ ℝ) => (p.1, F16.CoxeterSystem.geometricRepresentation cs g p.2)) '' v

end Defs

section Gl
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem Pg_cl (g : W) (x : ℤ × B) (y : V) : Pg cs g (cl χ st m x y) = cl χ st m x (ρ cs g y) := by
  have h : ∀ (k : ℤ) (y : V), ρ cs g (sgv k y) = sgv k (ρ cs g y) := fun k y => by
    unfold sgv; split_ifs <;> simp
  ext p
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by dsimp only; rw [h]⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, by dsimp only; rw [h]⟩

theorem Pg_mul (g g' : W) (v : Cl) : Pg cs g (Pg cs g' v) = Pg cs (g * g') v := by
  unfold Pg
  rw [Set.image_image]
  refine Set.image_congr fun p _ => ?_
  dsimp only; rw [rho_mul]

theorem Pg_one (v : Cl) : Pg cs 1 v = v := by
  unfold Pg
  simp

theorem Pg_inj (g : W) : Function.Injective (Pg cs g) := Function.LeftInverse.injective (g := Pg cs g⁻¹) fun v => by rw [Pg_mul, inv_mul_cancel, Pg_one]

theorem Pg_fac (g g' : W) (C : Set (ℤ × B)) (s : ℤ) : Pg cs g '' fac χ st m C g' s = fac χ st m C (g * g') s := by
  ext v; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by rw [Pg_cl, rho_mul]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, by rw [Pg_cl, rho_mul]⟩

theorem Pg_fcs (g : W) {A : Set Cl} (hA : A ∈ Fcs χ st m) : Pg cs g '' A ∈ Fcs χ st m := by
  obtain ⟨C, g', hC, rfl⟩ := hA
  exact ⟨C, g * g', hC, Pg_fac χ g g' C 0⟩

theorem Pg_lk (g : W) {A A' : Set Cl} (h : Linked χ st m A A') : Linked χ st m (Pg cs g '' A) (Pg cs g '' A') := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
  obtain ⟨x, x', w, h1, h2, h3, h4, rfl, rfl, h5⟩ := h v hv v' hv'
  exact ⟨x, x', g * w, h1, h2, h3, h4, by rw [Pg_cl, rho_mul], by rw [Pg_cl, rho_mul], h5⟩

theorem Pg_back (g : W) (A : Set Cl) : Pg cs g '' (Pg cs g⁻¹ '' A) = A := by
  rw [Set.image_image]
  conv_rhs => rw [← Set.image_id A]
  exact Set.image_congr fun v _ => by rw [Pg_mul, mul_inv_cancel, Pg_one]; rfl

include hM hst in
theorem cl_fin : {C : Set (ℤ × B) | IsCl χ st m C}.Finite := by
  classical
  refine Set.Finite.of_finite_image (f := fun C => Wn χ m C 0) (((Finset.Icc (0 : ℤ) (LL - 1)) ×ˢ (Finset.univ : Finset B)).powerset.finite_toSet.subset ?_) ?_
  · rintro _ ⟨C, -, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => ?_)
    have := (mem_Wn χ).1 hx
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨this.2.1, by omega⟩, Finset.mem_univ _⟩
  · intro C hC C' hC' e
    have h1 := orb_Wn (m := m) hM χ hst hC.1 0
    have h2 := orb_Wn (m := m) hM χ hst hC'.1 0
    dsimp only at e
    rw [← h1, ← h2, e]

include hM hst in
theorem fcs_finite : (Fcs χ st m).Finite := by
  refine (((cl_fin (m := m) hM χ hst).prod (Set.finite_univ (α := W))).image fun p => fac χ st m p.1 p.2 0).subset ?_
  rintro A ⟨C, g, hC, rfl⟩
  exact ⟨(C, g), ⟨hC, trivial⟩, rfl⟩

include hM hm hst in
theorem lkf_finite (A : Set Cl) (j : ℕ) : {F | LkF χ st m A F ∧ F.ncard = j}.Finite := by
  refine ((fcs_finite (m := m) hM χ hst).biUnion fun A' h => (fcs_fin hM χ hm hst h).finite_subsets).subset ?_
  rintro F ⟨⟨A', h1, -, h2⟩, -⟩
  exact Set.mem_biUnion h1 h2

include hM hm hst in
/-- the pair `(C, g)` is determined by the facet `[C, g]` -/
theorem fac_inj {C C' : Set (ℤ × B)} (hC : IsCl χ st m C) (hC' : IsCl χ st m C') {g g' : W} (h : fac χ st m C g 0 = fac χ st m C' g' 0) : C = C' ∧ g = g' := by
  obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst hC g 0
  obtain ⟨y', f', h1', h2'⟩ := fct_ex hM χ hm hst hC' g' 0
  rw [← h] at h1'
  obtain ⟨h3, -, h4⟩ := fct_uniq hM χ hm hst h1 h1'
  refine ⟨h3, ?_⟩
  have := congrFun h4 0
  rw [h2, h2'] at this
  exact this

include hM hm hst in
/-- `N(W,m)` is `#W` times the number of the pairs `(C, A')`, `A'` linked with `[C,1]` -/
theorem NW_eq : NW χ st m = Nat.card W * ∑ C ∈ (cl_fin (m := m) hM χ hst).toFinset, {A' | A' ∈ Fcs χ st m ∧ Linked χ st m (fac χ st m C 1 0) A'}.ncard := by
  classical
  have hS := (Set.finite_univ (α := W)).prod (cl_fin (m := m) hM χ hst)
  have hT : ∀ p ∈ (Set.univ : Set W) ×ˢ {C : Set (ℤ × B) | IsCl χ st m C}, {A' | A' ∈ Fcs χ st m ∧ Linked χ st m (fac χ st m p.2 1 0) A'}.Finite := fun p _ =>
    (fcs_finite (m := m) hM χ hst).subset fun A h => h.1
  have h1 := ncard_fib hS hT
  have h2 : NW χ st m = {p : (W × Set (ℤ × B)) × Set Cl | p.1 ∈ (Set.univ : Set W) ×ˢ {C : Set (ℤ × B) | IsCl χ st m C} ∧ p.2 ∈ {A' | A' ∈ Fcs χ st m ∧ Linked χ st m (fac χ st m p.1.2 1 0) A'}}.ncard := by
    unfold NW
    symm
    refine Set.ncard_congr (fun p _ => (fac χ st m p.1.2 p.1.1 0, Pg cs p.1.1 '' p.2)) ?_ ?_ ?_
    · rintro ⟨⟨g, C⟩, A'⟩ ⟨⟨-, hC⟩, h3, h4⟩
      refine ⟨⟨C, g, hC, rfl⟩, Pg_fcs χ g h3, ?_⟩
      have := Pg_lk χ g h4
      rwa [Pg_fac, mul_one] at this
    · rintro ⟨⟨g, C⟩, A'⟩ ⟨⟨g', C'⟩, A''⟩ ⟨⟨-, hC⟩, -⟩ ⟨⟨-, hC'⟩, -⟩ e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      dsimp only at e1 e2
      obtain ⟨rfl, rfl⟩ := fac_inj hM χ hm hst hC hC' e1
      obtain rfl := (Pg_inj g).image_injective e2
      rfl
    · rintro ⟨A, A'⟩ ⟨⟨C, g, hC, h3⟩, h4, h5⟩
      dsimp only at h3 h4 h5
      subst h3
      refine ⟨((g, C), Pg cs g⁻¹ '' A'), ⟨⟨trivial, hC⟩, Pg_fcs χ _ h4, ?_⟩, ?_⟩
      · have := Pg_lk χ g⁻¹ h5
        rwa [Pg_fac, inv_mul_cancel] at this
      · exact Prod.ext rfl (Pg_back g A')
  rw [h2, h1]
  cases nonempty_fintype W
  have h3 : hS.toFinset = (Finset.univ : Finset W) ×ˢ (cl_fin (m := m) hM χ hst).toFinset := by
    ext p; simp
  rw [h3, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

include hM hm hst in
theorem FW_eq (j : ℕ) : FW χ st m j = ∑ C ∈ (cl_fin (m := m) hM χ hst).toFinset, fLk χ st m (fac χ st m C 1 0) j :=
  ncard_fib (cl_fin (m := m) hM χ hst) (T := fun C => {F | LkF χ st m (fac χ st m C 1 0) F ∧ F.ncard = j}) fun C _ => lkf_finite hM χ hm hst _ j

end Gl

section Tot
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm hst in
theorem total : TOTAL χ st m := by
  have hm1 : 1 ≤ m := by omega
  have hC : ∀ C ∈ (cl_fin (m := m) hM χ hst).toFinset, fac χ st m C 1 0 ∈ Fcs χ st m := fun C h => fac_mem hM χ hm1 hst ((cl_fin (m := m) hM χ hst).mem_toFinset.1 h) 1 0
  refine ⟨?_, fun ho => ⟨_, ?_, NW_eq hM χ hm1 hst⟩⟩
  · rw [NW_eq hM χ hm1 hst, Nat.cast_mul]
    congr 1
    rw [Nat.cast_sum, Finset.sum_congr rfl fun C h => (lksph hM χ hm hst _ (hC C h)).2.2.2.2.1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FW_eq hM χ hm1 hst, Nat.cast_sum, Finset.mul_sum]
  · exact Finset.even_sum _ fun C h => (lksph hM χ hm hst _ (hC C h)).2.2.2.2.2 ho

/-- if each `F_j(W,m)`, `j ≤ n/2`, is a polynomial in `m` from the level `max(2, n/2)` on, and `N(W,m)/#W` is a polynomial `R(m)` from some level on, then `N(W,m) = #W R(m)` from the level
`max(2, n/2)` on. the second one is asked only for large `m`. -/
def MIDEXT (χ : Bicolouring cs) (st : B → B) : Prop :=
  ∀ (Φ : ℕ → Polynomial ℚ) (R : Polynomial ℚ) (m₁ : ℕ),
    (∀ j ≤ Fintype.card B / 2, ∀ m, max 2 (Fintype.card B / 2) ≤ m → (FW χ st m j : ℚ) = (Φ j).eval (m : ℚ)) →
    (∀ m, m₁ ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * R.eval (m : ℚ)) →
    ∀ m, max 2 (Fintype.card B / 2) ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * R.eval (m : ℚ)

include hM hst in
theorem midext : MIDEXT χ st := by
  intro Φ R m₁ hΦ hR
  let P : Polynomial ℚ := ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), Polynomial.C (cnum (Fintype.card B) j : ℚ) * Φ j
  have hP : ∀ m, max 2 (Fintype.card B / 2) ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * P.eval (m : ℚ) := by
    intro m hm
    have h1 := congrArg (fun z : ℤ => (z : ℚ)) (total hM χ (le_trans (le_max_left _ _) hm) hst).1
    push_cast at h1
    rw [h1, show P.eval (m : ℚ) = ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), (Polynomial.C (cnum (Fintype.card B) j : ℚ) * Φ j).eval (m : ℚ) from map_sum (Polynomial.evalRingHom (m : ℚ)) _ _]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hΦ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) m hm]
  have hW : (Nat.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hPR : P = R := by
    refine Polynomial.eq_of_infinite_eval_eq P R (Set.Infinite.mono (s := (fun m : ℕ => (m : ℚ)) '' Set.Ici (max m₁ (max 2 (Fintype.card B / 2)))) ?_ ?_)
    · rintro _ ⟨m, hm, rfl⟩
      have hm : max m₁ (max 2 (Fintype.card B / 2)) ≤ m := hm
      exact mul_left_cancel₀ hW ((hP m ((le_max_right _ _).trans hm)).symm.trans (hR m ((le_max_left _ _).trans hm)))
    · exact (Set.Ici_infinite _).image Nat.cast_injective.injOn
  intro m hm
  rw [hP m hm, hPR]

end Tot

end SMALLROWS

/-! ## Part 6: the insertion recursion -/
namespace SMALLROWS
namespace INS

/-! ### the insertion recursion for sets of places -/

section Poly

/-- `f` agrees with one polynomial from `m₀` on -/
def PF (f : ℕ → ℚ) (m₀ : ℕ) : Prop := ∃ P : Polynomial ℚ, ∀ m, m₀ ≤ m → f m = P.eval (m : ℚ)

theorem anti (P : Polynomial ℚ) : ∃ Q : Polynomial ℚ, ∀ x : ℚ, Q.eval (x + 1) - Q.eval x = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P', h1⟩ := hp
    obtain ⟨Q', h2⟩ := hq
    exact ⟨P' + Q', fun x => by rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add, ← h1, ← h2]; ring⟩
  | monomial n a =>
    refine ⟨Polynomial.C (a / (n + 1)) * Polynomial.bernoulli (n + 1), fun x => ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_monomial]
    rw [add_comm x 1, Polynomial.bernoulli_eval_one_add]
    have : (n : ℚ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

theorem pf_step {f g : ℕ → ℚ} {m₀ : ℕ} (h : ∀ m, f (m + 1) = f m + g (m + 1)) (hg : PF g (m₀ + 1)) : PF f m₀ := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := anti (P.comp (Polynomial.X + 1))
  refine ⟨Q + Polynomial.C (f m₀ - Q.eval (m₀ : ℚ)), fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [h, ih, hP (m + 1) (by omega)]
    have h1 := hQ (m : ℚ)
    rw [Polynomial.eval_comp] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at h1 ⊢
    push_cast
    linarith

theorem PF.add {f g : ℕ → ℚ} {m₀ : ℕ} (hf : PF f m₀) (hg : PF g m₀) : PF (fun m => f m + g m) m₀ := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun m hm => by dsimp only; rw [Polynomial.eval_add, hP m hm, hQ m hm]⟩

theorem PF.mul {f g : ℕ → ℚ} {m₀ : ℕ} (hf : PF f m₀) (hg : PF g m₀) : PF (fun m => f m * g m) m₀ := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun m hm => by dsimp only; rw [Polynomial.eval_mul, hP m hm, hQ m hm]⟩

theorem PF.const (c : ℚ) (m₀ : ℕ) : PF (fun _ => c) m₀ := ⟨Polynomial.C c, fun m _ => by simp⟩

theorem PF.sum {ι : Type} {s : Finset ι} {f : ι → ℕ → ℚ} {m₀ : ℕ} (h : ∀ i ∈ s, PF (f i) m₀) : PF (fun m => ∑ i ∈ s, f i m) m₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PF.const 0 m₀
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨P, hP⟩ := h1
    exact ⟨P, fun m hm => by dsimp only; rw [Finset.sum_insert ha]; exact hP m hm⟩

end Poly

variable {P : Type} [DecidableEq P]

/-- the data: times, the shift by `h`, the relation `E(x,y) = 0`, the places -/
structure Dt (t : P → ℤ) (up dn : P → P) (h : ℕ) (E : P → P → Prop) (Pl : P → Prop) : Prop where
  pos : 0 < h
  tup : ∀ x, t (up x) = t x + h
  ud : ∀ x, up (dn x) = x
  du : ∀ x, dn (up x) = x
  euu : ∀ x y, E (up x) (up y) ↔ E x y
  eu : ∀ x y, E x (up y) ↔ E x y
  pup : ∀ x, Pl (up x) ↔ Pl x
  fin : ∀ a b : ℤ, {x | a ≤ t x ∧ t x ≤ b}.Finite

section Defs
variable (t : P → ℤ) (up dn : P → P) (h : ℕ) (E : P → P → Prop) (Pl : P → Prop)

/-- the times of the letters -/
def Tm (c : Finset P × Finset P) : Finset ℤ := (c.1 ∪ c.2).image t

def c1 (Z : Finset P) : Prop := ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → t x ≤ t y → E x y

def c2 (c : Finset P × Finset P) : Prop := ∀ a ∈ c.1, ∀ b ∈ c.2, ((h : ℤ) + 1 ≤ t b - t a → E a b) ∧ (t b < t a → E b a)

/-- the pair of sets is cut at `u` -/
def wc (c : Finset P × Finset P) (u : ℤ) : Prop := ∀ a ∈ c.1, ∀ b ∈ c.2, t a < u → u ≤ t b → E a b

/-- the pairs of sets with first time `s` -/
def OK (s : ℤ) (n j : ℕ) (c : Finset P × Finset P) : Prop :=
  (∀ x ∈ c.1 ∪ c.2, Pl x ∧ s ≤ t x) ∧ c1 t E c.1 ∧ c1 t E c.2 ∧ c2 t h E c ∧ c.1.card = n ∧ c.2.card = j ∧ s ∈ Tm t c

open Classical in
/-- the times of letters after `s` at which the pair is cut -/
noncomputable def Ic (s : ℤ) (c : Finset P × Finset P) : Finset ℤ := (Tm t c).filter fun u => s < u ∧ wc t E c u

/-- the gap before `u` has a length at most `h` -/
def sho (c : Finset P × Finset P) (u : ℤ) : Prop := ∃ u' ∈ Tm t c, u' < u ∧ u - h ≤ u'

/-- the pairs with `k` cut gaps after `s`, the first `i` of them short, all times at most `N` -/
def SS (s : ℤ) (n j k i : ℕ) (N : ℤ) : Set (Finset P × Finset P) :=
  {c | OK t h E Pl s n j c ∧ (∀ x ∈ c.1 ∪ c.2, t x ≤ N) ∧ (Ic t E s c).card = k ∧ ∀ u ∈ Ic t E s c, ((Ic t E s c).filter (· < u)).card < i → sho t h c u}

/-- move the letters with time at least `u` by `h` -/
def mv (u : ℤ) (x : P) : P := if u ≤ t x then up x else x

def mt (u v : ℤ) : ℤ := if u ≤ v then v + h else v

def sft (u : ℤ) (c : Finset P × Finset P) : Finset P × Finset P := (c.1.image (mv t up u), c.2.image (mv t up u))

end Defs

section Main
variable {t : P → ℤ} {up dn : P → P} {h : ℕ} {E : P → P → Prop} {Pl : P → Prop} (H : Dt t up dn h E Pl)

local notation "mm" => mv t up
local notation "TT" => Tm t
local notation "II" => Ic t E

theorem mt_mono (u : ℤ) {a b : ℤ} : mt h u a < mt h u b ↔ a < b := by
  unfold mt; split_ifs <;> omega

theorem mt_inj (u : ℤ) : Function.Injective (mt h u) := fun a b e => by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact absurd e ((mt_mono u).2 h1).ne
  · exact absurd e ((mt_mono u).2 h1).ne'

include H in
theorem t_mv (u : ℤ) (x : P) : t (mm u x) = mt h u (t x) := by
  unfold mv mt; split_ifs
  · exact H.tup x
  · rfl

include H in
theorem mv_inj (u : ℤ) : Function.Injective (mm u) := fun x y e => by
  have h1 : t x = t y := mt_inj (h := h) u (by rw [← t_mv H, ← t_mv H, e])
  unfold mv at e
  rw [h1] at e
  split_ifs at e
  · rw [← H.du x, e, H.du]
  · exact e

include H in
theorem E_mv (u : ℤ) {x y : P} (hxy : t x ≤ t y) : E (mm u x) (mm u y) ↔ E x y := by
  unfold mv
  split_ifs with h1 h2 h2
  · exact H.euu x y
  · omega
  · exact H.eu x y
  · rfl

theorem un_sft (u : ℤ) (c : Finset P × Finset P) : (sft t up u c).1 ∪ (sft t up u c).2 = (c.1 ∪ c.2).image (mm u) := (Finset.image_union _ _).symm

include H in
theorem Tm_sft (u : ℤ) (c : Finset P × Finset P) : TT (sft t up u c) = (TT c).image (mt h u) := by
  unfold Tm
  rw [un_sft, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun x _ => t_mv H u x

include H in
theorem c1_sft (u : ℤ) (Z : Finset P) : c1 t E (Z.image (mm u)) ↔ c1 t E Z := by
  constructor
  · intro h1 x hx y hy hne hle
    have h2 : t (mm u x) ≤ t (mm u y) := by rw [t_mv H, t_mv H]; exact not_lt.1 fun h3 => absurd ((mt_mono u).1 h3) (not_lt.2 hle)
    exact (E_mv H u hle).1 (h1 _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy) (fun e => hne (mv_inj H u e)) h2)
  · intro h1 x hx y hy hne hle
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    rw [t_mv H, t_mv H] at hle
    have h2 : t x ≤ t y := not_lt.1 fun h3 => absurd ((mt_mono (h := h) u).2 h3) (not_lt.2 hle)
    exact (E_mv H u h2).2 (h1 x hx' y hy' (fun e => hne (by rw [e])) h2)

include H in
theorem c2_sft (u : ℤ) (c : Finset P × Finset P) : c2 t h E (sft t up u c) ↔ c2 t h E c ∧ wc t E c u := by
  have hp := H.pos
  constructor
  · intro h1
    have h2 : wc t E c u := fun a ha b hb h3 h4 => by
      refine (E_mv H u (by omega)).1 ((h1 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)).1 ?_)
      rw [t_mv H, t_mv H]; unfold mt; rw [if_pos h4, if_neg (by omega)]; omega
    refine ⟨fun a ha b hb => ⟨fun h3 => ?_, fun h3 => ?_⟩, h2⟩
    · by_cases h4 : t a < u ∧ u ≤ t b
      · exact h2 a ha b hb h4.1 h4.2
      · refine (E_mv H u (by omega)).1 ((h1 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)).1 ?_)
        rw [t_mv H, t_mv H]; unfold mt; split_ifs <;> omega
    · refine (E_mv H u h3.le).1 ((h1 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)).2 ?_)
      rw [t_mv H, t_mv H]; exact (mt_mono u).2 h3
  · rintro ⟨h1, h2⟩ a ha b hb
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    rw [t_mv H, t_mv H]
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · by_cases h4 : t a < u ∧ u ≤ t b
      · exact (E_mv H u (by omega)).2 (h2 a ha' b hb' h4.1 h4.2)
      · unfold mt at h3
        have h5 : (h : ℤ) + 1 ≤ t b - t a := by split_ifs at h3 <;> omega
        exact (E_mv H u (by omega)).2 ((h1 a ha' b hb').1 h5)
    · have h4 := (mt_mono u).1 h3
      exact (E_mv H u h4.le).2 ((h1 a ha' b hb').2 h4)

include H in
theorem wc_sft (u v : ℤ) (c : Finset P × Finset P) : wc t E (sft t up u c) (mt h u v) ↔ wc t E c v := by
  constructor
  · intro h1 a ha b hb h3 h4
    refine (E_mv H u (by omega)).1 (h1 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) ?_ ?_)
    · rw [t_mv H]; exact (mt_mono u).2 h3
    · rw [t_mv H]; exact not_lt.1 fun h5 => absurd ((mt_mono u).1 h5) (not_lt.2 h4)
  · intro h1 a ha b hb h3 h4
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    rw [t_mv H] at h3 h4
    have h5 := (mt_mono u).1 h3
    have h6 : v ≤ t b := not_lt.1 fun h5 => absurd ((mt_mono (h := h) u).2 h5) (not_lt.2 h4)
    exact (E_mv H u (by omega)).2 (h1 a ha' b hb' h5 h6)

theorem mem_Ic {s u : ℤ} {c : Finset P × Finset P} : u ∈ II s c ↔ u ∈ TT c ∧ s < u ∧ wc t E c u := by
  classical
  unfold Ic; exact Finset.mem_filter

theorem mem_Tm {u : ℤ} {c : Finset P × Finset P} : u ∈ TT c ↔ ∃ x ∈ c.1 ∪ c.2, t x = u := by unfold Tm; rw [Finset.mem_image]

include H in
theorem Ic_sft {s u : ℤ} (hu : s < u) (c : Finset P × Finset P) : II s (sft t up u c) = (II s c).image (mt h u) := by
  ext v
  rw [mem_Ic, Tm_sft H, Finset.mem_image, Finset.mem_image]
  have hs : mt h u s = s := if_neg (by omega)
  constructor
  · rintro ⟨⟨w, h1, rfl⟩, h2, h3⟩
    rw [wc_sft H] at h3
    rw [← hs, mt_mono] at h2
    exact ⟨w, mem_Ic.2 ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨w, h1, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_Ic.1 h1
    exact ⟨⟨w, h1, rfl⟩, by rw [← hs, mt_mono]; exact h2, (wc_sft H u w c).2 h3⟩

theorem rk_sft (u v : ℤ) (I : Finset ℤ) : ((I.image (mt h u)).filter (· < mt h u v)).card = (I.filter (· < v)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (mt_inj u)]
  congr 1
  exact Finset.filter_congr fun w _ => mt_mono u

include H in
theorem OK_sft {s u : ℤ} (hu : s < u) {n j : ℕ} (c : Finset P × Finset P) : OK t h E Pl s n j (sft t up u c) ↔ OK t h E Pl s n j c ∧ wc t E c u := by
  have hp := H.pos
  have h1 : (∀ x ∈ (sft t up u c).1 ∪ (sft t up u c).2, Pl x ∧ s ≤ t x) ↔ ∀ x ∈ c.1 ∪ c.2, Pl x ∧ s ≤ t x := by
    have h2 : ∀ x, (Pl (mm u x) ∧ s ≤ t (mm u x)) ↔ (Pl x ∧ s ≤ t x) := fun x => by
      rw [t_mv H]; unfold mt mv
      split_ifs with h3
      · rw [H.pup]; exact and_congr_right fun _ => ⟨fun _ => by omega, fun _ => by omega⟩
      · rfl
    rw [un_sft]
    exact ⟨fun h3 x hx => (h2 x).1 (h3 _ (Finset.mem_image_of_mem _ hx)), fun h3 x hx => by
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      exact (h2 x).2 (h3 x hx')⟩
  have h2 : s ∈ TT (sft t up u c) ↔ s ∈ TT c := by
    have hs : mt h u s = s := if_neg (by omega)
    rw [Tm_sft H]
    conv_lhs => rw [← hs]
    exact (mt_inj u).mem_finset_image
  unfold OK
  rw [h1, h2, c2_sft H]
  change (_ ∧ c1 t E (c.1.image _) ∧ c1 t E (c.2.image _) ∧ _ ∧ (c.1.image (mm u)).card = n ∧ (c.2.image (mm u)).card = j ∧ _) ↔ _
  rw [c1_sft H, c1_sft H, Finset.card_image_of_injective _ (mv_inj H u), Finset.card_image_of_injective _ (mv_inj H u)]
  tauto

include H in
/-- the inserted gap is long, the other gaps keep their kind -/
theorem sho_sft {u : ℤ} {c : Finset P × Finset P} (hu : u ∈ TT c) {v : ℤ} : (v = u → ¬ sho t h (sft t up u c) (mt h u v)) ∧ (v ≠ u → (sho t h (sft t up u c) (mt h u v) ↔ sho t h c v)) := by
  have hp := H.pos
  unfold sho
  rw [Tm_sft H]
  constructor
  · rintro rfl ⟨w, hw, h1, h2⟩
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hw
    unfold mt at h1 h2
    split_ifs at h1 h2 <;> omega
  · intro hne
    constructor
    · rintro ⟨w, hw, h1, h2⟩
      obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hw
      refine ⟨w, hw', (mt_mono u).1 h1, ?_⟩
      unfold mt at h1 h2
      split_ifs at h1 h2 <;> omega
    · rintro ⟨w, hw, h1, h2⟩
      by_cases h3 : w < u ∧ u ≤ v
      · refine ⟨_, Finset.mem_image_of_mem _ hu, (mt_mono u).2 (by omega), ?_⟩
        unfold mt; rw [if_pos h3.2, if_pos le_rfl]; omega
      · refine ⟨_, Finset.mem_image_of_mem _ hw, (mt_mono u).2 h1, ?_⟩
        unfold mt; split_ifs <;> omega

/-- the element of a given rank -/
theorem rk_ex (I : Finset ℤ) {i : ℕ} (hi : i < I.card) : ∃ u ∈ I, (I.filter (· < u)).card = i := by
  have h1 : I.image (fun u => (I.filter (· < u)).card) = Finset.range I.card := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hr
      refine Finset.mem_range.2 (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩)
      exact lt_irrefl u (Finset.mem_filter.1 (h hu)).2
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      intro u hu v hv e
      have aux : ∀ {u v : ℤ}, u ∈ I → u < v → (I.filter (· < u)).card < (I.filter (· < v)).card := fun {u v} hu huv =>
        Finset.card_lt_card ⟨fun w hw => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.trans huv⟩, fun h => lt_irrefl u (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hu, huv⟩))).2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd e (aux hu h).ne
      · exact absurd e (aux hv h).ne'
  have h2 := Finset.mem_range.2 hi
  rw [← h1] at h2
  exact Finset.mem_image.1 h2

theorem rk_uniq (I : Finset ℤ) {u v : ℤ} (hu : u ∈ I) (hv : v ∈ I) (e : (I.filter (· < u)).card = (I.filter (· < v)).card) : u = v := by
  have aux : ∀ {u v : ℤ}, u ∈ I → u < v → (I.filter (· < u)).card < (I.filter (· < v)).card := fun {u v} hu huv =>
    Finset.card_lt_card ⟨fun w hw => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.trans huv⟩, fun h => lt_irrefl u (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hu, huv⟩))).2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd e (aux hu h).ne
  · exact absurd e (aux hv h).ne'

include H in
theorem SS_fin (s : ℤ) (n j k i : ℕ) (N : ℤ) : (SS t h E Pl s n j k i N).Finite := by
  let S : Finset P := (H.fin s N).toFinset
  refine ((S.powerset ×ˢ S.powerset).finite_toSet).subset fun c hc => ?_
  have h1 : ∀ x ∈ c.1 ∪ c.2, x ∈ S := fun x hx => (H.fin s N).mem_toFinset.2 ⟨(hc.1.1 x hx).2, hc.2.1 x hx⟩
  exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_powerset.2 fun x hx => h1 x (Finset.mem_union_left _ hx), Finset.mem_powerset.2 fun x hx => h1 x (Finset.mem_union_right _ hx)⟩)

include H in
/-- the insertion maps the pairs with bound `N` to the pairs with bound `N + h` in which the gap of rank `i` is long -/
theorem ins_mem {s u : ℤ} {n j k i : ℕ} {N : ℤ} {c : Finset P × Finset P} (hsu : s < u) :
    (c ∈ SS t h E Pl s n j k i N ∧ u ∈ II s c ∧ ((II s c).filter (· < u)).card = i) ↔
      (sft t up u c ∈ SS t h E Pl s n j k i (N + h) ∧ mt h u u ∈ II s (sft t up u c) ∧ ((II s (sft t up u c)).filter (· < mt h u u)).card = i ∧ u ∈ TT c) := by
  have hp := H.pos
  have hmem : ∀ v, mt h u v ∈ II s (sft t up u c) ↔ v ∈ II s c := fun v => by rw [Ic_sft H hsu]; exact (mt_inj u).mem_finset_image
  have hrk : ∀ v, ((II s (sft t up u c)).filter (· < mt h u v)).card = ((II s c).filter (· < v)).card := fun v => by rw [Ic_sft H hsu, rk_sft]
  rw [hmem, hrk]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    have hu := (mem_Ic.1 h5).1
    refine ⟨⟨(OK_sft H hsu c).2 ⟨h1, (mem_Ic.1 h5).2.2⟩, fun x hx => ?_, by rw [Ic_sft H hsu, Finset.card_image_of_injective _ (mt_inj u)]; exact h3, fun v hv hr => ?_⟩, h5, h6, hu⟩
    · rw [un_sft] at hx
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      have := h2 x hx'
      rw [t_mv H]; unfold mt; split_ifs <;> omega
    · rw [Ic_sft H hsu] at hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      rw [hrk] at hr
      have hne : w ≠ u := fun e => by rw [e] at hr; omega
      exact ((sho_sft H hu).2 hne).2 (h4 w hw hr)
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, hu⟩
    refine ⟨⟨((OK_sft H hsu c).1 h1).1, fun x hx => ?_, by rw [Ic_sft H hsu, Finset.card_image_of_injective _ (mt_inj u)] at h3; exact h3, fun v hv hr => ?_⟩, h5, h6⟩
    · obtain ⟨y, hy, hyu⟩ := mem_Tm.1 hu
      have h7 := h2 (mm u y) (by rw [un_sft]; exact Finset.mem_image_of_mem _ hy)
      have h8 := h2 (mm u x) (by rw [un_sft]; exact Finset.mem_image_of_mem _ hx)
      rw [t_mv H] at h7 h8
      unfold mt at h7 h8
      rw [if_pos hyu.ge] at h7
      split_ifs at h8 <;> omega
    · have hne : v ≠ u := fun e => by rw [e] at hr; omega
      exact ((sho_sft H hu).2 hne).1 (h4 _ ((hmem v).2 hv) (by rw [hrk]; exact hr))

include H in
/-- the inverse: a pair with a long cut gap before `v` is an insertion at `v - h` -/
theorem uns {s v : ℤ} {c : Finset P × Finset P} (hv : v ∈ II s c) (hl : ¬ sho t h c v) (hs : s ∈ TT c) : s < v - h ∧ ∃ c', sft t up (v - h) c' = c ∧ v - h ∈ TT c' ∧ mt h (v - h) (v - h) = v := by
  have hp := H.pos
  obtain ⟨h1, h2, h3⟩ := mem_Ic.1 hv
  have hg : ∀ x ∈ c.1 ∪ c.2, t x < v → t x < v - h := fun x hx h4 => by
    by_contra h5
    exact hl ⟨t x, mem_Tm.2 ⟨x, hx, rfl⟩, h4, by omega⟩
  have h4 : s < v - h := by
    obtain ⟨x, hx, hxs⟩ := mem_Tm.1 hs
    have := hg x hx (by omega); omega
  let f : P → P := fun x => if v ≤ t x then dn x else x
  have hdn : ∀ x, t (dn x) = t x - h := fun x => by have := H.tup (dn x); rw [H.ud] at this; omega
  have hf : ∀ x ∈ c.1 ∪ c.2, mm (v - h) (f x) = x := fun x hx => by
    by_cases h5 : v ≤ t x
    · have e : f x = dn x := if_pos h5
      rw [e]; unfold mv; rw [if_pos (by rw [hdn]; omega), H.ud]
    · have e : f x = x := if_neg h5
      rw [e]; unfold mv; rw [if_neg (by have := hg x hx (by omega); omega)]
  have him : ∀ Z ⊆ c.1 ∪ c.2, (Z.image f).image (mm (v - h)) = Z := fun Z hZ => by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Z)]
    exact Finset.image_congr fun x hx => hf x (hZ hx)
  refine ⟨h4, (c.1.image f, c.2.image f), Prod.ext (him c.1 Finset.subset_union_left) (him c.2 Finset.subset_union_right), ?_, by unfold mt; rw [if_pos le_rfl]; omega⟩
  obtain ⟨x, hx, hxv⟩ := mem_Tm.1 h1
  refine mem_Tm.2 ⟨f x, ?_, ?_⟩
  · dsimp only; rw [← Finset.image_union]; exact Finset.mem_image_of_mem _ hx
  · have e : f x = dn x := if_pos hxv.ge
    rw [e, hdn, hxv]

include H in
/-- **the recursion** -/
theorem rec_card (s : ℤ) (n j k i : ℕ) (hi : i < k) (N : ℤ) : (SS t h E Pl s n j k i (N + h)).ncard = (SS t h E Pl s n j k i N).ncard + (SS t h E Pl s n j k (i + 1) (N + h)).ncard := by
  classical
  have hp := H.pos
  let L : Set (Finset P × Finset P) := {c | c ∈ SS t h E Pl s n j k i (N + h) ∧ ∃ u ∈ II s c, ((II s c).filter (· < u)).card = i ∧ ¬ sho t h c u}
  have h1 : SS t h E Pl s n j k i (N + h) = L ∪ SS t h E Pl s n j k (i + 1) (N + h) := by
    ext c; constructor
    · intro hc
      by_cases hL : ∃ u ∈ II s c, ((II s c).filter (· < u)).card = i ∧ ¬ sho t h c u
      · exact Or.inl ⟨hc, hL⟩
      · refine Or.inr ⟨hc.1, hc.2.1, hc.2.2.1, fun u hu hr => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h2 | h2
        · exact hc.2.2.2 u hu h2
        · by_contra h3; exact hL ⟨u, hu, h2, h3⟩
    · rintro (hc | hc)
      · exact hc.1
      · exact ⟨hc.1, hc.2.1, hc.2.2.1, fun u hu hr => hc.2.2.2 u hu (by omega)⟩
  have h2 : Disjoint L (SS t h E Pl s n j k (i + 1) (N + h)) := by
    rw [Set.disjoint_left]
    rintro c ⟨-, u, hu, hr, hl⟩ hc
    exact hl (hc.2.2.2 u hu (by omega))
  have hex : ∀ c ∈ SS t h E Pl s n j k i N, ∃ u ∈ II s c, ((II s c).filter (· < u)).card = i := fun c hc => rk_ex _ (by rw [hc.2.2.1]; exact hi)
  choose! u hu hr using hex
  have h3 : (SS t h E Pl s n j k i N).ncard = L.ncard := by
    refine Set.ncard_congr (fun c _ => sft t up (u c) c) (fun c hc => ?_) (fun c c' hc hc' e => ?_) (fun c hc => ?_)
    · have h4 := (mem_Ic.1 (hu c hc)).2.1
      obtain ⟨h5, h6, h7, h8⟩ := (ins_mem H h4).1 ⟨hc, hu c hc, hr c hc⟩
      exact ⟨h5, _, h6, h7, (sho_sft H h8).1 rfl⟩
    · have h4 := (mem_Ic.1 (hu c hc)).2.1
      have h4' := (mem_Ic.1 (hu c' hc')).2.1
      obtain ⟨-, h6, h7, -⟩ := (ins_mem H h4).1 ⟨hc, hu c hc, hr c hc⟩
      obtain ⟨-, h6', h7', -⟩ := (ins_mem H h4').1 ⟨hc', hu c' hc', hr c' hc'⟩
      rw [e] at h6 h7
      have h8 := rk_uniq _ h6 h6' (h7.trans h7'.symm)
      have h9 : u c = u c' := by unfold mt at h8; rw [if_pos le_rfl, if_pos le_rfl] at h8; omega
      rw [h9] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext (Finset.image_injective (mv_inj H _) e1) (Finset.image_injective (mv_inj H _) e2)
    · obtain ⟨h4, v, hv, h5, h6⟩ := hc
      obtain ⟨h7, c', rfl, h8, h9⟩ := uns H hv h6 h4.1.2.2.2.2.2.2
      have h10 := (ins_mem (i := i) H h7).2 ⟨h4, by rw [h9]; exact hv, by rw [h9]; exact h5, h8⟩
      refine ⟨c', h10.1, ?_⟩
      rw [rk_uniq _ (hu c' h10.1) h10.2.1 ((hr c' h10.1).trans h10.2.2.symm)]
  rw [h3]
  conv_lhs => rw [h1]
  exact Set.ncard_union_eq h2 ((SS_fin H s n j k i (N + h)).subset fun c hc => hc.1) (SS_fin H s n j k (i + 1) (N + h))

include H in
/-- a pair in which all `k` cut gaps are short has a bounded length -/
theorem bound {s : ℤ} {n j k : ℕ} {c : Finset P × Finset P} (h1 : OK t h E Pl s n j c) (h2 : (II s c).card = k) (h3 : ∀ u ∈ II s c, sho t h c u) : ∀ x ∈ c.1 ∪ c.2, t x ≤ s + ((j + k : ℕ) : ℤ) * h := by
  classical
  intro x hx
  have h4 : Finset.Ioc s (t x) ⊆ (c.2.biUnion fun b => Finset.Ioc (t b - h) (t b)) ∪ ((II s c).biUnion fun u => Finset.Ioc (u - h) u) := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_Ioc.1 hu
    by_cases hc : wc t E c u
    · -- the next time of a letter
      have hne : ((TT c).filter (u ≤ ·)).Nonempty := ⟨t x, Finset.mem_filter.2 ⟨mem_Tm.2 ⟨x, hx, rfl⟩, hu2⟩⟩
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
      set v := ((TT c).filter (u ≤ ·)).min' hne with hv
      have h7 : ∀ w ∈ TT c, w < v → w < u := fun w hw hwv => by
        by_contra h8
        exact absurd (Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, not_lt.1 h8⟩)) (not_le.2 hwv)
      have h8 : v ∈ II s c := mem_Ic.2 ⟨h5, by omega, fun a ha b hb h9 h10 =>
        hc a ha b hb (h7 _ (mem_Tm.2 ⟨a, Finset.mem_union_left _ ha, rfl⟩) h9) (h6.trans h10)⟩
      obtain ⟨w, hw, h9, h10⟩ := h3 v h8
      have h11 := h7 w hw h9
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, h8, Finset.mem_Ioc.2 ⟨by omega, h6⟩⟩)
    · unfold wc at hc
      push_neg at hc
      obtain ⟨a, ha, b, hb, h5, h6, h7⟩ := hc
      have h8 : t b - t a ≤ h := by
        by_contra h9
        exact h7 ((h1.2.2.2.1 a ha b hb).1 (by omega))
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_Ioc.2 ⟨by omega, h6⟩⟩)
  have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
  have h6 : (c.2.biUnion fun b => Finset.Ioc (t b - h) (t b)).card ≤ j * h := by
    rw [← h1.2.2.2.2.2.1]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun b _ => by rw [Int.card_Ioc]; omega
  have h7 : ((II s c).biUnion fun u => Finset.Ioc (u - h) u).card ≤ k * h := by
    rw [← h2]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun b _ => by rw [Int.card_Ioc]; omega
  rw [Int.card_Ioc] at h5
  have h8 : ((t x - s).toNat : ℤ) ≤ ((j * h + k * h : ℕ) : ℤ) := by exact_mod_cast h5.trans (add_le_add h6 h7)
  have h9 := Int.self_le_toNat (t x - s)
  push_cast at h8 ⊢
  linarith

include H in
/-- **the count is a polynomial in the level from `j + i` on** -/
theorem poly (s : ℤ) (n j k : ℕ) : ∀ i ≤ k, PF (fun m => ((SS t h E Pl s n j k i (s + ((m : ℤ) * h + 1))).ncard : ℚ)) (j + i) := by
  have key : ∀ r i, i + r = k → PF (fun m => ((SS t h E Pl s n j k i (s + ((m : ℤ) * h + 1))).ncard : ℚ)) (j + i) := by
    intro r
    induction r with
    | zero =>
      intro i hi
      obtain rfl : i = k := by omega
      refine ⟨Polynomial.C ((SS t h E Pl s n j i i (s + (((j + i : ℕ) : ℤ) * h + 1))).ncard : ℚ), fun m hm => ?_⟩
      rw [Polynomial.eval_C]
      refine congrArg (fun S : Set (Finset P × Finset P) => (S.ncard : ℚ)) ?_
      have h0 : (((j + i : ℕ) : ℤ)) * h ≤ (m : ℤ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      ext c; constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, fun x hx => ?_, h3, h4⟩
        have := bound H h1 h3 (fun u hu => h4 u hu (by
          rw [← h3]
          exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => lt_irrefl u (Finset.mem_filter.1 (h hu)).2⟩)) x hx
        omega
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun x hx => (h2 x hx).trans (by omega), h3, h4⟩
    | succ r ih =>
      intro i hi
      refine pf_step (g := fun m => ((SS t h E Pl s n j k (i + 1) (s + ((m : ℤ) * h + 1))).ncard : ℚ)) (fun m => ?_) (ih (i + 1) (by omega))
      have h1 := rec_card H s n j k i (by omega) (s + ((m : ℤ) * h + 1))
      have h2 : s + (((m + 1 : ℕ) : ℤ) * h + 1) = s + ((m : ℤ) * h + 1) + h := by push_cast; ring
      rw [h2, h1]; push_cast; ring
  exact fun i hi => key (k - i) i (by omega)

end Main
end INS
end SMALLROWS

/-! ## Part 7: one window (Lemma 5) -/
namespace SMALLROWS

open F1 F16 F74 FUSSPL VIII11M

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- the lifts of the vertices of `F` in the window `[s, s + L)` -/
noncomputable def Ls (χ : Bicolouring cs) (st : B → B) (m : ℕ) (F : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (s : ℤ) : Finset (ℤ × B) :=
  (Finset.Icc s (s + Lp χ m - 1) ×ˢ (Finset.univ : Finset B)).filter fun x => Lift χ st m F x

/-- `t` is the time of a letter of the pair `(C, F)` and the pair `([C,1], F)` is cut at `t` -/
def KK (χ : Bicolouring cs) (st : B → B) (m : ℕ) (p : Set (ℤ × B) × Set (Set ((ℤ × B) × (B →₀ ℝ)))) (t : ℤ) : Prop :=
  (∃ x : ℤ × B, x.1 = t ∧ (x ∈ p.1 ∨ Lift χ st m p.2 x)) ∧ CutAt χ st m (fac χ st m p.1 1 0) p.2 t

/-- a face whose vertices are linked with each vertex of `A` -/
def Fcl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A F : Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop :=
  (∃ A₀ ∈ Fcs χ st m, F ⊆ A₀) ∧ ∀ v ∈ A, ∀ v' ∈ F, LkV χ st m v v'

end Defs

section Win
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem mem_Ls {F : Set Cl} {s : ℤ} {x : ℤ × B} : x ∈ Ls χ st m F s ↔ Lift χ st m F x ∧ s ≤ x.1 ∧ x.1 ≤ s + LL - 1 := by
  unfold Ls; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; tauto

include hM hm hst in
theorem lift_fct {C : Set (ℤ × B)} {y f A} (hy : Fct χ st m C y f A) {x : ℤ × B} : Lift χ st m A x ↔ x ∈ C := by
  constructor
  · rintro ⟨-, u, hu⟩
    obtain ⟨a, ha, e⟩ := (hy.vec _).1 hu
    obtain ⟨k, rfl, -⟩ := (cl_iff hM χ hst).1 e.symm
    exact hy.clu.1.sh a ha k
  · exact fun hx => ⟨hy.clu.1.pl x hx, y x, (hy.vec _).2 ⟨x, hx, rfl⟩⟩

include hM hst in
theorem lift_sh {F : Set Cl} {x : ℤ × B} (k : ℤ) : Lift χ st m F (shk χ st m k x) ↔ Lift χ st m F x := by
  have h : ∀ {x : ℤ × B} (k : ℤ), Lift χ st m F x → Lift χ st m F (shk χ st m k x) := by
    rintro x k ⟨h1, y, h2⟩
    exact ⟨sh_pl' hM χ hst h1 k, sgv ((m : ℤ) * k) y, by rw [cl_sh hM χ hst]; exact h2⟩
  refine ⟨fun h1 => ?_, h k⟩
  have := h (-k) h1
  rwa [sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this

include hM hm hst in
/-- **Lemma 5 (a)**: the window form of a cut pair -/
theorem face_win {C : Set (ℤ × B)} {y f A} (hy : Fct χ st m C y f A) {F : Set Cl} (hF : Fcl χ st m A F) {s : ℤ} (hs : CutAt χ st m A F s) :
    Cmp χ m s (Ls χ st m F s) ∧ C2 χ (Wn χ m C s) (Ls χ st m F s) ∧ F = {v | ∃ b ∈ Ls χ st m F s, v = cl χ st m b (ρ cs (f s) (lv χ b))} := by
  obtain ⟨⟨A₀, hA₀, hFA⟩, hl⟩ := hF
  obtain ⟨D₀, y₀, f₀, hy₀⟩ := fcs_ex hM χ hm hst hA₀
  have hL : ∀ b, b ∈ Ls χ st m F s ↔ b ∈ Wn χ m D₀ s ∧ cl χ st m b (y₀ b) ∈ F := by
    intro b
    rw [mem_Ls, mem_Wn]
    constructor
    · rintro ⟨⟨h1, u, hu⟩, h2⟩
      obtain ⟨a, ha, e⟩ := (hy₀.vec _).1 (hFA hu)
      obtain ⟨k, rfl, e2⟩ := (cl_iff hM χ hst).1 e.symm
      refine ⟨⟨hy₀.clu.1.sh a ha k, h2⟩, ?_⟩
      rw [tw_all hM χ hst hy₀.clu.1 hy₀.tw ha, ← e2]; exact hu
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨hy₀.clu.1.pl b h1, _, h3⟩, h2⟩
  have key : ∀ a ∈ Wn χ m C s, ∀ b ∈ Ls χ st m F s, (χ.order + 1 ≤ b.1 - a.1 → bk χ a b = 0) ∧ (b.1 < a.1 → bk χ b a = 0) ∧ ip M (y a) (y₀ b) = ip M (lv χ a) (lv χ b) := by
    intro a ha b hb
    have a1 := (mem_Wn χ).1 ha
    have b0 := (hL b).1 hb
    have b1 := (mem_Wn χ).1 b0.1
    have hpa := hy.clu.1.pl a a1.1
    have hpb := hy₀.clu.1.pl b b1.1
    have hA' : cl χ st m a (y a) ∈ A := (hy.vec _).2 ⟨a, a1.1, rfl⟩
    refine c2_pair hM χ hm hst hpa hpb a1.2 b1.2 (hl _ hA' _ b0.2) fun h1 h2 => ?_
    refine hs _ _ (lift_cl hM χ hm hst hpa hA' (-1)) ⟨hpb, _, b0.2⟩ ?_ b1.2.1 ?_ <;> rw [sh_fst'] <;> omega
  have hy0 : ∀ b ∈ Ls χ st m F s, y₀ b = ρ cs (f s) (lv χ b) := by
    intro b hb
    refine ip_ext cs fun w => ?_
    obtain ⟨c, hc⟩ := l_span hM χ hm hst hy.clu s (ρ cs (f s)⁻¹ w)
    have hw : w = ∑ a ∈ Wn χ m C s, c a • y a := by
      rw [← rho_inv' (cs := cs) (f s) w, hc, map_sum]
      exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hy.el _ a ha]
    rw [hw, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, ip_symm _ (y a), (key a ha b hb).2.2, ip_symm _ (y a), hy.el _ a ha, ip_rho]
  refine ⟨?_, fun a ha b hb => ⟨(key a ha b hb).1, (key a ha b hb).2.1⟩, ?_⟩
  · have := (Cmp_def χ).1 (Wn_Cmp hM χ hy₀.clu.1 s)
    exact (Cmp_def χ).2 ⟨fun x hx => this.1 x ((hL x).1 hx).1, fun x hx z hz => this.2 x ((hL x).1 hx).1 z ((hL z).1 hz).1⟩
  · ext v; constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := (hy₀.vec v).1 (hFA hv)
      obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s x
      have e : cl χ st m x (y₀ x) = cl χ st m (shk χ st m k x) (y₀ (shk χ st m k x)) := by
        rw [tw_all hM χ hst hy₀.clu.1 hy₀.tw hx, cl_sh hM χ hst]
      have hb : shk χ st m k x ∈ Ls χ st m F s := (hL _).2 ⟨(mem_Wn χ).2 ⟨hy₀.clu.1.sh x hx k, hk⟩, by rw [← e]; exact hv⟩
      exact ⟨_, hb, by rw [e, hy0 _ hb]⟩
    · rintro ⟨b, hb, rfl⟩
      rw [← hy0 b hb]; exact ((hL b).1 hb).2

include hM hm hst in
/-- the vertices over different places of a window are different -/
theorem win_card {s : ℤ} {X : Finset (ℤ × B)} (hX : ∀ x ∈ X, s ≤ x.1 ∧ x.1 ≤ s + LL - 1) (g : W) : {v | ∃ b ∈ X, v = cl χ st m b (ρ cs g (lv χ b))}.ncard = X.card := by
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun b _ => cl χ st m b (ρ cs g (lv χ b))) (fun b hb => ⟨b, hb, rfl⟩) (fun b b' hb hb' e => ?_) ?_
  · obtain ⟨k, h, -⟩ := (cl_iff hM χ hst).1 e
    exact win_ne hM χ (hX b hb) (hX b' hb') ⟨k, h⟩
  · rintro v ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩

include hM hm hst in
/-- **Lemma 5 (b)**: window sets with (c1), (c2) give a face, linked vertex by vertex, cut at `s` -/
theorem win_face {C : Set (ℤ × B)} {y f A} (hy : Fct χ st m C y f A) {s : ℤ} {X : Finset (ℤ × B)} (hX : Cmp χ m s X) (h2 : C2 χ (Wn χ m C s) X) :
    Fcl χ st m A {v | ∃ b ∈ X, v = cl χ st m b (ρ cs (f s) (lv χ b))} ∧ CutAt χ st m A {v | ∃ b ∈ X, v = cl χ st m b (ρ cs (f s) (lv χ b))} s ∧
      Ls χ st m {v | ∃ b ∈ X, v = cl χ st m b (ρ cs (f s) (lv χ b))} s = X := by
  have hX1 := (Cmp_def χ).1 hX
  have hL := L_pos hM χ (m := m)
  have hhL := h_le hM χ hm
  have hlift : ∀ b, Lift χ st m {v | ∃ b ∈ X, v = cl χ st m b (ρ cs (f s) (lv χ b))} b → ∃ b' ∈ X, SL χ st m b' b := by
    rintro b ⟨-, u, b', hb', e⟩
    obtain ⟨k, h, -⟩ := (cl_iff hM χ hst).1 e.symm
    exact ⟨b', hb', k, h⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨Z', k1, k2, k3⟩ := ext_Z hM χ hm hX
    obtain ⟨k4, k5⟩ := wcl_cl hM χ hm hst ⟨k2, k3⟩
    refine ⟨fac χ st m (orb χ st m Z') (f s) s, fac_mem hM χ hm hst k4 _ _, ?_⟩
    rintro v ⟨b, hb, rfl⟩
    exact ⟨b, by rw [k5]; exact k1 hb, rfl⟩
  · rw [fct_fac hM χ hm hst hy s]
    rintro v ⟨a, ha, rfl⟩ v' ⟨b, hb, rfl⟩
    have a1 := (mem_Wn χ).1 ha
    have hpa := hy.clu.1.pl a a1.1
    have b1 := hX1.1 b hb
    have k2 := h2 a ha b hb
    by_cases hab : b.1 < a.1
    · exact flipL hM χ hm hst hpa b1.1 (k2.2 hab) _ (by omega) (by omega)
    · refine (LkV_iff hM χ hm hst hpa b1.1 (by omega) (by omega) _ _).2 ⟨f s, rfl, rfl, ?_⟩
      by_cases h3 : b.1 - a.1 ≤ χ.order
      · exact Or.inl h3
      · exact Or.inr (k2.1 (by omega))
  · intro a b ha hb h3 h4 h5
    have ha' := (lift_fct hM χ hm hst hy).1 ha
    obtain ⟨b', hb', h6⟩ := hlift b hb
    have b1 := hX1.1 b' hb'
    obtain rfl : b' = b := win_ne hM χ b1.2 ⟨h4, by omega⟩ h6
    have a1 : shk χ st m 1 a ∈ Wn χ m C s := (mem_Wn χ).2 ⟨hy.clu.1.sh a ha' 1, by rw [sh_fst']; omega, by rw [sh_fst']; omega⟩
    exact (e4' hM χ hm hst b1.1 (hy.clu.1.pl a ha')).1 ((h2 _ a1 b' hb').2 (by rw [sh_fst']; omega))
  · ext b
    rw [mem_Ls]
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨b', hb', h6⟩ := hlift b h3
      obtain rfl : b' = b := win_ne hM χ (hX1.1 b' hb').2 h4 h6
      exact hb'
    · intro hb
      exact ⟨⟨(hX1.1 b hb).1, _, b, hb, rfl⟩, (hX1.1 b hb).2⟩

include hM hm hst in
/-- the cut at a time of the window, read in the window -/
theorem cut_win {C : Set (ℤ × B)} {y f A} (hy : Fct χ st m C y f A) {F : Set Cl} {s : ℤ} (hs : CutAt χ st m A F s) (h2 : C2 χ (Wn χ m C s) (Ls χ st m F s)) {t : ℤ} (h1 : s ≤ t) (h3 : t ≤ s + LL - 1) :
    CutAt χ st m A F t ↔ ∀ a ∈ Wn χ m C s, ∀ b ∈ Ls χ st m F s, a.1 < t → t ≤ b.1 → bk χ a b = 0 := by
  have hhL := h_le hM χ hm
  constructor
  · intro h a ha b hb h4 h5
    by_cases h6 : b.1 - a.1 ≤ χ.order
    · exact h a b ((lift_fct hM χ hm hst hy).2 ((mem_Wn χ).1 ha).1) ((mem_Ls χ).1 hb).1 h4 h5 h6
    · exact (h2 a ha b hb).1 (by omega)
  · intro h a b ha hb h4 h5 h6
    have ha' := (lift_fct hM χ hm hst hy).1 ha
    by_cases h7 : a.1 < s
    · exact hs a b ha hb h7 (h1.trans h5) h6
    by_cases h8 : b.1 ≤ s + LL - 1
    · exact h a ((mem_Wn χ).2 ⟨ha', by omega, by omega⟩) b ((mem_Ls χ).2 ⟨hb, by omega, h8⟩) h4 h5
    · have k1 := hs (shk χ st m (-1) a) (shk χ st m (-1) b) ((lift_sh hM χ hst (-1)).2 ha) ((lift_sh hM χ hst (-1)).2 hb) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega) (by rw [sh_fst', sh_fst']; omega)
      rwa [bk_sh hM χ hm hst] at k1

include hM hm hst in
theorem cut_per {A F : Set Cl} (t : ℤ) : CutAt χ st m A F (t + LL) ↔ CutAt χ st m A F t := by
  constructor
  · intro h a b ha hb h4 h5 h6
    have k1 := h (shk χ st m 1 a) (shk χ st m 1 b) ((lift_sh hM χ hst 1).2 ha) ((lift_sh hM χ hst 1).2 hb) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega) (by rw [sh_fst', sh_fst']; omega)
    rwa [bk_sh hM χ hm hst] at k1
  · intro h a b ha hb h4 h5 h6
    have k1 := h (shk χ st m (-1) a) (shk χ st m (-1) b) ((lift_sh hM χ hst (-1)).2 ha) ((lift_sh hM χ hst (-1)).2 hb) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega) (by rw [sh_fst', sh_fst']; omega)
    rwa [bk_sh hM χ hm hst] at k1

include hM hm hst in
theorem KK_per {C : Set (ℤ × B)} (hC : IsCl χ st m C) (F : Set Cl) (t : ℤ) : KK χ st m (C, F) (t + LL) ↔ KK χ st m (C, F) t := by
  unfold KK
  rw [cut_per hM χ hm hst]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨x, h1, h2⟩
    refine ⟨shk χ st m (-1) x, by rw [sh_fst']; omega, h2.imp (fun h => hC.1.sh x h _) fun h => (lift_sh hM χ hst (-1)).2 h⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨shk χ st m 1 x, by rw [sh_fst']; omega, h2.imp (fun h => hC.1.sh x h _) fun h => (lift_sh hM χ hst 1).2 h⟩

/-! ### the bridge to the insertion recursion -/

local notation "EE" => fun x y : ℤ × B => bk χ x y = 0
local notation "SSS" => INS.SS (Prod.fst : ℤ × B → ℤ) χ.order EE (IsPl χ)

include hM hst in
theorem dt : INS.Dt (Prod.fst : ℤ × B → ℤ) (up χ st) (dn χ st) χ.order EE (IsPl χ) where
  pos := by have := ord_pos hM χ; exact_mod_cast this
  tup := fun x => rfl
  ud := up_dn hM χ hst
  du := dn_up hM χ hst
  euu := fun x y => by beta_reduce; rw [bk_up hM χ hst]
  eu := fun x y => by beta_reduce; unfold bk; rw [lv_up hM χ hst, map_neg, neg_eq_zero]
  pup := fun x => ⟨fun h => by have := dn_pl hM χ hst h; rwa [dn_up hM χ hst] at this, up_pl' hM χ hst⟩
  fin := fun a b => ((Finset.Icc a b ×ˢ (Finset.univ : Finset B)).finite_toSet).subset fun x hx => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 hx, Finset.mem_univ _⟩)

/-- the members of the recursion are the window forms -/
theorem ss_iff {s : ℤ} {j k : ℕ} {c : Finset (ℤ × B) × Finset (ℤ × B)} : c ∈ SSS s (Fintype.card B) j k 0 (s + ((m : ℤ) * χ.order + 1)) ↔
    (WCl χ m s c.1 ∧ Cmp χ m s c.2 ∧ C2 χ c.1 c.2 ∧ c.2.card = j ∧ s ∈ INS.Tm Prod.fst c) ∧ (INS.Ic (Prod.fst : ℤ × B → ℤ) EE s c).card = k := by
  have hb : ∀ x : ℤ × B, x.1 ≤ s + ((m : ℤ) * χ.order + 1) ↔ x.1 ≤ s + LL - 1 := fun x => by unfold Lp; omega
  unfold WCl
  rw [Cmp_def, Cmp_def]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9, -⟩
    exact ⟨⟨⟨⟨fun x hx => ⟨(h1 x (Finset.mem_union_left _ hx)).1, (h1 x (Finset.mem_union_left _ hx)).2, (hb x).1 (h8 x (Finset.mem_union_left _ hx))⟩, h2⟩, h5⟩,
      ⟨fun x hx => ⟨(h1 x (Finset.mem_union_right _ hx)).1, (h1 x (Finset.mem_union_right _ hx)).2, (hb x).1 (h8 x (Finset.mem_union_right _ hx))⟩, h3⟩, h4, h6, h7⟩, h9⟩
  · rintro ⟨⟨⟨⟨h1, h2⟩, h5⟩, ⟨h1', h3⟩, h4, h6, h7⟩, h9⟩
    refine ⟨⟨fun x hx => ?_, h2, h3, h4, h5, h6, h7⟩, fun x hx => ?_, h9, fun u _ h => absurd h (Nat.not_lt_zero _)⟩
    · rcases Finset.mem_union.1 hx with h | h
      exacts [⟨(h1 x h).1, (h1 x h).2.1⟩, ⟨(h1' x h).1, (h1' x h).2.1⟩]
    · rcases Finset.mem_union.1 hx with h | h
      exacts [(hb x).2 (h1 x h).2.2, (hb x).2 (h1' x h).2.2]

end Win

end SMALLROWS

namespace SMALLROWS

namespace INS
variable {P : Type} [DecidableEq P] {t : P → ℤ} {h : ℕ} {E : P → P → Prop} {Pl : P → Prop}

theorem tr_mem (τ : P → P) (hτ : Function.Injective τ) (d : ℤ) (h1 : ∀ x, t (τ x) = t x + d) (h2 : ∀ x y, E (τ x) (τ y) ↔ E x y) (h3 : ∀ x, Pl (τ x) ↔ Pl x)
    (s : ℤ) (n j k : ℕ) (N : ℤ) (c : Finset P × Finset P) : (c.1.image τ, c.2.image τ) ∈ SS t h E Pl (s + d) n j k 0 (N + d) ↔ c ∈ SS t h E Pl s n j k 0 N := by
  classical
  have hu : c.1.image τ ∪ c.2.image τ = (c.1 ∪ c.2).image τ := (Finset.image_union _ _).symm
  have hall : ∀ (Z : Finset P) (Q : P → Prop), (∀ x ∈ Z.image τ, Q x) ↔ ∀ x ∈ Z, Q (τ x) := fun Z Q => by simp
  have hT : Tm t (c.1.image τ, c.2.image τ) = (Tm t c).image (· + d) := by
    unfold Tm
    rw [hu, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => h1 x
  have hwc : ∀ u, wc t E (c.1.image τ, c.2.image τ) (u + d) ↔ wc t E c u := fun u => by
    unfold wc
    simp only [hall, h1, h2]
    exact forall₂_congr fun a _ => forall₂_congr fun b _ => by rw [add_lt_add_iff_right, add_le_add_iff_right]
  have hadd : Function.Injective (· + d : ℤ → ℤ) := add_left_injective d
  have hI : Ic t E (s + d) (c.1.image τ, c.2.image τ) = (Ic t E s c).image (· + d) := by
    ext v
    rw [mem_Ic, hT, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, k1, rfl⟩, k2, k3⟩
      exact ⟨w, mem_Ic.2 ⟨k1, by omega, (hwc w).1 k3⟩, rfl⟩
    · rintro ⟨w, k1, rfl⟩
      obtain ⟨k1, k2, k3⟩ := mem_Ic.1 k1
      exact ⟨⟨w, k1, rfl⟩, by omega, (hwc w).2 k3⟩
  have hc1 : ∀ Z : Finset P, c1 t E (Z.image τ) ↔ c1 t E Z := fun Z => by
    unfold c1
    simp only [hall, h1, h2, hτ.ne_iff, add_le_add_iff_right]
  have hc2 : c2 t h E (c.1.image τ, c.2.image τ) ↔ c2 t h E c := by
    unfold c2
    simp only [hall, h1, h2, add_lt_add_iff_right, add_sub_add_right_eq_sub]
  have hs : s + d ∈ Tm t (c.1.image τ, c.2.image τ) ↔ s ∈ Tm t c := by rw [hT]; exact hadd.mem_finset_image
  unfold SS OK
  simp only [Set.mem_setOf_eq]
  rw [hu, hc1, hc1, hc2, hs, hI, Finset.card_image_of_injective _ hτ, Finset.card_image_of_injective _ hτ, Finset.card_image_of_injective _ hadd]
  simp only [hall, h1, h3, add_le_add_iff_right, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]

theorem tr_card (τ σ : P → P) (hτσ : ∀ x, τ (σ x) = x) (hστ : ∀ x, σ (τ x) = x) (d : ℤ) (h1 : ∀ x, t (τ x) = t x + d) (h2 : ∀ x y, E (τ x) (τ y) ↔ E x y) (h3 : ∀ x, Pl (τ x) ↔ Pl x)
    (s : ℤ) (n j k : ℕ) (N : ℤ) : (SS t h E Pl (s + d) n j k 0 (N + d)).ncard = (SS t h E Pl s n j k 0 N).ncard := by
  have hτ : Function.Injective τ := Function.LeftInverse.injective hστ
  symm
  refine Set.ncard_congr (fun c _ => (c.1.image τ, c.2.image τ)) (fun c hc => (tr_mem τ hτ d h1 h2 h3 s n j k N c).2 hc) (fun c c' _ _ e => ?_) fun c hc => ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (Finset.image_injective hτ e1) (Finset.image_injective hτ e2)
  · have hid : ∀ Z : Finset P, (Z.image σ).image τ = Z := fun Z => by
      rw [Finset.image_image]; conv_rhs => rw [← Finset.image_id (s := Z)]
      exact Finset.image_congr fun x _ => hτσ x
    have e : (((c.1.image σ, c.2.image σ) : Finset P × Finset P).1.image τ, ((c.1.image σ, c.2.image σ) : Finset P × Finset P).2.image τ) = c := Prod.ext (hid c.1) (hid c.2)
    exact ⟨(c.1.image σ, c.2.image σ), (tr_mem τ hτ d h1 h2 h3 s n j k N _).1 (by rw [e]; exact hc), e⟩

end INS

open F1 F16 F74 FUSSPL VIII11M

section Cn
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "NN" => (m * Bicolouring.order χ + 2)
local notation "EE" => fun x y : ℤ × B => bk χ x y = 0
local notation "SSS" => INS.SS (Prod.fst : ℤ × B → ℤ) χ.order EE (IsPl χ)

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the shift of the time by 2 keeps the bracket -/
theorem Fw2 (t : ℤ) : Fw χ (t + 2) = gg * Fw χ t := by
  unfold Fw
  rw [show (t + 2) / 2 = 1 + t / 2 by omega, show (t + 2) % 2 = t % 2 by omega, zpow_add, zpow_one, mul_assoc]

theorem ss_two (s : ℤ) (j k : ℕ) (N : ℤ) : (SSS (s + 2) (Fintype.card B) j k 0 (N + 2)).ncard = (SSS s (Fintype.card B) j k 0 N).ncard := by
  refine INS.tr_card (fun x : ℤ × B => (x.1 + 2, x.2)) (fun x => (x.1 - 2, x.2)) (fun x => Prod.ext (by simp) rfl) (fun x => Prod.ext (by simp) rfl) 2 (fun x => rfl) (fun x y => ?_) (fun x => ?_) s _ j k N
  · unfold bk dv lv
    dsimp only
    have h : ∀ (t : ℤ) (v : V), ρ cs (gg * Fw χ t) v = ρ cs gg (ρ cs (Fw χ t) v) := fun t v => by rw [← rho_mul]
    rw [Fw2, Fw2, h, h, ip_rho]
  · unfold IsPl; dsimp only; rw [show (x.1 + 2) % 2 = x.1 % 2 by omega]

theorem sum_two (w : ℕ → ℕ) (hw : ∀ s, w (s + 2) = w s) (N : ℕ) : ∑ s ∈ Finset.range (2 * N), w s = N * (w 0 + w 1) := by
  have h : ∀ r, w (2 * r) = w 0 ∧ w (2 * r + 1) = w 1 := fun r => by
    induction r with
    | zero => exact ⟨rfl, rfl⟩
    | succ r ih => exact ⟨by rw [show 2 * (r + 1) = 2 * r + 2 by ring, hw]; exact ih.1, by rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by ring, hw]; exact ih.2⟩
  induction N with
  | zero => simp
  | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, (h N).1, (h N).2]; ring

/-- the number of the cut times of letters in one period -/
noncomputable def kap (χ : Bicolouring cs) (st : B → B) (m : ℕ) (p : Set (ℤ × B) × Set Cl) : ℕ := (m * χ.order + 2).count fun s : ℕ => KK χ st m p (s : ℤ)

theorem NN_cast : ((NN : ℕ) : ℤ) = LL := by unfold Lp; push_cast; ring

include hM hm hst in
theorem kap_win {C : Set (ℤ × B)} (hC : IsCl χ st m C) (F : Set Cl) (a : ℕ) : ((Finset.Ico a (a + NN)).filter fun s : ℕ => KK χ st m (C, F) (s : ℤ)).card = kap χ st m (C, F) :=
  Nat.filter_Ico_card_eq_of_periodic a NN _ fun s => by
    have := KK_per hM χ hm hst hC F (s : ℤ)
    rw [Nat.cast_add, NN_cast χ]
    exact propext this

include hM hm hst in
theorem kap_two {C : Set (ℤ × B)} (hC : IsCl χ st m C) (F : Set Cl) : ((Finset.range (2 * NN)).filter fun s : ℕ => KK χ st m (C, F) (s : ℤ)).card = 2 * kap χ st m (C, F) := by
  have h1 := kap_win hM χ hm hst hC F 0
  have h2 := kap_win hM χ hm hst hC F NN
  rw [zero_add] at h1
  have h3 : 2 * kap χ st m (C, F) = ((Finset.Ico 0 NN).filter fun s : ℕ => KK χ st m (C, F) (s : ℤ)).card + ((Finset.Ico NN (NN + NN)).filter fun s : ℕ => KK χ st m (C, F) (s : ℤ)).card := by
    rw [h1, h2, two_mul]
  rw [h3, two_mul, ← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

include hM hm hst in
/-- the cut times of letters in the window that starts at one of them -/
theorem kap_Ic {C : Set (ℤ × B)} (hC : IsCl χ st m C) {F : Set Cl} (hF : Fcl χ st m (fac χ st m C 1 0) F) {s : ℕ} (hs : KK χ st m (C, F) (s : ℤ)) :
    (INS.Ic (Prod.fst : ℤ × B → ℤ) EE (s : ℤ) (Wn χ m C s, Ls χ st m F s)).card + 1 = kap χ st m (C, F) := by
  obtain ⟨y, f, hy, -⟩ := fct_ex hM χ hm hst hC 1 0
  obtain ⟨h1, h2, h3⟩ := face_win hM χ hm hst hy hF hs.2
  have hL := L_pos hM χ (m := m)
  have hTm : ∀ t : ℤ, (s : ℤ) ≤ t → t ≤ s + LL - 1 → ((∃ x : ℤ × B, x.1 = t ∧ (x ∈ C ∨ Lift χ st m F x)) ↔ t ∈ INS.Tm Prod.fst (Wn χ m C s, Ls χ st m F s)) := fun t k1 k2 => by
    rw [INS.mem_Tm]
    constructor
    · rintro ⟨x, rfl, h | h⟩
      · exact ⟨x, Finset.mem_union_left _ ((mem_Wn χ).2 ⟨h, k1, k2⟩), rfl⟩
      · exact ⟨x, Finset.mem_union_right _ ((mem_Ls χ).2 ⟨h, k1, k2⟩), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases Finset.mem_union.1 hx with h | h
      · exact ⟨x, rfl, Or.inl ((mem_Wn χ).1 h).1⟩
      · exact ⟨x, rfl, Or.inr ((mem_Ls χ).1 h).1⟩
  rw [← kap_win hM χ hm hst hC F s, ← Finset.card_insert_of_notMem (a := (s : ℤ)) fun h => lt_irrefl _ (INS.mem_Ic.1 h).2.1]
  symm
  refine Finset.card_bij (fun t _ => (t : ℤ)) (fun t ht => ?_) (fun t _ t' _ e => by exact_mod_cast e) fun t ht => ?_
  · obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 ht
    obtain ⟨k0, k1⟩ := Finset.mem_Ico.1 k1
    have k4 : (t : ℤ) ≤ s + LL - 1 := by rw [← NN_cast χ]; omega
    rw [Finset.mem_insert]
    by_cases e : (t : ℤ) = s
    · exact Or.inl e
    · exact Or.inr (INS.mem_Ic.2 ⟨(hTm t (by omega) k4).1 k2, by omega, (cut_win hM χ hm hst hy hs.2 h2 (by omega) k4).1 k3⟩)
  · rw [Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, hs⟩, rfl⟩
    · obtain ⟨k1, k2, k3⟩ := INS.mem_Ic.1 ht
      have k4 : t ≤ s + LL - 1 := by
        obtain ⟨x, hx, rfl⟩ := INS.mem_Tm.1 k1
        rcases Finset.mem_union.1 hx with h | h
        · exact ((mem_Wn χ).1 h).2.2
        · exact ((mem_Ls χ).1 h).2.2
      have e : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
      refine ⟨t.toNat, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, ?_⟩, ?_⟩, e⟩
      · rw [← NN_cast χ] at k4; omega
      · rw [e]; exact ⟨(hTm t k2.le k4).2 k1, (cut_win hM χ hm hst hy hs.2 h2 k2.le k4).2 k3⟩

theorem lk_fcl {A F : Set Cl} (h : LkF χ st m A F) : Fcl χ st m A F := by
  obtain ⟨A', h1, h2, h3⟩ := h
  exact ⟨⟨A', h1, h3⟩, fun v hv v' hv' => h2 v hv v' (h3 hv')⟩

def FWj (χ : Bicolouring cs) (st : B → B) (m j : ℕ) : Prop :=
  ∀ C, IsCl χ st m C → ∀ F, Fcl χ st m (fac χ st m C 1 0) F → (∃ s, CutAt χ st m (fac χ st m C 1 0) F s) → F.ncard = j → LkF χ st m (fac χ st m C 1 0) F

/-- the pairs of `F_j(W,m)` -/
def GG (χ : Bicolouring cs) (st : B → B) (m j : ℕ) : Set (Set (ℤ × B) × Set Cl) := {p | IsCl χ st m p.1 ∧ LkF χ st m (fac χ st m p.1 1 0) p.2 ∧ p.2.ncard = j}

include hM hm hst in
/-- **the pairs cut at the time `s` of a letter are the window forms** -/
theorem cnt_win {j : ℕ} (hj : FWj χ st m j) (s k : ℕ) :
    {p | p ∈ GG χ st m j ∧ KK χ st m p (s : ℤ) ∧ kap χ st m p = k + 1}.ncard = (SSS (s : ℤ) (Fintype.card B) j k 0 (s + ((m : ℤ) * χ.order + 1))).ncard := by
  refine Set.ncard_congr (fun p _ => (Wn χ m p.1 s, Ls χ st m p.2 s)) ?_ ?_ ?_
  · rintro ⟨C, F⟩ ⟨⟨hC, hF, hc⟩, hs, hk⟩
    obtain ⟨y, f, hy, -⟩ := fct_ex hM χ hm hst hC 1 0
    obtain ⟨h1, h2, h3⟩ := face_win hM χ hm hst hy (lk_fcl χ hF) hs.2
    refine (ss_iff χ).2 ⟨⟨⟨Wn_Cmp hM χ hC.1 s, cl_card hM χ hm hst hC s⟩, h1, h2, ?_, ?_⟩, ?_⟩
    · rw [← hc]
      dsimp only at h3 ⊢
      conv_rhs => rw [h3]
      exact (win_card hM χ hm hst (fun x hx => ((mem_Ls χ).1 hx).2) (f s)).symm
    · obtain ⟨⟨x, hx, h⟩, -⟩ := hs
      have hL := L_pos hM χ (m := m)
      refine INS.mem_Tm.2 ⟨x, ?_, hx⟩
      rcases h with h | h
      · exact Finset.mem_union_left _ ((mem_Wn χ).2 ⟨h, by omega, by omega⟩)
      · exact Finset.mem_union_right _ ((mem_Ls χ).2 ⟨h, by omega, by omega⟩)
    · have := kap_Ic hM χ hm hst hC (lk_fcl χ hF) hs
      dsimp only at this ⊢
      omega
  · rintro ⟨C, F⟩ ⟨C', F'⟩ ⟨⟨hC, hF, -⟩, hs, -⟩ ⟨⟨hC', hF', -⟩, hs', -⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2 hC hC' hF hF'
    obtain rfl : C = C' := by rw [← orb_Wn hM χ hst hC.1 (s : ℤ), ← orb_Wn hM χ hst hC'.1 (s : ℤ), e1]
    obtain ⟨y, f, hy, -⟩ := fct_ex hM χ hm hst hC 1 0
    have h3 := (face_win hM χ hm hst hy (lk_fcl χ hF) hs.2).2.2
    have h3' := (face_win hM χ hm hst hy (lk_fcl χ hF') hs'.2).2.2
    rw [← e2] at h3'
    rw [h3, h3']
  · rintro ⟨Z, X⟩ hc
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := (ss_iff χ).1 hc
    obtain ⟨hC, hZ⟩ := wcl_cl hM χ hm hst h1
    obtain ⟨y, f, hy, -⟩ := fct_ex hM χ hm hst hC 1 0
    obtain ⟨k1, k2, k3⟩ := win_face hM χ hm hst hy h2 (by rw [hZ]; exact h3)
    set F : Set Cl := {v | ∃ b ∈ X, v = cl χ st m b (ρ cs (f s) (lv χ b))} with hFd
    have hFc : F.ncard = j := by rw [← h4]; exact win_card hM χ hm hst (fun x hx => (((Cmp_def χ).1 h2).1 x hx).2) (f s)
    have hF : LkF χ st m (fac χ st m (orb χ st m Z) 1 0) F := hj _ hC F k1 ⟨_, k2⟩ hFc
    have hK : KK χ st m (orb χ st m Z, F) (s : ℤ) := by
      refine ⟨?_, k2⟩
      obtain ⟨x, hx, hxs⟩ := INS.mem_Tm.1 h5
      refine ⟨x, hxs, ?_⟩
      rcases Finset.mem_union.1 hx with h | h
      · refine Or.inl ((mem_Wn χ).1 (?_ : x ∈ Wn χ m (orb χ st m Z) s)).1
        rw [hZ]; exact h
      · refine Or.inr ((mem_Ls χ).1 (?_ : x ∈ Ls χ st m F s)).1
        rw [k3]; exact h
    have e : (Wn χ m (orb χ st m Z) s, Ls χ st m F s) = (Z, X) := by rw [hZ, k3]
    refine ⟨(orb χ st m Z, F), ⟨⟨hC, hF, hFc⟩, hK, ?_⟩, e⟩
    rw [← kap_Ic hM χ hm hst hC k1 hK, e, h6]

include hM hm hst in
theorem GG_fin (j : ℕ) : (GG χ st m j).Finite := by
  refine ((cl_fin (m := m) hM χ hst).biUnion fun C _ => (lkf_finite hM χ hm hst (fac χ st m C 1 0) j).image fun F => (C, F)).subset ?_
  rintro ⟨C, F⟩ ⟨hC, hF, hc⟩
  exact Set.mem_biUnion (show C ∈ {C : Set (ℤ × B) | IsCl χ st m C} from hC) ⟨F, ⟨hF, hc⟩, rfl⟩

include hM hm hst in
/-- the pairs with `k + 1` cut times of letters modulo `L`, counted by the window forms at the times 0 and 1 -/
theorem cnt_kap {j : ℕ} (hj : FWj χ st m j) (k : ℕ) : 2 * (k + 1) * {p | p ∈ GG χ st m j ∧ kap χ st m p = k + 1}.ncard =
    NN * ((SSS ((0 : ℕ) : ℤ) (Fintype.card B) j k 0 (((0 : ℕ) : ℤ) + ((m : ℤ) * χ.order + 1))).ncard + (SSS ((1 : ℕ) : ℤ) (Fintype.card B) j k 0 (((1 : ℕ) : ℤ) + ((m : ℤ) * χ.order + 1))).ncard) := by
  have hfin : {p | p ∈ GG χ st m j ∧ kap χ st m p = k + 1}.Finite := (GG_fin hM χ hm hst j).subset fun p h => h.1
  rw [← sum_two (fun s => (SSS (s : ℤ) (Fintype.card B) j k 0 (s + ((m : ℤ) * χ.order + 1))).ncard) (fun s => by
    have := ss_two χ (s : ℤ) j k (s + ((m : ℤ) * χ.order + 1))
    beta_reduce
    rw [← this]; push_cast; congr 2; ring)]
  have h1 : ∀ s : ℕ, (SSS (s : ℤ) (Fintype.card B) j k 0 (s + ((m : ℤ) * χ.order + 1))).ncard = (hfin.toFinset.filter fun p => KK χ st m p (s : ℤ)).card := fun s => by
    rw [← cnt_win hM χ hm hst hj s k, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    tauto
  rw [Finset.sum_congr rfl fun s _ => h1 s]
  have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.range (2 * NN)) (t := hfin.toFinset) (fun (s : ℕ) p => KK χ st m p (s : ℤ))
  unfold Finset.bipartiteAbove Finset.bipartiteBelow at h2
  rw [h2, Finset.sum_congr rfl fun p hp => by
    obtain ⟨⟨hC, -, -⟩, hk⟩ := hfin.mem_toFinset.1 hp
    rw [kap_two hM χ hm hst hC p.2, hk], Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
  ring

include hM hm hst in
theorem kap_le {j : ℕ} (hjm : j ≤ m) {p : Set (ℤ × B) × Set Cl} (hp : p ∈ GG χ st m j) : ∃ k < Fintype.card B + j, kap χ st m p = k + 1 := by
  obtain ⟨C, F⟩ := p
  obtain ⟨hC, hF, hc⟩ := hp
  dsimp only at hC hF hc
  have hA := fac_mem hM χ hm hst hC 1 0
  obtain ⟨y, f, hy, -⟩ := fct_ex hM χ hm hst hC 1 0
  have hL := L_pos hM χ (m := m)
  obtain ⟨s₀, hs0, -, hs⟩ := ((tcut hM χ hm hst _ hA F hF).2 0).2 (by rw [hc]; exact hjm)
  obtain ⟨h1, h2, h3⟩ := face_win hM χ hm hst hy (lk_fcl χ hF) hs
  -- the first time of a letter at or after the cut
  have hne : (INS.Tm Prod.fst (Wn χ m C s₀, Ls χ st m F s₀)).Nonempty := by
    have h4 := cl_card hM χ hm hst hC s₀
    have h5 : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [h4]; exact h5)
    exact ⟨x.1, INS.mem_Tm.2 ⟨x, Finset.mem_union_left _ hx, rfl⟩⟩
  obtain ⟨x, hx, hxt⟩ := INS.mem_Tm.1 (Finset.min'_mem _ hne)
  set t := (INS.Tm Prod.fst (Wn χ m C s₀, Ls χ st m F s₀)).min' hne with ht
  have hx1 : (x ∈ C ∨ Lift χ st m F x) ∧ s₀ ≤ x.1 ∧ x.1 ≤ s₀ + LL - 1 := by
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨Or.inl ((mem_Wn χ).1 h).1, ((mem_Wn χ).1 h).2⟩
    · exact ⟨Or.inr ((mem_Ls χ).1 h).1, ((mem_Ls χ).1 h).2⟩
  have hK : KK χ st m (C, F) t := by
    refine ⟨⟨x, hxt, hx1.1⟩, (cut_win hM χ hm hst hy hs h2 (by omega) (by omega)).2 fun a ha b hb h4 _ => ?_⟩
    exact absurd (Finset.min'_le _ a.1 (INS.mem_Tm.2 ⟨a, Finset.mem_union_left _ ha, rfl⟩)) (not_le.2 h4)
  have e : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  rw [← e] at hK
  have h4 := kap_Ic hM χ hm hst hC (lk_fcl χ hF) hK
  obtain ⟨h1', h2', h3'⟩ := face_win hM χ hm hst hy (lk_fcl χ hF) hK.2
  refine ⟨_, ?_, h4.symm⟩
  have h5 : (Ls χ st m F ((t.toNat : ℕ) : ℤ)).card = j := by
    rw [← hc]; conv_rhs => rw [h3']
    exact (win_card hM χ hm hst (fun x hx => ((mem_Ls χ).1 hx).2) (f _)).symm
  have h6 : (INS.Tm Prod.fst (Wn χ m C ((t.toNat : ℕ) : ℤ), Ls χ st m F ((t.toNat : ℕ) : ℤ))).card ≤ Fintype.card B + j := by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    dsimp only
    rw [cl_card hM χ hm hst hC, h5]
  refine lt_of_lt_of_le (Finset.card_lt_card ⟨fun u hu => (INS.mem_Ic.1 hu).1, fun h => ?_⟩) h6
  refine lt_irrefl _ (INS.mem_Ic.1 (h (?_ : ((t.toNat : ℕ) : ℤ) ∈ _))).2.1
  refine INS.mem_Tm.2 ⟨x, ?_, by rw [e]; exact hxt⟩
  rcases hx1.1 with h | h
  · exact Finset.mem_union_left _ ((mem_Wn χ).2 ⟨h, by omega, by omega⟩)
  · exact Finset.mem_union_right _ ((mem_Ls χ).2 ⟨h, by omega, by omega⟩)

include hM hm hst in
/-- **the count of the pairs by the window forms** -/
theorem FW_win {j : ℕ} (hjm : j ≤ m) (hj : FWj χ st m j) : (FW χ st m j : ℚ) = ∑ k ∈ Finset.range (Fintype.card B + j), ((m : ℚ) * χ.order + 2) *
    (((SSS ((0 : ℕ) : ℤ) (Fintype.card B) j k 0 (((0 : ℕ) : ℤ) + ((m : ℤ) * χ.order + 1))).ncard : ℚ) + ((SSS ((1 : ℕ) : ℤ) (Fintype.card B) j k 0 (((1 : ℕ) : ℤ) + ((m : ℤ) * χ.order + 1))).ncard : ℚ)) * (1 / (2 * (k + 1))) := by
  have hfin := GG_fin hM χ hm hst (st := st) j
  have h1 : FW χ st m j = ∑ k ∈ Finset.range (Fintype.card B + j), {p | p ∈ GG χ st m j ∧ kap χ st m p = k + 1}.ncard := by
    have h2 : FW χ st m j = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
    rw [h2, Finset.card_eq_sum_card_fiberwise (f := fun p => kap χ st m p - 1) (t := Finset.range (Fintype.card B + j)) fun p hp => by
      obtain ⟨k, k1, k2⟩ := kap_le hM χ hm hst hjm (hfin.mem_toFinset.1 hp)
      exact Finset.mem_coe.2 (Finset.mem_range.2 (by beta_reduce; omega))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    refine and_congr_right fun hp => ?_
    obtain ⟨k', k1, k2⟩ := kap_le hM χ hm hst hjm hp
    omega
  rw [h1, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := congrArg (fun z : ℕ => (z : ℚ)) (cnt_kap hM χ hm hst hj k)
  push_cast at h2 ⊢
  have h3 : (2 * ((k : ℚ) + 1)) ≠ 0 := by positivity
  rw [mul_one_div, eq_div_iff h3, ← h2]; ring

end Cn

section Fin
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- For `j = n` the
equation holds without a premise, and `N(W,m) = #W F_n(W,m)` for every `m ≥ 1`. **The correction** (Corollary 10, with `X_j(W,m) = F_j(W,m) - Φ_j(m)`): -/
def FACEPOLY (χ : Bicolouring cs) (st : B → B) : Prop :=
  ∃ Φ : ℕ → Polynomial ℚ, (∀ j m : ℕ, 1 ≤ m → j ≤ m → FLAGW χ st m → (FW χ st m j : ℚ) = (Φ j).eval (m : ℚ)) ∧
    (∀ m : ℕ, Fintype.card B ≤ m → (FW χ st m (Fintype.card B) : ℚ) = (Φ (Fintype.card B)).eval (m : ℚ)) ∧
    (∀ m : ℕ, 1 ≤ m → NW χ st m = Nat.card W * FW χ st m (Fintype.card B)) ∧
    ((∀ m : ℕ, 2 ≤ m → FLAGW χ st m) → ∀ m : ℕ, 2 ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * ((Φ (Fintype.card B)).eval (m : ℚ) +
      ∑ j ∈ Finset.Ioc m (Fintype.card B / 2), (cnum (Fintype.card B) j : ℚ) * ((FW χ st m j : ℚ) - (Φ j).eval (m : ℚ))))

def MIDLEV (χ : Bicolouring cs) (st : B → B) : Prop :=
  ∃! R : Polynomial ℚ, (∀ m : ℕ, Fintype.card B ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * R.eval (m : ℚ)) ∧
    ((∀ m : ℕ, max 2 (Fintype.card B / 2) ≤ m → FLAGW χ st m) → ∀ m : ℕ, max 2 (Fintype.card B / 2) ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * R.eval (m : ℚ))

end Fin

section Last
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem fcs_card1 {m : ℕ} (hm : 1 ≤ m) {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (hA : A ∈ Fcs χ st m) : A.ncard = Fintype.card B := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  rw [← cl_card hM χ hm hst hC 0]
  exact win_card hM χ hm hst (fun x hx => ((mem_Wn χ).1 hx).2) g

include hM hst in
theorem fwj_top {m : ℕ} (hm : 1 ≤ m) : FWj χ st m (Fintype.card B) := by
  rintro C hC F ⟨⟨A₀, h1, h2⟩, h3⟩ - h4
  obtain rfl := Set.eq_of_subset_of_ncard_le h2 (by rw [h4, fcs_card1 hM χ hst hm h1]) (fcs_fin hM χ hm hst h1)
  exact ⟨F, h1, h3, le_rfl⟩

include hM hst in
theorem fwj_of {m : ℕ} (hm : 1 ≤ m) (h : FLAGW χ st m) (j : ℕ) : FWj χ st m j := fun C hC F hF hs _ => h _ (fac_mem hM χ hm hst hC 1 0) F hF.1 hF.2 hs

include hM hst in
theorem facepoly : FACEPOLY χ st := by
  have key : ∀ j, ∃ P : Polynomial ℚ, ∀ m : ℕ, 1 ≤ m → j ≤ m → FWj χ st m j → (FW χ st m j : ℚ) = P.eval (m : ℚ) := by
    intro j
    have h1 : INS.PF (fun m : ℕ => (m : ℚ) * χ.order + 2) j := ⟨Polynomial.X * Polynomial.C (χ.order : ℚ) + Polynomial.C 2, fun m _ => by simp⟩
    obtain ⟨P, hP⟩ := INS.PF.sum (s := Finset.range (Fintype.card B + j)) fun k _ =>
      (h1.mul ((INS.poly (dt hM χ hst) ((0 : ℕ) : ℤ) (Fintype.card B) j k 0 (Nat.zero_le _)).add (INS.poly (dt hM χ hst) ((1 : ℕ) : ℤ) (Fintype.card B) j k 0 (Nat.zero_le _)))).mul (INS.PF.const (1 / (2 * ((k : ℚ) + 1))) j)
    exact ⟨P, fun m hm hjm hj => by rw [FW_win hM χ hm hst hjm hj, ← hP m hjm]⟩
  choose Φ hΦ using key
  have hn : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
  suffices hN : ∀ m : ℕ, 1 ≤ m → NW χ st m = Nat.card W * FW χ st m (Fintype.card B) by
    refine ⟨Φ, fun j m hm hjm h => hΦ j m hm hjm (fwj_of hM χ hst hm h j), fun m hm => hΦ _ m (by omega) hm (fwj_top hM χ hst (by omega)), hN, fun hfl m hm => ?_⟩
    have hR : ∀ m : ℕ, Fintype.card B ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * (Φ (Fintype.card B)).eval (m : ℚ) := fun m hm => by
      rw [hN m (by omega), Nat.cast_mul, hΦ _ m (by omega) hm (fwj_top hM χ hst (by omega))]
    have hW : (Nat.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have hT : ∀ m : ℕ, 2 ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), (cnum (Fintype.card B) j : ℚ) * (FW χ st m j : ℚ) := fun m hm => by
      have h1 := congrArg (fun z : ℤ => (z : ℚ)) (total hM χ hm hst).1
      push_cast at h1; exact h1
    have hev : ∀ x : ℚ, (∑ j ∈ Finset.range (Fintype.card B / 2 + 1), Polynomial.C (cnum (Fintype.card B) j : ℚ) * Φ j).eval x = ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), (cnum (Fintype.card B) j : ℚ) * (Φ j).eval x := fun x => by
      refine (map_sum (Polynomial.evalRingHom x) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      change (Polynomial.C (cnum (Fintype.card B) j : ℚ) * Φ j).eval x = _
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    have hP : (∑ j ∈ Finset.range (Fintype.card B / 2 + 1), Polynomial.C (cnum (Fintype.card B) j : ℚ) * Φ j) = Φ (Fintype.card B) := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := (fun m : ℕ => (m : ℚ)) '' Set.Ici (2 + Fintype.card B)) ?_ ((Set.Ici_infinite _).image Nat.cast_injective.injOn))
      rintro _ ⟨m, hm, rfl⟩
      have hm : 2 + Fintype.card B ≤ m := hm
      refine mul_left_cancel₀ hW ?_
      rw [← hR m (by omega), hT m (by omega), hev]
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      have := Finset.mem_range.1 hj
      rw [hΦ j m (by omega) (by omega) (fwj_of hM χ hst (by omega) (hfl m (by omega)) j)]
    rw [hT m hm, ← hP, hev]
    congr 1
    have h2 : ∑ j ∈ Finset.Ioc m (Fintype.card B / 2), (cnum (Fintype.card B) j : ℚ) * ((FW χ st m j : ℚ) - (Φ j).eval (m : ℚ)) =
        ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), (cnum (Fintype.card B) j : ℚ) * ((FW χ st m j : ℚ) - (Φ j).eval (m : ℚ)) := by
      refine Finset.sum_subset (fun j hj => Finset.mem_range.2 (by have := (Finset.mem_Ioc.1 hj).2; omega)) fun j hj hn => ?_
      have h3 : j ≤ m := by
        by_contra h4
        exact hn (Finset.mem_Ioc.2 ⟨by omega, by have := Finset.mem_range.1 hj; omega⟩)
      rw [hΦ j m (by omega) h3 (fwj_of hM χ hst (by omega) (hfl m hm) j), sub_self, mul_zero]
    rw [h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  intro m hm
  rw [NW_eq hM χ hm hst, FW_eq hM χ hm hst]
  congr 1
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold fLk
  congr 1
  ext F; constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨F, h1, h2, le_rfl⟩, fcs_card1 hM χ hst hm h1⟩
  · rintro ⟨⟨A', h1, h2, h3⟩, h4⟩
    obtain rfl := Set.eq_of_subset_of_ncard_le h3 (by rw [h4, fcs_card1 hM χ hst hm h1]) (fcs_fin hM χ hm hst h1)
    exact ⟨h1, h2⟩

include hM hst in
theorem midlev : MIDLEV χ st := by
  obtain ⟨Φ, h1, h2, h3, -⟩ := facepoly hM χ hst
  have hn : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
  have hR : ∀ m : ℕ, Fintype.card B ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * (Φ (Fintype.card B)).eval (m : ℚ) := fun m hm => by
    rw [h3 m (by omega), Nat.cast_mul, h2 m hm]
  refine ⟨Φ (Fintype.card B), ⟨hR, fun hfl => ?_⟩, ?_⟩
  · refine midext hM χ hst Φ _ (Fintype.card B) (fun j hj m hm => ?_) hR
    have := le_max_left 2 (Fintype.card B / 2)
    have := le_max_right 2 (Fintype.card B / 2)
    exact h1 j m (by omega) (by omega) (hfl m hm)
  · rintro R ⟨hR', -⟩
    have hW : (Nat.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := (fun m : ℕ => (m : ℚ)) '' Set.Ici (Fintype.card B)) ?_ ((Set.Ici_infinite _).image Nat.cast_injective.injOn))
    rintro _ ⟨m, hm, rfl⟩
    exact mul_left_cancel₀ hW ((hR' m hm).symm.trans (hR m hm))

end Last

end SMALLROWS

namespace SMALLROWS

open F1 F16 F74 FUSSPL VIII11M

section DefsR
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

attribute [local instance] ordCl in
/-- it is NOT proved here): the cones `G^(A,B)(R^B_(≥0))` over the facets `B` linked with `A` are the maximal cones of a complete simplicial fan
in `R^A` whose cones are the faces of `Lk(A)`. `R^A` is written as `V` with the basis `l_a`, `a ∈ C_0`; the ray `r` of the vertex of the lift `b` is the column `Σ_a G_ab l_a`. -/
def LOCSTAR (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) : Prop :=
  ∃ (r : Set ((ℤ × B) × (B →₀ ℝ)) → (B →₀ ℝ)) (Φ : Finset (Finset (Set ((ℤ × B) × (B →₀ ℝ))))),
    (∀ D g G, IsCl χ st m D → Linked χ st m (fac χ st m C 1 0) (fac χ st m D g 0) → IsG χ m C D G → ∀ b ∈ Wn χ m D 0,
      r (cl χ st m b (F16.CoxeterSystem.geometricRepresentation cs g (lv χ b))) = ∑ a ∈ Wn χ m C 0, colG χ st m C G a b • lv χ a) ∧
    (∀ F : Finset (Set ((ℤ × B) × (B →₀ ℝ))), F ∈ Φ ↔ LkF χ st m (fac χ st m C 1 0) (F : Set (Set ((ℤ × B) × (B →₀ ℝ))))) ∧
    F75.IsCompleteFan (⊤ : Submodule ℝ (B →₀ ℝ)) r Φ

open Classical in
/-- Exactly `i` rows of the matrix `H = (G^(A,A'))⁻¹` are `≤ 0`, for `A = [C,1]` and the facet `A'`: `A' = [D,g]`, `G` is the matrix of `(C,D)`, `H G = 1` (rows of `H` and columns of `G`: the lifts `b ∈ D_0`;
columns of `H` and rows of `G`: the lifts `a ∈ C_0`), and `i` is the number of the `b` with `H_ba ≤ 0` for all `a`. -/
def RowNeg (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (i : ℕ) : Prop :=
  ∃ (D : Set (ℤ × B)) (g : W) (G H : ℤ × B → ℤ × B → ℝ), IsCl χ st m D ∧ A' = fac χ st m D g 0 ∧ IsG χ m C D G ∧
    (∀ b ∈ Wn χ m D 0, ∀ b' ∈ Wn χ m D 0, ∑ a ∈ Wn χ m C 0, H b a * colG χ st m C G a b' = if b = b' then 1 else 0) ∧
    {b | b ∈ Wn χ m D 0 ∧ ∀ a ∈ Wn χ m C 0, H b a ≤ 0}.ncard = i

/-- For each facet `A = [C,1]`: for each facet `A'` linked with `A` the number of the rows `≤ 0` of `H` is well defined (no premise); and if (LS) holds for `A`, then the number of
the facets `A'` linked with `A` for which exactly `i` rows of `H` are `≤ 0` is `h_i(Lk A)`, and it is equal to the number for `n - i`. -/
def ROWPAL (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ C, IsCl χ st m C → (∀ A' ∈ Fcs χ st m, Linked χ st m (fac χ st m C 1 0) A' → ∃! i, RowNeg χ st m C A' i) ∧
    (LOCSTAR χ st m C → ∀ i ≤ Fintype.card B,
      ({A' | A' ∈ Fcs χ st m ∧ Linked χ st m (fac χ st m C 1 0) A' ∧ RowNeg χ st m C A' i}.ncard : ℤ) = hnum (Fintype.card B) (fLk χ st m (fac χ st m C 1 0)) i ∧
      {A' | A' ∈ Fcs χ st m ∧ Linked χ st m (fac χ st m C 1 0) A' ∧ RowNeg χ st m C A' i}.ncard =
        {A' | A' ∈ Fcs χ st m ∧ Linked χ st m (fac χ st m C 1 0) A' ∧ RowNeg χ st m C A' (Fintype.card B - i)}.ncard)

end DefsR

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Rw
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem li2 {E κ : Type} [AddCommGroup E] [Module ℝ E] {f : κ → E} {c : Finset κ} (h : LinearIndependent ℝ fun a : c => f (a : κ)) {g g' : κ → ℝ}
    (he : ∑ a ∈ c, g a • f a = ∑ a ∈ c, g' a • f a) : ∀ a ∈ c, g a = g' a := by
  intro a ha
  have h1 := Fintype.linearIndependent_iff.1 h (fun a => g a - g' a) (by
    rw [Finset.sum_coe_sort c fun a => (g a - g' a) • f a]
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [he, sub_self]) ⟨a, ha⟩
  exact sub_eq_zero.1 h1

variable {C D : Set (ℤ × B)} {x z : B → ℤ × B} {G G' : ℤ × B → ℤ × B → ℝ}

include hM hst in
theorem sum0 {E : Type} [AddCommMonoid E] (hC : IsCl χ st m C) (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (F : ℤ × B → E) :
    ∑ a ∈ Wn χ m C 0, F a = ∑ i, F (x i) := by
  rw [sum_Wn hM χ hst hC.1 hx]
  exact Finset.sum_congr rfl fun i _ => by rw [lif_eq hM χ hst (SL_refl χ _) (hx0 i)]

include hM hst in
theorem inj0 (hC : IsCl χ st m C) (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) : Function.Injective x := by
  have h := enu_inj hM χ hst hC.1 hx 0
  have e : (fun i => lif χ st m 0 (x i)) = x := funext fun i => lif_eq hM χ hst (SL_refl χ _) (hx0 i)
  rwa [e] at h

include hM hst in
theorem img0 (hC : IsCl χ st m C) (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (a : ℤ × B) : a ∈ Wn χ m C 0 ↔ ∃ i, x i = a := by
  have h := enu_img hM χ hst hC.1 hx 0
  have e : (fun i => lif χ st m 0 (x i)) = x := funext fun i => lif_eq hM χ hst (SL_refl χ _) (hx0 i)
  rw [e] at h
  rw [← h]; simp

include hM hst in
theorem col_gm (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) (i j : B) :
    colG χ st m C G (x i) (z j) = Gm χ st m G x z i j := by
  have h1 := hx0 i
  have h2 := hz0 j
  unfold colG Gm
  rw [Matrix.of_apply, lif_cases hM χ hst (hx0 i) (hz0 j)]
  by_cases h : (x i).1 ≤ (z j).1
  · rw [if_pos h, if_pos ((mem_Wn χ).2 ⟨hx.1 i, by omega, by omega⟩)]
  · rw [if_neg h, if_neg fun h' => h (by have := ((mem_Wn χ).1 h').2.2; omega)]

include hM hst in
theorem gm_uniq (hC : IsCl χ st m C) (hG : IsG χ m C D G) (hG' : IsG χ m C D G') (hx : Enu χ st m C x) (hz : Enu χ st m D z) : Gm χ st m G x z = Gm χ st m G' x z := by
  ext i j
  unfold Gm
  rw [Matrix.of_apply, Matrix.of_apply]
  exact li2 (g := fun a => G a (z j)) (g' := fun a => G' a (z j)) (d_li hM χ (Wn_Cmp hM χ hC.1 _)) ((hG _ (hz.1 j)).symm.trans (hG' _ (hz.1 j))) _ (lif_mem hM χ hC.1 _ (hx.1 i))

include hM hst in
theorem h_inv (hC : IsCl χ st m C) (hD : IsCl χ st m D) (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz : Enu χ st m D z)
    (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) {H : ℤ × B → ℤ × B → ℝ}
    (hH : ∀ b ∈ Wn χ m D 0, ∀ b' ∈ Wn χ m D 0, ∑ a ∈ Wn χ m C 0, H b a * colG χ st m C G a b' = if b = b' then 1 else 0) (j i : B) :
    H (z j) (x i) = (Gm χ st m G x z)⁻¹ j i := by
  have h1 : (Matrix.of fun j i => H (z j) (x i)) * Gm χ st m G x z = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hH (z j) ((img0 hM χ hst hD hz hz0 _).2 ⟨j, rfl⟩) (z j') ((img0 hM χ hst hD hz hz0 _).2 ⟨j', rfl⟩)
    rw [sum0 hM χ hst hC hx hx0] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h.trans (if_congr (inj0 hM χ hst hD hz hz0).eq_iff rfl rfl))
    rw [col_gm hM χ hst hx hx0 hz0, Matrix.of_apply]
  rw [Matrix.inv_eq_left_inv h1]; rfl

include hM hst in
theorem rows_card (hC : IsCl χ st m C) (hD : IsCl χ st m D) (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz : Enu χ st m D z)
    (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) {H : ℤ × B → ℤ × B → ℝ} (hH : ∀ j i, H (z j) (x i) = (Gm χ st m G x z)⁻¹ j i) :
    {b | b ∈ Wn χ m D 0 ∧ ∀ a ∈ Wn χ m C 0, H b a ≤ 0}.ncard = (Finset.univ.filter fun j => ∀ i, (Gm χ st m G x z)⁻¹ j i ≤ 0).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (inj0 hM χ hst hD hz hz0)]
  congr 1
  ext b; constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, rfl⟩ := (img0 hM χ hst hD hz hz0 _).1 h1
    exact ⟨j, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => by rw [← hH]; exact h2 _ ((img0 hM χ hst hC hx hx0 _).2 ⟨i, rfl⟩)⟩), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(img0 hM χ hst hD hz hz0 _).2 ⟨j, rfl⟩, fun a ha => ?_⟩
    obtain ⟨i, rfl⟩ := (img0 hM χ hst hC hx hx0 _).1 ha
    rw [hH]; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2 i

include hM hm hst in

theorem coh (hC : IsCl χ st m C) (hD : IsCl χ st m D) {g : W} (hl : Linked χ st m (fac χ st m C 1 0) (fac χ st m D g 0)) (hG : IsG χ m C D G)
    (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz : Enu χ st m D z) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) :
    (Gm χ st m G x z)⁻¹ * Gm χ st m G x z = 1 ∧ ∀ j, (∀ i, 0 ≤ (Gm χ st m G x z)⁻¹ j i) ∨ ∀ i, (Gm χ st m G x z)⁻¹ j i ≤ 0 := by
  obtain ⟨y, f, h1, -⟩ := fct_ex hM χ (by omega) hst hC 1 0
  obtain ⟨y', f', h2, -⟩ := fct_ex hM χ (by omega) hst hD g 0
  exact (transp χ hM hm hst h1 h2 hl hG hx hz hx0 hz0).2.1

include hM hm hst in
theorem row_iff (hC : IsCl χ st m C) (hD : IsCl χ st m D) {g : W} (hl : Linked χ st m (fac χ st m C 1 0) (fac χ st m D g 0)) (hG : IsG χ m C D G)
    (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz : Enu χ st m D z) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) (k : ℕ) :
    RowNeg χ st m C (fac χ st m D g 0) k ↔ (Finset.univ.filter fun j => ∀ i, (Gm χ st m G x z)⁻¹ j i ≤ 0).card = k := by
  constructor
  · rintro ⟨D', g', G', H, h1, h2, h3, h4, rfl⟩
    obtain ⟨y, f, k1, -⟩ := fct_ex hM χ (by omega) hst hD g 0
    obtain ⟨y', f', k2, -⟩ := fct_ex hM χ (by omega) hst h1 g' 0
    rw [← h2] at k2
    obtain ⟨rfl, -, -⟩ := fct_uniq hM χ (by omega) hst k1 k2
    rw [gm_uniq hM χ hst hC hG h3 hx hz]
    exact (rows_card hM χ hst hC hD hx hx0 hz hz0 (h_inv hM χ hst hC hD hx hx0 hz hz0 fun b hb b' hb' => by rw [h4 b hb b' hb']; congr)).symm
  · rintro rfl
    obtain ⟨h1, -⟩ := coh hM χ hm hst hC hD hl hG hx hx0 hz hz0
    have ix := inj0 hM χ hst hC hx hx0
    have iz := inj0 hM χ hst hD hz hz0
    let H : ℤ × B → ℤ × B → ℝ := fun b a => ∑ j, ∑ i, if z j = b ∧ x i = a then (Gm χ st m G x z)⁻¹ j i else 0
    have hH : ∀ j i, H (z j) (x i) = (Gm χ st m G x z)⁻¹ j i := by
      intro j i
      change (∑ j', ∑ i', if z j' = z j ∧ x i' = x i then (Gm χ st m G x z)⁻¹ j' i' else 0) = _
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i, if_pos ⟨rfl, rfl⟩]
      · intro i' _ h; exact if_neg fun h' => h (ix h'.2)
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro j' _ h; exact Finset.sum_eq_zero fun i' _ => if_neg fun h' => h (iz h'.1)
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨D, g, G, H, hD, rfl, hG, fun b hb b' hb' => ?_, rows_card hM χ hst hC hD hx hx0 hz hz0 hH⟩
    obtain ⟨j, rfl⟩ := (img0 hM χ hst hD hz hz0 _).1 hb
    obtain ⟨j', rfl⟩ := (img0 hM χ hst hD hz hz0 _).1 hb'
    rw [sum0 hM χ hst hC hx hx0]
    have h2 := congrFun (congrFun h1 j) j'
    rw [Matrix.mul_apply, Matrix.one_apply] at h2
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h2.trans ?_)
    · rw [hH, col_gm hM χ hst hx hx0 hz0]
    · by_cases h : j = j'
      · rw [if_pos h, if_pos (by rw [h])]
      · rw [if_neg h, if_neg fun h' => h (iz h')]

include hM hm hst in
/-- the coordinates of the point `Σ_a l_a` in the cone of a linked facet are the sums of the rows of the inverse matrix -/
theorem loc_key (hC : IsCl χ st m C) (hD : IsCl χ st m D) {g : W} (hl : Linked χ st m (fac χ st m C 1 0) (fac χ st m D g 0)) (hG : IsG χ m C D G)
    (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz : Enu χ st m D z) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) {r : Cl → V}
    (hr : ∀ b ∈ Wn χ m D 0, r (cl χ st m b (ρ cs g (lv χ b))) = ∑ a ∈ Wn χ m C 0, colG χ st m C G a b • lv χ a) {σ : Finset Cl} (hσ : (σ : Set Cl) = fac χ st m D g 0)
    (hc : σ.card = Fintype.card B) {c : Cl → ℝ} (hv : ∑ i, lv χ (x i) = ∑ w ∈ σ, c w • r w) :
    (∀ w ∈ σ, c w ≠ 0) ∧ (σ.filter fun w => 0 < c w).card + (Finset.univ.filter fun j => ∀ i, (Gm χ st m G x z)⁻¹ j i ≤ 0).card = Fintype.card B := by
  obtain ⟨h1, h2⟩ := coh hM χ hm hst hC hD hl hG hx hx0 hz hz0
  set P := Gm χ st m G x z with hP
  set w : B → Cl := fun j => cl χ st m (z j) (ρ cs g (lv χ (z j))) with hw
  have himg : σ = Finset.univ.image w := by
    ext v
    rw [← Finset.mem_coe, hσ, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨j, rfl⟩ := (img0 hM χ hst hD hz hz0 _).1 hb
      exact ⟨j, Finset.mem_univ _, rfl⟩
    · rintro ⟨j, -, rfl⟩; exact ⟨z j, (img0 hM χ hst hD hz hz0 _).2 ⟨j, rfl⟩, rfl⟩
  have iw : Function.Injective w := by
    have : Set.InjOn w (Finset.univ : Finset B) := Finset.card_image_iff.1 (by rw [← himg, hc, Finset.card_univ])
    exact fun i j h => this (Finset.mem_coe.2 (Finset.mem_univ _)) (Finset.mem_coe.2 (Finset.mem_univ _)) h
  have hrw : ∀ j, r (w j) = ∑ i, P i j • lv χ (x i) := by
    intro j
    rw [hr _ ((img0 hM χ hst hD hz hz0 _).2 ⟨j, rfl⟩), sum0 hM χ hst hC hx hx0]
    exact Finset.sum_congr rfl fun i _ => by rw [col_gm hM χ hst hx hx0 hz0]
  have hli : LinearIndependent ℝ fun i => lv χ (x i) :=
    (l_li hM χ (Wn_Cmp hM χ hC.1 0)).comp (fun i => (⟨x i, (img0 hM χ hst hC hx hx0 _).2 ⟨i, rfl⟩⟩ : Wn χ m C 0)) fun i j h => inj0 hM χ hst hC hx hx0 (congrArg Subtype.val h)
  have hq : ∀ i, ∑ j, P i j * c (w j) = 1 := by
    have e : ∑ i, (∑ j, P i j * c (w j) - 1) • lv χ (x i) = 0 := by
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
      rw [hv, himg, Finset.sum_image fun i _ j _ h => iw h, sub_eq_zero]
      simp only [hrw, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    exact fun i => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ e i)
  have hcw : ∀ j, c (w j) = ∑ i, P⁻¹ j i := by
    intro j
    have e : P⁻¹.mulVec (P.mulVec fun j => c (w j)) = fun j => c (w j) := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    have e2 : (P.mulVec fun j => c (w j)) = fun _ => 1 := funext hq
    rw [e2] at e
    rw [← congrFun e j]
    simp [Matrix.mulVec, dotProduct]
  have hne : ∀ j, ∃ i, P⁻¹ j i ≠ 0 := by
    intro j
    by_contra h
    push_neg at h
    have := congrFun (congrFun h1 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp [h] at this
  have hs : ∀ j, c (w j) ≠ 0 ∧ (0 < c (w j) ↔ ¬ ∀ i, P⁻¹ j i ≤ 0) := by
    intro j
    obtain ⟨i, hi⟩ := hne j
    rw [hcw]
    rcases h2 j with h | h
    · have h3 : 0 < ∑ i, P⁻¹ j i := Finset.sum_pos' (fun i _ => h i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) (Ne.symm hi)⟩
      exact ⟨h3.ne', ⟨fun _ h' => hi (le_antisymm (h' i) (h i)), fun _ => h3⟩⟩
    · have h3 : ∑ i, P⁻¹ j i < 0 := by
        have := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => P⁻¹ j i) (g := fun _ => (0 : ℝ)) (fun i _ => h i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hi⟩
        simpa using this
      exact ⟨h3.ne, ⟨fun h' => absurd h' (not_lt.2 h3.le), fun h' => absurd h h'⟩⟩
  constructor
  · intro v hv'
    rw [himg] at hv'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
    exact (hs j).1
  · rw [himg, Finset.filter_image, Finset.card_image_of_injective _ iw, ← Finset.card_univ (α := B), ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => 0 < c (w j))]
    congr 2
    refine Finset.filter_congr fun j _ => ?_
    rw [(hs j).2, not_not]

include hM hm hst in
theorem lk_fnum {A : Set Cl} [LinearOrder Cl] {Φ : Finset (Finset Cl)} (h1 : ∀ F : Finset Cl, F ∈ Φ ↔ LkF χ st m A (F : Set Cl)) (j : ℕ) : fnum Φ j = fLk χ st m A j := by
  have hfin : ∀ F, LkF χ st m A F → F.Finite := fun F ⟨A', k1, k2, k3⟩ => (fcs_fin hM χ (by omega) hst k1).subset k3
  unfold fnum fLk
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective]
  congr 1
  ext F; constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
    exact ⟨(h1 c).1 k1, by rw [Set.ncard_coe_finset]; exact k2⟩
  · rintro ⟨k1, k2⟩
    have e : ((hfin F k1).toFinset : Set Cl) = F := (hfin F k1).coe_toFinset
    refine ⟨(hfin F k1).toFinset, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(h1 _).2 (by rw [e]; exact k1), ?_⟩), e⟩
    rw [← Set.ncard_coe_finset, e]; exact k2

include hM hm hst in
theorem lk_pure {A : Set Cl} [LinearOrder Cl] {Φ : Finset (Finset Cl)} (h1 : ∀ F : Finset Cl, F ∈ Φ ↔ LkF χ st m A (F : Set Cl)) : ∀ c ∈ Φ, ∃ σ ∈ tops (Fintype.card B) Φ, c ⊆ σ := by
  intro c hc
  obtain ⟨A', k1, k2, k3⟩ := (h1 c).1 hc
  have k4 := fcs_fin hM χ (by omega) hst k1
  have e : (k4.toFinset : Set Cl) = A' := k4.coe_toFinset
  refine ⟨k4.toFinset, Finset.mem_filter.2 ⟨(h1 _).2 (by rw [e]; exact ⟨A', k1, k2, le_rfl⟩), ?_⟩, fun v hv => k4.mem_toFinset.2 (k3 hv)⟩
  rw [← Set.ncard_coe_finset, e]; exact fcs_card hM χ hm hst k1

attribute [local instance] ordCl in
include hM hm hst in
theorem rowpal : ROWPAL χ st m := by
  intro C hC
  have hm1 : 1 ≤ m := by omega
  obtain ⟨x, hx, hx0⟩ := enu0_ex hM χ hm1 hst hC
  refine ⟨?_, ?_⟩
  · rintro A' ⟨D, g, hD, rfl⟩ hl
    obtain ⟨z, hz, hz0⟩ := enu0_ex hM χ hm1 hst hD
    obtain ⟨G, hG⟩ := G_ex hM χ hm1 hst hC D
    exact ⟨_, (row_iff hM χ hm hst hC hD hl hG hx hx0 hz hz0 _).2 rfl, fun k hk => ((row_iff hM χ hm hst hC hD hl hG hx hx0 hz hz0 _).1 hk).symm⟩
  rintro ⟨r, Φ, hr, hΦ, hF⟩
  set A := fac χ st m C 1 0 with hA
  have hAF : A ∈ Fcs χ st m := fac_mem hM χ hm1 hst hC 1 0
  have hn : Module.finrank ℝ V = Fintype.card B := by simp
  obtain ⟨Cc, hCc⟩ := crd_ex hF (∑ i, lv χ (x i))
  have key : ∀ σ ∈ tops (Fintype.card B) Φ, (∀ w ∈ σ, Cc σ w ≠ 0) ∧ ((σ : Set Cl) ∈ Fcs χ st m ∧ Linked χ st m A (σ : Set Cl)) ∧
      ∀ i ≤ Fintype.card B, ((σ.filter fun w => 0 < Cc σ w).card = Fintype.card B - i ↔ RowNeg χ st m C (σ : Set Cl) i) := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
    have h3 : (σ : Set Cl) ∈ {A' | A' ∈ Fcs χ st m ∧ Linked χ st m A A'} := by
      rw [lk_top hM χ hm hst]; exact ⟨(hΦ σ).1 h1, by rw [Set.ncard_coe_finset]; exact h2⟩
    obtain ⟨⟨D, g, hD, e⟩, hl⟩ := h3
    have hl' := hl
    rw [e] at hl'
    obtain ⟨z, hz, hz0⟩ := enu0_ex hM χ hm1 hst hD
    obtain ⟨G, hG⟩ := G_ex hM χ hm1 hst hC D
    obtain ⟨k1, k2⟩ := loc_key hM χ hm hst hC hD hl' hG hx hx0 hz hz0 (hr D g G hD hl' hG) e h2 (hCc σ (by rw [hn]; exact hσ))
    refine ⟨k1, ⟨⟨D, g, hD, e⟩, hl⟩, fun i hi => ?_⟩
    rw [e, row_iff hM χ hm hst hC hD hl' hG hx hx0 hz hz0]
    omega
  have hcount : ∀ i ≤ Fintype.card B, ({A' | A' ∈ Fcs χ st m ∧ Linked χ st m A A' ∧ RowNeg χ st m C A' i}.ncard : ℤ) = hnum (Fintype.card B) (fLk χ st m A) i := by
    intro i hi
    have hp : ∀ c ∈ Φ, ∃ σ ∈ tops (Module.finrank ℝ V) Φ, c ⊆ σ := by rw [hn]; exact lk_pure hM χ hm hst hΦ
    have h1 := hnum_eq hF hp hCc (fun σ hσ => (key σ (by rw [← hn]; exact hσ)).1) (i := i) (by rw [hn]; exact hi)
    rw [hn] at h1
    rw [← hnum_congr (lk_fnum hM χ hm hst hΦ), h1]
    congr 1
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective]
    congr 1
    ext A'; constructor
    · rintro ⟨k1, k2, k3⟩
      have k4 := fcs_fin hM χ hm1 hst k1
      have e : (k4.toFinset : Set Cl) = A' := k4.coe_toFinset
      have h5 : k4.toFinset ∈ tops (Fintype.card B) Φ :=
        Finset.mem_filter.2 ⟨(hΦ _).2 (by rw [e]; exact ⟨A', k1, k2, le_rfl⟩), by rw [← Set.ncard_coe_finset, e]; exact fcs_card hM χ hm hst k1⟩
      exact ⟨k4.toFinset, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h5, ((key _ h5).2.2 i hi).2 (by rw [e]; exact k3)⟩), e⟩
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
      obtain ⟨-, ⟨k3, k4⟩, k5⟩ := key σ k1
      exact ⟨k3, k4, (k5 i hi).1 k2⟩
  intro i hi
  refine ⟨hcount i hi, ?_⟩
  have h := hcount i hi
  rw [((lksph hM χ hm hst A hAF).2.2.2.1 i hi), ← hcount _ (Nat.sub_le _ _)] at h
  exact_mod_cast h

end Rw

end SMALLROWS

namespace SMALLROWS

open F1 F16 F74 FUSSPL VIII11M

/-- `st` is the map `i ↦ i*` of the nodes: the longest element of `W` (written `F_h`) sends `α_i` to `-α_(i*)`. -/
def STAR {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) : Prop :=
  ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)

/-- **Lemma 2 and Corollary 3 for each complete simplicial fan** in a real space of finite dimension `d` in which each cone lies in a cone with `d` rays: `h_i = h_(d-i)`, and
`f_(d-1) = Σ_(j ≤ d/2) c_(d,j) f_(j-1)`. -/
def DEHNSOMM : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)), F75.IsCompleteFan (⊤ : Submodule ℝ U) r Φ →
    (∀ c ∈ Φ, ∃ σ ∈ Φ, c ⊆ σ ∧ σ.card = Module.finrank ℝ U) →
    (∀ i ≤ Module.finrank ℝ U, hnum (Module.finrank ℝ U) (fnum Φ) i = hnum (Module.finrank ℝ U) (fnum Φ) (Module.finrank ℝ U - i)) ∧
      (fnum Φ (Module.finrank ℝ U) : ℤ) = ∑ j ∈ Finset.range (Module.finrank ℝ U / 2 + 1), cnum (Module.finrank ℝ U) j * (fnum Φ j : ℤ)

/-- `st` is the map `i ↦ i*`. -/
def UNIT_SMALLROWS : Prop :=
  DEHNSOMM ∧ ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃! st, STAR cs χ st) ∧ ∀ st, STAR cs χ st →
      (∀ m : ℕ, 1 ≤ m → ADM χ m) ∧ (∀ m : ℕ, 1 ≤ m → TCUT χ st m) ∧ RAISE χ st ∧ (∀ m : ℕ, 2 ≤ m → LKSPH χ st m) ∧ (∀ m : ℕ, 2 ≤ m → TOTAL χ st m) ∧ FACEPOLY χ st ∧ MIDLEV χ st ∧ (∀ m : ℕ, 2 ≤ m → ROWPAL χ st m)

theorem unitProof_SMALLROWS : UNIT_SMALLROWS := by
  refine ⟨fun U ι _ _ _ _ r Φ hF hp => dehn_sommerville hF fun c hc => ?_, fun B W _ _ M _ _ cs hM χ => ⟨st_ex hM χ, fun st hst => ?_⟩⟩
  · obtain ⟨σ, h1, h2, h3⟩ := hp c hc
    exact ⟨σ, Finset.mem_filter.2 ⟨h1, h3⟩, h2⟩
  · exact ⟨fun m hm => adm hM χ hm hst, fun m hm => tcut hM χ hm hst, raise hM χ hst, fun m hm => lksph hM χ hm hst, fun m hm => total hM χ hm hst, facepoly hM χ hst, midlev hM χ hst, fun m hm => rowpal hM χ hm hst⟩

end SMALLROWS
