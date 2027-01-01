/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base016.Glue
public import Library.Base044.Main
public import Library.Base044.OptApi
public import Library.Base044.Vert
public import Library.Base044.Bridge
public import Library.Base048.Levels
public import Library.Base048.EdgeAux
public import Library.Base048.XApi
public import Library.Base049.Main
public import Library.Base049.C1Api

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT198

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `h = χ.order`, and `0` if there is none.  On `aPos` it is THE
level of `a` (`levIdx_spec`, `levIdx_eq`). -/
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

/-- the level index read in `ℤ/2(h+2)`, i.e. `ζ(a) = exp(iπ levIdx(a)/(h+2))`
(`k(R^m(-α_i)) = 2m`, `k(R^m(α_j)) = 2m+1`; `k(α_i) = h` for `i` white, `k(-α_j) = h+1` for `j` black). -/
noncomputable def kDec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    ZMod (2 * (χ.order + 2)) :=
  (levIdx χ a : ZMod (2 * (χ.order + 2)))

end Witness

-- `end Inputs3`.
section Inputs3

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
for almost positive roots `a`, `b` with `k_a > k_b`, `a ∥ b ⟺ ω(b, a) = B(b, x_a) = 0`.  (Its `⟸` is used here.) -/
def EulerCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, levIdx χ b < levIdx χ a →
    (Compat χ a b ↔ F16.CoxeterMatrix.geometricForm M b (xv χ a) = 0)

end Inputs3

section Named

def EulerCompatAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, EulerCompat cs χ

end Named

section Go

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma levelsL1_to48 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (h : F44.LevelsL1 χ) : F48.LevelsL1 χ := by
  unfold F44.LevelsL1 at h
  unfold F48.LevelsL1
  exact h

open Classical in
/-- On an almost positive root the level index is a real level, at most `h + 1`. -/
lemma levIdx_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    a ∈ lev χ (levIdx χ a) ∧ levIdx χ a ≤ χ.order + 1 := by
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have hex : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i := (hL.2.1 a ha).exists
  unfold levIdx
  rw [dite_eq_left hex]
  exact ⟨(Nat.find_spec hex).2, (Nat.find_spec hex).1⟩

/-- A colour class product sends each simple root of that colour to its negative. -/
lemma sigma_colour_simple [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod (χ.colour t)) (simpleRoot t) =
      -simpleRoot t := by
  rw [F44.Bridge.prod_apply, Finset.sum_eq_single t]
  · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one]
    conv_lhs =>
      lhs
      rw [← one_smul ℝ (simpleRoot t)]
    rw [← sub_smul]
    have h12 : ((1 : ℝ) - 2) = -1 := by norm_num
    rw [h12]
    exact neg_one_smul ℝ (simpleRoot t)
  · intro k hk hkt
    have hcol : χ.colour k = χ.colour t := (Finset.mem_filter.mp hk).2
    rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkt hcol, mul_zero, zero_smul]
  · intro ht
    exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)).elim

/-- `c = c_b c_w` is inverted by swapping the two involutions. -/
lemma cox_inv_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (χ.prod true * χ.prod false)⁻¹ = χ.prod false * χ.prod true := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ true),
    inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ false)]

/-- `B(α_i, x_{R a}) = -a_i / 2` when `i` is black and `R a = σ(c) a`. -/
lemma black_form [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i : B) (hi : χ.colour i = true) (a : B →₀ ℝ)
    (hsig : Rphi χ a =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Rphi χ a)) = -(a i / 2) := by
  rw [hsig, F48.XApi.xv_cox]
  have hact : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹
        (simpleRoot i) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) := by
    rw [cox_inv_eq cs χ, F16.Glue.geometricRepresentation_mul_apply]
    have hsame := sigma_colour_simple cs χ i
    rw [hi] at hsame
    rw [hsame, map_neg]
  have hpull := F16.Glue.geometricForm_geometricRepresentation cs
      ((χ.prod true * χ.prod false)⁻¹) (simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a))
  rw [F16.Glue.geometricRepresentation_inv_apply_apply] at hpull
  rw [← hpull, hact, map_neg, LinearMap.neg_apply, (F44.form_xv cs χ a).2 i hi]

end Go

section Euler

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- an almost
positive `a` is compatible with `-α_j` iff `B(-α_j, x_a) = 0` (both sides say `a_j = 0`). -/
theorem euler_level0 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : B)
    (hj : χ.colour j = false) :
    ∀ a ∈ aPos cs, (Compat χ a (-simpleRoot j) ↔
      F16.CoxeterMatrix.geometricForm M (-simpleRoot j) (xv χ a) = 0) := by
  intro a ha
  have hneg : (-simpleRoot j : B →₀ ℝ) ∈ aPos cs :=
    (F16.mem_aPos cs (-simpleRoot j)).2 (Or.inr ⟨j, rfl⟩)
  have hcompat : Compat χ a (-simpleRoot j) ↔ a j = 0 :=
    ((F49.compat_c1 cs χ).1 a ha (-simpleRoot j) hneg).trans
      (F49.C1Api.compat_neg_simple cs χ j a ha)
  rw [hcompat, map_neg, LinearMap.neg_apply, (F44.form_xv cs χ a).1 j hj]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have hdiv : a j / 2 = 0 := neg_eq_zero.mp h
    rcases div_eq_zero_iff.mp hdiv with h0 | h2
    · exact h0
    · exact absurd h2 (by norm_num : (2 : ℝ) ≠ 0)

/-- if `R a = σ(c) a`
for an almost positive `a`, then `R a` is compatible with `α_i` iff `B(α_i, x_{R a}) = 0` (both sides say `a_i = 0`). -/
theorem euler_level1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (i : B) (hi : χ.colour i = true) :
    ∀ a ∈ aPos cs, Rphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a →
      (Compat χ (Rphi χ a) (simpleRoot i) ↔
        F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Rphi χ a)) = 0) := by
  intro a ha hsig
  have hneg : (-simpleRoot i : B →₀ ℝ) ∈ aPos cs :=
    (F16.mem_aPos cs (-simpleRoot i)).2 (Or.inr ⟨i, rfl⟩)
  have hL := levelsL1_to48 χ (F44.OptApi.levelsL1_at cs hM χ)
  have hswap := F48.EdgeAux.compat_Rphi_iff cs χ hL ha hneg
  rw [F44.Vert.rphi_black χ hi] at hswap
  have hcompat : Compat χ (Rphi χ a) (simpleRoot i) ↔ a i = 0 :=
    hswap.trans (((F49.compat_c1 cs χ).1 a ha (-simpleRoot i) hneg).trans
      (F49.C1Api.compat_neg_simple cs χ i a ha))
  rw [hcompat, black_form cs χ i hi a hsig]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have hdiv : a i / 2 = 0 := neg_eq_zero.mp h
    rcases div_eq_zero_iff.mp hdiv with h0 | h2
    · exact h0
    · exact absurd h2 (by norm_num : (2 : ℝ) ≠ 0)

/-- an almost positive
root `a` of level index `≥ 2` is `R a'` for an almost positive `a'` of level index two less, and on `a'` the map `R`
is the linear `σ(c)` (`a'` lies below level `h`). -/
theorem rphi_pre [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, 2 ≤ levIdx χ a → ∃ a' ∈ aPos cs, levIdx χ a' + 2 = levIdx χ a ∧ Rphi χ a' = a ∧
      Rphi χ a' = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a' := by
  intro a ha hk
  have hL := levelsL1_to48 χ (F44.OptApi.levelsL1_at cs hM χ)
  obtain ⟨hmem, hle⟩ := levIdx_mem cs hM χ ha
  have hcancel : levIdx χ a - 2 + 2 = levIdx χ a := Nat.sub_add_cancel hk
  have himg := F44.OptApi.l1_image_lev cs χ (levIdx χ a - 2)
  rw [hcancel] at himg
  have haimg : a ∈ Rphi χ '' lev χ (levIdx χ a - 2) := by
    rw [himg]
    exact hmem
  obtain ⟨a', ha'lev, hr⟩ := (Set.mem_image _ _ _).mp haimg
  have hle' : levIdx χ a - 2 ≤ χ.order + 1 := by omega
  have ha' : a' ∈ aPos cs := F48.Levels.mem_aPos_of_mem_lev cs χ hL hle' ha'lev
  obtain ⟨hmem', hle''⟩ := levIdx_mem cs hM χ ha'
  have hidx : levIdx χ a' = levIdx χ a - 2 :=
    F48.Levels.lev_unique cs χ hL hle'' hle' hmem' ha'lev
  have hbound : levIdx χ a - 2 + 2 ≤ χ.order + 1 := by
    rw [hcancel]
    exact hle
  have hsig := F48.Levels.Rphi_eq_of_mem_lev cs χ hL hbound ha'lev
  refine ⟨a', ha', ?_, hr, hsig⟩
  omega

theorem eulerCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    EulerCompat cs χ := by
  unfold EulerCompat
  intro a ha b hb hlt
  suffices key : ∀ n a b, a ∈ aPos cs → b ∈ aPos cs → levIdx χ b = n →
      levIdx χ b < levIdx χ a →
      (Compat χ a b ↔ F16.CoxeterMatrix.geometricForm M b (xv χ a) = 0) from
    key (levIdx χ b) a b ha hb rfl hlt
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih a b ha hb hn hlt
  have hL := levelsL1_to48 χ (F44.OptApi.levelsL1_at cs hM χ)
  have hbmem : b ∈ lev χ n := by
    have h := (levIdx_mem cs hM χ hb).1
    rwa [hn] at h
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_zero_iff χ b).1 hbmem
    exact euler_level0 cs χ j hj a ha
  · by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨i, hi, rfl⟩ := (F48.Levels.mem_lev_one_iff χ b).1 hbmem
      have h2 : 2 ≤ levIdx χ a := by omega
      obtain ⟨a', ha', _hia, hRa, hsa⟩ := rphi_pre cs hM χ a ha h2
      rw [← hRa]
      exact euler_level1 cs hM χ i hi a' ha' hsa
    · have hk : 2 ≤ levIdx χ b := by
        rw [hn]
        omega
      have hka : 2 ≤ levIdx χ a := by omega
      obtain ⟨a', ha', hia, hRa, hsa⟩ := rphi_pre cs hM χ a ha hka
      obtain ⟨b', hb', hib, hRb, hsb⟩ := rphi_pre cs hM χ b hb hk
      have hlt' : levIdx χ b' < levIdx χ a' := by omega
      have ih' := ih (levIdx χ b') (by omega) a' b' ha' hb' rfl hlt'
      rw [← hRa, ← hRb, F48.EdgeAux.compat_Rphi_iff cs χ hL ha' hb', ih', hsb, hsa,
        F48.XApi.xv_cox, F16.Glue.geometricForm_geometricRepresentation]

end Euler

theorem eulerCompatAll : EulerCompatAll := by
  unfold EulerCompatAll
  intro B W _ _ M _ _ cs hM χ
  exact eulerCompat cs hM χ

end HXT198
