/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintSteps
public import Library.Steps.PrintPair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proposition 5.7 along the printed proof, for every `s`

Source: "Cluster parking functions and the doubled cluster fan", Proposition 5.7: two facets are linked if and only if the second element is `g r_s(C, D)`. The proof is by Lemma 5.6.
-/

namespace PRINTTRN

open F1 F16 F74 FUSSPL VIII11M

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

section
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The vector `y^s_C(b) = ∑_{t_a ≥ s} G_ab l_a + ∑_{t_a < s} G_ab γ l_a`; `a` runs over the lifts of `C` with `0 ≤ t_b - t_a ≤ L - 1 = h + 1`. -/
noncomputable def yC [DecidableEq B] [Finite W] (χ : Bicolouring cs) (C : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) (b : ℤ × B) : B →₀ ℝ :=
  ∑ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), G a b • (if s ≤ a.1 then lv χ a else F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ a))

end

/-- **Proposition 5.7 of the print.**

Statement. Let `m = 1`, let `C` and `D` be clusters, given by the sets of the lifts of their labels, let `s` be an integer, and let `d_b = ∑ G_ab d_a` for the lifts `b` of `D`.
There is exactly one element `r = r_s(C, D)` of `W` with `r l_b = y^s_C(b)` for all lifts `b` of `D` in `[s, s + h + 1]`. For all `g, g' ∈ W`, all pairs `(v, v')` with
`v ∈ [C, g]_s` and `v' ∈ [D, g']_s` are linked if and only if `g' = g r_s(C, D)`.

Hand proof (the printed one). Let `f_p` be the elements of the facet `[C, g]_s`, so `f_s = g`, and let `y_a` be its vectors. By Lemma 5.6 (for `m = 1` its condition (3.6) holds for all
clusters) all pairs are linked if and only if `y'_b = f_{T-h-1} l_b` for all lifts `b` of `D`, with `T = t_b`. For `T` in `[s, s + h + 1]` we have `l_b = ∑ G_ab l_a`, because
`l = (1 - γ)⁻¹ d`, so `f_{T-h-1} l_b = ∑ G_ab y_a`. Here `y_a = g l_a` if `t_a ≥ s`, and `y_a = g γ l_a` if `t_a < s`, because the next lift of `a` is in the window. So
`f_{T-h-1} l_b = g y^s_C(b) = g r l_b`. The `l_b` are a basis, so the condition on the window is `g' = g r`. For the other lifts of `D` the condition follows by the shift.
Existence of `r`: for `s = 0` it is the transition element of the release (`FANTRANS.trans_zero`). If `[C, 1]_0` and `[D, r_0]_0` have the elements `f_p` and `f'_p`, then
`r_s = f_s⁻¹ f'_s`.

Fidelity. The facets are the sets of classes `[C, g]_s` of the print (`VIII11M.fac`), and `Linked` is Definition 5.4 for `m = 1`. The print takes the numbers `G_ab` from the lifts of `C`
with `T - h ≤ t_a ≤ T + 1`, here `T - h - 1 ≤ t_a ≤ T`; the coefficients at `T - h - 1` and at `T + 1` are `0`, so the numbers are the same (`PRINTPHASE.phm_one`). The print
writes `f_{T-h-1} l_b` with the elements `C_p`; here the same vector comes from the vectors `y_a`. The existence of `r_s` is Theorem 3.6 of the print; it is not proved along the print here. -/
def UNIT_PRINTTRN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ C D : Set (ℤ × B), IsCl χ st 1 C → IsCl χ st 1 D → (∃ G, IsG χ 1 C D G) ∧ ∀ G, IsG χ 1 C D G → ∀ s : ℤ,
        ∃ r : W, (∀ b ∈ Wn χ 1 D s, F16.CoxeterSystem.geometricRepresentation cs r (lv χ b) = yC χ C G s b) ∧
          (∀ r' : W, (∀ b ∈ Wn χ 1 D s, F16.CoxeterSystem.geometricRepresentation cs r' (lv χ b) = yC χ C G s b) → r' = r) ∧
          ∀ g g' : W, Linked χ st 1 (fac χ st 1 C g s) (fac χ st 1 D g' s) ↔ g' = g * r

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {C D : Set (ℤ × B)} {G : ℤ × B → ℤ × B → ℝ}
  {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ 1

theorem rmul' (g h : W) (v : B →₀ ℝ) : ρ (g * h) v = ρ g (ρ h v) := by rw [map_mul]; rfl

include hM hst in
/-- `f_{T-h-1} l_b = g y^s_C(b)` for a lift `b` of `D` in the window from `s` -/
theorem f_y (hA : Fct χ st 1 C y f A) (hD : IsCl χ st 1 D) (hG : IsG χ 1 C D G) {s : ℤ} {b : ℤ × B} (hb : b ∈ Wn χ 1 D s) :
    ρ (f (b.1 - LL + 1)) (lv χ b) = ρ (f s) (yC χ C G s b) := by
  obtain ⟨hb1, hb2, hb3⟩ := (mem_Wn χ).1 hb
  rw [d_to_l hM χ le_rfl hst (hD.1.pl b hb1) (fun a ha => hA.clu.1.pl a ((mem_Wn χ).1 ha).1) (fun a => G a b) (hG b hb1)]
  unfold yC
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, map_smul, ← hA.el _ a ha]
  obtain ⟨ha1, ha2, ha3⟩ := (mem_Wn χ).1 ha
  congr 1
  by_cases h : s ≤ a.1
  · rw [ite_eq_left h]; exact hA.el s a ((mem_Wn χ).2 ⟨ha1, h, by omega⟩)
  · rw [ite_eq_right h]
    have h1 : (shk χ st 1 1 a).1 = a.1 + LL := by rw [sh_fst']; ring
    have h2 := hA.el s _ ((mem_Wn χ).2 ⟨hA.clu.1.sh a ha1 1, by rw [h1]; omega, by rw [h1]; omega⟩)
    rw [hA.tw a ha1, lv_sh hM χ le_rfl hst, zpow_one, sgv_map] at h2
    have h3 := congrArg (sgv (1 : ℤ)) h2
    simp only [Nat.cast_one, mul_one] at h3
    rwa [sgv_sgv, sgv_sgv] at h3

include hM hst in
/-- the condition of Lemma 5.6 for one lift gives it for the other lifts of the label -/
theorem shift1 (hA : Fct χ st 1 C y f A) (hA' : Fct χ st 1 D y' f' A') {b : ℤ × B} (hb : b ∈ D) (k : ℤ)
    (h : y' (shk χ st 1 k b) = ρ (f ((shk χ st 1 k b).1 - LL + 1)) (lv χ (shk χ st 1 k b))) : y' b = ρ (f (b.1 - LL + 1)) (lv χ b) := by
  obtain ⟨c, hc⟩ := l_span hM χ le_rfl hst hA.clu (b.1 - LL + 1) (lv χ b)
  have h1 : lv χ (shk χ st 1 k b) = ∑ a ∈ Wn χ 1 C (b.1 - LL + 1), c a • lv χ (shk χ st 1 k a) := by
    rw [lv_sh hM χ le_rfl hst, hc, map_sum]
    unfold sgv
    split_ifs
    · exact Finset.sum_congr rfl fun a _ => by rw [lv_sh hM χ le_rfl hst, map_smul]; unfold sgv; rw [ite_eq_left (by assumption)]
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [lv_sh hM χ le_rfl hst, map_smul]; unfold sgv; rw [ite_eq_right (by assumption), smul_neg]
  have h2 : ρ (f ((shk χ st 1 k b).1 - LL + 1)) (lv χ (shk χ st 1 k b)) = sgv ((1 : ℕ) * k) (ρ (f (b.1 - LL + 1)) (lv χ b)) := by
    rw [h1, map_sum, hc, map_sum]
    have h3 : ∀ a ∈ Wn χ 1 C (b.1 - LL + 1), ρ (f ((shk χ st 1 k b).1 - LL + 1)) (c a • lv χ (shk χ st 1 k a)) = c a • sgv ((1 : ℕ) * k) (y a) := fun a ha => by
      obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
      rw [map_smul, ← hA.el _ _ ((mem_Wn χ).2 ⟨hA.clu.1.sh a a1 k, by rw [sh_fst', sh_fst']; linarith, by rw [sh_fst', sh_fst']; linarith⟩), tw_all hM χ hst hA.clu.1 hA.tw a1]
    rw [Finset.sum_congr rfl h3]
    unfold sgv
    split_ifs
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hA.el _ a ha]
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hA.el _ a ha, smul_neg]
  rw [h2, tw_all hM χ hst hA'.clu.1 hA'.tw hb] at h
  have h4 := congrArg (sgv (((1 : ℕ) : ℤ) * k)) h
  rwa [sgv_sgv, sgv_sgv] at h4

include hM hst in
/-- **Proposition 5.7**, for an element with the property of `r_s(C, D)` -/
theorem pairs1 (hC : IsCl χ st 1 C) (hD : IsCl χ st 1 D) (hG : IsG χ 1 C D G) {s : ℤ} {r : W} (hr : ∀ b ∈ Wn χ 1 D s, ρ r (lv χ b) = yC χ C G s b) (g g' : W) :
    Linked χ st 1 (fac χ st 1 C g s) (fac χ st 1 D g' s) ↔ g' = g * r := by
  obtain ⟨y, f, hA, hf⟩ := fct_ex hM χ le_rfl hst hC g s
  obtain ⟨y', f', hA', hf'⟩ := fct_ex hM χ le_rfl hst hD g' s
  have key : ∀ b ∈ Wn χ 1 D s, ρ (f (b.1 - LL + 1)) (lv χ b) = ρ (g * r) (lv χ b) := fun b hb => by
    rw [f_y cs χ hM hst hA hD hG hb, hf, rmul', hr b hb]
  constructor
  · intro h
    refine el_uniq χ hM le_rfl hst hD s fun b hb => ?_
    rw [← key b hb, ← ml2 hM χ le_rfl hst hA hA' h ((mem_Wn χ).1 hb).1, ← hf']
    exact (hA'.el s b hb).symm
  · intro h
    obtain ⟨ω, hω⟩ : ∃ ω, IsFundamentalWeights M ω := F9.Glue.exists_isFundamentalWeights cs
    refine lk_of hM χ le_rfl hst hA hA' (PRINTSTEPS.ml1_one hM χ hω hC.1 hD.1) fun b hb => ?_
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := 1) s b
    have hb' : shk χ st 1 k b ∈ Wn χ 1 D s := (mem_Wn χ).2 ⟨hD.1.sh b hb k, hk⟩
    refine shift1 cs χ hM hst hA hA' hb k ?_
    rw [key _ hb', ← h, ← hf']
    exact hA'.el s _ hb'

include hM hst in
/-- the transition element at `s = 0` -/
theorem r_zero (hC : IsCl χ st 1 C) (hD : IsCl χ st 1 D) (hG : IsG χ 1 C D G) : ∃ r : W, ∀ b ∈ Wn χ 1 D 0, ρ r (lv χ b) = yC χ C G 0 b := by
  obtain ⟨ω, hω⟩ : ∃ ω, IsFundamentalWeights M ω := F9.Glue.exists_isFundamentalWeights cs
  obtain rfl := MLWEAK.om_uniq cs hω
  have hst' := PRINTSTEPS.st_u hM χ hst
  obtain ⟨a, ha, rfl⟩ := (PRINTONE.lifts1 B W M cs hM χ _ hω st hst' C).1 ((MLWEAK.mcl_cl hM χ hst le_rfl C).2 hC)
  obtain ⟨a', ha', rfl⟩ := (PRINTONE.lifts1 B W M cs hM χ _ hω st hst' D).1 ((MLWEAK.mcl_cl hM χ hst le_rfl D).2 hD)
  obtain ⟨P, hP⟩ := PRINTONE.isP_ex cs χ hM ha
  obtain ⟨P', hP'⟩ := PRINTONE.isP_ex cs χ hM ha'
  obtain ⟨G0, -, hG0, -⟩ := PRINTONE.pair_ex cs χ hM ha ha'
  have hL : LL = (χ.order : ℤ) + 2 := PRINTONE.per_one cs χ
  have lvP : ∀ {a : B → B →₀ ℝ} {P : B × ℤ → ℤ × B}, PRINTONE.IsP cs χ a P → ∀ p, lv χ (P p) = ρ (χ.prod false) (FANCHAR.lft χ p.2 (xv χ (a p.1))) := fun hP p => by
    rw [← MLWEAK.ll_lv]; exact MOPOLY.ll_lift cs χ hω (hP p).1 (hP p).2.2
  have sq : χ.prod false * χ.prod false = 1 := HXT190.colour_prod_sq cs χ false
  obtain ⟨r, hr⟩ := FANTRANS.trans_zero cs χ hM ha ha'
  refine ⟨χ.prod false * r * χ.prod false, fun b hb => ?_⟩
  obtain ⟨b1, b2, b3⟩ := (mem_Wn χ).1 hb
  obtain ⟨⟨j, n⟩, rfl⟩ := PRINTONE.P_sur cs χ hM hP' b1
  have lev : ∀ {a : B → B →₀ ℝ}, FANCHAR.Lists χ a → ∀ i, (HXT41.levIdx χ (a i) : ℤ) ≤ χ.order + 1 := fun ha i => by
    exact_mod_cast (F79.Base.spec cs hM χ (HXT80.mem_aPos_of_isCluster ha.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).1
  obtain rfl : n = 0 := by
    have h1 := (hP' (j, n)).2.1
    have h2 := lev ha' j
    unfold FANCHAR.time at h1
    dsimp only at h1
    rw [h1] at b2 b3
    have h4 : (0 : ℤ) ≤ HXT41.levIdx χ (a' j) := Int.natCast_nonneg _
    have h5 : (0 : ℤ) ≤ χ.order := Int.natCast_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  -- the right side, through the vector `b̃`
  let Φ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.linearCombination ℝ fun c => if 0 ≤ c.1 then lv χ c else ρ gg (lv χ c)
  have e0 : ∀ c, Φ (Finsupp.single c 1) = if 0 ≤ c.1 then lv χ c else ρ gg (lv χ c) := fun c => by
    unfold Φ; rw [Finsupp.linearCombination_single, one_smul]
  have hC1 := PRINTONE.lif_mcl1 cs χ hM hω hst' ha
  have e1 : tb χ 1 (MLWEAK.Lfs χ a) G (P' (j, 0)) = PRINTONE.psi P (FANCHAR.eB χ a a' G0 (j, 0)) :=
    VIII11C.tl_uniq cs χ hM hω hC1.1 (PRINTLAW.tb_tl cs χ hG (PRINTONE.P_lif cs χ hP' _)) (PRINTONE.psi_eB_tl cs χ hM hω ha ha' hG0 hP hP' (j, 0))
  have e2 : yC χ (MLWEAK.Lfs χ a) G 0 (P' (j, 0)) = Φ (tb χ 1 (MLWEAK.Lfs χ a) G (P' (j, 0))) := by
    unfold yC tb
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, e0]
  have e3 : Φ (PRINTONE.psi P (FANCHAR.eB χ a a' G0 (j, 0))) = ∑ i, G0 i j • Φ (Finsupp.single (P (i, 0 + FANCHAR.num χ (a i) (a' j))) 1) := by
    unfold FANCHAR.eB
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, PRINTONE.psi_eA]
  rw [e2, e1, e3, lvP hP', rmul', rmul', ← rmul' cs (χ.prod false) (χ.prod false), sq, map_one, FANPAIRS.lft_zero]
  change ρ (χ.prod false) (ρ r (xv χ (a' j))) = _
  rw [hr j (fun i => G0 i j) (PRINTPAIR.win_lift cs χ hM ha ha' hG0 j), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : G0 i j = 0
  · rw [h, mul_zero, zero_smul, zero_smul, map_zero]
  have h1 := PRINTONE.G_top cs χ hM ha ha' hG0 h
  have h2 := lev ha i
  have h3 := lev ha' j
  have h4 : (0 : ℤ) ≤ HXT41.levIdx χ (a i) := Int.natCast_nonneg _
  have h5 : (0 : ℤ) ≤ HXT41.levIdx χ (a' j) := Int.natCast_nonneg _
  rw [map_smul, mul_comm, mul_smul, zero_add, e0, lvP hP, (hP _).2.1]
  congr 1
  unfold FANCHAR.time FANCHAR.num at h1
  unfold F79.winSign FANCHAR.time FANCHAR.num
  dsimp only
  by_cases c1 : (HXT41.levIdx χ (a i) : ℤ) < HXT41.levIdx χ (a' j) - χ.order
  · rw [ite_eq_left c1] at h1; omega
  rw [ite_eq_right c1]
  by_cases c2 : (HXT41.levIdx χ (a i) : ℤ) ≤ HXT41.levIdx χ (a' j) + 1
  · rw [ite_eq_left c2, ite_eq_left (by omega), ite_eq_left (by omega), one_smul, FANPAIRS.lft_zero]
  · rw [ite_eq_right c2, ite_eq_right (by omega), ite_eq_right (by omega)]
    have c3 := FANPAIRS.lft_next cs χ (-1) (xv χ (a i))
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, FANPAIRS.lft_zero] at c3
    rw [← rmul', show χ.prod false * χ.prod true * χ.prod false = χ.prod false * (χ.prod true * χ.prod false) by group, rmul']
    change _ = ρ (χ.prod false) (FANCUTF.gam χ (FANCHAR.lft χ (-1) (xv χ (a i))))
    rw [neg_eq_iff_eq_neg.1 c3.symm, map_neg, neg_one_smul]

end

theorem unitProof_PRINTTRN : UNIT_PRINTTRN := by
  classical
  intro B W _ _ M _ _ cs hM χ st hst C D hC hD
  obtain ⟨ω, hω⟩ : ∃ ω, IsFundamentalWeights M ω := F9.Glue.exists_isFundamentalWeights cs
  refine ⟨VIII11M.G_ex hM χ le_rfl hst hC D, fun G hG s => ?_⟩
  obtain ⟨r0, h0⟩ := r_zero cs χ hM hst hC hD hG
  obtain ⟨y, f, hA, hf⟩ := fct_ex hM χ le_rfl hst hC 1 0
  obtain ⟨y', f', hA', hf'⟩ := fct_ex hM χ le_rfl hst hD r0 0
  have hl : Linked χ st 1 (fac χ st 1 C 1 0) (fac χ st 1 D r0 0) := (pairs1 cs χ hM hst hC hD hG h0 1 r0).2 (one_mul _).symm
  have hr : ∀ b ∈ Wn χ 1 D s, F16.CoxeterSystem.geometricRepresentation cs ((f s)⁻¹ * f' s) (lv χ b) = yC χ C G s b := fun b hb => by
    rw [rmul', ← hA'.el s b hb, ml2 hM χ le_rfl hst hA hA' hl ((mem_Wn χ).1 hb).1, f_y cs χ hM hst hA hD hG hb, ← rmul', inv_mul_cancel, map_one]; rfl
  refine ⟨_, hr, fun r' hr' => el_uniq χ hM le_rfl hst hD s fun b hb => by rw [hr b hb, hr' b hb], fun g g' => pairs1 cs χ hM hst hC hD hG hr g g'⟩

end PRINTTRN
