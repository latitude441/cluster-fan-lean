/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6ju
public import Library.Steps.P6s3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6PRE

open F1 F16 Classical

/-- `ω_j`: `(ω_j, α_k) = 1/2` if `k = j` and `0` otherwise. -/
noncomputable def fw {B : Type} [Fintype B] (M : CoxeterMatrix B) (j : B) : B →₀ ℝ :=
  Classical.epsilon fun ω : B →₀ ℝ => ∀ k : B, F16.CoxeterMatrix.geometricForm M ω (simpleRoot k) = if k = j then 1 / 2 else 0

/-- `P_{k-1}`: the product of the columns `0, …, k - 1` of the alternating word (column `t`: white for `t` even, black for `t` odd). -/
noncomputable def Pw {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : W :=
  ((List.range k).map (fun t => χ.prod (decide (t % 2 = 1)))).prod

/-- `U_{k-1}`: the same product with the letters of the cluster `C` removed. -/
noncomputable def Uw {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (k : ℕ) : W :=
  ((List.range k).map (fun t => (((Finset.univ.filter (fun j : B => χ.colour j = decide (t % 2 = 1) ∧
      ¬ ∃ b ∈ C, P6V.col χ b = t ∧
        P6V.lpt χ b = CoxeterSystem.geometricRepresentation cs (Pw χ t) (fw M j))).toList).map cs.simple).prod)).prod

/-- The review's (1), first identity (with the letter-label bijection), and (3): `g_a^C = U_s ω_i`. -/
def UNIT_P6PRE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs),
      (∀ a ∈ aPos cs, ∃! j : B, P6V.lpt χ a = CoxeterSystem.geometricRepresentation cs (Pw χ (P6V.col χ a)) (fw M j)) ∧
      ∀ C ∈ P6V.clusters χ, ∀ a ∈ aPos cs, ∀ j : B,
        P6V.lpt χ a = CoxeterSystem.geometricRepresentation cs (Pw χ (P6V.col χ a)) (fw M j) →
        ∀ g : B →₀ ℝ, (∀ c ∈ C, F16.CoxeterMatrix.geometricForm M (P6V.lpt χ c) g = P6V.beta χ a c) →
          g = CoxeterSystem.geometricRepresentation cs (Uw χ C (P6V.col χ a + 1)) (fw M j)

end P6PRE

namespace HXP6PREAux

open F16 P6V P6PRE Classical

variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "G" => F16.CoxeterMatrix.geometricForm M

private theorem fw_pairing (cs : CoxeterSystem M W) (i j : B) :
    G (fw M i) (simpleRoot j) = if j = i then 1 / 2 else 0 := by
  classical
  have hex : ∃ v : B →₀ ℝ, ∀ k : B,
      G v (simpleRoot k) = @ite ℝ (k = i) (Classical.propDecidable _) (1 / 2) 0 := by
    obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
    refine ⟨(1 / 2 : ℝ) • ω i, fun k => ?_⟩
    rw [Glue.geometricForm_comm (M := M), map_smul, hω]
    by_cases h : k = i <;> simp [h]
  have hj := (Classical.epsilon_spec hex) j
  change G (fw M i) (simpleRoot j) =
    @ite ℝ (j = i) (Classical.propDecidable _) (1 / 2) 0 at hj
  by_cases h : j = i <;> simpa [h] using hj

private theorem doubled_fw (cs : CoxeterSystem M W) :
    HXT84.IsFundamentalWeights M (fun i => (2 : ℝ) • fw M i) := by
  intro i j
  rw [map_smul, Glue.geometricForm_comm (M := M) (simpleRoot j), fw_pairing cs]
  by_cases h : j = i <;> norm_num [h]

private theorem fw_injective (cs : CoxeterSystem M W) : Function.Injective (fw M) := by
  intro i j hij
  by_contra hne
  have hi := fw_pairing cs i i
  rw [hij] at hi
  have h := hi.symm.trans (fw_pairing cs j i)
  norm_num [hne] at h

omit [DecidableEq B] [Finite W] in
private theorem white_half_weight (χ : Bicolouring cs) (w : W) (i : B) :
    σ (χ.prod false) ((1 / 2 : ℝ) • σ (χ.prod false * w) ((2 : ℝ) • fw M i)) =
      σ w (fw M i) := by
  rw [map_smul, ← Glue.geometricRepresentation_mul_apply, ← mul_assoc,
    F44.Bridge.prod_mul_self, one_mul, map_smul, smul_smul]
  norm_num

omit [DecidableEq B] in
private theorem col_spec (hirr : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    col χ a ≤ χ.order + 1 ∧ a ∈ lev χ (col χ a) := by
  obtain ⟨hp, hap⟩ := HXT41.levIdx_spec cs hirr χ ha
  rw [HXP6S3Aux.col_eq_at_level hirr hp hap]
  exact ⟨hp, hap⟩

omit [DecidableEq B] [Finite W] in
/-- The library's prefix begins with a white product before column zero. -/
private theorem gLev_bridge (χ : Bicolouring cs) (k : ℕ) :
    HXT84.gLev χ k = χ.prod false * Pw χ k := by
  induction k with
  | zero => simp [HXT84.gLev, Pw]
  | succ k ih =>
    rw [HXT84.gLev, ih]
    have hrange : List.range (k + 1) = List.range k ++ [k] := List.range_succ
    simp only [Pw, hrange, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private theorem lpt_posRoot (χ : Bicolouring cs) (t : ℕ) {i : B}
    (hi : χ.colour i = decide (t % 2 = 1)) :
    lpt χ (HXT84.posRoot cs χ t i) = σ (Pw χ t) (fw M i) := by
  unfold lpt
  rw [HXT84.xv_posRoot cs χ _ (doubled_fw cs) t hi, gLev_bridge]
  exact white_half_weight χ _ i

omit [DecidableEq B] in
private theorem lpt_injective (χ : Bicolouring cs) : Function.Injective (lpt χ) := by
  intro a b hab
  have hx : xv χ a = xv χ b := Glue.geometricRepresentation_apply_injective cs _ hab
  rw [← F44.Bridge.xv_sub cs χ a, ← F44.Bridge.xv_sub cs χ b, hx]

private theorem position_of_label (hirr : IsIrreducible M) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : ∃ i : B, χ.colour i = decide (col χ a % 2 = 1) ∧
      a = HXT84.posRoot cs χ (col χ a) i ∧ lpt χ a = σ (Pw χ (col χ a)) (fw M i) := by
  obtain ⟨hs, has⟩ := col_spec (χ := χ) hirr ha
  obtain ⟨i, hi, hai⟩ := (HXT84.lev_iff_posRoot cs hirr χ hs a).mp has
  exact ⟨i, hi, hai, (congrArg (lpt χ) hai).trans (lpt_posRoot χ _ hi)⟩

theorem unique_position (hirr : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    ∃! i : B, lpt χ a = σ (Pw χ (col χ a)) (fw M i) := by
  obtain ⟨i, _, _, hi⟩ := position_of_label (χ := χ) hirr ha
  refine ⟨i, hi, fun j hj => ?_⟩
  exact fw_injective cs (Glue.geometricRepresentation_apply_injective cs _ (hj.symm.trans hi))

/-- At a position of the correct colour the two deletion predicates agree. -/
private theorem deletion_bridge (hirr : IsIrreducible M) (C : Finset (B →₀ ℝ)) {t : ℕ}
    (ht : t ≤ χ.order + 1) {i : B} (hi : χ.colour i = decide (t % 2 = 1)) :
    HXT84.posRoot cs χ t i ∈ C ↔ ∃ b ∈ C, col χ b = t ∧ lpt χ b = σ (Pw χ t) (fw M i) := by
  have hpt := lpt_posRoot χ t hi
  constructor
  · intro hC
    have hlev := (HXT84.lev_iff_posRoot cs hirr χ ht _).mpr ⟨i, hi, rfl⟩
    exact ⟨_, hC, HXP6S3Aux.col_eq_at_level hirr ht hlev, hpt⟩
  · rintro ⟨b, hb, _, hbl⟩
    have he := lpt_injective χ (hbl.trans hpt.symm)
    simpa only [he] using hb

/-- The two lists of retained letters give the same product because each column commutes. -/
private theorem kept_column_bridge (hirr : IsIrreducible M) (C : Finset (B →₀ ℝ)) {t : ℕ}
    (ht : t ≤ χ.order + 1) (L : List B) (hL : L.Nodup)
    (hmem : ∀ i : B, i ∈ L ↔ χ.colour i = decide (t % 2 = 1) ∧
      ¬ ∃ b ∈ C, col χ b = t ∧ lpt χ b = σ (Pw χ t) (fw M i)) :
    (L.map cs.simple).prod =
      cs.wordProd (HXT84.keptLetters cs χ C t) := by
  classical
  have hn : (HXT84.keptLetters cs χ C t).Nodup :=
    (Finset.nodup_toList _).filter _
  have hp : (HXT84.keptLetters cs χ C t).Perm L := by
    apply (List.perm_ext_iff_of_nodup hn hL).mpr
    intro i
    simp only [hmem, HXT84.keptLetters, List.mem_filter, decide_eq_true_eq, HXT84.mem_blockLetters]
    exact and_congr_right (fun hi => not_congr (deletion_bridge hirr C ht hi))
  have hc : ((HXT84.keptLetters cs χ C t).map cs.simple).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply List.pairwise_of_forall_mem_list
    intro i hi j hj
    exact HXT84.block_comm cs χ t i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
  change (L.map cs.simple).prod = ((HXT84.keptLetters cs χ C t).map cs.simple).prod
  exact ((hp.map cs.simple).prod_eq' hc).symm

private theorem Uw_bridge (hirr : IsIrreducible M) (C : Finset (B →₀ ℝ)) {k : ℕ}
    (hk : k ≤ χ.order + 2) : Uw χ C k = HXT84.keptProd cs χ C 0 k := by
  induction k with
  | zero =>
    rw [HXT84.keptProd_empty cs χ C 0 0 le_rfl]
    rfl
  | succ k ih =>
    rw [HXT84.keptProd_succ cs χ C 0 k (Nat.zero_le k)]
    have hrange : List.range (k + 1) = List.range k ++ [k] := List.range_succ
    simp only [Uw, hrange, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change Uw χ C k * _ = _
    rw [ih (by omega)]
    apply congrArg (HXT84.keptProd cs χ C 0 k * ·)
    apply kept_column_bridge (χ := χ) hirr C (t := k) (by omega)
    · exact Finset.nodup_toList _
    · intro i
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem next_column_fixes_weight (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (t : ℕ) {i : B} (hi : χ.colour i = decide (t % 2 = 1)) :
    σ (cs.wordProd (HXT84.keptLetters cs χ C (t + 1))) (fw M i) = fw M i := by
  have hne : χ.colour i ≠ decide ((t + 1) % 2 = 1) := by
    rw [HXT84.colour_succ, hi]
    cases decide (t % 2 = 1) <;> decide
  unfold CoxeterSystem.wordProd
  apply F44.JvS.list_prod_fix
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
  have hjc := (HXT84.mem_blockLetters cs χ (t + 1) j).mp (List.mem_filter.mp hj).1
  have hji : j ≠ i := fun h => hne (h ▸ hjc)
  rw [Glue.geometricRepresentation_simple_apply, Glue.geometricForm_comm (M := M) (simpleRoot j),
    fw_pairing cs, ite_eq_right hji]
  simp

/-- The next column has the opposite colour, so its retained letters fix this weight. -/
private theorem label_prefix_bridge (hirr : IsIrreducible M) (C : Finset (B →₀ ℝ)) {t : ℕ}
    (ht : t ≤ χ.order + 1) {i : B} (hi : χ.colour i = decide (t % 2 = 1)) :
    σ (χ.prod false) (HXT61.labelY cs χ C t (HXT84.posRoot cs χ t i)) =
      σ (Uw χ C (t + 1)) (fw M i) := by
  change σ (χ.prod false) (HXT84.labelY cs χ C t (HXT84.posRoot cs χ t i)) = _
  rw [HXT84.labelY_posRoot cs hirr χ _ (doubled_fw cs) C ht hi]
  simp only [HXT84.gLev, white_half_weight]
  rw [Uw_bridge hirr C (by omega)]
  by_cases h : t + 1 ≤ χ.order + 1
  · rw [show min (t + 2) (χ.order + 2) = t + 1 + 1 by omega,
      HXT84.keptProd_succ cs χ C 0 (t + 1) (Nat.zero_le _),
      Glue.geometricRepresentation_mul_apply, next_column_fixes_weight χ C t hi]
  · rw [show min (t + 2) (χ.order + 2) = t + 1 by omega]

theorem retained_tests (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) {j : B} (hj : lpt χ a = σ (Pw χ (col χ a)) (fw M j)) :
    ∀ b ∈ C, G (lpt χ b) (σ (Uw χ C (col χ a + 1)) (fw M j)) = beta χ a b := by
  obtain ⟨hs, has⟩ := col_spec (χ := χ) hirr ha
  obtain ⟨i, hi, hai, hil⟩ := position_of_label (χ := χ) hirr ha
  have hij : j = i := fw_injective cs
    (Glue.geometricRepresentation_apply_injective cs _ (hj.symm.trans hil))
  subst j
  have hprefix := label_prefix_bridge hirr C hs hi
  rw [← hai] at hprefix
  intro b hb
  have hbpos := HXT80.mem_aPos_of_isCluster (HXP6S3Aux.mem_clusters_iff.mp hC) hb
  obtain ⟨hq, hbq⟩ := HXT41.levIdx_spec cs hirr χ hbpos
  rw [← hprefix]
  simpa only [lpt, Glue.geometricForm_geometricRepresentation] using
    (HXP6S3Aux.label_pairing_eq_beta hirr hC hb hs hq has hbq)

end HXP6PREAux

theorem P6PRE.unitProof_P6PRE : P6PRE.UNIT_P6PRE := by
  intro B W _ _ M _ _ cs hirr _ χ
  constructor
  · exact fun a ha => HXP6PREAux.unique_position hirr ha
  · intro C hC a ha j hj g hg
    apply HXP6JUAux.eq_of_cluster_pairings hirr hC
    intro b hb
    exact (hg b hb).trans (HXP6PREAux.retained_tests hirr hC ha hj b hb).symm
