/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2t1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2BLK

open Finset F1 F16

/-- (A) the lists `B_1, …, B_h` are disjoint and repetition-free. -/
def BLOCKS_A {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Prop :=
  ((List.range' 1 (P2L2.hC χ)).flatMap (P2L2.blk χ)).Nodup

/-- (B) they contain every reflection (and only reflections). -/
def BLOCKS_B {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Prop :=
  ∀ t : W, t ∈ (List.range' 1 (P2L2.hC χ)).flatMap (P2L2.blk χ) ↔ cs.IsReflection t

/-- (C) `N = n h / 2`, written `2 N = n h`. -/
def BLOCKS_C {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Prop :=
  2 * {t : W | cs.IsReflection t}.ncard = Fintype.card B * P2L2.hC χ

/-- (D) `B_(i + h) = B_i` as sets, every `i ≥ 0`. -/
def BLOCKS_D {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Prop :=
  ∀ (i : ℕ) (t : W), t ∈ P2L2.blk χ (i + P2L2.hC χ) ↔ t ∈ P2L2.blk χ i

def BLOCKS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      BLOCKS_A χ ∧ BLOCKS_B χ ∧ BLOCKS_C χ ∧ BLOCKS_D χ

def UNIT_P2BLK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      BLOCKS_A χ ∧ BLOCKS_B χ

end P2BLK

namespace HXP2BLKAux

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

set_option maxHeartbeats 4000000

omit [Fintype W] [DecidableEq W] in
open P2L2 in
private theorem block_after (χ : F16.Bicolouring cs) (n : ℕ) :
    blk χ (n + 1) = ((Finset.univ.filter (fun i => χ.colour i = decide (Odd n))).toList).map
      (fun i => F9.altProd (χ.prod false) (χ.prod true) n * cs.simple i *
        (F9.altProd (χ.prod false) (χ.prod true) n)⁻¹) := by
  classical
  have hs (b : Bool) : χ.prod b * χ.prod b = 1 :=
    F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) b
  have hi (b : Bool) : (χ.prod b)⁻¹ = χ.prod b := inv_eq_of_mul_eq_one_right (hs b)
  have hg : (PRINTBR.coxC χ)⁻¹ = χ.prod false * χ.prod true := by
    simp [PRINTBR.coxC, hi]
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [blk, F9.altProd]
  | one =>
    rw [show decide (Odd 1) = true by decide, F9.Word.altProd_one]
    simp only [blk, List.map_map]
    apply List.map_congr_left
    intro i hmem
    have hc : χ.colour i = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have hcomm : Commute (cs.simple i) (χ.prod true) := by
      unfold F16.Bicolouring.prod
      apply Finset.noncommProd_commute
      intro j hj
      exact χ.comm i j (hc.trans (Finset.mem_filter.mp hj).2.symm)
    have hsimp : χ.prod true * cs.simple i * χ.prod true = cs.simple i := by
      rw [← hcomm.eq, mul_assoc, hs, mul_one]
    change (PRINTBR.coxC χ)⁻¹ * cs.simple i * PRINTBR.coxC χ = _
    calc
      _ = χ.prod false * (χ.prod true * cs.simple i * χ.prod true) * χ.prod false := by
        rw [hg, PRINTBR.coxC]
        group
      _ = _ := by rw [hsimp, hi]
  | more n ih _ =>
    have ha : F9.altProd (χ.prod false) (χ.prod true) (n + 2) =
        (PRINTBR.coxC χ)⁻¹ * F9.altProd (χ.prod false) (χ.prod true) n := by
      rw [hg]
      simp [F9.altProd, mul_assoc]
    have hp : Odd (n + 2) ↔ Odd n := by simp [Nat.odd_iff]
    rw [show blk χ (n + 2 + 1) = (blk χ (n + 1)).map
      (fun t => (PRINTBR.coxC χ)⁻¹ * t * PRINTBR.coxC χ) by rfl, ih, List.map_map, ha]
    simp only [hp]
    apply List.map_congr_left
    intro i _
    dsimp
    group

omit [Fintype B] [Fintype W] [DecidableEq W] in
private theorem complement_below_iff (p g : W) :
    PRINTBR.absOrd cs (p⁻¹ * g) g ↔ PRINTBR.absOrd cs p g := by
  have hc : PRINTBR.reflLen cs ((p⁻¹ * g)⁻¹ * g) = PRINTBR.reflLen cs p := by
    convert HXPRINTBR.reflLen_conj cs g⁻¹ p using 2
    group
  unfold PRINTBR.absOrd
  rw [hc, Nat.add_comm]

omit [Fintype B] [Fintype W] [DecidableEq W] in
private theorem one_of_len_zero {x : W} (hx : PRINTBR.reflLen cs x = 0) : x = 1 := by
  obtain ⟨l, hl, _, hp⟩ := F9.Carter.exists_list_reflLength cs x
  have hzero : l.length = 0 := hl.trans hx
  simpa [List.length_eq_zero_iff.mp hzero] using hp.symm

private noncomputable def blockPeriod (χ : F16.Bicolouring cs) : List W :=
  (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j + 1))

private def pick {α : Type} [DecidableEq α] (v : α → W) (l : List α) (f : Finset α) : W :=
  ((l.filter (fun k => decide (k ∈ f))).map v).prod

private def positionProd (rev : List W) (l : List (Fin rev.length)) : W :=
  (l.map rev.get).prod

private def HasRootCoordinates (cs : CoxeterSystem M W) (rev : List W) (γ : W) : Prop :=
  ∃ (β : Fin rev.length → B →₀ ℝ) (F : Fin rev.length → (B →₀ ℝ) →ₗ[ℝ] ℝ),
    (∀ i, F9.IsPosRootOf cs (rev.get i) (β i)) ∧ (∀ i, F i (β i) = 1) ∧
    (∀ i j, i < j → F i (β j) ≤ 0) ∧
    (∀ i z, z ∈ PRINTBR.movSp cs ((rev.get i)⁻¹ * γ) → F i z = 0)

/-- The period labels a reduced word for the longest element. That word is a prefix
of repetitions of a Coxeter word for the inverse bipartite element. -/
private theorem period_word (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    ∃ S base extra : List B, cs.IsReduced S ∧ blockPeriod χ = cs.leftInvSeq S ∧
      cs.wordProd S = F9.longest cs Set.univ ∧ base.Nodup ∧
      cs.wordProd base = (PRINTBR.coxC χ)⁻¹ ∧
      S ++ extra = (List.replicate (P2L2.hC χ) base).flatten := by
  classical
  let h := P2L2.hC χ
  let A := F9.altProd (χ.prod false) (χ.prod true)
  let γ := (PRINTBR.coxC χ)⁻¹
  let χ26 : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let simpleBlock (n : ℕ) := F26.classList χ26 (decide (Odd n))
  let simpleWord (n : ℕ) := (List.range n).flatMap simpleBlock
  have wordStep (n : ℕ) : simpleWord (n+1) = simpleWord n ++ simpleBlock n := by
    simp [simpleWord, List.range_succ]
  have wordPrefix (n : ℕ) : cs.wordProd (simpleWord n) = A n := by
    induction n with
    | zero => simp [simpleWord, A]
    | succ n ih =>
      rcases Nat.even_or_odd n with he | ho
      ·
        rw [wordStep, cs.wordProd_append, ih]
        change _ = F9.altProd _ _ (n+1)
        rw [F9.Word.altProd_succ_right, ite_eq_left he]
        congr 1
        simp only [simpleBlock, Nat.not_odd_iff_even.mpr he, decide_false]
        exact (F26.Glue.prod_eq_wordProd_classList χ26 false).symm
      ·
        rw [wordStep, cs.wordProd_append, ih]
        change _ = F9.altProd _ _ (n+1)
        rw [F9.Word.altProd_succ_right, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
        congr 1
        simp only [simpleBlock, ho, decide_true]
        exact (F26.Glue.prod_eq_wordProd_classList χ26 true).symm
  have invAppend (l r : List B) :
      cs.leftInvSeq (l++r) = cs.leftInvSeq l ++ (cs.leftInvSeq r).map (MulAut.conj (cs.wordProd l)) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.cons_append, CoxeterSystem.leftInvSeq, ih, List.map_append, List.map_map,
        List.cons.injEq, true_and, List.append_cancel_left_eq, CoxeterSystem.wordProd_cons]
      apply List.map_congr_left
      intro t _
      simp [MulAut.conj_apply, mul_assoc]
  have invClass (l : List B) (b : Bool) (hc : ∀ i ∈ l, χ.colour i = b) :
      cs.leftInvSeq l = l.map cs.simple := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [CoxeterSystem.leftInvSeq, List.map_cons, List.cons.injEq, true_and,
        ih (fun j hj => hc _ (List.mem_cons_of_mem _ hj)), List.map_map]
      apply List.map_congr_left
      intro j hj
      have hij := χ.comm i j ((hc _ List.mem_cons_self).trans (hc _ (List.mem_cons_of_mem _ hj)).symm)
      change cs.simple i * cs.simple j * (cs.simple i)⁻¹ = cs.simple j
      rw [hij.eq, mul_inv_cancel_right]
  have wordLabels (n : ℕ) : cs.leftInvSeq (simpleWord n) =
      (List.range n).flatMap (fun j => P2L2.blk χ (j+1)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [wordStep, invAppend, ih, wordPrefix, List.range_succ]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_cancel_left_eq]
      rw [invClass (simpleBlock n) (decide (Odd n)) (fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2), List.map_map, block_after]
      rfl
  let S := simpleWord h
  have seqEq (n : ℕ) (e : Bool) :
      (List.range n).flatMap (fun j => F26.classList χ26 (if Odd j then !e else e)) =
        F26.awList χ26 e n := by
    induction n generalizing e with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, F26.Glue.awList_succ, ← ih (!e)]
      simp only [Nat.not_odd_zero, ite_false, List.append_cancel_left_eq]
      apply List.flatMap_congr
      intro j _
      by_cases hj : Odd j
      · simp [hj, Nat.not_odd_iff_even.mpr hj.add_one]
      · simp [hj, (Nat.not_odd_iff_even.mp hj).add_one]
  have hsred : cs.IsReduced S := by
    have heq : S = F26.awList χ26 false h := by
      apply Eq.trans _ (seqEq h false)
      apply List.flatMap_congr
      intro j _
      by_cases hj : Odd j <;> simp [simpleBlock, hj]
    rw [heq]
    exact F26.hred cs hirr χ26 false
  let base := F26.classList χ26 false ++ F26.classList χ26 true
  have baseProd : cs.wordProd base = γ := by
    change cs.wordProd (_++_) = (χ.prod true * χ.prod false)⁻¹
    rw [cs.wordProd_append, ← F26.Glue.prod_eq_wordProd_classList,
      ← F26.Glue.prod_eq_wordProd_classList, mul_inv_rev, HXPRINTBR.prod_inv_self, HXPRINTBR.prod_inv_self]
    rfl
  have baseNd : base.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨F26.Glue.nodup_classList _ _, F26.Glue.nodup_classList _ _, ?_⟩
    intro i hi ht
    exact Bool.false_ne_true (((F26.Glue.mem_classList _ _ _).mp hi).symm.trans
      ((F26.Glue.mem_classList _ _ _).mp ht))
  have doubled (n : ℕ) : simpleWord (n*2) = (List.replicate n base).flatten := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.succ_mul, wordStep (n*2+1), wordStep (n*2), ih, List.replicate_succ', List.flatten_append]
      have he : Even (n*2) := even_two.mul_left n
      simp [simpleBlock, Nat.not_odd_iff_even.mpr he, he.add_one, base, List.append_assoc]
  have whole : ∃ extra, S ++ extra = (List.replicate h base).flatten := by
    rw [← doubled, Nat.mul_two]
    change ∃ extra, _ ++ extra = (List.range (h+h)).flatMap simpleBlock
    rw [List.range_add, List.flatMap_append]
    exact ⟨_,rfl⟩
  obtain ⟨extra, hExt⟩ := whole
  refine ⟨S, base, extra, hsred, (wordLabels h).symm, ?_, baseNd, baseProd, hExt⟩
  exact (wordPrefix h).trans (F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)).2

private theorem period_reflections (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (t : W) :
    t ∈ (blockPeriod χ).reverse ↔ cs.IsReflection t := by
  obtain ⟨S, _, _, _, lab, hw, _, _, _⟩ := period_word χ hirr
  rw [List.mem_reverse, lab]
  constructor
  · exact cs.isReflection_of_mem_leftInvSeq S
  · intro ht
    apply F2.CoxParabolic.mem_leftInvSeq_of_isLeftInversion
    rw [hw]
    exact ⟨ht, lt_of_le_of_ne ((F9.Glue.longest_univ_spec cs).2.2.2.1 _)
      (ht.length_mul_right_ne (F9.longest cs Set.univ))⟩

end HXP2BLKAux

open Classical in
theorem P2BLK.unitProof_P2BLK : P2BLK.UNIT_P2BLK := by
  intro B W _ _ _ _ _ M cs χ hirr
  have period_eq : (List.range' 1 (P2L2.hC χ)).flatMap (P2L2.blk χ) = HXP2BLKAux.blockPeriod χ := by
    simp only [HXP2BLKAux.blockPeriod, List.range'_eq_map_range, List.flatMap_map]
    exact List.flatMap_congr fun j _ => congrArg (P2L2.blk χ) (Nat.add_comm 1 j)
  refine ⟨?_, ?_⟩
  · unfold P2BLK.BLOCKS_A
    rw [period_eq]
    obtain ⟨S, base, extra, hS, lab, -⟩ := HXP2BLKAux.period_word χ hirr
    rw [lab]
    exact hS.nodup_leftInvSeq
  · intro t
    rw [period_eq]
    have h := HXP2BLKAux.period_reflections χ hirr t
    rwa [List.mem_reverse] at h
