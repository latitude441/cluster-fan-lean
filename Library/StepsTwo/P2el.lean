/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Printbr
public import Library.StepsTwo.P2layer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L2

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

end Defs

end P2L2

namespace P2L3

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

end Defs

end P2L3

namespace HXP2L3Aux

open P2L2 P2L3

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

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

private theorem period_altProd (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ) :
    F9.altProd (χ.prod false) (χ.prod true) (m * hC χ) = F9.longest cs Set.univ ^ m := by
  have haw := F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)
  change (F9.altProd (χ.prod true) (χ.prod false) (hC χ) = _) ∧
    (F9.altProd (χ.prod false) (χ.prod true) (hC χ) = _) at haw
  induction m with
  | zero => simp [F9.altProd]
  | succ m ih =>
    rw [Nat.succ_mul, F9.Word.altProd_add, ih, pow_succ]
    by_cases he : Even (m * hC χ)
    · simp only [ite_eq_left he, haw.2]
    · simp only [ite_eq_right he, haw.1]

theorem mem_last_block (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ) (t : W) :
    t ∈ blk χ (m * hC χ + 1) ↔ ∃ i : B, χ.colour i = false ∧ cs.simple i = t := by
  classical
  let w := F9.longest cs Set.univ
  let opp := F9.opp cs Set.univ
  have hs : w * w = 1 := (F9.Glue.longest_univ_spec cs).2.2.1
  have hi : w⁻¹ = w := inv_eq_of_mul_eq_one_right hs
  have heven (q : ℕ) : w ^ (2 * q) = 1 := by rw [pow_mul, pow_two, hs, one_pow]
  have hconj (i : B) : w * cs.simple i * w = cs.simple (opp i) :=
    (F9.Glue.opp_univ_spec cs).2.1 i
  have hop : Function.Involutive opp := (F9.Glue.opp_univ_spec cs).1
  have hcc := F9.lemmaCC cs hirr (F16.Glue.toF9 χ)
  rw [block_after, period_altProd χ hirr]
  change t ∈ (Finset.univ.filter _).toList.map (fun i => w ^ m * cs.simple i * (w ^ m)⁻¹) ↔ _
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.even_or_odd m with hm | hm
  · have hodd := Nat.not_odd_iff_even.2 (hm.mul_right (hC χ))
    obtain ⟨q, hq⟩ := hm
    have hw : w ^ m = 1 := by rw [show m = 2 * q by omega, heven]
    simp [hodd, hw]
  · have hw : w ^ m = w := by
      obtain ⟨q, hq⟩ := hm
      rw [hq, pow_succ, heven, one_mul]
    have hcol (i : B) : χ.colour i = decide (Odd (m * hC χ)) ↔ χ.colour (opp i) = false := by
      rcases Nat.even_or_odd (hC χ) with he | ho
      · have hkeep : χ.colour (opp i) = χ.colour i := hcc.1.mp he i
        simp [hkeep, Nat.not_odd_iff_even.2 (he.mul_left m)]
      · have hflip : χ.colour (opp i) ≠ χ.colour i := hcc.2.1.mp ho i
        have hodd := hm.mul ho
        cases hh : χ.colour (opp i) <;> cases hh' : χ.colour i <;> simp_all
    simp only [hw, hi, hconj, hcol]
    constructor
    · rintro ⟨i, hc, he⟩
      exact ⟨opp i, hc, he⟩
    · rintro ⟨i, hc, rfl⟩
      exact ⟨opp i, by simpa only [hop i] using hc, by rw [hop i]⟩

/-- Every endpoint reflection is simple, including after an odd number of blocks in a period. -/
theorem endRefl_subset_range (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ)
    (f : Finset (Fin (word χ m).length)) : endRefl χ m f ⊆ Set.range cs.simple := by
  rintro _ ⟨k, _, hpos, rfl⟩
  have hk := (word χ m).get_mem k
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hk
  obtain ⟨t, ht, hpair⟩ := List.mem_map.mp hb
  have hb' : b = ((word χ m).get k).1 := congrArg Prod.fst hpair
  have ht' : t = ((word χ m).get k).2 := congrArg Prod.snd hpair
  rw [← ht']
  rcases hpos with h | h
  · rw [hb'.trans h] at ht
    obtain ⟨i, _, hi⟩ := List.mem_map.mp ht
    exact ⟨i, hi⟩
  · rw [hb'.trans h] at ht
    obtain ⟨i, _, hi⟩ := (mem_last_block χ hirr m t).1 ht
    exact ⟨i, hi⟩

private theorem block_nodup (χ : F16.Bicolouring cs) (n : ℕ) : (blk χ n).Nodup := by
  classical
  induction n using Nat.twoStepInduction with
  | zero => exact (Finset.nodup_toList _).map (F2.CoxGeom.CoxeterSystem.simple_injective cs)
  | one => exact (Finset.nodup_toList _).map (F2.CoxGeom.CoxeterSystem.simple_injective cs)
  | more n ih _ =>
    apply ih.map
    intro a b h
    exact mul_left_cancel (mul_right_cancel h)

private theorem word_nodup (χ : F16.Bicolouring cs) (m : ℕ) : (word χ m).Nodup := by
  unfold word
  apply List.nodup_flatMap.2
  constructor
  · intro n _
    exact (block_nodup χ n).map (fun _ _ h => congrArg Prod.snd h)
  · apply List.nodup_range.imp
    intro a b hab z ha hb
    obtain ⟨s, _, hs⟩ := List.mem_map.mp ha
    obtain ⟨t, _, ht⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.fst (hs.trans ht.symm))

private theorem mem_word_pair (χ : F16.Bicolouring cs) (m b : ℕ) (t : W) :
    (b, t) ∈ word χ m ↔ b < m * hC χ + 2 ∧ t ∈ blk χ b := by
  simp [word, List.mem_flatMap, and_assoc]

private def boundary {χ : F16.Bicolouring cs} {m : ℕ} (k : Fin (word χ m).length) : Prop :=
  ((word χ m).get k).1 = 0 ∨ ((word χ m).get k).1 = m * hC χ + 1

private theorem exists_site (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ) (i : B) :
    ∃ k, (word χ m).get k = (if χ.colour i then 0 else m * hC χ + 1, cs.simple i) := by
  apply List.mem_iff_get.1
  cases hc : χ.colour i
  · exact (mem_word_pair χ m _ _).2 ⟨by simp, (mem_last_block χ hirr m _).2 ⟨i, hc, rfl⟩⟩
  · apply (mem_word_pair χ m 0 _).2
    exact ⟨by omega, List.mem_map.mpr ⟨i, by simpa using hc, rfl⟩⟩

private noncomputable def site (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (m : ℕ) (i : B) := Classical.choose (exists_site χ hirr m i)

private theorem site_spec (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ) (i : B) :
    (word χ m).get (site χ hirr m i) = (if χ.colour i then 0 else m * hC χ + 1, cs.simple i) :=
  Classical.choose_spec (exists_site χ hirr m i)

private theorem site_injective (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ) :
    Function.Injective (site χ hirr m) := by
  intro i j h
  apply F2.CoxGeom.CoxeterSystem.simple_injective cs
  exact congrArg Prod.snd ((site_spec χ hirr m i).symm.trans
    ((congrArg (word χ m).get h).trans (site_spec χ hirr m j)))

private theorem boundary_site (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ) (i : B) :
    boundary (site χ hirr m i) := by
  simp only [boundary, site_spec]
  cases χ.colour i <;> simp

private theorem boundary_has_site (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ)
    {k : Fin (word χ m).length} (hk : boundary k) : ∃ i, site χ hirr m i = k := by
  let z := (word χ m).get k
  have hz : (z.1, z.2) ∈ word χ m := (word χ m).get_mem k
  have hblk := ((mem_word_pair χ m z.1 z.2).1 hz).2
  change z.1 = 0 ∨ z.1 = m * hC χ + 1 at hk
  rcases hk with h | h
  · rw [h] at hblk
    obtain ⟨i, hi, hit⟩ := List.mem_map.mp hblk
    have hc : χ.colour i = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    refine ⟨i, (word_nodup χ m).injective_get ?_⟩
    rw [site_spec]
    exact Prod.ext (by simpa [hc, z] using h.symm) hit
  · rw [h] at hblk
    obtain ⟨i, hc, hit⟩ := (mem_last_block χ hirr m _).1 hblk
    refine ⟨i, (word_nodup χ m).injective_get ?_⟩
    rw [site_spec]
    exact Prod.ext (by simpa [hc, z] using h.symm) hit

open Classical in
private noncomputable def eraseEnds (χ : F16.Bicolouring cs) (m : ℕ)
    (f : Finset (Fin (word χ m).length)) := f.filter (fun k => ¬boundary k)

private theorem isPos_iff (χ : F16.Bicolouring cs) (m : ℕ) (f : Finset (Fin (word χ m).length)) :
    IsPos χ m f ↔ ∀ k ∈ f, ¬boundary k := by simp [IsPos, boundary, not_or]

private theorem erase_pos (χ : F16.Bicolouring cs) (m : ℕ) (f : Finset (Fin (word χ m).length)) :
    IsPos χ m (eraseEnds χ m f) := by
  classical
  apply (isPos_iff ..).2
  exact fun k hk => (Finset.mem_filter.mp hk).2

private theorem erase_attach (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (U : Finset B) (m : ℕ) (s : Finset (Fin (word χ m).length)) (hs : IsPos χ m s) :
    eraseEnds χ m (U.image (site χ hirr m) ∪ s) = s := by
  classical
  ext k
  constructor
  · intro hk
    obtain ⟨hk, hnb⟩ := Finset.mem_filter.mp hk
    rcases Finset.mem_union.mp hk with he | hp
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact (hnb (boundary_site χ hirr m i)).elim
    · exact hp
  · intro hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hk, (isPos_iff ..).1 hs k hk⟩

private theorem ends_attach (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (U : Finset B) (m : ℕ) (s : Finset (Fin (word χ m).length)) (hs : IsPos χ m s) :
    endRefl χ m (U.image (site χ hirr m) ∪ s) = cs.simple '' (U : Set B) := by
  classical
  ext t
  constructor
  · rintro ⟨k, hk, hb, rfl⟩
    rcases Finset.mem_union.mp hk with he | hp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact ⟨i, hi, (congrArg Prod.snd (site_spec χ hirr m i)).symm⟩
    · exact ((isPos_iff ..).1 hs k hp hb).elim
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), boundary_site χ hirr m i,
      congrArg Prod.snd (site_spec χ hirr m i)⟩

private theorem attach_erase (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (U : Finset B) (m : ℕ) (f : Finset (Fin (word χ m).length))
    (hf : endRefl χ m f = cs.simple '' (U : Set B)) :
    U.image (site χ hirr m) ∪ eraseEnds χ m f = f := by
  classical
  have hsite (i : B) : site χ hirr m i ∈ f ↔ i ∈ U := by
    have eqv : cs.simple i ∈ endRefl χ m f ↔ i ∈ U := by
      rw [hf]
      exact (F2.CoxGeom.CoxeterSystem.simple_injective cs).mem_set_image
    constructor
    · intro h
      exact eqv.1 ⟨_, h, boundary_site χ hirr m i, congrArg Prod.snd (site_spec χ hirr m i)⟩
    · intro h
      obtain ⟨k, hk, hb, hv⟩ := eqv.2 h
      obtain ⟨j, rfl⟩ := boundary_has_site χ hirr m hb
      have he : j = i := F2.CoxGeom.CoxeterSystem.simple_injective cs
        ((congrArg Prod.snd (site_spec χ hirr m j)).symm.trans hv)
      simpa [he] using hk
  ext k
  by_cases hb : boundary k
  · obtain ⟨i, rfl⟩ := boundary_has_site χ hirr m hb
    simp [eraseEnds, hb, (site_injective χ hirr m).eq_iff, hsite]
  · have hnot : k ∉ U.image (site χ hirr m) := by
      rintro hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact hb (boundary_site χ hirr m i)
    simp [eraseEnds, hb, hnot]

/-- Partitioning the faces of type X by their set of endpoint reflections. -/
theorem fall_eq_sum_fu [DecidableEq B] (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) :
    Fall cs χ X m = ∑ U : Finset B, FU cs χ U X m := by
  classical
  let label (f : Finset (Fin (word χ m).length)) :=
    Finset.univ.filter fun i => cs.simple i ∈ endRefl χ m f
  have hlabel (f) (U : Finset B) :
      label f = U ↔ endRefl χ m f = cs.simple '' (U : Set B) := by
    have he : cs.simple '' (label f : Set B) = endRefl χ m f := by
      ext t
      constructor
      · rintro ⟨i, hi, rfl⟩
        simpa [label] using hi
      · intro ht
        obtain ⟨i, rfl⟩ := endRefl_subset_range χ hirr m f ht
        exact ⟨i, by simpa [label] using ht, rfl⟩
    constructor
    · rintro rfl
      exact he.symm
    · intro h
      exact Finset.coe_injective
        ((F2.CoxGeom.CoxeterSystem.simple_injective cs).image_injective (he.trans h))
  let faces := Finset.univ.filter fun f : Finset (Fin (word χ m).length) =>
    IsFace χ m f ∧ SameType cs X (PRINTBR.fixSp cs ((prodL χ m f)⁻¹ * PRINTBR.coxC χ))
  have hf : Fall cs χ X m = faces.card := by
    rw [← Set.ncard_coe_finset faces]
    unfold Fall
    congr 1
    ext f
    simp [faces]
  have hU (U : Finset B) : FU cs χ U X m = (faces.filter (fun f => label f = U)).card := by
    rw [← Set.ncard_coe_finset]
    unfold FU
    congr 1
    ext f
    simp [faces, hlabel, and_assoc]
  simp_rw [hf, hU]
  exact Finset.card_eq_sum_card_fiberwise (t := Finset.univ) fun _ _ => Finset.mem_univ _

private theorem simple_list_length (l : List B) (hl : l.Nodup) :
    PRINTBR.reflLen cs (l.map cs.simple).prod = l.length := by
  classical
  have hroot (i : B) : F9.IsPosRootOf cs (cs.simple i) (F9.simpleRoot i) := by
    refine ⟨⟨⟨1, i, by simp⟩, fun j => ?_⟩, ⟨1, i, by simp, by simp⟩⟩
    simp [F9.simpleRoot, Finsupp.single_apply, apply_ite]
  have hlin : LinearIndependent ℝ (fun j => F9.simpleRoot (l.get j)) :=
    (Finsupp.linearIndependent_single_one (ι := B) (R := ℝ)).comp l.get hl.injective_get
  have h := (F9.carter_reduced_iff_linearIndependent cs
    (fun j => cs.simple (l.get j)) (fun j => F9.simpleRoot (l.get j))
    (fun j => hroot (l.get j))).2 hlin
  change F9.reflLength cs (List.ofFn (cs.simple ∘ l.get)).prod = l.length at h
  rw [← List.map_ofFn, List.ofFn_get] at h
  exact h

local notation "partProd(" χ ", " U ", " b ")" =>
  F13.Bicolouring.prodOn (F13.Bicolouring.mk (F16.Bicolouring.colour χ) (F16.Bicolouring.comm χ)) U b

private theorem partProd_toList (χ : F16.Bicolouring cs) (U : Finset B) (b : Bool) :
    partProd(χ, U, b) = ((U.filter (fun i => χ.colour i = b)).toList.map cs.simple).prod := by
  classical
  let C := U.filter fun i => χ.colour i = b
  have comm : (C : Set B).Pairwise (fun i j => Commute (cs.simple i) (cs.simple j)) :=
    fun i hi j hj _ => χ.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  change C.noncommProd cs.simple comm = _
  simpa using Finset.noncommProd_toFinset C.toList cs.simple (by simpa using comm) C.nodup_toList

private theorem end_list_prod (χ : F16.Bicolouring cs) (U : Finset B) (b : Bool) (L : List W)
    (hn : L.Nodup) (h : ∀ t, t ∈ L ↔ ∃ i ∈ U, χ.colour i = b ∧ cs.simple i = t) :
    L.prod = partProd(χ, U, b) := by
  classical
  rw [partProd_toList]
  let C := U.filter fun i => χ.colour i = b
  have he (t) : t ∈ C.toList.map cs.simple ↔ t ∈ L := by
    rw [h]
    simp [C, and_assoc]
  have hp : (C.toList.map cs.simple).Perm L :=
    List.perm_of_nodup_nodup_toFinset_eq (C.nodup_toList.map (F2.CoxGeom.CoxeterSystem.simple_injective cs))
      hn (by ext t; simpa using he t)
  apply hp.symm.prod_eq'
  apply List.pairwise_of_forall_mem_list
  intro s hs t ht
  obtain ⟨i, _, hi, rfl⟩ := (h s).1 hs
  obtain ⟨j, _, hj, rfl⟩ := (h t).1 ht
  exact χ.comm i j (hi.trans hj.symm)

open Classical in
private noncomputable def blockProduct (χ : F16.Bicolouring cs) (A : Finset (ℕ × W)) (b : ℕ) : W :=
  ((blk χ b).filter (fun t => decide ((b, t) ∈ A))).prod

private theorem prodL_blocks (χ : F16.Bicolouring cs) (m : ℕ) (f : Finset (Fin (word χ m).length)) :
    prodL χ m f =
      ((List.range (m * hC χ + 2)).map (blockProduct χ (f.image (word χ m).get))).prod := by
  classical
  let A := f.image (word χ m).get
  have hm (k) : (word χ m).get k ∈ A ↔ k ∈ f := by
    constructor
    · rintro h
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      exact (word_nodup χ m).injective_get he ▸ hj
    · exact Finset.mem_image_of_mem _
  have hget : (List.finRange (word χ m).length).map (word χ m).get = word χ m := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hselected := congrArg (List.filter (fun z => decide (z ∈ A))) hget
  rw [List.filter_map] at hselected
  simp only [Function.comp_def, hm] at hselected
  have hblocks (bs : List ℕ) :
      (((bs.flatMap fun b => (blk χ b).map (fun t => (b, t))).filter
        (fun z => decide (z ∈ A))).map Prod.snd).prod = (bs.map (blockProduct χ A)).prod := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, ih, List.filter_map, List.map_map]
      change ((List.map id ((blk χ b).filter (fun t => decide ((b, t) ∈ A)))).prod * _) = _
      simp [blockProduct]
  calc
    _ = ((((word χ m).filter (fun z => decide (z ∈ A))).map Prod.snd).prod) := by
      rw [← hselected]
      simp [prodL, List.map_map, Function.comp_def]
    _ = _ := hblocks _

private theorem attach_prod (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (U : Finset B) (m : ℕ) (s : Finset (Fin (word χ m).length)) (hs : IsPos χ m s) :
    prodL χ m (U.image (site χ hirr m) ∪ s) =
      partProd(χ, U, true) * prodL χ m s * partProd(χ, U, false) := by
  classical
  let last := m * hC χ + 1
  let S := s.image (word χ m).get
  let A := (U.image (site χ hirr m) ∪ s).image (word χ m).get
  have hA (b : ℕ) (t : W) : (b, t) ∈ A ↔
      (∃ i ∈ U, (if χ.colour i then 0 else last) = b ∧ cs.simple i = t) ∨ (b, t) ∈ S := by
    simp only [A, S, Finset.image_union, Finset.image_image, Finset.mem_union,
      Finset.mem_image, Function.comp_apply, site_spec, Prod.mk.injEq, last]
  have hS (b : ℕ) (t : W) (ht : (b, t) ∈ S) : b ≠ 0 ∧ b ≠ last := by
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp ht
    have h := hs k hk
    simpa only [he] using h
  have hlast : last ≠ 0 := by dsimp [last]; omega
  have h0 (t : W) : (0, t) ∈ A ↔ ∃ i ∈ U, χ.colour i = true ∧ cs.simple i = t := by
    rw [hA, or_iff_left (fun h => (hS _ _ h).1 rfl)]
    simp [hlast]
  have hlastA (t : W) : (last, t) ∈ A ↔ ∃ i ∈ U, χ.colour i = false ∧ cs.simple i = t := by
    rw [hA, or_iff_left (fun h => (hS _ _ h).2 rfl)]
    simp [Ne.symm hlast, hlast]
  have hK : blockProduct χ A 0 = partProd(χ, U, true) := by
    apply end_list_prod χ U true ((blk χ 0).filter (fun t => decide ((0,t) ∈ A))) ((block_nodup χ 0).filter _)
    intro t
    simp only [List.mem_filter, decide_eq_true_eq, h0]
    refine and_iff_right_of_imp ?_
    rintro ⟨i, _, hc, rfl⟩
    exact List.mem_map.mpr ⟨i, by simpa using hc, rfl⟩
  have hJ : blockProduct χ A last = partProd(χ, U, false) := by
    apply end_list_prod χ U false ((blk χ last).filter (fun t => decide ((last,t) ∈ A))) ((block_nodup χ last).filter _)
    intro t
    simp only [List.mem_filter, decide_eq_true_eq, hlastA]
    refine and_iff_right_of_imp ?_
    rintro ⟨i, _, hc, rfl⟩
    exact (mem_last_block χ hirr m _).2 ⟨i, hc, rfl⟩
  have hS0 : blockProduct χ S 0 = 1 := by
    have : (blk χ 0).filter (fun t => decide ((0, t) ∈ S)) = [] :=
      List.filter_eq_nil_iff.mpr fun t _ ht => (hS _ _ (of_decide_eq_true ht)).1 rfl
    simp [blockProduct, this]
  have hSJ : blockProduct χ S last = 1 := by
    have : (blk χ last).filter (fun t => decide ((last, t) ∈ S)) = [] :=
      List.filter_eq_nil_iff.mpr fun t _ ht => (hS _ _ (of_decide_eq_true ht)).2 rfl
    simp [blockProduct, this]
  have hmid (b : ℕ) (hb : b < m * hC χ) : blockProduct χ A (b + 1) = blockProduct χ S (b + 1) := by
    unfold blockProduct
    congr 1
    apply List.filter_congr
    intro t _
    have hno : ¬ ∃ i ∈ U, (if χ.colour i then 0 else last) = b + 1 ∧ cs.simple i = t := by
      rintro ⟨i, _, hi, _⟩
      cases hc : χ.colour i <;> simp [last, hc] at hi <;> omega
    simp only [hA, hno, false_or]
  have hmidL : ((List.range (m * hC χ)).map (fun b => blockProduct χ A (b + 1))) =
      ((List.range (m * hC χ)).map (fun b => blockProduct χ S (b + 1))) :=
    List.map_congr_left fun b hb => hmid b (List.mem_range.mp hb)
  have split (Z : Finset (ℕ × W)) :
      ((List.range (m * hC χ + 2)).map (blockProduct χ Z)).prod =
      blockProduct χ Z 0 * ((List.range (m * hC χ)).map (fun b => blockProduct χ Z (b + 1))).prod *
        blockProduct χ Z last := by
    rw [List.range_succ, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, last, mul_assoc]
  rw [prodL_blocks, prodL_blocks]
  change ((List.range _).map (blockProduct χ A)).prod =
    _ * ((List.range _).map (blockProduct χ S)).prod * _
  rw [split, split, hK, hJ, hS0, hSJ, hmidL, one_mul, mul_one]

theorem reflLen_gU_add_card [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B) :
    PRINTBR.reflLen cs (gU χ U) + U.card = Fintype.card B := by
  classical
  let K := Finset.univ.filter (fun i => χ.colour i = true ∧ i ∉ U)
  let J := Finset.univ.filter (fun i => χ.colour i = false ∧ i ∉ U)
  have hd : Disjoint K J := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have ht := (Finset.mem_filter.mp hi).2.1
    have hf := (Finset.mem_filter.mp hj).2.1
    simp_all
  have hword : (K.toList ++ J.toList).Nodup := by
    refine List.nodup_append'.2 ⟨K.nodup_toList, J.nodup_toList, ?_⟩
    exact fun _ hi hj => Finset.disjoint_left.mp hd (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj)
  have hu : K ∪ J = Finset.univ \ U := by
    ext i
    cases hc : χ.colour i <;> simp [K, J, hc]
  have hlen := simple_list_length (cs := cs) _ hword
  change PRINTBR.reflLen cs ((K.toList.map cs.simple).prod * (J.toList.map cs.simple).prod) +
    U.card = _
  simp only [List.map_append, List.prod_append, List.length_append, Finset.length_toList] at hlen
  rw [hlen, ← Finset.card_union_of_disjoint hd, hu, Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ U), Finset.card_univ]

private theorem partProd_union [DecidableEq B] (χ : F16.Bicolouring cs) {U V : Finset B}
    (hd : Disjoint U V) (b : Bool) :
    partProd(χ, U ∪ V, b) = partProd(χ, U, b) * partProd(χ, V, b) := by
  classical
  unfold F13.Bicolouring.prodOn
  simp only [Finset.filter_union]
  apply Finset.noncommProd_union_of_disjoint
  exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem cox_split [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B) :
    PRINTBR.coxC χ = partProd(χ, U, true) * gU χ U * partProd(χ, U, false) := by
  classical
  let C := Finset.univ \ U
  have hd : Disjoint U C := Finset.disjoint_sdiff
  have hUC : U ∪ C = Finset.univ := by
    ext i
    by_cases hi : i ∈ U <;> simp [C, hi]
  have hCU : C ∪ U = Finset.univ := (Finset.union_comm ..).trans hUC
  have hK : χ.prod true = partProd(χ, U, true) * partProd(χ, C, true) := by
    change partProd(χ, Finset.univ, true) = _
    rw [← hUC, partProd_union χ hd]
  have hJ : χ.prod false = partProd(χ, C, false) * partProd(χ, U, false) := by
    change partProd(χ, Finset.univ, false) = _
    rw [← hCU, partProd_union χ hd.symm]
  have hfilter (b : Bool) : Finset.univ.filter (fun i => χ.colour i = b ∧ i ∉ U) =
      C.filter (fun i => χ.colour i = b) := by
    ext i
    simp [C, and_comm]
  have hrem : gU χ U = partProd(χ, C, true) * partProd(χ, C, false) := by
    simp only [gU, hfilter, partProd_toList]
  rw [PRINTBR.coxC, hK, hJ, hrem]
  group

private theorem len_mul_le (cs : CoxeterSystem M W) (a b : W) :
    PRINTBR.reflLen cs (a * b) ≤ PRINTBR.reflLen cs a + PRINTBR.reflLen cs b := by
  obtain ⟨l, hl, hrl, hpl⟩ := F9.Carter.exists_list_reflLength cs a
  obtain ⟨l', hl', hrl', hpl'⟩ := F9.Carter.exists_list_reflLength cs b
  have hr : ∀ t ∈ l ++ l', cs.IsReflection t := by
    intro t ht
    exact (List.mem_append.mp ht).elim (hrl t) (hrl' t)
  have h := F9.Carter.reflLength_le_length cs (l ++ l') hr (by rw [List.prod_append, hpl, hpl'])
  change F9.reflLength cs (a * b) ≤ F9.reflLength cs a + F9.reflLength cs b
  simpa only [List.length_append, hl, hl'] using h

private theorem prodL_len_le (χ : F16.Bicolouring cs) (m : ℕ)
    (s : Finset (Fin (word χ m).length)) : PRINTBR.reflLen cs (prodL χ m s) ≤ s.card := by
  classical
  let L := (List.finRange (word χ m).length).filter (fun k => decide (k ∈ s))
  have hL : L.toFinset = s := by ext k; simp [L]
  have hnd : L.Nodup := (List.nodup_finRange _).filter _
  have hlen : L.length = s.card := by rw [← List.toFinset_card_of_nodup hnd, hL]
  have hr (k : Fin (word χ m).length) : cs.IsReflection ((word χ m).get k).2 := by
    let z := (word χ m).get k
    have hz : (z.1, z.2) ∈ word χ m := (word χ m).get_mem k
    have hb := ((mem_word_pair χ m _ _).1 hz).2
    cases h : z.1 with
    | zero =>
      rw [h] at hb
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hb
      exact hi ▸ cs.isReflection_simple i
    | succ n =>
      rw [h, block_after] at hb
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hb
      exact hi ▸ HXPRINTBR.isRefl_conj cs _ (cs.isReflection_simple i)
  have h := F9.Carter.reflLength_le_length cs (L.map (fun k => ((word χ m).get k).2))
    (fun t ht => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht; exact hr k) rfl
  change F9.reflLength cs (L.map (fun k => ((word χ m).get k).2)).prod ≤ s.card
  simpa only [List.length_map, hlen] using h

private theorem end_lengths (χ : F16.Bicolouring cs) (U : Finset B) :
    PRINTBR.reflLen cs (PRINTBR.coxC χ) = Fintype.card B ∧
    PRINTBR.reflLen cs (partProd(χ, U, true)) + PRINTBR.reflLen cs (partProd(χ, U, false)) = U.card := by
  classical
  constructor
  ·
    have h : PRINTBR.reflLen cs (PRINTBR.coxC χ) + Module.finrank ℝ (PRINTBR.fixSp cs (PRINTBR.coxC χ)) =
        Fintype.card B := F9.carter_reflLength_add_finrank_ker cs _
    rw [HXPRINTBR.fix_c_bot cs χ, finrank_bot, Nat.add_zero] at h
    exact h
  · have hpart (colour : Bool) : PRINTBR.reflLen cs (partProd(χ, U, colour)) =
        (U.filter (fun i => χ.colour i = colour)).card := by
      rw [partProd_toList, simple_list_length _ (Finset.nodup_toList _), Finset.length_toList]
    simpa [hpart] using Finset.card_filter_add_card_filter_not (s := U) (fun i => χ.colour i = true)

private theorem attach_face_iff [DecidableEq B] (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (U : Finset B) (m : ℕ) (s : Finset (Fin (word χ m).length)) (hs : IsPos χ m s) :
    IsFace χ m (U.image (site χ hirr m) ∪ s) ↔ PRINTBR.reflLen cs (prodL χ m s) = s.card ∧
      PRINTBR.absOrd cs (prodL χ m s) (gU χ U) := by
  classical
  let a := partProd(χ, U, true)
  let b := partProd(χ, U, false)
  let p := prodL χ m s
  let g := gU χ U
  obtain ⟨hc, hab⟩ := end_lengths χ U
  change PRINTBR.reflLen cs a + PRINTBR.reflLen cs b = U.card at hab
  have hg := reflLen_gU_add_card χ U
  change PRINTBR.reflLen cs g + U.card = _ at hg
  have hcard : (U.image (site χ hirr m) ∪ s).card = U.card + s.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (site_injective χ hirr m)]
    apply Finset.disjoint_left.mpr
    rintro _ he hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact (isPos_iff ..).1 hs _ hp (boundary_site χ hirr m i)
  have hfull : PRINTBR.reflLen cs (a * p * b) ≤ U.card + PRINTBR.reflLen cs p := by
    have h₁ := len_mul_le cs a p
    have h₂ := len_mul_le cs (a * p) b
    omega
  have hcom : PRINTBR.reflLen cs ((a * p * b)⁻¹ * PRINTBR.coxC χ) =
      PRINTBR.reflLen cs (p⁻¹ * g) := by
    have hcox : PRINTBR.coxC χ = a * g * b := cox_split χ U
    rw [hcox, show (a * p * b)⁻¹ * (a * g * b) = b⁻¹ * (p⁻¹ * g) * (b⁻¹)⁻¹ by group,
      HXPRINTBR.reflLen_conj]
  have htri := len_mul_le cs (a * p * b) ((a * p * b)⁻¹ * PRINTBR.coxC χ)
  rw [mul_inv_cancel_left, hcom, hc] at htri
  have hp : PRINTBR.reflLen cs p ≤ s.card := prodL_len_le χ m s
  unfold IsFace PRINTBR.absOrd
  rw [attach_prod χ hirr U m s hs, hcard]
  change (PRINTBR.reflLen cs (a * p * b) = U.card + s.card ∧
    PRINTBR.reflLen cs (a * p * b) + PRINTBR.reflLen cs ((a * p * b)⁻¹ * PRINTBR.coxC χ) =
      PRINTBR.reflLen cs (PRINTBR.coxC χ)) ↔
    PRINTBR.reflLen cs p = s.card ∧ PRINTBR.reflLen cs p + PRINTBR.reflLen cs (p⁻¹ * g) = PRINTBR.reflLen cs g
  rw [hc, hcom]
  omega

private theorem type_conj (X : Submodule ℝ (B →₀ ℝ)) (u w : W) :
    SameType cs X (PRINTBR.fixSp cs (u * w * u⁻¹)) ↔ SameType cs X (PRINTBR.fixSp cs w) := by
  have hfix : PRINTBR.fixSp cs (u * w * u⁻¹) = (PRINTBR.fixSp cs w).map (HXPRINTBR.sg cs u) := by
    ext x
    constructor
    · intro hx
      have h := HXPRINTBR.mem_fix.1 hx
      simp only [HXPRINTBR.sg_mul] at h
      refine ⟨HXPRINTBR.sg cs u⁻¹ x, HXPRINTBR.mem_fix.2 ?_, HXPRINTBR.sg_sg_inv cs u x⟩
      simpa only [HXPRINTBR.sg_inv_sg] using congrArg (HXPRINTBR.sg cs u⁻¹) h
    · rintro ⟨v, hv, rfl⟩
      apply HXPRINTBR.mem_fix.2
      simp only [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.mem_fix.1 hv]
  have hmap (Y : Submodule ℝ (B →₀ ℝ)) (a b : W) :
      (Y.map (HXPRINTBR.sg cs a)).map (HXPRINTBR.sg cs b) = Y.map (HXPRINTBR.sg cs (b * a)) := by
    rw [← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun v => (HXPRINTBR.sg_mul cs b a v).symm
  rw [hfix]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨u⁻¹ * a, ?_⟩
    have h := congrArg (fun Y : Submodule ℝ (B →₀ ℝ) => Y.map (HXPRINTBR.sg cs u⁻¹)) ha
    change ((PRINTBR.fixSp cs w).map (HXPRINTBR.sg cs u)).map _ = (X.map (HXPRINTBR.sg cs a)).map _ at h
    rw [hmap, hmap, inv_mul_cancel] at h
    have hid : HXPRINTBR.sg cs 1 = LinearMap.id := LinearMap.ext (HXPRINTBR.sg_one cs)
    rwa [hid, Submodule.map_id] at h
  · rintro ⟨a, ha⟩
    exact ⟨u * a, by rw [ha, hmap]⟩

private theorem finrank_of_type {X Y : Submodule ℝ (B →₀ ℝ)} (h : SameType cs X Y) :
    Module.finrank ℝ X = Module.finrank ℝ Y := by
  obtain ⟨u, rfl⟩ := h
  let e := LinearEquiv.ofBijective (HXPRINTBR.sg cs u)
    ⟨Function.LeftInverse.injective (HXPRINTBR.sg_inv_sg cs u),
      Function.RightInverse.surjective (HXPRINTBR.sg_sg_inv cs u)⟩
  exact (e.finrank_map_eq X).symm

theorem sign_of_complement [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B)
    (w : NCU χ U) (X : Submodule ℝ (B →₀ ℝ)) (hX : SameType cs X (PRINTBR.fixSp cs w.1)) :
    sU (Module.finrank ℝ X) U = (-1 : ℤ) ^ PRINTBR.reflLen cs (gU χ U * w.1⁻¹) := by
  have hdim : PRINTBR.reflLen cs w.1 + Module.finrank ℝ (PRINTBR.fixSp cs w.1) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs w.1
  have hlen := reflLen_gU_add_card χ U
  have hcomp : PRINTBR.reflLen cs (gU χ U * w.1⁻¹) = PRINTBR.reflLen cs (w.1⁻¹ * gU χ U) := by
    convert HXPRINTBR.reflLen_conj cs (gU χ U) (w.1⁻¹ * gU χ U) using 2 <;> group
  have hw := w.property
  change PRINTBR.reflLen cs w.1 + PRINTBR.reflLen cs (w.1⁻¹ * gU χ U) = PRINTBR.reflLen cs (gU χ U) at hw
  have hr : Module.finrank ℝ X = PRINTBR.reflLen cs (gU χ U * w.1⁻¹) + U.card := by
    have hx := finrank_of_type hX
    omega
  rw [sU, hr, Nat.add_assoc, pow_add, ← two_mul, pow_mul]
  norm_num

private def innerFiber [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B) (m : ℕ) (w : W) :
    Set (Finset (Fin (word χ m).length)) :=
  {f | IsPos χ m f ∧ PRINTBR.reflLen cs (prodL χ m f) = f.card ∧ (prodL χ m f)⁻¹ * gU χ U = w}

private def innerTyped [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) : Set (Finset (Fin (word χ m).length)) :=
  {f | IsPos χ m f ∧ PRINTBR.reflLen cs (prodL χ m f) = f.card ∧
    PRINTBR.absOrd cs (prodL χ m f) (gU χ U) ∧
    SameType cs X (PRINTBR.fixSp cs ((prodL χ m f)⁻¹ * gU χ U))}

theorem fu_erase [DecidableEq B] (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (U : Finset B) (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) :
    FU cs χ U X m = {f : Finset (Fin (word χ m).length) | IsPos χ m f ∧
      PRINTBR.reflLen cs (prodL χ m f) = f.card ∧ PRINTBR.absOrd cs (prodL χ m f) (gU χ U) ∧
      SameType cs X (PRINTBR.fixSp cs ((prodL χ m f)⁻¹ * gU χ U))}.ncard := by
  classical
  change FU cs χ U X m = (innerTyped χ U X m).ncard
  let attach (s : Finset (Fin (word χ m).length)) := U.image (site χ hirr m) ∪ s
  have ha (s) (hs : IsPos χ m s) :
      (IsFace χ m (attach s) ∧ SameType cs X (PRINTBR.fixSp cs ((prodL χ m (attach s))⁻¹ * PRINTBR.coxC χ))) ↔
        s ∈ innerTyped χ U X m := by
    have hc : (prodL χ m (attach s))⁻¹ * PRINTBR.coxC χ =
        (partProd(χ, U, false))⁻¹ * ((prodL χ m s)⁻¹ * gU χ U) * ((partProd(χ, U, false))⁻¹)⁻¹ := by
      dsimp only [attach]
      rw [attach_prod χ hirr U m s hs, cox_split χ U]
      group
    rw [hc, type_conj]
    change (IsFace χ m (U.image (site χ hirr m) ∪ s) ∧ _) ↔ IsPos χ m s ∧ _ ∧ _ ∧ _
    rw [attach_face_iff χ hirr U m s hs]
    tauto
  unfold FU
  apply Set.ncard_congr (fun f _ => eraseEnds χ m f)
  · intro f hf
    apply (ha _ (erase_pos χ m f)).1
    have he : attach (eraseEnds χ m f) = f := attach_erase χ hirr U m f hf.2.2
    rw [he]
    exact ⟨hf.1, hf.2.1⟩
  · intro f g hf hg h
    calc
      f = attach (eraseEnds χ m f) := (attach_erase χ hirr U m f hf.2.2).symm
      _ = attach (eraseEnds χ m g) := congrArg attach h
      _ = g := attach_erase χ hirr U m g hg.2.2
  · intro s hs
    have hf := (ha s hs.1).2 hs
    exact ⟨attach s, ⟨hf.1, hf.2, ends_attach χ hirr U m s hs.1⟩, erase_attach χ hirr U m s hs.1⟩

private theorem complement_below (p g : W) :
    PRINTBR.absOrd cs (p⁻¹ * g) g ↔ PRINTBR.absOrd cs p g := by
  have hc : PRINTBR.reflLen cs ((p⁻¹ * g)⁻¹ * g) = PRINTBR.reflLen cs p := by
    convert HXPRINTBR.reflLen_conj cs g⁻¹ p using 2 <;> group
  unfold PRINTBR.absOrd
  rw [hc, Nat.add_comm]

private theorem abs_trans {a b c : W} (hab : PRINTBR.absOrd cs a b) (hbc : PRINTBR.absOrd cs b c) :
    PRINTBR.absOrd cs a c := by
  have h := len_mul_le cs (a⁻¹ * b) (b⁻¹ * c)
  rw [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at h
  have h' := len_mul_le cs a (a⁻¹ * c)
  rw [mul_inv_cancel_left] at h'
  unfold PRINTBR.absOrd at *
  omega

private theorem gU_below [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B) :
    PRINTBR.absOrd cs (gU χ U) (PRINTBR.coxC χ) := by
  let g := gU χ U
  let a := partProd(χ, U, true)
  let b := partProd(χ, U, false)
  have hg : PRINTBR.reflLen cs g + U.card = Fintype.card B := reflLen_gU_add_card χ U
  obtain ⟨hc, hu⟩ := end_lengths χ U
  change PRINTBR.reflLen cs a + PRINTBR.reflLen cs b = U.card at hu
  have he : g⁻¹ * PRINTBR.coxC χ = (g⁻¹ * a * (g⁻¹)⁻¹) * b := by
    rw [show PRINTBR.coxC χ = a * g * b from cox_split χ U]
    group
  have h := len_mul_le cs (g⁻¹ * a * (g⁻¹)⁻¹) b
  rw [← he, HXPRINTBR.reflLen_conj] at h
  have h' := len_mul_le cs g (g⁻¹ * PRINTBR.coxC χ)
  rw [mul_inv_cancel_left] at h'
  change PRINTBR.reflLen cs g + PRINTBR.reflLen cs (g⁻¹ * PRINTBR.coxC χ) = _
  omega

private theorem left_complement_length (g x : W) :
    PRINTBR.reflLen cs (g * x⁻¹) = PRINTBR.reflLen cs (x⁻¹ * g) := by
  convert HXPRINTBR.reflLen_conj cs g (x⁻¹ * g) using 2 <;> group

private theorem left_complement_below {g x : W} (hx : PRINTBR.absOrd cs x g) :
    PRINTBR.absOrd cs (g * x⁻¹) g := by
  unfold PRINTBR.absOrd at *
  rw [left_complement_length, show (g * x⁻¹)⁻¹ * g = x by group, Nat.add_comm]
  exact hx

private theorem left_complement_order {g x y : W}
    (hx : PRINTBR.absOrd cs x g) (hy : PRINTBR.absOrd cs y g) :
    PRINTBR.absOrd cs (g * x⁻¹) (g * y⁻¹) ↔ PRINTBR.absOrd cs y x := by
  unfold PRINTBR.absOrd at *
  rw [show (g * x⁻¹)⁻¹ * (g * y⁻¹) = x * y⁻¹ by group]
  simp only [left_complement_length (cs := cs) g, left_complement_length (cs := cs) x y]
  omega

private theorem one_of_len_zero {x : W} (hx : PRINTBR.reflLen cs x = 0) : x = 1 := by
  obtain ⟨l, hl, _, hp⟩ := F9.Carter.exists_list_reflLength cs x
  have hzero : l.length = 0 := hl.trans hx
  simpa [List.length_eq_zero_iff.mp hzero] using hp.symm

open Classical in
/-- In the determinant expansion of the zeta matrix only the identity permutation contributes. -/
theorem det_zeta1 (χ : F16.Bicolouring cs) : (zeta1 χ).det = 1 := by
  classical
  let d (x : NCt χ) := PRINTBR.reflLen cs x.1
  have h1 : PRINTBR.reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp [zeta1, PRINTBR.absOrd, h1]
  · intro σ _ hn
    have hbad : ∃ i, ¬PRINTBR.absOrd cs (σ i).1 i.1 := by
      by_contra! ha
      have hle (i) : d (σ i) ≤ d i := Nat.le.intro (ha i)
      apply hn
      ext i
      have heq : d (σ i) = d i := by
        by_contra hne
        have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
        have he : (∑ j, d (σ j)) = ∑ j, d j := Equiv.sum_comp σ d
        rw [he] at hlt
        exact lt_irrefl _ hlt
      have h := ha i
      change d (σ i) + PRINTBR.reflLen cs ((σ i).1⁻¹ * i.1) = d i at h
      have hz : PRINTBR.reflLen cs ((σ i).1⁻¹ * i.1) = 0 := by omega
      have hi := one_of_len_zero hz
      change (σ i).1 = i.1
      calc
        (σ i).1 = (σ i).1 * 1 := (mul_one _).symm
        _ = i.1 := by rw [← hi, mul_inv_cancel_left]
    obtain ⟨i, hi⟩ := hbad
    have hz : zeta1 χ (σ i) i = 0 := ite_eq_right hi
    have hp : (∏ j, zeta1 χ (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hp, smul_zero]
  · simp

/-- Restrict inverse powers to a set of matrix indices whose columns vanish outside that set. -/
private theorem inverse_pow_on_columns {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (T : Matrix J J ℤ) (e : J → I) (he : Function.Injective e)
    (hblock : ∀ x y, A (e x) (e y) = T x y)
    (hout : ∀ i, i ∉ Set.range e → ∀ y, A i (e y) = 0)
    (hA : IsUnit A.det) (m : ℕ) (x y : J) :
    (A⁻¹ ^ m) (e x) (e y) = (T⁻¹ ^ m) x y := by
  classical
  let E : Matrix I J ℤ := fun i j => if i = e j then 1 else 0
  have hr {K : Type} (Z : Matrix K I ℤ) (i : K) (j : J) : (Z * E) i j = Z i (e j) := by
    change (∑ k : I, Z i k * (if k = e j then 1 else 0)) = _
    simp [mul_ite]
  have hl (Z : Matrix J J ℤ) (i j : J) : (E * Z) (e i) j = Z i j := by
    change (∑ k : J, (if e i = e k then 1 else 0) * Z k j) = _
    simp [he.eq_iff, ite_mul]
  have hEt : E.transpose * E = 1 := by
    ext i j
    rw [hr]
    change (if e j = e i then (1 : ℤ) else 0) = (if i = j then 1 else 0)
    simp [he.eq_iff, eq_comm]
  have hAE : A * E = E * T := by
    ext i j
    rw [hr]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      rw [hl, hblock]
    · have hne (k : J) : i ≠ e k := fun h => hi ⟨k, h.symm⟩
      rw [hout i hi]
      change 0 = ∑ k : J, (if i = e k then 1 else 0) * T k j
      simp [hne]
  have hTl : (E.transpose * A⁻¹ * E) * T = 1 := by
    rw [Matrix.mul_assoc, ← hAE, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left A E hA, hEt]
  have hT := Matrix.isUnit_det_of_left_inverse hTl
  have hIE : A⁻¹ * E = E * T⁻¹ := by
    calc
      A⁻¹ * E = (A⁻¹ * E) * (T * T⁻¹) := by rw [Matrix.mul_nonsing_inv T hT, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc A⁻¹ E T, ← hAE, Matrix.nonsing_inv_mul_cancel_left A E hA]
  have hp (n : ℕ) : A⁻¹ ^ n * E = E * T⁻¹ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, hIE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  rw [← hr (A⁻¹ ^ m) (e x) y, hp, hl]

open Classical in
/-- The inverse-zeta entry for a parabolic complement is the ambient entry at its positive product. -/
theorem interval_entry [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B)
    (m : ℕ) (w v : NCU χ U) (hv : v.1 = gU χ U)
    (i p : NCt χ) (hi : i.1 = 1) (hp : p.1 = gU χ U * w.1⁻¹) :
    (((zeta1 χ)⁻¹) ^ m) i p = (((zetaU χ U)⁻¹) ^ m) w v := by
  let e (x : NCU χ U) : NCt χ := ⟨gU χ U * x.1⁻¹,
    abs_trans (left_complement_below x.property) (gU_below χ U)⟩
  have he : Function.Injective e := by
    intro x y h
    have h' : gU χ U * x.1⁻¹ = gU χ U * y.1⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (inv_injective (mul_left_cancel h'))
  have hb (x y : NCU χ U) : zeta1 χ (e x) (e y) = (zetaU χ U).transpose x y := by
    change (if PRINTBR.absOrd cs (gU χ U * x.1⁻¹) (gU χ U * y.1⁻¹) then (1 : ℤ) else 0) =
      (if PRINTBR.absOrd cs y.1 x.1 then 1 else 0)
    rw [left_complement_order x.property y.property]
  have hz (a : NCt χ) (ha : a ∉ Set.range e) (y : NCU χ U) : zeta1 χ a (e y) = 0 := by
    have hn : ¬PRINTBR.absOrd cs a.1 (gU χ U * y.1⁻¹) := by
      intro h
      have hsmall := abs_trans h (left_complement_below y.property)
      let x : NCU χ U := ⟨a.1⁻¹ * gU χ U, (complement_below _ _).2 hsmall⟩
      apply ha
      refine ⟨x, Subtype.ext ?_⟩
      change gU χ U * (a.1⁻¹ * gU χ U)⁻¹ = a.1
      group
    exact ite_eq_right hn
  have hA : IsUnit (zeta1 χ).det := by rw [det_zeta1]; exact isUnit_one
  have h := inverse_pow_on_columns (zeta1 χ) (zetaU χ U).transpose e he hb hz hA m v w
  have hev : e v = i := by
    apply Subtype.ext
    change gU χ U * v.1⁻¹ = i.1
    rw [hv, hi, mul_inv_cancel]
  have hew : e w = p := Subtype.ext hp.symm
  rw [hev, hew, ← Matrix.transpose_nonsing_inv, ← Matrix.transpose_pow] at h
  exact h

open Classical in
private theorem bottom_entry (χ : F16.Bicolouring cs) (m : ℕ) (i : NCt χ) (hi : i.1 = 1) :
    (((zeta1 χ)⁻¹) ^ m) i i = 1 := by
  let e (_ : Unit) := i
  have h1 : PRINTBR.reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  have hb (x y : Unit) : zeta1 χ (e x) (e y) = (1 : Matrix Unit Unit ℤ) x y := by
    obtain rfl := Subsingleton.elim x y
    simp [e, zeta1, PRINTBR.absOrd, h1]
  have hz (a : NCt χ) (ha : a ∉ Set.range e) (_ : Unit) : zeta1 χ a i = 0 := by
    apply ite_eq_right
    intro h
    change PRINTBR.reflLen cs a.1 + PRINTBR.reflLen cs (a.1⁻¹ * i.1) = PRINTBR.reflLen cs i.1 at h
    rw [hi, h1] at h
    have hlen : PRINTBR.reflLen cs a.1 = 0 := by omega
    exact ha ⟨(), Subtype.ext (hi.trans (one_of_len_zero hlen).symm)⟩
  have he : Function.Injective e := fun _ _ _ => Subsingleton.elim _ _
  have hA : IsUnit (zeta1 χ).det := by rw [det_zeta1]; exact isUnit_one
  simpa [e] using inverse_pow_on_columns (zeta1 χ) 1 e he hb hz hA m () ()

open Classical in
private theorem inner_typed_partition [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) :
    (innerTyped χ U X m).ncard = ∑ w : NCU χ U,
      if SameType cs X (PRINTBR.fixSp cs w.1) then (innerFiber χ U m w.1).ncard else 0 := by
  let faces := (innerTyped χ U X m).toFinset
  let key (f : Finset (Fin (word χ m).length)) := (prodL χ m f)⁻¹ * gU χ U
  have h1 : PRINTBR.reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  let label (f) : NCU χ U := if h : PRINTBR.absOrd cs (key f) (gU χ U) then ⟨key f, h⟩
    else ⟨gU χ U, by simp [PRINTBR.absOrd, h1]⟩
  have hlabel {f} (hf : f ∈ faces) : (label f).1 = key f := by
    have hf' := Set.mem_toFinset.mp hf
    have h : PRINTBR.absOrd cs (key f) (gU χ U) :=
      (complement_below _ _).2 (show f ∈ innerTyped χ U X m from hf').2.2.1
    simp [label, h]
  calc
    _ = faces.card := Set.ncard_eq_toFinset_card' _
    _ = ∑ w : NCU χ U, (faces.filter (fun f => label f = w)).card :=
      Finset.card_eq_sum_card_fiberwise (t := Finset.univ) fun _ _ => Finset.mem_univ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have hfkey {f} (hf : f ∈ faces) : label f = w ↔ key f = w.1 := by
        rw [Subtype.ext_iff, hlabel hf]
      by_cases hw : SameType cs X (PRINTBR.fixSp cs w.1)
      · rw [ite_eq_left hw, ← Set.ncard_coe_finset]
        congr 1
        ext f
        constructor
        · intro hf
          obtain ⟨hmem, hval⟩ := Finset.mem_filter.mp hf
          have hm : f ∈ innerTyped χ U X m := Set.mem_toFinset.mp hmem
          exact ⟨hm.1, hm.2.1, (hfkey hmem).1 hval⟩
        · intro hf
          have hval : key f = w.1 := hf.2.2
          have hbelow : PRINTBR.absOrd cs (key f) (gU χ U) := hval ▸ w.property
          have htype : SameType cs X (PRINTBR.fixSp cs (key f)) := hval ▸ hw
          have hmem : f ∈ faces := Set.mem_toFinset.mpr
            (show f ∈ innerTyped χ U X m from
              ⟨hf.1, hf.2.1, (complement_below _ _).1 hbelow, htype⟩)
          exact Finset.mem_filter.mpr ⟨hmem, (hfkey hmem).2 hval⟩
      · rw [ite_eq_right hw, Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.2
        intro f hf
        obtain ⟨hmem, hval⟩ := Finset.mem_filter.mp hf
        have hm : f ∈ innerTyped χ U X m := Set.mem_toFinset.mp hmem
        exact hw ((hfkey hmem).1 hval ▸ hm.2.2.2)

open Classical in
private theorem knegU_column [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) (v : NCU χ U) (hv : v.1 = gU χ U) :
    KnegU cs χ U X m = ∑ w : NCU χ U,
      if SameType cs X (PRINTBR.fixSp cs w.1) then (((zetaU χ U)⁻¹) ^ m) w v else 0 := by
  unfold KnegU
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single v]
  · simp [hv]
  · intro b _ hne
    have hb : b.1 ≠ gU χ U := fun h => hne (Subtype.ext (h.trans hv.symm))
    simp [hb]
  · simp

open Classical in
private theorem summand_of_inner_counts [DecidableEq B] (χ : F16.Bicolouring cs) (U : Finset B)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ)
    (he : FU cs χ U X m = ∑ w : NCU χ U,
      if SameType cs X (PRINTBR.fixSp cs w.1) then (innerFiber χ U m w.1).ncard else 0)
    (hz : ∀ w v : NCU χ U, v.1 = gU χ U →
      ((innerFiber χ U m w.1).ncard : ℤ) = (-1 : ℤ) ^ PRINTBR.reflLen cs (gU χ U * w.1⁻¹) *
        (((zetaU χ U)⁻¹) ^ m) w v) :
    (FU cs χ U X m : ℤ) = sU (Module.finrank ℝ X) U * KnegU cs χ U X m := by
  let v : NCU χ U := ⟨gU χ U, by
    have h1 : PRINTBR.reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
    simp [PRINTBR.absOrd, h1]⟩
  rw [he, knegU_column χ U X m v rfl, Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : SameType cs X (PRINTBR.fixSp cs w.1)
  · simp only [ite_eq_left h]
    rw [sign_of_complement χ U w X h]
    exact hz w v rfl
  · simp [h]

open Classical in
theorem formula_of_inner_evaluation [DecidableEq B] (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ)
    (evaluation : ∀ (U : Finset B) (w v : NCU χ U), v.1 = gU χ U →
      (({f : Finset (Fin (word χ m).length) | IsPos χ m f ∧ PRINTBR.reflLen cs (prodL χ m f) = f.card ∧
        (prodL χ m f)⁻¹ * gU χ U = w.1}.ncard : ℕ) : ℤ) =
        (-1 : ℤ) ^ PRINTBR.reflLen cs (gU χ U * w.1⁻¹) * (((zetaU χ U)⁻¹) ^ m) w v) :
    (∀ U : Finset B, (FU cs χ U X m : ℤ) = sU (Module.finrank ℝ X) U * KnegU cs χ U X m) ∧
    (Fall cs χ X m : ℤ) = ∑ U : Finset B, sU (Module.finrank ℝ X) U * KnegU cs χ U X m := by
  have ht (U : Finset B) := summand_of_inner_counts χ U X m
    ((fu_erase χ hirr U X m).trans (inner_typed_partition χ U X m)) (evaluation U)
  refine ⟨ht, ?_⟩
  rw [fall_eq_sum_fu χ hirr, Nat.cast_sum]
  exact Finset.sum_congr rfl fun U _ => ht U

open Classical in
/-- The product-wise assertion used in the proof of Lemma 2 suffices in the single interval below the full Coxeter element. -/
theorem formula_of_positive_products [DecidableEq B] (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ)
    (evaluation : ∀ (i p : NCt χ), i.1 = 1 → p.1 ≠ 1 →
      (({f : Finset (Fin (word χ m).length) | IsPos χ m f ∧ PRINTBR.reflLen cs (prodL χ m f) = f.card ∧
        prodL χ m f = p.1}.ncard : ℕ) : ℤ) =
        (-1 : ℤ) ^ PRINTBR.reflLen cs p.1 * (((zeta1 χ)⁻¹) ^ m) i p) :
    (∀ U : Finset B, (FU cs χ U X m : ℤ) = sU (Module.finrank ℝ X) U * KnegU cs χ U X m) ∧
    (Fall cs χ X m : ℤ) = ∑ U : Finset B, sU (Module.finrank ℝ X) U * KnegU cs χ U X m := by
  have h1 : PRINTBR.reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  let i : NCt χ := ⟨1, by simp [PRINTBR.absOrd, h1]⟩
  have hprod : prodL χ m ∅ = 1 := by simp [prodL]
  have hzero : {f : Finset (Fin (word χ m).length) | IsPos χ m f ∧
      PRINTBR.reflLen cs (prodL χ m f) = f.card ∧ prodL χ m f = i.1} = {∅} := by
    ext f
    constructor
    · rintro ⟨_, hc, hp⟩
      change prodL χ m f = 1 at hp
      rw [hp, h1] at hc
      exact Finset.card_eq_zero.1 hc.symm
    · rintro rfl
      exact ⟨by simp [IsPos], by simp [hprod, h1], hprod⟩
  apply formula_of_inner_evaluation χ hirr X m
  intro U w v hv
  let p : NCt χ := ⟨gU χ U * w.1⁻¹, abs_trans (left_complement_below w.property) (gU_below χ U)⟩
  have heq (q : W) : q⁻¹ * gU χ U = w.1 ↔ q = p.1 := by
    change _ ↔ q = gU χ U * w.1⁻¹
    constructor
    · intro h
      rw [← h]
      group
    · rintro rfl
      group
  simp only [heq]
  rw [← interval_entry χ U m w v hv i p rfl rfl]
  change _ = (-1 : ℤ) ^ PRINTBR.reflLen cs p.1 * (((zeta1 χ)⁻¹) ^ m) i p
  by_cases h : p.1 = 1
  · have hpi : p = i := Subtype.ext h
    rw [hpi, hzero, Set.ncard_singleton, bottom_entry χ m i rfl]
    simp [i, h1]
  · exact evaluation i p rfl h

end HXP2L3Aux

set_option maxHeartbeats 4000000 in

theorem P2L3.unitProof_P2L3 : P2L3.UNIT_P2L3 := by
  classical
  intro B W _ _ _ _ _ M cs χ hirr X m hm
  let len := PRINTBR.reflLen cs
  let K (q : W) (r : ℕ) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ :=
    fun x y => if x.1 * q = y.1 ∧ len x.1 + r = len y.1 then 1 else 0
  have hlen (l : List W) (h : ∀ t ∈ l, cs.IsReflection t) : len l.prod ≤ l.length :=
    F9.Carter.reflLength_le_length cs l h rfl
  have hletter (t : W) (ht : cs.IsReflection t) : len t ≤ 1 := by
    have h := hlen [t] (by simpa using ht)
    simpa using h
  have kempty : K 1 0 = 1 := by
    ext x y
    by_cases he : x = y
    · subst y
      simp [K, Matrix.one_apply]
    · have hn : x.1 ≠ y.1 := fun h => he (Subtype.ext h)
      simp [K, Matrix.one_apply, he, hn]
  have kmul (a b : W) (r s : ℕ) (ha : len a ≤ r) (hb : len b ≤ s) :
      K a r * K b s = K (a * b) (r + s) := by
    ext x y
    by_cases h : x.1 * (a * b) = y.1 ∧ len x.1 + (r + s) = len y.1
    · have hxy : x.1 * a * b = y.1 := (mul_assoc ..).trans h.1
      have h1 : len (x.1 * a) ≤ len x.1 + len a := HXP2L3Aux.len_mul_le cs _ _
      have h2 : len y.1 ≤ len (x.1 * a) + len b := hxy ▸ HXP2L3Aux.len_mul_le cs (x.1 * a) b
      have hz : len x.1 + r = len (x.1 * a) := by omega
      have hs : len (x.1 * a) + len b = len y.1 := by omega
      have habs : PRINTBR.absOrd cs (x.1 * a) y.1 := by
        change len _ + len _ = len _
        rw [← hxy, inv_mul_cancel_left]
        simpa only [hxy] using hs
      let z : P2L2.NCt χ := ⟨x.1 * a, HXP2L3Aux.abs_trans habs y.property⟩
      have hxz : K a r x z = 1 := ite_eq_left ⟨rfl, hz⟩
      have hzy : K b s z y = 1 := ite_eq_left ⟨hxy, by change len (x.1 * a) + s = len y.1; omega⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · simp only [hxz, hzy, one_mul, K, ite_eq_left h]
      · intro j _ hne
        have hn : x.1 * a ≠ j.1 := fun he => hne (Subtype.ext he.symm)
        simp [K, hn]
      · simp
    · rw [Matrix.mul_apply]
      change _ = (if x.1 * (a * b) = y.1 ∧ len x.1 + (r + s) = len y.1 then (1 : ℤ) else 0)
      rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hx : x.1 * a = j.1 ∧ len x.1 + r = len j.1
      · have hn : ¬(j.1 * b = y.1 ∧ len j.1 + s = len y.1) := by
          rintro ⟨he, hd⟩
          exact h ⟨by rw [← mul_assoc, hx.1, he], by omega⟩
        simp [K, hn]
      · simp [K, hx]
  let step (a : ℤ) (t : W) := (1 : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ) + a • K t 1
  have hinv (t : W) (ht : cs.IsReflection t) : step (-1) t * step 1 t = 1 := by
    have hz : K 1 2 = 0 := by
      ext x y
      by_cases he : x = y
      · subst y; simp [K]
      · have hne : x.1 ≠ y.1 := fun h => he (Subtype.ext h)
        simp [K, hne]
    have hsq := kmul t t 1 1 (hletter t ht) (hletter t ht)
    rw [ht.mul_self] at hsq
    have hsq' : K t 1 * K t 1 = 0 := hsq.trans hz
    simp [step, add_mul, mul_add, hsq']
  let h := P2L2.hC χ
  let A := F9.altProd (χ.prod false) (χ.prod true)
  let w := F9.longest cs Set.univ
  let opp := F9.opp cs Set.univ
  have hA (n : ℕ) : A (h+n) = A n * w := by
    have hw := F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)
    change (F9.altProd (χ.prod true) (χ.prod false) h = w) ∧ (A h = w) at hw
    rw [Nat.add_comm]
    change F9.altProd _ _ (n+h) = _
    rw [F9.Word.altProd_add]
    by_cases he : Even n <;> simp [he, hw.1, show F9.altProd (χ.prod false) (χ.prod true) h = w from hw.2, A]
  have hop := (F9.Glue.opp_univ_spec cs).1
  have hwc (i : B) : w * cs.simple i * w⁻¹ = cs.simple (opp i) := by
    have hi : w⁻¹ = w := inv_eq_of_mul_eq_one_right (F9.Glue.longest_univ_spec cs).2.2.1
    rw [hi]
    exact (F9.Glue.opp_univ_spec cs).2.1 i
  have colors (n : ℕ) (i : B) :
      χ.colour i = decide (Odd (h+n)) ↔ χ.colour (opp i) = decide (Odd n) := by
    have hc := F9.lemmaCC cs hirr (F16.Glue.toF9 χ)
    rcases Nat.even_or_odd h with hh | hh
    · have he : χ.colour (opp i) = χ.colour i := hc.1.mp hh i
      have ho : Odd (h+n) ↔ Odd n := by simp [Nat.odd_iff, Nat.even_iff] at hh ⊢; omega
      simp only [he, ho]
    · have hn : χ.colour (opp i) ≠ χ.colour i := hc.2.1.mp hh i
      have ho : Odd (h+n) ↔ ¬ Odd n := by simp [Nat.odd_iff] at hh ⊢; omega
      cases hi : χ.colour i <;> cases hj : χ.colour (opp i) <;> by_cases hk : Odd n <;>
        simp_all only [ho, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
          not_true_eq_false, not_false_eq_true, iff_self, not_false_iff, not_true]
  have blockShift (n : ℕ) :
      (P2L2.blk χ (h+n+1)).Perm (P2L2.blk χ (n+1)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (HXP2L3Aux.block_nodup χ _) (HXP2L3Aux.block_nodup χ _)
    ext t
    simp only [List.mem_toFinset, HXP2L3Aux.block_after, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    change (∃ i, χ.colour i = decide (Odd (h+n)) ∧ A (h+n)*cs.simple i*(A (h+n))⁻¹ = t) ↔
      ∃ i, χ.colour i = decide (Odd n) ∧ A n*cs.simple i*(A n)⁻¹ = t
    have he (i : B) : A (h+n)*cs.simple i*(A (h+n))⁻¹ = A n*cs.simple (opp i)*(A n)⁻¹ := by
      rw [hA, ← hwc]
      group
    simp only [he, colors]
    constructor
    · rintro ⟨i, hc, ht⟩
      exact ⟨opp i, hc, ht⟩
    · rintro ⟨i, hc, ht⟩
      exact ⟨opp i, by simpa only [show opp (opp i) = i from hop i] using hc,
        by simpa only [show opp (opp i) = i from hop i] using ht⟩
  have blkRefl (b : ℕ) (t : W) (ht : t ∈ P2L2.blk χ b) : cs.IsReflection t := by
    cases b with
    | zero => obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact cs.isReflection_simple i
    | succ n =>
      rw [HXP2L3Aux.block_after] at ht
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact HXPRINTBR.isRefl_conj cs _ (cs.isReflection_simple i)
  have blkComm (n : ℕ) (s t : W) (hs : s ∈ P2L2.blk χ (n+1)) (ht : t ∈ P2L2.blk χ (n+1)) :
      Commute (step (-1) s) (step (-1) t) := by
    have hst : s*t = t*s := by
      rw [HXP2L3Aux.block_after] at hs ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      have hc := χ.comm i j ((Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.symm)
      exact (Commute.map hc (MulAut.conj (A n)).toMonoidHom).eq
    have hk : K s 1 * K t 1 = K t 1 * K s 1 := by
      rw [kmul s t 1 1 (hletter _ (blkRefl _ _ hs)) (hletter _ (blkRefl _ _ ht)),
        kmul t s 1 1 (hletter _ (blkRefl _ _ ht)) (hletter _ (blkRefl _ _ hs)), hst]
    have hc : Commute (K s 1) (K t 1) := hk
    simpa only [step, neg_one_zsmul] using
      (Commute.add_left (Commute.one_left _) (Commute.add_right (Commute.one_right _) hc.neg_left.neg_right) :
        Commute (1 + -(K s 1)) (1 + -(K t 1)))
  let blockM (n : ℕ) := ((P2L2.blk χ (n+1)).map (step (-1))).prod
  have shifted (n : ℕ) : blockM (h+n) = blockM n := by
    apply ((blockShift n).map (step (-1))).prod_eq'
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact blkComm _ _ _ hs ht
  let transfer (n : ℕ) := ((List.range n).map blockM).prod
  have transferPow (k : ℕ) : transfer (k*h) = transfer h ^ k := by
    induction k with
    | zero => simp [transfer]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm, pow_succ']
      change ((List.range (h+k*h)).map blockM).prod = _
      rw [List.range_add, List.map_append, List.prod_append, List.map_map]
      simpa only [Function.comp_def, shifted] using congrArg (transfer h * ·) ih
  let period := (List.range h).flatMap (fun j => P2L2.blk χ (j+1))
  have flatProd (ns : List ℕ) :
      ((ns.flatMap (fun j => P2L2.blk χ (j+1))).map (step (-1))).prod = (ns.map blockM).prod := by
    induction ns with
    | nil => rfl
    | cons n ns ih => simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, ih, blockM]
  have wordInv (l : List W) (hr : ∀ t ∈ l, cs.IsReflection t) :
      (l.map (step (-1))).prod * (l.reverse.map (step 1)).prod = 1 := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have hl := ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
      have ht := hinv t (hr _ List.mem_cons_self)
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons, List.map_nil, List.prod_nil, mul_one]
      calc
        _ = step (-1) t * ((l.map (step (-1))).prod * (l.reverse.map (step 1)).prod) * step 1 t := by
          simp only [mul_assoc]
        _ = 1 := by rw [hl, mul_one, ht]
  have cancelPeriod (hel : (period.reverse.map (step 1)).prod = P2L2.zeta1 χ) :
      transfer h = (P2L2.zeta1 χ)⁻¹ := by
    have hc := wordInv period (fun t ht => by
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
      exact blkRefl _ t hj)
    rw [hel, flatProd] at hc
    exact (Matrix.inv_eq_left_inv hc).symm
  let pick {α : Type} [DecidableEq α] (v : α → W) (l : List α) (f : Finset α) :=
    ((l.filter (fun k => decide (k ∈ f))).map v).prod
  have expansion {α : Type} [DecidableEq α] (a : ℤ) (v : α → W) (l : List α)
      (hn : l.Nodup) (hr : ∀ k ∈ l, cs.IsReflection (v k)) :
      (l.map (fun k => step a (v k))).prod =
        ∑ f ∈ l.toFinset.powerset, a^f.card • K (pick v l f) f.card := by
    induction l with
    | nil => simp [pick, kempty]
    | cons x l ih =>
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
      have hr' := fun k (hk : k ∈ l) => hr k (List.mem_cons_of_mem x hk)
      have ht := hletter (v x) (hr x List.mem_cons_self)
      have hx' : x ∉ l.toFinset := by simpa using hx
      have tailPick (f : Finset α) : pick v l (insert x f) = pick v l f := by
        unfold pick
        congr 2
        apply List.filter_congr
        intro k hk
        have hne : k ≠ x := fun he => hx (he ▸ hk)
        simp [hne]
      have wlen (f : Finset α) (hf : f ∈ l.toFinset.powerset) : len (pick v l f) ≤ f.card := by
        let l' := l.filter (fun k => decide (k ∈ f))
        have hsub := Finset.mem_powerset.mp hf
        have he : l'.toFinset = f := by
          ext k
          change k ∈ (l.filter (fun k => decide (k ∈ f))).toFinset ↔ _
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact and_iff_right_of_imp (fun hk => List.mem_toFinset.mp (hsub hk))
        have hc : l'.length = f.card := by
          rw [← List.toFinset_card_of_nodup (hn.filter _), he]
        have hw := hlen (l'.map v) (fun t ht => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
          exact hr' k (List.mem_filter.mp hk).1)
        simpa only [List.length_map, hc] using hw
      simp only [List.toFinset_cons, Finset.sum_powerset_insert hx', List.map_cons, List.prod_cons]
      rw [ih hn hr']
      change (1 + a • K (v x) 1) * _ = _
      rw [add_mul, one_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro f hf
        have hxf : x ∉ f := fun hh => hx' (Finset.mem_powerset.mp hf hh)
        simp [pick, hxf]
      · apply Finset.sum_congr rfl
        intro f hf
        have hxf : x ∉ f := fun hh => hx' (Finset.mem_powerset.mp hf hh)
        have he : pick v (x::l) (insert x f) = v x * pick v l f := by
          change ((List.filter _ (x::l)).map v).prod = _
          simp only [List.filter_cons, Finset.mem_insert_self, decide_true, if_true, List.map_cons, List.prod_cons]
          rw [← tailPick f]
        rw [he, Finset.card_insert_of_notMem hxf, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          kmul _ _ 1 _ ht (wlen f hf), Nat.add_comm 1, pow_succ']
  have entries {α : Type} [DecidableEq α] (a : ℤ) (v : α → W) (l : List α)
      (hn : l.Nodup) (hr : ∀ k ∈ l, cs.IsReflection (v k)) (x y : P2L2.NCt χ) :
      (l.map (fun k => step a (v k))).prod x y =
        ∑ f ∈ l.toFinset.powerset, if x.1 * pick v l f = y.1 ∧ len x.1 + f.card = len y.1
          then a^f.card else 0 := by
    rw [expansion a v l hn hr, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro f _
    change a^f.card • (K (pick v l f) f.card x y) = _
    by_cases hc : x.1 * pick v l f = y.1 ∧ len x.1 + f.card = len y.1 <;>
      simp [K, hc]
  let positions := List.finRange (P2L2.word χ m).length
  let interior (z : ℕ × W) : Bool := decide (z.1 ≠ 0 ∧ z.1 ≠ m*h+1)
  let D := positions.filter (fun k => interior ((P2L2.word χ m).get k))
  let v (k : Fin (P2L2.word χ m).length) := ((P2L2.word χ m).get k).2
  have vRefl (k) : cs.IsReflection (v k) := blkRefl _ _
    ((HXP2L3Aux.mem_word_pair χ m _ _).mp ((P2L2.word χ m).get_mem k)).2
  have hDpos (f : Finset (Fin (P2L2.word χ m).length)) :
      f ∈ D.toFinset.powerset ↔ P2L2.IsPos χ m f := by
    simp only [Finset.mem_powerset, Finset.subset_iff, List.mem_toFinset, D, positions,
      List.mem_filter, List.mem_finRange, true_and, interior, decide_eq_true_eq, P2L2.IsPos, h]
  have hDpick (f : Finset (Fin (P2L2.word χ m).length)) (hf : P2L2.IsPos χ m f) :
      pick v D f = P2L2.prodL χ m f := by
    change (((positions.filter _).filter _).map v).prod = ((positions.filter _).map v).prod
    rw [List.filter_filter]
    congr 2
    apply List.filter_congr
    intro k _
    by_cases hk : k ∈ f
    · have hb : interior ((P2L2.word χ m).get k) = true := decide_eq_true (hf k hk)
      simp only [hk, decide_true, hb, Bool.and_self]
    · simp [hk]
  have hDword : D.map v = (List.range (m*h)).flatMap (fun j => P2L2.blk χ (j+1)) := by
    have hget : positions.map (P2L2.word χ m).get = P2L2.word χ m := by
      rw [show positions = List.finRange (P2L2.word χ m).length from rfl, ← List.ofFn_eq_map, List.ofFn_get]
    have hblock (b : ℕ) :
        ((((P2L2.blk χ b).map (fun t => (b,t))).filter interior).map Prod.snd) =
          if b ≠ 0 ∧ b ≠ m*h+1 then P2L2.blk χ b else [] := by
      by_cases hb : b ≠ 0 ∧ b ≠ m*h+1 <;>
        simp [List.filter_map, Function.comp_def, interior, hb, List.map_map]
    calc
      _ = (((P2L2.word χ m).filter interior).map Prod.snd) := by
        apply Eq.trans _ (congrArg (fun l : List (ℕ × W) => (l.filter interior).map Prod.snd) hget)
        simp only [List.filter_map, List.map_map]
        rfl
      _ = _ := by
        rw [P2L2.word, List.filter_flatMap, List.map_flatMap]
        simp only [hblock]
        change ((List.range (m*h+2)).flatMap _ ) = _
        rw [List.range_succ, List.range_succ_eq_map]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.flatMap_map, ne_eq, not_true_eq_false, false_and, and_false, if_false, List.nil_append]
        apply List.flatMap_congr
        intro j hj
        have hj' := List.mem_range.mp hj
        simp [show j ≠ m*h by omega]
  have hListProd : (D.map (fun k => step (-1) (v k))).prod = transfer (m*h) := by
    calc
      _ = ((D.map v).map (step (-1))).prod := by rw [List.map_map]; rfl
      _ = _ := (congrArg (fun l : List W => (l.map (step (-1))).prod) hDword).trans
        (flatProd (List.range (m*h)))
  suffices hel : (period.reverse.map (step 1)).prod = P2L2.zeta1 χ by
    have htransfer : (D.map (fun k => step (-1) (v k))).prod = ((P2L2.zeta1 χ)⁻¹)^m :=
      hListProd.trans ((transferPow m).trans (congrArg (· ^ m) (cancelPeriod hel)))
    apply HXP2L3Aux.formula_of_positive_products χ hirr X m
    intro i p hi _
    have h1 : len i.1 = 0 := hi ▸ F9.Carter.reflLength_one cs
    let good := D.toFinset.powerset.filter (fun f => P2L2.prodL χ m f = p.1 ∧ f.card = len p.1)
    have hset : {f : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m f ∧
          PRINTBR.reflLen cs (P2L2.prodL χ m f) = f.card ∧ P2L2.prodL χ m f = p.1} = (good : Set _) := by
      ext f
      simp only [Set.mem_setOf_eq, Finset.mem_coe, good, Finset.mem_filter, hDpos]
      constructor
      · rintro ⟨hf, hl, hp⟩
        exact ⟨hf, hp, hp ▸ hl.symm⟩
      · rintro ⟨hf, hp, hl⟩
        exact ⟨hf, hp ▸ hl.symm, hp⟩
    have he := entries (-1) v D ((List.nodup_finRange _).filter _) (fun k _ => vRefl k) i p
    rw [htransfer] at he
    have eval : (((P2L2.zeta1 χ)⁻¹)^m) i p = (good.card : ℤ) * (-1)^len p.1 := by
      rw [he]
      have hs : (good.card : ℤ) * (-1)^len p.1 = ∑ _f ∈ good, (-1:ℤ)^len p.1 := by simp
      rw [hs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f hf
      rw [h1, hi, one_mul, zero_add, hDpick f ((hDpos f).mp hf)]
      by_cases hc : P2L2.prodL χ m f = p.1 ∧ f.card = len p.1
      · simp only [hc, if_true, hc.2]
      · simp only [hc, if_false]
    rw [hset, Set.ncard_coe_finset, eval]
    change _ = (-1:ℤ)^len p.1 * (_ * (-1)^len p.1)
    rw [mul_left_comm, ← mul_pow]
    simp
  let rev := period.reverse
  let keys := List.finRange rev.length
  have revRefl (k : Fin rev.length) : cs.IsReflection (rev.get k) := by
    have hk : rev.get k ∈ period := List.mem_reverse.mp (rev.get_mem k)
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hk
    exact blkRefl _ _ hj
  have lenPick (f : Finset (Fin rev.length)) : len (pick rev.get keys f) ≤ f.card := by
    let ks := keys.filter (fun i => decide (i ∈ f))
    have he : ks.toFinset = f := by ext i; simp [ks, keys]
    have hc : ks.length = f.card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), he]
    have hh := hlen (ks.map rev.get) (fun t ht => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
      exact revRefl k)
    simpa only [List.length_map, hc] using hh
  suffices descending : ∀ p : P2L2.NCt χ, ∃! f : Finset (Fin rev.length),
      pick rev.get keys f = p.1 ∧ f.card = len p.1 by
    ext x y
    let q := x.1⁻¹*y.1
    have hq : x.1*q = y.1 := mul_inv_cancel_left _ _
    have hiff (t : W) : x.1*t = y.1 ↔ t = q := by rw [← hq]; exact mul_left_cancel_iff
    have he := entries 1 rev.get keys (List.nodup_finRange _) (fun k _ => revRefl k) x y
    have hk : keys.map rev.get = rev := by
      rw [show keys = List.finRange rev.length from rfl, ← List.ofFn_eq_map, List.ofFn_get]
    have hw : (keys.map (fun k => step 1 (rev.get k))) = rev.map (step 1) := by
      simpa only [List.map_map, Function.comp_def] using congrArg (List.map (step 1)) hk
    rw [hw] at he
    refine he.trans ?_
    simp only [one_pow, hiff]
    change _ = if PRINTBR.absOrd cs x.1 y.1 then 1 else 0
    by_cases hor : PRINTBR.absOrd cs x.1 y.1
    · rw [ite_eq_left hor]
      let p : P2L2.NCt χ := ⟨q, HXP2L3Aux.abs_trans ((HXP2L3Aux.complement_below _ _).mpr hor) y.property⟩
      have hd : len x.1 + len q = len y.1 := hor
      have hh (n : ℕ) : len x.1 + n = len y.1 ↔ n = len q := by omega
      let good := keys.toFinset.powerset.filter (fun f => pick rev.get keys f = q ∧ f.card = len q)
      have hmem (f : Finset (Fin rev.length)) : f ∈ good ↔ pick rev.get keys f = q ∧ f.card = len q := by
        simp [good, keys]
      have heq : good.card = 1 := Finset.card_eq_one_iff_existsUnique.mpr
        (by simpa only [hmem] using descending p)
      have hs : (∑ _f ∈ good, (1:ℤ)) = 1 := by simp [heq]
      apply Eq.trans _ hs
      rw [Finset.sum_filter]
      simp only [hh]
    · rw [ite_eq_right hor]
      apply Finset.sum_eq_zero
      intro f _
      apply if_neg
      rintro ⟨hp,hc⟩
      have hle : len q ≤ f.card := hp ▸ lenPick f
      have htri : len y.1 ≤ len x.1 + len q := hq ▸ HXP2L3Aux.len_mul_le cs x.1 q
      apply hor
      change len x.1 + len q = len y.1
      omega
  let χ26 : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let simpleBlock (n : ℕ) := F26.classList χ26 (decide (Odd n))
  let simpleWord (n : ℕ) := (List.range n).flatMap simpleBlock
  have wordStep (n : ℕ) : simpleWord (n+1) = simpleWord n ++ simpleBlock n := by
    simp [simpleWord, List.range_succ]
  have wordPrefix (n : ℕ) : cs.wordProd (simpleWord n) = A n := by
    induction n with
    | zero => simp [simpleWord, A, F9.altProd]
    | succ n ih =>
      rcases Nat.even_or_odd n with he | ho
      ·
        rw [wordStep, cs.wordProd_append, ih]
        change _ = F9.altProd _ _ (n+1)
        rw [F9.Word.altProd_succ_right, if_pos he]
        congr 1
        simp only [simpleBlock, Nat.not_odd_iff_even.mpr he, decide_false]
        exact (F26.Glue.prod_eq_wordProd_classList χ26 false).symm
      ·
        rw [wordStep, cs.wordProd_append, ih]
        change _ = F9.altProd _ _ (n+1)
        rw [F9.Word.altProd_succ_right, if_neg (Nat.not_even_iff_odd.mpr ho)]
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
      simp [Function.comp_def, MulAut.conj_apply, mul_assoc]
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
        (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2), List.map_map, HXP2L3Aux.block_after]
      rfl
  have cover (t : W) (ht : cs.IsReflection t) : t ∈ rev := by
    apply List.mem_reverse.mpr
    change t ∈ (List.range h).flatMap _
    rw [← wordLabels]
    apply F2.CoxParabolic.mem_leftInvSeq_of_isLeftInversion
    have hw : A h = w := (F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)).2
    rw [wordPrefix, hw]
    exact ⟨ht, lt_of_le_of_ne ((F9.Glue.longest_univ_spec cs).2.2.2.1 _) (ht.length_mul_right_ne w)⟩
  have lenOne (t : W) (ht : cs.IsReflection t) : len t = 1 := by
    have hle := hletter t ht
    have hne : t ≠ 1 := by
      rintro rfl
      simpa using ht.length_mul_right_ne (1:W)
    have hpos : len t ≠ 0 := fun h0 => hne (HXP2L3Aux.one_of_len_zero h0)
    omega
  have hasAtom (q : W) (hq : q ≠ 1) : ∃ t, cs.IsReflection t ∧ PRINTBR.absOrd cs t q := by
    obtain ⟨l, hl, hr, he⟩ := F9.Carter.exists_list_reflLength cs q
    cases l with
    | nil => exact False.elim (hq he.symm)
    | cons t l =>
      have ht := hr t List.mem_cons_self
      have htail := hlen l (fun j hj => hr j (List.mem_cons_of_mem t hj))
      change t*l.prod = q at he
      have htq : t⁻¹*q=l.prod := by rw [← he, inv_mul_cancel_left]
      have htri : len q ≤ len t + len l.prod := he ▸ HXP2L3Aux.len_mul_le cs t l.prod
      change l.length+1 = len q at hl
      refine ⟨t,ht,?_⟩
      change len t + len (t⁻¹*q) = len q
      rw [htq]
      have := lenOne t ht
      omega
  have greedy (l : List (Fin rev.length)) (hn : l.Nodup) (q : W)
      (hc : ∀ t, cs.IsReflection t → PRINTBR.absOrd cs t q → ∃ j ∈ l, rev.get j = t) :
      ∃ f : Finset (Fin rev.length), f ⊆ l.toFinset ∧ pick rev.get l f = q ∧ f.card = len q := by
    induction l generalizing q with
    | nil =>
      have hq : q = 1 := by
        by_contra hne
        obtain ⟨t, ht, hb⟩ := hasAtom q hne
        simpa using hc t ht hb
      subst q
      exact ⟨∅,by simp,by simp [pick],(F9.Carter.reflLength_one cs).symm⟩
    | cons k l ih =>
      have hk := (List.nodup_cons.mp hn).1
      let t := rev.get k
      have ht := revRefl k
      by_cases hb : PRINTBR.absOrd cs t q
      · let r := t⁻¹*q
        have hrq : PRINTBR.absOrd cs r q := (HXP2L3Aux.complement_below _ _).mpr hb
        have hl : len t + len r = len q := hb
        have htr : t*r=q := mul_inv_cancel_left _ _
        have hnr : ¬PRINTBR.absOrd cs t r := by
          change ¬ len t + len (t⁻¹*r) = len r
          rw [show t⁻¹ = t from ht.inv, htr]
          have hh := lenOne t ht
          omega
        obtain ⟨f,hf,he,hd⟩ := ih (List.nodup_cons.mp hn).2 r (by
          intro s hs hsr
          obtain ⟨j,hj,hjt⟩ := hc s hs (HXP2L3Aux.abs_trans hsr hrq)
          exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun h => hnr (by simpa only [← hjt, h] using hsr)),hjt⟩)
        have hkf : k ∉ f := fun h => hk (List.mem_toFinset.mp (hf h))
        refine ⟨insert k f, by simpa only [List.toFinset_cons] using Finset.insert_subset_insert k hf, ?_, ?_⟩
        · have hfilter : l.filter (fun j => decide (j ∈ insert k f)) = l.filter (fun j => decide (j ∈ f)) := by
            apply List.filter_congr
            intro j hj
            simp [show j ≠ k from fun h => hk (h ▸ hj)]
          simpa only [pick, List.filter_cons, Finset.mem_insert_self, decide_true, if_true, hfilter,
            List.map_cons, List.prod_cons] using (congrArg (t * ·) he).trans htr
        · rw [Finset.card_insert_of_notMem hkf, hd, ← hl, lenOne t ht, Nat.add_comm]
      · obtain ⟨f,hf,he,hd⟩ := ih (List.nodup_cons.mp hn).2 q (by
          intro s hs hsq
          obtain ⟨j,hj,hjt⟩ := hc s hs hsq
          exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun h => hb (by simpa only [← hjt, h] using hsq)),hjt⟩)
        have hkf : k ∉ f := fun h => hk (List.mem_toFinset.mp (hf h))
        exact ⟨f, by simpa only [List.toFinset_cons] using hf.trans (Finset.subset_insert k _),
          by simpa [pick, hkf] using he, hd⟩
  let γ := (PRINTBR.coxC χ)⁻¹
  let pr (l : List (Fin rev.length)) := (l.map rev.get).prod
  have peel (i : Fin rev.length) (l : List (Fin rev.length)) (hd : len (pr (i::l)) = (i::l).length) :
      len (pr l) = l.length ∧ PRINTBR.absOrd cs (rev.get i) (pr (i::l)) ∧
        PRINTBR.absOrd cs (pr l) (pr (i::l)) := by
    have hlim := hlen (l.map rev.get) (fun t ht => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht; exact revRefl k)
    change len (pr l) ≤ (l.map rev.get).length at hlim
    rw [List.length_map] at hlim
    have ht := lenOne (rev.get i) (revRefl i)
    have hh := HXP2L3Aux.len_mul_le cs (rev.get i) (pr l)
    change len (rev.get i * pr l) ≤ len (rev.get i) + len (pr l) at hh
    change len (rev.get i * pr l) = l.length + 1 at hd
    have hcan : (rev.get i)⁻¹ * pr (i::l) = pr l := inv_mul_cancel_left _ _
    have he : PRINTBR.absOrd cs (rev.get i) (pr (i::l)) := by
      change len (rev.get i) + len _ = len (rev.get i * pr l)
      rw [hcan]; omega
    exact ⟨by omega, he, hcan ▸ (HXP2L3Aux.complement_below _ _).mpr he⟩
  suffices exclude : ∀ (l : List (Fin rev.length)), l.Pairwise (· > ·) → len (pr l) = l.length →
      PRINTBR.absOrd cs (pr l) γ → ∀ k, (∀ j ∈ l, j < k) → ¬ PRINTBR.absOrd cs (rev.get k) (pr l) by
    have unique (l r : List (Fin rev.length)) (hl : l.Pairwise (· > ·)) (hr : r.Pairwise (· > ·))
        (hd : len (pr l) = l.length) (he : pr r = pr l) (hc : len (pr r) = r.length)
        (hb : PRINTBR.absOrd cs (pr l) γ) : r = l := by
      induction l generalizing r with
      | nil =>
        apply List.length_eq_zero_iff.mp
        rw [← hc, he, hd]; rfl
      | cons i l ih =>
        cases r with
        | nil => rw [he, hd] at hc; simp at hc
        | cons j r =>
          obtain ⟨hli, hl'⟩ := List.pairwise_cons.mp hl
          obtain ⟨hrj, hr'⟩ := List.pairwise_cons.mp hr
          have hleft := peel i l hd
          have hright := peel j r hc
          have hji : j=i := by
            rcases lt_trichotomy j i with hji | hji | hij
            · exact False.elim (exclude (j::r) hr hc (he.symm ▸ hb) i
                (fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hji) (fun hk => (hrj k hk).trans hji))
                (he.symm ▸ hleft.2.1))
            · exact hji
            · exact False.elim (exclude (i::l) hl hd hb j
                (fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hij) (fun hk => (hli k hk).trans hij))
                (he ▸ hright.2.1))
          subst j
          have ht : pr r = pr l := mul_left_cancel (show rev.get i * pr r = rev.get i * pr l from he)
          exact congrArg (i :: ·) (ih r hl' hr' hleft.1 ht hright.1 (HXP2L3Aux.abs_trans hleft.2.2 hb))
    intro p
    obtain ⟨f, _, hf, hd⟩ := greedy keys (List.nodup_finRange _) p.1 (fun t ht _ => by
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp (cover t ht)
      exact ⟨k, List.mem_finRange _, hk⟩)
    refine ⟨f, ⟨hf, hd⟩, ?_⟩
    rintro z ⟨hz, hzc⟩
    let inds (s : Finset (Fin rev.length)) := (keys.filter (fun k => decide (k ∈ s))).reverse
    have indsSet (s) : (inds s).toFinset = s := by ext k; simp [inds, keys]
    have indsOrd (s) : (inds s).Pairwise (· > ·) := List.pairwise_reverse.mpr
      ((List.sortedLT_finRange rev.length).pairwise.filter _)
    have indsLen (s) : (inds s).length = s.card := by
      have hnd : (inds s).Nodup := List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
      rw [← List.toFinset_card_of_nodup hnd, indsSet]
    have indsPr (s) : pr (inds s) = (pick rev.get keys s)⁻¹ := by
      unfold pr inds pick
      rw [List.map_reverse, List.prod_reverse_noncomm, List.map_map]
      congr 2
      apply List.map_congr_left
      exact fun k _ => (revRefl k).inv
    have habs : PRINTBR.absOrd cs p.1⁻¹ γ := by
      have h := p.property
      unfold PRINTBR.absOrd at h ⊢
      rw [HXPRINTBR.reflLen_inv, inv_inv]
      change _ + PRINTBR.reflLen cs (p.1 * (PRINTBR.coxC χ)⁻¹) = _
      rw [HXP2L3Aux.left_complement_length, ← HXPRINTBR.reflLen_inv cs ((PRINTBR.coxC χ)⁻¹ * p.1),
        mul_inv_rev, inv_inv, HXPRINTBR.reflLen_inv cs (PRINTBR.coxC χ)]
      exact h
    have he : inds z = inds f := unique _ _ (indsOrd f) (indsOrd z)
      (by rw [indsPr, hf, indsLen, hd]; exact HXPRINTBR.reflLen_inv cs _)
      (by rw [indsPr, indsPr, hz, hf])
      (by rw [indsPr, hz, indsLen, hzc]; exact HXPRINTBR.reflLen_inv cs _)
      (by rwa [indsPr, hf])
    exact (indsSet z).symm.trans ((congrArg List.toFinset he).trans (indsSet f))
  let mov := PRINTBR.movSp cs
  have dimMov (t : W) : Module.finrank ℝ (mov t) = len t := (F9.carter_reflLength cs t).symm
  have movMono {a b : W} (hb : PRINTBR.absOrd cs a b) : mov a ≤ mov b := by
    let q := a⁻¹*b
    have he : a*q=b := mul_inv_cancel_left _ _
    have hs : mov b ≤ mov a ⊔ mov q := he ▸ HXPRINTBR.mov_mul cs a q
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (mov a) (mov q)
    rw [dimMov, dimMov] at hd
    have hh : len a + len q = len b := hb
    have hh' : mov b = mov a ⊔ mov q := Submodule.eq_of_le_of_finrank_le hs (by rw [dimMov]; omega)
    rw [hh']
    exact le_sup_left
  have leftShift {a b g : W} (ha : PRINTBR.absOrd cs a b) (hb : PRINTBR.absOrd cs b g) :
      PRINTBR.absOrd cs (a⁻¹*b) (a⁻¹*g) := by
    have hg := HXP2L3Aux.abs_trans ha hb
    unfold PRINTBR.absOrd at *
    rw [show (a⁻¹*b)⁻¹*(a⁻¹*g) = b⁻¹*g by group]
    omega
  have atomOfMem (l : List (Fin rev.length)) (hd : len (pr l) = l.length) (i) (hi : i ∈ l) :
      PRINTBR.absOrd cs (rev.get i) (pr l) := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      have hh := peel j l hd
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hh.2.1
      · exact HXP2L3Aux.abs_trans (ih hh.1 hi) hh.2.2
  have later (l : List (Fin rev.length)) (hd : len (pr l) = l.length) (hb : PRINTBR.absOrd cs (pr l) γ) :
      l.Pairwise (fun i j => PRINTBR.absOrd cs (rev.get j) ((rev.get i)⁻¹*γ)) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hh := peel i l hd
      have htail : PRINTBR.absOrd cs (pr l) ((rev.get i)⁻¹*γ) := by
        simpa only [pr, List.map_cons, List.prod_cons, inv_mul_cancel_left] using leftShift hh.2.1 hb
      exact List.pairwise_cons.mpr ⟨fun j hj => HXP2L3Aux.abs_trans (atomOfMem l hh.1 j hj) htail,
        ih hh.1 (HXP2L3Aux.abs_trans hh.2.2 hb)⟩
  suffices coords : ∃ (β : Fin rev.length → B →₀ ℝ) (F : Fin rev.length → (B →₀ ℝ) →ₗ[ℝ] ℝ),
      (∀ i, F9.IsPosRootOf cs (rev.get i) (β i)) ∧ (∀ i, F i (β i) = 1) ∧
      (∀ i j, i < j → F i (β j) ≤ 0) ∧ (∀ i z, z ∈ mov ((rev.get i)⁻¹*γ) → F i z = 0) by
    obtain ⟨β, F, hr, hdiag, htri, hfix⟩ := coords
    have rootMem (i) : β i ∈ mov (rev.get i) := by
      have hsub := HXPRINTBR.root_mov cs (hr i).2
      have hne : β i ≠ 0 := F9.Glue.root_ne_zero cs (hr i).1.1
      have he : mov (rev.get i) = Submodule.span ℝ {β i} := Submodule.eq_of_le_of_finrank_le hsub (by
        rw [dimMov, lenOne _ (revRefl i), finrank_span_singleton hne])
      rw [he]
      exact Submodule.subset_span (Set.mem_singleton _)
    have spanOf (l : List (Fin rev.length)) :
        mov (pr l) ≤ Submodule.span ℝ (β '' {j | j ∈ l}) := by
      induction l with
      | nil => simp [pr, mov, HXPRINTBR.mov_one]
      | cons i l ih =>
        apply (HXPRINTBR.mov_mul cs (rev.get i) (pr l)).trans
        apply sup_le
        · apply (HXPRINTBR.root_mov cs (hr i).2).trans
          apply Submodule.span_mono
          rintro z rfl
          exact ⟨i,List.mem_cons_self,rfl⟩
        · exact ih.trans (Submodule.span_mono (Set.image_mono (fun _ hj => List.mem_cons_of_mem i hj)))
    intro l hl hd hb k hk ha
    have hspan := spanOf l (movMono ha (rootMem k))
    have he : β '' {j | j ∈ l} = Set.range (fun a : Fin l.length => β (l.get a)) := by
      ext v
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
        exact ⟨j,rfl⟩
      · rintro ⟨j,rfl⟩; exact ⟨_,l.get_mem j,rfl⟩
    rw [he] at hspan
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
    have hpairs := later l hd hb
    have hn (j : Fin l.length) : c j ≤ 0 := by
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        by_contra! hcpos
        have heval := congrArg (F (l.get j)) hc
        simp only [map_sum, map_smul, smul_eq_mul] at heval
        have hle := htri (l.get j) k (hk _ (l.get_mem j))
        rw [← heval] at hle
        have hterm : ∀ a ∈ Finset.univ, a ≠ j → 0 ≤ c a * F (l.get j) (β (l.get a)) := by
          intro a _ hne
          rcases lt_or_gt_of_ne hne with ha | ha
          · exact mul_nonneg_of_nonpos_of_nonpos (ih a ha) (htri _ _ (hl.rel_get_of_lt ha))
          · rw [hfix _ _ (movMono (hpairs.rel_get_of_lt ha) (rootMem _)), mul_zero]
        have hsingle := Finset.single_le_sum (s := Finset.univ) (a := j)
          (f := fun a => c a * F (l.get j) (β (l.get a))) (fun a ha => by
            by_cases hj : a = j
            · subst a
              simpa [hdiag] using hcpos.le
            · exact hterm a ha hj) (Finset.mem_univ j)
        rw [hdiag, mul_one] at hsingle
        exact hcpos.not_ge (hsingle.trans hle)
    have hzero : β k = 0 := by
      ext b
      have h := congrArg (Finsupp.lapply (R := ℝ) (M := ℝ) b) hc
      simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul] at h
      have hn' : ∑ j, c j * β (l.get j) b ≤ 0 := Finset.sum_nonpos
        (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hn j) ((hr (l.get j)).1.2 b))
      exact le_antisymm (h ▸ hn') ((hr k).1.2 b)
    exact (F9.Glue.root_ne_zero cs (hr k).1.1) hzero
  let S := simpleWord h
  have seqEq (n : ℕ) (e : Bool) :
      (List.range n).flatMap (fun j => F26.classList χ26 (if Odd j then !e else e)) =
        F26.awList χ26 e n := by
    induction n generalizing e with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, F26.Glue.awList_succ, ← ih (!e)]
      simp only [Nat.not_odd_zero, if_false, List.append_cancel_left_eq]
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
  have lab : period = cs.leftInvSeq S := (wordLabels h).symm
  have hsize : period.length = S.length := lab ▸ cs.length_leftInvSeq S
  let pos (k : Fin rev.length) := period.length - 1 - k.val
  have poslt (k : Fin rev.length) : pos k < S.length := by
    have hk : k.val < period.length := by simpa [rev] using k.isLt
    unfold pos
    omega
  let node (k) := S[pos k]'(poslt k)
  let pre (k) := cs.wordProd (S.take (pos k))
  let sg := F9.CoxeterSystem.geometricRepresentation cs
  let β (k) : B →₀ ℝ := sg (pre k) (F9.simpleRoot (node k))
  let F (k) : (B →₀ ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply (node k)).comp (sg (pre k)⁻¹)
  have refLab (k) : rev.get k = pre k * cs.simple (node k) * (pre k)⁻¹ := by
    change period.reverse[k.val] = _
    rw [List.getElem_reverse]
    exact (List.getElem_of_eq lab (show pos k < period.length by rw [hsize]; exact poslt k)).trans
      (cs.getElem_leftInvSeq S (pos k) (poslt k))
  refine ⟨β, F, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(F26.reduced_iff cs S).mp hsred (pos k) (poslt k), pre k, node k, rfl, refLab k⟩
  · intro k
    change sg (pre k)⁻¹ (sg (pre k) (F9.simpleRoot (node k))) (node k) = 1
    rw [F9.Glue.geometricRepresentation_inv_apply_apply cs]
    exact F9.Glue.simpleRoot_apply_self _
  · intro i j hij
    have hlt : pos j < pos i := by
      have hi : i.val < period.length := by simpa [rev] using i.isLt
      have hj : j.val < period.length := by simpa [rev] using j.isLt
      change i.val < j.val at hij
      unfold pos
      omega
    let seg := (S.take (pos i)).drop (pos j)
    let tail := (S.take (pos i)).drop (pos j + 1)
    have hlenTake : (S.take (pos i)).length = pos i := by simp [Nat.min_eq_left (poslt i).le]
    have hj' : pos j < (S.take (pos i)).length := by rwa [hlenTake]
    have hs : seg = node j :: tail := by
      simpa only [seg, tail, node, List.getElem_take] using List.drop_eq_getElem_cons hj'
    have hseg : cs.IsReduced seg := (hsred.take _).drop _
    have hprod : pre i = pre j * cs.wordProd seg := by
      have hh := congrArg cs.wordProd (List.take_append_drop (pos j) (S.take (pos i)))
      simpa only [CoxeterSystem.wordProd_append, List.take_take, Nat.min_eq_left hlt.le] using hh.symm
    have hshift : (pre i)⁻¹ * pre j = (cs.wordProd seg)⁻¹ := by rw [hprod]; group
    have hd : cs.length ((cs.wordProd seg)⁻¹ * cs.simple (node j)) < cs.length (cs.wordProd seg)⁻¹ := by
      have htail := (hseg.drop 1).eq
      rw [hs] at htail
      rw [cs.length_inv, hseg.eq, hs, cs.wordProd_cons, mul_inv_rev, cs.inv_simple,
        mul_assoc, cs.simple_mul_simple_self, mul_one, cs.length_inv]
      have ht : cs.length (cs.wordProd tail) = tail.length := by simpa using htail
      simpa only [ht, List.length_cons] using Nat.lt_succ_self tail.length
    change sg (pre i)⁻¹ (sg (pre j) (F9.simpleRoot (node j))) (node i) ≤ 0
    rw [← F9.Glue.geometricRepresentation_mul_apply cs, hshift]
    exact F9.Glue.nonpos_of_length_gt cs _ _ hd (node i)
  · let base := F26.classList χ26 false ++ F26.classList χ26 true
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
    have rotate (n : ℕ) (P : List B) (x : B) (U : List B)
        (he : (List.replicate n base).flatten = P ++ x::U) :
        ∃ Q : List B, x ∉ Q ∧ cs.simple x * (cs.wordProd P)⁻¹ * γ * cs.wordProd P = cs.wordProd Q := by
      induction n generalizing P U with
      | zero => simp at he
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons] at he
        have skip (d : List B) (hP : P = base ++ d) (hU : (List.replicate n base).flatten = d ++ x::U) :
            ∃ Q : List B, x ∉ Q ∧ cs.simple x * (cs.wordProd P)⁻¹ * γ * cs.wordProd P = cs.wordProd Q := by
          obtain ⟨Q,hx,hg⟩ := ih d U hU
          refine ⟨Q,hx,?_⟩
          rw [hP, cs.wordProd_append, baseProd, ← hg]
          group
        rcases List.append_eq_append_iff.mp he with ⟨d,hP,hU⟩ | ⟨d,hB,hU⟩
        · exact skip d hP hU
        · cases d with
          | nil => exact skip [] (by simpa using hB.symm) (by simpa using hU.symm)
          | cons y d =>
            have hxy : x=y := (List.cons.inj hU).1
            subst y
            have hn := hB ▸ baseNd
            obtain ⟨_,ht,hdj⟩ := List.nodup_append'.mp hn
            have hxp : x ∉ P := fun h => hdj h List.mem_cons_self
            have hxd := (List.nodup_cons.mp ht).1
            refine ⟨d ++ P, by simpa using And.intro hxd hxp, ?_⟩
            have hγ : γ = cs.wordProd P * (cs.simple x * cs.wordProd d) := by
              rw [← baseProd, hB, cs.wordProd_append, cs.wordProd_cons]
            calc
              _ = cs.simple x * cs.simple x * (cs.wordProd d * cs.wordProd P) := by rw [hγ]; group
              _ = cs.wordProd (d++P) := by rw [cs.simple_mul_simple_self, one_mul, cs.wordProd_append]
    have coordWord (Q : List B) (x : B) (hx : x ∉ Q) (z : B →₀ ℝ) :
        sg (cs.wordProd Q) z x = z x := by
      induction Q with
      | nil => exact congrArg (fun v : B →₀ ℝ => v x) (F9.Glue.geometricRepresentation_one_apply cs _)
      | cons i Q ih =>
        have hn : x ≠ i ∧ x ∉ Q := by simpa only [List.mem_cons, not_or] using hx
        change F9.CoxeterSystem.geometricRepresentation cs (cs.wordProd (i::Q)) z x = _
        rw [cs.wordProd_cons, F9.Glue.geometricRepresentation_mul_apply]
        exact (F8.Inv.simple_apply_apply_of_ne cs i _ hn.1).trans (ih hn.2)
    intro k z hz
    let P := S.take (pos k)
    obtain ⟨extra, hExt⟩ := whole
    have hS : P ++ node k :: S.drop (pos k+1) = S := by
      have hh := List.take_append_drop (pos k) S
      rw [List.drop_eq_getElem_cons (poslt k)] at hh
      exact hh
    have hfull : (List.replicate h base).flatten = P ++ node k :: (S.drop (pos k+1) ++ extra) := by
      calc
        _ = S ++ extra := hExt.symm
        _ = (P ++ node k :: S.drop (pos k+1)) ++ extra := congrArg (· ++ extra) hS.symm
        _ = _ := by simp only [List.append_assoc, List.cons_append]
    obtain ⟨Q,hQ,hg⟩ := rotate h P (node k) _ hfull
    have hmove : (pre k)⁻¹ * ((rev.get k)⁻¹*γ) = cs.wordProd Q * (pre k)⁻¹ := by
      change cs.simple (node k) * (pre k)⁻¹ * γ * pre k = cs.wordProd Q at hg
      rw [(revRefl k).inv, refLab, ← hg]
      group
    obtain ⟨y,rfl⟩ := hz
    change F9.CoxeterSystem.geometricRepresentation cs (pre k)⁻¹ (sg ((rev.get k)⁻¹*γ) y - y) (node k) = 0
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero]
    change sg (pre k)⁻¹ (sg ((rev.get k)⁻¹*γ) y) (node k) = _
    dsimp only [sg]
    rw [← F9.Glue.geometricRepresentation_mul_apply, hmove, F9.Glue.geometricRepresentation_mul_apply]
    exact coordWord Q (node k) hQ _

namespace P2EL

/-- [EL] on principal intervals (the reduced case of Lemma 2 of the earlier paper on refined enumeration). -/
def UNIT_P2EL : Prop :=
 ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W]
  (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
  let L := ((List.range' 1 (P2L2.hC χ)).flatMap (P2L2.blk χ)).reverse
  ∀ p : P2L2.NCt χ, ∃! f : Finset (Fin L.length),
    (((List.finRange L.length).filter (fun k => decide (k ∈ f))).map L.get).prod = p.1 ∧
      f.card = PRINTBR.reflLen cs p.1

end P2EL

namespace HXP2ELAux

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

set_option maxHeartbeats 4000000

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
        (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2), List.map_map, HXP2L3Aux.block_after]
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

omit [Fintype B] [Fintype W] [DecidableEq W] in
/-- Rotating the Coxeter word at an occurrence of `x` and cancelling its first
letter leaves a word in the other simple generators. -/
private theorem rotate_word (base : List B) (γ : W) (baseNd : base.Nodup)
    (baseProd : cs.wordProd base = γ) (n : ℕ) (P : List B) (x : B) (U : List B)
    (he : (List.replicate n base).flatten = P ++ x :: U) :
    ∃ Q : List B, x ∉ Q ∧ cs.simple x * (cs.wordProd P)⁻¹ * γ * cs.wordProd P = cs.wordProd Q := by
  classical
  induction n generalizing P U with
  | zero => simp at he
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons] at he
    have skip (d : List B) (hP : P = base ++ d) (hU : (List.replicate n base).flatten = d ++ x::U) :
        ∃ Q : List B, x ∉ Q ∧ cs.simple x * (cs.wordProd P)⁻¹ * γ * cs.wordProd P = cs.wordProd Q := by
      obtain ⟨Q,hx,hg⟩ := ih d U hU
      refine ⟨Q,hx,?_⟩
      rw [hP, cs.wordProd_append, baseProd, ← hg]
      group
    rcases List.append_eq_append_iff.mp he with ⟨d,hP,hU⟩ | ⟨d,hB,hU⟩
    · exact skip d hP hU
    · cases d with
      | nil => exact skip [] (by simpa using hB.symm) (by simpa using hU.symm)
      | cons y d =>
        have hxy : x=y := (List.cons.inj hU).1
        subst y
        have hn := hB ▸ baseNd
        obtain ⟨_,ht,hdj⟩ := List.nodup_append'.mp hn
        have hxp : x ∉ P := fun h => hdj h List.mem_cons_self
        have hxd := (List.nodup_cons.mp ht).1
        refine ⟨d ++ P, by simpa using And.intro hxd hxp, ?_⟩
        have hγ : γ = cs.wordProd P * (cs.simple x * cs.wordProd d) := by
          rw [← baseProd, hB, cs.wordProd_append, cs.wordProd_cons]
        calc
          _ = cs.simple x * cs.simple x * (cs.wordProd d * cs.wordProd P) := by rw [hγ]; group
          _ = cs.wordProd (d++P) := by rw [cs.simple_mul_simple_self, one_mul, cs.wordProd_append]

private theorem period_coordinates (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    HasRootCoordinates cs (blockPeriod χ).reverse (PRINTBR.coxC χ)⁻¹ := by
  classical
  let h := P2L2.hC χ
  let period := blockPeriod χ
  let rev := period.reverse
  let γ := (PRINTBR.coxC χ)⁻¹
  obtain ⟨S, base, extra, hsred, hseq, _, baseNd, baseProd, hExt⟩ := period_word χ hirr
  have lab : period = cs.leftInvSeq S := hseq
  have revRefl (k : Fin rev.length) : cs.IsReflection (rev.get k) :=
    (period_reflections χ hirr _).mp (rev.get_mem k)
  have hsize : period.length = S.length := lab ▸ cs.length_leftInvSeq S
  let pos (k : Fin rev.length) := period.length - 1 - k.val
  have poslt (k : Fin rev.length) : pos k < S.length := by
    have hk : k.val < period.length := by simpa [rev] using k.isLt
    unfold pos
    omega
  let node (k) := S[pos k]'(poslt k)
  let pre (k) := cs.wordProd (S.take (pos k))
  let sg := F9.CoxeterSystem.geometricRepresentation cs
  let β (k) : B →₀ ℝ := sg (pre k) (F9.simpleRoot (node k))
  let F (k) : (B →₀ ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply (node k)).comp (sg (pre k)⁻¹)
  have refLab (k) : rev.get k = pre k * cs.simple (node k) * (pre k)⁻¹ := by
    change period.reverse[k.val] = _
    rw [List.getElem_reverse]
    exact (List.getElem_of_eq lab (show pos k < period.length by rw [hsize]; exact poslt k)).trans
      (cs.getElem_leftInvSeq S (pos k) (poslt k))
  refine ⟨β, F, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(F26.reduced_iff cs S).mp hsred (pos k) (poslt k), pre k, node k, rfl, refLab k⟩
  · intro k
    change sg (pre k)⁻¹ (sg (pre k) (F9.simpleRoot (node k))) (node k) = 1
    rw [F9.Glue.geometricRepresentation_inv_apply_apply cs]
    exact F9.Glue.simpleRoot_apply_self _
  · intro i j hij
    have hlt : pos j < pos i := by
      have hi : i.val < period.length := by simpa [rev] using i.isLt
      have hj : j.val < period.length := by simpa [rev] using j.isLt
      change i.val < j.val at hij
      unfold pos
      omega
    let seg := (S.take (pos i)).drop (pos j)
    let tail := (S.take (pos i)).drop (pos j + 1)
    have hlenTake : (S.take (pos i)).length = pos i := by simp [Nat.min_eq_left (poslt i).le]
    have hj' : pos j < (S.take (pos i)).length := by rwa [hlenTake]
    have hs : seg = node j :: tail := by
      simpa only [seg, tail, node, List.getElem_take] using List.drop_eq_getElem_cons hj'
    have hseg : cs.IsReduced seg := (hsred.take _).drop _
    have hprod : pre i = pre j * cs.wordProd seg := by
      have hh := congrArg cs.wordProd (List.take_append_drop (pos j) (S.take (pos i)))
      simpa only [CoxeterSystem.wordProd_append, List.take_take, Nat.min_eq_left hlt.le] using hh.symm
    have hshift : (pre i)⁻¹ * pre j = (cs.wordProd seg)⁻¹ := by rw [hprod]; group
    have hd : cs.length ((cs.wordProd seg)⁻¹ * cs.simple (node j)) < cs.length (cs.wordProd seg)⁻¹ := by
      have htail := (hseg.drop 1).eq
      rw [hs] at htail
      rw [cs.length_inv, hseg.eq, hs, cs.wordProd_cons, mul_inv_rev, cs.inv_simple,
        mul_assoc, cs.simple_mul_simple_self, mul_one, cs.length_inv]
      have ht : cs.length (cs.wordProd tail) = tail.length := by simpa using htail
      simpa only [ht, List.length_cons] using Nat.lt_succ_self tail.length
    change sg (pre i)⁻¹ (sg (pre j) (F9.simpleRoot (node j))) (node i) ≤ 0
    rw [← F9.Glue.geometricRepresentation_mul_apply cs, hshift]
    exact F9.Glue.nonpos_of_length_gt cs _ _ hd (node i)
  · have coordWord (Q : List B) (x : B) (hx : x ∉ Q) (z : B →₀ ℝ) :
        sg (cs.wordProd Q) z x = z x := by
      induction Q with
      | nil => exact congrArg (fun v : B →₀ ℝ => v x) (F9.Glue.geometricRepresentation_one_apply cs _)
      | cons i Q ih =>
        have hn : x ≠ i ∧ x ∉ Q := by simpa only [List.mem_cons, not_or] using hx
        change F9.CoxeterSystem.geometricRepresentation cs (cs.wordProd (i::Q)) z x = _
        rw [cs.wordProd_cons, F9.Glue.geometricRepresentation_mul_apply]
        exact (F8.Inv.simple_apply_apply_of_ne cs i _ hn.1).trans (ih hn.2)
    intro k z hz
    let P := S.take (pos k)
    have hS : P ++ node k :: S.drop (pos k+1) = S := by
      have hh := List.take_append_drop (pos k) S
      rw [List.drop_eq_getElem_cons (poslt k)] at hh
      exact hh
    have hfull : (List.replicate h base).flatten = P ++ node k :: (S.drop (pos k+1) ++ extra) := by
      calc
        _ = S ++ extra := hExt.symm
        _ = (P ++ node k :: S.drop (pos k+1)) ++ extra := congrArg (· ++ extra) hS.symm
        _ = _ := by simp only [List.append_assoc, List.cons_append]
    obtain ⟨Q,hQ,hg⟩ := rotate_word base γ baseNd baseProd h P (node k) _ hfull
    have hmove : (pre k)⁻¹ * ((rev.get k)⁻¹*γ) = cs.wordProd Q * (pre k)⁻¹ := by
      change cs.simple (node k) * (pre k)⁻¹ * γ * pre k = cs.wordProd Q at hg
      rw [(revRefl k).inv, refLab, ← hg]
      group
    obtain ⟨y,rfl⟩ := hz
    change F9.CoxeterSystem.geometricRepresentation cs (pre k)⁻¹ (sg ((rev.get k)⁻¹*γ) y - y) (node k) = 0
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero]
    change sg (pre k)⁻¹ (sg ((rev.get k)⁻¹*γ) y) (node k) = _
    dsimp only [sg]
    rw [← F9.Glue.geometricRepresentation_mul_apply, hmove, F9.Glue.geometricRepresentation_mul_apply]
    exact coordWord Q (node k) hQ _

local notation "ℓ" => PRINTBR.reflLen cs

private theorem reflection_length_one (t : W) (ht : cs.IsReflection t) : ℓ t = 1 := by
  have hle : ℓ t ≤ 1 := by
    have h : ℓ [t].prod ≤ [t].length :=
      F9.Carter.reflLength_le_length cs [t] (by simpa using ht) rfl
    simpa using h
  have hne : t ≠ 1 := by
    rintro rfl
    simpa using ht.length_mul_right_ne (1:W)
  have hpos : ℓ t ≠ 0 := fun h0 => hne (HXP2L3Aux.one_of_len_zero h0)
  omega

/-- The first available reflection below the target can be taken greedily. -/
private theorem greedy_subword (rev : List W)
    (revRefl : ∀ k : Fin rev.length, cs.IsReflection (rev.get k))
    (l : List (Fin rev.length)) (hn : l.Nodup) (q : W)
    (hc : ∀ t, cs.IsReflection t → PRINTBR.absOrd cs t q → ∃ j ∈ l, rev.get j = t) :
    ∃ f : Finset (Fin rev.length), f ⊆ l.toFinset ∧ pick rev.get l f = q ∧ f.card = ℓ q := by
  classical
  have hasAtom (q : W) (hq : q ≠ 1) : ∃ t, cs.IsReflection t ∧ PRINTBR.absOrd cs t q := by
    obtain ⟨l, hl, hr, he⟩ := F9.Carter.exists_list_reflLength cs q
    cases l with
    | nil => exact False.elim (hq he.symm)
    | cons t l =>
      have ht := hr t List.mem_cons_self
      have htail : ℓ l.prod ≤ l.length :=
        F9.Carter.reflLength_le_length cs l (fun j hj => hr j (List.mem_cons_of_mem t hj)) rfl
      change t*l.prod = q at he
      have htq : t⁻¹*q=l.prod := by rw [← he, inv_mul_cancel_left]
      have htri : ℓ q ≤ ℓ t + ℓ l.prod := he ▸ HXP2L3Aux.len_mul_le cs t l.prod
      change l.length+1 = ℓ q at hl
      refine ⟨t,ht,?_⟩
      change ℓ t + ℓ (t⁻¹*q) = ℓ q
      rw [htq]
      have := reflection_length_one t ht
      omega
  induction l generalizing q with
  | nil =>
    have hq : q = 1 := by
      by_contra hne
      obtain ⟨t, ht, hb⟩ := hasAtom q hne
      simpa using hc t ht hb
    subst q
    exact ⟨∅,by simp,by simp [pick],(F9.Carter.reflLength_one cs).symm⟩
  | cons k l ih =>
    have hk := (List.nodup_cons.mp hn).1
    let t := rev.get k
    have ht := revRefl k
    by_cases hb : PRINTBR.absOrd cs t q
    · let r := t⁻¹*q
      have hrq : PRINTBR.absOrd cs r q := (HXP2L3Aux.complement_below _ _).mpr hb
      have hl : ℓ t + ℓ r = ℓ q := hb
      have htr : t*r=q := mul_inv_cancel_left _ _
      have hnr : ¬PRINTBR.absOrd cs t r := by
        change ¬ ℓ t + ℓ (t⁻¹*r) = ℓ r
        rw [show t⁻¹ = t from ht.inv, htr]
        have hh := reflection_length_one t ht
        omega
      obtain ⟨f,hf,he,hd⟩ := ih (List.nodup_cons.mp hn).2 r (by
        intro s hs hsr
        obtain ⟨j,hj,hjt⟩ := hc s hs (HXP2L3Aux.abs_trans hsr hrq)
        exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun h => hnr (by simpa only [← hjt, h] using hsr)),hjt⟩)
      have hkf : k ∉ f := fun h => hk (List.mem_toFinset.mp (hf h))
      refine ⟨insert k f, by simpa only [List.toFinset_cons] using Finset.insert_subset_insert k hf, ?_, ?_⟩
      · have hfilter : l.filter (fun j => decide (j ∈ insert k f)) = l.filter (fun j => decide (j ∈ f)) := by
          apply List.filter_congr
          intro j hj
          simp [show j ≠ k from fun h => hk (h ▸ hj)]
        simpa only [pick, List.filter_cons, Finset.mem_insert_self, decide_true, ite_true, hfilter,
          List.map_cons, List.prod_cons] using (congrArg (t * ·) he).trans htr
      · rw [Finset.card_insert_of_notMem hkf, hd, ← hl, reflection_length_one t ht, Nat.add_comm]
    · obtain ⟨f,hf,he,hd⟩ := ih (List.nodup_cons.mp hn).2 q (by
        intro s hs hsq
        obtain ⟨j,hj,hjt⟩ := hc s hs hsq
        exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun h => hb (by simpa only [← hjt, h] using hsq)),hjt⟩)
      have hkf : k ∉ f := fun h => hk (List.mem_toFinset.mp (hf h))
      exact ⟨f, by simpa only [List.toFinset_cons] using hf.trans (Finset.subset_insert k _),
        by simpa [pick, hkf] using he, hd⟩

private theorem peel (rev : List W) (revRefl : ∀ k : Fin rev.length, cs.IsReflection (rev.get k))
    (i : Fin rev.length) (l : List (Fin rev.length)) (hd : ℓ (positionProd rev (i :: l)) = (i :: l).length) :
    ℓ (positionProd rev l) = l.length ∧ PRINTBR.absOrd cs (rev.get i) (positionProd rev (i :: l)) ∧
      PRINTBR.absOrd cs (positionProd rev l) (positionProd rev (i :: l)) := by
  have hlim : ℓ (positionProd rev l) ≤ (l.map rev.get).length :=
    F9.Carter.reflLength_le_length cs (l.map rev.get) (fun t ht => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
      exact revRefl k) rfl
  rw [List.length_map] at hlim
  have ht := reflection_length_one (rev.get i) (revRefl i)
  have hh := HXP2L3Aux.len_mul_le cs (rev.get i) (positionProd rev l)
  change ℓ (rev.get i * positionProd rev l) ≤ ℓ (rev.get i) + ℓ (positionProd rev l) at hh
  change ℓ (rev.get i * positionProd rev l) = l.length + 1 at hd
  have hcan : (rev.get i)⁻¹ * positionProd rev (i::l) = positionProd rev l := inv_mul_cancel_left _ _
  have he : PRINTBR.absOrd cs (rev.get i) (positionProd rev (i::l)) := by
    change ℓ (rev.get i) + ℓ _ = ℓ (rev.get i * positionProd rev l)
    rw [hcan]; omega
  exact ⟨by omega, he, hcan ▸ (HXP2L3Aux.complement_below _ _).mpr he⟩

/-- A larger position cannot supply a reflection below the product of a strictly
decreasing reduced list in the interval below `γ`. -/
private theorem exclude_larger (rev : List W) (γ : W)
    (revRefl : ∀ k : Fin rev.length, cs.IsReflection (rev.get k))
    (coords : HasRootCoordinates cs rev γ) :
    ∀ (l : List (Fin rev.length)), l.Pairwise (· > ·) → ℓ (positionProd rev l) = l.length →
      PRINTBR.absOrd cs (positionProd rev l) γ →
      ∀ k, (∀ j ∈ l, j < k) → ¬ PRINTBR.absOrd cs (rev.get k) (positionProd rev l) := by
  classical
  let mov := PRINTBR.movSp cs
  have dimMov (t : W) : Module.finrank ℝ (mov t) = ℓ t := (F9.carter_reflLength cs t).symm
  have movMono {a b : W} (hb : PRINTBR.absOrd cs a b) : mov a ≤ mov b := by
    let q := a⁻¹*b
    have he : a*q=b := mul_inv_cancel_left _ _
    have hs : mov b ≤ mov a ⊔ mov q := he ▸ HXPRINTBR.mov_mul cs a q
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (mov a) (mov q)
    rw [dimMov, dimMov] at hd
    have hh : ℓ a + ℓ q = ℓ b := hb
    have hh' : mov b = mov a ⊔ mov q := Submodule.eq_of_le_of_finrank_le hs (by rw [dimMov]; omega)
    rw [hh']
    exact le_sup_left
  have leftShift {a b g : W} (ha : PRINTBR.absOrd cs a b) (hb : PRINTBR.absOrd cs b g) :
      PRINTBR.absOrd cs (a⁻¹*b) (a⁻¹*g) := by
    have hg := HXP2L3Aux.abs_trans ha hb
    unfold PRINTBR.absOrd at *
    rw [show (a⁻¹*b)⁻¹*(a⁻¹*g) = b⁻¹*g by group]
    omega
  have atomOfMem (l : List (Fin rev.length)) (hd : ℓ (positionProd rev l) = l.length) (i) (hi : i ∈ l) :
      PRINTBR.absOrd cs (rev.get i) (positionProd rev l) := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      have hh := peel rev revRefl j l hd
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hh.2.1
      · exact HXP2L3Aux.abs_trans (ih hh.1 hi) hh.2.2
  have later (l : List (Fin rev.length)) (hd : ℓ (positionProd rev l) = l.length) (hb : PRINTBR.absOrd cs (positionProd rev l) γ) :
      l.Pairwise (fun i j => PRINTBR.absOrd cs (rev.get j) ((rev.get i)⁻¹*γ)) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hh := peel rev revRefl i l hd
      have htail : PRINTBR.absOrd cs (positionProd rev l) ((rev.get i)⁻¹*γ) := by
        simpa only [positionProd, List.map_cons, List.prod_cons, inv_mul_cancel_left] using leftShift hh.2.1 hb
      exact List.pairwise_cons.mpr ⟨fun j hj => HXP2L3Aux.abs_trans (atomOfMem l hh.1 j hj) htail,
        ih hh.1 (HXP2L3Aux.abs_trans hh.2.2 hb)⟩
  obtain ⟨β, F, hr, hdiag, htri, hfix⟩ := coords
  have rootMem (i) : β i ∈ mov (rev.get i) := by
    have hsub := HXPRINTBR.root_mov cs (hr i).2
    have hne : β i ≠ 0 := F9.Glue.root_ne_zero cs (hr i).1.1
    have he : mov (rev.get i) = Submodule.span ℝ {β i} := Submodule.eq_of_le_of_finrank_le hsub (by
      rw [dimMov, reflection_length_one _ (revRefl i), finrank_span_singleton hne])
    rw [he]
    exact Submodule.subset_span (Set.mem_singleton _)
  have spanOf (l : List (Fin rev.length)) :
      mov (positionProd rev l) ≤ Submodule.span ℝ (β '' {j | j ∈ l}) := by
    induction l with
    | nil => simp [positionProd, mov, HXPRINTBR.mov_one]
    | cons i l ih =>
      apply (HXPRINTBR.mov_mul cs (rev.get i) (positionProd rev l)).trans
      apply sup_le
      · apply (HXPRINTBR.root_mov cs (hr i).2).trans
        apply Submodule.span_mono
        rintro z rfl
        exact ⟨i,List.mem_cons_self,rfl⟩
      · exact ih.trans (Submodule.span_mono (Set.image_mono (fun _ hj => List.mem_cons_of_mem i hj)))
  intro l hl hd hb k hk ha
  have hspan := spanOf l (movMono ha (rootMem k))
  have he : β '' {j | j ∈ l} = Set.range (fun a : Fin l.length => β (l.get a)) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨_,l.get_mem j,rfl⟩
  rw [he] at hspan
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hpairs := later l hd hb
  have hn (j : Fin l.length) : c j ≤ 0 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_contra! hcpos
      have heval := congrArg (F (l.get j)) hc
      simp only [map_sum, map_smul, smul_eq_mul] at heval
      have hle := htri (l.get j) k (hk _ (l.get_mem j))
      rw [← heval] at hle
      have hterm : ∀ a ∈ Finset.univ, a ≠ j → 0 ≤ c a * F (l.get j) (β (l.get a)) := by
        intro a _ hne
        rcases lt_or_gt_of_ne hne with ha | ha
        · exact mul_nonneg_of_nonpos_of_nonpos (ih a ha) (htri _ _ (hl.rel_get_of_lt ha))
        · rw [hfix _ _ (movMono (hpairs.rel_get_of_lt ha) (rootMem _)), mul_zero]
      have hsingle := Finset.single_le_sum (s := Finset.univ) (a := j)
        (f := fun a => c a * F (l.get j) (β (l.get a))) (fun a ha => by
          by_cases hj : a = j
          · subst a
            simpa [hdiag] using hcpos.le
          · exact hterm a ha hj) (Finset.mem_univ j)
      rw [hdiag, mul_one] at hsingle
      exact hcpos.not_ge (hsingle.trans hle)
  have hzero : β k = 0 := by
    ext b
    have h := congrArg (Finsupp.lapply (R := ℝ) (M := ℝ) b) hc
    simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul] at h
    have hn' : ∑ j, c j * β (l.get j) b ≤ 0 := Finset.sum_nonpos
      (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hn j) ((hr (l.get j)).1.2 b))
    exact le_antisymm (h ▸ hn') ((hr k).1.2 b)
  exact (F9.Glue.root_ne_zero cs (hr k).1.1) hzero

private theorem decreasing_unique (rev : List W) (γ : W)
    (revRefl : ∀ k : Fin rev.length, cs.IsReflection (rev.get k))
    (coords : HasRootCoordinates cs rev γ)
    (l r : List (Fin rev.length)) (hl : l.Pairwise (· > ·)) (hr : r.Pairwise (· > ·))
    (hd : ℓ (positionProd rev l) = l.length) (he : positionProd rev r = positionProd rev l)
    (hc : ℓ (positionProd rev r) = r.length)
    (hb : PRINTBR.absOrd cs (positionProd rev l) γ) : r = l := by
  have exclude := exclude_larger rev γ revRefl coords
  induction l generalizing r with
  | nil =>
    apply List.length_eq_zero_iff.mp
    rw [← hc, he, hd]; rfl
  | cons i l ih =>
    cases r with
    | nil => rw [he, hd] at hc; simp at hc
    | cons j r =>
      obtain ⟨hli, hl'⟩ := List.pairwise_cons.mp hl
      obtain ⟨hrj, hr'⟩ := List.pairwise_cons.mp hr
      have hleft := peel rev revRefl i l hd
      have hright := peel rev revRefl j r hc
      have hji : j=i := by
        rcases lt_trichotomy j i with hji | hji | hij
        · exact False.elim (exclude (j::r) hr hc (he.symm ▸ hb) i
            (fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hji) (fun hk => (hrj k hk).trans hji))
            (he.symm ▸ hleft.2.1))
        · exact hji
        · exact False.elim (exclude (i::l) hl hd hb j
            (fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hij) (fun hk => (hli k hk).trans hij))
            (he ▸ hright.2.1))
      subst j
      have ht : positionProd rev r = positionProd rev l :=
        mul_left_cancel (show rev.get i * positionProd rev r = rev.get i * positionProd rev l from he)
      exact congrArg (i :: ·) (ih r hl' hr' hleft.1 ht hright.1 (HXP2L3Aux.abs_trans hleft.2.2 hb))

end HXP2ELAux

theorem P2EL.unitProof_P2EL : P2EL.UNIT_P2EL := by
  classical
  intro B W _ _ _ _ M cs χ hirr
  have period_eq : (List.range' 1 (P2L2.hC χ)).flatMap (P2L2.blk χ) = HXP2ELAux.blockPeriod χ := by
    simp only [HXP2ELAux.blockPeriod, List.range'_eq_map_range, List.flatMap_map]
    exact List.flatMap_congr fun j _ => congrArg (P2L2.blk χ) (Nat.add_comm 1 j)
  rw [period_eq]
  let rev := (HXP2ELAux.blockPeriod χ).reverse
  let keys := List.finRange rev.length
  let γ := (PRINTBR.coxC χ)⁻¹
  change ∀ p : P2L2.NCt χ, ∃! f : Finset (Fin rev.length),
    HXP2ELAux.pick rev.get keys f = p.1 ∧ f.card = PRINTBR.reflLen cs p.1
  have revRefl (k : Fin rev.length) : cs.IsReflection (rev.get k) :=
    (HXP2ELAux.period_reflections χ hirr _).mp (rev.get_mem k)
  have unique := HXP2ELAux.decreasing_unique rev γ revRefl (HXP2ELAux.period_coordinates χ hirr)
  intro p
  obtain ⟨f, _, hf, hd⟩ := HXP2ELAux.greedy_subword rev revRefl keys (List.nodup_finRange _) p.1 (fun t ht _ => by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((HXP2ELAux.period_reflections χ hirr t).mpr ht)
    exact ⟨k, List.mem_finRange _, hk⟩)
  refine ⟨f, ⟨hf, hd⟩, ?_⟩
  rintro z ⟨hz, hzc⟩
  let inds (s : Finset (Fin rev.length)) := (keys.filter (fun k => decide (k ∈ s))).reverse
  have indsSet (s) : (inds s).toFinset = s := by ext k; simp [inds, keys]
  have indsOrd (s) : (inds s).Pairwise (· > ·) := List.pairwise_reverse.mpr
    ((List.sortedLT_finRange rev.length).pairwise.filter _)
  have indsLen (s) : (inds s).length = s.card := by
    have hnd : (inds s).Nodup := List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
    rw [← List.toFinset_card_of_nodup hnd, indsSet]
  have indsPr (s) : HXP2ELAux.positionProd rev (inds s) = (HXP2ELAux.pick rev.get keys s)⁻¹ := by
    unfold HXP2ELAux.positionProd inds HXP2ELAux.pick
    rw [List.map_reverse, List.prod_reverse_noncomm, List.map_map]
    congr 2
    apply List.map_congr_left
    exact fun k _ => (revRefl k).inv
  have habs : PRINTBR.absOrd cs p.1⁻¹ γ := by
    have h := p.property
    unfold PRINTBR.absOrd at h ⊢
    rw [HXPRINTBR.reflLen_inv, inv_inv]
    change _ + PRINTBR.reflLen cs (p.1 * (PRINTBR.coxC χ)⁻¹) = _
    rw [HXP2L3Aux.left_complement_length, ← HXPRINTBR.reflLen_inv cs ((PRINTBR.coxC χ)⁻¹ * p.1),
      mul_inv_rev, inv_inv, HXPRINTBR.reflLen_inv cs (PRINTBR.coxC χ)]
    exact h
  have he : inds z = inds f := unique _ _ (indsOrd f) (indsOrd z)
    (by rw [indsPr, hf, indsLen, hd]; exact HXPRINTBR.reflLen_inv cs _)
    (by rw [indsPr, indsPr, hz, hf])
    (by rw [indsPr, hz, indsLen, hzc]; exact HXPRINTBR.reflLen_inv cs _)
    (by rwa [indsPr, hf])
  exact (indsSet z).symm.trans ((congrArg List.toFinset he).trans (indsSet f))
