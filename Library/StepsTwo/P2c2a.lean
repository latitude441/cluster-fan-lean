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

namespace P2T1

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

end Defs

end P2T1

namespace P2L1F

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

end Defs

end P2L1F

namespace P2C2

open Finset F1 F16

end P2C2

namespace P2C2A

end P2C2A

namespace HXP2C2AAux

open Finset F1 F16

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

omit [DecidableEq B] in
private theorem isFlat_bot (χ : F16.Bicolouring cs) : P2T1.IsFlat cs ⊥ := by
  classical
  let A := (univ : Finset B).image cs.simple
  refine ⟨A, ?_, le_antisymm bot_le ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact cs.isReflection_simple i
  · intro v hv
    simp only [Submodule.mem_iInf] at hv
    have hs (i : B) : HXPRINTBR.sg cs (cs.simple i) v = v :=
      HXPRINTBR.mem_fix.mp (hv _ (mem_image_of_mem cs.simple (mem_univ i)))
    have hg := cs.simple_induction (p := fun w => HXPRINTBR.sg cs w v = v)
      (PRINTBR.coxC χ) hs (HXPRINTBR.sg_one cs v) (by
        intro a b ha hb
        rw [HXPRINTBR.sg_mul, hb, ha])
    have hfix := HXPRINTBR.mem_fix.mpr hg
    rwa [HXPRINTBR.fix_c_bot cs χ] at hfix

omit [DecidableEq B] in
private theorem chiX_line (χ : F16.Bicolouring cs)
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hk : Module.finrank ℝ X = 1)
    (t : ℤ) : P2T1.chiX cs μ X t = t - 1 := by
  classical
  have hb := isFlat_bot cs χ
  have hne : (⊥ : Submodule ℝ (B →₀ ℝ)) ≠ X := by
    intro e
    subst X
    simp at hk
  have interval (Z : Submodule ℝ (B →₀ ℝ)) :
      (P2T1.IsFlat cs Z ∧ Z ≤ X) ↔ Z ∈ ({⊥, X} : Finset _) := by
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, hle⟩
      by_cases e : Z = X
      · exact Or.inr e
      · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle e)
        exact Or.inl (Submodule.finrank_eq_zero.mp (by omega))
    · rintro (rfl | rfl)
      · exact ⟨hb, bot_le⟩
      · exact ⟨hX, le_rfl⟩
  have hsum := hμ.2 X ⊥ hX hb bot_le hne
  simp only [bot_le, true_and] at hsum
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => interval Z)] at hsum
  simp [hne, hμ.1 X hX] at hsum
  unfold P2T1.chiX
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => interval Z)]
  simp [hne, hμ.1 X hX, hk]
  omega

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
private theorem interH_isCFlat (C : Set W) : P2L1F.IsCFlat cs C (P2L1F.interH cs C) := by
  classical
  refine ⟨C.toFinset, fun _ ht => Set.mem_toFinset.mp ht, ?_⟩
  simp only [P2L1F.interH, Set.mem_toFinset]

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem interH_le_of_isCFlat {C : Set W} {F : Submodule ℝ (B →₀ ℝ)}
    (hF : P2L1F.IsCFlat cs C F) : P2L1F.interH cs C ≤ F := by
  obtain ⟨A, hA, rfl⟩ := hF
  exact le_iInf fun t => le_iInf fun ht =>
    iInf_le_of_le t (iInf_le _ (hA t ht))

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem PC_eq_interH_of_isComp {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : P2L1F.IsComp cs Y C) : P2L1F.PC cs C Y = P2L1F.interH cs C := by
  obtain ⟨t, _, hclass⟩ := hC
  unfold P2L1F.PC
  congr 1
  ext s
  refine ⟨fun h => h.1, fun hs => ⟨hs, ?_⟩⟩
  rw [hclass] at hs
  exact hs.1.2

omit [DecidableEq B] [DecidableEq W] in
private theorem chiC_interH {C : Set W}
    {ν : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ}
    (hν : P2L1F.IsMobiusC cs C ν) (t : ℚ) :
    P2L1F.chiC cs C ν (P2L1F.interH cs C) t = 1 := by
  classical
  have hmin := interH_isCFlat cs C
  have hdim : Module.finrank ℝ (P2L1F.interH cs C) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (Submodule.finrank_le (P2L1F.interH cs C))
  have hexp : Module.finrank ℝ (P2L1F.interH cs C) - (Fintype.card B - P2L1F.rankC cs C) = 0 := by
    unfold P2L1F.rankC
    omega
  have interval (F : Submodule ℝ (B →₀ ℝ)) :
      (P2L1F.IsCFlat cs C F ∧ F ≤ P2L1F.interH cs C) ↔ F ∈ ({P2L1F.interH cs C} : Finset _) := by
    rw [mem_singleton]
    exact ⟨fun ⟨hF, hle⟩ => le_antisymm hle (interH_le_of_isCFlat cs hF),
      fun e => e.symm ▸ ⟨hmin, le_rfl⟩⟩
  unfold P2L1F.chiC
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {F} _ => interval F)]
  simp [hexp, hν.1 _ hmin]

omit [DecidableEq B] [DecidableEq W] in
private theorem componentProduct_self {Y : Submodule ℝ (B →₀ ℝ)}
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (hν : ∀ C, P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)) :
    (∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs Y C),
      (-1 : ℚ) ^ P2L1F.dimXC cs C Y *
        P2L1F.chiC cs C (ν C) (P2L1F.PC cs C Y) (-(1 + P2L1F.coxNumC cs C))) = 1 := by
  classical
  apply finprod_eq_one_of_forall_eq_one
  intro C
  rw [finprod_eq_dif]
  split_ifs with hC
  · have hP := PC_eq_interH_of_isComp cs hC
    have hd : P2L1F.dimXC cs C Y = 0 := by
      unfold P2L1F.dimXC
      rw [hP]
      exact Nat.sub_self _
    rw [hd, hP, chiC_interH cs (hν C hC)]
    norm_num
  · rfl

omit [DecidableEq B] in
private theorem cor2_line (χ : F16.Bicolouring cs)
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hk : Module.finrank ℝ X = 1)
    (hν : ∀ C, P2L1F.IsComp cs X C → P2L1F.IsMobiusC cs C (ν C)) :
    (Module.finrank ℝ X : ℚ) * ((-1) ^ Module.finrank ℝ X *
      (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℚ)) =
    ((P2L2.hC χ : ℚ) + 2) *
      ∑ᶠ (L : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X),
        ∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs L C),
          (-1) ^ P2L1F.dimXC cs C X *
            P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (-(1 + P2L1F.coxNumC cs C)) := by
  classical
  have lines (L : Submodule ℝ (B →₀ ℝ)) :
      (P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X) ↔ L ∈ ({X} : Finset _) := by
    rw [mem_singleton]
    exact ⟨fun ⟨_, hd, hle⟩ => Submodule.eq_of_le_of_finrank_le hle (by omega),
      fun e => e.symm ▸ ⟨hX, hk, le_rfl⟩⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {L} _ => lines L), sum_singleton,
    componentProduct_self cs ν hν, chiX_line cs χ hμ hX hk, hk]
  push_cast
  ring

set_option quotPrecheck false in
local notation "wordFaces(" cs "," χ "," X "," m ")" =>
  ({f : Finset (Fin (P2L2.word χ m).length) | P2L2.IsFace χ m f ∧
    P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ))} : Set _)

set_option quotPrecheck false in
local notation "faceDegree(" cs "," χ "," X "," m "," j ")" =>
  ({f : Finset (Fin (P2L2.word χ m).length) | f ∈ wordFaces(cs,χ,X,m) ∧ j ∈ f} : Set _).ncard

omit [DecidableEq B] [DecidableEq W] in
private theorem wordFace_card (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ)
    {f : Finset (Fin (P2L2.word χ m).length)} (hf : f ∈ wordFaces(cs,χ,X,m)) :
    f.card = Module.finrank ℝ X := by
  obtain ⟨⟨hlen, hle⟩, u, hu⟩ := hf
  let p := P2L2.prodL χ m f
  let g := PRINTBR.coxC χ
  have hq : PRINTBR.reflLen cs (p⁻¹ * g) + Module.finrank ℝ (PRINTBR.fixSp cs (p⁻¹ * g)) =
      Fintype.card B := F9.carter_reflLength_add_finrank_ker cs _
  have hg : PRINTBR.reflLen cs g + Module.finrank ℝ (PRINTBR.fixSp cs (PRINTBR.coxC χ)) =
      Fintype.card B := F9.carter_reflLength_add_finrank_ker cs _
  rw [HXPRINTBR.fix_c_bot cs χ, finrank_bot, Nat.add_zero] at hg
  have hinj : Function.Injective (HXPRINTBR.sg cs u) :=
    (show Function.LeftInverse (HXPRINTBR.sg cs u⁻¹) (HXPRINTBR.sg cs u) from
      HXPRINTBR.sg_inv_sg cs u).injective
  have hd := (Submodule.equivMapOfInjective (HXPRINTBR.sg cs u) hinj X).finrank_eq
  change PRINTBR.fixSp cs (p⁻¹ * g) = X.map (HXPRINTBR.sg cs u) at hu
  rw [← hu] at hd
  change PRINTBR.reflLen cs p + PRINTBR.reflLen cs (p⁻¹ * g) = PRINTBR.reflLen cs g at hle
  change PRINTBR.reflLen cs p = f.card at hlen
  omega

omit [DecidableEq B] [DecidableEq W] in
private theorem sum_faceDegree (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) :
    (∑ j : Fin (P2L2.word χ m).length, faceDegree(cs,χ,X,m,j)) =
      Module.finrank ℝ X * P2L3.Fall cs χ X m := by
  classical
  let fs := wordFaces(cs,χ,X,m).toFinset
  have hn : fs.card = P2L3.Fall cs χ X m :=
    (Set.ncard_eq_toFinset_card' wordFaces(cs,χ,X,m)).symm
  have hj (j : Fin (P2L2.word χ m).length) :
      (fs.bipartiteAbove (fun i f => i ∈ f) j).card = faceDegree(cs,χ,X,m,j) := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext f
    simp [fs]
  have hf (f : Finset (Fin (P2L2.word χ m).length)) :
      univ.bipartiteBelow (fun i s => i ∈ s) f = f := by
    ext j
    simp
  calc
    _ = ∑ j, (fs.bipartiteAbove (fun i f => i ∈ f) j).card := sum_congr rfl fun j _ => (hj j).symm
    _ = ∑ f ∈ fs, (univ.bipartiteBelow (fun i s => i ∈ s) f).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ f ∈ fs, Module.finrank ℝ X := by
      refine sum_congr rfl fun f hmem => ?_
      rw [hf]
      exact wordFace_card cs χ X m (Set.mem_toFinset.mp hmem)
    _ = _ := by simp [hn, Nat.mul_comm]

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem blk_isReflection (χ : F16.Bicolouring cs) :
    ∀ (i : ℕ) (t : W), t ∈ P2L2.blk χ i → cs.IsReflection t
  | 0, _, ht => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact cs.isReflection_simple i
  | 1, _, ht => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact cs.isReflection_simple i
  | i + 2, _, ht => by
    obtain ⟨t, hprev, rfl⟩ := List.mem_map.mp ht
    simpa only [inv_inv] using
      HXPRINTBR.isRefl_conj cs (PRINTBR.coxC χ)⁻¹ (blk_isReflection χ i t hprev)

set_option quotPrecheck false in
local notation "altPrefix(" χ "," n ")" => F9.altProd (F16.Bicolouring.prod χ false) (F16.Bicolouring.prod χ true) n

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem classProd_conj_simple (χ : F16.Bicolouring cs) (i : B) (b : Bool) (hi : χ.colour i = b) :
    χ.prod b * cs.simple i * (χ.prod b)⁻¹ = cs.simple i := by
  have hc : Commute (cs.simple i) (χ.prod b) := by
    unfold F16.Bicolouring.prod
    apply noncommProd_commute
    intro j hj
    exact χ.comm i j (hi.trans (mem_filter.mp hj).2.symm)
  rw [← hc.eq]
  group

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem mem_blk_altPrefix (χ : F16.Bicolouring cs) :
    ∀ (n : ℕ) (t : W), t ∈ P2L2.blk χ n ↔
      ∃ i : B, χ.colour i = decide (Even n) ∧ altPrefix(χ,n) * cs.simple i * altPrefix(χ,n)⁻¹ = t
  | 0, t => by simp [P2L2.blk, F9.altProd]
  | 1, t => by
    simp only [P2L2.blk, List.mem_map, mem_toList, mem_filter, mem_univ, true_and,
      Nat.not_even_one, decide_false, F9.Word.altProd_one]
    exact exists_congr fun i => and_congr_right fun hi => by rw [classProd_conj_simple cs χ i false hi]
  | n + 2, t => by
    have hA : altPrefix(χ,n+2) = (PRINTBR.coxC χ)⁻¹ * altPrefix(χ,n) := by
      change χ.prod false * (χ.prod true * _) = _
      rw [PRINTBR.coxC, mul_inv_rev, HXPRINTBR.prod_inv_self cs χ false, HXPRINTBR.prod_inv_self cs χ true,
        mul_assoc]
    have he : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
    simp only [hA, he]
    change t ∈ (P2L2.blk χ n).map _ ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (mem_blk_altPrefix χ n a).mp ha
      exact ⟨i, hi, by group⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, (mem_blk_altPrefix χ n _).mpr ⟨i, hi, rfl⟩, by group⟩

omit [DecidableEq B] [DecidableEq W] in
/-- The block after one Coxeter period contains exactly the same reflections. -/
private theorem blk_period (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (k : ℕ) (t : W) :
    t ∈ P2L2.blk χ (P2L2.hC χ + k) ↔ t ∈ P2L2.blk χ k := by
  let h := P2L2.hC χ
  let w := F20.longest cs Set.univ
  let o := F20.opp cs Set.univ
  let χ' := F20.Glue.ofF16 χ
  have hw : altPrefix(χ,h) = w := (F20.Glue.lemmaAW_word cs hirr χ').2
  have hop := F20.Glue.opp_univ_spec cs
  have hcol := F20.path_COR cs hirr χ'
  have color (i : B) : χ.colour (o i) = if Even h then χ.colour i else !(χ.colour i) := by
    by_cases he : Even h
    · rw [ite_eq_left he]
      exact (hcol.2.1.mp he) i
    · rw [ite_eq_right he]
      have hn : χ.colour (o i) ≠ χ.colour i := hcol.2.2.2 (Nat.not_even_iff_odd.mp he) i
      cases h₁ : χ.colour (o i) <;> cases h₂ : χ.colour i <;> simp_all
  have swapColour {b d : Bool} (e : ∀ i : B, χ.colour i = b ↔ χ.colour (o i) = d) (z : W) :
      (∃ i : B, χ.colour i = b ∧ w * cs.simple i * w⁻¹ = z) ↔
      ∃ j : B, χ.colour j = d ∧ cs.simple j = z := by
    have hc (i : B) : w * cs.simple i * w⁻¹ = cs.simple (o i) := by
      rw [show w⁻¹ = w from F20.Glue.longest_inv cs]
      exact hop.2.1 i
    simp_rw [hc]
    constructor
    · rintro ⟨i, hi, hz⟩
      exact ⟨o i, (e i).mp hi, hz⟩
    · rintro ⟨j, hj, hz⟩
      have hjj : o (o j) = j := hop.1 j
      exact ⟨o j, (e _).mpr (hjj.symm ▸ hj), hjj.symm ▸ hz⟩
  have base (z : W) : z ∈ P2L2.blk χ h ↔ z ∈ P2L2.blk χ 0 := by
    rw [mem_blk_altPrefix cs χ, hw]
    have e (i : B) : χ.colour i = decide (Even h) ↔ χ.colour (o i) = true := by
      rw [color]
      by_cases he : Even h <;> cases χ.colour i <;> simp [he]
    simpa [P2L2.blk] using swapColour e z
  have nextBlock (z : W) : z ∈ P2L2.blk χ (h + 1) ↔ z ∈ P2L2.blk χ 1 := by
    let c := if Even h then χ.prod false else χ.prod true
    have hw' : altPrefix(χ,h+1) = w * c := by rw [F9.Word.altProd_succ_right, hw]
    have hc (i : B) (hi : χ.colour i = decide (Even (h + 1))) :
        c * cs.simple i * c⁻¹ = cs.simple i := by
      by_cases he : Even h
      · simpa only [c, ite_eq_left he] using classProd_conj_simple cs χ i false (by
          simpa [Nat.even_add_one, he] using hi)
      · simpa only [c, ite_eq_right he] using classProd_conj_simple cs χ i true (by
          simpa [Nat.even_add_one, he] using hi)
    have e (i : B) : χ.colour i = decide (Even (h+1)) ↔ χ.colour (o i) = false := by
      rw [color]
      by_cases he : Even h <;> cases χ.colour i <;> simp [Nat.even_add_one, he]
    rw [mem_blk_altPrefix cs χ, hw']
    calc
      _ ↔ ∃ i : B, χ.colour i = decide (Even (h+1)) ∧ w * cs.simple i * w⁻¹ = z := by
        refine exists_congr fun i => and_congr_right fun hi => ?_
        rw [show w * c * cs.simple i * (w * c)⁻¹ = w * (c * cs.simple i * c⁻¹) * w⁻¹ by group, hc i hi]
      _ ↔ _ := by simpa [P2L2.blk] using swapColour e z
  change t ∈ P2L2.blk χ (h + k) ↔ _
  induction k using Nat.twoStepInduction generalizing t with
  | zero => exact base t
  | one => exact nextBlock t
  | more k ih _ =>
    rw [show h + (k + 2) = (h + k) + 2 by omega]
    change t ∈ (P2L2.blk χ (h + k)).map _ ↔ t ∈ (P2L2.blk χ k).map _
    simp only [List.mem_map]
    exact exists_congr fun z => and_congr_left fun _ => ih z

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem blk_nodup (χ : F16.Bicolouring cs) : ∀ n, (P2L2.blk χ n).Nodup
  | 0 => (Finset.nodup_toList _).map (F16.Glue.simple_injective cs)
  | 1 => (Finset.nodup_toList _).map (F16.Glue.simple_injective cs)
  | n + 2 => (blk_nodup χ n).map (fun _ _ he => mul_left_cancel (mul_right_cancel he))

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem word_nodup (χ : F16.Bicolouring cs) (m : ℕ) : (P2L2.word χ m).Nodup := by
  unfold P2L2.word
  refine List.nodup_flatMap.mpr ⟨fun i _ => (blk_nodup cs χ i).map (fun _ _ e => congrArg Prod.snd e),
    List.nodup_range.imp ?_⟩
  intro i j hij p hi hj
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
  obtain ⟨y, _, e⟩ := List.mem_map.mp hj
  exact hij (congrArg Prod.fst e).symm

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem mem_word_iff (χ : F16.Bicolouring cs) (m : ℕ) (p : ℕ × W) :
    p ∈ P2L2.word χ m ↔ p.1 < m * P2L2.hC χ + 2 ∧ p.2 ∈ P2L2.blk χ p.1 := by
  rw [P2L2.word, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, ht⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact ⟨List.mem_range.mp hi, ha⟩
  · rintro ⟨hi, ht⟩
    exact ⟨p.1, List.mem_range.mpr hi, List.mem_map.mpr ⟨p.2, ht, rfl⟩⟩

set_option quotPrecheck false in
local notation "shiftPair(" χ "," p ")" =>
  (if (p).1 < P2L2.hC χ then ((p).1 + 2, (PRINTBR.coxC χ)⁻¹ * (p).2 * PRINTBR.coxC χ)
    else ((p).1 - P2L2.hC χ, (p).2))

omit [DecidableEq B] [DecidableEq W] in
private theorem exists_word_shift (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    ∃ r : Equiv.Perm (Fin (P2L2.word χ 1).length), ∀ j,
      (P2L2.word χ 1).get (r j) = shiftPair(χ,(P2L2.word χ 1).get j) := by
  classical
  let l := P2L2.word χ 1
  let h := P2L2.hC χ
  let g := PRINTBR.coxC χ
  let shift := fun p : ℕ × W => if p.1 < h then (p.1 + 2, g⁻¹ * p.2 * g) else (p.1 - h, p.2)
  have mem (p : ℕ × W) : p ∈ l ↔ p.1 < h + 2 ∧ p.2 ∈ P2L2.blk χ p.1 := by
    simpa only [one_mul] using mem_word_iff cs χ 1 p
  have hm (p : ℕ × W) (hp : p ∈ l) : shift p ∈ l := by
    obtain ⟨hb, ht⟩ := (mem p).mp hp
    apply (mem _).mpr
    by_cases hi : p.1 < h
    · simp only [shift, ite_eq_left hi]
      exact ⟨by omega, List.mem_map.mpr ⟨p.2, ht, rfl⟩⟩
    · simp only [shift, ite_eq_right hi]
      refine ⟨by omega, (blk_period cs χ hirr (p.1 - h) p.2).mp ?_⟩
      change p.2 ∈ P2L2.blk χ (h + (p.1 - h))
      rwa [show h + (p.1 - h) = p.1 by omega]
  have hinj {p q : ℕ × W} (hp : p ∈ l) (hq : q ∈ l) (e : shift p = shift q) : p = q := by
    have bp := ((mem p).mp hp).1
    have bq := ((mem q).mp hq).1
    by_cases a : p.1 < h <;> by_cases b : q.1 < h <;>
      simp only [shift, a, b, ite_true, ite_false, Prod.mk.injEq] at e
    · exact Prod.ext (by omega) (mul_left_cancel (mul_right_cancel e.2))
    · omega
    · omega
    · exact Prod.ext (by omega) e.2
  choose rot hrot using fun j : Fin l.length => List.mem_iff_get.mp (hm (l.get j) (List.get_mem _ _))
  have hr : Function.Injective rot := by
    intro i j e
    apply (List.nodup_iff_injective_get.mp (word_nodup cs χ 1))
    exact hinj (List.get_mem _ _) (List.get_mem _ _) ((hrot i).symm.trans ((congrArg l.get e).trans (hrot j)))
  exact ⟨Equiv.ofBijective rot ⟨hr, Finite.surjective_of_injective hr⟩, hrot⟩

set_option quotPrecheck false in
local notation "lettersOf(" χ "," m "," f ")" => (f).image (P2L2.word χ m).get

set_option quotPrecheck false in
local notation "blockProd(" χ "," n "," s ")" =>
  (((P2L2.blk χ n).filter (fun t => decide ((n, t) ∈ s))).prod)

omit [DecidableEq B] [Fintype W] in
private theorem mem_lettersOf (χ : F16.Bicolouring cs) (m : ℕ) (f : Finset (Fin (P2L2.word χ m).length))
    (i : Fin (P2L2.word χ m).length) : (P2L2.word χ m).get i ∈ lettersOf(χ,m,f) ↔ i ∈ f := by
  constructor
  · intro hi
    obtain ⟨j, hj, e⟩ := mem_image.mp hi
    exact (List.nodup_iff_injective_get.mp (word_nodup cs χ m) e) ▸ hj
  · exact mem_image_of_mem _

omit [DecidableEq B] [Fintype W] in
private theorem prodL_eq_blockProd (χ : F16.Bicolouring cs) (m : ℕ) (f : Finset (Fin (P2L2.word χ m).length)) :
    P2L2.prodL χ m f = ((List.range (m * P2L2.hC χ + 2)).map
      (fun n => blockProd(χ,n,lettersOf(χ,m,f)))).prod := by
  let l := P2L2.word χ m
  let s := lettersOf(χ,m,f)
  have hfilter : l.filter (fun p => decide (p ∈ s)) =
      ((List.finRange l.length).filter (fun j => decide (j ∈ f))).map l.get := by
    calc
      _ = ((List.finRange l.length).map l.get).filter (fun p => decide (p ∈ s)) := by
        rw [List.map_get_finRange]
      _ = _ := by
        rw [List.filter_map]
        apply congrArg (List.map l.get)
        apply List.filter_congr
        intro j _
        exact Bool.decide_congr (mem_lettersOf cs χ m f j)
  let tags := fun n : ℕ => (P2L2.blk χ n).map (fun t => (n,t))
  have agg (ns : List ℕ) :
      (((ns.flatMap tags).filter (fun p => decide (p ∈ s))).map Prod.snd).prod =
        (ns.map (fun n => blockProd(χ,n,s))).prod := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      simp only [List.flatMap_cons, List.filter_append, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, ih]
      dsimp only [tags]
      rw [List.filter_map, List.map_map]
      simp [Function.comp_def]
  calc
    _ = ((l.filter (fun p => decide (p ∈ s))).map Prod.snd).prod := by
      rw [hfilter, List.map_map]
      rfl
    _ = _ := agg _

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem commute_of_mem_blk (χ : F16.Bicolouring cs) (n : ℕ) {a b : W}
    (ha : a ∈ P2L2.blk χ n) (hb : b ∈ P2L2.blk χ n) : Commute a b := by
  obtain ⟨i, hi, rfl⟩ := (mem_blk_altPrefix cs χ n a).1 ha
  obtain ⟨j, hj, rfl⟩ := (mem_blk_altPrefix cs χ n b).1 hb
  exact (χ.comm i j (hi.trans hj.symm)).map (MulAut.conj (altPrefix(χ,n))).toMonoidHom

omit [DecidableEq B] in
/-- The two wrapped blocks give the suffix; all preceding blocks are conjugated together. -/
private theorem word_shift_cut (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (r : Equiv.Perm (Fin (P2L2.word χ 1).length))
    (hr : ∀ j, (P2L2.word χ 1).get (r j) = shiftPair(χ,(P2L2.word χ 1).get j))
    (f : Finset (Fin (P2L2.word χ 1).length)) :
    ∃ a b : W, P2L2.prodL χ 1 f = a * b ∧
      P2L2.prodL χ 1 (f.map r.toEmbedding) = b * ((PRINTBR.coxC χ)⁻¹ * a * PRINTBR.coxC χ) := by
  let h := P2L2.hC χ
  let g := PRINTBR.coxC χ
  let C := (MulAut.conj g⁻¹).toMonoidHom
  have cv (t : W) : C t = g⁻¹ * t * g := by simp [C]
  let s := lettersOf(χ,1,f)
  let s' := lettersOf(χ,1,f.map r.toEmbedding)
  let A := fun n : ℕ => blockProd(χ,n,s)
  let D := fun n : ℕ => blockProd(χ,n,s')
  have selected (p : ℕ × W) (hp : p ∈ P2L2.word χ 1) : shiftPair(χ,p) ∈ s' ↔ p ∈ s := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    dsimp only [s, s']
    rw [← hr j, mem_lettersOf, mem_lettersOf]
    simp
  have inWord (n : ℕ) (t : W) (hn : n < h + 2) (ht : t ∈ P2L2.blk χ n) : (n,t) ∈ P2L2.word χ 1 :=
    (mem_word_iff cs χ 1 _).2 ⟨by simpa only [one_mul] using hn, ht⟩
  have interior (n : ℕ) (hn : n < h) : D (n + 2) = C (A n) := by
    have member (t : W) (ht : t ∈ P2L2.blk χ n) : (n + 2, C t) ∈ s' ↔ (n,t) ∈ s := by
      have he := selected (n,t) (inWord n t (by omega) ht)
      change (if n < h then (n+2, g⁻¹*t*g) else (n-h,t)) ∈ s' ↔ _ at he
      rw [ite_eq_left hn] at he
      simpa only [cv] using he
    have hblock : P2L2.blk χ (n + 2) = (P2L2.blk χ n).map C := by
      change (P2L2.blk χ n).map _ = _
      exact List.map_congr_left fun t _ => (cv t).symm
    change blockProd(χ,n+2,s') = C (blockProd(χ,n,s))
    rw [hblock, List.filter_map, map_list_prod]
    apply congrArg List.prod
    apply congrArg (List.map C)
    exact List.filter_congr fun t ht => Bool.decide_congr (member t ht)
  have wrap (n : ℕ) (hn : n < 2) : D n = A (h + n) := by
    have member (t : W) (ht : t ∈ P2L2.blk χ n) : (n,t) ∈ s' ↔ (h+n,t) ∈ s := by
      have ht' := (blk_period cs χ hirr n t).2 ht
      have he := selected (h+n,t) (inWord (h+n) t (by omega) ht')
      change (if h+n < h then (_,_) else (h+n-h,t)) ∈ s' ↔ _ at he
      rwa [ite_eq_right (show ¬(h+n < h) by omega), show h+n-h = n by omega] at he
    change blockProd(χ,n,s') = blockProd(χ,h+n,s)
    apply List.Perm.prod_eq'
    · apply (List.perm_ext_iff_of_nodup ((blk_nodup cs χ n).filter _) ((blk_nodup cs χ (h+n)).filter _)).2
      intro t
      simp only [List.mem_filter, decide_eq_true_eq]
      rw [blk_period cs χ hirr n t]
      exact and_congr_right (member t)
    · exact List.pairwise_of_forall_mem_list (fun _ ht _ hu =>
        commute_of_mem_blk cs χ n (List.mem_filter.mp ht).1 (List.mem_filter.mp hu).1)
  let a := ((List.range h).map A).prod
  let b := ((List.range 2).map (fun n => A (h+n))).prod
  refine ⟨a, b, ?_, ?_⟩
  · rw [prodL_eq_blockProd, one_mul, List.range_add, List.map_append, List.prod_append, List.map_map]
    rfl
  · have early : ((List.range 2).map D).prod = b :=
      congrArg List.prod (List.map_congr_left fun n hn => wrap n (List.mem_range.mp hn))
    have late : ((List.range h).map (fun n => D (2+n))).prod = g⁻¹ * a * g := by
      calc
        _ = ((List.range h).map (fun n => C (A n))).prod := by
          apply congrArg List.prod
          exact List.map_congr_left fun n hn => by rw [Nat.add_comm 2 n]; exact interior n (List.mem_range.mp hn)
        _ = C a := by rw [map_list_prod, List.map_map]; rfl
        _ = _ := cv a
    rw [prodL_eq_blockProd, one_mul]
    change ((List.range (h+2)).map D).prod = b * (g⁻¹ * a * g)
    rw [Nat.add_comm h 2, List.range_add, List.map_append, List.prod_append, List.map_map, early]
    exact congrArg (b * ·) late

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem prodL_length_le (χ : F16.Bicolouring cs) (m : ℕ)
    (f : Finset (Fin (P2L2.word χ m).length)) : PRINTBR.reflLen cs (P2L2.prodL χ m f) ≤ f.card := by
  let pos := (List.finRange (P2L2.word χ m).length).filter (fun k => decide (k ∈ f))
  have hs : pos.toFinset = f := by ext j; simp [pos]
  have hn : pos.length = f.card := by
    rw [← hs, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  let ts := pos.map (fun k => ((P2L2.word χ m).get k).2)
  have ht (t : W) (ht : t ∈ ts) : cs.IsReflection t := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    have hk := List.get_mem (P2L2.word χ m) k
    change (P2L2.word χ m).get k ∈ (List.range (m * P2L2.hC χ + 2)).flatMap _ at hk
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hk
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hi
    exact (congrArg Prod.snd he) ▸ blk_isReflection cs χ i a ha
  have h := F9.Carter.reflLength_le_length cs ts ht rfl
  exact h.trans_eq ((List.length_map _).trans hn)

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem isFace_iff_complement_length (χ : F16.Bicolouring cs) (m : ℕ)
    (f : Finset (Fin (P2L2.word χ m).length)) :
    P2L2.IsFace χ m f ↔ f.card + PRINTBR.reflLen cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ) =
      PRINTBR.reflLen cs (PRINTBR.coxC χ) := by
  let p := P2L2.prodL χ m f
  let g := PRINTBR.coxC χ
  have hp : PRINTBR.reflLen cs p ≤ f.card := prodL_length_le cs χ m f
  have hle : PRINTBR.reflLen cs (p * (p⁻¹ * g)) ≤
      PRINTBR.reflLen cs p + PRINTBR.reflLen cs (p⁻¹ * g) :=
    F48.RlApi.reflLength_mul_le cs p (p⁻¹ * g)
  rw [mul_inv_cancel_left] at hle
  change (PRINTBR.reflLen cs p = f.card ∧
    PRINTBR.reflLen cs p + PRINTBR.reflLen cs (p⁻¹ * g) = PRINTBR.reflLen cs g) ↔
    f.card + PRINTBR.reflLen cs (p⁻¹ * g) = PRINTBR.reflLen cs g
  omega

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem sameType_fix_conj {X : Submodule ℝ (B →₀ ℝ)} (w u : W)
    (h : P2L2.SameType cs X (PRINTBR.fixSp cs w)) :
    P2L2.SameType cs X (PRINTBR.fixSp cs (u * w * u⁻¹)) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨u * v, ?_⟩
  have hm : (X.map (HXPRINTBR.sg cs v)).map (HXPRINTBR.sg cs u) = X.map (HXPRINTBR.sg cs (u * v)) := by
    rw [← Submodule.map_comp]
    exact congrArg (fun T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) => X.map T)
      (LinearMap.ext fun x => (HXPRINTBR.sg_mul cs u v x).symm)
  rw [← hm, ← hv]
  ext x
  constructor
  · intro hx
    refine ⟨HXPRINTBR.sg cs u⁻¹ x, HXPRINTBR.mem_fix.mpr ?_, HXPRINTBR.sg_sg_inv cs u x⟩
    have he := HXPRINTBR.mem_fix.mp hx
    simp only [HXPRINTBR.sg_mul] at he
    simpa only [HXPRINTBR.sg_inv_sg] using congrArg (HXPRINTBR.sg cs u⁻¹) he
  · rintro ⟨y, hy, rfl⟩
    apply HXPRINTBR.mem_fix.mpr
    rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.mem_fix.mp hy]

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem wordFace_of_complement_conjugate (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ)
    {f f' : Finset (Fin (P2L2.word χ m).length)} (hcard : f'.card = f.card)
    (u : W) (hconj : (P2L2.prodL χ m f')⁻¹ * PRINTBR.coxC χ =
      u * ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ) * u⁻¹)
    (hf : f ∈ wordFaces(cs,χ,X,m)) : f' ∈ wordFaces(cs,χ,X,m) := by
  obtain ⟨hface, htype⟩ := hf
  refine ⟨(isFace_iff_complement_length cs χ m f').2 ?_, ?_⟩
  · rw [hcard, hconj, HXPRINTBR.reflLen_conj]
    exact (isFace_iff_complement_length cs χ m f).1 hface
  · rw [hconj]
    exact sameType_fix_conj cs _ u htype

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem faceDegree_of_complement_conjugate (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ))
    (m : ℕ) (r : Equiv.Perm (Fin (P2L2.word χ m).length))
    (hr : ∀ f : Finset (Fin (P2L2.word χ m).length), ∃ u : W,
      (P2L2.prodL χ m (f.map r.toEmbedding))⁻¹ * PRINTBR.coxC χ =
        u * ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ) * u⁻¹)
    (j : Fin (P2L2.word χ m).length) :
    faceDegree(cs,χ,X,m,r j) = faceDegree(cs,χ,X,m,j) := by
  classical
  have hmap (f : Finset (Fin (P2L2.word χ m).length)) :
      f ∈ wordFaces(cs,χ,X,m) ↔ f.map r.toEmbedding ∈ wordFaces(cs,χ,X,m) := by
    obtain ⟨u, hu⟩ := hr f
    constructor
    · exact wordFace_of_complement_conjugate cs χ X m (by simp) u hu
    · apply wordFace_of_complement_conjugate cs χ X m (by simp) u⁻¹
      rw [hu]
      group
  symm
  apply Set.ncard_congr (fun f _ => f.map r.toEmbedding)
  · rintro f ⟨hf, hj⟩
    exact ⟨(hmap f).1 hf, mem_map.mpr ⟨j, hj, rfl⟩⟩
  · intro f g _ _ h
    exact map_injective r.toEmbedding h
  · rintro g ⟨hg, hj⟩
    let f := g.map r.symm.toEmbedding
    have he : f.map r.toEmbedding = g := by ext i; simp [f]
    have hf : f ∈ wordFaces(cs,χ,X,m) := (hmap f).2 (by rwa [he])
    exact ⟨f, ⟨hf, mem_map.mpr ⟨r j, hj, r.symm_apply_apply j⟩⟩, he⟩

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
private theorem cardWX_pos (X : Submodule ℝ (B →₀ ℝ)) : 0 < P2T1.cardWX cs X := by
  have h : ({u : W | ∀ x ∈ X, CoxeterSystem.geometricRepresentation cs u x = x} : Set W).Nonempty :=
    ⟨1, fun x _ => HXPRINTBR.sg_one cs x⟩
  unfold P2T1.cardWX
  exact_mod_cast h.ncard_pos

set_option quotPrecheck false in
local notation "endLabel(" χ "," j ")" =>
  (((P2L2.word χ 1).get j).1 = 0 ∨ ((P2L2.word χ 1).get j).1 = P2L2.hC χ + 1)

set_option quotPrecheck false in
local notation "endDegrees(" cs "," χ "," X ")" =>
  (∑ j : Fin (P2L2.word χ 1).length, if endLabel(χ,j) then faceDegree(cs,χ,X,1,j) else 0)

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem word_block_lt (χ : F16.Bicolouring cs) (m : ℕ) (j : Fin (P2L2.word χ m).length) :
    ((P2L2.word χ m).get j).1 < m * P2L2.hC χ + 2 := by
  have hj := List.get_mem (P2L2.word χ m) j
  change (P2L2.word χ m).get j ∈ (List.range (m * P2L2.hC χ + 2)).flatMap _ at hj
  obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp hj
  obtain ⟨t, _, he⟩ := List.mem_map.mp ht
  exact (congrArg Prod.fst he) ▸ List.mem_range.mp hi

omit [DecidableEq B] [DecidableEq W] in
/-- A two-block shift gives the marked incidence formula by telescoping, for either parity of h. -/
private theorem rotation_count_of_block_shift (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ))
    (r : Equiv.Perm (Fin (P2L2.word χ 1).length))
    (hdeg : ∀ j, faceDegree(cs,χ,X,1,r j) = faceDegree(cs,χ,X,1,j))
    (hstep : ∀ j, ((P2L2.word χ 1).get (r j)).1 =
      if ((P2L2.word χ 1).get j).1 < P2L2.hC χ then ((P2L2.word χ 1).get j).1 + 2
      else ((P2L2.word χ 1).get j).1 - P2L2.hC χ) :
    2 * (Module.finrank ℝ X * P2L3.Fall cs χ X 1) = (P2L2.hC χ + 2) * endDegrees(cs,χ,X) := by
  let b := fun j : Fin (P2L2.word χ 1).length => ((P2L2.word χ 1).get j).1
  let h := P2L2.hC χ
  let phase := fun j => if b j = 0 then h + 1 else b j - 1
  let d := fun j : Fin (P2L2.word χ 1).length => faceDegree(cs,χ,X,1,j)
  have step (j) : b (r j) = if b j < h then b j + 2 else b j - h := hstep j
  have balance (j) : phase (r j) + (if endLabel(χ,j) then h + 2 else 0) = phase j + 2 := by
    have bound : b j < h + 2 := by simpa only [one_mul] using word_block_lt cs χ 1 j
    change (if b (r j) = 0 then h + 1 else b (r j) - 1) +
      (if b j = 0 ∨ b j = h + 1 then h + 2 else 0) = (if b j = 0 then h + 1 else b j - 1) + 2
    rw [step]
    by_cases low : b j < h
    · rw [ite_eq_left low, ite_eq_right (show b j + 2 ≠ 0 by omega)]
      by_cases hz : b j = 0
      · rw [ite_eq_left (Or.inl hz), ite_eq_left hz, hz]
        omega
      · rw [ite_eq_right (show ¬(b j = 0 ∨ b j = h + 1) by omega), ite_eq_right hz]
        omega
    · rw [ite_eq_right low]
      rcases (show b j = h ∨ b j = h + 1 by omega) with e | e
      · rw [e]
        by_cases hz : h = 0 <;> simp [hz]
        omega
      · rw [e]
        simp
  have weighted (j) : phase (r j) * d (r j) + (h + 2) * (if endLabel(χ,j) then d j else 0) =
      phase j * d j + 2 * d j := by
    rw [show d (r j) = d j from hdeg j]
    have e := congrArg (fun v => v * d j) (balance j)
    by_cases hj : endLabel(χ,j) <;> simpa only [hj, ite_true, ite_false, add_mul, zero_mul, mul_zero] using e
  have e := sum_congr (s₁ := univ) rfl (fun j _ => weighted j)
  have hperm : (∑ j, phase (r j) * d (r j)) = ∑ j, phase j * d j :=
    Equiv.sum_comp r (fun j => phase j * d j)
  rw [sum_add_distrib, sum_add_distrib, hperm, ← mul_sum, ← mul_sum] at e
  simpa only [d, sum_faceDegree] using (Nat.add_left_cancel e).symm

omit [DecidableEq B] in

private theorem rotation_incidence (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (X : Submodule ℝ (B →₀ ℝ)) :
    2 * (Module.finrank ℝ X * P2L3.Fall cs χ X 1) =
      (P2L2.hC χ + 2) * endDegrees(cs,χ,X) := by
  obtain ⟨r, hr⟩ := exists_word_shift cs χ hirr
  apply rotation_count_of_block_shift cs χ X r
  · apply faceDegree_of_complement_conjugate cs χ X 1 r
    intro f
    obtain ⟨a, b, ha, hb⟩ := word_shift_cut cs χ hirr r hr f
    refine ⟨(PRINTBR.coxC χ)⁻¹ * b, ?_⟩
    rw [ha, hb]
    group
  · intro j
    have he := congrArg Prod.fst (hr j)
    by_cases hj : ((P2L2.word χ 1).get j).1 < P2L2.hC χ <;>
      simpa only [hj, ite_true, ite_false] using he

set_option quotPrecheck false in
local notation "signedChi(" cs "," χ "," μ "," X ")" =>
  ((-1 : ℚ) ^ Module.finrank ℝ X * (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℚ))

set_option quotPrecheck false in
local notation "parWeight(" cs "," ν "," L "," X ")" =>
  (∏ᶠ (C : _) (_ : P2L1F.IsComp cs L C), (-1 : ℚ) ^ P2L1F.dimXC cs C X *
    P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (-(1 + P2L1F.coxNumC cs C)))

set_option quotPrecheck false in
local notation "lineWeights(" cs "," ν "," X ")" =>
  (∑ᶠ (L : _) (_ : P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X), parWeight(cs,ν,L,X))

set_option quotPrecheck false in
local notation "linesIn(" cs "," X ")" =>
  {L // P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X}

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
private theorem finite_flats : {Y | P2T1.IsFlat cs Y}.Finite := by
  apply (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset
  rintro Y ⟨A, _, rfl⟩
  exact ⟨A, rfl⟩

omit [DecidableEq B] [DecidableEq W] in
private theorem twice_reflection_card (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    2 * Nat.card {t : W // cs.IsReflection t} = P2L2.hC χ * Fintype.card B := by
  classical
  let c : F30.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let d := F30.Glue.toF20 c
  have hlen (e : Bool) : (F20.awList d e d.order).length = cs.length (F20.longest cs Set.univ) := by
    have hr := F30.Glue.hred_F20 cs hirr c e
    change cs.length (cs.wordProd (F20.awList d e d.order)) = _ at hr
    exact hr.symm.trans (congrArg cs.length (F20.Glue.wordProd_awList_order cs hirr d e))
  have hc : (F20.classList d true).length + (F20.classList d false).length = Fintype.card B := by
    simpa [F20.classList] using
      (Finset.card_filter_add_card_filter_not (s := univ) (fun i => d.colour i = true))
  have total (n : ℕ) :
      (F20.awList d true n).length + (F20.awList d false n).length = n * Fintype.card B := by
    induction n with
    | zero => simp [F20.awList]
    | succ n ih =>
      simp only [F20.awList, Bool.not_true, Bool.not_false, List.length_append, Nat.succ_mul]
      omega
  have he := total d.order
  rw [hlen, hlen, (F20.Glue.longest_univ_spec cs).2.1, ← two_mul] at he
  exact he

omit [DecidableEq B] [DecidableEq W] in
private theorem reflection_fix_finrank {t : W} (ht : cs.IsReflection t) :
    1 + Module.finrank ℝ (PRINTBR.fixSp cs t) = Fintype.card B := by
  have h : F48.reflLength cs t + Module.finrank ℝ (PRINTBR.fixSp cs t) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs t
  rwa [F48.RlApi.reflLength_of_isReflection cs ht] at h

omit [DecidableEq B] [DecidableEq W] in
private theorem reflection_eq_of_fix_le {s t : W} (hs : cs.IsReflection s) (ht : cs.IsReflection t)
    (hle : PRINTBR.fixSp cs s ≤ PRINTBR.fixSp cs t) : s = t := by
  have hin : PRINTBR.fixSp cs s ≤ PRINTBR.fixSp cs (s * t) := by
    intro v hv
    exact HXPRINTBR.mem_fix.mpr (by rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp (hle hv), HXPRINTBR.mem_fix.mp hv])
  have hd := Submodule.finrank_mono hin
  have hs' := reflection_fix_finrank cs hs
  have hst : F48.reflLength cs (s * t) + Module.finrank ℝ (PRINTBR.fixSp cs (s * t)) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs _
  have hor := F48.RlApi.reflLength_reflection_mul cs hs t
  rw [F48.RlApi.reflLength_of_isReflection cs ht] at hor
  have he := (F48.RlApi.reflLength_eq_zero_iff cs (s * t)).mp (by omega)
  calc s = s * (t * t) := by rw [ht.mul_self, mul_one]
       _ = t := by rw [← mul_assoc, he, one_mul]

omit [DecidableEq B] [DecidableEq W] in
private theorem rank_two_line_iff (hn : Fintype.card B = 2) (L : Submodule ℝ (B →₀ ℝ)) :
    (P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1) ↔ ∃ t, cs.IsReflection t ∧ L = PRINTBR.fixSp cs t := by
  classical
  constructor
  · rintro ⟨⟨A, hA, e⟩, hd⟩
    have hne : A.Nonempty := by
      by_contra! hempty
      rw [hempty] at e
      simp only [notMem_empty, iInf_false, iInf_top] at e
      rw [e, finrank_top, Module.finrank_finsupp_self, hn] at hd
      omega
    obtain ⟨t, ht⟩ := hne
    have hdim := reflection_fix_finrank cs (hA t ht)
    refine ⟨t, hA t ht, Submodule.eq_of_le_of_finrank_le ?_ (by omega)⟩
    rw [e]
    exact iInf_le_of_le t (iInf_le _ ht)
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨{t}, by simpa using ht, by simp⟩, ?_⟩
    have := reflection_fix_finrank cs ht
    omega

omit [DecidableEq B] [DecidableEq W] in
private theorem rank_two_line_card (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (hn : Fintype.card B = 2) :
    {L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ ⊤}.ncard = P2L2.hC χ := by
  let f : {t : W // cs.IsReflection t} → linesIn(cs,(⊤ : Submodule ℝ (B →₀ ℝ))) := fun t =>
    let h := (rank_two_line_iff cs hn _).2 ⟨t, t.2, rfl⟩
    ⟨PRINTBR.fixSp cs t, h.1, h.2, le_top⟩
  have hi : Function.Injective f := by
    intro s t e
    exact Subtype.ext (reflection_eq_of_fix_le cs s.2 t.2 (congrArg Subtype.val e).le)
  have hj : Function.Surjective f := by
    intro L
    obtain ⟨t, ht, he⟩ := (rank_two_line_iff cs hn L.1).1 ⟨L.2.1, L.2.2.1⟩
    exact ⟨⟨t, ht⟩, Subtype.ext he.symm⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hi, hj⟩)
  change Nat.card {t : W // cs.IsReflection t} = {L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ ⊤}.ncard at hcard
  have ht := twice_reflection_card cs χ hirr
  rw [hn] at ht
  omega

omit [DecidableEq B] in
private theorem chiX_plane (χ : F16.Bicolouring cs)
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hk : Module.finrank ℝ X = 2) (t : ℤ) :
    P2T1.chiX cs μ X t = (t - 1) * (t + 1 - ({L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X}.ncard : ℤ)) := by
  classical
  have hfin : {L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X}.Finite :=
    (finite_flats cs).subset fun _ h => h.1
  let S := hfin.toFinset
  have memS (L) : L ∈ S ↔ P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X := hfin.mem_toFinset
  have hb := isFlat_bot cs χ
  have h0X : (⊥ : Submodule ℝ (B →₀ ℝ)) ≠ X := by rintro rfl; simp at hk
  have hxS : X ∉ S := fun h => by have := (memS X).mp h; omega
  have hbS : (⊥ : Submodule ℝ (B →₀ ℝ)) ∉ S := by
    intro h
    have hd := ((memS _).mp h).2.1
    simp at hd
  have interval (Z : Submodule ℝ (B →₀ ℝ)) :
      (P2T1.IsFlat cs Z ∧ Z ≤ X) ↔ Z ∈ insert ⊥ (insert X S) := by
    simp only [mem_insert, memS]
    constructor
    · intro ⟨hZ, hle⟩
      by_cases e : Z = X
      · exact Or.inr (Or.inl e)
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle e)
      by_cases hz : Module.finrank ℝ Z = 0
      · exact Or.inl (Submodule.finrank_eq_zero.mp hz)
      · exact Or.inr (Or.inr ⟨hZ, by omega, hle⟩)
    · rintro (rfl | rfl | ⟨hZ, _, hle⟩)
      exacts [⟨hb, bot_le⟩, ⟨hX, le_rfl⟩, ⟨hZ, hle⟩]
  have muLine (L) (hL : L ∈ S) : μ X L = -1 := by
    obtain ⟨hflat, hd, hle⟩ := (memS _).mp hL
    have hne : L ≠ X := fun e => by rw [e, hk] at hd; omega
    have bounds (Z : Submodule ℝ (B →₀ ℝ)) :
        (P2T1.IsFlat cs Z ∧ L ≤ Z ∧ Z ≤ X) ↔ Z ∈ ({L, X} : Finset _) := by
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, hlo, hhi⟩
        by_cases e : Z = X
        · exact Or.inr e
        · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hhi e)
          exact Or.inl (Submodule.eq_of_le_of_finrank_le hlo (by omega)).symm
      · rintro (rfl | rfl)
        exacts [⟨hflat, le_rfl, hle⟩, ⟨hX, hle, le_rfl⟩]
    have hm := hμ.2 X L hX hflat hle hne
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => bounds Z)] at hm
    simp [hne, hμ.1 X hX] at hm
    omega
  have sumL : (∑ L ∈ S, μ X L) = -(S.card : ℤ) := by
    calc _ = ∑ _L ∈ S, (-1 : ℤ) := sum_congr rfl muLine
         _ = _ := by simp
  have sumT : (∑ L ∈ S, μ X L * t ^ Module.finrank ℝ L) = -(S.card : ℤ) * t := by
    calc _ = ∑ _L ∈ S, (-1 : ℤ) * t := sum_congr rfl fun L hL => by rw [muLine L hL, ((memS L).1 hL).2.1, pow_one]
         _ = _ := by simp
  have hm := hμ.2 X ⊥ hX hb bot_le h0X
  simp only [bot_le, true_and] at hm
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => interval Z)] at hm
  have hnmem : (⊥ : Submodule ℝ (B →₀ ℝ)) ∉ insert X S := by simp [h0X, hbS]
  rw [sum_insert hnmem, sum_insert hxS, hμ.1 X hX, sumL] at hm
  unfold P2T1.chiX
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => interval Z), sum_insert hnmem,
    sum_insert hxS, hμ.1 X hX, finrank_bot, hk, pow_zero, mul_one, one_mul, sumT,
    Set.ncard_eq_toFinset_card _ hfin]
  change μ X ⊥ + (t ^ 2 + -(S.card : ℤ) * t) = _
  linear_combination hm

omit [DecidableEq B] in
private theorem cor2_plane_iff (χ : F16.Bicolouring cs)
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hk : Module.finrank ℝ X = 2) :
    ((Module.finrank ℝ X : ℚ) * signedChi(cs,χ,μ,X) = ((P2L2.hC χ : ℚ) + 2) * lineWeights(cs,ν,X)) ↔
      lineWeights(cs,ν,X) = 2 * ((P2L2.hC χ : ℚ) + ({L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X}.ncard : ℚ)) := by
  have he : (Module.finrank ℝ X : ℚ) * signedChi(cs,χ,μ,X) =
      ((P2L2.hC χ : ℚ) + 2) * (2 * ((P2L2.hC χ : ℚ) + ({L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X}.ncard : ℚ))) := by
    rw [chiX_plane cs χ hμ hX hk, hk]
    push_cast
    ring
  rw [he]
  exact ⟨fun e => (mul_left_cancel₀ (show (P2L2.hC χ : ℚ) + 2 ≠ 0 by positivity) e).symm,
    fun e => congrArg _ e.symm⟩

omit [DecidableEq B] [DecidableEq W] in
/-- The parabolic group fixing a reflecting hyperplane contributes the rank-one weight four. -/
private theorem parWeight_hyperplane_top {t : W} (ht : cs.IsReflection t)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (hν : ∀ C, P2L1F.IsComp cs (PRINTBR.fixSp cs t) C → P2L1F.IsMobiusC cs C (ν C)) :
    parWeight(cs,ν,PRINTBR.fixSp cs t,(⊤ : Submodule ℝ (B →₀ ℝ))) = 4 := by
  classical
  let H := PRINTBR.fixSp cs t
  let C : Set W := {t}
  have href : P2L1F.reflsOf cs H = C := by
    ext s
    exact ⟨fun h => (reflection_eq_of_fix_le cs ht h.1 h.2).symm, fun h => (Set.mem_singleton_iff.mp h) ▸ ⟨ht, le_rfl⟩⟩
  have hclass : {s | s ∈ P2L1F.reflsOf cs H ∧ Relation.EqvGen (P2L1F.linked cs H) t s} = C := by
    ext s
    rw [Set.mem_ofPred_eq, href]
    refine ⟨And.left, fun hs => ⟨hs, ?_⟩⟩
    rw [Set.mem_singleton_iff.mp hs]
    exact Relation.EqvGen.refl t
  have comp (D : Set W) : P2L1F.IsComp cs H D ↔ D = C := by
    constructor
    · rintro ⟨s, hs, e⟩
      rw [href] at hs
      exact e.trans ((Set.mem_singleton_iff.mp hs) ▸ hclass)
    · rintro rfl
      exact ⟨t, href.symm ▸ Set.mem_singleton t, hclass.symm⟩
  have νC := hν C ((comp C).2 rfl)
  have inter : P2L1F.interH cs C = H := by simp [C, H, P2L1F.interH]
  have dimH : 1 + Module.finrank ℝ H = Fintype.card B := reflection_fix_finrank cs ht
  have dimV : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = Fintype.card B := by
    rw [finrank_top, Module.finrank_finsupp_self]
  have hne : H ≠ ⊤ := by intro e; rw [e, dimV] at dimH; omega
  have flatH : P2L1F.IsCFlat cs C H := inter ▸ interH_isCFlat cs C
  have flatV : P2L1F.IsCFlat cs C ⊤ := ⟨∅, by simp, by simp⟩
  have low {Z} (hZ : P2L1F.IsCFlat cs C Z) : H ≤ Z := inter ▸ interH_le_of_isCFlat cs hZ
  have interval (Z : Submodule ℝ (B →₀ ℝ)) :
      (P2L1F.IsCFlat cs C Z ∧ Z ≤ ⊤) ↔ Z ∈ ({H, ⊤} : Finset _) := by
    simp only [le_top, and_true, mem_insert, mem_singleton]
    constructor
    · intro hZ
      by_cases e : Z = ⊤
      · exact Or.inr e
      · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr e)
        exact Or.inl (Submodule.eq_of_le_of_finrank_le (low hZ) (by omega)).symm
    · rintro (rfl | rfl)
      exacts [flatH, flatV]
  have bounds (Z : Submodule ℝ (B →₀ ℝ)) :
      (P2L1F.IsCFlat cs C Z ∧ H ≤ Z ∧ Z ≤ ⊤) ↔ Z ∈ ({H, ⊤} : Finset _) :=
    ⟨fun h => (interval Z).1 ⟨h.1, le_top⟩, fun h => ⟨((interval Z).2 h).1, low ((interval Z).2 h).1, le_top⟩⟩
  have hm := νC.2 ⊤ H flatV flatH le_top hne
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => bounds Z)] at hm
  simp [hne, νC.1 ⊤ flatV] at hm
  have muH : ν C ⊤ H = -1 := by omega
  have rank : P2L1F.rankC cs C = 1 := by rw [P2L1F.rankC, inter]; omega
  have hpc : P2L1F.PC cs C ⊤ = ⊤ :=
    le_antisymm le_top (le_iInf fun s => le_iInf fun hs => hs.2)
  have dim : P2L1F.dimXC cs C ⊤ = 1 := by
    rw [P2L1F.dimXC, hpc, dimV, rank, Nat.sub_self, Nat.sub_zero]
  have hcox : P2L1F.coxNumC cs C = 2 := by simp [P2L1F.coxNumC, rank, C]
  have epH : Module.finrank ℝ H - (Fintype.card B - P2L1F.rankC cs C) = 0 := by rw [rank]; omega
  have epV : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) - (Fintype.card B - P2L1F.rankC cs C) = 1 := by
    rw [rank, dimV]; omega
  change (∏ᶠ (D : Set W) (_ : P2L1F.IsComp cs H D), _) = 4
  rw [finprod_cond_eq_prod_of_cond_iff _ (fun {D} _ => (comp D).trans mem_singleton.symm), prod_singleton,
    dim, hpc, hcox, P2L1F.chiC, finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => interval Z)]
  rw [sum_insert (fun h => hne (mem_singleton.mp h)), sum_singleton, muH, νC.1 ⊤ flatV, epH, epV]
  norm_num

omit [DecidableEq B] in
private theorem cor2_rank_two (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (hn : Fintype.card B = 2)
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (hν : ∀ Y C, P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C))
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hk : 1 ≤ Module.finrank ℝ X) :
    (Module.finrank ℝ X : ℚ) * signedChi(cs,χ,μ,X) = ((P2L2.hC χ : ℚ) + 2) * lineWeights(cs,ν,X) := by
  classical
  by_cases hline : Module.finrank ℝ X = 1
  · exact cor2_line cs χ hμ ν hX hline (fun C hC => hν X C hX hC)
  have dtop : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = 2 := by
    rw [finrank_top, Module.finrank_finsupp_self, hn]
  have eqtop : X = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by omega)
  subst X
  have hcard := rank_two_line_card cs χ hirr hn
  have hfin : {L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ ⊤}.Finite :=
    (finite_flats cs).subset fun _ h => h.1
  have memL (L : Submodule ℝ (B →₀ ℝ)) :
      (P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ ⊤) ↔ L ∈ hfin.toFinset := hfin.mem_toFinset.symm
  have hcount : hfin.toFinset.card = P2L2.hC χ := (Set.ncard_eq_toFinset_card _ hfin).symm.trans hcard
  have sumW : lineWeights(cs,ν,(⊤ : Submodule ℝ (B →₀ ℝ))) = (P2L2.hC χ : ℚ) * 4 := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {L} _ => memL L)]
    calc
      _ = ∑ _L ∈ hfin.toFinset, (4 : ℚ) := by
        apply sum_congr rfl
        intro L hL
        obtain ⟨hflat, hd, _⟩ := hfin.mem_toFinset.mp hL
        obtain ⟨t, ht, rfl⟩ := (rank_two_line_iff cs hn L).1 ⟨hflat, hd⟩
        exact parWeight_hyperplane_top cs ht ν (fun C hC => hν _ C hflat hC)
      _ = _ := by
        simpa only [sum_const, nsmul_eq_mul] using congrArg (fun n : ℕ => (n : ℚ) * 4) hcount
  apply (cor2_plane_iff cs χ hμ ν hX dtop).2
  rw [sumW, hcard]
  ring

omit [DecidableEq B] [DecidableEq W] in

private theorem cor2_of_counts (χ : F16.Bicolouring cs)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (X : Submodule ℝ (B →₀ ℝ))
    (hFaces : (P2L3.Fall cs χ X 1 : ℚ) * (P2T1.cardN cs X : ℚ) =
      signedChi(cs,χ,μ,X) * (P2T1.cardWX cs X : ℚ))
    (hRotation : 2 * (Module.finrank ℝ X * P2L3.Fall cs χ X 1) =
      (P2L2.hC χ + 2) * endDegrees(cs,χ,X))
    (hParabolic : (P2T1.cardN cs X : ℚ) * (endDegrees(cs,χ,X) : ℚ) =
      2 * (P2T1.cardWX cs X : ℚ) * lineWeights(cs,ν,X)) :
    (Module.finrank ℝ X : ℚ) * signedChi(cs,χ,μ,X) =
      ((P2L2.hC χ : ℚ) + 2) * lineWeights(cs,ν,X) := by
  let k : ℚ := Module.finrank ℝ X
  let F : ℚ := P2L3.Fall cs χ X 1
  let H : ℚ := (P2L2.hC χ : ℚ) + 2
  let E : ℚ := endDegrees(cs,χ,X)
  let N : ℚ := P2T1.cardN cs X
  let w : ℚ := P2T1.cardWX cs X
  let P := signedChi(cs,χ,μ,X)
  let S := lineWeights(cs,ν,X)
  change F * N = P * w at hFaces
  change N * E = 2 * w * S at hParabolic
  change k * P = H * S
  have hr : 2 * (k * F) = H * E := by
    dsimp only [k, F, H, E]
    exact_mod_cast hRotation
  have hw : w ≠ 0 := by
    dsimp only [w]
    exact_mod_cast (cardWX_pos cs X).ne'
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hw)
  linear_combination (-2 * k) * hFaces + N * hr + H * hParabolic

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem component_reflection_conjugate {Y : Submodule ℝ (B →₀ ℝ)} {s t : W}
    (hs : s ∈ P2L1F.reflsOf cs Y) (ht : t ∈ P2L1F.reflsOf cs Y) :
    Relation.EqvGen (P2L1F.linked cs Y) t (s*t*s⁻¹) := by
  have hc := hs.1
  by_cases he : s*t = t*s
  · rw [he, mul_inv_cancel_right]
    exact Relation.EqvGen.refl t
  · have hu : s*t*s⁻¹ ∈ P2L1F.reflsOf cs Y := by
      refine ⟨ht.1.conj s, fun x hx => HXPRINTBR.mem_fix.mpr ?_⟩
      rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul, hc.inv, HXPRINTBR.mem_fix.mp (hs.2 hx), HXPRINTBR.mem_fix.mp (ht.2 hx), HXPRINTBR.mem_fix.mp (hs.2 hx)]
    have hne : s*(s*t*s⁻¹) ≠ (s*t*s⁻¹)*s := by
      intro e
      apply he
      apply (MulAut.conj s).injective
      change s*(s*t)*s⁻¹ = s*(t*s)*s⁻¹
      calc _ = s*(s*t*s⁻¹) := by group
           _ = (s*t*s⁻¹)*s := e
           _ = _ := by group
    exact .trans _ _ _ (.rel _ _ ⟨ht, hs, Ne.symm he⟩) (.rel _ _ ⟨hs, hu, hne⟩)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
/-- In an irreducible system, the noncommutation class of a simple reflection contains all reflections. -/
private theorem all_reflections_component (hirr : F26.IsIrreducible M) :
    P2L1F.IsComp cs ⊥ (P2L1F.reflsOf cs ⊥) := by
  classical
  let R := P2L1F.reflsOf cs
  obtain ⟨i⟩ := hirr.1
  have simples (j : B) : cs.simple j ∈ R (⊥ : Submodule ℝ (B →₀ ℝ)) := ⟨cs.isReflection_simple j, bot_le⟩
  have ed {b c : B} (e : (F26.coxeterGraph M).Adj b c) :
      P2L1F.linked cs ⊥ (cs.simple b) (cs.simple c) := by
    obtain ⟨hne, hm⟩ : b ≠ c ∧ M b c ≠ 2 := F19.Glue.coxeterGraph_adj_iff.mp e
    refine ⟨simples _, simples _, fun hc => ?_⟩
    have hs : (cs.simple b * cs.simple c)^2 = 1 := by
      calc _ = cs.simple b * (cs.simple c * cs.simple b) * cs.simple c := by rw [pow_two]; group
           _ = 1 := by rw [← hc]; simp [← mul_assoc, cs.simple_mul_simple_self]
    have hh := orderOf_dvd_of_pow_eq_one hs
    rw [F16.Glue.orderOf_simple_mul_simple] at hh
    exact hm ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left (M.off_diagonal b c hne))
  have connected (j : B) : Relation.EqvGen (P2L1F.linked cs ⊥) (cs.simple i) (cs.simple j) := by
    have hj := hirr.2.preconnected i j
    rw [SimpleGraph.reachable_iff_reflTransGen] at hj
    induction hj with
    | refl => exact .refl _
    | tail h e ih => exact .trans _ _ _ ih (.rel _ _ (ed e))
  refine ⟨cs.simple i, simples i, ?_⟩
  ext t
  refine ⟨fun ht => ⟨ht, ?_⟩, And.left⟩
  obtain ⟨w, j, rfl⟩ := ht.1
  induction w using cs.simple_induction_left with
  | one => simpa using connected j
  | mul_simple_left w b ih =>
    have hw : w*cs.simple j*w⁻¹ ∈ R (⊥ : Submodule ℝ (B →₀ ℝ)) := ⟨(cs.isReflection_simple j).conj w, bot_le⟩
    have e := component_reflection_conjugate cs (simples b) hw
    rw [show cs.simple b*w*cs.simple j*(cs.simple b*w)⁻¹ = cs.simple b*(w*cs.simple j*w⁻¹)*(cs.simple b)⁻¹ by group]
    exact .trans _ _ _ (ih hw) e

omit [DecidableEq B] in
/-- The component product at the zero flat of an irreducible system is its signed characteristic polynomial. -/
private theorem irreducible_component_weight (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) :
    (∀ C, P2L1F.IsComp cs ⊥ C ↔ C = P2L1F.reflsOf cs ⊥) ∧
    (P2L1F.IsMobiusC cs (P2L1F.reflsOf cs ⊥) (ν (P2L1F.reflsOf cs ⊥)) ↔
      P2T1.IsMobius cs (ν (P2L1F.reflsOf cs ⊥))) ∧
    parWeight(cs,ν,⊥,X) = signedChi(cs,χ,(ν (P2L1F.reflsOf cs ⊥)),X) := by
  classical
  let _ : Nonempty B := hirr.1
  let R := P2L1F.reflsOf cs (⊥ : Submodule ℝ (B →₀ ℝ))
  have full : P2L1F.IsComp cs ⊥ R := all_reflections_component cs hirr
  have single (C) : P2L1F.IsComp cs ⊥ C ↔ C = R := by
    refine ⟨?_, fun e => e.symm ▸ full⟩
    rintro ⟨t,ht,rfl⟩
    obtain ⟨a, _, ha⟩ := full
    have conn (s) (hs : s ∈ R) : Relation.EqvGen (P2L1F.linked cs ⊥) a s :=
      (show s ∈ {w | w ∈ R ∧ Relation.EqvGen (P2L1F.linked cs ⊥) a w} from ha ▸ hs).2
    ext s
    exact ⟨And.left, fun hs => ⟨hs, .trans _ _ _ (.symm _ _ (conn _ ht)) (conn _ hs)⟩⟩
  have flat (Y) : P2L1F.IsCFlat cs R Y ↔ P2T1.IsFlat cs Y :=
    ⟨fun ⟨S,hr,he⟩ => ⟨S, fun t ht => (hr t ht).1, he⟩,
      fun ⟨S,hr,he⟩ => ⟨S, fun t ht => ⟨hr t ht, bot_le⟩, he⟩⟩
  have closed (Y) (hY : P2T1.IsFlat cs Y) : P2L1F.PC cs R Y = Y := by
    obtain ⟨S,hS,he⟩ := hY
    apply le_antisymm
    · intro x hx
      simp only [P2L1F.PC, P2L1F.interH, Submodule.mem_iInf] at hx
      rw [he]
      simp only [Submodule.mem_iInf]
      exact fun t ht => hx t ⟨⟨hS t ht,bot_le⟩, he.symm ▸ iInf_le_of_le t (iInf_le _ ht)⟩
    · intro x hx
      simp only [P2L1F.PC, P2L1F.interH, Submodule.mem_iInf]
      exact fun _ ht => ht.2 hx
  have hinter : P2L1F.interH cs R = ⊥ := by
    simpa only [P2L1F.PC, bot_le, and_true, Set.ofPred_mem_eq] using closed ⊥ (isFlat_bot cs χ)
  have rankR : P2L1F.rankC cs R = Fintype.card B := by rw [P2L1F.rankC, hinter, finrank_bot, Nat.sub_zero]
  have dimR : P2L1F.dimXC cs R X = Module.finrank ℝ X := by
    rw [P2L1F.dimXC, rankR, closed X hX]
    have hdim : Module.finrank ℝ X ≤ Fintype.card B := by
      simpa only [Module.finrank_finsupp_self] using Submodule.finrank_le X
    omega
  have numR : P2L1F.coxNumC cs R = (P2L2.hC χ : ℚ) := by
    have hset : R = {s | cs.IsReflection s} := by ext s; exact ⟨And.left, fun h => ⟨h, bot_le⟩⟩
    have hc := twice_reflection_card cs χ hirr
    change 2 * ({s | cs.IsReflection s} : Set W).ncard = _ at hc
    rw [P2L1F.coxNumC, rankR, hset]
    apply (div_eq_iff (show (Fintype.card B : ℚ) ≠ 0 by positivity)).2
    exact_mod_cast hc
  have chi (t : ℤ) : P2L1F.chiC cs R (ν R) X (t : ℚ) = (P2T1.chiX cs (ν R) X t : ℚ) := by
    have fin := (finite_flats cs).subset (show {Y | P2T1.IsFlat cs Y ∧ Y ≤ X} ⊆ _ from fun _ h => h.1)
    let T := fin.toFinset
    have mT (Y) : P2T1.IsFlat cs Y ∧ Y ≤ X ↔ Y ∈ T := fin.mem_toFinset.symm
    have mR (Y) : P2L1F.IsCFlat cs R Y ∧ Y ≤ X ↔ Y ∈ T := (and_congr_left (fun _ => flat Y)).trans (mT Y)
    rw [P2L1F.chiC, P2T1.chiX, finsum_cond_eq_sum_of_cond_iff _ (fun {Y} _ => mR Y),
      finsum_cond_eq_sum_of_cond_iff _ (fun {Y} _ => mT Y), rankR, Nat.sub_self, Int.cast_sum]
    simp only [Nat.sub_zero, Int.cast_mul, Int.cast_pow]
  refine ⟨single, ?_, ?_⟩
  · change P2L1F.IsMobiusC cs R (ν R) ↔ P2T1.IsMobius cs (ν R)
    simp only [P2L1F.IsMobiusC, P2T1.IsMobius, flat]
  · rw [finprod_cond_eq_prod_of_cond_iff _ (fun {D} _ => (single D).trans Finset.mem_singleton.symm),
        Finset.prod_singleton, dimR, closed X hX, numR]
    have ht : -(1 + (P2L2.hC χ : ℚ)) = ((-(P2L2.hC χ : ℤ)-1 : ℤ) : ℚ) := by push_cast; ring
    rw [ht, chi]

/-- Corollary 2 for a two-dimensional flat in arbitrary ambient rank. -/
private theorem cor2_plane (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (hν : ∀ Y C, P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C))
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hplane : Module.finrank ℝ X = 2) :
    (Module.finrank ℝ X : ℚ) * signedChi(cs,χ,μ,X) = ((P2L2.hC χ : ℚ) + 2) * lineWeights(cs,ν,X) := by
  classical
  let _ : Nonempty B := hirr.1
  let σ : W → Module.End ℝ (B →₀ ℝ) := HXPRINTBR.sg cs
  let d (s : W) : Module.End ℝ (B →₀ ℝ) := 1 - σ s
  let A (C : Set W) : Module.End ℝ (B →₀ ℝ) := ∑ s ∈ C.toFinset, d s
  let R (Y : Submodule ℝ (B →₀ ℝ)) := P2L1F.reflsOf cs Y
  let cls (Y : Submodule ℝ (B →₀ ℝ)) (t : W) :=
    {s | s ∈ R Y ∧ Relation.EqvGen (P2L1F.linked cs Y) t s}
  have ker_d (s : W) : LinearMap.ker (d s) = PRINTBR.fixSp cs s := by
    ext x
    change x - σ s x = 0 ↔ _
    exact sub_eq_zero.trans (eq_comm.trans HXPRINTBR.mem_fix.symm)
  have rank_d (s : W) : Module.finrank ℝ (LinearMap.range (d s)) = F48.reflLength cs s := by
    have hk := (d s).finrank_range_add_finrank_ker
    rw [ker_d, show Module.finrank ℝ (B →₀ ℝ) = Fintype.card B from Module.finrank_finsupp_self ℝ] at hk
    have hc : F48.reflLength cs s + Module.finrank ℝ (PRINTBR.fixSp cs s) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs s
    exact Nat.add_right_cancel (hk.trans hc.symm)
  have rank_refl {s : W} (hs : cs.IsReflection s) : Module.finrank ℝ (LinearMap.range (d s)) = 1 :=
    (rank_d s).trans (F48.RlApi.reflLength_of_isReflection cs hs)
  have d_apply (s : W) (x : (B →₀ ℝ)) : d s x = x - σ s x := rfl
  have mulσ (s t : W) (x : (B →₀ ℝ)) : σ (s * t) x = σ s (σ t x) := HXPRINTBR.sg_mul cs s t x
  have d_fix {s : W} {x : (B →₀ ℝ)} : d s x = 0 ↔ x ∈ PRINTBR.fixSp cs s := by
    change x ∈ LinearMap.ker (d s) ↔ _
    rw [ker_d]
  have trace_range {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (f : Module.End ℝ U) (a : ℝ) (he : ∀ x, f (f x) = a • f x) :
      LinearMap.trace ℝ U f = a * (Module.finrank ℝ (LinearMap.range f) : ℝ) := by
    have h : f.rangeRestrict.comp (LinearMap.range f).subtype = a • LinearMap.id := by
      ext ⟨_, x, rfl⟩
      exact he x
    change LinearMap.trace ℝ U ((LinearMap.range f).subtype.comp f.rangeRestrict) = _
    rw [LinearMap.trace_comp_comm', h, map_smul, LinearMap.trace_id, smul_eq_mul]
  have trace_refl {s : W} (hs : cs.IsReflection s) : LinearMap.trace ℝ (B →₀ ℝ) (d s) = 2 := by
    have hss (x : (B →₀ ℝ)) : σ s (σ s x) = x := by rw [← mulσ, hs.mul_self]; exact HXPRINTBR.sg_one cs x
    have h : ∀ x, d s (d s x) = (2 : ℝ) • d s x := by
      intro x
      simp only [d_apply, map_sub, hss]
      module
    rw [trace_range (d s) 2 h, rank_refl hs]
    norm_num
  have d_comm {s t : W} (he : s * t = t * s) (x : (B →₀ ℝ)) : d s (d t x) = d t (d s x) := by
    simp only [d_apply, map_sub, ← mulσ, he]
    abel
  have comm_of_d {s t : W} (he : ∀ x, d s (d t x) = d t (d s x)) : s * t = t * s := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    change σ (s * t) x = σ (t * s) x
    rw [mulσ, mulσ]
    have hh := he x
    simp only [d_apply, map_sub] at hh
    linear_combination (norm := module) hh
  have orth {s t : W} (hs : cs.IsReflection s) (ht : cs.IsReflection t) (hne : s ≠ t)
      (he : s * t = t * s) (x : (B →₀ ℝ)) : d s (d t x) = 0 := by
    have hn : s * t ≠ 1 := by
      intro e
      apply hne
      calc s = s * (t * t) := by rw [ht.mul_self, mul_one]
           _ = t := by rw [← mul_assoc, e, one_mul]
    have hl := F48.RlApi.reflLength_reflection_mul cs hs t
    rw [F48.RlApi.reflLength_of_isReflection cs ht] at hl
    have hpos := mt (F48.RlApi.reflLength_eq_zero_iff cs (s * t)).mp hn
    have hinc : LinearMap.range (d (s*t)) ≤ LinearMap.range (d s) ⊔ LinearMap.range (d t) := by
      rintro _ ⟨v, rfl⟩
      have hb : d (s*t) v = d s (σ t v) + d t v := by simp only [d_apply, mulσ]; abel
      rw [hb]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
    have hd := Submodule.finrank_mono hinc
    rw [rank_d] at hd
    have hf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (d s)) (LinearMap.range (d t))
    rw [rank_refl hs, rank_refl ht] at hf
    have bot : LinearMap.range (d s) ⊓ LinearMap.range (d t) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have mem : d s (d t x) ∈ LinearMap.range (d s) ⊓ LinearMap.range (d t) :=
      ⟨⟨_, rfl⟩, ⟨_, (d_comm he x).symm⟩⟩
    rwa [bot] at mem
  have cls_self {Y : Submodule ℝ (B →₀ ℝ)} {s : W} (hs : s ∈ R Y) : s ∈ cls Y s :=
    ⟨hs, Relation.EqvGen.refl s⟩
  have cls_eq {Y : Submodule ℝ (B →₀ ℝ)} {s t : W} (h : Relation.EqvGen (P2L1F.linked cs Y) s t) :
      cls Y s = cls Y t := by
    ext u
    exact ⟨fun h' => ⟨h'.1, .trans _ _ _ (.symm _ _ h) h'.2⟩, fun h' => ⟨h'.1, .trans _ _ _ h h'.2⟩⟩
  have cls_mem {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W} (hC : P2L1F.IsComp cs Y C) {s : W} (hs : s ∈ C) :
      s ∈ R Y ∧ C = cls Y s := by
    obtain ⟨t, ht, rfl⟩ := hC
    exact ⟨hs.1, cls_eq hs.2⟩
  have cls_conj {Y : Submodule ℝ (B →₀ ℝ)} {s t : W} (hs : s ∈ R Y) (ht : t ∈ R Y) :
      Relation.EqvGen (P2L1F.linked cs Y) t (s*t*s⁻¹) :=
    component_reflection_conjugate cs hs ht
  have adj_mem {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W} (hC : P2L1F.IsComp cs Y C)
      {s t : W} (hs : s ∈ C) (ht : t ∈ R Y) (he : s*t ≠ t*s) : t ∈ C := by
    obtain ⟨hsy, e⟩ := cls_mem hC hs
    rw [e]
    exact ⟨ht, .rel _ _ ⟨hsy, ht, he⟩⟩
  have A_apply (C : Set W) (x : (B →₀ ℝ)) : A C x = ∑ t ∈ C.toFinset, d t x := by simp [A, LinearMap.sum_apply]
  have central {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W} (hC : P2L1F.IsComp cs Y C) {s : W} (hs : s ∈ R Y) (x : (B →₀ ℝ)) :
      σ s (A C x) = A C (σ s x) := by
    let p := MulAut.conj s
    have pe (t : W) : p t = s*t*s⁻¹ := rfl
    have p2 (t : W) : p (p t) = t := by
      calc _ = (s*s)*t*(s*s)⁻¹ := by simp only [pe]; group
           _ = t := by simp [hs.1.mul_self]
    have mem {t : W} (ht : t ∈ C) : p t ∈ C := by
      obtain ⟨hy, e⟩ := cls_mem hC ht
      have er := cls_conj hs hy
      rw [e, cls_eq er]
      apply cls_self
      refine ⟨hy.1.conj s, fun v hv => HXPRINTBR.mem_fix.mpr ?_⟩
      change σ (s*t*s⁻¹) v = v
      rw [mulσ, mulσ, hs.1.inv, HXPRINTBR.mem_fix.mp (hs.2 hv), HXPRINTBR.mem_fix.mp (hy.2 hv), HXPRINTBR.mem_fix.mp (hs.2 hv)]
    rw [A_apply, map_sum, A_apply]
    apply Finset.sum_bij (fun t _ => p t)
    · intro t ht
      exact Set.mem_toFinset.mpr (mem (Set.mem_toFinset.mp ht))
    · exact fun _ _ _ _ e => p.injective e
    · exact fun t ht => ⟨p t, Set.mem_toFinset.mpr (mem (Set.mem_toFinset.mp ht)), p2 t⟩
    · intro t _
      rw [d_apply, d_apply, map_sub, ← mulσ, ← mulσ, pe]
      congr 2
      group
  have A_d {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W} (hC : P2L1F.IsComp cs Y C) {s : W} (hs : s ∈ R Y) (x : (B →₀ ℝ)) :
      A C (d s x) = d s (A C x) := by rw [d_apply, map_sub, ← central hC hs, d_apply]
  -- On the moving space of one component, the sum of the reflection operators 1 − s is scalar.
  have frame {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W} (hC : P2L1F.IsComp cs Y C) :
      ((P2L1F.coxNumC cs C : ℚ) : ℝ) ≠ 0 ∧ LinearMap.ker (A C) = P2L1F.interH cs C ∧
      ∀ x, A C (A C x) = ((P2L1F.coxNumC cs C : ℚ) : ℝ) • A C x := by
    have onLine {s : W} (hs : s ∈ R Y) : ∃ a : ℝ, ∀ x, A C (d s x) = a • d s x := by
      let U := LinearMap.range (d s)
      have keep (v) (hv : v ∈ U) : A C v ∈ U := by
        obtain ⟨x, rfl⟩ := hv
        exact ⟨_, (A_d hC hs x).symm⟩
      have hd : Module.finrank ℝ U = 1 := rank_refl hs.1
      have hn : U ≠ ⊥ := by intro e; rw [e, finrank_bot] at hd; omega
      obtain ⟨u, hu, hne⟩ := U.ne_bot_iff.mp hn
      have span := eq_span_singleton_of_mem_of_finrank_eq_one hd hu hne
      have multiple {v : (B →₀ ℝ)} (hv : v ∈ U) : ∃ b : ℝ, b • u = v :=
        Submodule.mem_span_singleton.mp (span ▸ hv)
      obtain ⟨a, hAu⟩ := multiple (keep u hu)
      refine ⟨a, fun x => ?_⟩
      obtain ⟨b, hb⟩ := multiple (show d s x ∈ U from ⟨_, rfl⟩)
      rw [← hb, map_smul, ← hAu, smul_comm]
    have choice (s : W) : ∃ a : ℝ, s ∈ R Y → ∀ x, A C (d s x) = a • d s x := by
      by_cases hs : s ∈ R Y
      · obtain ⟨a, e⟩ := onLine hs
        exact ⟨a, fun _ => e⟩
      · exact ⟨0, fun h => (hs h).elim⟩
    choose a ha using choice
    have eqScalar {s t : W} (hr : P2L1F.linked cs Y s t) : a s = a t := by
      have hz {u v : W} (hu : u ∈ R Y) (hv : v ∈ R Y) (hne : a u ≠ a v) (x : (B →₀ ℝ)) : d u (d v x) = 0 := by
        by_contra hc
        apply hne
        apply smul_left_injective ℝ hc
        change a u • d u (d v x) = a v • d u (d v x)
        rw [← ha u hu, A_d hC hu, ha v hv, map_smul]
      by_contra he
      exact hr.2.2 (comm_of_d (fun x => (hz hr.1 hr.2.1 he x).trans (hz hr.2.1 hr.1 (Ne.symm he) x).symm))
    have eqClass {s t : W} (hr : Relation.EqvGen (P2L1F.linked cs Y) s t) : a s = a t := by
      induction hr with
      | rel _ _ h => exact eqScalar h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    obtain ⟨s, hs, hcls⟩ := hC
    have hmem : s ∈ C := hcls.symm ▸ cls_self hs
    have localScalar {t : W} (ht : t ∈ C) (x : (B →₀ ℝ)) : A C (d t x) = a s • d t x := by
      have hb : t ∈ cls Y s := by rwa [← (show C = cls Y s from hcls)]
      rw [ha t hb.1, eqClass hb.2]
    have sq (x : (B →₀ ℝ)) : A C (A C x) = a s • A C x := by
      nth_rw 2 [A_apply]
      rw [map_sum, A_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl (fun t ht => localScalar (Set.mem_toFinset.mp ht) x)
    have htrace : LinearMap.trace ℝ (B →₀ ℝ) (A C) = 2 * (C.ncard : ℝ) := by
      rw [show A C = ∑ t ∈ C.toFinset, d t from rfl, map_sum]
      calc
        _ = ∑ _t ∈ C.toFinset, (2 : ℝ) :=
          Finset.sum_congr rfl (fun t ht => trace_refl (cls_mem ⟨s, hs, hcls⟩ (Set.mem_toFinset.mp ht)).1.1)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm]
    have htr := trace_range (A C) (a s) sq
    rw [htrace] at htr
    have hpos : 0 < (C.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite C)).mpr ⟨s, hmem⟩
    have hnz : a s ≠ 0 := by intro e; rw [e, zero_mul] at htr; linarith
    have ker : LinearMap.ker (A C) = P2L1F.interH cs C := by
      ext x
      simp only [LinearMap.mem_ker, P2L1F.interH, Submodule.mem_iInf]
      constructor
      · intro hx t ht
        apply d_fix.mp
        have hh := localScalar ht x
        rw [A_d ⟨s, hs, hcls⟩ (cls_mem ⟨s, hs, hcls⟩ ht).1, hx, map_zero] at hh
        exact (smul_eq_zero.mp hh.symm).resolve_left hnz
      · intro h
        rw [A_apply]
        exact Finset.sum_eq_zero (fun t ht => d_fix.mpr (h t (Set.mem_toFinset.mp ht)))
    have rnk : Module.finrank ℝ (LinearMap.range (A C)) = P2L1F.rankC cs C := by
      have hh := (A C).finrank_range_add_finrank_ker
      rw [ker, show Module.finrank ℝ (B →₀ ℝ) = Fintype.card B from Module.finrank_finsupp_self ℝ] at hh
      unfold P2L1F.rankC
      exact Nat.eq_sub_of_add_eq hh
    rw [rnk] at htr
    have hr : (P2L1F.rankC cs C : ℝ) ≠ 0 := by intro e; rw [e, mul_zero] at htr; linarith
    have he : ((P2L1F.coxNumC cs C : ℚ) : ℝ) = a s := by
      unfold P2L1F.coxNumC
      push_cast
      exact (div_eq_iff hr).mpr htr
    rw [he]
    exact ⟨hnz, ker, sq⟩
  have flat_mem {Y : Submodule ℝ (B →₀ ℝ)} (hy : P2T1.IsFlat cs Y) (x : (B →₀ ℝ)) :
      x ∈ Y ↔ ∀ t ∈ R Y, d t x = 0 := by
    refine ⟨fun h t ht => d_fix.mpr (ht.2 h), ?_⟩
    intro hv
    obtain ⟨S, hS, he⟩ := hy
    rw [he]
    simp only [Submodule.mem_iInf]
    intro t ht
    apply d_fix.mp (hv t ⟨hS t ht, ?_⟩)
    rw [he]
    exact iInf_le_of_le t (iInf_le _ ht)
  have allComp : P2L1F.IsComp cs (⊥ : Submodule ℝ (B →₀ ℝ)) (R ⊥) := all_reflections_component cs hirr
  have ambient_num : P2L1F.coxNumC cs (R ⊥) = (P2L2.hC χ : ℚ) := by
    have hinter : P2L1F.interH cs (R ⊥) = ⊥ := by
      ext x
      rw [P2L1F.interH]
      simp only [Submodule.mem_iInf]
      exact ⟨fun h => (flat_mem (HXP2C2AAux.isFlat_bot cs χ) x).2 fun t ht => d_fix.mpr (h t ht),
        fun hx t ht => ht.2 hx⟩
    have hset : R (⊥ : Submodule ℝ (B →₀ ℝ)) = {s | cs.IsReflection s} := by ext s; exact ⟨And.left, fun h => ⟨h, bot_le⟩⟩
    have hc := HXP2C2AAux.twice_reflection_card cs χ hirr
    change 2 * ({s | cs.IsReflection s} : Set W).ncard = _ at hc
    rw [P2L1F.coxNumC, P2L1F.rankC, hinter, finrank_bot, Nat.sub_zero, hset]
    apply (div_eq_iff (show (Fintype.card B : ℚ) ≠ 0 by positivity)).2
    exact_mod_cast hc
  have ambient (x : (B →₀ ℝ)) : A (R ⊥) x = (P2L2.hC χ : ℝ) • x := by
    obtain ⟨_, ker, sq⟩ := frame allComp
    have hkin : A (R ⊥) (A (R ⊥) x - (P2L2.hC χ : ℝ) • x) = 0 := by
      rw [map_sub, map_smul, sq, ambient_num, Rat.cast_natCast, sub_self]
    have hv : A (R ⊥) x - (P2L2.hC χ : ℝ) • x ∈ P2L1F.interH cs (R ⊥) := ker ▸ hkin
    simp only [P2L1F.interH, Submodule.mem_iInf] at hv
    have hz := (flat_mem (HXP2C2AAux.isFlat_bot cs χ) _).2 (fun s hs => d_fix.mpr (hv s hs))
    exact sub_eq_zero.mp hz
  have preserve {Y : Submodule ℝ (B →₀ ℝ)} (hYX : Y ≤ X) {C : Set W} (hC : P2L1F.IsComp cs Y C)
      {x : (B →₀ ℝ)} (hx : x ∈ X) : A C x ∈ X := by
    apply (flat_mem hX _).2
    intro t ht
    have htY : t ∈ R Y := ⟨ht.1, hYX.trans ht.2⟩
    rw [← A_d hC htY, (flat_mem hX x).1 hx t ht, map_zero]
  have outside {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W} (hC : P2L1F.IsComp cs Y C)
      {s : W} (hs : s ∈ R Y) (hsc : s ∉ C) (v : (B →₀ ℝ)) : d s (A C v) = 0 := by
    rw [A_apply, map_sum]
    apply Finset.sum_eq_zero
    intro t ht
    have htc := Set.mem_toFinset.mp ht
    have hty := (cls_mem hC htc).1
    have he : s*t = t*s := by
      by_contra hn
      exact hsc (adj_mem hC htc hs (Ne.symm hn))
    exact orth hs.1 hty.1 (fun h => hsc (h ▸ htc)) he v
  have Kmem (C : Set W) (v : (B →₀ ℝ)) :
      v ∈ P2L1F.interH cs C ↔ ∀ s ∈ C, v ∈ PRINTBR.fixSp cs s := by
    simp only [P2L1F.interH, Submodule.mem_iInf]
  have pc_sup {Y : Submodule ℝ (B →₀ ℝ)} (hYX : Y ≤ X) {C : Set W} (hC : P2L1F.IsComp cs Y C) :
      P2L1F.PC cs C X = P2L1F.interH cs C ⊔ X := by
    let a : ℝ := (P2L1F.coxNumC cs C : ℚ)
    obtain ⟨ha, ker, sq⟩ := frame hC
    have hpc (v : (B →₀ ℝ)) : v ∈ P2L1F.PC cs C X ↔
        ∀ t ∈ C, X ≤ PRINTBR.fixSp cs t → v ∈ PRINTBR.fixSp cs t := by
      simp only [P2L1F.PC, P2L1F.interH, Submodule.mem_iInf, Set.mem_ofPred_eq, and_imp]
    apply le_antisymm
    · intro v hv
      have hmem : A C v ∈ X := by
        apply (flat_mem hX _).2
        intro s hs
        have hy : s ∈ R Y := ⟨hs.1, hYX.trans hs.2⟩
        by_cases hc : s ∈ C
        · rw [← A_d hC hy, d_fix.mpr ((hpc _).1 hv s hc hs.2), map_zero]
        · exact outside hC hy hc v
      have hx : a⁻¹ • A C v ∈ X := X.smul_mem _ hmem
      have hk : v - a⁻¹ • A C v ∈ P2L1F.interH cs C := by
        rw [← ker, LinearMap.mem_ker, map_sub, map_smul, sq]
        change A C v - a⁻¹ • a • A C v = 0
        rw [inv_smul_smul₀ ha, sub_self]
      exact (sub_add_cancel v (a⁻¹ • A C v)) ▸ Submodule.add_mem_sup hk hx
    · exact sup_le (fun v hv => (hpc v).2 (fun t ht _ => (Kmem C v).1 hv t ht))
        (fun v hv => (hpc v).2 (fun _ _ ht => ht hv))
  have comp_poly_line {Y : Submodule ℝ (B →₀ ℝ)} (hy : P2T1.IsFlat cs Y) {C : Set W}
      (hC : P2L1F.IsComp cs Y C) (hd : Module.finrank ℝ (P2L1F.PC cs C X) = Module.finrank ℝ (P2L1F.interH cs C) + 1) (t : ℚ) :
      P2L1F.dimXC cs C X = 1 ∧ P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) t = t - 1 := by
    let K := P2L1F.interH cs C
    let P := P2L1F.PC cs C X
    let D := {s | s ∈ C ∧ X ≤ PRINTBR.fixSp cs s}
    have fK : P2L1F.IsCFlat cs C K := HXP2C2AAux.interH_isCFlat cs C
    have fP : P2L1F.IsCFlat cs C P := by
      refine ⟨D.toFinset, fun s hs => (show s ∈ D from Set.mem_toFinset.mp hs).1, ?_⟩
      simp only [P, D, P2L1F.PC, P2L1F.interH, Set.mem_toFinset, Set.mem_ofPred_eq]
    have leP : K ≤ P := HXP2C2AAux.interH_le_of_isCFlat cs fP
    change Module.finrank ℝ P = Module.finrank ℝ K + 1 at hd
    have hne : K ≠ P := by intro e; rw [e] at hd; omega
    have interval (Z : Submodule ℝ (B →₀ ℝ)) : (P2L1F.IsCFlat cs C Z ∧ Z ≤ P) ↔ Z ∈ ({K,P} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hle⟩
        by_cases e : Z = P
        · exact Or.inr e
        · have hl := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle e)
          exact Or.inl (Submodule.eq_of_le_of_finrank_le (show K ≤ Z from HXP2C2AAux.interH_le_of_isCFlat cs hf)
            (Nat.le_of_lt_succ (hl.trans_eq hd))).symm
      · rintro (rfl | rfl)
        exacts [⟨fK, leP⟩, ⟨fP, le_rfl⟩]
    have bounds (Z) : (P2L1F.IsCFlat cs C Z ∧ K ≤ Z ∧ Z ≤ P) ↔ Z ∈ ({K,P} : Finset _) :=
      ⟨fun h => (interval Z).1 ⟨h.1, h.2.2⟩, fun h => by
        obtain ⟨hf, hl⟩ := (interval Z).2 h
        exact ⟨hf, HXP2C2AAux.interH_le_of_isCFlat cs hf, hl⟩⟩
    have hμC := hν Y C hy hC
    have hm := hμC.2 P K fP fK leP hne
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => bounds Z)] at hm
    simp [hne, hμC.1 P fP] at hm
    have hμK : ν C P K = -1 := by omega
    have hbound : Module.finrank ℝ P ≤ Fintype.card B := by
      simpa only [Module.finrank_finsupp_self] using Submodule.finrank_le P
    have rank : P2L1F.rankC cs C = Fintype.card B - Module.finrank ℝ K := rfl
    have epK : Module.finrank ℝ K - (Fintype.card B - P2L1F.rankC cs C) = 0 := by rw [rank]; omega
    have epP : Module.finrank ℝ P - (Fintype.card B - P2L1F.rankC cs C) = 1 := by rw [rank]; omega
    constructor
    · change P2L1F.rankC cs C - (Fintype.card B - Module.finrank ℝ P) = 1
      rw [rank]; omega
    · change P2L1F.chiC cs C (ν C) P t = _
      rw [P2L1F.chiC, finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => interval Z),
        Finset.sum_insert (fun h => hne (Finset.mem_singleton.mp h)), Finset.sum_singleton, epK, epP, hμK, hμC.1 P fP]
      push_cast
      ring
  let factor (D : Set W) := (-1 : ℚ) ^ P2L1F.dimXC cs D X * P2L1F.chiC cs D (ν D)
    (P2L1F.PC cs D X) (-(1 + P2L1F.coxNumC cs D))
  let weight (Y : Submodule ℝ (B →₀ ℝ)) := ∏ᶠ (D : Set W) (_ : P2L1F.IsComp cs Y D), factor D
  have inactive {Y : Submodule ℝ (B →₀ ℝ)} (hy : P2T1.IsFlat cs Y) (hYX : Y ≤ X) {D : Set W}
      (hD : P2L1F.IsComp cs Y D) (hfix : X ≤ P2L1F.interH cs D) : factor D = 1 := by
    have pc := (pc_sup hYX hD).trans (sup_eq_left.mpr hfix)
    have dim : P2L1F.dimXC cs D X = 0 := by rw [P2L1F.dimXC, pc, P2L1F.rankC, Nat.sub_self]
    simp only [factor, dim, pow_zero, one_mul, pc]
    exact HXP2C2AAux.chiC_interH cs (hν Y D hy hD) _
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (K := ℝ) (V := X) (V' := B →₀ ℝ) X.subtype X.ker_subtype
  have qX (x : X) : q x = x := LinearMap.congr_fun hq x
  let compress (f : Module.End ℝ (B →₀ ℝ)) : Module.End ℝ X := q.comp (f.comp X.subtype)
  let tr (f : Module.End ℝ (B →₀ ℝ)) := LinearMap.trace ℝ X (compress f)
  let wt (s : W) := tr (d s)
  have trA (C : Set W) : tr (A C) = ∑ s ∈ C.toFinset, wt s := by
    have e : compress (A C) = ∑ s ∈ C.toFinset, compress (d s) := by
      apply LinearMap.ext; intro x
      change q (A C x) = _
      rw [A_apply, map_sum, LinearMap.sum_apply]
      rfl
    change LinearMap.trace ℝ X (compress (A C)) = _
    rw [e, map_sum]
  have wt_zero {s : W} (hs : X ≤ PRINTBR.fixSp cs s) : wt s = 0 := by
    have e : compress (d s) = 0 := by
      apply LinearMap.ext; intro x
      change q (d s x) = 0
      rw [d_fix.mpr (hs x.2), map_zero]
    simp only [wt, tr, e, map_zero]
  have sum_wt : ∑ s ∈ (R ⊥).toFinset, wt s = (2 : ℝ) * (P2L2.hC χ : ℝ) := by
    have e : compress (A (R ⊥)) = (P2L2.hC χ : ℝ) • LinearMap.id := by
      apply LinearMap.ext; intro x
      change q (A (R ⊥) x) = (P2L2.hC χ : ℝ) • x
      rw [ambient, map_smul, qX]
    rw [← trA]
    change LinearMap.trace ℝ X (compress (A (R ⊥))) = _
    have scalar {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] (b : ℝ) :
        LinearMap.trace ℝ U (b • (LinearMap.id : Module.End ℝ U)) = b * (Module.finrank ℝ U : ℝ) := by
      rw [map_smul, LinearMap.trace_id, smul_eq_mul]
    rw [e]
    exact (scalar (U := X) _).trans (by rw [hplane, Nat.cast_ofNat, mul_comm])
  -- A line in the plane leaves one moving component on the quotient. Its trace gives its weight.
  have line_eval (L : Submodule ℝ (B →₀ ℝ)) (hflat : P2T1.IsFlat cs L) (hL : Module.finrank ℝ L = 1) (hLX : L ≤ X) :
      (weight L : ℝ) = 2 + ∑ s ∈ (R L).toFinset, wt s := by
    have middle {Z : Submodule ℝ (B →₀ ℝ)} (hl : L ≤ Z) (hh : Z ≤ X) : Z = L ∨ Z = X := by
      by_cases e : Z = X
      · exact Or.inr e
      · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hh e)
        exact Or.inl (Submodule.eq_of_le_of_finrank_le hl (by omega)).symm
    obtain ⟨s, hs, v, hv, hd⟩ : ∃ s ∈ R L, ∃ v ∈ X, d s v ≠ 0 := by
      by_contra! h
      have hXL : X ≤ L := fun x hx => (flat_mem hflat x).2 fun t ht => h t ht x hx
      have hr := Submodule.finrank_mono hXL
      omega
    let C := cls L s
    let K := P2L1F.interH cs C
    have comp : P2L1F.IsComp cs L C := ⟨s, hs, rfl⟩
    have hsC : s ∈ C := cls_self hs
    have hLK : L ≤ K := fun x hx => (Kmem C x).2 fun t ht => (cls_mem comp ht).1.2 hx
    obtain ⟨ha, hker, sq⟩ := frame comp
    let a : ℝ := (P2L1F.coxNumC cs C : ℚ)
    have hvK : v ∉ K := fun h => hd (d_fix.mpr ((Kmem C v).1 h s hsC))
    have memK (x : B →₀ ℝ) : x ∈ K ↔ A C x = 0 := by
      rw [show K = LinearMap.ker (A C) from hker.symm]; rfl
    have hinf : K ⊓ X = L :=
      (middle (le_inf hLK hLX) inf_le_right).resolve_right fun e => hvK (show v ∈ K ⊓ X from e.symm ▸ hv).1
    have hnz : A C v ≠ 0 := fun e => hvK ((memK _).2 e)
    have hnL : A C v ∉ L := by
      intro h
      have hz : A C (A C v) = 0 := (memK _).1 (hLK h)
      rw [sq] at hz
      exact hnz ((smul_eq_zero.mp hz).resolve_left ha)
    have hother {t : W} (ht : t ∈ R L) (htC : t ∉ C) : X ≤ PRINTBR.fixSp cs t := by
      have hz := d_fix.mp (outside comp ht htC v)
      have hy := preserve hLX comp hv
      have h : X ⊓ PRINTBR.fixSp cs t = X :=
        (middle (le_inf hLX ht.2) inf_le_left).resolve_left fun e => hnL (e ▸ (show A C v ∈ X ⊓ PRINTBR.fixSp cs t from ⟨hy, hz⟩))
      exact h ▸ (inf_le_right : X ⊓ PRINTBR.fixSp cs t ≤ PRINTBR.fixSp cs t)
    have hdP : Module.finrank ℝ (P2L1F.PC cs C X) = Module.finrank ℝ K + 1 := by
      have hm := Submodule.finrank_sup_add_finrank_inf_eq K X
      rw [hinf, hL, hplane] at hm
      rw [pc_sup hLX comp]
      change Module.finrank ℝ (K ⊔ X : Submodule ℝ (B →₀ ℝ)) = _
      omega
    have hf : factor C = 2 + P2L1F.coxNumC cs C := by
      obtain ⟨dC, poly⟩ := comp_poly_line hflat comp hdP (-(1 + P2L1F.coxNumC cs C))
      simp only [factor, dC, poly, pow_one]
      ring
    have rest {D : Set W} (hD : P2L1F.IsComp cs L D) (hne : D ≠ C) : factor D = 1 := by
      apply inactive hflat hLX hD
      intro x hx
      apply (Kmem D x).2
      intro t ht
      have hc : t ∉ C := fun h => hne ((cls_mem hD ht).2.trans (cls_mem comp h).2.symm)
      exact hother (cls_mem hD ht).1 hc hx
    let comps := {D | P2L1F.IsComp cs L D}.toFinset
    have cmem (D : Set W) : P2L1F.IsComp cs L D ↔ D ∈ comps := by simp only [comps, Set.mem_toFinset, Set.mem_ofPred_eq]
    have wC : weight L = 2 + P2L1F.coxNumC cs C := by
      unfold weight
      rw [finprod_cond_eq_prod_of_cond_iff _ (fun {D} _ => cmem D)]
      exact (Finset.prod_eq_single_of_mem C ((cmem C).1 comp) (fun D hD => rest ((cmem D).2 hD))).trans hf
    let g : Module.End ℝ X := compress (A C)
    have fg (x : X) : (g x : (B →₀ ℝ)) = A C x :=
      congrArg Subtype.val (qX ⟨A C x, preserve hLX comp x.2⟩)
    have hg (x : X) : g (g x) = a • g x := by
      apply Subtype.ext
      change (g (g x) : (B →₀ ℝ)) = a • (g x : (B →₀ ℝ))
      rw [fg, fg, sq]
    have kerG : LinearMap.ker g = L.comap X.subtype := by
      ext x
      change g x = 0 ↔ (x : (B →₀ ℝ)) ∈ L
      constructor
      · intro e
        have e' : A C x = 0 := (fg x).symm.trans (congrArg Subtype.val e)
        exact hinf ▸ (show (x : (B →₀ ℝ)) ∈ K ⊓ X from ⟨(memK _).2 e', x.2⟩)
      · intro h
        apply Subtype.ext
        change (g x : (B →₀ ℝ)) = 0
        rw [fg]
        exact (memK _).1 (hLK h)
    have rk : Module.finrank ℝ (LinearMap.range g) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := X) (V₂ := X) g
      rw [kerG, (Submodule.comapSubtypeEquivOfLe hLX).finrank_eq, hL, hplane] at h
      omega
    have sumC : ∑ t ∈ C.toFinset, wt t = a := by
      calc
        _ = tr (A C) := by
          rw [trA C]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext t
          simp only [Set.mem_toFinset]
        _ = a * (Module.finrank ℝ (LinearMap.range g) : ℝ) := trace_range (U := X) g a hg
        _ = a := by rw [rk, Nat.cast_one, mul_one]
    have sumR : ∑ t ∈ C.toFinset, wt t = ∑ t ∈ (R L).toFinset, wt t := by
      apply Finset.sum_subset
      · exact fun t h => Set.mem_toFinset.mpr (cls_mem comp (Set.mem_toFinset.mp h)).1
      · exact fun t ht hn => wt_zero (hother (Set.mem_toFinset.mp ht) fun h => hn (Set.mem_toFinset.mpr h))
    rw [wC, ← sumR, sumC]
    push_cast
    rfl
  let Sset := {L : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X}
  have hfin : Sset.Finite := (HXP2C2AAux.finite_flats cs).subset fun _ h => h.1
  let S := hfin.toFinset
  have memS (L : Submodule ℝ (B →₀ ℝ)) : (P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X) ↔ L ∈ S := hfin.mem_toFinset.symm
  have cut {s : W} (hs : cs.IsReflection s) (hn : ¬ X ≤ PRINTBR.fixSp cs s) :
      X ⊓ PRINTBR.fixSp cs s ∈ S := by
    let H := PRINTBR.fixSp cs s
    have hflat : P2T1.IsFlat cs (X ⊓ H) := by
      obtain ⟨T, ht, he⟩ := hX
      refine ⟨insert s T, ?_, ?_⟩
      · intro t h
        rcases Finset.mem_insert.mp h with rfl | h
        exacts [hs, ht _ h]
      · rw [Finset.iInf_insert, ← he, inf_comm]
    have hf : Module.finrank ℝ (X ⊔ H : Submodule ℝ (B →₀ ℝ)) + Module.finrank ℝ (X ⊓ H : Submodule ℝ (B →₀ ℝ)) =
        Module.finrank ℝ X + Module.finrank ℝ H := Submodule.finrank_sup_add_finrank_inf_eq X H
    have hd : Module.finrank ℝ (X ⊔ H : Submodule ℝ (B →₀ ℝ)) ≤ Fintype.card B := by
      simpa only [Module.finrank_finsupp_self] using Submodule.finrank_le (X ⊔ H)
    have hh : 1 + Module.finrank ℝ H = Fintype.card B := HXP2C2AAux.reflection_fix_finrank cs hs
    have hlt : X ⊓ H < X := lt_of_le_of_ne inf_le_left (fun e => hn (e ▸ (inf_le_right : X ⊓ H ≤ H)))
    have hdlt := Submodule.finrank_lt_finrank_of_lt hlt
    have cardH : Module.finrank ℝ (X ⊔ H : Submodule ℝ (B →₀ ℝ)) ≤ 1 + Module.finrank ℝ H := hd.trans_eq hh.symm
    rw [hplane] at hf hdlt
    have dimI : Module.finrank ℝ (X ⊓ H : Submodule ℝ (B →₀ ℝ)) = 1 := by omega
    exact (memS _).1 ⟨hflat, dimI, inf_le_left⟩
  have swapSum : (∑ L ∈ S, ∑ s ∈ (R L).toFinset, wt s) = ∑ s ∈ (R ⊥).toFinset, wt s := by
    have expand (L : Submodule ℝ (B →₀ ℝ)) : (∑ s ∈ (R L).toFinset, wt s) =
        ∑ s ∈ (R ⊥).toFinset, if L ≤ PRINTBR.fixSp cs s then wt s else 0 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_filter, Set.mem_toFinset]
      exact ⟨fun h => ⟨⟨h.1, bot_le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases hall : X ≤ PRINTBR.fixSp cs s
    · simp [wt_zero hall]
    · let L := X ⊓ PRINTBR.fixSp cs s
      have hm : L ∈ S := cut (Set.mem_toFinset.mp hs).1 hall
      have eqL {Y} (hy : Y ∈ S) (h : Y ≤ PRINTBR.fixSp cs s) : Y = L :=
        Submodule.eq_of_le_of_finrank_le (le_inf ((memS Y).2 hy).2.2 h) (by rw [((memS L).2 hm).2.1, ((memS Y).2 hy).2.1])
      rw [Finset.sum_eq_single_of_mem L hm (by
        intro Y hy hn
        exact ite_eq_right (fun h => hn (eqL hy h)))]
      rw [ite_eq_left (show L ≤ PRINTBR.fixSp cs s from inf_le_right), ite_eq_left bot_le]
  have result : (∑ L ∈ S, (weight L : ℝ)) = 2 * ((P2L2.hC χ : ℝ) + (S.card : ℝ)) := by
    calc
      _ = ∑ L ∈ S, (2 + ∑ s ∈ (R L).toFinset, wt s) :=
        Finset.sum_congr rfl fun L h => line_eval L ((memS L).2 h).1 ((memS L).2 h).2.1 ((memS L).2 h).2.2
      _ = _ := by rw [Finset.sum_add_distrib, swapSum, sum_wt, Finset.sum_const, nsmul_eq_mul]; ring
  apply (HXP2C2AAux.cor2_plane_iff cs χ hμ ν hX hplane).2
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {L} _ => memS L), Set.ncard_eq_toFinset_card _ hfin]
  change (∑ L ∈ S, weight L) = 2 * ((P2L2.hC χ : ℚ) + (S.card : ℚ))
  exact_mod_cast result

end HXP2C2AAux

namespace HXP2C2AAux

private theorem word_root_correspondence {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    ∃ e : Fin (P2L2.word χ 1).length ↪ (B →₀ ℝ),
      (∀ a, a ∈ F16.aPos cs ↔ ∃ j, e j = a) ∧
      (∀ j, F16.rootRefl cs (e j) = ((P2L2.word χ 1).get j).2) ∧
      (∀ j i, (((P2L2.word χ 1).get j).1 = 0 ∨ ((P2L2.word χ 1).get j).1 = P2L2.hC χ + 1) →
        ((P2L2.word χ 1).get j).2 = cs.simple i → e j = -F16.simpleRoot i) ∧
      (∀ f, P2L2.prodL χ 1 f = F48.jvProd χ (f.map e)) ∧
      (∀ f, P2L2.IsFace χ 1 f ↔ f.map e ∈ F16.gammaC χ) := by
  classical
  let word := P2L2.word χ 1
  let h := P2L2.hC χ
  let g := PRINTBR.coxC χ
  let ref := F16.rootRefl cs
  let n (j : Fin word.length) := h + 1 - (word.get j).1
  have hlev : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  have gneg (i : B) : ref (-F16.simpleRoot i) = cs.simple i :=
    (F48.RootApi.rootRefl_neg cs (F16.Glue.simpleRoot_mem_roots cs i)).trans (F48.RootApi.rootRefl_simpleRoot cs i)
  have root {k : ℕ} (hk : k ≤ h + 1) {a} (ha : a ∈ F16.lev χ k) : a ∈ F16.roots cs :=
    F48.RootApi.mem_roots_of_mem_aPos cs (F48.Levels.mem_aPos_of_mem_lev cs χ hlev hk ha)
  have uniqueRoot {k : ℕ} (hk : k ≤ h + 1) {a b} (ha : a ∈ F16.lev χ k) (hb : b ∈ F16.lev χ k)
      (he : ref a = ref b) : a = b := by
    by_contra hn
    have hneg := (F48.RootApi.rootRefl_inj cs (root hk ha) (root hk hb) he).resolve_left hn
    have hz := (F48.levc cs χ hlev k hk a b ha hb).1 hn
    rw [hneg, map_neg, LinearMap.neg_apply, F48.RootApi.geometricForm_root_self cs (root hk hb)] at hz
    norm_num at hz
  have levels : ∀ k, k ≤ h + 1 → ∀ t : W, t ∈ P2L2.blk χ (h + 1 - k) ↔
      ∃ a ∈ F16.lev χ k, ref a = t := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
      intro _ t
      rw [Nat.sub_zero, HXP2C2AAux.blk_period cs χ hirr 1]
      constructor
      · intro ht
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        exact ⟨_, (F48.Levels.mem_lev_zero_iff χ _).mpr
          ⟨i, (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2, rfl⟩, gneg i⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨i, hi, rfl⟩ := (F48.Levels.mem_lev_zero_iff χ _).mp ha
        rw [gneg]
        exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), rfl⟩
    | one =>
      intro _ t
      have eqb : t ∈ P2L2.blk χ h ↔ t ∈ P2L2.blk χ 0 := by
        simpa only [Nat.add_zero] using HXP2C2AAux.blk_period cs χ hirr 0 t
      rw [show h+1-1 = h by omega, eqb]
      constructor
      · intro ht
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        exact ⟨_, (F48.Levels.mem_lev_one_iff χ _).mpr
          ⟨i, (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2, rfl⟩, F48.RootApi.rootRefl_simpleRoot cs _⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨i, hi, rfl⟩ := (F48.Levels.mem_lev_one_iff χ _).mp ha
        rw [show ref (F16.simpleRoot i) = cs.simple i from F48.RootApi.rootRefl_simpleRoot cs _]
        exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), rfl⟩
    | more k ih _ =>
      intro hk t
      let j := h+1-(k+2)
      have hj : h+1-k = j+2 := by dsimp [j]; omega
      have prev := ih (by omega)
      have pair (t : W) : g⁻¹*t*g ∈ P2L2.blk χ (h+1-k) ↔ t ∈ P2L2.blk χ j := by
        rw [hj, P2L2.blk, List.mem_map]
        exact ⟨fun ⟨s,hs,e⟩ => (mul_left_cancel (mul_right_cancel e)) ▸ hs, fun ht => ⟨t,ht,rfl⟩⟩
      rw [← pair t, prev]
      constructor
      · rintro ⟨a, ha, he⟩
        refine ⟨_, (F48.Levels.mem_lev_add_two_iff cs χ hlev hk _).mpr ⟨a,ha,rfl⟩, ?_⟩
        change F16.rootRefl cs (F16.CoxeterSystem.geometricRepresentation cs g a) = t
        rw [F48.RootApi.rootRefl_conj cs (root (k := k) (by omega) ha), show F16.rootRefl cs a = _ from he]
        group
      · rintro ⟨b, hb, he⟩
        obtain ⟨a, ha, rfl⟩ := (F48.Levels.mem_lev_add_two_iff cs χ hlev hk _).mp hb
        change F16.rootRefl cs (F16.CoxeterSystem.geometricRepresentation cs g a) = t at he
        rw [F48.RootApi.rootRefl_conj cs (root (k := k) (by omega) ha)] at he
        refine ⟨a, ha, ?_⟩
        rw [← he]
        change F16.rootRefl cs a = _
        group
  have cap (j : Fin word.length) : (word.get j).1 ≤ h+1 := by
    have hh := HXP2C2AAux.word_block_lt cs χ 1 j
    change (word.get j).1 < 1*h+2 at hh
    omega
  have nc (j : Fin word.length) : n j ≤ h+1 := Nat.sub_le _ _
  have rev (j : Fin word.length) : h+1-n j = (word.get j).1 := by
    change h+1-(h+1-(word.get j).1) = (word.get j).1
    have := cap j
    omega
  have posRoot (j : Fin word.length) : ∃ a ∈ F16.lev χ (n j), ref a = (word.get j).2 := by
    apply (levels _ (nc j) _).mp
    rw [rev]
    exact ((HXP2C2AAux.mem_word_iff cs χ 1 _).mp (word.get_mem j)).2
  choose lab hlab hRef using posRoot
  have inj : Function.Injective lab := by
    intro j k e
    have hn := F48.Levels.lev_unique cs χ hlev (nc j) (nc k) (e ▸ hlab j) (hlab k)
    apply (List.nodup_iff_injective_get.mp (HXP2C2AAux.word_nodup cs χ 1))
    exact Prod.ext ((rev j).symm.trans ((congrArg (h+1-·) hn).trans (rev k)))
      ((hRef j).symm.trans ((congrArg ref e).trans (hRef k)))
  let e : Fin word.length ↪ (B →₀ ℝ) := ⟨lab, inj⟩
  have valid (j : Fin word.length) : e j ∈ F16.aPos cs :=
    F48.Levels.mem_aPos_of_mem_lev cs χ hlev (nc j) (hlab j)
  have onto (a) : a ∈ F16.aPos cs ↔ ∃ j, e j = a := by
    refine ⟨fun ha => ?_, fun ⟨j, he⟩ => he ▸ valid j⟩
    obtain ⟨k, hk, hka⟩ := F48.Levels.exists_mem_lev cs χ hlev ha
    change k ≤ h+1 at hk
    have hp : (h+1-k, ref a) ∈ word :=
      (HXP2C2AAux.mem_word_iff cs χ 1 _).mpr ⟨by change h+1-k < 1*h+2; omega, (levels _ hk _).mpr ⟨a,hka,rfl⟩⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    have hn : n j = k := by
      change h+1-(word.get j).1 = k
      rw [hj]
      change h+1-(h+1-k) = k
      omega
    exact ⟨j, uniqueRoot hk (hn ▸ hlab j) hka ((hRef j).trans (congrArg Prod.snd hj))⟩
  have ends (j : Fin word.length) (i : B) (hj : (word.get j).1 = 0 ∨ (word.get j).1 = h + 1)
      (hi : (word.get j).2 = cs.simple i) : e j = -F16.simpleRoot i := by
    have ha := hlab j
    obtain hj | hj := hj
    · have hn : n j = χ.order+1 := by
        change h+1-(word.get j).1 = h+1
        rw [hj, Nat.sub_zero]
      rw [hn, (F44.top_levels cs χ hlev).2] at ha
      obtain ⟨s, _, hs⟩ := ha
      have hsi : s = i := F16.Glue.simple_injective cs
        ((gneg s).symm.trans ((congrArg ref hs).symm.trans ((hRef j).trans hi)))
      exact hs.trans (congrArg (fun s => -F16.simpleRoot s) hsi)
    · have hn : n j = 0 := by
        change h+1-(word.get j).1 = 0
        rw [hj, Nat.sub_self]
      rw [hn, F48.Levels.mem_lev_zero_iff] at ha
      obtain ⟨s, _, hs⟩ := ha
      have hsi : s = i := F16.Glue.simple_injective cs
        ((gneg s).symm.trans ((congrArg ref hs).symm.trans ((hRef j).trans hi)))
      exact hs.trans (congrArg (fun s => -F16.simpleRoot s) hsi)
  have products (f : Finset (Fin word.length)) : P2L2.prodL χ 1 f = F48.jvProd χ (f.map e) := by
    let A (k : ℕ) := (P2L2.blk χ k).filter (fun t => decide ((k,t) ∈ f.image word.get))
    let D (k : ℕ) := (f.map e).filter (fun a => a ∈ F16.lev χ k)
    have per (k) (hk : k < h+2) : (A k).prod = F48.levProd χ (f.map e) (h+1-k) := by
      let p := h+1-k
      have nd : ((D p).toList.map ref).Nodup := by
        refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
        intro a ha b hb eq
        exact uniqueRoot (Nat.sub_le _ _) (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
          (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2 eq
      apply List.Perm.prod_eq'
      · apply (List.perm_ext_iff_of_nodup ((HXP2C2AAux.blk_nodup cs χ k).filter _) nd).mpr
        intro t
        constructor
        · intro ht
          obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (of_decide_eq_true (List.mem_filter.mp ht).2)
          exact List.mem_map.mpr ⟨e j, Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_map.mpr ⟨j,hj,rfl⟩, by
              change lab j ∈ F16.lev χ (h+1-k)
              simpa only [n, he] using hlab j⟩),
            (hRef j).trans (congrArg Prod.snd he)⟩
        · intro ht
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
          obtain ⟨hf, hpa⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hf
          have hn := F48.Levels.lev_unique cs χ hlev (nc j) (show p ≤ h+1 from Nat.sub_le _ _) (hlab j) hpa
          have hkey : (word.get j).1 = k := by have := rev j; dsimp [p] at hn; omega
          have ht := ((HXP2C2AAux.mem_word_iff cs χ 1 _).mp (word.get_mem j)).2
          change (word.get j).2 ∈ P2L2.blk χ (word.get j).1 at ht
          rw [hkey] at ht
          exact List.mem_filter.mpr ⟨(hRef j).symm ▸ ht, decide_eq_true (Finset.mem_image.mpr
            ⟨j,hj,Prod.ext hkey (hRef j).symm⟩)⟩
      · exact List.pairwise_of_forall_mem_list (fun _ ht _ hs =>
          HXP2C2AAux.commute_of_mem_blk cs χ k (List.mem_filter.mp ht).1 (List.mem_filter.mp hs).1)
    have hr : (List.range (h+2)).reverse = (List.range (h+2)).map (h+1-·) := by
      have he := @List.reverse_range' 0 (h+2)
      simpa only [← List.range_eq_range', Nat.zero_add, show h+2-1 = h+1 by omega] using he
    rw [HXP2C2AAux.prodL_eq_blockProd, one_mul]
    change ((List.range (h+2)).map (fun k => (A k).prod)).prod =
      ((List.range (h+2)).reverse.map (F48.levProd χ (f.map e))).prod
    rw [hr, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun k hk => per k (List.mem_range.mp hk))
  refine ⟨e, onto, hRef, ends, products, ?_⟩
  intro f
  rw [← F48.gammaJV_eq cs hirr χ hlev (F49.compat_c1 cs χ), F48.Gamma.mem_gammaJV]
  have hs : f.map e ⊆ F16.aPos cs := by rintro _ h; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h; exact valid j
  simp only [hs, true_and, Finset.card_map]
  change (PRINTBR.reflLen cs (P2L2.prodL χ 1 f) = f.card ∧ PRINTBR.absOrd cs (P2L2.prodL χ 1 f) _) ↔
    PRINTBR.absOrd cs (F48.jvProd χ (f.map e)) _ ∧ PRINTBR.reflLen cs (F48.jvProd χ (f.map e)) = f.card
  rw [products, and_comm]
  rfl

private theorem fixed_complement_preimage {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (p g : W) (hp : PRINTBR.absOrd cs p g) :
    PRINTBR.fixSp cs (p⁻¹*g) = (PRINTBR.movSp cs p).comap (HXPRINTBR.sg cs g - LinearMap.id) := by
  let q := p⁻¹*g
  have hprod : p*q = g := mul_inv_cancel_left _ _
  have car (w : W) : PRINTBR.reflLen cs w = Module.finrank ℝ (PRINTBR.movSp cs w) :=
    F9.carter_reflLength cs w
  have hl : PRINTBR.reflLen cs p + PRINTBR.reflLen cs q = PRINTBR.reflLen cs g := hp
  have hl' := Submodule.finrank_mono (HXPRINTBR.mov_mul cs p q)
  rw [hprod] at hl'
  have hdis : PRINTBR.movSp cs p ⊓ PRINTBR.movSp cs q = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (PRINTBR.movSp cs p) (PRINTBR.movSp cs q)
    simp only [car] at hl
    omega
  ext x
  change x ∈ PRINTBR.fixSp cs q ↔ HXPRINTBR.sg cs g x - x ∈ PRINTBR.movSp cs p
  have hσ : HXPRINTBR.sg cs g x = HXPRINTBR.sg cs p (HXPRINTBR.sg cs q x) :=
    hprod ▸ HXPRINTBR.sg_mul cs p q x
  rw [HXPRINTBR.mem_fix, hσ]
  constructor
  · intro hx
    rw [hx]
    exact HXPRINTBR.sub_mem_mov cs p x
  · intro hx
    have hy := (PRINTBR.movSp cs p).sub_mem hx (HXPRINTBR.sub_mem_mov cs p (HXPRINTBR.sg cs q x))
    have he : HXPRINTBR.sg cs p (HXPRINTBR.sg cs q x) - x -
        (HXPRINTBR.sg cs p (HXPRINTBR.sg cs q x) - HXPRINTBR.sg cs q x) = HXPRINTBR.sg cs q x - x := by abel
    rw [he] at hy
    have hd : HXPRINTBR.sg cs q x - x ∈ PRINTBR.movSp cs p ⊓ PRINTBR.movSp cs q :=
      ⟨hy, HXPRINTBR.sub_mem_mov cs q x⟩
    rw [hdis] at hd
    exact sub_eq_zero.mp hd

private theorem moved_space_of_word_roots {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (e : Fin (P2L2.word χ 1).length ↪ (B →₀ ℝ))
    (hr : ∀ j, e j ∈ F16.aPos cs) (ht : ∀ j, F16.rootRefl cs (e j) = ((P2L2.word χ 1).get j).2)
    (f : Finset (Fin (P2L2.word χ 1).length)) (hl : PRINTBR.reflLen cs (P2L2.prodL χ 1 f) = f.card) :
    PRINTBR.movSp cs (P2L2.prodL χ 1 f) = Submodule.span ℝ ((f.map e : Finset _) : Set (B →₀ ℝ)) := by
  classical
  let S := Submodule.span ℝ ((f.map e : Finset _) : Set (B →₀ ℝ))
  let t (j : Fin (P2L2.word χ 1).length) := ((P2L2.word χ 1).get j).2
  have each (j) (hj : j ∈ f) : PRINTBR.movSp cs (t j) ≤ S := by
    change PRINTBR.movSp cs (((P2L2.word χ 1).get j).2) ≤ _
    rw [← ht j]
    refine (HXPRINTBR.root_mov cs (F48.RootApi.isRootReflection_rootRefl cs
      (F48.RootApi.mem_roots_of_mem_aPos cs (hr j)))).trans (Submodule.span_mono ?_)
    exact Set.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  have inc (l : List (Fin (P2L2.word χ 1).length)) (hf : ∀ j ∈ l, j ∈ f) :
      PRINTBR.movSp cs (l.map t).prod ≤ S := by
    induction l with
    | nil => simp [HXPRINTBR.mov_one]
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (HXPRINTBR.mov_mul cs _ _).trans (sup_le (each j (hf j List.mem_cons_self))
        (ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))))
  apply Submodule.eq_of_le_of_finrank_le (inc ((List.finRange _).filter (fun j => decide (j ∈ f)))
    (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2))
  have hc : PRINTBR.reflLen cs (P2L2.prodL χ 1 f) = Module.finrank ℝ (PRINTBR.movSp cs (P2L2.prodL χ 1 f)) :=
    F9.carter_reflLength cs _
  exact (finrank_span_finset_le_card (f.map e)).trans_eq ((Finset.card_map e).trans (hl.symm.trans hc))

private theorem label_preimage {A V : Type} [Fintype A] [DecidableEq V] (e : A ↪ V) (s : Finset V)
    (hs : ∀ x ∈ s, ∃ j, e j = x) : ∃ f : Finset A, f.map e = s := by
  classical
  have h : s ⊆ Finset.univ.map e := by
    intro x hx
    obtain ⟨j,rfl⟩ := hs x hx
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  obtain ⟨f,_,hf⟩ := Finset.subset_map_iff.mp h
  exact ⟨f,hf.symm⟩

private theorem root_face_count {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (X : Submodule ℝ (B →₀ ℝ)) :
    P2L3.Fall cs χ X 1 =
      {r : Finset (B →₀ ℝ) | r ∈ F16.gammaC χ ∧ P2L2.SameType cs X
        ((Submodule.span ℝ (r : Set _)).comap (HXPRINTBR.sg cs (PRINTBR.coxC χ) - LinearMap.id))}.ncard := by
  classical
  obtain ⟨e, onto, ht, _, _, hf⟩ := word_root_correspondence cs χ hirr
  have valid (j) := (onto (e j)).2 ⟨j, rfl⟩
  have eqv (f) : (P2L2.IsFace χ 1 f ∧ P2L2.SameType cs X
        (PRINTBR.fixSp cs ((P2L2.prodL χ 1 f)⁻¹ * PRINTBR.coxC χ))) ↔
      f.map e ∈ F16.gammaC χ ∧ P2L2.SameType cs X
        ((Submodule.span ℝ ((f.map e : Finset _) : Set _)).comap (HXPRINTBR.sg cs (PRINTBR.coxC χ) - LinearMap.id)) := by
    by_cases h : P2L2.IsFace χ 1 f
    · rw [fixed_complement_preimage cs _ _ h.2, moved_space_of_word_roots cs χ e valid ht _ h.1, hf]
    · simp only [h, (hf f).not.mp h, false_and]
  apply Set.ncard_congr (fun f _ => f.map e)
  · exact fun f h => (eqv f).mp h
  · exact fun _ _ _ _ h => Finset.map_injective e h
  · rintro r ⟨hr, hX⟩
    obtain ⟨f, rfl⟩ := label_preimage e r (fun a ha => (onto a).mp (((F16.CpfApi.mem_gammaC_iff χ r).mp hr).1 ha))
    exact ⟨f, (eqv f).mpr ⟨hr,hX⟩, rfl⟩

private theorem component_factor_transport {B W K H : Type} [Fintype B] [Group W] [Fintype W]
    [Fintype K] [Group H] [Fintype H] {M : CoxeterMatrix B} {M' : CoxeterMatrix K}
    (cs : CoxeterSystem M W) (small : CoxeterSystem M' H) (φ : H → W) (hφ : Function.Injective φ)
    (lift : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (B →₀ ℝ))
    (orderLift : ∀ A B, lift A ≤ lift B ↔ A ≤ B) (d : ℕ) (size : Fintype.card B = Fintype.card K + d)
    (rankLift : ∀ A, Module.finrank ℝ (lift A) = Module.finrank ℝ A + d)
    (interLift : ∀ D : Set H, P2L1F.interH cs (φ '' D) = lift (P2L1F.interH small D))
    (X : Submodule ℝ (B →₀ ℝ)) (Z' : Submodule ℝ (K →₀ ℝ))
    (pcLift : ∀ D : Set H, P2L1F.PC cs (φ '' D) X = lift (P2L1F.PC small D Z'))
    (C : Set H) (ν : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (hm : P2L1F.IsMobiusC cs (φ '' C) ν) :
    P2L1F.IsMobiusC small C (fun A B => ν (lift A) (lift B)) ∧
      (-1 : ℚ) ^ P2L1F.dimXC cs (φ '' C) X *
        P2L1F.chiC cs (φ '' C) ν (P2L1F.PC cs (φ '' C) X) (-(1 + P2L1F.coxNumC cs (φ '' C))) =
      (-1 : ℚ) ^ P2L1F.dimXC small C Z' *
        P2L1F.chiC small C (fun A B => ν (lift A) (lift B)) (P2L1F.PC small C Z') (-(1 + P2L1F.coxNumC small C)) := by
  classical
  let imageC (D : Set H) := φ '' D
  let μ (A B : Submodule ℝ (K →₀ ℝ)) := ν (lift A) (lift B)
  have liftInj : Function.Injective lift := fun _ _ he => le_antisymm ((orderLift _ _).mp he.le) ((orderLift _ _).mp he.ge)
  have flatLift (D : Set H) (F : Submodule ℝ (B →₀ ℝ)) : P2L1F.IsCFlat cs (imageC D) F ↔
      ∃ A, P2L1F.IsCFlat small D A ∧ lift A = F := by
    constructor
    · rintro ⟨S, hs, hf⟩
      let T := Finset.univ.filter (fun a : H => φ a ∈ S)
      have him : imageC (T : Set H) = (S : Set W) := by
        ext t
        refine ⟨fun ⟨a,ha,he⟩ => he ▸ (Finset.mem_filter.mp ha).2, fun ht => ?_⟩
        obtain ⟨a,_,rfl⟩ := hs t ht
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩, rfl⟩
      have hT (a) (ha : a ∈ T) : a ∈ D := by
        obtain ⟨b,hb,he⟩ := hs _ (Finset.mem_filter.mp ha).2
        exact hφ he ▸ hb
      exact ⟨P2L1F.interH small (T : Set H), ⟨T,hT,rfl⟩,
        (interLift (T : Set H)).symm.trans ((congrArg (P2L1F.interH cs) him).trans hf.symm)⟩
    · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
      refine ⟨T.image φ, ?_, ?_⟩
      · intro t ht
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
        exact ⟨a,hT a ha,rfl⟩
      · change lift (P2L1F.interH small (T : Set H)) = P2L1F.interH cs ((T.image φ : Finset _) : Set W)
        rw [Finset.coe_image]
        exact (interLift _).symm
  have rankComp (D : Set H) : P2L1F.rankC cs (imageC D) = P2L1F.rankC small D := by
    change Fintype.card B - Module.finrank ℝ (P2L1F.interH cs (imageC D)) =
      Fintype.card K - Module.finrank ℝ (P2L1F.interH small D)
    rw [interLift D, rankLift, size, Nat.add_sub_add_right]
  have numberComp (D : Set H) : P2L1F.coxNumC cs (imageC D) = P2L1F.coxNumC small D := by
    rw [P2L1F.coxNumC, P2L1F.coxNumC, rankComp, show (imageC D).ncard = D.ncard from Set.ncard_image_of_injective _ hφ]
  have dimComp (D : Set H) : P2L1F.dimXC cs (imageC D) X = P2L1F.dimXC small D Z' := by
    change P2L1F.rankC cs (imageC D) - (Fintype.card B - Module.finrank ℝ (P2L1F.PC cs (imageC D) X)) =
      P2L1F.rankC small D - (Fintype.card K - Module.finrank ℝ (P2L1F.PC small D Z'))
    rw [rankComp, pcLift D, rankLift, size, Nat.add_sub_add_right]
  have sumLift {R : Type} [AddCommMonoid R] (D : Set H) (P : Submodule ℝ (B →₀ ℝ) → Prop)
      (F : Submodule ℝ (B →₀ ℝ) → R) :
      (∑ᶠ (T : Submodule ℝ (B →₀ ℝ)) (_ : P2L1F.IsCFlat cs (imageC D) T ∧ P T), F T) =
      ∑ᶠ (A : Submodule ℝ (K →₀ ℝ)) (_ : P2L1F.IsCFlat small D A ∧ P (lift A)), F (lift A) := by as_aux_lemma =>
    have finite : {A | P2L1F.IsCFlat small D A ∧ P (lift A)}.Finite := by
      apply (Set.finite_range (fun t : Finset H => P2L1F.interH small (t : Set H))).subset
      rintro _ ⟨⟨t,_,rfl⟩,_⟩
      exact ⟨t,rfl⟩
    let T := finite.toFinset
    have memT (A) : P2L1F.IsCFlat small D A ∧ P (lift A) ↔ A ∈ T := finite.mem_toFinset.symm
    have memU (Z) : P2L1F.IsCFlat cs (imageC D) Z ∧ P Z ↔ Z ∈ T.image lift := by
      rw [flatLift]
      exact ⟨fun ⟨⟨A,hA,he⟩,hp⟩ => Finset.mem_image.mpr ⟨A,(memT A).mp ⟨hA,he.symm ▸ hp⟩,he⟩,
        fun h => by obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h; exact ⟨⟨A,((memT A).mpr hA).1,rfl⟩,((memT A).mpr hA).2⟩⟩
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {A} _ => memU A),
      finsum_cond_eq_sum_of_cond_iff _ (fun {A} _ => memT A), Finset.sum_image liftInj.injOn]
  have chiLift (D : Set H) (A : Submodule ℝ (K →₀ ℝ)) (t : ℚ) :
      P2L1F.chiC cs (imageC D) ν (lift A) t = P2L1F.chiC small D μ A t := by
    unfold P2L1F.chiC
    rw [sumLift D (fun T => T ≤ lift A)]
    have shift (T : Submodule ℝ (K →₀ ℝ)) :
        Module.finrank ℝ (lift T) - (Fintype.card B - P2L1F.rankC cs (imageC D)) =
          Module.finrank ℝ T - (Fintype.card K - P2L1F.rankC small D) := by
      rw [rankLift, rankComp, size]
      have bound : P2L1F.rankC small D ≤ Fintype.card K := Nat.sub_le _ _
      omega
    simp only [μ, orderLift, shift]
  constructor
  · have isF (A) (hA : P2L1F.IsCFlat small C A) := (flatLift C (lift A)).mpr ⟨A,hA,rfl⟩
    refine ⟨fun A hA => hm.1 _ (isF A hA), ?_⟩
    intro A B ha hb hle hne
    have he := hm.2 _ _ (isF A ha) (isF B hb) ((orderLift _ _).mpr hle) (liftInj.ne hne)
    rw [sumLift C (fun T => lift B ≤ T ∧ T ≤ lift A)] at he
    simpa only [orderLift] using he
  · change (-1 : ℚ) ^ P2L1F.dimXC cs (imageC C) X * _ = _
    rw [dimComp, pcLift, numberComp, chiLift]

set_option quotPrecheck false in
local notation "rootCountAt(" cs "," χ "," X ")" =>
  ({r | r ∈ F16.gammaC χ ∧ P2L2.SameType cs X
    ((Submodule.span ℝ (r : Set _)).comap (HXPRINTBR.sg cs (PRINTBR.coxC χ) - LinearMap.id))}.ncard : ℚ)

set_option quotPrecheck false in
local notation "weightAt(" cs "," ν "," X ")" =>
  (∏ᶠ (D : Set _) (_ : P2L1F.IsComp cs ⊥ D), (-1 : ℚ) ^ P2L1F.dimXC cs D X *
    P2L1F.chiC cs D (ν D) (P2L1F.PC cs D X) (-(1 + P2L1F.coxNumC cs D)))

set_option quotPrecheck false in
local notation "wordEvalAt(" cs "," χ "," μ "," X ")" =>
  ((P2L3.Fall cs χ X 1 : ℚ) * (P2T1.cardN cs X : ℚ) =
    ((-1 : ℚ) ^ Module.finrank ℝ X * (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℚ)) * (P2T1.cardWX cs X : ℚ))

set_option quotPrecheck false in
local notation "endCountAt(" cs "," χ "," X ")" =>
  (∑ j : Fin (P2L2.word χ 1).length,
    if ((P2L2.word χ 1).get j).1 = 0 ∨ ((P2L2.word χ 1).get j).1 = P2L2.hC χ + 1 then
      ({f : Finset (Fin (P2L2.word χ 1).length) | (P2L2.IsFace χ 1 f ∧ P2L2.SameType cs X
        (PRINTBR.fixSp cs ((P2L2.prodL χ 1 f)⁻¹ * PRINTBR.coxC χ))) ∧ j ∈ f} : Set _).ncard else 0)

set_option quotPrecheck false in
local notation "linesWeightAt(" cs "," ν "," X ")" =>
  (∑ᶠ (L : Submodule ℝ _) (_ : P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X),
    ∏ᶠ (C : Set _) (_ : P2L1F.IsComp cs L C), (-1 : ℚ) ^ P2L1F.dimXC cs C X *
      P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (-(1 + P2L1F.coxNumC cs C)))

private theorem parabolic_endpoint_count
    {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (hν : ∀ Y C, P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C))
    (X : Submodule ℝ (B →₀ ℝ)) (hX : P2T1.IsFlat cs X)
    (evaluation : ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
        {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
        (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
        (∀ D, P2L1F.IsComp cs ⊥ D → P2L1F.IsMobiusC cs D (ν D)) →
        ∀ Z, P2T1.IsFlat cs Z → Module.finrank ℝ Z < Module.finrank ℝ X →
          (P2T1.cardN cs Z : ℚ) * rootCountAt(cs,χ,Z) = (P2T1.cardWX cs Z : ℚ) * weightAt(cs,ν,Z)) :
      (P2T1.cardN cs X : ℚ) * (endCountAt(cs,χ,X) : ℚ) =
        2 * (P2T1.cardWX cs X : ℚ) * linesWeightAt(cs,ν,X) := by
    classical
    let σ : W → Module.End ℝ (B →₀ ℝ) := HXPRINTBR.sg cs
    obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
    let q (i : B) := F8.CoxeterMatrix.geometricForm M (F8.simpleRoot i)
    have dual (i j : B) : q i (ω j) = if i = j then 1 else 0 := hω j i
    have dom (i : B) : ω i ∈ F8.closedChamber M := fun j => by
      change 0 ≤ q j (ω i)
      rw [dual]
      split <;> norm_num
    have wnz (i : B) : ω i ≠ 0 := by
      intro e
      have a := dual i i
      simp [e] at a
    have inj (w : W) : Function.Injective (σ w) :=
      (show Function.LeftInverse (σ w⁻¹) (σ w) from HXPRINTBR.sg_inv_sg cs w).injective
    let orb (i : B) := (Finset.univ : Finset W).image (fun w => σ w (ω i))
    have omem (i : B) (y : B →₀ ℝ) : y ∈ orb i ↔ ∃ w : W, σ w (ω i) = y := by
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    have onz {i : B} {y : B →₀ ℝ} (hy : y ∈ orb i) : y ≠ 0 := by
      obtain ⟨w, rfl⟩ := (omem _ _).mp hy
      exact fun e => wnz i (inj w (e.trans (map_zero (σ w)).symm))
    have positive_rep {L : Submodule ℝ (B →₀ ℝ)} (hl : P2T1.IsFlat cs L)
        (hd : Module.finrank ℝ L = 1) {v : B →₀ ℝ} (hv : v ∈ L) (hnz : v ≠ 0) :
        ∃ (i : B) (y : B →₀ ℝ) (a : ℝ), y ∈ orb i ∧ y ∈ L ∧ 0 < a ∧ a • y = v := by
      obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber cs v
      let x := σ w v
      change x ∈ F8.closedChamber M at hw
      have hx : x ≠ 0 := fun e => hnz (inj w (e.trans (map_zero (σ w)).symm))
      obtain ⟨i, hi⟩ : ∃ i : B, q i x ≠ 0 := by
        by_contra! h
        exact hx (F8.CH.eq_zero_of_form_simpleRoot_eq_zero (F8.geometricForm_pos cs) h)
      have hj : F8.parabolic cs (F8.wallIndices M x) ≤ F8.parabolic cs ({i} : Set B)ᶜ := by
        apply Subgroup.closure_mono (Set.image_mono _)
        intro j hj
        change j ≠ i
        rintro rfl
        exact hi hj
      let y := σ w⁻¹ (ω i)
      have hyo : y ∈ orb i := (omem _ _).mpr ⟨_, rfl⟩
      have hy : y ∈ L := by
        obtain ⟨T, _, he⟩ := hl
        rw [he]
        simp only [Submodule.mem_iInf]
        intro s hs
        have hsL : L ≤ PRINTBR.fixSp cs s := he ▸ iInf_le_of_le s (iInf_le _ hs)
        have hsv := HXPRINTBR.mem_fix.mp (hsL hv)
        have hfix : HXPRINTBR.sg cs (w * s * w⁻¹) x = x := by
          simp only [x, σ, HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, hsv]
        have hwj := hj ((F8.fix_iff_mem_parabolic cs hw _).mp hfix)
        have hiw := (F8.fixer_fundamentalWeights cs hω {i} _).mpr hwj i rfl
        apply HXPRINTBR.mem_fix.mpr
        apply inj w
        change HXPRINTBR.sg cs w (HXPRINTBR.sg cs s (HXPRINTBR.sg cs w⁻¹ (ω i))) =
          HXPRINTBR.sg cs w (HXPRINTBR.sg cs w⁻¹ (ω i))
        rw [HXPRINTBR.sg_sg_inv]
        simpa only [HXPRINTBR.sg_mul] using (show HXPRINTBR.sg cs (w * s * w⁻¹) (ω i) = ω i from hiw)
      have span := eq_span_singleton_of_mem_of_finrank_eq_one hd hy (onz hyo)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (span ▸ hv)
      have hax : a • ω i = x := by
        simpa only [map_smul, y, σ, HXPRINTBR.sg_sg_inv] using congrArg (σ w) ha
      have hqa : q i x = a := by rw [← hax, map_smul, dual]; simp
      refine ⟨i, y, a, hyo, hy, ?_, ha⟩
      rw [← hqa]
      exact lt_of_le_of_ne (hw i) (Ne.symm hi)
    have same_ray {i j : B} {p y : B →₀ ℝ} (hp : p ∈ orb i) (hy : y ∈ orb j)
        {a : ℝ} (ha : 0 < a) (e : p = a • y) : i = j ∧ p = y := by
      obtain ⟨u, hu⟩ := (omem _ _).mp hp
      obtain ⟨w, hw⟩ := (omem _ _).mp hy
      have hrep : HXPRINTBR.sg cs (w⁻¹ * u) (ω i) = a • ω j := by
        rw [HXPRINTBR.sg_mul]
        change σ w⁻¹ (σ u (ω i)) = _
        rw [hu, e, ← hw, map_smul]
        exact congrArg _ (HXPRINTBR.sg_inv_sg cs w (ω j))
      have hdom : HXPRINTBR.sg cs (w⁻¹ * u) (ω i) ∈ F8.closedChamber M := by
        rw [hrep]
        intro k
        change 0 ≤ q k (a • ω j)
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg ha.le (dom j k)
      have he : a • ω j = ω i := hrep.symm.trans (F8.eq_of_mem_closedChamber cs (dom i) hdom)
      have hq := congrArg (q i) he
      simp only [map_smul, dual, smul_eq_mul] at hq
      have hij : i = j := by by_contra hn; simp [hn] at hq
      refine ⟨hij, ?_⟩
      have ha1 : a = 1 := by simpa [hij] using hq
      simpa [ha1] using e
    -- Each of the two half-lines contains a unique translate of a fundamental weight.
    have two_rays {L : Submodule ℝ (B →₀ ℝ)} (hl : P2T1.IsFlat cs L) (hd : Module.finrank ℝ L = 1) :
        (∑ i : B, ((orb i).filter (fun v => v ∈ L)).card) = 2 := by as_aux_lemma =>
      have hnb : L ≠ ⊥ := fun e => by rw [e, finrank_bot] at hd; omega
      obtain ⟨v, hv, hnz⟩ := L.ne_bot_iff.mp hnb
      obtain ⟨i, p, a, hpo, hp, ha, he⟩ := positive_rep hl hd hv hnz
      obtain ⟨j, m, b, hmo, hm, hb, hf⟩ := positive_rep hl hd (L.neg_mem hv) (neg_ne_zero.mpr hnz)
      have hpm : p ≠ m := by
        rintro rfl
        have hz : (a + b) • p = 0 := by rw [add_smul, he, hf, add_neg_cancel]
        exact (smul_ne_zero (ne_of_gt (add_pos ha hb)) (onz hpo)) hz
      have span := eq_span_singleton_of_mem_of_finrank_eq_one hd hv hnz
      have classify {k : B} {y : B →₀ ℝ} (hy : y ∈ orb k) (hL : y ∈ L) :
          k = i ∧ y = p ∨ k = j ∧ y = m := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (span ▸ hL)
        have hcz : c ≠ 0 := fun e => onz hy (by simpa [e] using hc.symm)
        rcases lt_or_gt_of_ne hcz with hn | ht
        · apply Or.inr (same_ray hy hmo (mul_pos (neg_pos.mpr hn) hb) _)
          rw [mul_smul, hf, neg_smul, smul_neg, neg_neg, hc]
        · apply Or.inl (same_ray hy hpo (mul_pos ht ha) _)
          rw [mul_smul, he, hc]
      have count (k : B) : ((orb k).filter (fun v => v ∈ L)).card =
          (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        have sets : (orb k).filter (fun v => v ∈ L) =
            (if k = i then {p} else ∅) ∪ (if k = j then {m} else ∅) := by
          ext y
          simp only [Finset.mem_filter]
          constructor
          · intro h
            rcases classify h.1 h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · intro h
            rcases Finset.mem_union.mp h with h | h
            · split_ifs at h with hi
              · rw [Finset.mem_singleton.mp h, hi]
                exact ⟨hpo, hp⟩
              · exact (Finset.notMem_empty _ h).elim
            · split_ifs at h with hj
              · rw [Finset.mem_singleton.mp h, hj]
                exact ⟨hmo, hm⟩
              · exact (Finset.notMem_empty _ h).elim
        rw [sets]
        split_ifs <;> simp [hpm]
      simp_rw [count, Finset.sum_add_distrib]
      simp
    let word := P2L2.word χ 1
    let block (i : B) : ℕ := if χ.colour i then 0 else P2L2.hC χ + 1
    let letter (i : B) := (block i, cs.simple i)
    let endpoint (j : Fin word.length) := (word.get j).1 = 0 ∨ (word.get j).1 = P2L2.hC χ + 1
    let degree (j : Fin word.length) := ({f : Finset (Fin word.length) |
      (P2L2.IsFace χ 1 f ∧ P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ 1 f)⁻¹ * PRINTBR.coxC χ))) ∧
      j ∈ f} : Set _).ncard
    have firstBlock (s : W) : s ∈ P2L2.blk χ 0 ↔ ∃ i, χ.colour i = true ∧ cs.simple i = s := by
      simp [P2L2.blk]
    have lastBlock (s : W) : s ∈ P2L2.blk χ (P2L2.hC χ + 1) ↔ ∃ i, χ.colour i = false ∧ cs.simple i = s := by
      rw [HXP2C2AAux.blk_period cs χ hirr 1]
      simp [P2L2.blk]
    have hletter (i : B) : letter i ∈ word := by
      apply (HXP2C2AAux.mem_word_iff cs χ 1 _).mpr
      cases hi : χ.colour i with
      | true =>
        simp only [letter, block, hi, ite_true, one_mul]
        exact ⟨by omega, (firstBlock _).mpr ⟨i, hi, rfl⟩⟩
      | false =>
        simp only [letter, block, hi, Bool.false_eq_true, ite_false, one_mul]
        exact ⟨by omega, (lastBlock _).mpr ⟨i, hi, rfl⟩⟩
    choose pos hpos using fun i => List.mem_iff_get.mp (hletter i)
    have pinj : Function.Injective pos := by
      intro i j e
      apply F16.Glue.simple_injective cs
      exact congrArg Prod.snd ((hpos i).symm.trans ((congrArg word.get e).trans (hpos j)))
    have pend (i : B) : endpoint (pos i) := by
      change (word.get _).1 = _ ∨ (word.get _).1 = _
      rw [hpos]
      cases hi : χ.colour i <;> simp [letter, block, hi]
    have endpoints : (Finset.univ.filter endpoint) = Finset.univ.image pos := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun h => ?_, fun ⟨i, e⟩ => e ▸ pend i⟩
      have hw := ((HXP2C2AAux.mem_word_iff cs χ 1 (word.get j)).mp (List.get_mem _ _)).2
      rcases h with hj | hj
      · rw [hj] at hw
        obtain ⟨i, hi, he⟩ := (firstBlock _).mp hw
        refine ⟨i, (List.nodup_iff_injective_get.mp (HXP2C2AAux.word_nodup cs χ 1)) ?_⟩
        rw [hpos]
        exact Prod.ext (by simpa [letter, block, hi] using hj.symm) he
      · rw [hj] at hw
        obtain ⟨i, hi, he⟩ := (lastBlock _).mp hw
        refine ⟨i, (List.nodup_iff_injective_get.mp (HXP2C2AAux.word_nodup cs χ 1)) ?_⟩
        rw [hpos]
        exact Prod.ext (by simpa [letter, block, hi] using hj.symm) he
    have endSum : (∑ j : Fin word.length, if endpoint j then (degree j : ℚ) else 0) = ∑ i : B, (degree (pos i) : ℚ) := by
      rw [← Finset.sum_filter, endpoints, Finset.sum_image (fun _ _ _ _ h => pinj h)]
    let weight (L : Submodule ℝ (B →₀ ℝ)) :=
      ∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs L C), (-1 : ℚ) ^ P2L1F.dimXC cs C X *
        P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (-(1 + P2L1F.coxNumC cs C))
    have hfin : {L | P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X}.Finite :=
      (HXP2C2AAux.finite_flats cs).subset fun _ h => h.1
    let S := hfin.toFinset
    have memS (L : Submodule ℝ (B →₀ ℝ)) : (P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X) ↔ L ∈ S :=
      (hfin.mem_toFinset).symm
    suffices hLink : ∀ i : B,
        (P2T1.cardN cs X : ℚ) * (degree (pos i) : ℚ) =
          (P2T1.cardWX cs X : ℚ) * ∑ L ∈ S, (((orb i).filter (fun v => v ∈ L)).card : ℚ) * weight L by as_aux_lemma =>
      change (P2T1.cardN cs X : ℚ) * (∑ j, if endpoint j then (degree j : ℚ) else 0) =
        2 * (P2T1.cardWX cs X : ℚ) * ∑ᶠ (L) (_ : P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X), weight L
      rw [endSum, Finset.mul_sum, finsum_cond_eq_sum_of_cond_iff _ (fun {L} _ => memS L)]
      simp_rw [hLink]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have each (L) (hL : L ∈ S) : (∑ i : B, (((orb i).filter (fun v => v ∈ L)).card : ℚ) * weight L) =
          2 * weight L := by
        rw [← Finset.sum_mul]
        have hr := two_rays ((memS L).mpr hL).1 ((memS L).mpr hL).2.1
        have hq : (∑ i : B, (((orb i).filter (fun v => v ∈ L)).card : ℚ)) = 2 := by exact_mod_cast hr
        rw [hq]
      rw [Finset.sum_congr rfl each, ← Finset.mul_sum]
      ring
    let g := PRINTBR.coxC χ
    let gi (i : B) := if χ.colour i then cs.simple i * g else g * cs.simple i
    let par (i : B) := F8.parabolic cs ({i} : Set B)ᶜ
    let prod (f : Finset (Fin word.length)) := P2L2.prodL χ 1 f
    let part (f : Finset (Fin word.length)) (n : ℕ) := (P2L2.blk χ n).filter
      (fun t => decide ((n, t) ∈ f.image word.get))
    have prodParts (f : Finset (Fin word.length)) : prod f =
        ((List.range (P2L2.hC χ + 2)).map (fun n => (part f n).prod)).prod := by
      simpa only [one_mul] using HXP2C2AAux.prodL_eq_blockProd cs χ 1 f
    have insertProd (i : B) (f : Finset (Fin word.length)) (hn : pos i ∉ f) :
        prod (insert (pos i) f) = if χ.colour i then cs.simple i * prod f else prod f * cs.simple i := by
      let b := block i
      let s := cs.simple i
      let f' := insert (pos i) f
      have hi : word.get (pos i) = (b, s) := hpos i
      have hs : s ∈ P2L2.blk χ b := ((HXP2C2AAux.mem_word_iff cs χ 1 _).mp (hletter i)).2
      have pick (n : ℕ) (t : W) : (n,t) ∈ f'.image word.get ↔ (n = b ∧ t = s) ∨ (n,t) ∈ f.image word.get := by
        simp only [f', Finset.image_insert, Finset.mem_insert, hi, Prod.mk.injEq]
      have other (n : ℕ) (hne : n ≠ b) : part f' n = part f n := by
        apply List.filter_congr
        intro t _
        exact Bool.decide_congr (by simp only [pick, hne, false_and, false_or])
      have hp : (part f' b).Perm (s :: part f b) := by
        apply (List.perm_ext_iff_of_nodup ((HXP2C2AAux.blk_nodup cs χ b).filter _)
          (List.nodup_cons.mpr ⟨?_, (HXP2C2AAux.blk_nodup cs χ b).filter _⟩)).mpr
        · intro t
          simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, pick, true_and]
          constructor
          · rintro ⟨h, rfl | h'⟩
            exacts [Or.inl rfl, Or.inr ⟨h, h'⟩]
          · rintro (rfl | ⟨h, h'⟩)
            exacts [⟨hs, Or.inl rfl⟩, ⟨h, Or.inr h'⟩]
        · intro h
          apply hn
          apply (HXP2C2AAux.mem_lettersOf cs χ 1 f (pos i)).mp
          rw [hi]
          exact of_decide_eq_true (List.mem_filter.mp h).2
      have comms := List.pairwise_of_forall_mem_list (l := part f' b) (fun _ ht _ hu =>
        HXP2C2AAux.commute_of_mem_blk cs χ b (List.mem_filter.mp ht).1 (List.mem_filter.mp hu).1)
      have left : (part f' b).prod = s * (part f b).prod := hp.prod_eq' comms
      have right : (part f' b).prod = (part f b).prod * s := by
        have perm := hp.trans (List.perm_append_singleton s (part f b)).symm
        simpa using perm.prod_eq' comms
      rw [prodParts, prodParts]
      change ((List.range (P2L2.hC χ + 2)).map (fun n => (part f' n).prod)).prod = _
      cases hi' : χ.colour i with
      | true =>
        have hb : b = 0 := by simp [b, block, hi']
        simp only [ite_true]
        rw [show P2L2.hC χ + 2 = 1 + (P2L2.hC χ + 1) by omega, List.range_add]
        simp only [List.map_append, List.prod_append, List.map_map, List.range_one, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have tailEq : ∀ t : ℕ, (part f' (1 + t)).prod = (part f (1 + t)).prod :=
          fun t => congrArg List.prod (other _ (by omega))
        simpa only [Function.comp_def, ← hb, left, mul_assoc] using
          congrArg (fun z => s * ((part f b).prod * z))
            (congrArg List.prod (List.map_congr_left (l := List.range (P2L2.hC χ + 1)) (fun n _ => tailEq n)))
      | false =>
        have hb : b = P2L2.hC χ + 1 := by simp [b, block, hi']
        rw [show P2L2.hC χ + 2 = (P2L2.hC χ + 1) + 1 by rfl, List.range_succ]
        simp only [Bool.false_eq_true, ite_false, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton]
        have prefixEq : ((List.range (P2L2.hC χ + 1)).map (fun n => (part f' n).prod)).prod =
            ((List.range (P2L2.hC χ + 1)).map (fun n => (part f n).prod)).prod := by
          apply congrArg List.prod (List.map_congr_left _)
          intro n hn
          exact congrArg List.prod (other n (by rw [hb]; exact Nat.ne_of_lt (List.mem_range.mp hn)))
        rw [← hb] at prefixEq ⊢
        rw [prefixEq, right, mul_assoc]
    have gLen : PRINTBR.reflLen cs g = Fintype.card B := F48.Ncc.reflLength_cox cs χ
    have giLen (i : B) : PRINTBR.reflLen cs (gi i) + 1 = Fintype.card B := by
      have h : PRINTBR.reflLen cs (cs.simple i * g) + 1 = Fintype.card B :=
        F48.Ncc.reflLength_reflection_mul_cox cs χ (cs.isReflection_simple i)
      cases hcol : χ.colour i with
      | true => simpa [gi, hcol] using h
      | false =>
        have e : g * cs.simple i = (cs.simple i)⁻¹ * (cs.simple i * g) * ((cs.simple i)⁻¹)⁻¹ := by group
        simpa only [gi, hcol, Bool.false_eq_true, ite_false, e, HXPRINTBR.reflLen_conj] using h
    let nodes (i : B) := (Finset.univ : Finset B).erase i
    let system (i : B) := F13.Para.paraSystem cs (nodes i : Set B)
    let χ₀ : F13.Bicolouring cs := ⟨χ.colour, χ.comm⟩
    let restricted (i : B) := F13.CC.restrictBic cs χ₀ (nodes i : Set B) (system i)
      (F13.Para.paraSystem_simple cs _)
    let colouring (i : B) : F16.Bicolouring (system i) := ⟨(restricted i).colour, (restricted i).comm⟩
    let parCox (i : B) : W := (PRINTBR.coxC (colouring i) : F13.parabolic cs (nodes i : Set B))
    have parCox_eq (i : B) : parCox i = gi i := by
      let cl (b : Bool) := (Finset.univ : Finset B).filter (fun j => χ.colour j = b)
      have comm (b : Bool) : (↑(cl b) : Set B).Pairwise (fun x y => Commute (cs.simple x) (cs.simple y)) :=
        fun j hj k hk _ => χ.comm j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
      have cp (b : Bool) : (((colouring i).prod b : F13.parabolic cs (nodes i : Set B)) : W) = χ₀.prodOn (nodes i) b :=
        F13.CC.restrictBic_prod cs χ₀ (nodes i) (system i) (F13.Para.paraSystem_simple cs _) b
      have both : parCox i = χ₀.prodOn (nodes i) true * χ₀.prodOn (nodes i) false :=
        congrArg₂ (· * ·) (cp true) (cp false)
      have sub (b : Bool) : χ₀.prodOn (nodes i) b =
          ((cl b).erase i).noncommProd cs.simple ((comm b).mono (fun _ h => Finset.mem_of_mem_erase h)) := by
        apply Finset.noncommProd_congr _ (fun _ _ => rfl)
        ext j
        simp [nodes, cl, χ₀, and_comm]
      have kept (b : Bool) (hi : χ.colour i ≠ b) : χ₀.prodOn (nodes i) b = χ.prod b := by
        rw [sub]
        have hn : i ∉ cl b := fun h => hi (Finset.mem_filter.mp h).2
        exact Finset.noncommProd_congr (Finset.erase_eq_of_notMem hn)
          (fun _ _ => rfl) _
      have omitted (b : Bool) (hi : χ.colour i = b) : cs.simple i * χ₀.prodOn (nodes i) b = χ.prod b ∧
          χ₀.prodOn (nodes i) b * cs.simple i = χ.prod b := by
        rw [sub]
        have hm : i ∈ cl b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        exact ⟨(cl b).mul_noncommProd_erase hm cs.simple (comm b), (cl b).noncommProd_erase_mul hm cs.simple (comm b)⟩
      rw [both]
      cases hi : χ.colour i with
      | true =>
        have e := (omitted true hi).1
        simp only [gi, hi, ↓reduceIte, g, PRINTBR.coxC, kept false (by simp [hi]), ← e, ← mul_assoc,
          cs.simple_mul_simple_self, one_mul]
      | false =>
        have e := (omitted false hi).2
        simp only [gi, hi, Bool.false_eq_true, ite_false, g, PRINTBR.coxC, kept true (by simp [hi]), ← e, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
    have giIn (i : B) : gi i ∈ par i := by
      rw [← parCox_eq]
      have H : (nodes i : Set B) = ({i} : Set B)ᶜ := by ext j; simp [nodes]
      have h : parCox i ∈ F13.parabolic cs (nodes i : Set B) := (PRINTBR.coxC (colouring i)).property
      change parCox i ∈ F13.parabolic cs ({i} : Set B)ᶜ
      rwa [H] at h
    have fixedInter (a b : W) (hab : PRINTBR.reflLen cs (a * b) = PRINTBR.reflLen cs a + PRINTBR.reflLen cs b) :
        PRINTBR.fixSp cs (a * b) = PRINTBR.fixSp cs a ⊓ PRINTBR.fixSp cs b := by
      symm
      apply Submodule.eq_of_le_of_finrank_le
      · intro x hx
        apply HXPRINTBR.mem_fix.mpr
        rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp hx.2, HXPRINTBR.mem_fix.mp hx.1]
      · have car (w : W) : PRINTBR.reflLen cs w + Module.finrank ℝ (PRINTBR.fixSp cs w) = Fintype.card B :=
          F9.carter_reflLength_add_finrank_ker cs w
        have dims := Submodule.finrank_sup_add_finrank_inf_eq (PRINTBR.fixSp cs a) (PRINTBR.fixSp cs b)
        have bound : Module.finrank ℝ (PRINTBR.fixSp cs a ⊔ PRINTBR.fixSp cs b : Submodule ℝ (B →₀ ℝ)) ≤ Fintype.card B := by
          simpa only [Module.finrank_finsupp_self] using Submodule.finrank_le (PRINTBR.fixSp cs a ⊔ PRINTBR.fixSp cs b)
        have := car (a*b)
        have := car a
        have := car b
        omega
    have fixesLetters : ∀ (ts : List W), (∀ t ∈ ts, cs.IsReflection t) → PRINTBR.reflLen cs ts.prod = ts.length →
        ∀ t ∈ ts, PRINTBR.fixSp cs ts.prod ≤ PRINTBR.fixSp cs t := by
      intro ts
      induction ts with
      | nil => simp
      | cons s ts ih =>
        intro ht hlen
        have hts : ∀ t ∈ ts, cs.IsReflection t := fun t h => ht t (List.mem_cons_of_mem _ h)
        have hs : PRINTBR.reflLen cs s = 1 := F48.RlApi.reflLength_of_isReflection cs (ht _ List.mem_cons_self)
        have hlu : PRINTBR.reflLen cs ts.prod ≤ ts.length := F48.RlApi.reflLength_le_length cs ts hts
        have hsum : PRINTBR.reflLen cs (s * ts.prod) ≤ PRINTBR.reflLen cs s + PRINTBR.reflLen cs ts.prod :=
          F48.RlApi.reflLength_mul_le cs _ _
        simp only [List.length_cons, List.prod_cons] at hlen ⊢
        rw [fixedInter _ _ (by omega)]
        intro t ht'
        rcases List.mem_cons.mp ht' with rfl | h
        · exact inf_le_left
        · exact inf_le_right.trans (ih hts (by omega) t h)
    have support (i : B) (f : Finset (Fin word.length))
        (hlen : PRINTBR.reflLen cs (prod f) = f.card) (hle : PRINTBR.absOrd cs (prod f) (gi i)) :
        ∀ j ∈ f, (word.get j).2 ∈ par i := by
      let idx := (List.finRange word.length).filter (fun j => decide (j ∈ f))
      let ts := idx.map (fun j => (word.get j).2)
      have hn : idx.toFinset = f := by ext j; simp [idx]
      have hcard : idx.length = f.card := by
        rw [← hn, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      have ht : ∀ t ∈ ts, cs.IsReflection t := by
        intro t h
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
        exact HXP2C2AAux.blk_isReflection cs χ _ _ (((HXP2C2AAux.mem_word_iff cs χ 1 _).mp (List.get_mem word j)).2)
      have hprod : ts.prod = prod f := rfl
      have hlength : PRINTBR.reflLen cs ts.prod = ts.length := by rw [hprod, hlen, ← hcard]; exact (List.length_map _).symm
      have hfull : PRINTBR.fixSp cs (gi i) = PRINTBR.fixSp cs (prod f) ⊓ PRINTBR.fixSp cs ((prod f)⁻¹ * gi i) := by
        have hle' : PRINTBR.reflLen cs (prod f) + PRINTBR.reflLen cs ((prod f)⁻¹ * gi i) = PRINTBR.reflLen cs (gi i) := hle
        simpa only [mul_inv_cancel_left] using fixedInter (prod f) ((prod f)⁻¹ * gi i) (by simpa only [mul_inv_cancel_left] using hle'.symm)
      have hw : ω i ∈ PRINTBR.fixSp cs (gi i) :=
        HXPRINTBR.mem_fix.mpr ((F8.fixer_fundamentalWeights cs hω {i} _).mpr (giIn i) i rfl)
      have hwf : ω i ∈ PRINTBR.fixSp cs ts.prod := hprod ▸ (show ω i ∈ PRINTBR.fixSp cs (prod f) from (hfull ▸ hw).1)
      intro j hj
      have hj' : (word.get j).2 ∈ ts := List.mem_map.mpr ⟨j, by simpa [idx] using hj, rfl⟩
      apply (F8.fixer_fundamentalWeights cs hω {i} _).mp
      rintro k rfl
      exact HXPRINTBR.mem_fix.mp (fixesLetters ts ht hlength _ hj' hwf)
    let smaller (i : B) := {f : Finset (Fin word.length) | pos i ∉ f ∧
        (∀ j ∈ f, (word.get j).2 ∈ par i) ∧
        PRINTBR.reflLen cs (prod f) = f.card ∧ PRINTBR.absOrd cs (prod f) (gi i) ∧
        P2L2.SameType cs X (PRINTBR.fixSp cs ((prod f)⁻¹ * gi i))}
    have endpointData (i : B) (f : Finset (Fin word.length)) (hn : pos i ∉ f) :
        (P2L2.IsFace χ 1 (insert (pos i) f) ↔
          PRINTBR.reflLen cs (prod f) = f.card ∧ PRINTBR.absOrd cs (prod f) (gi i)) ∧
        (P2L2.SameType cs X (PRINTBR.fixSp cs ((prod (insert (pos i) f))⁻¹ * g)) ↔
          P2L2.SameType cs X (PRINTBR.fixSp cs ((prod f)⁻¹ * gi i))) := by as_aux_lemma =>
        let y := (prod f)⁻¹ * gi i
        have conj : ∃ u : W, (prod (insert (pos i) f))⁻¹ * g = u * y * u⁻¹ := by
          rw [insertProd i f hn]
          cases hc : χ.colour i with
          | true =>
            refine ⟨1, ?_⟩
            simp [y, gi, hc, cs.inv_simple, mul_assoc]
          | false =>
            refine ⟨cs.simple i, ?_⟩
            simp [y, gi, hc, cs.inv_simple, mul_assoc]
        obtain ⟨u, hu⟩ := conj
        have htype : P2L2.SameType cs X (PRINTBR.fixSp cs ((prod (insert (pos i) f))⁻¹ * g)) ↔
            P2L2.SameType cs X (PRINTBR.fixSp cs y) := by
          rw [hu]
          constructor
          · intro h
            simpa only [inv_inv, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] using
              HXP2C2AAux.sameType_fix_conj cs (u*y*u⁻¹) u⁻¹ h
          · exact HXP2C2AAux.sameType_fix_conj cs y u
        have hface : P2L2.IsFace χ 1 (insert (pos i) f) ↔
            PRINTBR.reflLen cs (prod f) = f.card ∧ PRINTBR.absOrd cs (prod f) (gi i) := by
          rw [HXP2C2AAux.isFace_iff_complement_length, Finset.card_insert_of_notMem hn]
          change f.card + 1 + PRINTBR.reflLen cs ((prod (insert (pos i) f))⁻¹ * g) = PRINTBR.reflLen cs g ↔
            PRINTBR.reflLen cs (prod f) = f.card ∧ PRINTBR.reflLen cs (prod f) + PRINTBR.reflLen cs y = PRINTBR.reflLen cs (gi i)
          rw [hu, HXPRINTBR.reflLen_conj, gLen]
          have hg := giLen i
          have hp : PRINTBR.reflLen cs (prod f) ≤ f.card := HXP2C2AAux.prodL_length_le cs χ 1 f
          have hl : PRINTBR.reflLen cs (gi i) ≤ PRINTBR.reflLen cs (prod f) + PRINTBR.reflLen cs y := by
            have hsub : PRINTBR.reflLen cs (prod f * y) ≤ PRINTBR.reflLen cs (prod f) + PRINTBR.reflLen cs y :=
              F48.RlApi.reflLength_mul_le cs _ _
            simpa only [y, mul_inv_cancel_left] using hsub
          omega
        exact ⟨hface, htype⟩
    -- Insertion of the omitted simple label and erasure of that label are inverse on these typed faces.
    have deletion (i : B) : degree (pos i) = (smaller i).ncard := by as_aux_lemma =>
      have criterion (f : Finset (Fin word.length)) (hn : pos i ∉ f) :
          (P2L2.IsFace χ 1 (insert (pos i) f) ∧ P2L2.SameType cs X (PRINTBR.fixSp cs ((prod (insert (pos i) f))⁻¹ * g))) ↔
            f ∈ smaller i := by
        rw [(endpointData i f hn).1, (endpointData i f hn).2]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨hn, support i f a b, a, b, c⟩, fun h => ⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩⟩
      symm
      apply Set.ncard_congr (fun f _ => insert (pos i) f)
      · intro f hf
        exact ⟨(criterion f hf.1).mpr hf, Finset.mem_insert_self _ _⟩
      · intro f f' hf hf' e
        simpa only [Finset.erase_insert hf.1, Finset.erase_insert hf'.1] using congrArg (fun s : Finset _ => s.erase (pos i)) e
      · rintro s ⟨hs, hmem⟩
        have he : insert (pos i) (s.erase (pos i)) = s := Finset.insert_erase hmem
        exact ⟨_, (criterion _ (Finset.notMem_erase _ _)).mp (by rw [he]; exact hs), he⟩
    simp_rw [deletion]
    intro i
    let act (w : W) (Z : Submodule ℝ (B →₀ ℝ)) := Z.map (σ w)
    have actMul (a b : W) (Z) : act (a*b) Z = act a (act b Z) := by
      change Z.map _ = (Z.map _).map _
      rw [← Submodule.map_comp]
      exact congrArg (fun T : Module.End ℝ (B →₀ ℝ) => Z.map T) (LinearMap.ext (HXPRINTBR.sg_mul cs a b))
    have actInv (a : W) (Z) : act a⁻¹ (act a Z) = Z := by
      rw [← actMul, inv_mul_cancel]
      change Z.map (σ 1) = Z
      rw [show σ 1 = LinearMap.id from LinearMap.ext (HXPRINTBR.sg_one cs), Submodule.map_id]
    let fs := (smaller i).toFinset
    let V := (orb i).filter (fun v => v ∈ X)
    let Y (f : Finset (Fin word.length)) := PRINTBR.fixSp cs ((prod f)⁻¹ * gi i)
    let T (f : Finset (Fin word.length)) := Finset.univ.filter (fun w => act w (Y f) = X)
    let fiber (f : Finset (Fin word.length)) (v : B →₀ ℝ) := (T f).filter (fun w => σ w (ω i) = v)
    let stab (v : B →₀ ℝ) := Finset.univ.filter (fun w => act w X = X ∧ σ w v = v)
    let faces (v : B →₀ ℝ) := fs.filter (fun f => (fiber f v).Nonempty)
    let line (v : B →₀ ℝ) := Submodule.span ℝ {v}
    have fixedFlat (w : W) : P2T1.IsFlat cs (PRINTBR.fixSp cs w) := by
      obtain ⟨ts, hn, ht, hp⟩ := F48.RlApi.exists_list_reflLength cs w
      refine ⟨ts.toFinset, fun t h => ht t (List.mem_toFinset.mp h), le_antisymm ?_ ?_⟩
      · apply le_iInf
        intro t
        apply le_iInf
        intro h
        rw [← hp]
        exact fixesLetters ts ht (by rw [hp]; exact hn.symm) t (List.mem_toFinset.mp h)
      · intro x hx
        simp only [Submodule.mem_iInf] at hx
        have mulfix : ∀ us : List W, (∀ t ∈ us, σ t x = x) → σ us.prod x = x := by
          intro us
          induction us with
          | nil => exact fun _ => HXPRINTBR.sg_one cs x
          | cons t us ih =>
            intro h
            change HXPRINTBR.sg cs (t * us.prod) x = x
            rw [HXPRINTBR.sg_mul, show HXPRINTBR.sg cs us.prod x = x from ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
            exact h t List.mem_cons_self
        rw [← hp]
        exact HXPRINTBR.mem_fix.mpr (mulfix ts (fun t h => HXPRINTBR.mem_fix.mp (hx t (List.mem_toFinset.mpr h))))
    have wFix : σ (gi i) (ω i) = ω i := (F8.fixer_fundamentalWeights cs hω {i} _).mpr (giIn i) i rfl
    have orbitLine {v : B →₀ ℝ} (hv : v ∈ orb i) : P2T1.IsFlat cs (line v) ∧ Module.finrank ℝ (line v) = 1 := by
      obtain ⟨u, he⟩ := (omem _ _).mp hv
      let w := u * gi i * u⁻¹
      have hw : v ∈ PRINTBR.fixSp cs w := by
        apply HXPRINTBR.mem_fix.mpr
        rw [← he]
        simp only [w, σ, HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, show HXPRINTBR.sg cs (gi i) (ω i) = ω i from wFix]
      have hc : PRINTBR.reflLen cs w + Module.finrank ℝ (PRINTBR.fixSp cs w) = Fintype.card B :=
        F9.carter_reflLength_add_finrank_ker cs w
      have hwlen : PRINTBR.reflLen cs w = PRINTBR.reflLen cs (gi i) := HXPRINTBR.reflLen_conj cs _ _
      have hg := giLen i
      have hd : Module.finrank ℝ (PRINTBR.fixSp cs w) = 1 := by omega
      have hline' : PRINTBR.fixSp cs w = line v := eq_span_singleton_of_mem_of_finrank_eq_one hd hw (onz hv)
      exact hline' ▸ ⟨fixedFlat w, hd⟩
    have wIn {f} (hf : f ∈ fs) : ω i ∈ Y f := by
      have hff : f ∈ smaller i := Set.mem_toFinset.mp hf
      have hle : PRINTBR.reflLen cs (prod f) + PRINTBR.reflLen cs ((prod f)⁻¹ * gi i) = PRINTBR.reflLen cs (gi i) := hff.2.2.2.1
      have e : PRINTBR.fixSp cs (gi i) = PRINTBR.fixSp cs (prod f) ⊓ Y f := by
        simpa only [mul_inv_cancel_left] using fixedInter (prod f) ((prod f)⁻¹ * gi i) (by simpa only [mul_inv_cancel_left] using hle.symm)
      exact (e ▸ (HXPRINTBR.mem_fix.mpr wFix)).2
    have fiberCard (P Q : W → Prop) [DecidablePred P] [DecidablePred Q] (a : W) (h : ∀ z, Q (z*a) ↔ P z) :
        (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
      have img : Finset.univ.filter Q = (Finset.univ.filter P).image (fun z => z*a) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hz
          exact ⟨z*a⁻¹, (h _).mp (by simpa using hz), by simp⟩
        · rintro ⟨t, ht, rfl⟩
          exact (h _).mpr ht
      rw [img, Finset.card_image_of_injective _ (fun _ _ e => mul_right_cancel e)]
    have tcard {f} (hf : f ∈ fs) : ((T f).card : ℚ) = P2T1.cardN cs X := by
      obtain ⟨u, hu⟩ := (show f ∈ smaller i from Set.mem_toFinset.mp hf).2.2.2.2
      change Y f = act u X at hu
      have he := fiberCard (fun w => act w X = X) (fun w => act w (Y f) = X) u⁻¹ (fun z => by rw [actMul, hu, actInv])
      let N := ({w : W | act w X = X} : Set W)
      have en : Finset.univ.filter (fun w => act w X = X) = N.toFinset := by ext w; simp [N]
      change (((Finset.univ.filter (fun w => act w (Y f) = X)).card : ℕ) : ℚ) = ↑(N.ncard : ℤ)
      rw [he, en, ← Set.ncard_eq_toFinset_card']
      norm_num
    -- Partition the elements taking the complement flat to X by their image of the fundamental weight.
    have partition {f} (hf : f ∈ fs) : (P2T1.cardN cs X : ℚ) = ∑ v ∈ V, ((fiber f v).card : ℚ) := by
      rw [← tcard hf]
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := T f) (t := V) (f := fun w => σ w (ω i)) (by
        intro u hu
        apply Finset.mem_filter.mpr
        refine ⟨(omem _ _).mpr ⟨u, rfl⟩, ?_⟩
        have he := (Finset.mem_filter.mp hu).2
        rw [← he]
        exact Submodule.mem_map_of_mem (wIn hf)))
    have byRay {v : B →₀ ℝ} {f : Finset (Fin word.length)} (hf : f ∈ fs) :
        (fiber f v).card = if f ∈ faces v then (stab v).card else 0 := by
      by_cases ex : (fiber f v).Nonempty
      · obtain ⟨a, ha⟩ := ex
        rw [ite_eq_left (show f ∈ faces v from Finset.mem_filter.mpr ⟨hf, a, ha⟩)]
        obtain ⟨hT, hv⟩ := Finset.mem_filter.mp ha
        have hX' : act a (Y f) = X := (Finset.mem_filter.mp hT).2
        have eqs : fiber f v = Finset.univ.filter (fun w => act w (Y f) = X ∧ σ w (ω i) = v) := by
          ext w
          simp [fiber, T]
        rw [eqs]
        apply fiberCard (fun w => act w X = X ∧ σ w v = v) (fun w => act w (Y f) = X ∧ σ w (ω i) = v) a
        intro z
        rw [actMul, hX']
        change (_ ∧ HXPRINTBR.sg cs (z*a) (ω i) = v) ↔ _
        rw [HXPRINTBR.sg_mul, show HXPRINTBR.sg cs a (ω i) = v from hv]
      · have hn : f ∉ faces v := fun h => ex (Finset.mem_filter.mp h).2
        rw [ite_eq_right hn, Finset.not_nonempty_iff_eq_empty.mp ex, Finset.card_empty]
    have sumFaces (v : B →₀ ℝ) : (∑ f ∈ fs, ((fiber f v).card : ℚ)) = ((stab v).card : ℚ) * (faces v).card := by
      have subs : faces v ⊆ fs := Finset.filter_subset _ _
      calc
        _ = ∑ f ∈ fs, if f ∈ faces v then ((stab v).card : ℚ) else 0 := Finset.sum_congr rfl (fun f hf => by
          rw [byRay hf]; split <;> rfl)
        _ = _ := by
          rw [← Finset.sum_filter, show fs.filter (fun f => f ∈ faces v) = faces v by
            ext f; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨subs h, h⟩⟩]
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have lineSum : (∑ L ∈ S, (((orb i).filter (fun v => v ∈ L)).card : ℚ) * weight L) =
        ∑ v ∈ V, weight (line v) := by
      have inner (L) (hL : L ∈ S) : (((orb i).filter (fun v => v ∈ L)).card : ℚ) * weight L =
          ∑ v ∈ V, if v ∈ L then weight L else 0 := by
        rw [← Finset.sum_filter]
        have e : V.filter (fun v => v ∈ L) = (orb i).filter (fun v => v ∈ L) := by
          ext v
          simp only [V, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ((memS L).mpr hL).2.2 h.2⟩, h.2⟩⟩
        simp [e]
      rw [Finset.sum_congr rfl inner, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨ho, hx⟩ := Finset.mem_filter.mp hv
      have dh := orbitLine ho
      have inc : line v ≤ X := (Submodule.span_singleton_le_iff_mem v X).mpr hx
      have mem : line v ∈ S := (memS _).mp ⟨dh.1, dh.2, inc⟩
      rw [Finset.sum_eq_single_of_mem (line v) mem]
      · rw [ite_eq_left (show v ∈ line v from Submodule.subset_span (Set.mem_singleton _))]
      · intro L hL hn
        apply ite_eq_right
        intro h
        exact hn (eq_span_singleton_of_mem_of_finrank_eq_one ((memS L).mpr hL).2.1 h (onz ho))
    suffices hParabolicFace : ∀ v ∈ V, ((stab v).card : ℚ) * (faces v).card =
        (P2T1.cardWX cs X : ℚ) * weight (line v) by as_aux_lemma =>
      rw [lineSum, Finset.mul_sum]
      have nfs : (smaller i).ncard = fs.card := Set.ncard_eq_toFinset_card' _
      calc
        _ = ∑ _f ∈ fs, (P2T1.cardN cs X : ℚ) := by rw [nfs, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ f ∈ fs, ∑ v ∈ V, ((fiber f v).card : ℚ) := Finset.sum_congr rfl fun _ hf => partition hf
        _ = ∑ v ∈ V, ∑ f ∈ fs, ((fiber f v).card : ℚ) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun v hv => (sumFaces v).trans (hParabolicFace v hv)
    intro v hv
    obtain ⟨u, hu⟩ := (omem _ _).mp (Finset.mem_filter.mp hv).1
    let Z := act u⁻¹ X
    let normal := Finset.univ.filter (fun w => w ∈ par i ∧ act w Z = Z)
    let point := Finset.univ.filter (fun w => w ∈ par i ∧ ∀ x ∈ Z, σ w x = x)
    let localFaces := {f : Finset (Fin word.length) | pos i ∉ f ∧
      (∀ j ∈ f, (word.get j).2 ∈ par i) ∧ PRINTBR.reflLen cs (prod f) = f.card ∧
      PRINTBR.absOrd cs (prod f) (parCox i) ∧ ∃ a ∈ par i, PRINTBR.fixSp cs ((prod f)⁻¹ * parCox i) = act a Z}
    have ux : act u Z = X := by simpa only [Z, inv_inv] using actInv u⁻¹ X
    have actInj (w : W) : Function.Injective (act w) := fun A B h => by
      simpa only [actInv] using congrArg (act w⁻¹) h
    have memZ : ω i ∈ Z := by
      have h : v ∈ X := (Finset.mem_filter.mp hv).2
      rw [← ux, ← hu] at h
      obtain ⟨x, hx, he⟩ := h
      exact (inj u he) ▸ hx
    have isPar (a : W) : a ∈ par i ↔ σ a (ω i) = ω i := by
      rw [show par i = F8.parabolic cs ({i} : Set B)ᶜ by rfl, ← F8.fixer_fundamentalWeights cs hω]
      exact ⟨fun h => h i rfl, fun h j hj => (Set.mem_singleton_iff.mp hj).symm ▸ h⟩
    let conj := MulAut.conj u
    have vec (a : W) (x : B →₀ ℝ) : σ (conj a) (σ u x) = σ u (σ a x) := by
      change HXPRINTBR.sg cs (u*a*u⁻¹) (HXPRINTBR.sg cs u x) = _
      rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg]
    have space (a : W) : act (conj a) X = act u (act a Z) := by
      change act (u*a*u⁻¹) X = _
      rw [actMul, actMul]
    have cardConj (P Q : W → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ a, Q (conj a) ↔ P a) :
        (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
      have he : Finset.univ.filter Q = (Finset.univ.filter P).image conj := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ha
          exact ⟨conj.symm a, (h _).mp (by simpa only [conj.apply_symm_apply] using ha), conj.apply_symm_apply _⟩
        · rintro ⟨b, hb, rfl⟩
          exact (h b).mpr hb
      rw [he, Finset.card_image_of_injective _ conj.injective]
    have nc : (stab v).card = normal.card := by
      apply cardConj (fun w => w ∈ par i ∧ act w Z = Z) (fun w => act w X = X ∧ σ w v = v)
      intro a
      have e : act (conj a) X = X ↔ act a Z = Z := by rw [space, ← ux]; exact (actInj u).eq_iff
      rw [e, ← hu, vec, (inj u).eq_iff, isPar]
      exact and_comm
    have pc : (P2T1.cardWX cs X : ℚ) = (point.card : ℚ) := by
      have he := cardConj (fun w => w ∈ par i ∧ ∀ x ∈ Z, σ w x = x) (fun w => ∀ x ∈ X, σ w x = x) (by
        intro a
        constructor
        · intro ha
          have hZ (x) (hx : x ∈ Z) : σ a x = x := by
            have hm : σ u x ∈ X := ux ▸ Submodule.mem_map_of_mem hx
            exact inj u ((vec a x).symm.trans (ha _ hm))
          exact ⟨(isPar a).mpr (hZ _ memZ), hZ⟩
        · rintro ⟨_, ha⟩ x hx
          rw [← ux] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          rw [vec, ha _ hz])
      let fixed := ({w : W | ∀ x ∈ X, σ w x = x} : Set W)
      have e : fixed.toFinset = Finset.univ.filter (fun w => ∀ x ∈ X, σ w x = x) := by ext w; simp [fixed]
      change ((fixed.ncard : ℤ) : ℚ) = (point.card : ℚ)
      rw [Set.ncard_eq_toFinset_card', e, he]
      norm_cast
    have faceEq : (faces v).card = localFaces.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      apply congrArg Finset.card
      ext f
      simp only [faces, Finset.mem_filter, fs, Set.mem_toFinset, localFaces, Set.mem_ofPred_eq, parCox_eq]
      constructor
      · rintro ⟨hf, w, hw⟩
        obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hw
        have hxy : act w (Y f) = X := (Finset.mem_filter.mp ht).2
        have hp' : σ (w⁻¹*u) (ω i) = ω i := by
          change HXPRINTBR.sg cs (w⁻¹*u) (ω i) = _
          rw [HXPRINTBR.sg_mul, show HXPRINTBR.sg cs u (ω i) = v from hu,
            ← show HXPRINTBR.sg cs w (ω i) = v from hp, HXPRINTBR.sg_inv_sg]
        refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, w⁻¹*u, (isPar _).mpr hp', ?_⟩
        rw [actMul, ux, ← hxy, actInv]
      · rintro ⟨hn, hsup, hl, hle, a, ha, hY⟩
        let w := u*a⁻¹
        change Y f = act a Z at hY
        have hm : act w (Y f) = X := by rw [hY, actMul, actInv, ux]
        have hw : σ w (ω i) = v := by
          change HXPRINTBR.sg cs (u*a⁻¹) (ω i) = v
          rw [HXPRINTBR.sg_mul, show HXPRINTBR.sg cs a⁻¹ (ω i) = ω i from (isPar _).mp ((par i).inv_mem ha)]
          exact hu
        exact ⟨⟨hn, hsup, hl, hle, w⁻¹, by change Y f = act w⁻¹ X; rw [← hm, actInv]⟩,
          w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hw⟩⟩
    suffices hLocal : (normal.card : ℚ) * (localFaces.ncard : ℚ) = (point.card : ℚ) * weight (line v) by
      simpa only [nc, pc, faceEq] using hLocal
    let K := (nodes i : Set B)
    let emb : (K →₀ ℝ) ↪ (B →₀ ℝ) := ⟨F13.Para.embed K, F13.Para.embed_injective K⟩
    let neg := -F16.simpleRoot i
    let spanPre (s : Finset (B →₀ ℝ)) := (Submodule.span ℝ (s : Set _)).comap (σ (parCox i) - LinearMap.id)
    let parFaces := {r : Finset (K →₀ ℝ) | r ∈ F16.gammaC (colouring i) ∧
      ∃ a ∈ par i, spanPre (r.map emb) = act a Z}
    have rootLocal : localFaces.ncard = parFaces.ncard := by as_aux_lemma =>
      obtain ⟨e, onto, ht, ends, _, hface⟩ := word_root_correspondence cs χ hirr
      have eEnd : e (pos i) = neg := ends _ i (pend i) (congrArg Prod.snd (hpos i))
      have inK (k : B) : k ≠ i ↔ ∃ k' : K, (k' : B) = k := by
        constructor
        · intro hk
          exact ⟨⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩⟩, rfl⟩
        · rintro ⟨k', rfl⟩
          exact (Finset.mem_erase.mp k'.property).1
      have link (s : Finset (B →₀ ℝ)) :
          (s ∈ F16.gammaC χ ∧ neg ∈ s) ↔ ∃ r ∈ F16.gammaC (colouring i), s = insert neg (r.map emb) := by
        refine (F49.LinkApi.link_neg cs χ i (system i) (colouring i) Subtype.val Subtype.val_injective inK
          (fun _ _ => rfl) (fun _ => rfl) s).trans ?_
        apply exists_congr
        intro r
        apply and_congr_right
        intro _
        apply Iff.of_eq
        apply congrArg (s = ·)
        ext b
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_image]
        rfl
      have noNeg (r : Finset (K →₀ ℝ)) : neg ∉ r.map emb := by
        intro hn
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hn
        have hi : (emb a) i = 0 := by
          apply Finsupp.mapDomain_of_notMem_range
          exact fun h => (inK i).mpr h rfl
        rw [ha] at hi
        norm_num [neg, F16.simpleRoot] at hi
      have valid (j) := (onto (e j)).2 ⟨j, rfl⟩
      have geometric (f : Finset (Fin word.length)) (hl : PRINTBR.reflLen cs (prod f) = f.card)
          (ha : PRINTBR.absOrd cs (prod f) (parCox i)) :
          PRINTBR.fixSp cs ((prod f)⁻¹ * parCox i) = spanPre (f.map e) :=
        (fixed_complement_preimage cs _ _ ha).trans (congrArg (Submodule.comap (σ (parCox i) - LinearMap.id))
          (moved_space_of_word_roots cs χ e valid ht f hl))
      have matchFaces (f : Finset (Fin word.length)) :
          f ∈ localFaces ↔ ∃ r ∈ parFaces, f.map e = r.map emb := by
        constructor
        · rintro ⟨hn, _, hl, ha, a, hpar, he⟩
          have hf := (endpointData i f hn).1.mpr ⟨hl, (parCox_eq i) ▸ ha⟩
          have hg : insert neg (f.map e) ∈ F16.gammaC χ := by
            simpa only [Finset.map_insert, eEnd] using (hface _).mp hf
          obtain ⟨r, hr, eq⟩ := (link _).mp ⟨hg, Finset.mem_insert_self _ _⟩
          have hn' : neg ∉ f.map e := by rw [← eEnd, Finset.mem_map']; exact hn
          have hm : f.map e = r.map emb := by
            simpa only [Finset.erase_insert hn', Finset.erase_insert (noNeg r)] using
              congrArg (fun s : Finset (B →₀ ℝ) => s.erase neg) eq
          exact ⟨r, ⟨hr, a, hpar, hm ▸ ((geometric f hl ha).symm.trans he)⟩, hm⟩
        · rintro ⟨r, ⟨hr, a, hpar, hZ⟩, eq⟩
          have hn : pos i ∉ f := by
            intro hj
            exact noNeg r (eq ▸ eEnd ▸ (Finset.mem_map.mpr ⟨pos i, hj, rfl⟩ : e (pos i) ∈ f.map e))
          have hg := ((link _).mpr ⟨r, hr, rfl⟩).1
          have hf : P2L2.IsFace χ 1 (insert (pos i) f) := (hface _).mpr (by
            simpa only [Finset.map_insert, eEnd, eq] using hg)
          obtain ⟨hl, ha⟩ := (endpointData i f hn).1.mp hf
          have ha' : PRINTBR.absOrd cs (prod f) (parCox i) := (parCox_eq i).symm ▸ ha
          exact ⟨hn, support i f hl ha, hl, ha', a, hpar,
            (geometric f hl ha').trans ((congrArg spanPre eq).trans hZ)⟩
      let drop (f : Finset (Fin word.length)) := (f.map e).preimage emb emb.injective.injOn
      have pull (f) (r : Finset (K →₀ ℝ)) (he : f.map e = r.map emb) : drop f = r := by
        ext a
        change a ∈ (f.map e).preimage emb emb.injective.injOn ↔ _
        rw [Finset.mem_preimage, he, Finset.mem_map']
      apply Set.ncard_congr (fun f _ => drop f)
      · intro f hf
        obtain ⟨r, hr, he⟩ := (matchFaces f).mp hf
        rwa [pull f r he]
      · intro f g hf hg eq
        obtain ⟨r, _, hr⟩ := (matchFaces f).mp hf
        obtain ⟨s, _, hs⟩ := (matchFaces g).mp hg
        rw [pull f r hr, pull g s hs] at eq
        exact Finset.map_injective e (hr.trans ((congrArg (Finset.map emb) eq).trans hs.symm))
      · intro r hr
        have hg := ((link _).mpr ⟨r, hr.1, rfl⟩).1
        have sub := ((F16.CpfApi.mem_gammaC_iff χ _).mp hg).1
        obtain ⟨f, he⟩ := label_preimage e (r.map emb) (fun b hb => (onto b).mp (sub (Finset.mem_insert_of_mem hb)))
        exact ⟨f, (matchFaces f).mpr ⟨r, hr, he⟩, pull f r he⟩
    rw [rootLocal]
    let H := F13.parabolic cs K
    let E := F13.Para.embed K
    let c := PRINTBR.coxC (colouring i)
    let Z' := Z.comap E
    let typeR (r : Finset (K →₀ ℝ)) := (Submodule.span ℝ (r : Set _)).comap
      (HXPRINTBR.sg (system i) c - LinearMap.id)
    let intrinsic := {r : Finset (K →₀ ℝ) | r ∈ F16.gammaC (colouring i) ∧
      P2L2.SameType (system i) Z' (typeR r)}
    have hH : H = par i := by
      change F13.parabolic cs K = F13.parabolic cs ({i} : Set B)ᶜ
      congr 1
      ext k
      simp [K, nodes]
    have omegaH (a : H) : σ (a : W) (ω i) = ω i := (isPar _).mp (hH ▸ a.property)
    have intertw (a : H) (y : K →₀ ℝ) : σ (a : W) (E y) = E (HXPRINTBR.sg (system i) a y) :=
      F49.BaseApi.transport_apply cs (system i) Subtype.val (fun _ _ => rfl) H.subtype
        (F13.Para.paraSystem_simple cs K) a y
    have decomp : ∀ x : B →₀ ℝ, ∃ (b : ℝ) (y : K →₀ ℝ), x = b • ω i + E y := by as_aux_lemma =>
      have dline : Module.finrank ℝ (line (ω i)) = 1 := by
        apply (orbitLine (v := ω i) ((omem _ _).mpr ⟨1, HXPRINTBR.sg_one cs _⟩)).2
      have dimE : Module.finrank ℝ (LinearMap.range E) = Fintype.card K :=
        (LinearMap.finrank_range_of_inj (F13.Para.embed_injective K)).trans (Module.finrank_finsupp_self ℝ)
      have numK : Fintype.card K + 1 = Fintype.card B := by
        rw [Fintype.card_of_finset' (p := K) (nodes i) (fun _ => Iff.rfl)]
        exact (Finset.card_erase_add_one (Finset.mem_univ i)).trans Finset.card_univ
      have inf0 : line (ω i) ⊓ LinearMap.range E = ⊥ := by
        apply eq_bot_iff.mpr
        rintro x ⟨hx, y, rfl⟩
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx
        have hy : y ∈ PRINTBR.fixSp (system i) c := by
          apply HXPRINTBR.mem_fix.mpr
          apply F13.Para.embed_injective K
          rw [← intertw c y, ← hb, map_smul, omegaH]
        rw [HXPRINTBR.fix_c_bot] at hy
        rw [show y = 0 from hy, map_zero]
        exact Submodule.zero_mem _
      have top : line (ω i) ⊔ LinearMap.range E = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have d := Submodule.finrank_sup_add_finrank_inf_eq (line (ω i)) (LinearMap.range E)
        rw [inf0, finrank_bot, add_zero, dline, dimE, add_comm, numK] at d
        exact d.trans (Module.finrank_finsupp_self ℝ).symm
      intro x
      have hx : x ∈ line (ω i) ⊔ LinearMap.range E := top.symm ▸ Submodule.mem_top
      obtain ⟨l, hl, _, ⟨y, rfl⟩, he⟩ := Submodule.mem_sup.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hl
      exact ⟨b, y, he.symm⟩
    have dist (A : Submodule ℝ (B →₀ ℝ)) (hA : ω i ∈ A) (b : ℝ) (y : K →₀ ℝ) :
        b • ω i + E y ∈ A ↔ y ∈ A.comap E := by
      constructor
      · intro h
        change E y ∈ A
        simpa only [add_sub_cancel_left] using A.sub_mem h (A.smul_mem b hA)
      · exact fun h => A.add_mem (A.smul_mem b hA) h
    have separate (A D : Submodule ℝ (B →₀ ℝ)) (hA : ω i ∈ A) (hD : ω i ∈ D) :
        A = D ↔ A.comap E = D.comap E := by
      refine ⟨congrArg (Submodule.comap E), fun hh => ?_⟩
      ext x
      obtain ⟨b,y,rfl⟩ := decomp x
      rw [dist A hA, dist D hD, hh]
    have actOmega (a : H) : ω i ∈ act (a : W) Z := ⟨_, memZ, omegaH a⟩
    have actPull (a : H) : (act (a : W) Z).comap E = Z'.map (HXPRINTBR.sg (system i) a) := by
      ext y
      constructor
      · rintro ⟨z, hz, he⟩
        refine ⟨HXPRINTBR.sg (system i) a⁻¹ y, ?_, HXPRINTBR.sg_sg_inv _ _ _⟩
        change E (HXPRINTBR.sg (system i) a⁻¹ y) ∈ Z
        rw [← intertw, ← he]
        change HXPRINTBR.sg cs (a : W)⁻¹ (HXPRINTBR.sg cs (a : W) z) ∈ Z
        rw [HXPRINTBR.sg_inv_sg]
        exact hz
      · rintro ⟨z, hz, rfl⟩
        exact ⟨E z, hz, intertw a z⟩
    have spanPull (r : Finset (K →₀ ℝ)) : (spanPre (r.map emb)).comap E = typeR r := by
      have mapS : (Submodule.span ℝ (r : Set _)).map E = Submodule.span ℝ ((r.map emb : Finset _) : Set _) := by
        rw [Submodule.map_span, Finset.coe_map]
        rfl
      ext y
      change σ (parCox i) (E y) - E y ∈ Submodule.span ℝ ((r.map emb : Finset _) : Set _) ↔
        HXPRINTBR.sg (system i) c y - y ∈ Submodule.span ℝ (r : Set _)
      rw [← mapS, show σ (parCox i) (E y) = _ from intertw c y, ← map_sub]
      constructor
      · rintro ⟨z,hz,he⟩
        exact (F13.Para.embed_injective K he) ▸ hz
      · exact fun h => ⟨_,h,rfl⟩
    have rootEq : parFaces = intrinsic := by
      ext r
      have hw : ω i ∈ spanPre (r.map emb) := by
        change σ (parCox i) (ω i) - ω i ∈ Submodule.span ℝ ((r.map emb : Finset _) : Set _)
        rw [parCox_eq, wFix, sub_self]
        exact Submodule.zero_mem _
      have typ (a : H) : spanPre (r.map emb) = act (a : W) Z ↔ typeR r = Z'.map (HXPRINTBR.sg (system i) a) := by
        rw [separate _ _ hw (actOmega a), spanPull, actPull]
      constructor
      · rintro ⟨hr, a, ha, he⟩
        let w : H := ⟨a, hH.symm ▸ ha⟩
        exact ⟨hr, w, (typ w).mp he⟩
      · rintro ⟨hr, a, he⟩
        exact ⟨hr, (a : W), hH ▸ a.property, (typ a).mpr he⟩
    have countH (P : W → Prop) [DecidablePred P] (Q : H → Prop) (hq : ∀ a : H, P a ↔ Q a) :
        (Finset.univ.filter (fun a : W => a ∈ par i ∧ P a)).card = ({a : H | Q a} : Set H).ncard := by
      let inc : H ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
      rw [Set.ncard_eq_toFinset_card']
      have eqset : Finset.univ.filter (fun a : W => a ∈ par i ∧ P a) = ({a : H | Q a} : Set H).toFinset.map inc := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Set.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨fun ⟨ha, hp⟩ => ⟨⟨a,hH.symm ▸ ha⟩, (hq _).mp hp, rfl⟩, ?_⟩
        rintro ⟨w,hw,rfl⟩
        exact ⟨hH ▸ w.property, (hq w).mpr hw⟩
      rw [eqset, Finset.card_map]
    have nCard : (normal.card : ℚ) = P2T1.cardN (system i) Z' := by
      have hc := countH (fun w => act w Z = Z) (fun a => Z'.map (HXPRINTBR.sg (system i) a) = Z') (fun a => by
        rw [separate _ _ (actOmega a) memZ, actPull])
      change (normal.card : ℚ) = (({a : H | Z'.map (HXPRINTBR.sg (system i) a) = Z'}.ncard : ℤ) : ℚ)
      exact_mod_cast hc
    have pCard : (point.card : ℚ) = P2T1.cardWX (system i) Z' := by
      have hc := countH (fun w => ∀ x ∈ Z, σ w x = x) (fun a => ∀ y ∈ Z', HXPRINTBR.sg (system i) a y = y) (fun a => by
        constructor
        · intro h y hy
          exact F13.Para.embed_injective K ((intertw a y).symm.trans (h _ hy))
        · intro h x hx
          obtain ⟨b, y, rfl⟩ := decomp x
          rw [map_add, map_smul, omegaH, intertw, h _ ((dist _ memZ b y).mp hx)])
      change (point.card : ℚ) = (({a : H | ∀ y ∈ Z', HXPRINTBR.sg (system i) a y = y}.ncard : ℤ) : ℚ)
      exact_mod_cast hc
    rw [rootEq, nCard, pCard]
    let φ : H →* W := conj.toMonoidHom.comp H.subtype
    let J := (σ u).comp E
    let lift (A : Submodule ℝ (K →₀ ℝ)) := line v ⊔ A.map J
    have hφ : Function.Injective φ := conj.injective.comp Subtype.val_injective
    have hJ : Function.Injective J := (inj u).comp (F13.Para.embed_injective K)
    have repr (a : H) (y : K →₀ ℝ) : σ (φ a) (J y) = J (HXPRINTBR.sg (system i) a y) := by
      change σ (conj (a : W)) (σ u (E y)) = σ u (E _)
      rw [vec, intertw]
    have fixesV (a : H) : σ (φ a) v = v := by
      rw [← hu]
      change σ (conj (a : W)) (σ u (ω i)) = _
      rw [vec, omegaH]
    have vecDecomp (x : B →₀ ℝ) : ∃ (b : ℝ) (y : K →₀ ℝ), x = b • v + J y := by
      obtain ⟨b, y, he⟩ := decomp (σ u⁻¹ x)
      refine ⟨b, y, ?_⟩
      change x = b • v + σ u (E y)
      simpa only [map_add, map_smul, show σ u (σ u⁻¹ x) = x from HXPRINTBR.sg_sg_inv cs u x, hu] using
        congrArg (σ u) he
    have axis (b : ℝ) (y : K →₀ ℝ) (h : J y = b • v) : y = 0 := by
      have hf : y ∈ PRINTBR.fixSp (system i) c := HXPRINTBR.mem_fix.mpr (hJ (by
        rw [← repr c, h, map_smul, fixesV]))
      rw [HXPRINTBR.fix_c_bot] at hf
      exact hf
    have liftMem (A : Submodule ℝ (K →₀ ℝ)) (b : ℝ) (y : K →₀ ℝ) :
        b • v + J y ∈ lift A ↔ y ∈ A := by
      constructor
      · intro hx
        obtain ⟨w, hw, _, ⟨z, hz, rfl⟩, he⟩ := Submodule.mem_sup.mp hx
        obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hz' : J (y-z) = (d-b) • v := by
          calc
            _ = (b • v + J y) - (b • v + J z) := by rw [map_sub]; abel
            _ = _ := by rw [← he, sub_smul]; abel
        exact (sub_eq_zero.mp (axis _ _ hz')).symm ▸ hz
      · exact fun h => Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨b,rfl⟩)
          (Submodule.mem_map_of_mem h)
    have orderLift (A D : Submodule ℝ (K →₀ ℝ)) : lift A ≤ lift D ↔ A ≤ D := by
      constructor
      · intro h y hy
        exact (liftMem D 0 y).mp (h ((liftMem A 0 y).mpr hy))
      · intro h x hx
        obtain ⟨b,y,rfl⟩ := vecDecomp x
        exact (liftMem D b y).mpr (h ((liftMem A b y).mp hx))
    have liftInj : Function.Injective lift := fun A D e =>
      le_antisymm ((orderLift _ _).mp e.le) ((orderLift _ _).mp e.ge)
    have liftX : X = lift Z' := by
      ext x
      obtain ⟨b, y, rfl⟩ := vecDecomp x
      rw [liftMem]
      have hEq : σ u (b • ω i + E y) = b • v + J y := by rw [map_add, map_smul, hu]; rfl
      rw [← hEq, ← ux]
      change σ u (b • ω i + E y) ∈ Z.map (σ u) ↔ y ∈ Z.comap E
      refine Iff.trans ?_ (dist Z memZ b y)
      exact ⟨fun ⟨z,hz,he⟩ => (inj u he) ▸ hz, fun h => ⟨_, h, rfl⟩⟩
    have fixLift (a : H) : PRINTBR.fixSp cs (φ a) = lift (PRINTBR.fixSp (system i) a) := by
      ext x
      obtain ⟨b,y,rfl⟩ := vecDecomp x
      rw [liftMem, HXPRINTBR.mem_fix, HXPRINTBR.mem_fix]
      change σ (φ a) (b • v + J y) = _ ↔ _
      rw [map_add, map_smul, fixesV, repr, add_right_inj, hJ.eq_iff]
    have rankLift (A : Submodule ℝ (K →₀ ℝ)) : Module.finrank ℝ (lift A) = Module.finrank ℝ A + 1 := by
      have h0 : line v ⊓ A.map J = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨hx, y, _, rfl⟩
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx
        rw [axis b y hb.symm, map_zero]
        exact Submodule.zero_mem _
      have d := Submodule.finrank_sup_add_finrank_inf_eq (line v) (A.map J)
      rw [h0, finrank_bot, add_zero, (orbitLine (Finset.mem_filter.mp hv).1).2,
        ← (Submodule.equivMapOfInjective J hJ A).finrank_eq, add_comm] at d
      exact d
    have cardK : Fintype.card K + 1 = Fintype.card B := by
      rw [Fintype.card_of_finset' (p := K) (nodes i) (fun _ => Iff.rfl)]
      exact (Finset.card_erase_add_one (Finset.mem_univ i)).trans Finset.card_univ
    have len (a : H) : PRINTBR.reflLen (system i) a = PRINTBR.reflLen cs (φ a) := by
      have h1 : PRINTBR.reflLen (system i) a + Module.finrank ℝ (PRINTBR.fixSp (system i) a) = Fintype.card K :=
        F9.carter_reflLength_add_finrank_ker (system i) a
      have h2 : PRINTBR.reflLen cs (φ a) + Module.finrank ℝ (PRINTBR.fixSp cs (φ a)) = Fintype.card B :=
        F9.carter_reflLength_add_finrank_ker cs (φ a)
      rw [fixLift, rankLift] at h2
      have e2 : (PRINTBR.reflLen cs (φ a) + Module.finrank ℝ (PRINTBR.fixSp (system i) a)) + 1 = Fintype.card B :=
        (Nat.add_assoc _ _ _).trans h2
      exact Nat.add_right_cancel (Nat.add_right_cancel
        ((congrArg (· + 1) h1).trans (cardK.trans e2.symm)))
    have reflLen1 {I G : Type} [Group G] {D : CoxeterMatrix I} (s : CoxeterSystem D G) (w : G) :
        s.IsReflection w ↔ PRINTBR.reflLen s w = 1 := by
      refine ⟨F48.RlApi.reflLength_of_isReflection s, fun hw => ?_⟩
      obtain ⟨l, hl, h, hep⟩ := F48.RlApi.exists_list_reflLength s w
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hl.trans hw)
      simpa only [← hep, List.prod_singleton] using h a List.mem_cons_self
    have refl (a : H) : cs.IsReflection (φ a) ↔ (system i).IsReflection a := by
      rw [reflLen1 cs, reflLen1 (system i), len]
    have img (t : W) : t ∈ P2L1F.reflsOf cs (line v) ↔ ∃ a : H, (system i).IsReflection a ∧ φ a = t := by
      constructor
      · rintro ⟨ht,hfix⟩
        let w := conj.symm t
        have hvfix : σ t v = v := HXPRINTBR.mem_fix.mp (hfix (Submodule.mem_span_singleton_self _))
        have hpar : w ∈ par i := by
          apply (isPar w).mpr
          apply inj u
          rw [← vec, hu, show conj w = t from conj.apply_symm_apply t, hvfix]
        let a : H := ⟨w, hH.symm ▸ hpar⟩
        have he : φ a = t := conj.apply_symm_apply t
        exact ⟨a, (refl a).mp (he.symm ▸ ht), he⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨(refl a).mpr ha, (Submodule.span_singleton_le_iff_mem v _).mpr (HXPRINTBR.mem_fix.mpr (fixesV a))⟩
    have flatZ : P2T1.IsFlat (system i) Z' := by as_aux_lemma =>
      obtain ⟨A,hA,hXA⟩ := hX
      have each (t) (ht : t ∈ A) : t ∈ P2L1F.reflsOf cs (line v) := by
        refine ⟨hA t ht, (Submodule.span_singleton_le_iff_mem v _).mpr ?_⟩
        have hx : v ∈ X := (Finset.mem_filter.mp hv).2
        rw [hXA] at hx
        simp only [Submodule.mem_iInf] at hx
        exact hx t ht
      let D := Finset.univ.filter (fun a : H => φ a ∈ A)
      refine ⟨D, fun a ha => (refl a).mp (hA _ (Finset.mem_filter.mp ha).2), ?_⟩
      apply liftInj
      rw [← liftX]
      ext x
      obtain ⟨b,y,rfl⟩ := vecDecomp x
      rw [hXA, liftMem]
      simp only [Submodule.mem_iInf]
      refine ⟨fun h a ha => (liftMem _ b y).mp ((fixLift a) ▸ h (φ a) (Finset.mem_filter.mp ha).2), ?_⟩
      intro h t ht
      obtain ⟨a, _, rfl⟩ := (img t).mp (each t ht)
      rw [fixLift, liftMem]
      exact h a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    let imageC (D : Set H) := φ '' D
    let ν' (D : Set H) (A B : Submodule ℝ (K →₀ ℝ)) := ν (imageC D) (lift A) (lift B)
    have imgInj : Function.Injective imageC := Set.image_injective.mpr hφ
    have reflMap (a : H) : a ∈ P2L1F.reflsOf (system i) ⊥ ↔ φ a ∈ P2L1F.reflsOf cs (line v) := by
      rw [img]
      exact ⟨fun h => ⟨a, h.1, rfl⟩, fun ⟨b,hb,he⟩ => ⟨hφ he ▸ hb, bot_le⟩⟩
    have linkedMap (a b : H) : P2L1F.linked (system i) ⊥ a b ↔ P2L1F.linked cs (line v) (φ a) (φ b) := by
      simp only [P2L1F.linked, ← reflMap, ← map_mul, hφ.ne_iff]
    have classMap (a b : H) : Relation.EqvGen (P2L1F.linked (system i) ⊥) a b ↔
        Relation.EqvGen (P2L1F.linked cs (line v)) (φ a) (φ b) := by as_aux_lemma =>
      constructor
      · intro h
        induction h with
        | rel _ _ hh => exact .rel _ _ ((linkedMap _ _).mp hh)
        | refl => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij
      · have pull {x y : W} (h : Relation.EqvGen (P2L1F.linked cs (line v)) x y) :
            (x ∈ Set.range φ ↔ y ∈ Set.range φ) ∧
            ∀ a b : H, φ a = x → φ b = y → Relation.EqvGen (P2L1F.linked (system i) ⊥) a b := by
          induction h with
          | rel x y hh =>
            obtain ⟨p,_,hp⟩ := (img x).mp hh.1
            obtain ⟨q,_,hq⟩ := (img y).mp hh.2.1
            exact ⟨⟨fun _ => ⟨q,hq⟩, fun _ => ⟨p,hp⟩⟩,
              fun a b ha hb => .rel _ _ ((linkedMap _ _).mpr (ha.symm ▸ hb.symm ▸ hh))⟩
          | refl x => exact ⟨Iff.rfl, fun a b ha hb => hφ (ha.trans hb.symm) ▸ Relation.EqvGen.refl _⟩
          | symm _ _ _ ih => exact ⟨ih.1.symm, fun a b ha hb => .symm _ _ (ih.2 b a hb ha)⟩
          | trans _ y _ _ _ ih ij =>
            refine ⟨ih.1.trans ij.1, fun a b ha hb => ?_⟩
            obtain ⟨m,hm⟩ := ih.1.mp ⟨a,ha⟩
            exact .trans _ _ _ (ih.2 a m ha hm) (ij.2 m b hm hb)
        exact fun h => (pull h).2 a b rfl rfl
    have cluster (a : H) : imageC {b | b ∈ P2L1F.reflsOf (system i) ⊥ ∧
          Relation.EqvGen (P2L1F.linked (system i) ⊥) a b} =
        {t | t ∈ P2L1F.reflsOf cs (line v) ∧ Relation.EqvGen (P2L1F.linked cs (line v)) (φ a) t} := by
      ext t
      constructor
      · rintro ⟨b,⟨hb,he⟩,rfl⟩
        exact ⟨(reflMap b).mp hb, (classMap a b).mp he⟩
      · rintro ⟨ht,he⟩
        obtain ⟨b,hb,rfl⟩ := (img t).mp ht
        exact ⟨b, ⟨⟨hb,bot_le⟩, (classMap a b).mpr he⟩, rfl⟩
    have components (C : Set W) : P2L1F.IsComp cs (line v) C ↔
        ∃ D : Set H, P2L1F.IsComp (system i) ⊥ D ∧ imageC D = C := by
      constructor
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨a,ha,rfl⟩ := (img t).mp ht
        exact ⟨_, ⟨a,⟨ha,bot_le⟩,rfl⟩, cluster a⟩
      · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
        exact ⟨φ a, (reflMap a).mp ha, cluster a⟩
    have interLift (D : Set H) : P2L1F.interH cs (imageC D) = lift (P2L1F.interH (system i) D) := by
      ext x
      obtain ⟨b,y,rfl⟩ := vecDecomp x
      rw [liftMem]
      simp only [P2L1F.interH, Submodule.mem_iInf]
      constructor
      · intro h a ha
        have hfix := h (φ a) (show φ a ∈ imageC D from ⟨a,ha,rfl⟩)
        rw [fixLift, liftMem] at hfix
        exact hfix
      · intro h t ht
        obtain ⟨a,ha,he⟩ := ht
        rw [← he, fixLift, liftMem]
        exact h a ha
    have pcLift (D : Set H) : P2L1F.PC cs (imageC D) X = lift (P2L1F.PC (system i) D Z') := by
      have hset : {t | t ∈ imageC D ∧ X ≤ PRINTBR.fixSp cs t} =
          imageC {a | a ∈ D ∧ Z' ≤ PRINTBR.fixSp (system i) a} := by
        ext t
        constructor
        · rintro ⟨⟨a,ha,rfl⟩,hq⟩
          rw [liftX, fixLift] at hq
          exact ⟨a, ⟨ha, (orderLift _ _).mp hq⟩, rfl⟩
        · rintro ⟨a,⟨ha,hq⟩,rfl⟩
          exact ⟨⟨a,ha,rfl⟩, liftX.symm ▸ (fixLift a).symm ▸ (orderLift _ _).mpr hq⟩
      unfold P2L1F.PC
      rw [hset, interLift]
    have compareFactor (D : Set H) (hc : P2L1F.IsComp (system i) ⊥ D) :=
      component_factor_transport cs (system i) φ hφ lift orderLift 1 cardK.symm rankLift interLift X Z' pcLift D
        (ν (imageC D)) (hν (line v) (imageC D) (orbitLine (Finset.mem_filter.mp hv).1).1 ((components _).mpr ⟨D,hc,rfl⟩))
    have genericMu (D : Set H) (hc : P2L1F.IsComp (system i) ⊥ D) : P2L1F.IsMobiusC (system i) D (ν' D) :=
      (compareFactor D hc).1
    let factor (D : Set H) := (-1 : ℚ) ^ P2L1F.dimXC (system i) D Z' *
      P2L1F.chiC (system i) D (ν' D) (P2L1F.PC (system i) D Z') (-(1 + P2L1F.coxNumC (system i) D))
    have weightEq : weight (line v) = ∏ᶠ (D : Set H) (_ : P2L1F.IsComp (system i) ⊥ D), factor D := by
      let T := Finset.univ.filter (P2L1F.IsComp (system i) ⊥)
      have mT (D) : P2L1F.IsComp (system i) ⊥ D ↔ D ∈ T := by simp [T]
      have mU (C) : P2L1F.IsComp cs (line v) C ↔ C ∈ T.image imageC := by
        rw [components, Finset.mem_image]
        exact exists_congr fun D => and_congr_left fun _ => mT D
      dsimp only [weight]
      rw [finprod_cond_eq_prod_of_cond_iff _ (fun {C} _ => mU C),
        finprod_cond_eq_prod_of_cond_iff _ (fun {D} _ => mT D), Finset.prod_image imgInj.injOn]
      exact Finset.prod_congr rfl fun D hD => (compareFactor D ((mT D).mpr hD)).2
    rw [weightEq]
    exact evaluation (B := K) (W := H) (system i) (colouring i) ν' genericMu Z' flatZ (by rw [liftX, rankLift]; omega)

/-- The line recursion follows from the normalized count of cluster faces by flat type in finite Coxeter systems. -/
private theorem cor2_of_component_face_evaluation
    (evaluation : ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
        {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
        (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
        (∀ D, P2L1F.IsComp cs ⊥ D → P2L1F.IsMobiusC cs D (ν D)) →
        ∀ X, P2T1.IsFlat cs X →
          (P2T1.cardN cs X : ℚ) *
            ({r : Finset (B →₀ ℝ) | r ∈ F16.gammaC χ ∧ P2L2.SameType cs X
              ((Submodule.span ℝ (r : Set _)).comap (HXPRINTBR.sg cs (PRINTBR.coxC χ) - LinearMap.id))}.ncard : ℚ) =
          (P2T1.cardWX cs X : ℚ) *
            ∏ᶠ (D : Set W) (_ : P2L1F.IsComp cs ⊥ D), (-1 : ℚ) ^ P2L1F.dimXC cs D X *
              P2L1F.chiC cs D (ν D) (P2L1F.PC cs D X) (-(1 + P2L1F.coxNumC cs D))) :
    P2C2.COR2 := by
  intro B W _ _ _ _ _ M cs χ hirr μ hμ ν hν X hX hk
  by_cases hline : Module.finrank ℝ X = 1
  · exact HXP2C2AAux.cor2_line cs χ hμ ν hX hline (fun C hC => hν X C hX hC)
  by_cases hn : Fintype.card B = 2
  · exact HXP2C2AAux.cor2_rank_two cs χ hirr hn hμ ν hν hX hk
  have hdim : 2 ≤ Module.finrank ℝ X := by omega
  have hrank : 3 ≤ Fintype.card B := by
    have hd : Module.finrank ℝ X ≤ Fintype.card B := by
      simpa only [Module.finrank_finsupp_self] using Submodule.finrank_le X
    omega
  by_cases hplane : Module.finrank ℝ X = 2
  · exact HXP2C2AAux.cor2_plane cs χ hirr hμ ν hν hX hplane
  have hdim3 : 3 ≤ Module.finrank ℝ X := by omega
  apply HXP2C2AAux.cor2_of_counts cs χ μ ν X
  case hFaces =>
    rw [root_face_count cs χ hirr X]
    obtain ⟨hcomp, hm, hw⟩ := irreducible_component_weight cs χ hirr (fun _ => μ) hX
    have hv (D) (hd : P2L1F.IsComp cs ⊥ D) : P2L1F.IsMobiusC cs D μ := by
      rw [(hcomp D).mp hd]
      exact hm.mpr hμ
    have he := evaluation cs χ (fun _ => μ) hv X hX
    rw [hw] at he
    simpa only [mul_comm] using he
  case hRotation => exact HXP2C2AAux.rotation_incidence cs χ hirr X
  case hParabolic =>
    apply parabolic_endpoint_count cs χ hirr ν hν X hX
    intro I G _ _ _ _ _ M' s c η hη Z hZ _
    exact evaluation s c η hη Z hZ

private theorem product_root_evaluation (bound : ℕ)
    (oneFace : ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
      ∀ X, P2T1.IsFlat cs X → Module.finrank ℝ X ≤ bound → wordEvalAt(cs,χ,μ,X))
    {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (hν : ∀ D, P2L1F.IsComp cs ⊥ D → P2L1F.IsMobiusC cs D (ν D))
    (X : Submodule ℝ (B →₀ ℝ)) (hX : P2T1.IsFlat cs X) (hbound : Module.finrank ℝ X ≤ bound) :
    (P2T1.cardN cs X : ℚ) * rootCountAt(cs,χ,X) = (P2T1.cardWX cs X : ℚ) * weightAt(cs,ν,X) := by
  classical
  obtain ⟨P, blocks, bij, _, _⟩ := HXRF.U04Aux.component_presentation cs χ
  let _ (j : Fin P.r) : Fintype (P.Q j).B := (P.Q j).instFintype
  let _ (j : Fin P.r) : DecidableEq (P.Q j).B := (P.Q j).instDecEq
  let _ (j : Fin P.r) : Group (P.Q j).G := (P.Q j).instGroup
  let _ (j : Fin P.r) : Finite (P.Q j).G := (P.Q j).instFinite
  let _ (j : Fin P.r) : Fintype (P.Q j).G := Fintype.ofFinite _
  let E (j : Fin P.r) := Finsupp.lmapDomain ℝ ℝ (P.e j)
  let q (j : Fin P.r) := Finsupp.lcomapDomain (R := ℝ) (M := ℝ) (P.e j) (blocks.e_inj j)
  have qE (j) (y : (P.Q j).B →₀ ℝ) : q j (E j y) = y :=
    Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℝ) _ (blocks.e_inj j) y
  have qOther (j k : Fin P.r) (hne : j ≠ k) (y : (P.Q k).B →₀ ℝ) : q j (E k y) = 0 := by
    ext b
    apply Finsupp.mapDomain_of_notMem_range
    exact fun ⟨a,ha⟩ => blocks.e_ne hne b a ha.symm
  have projExt (x y : B →₀ ℝ) (h : ∀ j, q j x = q j y) : x = y := by
    ext a
    obtain ⟨j,b,rfl⟩ := blocks.cov a
    exact congrArg (fun t : (P.Q j).B →₀ ℝ => t b) (h j)
  have qSum (ys : ∀ j, (P.Q j).B →₀ ℝ) (j) : q j (∑ k, E k (ys k)) = ys j := by
    rw [map_sum, Finset.sum_eq_single j (fun k _ hk => qOther j k (Ne.symm hk) _)
      (fun h => (h (Finset.mem_univ j)).elim), qE]
  have decomp (x : B →₀ ℝ) : ∑ j, E j (q j x) = x := projExt _ x (fun j => qSum (fun k => q k x) j)
  let σ := HXPRINTBR.sg cs
  let rep (j : Fin P.r) := HXPRINTBR.sg (P.Q j).cs
  have coefficients (w : W) (g : ∀ j, (P.Q j).G) (hw : ∀ j y, σ w (E j y) = E j (rep j (g j) y))
      (j) (x : B →₀ ℝ) : q j (σ w x) = rep j (g j) (q j x) := by
    have he : σ w x = ∑ k, E k (rep k (g k) (q k x)) := by
      calc
        _ = σ w (∑ k, E k (q k x)) := congrArg (σ w) (decomp x).symm
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl (fun k _ => hw k _)
    rw [he, qSum]
  have pAction (g : ∀ j, (P.Q j).G) := coefficients (F18.pelt P g) g
    (fun j y => F49.ProdApiAuxBlock.pelt_act blocks g j y)
  have cAction := coefficients (PRINTBR.coxC χ) (fun j => PRINTBR.coxC (P.Q j).chi)
    (fun j y => F49.ProdApiAuxBlock.cprod_block blocks j y)
  have pmul (g h : ∀ j, (P.Q j).G) : F18.pelt P (g*h) = F18.pelt P g * F18.pelt P h := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    apply projExt
    intro j
    change q j (σ (F18.pelt P (g*h)) x) = _
    rw [pAction, HXPRINTBR.sg_mul]
    change rep j ((g*h) j) (q j x) = q j (σ (F18.pelt P g) (σ (F18.pelt P h) x))
    rw [pAction, pAction]
    exact HXPRINTBR.sg_mul (P.Q j).cs _ _ _
  let groupMap : (∀ j, (P.Q j).G) ≃* W := ⟨Equiv.ofBijective (F18.pelt P) bij, pmul⟩
  let atom (j : Fin P.r) (a : (P.Q j).G) : ∀ k, (P.Q k).G := Pi.mulSingle j a
  have atSelf (j) (a : (P.Q j).G) : atom j a j = a := by simp [atom, Pi.mulSingle]
  have atOther (j k) (ne : k ≠ j) (a : (P.Q j).G) : atom j a k = 1 := by simp [atom, Pi.mulSingle, ne]
  have atomEq (j) (a : (P.Q j).G) : groupMap (atom j a) = P.iota j a := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    apply projExt
    intro k
    change q k (σ (F18.pelt P (atom j a)) x) = _
    rw [pAction]
    apply Eq.symm
    apply coefficients
    intro l y
    by_cases hl : l = j
    · subst l
      rw [atSelf]
      exact F49.ProdApiAuxBlock.act_block blocks j a y
    · rw [atOther _ _ hl, show rep l 1 y = y from HXPRINTBR.sg_one _ _]
      exact F49.ProdApiAuxBlock.act_other blocks (Ne.symm hl) a y
  have iInj (j) : Function.Injective (P.iota j) := by
    intro a b he
    rw [← atomEq, ← atomEq] at he
    exact ((atSelf j a).symm.trans (congrFun (groupMap.injective he) j)).trans (atSelf j b)
  have reflectBlock (t : W) (ht : cs.IsReflection t) : ∃ j a, (P.Q j).cs.IsReflection a ∧ P.iota j a = t := by
    obtain ⟨w,b,rfl⟩ := ht
    obtain ⟨j,d,rfl⟩ := blocks.cov b
    let g := groupMap.symm w
    let s := (P.Q j).cs.simple d
    refine ⟨j, g j * s * (g j)⁻¹, ((P.Q j).cs.isReflection_simple d).conj _, ?_⟩
    have he : atom j (g j * s * (g j)⁻¹) = g * atom j s * g⁻¹ := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [Pi.mul_apply, Pi.inv_apply, atSelf]
      · simp only [Pi.mul_apply, Pi.inv_apply, atOther _ _ hk, mul_one, mul_inv_cancel]
    rw [← atomEq, he, map_mul, map_mul, map_inv, atomEq, blocks.gen, show groupMap g = w from groupMap.apply_symm_apply _]
  have liftFix (j) (a : (P.Q j).G) (x : B →₀ ℝ) :
      x ∈ PRINTBR.fixSp cs (P.iota j a) ↔ q j x ∈ PRINTBR.fixSp (P.Q j).cs a := by
    rw [HXPRINTBR.mem_fix, HXPRINTBR.mem_fix, ← atomEq]
    have each (k) : q k (σ (groupMap (atom j a)) x) = rep k (atom j a k) (q k x) := pAction (atom j a) k x
    constructor
    · intro h
      have hh := each j
      rw [show σ (groupMap (atom j a)) x = x from h, atSelf] at hh
      exact hh.symm
    · intro h
      apply projExt
      intro k
      rw [each]
      by_cases hk : k = j
      · subst k
        rw [atSelf]
        exact h
      · rw [atOther _ _ hk]
        exact HXPRINTBR.sg_one _ _
  let Z (j : Fin P.r) := X.comap (E j)
  have splitX (x : B →₀ ℝ) : x ∈ X ↔ ∀ j, q j x ∈ Z j := by
    constructor
    · obtain ⟨S,hS,hs⟩ := hX
      intro hx j
      change E j (q j x) ∈ X
      rw [hs] at hx ⊢
      simp only [Submodule.mem_iInf] at hx ⊢
      intro t ht
      obtain ⟨k,a,_,rfl⟩ := reflectBlock _ (hS t ht)
      rw [liftFix]
      by_cases he : k = j
      · subst k
        rw [qE]
        exact (liftFix j a x).mp (hx _ ht)
      · rw [qOther _ _ he]
        exact Submodule.zero_mem _
    · intro h
      exact decomp x ▸ X.sum_mem (fun j _ => h j)
  have flatZ (j : Fin P.r) : P2T1.IsFlat (P.Q j).cs (Z j) := by
    let D := Finset.univ.filter (fun a : (P.Q j).G => (P.Q j).cs.IsReflection a ∧ Z j ≤ PRINTBR.fixSp (P.Q j).cs a)
    refine ⟨D, fun a ha => (Finset.mem_filter.mp ha).2.1, le_antisymm ?_ ?_⟩
    · exact le_iInf fun a => le_iInf fun ha => (Finset.mem_filter.mp ha).2.2
    · intro y hy
      obtain ⟨S, hS, hs⟩ := hX
      change E j y ∈ X
      rw [hs]
      simp only [Submodule.mem_iInf] at hy ⊢
      intro t ht
      obtain ⟨k,a,ha,rfl⟩ := reflectBlock _ (hS _ ht)
      rw [liftFix]
      by_cases he : k = j
      · subst k
        rw [qE]
        apply hy a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ?_⟩)
        intro z hz
        have hx : E j z ∈ X := hz
        rw [hs] at hx
        simp only [Submodule.mem_iInf] at hx
        simpa only [qE] using (liftFix j a (E j z)).mp (hx _ ht)
      · rw [qOther _ _ he]
        exact Submodule.zero_mem _
  have imageType (g : ∀ j, (P.Q j).G) (x : B →₀ ℝ) :
      x ∈ X.map (σ (groupMap g)) ↔ ∀ j, q j x ∈ (Z j).map (rep j (g j)) := by
    constructor
    · rintro ⟨y,hy,rfl⟩ j
      exact ⟨q j y, (splitX y).mp hy j, (pAction g j y).symm⟩
    · intro h
      choose y hy he using h
      let z := ∑ j, E j (y j)
      refine ⟨z, X.sum_mem (fun j _ => hy j), projExt _ _ (fun j => ?_)⟩
      change q j (σ (F18.pelt P g) z) = q j x
      rw [pAction, show q j z = y j from qSum y j, he]
  have testBlock (A : ∀ j, Submodule ℝ ((P.Q j).B →₀ ℝ)) (j) (y : (P.Q j).B →₀ ℝ) :
      (∀ k, q k (E j y) ∈ A k) ↔ y ∈ A j := by
    refine ⟨fun h => qE j y ▸ h j, fun h k => ?_⟩
    by_cases hk : k = j
    · subst k
      rw [qE]
      exact h
    · rw [qOther _ _ hk]
      exact Submodule.zero_mem _
  have compareSub (D : Submodule ℝ (B →₀ ℝ)) (A : ∀ j, Submodule ℝ ((P.Q j).B →₀ ℝ))
      (hd : ∀ x, x ∈ D ↔ ∀ j, q j x ∈ A j) (g : ∀ j, (P.Q j).G) :
      D = X.map (σ (groupMap g)) ↔ ∀ j, A j = (Z j).map (rep j (g j)) := by
    constructor
    · intro he j
      ext y
      exact (testBlock A j y).symm.trans (((hd (E j y)).symm.trans (he ▸ imageType g (E j y))).trans
        (testBlock (fun k => (Z k).map (rep k (g k))) j y))
    · intro he
      ext x
      rw [hd, imageType]
      simp only [he]
  have countPi {A : Type} {D : Fin P.r → Type} (S : Set A) (T : ∀ j, Set (D j)) (f : (∀ j, D j) → A)
      (into : ∀ g, (∀ j, g j ∈ T j) → f g ∈ S)
      (inj : ∀ g h, (∀ j, g j ∈ T j) → (∀ j, h j ∈ T j) → f g = f h → g = h)
      (onto : ∀ x ∈ S, ∃ g, (∀ j, g j ∈ T j) ∧ f g = x) :
      S.ncard = ∏ j, (T j).ncard := by as_aux_lemma =>
    let m (g : ∀ j, T j) : S := ⟨f (fun j => (g j).1), into _ (fun j => (g j).2)⟩
    have hi : Function.Injective m := by
      intro g h eq
      have he := inj _ _ (fun j => (g j).2) (fun j => (h j).2) (congrArg Subtype.val eq)
      exact funext (fun j => Subtype.ext (congrFun he j))
    have ho : Function.Surjective m := by
      rintro ⟨x,hx⟩
      obtain ⟨g,hg,he⟩ := onto x hx
      exact ⟨fun j => ⟨g j,hg j⟩, Subtype.ext he⟩
    exact (Nat.card_congr (Equiv.ofBijective m ⟨hi,ho⟩).symm).trans Nat.card_pi
  have groupCount (S : Set W) (T : ∀ j, Set (P.Q j).G)
      (eq : ∀ g : ∀ j, (P.Q j).G, groupMap g ∈ S ↔ ∀ j, g j ∈ T j) :
      S.ncard = ∏ j, (T j).ncard := by
    apply countPi S T groupMap (fun g => (eq g).mpr) (fun _ _ _ _ e => groupMap.injective e)
    intro w hw
    exact ⟨groupMap.symm w, (eq _).mp (by simpa only [groupMap.apply_symm_apply] using hw), groupMap.apply_symm_apply _⟩
  have normalProd : P2T1.cardN cs X = ∏ j, P2T1.cardN (P.Q j).cs (Z j) := by
    have hn := groupCount {w | X.map (σ w) = X} (fun j => {a | (Z j).map (rep j a) = Z j}) (fun g => by
      change X.map (σ (groupMap g)) = X ↔ ∀ j, (Z j).map (rep j (g j)) = Z j
      simpa only [eq_comm] using compareSub X Z splitX g)
    unfold P2T1.cardN
    exact_mod_cast hn
  have pointProd : P2T1.cardWX cs X = ∏ j, P2T1.cardWX (P.Q j).cs (Z j) := by
    have hp := groupCount {w | ∀ x ∈ X, σ w x = x} (fun j => {a | ∀ y ∈ Z j, rep j a y = y}) (fun g => by
      constructor
      · intro h j y hy
        have he : E j (rep j (g j) y) = E j y :=
          (F49.ProdApiAuxBlock.pelt_act blocks g j y).symm.trans (h _ hy)
        exact (qE j _).symm.trans ((congrArg (q j) he).trans (qE j _))
      · intro h x hx
        exact projExt _ x (fun j => (pAction g j x).trans (h j _ ((splitX x).mp hx j))))
    unfold P2T1.cardWX
    exact_mod_cast hp
  let join (F : ∀ j, Finset ((P.Q j).B →₀ ℝ)) := Finset.univ.biUnion (fun j => (F j).image (E j))
  let part (r : Finset (B →₀ ℝ)) (j : Fin P.r) := (F16.aPos (P.Q j).cs).filter (fun y => E j y ∈ r)
  have memJoin (F) (x) : x ∈ join F ↔ ∃ j y, y ∈ F j ∧ E j y = x := by
    simp only [join, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  have assemble (r : Finset (B →₀ ℝ)) (hr : r ⊆ F16.aPos cs) : join (part r) = r := by
    ext x
    rw [memJoin]
    constructor
    · rintro ⟨j,y,hy,rfl⟩
      exact (Finset.mem_filter.mp hy).2
    · intro h
      obtain ⟨j,y,hy,he⟩ := F49.ProdApiAuxBlock.aPos_cover blocks (hr h)
      have he' : E j y = x := he
      exact ⟨j,y,Finset.mem_filter.mpr ⟨hy,he'.symm ▸ h⟩,he'⟩
  have recover (F) (hF : ∀ j, F j ⊆ F16.aPos (P.Q j).cs) (j) : part (join F) j = F j := by
    ext y
    constructor
    · intro h
      obtain ⟨hy,h⟩ := Finset.mem_filter.mp h
      obtain ⟨k,z,hz,he⟩ := (memJoin _ _).mp h
      have hkj : k = j := F49.ProdApiAuxBlock.block_eq blocks (hF _ hz) he
      subst k
      have eq : z = y := (qE j z).symm.trans ((congrArg (q j) he).trans (qE j y))
      exact eq ▸ hz
    · intro h
      exact Finset.mem_filter.mpr ⟨hF j h, (memJoin _ _).mpr ⟨j,y,h,rfl⟩⟩
  have faceJoin (F) (sub : ∀ j, F j ⊆ F16.aPos (P.Q j).cs) :
      join F ∈ F16.gammaC χ ↔ ∀ j, F j ∈ F16.gammaC (P.Q j).chi := by
    rw [F16.CpfApi.mem_gammaC_iff]
    constructor
    · intro h j
      apply (F16.CpfApi.mem_gammaC_iff _ _).mpr
      refine ⟨sub j, fun y hy z hz hne => (F49.ProdApiAuxBlock.compat_block blocks j y z).mp ?_⟩
      apply h.2 _ ((memJoin _ _).mpr ⟨j,y,hy,rfl⟩) _ ((memJoin _ _).mpr ⟨j,z,hz,rfl⟩)
      exact fun he => hne ((qE j y).symm.trans ((congrArg (q j) he).trans (qE j z)))
    · intro h
      constructor
      · intro x hx
        obtain ⟨j,y,hy,rfl⟩ := (memJoin _ _).mp hx
        exact F49.ProdApiAuxBlock.aPos_mem_block blocks j (sub j hy)
      · intro a ha b hb hab
        obtain ⟨j,y,hy,rfl⟩ := (memJoin _ _).mp ha
        obtain ⟨k,z,hz,rfl⟩ := (memJoin _ _).mp hb
        by_cases he : j = k
        · subst k
          exact (F49.ProdApiAuxBlock.compat_block blocks j y z).mpr
            (((F16.CpfApi.mem_gammaC_iff _ _).mp (h j)).2 _ hy _ hz (fun e => hab (congrArg (E j) e)))
        · exact F49.ProdApiAuxBlock.compat_cross blocks he (sub j hy) z
  let typeOf (r : Finset (B →₀ ℝ)) := (Submodule.span ℝ (r : Set _)).comap (σ (PRINTBR.coxC χ) - LinearMap.id)
  let partType (j : Fin P.r) (r : Finset ((P.Q j).B →₀ ℝ)) :=
    (Submodule.span ℝ (r : Set _)).comap (rep j (PRINTBR.coxC (P.Q j).chi) - LinearMap.id)
  have spanJoin (F) (x : B →₀ ℝ) :
      x ∈ Submodule.span ℝ ((join F : Finset _) : Set _) ↔ ∀ j, q j x ∈ Submodule.span ℝ ((F j : Finset _) : Set _) := by
    constructor
    · intro hx j
      have inc : Submodule.span ℝ ((join F : Finset _) : Set _) ≤
          (Submodule.span ℝ ((F j : Finset _) : Set _)).comap (q j) := by
        apply Submodule.span_le.mpr
        intro z hz
        obtain ⟨k,y,hy,rfl⟩ := (memJoin _ _).mp hz
        change q j (E k y) ∈ Submodule.span ℝ ((F j : Finset _) : Set _)
        by_cases he : j = k
        · subst k
          rw [qE]
          exact Submodule.subset_span hy
        · rw [qOther _ _ he]
          exact Submodule.zero_mem _
      exact inc hx
    · intro h
      rw [← decomp x]
      apply Submodule.sum_mem
      intro j _
      have inc : Submodule.span ℝ ((F j : Finset _) : Set _) ≤
          (Submodule.span ℝ ((join F : Finset _) : Set _)).comap (E j) :=
        Submodule.span_le.mpr (fun y (hy : y ∈ F j) => Submodule.subset_span ((memJoin _ _).mpr ⟨j,y,hy,rfl⟩))
      exact inc (h j)
  have splitType (F) (x) : x ∈ typeOf (join F) ↔ ∀ j, q j x ∈ partType j (F j) := by
    change σ (PRINTBR.coxC χ) x - x ∈ Submodule.span ℝ ((join F : Finset _) : Set _) ↔ _
    rw [spanJoin]
    simp only [map_sub, cAction]
    rfl
  have typeJoin (F) : P2L2.SameType cs X (typeOf (join F)) ↔
      ∀ j, P2L2.SameType (P.Q j).cs (Z j) (partType j (F j)) := by
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨g,rfl⟩ := groupMap.surjective w
      exact fun j => ⟨g j, (compareSub _ _ (splitType F) g).mp hw j⟩
    · intro h
      choose g hg using h
      exact ⟨groupMap g, (compareSub _ _ (splitType F) g).mpr hg⟩
  let faces := {r | r ∈ F16.gammaC χ ∧ P2L2.SameType cs X (typeOf r)}
  let localFaces (j : Fin P.r) := {r | r ∈ F16.gammaC (P.Q j).chi ∧ P2L2.SameType (P.Q j).cs (Z j) (partType j r)}
  have rootProd : faces.ncard = ∏ j, (localFaces j).ncard := by
    refine countPi faces localFaces join ?_ ?_ ?_
    · intro F h
      have hf (j) := (show F j ∈ localFaces j from h j).1
      exact ⟨(faceJoin F (fun j => ((F16.CpfApi.mem_gammaC_iff _ _).mp (hf j)).1)).mpr hf,
        (typeJoin F).mpr (fun j => (h j).2)⟩
    · intro F G hf hg eq
      have valid (A : ∀ j, Finset ((P.Q j).B →₀ ℝ)) (h : ∀ j, A j ∈ localFaces j) (j) : A j ⊆ F16.aPos (P.Q j).cs :=
        ((F16.CpfApi.mem_gammaC_iff _ _).mp (h j).1).1
      exact funext fun j => (recover F (valid F hf) j).symm.trans
        ((congrArg (fun r => part r j) eq).trans (recover G (valid G hg) j))
    · intro r hr
      have eq := assemble r (((F16.CpfApi.mem_gammaC_iff _ _).mp hr.1).1)
      have hv j : part r j ⊆ F16.aPos (P.Q j).cs := Finset.filter_subset _ _
      exact ⟨part r, fun j => ⟨(faceJoin _ hv).mp (eq.symm ▸ hr.1) j, (typeJoin _).mp (eq.symm ▸ hr.2) j⟩, eq⟩
  let D (j : Fin P.r) := P2L1F.reflsOf (P.Q j).cs (⊥ : Submodule ℝ ((P.Q j).B →₀ ℝ))
  let C (j : Fin P.r) := P.iota j '' D j
  have mapsRefl (j) (a : (P.Q j).G) (ha : a ∈ D j) : P.iota j a ∈ P2L1F.reflsOf cs ⊥ := by
    obtain ⟨w,b,rfl⟩ := ha.1
    rw [map_mul, map_mul, map_inv, blocks.gen]
    exact ⟨(cs.isReflection_simple _).conj _, bot_le⟩
  have cross (j k : Fin P.r) (ne : j ≠ k) (a : (P.Q j).G) (b : (P.Q k).G) :
      P.iota j a * P.iota k b = P.iota k b * P.iota j a := by
    rw [← atomEq, ← atomEq, ← map_mul, ← map_mul]
    apply congrArg groupMap
    funext l
    by_cases e : l = j
    · subst l
      simp only [Pi.mul_apply, atOther _ _ ne, one_mul, mul_one]
    · simp only [Pi.mul_apply, atOther _ _ e, one_mul, mul_one]
  have chainMem (j) {x y : W} (e : Relation.EqvGen (P2L1F.linked cs ⊥) x y) : x ∈ C j ↔ y ∈ C j := by
    have step {s t} (h : P2L1F.linked cs ⊥ s t) (hs : s ∈ C j) : t ∈ C j := by
      obtain ⟨a,ha,rfl⟩ := hs
      obtain ⟨k,b,hb,rfl⟩ := reflectBlock t h.2.1.1
      by_cases ne : j = k
      · subst k
        exact ⟨b,⟨hb,bot_le⟩,rfl⟩
      · exact (h.2.2 (cross j k ne a b)).elim
    induction e with
    | rel x y h => exact ⟨step h, step ⟨h.2.1,h.1,Ne.symm h.2.2⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have classEq (j) (a : (P.Q j).G) (ha : a ∈ D j) :
      C j = {t | t ∈ P2L1F.reflsOf cs ⊥ ∧ Relation.EqvGen (P2L1F.linked cs ⊥) (P.iota j a) t} := by
    let s := (P.Q j).cs
    obtain ⟨u,_,hu⟩ := HXP2C2AAux.all_reflections_component s (P.Q j).irr
    have conn (b : (P.Q j).G) (hb : b ∈ D j) : Relation.EqvGen (P2L1F.linked s ⊥) u b :=
      (show b ∈ {c | c ∈ P2L1F.reflsOf s ⊥ ∧ Relation.EqvGen (P2L1F.linked s ⊥) u c} from hu ▸ hb).2
    have transConn {p q : (P.Q j).G} (e : Relation.EqvGen (P2L1F.linked s ⊥) p q) :
        Relation.EqvGen (P2L1F.linked cs ⊥) (P.iota j p) (P.iota j q) := by
      induction e with
      | rel x y h =>
        refine .rel _ _ ⟨mapsRefl _ _ h.1,mapsRefl _ _ h.2.1,?_⟩
        rw [← map_mul, ← map_mul]
        exact (iInj j).ne h.2.2
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
    ext t
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨mapsRefl _ _ hb, transConn (.trans _ _ _ (.symm _ _ (conn a ha)) (conn b hb))⟩
    · intro h
      exact (chainMem _ h.2).mp ⟨a,ha,rfl⟩
  have representative (j : Fin P.r) : ∃ b : (P.Q j).B, (P.Q j).cs.simple b ∈ D j :=
    ⟨(P.Q j).irr.1.some, (P.Q j).cs.isReflection_simple _, bot_le⟩
  have component (j) : P2L1F.IsComp cs ⊥ (C j) := by
    obtain ⟨b,hb⟩ := representative j
    exact ⟨_, mapsRefl j _ hb, classEq j _ hb⟩
  have allComp (S : Set W) : P2L1F.IsComp cs ⊥ S ↔ S ∈ Finset.univ.image C := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨j,a,ha,rfl⟩ := reflectBlock t ht.1
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,classEq j a ⟨ha,bot_le⟩⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact component j
  have injC : Function.Injective C := by
    intro j k eq
    by_contra ne
    obtain ⟨b,hb⟩ := representative j
    obtain ⟨a,_,ea⟩ := (show P.iota j ((P.Q j).cs.simple b) ∈ C k from eq ▸ ⟨_,hb,rfl⟩)
    rw [← atomEq, ← atomEq] at ea
    have ec := congrFun (groupMap.injective ea) j
    rw [atOther _ _ ne, atSelf] at ec
    have el := congrArg (P.Q j).cs.length ec
    simp only [CoxeterSystem.length_one,CoxeterSystem.length_simple] at el
    exact Nat.zero_ne_one el
  let lift (j : Fin P.r) (A : Submodule ℝ ((P.Q j).B →₀ ℝ)) := A.comap (q j)
  let ν' (j : Fin P.r) (_ : Set (P.Q j).G) (A B : Submodule ℝ ((P.Q j).B →₀ ℝ)) := ν (C j) (lift j A) (lift j B)
  have factorData (j : Fin P.r) :
      P2L1F.IsMobiusC (P.Q j).cs (D j) (ν' j (D j)) ∧
      (-1 : ℚ) ^ P2L1F.dimXC cs (C j) X * P2L1F.chiC cs (C j) (ν (C j)) (P2L1F.PC cs (C j) X) (-(1 + P2L1F.coxNumC cs (C j))) =
      (-1 : ℚ) ^ P2L1F.dimXC (P.Q j).cs (D j) (Z j) *
        P2L1F.chiC (P.Q j).cs (D j) (ν' j (D j)) (P2L1F.PC (P.Q j).cs (D j) (Z j)) (-(1 + P2L1F.coxNumC (P.Q j).cs (D j))) := by
    have surj : Function.Surjective (q j) := fun y => ⟨E j y,qE j y⟩
    have order (A B) : lift j A ≤ lift j B ↔ A ≤ B := Submodule.comap_le_comap_iff_of_surjective surj
    let d := Module.finrank ℝ (LinearMap.ker (q j))
    have size : Fintype.card B = Fintype.card (P.Q j).B + d := by
      have h := (q j).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_finsupp_self, Module.finrank_finsupp_self] at h
      exact h.symm
    have rank (A) : Module.finrank ℝ (lift j A) = Module.finrank ℝ A + d := by
      let p := lift j A
      let f := (q j).domRestrict p
      have hr : LinearMap.range f = A := (LinearMap.range_domRestrict p (q j)).trans (Submodule.map_comap_eq_of_surjective surj A)
      have hk : (LinearMap.ker f).map p.subtype = LinearMap.ker (q j) := by
        rw [show LinearMap.ker f = (LinearMap.ker (q j)).comap p.subtype from rfl,
          Submodule.map_comap_subtype, inf_of_le_right (LinearMap.ker_le_comap _)]
      have h := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := ↥p) (V₂ := (P.Q j).B →₀ ℝ) f
      rw [hr, ← Submodule.finrank_map_subtype_eq p (LinearMap.ker f), hk] at h
      exact h.symm
    have inter (S : Set (P.Q j).G) : P2L1F.interH cs (P.iota j '' S) = lift j (P2L1F.interH (P.Q j).cs S) := by
      ext x
      change x ∈ P2L1F.interH cs (P.iota j '' S) ↔ q j x ∈ P2L1F.interH (P.Q j).cs S
      simp only [P2L1F.interH, Submodule.mem_iInf, Set.forall_mem_image, liftFix]
    have fixed (a : (P.Q j).G) : X ≤ PRINTBR.fixSp cs (P.iota j a) ↔ Z j ≤ PRINTBR.fixSp (P.Q j).cs a := by
      refine ⟨fun h y hy => ?_, fun h x hx => (liftFix _ _ _).mpr (h ((splitX x).mp hx j))⟩
      simpa only [qE] using (liftFix j a (E j y)).mp (h hy)
    have pc (S : Set (P.Q j).G) : P2L1F.PC cs (P.iota j '' S) X = lift j (P2L1F.PC (P.Q j).cs S (Z j)) := by
      have hs : {t | t ∈ P.iota j '' S ∧ X ≤ PRINTBR.fixSp cs t} =
          P.iota j '' {a | a ∈ S ∧ Z j ≤ PRINTBR.fixSp (P.Q j).cs a} := by
        ext t
        exact ⟨fun ⟨⟨a,ha,he⟩,ht⟩ => ⟨a,⟨ha,(fixed a).mp (he.symm ▸ ht)⟩,he⟩,
          fun ⟨a,⟨ha,hf⟩,he⟩ => ⟨⟨a,ha,he⟩,he ▸ (fixed a).mpr hf⟩⟩
      rw [P2L1F.PC, hs, inter, P2L1F.PC]
    exact HXP2C2AAux.component_factor_transport cs (P.Q j).cs (P.iota j) (iInj j) (lift j) order d size rank
      inter X (Z j) pc (D j) (ν (C j)) (hν _ (component j))
  let factor (j : Fin P.r) := (-1 : ℚ) ^ P2L1F.dimXC (P.Q j).cs (D j) (Z j) *
    P2L1F.chiC (P.Q j).cs (D j) (ν' j (D j)) (P2L1F.PC (P.Q j).cs (D j) (Z j)) (-(1 + P2L1F.coxNumC (P.Q j).cs (D j)))
  have each (j) : (P2T1.cardN (P.Q j).cs (Z j) : ℚ) * ((localFaces j).ncard : ℚ) =
      (P2T1.cardWX (P.Q j).cs (Z j) : ℚ) * factor j := by
    obtain ⟨hc,hm,hw⟩ := irreducible_component_weight (P.Q j).cs (P.Q j).chi (P.Q j).irr (ν' j) (flatZ j)
    have eInj : Function.Injective (E j) := fun x y e => (qE j x).symm.trans ((congrArg (q j) e).trans (qE j y))
    have dimLe := ((Submodule.equivMapOfInjective (E j) eInj (Z j)).finrank_eq).trans_le
      (Submodule.finrank_mono (show (Z j).map (E j) ≤ X from Submodule.map_comap_le (E j) X))
    have he := oneFace (P.Q j).cs (P.Q j).chi (P.Q j).irr (ν' j (D j)) (hm.mp (factorData j).1) _ (flatZ j) (dimLe.trans hbound)
    rw [root_face_count (P.Q j).cs (P.Q j).chi (P.Q j).irr] at he
    rw [finprod_cond_eq_prod_of_cond_iff _ (fun {S} _ => (hc S).trans Finset.mem_singleton.symm),
      Finset.prod_singleton] at hw
    change factor j = _ at hw
    rw [← hw] at he
    exact (mul_comm _ _).trans (he.trans (mul_comm _ _))
  have weights : weightAt(cs,ν,X) = ∏ j, factor j := by
    rw [finprod_cond_eq_prod_of_cond_iff _ (fun {S} _ => allComp S), Finset.prod_image injC.injOn]
    exact Finset.prod_congr rfl fun j _ => (factorData j).2
  change (P2T1.cardN cs X : ℚ) * (faces.ncard : ℚ) = (P2T1.cardWX cs X : ℚ) * weightAt(cs,ν,X)
  rw [normalProd, pointProd, rootProd, weights]
  simp only [Int.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => each j

/-- The all-face clause of Theorem 1 at one suffices for the line recursion. -/
private theorem cor2_of_irreducible_face_count
    (oneFace : ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
      ∀ X, P2T1.IsFlat cs X →
        (P2L3.Fall cs χ X 1 : ℚ) * (P2T1.cardN cs X : ℚ) =
          ((-1 : ℚ) ^ Module.finrank ℝ X * (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℚ)) *
          (P2T1.cardWX cs X : ℚ)) : P2C2.COR2 := by
  apply HXP2C2AAux.cor2_of_component_face_evaluation
  intro B W _ _ _ _ _ M cs χ ν hν X hX
  apply product_root_evaluation (Module.finrank ℝ X) _ cs χ ν hν X hX le_rfl
  intro I G _ _ _ _ _ M' s c hirr μ hμ Z hZ _
  exact oneFace s c hirr μ hμ Z hZ

private theorem exists_component_mobius {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (C : Set W) : ∃ η, P2L1F.IsMobiusC cs C η := by
  classical
  let S : Set (Submodule ℝ (B →₀ ℝ)) := {A | P2L1F.IsCFlat cs C A}
  have finite : S.Finite := by
    apply (Set.finite_range (fun A : Finset W => P2L1F.interH cs (A : Set W))).subset
    rintro _ ⟨A,_,rfl⟩
    exact ⟨A,rfl⟩
  let _ : Fintype S := finite.fintype
  let _ : LocallyFiniteOrder S := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  let η (A B : Submodule ℝ (B →₀ ℝ)) := if hA : A ∈ S then if hB : B ∈ S then
    IncidenceAlgebra.mu ℤ (⟨B,hB⟩ : S) (⟨A,hA⟩ : S) else 0 else 0
  have value (a b : S) : η a.1 b.1 = IncidenceAlgebra.mu ℤ b a := by simp [η,a.property,b.property]
  refine ⟨η, fun A hA => (value ⟨A,hA⟩ ⟨A,hA⟩).trans (IncidenceAlgebra.mu_self _), ?_⟩
  intro P Q hP hQ _ hne
  let a : S := ⟨P,hP⟩
  let b : S := ⟨Q,hQ⟩
  let I := Finset.Icc b a
  have mem (Z : Submodule ℝ (B →₀ ℝ)) :
      P2L1F.IsCFlat cs C Z ∧ Q ≤ Z ∧ Z ≤ P ↔ Z ∈ I.image Subtype.val := by
    constructor
    · rintro ⟨hZ,h1,h2⟩
      exact Finset.mem_image.mpr ⟨⟨Z,hZ⟩,Finset.mem_Icc.mpr ⟨h1,h2⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have hz' : b ≤ z ∧ z ≤ a := Finset.mem_Icc.mp (show z ∈ Finset.Icc b a from hz)
      exact ⟨z.property,hz'⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => mem Z), Finset.sum_image Subtype.val_injective.injOn]
  change (∑ z ∈ Finset.Icc b a, η a.1 z.1) = 0
  simp only [value,IncidenceAlgebra.sum_Icc_mu_left, ite_eq_right (show b ≠ a from fun he => hne (congrArg Subtype.val he))]

private theorem face_evaluation_bot {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (hμ : P2T1.IsMobius cs μ) :
    wordEvalAt(cs,χ,μ,(⊥ : Submodule ℝ (B →₀ ℝ))) := by
  classical
  let fs := {f : Finset (Fin (P2L2.word χ 1).length) | P2L2.IsFace χ 1 f ∧ P2L2.SameType cs ⊥
    (PRINTBR.fixSp cs ((P2L2.prodL χ 1 f)⁻¹ * PRINTBR.coxC χ))}
  have pe : P2L2.prodL χ 1 ∅ = 1 := by simp [P2L2.prodL]
  have h1 : PRINTBR.reflLen cs (1 : W) = 0 := (F48.RlApi.reflLength_eq_zero_iff cs 1).mpr rfl
  have empty : ∅ ∈ fs := by
    refine ⟨⟨?_,?_⟩,1,?_⟩
    · rw [pe,h1,Finset.card_empty]
    · change PRINTBR.reflLen cs (P2L2.prodL χ 1 ∅) + PRINTBR.reflLen cs ((P2L2.prodL χ 1 ∅)⁻¹ * PRINTBR.coxC χ) = _
      simp [pe,h1]
    · simp only [pe, inv_one, one_mul, HXPRINTBR.fix_c_bot, Submodule.map_bot]
  have fsingle : fs = {∅} := by
    ext f
    rw [Set.mem_singleton_iff]
    exact ⟨fun hf => Finset.card_eq_zero.mp (by simpa only [finrank_bot] using wordFace_card cs χ ⊥ 1 hf),
      fun he => he.symm ▸ empty⟩
  have count : P2L3.Fall cs χ ⊥ 1 = 1 := by change fs.ncard = 1; rw [fsingle, Set.ncard_singleton]
  have stab : P2T1.cardN cs ⊥ = P2T1.cardWX cs ⊥ := by simp [P2T1.cardN,P2T1.cardWX,Submodule.mem_bot]
  have flat := isFlat_bot cs χ
  have onlyBot (Z : Submodule ℝ (B →₀ ℝ)) : P2T1.IsFlat cs Z ∧ Z ≤ ⊥ ↔ Z ∈ ({⊥} : Finset _) := by
    rw [Finset.mem_singleton,le_bot_iff]
    exact ⟨And.right,fun h => ⟨h.symm ▸ flat,h⟩⟩
  have chi (t : ℤ) : P2T1.chiX cs μ ⊥ t = 1 := by
    rw [P2T1.chiX, finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => onlyBot Z),
      Finset.sum_singleton, finrank_bot, pow_zero, mul_one, hμ.1 _ flat]
  simp only [count,stab,chi,finrank_bot,pow_zero,Nat.cast_one,Int.cast_one,one_mul]

private theorem face_evaluation_up_to (k : ℕ)
    (recursion : ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
      ∀ (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
      (∀ Y C, P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)) →
      ∀ X, P2T1.IsFlat cs X → 1 ≤ Module.finrank ℝ X → Module.finrank ℝ X ≤ k →
        (Module.finrank ℝ X : ℚ) * ((-1 : ℚ)^Module.finrank ℝ X *
          (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ)-1) : ℚ)) = ((P2L2.hC χ : ℚ)+2) * linesWeightAt(cs,ν,X)) :
    ∀ n, n ≤ k → ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
      ∀ X, P2T1.IsFlat cs X → Module.finrank ℝ X = n → wordEvalAt(cs,χ,μ,X) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro nk B W _ _ _ _ _ M cs χ hirr μ hμ X hX dimX
    by_cases zero : n = 0
    · rw [Submodule.finrank_eq_zero.mp (dimX.trans zero)]
      exact face_evaluation_bot cs χ μ hμ
    choose ν hν using exists_component_mobius cs
    have hv (Y C) (_ : P2T1.IsFlat cs Y) (_ : P2L1F.IsComp cs Y C) := hν C
    have hp := parabolic_endpoint_count cs χ hirr ν hv X hX (by
      intro I G _ _ _ _ _ M' s c η hη Z hZ hz
      refine product_root_evaluation (Module.finrank ℝ Z) ?_ s c η hη Z hZ le_rfl
      intro I' G' _ _ _ _ _ M'' s' c' hi μ' hμ' T hT ht
      have lt : Module.finrank ℝ T < n := (ht.trans_lt hz).trans_le dimX.le
      exact ih _ lt (lt.le.trans nk) s' c' hi μ' hμ' T hT rfl)
    have hc := recursion cs χ hirr μ hμ ν hv X hX (by omega) (dimX.le.trans nk)
    have hr : (2 : ℚ) * ((Module.finrank ℝ X : ℚ) * (P2L3.Fall cs χ X 1 : ℚ)) =
        ((P2L2.hC χ : ℚ) + 2) * (endCountAt(cs,χ,X) : ℚ) := by exact_mod_cast rotation_incidence cs χ hirr X
    have nn : (Module.finrank ℝ X : ℚ) ≠ 0 := by exact_mod_cast (show Module.finrank ℝ X ≠ 0 by omega)
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) nn)
    linear_combination (P2T1.cardN cs X : ℚ) * hr + ((P2L2.hC χ : ℚ) + 2) * hp - 2 * (P2T1.cardWX cs X : ℚ) * hc

private theorem face_evaluation_le_two {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (hμ : P2T1.IsMobius cs μ)
    (X : Submodule ℝ (B →₀ ℝ)) (hX : P2T1.IsFlat cs X) (low : Module.finrank ℝ X ≤ 2) : wordEvalAt(cs,χ,μ,X) := by
  refine face_evaluation_up_to 2 ?_ (Module.finrank ℝ X) low cs χ hirr μ hμ X hX rfl
  intro I G _ _ _ _ _ M' s c hi μ' hμ' ν hν Z hZ hp hz
  by_cases line : Module.finrank ℝ Z = 1
  · exact cor2_line s c hμ' ν hZ line (fun C hn => hν Z C hZ hn)
  · exact cor2_plane s c hi hμ' ν hν hZ (by omega)

theorem cor2_iff_face_count_ge_three : P2C2.COR2 ↔
    ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
      ∀ X, P2T1.IsFlat cs X → 3 ≤ Module.finrank ℝ X → wordEvalAt(cs,χ,μ,X) := by
  constructor
  · intro h B W _ _ _ _ _ M cs χ hirr μ hμ X hX _
    refine face_evaluation_up_to (Module.finrank ℝ X) ?_ _ le_rfl cs χ hirr μ hμ X hX rfl
    intro I G _ _ _ _ _ M' s c hi μ' hμ' ν hν Z hZ hp _
    exact h I G M' s c hi μ' hμ' ν hν Z hZ hp
  · intro high
    apply cor2_of_irreducible_face_count
    intro B W _ _ _ _ _ M cs χ hirr μ hμ X hX
    by_cases low : Module.finrank ℝ X ≤ 2
    · exact face_evaluation_le_two cs χ hirr μ hμ X hX low
    · exact high cs χ hirr μ hμ X hX (by omega)

end HXP2C2AAux

theorem P2C2A.unitProof_P2C2A : P2C2A.UNIT_P2C2A := by
  intro hT
  apply HXP2C2AAux.cor2_iff_face_count_ge_three.mpr
  intro B W _ _ _ _ _ M cs χ hirr μ hμ X hX _
  have h := (hT B W M cs χ hirr μ hμ X hX 1 le_rfl).2.1
  simp only [Nat.cast_one, one_mul] at h
  exact_mod_cast h
