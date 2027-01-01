/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1signrs
public import Library.Steps.P1c46l

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L33X

open F1 F16 FUSS P1OF

open Classical in
/-- **Lemma 3.3 of the earlier paper on shellings**: a free label has position at most `h`; a free positive label has colour `1`. -/
def L33X : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → ∀ a ∈ C, a ∉ Dset χ m ρ C →
        pos χ m a ≤ χ.order ∧ (a.1 ∈ positiveRoots cs → a.2 = 1)

def UNIT_P1L33X : Prop := L33X

end P1L33X

namespace HXP1SIGNAux

namespace L33XAux

open Foundation
open F1 _root_.F16 F18 _root_.HXRF FUSS P1OF

private theorem bool_aux (x : Bool) (P : Prop) [Decidable P] :
    ((!x) = false ↔ P) ↔ x = decide P := by
  cases x <;> by_cases h : P <;> simp [h]

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- a label of a face that cannot be exchanged for a label of smaller
position (`Min`) and is a positive label `(b, c)`, `1 ≤ c ≤ m`, has colour `c = 1`. -/
theorem colOne (Q : F18.CoxFactor) (m : ℕ) (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ))
    (x : (Q.B →₀ ℝ) × ℕ), HXFUSS.Face Q m d C → x ∈ C → HXFUSS.pos Q d x = N → HXFUSS.Min Q m d C x →
      1 ≤ x.2 → x.2 ≤ m → x.2 = 1 := by
  induction N with
  | zero =>
    intro d C x hC hx hN _ h1 _
    have := (HXFUSS.pos_zero Q m (hC.1 x hx)).1 hN
    omega
  | succ N ih =>
    intro d C x hC hx hN hmin h1 h2
    have h0 : x.2 ≠ 0 := by omega
    rcases HXFUSS.lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, hc1, hc2, rfl⟩ |
        ⟨b, c, hb, hf, hc1, hc2, rfl⟩
    · exact (h0 rfl).elim
    · dsimp only at h1 h2 ⊢
      by_contra hne
      have hHx : HXFUSS.H Q m d (simpleRoot j, c) = (simpleRoot j, c - 1) := HXFUSS.H_fst Q m hj hc1
      have hF' := (HXFUSS.face_H Q m hC.1).1 hC
      obtain ⟨g, hg, hgo, hgn⟩ := HXFUSS.wall Q m hF' (Finset.mem_image_of_mem _ hx)
      have hpos := HXFUSS.sign Q m hm _ (!d) _ _ g hF' (Finset.mem_image_of_mem _ hx) rfl
        (HXFUSS.min_H Q m hC hx h0 hmin) hg hgo hgn
      have hj' : Q.chi.colour j = !d := by
        cases hcj : Q.chi.colour j <;> cases d <;> simp_all
      rw [hHx, HXFUSS.vec_snd Q m hj' (show 1 ≤ c - 1 by omega) (show c - 1 ≤ m by omega)] at hpos
      have := hg.2 j
      linarith
    · dsimp only at h1 h2 ⊢
      have hHx : HXFUSS.H Q m d (b, c) = (HXFUSS.col Q (!d) b, c) := HXFUSS.H_ord Q m hf hc1
      have hp := HXFUSS.pos_H Q m (hC.1 _ hx) h0
      have hres := ih (!d) _ _ ((HXFUSS.face_H Q m hC.1).1 hC) (Finset.mem_image_of_mem _ hx)
        (by omega) (HXFUSS.min_H Q m hC hx h0 hmin) (by rw [hHx]; exact hc1) (by rw [hHx]; exact hc2)
      rw [hHx] at hres
      exact hres

theorem l33x : P1L33X.L33X := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ C hC k hk hfree
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (Swap.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, HXFUSS.Cod Q m a (HXFUSS.code Q m a) := fun a ha => (HXFUSS.mem_labels Q m hm).1 ha
  -- step (1): clusters and coded faces
  have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) ∧
      Set.InjOn (HXFUSS.code Q m) ↑D ∧ (D.image (HXFUSS.code Q m)).card = Fintype.card Q.B := by
    intro D hD
    have h := hD.1
    rw [Swap.gammaP_eq_gammaM_swap] at h
    have h' : D ∈ gammaM Q.chi m := h
    obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 h'
    have hinj : Set.InjOn (HXFUSS.code Q m) ↑D := by
      intro a ha b hb he
      exact HXFUSS.cod_inj Q m (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
    refine ⟨hlab, hface, hinj, ?_⟩
    rw [Finset.card_image_of_injOn hinj]
    exact hD.2
  have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
      HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) → D.card = Fintype.card B → IsCl χ m D := by
    intro D hl hF hc
    refine ⟨?_, hc⟩
    rw [Swap.gammaP_eq_gammaM_swap]
    show D ∈ gammaM Q.chi m
    exact (HXFUSS.mem_gamma Q m hm).2 ⟨hl, hF⟩
  -- step (2): positions
  have hord : Q.chi.order = χ.order := by
    show orderOf ((Swap.swapC χ).prod true * (Swap.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [Swap.swapC_prod, Swap.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  have hhh : HXFUSS.hh Q = χ.order := hord
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := Swap.swapC_prod χ e
      rw [h1, h2, h3, ih, Bool.not_not]
  have halt' : ∀ k : ℕ, (RSIDE.alt Q false k : W) = altProd (χ.prod true) (χ.prod false) k := fun k => halt k false
  have hgrp : ∀ (s : ℕ) (i : B), HXRF.grp Q (RSIDE.uw Q F16.Refl.S (s - 1)) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) := by
    intro s i
    show CoxeterSystem.geometricRepresentation cs (RSIDE.alt Q false (s - 1)) (simpleRoot i) = _
    rw [halt']
  have hslAux : ∀ (s : ℕ) (i : B) (b : B →₀ ℝ), 1 ≤ s → s ≤ χ.order →
      (RSIDE.InSlice Q F16.Refl.S s i b ↔ (χ.colour i = decide (s % 2 = 1) ∧
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) = b)) := by
    intro s i b h1 h2
    unfold RSIDE.InSlice
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, -, hJ, hb⟩ | ⟨h0, -⟩)
      · omega
      · refine ⟨(bool_aux _ _).1 (hJ : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩
        rw [hb, hgrp]
      · rw [hord] at h0
        omega
    · rintro ⟨hc, hb⟩
      refine Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, ((bool_aux _ _).2 hc : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩)
      rw [← hb, hgrp]
  have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = HXFUSS.slc Q true b := by
    intro b hb
    obtain ⟨h1, h2, i, hi⟩ := HXFUSS.slc_spec Q hb true
    have hU := (SLC.unitProof_SLC.1 Q (HXFUSS.Fr true)).2.2.2.2
    have h2' : HXFUSS.slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
    have hmem : InSlice χ (HXFUSS.slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
    have hset : {s | InSlice χ s b} = {HXFUSS.slc Q true b} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs1, hs2, j, hj⟩
        exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
      · rintro rfl
        exact hmem
    unfold sliceOf
    rw [hset, csInf_singleton]
  have hposb : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → P1OF.pos χ m a = HXFUSS.pos Q true (HXFUSS.code Q m a) := by
    intro a ha
    rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
    · rw [hx]
      have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => HXFUSS.neg_not_pos Q i (by rw [← hi]; exact h1)
      unfold P1OF.pos HXFUSS.pos
      rw [if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi), if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi),
        if_neg (by omega), hslice a.1 h1, hhh]
    · rw [hx]
      have hχ : χ.colour i = false := by
        have h : (!χ.colour i) = true := hi
        revert h
        cases χ.colour i <;> simp
      have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [if_pos e1]
      simp
    · rw [hx]
      have hχ : χ.colour j = true := by
        have h : (!χ.colour j) ≠ true := hj
        revert h
        cases χ.colour j <;> simp
      have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
        rintro ⟨i', hi', he⟩
        have hji := HXFUSS.simple_inj Q (neg_injective he)
        rw [hji] at hχ
        simp [hχ] at hi'
      have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [if_neg e1, if_pos e2, if_neg (by omega), HXFUSS.slc_fst Q hj, hhh, Nat.add_sub_cancel]
      ring
  obtain ⟨hlabD, hfaceD, hinjD, hcardD⟩ := hclD C hC
  have hmin : HXFUSS.Min Q m true (C.image (HXFUSS.code Q m)) (HXFUSS.code Q m k) := by
    intro l hl hlD hlt hF
    obtain ⟨a, hcl⟩ : ∃ a, HXFUSS.Cod Q m a l := ⟨_, HXFUSS.icode_cod Q m hl⟩
    have hcl' : HXFUSS.code Q m a = l := HXFUSS.cod_code Q m hcl
    have haL : a ∈ labelsM cs m := (HXFUSS.mem_labels Q m hm).2 (by rw [hcl']; exact hcl)
    have hkL : k ∈ labelsM cs m := hlabD k hk
    have hpa := hposb a (by rw [hcl']; exact hcl)
    have hpk := hposb k (hcodL k hkL)
    have hpos' : P1OF.pos χ m a < P1OF.pos χ m k := by rw [hpa, hpk, hcl']; exact hlt
    have haD : a ∉ C.erase k := fun h =>
      hlD (by rw [← hcl']; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h))
    have hmine : IsCl χ m (insert a (C.erase k)) := by
      refine hclI _ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact haL
        · exact hlabD b (Finset.mem_of_mem_erase hb)
      · have heq : (insert a (C.erase k)).image (HXFUSS.code Q m) =
            insert l ((C.image (HXFUSS.code Q m)).erase (HXFUSS.code Q m k)) := by
          rw [Finset.image_insert, hcl']
          congr 1
          ext y
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨b, ⟨hbk, hb⟩, rfl⟩
            exact ⟨fun h => hbk (hinjD hb hk h), b, hb, rfl⟩
          · rintro ⟨hyk, b, hb, rfl⟩
            exact ⟨b, ⟨fun h => hyk (by rw [h]), hb⟩, rfl⟩
        rw [heq]
        convert hF using 2
      · have hpos : 0 < C.card := Finset.card_pos.2 ⟨k, hk⟩
        have hDc := hC.2
        rw [Finset.card_insert_of_notMem haD, Finset.card_erase_of_mem hk]
        omega
    apply no_earlier_exchange hρ hC hk hfree haL hpos'
    convert hmine
  have hkL : k ∈ labelsM cs m := hlabD k hk
  have hmemc : HXFUSS.code Q m k ∈ C.image (HXFUSS.code Q m) := Finset.mem_image_of_mem _ hk
  have hpk := hposb k (hcodL k hkL)
  rcases hcodL k hkL with ⟨hp, h1, h2, he⟩ | ⟨i, hi, ha, he⟩ | ⟨j, hj, ha, he⟩
  · have hc1 : k.2 = 1 := by
      have := colOne Q m hm _ true _ _ hfaceD hmemc rfl hmin (by rw [he]; exact h1) (by rw [he]; exact h2)
      rwa [he] at this
    refine ⟨?_, fun _ => hc1⟩
    have hn : ∀ i, k.1 ≠ -simpleRoot i := fun i hi => HXFUSS.neg_not_pos Q i (by rw [← hi]; exact hp)
    unfold P1OF.pos
    rw [if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi), if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi), hc1,
      hslice k.1 hp]
    simp only [Nat.sub_self, zero_mul, add_zero]
    rw [← hhh]
    exact (HXFUSS.slc_spec Q hp true).2.1
  · refine ⟨?_, fun hpos => ?_⟩
    · rw [hpk, (HXFUSS.pos_zero Q m (hfaceD.1 _ hmemc)).2 (by rw [he])]
      exact Nat.zero_le _
    · rw [ha] at hpos
      exact (HXFUSS.neg_not_pos Q i hpos).elim
  · exact absurd (Or.inl (by rw [he]) : HXFUSS.Bad Q m true (HXFUSS.code Q m k))
      (HXFUSS.min_good Q m hm hfaceD hmemc hmin)

end L33XAux

end HXP1SIGNAux

theorem P1L33X.unitProof_P1L33X : P1L33X.UNIT_P1L33X := HXP1SIGNAux.L33XAux.l33x
