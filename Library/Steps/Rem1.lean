/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.Steps.P1ex22
public import Mathlib
public import Library.Steps.P1conn
public import Library.Steps.P1appa
public import Library.Steps.P1t63np
public import Library.Steps.P1ex22
public import Library.Steps.L85nonsplit
public import Library.Steps.P1lift
public import Library.Steps.D2first
public import Library.Steps.L93prod
public import Library.Steps.P1c75ars
public import Library.Steps.P1topk
public import Library.Steps.P1red14
public import Library.Steps.P7tab1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section PartA

open F1 F16 FUSS P1OF

namespace REM1

def FIRST : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      (∃! C, IsFirst χ m ρ C ∅) ∧
      ∀ C, IsFirst χ m ρ C ∅ →
        Dset χ m ρ C = ∅ ∧
        Set.BijOn (wallR cs (lamL χ) C) ↑C (Set.range (simpleRoot : B → B →₀ ℝ)) ∧
        ∀ z : W, ∀ k, k ∈ Tset cs χ m ρ C z ↔
          k ∈ C ∧ ∃ i, wallR cs (lamL χ) C k = simpleRoot i ∧ cs.length (z * cs.simple i) < cs.length z

/-- `|Π(f)| = n - |f|`, `W_∅ = W`, a simple root in `Φ⁺(f)` is in `Π(f)`. -/
def PIF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ f ∈ gammaP χ m, (PiF cs χ f).Finite ∧ (PiF cs χ f).ncard + f.card = Fintype.card B) ∧
      (∀ w : W, w ∈ P1C53B.WF cs χ ∅) ∧
      ∀ (f : Finset ((B →₀ ℝ) × ℕ)) (i : B), simpleRoot i ∈ PhiP cs χ f → simpleRoot i ∈ PiF cs χ f

end REM1

namespace HXREM1Aux

set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem memf {A : Type} {p : A → Prop} {d : DecidablePred p} {s : Finset A} {a : A} :
    a ∈ @Finset.filter A p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem memu {A : Type} {d : DecidableEq A} {s t : Finset A} {a : A} :
    a ∈ @Union.union (Finset A) (@Finset.instUnion A d) s t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

theorem mem_dset {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} {C : Finset ((B →₀ ℝ) × ℕ)} {k} :
    k ∈ Dset χ m ρ C ↔ k ∈ C ∧ ∃ C', IsCl χ m C' ∧ C.erase k ⊆ C' ∧ lexLt ρ C' C := by
  unfold Dset; rw [memf]
  constructor
  · rintro ⟨h, C', a, b, c⟩; exact ⟨h, C', a, by convert b, c⟩
  · rintro ⟨h, C', a, b, c⟩; exact ⟨h, C', a, by convert b, c⟩

theorem mem_tset {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} {C : Finset ((B →₀ ℝ) × ℕ)} {z : W} {k} :
    k ∈ Tset cs χ m ρ C z ↔ k ∈ Dset χ m ρ C ∨ k ∈ C ∧
      IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (wallR cs (lamL χ) C k)) := by
  classical
  unfold Tset; rw [memu, memf]

theorem neg_iff_len (z : W) (i : B) :
    IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (simpleRoot i)) ↔
      cs.length (z * cs.simple i) < cs.length z := by
  have hneg : CoxeterSystem.geometricRepresentation cs (z * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs z (simpleRoot i) := by
    rw [Glue.geometricRepresentation_mul_apply, HXP1L41Aux.Bridge.geometricRepresentation_simple_simpleRoot, map_neg]
  have hroot : CoxeterSystem.geometricRepresentation cs z (simpleRoot i) ∈ roots cs := ⟨z, i, rfl⟩
  have hroot' : CoxeterSystem.geometricRepresentation cs (z * cs.simple i) (simpleRoot i) ∈ roots cs := ⟨_, i, rfl⟩
  constructor
  · intro h
    by_contra hl
    have hlt : cs.length z < cs.length (z * cs.simple i) := by
      have := cs.length_mul_simple_ne z i
      omega
    have h1 := Glue.nonneg_of_length_lt cs z i hlt
    refine HXP1L41Aux.Bridge.root_ne_zero cs hroot (Finsupp.ext fun l => le_antisymm ?_ (h1 l))
    have := h.2 l
    simpa using this
  · intro h
    have h1 := Glue.nonneg_of_length_lt cs (z * cs.simple i) i (by simpa [mul_assoc] using h)
    rw [hneg] at h1 hroot'
    exact ⟨hroot', h1⟩

theorem simple_mem_pi (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (i : B)
    (h : simpleRoot i ∈ PhiP cs χ f) : simpleRoot i ∈ PiF cs χ f := by
  refine ⟨h, ?_⟩
  rintro ⟨s, c, hs, hc, he⟩
  have hx0 : ∀ x ∈ s, c x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < c x := lt_of_le_of_ne (hc x hx) (Ne.symm hne)
    have hxp := (hs hx).1.1
    refine (hs hx).2 (HXP1L41Aux.eq_simpleRoot_of_support cs hxp.1 hxp.2 i fun l hl => ?_)
    have h0 : (∑ y ∈ s, c y • y) l = 0 := by
      rw [← he]; exact HXP1L41Aux.simpleRoot_apply_of_ne hl
    rw [Finsupp.finsetSum_apply] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => by
      simpa using mul_nonneg (hc y hy) ((hs hy).1.1.2 l))).1 h0 x hx
    simpa [hne] using h1
  have : simpleRoot i = (0 : B →₀ ℝ) := by
    rw [he]; exact Finset.sum_eq_zero fun x hx => by rw [hx0 x hx, zero_smul]
  exact HXP1L41Aux.Bridge.simpleRoot_ne_zero i this

theorem pi_empty (χ : Bicolouring cs) : PiF cs χ ∅ = Set.range (simpleRoot : B → B →₀ ℝ) := by
  classical
  have hphi : PhiP cs χ ∅ = positiveRoots cs := by ext r; simp [PhiP]
  ext r
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hn
    rw [hphi] at h1
    refine h2 ⟨Finset.univ.image simpleRoot, fun x => if h : ∃ i, x = simpleRoot i then r h.choose else 0, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rw [hphi]
      exact ⟨HXP1L41Aux.simpleRoot_mem_positiveRoots cs i, fun h => hn ⟨i, h⟩⟩
    · intro x _
      dsimp only
      split_ifs
      · exact h1.2 _
      · exact le_rfl
    · rw [Finset.sum_image (fun a _ b _ h => HXP1T51BAux.Half.simple_inj h)]
      refine (HXP1L41Aux.simple_expansion r).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      have h : ∃ j, (simpleRoot i : B →₀ ℝ) = simpleRoot j := ⟨i, rfl⟩
      beta_reduce
      rw [dite_eq_left h, ← HXP1T51BAux.Half.simple_inj h.choose_spec]
  · rintro ⟨i, rfl⟩
    exact simple_mem_pi χ ∅ i (by rw [hphi]; exact HXP1L41Aux.simpleRoot_mem_positiveRoots cs i)

theorem ins_rfl {A : Type} (d d' : DecidableEq A) (a : A) (s : Finset A) :
    @insert A (Finset A) (@Finset.instInsert A d) a s = @insert A (Finset A) (@Finset.instInsert A d') a s := by
  congr!

/-- `k ∈ D(C)` if and only if `k` can be exchanged for a smaller label. -/
theorem dset_iff (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {k} :
    k ∈ Dset χ m ρ C ↔ k ∈ C ∧ ∃ l ∈ labelsM cs m, IsCl χ m (insert l (C.erase k)) ∧ ρ l < ρ k := by
  classical
  have h := HXP7FKBAux.dge_one (F18.CoxFactor.mk B M W cs χ hirr) hρ hC
  change P7P28.Dge (F18.CoxFactor.mk B M W cs χ hirr) m ρ C 1 = Dset χ m ρ C at h
  rw [← h, ← HXP1T64Aux.Cge_eq_Dge hirr, HXP1T64Aux.mem_Cge]
  refine and_congr_right fun hk => ?_
  unfold P1T64.col
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨h1, _, h3, h4⟩ := memf.1 hl
    exact ⟨l, h1, by convert h3, h4⟩
  · rintro ⟨l, h1, h3, h4⟩
    exact ⟨l, memf.2 ⟨h1, fun e => (e ▸ h4).false, by convert h3, h4⟩⟩

theorem first_iff (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C f : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) (hf : f ⊆ C) :
    IsFirst χ m ρ C f ↔ Dset χ m ρ C ⊆ f :=
  (P1SEC34.unitProof_P1SEC34.2.1 B W M cs hirr χ m hm ρ hρ).1 C hC f hf

theorem wall_first (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C f : Finset ((B →₀ ℝ) × ℕ)} (h : IsFirst χ m ρ C f) :
    wallR cs (lamL χ) C '' (↑C \ ↑f) = PiF cs χ f := by
  classical
  obtain ⟨hC, hf, _⟩ := id h
  have hD := (first_iff hirr hm hρ hC hf).1 h
  have hmin : P1F3R.MinOver χ m ρ C f := by
    intro k hk hkf l hl hlt hcl
    exact hkf (hD ((dset_iff hirr hρ hC).2 ⟨hk, l, hl, by convert hcl, hlt⟩))
  have h2 := (P1MIN5.lem45_proved B W M cs hirr χ m hm ρ hρ C f hC hf hmin).2
  rw [← h2]; ext r; simp

theorem wall_injOn (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m)
    {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) : Set.InjOn (wallR cs (lamL χ) C) ↑C := by
  intro a ha b hb he
  by_contra hab
  have h := (P1SEC2.unitProof_P1SEC2.2.2.1 B W M cs hirr χ m hm).2.1 C hC
  obtain ⟨g, ⟨hg1, hg2, hg3⟩, _⟩ := (h a ha).1
  have e1 := (h a ha).2 g hg1 hg2
  obtain ⟨g', ⟨hg1', hg2', hg3'⟩, _⟩ := (h b hb).1
  have e2 := (h b hb).2 g' hg1' hg2'
  apply hg3
  rw [e1, he, ← e2]
  exact hg2' a ha hab

theorem firstC : REM1.FIRST := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ
  have hex := HXP1T51BAux.first_cluster χ hirr hm hρ (f := ∅)
    ((HXP1T51BAux.face_iff χ).2 ⟨Finset.empty_subset _, fun a ha => absurd ha (Finset.notMem_empty a)⟩)
  obtain ⟨C, hC⟩ := hex
  refine ⟨⟨C, hC, fun C' hC' => ?_⟩, fun C hF => ?_⟩
  · by_contra hne
    exact HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ (hC.2.2 C' hC'.1 (Finset.empty_subset _) hne)
      (hC'.2.2 C hC.1 (Finset.empty_subset _) (Ne.symm hne))
  · have hD : Dset χ m ρ C = ∅ := Finset.subset_empty.1 ((first_iff hirr hm hρ hF.1 (Finset.empty_subset _)).1 hF)
    have hw := wall_first hirr hm hρ hF
    rw [pi_empty, Finset.coe_empty, Set.sdiff_empty] at hw
    refine ⟨hD, ⟨fun a ha => hw ▸ Set.mem_image_of_mem _ ha, wall_injOn hirr hm hF.1, hw.ge⟩, fun z k => ?_⟩
    rw [mem_tset, hD]
    simp only [Finset.notMem_empty, false_or]
    refine and_congr_right fun hk => ?_
    obtain ⟨i, hi⟩ : wallR cs (lamL χ) C k ∈ Set.range (simpleRoot : B → B →₀ ℝ) :=
      hw ▸ Set.mem_image_of_mem _ (Finset.mem_coe.2 hk)
    rw [← hi, neg_iff_len]
    constructor
    · exact fun h => ⟨i, rfl, h⟩
    · rintro ⟨j, hj, h⟩
      rwa [HXP1T51BAux.Half.simple_inj hj]

theorem labOrd_exists (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : ∃ ρ, IsLabOrd cs χ m ρ := by
  classical
  obtain ⟨e⟩ : Nonempty (↥(labelsM cs m) ≃ Fin (labelsM cs m).card) := ⟨(labelsM cs m).equivFin⟩
  set N := (labelsM cs m).card
  let t : (B →₀ ℝ) × ℕ → ℕ := fun a => if h : a ∈ labelsM cs m then (e ⟨a, h⟩ : ℕ) else 0
  have ht : ∀ a ∈ labelsM cs m, t a < N := fun a ha => by simp only [t, dite_eq_left ha]; exact (e ⟨a, ha⟩).2
  refine ⟨fun a => pos χ m a * N + t a, ?_, ?_⟩
  · intro a ha b hb h
    have ha' := Finset.mem_coe.1 ha
    have hb' := Finset.mem_coe.1 hb
    have h1 := ht a ha'
    have h2 := ht b hb'
    have h3 : t a = t b := by
      have := congrArg (· % N) h
      simpa [Nat.mul_add_mod_of_lt, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
    simp only [t, dite_eq_left ha', dite_eq_left hb'] at h3
    exact congrArg Subtype.val (e.injective (Fin.ext h3))
  · intro a ha b hb h
    have h1 := ht a ha
    dsimp only
    nlinarith

theorem piF : REM1.PIF := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm
  refine ⟨fun f hf => ?_, fun w => ?_, fun f i h => simple_mem_pi χ f i h⟩
  · obtain ⟨ρ, hρ⟩ := labOrd_exists cs χ m
    obtain ⟨C, hC⟩ := HXP1T51BAux.first_cluster χ hirr hm hρ hf
    have hw := wall_first hirr hm hρ hC
    rw [← Finset.coe_sdiff] at hw
    rw [← hw]
    refine ⟨(Finset.finite_toSet _).image _, ?_⟩
    rw [Set.InjOn.ncard_image ((wall_injOn hirr hm hC.1).mono (by intro x hx; exact (Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)).1)),
      Set.ncard_coe_finset, Finset.card_sdiff_of_subset hC.2.1, hC.1.2]
    exact Nat.sub_add_cancel (hC.1.2 ▸ Finset.card_le_card hC.2.1)
  · unfold P1C53B.WF
    simp

end HXREM1Aux

end PartA

section PartB

open F1 F16 FUSS P1OF

namespace REM1

/-- The slices: each positive root lies in exactly one slice. -/
def SLICES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ b ∈ positiveRoots cs, ∃! s, InSlice χ s b

/-- `D(C)` and what is built from it does not depend on the order of the ties. -/
def TIES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, a ≠ b → pos χ m a = pos χ m b →
        (∃ (w : W) (i j : B), a.1 = CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∧
          b.1 = CoxeterSystem.geometricRepresentation cs w (simpleRoot j) ∧
          CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0) ∧
        rootRefl cs a.1 * rootRefl cs b.1 = rootRefl cs b.1 * rootRefl cs a.1) ∧
      ∀ C, IsCl χ m C →
        (∀ k ∈ C, ∀ l ∈ labelsM cs m, l ≠ k → pos χ m l = pos χ m k → ¬ IsCl χ m (insert l (C.erase k))) ∧
        ∀ ρ, IsLabOrd cs χ m ρ →
          (∀ k, k ∈ Dset χ m ρ C ↔ k ∈ C ∧ ∃ l ∈ labelsM cs m, IsCl χ m (insert l (C.erase k)) ∧ ρ l < ρ k) ∧
          (∀ k, k ∈ Dset χ m ρ C ↔ k ∈ C ∧ ∃ l ∈ labelsM cs m, IsCl χ m (insert l (C.erase k)) ∧ pos χ m l < pos χ m k) ∧
          ∀ ρ', IsLabOrd cs χ m ρ' →
            Dset χ m ρ C = Dset χ m ρ' C ∧
            (∀ z : W, Tset cs χ m ρ C z = Tset cs χ m ρ' C z) ∧
            (∀ f ∈ gammaP χ m, P1L61.uf cs ρ f = P1L61.uf cs ρ' f) ∧
            P1T63.piC cs χ m ρ C = P1T63.piC cs χ m ρ' C

/-- Partners and `col_C`. -/
def COL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ C, IsCl χ m C → ∀ a ∈ C,
      {l | l ∈ labelsM cs m ∧ l ≠ a ∧ IsCl χ m (insert l (C.erase a))}.ncard = m ∧
      ∀ ρ, IsLabOrd cs χ m ρ → P1T64.col χ m ρ C a ≤ m ∧ (a ∈ Dset χ m ρ C ↔ 1 ≤ P1T64.col χ m ρ C a)

/-- The least of the `m + 1` labels that complete a ridge has position at most `h`. -/
def FREE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ f ∈ gammaP χ m, f.card + 1 = Fintype.card B →
        {a | a ∉ f ∧ IsCl χ m (insert a f)}.ncard = m + 1 ∧
        ∀ a, a ∉ f → IsCl χ m (insert a f) → (∀ l, l ∉ f → IsCl χ m (insert l f) → ρ a ≤ ρ l) →
          pos χ m a ≤ χ.order

/-- At `m = 1`, a label of `D(C)` before a label outside `D(C)` has an orthogonal root. -/
def ORTH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ C, IsCl χ m C → ∀ a ∈ Dset χ m ρ C, ∀ b ∈ C, b ∉ Dset χ m ρ C → ρ a < ρ b →
        CoxeterMatrix.geometricForm M a.1 b.1 = 0

end REM1

namespace HXREM1Aux

set_option linter.unusedSectionVars false
open private no_tied_completion wall_symm ordered_degree from Library.Steps.Propertyi

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem slicesC : REM1.SLICES := by
  classical
  intro B W _ _ M _ _ cs hirr χ b hb
  obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists χ hirr true hb
  refine ⟨n + 1, (HXP1L41Aux.inSlice_succ χ n b).2 ⟨hn, hl⟩, fun s hs => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by have := hs.1; omega⟩
  obtain ⟨hk, hl'⟩ := (HXP1L41Aux.inSlice_succ χ k b).1 hs
  rw [HXP1L41Aux.layer_unique χ hirr true k n hk hn hl' hl]

theorem pos_cases (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) :
    (∃ i, a = (-simpleRoot i, 1) ∧ pos χ m a = if χ.colour i = false then 0 else m * χ.order + 1) ∨
    (a.1 ∈ positiveRoots cs ∧ 1 ≤ a.2 ∧ a.2 ≤ m ∧ ∃ n < χ.order, HXP1L41Aux.Layer χ true n a.1 ∧
      pos χ m a = n + 1 + (a.2 - 1) * χ.order) := by
  obtain ⟨x, k⟩ := a
  obtain ⟨h1, h2, h | ⟨⟨i, rfl⟩, rfl⟩⟩ := (HXP1L41Aux.label_iff m x k).1 ha
  · obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists χ hirr true h
    exact Or.inr ⟨h, h1, h2, n, hn, hl, by rw [HXP1L41Aux.pos_pos χ m h.2, HXP1L41Aux.slice_value χ hirr hn hl]⟩
  · exact Or.inl ⟨i, rfl, HXP1L41Aux.pos_neg χ m i 1⟩

theorem same_pos (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m)
    (hb : b ∈ labelsM cs m) (hne : a ≠ b) (hp : pos χ m a = pos χ m b) :
    ∃ (w : W) (i j : B), a.1 = CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∧
          b.1 = CoxeterSystem.geometricRepresentation cs w (simpleRoot j) ∧
          CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  have hh : 0 < χ.order := orderOf_pos _
  have big : ∀ {n k : ℕ}, n < χ.order → 1 ≤ k → k ≤ m → n + 1 + (k - 1) * χ.order ≤ m * χ.order := by
    intro n k hn h1 h2
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have : (k + 1) * χ.order ≤ m * χ.order := Nat.mul_le_mul_right _ h2
    rw [Nat.add_sub_cancel]
    rw [Nat.succ_mul] at this
    omega
  rcases pos_cases hirr χ m ha with ⟨i, hi, hpi⟩ | ⟨h1, h2, h3, n, hn, ⟨i, hci, hi⟩, hpi⟩ <;>
    rcases pos_cases hirr χ m hb with ⟨j, hj, hpj⟩ | ⟨h1', h2', h3', n', hn', ⟨j, hcj, hj⟩, hpj⟩
  · have hc : χ.colour i = χ.colour j := by
      rw [hpi, hpj] at hp
      cases h : χ.colour i <;> cases h' : χ.colour j <;> simp [h, h'] at hp ⊢ <;> omega
    have hij : i ≠ j := by rintro rfl; exact hne (hi.trans hj.symm)
    refine ⟨χ.prod (χ.colour i), i, j, ?_, ?_, HXP1L41Aux.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij hc⟩
    · rw [hi, HXP1L41Aux.prod_simpleRoot_self cs χ rfl]
    · rw [hj, hc, HXP1L41Aux.prod_simpleRoot_self cs χ rfl]
  · exfalso
    have := big hn' h2' h3'
    rw [hpi, hpj] at hp
    split_ifs at hp <;> omega
  · exfalso
    have := big hn h2 h3
    rw [hpi, hpj] at hp
    split_ifs at hp <;> omega
  · rw [hpi, hpj] at hp
    have hnn : n = n' ∧ a.2 - 1 = b.2 - 1 := by
      have e1 : (n + (a.2 - 1) * χ.order) % χ.order = n := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
      have e2 : (n' + (b.2 - 1) * χ.order) % χ.order = n' := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn']
      have e : n + (a.2 - 1) * χ.order = n' + (b.2 - 1) * χ.order := by omega
      have h : n = n' := by rw [← e1, ← e2, e]
      subst h
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel e)⟩
    obtain ⟨rfl, h2e⟩ := hnn
    have hij : i ≠ j := by
      rintro rfl
      exact hne (Prod.ext (hi.symm.trans hj) (by omega))
    exact ⟨_, i, j, hi.symm, hj.symm, HXP1L41Aux.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hci.trans hcj.symm)⟩

theorem lt_iff_pos (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {k l : (B →₀ ℝ) × ℕ} (hk : k ∈ C)
    (hl : l ∈ labelsM cs m) (hcl : IsCl χ m (insert l (C.erase k))) : ρ l < ρ k ↔ pos χ m l < pos χ m k := by
  have hkL := HXP1T51BAux.P1MIN3.cl_sub_labels hC hk
  constructor
  · intro h
    refine lt_of_le_of_ne ?_ fun e => h.ne (congrArg ρ (no_tied_completion χ hirr hm hC hk hl hcl e))
    by_contra hlt
    exact absurd (hρ.2 k hkL l hl (not_le.1 hlt)) (by omega)
  · exact hρ.2 l hl k hkL

theorem dset_iff_pos (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {k} :
    k ∈ Dset χ m ρ C ↔ k ∈ C ∧ ∃ l ∈ labelsM cs m, IsCl χ m (insert l (C.erase k)) ∧ pos χ m l < pos χ m k := by
  rw [dset_iff hirr hρ hC]
  refine and_congr_right fun hk => exists_congr fun l => and_congr_right fun hl => and_congr_right fun hcl => ?_
  exact lt_iff_pos hirr hm hρ hC hk hl hcl

theorem dset_eq (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ ρ' : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) (hρ' : IsLabOrd cs χ m ρ') {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) :
    Dset χ m ρ C = Dset χ m ρ' C := by
  ext k; rw [dset_iff_pos hirr hm hρ hC, dset_iff_pos hirr hm hρ' hC]

theorem uf_eq (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ ρ' : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) (hρ' : IsLabOrd cs χ m ρ') {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) :
    P1L61.uf cs ρ f = P1L61.uf cs ρ' f :=
  (((P1SEC2.unitProof_P1SEC2.2.2.2 B W M cs hirr χ m hm ρ' hρ').2.2.1 f hf).2 _
    ((P1SEC2.unitProof_P1SEC2.2.2.2 B W M cs hirr χ m hm ρ hρ).2.2.1 f hf).1).1

theorem dset_sub {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} {C : Finset ((B →₀ ℝ) × ℕ)} : Dset χ m ρ C ⊆ C :=
  fun _ h => (mem_dset.1 h).1

theorem face_mono {χ : Bicolouring cs} {m : ℕ} {f g : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) (h : g ⊆ f) :
    g ∈ gammaP χ m := by
  obtain ⟨h1, h2⟩ := (HXP1T51BAux.face_iff χ).1 hf
  exact (HXP1T51BAux.face_iff χ).2 ⟨h.trans h1, fun a ha b hb => h2 a (h ha) b (h hb)⟩

theorem tiesC : REM1.TIES := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm
  refine ⟨fun a ha b hb hne hp => ?_, fun C hC => ⟨fun k hk l hl hne hp hcl => ?_, fun ρ hρ =>
    ⟨fun k => dset_iff hirr hρ hC, fun k => dset_iff_pos hirr hm hρ hC, fun ρ' hρ' => ?_⟩⟩⟩
  · have h := same_pos hirr χ m ha hb hne hp
    refine ⟨h, ?_⟩
    obtain ⟨w, i, j, h1, h2, h3⟩ := h
    refine F48.RootApi.commute_rootRefl_of_orthogonal cs ⟨w, i, h1.symm⟩ ⟨w, j, h2.symm⟩ ?_
    rw [h1, h2, HXP1L41Aux.Bridge.geometricForm_geometricRepresentation, h3]
  · exact hne (no_tied_completion χ hirr hm hC hk hl hcl hp)
  · have hD := dset_eq hirr hm hρ hρ' hC
    refine ⟨hD, fun z => ?_, fun f hf => uf_eq hirr hm hρ hρ' hf, ?_⟩
    · ext k; rw [mem_tset, mem_tset, hD]
    · unfold P1T63.piC
      rw [hD, uf_eq hirr hm hρ hρ' (face_mono hC.1 dset_sub)]

theorem mem_dset_col (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {a} (ha : a ∈ C) :
    a ∈ Dset χ m ρ C ↔ 1 ≤ P1T64.col χ m ρ C a := by
  have h := HXP7FKBAux.dge_one (F18.CoxFactor.mk B M W cs χ hirr) hρ hC
  change P7P28.Dge (F18.CoxFactor.mk B M W cs χ hirr) m ρ C 1 = Dset χ m ρ C at h
  rw [← h, ← HXP1T64Aux.Cge_eq_Dge hirr, HXP1T64Aux.mem_Cge]
  exact and_iff_right ha

theorem colC : REM1.COL := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm C hC a ha
  refine ⟨?_, fun ρ hρ => ⟨HXP1T64Aux.col_le hirr hm hρ hC ha, mem_dset_col hirr hρ hC ha⟩⟩
  have h1 := HXP7FKBAux.compl_card χ hirr hm hC ha
  have h2 : ({l | l ∈ labelsM cs m ∧ l ≠ a ∧ IsCl χ m (insert l (C.erase a))} : Set _) =
      ↑((HXP7FKBAux.compl χ m C a).erase a) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    unfold HXP7FKBAux.compl
    rw [memf]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by convert h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, by convert h3⟩
  rw [h2, Set.ncard_coe_finset, Finset.card_erase_of_mem (HXP7FKBAux.mem_compl_self χ hC ha), h1]
  rfl

theorem freeC : REM1.FREE := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ f hf hcard
  have key : ∀ a, a ∉ f → IsCl χ m (insert a f) → (insert a f).erase a = f := fun a ha _ => Finset.erase_insert ha
  obtain ⟨C, hC, hfC⟩ := (P1SEC2.unitProof_P1SEC2.2.1 B W M cs hirr χ m hm).2.2.2.1 f hf
  obtain ⟨a0, ha0, hins⟩ := Finset.exists_eq_insert_iff.mpr ⟨hfC, by rw [hcard, hC.2]⟩
  constructor
  · have hC0 : IsCl χ m (insert a0 f) := by convert hC
    have h1 := HXP7FKBAux.compl_card χ hirr hm hC0 (Finset.mem_insert_self a0 f)
    rw [← h1, ← Set.ncard_coe_finset]
    congr 1
    ext l
    rw [Finset.mem_coe]
    unfold HXP7FKBAux.compl
    rw [memf, Finset.erase_insert ha0]
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨HXP1T51BAux.P1MIN3.cl_sub_labels h2 (Finset.mem_insert_self _ _), h2⟩
    · rintro ⟨_, h2⟩
      refine ⟨fun h => ?_, h2⟩
      have := h2.2
      rw [Finset.insert_eq_of_mem h] at this
      omega
  · intro a haf ha hmin
    refine ((P1SEC34.unitProof_P1SEC34.2.2.1 B W M cs hirr χ m hm ρ hρ _ ha a (Finset.mem_insert_self _ _) ?_).2).1
    rw [dset_iff hirr hρ ha]
    rintro ⟨_, l, hl, hcl, hlt⟩
    rw [Finset.erase_insert haf] at hcl
    refine absurd (hmin l (fun h => ?_) hcl) (by omega)
    have := hcl.2
    rw [Finset.insert_eq_of_mem h] at this
    omega

theorem orthC : REM1.ORTH := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ C hC a haD b hb hbD hab
  have ha := dset_sub haD
  have h1 := (mem_dset_col hirr hρ hC ha).1 haD
  have h2 := mt (mem_dset_col hirr hρ hC hb).2 hbD
  have hd : P1T64.col χ m ρ C b < P1T64.col χ m ρ C a := by omega
  have e1 : P1L42.E χ a.1 b.1 = 0 := HXP1L61Aux.face_pairing cs hirr χ m hm ρ hρ hC.1 a ha b hb hab
  rw [HXP1T64Aux.col_eq_degC hirr, HXP1T64Aux.col_eq_degC hirr,
    ordered_degree (F18.CoxFactor.mk B M W cs χ hirr) hm hρ hC ha,
    ordered_degree (F18.CoxFactor.mk B M W cs χ hirr) hm hρ hC hb] at hd
  have e2 : P1L42.E χ b.1 a.1 = 0 := HXP7FKBAux.form_low_high χ hirr hm hC hb ha hd
  rw [← wall_symm χ a.1 b.1, e1, e2, add_zero]

end HXREM1Aux

end PartB

section PartC

open F1 F16 FUSS P1OF

namespace REM1

/-- The face criterion of the paragraph "The face count". -/
def NCFACE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      (∀ S : Finset ((B →₀ ℝ) × ℕ), S ⊆ labelsM cs m →
        (S ∈ gammaP χ m ↔ F9.reflLength cs (P1L61.uf cs ρ S) = S.card ∧
          P1T64.leT cs (P1L61.uf cs ρ S) (P1L61.gam χ))) ∧
      ∀ f ∈ gammaP χ m, PRINTBR.fixSp cs ((P1L61.uf cs ρ f)⁻¹ * P1L61.gam χ) =
        ((P1SEC2.XF χ f).map (CoxeterSystem.geometricRepresentation cs (χ.prod false))).map
          (CoxeterSystem.geometricRepresentation cs (P1L61.uf cs ρ f)⁻¹)

/-- The statements of the paragraph "Notation" of the noncrossing section and the injectivity of `Fix` on `NC`. -/
def NCNOTE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
      (∀ g : W, F9.reflLength cs g + Module.finrank ℝ (PRINTBR.fixSp cs g) = Fintype.card B) ∧
      (∀ π : W, P1T64.leT cs π (P1L61.gam χ) → P1T64.Nm cs χ 1 π = 1) ∧
      ∀ π π' : W, P1T64.leT cs π (P1L61.gam χ) → P1T64.leT cs π' (P1L61.gam χ) →
        PRINTBR.fixSp cs π = PRINTBR.fixSp cs π' → π = π'

/-- The paragraph "Flats". -/
def FLATS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X → ∀ v, v ∈ X ↔
      ∀ g : W, (∀ x ∈ X, CoxeterSystem.geometricRepresentation cs g x = x) → CoxeterSystem.geometricRepresentation cs g v = v) ∧
    (IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ f ∈ gammaP χ m,
      P2T1.IsFlat cs (P1SEC2.XF χ f) ∧ Module.finrank ℝ (P1SEC2.XF χ f) = f.card ∧
      ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        ((∃ u : W, ∀ g : W, g ∈ P1C53B.WF cs χ f ↔
            ∀ x ∈ X, CoxeterSystem.geometricRepresentation cs (u⁻¹ * g * u) x = x) ↔
          P1SEC2.XF χ f ∈ P1T63.orb cs X))

/-- The count of the multichains by the orbit of the first fixed space. -/
def MULTI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
      ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b →
      ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        ({w | w ∈ P1T64.multichains cs χ m ∧ ∀ i : Fin m, (i : ℕ) = 0 → PRINTBR.fixSp cs (w i) ∈ P1T63.orb cs X}.ncard : ℚ) =
          (∏ i, ((m : ℚ) * (P2L2.hC χ : ℚ) + 1 - (b X i : ℚ))) / ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ))

/-- Neighbours at `m = 1`. -/
def NEIGH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), ∀ C C', P1APPA.IsClu χ C → P1APPA.IsClu χ C' → C ≠ C' → ∀ a ∈ C, ∀ a' ∈ C', C.erase a = C'.erase a' →
      P1APPA.g cs χ C a = P1APPA.g cs χ C' a' ∧
      ((P1APPA.Before cs χ C C' ∧ ¬ P1APPA.Before cs χ C' C) ∨ (P1APPA.Before cs χ C' C ∧ ¬ P1APPA.Before cs χ C C'))

/-- The second map from labels to vectors at `m = 1`. -/
def YMAP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
      (∀ C, P1APPA.IsClu χ C → ∀ a ∈ C,
        P1OD3.wallR cs (fun v => -P1APPA.lamb χ (P1APPA.tK χ v)) C a =
          P1APPA.g cs χ (C.image (P1APPA.tK χ)) (P1APPA.tK χ a) ∧
        P1OD3.wallSign cs (fun v => -P1APPA.lamb χ (P1APPA.tK χ v)) C a =
          -P1APPA.e cs χ (C.image (P1APPA.tK χ)) (P1APPA.tK χ a)) ∧
      ∀ f : Finset (B →₀ ℝ), P1OD3.PiY cs (fun v => -P1APPA.lamb χ (P1APPA.tK χ v)) f =
        P1OD3.PiY cs (P1APPA.lamb χ) (f.image (P1APPA.tK χ))

/-- The removal of two vertices never gives the costar of a face. -/
def COST2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (Δ : Finset (Finset V)), IsComplex Δ → ∀ u v : V, u ≠ v → {u} ∈ Δ → {v} ∈ Δ →
    ¬ ∃ σ ∈ Δ, P1CONN.rem Δ {u, v} = Δ.filter fun s => ¬ σ ⊆ s

end REM1

namespace HXREM1Aux

set_option linter.unusedSectionVars false
local notation "σ" => CoxeterSystem.geometricRepresentation

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open HXP1MCAux in
/-- The ordered pairing in a list of `n` roots whose reflections multiply to `γ`. -/
theorem pair_list (χ : Bicolouring cs) (l : List (B →₀ ℝ)) (hroot : ∀ x ∈ l, x ∈ roots cs)
    (hw : CosetBridge.reflectWord cs l = P1L61.gam χ) (hlen : l.length = Fintype.card B)
    (l₁ l₂ : List (B →₀ ℝ)) (b : (B →₀ ℝ) × ℕ) (hl : l = l₁ ++ b.1 :: l₂) : ∀ d ∈ l₁, P1L42.E χ d b.1 = 0 := by
  have htop : sp l = ⊤ := by
    have hsurj : Function.Surjective (σ cs (P1L61.gam χ) - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := by
      apply LinearMap.injective_iff_surjective.mp
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      exact gam_fix (χ := χ) _ (sub_eq_zero.1 hx)
    rw [eq_top_iff]
    intro v _
    obtain ⟨y, rfl⟩ := hsurj v
    have h := CosetBridge.word_displacement (cs := cs) l hroot y
    rw [hw] at h
    exact h
  have hind : Ind l := ind_of_finrank _ (by rw [htop, finrank_top, Module.finrank_finsupp_self, hlen])
  have hx : σ cs (CosetBridge.reflectWord cs l) (P1L61.xv χ b - b.1) = P1L61.xv χ b := by
    rw [hw]
    have h1 : P1L61.xv χ b - b.1 = σ cs (χ.prod true) (lamL χ b) := by
      have h := HXP1L61Aux.colour_difference cs χ b.1
      change σ cs (χ.prod false) (TWU.lamV χ b.1) - σ cs (χ.prod true) (TWU.lamV χ b.1) = b.1 at h
      change σ cs (χ.prod false) (TWU.lamV χ b.1) - b.1 = σ cs (χ.prod true) (TWU.lamV χ b.1)
      exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
    rw [h1]
    unfold P1L61.gam
    rw [HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_prod_sq]
    rfl
  exact before_orth l hroot hind (P1L61.xv χ b) b.1 hx l₁ l₂ hl

theorem gam_len (χ : Bicolouring cs) : F9.reflLength cs (P1L61.gam χ) = Fintype.card B := by
  have h := F48.Ncc.reflLength_cox cs (P1T51B.swapC χ)
  rw [HXP1T51BAux.Half.swap_prod, HXP1T51BAux.Half.swap_prod] at h
  change F48.reflLength cs (P1L61.gam χ) = _
  simpa [P1L61.gam] using h

theorem fix_conj (u g : W) : PRINTBR.fixSp cs (u⁻¹ * g * u) = (PRINTBR.fixSp cs g).map (σ cs u⁻¹) := by
  ext x
  have mem : ∀ (h : W) y, y ∈ PRINTBR.fixSp cs h ↔ σ cs h y = y := fun h y => by
    unfold PRINTBR.fixSp; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have i1 : ∀ y, σ cs u⁻¹ (σ cs u y) = y := HXP1L41Aux.Bridge.geometricRepresentation_inv_apply_apply cs u
  have i2 : ∀ y, σ cs u (σ cs u⁻¹ y) = y := HXP1L41Aux.Bridge.geometricRepresentation_apply_inv_apply cs u
  rw [Submodule.mem_map, mem, HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_mul]
  constructor
  · intro h
    refine ⟨σ cs u x, (mem _ _).2 ?_, i1 x⟩
    have := congrArg (σ cs u) h
    rwa [i2] at this
  · rintro ⟨y, hy, rfl⟩
    rw [i2, (mem _ _).1 hy]

theorem ncface : REM1.NCFACE := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ
  have h24 := P1SEC2.unitProof_P1SEC2.2.2.2 B W M cs hirr χ m hm ρ hρ
  refine ⟨fun S hS => ⟨fun h => ?_, ?_⟩, fun f hf => ?_⟩
  · have := (h24.2.2.1 S h).1
    exact ⟨this.2.1, this.1⟩
  · rintro ⟨h1, h2⟩
    have hinjS : Set.InjOn ρ (↑S : Set ((B →₀ ℝ) × ℕ)) := hρ.1.mono fun y hy => hS hy
    obtain ⟨hmem, hord⟩ := HXP1T64Aux.ordList S ρ hinjS
    set L := S.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) with hL
    obtain ⟨ts, ht1, ht2, ht3⟩ := F48.RlApi.exists_list_reflLength cs ((P1L61.uf cs ρ S)⁻¹ * P1L61.gam χ)
    have hroots : ∀ ts : List W, (∀ t ∈ ts, cs.IsReflection t) →
        ∃ l : List (B →₀ ℝ), l.length = ts.length ∧ (∀ x ∈ l, x ∈ roots cs) ∧ (l.map (rootRefl cs)).prod = ts.prod := by
      intro ts
      induction ts with
      | nil => intro _; exact ⟨[], rfl, by simp, rfl⟩
      | cons t ts ih =>
        intro h
        obtain ⟨l, a1, a2, a3⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
        obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs (h t List.mem_cons_self)
        exact ⟨r :: l, by simp [a1], by simpa [hr] using a2, by simp [a3]⟩
    obtain ⟨l', a1, a2, a3⟩ := hroots ts ht2
    let l := L.map Prod.fst ++ l'
    have hroot : ∀ x ∈ l, x ∈ roots cs := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact HXP1L24EAux.label_root cs (hS ((hmem c).mp hc))
      · exact a2 x hx
    have hw : CosetBridge.reflectWord cs l = P1L61.gam χ := by
      have e1 : CosetBridge.reflectWord cs l = P1L61.uf cs ρ S * (l'.map (rootRefl cs)).prod := by
        unfold CosetBridge.reflectWord P1L61.uf
        simp only [l, List.map_append, List.prod_append, List.map_map]
        rfl
      rw [e1, a3, ht3, mul_inv_cancel_left]
    have hlen : l.length = Fintype.card B := by
      have e2 : L.length = S.card := by simp [hL, List.length_mergeSort]
      have e3 : ts.length = F9.reflLength cs ((P1L61.uf cs ρ S)⁻¹ * P1L61.gam χ) := ht1
      have e4 := h2
      unfold P1T64.leT at e4
      rw [gam_len, h1] at e4
      simp only [l, List.length_append, List.length_map]
      omega
    have hE : ∀ a ∈ S, ∀ b ∈ S, ρ a < ρ b → P1L42.E χ a.1 b.1 = 0 := by
      intro a ha b hb hab
      obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem ((hmem b).mpr hb)
      have haL : a ∈ L₁ := by
        have := (hmem a).mpr ha
        rw [hsplit, List.mem_append, List.mem_cons] at this
        rcases this with h | rfl | h
        · exact h
        · exact (lt_irrefl _ hab).elim
        · rw [hsplit] at hord
          have h2 := (List.pairwise_append.mp hord).2.1
          exact (lt_asymm hab ((List.pairwise_cons.mp h2).1 a h)).elim
      exact pair_list χ l hroot hw hlen (L₁.map Prod.fst) (L₂.map Prod.fst ++ l') b
        (by simp only [l, hsplit, List.map_append, List.map_cons, List.append_assoc, List.cons_append]) a.1
        (List.mem_map.mpr ⟨a, haL, rfl⟩)
    refine (HXP1T51BAux.face_iff χ).2 ⟨hS, fun a ha b hb hne => ?_⟩
    rcases lt_trichotomy (ρ a) (ρ b) with h | h | h
    · exact HXP1MCAux.compat_of_pairing hirr χ hm hρ (hS ha) (hS hb) h (hE a ha b hb h)
    · exact (hne (hρ.1 (Finset.mem_coe.mpr (hS ha)) (Finset.mem_coe.mpr (hS hb)) h)).elim
    · exact HXP1MCAux.compat_symm χ hirr hm (hS hb) (hS ha) hne.symm
        (HXP1MCAux.compat_of_pairing hirr χ hm hρ (hS hb) (hS ha) h (hE b hb a ha h))
  · have e : (P1L61.uf cs ρ f)⁻¹ * P1L61.gam χ =
        (P1L61.uf cs ρ f)⁻¹ * (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹) * P1L61.uf cs ρ f := by group
    rw [e, fix_conj, h24.1 f hf]
    congr 1
    unfold P1SEC2.XF
    rw [Submodule.map_span, ← Set.image_comp]
    rfl

theorem ncnote : REM1.NCNOTE := by
  classical
  intro B W _ _ M _ _ cs χ
  refine ⟨fun g => F9.carter_reflLength_add_finrank_ker cs g, fun π hπ => ?_, fun π π' h h' he => ?_⟩
  · unfold P1T64.Nm
    rw [Set.ncard_eq_one]
    refine ⟨fun _ => π, ?_⟩
    ext w
    constructor
    · rintro ⟨_, h2⟩
      exact funext fun i => h2 i (by omega)
    · rintro rfl
      refine ⟨⟨fun i j _ => ?_, fun _ => hπ⟩, fun _ _ => rfl⟩
      unfold P1T64.leT
      rw [inv_mul_cancel]
      exact congrArg (F9.reflLength cs π + ·) (F48.RlApi.reflLength_one cs)
  · exact CosetBridge.noncrossing_eq_of_Fix (HXP1SEC2Aux.flip9 χ) (HXP1SEC2Aux.nc9 h) (HXP1SEC2Aux.nc9 h') he

theorem cost2 : REM1.COST2 := by
  classical
  intro V _ Δ hΔ u v huv hu hv
  rintro ⟨s, hs, he⟩
  have key : ∀ x, x ∈ ({u, v} : Finset V) → {x} ∈ Δ → s ⊆ {x} := by
    intro x hx hxΔ
    by_contra h
    have : ({x} : Finset V) ∈ P1CONN.rem Δ {u, v} := by rw [he]; exact Finset.mem_filter.2 ⟨hxΔ, h⟩
    exact Finset.disjoint_left.1 (Finset.mem_filter.1 this).2 (Finset.mem_singleton_self x) hx
  have h1 := key u (by simp) hu
  have h2 := key v (by simp) hv
  have h0 : s = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact huv ((Finset.mem_singleton.1 (h1 hx)).symm.trans (Finset.mem_singleton.1 (h2 hx)))
  have : (∅ : Finset V) ∈ P1CONN.rem Δ {u, v} := Finset.mem_filter.2 ⟨hΔ.1, Finset.disjoint_empty_left _⟩
  rw [he, h0] at this
  exact (Finset.mem_filter.1 this).2 (Finset.empty_subset _)

end HXREM1Aux

end PartC

section PartD

open F1 F16 FUSS P1OF

namespace HXREM1Aux

set_option linter.unusedSectionVars false
local notation "σ" => CoxeterSystem.geometricRepresentation

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem mem_fix (g : W) (y : B →₀ ℝ) : y ∈ PRINTBR.fixSp cs g ↔ σ cs g y = y := by
  unfold PRINTBR.fixSp; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem flat_fix {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (v : B →₀ ℝ) : v ∈ X ↔
    ∀ g : W, (∀ x ∈ X, σ cs g x = x) → σ cs g v = v := by
  constructor
  · exact fun h g hg => hg v h
  · obtain ⟨A, hA, rfl⟩ := hX
    intro h
    simp only [Submodule.mem_iInf]
    intro t ht
    rw [mem_fix]
    refine h t fun x hx => ?_
    simp only [Submodule.mem_iInf] at hx
    exact (mem_fix t x).1 (hx t ht)

theorem flatsC : REM1.FLATS := by
  classical
  intro B W _ _ M _ _ cs
  refine ⟨fun X hX v => flat_fix hX v, fun hirr χ m hm f hf => ?_⟩
  obtain ⟨_, _, h3, _, h5⟩ := P1SEC2.unitProof_P1SEC2.2.2.1 B W M cs hirr χ m hm
  have hflat : P2T1.IsFlat cs (P1SEC2.XF χ f) := by
    refine ⟨(Set.toFinite {t : W | ∃ r ∈ roots cs, (∀ y ∈ P1SEC2.XF χ f, CoxeterMatrix.geometricForm M r y = 0) ∧ t = rootRefl cs r}).toFinset, ?_, ?_⟩
    · intro t ht
      obtain ⟨r, hr, _, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
      exact F48.RootApi.isReflection_rootRefl cs hr
    · ext x
      rw [(h3 f hf).2 x]
      simp only [Submodule.mem_iInf, Set.Finite.mem_toFinset]
      constructor
      · rintro h t ⟨r, hr, hy, rfl⟩
        rw [mem_fix, F48.RootApi.rootRefl_apply cs hr, h r hr hy]
        simp
      · intro h r hr hy
        have h1 := (mem_fix _ _).1 (h _ ⟨r, hr, hy, rfl⟩)
        rw [F48.RootApi.rootRefl_apply cs hr, sub_eq_self, smul_eq_zero] at h1
        rcases h1 with h1 | h1
        · linarith
        · exact absurd h1 (HXP1L41Aux.Bridge.root_ne_zero cs hr)
  refine ⟨hflat, (h3 f hf).1, fun X hX => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    ext v
    rw [flat_fix hflat]
    have e1 : ∀ g : W, (∀ x ∈ P1SEC2.XF χ f, σ cs g x = x) ↔ ∀ x ∈ X, σ cs (u⁻¹ * g * u) x = x :=
      fun g => ((h5 f hf g).1).symm.trans (hu g)
    simp only [e1]
    have i1 : ∀ y, σ cs u⁻¹ (σ cs u y) = y := HXP1L41Aux.Bridge.geometricRepresentation_inv_apply_apply cs u
    have i2 : ∀ y, σ cs u (σ cs u⁻¹ y) = y := HXP1L41Aux.Bridge.geometricRepresentation_apply_inv_apply cs u
    constructor
    · intro h
      refine ⟨σ cs u⁻¹ v, ?_, i2 v⟩
      change σ cs u⁻¹ v ∈ X
      rw [flat_fix hX]
      intro g hg
      have := h (u * g * u⁻¹) (by
        have : u⁻¹ * (u * g * u⁻¹) * u = g := by group
        rwa [this])
      rw [HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_mul] at this
      have := congrArg (σ cs u⁻¹) this
      rwa [i1] at this
    · rintro ⟨x, hx, rfl⟩ g hg
      have := hg x hx
      rw [HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_mul] at this
      have := congrArg (σ cs u) this
      rwa [i2] at this
  · rintro ⟨u, hu⟩
    refine ⟨u, fun g => ?_⟩
    rw [(h5 f hf g).1, hu]
    have i1 : ∀ y, σ cs u⁻¹ (σ cs u y) = y := HXP1L41Aux.Bridge.geometricRepresentation_inv_apply_apply cs u
    have i2 : ∀ y, σ cs u (σ cs u⁻¹ y) = y := HXP1L41Aux.Bridge.geometricRepresentation_apply_inv_apply cs u
    constructor
    · intro h x hx
      rw [HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_mul, h _ (Submodule.mem_map_of_mem hx), i1]
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
      have := h x hx
      rw [HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_mul] at this
      have := congrArg (σ cs u) this
      rwa [i2] at this

theorem multiC : REM1.MULTI := by
  classical
  intro B W _ _ M _ _ _ cs hirr χ m hm μ hμ b hb X hX
  obtain ⟨ρ, hρ⟩ := labOrd_exists cs χ m
  have h63 := (P1T63.unitProof_P1T63.2.2.1 B W M cs hirr χ m hm ρ hρ μ hμ b hb X hX).2.2
  rw [← h63]
  have hphi := (P1T64.unitProof_P1T64 B W M cs hirr χ m hm ρ hρ).2.2.1
  norm_cast
  have h0 : 0 < m := hm
  have hset : {w | w ∈ P1T64.multichains cs χ m ∧ ∀ i : Fin m, (i : ℕ) = 0 → PRINTBR.fixSp cs (w i) ∈ P1T63.orb cs X} =
      ↑((Finset.univ.filter fun π : W => P1T63.InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ P1T63.orb cs X).biUnion fun π =>
        Finset.univ.filter fun w : Fin m → W => w ∈ P1T64.multichains cs χ m ∧ ∀ i : Fin m, (i : ℕ) = 0 → w i = π) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w ⟨0, h0⟩, ⟨h1.2 _, h2 ⟨0, h0⟩ rfl⟩, h1, fun i hi => congrArg w (Fin.ext hi)⟩
    · rintro ⟨π, ⟨_, h2⟩, h3, h4⟩
      exact ⟨h3, fun i hi => by rw [h4 i hi]; exact h2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun π hπ => ?_
    rw [hphi π (Finset.mem_filter.1 hπ).2.1]
    unfold P1T64.Nm
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w; simp
  · intro π _ π' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    exact hne (((Finset.mem_filter.1 h1).2.2 ⟨0, h0⟩ rfl).symm.trans ((Finset.mem_filter.1 h2).2.2 ⟨0, h0⟩ rfl))

theorem neighC : REM1.NEIGH := by
  classical
  intro B W _ _ M _ _ cs χ C C' hC hC' hne a ha a' ha' he
  have hg : P1APPA.g cs χ C a = P1APPA.g cs χ C' a' := by
    unfold P1APPA.g P1OD3.wallR
    congr 1
    ext r
    refine and_congr_right fun _ => ?_
    have : ∀ x, (x ∈ C ∧ x ≠ a) ↔ (x ∈ C' ∧ x ≠ a') := fun x => by
      rw [and_comm, ← Finset.mem_erase, he, Finset.mem_erase, and_comm]
    constructor
    · intro h x hx hxa; exact h x ((this x).2 ⟨hx, hxa⟩).1 ((this x).2 ⟨hx, hxa⟩).2
    · intro h x hx hxa; exact h x ((this x).1 ⟨hx, hxa⟩).1 ((this x).1 ⟨hx, hxa⟩).2
  have hopp : P1APPA.e cs χ C a ≠ P1APPA.e cs χ C' a' := by
    intro hs
    have hf : C.erase a ∈ gammaC χ := (CpfApi.gammaC_isComplex cs χ).2 C hC.1 _ (Finset.erase_subset _ _)
    have hcase : P1APPA.e cs χ C a = 1 ∨ P1APPA.e cs χ C a = -1 := by
      unfold P1APPA.e P1OD3.wallSign; split_ifs <;> simp
    obtain ⟨D, _, hD⟩ := (P1APPA.unitProof_P1APPA.2.2.2.2.1 B W M cs χ _ hf _ hcase).1
    apply hne
    rw [hD C ⟨hC, Finset.erase_subset _ _, fun x hx hxf => ?_⟩, hD C' ⟨hC', he ▸ Finset.erase_subset _ _, fun x hx hxf => ?_⟩]
    · have : x = a' := by
        by_contra h
        exact hxf (he ▸ Finset.mem_erase.2 ⟨h, hx⟩)
      rw [this, hs]
    · have : x = a := by
        by_contra h
        exact hxf (Finset.mem_erase.2 ⟨h, hx⟩)
      rw [this]
  have ec : ∀ (C : Finset (B →₀ ℝ)) a, P1APPA.e cs χ C a = 1 ∨ P1APPA.e cs χ C a = -1 := by
    intro C a; unfold P1APPA.e P1OD3.wallSign; split_ifs <;> simp
  -- the exchanged labels are determined by the two clusters
  have uniq : ∀ {C C' : Finset (B →₀ ℝ)}, C ≠ C' → C.card = C'.card → ∀ {a a' b b'}, a ∈ C → a' ∈ C' → b ∈ C → b' ∈ C' →
      C.erase a = C'.erase a' → C.erase b = C'.erase b' → b = a := by
    intro C C' hne hcc a a' b b' ha ha' hb hb' h1 h2
    by_contra hba
    apply hne
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) hcc.ge
    by_cases hxa : x = a
    · subst hxa
      exact (Finset.mem_erase.1 (h2 ▸ Finset.mem_erase.2 ⟨fun h => hba h.symm, hx⟩ : x ∈ C'.erase b')).2
    · exact (Finset.mem_erase.1 (h1 ▸ Finset.mem_erase.2 ⟨hxa, hx⟩ : x ∈ C'.erase a')).2
  have hcc : C.card = C'.card := hC.2.trans hC'.2.symm
  have hB : P1APPA.Before cs χ C C' ↔ P1APPA.e cs χ C a = -1 ∧ P1APPA.e cs χ C' a' = 1 := by
    constructor
    · rintro ⟨_, _, _, b, hb, b', hb', h1, h2, h3⟩
      have e1 : b = a := uniq hne hcc ha ha' hb hb' he h1
      have e2 : b' = a' := uniq hne.symm hcc.symm ha' ha hb' hb he.symm h1.symm
      rw [← e1, ← e2]; exact ⟨h2, h3⟩
    · exact fun h => ⟨hC, hC', hne, a, ha, a', ha', he, h.1, h.2⟩
  have hB' : P1APPA.Before cs χ C' C ↔ P1APPA.e cs χ C' a' = -1 ∧ P1APPA.e cs χ C a = 1 := by
    constructor
    · rintro ⟨_, _, _, b, hb, b', hb', h1, h2, h3⟩
      have e1 : b = a' := uniq hne.symm hcc.symm ha' ha hb hb' he.symm h1
      have e2 : b' = a := uniq hne hcc ha ha' hb' hb he h1.symm
      rw [← e1, ← e2]; exact ⟨h2, h3⟩
    · exact fun h => ⟨hC', hC, hne.symm, a', ha', a, ha, he.symm, h.1, h.2⟩
  refine ⟨hg, ?_⟩
  rw [hB, hB']
  rcases ec C a with h1 | h1 <;> rcases ec C' a' with h2 | h2 <;> rw [h1, h2] at hopp ⊢ <;> first | exact absurd rfl hopp | norm_num

end HXREM1Aux

end PartD

section PartE

open F1 F16 FUSS P1OF

namespace REM1

/-- Walls, coordinates and ranks at `m = 1`. -/
def WALLS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
      (∀ C, P1APPA.IsClu χ C →
        (∀ a ∈ C, ∀ r : B →₀ ℝ,
          (r ∈ positiveRoots cs ∧ ∀ b ∈ C, b ≠ a → CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0) ↔ r = P1APPA.g cs χ C a) ∧
        ∀ (v : B →₀ ℝ) (x : (B →₀ ℝ) → ℝ), (v = ∑ a ∈ C, x a • P1APPA.lamb χ a) ↔ ∀ a ∈ C,
          x a = CoxeterMatrix.geometricForm M (P1APPA.g cs χ C a) v /
            CoxeterMatrix.geometricForm M (P1APPA.g cs χ C a) (P1APPA.lamb χ a)) ∧
      ∀ f ∈ gammaC χ, (P1OD3.PiY cs (P1APPA.lamb χ) f).Finite ∧
        (P1OD3.PiY cs (P1APPA.lamb χ) f).ncard + f.card = Fintype.card B ∧
        (∀ C, P1APPA.IsClu χ C → f ⊆ C → LinearIndepOn ℝ (P1APPA.g cs χ C) ↑(C \ f) ∧
          ∀ a ∈ C \ f, P1APPA.g cs χ C a ∈ {r | r ∈ roots cs ∧ ∀ b ∈ f, CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0}) ∧
        (∀ v : B →₀ ℝ, v ∈ Submodule.span ℝ {r | r ∈ roots cs ∧ ∀ b ∈ f, CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0} ↔
          ∀ b ∈ f, CoxeterMatrix.geometricForm M v (P1APPA.lamb χ b) = 0) ∧
        Module.finrank ℝ (Submodule.span ℝ {r | r ∈ roots cs ∧ ∀ b ∈ f, CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0}) + f.card = Fintype.card B

/-- The paragraph "The good clusters". -/
def GOOD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ a ∈ labelsM cs m,
        (a.1 ∈ positiveRoots cs ↔ pos (P1T51B.swapC χ) m (P1T51B.H χ m a) < m * χ.order) ∧
        (a.1 ∉ positiveRoots cs → pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = m * χ.order ∨
          pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = m * χ.order + 1) ∧
        (a.1 ∈ positiveRoots cs →
          (lamL (P1T51B.swapC χ) (P1T51B.H χ m a) = CoxeterSystem.geometricRepresentation cs (χ.prod false) (lamL χ a) ∨
           lamL (P1T51B.swapC χ) (P1T51B.H χ m a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (lamL χ a)))) ∧
      (∀ b ∈ labelsM cs m, pos (P1T51B.swapC χ) m b < m * χ.order → ∃ a ∈ labelsM cs m, a.1 ∈ positiveRoots cs ∧ P1T51B.H χ m a = b) ∧
      (∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, a.1 ∈ positiveRoots cs → b.1 ∈ positiveRoots cs →
        (pos (P1T51B.swapC χ) m (P1T51B.H χ m a) < pos (P1T51B.swapC χ) m (P1T51B.H χ m b) ↔ pos χ m a < pos χ m b)) ∧
      ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ →
        let Good : Finset ((B →₀ ℝ) × ℕ) → Prop := fun C => ∀ b ∈ C, ∃ a ∈ labelsM cs m, a.1 ∈ positiveRoots cs ∧ P1T51B.H χ m a = b
        (∀ f ∈ gammaP χ m, (∀ a ∈ f, a.1 ∈ positiveRoots cs) → ∀ C, IsFirst (P1T51B.swapC χ) m ρ C (f.image (P1T51B.H χ m)) → Good C) ∧
        (∀ f ∈ gammaP χ m, (∀ a ∈ f, a.1 ∈ positiveRoots cs) → ∃ C, IsCl χ m C ∧ f ⊆ C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
        ∀ C, IsCl (P1T51B.swapC χ) m C → Good C →
          (∀ k ∈ C, ∀ l ∈ labelsM cs m, ρ l < ρ k → IsCl (P1T51B.swapC χ) m (insert l (C.erase k)) → Good (insert l (C.erase k))) ∧
          ∀ k, k ∈ Dset (P1T51B.swapC χ) m ρ C ↔ k ∈ C ∧ ∃ l ∈ labelsM cs m, ρ l < ρ k ∧
            IsCl (P1T51B.swapC χ) m (insert l (C.erase k)) ∧ Good (insert l (C.erase k))

open scoped Classical RealInnerProductSpace in
/-- The remarks after the lifting proposition. -/
def LIFTREM : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Φ Δ : Finset V) (L : Type) (Γ : Finset (Finset L)) [LinearOrder (P1LIFT.Facet Γ)] (y : L → V)
    (D : P1LIFT.Facet Γ → Finset L),
    P1LIFT.IsRootSystem Φ → P1LIFT.IsSimpleSystem Φ Δ →
    P1LIFT.IsPure Γ (Module.finrank ℝ V) →
    (∀ C : P1LIFT.Facet Γ, LinearIndepOn ℝ y (C.1 : Set L) ∧ Submodule.span ℝ (y '' (C.1 : Set L)) = ⊤) →
    (∀ C : P1LIFT.Facet Γ, D C ⊆ C.1) →
    (∀ (C : P1LIFT.Facet Γ) (f : Finset L), f ⊆ C.1 → ((∀ C' : P1LIFT.Facet Γ, f ⊆ C'.1 → C ≤ C') ↔ D C ⊆ f)) →
    (∀ C : P1LIFT.Facet Γ, (∀ k ∈ C.1 \ D C, (P1LIFT.posPerp Φ Δ y (C.1.erase k)).Nonempty) ∧
      (C.1 \ D C).image (P1LIFT.wallRoot Φ Δ y C.1) = P1LIFT.simpleRoots (P1LIFT.posPerp Φ Δ y (D C))) →
    (∀ C : P1LIFT.Facet Γ, (∀ C', C ≤ C') → D C = ∅) ∧
    ∀ C : P1LIFT.Facet Γ,
      (∀ k ∈ C.1 \ D C, (∀ r, r ∈ P1LIFT.posPerp Φ Δ y (C.1.erase k) ↔ r = P1LIFT.wallRoot Φ Δ y C.1 k) ∧
        ⟪P1LIFT.wallRoot Φ Δ y C.1 k, y k⟫ ≠ 0) ∧
      Set.InjOn (P1LIFT.wallRoot Φ Δ y C.1) ↑(C.1 \ D C) ∧
      (P1LIFT.simpleRoots (P1LIFT.posPerp Φ Δ y (D C))).card + (D C).card = Module.finrank ℝ V

/-- Graphs: Cohen-Macaulay of dimension 1, and `k`-Cohen-Macaulay against vertex connectivity.

Source: a step towards Question 13.4 of the paper on the doubled fan; it is the standard description
of k-Cohen-Macaulay complexes of dimension one.

Hand proof: Let K be a complex whose faces have at most two vertices. If K is Cohen-Macaulay of
dimension one, its reduced homology in degree zero is zero. For two vertices x and y the chain [y] -
[x] is a cycle, so it is a boundary; the function that is 1 on the component of x and 0 elsewhere
vanishes on boundaries, so y is in the component of x, and the graph is connected. It has an edge
because the dimension is one. Conversely, a connected graph with two different vertices is
shellable, so it is Cohen-Macaulay, and its dimension is one. For the second part let k be less than
the number of vertices and let S have fewer than k vertices. The deletion of S is the complex of the
faces that do not meet S. If it is Cohen-Macaulay of dimension one, then its graph is connected by
the first part. Conversely, if the graph without S is connected, then at least two vertices are
left, and the first part gives that the deletion is Cohen-Macaulay of dimension one. So K is
k-Cohen-Macaulay if and only if each such graph is connected.

Fidelity: The statement is about any graph, not about the complexes of the question. It gives the
meaning of k-Cohen-Macaulay in dimension one and does not answer the question. -/
def GRAPHCM : Prop :=
  ∀ (V : Type) [LinearOrder V] (K : Finset (Finset V)), IsComplex K → (∀ s ∈ K, s.card ≤ 2) →
    ((IsCM K ∧ dim K = 1) ↔ (P1CONN.gr K ∅).Connected ∧ ∃ s ∈ K, s.card = 2) ∧
    (dim K = 1 → ∀ k : ℕ, k < {v : V | {v} ∈ K}.ncard →
      (P1CONN.IsKCM k K ↔ ∀ S : Finset V, S.card < k → (P1CONN.gr K S).Connected))

end REM1

namespace HXREM1Aux

set_option linter.unusedSectionVars false
local notation "σ" => CoxeterSystem.geometricRepresentation

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem ymapC : REM1.YMAP := by
  classical
  intro B W _ _ M _ _ cs χ
  refine ⟨fun C hC a ha => ?_, fun f => ?_⟩
  · have hw := HXP1APPAAux.wall_true χ hC ha
    have hs := HXP1APPAAux.sign_true χ hC ha
    rw [HXP1APPAAux.y_ex_true] at hw hs
    have hw' : P1OD3.wallR cs (fun v => -P1APPA.lamb χ (P1APPA.tK χ v)) C a =
        P1APPA.g cs χ (C.image (P1APPA.tK χ)) (P1APPA.tK χ a) := by
      rw [HXP1APPAAux.wall_neg (fun v => P1APPA.lamb χ (P1APPA.tK χ v))]
      convert hw
    refine ⟨hw', ?_⟩
    rw [HXP1APPAAux.sign_flip (y := fun v => P1APPA.lamb χ (P1APPA.tK χ v)), hs]
    rw [hw]
    exact HXP1APPAAux.pair_ne χ (HXP1APPAAux.tK_clu χ hC) (Finset.mem_image_of_mem (P1APPA.tK χ) ha)
  · rw [HXP1APPAAux.PiY_neg (fun v => P1APPA.lamb χ (P1APPA.tK χ v)), HXP1APPAAux.PiY_im]

theorem g_wall (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : P1APPA.IsClu χ C) {a : B →₀ ℝ} (ha : a ∈ C) (r : B →₀ ℝ) :
    (r ∈ positiveRoots cs ∧ ∀ b ∈ C, b ≠ a → CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0) ↔ r = P1APPA.g cs χ C a := by
  classical
  have hneg : ∀ r b, CoxeterMatrix.geometricForm M r (P1OD3.yM (F62.swapChi χ) false b) = 0 ↔
      CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0 := fun r b => by
    rw [HXP1APPAAux.lam_ex, map_neg, neg_eq_zero]
  have hC' : C ∈ gammaC (F62.swapChi χ) := by rw [HXP1APPAAux.gam_ex]; exact hC.1
  constructor
  · rintro ⟨h1, h2⟩
    rw [← HXP1APPAAux.g_ex]
    exact HXP1L34Aux.wall_unique (HXP1L34Aux.cluster_fan_walls (F62.swapChi χ)) (C := C) ⟨hC', hC.2⟩ ha h1
      fun b hb hne => (hneg r b).2 (h2 b hb hne)
  · rintro rfl
    have h := HXP1APPAAux.hw B W M cs (F62.swapChi χ) false C hC' hC.2 a ha
    rw [HXP1APPAAux.g_ex] at h
    exact ⟨h.1, fun b hb hne => (hneg _ b).1 (h.2 b hb hne)⟩

theorem g_injOn (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : P1APPA.IsClu χ C) : Set.InjOn (P1APPA.g cs χ C) ↑C := by
  intro a ha b hb he
  by_contra hne
  refine HXP1APPAAux.pair_ne χ hC (Finset.mem_coe.1 ha) ?_
  rw [he]
  exact ((g_wall χ hC (Finset.mem_coe.1 hb) _).2 rfl).2 a (Finset.mem_coe.1 ha) hne

theorem lam_indep (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : P1APPA.IsClu χ C) :
    LinearIndependent ℝ (fun a : C => P1APPA.lamb χ (a : B →₀ ℝ)) := by
  have h := HXP1L34Aux.face_independent (F62.swapChi χ) (C := C) (by rw [HXP1APPAAux.gam_ex]; exact hC.1)
  have e : (fun a : C => P1OD3.yM (F62.swapChi χ) false (a : B →₀ ℝ)) = fun a : C => (-1 : ℝˣ) • P1APPA.lamb χ (a : B →₀ ℝ) := by
    funext a
    rw [HXP1APPAAux.lam_ex, Units.smul_def]; simp
  rw [e] at h
  have h' := h.units_smul fun _ => (-1 : ℝˣ)
  convert h' using 1
  funext a
  simp [Units.smul_def]

/-- A vector orthogonal to all `λ(a)`, `a` in a cluster, is `0`. -/
theorem orth_zero (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : P1APPA.IsClu χ C) {v : B →₀ ℝ}
    (h : ∀ a ∈ C, CoxeterMatrix.geometricForm M v (P1APPA.lamb χ a) = 0) : v = 0 := by
  by_contra hv
  have hp := F16.Glue.geometricForm_pos cs v hv
  have hspan : v ∈ Submodule.span ℝ (Set.range fun a : C => P1APPA.lamb χ (a : B →₀ ℝ)) := by
    rw [(lam_indep χ hC).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hC.2, Module.finrank_finsupp_self])]
    trivial
  have : ∀ w ∈ Submodule.span ℝ (Set.range fun a : C => P1APPA.lamb χ (a : B →₀ ℝ)), CoxeterMatrix.geometricForm M v w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a a.2
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  exact hp.ne' (this v hspan)

theorem g_indep (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : P1APPA.IsClu χ C) : LinearIndepOn ℝ (P1APPA.g cs χ C) ↑C := by
  classical
  rw [linearIndepOn_finset_iff]
  intro c hc b hb
  have h := congrArg (fun v => CoxeterMatrix.geometricForm M v (P1APPA.lamb χ b)) hc
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single b] at h
  · exact (mul_eq_zero.1 h).resolve_right (HXP1APPAAux.pair_ne χ hC hb)
  · intro a ha hab
    rw [((g_wall χ hC ha _).2 rfl).2 b hb hab.symm, mul_zero]
  · exact fun h => absurd hb h

theorem wallsC : REM1.WALLS := by
  classical
  intro B W _ _ M _ _ cs χ
  refine ⟨fun C hC => ⟨fun a ha r => g_wall χ hC ha r, fun v x => ?_⟩, fun f hf => ?_⟩
  · have hind := lam_indep χ hC
    have key : ∀ (v : B →₀ ℝ) (x : (B →₀ ℝ) → ℝ), v = ∑ a ∈ C, x a • P1APPA.lamb χ a → ∀ a ∈ C,
          x a = CoxeterMatrix.geometricForm M (P1APPA.g cs χ C a) v /
            CoxeterMatrix.geometricForm M (P1APPA.g cs χ C a) (P1APPA.lamb χ a) := by
      rintro v x rfl a ha
      have hne : CoxeterMatrix.geometricForm M (P1APPA.g cs χ C a) (P1APPA.lamb χ a) ≠ 0 := HXP1APPAAux.pair_ne χ hC ha
      rw [eq_div_iff hne, map_sum, Finset.sum_eq_single a]
      · rw [map_smul, smul_eq_mul]
      · intro b hb hba
        rw [map_smul, ((g_wall χ hC ha _).2 rfl).2 b hb hba, smul_zero]
      · exact fun h => absurd ha h
    refine ⟨key v x, fun h => ?_⟩
    have hspan : v ∈ Submodule.span ℝ (Set.range fun a : C => P1APPA.lamb χ (a : B →₀ ℝ)) := by
      rw [hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hC.2, Module.finrank_finsupp_self])]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
    let c' : (B →₀ ℝ) → ℝ := fun a => if h : a ∈ C then c ⟨a, h⟩ else 0
    have hv : v = ∑ a ∈ C, c' a • P1APPA.lamb χ a := by
      rw [← hc, ← Finset.sum_coe_sort C]
      exact Finset.sum_congr rfl fun a _ => by simp [c']
    have h2 := key v c' hv
    rw [Finset.sum_congr rfl fun a ha => by rw [h a ha, ← h2 a ha]]
    exact hv
  · obtain ⟨⟨C, ⟨hC, hfC, hs⟩, _⟩, hP⟩ := P1APPA.unitProof_P1APPA.2.2.2.2.1 B W M cs χ f hf 1 (Or.inl rfl)
    rw [← hP C hC hfC hs]
    have hgr : ∀ C, P1APPA.IsClu χ C → f ⊆ C → ∀ a ∈ C \ f, P1APPA.g cs χ C a ∈
        {r | r ∈ roots cs ∧ ∀ b ∈ f, CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0} := by
      intro C hC hfC a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
      have h := (g_wall χ hC ha1 _).2 rfl
      exact ⟨h.1.1, fun b hb => h.2 b (hfC hb) fun e => ha2 (e ▸ hb)⟩
    have hsp : ∀ v : B →₀ ℝ, (∀ b ∈ f, CoxeterMatrix.geometricForm M v (P1APPA.lamb χ b) = 0) →
        v ∈ Submodule.span ℝ (P1APPA.g cs χ C '' ↑(C \ f)) := by
      intro v hv
      let G := CoxeterMatrix.geometricForm M
      have hz : v - ∑ a ∈ C \ f, (G v (P1APPA.lamb χ a) / G (P1APPA.g cs χ C a) (P1APPA.lamb χ a)) • P1APPA.g cs χ C a = 0 := by
        refine orth_zero χ hC fun b hb => ?_
        simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        by_cases hbf : b ∈ f
        · rw [hv b hbf, Finset.sum_eq_zero, sub_zero]
          intro a ha
          rw [(hgr C hC hfC a ha).2 b hbf, mul_zero]
        · rw [Finset.sum_eq_single b, div_mul_cancel₀ _ (HXP1APPAAux.pair_ne χ hC hb), sub_self]
          · intro a ha hab
            rw [((g_wall χ hC (Finset.mem_sdiff.1 ha).1 _).2 rfl).2 b hb hab.symm, mul_zero]
          · exact fun h => absurd (Finset.mem_sdiff.2 ⟨hb, hbf⟩) h
      rw [sub_eq_zero.1 hz]
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    have hle : Submodule.span ℝ (P1APPA.g cs χ C '' ↑(C \ f)) ≤
        Submodule.span ℝ {r | r ∈ roots cs ∧ ∀ b ∈ f, CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0} := by
      refine Submodule.span_mono ?_
      rintro _ ⟨a, ha, rfl⟩
      exact hgr C hC hfC a ha
    have horth : ∀ v ∈ Submodule.span ℝ {r | r ∈ roots cs ∧ ∀ b ∈ f, CoxeterMatrix.geometricForm M r (P1APPA.lamb χ b) = 0},
        ∀ b ∈ f, CoxeterMatrix.geometricForm M v (P1APPA.lamb χ b) = 0 := by
      intro v hv b hb
      induction hv using Submodule.span_induction with
      | mem x hx => exact hx.2 b hb
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    have hind' : ∀ C, P1APPA.IsClu χ C → LinearIndepOn ℝ (P1APPA.g cs χ C) ↑(C \ f) := fun C hC =>
      (g_indep χ hC).mono (Finset.coe_subset.2 Finset.sdiff_subset)
    refine ⟨Finset.finite_toSet _, ?_, fun C hC hfC => ⟨hind' C hC, hgr C hC hfC⟩, fun v => ⟨horth v, fun h => hle (hsp v h)⟩, ?_⟩
    swap
    · rw [le_antisymm (fun v hv => hsp v (horth v hv)) hle, Set.image_eq_range]
      have h1 := finrank_span_eq_card (hind' C hC)
      rw [h1, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hfC, Nat.sub_add_cancel (Finset.card_le_card hfC), hC.2]
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn ((g_injOn χ hC).mono (by intro x hx; exact (Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)).1)),
      Finset.card_sdiff_of_subset hfC, Nat.sub_add_cancel (Finset.card_le_card hfC), hC.2]

theorem goodC : REM1.GOOD := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm
  obtain ⟨hbij, _, hp1, hp0, _⟩ := P1SEC2.unitProof_P1SEC2.1 B W M cs hirr χ m hm
  have hh : 0 < χ.order := orderOf_pos _
  have big : ∀ {n k : ℕ}, n < χ.order → 1 ≤ k → k ≤ m → n + 1 + (k - 1) * χ.order ≤ m * χ.order := by
    intro n k hn h1 h2
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have := Nat.mul_le_mul_right χ.order h2
    rw [Nat.add_mul] at this
    simp only [Nat.add_sub_cancel]
    omega
  have hposs : ∀ a ∈ labelsM cs m, a.1 ∈ positiveRoots cs → 1 ≤ pos χ m a ∧ pos χ m a ≤ m * χ.order := by
    intro a ha hpa
    rcases pos_cases hirr χ m ha with ⟨i, rfl, _⟩ | ⟨_, h1, h2, n, hn, _, he⟩
    · have h1 := hpa.2 i
      have h2 := h1
      simp [simpleRoot] at h2
      exfalso; linarith
    · rw [he]; exact ⟨by omega, big hn h1 h2⟩
  have hneg : ∀ a ∈ labelsM cs m, a.1 ∉ positiveRoots cs → pos χ m a = 0 ∨ pos χ m a = m * χ.order + 1 := by
    intro a ha hpa
    rcases pos_cases hirr χ m ha with ⟨i, _, he⟩ | ⟨h, _⟩
    · rw [he]; split_ifs <;> simp
    · exact absurd h hpa
  have hP : ∀ a ∈ labelsM cs m, a.1 ∈ positiveRoots cs → pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = pos χ m a - 1 :=
    fun a ha h => hp1 a ha (hposs a ha h).1
  have hN : ∀ a ∈ labelsM cs m, a.1 ∉ positiveRoots cs → pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = m * χ.order ∨
          pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = m * χ.order + 1 := by
    intro a ha h
    rcases hneg a ha h with h0 | h1
    · exact Or.inr (hp0 a ha h0)
    · left; rw [hp1 a ha (by omega), h1]; omega
  have hiff : ∀ a ∈ labelsM cs m, (a.1 ∈ positiveRoots cs ↔ pos (P1T51B.swapC χ) m (P1T51B.H χ m a) < m * χ.order) := by
    intro a ha
    constructor
    · intro h; rw [hP a ha h]; have := hposs a ha h; omega
    · intro h; by_contra hn; rcases hN a ha hn with h' | h' <;> omega
  have honto : ∀ b ∈ labelsM cs m, pos (P1T51B.swapC χ) m b < m * χ.order → ∃ a ∈ labelsM cs m, a.1 ∈ positiveRoots cs ∧ P1T51B.H χ m a = b := by
    intro b hb h
    obtain ⟨a, ha, rfl⟩ := hbij.surjOn (Finset.mem_coe.2 hb)
    exact ⟨a, Finset.mem_coe.1 ha, (hiff a (Finset.mem_coe.1 ha)).2 h, rfl⟩
  refine ⟨fun a ha => ⟨hiff a ha, hN a ha, fun h => HXP1T51BAux.positive_halfStep χ h⟩, honto, fun a ha b hb h1 h2 => ?_, fun ρ hρ => ?_⟩
  · rw [hP a ha h1, hP b hb h2]; have := hposs a ha h1; have := hposs b hb h2; omega
  · intro Good
    refine ⟨fun f hf hfp C hC => ?_, fun f hf hfp => ?_, fun C hC hG => ?_⟩
    · obtain ⟨D, hD, hDp, hfD, hDf⟩ := HXP1T51BAux.firstPositiveLift χ hirr hm hρ hf hfp
      have : C = D.image (P1T51B.H χ m) := by
        by_contra hne
        exact HXP1T51BAux.P1MIN3.lexLt_asymm ρ _ _ (hC.2.2 _ hDf.1 hDf.2.1 (Ne.symm hne)) (hDf.2.2 _ hC.1 hC.2.1 hne)
      rw [this]
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨a, HXP1T51BAux.P1MIN3.cl_sub_labels hD ha, hDp a ha, rfl⟩
    · obtain ⟨D, hD, hDp, hfD, _⟩ := HXP1T51BAux.firstPositiveLift χ hirr hm hρ hf hfp
      exact ⟨D, hD, hfD, hDp⟩
    · have hex : ∀ k ∈ C, ∀ l ∈ labelsM cs m, ρ l < ρ k → Good (insert l (C.erase k)) := by
        intro k hk l hl hlt b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · refine honto b hl ?_
          obtain ⟨a, ha, hap, hak⟩ := hG k hk
          have h1 := (hiff a ha).1 hap
          rw [hak] at h1
          refine lt_of_le_of_lt ?_ h1
          by_contra hlt'
          exact absurd (hρ.2 k (HXP1T51BAux.P1MIN3.cl_sub_labels hC hk) b hl (not_le.1 hlt')) (by omega)
        · exact hG b (Finset.mem_of_mem_erase hb)
      refine ⟨fun k hk l hl hlt _ => hex k hk l hl hlt, fun k => ?_⟩
      rw [dset_iff hirr hρ hC]
      constructor
      · rintro ⟨hk, l, hl, h1, h2⟩; exact ⟨hk, l, hl, h2, h1, hex k hk l hl h2⟩
      · rintro ⟨hk, l, hl, h1, h2, _⟩; exact ⟨hk, l, hl, h2, h1⟩

end HXREM1Aux

open scoped Classical RealInnerProductSpace in
theorem HXREM1Aux.liftC : REM1.LIFTREM := by
  classical
  intro V _ _ _ Φ Δ L Γ _ y D hΦ hΔ hn hy hD h1 h2
  obtain ⟨δ, hδ⟩ := P1LIFT.exists_ht hΦ hΔ
  have H : P1LIFT.Hyp Φ Δ Γ y D δ := ⟨hΦ, hΔ, hδ, hy, hD, h1, h2⟩
  refine ⟨fun C hC => ?_, fun C => ⟨fun k hk => ⟨fun r => ?_, H.wall_ne C hk⟩, H.wall_inj C, ?_⟩⟩
  · exact Finset.subset_empty.1 ((h1 C ∅ (Finset.empty_subset _)).1 fun C' _ => hC C')
  · have hw := H.wall_mem C hk
    have hg : P1LIFT.wallRoot Φ Δ y C.1 k ∈ P1LIFT.posPerp Φ Δ y (C.1.erase k) :=
      (P1LIFT.mem_posPerp hδ).2 ⟨hw.1, hw.2.1, fun a ha => hw.2.2 a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)⟩
    refine ⟨fun hr => ?_, fun h => h ▸ hg⟩
    obtain ⟨r1, r2, r3⟩ := (P1LIFT.mem_posPerp hδ).1 hr
    set g := P1LIFT.wallRoot Φ Δ y C.1 k with hgdef
    have hne : ⟪g, y k⟫ ≠ 0 := H.wall_ne C hk
    set c := ⟪r, y k⟫ / ⟪g, y k⟫ with hc
    have hz : r - c • g = 0 := by
      have h4 : ∀ v ∈ Submodule.span ℝ (y '' (C.1 : Set L)), ⟪r - c • g, v⟫ = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, ha, rfl⟩ := hx
          rw [inner_sub_left, real_inner_smul_left]
          by_cases hak : a = k
          · rw [hak, hc, div_mul_cancel₀ _ hne, sub_self]
          · rw [r3 a (Finset.mem_erase.2 ⟨hak, ha⟩), hw.2.2 a ha hak, mul_zero, sub_zero]
        | zero => exact inner_zero_right _
        | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
        | smul t u _ hu => rw [real_inner_smul_right, hu, mul_zero]
      exact inner_self_eq_zero.1 (h4 _ (by rw [(hy C).2]; trivial))
    have hr' : r = c • g := sub_eq_zero.1 hz
    rcases hΦ.line g hw.1 c (hr' ▸ r1) with h | h
    · rw [hr', h, one_smul]
    · exfalso
      rw [hr', h, neg_one_smul, inner_neg_left] at r2
      linarith [hw.2.1]
  · rw [← (h2 C).2, Finset.card_image_of_injOn (H.wall_inj C), Finset.card_sdiff_of_subset (hD C),
      Nat.sub_add_cancel (Finset.card_le_card (hD C)), hn _ C.2]

end PartE

section PartF

open F1 F16 FUSS P1OF

namespace HXREM1Aux

open L85NonsplitCore in
theorem graph_conn {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) (hcard : ∀ s ∈ K, s.card ≤ 2)
    (hcm : IsCM K) (hd : dim K = 1) : (P1CONN.gr K ∅).Connected := by
  classical
  have h0 := hcm.2 ∅ hK.1 0 (by rw [F1.link, Finset.filter_true_of_mem (by simpa using fun a h => h), hd]; norm_num)
  rw [F1.link, Finset.filter_true_of_mem (by simpa using fun a h => h), homology_subsingleton_iff] at h0
  let G := P1CONN.gr K ∅
  let vx : {v : V // {v} ∈ K ∧ v ∉ (∅ : Finset V)} → F1.faces K 0 := fun v => ⟨{v.1}, by simp [F1.faces, v.2.1]⟩
  have hsup : 1 < K.sup Finset.card := by unfold dim at hd; omega
  obtain ⟨t, ht, htc⟩ := Finset.lt_sup_iff.1 hsup
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
  refine { preconnected := ?_, nonempty := ⟨⟨p, hK.2 t ht _ (Finset.singleton_subset_iff.2 hp), Finset.notMem_empty _⟩⟩ }
  intro x y
  let χ : V → ℤ := fun v => if ∃ h, G.Reachable x ⟨v, h⟩ then 1 else 0
  let ψ : F1.Chains K 0 →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ fun s => ∑ v ∈ s.1, χ v
  have hψ : ∀ s : F1.faces K 0, ψ (Pi.single s 1) = ∑ v ∈ s.1, χ v := by
    intro s; simp only [ψ]; rw [Fintype.linearCombination_apply_single, one_smul]
  have hψ' : ∀ c, ψ c = ∑ s, c s * ∑ v ∈ s.1, χ v := by
    intro c; simp only [ψ]; rw [Fintype.linearCombination_apply]; rfl
  have hzero : ∀ e, ψ (F1.bd K (0 + 1) 0 e) = 0 := by
    have : ψ ∘ₗ F1.bd K (0 + 1) 0 = 0 := by
      refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.zero_apply]
      obtain ⟨s, hs⟩ := s
      have hm := Finset.mem_filter.1 hs
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (show s.card = 2 by have := hm.2; omega)
      have hu : {u} ∈ K := hK.2 _ hm.1 _ (by simp)
      have hv : {v} ∈ K := hK.2 _ hm.1 _ (by simp)
      have hadj : G.Adj ⟨u, hu, Finset.notMem_empty _⟩ ⟨v, hv, Finset.notMem_empty _⟩ := ⟨huv, hm.1⟩
      have hχ : χ u = χ v := by
        have : (∃ h, G.Reachable x ⟨u, h⟩) ↔ ∃ h, G.Reachable x ⟨v, h⟩ :=
          ⟨fun ⟨_, r⟩ => ⟨⟨hv, Finset.notMem_empty _⟩, r.trans hadj.reachable⟩, fun ⟨_, r⟩ => ⟨⟨hu, Finset.notMem_empty _⟩, r.trans hadj.symm.reachable⟩⟩
        simp only [χ, this]
      rw [hψ']
      have e1 : ({u, v} : Finset V).erase u = {v} := by rw [Finset.erase_insert]; simpa using huv
      have e2 : ({u, v} : Finset V).erase v = {u} := by rw [Finset.pair_comm, Finset.erase_insert]; simpa using huv.symm
      have hsg : F1.sign ({u, v} : Finset V) u + F1.sign ({u, v} : Finset V) v = 0 := by
        have aux : ∀ a b : V, a < b → F1.sign ({a, b} : Finset V) a + F1.sign ({a, b} : Finset V) b = 0 := by
          intro a b hab
          have f1 : ({a, b} : Finset V).filter (fun x => x < a) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl)
            · exact lt_irrefl _
            · exact hab.asymm
          have f2 : ({a, b} : Finset V).filter (fun x => x < b) = {a} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · rfl
              · exact absurd h (lt_irrefl _)
            · rintro rfl; exact ⟨Or.inl rfl, hab⟩
          simp [F1.sign, f1, f2]
        rcases lt_or_gt_of_ne huv with h | h
        · exact aux u v h
        · rw [Finset.pair_comm, add_comm]; exact aux v u h
      have hb : ∀ t : F1.faces K 0, F1.bd K (0 + 1) 0 (Pi.single ⟨{u, v}, hs⟩ 1) t =
          (if t = vx ⟨v, hv, Finset.notMem_empty _⟩ then F1.sign ({u, v} : Finset V) u else 0) +
          (if t = vx ⟨u, hu, Finset.notMem_empty _⟩ then F1.sign ({u, v} : Finset V) v else 0) := by
        intro t
        rw [bd_single]
        change (∑ x ∈ ({u, v} : Finset V), if ({u, v} : Finset V).erase x = t.1 then F1.sign ({u, v} : Finset V) x else 0) = _
        rw [Finset.sum_pair huv, e1, e2]
        simp only [vx, Subtype.ext_iff, eq_comm]
      simp only [hb, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [vx, Finset.sum_singleton, hχ, ← add_mul, hsg, zero_mul]
    exact fun e => LinearMap.congr_fun this e
  have hcyc : F1.bd K 0 (0 - 1) (Pi.single (vx y) 1 - Pi.single (vx x) 1) = 0 := by
    funext t
    rw [map_sub, Pi.sub_apply, bd_single, bd_single, bdMatrix_vertex, bdMatrix_vertex]
    simp
  obtain ⟨e, he⟩ := h0 _ hcyc
  have h1 := hzero e
  rw [he, map_sub, hψ, hψ] at h1
  simp only [vx, Finset.sum_singleton] at h1
  have hx : χ x.1 = 1 := ite_eq_left ⟨x.2, SimpleGraph.Reachable.refl x⟩
  rw [hx] at h1
  by_contra hn
  have hy : χ y.1 = 0 := ite_eq_right (by rintro ⟨_, h⟩; exact hn h)
  rw [hy] at h1
  norm_num at h1

theorem rem_complex {V : Type} [DecidableEq V] {K : Finset (Finset V)} (hK : IsComplex K) (S : Finset V) : IsComplex (P1CONN.rem K S) :=
  ⟨Finset.mem_filter.2 ⟨hK.1, Finset.disjoint_empty_left S⟩, fun s hs t ht =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t ht, Finset.disjoint_of_subset_left ht (Finset.mem_filter.1 hs).2⟩⟩

theorem conn_rem {V : Type} [LinearOrder V] {K : Finset (Finset V)} (S : Finset V) (h : (P1CONN.gr (P1CONN.rem K S) ∅).Connected) :
    (P1CONN.gr K S).Connected := by
  classical
  have hm : ∀ s, s ∈ P1CONN.rem K S ↔ s ∈ K ∧ Disjoint s S := fun s => Finset.mem_filter
  let f : P1CONN.gr (P1CONN.rem K S) ∅ →g P1CONN.gr K S :=
    { toFun := fun v => ⟨v.1, ((hm _).1 v.2.1).1, Finset.disjoint_singleton_left.1 ((hm _).1 v.2.1).2⟩
      map_rel' := fun {a b} hab => ⟨hab.1, ((hm _).1 hab.2).1⟩ }
  have : Nonempty _ := h.nonempty.map f
  refine SimpleGraph.Connected.mk ?_
  intro x y
  have hx : ∀ x : {v : V // {v} ∈ K ∧ v ∉ S}, ∃ a, f a = x := fun x =>
    ⟨⟨x.1, (hm _).2 ⟨x.2.1, Finset.disjoint_singleton_left.2 x.2.2⟩, Finset.notMem_empty _⟩, rfl⟩
  obtain ⟨a, rfl⟩ := hx x
  obtain ⟨b, rfl⟩ := hx y
  exact (h.preconnected a b).map f

theorem rem_cm {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) (hcard : ∀ s ∈ K, s.card ≤ 2) (S : Finset V)
    (h : (P1CONN.gr K S).Connected) (h2 : ∃ u v, u ≠ v ∧ {u} ∈ K ∧ {v} ∈ K ∧ u ∉ S ∧ v ∉ S) :
    IsCM (P1CONN.rem K S) ∧ dim (P1CONN.rem K S) = 1 := by
  classical
  have hm : ∀ s, s ∈ P1CONN.rem K S ↔ s ∈ K ∧ Disjoint s S := fun s => Finset.mem_filter
  have hs := HXP1CONNAux.graph_shell (rem_complex hK S) (fun s hs => hcard s ((hm s).1 hs).1) ?_ ?_
  · exact ⟨HXP1C75AAux.isCM_of_shellable _ hs.1, hs.2⟩
  · obtain ⟨u, v, a, b, c, d, e⟩ := h2
    exact ⟨u, v, a, (hm _).2 ⟨b, Finset.disjoint_singleton_left.2 d⟩, (hm _).2 ⟨c, Finset.disjoint_singleton_left.2 e⟩⟩
  · intro u v hu hv
    have hu' := (hm _).1 hu
    have hv' := (hm _).1 hv
    obtain ⟨p⟩ := h.preconnected ⟨u, hu'.1, Finset.disjoint_singleton_left.1 hu'.2⟩ ⟨v, hv'.1, Finset.disjoint_singleton_left.1 hv'.2⟩
    have key : ∀ a b, (P1CONN.gr K S).Walk a b →
        Relation.ReflTransGen (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ P1CONN.rem K S) a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact .refl
      | @cons a b c hab _ ih =>
        refine .head ⟨hab.1, (hm _).2 ⟨hab.2, ?_⟩⟩ ih
        rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        exact ⟨a.2.2, b.2.2⟩
    exact key _ _ p

theorem graphC : REM1.GRAPHCM := by
  classical
  intro V _ K hK hcard
  have hr0 : P1CONN.rem K ∅ = K := Finset.filter_true_of_mem fun s _ => Finset.disjoint_empty_right s
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨graph_conn hK hcard h1 h2, ?_⟩
      have hsup : 1 < K.sup Finset.card := by unfold dim at h2; omega
      obtain ⟨t, ht, htc⟩ := Finset.lt_sup_iff.1 hsup
      exact ⟨t, ht, le_antisymm (hcard t ht) htc⟩
    · rintro ⟨h, s, hs, hs2⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hs2
      have := rem_cm hK hcard ∅ h ⟨u, v, huv, hK.2 _ hs _ (by simp), hK.2 _ hs _ (by simp), by simp, by simp⟩
      rwa [hr0] at this
  · intro hd k hk
    have hfin : {v : V | {v} ∈ K}.Finite := by
      by_contra h
      rw [Set.Infinite.ncard h] at hk; omega
    constructor
    · intro h S hS
      obtain ⟨h1, h2⟩ := h S hS
      exact conn_rem S (graph_conn (rem_complex hK S) (fun s hs => hcard s (Finset.mem_filter.1 hs).1) h1 (h2.trans hd))
    · intro h S hS
      rw [hd]
      refine rem_cm hK hcard S (h S hS) ?_
      have h1 : 1 < (hfin.toFinset \ S).card := by
        have := Finset.le_card_sdiff S hfin.toFinset
        rw [Set.ncard_eq_toFinset_card _ hfin] at hk
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h1
      simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu hv
      exact ⟨u, v, huv, hu.1, hv.1, hu.2, hv.2⟩

end HXREM1Aux

end PartF

section PartG

open F1 F16 FUSS P1OF

namespace REM1

/-- The eight labels of type `A₂`, `m = 2`, in the order of the positions `0, …, 7`: `-α₂, α₁¹, θ¹, α₂¹, α₁², θ², α₂², -α₁` (`a` is node 1, `b` is node 2). -/
noncomputable def lab2 {B : Type} (a b : B) : Fin 8 → (B →₀ ℝ) × ℕ :=
  ![(-simpleRoot b, 1), (simpleRoot a, 1), (simpleRoot a + simpleRoot b, 1), (simpleRoot b, 1),
    (simpleRoot a, 2), (simpleRoot a + simpleRoot b, 2), (simpleRoot b, 2), (-simpleRoot a, 1)]

/-- `α₁, α₂, θ`. -/
noncomputable def rt3 {B : Type} (a b : B) : Fin 3 → B →₀ ℝ := ![simpleRoot a, simpleRoot b, simpleRoot a + simpleRoot b]

/-- `1, s₁, s₂, s₁s₂, s₂s₁, s₁s₂s₁`. -/
def wd6 {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (a b : B) : Fin 6 → W :=
  ![1, cs.simple a, cs.simple b, cs.simple a * cs.simple b, cs.simple b * cs.simple a, cs.simple a * cs.simple b * cs.simple a]

/-- The two positions of the labels of the twelve clusters, first and second. -/
def p12 : Fin 12 → Fin 8 := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6]
def q12 : Fin 12 → Fin 8 := ![1, 4, 7, 2, 5, 3, 6, 4, 7, 5, 6, 7]

/-- The positions of the labels of `D(C)`. -/
def dd12 : Fin 12 → Finset (Fin 8) := ![∅, {4}, {7}, {2}, {5}, {3}, {6}, {3, 4}, {3, 7}, {4, 5}, {5, 6}, {6, 7}]

/-- The two wall roots, `0 = α₁`, `1 = α₂`, `2 = θ`. -/
def wr12 : Fin 12 → Fin 3 × Fin 3 :=
  ![(1, 0), (1, 0), (1, 0), (2, 1), (2, 1), (0, 2), (0, 2), (1, 0), (1, 0), (2, 1), (0, 2), (1, 0)]

/-- The numbers `|T(C, z)|` of the figure with the 72 facets: rows `1, s₁, s₂, s₁s₂, s₂s₁, s₁s₂s₁`. -/
def tt12 : Fin 6 → Fin 12 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2],
    ![1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2],
    ![1, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2],
    ![1, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2],
    ![1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

/-- The shares of `h`: coefficients of `1, q, q²`. -/
def sh12 : Fin 12 → ℕ × ℕ × ℕ :=
  ![(1, 4, 1), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 0, 6), (0, 0, 6), (0, 0, 6), (0, 0, 6), (0, 0, 6)]

/-- `col_C` of the two labels. -/
def co12 : Fin 12 → ℕ × ℕ :=
  ![(0, 0), (0, 1), (0, 2), (0, 1), (0, 2), (0, 1), (0, 2), (1, 1), (1, 2), (1, 2), (1, 2), (2, 2)]

/-- `(δ₀, δ₁, δ₂)` as indices of `wd6`: `γ = s₂s₁` is 4, `t_θ = s₁s₂s₁` is 5. -/
def de12 : Fin 12 → Fin 6 × Fin 6 × Fin 6 :=
  ![(4, 0, 0), (2, 1, 0), (2, 0, 1), (1, 5, 0), (1, 0, 5), (5, 2, 0), (5, 0, 2), (0, 4, 0), (0, 2, 1), (0, 1, 5), (0, 5, 2), (0, 0, 4)]

/-- `(π₁, π₂)` as indices of `wd6`. -/
def pi12 : Fin 12 → Fin 6 × Fin 6 :=
  ![(4, 4), (2, 4), (2, 2), (1, 4), (1, 1), (5, 4), (5, 5), (0, 4), (0, 2), (0, 1), (0, 5), (0, 0)]

/-- `N₂` on the six elements. -/
def nn6 : Fin 6 → ℕ := ![5, 2, 2, 0, 1, 2]

/-- The tables of the example `A₂`, `m = 2`, `J = {1}`, `K = {2}`. -/
def TAB2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a b : B), a ≠ b → (∀ t, t = a ∨ t = b) → χ.colour a = true → χ.colour b = false → M a b = 3 →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ 2 ρ →
      let L := lab2 a b
      let w := wd6 cs a b
      let c : Fin 12 → Finset ((B →₀ ℝ) × ℕ) := fun i => {L (p12 i), L (q12 i)}
      χ.order = 3 ∧ Function.Bijective w ∧ P1L61.gam χ = w 4 ∧ rootRefl cs (simpleRoot a + simpleRoot b) = w 5 ∧
      (Function.Injective L ∧ labelsM cs 2 = Finset.univ.image L ∧ ∀ i, pos χ 2 (L i) = i) ∧
      (Function.Injective c ∧ (∀ C, IsCl χ 2 C ↔ ∃ i, C = c i) ∧ ∀ i j, lexLt ρ (c i) (c j) ↔ i < j) ∧
      (∀ i, Dset χ 2 ρ (c i) = (dd12 i).image L ∧
        wallR cs (lamL χ) (c i) (L (p12 i)) = rt3 a b (wr12 i).1 ∧ wallR cs (lamL χ) (c i) (L (q12 i)) = rt3 a b (wr12 i).2 ∧
        (∀ k, (Tset cs χ 2 ρ (c i) (w k)).card = tt12 k i) ∧
        ((Finset.univ.filter fun k => tt12 k i = 0).card, (Finset.univ.filter fun k => tt12 k i = 1).card,
          (Finset.univ.filter fun k => tt12 k i = 2).card) = sh12 i) ∧
      (∀ i, (P1T64.col χ 2 ρ (c i) (L (p12 i)), P1T64.col χ 2 ρ (c i) (L (q12 i))) = co12 i ∧
        P1T64.del χ 2 ρ (c i) 0 = w (de12 i).1 ∧ P1T64.del χ 2 ρ (c i) 1 = w (de12 i).2.1 ∧ P1T64.del χ 2 ρ (c i) 2 = w (de12 i).2.2 ∧
        P1L61.gam χ * (P1L61.uf cs ρ (P1T64.Cge χ 2 ρ (c i) 1))⁻¹ = w (pi12 i).1 ∧
        P1L61.gam χ * (P1L61.uf cs ρ (P1T64.Cge χ 2 ρ (c i) 2))⁻¹ = w (pi12 i).2 ∧
        P1T63.piC cs χ 2 ρ (c i) = w (pi12 i).1) ∧
      (∀ k, F9.reflLength cs (w k) = (![0, 1, 1, 2, 2, 1] : Fin 6 → ℕ) k) ∧
      (∀ k, P1T64.leT cs (w k) (P1L61.gam χ) ↔ k ≠ 3) ∧
      ∀ k, k ≠ 3 → P1T64.Nm cs χ 2 (w k) = nn6 k

end REM1

namespace HXREM1Tab

open private HXP1EX22Aux.OrderedNodes HXP1EX22Aux.OrderedNodes.mk HXP1EX22Aux.OrderedNodes.a HXP1EX22Aux.OrderedNodes.b HXP1EX22Aux.OrderedNodes.ne
  HXP1EX22Aux.OrderedNodes.cover HXP1EX22Aux.OrderedNodes.black HXP1EX22Aux.OrderedNodes.white HXP1EX22Aux.OrderedNodes.three HXP1EX22Aux.colour_prods HXP1EX22Aux.order_three HXP1EX22Aux.plane HXP1EX22Aux.plane_a
  HXP1EX22Aux.plane_b HXP1EX22Aux.expand HXP1EX22Aux.point HXP1EX22Aux.point_inj HXP1EX22Aux.point_a HXP1EX22Aux.point_b
  HXP1EX22Aux.point_neg HXP1EX22Aux.reflectBlack HXP1EX22Aux.reflectWhite HXP1EX22Aux.reflect_a HXP1EX22Aux.reflect_b
  HXP1EX22Aux.action HXP1EX22Aux.sixWords HXP1EX22Aux.word_action HXP1EX22Aux.all_actions HXP1EX22Aux.positives
  HXP1EX22Aux.point_pos HXP1EX22Aux.rootCode HXP1EX22Aux.colourCode HXP1EX22Aux.label HXP1EX22Aux.label_inj HXP1EX22Aux.labEmb
  HXP1EX22Aux.neg_a HXP1EX22Aux.neg_b HXP1EX22Aux.labels_eq HXP1EX22Aux.position HXP1EX22Aux.edges HXP1EX22Aux.cluster_codes
  HXP1EX22Aux.ordered_codes HXP1EX22Aux.lex_codes HXP1EX22Aux.restriction_eq HXP1EX22Aux.weightCode HXP1EX22Aux.scaled
  HXP1EX22Aux.lam_coords HXP1EX22Aux.edgeAt HXP1EX22Aux.edgeEmb HXP1EX22Aux.edges_listed HXP1EX22Aux.order_edges
  HXP1EX22Aux.earlier HXP1EX22Aux.earlier_eq from Library.Steps.P1ex22

open REM1

set_option linter.unusedSectionVars false

local notation "σ" => CoxeterSystem.geometricRepresentation

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- Sorted lists with the same members are equal. -/
theorem sorted_eq {A : Type} (ρ : A → ℕ) (l₁ l₂ : List A) (h1 : l₁.Pairwise fun a b => ρ a < ρ b) (h2 : l₂.Pairwise fun a b => ρ a < ρ b)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t => exact absurd ((h b).2 List.mem_cons_self) List.not_mem_nil
  | cons a s ih =>
    cases l₂ with
    | nil => exact absurd ((h a).1 List.mem_cons_self) List.not_mem_nil
    | cons b t =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with e | e
        · exact e
        · rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with e' | e'
          · exact e'.symm
          · exact absurd (h1.1 b e') (lt_asymm (h2.1 a e))
      subst hab
      rw [ih t h1.2 h2.2 fun x => ?_]
      constructor
      · intro hx
        rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
        · subst e; exact absurd (h1.1 x hx) (lt_irrefl _)
        · exact e
      · intro hx
        rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
        · subst e; exact absurd (h2.1 x hx) (lt_irrefl _)
        · exact e

def mulc : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 3, 2, 5, 4], ![2, 4, 0, 5, 1, 3], ![3, 5, 1, 4, 0, 2], ![4, 2, 5, 0, 3, 1], ![5, 3, 4, 1, 2, 0]]
def invc : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
def rc : Fin 8 → Fin 6 := ![2, 1, 5, 2, 1, 5, 2, 1]

theorem irr (F : HXP1EX22Aux.OrderedNodes χ) : IsIrreducible M := by
  refine ⟨⟨(HXP1EX22Aux.OrderedNodes.a F)⟩, ?_⟩
  have hadj : (coxeterGraph M).Adj (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) := ⟨(HXP1EX22Aux.OrderedNodes.ne F), Or.inl (by change M (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) ≠ 2; rw [(HXP1EX22Aux.OrderedNodes.three F)]; norm_num)⟩
  have hne : Nonempty B := ⟨(HXP1EX22Aux.OrderedNodes.a F)⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  rcases (HXP1EX22Aux.OrderedNodes.cover F) x with rfl | rfl <;> rcases (HXP1EX22Aux.OrderedNodes.cover F) y with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

theorem wd_eq (F : HXP1EX22Aux.OrderedNodes χ) (k : Fin 6) : wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) k = HXP1EX22Aux.sixWords F k := by
  fin_cases k <;> simp [wd6, HXP1EX22Aux.sixWords, mul_assoc]

theorem wd_act (F : HXP1EX22Aux.OrderedNodes χ) (k : Fin 6) (z : ℤ × ℤ) : σ cs (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) k) (HXP1EX22Aux.point F z) = HXP1EX22Aux.point F (HXP1EX22Aux.action k z) := by
  rw [wd_eq]; exact HXP1EX22Aux.word_action F k z

/-- Two elements that agree on `α₁` and `α₂` are equal. -/
theorem w_ext (F : HXP1EX22Aux.OrderedNodes χ) {u v : W} (h1 : σ cs u (HXP1EX22Aux.point F (1, 0)) = σ cs v (HXP1EX22Aux.point F (1, 0)))
    (h2 : σ cs u (HXP1EX22Aux.point F (0, 1)) = σ cs v (HXP1EX22Aux.point F (0, 1))) : u = v := by
  apply Glue.geometricRepresentation_injective cs
  refine LinearMap.ext fun x => ?_
  rw [HXP1EX22Aux.point_a] at h1
  rw [HXP1EX22Aux.point_b] at h2
  rw [← HXP1EX22Aux.expand F x]
  unfold HXP1EX22Aux.plane
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

theorem wd_mul (F : HXP1EX22Aux.OrderedNodes χ) (i j : Fin 6) : wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) i * wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) j = wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) (mulc i j) := by
  have h : ∀ i j : Fin 6, HXP1EX22Aux.action i (HXP1EX22Aux.action j (1, 0)) = HXP1EX22Aux.action (mulc i j) (1, 0) ∧ HXP1EX22Aux.action i (HXP1EX22Aux.action j (0, 1)) = HXP1EX22Aux.action (mulc i j) (0, 1) := by decide
  apply w_ext F <;> rw [Glue.geometricRepresentation_mul_apply, wd_act, wd_act, wd_act]
  · rw [(h i j).1]
  · rw [(h i j).2]

theorem wd_inv (F : HXP1EX22Aux.OrderedNodes χ) (i : Fin 6) : (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) i)⁻¹ = wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) (invc i) := by
  rw [inv_eq_iff_mul_eq_one, wd_mul, (by decide : ∀ i : Fin 6, mulc i (invc i) = 0) i]
  rfl

theorem wd_bij (F : HXP1EX22Aux.OrderedNodes χ) : Function.Bijective (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F)) := by
  constructor
  · intro i j h
    have h1 := wd_act F i (1, 0)
    have h2 := wd_act F i (0, 1)
    rw [h, wd_act] at h1 h2
    exact (by decide : ∀ i j : Fin 6, HXP1EX22Aux.action j (1, 0) = HXP1EX22Aux.action i (1, 0) → HXP1EX22Aux.action j (0, 1) = HXP1EX22Aux.action i (0, 1) → i = j) i j
      (HXP1EX22Aux.point_inj F h1) (HXP1EX22Aux.point_inj F h2)
  · intro w
    obtain ⟨k, hk⟩ := HXP1EX22Aux.all_actions F w
    exact ⟨k, w_ext F (by rw [wd_act, hk]) (by rw [wd_act, hk])⟩

theorem lab_eq (F : HXP1EX22Aux.OrderedNodes χ) (i : Fin 8) : lab2 (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) i = HXP1EX22Aux.label F i := by
  fin_cases i <;> simp [lab2, HXP1EX22Aux.label, HXP1EX22Aux.rootCode, HXP1EX22Aux.colourCode, HXP1EX22Aux.point, HXP1EX22Aux.plane]

theorem gam_wd (F : HXP1EX22Aux.OrderedNodes χ) : P1L61.gam χ = wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) 4 := by
  unfold P1L61.gam; rw [(HXP1EX22Aux.colour_prods F).1, (HXP1EX22Aux.colour_prods F).2]; rfl

theorem root_theta (F : HXP1EX22Aux.OrderedNodes χ) : rootRefl cs (simpleRoot (HXP1EX22Aux.OrderedNodes.a F) + simpleRoot (HXP1EX22Aux.OrderedNodes.b F)) = wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) 5 := by
  have h : σ cs (cs.simple (HXP1EX22Aux.OrderedNodes.a F)) (simpleRoot (HXP1EX22Aux.OrderedNodes.b F)) = simpleRoot (HXP1EX22Aux.OrderedNodes.a F) + simpleRoot (HXP1EX22Aux.OrderedNodes.b F) := by
    rw [← HXP1EX22Aux.point_b F, HXP1EX22Aux.reflect_a]; simp [HXP1EX22Aux.point, HXP1EX22Aux.plane, HXP1EX22Aux.reflectBlack]
  rw [← h, F48.RootApi.rootRefl_conj cs (Glue.simpleRoot_mem_roots cs _), F48.RootApi.rootRefl_simpleRoot, cs.inv_simple]
  rfl

theorem refl_wd (F : HXP1EX22Aux.OrderedNodes χ) (i : Fin 8) : rootRefl cs (HXP1EX22Aux.label F i).1 = wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) (rc i) := by
  rw [← lab_eq]
  have ha := F48.RootApi.rootRefl_simpleRoot cs (HXP1EX22Aux.OrderedNodes.a F)
  have hb := F48.RootApi.rootRefl_simpleRoot cs (HXP1EX22Aux.OrderedNodes.b F)
  have hna := (F48.RootApi.rootRefl_neg cs (Glue.simpleRoot_mem_roots cs (HXP1EX22Aux.OrderedNodes.a F))).trans ha
  have hnb := (F48.RootApi.rootRefl_neg cs (Glue.simpleRoot_mem_roots cs (HXP1EX22Aux.OrderedNodes.b F))).trans hb
  have ht := root_theta F
  fin_cases i
  · exact hnb
  · exact ha
  · exact ht
  · exact hb
  · exact ha
  · exact ht
  · exact hb
  · exact hna

/-- The product `u(S)` in codes. -/
def ufc (s : Finset (Fin 8)) : Fin 6 := ((List.finRange 8).filter (· ∈ s)).foldr (fun i acc => mulc (rc i) acc) 0

theorem uf_code (F : HXP1EX22Aux.OrderedNodes χ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hr : StrictMono fun i => ρ (HXP1EX22Aux.label F i)) (s : Finset (Fin 8)) :
    P1L61.uf cs ρ (s.map (HXP1EX22Aux.labEmb F)) = wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) (ufc s) := by
  classical
  have hinj : Set.InjOn ρ ↑(s.map (HXP1EX22Aux.labEmb F)) := by
    intro x hx y hy h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    exact congrArg (HXP1EX22Aux.label F) (hr.injective h)
  obtain ⟨h1, h2⟩ := HXP1T64Aux.ordList (s.map (HXP1EX22Aux.labEmb F)) ρ hinj
  have hl : (s.map (HXP1EX22Aux.labEmb F)).toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) = ((List.finRange 8).filter (· ∈ s)).map (HXP1EX22Aux.label F) := by
    refine sorted_eq ρ _ _ h2 ?_ fun x => ?_
    · rw [List.pairwise_map]
      exact ((List.pairwise_lt_finRange 8).filter _).imp fun h => hr h
    · rw [h1, Finset.mem_map, List.mem_map]
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      rfl
  unfold P1L61.uf
  rw [hl, List.map_map]
  unfold ufc
  induction (List.finRange 8).filter (· ∈ s) with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.foldr_cons, ← wd_mul]
    exact congrArg (· * _) (refl_wd F i)

theorem pairing (F : HXP1EX22Aux.OrderedNodes χ) (z w : ℤ × ℤ) : CoxeterMatrix.geometricForm M (HXP1EX22Aux.point F z) (HXP1EX22Aux.scaled F w) =
    ((2 * z.1 * w.1 + 2 * z.2 * w.2 - z.1 * w.2 - z.2 * w.1 : ℤ) : ℝ) / 6 := by
  have hab : CoxeterMatrix.geometricForm M (simpleRoot (HXP1EX22Aux.OrderedNodes.a F)) (simpleRoot (HXP1EX22Aux.OrderedNodes.b F)) = -(1 / 2) := by
    rw [Glue.geometricForm_simpleRoot_simpleRoot, (HXP1EX22Aux.OrderedNodes.three F)]; push_cast; rw [Real.cos_pi_div_three]
  have hba : CoxeterMatrix.geometricForm M (simpleRoot (HXP1EX22Aux.OrderedNodes.b F)) (simpleRoot (HXP1EX22Aux.OrderedNodes.a F)) = -(1 / 2) := by
    rw [Glue.geometricForm_simpleRoot_simpleRoot, M.symmetric, (HXP1EX22Aux.OrderedNodes.three F)]; push_cast; rw [Real.cos_pi_div_three]
  simp only [HXP1EX22Aux.scaled, HXP1EX22Aux.point, HXP1EX22Aux.plane, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Glue.geometricForm_simpleRoot_self, hab, hba]
  push_cast
  ring

def rtc : Fin 3 → ℤ × ℤ := ![(1, 0), (0, 1), (1, 1)]

theorem rt_eq (F : HXP1EX22Aux.OrderedNodes χ) (j : Fin 3) : rt3 (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) j = HXP1EX22Aux.point F (rtc j) := by
  fin_cases j <;> simp [rt3, rtc, HXP1EX22Aux.point, HXP1EX22Aux.plane]

def wc (i : Fin 12) (k : Fin 8) : Fin 3 := if k = p12 i then (wr12 i).1 else (wr12 i).2

theorem edge_pq : ∀ i : Fin 12, HXP1EX22Aux.edgeAt i = {p12 i, q12 i} := by decide

theorem wall_code [Finite W] (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2) (i : Fin 12) (k : Fin 8) (hk : k ∈ HXP1EX22Aux.edgeAt i) :
    wallR cs (lamL χ) ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) (HXP1EX22Aux.label F k) = HXP1EX22Aux.point F (rtc (wc i k)) := by
  classical
  symm
  have hC : IsCl χ 2 ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) :=
    (HXP1EX22Aux.cluster_codes F hc _).2 ⟨_, by rw [HXP1EX22Aux.edges_listed]; exact Finset.mem_map_of_mem HXP1EX22Aux.edgeEmb (Finset.mem_univ i), rfl⟩
  refine HXP1SEC2Aux.wall_unique (irr F) χ 2 (by norm_num) hC (Finset.mem_map_of_mem (HXP1EX22Aux.labEmb F) hk) ?_ ?_
  · rw [HXP1EX22Aux.point_pos]
    exact (by decide : ∀ j : Fin 3, rtc j ∈ HXP1EX22Aux.positives) _
  · intro x hx hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hx
    have hlk : l ≠ k := fun h => hne (congrArg (HXP1EX22Aux.label F) h)
    change CoxeterMatrix.geometricForm M _ (lamL χ (HXP1EX22Aux.label F l)) = 0
    rw [HXP1EX22Aux.lam_coords, pairing]
    have : ∀ i : Fin 12, ∀ k ∈ HXP1EX22Aux.edgeAt i, ∀ l ∈ HXP1EX22Aux.edgeAt i, l ≠ k →
        2 * (rtc (wc i k)).1 * (HXP1EX22Aux.weightCode (HXP1EX22Aux.rootCode l)).1 + 2 * (rtc (wc i k)).2 * (HXP1EX22Aux.weightCode (HXP1EX22Aux.rootCode l)).2
          - (rtc (wc i k)).1 * (HXP1EX22Aux.weightCode (HXP1EX22Aux.rootCode l)).2 - (rtc (wc i k)).2 * (HXP1EX22Aux.weightCode (HXP1EX22Aux.rootCode l)).1 = 0 := by decide
    rw [this i k hk l hl hlk]
    simp

def tc (z : Fin 6) (i : Fin 12) : Finset (Fin 8) :=
  (HXP1EX22Aux.edgeAt i).filter fun k => k ∈ HXP1EX22Aux.earlier i ∨ -(HXP1EX22Aux.action z (rtc (wc i k))) ∈ HXP1EX22Aux.positives

def colc (i : Fin 12) (k : Fin 8) : ℕ :=
  (Finset.univ.filter fun l : Fin 8 => l ≠ k ∧ insert l ((HXP1EX22Aux.edgeAt i).erase k) ∈ HXP1EX22Aux.edges ∧ l < k).card

theorem col_code [Finite W] (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hr : StrictMono fun i => ρ (HXP1EX22Aux.label F i)) (i : Fin 12) (k : Fin 8) :
    P1T64.col χ 2 ρ ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) (HXP1EX22Aux.label F k) = colc i k := by
  classical
  unfold P1T64.col colc
  rw [HXP1EX22Aux.labels_eq F, Finset.filter_map, Finset.card_map]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
  have e1 : HXP1EX22Aux.labEmb F l ≠ HXP1EX22Aux.label F k ↔ l ≠ k := (HXP1EX22Aux.label_inj F).ne_iff
  have e2 : IsCl χ 2 (insert (HXP1EX22Aux.labEmb F l) (((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)).erase (HXP1EX22Aux.label F k))) ↔ insert l ((HXP1EX22Aux.edgeAt i).erase k) ∈ HXP1EX22Aux.edges := by
    have : insert (HXP1EX22Aux.labEmb F l) (((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)).erase (HXP1EX22Aux.label F k)) = (insert l ((HXP1EX22Aux.edgeAt i).erase k)).map (HXP1EX22Aux.labEmb F) := by
      rw [Finset.map_insert, Finset.map_erase]; rfl
    rw [this, HXP1EX22Aux.cluster_codes F hc]
    constructor
    · rintro ⟨s, hs, h⟩; rwa [← Finset.map_injective _ h]
    · exact fun h => ⟨_, h, rfl⟩
  have e3 : ρ (HXP1EX22Aux.labEmb F l) < ρ (HXP1EX22Aux.label F k) ↔ l < k := hr.lt_iff_lt
  rw [e1, e3]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [← e2]

theorem ceq_code [Finite W] (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hr : StrictMono fun i => ρ (HXP1EX22Aux.label F i)) (i : Fin 12) (n : ℕ) :
    P1T64.Ceq χ 2 ρ ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) n = ((HXP1EX22Aux.edgeAt i).filter fun k => colc i k = n).map (HXP1EX22Aux.labEmb F) ∧
    P1T64.Cge χ 2 ρ ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) n = ((HXP1EX22Aux.edgeAt i).filter fun k => n ≤ colc i k).map (HXP1EX22Aux.labEmb F) := by
  classical
  constructor
  · unfold P1T64.Ceq
    rw [Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun k _ => ?_
    change P1T64.col χ 2 ρ _ (HXP1EX22Aux.label F k) = n ↔ _
    rw [col_code F hc ρ hr]
  · unfold P1T64.Cge
    rw [Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun k _ => ?_
    change n ≤ P1T64.col χ 2 ρ _ (HXP1EX22Aux.label F k) ↔ _
    rw [col_code F hc ρ hr]

theorem tset_code [Finite W] (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ 2 ρ)
    (z : Fin 6) (i : Fin 12) :
    Tset cs χ 2 ρ ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) z) = (tc z i).map (HXP1EX22Aux.labEmb F) := by
  classical
  ext x
  rw [HXREM1Aux.mem_tset, HXP1EX22Aux.restriction_eq F hc ρ hρ, HXP1EX22Aux.earlier_eq]
  simp only [Finset.mem_map, tc, Finset.mem_filter]
  have key : ∀ k ∈ HXP1EX22Aux.edgeAt i, (IsNegRoot cs (σ cs (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) z) (wallR cs (lamL χ) ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) (HXP1EX22Aux.label F k))) ↔
      -(HXP1EX22Aux.action z (rtc (wc i k))) ∈ HXP1EX22Aux.positives) := by
    intro k hk
    rw [wall_code F hc i k hk, wd_act]
    unfold IsNegRoot
    rw [← HXP1EX22Aux.point_neg, HXP1EX22Aux.point_pos]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨⟨k, hk, rfl⟩, h⟩)
    · exact ⟨k, ⟨(Finset.mem_filter.1 hk).1, Or.inl hk⟩, rfl⟩
    · exact ⟨k, ⟨hk, Or.inr ((key k hk).1 h)⟩, rfl⟩
  · rintro ⟨k, ⟨hk, h | h⟩, rfl⟩
    · exact Or.inl ⟨k, h, rfl⟩
    · exact Or.inr ⟨⟨k, hk, rfl⟩, (key k hk).2 h⟩

theorem c_eq (F : HXP1EX22Aux.OrderedNodes χ) (d : DecidableEq ((B →₀ ℝ) × ℕ)) (i : Fin 12) :
    (@insert _ (Finset ((B →₀ ℝ) × ℕ)) (@Finset.instInsert _ d) (lab2 (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) (p12 i))
      {lab2 (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) (q12 i)}) = (HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F) := by
  rw [edge_pq, Finset.map_insert, Finset.map_singleton, lab_eq, lab_eq]
  convert rfl <;> rfl

theorem im_eq (F : HXP1EX22Aux.OrderedNodes χ) (d : DecidableEq ((B →₀ ℝ) × ℕ)) (s : Finset (Fin 8)) :
    @Finset.image _ _ d (lab2 (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F)) s = s.map (HXP1EX22Aux.labEmb F) := by
  rw [Finset.map_eq_image]
  ext x
  simp only [Finset.mem_image, lab_eq]
  rfl

theorem rl_code [Finite W] (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2) (k : Fin 6) :
    F9.reflLength cs (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) k) = (![0, 1, 1, 2, 2, 1] : Fin 6 → ℕ) k := by
  classical
  have h4 : F9.reflLength cs (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) 4) = 2 := by
    rw [← gam_wd, HXREM1Aux.gam_len, hc]
  have hr : ∀ i : Fin 8, F9.reflLength cs (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) (rc i)) = 1 := by
    intro i
    rw [← refl_wd]
    refine F48.RlApi.reflLength_of_isReflection cs (F48.RootApi.isReflection_rootRefl cs ?_)
    refine HXP1L24EAux.label_root cs (m := 2) (a := HXP1EX22Aux.label F i) ?_
    rw [HXP1EX22Aux.labels_eq F]
    exact Finset.mem_map_of_mem (HXP1EX22Aux.labEmb F) (Finset.mem_univ i)
  have h3 : F9.reflLength cs (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) 3) = 2 := by
    have : wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) 3 = (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) 4)⁻¹ := (wd_inv F 4).symm
    rw [this]
    exact (F48.RlApi.reflLength_inv cs _).trans h4
  fin_cases k
  · exact F48.RlApi.reflLength_one cs
  · exact hr 1
  · exact hr 0
  · exact h3
  · exact h4
  · exact hr 2

theorem nc_code [Finite W] (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2) (k : Fin 6) :
    P1T64.leT cs (wd6 cs (HXP1EX22Aux.OrderedNodes.a F) (HXP1EX22Aux.OrderedNodes.b F) k) (P1L61.gam χ) ↔ k ≠ 3 := by
  unfold P1T64.leT
  rw [gam_wd F, wd_inv, wd_mul, rl_code F hc, rl_code F hc, rl_code F hc]
  exact (by decide : ∀ k : Fin 6, (![0, 1, 1, 2, 2, 1] : Fin 6 → ℕ) k + (![0, 1, 1, 2, 2, 1] : Fin 6 → ℕ) (mulc (invc k) 4) =
    (![0, 1, 1, 2, 2, 1] : Fin 6 → ℕ) 4 ↔ k ≠ 3) k

theorem tab2 : REM1.TAB2 := by
  classical
  intro B W _ _ M _ _ cs χ a b hab hcov hba hwh hM ρ hρ
  have hc : Fintype.card B = 2 := by
    rw [← Finset.card_univ, show (Finset.univ : Finset B) = {a, b} by ext t; simp [hcov t], Finset.card_pair hab]
  let F : HXP1EX22Aux.OrderedNodes χ := HXP1EX22Aux.OrderedNodes.mk a b hab hcov hba hwh hM
  have hr := HXP1EX22Aux.ordered_codes F ρ hρ
  have C1 := c_eq F
  have I1 := im_eq F
  have LE := lab_eq F
  have hcyc := irr F
  have hcl : ∀ i, IsCl χ 2 ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) := fun i =>
    (HXP1EX22Aux.cluster_codes F hc _).2 ⟨_, by rw [HXP1EX22Aux.edges_listed]; exact Finset.mem_map_of_mem HXP1EX22Aux.edgeEmb (Finset.mem_univ i), rfl⟩
  intro L w c
  have hcE : ∀ i, c i = (HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F) := fun i => C1 _ i
  have hinjE : ∀ i j, HXP1EX22Aux.edgeAt i = HXP1EX22Aux.edgeAt j → i = j := by decide
  have hD : ∀ i, Dset χ 2 ρ (c i) = (HXP1EX22Aux.earlier i).map (HXP1EX22Aux.labEmb F) := fun i => by
    rw [hcE, HXP1EX22Aux.restriction_eq F hc ρ hρ, HXP1EX22Aux.earlier_eq]
  have hgam : P1L61.gam χ = w 4 := gam_wd F
  refine ⟨HXP1EX22Aux.order_three F, wd_bij F, hgam, root_theta F, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun i => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rl_code F hc, nc_code F hc, fun k hk => ?_⟩
  · intro i j h
    exact HXP1EX22Aux.label_inj F ((LE i).symm.trans (h.trans (LE j)))
  · rw [HXP1EX22Aux.labels_eq F]; exact (I1 _ _).symm
  · intro i
    exact (congrArg (pos χ 2) (LE i)).trans (HXP1EX22Aux.position F i)
  · intro i j h
    rw [hcE, hcE] at h
    exact hinjE i j (Finset.map_injective _ h)
  · intro C
    rw [HXP1EX22Aux.cluster_codes F hc]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [HXP1EX22Aux.edges_listed] at hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hs
      exact ⟨i, (hcE i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, by rw [HXP1EX22Aux.edges_listed]; exact Finset.mem_map_of_mem HXP1EX22Aux.edgeEmb (Finset.mem_univ i), (hcE i).symm⟩
  · intro i j
    rw [hcE, hcE, HXP1EX22Aux.lex_codes F ρ hr, HXP1EX22Aux.order_edges]
  · rw [hD, (by decide : ∀ i, HXP1EX22Aux.earlier i = dd12 i) i]; exact (I1 _ _).symm
  · rw [hcE, show L (p12 i) = HXP1EX22Aux.label F (p12 i) from LE _, wall_code F hc i _ ((by decide : ∀ i, p12 i ∈ HXP1EX22Aux.edgeAt i) i),
      (by decide : ∀ i, wc i (p12 i) = (wr12 i).1) i]
    exact (rt_eq F _).symm
  · rw [hcE, show L (q12 i) = HXP1EX22Aux.label F (q12 i) from LE _, wall_code F hc i _ ((by decide : ∀ i, q12 i ∈ HXP1EX22Aux.edgeAt i) i),
      (by decide : ∀ i, wc i (q12 i) = (wr12 i).2) i]
    exact (rt_eq F _).symm
  · intro k
    have := tset_code F hc ρ hρ k i
    rw [hcE, show w k = _ from rfl, this, Finset.card_map]
    exact (by decide : ∀ k i, (tc k i).card = tt12 k i) k i
  · revert i; decide
  · rw [hcE, show L (p12 i) = HXP1EX22Aux.label F (p12 i) from LE _, show L (q12 i) = HXP1EX22Aux.label F (q12 i) from LE _,
      col_code F hc ρ hr, col_code F hc ρ hr]
    exact (by decide : ∀ i, (colc i (p12 i), colc i (q12 i)) = co12 i) i
  · unfold P1T64.del
    rw [hcE, (ceq_code F hc ρ hr i 0).1, uf_code F ρ hr]
    exact congrArg w ((by decide : ∀ i, ufc ((HXP1EX22Aux.edgeAt i).filter fun k => colc i k = 0) = (de12 i).1) i)
  · unfold P1T64.del
    rw [hcE, (ceq_code F hc ρ hr i 1).1, uf_code F ρ hr]
    exact congrArg w ((by decide : ∀ i, ufc ((HXP1EX22Aux.edgeAt i).filter fun k => colc i k = 1) = (de12 i).2.1) i)
  · unfold P1T64.del
    rw [hcE, (ceq_code F hc ρ hr i 2).1, uf_code F ρ hr]
    exact congrArg w ((by decide : ∀ i, ufc ((HXP1EX22Aux.edgeAt i).filter fun k => colc i k = 2) = (de12 i).2.2) i)
  · rw [hcE, (ceq_code F hc ρ hr i 1).2, uf_code F ρ hr, wd_inv, gam_wd F, wd_mul]
    exact congrArg w ((by decide : ∀ i, mulc 4 (invc (ufc ((HXP1EX22Aux.edgeAt i).filter fun k => 1 ≤ colc i k))) = (pi12 i).1) i)
  · rw [hcE, (ceq_code F hc ρ hr i 2).2, uf_code F ρ hr, wd_inv, gam_wd F, wd_mul]
    exact congrArg w ((by decide : ∀ i, mulc 4 (invc (ufc ((HXP1EX22Aux.edgeAt i).filter fun k => 2 ≤ colc i k))) = (pi12 i).2) i)
  · unfold P1T63.piC
    rw [hD, uf_code F ρ hr, wd_inv, gam_wd F, wd_mul]
    exact congrArg w ((by decide : ∀ i, mulc 4 (invc (ufc (HXP1EX22Aux.earlier i))) = (pi12 i).1) i)
  · let _ : Fintype W := Fintype.ofFinite W
    have hphi := (P1T64.unitProof_P1T64 B W M cs hcyc χ 2 (by norm_num) ρ hρ).2.2.1 (w k) ((nc_code F hc k).2 hk)
    rw [← hphi]
    have hpi : ∀ i, P1T63.piC cs χ 2 ρ ((HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F)) = w (pi12 i).1 := fun i => by
      unfold P1T63.piC
      rw [← hcE, hD, uf_code F ρ hr, wd_inv, gam_wd F, wd_mul]
      exact congrArg w ((by decide : ∀ i, mulc 4 (invc (ufc (HXP1EX22Aux.earlier i))) = (pi12 i).1) i)
    have hset : ∀ C, C ∈ (gammaP χ 2).filter (fun C => IsCl χ 2 C ∧ P1T63.piC cs χ 2 ρ C = w k) ↔
        C ∈ (Finset.univ.filter fun i : Fin 12 => (pi12 i).1 = k).map ⟨fun i => (HXP1EX22Aux.edgeAt i).map (HXP1EX22Aux.labEmb F),
          fun i j h => hinjE i j (Finset.map_injective _ h)⟩ := by
      intro C
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨_, h1, h2⟩
        obtain ⟨s, hs, rfl⟩ := (HXP1EX22Aux.cluster_codes F hc C).1 h1
        rw [HXP1EX22Aux.edges_listed] at hs
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hs
        refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (wd_bij F).1 ((hpi i).symm.trans h2)⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(hcl i).1, hcl i, (hpi i).trans (congrArg w (Finset.mem_filter.1 hi).2)⟩
    unfold P1T63.phi
    rw [Finset.ext hset, Finset.card_map]
    exact (by decide : ∀ k : Fin 6, k ≠ 3 → (Finset.univ.filter fun i : Fin 12 => (pi12 i).1 = k).card = nn6 k) k hk

end HXREM1Tab

end PartG

section PartH

open F1 F16 FUSS P1OF

namespace REM1

/-- The five almost positive roots of type `A₂` in the order of the positions `0, …, 4`: `-α₂, α₁, θ, α₂, -α₁`. -/
noncomputable def rt5 {B : Type} (a b : B) : Fin 5 → B →₀ ℝ :=
  ![-simpleRoot b, simpleRoot a, simpleRoot a + simpleRoot b, simpleRoot b, -simpleRoot a]

/-- The five clusters in the order of the figure: `{-α₁, α₂}, {-α₁, -α₂}, {θ, α₂}, {α₁, θ}, {α₁, -α₂}`. -/
def p5 : Fin 5 → Fin 5 := ![4, 4, 2, 1, 1]
def q5 : Fin 5 → Fin 5 := ![3, 0, 3, 2, 0]

def dd5 : Fin 5 → Finset (Fin 5) := ![∅, {0}, {2}, {1}, {1, 0}]

/-- The shares of `h`: coefficients of `1, q, q²`. -/
def sh5 : Fin 5 → ℕ × ℕ × ℕ := ![(1, 4, 1), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 0, 6)]

/-- The type `A₂` with `J = {a}`, `K = {b}`. -/
def IsA2 {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B) : Prop :=
  a ≠ b ∧ (∀ t, t = a ∨ t = b) ∧ χ.colour a = true ∧ χ.colour b = false ∧ M a b = 3

/-- `ω₁, ω₂` are the fundamental weights. -/
def IsWts {B : Type} (M : CoxeterMatrix B) (a b : B) (ω₁ ω₂ : B →₀ ℝ) : Prop :=
  2 * CoxeterMatrix.geometricForm M (simpleRoot a) ω₁ = 1 ∧ 2 * CoxeterMatrix.geometricForm M (simpleRoot b) ω₁ = 0 ∧
  2 * CoxeterMatrix.geometricForm M (simpleRoot a) ω₂ = 0 ∧ 2 * CoxeterMatrix.geometricForm M (simpleRoot b) ω₂ = 1

/-- The proof in type `A₂`, in the plane, `m = 1`. -/
def PLANE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a b : B), IsA2 χ a b →
      let R := rt5 a b
      let w := wd6 cs a b
      let c : Fin 5 → Finset (B →₀ ℝ) := fun i => {R (p5 i), R (q5 i)}
      (∃ ω₁ ω₂, IsWts M a b ω₁ ω₂) ∧
      (∀ ω₁ ω₂, IsWts M a b ω₁ ω₂ →
        (P1APPA.lamb χ (simpleRoot a) = ω₁ ∧ P1APPA.lamb χ (-simpleRoot b) = ω₂ ∧ P1APPA.lamb χ (-simpleRoot a) = -ω₁ ∧
          P1APPA.lamb χ (simpleRoot b) = -ω₂ ∧ P1APPA.lamb χ (simpleRoot a + simpleRoot b) = ω₁ - ω₂) ∧
        (-P1APPA.lamb χ (P1APPA.tK χ (simpleRoot a)) = ω₂ - ω₁ ∧ -P1APPA.lamb χ (P1APPA.tK χ (simpleRoot a + simpleRoot b)) = -ω₁ ∧
          -P1APPA.lamb χ (P1APPA.tK χ (simpleRoot b)) = -ω₂) ∧
        (∀ i, i ≠ 1 → ∃ k, (c i).image (P1APPA.lamb χ) =
          {CoxeterSystem.geometricRepresentation cs (w k) ω₁, CoxeterSystem.geometricRepresentation cs (w k) ω₂}) ∧
        (∃ k, ({-ω₁, ω₂ - ω₁} : Finset (B →₀ ℝ)) =
          {CoxeterSystem.geometricRepresentation cs (w k) ω₁, CoxeterSystem.geometricRepresentation cs (w k) ω₂}) ∧
        ∃ k, ({ω₂ - ω₁, ω₂} : Finset (B →₀ ℝ)) =
          {CoxeterSystem.geometricRepresentation cs (w k) ω₁, CoxeterSystem.geometricRepresentation cs (w k) ω₂}) ∧
      (Function.Injective c ∧ ∀ C, P1APPA.IsClu χ C ↔ ∃ i, C = c i) ∧
      (∀ i, P1APPA.D1 cs χ (c i) = (dd5 i).image R ∧
        ((Finset.univ.filter fun k => (P1APPA.tset cs χ (c i) (w k)).card = 0).card,
          (Finset.univ.filter fun k => (P1APPA.tset cs χ (c i) (w k)).card = 1).card,
          (Finset.univ.filter fun k => (P1APPA.tset cs χ (c i) (w k)).card = 2).card) = sh5 i) ∧
      (∀ i j, P1APPA.Before cs χ (c i) (c j) → i < j) ∧
      (∀ C, (P1APPA.IsClu χ C ∧ ∀ x ∈ C, x ∈ positiveRoots cs) ↔ C = c 2 ∨ C = c 3) ∧
      P1APPA.D1p cs χ (c 2) = ∅ ∧ P1APPA.D1p cs χ (c 3) = {simpleRoot a}

end REM1

namespace HXREM1Tab

open private HXP1EX22Aux.OrderedNodes HXP1EX22Aux.OrderedNodes.mk HXP1EX22Aux.OrderedNodes.a HXP1EX22Aux.OrderedNodes.b HXP1EX22Aux.OrderedNodes.ne
  HXP1EX22Aux.OrderedNodes.cover HXP1EX22Aux.OrderedNodes.black HXP1EX22Aux.OrderedNodes.white HXP1EX22Aux.OrderedNodes.three HXP1EX22Aux.colour_prods HXP1EX22Aux.order_three HXP1EX22Aux.plane HXP1EX22Aux.plane_a
  HXP1EX22Aux.plane_b HXP1EX22Aux.expand HXP1EX22Aux.point HXP1EX22Aux.point_inj HXP1EX22Aux.point_a HXP1EX22Aux.point_b
  HXP1EX22Aux.point_neg HXP1EX22Aux.reflectBlack HXP1EX22Aux.reflectWhite HXP1EX22Aux.reflect_a HXP1EX22Aux.reflect_b
  HXP1EX22Aux.action HXP1EX22Aux.sixWords HXP1EX22Aux.word_action HXP1EX22Aux.all_actions HXP1EX22Aux.positives
  HXP1EX22Aux.point_pos HXP1EX22Aux.rootCode HXP1EX22Aux.colourCode HXP1EX22Aux.label HXP1EX22Aux.label_inj HXP1EX22Aux.labEmb
  HXP1EX22Aux.neg_a HXP1EX22Aux.neg_b HXP1EX22Aux.labels_eq HXP1EX22Aux.position HXP1EX22Aux.edges HXP1EX22Aux.cluster_codes
  HXP1EX22Aux.ordered_codes HXP1EX22Aux.lex_codes HXP1EX22Aux.restriction_eq HXP1EX22Aux.weightCode HXP1EX22Aux.scaled
  HXP1EX22Aux.lam_coords HXP1EX22Aux.edgeAt HXP1EX22Aux.edgeEmb HXP1EX22Aux.edges_listed HXP1EX22Aux.order_edges
  HXP1EX22Aux.earlier HXP1EX22Aux.earlier_eq HXP1EX22Aux.turn_point HXP1EX22Aux.rootTurn HXP1EX22Aux.initial_test HXP1EX22Aux.exists_node
  HXP1EX22Aux.at_black HXP1EX22Aux.at_white HXP1EX22Aux.slice_values from Library.Steps.P1ex22

open REM1

set_option linter.unusedSectionVars false

local notation "σ" => CoxeterSystem.geometricRepresentation
local notation "ND" => HXP1EX22Aux.OrderedNodes
local notation "nA" => HXP1EX22Aux.OrderedNodes.a
local notation "nB" => HXP1EX22Aux.OrderedNodes.b
local notation "pt" => HXP1EX22Aux.point
local notation "Pos" => HXP1EX22Aux.positives
local notation "wt" => HXP1EX22Aux.weightCode
local notation "act" => HXP1EX22Aux.action
local notation "scl" => HXP1EX22Aux.scaled

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

def r5c : Fin 5 → ℤ × ℤ := ![(0, -1), (1, 0), (1, 1), (0, 1), (-1, 0)]

theorem rt5_eq (F : ND χ) (i : Fin 5) : rt5 (nA F) (nB F) i = pt F (r5c i) := by
  fin_cases i <;> simp [rt5, r5c, HXP1EX22Aux.point, HXP1EX22Aux.plane]

theorem r5_inj (F : ND χ) : Function.Injective fun i => pt F (r5c i) := fun i j h =>
  (by decide : ∀ i j : Fin 5, r5c i = r5c j → i = j) i j (HXP1EX22Aux.point_inj F h)

noncomputable def em5 (F : ND χ) : Fin 5 ↪ (B →₀ ℝ) := ⟨fun i => pt F (r5c i), r5_inj F⟩

noncomputable def le5 (F : ND χ) : Fin 5 ↪ (B →₀ ℝ) × ℕ := ⟨fun i => (pt F (r5c i), 1), fun _ _ h => r5_inj F (congrArg Prod.fst h)⟩

theorem labels1 [Finite W] (F : ND χ) : labelsM cs 1 = Finset.univ.map (le5 F) := by
  classical
  ext ⟨x, n⟩
  rw [HXP1T51BAux.Half.label_iff, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h⟩
    obtain rfl : n = 1 := by omega
    rcases h with hp | ⟨⟨t, rfl⟩, -⟩
    · obtain ⟨z, rfl⟩ : ∃ z, pt F z = x := by
        have hx : x ∈ positiveRoots cs := hp
        obtain ⟨⟨w, t, rfl⟩, _⟩ := hp
        obtain ⟨k, hk⟩ := HXP1EX22Aux.all_actions F w
        rcases HXP1EX22Aux.OrderedNodes.cover F t with rfl | rfl
        · exact ⟨_, by rw [← HXP1EX22Aux.point_a F]; exact (hk _).symm⟩
        · exact ⟨_, by rw [← HXP1EX22Aux.point_b F]; exact (hk _).symm⟩
      rw [HXP1EX22Aux.point_pos] at hp
      obtain ⟨i, hi⟩ := (by decide : ∀ z ∈ Pos, ∃ i : Fin 5, r5c i = z) z hp
      exact ⟨i, by rw [← hi]; rfl⟩
    · rcases HXP1EX22Aux.OrderedNodes.cover F t with rfl | rfl
      · exact ⟨4, Prod.ext (HXP1EX22Aux.neg_a F) rfl⟩
      · exact ⟨0, Prod.ext (HXP1EX22Aux.neg_b F) rfl⟩
  · rintro ⟨i, hi⟩
    change (pt F (r5c i), 1) = (x, n) at hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    refine ⟨le_rfl, le_rfl, ?_⟩
    fin_cases i
    all_goals first
      | exact Or.inl ((HXP1EX22Aux.point_pos F _).2 (by decide))
      | exact Or.inr ⟨⟨nA F, HXP1EX22Aux.neg_a F⟩, rfl⟩
      | exact Or.inr ⟨⟨nB F, HXP1EX22Aux.neg_b F⟩, rfl⟩

theorem pos1 (F : ND χ) (i : Fin 5) : pos χ 1 (le5 F i) = i.val := by
  classical
  change pos χ 1 (pt F (r5c i), 1) = i.val
  simp only [pos, HXP1EX22Aux.at_white F, HXP1EX22Aux.at_black F, ← HXP1EX22Aux.neg_a F, ← HXP1EX22Aux.neg_b F,
    (HXP1EX22Aux.point_inj F).eq_iff, HXP1EX22Aux.order_three F]
  have hv := HXP1EX22Aux.slice_values F
  fin_cases i
  · simp [r5c]
  · simpa [r5c, -HXP1EX22Aux.point_a] using hv.1
  · simpa [r5c] using hv.2.1
  · simpa [r5c, -HXP1EX22Aux.point_b] using hv.2.2
  · simp [r5c]

theorem turn1 (F : ND χ) (i : Fin 5) : rotP χ 1 (le5 F i) = le5 F (i + 3) := by
  change rotP χ 1 (pt F (r5c i), 1) = (pt F (r5c (i + 3)), 1)
  unfold rotP
  rw [ite_eq_right (by simp), HXP1EX22Aux.turn_point,
    (by decide : ∀ i : Fin 5, HXP1EX22Aux.rootTurn (r5c i) = r5c (i + 3)) i]

def ph5 : ℕ → Fin 5
  | 0 => 0
  | n + 1 => ph5 n + 3

theorem iter1 (F : ND χ) (n : ℕ) (i : Fin 5) : (rotP χ 1)^[n] (le5 F i) = le5 F (i + ph5 n) := by
  induction n with
  | zero => simp [ph5]
  | succ n ih => rw [Function.iterate_succ_apply', ih, turn1]; simp [ph5, add_assoc]

theorem compat1 (F : ND χ) (i j : Fin 5) : CompatP χ 1 (le5 F i) (le5 F j) ↔ j = i + 1 ∨ j = i + 4 := by
  have tab : ∀ u v : Fin 5, (∃ t : Fin 5, (r5c (u + t) = (-1, 0) ∧ (r5c (v + t)).1 = 0) ∨ (r5c (u + t) = (0, -1) ∧ (r5c (v + t)).2 = 0)) ↔
      v = u + 1 ∨ v = u + 4 := by decide
  have ini : ∀ i j : Fin 5, (∃ k : B, le5 F i = (-simpleRoot k, 1) ∧ (le5 F j).1 k = 0) ↔
      (r5c i = (-1, 0) ∧ (r5c j).1 = 0) ∨ (r5c i = (0, -1) ∧ (r5c j).2 = 0) := by
    intro i j
    rw [HXP1EX22Aux.exists_node F]
    change ((pt F (r5c i), 1) = _ ∧ (pt F (r5c j)) _ = 0) ∨ ((pt F (r5c i), 1) = _ ∧ (pt F (r5c j)) _ = 0) ↔ _
    simp only [Prod.mk.injEq, ← HXP1EX22Aux.neg_a F, ← HXP1EX22Aux.neg_b F, (HXP1EX22Aux.point_inj F).eq_iff]
    simp [HXP1EX22Aux.point]
  unfold CompatP
  simp only [iter1, ini]
  rw [← tab]
  constructor
  · rintro ⟨n, h⟩; exact ⟨ph5 n, h⟩
  · rintro ⟨t, ht⟩
    obtain ⟨n, rfl⟩ := (by decide : ∀ t : Fin 5, ∃ n : Fin 5, ph5 n.val = t) t
    exact ⟨n.val, ht⟩

/-- The five edges. -/
def ed5 : Finset (Finset (Fin 5)) := Finset.univ.image fun i => {i, i + 1}

theorem card_two (F : ND χ) : Fintype.card B = 2 := by
  classical
  rw [← Finset.card_univ, show (Finset.univ : Finset B) = {nA F, nB F} by ext t; simp [HXP1EX22Aux.OrderedNodes.cover F t],
    Finset.card_pair (HXP1EX22Aux.OrderedNodes.ne F)]

theorem cl1 [Finite W] (F : ND χ) (s : Finset (Fin 5)) : IsCl χ 1 (s.map (le5 F)) ↔ s ∈ ed5 := by
  classical
  have h : ∀ s : Finset (Fin 5), ((∀ i ∈ s, ∀ j ∈ s, i ≠ j → j = i + 1 ∨ j = i + 4) ∧ s.card = 2) ↔ s ∈ ed5 := by decide
  rw [← h, IsCl, HXP1T51BAux.face_iff, Finset.card_map, card_two F]
  refine and_congr_left fun _ => ?_
  rw [labels1 F]
  constructor
  · rintro ⟨_, h2⟩ i hi j hj hne
    exact (compat1 F i j).1 (h2 _ (Finset.mem_map_of_mem _ hi) _ (Finset.mem_map_of_mem _ hj) fun h => hne ((le5 F).injective h))
  · intro h2
    refine ⟨Finset.map_subset_map.2 (Finset.subset_univ _), fun x hx y hy hne => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hy
    exact (compat1 F i j).2 (h2 i hi j hj fun h => hne (congrArg _ h))

theorem cl1' [Finite W] (F : ND χ) (C : Finset ((B →₀ ℝ) × ℕ)) : IsCl χ 1 C ↔ ∃ s ∈ ed5, s.map (le5 F) = C := by
  classical
  constructor
  · intro h
    have hsub := HXP1T51BAux.P1MIN3.cl_sub_labels h
    rw [labels1 F] at hsub
    obtain ⟨s, _, rfl⟩ := Finset.subset_map_iff.1 hsub
    exact ⟨s, (cl1 F s).1 h, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact (cl1 F s).2 hs

theorem lam5 (F : ND χ) [Finite W] (i : Fin 5) : P1APPA.lamb χ (pt F (r5c i)) = scl F (wt (r5c i)) := by
  have h := HXP1EX22Aux.lam_coords F ((![0, 1, 2, 3, 7] : Fin 5 → Fin 8) i)
  have e := (by decide : ∀ i : Fin 5, HXP1EX22Aux.rootCode ((![0, 1, 2, 3, 7] : Fin 5 → Fin 8) i) = r5c i) i
  change TWU.lamV χ (pt F (HXP1EX22Aux.rootCode _)) = _ at h
  rw [e] at h
  exact h

theorem clu5 [Finite W] (F : ND χ) (C : Finset (B →₀ ℝ)) : P1APPA.IsClu χ C ↔ ∃ s ∈ ed5, s.map (em5 F) = C := by
  classical
  have hinj : Function.Injective (fun a : B →₀ ℝ => ((a, 1) : (B →₀ ℝ) × ℕ)) := fun a b h => congrArg Prod.fst h
  have h1 : P1APPA.IsClu χ C ↔ IsCl χ 1 (C.image fun a => (a, 1)) := by
    rw [D2P.isCl_iff]
    constructor
    · exact fun h => HXP6S3Aux.mem_clusters_iff.mpr ⟨h.1, fun E hE hCE => (HXP1APPAAux.clu_max χ h hE hCE).symm⟩
    · exact fun h => ⟨(HXP6S3Aux.mem_clusters_iff.mp h).1, HXP6S3Aux.card_of_mem_clusters h⟩
  rw [h1, cl1' F]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  have h2 : s.map (le5 F) = (s.map (em5 F)).image fun a => (a, 1) := by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]; rfl
  rw [h2]
  constructor
  · exact fun h => Finset.image_injective hinj h
  · rintro rfl; rfl

/-- The code of the root orthogonal to `λ` of the other label. -/
def wr5 : Fin 5 → Fin 3 × Fin 3 := ![(0, 1), (0, 1), (0, 2), (2, 1), (0, 1)]
def e5 (i : Fin 5) : Finset (Fin 5) := {p5 i, q5 i}
def wc5 (i k : Fin 5) : Fin 3 := if k = p5 i then (wr5 i).1 else (wr5 i).2
def pz (z w : ℤ × ℤ) : ℤ := 2 * z.1 * w.1 + 2 * z.2 * w.2 - z.1 * w.2 - z.2 * w.1

theorem e5_ed : ∀ i, e5 i ∈ ed5 := by decide

theorem g5 [Finite W] (F : ND χ) (i k : Fin 5) (hk : k ∈ e5 i) :
    P1APPA.g cs χ ((e5 i).map (em5 F)) (pt F (r5c k)) = pt F (rtc (wc5 i k)) := by
  classical
  symm
  refine (HXREM1Aux.g_wall χ ((clu5 F _).2 ⟨_, e5_ed i, rfl⟩) (Finset.mem_map_of_mem (em5 F) hk) _).1 ⟨?_, fun x hx hne => ?_⟩
  · rw [HXP1EX22Aux.point_pos]; exact (by decide : ∀ j : Fin 3, rtc j ∈ Pos) _
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hx
    have hlk : l ≠ k := fun h => hne (congrArg (em5 F) h)
    change CoxeterMatrix.geometricForm M _ (P1APPA.lamb χ (pt F (r5c l))) = 0
    rw [lam5, pairing]
    have := (by decide : ∀ i : Fin 5, ∀ k ∈ e5 i, ∀ l ∈ e5 i, l ≠ k → pz (rtc (wc5 i k)) (wt (r5c l)) = 0) i k hk l hl hlk
    unfold pz at this
    rw [this]; simp

theorem sg5 [Finite W] (F : ND χ) (i k : Fin 5) (hk : k ∈ e5 i) :
    P1APPA.e cs χ ((e5 i).map (em5 F)) (pt F (r5c k)) = if 0 < pz (rtc (wc5 i k)) (wt (r5c k)) then 1 else -1 := by
  have h := g5 F i k hk
  unfold P1APPA.g at h
  unfold P1APPA.e P1OD3.wallSign
  rw [h, lam5, pairing]
  have : (0 : ℝ) < ((pz (rtc (wc5 i k)) (wt (r5c k)) : ℤ) : ℝ) / 6 ↔ 0 < pz (rtc (wc5 i k)) (wt (r5c k)) := by
    rw [div_pos_iff_of_pos_right (by norm_num)]; exact Int.cast_pos
  unfold pz at this ⊢
  simp only [this]

def tk5 : Fin 5 → Fin 5 := ![3, 2, 1, 0, 4]

theorem tK5 (F : ND χ) (k : Fin 5) : P1APPA.tK χ (pt F (r5c k)) = pt F (r5c (tk5 k)) := by
  classical
  unfold P1APPA.tK F49.tauC
  have : (∃ i, χ.colour i ≠ false ∧ pt F (r5c k) = -simpleRoot i) ↔ r5c k = (-1, 0) := by
    rw [HXP1EX22Aux.exists_node F, HXP1EX22Aux.OrderedNodes.black F, HXP1EX22Aux.OrderedNodes.white F, ← HXP1EX22Aux.neg_a F,
      (HXP1EX22Aux.point_inj F).eq_iff]
    simp
  rw [(HXP1EX22Aux.colour_prods F).2, HXP1EX22Aux.reflect_b]
  simp only [this]
  have h := (by decide : ∀ k : Fin 5, (if r5c k = (-1, 0) then r5c k else HXP1EX22Aux.reflectWhite (r5c k)) = r5c (tk5 k)) k
  rw [← h]
  split_ifs <;> rfl

theorem wts_exist (F : ND χ) : IsWts M (nA F) (nB F) (scl F (2, 1)) (scl F (1, 2)) := by
  have ha := fun w => pairing F (1, 0) w
  have hb := fun w => pairing F (0, 1) w
  rw [HXP1EX22Aux.point_a] at ha
  rw [HXP1EX22Aux.point_b] at hb
  unfold IsWts
  rw [ha, hb, ha, hb]
  norm_num

theorem wts_unique (F : ND χ) {ω₁ ω₂ : B →₀ ℝ} (h : IsWts M (nA F) (nB F) ω₁ ω₂) : ω₁ = scl F (2, 1) ∧ ω₂ = scl F (1, 2) := by
  have key : ∀ u v : B →₀ ℝ, CoxeterMatrix.geometricForm M (simpleRoot (nA F)) u = CoxeterMatrix.geometricForm M (simpleRoot (nA F)) v →
      CoxeterMatrix.geometricForm M (simpleRoot (nB F)) u = CoxeterMatrix.geometricForm M (simpleRoot (nB F)) v → u = v := by
    intro u v h1 h2
    have hab : CoxeterMatrix.geometricForm M (simpleRoot (nA F)) (simpleRoot (nB F)) = -(1 / 2) := by
      rw [Glue.geometricForm_simpleRoot_simpleRoot, HXP1EX22Aux.OrderedNodes.three F]; push_cast; rw [Real.cos_pi_div_three]
    have hba : CoxeterMatrix.geometricForm M (simpleRoot (nB F)) (simpleRoot (nA F)) = -(1 / 2) := by
      rw [Glue.geometricForm_simpleRoot_simpleRoot, M.symmetric, HXP1EX22Aux.OrderedNodes.three F]; push_cast; rw [Real.cos_pi_div_three]
    rw [← HXP1EX22Aux.expand F u, ← HXP1EX22Aux.expand F v] at h1 h2 ⊢
    simp only [HXP1EX22Aux.plane, map_add, map_smul, smul_eq_mul, Glue.geometricForm_simpleRoot_self, hab, hba] at h1 h2
    have e1 : u (nA F) = v (nA F) := by linarith
    have e2 : u (nB F) = v (nB F) := by linarith
    rw [e1, e2]
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := wts_exist F
  exact ⟨key _ _ (by linarith) (by linarith), key _ _ (by linarith) (by linarith)⟩

theorem act_scl (F : ND χ) (k : Fin 6) (z : ℤ × ℤ) : σ cs (wd6 cs (nA F) (nB F) k) (scl F z) = scl F (act k z) := by
  unfold HXP1EX22Aux.scaled; rw [map_smul, wd_act]

theorem scl_neg (F : ND χ) (z : ℤ × ℤ) : -scl F z = scl F (-z) := by
  unfold HXP1EX22Aux.scaled; rw [HXP1EX22Aux.point_neg, smul_neg]

theorem scl_sub (F : ND χ) (z w : ℤ × ℤ) : scl F z - scl F w = scl F (z - w) := by
  unfold HXP1EX22Aux.scaled
  rw [← smul_sub]
  congr 1
  simp only [HXP1EX22Aux.point, HXP1EX22Aux.plane, Prod.fst_sub, Prod.snd_sub]
  push_cast
  module

theorem vals [Finite W] (F : ND χ) :
    P1APPA.lamb χ (simpleRoot (nA F)) = scl F (2, 1) ∧ P1APPA.lamb χ (-simpleRoot (nB F)) = scl F (1, 2) ∧
    P1APPA.lamb χ (-simpleRoot (nA F)) = scl F (-(2, 1)) ∧ P1APPA.lamb χ (simpleRoot (nB F)) = scl F (-(1, 2)) ∧
    P1APPA.lamb χ (simpleRoot (nA F) + simpleRoot (nB F)) = scl F ((2, 1) - (1, 2)) ∧
    -P1APPA.lamb χ (P1APPA.tK χ (simpleRoot (nA F))) = scl F ((1, 2) - (2, 1)) ∧
    -P1APPA.lamb χ (P1APPA.tK χ (simpleRoot (nA F) + simpleRoot (nB F))) = scl F (-(2, 1)) ∧
    -P1APPA.lamb χ (P1APPA.tK χ (simpleRoot (nB F))) = scl F (-(1, 2)) := by
  have e0 : -simpleRoot (nB F) = pt F (r5c 0) := rt5_eq F 0
  have e1 : simpleRoot (nA F) = pt F (r5c 1) := rt5_eq F 1
  have e2 : simpleRoot (nA F) + simpleRoot (nB F) = pt F (r5c 2) := rt5_eq F 2
  have e3 : simpleRoot (nB F) = pt F (r5c 3) := rt5_eq F 3
  have e4 : -simpleRoot (nA F) = pt F (r5c 4) := rt5_eq F 4
  rw [e2, e0, e4, e1, e3, tK5, tK5, tK5]
  simp only [lam5, scl_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact congrArg (scl F) (by decide)

/-- `t(C, z)` in codes. -/
def ts5 (z : Fin 6) (i : Fin 5) : Finset (Fin 5) :=
  (e5 i).filter fun k => 0 < pz (rtc (wc5 i k)) (wt (r5c k)) ∨ -(act z (rtc (wc5 i k))) ∈ Pos

theorem planeC : REM1.PLANE := by
  classical
  intro B W _ _ M _ _ cs χ a b hA R w c
  let F : ND χ := HXP1EX22Aux.OrderedNodes.mk a b hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2
  have hR : ∀ i, R i = pt F (r5c i) := rt5_eq F
  have him : ∀ s : Finset (Fin 5), s.image R = s.map (em5 F) := fun s => by
    rw [Finset.map_eq_image]; exact Finset.image_congr fun i _ => hR i
  have hc : ∀ i, c i = (e5 i).map (em5 F) := fun i => by
    rw [← him]; simp only [e5, Finset.image_insert, Finset.image_singleton]; rfl
  have hinjE : ∀ i j, e5 i = e5 j → i = j := by decide
  have hclu : ∀ C, P1APPA.IsClu χ C ↔ ∃ i, C = c i := by
    intro C
    rw [clu5 F]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨i, rfl⟩ := (by decide : ∀ s ∈ ed5, ∃ i, e5 i = s) s hs
      exact ⟨i, (hc i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, e5_ed i, (hc i).symm⟩
  have pos1' : ∀ {i k}, k ∈ e5 i → (P1APPA.e cs χ (c i) (pt F (r5c k)) = 1 ↔ 0 < pz (rtc (wc5 i k)) (wt (r5c k))) := by
    intro i k hk
    rw [hc, sg5 F i k hk]; split_ifs with h <;> simp [h]
  have neg1' : ∀ {i k}, k ∈ e5 i → (P1APPA.e cs χ (c i) (pt F (r5c k)) = -1 ↔ ¬ 0 < pz (rtc (wc5 i k)) (wt (r5c k))) := by
    intro i k hk
    rw [hc, sg5 F i k hk]; split_ifs with h <;> simp [h]
  have filt : ∀ (s : Finset (Fin 5)) (P : (B →₀ ℝ) → Prop) (Q : Fin 5 → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ k ∈ s, P (pt F (r5c k)) ↔ Q k) → (s.map (em5 F)).filter P = (s.filter Q).map (em5 F) := by
    intro s P Q _ _ h
    rw [Finset.filter_map]
    congr 1
    exact Finset.filter_congr h
  refine ⟨⟨_, _, wts_exist F⟩, fun ω₁ ω₂ hω => ?_, ⟨?_, hclu⟩, fun i => ⟨?_, ?_⟩, fun i j h => ?_, fun C => ?_, ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := wts_unique F hω
    obtain ⟨v1, v0, v4, v3, v2, t1, t2, t3⟩ := vals F
    refine ⟨⟨v1, v0, v4.trans (scl_neg F _).symm, v3.trans (scl_neg F _).symm, v2.trans (scl_sub F _ _).symm⟩,
      ⟨t1.trans (scl_sub F _ _).symm, t2.trans (scl_neg F _).symm, t3.trans (scl_neg F _).symm⟩, fun i hi => ?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := (by decide : ∀ i : Fin 5, i ≠ 1 → ∃ k : Fin 6, ({wt (r5c (p5 i)), wt (r5c (q5 i))} : Finset (ℤ × ℤ)) = {act k (2, 1), act k (1, 2)}) i hi
      refine ⟨k, ?_⟩
      have e : (c i).image (P1APPA.lamb χ) = ({wt (r5c (p5 i)), wt (r5c (q5 i))} : Finset (ℤ × ℤ)).image (scl F) := by
        change ({R (p5 i), R (q5 i)} : Finset (B →₀ ℝ)).image _ = _
        rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton, hR, hR, lam5, lam5]
      rw [e, hk, Finset.image_insert, Finset.image_singleton]
      change _ = ({σ cs (wd6 cs (nA F) (nB F) k) _, σ cs (wd6 cs (nA F) (nB F) k) _} : Finset (B →₀ ℝ))
      rw [act_scl, act_scl]
    · obtain ⟨k, hk⟩ := (by decide : ∃ k : Fin 6, ({-(2, 1), (1, 2) - (2, 1)} : Finset (ℤ × ℤ)) = {act k (2, 1), act k (1, 2)})
      refine ⟨k, ?_⟩
      have := congrArg (Finset.image (scl F)) hk
      rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton] at this
      change _ = ({σ cs (wd6 cs (nA F) (nB F) k) _, σ cs (wd6 cs (nA F) (nB F) k) _} : Finset (B →₀ ℝ))
      rw [act_scl, act_scl, scl_neg, scl_sub]
      exact this
    · obtain ⟨k, hk⟩ := (by decide : ∃ k : Fin 6, ({(1, 2) - (2, 1), (1, 2)} : Finset (ℤ × ℤ)) = {act k (2, 1), act k (1, 2)})
      refine ⟨k, ?_⟩
      have := congrArg (Finset.image (scl F)) hk
      rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton] at this
      change _ = ({σ cs (wd6 cs (nA F) (nB F) k) _, σ cs (wd6 cs (nA F) (nB F) k) _} : Finset (B →₀ ℝ))
      rw [act_scl, act_scl, scl_sub]
      exact this
  · intro i j h
    rw [hc, hc] at h
    exact hinjE i j (Finset.map_injective _ h)
  · unfold P1APPA.D1
    rw [him]
    conv_lhs => rw [hc]
    rw [filt (e5 i) _ (fun k => 0 < pz (rtc (wc5 i k)) (wt (r5c k))) fun k hk => by rw [← hc]; exact pos1' hk]
    exact congrArg _ ((by decide : ∀ i, (e5 i).filter (fun k => 0 < pz (rtc (wc5 i k)) (wt (r5c k))) = dd5 i) i)
  · have hT : ∀ k, (P1APPA.tset cs χ (c i) (w k)).card = (ts5 k i).card := by
      intro k
      unfold P1APPA.tset
      conv_lhs => rw [hc]
      rw [filt (e5 i) _ (fun l => 0 < pz (rtc (wc5 i l)) (wt (r5c l)) ∨ -(act k (rtc (wc5 i l))) ∈ Pos) fun l hl => ?_, Finset.card_map]
      · rfl
      · rw [← hc, pos1' hl, hc, g5 F i l hl]
        refine or_congr_right ?_
        unfold P1OD3.IsNegRoot
        change -(σ cs (wd6 cs (nA F) (nB F) k) _) ∈ _ ↔ _
        rw [wd_act, ← HXP1EX22Aux.point_neg, HXP1EX22Aux.point_pos]
    simp only [hT]
    exact (by decide : ∀ i, ((Finset.univ.filter fun k => (ts5 k i).card = 0).card, (Finset.univ.filter fun k => (ts5 k i).card = 1).card,
      (Finset.univ.filter fun k => (ts5 k i).card = 2).card) = sh5 i) i
  · obtain ⟨_, _, _, x, hx, y, hy, h1, h2, h3⟩ := h
    rw [hc] at hx hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hy
    have h1' : (e5 i).erase k = (e5 j).erase l := by
      rw [hc, hc] at h1
      apply Finset.map_injective (em5 F)
      rw [Finset.map_erase, Finset.map_erase]
      convert h1
    exact (by decide : ∀ i j, ∀ k ∈ e5 i, ∀ l ∈ e5 j, (e5 i).erase k = (e5 j).erase l → ¬ 0 < pz (rtc (wc5 i k)) (wt (r5c k)) →
      0 < pz (rtc (wc5 j l)) (wt (r5c l)) → i < j) i j k hk l hl h1' ((neg1' hk).1 h2) ((pos1' hl).1 h3)
  · have hp : ∀ i, (∀ x ∈ c i, x ∈ positiveRoots cs) ↔ i = 2 ∨ i = 3 := by
      intro i
      rw [hc]
      simp only [Finset.forall_mem_map]
      change (∀ k ∈ e5 i, pt F (r5c k) ∈ positiveRoots cs) ↔ _
      simp only [HXP1EX22Aux.point_pos]
      revert i; decide
    rw [hclu]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      rcases (hp i).1 h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨2, rfl⟩, (hp 2).2 (Or.inl rfl)⟩
      · exact ⟨⟨3, rfl⟩, (hp 3).2 (Or.inr rfl)⟩
  all_goals
    have hD : ∀ i j, (e5 i).image tk5 = e5 j → P1APPA.D1p cs χ (c i) =
        ((e5 i).filter fun k => ¬ 0 < pz (rtc (wc5 j (tk5 k))) (wt (r5c (tk5 k)))).map (em5 F) := by
      intro i j hij
      unfold P1APPA.D1p
      have him' : (c i).image (P1APPA.tK χ) = c j := by
        rw [hc, hc, ← hij]
        ext x
        simp only [Finset.mem_image, Finset.mem_map]
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨_, ⟨k, hk, rfl⟩, (tK5 F k).symm⟩
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨_, ⟨k, hk, rfl⟩, tK5 F k⟩
      conv_lhs => rw [hc]
      refine filt (e5 i) _ _ fun k hk => ?_
      rw [← hc]
      have h2 : tk5 k ∈ e5 j := hij ▸ Finset.mem_image_of_mem _ hk
      rw [← neg1' h2, tK5, ← him']
  · rw [hD 2 4 (by decide), (by decide : (e5 2).filter (fun k => ¬ 0 < pz (rtc (wc5 4 (tk5 k))) (wt (r5c (tk5 k)))) = ∅)]; rfl
  · rw [hD 3 3 (by decide), (by decide : (e5 3).filter (fun k => ¬ 0 < pz (rtc (wc5 3 (tk5 k))) (wt (r5c (tk5 k)))) = {1})]
    rw [Finset.map_singleton]
    exact congrArg _ (hR 1).symm

end HXREM1Tab

end PartH

section PartI

open F1 F16 FUSS P1OF

namespace REM1

/-- The example of the positive part in the colouring `(K, J)`, type `A₂`, `m = 1`; and the values `π(C')` and the elements of full support of the paragraph
"The positive part". -/
def KJEX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a b : B), IsA2 χ a b →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) 1 ρ →
      let κ := P1T51B.swapC χ
      let α₁ := simpleRoot a
      let α₂ := simpleRoot b
      let θ := simpleRoot a + simpleRoot b
      let w := wd6 cs a b
      let H := P1T51B.H χ 1
      let G₁ : Finset ((B →₀ ℝ) × ℕ) := {(-α₁, 1), (α₂, 1)}
      let G₂ : Finset ((B →₀ ℝ) × ℕ) := {(α₂, 1), (θ, 1)}
      (labelsM cs 1 = {(-α₁, 1), (α₂, 1), (θ, 1), (α₁, 1), (-α₂, 1)} ∧
        pos κ 1 (-α₁, 1) = 0 ∧ pos κ 1 (α₂, 1) = 1 ∧ pos κ 1 (θ, 1) = 2 ∧ pos κ 1 (α₁, 1) = 3 ∧ pos κ 1 (-α₂, 1) = 4) ∧
      (∀ ω₁ ω₂, IsWts M a b ω₁ ω₂ → ∀ v : B →₀ ℝ, lamL κ (v, 1) = v b • ω₂ - v a • ω₁) ∧
      (H (α₁, 1) = (-α₁, 1) ∧ H (θ, 1) = (α₂, 1) ∧ H (α₂, 1) = (θ, 1)) ∧
      (∀ C, (IsCl χ 1 C ∧ ∀ x ∈ C, x.1 ∈ positiveRoots cs) ↔ C = {(α₁, 1), (θ, 1)} ∨ C = {(θ, 1), (α₂, 1)}) ∧
      (IsCl κ 1 G₁ ∧ IsCl κ 1 G₂) ∧
      (Dset κ 1 ρ G₁ = ∅ ∧ wallR cs (lamL κ) G₁ (-α₁, 1) = α₁ ∧ wallR cs (lamL κ) G₁ (α₂, 1) = α₂) ∧
      (Dset κ 1 ρ G₂ = {(θ, 1)} ∧ wallR cs (lamL κ) G₂ (α₂, 1) = θ ∧ wallR cs (lamL κ) G₂ (θ, 1) = α₁) ∧
      (((Finset.univ.filter fun k => (Tset cs κ 1 ρ G₁ (w k)).card = 0).card, (Finset.univ.filter fun k => (Tset cs κ 1 ρ G₁ (w k)).card = 1).card,
          (Finset.univ.filter fun k => (Tset cs κ 1 ρ G₁ (w k)).card = 2).card) = (1, 4, 1) ∧
        ((Finset.univ.filter fun k => (Tset cs κ 1 ρ G₂ (w k)).card = 0).card, (Finset.univ.filter fun k => (Tset cs κ 1 ρ G₂ (w k)).card = 1).card,
          (Finset.univ.filter fun k => (Tset cs κ 1 ρ G₂ (w k)).card = 2).card) = (0, 3, 3)) ∧
      (P1L61.gam κ = cs.simple a * cs.simple b ∧ P1T63.piC cs κ 1 ρ G₁ = cs.simple a * cs.simple b ∧ P1T63.piC cs κ 1 ρ G₂ = cs.simple b) ∧
      ∀ x : W, (P1T64.leT cs x (P1L61.gam κ) ∧ ∀ i, x ∉ Subgroup.closure (cs.simple '' {j | j ≠ i})) ↔
        x = cs.simple a * cs.simple b ∨ x = rootRefl cs θ

/-- The example after the theorem on prescribed vertices: the vertex `σ = (-α₂, ω₂)` in type `A₂`, `m = 1`. -/
def TWEX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a b : B), IsA2 χ a b →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ 1 ρ → ∀ ω₁ ω₂, IsWts M a b ω₁ ω₂ →
      let α₁ := simpleRoot a
      let α₂ := simpleRoot b
      let s₁ := cs.simple a
      let s₂ := cs.simple b
      let C₁ : Finset ((B →₀ ℝ) × ℕ) := {(-α₂, 1), (α₁, 1)}
      let C₂ : Finset ((B →₀ ℝ) × ℕ) := {(-α₂, 1), (-α₁, 1)}
      lamL χ (-α₂, 1) = ω₂ ∧
      (∀ x ∈ labelsM cs 1, x ≠ (-α₂, 1) → (CompatP χ 1 (-α₂, 1) x ↔ x = (α₁, 1) ∨ x = (-α₁, 1))) ∧
      (∀ C z, IsCl χ 1 C → ((⟨-α₂, 1, ω₂⟩ : FussVtx B) ∈ pf χ C z ↔ (C = C₁ ∨ C = C₂) ∧ (z = 1 ∨ z = s₁))) ∧
      (IsCl χ 1 C₁ ∧ IsCl χ 1 C₂) ∧
      ((-α₂, 1) ∉ Dset χ 1 ρ C₁ ∧ (-α₂, 1) ∉ Dset χ 1 ρ C₂ ∧
        wallR cs (lamL χ) C₁ (-α₂, 1) = α₂ ∧ wallR cs (lamL χ) C₂ (-α₂, 1) = α₂) ∧
      (CoxeterSystem.geometricRepresentation cs (s₂ * s₁)⁻¹ (-ω₂) = α₁ + α₂ - ω₂ ∧ α₁ + α₂ - ω₂ = ω₁) ∧
      (CoxeterSystem.geometricRepresentation cs (s₁ * s₂ * 1) α₂ = -(α₁ + α₂) ∧ CoxeterSystem.geometricRepresentation cs (s₁ * s₂ * s₁) α₂ = -α₁) ∧
      ∀ C, C = C₁ ∨ C = C₂ → ∀ z, z = 1 ∨ z = s₁ → (-α₂, 1) ∈ Tset cs χ 1 ρ C ((s₂ * s₁)⁻¹ * z)

end REM1

namespace HXREM1Tab

open private HXP1EX22Aux.OrderedNodes HXP1EX22Aux.OrderedNodes.mk HXP1EX22Aux.OrderedNodes.a HXP1EX22Aux.OrderedNodes.b HXP1EX22Aux.OrderedNodes.ne
  HXP1EX22Aux.OrderedNodes.cover HXP1EX22Aux.OrderedNodes.black HXP1EX22Aux.OrderedNodes.white HXP1EX22Aux.OrderedNodes.three HXP1EX22Aux.colour_prods HXP1EX22Aux.order_three HXP1EX22Aux.plane HXP1EX22Aux.plane_a
  HXP1EX22Aux.plane_b HXP1EX22Aux.expand HXP1EX22Aux.point HXP1EX22Aux.point_inj HXP1EX22Aux.point_a HXP1EX22Aux.point_b
  HXP1EX22Aux.point_neg HXP1EX22Aux.reflectBlack HXP1EX22Aux.reflectWhite HXP1EX22Aux.reflect_a HXP1EX22Aux.reflect_b
  HXP1EX22Aux.action HXP1EX22Aux.sixWords HXP1EX22Aux.word_action HXP1EX22Aux.all_actions HXP1EX22Aux.positives
  HXP1EX22Aux.point_pos HXP1EX22Aux.rootCode HXP1EX22Aux.colourCode HXP1EX22Aux.label HXP1EX22Aux.label_inj HXP1EX22Aux.labEmb
  HXP1EX22Aux.neg_a HXP1EX22Aux.neg_b HXP1EX22Aux.labels_eq HXP1EX22Aux.position HXP1EX22Aux.edges HXP1EX22Aux.cluster_codes
  HXP1EX22Aux.ordered_codes HXP1EX22Aux.lex_codes HXP1EX22Aux.restriction_eq HXP1EX22Aux.weightCode HXP1EX22Aux.scaled
  HXP1EX22Aux.lam_coords HXP1EX22Aux.edgeAt HXP1EX22Aux.edgeEmb HXP1EX22Aux.edges_listed HXP1EX22Aux.order_edges
  HXP1EX22Aux.earlier HXP1EX22Aux.earlier_eq HXP1EX22Aux.turn_point HXP1EX22Aux.rootTurn HXP1EX22Aux.initial_test HXP1EX22Aux.exists_node HXP1EX22Aux.scaled_inj
  HXP1EX22Aux.at_black HXP1EX22Aux.at_white HXP1EX22Aux.slice_values from Library.Steps.P1ex22

open REM1

set_option linter.unusedSectionVars false

local notation "σ" => CoxeterSystem.geometricRepresentation
local notation "ND" => HXP1EX22Aux.OrderedNodes
local notation "nA" => HXP1EX22Aux.OrderedNodes.a
local notation "nB" => HXP1EX22Aux.OrderedNodes.b
local notation "pt" => HXP1EX22Aux.point
local notation "Pos" => HXP1EX22Aux.positives
local notation "wt" => HXP1EX22Aux.weightCode
local notation "act" => HXP1EX22Aux.action
local notation "scl" => HXP1EX22Aux.scaled

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem wall1 [Finite W] (F : ND χ) (i k : Fin 5) (hk : k ∈ e5 i) :
    wallR cs (lamL χ) ((e5 i).map (le5 F)) (le5 F k) = pt F (rtc (wc5 i k)) := by
  classical
  symm
  refine HXP1SEC2Aux.wall_unique (irr F) χ 1 le_rfl ((cl1 F _).2 (e5_ed i)) (Finset.mem_map_of_mem (le5 F) hk) ?_ ?_
  · rw [HXP1EX22Aux.point_pos]; exact (by decide : ∀ j : Fin 3, rtc j ∈ Pos) _
  · intro x hx hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hx
    have hlk : l ≠ k := fun h => hne (congrArg (le5 F) h)
    change CoxeterMatrix.geometricForm M _ (P1APPA.lamb χ (pt F (r5c l))) = 0
    rw [lam5, pairing]
    have := (by decide : ∀ i : Fin 5, ∀ k ∈ e5 i, ∀ l ∈ e5 i, l ≠ k → pz (rtc (wc5 i k)) (wt (r5c l)) = 0) i k hk l hl hlk
    unfold pz at this
    rw [this]; simp

/-- `D(C)` in codes, `m = 1`. -/
def dd1 (i : Fin 5) : Finset (Fin 5) := (e5 i).filter fun k => ∃ l : Fin 5, insert l ((e5 i).erase k) ∈ ed5 ∧ l < k

theorem dset1 [Finite W] (F : ND χ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ 1 ρ) (i : Fin 5) :
    Dset χ 1 ρ ((e5 i).map (le5 F)) = (dd1 i).map (le5 F) := by
  classical
  ext x
  rw [HXREM1Aux.dset_iff_pos (irr F) le_rfl hρ ((cl1 F _).2 (e5_ed i))]
  simp only [Finset.mem_map, dd1, Finset.mem_filter]
  have key : ∀ k l : Fin 5, insert (le5 F l) (((e5 i).map (le5 F)).erase (le5 F k)) = (insert l ((e5 i).erase k)).map (le5 F) := by
    intro k l; rw [Finset.map_insert, Finset.map_erase]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, l, hl, h1, h2⟩
    rw [labels1 F] at hl
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.1 hl
    refine ⟨k, ⟨hk, l, (cl1 F _).1 ?_, ?_⟩, rfl⟩
    · rw [← key]; convert h1
    · rw [pos1, pos1] at h2; exact h2
  · rintro ⟨k, ⟨hk, l, h1, h2⟩, rfl⟩
    refine ⟨⟨k, hk, rfl⟩, le5 F l, by rw [labels1 F]; exact Finset.mem_map_of_mem _ (Finset.mem_univ l), ?_, by rw [pos1, pos1]; exact h2⟩
    have := (cl1 F _).2 h1
    rw [← key] at this
    convert this

def ts1 (z : Fin 6) (i : Fin 5) : Finset (Fin 5) := (e5 i).filter fun k => k ∈ dd1 i ∨ -(act z (rtc (wc5 i k))) ∈ Pos

theorem tset1 [Finite W] (F : ND χ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ 1 ρ) (i : Fin 5) (z : Fin 6) :
    Tset cs χ 1 ρ ((e5 i).map (le5 F)) (wd6 cs (nA F) (nB F) z) = (ts1 z i).map (le5 F) := by
  classical
  ext x
  rw [HXREM1Aux.mem_tset, dset1 F ρ hρ]
  simp only [Finset.mem_map, ts1, Finset.mem_filter]
  have key : ∀ k ∈ e5 i, (IsNegRoot cs (σ cs (wd6 cs (nA F) (nB F) z) (wallR cs (lamL χ) ((e5 i).map (le5 F)) (le5 F k))) ↔
      -(act z (rtc (wc5 i k))) ∈ Pos) := by
    intro k hk
    rw [wall1 F i k hk, wd_act]
    unfold IsNegRoot
    rw [← HXP1EX22Aux.point_neg, HXP1EX22Aux.point_pos]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨⟨k, hk, rfl⟩, h⟩)
    · exact ⟨k, ⟨(Finset.mem_filter.1 hk).1, Or.inl hk⟩, rfl⟩
    · exact ⟨k, ⟨hk, Or.inr ((key k hk).1 h)⟩, rfl⟩
  · rintro ⟨k, ⟨hk, h | h⟩, rfl⟩
    · exact Or.inl ⟨k, h, rfl⟩
    · exact Or.inr ⟨⟨k, hk, rfl⟩, (key k hk).2 h⟩

theorem le5_vals (F : ND χ) : le5 F 0 = (-simpleRoot (nB F), 1) ∧ le5 F 1 = (simpleRoot (nA F), 1) ∧
    le5 F 2 = (simpleRoot (nA F) + simpleRoot (nB F), 1) ∧ le5 F 3 = (simpleRoot (nB F), 1) ∧ le5 F 4 = (-simpleRoot (nA F), 1) :=
  ⟨Prod.ext (rt5_eq F 0).symm rfl, Prod.ext (rt5_eq F 1).symm rfl, Prod.ext (rt5_eq F 2).symm rfl, Prod.ext (rt5_eq F 3).symm rfl,
    Prod.ext (rt5_eq F 4).symm rfl⟩

theorem lam_wts [Finite W] (F : ND χ) {ω₁ ω₂ : B →₀ ℝ} (h : IsWts M (nA F) (nB F) ω₁ ω₂) (v : B →₀ ℝ) :
    TWU.lamV χ v = v (nA F) • ω₁ - v (nB F) • ω₂ := by
  classical
  obtain ⟨rfl, rfl⟩ := wts_unique F h
  have h1 : TWU.lamV χ (simpleRoot (nA F)) = scl F (2, 1) := (vals F).1
  have h2 : TWU.lamV χ (simpleRoot (nB F)) = scl F (-(1, 2)) := (vals F).2.2.2.1
  have hs : ∀ (c : ℝ) x, TWU.lamV χ (c • x) = c • TWU.lamV χ x := by
    intro c x
    unfold TWU.lamV
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  conv_lhs => rw [← HXP1EX22Aux.expand F v]
  unfold HXP1EX22Aux.plane
  rw [HXP1A7Aux.lam_add, hs, hs, h1, h2, ← scl_neg, smul_neg, sub_eq_add_neg]

theorem twexC : REM1.TWEX := by
  classical
  intro B W _ _ M _ _ cs χ a b hA ρ hρ ω₁ ω₂ hω α₁ α₂ s₁ s₂ C₁ C₂
  let F : ND χ := HXP1EX22Aux.OrderedNodes.mk a b hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2
  obtain ⟨v0, v1, v2, v3, v4⟩ := le5_vals F
  have l0 : ((-α₂, 1) : (B →₀ ℝ) × ℕ) = le5 F 0 := v0.symm
  have hC1 : C₁ = (e5 4).map (le5 F) := by
    rw [show e5 4 = {0, 1} by decide, Finset.map_insert, Finset.map_singleton, v0, v1]
  have hC2 : C₂ = (e5 1).map (le5 F) := by
    rw [show e5 1 = {0, 4} by decide, Finset.map_insert, Finset.map_singleton, v0, v4]
  have hlam : lamL χ (-α₂, 1) = ω₂ := by
    rw [(wts_unique F hω).2]; exact (vals F).2.1
  have hw1 : ∀ k : Fin 6, wd6 cs a b k = 1 ∨ wd6 cs a b k = s₁ ↔ k = 0 ∨ k = 1 := by
    intro k
    have h0 : wd6 cs a b 0 = 1 := rfl
    have h1 : wd6 cs a b 1 = s₁ := rfl
    rw [← h0, ← h1, (wd_bij F).1.eq_iff, (wd_bij F).1.eq_iff]
  have hr0 : pt F (1, 0) = α₁ := HXP1EX22Aux.point_a F
  have hr1 : pt F (0, 1) = α₂ := HXP1EX22Aux.point_b F
  have hr2 : pt F (1, 1) = α₁ + α₂ := (rt5_eq F 2).symm
  refine ⟨hlam, ?_, ?_, ⟨by rw [hC1]; exact (cl1 F _).2 (e5_ed 4), by rw [hC2]; exact (cl1 F _).2 (e5_ed 1)⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hne
    rw [labels1 F] at hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hx
    rw [l0] at hne ⊢
    rw [compat1, show ((α₁, 1) : (B →₀ ℝ) × ℕ) = le5 F 1 from v1.symm, show ((-α₁, 1) : (B →₀ ℝ) × ℕ) = le5 F 4 from v4.symm,
      (le5 F).injective.eq_iff, (le5 F).injective.eq_iff]
    simp
  · intro C z hC
    obtain ⟨s, hs, rfl⟩ := (cl1' F C).1 hC
    obtain ⟨k, rfl⟩ := (wd_bij F).2 z
    have hz := hw1 k
    change _ ↔ _ ∧ (wd6 cs a b k = 1 ∨ wd6 cs a b k = s₁)
    rw [hz, hC1, hC2, (Finset.map_injective (le5 F)).eq_iff, (Finset.map_injective (le5 F)).eq_iff, HXP1SEC2Aux.mem_pf]
    have hfix : σ cs (wd6 cs (nA F) (nB F) k) (lamL χ (-α₂, 1)) = ω₂ ↔ k = 0 ∨ k = 1 := by
      rw [hlam, (wts_unique F hω).2, act_scl, (HXP1EX22Aux.scaled_inj F).eq_iff]
      exact (by decide : ∀ k : Fin 6, act k (1, 2) = (1, 2) ↔ k = 0 ∨ k = 1) k
    have hmem : (∃ x ∈ s.map (le5 F), (⟨x.1, x.2, σ cs (wd6 cs (nA F) (nB F) k) (lamL χ x)⟩ : FussVtx B) = ⟨-α₂, 1, ω₂⟩) ↔
        0 ∈ s ∧ (k = 0 ∨ k = 1) := by
      constructor
      · rintro ⟨x, hx, he⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
        injection he with e1 e2 e3
        have hj0 : le5 F j = le5 F 0 := by rw [← l0]; exact Prod.ext e1 e2
        have := (le5 F).injective hj0
        subst this
        exact ⟨hj, hfix.1 (by rw [l0]; exact e3)⟩
      · rintro ⟨h0, h1⟩
        refine ⟨le5 F 0, Finset.mem_map_of_mem _ h0, ?_⟩
        rw [← l0, hfix.2 h1]
    rw [hmem]
    exact and_congr_left fun _ => (by decide : ∀ s ∈ ed5, (0 ∈ s ↔ s = e5 4 ∨ s = e5 1)) s hs
  · rw [hC1, l0, dset1 F ρ hρ, Finset.mem_map' (le5 F)]; decide
  · rw [hC2, l0, dset1 F ρ hρ, Finset.mem_map' (le5 F)]; decide
  · rw [hC1, l0, wall1 F 4 0 (by decide)]; exact hr1
  · rw [hC2, l0, wall1 F 1 0 (by decide)]; exact hr1
  · have : (s₂ * s₁)⁻¹ = wd6 cs a b 3 := wd_inv F 4
    rw [this, (wts_unique F hω).2, scl_neg]
    refine (act_scl F 3 _).trans ?_
    have h3 : α₁ + α₂ = scl F (3, 3) := by
      rw [← hr2]; unfold HXP1EX22Aux.scaled HXP1EX22Aux.point HXP1EX22Aux.plane; module
    rw [h3, scl_sub]
    exact congrArg (scl F) (by decide)
  · have h3 : α₁ + α₂ = scl F (3, 3) := by
      rw [← hr2]; unfold HXP1EX22Aux.scaled HXP1EX22Aux.point HXP1EX22Aux.plane; module
    rw [h3, (wts_unique F hω).2, (wts_unique F hω).1, scl_sub]
    exact congrArg (scl F) (by decide)
  · rw [mul_one, ← hr2, ← hr1, ← HXP1EX22Aux.point_neg]
    exact (wd_act F 3 _).trans (congrArg (pt F) (by decide))
  · rw [← hr1, ← hr0, ← HXP1EX22Aux.point_neg]
    exact (wd_act F 5 _).trans (congrArg (pt F) (by decide))
  · have hinv : (s₂ * s₁)⁻¹ = wd6 cs a b 3 := wd_inv F 4
    have h3 : (s₂ * s₁)⁻¹ * 1 = wd6 cs a b 3 := by rw [mul_one, hinv]
    have h5 : (s₂ * s₁)⁻¹ * s₁ = wd6 cs a b 5 := by rw [hinv]; exact wd_mul F 3 1
    intro C hC z hz
    rw [l0]
    rcases hC with rfl | rfl <;> rcases hz with rfl | rfl
    · rw [hC1, h3, tset1 F ρ hρ 4 3, Finset.mem_map' (le5 F)]; decide
    · rw [hC1, h5, tset1 F ρ hρ 4 5, Finset.mem_map' (le5 F)]; decide
    · rw [hC2, h3, tset1 F ρ hρ 1 3, Finset.mem_map' (le5 F)]; decide
    · rw [hC2, h5, tset1 F ρ hρ 1 5, Finset.mem_map' (le5 F)]; decide

theorem kjexC : REM1.KJEX := by
  classical
  intro B W _ _ M _ _ cs χ a b hA ρ hρ κ α₁ α₂ θ w H G₁ G₂
  let F : ND χ := HXP1EX22Aux.OrderedNodes.mk a b hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2
  have hκb : κ.colour b = true := by change (!χ.colour b) = true; rw [hA.2.2.2.1]; rfl
  have hκa : κ.colour a = false := by change (!χ.colour a) = false; rw [hA.2.2.1]; rfl
  let K : ND κ := HXP1EX22Aux.OrderedNodes.mk b a hA.1.symm (fun t => (hA.2.1 t).symm) hκb hκa (by rw [M.symmetric]; exact hA.2.2.2.2)
  obtain ⟨u0, u1, u2, u3, u4⟩ := le5_vals K
  obtain ⟨v0, v1, v2, v3, v4⟩ := le5_vals F
  have hθ : simpleRoot b + simpleRoot a = θ := add_comm _ _
  have k0 : ((-α₁, 1) : (B →₀ ℝ) × ℕ) = le5 K 0 := u0.symm
  have k1 : ((α₂, 1) : (B →₀ ℝ) × ℕ) = le5 K 1 := u1.symm
  have k2 : ((θ, 1) : (B →₀ ℝ) × ℕ) = le5 K 2 := by rw [u2]; exact Prod.ext hθ.symm rfl
  have k3 : ((α₁, 1) : (B →₀ ℝ) × ℕ) = le5 K 3 := u3.symm
  have k4 : ((-α₂, 1) : (B →₀ ℝ) × ℕ) = le5 K 4 := u4.symm
  have hG1 : G₁ = (e5 4).map (le5 K) := by
    rw [show e5 4 = {0, 1} by decide, Finset.map_insert, Finset.map_singleton, ← k0, ← k1]
  have hG2 : G₂ = (e5 3).map (le5 K) := by
    rw [show e5 3 = {1, 2} by decide, Finset.map_insert, Finset.map_singleton, ← k1, ← k2]
  have hp1 : pt K (1, 0) = α₂ := HXP1EX22Aux.point_a K
  have hp2 : pt K (0, 1) = α₁ := HXP1EX22Aux.point_b K
  have hp3 : pt K (1, 1) = θ := ((rt5_eq K 2).symm).trans hθ
  -- the words of the two frames
  have hsw : ∀ k, wd6 cs a b k = wd6 cs b a ((![0, 2, 1, 4, 3, 5] : Fin 6 → Fin 6) k) := by
    intro k
    have h5 : cs.simple a * cs.simple b * cs.simple a = cs.simple b * cs.simple a * cs.simple b := by
      have := wd_mul F 4 2
      have h : (mulc 4 2 : Fin 6) = 5 := by decide
      rw [h] at this
      exact this.symm
    fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h5
  have hgam : P1L61.gam κ = cs.simple a * cs.simple b := gam_wd K
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, fun C => ?_, ⟨by rw [hG1]; exact (cl1 K _).2 (e5_ed 4), by rw [hG2]; exact (cl1 K _).2 (e5_ed 3)⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨hgam, ?_, ?_⟩, ?_⟩
  · rw [labels1 K, show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
    simp only [Finset.map_insert, Finset.map_singleton, ← k0, ← k1, ← k2, ← k3, ← k4]
  · rw [k0]; exact pos1 K 0
  · rw [k1]; exact pos1 K 1
  · rw [k2]; exact pos1 K 2
  · rw [k3]; exact pos1 K 3
  · rw [k4]; exact pos1 K 4
  · intro ω₁ ω₂ hω v
    exact lam_wts K ⟨hω.2.2.2, hω.2.2.1, hω.2.1, hω.1⟩ v
  · change P1T51B.H χ 1 (simpleRoot a, 1) = _
    rw [HXP1T51BAux.Half.H_simple χ 1 a hA.2.2.1 1]; simp [α₁]
  · have hpt : θ ∈ positiveRoots cs := by rw [← hp3, HXP1EX22Aux.point_pos]; decide
    change P1T51B.H χ 1 (θ, 1) = _
    rw [HXP1T51BAux.Half.H_ord χ 1 hpt (by
      rintro ⟨i, hi, h⟩
      obtain rfl : i = a := (hA.2.1 i).resolve_right fun e => by rw [e, hA.2.2.2.1] at hi; cases hi
      have h' : pt F (1, 1) = pt F (1, 0) := by rw [HXP1EX22Aux.point_a]; exact ((rt5_eq F 2).symm).trans h
      exact absurd (HXP1EX22Aux.point_inj F h') (by decide)) 1]
    have e : θ = pt F (1, 1) := rt5_eq F 2
    rw [e]
    change (σ cs (χ.prod true) (pt F _), 1) = _
    rw [(HXP1EX22Aux.colour_prods F).1, HXP1EX22Aux.reflect_a]
    exact Prod.ext (HXP1EX22Aux.point_b F) rfl
  · have hpt : α₂ ∈ positiveRoots cs := by rw [← hp1, HXP1EX22Aux.point_pos]; decide
    change P1T51B.H χ 1 (α₂, 1) = _
    rw [HXP1T51BAux.Half.H_ord χ 1 hpt (by
      rintro ⟨i, hi, h⟩
      obtain rfl : i = a := (hA.2.1 i).resolve_right fun e => by rw [e, hA.2.2.2.1] at hi; cases hi
      have h' : pt F (0, 1) = pt F (1, 0) := by rw [HXP1EX22Aux.point_a, HXP1EX22Aux.point_b]; exact h
      exact absurd (HXP1EX22Aux.point_inj F h') (by decide)) 1]
    have e : α₂ = pt F (0, 1) := (HXP1EX22Aux.point_b F).symm
    rw [e]
    change (σ cs (χ.prod true) (pt F _), 1) = _
    rw [(HXP1EX22Aux.colour_prods F).1, HXP1EX22Aux.reflect_a]
    exact Prod.ext (rt5_eq F 2).symm rfl
  · have e1 : ({(α₁, 1), (θ, 1)} : Finset ((B →₀ ℝ) × ℕ)) = (e5 3).map (le5 F) := by
      rw [show e5 3 = {1, 2} by decide, Finset.map_insert, Finset.map_singleton, v1, v2]
    have e2 : ({(θ, 1), (α₂, 1)} : Finset ((B →₀ ℝ) × ℕ)) = (e5 2).map (le5 F) := by
      rw [show e5 2 = {2, 3} by decide, Finset.map_insert, Finset.map_singleton, v2, v3]
    rw [e1, e2, cl1' F]
    have hpos : ∀ s : Finset (Fin 5), (∀ x ∈ s.map (le5 F), x.1 ∈ positiveRoots cs) ↔ ∀ k ∈ s, r5c k ∈ Pos := by
      intro s
      simp only [Finset.forall_mem_map]
      exact forall₂_congr fun k _ => HXP1EX22Aux.point_pos F _
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, h⟩
      rcases (by decide : ∀ s ∈ ed5, (∀ k ∈ s, r5c k ∈ Pos) → s = e5 3 ∨ s = e5 2) s hs ((hpos s).1 h) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨_, e5_ed 3, rfl⟩, (hpos _).2 (by decide)⟩
      · exact ⟨⟨_, e5_ed 2, rfl⟩, (hpos _).2 (by decide)⟩
  · rw [hG1, dset1 K ρ hρ, show dd1 4 = ∅ by decide]; rfl
  · rw [hG1, k0, wall1 K 4 0 (by decide)]; exact hp2
  · rw [hG1, k1, wall1 K 4 1 (by decide)]; exact hp1
  · rw [hG2, dset1 K ρ hρ, show dd1 3 = {2} by decide, Finset.map_singleton, k2]
  · rw [hG2, k1, wall1 K 3 1 (by decide)]; exact hp3
  · rw [hG2, k2, wall1 K 3 2 (by decide)]; exact hp2
  · have hT : ∀ k, (Tset cs κ 1 ρ G₁ (w k)).card = (ts1 ((![0, 2, 1, 4, 3, 5] : Fin 6 → Fin 6) k) 4).card := fun k => by
      change (Tset cs κ 1 ρ G₁ (wd6 cs a b k)).card = _
      rw [hG1, hsw]; exact (congrArg Finset.card (tset1 K ρ hρ 4 _)).trans (Finset.card_map _)
    simp only [hT]; decide
  · have hT : ∀ k, (Tset cs κ 1 ρ G₂ (w k)).card = (ts1 ((![0, 2, 1, 4, 3, 5] : Fin 6 → Fin 6) k) 3).card := fun k => by
      change (Tset cs κ 1 ρ G₂ (wd6 cs a b k)).card = _
      rw [hG2, hsw]; exact (congrArg Finset.card (tset1 K ρ hρ 3 _)).trans (Finset.card_map _)
    simp only [hT]; decide
  · unfold P1T63.piC
    rw [hG1, dset1 K ρ hρ, show dd1 4 = ∅ by decide, hgam]
    simp [P1L61.uf]
  · unfold P1T63.piC
    rw [hG2, dset1 K ρ hρ, show dd1 3 = {2} by decide, Finset.map_singleton, ← k2]
    have hu : P1L61.uf cs ρ {(θ, 1)} = wd6 cs a b 5 := by
      unfold P1L61.uf
      simp only [Finset.toList_singleton, List.mergeSort_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact root_theta F
    rw [hu, hgam]
    have h1 : (wd6 cs a b 5)⁻¹ = wd6 cs a b 5 := wd_inv F 5
    rw [h1]
    exact wd_mul F 3 5
  · intro x
    obtain ⟨k, rfl⟩ := (wd_bij F).2 x
    change (P1T64.leT cs (wd6 cs a b k) _ ∧ ∀ i, wd6 cs a b k ∉ _) ↔ wd6 cs a b k = wd6 cs a b 3 ∨ wd6 cs a b k = rootRefl cs (simpleRoot a + simpleRoot b)
    rw [show rootRefl cs (simpleRoot a + simpleRoot b) = wd6 cs a b 5 from root_theta F, (wd_bij F).1.eq_iff, (wd_bij F).1.eq_iff]
    have hle : P1T64.leT cs (wd6 cs a b k) (P1L61.gam κ) ↔ k ≠ 4 := by
      have := nc_code K (card_two K) ((![0, 2, 1, 4, 3, 5] : Fin 6 → Fin 6) k)
      rw [hsw]
      exact this.trans ((by decide : ∀ k : Fin 6, (![0, 2, 1, 4, 3, 5] : Fin 6 → Fin 6) k ≠ 3 ↔ k ≠ 4) k)
    -- a standard parabolic subgroup keeps the omitted coordinate
    have hpar : ∀ i j : B, j ≠ i → ∀ g ∈ Subgroup.closure (cs.simple '' {l | l ≠ i}), ∀ v : B →₀ ℝ, (σ cs g v) i = v i := by
      intro i j _ g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        intro v
        rw [Glue.geometricRepresentation_simple_apply]
        simp [simpleRoot, Ne.symm hl]
      | one => intro v; rw [Glue.geometricRepresentation_one_apply]
      | mul x y _ _ hx hy => intro v; rw [Glue.geometricRepresentation_mul_apply, hx, hy]
      | inv x _ hx =>
        intro v
        have := hx (σ cs x⁻¹ v)
        rw [← Glue.geometricRepresentation_mul_apply, mul_inv_cancel, Glue.geometricRepresentation_one_apply] at this
        exact this.symm
    have hca : ∀ z : ℤ × ℤ, (pt F z) a = z.1 := fun z => HXP1EX22Aux.plane_a F _ _
    have hcb : ∀ z : ℤ × ℤ, (pt F z) b = z.2 := fun z => HXP1EX22Aux.plane_b F _ _
    have hfa : wd6 cs a b k ∈ Subgroup.closure (cs.simple '' {l | l ≠ a}) → k = 0 ∨ k = 2 := by
      intro h
      have h1 := hpar a b hA.1.symm _ h (pt F (1, 0))
      have h2 := hpar a b hA.1.symm _ h (pt F (0, 1))
      rw [show σ cs (wd6 cs a b k) _ = _ from wd_act F k _, hca, hca] at h1 h2
      exact (by decide : ∀ k : Fin 6, (act k (1, 0)).1 = 1 → (act k (0, 1)).1 = 0 → k = 0 ∨ k = 2) k (by exact_mod_cast h1) (by exact_mod_cast h2)
    have hfb : wd6 cs a b k ∈ Subgroup.closure (cs.simple '' {l | l ≠ b}) → k = 0 ∨ k = 1 := by
      intro h
      have h1 := hpar b a hA.1 _ h (pt F (1, 0))
      have h2 := hpar b a hA.1 _ h (pt F (0, 1))
      rw [show σ cs (wd6 cs a b k) _ = _ from wd_act F k _, hcb, hcb] at h1 h2
      exact (by decide : ∀ k : Fin 6, (act k (1, 0)).2 = 0 → (act k (0, 1)).2 = 1 → k = 0 ∨ k = 1) k (by exact_mod_cast h1) (by exact_mod_cast h2)
    rw [hle]
    constructor
    · rintro ⟨h4, h⟩
      have h0 : k ≠ 0 := by rintro rfl; exact h a (Subgroup.one_mem _)
      have h1 : k ≠ 1 := by rintro rfl; exact h b (Subgroup.subset_closure ⟨a, hA.1, rfl⟩)
      have h2 : k ≠ 2 := by rintro rfl; exact h a (Subgroup.subset_closure ⟨b, hA.1.symm, rfl⟩)
      exact (by decide : ∀ k : Fin 6, k ≠ 4 → k ≠ 0 → k ≠ 1 → k ≠ 2 → k = 3 ∨ k = 5) k h4 h0 h1 h2
    · intro h
      refine ⟨by rcases h with rfl | rfl <;> decide, fun i hi => ?_⟩
      rcases hA.2.1 i with rfl | rfl
      · rcases hfa hi with rfl | rfl <;> revert h <;> decide
      · rcases hfb hi with rfl | rfl <;> revert h <;> decide

end HXREM1Tab

end PartI

section PartJ

open F1 F16 FUSS P1OF

namespace REM1

/-- The three elementary facts on the reflection length. -/
def FACTS : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (∀ x y z : W, P1T64.leT cs x y → y = x * z → F9.reflLength cs x + F9.reflLength cs z = F9.reflLength cs y → P1T64.leT cs z y) ∧
    (∀ l : List (B →₀ ℝ), (∀ r ∈ l, r ∈ roots cs) → F9.reflLength cs (l.map (rootRefl cs)).prod = l.length →
      LinearIndependent ℝ (fun i : Fin l.length => l.get i) ∧ (l.map (rootRefl cs)).Nodup) ∧
    ∀ (x y : W) (i : B), x * y = x * cs.simple i * x⁻¹ * (x * (cs.simple i * y)))

/-- The number of factors in a shortest product of transpositions: the reflection length of `S₄`. -/
noncomputable def tl (π : Equiv.Perm (Fin 4)) : ℕ :=
  sInf {k | ∃ l : List (Equiv.Perm (Fin 4)), l.length = k ∧ (∀ t ∈ l, t.IsSwap) ∧ l.prod = π}

/-- The hyperplane `x₁ + x₂ + x₃ + x₄ = 0` and in it the fixed space of a permutation; positions `1, …, 4` are `0, …, 3`. -/
def fixS (π : Equiv.Perm (Fin 4)) : Set (Fin 4 → ℝ) := {x | ∑ i, x i = 0 ∧ ∀ i, x (π i) = x i}

/-- A flat: an intersection of the hyperplanes `x_i = x_j`, `(i, j) ∈ A`. -/
def flatS (A : Set (Fin 4 × Fin 4)) : Set (Fin 4 → ℝ) := {x | ∑ i, x i = 0 ∧ ∀ p ∈ A, x p.1 = x p.2}

/-- The example of the paragraph "Flat by flat": `W = S₄`, `s_i = (i, i+1)`; `γ = c_K c_J` for the two colourings is `s₂ s₁ s₃` or `s₁ s₃ s₂`. -/
def FLAT4 : Prop :=
  ∀ γ : Equiv.Perm (Fin 4), γ = Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 2 3) ∨ γ = Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 →
    let NC : Equiv.Perm (Fin 4) → Prop := fun π => tl π + tl (π⁻¹ * γ) = tl γ
    let π₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    let X₀ : Set (Fin 4 → ℝ) := {x | ∑ i, x i = 0 ∧ x 0 = x 3 ∧ x 1 = x 2}
    (tl γ = 3 ∧ (∀ i, γ (γ (γ (γ i))) = i) ∧ ((γ 0 = 2 ∧ γ 2 = 3 ∧ γ 3 = 1 ∧ γ 1 = 0) ∨ (γ 0 = 1 ∧ γ 1 = 3 ∧ γ 3 = 2 ∧ γ 2 = 0))) ∧
    (∀ t : Equiv.Perm (Fin 4), t.IsSwap → NC t ∧ tl (t * γ) = 2) ∧
    (∀ x, NC x → NC (x⁻¹ * γ) ∧ tl (x⁻¹ * γ) = 3 - tl x) ∧
    ({π | NC π ∧ tl π = 0}.ncard = 1 ∧ {π | NC π ∧ tl π = 1}.ncard = 6 ∧ {π | NC π ∧ tl π = 2}.ncard = 6 ∧ {π | NC π ∧ tl π = 3}.ncard = 1 ∧
      {π | NC π}.ncard = 14) ∧
    {X | ∃ A, X = flatS A}.ncard = 15 ∧
    (tl (π₀⁻¹ * γ) = 3 ∧ ¬ NC π₀) ∧
    (X₀ = fixS π₀ ∧ (∀ π, fixS π = X₀ → π = π₀) ∧ ∃ A, X₀ = flatS A) ∧
    ∀ A, (¬ ∃ π, NC π ∧ fixS π = flatS A) ↔ flatS A = X₀

end REM1

namespace HXREM1Aux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem factsC : REM1.FACTS := by
  classical
  intro B W _ _ M _ _ cs
  refine ⟨?_, fun l hl hlen => ?_, fun x y i => ?_⟩
  · rintro x y z _ rfl hs
    unfold P1T64.leT
    have : z⁻¹ * (x * z) = z⁻¹ * x * (z⁻¹)⁻¹ := by group
    rw [this]
    have hc := F48.RlApi.reflLength_conj cs z⁻¹ x
    have hc' : F9.reflLength cs (z⁻¹ * x * (z⁻¹)⁻¹) = F9.reflLength cs x := hc
    rw [hc', add_comm]; exact hs
  · set g := (l.map (rootRefl cs)).prod with hg
    have hcar : F9.reflLength cs g + Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs g - LinearMap.id :
        (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) = Fintype.card B := F9.carter_reflLength_add_finrank_ker cs g
    have hsub : LinearMap.range (CoxeterSystem.geometricRepresentation cs g - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ≤
        Submodule.span ℝ (Set.range fun i : Fin l.length => l.get i) := by
      rintro _ ⟨y, rfl⟩
      have h := CosetBridge.word_displacement (cs := cs) l hl y
      have e : Set.range (fun i : Fin l.length => l.get i) = {x | x ∈ l} := by
        ext x; simp [List.mem_iff_get]
      rw [e]
      exact h
    have hrank := LinearMap.finrank_range_add_finrank_ker
      (CoxeterSystem.geometricRepresentation cs g - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    rw [Module.finrank_finsupp_self] at hrank
    have hle := Submodule.finrank_mono hsub
    have hind : LinearIndependent ℝ (fun i : Fin l.length => l.get i) := by
      rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin]
      change l.length ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin l.length => l.get i))
      omega
    refine ⟨hind, ?_⟩
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi : (i : ℕ) < l.length := by simpa using i.2
    have hj : (j : ℕ) < l.length := by simpa using j.2
    by_contra hne
    have h1 : rootRefl cs (l.get ⟨i, hi⟩) = rootRefl cs (l.get ⟨j, hj⟩) := by simpa using hij
    have hne' : (⟨i, hi⟩ : Fin l.length) ≠ ⟨j, hj⟩ := fun h => hne (Fin.ext (by simpa using h))
    rcases F48.RootApi.rootRefl_inj cs (hl _ (List.get_mem _ _)) (hl _ (List.get_mem _ _)) h1 with h | h
    · exact hne' (hind.injective h)
    · have h2 := Fintype.linearIndependent_iff.1 hind
        ((Pi.single ⟨i, hi⟩ 1 : Fin l.length → ℝ) + Pi.single ⟨j, hj⟩ 1) (by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [h]; exact neg_add_cancel _) ⟨i, hi⟩
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne'] at h2
      norm_num at h2
  · have := cs.simple_mul_simple_self i
    calc x * y = x * (cs.simple i * cs.simple i) * y := by rw [this, mul_one]
      _ = _ := by group

/-! ### `S₄` -/

/-- The least element of the orbit of `i`. -/
def mo (π : Equiv.Perm (Fin 4)) (i : Fin 4) : Fin 4 := min (min i (π i)) (min (π (π i)) (π (π (π i))))

/-- `4` minus the number of the orbits. -/
def tv (π : Equiv.Perm (Fin 4)) : ℕ := 4 - (Finset.univ.filter fun i => mo π i = i).card

theorem tv_step : ∀ π : Equiv.Perm (Fin 4), ∀ i j : Fin 4, i ≠ j → tv (Equiv.swap i j * π) ≤ tv π + 1 := by decide +kernel

theorem tv_down : ∀ π : Equiv.Perm (Fin 4), π = 1 ∨ ∃ i j : Fin 4, i ≠ j ∧ tv (Equiv.swap i j * π) + 1 = tv π := by decide +kernel

theorem tv_one : tv 1 = 0 := by decide +kernel

theorem tl_tv (π : Equiv.Perm (Fin 4)) : REM1.tl π = tv π := by
  have low : ∀ l : List (Equiv.Perm (Fin 4)), (∀ t ∈ l, t.IsSwap) → tv l.prod ≤ l.length := by
    intro l
    induction l with
    | nil => intro _; rw [List.prod_nil, tv_one]; exact Nat.zero_le _
    | cons t l ih =>
      intro h
      obtain ⟨i, j, hij, rfl⟩ := h t List.mem_cons_self
      rw [List.prod_cons, List.length_cons]
      exact (tv_step _ i j hij).trans (Nat.succ_le_succ (ih fun t ht => h t (List.mem_cons_of_mem _ ht)))
  have up : ∀ n, ∀ π, tv π = n → ∃ l : List (Equiv.Perm (Fin 4)), l.length = n ∧ (∀ t ∈ l, t.IsSwap) ∧ l.prod = π := by
    intro n
    induction n with
    | zero =>
      intro π h
      rcases tv_down π with rfl | ⟨i, j, _, h1⟩
      · exact ⟨[], rfl, by simp, rfl⟩
      · omega
    | succ n ih =>
      intro π h
      rcases tv_down π with rfl | ⟨i, j, hij, h1⟩
      · rw [tv_one] at h; omega
      · obtain ⟨l, a1, a2, a3⟩ := ih (Equiv.swap i j * π) (by omega)
        refine ⟨Equiv.swap i j :: l, by simp [a1], ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.1 ht with rfl | ht
          · exact ⟨i, j, hij, rfl⟩
          · exact a2 t ht
        · rw [List.prod_cons, a3, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  unfold REM1.tl
  refine le_antisymm (Nat.sInf_le (up _ π rfl)) (le_csInf ⟨_, up _ π rfl⟩ ?_)
  rintro k ⟨l, rfl, h, rfl⟩
  exact low l h

/-- The flat of a function that sends each point to the least point of its class. -/
def FS (f : Fin 4 → Fin 4) : Set (Fin 4 → ℝ) := {x | ∑ i, x i = 0 ∧ ∀ i, x i = x (f i)}

def IsMin (f : Fin 4 → Fin 4) : Prop := ∀ i, f i ≤ i ∧ f (f i) = f i

instance : DecidablePred IsMin := fun f => by unfold IsMin; infer_instance

theorem FS_le {f g : Fin 4 → Fin 4} (hf : IsMin f) (hg : IsMin g) (h : FS f ⊆ FS g) (i : Fin 4) : f i ≤ g i := by
  let x : Fin 4 → ℝ := fun j => 4 * (if f j = f i then 1 else 0) - ∑ l, (if f l = f i then 1 else 0)
  have hx : x ∈ FS f := by
    refine ⟨?_, fun j => ?_⟩
    · simp only [x, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · simp only [x, (hf j).2]
  have h1 := (h hx).2 i
  simp only [x, sub_left_inj, ite_true] at h1
  have h2 : f (g i) = f i := by
    by_contra hne
    rw [ite_eq_right hne] at h1
    norm_num at h1
  rw [← h2]
  exact (hf (g i)).1

theorem FS_inj {f g : Fin 4 → Fin 4} (hf : IsMin f) (hg : IsMin g) (h : FS f = FS g) : f = g :=
  funext fun i => le_antisymm (FS_le hf hg h.le i) (FS_le hg hf h.ge i)

theorem flat_FS (A : Set (Fin 4 × Fin 4)) : ∃ f, IsMin f ∧ REM1.flatS A = FS f := by
  classical
  let r : Fin 4 → Fin 4 → Prop := Relation.EqvGen fun i j => (i, j) ∈ A
  have hr : Equivalence r := Relation.EqvGen.is_equivalence _
  have hne : ∀ i, (Finset.univ.filter fun j => r j i).Nonempty := fun i => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.refl i⟩⟩
  let f : Fin 4 → Fin 4 := fun i => (Finset.univ.filter fun j => r j i).min' (hne i)
  have hfr : ∀ i, r (f i) i := fun i => (Finset.mem_filter.1 (Finset.min'_mem _ (hne i))).2
  have hcong : ∀ i j, r i j → f i = f j := by
    intro i j hij
    have : (Finset.univ.filter fun l => r l i) = Finset.univ.filter fun l => r l j :=
      Finset.filter_congr fun l _ => ⟨fun h => hr.trans h hij, fun h => hr.trans h (hr.symm hij)⟩
    simp only [f, this]
  refine ⟨f, fun i => ⟨Finset.min'_le (Finset.univ.filter fun j => r j i) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.refl i⟩), hcong _ _ (hfr i)⟩, ?_⟩
  ext x
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h p hp => ?_⟩
  · have : ∀ i j, r i j → x i = x j := by
      intro i j hij
      induction hij with
      | rel i j h' => exact h (i, j) h'
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (this _ _ (hfr i)).symm
  · rw [h p.1, h p.2, hcong p.1 p.2 (Relation.EqvGen.rel _ _ hp)]

theorem FS_flat (f : Fin 4 → Fin 4) : ∃ A, FS f = REM1.flatS A := by
  refine ⟨Set.range fun i => (i, f i), ?_⟩
  ext x
  refine and_congr_right fun _ => ⟨?_, fun h i => h (i, f i) ⟨i, rfl⟩⟩
  rintro h _ ⟨i, rfl⟩; exact h i

theorem mo_min : ∀ π, IsMin (mo π) := by decide +kernel
theorem mo_inv : ∀ π : Equiv.Perm (Fin 4), ∀ i, mo π (π i) = mo π i := by decide +kernel

theorem fix_FS (π : Equiv.Perm (Fin 4)) : REM1.fixS π = FS (mo π) := by
  ext x
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
  · have h1 := h i
    have h2 := (h (π i)).trans h1
    have h3 := (h (π (π i))).trans h2
    unfold mo
    rcases min_choice (min i (π i)) (min (π (π i)) (π (π (π i)))) with e | e <;> rw [e]
    · rcases min_choice i (π i) with e | e <;> rw [e]; exact h1.symm
    · rcases min_choice (π (π i)) (π (π (π i))) with e | e <;> rw [e]
      · exact h2.symm
      · exact h3.symm
  · rw [h (π i), mo_inv, ← h i]

def f0 : Fin 4 → Fin 4 := ![0, 1, 1, 0]

theorem flat4C : REM1.FLAT4 := by
  classical
  intro γ hγ NC π₀ X₀
  have hNC : ∀ π, NC π ↔ tv π + tv (π⁻¹ * γ) = tv γ := fun π => by simp only [NC, tl_tv]
  have hX : X₀ = FS f0 := by
    ext x
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨h 3 |>.symm, h 2 |>.symm⟩⟩
    rintro ⟨h1, h2⟩ i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h1.symm
  have hf0 : IsMin f0 := by decide
  have hset : ∀ k, {π | NC π ∧ REM1.tl π = k}.ncard = (Finset.univ.filter fun π => tv π + tv (π⁻¹ * γ) = tv γ ∧ tv π = k).card := by
    intro k
    rw [← Set.ncard_coe_finset]; congr 1; ext π
    simp only [Set.mem_ofPred_eq, hNC, tl_tv, Finset.coe_filter, Finset.mem_univ, true_and]
  have hset' : {π | NC π}.ncard = (Finset.univ.filter fun π => tv π + tv (π⁻¹ * γ) = tv γ).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext π
    simp only [Set.mem_ofPred_eq, hNC, Finset.coe_filter, Finset.mem_univ, true_and]
  have h15 : {X | ∃ A, X = REM1.flatS A}.ncard = 15 := by
    have : {X | ∃ A, X = REM1.flatS A} = FS '' (↑(Finset.univ.filter IsMin) : Set (Fin 4 → Fin 4)) := by
      ext X
      constructor
      · rintro ⟨A, rfl⟩
        obtain ⟨f, hf, h⟩ := flat_FS A
        exact ⟨f, by simpa using hf, h.symm⟩
      · rintro ⟨f, _, rfl⟩; exact FS_flat f
    rw [this, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    · decide +kernel
    · intro f hf g hg h
      exact FS_inj (by simpa using hf) (by simpa using hg) h
  have hπ₀ : X₀ = REM1.fixS π₀ := by
    rw [hX, fix_FS]; congr 1; decide +kernel
  have huniq : ∀ π, REM1.fixS π = X₀ → π = π₀ := by
    intro π h
    rw [hX, fix_FS] at h
    exact (by decide +kernel : ∀ π : Equiv.Perm (Fin 4), mo π = f0 → π = Equiv.swap 0 3 * Equiv.swap 1 2) π (FS_inj (mo_min π) hf0 h)
  have hlast : (∀ f : Fin 4 → Fin 4, IsMin f → ((¬ ∃ π : Equiv.Perm (Fin 4), tv π + tv (π⁻¹ * γ) = tv γ ∧ mo π = f) ↔ f = f0)) →
      ∀ A, (¬ ∃ π, NC π ∧ REM1.fixS π = REM1.flatS A) ↔ REM1.flatS A = X₀ := by
    intro h A
    obtain ⟨f, hf, hA⟩ := flat_FS A
    have e1 : (∃ π, NC π ∧ REM1.fixS π = REM1.flatS A) ↔ ∃ π : Equiv.Perm (Fin 4), tv π + tv (π⁻¹ * γ) = tv γ ∧ mo π = f := by
      refine exists_congr fun π => ?_
      rw [hNC, hA, fix_FS]
      exact and_congr_right fun _ => ⟨fun h => FS_inj (mo_min π) hf h, fun h => by rw [h]⟩
    rw [e1, h f hf, hA, hX]
    exact ⟨fun h => by rw [h], fun h => FS_inj hf hf0 h⟩
  have hall : (tv γ = 3 ∧ (∀ i, γ (γ (γ (γ i))) = i) ∧ ((γ 0 = 2 ∧ γ 2 = 3 ∧ γ 3 = 1 ∧ γ 1 = 0) ∨ (γ 0 = 1 ∧ γ 1 = 3 ∧ γ 3 = 2 ∧ γ 2 = 0))) ∧
      (∀ i j : Fin 4, i ≠ j → tv (Equiv.swap i j) + tv ((Equiv.swap i j)⁻¹ * γ) = tv γ ∧ tv (Equiv.swap i j * γ) = 2) ∧
      (∀ x : Equiv.Perm (Fin 4), tv x + tv (x⁻¹ * γ) = tv γ → tv (x⁻¹ * γ) + tv ((x⁻¹ * γ)⁻¹ * γ) = tv γ ∧ tv (x⁻¹ * γ) = 3 - tv x) ∧
      ((Finset.univ.filter fun π => tv π + tv (π⁻¹ * γ) = tv γ ∧ tv π = 0).card = 1 ∧ (Finset.univ.filter fun π => tv π + tv (π⁻¹ * γ) = tv γ ∧ tv π = 1).card = 6 ∧
        (Finset.univ.filter fun π => tv π + tv (π⁻¹ * γ) = tv γ ∧ tv π = 2).card = 6 ∧ (Finset.univ.filter fun π => tv π + tv (π⁻¹ * γ) = tv γ ∧ tv π = 3).card = 1 ∧
        (Finset.univ.filter fun π => tv π + tv (π⁻¹ * γ) = tv γ).card = 14) ∧
      (tv ((Equiv.swap 0 3 * Equiv.swap 1 2)⁻¹ * γ) = 3 ∧ ¬ tv (Equiv.swap 0 3 * Equiv.swap 1 2) + tv ((Equiv.swap 0 3 * Equiv.swap 1 2)⁻¹ * γ) = tv γ) ∧
      ∀ f : Fin 4 → Fin 4, IsMin f → ((¬ ∃ π : Equiv.Perm (Fin 4), tv π + tv (π⁻¹ * γ) = tv γ ∧ mo π = f) ↔ f = f0) := by
    clear hset hset' hNC hlast
    rcases hγ with rfl | rfl <;> decide +kernel
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hall
  refine ⟨by rw [tl_tv]; exact a1, ?_, fun x hx => ?_, ?_, h15, ⟨by rw [tl_tv]; exact a5.1, fun h => a5.2 ((hNC _).1 h)⟩,
    ⟨hπ₀, huniq, hX ▸ FS_flat f0⟩, hlast a6⟩
  · rintro t ⟨i, j, hij, rfl⟩
    rw [hNC, tl_tv]; exact a2 i j hij
  · rw [hNC, tl_tv, tl_tv]; exact a3 x ((hNC x).1 hx)
  · rw [hset, hset, hset, hset, hset']; exact a4

end HXREM1Aux

end PartJ

section PartK

open F1 F16 FUSS P1OF

namespace REM1

/-- the relation of the text is invariant under the rotation `R`, it
obeys the rule for the labels `-α_i`, every `R`-orbit of labels meets the labels `-α_i`, and each relation on the labels with the first two properties
is the relation of the text on every pair of different labels. -/
def UNIQ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), IsIrreducible M → 1 ≤ m →
    (∀ a ∈ labelsM cs m, rotP χ m a ∈ labelsM cs m ∧ ∃ n i, (rotP χ m)^[n] a = (-simpleRoot i, 1)) ∧
    (∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, CompatP χ m (rotP χ m a) (rotP χ m b) ↔ CompatP χ m a b) ∧
    (∀ i, ∀ b ∈ labelsM cs m, b ≠ (-simpleRoot i, 1) → (CompatP χ m (-simpleRoot i, 1) b ↔ b.1 i = 0)) ∧
    ∀ S : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop,
      (∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, S (rotP χ m a) (rotP χ m b) ↔ S a b) →
      (∀ i, ∀ b ∈ labelsM cs m, b ≠ (-simpleRoot i, 1) → (S (-simpleRoot i, 1) b ↔ b.1 i = 0)) →
      ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, a ≠ b → (S a b ↔ CompatP χ m a b)

end REM1

namespace HXREM1Aux

open private HXP1L43SAux.Euler.reaches_negative from Library.Steps.P1l43s

theorem uniqC : REM1.UNIQ := by
  classical
  intro B W _ _ M _ _ cs χ m hirr hm
  have hmem : ∀ a ∈ labelsM cs m, rotP χ m a ∈ labelsM cs m := fun a ha => HXP1T51BAux.Half.rot_mem χ m hm ha
  have hreach : ∀ a ∈ labelsM cs m, ∃ n i, (rotP χ m)^[n] a = (-simpleRoot i, 1) := by
    rintro ⟨x, k⟩ ha
    obtain ⟨hk, hkm, hx | ⟨⟨i, rfl⟩, rfl⟩⟩ := (HXP1T51BAux.Half.label_iff m x k).1 ha
    · exact HXP1L43SAux.Euler.reaches_negative χ m hm hx k hk hkm
    · exact ⟨0, i, rfl⟩
  obtain ⟨t, ht⟩ := HXP1T51BAux.Half.undo_full χ m hm
  have hper : ∀ a ∈ labelsM cs m, (rotP χ m)^[t + m] a = a := fun a ha => by
    rw [Function.iterate_add_apply]; exact ht a ha
  have hinj : ∀ n, ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, (rotP χ m)^[n] a = (rotP χ m)^[n] b → a = b := by
    intro n
    induction n with
    | zero => intro a _ b _ h; exact h
    | succ n ih =>
      intro a ha b hb h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
      have h1 := ih _ (hmem a ha) _ (hmem b hb) h
      have e : t + m = (t + m - 1) + 1 := by omega
      rw [← hper a ha, ← hper b hb, e, Function.iterate_succ_apply, Function.iterate_succ_apply, h1]
  have hrule : ∀ i, ∀ b ∈ labelsM cs m, b ≠ (-simpleRoot i, 1) → (CompatP χ m (-simpleRoot i, 1) b ↔ b.1 i = 0) := by
    intro i b hb hne
    rw [HXP1L43AAux.compat_swap]
    exact HXP1L43AAux.neg_criterion (F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr) m hm i hb hne
  have hinv : ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, CompatP χ m (rotP χ m a) (rotP χ m b) ↔ CompatP χ m a b := by
    intro a ha b hb
    constructor
    · rintro ⟨n, i, h1, h2⟩
      exact ⟨n + 1, i, h1, h2⟩
    · rintro ⟨n, i, h1, h2⟩

      refine ⟨n + (t + m) - 1, i, ?_, ?_⟩
      · rw [← Function.iterate_succ_apply, show (n + (t + m) - 1).succ = n + (t + m) by omega, Function.iterate_add_apply, hper a ha]; exact h1
      · rw [← Function.iterate_succ_apply, show (n + (t + m) - 1).succ = n + (t + m) by omega, Function.iterate_add_apply, hper b hb]; exact h2
  refine ⟨fun a ha => ⟨hmem a ha, hreach a ha⟩, hinv, hrule, fun S hS hR a ha b hb hab => ?_⟩
  have key : ∀ T : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop, (∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, T (rotP χ m a) (rotP χ m b) ↔ T a b) →
      ∀ n, ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, T ((rotP χ m)^[n] a) ((rotP χ m)^[n] b) ↔ T a b := by
    intro T hT n
    induction n with
    | zero => intro a _ b _; exact Iff.rfl
    | succ n ih =>
      intro a ha b hb
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih _ (hmem a ha) _ (hmem b hb), hT a ha b hb]
  obtain ⟨n, i, hn⟩ := hreach a ha
  have hbn : (rotP χ m)^[n] b ∈ labelsM cs m := HXP1T51BAux.Half.rot_iter_mem χ m hm n hb
  have hne : (rotP χ m)^[n] b ≠ (-simpleRoot i, 1) := fun h => hab (hinj n a ha b hb (hn.trans h.symm))
  rw [← key S hS n a ha b hb, ← key (CompatP χ m) hinv n a ha b hb, hn, hR i _ hbn hne, hrule i _ hbn hne]

end HXREM1Aux

end PartK

section PartL

open F1 F16 FUSS P1OF

namespace REM1

/-- the lines of `A^X` for `dim X = 2` are the `X ∩ H`, `H` a reflecting hyperplane that does not contain `X`. -/
def APPFACTS : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X →
      (Module.finrank ℝ X = 0 → ∀ t, P2T1.chiX cs μ X t = 1) ∧
      (Module.finrank ℝ X = 1 → ∀ t, P2T1.chiX cs μ X t = t - 1) ∧
      (Module.finrank ℝ X = 2 → ∃ N : ℕ, N = {L | ∃ s, cs.IsReflection s ∧ ¬ X ≤ PRINTBR.fixSp cs s ∧ L = X ⊓ PRINTBR.fixSp cs s}.ncard ∧ 2 ≤ N ∧
        ∀ t, P2T1.chiX cs μ X t = t ^ 2 - N * t + N - 1 ∧ P2T1.chiX cs μ X t = (t - 1) * (t - (N - 1)))) ∧
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X →
      ∀ t < 0, 0 < (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X t) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_cs : CoxeterSystem M W),
    IsIrreducible M → 5 ≤ Fintype.card B →
      (∀ i j, M i j ≤ 3) ∨ ∃ p : Fin (Fintype.card B) ≃ B, ∀ i j, M (p i) (p j) =
        if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then 4 else 3) else 2

end REM1

namespace HXREM1Aux

set_option linter.unusedSectionVars false

open private HXP53AAux.exists_bicolouring from Library.Steps.F53r

section P1
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "dim" => Module.finrank ℝ

theorem flat_bot : P2T1.IsFlat cs ⊥ := by
  obtain ⟨χ⟩ := HXP53AAux.exists_bicolouring cs
  exact HXP2T1AAux.HXP2T1Aux.isFlat_bot cs χ

theorem exists_cut {Y : Submodule ℝ (B →₀ ℝ)} (hY : dim Y ≠ 0) : ∃ s, cs.IsReflection s ∧ ¬ Y ≤ PRINTBR.fixSp cs s := by
  obtain ⟨A, hA, h⟩ := flat_bot cs
  by_contra! hc
  have : Y ≤ ⊥ := by rw [h]; exact le_iInf₂ fun t ht => hc t (hA t ht)
  exact hY (by rw [le_bot_iff.1 this, finrank_bot])

theorem fix_dim {s : W} (hs : cs.IsReflection s) : 1 + dim (PRINTBR.fixSp cs s) = Fintype.card B := by
  have h : F48.reflLength cs s + dim (PRINTBR.fixSp cs s) = Fintype.card B := F9.carter_reflLength_add_finrank_ker cs s
  rwa [F48.RlApi.reflLength_of_isReflection cs hs] at h

theorem cut_dim {X : Submodule ℝ (B →₀ ℝ)} {s : W} (hs : cs.IsReflection s) (h : ¬ X ≤ PRINTBR.fixSp cs s) :
    dim ↥(X ⊓ PRINTBR.fixSp cs s) + 1 = dim X := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X (PRINTBR.fixSp cs s)
  have h2 := fix_dim cs hs
  have h3 : dim ↥(X ⊓ PRINTBR.fixSp cs s) < dim X := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 h)
  have h4 : dim ↥(X ⊔ PRINTBR.fixSp cs s) ≤ Fintype.card B := by
    rw [← Module.finrank_finsupp_self (R := ℝ) (ι := B)]; exact Submodule.finrank_le _
  omega

theorem cut_flat {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) {s : W} (hs : cs.IsReflection s) : P2T1.IsFlat cs (X ⊓ PRINTBR.fixSp cs s) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hX
  refine ⟨insert s A, fun t ht => ?_, ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | h
    · exact hs
    · exact hA t h
  · rw [Finset.iInf_insert, inf_comm]

/-- The flats of `X` of dimension one less than `X` are the hyperplanes of `A^X`. -/
theorem cut_iff {X L : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) :
    (∃ s, cs.IsReflection s ∧ ¬ X ≤ PRINTBR.fixSp cs s ∧ L = X ⊓ PRINTBR.fixSp cs s) ↔ (P2T1.IsFlat cs L ∧ L ≤ X) ∧ dim L + 1 = dim X := by
  constructor
  · rintro ⟨s, h1, h2, rfl⟩
    exact ⟨⟨cut_flat cs hX h1, inf_le_left⟩, cut_dim cs h1 h2⟩
  · rintro ⟨⟨⟨A, hA, hL⟩, hle⟩, hd⟩
    have : ∃ s ∈ A, ¬ X ≤ PRINTBR.fixSp cs s := by
      by_contra! hc
      have : X ≤ L := by rw [hL]; exact le_iInf₂ hc
      rw [le_antisymm this hle] at hd; omega
    obtain ⟨s, hs, h⟩ := this
    refine ⟨s, hA s hs, h, Submodule.eq_of_le_of_finrank_eq (le_inf hle (by rw [hL]; exact iInf₂_le s hs)) ?_⟩
    have := cut_dim cs (hA s hs) h
    omega

theorem chi_low {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ) {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) :
    (dim X = 0 → ∀ t, P2T1.chiX cs μ X t = 1) ∧ (dim X = 1 → ∀ t, P2T1.chiX cs μ X t = t - 1) ∧
      (dim X = 2 → ∃ N : ℕ, N = {L | ∃ s, cs.IsReflection s ∧ ¬ X ≤ PRINTBR.fixSp cs s ∧ L = X ⊓ PRINTBR.fixSp cs s}.ncard ∧ 2 ≤ N ∧
        ∀ t, P2T1.chiX cs μ X t = t ^ 2 - N * t + N - 1 ∧ P2T1.chiX cs μ X t = (t - 1) * (t - (N - 1))) := by
  classical
  have hfin : {Y : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs Y}.Finite := HXP1FLMAux.flats_finite cs
  let F : Finset (Submodule ℝ (B →₀ ℝ)) := hfin.toFinset.filter fun Y => Y ≤ X
  have hF : ∀ Y, Y ∈ F ↔ P2T1.IsFlat cs Y ∧ Y ≤ X := fun Y => by simp [F]
  have hsum : ∀ (f : Submodule ℝ (B →₀ ℝ) → ℤ) (p : Submodule ℝ (B →₀ ℝ) → Prop), (∀ Y, p Y → P2T1.IsFlat cs Y ∧ Y ≤ X) →
      (∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : p Y), f Y) = ∑ Y ∈ F.filter p, f Y := by
    intro f p hp
    refine (finsum_mem_eq_finite_toFinset_sum f (s := {Y | p Y}) (hfin.subset fun Y hY => (hp Y hY).1)).trans ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Y
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, hF]
    exact ⟨fun h => ⟨hp Y h, h⟩, fun h => h.2⟩
  have hchi : ∀ t, P2T1.chiX cs μ X t = ∑ Y ∈ F, μ X Y * t ^ dim Y := by
    intro t
    unfold P2T1.chiX
    rw [hsum _ _ fun Y h => h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Y; simp [hF]
  have hXF : X ∈ F := (hF X).2 ⟨hX, le_rfl⟩
  have hbF : (⊥ : Submodule ℝ (B →₀ ℝ)) ∈ F := (hF _).2 ⟨flat_bot cs, bot_le⟩
  have hmob : ∀ Y ∈ F, Y ≠ X → ∑ Z ∈ F.filter fun Z => Y ≤ Z, μ X Z = 0 := by
    intro Y hY hne
    rw [← hμ.2 X Y hX ((hF Y).1 hY).1 ((hF Y).1 hY).2 hne, hsum _ _ fun Z h => ⟨h.1, h.2.2⟩]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Z
    simp only [Finset.mem_filter, hF]; tauto
  have hdim0 : ∀ Y ∈ F, dim Y = 0 → Y = ⊥ := fun Y _ h => Submodule.finrank_eq_zero.1 h
  have hdimX : ∀ Y ∈ F, dim Y = dim X → Y = X := fun Y hY h => Submodule.eq_of_le_of_finrank_eq ((hF Y).1 hY).2 h
  have hdle : ∀ Y ∈ F, dim Y ≤ dim X := fun Y hY => Submodule.finrank_mono ((hF Y).1 hY).2
  refine ⟨fun h0 t => ?_, fun h1 t => ?_, fun h2 => ?_⟩
  · have hFe : F = {X} := by
      ext Y; rw [Finset.mem_singleton]
      exact ⟨fun h => hdimX Y h (by have := hdle Y h; omega), fun h => h ▸ hXF⟩
    rw [hchi, hFe, Finset.sum_singleton, hμ.1 X hX, h0]; simp
  · have hne : (⊥ : Submodule ℝ (B →₀ ℝ)) ≠ X := by rintro h; rw [← h, finrank_bot] at h1; omega
    have hFe : F = {⊥, X} := by
      ext Y; rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have := hdle Y h
        rcases (by omega : dim Y = 0 ∨ dim Y = dim X) with h' | h'
        · exact Or.inl (hdim0 Y h h')
        · exact Or.inr (hdimX Y h h')
      · rintro (rfl | rfl); exacts [hbF, hXF]
    have hm := hmob ⊥ hbF hne
    rw [Finset.filter_true_of_mem fun Z _ => bot_le, hFe, Finset.sum_pair hne, hμ.1 X hX] at hm
    rw [hchi, hFe, Finset.sum_pair hne, hμ.1 X hX, h1, finrank_bot]
    have : μ X ⊥ = -1 := by omega
    rw [this]; ring
  · have hne : (⊥ : Submodule ℝ (B →₀ ℝ)) ≠ X := by rintro h; rw [← h, finrank_bot] at h2; omega
    let L : Finset (Submodule ℝ (B →₀ ℝ)) := F.filter fun Y => dim Y = 1
    have hbL : (⊥ : Submodule ℝ (B →₀ ℝ)) ∉ insert X L := by
      rw [Finset.mem_insert, not_or]
      refine ⟨hne, fun h => ?_⟩
      have := (Finset.mem_filter.1 h).2
      rw [finrank_bot] at this; omega
    have hXL : X ∉ L := fun h => by have := (Finset.mem_filter.1 h).2; omega
    have hFe : F = insert ⊥ (insert X L) := by
      ext Y; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_filter (s := F)]
      constructor
      · intro h
        have := hdle Y h
        rcases (by omega : dim Y = 0 ∨ dim Y = dim X ∨ dim Y = 1) with h' | h' | h'
        · exact Or.inl (hdim0 Y h h')
        · exact Or.inr (Or.inl (hdimX Y h h'))
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rintro (rfl | rfl | h); exacts [hbF, hXF, h.1]
    have hμL : ∀ Y ∈ L, μ X Y = -1 := by
      intro Y hY
      obtain ⟨hYF, hY1⟩ := Finset.mem_filter.1 hY
      have hYX : Y ≠ X := by rintro rfl; omega
      have hm := hmob Y hYF hYX
      have : (F.filter fun Z => Y ≤ Z) = {Y, X} := by
        ext Z; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hZ, hle⟩
          have h1 := hdle Z hZ
          have h3 := Submodule.finrank_mono hle
          rcases (by omega : dim Z = 1 ∨ dim Z = dim X) with h' | h'
          · exact Or.inl (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
          · exact Or.inr (hdimX Z hZ h')
        · rintro (rfl | rfl)
          · exact ⟨hYF, le_rfl⟩
          · exact ⟨hXF, ((hF Y).1 hYF).2⟩
      rw [this, Finset.sum_pair hYX, hμ.1 X hX] at hm
      omega
    have hNL : {A | ∃ s, cs.IsReflection s ∧ ¬ X ≤ PRINTBR.fixSp cs s ∧ A = X ⊓ PRINTBR.fixSp cs s}.ncard = L.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext A
      rw [Set.mem_ofPred_eq, cut_iff cs hX, Finset.mem_coe, Finset.mem_filter, hF, h2]
      exact and_congr_right fun _ => ⟨fun h => by omega, fun h => by omega⟩
    have hL2 : 2 ≤ L.card := by
      obtain ⟨s, hs, h⟩ := exists_cut cs (Y := X) (by omega)
      have e1 := cut_dim cs hs h
      obtain ⟨t, ht, h'⟩ := exists_cut cs (Y := X ⊓ PRINTBR.fixSp cs s) (by omega)
      have h'' : ¬ X ≤ PRINTBR.fixSp cs t := fun hc => h' (inf_le_left.trans hc)
      have e2 := cut_dim cs ht h''
      have m1 : X ⊓ PRINTBR.fixSp cs s ∈ L := Finset.mem_filter.2 ⟨(hF _).2 ⟨cut_flat cs hX hs, inf_le_left⟩, by omega⟩
      have m2 : X ⊓ PRINTBR.fixSp cs t ∈ L := Finset.mem_filter.2 ⟨(hF _).2 ⟨cut_flat cs hX ht, inf_le_left⟩, by omega⟩
      exact Finset.one_lt_card.2 ⟨_, m1, _, m2, fun e => h' (e ▸ inf_le_right)⟩
    have hm := hmob ⊥ hbF hne
    rw [Finset.filter_true_of_mem fun Z _ => bot_le, hFe, Finset.sum_insert hbL, Finset.sum_insert hXL, hμ.1 X hX, Finset.sum_congr rfl hμL,
      Finset.sum_const, nsmul_eq_mul] at hm
    have hval : ∀ t, P2T1.chiX cs μ X t = t ^ 2 - L.card * t + L.card - 1 := by
      intro t
      rw [hchi, hFe, Finset.sum_insert hbL, Finset.sum_insert hXL, hμ.1 X hX, h2, finrank_bot,
        Finset.sum_congr rfl (fun Y hY => by rw [hμL Y hY, (Finset.mem_filter.1 hY).2] : ∀ Y ∈ L, μ X Y * t ^ dim Y = -1 * t ^ 1), Finset.sum_const, nsmul_eq_mul]
      linear_combination hm
    refine ⟨L.card, hNL.symm, hL2, fun t => ⟨hval t, ?_⟩⟩
    rw [hval]; ring

end P1

section P3
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "G" => CoxeterMatrix.geometricForm M
local notation "α" => simpleRoot

def tb (i j : ℕ) : ℕ := if i = j then 1 else if i + 1 = j ∨ j + 1 = i then (if i = 0 ∨ j = 0 then 4 else 3) else 2

/-- The vector with the coefficients `1, √2, …, √2`. -/
noncomputable def xv (p : ℕ → B) : ℕ → B →₀ ℝ
  | 0 => simpleRoot (p 0)
  | j + 1 => xv p j + √2 • simpleRoot (p (j + 1))

theorem s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem gg (i j : B) : G (α i) (α j) = -Real.cos (Real.pi / M i j) := F16.Glue.geometricForm_simpleRoot_simpleRoot i j

theorem g1 (i : B) : G (α i) (α i) = 1 := F16.Glue.geometricForm_simpleRoot_self i

include cs in
theorem mne (i j : B) : M i j ≠ 0 := by
  intro h
  have hp := orderOf_pos (cs.simple i * cs.simple j)
  rw [F16.Glue.orderOf_simple_mul_simple, h] at hp
  exact lt_irrefl _ hp

theorem cos_ge {k l : ℕ} (hk : 1 ≤ k) (h : k ≤ l) : Real.cos (Real.pi / k) ≤ Real.cos (Real.pi / l) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (k : ℝ) ≤ l := by exact_mod_cast h
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · exact div_le_self Real.pi_pos.le hk'
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hl'

include cs in
theorem g_le {i j : B} (h : i ≠ j) : G (α i) (α j) ≤ 0 := by
  rw [gg]
  have h1 := mne cs i j
  have h2 := M.off_diagonal i j h
  have := cos_ge (k := 2) (l := M i j) (by norm_num) (by omega)
  rw [show Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 by norm_num, Real.cos_pi_div_two] at this
  linarith

include cs in
theorem g_le3 {i j : B} (h : i ≠ j) (h2 : M i j ≠ 2) : G (α i) (α j) ≤ -(1 / 2) := by
  rw [gg]
  have h1 := mne cs i j
  have h3 := M.off_diagonal i j h
  have := cos_ge (k := 3) (l := M i j) (by norm_num) (by omega)
  rw [show Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 by norm_num, Real.cos_pi_div_three] at this
  linarith

theorem g_le4 {i j : B} (h : 4 ≤ M i j) : G (α i) (α j) ≤ -(√2 / 2) := by
  rw [gg]
  have := cos_ge (k := 4) (l := M i j) (by norm_num) h
  rw [show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by norm_num, Real.cos_pi_div_four] at this
  linarith

theorem xv_next {p : ℕ → B} {K : ℕ} (hT : ∀ i < K, ∀ j < K, M (p i) (p j) = tb i j) : ∀ j i, j < i → i < K →
    G (xv p j) (α (p i)) = if i = j + 1 then -(√2 / 2) else 0 := by
  intro j
  induction j with
  | zero =>
    intro i h0 hi
    rw [xv, gg, hT 0 (by omega) i hi]
    unfold tb
    rw [ite_eq_right (by omega : ¬ (0 = i))]
    by_cases h1 : i = 0 + 1
    · rw [ite_eq_left (by omega : 0 + 1 = i ∨ i + 1 = 0), ite_eq_left (Or.inl rfl), ite_eq_left h1]
      rw [show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by norm_num, Real.cos_pi_div_four]
    · rw [ite_eq_right (by omega : ¬ (0 + 1 = i ∨ i + 1 = 0)), ite_eq_right h1]
      rw [show Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 by norm_num, Real.cos_pi_div_two, neg_zero]
  | succ j ih =>
    intro i h0 hi
    rw [xv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ih i (by omega) hi, ite_eq_right (by omega), zero_add, gg,
      hT (j + 1) (by omega) i hi]
    unfold tb
    rw [ite_eq_right (by omega : ¬ (j + 1 = i))]
    by_cases h1 : i = j + 1 + 1
    · rw [ite_eq_left (by omega : j + 1 + 1 = i ∨ i + 1 = j + 1), ite_eq_right (by omega), ite_eq_left h1]
      rw [show Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 by norm_num, Real.cos_pi_div_three]; ring
    · rw [ite_eq_right (by omega : ¬ (j + 1 + 1 = i ∨ i + 1 = j + 1)), ite_eq_right h1]
      rw [show Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 by norm_num, Real.cos_pi_div_two, neg_zero, mul_zero]

theorem xv_norm {p : ℕ → B} {K : ℕ} (hT : ∀ i < K, ∀ j < K, M (p i) (p j) = tb i j) : ∀ j < K, G (xv p j) (xv p j) = 1 := by
  intro j
  induction j with
  | zero => intro _; exact g1 _
  | succ j ih =>
    intro h
    have h1 := xv_next hT j (j + 1) (by omega) h
    rw [ite_eq_left rfl] at h1
    have h2 : G (α (p (j + 1))) (xv p j) = -(√2 / 2) := by rw [F16.Glue.geometricForm_comm]; exact h1
    simp only [xv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ih (by omega), h1, h2, g1]
    linear_combination (0 : ℝ) * s2 + (1 - 1 / 2 - 1 / 2 : ℝ) * s2

include cs in
theorem xv_le0 {p : ℕ → B} {w : B} : ∀ j, (∀ i ≤ j, p i ≠ w) → G (xv p j) (α w) ≤ 0 := by
  intro j
  induction j with
  | zero => intro h; exact g_le cs (h 0 le_rfl)
  | succ j ih =>
    intro h
    rw [xv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2) (g_le cs (h (j + 1) le_rfl))
    linarith

theorem xv_coef {p : ℕ → B} {w : B} : ∀ j, (∀ i ≤ j, p i ≠ w) → xv p j w = 0 := by
  intro j
  induction j with
  | zero => intro h; simp [xv, simpleRoot, h 0 le_rfl]
  | succ j ih =>
    intro h
    rw [xv, Finsupp.add_apply, ih fun i hi => h i (by omega)]
    simp [simpleRoot, h (j + 1) le_rfl]

include cs in
theorem xv_adj {p : ℕ → B} {w : B} {j : ℕ} (hj : 1 ≤ j) (h : ∀ i ≤ j, p i ≠ w) (h2 : M (p j) w ≠ 2) : G (xv p j) (α w) ≤ -(√2 / 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [xv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h1 := xv_le0 cs j fun i hi => h i (by omega)
  have h3 := mul_le_mul_of_nonneg_left (g_le3 cs (h (j + 1) le_rfl) h2) (Real.sqrt_nonneg 2)
  linarith

include cs in
/-- Two further neighbours of the vector do not occur. -/
theorem hub {y : B →₀ ℝ} {u w : B} (hn : G y y = 1) (hu : G y (α u) ≤ -(√2 / 2)) (hw : G y (α w) ≤ -(√2 / 2)) (huw : u ≠ w) (hyu : y u = 0) : False := by
  have hs := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  have hz : y + (√2 / 2) • (α u + α w) ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h u
    simp [simpleRoot, hyu, huw.symm] at this
  have hp := F16.Glue.geometricForm_pos cs _ hz
  have h1 : G (α u) y = G y (α u) := F16.Glue.geometricForm_comm _ _
  have h2 : G (α w) y = G y (α w) := F16.Glue.geometricForm_comm _ _
  have h3 : G (α w) (α u) = G (α u) (α w) := F16.Glue.geometricForm_comm _ _
  have h4 := g_le cs huw
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hn, h1, h2, h3, g1] at hp
  have h5 := s2
  nlinarith

include cs in
theorem heavy_out {y : B →₀ ℝ} {w : B} (hn : G y y = 1) (hw : G y (α w) ≤ -1) (hyw : y w = 0) : False := by
  have hz : y + α w ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h w
    simp [simpleRoot, hyw] at this
  have hp := F16.Glue.geometricForm_pos cs _ hz
  have h1 : G (α w) y = G y (α w) := F16.Glue.geometricForm_comm _ _
  simp only [map_add, LinearMap.add_apply, hn, h1, g1] at hp
  linarith

include cs in
theorem path_ext (hirr : IsIrreducible M) {p : ℕ → B} (hleaf : ∀ w, w ≠ p 0 → M (p 0) w ≠ 2 → w = p 1) {K : ℕ} (hK : 2 ≤ K) (hlt : K < Fintype.card B)
    (hT : ∀ i < K, ∀ j < K, M (p i) (p j) = tb i j) :
    ∃ p' : ℕ → B, p' 0 = p 0 ∧ p' 1 = p 1 ∧ ∀ i < K + 1, ∀ j < K + 1, M (p' i) (p' j) = tb i j := by
  classical
  let S : Finset B := (Finset.range K).image p
  have hS : S.card < (Finset.univ : Finset B).card := by
    have h1 : S.card ≤ (Finset.range K).card := Finset.card_image_le
    rw [Finset.card_range] at h1
    rw [Finset.card_univ]; omega
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  have hx : p 0 ∈ S := Finset.mem_image_of_mem p (Finset.mem_range.2 (by omega))
  obtain ⟨q⟩ := hirr.2.preconnected (p 0) y
  obtain ⟨d, -, hi, hj⟩ := q.exists_boundary_dart (S : Set B) hx hy
  obtain ⟨j, hj', hjd⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
  rw [Finset.mem_range] at hj'
  set w := d.snd with hw
  have hwS : ∀ i < K, p i ≠ w := fun i hi e => hj (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e⟩))
  have hadj : M (p j) w ≠ 2 := by
    have := d.adj
    rw [← hjd] at this
    replace this := (SimpleGraph.fromRel_adj _ _ _).1 this
    rcases this.2 with h | h
    · exact h
    · rw [M.symmetric]; exact h
  -- only the last node of the path has a neighbour outside
  have honly : ∀ i < K, M (p i) w ≠ 2 → i + 1 = K := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact absurd (hleaf w (hwS 0 (by omega)).symm h).symm (hwS 1 (by omega))
    by_contra hne
    have hi1 : i + 1 < K := by omega
    have hu : ∀ l ≤ i, p l ≠ p (i + 1) := by
      intro l hl e
      have := hT l (by omega) (i + 1) hi1
      rw [e, M.diagonal] at this
      unfold tb at this
      rw [ite_eq_right (by omega)] at this
      split_ifs at this <;> omega
    exact hub cs (xv_norm hT i hi) (by rw [xv_next hT i (i + 1) (by omega) hi1, ite_eq_left rfl]) (xv_adj cs h0 (fun l hl => hwS l (by omega)) h)
      (hwS (i + 1) hi1) (xv_coef i hu)
  have hjK : j + 1 = K := honly j hj' hadj
  have h3 : M (p j) w = 3 := by
    have a1 := mne cs (p j) w
    have a2 := M.off_diagonal _ _ (hwS j hj')
    by_contra hne
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
    refine heavy_out cs (xv_norm hT (j + 1) hj') (w := w) ?_ (xv_coef _ fun l hl => hwS l (by omega))
    rw [xv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have b1 := xv_le0 cs (w := w) j fun i hi => hwS i (by omega)
    have b2 := mul_le_mul_of_nonneg_left (g_le4 (M := M) (i := p (j + 1)) (j := w) (by omega)) (Real.sqrt_nonneg 2)
    have b3 := s2
    nlinarith
  have hrow : ∀ i < K, M (p i) w = tb i K := by
    intro i hi
    by_cases h : i + 1 = K
    · obtain rfl : i = j := by omega
      rw [h3]; unfold tb
      rw [ite_eq_right (by omega), ite_eq_left (Or.inl h), ite_eq_right (by omega)]
    · unfold tb
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_contra hne
      exact h (honly i hi hne)
  have tbs : ∀ i j, tb i j = tb j i := by
    intro i j; unfold tb
    simp only [eq_comm (a := i) (b := j), or_comm (a := i + 1 = j), or_comm (a := i = 0)]
  refine ⟨fun i => if i = K then w else p i, by simp [show (0 : ℕ) ≠ K by omega], by simp [show (1 : ℕ) ≠ K by omega], fun i hi l hl => ?_⟩
  by_cases h1 : i = K <;> by_cases h2 : l = K
  · simp only [h1, h2, ite_true, M.diagonal]; simp [tb]
  · simp only [h1, h2, ite_true, ite_false]
    rw [M.symmetric, hrow l (by omega), tbs]
  · simp only [h1, h2, ite_true, ite_false]
    exact hrow i (by omega)
  · simp only [h1, h2, ite_false]
    exact hT i (by omega) l (by omega)

include cs in
theorem path_all (hirr : IsIrreducible M) (h5 : 5 ≤ Fintype.card B) {u v : B} (h4 : M u v = 4) (hleaf : ∀ w, w ≠ u → M u w ≠ 2 → w = v) :
    ∃ p : Fin (Fintype.card B) ≃ B, ∀ i j : Fin (Fintype.card B), M (p i) (p j) = tb i j := by
  classical
  have main : ∀ K, 2 ≤ K → K ≤ Fintype.card B → ∃ p : ℕ → B, p 0 = u ∧ p 1 = v ∧ ∀ i < K, ∀ j < K, M (p i) (p j) = tb i j := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      intro _
      refine ⟨fun i => if i = 0 then u else v, rfl, rfl, fun i hi j hj => ?_⟩
      have hv : M v u = 4 := by rw [M.symmetric]; exact h4
      interval_cases i <;> interval_cases j <;> simp [tb, h4, hv]
    | succ K hK ih =>
      intro hle
      obtain ⟨p, h0, h1, hT⟩ := ih (by omega)
      obtain ⟨p', h0', h1', hT'⟩ := path_ext cs hirr (p := p) (by rw [h0, h1]; exact hleaf) hK (by omega) hT
      exact ⟨p', h0'.trans h0, h1'.trans h1, hT'⟩
  obtain ⟨p, -, -, hT⟩ := main (Fintype.card B) (by omega) le_rfl
  have hinj : Function.Injective fun i : Fin (Fintype.card B) => p i := by
    intro i j h
    have h : p i = p j := h
    have := hT i i.2 j j.2
    rw [h, M.diagonal] at this
    unfold tb at this
    by_contra hne
    rw [ite_eq_right fun e => hne (Fin.ext e)] at this
    split_ifs at this <;> omega
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩), fun i j => hT i i.2 j j.2⟩

end P3

theorem appC : REM1.APPFACTS := by
  classical
  refine ⟨fun B W _ _ M _ _ _ cs μ hμ X hX => chi_low cs hμ hX, fun B W _ _ M _ _ _ cs hirr μ hμ X hX t ht => ?_, fun B W _ _ M _ _ cs hirr h5 => ?_⟩
  · obtain ⟨e, he⟩ := L93PROD.fact53 B W M cs hirr μ hμ X hX
    have h1 : (-1 : ℤ) ^ Module.finrank ℝ X = ∏ _i : Fin (Module.finrank ℝ X), (-1 : ℤ) := by simp
    rw [he, h1, ← Finset.prod_mul_distrib]
    exact Finset.prod_pos fun i _ => by have := (e i).cast_nonneg (α := ℤ); linarith
  have h4 := P53D.labels_le_four cs hirr h5
  by_cases h : ∃ u v, M u v = 4
  · right
    obtain ⟨u, v, h⟩ := h
    have _ : Fintype W := Fintype.ofFinite W
    have key : ∃ u v, M u v = 4 ∧ ∀ w, w ≠ u → M u w ≠ 2 → w = v := by
      have hconn : ∀ S : Finset B, S.Nonempty → S ≠ Finset.univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, L93Glue.Adj M i j := by
        intro S ⟨x, hx⟩ hS
        obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by by_contra! hc; exact hS (Finset.eq_univ_iff_forall.2 hc)
        obtain ⟨q⟩ := hirr.2.preconnected x y
        obtain ⟨d, -, hi, hj⟩ := q.exists_boundary_dart (S : Set B) hx hy
        refine ⟨d.snd, hj, d.fst, hi, d.adj.ne', ?_⟩
        have := d.adj
        replace this := (SimpleGraph.fromRel_adj _ _ _).1 this
        rcases this.2 with h | h
        · rw [M.symmetric]; exact h
        · exact h
      rcases L93Glue.leaf_end cs hconn h5 h with hl | hl
      · exact ⟨u, v, h, fun w hw h2 => hl w ⟨hw.symm, h2⟩⟩
      · exact ⟨v, u, by rw [M.symmetric]; exact h, fun w hw h2 => hl w ⟨hw.symm, h2⟩⟩
    obtain ⟨u, v, h, hl⟩ := key
    obtain ⟨p, hp⟩ := path_all cs hirr h5 h hl
    refine ⟨p, fun i j => ?_⟩
    rw [hp i j]
    unfold tb
    simp only [Fin.ext_iff]
  · left
    intro i j
    have := h4 i j
    have : M i j ≠ 4 := fun e => h ⟨i, j, e⟩
    omega

end HXREM1Aux

end PartL

section PartM

open F1 F16 FUSS P1OF

namespace REM1

/-- The figure of the positive part in type `A₂`, `m = 1`: the sheet (as an index of `wd6`) and the second label of the edges `1, …, 12`. -/
def z12 : Fin 12 → Fin 6 := ![0, 0, 2, 2, 1, 1, 4, 4, 3, 3, 5, 5]
def x12 : Fin 12 → Bool := ![true, false, true, false, true, false, true, false, true, false, true, false]

/-- The twelve numbered edges of the positive part in the figure of the plane: the edge `k` joins the vertex of `θ` and the vertex of `α₂` or `α₁` in the
sheet of `u = w (z12 k)`; the point of the label `v` in this sheet is `u y(v)`, `y(v) = -λ(t_K v)`. -/
def FIGPOS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a b : B), IsA2 χ a b →
      let w := wd6 cs a b
      let y : (B →₀ ℝ) → (B →₀ ℝ) := fun v => -P1APPA.lamb χ (P1APPA.tK χ v)
      let q : W → (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) := fun u v => (v, CoxeterSystem.geometricRepresentation cs u (y v))
      let E : Fin 12 → Finset ((B →₀ ℝ) × (B →₀ ℝ)) := fun k =>
        {q (w (z12 k)) (simpleRoot a + simpleRoot b), q (w (z12 k)) (if x12 k then simpleRoot b else simpleRoot a)}
      (∀ v ∈ positiveRoots cs, P1APPA.lamb χ v = CoxeterSystem.geometricRepresentation cs (χ.prod true) (y v)) ∧
      Function.Injective E ∧
      (∀ s, (∃ k, s = E k) ↔ ∃ C u, P1APPA.IsClu χ C ∧ (∀ v ∈ C, v ∈ positiveRoots cs) ∧ s = C.image (q u)) ∧
      (Finset.univ.biUnion E).card = 9 ∧
      (∀ k, cs.length (w (z12 k)) = (![0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3] : Fin 12 → ℕ) k) ∧
      ∀ k, (∀ v ∈ E k, ∃ j < k, v ∈ E j) ↔ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 11

end REM1

namespace HXREM1Tab

open private HXP1EX22Aux.OrderedNodes HXP1EX22Aux.OrderedNodes.mk HXP1EX22Aux.OrderedNodes.a HXP1EX22Aux.OrderedNodes.b HXP1EX22Aux.OrderedNodes.ne
  HXP1EX22Aux.OrderedNodes.cover HXP1EX22Aux.OrderedNodes.black HXP1EX22Aux.OrderedNodes.white HXP1EX22Aux.OrderedNodes.three HXP1EX22Aux.colour_prods HXP1EX22Aux.order_three HXP1EX22Aux.plane HXP1EX22Aux.plane_a
  HXP1EX22Aux.plane_b HXP1EX22Aux.expand HXP1EX22Aux.point HXP1EX22Aux.point_inj HXP1EX22Aux.point_a HXP1EX22Aux.point_b
  HXP1EX22Aux.point_neg HXP1EX22Aux.reflectBlack HXP1EX22Aux.reflectWhite HXP1EX22Aux.reflect_a HXP1EX22Aux.reflect_b
  HXP1EX22Aux.action HXP1EX22Aux.sixWords HXP1EX22Aux.word_action HXP1EX22Aux.all_actions HXP1EX22Aux.positives
  HXP1EX22Aux.point_pos HXP1EX22Aux.rootCode HXP1EX22Aux.colourCode HXP1EX22Aux.label HXP1EX22Aux.label_inj HXP1EX22Aux.labEmb
  HXP1EX22Aux.neg_a HXP1EX22Aux.neg_b HXP1EX22Aux.labels_eq HXP1EX22Aux.position HXP1EX22Aux.edges HXP1EX22Aux.cluster_codes
  HXP1EX22Aux.ordered_codes HXP1EX22Aux.lex_codes HXP1EX22Aux.restriction_eq HXP1EX22Aux.weightCode HXP1EX22Aux.scaled
  HXP1EX22Aux.lam_coords HXP1EX22Aux.edgeAt HXP1EX22Aux.edgeEmb HXP1EX22Aux.edges_listed HXP1EX22Aux.order_edges
  HXP1EX22Aux.earlier HXP1EX22Aux.earlier_eq HXP1EX22Aux.turn_point HXP1EX22Aux.rootTurn HXP1EX22Aux.initial_test HXP1EX22Aux.exists_node HXP1EX22Aux.scaled_inj
  HXP1EX22Aux.at_black HXP1EX22Aux.at_white HXP1EX22Aux.slice_values from Library.Steps.P1ex22

open REM1

set_option linter.unusedSectionVars false

local notation "σ" => CoxeterSystem.geometricRepresentation
local notation "ND" => HXP1EX22Aux.OrderedNodes
local notation "nA" => HXP1EX22Aux.OrderedNodes.a
local notation "nB" => HXP1EX22Aux.OrderedNodes.b
local notation "pt" => HXP1EX22Aux.point
local notation "Pos" => HXP1EX22Aux.positives
local notation "wt" => HXP1EX22Aux.weightCode
local notation "act" => HXP1EX22Aux.action
local notation "scl" => HXP1EX22Aux.scaled

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- The points of the figure in codes: the label and the vector. -/
def qc (z : Fin 6) (k : Fin 5) : (ℤ × ℤ) × (ℤ × ℤ) := (r5c k, act z (-wt (r5c (tk5 k))))

noncomputable def qe (F : ND χ) : ((ℤ × ℤ) × (ℤ × ℤ)) ↪ (B →₀ ℝ) × (B →₀ ℝ) :=
  ⟨fun c => (pt F c.1, scl F c.2), fun c d h => by
    injection h with h1 h2
    exact Prod.ext (HXP1EX22Aux.point_inj F h1) (HXP1EX22Aux.scaled_inj F h2)⟩

def Ec (k : Fin 12) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := {qc (z12 k) 2, qc (z12 k) (if x12 k then 3 else 1)}

theorem figC : REM1.FIGPOS := by
  classical
  intro B W _ _ M _ _ cs χ a b hA w y q E
  let F : ND χ := HXP1EX22Aux.OrderedNodes.mk a b hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2
  have e1 : simpleRoot a = pt F (r5c 1) := rt5_eq F 1
  have e2 : simpleRoot a + simpleRoot b = pt F (r5c 2) := rt5_eq F 2
  have e3 : simpleRoot b = pt F (r5c 3) := rt5_eq F 3
  have hy : ∀ k, y (pt F (r5c k)) = scl F (-wt (r5c (tk5 k))) := fun k => by
    change -P1APPA.lamb χ (P1APPA.tK χ _) = _
    rw [tK5, lam5, scl_neg]
  have hq : ∀ z k, q (w z) (pt F (r5c k)) = qe F (qc z k) := fun z k => by
    change (_, σ cs (wd6 cs (nA F) (nB F) z) (y _)) = _
    rw [hy, act_scl]; rfl
  have hE : ∀ k, E k = (Ec k).map (qe F) := by
    intro k
    unfold Ec
    rw [Finset.map_insert, Finset.map_singleton, ← hq, ← hq]
    change ({q (w (z12 k)) (simpleRoot a + simpleRoot b), q (w (z12 k)) (if x12 k then simpleRoot b else simpleRoot a)} : Finset _) = _
    rw [e2]
    congr 2
    split_ifs
    · rw [e3]
    · rw [e1]
  have hpos : ∀ v, v ∈ positiveRoots cs ↔ v = pt F (r5c 1) ∨ v = pt F (r5c 2) ∨ v = pt F (r5c 3) := by
    intro v
    constructor
    · intro hv
      have := (HXP1T51BAux.Half.label_iff (cs := cs) 1 v 1).2 ⟨le_rfl, le_rfl, Or.inl hv⟩
      rw [labels1 F] at this
      obtain ⟨k, _, hk⟩ := Finset.mem_map.1 this
      have hk : pt F (r5c k) = v := congrArg Prod.fst hk
      subst hk
      have := (by decide : ∀ k : Fin 5, r5c k ∈ Pos → k = 1 ∨ k = 2 ∨ k = 3) k ((HXP1EX22Aux.point_pos F _).1 hv)
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> rw [HXP1EX22Aux.point_pos] <;> decide
  refine ⟨?_, ?_, fun s => ?_, ?_, ?_, fun k => ?_⟩
  · intro v hv
    have key : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → P1APPA.lamb χ (pt F (r5c k)) = σ cs (χ.prod true) (y (pt F (r5c k))) := by
      intro k hk
      rw [lam5, hy, (HXP1EX22Aux.colour_prods F).1]
      refine Eq.trans ?_ (act_scl F 1 _).symm
      exact congrArg (scl F) ((by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → wt (r5c k) = act 1 (-wt (r5c (tk5 k)))) k hk)
    rcases (hpos v).1 hv with rfl | rfl | rfl
    · exact key 1 (by decide)
    · exact key 2 (by decide)
    · exact key 3 (by decide)
  · intro i j h
    rw [hE, hE, (Finset.map_injective (qe F)).eq_iff] at h
    exact (by decide +kernel : ∀ i j, Ec i = Ec j → i = j) i j h
  · constructor
    · rintro ⟨k, rfl⟩
      refine ⟨{simpleRoot a + simpleRoot b, if x12 k then simpleRoot b else simpleRoot a}, w (z12 k), ?_, ?_, ?_⟩
      · refine (clu5 F _).2 ⟨{2, if x12 k then 3 else 1}, (by decide : ∀ k, ({2, if x12 k then 3 else 1} : Finset (Fin 5)) ∈ ed5) k, ?_⟩
        rw [Finset.map_insert, Finset.map_singleton]
        change ({pt F (r5c 2), pt F (r5c (if x12 k then 3 else 1))} : Finset _) = _
        rw [e2]; congr 2
        split_ifs
        · exact e3.symm
        · exact e1.symm
      · intro v hv
        rw [hpos, ← e1, ← e2, ← e3]
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · split_ifs
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
      · rw [Finset.image_insert, Finset.image_singleton]
    · rintro ⟨C, u, hC, hp, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (clu5 F C).1 hC
      obtain ⟨z, rfl⟩ := (wd_bij F).2 u
      have hs' : ∀ k ∈ s, r5c k ∈ Pos := fun k hk => (HXP1EX22Aux.point_pos F _).1 (hp _ (Finset.mem_map_of_mem (em5 F) hk))
      obtain ⟨k, hk⟩ := (by decide +kernel : ∀ z : Fin 6, ∀ s ∈ ed5, (∀ k ∈ s, r5c k ∈ Pos) → ∃ k, s.image (qc z) = Ec k) z s hs hs'
      refine ⟨k, ?_⟩
      rw [hE, ← hk]
      ext v
      simp only [Finset.mem_image, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨_, ⟨l, hl, rfl⟩, (hq z l).symm⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨_, ⟨l, hl, rfl⟩, hq z l⟩
  · have : Finset.univ.biUnion E = (Finset.univ.biUnion Ec).map (qe F) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_map, hE]
      constructor
      · rintro ⟨k, h, c, hc, rfl⟩; exact ⟨c, ⟨k, h, hc⟩, rfl⟩
      · rintro ⟨c, ⟨k, h, hc⟩, rfl⟩; exact ⟨k, h, c, hc, rfl⟩
    rw [this, Finset.card_map]; decide +kernel
  · have hne : ∀ i j : Fin 6, i ≠ j → w i ≠ w j := fun i j h e => h ((wd_bij F).1 e)
    have l0 : cs.length (w 0) = 0 := cs.length_one
    have l1 : cs.length (w 1) = 1 := cs.length_simple a
    have l2 : cs.length (w 2) = 1 := cs.length_simple b
    have two : ∀ i j : B, cs.simple i * cs.simple j ≠ 1 → cs.length (cs.simple i * cs.simple j) = 2 := by
      intro i j h
      have h1 := cs.length_mul_le (cs.simple i) (cs.simple j)
      have h2 := cs.length_mul_mod_two (cs.simple i) (cs.simple j)
      rw [cs.length_simple, cs.length_simple] at h1 h2
      have h3 : cs.length (cs.simple i * cs.simple j) ≠ 0 := fun e => h (cs.length_eq_zero_iff.1 e)
      omega
    have l3 : cs.length (w 3) = 2 := two a b (hne 3 0 (by decide))
    have l4 : cs.length (w 4) = 2 := two b a (hne 4 0 (by decide))
    have l5 : cs.length (w 5) = 3 := by
      have h1 := cs.length_mul_le (w 3) (cs.simple a)
      have h2 := cs.length_mul_mod_two (w 3) (cs.simple a)
      rw [cs.length_simple, l3] at h1 h2
      have h3 : cs.length (w 3 * cs.simple a) ≠ 1 := by
        intro e
        obtain ⟨i, hi⟩ := cs.length_eq_one_iff.1 e
        rcases hA.2.1 i with rfl | rfl
        · exact hne 5 1 (by decide) hi
        · exact hne 5 2 (by decide) hi
      change cs.length (w 3 * cs.simple a) = 3
      omega
    intro k
    fin_cases k
    exacts [l0, l0, l2, l2, l1, l1, l4, l4, l3, l3, l5, l5]
  · have : (∀ v ∈ E k, ∃ j < k, v ∈ E j) ↔ ∀ c ∈ Ec k, ∃ j < k, c ∈ Ec j := by
      simp only [hE, Finset.forall_mem_map, Finset.mem_map' (qe F)]
    rw [this]
    exact (by decide +kernel : ∀ k, (∀ c ∈ Ec k, ∃ j < k, c ∈ Ec j) ↔ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 11) k

end HXREM1Tab

end PartM

section PartN

open F1 F16 FUSS P1OF

namespace REM1

/-- `λ' = -λ`, and the values of the form `E` on the images under `c_J` and on the simple roots of `J`. -/
def EFORM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a b : B →₀ ℝ),
      TWU.lamV (P1T51B.swapC χ) b = -TWU.lamV χ b ∧
      (P1L42.E (P1T51B.swapC χ) (CoxeterSystem.geometricRepresentation cs (χ.prod true) a) (CoxeterSystem.geometricRepresentation cs (χ.prod true) b) =
          CoxeterMatrix.geometricForm M a (TWU.lamV (P1T51B.swapC χ) (CoxeterSystem.geometricRepresentation cs (χ.prod true) b)) ∧
        CoxeterMatrix.geometricForm M a (TWU.lamV (P1T51B.swapC χ) (CoxeterSystem.geometricRepresentation cs (χ.prod true) b)) = P1L42.E χ a b) ∧
      ∀ j, χ.colour j = true →
        P1L42.E χ b (simpleRoot j) = CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot j) / 2 * b j ∧
        P1L42.E χ (simpleRoot j) b =
          -(CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot j) / 2 * (CoxeterSystem.geometricRepresentation cs (χ.prod true) b) j)

/-- left and right descents give the same polynomial, and a conjugate system of simple reflections gives the same polynomial. -/
def DESPOL : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    (∑ v : W, (Polynomial.X : Polynomial ℤ) ^ {i | cs.length (v * cs.simple i) < cs.length v}.ncard =
      ∑ v : W, Polynomial.X ^ {i | cs.length (cs.simple i * v) < cs.length v}.ncard) ∧
    ∀ (B' : Type) (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W) (e : B ≃ B') (u : W), (∀ i, cs'.simple (e i) = u * cs.simple i * u⁻¹) →
      ∑ v : W, (Polynomial.X : Polynomial ℤ) ^ {i | cs'.length (v * cs'.simple i) < cs'.length v}.ncard =
        ∑ v : W, Polynomial.X ^ {i | cs.length (v * cs.simple i) < cs.length v}.ncard

/-- links of a Cohen–Macaulay complex are Cohen–Macaulay, as the link of `τ` in the link of `σ` is the link of `σ ∪ τ`; Cohen–Macaulay
complexes are pure.  First over `ℤ`, then over every field `K`. -/
def LINKCM : Prop :=
  (∀ (V : Type) [LinearOrder V] (Δ : Finset (Finset V)), IsCM Δ →
    (∀ s ∈ Δ, IsCM (link Δ s) ∧ ∀ t ∈ link Δ s, link (link Δ s) t = link Δ (s ∪ t)) ∧ IsPure Δ) ∧
  ∀ (K : Type) [Field K] (V : Type) [LinearOrder V] (Δ : Finset (Finset V)), P1C75F.IsCMK K Δ →
    (∀ s ∈ Δ, P1C75F.IsCMK K (link Δ s) ∧ ∀ t ∈ link Δ s, link (link Δ s) t = link Δ (s ∪ t)) ∧ IsPure Δ

/-- `W` permutes the flats, and the exponents depend only on the orbit of the flat. -/
def EXPORB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b →
      ∀ X, P2T1.IsFlat cs X → ∀ w : W,
        P2T1.IsFlat cs (X.map (CoxeterSystem.geometricRepresentation cs w)) ∧
        Finset.univ.val.map (b (X.map (CoxeterSystem.geometricRepresentation cs w))) = Finset.univ.val.map (b X)

end REM1

namespace HXREM1Aux
set_option linter.unusedSectionVars false
open private isCM_link isPure_of_isCM link_link from Library.Steps.P1c75ars

theorem eformC : REM1.EFORM := by
  intro B W _ _ M _ _ cs χ a b
  have hl : ∀ x, TWU.lamV (P1T51B.swapC χ) x = -TWU.lamV χ x := by
    intro x
    unfold TWU.lamV
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : χ.colour i <;> simp [TWU.epsCol, P1T51B.swapC, h]
  have hsw : ∀ e, (P1T51B.swapC χ).prod e = χ.prod (!e) := P1F1.swapC_prod χ
  have hsq : ∀ (e : Bool) (x : B →₀ ℝ), CoxeterSystem.geometricRepresentation cs (χ.prod e) (CoxeterSystem.geometricRepresentation cs (χ.prod e) x) = x := by
    intro e x
    rw [← Module.End.mul_apply, ← map_mul, HXP1L42Aux.prod_mul_self, map_one]; rfl
  have hadj : ∀ (e : Bool) (x y : B →₀ ℝ), CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs (χ.prod e) x) y =
      CoxeterMatrix.geometricForm M x (CoxeterSystem.geometricRepresentation cs (χ.prod e) y) := by
    intro e x y
    conv_lhs => rhs; rw [← hsq e y]
    exact F16.Glue.geometricForm_geometricRepresentation cs _ _ _
  have hJ : ∀ a, TWU.lamV χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ a) :=
    LD1Aux.lam_colour cs χ false
  have hK : ∀ a, TWU.lamV χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) a) = -CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWU.lamV χ a) :=
    LD1Aux.lam_colour cs χ true
  have hp : ∀ (x : B →₀ ℝ) (j : B), χ.colour j = true → CoxeterMatrix.geometricForm M (simpleRoot j) (TWU.lamV χ x) =
      CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot j) / 2 * x j := by
    intro x j hj
    have h := LD1Aux.lam_pair cs χ x j
    simp [TWU.epsCol, hj] at h
    rw [F16.Glue.geometricForm_simpleRoot_self]
    linarith
  have hsym : ∀ x y : B →₀ ℝ, CoxeterMatrix.geometricForm M x y = CoxeterMatrix.geometricForm M y x := fun x y => F16.Glue.geometricForm_comm x y
  have hexp : ∀ v w : B →₀ ℝ, 2 * CoxeterMatrix.geometricForm M v (TWU.lamV χ w) = ∑ i, v i * (w i * TWU.epsCol χ i) := by
    intro v w
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, add_mul, mul_add, ha, hb, Finset.sum_add_distrib]
    | single i t =>
      have he : Finsupp.single i t = t • simpleRoot i := by simp [simpleRoot]
      conv_lhs => rw [he, LinearMap.BilinForm.smul_left, mul_left_comm, LD1Aux.lam_pair]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
  have hls : ∀ x y : B →₀ ℝ, CoxeterMatrix.geometricForm M x (TWU.lamV χ y) = CoxeterMatrix.geometricForm M y (TWU.lamV χ x) := by
    intro x y
    have : 2 * CoxeterMatrix.geometricForm M x (TWU.lamV χ y) = 2 * CoxeterMatrix.geometricForm M y (TWU.lamV χ x) := by
      rw [hexp, hexp]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have h2 : CoxeterMatrix.geometricForm M a (TWU.lamV (P1T51B.swapC χ) (CoxeterSystem.geometricRepresentation cs (χ.prod true) b)) = P1L42.E χ a b := by
    rw [hl, hJ, neg_neg]; rfl
  refine ⟨hl b, ⟨?_, h2⟩, fun j hj => ⟨?_, ?_⟩⟩
  · unfold P1L42.E
    rw [hsw, hadj]
    exact congrArg _ (hsq true _)
  · unfold P1L42.E
    have h3 := hJ (simpleRoot j)
    rw [show CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ (simpleRoot j)) =
      -TWU.lamV χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot j)) by rw [h3, neg_neg], map_neg, hls, hadj]
    have h4 := hK b
    rw [show CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWU.lamV χ b) =
      -TWU.lamV χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) b) by rw [h4, neg_neg], map_neg, neg_neg, hp _ j hj,
      LD1Aux.colour_action_coord]
    simp [hj]
  · unfold P1L42.E
    rw [show CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ b) =
      -TWU.lamV χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) b) by rw [hJ, neg_neg], map_neg, hp _ j hj]

theorem despolC : REM1.DESPOL := by
  intro B W _ _ _ M cs
  refine ⟨?_, ?_⟩
  · refine Fintype.sum_equiv (Equiv.inv W) _ _ fun v => ?_
    congr 3
    ext i
    change _ ↔ cs.length (cs.simple i * v⁻¹) < cs.length v⁻¹
    rw [cs.length_inv, ← cs.length_inv (v * cs.simple i), mul_inv_rev, cs.inv_simple]
  · intro B' M' cs' e u h
    have hle : ∀ v, cs'.length (u * v * u⁻¹) ≤ cs.length v := by
      intro v
      obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
      have : u * cs.wordProd ω * u⁻¹ = cs'.wordProd (ω.map e) := by
        clear hω
        induction ω with
        | nil => simp
        | cons i t ih => rw [cs.wordProd_cons, List.map_cons, cs'.wordProd_cons, ← ih, h]; group
      rw [this, show _ = _ from hω]
      simpa using cs'.length_wordProd_le (ω.map e)
    have hge : ∀ v, cs.length (u⁻¹ * v * u) ≤ cs'.length v := by
      intro v
      obtain ⟨ω, hω, rfl⟩ := cs'.exists_isReduced v
      have : u⁻¹ * cs'.wordProd ω * u = cs.wordProd (ω.map e.symm) := by
        clear hω
        induction ω with
        | nil => simp
        | cons i t ih =>
          have hi := h (e.symm i)
          rw [e.apply_symm_apply] at hi
          rw [cs'.wordProd_cons, List.map_cons, cs.wordProd_cons, ← ih, hi]; group
      rw [this, show _ = _ from hω]
      simpa using cs.length_wordProd_le (ω.map e.symm)
    have hl : ∀ v, cs'.length (u * v * u⁻¹) = cs.length v := fun v => le_antisymm (hle v) (by
      have := hge (u * v * u⁻¹)
      rwa [show u⁻¹ * (u * v * u⁻¹) * u = v by group] at this)
    refine (Fintype.sum_equiv (MulAut.conj u).toEquiv _ _ fun v => ?_).symm
    congr 1
    change _ = {i | cs'.length (u * v * u⁻¹ * cs'.simple i) < cs'.length (u * v * u⁻¹)}.ncard
    rw [← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [e.injective.mem_set_image]
    change _ ↔ cs'.length (u * v * u⁻¹ * cs'.simple (e i)) < cs'.length (u * v * u⁻¹)
    rw [h, show u * v * u⁻¹ * (u * cs.simple i * u⁻¹) = u * (v * cs.simple i) * u⁻¹ by group, hl, hl]; rfl

theorem linkCM : REM1.LINKCM := by
  refine ⟨fun V _ Δ h => ⟨fun s hs => ⟨isCM_link h hs, fun t ht => link_link Δ s t h.1 ht⟩, isPure_of_isCM h⟩, fun K _ V _ Δ h => ?_⟩
  exact ⟨fun s hs => ⟨HXP1TOPKAux.isCMK_link K h hs, fun t ht => link_link Δ s t h.1 ht⟩, HXP1TOPKAux.isPure_of_isCMK K h⟩

theorem expOrb : REM1.EXPORB := by
  intro B W _ _ M _ _ cs μ hμ b hb X hX w
  have := Fintype.ofFinite W
  classical
  have hX' : P2T1.IsFlat cs (X.map (CoxeterSystem.geometricRepresentation cs w)) := L93Glue.map_flat hX w
  refine ⟨hX', ?_⟩
  have key : ∀ Y, P2T1.IsFlat cs Y → ∀ t : ℤ, (∏ i, (Polynomial.X - Polynomial.C (b Y i : ℤ))).eval t = P2T1.chiX cs μ Y t := by
    intro Y hY t
    rw [Polynomial.eval_prod, hb Y hY t]; simp
  have e : (∏ i, (Polynomial.X - Polynomial.C (b (X.map (CoxeterSystem.geometricRepresentation cs w)) i : ℤ))) =
      ∏ i, (Polynomial.X - Polynomial.C (b X i : ℤ)) := by
    refine Polynomial.funext fun t => ?_
    rw [key _ hX', key _ hX, L93Glue.chi_map hμ hX]
  have r : ∀ Y, (∏ i, (Polynomial.X - Polynomial.C (b Y i : ℤ))).roots = (Finset.univ.val.map (b Y)).map (Nat.cast : ℕ → ℤ) := by
    intro Y
    have h : (∏ i, (Polynomial.X - Polynomial.C (b Y i : ℤ))) =
        (((Finset.univ.val.map (b Y)).map (Nat.cast : ℕ → ℤ)).map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map, Multiset.map_map]; rfl
    rw [h, Polynomial.roots_multiset_prod_X_sub_C]
  have := congrArg Polynomial.roots e
  rw [r, r] at this
  exact Multiset.map_injective Nat.cast_injective this

end HXREM1Aux

end PartN

section PartO

open F1 F16 FUSS P1OF

namespace REM1

/-- the number of the `m`-clusters `C` with the span `X_{D(C)}` in the orbit of `X`. -/
def CLCOUNT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      (∀ C, IsCl χ m C → ∀ X : Submodule ℝ (B →₀ ℝ), (P1SEC2.XF χ (Dset χ m ρ C) ∈ P1T63.orb cs X ↔
        PRINTBR.fixSp cs (P1T63.piC cs χ m ρ C) ∈ P1T63.orb cs X)) ∧
      ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
      ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b →
      ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        ({C | IsCl χ m C ∧ P1SEC2.XF χ (Dset χ m ρ C) ∈ P1T63.orb cs X}.ncard : ℚ) =
          (∏ i, ((m : ℚ) * (P2L2.hC χ : ℚ) + 1 - (b X i : ℚ))) / ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ))

end REM1

namespace HXREM1Aux
set_option linter.unusedSectionVars false

theorem clCount : REM1.CLCOUNT := by
  classical
  intro B W _ _ M _ _ _ cs hirr χ m hm ρ hρ
  have hmap : ∀ (Y : Submodule ℝ (B →₀ ℝ)) (u v : W), (Y.map (CoxeterSystem.geometricRepresentation cs u)).map (CoxeterSystem.geometricRepresentation cs v) =
      Y.map (CoxeterSystem.geometricRepresentation cs (v * u)) := by
    intro Y u v
    rw [map_mul, ← Submodule.map_comp]; rfl
  have hT := P1T63.unitProof_P1T63.1 B W M cs hirr χ m hm ρ hρ
  have hiff : ∀ C, IsCl χ m C → ∀ X : Submodule ℝ (B →₀ ℝ), (P1SEC2.XF χ (Dset χ m ρ C) ∈ P1T63.orb cs X ↔
        PRINTBR.fixSp cs (P1T63.piC cs χ m ρ C) ∈ P1T63.orb cs X) := by
    intro C hC X
    have h : PRINTBR.fixSp cs (P1T63.piC cs χ m ρ C) = (P1SEC2.XF χ (Dset χ m ρ C)).map (CoxeterSystem.geometricRepresentation cs (χ.prod false)) := by
      have h := (hT.1 C hC).2.1.2.1
      unfold P1SEC2.XF
      convert h
    rw [h]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨χ.prod false * u, by rw [hu, hmap]⟩
    · rintro ⟨u, hu⟩
      refine ⟨χ.prod false * u, ?_⟩
      rw [← hmap, ← hu, hmap, HXP1L42Aux.prod_mul_self, map_one]
      exact (Submodule.map_id _).symm
  refine ⟨hiff, fun μ hμ b hb X hX => ?_⟩
  have h63 := (P1T63.unitProof_P1T63.2.2.1 B W M cs hirr χ m hm ρ hρ μ hμ b hb X hX).2.2
  rw [← h63]
  norm_cast
  have hfin : {C | IsCl χ m C}.Finite := (Set.toFinite (↑(gammaP χ m) : Set (Finset ((B →₀ ℝ) × ℕ)))).subset fun C hC => hC.1
  have hset : {C | IsCl χ m C ∧ P1SEC2.XF χ (Dset χ m ρ C) ∈ P1T63.orb cs X} =
      ↑((Finset.univ.filter fun π : W => P1T63.InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ P1T63.orb cs X).biUnion fun π =>
        hfin.toFinset.filter fun C => P1T63.piC cs χ m ρ C = π) := by
    ext C
    simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, ⟨(hT.1 C h1).1.1, (hiff C h1 X).1 h2⟩, h1, rfl⟩
    · rintro ⟨π, ⟨_, h2⟩, h3, rfl⟩
      exact ⟨h3, (hiff C h3 X).2 h2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun π hπ => ?_
    unfold P1T63.phi
    congr 1
    ext C
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h⟩, fun h => h.2⟩
  · intro π _ π' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

end HXREM1Aux

end PartO

section PartP

open F1 F16 FUSS P1OF

namespace REM1

/-- The order that the vector `v` induces on the maximal cones `cone y(C)`, one step: `C` and `C'` are neighbours, and `v` and `cone y(C)` lie on one side of the
hyperplane (orthogonal to `r`) of the common wall, `cone y(C')` on the other side. -/
def IndStep {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (y : (B →₀ ℝ) → B →₀ ℝ) (v : B →₀ ℝ) (C C' : Finset (B →₀ ℝ)) : Prop :=
  P1APPA.IsClu χ C ∧ P1APPA.IsClu χ C' ∧ C ≠ C' ∧ ∃ a ∈ C, ∃ a' ∈ C', C.erase a = C'.erase a' ∧
    ∃ r : B →₀ ℝ, (∀ b ∈ C.erase a, CoxeterMatrix.geometricForm M r (y b) = 0) ∧ 0 < CoxeterMatrix.geometricForm M r v ∧
      0 < CoxeterMatrix.geometricForm M r (y a) ∧ CoxeterMatrix.geometricForm M r (y a') < 0

/-- "directly before" is the step of the order that a vector `v` in the interior of the dominant chamber induces on the cones `cone (-λ(C))`,
and the reversed step on the cones `cone (λ(C))`. -/
def INDORD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : B →₀ ℝ), (∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) v) → ∀ C C' : Finset (B →₀ ℝ),
      (P1APPA.Before cs χ C C' → ∀ a ∈ C, ∀ a' ∈ C', C.erase a = C'.erase a' →
        0 < CoxeterMatrix.geometricForm M (P1APPA.g cs χ C a) (-P1APPA.lamb χ a) ∧
        CoxeterMatrix.geometricForm M (P1APPA.g cs χ C a) (-P1APPA.lamb χ a') < 0 ∧
        0 < CoxeterMatrix.geometricForm M (P1APPA.g cs χ C a) v) ∧
      (P1APPA.Before cs χ C C' ↔ IndStep χ (fun x => -P1APPA.lamb χ x) v C C') ∧
      (P1APPA.Before cs χ C C' ↔ IndStep χ (P1APPA.lamb χ) v C' C)

end REM1

namespace HXREM1Aux
set_option linter.unusedSectionVars false

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "G" => CoxeterMatrix.geometricForm M

theorem form_v (x v : B →₀ ℝ) : G x v = ∑ i, x i * G (simpleRoot i) v := by
  conv_lhs => rw [← Finsupp.univ_sum_single x]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Finsupp.single i (x i) = x i • (simpleRoot i : B →₀ ℝ) by simp [simpleRoot], map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem pos_v {v : B →₀ ℝ} (hv : ∀ i, 0 < G (simpleRoot i) v) {r : B →₀ ℝ} (hr : r ∈ positiveRoots cs) : 0 < G r v := by
  rw [form_v]
  have hne : r ≠ 0 := F16.Glue.root_ne_zero cs hr.1
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr.2 j) (hv j).le) ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (hr.2 i) (Ne.symm hi)) (hv i)⟩

theorem g_facts (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : P1APPA.IsClu χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    P1APPA.g cs χ C a ∈ positiveRoots cs ∧ ∀ b ∈ C.erase a, G (P1APPA.g cs χ C a) (P1APPA.lamb χ b) = 0 := by
  have h := (g_wall χ hC ha _).2 rfl
  exact ⟨h.1, fun b hb => h.2 b (Finset.mem_erase.1 hb).2 (Finset.mem_erase.1 hb).1⟩

/-- A vector orthogonal to the ridge is a multiple of the wall root. -/
theorem wall_mul (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : P1APPA.IsClu χ C) {a : B →₀ ℝ} (ha : a ∈ C) {r : B →₀ ℝ}
    (hr : ∀ b ∈ C.erase a, G r (P1APPA.lamb χ b) = 0) : ∃ t : ℝ, r = t • P1APPA.g cs χ C a := by
  refine ⟨G r (P1APPA.lamb χ a) / G (P1APPA.g cs χ C a) (P1APPA.lamb χ a), ?_⟩
  rw [← sub_eq_zero]
  refine orth_zero χ hC fun b hb => ?_
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases h : b = a
  · subst h; rw [div_mul_cancel₀ _ (HXP1APPAAux.pair_ne χ hC hb), sub_self]
  · rw [hr b (Finset.mem_erase.2 ⟨h, hb⟩), (g_facts χ hC ha).2 b (Finset.mem_erase.2 ⟨h, hb⟩), mul_zero, sub_zero]

theorem e_one (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (a : B →₀ ℝ) :
    P1APPA.e cs χ C a = 1 ↔ 0 < G (P1APPA.g cs χ C a) (P1APPA.lamb χ a) := by
  unfold P1APPA.e P1OD3.wallSign P1APPA.g; split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩

theorem e_neg (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : P1APPA.IsClu χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    P1APPA.e cs χ C a = -1 ↔ G (P1APPA.g cs χ C a) (P1APPA.lamb χ a) < 0 := by
  have h1 := e_one (cs := cs) χ (C := C) a
  have hne := HXP1APPAAux.pair_ne χ hC ha
  change G _ _ ≠ 0 at hne
  rcases HXP1APPAAux.e_cases (cs := cs) χ C a with h | h
  · rw [h]; exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd (h1.1 h) h'.not_gt⟩
  · rw [h]; refine ⟨fun _ => lt_of_le_of_ne (not_lt.1 fun h' => ?_) hne, fun _ => rfl⟩
    rw [h1.2 h'] at h; exact absurd h (by norm_num)

/-- The form of "directly before" that is used below. -/
theorem before_iff (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : P1APPA.Before cs χ C C' ↔
    P1APPA.IsClu χ C ∧ P1APPA.IsClu χ C' ∧ C ≠ C' ∧ ∃ a ∈ C, ∃ a' ∈ C', C.erase a = C'.erase a' ∧
      P1APPA.g cs χ C a = P1APPA.g cs χ C' a' ∧
      G (P1APPA.g cs χ C a) (P1APPA.lamb χ a) < 0 ∧ 0 < G (P1APPA.g cs χ C a) (P1APPA.lamb χ a') := by
  constructor
  · rintro ⟨hC, hC', hne, a, ha, a', ha', he, h1, h2⟩
    have hg := (neighC B W M cs χ C C' hC hC' hne a ha a' ha' he).1
    exact ⟨hC, hC', hne, a, ha, a', ha', he, hg, (e_neg χ hC ha).1 h1, hg ▸ (e_one χ a').1 h2⟩
  · rintro ⟨hC, hC', hne, a, ha, a', ha', he, hg, h1, h2⟩
    exact ⟨hC, hC', hne, a, ha, a', ha', he, (e_neg χ hC ha).2 h1, (e_one χ a').2 (hg ▸ h2)⟩

theorem erase_uniq {C C' : Finset (B →₀ ℝ)} (hne : C ≠ C') (hcc : C.card = C'.card) {a b a' b' : B →₀ ℝ} (_hb : b ∈ C)
    (h1 : C.erase a = C'.erase a') (h2 : C.erase b = C'.erase b') : b = a := by
  by_contra hba
  apply hne
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) hcc.ge
  by_cases hxa : x = a
  · subst hxa
    exact (Finset.mem_erase.1 (h2 ▸ Finset.mem_erase.2 ⟨fun h => hba h.symm, hx⟩ : x ∈ C'.erase b')).2
  · exact (Finset.mem_erase.1 (h1 ▸ Finset.mem_erase.2 ⟨hxa, hx⟩ : x ∈ C'.erase a')).2

theorem indOrd : REM1.INDORD := by
  intro B W _ _ M _ _ cs χ v hv C C'
  refine ⟨fun h a ha a' ha' he => ?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨hC, hC', hne, b, hb, b', hb', he', hg, h1, h2⟩ := (before_iff χ C C').1 h
    have e1 : b = a := erase_uniq hne (hC.2.trans hC'.2.symm) hb he he'
    have e2 : b' = a' := erase_uniq hne.symm (hC'.2.trans hC.2.symm) hb' he.symm he'.symm
    subst e1 e2
    rw [map_neg, map_neg]
    exact ⟨by linarith, by linarith, pos_v hv (g_facts χ hC hb).1⟩
  · obtain ⟨hC, hC', hne, a, ha, a', ha', he, hg, h1, h2⟩ := (before_iff χ C C').1 h
    refine ⟨hC, hC', hne, a, ha, a', ha', he, _, fun b hb => ?_, pos_v hv (g_facts χ hC ha).1, ?_, ?_⟩
    · rw [map_neg, (g_facts χ hC ha).2 b hb, neg_zero]
    · rw [map_neg]; linarith
    · rw [map_neg]; linarith
  · obtain ⟨hC, hC', hne, a, ha, a', ha', he, r, h0, h1, h2, h3⟩ := h
    obtain ⟨t, rfl⟩ := wall_mul χ hC ha (r := r) fun b hb => by have := h0 b hb; rw [map_neg] at this; linarith
    have hg := (neighC B W M cs χ C C' hC hC' hne a ha a' ha' he).1
    have hp := pos_v hv (g_facts χ hC ha).1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg] at h1 h2 h3
    have ht : 0 < t := (pos_iff_pos_of_mul_pos h1).2 hp
    exact (before_iff χ C C').2 ⟨hC, hC', hne, a, ha, a', ha', he, hg, by nlinarith, by nlinarith⟩
  · obtain ⟨hC, hC', hne, a, ha, a', ha', he, hg, h1, h2⟩ := (before_iff χ C C').1 h
    exact ⟨hC', hC, hne.symm, a', ha', a, ha, he.symm, _, fun b hb => (g_facts χ hC ha).2 b (he ▸ hb), pos_v hv (g_facts χ hC ha).1, h2, h1⟩
  · obtain ⟨hC', hC, hne, a', ha', a, ha, he, r, h0, h1, h2, h3⟩ := h
    obtain ⟨t, rfl⟩ := wall_mul χ hC ha (r := r) fun b hb => h0 b (he ▸ hb)
    have hg := (neighC B W M cs χ C C' hC hC' hne.symm a ha a' ha' he.symm).1
    have hp := pos_v hv (g_facts χ hC ha).1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 h2 h3
    have ht : 0 < t := (pos_iff_pos_of_mul_pos h1).2 hp
    exact (before_iff χ C C').2 ⟨hC, hC', hne.symm, a, ha, a', ha', he.symm, hg, by nlinarith, by nlinarith⟩

end

end HXREM1Aux

end PartP

section PartQ

open F1 F16 FUSS P1OF

namespace REM1

/-- type `A₂`, `m = 1`, `J = {1}`: the first cluster `C = {-α₂, α₁}` has `D(C) = ∅` and `π(C) = γ`, of reflection length `2`.  In each list of the clusters
in which a cluster with more positive labels comes earlier (`lt` is "earlier"; the order of the clusters with equally many positive labels is free), the restriction set
of `C` is `{-α₂}`; so `α₁` is the only label outside it, the product of the reflections outside it is `s₁`, and this is neither `π(C)` nor its inverse. -/
def PHI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a b : B), IsA2 χ a b → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ 1 ρ →
      let C : Finset ((B →₀ ℝ) × ℕ) := {(-simpleRoot b, 1), (simpleRoot a, 1)}
      (IsFirst χ 1 ρ C ∅ ∧ Dset χ 1 ρ C = ∅ ∧ P1T63.piC cs χ 1 ρ C = P1L61.gam χ ∧ F9.reflLength cs (P1L61.gam χ) = 2) ∧
      (∀ lt : Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ) → Prop, (∀ C₁ C₂, lt C₁ C₂ → ¬ lt C₂ C₁) →
        (∀ C₁ C₂, IsCl χ 1 C₁ → IsCl χ 1 C₂ → {x | x ∈ C₂ ∧ x.1 ∈ positiveRoots cs}.ncard < {x | x ∈ C₁ ∧ x.1 ∈ positiveRoots cs}.ncard → lt C₁ C₂) →
        ∀ k, (k ∈ C ∧ ¬ ∃ C', IsCl χ 1 C' ∧ lt C' C ∧ C.erase k ⊆ C') ↔ k = (simpleRoot a, 1)) ∧
      rootRefl cs (simpleRoot a) = cs.simple a ∧ cs.simple a ≠ P1L61.gam χ ∧ cs.simple a ≠ (P1L61.gam χ)⁻¹

open scoped Classical in
/-- The labels of a finite Coxeter group with the components `c`: the pairs of a component and a label of it. -/
abbrev RLab {B : Type} (M : CoxeterMatrix B) : Type := Σ c : (coxeterGraph M).ConnectedComponent, ({b // P1RED14.pc M c b} →₀ ℝ) × ℕ

open scoped Classical in
/-- compatible labels: compatible in the component if they are labels of one component, always compatible if not. -/
def RComp {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (x y : RLab M) : Prop :=
  ∀ c p q, x = ⟨c, p⟩ → y = ⟨c, q⟩ → CompatP (HXBRGAux.chiR cs (P1RED14.compSplit M c) χ) m p q

open scoped Classical in
/-- A face: a set of pairwise compatible labels. -/
def RFace {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [∀ c : (coxeterGraph M).ConnectedComponent, Finite (HXBRGAux.restr M (P1RED14.pc M c)).Group] (χ : Bicolouring cs) (m : ℕ) (f : Finset (RLab M)) : Prop :=
  (∀ x ∈ f, x.2 ∈ labelsM (HXBRGAux.restr M (P1RED14.pc M x.1)).toCoxeterSystem m) ∧ ∀ x ∈ f, ∀ y ∈ f, x ≠ y → RComp cs χ m x y

open scoped Classical in
/-- for a reducible finite Coxeter group the complex of the faces is the join of the complexes of the components: each set of labels is the disjoint union of
its parts in the components in exactly one way, it is a face if and only if each part is a face, and the numbers of labels add. -/
def RJOIN : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    [∀ c : (coxeterGraph M).ConnectedComponent, Finite (HXBRGAux.restr M (P1RED14.pc M c)).Group] (χ : Bicolouring cs) (m : ℕ),
    (∀ c : (coxeterGraph M).ConnectedComponent, IsIrreducible (HXBRGAux.restr M (P1RED14.pc M c))) ∧
    (∀ f : Finset (RLab M), ∃! g : ∀ c : (coxeterGraph M).ConnectedComponent, Finset (({b // P1RED14.pc M c b} →₀ ℝ) × ℕ), f = Finset.univ.sigma g) ∧
    ∀ g : ∀ c : (coxeterGraph M).ConnectedComponent, Finset (({b // P1RED14.pc M c b} →₀ ℝ) × ℕ),
      (RFace cs χ m (Finset.univ.sigma g) ↔ ∀ c, g c ∈ gammaP (HXBRGAux.chiR cs (P1RED14.compSplit M c) χ) m) ∧
      (Finset.univ.sigma g).card = ∑ c, (g c).card

end REM1

namespace HXREM1Aux

theorem sig_uniq {ι : Type} [Fintype ι] {α : ι → Type} (f : Finset (Σ i, α i)) : ∃! g : ∀ i, Finset (α i), f = Finset.univ.sigma g := by
  classical
  have hinj : ∀ i, Function.Injective (fun x : α i => (⟨i, x⟩ : Σ i, α i)) := fun i x y h => by simpa using h
  refine ⟨fun i => f.preimage (fun x : α i => (⟨i, x⟩ : Σ i, α i)) (hinj i).injOn, ?_, fun g hg => ?_⟩
  · ext ⟨c, x⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_preimage]
  · funext c; ext x
    simp only [hg, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_preimage]

theorem sig_face {ι : Type} [Fintype ι] {α : ι → Type} (L : ∀ i, α i → Prop) (Q : ∀ i, α i → α i → Prop) (g : ∀ i, Finset (α i)) :
    ((∀ x ∈ Finset.univ.sigma g, L x.1 x.2) ∧ ∀ x ∈ Finset.univ.sigma g, ∀ y ∈ Finset.univ.sigma g, x ≠ y →
      ∀ c p q, x = ⟨c, p⟩ → y = ⟨c, q⟩ → Q c p q) ↔
    ∀ c, (∀ x ∈ g c, L c x) ∧ ∀ x ∈ g c, ∀ y ∈ g c, x ≠ y → Q c x y := by
  have hm : ∀ c, ∀ x ∈ g c, (⟨c, x⟩ : Σ i, α i) ∈ Finset.univ.sigma g := fun c x hx =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, hx⟩
  constructor
  · rintro ⟨h1, h2⟩ c
    exact ⟨fun x hx => h1 _ (hm c x hx), fun x hx y hy hxy =>
      h2 _ (hm c x hx) _ (hm c y hy) (fun h => hxy (by simpa using h)) c x y rfl rfl⟩
  · intro h
    refine ⟨fun x hx => (h x.1).1 x.2 (Finset.mem_sigma.1 hx).2, ?_⟩
    rintro x hx y hy hxy c p q rfl rfl
    exact (h c).2 p (Finset.mem_sigma.1 hx).2 q (Finset.mem_sigma.1 hy).2 fun e => hxy (by rw [e])

open scoped Classical in
theorem rJoin : REM1.RJOIN := by
  intro B W _ M _ _ cs _ χ m
  refine ⟨fun c => HXP1COMPSAux.component_irreducible M c, fun f => sig_uniq f, fun g => ⟨?_, Finset.card_sigma _ _⟩⟩
  refine (sig_face (fun c x => x ∈ labelsM (HXBRGAux.restr M (P1RED14.pc M c)).toCoxeterSystem m)
    (fun c p q => CompatP (HXBRGAux.chiR cs (P1RED14.compSplit M c) χ) m p q) g).trans (forall_congr' fun c => ?_)
  rw [HXP1T51BAux.face_iff]; rfl

end HXREM1Aux

namespace HXREM1Tab

open private HXP1EX22Aux.OrderedNodes HXP1EX22Aux.OrderedNodes.mk HXP1EX22Aux.OrderedNodes.a HXP1EX22Aux.OrderedNodes.b HXP1EX22Aux.OrderedNodes.ne
  HXP1EX22Aux.OrderedNodes.cover HXP1EX22Aux.OrderedNodes.black HXP1EX22Aux.OrderedNodes.white HXP1EX22Aux.OrderedNodes.three HXP1EX22Aux.colour_prods HXP1EX22Aux.order_three HXP1EX22Aux.plane HXP1EX22Aux.plane_a
  HXP1EX22Aux.plane_b HXP1EX22Aux.expand HXP1EX22Aux.point HXP1EX22Aux.point_inj HXP1EX22Aux.point_a HXP1EX22Aux.point_b
  HXP1EX22Aux.point_neg HXP1EX22Aux.reflectBlack HXP1EX22Aux.reflectWhite HXP1EX22Aux.reflect_a HXP1EX22Aux.reflect_b
  HXP1EX22Aux.action HXP1EX22Aux.sixWords HXP1EX22Aux.word_action HXP1EX22Aux.all_actions HXP1EX22Aux.positives
  HXP1EX22Aux.point_pos HXP1EX22Aux.rootCode HXP1EX22Aux.colourCode HXP1EX22Aux.label HXP1EX22Aux.label_inj HXP1EX22Aux.labEmb
  HXP1EX22Aux.neg_a HXP1EX22Aux.neg_b HXP1EX22Aux.labels_eq HXP1EX22Aux.position HXP1EX22Aux.edges HXP1EX22Aux.cluster_codes
  HXP1EX22Aux.ordered_codes HXP1EX22Aux.lex_codes HXP1EX22Aux.restriction_eq HXP1EX22Aux.weightCode HXP1EX22Aux.scaled
  HXP1EX22Aux.lam_coords HXP1EX22Aux.edgeAt HXP1EX22Aux.edgeEmb HXP1EX22Aux.edges_listed HXP1EX22Aux.order_edges
  HXP1EX22Aux.earlier HXP1EX22Aux.earlier_eq HXP1EX22Aux.turn_point HXP1EX22Aux.rootTurn HXP1EX22Aux.initial_test HXP1EX22Aux.exists_node HXP1EX22Aux.scaled_inj
  HXP1EX22Aux.at_black HXP1EX22Aux.at_white HXP1EX22Aux.slice_values from Library.Steps.P1ex22

open REM1

set_option linter.unusedSectionVars false

local notation "σ" => CoxeterSystem.geometricRepresentation
local notation "ND" => HXP1EX22Aux.OrderedNodes
local notation "nA" => HXP1EX22Aux.OrderedNodes.a
local notation "nB" => HXP1EX22Aux.OrderedNodes.b
local notation "pt" => HXP1EX22Aux.point
local notation "Pos" => HXP1EX22Aux.positives
local notation "wt" => HXP1EX22Aux.weightCode
local notation "act" => HXP1EX22Aux.action
local notation "scl" => HXP1EX22Aux.scaled

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem phiC : REM1.PHI := by
  classical
  intro B W _ _ M _ _ cs χ a b hA ρ hρ C
  let F : ND χ := HXP1EX22Aux.OrderedNodes.mk a b hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2
  obtain ⟨v0, v1, v2, v3, v4⟩ := le5_vals F
  have hC : C = (e5 4).map (le5 F) := by
    rw [show e5 4 = {0, 1} by decide, Finset.map_insert, Finset.map_singleton, v0, v1]
  have hCl : IsCl χ 1 C := by rw [hC]; exact (cl1 F _).2 (e5_ed 4)
  have hD : Dset χ 1 ρ C = ∅ := by rw [hC, dset1 F ρ hρ, show dd1 4 = ∅ by decide]; rfl
  have hgam : P1L61.gam χ = wd6 cs a b 4 := gam_wd F
  have h1 : cs.simple a = wd6 cs a b 1 := rfl
  have hpos : ∀ s : Finset (Fin 5), {x | x ∈ s.map (le5 F) ∧ x.1 ∈ positiveRoots cs}.ncard = (s.filter fun k => r5c k ∈ Pos).card := by
    intro s
    rw [show {x | x ∈ s.map (le5 F) ∧ x.1 ∈ positiveRoots cs} = ↑((s.filter fun k => r5c k ∈ Pos).map (le5 F)) from ?_, Set.ncard_coe_finset, Finset.card_map]
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, h⟩
      exact ⟨k, ⟨hk, (HXP1EX22Aux.point_pos F _).1 h⟩, rfl⟩
    · rintro ⟨k, ⟨hk, h⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, (HXP1EX22Aux.point_pos F _).2 h⟩
  refine ⟨⟨?_, hD, ?_, ?_⟩, fun lt hasy hlt k => ?_, F48.RootApi.rootRefl_simpleRoot cs a, ?_, ?_⟩
  · obtain ⟨⟨C', hC', _⟩, h2⟩ := HXREM1Aux.firstC B W M cs (irr F) χ 1 le_rfl ρ hρ
    obtain ⟨s, hs, rfl⟩ := (cl1' F C').1 hC'.1
    obtain ⟨i, rfl⟩ := (by decide : ∀ s ∈ ed5, ∃ i, s = e5 i) s hs
    have h3 := (h2 _ hC').1
    rw [dset1 F ρ hρ, Finset.map_eq_empty] at h3
    have h4 : i = 4 := (by decide : ∀ i : Fin 5, dd1 i = ∅ → i = 4) i h3
    subst h4; rw [hC]; exact hC'
  · unfold P1T63.piC
    rw [hD]; simp [P1L61.uf]
  · rw [HXREM1Aux.gam_len, card_two F]
  · have hk1 : ((simpleRoot a, 1) : (B →₀ ℝ) × ℕ) = le5 F 1 := v1.symm
    rw [hk1]
    have hearly : lt ((e5 3).map (le5 F)) C := by
      refine hlt _ _ ((cl1 F _).2 (e5_ed 3)) hCl ?_
      rw [hC, hpos, hpos]; decide
    constructor
    · rintro ⟨hk, hno⟩
      rw [hC] at hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
      rcases (by decide : ∀ j ∈ e5 4, j = 0 ∨ j = 1) j hj with rfl | rfl
      · refine absurd ⟨_, (cl1 F _).2 (e5_ed 3), hearly, ?_⟩ hno
        rw [hC, ← Finset.map_erase, Finset.map_subset_map]; decide
      · rfl
    · rintro rfl
      refine ⟨by rw [hC]; exact Finset.mem_map_of_mem _ (by decide), ?_⟩
      rintro ⟨C', hC', hl, hsub⟩
      obtain ⟨s, hs, rfl⟩ := (cl1' F C').1 hC'
      rw [hC, ← Finset.map_erase, Finset.map_subset_map] at hsub
      rcases (by decide : ∀ s ∈ ed5, (e5 4).erase 1 ⊆ s → s = e5 4 ∨ s = e5 1) s hs hsub with rfl | rfl
      · rw [← hC] at hl; exact hasy _ _ hl hl
      · refine hasy _ _ hl (hlt _ _ hCl hC' ?_)
        rw [hC, hpos, hpos]; decide
  · rw [h1, hgam]; exact fun h => absurd ((wd_bij F).1 h) (by decide)
  · rw [h1, hgam, show (wd6 cs a b 4)⁻¹ = wd6 cs a b 3 from wd_inv F 4]; exact fun h => absurd ((wd_bij F).1 h) (by decide)

end HXREM1Tab

end PartQ

section PartR

open F1 F16 FUSS P1OF

namespace REM1

/-- The complex `K` has the empty face, `v` vertices and `e` faces of two vertices, and no other face. -/
def Nums {V : Type} (K : Finset (Finset V)) (v e : ℕ) : Prop :=
  (∀ s ∈ K, s.card ≤ 2) ∧ {s | s ∈ K ∧ s.card = 0}.ncard = 1 ∧ {s | s ∈ K ∧ s.card = 1}.ncard = v ∧ {s | s ∈ K ∧ s.card = 2}.ncard = e

/-- the numbers of the faces of the complexes of type `A₂`: `1, 24, 72` and `1, 18, 42` (positive part) at `m = 2`,
`1, 15, 30` and `1, 9, 12` (positive part) at `m = 1`. -/
def FNUM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), Fintype.card B = 2 → (∀ i j : B, i ≠ j → M i j = 3) →
      Nums (cpfL cs χ 2) 24 72 ∧ Nums (P1T51B.cpfPos cs χ 2) 18 42 ∧ Nums (cpfL cs χ 1) 15 30 ∧ Nums (P1T51B.cpfPos cs χ 1) 9 12

end REM1

namespace HXREM1Aux

theorem nums_of_h {V : Type} (K : Finset (Finset V)) (a b : ℕ) (hK : ∀ s ∈ K, s.card ≤ 2)
    (h : P1OD3.hX K 2 = 1 + Polynomial.C (a : ℤ) * Polynomial.X + Polynomial.C (b : ℤ) * Polynomial.X ^ 2) :
    REM1.Nums K (a + 2) (1 + a + b) := by
  classical
  have ev : ∀ x : ℤ, ∑ s ∈ K, x ^ s.card * (1 - x) ^ (2 - s.card) = 1 + a * x + b * x ^ 2 := fun x => by
    have := congrArg (Polynomial.evalRingHom x) h
    simpa [P1OD3.hX, map_sum] using this
  have sp : ∀ x : ℤ, ∑ s ∈ K, x ^ s.card * (1 - x) ^ (2 - s.card) =
      ((K.filter fun s => s.card = 0).card : ℤ) * (1 - x) ^ 2 + ((K.filter fun s => s.card = 1).card : ℤ) * (x * (1 - x)) +
        ((K.filter fun s => s.card = 2).card : ℤ) * x ^ 2 := fun x => by
    simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h2 := hK s hs
    interval_cases hc : s.card <;> simp
  have e0 := (sp 0).symm.trans (ev 0)
  have e1 := (sp 1).symm.trans (ev 1)
  have e2 := (sp 2).symm.trans (ev 2)
  have cv : ∀ k, {s | s ∈ K ∧ s.card = k}.ncard = (K.filter fun s => s.card = k).card := fun k => by
    rw [← Set.ncard_coe_finset]; congr 1; ext s; simp
  have c0 := cv 0; have c1 := cv 1; have c2 := cv 2
  generalize (K.filter fun s => s.card = 0).card = n0 at e0 e1 e2 c0
  generalize (K.filter fun s => s.card = 1).card = n1 at e0 e1 e2 c1
  generalize (K.filter fun s => s.card = 2).card = n2 at e0 e1 e2 c2
  refine ⟨hK, ?_, ?_, ?_⟩
  · rw [c0]; omega
  · rw [c1]; omega
  · rw [c2]; omega

theorem irr3 {B : Type} [Fintype B] {M : CoxeterMatrix B} (h2 : Fintype.card B = 2) (hm : ∀ i j : B, i ≠ j → M i j = 3) : IsIrreducible M := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  refine ⟨inferInstance, ⟨fun i j => ?_⟩⟩
  by_cases h : i = j
  · subst j; exact ⟨SimpleGraph.Walk.nil⟩
  · have ha : (coxeterGraph M).Adj i j := ⟨h, Or.inl (by
      change M i j ≠ 2
      rw [hm i j h]
      decide)⟩
    exact ha.reachable

theorem face_le {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hi : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (h2 : Fintype.card B = 2) :
    (∀ s ∈ cpfL cs χ m, s.card ≤ 2) ∧ ∀ s ∈ P1T51B.cpfPos cs χ m, s.card ≤ 2 := by
  classical
  have key : ∀ f ∈ gammaP χ m, ∀ w : W, (pf χ f w).card ≤ 2 := fun f hf w => by
    obtain ⟨C, hC, hfC⟩ := (P1SEC2.unitProof_P1SEC2.2.1 B W M cs hi χ m hm).2.2.2.1 f hf
    have h1 : f.card ≤ 2 := (Finset.card_le_card hfC).trans (by rw [hC.2, h2])
    refine le_trans ?_ h1
    unfold pf
    exact @Finset.card_image_le _ _ _ _ (_)
  constructor
  · intro s hs
    unfold cpfL at hs
    obtain ⟨p, hp, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).mp hs
    exact key _ (Finset.mem_product.mp hp).1 _
  · intro s hs
    unfold P1T51B.cpfPos at hs
    obtain ⟨p, hp, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).mp hs
    exact key _ (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1 _

theorem fnum : REM1.FNUM := by
  classical
  intro B W _ _ M _ _ cs χ h2 h3
  have hi := irr3 h2 h3
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨-, -, a1, a2⟩ := P1EX22.unitProof_P1EX22 B W M cs χ h2 h3
  obtain ⟨ρ, hρ⟩ := labOrd_exists cs χ 1
  obtain ⟨ρ', hρ'⟩ := labOrd_exists cs (P1T51B.swapC χ) 1
  obtain ⟨-, -, -, h⟩ := P7TAB1.unitProof_P7TAB1 B W M cs χ h2 h3
  obtain ⟨-, -, -, b1, b2⟩ := h ρ hρ ρ' hρ'
  have f2 := face_le hi χ 2 (by norm_num) h2
  have f1 := face_le hi χ 1 le_rfl h2
  exact ⟨nums_of_h _ 22 49 f2.1 (by simpa using a1), nums_of_h _ 16 25 f2.2 (by simpa using a2),
    nums_of_h _ 13 16 f1.1 (by simpa using b1), nums_of_h _ 7 4 f1.2 (by simpa using b2)⟩

end HXREM1Aux

end PartR

section PartS

open F1 F16 FUSS P1OF

namespace REM1

/-- for a product `W = W_1 × ⋯ × W_r` with components `cs i`, acting on the product of the spaces component by component, let `f = f_1 ∪ ⋯ ∪ f_r` be a face and `p i`
the product of the reflections of `f_i` in an order that the printed definition asks for.  The pointwise stabiliser of the fixed space of `c_K p c_J`, `p = (p i)`, is the
product of the groups `W_i(f_i)`. -/
def WPROD : Prop :=
  ∀ (r : ℕ) (B W : Fin r → Type) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (M : ∀ i, CoxeterMatrix (B i)) [∀ i, Group (W i)]
    [∀ i, Finite (W i)] (cs : ∀ i, CoxeterSystem (M i) (W i)), (∀ i, IsIrreducible (M i)) → ∀ (χ : ∀ i, Bicolouring (cs i)) (m : ℕ), 1 ≤ m →
    ∀ f : ∀ i, Finset ((B i →₀ ℝ) × ℕ), (∀ i, f i ∈ gammaP (χ i) m) → ∀ p : ∀ i, W i, (∀ i, P1SEC2.IsDJVProduct (cs i) (χ i) (f i) (p i)) →
    ∀ g : ∀ i, W i,
      (∀ v : ∀ i, B i →₀ ℝ, (∀ i, CoxeterSystem.geometricRepresentation (cs i) ((χ i).prod false * p i * (χ i).prod true) (v i) = v i) →
        ∀ i, CoxeterSystem.geometricRepresentation (cs i) (g i) (v i) = v i) ↔ ∀ i, g i ∈ P1C53B.WF (cs i) (χ i) (f i)

end REM1

namespace HXREM1Aux

theorem wprod : REM1.WPROD := by
  classical
  intro r B W _ _ M _ _ cs hi χ m hm f hf p hp g
  have key : ∀ i, g i ∈ P1C53B.WF (cs i) (χ i) (f i) ↔
      ∀ x, CoxeterSystem.geometricRepresentation (cs i) ((χ i).prod false * p i * (χ i).prod true) x = x →
        CoxeterSystem.geometricRepresentation (cs i) (g i) x = x := fun i => by
    obtain ⟨ρ, hρ⟩ := labOrd_exists (cs i) (χ i) m
    have h := ((((P1SEC2.unitProof_P1SEC2.2.2.2 (B i) (W i) (M i) (cs i) (hi i) (χ i) m hm ρ hρ).2.2.1 (f i) (hf i)).2 (p i) (hp i)).2 (g i))
    refine h.trans (forall_congr' fun x => imp_congr ?_ Iff.rfl)
    simp [PRINTBR.fixSp, sub_eq_zero]
  constructor
  · intro h i
    refine (key i).2 fun x hx => ?_
    have := h (Function.update (fun _ => 0) i x) (fun j => ?_) i
    · simpa using this
    · by_cases hj : j = i
      · subst hj; simpa using hx
      · simp [Function.update_of_ne hj]
  · intro h v hv i
    exact (key i).1 (h i) _ (hv i)

end HXREM1Aux

end PartS

section PartT

open F1 F16 FUSS P1OF

namespace REM1

/-- of two clusters that differ in one label the one with the smaller label comes first. -/
def EXCH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ), IsLabOrd cs χ m ρ → ∀ C C', IsCl χ m C → IsCl χ m C' → ∀ k ∈ C, ∀ l ∈ C', k ≠ l → C.erase k = C'.erase l →
      (lexLt ρ C' C ↔ ρ l < ρ k)

/-- `W_f = W_{X_f}`, the pointwise stabiliser of the span `X_f` of the `λ(a)`, `a ∈ f`. -/
def WFXF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ f ∈ gammaP χ m, ∀ g : W,
      g ∈ P1C53B.WF cs χ f ↔ ∀ x ∈ P1SEC2.XF χ f, CoxeterSystem.geometricRepresentation cs g x = x

/-- the half-step is a bijection of the labels; the labels of the positions `m h` and `m h + 1` of the colouring `(K, J)` are the images of the
negative labels. -/
def NEGIM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      Set.BijOn (P1T51B.H χ m) ↑(labelsM cs m) ↑(labelsM cs m) ∧
      ∀ b ∈ labelsM cs m, (pos (P1T51B.swapC χ) m b = m * χ.order ∨ pos (P1T51B.swapC χ) m b = m * χ.order + 1) ↔
        ∃ a ∈ labelsM cs m, a.1 ∉ positiveRoots cs ∧ P1T51B.H χ m a = b

/-- the restriction face of the facet `[{θ, α₂}, w]` of the positive part in type `A₂`, `m = 1`, contains the vertex of `α₂`, and it contains the
vertex of `θ` if and only if `w c_K θ = w α₁ < 0`. -/
def THETA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B), IsA2 χ a b →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) 1 ρ →
      let C : Finset ((B →₀ ℝ) × ℕ) := {(simpleRoot a + simpleRoot b, 1), (simpleRoot b, 1)}
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot a + simpleRoot b) = simpleRoot a ∧
      ∀ w : W, (simpleRoot b, 1) ∈ P1T51BT.Tplus cs χ 1 ρ C w ∧
        ((simpleRoot a + simpleRoot b, 1) ∈ P1T51BT.Tplus cs χ 1 ρ C w ↔
          IsNegRoot cs (CoxeterSystem.geometricRepresentation cs w (simpleRoot a)))

/-- a monic integer polynomial of degree `d` whose sign for `t < 0` is `(-1)^d` and that has `d - 1` different integer roots is a product
of `d` factors `t - b_i` with natural numbers `b_i`; and `χ(A^X, t)` is monic of degree `d = dim X` with this sign, so the theorem holds for `X` if
`χ(A^X, t)` has `d - 1` different integer roots. -/
def ROOTS : Prop :=
  (∀ (p : Polynomial ℤ) (d : ℕ), p.Monic → p.natDegree = d → (∀ t < 0, 0 < (-1) ^ d * p.eval t) →
    ∀ S : Finset ℤ, d ≤ S.card + 1 → (∀ s ∈ S, p.eval s = 0) →
      ∃ b : Fin d → ℕ, p = ∏ i, (Polynomial.X - Polynomial.C (b i : ℤ))) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X →
      (∃ p : Polynomial ℤ, (∀ t, p.eval t = P2T1.chiX cs μ X t) ∧ p.Monic ∧ p.natDegree = Module.finrank ℝ X ∧
        ∀ t < 0, 0 < (-1) ^ Module.finrank ℝ X * p.eval t) ∧
      ∀ S : Finset ℤ, Module.finrank ℝ X ≤ S.card + 1 → (∀ s ∈ S, P2T1.chiX cs μ X s = 0) →
        ∃ b : Fin (Module.finrank ℝ X) → ℕ, ∀ t, P2T1.chiX cs μ X t = ∏ i, (t - (b i : ℤ))

/-- the flat `X₀` of `S₄`: the Coxeter number `h`, the order of `γ`, is `4`; `X₀` has dimension 1; and a flat of dimension 1 has the weight
`∏ (m h + 1 - b_i) = m h` in the sum over the flats, so `X₀` has the weight `4 m`. -/
def XZERO : Prop :=
  (∀ γ : Equiv.Perm (Fin 4), γ = Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 2 3) ∨ γ = Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 → orderOf γ = 4) ∧
  (∃ L : Submodule ℝ (Fin 4 → ℝ), (L : Set (Fin 4 → ℝ)) = {x | ∑ i, x i = 0 ∧ x 0 = x 3 ∧ x 1 = x 2} ∧ Module.finrank ℝ L = 1) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b →
      ∀ X, P2T1.IsFlat cs X → Module.finrank ℝ X = 1 → ∀ m h : ℕ, ∏ i, ((m : ℤ) * h + 1 - b X i) = m * h

end REM1

namespace HXREM1Aux

theorem exchC : REM1.EXCH := by
  classical
  intro B W _ _ M _ _ cs χ m ρ hρ C C' hC hC' k hk l hl hkl he
  have e1 : insert k (C.erase k) = C := Finset.insert_erase hk
  have e2 : insert l (C.erase k) = C' := by rw [he]; exact Finset.insert_erase hl
  have hlS : l ∉ C.erase k := by rw [he]; exact Finset.notMem_erase l C'
  have hkS : k ∉ C.erase k := Finset.notMem_erase k C
  have hsub : ∀ u ∈ insert l (insert k (C.erase k)), u ∈ labelsM cs m := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact HXP1T51BAux.P1MIN3.cl_sub_labels hC' hl
    · rw [e1] at hu; exact HXP1T51BAux.P1MIN3.cl_sub_labels hC hu
  have hinj : Set.InjOn ρ ↑(insert l (insert k (C.erase k))) := hρ.1.mono fun u hu => hsub u hu
  have hinj' : Set.InjOn ρ ↑(insert k (insert l (C.erase k))) := by rwa [Finset.insert_comm]
  have ex : ∀ u v, u ∉ C.erase k → v ∉ C.erase k → Set.InjOn ρ ↑(insert u (insert v (C.erase k))) → ρ u < ρ v →
      lexLt ρ (insert u (C.erase k)) (insert v (C.erase k)) := by
    intro u v hu hv hi h
    have := P1F3R.lexLt_exchange ρ (C.erase k) u v hu hv (by convert hi) h
    convert this
  constructor
  · intro h
    by_contra hlt
    have hne : ρ l ≠ ρ k := fun h => hkl (hinj (by simp) (by simp) h).symm
    have h' := ex k l hkS hlS hinj' (by omega)
    rw [e1, e2] at h'
    exact HXP1T51BAux.P1MIN3.lexLt_asymm ρ _ _ h h'
  · intro h
    have h' := ex l k hlS hkS hinj h
    rwa [e1, e2] at h'

theorem wfxf : REM1.WFXF := by
  intro B W _ _ M _ _ cs hirr χ m hm f hf g
  obtain ⟨_, _, _, _, h5⟩ := P1SEC2.unitProof_P1SEC2.2.2.1 B W M cs hirr χ m hm
  exact (h5 f hf g).1

theorem negIm : REM1.NEGIM := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm
  obtain ⟨hbij, _⟩ := P1SEC2.unitProof_P1SEC2.1 B W M cs hirr χ m hm
  obtain ⟨h1, _⟩ := goodC B W M cs hirr χ m hm
  refine ⟨hbij, fun b hb => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := hbij.surjOn (Finset.mem_coe.2 hb)
    refine ⟨a, Finset.mem_coe.1 ha, fun hp => ?_, rfl⟩
    have := (h1 a (Finset.mem_coe.1 ha)).1.1 hp
    omega
  · rintro ⟨a, ha, hp, rfl⟩
    exact (h1 a ha).2.1 hp

theorem rootCrit (p : Polynomial ℤ) (d : ℕ) (hp : p.Monic) (hd : p.natDegree = d) (hs : ∀ t < 0, 0 < (-1) ^ d * p.eval t)
    (S : Finset ℤ) (hS : d ≤ S.card + 1) (h0 : ∀ s ∈ S, p.eval s = 0) : ∃ b : Fin d → ℕ, p = ∏ i, (Polynomial.X - Polynomial.C (b i : ℤ)) := by
  classical
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro s hsS
    exact (Polynomial.mem_roots hp.ne_zero).2 (h0 s hsS)
  have hc1 : S.card ≤ p.roots.card := Multiset.card_le_card hle
  obtain ⟨q, hq, hdeg, hq0⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul p
  have hmq : q.Monic := by
    have hm : ((p.roots.map fun a => Polynomial.X - Polynomial.C a).prod).Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
    exact hm.of_mul_monic_left (by rw [hq]; exact hp)
  have hq1 : q.natDegree = 0 := by
    by_contra hne
    have h1 : q.natDegree = 1 := by omega
    have hlin : q = Polynomial.X + Polynomial.C (q.coeff 0) := by
      have := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : q.natDegree ≤ 1)
      have hl : q.coeff 1 = 1 := by rw [← h1]; exact hmq
      rwa [hl, Polynomial.C_1, one_mul] at this
    have : -q.coeff 0 ∈ q.roots := by
      rw [Polynomial.mem_roots hmq.ne_zero, Polynomial.IsRoot.def, hlin]; simp
    rw [hq0] at this
    exact absurd this (Multiset.notMem_zero _)
  have hq2 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq1]
    have : q.coeff 0 = 1 := by rw [← hq1]; exact hmq
    rw [this, Polynomial.C_1]
  rw [hq2, mul_one] at hq
  have hcard : p.roots.card = d := by omega
  have hnn : ∀ r ∈ p.roots, 0 ≤ r := by
    intro r hr
    by_contra hneg
    have h1 := hs r (not_le.1 hneg)
    rw [(Polynomial.mem_roots hp.ne_zero).1 hr] at h1
    simp at h1
  obtain ⟨l, hl⟩ : ∃ l : List ℤ, (l : Multiset ℤ) = p.roots := ⟨p.roots.toList, Multiset.coe_toList _⟩
  have hlen : l.length = d := by rw [← hcard, ← hl]; rfl
  subst hlen
  refine ⟨fun i => (l.get i).toNat, ?_⟩
  have hb : ∀ i : Fin l.length, (((l.get i).toNat : ℕ) : ℤ) = l.get i := fun i =>
    Int.toNat_of_nonneg (hnn _ (by rw [← hl]; exact Multiset.mem_coe.2 (List.get_mem l i)))
  simp only [hb]
  rw [← hq, ← hl, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map l fun a => Polynomial.X - Polynomial.C a).symm

theorem rootsC : REM1.ROOTS := by
  classical
  refine ⟨rootCrit, fun B W _ _ M _ _ _ cs hirr μ hμ X hX => ?_⟩
  suffices h : ∃ p : Polynomial ℤ, (∀ t, p.eval t = P2T1.chiX cs μ X t) ∧ p.Monic ∧ p.natDegree = Module.finrank ℝ X ∧
      ∀ t < 0, 0 < (-1) ^ Module.finrank ℝ X * p.eval t by
    refine ⟨h, fun S hS h0 => ?_⟩
    obtain ⟨p, hp1, hp2, hp3, hp4⟩ := h
    obtain ⟨b, hb⟩ := rootCrit p _ hp2 hp3 hp4 S hS fun s hs => by rw [hp1]; exact h0 s hs
    refine ⟨b, fun t => ?_⟩
    rw [← hp1, hb, Polynomial.eval_prod]; simp
  obtain ⟨e, he⟩ := L93PROD.fact53 B W M cs hirr μ hμ X hX
  have hev : ∀ t, (∏ i, (Polynomial.X - Polynomial.C (e i : ℤ))).eval t = P2T1.chiX cs μ X t := fun t => by
    rw [Polynomial.eval_prod, he]; simp
  refine ⟨∏ i, (Polynomial.X - Polynomial.C (e i : ℤ)), hev, Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _, ?_, fun t ht => ?_⟩
  · rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _, Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C _]; simp
  · rw [hev]; exact appC.2.1 B W M cs hirr μ hμ X hX t ht

theorem xzero : REM1.XZERO := by
  classical
  refine ⟨?_, ?_, fun B W _ _ M _ _ _ cs μ hμ b hb X hX h1 m h => ?_⟩
  · intro γ hγ
    have h4 : γ ^ 4 = 1 := by rcases hγ with rfl | rfl <;> decide
    have h2 : γ ^ 2 ≠ 1 := by rcases hγ with rfl | rfl <;> decide
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
  · refine ⟨Submodule.span ℝ {![1, -1, -1, 1]}, ?_, finrank_span_singleton (by intro h; have := congrFun h 0; simp at this)⟩
    ext x
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩; simp [Fin.sum_univ_four]
    · rintro ⟨hs, h03, h12⟩
      refine ⟨x 0, ?_⟩
      rw [Fin.sum_univ_four] at hs
      ext i
      fin_cases i <;> simp <;> linarith
  · have e := hb X hX ((m : ℤ) * h + 1)
    rw [(appC.1 B W M cs μ hμ X hX).2.1 h1] at e
    rw [← e]; ring

end HXREM1Aux

namespace HXREM1Tab

set_option linter.unusedSectionVars false

open private HXP1EX22Aux.OrderedNodes HXP1EX22Aux.OrderedNodes.mk HXP1EX22Aux.colour_prods HXP1EX22Aux.reflect_b HXP1EX22Aux.point
  HXP1EX22Aux.point_a from Library.Steps.P1ex22

theorem thetaC : REM1.THETA := by
  classical
  intro B W _ _ M _ _ cs χ a b hA ρ hρ C
  obtain ⟨_, _, ⟨_, hHθ, hH2⟩, _, _, _, ⟨hD, hw1, _⟩, _⟩ := kjexC B W M cs χ a b hA ρ hρ
  let F : HXP1EX22Aux.OrderedNodes χ := HXP1EX22Aux.OrderedNodes.mk a b hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2
  have hθ : CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot a + simpleRoot b) = simpleRoot a := by
    rw [(HXP1EX22Aux.colour_prods F).2]
    have e : simpleRoot a + simpleRoot b = HXP1EX22Aux.point F (1, 1) := rt5_eq F 2
    rw [e, HXP1EX22Aux.reflect_b]
    exact HXP1EX22Aux.point_a F
  let G : Finset ((B →₀ ℝ) × ℕ) := {(simpleRoot b, 1), (simpleRoot a + simpleRoot b, 1)}
  have him : ∀ d : DecidableEq ((B →₀ ℝ) × ℕ), @Finset.image _ _ d (P1T51B.H χ 1) C = G := by
    intro d
    ext x
    simp only [C, G, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl hHθ
      · exact Or.inr hH2
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, hHθ⟩
      · exact ⟨_, Or.inr rfl, hH2⟩
  refine ⟨hθ, fun w => ⟨?_, ?_⟩⟩
  · unfold P1T51BT.Tplus
    rw [HXREM1Aux.memf]
    refine ⟨by simp [C], ?_⟩
    rw [hH2, him, HXREM1Aux.mem_tset]
    left
    have := Finset.mem_singleton_self ((simpleRoot a + simpleRoot b, 1) : (B →₀ ℝ) × ℕ)
    rw [← hD] at this
    convert this
  · unfold P1T51BT.Tplus
    rw [HXREM1Aux.memf, hHθ, him, HXREM1Aux.mem_tset]
    have hne : ((simpleRoot b, 1) : (B →₀ ℝ) × ℕ) ≠ (simpleRoot a + simpleRoot b, 1) := by
      intro h
      have := DFunLike.congr_fun (congrArg Prod.fst h) a
      simp [simpleRoot] at this
    have hnd : ((simpleRoot b, 1) : (B →₀ ℝ) × ℕ) ∉ Dset (P1T51B.swapC χ) 1 ρ G := by
      intro h
      have h' : ((simpleRoot b, 1) : (B →₀ ℝ) × ℕ) ∈ ({(simpleRoot a + simpleRoot b, 1)} : Finset ((B →₀ ℝ) × ℕ)) := by
        rw [← hD]; convert h
      exact hne (Finset.mem_singleton.1 h')
    have hw : wallR cs (lamL (P1T51B.swapC χ)) G (simpleRoot b, 1) = simpleRoot a + simpleRoot b := by
      convert hw1
    rw [hw, HXP1SEC2Aux.act_mul, hθ]
    simp [C, G, hnd]

end HXREM1Tab

end PartT

namespace REM1

/-- all clauses.

Source: a collection of 43 remarks on the labels, the clusters and the flats of a finite reflection
group. The clauses FLAT4 and XZERO are about the symmetric group S_4, so about type A_3, which is
the type of Example 13.6 of the paper on the doubled fan. No clause is a printed sentence of that
example. GRAPHCM is a step towards Question 13.4 and has its own text.

Hand proof: The theorem is the list of the 43 clauses. Each is proved above; the argument in short
is as follows. Order and exchange. FIRST: a first cluster exists; two first clusters would each be
before the other, so it is unique; it has no exchangeable label to an earlier one, so D(C) is empty,
and its walls are the simple roots. PIF: the walls of the first cluster over f outside f are the
roots of Pi(f), and there are n - |f| of them. SLICES: each positive root is in one layer of the
orbit of the bipartite element, and layers are disjoint. TIES: two labels at the same position are
images of two orthogonal simple roots under one element, so their reflections commute and no
exchange is between them; hence D(C) does not depend on the order of ties. COL and FREE: a cluster
without one label has m+1 completions; the first completion is not in D(C), so its position is at
most h. EXCH and INDORD: for two clusters that differ in one label the order is decided by that
label, and at m = 1 by the sign of the wall. NEIGH: the two clusters have the same wall root; equal
signs are impossible, because for a face with prescribed signs the cluster is unique. ORTH: for a in
D(C) before b outside D(C) the form E vanishes in both orders, and (a,b) = E(a,b) + E(b,a) = 0.
Faces and flats. NCFACE: write gamma as a product of the reflections of S and of a shortest word for
the rest. The word has n letters, so E vanishes on ordered pairs of S, and this is compatibility;
the converse and the fixed space are known. NCNOTE: the reflection length of g is the codimension of
its fixed space (Carter); a noncrossing element is determined by its fixed space. FLATS and WFXF:
X_f is the intersection of the mirrors that contain it, W_f is its pointwise stabiliser, and a flat
is the fixed space of its stabiliser, so conjugate stabilisers belong to one orbit of flats. MULTI
and CLCOUNT: the set is divided by the first element of the multichain, or by the noncrossing
element of the cluster, and the known sum over the orbit of X is used. EXPORB: X and wX have the
same characteristic polynomial, so the same roots. WPROD and RJOIN: the statements hold component by
component. Vectors at m = 1. WALLS: a vector is expanded in the vectors lambda(a), a in C, by
pairing with the wall roots, and dually; this gives the coordinates and the rank n - |f|. YMAP: the
map tau exchanges the two vector maps up to a sign. EFORM: lambda changes the sign with the
colouring, the product of one colour is self-adjoint, and it moves lambda to minus the product of
the other colour. UNIQ: some power of the rotation moves a label to a negative simple root, where
the relation is known, and the rotation is injective, so the relation is determined. GOOD and NEGIM:
the half step lowers the position of a label by one and sends the position 0 to the last one; so the
images of the labels with a positive root are those at a position below mh. Polynomials. ROOTS: a
monic polynomial of degree d with d-1 different integer roots has one more linear factor, and the
sign for t < 0 excludes a negative root. APPFACTS: the polynomials of flats of dimension 0, 1 and 2
are computed from the definition of the Moebius function. DESPOL: use v -> v^(-1), and conjugation
by u, which keeps the length. General facts. LIFTREM: two roots orthogonal to the other vectors of a
basis are proportional, so equal if both are positive. FACTS: if a product of k reflections has
reflection length k, the image of g - 1 has dimension k and is in the span of the k roots, so these
are independent. LINKCM: a link of a link is a link. COST2: a face in {u} and in {v} is empty.
Examples. FLAT4 and XZERO: in S_4 all permutations and all flats are listed and checked. TAB2,
PLANE, FIGPOS, TWEX, KJEX, PHI and THETA: in type A_2 the roots, the six group elements and the
clusters are coded by small numbers, and the tables are checked entry by entry; FNUM: the numbers of
vertices and edges follow from the h-vectors of these tables.

Fidelity: The statements were read only as formal statements. They were not compared with a printed
text, because the sentences are not in the present papers. The text above is a list of the
arguments; the steps of the finite tables in type A_2 are in the formal proofs only. -/
def UNIT_REM1 : Prop :=
  FIRST ∧ PIF ∧ SLICES ∧ TIES ∧ COL ∧ FREE ∧ ORTH ∧ NCFACE ∧ NCNOTE ∧ FLATS ∧ MULTI ∧ NEIGH ∧ YMAP ∧ WALLS ∧ GOOD ∧ LIFTREM ∧ GRAPHCM ∧ COST2 ∧ TAB2 ∧ PLANE ∧ FIGPOS ∧ TWEX ∧ KJEX ∧ FACTS ∧ FLAT4 ∧ UNIQ ∧ APPFACTS ∧ EFORM ∧ DESPOL ∧ LINKCM ∧ EXPORB ∧ CLCOUNT ∧ INDORD ∧ PHI ∧ RJOIN ∧ FNUM ∧ WPROD ∧ EXCH ∧ WFXF ∧ NEGIM ∧ THETA ∧ ROOTS ∧ XZERO

theorem unitProof_REM1 : UNIT_REM1 :=
  ⟨HXREM1Aux.firstC, HXREM1Aux.piF, HXREM1Aux.slicesC, HXREM1Aux.tiesC, HXREM1Aux.colC, HXREM1Aux.freeC, HXREM1Aux.orthC, HXREM1Aux.ncface, HXREM1Aux.ncnote, HXREM1Aux.flatsC, HXREM1Aux.multiC, HXREM1Aux.neighC, HXREM1Aux.ymapC, HXREM1Aux.wallsC, HXREM1Aux.goodC, HXREM1Aux.liftC, HXREM1Aux.graphC, HXREM1Aux.cost2, HXREM1Tab.tab2, HXREM1Tab.planeC, HXREM1Tab.figC, HXREM1Tab.twexC, HXREM1Tab.kjexC, HXREM1Aux.factsC, HXREM1Aux.flat4C, HXREM1Aux.uniqC, HXREM1Aux.appC, HXREM1Aux.eformC, HXREM1Aux.despolC, HXREM1Aux.linkCM, HXREM1Aux.expOrb, HXREM1Aux.clCount, HXREM1Aux.indOrd, HXREM1Tab.phiC, HXREM1Aux.rJoin, HXREM1Aux.fnum, HXREM1Aux.wprod, HXREM1Aux.exchC, HXREM1Aux.wfxf, HXREM1Aux.negIm, HXREM1Tab.thetaC, HXREM1Aux.rootsC, HXREM1Aux.xzero⟩

end REM1
