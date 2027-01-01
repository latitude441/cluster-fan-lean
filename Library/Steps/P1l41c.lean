/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p
public import Library.Steps.Hxfussb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L41C

open F1 F16 FUSS P1OF

/-- The colouring `(K, J)`: the colours exchanged. -/
def swapC {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

open Classical in

noncomputable def H {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  if ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i then a
  else if ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j then (-a.1, m)
  else if ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j then (if a.2 = 1 then (-a.1, 1) else (a.1, a.2 - 1))
  else (CoxeterSystem.geometricRepresentation cs (χ.prod true) a.1, a.2)

open Classical in
/-- `ξ = c_{K \ P}` for a face `f`: the product of the simple reflections of the white nodes `i` (colour `false`) such that
`-α_i` is not the root of a label of `f` (`P` = the white `i` with `-α_i ∈ f`). -/
noncomputable def xiF {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) : W :=
  (Finset.univ.filter (fun i => χ.colour i = false ∧ ∀ a ∈ f, a.1 ≠ -simpleRoot i)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm))

/-- **Lemma 4.1 (c) of the earlier paper on shellings**. -/
def L41C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∀ f ∈ gammaP χ m, ∀ a ∈ f,
        lamL (swapC χ) (H χ m a) = CoxeterSystem.geometricRepresentation cs (xiF χ f) (lamL χ a) ∨
        lamL (swapC χ) (H χ m a) = -(CoxeterSystem.geometricRepresentation cs (xiF χ f) (lamL χ a))

/-- Lemma 4.1 (c) of the earlier paper on shellings. -/
def UNIT_P1L41C : Prop := L41C

end P1L41C

namespace HXP1L41CAux

namespace Compatibility

open F1 F16 F18 HXRF DIMC F16.Glue FUSS
open HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Code

open Classical

variable (Q : CoxFactor) (m : ℕ)

theorem compat_rel (hm : 1 ≤ m) {a b x y : (Q.B →₀ ℝ) × ℕ} (ha : Cod Q m a x) (hb : Cod Q m b y) (hne : a ≠ b) : CompatM Q.chi m a b → Rel Q true x y := by
  have it (n : ℕ) : Cod Q m ((rotM Q.chi m)^[n] a) ((Rc Q m true)^[n] x) ∧ Cod Q m ((rotM Q.chi m)^[n] b) ((Rc Q m true)^[n] y) ∧
      (rotM Q.chi m)^[n] a ≠ (rotM Q.chi m)^[n] b ∧ (Rel Q true x y ↔ Rel Q true ((Rc Q m true)^[n] x) ((Rc Q m true)^[n] y)) := by
    induction n with
    | zero => exact ⟨ha, hb, hne, Iff.rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨cod_rot Q m hm h1, cod_rot Q m hm h2, fun h => h3 (rot_inj Q m h1 h2 h), h4.trans ?_⟩
      exact rc_rel Q m hm (cod_lab Q m h1) (cod_lab Q m h2) fun h => h3 (cod_inj Q m h1 (h ▸ h2))
  have crit (n : ℕ) (i : Q.B) (hn : (rotM Q.chi m)^[n] a = (-simpleRoot i, 1)) : Rel Q true x y ↔ ((rotM Q.chi m)^[n] b).1 i = 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := it n
    rw [h4, cod_root Q m h2]
    have hd : (Rc Q m true)^[n] y ≠ (Rc Q m true)^[n] x := fun h => h3 (cod_inj Q m h1 (h ▸ h2))
    have h1' := h1
    rw [hn] at h1'
    rcases cod_neg Q m h1' with ⟨hi, he⟩ | ⟨hi, he⟩
    · rw [he] at hd ⊢
      exact rel_zero Q m hi (cod_lab Q m h2) hd
    · rw [he] at hd ⊢
      exact rel_last Q m hi (cod_lab Q m h2) hd
  rintro ⟨n, i, h1, h2⟩
  exact (crit n i h1).2 h2

end Code

end Compatibility

open F1 F16 FUSS P1OF P1L41C

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : Bicolouring cs)

omit [Finite W] in
/-- Changing the colouring exchanges its two commuting products. -/
private theorem swapProd (b : Bool) : (swapC χ).prod b = χ.prod (!b) := by
  classical
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases hi : χ.colour i <;> cases b <;> simp [hi]

omit [Finite W] in
private theorem swapRot (m : ℕ) : rotP χ m = rotM (swapC χ) m := by
  have hr : RP χ = Rphi (swapC χ) := by
    funext x
    unfold RP Rphi
    rw [swapProd, swapProd]
    simp [swapC]
  funext a
  unfold rotP rotM
  rw [hr]

private theorem faceCoordinate [DecidableEq B] (hir : IsIrreducible M)
    {m : ℕ} (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m)
    {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ f) (hb : b ∈ f)
    {i : B} (hi : χ.colour i = false) (hbroot : b.1 = -simpleRoot i)
    (hroot : a.1 ≠ -simpleRoot i) : a.1 i = 0 := by
  classical
  let Q : F18.CoxFactor := ⟨B, M, W, cs, swapC χ, hir⟩
  have hcol : Q.chi.colour i = true := by
    change (!χ.colour i) = true
    simp [hi]
  unfold gammaP at hf
  obtain ⟨hlabels, hpairs⟩ := P1FCP.mem_filter_any.mp hf
  have hs := Finset.mem_powerset.mp hlabels
  have hbLabel := hs hb
  unfold labelsM at hbLabel
  have hlast := (P1FCP.mem_filter_any.mp hbLabel).2
  have hbc : b = (-simpleRoot i, 1) := by
    refine Prod.ext hbroot (hlast.resolve_left ?_)
    intro hpos
    exact HXFUSS.neg_not_pos Q i (hbroot ▸ hpos)
  have hne : b ≠ a := fun he => hroot (he ▸ hbroot)
  have hp := hpairs b hb a ha hne
  unfold CompatP at hp
  rw [swapRot] at hp
  have hca := (HXFUSS.mem_labels Q m hm (a := a)).mp (hs ha)
  have hcb : HXFUSS.Cod Q m b (simpleRoot i, 0) :=
    Or.inr (Or.inl ⟨i, hcol, hbc, rfl⟩)
  have hrel := Compatibility.compat_rel Q m hm hcb hca hne hp
  apply (HXFUSS.cod_root Q m hca i).2
  apply (HXFUSS.rel_zero Q m hcol (HXFUSS.cod_lab Q m hca) ?_).1 hrel
  intro he
  exact hne (HXFUSS.cod_inj Q m hcb (he ▸ hca))

omit [Finite W] in
private theorem lamSum (x : B →₀ ℝ) :
    TWU.lamV χ x = ∑ i, (x i * TWU.epsCol χ i) • TWM.fundW M i := by
  unfold TWU.lamV
  exact Finsupp.sum_fintype _ _ (by simp)

omit [Finite W] in
private theorem swapLam (x : B →₀ ℝ) : TWU.lamV (swapC χ) x = -TWU.lamV χ x := by
  rw [lamSum, lamSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : χ.colour i <;> simp [TWU.epsCol, swapC, hi]

omit [Finite W] in
private theorem negLam (x : B →₀ ℝ) : TWU.lamV χ (-x) = -TWU.lamV χ x := by
  rw [lamSum, lamSum, ← Finset.sum_neg_distrib]
  simp

/-- Every product indexed by zero coordinates fixes the label vector. -/
private theorem fixedProduct (x : B →₀ ℝ) (s : Finset B)
    (hc : (s : Set B).Pairwise (Function.onFun Commute cs.simple))
    (hz : ∀ i ∈ s, x i = 0) :
    CoxeterSystem.geometricRepresentation cs (s.noncommProd cs.simple hc) (TWU.lamV χ x) =
      TWU.lamV χ x := by
  apply Finset.noncommProd_induction s cs.simple hc
    (fun g => CoxeterSystem.geometricRepresentation cs g (TWU.lamV χ x) = TWU.lamV χ x)
  · intro g k hg hk
    rw [Glue.geometricRepresentation_mul_apply, hk, hg]
  · exact Glue.geometricRepresentation_one_apply _ _
  · intro i hi
    rw [LD1Aux.simple_action, LD1Aux.lam_pair, hz i hi]
    simp

/-- Omitting zero-coordinate factors from a commuting product preserves its action. -/
private theorem omitFixed (x : B →₀ ℝ) {s t : Finset B}
    (hs : (s : Set B).Pairwise (Function.onFun Commute cs.simple))
    (ht : (t : Set B).Pairwise (Function.onFun Commute cs.simple))
    (hst : s ⊆ t) (hz : ∀ i ∈ t, i ∉ s → x i = 0) :
    CoxeterSystem.geometricRepresentation cs (t.noncommProd cs.simple ht) (TWU.lamV χ x) =
      CoxeterSystem.geometricRepresentation cs (s.noncommProd cs.simple hs) (TWU.lamV χ x) := by
  classical
  have he := Finset.union_sdiff_of_subset hst
  have hc : ((s ∪ (t \ s) : Finset B) : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    rw [he]
    exact ht
  have hprod : t.noncommProd cs.simple ht = (s ∪ (t \ s)).noncommProd cs.simple hc :=
    Finset.noncommProd_congr he.symm (fun _ _ => rfl) _
  rw [hprod, Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff,
    Glue.geometricRepresentation_mul_apply]
  rw [fixedProduct χ x (t \ s) _ (fun i hi =>
    hz i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)]

private theorem xiSimple {f : Finset ((B →₀ ℝ) × ℕ)} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ f)
    {j : B} (hr : a.1 = simpleRoot j ∨ a.1 = -simpleRoot j)
    (hj : χ.colour j = true ∨ a.1 = -simpleRoot j) :
    CoxeterSystem.geometricRepresentation cs (xiF χ f) (TWU.lamV χ a.1) = TWU.lamV χ a.1 := by
  unfold xiF
  apply fixedProduct
  intro i hi
  obtain ⟨hwhite, homit⟩ := (P1FCP.mem_filter_any.mp hi).2
  have hji : j ≠ i := by
    rintro rfl
    rcases hj with hj | hj
    · simp [hj] at hwhite
    · exact homit a ha hj
  rcases hr with hr | hr <;> simp [hr, simpleRoot, hji]

private theorem xiOrdinary [DecidableEq B] (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ f)
    (hw : ¬ ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ a.1) =
      CoxeterSystem.geometricRepresentation cs (xiF χ f) (TWU.lamV χ a.1) := by
  classical
  unfold Bicolouring.prod xiF
  apply omitFixed
  · intro i hi
    exact P1FCP.mem_filter_any.mpr ⟨Finset.mem_univ _, (P1FCP.mem_filter_any.mp hi).2.1⟩
  · intro i hi hcut
    have hwhite := (P1FCP.mem_filter_any.mp hi).2
    by_contra hn
    apply hcut
    refine P1FCP.mem_filter_any.mpr ⟨Finset.mem_univ _, hwhite, ?_⟩
    intro b hb hbr
    exact hn (faceCoordinate χ hir hm hf ha hb hwhite hbr (fun h => hw ⟨i, hwhite, h⟩))

theorem halfStep [DecidableEq B] (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ f) :
    lamL (swapC χ) (H χ m a) = CoxeterSystem.geometricRepresentation cs (xiF χ f) (lamL χ a) ∨
    lamL (swapC χ) (H χ m a) = -(CoxeterSystem.geometricRepresentation cs (xiF χ f) (lamL χ a)) := by
  classical
  unfold lamL H
  split
  · rename_i hw
    obtain ⟨i, _, hr⟩ := hw
    right
    rw [swapLam, xiSimple χ ha (Or.inr hr) (Or.inr hr)]
  · rename_i hw
    split
    · rename_i hb
      obtain ⟨j, hj, hr⟩ := hb
      left
      dsimp only
      rw [swapLam, negLam, neg_neg, xiSimple χ ha (Or.inr hr) (Or.inl hj)]
    · split
      · rename_i hp
        obtain ⟨j, hj, hr⟩ := hp
        rw [xiSimple χ ha (Or.inl hr) (Or.inl hj)]
        split
        · left
          dsimp only
          rw [swapLam, negLam, neg_neg]
        · right
          exact swapLam χ _
      · left
        dsimp only
        have he := LD1Aux.lam_colour cs χ false a.1
        simp only [Bool.not_false] at he
        rw [swapLam, he, neg_neg, xiOrdinary χ hir hm hf ha hw]

end HXP1L41CAux

theorem P1L41C.unitProof_P1L41C : P1L41C.UNIT_P1L41C := by
  intro B W _ _ M _ _ cs hir χ m hm f hf a ha
  exact HXP1L41CAux.halfStep χ hir hm hf ha
