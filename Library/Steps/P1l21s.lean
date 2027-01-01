/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1l41c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L21S

open F1 F16 FUSS P1OF P1L41C

/-- **Lemma 2.1 of the earlier paper on shellings, equation (5) with its sign clause.** -/
def L21S : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∃ ε : (B →₀ ℝ) × ℕ → ℝ,
        (∀ a, ε a = 1 ∨ ε a = -1) ∧
        (∀ a ∈ labelsM cs m, (¬ ∃ i, a.1 = -simpleRoot i) →
          (¬ ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j) → ε a = 1) ∧
        ∀ f ∈ gammaP χ m, ∀ a ∈ f,
          lamL (swapC χ) (H χ m a) = ε a • CoxeterSystem.geometricRepresentation cs (xiF χ f) (lamL χ a)

/-- Lemma 2.1 (sign form) of the earlier paper on shellings. -/
def UNIT_P1L21S : Prop := L21S

end P1L21S

namespace P1L21SAux

open HXP1L41CAux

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

open Classical in
/-- The sign `ε_a` of the proof: `-1` on `-α_i`, `i ∈ K`; `+1` on `-α_j`, `j ∈ J`; on `α_j^k`, `j ∈ J`, `+1` if `k = 1` and
`-1` otherwise; `+1` on every other label. It depends on the colouring and the label only. -/
noncomputable def epsL (a : (B →₀ ℝ) × ℕ) : ℝ :=
  if ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i then -1
  else if ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j then 1
  else if ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j then (if a.2 = 1 then 1 else -1)
  else 1

theorem epsL_pm (a : (B →₀ ℝ) × ℕ) : epsL χ a = 1 ∨ epsL χ a = -1 := by
  classical
  unfold epsL
  split_ifs <;> simp

theorem epsL_ord (a : (B →₀ ℝ) × ℕ) (h1 : ¬ ∃ i, a.1 = -simpleRoot i)
    (h2 : ¬ ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j) : epsL χ a = 1 := by
  classical
  unfold epsL
  rw [if_neg (fun ⟨i, _, h⟩ => h1 ⟨i, h⟩), if_neg (fun ⟨i, _, h⟩ => h1 ⟨i, h⟩), if_neg h2]

theorem halfStepSign [DecidableEq B] (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ f) :
    lamL (swapC χ) (H χ m a) = epsL χ a • CoxeterSystem.geometricRepresentation cs (xiF χ f) (lamL χ a) := by
  classical
  unfold lamL H epsL
  by_cases h1 : ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i
  · rw [if_pos h1, if_pos h1]
    obtain ⟨i, _, hr⟩ := h1
    rw [swapLam, xiSimple χ ha (Or.inr hr) (Or.inr hr), neg_one_smul]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j
    · rw [if_pos h2, if_pos h2]
      obtain ⟨j, hj, hr⟩ := h2
      dsimp only
      rw [swapLam, negLam, neg_neg, xiSimple χ ha (Or.inr hr) (Or.inl hj), one_smul]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j
      · rw [if_pos h3, if_pos h3]
        obtain ⟨j, hj, hr⟩ := h3
        rw [xiSimple χ ha (Or.inl hr) (Or.inl hj)]
        by_cases h4 : a.2 = 1
        · rw [if_pos h4, if_pos h4]
          dsimp only
          rw [swapLam, negLam, neg_neg, one_smul]
        · rw [if_neg h4, if_neg h4]
          dsimp only
          rw [swapLam, neg_one_smul]
      · rw [if_neg h3, if_neg h3]
        dsimp only
        have he := LD1Aux.lam_colour cs χ false a.1
        simp only [Bool.not_false] at he
        rw [swapLam, he, neg_neg, xiOrdinary χ hir hm hf ha h1, one_smul]

end P1L21SAux

theorem P1L21S.unitProof_P1L21S : P1L21S.UNIT_P1L21S := by
  intro B W _ _ M _ _ cs hir χ m hm
  exact ⟨P1L21SAux.epsL χ, P1L21SAux.epsL_pm χ, fun a _ h1 h2 => P1L21SAux.epsL_ord χ a h1 h2,
    fun f hf a ha => P1L21SAux.halfStepSign χ hir hm hf ha⟩
