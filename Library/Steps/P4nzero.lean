/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4djz
public import Library.Steps.Sg4br
public import Library.Steps.P4l7
public import Library.Steps.P4p47

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4NZERO

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP UCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- N_F(1) >= 1, both sides, no hypothesis. -/
def NF1 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl), (1 : ℚ) ≤ SG3N.NF Q F 1

/-- (Lambda Sigma)(F, 1) = N_F(1). -/
def SIGN1 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (g : Equiv.Perm (LTJ.Vt Q)), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F 1 y) →
    ∀ φ, LTJ.Induced Q g φ →
      LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) = SG3N.NF Q F 1

/-- Under the classification: where N_F(w) = 0, W is of type A_n, n even, n >= 4, w != 1, w has a real eigenvalue, h is odd,
and w is not an (n+1)-cycle in any symmetric-group model. -/
def NZERO : Prop :=
  UCore.CLASS →
    ∀ (Q : CoxFactor) (F : Refl) (w : Q.G), SG3N.NF Q F w = 0 →
      ¬ Even (orderOf (Q.chi.prod true * Q.chi.prod false)) ∧
      (∃ (μ : ℝ) (x : Q.B →₀ ℝ), x ≠ 0 ∧ grp Q w x = μ • x) ∧
      w ≠ 1 ∧
      ∃ (n : ℕ) (e : Q.B ≃ Fin (TypeName.A n).rank),
        (TypeName.A n).Valid ∧ HasEntries (TypeName.A n) (CoxeterMatrix.reindex e Q.M) ∧ Even n ∧ 4 ≤ n ∧
        ∀ ψ : Q.G ≃* Equiv.Perm (Fin (n + 1)), SG4BR.IsSymModel Q (n + 1) ψ →
          ¬ ((ψ w).IsCycle ∧ (ψ w).support = Finset.univ)

def UNIT_P4NZERO : Prop := NF1 ∧ SIGN1 ∧ NZERO

end P4NZERO

namespace HXP4NZEROAux

open Finset F1 F16 F18 HXRF DIMC RHOP UCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private theorem identityCounts (Q : CoxFactor) : RHOP.nonreal Q 1 = 0 ∧ RHOP.bw Q 1 = 0 := by
  have hlen : PRINTBR.reflLen Q.cs (1 : Q.G) = 0 := by
    unfold PRINTBR.reflLen
    exact Nat.sInf_eq_zero.mpr (Or.inl ⟨[], rfl, by simp, rfl⟩)
  have hp := (COR152.unitProof_C152.2.1 Q 1).2.1
  have hp0 : RHOP.nonreal Q 1 = 0 := by
    rw [mul_one, hlen, Int.natCast_zero, eq_comm, Int.natCast_eq_zero] at hp
    exact hp
  have hb : RHOP.bw Q 1 = 0 := by
    have hz : RHOP.Zs Q 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have horth : bf Q x x = 0 := hx.1.1.2 x (Or.inl (COR152Aux.g_one Q x))
      have hnorm : bf Q x x = 1 := HXDSGNAux.root_norm Q hx.1.1.1
      linarith
    have ho : RHOP.oddComps Q 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro C ⟨b, hb⟩
      have hmem := hb.1.1.1 hb.1.2.1
      simp only [hz, Set.mem_empty_iff_false] at hmem
    simp [RHOP.bw, ho]
  exact ⟨hp0, hb⟩

theorem signAtOne : P4NZERO.SIGN1 := by
  intro Q F g hg φ hφ
  have ht := (((SG3N.unitProof_SG3N.1 Q F 1).2 g hg).2 φ hφ).1.1
  obtain ⟨hp0, hb⟩ := identityCounts Q
  simpa [hp0, hb, HXLTJAux.sg_zero] using ht

theorem oddAndRealOfZero (Q : CoxFactor) (F : Refl) (w : Q.G) (hz : SG3N.NF Q F w = 0) :
    ¬ Even (orderOf (Q.chi.prod true * Q.chi.prod false)) ∧
      ∃ (μ : ℝ) (x : Q.B →₀ ℝ), x ≠ 0 ∧ grp Q w x = μ • x := by
  have hc := P4DJZ.unitProof_P4DJZ.2.2.1 Q F w
  have hodd : ¬ Even (orderOf (Q.chi.prod true * Q.chi.prod false)) := by
    intro he
    obtain ⟨m, hm⟩ := (hc.1 he).1
    have hm0 : (0 : ℤ) = 2 * m + 1 := by exact_mod_cast (hz.symm.trans hm)
    omega
  refine ⟨hodd, ?_⟩
  contrapose! hz
  have h := hc.2.1 hodd (fun μ x hx => by
    by_contra hx0
    exact hz μ x hx0 hx)
  rw [h.1]
  exact one_ne_zero

theorem oddFullCycleNoReal (Q : CoxFactor) {n : ℕ} (hn : Fintype.card Q.B = n)
    (he : Even n) (w : Q.G) (ψ : Q.G ≃* Equiv.Perm (Fin (n + 1)))
    (hψ : SG4BR.IsSymModel Q (n + 1) ψ) (hc : (ψ w).IsCycle)
    (hs : (ψ w).support = Finset.univ) :
    ∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0 := by
  intro μ x hx
  by_contra hx0
  have hcount := HXSG4BRAux.nonreal_eq_cycle_count hψ (ψ w)
  have hcard : (ψ w).support.card = n + 1 := by simp [hs]
  have hct : (ψ w).cycleType = {n + 1} := hc.cycleType.trans (congrArg _ hcard)
  have ho : Odd (n + 1) := he.add_one
  have hno := Nat.not_even_iff_odd.mpr ho
  have hle : SG4BR.le (ψ w) = 0 := by
    unfold SG4BR.le
    rw [hct, Multiset.filter_singleton]
    split
    · contradiction
    · rfl
  have hlo : SG4BR.lo (ψ w) = 1 := by
    unfold SG4BR.lo
    rw [hct, hcard, Multiset.filter_singleton, ite_eq_left ho]
    simp
  rw [ψ.symm_apply_apply, hle, hlo] at hcount
  have hspec := HXRHOPAux.spectral Q w
  rw [hn] at hspec
  have hp : 0 ≤ fixP Q w := by unfold fixP; exact Int.natCast_nonneg _
  have hm : 0 ≤ fixN Q w := by unfold fixN; exact Int.natCast_nonneg _
  have hp0 : fixP Q w = 0 := by omega
  have hm0 : fixN Q w = 0 := by omega
  have hP : LinearMap.ker (grp Q w - LinearMap.id) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    unfold fixP at hp0
    exact_mod_cast hp0
  have hN : LinearMap.ker (grp Q w + LinearMap.id) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    unfold fixN at hm0
    exact_mod_cast hm0
  have hsq := (COR152.unitProof_C152.1 Q w).2
  rw [hP, hN, sup_idem] at hsq
  have hpos := HXP4C66Aux.fixedSquare_finrank_pos Q w μ x hx0 hx
  rw [← hsq] at hpos
  simp at hpos

private theorem noOddOrderOfBranch (Q : CoxFactor) (hodd : Odd Q.chi.order)
    {b : Q.B} (hb : D1.IsBranch Q.M b) : False := by
  have hop := F9.Glue.opp_univ_spec Q.cs
  let e : Q.B ≃ Q.B := hop.1.toPerm _
  have hm : CoxeterMatrix.reindex e Q.M = Q.M := by
    ext i j
    simp only [CoxeterMatrix.reindex_apply]
    have he (x : Q.B) : F9.opp Q.cs Set.univ (e.symm x) = x := e.apply_symm_apply x
    simpa only [he] using (hop.2.2 (e.symm i) (e.symm j)).symm
  have hb' := (HXP4L7Aux.isBranch_reindex_iff Q.M e b).mpr hb
  rw [hm] at hb'
  have heq := (D1.unitProof_D1 Q.B Q.G Q.M Q.cs Q.irr).1.2.1 (e b) b hb' hb
  exact (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.1 hodd b heq

private theorem entryAt (Q : CoxFactor) {T : TypeName} {e : Q.B ≃ Fin T.rank}
    (hE : HasEntries T (CoxeterMatrix.reindex e Q.M)) (i j : Q.B) :
    Q.M i j = T.entry (e i) (e j) := by
  simpa only [CoxeterMatrix.reindex_apply, Equiv.symm_apply_apply] using hE (e i) (e j)

private theorem opposedLabels (Q : CoxFactor) {T : TypeName} {e : Q.B ≃ Fin T.rank}
    (hE : HasEntries T (CoxeterMatrix.reindex e Q.M)) (i j : Fin T.rank) :
    T.entry (e (F9.opp Q.cs Set.univ (e.symm i))) (e (F9.opp Q.cs Set.univ (e.symm j))) =
      T.entry i j := by
  rw [← entryAt Q hE, (F9.Glue.opp_univ_spec Q.cs).2.2, entryAt Q hE]
  simp

private theorem oddLabelCharacters (Q : CoxFactor) {T : TypeName} {e : Q.B ≃ Fin T.rank}
    (hE : HasEntries T (CoxeterMatrix.reindex e Q.M)) (p : Fin T.rank → Bool)
    (hp : ∀ i j, Odd (T.entry i j) → p i = p j) (i : Q.B) :
    p (e (F9.opp Q.cs Set.univ i)) = p (e i) := by
  let f (i : Q.B) : ℤˣ := if p (e i) then -1 else 1
  have hf : Q.M.IsLiftable f := by
    intro i j
    rw [entryAt Q hE]
    rcases Nat.even_or_odd (T.entry (e i) (e j)) with he | ho
    · obtain ⟨k, hk⟩ := he
      rw [hk, ← two_mul, pow_mul]
      cases hi : p (e i) <;> cases hj : p (e j) <;> simp [f, hi, hj]
    · have h := hp (e i) (e j) ho
      cases hi : p (e i) <;> simp [f, hi, ← h]
  let χ : Q.G →* ℤˣ := Q.cs.lift ⟨f, hf⟩
  have hs (j : Q.B) : χ (Q.cs.simple j) = f j := Q.cs.lift_apply_simple hf j
  let l : Q.G := F9.longest Q.cs Set.univ
  have hsq : l * l = 1 := F9.Glue.longest_mul_self Q.cs
  have h : f (F9.opp Q.cs Set.univ i) = f i := by
    rw [← hs, ← (F9.Glue.opp_univ_spec Q.cs).2.1, ← hs]
    change χ (l * Q.cs.simple i * l) = _
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, hsq, map_one, one_mul]
  cases he : p (e (F9.opp Q.cs Set.univ i)) <;> cases hi : p (e i) <;>
    simp [f, he, hi] at h ⊢

private theorem noSwappedEvenEdge (Q : CoxFactor) (hodd : Odd Q.chi.order)
    {T : TypeName} {e : Q.B ≃ Fin T.rank} (hE : HasEntries T (CoxeterMatrix.reindex e Q.M))
    {a b : Fin T.rank} {p : Fin T.rank → Bool} (hp : ∀ i j, Odd (T.entry i j) → p i = p j)
    (hpab : p a ≠ p b)
    (hedge : ∀ i j, T.entry i j = T.entry a b → (i = a ∧ j = b) ∨ (i = b ∧ j = a)) : False := by
  let i := e.symm a
  have ha : e i = a := e.apply_symm_apply a
  have h := hedge _ _ (opposedLabels Q hE a b)
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · have heq : F9.opp Q.cs Set.univ i = i := e.injective (h.trans ha.symm)
    exact (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.1 hodd i heq
  · have heq := oddLabelCharacters Q hE p hp i
    rw [h, ha] at heq
    exact hpab heq.symm

-- Odd Coxeter number forces opposition to swap the colours, hence to move every node.
private theorem oddTypeOfZero (Q : CoxFactor) (F : Refl) (w : Q.G) (hz : SG3N.NF Q F w = 0)
    (hodd : Odd Q.chi.order) (T : TypeName) (e : Q.B ≃ Fin T.rank) (hv : T.Valid)
    (hE : HasEntries T (CoxeterMatrix.reindex e Q.M)) :
    ∃ n : ℕ, T = .A n ∧ Even n ∧ 4 ≤ n := by
  have hcard : Fintype.card Q.B = T.rank := by simpa using Fintype.card_congr e
  have hEven : Even T.rank := hcard ▸ (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.2 hodd
  have notBranch : ∀ j, ¬ D1.IsBranch (CoxeterMatrix.reindex e Q.M) j := by
    intro j hj
    apply noOddOrderOfBranch Q hodd (b := e.symm j)
    apply (HXP4L7Aux.isBranch_reindex_iff Q.M e (e.symm j)).mp
    simpa using hj
  have noDih {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hr : Fintype.card Q.B = 2)
      (hm : ∀ i j : Q.B, i ≠ j → Q.M i j = k) : False := by
    have hpos := (P4P47.unitProof_P4P47 Q k ⟨hr, hk, ho, hm⟩ F).2.2.2.2 w
    rw [hz] at hpos
    exact (lt_irrefl _) hpos
  cases T with
  | A n =>
    change Even n at hEven
    by_cases hn : 4 ≤ n
    · exact ⟨n, rfl, hEven, hn⟩
    change 1 ≤ n at hv
    have hn2 : n = 2 := by rw [Nat.even_iff] at hEven; omega
    subst n
    exfalso
    apply noDih (k := 3) (by decide) (by decide) hcard
    intro i j hij
    rw [entryAt Q hE]
    have h : ∀ a b : Fin 2, a ≠ b → CoxeterMatrix.A 2 a b = 3 := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    exact h _ _ (e.injective.ne hij)
  | I2 k =>
    exfalso
    change 3 ≤ k at hv
    by_cases hk : Odd k
    · apply noDih hv hk hcard
      intro i j hij
      rw [entryAt Q hE]
      exact ite_eq_right (e.injective.ne hij)
    · apply noSwappedEvenEdge Q hodd hE (a := (0 : Fin 2)) (b := (1 : Fin 2))
        (p := fun i : Fin 2 => decide (i = 0))
      · intro i j h
        change Fin 2 at i j
        change Odd (if i = j then 1 else k) at h
        by_cases hij : i = j
        · rw [hij]
        · exact (hk (by simpa [hij] using h)).elim
      · decide
      · intro i j h
        change Fin 2 at i j
        change (if i = j then 1 else k) = k at h
        have hne : i ≠ j := by rintro rfl; simp at h; omega
        have horder : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
          intro i j
          fin_cases i <;> fin_cases j <;> decide
        exact horder i j hne
  | B n =>
    exfalso
    change 2 ≤ n at hv
    let a : Fin n := ⟨n - 1, by omega⟩
    let b : Fin n := ⟨n - 2, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have h4 : CoxeterMatrix.B n a b = 4 := by
      simp [CoxeterMatrix.B, hab, a, b]
    apply noSwappedEvenEdge Q hodd hE (a := a) (b := b) (p := fun i : Fin n => decide (i = a))
    · intro i j h
      change Fin n at i j
      change Odd (CoxeterMatrix.B n i j) at h
      simp only [CoxeterMatrix.B, Matrix.of_apply] at h
      split_ifs at h with hij hlast hadj
      · rw [hij]
      · norm_num at h
      · have hia : i = a ↔ (i : ℕ) = n - 1 :=
          ⟨fun hh => congrArg Fin.val hh, fun hh => Fin.ext (show (i : ℕ) = (a : ℕ) from hh)⟩
        have hja : j = a ↔ (j : ℕ) = n - 1 :=
          ⟨fun hh => congrArg Fin.val hh, fun hh => Fin.ext (show (j : ℕ) = (a : ℕ) from hh)⟩
        have hi := i.isLt
        have hj := j.isLt
        have heq : (i : ℕ) = n - 1 ↔ (j : ℕ) = n - 1 := by omega
        simp [hia, hja, heq]
      · norm_num at h
    · simp [hab.symm]
    · intro i j h
      change Fin n at i j
      change CoxeterMatrix.B n i j = CoxeterMatrix.B n a b at h
      rw [h4] at h
      simp only [CoxeterMatrix.B, Matrix.of_apply] at h
      split_ifs at h with hij hlast <;> try contradiction
      rcases hlast with hlast | hlast
      · exact Or.inl ⟨Fin.ext hlast.1, Fin.ext hlast.2⟩
      · exact Or.inr ⟨Fin.ext hlast.2, Fin.ext hlast.1⟩
  | D n => exact (notBranch _ (HXP4L7Aux.branch_D n hv _ hE)).elim
  | E6 =>
    obtain ⟨b, hb⟩ := HXP4L7Aux.branch_E .E6 (Or.inl rfl) _ hE
    exact (notBranch b hb).elim
  | E7 =>
    obtain ⟨b, hb⟩ := HXP4L7Aux.branch_E .E7 (Or.inr (Or.inl rfl)) _ hE
    exact (notBranch b hb).elim
  | E8 =>
    obtain ⟨b, hb⟩ := HXP4L7Aux.branch_E .E8 (Or.inr (Or.inr rfl)) _ hE
    exact (notBranch b hb).elim
  | F4 =>
    exfalso
    apply noSwappedEvenEdge Q hodd hE (a := (1 : Fin 4)) (b := (2 : Fin 4))
      (p := fun i : Fin 4 => decide (i.val < 2))
    · intro i j
      change Fin 4 at i j
      fin_cases i <;> fin_cases j <;> decide
    · decide
    · intro i j
      change Fin 4 at i j
      change CoxeterMatrix.F₄ i j = 4 → (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      fin_cases i <;> fin_cases j <;> decide
  | H3 => exact ((by decide : ¬ Even 3) hEven).elim
  | H4 =>
    exfalso
    let π (i : Fin 4) := e (F9.opp Q.cs Set.univ (e.symm i))
    have h5 : CoxeterMatrix.H₄ (π 2) (π 3) = 5 := opposedLabels Q hE (2 : Fin 4) (3 : Fin 4)
    have h3 : CoxeterMatrix.H₄ (π 1) (π 2) = 3 := opposedLabels Q hE (1 : Fin 4) (2 : Fin 4)
    have hcases : ∀ i j : Fin 4, CoxeterMatrix.H₄ i j = 5 → (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    rcases hcases _ _ h5 with ⟨h, -⟩ | ⟨h, -⟩
    · apply (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.1 hodd (e.symm (2 : Fin 4))
      exact e.injective (h.trans (e.apply_symm_apply (2 : Fin 4)).symm)
    · rw [h] at h3
      have hn : ∀ i : Fin 4, CoxeterMatrix.H₄ i 3 ≠ 3 := by intro i; fin_cases i <;> decide
      exact hn _ h3

theorem zeroRestriction (hnf : P4NZERO.NF1) : P4NZERO.NZERO := by
  intro hclass Q F w hz
  obtain ⟨ho, hreal⟩ := oddAndRealOfZero Q F w hz
  refine ⟨ho, hreal, ?_, ?_⟩
  · rintro rfl
    have h := hnf Q F
    rw [hz] at h
    exact (by decide : ¬ (1 : ℚ) ≤ 0) h
  · obtain ⟨T, e, hv, hE⟩ := hclass Q.B Q.G Q.M Q.cs Q.irr
    obtain ⟨n, rfl, he, hn⟩ := oddTypeOfZero Q F w hz (Nat.not_even_iff_odd.mp ho) T e hv hE
    refine ⟨n, e, hv, hE, he, hn, fun ψ hψ ⟨hc, hs⟩ => ?_⟩
    have hcard : Fintype.card Q.B = n :=
      (Fintype.card_congr (show Q.B ≃ Fin n from e)).trans (Fintype.card_fin n)
    obtain ⟨μ, x, hx0, hx⟩ := hreal
    exact hx0 (oddFullCycleNoReal Q hcard he w ψ hψ hc hs μ x hx)

private noncomputable def negativeVertex (Q : CoxFactor) (u : Q.G) (i : Q.B) : CPFVtx Q.B :=
  ⟨-simpleRoot i, grp Q u (xv Q.chi (-simpleRoot i))⟩

private noncomputable def negativeAtom (Q : CoxFactor) (u : Q.G) (i : Q.B) : AtomOf (CPFVtx Q.B) :=
  ⟨{negativeVertex Q u i}⟩

open Classical in
private noncomputable def translatedFace (Q : CoxFactor) (F : Refl) (u : Q.G) :
    Finset (AtomOf (CPFVtx Q.B)) :=
  (univ.filter (LTJ.InJ Q F)).image (negativeAtom Q u)

private theorem vertexEqOfAtomEq (Q : CoxFactor) {u v : Q.G} {i j : Q.B}
    (h : negativeAtom Q u i = negativeAtom Q v j) : negativeVertex Q u i = negativeVertex Q v j := by
  have hval : ({negativeVertex Q u i} : Finset (CPFVtx Q.B)) = {negativeVertex Q v j} :=
    congrArg AtomOf.val h
  apply Finset.mem_singleton.mp
  rw [← hval]
  exact Finset.mem_singleton_self _

private theorem indexEqOfAtomEq (Q : CoxFactor) {u v : Q.G} {i j : Q.B}
    (h : negativeAtom Q u i = negativeAtom Q v j) : i = j := by
  have hl : (-simpleRoot i : Q.B →₀ ℝ) = -simpleRoot j :=
    congrArg CPFVtx.root (vertexEqOfAtomEq Q h)
  by_contra hij
  have he := congrArg (fun x : Q.B →₀ ℝ => x i) hl
  simp [F16.simpleRoot, hij] at he

private theorem translatedVertexFixed (Q : CoxFactor) (F : Refl) (u : Q.G) {i : Q.B}
    (hi : LTJ.InJ Q F i) : Tmap Q.chi F 1 (negativeVertex Q u i) = negativeVertex Q u i := by
  classical
  let v := negativeVertex Q u i
  have hv : {v} ∈ cpf Q.cs Q.chi := by
    apply (F16.CpfApi.singleton_mem_cpf Q.cs Q.chi v).mpr
    exact ⟨(F16.CpfApi.mem_aPos Q.cs _).mpr (Or.inr ⟨i, rfl⟩), u, rfl⟩
  have hv' : v ∈ verts (cpf Q.cs Q.chi) := by
    unfold verts
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨{v}, hv, Finset.mem_singleton_self v⟩, hv⟩
  have hact : act Q.cs 1 v = v := by
    change CPFVtx.mk v.root (grp Q 1 v.pt) = v
    rw [COR152Aux.g_one]
  change Fx Q.chi F (act Q.cs 1 v) = v
  rw [hact]
  cases F with
  | S =>
    change Q.chi.colour i = false at hi
    change Sx Q.chi v = v
    rw [F44.sx_eq Q.cs Q.chi v hv', ite_eq_left ⟨i, hi, rfl⟩]
    change CPFVtx.mk (Sphi Q.chi (-simpleRoot i)) v.pt = v
    rw [F51.IsoApiAux4.sphi_negSimple_white Q.chi hi]
    rfl
  | SR =>
    change Q.chi.colour i = true at hi
    change SRx Q.chi v = v
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) v hv').2, ite_eq_left ⟨i, hi, rfl⟩]
    change CPFVtx.mk (Sphi Q.chi (Rphi Q.chi (-simpleRoot i))) v.pt = v
    rw [F51.IsoApiAux4.sphi_rphi_negSimple_black Q.chi hi]
    rfl

private theorem translatedFaceMem (Q : CoxFactor) (F : Refl) (u : Q.G) :
    translatedFace Q F u ∈ Kfw Q.cs Q.chi F 1 := by
  classical
  let J := univ.filter (LTJ.InJ Q F)
  let T := Tmap Q.chi F (1 : Q.G)
  change J.image (negativeAtom Q u) ∈ orbitC (cpf Q.cs Q.chi) T
  apply F16.OrbitApi.mem_orbitC_iff.mpr
  constructor
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_map.mpr
    refine ⟨{negativeVertex Q u i}, F16.OrbitApi.mem_atoms_iff.mpr ?_, rfl⟩
    have hfixed := translatedVertexFixed Q F u (Finset.mem_filter.mp hi).2
    refine ⟨?_, Finset.singleton_nonempty _, by simpa using hfixed, ?_⟩
    · apply (F16.CpfApi.singleton_mem_cpf Q.cs Q.chi _).mpr
      exact ⟨(F16.CpfApi.mem_aPos Q.cs _).mpr (Or.inr ⟨i, rfl⟩), u, rfl⟩
    · intro s _ hs hsne _
      obtain ⟨v, hv⟩ := hsne
      have hv' := Finset.mem_singleton.mp (hs hv)
      exact Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr (hv' ▸ hv))
  · let labels := J.image (fun i => (-simpleRoot i : Q.B →₀ ℝ))
    have hlabels : labels ∈ gammaC Q.chi := by
      apply (F16.CpfApi.mem_gammaC_iff Q.chi labels).mpr
      constructor
      · intro a ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact (F16.CpfApi.mem_aPos Q.cs _).mpr (Or.inr ⟨i, rfl⟩)
      · intro a ha b hb hab
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        have hij : i ≠ j := fun h => hab (congrArg (fun k => -simpleRoot k) h)
        refine ⟨0, i, rfl, ?_⟩
        change (-simpleRoot j : Q.B →₀ ℝ) i = 0
        simp [F16.simpleRoot, hij]
    apply (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mpr
    refine ⟨labels, hlabels, u, fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨-simpleRoot i, Finset.mem_image_of_mem _ hi, (Finset.mem_singleton.mp hv).symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_biUnion.mpr ⟨negativeAtom Q u i, Finset.mem_image_of_mem _ hi,
        Finset.mem_singleton_self _⟩

private theorem translatedRidge (Q : CoxFactor) (F : Refl) (u : Q.G)
    {a : AtomOf (CPFVtx Q.B)} (ha : a ∈ translatedFace Q F u) :
    ∃ v : Q.G, translatedFace Q F v ≠ translatedFace Q F u ∧
      (translatedFace Q F u).erase a ⊆ translatedFace Q F v := by
  classical
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have hi' := (Finset.mem_filter.mp hi).2
  let g : Q.G := match F with
    | .S => 1
    | .SR => Q.chi.prod false
  let t := g * Q.cs.simple i * g⁻¹
  let y (j : Q.B) := xv Q.chi (-simpleRoot j)
  let β := grp Q g (simpleRoot i)
  -- This reflection changes the vertex indexed by i and fixes every other point of the face.
  have hcoeff (j : Q.B) : Q.M.geometricForm β (y j) = (-simpleRoot j : Q.B →₀ ℝ) i / 2 := by
    have h := F44.form_xv Q.cs Q.chi (-simpleRoot j)
    cases F with
    | S =>
      change Q.chi.colour i = false at hi'
      change Q.M.geometricForm (grp Q 1 (simpleRoot i)) (y j) = _
      rw [COR152Aux.g_one]
      exact h.1 i hi'
    | SR =>
      change Q.chi.colour i = true at hi'
      exact h.2 i hi'
  have hact (j : Q.B) : grp Q t (y j) = y j - ((-simpleRoot j : Q.B →₀ ℝ) i) • β := by
    have hscale : 2 * Q.M.geometricForm β (y j) = (-simpleRoot j : Q.B →₀ ℝ) i := by
      rw [hcoeff]; ring
    calc
      grp Q t (y j) = y j - (2 * Q.M.geometricForm β (y j)) • β :=
        F16.Glue.geometricRepresentation_conj_apply Q.cs g i (y j)
      _ = _ := by rw [hscale]
  have hsame (j : Q.B) (hj : j ≠ i) : negativeAtom Q (u * t) j = negativeAtom Q u j := by
    have hj0 : (-simpleRoot j : Q.B →₀ ℝ) i = 0 := by
      simp [F16.simpleRoot, Ne.symm hj]
    have hfix : grp Q (u * t) (y j) = grp Q u (y j) := by
      rw [COR152Aux.g_mul, hact, hj0, zero_smul, sub_zero]
    exact congrArg (fun p => (⟨{⟨-simpleRoot j, p⟩}⟩ : AtomOf (CPFVtx Q.B))) hfix
  have hmove : negativeAtom Q (u * t) i ≠ negativeAtom Q u i := by
    intro h
    have hpt := congrArg CPFVtx.pt (vertexEqOfAtomEq Q h)
    change grp Q (u * t) (y i) = grp Q u (y i) at hpt
    rw [COR152Aux.g_mul] at hpt
    have hfix := F16.Glue.geometricRepresentation_apply_injective Q.cs u hpt
    have hz : ((-simpleRoot i : Q.B →₀ ℝ) i) • β = 0 :=
      sub_eq_self.mp ((hact i).symm.trans hfix)
    have hb : β = 0 := by
      simpa [F16.Glue.simpleRoot_apply_self] using hz
    apply F16.Glue.simpleRoot_ne_zero i
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs g
    change β = grp Q g 0
    rwa [map_zero]
  refine ⟨u * t, ?_, ?_⟩
  · intro h
    have hm : negativeAtom Q (u * t) i ∈ translatedFace Q F (u * t) :=
      Finset.mem_image_of_mem _ hi
    rw [h] at hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have hji : j = i := indexEqOfAtomEq Q hj
    subst j
    exact hmove hj.symm
  · intro b hb
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hb).2
    have hji : j ≠ i := by
      rintro rfl
      exact (Finset.mem_erase.mp hb).1 he.symm
    exact Finset.mem_image.mpr ⟨j, hj, (hsame j hji).trans he⟩

theorem positiveAtOne : P4NZERO.NF1 := by
  intro Q F
  classical
  let K := Kfw Q.cs Q.chi F (1 : Q.G)
  obtain ⟨N, Fc, hsh⟩ := SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F (1 : Q.G)
  let A (k : Fin N) := Fc k
  obtain ⟨hinj, hcard, hgen, hshel⟩ := HXLTJAux.tre_hyps K N Fc hsh
  have h2 : 2 * (dim K + 1) = RHOP.twoR Q F 1 := HXSG3NAux.two_dim CC.unitProof_CC Q F 1
  obtain ⟨hp, hb⟩ := identityCounts Q
  have hrlen := (COR152.unitProof_C152.2.1 Q 1).2.1
  rw [mul_one, hp] at hrlen
  have hrank := COR152.unitProof_C152.2.2.1 Q F 1
  rw [mul_one, hrlen, show corrJ Q F 1 = 0 by simp [corrJ, hb]] at hrank
  have hsize : dim K + 1 = RHOP.sizeJ Q F := by omega
  have honelist (u : Q.G) : ∃ k : Fin N, A k = translatedFace Q F u := by
    obtain ⟨k, hk⟩ := (hgen _).mp (translatedFaceMem Q F u)
    refine ⟨k, (Finset.eq_of_subset_of_card_le hk ?_).symm⟩
    have ht : (translatedFace Q F u).card = (univ.filter (LTJ.InJ Q F)).card :=
      Finset.card_image_of_injective _ (fun _ _ hh => indexEqOfAtomEq Q hh)
    have hc : ((A k).card : ℤ) = (translatedFace Q F u).card := by
      rw [hcard k, hsize, ht]
      exact (HXLTJAux.nJ_eq Q F).symm
    exact_mod_cast hc.le
  let S := (univ : Finset (Fin N)).filter fun k => ∃ u, A k = translatedFace Q F u
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := honelist 1
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, hk⟩⟩
  -- Every ridge of the last translated facet already occurs in an earlier translated facet.
  let k := S.max' hS
  have hk : k ∈ S := S.max'_mem hS
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hk).2
  have hridge (x : AtomOf (CPFVtx Q.B)) (hx : x ∈ A k) :
      ∃ j : Fin N, j < k ∧ (A k).erase x ⊆ A j := by
    rw [hu] at hx
    obtain ⟨v, hv, hv'⟩ := translatedRidge Q F u hx
    obtain ⟨j, hj⟩ := honelist v
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hj⟩
    have hne : j ≠ k := by
      rintro rfl
      exact hv (hj.symm.trans hu)
    refine ⟨j, lt_of_le_of_ne (Finset.le_max' S j hjS) hne, ?_⟩
    rw [hu, hj]
    exact hv'
  have hnew : IsLeast (LCTRE.New A k) (A k) := by
    refine ⟨⟨Finset.Subset.rfl, fun j hj hsub => ?_⟩, ?_⟩
    · have heq : A k = A j := Finset.eq_of_subset_of_card_le hsub (by
        have hc := (hcard j).trans (hcard k).symm
        exact_mod_cast hc.le)
      exact hj.ne (hinj heq.symm)
    · intro τ hτ x hx
      by_contra hnot
      obtain ⟨j, hj, hj'⟩ := hridge x hx
      exact hτ.2 j hj ((Finset.subset_erase.mpr ⟨hτ.1, hnot⟩).trans hj')
  have hpositive : 1 ≤ LCTRE.Nsph A := by
    unfold LCTRE.Nsph
    exact Finset.one_le_card.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩⟩
  have heuler := LCTRE.unitProof_TRE _ N A K (dim K) hsh.1 hinj hcard hgen hshel
  have hr : SG3N.rJ Q F 1 - 1 = dim K := by
    unfold SG3N.rJ
    omega
  unfold SG3N.NF
  rw [hr]
  change (1 : ℚ) ≤ LTJ.sg (dim K) * (LCTRE.rchi K : ℚ)
  rw [heuler, Int.cast_mul, Int.cast_natCast]
  change (1 : ℚ) ≤ LTJ.sg (dim K) * (LTJ.sg (dim K) * (LCTRE.Nsph A : ℚ))
  rw [← mul_assoc, HXLTJAux.sg_sq, one_mul]
  exact_mod_cast hpositive

end HXP4NZEROAux

theorem P4NZERO.unitProof_P4NZERO : P4NZERO.UNIT_P4NZERO := by
  exact ⟨HXP4NZEROAux.positiveAtOne, HXP4NZEROAux.signAtOne,
    HXP4NZEROAux.zeroRestriction HXP4NZEROAux.positiveAtOne⟩
