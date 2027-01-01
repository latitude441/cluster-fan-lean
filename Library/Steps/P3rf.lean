/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Carter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3RF

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `Fix(-w)`: the kernel of `σ(w) + 1`. -/
noncomputable def fixNeg (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + LinearMap.id)

/-- The number of non-real eigenvalues of `w`, with multiplicity (twice `p(w)`). -/
noncomputable def nonreal [Fintype B] (cs : CoxeterSystem M W) (w : W) : ℕ :=
  (((LinearMap.charpoly (CoxeterSystem.geometricRepresentation cs w)).map (algebraMap ℝ ℂ)).roots.filter
    (fun z => z.im ≠ 0)).card

/-- (a) `Fix(w²) = Fix(w) ⊕ Fix(-w)` and `dim Fix(w) + dim Fix(-w) = n - 2 p(w)` (the number of non-real eigenvalues is even). -/
def RFA : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W),
    PRINTBR.fixSp cs (w * w) = PRINTBR.fixSp cs w ⊔ fixNeg cs w ∧ Disjoint (PRINTBR.fixSp cs w) (fixNeg cs w) ∧
    Even (nonreal cs w) ∧
    Module.finrank ℝ (PRINTBR.fixSp cs w) + Module.finrank ℝ (fixNeg cs w) + 2 * (nonreal cs w / 2) = Fintype.card B

/-- (b) `ℓ_T(w²) = 2 p(w)`. -/
def RFB : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W),
    PRINTBR.reflLen cs (w * w) = 2 * (nonreal cs w / 2)

/-- clauses (a) and (b) of the forms of `r_J`, every finite Coxeter system. -/
def UNIT_P3RF : Prop := RFA ∧ RFB

end P3RF

namespace HXP3RFAux

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private theorem mem_fixSp (cs : CoxeterSystem M W) (w : W) (x : B →₀ ℝ) :
    x ∈ PRINTBR.fixSp cs w ↔ CoxeterSystem.geometricRepresentation cs w x = x := by
  simp [PRINTBR.fixSp, sub_eq_zero]

private theorem mem_fixNeg (cs : CoxeterSystem M W) (w : W) (x : B →₀ ℝ) :
    x ∈ P3RF.fixNeg cs w ↔ CoxeterSystem.geometricRepresentation cs w x = -x := by
  simp [P3RF.fixNeg, add_eq_zero_iff_eq_neg]

theorem fixedSquare (cs : CoxeterSystem M W) (w : W) :
    PRINTBR.fixSp cs (w * w) = PRINTBR.fixSp cs w ⊔ P3RF.fixNeg cs w ∧
    Disjoint (PRINTBR.fixSp cs w) (P3RF.fixNeg cs w) := by
  let f := CoxeterSystem.geometricRepresentation cs w
  have hsquare (x : B →₀ ℝ) : CoxeterSystem.geometricRepresentation cs (w * w) x = f (f x) := by
    rw [map_mul, Module.End.mul_apply]
  refine ⟨le_antisymm ?_ (sup_le ?_ ?_), Submodule.disjoint_def.mpr ?_⟩
  · intro x hx
    have hxx : f (f x) = x := (hsquare x).symm.trans ((mem_fixSp cs (w * w) x).mp hx)
    have hplus : (2 : ℝ)⁻¹ • (x + f x) ∈ PRINTBR.fixSp cs w := by
      apply (mem_fixSp cs w _).mpr
      change f ((2 : ℝ)⁻¹ • (x + f x)) = _
      rw [map_smul, map_add, hxx, add_comm (f x) x]
    have hminus : (2 : ℝ)⁻¹ • (x - f x) ∈ P3RF.fixNeg cs w := by
      apply (mem_fixNeg cs w _).mpr
      change f ((2 : ℝ)⁻¹ • (x - f x)) = _
      rw [map_smul, map_sub, hxx, ← smul_neg, neg_sub]
    have hsum : (x + f x) + (x - f x) = (2 : ℝ) • x := by
      rw [two_smul]
      abel
    have hmem := Submodule.add_mem_sup hplus hminus
    rwa [← smul_add, hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hmem
  · intro x hx
    have h : f x = x := (mem_fixSp cs w x).mp hx
    exact (mem_fixSp cs (w * w) x).mpr (by simp only [hsquare, h])
  · intro x hx
    have h : f x = -x := (mem_fixNeg cs w x).mp hx
    exact (mem_fixSp cs (w * w) x).mpr (by simp only [hsquare, h, map_neg, neg_neg])
  · intro x hx hx'
    have heq : x = -x := ((mem_fixSp cs w x).mp hx).symm.trans ((mem_fixNeg cs w x).mp hx')
    have hzero : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact (congrArg (· + x) heq).trans (neg_add_cancel x)
    exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

private theorem evenNonrealRoots (p : Polynomial ℝ) :
    Even (((p.map (algebraMap ℝ ℂ)).roots.filter (fun z => z.im ≠ 0)).card) := by
  classical
  let q := p.map (algebraMap ℝ ℂ)
  have hconj : q.map (starRingEnd ℂ) = q := by
    change (p.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = p.map (algebraMap ℝ ℂ)
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro x
    simp [Complex.coe_algebraMap]
  have hroots : q.roots.map (starRingEnd ℂ) = q.roots := by
    rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      IsAlgClosed.card_roots_eq_natDegree, hconj]
  have hcard : (q.roots.filter (fun z : ℂ => 0 < z.im)).card =
      (q.roots.filter (fun z : ℂ => z.im < 0)).card := by
    calc
      _ = ((q.roots.map (starRingEnd ℂ)).filter (fun z : ℂ => 0 < z.im)).card := by rw [hroots]
      _ = _ := by
        rw [Multiset.filter_map, Multiset.card_map]
        apply congrArg Multiset.card
        apply Multiset.filter_congr
        intro z _
        change 0 < ((starRingEnd ℂ) z).im ↔ z.im < 0
        rw [Complex.conj_im, neg_pos]
  have hsplit : q.roots.filter (fun z : ℂ => 0 < z.im) +
      q.roots.filter (fun z : ℂ => z.im < 0) = q.roots.filter (fun z : ℂ => z.im ≠ 0) := by
    rw [Multiset.filter_add_filter]
    have hor : q.roots.filter (fun z : ℂ => 0 < z.im ∨ z.im < 0) =
        q.roots.filter (fun z : ℂ => z.im ≠ 0) :=
      Multiset.filter_congr (fun z _ => by rw [ne_iff_lt_or_gt, or_comm])
    have hnone : q.roots.filter (fun z : ℂ => 0 < z.im ∧ z.im < 0) = 0 :=
      Multiset.filter_eq_nil.mpr (fun _ _ h => (not_lt_of_ge h.1.le) h.2)
    rw [hor, hnone, add_zero]
  change Even (q.roots.filter (fun z : ℂ => z.im ≠ 0)).card
  refine ⟨(q.roots.filter (fun z : ℂ => 0 < z.im)).card, ?_⟩
  rw [← hsplit, Multiset.card_add, ← hcard]

/-- A finite-order real endomorphism has algebraic and geometric multiplicities equal at its
two possible real eigenvalues. -/
private theorem finiteOrderEigenvalueCount {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : Module.End ℝ V) {k : ℕ} (hk₀ : k ≠ 0) (hk : f ^ k = 1) :
    Module.finrank ℝ (f.eigenspace 1) + Module.finrank ℝ (f.eigenspace (-1)) +
      (((LinearMap.charpoly f).map (algebraMap ℝ ℂ)).roots.filter (fun z => z.im ≠ 0)).card =
      Module.finrank ℝ V := by
  classical
  let p := LinearMap.charpoly f
  let q := p.map (algebraMap ℝ ℂ)
  have hss : f.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ k - 1)
    · simpa only [Polynomial.C_1] using
        (Polynomial.separable_X_pow_sub_C (1 : ℝ) (Nat.cast_ne_zero.mpr hk₀) one_ne_zero).squarefree
    · simp [hk]
  have hfs := Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hss
  have hcount (r : ℝ) : (q.roots.filter (fun z => z = algebraMap ℝ ℂ r)).card =
      Module.finrank ℝ (f.eigenspace r) := by
    rw [Multiset.filter_eq', Multiset.card_replicate, Polynomial.count_roots]
    change (p.map (algebraMap ℝ ℂ)).rootMultiplicity (algebraMap ℝ ℂ r) = _
    rw [← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective,
      ← hfs.maxGenEigenspace_eq_eigenspace r, LinearMap.finrank_maxGenEigenspace_eq]
  have hone := hcount 1
  rw [map_one] at hone
  have hneg := hcount (-1)
  rw [map_neg, map_one] at hneg
  have hreal : ∀ z ∈ q.roots, (¬ z.im ≠ 0) ↔ z = 1 ∨ z = -1 := by
    intro z hz
    constructor
    · intro him
      have hzreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [not_not.mp him])
      have hq : q.IsRoot ((algebraMap ℝ ℂ) z.re) := by
        rw [Complex.coe_algebraMap, ← hzreal]
        exact (Polynomial.mem_roots (Polynomial.map_monic_ne_zero (LinearMap.charpoly_monic f))).mp hz
      have hp : p.IsRoot z.re := (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective).mp hq
      obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f z.re).mpr hp).exists_hasEigenvector
      have hpow := hv.pow_apply k
      rw [hk, Module.End.one_apply] at hpow
      have hzero : (z.re ^ k - 1) • v = 0 := by
        rw [sub_smul, one_smul, ← hpow, sub_self]
      have hpowReal : z.re ^ k = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv.2)
      have habsPow : |z.re| ^ k = 1 := by rw [pow_abs, hpowReal, abs_one]
      have habs := (pow_eq_one_iff_of_nonneg (abs_nonneg z.re) hk₀).mp habsPow
      rcases (abs_eq zero_le_one).mp habs with h | h
      · left
        rw [hzreal, h]
        simp
      · right
        rw [hzreal, h]
        simp
    · rintro (rfl | rfl) <;> simp
  have hsplit := Multiset.filter_add_not (fun z : ℂ => z.im ≠ 0) q.roots
  rw [Multiset.filter_congr hreal] at hsplit
  have hreals : q.roots.filter (fun z : ℂ => z = 1) + q.roots.filter (fun z : ℂ => z = -1) =
      q.roots.filter (fun z : ℂ => z = 1 ∨ z = -1) := by
    rw [Multiset.filter_add_filter]
    have hnone : q.roots.filter (fun z : ℂ => z = 1 ∧ z = -1) = 0 := by
      rw [Multiset.filter_eq_nil]
      rintro z _ ⟨rfl, h⟩
      norm_num [Complex.ext_iff] at h
    rw [hnone, add_zero]
  change _ + _ + (q.roots.filter (fun z : ℂ => z.im ≠ 0)).card = _
  rw [← hone, ← hneg, ← Multiset.card_add, ← Multiset.card_add, hreals, add_comm, hsplit,
    IsAlgClosed.card_roots_eq_natDegree]
  change ((LinearMap.charpoly f).map (algebraMap ℝ ℂ)).natDegree = Module.finrank ℝ V
  rw [Polynomial.natDegree_map, LinearMap.charpoly_natDegree]

theorem clauseA : P3RF.RFA := by
  intro B W _ M _ _ cs w
  let f : Module.End ℝ (B →₀ ℝ) := CoxeterSystem.geometricRepresentation cs w
  have hpow : f ^ orderOf w = 1 := by
    change (CoxeterSystem.geometricRepresentation cs w) ^ orderOf w = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hcount := finiteOrderEigenvalueCount f (orderOf_pos w).ne' hpow
  have hfix : f.eigenspace 1 = PRINTBR.fixSp cs w := by
    ext x
    rw [Module.End.mem_eigenspace_iff, mem_fixSp, one_smul]
  have hneg : f.eigenspace (-1) = P3RF.fixNeg cs w := by
    ext x
    rw [Module.End.mem_eigenspace_iff, mem_fixNeg, neg_one_smul]
  rw [hfix, hneg, Module.finrank_finsupp_self] at hcount
  change Module.finrank ℝ (PRINTBR.fixSp cs w) + Module.finrank ℝ (P3RF.fixNeg cs w) +
    P3RF.nonreal cs w = Fintype.card B at hcount
  have heven : Even (P3RF.nonreal cs w) := evenNonrealRoots (LinearMap.charpoly f)
  obtain ⟨hsquare, hdisjoint⟩ := fixedSquare cs w
  refine ⟨hsquare, hdisjoint, heven, ?_⟩
  obtain ⟨m, hm⟩ := heven
  omega

theorem clauseB (ha : P3RF.RFA) : P3RF.RFB := by
  intro B W _ M _ _ cs w
  obtain ⟨hsquare, hdisjoint, -, hcount⟩ := ha B W M cs w
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (PRINTBR.fixSp cs w) (P3RF.fixNeg cs w)
  rw [hdisjoint.eq_bot, finrank_bot, add_zero, ← hsquare] at hdim
  have hcarter := CARTER.unitProof_CARTER.2.1 B W M cs (w * w)
  omega

end HXP3RFAux

theorem P3RF.unitProof_P3RF : P3RF.UNIT_P3RF := by
  exact ⟨HXP3RFAux.clauseA, HXP3RFAux.clauseB HXP3RFAux.clauseA⟩
