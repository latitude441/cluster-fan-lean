/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base008.Main
public import Mathlib.LinearAlgebra.Basis.SMul

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- Library: SubwordCut.PrefixFrom, SubwordCut.SubwordInequality, SubwordCut.geometricAction
noncomputable section

namespace SubwordCut

open F8 (simpleRoot IsNonneg IsNonpos)
open F8.Bridge
open Module (Basis)

universe u v w

variable {I : Type u} {W : Type v} [Group W] {M : CoxeterMatrix I}

/-- The canonical geometric action in the given simple-root basis. The positive
scales measure the simple roots relative to the canonical roots of square length one. -/
def geometricAction {X : Type w} [AddCommGroup X] [Module ℝ X]
    (cs : CoxeterSystem M W) (a : Basis I ℝ X) (scale : I → ℝˣ) (g : W) (x : X) : X :=
  let e := (a.unitsSMul fun i => (scale i)⁻¹).repr
  e.symm (F8.CoxeterSystem.geometricRepresentation cs g (e x))

/-- The subword inequality in an arbitrary simple-root basis and invariant inner product. -/
def SubwordInequality {X : Type w} [AddCommGroup X] [Module ℝ X]
    (cs : CoxeterSystem M W) (a : Basis I ℝ X) (scale : I → ℝˣ)
    (B : LinearMap.BilinForm ℝ X) : Prop :=
  let act := geometricAction cs a scale
  (∀ i, 0 < (scale i : ℝ)) →
  B.IsSymm →
  (∀ x, x ≠ 0 → 0 < B x x) →
  (∀ g x y, B (act g x) (act g y) = B x y) →
  ∀ U V : List I, ∀ ν : X,
    (∀ P i Q, U = P ++ i :: Q →
      act (cs.wordProd P) (a i) ≠ 0 ∧ ∀ k, 0 ≤ a.repr (act (cs.wordProd P) (a i)) k) →
    V.Sublist U →
    (∀ i, 0 ≤ B ν (a i)) →
    ∀ k, 0 ≤ a.repr (act (cs.wordProd V) ν - act (cs.wordProd U) ν) k

variable (cs : CoxeterSystem M W)

local notation "σ" => F8.CoxeterSystem.geometricRepresentation cs
local notation "β" => F8.CoxeterMatrix.geometricForm M

/-- A root has one sign and is nonzero. -/
theorem root_sign (g : W) (i : I) :
    (IsNonneg (σ g (simpleRoot i)) ∨ IsNonneg (-σ g (simpleRoot i))) ∧
      σ g (simpleRoot i) ≠ 0 := by
  have hm : σ g (simpleRoot i) ∈ F8.roots cs := ⟨g, i, rfl⟩
  refine ⟨?_, root_ne_zero cs hm⟩
  rcases (F8.root_nonneg_or_nonpos cs _ hm).1 with hp | hn
  · exact Or.inl hp
  · exact Or.inr fun k => by
      rw [Finsupp.neg_apply]
      exact neg_nonneg.mpr (hn k)

private theorem pair_nonneg {ν x : I →₀ ℝ}
    (hν : ∀ i, 0 ≤ β ν (simpleRoot i)) (hx : IsNonneg x) : 0 ≤ β ν x := by
  classical
  conv_rhs => rw [← Finsupp.sum_single x]
  rw [map_finsuppSum, Finsupp.sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul]
  exact mul_nonneg (hx i) (hν i)

/-- A first sign change under a simple reflection puts the root on that simple line. -/
private theorem conjugate_of_sign_change (g : W) (i j : I)
    (hp : IsNonneg (σ g (simpleRoot i)))
    (hn : IsNonpos (σ (cs.simple j * g) (simpleRoot i))) :
    g * cs.simple i * g⁻¹ = cs.simple j := by
  classical
  let x := σ g (simpleRoot i)
  have hx : x ∈ F8.roots cs := ⟨g, i, rfl⟩
  have hline : x = x j • simpleRoot j := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [simpleRoot]
    · have he := hn k
      rw [geometricRepresentation_mul_apply, geometricRepresentation_simple_apply,
        Finsupp.sub_apply, Finsupp.smul_apply, F8.Roots.simpleRoot_apply_ne hk, smul_zero,
        sub_zero] at he
      have hz : x k = 0 := le_antisymm he (hp k)
      simp [hz, Finsupp.smul_apply, F8.Roots.simpleRoot_apply_ne hk]
  have hj : x j = 1 := by
    rcases F8.Roots.eq_one_or_eq_neg_one_of_eq_smul cs hx
        (simpleRoot_mem_roots cs j) hline with h | h
    · exact h
    · have hpos : 0 ≤ x j := hp j
      linarith
  have heq : σ g (simpleRoot i) = σ 1 (simpleRoot j) := by
    change x = _
    rw [geometricRepresentation_one_apply, hline, hj, one_smul]
  simpa using F8.conj_eq_of_root_eq cs heq

/-- Scan a selected suffix until the first sign change, and delete its letter.
The conjugated simple reflection is the original reflection transported to
the beginning of the suffix. -/
private theorem exchange_on_sign_change (i : I) (Q : List I) (g : W)
    (hp : IsNonneg (σ g (simpleRoot i)))
    (hn : IsNonpos (σ ((cs.wordProd Q)⁻¹ * g) (simpleRoot i))) :
    ∃ Q' : List I, Q'.Sublist Q ∧
      cs.wordProd Q' = (g * cs.simple i * g⁻¹) * cs.wordProd Q := by
  induction Q generalizing g with
  | nil =>
      exfalso
      have hm : σ g (simpleRoot i) ∈ F8.roots cs := ⟨g, i, rfl⟩
      exact (F8.root_nonneg_or_nonpos cs _ hm).2 ⟨hp, by simpa using hn⟩
  | cons j Q ih =>
      have hm : σ (cs.simple j * g) (simpleRoot i) ∈ F8.roots cs := ⟨_, i, rfl⟩
      rcases (F8.root_nonneg_or_nonpos cs _ hm).1 with hstay | hchange
      · have hfinal : IsNonpos (σ ((cs.wordProd Q)⁻¹ * (cs.simple j * g)) (simpleRoot i)) := by
          simpa only [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, mul_assoc] using hn
        obtain ⟨Q', hsub, heq⟩ := ih (cs.simple j * g) hstay hfinal
        refine ⟨j :: Q', List.Sublist.cons_cons j hsub, ?_⟩
        simp only [cs.wordProd_cons, heq, mul_inv_rev, cs.inv_simple, mul_assoc,
          cs.simple_mul_simple_cancel_left]
      · have heq := conjugate_of_sign_change cs g i j hp hchange
        exact ⟨Q, List.Sublist.cons j (List.Sublist.refl Q),
          by simp [heq, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]⟩

/-- The prefix condition, with the already retained initial product on the left. -/
def PrefixFrom (p : W) (U : List I) : Prop :=
  ∀ P i Q, U = P ++ i :: Q → IsNonneg (σ (p * cs.wordProd P) (simpleRoot i))

private theorem omitted_step (p g : W) (i : I) (ν : I →₀ ℝ)
    (hν : ∀ j, 0 ≤ β ν (simpleRoot j))
    (hp : IsNonneg (σ p (simpleRoot i)))
    (hg : IsNonneg (σ g⁻¹ (simpleRoot i))) :
    IsNonneg (σ (p * g) ν - σ (p * cs.simple i * g) ν) := by
  have hadeq : β (simpleRoot i) (σ g ν) = β ν (σ g⁻¹ (simpleRoot i)) := by
    rw [geometricForm_comm (M := M) (simpleRoot i),
      ← geometricForm_geometricRepresentation cs g ν (σ g⁻¹ (simpleRoot i)),
      geometricRepresentation_apply_inv_apply]
  have hpair : 0 ≤ β (simpleRoot i) (σ g ν) :=
    hadeq.symm ▸ pair_nonneg hν hg
  have hdiff :
      σ (p * g) ν - σ (p * cs.simple i * g) ν =
        (2 * β (simpleRoot i) (σ g ν)) • σ p (simpleRoot i) := by
    rw [mul_assoc, geometricRepresentation_mul_apply cs p g,
      geometricRepresentation_mul_apply cs p (cs.simple i * g),
      geometricRepresentation_mul_apply cs (cs.simple i) g,
      geometricRepresentation_simple_apply, map_sub, map_smul, sub_sub_cancel]
  intro j
  rw [hdiff, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (by norm_num) hpair) (hp j)

/-- Greedily retain a slot whenever the selected element still has a
representation as a subword using that slot. This is lexicographic maximization. -/
theorem subword_from (U V : List I) (p : W) (ν : I →₀ ℝ)
    (hν : ∀ i, 0 ≤ β ν (simpleRoot i))
    (hU : PrefixFrom cs p U) (hV : V.Sublist U) :
    IsNonneg (σ (p * cs.wordProd V) ν - σ (p * cs.wordProd U) ν) := by
  classical
  induction U generalizing p V with
  | nil =>
      have hv : V = [] := List.sublist_nil.mp hV
      subst V
      intro k
      simp
  | cons i U ih =>
      have hp : IsNonneg (σ p (simpleRoot i)) := by
        simpa using hU [] i U rfl
      have htail : PrefixFrom cs (p * cs.simple i) U := by
        intro P j Q he
        have hh : i :: U = (i :: P) ++ j :: Q := by simpa using congrArg (i :: ·) he
        simpa only [cs.wordProd_cons, mul_assoc] using hU (i :: P) j Q hh
      by_cases keep : ∃ Q : List I, Q.Sublist U ∧
          cs.wordProd V = cs.simple i * cs.wordProd Q
      · obtain ⟨Q, hQ, he⟩ := keep
        simpa only [cs.wordProd_cons, he, mul_assoc] using ih Q (p * cs.simple i) htail hQ
      · have hsub : V.Sublist U := by
          cases hV with
          | cons _ h => exact h
          | cons_cons _ h => exact (keep ⟨_, h, cs.wordProd_cons _ _⟩).elim
        have hm : σ (cs.wordProd V)⁻¹ (simpleRoot i) ∈ F8.roots cs := ⟨_, i, rfl⟩
        have hpos : IsNonneg (σ (cs.wordProd V)⁻¹ (simpleRoot i)) := by
          apply (F8.root_nonneg_or_nonpos cs _ hm).1.resolve_right
          intro hneg
          have hi : IsNonneg (σ 1 (simpleRoot i)) := by
            intro k
            rw [geometricRepresentation_one_apply, simpleRoot, Finsupp.single_apply]
            split_ifs <;> norm_num
          obtain ⟨Q, hQ, he⟩ := exchange_on_sign_change cs i V 1 hi (by simpa using hneg)
          have he' : cs.wordProd Q = cs.simple i * cs.wordProd V := by simpa using he
          exact keep ⟨Q, hQ.trans hsub, by simp [he', cs.simple_mul_simple_cancel_left]⟩
        have hfirst := omitted_step cs p (cs.wordProd V) i ν hν hp hpos
        have hlast := ih V (p * cs.simple i) htail hsub
        intro k
        simp only [cs.wordProd_cons, ← mul_assoc, Finsupp.sub_apply] at hfirst hlast ⊢
        exact sub_nonneg.mpr ((sub_nonneg.mp (hlast k)).trans (sub_nonneg.mp (hfirst k)))

/-- Step A in the canonical simple-root coordinates. -/
theorem subword_normalized (U V : List I) (ν : I →₀ ℝ)
    (hU : PrefixFrom cs 1 U) (hV : V.Sublist U)
    (hν : ∀ i, 0 ≤ β ν (simpleRoot i)) :
    IsNonneg (σ (cs.wordProd V) ν - σ (cs.wordProd U) ν) := by
  simpa only [one_mul] using subword_from cs U V 1 ν hν hU hV

/-- Step A for the geometric representation of every finite Coxeter system. -/
theorem subword_inequality [Finite W] {X : Type w} [AddCommGroup X] [Module ℝ X]
    (a : Basis I ℝ X) (scale : I → ℝˣ) (B : LinearMap.BilinForm ℝ X) :
    SubwordInequality cs a scale B := by
  classical
  intro hscale _ hB hinv U V ν hU hV hν
  let b := a.unitsSMul fun i => (scale i)⁻¹
  have hbasis (i : I) : b i = ((scale i : ℝ)⁻¹) • a i := by
    rw [Basis.unitsSMul_apply]
    simp [Units.smul_def]
  have hroot (i : I) : b.repr (a i) = (scale i : ℝ) • simpleRoot i := by
    have he : a i = (scale i : ℝ) • b i := by
      rw [hbasis, smul_smul, mul_inv_cancel₀ (hscale i).ne', one_smul]
    rw [he, map_smul, Basis.repr_self]
    rfl
  have hrepr (x : X) (i : I) : b.repr x i = (scale i : ℝ) * a.repr x i := by
    rw [Basis.repr_unitsSMul, inv_inv]
    rfl
  have hsimple (i : I) :
      geometricAction cs a scale (cs.simple i) (a i) = -(a i) := by
    change b.repr.symm (σ (cs.simple i) (b.repr (a i))) = _
    rw [hroot, map_smul, geometricRepresentation_simple_simpleRoot, smul_neg,
      ← hroot, map_neg, LinearEquiv.symm_apply_apply]
  have hreflection (i : I) :
      geometricAction cs a scale (cs.simple i) ν =
        ν - (2 * β (simpleRoot i) (b.repr ν)) • b i := by
    change b.repr.symm (σ (cs.simple i) (b.repr ν)) = _
    rw [geometricRepresentation_simple_apply, map_sub, map_smul, LinearEquiv.symm_apply_apply]
    congr 1
  have hdom (i : I) : 0 ≤ β (b.repr ν) (simpleRoot i) := by
    have h := hinv (cs.simple i) ν (a i)
    change B (geometricAction cs a scale (cs.simple i) ν)
      (geometricAction cs a scale (cs.simple i) (a i)) = B ν (a i) at h
    rw [hsimple, hreflection, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, map_neg, map_neg] at h
    have hdiag : 0 < B (b i) (a i) := by
      rw [hbasis, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr (hscale i)) (hB _ (a.ne_zero i))
    rw [geometricForm_comm (M := M) (b.repr ν)]
    by_contra! hneg
    have hmul := mul_neg_of_neg_of_pos hneg hdiag
    linarith [hν i]
  have hprefix : PrefixFrom cs 1 U := by
    intro P i Q he k
    rw [one_mul]
    have h := (hU P i Q he).2 k
    have hh := mul_nonneg (hscale k).le h
    rw [← hrepr] at hh
    change 0 ≤ (b.repr (b.repr.symm (σ (cs.wordProd P) (b.repr (a i))))) k at hh
    rw [LinearEquiv.apply_symm_apply, hroot, map_smul, Finsupp.smul_apply, smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right hh (hscale i)
  have hnormal := subword_normalized cs U V (b.repr ν) hprefix hV hdom
  intro k
  apply nonneg_of_mul_nonneg_right _ (hscale k)
  rw [← hrepr, map_sub, Finsupp.sub_apply]
  change 0 ≤
    b.repr (b.repr.symm (σ (cs.wordProd V) (b.repr ν))) k -
      b.repr (b.repr.symm (σ (cs.wordProd U) (b.repr ν))) k
  simpa only [LinearEquiv.apply_symm_apply, Finsupp.sub_apply] using hnormal k

end SubwordCut
