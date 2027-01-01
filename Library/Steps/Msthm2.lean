/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L84cpfc
public import Library.Steps.L85flow
public import Library.Steps.Brg
public import Library.Base039.Restrict
public import Library.Base073.Main
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

--   MSL.IsLast, MSL.wt, MSL.pj, MSL.InP, MSL.Tws, MSL.Am, MSL.vx, MSL.KS, MSL.Kc, MSL.Tm, MSL.Stab, MSL.ps, MSL.pss, MSL.Rel, MSL.Cut, MSL.cap, MSL.lm, MSL.Orb, MSL.NegL, MSL.nv, MSL.Ec, MSL.Al, MSL.Comm, MSL.NZ, MSL.IsFirst

namespace MSTHM2

open F1 F16 L84F
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The positive roots supported in the letters of `c` (the positive roots of the parabolic subgroup of `c`). -/
def PosAt (cs : CoxeterSystem M W) (c : List B) (a : B →₀ ℝ) : Prop := a ∈ positiveRoots cs ∧ ∀ i, i ∉ c → a i = 0

/-- The diagram map on vectors: `α_i ↦ α_(τ i)`. -/
noncomputable def tw (τ : Equiv.Perm B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ τ

variable [Fintype B]

/-- The forced order of two positive roots at the word `c`: `x` is before `y`. With `B_c = (1 - c)⁻¹` the two numbers are `-⟨B_c y, x⟩` and `⟨B_c x, y⟩` up to the factor 2. -/
def Bef (M : CoxeterMatrix B) (c : List B) (x y : B →₀ ℝ) : Prop := pr y (eu M c x) < 0 ∨ 0 < pr x (eu M c y)

/-- a set of positive roots of `c` that holds, with `x`, each positive root of `c` that `x` is before. -/
def IsFil (cs : CoxeterSystem M W) (c : List B) (Z : Finset (B →₀ ℝ)) : Prop :=
  (∀ x ∈ Z, PosAt cs c x) ∧ ∀ x ∈ Z, ∀ y, PosAt cs c y → x ≠ y → Bef M c x y → y ∈ Z

/-- positive roots of the word, closed under "before". -/
def IsIdl (cs : CoxeterSystem M W) (c : List B) (P : Finset (B →₀ ℝ)) : Prop :=
  (∀ x ∈ P, PosAt cs c x) ∧ ∀ x ∈ P, ∀ y, PosAt cs c y → x ≠ y → Bef M c y x → y ∈ P

/-- The labels of the first slice, of `P` and of `Z`. -/
def NPZ (P Z : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) := {a | Neg a ∨ a ∈ P ∨ a ∈ Z}

variable [Finite W]

/-- The orthogonal map `w τ`. -/
noncomputable def Wt (cs : CoxeterSystem M W) (τ : Equiv.Perm B) (w : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := (gr cs w : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)).comp (tw τ)

/-- The automorphism `(x, y) ↦ (τ x, w τ y)` of the vertices. -/
noncomputable def Th (cs : CoxeterSystem M W) (τ : Equiv.Perm B) (w : W) (v : CPFVtx B) : CPFVtx B := ⟨tw τ v.root, Wt cs τ w v.pt⟩

/-- The part of the `c`-parking complex on the labels in `D`: the faces whose vertices have a first coordinate `ray a`, `a ∈ D`. -/
noncomputable def PartC (cs : CoxeterSystem M W) (c : List B) (D : Set (B →₀ ℝ)) : Finset (Finset (CPFVtx B)) :=
  (cpfC cs c).filter fun F => ∀ v ∈ F, ∃ a ∈ D, v.root = ray cs c a

/-- `P` is the set of the roots `α_(s_1), s_1 α_(s_2), …, s_1 ⋯ s_(k-1) α_(s_k)` of an initial segment `s_1 … s_k` of the infinite word `c c c …`, read up to
exchanges of adjacent commuting letters; the condition `α_s ∉ P` says that the segment stays reduced. -/
inductive Seg (cs : CoxeterSystem M W) : List B → Finset (B →₀ ℝ) → Prop
  | nil (c : List B) : Seg cs c ∅
  | swap (l r : List B) (s t : B) (P : Finset (B →₀ ℝ)) : M s t = 2 → Seg cs (l ++ t :: s :: r) P → Seg cs (l ++ s :: t :: r) P
  | step (s : B) (c : List B) (P : Finset (B →₀ ℝ)) : Seg cs (c ++ [s]) P → simpleRoot s ∉ P → Seg cs (s :: c) (insert (simpleRoot s) (P.image (gr cs (cs.simple s))))

end Defs

/-- **Theorem 2 of the reply and the whole complex**: see the hand statement. -/
def UNIT_MSTHM2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : List B), IsCoxWord c →
    (∀ τ : Equiv.Perm B, (∀ i j, M (τ i) (τ j) = M i j) → cs.wordProd (c.map τ) = cs.wordProd c → ∀ w : W,
      (∀ P Z : Finset (B →₀ ℝ), IsIdl cs c P → IsFil cs c Z → (∀ a ∈ P, tw τ a ∈ P) → (∀ a ∈ Z, tw τ a ∈ Z) →
        (SHL.Shellable (orbitC (PartC cs c (NPZ P Z)) (Th cs τ w)) ∧
          (Module.finrank ℝ (LinearMap.ker (Wt cs τ w - 1)) : ℤ) = dim (orbitC (PartC cs c (NPZ P Z)) (Th cs τ w)) + 1) ∧
        SHL.Shellable (orbitC (PartC cs c (mvs cs c '' NPZ P Z)) (Th cs τ w)) ∧
          (Module.finrank ℝ (LinearMap.ker (Wt cs τ w - 1)) : ℤ) = dim (orbitC (PartC cs c (mvs cs c '' NPZ P Z)) (Th cs τ w)) + 1) ∧
      SHL.Shellable (orbitC (cpfC cs c) (Th cs τ w)) ∧
        (Module.finrank ℝ (LinearMap.ker (Wt cs τ w - 1)) : ℤ) = dim (orbitC (cpfC cs c) (Th cs τ w)) + 1) ∧
    (∀ P, Seg cs c P → IsIdl cs c P) ∧
    ∀ P Z : Finset (B →₀ ℝ), IsIdl cs c P → (∀ a, a ∈ Z ↔ PosAt cs c a ∧ a ∉ P) → IsFil cs c Z

end MSTHM2

namespace MSL

open MSTHM2

open F1 F16 L84F
open scoped Classical

set_option linter.unusedSectionVars false

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tw_apply' (τ : Equiv.Perm B) (a : B →₀ ℝ) (j : B) : tw τ a j = a (τ.symm j) := Finsupp.mapDomain_equiv_apply a j

theorem tw_apply (τ : Equiv.Perm B) (a : B →₀ ℝ) (j : B) : tw τ a (τ j) = a j := by
  rw [tw_apply', τ.symm_apply_apply]

theorem tw_simple (τ : Equiv.Perm B) (i : B) : tw τ (simpleRoot i) = simpleRoot (τ i) :=
  F59.BaseApi.bh_mapDomain_simpleRoot τ i

theorem tw_inj (τ : Equiv.Perm B) : Function.Injective (tw τ) := Finsupp.mapDomain_injective τ.injective

variable [Fintype B]

theorem posAt_lab {cs : CoxeterSystem M W} {c : List B} {a : B →₀ ℝ} (h : PosAt cs c a) : IsLab cs c a := Or.inl h

/-- A move carries the forced order. -/
theorem bef_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {x y : B →₀ ℝ}
    (hx : ∀ i, i ∉ s :: c → x i = 0) (hy : ∀ i, i ∉ s :: c → y i = 0) :
    Bef M (c ++ [s]) (gr cs (cs.simple s) x) (gr cs (cs.simple s) y) ↔ Bef M (s :: c) x y := by
  unfold Bef; rw [pr_eu_move cs hn hx hy, pr_eu_move cs hn hy hx]

theorem posAt_move (cs : CoxeterSystem M W) {s : B} {c d : List B} (hd : ∀ i, i ∈ d ↔ i ∈ s :: c) {x : B →₀ ℝ} (hx : PosAt cs (s :: c) x)
    (hne : x ≠ simpleRoot s) : PosAt cs d (gr cs (cs.simple s) x) :=
  ⟨gr_pos cs s hx.1 hne, fun i hi => by
    have hi' := fun h => hi ((hd i).2 h)
    rw [gr_simple_apply, ite_eq_right (ne_head hi'), hx.2 i hi']⟩

/-- Nothing is forced before the simple root of the first letter. -/
theorem not_bef_head (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {x : B →₀ ℝ} (hx : PosAt cs (s :: c) x)
    (hne : x ≠ simpleRoot s) : ¬ Bef M (s :: c) x (simpleRoot s) := by
  rintro (h | h)
  · rw [pr_simple_eu] at h; have := hx.1.2 s; linarith
  · rw [pr_eu_simple cs hn hx.2] at h
    have := (gr_pos cs s hx.1 hne).2 s; linarith

/-- of two different positive roots at most one is before the other. -/
theorem bef_asymm [Finite W] (cs : CoxeterSystem M W) {c : List B} (hn : c.Nodup) {x y : B →₀ ℝ} (hx : PosAt cs c x) (hy : PosAt cs c y)
    (hxy : x ≠ y) (h1 : Bef M c x y) (h2 : Bef M c y x) : False := by
  have key : ∀ (c : List B) (x : B →₀ ℝ), Hits cs c x → c.Nodup → ∀ y, PosAt cs c x → PosAt cs c y → x ≠ y →
      Bef M c x y → Bef M c y x → False := by
    intro c x h
    induction h with
    | now s c => intro _ y hx; exact absurd ⟨s, rfl⟩ (not_neg_of_pos hx.1)
    | @step s c x _ ih =>
      intro hn y hx hy hxy h1 h2
      by_cases hxs : x = simpleRoot s
      · subst hxs; exact not_bef_head cs hn hy hxy.symm h2
      by_cases hys : y = simpleRoot s
      · subst hys; exact not_bef_head cs hn hx hxy h1
      rw [mv_pos cs s hx.1] at ih
      refine ih (by rw [List.nodup_append_comm]; exact hn) _ (posAt_move cs mem_rot hx hxs) (posAt_move cs mem_rot hy hys)
        (fun h => hxy (gr_inj cs _ h)) ((bef_move cs hn hx.2 hy.2).2 h1) ((bef_move cs hn hy.2 hx.2).2 h2)
  exact key c x (hits_all cs hn (posAt_lab hx)) hn y hx hy hxy h1 h2

/-! ### The simple roots of a word -/

omit [Fintype B] in
theorem eu_simple_off {i : B} : ∀ {l : List B}, i ∉ l → ∀ j, eu M l (simpleRoot i : B →₀ ℝ) j = 0
  | [], _, _ => rfl
  | t :: l, h, j => by
    rw [List.mem_cons, not_or] at h
    simp only [eu, eu_simple_off h.2, sr_apply, ite_eq_right (Ne.symm h.1)]; simp

omit [Fintype B] in
theorem eu_simple_split {i : B} {r : List B} : ∀ {l : List B}, (l ++ i :: r).Nodup → ∀ j,
    eu M (l ++ i :: r) (simpleRoot i : B →₀ ℝ) j = if j = i then 1 else if j ∈ r then cC M i j else 0
  | [], h, j => by
    have hi := (List.nodup_cons.1 h).1
    simp only [List.nil_append, eu, eu_simple_off hi, sr_apply]; simp
  | t :: l, h, j => by
    have h' := List.nodup_cons.1 h
    have hti : t ≠ i := fun e => h'.1 (by simp [e])
    have htr : t ∉ r := fun e => h'.1 (by simp [e])
    simp only [List.cons_append, eu, eu_simple_split h'.2, sr_apply, ite_eq_right hti]
    by_cases hjt : j = t
    · subst hjt; simp [hti, htr]
    · simp [hjt]

theorem last_split (P : B → Prop) : ∀ c : List B, (∃ i ∈ c, P i) → ∃ l i r, c = l ++ i :: r ∧ P i ∧ ∀ j ∈ r, ¬ P j
  | [], h => by simp at h
  | t :: c, h => by
    by_cases hc : ∃ i ∈ c, P i
    · obtain ⟨l, i, r, e, h1, h2⟩ := last_split P c hc
      exact ⟨t :: l, i, r, by rw [e]; rfl, h1, h2⟩
    · obtain ⟨i, hi, hp⟩ := h
      rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨[], i, c, rfl, hp, fun j hj hpj => hc ⟨j, hj, hpj⟩⟩
      · exact absurd ⟨i, hi, hp⟩ hc

omit [Fintype B] in
theorem posAt_simple (cs : CoxeterSystem M W) {c : List B} {i : B} (hi : i ∈ c) : PosAt cs c (simpleRoot i) :=
  ⟨sr_pos cs i, fun j hj => by rw [sr_apply, ite_eq_right (ne_of_mem_of_not_mem hi hj).symm]⟩

/-- a letter with no neighbour after it. -/
def IsLast (M : CoxeterMatrix B) (c : List B) (i : B) : Prop := i ∈ c ∧ ∀ j, eu M c (simpleRoot i) j = if j = i then 1 else 0

/-- **A nonempty filter holds the simple root of a last letter.** -/
theorem exists_last (cs : CoxeterSystem M W) {c : List B} (hn : c.Nodup) {Z : Finset (B →₀ ℝ)} (hZ : IsFil cs c Z) (h : Z.Nonempty) :
    ∃ i, IsLast M c i ∧ simpleRoot i ∈ Z := by
  obtain ⟨z, hz⟩ := h
  have hzp := hZ.1 z hz
  have h1 : ∃ i ∈ c, z i ≠ 0 := by
    by_contra hno
    push Not at hno
    exact F16.Glue.root_ne_zero cs hzp.1.1 (Finsupp.ext fun i => by
      by_cases hi : i ∈ c
      · exact hno i hi
      · exact hzp.2 i hi)
  have h2 : ∃ i ∈ c, simpleRoot i ∈ Z := by
    obtain ⟨l, i, r, rfl, hi, hr⟩ := last_split (fun i => z i ≠ 0) c h1
    refine ⟨i, by simp, ?_⟩
    by_cases hzi : z = simpleRoot i
    · rwa [← hzi]
    refine hZ.2 z hz _ (posAt_simple cs (by simp)) hzi (Or.inr ?_)
    have : pr z (eu M (l ++ i :: r) (simpleRoot i)) = z i := by
      unfold pr
      rw [Finset.sum_eq_single i]
      · rw [eu_simple_split hn, ite_eq_left rfl, mul_one]
      · intro j _ hj
        rw [eu_simple_split hn, ite_eq_right hj]
        split_ifs with hjr
        · rw [not_not.1 (hr j hjr), zero_mul]
        · rw [mul_zero]
      · intro hh; exact absurd (Finset.mem_univ i) hh
    rw [this]
    exact lt_of_le_of_ne (hzp.1.2 i) (Ne.symm hi)
  obtain ⟨l, i, r, rfl, hi, hr⟩ := last_split (fun i => simpleRoot i ∈ Z) c h2
  refine ⟨i, ⟨by simp, fun j => ?_⟩, hi⟩
  rw [eu_simple_split hn]
  split_ifs with h3 h4
  · rfl
  · have hij : i ≠ j := fun e => h3 e.symm
    by_contra h5
    have h6 : cC M i j < 0 := lt_of_le_of_ne (cC_nonpos hij) h5
    refine hr j h4 (hZ.2 _ hi _ (posAt_simple cs (by simp [h4])) (fun e => ?_) (Or.inl ?_))
    · have := congrArg (fun f : B →₀ ℝ => f i) e
      simp only [sr_apply, ite_eq_right hij] at this; simp at this
    · rw [pr_simple, eu_simple_split hn, ite_eq_right h3, ite_eq_left h4]; exact h6
  · rfl

theorem last_comm {c : List B} (hn : c.Nodup) {i j : B} (hi : IsLast M c i) (hj : IsLast M c j) (h : i ≠ j) : cC M i j = 0 := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hi.1
  by_cases hjr : j ∈ r
  · have := hi.2 j; rw [eu_simple_split hn, ite_eq_right h.symm, ite_eq_left hjr, ite_eq_right h.symm] at this; exact this
  · have hjl : j ∈ l := by have := hj.1; simp [h.symm, hjr] at this; exact this
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hjl
    have e : l1 ++ j :: l2 ++ i :: r = l1 ++ j :: (l2 ++ i :: r) := by simp
    have := hj.2 i
    rw [e] at this hn
    rw [eu_simple_split hn, ite_eq_right h, ite_eq_left (by simp), ite_eq_right h] at this
    rw [cC_comm]; exact this

/-- Two last letters, or a last letter and a later letter, commute; so the letters of a set `I` of last letters can be put at the end. -/
theorem last_swp {c : List B} (hn : c.Nodup) (I : B → Prop) (hI : ∀ i ∈ c, I i → IsLast M c i) :
    ∀ a j, eu M c a j = eu M (c.filter (fun i => ¬ I i) ++ c.filter fun i => I i) a j := by
  -- both sides are linear in `a`; compare on simple roots
  have lin : ∀ (d : List B) (a : B →₀ ℝ) (j : B), eu M d a j = ∑ i, a i * eu M d (simpleRoot i) j := by
    intro d
    induction d with
    | nil => intro a j; simp [eu]
    | cons s d ih =>
      intro a j
      simp only [eu]
      split_ifs with h1 h2
      · simp only [sr_apply, mul_ite, mul_one, mul_zero]; simp
      · rw [ih a j]
        simp only [mul_add, Finset.sum_add_distrib, sr_apply, mul_ite, mul_one, mul_zero]
        simp [mul_comm]
      · simp only [add_zero]; exact ih a j
  intro a j
  rw [lin, lin (_ ++ _)]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  by_cases hic : i ∈ c
  swap
  · rw [eu_simple_off hic, eu_simple_off (by simp [hic])]
  have hnd : (c.filter (fun i => ¬ I i) ++ c.filter fun i => I i).Nodup := by
    refine List.Nodup.append (hn.filter _) (hn.filter _) ?_
    intro x hx hy
    have := (List.mem_filter.1 hx).2; have := (List.mem_filter.1 hy).2; simp_all
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hic
  by_cases hi : I i
  · rw [(hI i hic hi).2 j]
    have e : (l ++ i :: r).filter (fun i => ¬ I i) ++ (l ++ i :: r).filter (fun i => I i) =
        ((l ++ i :: r).filter (fun i => ¬ I i) ++ l.filter fun i => I i) ++ i :: r.filter fun i => I i := by
      simp [List.filter_append, List.filter_cons, hi]
    rw [e] at hnd ⊢
    rw [eu_simple_split hnd]
    split_ifs with h1 h2
    · rfl
    · have h2' := List.mem_filter.1 h2
      exact (last_comm hn (hI i hic hi) (hI j (by simp [h2'.1]) (by simpa using h2'.2)) (Ne.symm h1)).symm
    · rfl
  · have e : (l ++ i :: r).filter (fun i => ¬ I i) ++ (l ++ i :: r).filter (fun i => I i) =
        l.filter (fun i => ¬ I i) ++ i :: (r.filter (fun i => ¬ I i) ++ (l ++ i :: r).filter fun i => I i) := by
      simp [List.filter_append, List.filter_cons, hi]
    rw [e] at hnd ⊢
    rw [eu_simple_split hnd, eu_simple_split hn]
    by_cases h1 : j = i
    · simp [h1]
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : j ∈ r
    · rw [ite_eq_left h2, ite_eq_left]
      by_cases hj : I j <;> simp [hj, h2]
    · rw [ite_eq_right h2]
      split_ifs with h3
      · have hj : j ∈ l ∧ I j := by simpa [h2, h1] using h3
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hj.1
        have hjl := (hI j (by simp) hj.2).2 i
        have e2 : l1 ++ j :: l2 ++ i :: r = l1 ++ j :: (l2 ++ i :: r) := by simp
        rw [e2] at hjl hn
        rw [eu_simple_split hn, ite_eq_right (Ne.symm h1), ite_eq_left (by simp), ite_eq_right (Ne.symm h1)] at hjl
        rw [cC_comm]; exact hjl.symm
      · rfl

end MSL

namespace MSL

open MSTHM2

open F1 F16 L84F
open scoped Classical

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### Weights, the projection to the coordinates of a word, the parabolic subgroup of a word -/

/-- The fundamental weights (coordinates `δ`). -/
noncomputable def wt (cs : CoxeterSystem M W) : B → (B →₀ ℝ) := Classical.choose (exists_wt cs)

theorem wt_spec (cs : CoxeterSystem M W) (t : B) : IsWt M t (wt cs t) := Classical.choose_spec (exists_wt cs) t

theorem crd_wt (cs : CoxeterSystem M W) (t j : B) : crd M (wt cs t) j = if j = t then 1 else 0 := wt_spec cs t j

theorem crd_sum (I : Finset B) (k : B → ℝ) (v : B → (B →₀ ℝ)) (j : B) : crd M (∑ i ∈ I, k i • v i) j = ∑ i ∈ I, k i * crd M (v i) j := by
  unfold crd
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

/-- The projection `π_c` onto the coordinates of the letters of `c`: it keeps `x_j` for `j` in `c` and makes the other coordinates `0`. Its kernel is the space fixed by the
parabolic subgroup of `c`. -/
noncomputable def pj (cs : CoxeterSystem M W) (c : List B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun x := ∑ i ∈ c.toFinset, crd M x i • wt cs i
  map_add' x y := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [crd_add, add_smul]
  map_smul' t x := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [crd_smul, smul_smul]; rfl

theorem crd_pj (cs : CoxeterSystem M W) (c : List B) (x : B →₀ ℝ) (j : B) : crd M (pj cs c x) j = if j ∈ c then crd M x j else 0 := by
  change crd M (∑ i ∈ c.toFinset, crd M x i • wt cs i) j = _
  rw [crd_sum]
  simp only [crd_wt, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

theorem pj_eq_iff (cs : CoxeterSystem M W) {c : List B} {x y : B →₀ ℝ} : pj cs c x = pj cs c y ↔ ∀ j ∈ c, crd M x j = crd M y j := by
  constructor
  · intro h j hj
    have := congrArg (fun v => crd M v j) h
    simpa only [crd_pj, ite_eq_left hj] using this
  · intro h
    refine crd_injective cs fun j => ?_
    rw [crd_pj, crd_pj]; split_ifs with hj
    · exact h j hj
    · rfl

theorem pj_pj (cs : CoxeterSystem M W) {c d : List B} (h : ∀ i ∈ d, i ∈ c) (x : B →₀ ℝ) : pj cs d (pj cs c x) = pj cs d x :=
  (pj_eq_iff cs).2 fun j hj => by rw [crd_pj, ite_eq_left (h j hj)]

theorem pj_congr (cs : CoxeterSystem M W) {c d : List B} (h : ∀ i, i ∈ c ↔ i ∈ d) : pj cs c = pj cs d :=
  LinearMap.ext fun x => crd_injective cs fun j => by rw [crd_pj, crd_pj]; simp only [h]

/-- `z` lies in the parabolic subgroup of the letters of `c`: it fixes the weights of the other letters. -/
def InP (cs : CoxeterSystem M W) (c : List B) (z : W) : Prop := ∀ i, i ∉ c → gr cs z (wt cs i) = wt cs i

theorem InP.mul {cs : CoxeterSystem M W} {c : List B} {z y : W} (hz : InP cs c z) (hy : InP cs c y) : InP cs c (z * y) :=
  fun i hi => by rw [gr_mul, hy i hi, hz i hi]

theorem InP.inv {cs : CoxeterSystem M W} {c : List B} {z : W} (hz : InP cs c z) : InP cs c z⁻¹ :=
  fun i hi => by rw [← hz i hi, gr_inv_gr, hz i hi]

theorem InP.one (cs : CoxeterSystem M W) (c : List B) : InP cs c 1 := fun i _ => gr_one cs _

theorem InP.simple (cs : CoxeterSystem M W) {c : List B} {s : B} (hs : s ∈ c) : InP cs c (cs.simple s) := fun i hi => by
  rw [gr_simple, crd_wt, ite_eq_right (ne_of_mem_of_not_mem hs hi), zero_smul, sub_zero]

theorem InP.mono {cs : CoxeterSystem M W} {c d : List B} (h : ∀ i ∈ d, i ∈ c) {z : W} (hz : InP cs d z) : InP cs c z :=
  fun i hi => hz i fun hh => hi (h i hh)

theorem expand_wt (cs : CoxeterSystem M W) (x : B →₀ ℝ) : x = ∑ i, crd M x i • wt cs i :=
  crd_injective cs fun j => by
    rw [crd_sum]; simp only [crd_wt, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq]; simp

/-- A vector whose coordinates on `c` vanish is fixed by the parabolic subgroup of `c`. -/
theorem InP.fix {cs : CoxeterSystem M W} {c : List B} {z : W} (hz : InP cs c z) {x : B →₀ ℝ} (hx : ∀ i ∈ c, crd M x i = 0) : gr cs z x = x := by
  conv_lhs => rw [expand_wt cs x]
  conv_rhs => rw [expand_wt cs x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases hi : i ∈ c
  · rw [hx i hi, zero_smul, zero_smul]
  · rw [hz i hi]

/-- `π_c z x` depends only on `π_c x`, for `z` in the parabolic subgroup of `c`; also after a second projection. -/
theorem pj_gr_congr {cs : CoxeterSystem M W} {c : List B} {z : W} (hz : InP cs c z) {x y : B →₀ ℝ} (h : pj cs c x = pj cs c y) :
    pj cs c (gr cs z x) = pj cs c (gr cs z y) := by
  have h1 : gr cs z (x - y) = x - y := hz.fix fun i hi => by rw [crd_sub, (pj_eq_iff cs).1 h i hi, sub_self]
  have h2 : pj cs c (x - y) = 0 := by rw [map_sub, h, sub_self]
  have h3 : pj cs c (gr cs z x) - pj cs c (gr cs z y) = 0 := by rw [← map_sub, ← map_sub, h1, h2]
  exact sub_eq_zero.1 h3

theorem pj_gr_pj {cs : CoxeterSystem M W} {c : List B} {z : W} (hz : InP cs c z) (x : B →₀ ℝ) :
    pj cs c (gr cs z (pj cs c x)) = pj cs c (gr cs z x) := pj_gr_congr hz (pj_pj cs (fun _ h => h) x)

theorem form_gr (cs : CoxeterSystem M W) (z : W) (x y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (gr cs z x) (gr cs z y) = F16.CoxeterMatrix.geometricForm M x y :=
  F16.Glue.geometricForm_geometricRepresentation cs z x y

theorem form_expand (x y : B →₀ ℝ) : 2 * F16.CoxeterMatrix.geometricForm M x y = ∑ i, x i * crd M y i := by rw [← pr_crd]; rfl

/-- The projection is injective on each orbit of the parabolic subgroup: `π_c (z x) = π_c (y x)` gives `z x = y x`. -/
theorem pj_inj {cs : CoxeterSystem M W} {c : List B} {z y : W} (hz : InP cs c z) (hy : InP cs c y) {x : B →₀ ℝ}
    (h : pj cs c (gr cs z x) = pj cs c (gr cs y x)) : gr cs z x = gr cs y x := by
  obtain ⟨d, hd⟩ : ∃ d, d = gr cs z x - gr cs y x := ⟨_, rfl⟩
  have h1 : ∀ i ∈ c, crd M d i = 0 := fun i hi => by rw [hd, crd_sub, (pj_eq_iff cs).1 h i hi, sub_self]
  have h2 : F16.CoxeterMatrix.geometricForm M d d = 0 := by
    have e1 : F16.CoxeterMatrix.geometricForm M d (gr cs z x) = F16.CoxeterMatrix.geometricForm M d x := by
      conv_lhs => rw [← hz.fix h1]
      exact form_gr cs z d x
    have e2 : F16.CoxeterMatrix.geometricForm M d (gr cs y x) = F16.CoxeterMatrix.geometricForm M d x := by
      conv_lhs => rw [← hy.fix h1]
      exact form_gr cs y d x
    have e3 : F16.CoxeterMatrix.geometricForm M d d = F16.CoxeterMatrix.geometricForm M d (gr cs z x - gr cs y x) := congrArg _ hd
    rw [e3, map_sub, e1, e2, sub_self]
  by_contra hne
  have h3 : d ≠ 0 := fun h0 => hne (sub_eq_zero.1 (hd ▸ h0))
  exact absurd h2 (ne_of_gt (F16.Glue.geometricForm_pos cs d h3))

/-! ### The twisted map -/

/-- `A = w ∘ τ` on `V`, `τ` a diagram map that fixes the word `c` (its Euler pairing), and `w` in the parabolic subgroup of `c`. -/
structure Tws (cs : CoxeterSystem M W) (c : List B) (τ : Equiv.Perm B) (w : W) : Prop where
  diag : ∀ i j, M (τ i) (τ j) = M i j
  mem : ∀ i, τ i ∈ c ↔ i ∈ c
  eu : ∀ a j, eu M c (tw τ a) (τ j) = eu M c a j
  inP : InP cs c w

/-- The map `A = w ∘ τ`. -/
noncomputable def Am (cs : CoxeterSystem M W) (τ : Equiv.Perm B) (w : W) (x : B →₀ ℝ) : B →₀ ℝ := gr cs w (tw τ x)

theorem crd_tw {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) (x : B →₀ ℝ) (j : B) : crd M (tw τ x) (τ j) = crd M x j := by
  unfold crd; rw [← tw_simple]; exact congrArg _ (F59.BaseApi.form_mapDomain_mapDomain τ hτ _ _)

theorem tw_wt (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) (i : B) : tw τ (wt cs i) = wt cs (τ i) :=
  crd_injective cs fun j => by
    obtain ⟨k, rfl⟩ := τ.surjective j
    rw [crd_tw hτ, crd_wt, crd_wt]; simp only [τ.injective.eq_iff]

theorem tw_gr_simple (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) (s : B) (x : B →₀ ℝ) :
    tw τ (gr cs (cs.simple s) x) = gr cs (cs.simple (τ s)) (tw τ x) := by
  rw [gr_simple, gr_simple, crd_tw hτ, map_sub, map_smul, tw_simple]

/-- The diagram map carries `z` to a group element `θ(z)`. -/
theorem exists_theta (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) (z : W) :
    ∃ z', ∀ x, tw τ (gr cs z x) = gr cs z' (tw τ x) := by
  induction z using cs.simple_induction_left with
  | one => exact ⟨1, fun x => by rw [gr_one, gr_one]⟩
  | mul_simple_left z s ih =>
    obtain ⟨z', h⟩ := ih
    exact ⟨cs.simple (τ s) * z', fun x => by rw [gr_mul, gr_mul, tw_gr_simple cs hτ, h]⟩

theorem theta_inP {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) (hm : ∀ i, τ i ∈ c ↔ i ∈ c)
    {z z' : W} (h : ∀ x, tw τ (gr cs z x) = gr cs z' (tw τ x)) (hz : InP cs c z) : InP cs c z' := fun i hi => by
  obtain ⟨k, rfl⟩ := τ.surjective i
  rw [← tw_wt cs hτ, ← h, hz k fun hk => hi ((hm k).2 hk)]

theorem Am_congr {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (h : Tws cs c τ w) {x y : B →₀ ℝ} (hxy : pj cs c x = pj cs c y) :
    pj cs c (Am cs τ w x) = pj cs c (Am cs τ w y) := by
  refine pj_gr_congr h.inP ((pj_eq_iff cs).2 fun j hj => ?_)
  obtain ⟨k, rfl⟩ := τ.surjective j
  rw [crd_tw h.diag, crd_tw h.diag]; exact (pj_eq_iff cs).1 hxy k ((h.mem k).1 hj)

theorem neg_tw {τ : Equiv.Perm B} (a : B →₀ ℝ) : Neg (tw τ a) ↔ Neg a := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, rfl⟩ := τ.surjective i
    exact ⟨k, tw_inj τ (by rw [hi, map_neg, tw_simple])⟩
  · rintro ⟨i, rfl⟩; exact ⟨τ i, by rw [map_neg, tw_simple]⟩

theorem ray_tw {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (h : Tws cs c τ w) (a : B →₀ ℝ) :
    tw τ (ray cs c a) = ray cs c (tw τ a) :=
  crd_injective cs fun j => by
    obtain ⟨k, rfl⟩ := τ.surjective j
    rw [crd_tw h.diag, crd_ray, crd_ray]; unfold mu
    simp only [neg_tw, tw_apply, h.eu]

theorem pr_tw {τ : Equiv.Perm B} (b : B →₀ ℝ) (y z : B → ℝ) (h : ∀ j, y (τ j) = z j) : pr (tw τ b) y = pr b z := by
  unfold pr; rw [← Equiv.sum_comp τ]
  exact Finset.sum_congr rfl fun j _ => by rw [tw_apply, h]

theorem pos_tw {cs : CoxeterSystem M W} {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) {a : B →₀ ℝ} (h : a ∈ positiveRoots cs) :
    tw τ a ∈ positiveRoots cs := by
  obtain ⟨⟨w, i, rfl⟩, h2⟩ := h
  obtain ⟨z', hz⟩ := exists_theta cs hτ w
  refine ⟨⟨z', τ i, ?_⟩, fun j => ?_⟩
  · rw [← tw_simple]; exact (hz _).symm
  · rw [tw_apply']; exact h2 _

theorem posAt_tw {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (h : Tws cs c τ w) {a : B →₀ ℝ} (ha : PosAt cs c a) :
    PosAt cs c (tw τ a) := ⟨pos_tw h.diag ha.1, fun i hi => by
      obtain ⟨k, rfl⟩ := τ.surjective i
      rw [tw_apply]; exact ha.2 k fun hk => hi ((h.mem k).2 hk)⟩

theorem lab_tw {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (h : Tws cs c τ w) {a : B →₀ ℝ} (ha : IsLab cs c a) :
    IsLab cs c (tw τ a) := by
  rcases ha with ha | ⟨i, hi, rfl⟩
  · exact Or.inl (posAt_tw h ha)
  · exact Or.inr ⟨τ i, (h.mem i).2 hi, by rw [map_neg, tw_simple]⟩

theorem face_tw {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (h : Tws cs c τ w) {f : Finset (B →₀ ℝ)} (hf : IsFace cs c f) :
    IsFace cs c (f.image (tw τ)) := by
  refine ⟨fun a₀ ha₀ => ?_, fun a₀ ha₀ b₀ hb₀ hab => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha₀; exact lab_tw h (hf.1 a ha)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha₀
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb₀
    have hc := hf.2 a ha b hb fun e => hab (by rw [e])
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun h1 h2 => ?_⟩
    · obtain ⟨k, rfl⟩ := τ.surjective i
      rw [tw_apply]; exact hc.1 k (tw_inj τ (by rw [hi, map_neg, tw_simple]))
    · obtain ⟨k, rfl⟩ := τ.surjective i
      rw [tw_apply]; exact hc.2.1 k (tw_inj τ (by rw [hi, map_neg, tw_simple]))
    · rw [pr_tw b _ _ fun j => h.eu a j, pr_tw a _ _ fun j => h.eu b j]
      exact hc.2.2 (fun h => h1 ((neg_tw a).2 h)) (fun h => h2 ((neg_tw b).2 h))

/-! ### The complexes -/

/-- The vertex with label `a` on the sheet `z`: its point is `π_c (z r_c(a))`. -/
noncomputable def vx (cs : CoxeterSystem M W) (c : List B) (z : W) (a : B →₀ ℝ) : CPFVtx B := ⟨a, pj cs c (gr cs z (ray cs c a))⟩

theorem vx_inj (cs : CoxeterSystem M W) (c : List B) (z : W) : Function.Injective (vx cs c z) := fun _ _ h => congrArg CPFVtx.root h

/-- The faces with labels in `D`: one face of labels, one sheet. -/
def KS (cs : CoxeterSystem M W) (c : List B) (D : Set (B →₀ ℝ)) : Set (Finset (CPFVtx B)) :=
  {F | ∃ (f : Finset (B →₀ ℝ)) (z : W), IsFace cs c f ∧ (∀ a ∈ f, a ∈ D) ∧ InP cs c z ∧ F = f.image (vx cs c z)}

theorem lab_finite (cs : CoxeterSystem M W) (c : List B) : {a | IsLab cs c a}.Finite := by
  have h1 : (Set.range fun p : W × B => gr cs p.1 (simpleRoot p.2)).Finite := Set.finite_range _
  have h2 : (Set.range fun i : B => (-simpleRoot i : B →₀ ℝ)).Finite := Set.finite_range _
  refine (h1.union h2).subset ?_
  rintro a (⟨⟨⟨w, i, e⟩, _⟩, _⟩ | ⟨i, _, rfl⟩)
  · exact Or.inl ⟨(w, i), e⟩
  · exact Or.inr ⟨i, rfl⟩

theorem KS_finite (cs : CoxeterSystem M W) (c : List B) (D : Set (B →₀ ℝ)) : (KS cs c D).Finite := by
  have h1 : {f : Finset (B →₀ ℝ) | (f : Set (B →₀ ℝ)) ⊆ {a | IsLab cs c a}}.Finite := (lab_finite cs c).finite_subsets.preimage
    (Finset.coe_injective.injOn)
  refine ((h1.prod (Set.toFinite (Set.univ : Set W))).image fun p => p.1.image (vx cs c p.2)).subset ?_
  rintro F ⟨f, z, hf, _, _, rfl⟩
  exact ⟨(f, z), ⟨fun a ha => hf.1 a ha, Set.mem_univ _⟩, rfl⟩

/-- The complex of the word `c` on the labels in `D`. -/
noncomputable def Kc (cs : CoxeterSystem M W) (c : List B) (D : Set (B →₀ ℝ)) : Finset (Finset (CPFVtx B)) := (KS_finite cs c D).toFinset

theorem mem_Kc {cs : CoxeterSystem M W} {c : List B} {D : Set (B →₀ ℝ)} {F : Finset (CPFVtx B)} : F ∈ Kc cs c D ↔
    ∃ (f : Finset (B →₀ ℝ)) (z : W), IsFace cs c f ∧ (∀ a ∈ f, a ∈ D) ∧ InP cs c z ∧ F = f.image (vx cs c z) := by
  unfold Kc; rw [Set.Finite.mem_toFinset]; rfl

theorem Kc_complex (cs : CoxeterSystem M W) (c : List B) (D : Set (B →₀ ℝ)) : IsComplex (Kc cs c D) := by
  refine ⟨mem_Kc.2 ⟨∅, 1, ⟨by simp, by simp⟩, by simp, InP.one cs c, by simp⟩, fun F hF G hG => ?_⟩
  obtain ⟨f, z, hf, hD, hz, rfl⟩ := mem_Kc.1 hF
  obtain ⟨g, hg, rfl⟩ := Finset.subset_image_iff.1 hG
  exact mem_Kc.2 ⟨g, z, hf.subset (by exact_mod_cast hg), fun a ha => hD a (hg ha), hz, rfl⟩

/-- The map of the complex: `(a, p) ↦ (τ a, A p)`, in the coordinates of `c`. -/
noncomputable def Tm (cs : CoxeterSystem M W) (c : List B) (τ : Equiv.Perm B) (w : W) (v : CPFVtx B) : CPFVtx B :=
  ⟨tw τ v.root, pj cs c (Am cs τ w v.pt)⟩

theorem Tm_vx {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (h : Tws cs c τ w) {z : W} (hz : InP cs c z) :
    ∃ z', InP cs c z' ∧ (∀ x, Am cs τ w (gr cs z x) = gr cs z' (tw τ x)) ∧ ∀ a, Tm cs c τ w (vx cs c z a) = vx cs c z' (tw τ a) := by
  obtain ⟨y, hy⟩ := exists_theta cs h.diag z
  have h1 : ∀ x, Am cs τ w (gr cs z x) = gr cs (w * y) (tw τ x) := fun x => by unfold Am; rw [hy, gr_mul]
  refine ⟨w * y, h.inP.mul (theta_inP h.diag h.mem hy hz), h1, fun a => ?_⟩
  unfold Tm vx
  rw [Am_congr h (pj_pj cs (fun _ h => h) _), h1, ray_tw h]

/-- A set of labels is stable under the diagram map. -/
def Stab (τ : Equiv.Perm B) (D : Set (B →₀ ℝ)) : Prop := ∀ a ∈ D, tw τ a ∈ D

theorem Tm_face {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (h : Tws cs c τ w) {D : Set (B →₀ ℝ)} (hD : Stab τ D)
    {F : Finset (CPFVtx B)} (hF : F ∈ Kc cs c D) : F.image (Tm cs c τ w) ∈ Kc cs c D := by
  obtain ⟨f, z, hf, hfD, hz, rfl⟩ := mem_Kc.1 hF
  obtain ⟨z', hz', _, h2⟩ := Tm_vx h hz
  refine mem_Kc.2 ⟨f.image (tw τ), z', face_tw h hf, fun a ha => ?_, hz', ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha; exact hD b (hfD b hb)
  · rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun a _ => h2 a

/-- The complex depends on the word only through its letters and its Euler pairing. -/
theorem Kc_congr (cs : CoxeterSystem M W) {c d : List B} (h : ∀ a j, eu M c a j = eu M d a j) (hm : ∀ i, i ∈ c ↔ i ∈ d) (D : Set (B →₀ ℝ)) :
    Kc cs c D = Kc cs d D := by
  have h1 : eu M c = eu M d := funext fun a => funext fun j => h a j
  have h2 : mu M c = mu M d := by funext a j; unfold mu; rw [h1]
  have h3 : ∀ a, ray cs c a = ray cs d a := fun a => crd_injective cs fun j => by rw [crd_ray, crd_ray, h2]
  have h4 : ∀ f, IsFace cs c f ↔ IsFace cs d f := fun f => by unfold IsFace Cmp; rw [h1]; simp only [lab_mem_congr hm]
  have h5 : vx cs c = vx cs d := by funext z a; unfold vx; rw [h3, pj_congr cs hm]
  ext F; rw [mem_Kc, mem_Kc]; unfold InP; simp only [h4, h5, hm]

/-! ### Rotation of the word -/

/-- One move on vertices: the label moves, and the point changes its sign when the label is `-α_s`. -/
noncomputable def ps (cs : CoxeterSystem M W) (s : B) (v : CPFVtx B) : CPFVtx B := ⟨mv cs s v.root, if v.root = -simpleRoot s then -v.pt else v.pt⟩

theorem ps_eq (cs : CoxeterSystem M W) {s : B} {v : CPFVtx B} (h : v.root = -simpleRoot s) : ps cs s v = ⟨mv cs s v.root, -v.pt⟩ := by
  unfold ps; rw [if_pos h]

theorem ps_ne (cs : CoxeterSystem M W) {s : B} {v : CPFVtx B} (h : v.root ≠ -simpleRoot s) : ps cs s v = ⟨mv cs s v.root, v.pt⟩ := by
  unfold ps; rw [if_neg h]

theorem ps_face_aux (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {f : Finset (B →₀ ℝ)} (hf : IsFace cs (s :: c) f) {z : W}
    (hz : InP cs (s :: c) z) : ∃ z', InP cs (c ++ [s]) z' ∧ (z' = z ∧ -simpleRoot s ∈ f ∨ z' = z * cs.simple s ∧ -simpleRoot s ∉ f) ∧
      (f.image (vx cs (s :: c) z)).image (ps cs s) = (f.image (mv cs s)).image (vx cs (c ++ [s]) z') := by
  have hpj : pj cs (c ++ [s]) = pj cs (s :: c) := pj_congr cs mem_rot
  have hP : ∀ y, InP cs (c ++ [s]) y ↔ InP cs (s :: c) y := fun y => by unfold InP; simp only [mem_rot]
  -- the ray of a moved label
  have hr : ∀ a, IsLab cs (s :: c) a → a ≠ -simpleRoot s →
      pj cs (s :: c) (ray cs (c ++ [s]) (mv cs s a)) = pj cs (s :: c) (gr cs (cs.simple s) (ray cs (s :: c) a)) := fun a ha hne =>
    (pj_eq_iff cs).2 fun j hj => by rw [crd_ray, mu_move cs hn ha hne hj, crd_simple, crd_ray, crd_ray]; rfl
  by_cases hs : -simpleRoot s ∈ f
  · refine ⟨z, (hP z).2 hz, Or.inl ⟨rfl, hs⟩, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun a ha => ?_
    have ha' : a ∈ f := ha
    change ps cs s (vx cs (s :: c) z a) = vx cs (c ++ [s]) z (mv cs s a)
    by_cases hne : a = -simpleRoot s
    · subst hne
      rw [ps_eq cs rfl]
      unfold vx
      simp only [hpj, mv_neg_self]
      have : ray cs (c ++ [s]) (simpleRoot s) = -ray cs (s :: c) (-simpleRoot s) := crd_injective cs fun j => by
        rw [crd_ray, mu_last (List.nodup_cons.1 hn).1, crd_neg, crd_ray, mu_neg]; split_ifs <;> simp
      rw [this, map_neg, map_neg]
    · rw [ps_ne cs hne]
      unfold vx
      simp only [hpj]
      have h1 : gr cs (cs.simple s) (ray cs (s :: c) a) = ray cs (s :: c) a := by
        rw [gr_simple, crd_ray, (mu_head_zero hf hs ha' hne).2, zero_smul, sub_zero]
      have h2 := hr a (hf.1 a ha') hne
      rw [h1] at h2
      rw [pj_gr_congr hz h2]
  · refine ⟨z * cs.simple s, (hP _).2 (hz.mul (InP.simple cs List.mem_cons_self)), Or.inr ⟨rfl, hs⟩, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun a ha => ?_
    have ha' : a ∈ f := ha
    have hne : a ≠ -simpleRoot s := fun h => hs (h ▸ ha')
    change ps cs s (vx cs (s :: c) z a) = vx cs (c ++ [s]) (z * cs.simple s) (mv cs s a)
    rw [ps_ne cs hne]
    unfold vx
    simp only [hpj]
    rw [pj_gr_congr (hz.mul (InP.simple cs List.mem_cons_self)) (hr a (hf.1 a ha') hne), gr_mul, gr_ss]

/-- one move carries the complex of `s c` on the labels `D` onto the complex of `c s` on the moved labels. -/
theorem Kc_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {D : Set (B →₀ ℝ)} (hD : ∀ a ∈ D, IsLab cs (s :: c) a) :
    (Kc cs (s :: c) D).image (Finset.image (ps cs s)) = Kc cs (c ++ [s]) (mv cs s '' D) := by
  ext F
  rw [Finset.mem_image, mem_Kc]
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨f, z, hf, hfD, hz, rfl⟩ := mem_Kc.1 hG
    obtain ⟨z', hz', _, e⟩ := ps_face_aux cs hn hf hz
    refine ⟨f.image (mv cs s), z', face_move cs hn hf, fun a ha => ?_, hz', e⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨b, hfD b hb, rfl⟩
  · rintro ⟨g, y, hg, hgD, hy, rfl⟩
    have hP : ∀ y, InP cs (c ++ [s]) y ↔ InP cs (s :: c) y := fun y => by unfold InP; simp only [mem_rot]
    have hf := face_unmove cs hn hg
    have e : (g.image (mv cs s)).image (mv cs s) = g := image_mv_mv cs s hg.1
    have hfD : ∀ a ∈ g.image (mv cs s), a ∈ D := fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b', hb', rfl⟩ := hgD b hb
      rw [mv_mv cs s (hD b' hb')]; exact hb'
    by_cases hs : -simpleRoot s ∈ g.image (mv cs s)
    · obtain ⟨z', _, h1, h2⟩ := ps_face_aux cs hn hf ((hP y).1 hy)
      rcases h1 with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact ⟨_, mem_Kc.2 ⟨_, _, hf, hfD, (hP _).1 hy, rfl⟩, by rw [h2, e]⟩
      · exact absurd hs h
    · obtain ⟨z', _, h1, h2⟩ := ps_face_aux cs hn hf (((hP y).1 hy).mul (InP.simple cs (s := s) List.mem_cons_self))
      rcases h1 with ⟨_, h⟩ | ⟨rfl, _⟩
      · exact absurd h hs
      · refine ⟨_, mem_Kc.2 ⟨_, _, hf, hfD, ((hP y).1 hy).mul (InP.simple cs List.mem_cons_self), rfl⟩, ?_⟩
        rw [h2, e, mul_assoc, cs.simple_mul_simple_self, mul_one]

/-- The composite of the moves along a list of letters. -/
noncomputable def pss (cs : CoxeterSystem M W) (l : List B) (v : CPFVtx B) : CPFVtx B := l.foldl (fun x s => ps cs s x) v

theorem Kc_moves (cs : CoxeterSystem M W) : ∀ (l c : List B), (l ++ c).Nodup → ∀ D : Set (B →₀ ℝ), (∀ a ∈ D, IsLab cs (l ++ c) a) →
    (Kc cs (l ++ c) D).image (Finset.image (pss cs l)) = Kc cs (c ++ l) (mvs cs l '' D)
  | [], c, _, D, _ => by
    have h1 : pss cs [] = id := rfl
    have h2 : mvs cs [] = id := rfl
    rw [h1, h2, Set.image_id, List.append_nil, List.nil_append]
    have : (Finset.image id : Finset (CPFVtx B) → _) = id := funext fun s => Finset.image_id
    rw [this, Finset.image_id]
  | s :: l, c, hn, D, hD => by
    have hn1 : (s :: (l ++ c)).Nodup := hn
    have h1 := Kc_move cs hn1 (D := D) hD
    have h2 := Kc_moves cs l (c ++ [s]) (by rw [← List.append_assoc, List.nodup_append_comm]; exact hn1) (mv cs s '' D) (by
      rintro _ ⟨a, ha, rfl⟩
      rw [← List.append_assoc]; exact lab_rot.1 (mv_lab cs List.mem_cons_self (hD a ha)))
    rw [← List.append_assoc, ← h1, Finset.image_image] at h2
    have e1 : (mvs cs l '' (mv cs s '' D)) = mvs cs (s :: l) '' D := by rw [Set.image_image]; rfl
    have e2 : c ++ [s] ++ l = c ++ s :: l := by simp
    rw [e1, e2] at h2
    rw [← h2]
    change _ = (Kc cs (s :: (l ++ c)) D).image _
    refine Finset.image_congr fun F _ => ?_
    simp only [Function.comp, Finset.image_image]; rfl

end MSL

namespace MSL

open MSTHM2

open F1 F16 L84F
open scoped Classical

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ### Generic facts on shellable complexes and orbit complexes -/

section Gen

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- `X'` is the image of `X` under a map of vertices that is injective on the vertices of `X`. -/
def Rel (X : Finset (Finset V)) (X' : Finset (Finset V')) : Prop :=
  ∃ φ : V → V', Set.InjOn φ ↑(X.biUnion id) ∧ X' = X.image (Finset.image φ)

theorem Rel.down {X : Finset (Finset V)} {X' : Finset (Finset V')} (h : Rel X X') (hS : SHL.Shellable X) :
    SHL.Shellable X' ∧ dim X' = dim X := by
  obtain ⟨φ, hi, rfl⟩ := h
  exact HXREDJAux.shellable_image φ X hi hS

theorem Rel.symm {X : Finset (Finset V)} {X' : Finset (Finset V')} [Nonempty V] (h : Rel X X') : Rel X' X := by
  obtain ⟨φ, hi, rfl⟩ := h
  have hl : ∀ x ∈ X.biUnion id, Function.invFunOn φ ↑(X.biUnion id) (φ x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  refine ⟨Function.invFunOn φ ↑(X.biUnion id), ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨F, hF, ha⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ha)
    obtain ⟨G, hG, hb⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hb)
    obtain ⟨F', hF', rfl⟩ := Finset.mem_image.1 hF
    obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    rw [hl a' (Finset.mem_biUnion.2 ⟨F', hF', ha'⟩), hl b' (Finset.mem_biUnion.2 ⟨G', hG', hb'⟩)] at hab
    rw [hab]
  · rw [Finset.image_image]
    refine Eq.symm ?_
    calc X.image (Finset.image (Function.invFunOn φ ↑(X.biUnion id)) ∘ Finset.image φ) = X.image id := by
          refine Finset.image_congr fun F hF => ?_
          simp only [Function.comp, Finset.image_image, id]
          calc F.image (Function.invFunOn φ ↑(X.biUnion id) ∘ φ) = F.image id :=
                Finset.image_congr fun x hx => hl x (Finset.mem_biUnion.2 ⟨F, hF, hx⟩)
            _ = F := Finset.image_id
      _ = X := Finset.image_id

theorem Rel.trans {V'' : Type*} [LinearOrder V''] {X : Finset (Finset V)} {X' : Finset (Finset V')} {X'' : Finset (Finset V'')} (h : Rel X X')
    (h' : Rel X' X'') : Rel X X'' := by
  obtain ⟨φ, hi, rfl⟩ := h
  obtain ⟨ψ, hj, rfl⟩ := h'
  refine ⟨ψ ∘ φ, fun a ha b hb hab => hi ha hb (hj ?_ ?_ hab), ?_⟩
  · obtain ⟨F, hF, ha⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ha)
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_image_of_mem _ hF, Finset.mem_image_of_mem _ ha⟩
  · obtain ⟨F, hF, hb⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hb)
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_image_of_mem _ hF, Finset.mem_image_of_mem _ hb⟩
  · rw [Finset.image_image]
    exact Finset.image_congr fun F _ => by simp only [Function.comp, Finset.image_image]

/-- A vertex map that commutes with the two maps carries the orbit complex. -/
theorem orbit_rel (Y : Finset (Finset V)) (T : V → V) (T' : V' → V') (φ : V → V') (R : Set V) (hR : ∀ s ∈ Y, ∀ v ∈ s, v ∈ R)
    (hTR : ∀ s ∈ Y, ∀ v ∈ s, T v ∈ R) (hinj : Set.InjOn φ R) (hcomm : ∀ s ∈ Y, ∀ v ∈ s, T' (φ v) = φ (T v)) :
    Rel (orbitC Y T) (orbitC (Y.image (Finset.image φ)) T') := by
  refine ⟨HXBRGAux.atomMap φ, ?_, HXBRGAux.orbitC_image Y T T' φ R hR hTR hinj hcomm⟩
  intro a ha b hb he
  obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ha)
  obtain ⟨B', hB, hbB⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hb)
  have ha' := Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 haA
  have hb' := Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1 hbB
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ha'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb'
  have e : s.image φ = t.image φ := congrArg AtomOf.val he
  have := (HXBRGAux.image_eq_iff_of_injOn hinj (hR s (Finset.mem_filter.1 hs).1) (hR t (Finset.mem_filter.1 ht).1)).1 e
  rw [this]

/-- Deletion: the orbit complex of the faces without a point of `P` is the part of the orbit complex without an atom that meets `P`. -/
theorem orbitC_del (Y : Finset (Finset V)) (T : V → V) (P : V → Prop) :
    orbitC (Y.filter fun s => ∀ v ∈ s, ¬ P v) T = (orbitC Y T).filter fun A => ∀ a ∈ A, ∀ v ∈ a.val, ¬ P v := by
  have h1 : ∀ s, s ∈ atoms (Y.filter fun s => ∀ v ∈ s, ¬ P v) T ↔ s ∈ atoms Y T ∧ ∀ v ∈ s, ¬ P v := by
    intro s
    rw [F16.OrbitApi.mem_atoms_iff, F16.OrbitApi.mem_atoms_iff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨⟨h1, h3, h4, fun t ht hts => h5 t (Finset.mem_filter.2 ⟨ht, fun v hv => h2 v (hts hv)⟩) hts⟩, h2⟩
    · rintro ⟨⟨h1, h3, h4, h5⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3, h4, fun t ht hts => h5 t (Finset.mem_filter.1 ht).1 hts⟩
  ext A
  rw [Finset.mem_filter, F16.OrbitApi.mem_orbitC_iff, F16.OrbitApi.mem_orbitC_iff, Finset.mem_filter]
  constructor
  · rintro ⟨h2, h3, h4⟩
    refine ⟨⟨fun a ha => ?_, h3⟩, fun a ha v hv => h4 v (Finset.mem_biUnion.2 ⟨a, ha, hv⟩)⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (h2 ha)
    exact Finset.mem_map_of_mem _ ((h1 s).1 hs).1
  · rintro ⟨⟨h2, h3⟩, h4⟩
    refine ⟨fun a ha => ?_, h3, fun v hv => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (h2 ha)
      exact Finset.mem_map_of_mem _ ((h1 s).2 ⟨hs, h4 _ ha⟩)
    · obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.1 hv
      exact h4 a ha v hv

theorem sh_complex {K : Finset (Finset V)} (h : SHL.Shellable K) : IsComplex K := by
  obtain ⟨N, F, hN, h1, _⟩ := h
  refine ⟨(h1 _).2 ⟨0, hN, Finset.empty_subset _⟩, fun s hs t hts => ?_⟩
  obtain ⟨i, hi, h⟩ := (h1 s).1 hs
  exact (h1 t).2 ⟨i, hi, hts.trans h⟩

/-- **The link of a vertex of a shellable complex is shellable**, of one dimension less. -/
theorem link_shellable {K : Finset (Finset V)} (h : SHL.Shellable K) {q : V} (hq : {q} ∈ K) :
    SHL.Shellable (link K {q}) ∧ dim (link K {q}) + 1 = dim K := by
  have hK := sh_complex h
  obtain ⟨N, F, hN, h1, h2, h3⟩ := h
  -- the restriction of the facet `F i`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → Finset V, ∀ i x, x ∈ τ i ↔ x ∈ F i ∧ ∃ k < i, (F i).erase x ⊆ F k :=
    ⟨fun i => (F i).filter fun x => ∃ k < i, (F i).erase x ⊆ F k, fun i x => Finset.mem_filter⟩
  have hinj : ∀ i < N, ∀ j < N, F i = F j → i = j := by
    intro i hi j hj e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd e (h3 i j hij hj).1
    · exact hij
    · exact absurd e.symm (h3 j i hij hi).1
  have huniq : ∀ i < N, ∀ j < N, i < j → ∀ S, S ⊆ F i → S ⊆ F j → ¬ τ j ⊆ S := by
    intro i hi j hj hij S hSi hSj hτS
    obtain ⟨_, k, hk, hs, x, hx, he⟩ := h3 i j hij hj
    have hxt : x ∈ τ j := (hτ j x).2 ⟨hx, k, hk, by rw [← he]; exact Finset.inter_subset_left⟩
    have hxS := hτS hxt
    have : x ∈ F k ∩ F j := Finset.mem_inter.2 ⟨hs (Finset.mem_inter.2 ⟨hSi hxS, hSj hxS⟩), hSj hxS⟩
    rw [he] at this; simp at this
  have hex : ∀ S ∈ K, ∃ i < N, τ i ⊆ S ∧ S ⊆ F i := by
    intro S hS
    have hh := (h1 S).1 hS
    refine ⟨Nat.find hh, (Nat.find_spec hh).1, fun x hx => ?_, (Nat.find_spec hh).2⟩
    by_contra hxS
    obtain ⟨_, k, hk, he⟩ := (hτ _ x).1 hx
    exact Nat.find_min hh hk ⟨hk.trans (Nat.find_spec hh).1, fun y hy => he (Finset.mem_erase.2 ⟨fun e => hxS (e ▸ hy), (Nat.find_spec hh).2 hy⟩)⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Finset V → ℕ, ∀ i < N, idx (F i) = i := by
    refine ⟨fun X => if h : ∃ i < N, F i = X then h.choose else 0, fun i hi => ?_⟩
    have h : ∃ k < N, F k = F i := ⟨i, hi, rfl⟩
    simp only [dite_eq_left h]
    exact hinj _ h.choose_spec.1 _ hi h.choose_spec.2
  have hmem : ∀ S, S ∈ link K {q} ↔ q ∉ S ∧ insert q S ∈ K := by
    intro S
    unfold link
    rw [Finset.mem_filter, Finset.disjoint_singleton_right, Finset.union_comm, ← Finset.insert_eq]
    exact ⟨fun h => h.2, fun h => ⟨hK.2 _ h.2 _ (Finset.subset_insert _ _), h⟩⟩
  have hLc : IsComplex (link K {q}) :=
    ⟨(hmem _).2 ⟨by simp, by simpa using hq⟩, fun s hs t hts => (hmem t).2 ⟨fun h => ((hmem s).1 hs).1 (hts h),
      hK.2 _ ((hmem s).1 hs).2 _ (Finset.insert_subset_insert q hts)⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i < N, (F i).card = n := ⟨(F 0).card, fun i hi => by have a := h2 i hi; have b := h2 0 hN; omega⟩
  have hdim : (n : ℤ) = dim K + 1 := by rw [← h2 0 hN, hn 0 hN]
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (Finset V), ∀ G, G ∈ Fs ↔ ∃ i < N, q ∈ F i ∧ G = (F i).erase q :=
    ⟨((Finset.range N).filter fun i => q ∈ F i).image fun i => (F i).erase q, fun G => by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, Finset.mem_range.1 (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2, rfl⟩
      · rintro ⟨i, hi, hq, rfl⟩
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hq⟩, rfl⟩⟩
  have hback : ∀ i < N, q ∈ F i → idx (insert q ((F i).erase q)) = i := fun i hi hqi => by rw [Finset.insert_erase hqi, hidx i hi]
  have hfl := E8Shell.flow (K := link K {q}) hLc (n := n - 1) Fs (fun G => (τ (idx (insert q G))).erase q) (fun G => idx (insert q G)) ?_ ?_ ?_
  · refine ⟨hfl.1, ?_⟩
    have hn1 : 1 ≤ n := by
      obtain ⟨i, hi, hqi⟩ := (h1 _).1 hq
      rw [← hn i hi]; exact Finset.card_pos.2 ⟨q, hqi (Finset.mem_singleton_self q)⟩
    have := hfl.2
    push_cast [hn1] at this
    linarith
  · intro G hG
    obtain ⟨i, hi, hqi, rfl⟩ := (hFs G).1 hG
    refine ⟨(hmem _).2 ⟨by simp, ?_⟩, ?_, ?_⟩
    · rw [Finset.insert_erase hqi]; exact (h1 _).2 ⟨i, hi, Finset.Subset.refl _⟩
    · rw [Finset.card_erase_of_mem hqi, hn i hi]
    · simp only [hback i hi hqi]
      exact Finset.erase_subset_erase q fun x hx => ((hτ i x).1 hx).1
  · intro S hS
    obtain ⟨hqS, hSK⟩ := (hmem S).1 hS
    obtain ⟨i, hi, hi1, hi2⟩ := hex _ hSK
    have hqi : q ∈ F i := hi2 (Finset.mem_insert_self q S)
    refine ⟨(F i).erase q, ⟨(hFs _).2 ⟨i, hi, hqi, rfl⟩, ?_, ?_⟩, ?_⟩
    · simp only [hback i hi hqi]
      intro x hx
      obtain ⟨hxq, hx⟩ := Finset.mem_erase.1 hx
      exact (Finset.mem_insert.1 (hi1 hx)).resolve_left hxq
    · exact fun x hx => Finset.mem_erase.2 ⟨fun e => hqS (e ▸ hx), hi2 (Finset.mem_insert_of_mem hx)⟩
    · rintro G ⟨hG, hG1, hG2⟩
      obtain ⟨j, hj, hqj, rfl⟩ := (hFs G).1 hG
      simp only [hback j hj hqj] at hG1
      have a1 : τ j ⊆ insert q S := fun x hx => by
        by_cases hxq : x = q
        · rw [hxq]; exact Finset.mem_insert_self q S
        · exact Finset.mem_insert_of_mem (hG1 (Finset.mem_erase.2 ⟨hxq, hx⟩))
      have a2 : insert q S ⊆ F j := Finset.insert_subset hqj (hG2.trans (Finset.erase_subset _ _))
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd a1 (huniq i hi j hj hij _ hi2 a2)
      · rw [hij]
      · exact absurd hi1 (huniq j hj i hi hij _ a2 hi2)
  · intro G hG a ha
    obtain ⟨i, hi, hqi, rfl⟩ := (hFs G).1 hG
    simp only [hback i hi hqi] at ha ⊢
    obtain ⟨haq, ha⟩ := Finset.mem_erase.1 ha
    obtain ⟨_, k, hk, he⟩ := (hτ i a).1 ha
    have hqk : q ∈ F k := he (Finset.mem_erase.2 ⟨Ne.symm haq, hqi⟩)
    refine ⟨(F k).erase q, (hFs _).2 ⟨k, hk.trans hi, hqk, rfl⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_erase] at hx ⊢
      exact ⟨hx.2.1, he (Finset.mem_erase.2 ⟨hx.1, hx.2.2⟩)⟩
    · rw [hback k (hk.trans hi) hqk]; exact hk

end Gen

/-! ### The link of an orbit of first weights -/

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-- The word `c'` is the word `c` without the letters in `I`. -/
structure Cut (M : CoxeterMatrix B) (c c' : List B) (I : B → Prop) : Prop where
  mem : ∀ i, i ∈ c ↔ i ∈ c' ∨ I i
  dis : ∀ i ∈ c', ¬ I i
  eu : ∀ a : B →₀ ℝ, (∀ i, I i → a i = 0) → ∀ j ∈ c', eu M c a j = eu M c' a j

theorem Cut.sub {c c' : List B} {I : B → Prop} (h : Cut M c c' I) : ∀ i ∈ c', i ∈ c := fun i hi => (h.mem i).2 (Or.inl hi)

theorem lab_cut {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {a : B →₀ ℝ} :
    IsLab cs c' a ↔ IsLab cs c a ∧ ∀ i, I i → a i = 0 := by
  constructor
  · intro ha
    refine ⟨?_, fun i hi => lab_supp ha i fun hh => h.dis i hh hi⟩
    rcases ha with ⟨h1, h2⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨h1, fun i hi => h2 i fun hh => hi (h.sub i hh)⟩
    · exact Or.inr ⟨i, h.sub i hi, rfl⟩
  · rintro ⟨⟨h1, h2⟩ | ⟨i, hi, rfl⟩, h3⟩
    · refine Or.inl ⟨h1, fun i hi => ?_⟩
      by_cases hI : I i
      · exact h3 i hI
      · exact h2 i fun hh => ((h.mem i).1 hh).elim hi hI
    · refine Or.inr ⟨i, ((h.mem i).1 hi).resolve_right fun hI => ?_, rfl⟩
      have := h3 i hI; rw [nsr_apply, ite_eq_left rfl] at this; norm_num at this

theorem cmp_cut {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {a b : B →₀ ℝ} (ha : IsLab cs c' a) (hb : IsLab cs c' b) :
    Cmp M c a b ↔ Cmp M c' a b := by
  have e : ∀ a b, IsLab cs c' a → IsLab cs c' b → pr b (eu M c a) = pr b (eu M c' a) := fun a b ha hb => pr_congr fun j hj =>
    h.eu a ((lab_cut h).1 ha).2 j (by by_contra hh; exact hj (lab_supp hb j hh))
  unfold Cmp; rw [e a b ha hb, e b a hb ha]

theorem ray_cut {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {a : B →₀ ℝ} (ha : IsLab cs c' a) :
    pj cs c' (ray cs c a) = pj cs c' (ray cs c' a) := (pj_eq_iff cs).2 fun j hj => by
  rw [crd_ray, crd_ray]; unfold mu; rw [h.eu a ((lab_cut h).1 ha).2 j hj]

/-- The vertices `(-α_i, z ω_i)`, `i ∈ I`. -/
noncomputable def cap (cs : CoxeterSystem M W) (c : List B) (I : B → Prop) (z : W) : Finset (CPFVtx B) :=
  (Finset.univ.filter I).image fun i => vx cs c z (-simpleRoot i)

/-- The map of the link: translate by `g⁻¹`, then project to the smaller word. -/
noncomputable def lm (cs : CoxeterSystem M W) (c' : List B) (g : W) (v : CPFVtx B) : CPFVtx B := ⟨v.root, pj cs c' (gr cs g⁻¹ v.pt)⟩

theorem ray_neg_wt (cs : CoxeterSystem M W) (c : List B) (i : B) : ray cs c (-simpleRoot i) = wt cs i := isWt_unique cs (ray_neg cs c i) (wt_spec cs i)

theorem vx_neg_eq {cs : CoxeterSystem M W} {c : List B} {z g : W} (hz : InP cs c z) (hg : InP cs c g) {i : B} :
    vx cs c z (-simpleRoot i) = vx cs c g (-simpleRoot i) ↔ gr cs (g⁻¹ * z) (wt cs i) = wt cs i := by
  unfold vx
  rw [ray_neg_wt]
  constructor
  · intro h
    rw [gr_mul, pj_inj hz hg (congrArg CPFVtx.pt h), gr_inv_gr]
  · intro h
    rw [gr_mul] at h
    have : gr cs z (wt cs i) = gr cs g (wt cs i) := by rw [← h, gr_gr_inv, h]
    rw [this]

theorem lm_vx {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {g z : W} (hg : InP cs c g) {a : B →₀ ℝ}
    (hu : InP cs c' (g⁻¹ * z)) (ha : IsLab cs c' a) : lm cs c' g (vx cs c z a) = vx cs c' (g⁻¹ * z) a := by
  unfold lm vx
  have h1 : pj cs c' (gr cs g⁻¹ (pj cs c (gr cs z (ray cs c a)))) = pj cs c' (gr cs (g⁻¹ * z) (ray cs c a)) := by
    rw [gr_mul, ← pj_pj cs h.sub, pj_gr_pj hg.inv, pj_pj cs h.sub]
  rw [h1, pj_gr_congr hu (ray_cut h ha)]

theorem inP_cut {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {u : W} : InP cs c' u ↔ InP cs c u ∧ ∀ i, I i → gr cs u (wt cs i) = wt cs i := by
  constructor
  · exact fun hu => ⟨hu.mono h.sub, fun i hi => hu i fun hh => h.dis i hh hi⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases hI : I i
    · exact h2 i hI
    · exact h1 i fun hh => ((h.mem i).1 hh).elim hi hI

/-- A face of the link of `cap I g`: its labels are labels of `c'`, its sheet `z` agrees with `g` on the weights of `I`. -/
theorem mem_link_cap {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {D : Set (B →₀ ℝ)} (hID : ∀ i, I i → -simpleRoot i ∈ D)
    {g : W} (hg : InP cs c g) {F : Finset (CPFVtx B)} : F ∈ link (Kc cs c D) (cap cs c I g) ↔
      ∃ (f : Finset (B →₀ ℝ)) (z : W), IsFace cs c' f ∧ (∀ a ∈ f, a ∈ D) ∧ InP cs c z ∧ InP cs c' (g⁻¹ * z) ∧ F = f.image (vx cs c z) := by
  unfold link
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hdis, hU⟩
    obtain ⟨f, z, hf, hfD, hz, e⟩ := mem_Kc.1 hU
    have hIf : ∀ i, I i → -simpleRoot i ∈ f ∧ vx cs c z (-simpleRoot i) = vx cs c g (-simpleRoot i) := by
      intro i hi
      have : vx cs c g (-simpleRoot i) ∈ F ∪ cap cs c I g :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, rfl⟩)
      rw [e] at this
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 this
      have : a = -simpleRoot i := congrArg CPFVtx.root he
      subst this; exact ⟨ha, he⟩
    have hu : InP cs c' (g⁻¹ * z) := (inP_cut h).2 ⟨hg.inv.mul hz, fun i hi => (vx_neg_eq hz hg).1 (hIf i hi).2⟩
    have hF : F = (f.filter fun a => ∀ i, I i → a ≠ -simpleRoot i).image (vx cs c z) := by
      ext v
      rw [Finset.mem_image]
      constructor
      · intro hv
        have : v ∈ F ∪ cap cs c I g := Finset.mem_union_left _ hv
        rw [e] at this
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
        refine ⟨a, Finset.mem_filter.2 ⟨ha, fun i hi he => ?_⟩, rfl⟩
        subst he
        refine Finset.disjoint_left.1 hdis hv ?_
        rw [(hIf i hi).2]
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        have ha' := Finset.mem_filter.1 ha
        have : vx cs c z a ∈ F ∪ cap cs c I g := by rw [e]; exact Finset.mem_image_of_mem _ ha'.1
        rcases Finset.mem_union.1 this with hh | hh
        · exact hh
        · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 hh
          exact absurd (congrArg CPFVtx.root he).symm (ha'.2 i (Finset.mem_filter.1 hi).2)
    have hl : ∀ a ∈ f.filter fun a => ∀ i, I i → a ≠ -simpleRoot i, IsLab cs c' a := fun a ha => by
      have ha' := Finset.mem_filter.1 ha
      exact (lab_cut h).2 ⟨hf.1 a ha'.1, fun i hi => (hf.2 _ (hIf i hi).1 a ha'.1 (Ne.symm (ha'.2 i hi))).1 i rfl⟩
    exact ⟨_, z, ⟨hl, fun a ha b hb hab => (cmp_cut h (hl a ha) (hl b hb)).1 (hf.2 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab)⟩,
      fun a ha => hfD a (Finset.mem_filter.1 ha).1, hz, hu, hF⟩
  · rintro ⟨f, z, hf, hfD, hz, hu, rfl⟩
    have h0 : ∀ a ∈ f, ∀ i, I i → a i = 0 := fun a ha => ((lab_cut h).1 (hf.1 a ha)).2
    have hneg : ∀ i, I i → -simpleRoot i ∉ f := fun i hi hh => by
      have := h0 _ hh i hi; rw [nsr_apply, ite_eq_left rfl] at this; norm_num at this
    have hfc : IsFace cs c f := ⟨fun a ha => ((lab_cut h).1 (hf.1 a ha)).1, fun a ha b hb hab =>
      (cmp_cut h (hf.1 a ha) (hf.1 b hb)).2 (hf.2 a ha b hb hab)⟩
    have hcap : cap cs c I g = ((Finset.univ.filter I).image fun i => (-simpleRoot i : B →₀ ℝ)).image (vx cs c z) := by
      unfold cap; rw [Finset.image_image]
      exact Finset.image_congr fun i hi => ((vx_neg_eq hz hg).2 (((inP_cut h).1 hu).2 i (Finset.mem_filter.1 hi).2)).symm
    refine ⟨mem_Kc.2 ⟨f, z, hfc, hfD, hz, rfl⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨i, hi, he⟩ := Finset.mem_image.1 hv'
      have e1 : (-simpleRoot i : B →₀ ℝ) = a := congrArg CPFVtx.root he
      exact hneg i (Finset.mem_filter.1 hi).2 (e1 ▸ ha)
    · rw [hcap, ← Finset.image_union]
      have hm : ∀ a, a ∈ (Finset.univ.filter I).image (fun i => (-simpleRoot i : B →₀ ℝ)) → ∃ i, I i ∧ a = -simpleRoot i := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha; exact ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
      refine mem_Kc.2 ⟨_, z, ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, fun a ha => ?_, hz, rfl⟩
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact hfc.1 a ha
        · obtain ⟨i, hi, rfl⟩ := hm a ha; exact Or.inr ⟨i, (h.mem i).2 (Or.inr hi), rfl⟩
      · have neg_c : ∀ i, I i → ∀ b, b ≠ -simpleRoot i → (b ∈ f ∨ ∃ k, I k ∧ b = -simpleRoot k) → Cmp M c (-simpleRoot i) b := by
          intro i hi b hne hb
          rcases hb with hb | ⟨k, hk, rfl⟩
          · refine ⟨fun j hj => ?_, fun j hj => ?_, fun hh => absurd ⟨i, rfl⟩ hh⟩
            · rw [← nsr_inj hj]; exact h0 b hb i hi
            · subst hj; rw [nsr_apply, ite_eq_right]; rintro rfl; exact hne rfl
          · refine ⟨fun j hj => ?_, fun j hj => ?_, fun hh => absurd ⟨i, rfl⟩ hh⟩
            · rw [← nsr_inj hj, nsr_apply, ite_eq_right]; rintro rfl; exact hne rfl
            · rw [← nsr_inj hj, nsr_apply, ite_eq_right]; rintro rfl; exact hne rfl
        have cl : ∀ b, b ∈ f ∪ (Finset.univ.filter I).image (fun i => (-simpleRoot i : B →₀ ℝ)) → b ∈ f ∨ ∃ k, I k ∧ b = -simpleRoot k :=
          fun b hb => (Finset.mem_union.1 hb).imp id (hm b)
        rcases cl a ha with ha' | ⟨i, hi, rfl⟩
        · rcases cl b hb with hb' | ⟨k, hk, rfl⟩
          · exact hfc.2 a ha' b hb' hab
          · exact (neg_c k hk a hab (Or.inl ha')).symm
        · exact neg_c i hi b (Ne.symm hab) (cl b hb)
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact hfD a ha
        · obtain ⟨i, hi, rfl⟩ := hm a ha; exact hID i hi

/-- the link of `cap I g` is carried onto the complex of the smaller word, on the labels of `D` that are labels of `c'`. -/
theorem link_image {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {D : Set (B →₀ ℝ)} (hID : ∀ i, I i → -simpleRoot i ∈ D)
    {g : W} (hg : InP cs c g) : (link (Kc cs c D) (cap cs c I g)).image (Finset.image (lm cs c' g)) = Kc cs c' D := by
  ext F
  rw [Finset.mem_image, mem_Kc]
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨f, z, hf, hfD, _, hu, rfl⟩ := (mem_link_cap h hID hg).1 hG
    refine ⟨f, g⁻¹ * z, hf, hfD, hu, ?_⟩
    rw [Finset.image_image]; exact Finset.image_congr fun a ha => lm_vx h hg hu (hf.1 a ha)
  · rintro ⟨f, u, hf, hfD, hu, rfl⟩
    have e : g⁻¹ * (g * u) = u := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    refine ⟨_, (mem_link_cap h hID hg).2 ⟨f, g * u, hf, hfD, hg.mul (hu.mono h.sub), by rw [e]; exact hu, rfl⟩, ?_⟩
    rw [Finset.image_image]
    refine Finset.image_congr fun a ha => ?_
    have := lm_vx h (z := g * u) hg (by rw [e]; exact hu) (hf.1 a ha)
    rw [e] at this; exact this

end MSL

namespace MSL

open MSTHM2

open F1 F74 E8Shell
open scoped Classical

/-- each form has a weak sign on each cone; for each ray `a` of each
cone one form vanishes on the other rays of the cone and not on `a`. -/
theorem fan_shellable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) (H : Finset (Module.Dual ℝ U))
    (hsgn : ∀ h ∈ H, ∀ c ∈ Φ, (∀ a ∈ c, 0 ≤ h (ρ a)) ∨ ∀ a ∈ c, h (ρ a) ≤ 0)
    (hwall : ∀ c ∈ Φ, ∀ a ∈ c, ∃ h ∈ H, (∀ b ∈ c, b ≠ a → h (ρ b) = 0) ∧ h (ρ a) ≠ 0) :
    SHL.Shellable Φ ∧ (Module.finrank ℝ E : ℤ) = dim Φ + 1 := by
  have hΦ := hF.1
  obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank ℝ E := ⟨_, rfl⟩
  have hle : ∀ F ∈ Φ, F.card ≤ n := by
    intro F hFΦ
    have h1 := hF.2.2.1 F hFΦ
    have h2 : LinearIndependent ℝ (fun a : F => (⟨ρ a, hF.2.1 F hFΦ a a.2⟩ : E)) := LinearIndependent.of_comp E.subtype h1
    have := h2.fintype_card_le_finrank
    rwa [Fintype.card_coe, ← hn] at this
  -- a generic direction
  obtain ⟨w, hwE, hgen⟩ : ∃ w ∈ E, ∀ F ∈ Φ, ∀ l : ι → ℝ, w = ∑ a ∈ F, l a • ρ a → F.card = n := by
    have h1 : ∀ S : {S // S ∈ Φ ∧ S.card < n}, (Submodule.span ℝ ((S.1.image ρ : Finset U) : Set U)).comap E.subtype ≠ ⊤ := by
      rintro ⟨S, hS, hlt⟩ htop
      have h2 : E ≤ Submodule.span ℝ ((S.image ρ : Finset U) : Set U) := fun x hx => by
        have : (⟨x, hx⟩ : E) ∈ (Submodule.span ℝ ((S.image ρ : Finset U) : Set U)).comap E.subtype := by rw [htop]; trivial
        exact this
      have h3 := Submodule.finrank_mono h2
      have h4 := finrank_span_finset_le_card (R := ℝ) (S.image ρ)
      have h5 : (S.image ρ).card ≤ S.card := Finset.card_image_le
      unfold Set.finrank at h4
      omega
    haveI : Finite {S // S ∈ Φ ∧ S.card < n} := Finite.of_injective (fun S => (⟨S.1, S.2.1⟩ : {S // S ∈ Φ})) fun S T h => Subtype.ext (congrArg (fun x => x.1) h)
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ h1
    refine ⟨x, x.2, fun F hFΦ l hl => le_antisymm (hle F hFΦ) (not_lt.1 fun hlt => hx ⟨F, hFΦ, hlt⟩ ?_)⟩
    change (x : U) ∈ Submodule.span ℝ ((F.image ρ : Finset U) : Set U)
    rw [hl]
    exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem ρ ha)))
  have hne : ∀ F ∈ Φ, ∀ l : ι → ℝ, w = ∑ a ∈ F, l a • ρ a → ∀ a ∈ F, l a ≠ 0 := by
    intro F hFΦ l hl a ha h0
    have h1 : w = ∑ b ∈ F.erase a, l b • ρ b := by rw [hl, ← Finset.add_sum_erase F _ ha, h0, zero_smul, zero_add]
    have h2 := hgen _ (hΦ.2 F hFΦ _ (Finset.erase_subset a F)) l h1
    have h3 := hgen F hFΦ l hl
    have h4 := Finset.card_erase_lt_of_mem ha
    omega
  obtain ⟨P, hP⟩ : ∃ P : Finset ι → (ι → ℝ) → Prop, ∀ F l, P F l ↔ F ∈ Φ ∧ w = ∑ b ∈ F, l b • ρ b := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (Finset ι), ∀ F, F ∈ Fs ↔ ∃ l, P F l :=
    ⟨Φ.filter fun F => ∃ l, P F l, fun F => by rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun ⟨l, h⟩ => ⟨((hP F l).1 h).1, l, h⟩⟩⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset ι → Finset ι, ∀ F l, P F l → ∀ a, a ∈ R F ↔ a ∈ F ∧ 0 < l a := by
    refine ⟨fun F => F.filter fun a => ∃ l, P F l ∧ 0 < l a, fun F l h a => ?_⟩
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨ha, l', h', h0⟩
      refine ⟨ha, ?_⟩
      rwa [coord_unique (hF.2.2.1 F ((hP _ _).1 h).1) (((hP _ _).1 h).2.symm.trans ((hP _ _).1 h').2) a ha]
    · rintro ⟨ha, h0⟩; exact ⟨ha, l, h, h0⟩
  have hsum : ∀ (h : Module.Dual ℝ U) (F : Finset ι) (l : ι → ℝ), h (∑ a ∈ F, l a • ρ a) = ∑ a ∈ F, l a * h (ρ a) := fun h F l => by
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  obtain ⟨p, hp⟩ : ∃ p : Module.Dual ℝ U → Finset ι → ℝ, ∀ h F, p h F = ∑ a ∈ F, h (ρ a) := ⟨_, fun _ _ => rfl⟩
  rw [← hn]
  refine flow hΦ (n := n) Fs R (fun F => (H.filter fun h => 0 < p h F * h w).card) ?_ ?_ ?_
  · (intro F hFm
     obtain ⟨l, h⟩ := (hFs F).1 hFm
     exact ⟨((hP _ _).1 h).1, hgen F ((hP _ _).1 h).1 l ((hP _ _).1 h).2, fun a ha => ((hR F l h a).1 ha).1⟩)
  · (intro S hS
     obtain ⟨F, hFΦ, hSF, l, hl, hle'⟩ := exists_far hF hwE hS
     have hlt : ∀ a ∈ F, a ∉ S → l a < 0 := fun a ha haS => lt_of_le_of_ne (hle' a ha haS) (hne F hFΦ l hl a ha)
     have hPF : P F l := (hP _ _).2 ⟨hFΦ, hl⟩
     refine ⟨F, ⟨(hFs F).2 ⟨l, hPF⟩, fun a ha => ?_, hSF⟩, ?_⟩
     · obtain ⟨h1, h2⟩ := (hR F l hPF a).1 ha
       by_contra haS
       exact absurd (hlt a h1 haS) (not_lt.2 h2.le)
     · rintro G ⟨hG, hRS, hSG⟩
       obtain ⟨m, hm⟩ := (hFs G).1 hG
       obtain ⟨hGΦ, hmw⟩ := (hP _ _).1 hm
       refine unique_far hF hGΦ hFΦ hSG hSF hmw hl (fun b hb hbS => ?_) hlt
       exact lt_of_le_of_ne (not_lt.1 fun h => hbS (hRS ((hR G m hm b).2 ⟨hb, h⟩))) (hne G hGΦ m hmw b hb))
  · (intro F hFm a haR
     obtain ⟨l, h⟩ := (hFs F).1 hFm
     obtain ⟨hFΦ, hl⟩ := (hP _ _).1 h
     obtain ⟨haF, hla⟩ := (hR F l h a).1 haR
     obtain ⟨F', hF'Φ, hsub, m, hm, hm0⟩ := exists_far hF (hF.2.1 F hFΦ a haF) (hΦ.2 F hFΦ _ (Finset.erase_subset a F))
     have hwF' : w = ∑ b ∈ F', (l a * m b + if b ∈ F.erase a then l b else 0) • ρ b := by
       simp only [add_smul, Finset.sum_add_distrib, mul_smul]
       rw [← Finset.smul_sum, ← hm, ← sum_zero_off hsub l, hl]
       exact (Finset.add_sum_erase F (fun b => l b • ρ b) haF).symm
     refine ⟨F', (hFs F').2 ⟨_, (hP _ _).2 ⟨hF'Φ, hwF'⟩⟩, hsub, ?_⟩
     -- a form that vanishes on the wall
     have van : ∀ h ∈ H, (∀ b ∈ F.erase a, h (ρ b) = 0) → h w = l a * h (ρ a) ∧ p h F = h (ρ a) ∧ p h F' * h (ρ a) ≤ 0 := by
       intro h hh h0
       refine ⟨?_, ?_, ?_⟩
       · rw [hl, hsum, ← Finset.add_sum_erase F _ haF, Finset.sum_eq_zero, add_zero]
         intro b hb; rw [h0 b hb, mul_zero]
       · rw [hp, ← Finset.add_sum_erase F _ haF, Finset.sum_eq_zero h0, add_zero]
       · have e : h (ρ a) = ∑ b ∈ F', m b * h (ρ b) := by rw [← hsum, ← hm]
         rcases hsgn h hh F' hF'Φ with h1 | h1
         · refine mul_nonpos_of_nonneg_of_nonpos (by rw [hp]; exact Finset.sum_nonneg h1) (e ▸ Finset.sum_nonpos fun b hb => ?_)
           by_cases hbS : b ∈ F.erase a
           · rw [h0 b hbS, mul_zero]
           · exact mul_nonpos_of_nonpos_of_nonneg (hm0 b hb hbS) (h1 b hb)
         · refine mul_nonpos_of_nonpos_of_nonneg (by rw [hp]; exact Finset.sum_nonpos h1) (e ▸ Finset.sum_nonneg fun b hb => ?_)
           by_cases hbS : b ∈ F.erase a
           · rw [h0 b hbS, mul_zero]
           · exact mul_nonneg_of_nonpos_of_nonpos (hm0 b hb hbS) (h1 b hb)
     -- a form with a nonzero value on the wall has the same sign on both sides
     have sgn : ∀ h ∈ H, ∀ G ∈ Φ, ∀ b ∈ G, (0 < h (ρ b) → 0 < p h G) ∧ (h (ρ b) < 0 → p h G < 0) := by
       intro h hh G hG b hb
       rw [hp]
       rcases hsgn h hh G hG with h1 | h1
       · exact ⟨fun h2 => Finset.sum_pos' h1 ⟨b, hb, h2⟩, fun h2 => absurd (h1 b hb) (not_le.2 h2)⟩
       · exact ⟨fun h2 => absurd (h1 b hb) (not_le.2 h2), fun h2 => Finset.sum_neg' h1 ⟨b, hb, h2⟩⟩
     refine Finset.card_lt_card ⟨fun h hh => ?_, fun hss => ?_⟩
     · obtain ⟨hhH, hpos⟩ := Finset.mem_filter.1 hh
       refine Finset.mem_filter.2 ⟨hhH, ?_⟩
       by_cases h0 : ∀ b ∈ F.erase a, h (ρ b) = 0
       · obtain ⟨e1, e2, e3⟩ := van h hhH h0
         rw [e1] at hpos ⊢; rw [e2]
         have : h (ρ a) ≠ 0 := fun hz => by rw [hz] at hpos; simp at hpos
         have := mul_self_pos.2 this
         nlinarith
       · push Not at h0
         obtain ⟨b, hb, hb0⟩ := h0
         have s1 := sgn h hhH F hFΦ b (Finset.mem_of_mem_erase hb)
         have s2 := sgn h hhH F' hF'Φ b (hsub hb)
         rcases lt_or_gt_of_ne hb0 with h2 | h2
         · have h3 : h w < 0 := by
             by_contra hc; have := mul_nonpos_of_nonpos_of_nonneg (s2.2 h2).le (not_lt.1 hc); linarith
           exact mul_pos_of_neg_of_neg (s1.2 h2) h3
         · have h3 : 0 < h w := by
             by_contra hc; have := mul_nonpos_of_nonneg_of_nonpos (s2.1 h2).le (not_lt.1 hc); linarith
           exact mul_pos (s1.1 h2) h3
     · obtain ⟨h, hh, h0, h1⟩ := hwall F hFΦ a haF
       obtain ⟨e1, e2, e3⟩ := van h hh fun b hb => h0 b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
       have h2 := mul_self_pos.2 h1
       have h3 := (Finset.mem_filter.1 (hss (Finset.mem_filter.2 ⟨hh, by rw [e1, e2]; nlinarith⟩))).2
       rw [e1] at h3
       nlinarith)

end MSL

namespace MSL

open MSTHM2

open F1 F16 L84F
open scoped Classical

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### The link of an orbit vertex -/

theorem tws_cut {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {τ : Equiv.Perm B} {w w' : W} (hT : Tws cs c τ w)
    (hI : ∀ i, I (τ i) ↔ I i) (hw : InP cs c' w') : Tws cs c' τ w' := by
  have hm : ∀ i, τ i ∈ c' ↔ i ∈ c' := by
    have e : ∀ i, i ∈ c' ↔ i ∈ c ∧ ¬ I i := fun i => ⟨fun hi => ⟨h.sub i hi, h.dis i hi⟩, fun hi => ((h.mem i).1 hi.1).resolve_right hi.2⟩
    intro i; rw [e, e, hT.mem, hI]
  refine ⟨hT.diag, hm, fun a j => ?_, hw⟩
  by_cases hj : j ∈ c'
  swap
  · rw [eu_notMem hj, eu_notMem fun hh => hj ((hm j).1 hh)]
  -- `a` with the coordinates in `I` removed
  obtain ⟨b, hb⟩ : ∃ b : B →₀ ℝ, ∀ i, b i = if I i then 0 else a i :=
    ⟨Finsupp.equivFunOnFinite.symm fun i => if I i then 0 else a i, fun i => rfl⟩
  have h1 : eu M c' a j = eu M c' b j := eu_congr (fun i hi => by rw [hb, ite_eq_right (h.dis i hi)]) j
  have h2 : eu M c' (tw τ a) (τ j) = eu M c' (tw τ b) (τ j) := eu_congr (fun i hi => by
    obtain ⟨k, rfl⟩ := τ.surjective i
    rw [tw_apply, tw_apply, hb, ite_eq_right (h.dis k ((hm k).1 hi))]) _
  rw [h1, h2, ← h.eu b (fun i hi => by rw [hb, ite_eq_left hi]) j hj, ← h.eu (tw τ b) (fun i hi => by
    obtain ⟨k, rfl⟩ := τ.surjective i
    rw [tw_apply, hb, ite_eq_left ((hI k).1 hi)]) (τ j) ((hm j).2 hj), hT.eu]

/-- The orbit complex of the link of `cap I g` is the orbit complex of the smaller word, for the conjugate map `w' = g⁻¹ w g`. -/
theorem orbit_lm {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {τ : Equiv.Perm B} {w w' g : W} (hT : Tws cs c τ w)
    (hT' : Tws cs c' τ w') (hg : InP cs c g) (hc : ∀ x, Am cs τ w' x = gr cs g⁻¹ (Am cs τ w (gr cs g x))) {D : Set (B →₀ ℝ)}
    (hID : ∀ i, I i → -simpleRoot i ∈ D) :
    Rel (orbitC (link (Kc cs c D) (cap cs c I g)) (Tm cs c τ w)) (orbitC (Kc cs c' D) (Tm cs c' τ w')) := by
  rw [← link_image h hID hg]
  refine orbit_rel _ _ _ (lm cs c' g) {v | ∃ (a : B →₀ ℝ) (z : W), InP cs c z ∧ InP cs c' (g⁻¹ * z) ∧ v = vx cs c z a} ?_ ?_ ?_ ?_
  · intro s hs v hv
    obtain ⟨f, z, _, _, hz, hu, rfl⟩ := (mem_link_cap h hID hg).1 hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨a, z, hz, hu, rfl⟩
  · intro s hs v hv
    obtain ⟨f, z, _, _, hz, hu, rfl⟩ := (mem_link_cap h hID hg).1 hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨z', hz', h1, h2⟩ := Tm_vx hT hz
    refine ⟨tw τ a, z', hz', fun j hj => ?_, h2 a⟩
    obtain ⟨k, rfl⟩ := τ.surjective j
    have hk : k ∉ c' := fun hh => hj ((hT'.mem k).2 hh)
    have e1 : gr cs z (wt cs k) = gr cs g (wt cs k) := by
      have := hu k hk; rw [gr_mul] at this
      rw [← this, gr_gr_inv, this]
    have e2 : Am cs τ w' (wt cs k) = wt cs (τ k) := by unfold Am; rw [tw_wt cs hT.diag, hT'.inP _ hj]
    rw [gr_mul, ← tw_wt cs hT.diag, ← h1, e1, ← hc, e2, tw_wt cs hT.diag]
  · rintro _ ⟨a, z, hz, hu, rfl⟩ _ ⟨b, y, hy, hv, rfl⟩ he
    have hab : a = b := congrArg CPFVtx.root he
    subst hab
    have h1 : pj cs c' (gr cs g⁻¹ (pj cs c (gr cs z (ray cs c a)))) = pj cs c' (gr cs g⁻¹ (pj cs c (gr cs y (ray cs c a)))) := congrArg CPFVtx.pt he
    rw [← pj_pj cs h.sub, pj_gr_pj hg.inv, pj_pj cs h.sub, ← gr_mul, ← pj_pj cs h.sub (gr cs g⁻¹ (pj cs c (gr cs y (ray cs c a)))), pj_gr_pj hg.inv,
      pj_pj cs h.sub, ← gr_mul] at h1
    have h2 := pj_inj hu hv h1
    rw [gr_mul, gr_mul] at h2
    have h3 := gr_inj cs _ h2
    unfold vx; rw [h3]
  · intro s _ v _
    unfold Tm lm
    have h1 : pj cs c' (Am cs τ w' (pj cs c' (gr cs g⁻¹ v.pt))) = pj cs c' (gr cs g⁻¹ (Am cs τ w v.pt)) := by
      rw [Am_congr hT' (pj_pj cs (fun _ h => h) _), hc, gr_gr_inv]
    have h2 : pj cs c' (gr cs g⁻¹ (pj cs c (Am cs τ w v.pt))) = pj cs c' (gr cs g⁻¹ (Am cs τ w v.pt)) := by
      rw [← pj_pj cs h.sub, pj_gr_pj hg.inv, pj_pj cs h.sub]
    simp only [h1, h2]

/-- `I` is one orbit of the diagram map. -/
structure Orb (τ : Equiv.Perm B) (I : B → Prop) : Prop where
  stab : ∀ i, I (τ i) ↔ I i
  trans : ∀ i j, I i → I j → ∃ k : ℕ, (τ ^ k) i = j

/-- `cap I g` is an atom as soon as the map carries its vertices to its vertices. -/
theorem cap_atom {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w g : W} {I : B → Prop} (hI : Orb τ I) {i₀ : B} (hi₀ : I i₀) {D : Set (B →₀ ℝ)}
    (hcap : cap cs c I g ∈ Kc cs c D) (hst : ∀ i, I i → Tm cs c τ w (vx cs c g (-simpleRoot i)) = vx cs c g (-simpleRoot (τ i))) :
    cap cs c I g ∈ atoms (Kc cs c D) (Tm cs c τ w) := by
  have hm : ∀ v, v ∈ cap cs c I g ↔ ∃ i, I i ∧ v = vx cs c g (-simpleRoot i) := fun v => by
    unfold cap; rw [Finset.mem_image]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, (Finset.mem_filter.1 hi).2, e.symm⟩, fun ⟨i, hi, e⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, e.symm⟩⟩
  rw [F16.OrbitApi.mem_atoms_iff]
  refine ⟨hcap, ⟨_, (hm _).2 ⟨i₀, hi₀, rfl⟩⟩, ?_, ?_⟩
  · ext v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (hm u).1 hu
      exact (hm _).2 ⟨τ i, (hI.stab i).2 hi, hst i hi⟩
    · intro hv
      obtain ⟨i, hi, rfl⟩ := (hm v).1 hv
      obtain ⟨k, rfl⟩ := τ.surjective i
      exact ⟨_, (hm _).2 ⟨k, (hI.stab k).1 hi, rfl⟩, hst k ((hI.stab k).1 hi)⟩
  · intro t _ hts htne htT
    refine Finset.Subset.antisymm hts fun v hv => ?_
    obtain ⟨j, hj, rfl⟩ := (hm v).1 hv
    obtain ⟨u, hu⟩ := htne
    obtain ⟨i, hi, rfl⟩ := (hm u).1 (hts hu)
    have key : ∀ k : ℕ, I ((τ ^ k) i) ∧ vx cs c g (-simpleRoot ((τ ^ k) i)) ∈ t := by
      intro k
      induction k with
      | zero => exact ⟨hi, hu⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        refine ⟨(hI.stab _).2 ih.1, ?_⟩
        rw [← hst _ ih.1, ← htT]; exact Finset.mem_image_of_mem _ ih.2
    obtain ⟨k, rfl⟩ := hI.trans i j hi hj
    exact (key k).2

theorem link_atom {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} (hY : IsComplex Y) {T : V → V} {q : AtomOf V} (hq : {q} ∈ orbitC Y T) :
    link (orbitC Y T) {q} = orbitC (link Y q.val) T := by
  have := (F39.Restrict.link_orbitC Y hY T {q} hq).1
  rwa [Finset.singleton_biUnion] at this

theorem orbit_link {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {τ : Equiv.Perm B} {w : W} (hT : Tws cs c τ w)
    (hI : Orb τ I) {D : Set (B →₀ ℝ)} (hID : ∀ i, I i → -simpleRoot i ∈ D) {q : AtomOf (CPFVtx B)}
    (hq : {q} ∈ orbitC (Kc cs c D) (Tm cs c τ w)) {v : CPFVtx B} (hv : v ∈ q.val) {i₀ : B} (hi₀ : I i₀) (hvi : v.root = -simpleRoot i₀) :
    ∃ w' g, Tws cs c τ w' ∧ Tws cs c' τ w' ∧ InP cs c g ∧ (∀ x, Am cs τ w' x = gr cs g⁻¹ (Am cs τ w (gr cs g x))) ∧
      Rel (link (orbitC (Kc cs c D) (Tm cs c τ w)) {q}) (orbitC (Kc cs c' D) (Tm cs c' τ w')) := by
  have hqa : q.val ∈ atoms (Kc cs c D) (Tm cs c τ w) := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hq).1 (Finset.mem_singleton_self q)); exact hs
  obtain ⟨hqK, _, hqT, hqmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hqa
  obtain ⟨f, g, hf, hfD, hg, hqe⟩ := mem_Kc.1 hqK
  have hroot : ∀ u ∈ q.val, u.root ∈ f ∧ u = vx cs c g u.root := fun u hu => by
    rw [hqe] at hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu; exact ⟨ha, rfl⟩
  have hfv : ∀ a ∈ f, vx cs c g a ∈ q.val := fun a ha => by rw [hqe]; exact Finset.mem_image_of_mem _ ha
  have hst : ∀ i, -simpleRoot i ∈ f → -simpleRoot (τ i) ∈ f ∧ Tm cs c τ w (vx cs c g (-simpleRoot i)) = vx cs c g (-simpleRoot (τ i)) := by
    intro i hi
    have h1 : Tm cs c τ w (vx cs c g (-simpleRoot i)) ∈ q.val := by
      have := Finset.mem_image_of_mem (Tm cs c τ w) (hfv _ hi)
      rwa [hqT] at this
    have h2 := hroot _ h1
    have h3 : (Tm cs c τ w (vx cs c g (-simpleRoot i))).root = -simpleRoot (τ i) := by
      change tw τ (-simpleRoot i) = _; rw [map_neg, tw_simple]
    rw [h3] at h2; exact h2
  have hIf : ∀ j, I j → -simpleRoot j ∈ f := by
    intro j hj
    have h0 : -simpleRoot i₀ ∈ f := hvi ▸ (hroot v hv).1
    obtain ⟨k, rfl⟩ := hI.trans i₀ j hi₀ hj
    have : ∀ k : ℕ, -simpleRoot ((τ ^ k) i₀) ∈ f := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hst _ ih).1
    exact this k
  have hsub : cap cs c I g ⊆ q.val := fun u hu => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu; exact hfv _ (hIf i (Finset.mem_filter.1 hi).2)
  have hcapa := cap_atom (cs := cs) (c := c) (τ := τ) (w := w) (g := g) hI hi₀ (D := D) ((Kc_complex cs c D).2 _ hqK _ hsub) fun i hi => (hst i (hIf i hi)).2
  obtain ⟨hcK, hcne, hcT, _⟩ := F16.OrbitApi.mem_atoms_iff.1 hcapa
  have hqc : cap cs c I g = q.val := hqmin _ hcK hsub hcne hcT
  obtain ⟨g', hg'⟩ := exists_theta cs hT.diag g
  have hconj : ∀ x, Am cs τ (g⁻¹ * w * g') x = gr cs g⁻¹ (Am cs τ w (gr cs g x)) := fun x => by unfold Am; rw [gr_mul, gr_mul, hg']
  have hw : InP cs c (g⁻¹ * w * g') := (hg.inv.mul hT.inP).mul (theta_inP hT.diag hT.mem hg' hg)
  have hTc : Tws cs c τ (g⁻¹ * w * g') := ⟨hT.diag, hT.mem, hT.eu, hw⟩
  have hw' : InP cs c' (g⁻¹ * w * g') := (inP_cut h).2 ⟨hw, fun j hj => by
    obtain ⟨k, rfl⟩ := τ.surjective j
    have h1 : pj cs c (Am cs τ w (pj cs c (gr cs g (ray cs c (-simpleRoot k))))) = pj cs c (gr cs g (ray cs c (-simpleRoot (τ k)))) :=
      congrArg CPFVtx.pt (hst k (hIf k ((hI.stab k).1 hj))).2
    rw [Am_congr hT (pj_pj cs (fun _ h => h) _), ray_neg_wt, ray_neg_wt] at h1
    have h2 : Am cs τ w (gr cs g (wt cs k)) = gr cs (g * (g⁻¹ * w * g')) (wt cs (τ k)) := by
      rw [gr_mul, ← tw_wt cs hT.diag]
      change _ = gr cs g (Am cs τ (g⁻¹ * w * g') (wt cs k))
      rw [hconj, gr_gr_inv]
    rw [h2] at h1
    have h3 := pj_inj (hg.mul hw) hg h1
    rw [gr_mul] at h3
    exact gr_inj cs g h3⟩
  refine ⟨g⁻¹ * w * g', g, hTc, tws_cut h hT hI.stab hw', hg, hconj, ?_⟩
  rw [link_atom (Kc_complex cs c D) hq, ← hqc]
  exact orbit_lm h hT (tws_cut h hT hI.stab hw') hg hconj hID

/-- The complex with a conjugate map is isomorphic to the complex. -/
theorem orbit_conj {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w w' g : W} (hT : Tws cs c τ w) (hT' : Tws cs c τ w') (hg : InP cs c g)
    (hc : ∀ x, Am cs τ w' x = gr cs g⁻¹ (Am cs τ w (gr cs g x))) (D : Set (B →₀ ℝ)) :
    Rel (orbitC (Kc cs c D) (Tm cs c τ w)) (orbitC (Kc cs c D) (Tm cs c τ w')) := by
  have hC : Cut M c c fun _ => False := ⟨fun i => by simp, fun _ _ h => h, fun _ _ _ _ => rfl⟩
  have h1 := orbit_lm hC hT hT' hg hc (D := D) (fun _ h => h.elim)
  have h2 : cap cs c (fun _ => False) g = ∅ := by unfold cap; simp
  have h3 : ∀ K : Finset (Finset (CPFVtx B)), link K ∅ = K := fun K => by
    unfold link; exact Finset.filter_true_of_mem fun s hs => ⟨Finset.disjoint_empty_right s, by rwa [Finset.union_empty]⟩
  rwa [h2, h3] at h1

/-- The labels `-α_i`. -/
def NegL (B : Type) : Set (B →₀ ℝ) := {a | Neg a}

/-- removing one orbit of letters lowers the dimension of the first slice by one. -/
theorem base_dim {cs : CoxeterSystem M W} {c c' : List B} {I : B → Prop} (h : Cut M c c' I) {τ : Equiv.Perm B} {w : W} (hT : Tws cs c τ w)
    (hT' : Tws cs c' τ w) (hI : Orb τ I) {i₀ : B} (hi₀ : I i₀) (hS : SHL.Shellable (orbitC (Kc cs c (NegL B)) (Tm cs c τ w))) :
    SHL.Shellable (orbitC (Kc cs c' (NegL B)) (Tm cs c' τ w)) ∧
      dim (orbitC (Kc cs c' (NegL B)) (Tm cs c' τ w)) + 1 = dim (orbitC (Kc cs c (NegL B)) (Tm cs c τ w)) := by
  have hID : ∀ i, I i → -simpleRoot i ∈ NegL B := fun i _ => ⟨i, rfl⟩
  have h1 := InP.one cs c
  have hcap : cap cs c I 1 ∈ Kc cs c (NegL B) := by
    have := (mem_link_cap h hID h1 (F := ∅)).2 ⟨∅, 1, ⟨by simp, by simp⟩, by simp, h1, by rw [inv_one, one_mul]; exact InP.one cs c', by simp⟩
    have := (Finset.mem_filter.1 this).2.2
    rwa [Finset.empty_union] at this
  have hat := cap_atom (cs := cs) (c := c) (τ := τ) (w := w) (g := 1) hI hi₀ hcap fun i hi => by
    obtain ⟨z', hz', e1, e2⟩ := Tm_vx hT h1
    rw [e2, map_neg, tw_simple]
    refine (vx_neg_eq hz' h1).2 ?_
    rw [inv_one, one_mul, ← tw_wt cs hT.diag, ← e1, gr_one]
    unfold Am; rw [tw_wt cs hT.diag]
    exact ((inP_cut h).1 hT'.inP).2 _ ((hI.stab i).2 hi)
  have hq : {(⟨cap cs c I 1⟩ : AtomOf (CPFVtx B))} ∈ orbitC (Kc cs c (NegL B)) (Tm cs c τ w) := by
    rw [F16.OrbitApi.mem_orbitC_iff, Finset.singleton_biUnion]
    refine ⟨fun a ha => ?_, hcap⟩
    rw [Finset.mem_singleton.1 ha]; exact Finset.mem_map.2 ⟨_, hat, rfl⟩
  have h2 := link_shellable hS hq
  rw [link_atom (Kc_complex cs c _) hq] at h2
  have h3 := (orbit_lm h hT hT' h1 (fun x => by rw [inv_one, gr_one, gr_one]) hID).down h2.1
  exact ⟨h3.1, by rw [h3.2]; exact h2.2⟩

end MSL

namespace MSL

open MSTHM2

open F1 F16 F74 L84F
open scoped Classical

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### The first slice: the Coxeter complex of the letters of the word -/

/-- The vertex `(-α_i, z ω_i)`. -/
noncomputable def nv (cs : CoxeterSystem M W) (c : List B) (z : W) (i : B) : CPFVtx B := vx cs c z (-simpleRoot i)

theorem nv_inj (cs : CoxeterSystem M W) (c : List B) (z : W) : Function.Injective (nv cs c z) := fun _ _ h => nsr_inj (vx_inj cs c z h)

theorem nv_pt (cs : CoxeterSystem M W) (c : List B) (z : W) (i : B) : (nv cs c z i).pt = pj cs c (gr cs z (wt cs i)) := by
  change pj cs c (gr cs z (ray cs c (-simpleRoot i))) = _; rw [ray_neg_wt]

theorem mem_base {cs : CoxeterSystem M W} {c : List B} {F : Finset (CPFVtx B)} : F ∈ Kc cs c (NegL B) ↔
    ∃ (I : Finset B) (z : W), (∀ i ∈ I, i ∈ c) ∧ InP cs c z ∧ F = I.image (nv cs c z) := by
  rw [mem_Kc]
  constructor
  · rintro ⟨f, z, hf, hfD, hz, rfl⟩
    refine ⟨Finset.univ.filter fun i => (-simpleRoot i : B →₀ ℝ) ∈ f, z, fun i hi => ?_, hz, ?_⟩
    · rcases hf.1 _ (Finset.mem_filter.1 hi).2 with h | ⟨j, hj, h⟩
      · exact absurd ⟨i, rfl⟩ (not_neg_of_pos h.1)
      · rw [nsr_inj h]; exact hj
    · ext v
      rw [Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨i, rfl⟩ := hfD a ha
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ha⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨_, (Finset.mem_filter.1 hi).2, rfl⟩
  · rintro ⟨I, z, hI, hz, rfl⟩
    refine ⟨I.image fun i => (-simpleRoot i : B →₀ ℝ), z, ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, fun a ha => ?_, hz, by rw [Finset.image_image]; rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha; exact Or.inr ⟨i, hI i hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun hh => absurd ⟨i, rfl⟩ hh⟩
      · rw [← nsr_inj hj, nsr_apply, ite_eq_right]; rintro rfl; exact hab rfl
      · rw [← nsr_inj hj, nsr_apply, ite_eq_right]; rintro rfl; exact hab rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha; exact ⟨i, rfl⟩

/-- The space of the letters of `c`. -/
noncomputable def Ec (M : CoxeterMatrix B) (c : List B) : Submodule ℝ (B →₀ ℝ) where
  carrier := {x | ∀ j, j ∉ c → crd M x j = 0}
  add_mem' h1 h2 j hj := by rw [crd_add, h1 j hj, h2 j hj, add_zero]
  zero_mem' j _ := by unfold crd; rw [map_zero, mul_zero]
  smul_mem' t x h j hj := by rw [crd_smul, h j hj, mul_zero]

theorem mem_Ec {c : List B} {x : B →₀ ℝ} : x ∈ Ec M c ↔ ∀ j, j ∉ c → crd M x j = 0 := Iff.rfl

theorem pj_mem (cs : CoxeterSystem M W) (c : List B) (x : B →₀ ℝ) : pj cs c x ∈ Ec M c := fun j hj => by rw [crd_pj, ite_eq_right hj]

theorem pj_self (cs : CoxeterSystem M W) {c : List B} {x : B →₀ ℝ} (h : x ∈ Ec M c) : pj cs c x = x :=
  crd_injective cs fun j => by
    rw [crd_pj]; split_ifs with hj
    · rfl
    · exact (h j hj).symm

/-- The combination of weights with the coefficients `k`. -/
theorem sum_nv (cs : CoxeterSystem M W) (c : List B) (z : W) (I : Finset B) (l : CPFVtx B → ℝ) :
    ∑ a ∈ I.image (nv cs c z), l a • a.pt = pj cs c (gr cs z (∑ i ∈ I, l (nv cs c z i) • wt cs i)) := by
  rw [Finset.sum_image fun a _ b _ h => nv_inj cs c z h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, nv_pt]

theorem crd_comb (cs : CoxeterSystem M W) (I : Finset B) (k : B → ℝ) (j : B) : crd M (∑ i ∈ I, k i • wt cs i) j = if j ∈ I then k j else 0 := by
  rw [crd_sum]; simp only [crd_wt, mul_ite, mul_one, mul_zero]; exact Finset.sum_ite_eq I j k

theorem dom_unique {cs : CoxeterSystem M W} {c : List B} {u : W} (hu : InP cs c u) {d e : B →₀ ℝ} (hd : d ∈ Ec M c) (he : e ∈ Ec M c)
    (hd0 : ∀ i ∈ c, 0 ≤ crd M d i) (he0 : ∀ i ∈ c, 0 ≤ crd M e i) (h : pj cs c (gr cs u d) = pj cs c e) :
    d = e ∧ ∀ i, 0 < crd M d i → gr cs u (wt cs i) = wt cs i := by
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ j, 0 ≤ crd M (gr cs u d) j + N := by
    refine ⟨∑ j, |crd M (gr cs u d) j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun j => ?_⟩
    have h1 := Finset.single_le_sum (f := fun j => |crd M (gr cs u d) j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := neg_abs_le (crd M (gr cs u d) j)
    linarith
  obtain ⟨o, ho⟩ : ∃ o, o = ∑ i ∈ Finset.univ.filter (fun i => i ∉ c), (fun _ => N) i • wt cs i := ⟨_, rfl⟩
  have hoc : ∀ j, crd M o j = if j ∈ c then 0 else N := fun j => by
    rw [ho, crd_comb]; by_cases hj : j ∈ c <;> simp [hj]
  have huo : gr cs u o = o := hu.fix fun i hi => by rw [hoc, ite_eq_left hi]
  have hdom : ∀ x : B →₀ ℝ, (∀ j, 0 ≤ crd M x j) → x ∈ F8.closedChamber M := fun x hx i => by
    have := hx i; unfold crd at this
    change 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) x
    linarith
  have hD : ∀ j, 0 ≤ crd M (d + o) j := fun j => by
    rw [crd_add, hoc]; split_ifs with hj
    · rw [add_zero]; exact hd0 j hj
    · rw [hd j hj, zero_add]; exact hN0
  have huD : gr cs u (d + o) = d + o := F8.eq_of_mem_closedChamber (w := u) cs (hdom _ hD) (hdom _ fun j => by
    change 0 ≤ crd M (gr cs u (d + o)) j
    rw [map_add, huo, crd_add, hoc]; split_ifs with hj
    · rw [add_zero, (pj_eq_iff cs).1 h j hj]; exact he0 j hj
    · exact hN j)
  have hud : gr cs u d = d := by rw [map_add, huo] at huD; exact add_right_cancel huD
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hud, pj_self cs hd, pj_self cs he] at h; exact h
  · have h1 := (F73.common_dominant_fixer cs {d + o} (fun y hy i => by rw [Finset.mem_singleton.1 hy]; exact hdom _ hD i) u).1
      fun y hy => by rw [Finset.mem_singleton.1 hy]; exact huD
    unfold parabolic at h1
    clear huD hud hN h hu huo
    induction h1 using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      have h2 := hk _ (Finset.mem_singleton_self _)
      have h3 : crd M (d + o) k = 0 := by unfold crd; rw [h2, mul_zero]
      have h4 : k ≠ i := by
        rintro rfl
        rw [crd_add, hoc] at h3; split_ifs at h3 <;> linarith
      rw [gr_simple, crd_wt, ite_eq_right h4, zero_smul, sub_zero]
    | one => exact gr_one cs _
    | mul x y _ _ hx hy => rw [gr_mul, hy, hx]
    | inv x _ hx => conv_lhs => rw [← hx, gr_inv_gr]

/-- Each vector is carried into the dominant cone of the letters of `c`. -/
theorem exists_dom (cs : CoxeterSystem M W) (c : List B) (x : B →₀ ℝ) : ∃ z, InP cs c z ∧ ∀ i ∈ c, 0 ≤ crd M (gr cs z x) i := by
  have : Nonempty {z : W // InP cs c z} := ⟨⟨1, InP.one cs c⟩⟩
  obtain ⟨⟨z, hz⟩, hmax⟩ := Finite.exists_max fun z : {z : W // InP cs c z} => ∑ i, (gr cs z.1 x) i
  refine ⟨z, hz, fun s hs => ?_⟩
  have h1 := hmax ⟨cs.simple s * z, (InP.simple cs hs).mul hz⟩
  simp only [gr_mul] at h1
  have h2 : ∑ i, (gr cs (cs.simple s) (gr cs z x)) i = ∑ i, (gr cs z x) i - crd M (gr cs z x) s := by
    rw [gr_simple]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, sr_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h2] at h1; linarith

theorem base_fan (cs : CoxeterSystem M W) (c : List B) : IsCompleteFan (Ec M c) (fun v : CPFVtx B => v.pt) (Kc cs c (NegL B)) := by
  have back : ∀ z x y, InP cs c z → pj cs c (gr cs z x) = pj cs c (gr cs z y) → pj cs c x = pj cs c y := fun z x y hz h => by
    have := pj_gr_congr hz.inv h; rwa [gr_inv_gr, gr_inv_gr] at this
  have comb_mem : ∀ (I : Finset B) (k : B → ℝ), (∀ i ∈ I, i ∈ c) → ∑ i ∈ I, k i • wt cs i ∈ Ec M c := fun I k hI j hj => by
    rw [crd_comb, ite_eq_right fun h => hj (hI j h)]
  refine ⟨Kc_complex cs c _, ?_, ?_, ?_, ?_⟩
  · intro F hF a ha
    obtain ⟨I, z, _, _, rfl⟩ := mem_base.1 hF
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    change (nv cs c z i).pt ∈ _; rw [nv_pt]; exact pj_mem cs c _
  · intro F hF
    obtain ⟨I, z, hI, hz, rfl⟩ := mem_base.1 hF
    rw [Fintype.linearIndependent_iff]
    intro g hg v
    obtain ⟨l, hl⟩ : ∃ l : CPFVtx B → ℝ, ∀ v : {v // v ∈ I.image (nv cs c z)}, l v = g v :=
      ⟨fun v => if h : v ∈ I.image (nv cs c z) then g ⟨v, h⟩ else 0, fun v => dite_eq_left v.2⟩
    have h1 : ∑ a ∈ I.image (nv cs c z), l a • a.pt = 0 := by
      rw [← Finset.sum_coe_sort (I.image (nv cs c z)) fun a => l a • a.pt, ← hg]
      exact Finset.sum_congr rfl fun a _ => by rw [hl]
    rw [sum_nv] at h1
    have h2 := back z _ 0 hz (by rw [h1, map_zero, map_zero])
    rw [pj_self cs (comb_mem I _ hI), map_zero] at h2
    obtain ⟨i, hi, he⟩ := Finset.mem_image.1 v.2
    have h3 := crd_comb cs I (fun i => l (nv cs c z i)) i
    rw [h2, ite_eq_left hi, he, hl] at h3
    rw [← h3]; unfold crd; rw [map_zero, mul_zero]
  · intro F hF F' hF'
    obtain ⟨I, z, hI, hz, rfl⟩ := mem_base.1 hF
    obtain ⟨I', y, hI', hy, rfl⟩ := mem_base.1 hF'
    ext x
    constructor
    · rintro ⟨⟨l, hl0, hl⟩, m, hm0, hm⟩
      rw [sum_nv] at hl hm
      obtain ⟨d, hd⟩ : ∃ d, d = ∑ i ∈ I, l (nv cs c z i) • wt cs i := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = ∑ i ∈ I', m (nv cs c y i) • wt cs i := ⟨_, rfl⟩
      have hdc : ∀ j, crd M d j = if j ∈ I then l (nv cs c z j) else 0 := fun j => by rw [hd]; exact crd_comb cs I (fun i => l (nv cs c z i)) j
      have hec : ∀ j, crd M e j = if j ∈ I' then m (nv cs c y j) else 0 := fun j => by rw [he]; exact crd_comb cs I' (fun i => m (nv cs c y i)) j
      have hdE : d ∈ Ec M c := by rw [hd]; exact comb_mem I _ hI
      have heE : e ∈ Ec M c := by rw [he]; exact comb_mem I' _ hI'
      rw [← hd] at hl; rw [← he] at hm
      have h1 : pj cs c (gr cs (y⁻¹ * z) d) = pj cs c e := by
        have := pj_gr_congr hy.inv (hl.symm.trans hm)
        rwa [← gr_mul, gr_inv_gr] at this
      obtain ⟨h2, h3⟩ := dom_unique (hy.inv.mul hz) hdE heE
        (fun i _ => by rw [hdc]; split_ifs with h; exacts [hl0 _ (Finset.mem_image_of_mem _ h), le_rfl])
        (fun i _ => by rw [hec]; split_ifs with h; exacts [hm0 _ (Finset.mem_image_of_mem _ h), le_rfl]) h1
      refine ⟨l, fun a ha => hl0 a (Finset.mem_inter.1 ha).1, ?_⟩
      rw [hl, hd, ← sum_nv]
      refine (Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_).symm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      by_contra hne
      have hli : l (nv cs c z i) ≠ 0 := fun h => hne (by rw [h, zero_smul])
      have hdi : crd M d i = l (nv cs c z i) := by rw [hdc, ite_eq_left hi]
      have hpos : 0 < crd M d i := by rw [hdi]; exact lt_of_le_of_ne (hl0 _ ha) (Ne.symm hli)
      have hi' : i ∈ I' := by
        by_contra h; have := hec i; rw [← h2, ite_eq_right h] at this; linarith
      refine hna (Finset.mem_inter.2 ⟨ha, Finset.mem_image.2 ⟨i, hi', ?_⟩⟩)
      exact ((vx_neg_eq hz hy).2 (h3 i hpos)).symm
    · rintro ⟨l, hl0, hl⟩
      have ext : ∀ F : Finset (CPFVtx B), I.image (nv cs c z) ∩ I'.image (nv cs c y) ⊆ F → x ∈ coneOf (fun v : CPFVtx B => v.pt) F := fun F hsub =>
        ⟨fun a => if a ∈ I.image (nv cs c z) ∩ I'.image (nv cs c y) then l a else 0, fun a _ => by
          dsimp only; split_ifs with h; exacts [hl0 a h, le_rfl], by rw [hl]; exact E8Shell.sum_zero_off hsub l⟩
      exact ⟨ext _ Finset.inter_subset_left, ext _ Finset.inter_subset_right⟩
  · intro x hx
    obtain ⟨z, hz, h0⟩ := exists_dom cs c x
    refine ⟨c.toFinset.image (nv cs c z⁻¹), mem_base.2 ⟨c.toFinset, z⁻¹, fun i hi => List.mem_toFinset.1 hi, hz.inv, rfl⟩,
      fun v => pr (-v.root) (crd M (gr cs z x)), fun a ha => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      change 0 ≤ pr (- -simpleRoot i) _
      rw [neg_neg, pr_simple]; exact h0 i (List.mem_toFinset.1 hi)
    · rw [sum_nv]
      have e : ∑ i ∈ c.toFinset, pr (-(nv cs c z⁻¹ i).root) (crd M (gr cs z x)) • wt cs i = pj cs c (gr cs z x) :=
        Finset.sum_congr rfl fun i _ => by
          change pr (- -simpleRoot i) _ • _ = _
          rw [neg_neg, pr_simple]
      rw [e, pj_gr_pj hz.inv, gr_inv_gr, pj_self cs hx]

/-! ### The trace on the fixed space of the twisted map -/

/-- The twisted map as a linear map. -/
noncomputable def Al (cs : CoxeterSystem M W) (c : List B) (τ : Equiv.Perm B) (w : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun x := pj cs c (Am cs τ w x)
  map_add' x y := by unfold Am; rw [map_add, map_add, map_add]
  map_smul' t x := by unfold Am; rw [map_smul, map_smul, map_smul]; rfl

theorem Tm_inj {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (hT : Tws cs c τ w) :
    Set.InjOn (Tm cs c τ w) {v | ∃ (a : B →₀ ℝ) (z : W), InP cs c z ∧ v = vx cs c z a} := by
  rintro _ ⟨a, z, hz, rfl⟩ _ ⟨b, y, hy, rfl⟩ h
  have hab : a = b := tw_inj τ (congrArg CPFVtx.root h)
  subst hab
  obtain ⟨z', hz', e1, e2⟩ := Tm_vx hT hz
  obtain ⟨y', hy', e3, e4⟩ := Tm_vx hT hy
  rw [e2, e4] at h
  have h1 := pj_inj hz' hy' (congrArg CPFVtx.pt h)
  rw [← ray_tw hT, ← e1, ← e3] at h1
  have h2 := tw_inj τ (gr_inj cs w h1)
  unfold vx; rw [h2]

theorem half (x : B →₀ ℝ) (cs : CoxeterSystem M W) (i : B) : 2 * F16.CoxeterMatrix.geometricForm M x (wt cs i) = x i := by
  rw [form_expand]; simp only [crd_wt, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq']; simp

/-- the first slice is shellable, of the dimension of the fixed space of the twisted map minus one. -/
theorem base_shellable {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (hT : Tws cs c τ w) :
    SHL.Shellable (orbitC (Kc cs c (NegL B)) (Tm cs c τ w)) ∧
      (Module.finrank ℝ (fixIn (Ec M c) (Al cs c τ w)) : ℤ) = dim (orbitC (Kc cs c (NegL B)) (Tm cs c τ w)) + 1 := by
  have hfan := base_fan cs c
  -- the map as a permutation
  obtain ⟨p, hp⟩ : ∃ p : CPFVtx B → Prop, ∀ v, p v ↔ ∃ i z, i ∈ c ∧ InP cs c z ∧ v = nv cs c z i := ⟨_, fun _ => Iff.rfl⟩
  have hpT : ∀ v, p v → p (Tm cs c τ w v) := fun v hv => by
    obtain ⟨i, z, hi, hz, rfl⟩ := (hp v).1 hv
    obtain ⟨z', hz', _, e⟩ := Tm_vx hT hz
    exact (hp _).2 ⟨τ i, z', (hT.mem i).2 hi, hz', by unfold nv; rw [e, map_neg, tw_simple]⟩
  have : Finite {v // p v} := Finite.of_surjective (fun q : {q : B × W // q.1 ∈ c ∧ InP cs c q.2} => (⟨nv cs c q.1.2 q.1.1, (hp _).2 ⟨_, _, q.2.1, q.2.2, rfl⟩⟩ : {v // p v}))
    fun ⟨v, hv⟩ => by obtain ⟨i, z, hi, hz, rfl⟩ := (hp v).1 hv; exact ⟨⟨(i, z), hi, hz⟩, rfl⟩
  have hinj : Function.Injective fun v : {v // p v} => (⟨Tm cs c τ w v, hpT v v.2⟩ : {v // p v}) := fun u v h => by
    obtain ⟨i, z, _, hz, hu⟩ := (hp _).1 u.2
    obtain ⟨j, y, _, hy, hv⟩ := (hp _).1 v.2
    exact Subtype.ext (Tm_inj hT ⟨_, z, hz, hu⟩ ⟨_, y, hy, hv⟩ (congrArg Subtype.val h))
  obtain ⟨π, hπ⟩ : ∃ π : CPFVtx B ≃ CPFVtx B, ∀ v, p v → π v = Tm cs c τ w v :=
    ⟨Equiv.Perm.ofSubtype (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)), fun v hv => by
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ hv]; rfl⟩
  have hface : ∀ F ∈ Kc cs c (NegL B), ∀ v ∈ F, p v := fun F hF v hv => by
    obtain ⟨I, z, hI, hz, rfl⟩ := mem_base.1 hF
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact (hp _).2 ⟨i, z, hI i hi, hz, rfl⟩
  have hstab : Stab τ (NegL B) := by rintro _ ⟨i, rfl⟩; exact ⟨τ i, by rw [map_neg, tw_simple]⟩
  have htr : IsCompleteFan (fixIn (Ec M c) (Al cs c τ w)) (orbitSum fun v : CPFVtx B => v.pt) (orbitC (Kc cs c (NegL B)) π) := HXT22.isCompleteFan_trace hfan (Al cs c τ w) π (fun F hF a ha => by rw [hπ a (hface F hF a ha)]; rfl) fun F hF => by
    have : F.image π = F.image (Tm cs c τ w) := Finset.image_congr fun a ha => hπ a (hface F hF a ha)
    rw [this]; exact Tm_face hT hstab hF
  -- the roots of the parabolic subgroup as linear forms
  have hSfin : {β : B →₀ ℝ | β ∈ roots cs ∧ ∀ i, i ∉ c → β i = 0}.Finite :=
    (Set.finite_range fun q : W × B => gr cs q.1 (simpleRoot q.2)).subset fun β hβ => by obtain ⟨⟨w, i, h⟩, _⟩ := hβ; exact ⟨(w, i), h⟩
  have hval : ∀ (β : B →₀ ℝ), (∀ i, i ∉ c → β i = 0) → ∀ z, ∀ i, 2 * F16.CoxeterMatrix.geometricForm M β (nv cs c z i).pt = (gr cs z⁻¹ β) i := by
    intro β hβ z i
    rw [nv_pt, ← half (gr cs z⁻¹ β) cs i, ← form_gr cs z (gr cs z⁻¹ β), gr_gr_inv, form_expand, form_expand]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ c
    · rw [crd_pj, ite_eq_left hj]
    · rw [hβ j hj, zero_mul, zero_mul]
  -- a face of the orbit complex
  have hS : ∀ S ∈ orbitC (Kc cs c (NegL B)) π, ∃ (I : Finset B) (z : W), (∀ i ∈ I, i ∈ c) ∧ InP cs c z ∧ ∀ A ∈ S, ∀ v ∈ A.val, ∃ i ∈ I, v = nv cs c z i := by
    intro S hS
    obtain ⟨I, z, hI, hz, he⟩ := mem_base.1 (F16.OrbitApi.mem_orbitC_iff.1 hS).2
    refine ⟨I, z, hI, hz, fun A hA v hv => ?_⟩
    have : v ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, hv⟩
    rw [he] at this
    obtain ⟨i, hi, h⟩ := Finset.mem_image.1 this
    exact ⟨i, hi, h.symm⟩
  have : FiniteDimensional ℝ (fixIn (Ec M c) (Al cs c τ w)) := inferInstance
  have hos : ∀ (β : B →₀ ℝ) (A : AtomOf (CPFVtx B)), F16.CoxeterMatrix.geometricForm M β (orbitSum (fun v : CPFVtx B => v.pt) A) =
      ∑ v ∈ A.val, F16.CoxeterMatrix.geometricForm M β v.pt := fun β A => by unfold orbitSum; rw [map_sum]
  have main := fan_shellable htr (hSfin.toFinset.image fun β => (F16.CoxeterMatrix.geometricForm M β : Module.Dual ℝ (B →₀ ℝ))) ?_ ?_
  · -- `orbitC` for the permutation and for the map
    have hrel := orbit_rel (Kc cs c (NegL B)) π (Tm cs c τ w) id {v | p v} hface (fun s hs v hv => by
      rw [hπ v (hface s hs v hv)]; exact hpT v (hface s hs v hv)) (fun _ _ _ _ h => h) fun s hs v hv => (hπ v (hface s hs v hv)).symm
    have hid : (Kc cs c (NegL B)).image (Finset.image id) = Kc cs c (NegL B) := by
      calc _ = (Kc cs c (NegL B)).image id := Finset.image_congr fun F _ => Finset.image_id
        _ = _ := Finset.image_id
    rw [hid] at hrel
    have := hrel.down main.1
    exact ⟨this.1, by rw [this.2]; exact main.2⟩
  · intro h hh S hSm
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨⟨u, k, hβr⟩, hβs⟩ := (Set.Finite.mem_toFinset _).1 hβ
    obtain ⟨I, z, hI, hz, hI2⟩ := hS S hSm
    have hr : gr cs z⁻¹ β ∈ roots cs := ⟨z⁻¹ * u, k, by rw [← hβr]; exact gr_mul cs _ _ _⟩
    rcases (F20.Glue.root_nonneg_or_nonpos cs _ hr).1 with h1 | h1
    · refine Or.inl fun A hA => ?_
      change 0 ≤ F16.CoxeterMatrix.geometricForm M β _
      rw [hos]
      refine Finset.sum_nonneg fun v hv => ?_
      obtain ⟨i, _, rfl⟩ := hI2 A hA v hv
      have := hval β hβs z i; have := h1 i; linarith
    · refine Or.inr fun A hA => ?_
      change F16.CoxeterMatrix.geometricForm M β _ ≤ 0
      rw [hos]
      refine Finset.sum_nonpos fun v hv => ?_
      obtain ⟨i, _, rfl⟩ := hI2 A hA v hv
      have := hval β hβs z i; have := h1 i; linarith
  · intro S hSm A hA
    obtain ⟨I, z, hI, hz, hI2⟩ := hS S hSm
    have hatom : ∀ A ∈ S, A.val ∈ atoms (Kc cs c (NegL B)) π := fun A hA => by
      obtain ⟨s, hs, he⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hSm).1 hA); rw [← he]; exact hs
    obtain ⟨_, ⟨v, hv⟩, _, _⟩ := F16.OrbitApi.mem_atoms_iff.1 (hatom A hA)
    obtain ⟨i, hi, rfl⟩ := hI2 A hA v hv
    have hsupp : ∀ j, j ∉ c → gr cs z (simpleRoot i) j = 0 := fun j hj => by
      have e : gr cs z⁻¹ (wt cs j) = wt cs j := hz.inv j hj
      rw [← half (gr cs z (simpleRoot i)) cs j]
      conv_lhs => rw [← hz j hj]
      rw [form_gr, half, sr_apply, ite_eq_right]
      rintro rfl; exact hj (hI _ hi)
    refine ⟨_, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 ⟨⟨z, i, rfl⟩, hsupp⟩), fun C hC hCA => ?_, ?_⟩
    · change F16.CoxeterMatrix.geometricForm M _ _ = 0
      rw [hos]
      refine Finset.sum_eq_zero fun v hv' => ?_
      obtain ⟨j, _, rfl⟩ := hI2 C hC v hv'
      have h1 := hval _ hsupp z j
      rw [gr_inv_gr, sr_apply, ite_eq_right] at h1
      · linarith
      · rintro rfl
        have := F16.OrbitApi.atom_eq_of_mem (Kc_complex cs c _) (hatom C hC) (hatom A hA) hv' hv
        cases C; cases A; simp only at this; exact hCA (by rw [this])
    · change F16.CoxeterMatrix.geometricForm M _ _ ≠ 0
      rw [hos]
      refine ne_of_gt (Finset.sum_pos' (fun v hv' => ?_) ⟨_, hv, ?_⟩)
      · obtain ⟨j, _, rfl⟩ := hI2 A hA v hv'
        have h1 := hval _ hsupp z j
        rw [gr_inv_gr, sr_apply] at h1
        split_ifs at h1 <;> linarith
      · have h1 := hval _ hsupp z i
        rw [gr_inv_gr, sr_apply, ite_eq_left rfl] at h1; linarith

end MSL

namespace MSL

open MSTHM2

open F1 F16 L84F
open scoped Classical

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### Rotation of a block of commuting letters -/

/-- The letters of `l` commute. -/
def Comm (M : CoxeterMatrix B) (l : List B) : Prop := ∀ i ∈ l, ∀ j ∈ l, i ≠ j → cC M i j = 0

theorem mvs_neg_off (cs : CoxeterSystem M W) {i : B} : ∀ {l : List B}, i ∉ l → mvs cs l (-simpleRoot i) = -simpleRoot i
  | [], _ => rfl
  | s :: l, h => by
    rw [List.mem_cons, not_or] at h
    change mvs cs l (mv cs s (-simpleRoot i)) = _
    rw [mv_neg_ne cs h.1, mvs_neg_off cs h.2]

/-- The composite move along commuting letters is the product of the reflections (label not `-α_i` with `i` outside `l`). -/
theorem mvs_form (cs : CoxeterSystem M W) {d : List B} : ∀ (l : List B), l.Nodup → Comm M l → (∀ i ∈ l, i ∈ d) → ∀ a, IsLab cs d a →
    (∀ i, a = -simpleRoot i → i ∈ l) → mvs cs l a = a - ∑ i ∈ l.toFinset, crd M a i • (simpleRoot i : B →₀ ℝ) := by
  intro l
  induction l with
  | nil => intro _ _ _ a _ _; simp [mvs]
  | cons s l ih =>
    intro hn hc hd a ha hP
    have hn' := List.nodup_cons.1 hn
    by_cases has : a = simpleRoot s
    · subst has
      change mvs cs l (mv cs s (simpleRoot s)) = _
      rw [mv_self, mvs_neg_off cs hn'.1, List.toFinset_cons, Finset.sum_insert (by simpa using hn'.1), Finset.sum_eq_zero, add_zero]
      · have : crd M (simpleRoot s) s = 2 := cC_self s
        rw [this, two_smul]; abel
      · intro i hi
        have hi' := List.mem_toFinset.1 hi
        have : crd M (simpleRoot s) i = 0 := hc i (List.mem_cons_of_mem _ hi') s List.mem_cons_self (ne_of_mem_of_not_mem hi' hn'.1)
        rw [this, zero_smul]
    have e1 : mv cs s a = gr cs (cs.simple s) a := by
      by_cases hneg : Neg a
      · obtain ⟨i, rfl⟩ := hneg
        by_cases his : i = s
        · subst his; rw [mv_neg_self, map_neg, gr_simple_self, neg_neg]
        · rw [mv_neg_ne cs his, gr_simple, crd_neg]
          have : crd M (simpleRoot i) s = 0 := hc s List.mem_cons_self i (hP i rfl) (Ne.symm his)
          rw [this]; simp
      · exact mv_not_neg cs s hneg
    have e2 : ∀ i ∈ l.toFinset, crd M (mv cs s a) i • (simpleRoot i : B →₀ ℝ) = crd M a i • (simpleRoot i : B →₀ ℝ) := fun i hi => by
      have hi' := List.mem_toFinset.1 hi
      have hne : i ≠ s := ne_of_mem_of_not_mem hi' hn'.1
      rw [e1, crd_simple, hc s List.mem_cons_self i (List.mem_cons_of_mem _ hi') hne.symm, mul_zero, sub_zero]
    change mvs cs l (mv cs s a) = _
    rw [ih hn'.2 (fun i hi j hj => hc i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)) (fun i hi => hd i (List.mem_cons_of_mem _ hi))
      _ (mv_lab cs (hd s List.mem_cons_self) ha) ?_, Finset.sum_congr rfl e2, e1, gr_simple, List.toFinset_cons,
      Finset.sum_insert (by simpa using hn'.1)]
    · abel
    · intro i hi
      by_cases his : i = s
      · subst his
        exact absurd (by rw [← mv_mv cs i ha, hi, mv_neg_self]) has
      · have h1 : a = -simpleRoot i := by rw [← mv_mv cs s ha, hi, mv_neg_ne cs his]
        exact (List.mem_cons.1 (hP i h1)).resolve_left his

theorem mvs_neg_on (cs : CoxeterSystem M W) {l : List B} (hn : l.Nodup) (hc : Comm M l) {i : B} (hi : i ∈ l) : mvs cs l (-simpleRoot i) = simpleRoot i := by
  rw [mvs_form cs (d := l) l hn hc (fun _ h => h) _ (Or.inr ⟨i, hi, rfl⟩) (fun j hj => by rw [← nsr_inj hj]; exact hi),
    Finset.sum_eq_single_of_mem i (List.mem_toFinset.2 hi)]
  · have : crd M (simpleRoot i) i = 2 := cC_self i
    rw [crd_neg, this, neg_smul, two_smul]; abel
  · intro j hj hji
    have : crd M (simpleRoot i) j = 0 := hc j (List.mem_toFinset.1 hj) i hi hji
    rw [crd_neg, this]; simp

/-- The moves along an orbit of letters commute with the diagram map. -/
theorem mvs_tw (cs : CoxeterSystem M W) {d l : List B} {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) (hd : ∀ i, τ i ∈ d ↔ i ∈ d)
    (hn : l.Nodup) (hc : Comm M l) (hld : ∀ i ∈ l, i ∈ d) (hl : ∀ i, τ i ∈ l ↔ i ∈ l) {a : B →₀ ℝ} (ha : IsLab cs d a) :
    mvs cs l (tw τ a) = tw τ (mvs cs l a) := by
  by_cases h : ∃ i, i ∉ l ∧ a = -simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [mvs_neg_off cs hi, map_neg, tw_simple, mvs_neg_off cs fun hh => hi ((hl i).1 hh)]
  · have hP : ∀ i, a = -simpleRoot i → i ∈ l := fun i hi => by by_contra hh; exact h ⟨i, hh, hi⟩
    have ha' : IsLab cs d (tw τ a) := by
      rcases ha with ⟨h1, h2⟩ | ⟨i, hi, rfl⟩
      · refine Or.inl ⟨pos_tw hτ h1, fun i hi => ?_⟩
        obtain ⟨k, rfl⟩ := τ.surjective i
        rw [tw_apply]; exact h2 k fun hk => hi ((hd k).2 hk)
      · exact Or.inr ⟨τ i, (hd i).2 hi, by rw [map_neg, tw_simple]⟩
    rw [mvs_form cs l hn hc hld a ha hP, mvs_form cs l hn hc hld _ ha' (fun i hi => by
      obtain ⟨k, rfl⟩ := τ.surjective i
      exact (hl k).2 (hP k (tw_inj τ (by rw [hi, map_neg, tw_simple]))))]
    rw [map_sub, map_sum]
    congr 1
    refine (Finset.sum_equiv τ (fun i => ?_) fun i _ => ?_).symm
    · rw [List.mem_toFinset, List.mem_toFinset]; exact (hl i).symm
    · rw [map_smul, tw_simple, crd_tw hτ]

/-- The composite move on vertices: the point changes its sign when the label is `-α_i`, `i` in `l`. -/
theorem pss_form (cs : CoxeterSystem M W) {d : List B} : ∀ (l : List B), l.Nodup → (∀ i ∈ l, i ∈ d) → ∀ v : CPFVtx B, IsLab cs d v.root →
    (pss cs l v).root = mvs cs l v.root ∧ ((∃ i ∈ l, v.root = -simpleRoot i) → (pss cs l v).pt = -v.pt) ∧
      ((¬ ∃ i ∈ l, v.root = -simpleRoot i) → (pss cs l v).pt = v.pt)
  | [], _, _, v, _ => ⟨rfl, by simp, fun _ => rfl⟩
  | s :: l, hn, hd, v, hv => by
    have hn' := List.nodup_cons.1 hn
    have ih := pss_form cs l hn'.2 (fun i hi => hd i (List.mem_cons_of_mem _ hi)) (ps cs s v) (mv_lab cs (hd s List.mem_cons_self) hv)
    refine ⟨ih.1, ?_, ?_⟩
    · rintro ⟨i, hi, he⟩
      change (pss cs l (ps cs s v)).pt = _
      by_cases his : v.root = -simpleRoot s
      · have h1 : ps cs s v = ⟨mv cs s v.root, -v.pt⟩ := ps_eq cs his
        rw [ih.2.2, h1]
        rw [h1, his]
        rintro ⟨j, _, hj⟩
        exact sr_not_neg s ⟨j, by rw [← mv_neg_self cs s]; exact hj⟩
      · have h1 : ps cs s v = ⟨mv cs s v.root, v.pt⟩ := ps_ne cs his
        have hne : i ≠ s := fun h => his (h ▸ he)
        rw [ih.2.1, h1]
        exact ⟨i, (List.mem_cons.1 hi).resolve_left hne, by rw [h1, he]; exact mv_neg_ne cs hne⟩
    · intro h
      have his : v.root ≠ -simpleRoot s := fun hh => h ⟨s, List.mem_cons_self, hh⟩
      have h1 : ps cs s v = ⟨mv cs s v.root, v.pt⟩ := ps_ne cs his
      change (pss cs l (ps cs s v)).pt = _
      rw [ih.2.2, h1]
      rintro ⟨i, hi, hj⟩
      have hne : i ≠ s := ne_of_mem_of_not_mem hi hn'.1
      refine h ⟨i, List.mem_cons_of_mem _ hi, ?_⟩
      rw [h1] at hj
      have hj' : mv cs s v.root = -simpleRoot i := hj
      rw [← mv_mv cs s hv, hj', mv_neg_ne cs hne]

theorem Am_neg (cs : CoxeterSystem M W) (τ : Equiv.Perm B) (w : W) (x : B →₀ ℝ) : Am cs τ w (-x) = -Am cs τ w x := by
  unfold Am; rw [map_neg, map_neg]

theorem orbit_rotg {cs : CoxeterSystem M W} {l c : List B} {τ : Equiv.Perm B} {w : W} (hn : (l ++ c).Nodup)
    (hT : Tws cs (l ++ c) τ w) (hl : ∀ i, τ i ∈ l ↔ i ∈ l) (hmt : ∀ a, IsLab cs (l ++ c) a → mvs cs l (tw τ a) = tw τ (mvs cs l a))
    {D : Set (B →₀ ℝ)} (hD : ∀ a ∈ D, IsLab cs (l ++ c) a) :
    Rel (orbitC (Kc cs (l ++ c) D) (Tm cs (l ++ c) τ w)) (orbitC (Kc cs (c ++ l) (mvs cs l '' D)) (Tm cs (c ++ l) τ w)) := by
  have hnl : l.Nodup := (List.nodup_append.1 hn).1
  have hld : ∀ i ∈ l, i ∈ l ++ c := fun i hi => List.mem_append_left _ hi
  have hpj : pj cs (c ++ l) = pj cs (l ++ c) := pj_congr cs fun i => by simp [or_comm]
  rw [← Kc_moves cs l c hn D hD]
  have hroot : ∀ s ∈ Kc cs (l ++ c) D, ∀ v ∈ s, IsLab cs (l ++ c) v.root := fun s hs v hv => by
    obtain ⟨f, z, hf, _, _, rfl⟩ := mem_Kc.1 hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact hf.1 a ha
  have hiff : ∀ a : B →₀ ℝ, (∃ i ∈ l, tw τ a = -simpleRoot i) ↔ ∃ i ∈ l, a = -simpleRoot i := fun a => by
    constructor
    · rintro ⟨i, hi, he⟩
      obtain ⟨k, rfl⟩ := τ.surjective i
      exact ⟨k, (hl k).1 hi, tw_inj τ (by rw [he, map_neg, tw_simple])⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨τ i, (hl i).2 hi, by rw [map_neg, tw_simple]⟩
  refine orbit_rel _ _ _ (pss cs l) {v | IsLab cs (l ++ c) v.root} hroot (fun s hs v hv => lab_tw hT (hroot s hs v hv)) ?_ ?_
  · intro u hu v hv he
    obtain ⟨a1, a2, a3⟩ := pss_form cs l hnl hld u hu
    obtain ⟨b1, b2, b3⟩ := pss_form cs l hnl hld v hv
    have h1 : u.root = v.root := mvs_inj cs l hld _ _ hu hv (by rw [← a1, ← b1, he])
    have h2 : u.pt = v.pt := by
      by_cases h : ∃ i ∈ l, u.root = -simpleRoot i
      · have := a2 h; rw [he, b2 (h1 ▸ h)] at this; exact (neg_injective this).symm
      · have := a3 h; rw [he, b3 (h1 ▸ h)] at this; exact this.symm
    cases u; cases v; simp only at h1 h2; rw [h1, h2]
  · intro s hs v hv
    have hv' := hroot s hs v hv
    obtain ⟨a1, a2, a3⟩ := pss_form cs l hnl hld v hv'
    obtain ⟨b1, b2, b3⟩ := pss_form cs l hnl hld (Tm cs (l ++ c) τ w v) (lab_tw hT hv')
    have e1 : (Tm cs (c ++ l) τ w (pss cs l v)).root = (pss cs l (Tm cs (l ++ c) τ w v)).root := by
      rw [b1]; change tw τ (pss cs l v).root = mvs cs l (tw τ v.root)
      rw [a1, hmt _ hv']
    have e2 : (Tm cs (c ++ l) τ w (pss cs l v)).pt = (pss cs l (Tm cs (l ++ c) τ w v)).pt := by
      change pj cs (c ++ l) (Am cs τ w (pss cs l v).pt) = _
      by_cases h : ∃ i ∈ l, v.root = -simpleRoot i
      · rw [a2 h, b2 ((hiff _).2 h), Am_neg, map_neg, hpj]; rfl
      · rw [a3 h, b3 fun hh => h ((hiff _).1 hh), hpj]; rfl
    have ext : ∀ u v : CPFVtx B, u.root = v.root → u.pt = v.pt → u = v := fun u v h1 h2 => by cases u; cases v; simp only at h1 h2; rw [h1, h2]
    exact ext _ _ e1 e2

/-- The same for an orbit of commuting first letters. -/
theorem orbit_rot {cs : CoxeterSystem M W} {l c : List B} {τ : Equiv.Perm B} {w : W} (hn : (l ++ c).Nodup) (hc : Comm M l)
    (hT : Tws cs (l ++ c) τ w) (hl : ∀ i, τ i ∈ l ↔ i ∈ l) {D : Set (B →₀ ℝ)} (hD : ∀ a ∈ D, IsLab cs (l ++ c) a) :
    Rel (orbitC (Kc cs (l ++ c) D) (Tm cs (l ++ c) τ w)) (orbitC (Kc cs (c ++ l) (mvs cs l '' D)) (Tm cs (c ++ l) τ w)) :=
  orbit_rotg hn hT hl (fun _ ha => mvs_tw cs hT.diag hT.mem (List.nodup_append.1 hn).1 hc (fun _ hi => List.mem_append_left _ hi) hl ha) hD

/-! ### A filter under rotation -/

theorem posAt_mem {cs : CoxeterSystem M W} {c d : List B} (h : ∀ i, i ∈ c ↔ i ∈ d) {a : B →₀ ℝ} : PosAt cs c a ↔ PosAt cs d a := by
  unfold PosAt; simp only [h]

/-- One step back: if `α_s` is in the filter `Z` at `c s`, then `s (Z \ α_s)` is a filter at `s c`. -/
theorem fil_back (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {Z : Finset (B →₀ ℝ)} (hZ : IsFil cs (c ++ [s]) Z) :
    IsFil cs (s :: c) ((Z.erase (simpleRoot s)).image (gr cs (cs.simple s))) := by
  have hp : ∀ z ∈ Z.erase (simpleRoot s), PosAt cs (s :: c) (gr cs (cs.simple s) z) := fun z hz =>
    posAt_move cs (fun _ => Iff.rfl) ((posAt_mem mem_rot).1 (hZ.1 z (Finset.mem_of_mem_erase hz))) (Finset.ne_of_mem_erase hz)
  refine ⟨fun x hx => ?_, fun x hx y hy hxy hb => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx; exact hp z hz
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hzp := hp z hz
    have ns : ∀ u, u ∈ positiveRoots cs → gr cs (cs.simple s) u ≠ simpleRoot s := fun u hu he => by
      have : u = -simpleRoot s := by rw [← gr_ss cs s u, he, gr_simple_self]
      exact not_neg_of_pos hu ⟨s, this⟩
    have hys : y ≠ simpleRoot s := fun h => by
      subst h; exact not_bef_head cs hn hzp (ns z (hZ.1 z (Finset.mem_of_mem_erase hz)).1) hb
    have h1 := (bef_move cs hn hzp.2 hy.2).2 hb
    rw [gr_ss] at h1
    have h2 := hZ.2 z (Finset.mem_of_mem_erase hz) _ (posAt_move cs mem_rot hy hys) (fun h => hxy (by rw [h, gr_ss])) h1
    exact Finset.mem_image.2 ⟨_, Finset.mem_erase.2 ⟨ns y hy.1, h2⟩, gr_ss cs s y⟩

theorem mvs_append (cs : CoxeterSystem M W) (l l' : List B) (a : B →₀ ℝ) : mvs cs (l ++ l') a = mvs cs l' (mvs cs l a) := List.foldl_append

/-- A block of steps back. -/
theorem fil_backs (cs : CoxeterSystem M W) (l : List B) : ∀ (c : List B) (Z : Finset (B →₀ ℝ)), (l ++ c).Nodup → Comm M l → IsFil cs (c ++ l) Z →
    ∃ Z', IsFil cs (l ++ c) Z' ∧ ∀ x, x ∈ Z' ↔ IsLab cs (l ++ c) x ∧ mvs cs l x ∈ Z ∧ ∀ i ∈ l, mvs cs l x ≠ simpleRoot i := by
  induction l using List.reverseRecOn with
  | nil =>
    intro c Z _ _ hZ
    rw [List.append_nil] at hZ
    exact ⟨Z, hZ, fun x => ⟨fun h => ⟨posAt_lab (hZ.1 x h), h, by simp⟩, fun h => h.2.1⟩⟩
  | append_singleton l s ih =>
    intro c Z hn hc hZ
    have hn1 : (s :: (c ++ l)).Nodup := by
      have : (l ++ [s] ++ c).Perm (s :: (c ++ l)) := by
        have h1 : (l ++ [s] ++ c).Perm (l ++ (s :: c)) := by simp
        exact h1.trans ((List.perm_middle).trans (List.Perm.cons s List.perm_append_comm))
      exact this.nodup_iff.1 hn
    rw [← List.append_assoc] at hZ
    have h1 := fil_back cs hn1 hZ
    have e : l ++ [s] ++ c = l ++ (s :: c) := by simp
    obtain ⟨Z', hZ', hx⟩ := ih (s :: c) _ (by rw [← e]; exact hn)
      (fun i hi j hj => hc i (List.mem_append_left _ hi) j (List.mem_append_left _ hj)) h1
    have hsl : s ∉ l := by
      intro h; have := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.2 s h s (by simp); exact this rfl
    refine ⟨Z', by rw [e]; exact hZ', fun x => ?_⟩
    rw [hx, e]
    have fix : ∀ i ∈ l, gr cs (cs.simple s) (simpleRoot i) = simpleRoot i := fun i hi => by
      have : crd M (simpleRoot i) s = 0 := hc s (by simp) i (by simp [hi]) (ne_of_mem_of_not_mem hi hsl).symm
      rw [gr_simple, this, zero_smul, sub_zero]
    constructor
    · rintro ⟨h2, h3, h4⟩
      obtain ⟨z, hz, he⟩ := Finset.mem_image.1 h3
      have hzZ := Finset.mem_of_mem_erase hz
      have hzp := hZ.1 z hzZ
      have h5 : mv cs s (mvs cs l x) = z := by
        rw [← he, mv_pos cs s (gr_pos cs s hzp.1 (Finset.ne_of_mem_erase hz)), gr_ss]
      have h6 : mvs cs (l ++ [s]) x = z := by rw [mvs_append]; exact h5
      rw [h6]
      refine ⟨h2, hzZ, fun i hi h7 => ?_⟩
      rcases List.mem_append.1 hi with hi | hi
      · exact h4 i hi (by rw [← he, h7, fix i hi])
      · rw [List.mem_singleton] at hi; subst hi; exact Finset.ne_of_mem_erase hz h7
    · rintro ⟨h2, h3, h4⟩
      have h6 : mvs cs (l ++ [s]) x = mv cs s (mvs cs l x) := mvs_append cs l [s] x
      rw [h6] at h3 h4
      have hlab : IsLab cs (l ++ s :: c) (mvs cs l x) := mvs_lab cs l (fun i hi => List.mem_append_left _ hi) x h2
      have h7 := hZ.1 _ h3
      have h8 : gr cs (cs.simple s) (mv cs s (mvs cs l x)) = mvs cs l x := by rw [← mv_pos cs s h7.1, mv_mv cs s hlab]
      refine ⟨h2, Finset.mem_image.2 ⟨_, Finset.mem_erase.2 ⟨h4 s (by simp), h3⟩, h8⟩, fun i hi h9 => ?_⟩
      refine h4 i (by simp [hi]) ?_
      rw [← h8] at h9
      have := congrArg (gr cs (cs.simple s)) h9
      rwa [gr_ss, fix i hi] at this

end MSL

namespace MSL

open MSTHM2
open F1 F16 L84F
open scoped Classical
set_option linter.unusedSectionVars false
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

theorem eu_block (l c : List B) (hn : (l ++ c).Nodup) (hc : Comm M l) (a : B →₀ ℝ) (j : B) :
    eu M (l ++ c) a j = if j ∈ l then a j else if j ∈ c then eu M c a j + ∑ s ∈ l.toFinset, cC M s j * a s else 0 := by
  induction l with
  | nil =>
    by_cases hj : j ∈ c
    · simp [hj]
    · simp [hj, eu_notMem hj]
  | cons s l ih =>
    have hn' := List.nodup_cons.1 hn
    have hsl : s ∉ l := fun h => hn'.1 (List.mem_append_left _ h)
    have ih := ih hn'.2 fun i hi k hk => hc i (List.mem_cons_of_mem _ hi) k (List.mem_cons_of_mem _ hk)
    rw [List.cons_append]
    change (if j = s then a s else eu M (l ++ c) a j + (if j ∈ l ++ c then cC M s j * a s else 0)) = _
    rw [ih, List.toFinset_cons, Finset.sum_insert (by simpa using hsl)]
    by_cases hjs : j = s
    · subst hjs; simp
    · by_cases hjl : j ∈ l
      · have : cC M s j = 0 := hc s List.mem_cons_self j (List.mem_cons_of_mem _ hjl) (Ne.symm hjs)
        simp [hjs, hjl, this]
      · by_cases hj : j ∈ c
        · simp [hjs, hjl, hj]; ring
        · simp [hjs, hjl, hj]

theorem eu_append_off (c : List B) (a : B →₀ ℝ) (j : B) (l : List B) (h : j ∉ l) : eu M (c ++ l) a j = eu M c a j := by
  induction l using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton l t ih =>
    rw [← List.append_assoc, eu_append_ne (fun e => h (by simp [e])), ih fun hh => h (List.mem_append_left _ hh)]

theorem tws_rot {cs : CoxeterSystem M W} {l c : List B} {τ : Equiv.Perm B} {w : W} (hn : (l ++ c).Nodup) (h : Tws cs (c ++ l) τ w)
    (hl : ∀ i, τ i ∈ l ↔ i ∈ l) (hc : Comm M l) : Tws cs (l ++ c) τ w := by
  have hm : ∀ i, i ∈ l ++ c ↔ i ∈ c ++ l := fun i => by simp [or_comm]
  refine ⟨h.diag, fun i => by rw [hm, hm]; exact h.mem i, fun a j => ?_, fun i hi => h.inP i fun hh => hi ((hm i).2 hh)⟩
  have hjc : ∀ j, j ∉ l → (τ j ∈ c ↔ j ∈ c) := fun j hj => by
    have := h.mem j
    simp only [List.mem_append, hl, hj, or_false] at this; exact this
  rw [eu_block l c hn hc, eu_block l c hn hc]
  simp only [hl, tw_apply]
  by_cases hj : j ∈ l
  · rw [ite_eq_left hj, ite_eq_left hj]
  rw [ite_eq_right hj, ite_eq_right hj]
  simp only [hjc j hj]
  have e1 : eu M c (tw τ a) (τ j) = eu M c a j := by
    rw [← eu_append_off c _ _ l (fun hh => hj ((hl j).1 hh)), ← eu_append_off c _ _ l hj]; exact h.eu a j
  have e2 : ∑ s ∈ l.toFinset, cC M s (τ j) * tw τ a s = ∑ s ∈ l.toFinset, cC M s j * a s := by
    refine (Finset.sum_equiv τ (fun i => ?_) fun i _ => ?_).symm
    · rw [List.mem_toFinset, List.mem_toFinset]; exact (hl i).symm
    · have : cC M (τ i) (τ j) = cC M i j := by unfold cC; rw [← tw_simple, crd_tw h.diag]
      rw [this, tw_apply]
  rw [e1, e2]

end MSL

namespace MSL

open MSTHM2

open F1 F16 L84F
open scoped Classical

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-- The labels `-α_i` together with the set `Z`. -/
def NZ (Z : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) := {a | Neg a ∨ a ∈ Z}

theorem Kc_labels (cs : CoxeterSystem M W) {c : List B} {D D' : Set (B →₀ ℝ)} (h : ∀ a, IsLab cs c a → (a ∈ D ↔ a ∈ D')) : Kc cs c D = Kc cs c D' := by
  ext F; rw [mem_Kc, mem_Kc]
  exact exists_congr fun f => exists_congr fun z => and_congr_right fun hf => and_congr_left fun _ => forall₂_congr fun a ha => h a (hf.1 a ha)

/-- The first slice depends only on the letters of the word. -/
theorem Kc_neg_congr (cs : CoxeterSystem M W) {c d : List B} (hm : ∀ i, i ∈ c ↔ i ∈ d) : Kc cs c (NegL B) = Kc cs d (NegL B) := by
  have key : ∀ c d : List B, (∀ i, i ∈ c ↔ i ∈ d) → ∀ F ∈ Kc cs c (NegL B), F ∈ Kc cs d (NegL B) := by
    intro c d hm F hF
    obtain ⟨f, z, hf, hfD, hz, rfl⟩ := mem_Kc.1 hF
    refine mem_Kc.2 ⟨f, z, ⟨fun a ha => (lab_mem_congr hm).1 (hf.1 a ha), fun a ha b hb hab => ?_⟩, hfD, fun i hi => hz i fun h => hi ((hm i).1 h), ?_⟩
    · have h := hf.2 a ha b hb hab
      exact ⟨h.1, h.2.1, fun h1 => absurd (hfD a ha) h1⟩
    · refine Finset.image_congr fun a ha => ?_
      obtain ⟨i, rfl⟩ := hfD a ha
      unfold vx; rw [ray_neg_wt, ray_neg_wt, pj_congr cs hm]
  ext F; exact ⟨key c d hm F, key d c (fun i => (hm i).symm) F⟩

theorem tws_congr {cs : CoxeterSystem M W} {c d : List B} {τ : Equiv.Perm B} {w : W} (h : Tws cs c τ w) (hm : ∀ i, i ∈ c ↔ i ∈ d)
    (he : ∀ a j, eu M c a j = eu M d a j) : Tws cs d τ w :=
  ⟨h.diag, fun i => by rw [← hm, ← hm]; exact h.mem i, fun a j => by rw [← he, ← he]; exact h.eu a j, fun i hi => h.inP i fun hh => hi ((hm i).1 hh)⟩

theorem Tm_congr (cs : CoxeterSystem M W) {c d : List B} (hm : ∀ i, i ∈ c ↔ i ∈ d) (τ : Equiv.Perm B) (w : W) : Tm cs c τ w = Tm cs d τ w := by
  funext v; unfold Tm; rw [pj_congr cs hm]

/-- the first slice is shellable for every word and every twisted map. -/
theorem main_ind (cs : CoxeterSystem M W) (hB : ∀ (c : List B) (τ : Equiv.Perm B) (w : W), c.Nodup → Tws cs c τ w →
      SHL.Shellable (orbitC (Kc cs c (NegL B)) (Tm cs c τ w))) :
    ∀ (n k : ℕ) (c : List B) (Z : Finset (B →₀ ℝ)) (τ : Equiv.Perm B) (w : W), c.length = n → Z.card = k → c.Nodup → Tws cs c τ w → IsFil cs c Z →
      (∀ z ∈ Z, tw τ z ∈ Z) → SHL.Shellable (orbitC (Kc cs c (NZ Z)) (Tm cs c τ w)) ∧
        dim (orbitC (Kc cs c (NZ Z)) (Tm cs c τ w)) = dim (orbitC (Kc cs c (NegL B)) (Tm cs c τ w)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IHk =>
  intro c Z τ w hcn hZk hn hT hZ hZτ
  by_cases hZe : Z = ∅
  · subst hZe
    have : NZ (∅ : Finset (B →₀ ℝ)) = NegL B := by ext a; simp [NZ, NegL]
    rw [this]; exact ⟨hB c τ w hn hT, rfl⟩
  -- an orbit `I` of last letters with simple roots in `Z`
  obtain ⟨i₀, hi₀, hiZ⟩ := exists_last cs hn hZ (Finset.nonempty_iff_ne_empty.2 hZe)
  obtain ⟨I, hIdef⟩ : ∃ I : B → Prop, ∀ i, I i ↔ ∃ k : ℕ, (τ ^ k) i₀ = i := ⟨_, fun _ => Iff.rfl⟩
  have hI0 : I i₀ := (hIdef _).2 ⟨0, rfl⟩
  have hfwd : ∀ i, I i → I (τ i) := fun i hi => by
    obtain ⟨k, rfl⟩ := (hIdef i).1 hi
    exact (hIdef _).2 ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hfin : ∀ i j, I i → I j → ∃ k : ℕ, (τ ^ k) i = j := fun i j hi hj => by
    obtain ⟨a, rfl⟩ := (hIdef i).1 hi
    obtain ⟨b, rfl⟩ := (hIdef j).1 hj
    have hN : 0 < orderOf τ := orderOf_pos τ
    refine ⟨b + (orderOf τ * a - a), ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have : b + (orderOf τ * a - a) + a = b + orderOf τ * a := by
      have : a ≤ orderOf τ * a := Nat.le_mul_of_pos_left a hN
      omega
    rw [this, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
  have hOrb : Orb τ I := ⟨fun i => ⟨fun h => by
    obtain ⟨k, hk⟩ := hfin (τ i) (τ i₀) h (hfwd _ hI0)
    have h1 : (τ ^ k) i = i₀ := τ.injective (by rw [← hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', pow_succ])
    -- the orbit is finite: go round
    refine (hIdef i).2 ⟨orderOf τ * k - k, ?_⟩
    rw [← h1, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k (orderOf_pos τ)), pow_mul, pow_orderOf_eq_one, one_pow]
    rfl, hfwd i⟩, hfin⟩
  have hIlast : ∀ i, I i → IsLast M c i ∧ simpleRoot i ∈ Z := fun i hi => by
    obtain ⟨k, rfl⟩ := (hIdef i).1 hi
    clear hi
    induction k with
    | zero => exact ⟨hi₀, hiZ⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨⟨(hT.mem _).2 ih.1.1, fun j => ?_⟩, by rw [← tw_simple]; exact hZτ _ ih.2⟩
      obtain ⟨m, rfl⟩ := τ.surjective j
      rw [← tw_simple, hT.eu, ih.1.2 m]; simp only [τ.injective.eq_iff]
  -- the word `r l` with the letters of `I` at the end
  obtain ⟨l, hl⟩ : ∃ l, l = c.filter fun i => I i := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c.filter fun i => ¬ I i := ⟨_, rfl⟩
  have hlI : ∀ i, i ∈ l ↔ I i := fun i => by
    rw [hl, List.mem_filter]; simp only [decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨(hIlast i h).1.1, h⟩⟩
  have hrI : ∀ i, i ∈ r ↔ i ∈ c ∧ ¬ I i := fun i => by rw [hr, List.mem_filter]; simp
  have heu : ∀ a j, eu M c a j = eu M (r ++ l) a j := by rw [hl, hr]; exact last_swp hn I fun i _ hi => (hIlast i hi).1
  have hm : ∀ i, i ∈ c ↔ i ∈ r ++ l := fun i => by
    rw [List.mem_append, hrI, hlI]
    exact ⟨fun h => (em (I i)).elim Or.inr fun h' => Or.inl ⟨h, h'⟩, fun h => h.elim (fun h => h.1) fun h => (hIlast i h).1.1⟩
  have hnl : l.Nodup := by rw [hl]; exact hn.filter _
  have hnr : r.Nodup := by rw [hr]; exact hn.filter _
  have hnlr : (l ++ r).Nodup := List.nodup_append.2 ⟨hnl, hnr, fun a ha b hb hab => ((hrI b).1 hb).2 ((hlI b).1 (hab ▸ ha))⟩
  have hnrl : (r ++ l).Nodup := List.nodup_append_comm.1 hnlr
  have hT1 : Tws cs (r ++ l) τ w := tws_congr hT hm heu
  have hZ1 : IsFil cs (r ++ l) Z := by
    have e : eu M c = eu M (r ++ l) := funext fun a => funext fun j => heu a j
    refine ⟨fun x hx => (posAt_mem hm).1 (hZ.1 x hx), fun x hx y hy hxy hb => hZ.2 x hx y ((posAt_mem hm).2 hy) hxy ?_⟩
    unfold Bef at hb ⊢; rwa [e]
  have hK : ∀ D, Kc cs c D = Kc cs (r ++ l) D := fun D => Kc_congr cs heu hm D
  have hTm : Tm cs c τ w = Tm cs (r ++ l) τ w := Tm_congr cs hm τ w
  have hlen : r.length < n := by
    rw [← hcn, hr]
    exact List.length_filter_lt_length_iff_exists.2 ⟨i₀, hi₀.1, by simpa using hI0⟩
  have hlast1 : ∀ i ∈ l, IsLast M (r ++ l) i := fun i hi => ⟨List.mem_append_right _ hi, fun j => by
    rw [← heu]; exact (hIlast i ((hlI i).1 hi)).1.2 j⟩
  have hcomm : Comm M l := fun i hi j hj hij => last_comm hnrl (hlast1 i hi) (hlast1 j hj) hij
  have hlτ : ∀ i, τ i ∈ l ↔ i ∈ l := fun i => by rw [hlI, hlI]; exact hOrb.stab i
  have hT0 : Tws cs (l ++ r) τ w := tws_rot hnlr hT1 hlτ hcomm
  -- the smaller word
  have hCut : Cut M (r ++ l) r I := by
    refine ⟨fun i => by rw [List.mem_append, hlI], fun i hi => ((hrI i).1 hi).2, fun a ha j hj => ?_⟩
    have : ∀ l' : List B, j ∉ l' → eu M (r ++ l') a j = eu M r a j := by
      intro l'
      induction l' using List.reverseRecOn with
      | nil => intro _; rw [List.append_nil]
      | append_singleton l' t ih =>
        intro h
        rw [← List.append_assoc, eu_append_ne (fun e => h (by simp [e])), ih fun hh => h (List.mem_append_left _ hh)]
    exact this l fun hh => ((hrI j).1 hj).2 ((hlI j).1 hh)
  -- the filter at the rotated word
  obtain ⟨Z', hZ', hx⟩ := fil_backs cs l r Z hnlr hcomm hZ1
  have hld : ∀ i ∈ l, i ∈ l ++ r := fun i hi => List.mem_append_left _ hi
  have hZ'τ : ∀ z ∈ Z', tw τ z ∈ Z' := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := (hx z).1 hz
    have e := mvs_tw cs hT0.diag hT0.mem hnl hcomm hld hlτ h1
    refine (hx _).2 ⟨lab_tw hT0 h1, by rw [e]; exact hZτ _ h2, fun i hi he => ?_⟩
    obtain ⟨m, rfl⟩ := τ.surjective i
    exact h3 m ((hlτ m).1 hi) (tw_inj τ (by rw [← e, he, tw_simple]))
  have hcard : Z'.card < k := by
    have h1 : (Z'.image (mvs cs l)).card = Z'.card := Finset.card_image_of_injOn fun a ha b hb hab =>
      mvs_inj cs l hld a b ((hx a).1 ha).1 ((hx b).1 hb).1 hab
    rw [← h1, ← hZk]
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun h => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha; exact ((hx b).1 hb).2.1
    · obtain ⟨b, hb, he⟩ := Finset.mem_image.1 (h hiZ)
      exact ((hx b).1 hb).2.2 i₀ ((hlI _).2 hI0) he
  -- the rest without the orbit vertices over `-α_I`
  obtain ⟨P, hP⟩ : ∃ P : CPFVtx B → Prop, ∀ v, P v ↔ ∃ i, I i ∧ v.root = -simpleRoot i := ⟨_, fun _ => Iff.rfl⟩
  have hdel : (Kc cs (r ++ l) (NZ Z)).filter (fun s => ∀ v ∈ s, ¬ P v) = Kc cs (r ++ l) (mvs cs l '' {a | IsLab cs (l ++ r) a ∧ a ∈ NZ Z'}) := by
    have hlab : ∀ a, IsLab cs (r ++ l) a → ((a ∈ NZ Z ∧ ∀ i, I i → a ≠ -simpleRoot i) ↔ a ∈ mvs cs l '' {a | IsLab cs (l ++ r) a ∧ a ∈ NZ Z'}) := by
      intro a ha
      have ha' : IsLab cs (l ++ r) a := (lab_mem_congr fun i => by simp [or_comm]).1 ha
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hneg : Neg a
        · obtain ⟨j, rfl⟩ := hneg
          exact ⟨_, ⟨ha', Or.inl ⟨j, rfl⟩⟩, mvs_neg_off cs fun hj => h2 j ((hlI j).1 hj) rfl⟩
        have haZ : a ∈ Z := h1.resolve_left hneg
        by_cases h3 : ∃ i ∈ l, a = simpleRoot i
        · obtain ⟨i, hi, rfl⟩ := h3
          exact ⟨-simpleRoot i, ⟨Or.inr ⟨i, hld i hi, rfl⟩, Or.inl ⟨i, rfl⟩⟩, mvs_neg_on cs hnl hcomm hi⟩
        · have hsurj : Set.SurjOn (mvs cs l) {a | IsLab cs (l ++ r) a} {a | IsLab cs (l ++ r) a} :=
            ((lab_finite cs (l ++ r)).injOn_iff_bijOn_of_mapsTo (fun x hx => mvs_lab cs l hld x hx)).1
              (fun x hx y hy h => mvs_inj cs l hld x y hx hy h) |>.surjOn
          obtain ⟨x, hx1, hx2⟩ := hsurj ha'
          refine ⟨x, ⟨hx1, Or.inr ((hx x).2 ⟨hx1, by rw [hx2]; exact haZ, fun i hi he => h3 ⟨i, hi, by rw [← hx2, he]⟩⟩)⟩, hx2⟩
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        rcases hx2 with ⟨j, rfl⟩ | hx2
        · by_cases hj : j ∈ l
          · rw [mvs_neg_on cs hnl hcomm hj]
            exact ⟨Or.inr (hIlast j ((hlI j).1 hj)).2, fun i _ he => sr_not_neg j ⟨i, he⟩⟩
          · rw [mvs_neg_off cs hj]
            exact ⟨Or.inl ⟨j, rfl⟩, fun i hi he => hj (by rw [nsr_inj he]; exact (hlI i).2 hi)⟩
        · have := ((hx x).1 hx2).2.1
          exact ⟨Or.inr this, fun i _ he => not_neg_of_pos (hZ.1 _ this).1 ⟨i, he⟩⟩
    ext F
    rw [Finset.mem_filter, mem_Kc, mem_Kc]
    constructor
    · rintro ⟨⟨f, z, hf, hfD, hz, rfl⟩, h2⟩
      refine ⟨f, z, hf, fun a ha => (hlab a (hf.1 a ha)).1 ⟨hfD a ha, fun i hi he => ?_⟩, hz, rfl⟩
      exact h2 _ (Finset.mem_image_of_mem _ ha) ((hP _).2 ⟨i, hi, he⟩)
    · rintro ⟨f, z, hf, hfD, hz, rfl⟩
      refine ⟨⟨f, z, hf, fun a ha => ((hlab a (hf.1 a ha)).2 (hfD a ha)).1, hz, rfl⟩, fun v hv hv' => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨i, hi, he⟩ := (hP _).1 hv'
      exact ((hlab a (hf.1 a ha)).2 (hfD a ha)).2 i hi he
  have hrest0 := IHk Z'.card hcard (l ++ r) Z' τ w (by
    rw [← hcn, hl, hr, List.length_append, add_comm]
    have := List.length_eq_length_filter_add (l := c) (fun i => decide (I i))
    simp only [decide_not]; omega) rfl hnlr hT0 hZ' hZ'τ
  have hNZ : Kc cs (l ++ r) (NZ Z') = Kc cs (l ++ r) {a | IsLab cs (l ++ r) a ∧ a ∈ NZ Z'} := Kc_labels cs fun a ha => ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
  have hrest := (orbit_rot hnlr hcomm hT0 hlτ (D := {a | IsLab cs (l ++ r) a ∧ a ∈ NZ Z'}) fun a ha => ha.1).down (by rw [← hNZ]; exact hrest0.1)
  rw [← hdel, orbitC_del, ← hNZ, hrest0.2] at hrest
  have hbase : orbitC (Kc cs (l ++ r) (NegL B)) (Tm cs (l ++ r) τ w) = orbitC (Kc cs (r ++ l) (NegL B)) (Tm cs (r ++ l) τ w) := by
    have h : ∀ i, i ∈ l ++ r ↔ i ∈ r ++ l := fun i => by simp [or_comm]
    rw [Kc_neg_congr cs h, Tm_congr cs h]
  rw [hbase] at hrest
  rw [hK, hK, hTm]
  -- the vertices over `-α_I`
  obtain ⟨K, hKdef⟩ : ∃ K, K = orbitC (Kc cs (r ++ l) (NZ Z)) (Tm cs (r ++ l) τ w) := ⟨_, rfl⟩
  have hKc : IsComplex K := by rw [hKdef]; exact F16.OrbitApi.orbitC_isComplex _ _ (Kc_complex cs _ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (AtomOf (CPFVtx B)), ∀ q, q ∈ Q ↔ {q} ∈ K ∧ ∃ v ∈ q.val, P v :=
    ⟨(K.biUnion id).filter fun q => {q} ∈ K ∧ ∃ v ∈ q.val, P v, fun q => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨_, h.1, Finset.mem_singleton_self q⟩, h⟩⟩⟩
  have hfil : (K.filter fun s => Disjoint s Q) = K.filter fun A => ∀ a ∈ A, ∀ v ∈ a.val, ¬ P v := by
    refine Finset.filter_congr fun s hs => ?_
    rw [Finset.disjoint_left]
    exact ⟨fun h a ha v hv hPv => h ha ((hQ a).2 ⟨hKc.2 s hs _ (Finset.singleton_subset_iff.2 ha), v, hv, hPv⟩),
      fun h a ha haQ => by obtain ⟨_, v, hv, hPv⟩ := (hQ a).1 haQ; exact h a ha v hv hPv⟩
  have hatom : ∀ q, {q} ∈ K → q.val ∈ atoms (Kc cs (r ++ l) (NZ Z)) (Tm cs (r ++ l) τ w) := fun q hq => by
    rw [hKdef] at hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hq).1 (Finset.mem_singleton_self q)); exact hs
  have hID : ∀ i, I i → -simpleRoot i ∈ NZ Z := fun i _ => Or.inl ⟨i, rfl⟩
  have hres := E8Shell.delSet hKc Q ?_ (by rw [hfil, hKdef]; exact hrest.1) ?_
  · rw [hKdef] at hres hfil
    refine ⟨hres.1, ?_⟩
    rw [hres.2, hfil]; exact hrest.2
  · -- two of them are in no common face
    intro s hs q hq q' hq' hqs hqs'
    obtain ⟨hqK, v, hv, hPv⟩ := (hQ q).1 hq
    obtain ⟨hqK', v', hv', hPv'⟩ := (hQ q').1 hq'
    have hsU : s.biUnion AtomOf.val ∈ Kc cs (r ++ l) (NZ Z) := by rw [hKdef] at hs; exact (F16.OrbitApi.mem_orbitC_iff.1 hs).2
    obtain ⟨f, z, hf, _, _, he⟩ := mem_Kc.1 hsU
    have huniq : ∀ u u' : CPFVtx B, u ∈ s.biUnion AtomOf.val → u' ∈ s.biUnion AtomOf.val → u.root = u'.root → u = u' := by
      intro u u' hu hu' h
      rw [he] at hu hu'
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hu'
      have : a = b := h
      rw [this]
    obtain ⟨i, hi, hvi⟩ := (hP v).1 hPv
    obtain ⟨j, hj, hvj⟩ := (hP v').1 hPv'
    -- the atom of `q` holds a vertex with the label `-α_j`
    obtain ⟨_, _, hqT, _⟩ := F16.OrbitApi.mem_atoms_iff.1 (hatom q hqK)
    have hj' : ∃ u ∈ q.val, u.root = -simpleRoot j := by
      obtain ⟨k, rfl⟩ := hOrb.trans i j hi hj
      have : ∀ k : ℕ, ∃ u ∈ q.val, u.root = -simpleRoot ((τ ^ k) i) := by
        intro k
        induction k with
        | zero => exact ⟨v, hv, hvi⟩
        | succ k ih =>
          obtain ⟨u, hu, hur⟩ := ih
          have h1 := Finset.mem_image_of_mem (Tm cs (r ++ l) τ w) hu
          rw [hqT] at h1
          refine ⟨_, h1, ?_⟩
          change tw τ u.root = _
          rw [hur, map_neg, tw_simple, pow_succ', Equiv.Perm.mul_apply]
      exact this k
    obtain ⟨u, hu, hur⟩ := hj'
    have h1 : u = v' := huniq u v' (Finset.mem_biUnion.2 ⟨q, hqs, hu⟩) (Finset.mem_biUnion.2 ⟨q', hqs', hv'⟩) (by rw [hur, hvj])
    subst h1
    have h2 := F16.OrbitApi.atom_eq_of_mem (Kc_complex cs _ _) (hatom q hqK) (hatom q' hqK') hu hv'
    cases q; cases q'; simp only at h2; rw [h2]
  · -- the link of each of them
    intro q hq hqK
    obtain ⟨_, v, hv, hPv⟩ := (hQ q).1 hq
    obtain ⟨i, hi, hvi⟩ := (hP v).1 hPv
    rw [hfil]
    rw [hKdef] at hqK ⊢
    obtain ⟨w', g, hTw, hTw', hg, hconj, hrel⟩ := orbit_link hCut hT1 hOrb hID hqK hv hi hvi
    -- the link is the statement at the smaller word
    obtain ⟨Z'', hZ''⟩ : ∃ Z'' : Finset (B →₀ ℝ), ∀ z, z ∈ Z'' ↔ z ∈ Z ∧ PosAt cs r z := ⟨Z.filter fun z => PosAt cs r z, fun z => Finset.mem_filter⟩
    have hKr : Kc cs r (NZ Z) = Kc cs r (NZ Z'') := Kc_labels cs fun a ha => by
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · rcases ha with ha | ⟨i, _, rfl⟩
          · exact Or.inr ((hZ'' a).2 ⟨h, ha⟩)
          · exact Or.inl ⟨i, rfl⟩
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ((hZ'' a).1 h).1
    have hfilr : IsFil cs r Z'' := by
      refine ⟨fun x hx => ((hZ'' x).1 hx).2, fun x hx y hy hxy hb => (hZ'' y).2 ⟨?_, hy⟩⟩
      obtain ⟨hx1, hx2⟩ := (hZ'' x).1 hx
      have up : ∀ a, PosAt cs r a → PosAt cs (r ++ l) a := fun a ha => ⟨ha.1, fun i hi => ha.2 i fun hh => hi (List.mem_append_left _ hh)⟩
      have e : ∀ a b, PosAt cs r a → PosAt cs r b → pr b (eu M (r ++ l) a) = pr b (eu M r a) := fun a b ha hb => pr_congr fun j hj =>
        hCut.eu a (fun i hi => ha.2 i fun hh => hCut.dis i hh hi) j (by by_contra hh; exact hj (hb.2 j hh))
      refine hZ1.2 x hx1 y (up y hy) hxy ?_
      unfold Bef at hb ⊢; rwa [e x y hx2 hy, e y x hy hx2]
    have hZ''τ : ∀ z ∈ Z'', tw τ z ∈ Z'' := fun z hz => (hZ'' _).2 ⟨hZτ z ((hZ'' z).1 hz).1, posAt_tw hTw' ((hZ'' z).1 hz).2⟩
    have hIH := IHn r.length hlen Z''.card r Z'' τ w' rfl rfl hnr hTw' hfilr hZ''τ
    rw [← hKr] at hIH
    haveI : Nonempty (AtomOf (CPFVtx B)) := ⟨q⟩
    have h1 := hrel.symm.down hIH.1
    refine ⟨h1.1, ?_⟩
    rw [h1.2, hIH.2]
    have h2 := base_dim hCut hTw hTw' hOrb hi (hB _ τ w' hnrl hTw)
    rw [h2.2, (orbit_conj hT1 hTw hg hconj (NegL B)).down (hB _ τ w hnrl hT1) |>.2]
    exact hrest.2.symm

end MSL

namespace MSL

open MSTHM2
open F1 F16 F74 L84F
open scoped Classical
set_option linter.unusedSectionVars false
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### Reversal of the word -/

theorem pr_ite (b : B →₀ ℝ) (y : B → ℝ) (s : B) (t : ℝ) (h : ∀ j, j ≠ s → y j = 0) (hs : y s = t) : pr b y = b s * t := by
  unfold pr; rw [Finset.sum_eq_single s, hs]
  · intro j _ hj; rw [h j hj, mul_zero]
  · intro hh; exact absurd (Finset.mem_univ s) hh

/-- the pairing at the reversed word is the transposed pairing. -/
theorem pr_rev : ∀ (c : List B), c.Nodup → ∀ a b : B →₀ ℝ, pr b (eu M c.reverse a) = pr a (eu M c b)
  | [], _, a, b => by unfold pr; simp [eu]
  | s :: c, hn, a, b => by
    have hn' := List.nodup_cons.1 hn
    have ih := pr_rev c hn'.2 a b
    have hsr : s ∉ c.reverse := by simpa using hn'.1
    have h1 : pr b (eu M (s :: c).reverse a) = pr b (eu M c.reverse a) + b s * (a s + (c.reverse.map fun i => cC M s i * a i).sum) := by
      rw [List.reverse_cons, ← pr_ite b (fun j => eu M (c.reverse ++ [s]) a j - eu M c.reverse a j) s _ (fun j hj => by
        rw [eu_append_ne hj, sub_self]) (by rw [eu_append_self hsr, eu_notMem hsr, sub_zero])]
      unfold pr; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : pr a (eu M (s :: c) b) = pr a (eu M c b) + b s * (a s + ∑ j ∈ c.toFinset, cC M s j * a j) := by
      have e : ∀ j, eu M (s :: c) b j = eu M c b j + ((if j = s then b s else 0) + if j ∈ c then cC M s j * b s else 0) := fun j => by
        change (if j = s then b s else eu M c b j + (if j ∈ c then cC M s j * b s else 0)) = _
        by_cases hj : j = s
        · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl, eu_notMem hn'.1, ite_eq_right hn'.1]; ring
        · rw [ite_eq_right hj, ite_eq_right hj]; ring
      unfold pr
      simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Finset.sum_filter, Finset.mul_sum]
      have : Finset.univ.filter (fun j => j ∈ c) = c.toFinset := by ext j; simp
      rw [this]
      congr 1
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : (c.reverse.map fun i => cC M s i * a i).sum = ∑ j ∈ c.toFinset, cC M s j * a j := by
      rw [List.map_reverse, List.sum_reverse, List.sum_toFinset _ hn'.2]
    rw [h1, h2, h3, ih]

theorem bef_rev {c : List B} (hn : c.Nodup) (x y : B →₀ ℝ) : Bef M c.reverse x y ↔ Bef M c y x := by
  unfold Bef; rw [pr_rev c hn, pr_rev c hn, or_comm]

theorem idl_rev {cs : CoxeterSystem M W} {c : List B} (hn : c.Nodup) {P : Finset (B →₀ ℝ)} : IsIdl cs c P ↔ IsFil cs c.reverse P := by
  unfold IsIdl IsFil
  simp only [bef_rev hn, posAt_mem (cs := cs) (c := c.reverse) (d := c) fun i => List.mem_reverse]

/-- a letter with no neighbour before it. -/
def IsFirst (M : CoxeterMatrix B) (c : List B) (i : B) : Prop := IsLast M c.reverse i

theorem eu_of_pr {c d : List B} (h : ∀ a b : B →₀ ℝ, pr b (eu M c a) = pr b (eu M d a)) (a : B →₀ ℝ) (j : B) : eu M c a j = eu M d a j := by
  have := h a (simpleRoot j); rwa [pr_simple, pr_simple] at this

/-- The word with the letters of `I` at the start. -/
theorem first_swp {c : List B} (hn : c.Nodup) (I : B → Prop) (hI : ∀ i ∈ c, I i → IsFirst M c i) :
    ∀ a j, eu M c a j = eu M (c.filter (fun i => I i) ++ c.filter fun i => ¬ I i) a j := by
  have hnr : c.reverse.Nodup := List.nodup_reverse.2 hn
  have h1 := last_swp hnr I fun i hi => hI i (List.mem_reverse.1 hi)
  have hn2 : (c.filter (fun i => I i) ++ c.filter fun i => ¬ I i).Nodup := by
    refine List.nodup_append.2 ⟨hn.filter _, hn.filter _, fun a ha b hb hab => ?_⟩
    subst hab
    have h1 := (List.mem_filter.1 ha).2; have h2 := (List.mem_filter.1 hb).2
    simp at h1 h2; exact h2 h1
  refine eu_of_pr fun a b => ?_
  rw [← pr_rev c hn, ← pr_rev _ hn2, List.reverse_append, ← List.filter_reverse, ← List.filter_reverse]
  exact congrArg _ (funext fun j => h1 b j)

/-! ### Rotation forward: an ideal and a filter -/

theorem not_bef_last (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {y : B →₀ ℝ} (hy : PosAt cs (c ++ [s]) y) (hne : y ≠ simpleRoot s) :
    ¬ Bef M (c ++ [s]) (simpleRoot s) y := by
  have h1 : IsFirst M (c ++ [s]).reverse s := by
    unfold IsFirst; rw [List.reverse_reverse]
    refine ⟨by simp, fun j => ?_⟩
    rw [eu_simple_split (List.nodup_append_comm.1 (by simpa using hn))]; simp
  have hn2 : (c ++ [s]).Nodup := List.nodup_append_comm.1 (by simpa using hn)
  rw [← bef_rev hn2, List.reverse_append]
  have hn3 : (s :: c.reverse).Nodup := by simpa using hn
  exact not_bef_head cs hn3 ((posAt_mem fun i => by simp [or_comm]).1 hy) hne

theorem fil_fwd (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {Z : Finset (B →₀ ℝ)} (hZ : IsFil cs (s :: c) Z) :
    IsFil cs (c ++ [s]) (insert (simpleRoot s) ((Z.erase (simpleRoot s)).image (gr cs (cs.simple s)))) := by
  have hm : ∀ i, i ∈ c ++ [s] ↔ i ∈ s :: c := fun i => by simp [or_comm]
  refine ⟨fun x hx => ?_, fun x hx y hy hxy hb => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact posAt_simple cs (by simp)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact posAt_move cs hm (hZ.1 z (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)
  · by_cases hys : y = simpleRoot s
    · rw [hys]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact absurd hb (not_bef_last cs hn hy hys)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hzp := hZ.1 z (Finset.mem_of_mem_erase hz)
    have hy' : PosAt cs (s :: c) (gr cs (cs.simple s) y) := posAt_move cs (fun _ => Iff.rfl) ((posAt_mem hm).1 hy) hys
    have h1 := hZ.2 z (Finset.mem_of_mem_erase hz) _ hy' (fun h => hxy (by rw [h, gr_ss])) ((bef_move cs hn hzp.2 hy'.2).1 (by rw [gr_ss]; exact hb))
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_erase.2 ⟨fun h => ?_, h1⟩, gr_ss cs s y⟩)
    have : y = -simpleRoot s := by rw [← gr_ss cs s y, h, gr_simple_self]
    exact not_neg_of_pos hy.1 ⟨s, this⟩

theorem idl_fwd (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {P : Finset (B →₀ ℝ)} (hP : IsIdl cs (s :: c) P) :
    IsIdl cs (c ++ [s]) ((P.erase (simpleRoot s)).image (gr cs (cs.simple s))) := by
  have hm : ∀ i, i ∈ c ++ [s] ↔ i ∈ s :: c := fun i => by simp [or_comm]
  have hp : ∀ z ∈ P.erase (simpleRoot s), PosAt cs (c ++ [s]) (gr cs (cs.simple s) z) := fun z hz =>
    posAt_move cs hm (hP.1 z (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)
  have ns : ∀ u, u ∈ positiveRoots cs → gr cs (cs.simple s) u ≠ simpleRoot s := fun u hu he => by
    have : u = -simpleRoot s := by rw [← gr_ss cs s u, he, gr_simple_self]
    exact not_neg_of_pos hu ⟨s, this⟩
  refine ⟨fun x hx => ?_, fun x hx y hy hxy hb => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx; exact hp z hz
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hzp := hP.1 z (Finset.mem_of_mem_erase hz)
    by_cases hys : y = simpleRoot s
    · subst hys; exact absurd hb (not_bef_last cs hn (hp z hz) (ns z hzp.1))
    have hy' : PosAt cs (s :: c) (gr cs (cs.simple s) y) := posAt_move cs (fun _ => Iff.rfl) ((posAt_mem hm).1 hy) hys
    have h1 := hP.2 z (Finset.mem_of_mem_erase hz) _ hy' (fun h => hxy (by rw [h, gr_ss])) ((bef_move cs hn hy'.2 hzp.2).1 (by rw [gr_ss]; exact hb))
    exact Finset.mem_image.2 ⟨_, Finset.mem_erase.2 ⟨ns y hy.1, h1⟩, gr_ss cs s y⟩

theorem idl_fwds (cs : CoxeterSystem M W) : ∀ (l c : List B) (P Z : Finset (B →₀ ℝ)), (l ++ c).Nodup → Comm M l → IsIdl cs (l ++ c) P → IsFil cs (l ++ c) Z →
    ∃ P' Z', IsIdl cs (c ++ l) P' ∧ IsFil cs (c ++ l) Z' ∧ (∀ x, IsLab cs (l ++ c) x → (mvs cs l x ∈ P' ↔ x ∈ P ∧ ∀ i ∈ l, x ≠ simpleRoot i)) ∧
      ∀ x, IsLab cs (l ++ c) x → (mvs cs l x ∈ Z' ↔ (x ∈ Z ∧ ∀ i ∈ l, x ≠ simpleRoot i) ∨ ∃ i ∈ l, x = -simpleRoot i)
  | [], c, P, Z, _, _, hP, hZ => by
    refine ⟨P, Z, by simpa using hP, by simpa using hZ, fun x _ => ?_, fun x _ => ?_⟩ <;> simp [mvs]
  | s :: l, c, P, Z, hn, hc, hP, hZ => by
    have hn' := List.nodup_cons.1 hn
    have hsl : s ∉ l := fun h => hn'.1 (List.mem_append_left _ h)
    have hn1 : (l ++ (c ++ [s])).Nodup := by
      rw [← List.append_assoc]; exact List.nodup_append_comm.1 (by simpa using hn)
    have h1 := idl_fwd cs (c := l ++ c) hn hP
    have h2 := fil_fwd cs (c := l ++ c) hn hZ
    rw [List.append_assoc] at h1 h2
    obtain ⟨P', Z', h3, h4, h5, h6⟩ := idl_fwds cs l (c ++ [s]) _ _ hn1 (fun i hi j hj => hc i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)) h1 h2
    have e : c ++ [s] ++ l = c ++ s :: l := by simp
    rw [e] at h3 h4
    have hm : ∀ i, i ∈ l ++ (c ++ [s]) ↔ i ∈ s :: l ++ c := fun i => by simp; tauto
    have hlab : ∀ x, IsLab cs (s :: l ++ c) x → IsLab cs (l ++ (c ++ [s])) (mv cs s x) := fun x hx =>
      (lab_mem_congr hm).2 (mv_lab cs (by simp) hx)
    have fix : ∀ i ∈ l, mv cs s (simpleRoot i) = simpleRoot i := fun i hi => by
      have : crd M (simpleRoot i) s = 0 := hc s (by simp) i (by simp [hi]) (ne_of_mem_of_not_mem hi hsl).symm
      rw [mv_pos cs s (sr_pos cs i), gr_simple, this, zero_smul, sub_zero]
    have inv : ∀ x, IsLab cs (s :: l ++ c) x → ∀ y, mv cs s x = y → x = mv cs s y := fun x hx y h => by rw [← h, mv_mv cs s hx]
    -- the head letter
    have im : ∀ (Q : Finset (B →₀ ℝ)), (∀ z ∈ Q, PosAt cs (s :: l ++ c) z) → ∀ x, IsLab cs (s :: l ++ c) x →
        (mv cs s x ∈ (Q.erase (simpleRoot s)).image (gr cs (cs.simple s)) ↔ x ∈ Q ∧ x ≠ simpleRoot s) := fun Q hQ x hx => by
      constructor
      · intro h
        obtain ⟨z, hz, he⟩ := Finset.mem_image.1 h
        have hzQ := Finset.mem_of_mem_erase hz
        have : x = z := by
          rw [inv x hx _ he.symm, mv_pos cs s (gr_pos cs s (hQ z hzQ).1 (Finset.ne_of_mem_erase hz)), gr_ss]
        rw [this]; exact ⟨hzQ, Finset.ne_of_mem_erase hz⟩
      · rintro ⟨h, hne⟩
        rw [mv_pos cs s (hQ x h).1]; exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hne, h⟩)
    have ne_l : ∀ x, IsLab cs (s :: l ++ c) x → ((∀ i ∈ l, mv cs s x ≠ simpleRoot i) ↔ ∀ i ∈ l, x ≠ simpleRoot i) := fun x hx =>
      ⟨fun h i hi he => h i hi (by rw [he, fix i hi]), fun h i hi he => h i hi (by rw [inv x hx _ he, fix i hi])⟩
    have neg_l : ∀ x, IsLab cs (s :: l ++ c) x → ((∃ i ∈ l, mv cs s x = -simpleRoot i) ↔ ∃ i ∈ l, x = -simpleRoot i) := fun x hx =>
      ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, by rw [inv x hx _ he, mv_neg_ne cs (ne_of_mem_of_not_mem hi hsl)]⟩,
        fun ⟨i, hi, he⟩ => ⟨i, hi, by rw [he, mv_neg_ne cs (ne_of_mem_of_not_mem hi hsl)]⟩⟩
    refine ⟨P', Z', h3, h4, fun x hx => ?_, fun x hx => ?_⟩
    · change mvs cs l (mv cs s x) ∈ P' ↔ _
      rw [h5 _ (hlab x hx), im P hP.1 x hx, ne_l x hx]
      simp only [List.mem_cons, forall_eq_or_imp]; tauto
    · change mvs cs l (mv cs s x) ∈ Z' ↔ _
      have hs : mv cs s x = simpleRoot s ↔ x = -simpleRoot s :=
        ⟨fun h => by rw [inv x hx _ h, mv_self], fun h => by rw [h, mv_neg_self]⟩
      rw [h6 _ (hlab x hx), Finset.mem_insert, im Z hZ.1 x hx, ne_l x hx, neg_l x hx, hs]
      have hz : x = -simpleRoot s → ∀ i ∈ l, x ≠ simpleRoot i := fun h i _ he => sr_not_neg i ⟨s, by rw [← he, h]⟩
      simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]; tauto

theorem two_ends (cs : CoxeterSystem M W) : ∀ (k : ℕ) (c : List B) (P Z : Finset (B →₀ ℝ)) (τ : Equiv.Perm B) (w : W), P.card = k → c.Nodup → Tws cs c τ w →
      IsIdl cs c P → IsFil cs c Z → (∀ z ∈ P, tw τ z ∈ P) → (∀ z ∈ Z, tw τ z ∈ Z) → SHL.Shellable (orbitC (Kc cs c (NPZ P Z)) (Tm cs c τ w)) ∧
        (Module.finrank ℝ (fixIn (Ec M c) (Al cs c τ w)) : ℤ) = dim (orbitC (Kc cs c (NPZ P Z)) (Tm cs c τ w)) + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro c P Z τ w hPk hn hT hP hZ hPτ hZτ
  by_cases hPe : P = ∅
  · subst hPe
    have : NPZ (∅ : Finset (B →₀ ℝ)) Z = NZ Z := by ext a; simp [NPZ, NZ]
    rw [this]
    have h1 := main_ind cs (fun c τ w _ h => (base_shellable h).1) _ _ c Z τ w rfl rfl hn hT hZ hZτ
    exact ⟨h1.1, by rw [h1.2]; exact (base_shellable hT).2⟩
  have hnr : c.reverse.Nodup := List.nodup_reverse.2 hn
  obtain ⟨i₀, hi₀, hiP⟩ := exists_last cs hnr ((idl_rev hn).1 hP) (Finset.nonempty_iff_ne_empty.2 hPe)
  have hTr : ∀ a j, eu M c.reverse (tw τ a) (τ j) = eu M c.reverse a j := fun a j => by
    rw [← pr_simple (τ j) (eu M c.reverse (tw τ a)), ← pr_simple j (eu M c.reverse a), pr_rev c hn, pr_rev c hn, ← tw_simple]
    exact pr_tw a _ _ fun i => hT.eu _ i
  obtain ⟨I, hIdef⟩ : ∃ I : B → Prop, ∀ i, I i ↔ IsFirst M c i ∧ simpleRoot i ∈ P := ⟨_, fun _ => Iff.rfl⟩
  have hfwd : ∀ i, I i → I (τ i) := fun i hi => by
    obtain ⟨h1, h2⟩ := (hIdef i).1 hi
    refine (hIdef _).2 ⟨⟨by rw [List.mem_reverse, hT.mem, ← List.mem_reverse]; exact h1.1, fun j => ?_⟩, by rw [← tw_simple]; exact hPτ _ h2⟩
    obtain ⟨m, rfl⟩ := τ.surjective j
    rw [← tw_simple, hTr, h1.2 m]; simp only [τ.injective.eq_iff]
  have hstab : ∀ i, I (τ i) ↔ I i := fun i => ⟨fun h => by
    have h1 : ∀ k : ℕ, I ((τ ^ k) (τ i)) := fun k => by
      induction k with
      | zero => exact h
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hfwd _ ih
    have h2 := h1 (orderOf τ - 1)
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos τ), pow_orderOf_eq_one] at h2
    exact h2, hfwd i⟩
  have hI0 : I i₀ := (hIdef _).2 ⟨hi₀, hiP⟩
  have hIf : ∀ i, I i → i ∈ c := fun i hi => List.mem_reverse.1 ((hIdef i).1 hi).1.1
  obtain ⟨l, hl⟩ : ∃ l, l = c.filter fun i => I i := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c.filter fun i => ¬ I i := ⟨_, rfl⟩
  have hlI : ∀ i, i ∈ l ↔ I i := fun i => by
    rw [hl, List.mem_filter]; simp only [decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨hIf i h, h⟩⟩
  have hrI : ∀ i, i ∈ r ↔ i ∈ c ∧ ¬ I i := fun i => by rw [hr, List.mem_filter]; simp
  have heu : ∀ a j, eu M c a j = eu M (l ++ r) a j := by rw [hl, hr]; exact first_swp hn I fun i _ hi => ((hIdef i).1 hi).1
  have hm : ∀ i, i ∈ c ↔ i ∈ l ++ r := fun i => by
    rw [List.mem_append, hrI, hlI]
    exact ⟨fun h => (em (I i)).elim Or.inl fun h' => Or.inr ⟨h, h'⟩, fun h => h.elim (hIf i) fun h => h.1⟩
  have hnl : l.Nodup := by rw [hl]; exact hn.filter _
  have hnr' : r.Nodup := by rw [hr]; exact hn.filter _
  have hnlr : (l ++ r).Nodup := List.nodup_append.2 ⟨hnl, hnr', fun a ha b hb hab => ((hrI b).1 hb).2 ((hlI b).1 (hab ▸ ha))⟩
  have hcomm : Comm M l := fun i hi j hj hij => last_comm hnr ((hIdef i).1 ((hlI i).1 hi)).1 ((hIdef j).1 ((hlI j).1 hj)).1 hij
  have hlτ : ∀ i, τ i ∈ l ↔ i ∈ l := fun i => by rw [hlI, hlI]; exact hstab i
  have hT0 : Tws cs (l ++ r) τ w := tws_congr hT hm heu
  have hee : eu M c = eu M (l ++ r) := funext fun a => funext fun j => heu a j
  have hP0 : IsIdl cs (l ++ r) P := by
    refine ⟨fun x hx => (posAt_mem hm).1 (hP.1 x hx), fun x hx y hy hxy hb => hP.2 x hx y ((posAt_mem hm).2 hy) hxy ?_⟩
    unfold Bef at hb ⊢; rwa [hee]
  have hZ0 : IsFil cs (l ++ r) Z := by
    refine ⟨fun x hx => (posAt_mem hm).1 (hZ.1 x hx), fun x hx y hy hxy hb => hZ.2 x hx y ((posAt_mem hm).2 hy) hxy ?_⟩
    unfold Bef at hb ⊢; rwa [hee]
  have hld : ∀ i ∈ l, i ∈ l ++ r := fun i hi => List.mem_append_left _ hi
  obtain ⟨P', Z', hP', hZ', hPx, hZx⟩ := idl_fwds cs l r P Z hnlr hcomm hP0 hZ0
  -- each label at the new word comes from a label at the old word
  have hsurj : ∀ y, IsLab cs (r ++ l) y → ∃ x, IsLab cs (l ++ r) x ∧ mvs cs l x = y := by
    have h1 : Set.SurjOn (mvs cs l) {a | IsLab cs (l ++ r) a} {a | IsLab cs (l ++ r) a} :=
      ((lab_finite cs (l ++ r)).injOn_iff_bijOn_of_mapsTo (fun x hx => mvs_lab cs l hld x hx)).1
        (fun x hx y hy h => mvs_inj cs l hld x y hx hy h) |>.surjOn
    intro y hy
    obtain ⟨x, h2, h3⟩ := h1 ((lab_mem_congr fun i => by simp [or_comm]).1 hy)
    exact ⟨x, h2, h3⟩
  have hTe : Tws cs (r ++ l) τ w := by
    -- rotation forward is the inverse of rotation back
    have h : ∀ i, i ∈ l ++ r ↔ i ∈ r ++ l := fun i => by simp [or_comm]
    refine ⟨hT0.diag, fun i => by rw [← h, ← h]; exact hT0.mem i, fun a j => ?_, fun i hi => hT0.inP i fun hh => hi ((h i).1 hh)⟩
    have hq : (l.reverse ++ r.reverse).Nodup := by
      have := List.nodup_reverse.2 (List.nodup_append_comm.1 hnlr)
      rwa [List.reverse_append] at this
    have key : ∀ a j, eu M (r ++ l) a j = pr a (eu M (l.reverse ++ r.reverse) (simpleRoot j)) := fun a j => by
      have e : r ++ l = (l.reverse ++ r.reverse).reverse := by simp
      rw [← pr_simple j (eu M (r ++ l) a), e]
      exact pr_rev _ hq a (simpleRoot j)
    have hTb : Tws cs (r.reverse ++ l.reverse) τ w := by
      have hrr : (l ++ r).reverse = r.reverse ++ l.reverse := List.reverse_append
      refine ⟨hT0.diag, fun i => ?_, fun a j => ?_, fun i hi => hT0.inP i fun hh => hi (by rw [← hrr]; exact List.mem_reverse.2 hh)⟩
      · rw [← hrr, List.mem_reverse, List.mem_reverse]; exact hT0.mem i
      · rw [← hrr, ← pr_simple (τ j) (eu M _ (tw τ a)), ← pr_simple j (eu M _ a), pr_rev _ hnlr, pr_rev _ hnlr, ← tw_simple]
        exact pr_tw a _ _ fun i => hT0.eu _ i
    have hTc := tws_rot (l := l.reverse) (c := r.reverse) hq hTb
      (fun i => by rw [List.mem_reverse, List.mem_reverse]; exact hlτ i) fun i hi j hj => hcomm i (List.mem_reverse.1 hi) j (List.mem_reverse.1 hj)
    rw [key, key, ← tw_simple]
    exact pr_tw a _ _ fun i => hTc.eu _ i
  have hP'τ : ∀ z ∈ P', tw τ z ∈ P' := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hsurj z (posAt_lab (hP'.1 z hz))
    rw [← mvs_tw cs hT0.diag hT0.mem hnl hcomm hld hlτ hx, hPx _ (lab_tw hT0 hx)]
    obtain ⟨h1, h2⟩ := (hPx x hx).1 hz
    refine ⟨hPτ x h1, fun i hi he => ?_⟩
    obtain ⟨m, rfl⟩ := τ.surjective i
    exact h2 m ((hlτ m).1 hi) (tw_inj τ (by rw [he, tw_simple]))
  have hZ'τ : ∀ z ∈ Z', tw τ z ∈ Z' := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hsurj z (posAt_lab (hZ'.1 z hz))
    rw [← mvs_tw cs hT0.diag hT0.mem hnl hcomm hld hlτ hx, hZx _ (lab_tw hT0 hx)]
    rcases (hZx x hx).1 hz with ⟨h1, h2⟩ | ⟨i, hi, rfl⟩
    · refine Or.inl ⟨hZτ x h1, fun i hi he => ?_⟩
      obtain ⟨m, rfl⟩ := τ.surjective i
      exact h2 m ((hlτ m).1 hi) (tw_inj τ (by rw [he, tw_simple]))
    · exact Or.inr ⟨τ i, (hlτ i).2 hi, by rw [map_neg, tw_simple]⟩
  have hcard : P'.card < k := by
    have h1 : P' ⊆ (P.erase (simpleRoot i₀)).image (mvs cs l) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hsurj y (posAt_lab (hP'.1 y hy))
      obtain ⟨h1, h2⟩ := (hPx x hx).1 hy
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h2 i₀ ((hlI _).2 hI0), h1⟩)
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hiP, hPk] at h2
    have : 0 < k := by rw [← hPk]; exact Finset.card_pos.2 ⟨_, hiP⟩
    omega
  have hIH := IH P'.card hcard (r ++ l) P' Z' τ w rfl (List.nodup_append_comm.1 hnlr) hTe hP' hZ' hP'τ hZ'τ
  -- the labels correspond
  have hrel := orbit_rot hnlr hcomm hT0 hlτ (D := {a | IsLab cs (l ++ r) a ∧ a ∈ NPZ P Z}) fun a ha => ha.1
  have e1 : Kc cs (l ++ r) {a | IsLab cs (l ++ r) a ∧ a ∈ NPZ P Z} = Kc cs (l ++ r) (NPZ P Z) := Kc_labels cs fun a ha => ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  have e2 : Kc cs (r ++ l) (mvs cs l '' {a | IsLab cs (l ++ r) a ∧ a ∈ NPZ P Z}) = Kc cs (r ++ l) (NPZ P' Z') := Kc_labels cs fun y hy => by
    constructor
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      by_cases h1 : ∃ i ∈ l, x = -simpleRoot i
      · exact Or.inr (Or.inr ((hZx x hx).2 (Or.inr h1)))
      by_cases h2 : ∃ i ∈ l, x = simpleRoot i
      · obtain ⟨i, hi, rfl⟩ := h2
        refine Or.inl ⟨i, ?_⟩
        have := mvs_neg_on cs hnl hcomm hi
        rw [mvs_form cs l hnl hcomm hld _ hx (fun j hj => absurd ⟨j, hj⟩ (sr_not_neg i)), Finset.sum_eq_single_of_mem i (List.mem_toFinset.2 hi)]
        · have : crd M (simpleRoot i) i = 2 := cC_self i
          rw [this, two_smul]; abel
        · intro j hj hji
          have : crd M (simpleRoot i) j = 0 := hcomm j (List.mem_toFinset.1 hj) i hi hji
          rw [this, zero_smul]
      have h2' : ∀ i ∈ l, x ≠ simpleRoot i := fun i hi he => h2 ⟨i, hi, he⟩
      rcases h with ⟨i, rfl⟩ | h | h
      · exact Or.inl ⟨i, mvs_neg_off cs fun hi => h1 ⟨i, hi, rfl⟩⟩
      · exact Or.inr (Or.inl ((hPx x hx).2 ⟨h, h2'⟩))
      · exact Or.inr (Or.inr ((hZx x hx).2 (Or.inl ⟨h, h2'⟩)))
    · intro h
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rcases h with ⟨i, he⟩ | h | h
      · by_cases hi : i ∈ l
        · have : x = simpleRoot i := mvs_inj cs l hld _ _ hx (posAt_lab (posAt_simple cs (hld i hi))) (by
            rw [he, mvs_form cs l hnl hcomm hld _ (posAt_lab (posAt_simple cs (hld i hi))) (fun j hj => absurd ⟨j, hj⟩ (sr_not_neg i)),
              Finset.sum_eq_single_of_mem i (List.mem_toFinset.2 hi)]
            · have : crd M (simpleRoot i) i = 2 := cC_self i
              rw [this, two_smul]; abel
            · intro j hj hji
              have : crd M (simpleRoot i) j = 0 := hcomm j (List.mem_toFinset.1 hj) i hi hji
              rw [this, zero_smul])
          rw [this]; exact Or.inr (Or.inl ((hIdef i).1 ((hlI i).1 hi)).2)
        · have hil : IsLab cs (l ++ r) (-simpleRoot i) := by
            rcases hy with h | ⟨j, hj, h⟩
            · exact absurd ⟨i, he⟩ (not_neg_of_pos h.1)
            · rw [he] at h; rw [nsr_inj h]; exact Or.inr ⟨j, by simpa [or_comm] using hj, rfl⟩
          have : x = -simpleRoot i := mvs_inj cs l hld _ _ hx hil (by rw [he, mvs_neg_off cs hi])
          exact Or.inl ⟨i, this⟩
      · exact Or.inr (Or.inl ((hPx x hx).1 h).1)
      · rcases (hZx x hx).1 h with h | ⟨i, _, h⟩
        · exact Or.inr (Or.inr h.1)
        · exact Or.inl ⟨i, h⟩
  rw [e1, e2] at hrel
  haveI : Nonempty (AtomOf (CPFVtx B)) := ⟨⟨∅⟩⟩
  have h1 := hrel.symm.down hIH.1
  rw [Kc_congr cs heu hm, Tm_congr cs hm]
  refine ⟨h1.1, ?_⟩
  rw [h1.2, ← hIH.2]
  have h3 : ∀ i, i ∈ c ↔ i ∈ r ++ l := fun i => by rw [hm]; simp [or_comm]
  have h4 : Ec M c = Ec M (r ++ l) := by ext x; rw [mem_Ec, mem_Ec]; simp only [h3]
  have h5 : Al cs c τ w = Al cs (r ++ l) τ w := LinearMap.ext fun x => by change pj cs c _ = pj cs (r ++ l) _; rw [pj_congr cs h3]
  rw [h4, h5]

end MSL

namespace MSL

open MSTHM2
open F1 F16 F74 L84F
open scoped Classical
set_option linter.unusedSectionVars false
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### One full turn of the word -/

/-- Two commuting moves. -/
theorem mv_comm (cs : CoxeterSystem M W) {s t : B} {c : List B} (hst : s ≠ t) (h : cC M s t = 0) (hs : s ∈ c) (ht : t ∈ c) {a : B →₀ ℝ} (ha : IsLab cs c a) :
    mv cs t (mv cs s a) = mv cs s (mv cs t a) := by
  have hts : cC M t s = 0 := by rw [cC_comm]; exact h
  have h1 : Comm M [s, t] := by
    intro i hi j hj hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact h
    · exact hts
    · exact absurd rfl hij
  have h2 : Comm M [t, s] := fun i hi j hj hij => h1 i (by simp at hi ⊢; tauto) j (by simp at hj ⊢; tauto) hij
  change mvs cs [s, t] a = mvs cs [t, s] a
  by_cases hneg : ∃ i, i ∉ [s, t] ∧ a = -simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := hneg
    rw [mvs_neg_off cs hi, mvs_neg_off cs fun hh => hi (by simp at hh ⊢; tauto)]
  · have hP : ∀ i, a = -simpleRoot i → i ∈ [s, t] := fun i hi => by by_contra hh; exact hneg ⟨i, hh, hi⟩
    rw [mvs_form cs [s, t] (by simp [hst]) h1 (by simp [hs, ht]) a ha hP,
      mvs_form cs [t, s] (by simp [Ne.symm hst]) h2 (by simp [hs, ht]) a ha fun i hi => by have := hP i hi; simp at this ⊢; tauto]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp; tauto

/-- A letter that commutes with the letters before it can be moved first. -/
theorem mvs_front (cs : CoxeterSystem M W) {s : B} {r d : List B} : ∀ (l : List B), s ∉ l → (∀ i ∈ l, cC M s i = 0) → s ∈ d → (∀ i ∈ l, i ∈ d) →
    ∀ a, IsLab cs d a → mvs cs (l ++ s :: r) a = mvs cs (s :: (l ++ r)) a
  | [], _, _, _, _, _, _ => rfl
  | t :: l, hs, hc, hsd, hld, a, ha => by
    rw [List.mem_cons, not_or] at hs
    change mvs cs (l ++ s :: r) (mv cs t a) = mvs cs (l ++ r) (mv cs t (mv cs s a))
    rw [mvs_front cs l hs.2 (fun i hi => hc i (List.mem_cons_of_mem _ hi)) hsd (fun i hi => hld i (List.mem_cons_of_mem _ hi)) _ (mv_lab cs (hld t List.mem_cons_self) ha),
      mv_comm cs hs.1 (hc t List.mem_cons_self) hsd (hld t List.mem_cons_self) ha]
    rfl

theorem eu_front {s : B} {r : List B} (a : B →₀ ℝ) (j : B) : ∀ (l : List B), s ∉ l → (∀ i ∈ l, cC M s i = 0) →
    eu M (l ++ s :: r) a j = eu M (s :: (l ++ r)) a j
  | [], _, _ => rfl
  | t :: l, hs, hc => by
    rw [List.mem_cons, not_or] at hs
    have ih := eu_front (r := r) a j l hs.2 fun i hi => hc i (List.mem_cons_of_mem _ hi)
    have h0 := hc t List.mem_cons_self
    have h1 : cC M t s = 0 := by rw [cC_comm]; exact h0
    have hm : j ∈ l ++ s :: r ↔ j = s ∨ j ∈ l ++ r := by simp; tauto
    change (if j = t then a t else eu M (l ++ s :: r) a j + (if j ∈ l ++ s :: r then cC M t j * a t else 0)) =
      (if j = s then a s else (if j = t then a t else eu M (l ++ r) a j + (if j ∈ l ++ r then cC M t j * a t else 0)) + (if j ∈ t :: (l ++ r) then cC M s j * a s else 0))
    rw [ih]
    change (if j = t then a t else (if j = s then a s else eu M (l ++ r) a j + (if j ∈ l ++ r then cC M s j * a s else 0)) + (if j ∈ l ++ s :: r then cC M t j * a t else 0)) = _
    simp only [hm, List.mem_cons]
    by_cases hjt : j = t
    · subst hjt; simp [Ne.symm hs.1, h0]
    · by_cases hjs : j = s
      · subst hjs; simp [hjt, h1]
      · by_cases hj : j ∈ l ++ r
        · simp only [hjt, hjs, hj, if_true, if_false, or_true]; ring
        · simp only [hjt, hjs, hj, if_false, or_false]

/-- The moves along a word depend only on its pairing. -/
theorem mvs_of_eu (cs : CoxeterSystem M W) : ∀ (c d e : List B), c.Nodup → d.Nodup → (∀ i, i ∈ c ↔ i ∈ d) → (∀ i ∈ c, i ∈ e) → (∀ a j, eu M c a j = eu M d a j) →
    ∀ a, IsLab cs e a → mvs cs c a = mvs cs d a
  | [], d, _, _, _, hm, _, _, a, _ => by
    have : d = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by simpa using (hm i).2 hi
    rw [this]
  | s :: c, d, e, hc, hd, hm, he, heu, a, ha => by
    obtain ⟨l, r, rfl⟩ := List.append_of_mem ((hm s).1 List.mem_cons_self)
    have hc' := List.nodup_cons.1 hc
    have hd1 := List.nodup_append.1 hd
    have hd2 := List.nodup_cons.1 hd1.2.1
    have hsl : s ∉ l := fun h => hd1.2.2 s h s List.mem_cons_self rfl
    have hC : ∀ i ∈ l, cC M s i = 0 := fun i hi => by
      have hne : s ≠ i := (ne_of_mem_of_not_mem hi hsl).symm
      have h1 := heu (simpleRoot i) s
      rw [eu_head, sr_apply, ite_eq_right hne] at h1
      have h2 : l ++ s :: r = (l ++ [s]) ++ r := by simp
      rw [h2, eu_append_off _ _ _ r hd2.1, eu_append_self hsl, sr_apply, ite_eq_right hne, zero_add] at h1
      have hnl := hd1.1
      rw [← List.sum_toFinset _ hnl, Finset.sum_eq_single_of_mem i (List.mem_toFinset.2 hi)] at h1
      · rw [sr_apply, ite_eq_left rfl, mul_one] at h1; exact h1.symm
      · intro k _ hk; rw [sr_apply, ite_eq_right hk, mul_zero]
    have hlr : s ∉ l ++ r := fun h => (List.mem_append.1 h).elim hsl hd2.1
    have hnlr : (l ++ r).Nodup := (List.perm_middle.nodup_iff.1 hd |> List.nodup_cons.1).2
    have hm' : ∀ i, i ∈ c ↔ i ∈ l ++ r := fun i => by
      have := hm i
      by_cases his : i = s
      · subst his; exact ⟨fun h => absurd h hc'.1, fun h => absurd h hlr⟩
      · simp only [List.mem_cons, List.mem_append, his, false_or] at this ⊢; exact this
    rw [mvs_front cs l hsl hC (he s List.mem_cons_self) (fun i hi => he i ((hm i).2 (List.mem_append_left _ hi))) a ha]
    change mvs cs c (mv cs s a) = mvs cs (l ++ r) (mv cs s a)
    refine mvs_of_eu cs c (l ++ r) e hc'.2 hnlr hm' (fun i hi => he i (List.mem_cons_of_mem _ hi)) (fun b j => ?_) _ (mv_lab cs (he s List.mem_cons_self) ha)
    obtain ⟨b', hb'⟩ : ∃ b' : B →₀ ℝ, ∀ i, b' i = if i = s then 0 else b i := ⟨Finsupp.equivFunOnFinite.symm fun i => if i = s then 0 else b i, fun i => rfl⟩
    have h0 : b' s = 0 := by rw [hb', ite_eq_left rfl]
    have h1 := heu b' j
    rw [eu_front b' j l hsl hC, eu_cons_of_zero hc'.1 h0, eu_cons_of_zero hlr h0] at h1
    have e1 : eu M c b j = eu M c b' j := eu_congr (fun i hi => by rw [hb', ite_eq_right (ne_of_mem_of_not_mem hi hc'.1)]) j
    have e2 : eu M (l ++ r) b j = eu M (l ++ r) b' j := eu_congr (fun i hi => by rw [hb', ite_eq_right (ne_of_mem_of_not_mem hi hlr)]) j
    rw [e1, e2]; exact h1

theorem mv_map (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) (s : B) (a : B →₀ ℝ) : mv cs (τ s) (tw τ a) = tw τ (mv cs s a) := by
  by_cases h : Neg a
  · obtain ⟨i, rfl⟩ := h
    by_cases his : i = s
    · subst his; rw [map_neg, tw_simple, mv_neg_self, mv_neg_self, tw_simple]
    · rw [map_neg, tw_simple, mv_neg_ne cs fun e => his (τ.injective e), mv_neg_ne cs his, map_neg, tw_simple]
  · rw [mv_not_neg cs s h, mv_not_neg cs (τ s) fun e => h ((neg_tw a).1 e), tw_gr_simple cs hτ]

theorem mvs_map (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) : ∀ (l : List B) (a : B →₀ ℝ), mvs cs (l.map τ) (tw τ a) = tw τ (mvs cs l a)
  | [], _ => rfl
  | s :: l, a => by
    change mvs cs (l.map τ) (mv cs (τ s) (tw τ a)) = tw τ (mvs cs l (mv cs s a))
    rw [mv_map cs hτ, mvs_map cs hτ l]

theorem eu_map' {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) (a : B →₀ ℝ) (j : B) : ∀ c : List B, eu M (c.map τ) (tw τ a) (τ j) = eu M c a j
  | [] => rfl
  | s :: c => by
    have h1 : cC M (τ s) (τ j) = cC M s j := by unfold cC; rw [← tw_simple, crd_tw hτ]
    change (if τ j = τ s then tw τ a (τ s) else eu M (c.map τ) (tw τ a) (τ j) + (if τ j ∈ c.map τ then cC M (τ s) (τ j) * tw τ a (τ s) else 0)) = _
    rw [eu_map' hτ a j c, tw_apply, h1]
    simp only [τ.injective.eq_iff, List.mem_map_of_injective τ.injective]; rfl

theorem turn_rel {cs : CoxeterSystem M W} {c : List B} {τ : Equiv.Perm B} {w : W} (hn : c.Nodup) (hT : Tws cs c τ w) {D : Set (B →₀ ℝ)}
    (hD : ∀ a ∈ D, IsLab cs c a) : Rel (orbitC (Kc cs c D) (Tm cs c τ w)) (orbitC (Kc cs c (mvs cs c '' D)) (Tm cs c τ w)) := by
  have hmt : ∀ a, IsLab cs c a → mvs cs c (tw τ a) = tw τ (mvs cs c a) := fun a ha => by
    have hm : ∀ i, i ∈ c ↔ i ∈ c.map τ := fun i => by
      obtain ⟨k, rfl⟩ := τ.surjective i
      rw [hT.mem, List.mem_map_of_injective τ.injective]
    rw [← mvs_map cs hT.diag]
    refine mvs_of_eu cs c (c.map τ) c hn (hn.map τ.injective) hm (fun i hi => hi) (fun b j => ?_) _ (lab_tw hT ha)
    obtain ⟨k, rfl⟩ := τ.surjective j
    obtain ⟨b', rfl⟩ : ∃ b', tw τ b' = b := ⟨tw τ.symm b, Finsupp.ext fun i => by rw [tw_apply', tw_apply', Equiv.symm_symm, τ.apply_symm_apply]⟩
    rw [eu_map' hT.diag, hT.eu]
  have h := orbit_rotg (l := c) (c := []) (by simpa using hn) (by simpa using hT) hT.mem (by simpa using hmt) (D := D) (by simpa using hD)
  simpa using h

end MSL

namespace MSL

open MSTHM2
open F1 F16 F74 L84F
open scoped Classical
set_option linter.unusedSectionVars false
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### The statement on the `c`-parking complex -/

theorem eu_elt (cs : CoxeterSystem M W) {c d : List B} (hc : IsCoxWord c) (hd : IsCoxWord d) (h : cs.wordProd c = cs.wordProd d) (a : B →₀ ℝ) (j : B) :
    eu M c a j = eu M d a j := by
  obtain ⟨r, hr⟩ := exists_vec cs fun j => -eu M c a j
  obtain ⟨r', hr'⟩ := exists_vec cs fun j => -eu M d a j
  have h1 := inv_word_ray cs c hc.1 a r (fun i hi => absurd (hc.2 i) hi) fun j _ => hr j
  have h2 := inv_word_ray cs d hd.1 a r' (fun i hi => absurd (hd.2 i) hi) fun j _ => hr' j
  have h3 : r - r' = 0 := by
    refine fixed_eq_zero cs c hc.1 _ (fun i hi => absurd (hc.2 i) hi) ?_
    rw [map_sub, h1, cs.wordProd_reverse, h, ← cs.wordProd_reverse, h2]; abel
  have h5 := hr j
  rw [sub_eq_zero.1 h3, hr' j] at h5
  linarith

/-- A diagram map that fixes the Coxeter element `c` keeps the pairing of the word. -/
theorem tws_full (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j)
    (hτc : cs.wordProd (c.map τ) = cs.wordProd c) (w : W) : Tws cs c τ w := by
  have hc' : IsCoxWord (c.map τ) := ⟨hc.1.map τ.injective, fun i => List.mem_map.2 ⟨τ.symm i, hc.2 _, τ.apply_symm_apply i⟩⟩
  exact ⟨hτ, fun i => ⟨fun _ => hc.2 _, fun _ => hc.2 _⟩, fun a j => by rw [← eu_elt cs hc' hc hτc, eu_map' hτ], fun i hi => absurd (hc.2 i) hi⟩

/-- From the label complex to the `c`-parking complex. -/
theorem to_cpfC (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {τ : Equiv.Perm B} {w : W} (hT : Tws cs c τ w) {D : Set (B →₀ ℝ)}
    (hD : ∀ a ∈ D, IsLab cs c a) (h1 : SHL.Shellable (orbitC (Kc cs c D) (Tm cs c τ w)))
    (h2 : (Module.finrank ℝ (fixIn (Ec M c) (Al cs c τ w)) : ℤ) = dim (orbitC (Kc cs c D) (Tm cs c τ w)) + 1) :
    SHL.Shellable (orbitC (PartC cs c D) (Th cs τ w)) ∧
      (Module.finrank ℝ (LinearMap.ker (Wt cs τ w - 1)) : ℤ) = dim (orbitC (PartC cs c D) (Th cs τ w)) + 1 := by
  have hpj : ∀ x, pj cs c x = x := fun x => pj_self cs fun j hj => absurd (hc.2 j) hj
  -- the first coordinate: the label or its ray
  have him : (Kc cs c D).image (Finset.image fun v => (⟨ray cs c v.root, v.pt⟩ : CPFVtx B)) = PartC cs c D := by
    ext F
    unfold PartC
    rw [Finset.mem_image, Finset.mem_filter, mem_cpfC, cpfSet_eq cs hc]
    constructor
    · rintro ⟨G, hG, rfl⟩
      obtain ⟨f, z, hf, hfD, _, rfl⟩ := mem_Kc.1 hG
      rw [Finset.image_image]
      refine ⟨⟨f, z, hf, Finset.image_congr fun a _ => by simp only [Function.comp, vx, hpj]⟩, fun v hv => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨a, hfD a ha, rfl⟩
    · rintro ⟨⟨f, z, hf, rfl⟩, hFD⟩
      refine ⟨f.image (vx cs c z), mem_Kc.2 ⟨f, z, hf, fun a ha => ?_, fun i hi => absurd (hc.2 i) hi, rfl⟩, ?_⟩
      · obtain ⟨b, hb, h⟩ := hFD _ (Finset.mem_image_of_mem _ ha)
        have : a = b := ray_inj cs hc.1 (hf.1 a ha) (hD b hb) h
        rw [this]; exact hb
      · rw [Finset.image_image]; exact Finset.image_congr fun a _ => by simp only [Function.comp, vx, hpj]
  have hroot : ∀ s ∈ Kc cs c D, ∀ v ∈ s, IsLab cs c v.root := fun s hs v hv => by
    obtain ⟨f, z, hf, _, _, rfl⟩ := mem_Kc.1 hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact hf.1 a ha
  have hrel := orbit_rel (Kc cs c D) (Tm cs c τ w) (Th cs τ w) (fun v => (⟨ray cs c v.root, v.pt⟩ : CPFVtx B)) {v | IsLab cs c v.root} hroot
    (fun s hs v hv => lab_tw hT (hroot s hs v hv)) (fun u hu v hv h => by
      have e1 := ray_inj cs hc.1 hu hv (congrArg CPFVtx.root h)
      have e2 : u.pt = v.pt := by have := congrArg CPFVtx.pt h; exact this
      cases u; cases v; simp only at e1 e2; rw [e1, e2]) fun s hs v hv => by
      simp only [Th, Tm, hpj, ray_tw hT]; rfl
  rw [him] at hrel
  have h3 := hrel.down h1
  refine ⟨h3.1, ?_⟩
  rw [h3.2, ← h2]
  have : LinearMap.ker (Wt cs τ w - 1) = fixIn (Ec M c) (Al cs c τ w) := by
    have e1 : Al cs c τ w = Wt cs τ w := LinearMap.ext fun x => hpj _
    have e2 : Ec M c = ⊤ := by ext x; exact ⟨fun _ => trivial, fun _ j hj => absurd (hc.2 j) hj⟩
    unfold fixIn; rw [e1, e2, top_inf_eq]
  rw [this]

theorem npz_lab (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {P Z : Finset (B →₀ ℝ)} (hP : IsIdl cs c P) (hZ : IsFil cs c Z) :
    ∀ a ∈ NPZ P Z, IsLab cs c a := by
  rintro a (⟨i, rfl⟩ | h | h)
  · exact Or.inr ⟨i, hc.2 i, rfl⟩
  · exact posAt_lab (hP.1 a h)
  · exact posAt_lab (hZ.1 a h)

/-- the first slice with an ideal and a filter. -/
theorem thm2 (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j)
    (hτc : cs.wordProd (c.map τ) = cs.wordProd c) (w : W) {P Z : Finset (B →₀ ℝ)} (hP : IsIdl cs c P) (hZ : IsFil cs c Z)
    (hPτ : ∀ z ∈ P, tw τ z ∈ P) (hZτ : ∀ z ∈ Z, tw τ z ∈ Z) :
    SHL.Shellable (orbitC (PartC cs c (NPZ P Z)) (Th cs τ w)) ∧
      (Module.finrank ℝ (LinearMap.ker (Wt cs τ w - 1)) : ℤ) = dim (orbitC (PartC cs c (NPZ P Z)) (Th cs τ w)) + 1 := by
  have hT := tws_full cs hc hτ hτc w
  obtain ⟨h1, h2⟩ := two_ends cs _ c P Z τ w rfl hc.1 hT hP hZ hPτ hZτ
  exact to_cpfC cs hc hT (npz_lab cs hc hP hZ) h1 h2

/-- The same after one full turn of the word: the first slice goes to the last occurrences of the letters. -/
theorem thm2_turn (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j)
    (hτc : cs.wordProd (c.map τ) = cs.wordProd c) (w : W) {P Z : Finset (B →₀ ℝ)} (hP : IsIdl cs c P) (hZ : IsFil cs c Z)
    (hPτ : ∀ z ∈ P, tw τ z ∈ P) (hZτ : ∀ z ∈ Z, tw τ z ∈ Z) :
    SHL.Shellable (orbitC (PartC cs c (mvs cs c '' NPZ P Z)) (Th cs τ w)) ∧
      (Module.finrank ℝ (LinearMap.ker (Wt cs τ w - 1)) : ℤ) = dim (orbitC (PartC cs c (mvs cs c '' NPZ P Z)) (Th cs τ w)) + 1 := by
  have hT := tws_full cs hc hτ hτc w
  obtain ⟨h1, h2⟩ := two_ends cs _ c P Z τ w rfl hc.1 hT hP hZ hPτ hZτ
  have h3 := (turn_rel hc.1 hT (npz_lab cs hc hP hZ)).down h1
  refine to_cpfC cs hc hT ?_ h3.1 (by rw [h3.2]; exact h2)
  rintro _ ⟨a, ha, rfl⟩
  exact mvs_lab cs c (fun i hi => hi) a (npz_lab cs hc hP hZ a ha)

theorem thm2_whole (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j)
    (hτc : cs.wordProd (c.map τ) = cs.wordProd c) (w : W) :
    SHL.Shellable (orbitC (cpfC cs c) (Th cs τ w)) ∧
      (Module.finrank ℝ (LinearMap.ker (Wt cs τ w - 1)) : ℤ) = dim (orbitC (cpfC cs c) (Th cs τ w)) + 1 := by
  have hfin : {a : B →₀ ℝ | PosAt cs c a}.Finite := (lab_finite cs c).subset fun a ha => posAt_lab ha
  have hT := tws_full cs hc hτ hτc w
  have h := thm2 cs hc hτ hτc w (P := hfin.toFinset) (Z := ∅) ⟨fun x hx => hfin.mem_toFinset.1 hx, fun _ _ y hy _ _ => hfin.mem_toFinset.2 hy⟩
    ⟨by simp, by simp⟩ (fun z hz => hfin.mem_toFinset.2 (posAt_tw hT (hfin.mem_toFinset.1 hz))) (by simp)
  have : PartC cs c (NPZ hfin.toFinset ∅) = cpfC cs c := by
    unfold PartC
    refine Finset.filter_true_of_mem fun F hF v hv => ?_
    rw [mem_cpfC, cpfSet_eq cs hc] at hF
    obtain ⟨f, z, hf, rfl⟩ := hF
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨a, ?_, rfl⟩
    rcases hf.1 a ha with h | ⟨i, _, rfl⟩
    · exact Or.inr (Or.inl (hfin.mem_toFinset.2 h))
    · exact Or.inl ⟨i, rfl⟩
  rwa [this] at h

/-! ### The initial segments of the sorting word are ideals -/

theorem seg_ideal (cs : CoxeterSystem M W) {c : List B} {P : Finset (B →₀ ℝ)} (h : Seg cs c P) : c.Nodup → IsIdl cs c P := by
  induction h with
  | nil c => intro _; exact ⟨by simp, by simp⟩
  | swap l r s t P hst _ ih =>
    intro hn
    have hp : (l ++ t :: s :: r).Perm (l ++ s :: t :: r) := List.Perm.append_left l (List.Perm.swap s t r)
    have h1 := ih (hp.nodup_iff.2 hn)
    have hee : eu M (l ++ s :: t :: r) = eu M (l ++ t :: s :: r) := funext fun a => funext fun j => eu_swap hst r a l j
    refine ⟨fun x hx => (posAt_mem fun i => hp.mem_iff).1 (h1.1 x hx), fun x hx y hy hxy hb => h1.2 x hx y ((posAt_mem fun i => hp.mem_iff).2 hy) hxy ?_⟩
    unfold Bef at hb ⊢; rwa [← hee]
  | step s c P _ hs ih =>
    intro hn
    have hn2 : (c ++ [s]).Nodup := List.nodup_append_comm.1 (by simpa using hn)
    have h1 := (idl_rev hn2).1 (ih hn2)
    have e : (c ++ [s]).reverse = s :: c.reverse := by simp
    rw [e] at h1
    have h2 := fil_fwd cs (by simpa using hn) h1
    rw [Finset.erase_eq_of_notMem hs] at h2
    exact (idl_rev hn).2 (by rw [List.reverse_cons]; exact h2)

/-- The positive roots outside an ideal form a filter. -/
theorem compl_ideal (cs : CoxeterSystem M W) {c : List B} {P Z : Finset (B →₀ ℝ)} (hP : IsIdl cs c P) (hZ : ∀ x, x ∈ Z ↔ PosAt cs c x ∧ x ∉ P) : IsFil cs c Z :=
  ⟨fun x hx => ((hZ x).1 hx).1, fun x hx y hy hxy hb => (hZ y).2 ⟨hy, fun h => ((hZ x).1 hx).2 (hP.2 y h x ((hZ x).1 hx).1 (Ne.symm hxy) hb)⟩⟩

end MSL

/-- **Theorem 2 of the reply, for every Coxeter word, every diagram map that fixes the Coxeter element, and reducible systems.** -/
theorem MSTHM2.unitProof_MSTHM2 : MSTHM2.UNIT_MSTHM2 := by
  intro B W _ M _ _ cs c hc
  refine ⟨fun τ hτ hτc w => ⟨fun P Z hP hZ hPτ hZτ => ⟨MSL.thm2 cs hc hτ hτc w hP hZ hPτ hZτ, MSL.thm2_turn cs hc hτ hτc w hP hZ hPτ hZτ⟩, MSL.thm2_whole cs hc hτ hτc w⟩,
    fun P hP => MSL.seg_ideal cs hP hc.1, fun P Z hP hZ => MSL.compl_ideal cs hP hZ⟩
