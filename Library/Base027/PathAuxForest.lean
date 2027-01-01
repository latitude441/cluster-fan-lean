/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace PathAuxForest

open Equiv Equiv.Perm Matrix SimpleGraph Finset

section Walks

variable {V : Type*} {G : SimpleGraph V}

/-- The walk `f 0, f 1, ..., f n` through a sequence whose consecutive terms are adjacent. -/
def seqWalk (G : SimpleGraph V) : (f : ℕ → V) → (n : ℕ) → (∀ i < n, G.Adj (f i) (f (i + 1))) →
    G.Walk (f 0) (f n)
  | _, 0, _ => Walk.nil
  | f, n + 1, h => Walk.cons (h 0 (Nat.succ_pos n))
      (seqWalk G (fun i => f (i + 1)) n (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

theorem seqWalk_length (f : ℕ → V) (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1))) :
    (seqWalk G f n h).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [seqWalk, Walk.length_cons, ih]

theorem seqWalk_getVert (f : ℕ → V) (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1))) (i : ℕ)
    (hi : i ≤ n) : (seqWalk G f n h).getVert i = f i := by
  induction n generalizing f i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [seqWalk, Walk.getVert_cons_succ]
      exact ih (fun i => f (i + 1)) _ i (by omega)

theorem seqWalk_isPath (f : ℕ → V) (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1)))
    (hinj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) : (seqWalk G f n h).IsPath := by
  rw [← Walk.IsPath.getVert_injOn_iff]
  intro i hi j hj hij
  have hi' : i ≤ n := by
    have := hi
    simp only [Set.mem_ofPred_eq, seqWalk_length] at this
    exact this
  have hj' : j ≤ n := by
    have := hj
    simp only [Set.mem_ofPred_eq, seqWalk_length] at this
    exact this
  rw [seqWalk_getVert f n h i hi', seqWalk_getVert f n h j hj'] at hij
  exact hinj i hi' j hj' hij

theorem getVert_inj {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length)
    (hj : j ≤ p.length) (h : p.getVert i = p.getVert j) : i = j :=
  hp.getVert_injOn hi hj h

end Walks

section FormPerm

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem formPerm_getVert {u v : V} (p : G.Walk u v) (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    p.support.formPerm (p.getVert i) = p.getVert ((i + 1) % (p.length + 1)) := by
  have h1 : i < p.support.length := by rw [Walk.length_support]; omega
  rw [p.getVert_eq_support_getElem hi, List.formPerm_apply_getElem _ hp.support_nodup i h1,
    p.support_getElem_eq_getVert, Walk.length_support]

theorem sign_formPerm_cons (x : V) (l : List V) (hl : (x :: l).Nodup) [Fintype V] :
    Perm.sign (x :: l).formPerm = (-1) ^ l.length := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    have hxy : x ≠ y := by
      rintro rfl
      simp at hl
    rw [List.formPerm_cons_cons, Perm.sign_mul, Perm.sign_swap hxy, ih y (List.nodup_cons.mp hl).2,
      List.length_cons, pow_succ']

theorem sign_formPerm_support [Fintype V] {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    Perm.sign p.support.formPerm = (-1) ^ p.length := by
  have h := p.cons_tail_support
  have hn := hp.support_nodup
  have hl := p.length_support
  rw [← h] at hn hl ⊢
  rw [sign_formPerm_cons u _ hn]
  rw [List.length_cons] at hl
  congr 1
  omega

end FormPerm

section Orbit

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- a permutation `σ` with `σ t = s` whose every other non-fixed step `i -> σ i` runs along
an edge of the acyclic graph `G` agrees on the path `p` from `s` to `t` with the cyclic permutation
`s -> v_1 -> ... -> t -> s` of `p`: the orbit `s, σ s, σ² s, ..., t` is a path, hence `p`. -/
theorem forest_perm (hG : G.IsAcyclic) {s t : V} (p : G.Walk s t) (hp : p.IsPath) (σ : Perm V)
    (hσt : σ t = s) (hσ : ∀ i, i ≠ t → σ i = i ∨ G.Adj (σ i) i) :
    ∀ x ∈ p.support, σ x = p.support.formPerm x := by
  classical
  let f : ℕ → V := fun n => (σ ^ n) s
  have hf0 : f 0 = s := by simp [f]
  have hfs : ∀ n, f (n + 1) = σ (f n) := by intro n; simp [f, pow_succ', Perm.mul_apply]
  have hfadd : ∀ a b, f (a + b) = (σ ^ a) (f b) := by intro a b; simp [f, pow_add, Perm.mul_apply]
  have hsc : σ.SameCycle s t := by
    rw [← hσt]; exact Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl σ t)
  have hex : ∃ n, f n = t := hsc.exists_nat_pow_eq
  let k := Nat.find hex
  have hk : f k = t := Nat.find_spec hex
  have hmin : ∀ i < k, f i ≠ t := fun i hi => Nat.find_min hex hi
  have key : ∀ i j, i < j → j ≤ k → f i ≠ f j := by
    intro i j hij hjk heq
    have h1 : f j = (σ ^ i) (f (j - i)) := by rw [← hfadd]; congr 1; omega
    have h2 : f i = (σ ^ i) (f 0) := by rw [← hfadd, Nat.add_zero]
    have h3 : f (j - i) = f 0 := by
      have e := heq
      rw [h1, h2] at e
      exact ((σ ^ i).injective e).symm
    have h4 : f (k - (j - i)) = t := by
      have e1 : f (k - (j - i) + (j - i)) = (σ ^ (k - (j - i))) (f (j - i)) := hfadd _ _
      have e2 : f (k - (j - i) + 0) = (σ ^ (k - (j - i))) (f 0) := hfadd _ _
      rw [h3, ← e2, Nat.add_zero, Nat.sub_add_cancel (by omega)] at e1
      rw [← e1, hk]
    exact hmin _ (by omega) h4
  have hinj : ∀ i ≤ k, ∀ j ≤ k, f i = f j → i = j := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j h hj)
    · exact h
    · exact absurd hij.symm (key j i h hi)
  have hadj : ∀ i < k, G.Adj (f i) (f (i + 1)) := by
    intro i hi
    rcases hσ (f i) (hmin i hi) with h | h
    · exfalso
      have := hinj i (by omega) (i + 1) (by omega) (by rw [hfs, h])
      omega
    · rw [hfs]; exact h.symm
  let O : G.Walk s t := (seqWalk G f k hadj).copy hf0 hk
  have hO : O.IsPath := by
    simp only [O, Walk.isPath_copy]
    exact seqWalk_isPath f k hadj hinj
  have hOp : O = p := congrArg Subtype.val ((hG.subsingleton_path s t).elim ⟨O, hO⟩ ⟨p, hp⟩)
  have hlen : p.length = k := by rw [← hOp]; simp [O, seqWalk_length]
  have hget : ∀ i ≤ k, p.getVert i = f i := by
    intro i hi
    rw [← hOp]
    simp only [O, Walk.getVert_copy]
    exact seqWalk_getVert f k hadj i hi
  intro x hx
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [formPerm_getVert p hp hi, hlen]
  rw [hlen] at hi
  rcases Nat.lt_or_ge i k with h | h
  · rw [Nat.mod_eq_of_lt (by omega), hget i hi, hget (i + 1) h, hfs]
  · obtain rfl : i = k := le_antisymm hi h
    rw [Nat.mod_self, hget _ hi, hget 0 (Nat.zero_le _), hk, hσt, hf0]

end Orbit

section Cofactor

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : Type*} [CommRing R]

/-- the nonzero-term criterion for the Leibniz expansion of `det (A.updateRow s (Pi.single t 1))`
(row `s` replaced by `e_t`): `σ t = s`, and every other column `i` has `σ i = i` or an edge `σ i ~ i`. -/
theorem term_ne_zero (A : Matrix V V R) (hA : ∀ u v, u ≠ v → A u v ≠ 0 → G.Adj u v) {s t : V}
    (σ : Perm V) (h : ∏ i, (A.updateRow s (Pi.single t 1)) (σ i) i ≠ 0) :
    σ t = s ∧ ∀ i, i ≠ t → σ i = i ∨ G.Adj (σ i) i := by
  have hall : ∀ i, (A.updateRow s (Pi.single t 1)) (σ i) i ≠ 0 := fun i hi =>
    h (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hkey : ∀ i, σ i = s → i = t := by
    intro i hi
    have := hall i
    rw [hi, updateRow_self, Pi.single_apply] at this
    by_contra hit
    exact this (by simp [hit])
  refine ⟨?_, ?_⟩
  · have := hkey (σ.symm s) (σ.apply_symm_apply s)
    rw [← this, σ.apply_symm_apply]
  · intro i hit
    have hsi : σ i ≠ s := fun h => hit (hkey i h)
    have := hall i
    rw [updateRow_ne hsi] at this
    by_cases hii : σ i = i
    · exact Or.inl hii
    · exact Or.inr (hA _ _ hii this)

/-- a nonzero term `σ` is `c * ofSubtype τ` for a permutation `τ` of the
complement `Q = univ \ L` of the path. -/
theorem exists_eq_mul_ofSubtype (hG : G.IsAcyclic) (A : Matrix V V R)
    (hA : ∀ u v, u ≠ v → A u v ≠ 0 → G.Adj u v) {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (L : Finset V) (hL : ∀ x, x ∈ L ↔ x ∈ p.support) (σ : Perm V)
    (h : ∏ i, (A.updateRow s (Pi.single t 1)) (σ i) i ≠ 0) :
    ∃ τ : Perm ↥(Finset.univ \ L), p.support.formPerm * Perm.ofSubtype τ = σ := by
  obtain ⟨hσt, hσ⟩ := term_ne_zero A hA σ h
  have hagree := forest_perm hG p hp σ hσt hσ
  have hQ : ∀ x, x ∈ Finset.univ \ L ↔ x ∉ p.support := by
    intro x
    simp [hL]
  have hpres : ∀ x, σ x ∈ Finset.univ \ L ↔ x ∈ Finset.univ \ L := by
    intro x
    rw [hQ, hQ]
    constructor
    · intro h1 hx
      exact h1 (by rw [hagree x hx]; exact List.formPerm_apply_mem_of_mem hx)
    · intro h1 hx
      apply h1
      have hy : p.support.formPerm.symm (σ x) ∈ p.support := by
        rw [← List.formPerm_mem_iff_mem (l := p.support), Equiv.apply_symm_apply]
        exact hx
      have e : σ (p.support.formPerm.symm (σ x)) = σ x := by
        rw [hagree _ hy, Equiv.apply_symm_apply]
      rw [← σ.injective e]
      exact hy
  refine ⟨σ.subtypePerm hpres, ?_⟩
  ext x
  rw [Perm.mul_apply]
  by_cases hx : x ∈ Finset.univ \ L
  · rw [Perm.ofSubtype_apply_of_mem _ hx, Perm.subtypePerm_apply]
    exact List.formPerm_apply_of_notMem ((hQ _).mp ((hpres x).mpr hx))
  · rw [Perm.ofSubtype_apply_of_not_mem _ hx]
    exact (hagree x (by by_contra h1; exact hx ((hQ x).mpr h1))).symm

/-- sign and product split into the path part and the
`Q`-part. -/
theorem term_mul_ofSubtype (A : Matrix V V R) {s t : V} (p : G.Walk s t) (L : Finset V)
    (hL : ∀ x, x ∈ L ↔ x ∈ p.support) (τ : Perm ↥(Finset.univ \ L)) :
    ((Perm.sign (p.support.formPerm * Perm.ofSubtype τ) : ℤ) : R) *
        ∏ i, (A.updateRow s (Pi.single t 1)) ((p.support.formPerm * Perm.ofSubtype τ) i) i =
      (((Perm.sign p.support.formPerm : ℤ) : R) *
          ∏ i ∈ L, (A.updateRow s (Pi.single t 1)) (p.support.formPerm i) i) *
        (((Perm.sign τ : ℤ) : R) * ∏ x : ↥(Finset.univ \ L), A (τ x) x) := by
  have hQ : ∀ x, x ∈ Finset.univ \ L ↔ x ∉ p.support := by
    intro x
    simp [hL]
  rw [Perm.sign_mul, Perm.sign_ofSubtype, Units.val_mul, Int.cast_mul]
  rw [← Finset.prod_sdiff (Finset.subset_univ L)]
  have hL' : ∏ i ∈ L, (A.updateRow s (Pi.single t 1)) ((p.support.formPerm * Perm.ofSubtype τ) i) i =
      ∏ i ∈ L, (A.updateRow s (Pi.single t 1)) (p.support.formPerm i) i := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' : i ∉ Finset.univ \ L := by
      rw [hQ]; exact not_not.mpr ((hL i).mp hi)
    rw [Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem _ hi']
  have hQ' : ∏ i ∈ Finset.univ \ L,
        (A.updateRow s (Pi.single t 1)) ((p.support.formPerm * Perm.ofSubtype τ) i) i =
      ∏ x : ↥(Finset.univ \ L), A (τ x) x := by
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    have hτx : ((τ x : ↥(Finset.univ \ L)) : V) ∉ p.support := (hQ _).mp (τ x).2
    have hne : ((τ x : ↥(Finset.univ \ L)) : V) ≠ s := by
      intro e
      exact hτx (e ▸ p.start_mem_support)
    rw [Perm.mul_apply, Perm.ofSubtype_apply_coe, List.formPerm_apply_of_notMem hτx, updateRow_ne hne]
  rw [hL', hQ']
  ring

theorem adjugate_forest (hG : G.IsAcyclic) (A : Matrix V V R)
    (hA : ∀ u v, u ≠ v → A u v ≠ 0 → G.Adj u v) {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (L : Finset V) (hL : ∀ x, x ∈ L ↔ x ∈ p.support) :
    A.adjugate t s =
      ((Perm.sign p.support.formPerm : ℤ) : R) *
          (∏ i ∈ L, (A.updateRow s (Pi.single t 1)) (p.support.formPerm i) i) *
        (A.submatrix (fun x : ↥(Finset.univ \ L) => (x : V))
          (fun x : ↥(Finset.univ \ L) => (x : V))).det := by
  classical
  let φ : Perm ↥(Finset.univ \ L) → Perm V := fun τ => p.support.formPerm * Perm.ofSubtype τ
  have hφinj : Function.Injective φ := by
    intro τ₁ τ₂ h
    exact Perm.ofSubtype_injective (mul_left_cancel h)
  rw [adjugate_apply, det_apply']
  have hvanish : ∀ σ ∈ (Finset.univ : Finset (Perm V)), σ ∉ Finset.univ.image φ →
      ((Perm.sign σ : ℤ) : R) * ∏ i, (A.updateRow s (Pi.single t 1)) (σ i) i = 0 := by
    intro σ _ hσ
    by_contra hne
    have hprod : ∏ i, (A.updateRow s (Pi.single t 1)) (σ i) i ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    obtain ⟨τ, hτ⟩ := exists_eq_mul_ofSubtype hG A hA p hp L hL σ hprod
    exact hσ (Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, hτ⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)) hvanish]
  rw [Finset.sum_image (by intro x _ y _ h; exact hφinj h)]
  rw [det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [term_mul_ofSubtype A p L hL τ]
  rfl

omit [Fintype V] in
/-- the path part of a term is the product of the entries `A (v_{j+1}) (v_j)` along the
path `s = v_0, v_1, ..., v_d = t` (the entry `1` of the replaced row `s` at column `t` closes the cycle). -/
theorem pathFactor (A : Matrix V V R) {s t : V} (p : G.Walk s t) (hp : p.IsPath) (L : Finset V)
    (hL : ∀ x, x ∈ L ↔ x ∈ p.support) :
    ∏ i ∈ L, (A.updateRow s (Pi.single t 1)) (p.support.formPerm i) i =
      ∏ j ∈ Finset.range p.length, A (p.getVert (j + 1)) (p.getVert j) := by
  have hLim : L = (Finset.range (p.length + 1)).image p.getVert := by
    ext x
    rw [hL, Walk.mem_support_iff_exists_getVert, Finset.mem_image]
    constructor
    · rintro ⟨n, hn, hnl⟩
      exact ⟨n, Finset.mem_range.mpr (by omega), hn⟩
    · rintro ⟨n, hn, hnx⟩
      exact ⟨n, hnx, by have := Finset.mem_range.mp hn; omega⟩
  rw [hLim, Finset.prod_image (by
    intro a ha b hb hab
    exact getVert_inj hp (by have := Finset.mem_range.mp ha; omega)
      (by have := Finset.mem_range.mp hb; omega) hab)]
  rw [Finset.prod_range_succ]
  have hlast : (A.updateRow s (Pi.single t 1)) (p.support.formPerm (p.getVert p.length))
      (p.getVert p.length) = 1 := by
    rw [formPerm_getVert p hp le_rfl, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length,
      updateRow_self, Pi.single_eq_same]
  rw [hlast, mul_one]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hj' : j < p.length := Finset.mem_range.mp hj
  rw [formPerm_getVert p hp hj'.le, Nat.mod_eq_of_lt (by omega)]
  have hne : p.getVert (j + 1) ≠ s := by
    intro e
    have := getVert_inj hp (i := j + 1) (j := 0) (by omega) (Nat.zero_le _)
      (e.trans p.getVert_zero.symm)
    omega
  rw [updateRow_ne hne]

end Cofactor

end PathAuxForest

end F27
