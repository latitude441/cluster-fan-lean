/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DnKit

open scoped BigOperators

/-- Close a goal about `Fin` values by `omega` after reducing `(⟨a, h⟩ : Fin n).val` to `a`. -/
macro "vomega" : tactic => `(tactic| ((try simp only [Fin.val_mk] at *) <;> omega))

/-! ## 1. Signed permutations -/

/-- A signed permutation of `Fin n`: `w e_i = (-1)^(sgn i) e_(perm i)`. -/
@[ext]
structure SPerm (n : ℕ) where
  /-- the underlying permutation `π` -/
  perm : Equiv.Perm (Fin n)
  /-- `sgn i = true` iff `w e_i = - e_(π i)` -/
  sgn : Fin n → Bool

namespace SPerm

variable {n : ℕ}

instance : DecidableEq (SPerm n) := fun a b =>
  decidable_of_iff (a.perm = b.perm ∧ a.sgn = b.sgn)
    ⟨fun h => SPerm.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `SPerm n` is in bijection with pairs (permutation, sign vector). -/
def equivProd : SPerm n ≃ Equiv.Perm (Fin n) × (Fin n → Bool) where
  toFun w := (w.perm, w.sgn)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (SPerm n) := Fintype.ofEquiv _ equivProd.symm

instance : Mul (SPerm n) := ⟨fun a b => ⟨b.perm.trans a.perm, fun i => xor (b.sgn i) (a.sgn (b.perm i))⟩⟩
instance : One (SPerm n) := ⟨⟨1, fun _ => false⟩⟩
instance : Inv (SPerm n) := ⟨fun a => ⟨a.perm.symm, fun i => a.sgn (a.perm.symm i)⟩⟩

@[simp] lemma mul_perm (a b : SPerm n) : (a * b).perm = b.perm.trans a.perm := rfl
@[simp] lemma mul_sgn (a b : SPerm n) (i : Fin n) : (a * b).sgn i = xor (b.sgn i) (a.sgn (b.perm i)) := rfl
@[simp] lemma one_perm : (1 : SPerm n).perm = 1 := rfl
@[simp] lemma one_sgn (i : Fin n) : (1 : SPerm n).sgn i = false := rfl
@[simp] lemma inv_perm (a : SPerm n) : a⁻¹.perm = a.perm.symm := rfl
@[simp] lemma inv_sgn (a : SPerm n) (i : Fin n) : a⁻¹.sgn i = a.sgn (a.perm.symm i) := rfl

instance : Group (SPerm n) where
  mul_assoc a b c := by
    ext i
    · simp
    · simp
  one_mul a := by
    ext i
    · simp
    · simp
  mul_one a := by
    ext i
    · simp
    · simp
  inv_mul_cancel a := by
    ext i
    · simp
    · simp

/-- The action on vectors: `(w x)_j = (-1)^(σ(π⁻¹ j)) x_(π⁻¹ j)`, i.e. `w e_i = (-1)^(σ i) e_(π i)`. -/
def act {R : Type*} [Ring R] (w : SPerm n) (x : Fin n → R) : Fin n → R :=
  fun j => (if w.sgn (w.perm.symm j) then -1 else 1) * x (w.perm.symm j)

lemma act_mul {R : Type*} [Ring R] (a b : SPerm n) (x : Fin n → R) : act (a * b) x = act a (act b x) := by
  funext j
  simp only [act, mul_perm, mul_sgn, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  cases h1 : b.sgn (b.perm.symm (a.perm.symm j)) <;> cases h2 : a.sgn (a.perm.symm j) <;> simp

lemma act_one {R : Type*} [Ring R] (x : Fin n → R) : act (1 : SPerm n) x = x := by
  funext j
  simp [act]
  rfl

/-- The parity of the number of sign changes. -/
def parity (w : SPerm n) : ZMod 2 := ∑ i, if w.sgn i then 1 else 0

lemma ind_xor (p q : Bool) :
    (if xor p q then (1 : ZMod 2) else 0) = (if p then 1 else 0) + (if q then 1 else 0) := by
  cases p <;> cases q <;> decide

lemma parity_mul (a b : SPerm n) : parity (a * b) = parity a + parity b := by
  simp only [parity, mul_sgn, ind_xor, Finset.sum_add_distrib]
  rw [Equiv.sum_comp b.perm (fun i => if a.sgn i then (1 : ZMod 2) else 0), add_comm]

lemma parity_one : parity (1 : SPerm n) = 0 := by
  simp [parity]

/-- The parity as a homomorphism to `Multiplicative (ZMod 2)`. -/
def parityHom : SPerm n →* Multiplicative (ZMod 2) where
  toFun w := Multiplicative.ofAdd (parity w)
  map_one' := by
    show Multiplicative.ofAdd (parity (1 : SPerm n)) = 1
    rw [parity_one]; rfl
  map_mul' a b := by
    show Multiplicative.ofAdd (parity (a * b)) = Multiplicative.ofAdd (parity a) * Multiplicative.ofAdd (parity b)
    rw [parity_mul]; rfl

end SPerm

open SPerm

/-- `W(D_n)`: the signed permutations with an even number of sign changes. -/
def WD (n : ℕ) : Subgroup (SPerm n) := (parityHom (n := n)).ker

lemma mem_WD {n : ℕ} (w : SPerm n) : w ∈ WD n ↔ parity w = 0 := by
  simp only [WD, MonoidHom.mem_ker]
  exact ofAdd_eq_one

instance {n : ℕ} : DecidablePred (· ∈ WD n) := fun w => decidable_of_iff _ (mem_WD w).symm

/-! ## 2. Simple reflections -/

/-- The transposition `e_a ↔ e_b` (the reflection in `e_a - e_b` when `a ≠ b`). -/
def tr {n : ℕ} (a b : Fin n) : SPerm n := ⟨Equiv.swap a b, fun _ => false⟩

/-- `e_a ↦ -e_b`, `e_b ↦ -e_a` (the reflection in `e_a + e_b` when `a ≠ b`). -/
def fk {n : ℕ} (a b : Fin n) : SPerm n := ⟨Equiv.swap a b, fun k => decide (k = a) || decide (k = b)⟩

/-- The simple reflection of node `i` (0-based): `e_i - e_(i+1)` for a chain node `i + 1 < n`, `e_(n-2) + e_(n-1)` for the
fork node `i = n - 1`. -/
def s {n : ℕ} (i : Fin n) : SPerm n :=
  if h : i.val + 1 < n then tr i ⟨i.val + 1, h⟩
  else fk ⟨n - 2, by have := i.isLt; omega⟩ ⟨n - 1, by have := i.isLt; omega⟩

/-- The simple reflection `s_i` with the text's 1-based node name `i ∈ [1, n]` (`1` outside that range). -/
def sN (n i : ℕ) : SPerm n := if h : 1 ≤ i ∧ i ≤ n then s ⟨i - 1, by omega⟩ else 1

lemma tr_mem_WD {n : ℕ} (a b : Fin n) : tr a b ∈ WD n := by
  rw [mem_WD]; simp [parity, tr]

lemma fk_mem_WD {n : ℕ} (a b : Fin n) (hab : a ≠ b) : fk a b ∈ WD n := by
  rw [mem_WD]
  show (∑ k : Fin n, if (decide (k = a) || decide (k = b)) = true then (1 : ZMod 2) else 0) = 0
  have h : ∀ k : Fin n, (if (decide (k = a) || decide (k = b)) = true then (1 : ZMod 2) else 0) =
      (if k = a then 1 else 0) + (if k = b then 1 else 0) := by
    intro k
    by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  decide

lemma s_mem_WD {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : s i ∈ WD n := by
  unfold s
  split_ifs with h
  · exact tr_mem_WD _ _
  · exact fk_mem_WD _ _ (Fin.ne_of_val_ne (by show n - 2 ≠ n - 1; omega))

section generic

variable {n : ℕ}

lemma tt1 (a b : Fin n) : (tr a b * tr a b) ^ 1 = 1 := by
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, Equiv.swap_apply_def]
  · simp [tr]

lemma ff1 (a b : Fin n) : (fk a b * fk a b) ^ 1 = 1 := by
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [fk, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [fk, Equiv.swap_apply_def]

lemma tt3 (a b b' c : Fin n) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) (h3 : a.val ≠ c.val) :
    (tr a b * tr b' c) ^ 3 = 1 := by
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hbc : b ≠ c := Fin.ne_of_val_ne h2
  have hac : a ≠ c := Fin.ne_of_val_ne h3
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, pow_succ, Equiv.swap_apply_def]
  · simp [tr, pow_succ]

lemma tt3r (a b b' c : Fin n) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) (h3 : a.val ≠ c.val) :
    (tr b' c * tr a b) ^ 3 = 1 := by
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hbc : b ≠ c := Fin.ne_of_val_ne h2
  have hac : a ≠ c := Fin.ne_of_val_ne h3
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, pow_succ, Equiv.swap_apply_def]
  · simp [tr, pow_succ]

lemma tf3 (a b b' c : Fin n) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) (h3 : a.val ≠ c.val) :
    (tr a b * fk b' c) ^ 3 = 1 := by
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hbc : b ≠ c := Fin.ne_of_val_ne h2
  have hac : a ≠ c := Fin.ne_of_val_ne h3
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

lemma ft3 (a b b' c : Fin n) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) (h2 : b.val ≠ c.val) (h3 : a.val ≠ c.val) :
    (fk b' c * tr a b) ^ 3 = 1 := by
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hbc : b ≠ c := Fin.ne_of_val_ne h2
  have hac : a ≠ c := Fin.ne_of_val_ne h3
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

/-- Disjoint supports, `x, y ∈ {tr, fk}`: the four distinctness facts between `{a, b}` and `{c, d}`. -/
lemma tt2 (a b c d : Fin n) (h1 : a.val ≠ c.val) (h2 : a.val ≠ d.val) (h3 : b.val ≠ c.val) (h4 : b.val ≠ d.val) :
    (tr a b * tr c d) ^ 2 = 1 := by
  have hac : a ≠ c := Fin.ne_of_val_ne h1
  have had : a ≠ d := Fin.ne_of_val_ne h2
  have hbc : b ≠ c := Fin.ne_of_val_ne h3
  have hbd : b ≠ d := Fin.ne_of_val_ne h4
  have := hac.symm; have := had.symm; have := hbc.symm; have := hbd.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, pow_succ, Equiv.swap_apply_def]
  · simp [tr, pow_succ]

lemma tf2 (a b c d : Fin n) (h1 : a.val ≠ c.val) (h2 : a.val ≠ d.val) (h3 : b.val ≠ c.val) (h4 : b.val ≠ d.val) :
    (tr a b * fk c d) ^ 2 = 1 := by
  have hac : a ≠ c := Fin.ne_of_val_ne h1
  have had : a ≠ d := Fin.ne_of_val_ne h2
  have hbc : b ≠ c := Fin.ne_of_val_ne h3
  have hbd : b ≠ d := Fin.ne_of_val_ne h4
  have := hac.symm; have := had.symm; have := hbc.symm; have := hbd.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

lemma ft2 (a b c d : Fin n) (h1 : a.val ≠ c.val) (h2 : a.val ≠ d.val) (h3 : b.val ≠ c.val) (h4 : b.val ≠ d.val) :
    (fk c d * tr a b) ^ 2 = 1 := by
  have hac : a ≠ c := Fin.ne_of_val_ne h1
  have had : a ≠ d := Fin.ne_of_val_ne h2
  have hbc : b ≠ c := Fin.ne_of_val_ne h3
  have hbd : b ≠ d := Fin.ne_of_val_ne h4
  have := hac.symm; have := had.symm; have := hbc.symm; have := hbd.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;> by_cases hkd : k = d <;>
      simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

/-- Same support: `t(a,b) f(a,b) = f(a,b) t(a,b)` is the double sign flip, an involution. -/
lemma tf2s (a b a' b' : Fin n) (ha : a.val = a'.val) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) :
    (tr a b * fk a' b') ^ 2 = 1 := by
  obtain rfl : a = a' := Fin.ext ha
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hba := hab.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

lemma ft2s (a b a' b' : Fin n) (ha : a.val = a'.val) (hb : b.val = b'.val) (h1 : a.val ≠ b.val) :
    (fk a' b' * tr a b) ^ 2 = 1 := by
  obtain rfl : a = a' := Fin.ext ha
  obtain rfl : b = b' := Fin.ext hb
  have hab : a ≠ b := Fin.ne_of_val_ne h1
  have hba := hab.symm
  ext k
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]
  · by_cases hka : k = a <;> by_cases hkb : k = b <;> simp_all [tr, fk, pow_succ, Equiv.swap_apply_def]

end generic

/-- Adjacency in the D_n diagram on the 0-based nodes: the chain `0 - 1 - ... - (n-2)` and the fork edge `{n-3, n-1}`. -/
def adj (n : ℕ) (i j : Fin n) : Prop :=
  ((i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ i.val + 1 < n ∧ j.val + 1 < n) ∨
  (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)

instance (n : ℕ) : DecidableRel (adj n) := fun i j => by unfold adj; infer_instance

lemma adj_comm {n : ℕ} (i j : Fin n) : adj n i j ↔ adj n j i := by
  unfold adj; constructor <;> intro h <;> omega

/-- The Coxeter matrix of `D_n` on the 0-based nodes: `1` on the diagonal, `3` on an edge, `2` otherwise. -/
def dM (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if i = j then 1 else if adj n i j then 3 else 2

/-- The Coxeter matrix of `D_n` (our own; Mathlib's `CoxeterMatrix.D` at this pin is a different matrix). -/
def coxD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := dM n
  isSymm := Matrix.IsSymm.ext fun i j => by
    simp only [dM, Matrix.of_apply]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp only [adj_comm j i]
  diagonal i := by simp [dM]
  off_diagonal i j h := by
    simp only [dM, Matrix.of_apply, if_neg h]
    split_ifs <;> decide

/-- The Coxeter relations of `D_n` hold for the simple reflections: `(s_i s_j)^(m_ij) = 1` for all nodes `i, j`. -/
theorem s_rel {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) : (s i * s j) ^ (dM n i j) = 1 := by
  have hi := i.isLt; have hj := j.isLt
  simp only [dM, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    unfold s
    split_ifs
    · exact tt1 _ _
    · exact ff1 _ _
  rw [if_neg hij]
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases ha : adj n i j
  · rw [if_pos ha]
    unfold adj at ha
    unfold s
    split_ifs with h1 h2 h2
    · rcases Nat.lt_or_gt_of_ne hij' with hlt | hlt
      · exact tt3 _ _ _ _ (by vomega) (by vomega) (by vomega) (by vomega)
      · exact tt3r _ _ _ _ (by vomega) (by vomega) (by vomega) (by vomega)
    · exact tf3 _ _ _ _ (by vomega) (by vomega) (by vomega) (by vomega)
    · exact ft3 _ _ _ _ (by vomega) (by vomega) (by vomega) (by vomega)
    · omega
  · rw [if_neg ha]
    unfold adj at ha
    unfold s
    split_ifs with h1 h2 h2
    · exact tt2 _ _ _ _ (by vomega) (by vomega) (by vomega) (by vomega)
    · by_cases he : i.val + 2 = n
      · exact tf2s _ _ _ _ (by vomega) (by vomega) (by vomega)
      · exact tf2 _ _ _ _ (by vomega) (by vomega) (by vomega) (by vomega)
    · by_cases he : j.val + 2 = n
      · exact ft2s _ _ _ _ (by vomega) (by vomega) (by vomega)
      · exact ft2 _ _ _ _ (by vomega) (by vomega) (by vomega) (by vomega)
    · omega

/-- The simple reflections, as elements of `W(D_n)`. -/
def sD {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : WD n := ⟨s i, s_mem_WD hn i⟩

/-- Mathlib's liftability: the simple reflections satisfy the relations of `coxD n` in `W(D_n)`. -/
theorem sD_liftable {n : ℕ} (hn : 2 ≤ n) : (coxD n).IsLiftable (sD hn) := fun i j => by
  have h : (s i * s j) ^ ((coxD n).M i j) = 1 := s_rel hn i j
  apply Subtype.ext
  simpa [sD] using h

/-- The homomorphism from the abstract Coxeter group of type `D_n` onto the generated subgroup of `W(D_n)`, sending the
generator of node `i` to `s i`. -/
def coxLift {n : ℕ} (hn : 2 ≤ n) : (coxD n).Group →* WD n :=
  (coxD n).toCoxeterSystem.lift ⟨sD hn, sD_liftable hn⟩

lemma coxLift_simple {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    coxLift hn ((coxD n).toCoxeterSystem.simple i) = sD hn i :=
  (coxD n).toCoxeterSystem.lift_apply_simple (sD_liftable hn) i

/-! ## 5. Length: the inversion count, word length, right weak order -/

section length

variable {n : ℕ}

/-- `e_k` as an integer vector. -/
def eZ (k : Fin n) : Fin n → ℤ := Pi.single k 1

/-- The positive roots of `D_n`: `e_i - e_j` and `e_i + e_j`, `i < j` (0-based coordinates). -/
def posRootsZ (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).biUnion
    (fun p => {eZ p.1 - eZ p.2, eZ p.1 + eZ p.2})

/-- A nonzero integer vector is negative when its first nonzero coordinate is negative (the order in which `e_i - e_j`,
`e_i + e_j`, `i < j`, are the positive roots). -/
def IsNegZ (v : Fin n → ℤ) : Prop := ∃ k, v k < 0 ∧ ∀ l, l < k → v l = 0

instance (v : Fin n → ℤ) : Decidable (IsNegZ v) := by unfold IsNegZ; infer_instance

/-- the number of positive roots `β` with `w β` negative
(Humphreys 1.7: `ℓ(w) = n(w)`). -/
def invD (w : SPerm n) : ℕ := ((posRootsZ n).filter (fun β => IsNegZ (act w β))).card

/-- The same count by the pair formula (`w e_i = ε_i e_(π i)`): pairs `i < j` with `w (e_i - e_j) < 0`, plus pairs with
`w (e_i + e_j) < 0`. -/
def invPairs (w : SPerm n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧
      ((w.perm p.1 < w.perm p.2 ∧ w.sgn p.1 = true) ∨ (w.perm p.2 < w.perm p.1 ∧ w.sgn p.2 = false)))).card +
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧
      ((w.perm p.1 < w.perm p.2 ∧ w.sgn p.1 = true) ∨ (w.perm p.2 < w.perm p.1 ∧ w.sgn p.2 = true)))).card

/-- The product of a word in the simple reflections (nodes 0-based). -/
def wordProd (l : List (Fin n)) : SPerm n := (l.map s).prod

/-- Word length: the least length of a word in the simple reflections with product `w` (`0` if none). -/
noncomputable def wordLen (w : SPerm n) : ℕ := sInf {k | ∃ l : List (Fin n), l.length = k ∧ wordProd l = w}

/-- The length statement at one `n`: every `w ∈ W(D_n)` is the product of a word of length `invD w` in the simple
reflections, and every word with product `w` has length at least `invD w`. -/
def LENGTH_EQ_AT (n : ℕ) : Prop :=
  ∀ w : SPerm n, w ∈ WD n →
    (∃ l : List (Fin n), l.length = invD w ∧ wordProd l = w) ∧
      ∀ l : List (Fin n), wordProd l = w → invD w ≤ l.length

/-- The length statement for every `n ≥ 2` (Humphreys 1.7, Björner-Brenti 8.2.1); -/
def LENGTH_EQ : Prop := ∀ n : ℕ, 2 ≤ n → LENGTH_EQ_AT n

theorem wordLen_eq_invD (H : LENGTH_EQ) (hn : 2 ≤ n) (w : SPerm n) (hw : w ∈ WD n) : wordLen w = invD w := by
  obtain ⟨⟨l, hl, hp⟩, hmin⟩ := H n hn w hw
  apply le_antisymm
  · exact Nat.sInf_le ⟨l, hl, hp⟩
  · have hne : ({k | ∃ l : List (Fin n), l.length = k ∧ wordProd l = w} : Set ℕ).Nonempty := ⟨_, l, hl, hp⟩
    obtain ⟨l', hl', hp'⟩ := Nat.sInf_mem hne
    rw [wordLen, ← hl']
    exact hmin l' hp'

lemma wordProd_append_single (l : List (Fin n)) (i : Fin n) : wordProd (l ++ [i]) = wordProd l * s i := by
  simp [wordProd]

lemma s_mul_self (hn : 2 ≤ n) (i : Fin n) : s i * s i = 1 := by
  have h := s_rel hn i i
  simp only [dM, Matrix.of_apply, eq_self_iff_true, ↓reduceIte, pow_one] at h
  exact h

/-- the length statement at `n` follows from (a) `invD (w s_i) = invD w ± 1`, (b) every `w ≠ 1` of `W(D_n)` has a
right descent, (c) `invD 1 = 0`. -/
theorem length_of_local (hn : 2 ≤ n)
    (ha : ∀ (w : SPerm n) (i : Fin n), invD (w * s i) + 1 = invD w ∨ invD w + 1 = invD (w * s i))
    (hb : ∀ w : SPerm n, w ∈ WD n → w ≠ 1 → ∃ i, invD (w * s i) < invD w)
    (hc : invD (1 : SPerm n) = 0) : LENGTH_EQ_AT n := by
  have upper : ∀ l : List (Fin n), invD (wordProd l) ≤ l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp [wordProd, hc]
    | append_singleton l i ih =>
      rw [wordProd_append_single, List.length_append, List.length_singleton]
      rcases ha (wordProd l) i with h | h <;> omega
  have exist : ∀ k : ℕ, ∀ w : SPerm n, w ∈ WD n → invD w = k →
      ∃ l : List (Fin n), l.length = invD w ∧ wordProd l = w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hw hk
      by_cases h1 : w = 1
      · subst h1
        exact ⟨[], by simp [hc], by simp [wordProd]⟩
      · obtain ⟨i, hi⟩ := hb w hw h1
        have hlt : invD (w * s i) + 1 = invD w := by rcases ha w i with h | h <;> omega
        have hws : w * s i ∈ WD n := (WD n).mul_mem hw (s_mem_WD hn i)
        obtain ⟨l, hl, hp⟩ := ih (invD (w * s i)) (by omega) (w * s i) hws rfl
        refine ⟨l ++ [i], ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, hl]
          omega
        · rw [wordProd_append_single, hp, mul_assoc, s_mul_self hn, mul_one]
  intro w hw
  refine ⟨exist _ w hw rfl, fun l hl => ?_⟩
  rw [← hl]
  exact upper l

section lengthproof

open SPerm

lemma act_add (w : SPerm n) (x y : Fin n → ℤ) : act w (x + y) = act w x + act w y := by
  funext j; simp only [act, Pi.add_apply]; ring

lemma act_sub (w : SPerm n) (x y : Fin n → ℤ) : act w (x - y) = act w x - act w y := by
  funext j; simp only [act, Pi.sub_apply]; ring

lemma act_neg (w : SPerm n) (x : Fin n → ℤ) : act w (-x) = -act w x := by
  funext j; simp only [act, Pi.neg_apply]; ring

lemma act_zero (w : SPerm n) : act w (0 : Fin n → ℤ) = 0 := by
  funext j; simp [act]

lemma eZ_apply (k j : Fin n) : eZ k j = if j = k then 1 else 0 := by
  simp [eZ, Pi.single_apply]

lemma act_tr_eZ (a b k : Fin n) : act (tr a b) (eZ k) = eZ (Equiv.swap a b k) := by
  funext j
  by_cases hab : a = b
  · subst hab
    by_cases hja : j = a <;> by_cases hka : k = a <;> simp_all [act, tr, eZ_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all
  · have hba := Ne.symm hab
    by_cases hja : j = a <;> by_cases hjb : j = b <;> by_cases hka : k = a <;> by_cases hkb : k = b <;>
      simp_all [act, tr, eZ_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all

lemma act_fk_eZ (a b k : Fin n) :
    act (fk a b) (eZ k) = if k = a ∨ k = b then -eZ (Equiv.swap a b k) else eZ k := by
  funext j
  by_cases hab : a = b
  · subst hab
    by_cases hja : j = a <;> by_cases hka : k = a <;> simp_all [act, fk, eZ_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all
  · have hba := Ne.symm hab
    by_cases hja : j = a <;> by_cases hjb : j = b <;> by_cases hka : k = a <;> by_cases hkb : k = b <;>
      simp_all [act, fk, eZ_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all

lemma not_neg_of_first_pos (v : Fin n → ℤ) (k : Fin n) (hk : 0 < v k) (hlt : ∀ l, l < k → v l = 0) :
    ¬ IsNegZ v := by
  rintro ⟨m, hm, hm'⟩
  rcases lt_trichotomy m k with h | h | h
  · rw [hlt m h] at hm; omega
  · subst h; omega
  · rw [hm' k h] at hk; omega

/-- For a nonzero vector exactly one of `v`, `-v` is negative. -/
lemma neg_iff (v : Fin n → ℤ) (hv : v ≠ 0) : IsNegZ (-v) ↔ ¬ IsNegZ v := by
  have hS : (Finset.univ.filter (fun k => v k ≠ 0)).Nonempty := by
    by_contra h
    apply hv
    funext k
    by_contra hk
    exact h ⟨k, by simpa using hk⟩
  obtain ⟨k, hkS, hkmin⟩ : ∃ k ∈ Finset.univ.filter (fun k => v k ≠ 0),
      ∀ l ∈ Finset.univ.filter (fun k => v k ≠ 0), k ≤ l :=
    ⟨_, Finset.min'_mem _ hS, fun l hl => Finset.min'_le _ l hl⟩
  have hk : v k ≠ 0 := by simpa using hkS
  have hlt : ∀ l, l < k → v l = 0 := by
    intro l hl
    by_contra h
    exact absurd (hkmin l (by simp [h])) (not_le.mpr hl)
  rcases lt_or_gt_of_ne hk with h | h
  · constructor
    · intro h1
      exact absurd h1 (not_neg_of_first_pos (-v) k (by simp only [Pi.neg_apply]; omega)
        (fun l hl => by simp [hlt l hl]))
    · intro h2
      exact absurd ⟨k, h, hlt⟩ h2
  · constructor
    · intro _
      exact not_neg_of_first_pos v k h hlt
    · intro _
      exact ⟨k, by simp only [Pi.neg_apply]; omega, fun l hl => by simp [hlt l hl]⟩

lemma mem_posRootsZ (v : Fin n → ℤ) :
    v ∈ posRootsZ n ↔ ∃ p q : Fin n, p < q ∧ (v = eZ p - eZ q ∨ v = eZ p + eZ q) := by
  unfold posRootsZ
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]

lemma posRoot_not_neg (v : Fin n → ℤ) (hv : v ∈ posRootsZ n) : ¬ IsNegZ v := by
  obtain ⟨p, q, hpq, h | h⟩ := (mem_posRootsZ v).1 hv <;> subst h <;>
    exact not_neg_of_first_pos _ p (by simp [eZ_apply, hpq.ne])
      (fun l hl => by simp [eZ_apply, hl.ne, (hl.trans hpq).ne])

lemma posRoot_ne_zero (v : Fin n → ℤ) (hv : v ∈ posRootsZ n) : v ≠ 0 := by
  obtain ⟨p, q, hpq, h | h⟩ := (mem_posRootsZ v).1 hv <;> subst h <;> intro h0 <;>
    have := congrFun h0 p <;> simp [eZ_apply, hpq.ne] at this

/-- (c): `invD 1 = 0`. -/
theorem invD_one : invD (1 : SPerm n) = 0 := by
  unfold invD
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro β hβ
  rw [act_one]
  exact posRoot_not_neg β hβ

/-- The simple root of node `i` (0-based) as an integer vector. -/
def rootZ (i : Fin n) : Fin n → ℤ :=
  if h : i.val + 1 < n then eZ i - eZ ⟨i.val + 1, h⟩
  else eZ ⟨n - 2, by have := i.isLt; omega⟩ + eZ ⟨n - 1, by have := i.isLt; omega⟩

lemma swap_lt (a b p q : Fin n) (hab : b.val = a.val + 1) (hpq : p < q) (hne : ¬ (p = a ∧ q = b)) :
    Equiv.swap a b p < Equiv.swap a b q := by
  rw [Fin.lt_iff_val_lt_val] at hpq ⊢
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

lemma rootZ_mem (hn : 2 ≤ n) (i : Fin n) : rootZ i ∈ posRootsZ n := by
  rw [mem_posRootsZ]
  unfold rootZ
  split_ifs with h
  · exact ⟨i, ⟨i.val + 1, h⟩, by rw [Fin.lt_iff_val_lt_val]; simp, Or.inl rfl⟩
  · exact ⟨⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, by rw [Fin.lt_iff_val_lt_val]; simp; omega, Or.inr rfl⟩

lemma act_s_rootZ (hn : 2 ≤ n) (i : Fin n) : act (s i) (rootZ i) = -rootZ i := by
  unfold s rootZ
  split_ifs with h
  · rw [act_sub, act_tr_eZ, act_tr_eZ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    abel
  · rw [act_add, act_fk_eZ, act_fk_eZ, if_pos (Or.inl rfl), if_pos (Or.inr rfl), Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    abel

lemma tr_mem (a b : Fin n) (hab : b.val = a.val + 1) (β : Fin n → ℤ) (hβ : β ∈ posRootsZ n)
    (hne : β ≠ eZ a - eZ b) : act (tr a b) β ∈ posRootsZ n := by
  obtain ⟨p, q, hpq, hpm⟩ := (mem_posRootsZ β).1 hβ
  rw [mem_posRootsZ]
  by_cases hc : p = a ∧ q = b
  · obtain ⟨hpa, hqb⟩ := hc
    rw [hpa, hqb] at hpm
    rw [hpa, hqb] at hpq
    rcases hpm with rfl | rfl
    · exact absurd rfl hne
    · refine ⟨a, b, hpq, Or.inr ?_⟩
      rw [act_add, act_tr_eZ, act_tr_eZ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      abel
  · refine ⟨Equiv.swap a b p, Equiv.swap a b q, swap_lt a b p q hab hpq hc, ?_⟩
    rcases hpm with rfl | rfl
    · left; rw [act_sub, act_tr_eZ, act_tr_eZ]
    · right; rw [act_add, act_tr_eZ, act_tr_eZ]

lemma fk_mem (a b : Fin n) (ha : a.val + 2 = n) (hb : b.val + 1 = n) (β : Fin n → ℤ) (hβ : β ∈ posRootsZ n)
    (hne : β ≠ eZ a + eZ b) : act (fk a b) β ∈ posRootsZ n := by
  obtain ⟨p, q, hpq, hpm⟩ := (mem_posRootsZ β).1 hβ
  rw [mem_posRootsZ]
  have hpq' : p.val < q.val := hpq
  have hq := q.isLt
  by_cases hqa : q = a
  · rw [hqa] at hpm
    have hqa' : q.val = a.val := by rw [hqa]
    have hpa : ¬ (p = a ∨ p = b) := by simp only [Fin.ext_iff]; omega
    refine ⟨p, b, Fin.lt_def.2 (by omega), ?_⟩
    rcases hpm with rfl | rfl
    · right; rw [act_sub, act_fk_eZ, act_fk_eZ, if_neg hpa, if_pos (Or.inl rfl), Equiv.swap_apply_left]; abel
    · left; rw [act_add, act_fk_eZ, act_fk_eZ, if_neg hpa, if_pos (Or.inl rfl), Equiv.swap_apply_left]; abel
  by_cases hqb : q = b
  · rw [hqb] at hpm
    have hqb' : q.val = b.val := by rw [hqb]
    by_cases hpa : p = a
    · rw [hpa] at hpm
      rcases hpm with rfl | rfl
      · refine ⟨a, b, Fin.lt_def.2 (by omega), Or.inl ?_⟩
        rw [act_sub, act_fk_eZ, act_fk_eZ, if_pos (Or.inl rfl), if_pos (Or.inr rfl), Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        abel
      · exact absurd rfl hne
    · have hpa' : p.val ≠ a.val := fun h => hpa (Fin.ext h)
      have hpab : ¬ (p = a ∨ p = b) := by simp only [Fin.ext_iff]; omega
      refine ⟨p, a, Fin.lt_def.2 (by omega), ?_⟩
      rcases hpm with rfl | rfl
      · right; rw [act_sub, act_fk_eZ, act_fk_eZ, if_neg hpab, if_pos (Or.inr rfl), Equiv.swap_apply_right]; abel
      · left; rw [act_add, act_fk_eZ, act_fk_eZ, if_neg hpab, if_pos (Or.inr rfl), Equiv.swap_apply_right]; abel
  · have hqab : ¬ (q = a ∨ q = b) := by tauto
    have hqa' : q.val ≠ a.val := fun h => hqa (Fin.ext h)
    have hqb' : q.val ≠ b.val := fun h => hqb (Fin.ext h)
    have hpab : ¬ (p = a ∨ p = b) := by simp only [Fin.ext_iff]; omega
    refine ⟨p, q, hpq, ?_⟩
    rcases hpm with rfl | rfl
    · left; rw [act_sub, act_fk_eZ, act_fk_eZ, if_neg hpab, if_neg hqab]
    · right; rw [act_add, act_fk_eZ, act_fk_eZ, if_neg hpab, if_neg hqab]

lemma act_s_mem (hn : 2 ≤ n) (i : Fin n) (β : Fin n → ℤ) (hβ : β ∈ posRootsZ n) (hne : β ≠ rootZ i) :
    act (s i) β ∈ posRootsZ n := by
  unfold s
  unfold rootZ at hne
  split_ifs with h
  · rw [dif_pos h] at hne
    exact tr_mem _ _ rfl β hβ hne
  · rw [dif_neg h] at hne
    exact fk_mem _ _ (by simp only; omega) (by simp only; omega) β hβ hne

lemma act_s_invol (hn : 2 ≤ n) (i : Fin n) (x : Fin n → ℤ) : act (s i) (act (s i) x) = x := by
  rw [← act_mul, s_mul_self hn, act_one]

lemma rootZ_ne_zero (hn : 2 ≤ n) (i : Fin n) : rootZ i ≠ 0 := posRoot_ne_zero _ (rootZ_mem hn i)

lemma act_ne_zero (w : SPerm n) (x : Fin n → ℤ) (hx : x ≠ 0) : act w x ≠ 0 := by
  intro h
  apply hx
  have := congrArg (act w⁻¹) h
  rwa [← act_mul, inv_mul_cancel, act_one, act_zero] at this

/-- (a), with the side: `invD (w s_i) = invD w - 1` iff `w α_i` is negative, else `invD w + 1`. -/
theorem invD_mul_s_cases (hn : 2 ≤ n) (w : SPerm n) (i : Fin n) :
    (IsNegZ (act w (rootZ i)) ∧ invD (w * s i) + 1 = invD w) ∨
      (¬ IsNegZ (act w (rootZ i)) ∧ invD w + 1 = invD (w * s i)) := by
  have hα := rootZ_mem hn i
  have split : ∀ (P : (Fin n → ℤ) → Prop) [DecidablePred P],
      ((posRootsZ n).filter P).card = (((posRootsZ n).erase (rootZ i)).filter P).card + (if P (rootZ i) then 1 else 0) := by
    intro P _
    rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ hα, add_comm]
  have mid : (((posRootsZ n).erase (rootZ i)).filter (fun β => IsNegZ (act w (act (s i) β)))).card =
      (((posRootsZ n).erase (rootZ i)).filter (fun β => IsNegZ (act w β))).card := by
    refine Finset.card_bij' (fun β _ => act (s i) β) (fun β _ => act (s i) β) ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_erase] at hβ ⊢
      refine ⟨⟨?_, act_s_mem hn i β hβ.1.2 hβ.1.1⟩, hβ.2⟩
      intro heq
      have h2 := congrArg (act (s i)) heq
      rw [act_s_invol hn, act_s_rootZ hn] at h2
      have hneg : IsNegZ (-rootZ i) := (neg_iff _ (rootZ_ne_zero hn i)).2 (posRoot_not_neg _ hα)
      exact posRoot_not_neg β hβ.1.2 (h2 ▸ hneg)
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_erase] at hβ ⊢
      refine ⟨⟨?_, act_s_mem hn i β hβ.1.2 hβ.1.1⟩, by rw [act_s_invol hn]; exact hβ.2⟩
      intro heq
      have h2 := congrArg (act (s i)) heq
      rw [act_s_invol hn, act_s_rootZ hn] at h2
      have hneg : IsNegZ (-rootZ i) := (neg_iff _ (rootZ_ne_zero hn i)).2 (posRoot_not_neg _ hα)
      exact posRoot_not_neg β hβ.1.2 (h2 ▸ hneg)
    · intro β _; exact act_s_invol hn i β
    · intro β _; exact act_s_invol hn i β
  have e1 : invD (w * s i) = (((posRootsZ n).erase (rootZ i)).filter (fun β => IsNegZ (act w β))).card +
      (if IsNegZ (act w (act (s i) (rootZ i))) then 1 else 0) := by
    unfold invD
    simp only [act_mul]
    rw [split, mid]
  have e2 : invD w = (((posRootsZ n).erase (rootZ i)).filter (fun β => IsNegZ (act w β))).card +
      (if IsNegZ (act w (rootZ i)) then 1 else 0) := by
    unfold invD
    rw [split]
  have key : IsNegZ (act w (act (s i) (rootZ i))) ↔ ¬ IsNegZ (act w (rootZ i)) := by
    rw [act_s_rootZ hn, act_neg]
    exact neg_iff _ (act_ne_zero w _ (rootZ_ne_zero hn i))
  by_cases h : IsNegZ (act w (rootZ i))
  · have h' : ¬ IsNegZ (act w (act (s i) (rootZ i))) := fun h2 => (key.1 h2) h
    rw [e1, e2, if_pos h, if_neg h']
    left; exact ⟨h, by omega⟩
  · have h' : IsNegZ (act w (act (s i) (rootZ i))) := key.2 h
    rw [e1, e2, if_pos h', if_neg h]
    right; exact ⟨h, by omega⟩

/-- (a): `invD (w s_i) = invD w ± 1` for every signed permutation `w` and node `i`. -/
theorem invD_mul_s (hn : 2 ≤ n) (w : SPerm n) (i : Fin n) :
    invD (w * s i) + 1 = invD w ∨ invD w + 1 = invD (w * s i) := by
  rcases invD_mul_s_cases hn w i with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- (a) and (c) give the lower bound for every `n`: every word with product `w` has length at least `invD w`. -/
theorem invD_le_length (hn : 2 ≤ n) (l : List (Fin n)) : invD (wordProd l) ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [wordProd, invD_one]
  | append_singleton l i ih =>
    rw [wordProd_append_single, List.length_append, List.length_singleton]
    rcases invD_mul_s hn (wordProd l) i with h | h <;> omega

lemma act_eZ (w : SPerm n) (k : Fin n) :
    act w (eZ k) = if w.sgn k then -eZ (w.perm k) else eZ (w.perm k) := by
  funext j
  by_cases hj : j = w.perm k
  · subst hj
    cases h : w.sgn k <;> simp [act, eZ_apply, h]
  · have hj' : w.perm.symm j ≠ k := fun h => hj (by rw [← h]; simp)
    cases h : w.sgn k <;> simp [act, eZ_apply, h, hj, hj']

/-- `π k` for a negative sign, `2n - 1 - π k` for a positive sign. -/
def key (w : SPerm n) (k : Fin n) : ℕ := if w.sgn k then (w.perm k).val else 2 * n - 1 - (w.perm k).val

lemma neg_sub_of_key (w : SPerm n) (k l : Fin n) (hkl : k ≠ l) (h : key w k ≤ key w l) :
    IsNegZ (act w (eZ k - eZ l)) := by
  have hab : w.perm k ≠ w.perm l := fun e => hkl (w.perm.injective e)
  have ha := (w.perm k).isLt
  have hb := (w.perm l).isLt
  rw [act_sub, act_eZ, act_eZ]
  unfold key at h
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hab' : (w.perm k).val < (w.perm l).val := hlt
    have hsk : w.sgn k = true := by
      cases h1 : w.sgn k <;> cases h2 : w.sgn l <;> simp only [h1, h2, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h <;> simp <;> omega
    refine ⟨w.perm k, ?_, fun m hm => ?_⟩
    · cases h2 : w.sgn l <;> simp [hsk, h2, eZ_apply, hab]
    · cases h2 : w.sgn l <;> simp [hsk, h2, eZ_apply, hm.ne, (hm.trans hlt).ne]
  · have hab' : (w.perm l).val < (w.perm k).val := hlt
    have hsl : w.sgn l = false := by
      cases h1 : w.sgn k <;> cases h2 : w.sgn l <;> simp only [h1, h2, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h <;> simp <;> omega
    refine ⟨w.perm l, ?_, fun m hm => ?_⟩
    · cases h1 : w.sgn k <;> simp [hsl, h1, eZ_apply, hab.symm]
    · cases h1 : w.sgn k <;> simp [hsl, h1, eZ_apply, hm.ne, (hm.trans hlt).ne]

lemma neg_add_of_key (w : SPerm n) (k l : Fin n) (hkl : k ≠ l) (h : key w k + key w l ≤ 2 * n - 1) :
    IsNegZ (act w (eZ k + eZ l)) := by
  have hab : w.perm k ≠ w.perm l := fun e => hkl (w.perm.injective e)
  have ha := (w.perm k).isLt
  have hb := (w.perm l).isLt
  rw [act_add, act_eZ, act_eZ]
  unfold key at h
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hab' : (w.perm k).val < (w.perm l).val := hlt
    have hsk : w.sgn k = true := by
      cases h1 : w.sgn k <;> cases h2 : w.sgn l <;> simp only [h1, h2, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h <;> simp <;> omega
    refine ⟨w.perm k, ?_, fun m hm => ?_⟩
    · cases h2 : w.sgn l <;> simp [hsk, h2, eZ_apply, hab]
    · cases h2 : w.sgn l <;> simp [hsk, h2, eZ_apply, hm.ne, (hm.trans hlt).ne]
  · have hab' : (w.perm l).val < (w.perm k).val := hlt
    have hsl : w.sgn l = true := by
      cases h1 : w.sgn k <;> cases h2 : w.sgn l <;> simp only [h1, h2, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h <;> simp <;> omega
    refine ⟨w.perm l, ?_, fun m hm => ?_⟩
    · cases h1 : w.sgn k <;> simp [hsl, h1, eZ_apply, hab.symm]
    · cases h1 : w.sgn k <;> simp [hsl, h1, eZ_apply, hm.ne, (hm.trans hlt).ne]

/-- (b): every `w ≠ 1` of `W(D_n)` has a right descent. -/
theorem descent_exists (hn : 2 ≤ n) (w : SPerm n) (hw : w ∈ WD n) (h1 : w ≠ 1) :
    ∃ i : Fin n, invD (w * s i) < invD w := by
  by_contra hall
  push_neg at hall
  have hpos : ∀ i : Fin n, ¬ IsNegZ (act w (rootZ i)) := by
    intro i hneg
    rcases invD_mul_s_cases hn w i with h | h
    · have := hall i; omega
    · exact h.1 hneg

  have hchain : ∀ (k : ℕ) (hk : k + 1 < n), key w ⟨k + 1, hk⟩ < key w ⟨k, by omega⟩ := by
    intro k hk
    by_contra hc
    push_neg at hc
    apply hpos ⟨k, by omega⟩
    unfold rootZ
    rw [dif_pos (show k + 1 < n from hk)]
    exact neg_sub_of_key w _ _ (by simp [Fin.ext_iff]) hc
  have hfork : 2 * n - 1 < key w ⟨n - 2, by omega⟩ + key w ⟨n - 1, by omega⟩ := by
    by_contra hc
    push_neg at hc
    apply hpos ⟨n - 1, by omega⟩
    unfold rootZ
    rw [dif_neg (show ¬ (n - 1 + 1 < n) by omega)]
    exact neg_add_of_key w _ _ (by simp [Fin.ext_iff]; omega) hc
  have hdec : ∀ (d k : ℕ) (hk : k + d + 1 < n), key w ⟨k + d + 1, hk⟩ < key w ⟨k, by omega⟩ := by
    intro d
    induction d with
    | zero => intro k hk; exact hchain k hk
    | succ d ih =>
      intro k hk
      have h1 := ih k (by omega)
      have h2 := hchain (k + d + 1) (by omega)
      have e : k + (d + 1) + 1 = k + d + 1 + 1 := by omega
      simp only [e] at *
      omega
  have hlt' : ∀ k l : Fin n, k < l → key w l < key w k := by
    intro k l hkl
    have := hdec (l.val - k.val - 1) k.val (by have := l.isLt; have : k.val < l.val := hkl; omega)
    have e : (⟨k.val + (l.val - k.val - 1) + 1, by have := l.isLt; have : k.val < l.val := hkl; omega⟩ : Fin n) = l := by
      ext; simp only; have : k.val < l.val := hkl; omega
    rw [e] at this
    exact this
  have hkey_lt : ∀ k, w.sgn k = true → key w k < n := by
    intro k hk; unfold key; rw [if_pos hk]; exact (w.perm k).isLt
  have hkey_ge : ∀ k, w.sgn k = false → n ≤ key w k := by
    intro k hk; unfold key; rw [if_neg (by simp [hk])]; have := (w.perm k).isLt; omega

  have hsgn_chain : ∀ k : Fin n, k.val + 2 ≤ n → w.sgn k = false := by
    intro k hk
    by_contra hs
    have hs' : w.sgn k = true := by simpa using hs
    have hk1 := hkey_lt k hs'
    have ha : key w ⟨n - 2, by omega⟩ ≤ key w k := by
      rcases Nat.lt_or_ge k.val (n - 2) with h | h
      · exact (hlt' k ⟨n - 2, by omega⟩ h).le
      · have : k = ⟨n - 2, by omega⟩ := by ext; simp only; omega
        rw [this]
    have hb : key w ⟨n - 1, by omega⟩ < key w ⟨n - 2, by omega⟩ :=
      hlt' ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (by rw [Fin.lt_def]; simp only; omega)
    omega
  have hsgn_last : w.sgn ⟨n - 1, by omega⟩ = false := by
    have hp := (mem_WD w).1 hw
    unfold parity at hp
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)] at hp
    · cases h : w.sgn ⟨n - 1, by omega⟩
      · rfl
      · rw [h] at hp; exact absurd hp (by decide)
    · intro b _ hb
      have : b.val + 2 ≤ n := by
        have := b.isLt; have : b.val ≠ n - 1 := fun e => hb (Fin.ext e); omega
      rw [hsgn_chain b this]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsgn : ∀ k : Fin n, w.sgn k = false := by
    intro k
    by_cases hk : k.val + 2 ≤ n
    · exact hsgn_chain k hk
    · have : k = ⟨n - 1, by omega⟩ := by ext; simp only; have := k.isLt; omega
      rw [this]; exact hsgn_last

  have hmono : StrictMono (w.perm : Fin n → Fin n) := by
    intro k l hkl
    have h := hlt' k l hkl
    unfold key at h
    simp only [hsgn k, hsgn l, Bool.false_eq_true, ↓reduceIte] at h
    have := (w.perm k).isLt; have := (w.perm l).isLt
    rw [Fin.lt_def]; omega
  have hid : ∀ k, w.perm k = k := by
    intro k
    have e : StrictMono.orderIsoOfSurjective (w.perm : Fin n → Fin n) hmono w.perm.surjective = OrderIso.refl _ :=
      Subsingleton.elim _ _
    have := congrArg (fun f : Fin n ≃o Fin n => f k) e
    simpa using this
  apply h1
  ext k
  · simp [hid k]
  · simp [hsgn k]

theorem length_eq : LENGTH_EQ :=
  fun n hn => length_of_local hn (invD_mul_s hn) (descent_exists hn) invD_one

/-- Word length equals the inversion count on `W(D_n)`, every `n ≥ 2`. -/
theorem wordLen_eq_invD' (hn : 2 ≤ n) (w : SPerm n) (hw : w ∈ WD n) : wordLen w = invD w :=
  wordLen_eq_invD length_eq hn w hw

end lengthproof

/-- Right weak order (Björner-Brenti 3.1.1, with `invD` as the length): `u ≤_R w` iff `ℓ(u) + ℓ(u⁻¹ w) = ℓ(w)`. -/
def weakLE (u w : SPerm n) : Prop := invD u + invD (u⁻¹ * w) = invD w

instance (u w : SPerm n) : Decidable (weakLE u w) := by unfold weakLE; infer_instance

/-- Strictly below in the right weak order. -/
def weakLT (u w : SPerm n) : Prop := weakLE u w ∧ u ≠ w

instance (u w : SPerm n) : Decidable (weakLT u w) := by unfold weakLT; infer_instance

/-- Right descents `D_R(w) = {i : ℓ(w s_i) < ℓ(w)}` (0-based nodes). -/
def rightDescents (w : SPerm n) : Finset (Fin n) := Finset.univ.filter (fun i => invD (w * s i) < invD w)

end length

/-! ## 6. Type-D frame and atom data (the text's 1.1-1.13, 1-based node names `i ∈ [1, n]`)

Every type below has decidable equality (`SPerm n`, `ℚ^n`, `Finset (ℚ^n)`); every Prop on finite data is decidable except
those that quantify over `W_L` (a `Subgroup.closure`) or use `λ_b` (defined by choice). The compatibility relation of the
cluster complex is a parameter `compat` (as in the statement layers of record), not defined here. -/

section frame

open SPerm

/-- Vectors of `ℚ^n` (coordinates `Fin n`; the text's `e_k` is `ev n k`, `k ∈ [1, n]`). -/
abbrev Vec (n : ℕ) := Fin n → ℚ

/-- `e_i` for the text's 1-based index `i` (`0` outside `[1, n]`). -/
def ev (n i : ℕ) : Vec n := fun k => if (k : ℕ) + 1 = i then 1 else 0

/-- The simple root `α_i` (1.1): `e_i - e_(i+1)` for `1 ≤ i ≤ n - 1`, `α_n = e_(n-1) + e_n`. -/
def alpha (n i : ℕ) : Vec n := if i < n then ev n i - ev n (i + 1) else ev n (n - 1) + ev n n

/-- The standard inner product. -/
def dot {n : ℕ} (x y : Vec n) : ℚ := ∑ k, x k * y k

/-- The fundamental weights of `D_n` (the basis dual to the simple coroots, here the simple roots), in coordinates:
`ω_i = e_1 + ... + e_i` (`i ≤ n - 2`), `ω_(n-1) = (e_1 + ... + e_(n-1) - e_n)/2`, `ω_n = (e_1 + ... + e_n)/2`. -/
def omega (n i : ℕ) : Vec n := fun k =>
  if i + 2 ≤ n then (if (k : ℕ) + 1 ≤ i then 1 else 0)
  else if i + 1 = n then (if (k : ℕ) + 1 = n then -1 / 2 else 1 / 2) else 1 / 2

/-- `x_i`, the `α_i`-coefficient of `x` (1.1; `(x, ω_i)`, the type being simply laced). -/
def coef {n : ℕ} (x : Vec n) (i : ℕ) : ℚ := dot x (omega n i)

/-- The node set `[1, n]`. -/
def nodes (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- The bicolouring of the `D_n` diagram (1.2): node `i ≤ n - 2` has colour `i % 2`; the fork nodes `n - 1`, `n` have
colour `(n - 1) % 2`. -/
def col (n i : ℕ) : ℕ := if i ≤ n - 2 then i % 2 else (n - 1) % 2

/-- `J`: the nodes of colour `p` (1.2). -/
def Jset (n p : ℕ) : Finset ℕ := (nodes n).filter (fun i => col n i = p)

/-- `J'`: the other colour class. -/
def Jc (n p : ℕ) : Finset ℕ := (nodes n).filter (fun i => col n i ≠ p)

/-- `ε` (1.2): `+1` for `SR` (`J` black, `p = blk`), `-1` for `S` (`J` white). -/
def eps (p blk : ℕ) : ℚ := if p = blk then 1 else -1

/-- `c_K`: the product of the `s_i`, `i ∈ K`, in increasing order (the order does not matter inside a colour class). -/
def cprod (n : ℕ) (K : Finset ℕ) : SPerm n := ((K.sort (· ≤ ·)).map (sN n)).prod

/-- `c_b`, the product of the black simple reflections (black = colour `blk`). -/
def cb (n blk : ℕ) : SPerm n := cprod n ((nodes n).filter (fun i => col n i = blk))

/-- `c_w`, the product of the white simple reflections. -/
def cw (n blk : ℕ) : SPerm n := cprod n ((nodes n).filter (fun i => col n i ≠ blk))

/-- The Coxeter element `c := c_b c_w` (1.2). -/
def cox (n blk : ℕ) : SPerm n := cb n blk * cw n blk

/-- The positive roots `e_i ∓ e_j`, `1 ≤ i < j ≤ n` (1.1). -/
def posRoots (n : ℕ) : Finset (Vec n) :=
  ((nodes n ×ˢ nodes n).filter (fun q => q.1 < q.2)).biUnion (fun q => {ev n q.1 - ev n q.2, ev n q.1 + ev n q.2})

/-- Almost positive roots: the positive roots and the `-α_i`. -/
def almostPos (n : ℕ) (x : Vec n) : Prop := x ∈ posRoots n ∨ ∃ i ∈ nodes n, x = -alpha n i

instance (n : ℕ) : DecidablePred (almostPos n) := fun x => by unfold almostPos; infer_instance

/-- `b` is an N-label `-α_j`, `j ∈ J` (1.3). -/
def isN (n p : ℕ) (b : Vec n) : Prop := ∃ j ∈ Jset n p, b = -alpha n j

instance (n p : ℕ) : DecidablePred (isN n p) := fun b => by unfold isN; infer_instance

/-- `F b := c_J' b` on B-labels (1.3); the identity on N-labels (outside its domain). -/
def Fmap (n p : ℕ) (b : Vec n) : Vec n := if isN n p b then b else act (cprod n (Jc n p)) b

/-- `a` is an F-fixed label: a positive root with `c_J' a = a` (1.4). -/
def isFfixed (n p : ℕ) (a : Vec n) : Prop := a ∈ posRoots n ∧ act (cprod n (Jc n p)) a = a

instance (n p : ℕ) : DecidablePred (isFfixed n p) := fun a => by unfold isFfixed; infer_instance

/-- `b` is the first label of a two-label atom `{b, F b}` (1.4), for a compatibility relation `compat`. -/
def isTwo (n p : ℕ) (compat : Vec n → Vec n → Prop) (b : Vec n) : Prop :=
  almostPos n b ∧ ¬ isN n p b ∧ Fmap n p b ≠ b ∧ compat b (Fmap n p b)

/-- `b` is a label of an atom (F-fixed or two-label). -/
def isAtom (n p : ℕ) (compat : Vec n → Vec n → Prop) (b : Vec n) : Prop := isFfixed n p b ∨ isTwo n p compat b

/-- The atom `e = {b, F b}` of the label `b` (a one-element set for an F-fixed label). -/
def atomOf (n p : ℕ) (b : Vec n) : Finset (Vec n) := {b, Fmap n p b}

/-- `λ_b := c_w (1 - c)^(-1) b` (1.3): `c_w y` for a `y` with `y - c y = b`, chosen by `Classical.epsilon` (`1 - c` is
invertible for a Coxeter element, so `y` is unique when it exists). -/
noncomputable def lam (n blk : ℕ) (b : Vec n) : Vec n :=
  act (cw n blk) (Classical.epsilon (fun y : Vec n => y - act (cox n blk) y = b))

/-- `M_e := (λ_b + λ_(F b))/2` (1.4). -/
noncomputable def Mvec (n p blk : ℕ) (b : Vec n) : Vec n := (1 / 2 : ℚ) • (lam n blk b + lam n blk (Fmap n p b))

/-- `P_e := (λ_b - λ_(F b))/2` (1.4). -/
noncomputable def Pvec (n p blk : ℕ) (b : Vec n) : Vec n := (1 / 2 : ℚ) • (lam n blk b - lam n blk (Fmap n p b))

/-- `x_J := Σ_{j ∈ J} x_j α_j` (1.2). -/
def partJ (n p : ℕ) (x : Vec n) : Vec n := ∑ j ∈ Jset n p, coef x j • alpha n j

/-- The standard parabolic subgroup `W_L` (1.5). -/
def WL (n : ℕ) (L : Finset ℕ) : Subgroup (SPerm n) := Subgroup.closure (sN n '' (L : Set ℕ))

/-- `z` is `W_L`-minimal: -/
def IsMinRep (n : ℕ) (L : Finset ℕ) (z : SPerm n) : Prop := ∀ x ∈ WL n L, invD z ≤ invD (x * z)

/-- `z0` is the element of least length of the coset `W_L u c_w` (1.5). -/
def IsBlockMin (n blk : ℕ) (L : Finset ℕ) (u z0 : SPerm n) : Prop :=
  (∃ x ∈ WL n L, z0 = x * u * cw n blk) ∧ ∀ x ∈ WL n L, invD z0 ≤ invD (x * u * cw n blk)

/-- `G := z0⁻¹ W_L z0` (1.5). -/
def Gsub (n : ℕ) (L : Finset ℕ) (z0 : SPerm n) : Subgroup (SPerm n) := (WL n L).map (MulAut.conj z0⁻¹).toMonoidHom

/-- The normal form of `v` (1.5): `v ∈ W_L` and `Fix(v) = Fix(W_L)` on `ℚ^n`. -/
def IsGoodV (n : ℕ) (L : Finset ℕ) (v : SPerm n) : Prop :=
  v ∈ WL n L ∧ ∀ x : Vec n, act v x = x ↔ ∀ g ∈ WL n L, act g x = x

/-- `e_L := Σ_{i ∉ L} ω_i` (1.5). -/
def eL (n : ℕ) (L : Finset ℕ) : Vec n := ∑ i ∈ nodes n \ L, omega n i

/-- `q := z0⁻¹ e_L` (1.5). -/
def qv (n : ℕ) (L : Finset ℕ) (z0 : SPerm n) : Vec n := act z0⁻¹ (eL n L)

/-- `v' := z0⁻¹ v z0` (1.5). -/
def vprime {n : ℕ} (z0 v : SPerm n) : SPerm n := z0⁻¹ * v * z0

/-- `w_y := y⁻¹ v' y` at the frame `z0 y` (1.5). -/
def wy {n : ℕ} (z0 v y : SPerm n) : SPerm n := y⁻¹ * vprime z0 v * y

/-- The right descents `D_R(z)` with 1-based node names (1.5). -/
def Dset (n : ℕ) (z : SPerm n) : Finset ℕ := (nodes n).filter (fun i => invD (z * sN n i) < invD z)

/-- Realisation (1.6): the atom of `b` is realised at the frame `z0 y` iff `w_y M_e = -M_e` and `w_y P_e = P_e`. -/
def Realised (n p blk : ℕ) (z0 v y : SPerm n) (b : Vec n) : Prop :=
  act (wy z0 v y) (Mvec n p blk b) = -Mvec n p blk b ∧ act (wy z0 v y) (Pvec n p blk b) = Pvec n p blk b

/-- Realisation of an F-fixed label (1.6, second sentence): `w_y a_J = -a_J`. -/
def RealisedF (n p : ℕ) (z0 v y : SPerm n) (a : Vec n) : Prop := act (wy z0 v y) (partJ n p a) = -partJ n p a

instance (n p : ℕ) (z0 v y : SPerm n) (a : Vec n) : Decidable (RealisedF n p z0 v y a) := by
  unfold RealisedF; infer_instance

/-- The realised atoms at the frame `z0 y`. -/
def realAtoms (n p blk : ℕ) (compat : Vec n → Vec n → Prop) (z0 v y : SPerm n) : Set (Finset (Vec n)) :=
  {A | ∃ b, isAtom n p compat b ∧ Realised n p blk z0 v y b ∧ A = atomOf n p b}

/-- The atoms of `R` form a finite simple path with end atoms `e1 ≠ e2` (1.9, 2.2) for a joining relation `joined`
(two atoms are joined when their label union is a cluster face). -/
def IsPathEnds {n : ℕ} (R : Set (Finset (Vec n))) (joined : Finset (Vec n) → Finset (Vec n) → Prop)
    (e1 e2 : Finset (Vec n)) : Prop :=
  e1 ≠ e2 ∧ ∃ l : List (Finset (Vec n)), l.Nodup ∧ (∀ A, A ∈ l ↔ A ∈ R) ∧ l.head? = some e1 ∧ l.getLast? = some e2 ∧
    ∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → (joined l[i] l[j] ↔ (i + 1 = j ∨ j + 1 = i))

/-- `u(e)` (1.9): the coordinates with `M_e = ε Σ_{j ∈ J} u_j α_j`, i.e. `u_j = ε (M_e)_j`. -/
noncomputable def ucoef (n p blk : ℕ) (b : Vec n) (j : ℕ) : ℚ := eps p blk * coef (Mvec n p blk b) j

/-- `b_j := -(α_k, α_j)` (1.9). -/
def bkj (n k j : ℕ) : ℚ := -dot (alpha n k) (alpha n j)

/-- `B_(k,T)(u) := Σ_{j ∈ T} b_j u_j - Σ_{j ∈ J \ T} b_j u_j` (1.9), for a coefficient function `u`. -/
def Bkt (n p k : ℕ) (T : Finset ℕ) (u : ℕ → ℚ) : ℚ :=
  ∑ j ∈ T, bkj n k j * u j - ∑ j ∈ Jset n p \ T, bkj n k j * u j

/-- The unbalanced condition on two end atoms (1.9): `B_(k,T)(u(e_1)) B_(k,T)(u(e_2)) > 0` for every `k ∈ D_R(z0)` and
every `T ⊆ J`. -/
def UnbalancedEnds (n p blk : ℕ) (z0 : SPerm n) (b1 b2 : Vec n) : Prop :=
  ∀ k ∈ Dset n z0, ∀ T ∈ (Jset n p).powerset,
    0 < Bkt n p k T (ucoef n p blk b1) * Bkt n p k T (ucoef n p blk b2)

end frame

end DnKit

namespace DnCox

open DnKit DnKit.SPerm
open scoped BigOperators

noncomputable def eR {n : ℕ} (k : Fin n) : Fin n → ℝ := Pi.single k 1

/-- The simple root `a_i` of node `i` in `R^n`: `e_i - e_(i+1)` for a chain node, `e_(n-2) + e_(n-1)` for the fork node. -/
noncomputable def aR {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  if h : i.val + 1 < n then eR i - eR ⟨i.val + 1, h⟩
  else eR ⟨n - 2, by have := i.isLt; omega⟩ + eR ⟨n - 1, by have := i.isLt; omega⟩

/-- The standard dot product of `R^n`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ k, x k * y k

/-- The coordinate map `Φ` from the geometric representation space to `R^n`: `α_i ↦ a_i`. -/
noncomputable def Phi {n : ℕ} : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) := Finsupp.linearCombination ℝ aR

def edgeD (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j ≤ n - 2) ∨ (j + 1 = i ∧ i ≤ n - 2) ∨ (i = n - 3 ∧ j = n - 1) ∨ (j = n - 3 ∧ i = n - 1)

open Classical in

def IsTypeD (n : ℕ) (M : CoxeterMatrix (Fin n)) : Prop :=
  ∀ i j : Fin n, M i j = if (i : ℕ) = j then 1 else if edgeD n i j then 3 else 2

end DnCox

namespace DnCox

open DnKit DnKit.SPerm

/-- The end swap `δ` of the D_n diagram on the nodes (0-based): it exchanges the two ends `n-2` and `n-1`. -/
def endSwap (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) := Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩

/-- The action of `δ` on the free real space of the nodes: `α_i ↦ α_(δ i)`. -/
noncomputable def dGeom (n : ℕ) (hn : 2 ≤ n) : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin n →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (endSwap n hn)

/-- The sign change of the last coordinate `e_(n-1)` of `R^n` (0-based), as a signed permutation. -/
def negLast (n : ℕ) : SPerm n := ⟨1, fun k => decide (k.val + 1 = n)⟩

/--  For every `n ≥ 4`: (i) the end swap `δ` preserves the D_n Coxeter matrix; (ii) on the coordinates it is the
sign change of the last coordinate: `Φ(δ v) = N Φ(v)`. -/
def DNSWAP : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n),
    (∀ i j : Fin n, dM n (endSwap n (by omega) i) (endSwap n (by omega) j) = dM n i j) ∧
    ∀ v : Fin n →₀ ℝ, Phi (dGeom n (by omega) v) = act (negLast n) (Phi v)

end DnCox
