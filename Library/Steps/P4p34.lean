/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg5f

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4P34

open Classical

/-- The integer matrix of the signed permutation `v`: column `j` is `ε_j e_{σ j}`. -/
def matV {n : ℕ} (v : LCDNE.SPerm n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if v.σ j = i then v.ε j else 0

/-- `D(w)`: the determinant of `1 - w` on `Mov(w²)`: the characteristic polynomial of `w` with its factors `x - 1` and `x + 1`
removed, at `x = 1`. -/
noncomputable def DdetW {n : ℕ} (v : LCDNE.SPerm n) : ℤ :=
  Polynomial.eval 1 ((matV v).charpoly /ₘ
    ((Polynomial.X - Polynomial.C 1) ^ (matV v).charpoly.rootMultiplicity 1 *
      (Polynomial.X - Polynomial.C (-1)) ^ (matV v).charpoly.rootMultiplicity (-1)))

/-- The rank of a set of vectors: the dimension of its span. -/
noncomputable def rk {n : ℕ} (C : Set (LCDNE.Vec n)) : ℕ := Module.finrank ℝ (Submodule.span ℝ C)

/-- `Z(w)` has a component of type `D_j` with `j ≥ 4`. -/
def HasD {n : ℕ} (v : LCDNE.SPerm n) : Prop :=
  ∃ C : Set (LCDNE.Vec n), LCDNE.IsCompS (LCDNE.Zr v) C ∧ 4 ≤ rk C ∧ C.ncard = 2 * rk C * (rk C - 1)

/-- `Σ_i v₂(r_i + 1)` over the components of `Z(w)` of type `A_{r_i}`. -/
noncomputable def Asum {n : ℕ} (v : LCDNE.SPerm n) : ℕ :=
  ∑ᶠ (C : Set (LCDNE.Vec n)) (_ : LCDNE.IsCompS (LCDNE.Zr v) C ∧ C.ncard = rk C * (rk C + 1)), padicValNat 2 (rk C + 1)

/-- **Proposition 3.4 (c)**, its first two sentences. -/
def FORM : Prop :=
  ∀ (n : ℕ) (v : LCDNE.SPerm n), 4 ≤ n → LCDNE.InD v →
    (HasD v → 2 * (LCDNE.qneg v : ℤ) = 2 * (padicValInt 2 (DdetW v) : ℤ) - (Asum v : ℤ)) ∧
    (¬ HasD v → (LCDNE.OddComps v).ncard = 0)

/-- **Proposition 3.4 (d)**, the one-bit rule: `b(w) = 1` exactly when `κ(w) = η(w)`. -/
def ONEBIT : Prop :=
  ∀ (n : ℕ) (v : LCDNE.SPerm n), 4 ≤ n → LCDNE.InD v → HasD v →
    ((LCDNE.OddComps v).ncard = 1 ↔ (padicValInt 2 (DdetW v) : ℤ) % 2 = ((Asum v / 2 : ℕ) : ℤ) % 2)

/-- Proposition 3.4 (c) (its first two sentences) and (d) (the one-bit rule). -/
def UNIT_P4P34 : Prop := FORM ∧ ONEBIT

end P4P34

namespace HXP4P34Aux

open Finset Polynomial LCDNE HXDNEAux
open scoped BigOperators

variable {n : ℕ}

-- In the determinant expansion, choosing one off-diagonal entry forces the entire cycle.
private theorem charpoly_cycle {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : Equiv.Perm ι) (a : ι → ℤ) (hc : p.IsCycleOn Set.univ) :
    Matrix.charpoly (fun i j => if p j = i then a j else 0 : Matrix ι ι ℤ) =
      X ^ Fintype.card ι - C (∏ j, a j) := by
  classical
  let M : Matrix ι ι ℤ := fun i j => if p j = i then a j else 0
  change M.charpoly = _
  have horb (i j : ι) : p.SameCycle i j := hc.2 (Set.mem_univ i) (Set.mem_univ j)
  by_cases hp : p = 1
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have : Subsingleton ι := ⟨fun j k => (horb j k).eq_of_left (by
      change p j = j
      simp [hp])⟩
    have hu : (univ : Finset ι) = {i} := by ext j; simp [Subsingleton.elim j i]
    have hcard : Fintype.card ι = 1 := by rw [← card_univ, hu, card_singleton]
    rw [Matrix.charpoly, Matrix.det_eq_elem_of_subsingleton _ i,
      Matrix.charmatrix_apply_eq, hcard, hu]
    simp [M, hp]
  · have hmove (i : ι) : p i ≠ i := by
      intro hi
      apply hp
      ext j
      have h := (horb i j).eq_of_left hi
      simpa [← h] using hi
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hcycle : p.IsCycle := ⟨i, hmove i, fun {j} _ => horb i j⟩
    have hsupp : p.support = univ := by ext i; simp [Equiv.Perm.mem_support, hmove]
    have hsign : (((Equiv.Perm.sign p : ℤ) : ℤ[X])) = -(-1) ^ Fintype.card ι := by
      rw [hcycle.sign, hsupp, card_univ]
      simp
    have hdiag (j : ι) : M.charmatrix j j = X := by
      rw [Matrix.charmatrix_apply_eq]
      change X - C (if p j = j then a j else 0) = X
      simp [hmove]
    have hnext (j : ι) : M.charmatrix (p j) j = -C (a j) := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (hmove j)]
      simp [M]
    have hother (q : Equiv.Perm ι) (hq₁ : q ≠ 1) (hqp : q ≠ p) :
        ∃ j, q j ≠ j ∧ q j ≠ p j := by
      by_contra! h
      have hstep (j : ι) (hj : q j = p j) : q (p j) = p (p j) := by
        apply h (p j)
        intro he
        exact hmove j (q.injective (hj.trans he.symm)).symm
      obtain ⟨j, hj⟩ := not_forall.mp (mt Equiv.ext hq₁)
      have hj' : q j = p j := h j (by simpa using hj)
      apply hqp
      ext k
      obtain ⟨m, rfl⟩ := (horb j k).exists_nat_pow_eq
      induction m with
      | zero => simpa using hj'
      | succ m ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using hstep _ ih
    rw [Matrix.charpoly, Matrix.det_apply']
    rw [← Finset.sum_subset (s₁ := ({1, p} : Finset (Equiv.Perm ι)))
      (Finset.subset_univ _) (fun q _ hq => ?_)]
    · rw [Finset.sum_insert (by simpa using Ne.symm hp), Finset.sum_singleton]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
        Equiv.Perm.one_apply, hdiag, hnext, Finset.prod_const, card_univ]
      rw [hsign, Finset.prod_neg, card_univ, ← map_prod C]
      have hsq : (-1 : ℤ[X]) ^ Fintype.card ι * (-1) ^ Fintype.card ι = 1 := by
        rw [← mul_pow]
        simp
      calc
        _ = X ^ Fintype.card ι - ((-1 : ℤ[X]) ^ Fintype.card ι *
              (-1) ^ Fintype.card ι) * C (∏ j, a j) := by ring
        _ = _ := by rw [hsq, one_mul]
    · have hne : q ≠ 1 ∧ q ≠ p := by simpa using hq
      obtain ⟨j, hj, hj'⟩ := hother q hne.1 hne.2
      have hz : M.charmatrix (q j) j = 0 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ hj]
        simp [M, Ne.symm hj']
      have hprod : ∏ i, M.charmatrix (q i) i = 0 :=
        Finset.prod_eq_zero (f := fun i => M.charmatrix (q i) i) (mem_univ j) hz
      rw [hprod, mul_zero]

private theorem cycleOn_mem (v : SPerm n) {O : Finset (Fin n)} (hO : O ∈ cycles v) :
    v.σ.IsCycleOn O := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hO
  exact cycleOn_orbit v i

private theorem charpoly_cycles (v : SPerm n) :
    (P4P34.matV v).charpoly =
      ∏ O ∈ cycles v, (X ^ O.card - C (∏ j ∈ O, v.ε j)) := by
  classical
  let e := Fintype.equivFin (↥(cycles v))
  let b (i : Fin n) := e ⟨orbit v i, orbit_mem_cycles v i⟩
  have hb (O : ↥(cycles v)) (i : Fin n) : b i = e O ↔ i ∈ O.val := by
    change e _ = e _ ↔ _
    rw [e.injective.eq_iff, Subtype.ext_iff]
    exact ⟨fun h => h ▸ mem_orbit_self v i, orbit_eq_cycle v O.property⟩
  have hpres (i : Fin n) : b (v.σ i) = b i := by
    apply (hb ⟨orbit v i, orbit_mem_cycles v i⟩ _).mpr
    exact (mem_orbit ..).mpr ((Equiv.Perm.SameCycle.refl v.σ i).apply_right)
  have htri : (P4P34.matV v).BlockTriangular b := by
    intro i j h
    have hne : v.σ j ≠ i := fun he => h.ne ((hpres j).symm.trans (congrArg b he))
    simp [P4P34.matV, hne]
  have himage : univ.image b = univ := by
    apply eq_univ_of_forall
    intro k
    let O := e.symm k
    have hpos := card_cycle_pos v O.property
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    exact mem_image.mpr ⟨i, mem_univ _, ((hb O i).mpr hi).trans (e.apply_symm_apply k)⟩
  rw [htri.charpoly, himage, ← e.prod_comp (fun k => ((P4P34.matV v).toSquareBlock b k).charpoly),
    ← Finset.prod_coe_sort (s := cycles v) (f := fun O => X ^ O.card - C (∏ j ∈ O, v.ε j))]
  apply Finset.prod_congr rfl
  intro O _
  let f := Equiv.subtypeEquivRight (hb O)
  let hcyc := cycleOn_mem v O.property
  let p : Equiv.Perm (↥O.val) := v.σ.subtypePerm (fun _ => hcyc.apply_mem_iff)
  have : Nonempty (↥O.val) := by
    obtain ⟨i, hi⟩ := card_pos.mp (card_cycle_pos v O.property)
    exact ⟨⟨i, hi⟩⟩
  have hblock :
      Matrix.reindex f f ((P4P34.matV v).toSquareBlock b (e O)) =
        (fun i j => if p j = i then v.ε j else 0 : Matrix (↥O.val) (↥O.val) ℤ) := by
    ext i j
    change (if v.σ (j : Fin n) = (i : Fin n) then v.ε j else 0) =
      (if p j = i then v.ε j else 0)
    simp only [show p j = i ↔ v.σ (j : Fin n) = (i : Fin n) from Subtype.ext_iff]
  rw [← Matrix.charpoly_reindex f, hblock, charpoly_cycle p _ hcyc.subtypePerm,
    Fintype.card_coe, Finset.prod_coe_sort]

private def positiveEvenWeight (k : ℕ) (s : ℤ) : ℕ :=
  if Even k ∧ s = 1 then padicValNat 2 (k / 2) else 0

private def negativeEvenWeight (k : ℕ) (s : ℤ) : ℕ :=
  if Even k ∧ s = -1 then 1 else 0

private theorem geom_odd_neg_one {k : ℕ} (hk : Odd k) :
    ∑ i ∈ range k, (-1 : ℤ) ^ i = 1 := by
  have h := geom_sum_mul (-1 : ℤ) k
  rw [hk.neg_one_pow] at h
  linarith

private theorem cycle_factor (k : ℕ) (hk : 0 < k) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ a b : ℕ, ∃ Q : ℤ[X],
      X ^ k - C s = (X - C 1) ^ a * (X - C (-1)) ^ b * Q ∧
      Q.eval 1 ≠ 0 ∧ Q.eval (-1) ≠ 0 ∧
      padicValInt 2 (Q.eval 1) = negativeEvenWeight k s + positiveEvenWeight k s := by
  rcases hs with rfl | rfl
  · by_cases he : Even k
    · let Q : ℤ[X] := ∑ i ∈ range (k / 2), (X ^ 2) ^ i
      have hk' : k = 2 * (k / 2) := by
        obtain ⟨m, hm⟩ := he
        omega
      have h₁ : Q.eval 1 = ((k / 2 : ℕ) : ℤ) := by simp [Q, eval_finsetSum]
      have h₂ : Q.eval (-1) = ((k / 2 : ℕ) : ℤ) := by norm_num [Q, eval_finsetSum]
      refine ⟨1, 1, Q, ?_, by rw [h₁]; exact_mod_cast (show k / 2 ≠ 0 by omega),
        by rw [h₂]; exact_mod_cast (show k / 2 ≠ 0 by omega), ?_⟩
      · have h := geom_sum_mul (X ^ 2 : ℤ[X]) (k / 2)
        change Q * (X ^ 2 - 1) = _ at h
        rw [← pow_mul, ← hk'] at h
        calc
          X ^ k - C (1 : ℤ) = Q * (X ^ 2 - 1) := by simpa using h.symm
          _ = (X - C 1) ^ 1 * (X - C (-1)) ^ 1 * Q := by simp; ring
      · rw [h₁, padicValInt.of_nat]
        simp [negativeEvenWeight, positiveEvenWeight, he]
    · have ho : Odd k := Nat.not_even_iff_odd.mp he
      let Q : ℤ[X] := ∑ i ∈ range k, X ^ i
      have h₁ : Q.eval 1 = (k : ℤ) := by simp [Q, eval_finsetSum]
      have h₂ : Q.eval (-1) = 1 := by
        dsimp only [Q]
        rw [eval_geom_sum, geom_odd_neg_one ho]
      refine ⟨1, 0, Q, ?_, by rw [h₁]; exact_mod_cast hk.ne', by simp [h₂], ?_⟩
      · simpa [Q, mul_comm] using (geom_sum_mul (X : ℤ[X]) k).symm
      · have hd : ¬2 ∣ k := fun h => he (even_iff_two_dvd.mpr h)
        simp [h₁, negativeEvenWeight, positiveEvenWeight, he, padicValNat.eq_zero_of_not_dvd hd]
  · by_cases he : Even k
    · refine ⟨0, 0, X ^ k - C (-1), by simp, ?_, ?_, ?_⟩
      · norm_num
      · simp [he.neg_one_pow]
      · simp [negativeEvenWeight, positiveEvenWeight, he]
        exact padicValInt.self (by decide : 1 < 2)
    · have ho : Odd k := Nat.not_even_iff_odd.mp he
      let Q : ℤ[X] := ∑ i ∈ range k, (-X) ^ i
      have h₁ : Q.eval 1 = 1 := by
        dsimp only [Q]
        rw [eval_finsetSum]
        simp only [eval_pow, eval_neg, eval_X]
        exact geom_odd_neg_one ho
      have h₂ : Q.eval (-1) = (k : ℤ) := by simp [Q, eval_finsetSum]
      refine ⟨0, 1, Q, ?_, by simp [h₁], by rw [h₂]; exact_mod_cast hk.ne', ?_⟩
      · have h := geom_sum_mul_neg (-X : ℤ[X]) k
        rw [ho.neg_pow] at h
        simp only [pow_zero, one_mul, pow_one, map_neg, map_one]
        calc
          X ^ k - -1 = 1 - -(X ^ k) := by ring
          _ = Q * (1 - -X) := h.symm
          _ = (X - -1) * Q := by ring
      · simp [h₁, negativeEvenWeight, positiveEvenWeight, he]

private theorem prod_cycle_factor (v : SPerm n) (S : Finset (Finset (Fin n))) (hS : S ⊆ cycles v) :
    ∃ a b : ℕ, ∃ Q : ℤ[X],
      (∏ O ∈ S, (X ^ O.card - C (∏ j ∈ O, v.ε j))) =
        (X - C 1) ^ a * (X - C (-1)) ^ b * Q ∧
      Q.eval 1 ≠ 0 ∧ Q.eval (-1) ≠ 0 ∧
      padicValInt 2 (Q.eval 1) =
        ∑ O ∈ S, (negativeEvenWeight O.card (∏ j ∈ O, v.ε j) +
          positiveEvenWeight O.card (∏ j ∈ O, v.ε j)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, 1, by simp, by simp, by simp, by simp⟩
  | @insert O S hO ih =>
    have hOc : O ∈ cycles v := hS (mem_insert_self _ _)
    obtain ⟨a, b, Q, hQ, hQ₁, hQ₂, hQv⟩ := ih (subset_insert _ _ |>.trans hS)
    have hs : (∏ j ∈ O, v.ε j) = 1 ∨ (∏ j ∈ O, v.ε j) = -1 := by
      rw [sign_prod]
      exact (Nat.even_or_odd _).elim (fun h => Or.inl h.neg_one_pow)
        (fun h => Or.inr h.neg_one_pow)
    obtain ⟨c, d, P, hP, hP₁, hP₂, hPv⟩ := cycle_factor O.card (card_cycle_pos v hOc) _ hs
    refine ⟨c + a, d + b, P * Q, ?_, ?_, ?_, ?_⟩
    · rw [prod_insert hO, hQ, hP, pow_add, pow_add]
      ring
    · rw [eval_mul]
      exact mul_ne_zero hP₁ hQ₁
    · rw [eval_mul]
      exact mul_ne_zero hP₂ hQ₂
    · rw [eval_mul, padicValInt.mul hP₁ hQ₁, hPv, hQv, sum_insert hO]

private theorem eval_without_sign_roots (v : SPerm n) (a b : ℕ) (Q : ℤ[X])
    (h : (P4P34.matV v).charpoly = (X - C 1) ^ a * (X - C (-1)) ^ b * Q)
    (h₁ : Q.eval 1 ≠ 0) (h₂ : Q.eval (-1) ≠ 0) : P4P34.DdetW v = Q.eval 1 := by
  have ha : ((X - C (1 : ℤ)) ^ a).Monic := (monic_X_sub_C _).pow _
  have hb : ((X - C (-1 : ℤ)) ^ b).Monic := (monic_X_sub_C _).pow _
  have hQ : Q ≠ 0 := fun e => h₁ (by simp [e])
  have hQ₁ : Q.rootMultiplicity 1 = 0 := rootMultiplicity_eq_zero h₁
  have hQ₂ : Q.rootMultiplicity (-1) = 0 := rootMultiplicity_eq_zero h₂
  have hcross₁ : ((X - C (-1 : ℤ)) ^ b).rootMultiplicity 1 = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot])
  have hcross₂ : ((X - C (1 : ℤ)) ^ a).rootMultiplicity (-1) = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot])
  have hz : ((X - C (1 : ℤ)) ^ a * (X - C (-1)) ^ b) ≠ 0 := (ha.mul hb).ne_zero
  have hr₁ : (P4P34.matV v).charpoly.rootMultiplicity 1 = a := by
    rw [h, rootMultiplicity_mul (mul_ne_zero hz hQ), rootMultiplicity_mul hz,
      hcross₁, hQ₁, rootMultiplicity_X_sub_C_pow]
    simp
  have hr₂ : (P4P34.matV v).charpoly.rootMultiplicity (-1) = b := by
    rw [h, rootMultiplicity_mul (mul_ne_zero hz hQ), rootMultiplicity_mul hz,
      hcross₂, hQ₂, rootMultiplicity_X_sub_C_pow]
    simp
  unfold P4P34.DdetW
  rw [hr₁, hr₂, h, mul_divByMonic_cancel_left _ (ha.mul hb)]

private noncomputable def cycleValSum (v : SPerm n) : ℕ :=
  ∑ O ∈ cycles v, positiveEvenWeight O.card (∏ j ∈ O, v.ε j)

theorem valuation_eq (v : SPerm n) :
    padicValInt 2 (P4P34.DdetW v) = qneg v + cycleValSum v := by
  classical
  obtain ⟨a, b, Q, hQ, h₁, h₂, hval⟩ := prod_cycle_factor v (cycles v) Subset.rfl
  rw [eval_without_sign_roots v a b Q ((charpoly_cycles v).trans hQ) h₁ h₂,
    hval, sum_add_distrib, cycleValSum]
  congr 1
  simp [qneg, negativeEvenWeight]

private theorem sign_one : Sign (1 : ℝ) := Or.inl rfl

private theorem sign_neg_one : Sign (-1 : ℝ) := Or.inr rfl

private theorem sign_neg {t : ℝ} (ht : Sign t) : Sign (-t) := by
  rcases ht with rfl | rfl <;> norm_num [Sign]

private theorem root_support {i j : Fin n} {a b : ℝ} (hij : i ≠ j)
    (ha : Sign a) (hb : Sign b) (k : Fin n) :
    root i j a b k ≠ 0 ↔ k = i ∨ k = j := by
  by_cases hi : k = i
  · subst k
    simp [root_apply, hij, ha.ne_zero]
  · by_cases hj : k = j
    · subst k
      simp [root_apply, hi, hb.ne_zero]
    · simp [root_apply, hi, hj]

private theorem root_params {i j k l : Fin n} {a b c d : ℝ} (hij : i < j) (hkl : k < l)
    (ha : Sign a) (hb : Sign b) (hc : Sign c) (hd : Sign d)
    (h : root i j a b = root k l c d) : i = k ∧ j = l ∧ a = c ∧ b = d := by
  have hs (x : Fin n) : x = i ∨ x = j ↔ x = k ∨ x = l := by
    rw [← root_support hij.ne ha hb, h, root_support hkl.ne hc hd]
  have eik : i = k := by
    by_contra hn
    have eil := ((hs i).mp (Or.inl rfl)).resolve_left hn
    have ekj := ((hs k).mpr (Or.inl rfl)).resolve_left (Ne.symm hn)
    exact lt_asymm hij (by simpa only [ekj, ← eil] using hkl)
  subst k
  have ejl := ((hs j).mp (Or.inr rfl)).resolve_left (Ne.symm hij.ne)
  subst l
  exact ⟨rfl, rfl, by simpa [root_apply, hij.ne] using congrFun h i,
    by simpa [root_apply, Ne.symm hij.ne] using congrFun h j⟩

private theorem root_link {i j k : Fin n} {a b c d : ℝ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ha : Sign a) (hb : Sign b) (hc : Sign c) :
    Jn (root i j a b) (root i k c d) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hz := congrFun h j
    exact hb.ne_zero (by simpa [root_apply, Ne.symm hij, hjk] using hz)
  · rw [root_dot]
    simp [root_apply, hik, Ne.symm hij, hjk, ha.ne_zero, hc.ne_zero]

private theorem closed_root_block {B : Finset (Fin n)} {S T : Set (Vec n)}
    (hB : 3 ≤ B.card) (hS : S ⊆ T) (hN : S.Nonempty)
    (hclosed : ∀ x ∈ S, ∀ y ∈ T, Jn x y → y ∈ S)
    (hT : ∀ x ∈ T, ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧
      ∃ a b, Sign a ∧ Sign b ∧ x = root i j a b)
    (hfill : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∃ a b, Sign a ∧ Sign b ∧ root i j a b ∈ T) :
    S = T := by
  classical
  obtain ⟨x, hx⟩ := hN
  obtain ⟨p, hp, q, hq, hpq, a, b, ha, hb, rfl⟩ := hT x (hS hx)
  have hfirst {j : Fin n} {c d : ℝ} (hpj : p ≠ j) (hqj : q ≠ j)
      (hc : Sign c) (hj : root p j c d ∈ T) : root p j c d ∈ S :=
    hclosed _ hx _ hj (root_link hpq hpj hqj ha hb hc)
  have hstar {j : Fin n} {c d : ℝ} (hpj : p ≠ j)
      (hc : Sign c) (hj : root p j c d ∈ T) : root p j c d ∈ S := by
    by_cases eq : q = j
    · subst j
      obtain ⟨k, hk, hnot⟩ := exists_mem_notMem_of_card_lt_card
        (s := ({p, q} : Finset (Fin n))) (t := B) (by simp [hpq]; omega)
      have hne : k ≠ p ∧ k ≠ q := by simpa using hnot
      obtain ⟨c', d', hc', hd', hz⟩ := hfill p hp k hk (Ne.symm hne.1)
      have hzs := hfirst (Ne.symm hne.1) (Ne.symm hne.2) hc' hz
      exact hclosed _ hzs _ hj (root_link (Ne.symm hne.1) hpq hne.2 hc' hd' hc)
    · exact hfirst hpj eq hc hj
  apply Set.Subset.antisymm hS
  intro y hy
  obtain ⟨i, hi, j, hj, hij, c, d, hc, hd, rfl⟩ := hT y hy
  by_cases hpi : p = i
  · subst i
    exact hstar hij hc hy
  by_cases hpj : p = j
  · subst j
    rw [root_swap] at hy ⊢
    exact hstar (Ne.symm hij) hd hy
  obtain ⟨c', d', hc', hd', hz⟩ := hfill p hp i hi hpi
  have hzs := hstar hpi hc' hz
  rw [root_swap] at hzs
  exact hclosed _ hzs _ hy (root_link (Ne.symm hpi) hij hpj hd' hc' hc)

private def dRoots (B : Finset (Fin n)) : Set (Vec n) :=
  {r | ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ ∃ a b, Sign a ∧ Sign b ∧ r = root i j a b}

private theorem dRoots_closed (v : SPerm n) :
    ∀ x ∈ dRoots (negEvenCoords v), ∀ y ∈ Zr v, Jn x y → y ∈ dRoots (negEvenCoords v) := by
  rintro _ ⟨i, hi, j, hj, hij, a, b, ha, hb, rfl⟩ y hy hxy
  obtain ⟨k, l, hkl, c, d, hc, hd, rfl⟩ := hy.1
  change root k l c d ∈ dRoots _
  change Jn (root i j a b) (root k l c d) at hxy
  by_cases hk : k ∈ negEvenCoords v
  · exact ⟨k, hk, l, (root_E_iff hc hd hy).mp hk, hkl, c, d, hc, hd, rfl⟩
  · have hl := mt (root_E_iff hc hd hy).mpr hk
    have hn (z : Fin n) (hz : z ∈ negEvenCoords v) : root k l c d z = 0 := by
      by_contra hn
      rcases (root_support hkl hc hd z).mp hn with rfl | rfl
      · exact hk hz
      · exact hl hz
    exact (hxy.2 (by rw [root_dot, hn i hi, hn j hj]; ring)).elim

private theorem dRoots_comp (v : SPerm n) (hE : 3 ≤ (negEvenCoords v).card) :
    IsCompS (Zr v) (dRoots (negEvenCoords v)) := by
  refine ⟨?_, ?_, dRoots_closed v, ?_⟩
  · rintro _ ⟨i, hi, j, hj, hij, a, b, ha, hb, rfl⟩
    exact root_mem_Zr_of_E hi hj hij ha hb
  · obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp (by omega : 1 < (negEvenCoords v).card)
    exact ⟨root i j 1 1, i, hi, j, hj, hij, 1, 1, sign_one, sign_one, rfl⟩
  · intro S hS hN hc
    exact closed_root_block hE hS hN hc (fun _ hx => hx)
      (fun i hi j hj hij => ⟨1, 1, sign_one, sign_one, i, hi, j, hj, hij, 1, 1,
        sign_one, sign_one, rfl⟩)

private def boolSign (s : Bool) : ℝ := if s then 1 else -1

private theorem boolSign_sign (s : Bool) : Sign (boolSign s) := by
  cases s <;> simp [boolSign, Sign]

private theorem boolSign_injective : Function.Injective boolSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [boolSign] at h

private def dEnum (B : Finset (Fin n)) (x : ↥B.offDiag × Bool) : Vec n :=
  let i := x.1.val.1
  let j := x.1.val.2
  if i < j then root i j 1 (boolSign x.2) else root j i (-1) (boolSign x.2)

private theorem dEnum_injective (B : Finset (Fin n)) : Function.Injective (dEnum B) := by
  rintro ⟨⟨⟨i,j⟩, hij⟩, s⟩ ⟨⟨⟨k,l⟩, hkl⟩, t⟩ h
  have hij' := (mem_offDiag.mp hij).2.2
  have hkl' := (mem_offDiag.mp hkl).2.2
  simp only [dEnum] at h
  by_cases hi : i < j <;> by_cases hk : k < l
  · simp only [ite_eq_left hi, ite_eq_left hk] at h
    obtain ⟨rfl, rfl, -, hs⟩ := root_params hi hk sign_one (boolSign_sign s) sign_one (boolSign_sign t) h
    obtain rfl := boolSign_injective hs
    rfl
  · simp only [ite_eq_left hi, ite_eq_right hk] at h
    obtain ⟨-, -, hc, -⟩ := root_params hi (lt_of_le_of_ne (le_of_not_gt hk) hkl'.symm)
      sign_one (boolSign_sign s) sign_neg_one (boolSign_sign t) h
    norm_num at hc
  · simp only [ite_eq_right hi, ite_eq_left hk] at h
    obtain ⟨-, -, hc, -⟩ := root_params (lt_of_le_of_ne (le_of_not_gt hi) hij'.symm) hk
      sign_neg_one (boolSign_sign s) sign_one (boolSign_sign t) h
    norm_num at hc
  · simp only [ite_eq_right hi, ite_eq_right hk] at h
    obtain ⟨rfl, rfl, -, hs⟩ := root_params (lt_of_le_of_ne (le_of_not_gt hi) hij'.symm)
      (lt_of_le_of_ne (le_of_not_gt hk) hkl'.symm)
      sign_neg_one (boolSign_sign s) sign_neg_one (boolSign_sign t) h
    obtain rfl := boolSign_injective hs
    rfl

private theorem dRoots_range (B : Finset (Fin n)) : dRoots B = Set.range (dEnum B) := by
  ext r
  constructor
  · rintro ⟨i, hi, j, hj, hij, a, b, ha, hb, rfl⟩
    have build {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) (h : i < j)
        {a b : ℝ} (ha : Sign a) (hb : Sign b) : root i j a b ∈ Set.range (dEnum B) := by
      obtain ⟨s, rfl⟩ : ∃ s, boolSign s = b := by
        rcases hb with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
      rcases ha with rfl | rfl
      · exact ⟨⟨⟨(i,j), mem_offDiag.mpr ⟨hi,hj,h.ne⟩⟩, s⟩, by simp [dEnum, h]⟩
      · exact ⟨⟨⟨(j,i), mem_offDiag.mpr ⟨hj,hi,h.ne.symm⟩⟩, s⟩, by
          simp [dEnum, not_lt_of_ge h.le]⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact build hi hj h ha hb
    · rw [root_swap]
      exact build hj hi h hb ha
  · rintro ⟨⟨⟨⟨i,j⟩, hij⟩, s⟩, rfl⟩
    obtain ⟨hi, hj, hne⟩ := mem_offDiag.mp hij
    dsimp only [dEnum]
    split_ifs
    · exact ⟨i, hi, j, hj, hne, 1, boolSign s, sign_one, boolSign_sign s, rfl⟩
    · exact ⟨j, hj, i, hi, hne.symm, -1, boolSign s, sign_neg_one, boolSign_sign s, rfl⟩

private theorem dRoots_ncard (B : Finset (Fin n)) :
    (dRoots B).ncard = 2 * B.card * (B.card - 1) := by
  rw [dRoots_range, Set.ncard_range_of_injective (dEnum_injective B), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, offDiag_card]
  simp only [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.mul_one]
  congr 1 <;> ac_rfl

private theorem dRoots_rk (B : Finset (Fin n)) (hB : 2 ≤ B.card) :
    P4P34.rk (dRoots B) = B.card := by
  classical
  let f (i : ↥B) := axis i.val
  have hs : Submodule.span ℝ (dRoots B) = Submodule.span ℝ (Set.range f) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, hi, j, hj, _, a, b, _, _, rfl⟩
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj, hji⟩ := exists_mem_notMem_of_card_lt_card
        (s := ({i.val} : Finset (Fin n))) (t := B) (by simp; omega)
      have hij : i.val ≠ j := Ne.symm (by simpa using hji)
      have hplus := Submodule.subset_span (R := ℝ) (s := dRoots B)
        (show root i j 1 1 ∈ dRoots B from ⟨i, i.property, j, hj, hij, 1, 1, sign_one, sign_one, rfl⟩)
      have hminus := Submodule.subset_span (R := ℝ) (s := dRoots B)
        (show root i j 1 (-1) ∈ dRoots B from
          ⟨i, i.property, j, hj, hij, 1, -1, sign_one, sign_neg_one, rfl⟩)
      have he : f i = (1 / 2 : ℝ) • (root i j 1 1 + root i j 1 (-1)) := by
        ext k
        simp [f, root, smul_eq_mul]
        ring
      rw [he]
      exact Submodule.smul_mem _ _ (add_mem hplus hminus)
  have hli : LinearIndependent ℝ f :=
    (Pi.linearIndependent_single_one (Fin n) ℝ).comp Subtype.val Subtype.val_injective
  rw [P4P34.rk, hs, finrank_span_eq_card hli, Fintype.card_coe]

theorem hasD_of_large (v : SPerm n) (h : 4 ≤ (negEvenCoords v).card) : P4P34.HasD v :=
  ⟨dRoots (negEvenCoords v), dRoots_comp v (by omega), by rwa [dRoots_rk _ (by omega)],
    by rw [dRoots_rk _ (by omega), dRoots_ncard]⟩

theorem oddComps_empty (v : SPerm n) (hn : 4 ≤ n) (hv : InD v) (h : ¬ P4P34.HasD v) :
    (OddComps v).ncard = 0 := by
  have he : OddComps v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun C hc =>
    h (hasD_of_large v ((LCDNE.unitProof_DNE n v hn hv).2.2 C hc).1)
  simp [he]

private def square (v : SPerm n) : SPerm n where
  σ := v.σ ^ 2
  ε i := v.ε (v.σ i) * v.ε i
  hε i := by
    rcases v.hε (v.σ i) with h | h <;> rcases v.hε i with h' | h' <;> simp [h, h']

private theorem act_square (v : SPerm n) (x : Vec n) : act (square v) x = act v (act v x) := by
  have hs (i : Fin n) : (v.σ ^ 2).symm i = v.σ.symm (v.σ.symm i) := by
    rw [pow_two]
    rfl
  ext i
  simp only [act, square, hs, Equiv.apply_symm_apply, Int.cast_mul]
  ring

private theorem act_neg_vec (v : SPerm n) (x : Vec n) : act v (-x) = -act v x := by
  ext k
  simp [act, mul_neg]

private theorem square_fixed_of_eigen {v : SPerm n} {x : Vec n}
    (hx : act v x = x ∨ act v x = -x) : act (square v) x = x := by
  rw [act_square]
  obtain h | h := hx
  · rw [h, h]
  · calc
      act v (act v x) = act v (-x) := congrArg (act v) h
      _ = x := by rw [act_neg_vec, h, neg_neg]

private theorem dot_flip (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem orthogonal_square {v : SPerm n} {r x : Vec n}
    (hr : r ∈ Zr v) (hx : act (square v) x = x) : dot r x = 0 := by
  rw [act_square] at hx
  have hp : act v (x + act v x) = x + act v x := by
    rw [act_add, hx, add_comm]
  have hm : act v (x + -act v x) = -(x + -act v x) := by
    rw [act_add, act_neg_vec, hx]
    abel
  have h₁ := hr.2 _ (Or.inl hp)
  have h₂ := hr.2 _ (Or.inr hm)
  rw [dot_flip r, dot_add_left] at h₁ h₂
  have he : dot (-act v x) r = -dot (act v x) r := by
    simp [dot, Finset.sum_neg_distrib]
  rw [he] at h₂
  rw [dot_flip]
  linarith

private theorem fixed_step (v : SPerm n) {x : Vec n} (hx : act v x = x) :
    ∀ j, x (v.σ j) = (v.ε j : ℝ) * x j := by
  simpa using (eigen_step v 1 (Or.inl rfl) x).mp (by simpa using hx)

private theorem sign_sq {a : ℝ} (ha : Sign a) : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

private theorem fixed_coord {w : SPerm n} {i j : Fin n} {u x : Vec n}
    (hj : j ∈ orbit w i) (hu : act w u = u) (hx : act w x = x) (hui : u i = 1) :
    x j = u j * x i := by
  obtain ⟨k, -, rfl⟩ := (cycleOn_orbit w i).exists_pow_eq (mem_orbit_self w i) hj
  rw [propagate w _ _ (fixed_step w hx), propagate w _ _ (fixed_step w hu), hui, mul_one]

-- Outside the negative even cycles, each orbit of the square supports a fixed vector
-- with coordinates of magnitude one on that orbit.
private theorem square_section (v : SPerm n) {i : Fin n} (hi : i ∉ negEvenCoords v) :
    ∃ u : Vec n, act (square v) u = u ∧ u i = 1 ∧
      (∀ j ∉ orbit (square v) i, u j = 0) ∧ (∀ j ∈ orbit (square v) i, Sign (u j)) := by
  let w := square v
  obtain ⟨x, hxi, -, hx⟩ := eigen_nonzero v hi
  have hx' : act w x = x := square_fixed_of_eigen hx
  have hp := propagate w _ _ (fixed_step w hx') i (orbit w i).card
  rw [(cycleOn_orbit w i).pow_card_apply (mem_orbit_self w i), hxi, mul_one, prefix_full] at hp
  obtain ⟨u, hui, hout, hstep⟩ := cycle_section w i (fun j => (w.ε j : ℝ)) hp.symm
  refine ⟨u, (eigen_step w 1 (Or.inl rfl) u).mpr (by simpa using hstep) |>.trans (one_smul _ _),
    hui, hout, ?_⟩
  intro j hj
  obtain ⟨k, -, rfl⟩ := (cycleOn_orbit w i).exists_pow_eq (mem_orbit_self w i) hj
  rw [propagate w _ _ hstep, hui, mul_one, prefixProd]
  apply sq_eq_one_iff.mp
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun z _ => by
    rcases w.hε ((w.σ ^ z) i) with h | h <;> norm_num [h]

private def aRoots (B : Finset (Fin n)) (u : Vec n) : Set (Vec n) :=
  {r | ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ r = root i j (u i) (-u j)}

private theorem aRoots_subset_Zr (v : SPerm n) (p : Fin n) {u : Vec n}
    (hu : act (square v) u = u) (hup : u p = 1)
    (hs : ∀ i ∈ orbit (square v) p, Sign (u i)) :
    aRoots (orbit (square v) p) u ⊆ Zr v := by
  rintro _ ⟨i, hi, j, hj, hij, rfl⟩
  refine ⟨⟨i, j, hij, u i, -u j, hs i hi, sign_neg (hs j hj), rfl⟩, fun x hx => ?_⟩
  have hx' := square_fixed_of_eigen hx
  rw [root_dot, fixed_coord hi hu hx' hup, fixed_coord hj hu hx' hup]
  linear_combination (x p) * sign_sq (hs i hi) - (x p) * sign_sq (hs j hj)

private theorem root_in_a_of_left (v : SPerm n) (p : Fin n) {u : Vec n}
    (hu : act (square v) u = u) (hz₀ : ∀ i ∉ orbit (square v) p, u i = 0)
    (hs : ∀ i ∈ orbit (square v) p, Sign (u i))
    {i j : Fin n} {a b : ℝ} (hi : i ∈ orbit (square v) p) (hij : i ≠ j)
    (ha : Sign a) (hr : root i j a b ∈ Zr v) :
    root i j a b ∈ aRoots (orbit (square v) p) u := by
  have hd := orthogonal_square hr hu
  rw [root_dot] at hd
  have hj : j ∈ orbit (square v) p := by
    by_contra hn
    apply mul_ne_zero ha.ne_zero (hs i hi).ne_zero
    simpa [hz₀ j hn] using hd
  have hcases : a = u i ∨ a = -u i := by
    rcases ha with ha | ha <;> rcases hs i hi with h | h <;> simp [ha, h]
  have hi₂ := sign_sq (hs i hi)
  have hj₂ := sign_sq (hs j hj)
  rcases hcases with h | h
  · have he : (b + u j) * u j = 0 := by rw [h] at hd; nlinarith
    have hb : b = -u j := by
      have := (mul_eq_zero.mp he).resolve_right (hs j hj).ne_zero
      linarith
    exact ⟨i, hi, j, hj, hij, by rw [h, hb]⟩
  · have he : (b - u j) * u j = 0 := by rw [h] at hd; nlinarith
    have hb : b = u j := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hs j hj).ne_zero)
    exact ⟨j, hj, i, hi, hij.symm, by rw [h, hb, root_swap]⟩

private theorem aRoots_closed (v : SPerm n) (p : Fin n) {u : Vec n}
    (hu : act (square v) u = u) (hz₀ : ∀ i ∉ orbit (square v) p, u i = 0)
    (hs : ∀ i ∈ orbit (square v) p, Sign (u i)) :
    ∀ x ∈ aRoots (orbit (square v) p) u, ∀ y ∈ Zr v, Jn x y →
      y ∈ aRoots (orbit (square v) p) u := by
  rintro _ ⟨i, hi, j, hj, hij, rfl⟩ y hy hxy
  obtain ⟨k, l, hkl, c, d, hc, hd, rfl⟩ := hy.1
  change root k l c d ∈ aRoots _ _
  change root k l c d ∈ Zr v at hy
  change Jn _ (root k l c d) at hxy
  by_cases hk : k ∈ orbit (square v) p
  · exact root_in_a_of_left v p hu hz₀ hs hk hkl hc hy
  by_cases hl : l ∈ orbit (square v) p
  · rw [root_swap] at hy ⊢
    exact root_in_a_of_left v p hu hz₀ hs hl hkl.symm hd hy
  have hn (z : Fin n) (hz : z ∈ orbit (square v) p) : root k l c d z = 0 := by
    by_contra hn
    rcases (root_support hkl hc hd z).mp hn with rfl | rfl
    · exact hk hz
    · exact hl hz
  exact (hxy.2 (by rw [root_dot, hn i hi, hn j hj]; ring)).elim

private theorem aRoots_comp (v : SPerm n) (p : Fin n) {u : Vec n}
    (hu : act (square v) u = u) (hup : u p = 1)
    (hz₀ : ∀ i ∉ orbit (square v) p, u i = 0)
    (hs : ∀ i ∈ orbit (square v) p, Sign (u i))
    (hB : 2 ≤ (orbit (square v) p).card) : IsCompS (Zr v) (aRoots (orbit (square v) p) u) := by
  classical
  let B := orbit (square v) p
  change 2 ≤ B.card at hB
  refine ⟨aRoots_subset_Zr v p hu hup hs, ?_, aRoots_closed v p hu hz₀ hs, ?_⟩
  · obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp (by omega : 1 < B.card)
    exact ⟨_, i, hi, j, hj, hij, rfl⟩
  · intro S hS hN hc
    by_cases hlarge : 3 ≤ B.card
    · refine closed_root_block hlarge hS hN hc ?_ ?_
      · rintro _ ⟨i, hi, j, hj, hij, rfl⟩
        exact ⟨i, hi, j, hj, hij, u i, -u j, hs i hi, sign_neg (hs j hj), rfl⟩
      · intro i hi j hj hij
        exact ⟨u i, -u j, hs i hi, sign_neg (hs j hj), i, hi, j, hj, hij, rfl⟩
    · obtain ⟨x, hx⟩ := hN
      obtain ⟨i, hi, j, hj, hij, rfl⟩ := hS hx
      have hBij : ({i,j} : Finset (Fin n)) = B := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        · simp [hij]
          omega
      apply Set.Subset.antisymm hS
      intro y hy
      obtain ⟨k, hk, l, hl, hkl, rfl⟩ := hy
      change k ∈ B at hk
      change l ∈ B at hl
      rw [← hBij] at hk hl
      simp only [mem_insert, mem_singleton] at hk hl
      have hcases : (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by grind
      rcases hcases with hk | hk
      · rwa [hk.1, hk.2]
      · rw [hk.1, hk.2]
        apply hc _ hx _ ⟨j, hj, i, hi, hij.symm, rfl⟩
        have hd : dot (root i j (u i) (-u j)) (root j i (u j) (-u i)) = -2 := by
          rw [root_dot]
          simp only [root_apply, hij, hij.symm, ite_false, ite_true, zero_add, add_zero]
          nlinarith [sign_sq (hs i hi), sign_sq (hs j hj)]
        refine ⟨?_, by rw [hd]; norm_num⟩
        intro h
        have he := congrFun h i
        simp only [root_apply, hij, ite_false, ite_true, zero_add, add_zero] at he
        exact (hs i hi).ne_zero (by linarith)

private theorem aRoots_ncard (B : Finset (Fin n)) (u : Vec n) (hs : ∀ i ∈ B, Sign (u i)) :
    (aRoots B u).ncard = B.card * (B.card - 1) := by
  let f (x : ↥B.offDiag) := root x.val.1 x.val.2 (u x.val.1) (-u x.val.2)
  have hR : aRoots B u = Set.range f := by
    ext r
    constructor
    · rintro ⟨i, hi, j, hj, hij, rfl⟩
      exact ⟨⟨(i,j), mem_offDiag.mpr ⟨hi,hj,hij⟩⟩, rfl⟩
    · rintro ⟨⟨⟨i,j⟩, hij⟩, rfl⟩
      obtain ⟨hi, hj, hne⟩ := mem_offDiag.mp hij
      exact ⟨i, hi, j, hj, hne, rfl⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨i,j⟩, hx⟩ ⟨⟨k,l⟩, hy⟩ h
    obtain ⟨hi, hj, hij⟩ := mem_offDiag.mp hx
    obtain ⟨hk, hl, hkl⟩ := mem_offDiag.mp hy
    change root i j (u i) (-u j) = root k l (u k) (-u l) at h
    have he (p : Fin n) : p = i ∨ p = j ↔ p = k ∨ p = l := by
      rw [← root_support hij (hs _ hi) (sign_neg (hs _ hj)), h,
        root_support hkl (hs _ hk) (sign_neg (hs _ hl))]
    have hik : i = k := by
      by_contra hne
      have hil := ((he i).mp (Or.inl rfl)).resolve_left hne
      have eq := congrFun h i
      have hn : i ≠ k := hne
      rw [← hil] at eq
      simp [root_apply, hij, hn] at eq
      exact (hs i hi).ne_zero (by linarith)
    subst k
    have hjl := ((he j).mp (Or.inr rfl)).resolve_left hij.symm
    subst l
    rfl
  rw [hR, Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_coe, offDiag_card,
    Nat.mul_sub_left_distrib, Nat.mul_one]

private theorem aRoots_rk (B : Finset (Fin n)) (u : Vec n) {p : Fin n}
    (hp : p ∈ B) (hs : ∀ i ∈ B, Sign (u i)) : P4P34.rk (aRoots B u) = B.card - 1 := by
  classical
  let g (i : Fin n) := root i p (u i) (-u p)
  let f (i : ↥(B.erase p)) := g i
  have hm (i : Fin n) (hi : i ∈ B) : g i ∈ Submodule.span ℝ (Set.range f) := by
    by_cases h : i = p
    · subst i
      have hz : g p = 0 := by ext k; simp [g, root]
      simp [hz]
    · exact Submodule.subset_span ⟨⟨i, mem_erase.mpr ⟨h, hi⟩⟩, rfl⟩
  have hs₀ : Submodule.span ℝ (aRoots B u) = Submodule.span ℝ (Set.range f) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, hi, j, hj, _, rfl⟩
      have he : root i j (u i) (-u j) = g i - g j := by
        ext k
        simp [g, root, smul_eq_mul]
        ring
      rw [he]
      exact sub_mem (hm i hi) (hm j hj)
    · rintro _ ⟨i, rfl⟩
      obtain ⟨hne, hi⟩ := mem_erase.mp i.property
      exact Submodule.subset_span ⟨i, hi, p, hp, hne, rfl⟩
  have hf : LinearIndependent ℝ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hi := mem_erase.mp i.property
    have he : ∑ j, c j * f j i = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        congrFun hc i.val
    rw [Fintype.sum_eq_single i] at he
    · exact (mul_eq_zero.mp (by simpa [f, g, root_apply, hi.1] using he :
        c i * u i = 0)).resolve_right (hs i hi.2).ne_zero
    · intro j hj
      have hne : i.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
      simp [f, g, root_apply, hne, hi.1]
  rw [P4P34.rk, hs₀, finrank_span_eq_card hf, Fintype.card_coe, card_erase_of_mem hp]

private noncomputable def subcycles (v : SPerm n) (O : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  O.image (orbit (square v))

private noncomputable def aCycles (v : SPerm n) : Finset (Finset (Fin n)) :=
  ((cycles v).filter fun O => O ∉ negEvenCycles v).biUnion (subcycles v)

private theorem subcycle_subset (v : SPerm n) {B O : Finset (Fin n)}
    (hO : O ∈ cycles v) (hB : B ∈ subcycles v O) : B ⊆ O := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
  intro j hj
  rw [← orbit_eq_cycle v hO hi]
  exact (mem_orbit ..).mpr ((mem_orbit ..).mp hj).of_pow

private theorem aCycle_rep (v : SPerm n) {B : Finset (Fin n)} (hB : B ∈ aCycles v) :
    ∃ i, orbit (square v) i = B ∧ i ∉ negEvenCoords v := by
  classical
  obtain ⟨O, hO, hchild⟩ := mem_biUnion.mp hB
  obtain ⟨hO, hn⟩ := mem_filter.mp hO
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hchild
  exact ⟨i, rfl, fun h => hn ((orbit_eq_cycle v hO hi) ▸ (mem_negEvenCoords v i).mp h)⟩

private theorem aCycle_of_not_mem_E (v : SPerm n) {i : Fin n} (hi : i ∉ negEvenCoords v) :
    orbit (square v) i ∈ aCycles v := by
  classical
  exact mem_biUnion.mpr ⟨orbit v i,
    mem_filter.mpr ⟨orbit_mem_cycles v i, mt (mem_negEvenCoords v i).mpr hi⟩,
    mem_image.mpr ⟨i, mem_orbit_self v i, rfl⟩⟩

private theorem square_cycle_card (v : SPerm n) (i : Fin n) :
    (orbit (square v) i).card =
      if Even (orbit v i).card then (orbit v i).card / 2 else (orbit v i).card := by
  classical
  let k := (orbit v i).card
  let d := (orbit (square v) i).card
  have h (m : ℕ) : d ∣ m ↔ k ∣ 2 * m := by
    change (orbit (square v) i).card ∣ m ↔ (orbit v i).card ∣ 2 * m
    rw [← (cycleOn_orbit (square v) i).pow_apply_eq (mem_orbit_self (square v) i),
      ← (cycleOn_orbit v i).pow_apply_eq (mem_orbit_self v i)]
    simp only [square, pow_mul]
  change d = if Even k then k / 2 else k
  by_cases he : Even k
  · have hk : k = 2 * (k / 2) := by obtain ⟨j, hj⟩ := he; omega
    have hz (m : ℕ) : d ∣ m ↔ k / 2 ∣ m :=
      (h m).trans (by
        conv_lhs => rw [hk]
        exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 2))
    rw [ite_eq_left he]
    exact Nat.dvd_antisymm ((hz _).mpr dvd_rfl) ((hz _).mp dvd_rfl)
  · have ho := Nat.not_even_iff_odd.mp he
    have hz (m : ℕ) : d ∣ m ↔ k ∣ m := (h m).trans ho.coprime_two_right.dvd_mul_left
    rw [ite_eq_right he]
    exact Nat.dvd_antisymm ((hz _).mpr dvd_rfl) ((hz _).mp dvd_rfl)

private theorem subcycles_card_eq (v : SPerm n) {O B : Finset (Fin n)}
    (hO : O ∈ cycles v) (hB : B ∈ subcycles v O) :
    B.card = if Even O.card then O.card / 2 else O.card := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
  rw [square_cycle_card, orbit_eq_cycle v hO hi]

private theorem subcycles_union (v : SPerm n) {O : Finset (Fin n)} (hO : O ∈ cycles v) :
    (subcycles v O).biUnion id = O := by
  classical
  ext i
  constructor
  · rintro hi
    obtain ⟨B, hB, h⟩ := mem_biUnion.mp hi
    exact subcycle_subset v hO hB h
  · exact fun hi => mem_biUnion.mpr ⟨orbit (square v) i, mem_image.mpr ⟨i, hi, rfl⟩,
      mem_orbit_self (square v) i⟩

private theorem subcycles_disjoint (v : SPerm n) {O P : Finset (Fin n)}
    (hO : O ∈ cycles v) (hP : P ∈ cycles v) (hne : O ≠ P) :
    Disjoint (subcycles v O) (subcycles v P) := by
  apply disjoint_left.mpr
  intro B hB hB'
  obtain ⟨i, _, rfl⟩ := mem_image.mp hB
  exact disjoint_left.mp (cycles_disjoint v hO hP hne)
    (subcycle_subset v hO hB (mem_orbit_self (square v) i))
    (subcycle_subset v hP hB' (mem_orbit_self (square v) i))

private theorem sum_subcycles (v : SPerm n) {O : Finset (Fin n)}
    (hO : O ∈ cycles v) (hn : O ∉ negEvenCycles v) :
    (∑ B ∈ subcycles v O, padicValNat 2 B.card) =
      2 * positiveEvenWeight O.card (∏ j ∈ O, v.ε j) := by
  classical
  by_cases he : Even O.card
  · have hk : O.card = 2 * (O.card / 2) := by obtain ⟨j, hj⟩ := he; omega
    have hp := card_cycle_pos v hO
    have hs : (∏ j ∈ O, v.ε j) = 1 := by
      have h : (∏ j ∈ O, v.ε j) = 1 ∨ (∏ j ∈ O, v.ε j) = -1 := by
        rw [sign_prod]
        exact neg_one_pow_eq_or ..
      exact h.resolve_right (fun h => hn (mem_filter.mpr ⟨hO, he, h⟩))
    have hcard (B) (hB : B ∈ subcycles v O) : B.card = O.card / 2 := by
      rw [subcycles_card_eq v hO hB, ite_eq_left he]
    have hd : (↑(subcycles v O) : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro B hB B' hB' hne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hB
      obtain ⟨j, _, rfl⟩ := mem_image.mp hB'
      exact cycles_disjoint (square v) (orbit_mem_cycles _ i) (orbit_mem_cycles _ j) hne
    have hcount : O.card = (subcycles v O).card * (O.card / 2) := by
      calc
        O.card = ((subcycles v O).biUnion id).card :=
          congrArg Finset.card (subcycles_union v hO).symm
        _ = ∑ B ∈ subcycles v O, B.card := card_biUnion hd
        _ = _ := by rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
    have hc : (subcycles v O).card = 2 :=
      mul_right_cancel₀ (show O.card / 2 ≠ 0 by omega) (hcount.symm.trans hk)
    rw [Finset.sum_congr rfl (fun B hB => congrArg (padicValNat 2) (hcard B hB)),
      Finset.sum_const, smul_eq_mul, hc]
    simp [positiveEvenWeight, he, hs]
  · have h0 : padicValNat 2 O.card = 0 :=
      padicValNat.eq_zero_of_not_dvd (mt even_iff_two_dvd.mpr he)
    apply Eq.trans (Finset.sum_eq_zero (fun B hB => ?_))
    · simp [positiveEvenWeight, he]
    · rw [subcycles_card_eq v hO hB, ite_eq_right he, h0]

private theorem aCycles_sum (v : SPerm n) :
    (∑ B ∈ aCycles v, padicValNat 2 B.card) = 2 * cycleValSum v := by
  classical
  unfold aCycles cycleValSum
  rw [Finset.sum_biUnion (fun O hO P hP hne =>
    subcycles_disjoint v (mem_filter.mp hO).1 (mem_filter.mp hP).1 hne),
    Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro O hO
  by_cases hn : O ∉ negEvenCycles v
  · rw [ite_eq_left hn, sum_subcycles v hO hn]
  · have h := (mem_filter.mp (not_not.mp hn : O ∈ negEvenCycles v)).2
    simp [hn, positiveEvenWeight, h.2]

private theorem comp_eq_of_overlap {Z C D : Set (Vec n)} (hC : IsCompS Z C)
    (hD : IsCompS Z D) {r : Vec n} (h₁ : r ∈ C) (h₂ : r ∈ D) : C = D :=
  Set.Subset.antisymm (comp_contained hC hD.2.2.1 ⟨r, h₁, h₂⟩)
    (comp_contained hD hC.2.2.1 ⟨r, h₂, h₁⟩)

private theorem root_counts_ne {r : ℕ} (hr : 4 ≤ r) :
    2 * r * (r - 1) ≠ r * (r + 1) := by
  have h : r * (r + 1) < r * (2 * (r - 1)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [show r * (2 * (r - 1)) = 2 * r * (r - 1) by ring] at h
  exact h.ne.symm

-- The nontrivial coordinate orbits of the square outside E index the type-A components.
-- Singleton orbits contribute zero to the valuation sum.
private theorem classify_and_sum (v : SPerm n) :
    (P4P34.HasD v ↔ 4 ≤ (negEvenCoords v).card) ∧
      (4 ≤ (negEvenCoords v).card → P4P34.Asum v = ∑ B ∈ aCycles v, padicValNat 2 B.card) := by
  classical
  have hex (B : ↥(aCycles v)) : ∃ p : Fin n, ∃ u : Vec n,
      orbit (square v) p = B.val ∧ act (square v) u = u ∧ u p = 1 ∧
      (∀ j ∉ orbit (square v) p, u j = 0) ∧ (∀ j ∈ orbit (square v) p, Sign (u j)) := by
    obtain ⟨p, hp, hE⟩ := aCycle_rep v B.property
    obtain ⟨u, hu, h1, h0, hs⟩ := square_section v hE
    exact ⟨p, u, hp, hu, h1, h0, hs⟩
  choose p u hp hu h1 h0 hs using hex
  let A (B : ↥(aCycles v)) := aRoots B.val (u B)
  have hsg (B : ↥(aCycles v)) (i : Fin n) (hi : i ∈ B.val) : Sign (u B i) :=
    hs B i (by rwa [hp B])
  have hmem (B : ↥(aCycles v)) : p B ∈ B.val := hp B ▸ mem_orbit_self (square v) (p B)
  have hr (B : ↥(aCycles v)) : P4P34.rk (A B) = B.val.card - 1 :=
    aRoots_rk B.val (u B) (hmem B) (hsg B)
  let T := {B : ↥(aCycles v) // 2 ≤ B.val.card}
  have hcomp (B : T) : IsCompS (Zr v) (A B.val) := by
    have hb : 2 ≤ (orbit (square v) (p B.val)).card := by rw [hp]; exact B.property
    simpa only [hp, A] using aRoots_comp v (p B.val) (hu B.val) (h1 B.val) (h0 B.val) (hs B.val) hb
  have hcardA (B : T) :
      (A B.val).ncard = P4P34.rk (A B.val) * (P4P34.rk (A B.val) + 1) := by
    rw [hr, aRoots_ncard _ _ (hsg B.val)]
    have h := B.property
    rw [Nat.sub_add_cancel (show 1 ≤ B.val.val.card by omega)]
    ring
  have hpart (C : Set (Vec n)) (hC : IsCompS (Zr v) C) :
      C ⊆ dRoots (negEvenCoords v) ∨ ∃ B : T, C = A B.val := by
    obtain ⟨r, hrc⟩ := hC.2.1
    have hz := hC.1 hrc
    obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hz.1
    change root i j a b ∈ Zr v at hz
    change root i j a b ∈ C at hrc
    by_cases hi : i ∈ negEvenCoords v
    · have hj := (root_E_iff ha hb hz).mp hi
      exact Or.inl (comp_contained hC (dRoots_closed v)
        ⟨_, hrc, i, hi, j, hj, hij, a, b, ha, hb, rfl⟩)
    · let B : ↥(aCycles v) := ⟨orbit (square v) i, aCycle_of_not_mem_E v hi⟩
      have hib : i ∈ orbit (square v) (p B) := by rw [hp B]; exact mem_orbit_self (square v) i
      have hzA : root i j a b ∈ A B := by
        simpa only [hp, A] using root_in_a_of_left v (p B) (hu B) (h0 B) (hs B) hib hij ha hz
      have hB : 2 ≤ B.val.card := by
        obtain ⟨k, hk, l, hl, hkl, _⟩ := hzA
        exact Nat.succ_le_of_lt (one_lt_card_iff.mpr ⟨k, l, hk, hl, hkl⟩)
      exact Or.inr ⟨⟨B, hB⟩, comp_eq_of_overlap hC (hcomp _) hrc hzA⟩
  refine ⟨⟨?_, hasD_of_large v⟩, ?_⟩
  · rintro ⟨C, hC, hrC, hcC⟩
    rcases hpart C hC with h | ⟨B, rfl⟩
    · obtain ⟨r, hr⟩ := hC.2.1
      obtain ⟨i, hi, j, hj, hij, _⟩ := h hr
      have hcard := Nat.succ_le_of_lt (one_lt_card_iff.mpr ⟨i, j, hi, hj, hij⟩)
      have hh : P4P34.rk C ≤ P4P34.rk (dRoots (negEvenCoords v)) :=
        Submodule.finrank_mono (Submodule.span_mono h)
      rw [dRoots_rk _ hcard] at hh
      exact hrC.trans hh
    · exact (root_counts_ne hrC (hcC.symm.trans (hcardA B))).elim
  · intro hE
    let P (C : Set (Vec n)) := IsCompS (Zr v) C ∧ C.ncard = P4P34.rk C * (P4P34.rk C + 1)
    let g (B : T) : Subtype P := ⟨A B.val, hcomp B, hcardA B⟩
    have hg : Function.Bijective g := by
      constructor
      · intro B B' he
        have he' : A B.val = A B'.val := congrArg Subtype.val he
        obtain ⟨r, h⟩ := (hcomp B).2.1
        have h' : r ∈ A B'.val := he' ▸ h
        obtain ⟨i, hi, j, hj, hij, rfl⟩ := h
        obtain ⟨k, hk, l, hl, hkl, h⟩ := h'
        have hn : root i j (u B.val i) (-u B.val j) i ≠ 0 :=
          (root_support hij (hsg _ _ hi) (sign_neg (hsg _ _ hj)) i).mpr (Or.inl rfl)
        rw [h] at hn
        have hi' : i ∈ B'.val.val := by
          rcases (root_support hkl (hsg _ _ hk) (sign_neg (hsg _ _ hl)) i).mp hn with h | h
          · rwa [h]
          · rwa [h]
        have hB (O : ↥(aCycles v)) : O.val ∈ cycles (square v) :=
          hp O ▸ orbit_mem_cycles _ (p O)
        exact Subtype.ext (Subtype.ext ((orbit_eq_cycle _ (hB B.val) hi).symm.trans
          (orbit_eq_cycle _ (hB B'.val) hi')))
      · intro C
        rcases hpart C.val C.property.1 with h | ⟨B, h⟩
        · obtain ⟨r, hr⟩ := C.property.1.2.1
          have hd := comp_eq_of_overlap C.property.1 (dRoots_comp v (by omega)) hr (h hr)
          have hr₀ : 4 ≤ P4P34.rk C.val := by rw [hd, dRoots_rk _ (by omega)]; exact hE
          exfalso
          apply root_counts_ne hr₀
          have hc : C.val.ncard = 2 * P4P34.rk C.val * (P4P34.rk C.val - 1) := by
            rw [hd, dRoots_ncard, dRoots_rk _ (by omega)]
          exact hc.symm.trans C.property.2
        · exact ⟨B, Subtype.ext h.symm⟩
    let f (C : Set (Vec n)) := padicValNat 2 (P4P34.rk C + 1)
    change (∑ᶠ (C : Set (Vec n)) (_ : P C), f C) = _
    rw [← finsum_subtype_eq_finsum_cond (f := f) P, ← finsum_comp g hg]
    have hw (B : T) : f (g B).val = padicValNat 2 B.val.val.card := by
      change padicValNat 2 (P4P34.rk (A B.val) + 1) = _
      rw [hr, Nat.sub_add_cancel (show 1 ≤ B.val.val.card from Nat.le_trans (by decide) B.property)]
    simp only [hw]
    let F (B : ↥(aCycles v)) := padicValNat 2 B.val.card
    change (∑ᶠ (B : T), F B.val) = _
    calc
      _ = (∑ᶠ (B : ↥(aCycles v)) (_ : 2 ≤ B.val.card), F B) :=
        finsum_subtype_eq_finsum_cond (f := F) (fun B => 2 ≤ B.val.card)
      _ = ∑ B : ↥(aCycles v), F B := by
        apply finsum_cond_eq_sum_of_cond_iff
        intro B hB
        simp only [mem_univ, iff_true]
        by_contra! hsmall
        have hpos := card_pos.mpr ⟨p B, hmem B⟩
        have hc : B.val.card = 1 := by omega
        exact hB (by simp [F, hc])
      _ = _ := Finset.sum_coe_sort (s := aCycles v) (f := fun B => padicValNat 2 B.card)

theorem asum_eq (v : SPerm n) (h : P4P34.HasD v) : P4P34.Asum v = 2 * cycleValSum v :=
  ((classify_and_sum v).2 ((classify_and_sum v).1.mp h)).trans (aCycles_sum v)

theorem qneg_pos (v : SPerm n) (h : P4P34.HasD v) : 0 < qneg v := by
  have hE := (classify_and_sum v).1.mp h
  by_contra! hh
  have hz : negEvenCycles v = ∅ := Finset.card_eq_zero.mp (by
    change (negEvenCycles v).card ≤ 0 at hh
    omega)
  simp [negEvenCoords, hz] at hE

theorem form_P4P34 : P4P34.FORM := by
  intro n v hn hv
  refine ⟨fun h => ?_, oddComps_empty v hn hv⟩
  have hA := asum_eq v h
  have hv := valuation_eq v
  omega

theorem onebit_P4P34 : P4P34.ONEBIT := by
  intro n v hn hv hD
  rw [(LCDNE.unitProof_DNE n v hn hv).2.1]
  have hpos := qneg_pos v hD
  have hA := asum_eq v hD
  have hw := valuation_eq v
  rw [even_iff_two_dvd]
  omega

end HXP4P34Aux

theorem P4P34.unitProof_P4P34 : P4P34.UNIT_P4P34 := by
  exact ⟨HXP4P34Aux.form_P4P34, HXP4P34Aux.onebit_P4P34⟩
