/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cc
public import Library.Steps.Carter
public import Library.Steps.C152
public import Library.Steps.P4l32w

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4RMK

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The Gram matrix of the simple roots of type `A_r`, roots of squared length 2: 2 on the diagonal, -1 at `(i, i + 1)` and `(i + 1, i)`, 0 elsewhere. -/
def gramA (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0

/-- The three remarks of the earlier paper on fixed complexes and reflection traces in one declaration. -/
def UNIT_P4RMK : Prop :=
  (∀ r : ℕ, 1 ≤ r → (gramA r).det = (r : ℤ) + 1) ∧
  (∀ (k : ℕ) (r : Fin k → ℕ), (∀ i, 1 ≤ r i) →
    (Matrix.blockDiagonal' (fun i => gramA (r i))).det = ∏ i, ((r i : ℤ) + 1) ∧
    padicValInt 2 (Matrix.blockDiagonal' (fun i => gramA (r i))).det = ∑ i, padicValNat 2 (r i + 1) ∧
    (Even (∑ i, padicValNat 2 (r i + 1)) →
      (∑ i, padicValNat 2 (r i + 1)) / 2 % 2 = padicValInt 2 (Matrix.blockDiagonal' (fun i => gramA (r i))).det / 2 % 2)) ∧
  (∀ (Q : CoxFactor) (F : F16.Refl) (t w : Q.G),
    RHOP.twoR Q F (t * w * t⁻¹) = RHOP.twoR Q F w ∧
    RHOP.corrJ Q F (t * w * t⁻¹) = RHOP.corrJ Q F w ∧
    RHOP.bw Q (t * w * t⁻¹) = RHOP.bw Q w ∧
    RHOP.nonreal Q (t * w * t⁻¹) = RHOP.nonreal Q w) ∧
  (∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (u : W),
    LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs u) = (-1 : ℝ) ^ PRINTBR.reflLen cs u)

end P4RMK

namespace HXP4RMKAux

open F1 F16 F18 P4RMK

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem gramA_tail (n : ℕ) :
    (gramA (n + 1)).submatrix Fin.succ Fin.succ = gramA n := by
  ext i j
  simp only [Matrix.submatrix_apply, gramA, Fin.succ_inj, Fin.val_succ, Nat.add_right_cancel_iff]

private theorem gramA_offBand (n : ℕ) (i : Fin n) :
    gramA (n + 2) 0 i.succ.succ = 0 ∧ gramA (n + 2) i.succ.succ 0 = 0 := by
  have hne : (0 : Fin (n + 2)) ≠ i.succ.succ := (Fin.succ_ne_zero i.succ).symm
  have hfar : ¬ (0 + 1 = (i.succ.succ : ℕ) ∨ (i.succ.succ : ℕ) + 1 = 0) := by
    simp only [Fin.val_succ]
    omega
  have hfar' : ¬ ((i.succ.succ : ℕ) + 1 = 0 ∨ 0 + 1 = (i.succ.succ : ℕ)) :=
    fun h => hfar h.symm
  constructor
  · rw [gramA, ite_eq_right hne]
    exact ite_eq_right hfar
  · rw [gramA, ite_eq_right hne.symm]
    exact ite_eq_right hfar'

-- The first column of the minor obtained by deleting row zero and column one
-- has just one nonzero entry. Deleting its row and column leaves the next tail.
private theorem det_gramA_minor (n : ℕ) :
    ((gramA (n + 2)).submatrix Fin.succ ((0 : Fin (n + 1)).succ.succAbove)).det =
      -(gramA n).det := by
  let A := (gramA (n + 2)).submatrix Fin.succ ((0 : Fin (n + 1)).succ.succAbove)
  have hfirst : A 0 0 = -1 := by
    simp [A, Matrix.submatrix_apply, gramA]
  have hrest (i : Fin n) : A i.succ 0 = 0 := by
    simpa only [A, Matrix.submatrix_apply, Fin.succ_succAbove_zero] using (gramA_offBand n i).2
  have htail : A.submatrix Fin.succ Fin.succ = gramA n := by
    rw [← gramA_tail n, ← gramA_tail (n + 1)]
    ext i j
    simp only [A, Matrix.submatrix_apply, Fin.succ_succAbove_succ, Fin.zero_succAbove]
  change A.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hfirst, htail, hrest,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, neg_one_mul]

private theorem det_gramA_step (n : ℕ) :
    (gramA (n + 2)).det = 2 * (gramA (n + 1)).det - (gramA n).det := by
  have hfirst : gramA (n + 2) 0 0 = 2 := by simp [gramA]
  have hnext : gramA (n + 2) 0 ((0 : Fin (n + 1)).succ) = -1 := by
    simp [gramA]
  have hrest (i : Fin n) : gramA (n + 2) 0 i.succ.succ = 0 := (gramA_offBand n i).1
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, zero_add, pow_one, one_mul, hfirst, hnext,
    hrest, Fin.succAbove_zero, gramA_tail, det_gramA_minor, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  ring

theorem det_gramA (r : ℕ) : (gramA r).det = (r : ℤ) + 1 := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp [gramA]
  | more n ih₀ ih₁ =>
    rw [det_gramA_step, ih₀, ih₁]
    push_cast
    ring

private theorem det_blockGramA (k : ℕ) (r : Fin k → ℕ) :
    (Matrix.blockDiagonal' (fun i => gramA (r i))).det = ∏ i, ((r i : ℤ) + 1) := by
  let A := Matrix.blockDiagonal' (fun i => gramA (r i))
  have htri : A.BlockTriangular Sigma.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    exact Matrix.blockDiagonal'_apply_ne (fun q => gramA (r q)) (k := i) (k' := j) a b
      (ne_of_gt h)
  change A.det = _
  rw [htri.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : Fin (r i) ≃ {x : (Σ j, Fin (r j)) // x.1 = i} :=
    { toFun := fun x => ⟨⟨i, x⟩, rfl⟩
      invFun := by
        rintro ⟨⟨j, x⟩, h⟩
        change j = i at h
        subst j
        exact x
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j, x⟩, h⟩
        change j = i at h
        subst j
        rfl }
  have hblock : (A.toSquareBlock Sigma.fst i).submatrix e e = gramA (r i) := by
    ext x y
    exact Matrix.blockDiagonal'_apply_eq (fun j => gramA (r j)) i x y
  rw [← Matrix.det_submatrix_equiv_self e (A.toSquareBlock Sigma.fst i), hblock, det_gramA]

theorem blockGramA (k : ℕ) (r : Fin k → ℕ) :
    (Matrix.blockDiagonal' (fun i => gramA (r i))).det = ∏ i, ((r i : ℤ) + 1) ∧
    padicValInt 2 (Matrix.blockDiagonal' (fun i => gramA (r i))).det =
      ∑ i, padicValNat 2 (r i + 1) ∧
    (Even (∑ i, padicValNat 2 (r i + 1)) →
      (∑ i, padicValNat 2 (r i + 1)) / 2 % 2 =
        padicValInt 2 (Matrix.blockDiagonal' (fun i => gramA (r i))).det / 2 % 2) := by
  have hsum (s : Finset (Fin k)) :
      padicValInt 2 (∏ i ∈ s, ((r i : ℤ) + 1)) = ∑ i ∈ s, padicValNat 2 (r i + 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hn (j : Fin k) : (r j : ℤ) + 1 ≠ 0 := by positivity
      have hp : (∏ j ∈ s, ((r j : ℤ) + 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hn j
      have hcast : (r i : ℤ) + 1 = ((r i + 1 : ℕ) : ℤ) := by simp
      rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValInt.mul (hn i) hp, ih, hcast,
        padicValInt.of_nat]
  have hdet := det_blockGramA k r
  have hval : padicValInt 2 (Matrix.blockDiagonal' (fun i => gramA (r i))).det =
      ∑ i, padicValNat 2 (r i + 1) := by
    rw [hdet]
    exact hsum Finset.univ
  exact ⟨hdet, hval, fun _ => by rw [hval]⟩

theorem invariants_conj (Q : CoxFactor) (F : F16.Refl) (t w : Q.G) :
    RHOP.twoR Q F (t * w * t⁻¹) = RHOP.twoR Q F w ∧
    RHOP.corrJ Q F (t * w * t⁻¹) = RHOP.corrJ Q F w ∧
    RHOP.bw Q (t * w * t⁻¹) = RHOP.bw Q w ∧
    RHOP.nonreal Q (t * w * t⁻¹) = RHOP.nonreal Q w := by
  have hP := COR152Aux.fixP_conj Q t w
  have hN := COR152Aux.fixN_conj Q t w
  have hb := CCP.bw_conj CCP.pieceT CCP.pieceO CCP.pieceX CCP.pieceS CCP.pieceD Q t w
  have hc : RHOP.corrJ Q F (t * w * t⁻¹) = RHOP.corrJ Q F w := by
    simp only [RHOP.corrJ, hb]
  have hn : RHOP.nonreal Q (t * w * t⁻¹) = RHOP.nonreal Q w := by
    have h₁ := (RHOP.unitProof_RHOP.2.1 Q (t * w * t⁻¹)).2.2
    have h₂ := (RHOP.unitProof_RHOP.2.1 Q w).2.2
    rw [hP, hN] at h₁
    omega
  exact ⟨by simp only [RHOP.twoR, hP, hN, hc], hc, hb, hn⟩

-- In the simple-root basis a simple reflection changes just one row of the
-- identity matrix. Its entry on the diagonal is minus one.
private theorem det_simple {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i)) = -1 := by
  classical
  let b : Module.Basis B ℝ (B →₀ ℝ) := Finsupp.basisSingleOne
  let A := LinearMap.toMatrix b b (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i))
  have entry (p q : B) : A p q =
      (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (F16.simpleRoot q)) p := by
    have hb : b q = F16.simpleRoot q := by
      change Finsupp.basisSingleOne q = Finsupp.single q 1
      rw [Finsupp.coe_basisSingleOne]
    change LinearMap.toMatrix b b _ p q = _
    rw [LinearMap.toMatrix_apply, hb]
    rfl
  have hdiag : A i i = -1 := by
    rw [entry, F16.Glue.geometricRepresentation_simple_simpleRoot]
    simp [F16.Glue.simpleRoot_apply_self]
  have hrows (p q : B) (hp : p ≠ i) : A p q = (1 : Matrix B B ℝ) p q := by
    rw [entry, F16.Glue.geometricRepresentation_simple_apply]
    simp [F16.simpleRoot, Finsupp.single_apply, Matrix.one_apply, hp, eq_comm]
  have hupdate : A = (1 : Matrix B B ℝ).updateRow i
      (∑ k : B, (A i k) • (1 : Matrix B B ℝ) k) := by
    ext p q
    by_cases hp : p = i
    · subst p
      rw [Matrix.updateRow_self]
      simp [Finset.sum_apply, Pi.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite]
    · rw [Matrix.updateRow_ne hp]
      exact hrows p q hp
  calc
    _ = A.det := (LinearMap.det_toMatrix b _).symm
    _ = A i i • (1 : Matrix B B ℝ).det :=
      (congrArg Matrix.det hupdate).trans (Matrix.det_updateRow_sum 1 i (A i))
    _ = -1 := by rw [Matrix.det_one, smul_eq_mul, mul_one, hdiag]

theorem det_reflLen {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) :
    LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs u) =
      (-1 : ℝ) ^ PRINTBR.reflLen cs u := by
  obtain ⟨l, hlen, hmem, hprod⟩ := F9.Carter.exists_list_reflLength cs u
  change l.length = PRINTBR.reflLen cs u at hlen
  let d : W →* ℝ := LinearMap.det.comp (F16.CoxeterSystem.geometricRepresentation cs)
  have hd (t : W) (ht : cs.IsReflection t) : d t = -1 := by
    obtain ⟨g, i, rfl⟩ := ht
    have hs : d (cs.simple i) = -1 := det_simple cs i
    have hg : d g * d g⁻¹ = 1 := by rw [← map_mul]; simp
    calc
      d (g * cs.simple i * g⁻¹) = d (cs.simple i) * (d g * d g⁻¹) := by
        simp only [map_mul]
        ring
      _ = -1 := by rw [hg, mul_one, hs]
  change d u = _
  rw [← hlen, ← hprod]
  clear hlen hprod
  induction l with
  | nil => simp
  | cons t l ih =>
    have hl : ∀ x ∈ l, cs.IsReflection x := fun x hx => hmem x (List.mem_cons_of_mem t hx)
    rw [List.prod_cons, map_mul, hd t (hmem t (by simp)), ih hl, List.length_cons, pow_succ']

end HXP4RMKAux

theorem P4RMK.unitProof_P4RMK : P4RMK.UNIT_P4RMK := by
  refine ⟨fun r _ => HXP4RMKAux.det_gramA r, fun k r _ => HXP4RMKAux.blockGramA k r,
    HXP4RMKAux.invariants_conj, ?_⟩
  intro B W _ M _ _ cs u
  exact HXP4RMKAux.det_reflLen cs u
