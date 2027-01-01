/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base079.Main
public import Library.Base080.Opt77
public import Library.Steps.L73areax
public import Library.Steps.L73winx

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- ===== FoldA (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## Rotation of the polygon -/

/-- the rotation x -> x + c of Z/L on the representatives 0, ..., L-1 -/
def rot (L c x : ℕ) : ℕ := if x + c < L then x + c else x + c - L

def rotE (L c : ℕ) (e : Edge) : Edge := edge (rot L c e.1) (rot L c e.2)

theorem rot_lt {L c x : ℕ} (hc : c ≤ L) (hx : x < L) : rot L c x < L := by
  unfold rot; split_ifs <;> omega

theorem rot_inj {L c x y : ℕ} (hc : c ≤ L) (hx : x < L) (hy : y < L) (h : rot L c x = rot L c y) : x = y := by
  unfold rot at h; split_ifs at h <;> omega

theorem arc_rot {L c a b x : ℕ} (hc : c ≤ L) (ha : a < L) (hb : b < L) (hx : x < L) :
    Arc (rot L c a) (rot L c b) (rot L c x) ↔ Arc a b x := by
  unfold Arc rot
  split_ifs <;> omega

theorem shearAt_rot {L c a k b l x y : ℕ} (hc : c ≤ L) (ha : a < L) (hk : k < L) (hb : b < L)
    (hl : l < L) (hx : x < L) (hy : y < L) :
    shearAt (rot L c a) (rot L c k) (rot L c b) (rot L c l) (rot L c x) (rot L c y) = shearAt a k b l x y := by
  classical
  unfold shearAt
  simp only [arc_rot hc ha hk hx, arc_rot hc ha hk hy, arc_rot hc hb hl hx, arc_rot hc hb hl hy,
    arc_rot hc hk hb hx, arc_rot hc hk hb hy, arc_rot hc hl ha hx, arc_rot hc hl ha hy]

theorem shearAt_swap (a k b l x y : ℕ) : shearAt b l a k x y = shearAt a k b l x y := by
  classical
  unfold shearAt
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => ite_cond_congr (propext ?_)) <;> tauto

theorem edge_fst_snd (x y : ℕ) : ((edge x y).1 = x ∧ (edge x y).2 = y ∧ x ≤ y) ∨
    ((edge x y).1 = y ∧ (edge x y).2 = x ∧ y ≤ x) := by
  rcases le_total x y with h | h
  · left; rw [edge_of_le h]; exact ⟨rfl, rfl, h⟩
  · right; rw [edge_of_ge h]; exact ⟨rfl, rfl, h⟩

theorem rotE_edge (L c x y : ℕ) : rotE L c (edge x y) = edge (rot L c x) (rot L c y) := by
  unfold rotE
  rcases edge_fst_snd x y with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2]
  exact edge_comm _ _

/-- the rotated chord carries the rotated third vertex -/
theorem third_rot {n c : ℕ} (hc : c ≤ n+3) {C C' : Triangulation n}
    (hH : ∀ e, C.Has e → C'.Has (rotE (n+3) c e)) {e : Edge} (he1 : e.1 < n+3) (he2 : e.2 < n+3) {u : ℕ}
    (h : C.Third e u) : C'.Third (rotE (n+3) c e) (rot (n+3) c u) := by
  obtain ⟨hu, h1, h2, h3, h4⟩ := h
  have hu' : u < n+3 := by omega
  have a1 : rot (n+3) c u ≠ rot (n+3) c e.1 := fun h => h1 (rot_inj hc hu' he1 h)
  have a2 : rot (n+3) c u ≠ rot (n+3) c e.2 := fun h => h2 (rot_inj hc hu' he2 h)
  have b1 := hH _ h3
  have b2 := hH _ h4
  rw [rotE_edge] at b1 b2
  have b3 := rot_lt hc hu'
  unfold rotE
  rcases edge_fst_snd (rot (n+3) c e.1) (rot (n+3) c e.2) with ⟨g1, g2, _⟩ | ⟨g1, g2, _⟩
  · refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [g1]; exact a1
    · rw [g2]; exact a2
    · rw [g1]; exact b1
    · rw [g2]; exact b2
  · refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [g1]; exact a2
    · rw [g2]; exact a1
    · rw [g1]; exact b2
    · rw [g2]; exact b1

theorem shear_rot {n c : ℕ} (hc : c ≤ n+3) {C C' : Triangulation n}
    (hH : ∀ e, C.Has e → C'.Has (rotE (n+3) c e)) {r r' : Fin n}
    (hr : C'.diag r' = rotE (n+3) c (C.diag r)) {b : Edge} (hb1 : b.1 < n+3) (hb2 : b.2 < n+3) :
    shearEdge C' r' (rotE (n+3) c b) = shearEdge C r b := by
  have hI := inside_diag C r
  have hO := outside_diag C r
  have hin := C.internal r
  have hI' := inside_diag C' r'
  have hO' := outside_diag C' r'
  have hin' := C'.internal r'
  unfold shearEdge
  dsimp only at hI hO hI' hO' ⊢
  rw [hr] at hI' hO' hin' ⊢
  set k := inside C (C.diag r) with hk
  set l := outside C (C.diag r) with hl
  set k' := inside C' (rotE (n+3) c (C.diag r)) with hk'
  set l' := outside C' (rotE (n+3) c (C.diag r)) with hl'
  unfold Internal at hin
  have e1 : (C.diag r).1 < n+3 := by omega
  have e2 : (C.diag r).2 < n+3 := by omega
  have kb : k < n+3 := by have := hI.2.2.1; omega
  have lb : l < n+3 := by have := hO.2.1; omega
  have tk := third_rot hc hH e1 e2 hI.2.2
  have tl := third_rot hc hH e1 e2 hO.2
  have hab : (rotE (n+3) c (C.diag r)).1 < (rotE (n+3) c (C.diag r)).2 := by
    unfold Internal at hin'; omega
  -- the chord as a pair
  have hS : shearAt (rot (n+3) c (C.diag r).1) (rot (n+3) c k) (rot (n+3) c (C.diag r).2) (rot (n+3) c l)
      (rotE (n+3) c b).1 (rotE (n+3) c b).2 = shearAt (C.diag r).1 k (C.diag r).2 l b.1 b.2 := by
    unfold rotE
    rw [shearAt_edge, shearAt_rot hc e1 kb e2 lb hb1 hb2]
  have hki := hI.1
  have hki2 := hI.2.1
  have hlo := hO.1
  rcases edge_fst_snd (rot (n+3) c (C.diag r).1) (rot (n+3) c (C.diag r).2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · have g1' : (rotE (n+3) c (C.diag r)).1 = rot (n+3) c (C.diag r).1 := g1
    have g2' : (rotE (n+3) c (C.diag r)).2 = rot (n+3) c (C.diag r).2 := g2
    have q1 : k' = rot (n+3) c k := by
      refine C'.inner_unique hI' ⟨?_, ?_, tk⟩
      · rw [g1']; rw [g1', g2'] at hab; unfold rot at hab ⊢; split_ifs at hab ⊢ <;> omega
      · rw [g2']; rw [g1', g2'] at hab; unfold rot at hab ⊢; split_ifs at hab ⊢ <;> omega
    have q2 : l' = rot (n+3) c l := by
      refine C'.outer_unique hab hO' ⟨?_, tl⟩
      rw [g1', g2']; rw [g1', g2'] at hab; unfold rot at hab ⊢; split_ifs at hab ⊢ <;> omega
    rw [q1, q2, g1', g2', hS]
  · have g1' : (rotE (n+3) c (C.diag r)).1 = rot (n+3) c (C.diag r).2 := g1
    have g2' : (rotE (n+3) c (C.diag r)).2 = rot (n+3) c (C.diag r).1 := g2
    have q1 : k' = rot (n+3) c l := by
      refine C'.inner_unique hI' ⟨?_, ?_, tl⟩
      · rw [g1']; rw [g1', g2'] at hab; unfold rot at hab ⊢; split_ifs at hab ⊢ <;> omega
      · rw [g2']; rw [g1', g2'] at hab; unfold rot at hab ⊢; split_ifs at hab ⊢ <;> omega
    have q2 : l' = rot (n+3) c k := by
      refine C'.outer_unique hab hO' ⟨?_, tk⟩
      rw [g1', g2']; rw [g1', g2'] at hab; unfold rot at hab ⊢; split_ifs at hab ⊢ <;> omega
    rw [q1, q2, g1', g2', shearAt_swap, hS]

theorem side_rot {n c : ℕ} (hc : c ≤ n+3) {e : Edge} (h : Side (n+2) e) (hlt : e.1 < e.2) :
    Side (n+2) (rotE (n+3) c e) := by
  unfold rotE
  rcases edge_fst_snd (rot (n+3) c e.1) (rot (n+3) c e.2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
    unfold Side at h ⊢ <;> rw [g1, g2] <;> unfold rot at g3 ⊢ <;> split_ifs at g3 ⊢ <;> omega

theorem internal_rot {n c : ℕ} (hc : c ≤ n+3) {e : Edge} (h : Internal (n+2) e) :
    Internal (n+2) (rotE (n+3) c e) := by
  unfold rotE
  rcases edge_fst_snd (rot (n+3) c e.1) (rot (n+3) c e.2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
    unfold Internal at h ⊢ <;> rw [g1, g2] <;> unfold rot at g3 ⊢ <;> split_ifs at g3 ⊢ <;> omega

theorem rotE_inj {n c : ℕ} (hc : c ≤ n+3) {e f : Edge} (he : e.1 < e.2 ∧ e.2 < n+3) (hf : f.1 < f.2 ∧ f.2 < n+3)
    (h : rotE (n+3) c e = rotE (n+3) c f) : e = f := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold rotE at h1 h2
  rcases edge_fst_snd (rot (n+3) c e.1) (rot (n+3) c e.2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
    rcases edge_fst_snd (rot (n+3) c f.1) (rot (n+3) c f.2) with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ <;>
    rw [g1, k1] at h1 <;> rw [g2, k2] at h2
  · exact Prod.ext (rot_inj hc (by omega) (by omega) h1) (rot_inj hc (by omega) (by omega) h2)
  · have a := rot_inj hc (by omega) (by omega) h1
    have b := rot_inj hc (by omega) (by omega) h2
    omega
  · have a := rot_inj hc (by omega) (by omega) h1
    have b := rot_inj hc (by omega) (by omega) h2
    omega
  · exact Prod.ext (rot_inj hc (by omega) (by omega) h2) (rot_inj hc (by omega) (by omega) h1)

theorem cross_rot {n c : ℕ} (hc : c ≤ n+3) {e f : Edge} (he : e.1 < e.2 ∧ e.2 < n+3) (hf : f.1 < f.2 ∧ f.2 < n+3)
    (h : Cross (rotE (n+3) c e) (rotE (n+3) c f)) : Cross e f := by
  unfold rotE at h
  unfold Cross at h ⊢
  rcases edge_fst_snd (rot (n+3) c e.1) (rot (n+3) c e.2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
    rcases edge_fst_snd (rot (n+3) c f.1) (rot (n+3) c f.2) with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ <;>
    rw [g1, g2, k1, k2] at h <;> unfold rot at h g3 k3 <;> split_ifs at h g3 k3 <;> omega

theorem Triangulation.diag_lt {n : ℕ} (T : Triangulation n) (r : Fin n) :
    (T.diag r).1 < (T.diag r).2 ∧ (T.diag r).2 < n+3 := by
  have h := T.internal r
  unfold Internal at h
  omega

/-- the rotated triangulation -/
def rotTri {n : ℕ} (c : ℕ) (hc : c ≤ n+3) (T : Triangulation n) : Triangulation n where
  diag r := rotE (n+3) c (T.diag r)
  injective_diag := fun r s h => T.injective_diag (rotE_inj hc (T.diag_lt r) (T.diag_lt s) h)
  internal := fun r => internal_rot hc (T.internal r)
  compatible := fun r s h => T.compatible r s (cross_rot hc (T.diag_lt r) (T.diag_lt s) h)

theorem rotTri_has {n c : ℕ} (hc : c ≤ n+3) (T : Triangulation n) {e : Edge} (h : T.Has e) :
    (rotTri c hc T).Has (rotE (n+3) c e) := by
  have ho := T.has_order h
  rcases h with h | ⟨r, rfl⟩
  · exact Or.inl (side_rot hc h ho.1)
  · exact Or.inr ⟨r, rfl⟩

/-- the central symmetry of the (n+3)-gon, n+3 = 2K, on chords -/
def opp (K : ℕ) (e : Edge) : Edge := rotE (2*K) K e

/-- centrally symmetric triangulation of the 2K-gon -/
def Sym (K : ℕ) {n : ℕ} (T : Triangulation n) : Prop := ∀ r, ∃ s, T.diag s = opp K (T.diag r)

theorem sym_has {K n : ℕ} (hK : n+3 = 2*K) {T : Triangulation n} (hT : Sym K T) {e : Edge} (h : T.Has e) :
    T.Has (rotE (n+3) K e) := by
  have ho := T.has_order h
  rcases h with h | ⟨r, rfl⟩
  · exact Or.inl (side_rot (by omega) h ho.1)
  · obtain ⟨s, hs⟩ := hT r
    refine Or.inr ⟨s, ?_⟩
    rw [hs, hK]; rfl

theorem shear_opp {K n : ℕ} (hK : n+3 = 2*K) {C : Triangulation n} (hC : Sym K C) {r r' : Fin n}
    (hr : C.diag r' = opp K (C.diag r)) {b : Edge} (hb1 : b.1 < n+3) (hb2 : b.2 < n+3) :
    shearEdge C r' (opp K b) = shearEdge C r b := by
  have h := shear_rot (c := K) (by omega) (fun e he => sym_has hK hC he) (r := r) (r' := r')
    (by rw [hr, hK]; rfl) hb1 hb2
  rw [hK] at h
  exact h

theorem opp_opp {K : ℕ} {e : Edge} (he : e.1 < e.2 ∧ e.2 < 2*K) : opp K (opp K e) = e := by
  unfold opp
  conv_lhs => rw [rotE]
  unfold rotE
  have hh : ∀ x, x < 2*K → rot (2*K) K (rot (2*K) K x) = x := by
    intro x hx; unfold rot; split_ifs <;> omega
  rcases edge_fst_snd (rot (2*K) K e.1) (rot (2*K) K e.2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;> rw [g1, g2, hh _ (by omega), hh _ (by omega)]
  · exact edge_of_le he.1.le
  · exact edge_of_ge he.1.le

theorem opp_lt {K : ℕ} {e : Edge} (he : e.1 < 2*K ∧ e.2 < 2*K) : (opp K e).1 < 2*K ∧ (opp K e).2 < 2*K := by
  have h1 := rot_lt (L := 2*K) (c := K) (by omega) he.1
  have h2 := rot_lt (L := 2*K) (c := K) (by omega) he.2
  unfold opp rotE
  rcases edge_fst_snd (rot (2*K) K e.1) (rot (2*K) K e.2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;> rw [g1, g2] <;> exact ⟨by assumption, by assumption⟩

end EarLimit

-- ===== FoldB (new) =====
namespace EarLimit

open scoped BigOperators Matrix

/-! ## Linear algebra -/

theorem det_two_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e1 e2 : κ ≃ ι) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ A : Matrix ι ι ℝ, (A.submatrix e1 e2).det = ε * A.det := by
  refine ⟨((Equiv.Perm.sign (e1.symm.trans e2) : ℤˣ) : ℤ), ?_, fun A => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (e1.symm.trans e2)) with h | h <;> simp [h]
  · have h : A.submatrix e1 e2 = (A.submatrix id (e1.symm.trans e2)).submatrix e1 e1 := by
      ext i j; simp
    rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_permute']

/-- products of two determinants do not see the enumerations -/
theorem det_mul_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e1 e2 : κ ≃ ι)
    (A B : Matrix ι ι ℝ) : (A.submatrix e1 e2).det * (B.submatrix e1 e2).det = A.det * B.det := by
  obtain ⟨ε, h, hA⟩ := det_two_equiv e1 e2
  rw [hA, hA]
  linear_combination (A.det * B.det) * h

theorem two_pivot {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (A : Matrix (κ ⊕ τ) (κ ⊕ τ) ℝ) (E : Matrix κ τ ℝ) (X : Matrix τ τ ℝ)
    (h1 : ∀ r t, A (.inl r) (.inr t) = ∑ s, A (.inl r) (.inl s) * E s t)
    (h2 : ∀ u t, A (.inr u) (.inr t) - ∑ s, A (.inr u) (.inl s) * E s t = X u t) :
    A.det = (A.submatrix Sum.inl Sum.inl).det * X.det := by
  have h : A * Matrix.fromBlocks 1 (-E) 0 1 =
      Matrix.fromBlocks (A.submatrix Sum.inl Sum.inl) 0 (A.submatrix Sum.inr Sum.inl) X := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, h1]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← h2]; ring
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂] at hd
  simpa using hd

theorem fold_factor {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (A : Matrix (κ ⊕ τ) (κ ⊕ τ) ℝ) (E : Matrix τ κ ℝ) (α : τ → κ)
    (h : ∀ j t, A (.inr j) (.inl t) + ∑ u, A (.inr j) (.inr u) * E u t =
      A (.inl (α j)) (.inl t) + ∑ u, A (.inl (α j)) (.inr u) * E u t) :
    A.det = (Matrix.of fun s t => A (.inl s) (.inl t) + ∑ u, A (.inl s) (.inr u) * E u t).det *
      (Matrix.of fun j u => A (.inr j) (.inr u) - A (.inl (α j)) (.inr u)).det := by
  obtain ⟨F, hF⟩ : ∃ F : Matrix τ κ ℝ, ∀ j (v : κ → ℝ), ∑ x, F j x * v x = v (α j) :=
    ⟨Matrix.of fun j s => if s = α j then 1 else 0, fun j v => by simp⟩
  have hh : Matrix.fromBlocks 1 0 (-F) 1 * (A * Matrix.fromBlocks 1 0 E 1) =
      Matrix.fromBlocks (Matrix.of fun s t => A (.inl s) (.inl t) + ∑ u, A (.inl s) (.inr u) * E u t)
        (A.submatrix Sum.inl Sum.inr) 0 (Matrix.of fun j u => A (.inr j) (.inr u) - A (.inl (α j)) (.inr u)) := by
    have h0 : A * Matrix.fromBlocks 1 0 E 1 = Matrix.of (fun i => Sum.elim
        (fun t => A i (.inl t) + ∑ u, A i (.inr u) * E u t) (fun u => A i (.inr u))) := by
      ext i j
      rcases j with j | j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [h0]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · have h3 := h i j
      have h4 := hF i (fun x => A (.inl x) (.inl j) + ∑ u, A (.inl x) (.inr u) * E u j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.zero_apply]
      rw [h4]; linarith
    · have h4 := hF i (fun x => A (.inl x) (.inr j))
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [h4]; ring
  have hd := congrArg Matrix.det hh
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₁₂] at hd
  simpa using hd

end EarLimit

-- ===== FoldC (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## Centrally symmetric positions on the circle -/

/-- z m is half the angle of the m-th of the 4K points (P_x at m = 2x, Q_x at m = 2x+1); a step of 2K is a half turn -/
def SymSeq (K : ℕ) (z : ℕ → ℝ) : Prop := (∀ m, z m < z (m+1)) ∧ ∀ m, z (m + 2*K) = z m + Real.pi / 2

/-- the sine weight of a pair of chords; p, q are the half angles of the P and Q points -/
noncomputable def sdist (p q : ℕ → ℝ) (a b : Edge) : ℝ := |Real.sin (q b.1 + q b.2 - (p a.1 + p a.2))|

noncomputable def sw (z : ℕ → ℝ) : Edge → Edge → ℝ := sdist (fun x => z (2*x)) (fun x => z (2*x+1))

/-- the full-size form of the folded matrix: weight w on the symmetric part, weight 1 on the antisymmetric part -/
noncomputable def phi (K : ℕ) {n : ℕ} (C : Triangulation n) (w : Edge → Edge → ℝ) (r : Fin n) (e : Edge) : ℝ :=
  (shearEdge C r e : ℝ) * (w (C.diag r) e + 1) + (shearEdge C r (opp K e) : ℝ) * (w (C.diag r) e - 1)

noncomputable def PHI (K : ℕ) {n : ℕ} (C D : Triangulation n) (w : Edge → Edge → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r s => phi K C w r (D.diag s)

theorem abs_sin_add_pi (x : ℝ) : |Real.sin (x + Real.pi)| = |Real.sin x| := by rw [Real.sin_add_pi, abs_neg]

theorem abs_sin_sub_pi (x : ℝ) : |Real.sin (x - Real.pi)| = |Real.sin x| := by rw [Real.sin_sub_pi, abs_neg]

theorem half_shift {K : ℕ} {q : ℕ → ℝ} (hq : ∀ x, q (x+K) = q x + Real.pi/2) {x : ℕ} (hx : x < 2*K) :
    q (rot (2*K) K x) = q x + Real.pi/2 ∨ q (rot (2*K) K x) = q x - Real.pi/2 := by
  unfold rot
  split_ifs with h
  · exact Or.inl (hq x)
  · right
    have := hq (x + K - 2*K)
    rw [show x + K - 2*K + K = x by omega] at this
    linarith

theorem opp_sum (q : ℕ → ℝ) (K : ℕ) (e : Edge) :
    q (opp K e).1 + q (opp K e).2 = q (rot (2*K) K e.1) + q (rot (2*K) K e.2) := by
  unfold opp rotE
  rcases edge_fst_snd (rot (2*K) K e.1) (rot (2*K) K e.2) with ⟨g1, g2, _⟩ | ⟨g1, g2, _⟩ <;> rw [g1, g2]
  ring

theorem sdist_opp_right {K : ℕ} {p q : ℕ → ℝ} (hq : ∀ x, q (x+K) = q x + Real.pi/2) (a : Edge) {b : Edge}
    (h1 : b.1 < 2*K) (h2 : b.2 < 2*K) : sdist p q a (opp K b) = sdist p q a b := by
  unfold sdist
  rw [opp_sum]
  rcases half_shift hq h1 with e1 | e1 <;> rcases half_shift hq h2 with e2 | e2 <;> rw [e1, e2]
  · rw [← abs_sin_add_pi (q b.1 + q b.2 - (p a.1 + p a.2))]; congr 2; ring
  · congr 2; ring
  · congr 2; ring
  · rw [← abs_sin_sub_pi (q b.1 + q b.2 - (p a.1 + p a.2))]; congr 2; ring

theorem sdist_opp_left {K : ℕ} {p q : ℕ → ℝ} (hp : ∀ x, p (x+K) = p x + Real.pi/2) {a : Edge} (b : Edge)
    (h1 : a.1 < 2*K) (h2 : a.2 < 2*K) : sdist p q (opp K a) b = sdist p q a b := by
  unfold sdist
  rw [opp_sum]
  rcases half_shift hp h1 with e1 | e1 <;> rcases half_shift hp h2 with e2 | e2 <;> rw [e1, e2]
  · rw [← abs_sin_sub_pi (q b.1 + q b.2 - (p a.1 + p a.2))]; congr 2; ring
  · congr 2; ring
  · congr 2; ring
  · rw [← abs_sin_add_pi (q b.1 + q b.2 - (p a.1 + p a.2))]; congr 2; ring

theorem SymSeq.lt {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) {i j : ℕ} (hij : i < j) : z i < z j :=
  strictMono_nat_of_lt_succ h.1 hij

theorem SymSeq.turn {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) (m : ℕ) : z (m + 4*K) = z m + Real.pi := by
  have h1 := h.2 m
  have h2 := h.2 (m + 2*K)
  rw [show m + 2*K + 2*K = m + 4*K by ring] at h2
  linarith

theorem SymSeq.lt_pi {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) {i j : ℕ} (hij : j < i + 4*K) : z j < z i + Real.pi := by
  rw [← h.turn i]; exact h.lt hij

theorem SymSeq.p {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) (x : ℕ) : z (2*(x+K)) = z (2*x) + Real.pi/2 := by
  rw [show 2*(x+K) = 2*x + 2*K by ring]; exact h.2 _

theorem SymSeq.q {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) (x : ℕ) : z (2*(x+K)+1) = z (2*x+1) + Real.pi/2 := by
  rw [show 2*(x+K)+1 = 2*x+1 + 2*K by ring]; exact h.2 _

theorem sym_convex {K n : ℕ} (hK : n+3 = 2*K) {z : ℕ → ℝ} (h : SymSeq K z) :
    StrictAltConvex n (fun x => circ (2 * z (2*x))) (fun x => circ (2 * z (2*x+1))) := by
  have hm : ∀ k, merged (fun x => circ (2 * z (2*x))) (fun x => circ (2 * z (2*x+1))) k = circ (2 * z k) := by
    intro k
    unfold merged
    split_ifs with h
    · simp only; rw [show 2 * (k/2) = k by omega]
    · simp only; rw [show 2 * (k/2) + 1 = k by omega]
  have key : ∀ i j : ℕ, i < j → j < 2*(n+3) → 0 < Real.sin (z j - z i) := by
    intro i j hij hj
    have a1 := h.lt hij
    have a2 := h.lt_pi (i := i) (j := j) (by omega)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  intro i j k hij hjk hk
  rw [hm, hm, hm, circ_orient]
  exact mul_pos (by norm_num) (mul_pos (key i j hij (by omega)) (mul_pos (key j k hjk hk) (key i k (by omega) hk)))

theorem sw_nonsingular {K n : ℕ} (hK : n+3 = 2*K) (C D : Triangulation n) {z : ℕ → ℝ} (h : SymSeq K z) :
    (shWeighted C D (sw z)).det ≠ 0 := by
  refine scaled_ne C D _ (sw z)
    (fun r => 4 * |Real.sin (z (2*(C.diag r).2) - z (2*(C.diag r).1))|)
    (fun t => |Real.sin (z (2*(D.diag t).2+1) - z (2*(D.diag t).1+1))|)
    (fun r t => ?_) (area_nonsingular C D (sym_convex hK h))
  simp only [areaW, sw, sdist]
  rw [circ_cross, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), ← sub_sub]
  ring

/-- the involution of the indices of a centrally symmetric triangulation -/
theorem sym_invol {K n : ℕ} (hK : n+3 = 2*K) {T : Triangulation n} (hT : Sym K T) :
    ∃ s : Equiv.Perm (Fin n), (∀ r, T.diag (s r) = opp K (T.diag r)) ∧ ∀ r, s (s r) = r := by
  choose f hf using hT
  have hi : ∀ r, f (f r) = r := fun r => T.injective_diag (by
    rw [hf, hf, opp_opp]; have := T.diag_lt r; omega)
  exact ⟨⟨f, f, hi, hi⟩, hf, hi⟩

theorem diag_bd {K n : ℕ} (hK : n+3 = 2*K) (T : Triangulation n) (r : Fin n) :
    (T.diag r).1 < 2*K ∧ (T.diag r).2 < 2*K := by
  have := T.diag_lt r; omega

theorem PHI_nonsingular {K n : ℕ} (hK : n+3 = 2*K) {C D : Triangulation n} (hC : Sym K C) (hD : Sym K D)
    {z : ℕ → ℝ} (h : SymSeq K z) : (PHI K C D (sw z)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨lam, hne, hlam⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨sC, hsC, hC2⟩ := sym_invol hK hC
  obtain ⟨sD, hsD, hD2⟩ := sym_invol hK hD
  have wR : ∀ r b, sw z (C.diag r) (D.diag (sD b)) = sw z (C.diag r) (D.diag b) := fun r b => by
    rw [hsD]; exact sdist_opp_right h.q _ (diag_bd hK D b).1 (diag_bd hK D b).2
  have wL : ∀ r b, sw z (C.diag (sC r)) (D.diag b) = sw z (C.diag r) (D.diag b) := fun r b => by
    rw [hsC]; exact sdist_opp_left h.p _ (diag_bd hK C r).1 (diag_bd hK C r).2
  have hsh : ∀ r b, shear C D (sC r) (sD b) = shear C D r b := fun r b => by
    unfold shear
    rw [hsD]
    have hb := diag_bd hK D b
    exact shear_opp hK hC (hsC r) (by omega) (by omega)
  let A : Fin n → ℝ := fun r => ∑ b, (shear C D r b : ℝ) * sw z (C.diag r) (D.diag b) * (lam b + lam (sD b))
  let B : Fin n → ℝ := fun r => ∑ b, (shear C D r b : ℝ) * (lam b - lam (sD b))
  have hsum : ∀ r, A r + B r = 0 := by
    intro r
    have h0 := congrFun hlam r
    simp only [Matrix.mulVec, dotProduct, PHI, phi, Pi.zero_apply] at h0
    have h1 : ∑ b, (shearEdge C r (opp K (D.diag b)) : ℝ) * (sw z (C.diag r) (D.diag b) - 1) * lam b =
        ∑ b, (shear C D r b : ℝ) * (sw z (C.diag r) (D.diag b) - 1) * lam (sD b) := by
      rw [← Equiv.sum_comp sD]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [wR, ← hsD, hD2]; rfl
    have h2 : A r + B r = ∑ b, (shear C D r b : ℝ) * (sw z (C.diag r) (D.diag b) + 1) * lam b +
        ∑ b, (shear C D r b : ℝ) * (sw z (C.diag r) (D.diag b) - 1) * lam (sD b) := by
      simp only [A, B, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h2, ← h1, ← Finset.sum_add_distrib, ← h0]
    exact Finset.sum_congr rfl fun b _ => by simp only [shear]; ring
  have hA : ∀ r, A (sC r) = A r := by
    intro r
    simp only [A]
    rw [← Equiv.sum_comp sD]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsh, wL, wR, hD2]; ring
  have hB : ∀ r, B (sC r) = - B r := by
    intro r
    simp only [B]
    rw [← Equiv.sum_comp sD, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsh, hD2]; ring
  have hA0 : ∀ r, A r = 0 := fun r => by
    have h1 := hsum r
    have h2 := hsum (sC r)
    rw [hA, hB] at h2; linarith
  have hB0 : ∀ r, B r = 0 := fun r => by
    have h1 := hsum r
    rw [hA0 r] at h1; linarith
  have e1 : (fun b => lam b + lam (sD b)) = 0 := by
    by_contra hx
    exact sw_nonsingular hK C D h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hx, by
      ext r
      simpa only [Matrix.mulVec, dotProduct, shWeighted, Pi.zero_apply] using hA0 r⟩)
  have e2 : (fun b => lam b - lam (sD b)) = 0 := by
    by_contra hx
    have hd : ((shear C D).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      have := shear_det_ne C D
      rwa [show ((shear C D).det : ℝ) = ((shear C D).map (Int.cast : ℤ → ℝ)).det from
        (Int.castRingHom ℝ).map_det (shear C D)] at this
    exact hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hx, by
      ext r
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] using hB0 r⟩)
  apply hne
  ext b
  have h1 := congrFun e1 b
  have h2 := congrFun e2 b
  simp only [Pi.zero_apply] at h1 h2 ⊢
  linarith

end EarLimit

-- ===== FoldD (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## The double ear step -/

/-- the enumeration that skips the indices a and a.succAbove b -/
def skipF {n : ℕ} (a : Fin (n+1+1)) (b : Fin (n+1)) (r : Fin n) : Fin (n+1+1) := a.succAbove (b.succAbove r)

theorem skipF_ne {n : ℕ} (a : Fin (n+1+1)) (b : Fin (n+1)) (r : Fin n) :
    skipF a b r ≠ a ∧ skipF a b r ≠ a.succAbove b :=
  ⟨Fin.succAbove_ne _ _, fun h => Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h)⟩

theorem skipF_inj {n : ℕ} (a : Fin (n+1+1)) (b : Fin (n+1)) : Function.Injective (skipF a b) :=
  fun _ _ h => Fin.succAbove_right_injective (Fin.succAbove_right_injective h)

theorem skipF_surj {n : ℕ} {a : Fin (n+1+1)} {b : Fin (n+1)} {x : Fin (n+1+1)} (h1 : x ≠ a)
    (h2 : x ≠ a.succAbove b) : ∃ r, skipF a b r = x := by
  obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (x := y) (y := b) (fun h => h2 (by rw [← hy, h]))
  exact ⟨r, by unfold skipF; rw [hr, hy]⟩

theorem skipE {n : ℕ} (a : Fin (n+1+1)) (b : Fin (n+1)) :
    ∃ e : (Fin n ⊕ Fin 2) ≃ Fin (n+1+1), (∀ r, e (.inl r) = skipF a b r) ∧ e (.inr 0) = a ∧
      e (.inr 1) = a.succAbove b := by
  have hinj : Function.Injective (Sum.elim (skipF a b) ![a, a.succAbove b]) := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg _ (skipF_inj a b h)
    · exfalso
      fin_cases y
      · exact (skipF_ne a b x).1 h
      · exact (skipF_ne a b x).2 h
    · exfalso
      fin_cases x
      · exact (skipF_ne a b y).1 h.symm
      · exact (skipF_ne a b y).2 h.symm
    · fin_cases x <;> fin_cases y
      · rfl
      · exact absurd h.symm (Fin.succAbove_ne _ _)
      · exact absurd h (Fin.succAbove_ne _ _)
      · rfl
  refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩), ?_, ?_, ?_⟩
  · intro r; rfl
  · rfl
  · rfl

/-- the double collapse at i and i + K + 1 -/
def col2 (K i : ℕ) (e : Edge) : Edge := collapseEdge i (collapseEdge (i+(K+1)) e)

theorem col2_opp {K i : ℕ} (hi : 0 < i) (hiK : i < K) {e : Edge} (h1 : e.1 < 2*(K+1)) (h2 : e.2 < 2*(K+1)) :
    col2 K i (opp (K+1) e) = opp K (col2 K i e) := by
  have key : ∀ x, x < 2*(K+1) → collapse i (collapse (i+(K+1)) (rot (2*(K+1)) (K+1) x)) =
      rot (2*K) K (collapse i (collapse (i+(K+1)) x)) := by
    intro x hx
    unfold collapse rot
    split_ifs <;> omega
  unfold col2 opp
  conv_lhs => rw [rotE]
  rw [collapse_edge, collapse_edge, key _ h1, key _ h2]
  rfl

theorem opp_edge (K x y : ℕ) : opp K (edge x y) = edge (rot (2*K) K x) (rot (2*K) K y) := rotE_edge _ _ _ _

theorem contract_has {n i u : ℕ} {D : Triangulation (n+1)} (p : Pivot D i u) (hi : 0 < i) (him : i < n+3)
    (hu : u < i-1 ∨ i < u) (ht : D.Third (i-1,i) u) {e : Edge} (he : D.Has e) (hne : e ≠ (i-1,i)) :
    (p.contract hi him hu ht).Has (collapseEdge i e) := by
  rcases he with he | ⟨r, rfl⟩
  · exact Or.inl (collapse_side hi him he hne)
  · by_cases hr : r = p.col
    · subst hr
      rcases p.dropped hi him hu with h | ⟨s, hs, h⟩
      · exact Or.inl h
      · obtain ⟨t, ht'⟩ := Fin.exists_succAbove_eq hs
        exact Or.inr ⟨t, by change collapseEdge i (D.diag (p.col.succAbove t)) = _; rw [ht', h]⟩
    · obtain ⟨t, ht'⟩ := Fin.exists_succAbove_eq hr
      exact Or.inr ⟨t, by change collapseEdge i (D.diag (p.col.succAbove t)) = _; rw [ht']⟩

theorem edge_eq_iff {a b c d : ℕ} : edge a b = edge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold edge
  rw [Prod.mk.injEq]
  omega

/-- the hypotheses on the weights W (of rank n+2) and W' (of rank n) -/
structure StepW (K i U : ℕ) (W W' : Edge → Edge → ℝ) (d : ℝ) : Prop where
  hi : ∀ a u, W a (edge (i-1) u) = W a (edge i u)
  hI : ∀ a u, W a (edge (i+(K+1)-1) u) = W a (edge (i+(K+1)) u)
  right : ∀ a b : Edge, b.1 < 2*(K+1) → b.2 < 2*(K+1) → W a (opp (K+1) b) = W a b
  left : ∀ a b : Edge, a.1 < 2*(K+1) → a.2 < 2*(K+1) → W (opp (K+1) a) b = W a b
  down : ∀ a b : Edge, a.1 < 2*(K+1) → a.2 < 2*(K+1) → b.1 < 2*(K+1) → b.2 < 2*(K+1) →
    a.1 ≠ i → a.2 ≠ i → a.1 ≠ i+(K+1) → a.2 ≠ i+(K+1) → W a b = W' (col2 K i a) (col2 K i b)
  ear : W (earEdge i) (edge i U) = d

theorem phi_side {K n : ℕ} (hK : n+3 = 2*K) (C : Triangulation n) (w : Edge → Edge → ℝ) (r : Fin n) {e : Edge}
    (he : Side (n+2) e) (hlt : e.1 < e.2) : phi K C w r e = 0 := by
  have h2 : Side (n+2) (opp K e) := by
    have := side_rot (n := n) (c := K) (by omega) he hlt
    rw [hK] at this; exact this
  unfold phi
  rw [shearEdge_side C r he, shearEdge_side C r h2]; simp

theorem ear_step {n K i : ℕ} (hK : n+3 = 2*K) (hi : 0 < i) (hiK : i < K) {C D : Triangulation (n+1+1)}
    (hC : Sym (K+1) C) (hD : Sym (K+1) D) {a a' : Fin (n+1+1)} (ha : C.diag a = earEdge i)
    (ha' : C.diag a' = earEdge (i+(K+1))) :
    ∃ C2 D2 : Triangulation n, Sym K C2 ∧ Sym K D2 ∧ ∃ U, U < 2*(K+1) ∧ (U < i-1 ∨ i < U) ∧
      ∀ W W' d, StepW K i U W W' d →
        (PHI (K+1) C D W).det * (PHI (K+1) C D (fun _ _ => 1)).det =
          16 * d * ((PHI K C2 D2 W').det * (PHI K C2 D2 (fun _ _ => 1)).det) := by
  classical
  have hK1 : n+1+1+3 = 2*(K+1) := by omega
  set I := i+(K+1) with hIdef
  have hEI : Ear C I a' := ⟨by omega, by omega, ha'⟩
  have hEi : Ear C i a := ⟨by omega, by omega, ha⟩
  have haa : a ≠ a' := by
    intro h; rw [h, ha'] at ha
    have := congrArg Prod.snd ha
    simp only [earEdge] at this; omega
  -- the C side
  obtain ⟨a1, ha1⟩ := Fin.exists_succAbove_eq haa
  have hE1 : Ear (clip hEI) i a1 := by
    refine ⟨by omega, by omega, ?_⟩
    change collapseEdge I (C.diag (a'.succAbove a1)) = _
    rw [ha1, ha]
    unfold collapseEdge earEdge collapse
    ext <;> simp only <;> split_ifs <;> omega
  let C2 := clip hE1
  have hC2d : ∀ r, C2.diag r = col2 K i (C.diag (skipF a' a1 r)) := fun r => rfl
  have hC2s : ∀ r b, shearEdge C2 r (col2 K i b) = shearEdge C (skipF a' a1 r) b := fun r b => by
    change shearEdge (clip hE1) r (collapseEdge i (collapseEdge I b)) = _
    rw [clip_shear hE1, clip_shear hEI]; rfl
  -- the D side
  have hbt := boundary_third D (i := I) (by omega) (by omega)
  set U' := outside D (I-1, I) with hU'
  obtain ⟨hu, ht⟩ := hbt
  have hUb : U' < 2*(K+1) := by have := ht.1; omega
  have r1 : rot (2*(K+1)) (K+1) (I-1) = i-1 := by unfold rot; split_ifs <;> omega
  have r2 : rot (2*(K+1)) (K+1) I = i := by unfold rot; split_ifs <;> omega
  set U := rot (2*(K+1)) (K+1) U' with hU
  have hUlt : U < 2*(K+1) := rot_lt (by omega) hUb
  have hUU : (U' < K+1 ∧ U = U' + (K+1)) ∨ (K+1 ≤ U' ∧ U = U' - (K+1)) := by
    rw [hU]; unfold rot; split_ifs <;> omega
  have o1 : opp (K+1) (edge (I-1) U') = edge (i-1) U := by rw [opp_edge, r1]
  have o2 : opp (K+1) (edge I U') = edge i U := by rw [opp_edge, r2]
  have ht0 : D.Third (i-1, i) U := by
    have h := third_rot (c := K+1) (by omega) (fun e he => sym_has hK1 hD he) (e := (I-1, I))
      (by simp only; omega) (by simp only; omega) ht
    rw [hK1] at h
    have e1 : rotE (2*(K+1)) (K+1) (I-1, I) = (i-1, i) := by
      unfold rotE; simp only; rw [r1, r2]; exact edge_of_le (by omega)
    rw [e1] at h; exact h
  have hu0 : U < i-1 ∨ i < U := by
    have h1 := ht0.2.1
    have h2 := ht0.2.2.1
    simp only at h1 h2; omega
  -- a pivot that is not a diameter
  obtain ⟨v, hv⟩ : ∃ v : Pivot D I U', opp (K+1) (D.diag v.col) ≠ D.diag v.col := by
    have hh1 : D.Has (edge (I-1) U') := ht.2.2.2.1
    have hh2 : D.Has (edge I U') := ht.2.2.2.2
    have g1 : U' ≠ i-1 → ∀ b, D.diag b = edge (I-1) U' → opp (K+1) (D.diag b) ≠ D.diag b := by
      intro h b hb h'
      rw [hb, o1, edge_eq_iff] at h'; omega
    have g2 : U' ≠ i → ∀ b, D.diag b = edge I U' → opp (K+1) (D.diag b) ≠ D.diag b := by
      intro h b hb h'
      rw [hb, o2, edge_eq_iff] at h'; omega
    by_cases c1 : U' = i-1
    · rcases hh2 with h | ⟨b, hb⟩
      · exfalso; rw [c1] at h; unfold Side edge at h; omega
      · exact ⟨⟨b, _, -1, Or.inr ⟨hb, rfl, rfl⟩, hh1⟩, g2 (by omega) b hb⟩
    · by_cases c2 : U' = i
      · rcases hh1 with h | ⟨b, hb⟩
        · exfalso; rw [c2] at h; unfold Side edge at h; omega
        · exact ⟨⟨b, _, 1, Or.inl ⟨hb, rfl, rfl⟩, hh2⟩, g1 c1 b hb⟩
      · obtain ⟨v⟩ := exists_pivot (by omega) (by omega) hu ht
        refine ⟨v, ?_⟩
        rcases v.orientation with ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact g1 c1 _ h
        · exact g2 c2 _ h
  let b' := v.col
  obtain ⟨b, hb⟩ := hD b'
  have hbb : b ≠ b' := fun h => hv (by rw [← hb, h])
  obtain ⟨b1, hb1⟩ := Fin.exists_succAbove_eq hbb
  let D1 := v.contract (by omega) (by omega) hu ht
  have hD1 : ∀ e, D.Has e → e ≠ (I-1, I) → D1.Has (collapseEdge I e) := fun e he hne =>
    contract_has v (by omega) (by omega) hu ht he hne
  have c1 : collapse I (i-1) = i-1 := by unfold collapse; split_ifs <;> omega
  have c2 : collapse I i = i := by unfold collapse; split_ifs <;> omega
  have hu1 : collapse I U < i-1 ∨ i < collapse I U := by unfold collapse; split_ifs <;> omega
  have hs1 : D1.Has (edge (i-1) (collapse I U)) := by
    have := hD1 _ ht0.2.2.2.1 (by
      change edge (i-1) U ≠ _
      intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [edge] at h1 h2; omega)
    rw [collapse_edge] at this; change D1.Has (edge (collapse I (i-1)) _) at this; rwa [c1] at this
  have hs2 : D1.Has (edge i (collapse I U)) := by
    have := hD1 _ ht0.2.2.2.2 (by
      change edge i U ≠ _
      intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [edge] at h1 h2; omega)
    rw [collapse_edge] at this; change D1.Has (edge (collapse I i) _) at this; rwa [c2] at this
  have ht1 : D1.Third (i-1, i) (collapse I U) := by
    refine ⟨?_, ?_, ?_, hs1, hs2⟩
    · unfold collapse; split_ifs <;> omega
    · simp only; omega
    · simp only; omega
  have hD1b : D1.diag b1 = collapseEdge I (opp (K+1) (D.diag b')) := by
    change collapseEdge I (D.diag (b'.succAbove b1)) = _
    rw [hb1, hb]
  let w : Pivot D1 i (collapse I U) :=
    { col := b1
      other := collapseEdge I (opp (K+1) v.other)
      eps := v.eps
      orientation := by
        rcases v.orientation with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · left
          refine ⟨?_, ?_, h3⟩
          · rw [hD1b]; change collapseEdge I (opp (K+1) (D.diag v.col)) = _
            rw [h1, o1, collapse_edge, c1]
          · rw [h2, o2, collapse_edge, c2]
        · right
          refine ⟨?_, ?_, h3⟩
          · rw [hD1b]; change collapseEdge I (opp (K+1) (D.diag v.col)) = _
            rw [h1, o2, collapse_edge, c2]
          · rw [h2, o1, collapse_edge, c1]
      has_other := by
        rcases v.orientation with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [h2, o2, collapse_edge, c2]; exact hs2
        · rw [h2, o1, collapse_edge, c1]; exact hs1 }
  let D2 := w.contract (by omega) (by omega) hu1 ht1
  have hD2d : ∀ s, D2.diag s = col2 K i (D.diag (skipF b' b1 s)) := fun r => rfl
  have bdC := diag_bd hK1 C
  have bdD := diag_bd hK1 D
  have hoppa : opp (K+1) (earEdge i) = earEdge I := by
    have : earEdge i = edge (i-1) (i+1) := (edge_of_le (by omega)).symm
    rw [this, opp_edge]
    have e1 : rot (2*(K+1)) (K+1) (i-1) = I-1 := by unfold rot; split_ifs <;> omega
    have e2 : rot (2*(K+1)) (K+1) (i+1) = I+1 := by unfold rot; split_ifs <;> omega
    rw [e1, e2]; exact edge_of_le (by omega)
  have oo : ∀ (T : Triangulation (n+1+1)) r, opp (K+1) (opp (K+1) (T.diag r)) = T.diag r := fun T r =>
    opp_opp (by have := T.diag_lt r; omega)
  -- symmetry of the new pair
  have symm : ∀ (T : Triangulation (n+1+1)) (T2 : Triangulation n) (x' x : Fin (n+1+1)) (x1 : Fin (n+1)),
      Sym (K+1) T → x'.succAbove x1 = x → T.diag x = opp (K+1) (T.diag x') →
      (∀ r, T2.diag r = col2 K i (T.diag (skipF x' x1 r))) → Sym K T2 := by
    intro T T2 x' x x1 hT hx hxx hd r
    obtain ⟨s0, hs0⟩ := hT (skipF x' x1 r)
    obtain ⟨n1, n2⟩ := skipF_ne x' x1 r
    rw [hx] at n2
    have m1 : s0 ≠ x' := by
      intro h; apply n2; apply T.injective_diag
      rw [h] at hs0
      rw [hxx, hs0, oo]
    have m2 : s0 ≠ x'.succAbove x1 := by
      rw [hx]; intro h; apply n1; apply T.injective_diag
      rw [← oo T (skipF x' x1 r), ← hs0, h, hxx, oo]
    obtain ⟨s, hs⟩ := skipF_surj m1 m2
    refine ⟨s, ?_⟩
    have bd := diag_bd hK1 T (skipF x' x1 r)
    rw [hd, hd, hs, hs0, col2_opp hi hiK bd.1 bd.2]
  refine ⟨C2, D2, symm C C2 a' a a1 hC ha1 (by rw [ha, ha', ← hoppa, opp_opp (by simp only [earEdge]; omega)]) hC2d,
    symm D D2 b' b b1 hD hb1 hb hD2d, U, hUlt, hu0, ?_⟩
  obtain ⟨eC, eC1, eC2, eC3⟩ := skipE a' a1
  obtain ⟨eD, eD1, eD2, eD3⟩ := skipE b' b1
  rw [ha1] at eC3
  rw [hb1] at eD3
  have e1b : (edge (I-1) U').1 < 2*(K+1) ∧ (edge (I-1) U').2 < 2*(K+1) := by unfold edge; omega
  have e2b : (edge I U').1 < 2*(K+1) ∧ (edge I U').2 < 2*(K+1) := by unfold edge; omega
  have o3 : opp (K+1) (edge (i-1) U) = edge (I-1) U' := by
    rw [← o1, opp_opp]; have := D.has_order ht.2.2.2.1; change _ < _ ∧ _ at this; simp only at this; omega
  have o4 : opp (K+1) (edge i U) = edge I U' := by
    rw [← o2, opp_opp]; have := D.has_order ht.2.2.2.2; change _ < _ ∧ _ at this; simp only at this; omega
  have hveps : (v.eps : ℝ) * v.eps = 1 := by
    rcases v.orientation with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> norm_num
  -- one determinant
  have main : ∀ W W' d, StepW K i U W W' d →
      ((PHI (K+1) C D W).submatrix eC eD).det = (PHI K C2 D2 W').det * (4 * d) := by
    intro W W' d hW
    have wI : ∀ r, W (C.diag r) (edge I U') = W (C.diag r) (edge i U) := fun r => by
      rw [← o2, hW.right _ _ e2b.1 e2b.2]
    have wa : W (C.diag a) (edge i U) = d := by rw [ha]; exact hW.ear
    have wa' : W (C.diag a') (edge i U) = d := by
      rw [ha', ← hoppa, hW.left _ _ (by simp only [earEdge]; omega) (by simp only [earEdge]; omega)]; exact hW.ear
    have δ1 : ∀ r, (shearEdge C r (edge (I-1) U') : ℝ) - shearEdge C r (edge I U') = if r = a' then 1 else 0 := by
      intro r
      split_ifs with h
      · subst h; exact_mod_cast shearEdge_ear hEI hu
      · rw [shearEdge_off_ear hEI h]; simp
    have δ2 : ∀ r, (shearEdge C r (edge (i-1) U) : ℝ) - shearEdge C r (edge i U) = if r = a then 1 else 0 := by
      intro r
      split_ifs with h
      · subst h; exact_mod_cast shearEdge_ear hEi hu0
      · rw [shearEdge_off_ear hEi h]; simp
    have f1 : ∀ r, phi (K+1) C W r (edge (I-1) U') - phi (K+1) C W r (edge I U') =
        (if r = a' then 1 else 0) * (W (C.diag r) (edge i U) + 1) + (if r = a then 1 else 0) * (W (C.diag r) (edge i U) - 1) := by
      intro r
      rw [← δ1, ← δ2]; unfold phi
      rw [o1, o2, hW.hI, wI]; ring
    have f2 : ∀ r, phi (K+1) C W r (edge (i-1) U) - phi (K+1) C W r (edge i U) =
        (if r = a then 1 else 0) * (W (C.diag r) (edge i U) + 1) + (if r = a' then 1 else 0) * (W (C.diag r) (edge i U) - 1) := by
      intro r
      rw [← δ1, ← δ2]; unfold phi
      rw [o3, o4, hW.hi]; ring
    -- columns b', b against the other sides
    have g1 : ∀ r, phi (K+1) C W r (D.diag b') - phi (K+1) C W r v.other = v.eps *
        ((if r = a' then 1 else 0) * (W (C.diag r) (edge i U) + 1) + (if r = a then 1 else 0) * (W (C.diag r) (edge i U) - 1)) := by
      intro r
      rw [← f1]
      rcases v.orientation with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · change phi (K+1) C W r (D.diag v.col) - _ = _
        rw [h1, h2, h3]; push_cast; ring
      · change phi (K+1) C W r (D.diag v.col) - _ = _
        rw [h1, h2, h3]; push_cast; ring
    have g2 : ∀ r, phi (K+1) C W r (D.diag b) - phi (K+1) C W r (opp (K+1) v.other) = v.eps *
        ((if r = a then 1 else 0) * (W (C.diag r) (edge i U) + 1) + (if r = a' then 1 else 0) * (W (C.diag r) (edge i U) - 1)) := by
      intro r
      rw [← f2, hb]
      rcases v.orientation with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · change phi (K+1) C W r (opp (K+1) (D.diag v.col)) - _ = _
        rw [h1, h2, h3, o1, o2]; push_cast; ring
      · change phi (K+1) C W r (opp (K+1) (D.diag v.col)) - _ = _
        rw [h1, h2, h3, o1, o2]; push_cast; ring
    have other_col : ∀ o : Edge, D.Has o → o ≠ D.diag b' → o ≠ D.diag b →
        ∃ E : Fin n → ℝ, ∀ r, phi (K+1) C W r o = ∑ s, phi (K+1) C W r (D.diag (skipF b' b1 s)) * E s := by
      intro o ho n1 n2
      rcases ho with h | ⟨c, hc⟩
      · refine ⟨0, fun r => ?_⟩
        rw [phi_side hK1 C W r h (D.has_order (Or.inl h)).1]; simp
      · obtain ⟨s, hs⟩ := skipF_surj (a := b') (b := b1) (x := c) (fun h => n1 (by rw [← hc, h]))
          (fun h => n2 (by rw [← hc, h, hb1]))
        refine ⟨fun t => if t = s then 1 else 0, fun r => ?_⟩
        simp [hs, hc]
    have hoth : D.Has v.other := v.has_other
    have hoth' : D.Has (opp (K+1) v.other) := by
      have := sym_has hK1 hD hoth; rw [hK1] at this; exact this
    have q1 : v.other ≠ D.diag b' := v.other_ne (by omega) hu
    have q2 : v.other ≠ D.diag b := by
      rw [hb]; change _ ≠ opp (K+1) (D.diag v.col)
      rcases v.orientation with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · rw [h1, h2, o1]; intro h; rw [edge_eq_iff] at h; omega
      · rw [h1, h2, o2]; intro h; rw [edge_eq_iff] at h; omega
    have hoo : opp (K+1) (opp (K+1) v.other) = v.other := opp_opp (by have := D.has_order hoth; omega)
    have q3 : opp (K+1) v.other ≠ D.diag b' := fun h => q2 (by rw [hb, ← h, hoo])
    have q4 : opp (K+1) v.other ≠ D.diag b := fun h => q1 (by rw [← hoo, h, hb, oo])
    obtain ⟨E1, hE1'⟩ := other_col _ hoth q1 q2
    obtain ⟨E2, hE2'⟩ := other_col _ hoth' q3 q4
    rw [two_pivot _ (Matrix.of fun s t => ![E1 s, E2 s] t)
      (Matrix.of ![![v.eps * (d+1), v.eps * (d-1)], ![v.eps * (d-1), v.eps * (d+1)]])]
    · congr 1
      · congr 1
        ext r s
        simp only [Matrix.submatrix_apply, PHI, eC1, eD1]
        unfold phi
        have bd := bdD (skipF b' b1 s)
        have bc := bdC (skipF a' a1 r)
        have n1 := ear_diagonal_avoids hEI (skipF a' a1 r)
        have n2 := ear_diagonal_avoids hEi (skipF a' a1 r)
        rw [hD2d, hC2d, ← col2_opp hi hiK bd.1 bd.2, hC2s, hC2s,
          hW.down _ _ bc.1 bc.2 bd.1 bd.2 n2.1 n2.2 n1.1 n1.2]
      · rw [Matrix.det_fin_two]
        simp
        linear_combination (4 * d) * hveps
    · intro r t
      have hr := skipF_ne a' a1 r
      rw [ha1] at hr
      fin_cases t
      · have h := g1 (skipF a' a1 r)
        rw [hE1'] at h
        simp only [hr.1, hr.2, ite_false] at h
        simp [PHI, eC1, eD1, eD2]
        simp at h; linarith
      · have h := g2 (skipF a' a1 r)
        rw [hE2'] at h
        simp only [hr.1, hr.2, ite_false] at h
        simp [PHI, eC1, eD1, eD3]
        simp at h; linarith
    · have ha3 : a' ≠ a := haa.symm
      intro u t
      fin_cases u <;> fin_cases t
      · have h := g1 a'
        rw [hE1', wa'] at h
        simp [ha3] at h
        simp [PHI, eC2, eD1, eD2]; linarith
      · have h := g2 a'
        rw [hE2', wa'] at h
        simp [ha3] at h
        simp [PHI, eC2, eD1, eD3]; linarith
      · have h := g1 a
        rw [hE1', wa] at h
        simp [haa] at h
        simp [PHI, eC3, eD1, eD2]; linarith
      · have h := g2 a
        rw [hE2', wa] at h
        simp [haa] at h
        simp [PHI, eC3, eD1, eD3]; linarith
  intro W W' d hW
  have h1 := main W W' d hW
  have h2 := main (fun _ _ => 1) (fun _ _ => 1) 1 ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
  rw [← det_mul_reindex eC eD, h1, h2]; ring

end EarLimit

-- ===== FoldE (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## The sign at each centrally symmetric position -/

noncomputable def symV (K : ℕ) {n : ℕ} (C D : Triangulation n) (W : Edge → Edge → ℝ) : ℝ :=
  (PHI K C D W).det * (PHI K C D (fun _ _ => 1)).det

theorem rot_comm {L c d x : ℕ} (hc : c ≤ L) (hd : d ≤ L) (hx : x < L) :
    rot L c (rot L d x) = rot L d (rot L c x) := by
  unfold rot; split_ifs <;> omega

theorem rotE_opp {K c : ℕ} (hc : c ≤ 2*K) {e : Edge} (h1 : e.1 < 2*K) (h2 : e.2 < 2*K) :
    rotE (2*K) c (opp K e) = opp K (rotE (2*K) c e) := by
  unfold opp
  conv_lhs => rw [show rotE (2*K) K e = edge (rot (2*K) K e.1) (rot (2*K) K e.2) from rfl]
  conv_rhs => rw [show rotE (2*K) c e = edge (rot (2*K) c e.1) (rot (2*K) c e.2) from rfl]
  rw [rotE_edge, rotE_edge, rot_comm hc (by omega) h1, rot_comm hc (by omega) h2]

theorem rotTri_sym {K n c : ℕ} (hK : n+3 = 2*K) (hc : c ≤ n+3) {T : Triangulation n} (hT : Sym K T) :
    Sym K (rotTri c hc T) := by
  intro r
  obtain ⟨s, hs⟩ := hT r
  refine ⟨s, ?_⟩
  have bd := diag_bd hK T r
  change rotE (n+3) c (T.diag s) = opp K (rotE (n+3) c (T.diag r))
  rw [hs, hK, rotE_opp (by omega) bd.1 bd.2]

theorem symV_rot {K n c : ℕ} (hK : n+3 = 2*K) (hc : c ≤ n+3) {C D : Triangulation n} {W W1 : Edge → Edge → ℝ}
    (hW : ∀ r s, W1 (rotE (2*K) c (C.diag r)) (rotE (2*K) c (D.diag s)) = W (C.diag r) (D.diag s)) :
    symV K (rotTri c hc C) (rotTri c hc D) W1 = symV K C D W := by
  have key : ∀ V V1 : Edge → Edge → ℝ,
      (∀ r s, V1 (rotE (2*K) c (C.diag r)) (rotE (2*K) c (D.diag s)) = V (C.diag r) (D.diag s)) →
      PHI K (rotTri c hc C) (rotTri c hc D) V1 = PHI K C D V := by
    intro V V1 h
    ext r s
    have bd := diag_bd hK D s
    have bo := opp_lt (K := K) bd
    have e1 : (rotTri c hc C).diag r = rotE (2*K) c (C.diag r) := by rw [← hK]; rfl
    have e2 : (rotTri c hc D).diag s = rotE (2*K) c (D.diag s) := by rw [← hK]; rfl
    have s1 := shear_rot hc (fun e he => rotTri_has hc C he) (r := r) (r' := r) rfl (b := D.diag s) (by omega) (by omega)
    have s2 := shear_rot hc (fun e he => rotTri_has hc C he) (r := r) (r' := r) rfl (b := opp K (D.diag s)) (by omega) (by omega)
    rw [hK] at s1 s2
    simp only [PHI, phi]
    rw [e1, e2, h, ← rotE_opp (by omega) bd.1 bd.2, s1, s2]
  unfold symV
  rw [key W W1 hW, key (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => rfl)]

theorem abs_sin_add_int_pi (x : ℝ) (m : ℤ) : |Real.sin (x + m * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  rcases Int.even_or_odd m with he | ho
  · simp [he.neg_one_zpow]
  · simp [ho.neg_one_zpow]

/-- the sequence turned back by c vertices -/
theorem sw_rot {K c : ℕ} (hc : c ≤ 2*K) {z : ℕ → ℝ} (h : SymSeq K z) {a b : Edge}
    (ha1 : a.1 < 2*K) (ha2 : a.2 < 2*K) (hb1 : b.1 < 2*K) (hb2 : b.2 < 2*K) :
    sw (fun m => z (m + (4*K - 2*c))) (rotE (2*K) c a) (rotE (2*K) c b) = sw z a b := by
  have k1 : ∀ x, x < 2*K → ∃ m : ℤ, z (2 * rot (2*K) c x + (4*K - 2*c)) = z (2*x) + m * Real.pi := by
    intro x hx
    unfold rot
    split_ifs with g
    · refine ⟨1, ?_⟩
      rw [show 2*(x+c) + (4*K-2*c) = 2*x + 4*K by omega, h.turn]; push_cast; ring
    · refine ⟨0, ?_⟩
      rw [show 2*(x+c-2*K) + (4*K-2*c) = 2*x by omega]; push_cast; ring
  have k2 : ∀ x, x < 2*K → ∃ m : ℤ, z (2 * rot (2*K) c x + 1 + (4*K - 2*c)) = z (2*x+1) + m * Real.pi := by
    intro x hx
    unfold rot
    split_ifs with g
    · refine ⟨1, ?_⟩
      rw [show 2*(x+c) + 1 + (4*K-2*c) = 2*x + 1 + 4*K by omega, h.turn]; push_cast; ring
    · refine ⟨0, ?_⟩
      rw [show 2*(x+c-2*K) + 1 + (4*K-2*c) = 2*x + 1 by omega]; push_cast; ring
  obtain ⟨m1, h1⟩ := k1 _ ha1
  obtain ⟨m2, h2⟩ := k1 _ ha2
  obtain ⟨m3, h3⟩ := k2 _ hb1
  obtain ⟨m4, h4⟩ := k2 _ hb2
  have e : ∀ (q : ℕ → ℝ) (f : Edge), q (rotE (2*K) c f).1 + q (rotE (2*K) c f).2 =
      q (rot (2*K) c f.1) + q (rot (2*K) c f.2) := by
    intro q f
    unfold rotE
    rcases edge_fst_snd (rot (2*K) c f.1) (rot (2*K) c f.2) with ⟨g1, g2, _⟩ | ⟨g1, g2, _⟩ <;> rw [g1, g2]
    ring
  unfold sw sdist
  rw [e (fun x => z (2*x+1 + (4*K - 2*c))), e (fun x => z (2*x + (4*K - 2*c)))]
  simp only
  rw [h1, h2, h3, h4, ← abs_sin_add_int_pi (z (2*b.1+1) + z (2*b.2+1) - (z (2*a.1) + z (2*a.2))) (m3+m4-m1-m2)]
  congr 2; push_cast; ring

theorem SymSeq.shift {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) (d : ℕ) : SymSeq K (fun m => z (m + d)) :=
  ⟨fun m => by simp only; rw [show m+1+d = m+d+1 by ring]; exact h.1 _,
   fun m => by simp only; rw [show m+2*K+d = m+d+2*K by ring]; exact h.2 _⟩

/-- a value that is positive at a weakly ordered symmetric position is positive at each symmetric position -/
theorem symV_path {K n : ℕ} (hK : n+3 = 2*K) {C D : Triangulation n} (hC : Sym K C) (hD : Sym K D)
    {z0 z : ℕ → ℝ} (hw : ∀ m, z0 m ≤ z0 (m+1)) (hp : ∀ m, z0 (m+2*K) = z0 m + Real.pi/2) (h : SymSeq K z)
    (h0 : 0 < symV K C D (sw z0)) : 0 < symV K C D (sw z) := by
  let zt : ℝ → ℕ → ℝ := fun t m => (1-t) * z0 m + t * z m
  have hc : Continuous fun t => symV K C D (sw (zt t)) := by
    unfold symV
    refine (Continuous.matrix_det ?_).mul continuous_const
    refine continuous_matrix fun r s => ?_
    simp only [PHI, phi, sw, sdist, zt]
    fun_prop
  have hs : ∀ t, 0 < t → t ≤ 1 → SymSeq K (zt t) := by
    intro t h1 h2
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have a1 := mul_le_mul_of_nonneg_left (hw m) (sub_nonneg.mpr h2)
      have a2 := mul_lt_mul_of_pos_left (h.1 m) h1
      simp only [zt]; linarith
    · simp only [zt]; rw [hp, h.2]; ring
  have e0 : zt 0 = z0 := by ext m; simp [zt]
  have e1 : zt 1 = z := by ext m; simp [zt]
  have reg1 : SymSeq K (zt 1) := by rw [e1]; exact h
  have h2 : (PHI K C D (fun _ _ => 1)).det ≠ 0 := by
    intro hx; unfold symV at h0; rw [hx, mul_zero] at h0; exact lt_irrefl _ h0
  have := (pos_of_path hc (fun t ht0 ht1 => by
    rcases eq_or_lt_of_le ht0 with e | e
    · rw [← e, e0]; exact h0.ne'
    · exact mul_ne_zero (PHI_nonsingular hK hC hD (hs t e ht1)) h2)).1 (by rw [e0]; exact h0)
  rwa [e1] at this

/-! ### The insertion of an antipodal pair of ears at 1 and K+2 -/

/-- the double collapse at 1 and K+2, continued to all indices -/
def cN (K x : ℕ) : ℕ := K * (x/(K+1)) + (x % (K+1) - 1)

theorem cN_split (K x : ℕ) : ∃ t s, x = (K+1)*t + s ∧ s ≤ K ∧ x/(K+1) = t ∧ x % (K+1) = s :=
  ⟨x/(K+1), x%(K+1), (Nat.div_add_mod x (K+1)).symm, Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos K)), rfl, rfl⟩

theorem divmod_of {K x t s : ℕ} (h : x = (K+1)*t + s) (hs : s ≤ K) : x/(K+1) = t ∧ x % (K+1) = s := by
  subst h
  constructor
  · rw [Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt (Nat.lt_succ_iff.mpr hs), add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr hs)]

theorem cN_of {K x t s : ℕ} (h : x = (K+1)*t + s) (hs : s ≤ K) : cN K x = K*t + (s-1) := by
  unfold cN; rw [(divmod_of h hs).1, (divmod_of h hs).2]

theorem cN_period (K x : ℕ) : cN K (x+(K+1)) = cN K x + K ∧ (x+(K+1)) % (K+1) = x % (K+1) := by
  refine ⟨?_, Nat.add_mod_right _ _⟩
  unfold cN; rw [Nat.add_div_right _ (Nat.succ_pos K), Nat.add_mod_right]; ring

theorem cN_low {K x : ℕ} (hx : x < 2*(K+1)) : cN K x = collapse 1 (collapse (1+(K+1)) x) := by
  by_cases h : x ≤ K
  · rw [cN_of (t := 0) (s := x) (by simp) h]
    unfold collapse; split_ifs <;> omega
  · rw [cN_of (t := 1) (s := x-(K+1)) (by omega) (by omega)]
    unfold collapse; split_ifs <;> omega

noncomputable def insP (K : ℕ) (z : ℕ → ℝ) (x : ℕ) : ℝ := if x % (K+1) = 1 then z (2 * cN K x + 1) else z (2 * cN K x)
noncomputable def insQ (K : ℕ) (z : ℕ → ℝ) (x : ℕ) : ℝ := z (2 * cN K x + 1)
noncomputable def insZ (K : ℕ) (z : ℕ → ℝ) (m : ℕ) : ℝ := if m % 2 = 0 then insP K z (m/2) else insQ K z (m/2)

theorem insZ_even (K : ℕ) (z : ℕ → ℝ) (x : ℕ) : insZ K z (2*x) = insP K z x := by
  unfold insZ; rw [ite_eq_left (by omega), show 2*x/2 = x by omega]

theorem insZ_odd (K : ℕ) (z : ℕ → ℝ) (x : ℕ) : insZ K z (2*x+1) = insQ K z x := by
  unfold insZ; rw [ite_eq_right (by omega), show (2*x+1)/2 = x by omega]

theorem ins_p {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) (x : ℕ) : insP K z (x+(K+1)) = insP K z x + Real.pi/2 := by
  unfold insP; rw [(cN_period K x).1, (cN_period K x).2]
  split_ifs
  · exact h.q _
  · exact h.p _

theorem ins_q {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) (x : ℕ) : insQ K z (x+(K+1)) = insQ K z x + Real.pi/2 := by
  unfold insQ; rw [(cN_period K x).1]; exact h.q _

theorem insZ_weak {K : ℕ} (hK : 1 ≤ K) {z : ℕ → ℝ} (h : SymSeq K z) (m : ℕ) : insZ K z m ≤ insZ K z (m+1) := by
  rcases Nat.even_or_odd' m with ⟨x, rfl | rfl⟩
  · rw [insZ_even, insZ_odd]
    unfold insP insQ
    split_ifs
    · exact le_rfl
    · exact (h.lt (by omega)).le
  · rw [insZ_odd, show 2*x+1+1 = 2*(x+1) by ring, insZ_even]
    unfold insP insQ
    obtain ⟨t, s, hx, hs, _, _⟩ := cN_split K x
    by_cases hsK : s = K
    · have e : x+1 = (K+1)*(t+1) + 0 := by rw [hx, hsK]; ring
      rw [cN_of hx hs, cN_of e (by omega), (divmod_of e (by omega)).2, ite_eq_right (by omega)]
      refine (h.lt ?_).le
      have : K*(t+1) = K*t + K := by ring
      omega
    · have e : x+1 = (K+1)*t + (s+1) := by rw [hx]; ring
      rw [cN_of hx hs, cN_of e (by omega), (divmod_of e (by omega)).2]
      split_ifs with g
      · exact le_of_eq (by congr 1; omega)
      · exact (h.lt (by omega)).le

theorem insZ_period {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) (m : ℕ) :
    insZ K z (m+2*(K+1)) = insZ K z m + Real.pi/2 := by
  rcases Nat.even_or_odd' m with ⟨x, rfl | rfl⟩
  · rw [show 2*x+2*(K+1) = 2*(x+(K+1)) by ring, insZ_even, insZ_even, ins_p h]
  · rw [show 2*x+1+2*(K+1) = 2*(x+(K+1))+1 by ring, insZ_odd, insZ_odd, ins_q h]

theorem sw_ins (K : ℕ) (z : ℕ → ℝ) : sw (insZ K z) = sdist (insP K z) (insQ K z) := by
  unfold sw
  congr 1
  · ext x; exact insZ_even K z x
  · ext x; exact insZ_odd K z x

theorem sdist_edge (p q : ℕ → ℝ) (a : Edge) (u v : ℕ) :
    sdist p q a (edge u v) = |Real.sin (q u + q v - (p a.1 + p a.2))| := by
  unfold sdist
  rcases edge_fst_snd u v with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2]
  rw [add_comm (q v)]

theorem ins_step {K U : ℕ} (hK : 2 ≤ K) (hU : U < 2*(K+1)) (hU2 : 1 < U) {z : ℕ → ℝ} (h : SymSeq K z) :
    ∃ d, 0 < d ∧ StepW K 1 U (sw (insZ K z)) (sw z) d := by
  have c0 : cN K 0 = 0 := by rw [cN_low (by omega)]; unfold collapse; split_ifs <;> omega
  have c1 : cN K 1 = 0 := by rw [cN_low (by omega)]; unfold collapse; split_ifs <;> omega
  have c2 : cN K 2 = 1 := by rw [cN_low (by omega)]; unfold collapse; split_ifs <;> omega
  have c3 : cN K (K+1) = K := by rw [cN_low (by omega)]; unfold collapse; split_ifs <;> omega
  have c4 : cN K (1+(K+1)) = K := by rw [cN_low (by omega)]; unfold collapse; split_ifs <;> omega
  have cU : 1 ≤ cN K U ∧ cN K U ≤ 2*K-1 := by rw [cN_low (by omega)]; unfold collapse; split_ifs <;> omega
  refine ⟨sw (insZ K z) (earEdge 1) (edge 1 U), ?_, ?_⟩
  · rw [sw_ins, sdist_edge]
    have p0 : insP K z 0 = z 0 := by
      unfold insP; rw [c0, Nat.zero_mod, ite_eq_right (by omega)]
    have p2 : insP K z 2 = z 2 := by
      unfold insP; rw [c2, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
    have q1 : insQ K z 1 = z 1 := by unfold insQ; rw [c1]
    have qU : insQ K z U = z (2 * cN K U + 1) := rfl
    change 0 < |Real.sin (insQ K z 1 + insQ K z U - (insP K z 0 + insP K z 2))|
    rw [p0, p2, q1, qU]
    have a1 := h.lt (show 0 < 1 by omega)
    have a2 := h.lt (show 2 < 2 * cN K U + 1 by omega)
    have a3 := h.lt_pi (show 2 * cN K U + 1 < 0 + 4*K by omega)
    have a4 := h.lt (show 1 < 2 by omega)
    exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · constructor
    · intro a u
      rw [sw_ins, sdist_edge, sdist_edge]
      have : insQ K z (1-1) = insQ K z 1 := by unfold insQ; rw [show 1-1 = 0 by rfl, c0, c1]
      rw [this]
    · intro a u
      rw [sw_ins, sdist_edge, sdist_edge]
      have : insQ K z (1+(K+1)-1) = insQ K z (1+(K+1)) := by
        unfold insQ; rw [show 1+(K+1)-1 = K+1 by omega, c3, c4]
      rw [this]
    · intro a b h1 h2
      rw [sw_ins]; exact sdist_opp_right (ins_q h) a h1 h2
    · intro a b h1 h2
      rw [sw_ins]; exact sdist_opp_left (ins_p h) b h1 h2
    · intro a b h1 h2 h3 h4 h5 h6 h7 h8
      rw [sw_ins]
      have pp : ∀ x, x < 2*(K+1) → x ≠ 1 → x ≠ 1+(K+1) → insP K z x = z (2 * collapse 1 (collapse (1+(K+1)) x)) := by
        intro x hx n1 n2
        have : x % (K+1) ≠ 1 := by
          by_cases g : x ≤ K
          · rw [Nat.mod_eq_of_lt (by omega)]; exact n1
          · rw [(divmod_of (t := 1) (s := x-(K+1)) (by omega) (by omega)).2]; omega
        unfold insP; rw [ite_eq_right this, cN_low hx]
      have qq : ∀ x, x < 2*(K+1) → insQ K z x = z (2 * collapse 1 (collapse (1+(K+1)) x) + 1) := by
        intro x hx; unfold insQ; rw [cN_low hx]
      unfold sw sdist
      rw [pp _ h1 h5 h7, pp _ h2 h6 h8, qq _ h3, qq _ h4]
      rfl
    · rfl

noncomputable def regZ (K : ℕ) (m : ℕ) : ℝ := Real.pi * m / (4*K)

theorem regZ_sym {K : ℕ} (hK : 0 < K) : SymSeq K (regZ K) := by
  have h : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨fun m => ?_, fun m => ?_⟩
  · unfold regZ
    apply div_lt_div_of_pos_right _ (by positivity)
    push_cast
    nlinarith [Real.pi_pos]
  · unfold regZ; push_cast; field_simp; ring

theorem symV_base {C D : Triangulation 1} (hC : Sym 2 C) (hD : Sym 2 D) {z : ℕ → ℝ} (h : SymSeq 2 z) :
    0 < symV 2 C D (sw z) := by
  have hdet := shear_det_unit 1 C D
  rw [Matrix.det_fin_one] at hdet
  have ho : opp 2 (D.diag 0) = D.diag 0 := by
    obtain ⟨s, hs⟩ := hD 0
    rw [← hs]; congr 1; exact Subsingleton.elim _ _
  have hs2 : (shearEdge C 0 (D.diag 0) : ℝ) * shearEdge C 0 (D.diag 0) = 1 := by
    change ((shear C D 0 0 : ℤ) : ℝ) * ((shear C D 0 0 : ℤ) : ℝ) = 1
    rcases hdet with e | e <;> rw [e] <;> norm_num
  have hval : symV 2 C D (sw z) = 4 * sw z (C.diag 0) (D.diag 0) := by
    unfold symV
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    simp only [PHI, phi, ho]
    linear_combination (4 * sw z (C.diag 0) (D.diag 0)) * hs2
  have hz := h.2
  have key : 0 < sw z (C.diag 0) (D.diag 0) := by
    have i1 := C.internal 0
    have i2 := D.internal 0
    unfold Internal at i1 i2
    unfold sw sdist
    simp only
    have hC2 : (C.diag 0).2 = (C.diag 0).1 + 2 := by omega
    have hD2 : (D.diag 0).2 = (D.diag 0).1 + 2 := by omega
    have t1 := hz (2*(C.diag 0).1)
    have t2 := hz (2*(D.diag 0).1+1)
    rw [hC2, hD2, show 2*((D.diag 0).1+2)+1 = 2*(D.diag 0).1+1+2*2 by ring,
      show 2*((C.diag 0).1+2) = 2*(C.diag 0).1+2*2 by ring, t1, t2]
    set a := (C.diag 0).1
    set b := (D.diag 0).1
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    have e : z (2*b+1) + (z (2*b+1) + Real.pi/2) - (z (2*a) + (z (2*a) + Real.pi/2)) = 2 * (z (2*b+1) - z (2*a)) := by ring
    rw [e]
    apply abs_pos.mpr
    rcases lt_or_ge (2*a) (2*b+1) with g | g
    · have x1 := h.lt g
      have x2 : z (2*b+1) < z (2*a) + Real.pi/2 := by rw [← hz]; exact h.lt (by omega)
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · have x1 := h.lt (show 2*b+1 < 2*a by omega)
      have x2 : z (2*a) < z (2*b+1) + Real.pi/2 := by rw [← hz]; exact h.lt (by omega)
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  rw [hval]; linarith

theorem opp_ear1 {K : ℕ} (hK : 2 ≤ K) : opp (K+1) (earEdge 1) = earEdge (1+(K+1)) := by
  have : earEdge 1 = edge 0 2 := rfl
  rw [this, opp_edge]
  have e1 : rot (2*(K+1)) (K+1) 0 = K+1 := by unfold rot; split_ifs <;> omega
  have e2 : rot (2*(K+1)) (K+1) 2 = K+3 := by unfold rot; split_ifs <;> omega
  rw [e1, e2, edge_of_le (by omega)]
  unfold earEdge
  ext <;> simp only <;> omega

/-- the symmetric part of the area form is positive at each centrally symmetric position -/
theorem symV_pos : ∀ (m n K : ℕ), n = 2*m+1 → K = m+2 → ∀ (C D : Triangulation n), Sym K C → Sym K D →
    ∀ z, SymSeq K z → 0 < symV K C D (sw z) := by
  intro m
  induction m with
  | zero =>
    intro n K hn hK C D hC hD z hz
    obtain rfl : n = 1 := by omega
    obtain rfl : K = 2 := by omega
    exact symV_base hC hD hz
  | succ m ih =>
    intro n K hn hK C D hC hD z hz
    obtain ⟨n', rfl⟩ : ∃ n', n = n'+1+1 := ⟨2*m+1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨m+2, by omega⟩
    have hk : n'+3 = 2*k := by omega
    have hK1 : n'+1+1+3 = 2*(k+1) := by omega
    obtain ⟨i0, a0, hi0, hi1, ha0⟩ := C.exists_ear
    -- turn the ear to the vertex 1
    let c := 2*(k+1)+1-i0
    have hc : c ≤ n'+1+1+3 := by omega
    have hc' : c ≤ 2*(k+1) := by omega
    rw [← symV_rot (W1 := sw (fun m => z (m + (4*(k+1) - 2*c)))) hK1 hc (fun r s => by
      have b1 := diag_bd hK1 C r
      have b2 := diag_bd hK1 D s
      exact sw_rot hc' hz b1.1 b1.2 b2.1 b2.2)]
    have sC := rotTri_sym hK1 hc hC
    have sD := rotTri_sym hK1 hc hD
    have hz' := hz.shift (4*(k+1) - 2*c)
    set C' := rotTri c hc C with hC'
    set D' := rotTri c hc D with hD'
    set z1 := fun m => z (m + (4*(k+1) - 2*c)) with hz1
    have ea : C'.diag a0 = earEdge 1 := by
      change rotE (n'+1+1+3) c (C.diag a0) = _
      rw [ha0, hK1]
      unfold rotE earEdge
      have e1 : rot (2*(k+1)) c (i0-1) = 0 := by unfold rot; split_ifs <;> omega
      have e2 : rot (2*(k+1)) c (i0+1) = 2 := by unfold rot; split_ifs <;> omega
      simp only; rw [e1, e2]; rfl
    obtain ⟨a1, ha1⟩ := sC a0
    rw [ea, opp_ear1 (by omega)] at ha1
    obtain ⟨C2, D2, s2C, s2D, U, hU1, hU2, hstep⟩ := ear_step hk (by omega : 0 < 1) (by omega) sC sD ea ha1
    obtain ⟨d, hd, hW⟩ := ins_step (K := k) (U := U) (by omega) hU1 (by omega) (regZ_sym (K := k) (by omega))
    have h0 : 0 < symV (k+1) C' D' (sw (insZ k (regZ k))) := by
      unfold symV
      rw [hstep _ _ _ hW]
      have := ih n' k (by omega) (by omega) C2 D2 s2C s2D (regZ k) (regZ_sym (by omega))
      unfold symV at this
      positivity
    exact symV_path hK1 sC sD (insZ_weak (by omega) (regZ_sym (by omega))) (insZ_period (regZ_sym (by omega))) hz' h0

end EarLimit

-- ===== FoldF (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## The folded matrices -/

/-- c lists one diagonal of T from each orbit of the central symmetry -/
def Reps (K : ℕ) {n : ℕ} (T : Triangulation n) {κ : Type*} (c : κ → Fin n) : Prop :=
  (∀ r, ∃ s, T.diag r = T.diag (c s) ∨ T.diag r = opp K (T.diag (c s))) ∧
  ∀ s t, (T.diag (c s) = T.diag (c t) ∨ T.diag (c s) = opp K (T.diag (c t))) → s = t

/-- the folded shear matrix: the sum of the shear entries over the orbit of the column -/
noncomputable def foldSh (K : ℕ) {n : ℕ} (C D : Triangulation n) {κ : Type*} (c d : κ → Fin n) : Matrix κ κ ℤ :=
  fun s t => shearEdge C (c s) (D.diag (d t)) +
    if opp K (D.diag (d t)) = D.diag (d t) then 0 else shearEdge C (c s) (opp K (D.diag (d t)))

/-- the folded shear matrix with the weight w -/
noncomputable def foldW (K : ℕ) {n : ℕ} (C D : Triangulation n) {κ : Type*} (c d : κ → Fin n)
    (w : Edge → Edge → ℝ) : Matrix κ κ ℝ :=
  fun s t => (foldSh K C D c d s t : ℝ) * w (C.diag (c s)) (D.diag (d t))

/-- a weight that does not see the central symmetry -/
def Inv2 (K : ℕ) (w : Edge → Edge → ℝ) : Prop :=
  (∀ a b : Edge, b.1 < 2*K → b.2 < 2*K → w a (opp K b) = w a b) ∧
  ∀ a b : Edge, a.1 < 2*K → a.2 < 2*K → w (opp K a) b = w a b

theorem reps_equiv {K n : ℕ} {T : Triangulation n} {κ : Type*} [Fintype κ] {c : κ → Fin n}
    (hc : Reps K T c) {s : Equiv.Perm (Fin n)} (hs : ∀ r, T.diag (s r) = opp K (T.diag r)) (hs2 : ∀ r, s (s r) = r) :
    ∃ e : (κ ⊕ {j : κ // s (c j) ≠ c j}) ≃ Fin n, (∀ j, e (.inl j) = c j) ∧ ∀ j, e (.inr j) = s (c j.1) := by
  have hb : Function.Bijective (Sum.elim c (fun j : {j : κ // s (c j) ≠ c j} => s (c j.1))) := by
    constructor
    · intro x y h
      rcases x with x | x <;> rcases y with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg _ (hc.2 x y (Or.inl (by rw [h])))
      · exfalso
        have : x = y.1 := hc.2 _ _ (Or.inr (by rw [h, hs]))
        subst this; exact y.2 h.symm
      · exfalso
        have : y = x.1 := hc.2 _ _ (Or.inr (by rw [← h, hs]))
        subst this; exact x.2 h
      · have : x.1 = y.1 := hc.2 _ _ (Or.inl (by rw [s.injective h]))
        exact congrArg _ (Subtype.ext this)
    · intro r
      obtain ⟨j, hj | hj⟩ := hc.1 r
      · exact ⟨.inl j, (T.injective_diag hj).symm⟩
      · have h1 : s (c j) = r := T.injective_diag (by rw [hs, hj])
        by_cases h : s (c j) = c j
        · exact ⟨.inl j, by simp only [Sum.elim_inl]; rw [← h1, h]⟩
        · exact ⟨.inr ⟨j, h⟩, h1⟩
  exact ⟨Equiv.ofBijective _ hb, fun _ => rfl, fun _ => rfl⟩

theorem fold_of_symV {K n : ℕ} (hK : n+3 = 2*K) {C D : Triangulation n} (hC : Sym K C) (hD : Sym K D)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {c d : κ → Fin n} (hc : Reps K C c) (hd : Reps K D d)
    {W : Edge → Edge → ℝ} (hW : Inv2 K W) (h : 0 < symV K C D W) :
    0 < ((foldSh K C D c d).det : ℝ) * (foldW K C D c d W).det := by
  classical
  obtain ⟨sC, hsC, hC2⟩ := sym_invol hK hC
  obtain ⟨sD, hsD, hD2⟩ := sym_invol hK hD
  obtain ⟨eC, eC1, eC2⟩ := reps_equiv hc hsC hC2
  obtain ⟨eD, eD1, eD2⟩ := reps_equiv hd hsD hD2
  have hcard : Fintype.card {j : κ // sC (c j) ≠ c j} = Fintype.card {j : κ // sD (d j) ≠ d j} := by
    have h1 := Fintype.card_congr eC
    have h2 := Fintype.card_congr eD
    rw [Fintype.card_sum] at h1 h2
    omega
  let θ := Fintype.equivOfCardEq hcard
  let eD' := (Equiv.sumCongr (Equiv.refl κ) θ).trans eD
  have eD1' : ∀ j, eD' (.inl j) = d j := fun j => eD1 j
  have eD2' : ∀ j, eD' (.inr j) = sD (d (θ j).1) := fun j => eD2 (θ j)
  let E : Matrix {j : κ // sC (c j) ≠ c j} κ ℝ := fun u t => if (θ u).1 = t then 1 else 0
  have hE : ∀ (v : Fin n → ℝ) t, ∑ u, v (sD (d (θ u).1)) * E u t = if sD (d t) = d t then 0 else v (sD (d t)) := by
    intro v t
    split_ifs with g
    · refine Finset.sum_eq_zero fun u _ => ?_
      have : (θ u).1 ≠ t := fun hh => (θ u).2 (by rw [hh]; exact g)
      simp [E, this]
    · rw [Finset.sum_eq_single (θ.symm ⟨t, g⟩)]
      · simp [E]
      · intro u _ hu
        have : (θ u).1 ≠ t := fun hh => hu (by
          rw [Equiv.eq_symm_apply]; exact Subtype.ext hh)
        simp [E, this]
      · intro hh; exact absurd (Finset.mem_univ _) hh
  let Y : Matrix {j : κ // sC (c j) ≠ c j} {j : κ // sC (c j) ≠ c j} ℝ := fun j u =>
    2 * ((shearEdge C (c j.1) (D.diag (d (θ u).1)) : ℝ) - shearEdge C (c j.1) (opp K (D.diag (d (θ u).1))))
  have oo : ∀ r, opp K (opp K (D.diag r)) = D.diag r := fun r => by rw [← hsD, ← hsD, hD2]
  have main : ∀ V : Edge → Edge → ℝ, Inv2 K V →
      ((PHI K C D V).submatrix eC eD').det = ((2:ℝ) • foldW K C D c d V).det * Y.det := by
    intro V hV
    have eqv : ∀ r b, PHI K C D V (sC r) (sD b) = PHI K C D V r b := by
      intro r b
      have bb := diag_bd hK D b
      have bc := diag_bd hK C r
      have bo := opp_lt (K := K) bb
      have s1 := shear_opp hK hC (hsC r) (b := D.diag b) (by omega) (by omega)
      have s2 := shear_opp hK hC (hsC r) (b := opp K (D.diag b)) (by omega) (by omega)
      simp only [PHI, phi]
      rw [hsD, hsC, hV.1 _ _ bb.1 bb.2, hV.2 _ _ bc.1 bc.2, s1, s2]
    have eqv' : ∀ r b, PHI K C D V (sC r) b = PHI K C D V r (sD b) := fun r b => by
      rw [← eqv r (sD b), hD2]
    rw [fold_factor _ E (fun j => j.1) ?_]
    · congr 1
      · congr 1
        ext s t
        simp only [Matrix.of_apply, Matrix.submatrix_apply, eC1, eD1', eD2', Matrix.smul_apply, smul_eq_mul]
        rw [hE (fun b => PHI K C D V (c s) b)]
        have bb := diag_bd hK D (d t)
        by_cases g : sD (d t) = d t
        · have g' : opp K (D.diag (d t)) = D.diag (d t) := by rw [← hsD, g]
          simp only [g, ite_true, PHI, phi, foldW, foldSh, g']
          push_cast; ring
        · have g' : opp K (D.diag (d t)) ≠ D.diag (d t) := fun hh => g (D.injective_diag (by rw [hsD, hh]))
          simp only [g, ite_false, PHI, phi, foldW, foldSh, g']
          rw [hsD, oo, hV.1 _ _ bb.1 bb.2]
          push_cast; ring
      · congr 1
        ext j u
        simp only [Matrix.of_apply, Matrix.submatrix_apply, eC1, eC2, eD2', Y]
        have bb := diag_bd hK D (d (θ u).1)
        rw [eqv]
        simp only [PHI, phi]
        rw [hsD, oo, hV.1 _ _ bb.1 bb.2]
        ring
    · intro j t
      simp only [Matrix.submatrix_apply, eC1, eC2, eD1', eD2']
      rw [hE (fun b => PHI K C D V (sC (c j.1)) b), hE (fun b => PHI K C D V (c j.1) b)]
      split_ifs with g
      · rw [eqv', g]
      · rw [eqv, eqv']; ring
  have h1 := main W hW
  have h2 := main (fun _ _ => 1) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have h3 : foldW K C D c d (fun _ _ => 1) = (foldSh K C D c d).map (Int.cast : ℤ → ℝ) := by
    ext s t; simp [foldW]
  have h4 : ((foldSh K C D c d).map (Int.cast : ℤ → ℝ)).det = ((foldSh K C D c d).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det (foldSh K C D c d)).symm
  have h5 : symV K C D W = ((foldSh K C D c d).det : ℝ) * (foldW K C D c d W).det *
      (((2:ℝ)^(Fintype.card κ)) * Y.det)^2 := by
    unfold symV
    rw [← det_mul_reindex eC eD', h1, h2, Matrix.det_smul, Matrix.det_smul, h3, h4]; ring
  rw [h5] at h
  exact (pos_iff_pos_of_mul_pos h).mpr (lt_of_le_of_ne (sq_nonneg _) (by
    intro h0; rw [← h0, mul_zero] at h; exact lt_irrefl _ h))

theorem sw_inv2 {K : ℕ} {z : ℕ → ℝ} (h : SymSeq K z) : Inv2 K (sw z) :=
  ⟨fun a _ h1 h2 => sdist_opp_right h.q a h1 h2, fun _ b h1 h2 => sdist_opp_left h.p b h1 h2⟩

/-- for each pair of centrally
symmetric triangulations of the 2K-gon the folded shear matrix and its sine weighting have determinants of the same sign. -/
theorem fold_area {K n : ℕ} (hK : n+3 = 2*K) {C D : Triangulation n} (hC : Sym K C) (hD : Sym K D)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {c d : κ → Fin n} (hc : Reps K C c) (hd : Reps K D d)
    {z : ℕ → ℝ} (hz : SymSeq K z) :
    0 < ((foldSh K C D c d).det : ℝ) * (foldW K C D c d (sw z)).det :=
  fold_of_symV hK hC hD hc hd (sw_inv2 hz)
    (symV_pos (K-2) n K (by omega) (by omega) C D hC hD z hz)

theorem sw_reg {K n : ℕ} (hK : n+3 = 2*K) (a b : Edge) : sw (regZ K) a b = regW n a b := by
  have hL : ((n:ℝ)+3) = 2*K := by exact_mod_cast hK
  have hK0 : (0:ℝ) < K := by have : 0 < K := by omega
                             exact_mod_cast this
  unfold regW
  rw [← abs_sin_emod]
  unfold sw sdist regZ stepE
  rw [hL]
  congr 2
  push_cast
  field_simp
  ring

/-- The weight is
sin(pi E/L), E = (u+v+1-i-j) mod L, L = 2K = h+2. -/
theorem fold_regular {K n : ℕ} (hK : n+3 = 2*K) {C D : Triangulation n} (hC : Sym K C) (hD : Sym K D)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {c d : κ → Fin n} (hc : Reps K C c) (hd : Reps K D d) :
    0 < ((foldSh K C D c d).det : ℝ) * (foldW K C D c d (regW n)).det := by
  have h := fold_area hK hC hD hc hd (regZ_sym (K := K) (by omega))
  have e : foldW K C D c d (sw (regZ K)) = foldW K C D c d (regW n) := by
    ext s t; unfold foldW; rw [sw_reg hK]
  rwa [e] at h

/-- the same with positive row and column factors: the form that the root side needs (type B and type C differ
by such factors only) -/
theorem fold_regular_scaled {K n : ℕ} (hK : n+3 = 2*K) {C D : Triangulation n} (hC : Sym K C) (hD : Sym K D)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {c d : κ → Fin n} (hc : Reps K C c) (hd : Reps K D d)
    (l m : κ → ℝ) (hl : ∀ s, 0 < l s) (hm : ∀ s, 0 < m s) (G : Matrix κ κ ℝ) (S : κ → κ → ℝ)
    (hG : ∀ s t, G s t = l s * m t * (foldSh K C D c d s t : ℝ))
    (hS : ∀ s t, S s t = regW n (C.diag (c s)) (D.diag (d t))) :
    SignType.sign (Matrix.of fun s t => S s t * G s t).det = SignType.sign G.det := by
  have hb := fold_regular hK hC hD hc hd
  have fac : ∀ M : Matrix κ κ ℝ, (Matrix.of fun s t => l s * m t * M s t).det = (∏ s, l s) * (∏ t, m t) * M.det := by
    intro M
    have : (Matrix.of fun s t => l s * m t * M s t) = Matrix.diagonal l * M * Matrix.diagonal m := by
      ext s t; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
    rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]; ring
  have p : 0 < (∏ s, l s) * (∏ t, m t) :=
    mul_pos (Finset.prod_pos fun s _ => hl s) (Finset.prod_pos fun s _ => hm s)
  have h4 : ((foldSh K C D c d).map (Int.cast : ℤ → ℝ)).det = ((foldSh K C D c d).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det (foldSh K C D c d)).symm
  have g1 : G.det = (∏ s, l s) * (∏ t, m t) * ((foldSh K C D c d).det : ℝ) := by
    rw [← h4, ← fac]; congr 1; ext s t; simp [hG]
  have g2 : (Matrix.of fun s t => S s t * G s t).det = (∏ s, l s) * (∏ t, m t) * (foldW K C D c d (regW n)).det := by
    rw [← fac]; congr 1; ext s t; simp only [Matrix.of_apply, foldW, hG, hS]; ring
  rw [g1, g2, sign_mul ((∏ s, l s) * (∏ t, m t)), sign_mul ((∏ s, l s) * (∏ t, m t)), sign_pos p, one_mul, one_mul]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_pos h1, sign_pos h2]
  · rw [sign_neg h1, sign_neg h2]

/-- the hypotheses can be met: K = 2, both diameters of the square -/
theorem fold_not_vacuous : ∃ C D : Triangulation 1, Sym 2 C ∧ Sym 2 D ∧ C.diag 0 ≠ D.diag 0 ∧
    Reps 2 C (fun _ : Fin 1 => 0) ∧ Reps 2 D (fun _ : Fin 1 => 0) := by
  let mk : ∀ e : Edge, Internal 3 e → Triangulation 1 := fun e he =>
    { diag := fun _ => e
      injective_diag := fun _ _ _ => Subsingleton.elim _ _
      internal := fun _ => he
      compatible := fun _ _ => by unfold Cross; omega }
  have hr : ∀ T : Triangulation 1, Reps 2 T (fun _ : Fin 1 => 0) := fun T =>
    ⟨fun r => ⟨0, Or.inl (by rw [Subsingleton.elim r 0])⟩, fun s t _ => Subsingleton.elim _ _⟩
  refine ⟨mk (0,2) (by unfold Internal; simp), mk (1,3) (by unfold Internal; simp), ?_, ?_, ?_, hr _, hr _⟩
  · intro r; exact ⟨r, by change ((0,2) : Edge) = opp 2 (0,2); decide⟩
  · intro r; exact ⟨r, by change ((1,3) : Edge) = opp 2 (1,3); decide⟩
  · change ((0,2) : Edge) ≠ (1,3); decide

end EarLimit

-- ===== FoldG (new) =====
/-! Root side, part 1: the folding map from type A_(2m+1) to type B_(m+1). -/

namespace FOLDB

open F16
open scoped BigOperators

variable {m : ℕ}

/-- the node of B_(m+1) under the node i of A_(2m+1) -/
def fn (m : ℕ) (i : Fin (2*m+1)) : Fin (m+1) := ⟨min i.val (2*m - i.val), by omega⟩
/-- the diagram symmetry of A_(2m+1) -/
def tw (m : ℕ) (i : Fin (2*m+1)) : Fin (2*m+1) := ⟨2*m - i.val, by omega⟩
def lo (m : ℕ) (k : Fin (m+1)) : Fin (2*m+1) := ⟨k.val, by omega⟩
def hi (m : ℕ) (k : Fin (m+1)) : Fin (2*m+1) := ⟨2*m - k.val, by omega⟩

noncomputable def sc (m : ℕ) (i : Fin (2*m+1)) : ℝ := if i.val = m then 1 else Real.sqrt 2 / 2

theorem sc_pos (i : Fin (2*m+1)) : 0 < sc m i := by unfold sc; split_ifs <;> positivity

noncomputable def pr (m : ℕ) : (Fin (2*m+1) →₀ ℝ) →ₗ[ℝ] (Fin (m+1) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i => sc m i • simpleRoot (fn m i)

theorem pr_simple (i : Fin (2*m+1)) : pr m (simpleRoot i) = sc m i • simpleRoot (fn m i) := by
  simp [pr, simpleRoot]

theorem fn_lo (k : Fin (m+1)) : fn m (lo m k) = k := by ext; simp only [fn, lo]; omega
theorem fn_hi (k : Fin (m+1)) : fn m (hi m k) = k := by ext; simp only [fn, hi]; omega
theorem fn_eq {i : Fin (2*m+1)} {k : Fin (m+1)} (h : fn m i = k) : i = lo m k ∨ i = hi m k := by
  have := congrArg Fin.val h
  simp only [fn] at this
  by_cases g : i.val ≤ m
  · left; ext; simp only [lo]; omega
  · right; ext; simp only [hi]; omega

theorem sum_fib (g : Fin (2*m+1) → ℝ) (k : Fin (m+1)) :
    ∑ i ∈ Finset.univ.filter (fun i => fn m i = k), g i = if k.val = m then g (lo m k) else g (lo m k) + g (hi m k) := by
  split_ifs with h
  · have : Finset.univ.filter (fun i => fn m i = k) = {lo m k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro g
        rcases fn_eq g with e | e
        · exact e
        · rw [e]; ext; simp only [lo, hi]; omega
      · rintro rfl; exact fn_lo k
    rw [this, Finset.sum_singleton]
  · have hne : lo m k ≠ hi m k := by
      intro e; have := congrArg Fin.val e; simp only [lo, hi] at this; omega
    have : Finset.univ.filter (fun i => fn m i = k) = {lo m k, hi m k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fn_eq
      · rintro (rfl | rfl)
        · exact fn_lo k
        · exact fn_hi k
    rw [this, Finset.sum_pair hne]

theorem pr_apply (v : Fin (2*m+1) →₀ ℝ) (k : Fin (m+1)) :
    pr m v k = ∑ i ∈ Finset.univ.filter (fun i => fn m i = k), sc m i * v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply]; ring
  | single j a =>
    have h : pr m (Finsupp.single j a) = a • (sc m j • simpleRoot (fn m j)) := by simp [pr]
    rw [h, Finset.sum_filter, Finset.sum_eq_single j]
    · simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, ite_true]
      split_ifs <;> ring
    · intro i _ hi
      simp [Finsupp.single_apply, hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem entryA (n : ℕ) (i j : Fin n) : CoxeterMatrix.A n i j =
    if i = j then 1 else (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) := rfl

theorem entryB (n : ℕ) (i j : Fin n) : CoxeterMatrix.B n i j =
    if i = j then 1 else (if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2 then 4
      else (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2)) := rfl

theorem formA (n : ℕ) (i j : Fin n) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (simpleRoot i) (simpleRoot j) =
      if i.val = j.val then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1/2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases h : i = j
  · subst h; simp [CoxeterMatrix.A]
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases g : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have : CoxeterMatrix.A n i j = 3 := by
        rw [entryA, ite_eq_right h, ite_eq_left (by omega)]
      rw [this, ite_eq_right h', ite_eq_left g]
      rw [show ((3:ℕ):ℝ) = 3 by norm_num, Real.cos_pi_div_three]
    · have : CoxeterMatrix.A n i j = 2 := by
        rw [entryA, ite_eq_right h, ite_eq_right (by omega)]
      rw [this, ite_eq_right h', ite_eq_right g]
      rw [show ((2:ℕ):ℝ) = 2 by norm_num, Real.cos_pi_div_two, neg_zero]

theorem formB (i j : Fin (m+1)) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m+1)) (simpleRoot i) (simpleRoot j) =
      if i.val = j.val then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (if i.val = m ∨ j.val = m then -(Real.sqrt 2 / 2) else -(1/2)) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i = j
  · subst h; simp [CoxeterMatrix.B]
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases g : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · by_cases k : i.val = m ∨ j.val = m
      · have : CoxeterMatrix.B (m+1) i j = 4 := by
          rw [entryB, ite_eq_right h, ite_eq_left (by omega)]
        rw [this, ite_eq_right h', ite_eq_left g, ite_eq_left k]
        rw [show ((4:ℕ):ℝ) = 4 by norm_num, Real.cos_pi_div_four]
      · have : CoxeterMatrix.B (m+1) i j = 3 := by
          rw [entryB, ite_eq_right h, ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [this, ite_eq_right h', ite_eq_left g, ite_eq_right k]
        rw [show ((3:ℕ):ℝ) = 3 by norm_num, Real.cos_pi_div_three]
    · have : CoxeterMatrix.B (m+1) i j = 2 := by
        rw [entryB, ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this, ite_eq_right h', ite_eq_right g]
      rw [show ((2:ℕ):ℝ) = 2 by norm_num, Real.cos_pi_div_two, neg_zero]

/-- the folding map is adjoint to the form -/
theorem form_pr (k : Fin (m+1)) (v : Fin (2*m+1) →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m+1)) (simpleRoot k) (pr m v) =
      ∑ i ∈ Finset.univ.filter (fun i => fn m i = k),
        sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
  | single j a =>
    have e : (Finsupp.single j a : Fin (2*m+1) →₀ ℝ) = a • simpleRoot j := by simp [simpleRoot]
    have key : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m+1)) (simpleRoot k) (pr m (simpleRoot j)) =
        ∑ i ∈ Finset.univ.filter (fun i => fn m i = k),
        sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot i) (simpleRoot j) := by
      rw [pr_simple, map_smul, formB, sum_fib, formA, formA]
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hk := k.isLt
      have hj := j.isLt
      unfold sc
      simp only [smul_eq_mul]
      have q1 : (lo m k).val = k.val := rfl
      have q2 : (hi m k).val = 2*m - k.val := rfl
      obtain ⟨t, ht, ht2⟩ : ∃ t, (fn m j).val = t ∧ ((j.val ≤ m ∧ t = j.val) ∨ (m < j.val ∧ t = 2*m - j.val)) :=
        ⟨_, rfl, by have : (fn m j).val = min j.val (2*m - j.val) := rfl
                    omega⟩
      have cs1 : (t = k.val ∧ k.val < m) ∨ (t = k.val ∧ k.val = m) ∨ (k.val + 1 = t ∧ t < m) ∨ (t + 1 = k.val ∧ k.val < m) ∨
          (k.val + 1 = t ∧ t = m) ∨ (t + 1 = k.val ∧ k.val = m) ∨ (t ≠ k.val ∧ k.val + 1 ≠ t ∧ t + 1 ≠ k.val) := by omega
      rcases ht2 with ht2 | ht2 <;> rcases cs1 with c | c | c | c | c | c | c <;>
        by_cases hjm : j.val = m <;> by_cases hkm : k.val = m <;>
        first
        | omega
        | (simp (disch := omega) only [ite_eq_left, ite_eq_right]; first | done | ring1 | linear_combination (-1/4) * hs | nlinarith)
    rw [e, map_smul, map_smul, key, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

section Systems

variable {W V : Type} [Group W] [Group V] {cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W}
  {cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V}

/-- the colouring of A_(2m+1) above a colouring of B_(m+1) -/
def up (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (χ : Bicolouring cB) : Bicolouring cA where
  colour i := χ.colour (fn m i)
  comm i j h := by
    by_cases hij : i = j
    · rw [hij]
    · have hM : CoxeterMatrix.A (2*m+1) i j = 2 := by
        have h' : i.val ≠ j.val := fun e => hij (Fin.ext e)
        by_contra hc
        have g : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
          by_contra g
          apply hc
          rw [entryA, ite_eq_right hij, ite_eq_right (by omega)]
        have hf : fn m i ≠ fn m j := by
          intro e; have := congrArg Fin.val e; simp only [fn] at this; omega
        have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hf h
        rw [formB] at h0
        have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
        have q1 : (fn m i).val = min i.val (2*m - i.val) := rfl
        have q2 : (fn m j).val = min j.val (2*m - j.val) := rfl
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h0
        split_ifs at h0 <;> linarith
      have h1 := cA.simple_mul_simple_pow i j
      rw [hM, pow_two] at h1
      have h2 : cA.simple i * cA.simple j = (cA.simple i * cA.simple j)⁻¹ := eq_inv_of_mul_eq_one_left h1
      rw [mul_inv_rev, cA.inv_simple, cA.inv_simple] at h2
      exact h2

/-- the folding map commutes with the colour products -/
theorem pr_prod (χ : Bicolouring cB) (b : Bool) (v : Fin (2*m+1) →₀ ℝ) :
    pr m (F16.CoxeterSystem.geometricRepresentation cA ((up cA χ).prod b) v) =
      F16.CoxeterSystem.geometricRepresentation cB (χ.prod b) (pr m v) := by
  rw [F44.Bridge.prod_apply, F44.Bridge.prod_apply, map_sub, map_sum]
  congr 1
  simp only [form_pr, map_smul, pr_simple, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ k : Fin (m+1), (if χ.colour k = b then ∑ i ∈ Finset.univ.filter (fun i => fn m i = k),
      (2 * (sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot i) v)) • simpleRoot k else 0) =
      ∑ i, if fn m i = k then (if χ.colour k = b then
      (2 * (sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot i) v)) • simpleRoot k else 0) else 0 := by
    intro k
    rw [← Finset.sum_filter]
    split_ifs
    · rfl
    · simp
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : χ.colour (fn m i) = b
  · have hc' : (up cA χ).colour i = b := hc
    rw [ite_eq_left hc, ite_eq_left hc', smul_smul]; congr 1; ring
  · have hc' : ¬ (up cA χ).colour i = b := hc
    rw [ite_eq_right hc, ite_eq_right hc']

theorem pr_cox (χ : Bicolouring cB) (v : Fin (2*m+1) →₀ ℝ) :
    pr m (F16.CoxeterSystem.geometricRepresentation cA ((up cA χ).prod true * (up cA χ).prod false) v) =
      F16.CoxeterSystem.geometricRepresentation cB (χ.prod true * χ.prod false) (pr m v) := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, pr_prod, pr_prod]

theorem pr_cox_pow (χ : Bicolouring cB) (k : ℕ) (v : Fin (2*m+1) →₀ ℝ) :
    pr m (F16.CoxeterSystem.geometricRepresentation cA (((up cA χ).prod true * (up cA χ).prod false)^k) v) =
      F16.CoxeterSystem.geometricRepresentation cB ((χ.prod true * χ.prod false)^k) (pr m v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, map_mul _ (((up cA χ).prod true * (up cA χ).prod false)^k),
      map_mul _ ((χ.prod true * χ.prod false)^k), Module.End.mul_apply, Module.End.mul_apply, ih, pr_cox]

theorem pr_cox_inv (χ : Bicolouring cB) (v : Fin (2*m+1) →₀ ℝ) :
    pr m (F16.CoxeterSystem.geometricRepresentation cA (((up cA χ).prod true * (up cA χ).prod false)⁻¹) v) =
      F16.CoxeterSystem.geometricRepresentation cB ((χ.prod true * χ.prod false)⁻¹) (pr m v) := by
  set c := (up cA χ).prod true * (up cA χ).prod false
  have h := pr_cox (cA := cA) χ (F16.CoxeterSystem.geometricRepresentation cA c⁻¹ v)
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
  rw [h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem pr_surj : Function.Surjective (pr m) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | single k a =>
    refine ⟨(a / sc m (lo m k)) • simpleRoot (lo m k), ?_⟩
    rw [map_smul, pr_simple, fn_lo, smul_smul, div_mul_cancel₀ _ (sc_pos _).ne']
    simp [simpleRoot]

/-- the ends of the coordinate vector are seen by the folding map -/
theorem ends_of_pr {v w : Fin (2*m+1) →₀ ℝ} (h : pr m v = pr m w) :
    DICTA.edgeCoordinates (2*m+1) v 0 - DICTA.edgeCoordinates (2*m+1) v (2*m+1) =
      DICTA.edgeCoordinates (2*m+1) w 0 - DICTA.edgeCoordinates (2*m+1) w (2*m+1) := by
  have h0 := DFunLike.congr_fun h ⟨0, by omega⟩
  rw [pr_apply, pr_apply, sum_fib, sum_fib] at h0
  simp only [DICTA.coords_apply]
  have h2 : (0:ℝ) < Real.sqrt 2 / 2 := by positivity
  have e1 : ∀ u : Fin (2*m+1) →₀ ℝ, ((if h : 0 < 2*m+1 then u ⟨0, h⟩ else 0) - (if h : 0 < 0 ∧ 0 ≤ 2*m+1 then u ⟨0 - 1, by omega⟩ else 0)) -
      ((if h : 2*m+1 < 2*m+1 then u ⟨2*m+1, h⟩ else 0) - (if h : 0 < 2*m+1 ∧ 2*m+1 ≤ 2*m+1 then u ⟨2*m+1 - 1, by omega⟩ else 0)) =
      u ⟨0, by omega⟩ + u ⟨2*m - 0, by omega⟩ := by
    intro u
    rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  rw [e1, e1]
  have q1 : (lo m ⟨0, by omega⟩).val = 0 := rfl
  have q2 : (hi m ⟨0, by omega⟩).val = 2*m - 0 := rfl
  by_cases hm : m = 0
  · rw [ite_eq_left hm.symm, ite_eq_left hm.symm] at h0
    have s1 : sc m (lo m ⟨0, by omega⟩) = 1 := by unfold sc; rw [ite_eq_left (by omega)]
    rw [s1, one_mul, one_mul] at h0
    have h3 : (⟨2*m - 0, by omega⟩ : Fin (2*m+1)) = ⟨0, by omega⟩ := by ext; simp only; omega
    rw [h3]
    have h4 : v ⟨0, by omega⟩ = w ⟨0, by omega⟩ := h0
    rw [h4]
  · rw [ite_eq_right (fun h => hm h.symm), ite_eq_right (fun h => hm h.symm)] at h0
    have s1 : sc m (lo m ⟨0, by omega⟩) = Real.sqrt 2 / 2 := by unfold sc; rw [ite_eq_right (by omega)]
    have s2 : sc m (hi m ⟨0, by omega⟩) = Real.sqrt 2 / 2 := by unfold sc; rw [ite_eq_right (by omega)]
    rw [s1, s2, ← mul_add, ← mul_add] at h0
    exact mul_left_cancel₀ h2.ne' h0

theorem order_B [Finite W] (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (χ : Bicolouring cB) : χ.order = 2*m+2 := by
  have hA : (up cA χ).order = 2*m+1+1 := DICTA.typeA_order _ (by omega)
  apply Nat.dvd_antisymm
  · unfold Bicolouring.order
    apply orderOf_dvd_of_pow_eq_one
    apply F16.Glue.geometricRepresentation_injective cB
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := pr_surj v
    have hp : ((up cA χ).prod true * (up cA χ).prod false)^(2*m+2) = 1 := by
      have := pow_orderOf_eq_one ((up cA χ).prod true * (up cA χ).prod false)
      unfold Bicolouring.order at hA
      rwa [hA] at this
    rw [← pr_cox_pow (cA := cA), hp, map_one, map_one]; rfl
  · -- the highest root
    set k := χ.order with hk
    have hp : (χ.prod true * χ.prod false)^k = 1 := pow_orderOf_eq_one _
    let u : Fin (2*m+1) →₀ ℝ := Finsupp.equivFunOnFinite.symm fun _ => 1
    have h := pr_cox_pow (cA := cA) χ k u
    rw [hp, map_one, Module.End.one_apply] at h
    have h1 := ends_of_pr h
    rw [DICTA.coxeter_power_coordinates _ (by omega), DICTA.coxeter_power_coordinates _ (by omega)] at h1
    have hu : ∀ z, z ≤ 2*m+1 → DICTA.edgeCoordinates (2*m+1) u z = (if z = 0 then 1 else 0) - (if z = 2*m+1 then 1 else 0) := by
      intro z hz
      rw [DICTA.coords_apply]
      simp only [u, Finsupp.equivFunOnFinite_symm_apply_apply]
      by_cases z0 : z = 0
      · subst z0; simp
      · by_cases z1 : z = 2*m+1
        · subst z1; simp
        · rw [dite_eq_left (by omega), dite_eq_left (by omega)]; simp [z0, z1]
    have b0 := DICTA.turn_iterate_le (up cA χ) (by omega) k (z := 0) (by omega)
    have b1 := DICTA.turn_iterate_le (up cA χ) (by omega) k (z := 2*m+1) le_rfl
    rw [hu _ b0, hu _ b1, hu 0 (by omega), hu (2*m+1) le_rfl] at h1
    have ht : (DICTA.coordTurn (up cA χ) (by omega))^[k] 0 = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at h1
      norm_num at h1
      split_ifs at h1 <;> norm_num at h1
    have hmod := DICTA.turn_iterate_modEq (up cA χ) (by omega) k (z := 0) (by omega)
    rw [ht] at hmod
    have hd := hmod.dvd
    have hd' : ((2*m+1:ℕ):ℤ) + 1 ∣ k := by
      rcases DICTA.direction_sign (up cA χ) (by omega) with e | e
      · rw [e] at hd
        have := (dvd_neg.mpr hd)
        convert this using 1; ring
      · rw [e] at hd
        convert hd using 1; ring
    exact_mod_cast hd'

end Systems

end FOLDB

-- ===== FoldH (new) =====
/-! Root side, part 2: almost positive roots, the rotation, compatibility and levels under the folding map. -/

namespace FOLDB

open F16
open scoped BigOperators

variable {m : ℕ} {W V : Type} [Group W] [Group V] [Finite W] [Finite V]
  {cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W} {cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V}

theorem irrB (m : ℕ) : F16.IsIrreducible (CoxeterMatrix.B (m+1)) := by
  have adj : ∀ (i j : Fin (m+1)), i.val + 1 = j.val → (F16.coxeterGraph (CoxeterMatrix.B (m+1))).Adj i j := by
    intro i j h
    have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ?_⟩
    rw [entryB, ite_eq_right hne]
    split_ifs <;> omega
  have reach : ∀ (k : ℕ) (hk : k < m+1), (F16.coxeterGraph (CoxeterMatrix.B (m+1))).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih => intro hk; exact (ih (by omega)).trans (adj ⟨k, by omega⟩ ⟨k+1, hk⟩ rfl).reachable
  exact ⟨⟨⟨0, by omega⟩⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨0, by omega⟩, fun i => reach i.val i.isLt⟩⟩

/-- a lies above b: the folding map sends a to a positive multiple of b -/
def Ab (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W)
    (a : Fin (2*m+1) →₀ ℝ) (b : Fin (m+1) →₀ ℝ) : Prop :=
  a ∈ aPos cA ∧ b ∈ aPos cB ∧ ∃ l : ℝ, 0 < l ∧ pr m a = l • b

theorem form_self {b : Fin (m+1) →₀ ℝ} (hb : b ∈ aPos cB) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m+1)) b b = 1 := by
  rcases (F16.mem_aPos cB b).mp hb with h | ⟨i, rfl⟩
  · obtain ⟨w, i, rfl⟩ := h.1
    exact F16.Glue.geometricForm_root_self cB w i
  · simp only [map_neg, LinearMap.neg_apply, neg_neg]
    exact F16.Glue.geometricForm_simpleRoot_self i

theorem unit_uniq {b b' : Fin (m+1) →₀ ℝ} (hb : b ∈ aPos cB) (hb' : b' ∈ aPos cB) {l l' : ℝ} (h1 : 0 < l) (h2 : 0 < l')
    (h : l • b = l' • b') : l = l' ∧ b = b' := by
  have e := congrArg (fun v => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m+1)) v v) h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, form_self hb, form_self hb'] at e
  have hl : l = l' := by nlinarith
  subst hl
  exact ⟨rfl, smul_right_injective _ h1.ne' h⟩

theorem Ab.uniq {a : Fin (2*m+1) →₀ ℝ} {b b' : Fin (m+1) →₀ ℝ} (h : Ab cA cB a b) (h' : Ab cA cB a b') : b = b' := by
  obtain ⟨-, hb, l, hl, e⟩ := h
  obtain ⟨-, hb', l', hl', e'⟩ := h'
  exact (unit_uniq hb hb' hl hl' (by rw [← e, e'])).2

theorem Ab.same {a a' : Fin (2*m+1) →₀ ℝ} {b b' : Fin (m+1) →₀ ℝ} (h : Ab cA cB a b) (h' : Ab cA cB a' b')
    (e : pr m a = pr m a') : b = b' := by
  obtain ⟨-, hb, l, hl, e1⟩ := h
  obtain ⟨-, hb', l', hl', e'⟩ := h'
  exact (unit_uniq hb hb' hl hl' (by rw [← e1, e, e'])).2

theorem neg_simple_mem {n : ℕ} {M : CoxeterMatrix (Fin n)} {U : Type} [Group U] [Finite U] (cs : CoxeterSystem M U) (i : Fin n) :
    -simpleRoot i ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)

theorem simple_mem {n : ℕ} {M : CoxeterMatrix (Fin n)} {U : Type} [Group U] [Finite U] (cs : CoxeterSystem M U) (i : Fin n) :
    simpleRoot i ∈ aPos cs := by
  refine (F16.mem_aPos cs _).2 (Or.inl ⟨F16.Glue.simpleRoot_mem_roots cs i, fun j => ?_⟩)
  unfold simpleRoot
  rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem ab_simple (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W)
    (i : Fin (2*m+1)) : Ab cA cB (simpleRoot i) (simpleRoot (fn m i)) :=
  ⟨simple_mem cA i, simple_mem cB _, sc m i, sc_pos i, pr_simple i⟩

theorem ab_neg_simple (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W)
    (i : Fin (2*m+1)) : Ab cA cB (-simpleRoot i) (-simpleRoot (fn m i)) :=
  ⟨neg_simple_mem cA i, neg_simple_mem cB _, sc m i, sc_pos i, by rw [map_neg, pr_simple, smul_neg]⟩

/-- the simple reflections of B_(m+1) lift -/
theorem lift_simple (k : Fin (m+1)) : ∃ u : V, ∀ v, pr m (F16.CoxeterSystem.geometricRepresentation cA u v) =
    F16.CoxeterSystem.geometricRepresentation cB (cB.simple k) (pr m v) := by
  by_cases hk : k.val = m
  · refine ⟨cA.simple (lo m k), fun v => ?_⟩
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, form_pr, sum_fib,
      ite_eq_left hk, map_sub, map_smul, pr_simple, fn_lo, smul_smul]
    congr 2; ring
  · refine ⟨cA.simple (lo m k) * cA.simple (hi m k), fun v => ?_⟩
    rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricRepresentation_simple_apply cA (hi m k), F16.Glue.geometricRepresentation_simple_apply, form_pr,
      sum_fib, ite_eq_right hk]
    have h0 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*m+1)) (simpleRoot (lo m k)) (simpleRoot (hi m k)) = 0 := by
      have q1 : (lo m k).val = k.val := rfl
      have q2 : (hi m k).val = 2*m - k.val := rfl
      have := k.isLt
      rw [formA, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [map_sub, map_smul, h0, smul_eq_mul, mul_zero, sub_zero, pr_simple, fn_lo, fn_hi, smul_smul]
    rw [sub_sub, ← add_smul]
    congr 2; ring

theorem lift_group (w : W) : ∃ u : V, ∀ v, pr m (F16.CoxeterSystem.geometricRepresentation cA u v) =
    F16.CoxeterSystem.geometricRepresentation cB w (pr m v) := by
  induction w using cB.simple_induction_left with
  | one => exact ⟨1, fun v => by simp⟩
  | mul_simple_left w k ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨t, ht⟩ := lift_simple (cA := cA) (cB := cB) k
    exact ⟨t * u, fun v => by rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ht, hu]⟩

theorem pr_nonneg {v : Fin (2*m+1) →₀ ℝ} (h : ∀ i, 0 ≤ v i) (k : Fin (m+1)) : 0 ≤ pr m v k := by
  rw [pr_apply]; exact Finset.sum_nonneg fun i _ => mul_nonneg (sc_pos i).le (h i)

/-- each almost positive root of B_(m+1) has a root of A_(2m+1) above it -/
theorem exists_above (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) {b : Fin (m+1) →₀ ℝ} (hb : b ∈ aPos cB) :
    ∃ a, Ab cA cB a b := by
  rcases (F16.mem_aPos cB b).mp hb with h | ⟨i, rfl⟩
  · obtain ⟨w, i, hw⟩ := h.1
    obtain ⟨u, hu⟩ := lift_group (cA := cA) (cB := cB) w
    let a := F16.CoxeterSystem.geometricRepresentation cA u (simpleRoot (lo m i))
    have ha : a ∈ roots cA := ⟨u, _, rfl⟩
    have hp : pr m a = sc m (lo m i) • b := by
      simp only [a]; rw [hu, pr_simple, fn_lo, map_smul, hw]
    have hs := sc_pos (lo m i)
    refine ⟨a, (F16.mem_aPos cA a).2 (Or.inl ⟨ha, ?_⟩), hb, _, hs, hp⟩
    rcases (F9.Glue.root_nonneg_or_nonpos cA a ha).1 with g | g
    · exact g
    · exfalso
      apply F16.Glue.root_ne_zero cB h.1
      ext k
      have h1 : 0 ≤ pr m (-a) k := pr_nonneg (fun i => by
        have := g i; rw [Finsupp.neg_apply]; linarith) k
      rw [map_neg, hp, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      have h2 := h.2 k
      rw [Finsupp.zero_apply]
      nlinarith
  · exact ⟨-simpleRoot (lo m i), by have := ab_neg_simple cA cB (lo m i); rwa [fn_lo] at this⟩

theorem ab_neg {a : Fin (2*m+1) →₀ ℝ} {i : Fin (m+1)} (h : Ab cA cB a (-simpleRoot i)) :
    ∃ j, fn m j = i ∧ a = -simpleRoot j := by
  rcases (F16.mem_aPos cA a).mp h.1 with g | ⟨j, rfl⟩
  · exfalso
    obtain ⟨l, hl, e⟩ := h.2.2
    have h1 := pr_nonneg g.2 i
    rw [e, Finsupp.smul_apply, Finsupp.neg_apply, simpleRoot, Finsupp.single_eq_same, smul_eq_mul] at h1
    linarith
  · refine ⟨j, ?_, rfl⟩
    have := h.uniq (ab_neg_simple cA cB j)
    have h1 := DFunLike.congr_fun (neg_injective this) i
    simp only [simpleRoot, Finsupp.single_apply, ite_true] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1; norm_num at h1

theorem ab_pos (χ : Bicolouring cB) {a : Fin (2*m+1) →₀ ℝ} {i : Fin (m+1)} (h : Ab cA cB a (simpleRoot i)) :
    ∃ j, fn m j = i ∧ a = simpleRoot j := by
  obtain ⟨l, hl, e⟩ := h.2.2
  rcases (F16.mem_aPos cA a).mp h.1 with g | ⟨j, rfl⟩
  · -- the support of a is in the fibre of i
    have h0 : ∀ j, fn m j ≠ i → a j = 0 := by
      intro j hj
      have h1 := DFunLike.congr_fun e (fn m j)
      rw [pr_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, ite_eq_right (Ne.symm hj), smul_zero] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (sc_pos k).le (g.2 k))).1 h1 j
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (sc_pos j).ne'
      · exact h3
    obtain ⟨d, hd, hl2⟩ := DICTA.lab_surj cA 0 h.1
    have hgood := DICTA.good_of_internal (P := 0) hd
    unfold DICTA.Good at hgood
    set p := min (DICTA.pos 0 (2*m+1) d.1) (DICTA.pos 0 (2*m+1) d.2) with hp
    set q := max (DICTA.pos 0 (2*m+1) d.1) (DICTA.pos 0 (2*m+1) d.2) with hq
    have hc : ∀ k : Fin (2*m+1), a k = if q = p + 1 then (if k.val + 1 = p then -1 else 0) else if p ≤ k.val ∧ k.val + 2 < q then 1 else 0 := by
      intro k; rw [← hl2]; rfl
    have hqp : q ≠ p + 1 := by
      intro hh
      have h1 := g.2 ⟨p-1, by omega⟩
      rw [hc, ite_eq_left hh, ite_eq_left (by simp only; omega)] at h1
      linarith
    simp only [hqp, ite_false] at hc
    have h1 : fn m ⟨p, by omega⟩ = i := by
      by_contra hne
      have := h0 _ hne
      rw [hc, ite_eq_left (by simp only; omega)] at this; norm_num at this
    have h2 : q = p + 3 := by
      by_contra hne
      have h3 : fn m ⟨p+1, by omega⟩ = i := by
        by_contra hne'
        have := h0 _ hne'
        rw [hc, ite_eq_left (by simp only; omega)] at this; norm_num at this
      have h4 := congrArg Fin.val (h1.trans h3.symm)
      simp only [fn] at h4; omega
    refine ⟨_, h1, ?_⟩
    ext k
    rw [hc, simpleRoot, Finsupp.single_apply]
    by_cases hk : k.val = p
    · rw [ite_eq_left (by omega), ite_eq_left (Fin.ext hk.symm)]
    · rw [ite_eq_right (by omega), ite_eq_right (fun hh => hk (by rw [← hh]))]
  · exfalso
    have h1 := DFunLike.congr_fun e (fn m j)
    rw [map_neg, pr_simple, Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.smul_apply, simpleRoot, simpleRoot,
      Finsupp.single_eq_same, Finsupp.single_apply, smul_eq_mul, smul_eq_mul] at h1
    have := sc_pos j
    split_ifs at h1 <;> linarith

theorem ab_rphi (χ : Bicolouring cB) {a : Fin (2*m+1) →₀ ℝ} {b : Fin (m+1) →₀ ℝ} (h : Ab cA cB a b) :
    Ab cA cB (Rphi (up cA χ) a) (Rphi χ b) := by
  classical
  obtain ⟨l, hl, e⟩ := h.2.2
  refine ⟨(F44.Bridge.rphi_bijOn cA (up cA χ)).mapsTo h.1, (F44.Bridge.rphi_bijOn cB χ).mapsTo h.2.1, l, hl, ?_⟩
  have hw : (∃ i, (up cA χ).colour i = false ∧ a = simpleRoot i) ↔ ∃ i, χ.colour i = false ∧ b = simpleRoot i := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fn m i, hi, h.uniq (ab_simple cA cB i)⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, rfl⟩ := ab_pos χ h
      exact ⟨j, by change χ.colour (fn m j) = false; rw [hj, hi], rfl⟩
  have hb : (∃ i, (up cA χ).colour i = true ∧ a = -simpleRoot i) ↔ ∃ i, χ.colour i = true ∧ b = -simpleRoot i := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fn m i, hi, h.uniq (ab_neg_simple cA cB i)⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, rfl⟩ := ab_neg h
      exact ⟨j, by change χ.colour (fn m j) = true; rw [hj, hi], rfl⟩
  unfold Rphi
  by_cases c1 : ∃ i, χ.colour i = false ∧ b = simpleRoot i
  · rw [ite_eq_left c1, ite_eq_left (hw.2 c1), map_neg, e, smul_neg]
  · rw [ite_eq_right c1, ite_eq_right (fun hh => c1 (hw.1 hh))]
    by_cases c2 : ∃ i, χ.colour i = true ∧ b = -simpleRoot i
    · rw [ite_eq_left c2, ite_eq_left (hb.2 c2), map_neg, e, smul_neg]
    · rw [ite_eq_right c2, ite_eq_right (fun hh => c2 (hb.1 hh)), pr_cox, e, map_smul]

theorem ab_iter (χ : Bicolouring cB) {a : Fin (2*m+1) →₀ ℝ} {b : Fin (m+1) →₀ ℝ} (h : Ab cA cB a b) (k : ℕ) :
    Ab cA cB ((Rphi (up cA χ))^[k] a) ((Rphi χ)^[k] b) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ab_rphi χ ih

theorem ab_coef {x : Fin (2*m+1) →₀ ℝ} {c : Fin (m+1) →₀ ℝ} (h : Ab cA cB x c) {i : Fin (m+1)} (h0 : c i = 0)
    {j : Fin (2*m+1)} (hj : fn m j = i) : x j = 0 := by
  obtain ⟨l, hl, e⟩ := h.2.2
  have h1 := DFunLike.congr_fun e i
  rw [Finsupp.smul_apply, h0, smul_zero, pr_apply] at h1
  rcases (F16.mem_aPos cA x).mp h.1 with g | ⟨t, rfl⟩
  · have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (sc_pos k).le (g.2 k))).1 h1 j
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (sc_pos j).ne'
    · exact h3
  · rw [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply]
    split_ifs with htj
    · exfalso
      subst htj
      rw [← pr_apply, map_neg, pr_simple, Finsupp.neg_apply, Finsupp.smul_apply, simpleRoot, hj, Finsupp.single_eq_same,
        smul_eq_mul] at h1
      have := sc_pos t; linarith
    · exact neg_zero

theorem ab_compat (χ : Bicolouring cB) {a a' : Fin (2*m+1) →₀ ℝ} {b b' : Fin (m+1) →₀ ℝ} (h : Ab cA cB a b)
    (h' : Ab cA cB a' b') (hc : Compat χ b b') : Compat (up cA χ) a a' := by
  obtain ⟨k, i, h1, h2⟩ := hc
  have g1 := ab_iter χ h k
  rw [h1] at g1
  obtain ⟨j, hj, e⟩ := ab_neg g1
  exact ⟨k, j, e, ab_coef (ab_iter χ h' k) h2 hj⟩

theorem ab_level (χ : Bicolouring cB) {a : Fin (2*m+1) →₀ ℝ} {b : Fin (m+1) →₀ ℝ} (h : Ab cA cB a b) :
    HXT41.levIdx χ b = HXT41.levIdx (up cA χ) a := by
  obtain ⟨h1, h2⟩ := HXT41.levIdx_spec cA (DICTA.path_irreducible (by omega)) (up cA χ) h.1
  rw [DICTA.typeA_order _ (by omega)] at h1
  apply HXT41.levIdx_eq cB (irrB m) χ
  · rw [order_B cA χ]; omega
  · generalize HXT41.levIdx (up cA χ) a = p at h2
    unfold lev at h2 ⊢
    split_ifs at h2 ⊢
    · obtain ⟨x, ⟨j, hj, rfl⟩, hx⟩ := h2
      have g := ab_iter χ (ab_neg_simple cA cB j) (p/2)
      rw [hx] at g
      exact ⟨_, ⟨fn m j, hj, rfl⟩, (h.uniq g).symm⟩
    · obtain ⟨x, ⟨j, hj, rfl⟩, hx⟩ := h2
      have g := ab_iter χ (ab_simple cA cB j) (p/2)
      rw [hx] at g
      exact ⟨_, ⟨fn m j, hj, rfl⟩, (h.uniq g).symm⟩

theorem ab_elapsed (χ : Bicolouring cB) {a : Fin (2*m+1) →₀ ℝ} {b : Fin (m+1) →₀ ℝ} (h : Ab cA cB a b) (θ : ℕ) :
    F79.elapsed χ θ b = F79.elapsed (up cA χ) θ a := by
  unfold F79.elapsed
  rw [ab_level χ h, order_B cA χ, DICTA.typeA_order (up cA χ) (by omega)]

theorem ab_winLift (χ : Bicolouring cB) {a : Fin (2*m+1) →₀ ℝ} {b : Fin (m+1) →₀ ℝ} (h : Ab cA cB a b) (θ : ℕ)
    {l : ℝ} (e : pr m a = l • b) : pr m (F79.winLift (up cA χ) θ a) = l • F79.winLift χ θ b := by
  unfold F79.winLift
  rw [ab_level χ h]
  split_ifs
  · exact e
  · rw [map_neg, pr_cox_inv, e, map_smul, smul_neg]

/-! ### The central symmetry of the polygon -/

theorem pos_opp {P x : ℕ} (hx : x < 2*(m+2)) :
    DICTA.pos P (2*m+1) (EarLimit.rot (2*(m+2)) (m+2) x) + DICTA.pos P (2*m+1) x = 2*m+3 := by
  obtain ⟨y, hy, hy2⟩ : ∃ y, EarLimit.rot (2*(m+2)) (m+2) x = y ∧ ((x < m+2 ∧ y = x + (m+2)) ∨ (m+2 ≤ x ∧ y = x - (m+2))) :=
    ⟨_, rfl, by unfold EarLimit.rot; split_ifs <;> omega⟩
  rw [hy]
  unfold DICTA.pos DICTA.pos0
  split_ifs <;> omega

theorem pr_lab_opp {P : ℕ} {e : EarLimit.Edge} (he : EarLimit.Internal (2*m+1+2) e) :
    pr m (DICTA.lab P (2*m+1) (EarLimit.opp (m+2) e)) = pr m (DICTA.lab P (2*m+1) e) := by
  have hg := DICTA.good_of_internal (P := P) he
  unfold DICTA.Good at hg
  have e1 : e.1 < 2*(m+2) := by have := he.1; have := he.2.1; omega
  have e2 : e.2 < 2*(m+2) := by have := he.2.1; omega
  have hc : ∀ i : Fin (2*m+1), DICTA.lab P (2*m+1) (EarLimit.opp (m+2) e) i = DICTA.lab P (2*m+1) e (tw m i) := by
    intro i
    have h1 := pos_opp (m := m) (P := P) e1
    have h2 := pos_opp (m := m) (P := P) e2
    have h3 := DICTA.min_pos_edge P (2*m+1) (EarLimit.rot (2*(m+2)) (m+2) e.1) (EarLimit.rot (2*(m+2)) (m+2) e.2)
    unfold DICTA.lab EarLimit.opp EarLimit.rotE
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, tw]
    rw [h3.1, h3.2]
    have hi := i.isLt
    split_ifs <;> first | rfl | omega
  ext k
  rw [pr_apply, pr_apply, sum_fib, sum_fib, hc, hc]
  have t1 : tw m (lo m k) = hi m k := by ext; simp only [tw, lo, hi]
  have t2 : tw m (hi m k) = lo m k := by ext; simp only [tw, lo, hi]; omega
  rw [t1, t2]
  split_ifs with hk
  · have : hi m k = lo m k := by ext; simp only [lo, hi]; omega
    rw [this]
  · have s1 : sc m (lo m k) = sc m (hi m k) := by
      have q1 : (lo m k).val = k.val := rfl
      have q2 : (hi m k).val = 2*m - k.val := rfl
      have := k.isLt
      unfold sc
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [s1]; ring

end FOLDB

-- ===== FoldI (new) =====
/-! Root side, part 3: clusters of B_(m+1) are centrally symmetric triangulations; the sign law. -/

namespace FOLDB

open F16 F74
open scoped BigOperators
open EarLimit (Triangulation Internal opp Sym Reps shearEdge foldSh regW)

variable {m : ℕ} {W V : Type} [Group W] [Group V] [Finite W] [Finite V]
  {cB : CoxeterSystem (CoxeterMatrix.B (m+1)) W} {cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V}

theorem size_eq (m : ℕ) : 2*m+1+3 = 2*(m+2) := by ring

theorem internal_opp {e : EarLimit.Edge} (h : Internal (2*m+1+2) e) : Internal (2*m+1+2) (opp (m+2) e) := by
  have := EarLimit.internal_rot (n := 2*m+1) (c := m+2) (by omega) h
  rw [size_eq] at this; exact this

theorem opp_opp' {e : EarLimit.Edge} (h : Internal (2*m+1+2) e) : opp (m+2) (opp (m+2) e) = e :=
  EarLimit.opp_opp (by unfold Internal at h; omega)

theorem not_cross_opp {e : EarLimit.Edge} (h : Internal (2*m+1+2) e) :
    ¬ EarLimit.Cross e (opp (m+2) e) ∧ ¬ EarLimit.Cross (opp (m+2) e) e := by
  unfold Internal at h
  unfold EarLimit.opp EarLimit.rotE EarLimit.Cross
  rcases EarLimit.edge_fst_snd (EarLimit.rot (2*(m+2)) (m+2) e.1) (EarLimit.rot (2*(m+2)) (m+2) e.2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
    rw [g1, g2] <;> unfold EarLimit.rot at g3 ⊢ <;> split_ifs at g3 ⊢ <;> omega

theorem diam_cross {e f : EarLimit.Edge} (he : Internal (2*m+1+2) e) (hf : Internal (2*m+1+2) f)
    (h1 : opp (m+2) e = e) (h2 : opp (m+2) f = f) (hne : e ≠ f) : EarLimit.Cross e f := by
  have key : ∀ g : EarLimit.Edge, Internal (2*m+1+2) g → opp (m+2) g = g → g.2 = g.1 + (m+2) := by
    intro g hg h
    unfold Internal at hg
    have a1 := congrArg Prod.fst h
    have a2 := congrArg Prod.snd h
    unfold EarLimit.opp EarLimit.rotE at a1 a2
    rcases EarLimit.edge_fst_snd (EarLimit.rot (2*(m+2)) (m+2) g.1) (EarLimit.rot (2*(m+2)) (m+2) g.2) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
      rw [g1] at a1 <;> rw [g2] at a2 <;> unfold EarLimit.rot at a1 a2 g3 <;> split_ifs at a1 a2 g3 <;> omega
  have e2 := key e he h1
  have f2 := key f hf h2
  have : e.1 ≠ f.1 := fun h => hne (Prod.ext h (by omega))
  unfold Internal at he hf
  unfold EarLimit.Cross
  omega

theorem cluster_tri (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (χ : Bicolouring cB)
    (a : Fin (m+1) → Fin (m+1) →₀ ℝ) (hi : Function.Injective a) (hC : F74.IsCluster χ (Finset.univ.image a)) :
    ∃ (T : Triangulation (2*m+1)) (c : Fin (m+1) → Fin (2*m+1)) (α : Fin (2*m+1) → Fin (2*m+1) →₀ ℝ),
      Sym (m+2) T ∧ Reps (m+2) T c ∧ (∀ r, α r ∈ aPos cA) ∧ (∀ r, T.diag r = DICTA.dict (up cA χ) (α r)) ∧
      ∀ s, Ab cA cB (α (c s)) (a s) := by
  classical
  set χA := up cA χ with hχA
  have hn : 0 < 2*m+1 := by omega
  obtain ⟨hs, hcomp⟩ := (F16.CpfApi.mem_gammaC_iff χ _).mp hC.1
  have hmem : ∀ s, a s ∈ Finset.univ.image a := fun s => Finset.mem_image_of_mem a (Finset.mem_univ s)
  choose x hx using fun s => exists_above cA (hs (hmem s))
  have hie : ∀ s, Internal (2*m+1+2) (DICTA.dict χA (x s)) := fun s => DICTA.dict_internal χA (hx s).1
  let y : Fin (m+1) → Fin (2*m+1) →₀ ℝ := fun s => DICTA.lab (DICTA.wp χA) (2*m+1) (opp (m+2) (DICTA.dict χA (x s)))
  have hyd : ∀ s, DICTA.dict χA (y s) = opp (m+2) (DICTA.dict χA (x s)) := fun s => DICTA.dict_lab χA (internal_opp (hie s))
  have hy : ∀ s, Ab cA cB (y s) (a s) := by
    intro s
    obtain ⟨h1, h2, l, hl, e⟩ := hx s
    refine ⟨DICTA.lab_mem_aPos cA _ (internal_opp (hie s)), h2, l, hl, ?_⟩
    simp only [y]
    rw [pr_lab_opp (hie s), DICTA.lab_dict χA h1, e]
  let S : Finset (Fin (2*m+1) →₀ ℝ) := Finset.univ.image x ∪ Finset.univ.image y
  have hS : ∀ z, z ∈ S ↔ ∃ s, z = x s ∨ z = y s := by
    intro z
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨s, Or.inl rfl⟩
      · exact ⟨s, Or.inr rfl⟩
    · rintro ⟨s, rfl | rfl⟩
      · exact Or.inl ⟨s, rfl⟩
      · exact Or.inr ⟨s, rfl⟩
  have hab : ∀ z s, (z = x s ∨ z = y s) → Ab cA cB z (a s) := by
    rintro z s (rfl | rfl)
    · exact hx s
    · exact hy s
  have hG : S ∈ gammaC χA := by
    refine (F16.CpfApi.mem_gammaC_iff χA _).mpr ⟨fun z hz => ?_, fun z hz w hw hne => ?_⟩
    · obtain ⟨s, h⟩ := (hS z).1 hz
      exact (hab z s h).1
    · obtain ⟨s, h⟩ := (hS z).1 hz
      obtain ⟨t, h'⟩ := (hS w).1 hw
      by_cases hst : s = t
      · subst hst
        rcases h with rfl | rfl <;> rcases h' with rfl | rfl
        · exact absurd rfl hne
        · exact (DICTA.compat_iff χA hn (hx s).1 (hy s).1).2 ⟨hne, by rw [hyd]; exact (not_cross_opp (hie s)).1⟩
        · exact (DICTA.compat_iff χA hn (hy s).1 (hx s).1).2 ⟨hne, by rw [hyd]; exact (not_cross_opp (hie s)).2⟩
        · exact absurd rfl hne
      · exact ab_compat χ (hab z s h) (hab w t h') (hcomp _ (hmem s) _ (hmem t) (fun e => hst (hi e)))
  have hxi : Function.Injective x := fun s t h => hi ((hx s).uniq (by rw [h]; exact hx t))
  have hyi : Function.Injective y := fun s t h => hi ((hy s).uniq (by rw [h]; exact hy t))
  have dinj : ∀ {u v}, u ∈ aPos cA → v ∈ aPos cA → DICTA.dict χA u = DICTA.dict χA v → u = v :=
    fun hu hv h => (DICTA.dict_bijOn χA).injOn hu hv h
  have hle : ∀ D ∈ gammaC χA, D.card ≤ 2*m+1 := fun D hD => by
    have := (F60.gamma_pure cA χA D hD).1
    rwa [Fintype.card_fin] at this
  have hge : 2*m+1 ≤ S.card := by
    let P : Fin (m+1) → Prop := fun s => opp (m+2) (DICTA.dict χA (x s)) = DICTA.dict χA (x s)
    have h1 : (Finset.univ.filter P).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s h t h'
      have hs1 := (Finset.mem_filter.1 h).2
      have ht1 := (Finset.mem_filter.1 h').2
      by_contra hst
      have hne : x s ≠ x t := fun e => hst (hxi e)
      have hcc := ((DICTA.compat_iff χA hn (hx s).1 (hx t).1).1
        (ab_compat χ (hx s) (hx t) (hcomp _ (hmem s) _ (hmem t) (fun e => hst (hi e))))).2
      exact hcc (diam_cross (hie s) (hie t) hs1 ht1 (fun e => hne (dinj (hx s).1 (hx t).1 e)))
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m+1)))) P
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : Disjoint (Finset.univ.image x) ((Finset.univ.filter fun s => ¬ P s).image y) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨t, ht, e⟩ := Finset.mem_image.1 hz'
      have hst : t = s := hi ((hy t).uniq (by rw [e]; exact hx s))
      subst hst
      exact (Finset.mem_filter.1 ht).2 (by change opp _ _ = _; rw [← hyd, e])
    have h4 : (Finset.univ.image x ∪ (Finset.univ.filter fun s => ¬ P s).image y) ⊆ S :=
      Finset.union_subset_union_right (Finset.image_subset_image (Finset.filter_subset _ _))
    have h5 := Finset.card_le_card h4
    rw [Finset.card_union_of_disjoint h3, Finset.card_image_of_injective _ hxi, Finset.card_image_of_injective _ hyi,
      Finset.card_univ, Fintype.card_fin] at h5
    omega
  have hcl : F74.IsCluster χA S := ⟨hG, fun D hD hSD => Finset.eq_of_subset_of_card_le hSD ((hle D hD).trans hge)⟩
  obtain ⟨α, hαi, hαS⟩ := DICTA.cluster_enum χA S hcl
  obtain ⟨T, hT⟩ := DICTA.cluster_to_tri χA hn α hαi (by rw [← hαS]; exact hcl)
  have hαm : ∀ r, α r ∈ S := fun r => by rw [hαS]; exact Finset.mem_image_of_mem α (Finset.mem_univ r)
  have hαe : ∀ z ∈ S, ∃ r, α r = z := fun z hz => by
    rw [hαS] at hz
    obtain ⟨r, -, h⟩ := Finset.mem_image.1 hz
    exact ⟨r, h⟩
  choose c hc using fun s => hαe (x s) ((hS _).2 ⟨s, Or.inl rfl⟩)
  have hαa : ∀ r, α r ∈ aPos cA := fun r => by
    obtain ⟨s, h⟩ := (hS _).1 (hαm r)
    exact (hab _ s h).1
  refine ⟨T, c, α, fun r => ?_, ⟨fun r => ?_, fun s t h => ?_⟩, hαa, hT, fun s => by rw [hc]; exact hx s⟩
  · obtain ⟨s, h | h⟩ := (hS _).1 (hαm r)
    · obtain ⟨r', hr'⟩ := hαe (y s) ((hS _).2 ⟨s, Or.inr rfl⟩)
      exact ⟨r', by rw [hT, hT, hr', h, hyd]⟩
    · obtain ⟨r', hr'⟩ := hαe (x s) ((hS _).2 ⟨s, Or.inl rfl⟩)
      exact ⟨r', by rw [hT, hT, hr', h, hyd, opp_opp' (hie s)]⟩
  · obtain ⟨s, h | h⟩ := (hS _).1 (hαm r)
    · exact ⟨s, Or.inl (by rw [hT, hT, hc, h])⟩
    · exact ⟨s, Or.inr (by rw [hT, hT, hc, h, hyd])⟩
  · rw [hT, hT, hc, hc] at h
    rcases h with h | h
    · exact hxi (dinj (hx s).1 (hx t).1 h)
    · rw [← hyd] at h
      have := dinj (hx s).1 (hy t).1 h
      exact hi ((hx s).uniq (by rw [this]; exact hy t))

theorem sum_reps {n : ℕ} {κ : Type} [Fintype κ] {E : Type} [AddCommMonoid E] {c : κ → Fin n} {s : Equiv.Perm (Fin n)}
    [DecidableEq κ] (e : (κ ⊕ {j : κ // s (c j) ≠ c j}) ≃ Fin n) (h1 : ∀ j, e (.inl j) = c j) (h2 : ∀ j, e (.inr j) = s (c j.1))
    (F : Fin n → E) : ∑ r, F r = ∑ j, (F (c j) + if s (c j) = c j then 0 else F (s (c j))) := by
  classical
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [h1]
  · rw [Finset.sum_congr rfl fun j _ => by rw [h2 j]]
    have : ∀ j, (if s (c j) = c j then (0:E) else F (s (c j))) = if s (c j) ≠ c j then F (s (c j)) else 0 := by
      intro j; by_cases h : s (c j) = c j <;> simp [h]
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (fun j => F (s (c j)))).symm

theorem mSign_succ (cA : CoxeterSystem (CoxeterMatrix.A (2*m+1)) V) (χ : Bicolouring cB) : F79.MSign cB χ := by
  classical
  intro a a' hi hi' hC hC' G hG
  set χA := up cA χ with hχA
  have hn : 0 < 2*m+1 := by omega
  have hK : 2*m+1+3 = 2*(m+2) := size_eq m
  obtain ⟨T, c, α, sT, rc, hα, hT, hab⟩ := cluster_tri cA χ a hi hC
  obtain ⟨T', d, β, sT', rd, hβ, hT', hab'⟩ := cluster_tri cA χ a' hi' hC'
  obtain ⟨σ, hσ, hσ2⟩ := EarLimit.sym_invol hK sT
  obtain ⟨e, he1, he2⟩ := EarLimit.reps_equiv rc hσ hσ2
  have H := EarLimit.liftModel_typeA hn χA
  choose l hl hle using fun s => (hab s).2.2
  choose l' hl' hle' using fun t => (hab' t).2.2
  have hop : ∀ s, pr m (α (σ (c s))) = l s • a s := by
    intro s
    have h1 : DICTA.dict χA (α (σ (c s))) = opp (m+2) (DICTA.dict χA (α (c s))) := by rw [← hT, hσ, hT]
    rw [← hle s, ← DICTA.lab_dict χA (hα (σ (c s))), h1, pr_lab_opp (DICTA.dict_internal χA (hα _)), DICTA.lab_dict χA (hα _)]
  have hab2 : ∀ s, Ab cA cB (α (σ (c s))) (a s) := fun s => ⟨hα _, (hab s).2.1, l s, hl s, hop s⟩
  let sh2 : Fin (m+1) → Fin (m+1) → ℝ := fun s t => (shearEdge T (c s) (T'.diag (d t)) : ℝ) +
    if σ (c s) = c s then 0 else (shearEdge T (c s) (opp (m+2) (T'.diag (d t))) : ℝ)
  -- the window expansion of a' t
  have hexp : ∀ t, l' t • a' t = ∑ s, (sh2 s t * l s) • F79.winLift χ (HXT41.levIdx χ (a' t) + 1) (a s) := by
    intro t
    have h1 := H.expansion α hα T hT (hβ (d t))
    have h2 := congrArg (pr m) h1
    rw [hle' t, map_sum] at h2
    rw [h2, sum_reps e he1 he2]
    refine Finset.sum_congr rfl fun s _ => ?_
    have bd := EarLimit.diag_bd hK T' (d t)
    have bo := EarLimit.opp_lt (K := m+2) bd
    have h3 : shearEdge T (σ (c s)) (T'.diag (d t)) = shearEdge T (c s) (opp (m+2) (T'.diag (d t))) := by
      have := EarLimit.shear_opp hK sT (hσ (c s)) (b := opp (m+2) (T'.diag (d t))) (by omega) (by omega)
      rwa [opp_opp' (T'.internal _)] at this
    rw [map_smul, map_smul, ← hT', ← ab_level χ (hab' t), ab_winLift χ (hab s) _ (hle s), ab_winLift χ (hab2 s) _ (hop s), h3]
    simp only [sh2]
    split_ifs
    · rw [add_zero, add_zero, smul_smul]
    · rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
  -- the window matrix is a rescaled folded shear matrix
  let p : Fin (m+1) → ℝ := fun s => if σ (c s) = c s then 1 else 2
  let p' : Fin (m+1) → ℝ := fun t => if opp (m+2) (T'.diag (d t)) = T'.diag (d t) then 1 else 2
  have hp : ∀ s, 0 < p s := fun s => by simp only [p]; split_ifs <;> norm_num
  have hp' : ∀ t, 0 < p' t := fun t => by simp only [p']; split_ifs <;> norm_num
  have hfold : ∀ s t, sh2 s t * p' t = p s * (foldSh (m+2) T T' c d s t : ℝ) := by
    intro s t
    have bd := EarLimit.diag_bd hK T' (d t)
    have hfix : σ (c s) = c s → shearEdge T (c s) (opp (m+2) (T'.diag (d t))) = shearEdge T (c s) (T'.diag (d t)) := by
      intro h
      have := EarLimit.shear_opp hK sT (hσ (c s)) (b := T'.diag (d t)) (by omega) (by omega)
      rwa [h] at this
    simp only [sh2, p, p', foldSh]
    by_cases h1 : σ (c s) = c s <;> by_cases h2 : opp (m+2) (T'.diag (d t)) = T'.diag (d t)
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false]; rw [hfix h1]; push_cast; ring
    · simp only [h1, h2, ite_true, ite_false]; push_cast; ring
    · simp only [h1, h2, ite_false]; push_cast; ring
  have hGe : ∀ s t, G s t = (l s * p s) * (1 / (l' t * p' t)) * (foldSh (m+2) T T' c d s t : ℝ) := by
    intro s t
    have hb := (EarLimit.winLift_basis cB (irrB m) χ a hi hC (HXT41.levIdx χ (a' t) + 1)).1
    have h0 : ∑ s, (l' t * G s t - sh2 s t * l s) • F79.winLift χ (HXT41.levIdx χ (a' t) + 1) (a s) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul (l' t)]
      rw [← Finset.smul_sum, ← hG t, hexp t, sub_self]
    have h1 := (Fintype.linearIndependent_iff.1 hb) _ h0 s
    have h2 := hfold s t
    have n1 := (hl' t).ne'
    have n2 := (hp' t).ne'
    have h3 : G s t * (l' t * p' t) = l s * (sh2 s t * p' t) := by linear_combination p' t * h1
    rw [h2] at h3
    field_simp
    linear_combination h3
  refine EarLimit.fold_regular_scaled hK sT sT' rc rd (fun s => l s * p s) (fun t => 1 / (l' t * p' t))
    (fun s => mul_pos (hl s) (hp s)) (fun t => one_div_pos.2 (mul_pos (hl' t) (hp' t))) G _ hGe (fun s t => ?_)
  have h1 := DICTA.sin_elapsed χA hn (hα (c s)) (hβ (d t))
  rw [← hT, ← hT'] at h1
  have ho : (χ.order : ℝ) = (χA.order : ℝ) := by
    rw [order_B cA χ, DICTA.typeA_order χA hn]
  rw [ab_elapsed χ (hab s), ab_level χ (hab' t), ho, h1]
  rfl

/-- each Coxeter group of type A_n is finite: an element permutes the n+1 coordinates, and this determines it -/
theorem finite_A {n : ℕ} {U : Type} [Group U] (cs : CoxeterSystem (CoxeterMatrix.A n) U) : Finite U := by
  have key : ∀ w : U, ∃ g : ℕ → ℕ, (∀ z, z ≤ n → g z ≤ n) ∧ ∀ v z, z ≤ n →
      DICTA.edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs w v) z = DICTA.edgeCoordinates n v (g z) := by
    intro w
    induction w using cs.simple_induction_left with
    | one => exact ⟨id, fun z hz => hz, fun v z _ => by simp⟩
    | mul_simple_left w i ih =>
      obtain ⟨g, h1, h2⟩ := ih
      have hs : ∀ z, z ≤ n → Equiv.swap i.val (i.val+1) z ≤ n := by
        intro z hz
        have := i.isLt
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      refine ⟨fun z => g (Equiv.swap i.val (i.val+1) z), fun z hz => h1 _ (hs z hz), fun v z hz => ?_⟩
      rw [map_mul, Module.End.mul_apply, DICTA.coords_reflection, h2 _ _ (hs z hz)]
  choose g h1 h2 using key
  let F : U → Fin (n+1) → Fin (n+1) := fun w z => ⟨g w z.val, Nat.lt_succ_iff.2 (h1 w z.val (Nat.lt_succ_iff.1 z.isLt))⟩
  refine Finite.of_injective F fun w w' h => ?_
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro v
  apply DICTA.edgeCoordinates_injective n
  funext z
  by_cases hz : z ≤ n
  · have h3 := congrArg Fin.val (congrFun h ⟨z, by omega⟩)
    simp only [F] at h3
    rw [h2 w v z hz, h2 w' v z hz, h3]
  · rw [DICTA.coords_apply, DICTA.coords_apply, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

/-- for each n, each Coxeter system of type B_n = C_n and each colouring, the elapsed-time
sine weights do not change the sign of the determinant of the window matrix. -/
theorem mSign_typeB (n : ℕ) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
    (χ : Bicolouring cs) : F79.MSign cs χ := by
  rcases n with _ | m
  · intro a a' _ _ _ _ G _
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty]
  · haveI := finite_A (CoxeterMatrix.A (2*m+1)).toCoxeterSystem
    exact mSign_succ (CoxeterMatrix.A (2*m+1)).toCoxeterSystem χ

end FOLDB

namespace FidFold

open F16
open scoped BigOperators

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the level is
that of the direction -/
noncomputable def lenLift {cs : CoxeterSystem M W} (χ : Bicolouring cs) (len : (B →₀ ℝ) → ℝ) (θ : ℕ) (a : B →₀ ℝ) : B →₀ ℝ :=
  if HXT41.levIdx χ a ≤ θ then len a • a
  else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) (len a • a)

theorem lenLift_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) (len : (B →₀ ℝ) → ℝ) (θ : ℕ) (a : B →₀ ℝ) :
    lenLift χ len θ a = len a • F79.winLift χ θ a := by
  unfold lenLift F79.winLift
  split_ifs
  · rfl
  · rw [map_smul, smul_neg]

/-- the sign law does not see the lengths of the roots -/
theorem mSign_len {cs : CoxeterSystem M W} (χ : Bicolouring cs) (h : F79.MSign cs χ)
    (len : (B →₀ ℝ) → ℝ) (hl : ∀ v, 0 < len v) (a a' : B → B →₀ ℝ) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : F74.IsCluster χ (Finset.univ.image a)) (hC' : F74.IsCluster χ (Finset.univ.image a'))
    (G : Matrix B B ℝ) (hG : ∀ j, len (a' j) • a' j = ∑ i, G i j • lenLift χ len (HXT41.levIdx χ (a' j) + 1) (a i)) :
    SignType.sign (Matrix.det (Matrix.of fun i j => Real.sin (Real.pi *
        (F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j)) =
      SignType.sign (Matrix.det G) := by
  have h1 := h a a' ha ha' hC hC' (Matrix.of fun i j => len (a i) * (len (a' j))⁻¹ * G i j) (by
    intro j
    have hj := congrArg (fun v => (len (a' j))⁻¹ • v) (hG j)
    simp only [smul_smul, inv_mul_cancel₀ (hl (a' j)).ne', one_smul, Finset.smul_sum] at hj
    refine hj.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [lenLift_eq, smul_smul, Matrix.of_apply]
    congr 1; ring)
  have fac : ∀ N : Matrix B B ℝ, (Matrix.of fun i j => len (a i) * (len (a' j))⁻¹ * N i j).det =
      ((∏ i, len (a i)) * ∏ j, (len (a' j))⁻¹) * N.det := by
    intro N
    have e : (Matrix.of fun i j => len (a i) * (len (a' j))⁻¹ * N i j) =
        Matrix.diagonal (fun i => len (a i)) * N * Matrix.diagonal (fun j => (len (a' j))⁻¹) := by
      ext i j; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
    rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]; ring
  have p : 0 < (∏ i, len (a i)) * ∏ j, (len (a' j))⁻¹ :=
    mul_pos (Finset.prod_pos fun i _ => hl _) (Finset.prod_pos fun j _ => inv_pos.2 (hl _))
  have e2 : (Matrix.of fun i j => Real.sin (Real.pi *
        (F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) *
          (Matrix.of fun i j => len (a i) * (len (a' j))⁻¹ * G i j) i j) =
      Matrix.of fun i j => len (a i) * (len (a' j))⁻¹ * (Matrix.of fun i j => Real.sin (Real.pi *
        (F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j) i j := by
    ext i j; simp only [Matrix.of_apply]; ring
  have q : ∀ x : ℝ, SignType.sign (((∏ i, len (a i)) * ∏ j, (len (a' j))⁻¹) * x) = SignType.sign x := fun x => by
    rw [sign_mul ((∏ i, len (a i)) * ∏ j, (len (a' j))⁻¹) x, sign_pos p, one_mul]
  rw [e2, fac, fac, q, q] at h1
  exact h1
end

/-- `len` is the length function of the
root system (B_n: 1 on the orbit of the last simple root, sqrt 2 on the others; C_n: sqrt 2 on the orbit of the last, 1 on the others). -/
theorem sign1_crystallographic_BC (n : ℕ) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
    (χ : Bicolouring cs) (len : (Fin n →₀ ℝ) → ℝ) (hl : ∀ v, 0 < len v) (a a' : Fin n → Fin n →₀ ℝ)
    (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : F74.IsCluster χ (Finset.univ.image a)) (hC' : F74.IsCluster χ (Finset.univ.image a'))
    (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ j, len (a' j) • a' j = ∑ i, G i j • lenLift χ len (HXT41.levIdx χ (a' j) + 1) (a i)) :
    SignType.sign (Matrix.det (Matrix.of fun i j => Real.sin (Real.pi *
        (F79.elapsed χ (HXT41.levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j)) =
      SignType.sign (Matrix.det G) :=
  mSign_len χ (FOLDB.mSign_typeB n W cs χ) len hl a a' ha ha' hC hC' G hG

end FidFold
