/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D9

open F26

/-- `-1 ∈ W`, that is, some `w ∈ W` acts as `-1` on `V = B →₀ ℝ` in
the geometric representation. -/
def UNIT_D9 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ b : B, D1.IsBranch M b → Nat.card (D1.Arm M b) = 3 →
    (∀ A : D1.Arm M b, Odd A.supp.ncard) →
    ∃ w : W, ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w v = -v

end D9

-- ===== part A =====

namespace HXD9A
open F26

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

/-- the form value of a root with itself is 1 -/
theorem root_self (cs : CoxeterSystem M W) {u : B →₀ ℝ} (hu : u ∈ roots cs) :
    CoxeterMatrix.geometricForm M u u = 1 := by
  obtain ⟨w, i, rfl⟩ := hu
  rw [Glue.geometricForm_geometricRepresentation, Glue.geometricForm_simpleRoot_self]

/-- the reflection in a root is in W -/
theorem refl_mem (cs : CoxeterSystem M W) {u : B →₀ ℝ} (hu : u ∈ roots cs) :
    ∃ t : W, ∀ v, CoxeterSystem.geometricRepresentation cs t v =
      v - (2 * CoxeterMatrix.geometricForm M u v) • u := by
  obtain ⟨w, i, rfl⟩ := hu
  refine ⟨w * cs.simple i * w⁻¹, fun v => ?_⟩
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
    Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
    Glue.geometricRepresentation_apply_inv_apply]
  have h := Glue.geometricForm_geometricRepresentation cs w (simpleRoot i)
    (CoxeterSystem.geometricRepresentation cs w⁻¹ v)
  rw [Glue.geometricRepresentation_apply_inv_apply] at h
  rw [← h]

theorem prod_neg {ι : Type} [Fintype ι] [DecidableEq ι] (cs : CoxeterSystem M W) (u : ι → B →₀ ℝ)
    (hroot : ∀ i, u i ∈ roots cs)
    (horth : ∀ i j, i ≠ j → CoxeterMatrix.geometricForm M (u i) (u j) = 0) :
    ∀ s : Finset ι, ∃ w : W, (∀ j ∈ s, CoxeterSystem.geometricRepresentation cs w (u j) = -u j) ∧
      (∀ j ∉ s, CoxeterSystem.geometricRepresentation cs w (u j) = u j) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp, fun j _ => by rw [Glue.geometricRepresentation_one_apply]⟩
  | insert a s ha ih =>
    obtain ⟨w, hw1, hw0⟩ := ih
    obtain ⟨t, ht⟩ := refl_mem cs (hroot a)
    refine ⟨t * w, ?_, ?_⟩
    · intro j hj
      rw [Glue.geometricRepresentation_mul_apply]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hw0 j ha, ht, root_self cs (hroot j)]
        simp
        module
      · have hne : a ≠ j := fun h => ha (h ▸ hj)
        rw [hw1 j hj, map_neg, ht, horth a j hne]
        simp
    · intro j hj
      rw [Finset.mem_insert, not_or] at hj
      rw [Glue.geometricRepresentation_mul_apply, hw0 j hj.2, ht, horth a j (Ne.symm hj.1)]
      simp

theorem exists_neg_one {ι : Type} [Fintype ι] (cs : CoxeterSystem M W) (hcard : Fintype.card ι = Fintype.card B)
    (u : ι → B →₀ ℝ) (hroot : ∀ i, u i ∈ roots cs)
    (horth : ∀ i j, i ≠ j → CoxeterMatrix.geometricForm M (u i) (u j) = 0) :
    ∃ w : W, ∀ v, CoxeterSystem.geometricRepresentation cs w v = -v := by
  classical
  obtain ⟨w, hw1, -⟩ := prod_neg cs u hroot horth Finset.univ
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := congrArg (fun x => CoxeterMatrix.geometricForm M (u j) x) hg
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    rw [Finset.sum_eq_single j] at h
    · rw [root_self cs (hroot j)] at h; simpa using h
    · intro i _ hij
      rw [horth j i (Ne.symm hij)]; simp
    · simp
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    rw [hcard, Module.finrank_finsupp_self]
  refine ⟨w, fun v => ?_⟩
  have : (CoxeterSystem.geometricRepresentation cs w) = -(LinearMap.id) := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨j, rfl⟩
    simpa using hw1 j (Finset.mem_univ j)
  simpa using congrArg (fun f => f v) this

end
end HXD9A

-- ===== part C =====

namespace HXD9C
open F26

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

noncomputable def eta (y : ℕ → B) (f f' : B) : ℕ → B →₀ ℝ
  | 0 => simpleRoot (y 0) + simpleRoot f + simpleRoot f'
  | j+1 => eta y f f' j + simpleRoot (y (j+1)) + simpleRoot (y j)

/-- the Gram pattern of the path y_0..y_p with the two one-node arms f, f' hanging at y_0 -/
structure PathData (M : CoxeterMatrix B) (p : ℕ) (y : ℕ → B) (f f' : B) : Prop where
  hg : ∀ m i, m ≤ p → i ≤ p → CoxeterMatrix.geometricForm M (simpleRoot (y m)) (simpleRoot (y i)) =
    if m = i then 1 else if m + 1 = i ∨ i + 1 = m then -1/2 else 0
  hc : ∀ i, i ≤ p → CoxeterMatrix.geometricForm M (simpleRoot (y i)) (simpleRoot f) =
    if i = 0 then -1/2 else 0
  hc' : ∀ i, i ≤ p → CoxeterMatrix.geometricForm M (simpleRoot (y i)) (simpleRoot f') =
    if i = 0 then -1/2 else 0
  hcc : CoxeterMatrix.geometricForm M (simpleRoot f) (simpleRoot f') = 0

section
variable {p : ℕ} {y : ℕ → B} {f f' : B}

theorem root_add (cs : CoxeterSystem M W) {x : B →₀ ℝ} (hx : x ∈ roots cs) (i : B)
    (h : CoxeterMatrix.geometricForm M (simpleRoot i) x = -1/2) : x + simpleRoot i ∈ roots cs := by
  have h1 := Glue.geometricRepresentation_mem_roots cs (cs.simple i) hx
  rw [Glue.geometricRepresentation_simple_apply, h] at h1
  have e : x - (2 * (-1/2:ℝ)) • simpleRoot i = x + simpleRoot i := by module
  rwa [e] at h1

theorem E_formula (hd : PathData M p y f f') : ∀ j, j ≤ p → ∀ m, m ≤ p →
    CoxeterMatrix.geometricForm M (simpleRoot (y m)) (eta y f f' j) =
      if m = j + 1 then -1/2 else if m + 1 = j then 1/2 else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ m hm
    simp only [eta, map_add]
    rw [hd.hg m 0 hm (Nat.zero_le _), hd.hc m hm, hd.hc' m hm]
    split_ifs <;> first | contradiction | omega | (norm_num; done) | (simp only [or_false, false_or] at *; omega) | (exfalso; omega)
  | succ j ih =>
    intro hj m hm
    simp only [eta, map_add]
    rw [ih (by omega) m hm, hd.hg m (j+1) hm hj, hd.hg m j hm (by omega)]
    split_ifs <;> first | contradiction | omega | (norm_num; done) | (simp only [or_false, false_or] at *; omega) | (exfalso; omega)

theorem K_formula (hd : PathData M p y f f') (hc : ∀ i, i ≤ p →
      CoxeterMatrix.geometricForm M (simpleRoot (y i)) (simpleRoot f) = if i = 0 then -1/2 else 0)
    (hself : CoxeterMatrix.geometricForm M (simpleRoot f) (simpleRoot f) = 1)
    (hcross : CoxeterMatrix.geometricForm M (simpleRoot f) (simpleRoot f') = 0) :
    ∀ j, j ≤ p → CoxeterMatrix.geometricForm M (simpleRoot f) (eta y f f' j) = if j = 0 then 1/2 else 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [eta, map_add]
    rw [Glue.geometricForm_comm (M := M) (simpleRoot f) (simpleRoot (y 0)), hc 0 (Nat.zero_le _), hself, hcross]
    norm_num
  | succ j ih =>
    intro hj
    simp only [eta, map_add]
    rw [ih (by omega), Glue.geometricForm_comm (M := M) (simpleRoot f) (simpleRoot (y (j+1))),
      Glue.geometricForm_comm (M := M) (simpleRoot f) (simpleRoot (y j)), hc (j+1) hj, hc j (by omega)]
    split_ifs <;> first | contradiction | omega | (norm_num; done) | (simp only [or_false, false_or] at *; omega) | (exfalso; omega)

theorem F_formula (hd : PathData M p y f f')
    (hK : ∀ j, j ≤ p → CoxeterMatrix.geometricForm M (simpleRoot f) (eta y f f' j) = if j = 0 then 1/2 else 0)
    (hK' : ∀ j, j ≤ p → CoxeterMatrix.geometricForm M (simpleRoot f') (eta y f f' j) = if j = 0 then 1/2 else 0) :
    ∀ j', j' ≤ p → ∀ j, j ≤ p → CoxeterMatrix.geometricForm M (eta y f f' j) (eta y f f' j') =
      if j = j' then 1 else if j + 1 = j' ∨ j' + 1 = j then 1/2 else 0 := by
  intro j' hj' j
  induction j with
  | zero =>
    intro _
    simp only [eta, map_add, LinearMap.add_apply]
    rw [E_formula hd j' hj' 0 (Nat.zero_le _), hK j' hj', hK' j' hj']
    clear hd hK hK'
    split_ifs <;> first | contradiction | omega | (norm_num; done) | (simp only [or_false, false_or] at *; omega)
  | succ j ih =>
    intro hj
    simp only [eta, map_add, LinearMap.add_apply]
    rw [ih (by omega), E_formula hd j' hj' (j+1) hj, E_formula hd j' hj' j (by omega)]
    clear ih hd hK hK'
    split_ifs <;> first | contradiction | omega | (norm_num; done) | (simp only [or_false, false_or] at *; omega) | (exfalso; omega)

theorem K'_formula (hd : PathData M p y f f')
    (hself : CoxeterMatrix.geometricForm M (simpleRoot f') (simpleRoot f') = 1) :
    ∀ j, j ≤ p → CoxeterMatrix.geometricForm M (simpleRoot f') (eta y f f' j) = if j = 0 then 1/2 else 0 := by
  have hcross : CoxeterMatrix.geometricForm M (simpleRoot f') (simpleRoot f) = 0 := by
    rw [Glue.geometricForm_comm]; exact hd.hcc
  intro j
  induction j with
  | zero =>
    intro _
    simp only [eta, map_add, LinearMap.add_apply]
    rw [Glue.geometricForm_comm (M := M) (simpleRoot f') (simpleRoot (y 0)), hd.hc' 0 (Nat.zero_le _), hself, hcross]
    norm_num
  | succ j ih =>
    intro hj
    simp only [eta, map_add, LinearMap.add_apply]
    rw [ih (by omega), Glue.geometricForm_comm (M := M) (simpleRoot f') (simpleRoot (y (j+1))),
      Glue.geometricForm_comm (M := M) (simpleRoot f') (simpleRoot (y j)), hd.hc' (j+1) hj, hd.hc' j (by omega)]
    split_ifs <;> first | contradiction | omega | (norm_num; done) | (simp only [or_false, false_or] at *; omega) | (exfalso; omega)

theorem eta_root (cs : CoxeterSystem M W) (hd : PathData M p y f f') :
    ∀ j, j ≤ p → eta y f f' j ∈ roots cs := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [eta]
    have h1 : CoxeterMatrix.geometricForm M (simpleRoot f) (simpleRoot (y 0)) = -1/2 := by
      rw [Glue.geometricForm_comm, hd.hc 0 (Nat.zero_le _)]; simp
    have h2 : CoxeterMatrix.geometricForm M (simpleRoot f') (simpleRoot (y 0) + simpleRoot f) = -1/2 := by
      rw [map_add, Glue.geometricForm_comm (M := M) (simpleRoot f') (simpleRoot (y 0)),
        Glue.geometricForm_comm (M := M) (simpleRoot f') (simpleRoot f), hd.hc' 0 (Nat.zero_le _), hd.hcc]
      simp
    exact root_add cs (root_add cs (Glue.simpleRoot_mem_roots cs (y 0)) f h1) f' h2
  | succ j ih =>
    intro hj
    simp only [eta]
    have h1 : CoxeterMatrix.geometricForm M (simpleRoot (y (j+1))) (eta y f f' j) = -1/2 := by
      rw [E_formula hd j (by omega) (j+1) hj]; simp
    have h2 : CoxeterMatrix.geometricForm M (simpleRoot (y j)) (eta y f f' j + simpleRoot (y (j+1))) = -1/2 := by
      rw [map_add, E_formula hd j (by omega) j (by omega), hd.hg j (j+1) (by omega) hj]
      simp
    exact root_add cs (root_add cs (ih (by omega)) (y (j+1)) h1) (y j) h2

/-- the orthogonal system: y_{2m+1}, eta_{2m+1} (m = 0..k), f, f' -/
noncomputable def uvec (y : ℕ → B) (f f' : B) (k : ℕ) :
    Fin (k+1) ⊕ Fin (k+1) ⊕ Bool → B →₀ ℝ
  | Sum.inl m => simpleRoot (y (2 * m.val + 1))
  | Sum.inr (Sum.inl m) => eta y f f' (2 * m.val + 1)
  | Sum.inr (Sum.inr b) => if b then simpleRoot f' else simpleRoot f

theorem exists_orth (cs : CoxeterSystem M W) {k : ℕ} (hd : PathData M (2 * k + 1) y f f') :
    (∀ i, uvec y f f' k i ∈ roots cs) ∧
    ∀ i j, i ≠ j → CoxeterMatrix.geometricForm M (uvec y f f' k i) (uvec y f f' k j) = 0 := by
  have hK := K_formula hd hd.hc (Glue.geometricForm_simpleRoot_self f) hd.hcc
  have hK' := K'_formula hd (Glue.geometricForm_simpleRoot_self f')
  have hE := E_formula hd
  have hF := F_formula hd hK hK'
  have hcomm := fun x z => Glue.geometricForm_comm (M := M) x z
  constructor
  · rintro (m | m | b)
    · exact Glue.simpleRoot_mem_roots cs _
    · exact eta_root cs hd _ (by have := m.2; omega)
    · cases b <;> exact Glue.simpleRoot_mem_roots cs _
  · -- the six kinds of pairs
    have yy : ∀ m m' : Fin (k+1), m ≠ m' → CoxeterMatrix.geometricForm M (simpleRoot (y (2 * m.val + 1)))
        (simpleRoot (y (2 * m'.val + 1))) = 0 := by
      intro m m' h
      have h1 := m.2; have h2 := m'.2
      have : m.val ≠ m'.val := fun e => h (Fin.ext e)
      rw [hd.hg _ _ (by omega) (by omega)]
      split_ifs <;> first | rfl | (exfalso; omega)
    have ye : ∀ m m' : Fin (k+1), CoxeterMatrix.geometricForm M (simpleRoot (y (2 * m.val + 1)))
        (eta y f f' (2 * m'.val + 1)) = 0 := by
      intro m m'
      have h1 := m.2; have h2 := m'.2
      rw [hE (2 * m'.val + 1) (by omega) _ (by omega)]
      split_ifs <;> first | rfl | (exfalso; omega)
    have yc : ∀ m : Fin (k+1), CoxeterMatrix.geometricForm M (simpleRoot (y (2 * m.val + 1))) (simpleRoot f) = 0 := by
      intro m; have h1 := m.2
      rw [hd.hc _ (by omega)]; split_ifs <;> first | rfl | (exfalso; omega)
    have yc' : ∀ m : Fin (k+1), CoxeterMatrix.geometricForm M (simpleRoot (y (2 * m.val + 1))) (simpleRoot f') = 0 := by
      intro m; have h1 := m.2
      rw [hd.hc' _ (by omega)]; split_ifs <;> first | rfl | (exfalso; omega)
    have ee : ∀ m m' : Fin (k+1), m ≠ m' → CoxeterMatrix.geometricForm M (eta y f f' (2 * m.val + 1))
        (eta y f f' (2 * m'.val + 1)) = 0 := by
      intro m m' h
      have h1 := m.2; have h2 := m'.2
      have : m.val ≠ m'.val := fun e => h (Fin.ext e)
      rw [hF _ (by omega) _ (by omega)]
      split_ifs <;> first | rfl | (exfalso; omega)
    have ec : ∀ m : Fin (k+1), CoxeterMatrix.geometricForm M (simpleRoot f) (eta y f f' (2 * m.val + 1)) = 0 := by
      intro m; have h1 := m.2
      rw [hK _ (by omega)]; split_ifs <;> first | rfl | (exfalso; omega)
    have ec' : ∀ m : Fin (k+1), CoxeterMatrix.geometricForm M (simpleRoot f') (eta y f f' (2 * m.val + 1)) = 0 := by
      intro m; have h1 := m.2
      rw [hK' _ (by omega)]; split_ifs <;> first | rfl | (exfalso; omega)
    have cc' : CoxeterMatrix.geometricForm M (simpleRoot f') (simpleRoot f) = 0 := by
      rw [hcomm]; exact hd.hcc
    rintro (m | m | b) (m' | m' | b') hne
    · exact yy m m' (fun e => hne (by rw [e]))
    · exact ye m m'
    · cases b' with
      | false => exact yc m
      | true => exact yc' m
    · rw [hcomm]; exact ye m' m
    · exact ee m m' (fun e => hne (by rw [e]))
    · cases b' with
      | false => rw [hcomm]; exact ec m
      | true => rw [hcomm]; exact ec' m
    · cases b with
      | false => rw [hcomm]; exact yc m'
      | true => rw [hcomm]; exact yc' m'
    · cases b with
      | false => exact ec m'
      | true => exact ec' m'
    · cases b <;> cases b'
      · exact absurd rfl hne
      · exact hd.hcc
      · exact cc'
      · exact absurd rfl hne
end
end HXD9C

namespace HXD9G
open F26

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

theorem three_nbrs {b : B} (hbr : ∀ c, 3 ≤ ((coxeterGraph M).neighborSet c).ncard → c = b)
    {x p q r : B} (hp : (coxeterGraph M).Adj x p) (hq : (coxeterGraph M).Adj x q)
    (hr : (coxeterGraph M).Adj x r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : x = b := by
  apply hbr
  have hsub : ({p, q, r} : Set B) ⊆ (coxeterGraph M).neighborSet x := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    show (coxeterGraph M).Adj x z
    rcases hz with h | h | h <;> rw [h] <;> assumption
  have h3 : ({p, q, r} : Set B).ncard = 3 := Set.ncard_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  exact h3 ▸ Set.ncard_le_ncard hsub

theorem four_nbrs {b : B} (hdeg : ((coxeterGraph M).neighborSet b).ncard = 3)
    {p q r s : B} (hp : (coxeterGraph M).Adj b p) (hq : (coxeterGraph M).Adj b q)
    (hr : (coxeterGraph M).Adj b r) (hs : (coxeterGraph M).Adj b s)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) : False := by
  have hsub : ({p, q, r, s} : Set B) ⊆ (coxeterGraph M).neighborSet b := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    show (coxeterGraph M).Adj b z
    rcases hz with h | h | h | h <;> rw [h] <;> assumption
  have h4 : ({p, q, r, s} : Set B).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hpq, hpr, hps]),
      Set.ncard_insert_of_notMem (by simp [hqr, hqs]), Set.ncard_pair hrs]
  have := Set.ncard_le_ncard hsub
  omega

theorem arm_nbr {b : B} (hconn : (coxeterGraph M).Connected) (A : D1Aux.Hb M b |>.ConnectedComponent)
    (hA : A.supp.Nonempty) : ∃ x, (coxeterGraph M).Adj b x ∧ D1Aux.InArm A x := by
  have hmem : ∀ (x : ↥({b}ᶜ : Set B)), x ∈ A.supp ↔ (D1Aux.Hb M b).connectedComponentMk x = A :=
    fun x => Iff.rfl
  obtain ⟨y0, hy0⟩ := hA
  obtain ⟨w⟩ := hconn.preconnected y0.1 b
  have hy0A : D1Aux.InArm A y0.1 := ⟨y0.2, (hmem y0).mp hy0⟩
  have hbA : ¬ D1Aux.InArm A b := fun h => h.ne rfl
  obtain ⟨s, hs, t, ht, hadj⟩ :=
    D1Aux.boundary (coxeterGraph M) (S := {z | D1Aux.InArm A z}) hy0A hbA ⟨w⟩
  have htb : t = b := by
    by_contra htb
    exact ht (D1Aux.inArm_of_adj hs hadj htb)
  rw [htb] at hadj
  exact ⟨s, hadj.symm, hs⟩

structure IsPath (M : CoxeterMatrix B) (b : B) (A : (D1Aux.Hb M b).ConnectedComponent) (L : ℕ) (y : ℕ → B) : Prop where
  y0 : y 0 = b
  inj : ∀ s t, s ≤ L → t ≤ L → y s = y t → s = t
  adj : ∀ t, t < L → (coxeterGraph M).Adj (y t) (y (t+1))
  inA : ∀ t, 1 ≤ t → t ≤ L → D1Aux.InArm A (y t)

theorem path_extend {b : B} (hbr : ∀ c, 3 ≤ ((coxeterGraph M).neighborSet c).ncard → c = b)
    (A : (D1Aux.Hb M b).ConnectedComponent) {L : ℕ} (hL1 : 1 ≤ L) (hL : L < A.supp.ncard) {y : ℕ → B}
    (hy : IsPath M b A L y) : ∃ y' : ℕ → B, IsPath M b A (L+1) y' := by
  classical
  let S' : Set B := y '' Set.Icc 1 L
  have hS'b : S' ⊆ ({b}ᶜ : Set B) := by
    rintro _ ⟨t, ht, rfl⟩
    intro h
    have : t = 0 := hy.inj t 0 ht.2 (Nat.zero_le _) (by rw [hy.y0]; exact h)
    have := ht.1
    omega
  let S : Set ↥({b}ᶜ : Set B) := Subtype.val ⁻¹' S'
  have hSc : S.ncard = L := by
    show (Subtype.val ⁻¹' S').ncard = L
    rw [Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      (by rw [Subtype.range_coe]; exact hS'b)]
    rw [Set.InjOn.ncard_image (by intro s hs t ht h; exact hy.inj s t hs.2 ht.2 h)]
    have : Set.Icc 1 L = ((Finset.Icc 1 L : Finset ℕ) : Set ℕ) := by simp
    rw [this, Set.ncard_coe_finset]; simp
  have hSA : S ⊆ A.supp := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨h, hmk⟩ := hy.inA t ht.1 ht.2
    have : x = ⟨y t, h⟩ := Subtype.ext hxt.symm
    rw [this]; exact hmk
  have hx1 : (⟨y 1, hS'b ⟨1, ⟨le_refl _, hL1⟩, rfl⟩⟩ : ↥({b}ᶜ : Set B)) ∈ S := ⟨1, ⟨le_refl _, hL1⟩, rfl⟩
  obtain ⟨s, hs, t, ht, htA, hadj⟩ := D1Aux.arm_out (D1Aux.Hb M b) A S hSA (by rw [hSc]; exact hL) hx1
  obtain ⟨k, hk, hsk⟩ := hs
  have hadj' : (coxeterGraph M).Adj (y k) t.1 := by rw [hsk]; exact hadj
  have htb : t.1 ≠ b := t.2
  have htS : ∀ n, 1 ≤ n → n ≤ L → t.1 ≠ y n := fun n h1 h2 e => ht ⟨n, ⟨h1, h2⟩, e.symm⟩
  have htne : ∀ n, n ≤ L → t.1 ≠ y n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [hy.y0]; exact htb
    · exact htS n hpos hn
  have hk1 := hk.1
  have hkL' := hk.2
  by_cases hkL : k < L
  · exfalso
    have hk0 : y k ≠ b := fun e => by
      have := hy.inj k 0 hk.2 (Nat.zero_le _) (by rw [hy.y0]; exact e); omega
    apply hk0
    have a1 : (coxeterGraph M).Adj (y k) (y (k-1)) := by
      have := hy.adj (k-1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      exact this.symm
    have a2 : (coxeterGraph M).Adj (y k) (y (k+1)) := hy.adj k hkL
    exact three_nbrs hbr a1 a2 hadj'
      (fun e => by have := hy.inj _ _ (by omega) (by omega) e; omega)
      (fun e => htne (k-1) (by omega) e.symm)
      (fun e => htne (k+1) (by omega) e.symm)
  · have hkeq : k = L := by omega
    subst hkeq
    classical
    refine ⟨fun n => if n ≤ k then y n else t.1, ?_, ?_, ?_, ?_⟩
    · simp [hy.y0]
    · intro s' t' hs' ht' h
      by_cases h1 : s' ≤ k <;> by_cases h2 : t' ≤ k <;> simp only [h1, h2, ite_true, ite_false] at h
      · exact hy.inj s' t' h1 h2 h
      · exfalso; exact htne s' h1 h.symm
      · exfalso; exact htne t' h2 h
      · omega
    · intro t' ht'
      by_cases h1 : t' < k
      · have e1 : t' ≤ k := by omega
        have e2 : t' + 1 ≤ k := by omega
        simp only [e1, e2, ite_true]
        exact hy.adj t' h1
      · have e : t' = k := by omega
        subst e
        simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
        exact hadj'
    · intro t' h1 h2
      by_cases h3 : t' ≤ k
      · simp only [h3, ite_true]; exact hy.inA t' h1 h3
      · simp only [h3, ite_false]; exact ⟨t.2, htA⟩

theorem path_exists {b : B} (hconn : (coxeterGraph M).Connected)
    (hbr : ∀ c, 3 ≤ ((coxeterGraph M).neighborSet c).ncard → c = b)
    (A : (D1Aux.Hb M b).ConnectedComponent) (hA : 1 ≤ A.supp.ncard) :
    ∀ L, 1 ≤ L → L ≤ A.supp.ncard → ∃ y : ℕ → B, IsPath M b A L y := by
  classical
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
    intro _ hL
    rcases Nat.eq_zero_or_pos L with rfl | hpos
    · obtain ⟨x, hxadj, hxA⟩ := arm_nbr hconn A (Set.nonempty_of_ncard_ne_zero (by omega))
      refine ⟨fun n => if n = 0 then b else x, ?_, ?_, ?_, ?_⟩
      · simp
      · intro s t hs ht h
        have hxb : x ≠ b := hxA.ne
        by_cases h1 : s = 0 <;> by_cases h2 : t = 0 <;> simp only [h1, h2, ite_true, ite_false] at h
        · omega
        · exact absurd h.symm hxb
        · exact absurd h hxb
        · omega
      · intro t ht
        have : t = 0 := by omega
        subst this
        simpa using hxadj
      · intro t h1 h2
        have : t = 1 := by omega
        subst this
        simpa using hxA
    · obtain ⟨y, hy⟩ := ih hpos (by omega)
      exact path_extend hbr A hpos (by omega) hy

theorem card_arms {b : B} (Af Af' A : (D1Aux.Hb M b).ConnectedComponent)
    (h1 : Af ≠ Af') (h2 : Af ≠ A) (h3 : Af' ≠ A) (huniv : ∀ C, C = Af ∨ C = Af' ∨ C = A) :
    Fintype.card B = 1 + Af.supp.ncard + Af'.supp.ncard + A.supp.ncard := by
  classical
  haveI : Fintype (D1Aux.Hb M b).ConnectedComponent := Fintype.ofFinite _
  have e1 : Nat.card ↥({b}ᶜ : Set B) = ∑ C : (D1Aux.Hb M b).ConnectedComponent, C.supp.ncard := by
    have e := Equiv.sigmaFiberEquiv ((D1Aux.Hb M b).connectedComponentMk)
    rw [← Nat.card_congr e, Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro C _
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.refl _)
  have e2 : (Finset.univ : Finset (D1Aux.Hb M b).ConnectedComponent) = {Af, Af', A} := by
    ext C; simp [huniv C]
  rw [e2, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
    Finset.sum_singleton] at e1
  have e3 := Set.ncard_add_ncard_compl ({b} : Set B)
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at e3
  rw [e1] at e3
  rw [← Nat.card_eq_fintype_card]
  omega

end HXD9G

namespace HXD9G
open F26

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

open Classical in
theorem gram (hlab : ∀ i j, (coxeterGraph M).Adj i j → M i j = 3) (x z : B) :
    CoxeterMatrix.geometricForm M (simpleRoot x) (simpleRoot z) =
      if x = z then 1 else if (coxeterGraph M).Adj x z then -1/2 else 0 := by
  by_cases h : x = z
  · subst h; simp [Glue.geometricForm_simpleRoot_self]
  · rw [Glue.geometricForm_simpleRoot_simpleRoot]
    by_cases ha : (coxeterGraph M).Adj x z
    · rw [hlab x z ha]
      simp [h, ha, Real.cos_pi_div_three]
      norm_num
    · have h2 : M x z = 2 := by
        have := D1Aux.adj_iff M x z
        by_contra hne
        exact ha (this.mpr ⟨h, hne⟩)
      rw [h2]
      simp [h, ha, Real.cos_pi_div_two]

theorem big_of_odd {n : ℕ} (h : Odd n) (h1 : n ≠ 1) : 3 ≤ n := by
  obtain ⟨m, rfl⟩ := h; omega

end HXD9G

namespace HXD9G
open F26

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

open Classical in
theorem graph_data {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (b : B) (hb : D1.IsBranch M b) (h3 : Nat.card (D1.Arm M b) = 3)
    (hodd : ∀ A : D1.Arm M b, Odd A.supp.ncard) :
    ∃ (k : ℕ) (y : ℕ → B) (f f' : B), HXD9C.PathData M (2 * k + 1) y f f' ∧ Fintype.card B = 2 * k + 4 := by
  obtain ⟨⟨⟨hconn0, hacyc⟩, huniq, hdeg, hlab⟩, hone, hthree⟩ := D1.unitProof_D1 B W M cs hirr
  have hconn : (coxeterGraph M).Connected := hirr.2
  have hbr : ∀ c, 3 ≤ ((coxeterGraph M).neighborSet c).ncard → c = b := fun c hc => huniq c b hc hb
  have hdegb := hdeg b hb
  have hlab' := hlab b hb
  haveI : Fintype (D1.Arm M b) := Fintype.ofFinite _
  have hc3 : (Finset.univ : Finset (D1.Arm M b)).card = 3 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact h3
  obtain ⟨x, y1, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp hc3
  have hall : ∀ C : D1.Arm M b, C = x ∨ C = y1 ∨ C = z := by
    intro C
    have := Finset.mem_univ C
    rw [huniv] at this
    simpa using this
  have hbig : ∀ P Q : D1.Arm M b, P ≠ Q → P.supp.ncard = 1 ∨ Q.supp.ncard = 1 := by
    intro P Q hPQ
    by_contra hcon
    push_neg at hcon
    exact hPQ (hthree b hb P Q (big_of_odd (hodd P) hcon.1) (big_of_odd (hodd Q) hcon.2))
  obtain ⟨Af, Af', A, h1, h2, h3', hs1, hs1', hall'⟩ : ∃ Af Af' A : D1.Arm M b, Af ≠ Af' ∧ Af ≠ A ∧
      Af' ≠ A ∧ Af.supp.ncard = 1 ∧ Af'.supp.ncard = 1 ∧ ∀ C, C = Af ∨ C = Af' ∨ C = A := by
    by_cases hx : x.supp.ncard = 1
    · by_cases hy : y1.supp.ncard = 1
      · exact ⟨x, y1, z, hxy, hxz, hyz, hx, hy, hall⟩
      · have hz : z.supp.ncard = 1 := (hbig y1 z hyz).resolve_left hy
        exact ⟨x, z, y1, hxz, hxy, hyz.symm, hx, hz, fun C => by rcases hall C with h | h | h <;> simp [h]⟩
    · have hy : y1.supp.ncard = 1 := (hbig x y1 hxy).resolve_left hx
      have hz : z.supp.ncard = 1 := (hbig x z hxz).resolve_left hx
      exact ⟨y1, z, x, hyz, hxy.symm, hxz.symm, hy, hz, fun C => by rcases hall C with h | h | h <;> simp [h]⟩
  have hcard := card_arms Af Af' A h1 h2 h3' hall'
  obtain ⟨k, hk⟩ := hodd A
  obtain ⟨af, haf⟩ := Set.ncard_eq_one.mp hs1
  obtain ⟨af', haf'⟩ := Set.ncard_eq_one.mp hs1'
  refine ⟨k, ?_⟩
  obtain ⟨y, hy⟩ := path_exists hconn hbr A (by omega) (2 * k + 1) (by omega) (le_of_eq hk.symm)
  let f := af.1
  let f' := af'.1
  refine ⟨y, f, f', ?_, by omega⟩
  -- arm facts
  have hdisj : ∀ {C C' : D1.Arm M b} {w : B}, D1Aux.InArm C w → D1Aux.InArm C' w → C = C' := by
    intro C C' w ⟨hw, hmk⟩ ⟨hw', hmk'⟩
    exact hmk.symm.trans hmk'
  have hAf : ∀ w, D1Aux.InArm Af w → w = f := by
    intro w ⟨hw, hmk⟩
    have : (⟨w, hw⟩ : ↥({b}ᶜ : Set B)) ∈ Af.supp := hmk
    rw [haf] at this
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp this)
  have hAf' : ∀ w, D1Aux.InArm Af' w → w = f' := by
    intro w ⟨hw, hmk⟩
    have : (⟨w, hw⟩ : ↥({b}ᶜ : Set B)) ∈ Af'.supp := hmk
    rw [haf'] at this
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp this)
  have hfIn : D1Aux.InArm Af f := by
    refine ⟨af.2, ?_⟩
    have : af ∈ Af.supp := by rw [haf]; exact Set.mem_singleton _
    exact this
  have hf'In : D1Aux.InArm Af' f' := by
    refine ⟨af'.2, ?_⟩
    have : af' ∈ Af'.supp := by rw [haf']; exact Set.mem_singleton _
    exact this
  have hfb : f ≠ b := hfIn.ne
  have hf'b : f' ≠ b := hf'In.ne
  have hff' : f ≠ f' := fun e => h1 (hdisj hfIn (e ▸ hf'In))
  have hadjf : (coxeterGraph M).Adj b f := by
    obtain ⟨w, hw, hwA⟩ := arm_nbr hconn Af (by rw [haf]; exact Set.singleton_nonempty _)
    rw [← hAf w hwA]; exact hw
  have hadjf' : (coxeterGraph M).Adj b f' := by
    obtain ⟨w, hw, hwA⟩ := arm_nbr hconn Af' (by rw [haf']; exact Set.singleton_nonempty _)
    rw [← hAf' w hwA]; exact hw
  have hfN : ∀ w, (coxeterGraph M).Adj f w → w = b := by
    intro w hw
    by_contra hwb
    have := hAf w (D1Aux.inArm_of_adj hfIn hw hwb)
    exact hw.ne this.symm
  have hf'N : ∀ w, (coxeterGraph M).Adj f' w → w = b := by
    intro w hw
    by_contra hwb
    have := hAf' w (D1Aux.inArm_of_adj hf'In hw hwb)
    exact hw.ne this.symm
  have hyb : ∀ t, 1 ≤ t → t ≤ 2 * k + 1 → y t ≠ b := by
    intro t h1 h2 e
    have := hy.inj t 0 h2 (Nat.zero_le _) (by rw [hy.y0]; exact e); omega
  have hyf : ∀ t, 1 ≤ t → t ≤ 2 * k + 1 → y t ≠ f := by
    intro t h1' h2' e
    exact h2 (hdisj hfIn (e ▸ hy.inA t h1' h2'))
  have hyf' : ∀ t, 1 ≤ t → t ≤ 2 * k + 1 → y t ≠ f' := by
    intro t h1' h2' e
    exact h3' (hdisj hf'In (e ▸ hy.inA t h1' h2'))
  have hnon : ∀ i j, i + 2 ≤ j → j ≤ 2 * k + 1 → ¬ (coxeterGraph M).Adj (y i) (y j) := by
    intro i j hij hj hadj
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hy.y0] at hadj
      have a1 : (coxeterGraph M).Adj b (y 1) := by
        have := hy.adj 0 (by omega); rwa [hy.y0] at this
      exact four_nbrs hdegb a1 hadj hadjf hadjf'
        (fun e => by have := hy.inj _ _ (by omega) (by omega) e; omega)
        (fun e => hyf 1 (le_refl _) (by omega) e)
        (fun e => hyf' 1 (le_refl _) (by omega) e)
        (fun e => hyf j (by omega) hj e)
        (fun e => hyf' j (by omega) hj e) hff'
    · have a1 : (coxeterGraph M).Adj (y i) (y (i-1)) := by
        have := hy.adj (i-1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        exact this.symm
      have a2 : (coxeterGraph M).Adj (y i) (y (i+1)) := hy.adj i (by omega)
      have := three_nbrs hbr a1 a2 hadj
        (fun e => by have := hy.inj _ _ (by omega) (by omega) e; omega)
        (fun e => by have := hy.inj _ _ (by omega) (by omega) e; omega)
        (fun e => by have := hy.inj _ _ (by omega) (by omega) e; omega)
      exact hyb i hi (by omega) this
  -- the Gram pattern
  have hgram := gram hlab'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m i hm hi
    rw [hgram]
    by_cases hmi : m = i
    · subst hmi; simp
    · have hne : y m ≠ y i := fun e => hmi (hy.inj m i hm hi e)
      simp only [hne, hmi, if_false]
      by_cases hc : m + 1 = i ∨ i + 1 = m
      · have : (coxeterGraph M).Adj (y m) (y i) := by
          rcases hc with hc | hc
          · have := hy.adj m (by omega); rwa [hc] at this
          · have := hy.adj i (by omega); rw [hc] at this; exact this.symm
        simp [this, hc]
      · have : ¬ (coxeterGraph M).Adj (y m) (y i) := by
          intro hadj
          rcases le_or_gt m i with hle | hlt
          · exact hnon m i (by omega) hi hadj
          · exact hnon i m (by omega) hm hadj.symm
        simp [this, hc]
  · intro i hi
    rw [hgram]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hy.y0]; simp [hfb.symm, hadjf]
    · simp [hyf i hpos hi, hpos.ne']
      intro hadj
      have := hfN _ hadj.symm
      exact hyb i hpos hi this
  · intro i hi
    rw [hgram]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hy.y0]; simp [hf'b.symm, hadjf']
    · simp [hyf' i hpos hi, hpos.ne']
      intro hadj
      have := hf'N _ hadj.symm
      exact hyb i hpos hi this
  · rw [hgram]
    simp [hff']
    intro hadj
    exact hfb (hf'N _ hadj.symm ▸ rfl) |>.elim

end HXD9G

-- ===== assembly =====
theorem D9.unitProof_D9 : D9.UNIT_D9 := by
  intro B W _ M _ _ cs hirr b hb h3 hodd
  obtain ⟨k, y, f, f', hd, hcard⟩ := HXD9G.graph_data cs hirr b hb h3 hodd
  obtain ⟨hroot, horth⟩ := HXD9C.exists_orth cs hd
  refine HXD9A.exists_neg_one (ι := Fin (k + 1) ⊕ Fin (k + 1) ⊕ Bool) cs ?_ (HXD9C.uvec y f f' k) hroot horth
  simp [hcard]
  omega
