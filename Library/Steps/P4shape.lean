/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4ebit
public import Library.Steps.D10

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4SHAPE

open PaperIV F16 P4EBIT

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- **The earlier paper on fixed complexes and reflection traces: the general statements that used the list of finite types, with no list.** -/
def UNIT_P4SHAPE : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M →

    (∀ w : W,
      (∃ (x : W) (I : Set B), ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) ∧
      ∀ (x : W) (I : Set B), ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I →
        (¬ HasD M I → obstruction cs w = 0) ∧
        ∀ (C₀ : Set B) (j : ℕ), IsDiagramComponent M I C₀ → IsTypeDOn M C₀ j →
          (∃ b ∈ C₀, D1.IsBranch M b) ∧ Even j ∧
          (∀ C : Set B, IsDiagramComponent M I C → C ≠ C₀ → IsTypeAOn M C (Nat.card C)) ∧
          Even (typeAsum M I) ∧
          ∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w ∧
            (obstruction cs w = 1 ↔ padicValNat 2 d % 2 = typeAsum M I / 2 % 2)) ∧

    (∀ u v : W, LinearMap.charpoly (rho cs u) = LinearMap.charpoly (rho cs v) → SameClosureType cs u v →
      obstruction cs u = obstruction cs v ∧
      (2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (F : Refl), F1.dim (Kfw cs χ F u) = F1.dim (Kfw cs χ F v))) ∧
    -- DIM: the two formulas of Theorem A
    (2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (w : W),
      (∀ F : Refl, F1.dim (Kfw cs χ F w) =
        ((colourClass χ F).card : ℤ) - 1 - nonrealPairs cs w + branchSign χ F * obstruction cs w) ∧
      F1.dim (Kfw cs χ .S w) + F1.dim (Kfw cs χ .SR w) = (realFixedRank cs w : ℤ) - 2) ∧
    -- ODD: an odd Coxeter number
    ∀ χ : Bicolouring cs, Odd χ.order →
      (∀ b : B, ¬ D1.IsBranch M b) ∧
      (Finset.univ.filter fun i => χ.colour i = true).card = (Finset.univ.filter fun i => χ.colour i = false).card ∧
      ∀ w : W, obstruction cs w = 0

end P4SHAPE

namespace HXP4SHAPE

open PaperIV P4EBIT HXP4EGB

/-- In the diagram with three arms of one node each, every permutation that fixes the branch node keeps the labels. -/
theorem lab_four (τ : Equiv.Perm (Fin 4)) (h : τ 1 = 1) (i j : Fin 4) : dLabel (τ i) (τ j) = dLabel i j := by
  have key : ∀ k : Fin 4, (τ k).val = 1 ↔ k.val = 1 := fun k =>
    ⟨fun e => congrArg Fin.val (τ.injective ((Fin.ext e : τ k = 1).trans h.symm) : k = 1),
      fun e => by rw [(Fin.ext e : k = 1), h]; rfl⟩
  have three : ∀ a b : Fin 4, dLabel a b = 3 ↔ (a.val = 1 ∧ b.val ≠ 1) ∨ (b.val = 1 ∧ a.val ≠ 1) := fun a b => by
    rw [dLabel_iff]; omega
  have h3 : dLabel (τ i) (τ j) = 3 ↔ dLabel i j = 3 := by rw [three, three]; simp only [ne_eq, key]
  rw [dLabel_eq (τ i), dLabel_eq i]
  simp only [h3, τ.injective.eq_iff]

/-- The case of three arms of one node: an involution of three nodes fixes one of them; take that node as the first node of the path. -/
theorem symm_four (π : Equiv.Perm (Fin 4)) (hπ : ∀ i j, dLabel (π i) (π j) = dLabel i j) (h2 : ∀ i, π (π i) = i) :
    ∃ τ : Equiv.Perm (Fin 4), (∀ i j, dLabel (τ i) (τ j) = dLabel i j) ∧
      ((∀ i, π i = i) ∨ ∀ i, τ (π i) = fork (le_refl 4) (τ i)) := by
  have inj : ∀ {i j : Fin 4}, π i = π j → i = j := fun h => π.injective h
  -- the branch node is fixed: it has two different neighbours
  have h1 : π 1 = 1 := by
    have a0 := (dLabel_iff (π 1) (π 0)).1 (by rw [hπ]; exact (dLabel_iff _ _).2 (by simp))
    have a2 := (dLabel_iff (π 1) (π 2)).1 (by rw [hπ]; exact (dLabel_iff _ _).2 (by simp))
    have hne : (π 0).val ≠ (π 2).val := fun e => absurd (inj (Fin.ext e)) (by simp)
    apply Fin.ext
    change (π 1).val = 1
    omega
  -- an end node is fixed
  obtain ⟨t, ht1, ht⟩ : ∃ t : Fin 4, t ≠ 1 ∧ π t = t := by
    by_contra hno
    push Not at hno
    have n0 := hno 0 (by simp)
    have n2 := hno 2 (by simp)
    have n3 := hno 3 (by simp)
    have k : ∀ i : Fin 4, i ≠ 1 → π i ≠ 1 := fun i hi h => hi (inj (h.trans h1.symm))
    have k0 := k 0 (by simp)
    have k2 := k 2 (by simp)
    have k3 := k 3 (by simp)
    have i2 : π 0 = 2 → π 2 = 0 := fun h => by rw [← h, h2]
    have i3 : π 0 = 3 → π 3 = 0 := fun h => by rw [← h, h2]
    have e02 : π 0 ≠ π 2 := fun h => absurd (inj h) (by simp)
    have e03 : π 0 ≠ π 3 := fun h => absurd (inj h) (by simp)
    have e23 : π 2 ≠ π 3 := fun h => absurd (inj h) (by simp)
    simp only [ne_eq, Fin.ext_iff] at *
    simp at *
    omega
  refine ⟨Equiv.swap t 0, lab_four _ (Equiv.swap_apply_of_ne_of_ne ht1.symm (by simp)), ?_⟩
  let τ := Equiv.swap t 0
  have ττ : ∀ i, τ (τ i) = i := fun i => Equiv.swap_apply_self t 0 i
  have τ1 : τ 1 = 1 := Equiv.swap_apply_of_ne_of_ne ht1.symm (by simp)
  have τ0 : τ 0 = t := Equiv.swap_apply_right t 0
  let σ : Fin 4 → Fin 4 := fun i => τ (π (τ i))
  have σinj : ∀ {i j}, σ i = σ j → i = j := fun h => τ.injective (inj (τ.injective h))
  have s0 : σ 0 = 0 := by simp only [σ]; rw [τ0, ht, ← τ0, ττ]
  have s1 : σ 1 = 1 := by simp only [σ]; rw [τ1, h1, τ1]
  have back : ∀ i, τ (π i) = σ (τ i) := fun i => by simp only [σ]; rw [ττ]
  have ne : ∀ i j : Fin 4, i.val ≠ j.val → (σ i).val ≠ (σ j).val := fun i j h e => h (congrArg Fin.val (σinj (Fin.ext e)))
  have v0 : (σ 0).val = 0 := congrArg Fin.val s0
  have v1 : (σ 1).val = 1 := congrArg Fin.val s1
  have a20 := ne 2 0 (by simp)
  have a21 := ne 2 1 (by simp)
  have a30 := ne 3 0 (by simp)
  have a31 := ne 3 1 (by simp)
  have a23 := ne 2 3 (by simp)
  have val : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i => by simp only [Fin.ext_iff]; simp; omega
  by_cases h : (σ 2).val = 2
  · left
    have hσ : ∀ i, σ i = i := fun i => by
      rcases val i with rfl | rfl | rfl | rfl
      · exact s0
      · exact s1
      · exact Fin.ext h
      · exact Fin.ext (by simp; omega)
    exact fun i => τ.injective (by rw [back, hσ])
  · right
    intro i
    change τ (π i) = _
    rw [back]
    change _ = Equiv.swap (2 : Fin 4) 3 (τ i)
    rcases val (τ i) with e | e | e | e <;> rw [e]
    · rw [s0, Equiv.swap_apply_of_ne_of_ne] <;> simp
    · rw [s1, Equiv.swap_apply_of_ne_of_ne] <;> simp
    · rw [Equiv.swap_apply_left]; exact Fin.ext (by simp; omega)
    · rw [Equiv.swap_apply_right]; exact Fin.ext (by simp; omega)

/-- A symmetry of `D_r` of order at most 2 is, after a renumbering, the identity or the exchange of the two end nodes of the fork. -/
theorem symm_all {r : ℕ} (hr : 4 ≤ r) (π : Equiv.Perm (Fin r)) (hπ : ∀ i j, dLabel (π i) (π j) = dLabel i j) (h2 : ∀ i, π (π i) = i) :
    ∃ τ : Equiv.Perm (Fin r), (∀ i j, dLabel (τ i) (τ j) = dLabel i j) ∧
      ((∀ i, π i = i) ∨ ∀ i, τ (π i) = fork hr (τ i)) := by
  rcases Nat.eq_or_lt_of_le hr with rfl | h5
  · exact symm_four π hπ h2
  · refine ⟨1, fun _ _ => rfl, ?_⟩
    have adj : ∀ i j : Fin r, dLabel i j = 3 ↔ dLabel (π i) (π j) = 3 := fun i j => by rw [hπ]
    have hne : ∀ i j : Fin r, i.val ≠ j.val → (π i).val ≠ (π j).val := fun i j h h' => h (congrArg Fin.val (π.injective (Fin.ext h')))
    let nd : ∀ k, k < r → Fin r := fun k hk => ⟨k, hk⟩
    -- the branch node is fixed
    have b1 := (adj (nd (r - 3) (by omega)) (nd (r - 4) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
    have b2 := (adj (nd (r - 3) (by omega)) (nd (r - 2) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
    have b3 := (adj (nd (r - 3) (by omega)) (nd (r - 1) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
    have n1 := hne (nd (r - 4) (by omega)) (nd (r - 2) (by omega)) (by simp [nd]; omega)
    have n2 := hne (nd (r - 4) (by omega)) (nd (r - 1) (by omega)) (by simp [nd]; omega)
    have n3 := hne (nd (r - 2) (by omega)) (nd (r - 1) (by omega)) (by simp [nd]; omega)
    rw [dLabel_iff] at b1 b2 b3
    have hb : (π (nd (r - 3) (by omega))).val = r - 3 := by omega
    have c1 := (adj (nd (r - 4) (by omega)) (nd (r - 5) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
    have n4 := hne (nd (r - 5) (by omega)) (nd (r - 3) (by omega)) (by simp [nd]; omega)
    rw [dLabel_iff] at c1
    have hb4 : (π (nd (r - 4) (by omega))).val = r - 4 := by omega
    have down : ∀ k (hk : k + 4 ≤ r), (π (nd (r - 4 - k) (by omega))).val = r - 4 - k ∧
        (π (nd (r - 3 - k) (by omega))).val = r - 3 - k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨hb4, hb⟩
      | succ k ih =>
        intro hk
        obtain ⟨i1, i2⟩ := ih (by omega)
        have d1 := (adj (nd (r - 4 - k) (by omega)) (nd (r - 4 - (k + 1)) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
        have d2 := hne (nd (r - 4 - (k + 1)) (by omega)) (nd (r - 3 - k) (by omega)) (by simp [nd]; omega)
        rw [dLabel_iff] at d1
        have e : nd (r - 3 - (k + 1)) (by omega) = nd (r - 4 - k) (by omega) := Fin.ext (by simp [nd]; omega)
        rw [e]
        constructor
        · omega
        · rw [i1]; omega
    have low : ∀ i : Fin r, i.val + 3 ≤ r → π i = i := by
      intro i hi
      by_cases h : i.val = r - 3
      · have : i = nd (r - 3) (by omega) := Fin.ext h
        exact Fin.ext (by rw [this, hb])
      · have h3 := (down (r - 4 - i.val) (by omega)).1
        have : i = nd (r - 4 - (r - 4 - i.val)) (by omega) := Fin.ext (by simp [nd]; omega)
        rw [← this] at h3
        exact Fin.ext (by rw [h3]; omega)
    have hval : ∀ i : Fin r, i = nd (r - 2) (by omega) ∨ i = nd (r - 1) (by omega) ∨ i.val + 3 ≤ r := by
      intro i
      have := i.isLt
      rcases (show i.val = r - 2 ∨ i.val = r - 1 ∨ i.val + 3 ≤ r by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    by_cases hf : (π (nd (r - 2) (by omega))).val = r - 2
    · left
      intro i
      rcases hval i with rfl | rfl | h
      · exact Fin.ext hf
      · exact Fin.ext (by simp only [nd] at *; omega)
      · exact low i h
    · right
      intro i
      simp only [Equiv.Perm.one_apply]
      unfold fork
      rcases hval i with rfl | rfl | h
      · rw [Equiv.swap_apply_left]; exact Fin.ext (by simp only [nd] at *; omega)
      · rw [Equiv.swap_apply_right]; exact Fin.ext (by simp only [nd] at *; omega)
      · rw [low i h, Equiv.swap_apply_of_ne_of_ne] <;> intro e <;> have := congrArg Fin.val e <;> simp at this <;> omega

section Dimension
open PaperIV F16
open scoped BigOperators Classical Matrix
open private HXP4L31WAux.chamber_lift from Library.Steps.P4l31w
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instGroup F18.CoxFactor.instFinite

set_option maxHeartbeats 4000000 in
/-- The number of odd branch components (the form of the earlier paper on the shellability of reflection-fixed complexes) is the bit `b(w)` of the earlier paper on fixed complexes and reflection traces. -/
theorem bridge : ∀ (Q : F18.CoxFactor) (w : Q.G), RHOP.bw Q w = obstruction Q.cs w := by
  have hLabel {n : ℕ} (i j : Fin n) : dLabel i j =
      if i = j then 1 else if P4L31E.DAdj n i j then 3 else 2 := by
    have he : ((min i.val j.val + 1 = max i.val j.val ∧ max i.val j.val + 1 < n) ∨
        (min i.val j.val + 3 = n ∧ max i.val j.val + 1 = n)) ↔ P4L31E.DAdj n i j := by
      unfold P4L31E.DAdj
      rcases le_total i.val j.val with h | h <;>
        simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, h] <;> omega
    simp only [dLabel, he]
  have hGramD {B' : Type} (M' : CoxeterMatrix B') {n : ℕ} (labels : B' ≃ Fin n)
      (h : ∀ i j, M' i j = dLabel (labels i) (labels j)) (i j : B') :
      CoxeterMatrix.geometricForm M' (simpleRoot i) (simpleRoot j) =
        P4L31E.DGram n (labels i) (labels j) := by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h, hLabel]
    unfold P4L31E.DGram
    split_ifs <;> norm_num [Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three]
  have hGramInj {m n : ℕ} (h : Real.cos (Real.pi / m) = Real.cos (Real.pi / n)) : m = n := by
    have hm (k : ℕ) : Real.pi / (k : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using Real.pi_pos.le
      · exact div_le_self Real.pi_pos.le (by exact_mod_cast hk)
    have he := Real.injOn_cos (hm m) (hm n) h
    by_cases hm0 : m = 0
    · subst m
      by_contra hn0
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Ne.symm hn0)
      have hh : Real.pi / (n : ℝ) ≠ 0 := div_ne_zero Real.pi_ne_zero hnR
      exact hh (by simpa using he.symm)
    · by_cases hn0 : n = 0
      · subst n
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
        exact (div_ne_zero Real.pi_ne_zero hmR (by simpa using he)).elim
      · have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
        have hv := (div_eq_div_iff hmR hnR).mp he
        exact_mod_cast ((mul_left_cancel₀ Real.pi_ne_zero hv).symm)
  have hRP (Q : F18.CoxFactor) (w : Q.G) :
      DIMC.RP Q {x | HXRF.grp Q w x = x ∨ HXRF.grp Q w x = -x} =
        F73.rootsIn Q.cs (parabolicClosure Q.cs (w ^ 2)) := by
    rw [P4L31D.unitProof_P4L31D, parabolicClosure_eq_fixer]
    ext r
    change (r ∈ roots Q.cs ∧ (∀ x, HXRF.grp Q (w * w) x = x → HXRF.bf Q r x = 0)) ↔
      r ∈ roots Q.cs ∧ rootRefl Q.cs r ∈ F73.fixer Q.cs (fixed Q.cs (w ^ 2))
    refine and_congr_right fun hr => ?_
    rw [F73.RootApi.rootRefl_mem_fixer_iff Q.cs hr]
    exact ⟨fun h v hv => h v (by simpa only [pow_two, HXRF.grp] using (mem_fixed_iff Q.cs _ v).mp hv),
      fun h v hv => h v ((mem_fixed_iff Q.cs _ v).mpr (by simpa only [pow_two, HXRF.grp] using hv))⟩
  have hLocal (Q : F18.CoxFactor) (x : Q.G) (I : Set Q.B) (u : Q.G) :
      x⁻¹ * u * x ∈ parabolic Q.cs I ↔
        ∀ v, (∀ c ∈ rho Q.cs x '' (simpleRoot '' I), HXRF.bf Q c v = 0) → rho Q.cs u v = v := by
    let P := (parabolic Q.cs I).map (MulAut.conj x).toMonoidHom
    have hp : ParabolicPresentation Q.cs P x I := F73.RootApi.mem_map_conj _ _
    rw [← hp u, parabolic_is_fixer Q.cs hp, F73.RootApi.mem_fixer_iff]
    have hmem (v : V Q.B) : v ∈ (wallSpace Q.M I).map (rho Q.cs x) ↔
        ∀ c ∈ rho Q.cs x '' (simpleRoot '' I), HXRF.bf Q c v = 0 := by
      constructor
      · rintro ⟨y, hy, rfl⟩ _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        rw [show HXRF.bf Q (rho Q.cs x (simpleRoot i)) (rho Q.cs x y) =
          HXRF.bf Q (simpleRoot i) y from F16.Glue.geometricForm_geometricRepresentation Q.cs x _ _]
        exact (mem_wallSpace_iff I y).mp hy i hi
      · intro h
        refine ⟨rho Q.cs x⁻¹ v, (mem_wallSpace_iff I _).mpr (fun i hi => ?_),
          F16.Glue.geometricRepresentation_apply_inv_apply Q.cs x v⟩
        have h' := h _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        rw [← F16.Glue.geometricRepresentation_apply_inv_apply Q.cs x v] at h'
        simpa only [HXRF.bf, F16.Glue.geometricForm_geometricRepresentation] using h'
    simp only [hmem]
  have hChart (Q : F18.CoxFactor) (w x : Q.G) (I : Set Q.B)
      (hp : ParabolicPresentation Q.cs (parabolicClosure Q.cs (w ^ 2)) x I) :
      ∃ t : Q.G, t ∈ parabolicClosure Q.cs (w ^ 2) ∧
        ParabolicPresentation Q.cs (parabolicClosure Q.cs (w ^ 2)) (t⁻¹ * x) I ∧
        RHOP.Zs Q w = (fun i => rho Q.cs (t⁻¹ * x) (simpleRoot i)) '' I := by
    let X : Set (V Q.B) := {v | HXRF.grp Q w v = v ∨ HXRF.grp Q w v = -v}
    let P := DIMC.PS Q x (DIMC.RP Q X)
    let f (i : Q.B) := rho Q.cs x (simpleRoot i)
    have hconj : parabolicClosure Q.cs (w ^ 2) =
        (parabolic Q.cs I).map (MulAut.conj x).toMonoidHom := by
      ext u
      rw [hp u, F73.RootApi.mem_map_conj]
    have hP (r : V Q.B) : r ∈ P ↔
        rho Q.cs x⁻¹ r ∈ F73.rootsIn Q.cs (parabolic Q.cs I) ∧ ∀ i, 0 ≤ rho Q.cs x⁻¹ r i := by
      change (r ∈ DIMC.RP Q X ∧ (_ ∧ _)) ↔ _
      rw [show DIMC.RP Q X = F73.rootsIn Q.cs (parabolicClosure Q.cs (w ^ 2)) from hRP Q w,
        hconj, F73.RootApi.mem_rootsIn_map_conj]
      refine ⟨fun ⟨h, _, hh⟩ => ⟨h, hh⟩, fun ⟨h, hh⟩ => ⟨h, h.1, hh⟩⟩
    have hsimple : f '' I ⊆ P := by
      rintro _ ⟨i, hi, rfl⟩
      rw [hP, show rho Q.cs x⁻¹ (f i) = simpleRoot i from
          F16.Glue.geometricRepresentation_inv_apply_apply Q.cs x _]
      refine ⟨⟨⟨1, i, F16.Glue.geometricRepresentation_one_apply Q.cs _⟩, ?_⟩, fun j => ?_⟩
      · rw [F73.RootApi.rootRefl_simpleRoot]
        exact Subgroup.subset_closure ⟨i, hi, rfl⟩
      · by_cases h : j = i <;> simp [simpleRoot, h, eq_comm]
    have hsub : DIMC.Smp Q P ⊆ f '' I := by
      rintro r ⟨hr, hn⟩
      by_contra h
      let y := rho Q.cs x⁻¹ r
      have hy := (hP r).mp hr
      have hys := (F73.root_support_iff Q.cs I y hy.1.1).mpr hy.1
      have hySum : r = ∑ i ∈ y.support, y i • f i := by
        have hy' : y = ∑ i ∈ y.support, y i • simpleRoot i := by
          conv_lhs => rw [← Finsupp.sum_single y]
          unfold Finsupp.sum
          congr 1
          funext i
          simp [simpleRoot, Finsupp.smul_single]
        have hh := congrArg (rho Q.cs x) hy'
        rw [F16.Glue.geometricRepresentation_apply_inv_apply] at hh
        simpa only [map_sum, map_smul, f] using hh
      apply hn
      have hsum : (∑ i ∈ y.support, y i • f i) ∈ Submodule.span NNReal (P \ {r}) := by
        apply Submodule.sum_mem
        intro i hi
        have hI : i ∈ I := by
          by_contra hi'
          exact (Finsupp.mem_support_iff.mp hi) (hys i hi')
        have hm : f i ∈ f '' I := ⟨i, hI, rfl⟩
        have hii := (Submodule.span NNReal (P \ {r})).smul_mem (⟨y i, hy.2 i⟩ : NNReal)
          (Submodule.subset_span (show f i ∈ P \ {r} from
            ⟨hsimple hm, fun he => h ((Set.mem_singleton_iff.mp he) ▸ hm)⟩))
        exact hii
      exact hySum.symm ▸ hsum
    have hExt : DIMC.Smp Q P = f '' I := by
      refine Set.Subset.antisymm hsub ?_
      obtain ⟨g, J, hS, hexp⟩ := HXDSYSAux.simple_system Q X x
      rintro _ ⟨i, hi, rfl⟩
      by_contra hn
      obtain ⟨c, _, hc⟩ := hexp (f i) (hsimple ⟨i, hi, rfl⟩)
      have hz (j : Q.B) (hj : j ∈ J) : rho Q.cs x⁻¹ (rho Q.cs g (simpleRoot j)) i = 0 := by
        have hj' : rho Q.cs g (simpleRoot j) ∈ DIMC.Smp Q P := by
          change _ ∈ DIMC.Smp Q (DIMC.PS Q x (DIMC.RP Q X))
          rw [hS]
          exact ⟨j, hj, rfl⟩
        obtain ⟨k, hk, he⟩ := hsub hj'
        have hki : k ≠ i := fun h => by subst k; exact hn (he.symm ▸ hj')
        rw [← he, show rho Q.cs x⁻¹ (f k) = simpleRoot k from
          F16.Glue.geometricRepresentation_inv_apply_apply Q.cs x _]
        simp [simpleRoot, hki]
      let eval : V Q.B →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp (rho Q.cs x⁻¹)
      have hh : eval (f i) = ∑ j ∈ J, c j • eval (rho Q.cs g (simpleRoot j)) := by
        conv_lhs => rw [hc]
        simp only [HXRF.grp, map_sum, map_smul]
      have hzero : (∑ j ∈ J, c j • eval (rho Q.cs g (simpleRoot j))) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          change c j * rho Q.cs x⁻¹ (rho Q.cs g (simpleRoot j)) i = 0
          rw [hz j hj, mul_zero]
      rw [hzero] at hh
      change rho Q.cs x⁻¹ (f i) i = 0 at hh
      rw [show rho Q.cs x⁻¹ (f i) = simpleRoot i from
        F16.Glue.geometricRepresentation_inv_apply_apply Q.cs x _] at hh
      simpa [simpleRoot] using hh
    obtain ⟨t, ht, he⟩ := HXP4L31WAux.chamber_lift Q X x
    have htP : t ∈ parabolicClosure Q.cs (w ^ 2) := by
      rw [parabolicClosure_eq_fixer, F73.RootApi.mem_fixer_iff]
      intro v hv
      change v ∈ LinearMap.ker (rho Q.cs (w ^ 2) - 1) at hv
      rw [show rho Q.cs (w ^ 2) = (rho Q.cs w) ^ 2 from map_pow
        (F16.CoxeterSystem.geometricRepresentation Q.cs) w 2, ker_sq_sub_one] at hv
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
      have hy' : y ∈ X := Or.inl (by simpa [X, HXRF.grp, Module.End.mem_eigenspace_iff] using hy)
      have hz' : z ∈ X := Or.inr (by simpa [X, HXRF.grp, Module.End.mem_eigenspace_iff] using hz)
      change HXRF.grp Q t (y + z) = y + z
      rw [map_add, ht y hy', ht z hz']
    refine ⟨t, htP, ?_, ?_⟩
    · intro u
      rw [show (t⁻¹ * x)⁻¹ * u * (t⁻¹ * x) = x⁻¹ * (t * u * t⁻¹) * x by group, ← hp]
      let P₀ := parabolicClosure Q.cs (w ^ 2)
      exact ⟨fun hu => P₀.mul_mem (P₀.mul_mem htP hu) (P₀.inv_mem htP), fun hu => by
        have h := P₀.mul_mem (P₀.mul_mem (P₀.inv_mem htP) hu) htP
        rwa [show t⁻¹ * (t * u * t⁻¹) * t = u by group] at h⟩
    · change _ = (fun i => rho Q.cs (t⁻¹ * x) (simpleRoot i)) '' I
      change DIMC.Smp Q P = rho Q.cs t '' RHOP.Zs Q w at he
      have hf (v : V Q.B) : rho Q.cs t⁻¹ (rho Q.cs t v) = v :=
        F16.Glue.geometricRepresentation_inv_apply_apply Q.cs t v
      have hh := congrArg (fun S : Set (V Q.B) => rho Q.cs t⁻¹ '' S) (hExt.symm.trans he)
      rw [Set.image_image, Set.image_image] at hh
      simpa only [Function.comp_def, F16.Glue.geometricRepresentation_mul_apply, f, hf, Set.image_id'] using hh.symm
  have hComp (Q : F18.CoxFactor) (x : Q.G) (I C : Set Q.B) :
      let f := fun i => rho Q.cs x (simpleRoot i)
      IsDiagramComponent Q.M I C ↔ DIMC.IsCompS Q (f '' I) (f '' C) := by
    dsimp only
    let f := fun i : Q.B => rho Q.cs x (simpleRoot i)
    let G := F16.coxeterGraph Q.M
    change IsDiagramComponent Q.M I C ↔ DIMC.IsCompS Q (f '' I) (f '' C)
    have hf : Function.Injective f := (F16.Glue.geometricRepresentation_apply_injective Q.cs x).comp
      (Finsupp.single_left_injective one_ne_zero)
    have hj (i j : Q.B) : DIMC.Jn Q (f i) (f j) ↔ G.Adj i j := by
      change (f i ≠ f j ∧ HXRF.bf Q (f i) (f j) ≠ 0) ↔ _
      rw [hf.ne_iff, show HXRF.bf Q (f i) (f j) = HXRF.bf Q (simpleRoot i) (simpleRoot j) from
        F16.Glue.geometricForm_geometricRepresentation Q.cs x _ _]
      exact (and_congr (Finsupp.single_left_injective (α := Q.B) (one_ne_zero : (1 : ℝ) ≠ 0)).ne_iff.symm Iff.rfl).trans
        (HXP4L31CAux.simpleRoot_joined_iff_adj Q i j)
    constructor
    · rintro ⟨hCI, hConn, hClosed⟩
      obtain ⟨c⟩ := hConn.nonempty
      refine ⟨Set.image_mono hCI, ⟨f c, c, c.property, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hjI, rfl⟩ h
        exact ⟨j, hClosed i hi j hjI ((hj i j).mp h), rfl⟩
      · intro D hD hN hcl
        obtain ⟨z, hz⟩ := hN
        obtain ⟨i, hi, rfl⟩ := hD hz
        refine Set.Subset.antisymm hD ?_
        rintro _ ⟨j, hjC, rfl⟩
        have h := hConn.preconnected ⟨i, hi⟩ ⟨j, hjC⟩
        have hwalk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
        have transfer (v : C) (p : Relation.ReflTransGen (G.induce C).Adj ⟨i, hi⟩ v) : f v ∈ D := by
          induction p with
          | refl => exact hz
          | @tail u v _ huv ih =>
            exact hcl _ ih _ ⟨v, v.property, rfl⟩ ((hj _ _).mpr huv)
        exact transfer _ hwalk
    · intro h
      have hCI : C ⊆ I := fun i hi => hf.mem_set_image.mp (h.1 ⟨i, hi, rfl⟩)
      obtain ⟨_, ⟨c, hc, rfl⟩⟩ := h.2.1
      refine ⟨hCI, { preconnected := ?_, nonempty := ⟨⟨c, hc⟩⟩ }, ?_⟩
      · intro i j
        let D : Set (V Q.B) := {z | ∃ k : C, (G.induce C).Reachable i k ∧ f k = z}
        have hD := h.2.2.2 D (fun _ ⟨k, _, hk⟩ => ⟨k, k.property, hk⟩)
          ⟨f i, i, SimpleGraph.Reachable.refl _, rfl⟩ (by
            rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hkl
            have he : (G.induce C).Adj k ⟨l, hl⟩ := (hj _ _).mp hkl
            exact ⟨⟨l, hl⟩, hk.trans he.reachable, rfl⟩)
        have hm : f j ∈ D := by rw [hD]; exact ⟨j, j.property, rfl⟩
        obtain ⟨l, hl, he⟩ := hm
        rwa [Subtype.ext (hf he)] at hl
      · intro i hi j hjI hij
        exact hf.mem_set_image.mp (h.2.2.1 _ ⟨i, hi, rfl⟩ _ ⟨j, hjI, rfl⟩ ((hj _ _).mpr hij))
  have hOb (Q : F18.CoxFactor) (w : Q.G) : RHOP.bw Q w = obstruction Q.cs w := by
    have he : (∃ C b, DIMC.OddAt Q (RHOP.Zs Q w) C w b) ↔ HasInnerEvenDComponent Q.cs w := by
      constructor
      · rintro ⟨Z, b, hb⟩
        obtain ⟨x, I, hI⟩ := (F73.Fix.fixer_conj_parabolic Q.cs (fixed Q.cs (w ^ 2))).1
        have hp : ParabolicPresentation Q.cs (parabolicClosure Q.cs (w ^ 2)) x I := by
          intro v
          rw [parabolicClosure_eq_fixer, hI, F73.RootApi.mem_map_conj]
        obtain ⟨t, _, ht, hZ⟩ := hChart Q w x I hp
        let y := t⁻¹ * x
        let f (i : Q.B) := rho Q.cs y (simpleRoot i)
        let C : Set Q.B := {i ∈ I | f i ∈ Z}
        have hf : Function.Injective f := (F16.Glue.geometricRepresentation_apply_injective Q.cs y).comp
          (Finsupp.single_left_injective one_ne_zero)
        have hCZ : f '' C = Z := by
          refine Set.Subset.antisymm (fun _ ⟨i, hi, he⟩ => he ▸ hi.2) ?_
          intro z hz
          have h := hb.1.1.1 hz
          rw [hZ] at h
          obtain ⟨i, hi, he⟩ := h
          change f i = z at he
          exact ⟨i, ⟨hi, he.symm ▸ hz⟩, he⟩
        have hCd : IsDiagramComponent Q.M I C := (hComp Q y I C).mpr (by rw [hCZ, ← hZ]; exact hb.1.1)
        obtain ⟨k, hk, e, hGram⟩ := P4L31E.unitProof_P4L31E Q w Z ⟨b, hb⟩
        let E : C ≃ Z := Equiv.ofBijective (fun i => ⟨f i, i.property.2⟩)
          ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)), fun z => by
            have hm : z.val ∈ f '' C := by rw [hCZ]; exact z.property
            obtain ⟨i, hi, h⟩ := hm
            exact ⟨⟨i, hi⟩, Subtype.ext h⟩⟩
        let labels := E.trans e.symm
        have htD : IsTypeDOn Q.M C (2 * k) := by
          refine ⟨by omega, labels, fun i j => ?_⟩
          have h := hGram (labels i) (labels j)
          change HXRF.bf Q ((e (e.symm (E i)) : Z) : V Q.B) ((e (e.symm (E j)) : Z) : V Q.B) = _ at h
          rw [e.apply_symm_apply, e.apply_symm_apply] at h
          change HXRF.bf Q (f i) (f j) = _ at h
          rw [show HXRF.bf Q (f i) (f j) = HXRF.bf Q (simpleRoot i.val) (simpleRoot j.val) from
            F16.Glue.geometricForm_geometricRepresentation Q.cs y _ _] at h
          apply hGramInj
          rw [← neg_inj, ← F16.Glue.geometricForm_simpleRoot_simpleRoot]
          change HXRF.bf Q (simpleRoot i.val) (simpleRoot j.val) = _
          rw [h, hLabel]
          unfold P4L31E.DGram
          split_ifs <;> norm_num [Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three]
        obtain ⟨v, hv, hAct⟩ := hb.2
        have hu : y⁻¹ * v * y ∈ parabolic Q.cs C := (hLocal Q y C v).mpr (by
          intro r hr
          exact hv r (fun c hc => hr c (by rw [Set.image_image]; exact hCZ.symm ▸ hc)))
        refine ⟨y, I, C, k, ht, hCd, hk, htD, y⁻¹ * v * y, hu, fun i hi => ?_⟩
        rw [show y * (y⁻¹ * v * y) = v * y by group]
        rw [F16.Glue.geometricRepresentation_mul_apply Q.cs v y]
        exact hAct (f i) hi.2
      · rintro ⟨x, I, C, k, hp, hC, hk, ⟨_, labels, hlabels⟩, u, hu, hAct⟩
        obtain ⟨t, htP, _, hZ⟩ := hChart Q w x I hp
        let y := t⁻¹ * x
        let f (i : Q.B) := rho Q.cs x (simpleRoot i)
        let g (i : Q.B) := rho Q.cs y (simpleRoot i)
        have hg (i : Q.B) : g i = rho Q.cs t⁻¹ (f i) := F16.Glue.geometricRepresentation_mul_apply Q.cs _ _ _
        have hCY : DIMC.IsCompS Q (RHOP.Zs Q w) (g '' C) := hZ.symm ▸ (hComp Q y I C).mp hC
        let e : C ≃ (g '' C : Set (V Q.B)) := Equiv.ofBijective (fun i => ⟨g i, ⟨i, i.property, rfl⟩⟩)
          ⟨fun _ _ h => Subtype.ext (Finsupp.single_left_injective one_ne_zero
            (F16.Glue.geometricRepresentation_apply_injective Q.cs y (congrArg Subtype.val h))),
            fun ⟨_, ⟨i, hi, rfl⟩⟩ => ⟨⟨i, hi⟩, rfl⟩⟩
        have hGR (i j : Fin (2 * k)) :
            HXRF.bf Q (e (labels.symm i)) (e (labels.symm j)) = P4L31E.DGram (2 * k) i j := by
          change HXRF.bf Q (g (labels.symm i)) (g (labels.symm j)) = _
          rw [show HXRF.bf Q (g (labels.symm i)) (g (labels.symm j)) =
              HXRF.bf Q (simpleRoot (labels.symm i).val) (simpleRoot (labels.symm j).val) from
            F16.Glue.geometricForm_geometricRepresentation Q.cs y _ _, HXRF.bf,
            F16.Glue.geometricForm_simpleRoot_simpleRoot, hlabels, labels.apply_symm_apply,
            labels.apply_symm_apply, hLabel]
          unfold P4L31E.DGram
          split_ifs <;> norm_num [Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three]
        have hSpan : Submodule.span ℝ (g '' C) = Submodule.span ℝ (f '' C) := by
          have htInv : t⁻¹ ∈ parabolicClosure Q.cs (w ^ 2) := Subgroup.inv_mem _ htP
          have hl := (hLocal Q x I t⁻¹).mp ((hp t⁻¹).mp htInv)
          have hl' : HXDZSMAux.LocalAt Q (f '' I) t⁻¹ := by
            intro v hv
            exact hl v (by simpa only [Set.image_image, f] using hv)
          have hF : f '' I = (fun i => HXRF.grp Q x (simpleRoot i)) '' (I.toFinset : Set Q.B) := by
            simp only [Set.coe_toFinset, f, HXRF.grp]
          obtain ⟨_, _, hh⟩ := HXDZSMAux.restrict_to_component x I.toFinset hF ((hComp Q x I C).mp hC) t⁻¹ hl'
          have hle : Submodule.span ℝ (g '' C) ≤ Submodule.span ℝ (f '' C) := by
            rw [Submodule.span_le]
            rintro _ ⟨i, hi, rfl⟩
            obtain ⟨he, hv⟩ := hh (f i) (Submodule.subset_span ⟨i, hi, rfl⟩)
            change rho Q.cs t⁻¹ (f i) = _ at he
            rw [hg, he]
            exact hv
          let T := LinearEquiv.ofBijective (rho Q.cs t⁻¹)
            ⟨F16.Glue.geometricRepresentation_apply_injective Q.cs t⁻¹,
              fun v => ⟨rho Q.cs t v, F16.Glue.geometricRepresentation_inv_apply_apply Q.cs t v⟩⟩
          apply Submodule.eq_of_le_of_finrank_le hle
          have he : Submodule.span ℝ (g '' C) = (Submodule.span ℝ (f '' C)).map T.toLinearMap := by
            rw [Submodule.map_span, Set.image_image]
            exact congrArg _ (Set.image_congr (fun i _ => hg i))
          rw [he, LinearEquiv.finrank_map_eq]
        let v := x * u * x⁻¹
        have hv : x⁻¹ * v * x ∈ parabolic Q.cs C := by
          rwa [show x⁻¹ * v * x = u by dsimp [v]; group]
        have hV := (hLocal Q x C v).mp hv
        have hEq : Set.EqOn (rho Q.cs w) (rho Q.cs v) (f '' C) := by
          rintro _ ⟨i, hi, rfl⟩
          rw [show rho Q.cs v (f i) = rho Q.cs (x * u) (simpleRoot i) by
            rw [← F16.Glue.geometricRepresentation_mul_apply]; congr 2; dsimp [v]; group]
          exact hAct i hi
        have hEqSpan : Set.EqOn (rho Q.cs w) (rho Q.cs v) (Submodule.span ℝ (f '' C) : Set (V Q.B)) :=
          LinearMap.eqOn_span hEq
        have hodd := P4SGBC.unitProof_P4SGBC Q w (g '' C) hCY ⟨k, hk, labels.symm.trans e, hGR⟩
          ⟨v, fun r hr => hV r (by
            have hK : Submodule.span ℝ (g '' C) ≤ LinearMap.ker ((F16.CoxeterMatrix.geometricForm Q.M).flip r) :=
              Submodule.span_le.mpr (fun a ha => LinearMap.mem_ker.mpr (hr a ha))
            rw [hSpan] at hK
            intro a ha
            have hfa : a ∈ f '' C := by simpa only [Set.image_image, f, Function.comp_def] using ha
            exact LinearMap.mem_ker.mp (hK (Submodule.subset_span hfa))),
          fun r hr => hEqSpan (by rw [← hSpan]; exact Submodule.subset_span hr)⟩
        obtain ⟨b, hb⟩ := hodd
        exact ⟨g '' C, b, hb⟩
    rcases HXRHOPAux.bw_cases Q w with ⟨h0, hn⟩ | ⟨h1, hh⟩
    · have hn' : ¬ HasInnerEvenDComponent Q.cs w := fun hh => hn (he.mpr hh)
      simp [obstruction, h0, hn']
    · simp [obstruction, h1, he.mp hh]
  exact hOb

set_option maxHeartbeats 4000000 in
theorem dim_formula {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hirr : F16.IsIrreducible M) (w : W) (F : Refl) : F1.dim (Kfw cs χ F w) =
      ((colourClass χ F).card : ℤ) - 1 - nonrealPairs cs w + branchSign χ F * obstruction cs w := by
    let Q : F18.CoxFactor :=
      { B := B, instFintype := inferInstance, instDecEq := Classical.decEq B,
        M := M, G := W, instGroup := inferInstance, instFinite := inferInstance,
        cs := cs, chi := χ, irr := hirr }
    have hnonreal (w : W) : RHOP.nonreal Q w / 2 = nonrealPairs cs w := by
      have hP : LinearMap.ker (HXRF.grp Q w - LinearMap.id) = (rho cs w).eigenspace 1 := by
        ext x
        simp [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mem_eigenspace_iff, sub_eq_zero, Q, HXRF.grp]
      have hN : LinearMap.ker (HXRF.grp Q w + LinearMap.id) = (rho cs w).eigenspace (-1) := by
        ext x
        simp [LinearMap.mem_ker, LinearMap.add_apply, Module.End.mem_eigenspace_iff,
          eq_neg_iff_add_eq_zero, Q, HXRF.grp]
      have h := HXRHOPAux.spectral Q w
      rw [RHOP.fixP, RHOP.fixN, hP, hN, ← Nat.cast_add, ← finrank_fixed_sq cs w] at h
      change (Fintype.card B : ℤ) = (realFixedRank cs w : ℤ) + (RHOP.nonreal Q w : ℤ) at h
      have hc := card_upper_roots_add_fixed cs w
      omega
    have hJ (F : Refl) (i : B) : HXRF.InJ Q F i ↔ i ∈ colourClass χ F := by
      cases F <;> simp [HXRF.InJ, colourClass, Q]
    have hsize (F : Refl) : RHOP.sizeJ Q F = (colourClass χ F).card := by
      have h : (Finset.univ.filter fun i => HXRF.InJ Q F i) = colourClass χ F := by
        ext i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hJ F i
      unfold RHOP.sizeJ
      rw [h]
    have hej (F : Refl) : P4DIMB.epsJ Q F = branchSign χ F := by
      have hbr (i : B) : DIMC.Br Q i ↔ IsBranchNode M i := by
        have hset : {j : B | j ≠ i ∧ HXRF.bf Q (simpleRoot i) (simpleRoot j) ≠ 0} =
            (F16.coxeterGraph M).neighborSet i := by
          ext j
          have hinj : Function.Injective (simpleRoot : B → V B) :=
            Finsupp.single_left_injective one_ne_zero
          change (_ ∧ _) ↔ (F16.coxeterGraph M).Adj i j
          rw [← show DIMC.Jn Q (simpleRoot i) (simpleRoot j) ↔ (F16.coxeterGraph M).Adj i j
            from HXP4L31CAux.simpleRoot_joined_iff_adj Q i j]
          change (_ ∧ _) ↔ (_ ∧ _)
          exact and_congr (by rw [ne_comm, hinj.ne_iff]) Iff.rfl
        have hle := (HXDKITAux.partT Q).2.1 i
        change {j : B | j ≠ i ∧ HXRF.bf Q (simpleRoot i) (simpleRoot j) ≠ 0}.ncard = 3 ↔ _
        rw [hset] at hle ⊢
        have he : 2 < ((F16.coxeterGraph M).neighborSet i).ncard ↔ IsBranchNode M i := by
          rw [Set.two_lt_ncard_iff]
          exact ⟨fun ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ =>
            ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩,
            fun ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ =>
              ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩⟩
        rw [← he]
        omega
      unfold P4DIMB.epsJ branchSign
      congr 1
      apply propext
      constructor
      · rintro ⟨i, hi, hc⟩
        exact ⟨i, (hJ F i).mp hc, (hbr i).mp hi⟩
      · rintro ⟨i, hi, hc⟩
        exact ⟨i, (hbr i).mpr hc, (hJ F i).mpr hi⟩
    have h := (P4DIMB.unitProof_P4DIMB Q F w).1
    rw [hsize, hnonreal, hej] at h
    simpa only [bridge Q w] using h

end Dimension

open F16 HXP4EGC HXP4EGE HXP4EGF HXP4EGG HXP4EGH HXP4EGI HXP4EGJ HXP4EGK HXP4EGL Matrix
open scoped Classical

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The alternative: -/
theorem val_alt (hirr : F16.IsIrreducible M) {w x : W} {I C0 : Set B} {r : ℕ}
    (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) (hC0 : IsDiagramComponent M I C0) (hD : IsTypeDOn M C0 r) :
    obstruction cs w = 1 ∨ ∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w ∧ Even (typeAsum M I) ∧ padicValNat 2 d % 2 ≠ typeAsum M I / 2 % 2 := by
  have hg := good_of_pres cs hP
  obtain ⟨q0, ν, δ, hd⟩ := exists_dec cs hg
  obtain ⟨b, hb, hbC, hδb⟩ := δ_branch cs hirr hC0 hD hd
  obtain ⟨d, h0, h1, h2, h3, h4, h5⟩ := main_val cs hirr hg hd hC0 hb hbC hδb
  rw [← asum_eq hirr hC0 hD cs] at h2 h5
  have hDD := hD
  obtain ⟨hr, e, he⟩ := hD
  have hδC : ∀ i ∈ C0, δ i ∈ C0 := δ_comp hd hC0 (comp_cl hC0) hbC hδb
  let f : C0 → C0 := fun i => ⟨δ i.val, hδC i.val i.2⟩
  have hf : ∀ i, f (f i) = i := fun i => Subtype.ext (hd.inv i.val (hC0.1 i.2))
  let F : Equiv.Perm C0 := ⟨f, f, hf, hf⟩
  let π : Equiv.Perm (Fin r) := (e.symm.trans F).trans e
  have hπ : ∀ k, π k = e (f (e.symm k)) := fun _ => rfl
  have hπL : ∀ i j, dLabel (π i) (π j) = dLabel i j := by
    intro i j
    rw [hπ, hπ, ← he]
    change M (δ (e.symm i).val) (δ (e.symm j).val) = _
    rw [hd.lab _ (hC0.1 (e.symm i).2) _ (hC0.1 (e.symm j).2), he]
    simp
  have hπ2 : ∀ i, π (π i) = i := fun i => by rw [hπ, hπ, Equiv.symm_apply_apply, hf, Equiv.apply_symm_apply]
  obtain ⟨τ, hτ, hcase⟩ := symm_all hr π hπL hπ2
  rcases hcase with hid | hfork
  ·
    left
    have hδ : ∀ i ∈ C0, δ i = i := by
      intro i hi
      have h6 := hid (e ⟨i, hi⟩)
      rw [hπ, Equiv.symm_apply_apply] at h6
      exact congrArg Subtype.val (e.injective h6)
    obtain ⟨u, hu, hqu⟩ := proj cs (comp_cl hC0) q0 hd.mem
    rw [obstruction_eq_one_iff]
    obtain ⟨k, hk⟩ := h4
    have hrk : r = 2 * k := by
      have := Nat.card_congr e
      rw [Nat.card_fin] at this
      omega
    refine ⟨x, I, C0, k, hP, hC0, by omega, hrk ▸ hDD, u, hu, fun i hi => ?_⟩
    have h6 : rho cs (x⁻¹ * w * x) (simpleRoot i) = rho cs u (simpleRoot i) := by
      rw [v_simple hd (hC0.1 hi), hδ i hi, hqu _ (simple_mem_E hi)]
    rw [rm cs x u, ← h6, ← rm cs x, show x * (x⁻¹ * w * x) = w * x by group, rm]
  · right
    let e' : C0 ≃ Fin r := e.trans τ
    have he' : ∀ i j : C0, M i.val j.val = dLabel (e' i) (e' j) := fun i j => by
      change _ = dLabel (τ (e i)) (τ (e j))
      rw [hτ, he]
    obtain ⟨m, hm, hm'⟩ := detD cs (comp_cl hC0) hr e' he' hd.mem true (u := x⁻¹ * w * x) (fun j => by
      rw [v_simple hd (hC0.1 j.2)]
      have h6 := hfork (e j)
      rw [hπ, Equiv.symm_apply_apply] at h6
      have h7 : f j = e'.symm (HXP4EGB.fork hr (e' j)) := by
        rw [Equiv.eq_symm_apply]; exact h6
      simp only [ite_true]
      rw [← h7]) h3
    refine ⟨d, h0, by rw [h1, movingDet_eq cs hP], h2, ?_⟩
    rw [h5 m hm]
    have hodd : ¬Even m := fun h => by simpa using hm'.1 h
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega

theorem rule (hirr : F16.IsIrreducible M) {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I)
    (h : HasD M I) : Even (typeAsum M I) ∧ (∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w) ∧
      ∀ d : ℕ, (d : ℝ) = movingDet cs w → (obstruction cs w = 1 ↔ padicValNat 2 d % 2 = typeAsum M I / 2 % 2) := by
  obtain ⟨C0, r, hC0, hD⟩ := h
  have hone : obstruction cs w = 1 → ∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w ∧ Even (typeAsum M I) ∧ padicValNat 2 d % 2 = typeAsum M I / 2 % 2 := by
    intro h1
    obtain ⟨x', I', C', k, hP', hC', -, hD', u, hu, huw⟩ := (obstruction_eq_one_iff cs w).1 h1
    obtain ⟨e, he⟩ := diag_iso cs hP' hP
    rw [← asum_iso e he]
    refine val_inner cs hirr hP' hC' hD' hu fun i hi => ?_
    have h2 := huw i hi
    rw [rm cs x' u] at h2
    rw [mul_assoc, rm cs x'⁻¹, rm cs w, h2, rinv]
  have uniq : ∀ d d' : ℕ, (d : ℝ) = movingDet cs w → (d' : ℝ) = movingDet cs w → d = d' := fun d d' h1 h2 => by
    exact_mod_cast h1.trans h2.symm
  rcases val_alt cs hirr hP hC0 hD with h1 | ⟨d, h0, h1, h2, h3⟩
  · obtain ⟨d, h0, h2, h3, h4⟩ := hone h1
    refine ⟨h3, ⟨d, h0, h2⟩, fun d' hd' => ?_⟩
    rw [uniq d' d hd' h2]
    exact ⟨fun _ => h4, fun _ => h1⟩
  · refine ⟨h2, ⟨d, h0, h1⟩, fun d' hd' => ?_⟩
    rw [uniq d' d hd' h1]
    refine ⟨fun h4 => ?_, fun h4 => absurd h4 h3⟩
    obtain ⟨d2, -, h5, -, h6⟩ := hone h4
    rw [uniq d d2 h1 h5]
    exact h6

/--
The proof is given again because the library proof uses a check of the 24 permutations of four nodes. -/
theorem rule_bridge : @HXP4SHAPE.rule = @HXP4EGK.rule := rfl

/-- The shape of the other components, and the even rank of the component with the branch node. -/
theorem shape (hirr : F16.IsIrreducible M) {w x : W} {I C0 : Set B} {r : ℕ}
    (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) (hC0 : IsDiagramComponent M I C0) (hD : IsTypeDOn M C0 r) :
    (∃ b ∈ C0, D1.IsBranch M b) ∧ Even r ∧
      ∀ C : Set B, IsDiagramComponent M I C → C ≠ C0 → IsTypeAOn M C (Nat.card C) := by
  have hg := good_of_pres cs hP
  obtain ⟨q0, ν, δ, hd⟩ := exists_dec cs hg
  obtain ⟨b, hb, hbC, hδb⟩ := δ_branch cs hirr hC0 hD hd
  obtain ⟨-, -, -, -, -, h4, -⟩ := main_val cs hirr hg hd hC0 hb hbC hδb
  refine ⟨⟨b, hbC, hb⟩, ?_, fun C hC hne => ?_⟩
  · obtain ⟨-, e, -⟩ := hD
    rwa [Nat.card_congr e, Nat.card_fin] at h4
  · obtain ⟨y, hy⟩ := comp_nonempty hC
    have : Nonempty C := ⟨⟨y, hy⟩⟩
    exact ⟨Nat.card_pos, typeA_comp hirr hC0 hb hbC hC hne cs⟩

/-- An odd Coxeter number: no branch node, two classes of one size. -/
theorem odd_h (hirr : F16.IsIrreducible M) (χ : Bicolouring cs) (ho : Odd χ.order) :
    (∀ b : B, ¬ D1.IsBranch M b) ∧
      (Finset.univ.filter fun i => χ.colour i = true).card = (Finset.univ.filter fun i => χ.colour i = false).card := by
  let χ' : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have ho' : Odd χ'.order := ho
  constructor
  · intro b hb
    have h := (D10.unitProof_D10 B W M cs χ' hirr b hb).1
    obtain ⟨k, hk⟩ := ho'
    omega
  ·
    have hex : ∀ i : B, χ'.colour (F26.opp cs Set.univ i) ≠ χ'.colour i :=
      fun i => (F9.lemmaCC cs ((F26.Glue.isIrreducible_iff_F9 M).mp hirr) (F26.Glue.toF9 χ')).2.1.mp ho' i
    have inv : Function.Involutive (F26.opp cs Set.univ) := (F9.opp_univ_involutive cs).1
    refine Finset.card_bij (fun i _ => F26.opp cs Set.univ i) (fun i hi => ?_) (fun i _ j _ h => inv.injective h) (fun j hj => ?_)
    · have h := hex i
      have hi' : χ.colour i = true := (Finset.mem_filter.1 hi).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change χ.colour (F26.opp cs Set.univ i) ≠ χ.colour i at h
      rw [hi'] at h
      simpa using h
    · have h := hex j
      have hj' : χ.colour j = false := (Finset.mem_filter.1 hj).2
      refine ⟨F26.opp cs Set.univ j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, inv j⟩
      change χ.colour (F26.opp cs Set.univ j) ≠ χ.colour j at h
      rw [hj'] at h
      simpa using h

theorem main : P4SHAPE.UNIT_P4SHAPE := by
  intro B W _ _ _ M cs hirr
  refine ⟨fun w => ⟨pres_exists cs w, fun x I hP => ⟨rule_a cs hP, fun C0 j hC0 hD => ?_⟩⟩, fun u v hcp ht => ?_,
    fun _ χ w => ⟨dim_formula cs χ hirr w, (dimension_sum_from_individual cs hirr χ w (dim_formula cs χ hirr w)).1⟩, fun χ ho => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := shape cs hirr hP hC0 hD
    obtain ⟨r1, ⟨d, h0, hd⟩, r2⟩ := rule cs hirr hP ⟨C0, j, hC0, hD⟩
    exact ⟨h1, h2, h3, r1, d, h0, hd, r2 d hd⟩
  · have hdet := movingDet_charpoly cs hcp
    have ht' := ht
    obtain ⟨x, y, I, J, e, hu, hv, he⟩ := ht
    have hob : obstruction cs u = obstruction cs v := by
      by_cases h : HasD M I
      · have h' := hasD_iso e he h
        obtain ⟨-, ⟨d, -, hd⟩, r1⟩ := rule cs hirr hu h
        obtain ⟨-, -, r2⟩ := rule cs hirr hv h'
        have h1 := r1 d hd
        have h2 := r2 d (hd.trans hdet)
        rw [asum_iso e he, ← h2] at h1
        have b1 := obstruction_binary cs u
        have b2 := obstruction_binary cs v
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at b1 b2
        omega
      · have h' : ¬HasD M J := fun h' => h (hasD_iso e.symm (he_symm e he) h')
        rw [rule_a cs hu h, rule_a cs hv h']
    refine ⟨hob, fun hn χ F => ?_⟩
    rw [dim_formula cs χ hirr u F, dim_formula cs χ hirr v F, hob, nonrealPairs_eq_of_sameClosureType cs ht']
  · obtain ⟨h1, h2⟩ := odd_h cs hirr χ ho
    refine ⟨h1, h2, fun w => ?_⟩
    obtain ⟨x, I, hP⟩ := pres_exists cs w
    refine rule_a cs hP fun hH => ?_
    obtain ⟨C0, r, hC0, hD⟩ := hH
    obtain ⟨b, -, hb⟩ := d_isBranch hD
    exact h1 b hb

end

end HXP4SHAPE

theorem P4SHAPE.unitProof_P4SHAPE : P4SHAPE.UNIT_P4SHAPE := HXP4SHAPE.main
