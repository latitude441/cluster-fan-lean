/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Rank3ApiAux1
public import Library.Base051.Base
public import Library.Base051.DihApi
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace Rank3ApiAux2

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux3 IsoApiAux4 Rank3ApiAux1

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Path

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

theorem coxeterGraph_adj_iff' (M : CoxeterMatrix B) (a b : B) :
    (coxeterGraph M).Adj a b ↔ a ≠ b ∧ M a b ≠ 2 := by
  unfold coxeterGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hab, h | h⟩
    · exact ⟨hab, h⟩
    · refine ⟨hab, ?_⟩
      rw [M.symmetric a b]; exact h
  · rintro ⟨hab, h⟩
    exact ⟨hab, Or.inl h⟩

/-- A linear diagram `x - y - z` (all nodes among `x, y, z`) is irreducible. -/
theorem rank3_irr (x y z : B) (hB : ∀ b, b = x ∨ b = y ∨ b = z) (hxy : x ≠ y) (hyz : y ≠ z)
    (h1 : M x y ≠ 2) (h2 : M y z ≠ 2) : IsIrreducible M := by
  haveI hne : Nonempty B := ⟨x⟩
  refine ⟨hne, ?_⟩
  have hax : (coxeterGraph M).Adj x y := (coxeterGraph_adj_iff' M x y).2 ⟨hxy, h1⟩
  have hay : (coxeterGraph M).Adj y z := (coxeterGraph_adj_iff' M y z).2 ⟨hyz, h2⟩
  have hreach : ∀ b, (coxeterGraph M).Reachable x b := by
    intro b
    rcases hB b with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hax.reachable
    · exact hax.reachable.trans hay.reachable
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

theorem simpleRoot_ne_simpleRoot {i j : B} (h : i ≠ j) : (simpleRoot i : B →₀ ℝ) ≠ simpleRoot j := by
  intro e
  exact h ((Finsupp.single_left_inj (one_ne_zero)).1 e)

theorem negSimple_ne_simple (i j : B) : (-simpleRoot i : B →₀ ℝ) ≠ simpleRoot j :=
  fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot j i e.symm

/-- `σ(s_j) α_p = α_p + c α_j` with `c = 2 cos (π / m) > 0` when `m_{jp} ≠ 2` (and `j ≠ p`); a positive root. -/
theorem refl_root (cs : CoxeterSystem M W) {j p : B} (hjp : j ≠ p) (hM : M j p ≠ 2) :
    ∃ c : ℝ, 0 < c ∧ c = 2 * Real.cos (Real.pi / (M j p : ℝ)) ∧
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot p) =
        simpleRoot p + c • simpleRoot j ∧
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot p) ∈ positiveRoots cs := by
  have hM0 : M j p ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs j p
  have hM1 : M j p ≠ 1 := M.off_diagonal j p hjp
  have hM3 : 3 ≤ M j p := by omega
  have hcos : 0 < Real.cos (Real.pi / (M j p : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hm3 : (3 : ℝ) ≤ (M j p : ℝ) := by exact_mod_cast hM3
    have hmpos : (0 : ℝ) < (M j p : ℝ) := by linarith
    constructor
    · have : 0 < Real.pi / (M j p : ℝ) := div_pos Real.pi_pos hmpos
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ hmpos]
      nlinarith [Real.pi_pos]
  refine ⟨2 * Real.cos (Real.pi / (M j p : ℝ)), by positivity, rfl, ?_, ?_⟩
  · rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot]
    simp [sub_eq_add_neg, neg_neg, mul_neg, neg_mul]
  · classical
    refine ⟨⟨cs.simple j, p, rfl⟩, ?_⟩
    intro i
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul]
    have hc : 0 ≤ 2 * Real.cos (Real.pi / (M j p : ℝ)) := by positivity
    by_cases hip : p = i
    · subst hip
      have : j ≠ p := hjp
      simp [this]
    · by_cases hij : j = i
      · subst hij
        simp [hip]
        nlinarith
      · simp [hip, hij]

theorem ne_of_coord {u v : B →₀ ℝ} (i : B) (h : u i ≠ v i) : u ≠ v := fun e => h (by rw [e])

/-- The vertices compatible with `-α_x` and `-α_z` are `-α_y` and `α_y`. -/
theorem rank3_common (cs : CoxeterSystem M W) (x y z : B) (hB : ∀ b, b = x ∨ b = y ∨ b = z)
    {u : B →₀ ℝ} (hu : u ∈ aPos cs) (hux : u x = 0) (huz : u z = 0) :
    u = -simpleRoot y ∨ u = simpleRoot y := by
  rcases (F16.mem_aPos cs u).1 hu with hpos | ⟨j, rfl⟩
  · right
    apply eq_simple_of_support hpos y
    intro j hj
    rcases hB j with h | h | h
    · rw [h]; exact hux
    · exact absurd h hj
    · rw [h]; exact huz
  · left
    rcases hB j with h | h | h
    · rw [h, negSimple_apply_self] at hux; norm_num at hux
    · rw [h]
    · rw [h, negSimple_apply_self] at huz; norm_num at huz

/-- `N(-α_y) = {-α_x, α_x, -α_z, α_z}` in a linear system `x - y - z`. -/
theorem rank3_nbr_negY {χ : Bicolouring cs} (hC1 : CompatC1 χ) (x y z : B) (hB : ∀ b, b = x ∨ b = y ∨ b = z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h3 : M x z = 2) :
    nbr χ (-simpleRoot y) = {-simpleRoot x, simpleRoot x, -simpleRoot z, simpleRoot z} := by
  classical
  have hlf : ∀ j, j ≠ x → j ≠ y → M x j = 2 := by
    intro j hjx hjy
    rcases hB j with h | h | h
    · exact absurd h hjx
    · exact absurd h hjy
    · rw [h]; exact h3
  ext u
  rw [mem_nbr_negSimple hC1 y]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, huy⟩
    rcases (F16.mem_aPos cs u).1 hu with hpos | ⟨j, rfl⟩
    · by_cases hux : u x = 0
      · right; right; right
        apply eq_simple_of_support hpos z
        intro j hj
        rcases hB j with h | h | h
        · rw [h]; exact hux
        · rw [h]; exact huy
        · exact absurd h hj
      · right; left
        by_contra hne
        exact hux (leaf_coord_zero cs x y hxy hlf hu huy (ne_negSimple_of_nonneg hpos.2 x) hne)
    · rcases hB j with h | h | h
      · left; rw [h]
      · rw [h, negSimple_apply_self] at huy; norm_num at huy
      · right; right; left; rw [h]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨negSimple_mem_aPos cs x, negSimple_apply_ne hxy.symm⟩
    · exact ⟨F47.Shared.simpleRoot_mem_aPos' cs x, by simp [simpleRoot, Finsupp.single_apply, hxy]⟩
    · exact ⟨negSimple_mem_aPos cs z, negSimple_apply_ne hyz⟩
    · exact ⟨F47.Shared.simpleRoot_mem_aPos' cs z, by simp [simpleRoot, Finsupp.single_apply, hyz.symm]⟩

theorem rank3_nbr_negY_card {χ : Bicolouring cs} (hC1 : CompatC1 χ) (x y z : B)
    (hB : ∀ b, b = x ∨ b = y ∨ b = z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h3 : M x z = 2) :
    (nbr χ (-simpleRoot y)).card = 4 := by
  classical
  rw [rank3_nbr_negY hC1 x y z hB hxy hyz hxz h3]
  have d1 : (-simpleRoot x : B →₀ ℝ) ≠ simpleRoot x := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot x x e.symm
  have d2 : (-simpleRoot x : B →₀ ℝ) ≠ -simpleRoot z := negSimple_ne_negSimple hxz
  have d3 : (-simpleRoot x : B →₀ ℝ) ≠ simpleRoot z := negSimple_ne_simple x z
  have d4 : (simpleRoot x : B →₀ ℝ) ≠ -simpleRoot z := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot x z e
  have d5 : (simpleRoot x : B →₀ ℝ) ≠ simpleRoot z := simpleRoot_ne_simpleRoot hxz
  have d6 : (-simpleRoot z : B →₀ ℝ) ≠ simpleRoot z := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot z z e.symm
  simp [Finset.card_insert_of_notMem, d1, d2, d3, d4, d5, d6]

/-- `|N(-α_x)| ≥ 5` when `m_yz ≠ 2` (`-α_y, -α_z, α_y, α_z, s_z α_y`). -/
theorem nbr_negX_card_ge_five {χ : Bicolouring cs} (hC1 : CompatC1 χ) (x y z : B) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h2 : M y z ≠ 2) : 5 ≤ (nbr χ (-simpleRoot x)).card := by
  classical
  have hzy : M z y ≠ 2 := by rw [M.symmetric z y]; exact h2
  obtain ⟨c, hc, -, hσ, hσpos⟩ := refl_root cs (j := z) (p := y) (Ne.symm hyz) hzy
  set σ : B →₀ ℝ := F16.CoxeterSystem.geometricRepresentation cs (cs.simple z) (simpleRoot y) with hσdef
  have hσA : σ ∈ aPos cs := mem_aPos_of_pos hσpos
  have hσy : σ y = 1 := by rw [hσ]; simp [simpleRoot, Finsupp.single_apply, hyz]
  have hσz : σ z = c := by rw [hσ]; simp [simpleRoot, Finsupp.single_apply, hyz.symm]
  have hσx : σ x = 0 := by rw [hσ]; simp [simpleRoot, Finsupp.single_apply, hxy, hxz]
  have hsub : ({-simpleRoot y, -simpleRoot z, simpleRoot y, simpleRoot z, σ} : Finset (B →₀ ℝ)) ⊆
      nbr χ (-simpleRoot x) := by
    intro u hu
    rw [mem_nbr_negSimple hC1 x]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact ⟨negSimple_mem_aPos cs y, negSimple_apply_ne hxy⟩
    · exact ⟨negSimple_mem_aPos cs z, negSimple_apply_ne hxz⟩
    · exact ⟨F47.Shared.simpleRoot_mem_aPos' cs y, by simp [simpleRoot, Finsupp.single_apply, hxy]⟩
    · exact ⟨F47.Shared.simpleRoot_mem_aPos' cs z, by simp [simpleRoot, Finsupp.single_apply, hxz]⟩
    · exact ⟨hσA, hσx⟩
  have hcard : ({-simpleRoot y, -simpleRoot z, simpleRoot y, simpleRoot z, σ} : Finset (B →₀ ℝ)).card = 5 := by
    have e12 : (-simpleRoot y : B →₀ ℝ) ≠ -simpleRoot z := negSimple_ne_negSimple hyz
    have e13 : (-simpleRoot y : B →₀ ℝ) ≠ simpleRoot y := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot y y e.symm
    have e14 : (-simpleRoot y : B →₀ ℝ) ≠ simpleRoot z := negSimple_ne_simple y z
    have e15 : (-simpleRoot y : B →₀ ℝ) ≠ σ := ne_of_coord y (by rw [hσy, negSimple_apply_self]; norm_num)
    have e23 : (-simpleRoot z : B →₀ ℝ) ≠ simpleRoot y := negSimple_ne_simple z y
    have e24 : (-simpleRoot z : B →₀ ℝ) ≠ simpleRoot z := fun e => F47.Shared.simpleRoot_ne_neg_simpleRoot z z e.symm
    have e25 : (-simpleRoot z : B →₀ ℝ) ≠ σ := ne_of_coord z (by rw [hσz, negSimple_apply_self]; linarith)
    have e34 : (simpleRoot y : B →₀ ℝ) ≠ simpleRoot z := simpleRoot_ne_simpleRoot hyz
    have e35 : (simpleRoot y : B →₀ ℝ) ≠ σ := ne_of_coord z (by rw [hσz]; simp [simpleRoot, Finsupp.single_apply, hyz]; linarith)
    have e45 : (simpleRoot z : B →₀ ℝ) ≠ σ := ne_of_coord y (by rw [hσy]; simp [simpleRoot, Finsupp.single_apply, hyz.symm])
    simp [Finset.card_insert_of_notMem, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45]
  calc 5 = _ := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

end Path

end Rank3ApiAux2

end F51
