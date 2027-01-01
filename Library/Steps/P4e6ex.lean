/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4ebit

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4E6EX

open PaperIV P4EBIT F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The nodes 2, 3, 4, 5 of the text; `e` counts the nodes from 0. -/
def nodes (e : B ≃ Fin 6) : Set B := {i | e i = 1 ∨ e i = 2 ∨ e i = 3 ∨ e i = 4}

/-- `u 0, u 1, u 2, u 3` are the letters of `W(D_4)` on the nodes 2, 3, 4, 5: the simple roots of the nodes 3, 4, 5, 2 of the text are
`u 0 - u 1`, `u 1 - u 2`, `u 2 - u 3` and `u 2 + u 3`. -/
def IsLetters (e : B ≃ Fin 6) (u : Fin 4 → V B) : Prop :=
  simpleRoot (e.symm 2) = u 0 - u 1 ∧ simpleRoot (e.symm 3) = u 1 - u 2 ∧
    simpleRoot (e.symm 4) = u 2 - u 3 ∧ simpleRoot (e.symm 1) = u 2 + u 3

/-- `w` acts on the letters as a product of two negative cycles of length 2: `w (u i) = ε i • u (π i)` with signs `ε i`, the
permutation `π` of the four letters is a product of two disjoint transpositions, and the product of the signs on each of the two
cycles is `-1`. -/
def TwoNegativeCycles (cs : CoxeterSystem M W) (u : Fin 4 → V B) (w : W) : Prop :=
  ∃ (π : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, rho cs w (u i) = ε i • u (π i)) ∧
    (∀ i, π i ≠ i ∧ π (π i) = i) ∧ ∀ i, ε i * ε (π i) = -1

/-- **The example in type `E_6`** of Section 3 of the earlier paper on fixed complexes and reflection traces. -/
def UNIT_P4E6EX : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (e : B ≃ Fin 6),
    (∀ i j, M i j = eLabel (e i) (e j)) →
    -- the colouring with node 1 black: the white class is {2, 3, 5}, and the branch node 4 is black
    (∃ χ : Bicolouring cs, χ.colour (e.symm 0) = true) ∧
    (∀ χ : Bicolouring cs, χ.colour (e.symm 0) = true →
      (∀ i, i ∈ colourClass χ .S ↔ e i = 1 ∨ e i = 2 ∨ e i = 4) ∧ e.symm 3 ∈ colourClass χ .SR ∧
        ∀ i, IsBranchNode M i ↔ i = e.symm 3) ∧
    -- the diagram on the nodes 2, 3, 4, 5 is connected of type D_4, with four letters
    IsDiagramComponent M (nodes e) (nodes e) ∧ IsTypeDOn M (nodes e) 4 ∧
    ∃ u : Fin 4 → V B, IsLetters e u ∧ (∀ u', IsLetters e u' → u' = u) ∧
      (∀ i j, F16.CoxeterMatrix.geometricForm M (u i) (u j) = if i = j then 1 / 2 else 0) ∧
      -- there is such an element w
      (∃ w ∈ F16.parabolic cs (nodes e), TwoNegativeCycles cs u w) ∧
      ∀ w ∈ F16.parabolic cs (nodes e),
        -- a product of two negative cycles of length 2 is the same as w^2 = -1 on the span
        (TwoNegativeCycles cs u w ↔ ∀ y ∈ Submodule.span ℝ (simpleRoot '' nodes e), rho cs (w ^ 2) y = -y) ∧
        (TwoNegativeCycles cs u w →
          -- w fixes the orthogonal plane
          (∀ y : V B, (∀ i ∈ nodes e, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0) → rho cs w y = y) ∧
          Module.finrank ℝ (wallSpace M (nodes e)) = 2 ∧
          -- the characteristic polynomial, and Fix(-w) = 0
          LinearMap.charpoly (rho cs w) = (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 + 1) ^ 2 ∧
          (rho cs w).eigenspace (-1) = ⊥ ∧
          -- Pc(w^2) = W(D_4), and Z(w) is the root system of type D_4 on the nodes 2, 3, 4, 5
          parabolicClosure cs (w ^ 2) = F16.parabolic cs (nodes e) ∧
          residualRoots cs w = {a | a ∈ roots cs ∧ a ∈ Submodule.span ℝ (simpleRoot '' nodes e)} ∧
          -- D(w) = 2^2, κ(w) = 0, b(w) = 1, p(w) = 2
          movingDet cs w = 2 ^ 2 ∧ valuationBit cs w = 0 ∧ obstruction cs w = 1 ∧ nonrealPairs cs w = 2 ∧
          -- the two dimensions, for the colouring with node 1 black
          ∀ χ : Bicolouring cs, χ.colour (e.symm 0) = true →
            F1.dim (Kfw cs χ .S w) = -1 ∧ F1.dim (Kfw cs χ .SR w) = 1)

end P4E6EX

namespace HXP4E6

open PaperIV P4EBIT F16 P4E6EX HXP4EGE HXP4EGF HXP4EGG Matrix
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (e : B ≃ Fin 6)

abbrev a (e : B ≃ Fin 6) (i : Fin 6) : V B := simpleRoot (e.symm i)

def c (i j : Fin 6) : ℝ := if eLabel i j = 1 then 2 else if eLabel i j = 3 then -1 else 0

include cs in
theorem form_c (he : ∀ i j, M i j = eLabel (e i) (e j)) (i j : Fin 6) :
    F16.CoxeterMatrix.geometricForm M (a e i) (a e j) = c i j / 2 := by
  have h : M (e.symm i) (e.symm j) = eLabel i j := by rw [he]; simp
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h]
  have h3 : eLabel i j = 1 ∨ eLabel i j = 2 ∨ eLabel i j = 3 := by clear h; revert i j; decide
  unfold c
  rcases h3 with h | h | h <;> rw [h] <;> norm_num

theorem tab (he : ∀ i j, M i j = eLabel (e i) (e j)) (i j : Fin 6) :
    rho cs (cs.simple (e.symm i)) (a e j) = a e j - c i j • a e i := by
  have := F16.Glue.geometricRepresentation_simple_apply cs (e.symm i) (a e j)
  rw [form_c cs e he] at this
  rw [show rho cs (cs.simple (e.symm i)) (a e j) = _ from this]
  congr 2; ring

/-- The letters. -/
def lt (e : B ≃ Fin 6) : Fin 4 → V B :=
  ![a e 2 + a e 3 + (1 / 2 : ℝ) • (a e 4 + a e 1), a e 3 + (1 / 2 : ℝ) • (a e 4 + a e 1), (1 / 2 : ℝ) • (a e 4 + a e 1),
    (1 / 2 : ℝ) • (a e 1 - a e 4)]

theorem lt_letters : IsLetters e (lt e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [lt, a, Matrix.cons_val] <;> module

theorem lt_unique (u : Fin 4 → V B) (h : IsLetters e u) : u = lt e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  funext i
  fin_cases i <;> simp only [lt, a, h1, h2, h3, h4, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> module

include cs in
theorem lt_form (he : ∀ i j, M i j = eLabel (e i) (e j)) (i j : Fin 4) :
    F16.CoxeterMatrix.geometricForm M (lt e i) (lt e j) = if i = j then 1 / 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [lt, form_c cs e he, c, eLabel, -one_div] <;> norm_num

theorem mem_nodes {i : B} : i ∈ nodes e ↔ ∃ k : Fin 6, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) ∧ i = e.symm k :=
  ⟨fun h => ⟨e i, h, by simp⟩, fun ⟨k, h, hi⟩ => by subst hi; simpa [nodes] using h⟩

theorem simple_letters (he : ∀ i j, M i j = eLabel (e i) (e j)) (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) (i : Fin 4) :
    ∃ (j : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) ∧ rho cs (cs.simple (e.symm k)) (lt e i) = s • lt e j := by
  have key : ∀ (j : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) → rho cs (cs.simple (e.symm k)) (lt e i) = s • lt e j →
    ∃ (j : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) ∧ rho cs (cs.simple (e.symm k)) (lt e i) = s • lt e j := fun j s h1 h2 => ⟨j, s, h1, h2⟩
  rcases hk with rfl | rfl | rfl | rfl
  · refine key (![0, 1, 3, 2] i) (![1, 1, -1, -1] i) (by fin_cases i <;> simp) ?_
    fin_cases i <;> simp only [lt, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_sub, map_smul, tab cs e he] <;>
      norm_num [c, eLabel] <;> module
  · refine key (![1, 0, 2, 3] i) 1 (Or.inl rfl) ?_
    fin_cases i <;> simp only [lt, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_sub, map_smul, tab cs e he] <;>
      norm_num [c, eLabel] <;> module
  · refine key (![0, 2, 1, 3] i) 1 (Or.inl rfl) ?_
    fin_cases i <;> simp only [lt, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_sub, map_smul, tab cs e he] <;>
      norm_num [c, eLabel] <;> module
  · refine key (![0, 1, 3, 2] i) 1 (Or.inl rfl) ?_
    fin_cases i <;> simp only [lt, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_sub, map_smul, tab cs e he] <;>
      norm_num [c, eLabel] <;> module

theorem para_letters (he : ∀ i j, M i j = eLabel (e i) (e j)) : ∀ q ∈ F16.parabolic cs (nodes e), ∀ i : Fin 4,
    ∃ (j : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) ∧ rho cs q (lt e i) = s • lt e j := by
  refine para_ind cs (p := fun q => ∀ i : Fin 4, ∃ (j : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) ∧ rho cs q (lt e i) = s • lt e j) ?_ ?_
  · intro i; exact ⟨i, 1, Or.inl rfl, by rw [r1, one_smul]⟩
  · intro b hb q ih i
    obtain ⟨k, hk, rfl⟩ := (mem_nodes e).1 hb
    obtain ⟨j, s, hs, h⟩ := ih i
    obtain ⟨j', s', hs', h'⟩ := simple_letters cs e he k hk j
    refine ⟨j', s * s', ?_, by rw [rm, h, map_smul, h', smul_smul]⟩
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num

theorem lt_eq {i j : Fin 4} {s : ℝ} (h : lt e i = s • lt e j) : i = j ∧ s = 1 := by
  have ev : ∀ k l : Fin 6, (a e k) (e.symm l) = if k = l then 1 else 0 := by
    intro k l
    simp [a, simpleRoot, Finsupp.single_apply]
  have h1 := DFunLike.congr_fun h (e.symm 1)
  have h2 := DFunLike.congr_fun h (e.symm 2)
  have h3 := DFunLike.congr_fun h (e.symm 3)
  have h4 := DFunLike.congr_fun h (e.symm 4)
  fin_cases i <;> fin_cases j <;> simp [lt, ev] at h1 h2 h3 h4 ⊢ <;> linarith

theorem sq_of_cycles {w : W} (h : TwoNegativeCycles cs (lt e) w) : ∀ y ∈ E (nodes e), rho cs (w ^ 2) y = -y := by
  obtain ⟨π, ε, -, h1, h2, h3⟩ := h
  have hu : ∀ i, rho cs (w ^ 2) (lt e i) = -lt e i := by
    intro i
    rw [pow_two, rm, h1, map_smul, h1, smul_smul, h3, (h2 i).2, neg_one_smul]
  obtain ⟨g1, g2, g3, g4⟩ := lt_letters e
  intro y hy
  rw [E_span] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    obtain ⟨k, hk, rfl⟩ := (mem_nodes e).1 hj
    rcases hk with rfl | rfl | rfl | rfl
    · rw [g4, map_add, hu, hu]; module
    · rw [g1, map_sub, hu, hu]; module
    · rw [g2, map_sub, hu, hu]; module
    · rw [g3, map_sub, hu, hu]; module
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, h1, h2]; module
  | smul c x _ h1 => rw [map_smul, h1]; module

theorem lt_mem (i : Fin 4) : lt e i ∈ E (nodes e) := by
  have h : ∀ k : Fin 6, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) → a e k ∈ E (nodes e) := fun k hk => simple_mem_E ((mem_nodes e).2 ⟨k, hk, rfl⟩)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have h4 := h 4 (by simp)
  have h5 := Submodule.smul_mem _ (1 / 2 : ℝ) (add_mem h4 h1)
  fin_cases i
  · exact add_mem (add_mem h2 h3) h5
  · exact add_mem h3 h5
  · exact h5
  · exact Submodule.smul_mem _ (1 / 2 : ℝ) (sub_mem h1 h4)

theorem cycles_of_sq (he : ∀ i j, M i j = eLabel (e i) (e j)) {w : W} (hw : w ∈ F16.parabolic cs (nodes e))
    (h : ∀ y ∈ E (nodes e), rho cs (w ^ 2) y = -y) : TwoNegativeCycles cs (lt e) w := by
  choose p s hs hp using para_letters cs e he w hw
  have key : ∀ i, p (p i) = i ∧ s i * s (p i) = -1 := by
    intro i
    have h1 := h _ (lt_mem e i)
    rw [pow_two, rm, hp, map_smul, hp, smul_smul] at h1
    have h2 : lt e i = (-(s i * s (p i))) • lt e (p (p i)) := by rw [neg_smul, h1, neg_neg]
    obtain ⟨h3, h4⟩ := lt_eq e h2
    exact ⟨h3.symm, by linarith⟩
  refine ⟨Function.Involutive.toPerm p fun i => (key i).1, s, hs, hp, fun i => ⟨fun h1 => ?_, (key i).1⟩, fun i => (key i).2⟩
  have h2 := (key i).2
  change p i = i at h1
  rw [h1] at h2
  nlinarith [mul_self_nonneg (s i)]

/-- The element `s_2 s_4 s_2 s_3 s_4 s_5` (numbering of the text). -/
def w0 : W := cs.simple (e.symm 1) * (cs.simple (e.symm 3) * (cs.simple (e.symm 1) * (cs.simple (e.symm 2) *
  (cs.simple (e.symm 3) * cs.simple (e.symm 4)))))

theorem w0_mem : w0 cs e ∈ F16.parabolic cs (nodes e) := by
  have h : ∀ k : Fin 6, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) → cs.simple (e.symm k) ∈ F16.parabolic cs (nodes e) :=
    fun k hk => simple_mem cs ((mem_nodes e).2 ⟨k, hk, rfl⟩)
  exact mul_mem (h 1 (by simp)) (mul_mem (h 3 (by simp)) (mul_mem (h 1 (by simp)) (mul_mem (h 2 (by simp))
    (mul_mem (h 3 (by simp)) (h 4 (by simp))))))

theorem w0_sq (he : ∀ i j, M i j = eLabel (e i) (e j)) : ∀ y ∈ E (nodes e), rho cs (w0 cs e ^ 2) y = -y := by
  have t : ∀ k : Fin 6, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) → rho cs (w0 cs e ^ 2) (a e k) = -a e k := by
    rintro k (rfl | rfl | rfl | rfl) <;>
    · rw [pow_two, w0]
      simp only [rm, map_add, map_sub, map_smul, map_neg, tab cs e he]
      norm_num [c, eLabel]
      try module
  intro y hy
  rw [E_span] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    obtain ⟨k, hk, rfl⟩ := (mem_nodes e).1 hj
    exact t k hk
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, h1, h2]; module
  | smul c x _ h1 => rw [map_smul, h1]; module

/-! ### The parabolic closure and the fixed plane -/

theorem perp_fix {q : W} (hq : q ∈ F16.parabolic cs (nodes e)) : ∀ y : V B,
    (∀ i ∈ nodes e, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0) → rho cs q y = y := by
  refine para_ind cs (p := fun q => ∀ y : V B, (∀ i ∈ nodes e, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0) → rho cs q y = y) ?_ ?_ q hq
  · intro y _; exact r1 cs y
  · intro i hi q ih y hy
    have h2 : rho cs (cs.simple i) y = y - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) y) • simpleRoot i :=
      F16.Glue.geometricRepresentation_simple_apply cs i _
    rw [rm, ih y hy, h2, hy i hi]; simp

theorem sub_mem_E {q : W} (hq : q ∈ F16.parabolic cs (nodes e)) : ∀ y : V B, rho cs q y - y ∈ E (nodes e) := by
  refine para_ind cs (p := fun q => ∀ y : V B, rho cs q y - y ∈ E (nodes e)) ?_ ?_ q hq
  · intro y; rw [r1, sub_self]; exact zero_mem _
  · intro i hi q ih y
    have h2 : rho cs (cs.simple i) (rho cs q y) = rho cs q y -
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (rho cs q y)) • simpleRoot i :=
      F16.Glue.geometricRepresentation_simple_apply cs i _
    rw [rm, h2, show ∀ z t : V B, z - t - y = (z - y) - t from fun z t => by abel]
    exact sub_mem (ih y) (Submodule.smul_mem _ _ (simple_mem_E hi))

section Main
variable {w : W} (hw : w ∈ F16.parabolic cs (nodes e)) (hs : ∀ y ∈ E (nodes e), rho cs (w ^ 2) y = -y)
include hw hs

omit hw in
theorem fixed_perp {y : V B} (hy : y ∈ fixed cs (w ^ 2)) :
    ∀ i ∈ nodes e, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0 := by
  intro i hi
  have h := rform cs (w ^ 2) (simpleRoot i) y
  rw [hs _ (simple_mem_E hi), (mem_fixed_iff cs _ y).1 hy, map_neg, LinearMap.neg_apply] at h
  linarith

theorem fixed_eq : fixed cs (w ^ 2) = wallSpace M (nodes e) := by
  ext y
  rw [mem_wallSpace_iff]
  exact ⟨fixed_perp cs e hs, fun h => (mem_fixed_iff cs _ y).2 (perp_fix cs e (pow_mem hw 2) y h)⟩

theorem closure_eq : parabolicClosure cs (w ^ 2) = F16.parabolic cs (nodes e) := by
  apply le_antisymm
  · exact sInf_le ⟨pow_mem hw 2, 1, nodes e, fun u => by simp⟩
  · rw [parabolicClosure_eq_fixer]
    intro q hq
    rw [F73.RootApi.mem_fixer_iff]
    exact fun y hy => perp_fix cs e hq y (fixed_perp cs e hs hy)

theorem pres : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) 1 (nodes e) := by
  rw [closure_eq cs e hw hs]
  exact fun u => by simp

theorem residual : residualRoots cs w = {a | a ∈ roots cs ∧ a ∈ Submodule.span ℝ (simpleRoot '' nodes e)} := by
  rw [HXP4EGK.residual_eq cs (pres cs e hw hs)]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [r1]; exact hz
  · intro hy; exact ⟨y, hy, r1 cs y⟩

theorem fix_neg : (rho cs w).eigenspace (-1) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hy
  have h1 : y ∈ fixed cs (w ^ 2) := by rw [mem_fixed_iff, pow_two, rm, hy, map_neg, hy, neg_neg]
  have h2 := perp_fix cs e hw y (fixed_perp cs e hs h1)
  rw [hy] at h2
  rw [Submodule.mem_bot]
  have h3 : (2 : ℝ) • y = 0 := by
    rw [two_smul]; nth_rw 1 [← h2]; exact neg_add_cancel y
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

theorem card_nodes : Nat.card (nodes e) = 4 := by
  have h : Nat.card (nodes e) = Nat.card {k : Fin 6 // k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4} :=
    Nat.card_congr (e.subtypeEquiv fun i => Iff.rfl)
  rw [h, Nat.card_eq_fintype_card]
  decide

theorem pairs : nonrealPairs cs w = 2 := by
  have h1 := parabolicRank_eq_card_presentation cs (pres cs e hw hs)
  change Module.finrank ℝ (Submodule.span ℝ (parabolicRoots cs w)) = _ at h1
  rw [parabolicRank_eq_twice_nonrealPairs, card_nodes cs e hw hs] at h1
  omega

theorem rank_plane : realFixedRank cs w = 2 := by
  have h1 := card_upper_roots_add_fixed cs w
  rw [pairs cs e hw hs, Fintype.card_congr e, Fintype.card_fin] at h1
  omega

end Main

/-! ### The characteristic polynomial -/

theorem charpoly_sq {κ : Type} [Fintype κ] [DecidableEq κ] (N : Matrix κ κ ℝ) (h : N * N = -1) (hc : Fintype.card κ = 4) :
    N.charpoly = (Polynomial.X ^ 2 + 1) ^ 2 := by
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
    rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from (map_one _).symm]; exact Polynomial.natDegree_X_pow_add_C
  have hmon : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).Monic := by
    rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from (map_one _).symm]; exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ) := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have := (Polynomial.mem_roots'.1 hx).2
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at this
    nlinarith [sq_nonneg x]
  let P : Matrix κ κ ℝ →+* Matrix κ κ (Polynomial ℝ) := (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix
  have hP : P N * P N = -1 := by rw [← map_mul, h, map_neg, map_one]
  let Y : Matrix κ κ (Polynomial ℝ) := Matrix.scalar κ Polynomial.X
  have hY : Commute Y (P N) := Matrix.scalar_commute _ (fun r => Commute.all _ _) _
  have h1 : (Y - P N) * (Y + P N) = Matrix.scalar κ (Polynomial.X ^ 2 + 1 : Polynomial ℝ) := by
    rw [sub_mul, mul_add, mul_add, hP, hY.eq, map_add, map_one, map_pow, pow_two]
    abel
  have h2 : N.charpoly ∣ (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ^ 4 := by
    refine ⟨(Y + P N).det, ?_⟩
    rw [Matrix.charpoly, show Matrix.charmatrix N = Y - P N from rfl, ← Matrix.det_mul, h1, Matrix.scalar_apply, Matrix.det_diagonal]
    simp [hc]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow hirr.prime _).1 h2
  have h3 := Polynomial.eq_of_monic_of_associated N.charpoly_monic (hmon.pow i) hi
  have h4 := N.charpoly_natDegree_eq_dim
  rw [h3, hmon.natDegree_pow, hdeg, hc] at h4
  rw [h3, show i = 2 by omega]

theorem charpoly_w {w : W} (hw : w ∈ F16.parabolic cs (nodes e)) (hs : ∀ y ∈ E (nodes e), rho cs (w ^ 2) y = -y) :
    LinearMap.charpoly (rho cs w) = (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 + 1) ^ 2 := by
  let I := nodes e
  have hstab : ∀ y ∈ E I, rho cs w y ∈ E I := fun y hy => by
    have := add_mem (sub_mem_E cs e hw y) hy
    rwa [sub_add_cancel] at this
  have h0 : ∀ j ∈ I, ∀ i, i ∉ I → Nm cs w i j = 0 := Nm_zero cs hstab
  have hm : (Nm cs w).charpoly = LinearMap.charpoly (rho cs w) := by
    rw [← LinearMap.charpoly_toMatrix (rho cs w) (Finsupp.basisSingleOne (R := ℝ) (ι := B))]
    congr 1
    ext i j
    simp [Nm, LinearMap.toMatrix_apply, simpleRoot]
  have hcard : Fintype.card {i // i ∈ I} = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact card_nodes cs e hw hs
  have hcard' : Fintype.card {i // i ∉ I} = 2 := by
    rw [Fintype.card_subtype_compl, hcard, Fintype.card_congr e, Fintype.card_fin]
  rw [← hm, Matrix.charpoly, Matrix.twoBlockTriangular_det _ (fun i => i ∈ I) (fun i hi j hj => by
    rw [Matrix.charmatrix_apply_ne _ _ _ (fun h : i = j => hi (by rw [h]; exact hj)), h0 j hj i hi]; simp), mul_comm]
  congr 1
  · have h1 : (Matrix.charmatrix (Nm cs w)).toSquareBlockProp (fun i => ¬ i ∈ I) =
        Matrix.scalar {i // ¬ i ∈ I} (Polynomial.X - 1 : Polynomial ℝ) := by
      ext1 i j
      have h2 : Nm cs w i.val j.val = if i = j then 1 else 0 := by
        have h3 := mem_E.1 (sub_mem_E cs e hw (simpleRoot j.val)) i.val i.2
        rw [Finsupp.sub_apply, sub_eq_zero] at h3
        change (rho cs w (simpleRoot j.val)) i.val = _
        rw [h3]
        simp [simpleRoot, Finsupp.single_apply, Subtype.ext_iff, eq_comm]
      rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.charmatrix_apply, h2]
      by_cases h : i = j
      · subst h; simp
      · have h' : i.val ≠ j.val := fun h1 => h (Subtype.ext h1)
        simp [h, h']
    rw [h1, Matrix.scalar_apply, Matrix.det_diagonal]
    simp [hcard']
  · have h1 : (Matrix.charmatrix (Nm cs w)).toSquareBlockProp (fun i => i ∈ I) =
        Matrix.charmatrix ((Nm cs w).submatrix (Subtype.val : {i // i ∈ I} → B) Subtype.val) := by
      ext1 i j
      rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.charmatrix_apply, Matrix.charmatrix_apply]
      simp [Matrix.diagonal_apply, Subtype.ext_iff]
    rw [h1]
    refine charpoly_sq _ ?_ hcard
    ext i j
    have h2 : (Nm cs (w * w)) i.val j.val = -(if i = j then 1 else 0) := by
      change (rho cs (w * w) (simpleRoot j.val)) i.val = _
      rw [← pow_two, hs _ (simple_mem_E j.2)]
      simp [simpleRoot, Finsupp.single_apply, Subtype.ext_iff, eq_comm]
    rw [Nm_mul, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ I)] at h2
    have h3 : ∑ k : {k // k ∉ I}, Nm cs w i.val k.val * Nm cs w k.val j.val = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [h0 j.val j.2 k.val k.2, mul_zero]
    rw [h3, add_zero] at h2
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    exact h2

theorem det_w {w : W} (hw : w ∈ F16.parabolic cs (nodes e)) (hs : ∀ y ∈ E (nodes e), rho cs (w ^ 2) y = -y) :
    movingDet cs w = 2 ^ 2 := by
  obtain ⟨g, h1, h2⟩ := HXP4EGL.cp_split cs w
  have h3 := finrank_fixed_sq cs w
  rw [rank_plane cs e hw hs, fix_neg cs e hw hs, finrank_bot, add_zero] at h3
  rw [← finrank_eigenspace_eq_rootMultiplicity cs w 1, ← finrank_eigenspace_eq_rootMultiplicity cs w (-1), ← h3,
    fix_neg cs e hw hs, finrank_bot, pow_zero, mul_one, charpoly_w cs e hw hs, Polynomial.C_1] at h1
  have h4 : (Polynomial.X - 1 : Polynomial ℝ) ^ 2 ≠ 0 := by
    rw [← Polynomial.C_1]; exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [← h2, ← mul_left_cancel₀ h4 h1]
  simp; norm_num

/-! ### The diagram -/

theorem adj_e (he : ∀ i j, M i j = eLabel (e i) (e j)) (k l : Fin 6) :
    (F16.coxeterGraph M).Adj (e.symm k) (e.symm l) ↔ k ≠ l ∧ eLabel k l ≠ 2 := by
  rw [adj_iff, he]; simp

theorem comp_D (he : ∀ i j, M i j = eLabel (e i) (e j)) : IsDiagramComponent M (nodes e) (nodes e) := by
  refine ⟨le_rfl, ?_, fun _ _ _ hj _ => hj⟩
  have h3 : e.symm 3 ∈ nodes e := (mem_nodes e).2 ⟨3, by simp, rfl⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨e.symm 3, h3⟩, ?_⟩
  rintro ⟨i, hi⟩
  obtain ⟨k, hk, rfl⟩ := (mem_nodes e).1 hi
  by_cases h : k = 3
  · subst h; exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.comap_adj]
    change (F16.coxeterGraph M).Adj (e.symm 3) (e.symm k)
    rw [adj_e e he]
    rcases hk with rfl | rfl | rfl | rfl <;> first | (exact absurd rfl h) | decide

theorem irr (he : ∀ i j, M i j = eLabel (e i) (e j)) : F16.IsIrreducible M := by
  refine ⟨⟨e.symm 0⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have ad : ∀ k l : Fin 6, k ≠ l ∧ eLabel k l ≠ 2 → (F16.coxeterGraph M).Reachable (e.symm k) (e.symm l) :=
    fun k l h => ((adj_e e he k l).2 h).reachable
  refine ⟨e.symm 3, fun i => ?_⟩
  obtain ⟨k, rfl⟩ := e.symm.surjective i
  fin_cases k
  · exact (ad 3 2 (by decide)).trans (ad 2 0 (by decide))
  · exact ad 3 1 (by decide)
  · exact ad 3 2 (by decide)
  · exact SimpleGraph.Reachable.refl _
  · exact ad 3 4 (by decide)
  · exact (ad 3 4 (by decide)).trans (ad 4 5 (by decide))

theorem type_D (he : ∀ i j, M i j = eLabel (e i) (e j)) : IsTypeDOn M (nodes e) 4 := by
  refine ⟨le_rfl, ⟨fun i => (![0, 3, 0, 1, 2, 0] : Fin 6 → Fin 4) (e i.val),
    fun k => ⟨e.symm ((![2, 3, 4, 1] : Fin 4 → Fin 6) k), (mem_nodes e).2 ⟨_, by revert k; decide, rfl⟩⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk, rfl⟩ := (mem_nodes e).1 hi
    rcases hk with rfl | rfl | rfl | rfl <;> simp
  · intro k
    simp only [Equiv.apply_symm_apply]
    revert k; decide
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hk, rfl⟩ := (mem_nodes e).1 hi
    obtain ⟨l, hl, rfl⟩ := (mem_nodes e).1 hj
    simp only [he, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    clear hi hj
    revert k l; decide

theorem branch_iff (he : ∀ i j, M i j = eLabel (e i) (e j)) (i : B) : IsBranchNode M i ↔ i = e.symm 3 := by
  constructor
  · rintro ⟨x, y, z, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨x, rfl⟩ := e.symm.surjective x
    obtain ⟨y, rfl⟩ := e.symm.surjective y
    obtain ⟨z, rfl⟩ := e.symm.surjective z
    rw [adj_e e he] at h4 h5 h6
    rw [e.symm.injective.ne_iff] at h1 h2 h3
    congr 1
    revert i x y z; decide
  · rintro rfl
    refine ⟨e.symm 1, e.symm 2, e.symm 4, ?_, ?_, ?_, (adj_e e he _ _).2 (by decide), (adj_e e he _ _).2 (by decide),
      (adj_e e he _ _).2 (by decide)⟩ <;> rw [e.symm.injective.ne_iff] <;> decide

theorem colours (he : ∀ i j, M i j = eLabel (e i) (e j)) (χ : Bicolouring cs) (h : χ.colour (e.symm 0) = true) (i : B) :
    χ.colour i = (![true, false, false, true, false, true] : Fin 6 → Bool) (e i) := by
  have ad : ∀ k l : Fin 6, k ≠ l ∧ eLabel k l ≠ 2 → χ.colour (e.symm k) ≠ χ.colour (e.symm l) :=
    fun k l h => F16.Glue.colour_ne_of_adj χ ((adj_e e he k l).2 h)
  have a1 := ad 0 2 (by decide)
  have a2 := ad 2 3 (by decide)
  have a3 := ad 3 1 (by decide)
  have a4 := ad 3 4 (by decide)
  have a5 := ad 4 5 (by decide)
  obtain ⟨k, rfl⟩ := e.symm.surjective i
  rw [Equiv.apply_symm_apply]
  rw [h] at a1
  have b2 : χ.colour (e.symm 2) = false := by simpa using a1.symm
  rw [b2] at a2
  have b3 : χ.colour (e.symm 3) = true := by simpa using a2.symm
  rw [b3] at a3 a4
  have b1 : χ.colour (e.symm 1) = false := by simpa using a3.symm
  have b4 : χ.colour (e.symm 4) = false := by simpa using a4.symm
  rw [b4] at a5
  have b5 : χ.colour (e.symm 5) = true := by simpa using a5.symm
  fin_cases k
  · exact h
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5

theorem main : UNIT_P4E6EX := by
  intro B W _ _ _ M cs e he
  have cS : ∀ χ : Bicolouring cs, χ.colour (e.symm 0) = true → ∀ i, i ∈ colourClass χ .S ↔ e i = 1 ∨ e i = 2 ∨ e i = 4 := by
    intro χ h i
    simp only [colourClass, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [colours cs e he χ h i]
    generalize e i = k
    revert k; decide
  have cR : ∀ χ : Bicolouring cs, χ.colour (e.symm 0) = true → ∀ i, i ∈ colourClass χ .SR ↔ e i = 0 ∨ e i = 3 ∨ e i = 5 := by
    intro χ h i
    simp only [colourClass, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [colours cs e he χ h i]
    generalize e i = k
    revert k; decide
  refine ⟨?_, fun χ h => ⟨cS χ h, (cR χ h _).2 (by simp), branch_iff e he⟩, comp_D e he, type_D e he, lt e, lt_letters e,
    lt_unique e, lt_form cs e he, ⟨w0 cs e, w0_mem cs e, cycles_of_sq cs e he (w0_mem cs e) (w0_sq cs e he)⟩, fun w hw => ?_⟩
  · refine ⟨⟨fun i => (![true, false, false, true, false, true] : Fin 6 → Bool) (e i), fun i j h => ?_⟩, by simp⟩
    have h2 : e i = e j ∨ eLabel (e i) (e j) = 2 := by
      revert h
      generalize e i = k
      generalize e j = l
      revert k l; decide
    rw [← he] at h2
    have h3 := cs.simple_mul_simple_pow i j
    rcases h2 with h2 | h2
    · rw [e.injective h2]
    · rw [h2, pow_two] at h3
      have h4 := eq_inv_of_mul_eq_one_left h3
      rw [_root_.mul_inv_rev, cs.inv_simple, cs.inv_simple] at h4
      exact h4
  · have hiff : TwoNegativeCycles cs (lt e) w ↔ ∀ y ∈ E (nodes e), rho cs (w ^ 2) y = -y :=
      ⟨sq_of_cycles cs e, cycles_of_sq cs e he hw⟩
    refine ⟨by rw [← E_span]; exact hiff, fun h => ?_⟩
    have hs := hiff.1 h
    have hob : obstruction cs w = 1 := by
      rw [obstruction_eq_one_iff]
      exact ⟨1, nodes e, nodes e, 2, pres cs e hw hs, comp_D e he, le_rfl, type_D e he, w, hw, fun i _ => by rw [r1, one_mul]⟩
    refine ⟨perp_fix cs e hw, ?_, charpoly_w cs e hw hs, fix_neg cs e hw hs, closure_eq cs e hw hs, residual cs e hw hs,
      det_w cs e hw hs, ?_, hob, pairs cs e hw hs, fun χ hχ => ?_⟩
    · rw [← fixed_eq cs e hw hs]; exact rank_plane cs e hw hs
    · rw [valuationBit, det_w cs e hw hs, show ((2 : ℝ) ^ 2) = ((2 ^ 2 : ℕ) : ℝ) by norm_num, Nat.floor_natCast, padicValNat.prime_pow]
    · have hn : 2 ≤ Fintype.card B := by rw [Fintype.card_congr e, Fintype.card_fin]; norm_num
      have hd := (PaperIV.main.1 B W cs χ (irr e he) hn).1.1 w
      have hcS : (colourClass χ .S).card = 3 := by
        rw [← Finset.card_map e.toEmbedding, show (colourClass χ .S).map e.toEmbedding = {1, 2, 4} from ?_]
        · decide
        · ext k
          obtain ⟨i, rfl⟩ := e.surjective k
          rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, cS χ hχ i]; simp
      have hcR : (colourClass χ .SR).card = 3 := by
        rw [← Finset.card_map e.toEmbedding, show (colourClass χ .SR).map e.toEmbedding = {0, 3, 5} from ?_]
        · decide
        · ext k
          obtain ⟨i, rfl⟩ := e.surjective k
          rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, cR χ hχ i]; simp
      have bS : branchSign χ .S = -1 := by
        unfold branchSign
        refine ite_eq_right ?_
        rintro ⟨i, hi, hb⟩
        rw [branch_iff e he] at hb
        subst hb
        have := (cS χ hχ _).1 hi
        simp at this
      have bR : branchSign χ .SR = 1 := by
        unfold branchSign
        exact ite_eq_left ⟨e.symm 3, (cR χ hχ _).2 (by simp), (branch_iff e he _).2 rfl⟩
      rw [hd, hd, hcS, hcR, bS, bR, hob, pairs cs e hw hs]
      norm_num

end

end HXP4E6

theorem P4E6EX.unitProof_P4E6EX : P4E6EX.UNIT_P4E6EX := HXP4E6.main
