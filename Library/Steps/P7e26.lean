/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1ex22
public import Library.Steps.P1blcz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The earlier paper on parabolic geometry and homology, Example 2.6 (the running example, II): type A_2, m = 1. -/

namespace P7E26

open F1 F16 FUSS P1OF

/-- The five labels at `m = 1`: `-α_b, α_a, α_a + α_b, α_b, -α_a` (`a` in `J`, `b` not in `J`). -/
noncomputable def lb {B : Type} (a b : B) : Fin 5 → (B →₀ ℝ) × ℕ :=
  ![(-simpleRoot b, 1), (simpleRoot a, 1), (simpleRoot a + simpleRoot b, 1), (simpleRoot b, 1), (-simpleRoot a, 1)]

open Classical in
/-- The five clusters in the order of the text: `{-α_b, α_a}, {-α_b, -α_a}, {α_a, α_a + α_b}, {α_a + α_b, α_b}, {α_b, -α_a}`. -/
noncomputable def cl {B : Type} (a b : B) : Fin 5 → Finset ((B →₀ ℝ) × ℕ) :=
  ![{lb a b 0, lb a b 1}, {lb a b 0, lb a b 4}, {lb a b 1, lb a b 2}, {lb a b 2, lb a b 3}, {lb a b 3, lb a b 4}]

open Classical in
/-- The restriction faces of the text: `∅, {-α_a}, {α_a + α_b}, {α_b}, {α_b, -α_a}`. -/
noncomputable def rf {B : Type} (a b : B) : Fin 5 → Finset ((B →₀ ℝ) × ℕ) :=
  ![∅, {lb a b 4}, {lb a b 2}, {lb a b 3}, {lb a b 3, lb a b 4}]

open Classical in
/-- **Example 2.6 of the earlier paper on parabolic geometry and homology**: `W` of type `A_2`, `m = 1`, `J = {a}`. -/
def UNIT_P7E26 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a b : B), a ≠ b → (∀ i, i = a ∨ i = b) → M a b = 3 → χ.colour a = true → χ.colour b = false →
      -- the word: the labels and their positions
      (∀ x, x ∈ labelsM cs 1 ↔ ∃ i, x = lb a b i) ∧ (∀ i, pos χ 1 (lb a b i) = i.val) ∧
      -- the clusters are the five cyclically consecutive pairs
      (∀ C, IsCl χ 1 C ↔ ∃ k, C = cl a b k) ∧ (∀ C, IsCl χ 1 C ↔ ∃ i : Fin 5, C = {lb a b i, lb a b (i + 1)}) ∧
      -- the LEX order of the clusters and the restriction faces
      (∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ 1 ρ →
        (∀ k l, lexLt ρ (cl a b k) (cl a b l) ↔ k < l) ∧ ∀ k, Dset χ 1 ρ (cl a b k) = rf a b k) ∧
      -- the half-step: the images of `α_a, α_a + α_b, α_b`, at the positions `0, 1, 2` of the word of the other colouring
      (P1T51B.H χ 1 (lb a b 1) = lb a b 4 ∧ P1T51B.H χ 1 (lb a b 2) = lb a b 3 ∧ P1T51B.H χ 1 (lb a b 3) = lb a b 2) ∧
      (∀ i, pos (P1T51B.swapC χ) 1 (lb b a i) = i.val) ∧ lb b a 0 = lb a b 4 ∧ lb b a 1 = lb a b 3 ∧ lb b a 2 = lb a b 2 ∧
      lb b a 3 = lb a b 1 ∧ lb b a 4 = lb a b 0 ∧
      -- the positive clusters, their order and their restriction faces
      (∀ C, (IsCl χ 1 C ∧ ∀ x ∈ C, x.1 ∈ positiveRoots cs) ↔ C = cl a b 2 ∨ C = cl a b 3) ∧
      (∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) 1 ρ' →
        lexLt ρ' ((cl a b 2).image (P1T51B.H χ 1)) ((cl a b 3).image (P1T51B.H χ 1)) ∧
        P1BLK.Dpos χ 1 ρ' (cl a b 2) = ∅ ∧ P1BLK.Dpos χ 1 ρ' (cl a b 3) = {lb a b 3})

end P7E26

namespace HXP7E26

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open F1 F16 FUSS P1OF

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- Coordinates are ordered black, then white. -/
structure OrderedNodes (χ : Bicolouring cs) where
  a : B
  b : B
  ne : a ≠ b
  cover : ∀ t, t = a ∨ t = b
  black : χ.colour a = true
  white : χ.colour b = false
  three : M a b = 3

theorem frame_exists (χ : Bicolouring cs) (hc : Fintype.card B = 2)
    (hm : ∀ i j : B, i ≠ j → M i j = 3) : Nonempty (OrderedNodes χ) := by
  classical
  obtain ⟨i, j, hij, hu⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset B).card = 2 from hc)
  have cover (t : B) : t = i ∨ t = j := by
    simpa [hu] using (Finset.mem_univ t : t ∈ (Finset.univ : Finset B))
  have hcol : χ.colour i ≠ χ.colour j := by
    intro h
    have hz := Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij h
    rw [Glue.geometricForm_simpleRoot_simpleRoot, hm i j hij] at hz
    norm_num [Real.cos_pi_div_three] at hz
  cases hi : χ.colour i <;> cases hj : χ.colour j
  · exact (hcol (hi.trans hj.symm)).elim
  · exact ⟨⟨j, i, hij.symm, fun t => (cover t).symm, hj, hi, hm _ _ hij.symm⟩⟩
  · exact ⟨⟨i, j, hij, cover, hi, hj, hm _ _ hij⟩⟩
  · exact (hcol (hi.trans hj.symm)).elim

theorem colour_prods (F : OrderedNodes χ) :
    χ.prod true = cs.simple F.a ∧ χ.prod false = cs.simple F.b := by
  classical
  have single (k : Bool) (j : B) (h : ∀ t, χ.colour t = k ↔ t = j) :
      χ.prod k = cs.simple j := by
    have he : Finset.univ.filter (fun t => χ.colour t = k) = {j} := by
      ext t
      simp [h]
    unfold Bicolouring.prod
    exact (Finset.noncommProd_congr he (fun _ _ => rfl) _).trans
      (Finset.noncommProd_singleton _ _)
  constructor
  · apply single
    intro t
    rcases F.cover t with rfl | rfl <;> simp [F.black, F.white, F.ne.symm]
  · apply single
    intro t
    rcases F.cover t with rfl | rfl <;> simp [F.black, F.white, F.ne]

theorem order_three (F : OrderedNodes χ) : χ.order = 3 := by
  rw [Bicolouring.order, (colour_prods F).1, (colour_prods F).2,
    F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple, F.three]

noncomputable def plane (F : OrderedNodes χ) (x y : ℝ) : B →₀ ℝ :=
  x • simpleRoot F.a + y • simpleRoot F.b

@[simp] theorem plane_a (F : OrderedNodes χ) (x y : ℝ) : plane F x y F.a = x := by
  simp [plane, simpleRoot, F.ne, F.ne.symm]
@[simp] theorem plane_b (F : OrderedNodes χ) (x y : ℝ) : plane F x y F.b = y := by
  simp [plane, simpleRoot, F.ne, F.ne.symm]

theorem expand (F : OrderedNodes χ) (v : B →₀ ℝ) : plane F (v F.a) (v F.b) = v := by
  ext k
  rcases F.cover k with rfl | rfl <;> simp

noncomputable def point (F : OrderedNodes χ) (z : ℤ × ℤ) := plane F z.1 z.2

theorem point_inj (F : OrderedNodes χ) : Function.Injective (point F) := by
  intro u v h
  have ha := congrArg (fun x : B →₀ ℝ => x F.a) h
  have hb := congrArg (fun x : B →₀ ℝ => x F.b) h
  apply Prod.ext
  · simpa [point] using ha
  · simpa [point] using hb

@[simp] theorem point_a (F : OrderedNodes χ) : point F (1, 0) = simpleRoot F.a := by
  simp [point, plane]
@[simp] theorem point_b (F : OrderedNodes χ) : point F (0, 1) = simpleRoot F.b := by
  simp [point, plane]
@[simp] theorem point_neg (F : OrderedNodes χ) (z : ℤ × ℤ) :
    point F (-z) = -point F z := by
  simp [point, plane, neg_add_rev, add_comm]

def reflectBlack (z : ℤ × ℤ) : ℤ × ℤ := (z.2 - z.1, z.2)
def reflectWhite (z : ℤ × ℤ) : ℤ × ℤ := (z.1, z.1 - z.2)

theorem reflect_a (F : OrderedNodes χ) (z : ℤ × ℤ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple F.a) (point F z) = point F (reflectBlack z) := by
  simp only [point, plane, reflectBlack, Int.cast_sub, Glue.geometricRepresentation_simple_apply,
    map_add, map_smul, Glue.geometricForm_simpleRoot_self,
    Glue.geometricForm_simpleRoot_simpleRoot (M := M) F.a F.b, F.three, Nat.cast_ofNat,
    Real.cos_pi_div_three, smul_eq_mul]
  module

theorem reflect_b (F : OrderedNodes χ) (z : ℤ × ℤ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple F.b) (point F z) = point F (reflectWhite z) := by
  simp only [point, plane, reflectWhite, Int.cast_sub, Glue.geometricRepresentation_simple_apply,
    map_add, map_smul, Glue.geometricForm_simpleRoot_self,
    Glue.geometricForm_simpleRoot_simpleRoot (M := M) F.b F.a, M.symmetric F.b F.a,
    F.three, Nat.cast_ofNat, Real.cos_pi_div_three, smul_eq_mul]
  module

def action (k : Fin 6) (z : ℤ × ℤ) : ℤ × ℤ :=
  ![z, reflectBlack z, reflectWhite z, reflectBlack (reflectWhite z), reflectWhite (reflectBlack z), reflectBlack (reflectWhite (reflectBlack z))] k

def sixWords (F : OrderedNodes χ) (k : Fin 6) : W :=
  let s := cs.simple F.a
  let t := cs.simple F.b
  ![1, s, t, s * t, t * s, s * (t * s)] k

theorem word_action (F : OrderedNodes χ) (k : Fin 6) (z : ℤ × ℤ) :
    CoxeterSystem.geometricRepresentation cs (sixWords F k) (point F z) = point F (action k z) := by
  fin_cases k <;> simp [sixWords, action, Glue.geometricRepresentation_one_apply,
    Glue.geometricRepresentation_mul_apply, reflect_a, reflect_b]

theorem all_actions (F : OrderedNodes χ) (w : W) :
    ∃ k : Fin 6, ∀ z : ℤ × ℤ,
      CoxeterSystem.geometricRepresentation cs w (point F z) = point F (action k z) := by
  refine cs.simple_induction_left (p := fun v => ∃ k : Fin 6, ∀ z : ℤ × ℤ,
    CoxeterSystem.geometricRepresentation cs v (point F z) = point F (action k z))
    w ⟨0, fun z => Glue.geometricRepresentation_one_apply _ _⟩ ?_
  rintro w i ⟨k, hk⟩
  rcases F.cover i with rfl | rfl
  · refine ⟨![1,0,3,2,5,4] k, fun z => ?_⟩
    rw [Glue.geometricRepresentation_mul_apply, hk, reflect_a]
    apply congrArg (point F)
    fin_cases k <;> ext <;> simp [action, reflectBlack, reflectWhite]
  · refine ⟨![2,4,0,5,1,3] k, fun z => ?_⟩
    rw [Glue.geometricRepresentation_mul_apply, hk, reflect_b]
    apply congrArg (point F)
    fin_cases k <;> ext <;> simp [action, reflectBlack, reflectWhite] <;> ring

def positives : Finset (ℤ × ℤ) := {(1,0), (1,1), (0,1)}

theorem nonnegative (F : OrderedNodes χ) (z : ℤ × ℤ) :
    IsNonneg (point F z) ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  constructor
  · intro h
    exact ⟨by simpa [point] using h F.a, by simpa [point] using h F.b⟩
  · rintro ⟨h₁,h₂⟩ t
    rcases F.cover t with rfl | rfl <;> simp [point, h₁, h₂]

theorem positive_vectors (F : OrderedNodes χ) (v : B →₀ ℝ) :
    v ∈ positiveRoots cs ↔ ∃ z ∈ positives, point F z = v := by
  constructor
  · rintro ⟨⟨w, t, rfl⟩, hn⟩
    obtain ⟨k, hk⟩ := all_actions F w
    have aux (u : ℤ × ℤ) (hu : point F u = simpleRoot t)
        (h : 0 ≤ (action k u).1 → 0 ≤ (action k u).2 → action k u ∈ positives) :
        ∃ z ∈ positives, point F z = CoxeterSystem.geometricRepresentation cs w (simpleRoot t) := by
      rw [← hu, hk] at hn ⊢
      obtain ⟨h₁,h₂⟩ := (nonnegative F _).1 hn
      exact ⟨_, h h₁ h₂, rfl⟩
    rcases F.cover t with rfl | rfl
    · exact aux (1,0) (point_a _) ((by decide : ∀ l : Fin 6, 0 ≤ (action l (1,0)).1 →
        0 ≤ (action l (1,0)).2 → action l (1,0) ∈ positives) k)
    · exact aux (0,1) (point_b _) ((by decide : ∀ l : Fin 6, 0 ≤ (action l (0,1)).1 →
        0 ≤ (action l (0,1)).2 → action l (0,1) ∈ positives) k)
  · rintro ⟨z, hz, rfl⟩
    simp only [positives, Finset.mem_insert, Finset.mem_singleton] at hz
    refine ⟨?_, (nonnegative F z).2 ?_⟩
    · rcases hz with rfl | rfl | rfl
      · exact ⟨1, F.a, by simp [Glue.geometricRepresentation_one_apply]⟩
      · exact ⟨cs.simple F.a, F.b, by rw [← point_b F, reflect_a]; rfl⟩
      · exact ⟨1, F.b, by simp [Glue.geometricRepresentation_one_apply]⟩
    · rcases hz with rfl | rfl | rfl <;> decide

theorem point_pos (F : OrderedNodes χ) (z : ℤ × ℤ) :
    point F z ∈ positiveRoots cs ↔ z ∈ positives := by
  rw [positive_vectors F]
  simp [(point_inj F).eq_iff]

/-- Root and colour of a label, indexed by its position. -/
def rootCode (i : Fin 5) : ℤ × ℤ :=
  ![(0,-1), (1,0), (1,1), (0,1), (-1,0)] i
def colourCode (i : Fin 5) : ℕ := ![1,1,1,1,1] i

noncomputable def label (F : OrderedNodes χ) (i : Fin 5) : (B →₀ ℝ) × ℕ :=
  (point F (rootCode i), colourCode i)

theorem label_inj (F : OrderedNodes χ) : Function.Injective (label F) := by
  intro i j h
  have h₁ := (point_inj F) (congrArg Prod.fst h)
  have h₂ : colourCode i = colourCode j := congrArg Prod.snd h
  exact (by decide : ∀ i j : Fin 5, rootCode i = rootCode j → colourCode i = colourCode j → i = j) i j h₁ h₂

noncomputable def labEmb (F : OrderedNodes χ) : Fin 5 ↪ (B →₀ ℝ) × ℕ := ⟨label F, label_inj F⟩

theorem neg_a (F : OrderedNodes χ) : point F (-1,0) = -simpleRoot F.a := by simp [point, plane]
theorem neg_b (F : OrderedNodes χ) : point F (0,-1) = -simpleRoot F.b := by simp [point, plane]

theorem labels_eq [Finite W] (F : OrderedNodes χ) :
    labelsM cs 1 = Finset.univ.map (labEmb F) := by
  classical
  ext ⟨x,n⟩
  rw [HXP1T51BAux.Half.label_iff, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h₁,h₂,hp | ⟨⟨t,rfl⟩,rfl⟩⟩
    · obtain ⟨z,hz,rfl⟩ := (positive_vectors F _).1 hp
      simp only [positives, Finset.mem_insert, Finset.mem_singleton] at hz
      have hn : n = 1 := by omega
      subst hn
      rcases hz with rfl | rfl | rfl
      all_goals first | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
    · rcases F.cover t with rfl | rfl
      · exact ⟨4, Prod.ext (neg_a F) rfl⟩
      · exact ⟨0, Prod.ext (neg_b F) rfl⟩
  · rintro ⟨i, hi⟩
    change (point F (rootCode i), colourCode i) = (x,n) at hi
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
    fin_cases i
    all_goals refine ⟨by decide, by decide, ?_⟩
    all_goals first
      | exact Or.inl ((point_pos F _).2 (by decide))
      | exact Or.inr ⟨⟨F.a, neg_a F⟩,rfl⟩
      | exact Or.inr ⟨⟨F.b, neg_b F⟩,rfl⟩

theorem exists_node (F : OrderedNodes χ) (p : B → Prop) :
    (∃ k, p k) ↔ p F.a ∨ p F.b := by
  constructor
  · rintro ⟨k,h⟩
    rcases F.cover k with rfl | rfl <;> tauto
  · exact fun h => h.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

theorem at_black (F : OrderedNodes χ) (p : B → Prop) :
    (∃ k, χ.colour k = true ∧ p k) ↔ p F.a := by
  rw [exists_node F]
  simp [F.black, F.white]

theorem at_white (F : OrderedNodes χ) (p : B → Prop) :
    (∃ k, χ.colour k = false ∧ p k) ↔ p F.b := by
  rw [exists_node F]
  simp [F.black, F.white]

def rootTurn (z : ℤ × ℤ) : ℤ × ℤ :=
  if z = (1,0) then -z else if z = (0,-1) then -z else reflectWhite (reflectBlack z)

theorem turn_point (F : OrderedNodes χ) (z : ℤ × ℤ) :
    RP χ (point F z) = point F (rootTurn z) := by
  classical
  simp only [RP, at_black F, at_white F, ← point_a F, ← neg_b F]
  simp only [(point_inj F).eq_iff, rootTurn, (colour_prods F).1, (colour_prods F).2,
    Glue.geometricRepresentation_mul_apply, reflect_a, reflect_b]
  split_ifs <;> simp only [point_neg]

theorem turn_label (F : OrderedNodes χ) (i : Fin 5) :
    rotP χ 1 (label F i) = label F (i + 3) := by
  have h : ∀ t : Fin 5,
      (if rootCode t ∈ positives ∧ colourCode t < 1 then (rootCode t, colourCode t + 1)
       else (rootTurn (rootCode t), 1)) = (rootCode (t+3), colourCode (t+3)) := by decide
  have eq := congrArg (fun p : (ℤ × ℤ) × ℕ => (point F p.1, p.2)) (h i)
  simp only [rotP, label, point_pos, turn_point]
  by_cases ht : rootCode i ∈ positives ∧ colourCode i < 1
  · simpa only [ht, true_and, ↓reduceIte] using eq
  · simpa only [ht, ↓reduceIte] using eq

def phase : ℕ → Fin 5
  | 0 => 0
  | n+1 => phase n + 3

theorem iter_label (F : OrderedNodes χ) (n : ℕ) (i : Fin 5) :
    (rotP χ 1)^[n] (label F i) = label F (i + phase n) := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, turn_label]
    simp [phase, add_assoc]

abbrev initialTest (i j : Fin 5) :=
  (rootCode i = (-1,0) ∧ colourCode i = 1) ∧ (rootCode j).1 = 0 ∨
  (rootCode i = (0,-1) ∧ colourCode i = 1) ∧ (rootCode j).2 = 0

theorem initial_test (F : OrderedNodes χ) (i j : Fin 5) :
    (∃ k : B, label F i = (-simpleRoot k,1) ∧ (label F j).1 k = 0) ↔ initialTest i j := by
  rw [exists_node F]
  simp only [label, Prod.mk.injEq, ← neg_a F, ← neg_b F, (point_inj F).eq_iff]
  simp [initialTest, point]

abbrev adjacent (i j : Fin 5) := j = i + 1 ∨ j = i + 4

theorem compat_label (F : OrderedNodes χ) (i j : Fin 5) :
    CompatP χ 1 (label F i) (label F j) ↔ adjacent i j := by
  have tab : ∀ u v : Fin 5, (∃ t : Fin 5, initialTest (u+t) (v+t)) ↔ adjacent u v := by decide
  unfold CompatP
  simp only [iter_label, initial_test]
  constructor
  · rintro ⟨n,h⟩
    exact (tab i j).1 ⟨phase n,h⟩
  · intro h
    obtain ⟨t, ht⟩ := (tab i j).2 h
    obtain ⟨n, rfl⟩ := (by decide : ∀ t : Fin 5, ∃ n : Fin 5, phase n.val = t) t
    exact ⟨n.val,ht⟩

theorem slice_codes (F : OrderedNodes χ) (s : ℕ) (z : ℤ × ℤ) :
    InSlice χ s (point F z) ↔
      s = 1 ∧ (1,0) = z ∨ s = 2 ∧ (1,1) = z ∨ s = 3 ∧ (0,1) = z := by
  classical
  have e₁ : CoxeterSystem.geometricRepresentation cs (1 : W) (simpleRoot F.a) = point F (1,0) := by
    simp [Glue.geometricRepresentation_one_apply]
  have e₂ : CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot F.b) = point F (1,1) := by
    rw [(colour_prods F).1, ← point_b F, reflect_a]
    rfl
  have e₃ : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (simpleRoot F.a) = point F (0,1) := by
    rw [(colour_prods F).1, (colour_prods F).2, Glue.geometricRepresentation_mul_apply, ← point_a F,
      reflect_b, reflect_a]
    rfl
  by_cases h : 1 ≤ s ∧ s ≤ 3
  · obtain h₁ | h₂ | h₃ : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    all_goals subst s
    all_goals norm_num only [InSlice, order_three F, Nat.reduceSub, Nat.reduceMod,
      decide_true, decide_false, true_and, and_true, false_and, false_or, or_false,
      at_black F, at_white F, altProd, mul_one, e₁, e₂, e₃, (point_inj F).eq_iff]
  · simp only [InSlice, order_three F]
    constructor <;> intro hs
    · exact (h ⟨hs.1, hs.2.1⟩).elim
    · rcases hs with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega

theorem slice_values (F : OrderedNodes χ) :
    sliceOf χ (point F (1,0)) = 1 ∧ sliceOf χ (point F (1,1)) = 2 ∧ sliceOf χ (point F (0,1)) = 3 := by
  have select (z : ℤ × ℤ) (n : ℕ) (h : ∀ s, InSlice χ s (point F z) ↔ s = n) :
      sliceOf χ (point F z) = n := by
    have eq : {s | InSlice χ s (point F z)} = {n} := Set.ext h
    simp [sliceOf, eq]
  refine ⟨select _ _ (fun s => ?_), select _ _ (fun s => ?_), select _ _ (fun s => ?_)⟩ <;>
    rw [slice_codes] <;> norm_num

theorem position (F : OrderedNodes χ) (i : Fin 5) : pos χ 1 (label F i) = i.val := by
  classical
  simp only [label, pos, at_white F, at_black F, ← neg_a F, ← neg_b F, (point_inj F).eq_iff,
    order_three F]
  fin_cases i <;>
    norm_num [rootCode, colourCode, -point_a, -point_b, (slice_values F).1,
      (slice_values F).2.1, (slice_values F).2.2]

/-- The five edges of the pentagon. -/
def edges : Finset (Finset (Fin 5)) :=
  Finset.univ.image fun i : Fin 5 => {i, i+1}
def octagonFaces : Finset (Finset (Fin 5)) :=
  insert ∅ ((Finset.univ.image fun i : Fin 5 => {i}) ∪ edges)

theorem flag_table :
    (Finset.univ : Finset (Fin 5)).powerset.filter
      (fun f => ∀ i ∈ f, ∀ j ∈ f, i ≠ j → adjacent i j) = octagonFaces := by decide

theorem edge_table : octagonFaces.filter (fun f => f.card = 2) = edges := by decide

noncomputable abbrev faceEmb (F : OrderedNodes χ) := (Finset.mapEmbedding (labEmb F)).toEmbedding

theorem gamma_eq [Finite W] (F : OrderedNodes χ) :
    gammaP χ 1 = octagonFaces.map (faceEmb F) := by
  classical
  have hp : (Finset.univ.map (labEmb F)).powerset =
      (Finset.univ : Finset (Fin 5)).powerset.map (faceEmb F) := by
    rw [Finset.map_eq_image, Finset.powerset_image, Finset.map_eq_image]
    apply Finset.image_congr
    intro f _
    exact (Finset.map_eq_image _ _).symm
  rw [gammaP, labels_eq F, hp, Finset.filter_map, ← flag_table]
  apply congrArg (Finset.map (faceEmb F))
  apply Finset.filter_congr
  intro f _
  change (∀ a ∈ f.map (labEmb F), ∀ b ∈ f.map (labEmb F), a ≠ b → CompatP χ 1 a b) ↔ _
  simp only [Finset.forall_mem_map]
  change (∀ i ∈ f, ∀ j ∈ f, label F i ≠ label F j → CompatP χ 1 (label F i) (label F j)) ↔ _
  simp only [ne_eq, (label_inj F).eq_iff, compat_label]

open Classical in
theorem clusters_eq [Finite W] (F : OrderedNodes χ) (hc : Fintype.card B = 2) :
    ((gammaP χ 1).filter (IsCl χ 1)) = edges.map (faceEmb F) := by
  classical
  rw [gamma_eq F, Finset.filter_map, ← edge_table]
  apply congrArg (Finset.map (faceEmb F))
  apply Finset.filter_congr
  intro f hf
  have hm : faceEmb F f ∈ gammaP χ 1 := (gamma_eq F).symm ▸ Finset.mem_map_of_mem _ hf
  change (faceEmb F f ∈ gammaP χ 1 ∧ (f.map (labEmb F)).card = Fintype.card B) ↔ f.card = 2
  rw [Finset.card_map, hc]
  exact and_iff_right hm

theorem cluster_codes [Finite W] (F : OrderedNodes χ) (hc : Fintype.card B = 2)
    (C : Finset ((B →₀ ℝ) × ℕ)) :
    IsCl χ 1 C ↔ ∃ s ∈ edges, s.map (labEmb F) = C := by
  classical
  have h : IsCl χ 1 C ↔ C ∈ (gammaP χ 1).filter (IsCl χ 1) :=
    ⟨fun v => Finset.mem_filter.mpr ⟨v.1,v⟩, fun v => (Finset.mem_filter.mp v).2⟩
  rw [h, clusters_eq F hc, Finset.mem_map]
  rfl

abbrev lexCode (s t : Finset (Fin 5)) :=
  List.Lex (· < ·) (s.sort (· ≤ ·)) (t.sort (· ≤ ·))

theorem ranks_lex (r : Fin 5 → ℕ) (hr : StrictMono r) (s t : List (Fin 5)) :
    List.Lex (· < ·) (s.map r) (t.map r) ↔ List.Lex (· < ·) s t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => constructor <;> intro h <;> cases h
    | cons b t => exact ⟨fun _ => .nil, fun _ => .nil⟩
  | cons a s ih =>
    cases t with
    | nil => constructor <;> intro h <;> cases h
    | cons b t =>
      change List.Lex (· < ·) (r a :: s.map r) (r b :: t.map r) ↔ _
      by_cases eq : a = b
      · subst b
        simpa only [List.lex_cons_iff] using ih t
      · have heads {α : Type} [LT α] {x y : α} (hne : x ≠ y) (l l' : List α) :
            List.Lex (· < ·) (x :: l) (y :: l') ↔ x < y := by
          constructor
          · intro h
            cases h with
            | rel h => exact h
            | cons h => exact (hne rfl).elim
          · exact List.Lex.rel
        rw [heads (fun e => eq (hr.injective e)), heads eq]
        exact hr.lt_iff_lt

theorem ordered_codes [Finite W] (F : OrderedNodes χ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ 1 ρ) : StrictMono (fun i => ρ (label F i)) := by
  have mem (i : Fin 5) : label F i ∈ labelsM cs 1 := by
    rw [labels_eq F]
    exact Finset.mem_map_of_mem (labEmb F) (Finset.mem_univ i)
  intro i j hij
  apply hρ.2 _ (mem i) _ (mem j)
  rw [position, position]
  exact hij

theorem lex_codes (F : OrderedNodes χ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hr : StrictMono (fun i => ρ (label F i))) (s t : Finset (Fin 5)) :
    lexLt ρ (s.map (labEmb F)) (t.map (labEmb F)) ↔ lexCode s t := by
  classical
  let r : Fin 5 ↪ ℕ := ⟨_, hr.injective⟩
  have sortRank (u : Finset (Fin 5)) :
      ((u.map (labEmb F)).image ρ).sort (· ≤ ·) = (u.sort (· ≤ ·)).map r := by
    have e : (u.map (labEmb F)).image ρ = u.map r := by
      rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image]
      rfl
    rw [e]
    exact (Finset.map_sort r u (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => hr.le_iff_le.symm)).symm
  rw [lexLt, sortRank, sortRank]
  exact ranks_lex _ hr _ _

def restriction (s : Finset (Fin 5)) : Finset (Fin 5) :=
  s.filter fun k => ∃ t ∈ edges, s.erase k ⊆ t ∧ lexCode t s

theorem restriction_eq [Finite W] (F : OrderedNodes χ) (hc : Fintype.card B = 2)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ 1 ρ) (s : Finset (Fin 5)) :
    Dset χ 1 ρ (s.map (labEmb F)) = (restriction s).map (labEmb F) := by
  classical
  rw [Dset, Finset.filter_map]
  apply congrArg (Finset.map (labEmb F))
  apply Finset.filter_congr
  intro k _
  change (∃ C, IsCl χ 1 C ∧ (s.map (labEmb F)).erase (labEmb F k) ⊆ C ∧
    lexLt ρ C (s.map (labEmb F))) ↔ _
  simp only [cluster_codes F hc, ← Finset.map_erase]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hsub,hlex⟩
    exact ⟨t,ht,Finset.map_subset_map.1 hsub,(lex_codes F ρ (ordered_codes F ρ hρ) t s).1 hlex⟩
  · rintro ⟨t,ht,hsub,hlex⟩
    exact ⟨_,⟨t,ht,rfl⟩,Finset.map_subset_map.2 hsub,(lex_codes F ρ (ordered_codes F ρ hρ) t s).2 hlex⟩

open P1T51B

def swapped (F : OrderedNodes χ) : OrderedNodes (swapC χ) :=
  OrderedNodes.mk (OrderedNodes.b F) (OrderedNodes.a F)
    (OrderedNodes.ne F).symm (fun i => (OrderedNodes.cover F i).symm)
    (by simp [swapC, OrderedNodes.white F])
    (by simp [swapC, OrderedNodes.black F])
    ((M.symmetric _ _).trans (OrderedNodes.three F))

theorem swap_point (F : OrderedNodes χ) (x y : ℤ) :
    point (swapped F) (x, y) = point F (y, x) := by
  simp [point, plane, swapped, add_comm]

def halfStepIndex : Fin 5 ↪ Fin 5 :=
  ⟨fun i => i + 4, (by decide : ∀ i j : Fin 5, i + 4 = j + 4 → i = j)⟩

theorem half_step_label (F : OrderedNodes χ) (i : Fin 5) :
    H χ 1 (labEmb F i) = labEmb (swapped F) (halfStepIndex i) := by
  have ha : point F (1, 0) = simpleRoot (OrderedNodes.a F) := by
    simp [point, plane]
  have ordinary (z : ℤ × ℤ) (hz : z ≠ (1, 0)) :
      ¬ ∃ j, χ.colour j = true ∧ point F z = simpleRoot j := by
    rintro ⟨j, hj, he⟩
    rcases OrderedNodes.cover F j with rfl | rfl
    · exact hz (point_inj F (he.trans ha.symm))
    · simp [OrderedNodes.white F] at hj
  have step (z : ℤ × ℤ) (hp : z ∈ positives) (hz : z ≠ (1, 0)) (k : ℕ) :
      H χ 1 (point F z, k) = (point F (reflectBlack z), k) := by
    rw [HXP1T51BAux.Half.H_ord χ 1 ((point_pos F z).2 hp) (ordinary z hz) k]
    change (cs.geometricRepresentation (χ.prod true) (point F z), k) = _
    rw [(colour_prods F).1, reflect_a]
  have target (j : Fin 5) : label (swapped F) j =
      (point F ((rootCode j).2, (rootCode j).1), colourCode j) := by
    change (point (swapped F) ((rootCode j).1, (rootCode j).2), _) = _
    rw [swap_point]
  change H χ 1 (label F i) = label (swapped F) (halfStepIndex i)
  rw [target]
  fin_cases i
  · change H χ 1 (point F (0, -1), 1) = (point F (0, -1), 1)
    simp [neg_b, HXP1T51BAux.Half.H_neg, OrderedNodes.white F]
  · change H χ 1 (point F (1, 0), 1) = (point F (-1, 0), 1)
    simp [ha, neg_a, HXP1T51BAux.Half.H_simple χ 1 _ (OrderedNodes.black F)]
  · exact step (1, 1) (by decide) (by decide) 1
  · exact step (0, 1) (by decide) (by decide) 1
  · change H χ 1 (point F (-1, 0), 1) = (point F (1, 0), 1)
    simp [ha, neg_a, HXP1T51BAux.Half.H_neg, OrderedNodes.black F]

open Classical in
theorem half_step_face (F : OrderedNodes χ) (s : Finset (Fin 5)) :
    (s.map (labEmb F)).image (H χ 1) =
      (s.map halfStepIndex).map (labEmb (swapped F)) := by
  rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr fun i _ => half_step_label F i

variable [Finite W]

/-- the frame of two given nodes -/
def mkF (a b : B) (hab : a ≠ b) (hc : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) (ha : χ.colour a = true) (hb : χ.colour b = false) :
    OrderedNodes χ := ⟨a, b, hab, hc, ha, hb, h3⟩

theorem lb_eq (F : OrderedNodes χ) (i : Fin 5) : P7E26.lb F.a F.b i = label F i := by
  fin_cases i <;> simp [P7E26.lb, label, rootCode, colourCode, neg_a, neg_b, point, plane]

/-- the codes of the five clusters and of the restriction faces -/
def clC : Fin 5 → Finset (Fin 5) := ![{0, 1}, {0, 4}, {1, 2}, {2, 3}, {3, 4}]
def rfC : Fin 5 → Finset (Fin 5) := ![∅, {4}, {2}, {3}, {3, 4}]

theorem cl_eq (F : OrderedNodes χ) (k : Fin 5) : P7E26.cl F.a F.b k = (clC k).map (labEmb F) := by
  classical
  fin_cases k <;> simp [P7E26.cl, clC, lb_eq, labEmb] <;> rfl

theorem rf_eq (F : OrderedNodes χ) (k : Fin 5) : P7E26.rf F.a F.b k = (rfC k).map (labEmb F) := by
  classical
  fin_cases k <;> simp [P7E26.rf, rfC, lb_eq, labEmb] <;> rfl

def clL : Fin 5 → List (Fin 5) := ![[0, 1], [0, 4], [1, 2], [2, 3], [3, 4]]

theorem clC_sort (k : Fin 5) : (clC k).sort (· ≤ ·) = clL k := by
  have h : clC k = (clL k).toFinset := (by decide : ∀ k : Fin 5, clC k = (clL k).toFinset) k
  rw [h]
  exact (List.toFinset_sort (· ≤ ·) ((by decide : ∀ u : Fin 5, (clL u).Nodup) k)).2
    ((by decide : ∀ u : Fin 5, (clL u).Pairwise (· ≤ ·)) k)

theorem lex_iff (k l : Fin 5) : lexCode (clC k) (clC l) ↔ k < l := by
  simp only [lexCode, clC_sort]
  revert k l
  decide

theorem edges_cl : ∀ s : Finset (Fin 5), s ∈ edges ↔ ∃ k, s = clC k := by decide

theorem restr (k : Fin 5) : restriction (clC k) = rfC k := by
  ext x
  have h : (∃ t ∈ edges, (clC k).erase x ⊆ t ∧ lexCode t (clC k)) ↔ ∃ l : Fin 5, (clC k).erase x ⊆ clC l ∧ l < k := by
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      obtain ⟨l, rfl⟩ := (edges_cl t).1 ht
      exact ⟨l, h1, (lex_iff l k).1 h2⟩
    · rintro ⟨l, h1, h2⟩
      exact ⟨clC l, (edges_cl _).2 ⟨l, rfl⟩, h1, (lex_iff l k).2 h2⟩
  rw [restriction, Finset.mem_filter, h]
  clear h
  revert k x
  decide

theorem main : P7E26.UNIT_P7E26 := by
  classical
  intro B W _ M _ _ cs χ a b hab hc h3 ha hb
  let F : OrderedNodes χ := ⟨a, b, hab, hc, ha, hb, h3⟩
  have hlb : ∀ i, P7E26.lb a b i = label F i := lb_eq F
  have hcl : ∀ k, P7E26.cl a b k = (clC k).map (labEmb F) := cl_eq F
  have hrf : ∀ k, P7E26.rf a b k = (rfC k).map (labEmb F) := rf_eq F
  have hB : Fintype.card B = 2 := by
    rw [← Finset.card_univ, show (Finset.univ : Finset B) = {a, b} by ext i; simpa using hc i, Finset.card_pair hab]
  have hlb' : ∀ i, P7E26.lb b a i = label (swapped F) i := lb_eq (swapped F)
  have hcc : ∀ C, IsCl χ 1 C ↔ ∃ k, C = P7E26.cl a b k := by
    intro C
    rw [cluster_codes F hB]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨k, rfl⟩ := (edges_cl s).1 hs
      exact ⟨k, (hcl k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨clC k, (edges_cl _).2 ⟨k, rfl⟩, (hcl k).symm⟩
  have hH : ∀ i, P1T51B.H χ 1 (P7E26.lb a b i) = P7E26.lb b a (i + 4) := by
    intro i
    rw [hlb, hlb']
    exact half_step_label F i
  have hs : P7E26.lb b a 0 = P7E26.lb a b 4 ∧ P7E26.lb b a 1 = P7E26.lb a b 3 ∧ P7E26.lb b a 2 = P7E26.lb a b 2 ∧
      P7E26.lb b a 3 = P7E26.lb a b 1 ∧ P7E26.lb b a 4 = P7E26.lb a b 0 := by
    refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    simp [P7E26.lb, add_comm]
  have hpos : ∀ k, (∀ x ∈ P7E26.cl a b k, x.1 ∈ positiveRoots cs) ↔ k = 2 ∨ k = 3 := by
    intro k
    rw [hcl]
    simp only [Finset.forall_mem_map]
    change (∀ i ∈ clC k, point F (rootCode i) ∈ positiveRoots cs) ↔ _
    simp only [point_pos]
    revert k
    decide
  have himg : ∀ k, (P7E26.cl a b k).image (P1T51B.H χ 1) = ((clC k).map halfStepIndex).map (labEmb (swapped F)) := by
    intro k
    rw [hcl]
    exact half_step_face F _
  have e2 : (clC 2).map halfStepIndex = clC 0 := by decide
  have e3 : (clC 3).map halfStepIndex = clC 2 := by decide
  refine ⟨fun x => ?_, fun i => by rw [hlb]; exact position F i, hcc, fun C => ?_, fun ρ hρ => ⟨fun k l => ?_, fun k => ?_⟩,
    ⟨(hH 1).trans hs.1, (hH 2).trans hs.2.1, (hH 3).trans hs.2.2.1⟩, fun i => by rw [hlb']; exact position (swapped F) i,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, fun C => ?_, fun ρ' hρ' => ?_⟩
  · rw [labels_eq F, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, hlb]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  · rw [cluster_codes F hB]
    have h1 : ∀ i : Fin 5, ({P7E26.lb a b i, P7E26.lb a b (i + 1)} : Finset ((B →₀ ℝ) × ℕ)) = ({i, i + 1} : Finset (Fin 5)).map (labEmb F) := by
      intro i
      rw [Finset.map_insert, Finset.map_singleton, hlb, hlb]
      rfl
    simp only [h1, edges, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rw [hcl, hcl, lex_codes F ρ (ordered_codes F ρ hρ), lex_iff]
  · rw [hcl, hrf, restriction_eq F hB ρ hρ, restr]
  · rw [hcc]
    constructor
    · rintro ⟨⟨k, rfl⟩, h⟩
      rcases (hpos k).1 h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨2, rfl⟩, (hpos 2).2 (Or.inl rfl)⟩
      · exact ⟨⟨3, rfl⟩, (hpos 3).2 (Or.inr rfl)⟩
  · have hD : ∀ k, Dset (swapC χ) 1 ρ' (((clC k).map halfStepIndex).map (labEmb (swapped F))) =
        (restriction ((clC k).map halfStepIndex)).map (labEmb (swapped F)) := fun k => restriction_eq (swapped F) hB ρ' hρ' _
    have hDp : ∀ k i, i ∈ clC k → (label F i ∈ P1BLK.Dpos χ 1 ρ' (P7E26.cl a b k) ↔ halfStepIndex i ∈ restriction ((clC k).map halfStepIndex)) := by
      intro k i hi
      rw [P1BLK.Dpos, Finset.mem_filter, himg, hD, show P1T51B.H χ 1 (label F i) = labEmb (swapped F) (halfStepIndex i) from half_step_label F i,
        Finset.mem_map' (labEmb (swapped F))]
      refine and_iff_right ?_
      rw [hcl]
      exact Finset.mem_map_of_mem (labEmb F) hi
    have hsub : ∀ k x, x ∈ P1BLK.Dpos χ 1 ρ' (P7E26.cl a b k) → ∃ i ∈ clC k, x = label F i := by
      intro k x hx
      have h1 := (Finset.mem_filter.1 hx).1
      rw [hcl, Finset.mem_map] at h1
      obtain ⟨i, hi, h⟩ := h1
      exact ⟨i, hi, h.symm⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [himg, himg, lex_codes (swapped F) ρ' (ordered_codes (swapped F) ρ' hρ'), e2, e3, lex_iff]
      decide
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := hsub 2 x hx
      have h1 := (hDp 2 i hi).1 hx
      rw [e2, restr] at h1
      simp [rfC] at h1
    · ext x
      rw [Finset.mem_singleton, hlb]
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := hsub 3 x hx
        have h1 := (hDp 3 i hi).1 hx
        rw [e3, restr] at h1
        have h2 : i = 3 := (by decide : ∀ i, halfStepIndex i ∈ rfC 2 → i = 3) i h1
        rw [h2]
      · rintro rfl
        refine (hDp 3 3 (by decide)).2 ?_
        rw [e3, restr]
        decide

end HXP7E26

theorem P7E26.unitProof_P7E26 : P7E26.UNIT_P7E26 := HXP7E26.main
