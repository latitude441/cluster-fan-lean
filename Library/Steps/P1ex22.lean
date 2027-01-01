/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.O2a
public import Library.Steps.P1t51brs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1EX22

open F1 F16 FUSS P1OF

open Classical in
/-- The example A_2, m = 2, of Section 5 of the earlier paper on shellings (cluster count, restriction-set sizes, h-polynomials). -/
def EX22 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), Fintype.card B = 2 → (∀ i j : B, i ≠ j → M i j = 3) →
      ((gammaP χ 2).filter (fun C => IsCl χ 2 C)).card = 12 ∧
      (∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ 2 ρ →
        ((gammaP χ 2).filter (fun C => IsCl χ 2 C ∧ (Dset χ 2 ρ C).card = 0)).card = 1 ∧
        ((gammaP χ 2).filter (fun C => IsCl χ 2 C ∧ (Dset χ 2 ρ C).card = 1)).card = 6 ∧
        ((gammaP χ 2).filter (fun C => IsCl χ 2 C ∧ (Dset χ 2 ρ C).card = 2)).card = 5) ∧
      P1OD3.hX (cpfL cs χ 2) 2 = 1 + Polynomial.C 22 * Polynomial.X + Polynomial.C 49 * Polynomial.X ^ 2 ∧
      P1OD3.hX (P1T51B.cpfPos cs χ 2) 2 = 1 + Polynomial.C 16 * Polynomial.X + Polynomial.C 25 * Polynomial.X ^ 2

/-- the example A_2, m = 2, of the earlier paper on shellings. -/
def UNIT_P1EX22 : Prop := EX22

end P1EX22

namespace HXP1EX22Aux

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open F1 F16 FUSS P1OF

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- Coordinates are ordered black, then white. -/
private structure OrderedNodes (χ : Bicolouring cs) where
  a : B
  b : B
  ne : a ≠ b
  cover : ∀ t, t = a ∨ t = b
  black : χ.colour a = true
  white : χ.colour b = false
  three : M a b = 3

private theorem frame_exists (χ : Bicolouring cs) (hc : Fintype.card B = 2)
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

private theorem colour_prods (F : OrderedNodes χ) :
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

private theorem order_three (F : OrderedNodes χ) : χ.order = 3 := by
  rw [Bicolouring.order, (colour_prods F).1, (colour_prods F).2,
    F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple, F.three]

private noncomputable def plane (F : OrderedNodes χ) (x y : ℝ) : B →₀ ℝ :=
  x • simpleRoot F.a + y • simpleRoot F.b

@[simp] private theorem plane_a (F : OrderedNodes χ) (x y : ℝ) : plane F x y F.a = x := by
  simp [plane, simpleRoot, F.ne, F.ne.symm]
@[simp] private theorem plane_b (F : OrderedNodes χ) (x y : ℝ) : plane F x y F.b = y := by
  simp [plane, simpleRoot, F.ne, F.ne.symm]

private theorem expand (F : OrderedNodes χ) (v : B →₀ ℝ) : plane F (v F.a) (v F.b) = v := by
  ext k
  rcases F.cover k with rfl | rfl <;> simp

private noncomputable def point (F : OrderedNodes χ) (z : ℤ × ℤ) := plane F z.1 z.2

private theorem point_inj (F : OrderedNodes χ) : Function.Injective (point F) := by
  intro u v h
  have ha := congrArg (fun x : B →₀ ℝ => x F.a) h
  have hb := congrArg (fun x : B →₀ ℝ => x F.b) h
  apply Prod.ext
  · simpa [point] using ha
  · simpa [point] using hb

@[simp] private theorem point_a (F : OrderedNodes χ) : point F (1, 0) = simpleRoot F.a := by
  simp [point, plane]
@[simp] private theorem point_b (F : OrderedNodes χ) : point F (0, 1) = simpleRoot F.b := by
  simp [point, plane]
@[simp] private theorem point_neg (F : OrderedNodes χ) (z : ℤ × ℤ) :
    point F (-z) = -point F z := by
  simp [point, plane, neg_add_rev, add_comm]

private def reflectBlack (z : ℤ × ℤ) : ℤ × ℤ := (z.2 - z.1, z.2)
private def reflectWhite (z : ℤ × ℤ) : ℤ × ℤ := (z.1, z.1 - z.2)

private theorem reflect_a (F : OrderedNodes χ) (z : ℤ × ℤ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple F.a) (point F z) = point F (reflectBlack z) := by
  simp only [point, plane, reflectBlack, Int.cast_sub, Glue.geometricRepresentation_simple_apply,
    map_add, map_smul, Glue.geometricForm_simpleRoot_self,
    Glue.geometricForm_simpleRoot_simpleRoot (M := M) F.a F.b, F.three, Nat.cast_ofNat,
    Real.cos_pi_div_three, smul_eq_mul]
  module

private theorem reflect_b (F : OrderedNodes χ) (z : ℤ × ℤ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple F.b) (point F z) = point F (reflectWhite z) := by
  simp only [point, plane, reflectWhite, Int.cast_sub, Glue.geometricRepresentation_simple_apply,
    map_add, map_smul, Glue.geometricForm_simpleRoot_self,
    Glue.geometricForm_simpleRoot_simpleRoot (M := M) F.b F.a, M.symmetric F.b F.a,
    F.three, Nat.cast_ofNat, Real.cos_pi_div_three, smul_eq_mul]
  module

private def action (k : Fin 6) (z : ℤ × ℤ) : ℤ × ℤ :=
  ![z, reflectBlack z, reflectWhite z, reflectBlack (reflectWhite z), reflectWhite (reflectBlack z), reflectBlack (reflectWhite (reflectBlack z))] k

private def sixWords (F : OrderedNodes χ) (k : Fin 6) : W :=
  let s := cs.simple F.a
  let t := cs.simple F.b
  ![1, s, t, s * t, t * s, s * (t * s)] k

private theorem word_action (F : OrderedNodes χ) (k : Fin 6) (z : ℤ × ℤ) :
    CoxeterSystem.geometricRepresentation cs (sixWords F k) (point F z) = point F (action k z) := by
  fin_cases k <;> simp [sixWords, action, Glue.geometricRepresentation_one_apply,
    Glue.geometricRepresentation_mul_apply, reflect_a, reflect_b]

private theorem all_actions (F : OrderedNodes χ) (w : W) :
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

private def positives : Finset (ℤ × ℤ) := {(1,0), (1,1), (0,1)}

private theorem nonnegative (F : OrderedNodes χ) (z : ℤ × ℤ) :
    IsNonneg (point F z) ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  constructor
  · intro h
    exact ⟨by simpa [point] using h F.a, by simpa [point] using h F.b⟩
  · rintro ⟨h₁,h₂⟩ t
    rcases F.cover t with rfl | rfl <;> simp [point, h₁, h₂]

private theorem positive_vectors (F : OrderedNodes χ) (v : B →₀ ℝ) :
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

private theorem point_pos (F : OrderedNodes χ) (z : ℤ × ℤ) :
    point F z ∈ positiveRoots cs ↔ z ∈ positives := by
  rw [positive_vectors F]
  simp [(point_inj F).eq_iff]

/-- Root and colour of a label, indexed by its position. -/
private def rootCode (i : Fin 8) : ℤ × ℤ :=
  ![(0,-1), (1,0), (1,1), (0,1), (1,0), (1,1), (0,1), (-1,0)] i
private def colourCode (i : Fin 8) : ℕ := ![1,1,1,1,2,2,2,1] i

private noncomputable def label (F : OrderedNodes χ) (i : Fin 8) : (B →₀ ℝ) × ℕ :=
  (point F (rootCode i), colourCode i)

private theorem label_inj (F : OrderedNodes χ) : Function.Injective (label F) := by
  intro i j h
  have h₁ := (point_inj F) (congrArg Prod.fst h)
  have h₂ : colourCode i = colourCode j := congrArg Prod.snd h
  exact (by decide : ∀ i j : Fin 8, rootCode i = rootCode j → colourCode i = colourCode j → i = j) i j h₁ h₂

private noncomputable def labEmb (F : OrderedNodes χ) : Fin 8 ↪ (B →₀ ℝ) × ℕ := ⟨label F, label_inj F⟩

private theorem neg_a (F : OrderedNodes χ) : point F (-1,0) = -simpleRoot F.a := by simp [point, plane]
private theorem neg_b (F : OrderedNodes χ) : point F (0,-1) = -simpleRoot F.b := by simp [point, plane]

private theorem labels_eq [Finite W] (F : OrderedNodes χ) :
    labelsM cs 2 = Finset.univ.map (labEmb F) := by
  classical
  ext ⟨x,n⟩
  rw [HXP1T51BAux.Half.label_iff, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h₁,h₂,hp | ⟨⟨t,rfl⟩,rfl⟩⟩
    · obtain ⟨z,hz,rfl⟩ := (positive_vectors F _).1 hp
      simp only [positives, Finset.mem_insert, Finset.mem_singleton] at hz
      have hn : n = 1 ∨ n = 2 := by omega
      rcases hn with rfl | rfl <;> rcases hz with rfl | rfl | rfl
      all_goals first | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩
    · rcases F.cover t with rfl | rfl
      · exact ⟨7, Prod.ext (neg_a F) rfl⟩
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

private theorem exists_node (F : OrderedNodes χ) (p : B → Prop) :
    (∃ k, p k) ↔ p F.a ∨ p F.b := by
  constructor
  · rintro ⟨k,h⟩
    rcases F.cover k with rfl | rfl <;> tauto
  · exact fun h => h.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

private theorem at_black (F : OrderedNodes χ) (p : B → Prop) :
    (∃ k, χ.colour k = true ∧ p k) ↔ p F.a := by
  rw [exists_node F]
  simp [F.black, F.white]

private theorem at_white (F : OrderedNodes χ) (p : B → Prop) :
    (∃ k, χ.colour k = false ∧ p k) ↔ p F.b := by
  rw [exists_node F]
  simp [F.black, F.white]

private def rootTurn (z : ℤ × ℤ) : ℤ × ℤ :=
  if z = (1,0) then -z else if z = (0,-1) then -z else reflectWhite (reflectBlack z)

private theorem turn_point (F : OrderedNodes χ) (z : ℤ × ℤ) :
    RP χ (point F z) = point F (rootTurn z) := by
  classical
  simp only [RP, at_black F, at_white F, ← point_a F, ← neg_b F]
  simp only [(point_inj F).eq_iff, rootTurn, (colour_prods F).1, (colour_prods F).2,
    Glue.geometricRepresentation_mul_apply, reflect_a, reflect_b]
  split_ifs <;> simp only [point_neg]

private theorem turn_label (F : OrderedNodes χ) (i : Fin 8) :
    rotP χ 2 (label F i) = label F (i + 3) := by
  have h : ∀ t : Fin 8,
      (if rootCode t ∈ positives ∧ colourCode t < 2 then (rootCode t, colourCode t + 1)
       else (rootTurn (rootCode t), 1)) = (rootCode (t+3), colourCode (t+3)) := by decide
  have eq := congrArg (fun p : (ℤ × ℤ) × ℕ => (point F p.1, p.2)) (h i)
  simp only [rotP, label, point_pos, turn_point]
  by_cases ht : rootCode i ∈ positives ∧ colourCode i < 2
  · simpa only [ht, true_and, ↓reduceIte] using eq
  · simpa only [ht, ↓reduceIte] using eq

private def phase : ℕ → Fin 8
  | 0 => 0
  | n+1 => phase n + 3

private theorem iter_label (F : OrderedNodes χ) (n : ℕ) (i : Fin 8) :
    (rotP χ 2)^[n] (label F i) = label F (i + phase n) := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, turn_label]
    simp [phase, add_assoc]

private abbrev initialTest (i j : Fin 8) :=
  (rootCode i = (-1,0) ∧ colourCode i = 1) ∧ (rootCode j).1 = 0 ∨
  (rootCode i = (0,-1) ∧ colourCode i = 1) ∧ (rootCode j).2 = 0

private theorem initial_test (F : OrderedNodes χ) (i j : Fin 8) :
    (∃ k : B, label F i = (-simpleRoot k,1) ∧ (label F j).1 k = 0) ↔ initialTest i j := by
  rw [exists_node F]
  simp only [label, Prod.mk.injEq, ← neg_a F, ← neg_b F, (point_inj F).eq_iff]
  simp [initialTest, point]

private abbrev adjacent (i j : Fin 8) := j = i + 1 ∨ j = i + 4 ∨ j = i + 7

private theorem compat_label (F : OrderedNodes χ) (i j : Fin 8) :
    CompatP χ 2 (label F i) (label F j) ↔ adjacent i j := by
  have tab : ∀ u v : Fin 8, (∃ t : Fin 8, initialTest (u+t) (v+t)) ↔ adjacent u v := by decide
  unfold CompatP
  simp only [iter_label, initial_test]
  constructor
  · rintro ⟨n,h⟩
    exact (tab i j).1 ⟨phase n,h⟩
  · intro h
    obtain ⟨t, ht⟩ := (tab i j).2 h
    obtain ⟨n, rfl⟩ := (by decide : ∀ t : Fin 8, ∃ n : Fin 8, phase n.val = t) t
    exact ⟨n.val,ht⟩

private theorem slice_codes (F : OrderedNodes χ) (s : ℕ) (z : ℤ × ℤ) :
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

private theorem slice_values (F : OrderedNodes χ) :
    sliceOf χ (point F (1,0)) = 1 ∧ sliceOf χ (point F (1,1)) = 2 ∧ sliceOf χ (point F (0,1)) = 3 := by
  have select (z : ℤ × ℤ) (n : ℕ) (h : ∀ s, InSlice χ s (point F z) ↔ s = n) :
      sliceOf χ (point F z) = n := by
    have eq : {s | InSlice χ s (point F z)} = {n} := Set.ext h
    simp [sliceOf, eq]
  refine ⟨select _ _ (fun s => ?_), select _ _ (fun s => ?_), select _ _ (fun s => ?_)⟩ <;>
    rw [slice_codes] <;> norm_num

private theorem position (F : OrderedNodes χ) (i : Fin 8) : pos χ 2 (label F i) = i.val := by
  classical
  simp only [label, pos, at_white F, at_black F, ← neg_a F, ← neg_b F, (point_inj F).eq_iff,
    order_three F]
  fin_cases i <;>
    norm_num [rootCode, colourCode, -point_a, -point_b, (slice_values F).1,
      (slice_values F).2.1, (slice_values F).2.2]

/-- The eight rim edges and the four opposite pairs. -/
private def edges : Finset (Finset (Fin 8)) :=
  (Finset.univ.image fun i : Fin 8 => {i, i+1}) ∪ (Finset.univ.image fun i : Fin 8 => {i, i+4})
private def octagonFaces : Finset (Finset (Fin 8)) :=
  insert ∅ ((Finset.univ.image fun i : Fin 8 => {i}) ∪ edges)

private theorem flag_table :
    (Finset.univ : Finset (Fin 8)).powerset.filter
      (fun f => ∀ i ∈ f, ∀ j ∈ f, i ≠ j → adjacent i j) = octagonFaces := by decide

private theorem edge_table : octagonFaces.filter (fun f => f.card = 2) = edges := by decide

private noncomputable abbrev faceEmb (F : OrderedNodes χ) := (Finset.mapEmbedding (labEmb F)).toEmbedding

private theorem gamma_eq [Finite W] (F : OrderedNodes χ) :
    gammaP χ 2 = octagonFaces.map (faceEmb F) := by
  classical
  have hp : (Finset.univ.map (labEmb F)).powerset =
      (Finset.univ : Finset (Fin 8)).powerset.map (faceEmb F) := by
    rw [Finset.map_eq_image, Finset.powerset_image, Finset.map_eq_image]
    apply Finset.image_congr
    intro f _
    exact (Finset.map_eq_image _ _).symm
  rw [gammaP, labels_eq F, hp, Finset.filter_map, ← flag_table]
  apply congrArg (Finset.map (faceEmb F))
  apply Finset.filter_congr
  intro f _
  change (∀ a ∈ f.map (labEmb F), ∀ b ∈ f.map (labEmb F), a ≠ b → CompatP χ 2 a b) ↔ _
  simp only [Finset.forall_mem_map]
  change (∀ i ∈ f, ∀ j ∈ f, label F i ≠ label F j → CompatP χ 2 (label F i) (label F j)) ↔ _
  simp only [ne_eq, (label_inj F).eq_iff, compat_label]

open Classical in
private theorem clusters_eq [Finite W] (F : OrderedNodes χ) (hc : Fintype.card B = 2) :
    ((gammaP χ 2).filter (IsCl χ 2)) = edges.map (faceEmb F) := by
  classical
  rw [gamma_eq F, Finset.filter_map, ← edge_table]
  apply congrArg (Finset.map (faceEmb F))
  apply Finset.filter_congr
  intro f hf
  have hm : faceEmb F f ∈ gammaP χ 2 := (gamma_eq F).symm ▸ Finset.mem_map_of_mem _ hf
  change (faceEmb F f ∈ gammaP χ 2 ∧ (f.map (labEmb F)).card = Fintype.card B) ↔ f.card = 2
  rw [Finset.card_map, hc]
  exact and_iff_right hm

private theorem cluster_codes [Finite W] (F : OrderedNodes χ) (hc : Fintype.card B = 2)
    (C : Finset ((B →₀ ℝ) × ℕ)) :
    IsCl χ 2 C ↔ ∃ s ∈ edges, s.map (labEmb F) = C := by
  classical
  have h : IsCl χ 2 C ↔ C ∈ (gammaP χ 2).filter (IsCl χ 2) :=
    ⟨fun v => Finset.mem_filter.mpr ⟨v.1,v⟩, fun v => (Finset.mem_filter.mp v).2⟩
  rw [h, clusters_eq F hc, Finset.mem_map]
  rfl

private abbrev lexCode (s t : Finset (Fin 8)) :=
  List.Lex (· < ·) (s.sort (· ≤ ·)) (t.sort (· ≤ ·))

private theorem ranks_lex (r : Fin 8 → ℕ) (hr : StrictMono r) (s t : List (Fin 8)) :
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

private theorem ordered_codes [Finite W] (F : OrderedNodes χ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ 2 ρ) : StrictMono (fun i => ρ (label F i)) := by
  have mem (i : Fin 8) : label F i ∈ labelsM cs 2 := by
    rw [labels_eq F]
    exact Finset.mem_map_of_mem (labEmb F) (Finset.mem_univ i)
  intro i j hij
  apply hρ.2 _ (mem i) _ (mem j)
  rw [position, position]
  exact hij

private theorem lex_codes (F : OrderedNodes χ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hr : StrictMono (fun i => ρ (label F i))) (s t : Finset (Fin 8)) :
    lexLt ρ (s.map (labEmb F)) (t.map (labEmb F)) ↔ lexCode s t := by
  classical
  let r : Fin 8 ↪ ℕ := ⟨_, hr.injective⟩
  have sortRank (u : Finset (Fin 8)) :
      ((u.map (labEmb F)).image ρ).sort (· ≤ ·) = (u.sort (· ≤ ·)).map r := by
    have e : (u.map (labEmb F)).image ρ = u.map r := by
      rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image]
      rfl
    rw [e]
    exact (Finset.map_sort r u (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => hr.le_iff_le.symm)).symm
  rw [lexLt, sortRank, sortRank]
  exact ranks_lex _ hr _ _

private def restriction (s : Finset (Fin 8)) : Finset (Fin 8) :=
  s.filter fun k => ∃ t ∈ edges, s.erase k ⊆ t ∧ lexCode t s

private theorem restriction_eq [Finite W] (F : OrderedNodes χ) (hc : Fintype.card B = 2)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ 2 ρ) (s : Finset (Fin 8)) :
    Dset χ 2 ρ (s.map (labEmb F)) = (restriction s).map (labEmb F) := by
  classical
  rw [Dset, Finset.filter_map]
  apply congrArg (Finset.map (labEmb F))
  apply Finset.filter_congr
  intro k _
  change (∃ C, IsCl χ 2 C ∧ (s.map (labEmb F)).erase (labEmb F k) ⊆ C ∧
    lexLt ρ C (s.map (labEmb F))) ↔ _
  simp only [cluster_codes F hc, ← Finset.map_erase]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hsub,hlex⟩
    exact ⟨t,ht,Finset.map_subset_map.1 hsub,(lex_codes F ρ (ordered_codes F ρ hρ) t s).1 hlex⟩
  · rintro ⟨t,ht,hsub,hlex⟩
    exact ⟨_,⟨t,ht,rfl⟩,Finset.map_subset_map.2 hsub,(lex_codes F ρ (ordered_codes F ρ hρ) t s).2 hlex⟩

open Classical in
private theorem restriction_counts [Finite W] (F : OrderedNodes χ) (hc : Fintype.card B = 2)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ 2 ρ) (k : ℕ) :
    ((gammaP χ 2).filter fun C => IsCl χ 2 C ∧ (Dset χ 2 ρ C).card = k).card =
      (edges.filter fun s => (restriction s).card = k).card := by
  classical
  rw [← Finset.filter_filter, clusters_eq F hc, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro s _
  change ((Dset χ 2 ρ (s.map (labEmb F))).card = k) ↔ _
  rw [restriction_eq F hc ρ hρ, Finset.card_map]

private def weightCode (z : ℤ × ℤ) : ℤ × ℤ := (2*z.1-z.2, z.1-2*z.2)

private noncomputable def scaled (F : OrderedNodes χ) (z : ℤ × ℤ) : B →₀ ℝ :=
  (1/3 : ℝ) • point F z

private theorem scaled_inj (F : OrderedNodes χ) : Function.Injective (scaled F) := by
  intro u v h
  have eq := congrArg (fun x : B →₀ ℝ => (3 : ℝ) • x) h
  apply point_inj F
  simpa [scaled, smul_smul] using eq

private theorem lam_coords [Finite W] (F : OrderedNodes χ) (i : Fin 8) :
    lamL χ (label F i) = scaled F (weightCode (rootCode i)) := by
  classical
  let z := rootCode i
  let v := TWU.lamV χ (point F z)
  have pair_a (x y : ℝ) : CoxeterMatrix.geometricForm M (simpleRoot F.a) (plane F x y) = x-y/2 := by
    simp only [plane, map_add, map_smul, Glue.geometricForm_simpleRoot_self,
      Glue.geometricForm_simpleRoot_simpleRoot (M := M) F.a F.b, F.three, Nat.cast_ofNat,
      Real.cos_pi_div_three, smul_eq_mul]
    ring
  have pair_b (x y : ℝ) : CoxeterMatrix.geometricForm M (simpleRoot F.b) (plane F x y) = y-x/2 := by
    simp only [plane, map_add, map_smul, Glue.geometricForm_simpleRoot_self,
      Glue.geometricForm_simpleRoot_simpleRoot (M := M) F.b F.a, M.symmetric F.b F.a,
      F.three, Nat.cast_ofNat, Real.cos_pi_div_three, smul_eq_mul]
    ring
  have ha : 2 * CoxeterMatrix.geometricForm M (simpleRoot F.a) v = (z.1 : ℝ) := by
    dsimp only [v]
    rw [LD1Aux.lam_pair]
    simp [point, TWU.epsCol, F.black]
  have hb : 2 * CoxeterMatrix.geometricForm M (simpleRoot F.b) v = -(z.2 : ℝ) := by
    dsimp only [v]
    rw [LD1Aux.lam_pair]
    simp [point, TWU.epsCol, F.white]
  rw [← expand F v, pair_a] at ha
  rw [← expand F v, pair_b] at hb
  change v = scaled F (weightCode z)
  ext t
  rcases F.cover t with rfl | rfl <;>
    simp [scaled, weightCode, point, Finsupp.smul_apply, smul_eq_mul] <;> linarith

private abbrev Vtx := Fin 8 × (ℤ × ℤ)

private noncomputable def vertexEmb (F : OrderedNodes χ) : Vtx ↪ FussVtx B where
  toFun p := ⟨(label F p.1).1, (label F p.1).2, scaled F p.2⟩
  inj' := by
    intro u v h
    exact Prod.ext ((label_inj F) (congrArg (fun x : FussVtx B => (x.root,x.colour)) h))
      ((scaled_inj F) (congrArg FussVtx.pt h))

private def sheetVertex (k : Fin 6) (i : Fin 8) : Vtx := (i, action k (weightCode (rootCode i)))
private def sheet (s : Finset (Fin 8)) (k : Fin 6) : Finset Vtx := s.image (sheetVertex k)
private def sheets (S : Finset (Finset (Fin 8))) : Finset (Finset Vtx) :=
  (S ×ˢ (Finset.univ : Finset (Fin 6))).image fun p => sheet p.1 p.2

attribute [local instance] FussVtx.linearOrder

private theorem sheet_eq [Finite W] (F : OrderedNodes χ) (s : Finset (Fin 8)) (w : W) (k : Fin 6)
    (hk : ∀ z : ℤ × ℤ, CoxeterSystem.geometricRepresentation cs w (point F z) = point F (action k z)) :
    pf χ (s.map (labEmb F)) w = (sheet s k).map (vertexEmb F) := by
  classical
  simp only [pf, sheet, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro i _
  have he : CoxeterSystem.geometricRepresentation cs w (lamL χ (label F i)) =
      scaled F (action k (weightCode (rootCode i))) := by
    rw [lam_coords, scaled, map_smul, hk]
    rfl
  exact congrArg (fun p => (⟨(label F i).1, (label F i).2, p⟩ : FussVtx B)) he

private theorem sheet_family [Fintype W] (F : OrderedNodes χ) (S : Finset (Finset (Fin 8))) :
    ((S.map (faceEmb F) ×ˢ (Finset.univ : Finset W)).image (fun p => pf χ p.1 p.2)) =
      (sheets S).map (Finset.mapEmbedding (vertexEmb F)).toEmbedding := by
  classical
  ext T
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_map, Finset.mem_univ, and_true,
    sheets, Prod.exists]
  constructor
  · rintro ⟨_,w,⟨s,hs,rfl⟩,rfl⟩
    obtain ⟨k,hk⟩ := all_actions F w
    exact ⟨_,⟨s,k,hs,rfl⟩,(sheet_eq F s w k hk).symm⟩
  · rintro ⟨_,⟨s,k,hs,rfl⟩,rfl⟩
    exact ⟨_,sixWords F k,⟨s,hs,rfl⟩,sheet_eq F s _ _ (word_action F k)⟩

private def positiveFaces := octagonFaces.filter fun s => ∀ i ∈ s, rootCode i ∈ positives

open Classical in
private theorem positive_base [Finite W] (F : OrderedNodes χ) :
    ((gammaP χ 2).filter fun f => ∀ a ∈ f, a.1 ∈ positiveRoots cs) =
      positiveFaces.map (faceEmb F) := by
  classical
  rw [gamma_eq F, Finset.filter_map]
  apply congrArg (Finset.map (faceEmb F))
  apply Finset.filter_congr
  intro s _
  change (∀ a ∈ s.map (labEmb F), a.1 ∈ positiveRoots cs) ↔ _
  simp only [Finset.forall_mem_map]
  change (∀ i ∈ s, point F (rootCode i) ∈ positiveRoots cs) ↔ _
  simp only [point_pos]

private theorem cpf_eq [Finite W] (F : OrderedNodes χ) :
    cpfL cs χ 2 = (sheets octagonFaces).map (Finset.mapEmbedding (vertexEmb F)).toEmbedding ∧
    P1T51B.cpfPos cs χ 2 = (sheets positiveFaces).map (Finset.mapEmbedding (vertexEmb F)).toEmbedding := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  constructor
  · rw [cpfL, gamma_eq F]
    exact sheet_family F octagonFaces
  · rw [P1T51B.cpfPos, positive_base F]
    exact sheet_family F positiveFaces

private def countAt {V : Type} (K : Finset (Finset V)) (n : ℕ) : ℕ :=
  (K.filter fun s => s.card = n).card

private theorem hX_embed {V U : Type} (K : Finset (Finset V)) (e : V ↪ U) :
    P1OD3.hX (K.map (Finset.mapEmbedding e).toEmbedding) 2 = P1OD3.hX K 2 := by
  simp only [P1OD3.hX, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s _
  change Polynomial.X ^ (s.map e).card * (1 - Polynomial.X) ^ (2 - (s.map e).card) = _
  rw [Finset.card_map]

private theorem hX_counts {V : Type} (K : Finset (Finset V)) (dim : ∀ s ∈ K, s.card ≤ 2) :
    P1OD3.hX K 2 = (countAt K 0 : Polynomial ℤ) * (1-Polynomial.X)^2 +
      (countAt K 1 : Polynomial ℤ) * (Polynomial.X*(1-Polynomial.X)) +
      (countAt K 2 : Polynomial ℤ) * Polynomial.X^2 := by
  classical
  let q : Polynomial ℤ := Polynomial.X
  have term (n : ℕ) (p : Polynomial ℤ) :
      (∑ s ∈ K, if s.card = n then p else 0) = (countAt K n : Polynomial ℤ) * p := by
    rw [← Finset.sum_filter]
    simp [countAt, nsmul_eq_mul]
  have h : P1OD3.hX K 2 = ∑ s ∈ K,
        ((if s.card = 0 then (1-q)^2 else 0) +
         (if s.card = 1 then q*(1-q) else 0) +
         (if s.card = 2 then q^2 else 0)) := by
    apply Finset.sum_congr rfl
    intro s hs
    have hh := dim s hs
    obtain h | h | h : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    all_goals simp [h,q]
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, term, term, term]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem counts_full :
    (∀ s ∈ sheets octagonFaces, s.card ≤ 2) ∧ countAt (sheets octagonFaces) 0 = 1 ∧
      countAt (sheets octagonFaces) 1 = 24 ∧ countAt (sheets octagonFaces) 2 = 72 := by decide

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem counts_positive :
    (∀ s ∈ sheets positiveFaces, s.card ≤ 2) ∧ countAt (sheets positiveFaces) 0 = 1 ∧
      countAt (sheets positiveFaces) 1 = 18 ∧ countAt (sheets positiveFaces) 2 = 42 := by decide

private theorem polynomials [Finite W] (F : OrderedNodes χ) :
    P1OD3.hX (cpfL cs χ 2) 2 = 1 + Polynomial.C 22 * Polynomial.X + Polynomial.C 49 * Polynomial.X ^ 2 ∧
    P1OD3.hX (P1T51B.cpfPos cs χ 2) 2 = 1 + Polynomial.C 16 * Polynomial.X + Polynomial.C 25 * Polynomial.X ^ 2 := by
  obtain ⟨hd,h₀,h₁,h₂⟩ := counts_full
  obtain ⟨pd,p₀,p₁,p₂⟩ := counts_positive
  constructor
  · rw [(cpf_eq F).1, hX_embed, hX_counts _ hd, h₀, h₁, h₂]
    norm_num [Polynomial.C_ofNat]
    ring
  · rw [(cpf_eq F).2, hX_embed, hX_counts _ pd, p₀, p₁, p₂]
    norm_num [Polynomial.C_ofNat]
    ring

/-- The two positions of each edge in increasing order, listed in LEX. -/
private def edgeList (i : Fin 12) : List (Fin 8) :=
  ![[0,1], [0,4], [0,7], [1,2], [1,5], [2,3], [2,6], [3,4], [3,7], [4,5], [5,6], [6,7]] i

private def edgeAt (i : Fin 12) := (edgeList i).toFinset

private def edgeEmb : Fin 12 ↪ Finset (Fin 8) :=
  ⟨edgeAt, (by decide : ∀ i j, edgeAt i = edgeAt j → i = j)⟩

private theorem edges_listed : edges = Finset.univ.map edgeEmb := by decide

private theorem order_edges (i j : Fin 12) : lexCode (edgeAt i) (edgeAt j) ↔ i < j := by
  have sorted (k : Fin 12) : (edgeAt k).sort (· ≤ ·) = edgeList k :=
    (List.toFinset_sort (· ≤ ·) ((by decide : ∀ u : Fin 12, (edgeList u).Nodup) k)).2
      ((by decide : ∀ u : Fin 12, (edgeList u).Pairwise (· ≤ ·)) k)
  simp only [lexCode, sorted]
  exact (by decide : ∀ u v : Fin 12, List.Lex (· < ·) (edgeList u) (edgeList v) ↔ u < v) i j

private def earlier (i : Fin 12) : Finset (Fin 8) :=
  (edgeAt i).filter fun k => ∃ j : Fin 12, j < i ∧ ∀ v : Fin 8, v ≠ k → v ∈ edgeAt i → v ∈ edgeAt j

private theorem earlier_eq (i : Fin 12) : restriction (edgeAt i) = earlier i := by
  apply Finset.filter_congr
  intro k _
  constructor
  · rintro ⟨s,hs,hsub,hlex⟩
    rw [edges_listed] at hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.1 hs
    exact ⟨j,(order_edges j i).1 hlex, fun v hv hi => hsub (Finset.mem_erase.2 ⟨hv,hi⟩)⟩
  · rintro ⟨j,hj,hsub⟩
    refine ⟨edgeAt j, ?_, ?_, (order_edges j i).2 hj⟩
    · rw [edges_listed]
      exact Finset.mem_map_of_mem edgeEmb (Finset.mem_univ j)
    · intro v hv
      obtain ⟨hne,hi⟩ := Finset.mem_erase.1 hv
      exact hsub v hne hi

private theorem number_earlier (k : ℕ) :
    (edges.filter fun s => (restriction s).card = k).card =
      (Finset.univ.filter fun i : Fin 12 => (earlier i).card = k).card := by
  rw [edges_listed, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  change (restriction (edgeAt i)).card = k ↔ _
  rw [earlier_eq]

private theorem counts_restriction :
    (edges.filter fun s => (restriction s).card = 0).card = 1 ∧
    (edges.filter fun s => (restriction s).card = 1).card = 6 ∧
    (edges.filter fun s => (restriction s).card = 2).card = 5 := by
  simp only [number_earlier]
  decide

end HXP1EX22Aux

theorem P1EX22.unitProof_P1EX22 : P1EX22.UNIT_P1EX22 := by
  classical
  intro B W _ _ M _ _ cs χ hc hm
  obtain ⟨F⟩ := HXP1EX22Aux.frame_exists χ hc hm
  refine ⟨?_, ?_, HXP1EX22Aux.polynomials F⟩
  · rw [HXP1EX22Aux.clusters_eq F hc, Finset.card_map]
    decide
  · intro ρ hρ
    simp only [HXP1EX22Aux.restriction_counts F hc ρ hρ]
    exact HXP1EX22Aux.counts_restriction
