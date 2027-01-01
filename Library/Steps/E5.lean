/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Lyr
public import Library.Steps.W4e
public import Library.Steps.E3a
public import Library.Steps.E1
public import Library.Steps.W4d
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace E5

open F26

/-- any two different labels in `A_s ∪ A_(s+1)` are
compatible. -/
def UNIT_E5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (s : ℕ), s ≤ χ.order →
      ∀ b b' : B →₀ ℝ, b ≠ b' →
        (W4B.InSlice χ e b s ∨ W4B.InSlice χ e b (s + 1)) →
        (W4B.InSlice χ e b' s ∨ W4B.InSlice χ e b' (s + 1)) →
        F16.Compat (Glue.toF16 χ) b b'

end E5

namespace HXE5Aux

open F26 HXW4DAux

variable {B W : Type} {M : CoxeterMatrix B} [Group W]

theorem bool_ne {c e : Bool} (h : ¬ c = e) : c = !e := by
  cases c <;> cases e <;> simp_all

theorem E_neg_left [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform (Glue.toF16 χ) e (-x) y = -E1.Eform (Glue.toF16 χ) e x y := by
  unfold E1.Eform
  simp only [Finsupp.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_add]

theorem E_neg_right [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform (Glue.toF16 χ) e x (-y) = -E1.Eform (Glue.toF16 χ) e x y := by
  unfold E1.Eform
  simp only [Finsupp.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_add]

/-- `E(α_i, y) = y_i` for `i ∈ J'`. -/
theorem E_srL [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i : B)
    (hi : χ.colour i = !e) (y : B →₀ ℝ) : E1.Eform (Glue.toF16 χ) e (simpleRoot i) y = y i :=
  (E1.unitProof_E1 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.1 i y hi

/-- `E(y, α_j) = y_j` for `j ∈ J`. -/
theorem E_srR [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (j : B)
    (hj : χ.colour j = e) (y : B →₀ ℝ) : E1.Eform (Glue.toF16 χ) e y (simpleRoot j) = y j :=
  (E1.unitProof_E1 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.2.2.1 j y hj

/-- `E(c_J x, c_J y) = E(y, x)`. -/
theorem E_cJ [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (χ.prod e) x)
      (CoxeterSystem.geometricRepresentation cs (χ.prod e) y) = E1.Eform (Glue.toF16 χ) e y x :=
  (E1.unitProof_E1 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.2.2.2.2.2.2.1 x y

/-- `E(c_{J'} x, c_{J'} y) = E(y, x)`. -/
theorem E_cK [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) x)
      (CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) y) = E1.Eform (Glue.toF16 χ) e y x :=
  (E1.unitProof_E1 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.2.2.2.2.2.2.2.1 x y

theorem sr_apply_ne {i l : B} (h : l ≠ i) : (simpleRoot l : B →₀ ℝ) i = 0 := by
  simp [simpleRoot, h]

theorem E_sr_sr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) {i l : B}
    (hc : χ.colour i = χ.colour l) (hne : i ≠ l) :
    E1.Eform (Glue.toF16 χ) e (simpleRoot i) (simpleRoot l) = 0 := by
  by_cases hi : χ.colour i = e
  · rw [E_srR cs χ e l (hc ▸ hi)]
    exact sr_apply_ne hne
  · rw [E_srL cs χ e i (bool_ne hi)]
    exact sr_apply_ne (Ne.symm hne)

theorem E_alt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (n : ℕ) :
    ∀ a b : W, (a = χ.prod e ∨ a = χ.prod (!e)) → (b = χ.prod e ∨ b = χ.prod (!e)) → ∀ x y : B →₀ ℝ,
      E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (F9.altProd a b n) x)
          (CoxeterSystem.geometricRepresentation cs (F9.altProd a b n) y) = E1.Eform (Glue.toF16 χ) e x y ∨
        E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (F9.altProd a b n) x)
          (CoxeterSystem.geometricRepresentation cs (F9.altProd a b n) y) = E1.Eform (Glue.toF16 χ) e y x := by
  induction n with
  | zero =>
    intro a b _ _ x y
    left
    simp [F9.altProd]
  | succ k ih =>
    intro a b ha hb x y
    have hsw : ∀ u v : B →₀ ℝ, E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs a u)
        (CoxeterSystem.geometricRepresentation cs a v) = E1.Eform (Glue.toF16 χ) e v u := by
      rcases ha with rfl | rfl
      · exact E_cJ cs χ e
      · exact E_cK cs χ e
    rw [show F9.altProd a b (k + 1) = a * F9.altProd b a k from rfl, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_mul_apply, hsw]
    rcases ih b a hb ha y x with h | h
    · right; exact h
    · left; exact h

/-- Step 1 of the paper's proof: two different labels of one slice have `E(b, b') = E(b', b) = 0`. -/
theorem one_slice [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (b b' : B →₀ ℝ) (s : ℕ) (hb : W4B.InSlice χ e b s) (hb' : W4B.InSlice χ e b' s) (hne : b ≠ b') :
    E1.Eform (Glue.toF16 χ) e b b' = 0 ∧ E1.Eform (Glue.toF16 χ) e b' b = 0 := by
  have key : ∀ i l : B, χ.colour i = χ.colour l → i ≠ l →
      E1.Eform (Glue.toF16 χ) e (simpleRoot i) (simpleRoot l) = 0 ∧
        E1.Eform (Glue.toF16 χ) e (simpleRoot l) (simpleRoot i) = 0 :=
    fun i l hc hil => ⟨E_sr_sr cs χ e hc hil, E_sr_sr cs χ e hc.symm (Ne.symm hil)⟩
  rcases hb with ⟨hs, i, hi, rfl⟩ | ⟨h1, h2, i, hi, rfl⟩ | ⟨hs, i, hi, rfl⟩ <;>
    rcases hb' with ⟨hs', l, hl, rfl⟩ | ⟨h1', h2', l, hl, rfl⟩ | ⟨hs', l, hl, rfl⟩ <;>
    (try omega)
  · have hil : i ≠ l := fun h => hne (by rw [h])
    simp only [E_neg_left, E_neg_right, neg_neg]
    exact key i l (hi.trans hl.symm) hil
  · have hil : i ≠ l := fun h => hne (by rw [h])
    obtain ⟨k1, k2⟩ := key i l (hi.trans hl.symm) hil
    constructor
    · rcases E_alt cs χ e (s - 1) _ _ (Or.inl rfl) (Or.inr rfl) (simpleRoot i) (simpleRoot l) with h | h <;>
        rw [h] <;> assumption
    · rcases E_alt cs χ e (s - 1) _ _ (Or.inl rfl) (Or.inr rfl) (simpleRoot l) (simpleRoot i) with h | h <;>
        rw [h] <;> assumption
  · have hil : i ≠ l := fun h => hne (by rw [h])
    simp only [E_neg_left, E_neg_right, neg_neg]
    exact key i l (hi.trans hl.symm) hil

/-- The slice of a label is unique. -/
theorem slice_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (b : B →₀ ℝ) (s t : ℕ) (hs : W4B.InSlice χ e b s) (ht : W4B.InSlice χ e b t) : s = t := by
  rcases hs with ⟨hs0, i, hi, rfl⟩ | ⟨h1, h2, i, hi, hbi⟩ | ⟨hs0, i, hi, rfl⟩ <;>
    rcases ht with ⟨ht0, l, hl, hbl⟩ | ⟨h1', h2', l, hl, hbl⟩ | ⟨ht0, l, hl, hbl⟩
  · omega
  · exact (pos_ne_neg cs (mid_pos cs hirr χ e _ t h1' h2' l hl hbl) i rfl).elim
  · exact (neg_colour χ e hi hl hbl).elim
  · exact (pos_ne_neg cs (mid_pos cs hirr χ e b s h1 h2 i hi hbi) l hbl).elim
  · have hp := mid_pos cs hirr χ e b s h1 h2 i hi hbi
    have l1 := (W4B.unitProof_W4B B W M cs hirr χ e).1 b hp s (Or.inr (Or.inl ⟨h1, h2, i, hi, hbi⟩))
    have l2 := (W4B.unitProof_W4B B W M cs hirr χ e).1 b hp t (Or.inr (Or.inl ⟨h1', h2', l, hl, hbl⟩))
    have := ((LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 b hp).unique l1 l2
    omega
  · exact (pos_ne_neg cs (mid_pos cs hirr χ e b s h1 h2 i hi hbi) l hbl).elim
  · exact (neg_colour χ e hl hi hbl.symm).elim
  · exact (pos_ne_neg cs (mid_pos cs hirr χ e _ t h1' h2' l hl hbl) i rfl).elim
  · omega

/-- Every label lies in a slice. -/
theorem slice_exists [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (b : B →₀ ℝ) (hb : b ∈ F16.aPos cs) : ∃ s, W4B.InSlice χ e b s := by
  rw [F16.mem_aPos] at hb
  rcases hb with hp | ⟨i, rfl⟩
  · obtain ⟨l, hl, -⟩ := (LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 b hp
    exact ⟨_, slice_of_layer' cs hirr χ e b hp l hl⟩
  · by_cases hi : χ.colour i = e
    · exact ⟨χ.order + 1, Or.inr (Or.inr ⟨rfl, i, hi, rfl⟩)⟩
    · exact ⟨0, Or.inl ⟨rfl, i, bool_ne hi, rfl⟩⟩

theorem slice_le [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (s : ℕ)
    (hb : W4B.InSlice χ e b s) : s ≤ χ.order + 1 := by
  rcases hb with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> omega

theorem top_form [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (s : ℕ)
    (hb : W4B.InSlice χ e b s) (hs : χ.order + 1 ≤ s) : ∃ j, χ.colour j = e ∧ b = -simpleRoot j := by
  rcases hb with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, hj⟩
  · omega
  · omega
  · exact hj

theorem bot_form [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (s : ℕ)
    (hb : W4B.InSlice χ e b s) (hs : s ≤ 0) : ∃ i, χ.colour i = !e ∧ b = -simpleRoot i := by
  rcases hb with ⟨-, hi⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact hi
  · omega
  · omega

theorem not_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (a : B →₀ ℝ) (s : ℕ) (ha : W4B.InSlice χ e a s) (hs : s ≤ χ.order) :
    ∀ j, χ.colour j = e → a ≠ -simpleRoot j := by
  rintro j hj rfl
  have := slice_unique cs hirr χ e _ s (χ.order + 1) ha (Or.inr (Or.inr ⟨rfl, j, hj, rfl⟩))
  omega

theorem not_bot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (a : B →₀ ℝ) (s : ℕ) (ha : W4B.InSlice χ e a s) (hs : 1 ≤ s) :
    ∀ i, χ.colour i = !e → a ≠ -simpleRoot i := by
  rintro i hi rfl
  have := slice_unique cs hirr χ e _ s 0 ha (Or.inl ⟨rfl, i, hi, rfl⟩)
  omega

/-- `c_e` does not change the coefficient at a node of the other class. -/
theorem prod_coeff [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (v : B →₀ ℝ) (j : B)
    (hj : χ.colour j ≠ c) : CoxeterSystem.geometricRepresentation cs (χ.prod c) v j = v j := by
  rw [Glue.prod_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hij : i ≠ j := by
    rintro rfl
    exact hj (Finset.mem_filter.mp hi).2
  simp [simpleRoot, hij]

/-- The relation of step 2 of the paper: for `sl(b) ≤ sl(b')`, `b ~ b'` means `E(b, b') = 0`. -/
def rel [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a b : B →₀ ℝ) : Prop :=
  ∀ s t : ℕ, W4B.InSlice χ e a s → W4B.InSlice χ e b t →
    (s ≤ t → E1.Eform (Glue.toF16 χ) e a b = 0) ∧ (t ≤ s → E1.Eform (Glue.toF16 χ) e b a = 0)

theorem rel_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (a b : B →₀ ℝ) (s t : ℕ) (ha : W4B.InSlice χ e a s) (hb : W4B.InSlice χ e b t) :
    rel χ e a b ↔ (s ≤ t → E1.Eform (Glue.toF16 χ) e a b = 0) ∧ (t ≤ s → E1.Eform (Glue.toF16 χ) e b a = 0) := by
  constructor
  · intro h
    exact h s t ha hb
  · intro h s' t' ha' hb'
    rw [← slice_unique cs hirr χ e a s s' ha ha', ← slice_unique cs hirr χ e b t t' hb hb']
    exact h

theorem rel_symm [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a b : B →₀ ℝ) :
    rel χ e a b ↔ rel χ e b a := by
  constructor <;> (intro h s t hb ha; exact ⟨(h t s ha hb).2, (h t s ha hb).1⟩)

theorem rel_F_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (a : B →₀ ℝ) (s : ℕ) (hs : W4B.InSlice χ e a s) (hsh : s ≤ χ.order) (j : B) (hj : χ.colour j = e) :
    rel χ e (E3A.Flab (Glue.toF16 χ) e a) (E3A.Flab (Glue.toF16 χ) e (-simpleRoot j)) ↔
      rel χ e a (-simpleRoot j) := by
  have ht : W4B.InSlice χ e (-simpleRoot j) (χ.order + 1) := Or.inr (Or.inr ⟨rfl, j, hj, rfl⟩)
  have hFa := F_fwd cs hirr χ e s hsh a hs
  rw [flab_fix cs χ e j hj, rel_iff cs hirr χ e _ _ _ _ hFa ht, rel_iff cs hirr χ e _ _ _ _ hs ht,
    flab_move cs χ e a (not_top cs hirr χ e a s hs hsh)]
  have hv : ∀ y : B →₀ ℝ, E1.Eform (Glue.toF16 χ) e y (-simpleRoot j) = -(y j) := fun y => by
    rw [E_neg_right, E_srR cs χ e j hj]
  rw [hv, hv, prod_coeff cs χ (!e) a j (by rw [hj]; cases e <;> simp)]
  constructor
  · rintro ⟨h1, -⟩
    exact ⟨fun _ => h1 (by omega), fun h => by omega⟩
  · rintro ⟨h1, -⟩
    exact ⟨fun _ => h1 (by omega), fun h => by omega⟩

theorem rel_F'_bot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (b : B →₀ ℝ) (t : ℕ) (ht : W4B.InSlice χ e b t) (ht1 : 1 ≤ t) (i : B) (hi : χ.colour i = !e) :
    rel χ e (E3A.Flab' (Glue.toF16 χ) e (-simpleRoot i)) (E3A.Flab' (Glue.toF16 χ) e b) ↔
      rel χ e (-simpleRoot i) b := by
  have hs : W4B.InSlice χ e (-simpleRoot i) 0 := Or.inl ⟨rfl, i, hi, rfl⟩
  have htle := slice_le χ e b t ht
  have hFb := F'_fwd cs hirr χ e t ht1 htle b ht
  rw [flab'_fix cs χ e i hi, rel_iff cs hirr χ e _ _ _ _ hs hFb, rel_iff cs hirr χ e _ _ _ _ hs ht,
    flab'_move cs χ e b (not_bot cs hirr χ e b t ht ht1)]
  have hv : ∀ y : B →₀ ℝ, E1.Eform (Glue.toF16 χ) e (-simpleRoot i) y = -(y i) := fun y => by
    rw [E_neg_left, E_srL cs χ e i hi]
  rw [hv, hv, prod_coeff cs χ e b i (by rw [hi]; cases e <;> simp)]
  constructor
  · rintro ⟨h1, -⟩
    exact ⟨fun _ => h1 (by omega), fun h => by omega⟩
  · rintro ⟨h1, -⟩
    exact ⟨fun _ => h1 (by omega), fun h => by omega⟩

/-- Invariance under `F` (step 2 of the paper). -/
theorem rel_F [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (a b : B →₀ ℝ) (ha : a ∈ F16.aPos cs) (hb : b ∈ F16.aPos cs) :
    rel χ e (E3A.Flab (Glue.toF16 χ) e a) (E3A.Flab (Glue.toF16 χ) e b) ↔ rel χ e a b := by
  obtain ⟨s, hs⟩ := slice_exists cs hirr χ e a ha
  obtain ⟨t, ht⟩ := slice_exists cs hirr χ e b hb
  have hs1 := slice_le χ e a s hs
  have ht1 := slice_le χ e b t ht
  by_cases hsh : s ≤ χ.order <;> by_cases hth : t ≤ χ.order
  · rw [rel_iff cs hirr χ e _ _ _ _ (F_fwd cs hirr χ e s hsh a hs) (F_fwd cs hirr χ e t hth b ht),
      rel_iff cs hirr χ e a b s t hs ht,
      flab_move cs χ e a (not_top cs hirr χ e a s hs hsh), flab_move cs χ e b (not_top cs hirr χ e b t ht hth),
      E_cK cs χ e, E_cK cs χ e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (by omega), fun h => h1 (by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (by omega), fun h => h1 (by omega)⟩
  · obtain ⟨j, hj, rfl⟩ := top_form χ e b t ht (by omega)
    exact rel_F_top cs hirr χ e a s hs hsh j hj
  · obtain ⟨j, hj, rfl⟩ := top_form χ e a s hs (by omega)
    exact (rel_symm χ e _ _).trans ((rel_F_top cs hirr χ e b t ht hth j hj).trans (rel_symm χ e _ _))
  · obtain ⟨i, hi, rfl⟩ := top_form χ e a s hs (by omega)
    obtain ⟨j, hj, rfl⟩ := top_form χ e b t ht (by omega)
    rw [flab_fix cs χ e i hi, flab_fix cs χ e j hj]

/-- Invariance under `F'` (step 2 of the paper). -/
theorem rel_F' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (a b : B →₀ ℝ) (ha : a ∈ F16.aPos cs) (hb : b ∈ F16.aPos cs) :
    rel χ e (E3A.Flab' (Glue.toF16 χ) e a) (E3A.Flab' (Glue.toF16 χ) e b) ↔ rel χ e a b := by
  obtain ⟨s, hs⟩ := slice_exists cs hirr χ e a ha
  obtain ⟨t, ht⟩ := slice_exists cs hirr χ e b hb
  have hs1 := slice_le χ e a s hs
  have ht1 := slice_le χ e b t ht
  by_cases hs0 : 1 ≤ s <;> by_cases ht0 : 1 ≤ t
  · rw [rel_iff cs hirr χ e _ _ _ _ (F'_fwd cs hirr χ e s hs0 hs1 a hs) (F'_fwd cs hirr χ e t ht0 ht1 b ht),
      rel_iff cs hirr χ e a b s t hs ht,
      flab'_move cs χ e a (not_bot cs hirr χ e a s hs hs0), flab'_move cs χ e b (not_bot cs hirr χ e b t ht ht0),
      E_cJ cs χ e, E_cJ cs χ e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (by omega), fun h => h1 (by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (by omega), fun h => h1 (by omega)⟩
  · obtain ⟨i, hi, rfl⟩ := bot_form χ e b t ht (by omega)
    exact (rel_symm χ e _ _).trans ((rel_F'_bot cs hirr χ e a s hs hs0 i hi).trans (rel_symm χ e _ _))
  · obtain ⟨i, hi, rfl⟩ := bot_form χ e a s hs (by omega)
    exact rel_F'_bot cs hirr χ e b t ht ht0 i hi
  · obtain ⟨i, hi, rfl⟩ := bot_form χ e a s hs (by omega)
    obtain ⟨j, hj, rfl⟩ := bot_form χ e b t ht (by omega)
    rw [flab'_fix cs χ e i hi, flab'_fix cs χ e j hj]

/-- The value at a negative simple root (step 2 of the paper). -/
theorem rel_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (i : B) (b : B →₀ ℝ) (hb : b ∈ F16.aPos cs) (hne : b ≠ -simpleRoot i) :
    rel χ e (-simpleRoot i) b ↔ b i = 0 := by
  obtain ⟨t, ht⟩ := slice_exists cs hirr χ e b hb
  have ht1 := slice_le χ e b t ht
  by_cases hi : χ.colour i = e
  · have hs : W4B.InSlice χ e (-simpleRoot i) (χ.order + 1) := Or.inr (Or.inr ⟨rfl, i, hi, rfl⟩)
    rw [rel_iff cs hirr χ e _ _ _ _ hs ht]
    have hval : E1.Eform (Glue.toF16 χ) e b (-simpleRoot i) = -(b i) := by
      rw [E_neg_right, E_srR cs χ e i hi]
    constructor
    · rintro ⟨-, h2⟩
      have := h2 ht1
      rw [hval] at this
      exact neg_eq_zero.mp this
    · intro h0
      refine ⟨fun h => ?_, fun _ => by rw [hval, h0, neg_zero]⟩
      have htt : t = χ.order + 1 := by omega
      rw [htt] at ht
      exact (one_slice cs χ e _ _ _ hs ht (Ne.symm hne)).1
  · have hs : W4B.InSlice χ e (-simpleRoot i) 0 := Or.inl ⟨rfl, i, bool_ne hi, rfl⟩
    rw [rel_iff cs hirr χ e _ _ _ _ hs ht]
    have hval : E1.Eform (Glue.toF16 χ) e (-simpleRoot i) b = -(b i) := by
      rw [E_neg_left, E_srL cs χ e i (bool_ne hi)]
    constructor
    · rintro ⟨h1, -⟩
      have := h1 (Nat.zero_le t)
      rw [hval] at this
      exact neg_eq_zero.mp this
    · intro h0
      refine ⟨fun _ => by rw [hval, h0, neg_zero], fun h => ?_⟩
      have htt : t = 0 := by omega
      rw [htt] at ht
      exact (one_slice cs χ e _ _ _ hs ht (Ne.symm hne)).2

/-- The relation of step 2 is a compatibility relation; -/
theorem rel_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (a b : B →₀ ℝ) (ha : a ∈ F16.aPos cs) (hb : b ∈ F16.aPos cs) (hab : a ≠ b) :
    rel χ e a b ↔ F16.Compat (Glue.toF16 χ) a b := by
  have hr : E3A.IsCompatRel (Glue.toF16 χ) e (rel χ e) :=
    ⟨fun a _ b _ _ => rel_symm χ e a b, fun a ha b hb _ => rel_F cs hirr χ e a b ha hb,
      fun a ha b hb _ => rel_F' cs hirr χ e a b ha hb, fun i b hb hne => rel_neg cs hirr χ e i b hb hne⟩
  exact (E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e).2 (rel χ e) hr a ha b hb hab

theorem e5_compat_rel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    E3A.IsCompatRel (Glue.toF16 χ) e (fun a b => F16.Compat (Glue.toF16 χ) a b) :=
  (E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e).1

theorem e5_same_slice [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (b b' : B →₀ ℝ) (s : ℕ) (hb : W4B.InSlice χ e b s) (hb' : W4B.InSlice χ e b' s) (hne : b ≠ b') :
    F16.Compat (Glue.toF16 χ) b b' := by
  obtain ⟨h1, h2⟩ := one_slice cs χ e b b' s hb hb' hne
  rw [← rel_compat cs hirr χ e b b' (label_of_slice cs hirr χ e b s hb) (label_of_slice cs hirr χ e b' s hb') hne,
    rel_iff cs hirr χ e b b' s s hb hb']
  exact ⟨fun _ => h1, fun _ => h2⟩

/-- Labels of different slices are different. -/
theorem e5_slice_ne [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (b b' : B →₀ ℝ) (s t : ℕ) (hb : W4B.InSlice χ e b s) (hb' : W4B.InSlice χ e b' t) (hst : s ≠ t) :
    b ≠ b' := by
  rintro rfl
  exact hst (slice_unique cs hirr χ e b s t hb hb')

/-- `s = 0`: `b = -α_i` with `i ∈ J'`, and `b' ∈ A_1` has `b'_i = 0`. -/
theorem e5_cross_bot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (b b' : B →₀ ℝ) (hb : W4B.InSlice χ e b 0) (hb' : W4B.InSlice χ e b' 1) :
    F16.Compat (Glue.toF16 χ) b b' := by
  obtain ⟨i, hi, rfl⟩ := bot_form χ e b 0 hb le_rfl
  have hne : b' ≠ -simpleRoot i := (e5_slice_ne cs hirr χ e _ b' 0 1 hb hb' (by omega)).symm
  have hlab := label_of_slice cs hirr χ e b' 1 hb'
  refine ((e5_compat_rel cs χ e).2.2.2 i b' hlab hne).2 ?_
  rcases hb' with ⟨h0, -⟩ | ⟨-, -, l, hl, rfl⟩ | ⟨-, j, hj, rfl⟩
  · omega
  · have hl' : χ.colour l = e := by simpa using hl
    have hli : l ≠ i := by
      rintro rfl
      rw [hl'] at hi
      cases e <;> simp at hi
    simp [sr_apply_ne hli]
  · have hji : j ≠ i := by
      rintro rfl
      rw [hj] at hi
      cases e <;> simp at hi
    simp [sr_apply_ne hji]

/-- `s = h`: `F` sends `b ∈ A_h` to `-α_i ∈ A_0` and fixes `b' = -α_j ∈ A_(h+1)`. -/
theorem e5_cross_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (b b' : B →₀ ℝ) (hb : W4B.InSlice χ e b χ.order) (hb' : W4B.InSlice χ e b' (χ.order + 1)) :
    F16.Compat (Glue.toF16 χ) b b' := by
  have hne : b ≠ b' := e5_slice_ne cs hirr χ e b b' _ _ hb hb' (by omega)
  have hl := label_of_slice cs hirr χ e b _ hb
  have hl' := label_of_slice cs hirr χ e b' _ hb'
  apply ((e5_compat_rel cs χ e).2.1 b hl b' hl' hne).1
  show F16.Compat (Glue.toF16 χ) _ _
  have hF := F_fwd cs hirr χ e χ.order le_rfl b hb
  rw [Nat.sub_self] at hF
  obtain ⟨i, hi, hFi⟩ := bot_form χ e _ 0 hF le_rfl
  obtain ⟨j, hj, rfl⟩ := top_form χ e b' _ hb' le_rfl
  rw [hFi, flab_fix cs χ e j hj]
  have hji : j ≠ i := by
    rintro rfl
    rw [hj] at hi
    cases e <;> simp at hi
  have hij : -simpleRoot j ≠ -simpleRoot i := fun h => hji (sr_inj (neg_injective h))
  refine ((e5_compat_rel cs χ e).2.2.2 i _ hl' hij).2 ?_
  simp [sr_apply_ne hji]

theorem e5_cross [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (e : Bool) (s : ℕ) (hs : s ≤ χ.order) :
    ∀ b b' : B →₀ ℝ, W4B.InSlice χ e b s → W4B.InSlice χ e b' (s + 1) → F16.Compat (Glue.toF16 χ) b b' := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro b b' hb hb'
  have hne : b ≠ b' := e5_slice_ne cs hirr χ e b b' _ _ hb hb' (by omega)
  have hl := label_of_slice cs hirr χ e b _ hb
  have hl' := label_of_slice cs hirr χ e b' _ hb'
  rcases Nat.lt_or_ge s 1 with h0 | h1
  · obtain rfl : s = 0 := by omega
    exact e5_cross_bot cs hirr χ e b b' hb hb'
  rcases Nat.lt_or_ge s χ.order with hlt | hge
  swap
  · obtain rfl : s = χ.order := by omega
    exact e5_cross_top cs hirr χ e b b' hb hb'
  have hFb := F'_fwd cs hirr χ e s h1 (by omega) b hb
  have hFb' := F'_fwd cs hirr χ e (s + 1) (by omega) (by omega) b' hb'
  have hne' : E3A.Flab' (Glue.toF16 χ) e b ≠ E3A.Flab' (Glue.toF16 χ) e b' :=
    e5_slice_ne cs hirr χ e _ _ _ _ hFb hFb' (by omega)
  have hlF := label_of_slice cs hirr χ e _ _ hFb
  have hlF' := label_of_slice cs hirr χ e _ _ hFb'
  apply ((e5_compat_rel cs χ e).2.2.1 b hl b' hl' hne).1
  show F16.Compat (Glue.toF16 χ) _ _
  rcases Nat.lt_or_ge s 2 with h2 | h2
  · obtain rfl : s = 1 := by omega
    have e1 : χ.order + 2 - 1 = χ.order + 1 := by omega
    have e2 : χ.order + 2 - (1 + 1) = χ.order := by omega
    rw [e1] at hFb
    rw [e2] at hFb'
    apply ((e5_compat_rel cs χ e).1 _ hlF' _ hlF hne'.symm).1
    exact e5_cross_top cs hirr χ e _ _ hFb' hFb
  · have hGb := F_fwd cs hirr χ e _ (by omega) _ hFb
    have hGb' := F_fwd cs hirr χ e _ (by omega) _ hFb'
    have e1 : χ.order - (χ.order + 2 - s) = s - 2 := by omega
    have e2 : χ.order - (χ.order + 2 - (s + 1)) = s - 2 + 1 := by omega
    rw [e1] at hGb
    rw [e2] at hGb'
    apply ((e5_compat_rel cs χ e).2.1 _ hlF _ hlF' hne').1
    show F16.Compat (Glue.toF16 χ) _ _
    exact ih (s - 2) (by omega) (by omega) _ _ hGb hGb'

end HXE5Aux

open HXE5Aux HXW4DAux F26 in

theorem E5.unitProof_E5 : E5.UNIT_E5 := by
  intro B W _ M _ _ cs hirr χ e s hs b b' hne hb hb'
  rcases hb with hb | hb <;> rcases hb' with hb' | hb'
  · exact e5_same_slice cs hirr χ e b b' s hb hb' hne
  · exact e5_cross cs hirr χ e s hs b b' hb hb'
  · exact ((e5_compat_rel cs χ e).1 b' (label_of_slice cs hirr χ e b' _ hb') b (label_of_slice cs hirr χ e b _ hb)
      hne.symm).1 (e5_cross cs hirr χ e s hs b' b hb' hb)
  · exact e5_same_slice cs hirr χ e b b' (s + 1) hb hb' hne
