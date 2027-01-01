/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Lyr
public import Library.Steps.W4e
public import Library.Steps.E3a
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4D

open F26

/-- `F` maps `A_s` onto `A_(h-s)` for
`0 ≤ s ≤ h` and fixes the elements of `A_(h+1)`; `F'` maps `A_s` onto `A_(h+2-s)` for `1 ≤ s ≤ h + 1` and fixes the
elements of `A_0`. -/
def UNIT_W4D : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool),
      -- `F` maps `A_s` onto `A_(h-s)` for `0 ≤ s ≤ h`
      (∀ s : ℕ, s ≤ χ.order →
        (∀ b : B →₀ ℝ, W4B.InSlice χ e b s → W4B.InSlice χ e (E3A.Flab (Glue.toF16 χ) e b) (χ.order - s)) ∧
        (∀ b' : B →₀ ℝ, W4B.InSlice χ e b' (χ.order - s) →
          ∃ b : B →₀ ℝ, W4B.InSlice χ e b s ∧ E3A.Flab (Glue.toF16 χ) e b = b')) ∧
      -- `F` fixes the elements of `A_(h+1)`
      (∀ b : B →₀ ℝ, W4B.InSlice χ e b (χ.order + 1) → E3A.Flab (Glue.toF16 χ) e b = b) ∧
      -- `F'` maps `A_s` onto `A_(h+2-s)` for `1 ≤ s ≤ h + 1`
      (∀ s : ℕ, 1 ≤ s → s ≤ χ.order + 1 →
        (∀ b : B →₀ ℝ, W4B.InSlice χ e b s → W4B.InSlice χ e (E3A.Flab' (Glue.toF16 χ) e b) (χ.order + 2 - s)) ∧
        (∀ b' : B →₀ ℝ, W4B.InSlice χ e b' (χ.order + 2 - s) →
          ∃ b : B →₀ ℝ, W4B.InSlice χ e b s ∧ E3A.Flab' (Glue.toF16 χ) e b = b')) ∧
      -- `F'` fixes the elements of `A_0`
      (∀ b : B →₀ ℝ, W4B.InSlice χ e b 0 → E3A.Flab' (Glue.toF16 χ) e b = b)

end W4D

namespace HXW4DAux

open F26

variable {B W : Type} {M : CoxeterMatrix B} [Group W]

theorem slice_of_layer [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) (s : ℕ)
    (hs : W4B.IsLayer χ (!e) γ s) : W4B.InSlice χ e γ s := by
  obtain ⟨i, hi, hγi⟩ := HXW4EAux.layer_form cs χ (!e) γ s hs
  obtain ⟨h1, h2, -⟩ := hs
  right; left
  refine ⟨h1, h2, i, ?_, ?_⟩
  · simpa only [Bool.not_not] using hi
  · simpa only [Bool.not_not] using hγi

theorem mid_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ)
    (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ χ.order) (i : B) (hi : χ.colour i = (if Odd s then e else !e))
    (hb : b = CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1)) (simpleRoot i)) :
    b ∈ positiveRoots cs := by
  have hc : χ.colour i = (if Even (s - 1) then !(!e) else !e) := by
    rw [hi, Bool.not_not]
    rcases Nat.even_or_odd (s - 1) with h | h
    · have : Odd s := by
        obtain ⟨k, hk⟩ := h
        exact ⟨k, by omega⟩
      simp [this, h]
    · have : ¬ Odd s := by
        rintro ⟨k, hk⟩
        obtain ⟨k', hk'⟩ := h
        omega
      have h' : ¬ Even (s - 1) := Nat.not_even_iff_odd.mpr h
      simp [this, h']
  have := HXLYRAux.xx_pos cs hirr χ (!e) (s - 1) (by omega) i hc
  rw [hb]
  simpa only [Bool.not_not] using this

/-- `α_i = α_k` forces `i = k`. -/
theorem sr_inj {i k : B} (h : simpleRoot i = simpleRoot k) : i = k := by
  unfold simpleRoot at h
  exact (Finsupp.single_left_injective one_ne_zero) h

/-- A positive root is not a negative simple root. -/
theorem pos_ne_neg (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) (i : B) :
    b ≠ -simpleRoot i := by
  rintro rfl
  exact HXW4BAux.not_nonneg_neg_simple i hb.2

theorem slice_of_layer' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool)
    (γ : B →₀ ℝ) (hγ : γ ∈ positiveRoots cs) (l : ℕ) (hl : W4B.IsLayer χ e γ l) :
    W4B.InSlice χ e γ (χ.order + 1 - l) := by
  obtain ⟨s', hs', -⟩ := (LYR.unitProof_LYR B W M cs hirr χ (!e)).2.2.1 γ hγ
  have hsl := slice_of_layer cs χ e γ s' hs'
  have l2 := (W4B.unitProof_W4B B W M cs hirr χ e).1 γ hγ s' hsl
  have hu := ((LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 γ hγ).unique hl l2
  have hb := hs'.1
  have hb2 := hs'.2.1
  have hl1 := hl.1
  rw [show χ.order + 1 - l = s' by omega]
  exact hsl

/-- A label in a slice is a positive root or a negative simple root. -/
theorem label_of_slice [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool)
    (b : B →₀ ℝ) (s : ℕ) (hb : W4B.InSlice χ e b s) : b ∈ F16.aPos cs := by
  rw [F16.mem_aPos]
  rcases hb with ⟨-, i, -, rfl⟩ | ⟨h1, h2, i, hi, hbi⟩ | ⟨-, j, -, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl (mid_pos cs hirr χ e b s h1 h2 i hi hbi)
  · exact Or.inr ⟨j, rfl⟩

theorem flab_fix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (j : B) (hj : χ.colour j = e) :
    E3A.Flab (Glue.toF16 χ) e (-simpleRoot j) = -simpleRoot j := by
  unfold E3A.Flab
  exact ite_eq_left ⟨j, hj, rfl⟩

theorem flab_move [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ)
    (hb : ∀ j, χ.colour j = e → b ≠ -simpleRoot j) :
    E3A.Flab (Glue.toF16 χ) e b = CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) b := by
  unfold E3A.Flab
  exact ite_eq_right (by rintro ⟨j, hj, hbj⟩; exact hb j hj hbj)

theorem flab'_fix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i : B) (hi : χ.colour i = !e) :
    E3A.Flab' (Glue.toF16 χ) e (-simpleRoot i) = -simpleRoot i := by
  unfold E3A.Flab'
  exact ite_eq_left ⟨i, hi, rfl⟩

theorem flab'_move [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ)
    (hb : ∀ i, χ.colour i = !e → b ≠ -simpleRoot i) :
    E3A.Flab' (Glue.toF16 χ) e b = CoxeterSystem.geometricRepresentation cs (χ.prod e) b := by
  unfold E3A.Flab'
  exact ite_eq_right (by rintro ⟨i, hi, hbi⟩; exact hb i hi hbi)

theorem flab_invol [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (hb : b ∈ F16.aPos cs) :
    E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = b := by
  rw [HXE3AAux.flab_eq, HXE3AAux.flab_eq]
  exact (F49.BaseApi.tau_eq16 cs (Glue.toF16 χ)).2.2.2 (!e) b hb

theorem flab'_invol [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (hb : b ∈ F16.aPos cs) :
    E3A.Flab' (Glue.toF16 χ) e (E3A.Flab' (Glue.toF16 χ) e b) = b := by
  rw [HXE3AAux.flab'_eq, HXE3AAux.flab'_eq]
  exact (F49.BaseApi.tau_eq16 cs (Glue.toF16 χ)).2.2.2 e b hb

/-- The colours of `i` and `j` differ when `-α_i = -α_j` is excluded by colour. -/
theorem neg_colour [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) {i j : B} (hi : χ.colour i = !e) (hj : χ.colour j = e)
    (h : -simpleRoot i = -simpleRoot j) : False := by
  have := sr_inj (neg_injective h)
  subst this
  rw [hi] at hj
  cases e <;> simp at hj

/-- `F` on a slice `A_s`, `0 ≤ s ≤ h`. -/
theorem F_fwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool) (s : ℕ)
    (hs : s ≤ χ.order) (b : B →₀ ℝ) (hb : W4B.InSlice χ e b s) :
    W4B.InSlice χ e (E3A.Flab (Glue.toF16 χ) e b) (χ.order - s) := by
  rcases hb with ⟨rfl, i, hi, rfl⟩ | ⟨h1, h2, i, hi, hbi⟩ | ⟨h3, -⟩
  · rw [flab_move cs χ e _ (fun j hj hij => neg_colour χ e hi hj hij), map_neg,
      Glue.prod_apply_simpleRoot_of_colour_eq cs χ hi, neg_neg]
    have hl := (W4B.unitProof_W4B B W M cs hirr χ e).2.1 i hi
    have := slice_of_layer' cs hirr χ e _ (Glue.simpleRoot_mem_positiveRoots cs i) 1 hl
    rw [Nat.sub_zero]
    rwa [Nat.add_sub_cancel] at this
  · have hbpos := mid_pos cs hirr χ e b s h1 h2 i hi hbi
    have hl := (W4B.unitProof_W4B B W M cs hirr χ e).1 b hbpos s (Or.inr (Or.inl ⟨h1, h2, i, hi, hbi⟩))
    rw [flab_move cs χ e b (fun j _ => pos_ne_neg cs hbpos j)]
    by_cases hJ' : ∃ k, χ.colour k = !e ∧ b = simpleRoot k
    · obtain ⟨k, hk, rfl⟩ := hJ'
      rw [Glue.prod_apply_simpleRoot_of_colour_eq cs χ hk]
      have hl1 := (W4B.unitProof_W4B B W M cs hirr χ e).2.1 k hk
      have hu := ((LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 _ hbpos).unique hl hl1
      rw [show χ.order - s = 0 by omega]
      exact Or.inl ⟨rfl, k, hk, rfl⟩
    · obtain ⟨hpos, hlay⟩ := (W4E.unitProof_W4E B W M cs hirr χ e).2.2.2 b hbpos
        (fun k hk hbk => hJ' ⟨k, hk, hbk⟩)
      have := slice_of_layer' cs hirr χ e _ hpos _ (hlay _ hl)
      rwa [show χ.order + 1 - (χ.order + 2 - (χ.order + 1 - s)) = χ.order - s by omega] at this
  · omega

/-- `F'` on a slice `A_s`, `1 ≤ s ≤ h + 1`. -/
theorem F'_fwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool) (s : ℕ)
    (hs1 : 1 ≤ s) (hs : s ≤ χ.order + 1) (b : B →₀ ℝ) (hb : W4B.InSlice χ e b s) :
    W4B.InSlice χ e (E3A.Flab' (Glue.toF16 χ) e b) (χ.order + 2 - s) := by
  rcases hb with ⟨h0, -⟩ | ⟨h1, h2, i, hi, hbi⟩ | ⟨rfl, j, hj, rfl⟩
  · omega
  · have hbpos := mid_pos cs hirr χ e b s h1 h2 i hi hbi
    have hl := (W4B.unitProof_W4B B W M cs hirr χ e).1 b hbpos s (Or.inr (Or.inl ⟨h1, h2, i, hi, hbi⟩))
    rw [flab'_move cs χ e b (fun k _ => pos_ne_neg cs hbpos k)]
    by_cases hJ : ∃ k, χ.colour k = e ∧ b = simpleRoot k
    · obtain ⟨k, hk, rfl⟩ := hJ
      rw [Glue.prod_apply_simpleRoot_of_colour_eq cs χ hk]
      have hlh := (W4B.unitProof_W4B B W M cs hirr χ e).2.2 k hk
      have hu := ((LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 _ hbpos).unique hl hlh
      rw [show χ.order + 2 - s = χ.order + 1 by omega]
      exact Or.inr (Or.inr ⟨rfl, k, hk, rfl⟩)
    · obtain ⟨hpos, hlay⟩ := (W4E.unitProof_W4E B W M cs hirr χ e).2.2.1 b hbpos
        (fun k hk hbk => hJ ⟨k, hk, hbk⟩)
      have := slice_of_layer' cs hirr χ e _ hpos _ (hlay _ hl)
      rwa [show χ.order + 1 - (χ.order - (χ.order + 1 - s)) = χ.order + 2 - s by omega] at this
  · rw [flab'_move cs χ e _ (fun i hi hji => neg_colour χ e hi hj hji.symm), map_neg,
      Glue.prod_apply_simpleRoot_of_colour_eq cs χ hj, neg_neg]
    have hl := (W4B.unitProof_W4B B W M cs hirr χ e).2.2 j hj
    have := slice_of_layer' cs hirr χ e _ (Glue.simpleRoot_mem_positiveRoots cs j) _ hl
    rwa [show χ.order + 1 - χ.order = χ.order + 2 - (χ.order + 1) by omega] at this

end HXW4DAux

open HXW4DAux F26 in

theorem W4D.unitProof_W4D : W4D.UNIT_W4D := by
  intro B W _ M _ _ cs hirr χ e
  refine ⟨fun s hs => ⟨F_fwd cs hirr χ e s hs, fun b' hb' => ?_⟩, ?_, fun s hs1 hs => ⟨F'_fwd cs hirr χ e s hs1 hs,
    fun b' hb' => ?_⟩, ?_⟩
  · refine ⟨E3A.Flab (Glue.toF16 χ) e b', ?_, flab_invol cs χ e b' (label_of_slice cs hirr χ e b' _ hb')⟩
    have := F_fwd cs hirr χ e (χ.order - s) (by omega) b' hb'
    rwa [show χ.order - (χ.order - s) = s by omega] at this
  · intro b hb
    rcases hb with ⟨h0, -⟩ | ⟨-, h2, -⟩ | ⟨-, j, hj, rfl⟩
    · omega
    · omega
    · exact flab_fix cs χ e j hj
  · refine ⟨E3A.Flab' (Glue.toF16 χ) e b', ?_, flab'_invol cs χ e b' (label_of_slice cs hirr χ e b' _ hb')⟩
    have := F'_fwd cs hirr χ e (χ.order + 2 - s) (by omega) (by omega) b' hb'
    rwa [show χ.order + 2 - (χ.order + 2 - s) = s by omega] at this
  · intro b hb
    rcases hb with ⟨-, i, hi, rfl⟩ | ⟨h1, -⟩ | ⟨h3, -⟩
    · exact flab'_fix cs χ e i hi
    · omega
    · omega
