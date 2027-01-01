/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base030.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F30

namespace Shared

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue

theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem bool_not_ne_iff (x e : Bool) : ((!x) ≠ e ↔ x ≠ !e) := by
  cases x <;> cases e <;> decide

section FlabOnAPos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem neg_simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∈ aPos cs :=
  (mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)

/-- on `Φ_{≥-1}`, `Flab χ F = τ_{F.colour}` (`S = τ_b`, `SR = τ_w`). -/
theorem flab_eq_tauC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) :
    ∀ a ∈ aPos cs, Flab χ F a = tauC χ F.colour a := by
  intro a ha
  cases F with
  | S => exact (tau_eq cs χ).1 a
  | SR => exact (tau_eq cs χ).2.2.1 a ha

theorem flab_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) :
    ∀ a ∈ aPos cs, Flab χ F a ∈ aPos cs := by
  intro a ha
  rw [flab_eq_tauC cs χ F a ha]
  exact (tau_aPos cs χ).1 _ a ha

/-- `F` is an involution on `Φ_{≥-1}`. -/
theorem flab_flab [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) :
    ∀ a ∈ aPos cs, Flab χ F (Flab χ F a) = a := by
  intro a ha
  rw [flab_eq_tauC cs χ F (Flab χ F a) (flab_mem_aPos cs χ F a ha), flab_eq_tauC cs χ F a ha]
  exact (tau_eq cs χ).2.2.2 _ a ha

theorem mem_Aset_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (a : B →₀ ℝ) :
    a ∈ Aset χ (Equiv.refl B) F ↔ ∃ i, χ.colour i = !F.colour ∧ a = -simpleRoot i := by
  constructor
  · rintro ⟨i, h1, -, h3⟩
    exact ⟨i, h1, h3⟩
  · rintro ⟨i, h1, h3⟩
    exact ⟨i, h1, rfl, h3⟩

theorem tauC_of_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B)
    (hi : χ.colour i ≠ e) : tauC χ e (-simpleRoot i) = -simpleRoot i := by
  unfold tauC
  rw [if_pos ⟨i, hi, rfl⟩]

theorem tauC_linear [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ)
    (ha : ∀ i, χ.colour i ≠ e → a ≠ -simpleRoot i) :
    tauC χ e a = CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  unfold tauC
  rw [if_neg]
  rintro ⟨i, hi, rfl⟩
  exact ha i hi rfl

/-- `F` fixes `A_F = -Π_X` pointwise. -/
theorem flab_of_mem_Aset [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (a : B →₀ ℝ) (ha : a ∈ Aset χ (Equiv.refl B) F) : Flab χ F a = a := by
  obtain ⟨i, hi, rfl⟩ := (mem_Aset_iff χ F a).1 ha
  rw [flab_eq_tauC cs χ F _ (neg_simpleRoot_mem_aPos cs i)]
  exact tauC_of_mem χ F.colour i (by rw [hi]; cases F <;> decide)

/-- Off `A_F`, `F` is the linear `σ(c_{F.colour})` on `Φ_{≥-1}`. -/
theorem flab_linear [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (a : B →₀ ℝ) (ha : a ∈ aPos cs) (hA : a ∉ Aset χ (Equiv.refl B) F) :
    Flab χ F a = CoxeterSystem.geometricRepresentation cs (χ.prod F.colour) a := by
  rw [flab_eq_tauC cs χ F a ha]
  apply tauC_linear
  intro i hi hai
  exact hA ((mem_Aset_iff χ F a).2 ⟨i, bool_eq_not_of_ne hi, hai⟩)

end FlabOnAPos

section Periodic

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem Rphi_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Rphi χ a ∈ aPos cs :=
  fun _ ha => (tau_aPos cs χ).2.mapsTo ha

theorem Rphi_iterate_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ k, ∀ a ∈ aPos cs, (Rphi χ)^[k] a ∈ aPos cs := by
  intro k
  induction k with
  | zero => intro a ha; simpa using ha
  | succ k ih =>
    intro a ha
    rw [Function.iterate_succ_apply']
    exact Rphi_mem_aPos cs χ _ (ih a ha)

theorem iterate_mul_period [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {p : ℕ}
    (hper : ∀ a ∈ aPos cs, (Rphi χ)^[p] a = a) : ∀ n, ∀ a ∈ aPos cs, (Rphi χ)^[p * n] a = a := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [Nat.mul_succ, Function.iterate_add_apply, hper a ha, ih a ha]

theorem compat_iterate_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {p : ℕ}
    (hp : 0 < p) (hper : ∀ a ∈ aPos cs, (Rphi χ)^[p] a = a) (k : ℕ) {a b : B →₀ ℝ}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) ↔ Compat χ a b := by
  constructor
  · rintro ⟨m, i, h1, h2⟩
    refine ⟨m + k, i, ?_, ?_⟩
    · rw [Function.iterate_add_apply]; exact h1
    · rw [Function.iterate_add_apply]; exact h2
  · rintro ⟨m, i, h1, h2⟩
    have hk : k ≤ p * k := Nat.le_mul_of_pos_left k hp
    have key : ∀ c ∈ aPos cs, (Rphi χ)^[m + p * k - k] ((Rphi χ)^[k] c) = (Rphi χ)^[m] c := by
      intro c hc
      rw [← Function.iterate_add_apply]
      have e : m + p * k - k + k = m + p * k := by omega
      rw [e, Function.iterate_add_apply, iterate_mul_period cs χ hper k c hc]
    exact ⟨m + p * k - k, i, by rw [key a ha]; exact h1, by rw [key b hb]; exact h2⟩

end Periodic

section Swap

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem swap_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) : χ.swap.colour i = !χ.colour i :=
  rfl

/-- `(χ.swap).prod b = χ.prod (!b)`. -/
theorem swap_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.swap.prod b = χ.prod (!b) := by
  have h : (Finset.univ.filter (fun i => χ.swap.colour i = b)) =
      Finset.univ.filter (fun i => χ.colour i = !b) :=
    Finset.filter_congr (fun i _ => by rw [swap_colour]; cases χ.colour i <;> cases b <;> decide)
  unfold Bicolouring.prod
  exact Finset.noncommProd_congr h (fun _ _ => rfl) _

theorem swap_order [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : χ.swap.order = χ.order := by
  unfold Bicolouring.order
  rw [swap_prod, swap_prod, Bool.not_true, Bool.not_false]
  have hb : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_right (prod_mul_self cs χ true)
  have hw : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_right (prod_mul_self cs χ false)
  rw [← orderOf_inv (χ.prod true * χ.prod false), mul_inv_rev, hb, hw]

/-- `τ_e` of the other colouring is `τ_{!e}` (on all of `V`). -/
theorem swap_tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) :
    tauC χ.swap e a = tauC χ (!e) a := by
  have hc : (∃ i, χ.swap.colour i ≠ e ∧ a = -simpleRoot i) ↔ (∃ i, χ.colour i ≠ !e ∧ a = -simpleRoot i) :=
    exists_congr fun i => and_congr_left fun _ => bool_not_ne_iff (χ.colour i) e
  unfold tauC
  rw [swap_prod]
  by_cases h : ∃ i, χ.colour i ≠ !e ∧ a = -simpleRoot i
  · rw [if_pos (hc.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]

theorem swap_Sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ.swap a = tauC χ false a := by
  rw [(tau_eq cs χ.swap).1 a, swap_tauC, Bool.not_true]

/-- `S` of the other colouring is `SR` of `χ` on `Φ_{≥-1}`. -/
theorem swap_flab_S [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Flab χ.swap Refl.S a = Flab χ Refl.SR a := by
  intro a ha
  show Sphi χ.swap a = Sphi χ (Rphi χ a)
  rw [swap_Sphi cs χ a, (tau_eq cs χ).2.2.1 a ha]

theorem swap_Aset [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : Equiv.Perm B) :
    Aset χ.swap θ Refl.S = Aset χ θ Refl.SR := by
  ext a
  show (∃ i, (!χ.colour i) = !true ∧ θ i = i ∧ a = -simpleRoot i) ↔
    (∃ i, χ.colour i = !false ∧ θ i = i ∧ a = -simpleRoot i)
  exact exists_congr fun i => and_congr_left fun _ => by cases χ.colour i <;> decide

/-- `x' = -c x`: the vectors of the other colouring (`c' = c_w c_b = c⁻¹`). -/
theorem swap_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ.swap v = -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ v) := by
  rw [xv_eq_iff cs χ.swap, swap_prod, swap_prod, Bool.not_true, Bool.not_false]
  have h1 : χ.prod false * χ.prod true * (χ.prod true * χ.prod false) = 1 := by
    rw [mul_assoc, ← mul_assoc (χ.prod true), prod_mul_self cs χ true, one_mul, prod_mul_self cs χ false]
  rw [map_neg, ← geometricRepresentation_mul_apply, h1, geometricRepresentation_one_apply,
    sub_neg_eq_add, neg_add_eq_sub]
  exact xv_sub cs χ v

/-- Words in `τ_b`, `τ_w` of the other colouring are the words with the letters flipped. -/
theorem swap_foldr [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (l : List Bool) (a : B →₀ ℝ) :
    l.foldr (tauC χ.swap) a = (l.map not).foldr (tauC χ) a := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.foldr_cons, List.map_cons, ih, swap_tauC]

/-- The `⟨τ_b, τ_w⟩`-orbits (paths) do not depend on the colouring (hROT transfers to `χ.swap`). -/
theorem swap_tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    tauOrbit χ.swap a = tauOrbit χ a := by
  ext b
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l.map not, (swap_foldr χ l a).symm⟩
  · rintro ⟨l, rfl⟩
    refine ⟨l.map not, ?_⟩
    rw [swap_foldr, List.map_map]
    congr 1
    induction l with
    | nil => rfl
    | cons e l ih => simp only [List.map_cons, Function.comp_apply, Bool.not_not, ih]

/-- `Rphi` of the other colouring undoes `Rphi` on `Φ_{≥-1}` (`τ_w τ_b τ_b τ_w = 1`). -/
theorem swap_Rphi_Rphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Rphi χ.swap (Rphi χ a) = a := by
  intro a ha
  rw [(tau_eq cs χ.swap).2.1, swap_tauC, swap_tauC, Bool.not_true, Bool.not_false, (tau_eq cs χ).2.1]
  have h1 : tauC χ false a ∈ aPos cs := (tau_aPos cs χ).1 false a ha
  rw [(tau_eq cs χ).2.2.2 true _ h1, (tau_eq cs χ).2.2.2 false a ha]

theorem swap_iterate_left_inv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ k, ∀ a ∈ aPos cs, (Rphi χ.swap)^[k] ((Rphi χ)^[k] a) = a := by
  intro k
  induction k with
  | zero => intro a _; rfl
  | succ k ih =>
    intro a ha
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      swap_Rphi_Rphi cs χ _ (Rphi_iterate_mem cs χ k a ha), ih a ha]

/-- The other colouring of the other colouring is the colouring. -/
theorem swap_swap {cs : CoxeterSystem M W} (χ : Bicolouring cs) : χ.swap.swap = χ := by
  obtain ⟨colour, comm⟩ := χ
  show Bicolouring.mk (fun i => !!colour i) _ = Bicolouring.mk colour comm
  congr 1
  funext i
  exact Bool.not_not (colour i)

theorem refl_swap_swap (F : Refl) : F.swap.swap = F := by
  cases F <;> rfl

theorem refl_swap_colour (F : Refl) : F.swap.colour = !F.colour := by
  cases F <;> rfl

/-- `SR` of the other colouring is `S` of `χ` on `Φ_{≥-1}`. -/
theorem swap_flab_SR [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Flab χ.swap Refl.SR a = Flab χ Refl.S a := by
  intro a ha
  show Sphi χ.swap (Rphi χ.swap a) = Sphi χ a
  rw [(tau_eq cs χ.swap).2.2.1 a ha, swap_tauC, Bool.not_false, (tau_eq cs χ).1 a]

theorem swap_Aset_SR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : Equiv.Perm B) :
    Aset χ.swap θ Refl.SR = Aset χ θ Refl.S := by
  ext a
  show (∃ i, (!χ.colour i) = !false ∧ θ i = i ∧ a = -simpleRoot i) ↔
    (∃ i, χ.colour i = !true ∧ θ i = i ∧ a = -simpleRoot i)
  exact exists_congr fun i => and_congr_left fun _ => by cases χ.colour i <;> decide

/-- The B roots of `S` for `χ.swap` are those of `SR` for `χ`, and conversely. -/
theorem swap_isBRoot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : B →₀ ℝ) :
    (IsBRoot χ.swap Refl.S b ↔ IsBRoot χ Refl.SR b) ∧ (IsBRoot χ.swap Refl.SR b ↔ IsBRoot χ Refl.S b) := by
  unfold IsBRoot
  refine ⟨⟨fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩⟩,
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩⟩⟩
  · rw [← swap_flab_S cs χ b h1]; exact h2
  · rw [← swap_Aset χ]; exact h3
  · rw [swap_flab_S cs χ b h1]; exact h2
  · rw [swap_Aset χ]; exact h3
  · rw [← swap_flab_SR cs χ b h1]; exact h2
  · rw [← swap_Aset_SR χ]; exact h3
  · rw [swap_flab_SR cs χ b h1]; exact h2
  · rw [swap_Aset_SR χ]; exact h3

theorem swap_dualF [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) :
    dualF χ.swap F = dualF χ F := by
  unfold dualF
  rw [swap_order cs χ]

theorem swap_zetaExp [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    zetaExp χ.swap = zetaExp χ := by
  unfold zetaExp
  rw [swap_order cs χ]

/-- `Rphi χ` undoes `Rphi χ.swap` on `Φ_{≥-1}`. -/
theorem Rphi_swap_Rphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Rphi χ (Rphi χ.swap a) = a := by
  intro a ha
  have h := swap_Rphi_Rphi cs χ.swap a ha
  rwa [swap_swap] at h

theorem swap_iterate_right_inv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ k, ∀ a ∈ aPos cs, (Rphi χ)^[k] ((Rphi χ.swap)^[k] a) = a := by
  intro k a ha
  have h := swap_iterate_left_inv cs χ.swap k a ha
  rwa [swap_swap] at h

/-- (hRL) transfers to the other colouring (same `h`). -/
theorem swap_hRL [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a) :
    ∀ a ∈ aPos cs, (Rphi χ.swap)^[(χ.swap.order + 2) / 2] a = a := by
  intro a ha
  rw [swap_order]
  have h := swap_iterate_left_inv cs χ ((χ.order + 2) / 2) a ha
  rw [hRL a ha] at h
  exact h

/-- (hROT) transfers to the other colouring. -/
theorem swap_hROT [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hROT : ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) :
    ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ.swap a := by
  intro a ha
  rw [swap_tauOrbit]
  exact hROT a ha

end Swap

section W0Neg

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ(w₀) = -1` forces `ι = id`. -/
theorem opp_eq_self_of_neg [Finite W] (cs : CoxeterSystem M W)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (i : B) :
    opp cs Set.univ i = i := by
  have h := longest_simpleRoot cs i
  rw [hneg] at h
  have h' : simpleRoot i = simpleRoot (opp cs Set.univ i) := neg_injective h
  exact (Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) h').symm

theorem w0_mul_apply [Finite W] (cs : CoxeterSystem M W)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * w) v =
      -CoxeterSystem.geometricRepresentation cs w v := by
  rw [geometricRepresentation_mul_apply, hneg]

/-- `Fix(-w) = Fix(w₀ w)`. -/
theorem w0_mul_fix_iff [Finite W] (cs : CoxeterSystem M W)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (w : W) (y : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * w) y = y ↔
      CoxeterSystem.geometricRepresentation cs w y = -y := by
  rw [w0_mul_apply cs hneg, neg_eq_iff_eq_neg]

/-- `Fix(w) = Fix(-(w₀ w))`. -/
theorem w0_mul_neg_iff [Finite W] (cs : CoxeterSystem M W)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (w : W) (y : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * w) y = -y ↔
      CoxeterSystem.geometricRepresentation cs w y = y := by
  rw [w0_mul_apply cs hneg, neg_inj]

theorem order_even_of_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) :
    Even χ.order :=
  (lemmaCC cs hirr χ).1.2 fun i => by rw [opp_eq_self_of_neg cs hneg i]

end W0Neg

end Shared

end F30
