/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4B

open F26

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The inversion set `Inv(w) = {γ ∈ Φ⁺ : w⁻¹ γ < 0}`: the positive roots `γ` such that every coefficient of `σ(w⁻¹) γ`
is `≤ 0`. -/
def invSet (cs : CoxeterSystem M W) (w : W) : Set (B →₀ ℝ) :=
  {γ | γ ∈ positiveRoots cs ∧ IsNonneg (-(CoxeterSystem.geometricRepresentation cs w⁻¹ γ))}

/-- The layer, for the pair `(J, J')` with `J` the colour class `e`: -/
def IsLayer [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) (s : ℕ) : Prop :=
  1 ≤ s ∧ s ≤ χ.order ∧ γ ∈ invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) ∧
    γ ∉ invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) (s - 1))

/-- The slices, for the pair `(J, J')` with `J` the colour class `e`: `InSlice χ e b s` says `b ∈ A_s`, where
`A_0 = {-α_i : i ∈ J'}`, `A_s = {uu_{s-1} α_i : j ∈ J}`. -/
def InSlice [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (s : ℕ) : Prop :=
  (s = 0 ∧ ∃ i, χ.colour i = !e ∧ b = -simpleRoot i) ∨
  (1 ≤ s ∧ s ≤ χ.order ∧ ∃ i, χ.colour i = (if Odd s then e else !e) ∧
    b = CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1)) (simpleRoot i)) ∨
  (s = χ.order + 1 ∧ ∃ j, χ.colour j = e ∧ b = -simpleRoot j)

end Defs

/-- for every finite irreducible Coxeter system, every colouring `χ` and both orders of
the pair (`J` = the class `e`, `J'` the other class): every positive root `γ` in the slice `A_s` has the layer
`h + 1 - s` (`ly(γ) = h + 1 - sl(γ)`); in particular `ly(α_i) = 1` for `i ∈ J'` and `ly(α_j) = h` for `j ∈ J`. -/
def UNIT_W4B : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool),
      -- `ly(γ) = h + 1 - sl(γ)` for every positive root `γ`
      (∀ γ ∈ positiveRoots cs, ∀ s : ℕ, InSlice χ e γ s → IsLayer χ e γ (χ.order + 1 - s)) ∧
      -- in particular `ly(α_i) = 1` for `i ∈ J'`
      (∀ i : B, χ.colour i = !e → IsLayer χ e (simpleRoot i) 1) ∧
      -- and `ly(α_j) = h` for `j ∈ J`
      (∀ j : B, χ.colour j = e → IsLayer χ e (simpleRoot j) χ.order)

end W4B

namespace HXW4BAux

theorem alt_mul_w0 {W : Type} [Group W] (w0 : W) (h : ℕ) :
    ∀ (s : ℕ) (x y : W), x * x = 1 → y * y = 1 → F9.altProd x y h = w0 → F9.altProd y x h = w0 → s ≤ h →
      F9.altProd x y s * w0 = F9.altProd y x (h - s) := by
  intro s
  induction s with
  | zero =>
    intro x y _ _ _ hyx _
    rw [Nat.sub_zero, hyx]
    show 1 * w0 = w0
    rw [one_mul]
  | succ s ih =>
    intro x y hx hy hxy hyx hs
    have h1 : h - s = (h - (s + 1)) + 1 := by omega
    have h2 := ih y x hy hx hyx hxy (by omega)
    show x * F9.altProd y x s * w0 = _
    rw [mul_assoc, h2, h1]
    show x * (x * F9.altProd y x (h - (s + 1))) = _
    rw [← mul_assoc, hx, one_mul]

/-- The last factor of an alternating word: `xx_{n+1} = xx_n · (factor n + 1)`. -/
theorem alt_succ_right {G : Type} [Monoid G] (x y : G) (n : ℕ) :
    F9.altProd x y (n + 1) = F9.altProd x y n * (if Even n then x else y) := by
  induction n generalizing x y with
  | zero =>
    show x * 1 = 1 * (if Even 0 then x else y)
    have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
    rw [if_pos h0, mul_one, one_mul]
  | succ n ih =>
    show x * F9.altProd y x (n + 1) = x * F9.altProd y x n * _
    rw [ih y x, mul_assoc]
    congr 2
    by_cases h : Even n
    · have h' : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      rw [if_pos h, if_neg h']
    · have h' : Even (n + 1) := by rw [Nat.even_add_one]; exact h
      rw [if_neg h, if_pos h']

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rep_mul (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) :
    F26.CoxeterSystem.geometricRepresentation cs (a * b) v =
      F26.CoxeterSystem.geometricRepresentation cs a (F26.CoxeterSystem.geometricRepresentation cs b v) := by
  rw [map_mul]; rfl

theorem rep_one (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    F26.CoxeterSystem.geometricRepresentation cs 1 v = v := by
  rw [map_one]; rfl

theorem rep_inv_self (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) :
    F26.CoxeterSystem.geometricRepresentation cs a⁻¹ (F26.CoxeterSystem.geometricRepresentation cs a v) = v := by
  rw [← rep_mul, inv_mul_cancel, rep_one]

theorem nonneg_simple (cs : CoxeterSystem M W) (i : B) : F26.IsNonneg (F26.simpleRoot i) :=
  ((F26.Glue.mem_positiveRoots_iff cs _).1 (F26.Glue.simpleRoot_mem_positiveRoots cs i)).2

theorem not_nonneg_neg_simple (i : B) : ¬ F26.IsNonneg (-F26.simpleRoot i) := by
  intro h
  have := h i
  simp only [F26.simpleRoot, Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_eq_same] at this
  linarith

/-- for `γ = uu_{s-1} α_i ∈ A_s`, `xx_{h-s+1}⁻¹ γ = -α_ī` and `xx_{h-s}⁻¹ γ = α_ī`. -/
theorem core [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F26.IsIrreducible M) (χ : F26.Bicolouring cs)
    (e : Bool) (s : ℕ) (i : B) (hs1 : 1 ≤ s) (hsh : s ≤ χ.order) (hi : χ.colour i = if Odd s then e else !e) :
    F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order - s + 1))⁻¹
        (F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1))
          (F26.simpleRoot i)) = -F26.simpleRoot (F26.opp cs Set.univ i) ∧
    F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order - s))⁻¹
        (F26.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1))
          (F26.simpleRoot i)) = F26.simpleRoot (F26.opp cs Set.univ i) := by
  have hx : χ.prod e * χ.prod e = 1 := F26.Glue.prod_mul_self cs χ e
  have hy : χ.prod (!e) * χ.prod (!e) = 1 := F26.Glue.prod_mul_self cs χ (!e)
  have hAW := F26.Glue.altProd_order_eq_longest cs hirr χ
  have hUW : F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1) * F26.longest cs Set.univ =
      F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order - (s - 1)) := by
    cases e
    · exact alt_mul_w0 _ _ (s - 1) _ _ hx hy hAW.2 hAW.1 (by omega)
    · exact alt_mul_w0 _ _ (s - 1) _ _ hx hy hAW.1 hAW.2 (by omega)
  have e1 : χ.order - (s - 1) = χ.order - s + 1 := by omega
  rw [e1] at hUW
  have hw0sq : F26.longest cs Set.univ * F26.longest cs Set.univ = 1 := F9.Glue.longest_mul_self cs
  have hw0 : F26.CoxeterSystem.geometricRepresentation cs (F26.longest cs Set.univ) (F26.simpleRoot i) =
      -F26.simpleRoot (F26.opp cs Set.univ i) := F9.longest_simpleRoot cs i
  have huu : F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1) =
      F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order - s + 1) * F26.longest cs Set.univ := by
    rw [← hUW, mul_assoc, hw0sq, mul_one]
  obtain ⟨hCe, hCo, -, -⟩ := F9.lemmaCC cs ((F26.Glue.isIrreducible_iff_F9 M).mp hirr) (F26.Glue.toF9 χ)
  have hf : F26.CoxeterSystem.geometricRepresentation cs (if Even (χ.order - s) then χ.prod (!e) else χ.prod e)
      (F26.simpleRoot (F26.opp cs Set.univ i)) = -F26.simpleRoot (F26.opp cs Set.univ i) := by
    rcases Nat.even_or_odd χ.order with hh | hh <;> rcases Nat.even_or_odd s with hs | hs
    · have hc : χ.colour (F26.opp cs Set.univ i) = χ.colour i := hCe.mp hh i
      have hev : Even (χ.order - s) := by
        rw [Nat.even_iff] at hh hs ⊢; omega
      rw [if_neg (Nat.not_odd_iff_even.mpr hs)] at hi
      rw [if_pos hev]
      exact F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ (hc.trans hi)
    · have hc : χ.colour (F26.opp cs Set.univ i) = χ.colour i := hCe.mp hh i
      have hev : ¬ Even (χ.order - s) := by
        rw [Nat.even_iff] at hh ⊢; rw [Nat.odd_iff] at hs; omega
      rw [if_pos hs] at hi
      rw [if_neg hev]
      exact F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ (hc.trans hi)
    · have hc : χ.colour (F26.opp cs Set.univ i) ≠ χ.colour i := hCo.mp hh i
      have hev : ¬ Even (χ.order - s) := by
        rw [Nat.odd_iff] at hh; rw [Nat.even_iff] at hs ⊢; omega
      rw [if_neg (Nat.not_odd_iff_even.mpr hs)] at hi
      rw [hi] at hc
      rw [if_neg hev]
      have hc' : χ.colour (F26.opp cs Set.univ i) = e := by
        revert hc; generalize χ.colour (F26.opp cs Set.univ i) = a; cases a <;> cases e <;> decide
      exact F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ hc'
    · have hc : χ.colour (F26.opp cs Set.univ i) ≠ χ.colour i := hCo.mp hh i
      have hev : Even (χ.order - s) := by
        rw [Nat.odd_iff] at hh hs; rw [Nat.even_iff]; omega
      rw [if_pos hs] at hi
      rw [hi] at hc
      rw [if_pos hev]
      have hc' : χ.colour (F26.opp cs Set.univ i) = !e := by
        revert hc; generalize χ.colour (F26.opp cs Set.univ i) = a; cases a <;> cases e <;> decide
      exact F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ hc'
  refine ⟨?_, ?_⟩
  · rw [huu, rep_mul, rep_inv_self, hw0]
  · rw [huu, alt_succ_right, rep_mul, rep_mul, rep_inv_self, hw0, map_neg, hf, neg_neg]

end HXW4BAux

theorem W4B.unitProof_W4B : W4B.UNIT_W4B := by
  intro B W _ M _ _ cs hirr χ e
  have hpos : 0 < χ.order := orderOf_pos _
  have main : ∀ γ ∈ F26.positiveRoots cs, ∀ s : ℕ, W4B.InSlice χ e γ s → W4B.IsLayer χ e γ (χ.order + 1 - s) := by
    intro γ hγ s hsl
    rcases hsl with ⟨rfl, i, -, rfl⟩ | ⟨hs1, hsh, i, hi, rfl⟩ | ⟨rfl, j, -, rfl⟩
    · exact absurd hγ.2 (HXW4BAux.not_nonneg_neg_simple i)
    · obtain ⟨h1, h2⟩ := HXW4BAux.core cs hirr χ e s i hs1 hsh hi
      have e1 : χ.order + 1 - s = χ.order - s + 1 := by omega
      have e2 : χ.order + 1 - s - 1 = χ.order - s := by omega
      refine ⟨by omega, by omega, ⟨hγ, ?_⟩, ?_⟩
      · rw [e1, h1, neg_neg]
        exact HXW4BAux.nonneg_simple cs _
      · rintro ⟨-, hn⟩
        rw [e2, h2] at hn
        exact HXW4BAux.not_nonneg_neg_simple _ hn
    · exact absurd hγ.2 (HXW4BAux.not_nonneg_neg_simple j)
  refine ⟨main, ?_, ?_⟩
  · intro i hi
    have hinv : (χ.prod (!e))⁻¹ = χ.prod (!e) := inv_eq_of_mul_eq_one_right (F26.Glue.prod_mul_self cs χ (!e))
    have hx1 : F9.altProd (χ.prod (!e)) (χ.prod e) 1 = χ.prod (!e) := mul_one _
    have hx0 : F9.altProd (χ.prod (!e)) (χ.prod e) (1 - 1) = 1 := rfl
    refine ⟨le_refl 1, hpos, ⟨F26.Glue.simpleRoot_mem_positiveRoots cs i, ?_⟩, ?_⟩
    · rw [hx1, hinv, F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ hi, neg_neg]
      exact HXW4BAux.nonneg_simple cs i
    · rintro ⟨-, hn⟩
      rw [hx0, inv_one, HXW4BAux.rep_one] at hn
      exact HXW4BAux.not_nonneg_neg_simple i hn
  · intro j hj
    have hsl : W4B.InSlice χ e (F26.simpleRoot j) 1 := by
      refine Or.inr (Or.inl ⟨le_refl 1, hpos, j, ?_, ?_⟩)
      · rw [if_pos odd_one]; exact hj
      · exact (HXW4BAux.rep_one cs _).symm
    have := main (F26.simpleRoot j) (F26.Glue.simpleRoot_mem_positiveRoots cs j) 1 hsl
    rwa [show χ.order + 1 - 1 = χ.order by omega] at this
