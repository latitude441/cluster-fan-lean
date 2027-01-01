/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4A

/-- then `uu_s w₀ = xx_{h-s}` for
`0 ≤ s ≤ h`; the opposition keeps both classes if `h` is even and exchanges them if `h` is odd. -/
def UNIT_W4A : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    F26.IsIrreducible M → ∀ (χ : F26.Bicolouring cs) (e : Bool),
      -- `h` is the order of `c = c_{J'} c_J`, and `h = 2` in rank one
      χ.order = orderOf (χ.prod (!e) * χ.prod e) ∧
      (Fintype.card B = 1 → χ.order = 2) ∧
      -- the opposition: `w₀ s_i w₀ = s_ī`
      (∀ i : B, F26.longest cs Set.univ * cs.simple i * F26.longest cs Set.univ =
        cs.simple (F26.opp cs Set.univ i)) ∧
      -- `uu_s w₀ = xx_{h-s}` for `0 ≤ s ≤ h`
      (∀ s : ℕ, s ≤ χ.order →
        F9.altProd (χ.prod e) (χ.prod (!e)) s * F26.longest cs Set.univ =
          F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order - s)) ∧
      -- the opposition keeps both classes if `h` is even and exchanges them if `h` is odd
      (Even χ.order → ∀ i : B, χ.colour (F26.opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order → ∀ i : B, χ.colour (F26.opp cs Set.univ i) ≠ χ.colour i)

end W4A

namespace HXW4AAux

theorem alt_mul {W : Type} [Group W] (w0 : W) (h : ℕ) :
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

theorem order_comm {W : Type} [Group W] (a b : W) : orderOf (b * a) = orderOf (a * b) := by
  have hc : b * a = a⁻¹ * (a * b) * a⁻¹⁻¹ := by group
  rw [hc]
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  rw [conj_pow, conj_eq_one_iff]

theorem rank_one {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : F26.Bicolouring cs) (h1 : Fintype.card B = 1) : χ.order = 2 := by
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h1
  have hprod : ∀ b : Bool, χ.prod b = if χ.colour i = b then cs.simple i else 1 := by
    intro b
    unfold F26.Bicolouring.prod
    by_cases hb : χ.colour i = b
    · have hf : (Finset.univ.filter (fun j => χ.colour j = b)) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _
          exact hi j
        · intro hj
          rw [hj]
          exact hb
      refine (Finset.noncommProd_congr hf (fun _ _ => rfl) _).trans ?_
      rw [Finset.noncommProd_singleton, if_pos hb]
    · have hf : (Finset.univ.filter (fun j => χ.colour j = b)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hj
        rw [hi j] at hj
        exact hb hj
      refine (Finset.noncommProd_congr hf (fun _ _ => rfl) _).trans ?_
      refine (Finset.noncommProd_empty _ _).trans ?_
      rw [if_neg hb]
  have hc : χ.prod true * χ.prod false = cs.simple i := by
    rw [hprod true, hprod false]
    cases χ.colour i <;> simp
  unfold F26.Bicolouring.order
  rw [hc]
  apply orderOf_eq_prime (cs.simple_sq i)
  intro h
  have hl := cs.length_simple i
  rw [h, cs.length_one] at hl
  omega

end HXW4AAux

theorem W4A.unitProof_W4A : W4A.UNIT_W4A := by
  intro B W _ M _ _ cs hirr χ e
  have hAW := F26.Glue.altProd_order_eq_longest cs hirr χ
  obtain ⟨hCe, hCo, -, -⟩ := F9.lemmaCC cs ((F26.Glue.isIrreducible_iff_F9 M).mp hirr) (F26.Glue.toF9 χ)
  refine ⟨?_, HXW4AAux.rank_one cs χ, fun i => (F9.Glue.opp_univ_spec cs).2.1 i, ?_,
    fun he i => hCe.mp he i, fun ho i => hCo.mp ho i⟩
  · unfold F26.Bicolouring.order
    cases e
    · rfl
    · exact (HXW4AAux.order_comm _ _).symm
  · intro s hs
    have hx : χ.prod e * χ.prod e = 1 := F9.Bic.prod_mul_self' cs (F26.Glue.toF9 χ) e
    have hy : χ.prod (!e) * χ.prod (!e) = 1 := F9.Bic.prod_mul_self' cs (F26.Glue.toF9 χ) (!e)
    cases e
    · exact HXW4AAux.alt_mul _ _ s _ _ hx hy hAW.2 hAW.1 hs
    · exact HXW4AAux.alt_mul _ _ s _ _ hx hy hAW.1 hAW.2 hs
