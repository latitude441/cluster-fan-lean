/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintFive

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Real points of two linked facets: the times of the lifts (Proposition 5.7 of the short paper on the doubled cluster fan)
-/

set_option linter.all false

namespace SHORTFAN
open F1 F16 F74 F18 FUSSP1
open FANCHAR (IsWindow)

theorem sin_time {t : ℤ} {h : ℕ} (h0 : 0 ≤ t) (h1 : t < (h : ℤ) + 2) (hs : Real.sin ((t : ℝ) * Real.pi / ((h : ℝ) + 2)) = 0) : t = 0 := by
  by_contra hne
  have ht : 0 < t := lt_of_le_of_ne h0 (Ne.symm hne)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hh : (0 : ℝ) < (h : ℝ) + 2 := by positivity
  have h2 : (t : ℝ) < (h : ℝ) + 2 := by exact_mod_cast h1
  have : 0 < Real.sin ((t : ℝ) * Real.pi / ((h : ℝ) + 2)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hh, mul_comm]
    exact mul_lt_mul_of_pos_left h2 Real.pi_pos
  exact this.ne' hs

/-- **Real points of two linked facets, with the times of the lifts.**

SOURCE: the short paper on the doubled cluster fan, Proposition 5.7 (label `prop:mreal`), both sentences. The last sentence ("such a `v` has a lift at the time `0`, and such a `v'` has a lift at the time
`-1`") is not in `PRINTFIVE.unitProof_PRINTFIVE`.

HAND PROOF. Let `A = [C, 1]` and `A' = [D, u]` be linked facets, with the labels given by their places at the times `0, ..., h + 1`. If the imaginary part of
`∑ λ_a ζ^(t_a) l_a + ∑ μ_b ζ^(t_b + 1) u l_b` is `0`, then each term has the imaginary part `0` (the earlier theorem). So `λ_a > 0` gives `sin(t_a π/(h + 2)) = 0`. As `0 ≤ t_a < h + 2`, this is so only for
`t_a = 0`. In the same way `μ_b > 0` gives `sin((t_b + 1) π/(h + 2)) = 0` with `1 ≤ t_b + 1 ≤ h + 2`, so `t_b = h + 1`, and the lift of the same label with the number `-1` has the time `h + 1 - (h + 2) = -1`.

FIDELITY. `x`, `y` list the labels of `C`, `D` as places in the window `0 ≤ t ≤ h + 1` (`Lst`). The facet `A` is `[C, 1]`: `W` acts on the pairs of facets, so each linked pair has a translate of this form, and the
translation by `W` is linear and real, so it keeps the claim. `Lkd` is the linking of two vertices. The equation is "the imaginary part of `P` is `0`", that is, `P ∈ V`. The conclusion has: the imaginary part of
`λ_v ρ_1(v)` is `0`, the same for `μ_(v') ρ_2(v')`, the time `0`, and the time `-1` of the lift `sh^(-1)` of the label of `v'`. -/
theorem real_points (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (x y : B → ℤ × (B →₀ ℝ)) (hx : Lst cs χ 1 x) (hy : Lst cs χ 1 y) (u : W)
    (hl : ∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j))))
    (p q : B → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (h0 : (∑ i, (p i * Real.sin (((x i).1 : ℝ) * Real.pi / ((χ.order : ℝ) + 2))) • lw χ (x i)) +
        (∑ j, (q j * Real.sin ((((y j).1 : ℝ) + 1) * Real.pi / ((χ.order : ℝ) + 2))) • cs.geometricRepresentation u (lw χ (y j))) = 0) :
    (∀ i, p i * Real.sin (((x i).1 : ℝ) * Real.pi / ((χ.order : ℝ) + 2)) = 0) ∧ (∀ j, q j * Real.sin ((((y j).1 : ℝ) + 1) * Real.pi / ((χ.order : ℝ) + 2)) = 0) ∧
    (∀ i, 0 < p i → (x i).1 = 0) ∧ (∀ j, 0 < q j → (sh cs χ 1 (-1) (y j)).1 = -1) := by
  obtain ⟨h1, h2⟩ := ((PRINTFIVE.unitProof_PRINTFIVE B W M cs hM χ x y hx hy).2 u hl).2.2 p q hp hq h0
  have hper : per χ 1 = (χ.order : ℤ) + 2 := by unfold per; push_cast; ring
  refine ⟨h1, h2, fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨-, a, b⟩ := hx.lbl i
    rw [hper] at b
    exact sin_time a b ((mul_eq_zero.1 (h1 i)).resolve_left hi.ne')
  · obtain ⟨-, a, b⟩ := hy.lbl j
    rw [hper] at b
    have hs := (mul_eq_zero.1 (h2 j)).resolve_left hj.ne'
    have e : (y j).1 = (χ.order : ℤ) + 1 := by
      by_contra hne
      have := sin_time (t := (y j).1 + 1) (h := χ.order) (by omega) (by omega) (by push_cast; exact hs)
      omega
    change (y j).1 + -1 * per χ 1 = -1
    rw [hper, e]; ring

end SHORTFAN
