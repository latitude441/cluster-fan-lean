/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ShortFan.RealPoints

@[expose] public section

/-!
# Real points of two linked facets, for every linked pair (Proposition 5.7 of the short paper on the doubled cluster fan, both sentences)
-/

set_option linter.unusedSectionVars false

namespace SHORTFAN
open F1 F16 F74 F18 FUSSP1

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {p q : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ)}

/-- `W` acts on the vertices `[x; y]` by `w [x; y] = [x; w y]`. -/
theorem sameV_act (w : W) (h : SameV cs χ m p q) : SameV cs χ m (p.1, cs.geometricRepresentation w p.2) (q.1, cs.geometricRepresentation w q.2) := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨k, h1, by simp only [h2, map_smul]⟩

theorem inFac_act (w : W) {x : B → ℤ × (B →₀ ℝ)} {u : W} (h : InFac cs χ m x u p) : InFac cs χ m x (w * u) (p.1, cs.geometricRepresentation w p.2) := by
  obtain ⟨i, h⟩ := h
  refine ⟨i, ?_⟩
  have := sameV_act w h
  rwa [map_mul, Module.End.mul_apply]

/-- The action of `W` keeps the linking of two vertices. -/
theorem lkd_act (w : W) (h : Lkd cs χ m p q) : Lkd cs χ m (p.1, cs.geometricRepresentation w p.2) (q.1, cs.geometricRepresentation w q.2) := by
  rcases h with (h | ⟨e, u, h1, h2, h3⟩) | ⟨y, y', u, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (.inl (sameV_act w h))
  · exact .inl (.inr ⟨e, w * u, h1, inFac_act w h2, inFac_act w h3⟩)
  · refine .inr ⟨y, y', w * u, h1, h2, h3, h4, ?_, ?_⟩
    · have := sameV_act w h5
      rwa [map_mul, Module.End.mul_apply]
    · have := sameV_act w h6
      rwa [map_mul, Module.End.mul_apply]

end

/-- `ζ^t` for `ζ = exp(πi/(h+2))`. -/
noncomputable def zt (h : ℕ) (t : ℤ) : ℂ := Complex.exp (((t : ℝ) * Real.pi / ((h : ℝ) + 2) : ℝ) * Complex.I)

theorem zt_pow (h : ℕ) (t : ℤ) : zt h t = Complex.exp (Real.pi * Complex.I / ((h : ℂ) + 2)) ^ t := by
  rw [zt, ← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem zt_im (h : ℕ) (t : ℤ) : (zt h t).im = Real.sin ((t : ℝ) * Real.pi / ((h : ℝ) + 2)) := by
  rw [zt, Complex.exp_ofReal_mul_I_im]

theorem im_term (c : ℝ) (z : ℂ) (r : ℝ) : ((c : ℂ) * (z * (r : ℂ))).im = c * z.im * r := by
  simp [Complex.mul_im, mul_assoc]

/-- **Proposition 5.7, both sentences, for every linked pair of facets.**

SOURCE. The short paper on the doubled cluster fan, Proposition 5.7 (label `prop:mreal`): "Let (A,A') be a linked pair of facets of CPF(W), and let
P = Σ_{v∈A} λ_v ρ_1(v) + Σ_{v'∈A'} μ_{v'} ρ_2(v'), λ_v, μ_{v'} ≥ 0. If P ∈ V, then ρ_1(v) ∈ V for all v with λ_v > 0, and ρ_2(v') ∈ V for all v' with μ_{v'} > 0.
More exactly, such a v has a lift at the time 0, and such a v' has a lift at the time -1."

HAND PROOF. Let `A = [C, g]` and `A' = [D, u]`. The group `W` acts on the vertices by `w [x; y] = [x; w y]`, and the linking rule is kept (`lkd_act`): each of its
clauses names an element of `W`, and this element is multiplied by `w` on the left. Take `w = g⁻¹`. So `[C, 1]` and `[D, g⁻¹ u]` are linked. The action on
`V_ℂ` is linear over `ℂ` and maps `V` to `V`; so the imaginary part of `g⁻¹ P` is `g⁻¹ (Im P) = 0`. The theorem `real_points` for `[C, 1]` and `[D, g⁻¹ u]` gives
`λ_v sin(t_v π/(h+2)) = 0` and `μ_v' sin((t_v'+1) π/(h+2)) = 0`, the time `0` for `λ_v > 0`, and the time `h + 1 - (h + 2) = -1` of a lift for `μ_v' > 0`. Then
`ζ^0 = 1` and `ζ^(h+2) = -1` are real, so `ρ_1(v)` and `ρ_2(v')` are in `V`.

FIDELITY. `x`, `y` list the labels of the clusters `C`, `D` as places in the window `0 ≤ t ≤ h + 1` (`Lst`), and `g`, `u` run over `W`; so `A = [C, g]` and `A' = [D, u]`
run over all facets of `CPF(W)`, with the vertices `[x_i; g l_(x_i)]` and `[y_j; u l_(y_j)]`. `Lkd` is the linking of two vertices for `m = 1`. `ρ_1[x; y] = ζ^(t_x) y` and
`ρ_2[x; y] = ζ^(t_x + 1) y` with `ζ = exp(πi/(h+2))` (`zt`, `zt_pow`). A vector of `V_ℂ` is given by its coordinates in the basis of the simple roots, and `V` is the set of
the vectors with real coordinates. `SameV` is the equality of the vertex classes, so the last clauses give a lift of the same vertex at the time `0` and at the time `-1`. -/
theorem real_points_all (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (x y : B → ℤ × (B →₀ ℝ)) (hx : Lst cs χ 1 x) (hy : Lst cs χ 1 y) (g u : W)
    (hl : ∀ i j, Lkd cs χ 1 (x i, cs.geometricRepresentation g (lw χ (x i))) (y j, cs.geometricRepresentation u (lw χ (y j))))
    (p q : B → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hP : ∃ P : B → ℝ, ∀ b, (∑ i, (p i : ℂ) * (zt χ.order (x i).1 * (cs.geometricRepresentation g (lw χ (x i)) b : ℂ))) +
        (∑ j, (q j : ℂ) * (zt χ.order ((y j).1 + 1) * (cs.geometricRepresentation u (lw χ (y j)) b : ℂ))) = (P b : ℂ)) :
    (∀ i, 0 < p i → (∃ r : B → ℝ, ∀ b, zt χ.order (x i).1 * (cs.geometricRepresentation g (lw χ (x i)) b : ℂ) = (r b : ℂ)) ∧
      ∃ v : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ), SameV cs χ 1 (x i, cs.geometricRepresentation g (lw χ (x i))) v ∧ v.1.1 = 0) ∧
    (∀ j, 0 < q j → (∃ r : B → ℝ, ∀ b, zt χ.order ((y j).1 + 1) * (cs.geometricRepresentation u (lw χ (y j)) b : ℂ) = (r b : ℂ)) ∧
      ∃ v : (ℤ × (B →₀ ℝ)) × (B →₀ ℝ), SameV cs χ 1 (y j, cs.geometricRepresentation u (lw χ (y j))) v ∧ v.1.1 = -1) := by
  obtain ⟨P, hP⟩ := hP
  have hi : (∑ i, (p i * Real.sin (((x i).1 : ℝ) * Real.pi / ((χ.order : ℝ) + 2))) • cs.geometricRepresentation g (lw χ (x i))) +
      (∑ j, (q j * Real.sin ((((y j).1 : ℝ) + 1) * Real.pi / ((χ.order : ℝ) + 2))) • cs.geometricRepresentation u (lw χ (y j))) = 0 := by
    ext b
    have h := congrArg Complex.im (hP b)
    rw [Complex.add_im, Complex.im_sum, Complex.im_sum, Complex.ofReal_im] at h
    simp only [im_term, zt_im] at h
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finsupp.zero_apply, ← h]
    push_cast
    rfl
  have hg : ∀ v, cs.geometricRepresentation g⁻¹ (cs.geometricRepresentation g v) = v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hl' : ∀ i j, Lkd cs χ 1 (x i, lw χ (x i)) (y j, cs.geometricRepresentation (g⁻¹ * u) (lw χ (y j))) := fun i j => by
    have h := lkd_act g⁻¹ (hl i j)
    rw [map_mul, Module.End.mul_apply]
    simpa only [hg] using h
  have h0 : (∑ i, (p i * Real.sin (((x i).1 : ℝ) * Real.pi / ((χ.order : ℝ) + 2))) • lw χ (x i)) +
      (∑ j, (q j * Real.sin ((((y j).1 : ℝ) + 1) * Real.pi / ((χ.order : ℝ) + 2))) • cs.geometricRepresentation (g⁻¹ * u) (lw χ (y j))) = 0 := by
    have h := congrArg (cs.geometricRepresentation g⁻¹) hi
    rw [map_add, map_sum, map_sum, map_zero] at h
    simp only [map_smul, hg] at h
    simpa only [map_mul, Module.End.mul_apply] using h
  obtain ⟨-, -, h3, h4⟩ := real_points B W M cs hM χ x y hx hy (g⁻¹ * u) hl' p q hp hq h0
  have hper : per χ 1 = (χ.order : ℤ) + 2 := by unfold per; push_cast; ring
  have hz1 : zt χ.order ((χ.order : ℤ) + 2) = -1 := by
    have hh : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
    rw [zt, show (((χ.order : ℤ) + 2 : ℤ) : ℝ) * Real.pi / ((χ.order : ℝ) + 2) = Real.pi by push_cast; field_simp, Complex.exp_pi_mul_I]
  refine ⟨fun i hi => ⟨⟨fun b => cs.geometricRepresentation g (lw χ (x i)) b, fun b => ?_⟩,
      (sh cs χ 1 0 (x i), (((-1 : ℝ) ^ 1) ^ (0 : ℤ)) • cs.geometricRepresentation g (lw χ (x i))), ⟨0, rfl, rfl⟩, ?_⟩,
    fun j hj => ⟨⟨fun b => -cs.geometricRepresentation u (lw χ (y j)) b, fun b => ?_⟩,
      (sh cs χ 1 (-1) (y j), (((-1 : ℝ) ^ 1) ^ (-1 : ℤ)) • cs.geometricRepresentation u (lw χ (y j))), ⟨-1, rfl, rfl⟩, h4 j hj⟩⟩
  · rw [h3 i hi, zt]; simp
  · change (x i).1 + 0 * per χ 1 = 0
    rw [h3 i hi]; ring
  · have h5 : (y j).1 + 1 = (χ.order : ℤ) + 2 := by
      have h6 : (y j).1 + -1 * per χ 1 = -1 := h4 j hj
      rw [hper] at h6; omega
    rw [h5, hz1]; push_cast; ring

end SHORTFAN
