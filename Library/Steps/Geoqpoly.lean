/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Geoconv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of the two present papers. -/

namespace FANGAP
open F1 F16 F74 FUSSNP SYMPOLYEQ

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι]
  {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ}

/-- **The set `Q` of Section 5.1 is a convex polytope with `0` in its interior**, and `λ ≤ f` for each `λ ∈ Q`. No convexity of `f` is assumed.

Source: geometry paper, Section 5.1, the text before (C1): "Then `λ ≤ f` for all `λ ∈ Q` ... `Q` is bounded. So it is a convex polytope with `0` in its interior."
Proof. A point of a cone is a combination of its rays with coefficients `≥ 0`, so `λ ≤ f`. So the values of `Q` at `z` are between `-f(-z)` and `f(z)`, and `Q` is compact. An extreme point of `Q` is determined by its set of tight rays:
if two points have the same tight rays, one can move from the first a little along the line through both, in both directions. So there are finitely many extreme points, and `Q` is their convex hull (Krein and Milman).
Fidelity. No hypothesis is added. "Polytope" is the convex hull of a finite set; "`0` in the interior" is: each linear function has a positive multiple in `Q`. -/
theorem Q_polytope (S : Heights r Φ H f) : (∀ l ∈ polyQ r Φ H, ∀ z, l z ≤ f z) ∧ IsPolytope (polyQ r Φ H) ∧ ZeroInside (polyQ r Φ H) := by
  classical
  refine ⟨fun l hl z => below_le S hl z, ?_, Q_inside S⟩
  let b := Module.finBasis ℝ (X →ₗ[ℝ] ℝ)
  let e := b.equivFun
  let K : Set (Fin (Module.finrank ℝ (X →ₗ[ℝ] ℝ)) → ℝ) := {y | e.symm y ∈ polyQ r Φ H}
  let ev : X → (Fin (Module.finrank ℝ (X →ₗ[ℝ] ℝ)) → ℝ) →ₗ[ℝ] ℝ := fun z => (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) z).comp e.symm.toLinearMap
  have hev : ∀ z y, ev z y = e.symm y z := fun _ _ => rfl
  have hcl : IsClosed K := by
    have : K = ⋂ v ∈ F16.verts Φ, {y | ev (r v) y ≤ H v} := by
      ext y
      simp only [Set.mem_iInter]
      exact ⟨fun h v hv => h v (SYMPOLY.mem_vtx.1 hv), fun h v hv => h v (SYMPOLY.mem_vtx.2 hv)⟩
    rw [this]
    exact isClosed_biInter fun v _ => isClosed_le (LinearMap.continuous_of_finiteDimensional _) continuous_const
  have hz : ∀ j, ∃ z : X, ∀ y, y j = ev z y := fun j => by
    refine ⟨(Module.evalEquiv ℝ X).symm ((LinearMap.proj j).comp e.toLinearMap), fun y => ?_⟩
    have := Module.apply_evalEquiv_symm_apply ℝ X (e.symm y) ((LinearMap.proj j : (Fin (Module.finrank ℝ (X →ₗ[ℝ] ℝ)) → ℝ) →ₗ[ℝ] ℝ).comp e.toLinearMap)
    rw [hev, this]
    show y j = e (e.symm y) j
    rw [e.apply_symm_apply]
  choose z hz using hz
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun j => isCompact_Icc (a := -f (-z j)) (b := f (z j))).of_isClosed_subset hcl fun y hy j _ => ?_
    have h1 := below_le S hy (z j)
    have h2 := below_le S hy (-z j)
    rw [map_neg] at h2
    rw [hz j y, hev]
    exact ⟨by linarith, h1⟩
  have hcv : Convex ℝ K := by
    intro p hp q hq a c ha hc hac v hv
    have h1 := mul_le_mul_of_nonneg_left (hp v hv) ha
    have h2 := mul_le_mul_of_nonneg_left (hq v hv) hc
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    calc _ ≤ a * H v + c * H v := add_le_add h1 h2
      _ = H v := by rw [← add_mul, hac, one_mul]
  have hfin : (K.extremePoints ℝ).Finite := by
    refine Set.Finite.of_injOn (f := fun y => (F16.verts Φ).filter fun v => ev (r v) y = H v) (t := ((F16.verts Φ).powerset : Set (Finset ι)))
      (fun y _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))) ?_ (Finset.finite_toSet _)
    intro x hx y hy hxy
    by_contra hne
    have hxK := (mem_extremePoints.1 hx).1
    have ht : ∀ v ∈ F16.verts Φ, ev (r v) x = H v → ev (r v) (y - x) = 0 := fun v hv h => by
      have h1 : v ∈ (F16.verts Φ).filter fun v => ev (r v) x = H v := Finset.mem_filter.2 ⟨hv, h⟩
      have h2 : v ∈ (F16.verts Φ).filter fun v => ev (r v) y = H v := (Finset.ext_iff.1 hxy v).1 h1
      rw [map_sub, h, (Finset.mem_filter.1 h2).2, sub_self]
    obtain ⟨ε, h0, h1⟩ := small_eps ((F16.verts Φ).filter fun v => ev (r v) x ≠ H v) (fun v => |ev (r v) (y - x)|) (fun v => H v - ev (r v) x)
      fun v hv => sub_pos.2 (lt_of_le_of_ne (hxK v (SYMPOLY.mem_vtx.1 (Finset.mem_filter.1 hv).1)) (Finset.mem_filter.1 hv).2)
    have hmem : ∀ s : ℝ, |s| = ε → x + s • (y - x) ∈ K := fun s hs v hv => by
      show ev (r v) (x + s • (y - x)) ≤ H v
      rw [map_add, map_smul, smul_eq_mul]
      by_cases h : ev (r v) x = H v
      · rw [ht v (SYMPOLY.mem_vtx.2 hv) h, h, mul_zero, add_zero]
      · have h2 := h1 v (Finset.mem_filter.2 ⟨SYMPOLY.mem_vtx.2 hv, h⟩)
        have h3 := le_abs_self (s * ev (r v) (y - x))
        rw [abs_mul, hs] at h3
        linarith
    have h2 := (mem_extremePoints.1 hx).2 _ (hmem ε (abs_of_pos h0)) _ (hmem (-ε) (by rw [abs_neg, abs_of_pos h0]))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h3 : ε • (y - x) = 0 := by have := h2.1; simpa using this
    rcases smul_eq_zero.1 h3 with h | h
    · exact h0.ne' h
    · exact hne (sub_eq_zero.1 h).symm
  have hhull : convexHull ℝ (K.extremePoints ℝ) = K := by
    rw [← (hfin.isClosed_convexHull ℝ).closure_eq]; exact closure_convexHull_extremePoints hK hcv
  refine ⟨hfin.toFinset.image e.symm, ?_⟩
  rw [Finset.coe_image, Set.Finite.coe_toFinset, ← LinearEquiv.coe_coe, ← LinearMap.image_convexHull, hhull]
  ext l
  exact ⟨fun h => ⟨e l, by show e.symm (e l) ∈ polyQ r Φ H; rwa [e.symm_apply_apply], e.symm_apply_apply l⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

end FANGAP
