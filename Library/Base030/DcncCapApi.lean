/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base030.Glue
public import Library.Base030.Shared
public import Library.Base030.ZetaApi
public import Library.Base030.SwapApi
public import Library.Base030.DcncApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F30

namespace DcncCapApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue Shared

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the cap condition "some `u ∈ W` puts `p` in `Fix(w)`
and `q` in `Fix(-w)`" does not change when `(p, q)` is replaced by `(p', q')` with `σ(g) p = t₁ p'`, `σ(g) q = t₂ q'`,
`t₁, t₂ ≠ 0` (the witness `u` becomes `u g⁻¹`; back: `u' g`). -/
theorem dcncCap_lines_iff (cs : CoxeterSystem M W) (w g : W) (p q p' q' : B →₀ ℝ) (t1 t2 : ℝ)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0)
    (hp : CoxeterSystem.geometricRepresentation cs g p = t1 • p')
    (hq : CoxeterSystem.geometricRepresentation cs g q = t2 • q') :
    (∃ u : W, CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u p) =
          CoxeterSystem.geometricRepresentation cs u p ∧
        CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u q) =
          -CoxeterSystem.geometricRepresentation cs u q) ↔
      ∃ u : W, CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u p') =
          CoxeterSystem.geometricRepresentation cs u p' ∧
        CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u q') =
          -CoxeterSystem.geometricRepresentation cs u q' := by
  have key : ∀ (u : W) (y y' : B →₀ ℝ) (t : ℝ), t ≠ 0 →
      CoxeterSystem.geometricRepresentation cs g y = t • y' →
      CoxeterSystem.geometricRepresentation cs (u * g⁻¹) y' =
        t⁻¹ • CoxeterSystem.geometricRepresentation cs u y := by
    intro u y y' t ht hy
    have hy' : y' = t⁻¹ • CoxeterSystem.geometricRepresentation cs g y := by
      rw [hy, inv_smul_smul₀ ht]
    rw [hy', map_smul, ← geometricRepresentation_mul_apply, inv_mul_cancel_right]
  have key2 : ∀ (u : W) (y y' : B →₀ ℝ) (t : ℝ),
      CoxeterSystem.geometricRepresentation cs g y = t • y' →
      CoxeterSystem.geometricRepresentation cs (u * g) y =
        t • CoxeterSystem.geometricRepresentation cs u y' := by
    intro u y y' t hy
    rw [geometricRepresentation_mul_apply, hy, map_smul]
  constructor
  · rintro ⟨u, h1, h2⟩
    refine ⟨u * g⁻¹, ?_, ?_⟩
    · rw [key u p p' t1 ht1 hp, map_smul, h1]
    · rw [key u q q' t2 ht2 hq, map_smul, h2, smul_neg]
  · rintro ⟨u, h1, h2⟩
    refine ⟨u * g, ?_, ?_⟩
    · rw [key2 u p p' t1 hp, map_smul, h1]
    · rw [key2 u q q' t2 hq, map_smul, h2, smul_neg]

/-- "`p ∈ Fix(w₀ w)`, `q ∈ Fix(-(w₀ w))`" is "`q ∈ Fix(w)`,
`p ∈ Fix(-w)`" (`Shared.w0_mul_fix_iff`, `Shared.w0_mul_neg_iff`). -/
theorem dcncCap_w0_iff [Finite W] (cs : CoxeterSystem M W)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (w : W) (p q : B →₀ ℝ) :
    (∃ u : W, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * w)
          (CoxeterSystem.geometricRepresentation cs u p) = CoxeterSystem.geometricRepresentation cs u p ∧
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * w)
          (CoxeterSystem.geometricRepresentation cs u q) = -CoxeterSystem.geometricRepresentation cs u q) ↔
      ∃ u : W, CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u q) =
          CoxeterSystem.geometricRepresentation cs u q ∧
        CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u p) =
          -CoxeterSystem.geometricRepresentation cs u p := by
  constructor
  · rintro ⟨u, h1, h2⟩
    exact ⟨u, (w0_mul_neg_iff cs hneg w _).1 h2, (w0_mul_fix_iff cs hneg w _).1 h1⟩
  · rintro ⟨u, h1, h2⟩
    exact ⟨u, (w0_mul_fix_iff cs hneg w _).2 h2, (w0_mul_neg_iff cs hneg w _).2 h1⟩

/-- for every bicolouring with (hRL), (hROT),
`K(S^, -w)` is capped iff `K(S, w)` is capped, from the line exchange at every S-cap (`DcncApi.dcnc_lines`) and the cap
bijection `ζ` (`ZetaApi.zeta_cap`). -/
theorem dcncCap_S [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a)
    (hROT : ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) (w : W) :
    CapLin cs χ (dualF χ Refl.S) (longest cs Set.univ * w) ↔ CapLin cs χ Refl.S w := by
  have hZ := ZetaApi.zeta_cap cs χ hRL
  have hE3 := DcncApi.dcnc_lines cs hirr χ hneg hRL hROT
  constructor
  · rintro ⟨r', hr', hP⟩
    obtain ⟨r, hr, rfl⟩ := hZ.2.2.2 r' hr'
    obtain ⟨g, ⟨t1, ht1, hg1⟩, ⟨t2, ht2, hg2⟩⟩ := hE3 r hr
    exact ⟨r, hr, (dcncCap_lines_iff cs w g _ _ _ _ t1 t2 ht1 ht2 hg1 hg2).2
      ((dcncCap_w0_iff cs hneg w _ _).1 hP)⟩
  · rintro ⟨r, hr, hP⟩
    obtain ⟨g, ⟨t1, ht1, hg1⟩, ⟨t2, ht2, hg2⟩⟩ := hE3 r hr
    exact ⟨zeta χ r, (hZ.2.2.1 r hr).1, (dcncCap_w0_iff cs hneg w _ _).2
      ((dcncCap_lines_iff cs w g _ _ _ _ t1 t2 ht1 ht2 hg1 hg2).1 hP)⟩

/-- "capped(SR, w; kappa) <=> capped(S, w; other)": the
S-caps of `χ.swap` are the SR-caps of `χ` and `(d', s') = -c (d, s)` (`SwapApi.swap_col_cpf`), so the witness `u` becomes
`u c` (and back `u c⁻¹`). -/
theorem dcncCap_swap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) :
    CapLin cs χ.swap Refl.S w ↔ CapLin cs χ Refl.SR w := by
  obtain ⟨hcap, hds⟩ := SwapApi.swap_col_cpf cs χ
  constructor
  · rintro ⟨r, hr, hP⟩
    have hr' := (hcap r).1 hr
    obtain ⟨hd, hs⟩ := hds r hr'
    refine ⟨r, hr', (dcncCap_lines_iff cs w (χ.prod true * χ.prod false) _ _ _ _ (-1) (-1)
      (by norm_num) (by norm_num) ?_ ?_).2 hP⟩
    · rw [hd, neg_one_smul, neg_neg]
    · rw [hs, neg_one_smul, neg_neg]
  · rintro ⟨r, hr, hP⟩
    obtain ⟨hd, hs⟩ := hds r hr
    refine ⟨r, (hcap r).2 hr, (dcncCap_lines_iff cs w (χ.prod true * χ.prod false) _ _ _ _ (-1) (-1)
      (by norm_num) (by norm_num) ?_ ?_).1 hP⟩
    · rw [hd, neg_one_smul, neg_neg]
    · rw [hs, neg_one_smul, neg_neg]

theorem dcnc_caplin [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (hRL : ∀ a ∈ aPos cs, (Rphi χ)^[(χ.order + 2) / 2] a = a)
    (hROT : ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) :
    ∀ (F : Refl) (w : W), CapLin cs χ (dualF χ F) (longest cs Set.univ * w) ↔ CapLin cs χ F w := by
  intro F w
  cases F with
  | S => exact dcncCap_S cs hirr χ hneg hRL hROT w
  | SR =>
    -- (A) at the other colouring: (hRL), (hROT) transfer (`Shared.swap_hRL`, `Shared.swap_hROT`), `dualF` does not change
    have hAs := dcncCap_S cs hirr χ.swap hneg (swap_hRL cs χ hRL) (swap_hROT cs χ hROT) w
    rw [swap_dualF cs χ Refl.S] at hAs
    by_cases hL : ((χ.order + 2) / 2) % 2 = 0
    · -- `L` even: `SR^ = SR`, `S^ = S`
      have h1 : dualF χ Refl.SR = Refl.SR := ite_eq_left hL
      have h2 : dualF χ Refl.S = Refl.S := ite_eq_left hL
      rw [h2] at hAs
      rw [h1, ← dcncCap_swap cs χ (longest cs Set.univ * w), hAs, dcncCap_swap cs χ w]
    · -- `L` odd: `SR^ = S`, `S^ = SR`; (B) at `χ.swap` with `χ.swap.swap = χ`
      have h1 : dualF χ Refl.SR = Refl.S := ite_eq_right hL
      have h2 : dualF χ Refl.S = Refl.SR := ite_eq_right hL
      rw [h2] at hAs
      have hB' := dcncCap_swap cs χ.swap (longest cs Set.univ * w)
      rw [swap_swap] at hB'
      rw [h1, hB', hAs, dcncCap_swap cs χ w]

end Exports

end DcncCapApi

end F30
