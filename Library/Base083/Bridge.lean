/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base083.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F83.Bridge

open F1 F16 F83

open scoped Polynomial

theorem nondegCos_of_lagCovered (hT141 : HX141) (hT145 : HX145) (hT199 : HX199) (hT200 : HX200)
    (hT202 : HX202) (hT204 : HX204) (h : ℕ) {k : ℕ} (ES : Fin k → Fin k → ℤ) (GS : Matrix (Fin k) (Fin k) ℝ)
    (hGS : GS.det ≠ 0) (hcov : LagCovered h ES GS) : NondegCos h ES GS := by
  obtain ⟨m, E', G', f', g', hc', hE', hG', hPath⟩ := hcov
  have hM0 : MonoStep := hT200 hT199
  have hA : ArcAngles h E' G' := hT145 hM0 h E' G' hPath
  have hAS : ArcAngles h (fun a b => E' (f' a) (g' b)) (G'.submatrix f' g') := hT204 h E' G' hA f' g' hc'
  have hEq : ES = fun a b => E' (f' a) (g' b) := by
    funext a b
    exact hE' a b
  subst hEq hG'
  exact hT202.2 h _ _ hGS (hT141 h _ _ hGS hAS)

theorem nondegCosAllU3_of_open (hOpen : NondegCosOpenClasses) (hDet : DetU3All) (hW3 : WindowRangeU3)
    (hT141 : HX141) (hT145 : HX145) (hT199 : HX199) (hT200 : HX200) (hT202 : HX202) (hT203 : HX203)
    (hT204 : HX204) : NondegCosAllU3 := by
  intro B W _ _ M _ _ cs hM χ h n E G hP
  have hG : G.det ≠ 0 := hDet B W M cs hM χ h n E G hP
  refine hT203.1 h E G (fun k f g hc => ?_)
  have hGS : (G.submatrix f g).det ≠ 0 := hT203.2.1 G hG f g hc
  match k, f, g, hc, hGS with
  | 0, f, g, _, _ =>
    intro t _
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  | 1, f, g, _, hGS =>
    have h00 : G (f 0) (g 0) ≠ 0 := by
      simpa [Matrix.det_fin_one] using hGS
    exact hT202.1 h (fun a b => E (f a) (g b)) (G.submatrix f g)
      (hW3 B W M cs hM χ h n E G hP (f 0) (g 0) h00) h00
  | k + 2, f, g, hc, hGS =>
    by_cases hcov : LagCovered h (fun a b => E (f a) (g b)) (G.submatrix f g)
    · exact nondegCos_of_lagCovered hT141 hT145 hT199 hT200 hT202 hT204 h _ _ hGS hcov
    · exact hOpen B W M cs hM χ h n E G hP (k + 2) f g hc (by omega) hcov

theorem openClasses_of_all (hT203 : HX203) (hND : NondegCosAllU3) : NondegCosOpenClasses := by
  intro B W _ _ M _ _ cs hM χ h n E G hP k f g hc _ _
  exact hT203.2.2 h E G (hND B W M cs hM χ h n E G hP) f g hc

end F83.Bridge
