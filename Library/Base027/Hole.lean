/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue
public import Library.Base027.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace Hole

section Walks

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Auxiliary statement. -/
theorem colour_eq_iff_even_length {cs : CoxeterSystem M W} (χ : Bicolouring cs) {s t : B}
    (p : (coxeterGraph M).Walk s t) : χ.colour s = χ.colour t ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    have hne := Glue.colour_ne_of_adj χ h
    revert hne
    generalize χ.colour u = a
    generalize χ.colour v = b
    generalize χ.colour w = c
    cases a <;> cases b <;> cases c <;> simp

end Walks

section Series

variable {B : Type*}

/-- the power series `P_Y(z²)` (`detPoly M Y`) has constant coefficient `1`: at `z = 0` the
matrix `(1 + z²) I - 2 z N_Y` is the identity. -/
theorem constantCoeff_detPoly [DecidableEq B] (M : CoxeterMatrix B) (Y : Finset B) :
    PowerSeries.constantCoeff (detPoly M Y : PowerSeries ℝ) = 1 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, detPoly,
    ← Polynomial.coe_evalRingHom, RingHom.map_det]
  convert Matrix.det_one (n := Y) (R := ℝ)
  ext u v
  by_cases h : u = v
  · subst h
    simp
  · simp [h]

theorem gf_eq [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (hP : Defs.PathGFFacts M) (s t : B) :
    PowerSeries.mk (fun j => chebV (chebN M) (j + 1) t s) =
      PowerSeries.C (pathWeight M s t) * (PowerSeries.X : PowerSeries ℝ) ^ (coxeterGraph M).dist s t *
        ((detPoly M (Finset.univ \ pathSet M s t) : PowerSeries ℝ) *
          (detPoly M Finset.univ : PowerSeries ℝ)⁻¹) := by
  have h0 : PowerSeries.constantCoeff (detPoly M Finset.univ : PowerSeries ℝ) ≠ 0 := by
    rw [constantCoeff_detPoly]
    exact one_ne_zero
  have hinv := PowerSeries.inv_mul_cancel (detPoly M Finset.univ : PowerSeries ℝ) h0
  calc PowerSeries.mk (fun j => chebV (chebN M) (j + 1) t s)
      = ((detPoly M Finset.univ : PowerSeries ℝ)⁻¹ * (detPoly M Finset.univ : PowerSeries ℝ)) *
          PowerSeries.mk (fun j => chebV (chebN M) (j + 1) t s) := by rw [hinv, one_mul]
    _ = (detPoly M Finset.univ : PowerSeries ℝ)⁻¹ * ((detPoly M Finset.univ : PowerSeries ℝ) *
          PowerSeries.mk (fun j => chebV (chebN M) (j + 1) t s)) := mul_assoc _ _ _
    _ = _ := by
      rw [hP s t]
      ring

/-- `V_{n+1}(N)_{ts} = π(s, t) [z^(n - d)] P_X(z²) P_S(z²)⁻¹`
for `d ≤ n`, and `0` for `n < d`. -/
theorem chebV_succ_eq [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (hP : Defs.PathGFFacts M)
    (s t : B) (n : ℕ) :
    chebV (chebN M) (n + 1) t s = pathWeight M s t *
      (if (coxeterGraph M).dist s t ≤ n then
        PowerSeries.coeff (n - (coxeterGraph M).dist s t)
          ((detPoly M (Finset.univ \ pathSet M s t) : PowerSeries ℝ) *
            (detPoly M Finset.univ : PowerSeries ℝ)⁻¹)
      else 0) := by
  have h := congrArg (PowerSeries.coeff n) (gf_eq M hP s t)
  rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
  exact h

/-- every Chebyshev entry `V_j(N)_{ts}` is `π(s, t) ρ_{s,t}(l)` as soon as the index `l` satisfies
`l < 0 ↔ j < d + 1` and `2 l + d + 1 = j` for `l ≥ 0` (for `j = 0` both sides are `0`). -/
theorem chebV_eq_holeRho [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (hP : Defs.PathGFFacts M)
    (s t : B) (j : ℕ) (l : ℤ) (hl : l < 0 ↔ j < (coxeterGraph M).dist s t + 1)
    (hl2 : 0 ≤ l → 2 * l.toNat + (coxeterGraph M).dist s t + 1 = j) :
    chebV (chebN M) j t s = pathWeight M s t * holeRho M s t l := by
  rcases j with _ | n
  · have h0 : l < 0 := hl.mpr (Nat.succ_pos _)
    rw [holeRho, ite_eq_left h0, mul_zero, Glue.chebV_zero]
    rfl
  · rw [chebV_succ_eq M hP s t n, holeRho]
    by_cases h : l < 0
    · have hn : ¬ (coxeterGraph M).dist s t ≤ n := by
        have := hl.mp h
        omega
      rw [ite_eq_right hn, ite_eq_left h]
    · have hn : (coxeterGraph M).dist s t ≤ n := by
        by_contra hc
        exact h (hl.mpr (by omega))
      have h2 := hl2 (not_lt.mp h)
      rw [ite_eq_left hn, ite_eq_right h, show n - (coxeterGraph M).dist s t = 2 * l.toNat by omega]

end Series

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for irreducible `M` (connected Coxeter graph) and every bicolouring, two nodes have the
same colour iff their distance is even: induct
along a walk of length `d(s, t)` (`SimpleGraph.dist` is `0` between unreachable nodes, hence `hirr`). -/
theorem colour_eq_iff_even_dist (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (s t : B) : χ.colour s = χ.colour t ↔ Even ((coxeterGraph M).dist s t) := by
  obtain ⟨p, hp⟩ := hirr.2.exists_walk_length_eq_dist s t
  rw [← hp]
  exact colour_eq_iff_even_length χ p

theorem holeLaw_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (s t : B) (hs : χ.colour s = true) (k : ℕ)
    (hC : Defs.ChebFacts cs χ) (hP : Defs.PathGFFacts M) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
      pathWeight M s t * holeRho M s t ((k : ℤ) - (((coxeterGraph M).dist s t + 1) / 2 : ℕ)) := by
  obtain ⟨hb, -, hpar⟩ := hC
  rw [hb s hs k, Finsupp.add_apply, Glue.colVec_apply, Glue.colVec_apply]
  have hcol := colour_eq_iff_even_dist cs hirr χ s t
  rcases Nat.even_or_odd ((coxeterGraph M).dist s t) with hd | hd
  · -- `d` even: `t` has the colour of `s`, `V_{2k}(N)_{ts} = 0`, the rest is `V_{2k+1}(N)_{ts}`
    have hts : χ.colour t = χ.colour s := (hcol.mpr hd).symm
    rw [hpar (2 * k) t s ⟨fun _ => even_two_mul k, fun _ => hts⟩, add_zero]
    obtain ⟨q, hq⟩ := hd
    apply chebV_eq_holeRho M hP s t
    · omega
    · intro h
      have := Int.toNat_of_nonneg h
      omega
  · -- `d` odd: the colours differ, `V_{2k+1}(N)_{ts} = 0`, the rest is `V_{2k}(N)_{ts}`
    have hts : χ.colour t ≠ χ.colour s := fun h => by
      have h1 := Nat.even_iff.mp (hcol.mp h.symm)
      have h2 := Nat.odd_iff.mp hd
      omega
    rw [hpar (2 * k + 1) t s ⟨fun h => absurd h hts,
      fun h => absurd (Nat.even_iff.mp h) (by omega)⟩, zero_add]
    obtain ⟨q, hq⟩ := hd
    apply chebV_eq_holeRho M hP s t
    · omega
    · intro h
      have := Int.toNat_of_nonneg h
      omega

theorem holeLaw_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (s t : B) (hs : χ.colour s = false) (k : ℕ)
    (hk : 1 ≤ k) (hC : Defs.ChebFacts cs χ) (hP : Defs.PathGFFacts M) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
      -(pathWeight M s t * holeRho M s t ((k : ℤ) - 1 - ((coxeterGraph M).dist s t / 2 : ℕ))) := by
  obtain ⟨-, hw, hpar⟩ := hC
  rw [neg_eq_iff_eq_neg.mp (hw s hs k hk), Finsupp.neg_apply, Finsupp.add_apply, Glue.colVec_apply,
    Glue.colVec_apply, neg_inj]
  have hcol := colour_eq_iff_even_dist cs hirr χ s t
  rcases Nat.even_or_odd ((coxeterGraph M).dist s t) with hd | hd
  · -- `d` even: `t` has the colour of `s`, `V_{2k}(N)_{ts} = 0`, the rest is `V_{2k-1}(N)_{ts}`
    have hts : χ.colour t = χ.colour s := (hcol.mpr hd).symm
    rw [hpar (2 * k) t s ⟨fun _ => even_two_mul k, fun _ => hts⟩, zero_add]
    obtain ⟨q, hq⟩ := hd
    apply chebV_eq_holeRho M hP s t
    · omega
    · intro h
      have := Int.toNat_of_nonneg h
      omega
  · -- `d` odd: the colours differ, `V_{2k-1}(N)_{ts} = 0` (`k ≥ 1`), the rest is `V_{2k}(N)_{ts}`
    have hts : χ.colour t ≠ χ.colour s := fun h => by
      have h1 := Nat.even_iff.mp (hcol.mp h.symm)
      have h2 := Nat.odd_iff.mp hd
      omega
    rw [hpar (2 * k - 1) t s ⟨fun h => absurd h hts,
      fun h => absurd (Nat.even_iff.mp h) (by omega)⟩, add_zero]
    obtain ⟨q, hq⟩ := hd
    apply chebV_eq_holeRho M hP s t
    · omega
    · intro h
      have := Int.toNat_of_nonneg h
      omega

end Exports

end Hole

end F27
