/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Mopoly
public import Library.Steps.Rem8

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The family of examples of Section 8 (formula (8.1)) and the example of type A_3 (Example 4.6) of the short paper on the doubled cluster fan
-/

set_option linter.all false

namespace SHORTFAN
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd)
open FANPERRON (Gam)
open MOPOLY (MoPoly Labels At sl uu IsExps)

section Bridge
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- the operator `U + D` on the space of the periodic sequences in the cut spaces exists, is unique, and has the given polynomial -/
theorem charpoly_seq {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P : ℝ[X]} (hP : MoPoly χ a a' P) {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
    ∃ _ : Module.Finite ℝ (cutSeq χ a a' G), (∃! U : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U) ∧ (∃! D : Module.End ℝ (cutSeq χ a a' G), IsDn χ a a' G D) ∧
      ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D → (U + D).charpoly = P := by
  obtain ⟨-, ⟨hfin, hU, hD⟩, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').2 G hG
  refine ⟨hfin, hU, hD, fun U D hU' hD' => Polynomial.funext fun m => ?_⟩
  rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one, ← hP G hG U D hU' hD' m]

end Bridge

/-- **Formula (8.1): the polynomial of the pair of the slices at the times 0 and q.**

SOURCE: the short paper on the doubled cluster fan, Section 8, formula (8.1) (label `eq:family`): for `q` even with `0 ≤ q < h`, `C` the cluster of the places at the times `0` and `1`, and `D` the cluster of the places at the
times `q` and `q + 1`, `det(μ - Mo) = ∏_k ([q + 1]_μ - sin(q β_k)/sin(β_k))`, where `2 cos β_k`, `0 < β_k < π`, are the eigenvalues of `Γ`.

HAND PROOF. The library has the formula with the exponents `e_1, ..., e_n` of `W` (`MOPOLY.c1_even`): `det(μ - Mo) = ∏_i ([q + 1]_μ - sin(q π e_i/h)/sin(π e_i/h))`. Its proof is the printed one: the coefficients
`G_ab` for the two slices are the entries of `U_(t-1)(Γ)` and `-U_(t-2)(Γ)` between the two colour classes, and a change of the bases that diagonalises `Γ` splits the determinant into the factors for the pairs
`± x` of eigenvalues and the zeros. The library has also `det(x - Γ) = ∏_i (x - 2 cos(π e_i/h))` (`MOPOLY.cp_G`). So the lists `2 cos β_k` and `2 cos(π e_i/h)` are equal up to the order.
The number `sin(q β)/sin β` with `0 < β < π` is a function of `2 cos β`, because `β = arccos(cos β)`. So the two products are equal. The characteristic polynomial of the printed operator `Mo` on the quotient of the sum of
the cut spaces is the polynomial of `U + D` on the space of the periodic sequences, because both give `det([E_ab]_μ G_ab) = det(G_ab) det(μ - ·)` and `det(G_ab)` is not `0`
(the file `PrintedOperator`).

FIDELITY. `Labels χ a (fun i => (sl χ 0 i, i))`: `a_i` is the label of the place `(t, i)` with `t` in `{0, 1}` of the parity of the colour of `i`; so `a` lists the places at the times `0` and `1`. In the same way `a'` lists the places
at the times `q` and `q + 1`. Both exist and list clusters, and this is a part of the statement. `Gam M` is `Γ`, with `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j` and `0` on the diagonal. The hypothesis on `β` says that the numbers
`2 cos β_k` are the eigenvalues of `Γ` with their multiplicities. `[q + 1]_μ` is the Chebyshev polynomial `S_q`. The operator is `U + D` on the space
`cutSeq` of the periodic sequences in the cut spaces, the form of `Mo = Up + Dn` in the release. The print has `Mo` on the quotient of the sum of the cut spaces by the shift; `ClusterFan.Proposition_4_3_a` has this form, and the
two operators have the same characteristic polynomial (the file `PrintedOperator`). The equation is an equation of
polynomials in `μ`. The case `q = h` is also true, and the statement includes it. -/
theorem family {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (q : ℕ) (hq : q ≤ χ.order) (hev : Even q) (β : B → ℝ) (hβ : ∀ k, 0 < β k ∧ β k < Real.pi) (hΓ : (Gam M).charpoly = ∏ k, (X - C (2 * Real.cos (β k)))) :
    (∃ a a' : B → B →₀ ℝ, Labels χ a (fun i => (sl χ 0 i, i)) ∧ Labels χ a' (fun i => (sl χ q i, i))) ∧
    ∀ a a' : B → B →₀ ℝ, Labels χ a (fun i => (sl χ 0 i, i)) → Labels χ a' (fun i => (sl χ q i, i)) →
      Lists χ a ∧ Lists χ a' ∧ (∃! G : Matrix B B ℝ, IsWindow χ a a' G) ∧ ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
        ∃ _ : Module.Finite ℝ (cutSeq χ a a' G), (∃! U : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U) ∧ (∃! D : Module.End ℝ (cutSeq χ a a' G), IsDn χ a a' G D) ∧
          ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D →
            (U + D).charpoly = ∏ k, (Chebyshev.S ℝ (q : ℤ) - C (Real.sin (q * β k) / Real.sin (β k))) := by
  refine ⟨?_, fun a a' ha ha' => ?_⟩
  · obtain ⟨a, h1⟩ := MOPOLY.labels_exist cs χ hM (y := fun i => (sl χ 0 i, i)) (MOPOLY.sl_acy cs χ 0).1
    obtain ⟨a', h2⟩ := MOPOLY.labels_exist cs χ hM (y := fun i => (sl χ q i, i)) (MOPOLY.sl_acy cs χ q).1
    exact ⟨a, a', h1, h2⟩
  obtain ⟨e, he⟩ := MOPOLY.exps_exist cs χ hM
  have ha2 : Labels χ a' fun i => (sl χ (0 + (q : ℤ)) i, i) := by simpa using ha'
  have hp := MOPOLY.c1_even cs χ hM he 0 hq hev ha ha2
  obtain ⟨l1, l2, -⟩ := MOPOLY.slices cs χ hM 0 hq ha ha2
  -- the two lists of the eigenvalues of `Γ`
  have hh : (0 : ℝ) < χ.order := by exact_mod_cast MOPOLY.ord_pos cs χ
  have hr : (Finset.univ.val.map fun k => 2 * Real.cos (β k)) = Finset.univ.val.map fun i => 2 * Real.cos (Real.pi * e i / χ.order) := by
    have h1 := hΓ.symm.trans (MOPOLY.cp_G cs χ hM he)
    have h2 := congrArg Polynomial.roots h1
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _), Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)] at h2
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h2
    exact h2
  let g : ℝ → ℝ[X] := fun x => Chebyshev.S ℝ (q : ℤ) - C (Real.sin (q * Real.arccos (x / 2)) / Real.sin (Real.arccos (x / 2)))
  have g1 : ∀ b : ℝ, 0 ≤ b → b ≤ Real.pi → g (2 * Real.cos b) = Chebyshev.S ℝ (q : ℤ) - C (Real.sin (q * b) / Real.sin b) := fun b h1 h2 => by
    simp only [g]; rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.arccos_cos h1 h2]
  have hprod : ∏ i, (Chebyshev.S ℝ (q : ℤ) - C (uu χ q (e i))) = ∏ k, (Chebyshev.S ℝ (q : ℤ) - C (Real.sin (q * β k) / Real.sin (β k))) := by
    have h3 : ∏ k, g (2 * Real.cos (β k)) = ∏ i, g (2 * Real.cos (Real.pi * e i / χ.order)) := by
      have := congrArg (fun s : Multiset ℝ => (s.map g).prod) hr
      simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using this
    rw [Finset.prod_congr rfl fun k _ => g1 (β k) (hβ k).1.le (hβ k).2.le] at h3
    rw [h3]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h4 : (e i : ℝ) < χ.order := by exact_mod_cast (he.1 i).2
    rw [g1 _ (by positivity) (by rw [div_le_iff₀ hh]; exact mul_le_mul_of_nonneg_left h4.le Real.pi_pos.le)]
    unfold uu
    rw [show (q : ℝ) * Real.pi * e i / χ.order = q * (Real.pi * e i / χ.order) by ring]
  rw [hprod] at hp
  exact ⟨l1, l2, ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' l1 l2).1, fun G hG => charpoly_seq cs χ hM l1 l2 hp hG⟩

end SHORTFAN
