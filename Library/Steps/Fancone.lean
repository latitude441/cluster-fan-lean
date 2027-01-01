/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanplace
public import Library.Steps.Fanweight

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT
open HXT41 (levIdx)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The place `x` is a lift of a label of the cluster listed by `a`: -/
def Lif (χ : Bicolouring cs) (a : B → B →₀ ℝ) (x : ℤ × B) : Prop :=
  Pl χ x ∧ ∃ (i : B) (m : ℤ), x.1 = time χ (a i) m ∧ dd χ x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ m (a i))

/-- `(Z, e)` is a canonical decomposition of `v` in the window `[s - 1, s + h]` of frame `s`. -/
def Can (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ) : Prop :=
  Fam χ ω (s - 1) Z ∧ (∀ z ∈ Z, 0 < e z) ∧ v = ∑ z ∈ Z, e z • dd χ z

/-- `∑ e_z max(ε ⟨d_z, l_y⟩, 0)`: this is `N_y` for `ε = 1` and `N*_y` for `ε = -1`, at a canonical decomposition. -/
noncomputable def Nn (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (ε : ℝ) (y : ℤ × B) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ) : ℝ :=
  ∑ z ∈ Z, e z * max (ε * ip M (dd χ z) (ll χ ω y)) 0

/-- Definition 4.5: the set `X_s` for the clusters `C` (listed by `a`) and `D` (listed by `a'`). -/
def Xs (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a a' : B → B →₀ ℝ) (s : ℤ) (x : ℤ × B) : Prop :=
  Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order - 1 ∧ (∀ y, Lif χ a y → s ≤ y.1 → y.1 ≤ s + χ.order + 1 → ip M (dd χ x) (ll χ ω y) ≤ 0) ∧
    ∀ y, Lif χ a' y → s ≤ y.1 → y.1 ≤ s + χ.order + 1 → 0 ≤ ip M (dd χ x) (ll χ ω y)

/-- The cone `K_s` spanned by the roots `d_x`, `x ∈ X_s`. -/
def Ks (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a a' : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : Prop :=
  ∃ c : ℤ × B → ℝ, (∀ x, 0 ≤ c x) ∧ (∀ x, c x ≠ 0 → Xs χ ω a a' s x) ∧ v = ∑ x ∈ Win χ s, c x • dd χ x

open Classical in
/-- The operator `Up` from the time `s` to the time `s + 1`, as a map of `V`: `v ↦ v + ∑ ⟨v, l_{b⁺}⟩ d_b` over the lifts `b` of `D` at the time `s`. -/
noncomputable def upV (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  v + ∑ j, if Lif χ a' (s, j) then ip M v (ll χ ω (s + 2, j)) • dd χ (s, j) else 0

open Classical in
/-- The operator `Dn` from the time `s` to the time `s - 1`, as a map of `V`: `v ↦ v - ∑ ⟨v, l_a⟩ d_a` over the lifts `a` of `C` at the time `s - 1`. -/
noncomputable def dnV (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  v - ∑ j, if Lif χ a (s - 1, j) then ip M v (ll χ ω (s - 1, j)) • dd χ (s - 1, j) else 0

end Defs

/-- A canonical decomposition is unique.

Source: fan paper, Lemma 4.1, the uniqueness that the lemma uses.

Hand proof: Let Z and Z' be two canonical decompositions of v, and use induction on |Z| + |Z'|. Take a place a in the union with the latest time. If a
is in Z, then the pairing of v with l_a is the coefficient of a, because all roots at earlier or equal times have the pairing 0 with l_a except d_a
itself. So this pairing is positive. If a were not in Z', then the same pairing computed in Z' would be <= 0. So a is in both, with the same
coefficient. Remove this term from both and continue.

Fidelity: The printed Lemma 4.1 also has the existence and the bounds for the times. They are in the first part of this file's theorem. Uniqueness
needs no assumption that v is nonnegative. The parameter is m = 1. -/
def UNIQUE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (v : B →₀ ℝ) (Z Z' : Finset (ℤ × B)) (e e' : ℤ × B → ℝ),
      Can χ ω s v Z e → Can χ ω s v Z' e' → Z = Z' ∧ ∀ z ∈ Z, e z = e' z

/-- Lemma 4.2: `N_y` and `N*_y` are sublinear on the cone of the vectors that are `≥ 0` in frame `s`.

Source: fan paper, Lemma 4.2.

Hand proof: Homogeneity: for r > 0, the decomposition of v with its coefficients multiplied by r is a canonical decomposition of r v, and it is the
only one. For r = 0 the empty decomposition is the only one. So N(r v) = r N(v).

Subadditivity: let u(z) = max(e <d_z, l_y>, 0) with e = 1 or e = -1, so N(v) is the sum of the coefficients times u. At each time all values <d_z,
l_y> have one sign, so in the window the mesh sums of u, that is, u(z) + u(z+) minus the sum of the values at the neighbours between them, are
nonnegative. So there is a linear form q on V with q(d_z) = u(z) for the roots of the canonical decomposition of v + v' and q(d_z) <= u(z) for all
roots in the window. Then N(v + v') = q(v + v') = q(v) + q(v') <= N(v) + N(v').

The formal route differs from the printed one. The printed proof shows convexity across each wall; the formal proof uses the linear form q.

Fidelity: The range is s+1 <= t_y <= s+h+1, as printed. The statement takes canonical decompositions of the vectors as given; they exist by the first
part of the theorem. The functions N and N* are the two signs e = 1 and e = -1. The parameter is m = 1. -/
def SUBLINEAR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (y : ℤ × B), Pl χ y → s + 1 ≤ y.1 → y.1 ≤ s + χ.order + 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∀ (v : B →₀ ℝ) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), Nonneg χ ω s v → Can χ ω s v Z e →
        (∀ (r : ℝ) (Z₁ : Finset (ℤ × B)) (e₁ : ℤ × B → ℝ), 0 ≤ r → Can χ ω s (r • v) Z₁ e₁ → Nn χ ω ε y Z₁ e₁ = r * Nn χ ω ε y Z e) ∧
        ∀ (v' : B →₀ ℝ) (Z' : Finset (ℤ × B)) (e' : ℤ × B → ℝ), Nonneg χ ω s v' → Can χ ω s v' Z' e' →
          ∀ (Z₂ : Finset (ℤ × B)) (e₂ : ℤ × B → ℝ), Can χ ω s (v + v') Z₂ e₂ → Nn χ ω ε y Z₂ e₂ ≤ Nn χ ω ε y Z e + Nn χ ω ε y Z' e'

/-- Lemma 4.4 for the maps `upV`, `dnV` of `V`: the coordinates in the next and in the previous frame.

Source: not printed in the present papers; a numbered lemma of an earlier version, and a step towards Proposition 4.7 of the fan paper.

Hand proof: Each map subtracts from v a sum of roots of lifts of the cluster at one time, each with the coefficient that is the coordinate of v at it.
So the claim is about the pairings of these roots with l_y. For y at the next time, resp. at the time s for the map in the other direction, the
pairing is 0, so the coordinate does not change. For the places at the time of the removed roots, and for their next places, the pairing is 1 or -1
for y equal to the place of the root and 0 for the other places of the same time. So the coordinate becomes 0 at the lifts of the cluster and does not
change at the other places.

Fidelity: The formula is for the two maps on V, with m = 1, for every vector v. It has no counterpart in the present text of the papers. -/
def COORD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a : B → B →₀ ℝ, Lists χ a → ∀ (s : ℤ) (v : B →₀ ℝ),
      (∀ y, Pl χ y → (y.1 = s + 1 → ip M (upV χ ω a s v) (ll χ ω y) = ip M v (ll χ ω y)) ∧
        (y.1 = s → (Lif χ a y → ip M (upV χ ω a s v) (ll χ ω (y.1 + 2, y.2)) = 0) ∧
          (¬ Lif χ a y → ip M (upV χ ω a s v) (ll χ ω (y.1 + 2, y.2)) = ip M v (ll χ ω (y.1 + 2, y.2))))) ∧
      ∀ y, Pl χ y → (y.1 = s → ip M (dnV χ ω a s v) (ll χ ω y) = ip M v (ll χ ω y)) ∧
        (y.1 = s - 1 → (Lif χ a y → ip M (dnV χ ω a s v) (ll χ ω y) = 0) ∧ (¬ Lif χ a y → ip M (dnV χ ω a s v) (ll χ ω y) = ip M v (ll χ ω y)))

/-- Lemma 4.7: the ends of the window.

Source: fan paper, Lemma 4.6, part (2), for m = 1.

Hand proof: The step theorem of this library describes the image of the root of an admissible place under Up and Dn. At the first time s of the
window, the image of d_x under Up is 0; at the last time s+h-1, the image under Dn is 0. If x at the time s were not a lift of D, then the pairing of
the image of d_x under Up with l_x would be the pairing <d_x, l_x> = 1. This contradicts the image 0. So x is a lift of D.

Fidelity: Part (2) of the printed lemma, for m = 1. Parts (1) and (3) are not in this statement. -/
def ENDS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ (s : ℤ) (x : ℤ × B), Xs χ ω a a' s x →
      (x.1 = s → Lif χ a' x ∧ upV χ ω a' s (dd χ x) = 0) ∧ (x.1 = s + χ.order - 1 → dnV χ ω a s (dd χ x) = 0)

/-- Proposition 4.8: `Up K_s ⊂ K_{s+1}` and `Dn K_s ⊂ K_{s-1}`.

Source: fan paper, Proposition 4.7, part (1), for m = 1.

Hand proof: The cone K_s consists of the combinations with nonnegative coefficients of the roots d_x for the places x in X_s. Apply Up to one root
d_x. By the step theorem of this library, the image is 0 or a combination, with nonnegative coefficients, of roots of admissible places of the frame
s+1. So it is in K_(s+1). In the same way the image under Dn is in K_(s-1). Both maps are linear and the cones are closed under sums and nonnegative
multiples, so the claim holds for the whole cone.

Fidelity: Part (1) of the printed proposition for m = 1. The exact times and labels that occur, parts (2) and (3), are not in this statement. -/
def CONES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ (s : ℤ) (v : B →₀ ℝ), Ks χ ω a a' s v →
      Ks χ ω a a' (s + 1) (upV χ ω a' s v) ∧ Ks χ ω a a' (s - 1) (dnV χ ω a s v)

/-- Proposition 4.14: `W_{s+1}(Up v) + W_{s-1}(Dn v) ≤ 2 cos(π/(h+1)) W_s(v)` for `v ∈ K_s`.

Source: not printed in the present papers; a numbered proposition of an earlier version. It is the inequality for the weight function that gives the
bound of the eigenvalues in Theorem 4.10 of the fan paper.

Hand proof: The function W_s(v) is the least total weight of the expressions of v by the roots of X_s with nonnegative coefficients. The weight of a
root at a place (t, i) is p_i times a sine with the angle pi/(h+1) that depends on t - s, and p is a positive eigenvector of the matrix Gamma for the
eigenvalue 2 cos(pi/h). Take an expression of v of least weight. Let v+ be the sum of its terms without the time s, and v- the sum without the time
s+h-1. The coordinates show that v+ - Up v and v- - Dn v are nonnegative in the next and in the previous frame. The weight functions are monotone
there, so W(Up v) <= W(v+) and W(Dn v) <= W(v-). The sine satisfies f(k-1) + f(k+1) = 2 cos(pi/(h+1)) f(k) and is 0 at the two ends. So the weights of
the terms of v+ and v- add up to 2 cos(pi/(h+1)) times the weight of the expression, term by term. This is the claim.

Fidelity: m = 1 only. The present text of the papers proves the bound of the eigenvalues with a row vector for matrices with nonnegative entries and
does not print this inequality. -/
def CONTRACT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ p : B → ℝ, (∀ i, 0 < p i) → (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p →
      ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ (s : ℤ) (v : B →₀ ℝ), Ks χ ω a a' s v →
        Wt χ p (s + 1) (upV χ ω a' s v) + Wt χ p (s - 1) (dnV χ ω a s v) ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) * Wt χ p s v

def UNIT_FANCONE : Prop := UNIQUE ∧ SUBLINEAR ∧ COORD ∧ ENDS ∧ CONES ∧ CONTRACT

end FANCONE

namespace FANCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT SGINST
open HXT41 (levIdx)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM hω in
theorem canon_T (s : ℤ) (v : B →₀ ℝ) : ∃ (T : ℤ → Finset (B →₀ ℝ)) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), SGAL.Clu (gal cs χ hM) T ∧ (∀ z ∈ Z, rt cs χ z.1 z.2 ∈ T z.1) ∧
    Fam χ ω (s - 1) Z ∧ (∀ z ∈ Z, 0 < e z) ∧ v = ∑ z ∈ Z, e z • dd χ z := by
  classical
  obtain ⟨T, hT, k, hk, he⟩ := SGINST.cov cs χ hM (s - 1) (ρ (χ.prod false) v)
  let e : ℤ × B → ℝ := fun x => k (x.1 - (s - 1)).toNat (rt cs χ x.1 x.2)
  let Z : Finset (ℤ × B) := ((Finset.Icc (s - 1) (s + χ.order)) ×ˢ Finset.univ).filter fun x => Pl χ x ∧ rt cs χ x.1 x.2 ∈ T x.1 ∧ 0 < e x
  have mZ : ∀ x, x ∈ Z ↔ (s - 1 ≤ x.1 ∧ x.1 ≤ s + χ.order) ∧ Pl χ x ∧ rt cs χ x.1 x.2 ∈ T x.1 ∧ 0 < e x := fun x => by simp [Z]
  refine ⟨T, Z, e, hT, fun z hz => ((mZ z).1 hz).2.2.1, ⟨fun x hx => ?_, fun x hx y hy hne hyx => ?_⟩, fun z hz => ((mZ z).1 hz).2.2.2, ?_⟩
  · have := (mZ x).1 hx
    exact ⟨this.2.1, this.1.1, by omega⟩
  · have hx' := (mZ x).1 hx
    have hy' := (mZ y).1 hy
    rcases lt_or_eq_of_le hyx with h | h
    · rw [ipdl cs χ hM hω hx'.2.1]
      exact hT.van y.1 x.1 _ _ hy'.2.2.1 hx'.2.2.1 h (by rw [SGINST.gal_h]; omega)
    · rw [n1e cs χ hM hω hy'.2.1 hx'.2.1 h, ite_eq_right (Ne.symm hne)]
  · have h1 : v = ρ (χ.prod false) (ρ (χ.prod false) v) := (c0c0 cs χ v).symm
    rw [h1, he, map_sum]
    simp only [map_sum, map_smul]
    rw [Finset.sum_sigma']
    symm
    have hsub : ∑ x ∈ (Finset.range ((gal cs χ hM).h + 2)).sigma (fun n => T (s - 1 + n)), k x.1 x.2 • ρ (χ.prod false) x.2 =
        ∑ x ∈ ((Finset.range ((gal cs χ hM).h + 2)).sigma (fun n => T (s - 1 + n))).filter (fun x => 0 < k x.1 x.2), k x.1 x.2 • ρ (χ.prod false) x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_
      have : k x.1 x.2 = 0 := le_antisymm (not_lt.1 fun h => hn (Finset.mem_filter.2 ⟨hx, h⟩)) (hk _ _)
      rw [this, zero_smul]
    rw [hsub]
    refine Finset.sum_bij (fun x _ => (⟨(x.1 - (s - 1)).toNat, rt cs χ x.1 x.2⟩ : (_ : ℕ) × (B →₀ ℝ))) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun y hy => ?_) (fun x hx => ?_)
    · have hx' := (mZ x).1 hx
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SGINST.gal_h]
      refine ⟨⟨by simp only; omega, ?_⟩, hx'.2.2.2⟩
      simp only
      rw [show s - 1 + ((x.1 - (s - 1)).toNat : ℤ) = x.1 by omega]; exact hx'.2.2.1
    · have hx' := (mZ x).1 hx
      have hy' := (mZ y).1 hy
      rw [Sigma.mk.injEq] at h
      exact place_eq cs χ (by omega) (eq_of_heq h.2)
    · obtain ⟨n, a⟩ := y
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SGINST.gal_h] at hy
      obtain ⟨⟨hn, ha⟩, hpos⟩ := hy
      simp only at hn ha hpos
      obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp (hT.sub _ ha)
      have e1 : (s - 1 + (n : ℤ) - (s - 1)).toNat = n := by omega
      refine ⟨(s - 1 + n, i), (mZ _).2 ⟨⟨by simp only; omega, by simp only; omega⟩, hi, ha, by simp only [e, e1]; exact hpos⟩, by simp only [e1]⟩
    · simp only [e]; rw [dd_rt]

include hω in
/-- The pairing of a vector with `l_y` in the moved frame. -/
theorem ipv {y : ℤ × B} (hy : Pl χ y) (v : B →₀ ℝ) : ip M v (ll χ ω y) = (gal cs χ hM).B ((gal cs χ hM).X (rt cs χ y.1 y.2)) (ρ (χ.prod false) v) := by
  rw [ll_xv cs χ hω hy]
  conv_lhs => rw [← c0c0 cs χ v]
  rw [ip_rep, ip_symm]; rfl

include hω in
theorem ipv2 {y : ℤ × B} (hy : Pl χ y) (v : B →₀ ℝ) : ip M v (ll χ ω (y.1 + 2, y.2)) = (gal cs χ hM).B ((gal cs χ hM).c ((gal cs χ hM).X (rt cs χ y.1 y.2))) (ρ (χ.prod false) v) := by
  rw [ipv cs χ hM hω (pl_2 cs χ hy), ← (gal cs χ hM).cX]
  rw [SGINST.rt_two]; rfl

theorem fam_mono {s : ℤ} {Z Z' : Finset (ℤ × B)} (hZ : Fam χ ω s Z) (h : Z' ⊆ Z) : Fam χ ω s Z' :=
  ⟨fun x hx => hZ.1 x (h hx), fun x hx y hy => hZ.2 x (h hx) y (h hy)⟩

include hM hω in
/-- A place that is not in the family and not earlier than its members. -/
theorem late_nonpos {s : ℤ} {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hZ : Fam χ ω s Z) (he : ∀ z ∈ Z, 0 < e z) {a : ℤ × B} (ha : Pl χ a) (h1 : a.1 ≤ s + χ.order + 1)
    (hl : ∀ z ∈ Z, z.1 ≤ a.1) (hn : a ∉ Z) : ip M (∑ z ∈ Z, e z • dd χ z) (ll χ ω a) ≤ 0 := by
  rw [ip_sum]
  refine Finset.sum_nonpos fun z hz => ?_
  rw [ip_smul]
  refine mul_nonpos_of_nonneg_of_nonpos (he z hz).le ?_
  obtain ⟨p1, p2, p3⟩ := hZ.1 z hz
  rcases (hl z hz).eq_or_lt with h | h
  · rw [n1e cs χ hM hω p1 ha h, ite_eq_right (by rintro rfl; exact hn hz)]
  · exact n2 cs χ hM hω p1 ha (by omega) (by omega)

include hM hω in
theorem uniq {s : ℤ} : ∀ (n : ℕ) (v : B →₀ ℝ) (Z Z' : Finset (ℤ × B)) (e e' : ℤ × B → ℝ), Z.card + Z'.card ≤ n → Can χ ω s v Z e → Can χ ω s v Z' e' →
    Z = Z' ∧ ∀ z ∈ Z, e z = e' z := by
  classical
  intro n
  induction n with
  | zero =>
    intro v Z Z' e e' hn _ _
    have h1 : Z = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 : Z' = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h1 h2; exact ⟨rfl, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  | succ n ih =>
    intro v Z Z' e e' hn hc hc'
    rcases (Z ∪ Z').eq_empty_or_nonempty with h0 | h0
    · rw [Finset.union_eq_empty] at h0
      obtain ⟨rfl, rfl⟩ := h0; exact ⟨rfl, fun z hz => absurd hz (Finset.notMem_empty z)⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Z ∪ Z') (fun z => z.1) h0
    have l1 : ∀ z ∈ Z, z.1 ≤ a.1 := fun z hz => hmax z (Finset.mem_union_left _ hz)
    have l2 : ∀ z ∈ Z', z.1 ≤ a.1 := fun z hz => hmax z (Finset.mem_union_right _ hz)
    have aux : ∀ (Y Y' : Finset (ℤ × B)) (f f' : ℤ × B → ℝ), Can χ ω s v Y f → Can χ ω s v Y' f' → (∀ z ∈ Y, z.1 ≤ a.1) → (∀ z ∈ Y', z.1 ≤ a.1) → a ∈ Y → a ∈ Y' := by
      intro Y Y' f f' h h' m1 m2 hY
      by_contra hY'
      have e1 := tri1 cs χ hM hω h.1 f h.2.2 hY (fun z hz hlt => absurd (m1 z hz) (not_le.2 hlt))
      have e2 := late_nonpos cs χ hM hω h'.1 h'.2.1 (h.1.1 a hY).1 (h.1.1 a hY).2.2 m2 hY'
      rw [← h'.2.2, ← e1] at e2
      exact absurd (h.2.1 a hY) (not_lt.2 e2)
    have a1 : a ∈ Z := by
      rcases Finset.mem_union.1 ha with h | h
      · exact h
      · exact aux Z' Z e' e hc' hc l2 l1 h
    have a2 : a ∈ Z' := aux Z Z' e e' hc hc' l1 l2 a1
    have e1 := tri1 cs χ hM hω hc.1 e hc.2.2 a1 (fun z hz hlt => absurd (l1 z hz) (not_le.2 hlt))
    have e2 := tri1 cs χ hM hω hc'.1 e' hc'.2.2 a2 (fun z hz hlt => absurd (l2 z hz) (not_le.2 hlt))
    have c1 := Finset.card_erase_add_one a1
    have c2 := Finset.card_erase_add_one a2
    have er : ∀ (Y : Finset (ℤ × B)) (f : ℤ × B → ℝ), Can χ ω s v Y f → a ∈ Y → Can χ ω s (v - f a • dd χ a) (Y.erase a) f := fun Y f h hY =>
      ⟨fam_mono cs χ h.1 (Finset.erase_subset _ _), fun z hz => h.2.1 z (Finset.mem_of_mem_erase hz), by
        rw [h.2.2, ← Finset.add_sum_erase Y (fun z => f z • dd χ z) hY]; simp⟩
    have h2 := er Z' e' hc' a2
    rw [e2.trans e1.symm] at h2
    obtain ⟨r1, r2⟩ := ih _ _ _ e e' (by omega) (er Z e hc a1) h2
    refine ⟨by rw [← Finset.insert_erase a1, r1, Finset.insert_erase a2], fun z hz => ?_⟩
    by_cases hza : z = a
    · rw [hza, e1, e2]
    · exact r2 z (Finset.mem_erase.2 ⟨hza, hz⟩)

theorem unique : UNIQUE := fun B W _ _ M _ _ cs hM χ ω hω s v Z Z' e e' h h' => uniq cs χ hM hω _ v Z Z' e e' le_rfl h h'

include hM hω in
/-- The linear form of a canonical decomposition for a function with nonnegative slacks. -/
theorem canon_fun {s : ℤ} {v : B →₀ ℝ} {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hc : Can χ ω s v Z e) {u : ℤ → (B →₀ ℝ) → ℝ} (hu : (gal cs χ hM).Slack s u) :
    ∃ q : (B →₀ ℝ) →ₗ[ℝ] ℝ, q v = ∑ z ∈ Z, e z * u z.1 (rt cs χ z.1 z.2) ∧ ∀ x, Pl χ x → s - 1 ≤ x.1 → x.1 ≤ s + χ.order → q (dd χ x) ≤ u x.1 (rt cs χ x.1 x.2) := by
  obtain ⟨T, Z', e', hT, hTZ, h1, h2, h3⟩ := canon_T cs χ hM hω s v
  obtain ⟨rfl, he⟩ := unique B W M cs hM χ ω hω s v Z Z' e e' hc ⟨h1, h2, h3⟩
  have hk : ∀ x, ρ (χ.prod false) (dd χ x) = rt cs χ x.1 x.2 := fun x => by rw [dd_rt, c0c0]
  refine ⟨((gal cs χ hM).pf T (s - 1) u).comp (ρ (χ.prod false)), ?_, fun x hx g1 g2 => ?_⟩
  · conv_lhs => rw [hc.2.2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [map_smul, smul_eq_mul, LinearMap.comp_apply, hk]
    obtain ⟨p1, p2, p3⟩ := h1.1 z hz
    have e0 : s - 1 + ((z.1 - (s - 1)).toNat : ℤ) = z.1 := by omega
    have := SGAL.Gal.pf_mem hT (s - 1) u (n0 := (z.1 - (s - 1)).toNat) (by rw [SGINST.gal_h]; omega) (j := rt cs χ z.1 z.2) (by rw [e0]; exact hTZ z hz)
    rw [this, e0]
  · rw [LinearMap.comp_apply, hk]
    exact SGAL.Gal.pf_le hT s hu g1 (by rw [SGINST.gal_h]; exact g2) (mem_fr cs χ hM hx)

include hM hω in
theorem slack_N {s : ℤ} {y : ℤ × B} (hy : Pl χ y) (h1 : s + 1 ≤ y.1) (h2 : y.1 ≤ s + χ.order + 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (gal cs χ hM).Slack s (fun _ a => max 0 ((ε • (gal cs χ hM).B ((gal cs χ hM).X (rt cs χ y.1 y.2))) a)) := by
  refine SGAL.Gal.clip_slack _ fun s' g1 g2 => ?_
  have := SGAL.Gal.level_sign (mem_fr cs χ hM hy) (t := s) (by omega) (by rw [SGINST.gal_h]; omega) s' g1 g2
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rcases hε with rfl | rfl
  · simpa using this
  · rcases this with h | h
    · right; intro b hb; linarith [h b hb]
    · left; intro b hb; linarith [h b hb]

include hω in
theorem u_eq {y : ℤ × B} (hy : Pl χ y) (ε : ℝ) (z : ℤ × B) :
    max 0 ((ε • (gal cs χ hM).B ((gal cs χ hM).X (rt cs χ y.1 y.2))) (rt cs χ z.1 z.2)) = max (ε * ip M (dd χ z) (ll χ ω y)) 0 := by
  rw [ipdl cs χ hM hω hy, max_comm]; rfl

theorem sublinear : SUBLINEAR := by
  intro B W _ _ M _ _ cs hM χ ω hω s y hy h1 h2 ε hε v Z e hv hc
  have hs := slack_N cs χ hM hω hy h1 h2 hε
  have hu := u_eq cs χ hM hω hy ε
  refine ⟨fun r Z₁ e₁ hr h₁ => ?_, fun v' Z' e' hv' hc' Z₂ e₂ h₂ => ?_⟩
  · rcases hr.eq_or_lt with rfl | hr
    · have h0 : Can χ ω s ((0 : ℝ) • v) ∅ e := ⟨fam_mono cs χ hc.1 (Finset.empty_subset _), fun z hz => absurd hz (Finset.notMem_empty z), by simp⟩
      obtain ⟨rfl, -⟩ := unique B W M cs hM χ ω hω s _ _ _ _ _ h₁ h0
      simp [Nn]
    · have h0 : Can χ ω s (r • v) Z (fun z => r * e z) := ⟨hc.1, fun z hz => mul_pos hr (hc.2.1 z hz), by
        rw [hc.2.2, Finset.smul_sum]; exact Finset.sum_congr rfl fun z _ => smul_smul _ _ _⟩
      obtain ⟨rfl, he⟩ := unique B W M cs hM χ ω hω s _ _ _ _ _ h₁ h0
      unfold Nn; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z hz => by rw [he z hz, mul_assoc]
  · obtain ⟨q, q1, q2⟩ := canon_fun cs χ hM hω h₂ hs
    have key : ∀ (v : B →₀ ℝ) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), Can χ ω s v Z e → q v ≤ Nn χ ω ε y Z e := by
      intro v Z e hc
      rw [hc.2.2, map_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [map_smul, smul_eq_mul]
      obtain ⟨p1, p2, p3⟩ := hc.1.1 z hz
      refine mul_le_mul_of_nonneg_left ?_ (hc.2.1 z hz).le
      have := q2 z p1 p2 (by omega)
      rwa [hu] at this
    have e0 : Nn χ ω ε y Z₂ e₂ = q (v + v') := by
      rw [q1]; unfold Nn; exact Finset.sum_congr rfl fun z _ => by rw [hu]
    rw [e0, map_add]
    exact add_le_add (key v Z e hc) (key v' Z' e' hc')

/-- The lifts of the labels listed by `a`, in the moved frame. -/
noncomputable abbrev CC (a : B → B →₀ ℝ) : ℤ → Finset (B →₀ ℝ) := SGAL.CL (deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ))

theorem clu {a : B → B →₀ ℝ} (ha : Lists χ a) : SGAL.Clu (gal cs χ hM) (CC cs χ hM a) := by
  obtain ⟨Γ, hP, -⟩ := pr cs χ hM ha ha
  exact SGAL.Gal.clu_CL (deck cs χ hM) hP.hA

theorem kd (x : ℤ × B) : ρ (χ.prod false) (dd χ x) = rt cs χ x.1 x.2 := by rw [dd_rt, c0c0]

theorem mem_lif {a : B → B →₀ ℝ} (ha : Lists χ a) (x : ℤ × B) : Lif χ a x ↔ Pl χ x ∧ rt cs χ x.1 x.2 ∈ CC cs χ hM a x.1 := by
  obtain ⟨Γ, hP, -⟩ := pr cs χ hM ha ha
  refine and_congr Iff.rfl ?_
  rw [hP.memA]
  refine exists_congr fun i => exists_congr fun m => and_congr Iff.rfl ?_
  rw [dd_rt]
  constructor
  · intro h; exact F16.Glue.geometricRepresentation_apply_injective cs _ h
  · intro h; rw [h]; rfl

theorem CC_eq {a : B → B →₀ ℝ} (ha : Lists χ a) (t : ℤ) [DecidablePred fun j : B => Lif χ a (t, j)] :
    CC cs χ hM a t = (Finset.univ.filter fun j => Lif χ a (t, j)).image (fun j => rt cs χ t j) := by
  ext v
  rw [Finset.mem_image]
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp ((clu cs χ hM ha).sub _ hv)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_lif cs χ hM ha (t, i)).2 ⟨hi, hv⟩⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ((mem_lif cs χ hM ha (t, i)).1 (Finset.mem_filter.1 hi).2).2

include hω in
theorem up_eq {a : B → B →₀ ℝ} (ha : Lists χ a) (s : ℤ) (v : B →₀ ℝ) : upV χ ω a s v = ρ (χ.prod false) ((gal cs χ hM).pd (CC cs χ hM a) s (ρ (χ.prod false) v)) := by
  classical
  rw [SGAL.Gal.pd_apply, map_add, c0c0, CC_eq cs χ hM ha s, Finset.sum_image (fun i _ j _ h => SGINST.rt_inj cs χ s h), Finset.sum_filter, map_sum]
  unfold upV
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Lif χ a (s, j)
  · rw [ite_eq_left h, ite_eq_left h, map_smul, ipv2 cs χ hM hω (y := (s, j)) h.1, dd_rt]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

include hω in
theorem dn_eq {a : B → B →₀ ℝ} (ha : Lists χ a) (s : ℤ) (v : B →₀ ℝ) : dnV χ ω a s v = ρ (χ.prod false) ((gal cs χ hM).pc (CC cs χ hM a) (s - 1) (ρ (χ.prod false) v)) := by
  classical
  rw [SGAL.Gal.pc_apply, map_sub, c0c0, CC_eq cs χ hM ha (s - 1), Finset.sum_image (fun i _ j _ h => SGINST.rt_inj cs χ _ h), Finset.sum_filter, map_sum]
  unfold dnV
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Lif χ a (s - 1, j)
  · rw [ite_eq_left h, ite_eq_left h, map_smul, ipv cs χ hM hω (y := (s - 1, j)) h.1, dd_rt]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem coord : COORD := by
  intro B W _ _ M _ _ cs hM χ ω hω a ha s v
  classical
  refine ⟨fun y hy => ⟨fun h => ?_, fun h => ?_⟩, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold upV
    rw [ip_add, ip_sum, Finset.sum_eq_zero, add_zero]
    intro j _
    split_ifs with hj
    · rw [ip_smul, n3 cs χ hM hω hj.1 hy (Or.inl (by simp only; omega)), mul_zero]
    · unfold ip; simp
  · have e : ip M (upV χ ω a s v) (ll χ ω (y.1 + 2, y.2)) = ip M v (ll χ ω (y.1 + 2, y.2)) + if Lif χ a y then -ip M v (ll χ ω (y.1 + 2, y.2)) else 0 := by
      unfold upV
      rw [ip_add, ip_sum, Finset.sum_eq_single y.2]
      · rw [show (s, y.2) = y from Prod.ext h.symm rfl, ← h]
        split_ifs with hj
        · rw [ip_smul, n4b cs χ hM hω hy hy, n1e cs χ hM hω hy hy rfl, ite_eq_left rfl]; ring
        · unfold ip; simp
      · intro j _ hne
        split_ifs with hj
        · rw [ip_smul, n4b cs χ hM hω hj.1 hy, n1e cs χ hM hω hy hj.1 h, ite_eq_right (fun h' => hne (by rw [h'])), neg_zero, mul_zero]
        · unfold ip; simp
      · intro h'; exact absurd (Finset.mem_univ _) h'
    exact ⟨fun h' => by rw [e, ite_eq_left h', add_neg_cancel], fun h' => by rw [e, ite_eq_right h', add_zero]⟩
  · unfold dnV
    rw [ip_sub, ip_sum, Finset.sum_eq_zero, sub_zero]
    intro j _
    split_ifs with hj
    · rw [ip_smul, n3 cs χ hM hω hj.1 hy (Or.inl (by simp only; omega)), mul_zero]
    · unfold ip; simp
  · have e : ip M (dnV χ ω a s v) (ll χ ω y) = ip M v (ll χ ω y) - if Lif χ a y then ip M v (ll χ ω y) else 0 := by
      unfold dnV
      rw [ip_sub, ip_sum, Finset.sum_eq_single y.2]
      · rw [show (s - 1, y.2) = y from Prod.ext h.symm rfl]
        split_ifs with hj
        · rw [ip_smul, n1e cs χ hM hω hy hy rfl, ite_eq_left rfl, mul_one]
        · unfold ip; simp
      · intro j _ hne
        split_ifs with hj
        · rw [ip_smul, n1e cs χ hM hω hj.1 hy h.symm, ite_eq_right (fun h' => hne (by rw [← h'])), mul_zero]
        · unfold ip; simp
      · intro h'; exact absurd (Finset.mem_univ _) h'
    exact ⟨fun h' => by rw [e, ite_eq_left h', sub_self], fun h' => by rw [e, ite_eq_right h', sub_zero]⟩

include hω in
theorem adm_iff {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (s : ℤ) (x : ℤ × B) :
    Xs χ ω a a' s x ↔ (Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order - 1) ∧ (gal cs χ hM).Adm (CC cs χ hM a) (CC cs χ hM a') s (rt cs χ x.1 x.2) := by
  have key : ∀ {b : B → B →₀ ℝ} (hb : Lists χ b) (P : ℝ → Prop), (∀ y, Lif χ b y → s ≤ y.1 → y.1 ≤ s + χ.order + 1 → P (ip M (dd χ x) (ll χ ω y))) ↔
      ∀ t : ℤ, s ≤ t → t < s + ((gal cs χ hM).h + 2) → ∀ v ∈ CC cs χ hM b t, P ((gal cs χ hM).B ((gal cs χ hM).X v) (rt cs χ x.1 x.2)) := by
    intro b hb P
    constructor
    · intro h t h1 h2 v hv
      obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp ((clu cs χ hM hb).sub _ hv)
      have := h (t, i) ((mem_lif cs χ hM hb _).2 ⟨hi, hv⟩) h1 (by rw [SGINST.gal_h] at h2; simp only; omega)
      rwa [ipdl cs χ hM hω (y := (t, i)) hi] at this
    · intro h y hy h1 h2
      rw [ipdl cs χ hM hω hy.1]
      exact h y.1 h1 (by rw [SGINST.gal_h]; omega) _ ((mem_lif cs χ hM hb y).1 hy).2
  unfold Xs SGAL.Gal.Adm
  rw [key ha (fun r => r ≤ 0), key ha' (fun r => 0 ≤ r)]
  tauto

section Cone
variable {a a' : B → B →₀ ℝ}

theorem K_zero (s : ℤ) : Ks χ ω a a' s 0 := ⟨fun _ => 0, fun _ => le_rfl, fun x h => absurd rfl h, by simp⟩

theorem K_add {s : ℤ} {v v' : B →₀ ℝ} (h : Ks χ ω a a' s v) (h' : Ks χ ω a a' s v') : Ks χ ω a a' s (v + v') := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  obtain ⟨c', h1', h2', rfl⟩ := h'
  refine ⟨fun x => c x + c' x, fun x => add_nonneg (h1 x) (h1' x), fun x hx => ?_, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (add_smul _ _ _).symm⟩
  by_cases hc : c x = 0
  · exact h2' x fun h => hx (by simp only [hc, h, add_zero])
  · exact h2 x hc

theorem K_smul {s : ℤ} {v : B →₀ ℝ} (h : Ks χ ω a a' s v) {r : ℝ} (hr : 0 ≤ r) : Ks χ ω a a' s (r • v) := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  exact ⟨fun x => r * c x, fun x => mul_nonneg hr (h1 x), fun x hx => h2 x fun h => hx (by simp only [h, mul_zero]),
    by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _⟩

theorem K_sum {s : ℤ} {ι : Type*} (S : Finset ι) (v : ι → B →₀ ℝ) (h : ∀ i ∈ S, Ks χ ω a a' s (v i)) : Ks χ ω a a' s (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using K_zero cs χ s
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact K_add cs χ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem K_root {s : ℤ} {x : ℤ × B} (hx : Xs χ ω a a' s x) : Ks χ ω a a' s (dd χ x) := by
  classical
  refine ⟨fun y => if y = x then 1 else 0, fun y => by beta_reduce; split_ifs <;> norm_num, fun y hy => ?_, ?_⟩
  · have : y = x := by by_contra h; exact hy (ite_eq_right h)
    rw [this]; exact hx
  · simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' (Win χ s) x, ite_eq_left ((mem_Win cs χ).2 ⟨hx.1, hx.2.1, hx.2.2.1⟩)]

include hω in
theorem K_pieces (ha : Lists χ a) (ha' : Lists χ a') {s : ℤ} {v : B →₀ ℝ} {w : ℝ} {f : ℤ → (B →₀ ℝ) → ℝ}
    (h : (gal cs χ hM).Pieces (CC cs χ hM a) (CC cs χ hM a') f s v w) : Ks χ ω a a' s (ρ (χ.prod false) v) := by
  obtain ⟨T, hT, k, hk, hadm, rfl, -⟩ := h
  rw [map_sum]
  refine K_sum cs χ _ _ fun n hn => ?_
  rw [map_sum]
  refine K_sum cs χ _ _ fun b hb => ?_
  rw [map_smul]
  rcases (hk n b).eq_or_lt with h0 | h0
  · rw [← h0, zero_smul]; exact K_zero cs χ s
  have hn' : n < χ.order := Finset.mem_range.1 hn
  obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp (hT n hb)
  refine K_smul cs χ ?_ h0.le
  have := K_root cs χ ((adm_iff cs χ hM hω ha ha' s (s + n, i)).2 ⟨⟨hi, by simp only; omega, by simp only; omega⟩, hadm n hn' _ hb h0⟩)
  rwa [dd_rt] at this

theorem slack0 (s : ℤ) : (gal cs χ hM).Slack s (fun _ _ => 0) := fun _ _ _ _ _ => by simp

include hM hω in
theorem fw (ha : Lists χ a) (ha' : Lists χ a') {s : ℤ} {x : ℤ × B} (hx : Xs χ ω a a' s x) :
    (x.1 = s → upV χ ω a' s (dd χ x) = 0) ∧ Ks χ ω a a' (s + 1) (upV χ ω a' s (dd χ x)) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (adm_iff cs χ hM hω ha ha' s x).1 hx
  rw [up_eq cs χ hM hω ha', kd]
  rcases SGAL.Gal.step_forw (SGINST.cov cs χ hM) (clu cs χ hM ha) (clu cs χ hM ha') (f := fun _ _ => 0) (slack0 cs χ hM _) (fun _ _ => rfl) h2 (by rw [SGINST.gal_h]; omega)
    (mem_fr cs χ hM h1) h4 with ⟨e, h⟩ | ⟨e, h⟩
  · rw [h, map_zero]; exact ⟨fun _ => rfl, K_zero cs χ _⟩
  · exact ⟨fun h' => absurd h' (by omega), K_pieces cs χ hM hω ha ha' h⟩

include hM hω in
theorem bw (ha : Lists χ a) (ha' : Lists χ a') {s : ℤ} {x : ℤ × B} (hx : Xs χ ω a a' s x) :
    (x.1 = s + χ.order - 1 → dnV χ ω a s (dd χ x) = 0) ∧ Ks χ ω a a' (s - 1) (dnV χ ω a s (dd χ x)) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (adm_iff cs χ hM hω ha ha' s x).1 hx
  rw [dn_eq cs χ hM hω ha, kd]
  rcases SGAL.Gal.step_back (SGINST.cov cs χ hM) (clu cs χ hM ha) (clu cs χ hM ha') (f := fun _ _ => 0) (t := s - 1) (slack0 cs χ hM _) (fun _ _ => rfl) (s := x.1) (by omega)
    (by rw [SGINST.gal_h]; omega) (mem_fr cs χ hM h1) (by rw [sub_add_cancel]; exact h4) with ⟨e, h⟩ | ⟨e, h⟩
  · rw [h, map_zero]; exact ⟨fun _ => rfl, K_zero cs χ _⟩
  · exact ⟨fun h' => absurd h' (by rw [SGINST.gal_h] at e; omega), K_pieces cs χ hM hω ha ha' h⟩
end Cone

theorem ends : ENDS := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' ha ha' s x hx
  refine ⟨fun h => ⟨?_, (fw cs χ hM hω ha ha' hx).1 h⟩, (bw cs χ hM hω ha ha' hx).1⟩
  have h0 := (fw cs χ hM hω ha ha' hx).1 h
  by_contra hn
  have h1 : ip M (upV χ ω a' s (dd χ x)) (ll χ ω x) = ip M 0 (ll χ ω x) := congrArg (fun v => ip M v (ll χ ω x)) h0
  classical
  unfold upV at h1
  rw [ip_add, ip_sum, Finset.sum_eq_zero, n1e cs χ hM hω hx.1 hx.1 rfl, ite_eq_left rfl] at h1
  · unfold ip at h1; simp at h1
  · intro j _
    split_ifs with hj
    · rw [ip_smul, n1e cs χ hM hω hj.1 hx.1 h.symm, ite_eq_right (by rintro rfl; exact hn hj), mul_zero]
    · unfold ip; simp

theorem cones : CONES := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' ha ha' s v hv
  obtain ⟨c, h1, h2, rfl⟩ := hv
  rw [up_eq cs χ hM hω ha', dn_eq cs χ hM hω ha]
  simp only [map_sum, map_smul]
  constructor
  · refine K_sum cs χ _ _ fun x _ => ?_
    by_cases hc : c x = 0
    · rw [hc, zero_smul]; exact K_zero cs χ _
    · have := (fw cs χ hM hω ha ha' (h2 x hc)).2
      rw [up_eq cs χ hM hω ha'] at this
      exact K_smul cs χ this (h1 x)
  · refine K_sum cs χ _ _ fun x _ => ?_
    by_cases hc : c x = 0
    · rw [hc, zero_smul]; exact K_zero cs χ _
    · have := (bw cs χ hM hω ha ha' (h2 x hc)).2
      rw [dn_eq cs χ hM hω ha] at this
      exact K_smul cs χ this (h1 x)

include hM hω in
theorem nn_root {s : ℤ} {x : ℤ × B} (hx : x ∈ Win χ s) : Nonneg χ ω s (dd χ x) := by
  obtain ⟨h1, h2, h3⟩ := (mem_Win cs χ).1 hx
  rw [nonneg_iff cs χ hω]
  rintro y hy (h | h)
  · exact n1 cs χ hM hω h1 hy (by omega) (by omega)
  · by_cases e : x.1 = s
    · rw [n3 cs χ hM hω h1 hy (Or.inl (by omega))]
    · exact n1 cs χ hM hω h1 hy (by omega) (by omega)

theorem nn_sum {s : ℤ} (S : Finset (ℤ × B)) (c : ℤ × B → ℝ) (hc : ∀ x, 0 ≤ c x) (h : ∀ x ∈ S, Nonneg χ ω s (dd χ x)) : Nonneg χ ω s (∑ x ∈ S, c x • dd χ x) := by
  intro i
  rw [ip_sum]
  exact Finset.sum_nonneg fun x hx => by rw [ip_smul]; exact mul_nonneg (hc x) (h x hx i)

include hM hω in
theorem nn_K {a a' : B → B →₀ ℝ} {s : ℤ} {v : B →₀ ℝ} (h : Ks χ ω a a' s v) : Nonneg χ ω s v := by
  obtain ⟨c, h1, -, rfl⟩ := h
  exact nn_sum cs χ _ c h1 fun x hx => nn_root cs χ hM hω hx

include hM hω in
theorem nh {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h : x.1 - y.1 = χ.order) : ip M (dd χ x) (ll χ ω y) ≤ 0 := by
  obtain ⟨st, hst⟩ := ex_st cs
  have h1 := pl_hb cs χ hM hst (t := x.1) (i := x.2) hx
  have h2 := dd_h cs χ hM hst (x.1 - χ.order, st x.2)
  simp only [sub_add_cancel] at h2
  rw [st_inv cs hst x.2] at h2
  have h3 : dd χ x = -dd χ (x.1 - χ.order, st x.2) := h2
  rw [h3, ip_neg, n1e cs χ hM hω h1 hy (by simp only; omega)]
  split_ifs <;> norm_num

theorem contract : CONTRACT := by
  intro B W _ _ M _ _ cs hM χ ω hω p hp hP a a' ha ha' s v hv
  classical
  obtain ⟨z1, z2, -, hrec, -, -⟩ := ratio χ.order (SGINST.two_le_order cs χ hM)
  have hnv := nn_K cs χ hM hω hv
  obtain ⟨hU, hD⟩ := cones B W M cs hM χ ω hω a a' ha ha' s v hv
  have cU := (coord B W M cs hM χ ω hω a' ha' s v).1
  have cD := (coord B W M cs hM χ ω hω a ha s v).2
  obtain ⟨c, hc, h1, h2⟩ := (least cs χ hp (exp_ex cs χ hM hω p hnv)).1
  have m1 : ∀ x, x ∈ (Win χ s).filter (fun x => s + 1 ≤ x.1) → x ∈ Win χ (s + 1) := fun x hx => by
    obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
    obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
    exact (mem_Win cs χ).2 ⟨q1, g', by omega⟩
  have m2 : ∀ x, x ∈ (Win χ s).filter (fun x => x.1 ≤ s + χ.order - 2) → x ∈ Win χ (s - 1) := fun x hx => by
    obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
    obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
    exact (mem_Win cs χ).2 ⟨q1, by omega, by omega⟩
  have s1 : v = ∑ x ∈ (Win χ s).filter (fun x => s + 1 ≤ x.1), c x • dd χ x + ∑ x ∈ (Win χ s).filter (fun x => ¬ s + 1 ≤ x.1), c x • dd χ x := by
    conv_lhs => rw [h1]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have s2 : v = ∑ x ∈ (Win χ s).filter (fun x => x.1 ≤ s + χ.order - 2), c x • dd χ x + ∑ x ∈ (Win χ s).filter (fun x => ¬ x.1 ≤ s + χ.order - 2), c x • dd χ x := by
    conv_lhs => rw [h1]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have n1' := nn_sum cs χ (ω := ω) (s := s + 1) ((Win χ s).filter (fun x => s + 1 ≤ x.1)) c hc fun x hx => nn_root cs χ hM hω (m1 x hx)
  have n2' := nn_sum cs χ (ω := ω) (s := s - 1) ((Win χ s).filter (fun x => x.1 ≤ s + χ.order - 2)) c hc fun x hx => nn_root cs χ hM hω (m2 x hx)
  set vp := ∑ x ∈ (Win χ s).filter (fun x => s + 1 ≤ x.1), c x • dd χ x with hvp
  set vm := ∑ x ∈ (Win χ s).filter (fun x => x.1 ≤ s + χ.order - 2), c x • dd χ x with hvm
  have b1 : Wt χ p (s + 1) (upV χ ω a' s v) ≤ Wt χ p (s + 1) vp := by
    refine monotone B W M cs hM χ ω hω p hp hP (s + 1) _ _ (nn_K cs χ hM hω hU) ?_
    rw [nonneg_iff cs χ hω] at n1' ⊢
    rintro y hy (h | h)
    · have z : ip M (∑ x ∈ (Win χ s).filter (fun x => ¬ s + 1 ≤ x.1), c x • dd χ x) (ll χ ω y) = 0 := ?_
      · rw [ip_sub, (cU y hy).1 h, s1, ip_add, z, add_zero, sub_self]
      rw [ip_sum]
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
      obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
      rw [ip_smul, n3 cs χ hM hω q1 hy (Or.inl (by omega)), mul_zero]
    · have hy' : Pl χ (s, y.2) := by
        by_contra hn
        exact (pl_iff cs χ (s + 1) y.2).1 (by rw [← h]; exact hy) ((pl_iff cs χ s y.2).2 hn)
      have ey : ((s, y.2).1 + 2, (s, y.2).2) = y := Prod.ext (by simp only; omega) rfl
      have h3 := (cU (s, y.2) hy').2 rfl
      rw [ey] at h3
      rw [ip_sub]
      by_cases hl : Lif χ a' (s, y.2)
      · rw [h3.1 hl, sub_zero]; exact n1' y hy (Or.inr h)
      · rw [h3.2 hl]
        conv => rhs; rw [s1]
        rw [ip_add, sub_add_cancel_left, neg_nonneg, ip_sum]
        refine Finset.sum_nonpos fun x hx => ?_
        obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
        obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
        rw [ip_smul]
        exact mul_nonpos_of_nonneg_of_nonpos (hc x) (n2 cs χ hM hω q1 hy (by omega) (by have := SGINST.two_le_order cs χ hM; omega))
  have b2 : Wt χ p (s - 1) (dnV χ ω a s v) ≤ Wt χ p (s - 1) vm := by
    refine monotone B W M cs hM χ ω hω p hp hP (s - 1) _ _ (nn_K cs χ hM hω hD) ?_
    rw [nonneg_iff cs χ hω] at n2' ⊢
    have late : ∀ x ∈ (Win χ s).filter (fun x => ¬ x.1 ≤ s + χ.order - 2), Pl χ x ∧ x.1 = s + χ.order - 1 := fun x hx => by
      obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
      obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
      exact ⟨q1, by omega⟩
    rintro y hy (h | h)
    · rw [ip_sub]
      by_cases hl : Lif χ a y
      · rw [((cD y hy).2 h).1 hl, sub_zero]; exact n2' y hy (Or.inl h)
      · rw [((cD y hy).2 h).2 hl]
        conv => rhs; rw [s2]
        rw [ip_add, sub_add_cancel_left, neg_nonneg, ip_sum]
        refine Finset.sum_nonpos fun x hx => ?_
        rw [ip_smul]
        exact mul_nonpos_of_nonneg_of_nonpos (hc x) (nh cs χ hM hω (late x hx).1 hy (by have := (late x hx).2; omega))
    · have z : ip M (∑ x ∈ (Win χ s).filter (fun x => ¬ x.1 ≤ s + χ.order - 2), c x • dd χ x) (ll χ ω y) = 0 := ?_
      · rw [ip_sub, (cD y hy).1 (by omega), s2, ip_add, z, add_zero, sub_self]
      rw [ip_sum]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [ip_smul, n3 cs χ hM hω (late x hx).1 hy (Or.inr (Or.inl (by have := (late x hx).2; omega))), mul_zero]
  have e1 := csInf_le (bdd cs χ hp (s + 1) vp) (exp_sum cs χ (p := p) (s := s + 1) _ (fun x => c x • dd χ x) _ (fun x hx => exp_smul cs χ (exp_root cs χ p (m1 x hx)) (hc x)))
  have e2 := csInf_le (bdd cs χ hp (s - 1) vm) (exp_sum cs χ (p := p) (s := s - 1) _ (fun x => c x • dd χ x) _ (fun x hx => exp_smul cs χ (exp_root cs χ p (m2 x hx)) (hc x)))
  refine (add_le_add (b1.trans e1) (b2.trans e2)).trans (le_of_eq ?_)
  rw [h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 hx
  have r1 : (if s + 1 ≤ x.1 then c x * (p x.2 * ph χ.order ((x.1 : ℝ) - ((s + 1 : ℤ) : ℝ))) else 0) = c x * (p x.2 * ph χ.order ((x.1 : ℝ) - s - 1)) := by
    split_ifs with g
    · push_cast; rw [sub_add_eq_sub_sub]
    · have : x.1 = s := by omega
      rw [this, sub_self, zero_sub, z1, mul_zero, mul_zero]
  have r2 : (if x.1 ≤ s + χ.order - 2 then c x * (p x.2 * ph χ.order ((x.1 : ℝ) - ((s - 1 : ℤ) : ℝ))) else 0) = c x * (p x.2 * ph χ.order ((x.1 : ℝ) - s + 1)) := by
    split_ifs with g
    · push_cast; rw [sub_sub_eq_add_sub, add_sub_right_comm]
    · have : x.1 = s + χ.order - 1 := by omega
      rw [this]; push_cast
      rw [show (s : ℝ) + χ.order - 1 - s + 1 = χ.order by ring, z2, mul_zero, mul_zero]
  rw [r1, r2, ← mul_add, ← mul_add, hrec]; ring

theorem unitProof_FANCONE : UNIT_FANCONE := ⟨unique, sublinear, coord, ends, cones, contract⟩

end FANCONE
