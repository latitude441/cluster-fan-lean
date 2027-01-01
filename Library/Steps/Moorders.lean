/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Mopoly
public import Library.Steps.Fanrest
public import Library.Base036.Main
public import Library.Steps.P6ju

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace MOORDERS
section Statement
open F1 F16 F74 FANCHAR Polynomial
open FANPLACE (Pl dd ll ip Fam)
open MOPOLY (MoPoly)

/-- the minimal polynomial over the rationals of `2 cos (2 π / q)`, with real coefficients -/
noncomputable def Psi (q : ℕ) : ℝ[X] := (minpoly ℚ (2 * Real.cos (2 * Real.pi / q))).map (algebraMap ℚ ℝ)

/-- the range of the orders for the Coxeter number `h` -/
def InRange (h q : ℕ) : Prop := (Odd q ∧ q ≤ h + 1) ∨ (Even q ∧ q ≤ 2 * h + 2)

/-- `Q` divides the polynomial `det(m - Mo)` of some pair of clusters -/
def DividesSome {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Q : ℝ[X]) : Prop :=
  ∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ Q ∣ P

/-- `W` is any finite irreducible Coxeter system with any two-colouring of its diagram, `h = χ.order`. `[k]_m` is `Chebyshev.S ℝ (k - 1)`.

Source. Theorem 12.3(1) to (4) and Lemma 12.4 of the paper on the doubled cluster fan.

Hand proof. Let Psi_q be the minimal polynomial of 2 cos(2 pi/q), and let [k] be the polynomial with roots 2 cos(pi
p/k), 0 < p < k. (Lemma 12.4(1)) Let x and x' be places with 2 <= t_x' - t_x <= h and <d_x, l_x'> = -1. Expand d_x +
d_x' over pairwise compatible places of the window that starts at t_x. Comparing coefficients, no place at time t_x or
at a time >= t_x' occurs. Then the pairings of each d_z with l_x' and of d_x with l_z are all of one sign and have sum
0, so each is 0: the places z are compatible with x and with x'. (Lemma 12.4(2)) So there is a cluster C that contains
the places z and x, and a cluster D that contains them and x'. The column of x' in the matrix has, up to sign, the
entry [u+1] in the row x, u = t_x' - t_x; so [u+1] divides the determinant P. The shifted pair gives in the same way
[h+1-u]. (Orders) Each zero of P has absolute value at most kappa = 2 cos(pi/(h+1)). If [k] divides P, its zero 2
cos(pi/k) gives k <= h + 1. If Psi_q divides P, its zero 2 cos(2 pi/q) for q even, or -2 cos(pi/q) for q odd, gives q
<= 2h + 2 for q even and q <= h + 1 for q odd. If only one permutation gives a nonzero product in the determinant,
then P is that product divided by det G, which is a product of polynomials [k]. (Integral case) For a crystallographic
group scale the roots by their lengths; then G and its inverse have integer entries, and P is a monic integer
polynomial. If all its zeros are real, they lie between -kappa and kappa with kappa < 2, so by Kronecker's theorem P
is a product of polynomials Psi_q, with q in the range above; conversely such a product has only real zeros. (All
orders occur) If W is crystallographic and the diagram has an edge of order 3, each k with 2 <= k <= h + 1 occurs as a
factor [k]: k = 2, h, h + 1 by explicit neighbouring places, and 3 to h - 1 by an argument with a dominant root. Psi_q
divides [k] with k = q for q odd and k = q/2 for q even, so each q in the range occurs. The zeros of Psi_q are the
numbers 2 cos(2 pi p/q) with p prime to q, so the same range holds for the values 2 cos(2 pi p/q) that are zeros of
some P.

Fidelity. Part (5) of Theorem 12.3 is not here. The polynomial [k] is the Chebyshev polynomial S_(k-1). Lemma 12.4(2)
is stated as the existence of the two clusters.
-/
def UNIT_MOORDERS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    -- (A) every W: the relation of two exchangeable roots and its two factors
    (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ x x' : ℤ × B, Pl χ x → Pl χ x' → 2 ≤ x'.1 - x.1 → x'.1 - x.1 ≤ χ.order → ip M (dd χ x) (ll χ ω x') = -1 →
      (∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), Fam χ ω x.1 Z ∧ (∀ z ∈ Z, 0 < e z) ∧ dd χ x + dd χ x' = ∑ z ∈ Z, e z • dd χ z ∧
        ∀ z ∈ Z, x.1 < z.1 ∧ z.1 < x'.1 ∧ ip M (dd χ z) (ll χ ω x') = 0 ∧ ip M (dd χ x) (ll χ ω z) = 0) ∧
      DividesSome χ (Chebyshev.S ℝ (x'.1 - x.1)) ∧ DividesSome χ (Chebyshev.S ℝ (χ.order - (x'.1 - x.1)))) ∧
    -- (A) every W: the bounds for the orders, and the window matrices with exactly one transversal
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ P : ℝ[X], MoPoly χ a a' P →
      (∀ k : ℕ, Chebyshev.S ℝ ((k : ℤ) - 1) ∣ P → k ≤ χ.order + 1) ∧ (∀ q : ℕ, 3 ≤ q → Psi q ∣ P → InRange χ.order q) ∧
      ∀ G : Matrix B B ℝ, IsWindow χ a a' G → ∀ s : Equiv.Perm B, (∀ s' : Equiv.Perm B, (∀ j, G (s' j) j ≠ 0) ↔ s' = s) → P = ∏ j, Chebyshev.S ℝ (Eab χ a a' (s j) j - 1)) ∧
    -- (B) W crystallographic: integer coefficients, and the polynomials with real roots only
    (P6V.IsCryst M → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ P : ℝ[X], MoPoly χ a a' P →
      (∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℝ) = P) ∧
      ((∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) ↔ P ∈ Submonoid.closure {Q : ℝ[X] | ∃ q : ℕ, (3 ≤ q ∧ InRange χ.order q) ∧ Q = Psi q})) ∧
    -- (C) W crystallographic with an edge of order 3: the orders that occur
    (P6V.IsCryst M → (∃ i j, M i j = 3) →
      (∀ k : ℕ, 1 ≤ k → (DividesSome χ (Chebyshev.S ℝ ((k : ℤ) - 1)) ↔ k ≤ χ.order + 1)) ∧
      (∀ q : ℕ, 3 ≤ q → (DividesSome χ (Psi q) ↔ InRange χ.order q)) ∧
      ∀ q p : ℕ, 3 ≤ q → p.Coprime q →
        ((∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ P.eval (2 * Real.cos (2 * Real.pi * p / q)) = 0) ↔ InRange χ.order q))
end Statement
end MOORDERS

/-! ### part A -/
namespace MOORDERS
section PartA
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels)

/-- a number divides a determinant if it divides each entry of a column whose row has no column of its own -/
theorem dvd_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) (j0 : n) (c : R)
    (h : ∀ r, c ∣ A r j0 ∨ ∃ j, j ≠ j0 ∧ ∀ i, i ≠ r → A i j = 0) : c ∣ A.det := by
  rw [Matrix.det_eq_sum_mul_adjugate_col A j0]
  refine Finset.dvd_sum fun r _ => ?_
  rcases h r with h | ⟨j, hj, h⟩
  · exact Dvd.dvd.mul_right h _
  · have : A.adjugate j0 r = 0 := by
      rw [Matrix.adjugate_apply]
      refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
      by_cases hi : i = r
      · subst hi; rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
      · rw [Matrix.updateRow_ne hi]; exact h i hi
    rw [this, mul_zero]; exact dvd_zero _

theorem sum_cov {ι κ E : Type*} [Fintype ι] [DecidableEq κ] [AddCommMonoid E] {c : ι → κ} (hc : Function.Injective c) {Y : Finset κ} (hY : ∀ z ∈ Y, ∃ i, c i = z) (f : κ → E) :
    ∑ i, (if c i ∈ Y then f (c i) else 0) = ∑ z ∈ Y, f z := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_image (f := f) (g := c) (fun i _ j _ h => hc h)]
  congr 1
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hz; obtain ⟨i, rfl⟩ := hY z hz; exact ⟨i, hz, rfl⟩

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
variable {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i))
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM hω in
/-- Lemma 1: the relation of two exchangeable roots -/
theorem lemma1 {x x' : ℤ × B} (hx : Pl χ x) (hx' : Pl χ x') (h2 : 2 ≤ x'.1 - x.1) (hh : x'.1 - x.1 ≤ χ.order) (hm : ip M (dd χ x) (ll χ ω x') = -1) :
    ∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), Fam χ ω x.1 Z ∧ (∀ z ∈ Z, 0 < e z) ∧ dd χ x + dd χ x' = ∑ z ∈ Z, e z • dd χ z ∧
      ∀ z ∈ Z, x.1 < z.1 ∧ z.1 < x'.1 ∧ ip M (dd χ z) (ll χ ω x') = 0 ∧ ip M (dd χ x) (ll χ ω z) = 0 := by
  obtain ⟨Z, e, hF, he, hv⟩ := FANPLACE.canon_ex cs χ hM hω (x.1 + 1) (dd χ x + dd χ x')
  rw [add_sub_cancel_right] at hF
  have hlo : ∀ z ∈ Z, x.1 < z.1 := by
    intro a ha
    obtain ⟨hPa, h1, h1'⟩ := hF.1 a ha
    by_contra hc
    have hta : a.1 = x.1 := by omega
    have h3 := FANPLACE.tri2 cs χ hM hω hF e hv ha (fun z hz hlt => absurd (hF.1 z hz).2.1 (by omega))
    rw [FANPLACE.ip_add, FANPLACE.n4b cs χ hM hω hx hPa, FANPLACE.n4b cs χ hM hω hx' hPa] at h3
    have h4 := FANPLACE.n2 cs χ hM hω hPa hx' (by omega) (by omega)
    have h5 := FANPLACE.n1e cs χ hM hω hPa hx hta
    have h6 := he a ha
    by_cases hax : a = x
    · rw [if_pos hax] at h5; rw [hax] at h3 h5 h6; rw [h5, hm] at h3; linarith
    · rw [if_neg hax] at h5; rw [h5] at h3; linarith
  have hup : ∀ z ∈ Z, z.1 < x'.1 := by
    intro z0 hz0
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Z (fun z => z.1) ⟨z0, hz0⟩
    refine lt_of_le_of_lt (hmax z0 hz0) ?_
    obtain ⟨hPa, h1, h1'⟩ := hF.1 a ha
    have h0 := hlo a ha
    by_contra hc
    have h3 := FANPLACE.tri1 cs χ hM hω hF e hv ha (fun z hz hlt => absurd (hmax z hz) (by omega))
    rw [FANPLACE.ip_add] at h3
    have h4 := FANPLACE.n2 cs χ hM hω hx hPa (by omega) (by omega)
    have h6 := he a ha
    by_cases hta : a.1 = x'.1
    · have h5 := FANPLACE.n1e cs χ hM hω hx' hPa hta.symm
      by_cases hax : x' = a
      · rw [if_pos hax] at h5; rw [← hax] at h3 h5 h6; rw [h5, hm] at h3; linarith
      · rw [if_neg hax] at h5; rw [h5] at h3; linarith
    · have h5 := FANPLACE.n2 cs χ hM hω hx' hPa (by omega) (by omega)
      linarith
  refine ⟨Z, e, hF, he, hv, fun z hz => ⟨hlo z hz, hup z hz, ?_, ?_⟩⟩
  · have h1 : (0 : ℝ) = ∑ z ∈ Z, e z * ip M (dd χ z) (ll χ ω x') := by
      have := congrArg (fun v => ip M v (ll χ ω x')) hv
      simp only [FANPLACE.ip_add, FANPLACE.ip_sum, FANPLACE.ip_smul] at this
      rw [hm, FANPLACE.n1e cs χ hM hω hx' hx' rfl, if_pos rfl] at this
      linarith
    have h2' : ∀ z ∈ Z, e z * ip M (dd χ z) (ll χ ω x') ≤ 0 := fun z hz =>
      mul_nonpos_of_nonneg_of_nonpos (he z hz).le (FANPLACE.n2 cs χ hM hω (hF.1 z hz).1 hx' (by have := hup z hz; omega) (by have := hlo z hz; omega))
    have h3 := (Finset.sum_eq_zero_iff_of_nonpos h2').1 h1.symm z hz
    exact (mul_eq_zero.1 h3).resolve_left (he z hz).ne'
  · have h1 : (0 : ℝ) = ∑ z ∈ Z, e z * ip M (dd χ z) (ll χ ω (x.1 + 2, x.2)) := by
      have := congrArg (fun v => ip M v (ll χ ω (x.1 + 2, x.2))) hv
      simp only [FANPLACE.ip_add, FANPLACE.ip_sum, FANPLACE.ip_smul] at this
      rw [FANPLACE.n4b cs χ hM hω hx hx, FANPLACE.n4b cs χ hM hω hx' hx, hm, FANPLACE.n1e cs χ hM hω hx hx rfl, if_pos rfl] at this
      linarith
    have h2' : ∀ z ∈ Z, 0 ≤ e z * ip M (dd χ z) (ll χ ω (x.1 + 2, x.2)) := fun z hz => by
      rw [FANPLACE.n4b cs χ hM hω (hF.1 z hz).1 hx]
      have := FANPLACE.n2 cs χ hM hω hx (hF.1 z hz).1 (by have := hlo z hz; omega) (by have := (hF.1 z hz).2.2; omega)
      exact mul_nonneg (he z hz).le (by linarith)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2').1 h1.symm z hz
    have h4 := (mul_eq_zero.1 h3).resolve_left (he z hz).ne'
    rw [FANPLACE.n4b cs χ hM hω (hF.1 z hz).1 hx] at h4
    linarith

theorem fam_insert {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Fam χ ω s Z) {y : ℤ × B} (hy : Pl χ y ∧ s ≤ y.1 ∧ y.1 ≤ s + χ.order + 1)
    (h1 : ∀ z ∈ Z, z.1 ≤ y.1 → ip M (dd χ z) (ll χ ω y) = 0) (h2 : ∀ z ∈ Z, y.1 ≤ z.1 → ip M (dd χ y) (ll χ ω z) = 0) : Fam χ ω s (insert y Z) := by
  constructor
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hy
    · exact hZ.1 x hx
  · intro a ha b hb hab hle
    rcases Finset.mem_insert.1 ha with ha1 | ha1
    · rcases Finset.mem_insert.1 hb with hb1 | hb1
      · exact absurd (ha1.trans hb1.symm) hab
      · rw [ha1] at hle ⊢; exact h1 b hb1 hle
    · rcases Finset.mem_insert.1 hb with hb1 | hb1
      · rw [hb1] at hle ⊢; exact h2 a ha1 hle
      · exact hZ.2 a ha1 b hb1 hab hle

include hM hω in
theorem fam_extend {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Fam χ ω s Z) : ∃ F, Fam χ ω s F ∧ Z ⊆ F ∧ F.card = Fintype.card B := by
  have h := (FANREST.unitProof_FANREST.1 B W M cs hM χ ω hω (s + 1)).2.2.2.2.2 Z (by rwa [add_sub_cancel_right])
  rw [add_sub_cancel_right] at h
  exact h.2

include hM hω in
theorem fam_lists {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Fam χ ω s Z) (hc : Z.card = Fintype.card B) :
    ∃ (c : B → ℤ × B) (a : B → B →₀ ℝ), Function.Injective c ∧ (∀ z ∈ Z, ∃ i, c i = z) ∧ (∀ i, c i ∈ Z) ∧ Lists χ a ∧ Labels χ a c := by
  classical
  have e : B ≃ Z := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hc])
  have hinj : Function.Injective fun i => (e i : ℤ × B) := Subtype.val_injective.comp e.injective
  obtain ⟨a, ha⟩ := MOPOLY.labels_exist cs χ hM (y := fun i => (e i : ℤ × B)) fun j => (hZ.1 _ (e j).2).1
  refine ⟨fun i => (e i : ℤ × B), a, hinj, fun z hz => ⟨e.symm ⟨z, hz⟩, by simp⟩, fun i => (e i).2, ?_, ha⟩
  refine MOPOLY.lists_places cs χ hM hω ha hinj (fun i j => ?_) fun i j hij hle => ?_
  · have h1 := (hZ.1 _ (e i).2).2
    have h2 := (hZ.1 _ (e j).2).2
    omega
  · exact hZ.2 _ (e i).2 _ (e j).2 (hinj.ne hij) hle

include hM hω hst in
/-- the labels of the places `c[1] = (t + h, i*)` of a cluster are a cluster -/
theorem shift_lists {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Fam χ ω s Z) {c : B → ℤ × B} (hc : Function.Injective c) (hcZ : ∀ i, c i ∈ Z) :
    ∃ a : B → B →₀ ℝ, Lists χ a ∧ Labels χ a fun i => ((c i).1 + χ.order, st (c i).2) := by
  have hP : ∀ i, Pl χ ((c i).1 + χ.order, st (c i).2) := fun i => FANPLACE.pl_h cs χ hM hst (hZ.1 _ (hcZ i)).1
  obtain ⟨a, ha⟩ := MOPOLY.labels_exist cs χ hM hP
  have hinj : Function.Injective fun i => ((c i).1 + (χ.order : ℤ), st (c i).2) := by
    intro i j h
    simp only [Prod.mk.injEq] at h
    exact hc (Prod.ext (by omega) ((FANPLACE.st_inv cs hst).injective h.2))
  refine ⟨a, MOPOLY.lists_places cs χ hM hω ha hinj (fun i j => ?_) fun i j hij hle => ?_, ha⟩
  · have h1 := (hZ.1 _ (hcZ i)).2
    have h2 := (hZ.1 _ (hcZ j)).2
    simp only; omega
  · rw [FANPLACE.dd_h cs χ hM hst, FANPLACE.ll_h cs χ hM hω hst, FANPLACE.ip_neg, FANPLACE.ip_neg', neg_neg]
    exact hZ.2 _ (hcZ i) _ (hcZ j) (hc.ne hij) (by simp only at hle; omega)

include hM in
/-- one column of the window matrix, from an expansion with the right support -/
theorem col {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (j : B) {x : B → ℤ × B} {y : ℤ × B}
    (hx : ∀ i, At χ (a i) (x i)) (hy : At χ (a' j) y) {g : B → ℝ} (hg : dd χ y = ∑ i, g i • dd χ (x i))
    (hw : ∀ i, g i ≠ 0 → y.1 - χ.order ≤ (x i).1 ∧ (x i).1 ≤ y.1 + 1) :
    (∀ i, G i j = g i) ∧ ∀ i, g i ≠ 0 → Eab χ a a' i j = y.1 + 1 - (x i).1 := by
  obtain ⟨G0, hP, -, -, hu⟩ := pr cs χ hM ha ha'
  have htime : ∀ i, (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧
      (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := fun i => hP.time i j
  choose m hm hdm using fun i => (hx i).2
  obtain ⟨n, hn, hdn⟩ := hy.2
  have hnum : ∀ i, g i ≠ 0 → m i = n + num χ (a i) (a' j) := by
    intro i h
    obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a i)) ((levIdx χ (a' j) : ℤ) - χ.order) (MOPOLY.Lpos cs χ)
    have e1 := hw i h
    rw [hm, hn] at e1
    unfold time at e1
    have e2 := htime i
    have r1 := hu (m i - n) ⟨by linarith [e1.1], by linarith [e1.2]⟩
    have r2 := hu _ ⟨e2.1, by linarith [e2.2]⟩
    omega
  have key : a' j = ∑ i, g i • lft χ (num χ (a i) (a' j)) (a i) := by
    have h1 := hg
    rw [hdn] at h1
    have h2 : lft χ n (a' j) = lft χ n (∑ i, g i • lft χ (num χ (a i) (a' j)) (a i)) := by
      apply MOPOLY.c0_inj cs χ
      rw [h1, FANTWO.lft_sum cs χ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : g i = 0
      · rw [h, zero_smul, zero_smul, map_zero]
      · rw [map_smul, hdm, hnum i h, FANTWO.lft_add cs χ]
    exact MOPOLY.lft_inj cs χ _ h2
  let G' : Matrix B B ℝ := fun i k => if k = j then g i else G i k
  have hG' : IsWindow χ a a' G' := by
    intro k
    by_cases h : k = j
    · subst h; simp only [G', ↓reduceIte]; exact key
    · simp only [G', if_neg h]; exact hG k
  have e : G' = G := (hu G' hG').trans (hu G hG).symm
  refine ⟨fun i => ?_, fun i h => ?_⟩
  · rw [← e]; simp only [G', ↓reduceIte]
  · unfold Eab; rw [hm, hn, hnum i h]; unfold time; ring

include hM in
/-- the factor of the polynomial that belongs to one column -/
theorem core {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {c : B → ℤ × B} (hc : ∀ i, At χ (a i) (c i)) {j0 r0 : B} {y0 : ℤ × B} (hy0 : At χ (a' j0) y0)
    {g : B → ℝ} (hg : dd χ y0 = ∑ i, g i • dd χ (c i)) (hw : ∀ i, g i ≠ 0 → y0.1 - χ.order ≤ (c i).1 ∧ (c i).1 ≤ y0.1 + 1) (h0 : g r0 ≠ 0)
    (hs : ∀ r, r ≠ r0 → g r ≠ 0 → ∃ j, j ≠ j0 ∧ ∃ (y : ℤ × B) (u : ℝ), At χ (a' j) y ∧ dd χ y = u • dd χ (c r) ∧ y.1 - χ.order ≤ (c r).1 ∧ (c r).1 ≤ y.1 + 1) :
    ∃ P : ℝ[X], P.Monic ∧ MoPoly χ a a' P ∧ Chebyshev.S ℝ (y0.1 - (c r0).1) ∣ P := by
  obtain ⟨G, hG, -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1
  obtain ⟨P, hm, hP, hd, he⟩ := MOPOLY.mo_det cs χ hM ha ha' hG
  obtain ⟨c1, c2⟩ := col cs χ hM ha ha' hG j0 hc hy0 hg hw
  refine ⟨P, hm, hP, ?_⟩
  have h : Chebyshev.S ℝ (y0.1 - (c r0).1) ∣ (FTCUT.brP χ a a' G).det := by
    refine dvd_det _ j0 _ fun r => ?_
    by_cases hr : r = r0
    · left
      unfold FTCUT.brP
      rw [Matrix.of_apply, hr, c2 r0 h0, show y0.1 + 1 - (c r0).1 - 1 = y0.1 - (c r0).1 by ring]
      exact dvd_mul_right _ _
    by_cases hgr : g r = 0
    · left; unfold FTCUT.brP; rw [Matrix.of_apply, c1 r, hgr, C_0, mul_zero]; exact dvd_zero _
    · right
      obtain ⟨j, hj, y, u, hy, hdy, hw1, hw2⟩ := hs r hr hgr
      refine ⟨j, hj, fun i hi => ?_⟩
      have := (col cs χ hM ha ha' hG j hc hy (g := fun i => if i = r then u else 0) (by simp [hdy]) (fun i hi => by
          by_cases h : i = r
          · subst h; exact ⟨hw1, hw2⟩
          · exact absurd (if_neg h) hi)).1 i
      unfold FTCUT.brP
      rw [Matrix.of_apply, this, if_neg hi, C_0, mul_zero]
  rw [he] at h
  exact (IsUnit.dvd_mul_left (isUnit_C.2 hd.isUnit)).1 h

include hM hω in
/-- Proposition 1 (existence form) -/
theorem prop1 {x x' : ℤ × B} (hx : Pl χ x) (hx' : Pl χ x') (h2 : 2 ≤ x'.1 - x.1) (hh : x'.1 - x.1 ≤ χ.order) (hm : ip M (dd χ x) (ll χ ω x') = -1) :
    (∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ Chebyshev.S ℝ (x'.1 - x.1) ∣ P) ∧
    ∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ Chebyshev.S ℝ (χ.order - (x'.1 - x.1)) ∣ P := by
  classical
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  obtain ⟨Z, e, hF, he, hv, hz⟩ := lemma1 cs χ hM hω hx hx' h2 hh hm
  have hxZ : x ∉ Z := fun h => absurd (hz x h).1 (lt_irrefl _)
  have hxZ' : x' ∉ Z := fun h => absurd (hz x' h).2.1 (lt_irrefl _)
  have hF1 : Fam χ ω x.1 (insert x Z) := fam_insert cs χ hF ⟨hx, le_rfl, by omega⟩ (fun z h1 h2 => absurd (hz z h1).1 (by omega)) fun z h1 _ => (hz z h1).2.2.2
  have hF2 : Fam χ ω x.1 (insert x' Z) := fam_insert cs χ hF ⟨hx', by omega, by omega⟩ (fun z h1 _ => (hz z h1).2.2.1) fun z h1 h2 => absurd (hz z h1).2.1 (by omega)
  obtain ⟨C, hC, hCs, hCc⟩ := fam_extend cs χ hM hω hF1
  obtain ⟨D, hD, hDs, hDc⟩ := fam_extend cs χ hM hω hF2
  obtain ⟨c, a, hc, hcs, hcC, hla, hla'⟩ := fam_lists cs χ hM hω hC hCc
  obtain ⟨d, b, hd, hds, hdD, hlb, hlb'⟩ := fam_lists cs χ hM hω hD hDc
  obtain ⟨r0, hr0⟩ := hcs x (hCs (Finset.mem_insert_self _ _))
  obtain ⟨j0, hj0⟩ := hds x' (hDs (Finset.mem_insert_self _ _))
  constructor
  · obtain ⟨P, -, hP, hdv⟩ := core cs χ hM hla hlb (c := c) (fun i => (hla' i).2) (j0 := j0) (r0 := r0) (y0 := x') (by rw [← hj0]; exact (hlb' j0).2)
      (g := fun i => if c i ∈ insert x Z then (if c i = x then -1 else e (c i)) else 0)
      (by
        have h1 := sum_cov hc (Y := insert x Z) (fun z h => hcs z (hCs h)) fun z => (if z = x then (-1 : ℝ) else e z) • dd χ z
        have h2 : ∀ i, (if c i ∈ insert x Z then (if c i = x then (-1 : ℝ) else e (c i)) else 0) • dd χ (c i) = if c i ∈ insert x Z then (if c i = x then (-1 : ℝ) else e (c i)) • dd χ (c i) else 0 := fun i => by
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun i _ => h2 i, h1, Finset.sum_insert hxZ, if_pos rfl,
          Finset.sum_congr rfl fun z h => by rw [if_neg (fun h' : z = x => hxZ (h' ▸ h))], ← hv]
        simp)
      (fun i hi => by
        by_cases h : c i ∈ insert x Z
        · rcases Finset.mem_insert.1 h with h | h
          · rw [h]; constructor <;> omega
          · have := hz _ h; constructor <;> omega
        · exact absurd (if_neg h) hi)
      (by simp only [hr0, Finset.mem_insert_self, ↓reduceIte]; norm_num)
      (fun r hr hgr => by
        have h : c r ∈ insert x Z := by by_contra h; exact hgr (if_neg h)
        rcases Finset.mem_insert.1 h with h | h
        · exact absurd (hc (h.trans hr0.symm)) hr
        · obtain ⟨j, hj⟩ := hds _ (hDs (Finset.mem_insert_of_mem h))
          refine ⟨j, fun h' => hxZ' (by rw [← hj0, ← h', hj]; exact h), c r, 1, by rw [← hj]; exact (hlb' j).2, by rw [one_smul], by omega, by omega⟩)
    rw [hr0] at hdv
    exact ⟨a, b, P, hla, hlb, hP, hdv⟩
  · obtain ⟨a1, hl1, hl1'⟩ := shift_lists cs χ hM hω hst hC hc hcC
    have hpos : (2 : ℤ) ≤ χ.order := by omega
    obtain ⟨P, -, hP, hdv⟩ := core cs χ hM hlb hl1 (c := d) (fun i => (hlb' i).2) (j0 := r0) (r0 := j0) (y0 := (x.1 + χ.order, st x.2)) (by have := (hl1' r0).2; simp only [hr0] at this; exact this)
      (g := fun i => if d i ∈ insert x' Z then (if d i = x' then 1 else -e (d i)) else 0)
      (by
        have h1 := sum_cov hd (Y := insert x' Z) (fun z h => hds z (hDs h)) fun z => (if z = x' then (1 : ℝ) else -e z) • dd χ z
        have h2 : ∀ i, (if d i ∈ insert x' Z then (if d i = x' then (1 : ℝ) else -e (d i)) else 0) • dd χ (d i) = if d i ∈ insert x' Z then (if d i = x' then (1 : ℝ) else -e (d i)) • dd χ (d i) else 0 := fun i => by
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun i _ => h2 i, h1, Finset.sum_insert hxZ', if_pos rfl,
          Finset.sum_congr rfl fun z h => by rw [if_neg (fun h' : z = x' => hxZ' (h' ▸ h)), neg_smul], Finset.sum_neg_distrib, ← hv, FANPLACE.dd_h cs χ hM hst]
        simp)
      (fun i hi => by
        have := (hD.1 _ (hdD i)).2
        simp only; constructor <;> omega)
      (by simp only [hj0, Finset.mem_insert_self, ↓reduceIte]; norm_num)
      (fun r hr hgr => by
        have h : d r ∈ insert x' Z := by by_contra h; exact hgr (if_neg h)
        rcases Finset.mem_insert.1 h with h | h
        · exact absurd (hd (h.trans hj0.symm)) hr
        · obtain ⟨j, hj⟩ := hcs _ (hCs (Finset.mem_insert_of_mem h))
          refine ⟨j, fun h' => hxZ (by rw [← hr0, ← h', hj]; exact h), ((c j).1 + χ.order, st (c j).2), -1, (hl1' j).2, by rw [FANPLACE.dd_h cs χ hM hst, hj, neg_one_smul], ?_, ?_⟩ <;> rw [hj] <;> simp only <;> omega)
    rw [hj0] at hdv
    simp only at hdv
    rw [show x.1 + (χ.order : ℤ) - x'.1 = χ.order - (x'.1 - x.1) by ring] at hdv
    exact ⟨b, a1, P, hlb, hl1, hP, hdv⟩

include hM hω in
/-- Corollary 1 -/
theorem cor1 {s y : ℤ × B} (hs : Pl χ s) (hy : Pl χ y) (h0 : 0 ≤ y.1 - s.1) (h1 : y.1 - s.1 + 2 ≤ χ.order) (hm : ip M (dd χ y) (ll χ ω s) = 1) :
    (∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ Chebyshev.S ℝ (y.1 - s.1) ∣ P) ∧
    ∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ Chebyshev.S ℝ (y.1 - s.1 + 2) ∣ P := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have hs' : Pl χ (s.1 - 2, s.2) := MOPOLY.pl_of_par cs χ (u := s.1) (k := s.2) hs (by omega)
  constructor
  · have h := (prop1 cs χ hM hω hy (x' := (s.1 + χ.order, st s.2)) (FANPLACE.pl_h cs χ hM hst hs) (by simp only; omega) (by simp only; omega)
      (by rw [FANPLACE.ll_h cs χ hM hω hst, FANPLACE.ip_neg', hm])).2
    simp only at h
    rwa [show (χ.order : ℤ) - (s.1 + χ.order - y.1) = y.1 - s.1 by ring] at h
  · have h := (prop1 cs χ hM hω hs' hy (by simp only; omega) (by simp only; omega) (by
      have := FANPLACE.n4b cs χ hM hω hy hs'
      simp only [sub_add_cancel] at this
      have e : ((s.1, s.2) : ℤ × B) = s := rfl
      rw [e, hm] at this; linarith)).1
    simp only at h
    rwa [show y.1 - (s.1 - 2) = y.1 - s.1 + 2 by ring] at h

include hM in
/-- the radius bound for the roots of the polynomial -/
theorem rad {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P : ℝ[X]} (hP : MoPoly χ a a' P) {z : ℂ} (hz : (P.map (algebraMap ℝ ℂ)).IsRoot z) :
    ‖z‖ ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) := by
  obtain ⟨⟨G, hG, -⟩, h2⟩ := (unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha'
  obtain ⟨-, ⟨hf, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, h3⟩ := h2 G hG
  refine (h3 U D hU hD).2 z ?_
  have e : P = LinearMap.charpoly (U + D) := Polynomial.funext fun m => by rw [← hP G hG U D hU hD m, det_gen]
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange, ← e]
  exact hz
end PartA
end MOORDERS

/-! ### part B -/
namespace MOORDERS
section PartB
open F1 F16 F74
open FANPLACE (ip)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "α" => (F16.simpleRoot : B → B →₀ ℝ)

/-- the lengths `ℓ` make all Cartan numbers integers -/
def Len (M : CoxeterMatrix B) (ℓ : B → ℝ) : Prop := (∀ i, 0 < ℓ i) ∧ ∀ i j, ∃ k : ℤ, ip M (simpleRoot i) (simpleRoot j) * ℓ i = k * ℓ j

theorem len_dual {ℓ : B → ℝ} (h : Len M ℓ) : Len M fun i => (ℓ i)⁻¹ := by
  refine ⟨fun i => inv_pos.2 (h.1 i), fun i j => ?_⟩
  obtain ⟨k, hk⟩ := h.2 j i
  refine ⟨k, ?_⟩
  have hi := (h.1 i).ne'
  have hj := (h.1 j).ne'
  rw [FANPLACE.ip_symm] at hk
  field_simp
  linarith

include cs in
theorem len_ex (hcr : P6V.IsCryst M) : ∃ ℓ : B → ℝ, Len M ℓ := by
  obtain ⟨⟨ℓ, hp, hk⟩, -⟩ := F36.Cryst.crystPred cs hcr
  refine ⟨ℓ, hp, fun i j => ?_⟩
  obtain ⟨k, hk⟩ := hk i j
  exact ⟨k, by rw [← hk]; unfold ip; change _ = 2 * ℓ i * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j); ring⟩

theorem refl_apply (i : B) (v : B →₀ ℝ) : ρ (cs.simple i) v = v - ip M (α i) v • α i := by
  rw [F16.Glue.geometricRepresentation_simple_apply]; rfl

theorem ip_self (w : W) (j : B) : ip M (ρ w (α j)) (ρ w (α j)) = 2 := by
  rw [FANPLACE.ip_rep]; unfold ip; rw [F16.Glue.geometricForm_simpleRoot_self]; norm_num

include cs in
theorem ip_pos {v : B →₀ ℝ} (hv : v ≠ 0) : 0 < ip M v v := by
  unfold ip; have := F16.Glue.geometricForm_pos cs v hv; linarith

theorem ip_expand (x y : B →₀ ℝ) : ip M x y = ∑ i, x i * ip M (α i) y := by
  have h : x = ∑ i, x i • α i := by
    conv_lhs => rw [← Finsupp.univ_sum_single x]
    exact Finset.sum_congr rfl fun i _ => by rw [F16.simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [h]
  rw [FANPLACE.ip_sum]; exact Finset.sum_congr rfl fun i _ => by rw [FANPLACE.ip_smul]

theorem sr_ne {i j : B} (h : i ≠ j) : (α i) j = 0 := by simp [simpleRoot, h]
theorem sr_self (i : B) : (α i) i = 1 := F16.Glue.simpleRoot_apply_self i

theorem lat {ℓ : B → ℝ} (hl : Len M ℓ) (w : W) (j i : B) : ∃ m : ℤ, ρ w (α j) i * ℓ j = m * ℓ i := by
  have hℓ : ∀ i j, ∃ k : ℤ, 2 * ℓ i * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j) = k * ℓ j := fun i j => by
    obtain ⟨k, hk⟩ := hl.2 i j; exact ⟨k, by rw [← hk]; unfold ip; ring⟩
  have h1 : ρ w (ℓ j • α j) ∈ AddSubgroup.closure (Set.range fun j => ℓ j • F16.simpleRoot j) :=
    F36.Cryst.crystLattice cs ℓ hℓ w _ (AddSubgroup.subset_closure ⟨j, rfl⟩)
  have hcoord : ∀ v ∈ AddSubgroup.closure (Set.range fun j => ℓ j • (F16.simpleRoot j : B →₀ ℝ)), ∀ m, ∃ n : ℤ, v m = n * ℓ m := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro m
      by_cases h : j = m
      · subst h; exact ⟨1, by simp [F16.simpleRoot]⟩
      · exact ⟨0, by simp [F16.simpleRoot, h]⟩
    | zero => intro m; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro m
      obtain ⟨a, ha⟩ := hx m
      obtain ⟨b, hb⟩ := hy m
      exact ⟨a + b, by rw [Finsupp.add_apply, ha, hb]; push_cast; ring⟩
    | neg x _ hx =>
      intro m
      obtain ⟨a, ha⟩ := hx m
      exact ⟨-a, by rw [Finsupp.neg_apply, ha]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := hcoord _ h1 i
  exact ⟨n, by rw [← hn, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]⟩

/-- the roots `w α_j` with a node `j` of the length of `e0` -/
def Lg (cs : CoxeterSystem M W) (ℓ : B → ℝ) (e0 : B) (x : B →₀ ℝ) : Prop :=
  ∃ (w : W) (j : B), ℓ j = ℓ e0 ∧ x = F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot j)

variable {ℓ : B → ℝ} (hl : Len M ℓ) {e0 : B}

theorem lg_dual {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) : Lg cs (fun i => (ℓ i)⁻¹) e0 x := by
  obtain ⟨w, j, hj, hx⟩ := h; exact ⟨w, j, by simp only [hj], hx⟩

theorem lg_act {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) (w : W) : Lg cs ℓ e0 (ρ w x) := by
  obtain ⟨u, j, hj, hx⟩ := h; exact ⟨w * u, j, hj, by rw [hx, F16.Glue.geometricRepresentation_mul_apply]⟩

theorem neg_rep (w : W) (j : B) : -ρ w (α j) = ρ (w * cs.simple j) (α j) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg]

theorem lg_neg {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) : Lg cs ℓ e0 (-x) := by
  obtain ⟨u, j, hj, hx⟩ := h; exact ⟨u * cs.simple j, j, hj, by rw [hx, neg_rep]⟩

theorem lg_self {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) : ip M x x = 2 := by
  obtain ⟨u, j, hj, hx⟩ := h; rw [hx, ip_self]

theorem lg_sign {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) : (∀ i, 0 ≤ x i) ∨ ∀ i, x i ≤ 0 := by
  obtain ⟨u, j, hj, hx⟩ := h
  exact (F9.Glue.root_nonneg_or_nonpos cs x ⟨u, j, hx.symm⟩).1

theorem lg_fin : {x | Lg cs ℓ e0 x}.Finite := by
  refine Set.Finite.subset (Set.finite_range fun p : W × B => ρ p.1 (α p.2)) ?_
  rintro x ⟨w, j, -, rfl⟩; exact ⟨(w, j), rfl⟩

include hl

theorem lg_coord {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) (i : B) : ∃ m : ℤ, x i * ℓ e0 = m * ℓ i := by
  obtain ⟨w, j, hj, rfl⟩ := h; rw [← hj]; exact lat cs hl w j i

theorem lg_pair {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) (i : B) : ∃ m : ℤ, ip M (α i) x * ℓ e0 = m * ℓ i := by
  obtain ⟨a, ha⟩ := lg_coord cs hl h i
  obtain ⟨b, hb⟩ := lg_coord cs hl (lg_act cs h (cs.simple i)) i
  rw [refl_apply, Finsupp.sub_apply, Finsupp.smul_apply, sr_self, smul_eq_mul, mul_one] at hb
  exact ⟨a - b, by push_cast; linarith⟩

theorem lg_int {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) {i : B} (hi : ℓ i = ℓ e0) : (∃ m : ℤ, x i = m) ∧ ∃ m : ℤ, ip M (α i) x = m := by
  have h0 := (hl.1 e0).ne'
  obtain ⟨a, ha⟩ := lg_coord cs hl h i
  obtain ⟨b, hb⟩ := lg_pair cs hl h i
  rw [hi] at ha hb
  exact ⟨⟨a, mul_right_cancel₀ h0 ha⟩, ⟨b, mul_right_cancel₀ h0 hb⟩⟩

theorem lg_ip {x y : B →₀ ℝ} (h : Lg cs ℓ e0 x) (h' : Lg cs ℓ e0 y) : ∃ m : ℤ, ip M x y = m := by
  obtain ⟨w, j, hj, rfl⟩ := h
  obtain ⟨m, hm⟩ := (lg_int cs hl (lg_act cs h' w⁻¹) hj).2
  refine ⟨m, ?_⟩
  rw [← hm, ← FANPLACE.ip_rep cs w (α j), F16.Glue.geometricRepresentation_apply_inv_apply]

/-- a positive product of a coordinate and a pairing at a node of another length is greater than 1 -/
theorem lg_gt {x y : B →₀ ℝ} (h : Lg cs ℓ e0 x) (h' : Lg cs ℓ e0 y) {i : B} (hi : ℓ i ≠ ℓ e0) (hp : 0 < x i * ip M (α i) y) : 1 < x i * ip M (α i) y := by
  have p0 := hl.1 e0
  have pi := hl.1 i
  obtain ⟨a, ha⟩ := lg_coord cs hl h i
  obtain ⟨b, hb⟩ := lg_pair cs hl h' i
  obtain ⟨c, hc⟩ := lg_coord cs (len_dual hl) (lg_dual cs h) i
  obtain ⟨d, hd⟩ := lg_pair cs (len_dual hl) (lg_dual cs h') i
  try simp only at hc hd
  have hc' : x i * ℓ i = c * ℓ e0 := by field_simp at hc; linarith
  have hd' : ip M (α i) y * ℓ i = d * ℓ e0 := by field_simp at hd; linarith
  set t := x i * ip M (α i) y with ht
  have e1 : t * ℓ e0 ^ 2 = ((a * b : ℤ) : ℝ) * ℓ i ^ 2 := by push_cast; rw [ht]; linear_combination (ip M (α i) y * ℓ e0) * ha + (a * ℓ i) * hb
  have e2 : t * ℓ i ^ 2 = ((c * d : ℤ) : ℝ) * ℓ e0 ^ 2 := by push_cast; rw [ht]; linear_combination (ip M (α i) y * ℓ i) * hc' + (c * ℓ e0) * hd'
  have q0 : 0 < ℓ e0 ^ 2 := by positivity
  have qi : 0 < ℓ i ^ 2 := by positivity
  have f1 : (1 : ℝ) ≤ ((a * b : ℤ) : ℝ) := by
    have : (0 : ℝ) < ((a * b : ℤ) : ℝ) := by by_contra hn; nlinarith [mul_pos hp q0, mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) qi.le]
    exact_mod_cast (Int.add_one_le_iff.2 (by exact_mod_cast this) : (0 : ℤ) + 1 ≤ a * b)
  have f2 : (1 : ℝ) ≤ ((c * d : ℤ) : ℝ) := by
    have : (0 : ℝ) < ((c * d : ℤ) : ℝ) := by by_contra hn; nlinarith [mul_pos hp qi, mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) q0.le]
    exact_mod_cast (Int.add_one_le_iff.2 (by exact_mod_cast this) : (0 : ℤ) + 1 ≤ c * d)
  rcases lt_or_gt_of_ne hi with h1 | h1
  · have : ℓ i ^ 2 < ℓ e0 ^ 2 := by nlinarith
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) qi.le, mul_le_mul_of_nonneg_right f2 q0.le]
  · have : ℓ e0 ^ 2 < ℓ i ^ 2 := by nlinarith
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) q0.le, mul_le_mul_of_nonneg_right f1 qi.le]

/-- two different roots of this kind have the inner product at most 1 -/
theorem lg_le_one {x y : B →₀ ℝ} (h : Lg cs ℓ e0 x) (h' : Lg cs ℓ e0 y) (hne : x ≠ y) : ip M x y ≤ 1 := by
  obtain ⟨m, hm⟩ := lg_ip cs hl h h'
  have h1 := ip_pos cs (sub_ne_zero.2 hne)
  rw [FANPLACE.ip_sub, FANPLACE.ip_symm, FANPLACE.ip_sub, FANPLACE.ip_symm y (x - y), FANPLACE.ip_sub, lg_self cs h, lg_self cs h', FANPLACE.ip_symm y x, hm] at h1
  rw [hm]
  have : (m : ℝ) < 2 := by linarith
  have : m < 2 := by exact_mod_cast this
  exact_mod_cast (by omega : m ≤ 1)

/-- a root of this kind is not supported off the nodes of the length of `e0` -/
theorem lg_supp {x : B →₀ ℝ} (h : Lg cs ℓ e0 x) (h0 : ∀ i, ℓ i = ℓ e0 → x i = 0) : False := by
  let S : Set (B →₀ ℝ) := {x | Lg cs ℓ e0 x ∧ (∀ i, 0 ≤ x i) ∧ ∀ i, ℓ i = ℓ e0 → x i = 0}
  have hS : S.Finite := (lg_fin cs).subset fun x hx => hx.1
  have hne : S.Nonempty := by
    rcases lg_sign cs h with h1 | h1
    · exact ⟨x, h, h1, h0⟩
    · exact ⟨-x, lg_neg cs h, fun i => by simpa using h1 i, fun i hi => by simp [h0 i hi]⟩
  obtain ⟨y, ⟨hy, hy0, hyK⟩, hmin⟩ := Set.exists_min_image S (fun v => ∑ i, v i) hS hne
  have e := lg_self cs hy
  rw [ip_expand] at e
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < y i * ip M (α i) y := by
    by_contra hc
    push Not at hc
    have := Finset.sum_nonpos hc; linarith
  have h1 : 0 < y i := lt_of_le_of_ne (hy0 i) fun h => by rw [← h, zero_mul] at hi; exact lt_irrefl _ hi
  have h2 : 0 < ip M (α i) y := (pos_iff_pos_of_mul_pos hi).1 h1
  have hiK : ℓ i ≠ ℓ e0 := fun h => h1.ne' (hyK i h)
  have hz := lg_act cs hy (cs.simple i)
  have hzj : ∀ j, ρ (cs.simple i) y j = y j - ip M (α i) y * (α i) j := fun j => by rw [refl_apply]; rfl
  rcases lg_sign cs hz with h3 | h3
  · have := hmin _ ⟨hz, h3, fun j hj => by rw [hzj, hyK j hj, sr_ne (show i ≠ j from fun h => hiK (by rw [h]; exact hj)), mul_zero, sub_zero]⟩
    simp only [hzj, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    have hs : ∑ j, (α i) j = 1 := by rw [Finset.sum_eq_single i (fun j _ hj => sr_ne (Ne.symm hj)) (fun h => absurd (Finset.mem_univ i) h), sr_self]
    rw [hs] at this; linarith
  · have hy1 : ∀ j, j ≠ i → y j = 0 := fun j hj => by
      have := h3 j
      rw [hzj, sr_ne (Ne.symm hj), mul_zero, sub_zero] at this
      exact le_antisymm this (hy0 j)
    have h4 : y i * ip M (α i) y = 2 := by
      rw [← e, Finset.sum_eq_single i (fun j _ hj => by rw [hy1 j hj, zero_mul]) (fun h => absurd (Finset.mem_univ i) h)]
    have h5 : ip M (α i) y = y i * 2 := by
      rw [FANPLACE.ip_symm, ip_expand, Finset.sum_eq_single i (fun j _ hj => by rw [hy1 j hj, zero_mul]) (fun h => absurd (Finset.mem_univ i) h)]
      have := ip_self cs 1 i; simp only [map_one, Module.End.one_apply] at this; rw [this]
    have h6 : y i = 1 := by rw [h5] at h4; nlinarith
    obtain ⟨a, ha⟩ := lg_coord cs hl hy i
    obtain ⟨b, hb⟩ := lg_coord cs (len_dual hl) (lg_dual cs hy) i
    try simp only at hb
    rw [h6, one_mul] at ha hb
    have p0 := hl.1 e0
    have pi := hl.1 i
    have hb' : ℓ i = b * ℓ e0 := by field_simp at hb; linarith
    have hab : ((a * b : ℤ) : ℝ) = 1 := by
      have : ℓ e0 * 1 = ℓ e0 * ((a * b : ℤ) : ℝ) := by push_cast; nth_rewrite 1 [ha]; rw [hb']; ring
      exact (mul_left_cancel₀ p0.ne' this).symm
    have hab' : a * b = 1 := by exact_mod_cast hab
    have ha0 : 0 < a := by
      have : (0 : ℝ) < a := by by_contra hn; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) pi.le]
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hab' with h | h
    · rw [h] at ha; simp at ha; exact hiK ha.symm
    · omega
omit hl

/-- a dominant root in each orbit -/
theorem dom_ex (j : B) : ∃ w : W, ∀ i, 0 ≤ ip M (α i) (ρ w (α j)) := by
  obtain ⟨w, -, hw⟩ := Set.exists_max_image (Set.univ : Set W) (fun w => ∑ i, ρ w (α j) i) Set.finite_univ ⟨1, trivial⟩
  refine ⟨w, fun i => ?_⟩
  by_contra hn
  have h := hw (cs.simple i * w) trivial
  simp only [F16.Glue.geometricRepresentation_mul_apply, refl_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hs : ∑ j, (α i) j = 1 := by rw [Finset.sum_eq_single i (fun j _ hj => sr_ne (Ne.symm hj)) (fun h => absurd (Finset.mem_univ i) h), sr_self]
  rw [hs] at h; linarith

include hl
/-- Lemma 3 (2): a node of the length of `e0` that is not orthogonal to the dominant root -/
theorem node_ex {e1 : B} (h1 : ℓ e1 = ℓ e0) (h : ip M (α e0) (α e1) = -1) {w : W} (hd : ∀ i, 0 ≤ ip M (α i) (ρ w (α e0))) :
    ∃ e, ℓ e = ℓ e0 ∧ 1 ≤ ip M (α e) (ρ w (α e0)) := by
  have hθ : Lg cs ℓ e0 (ρ w (α e0)) := ⟨w, e0, rfl, rfl⟩
  have hβ : Lg cs ℓ e0 (-ρ w (α e1)) := lg_neg cs ⟨w, e1, h1, rfl⟩
  have hone : ip M (-ρ w (α e1)) (ρ w (α e0)) = 1 := by rw [FANPLACE.ip_neg, FANPLACE.ip_rep, FANPLACE.ip_symm, h]; norm_num
  by_contra hc
  push Not at hc
  have hz : ∀ i, ℓ i = ℓ e0 → ip M (α i) (ρ w (α e0)) = 0 := fun i hi => by
    obtain ⟨m, hm⟩ := (lg_int cs hl hθ hi).2
    have a1 := hd i
    have a2 := hc i hi
    rw [hm] at a1 a2 ⊢
    have b1 : 0 ≤ m := by exact_mod_cast a1
    have b2 : m < 1 := by exact_mod_cast a2
    rw [show m = 0 by omega]; simp
  rw [ip_expand] at hone
  have hpos : ∀ i, 0 ≤ (-ρ w (α e1)) i := by
    rcases lg_sign cs hβ with h2 | h2
    · exact h2
    · have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => mul_nonpos_of_nonpos_of_nonneg (h2 i) (hd i)
      linarith
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < (-ρ w (α e1)) i * ip M (α i) (ρ w (α e0)) := by
    by_contra hc
    push Not at hc
    have := Finset.sum_nonpos hc; linarith
  have hiK : ℓ i ≠ ℓ e0 := fun h => by rw [hz i h, mul_zero] at hi; exact lt_irrefl _ hi
  have h3 := lg_gt cs hl hβ hθ hiK hi
  have h4 := Finset.single_le_sum (f := fun i => (-ρ w (α e1)) i * ip M (α i) (ρ w (α e0))) (fun i _ => mul_nonneg (hpos i) (hd i)) (Finset.mem_univ i)
  try simp only at h4
  linarith

/-- Lemma 3 (3): the coefficients at this node -/
theorem coef_le {θ : B →₀ ℝ} (hθ : Lg cs ℓ e0 θ) (hd : ∀ i, 0 ≤ ip M (α i) θ) {e : B} (he : ℓ e = ℓ e0) (h1 : 1 ≤ ip M (α e) θ) {β : B →₀ ℝ} (hβ : Lg cs ℓ e0 β)
    (hp : ∀ i, 0 ≤ β i) (hne : β ≠ θ) : β e = 0 ∨ β e = 1 := by
  obtain ⟨m, hm⟩ := (lg_int cs hl hβ he).1
  have h2 := lg_le_one cs hl hβ hθ hne
  rw [ip_expand] at h2
  have h4 := Finset.single_le_sum (f := fun i => β i * ip M (α i) θ) (fun i _ => mul_nonneg (hp i) (hd i)) (Finset.mem_univ e)
  try simp only at h4
  have h5 : β e ≤ 1 := by nlinarith [hp e]
  have h6 := hp e
  rw [hm] at h5 h6 ⊢
  have b1 : 0 ≤ m := by exact_mod_cast h6
  have b2 : m ≤ 1 := by exact_mod_cast h5
  rcases (by omega : m = 0 ∨ m = 1) with h | h <;> rw [h] <;> simp
omit hl

theorem ip_simple (i j : B) : ip M (α i) (α j) = -(2 * Real.cos (Real.pi / M i j)) := by
  unfold ip; rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring

theorem adj_iff {i j : B} : (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  rw [coxeterGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h2 | h2⟩
    · exact ⟨h, h2⟩
    · exact ⟨h, by rwa [M.symmetric j i] at h2⟩
  · rintro ⟨h, h2⟩; exact ⟨h, Or.inl h2⟩

theorem lab {i j : B} : (M i j = 2 → ip M (α i) (α j) = 0) ∧ (M i j = 3 → ip M (α i) (α j) = -1) ∧ (M i j = 4 → ip M (α i) (α j) = -√2) ∧ (M i j = 6 → ip M (α i) (α j) = -√3) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [ip_simple, h]
  · norm_num
  · push_cast; rw [Real.cos_pi_div_three]; norm_num
  · push_cast; rw [Real.cos_pi_div_four]; ring
  · push_cast; rw [Real.cos_pi_div_six]; ring

theorem len_eq (hl : Len M ℓ) {i j : B} (h : ip M (α i) (α j) = -1) : ℓ i = ℓ j := by
  obtain ⟨a, ha⟩ := hl.2 i j
  obtain ⟨b, hb⟩ := hl.2 j i
  rw [FANPLACE.ip_symm, h] at hb
  rw [h] at ha
  have pi := hl.1 i
  have pj := hl.1 j
  have ha' : ℓ i = -a * ℓ j := by linarith
  have hb' : ℓ j = -b * ℓ i := by linarith
  have hab : a * b = 1 := by
    have : ℓ i * 1 = ℓ i * ((a * b : ℤ) : ℝ) := by push_cast; nth_rewrite 1 [ha']; rw [hb']; ring
    exact_mod_cast (mul_left_cancel₀ pi.ne' this).symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h | h
  · rw [h] at ha'; simp at ha'; linarith
  · rw [h] at ha'; simpa using ha'

theorem leave (hM : IsIrreducible M) {S : Set B} {u v : B} (hu : u ∈ S) (hv : v ∉ S) : ∃ a b, (coxeterGraph M).Adj a b ∧ a ∈ S ∧ b ∉ S := by
  obtain ⟨p⟩ := hM.2.preconnected u v
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart S hu hv
  exact ⟨d.fst, d.snd, d.adj, h1, h2⟩

theorem ip_nonpos {i j : B} (h : i ≠ j) : ip M (α i) (α j) ≤ 0 := by
  have := MOPOLY.gm_nonneg (M := M) i j
  unfold FANPLACE.Gm at this; rw [if_neg h] at this; linarith

theorem ip_adj (hcr : P6V.IsCryst M) {i j : B} (h : (coxeterGraph M).Adj i j) : ip M (α i) (α j) ≤ -1 := by
  obtain ⟨h1, h2⟩ := adj_iff.1 h
  obtain ⟨a2, a3, a4, a6⟩ := lab (M := M) (i := i) (j := j)
  rcases hcr i j h1 with h | h | h | h
  · exact absurd h h2
  · rw [a3 h]
  · rw [a4 h]; have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num); linarith
  · rw [a6 h]; have : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num); linarith

include cs in
/-- an edge of order 6 is the whole diagram -/
theorem no_six (hM : IsIrreducible M) (hcr : P6V.IsCryst M) {p q r : B} (h6 : M p q = 6) (hpq : p ≠ q) (h1 : r ≠ p) (h2 : r ≠ q) : False := by
  obtain ⟨a, b, hab, ha, hb⟩ := leave hM (S := {p, q}) (u := p) (v := r) (by simp) (by simp [h1, h2])
  have key : ∀ a c : B, a ≠ c → M a c = 6 → (coxeterGraph M).Adj a b → b ≠ a → b ≠ c → False := by
    intro a c hac h6 hab h1 h2
    have h3 := ip_adj hcr hab
    have h4 := (lab (M := M) (i := a) (j := c)).2.2.2 h6
    have h5 := ip_nonpos (M := M) (Ne.symm h2)
    have hv : (2 : ℝ) • α a + √3 • α c + α b ≠ 0 := by
      intro h
      have := DFunLike.congr_fun h b
      simp [sr_ne (Ne.symm h1), sr_ne (Ne.symm h2), sr_self] at this
    have hp := ip_pos cs hv
    have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have s0 : 0 ≤ √3 := Real.sqrt_nonneg _
    have d : ∀ i, ip M (α i) (α i) = 2 := fun i => by have := ip_self cs 1 i; simpa using this
    have e : ip M ((2 : ℝ) • α a + √3 • α c + α b) ((2 : ℝ) • α a + √3 • α c + α b) = 4 * ip M (α a) (α a) + (√3 * √3) * ip M (α c) (α c) + ip M (α b) (α b)
        + 4 * √3 * ip M (α a) (α c) + 4 * ip M (α a) (α b) + 2 * √3 * ip M (α c) (α b) := by
      unfold ip
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [F16.Glue.geometricForm_comm (α c) (α a), F16.Glue.geometricForm_comm (α b) (α a), F16.Glue.geometricForm_comm (α b) (α c)]
      ring
    rw [e, d, d, d, h4] at hp
    nlinarith [mul_nonneg s0 (neg_nonneg.2 h5)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
  rcases ha with rfl | rfl
  · exact key a q hpq h6 hab hb.1 hb.2
  · exact key a p hpq.symm (by rw [M.symmetric]; exact h6) hab hb.2 hb.1

include cs in
/-- Lemma 2: each node of the length of `e0` is joined to a node of this length by an edge of order 3 -/
theorem nbr_ex (hM : IsIrreducible M) (hcr : P6V.IsCryst M) (hl : Len M ℓ) {e1 : B} (h1 : ip M (α e0) (α e1) = -1) {p : B} (hp : ℓ p = ℓ e0) :
    ∃ q, ℓ q = ℓ e0 ∧ ip M (α p) (α q) = -1 := by
  by_contra hno
  push Not at hno
  have hl1 : ℓ e1 = ℓ e0 := (len_eq hl h1).symm
  have d : ∀ i, ip M (α i) (α i) = 2 := fun i => by have := ip_self cs 1 i; simpa using this
  have hp0 : p ≠ e0 := fun h => hno e1 hl1 (h ▸ h1)
  have hne3 : ∀ i, M p i ≠ 3 := fun i h => by
    have := (lab (M := M) (i := p) (j := i)).2.1 h
    exact hno i ((len_eq hl this).symm.trans hp) this
  have hne6 : ∀ i, i ≠ p → M p i ≠ 6 := fun i hi h => by
    refine no_six cs hM hcr h (Ne.symm hi) (r := e0) (Ne.symm hp0) ?_
    rintro rfl
    refine no_six cs hM hcr h hp0 (r := e1) ?_ ?_
    · rintro rfl; exact hno e0 rfl (by rw [FANPLACE.ip_symm]; exact h1)
    · rintro rfl; rw [d] at h1; norm_num at h1
  -- a root of the kind with the pairing -1
  obtain ⟨β, hβ, hβp⟩ : ∃ β, Lg cs ℓ e0 β ∧ ip M (α p) β = -1 := by
    let A : Set B := {i | ∃ w : W, ip M (α i) (ρ w (α e0)) ≠ 0}
    have hA : p ∈ A := by
      by_contra hpA
      obtain ⟨a, b, hab, ⟨w, hw⟩, hb⟩ := leave hM (S := A) (u := e0) (v := p) ⟨1, by simp [d]⟩ hpA
      apply hb
      by_cases h : ip M (α b) (ρ w (α e0)) = 0
      · refine ⟨cs.simple a * w, ?_⟩
        rw [F16.Glue.geometricRepresentation_mul_apply, refl_apply, FANPLACE.ip_symm, FANPLACE.ip_sub, FANPLACE.ip_smul, FANPLACE.ip_symm _ (α b), h, zero_sub, neg_ne_zero]
        exact mul_ne_zero hw (by have := ip_adj hcr hab; linarith)
      · exact ⟨w, h⟩
    obtain ⟨w, hw⟩ := hA
    have hx : Lg cs ℓ e0 (ρ w (α e0)) := ⟨w, e0, rfl, rfl⟩
    have hαp : Lg cs ℓ e0 (α p) := ⟨1, p, hp, by simp⟩
    have hy : Lg cs ℓ e0 (ρ w (α e1)) := ⟨w, e1, hl1, rfl⟩
    have hxy : ip M (ρ w (α e0)) (ρ w (α e1)) = -1 := by rw [FANPLACE.ip_rep, h1]
    by_cases c1 : α p = ρ w (α e0)
    · exact ⟨_, hy, by rw [c1, hxy]⟩
    by_cases c2 : α p = -ρ w (α e0)
    · exact ⟨_, lg_neg cs hy, by rw [c2, FANPLACE.ip_neg, FANPLACE.ip_neg', hxy]; norm_num⟩
    obtain ⟨m, hm⟩ := lg_ip cs hl hαp hx
    have b1 := lg_le_one cs hl hαp hx c1
    have b2 := lg_le_one cs hl hαp (lg_neg cs hx) c2
    rw [FANPLACE.ip_neg'] at b2
    rw [hm] at b1 b2 hw
    have b1' : m ≤ 1 := by exact_mod_cast b1
    have b2' : -m ≤ 1 := by exact_mod_cast b2
    have b3 : m ≠ 0 := by rintro rfl; simp at hw
    rcases (by omega : m = 1 ∨ m = -1) with h | h
    · exact ⟨_, lg_neg cs hx, by rw [FANPLACE.ip_neg', hm, h]; norm_num⟩
    · exact ⟨_, hx, by rw [hm, h]; norm_num⟩
  -- parity
  have hev : ∀ i, ∃ c : ℤ, β i * ip M (α i) (α p) = 2 * c := by
    intro i
    by_cases hip : i = p
    · subst hip
      obtain ⟨m, hm⟩ := (lg_int cs hl hβ hp).1
      exact ⟨m, by rw [d, hm]; ring⟩
    rcases hcr p i (Ne.symm hip) with h | h | h | h
    · exact ⟨0, by rw [FANPLACE.ip_symm, (lab (M := M) (i := p) (j := i)).1 h]; simp⟩
    · exact absurd h (hne3 i)
    · have hv := (lab (M := M) (i := p) (j := i)).2.2.1 h
      rw [FANPLACE.ip_symm] at hv
      have hαp : Lg cs ℓ e0 (α p) := ⟨1, p, hp, by simp⟩
      have p0 := hl.1 e0
      have pi := hl.1 i
      obtain ⟨a, ha⟩ := lg_coord cs hl hβ i
      obtain ⟨m, hm⟩ := lg_pair cs hl hαp i
      obtain ⟨b, hb⟩ := lg_coord cs (len_dual hl) (lg_dual cs hβ) i
      obtain ⟨n, hn⟩ := lg_pair cs (len_dual hl) (lg_dual cs hαp) i
      try simp only at hb hn
      have hb' : β i * ℓ i = b * ℓ e0 := by field_simp at hb; linarith
      have hn' : ip M (α i) (α p) * ℓ i = n * ℓ e0 := by field_simp at hn; linarith
      have hpp : (ℓ e0 * ℓ i) ≠ 0 := by positivity
      have t1 : β i * ip M (α i) (α p) = ((a * n : ℤ) : ℝ) := by
        apply mul_right_cancel₀ hpp; push_cast; linear_combination (ip M (α i) (α p) * ℓ i) * ha + (a * ℓ i) * hn'
      have t2 : β i * ip M (α i) (α p) = ((b * m : ℤ) : ℝ) := by
        apply mul_right_cancel₀ hpp; push_cast; linear_combination (ip M (α i) (α p) * ℓ e0) * hb' + (b * ℓ e0) * hm
      have t3 : m * n = 2 := by
        have : ip M (α i) (α p) * ip M (α i) (α p) = ((m * n : ℤ) : ℝ) := by
          apply mul_right_cancel₀ hpp; push_cast; linear_combination (ip M (α i) (α p) * ℓ i) * hm + (m * ℓ i) * hn'
        rw [hv, neg_mul_neg, Real.mul_self_sqrt (by norm_num)] at this
        exact_mod_cast this.symm
      rcases (Int.prime_two.dvd_mul).1 (Dvd.intro_left 1 (by rw [t3]; norm_num) : (2 : ℤ) ∣ m * n) with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨b * c, by rw [t2, hc]; push_cast; ring⟩
      · exact ⟨a * c, by rw [t1, hc]; push_cast; ring⟩
    · exact absurd h (hne6 i hip)
  choose c hc using hev
  rw [FANPLACE.ip_symm, ip_expand, Finset.sum_congr rfl fun i _ => hc i, ← Finset.mul_sum] at hβp
  have : 2 * ∑ i, c i = -1 := by exact_mod_cast hβp
  omega
end PartB
end MOORDERS

/-! ### part C -/
namespace MOORDERS
section PartC
open F1 F16 F74 FANCHAR Polynomial
open FANPLACE (Pl dd ll ip Gm Fam Fs)
open MOPOLY (At MoPoly Labels)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "α" => (F16.simpleRoot : B → B →₀ ℝ)

include cs hω in
theorem ip_om (v : B →₀ ℝ) (i : B) : ip M v ((1 / 2 : ℝ) • ω i) = v i := by
  rw [ip_expand, Finset.sum_eq_single i]
  · unfold ip; rw [map_smul, hω i i, if_pos rfl]; norm_num
  · intro j _ hj; unfold ip; rw [map_smul, hω i j, if_neg hj]; simp
  · exact fun h => absurd (Finset.mem_univ i) h

variable {ℓ : B → ℝ} (hl : Len M ℓ) {e0 : B}

include hM hω in
/-- the root `d_y` in the frame of `a`: a positive root, with the coefficient `⟨d_y, l_a⟩` at the node of `a` -/
theorem coef {a y : ℤ × B} (hy : Pl χ y) (h0 : a.1 ≤ y.1) (h1 : y.1 ≤ a.1 + χ.order - 1) :
    ∃ b : B →₀ ℝ, (∀ i, 0 ≤ b i) ∧ dd χ y = ρ (Fs χ a.1) b ∧ ip M (dd χ y) (ll χ ω a) = b a.2 ∧ (ℓ y.2 = ℓ e0 → Lg cs ℓ e0 b) := by
  obtain ⟨b, hb, hd⟩ := ((FANPLACE.unitProof_FANPLACE.2.2.1 B W M cs hM χ ω hω a.1).2.2.1 (dd χ y)).2 ⟨y, hy, h0, h1, rfl⟩
  refine ⟨b, hb.2, hd, ?_, fun h => ⟨(Fs χ a.1)⁻¹ * Fs χ y.1, y.2, h, ?_⟩⟩
  · rw [hd]; unfold ll; rw [FANPLACE.ip_rep, ip_om cs hω]
  · rw [F16.Glue.geometricRepresentation_mul_apply]
    apply F16.Glue.geometricRepresentation_apply_injective cs (Fs χ a.1)
    rw [F16.Glue.geometricRepresentation_apply_inv_apply, ← hd]; rfl

include hM hω hl in
/-- at two consecutive times not all the numbers `⟨d_y, l_a⟩` at the nodes of this length are zero -/
theorem two_times {a : ℤ × B} (ha : Pl χ a) (hae : ℓ a.2 = ℓ e0) (s : ℤ) : ∃ y : ℤ × B, Pl χ y ∧ ℓ y.2 = ℓ e0 ∧ (y.1 = s - 1 ∨ y.1 = s - 2) ∧ ip M (dd χ y) (ll χ ω a) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hb : Lg cs ℓ e0 (ρ ((Fs χ s)⁻¹ * Fs χ a.1) (α a.2)) := ⟨_, a.2, hae, rfl⟩
  refine lg_supp cs hl hb fun i hi => ?_
  have e : dd χ a = ρ (Fs χ s) (ρ ((Fs χ s)⁻¹ * Fs χ a.1) (α a.2)) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply]; rfl
  rw [← ip_om cs hω, ← FANPLACE.ip_rep cs (Fs χ s), ← e]
  have key : ∀ z : ℤ × B, Pl χ z → z.2 = i → (z.1 = s ∨ z.1 = s + 1) → ip M (dd χ a) (ll χ ω z) = 0 := by
    intro z hz hzi ht
    have hz' : Pl χ (z.1 - 2, z.2) := MOPOLY.pl_of_par cs χ (u := z.1) (k := z.2) hz (by omega)
    have h1 := FANPLACE.n4b cs χ hM hω ha hz'
    simp only [sub_add_cancel] at h1
    have h2 := hno (z.1 - 2, z.2) hz' (by rw [hzi]; exact hi) (by simp only; omega)
    rw [h2, neg_zero] at h1; exact h1
  rcases FANPLACE.par cs χ s i with h | h
  · exact key (s, i) h rfl (Or.inl rfl)
  · rw [FANPLACE.Fw cs χ hω h]; exact key (s + 1, i) h rfl (Or.inr rfl)

include hM hω in
theorem adj_val {t : ℤ} {e p : B} (he : Pl χ (t, e)) (h : (coxeterGraph M).Adj e p) : ip M (dd χ (t + 1, p)) (ll χ ω (t, e)) = Gm M p e := by
  have hp : Pl χ (t + 1, p) := MOPOLY.pl_adj cs χ he h
  have hp' : Pl χ (t - 1, p) := MOPOLY.pl_of_par cs χ hp (by omega)
  have h5 := FANPLACE.n5 cs χ hp'
  simp only [show t - 1 + 2 = t + 1 by ring, show t - 1 + 1 = t by ring] at h5
  have h6 := congrArg (fun v => ip M v (ll χ ω (t, e))) h5
  simp only [FANPLACE.ip_add, FANPLACE.ip_sum, FANPLACE.ip_smul] at h6
  rw [FANPLACE.n3 cs χ hM hω hp' he (Or.inl (by simp only; ring)), add_zero, Finset.sum_eq_single e] at h6
  · rw [h6, FANPLACE.n1e cs χ hM hω he he rfl, if_pos rfl, mul_one]
  · intro j _ hj
    by_cases hg : Gm M p j = 0
    · rw [hg, zero_mul]
    · have hP : Pl χ (t, j) := by
        have := MOPOLY.pl_adj cs χ hp' (MOPOLY.gm_adj hg)
        rwa [sub_add_cancel] at this
      rw [FANPLACE.n1e cs χ hM hω hP he rfl, if_neg (fun h => hj (Prod.ext_iff.1 h).2), mul_zero]
  · exact fun h => absurd (Finset.mem_univ e) h

theorem sq_add (u v : B →₀ ℝ) : ip M (u + v) (u + v) = ip M u u + 2 * ip M u v + ip M v v := by
  unfold ip
  simp only [map_add, LinearMap.add_apply]
  rw [F16.Glue.geometricForm_comm v u]; ring

theorem sq_sub (u v : B →₀ ℝ) : ip M (u - v) (u - v) = ip M u u - 2 * ip M u v + ip M v v := by
  unfold ip
  simp only [map_sub, LinearMap.sub_apply]
  rw [F16.Glue.geometricForm_comm v u]; ring

theorem gm_of {i j : B} (h : ip M (α i) (α j) = -1) : Gm M i j = 1 ∧ (coxeterGraph M).Adj i j := by
  have hne : i ≠ j := by
    rintro rfl
    unfold ip at h; rw [F16.Glue.geometricForm_simpleRoot_self] at h; norm_num at h
  have h1 : Gm M i j = 1 := by unfold Gm; rw [if_neg hne, h]; norm_num
  exact ⟨h1, MOPOLY.gm_adj (by rw [h1]; norm_num)⟩

theorem pl_ex (e : B) : ∃ t : ℤ, Pl χ (t, e) := by
  cases h : χ.colour e
  · exact ⟨0, by unfold Pl; simp [h]⟩
  · exact ⟨1, by unfold Pl; simp [h]⟩

include hM hω in
/-- Lemma 4, for `3 ≤ k ≤ h - 1` -/
theorem lemma4 (hcr : P6V.IsCryst M) {e1 : B} (h1 : ip M (α e0) (α e1) = -1) {k : ℤ} (hk : 3 ≤ k) (hk' : k ≤ χ.order - 1) :
    ∃ s y : ℤ × B, Pl χ s ∧ Pl χ y ∧ (y.1 - s.1 = k - 1 ∨ y.1 - s.1 = k - 3) ∧ ip M (dd χ y) (ll χ ω s) = 1 := by
  obtain ⟨ℓ, hl⟩ := len_ex cs hcr
  obtain ⟨w, hd⟩ := dom_ex cs e0
  obtain ⟨e, he, he1⟩ := node_ex cs hl (len_eq hl h1).symm h1 hd
  set θ := ρ w (α e0) with hθ
  have hLθ : Lg cs ℓ e0 θ := ⟨w, e0, rfl, rfl⟩
  obtain ⟨t, ht⟩ := pl_ex cs χ e
  by_contra hno
  push Not at hno
  have hH : ∀ y, Pl χ y → (y.1 = t + k - 1 ∨ y.1 = t + k - 3) → ip M (dd χ y) (ll χ ω (t, e)) ≠ 1 := fun y hy hyt => hno (t, e) y ht hy (by simp only; omega)
  -- a value that is not zero is at the dominant root
  have hV : ∀ y, Pl χ y → ℓ y.2 = ℓ e0 → (y.1 = t + k - 1 ∨ y.1 = t + k - 3) → ip M (dd χ y) (ll χ ω (t, e)) ≠ 0 → dd χ y = ρ (Fs χ t) θ ∧ 2 ≤ ip M (dd χ y) (ll χ ω (t, e)) := by
    intro y hy hyl hyt hne
    obtain ⟨b, hb, hdb, hv, hLb⟩ := coef cs χ hM hω (ℓ := ℓ) (e0 := e0) (a := (t, e)) hy (by simp only; omega) (by simp only; omega)
    have hLb := hLb hyl
    have h1' := hH y hy hyt
    simp only at hdb hv
    rw [hv] at hne h1' ⊢
    have hbθ : b = θ := by
      by_contra hbθ
      rcases coef_le cs hl hLθ hd he he1 hLb hb hbθ with h | h
      · exact hne h
      · exact h1' h
    obtain ⟨m, hm⟩ := (lg_int cs hl hLb he).1
    refine ⟨by rw [hdb, hbθ], ?_⟩
    have h0 := hb e
    rw [hm] at h0 hne h1' ⊢
    have c1 : 0 ≤ m := by exact_mod_cast h0
    have c2 : m ≠ 0 := by rintro rfl; simp at hne
    have c3 : m ≠ 1 := by rintro rfl; simp at h1'
    exact_mod_cast (by omega : (2 : ℤ) ≤ m)
  have hU : ∀ y y', Pl χ y → Pl χ y' → ℓ y.2 = ℓ e0 → ℓ y'.2 = ℓ e0 → y.1 = t + k - 1 → y'.1 = t + k - 3 → ip M (dd χ y) (ll χ ω (t, e)) ≠ 0 → ip M (dd χ y') (ll χ ω (t, e)) ≠ 0 → False := by
    intro y y' hy hy' l l' c c' h h'
    have e1 := (hV y hy l (Or.inl c) h).1
    have e2 := (hV y' hy' l' (Or.inr c') h').1
    have := FANPLACE.dd_inj cs χ hM hy hy' (by omega) (by omega) (e1.trans e2.symm)
    rw [this] at c; omega
  by_cases hA : ∃ p, Pl χ (t + k - 2, p) ∧ ℓ p = ℓ e0 ∧ ip M (dd χ (t + k - 2, p)) (ll χ ω (t, e)) ≠ 0
  · obtain ⟨p, hp, hpl, hpv⟩ := hA
    obtain ⟨q, hq, hpq⟩ := nbr_ex cs hM hcr hl h1 hpl
    rw [FANPLACE.ip_symm] at hpq
    obtain ⟨g1, g2⟩ := gm_of hpq
    have hy : Pl χ (t + k - 1, q) := by have := MOPOLY.pl_adj cs χ hp g2.symm; rwa [show t + k - 2 + 1 = t + k - 1 by ring] at this
    have hy' : Pl χ (t + k - 3, q) := MOPOLY.pl_of_par cs χ hy (by omega)
    have h5 := FANPLACE.n5 cs χ hy'
    simp only [show t + k - 3 + 2 = t + k - 1 by ring, show t + k - 3 + 1 = t + k - 2 by ring] at h5
    have h6 := congrArg (fun v => ip M v (ll χ ω (t, e))) h5
    simp only [FANPLACE.ip_add, FANPLACE.ip_sum, FANPLACE.ip_smul] at h6
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ Gm M q j * ip M (dd χ (t + k - 2, j)) (ll χ ω (t, e)) := fun j _ => by
      by_cases hg : Gm M q j = 0
      · rw [hg, zero_mul]
      · have hP : Pl χ (t + k - 2, j) := by
          have := MOPOLY.pl_adj cs χ hy' (MOPOLY.gm_adj hg)
          rwa [show t + k - 3 + 1 = t + k - 2 by ring] at this
        exact mul_nonneg (MOPOLY.gm_nonneg _ _) (FANPLACE.n1 cs χ hM hω hP ht (by simp only; omega) (by simp only; omega))
    have h7 := Finset.single_le_sum hnn (Finset.mem_univ p)
    simp only [g1, one_mul] at h7
    have h8 : 0 < ip M (dd χ (t + k - 2, p)) (ll χ ω (t, e)) := lt_of_le_of_ne (FANPLACE.n1 cs χ hM hω hp ht (by simp only; omega) (by simp only; omega)) (Ne.symm hpv)
    rw [← h6] at h7
    -- the difference of the two values is the product of two roots
    have h9 : ip M (dd χ (t + k - 1, q)) (dd χ (t, e)) = ip M (dd χ (t + k - 1, q)) (ll χ ω (t, e)) - ip M (dd χ (t + k - 3, q)) (ll χ ω (t, e)) := by
      have a1 := FANPLACE.n4a cs χ hM hω ht
      have a2 := FANPLACE.dd_2 cs χ (t + k - 3, q)
      simp only [show t + k - 3 + 2 = t + k - 1 by ring] at a2
      rw [a1, FANPLACE.ip_symm, FANPLACE.ip_sub, FANPLACE.ip_symm, sub_right_inj, a2, FANPLACE.ip_rep, FANPLACE.ip_symm]
    have hs : ∀ z : ℤ × B, ip M (dd χ z) (dd χ z) = 2 := fun z => ip_self cs _ _
    by_cases hv : ip M (dd χ (t + k - 1, q)) (ll χ ω (t, e)) = 0
    · have hv' : ip M (dd χ (t + k - 3, q)) (ll χ ω (t, e)) ≠ 0 := by intro h; rw [hv, h] at h7; linarith
      have h2 := (hV _ hy' hq (Or.inr rfl) hv').2
      obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
      have hz : dd χ (t + k - 1, q) + dd χ (t, e) = 0 := by
        by_contra hne
        have := ip_pos cs hne
        rw [sq_add, hs, hs, h9, hv] at this
        linarith
      have h3 := FANPLACE.dd_h cs χ hM hst (t, e)
      have := FANPLACE.dd_inj cs χ hM hy (FANPLACE.pl_h cs χ hM hst ht) (by simp only; omega) (by simp only; omega) ((eq_neg_of_add_eq_zero_left hz).trans h3.symm)
      have := (Prod.ext_iff.1 this).1
      simp only at this; omega
    · have hv' : ip M (dd χ (t + k - 3, q)) (ll χ ω (t, e)) = 0 := by
        by_contra h; exact hU _ _ hy hy' hq hq rfl rfl hv h
      have h2 := (hV _ hy hq (Or.inl rfl) hv).2
      have hz : dd χ (t + k - 1, q) - dd χ (t, e) = 0 := by
        by_contra hne
        have := ip_pos cs hne
        rw [sq_sub, hs, hs, h9, hv'] at this
        linarith
      have := FANPLACE.dd_inj cs χ hM hy ht (by simp only; omega) (by simp only; omega) (sub_eq_zero.1 hz)
      have := (Prod.ext_iff.1 this).1
      simp only at this; omega
  · push Not at hA
    obtain ⟨y, hy, hyl, hyt, hyv⟩ := two_times cs χ hM hω hl ht he (t + k)
    obtain ⟨y', hy', hyl', hyt', hyv'⟩ := two_times cs χ hM hω hl ht he (t + k - 1)
    have c : y.1 = t + k - 1 := by
      rcases hyt with h | h
      · exact h
      · refine absurd (hA y.2 ?_ hyl) ?_ <;> rw [← h]
        · exact hy
        · exact hyv
    have c' : y'.1 = t + k - 3 := by
      rcases hyt' with h | h
      · refine absurd (hA y'.2 ?_ hyl') ?_ <;> rw [show t + k - 2 = y'.1 by omega]
        · exact hy'
        · exact hyv'
      · omega
    exact hU y y' hy hy' hyl hyl' c c' hyv hyv'

include hM hω in
/-- each `k` from 2 to `h + 1` is reached -/
theorem reach (hcr : P6V.IsCryst M) {e1 : B} (h1 : ip M (α e0) (α e1) = -1) {k : ℤ} (hk : 2 ≤ k) (hk' : k ≤ χ.order + 1) :
    ∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ Chebyshev.S ℝ (k - 1) ∣ P := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  obtain ⟨g1, g2⟩ := gm_of h1
  have h3 : (3 : ℤ) ≤ χ.order := by
    have := MOPOLY.dist_bound cs χ hM hω e0 e1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 g2] at this; exact_mod_cast this
  obtain ⟨t, ht⟩ := pl_ex cs χ e0
  have ht' : Pl χ (t - 2, e0) := MOPOLY.pl_of_par cs χ ht (by omega)
  rcases (by omega : k = 2 ∨ (3 ≤ k ∧ k ≤ χ.order - 1) ∨ (3 ≤ k ∧ k = χ.order) ∨ k = χ.order + 1) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · have := (cor1 cs χ hM hω ht (MOPOLY.pl_adj cs χ ht g2) (by simp only; omega) (by simp only; omega) (by rw [adj_val cs χ hM hω ht g2, MOPOLY.gm_symm, g1])).1
    simp only [add_sub_cancel_left] at this
    rw [h]; exact this
  · obtain ⟨s, y, hs, hy, hsy, hv⟩ := lemma4 cs χ hM hω hcr h1 h h'
    have := cor1 cs χ hM hω hs hy (by omega) (by omega) hv
    rcases hsy with e | e
    · rw [e] at this; exact this.1
    · rw [e, show k - 3 + 2 = k - 1 by ring] at this; exact this.2
  · have hz : Pl χ (t - 3, e1) := by
      have := MOPOLY.pl_adj cs χ ht g2; exact MOPOLY.pl_of_par cs χ this (by omega)
    have hv := adj_val cs χ hM hω hz g2.symm
    rw [show t - 3 + 1 = t - 2 by ring, g1] at hv
    have hn := FANPLACE.n4b cs χ hM hω hz ht'
    simp only [sub_add_cancel] at hn
    rw [hv] at hn
    have := (cor1 cs χ hM hω ht (FANPLACE.pl_h cs χ hM hst hz) (by simp only; omega) (by simp only; omega) (by rw [FANPLACE.dd_h cs χ hM hst (t - 3, e1), FANPLACE.ip_neg, hn, neg_neg])).2
    simp only at this
    rwa [show t - 3 + (χ.order : ℤ) - t + 2 = k - 1 by omega] at this
  · have hn := FANPLACE.n4b cs χ hM hω ht' ht'
    simp only [sub_add_cancel] at hn
    rw [FANPLACE.n1e cs χ hM hω ht' ht' rfl, if_pos rfl] at hn
    have := (cor1 cs χ hM hω ht (FANPLACE.pl_h cs χ hM hst ht') (by simp only; omega) (by simp only; omega) (by rw [FANPLACE.dd_h cs χ hM hst (t - 2, e0), FANPLACE.ip_neg, hn, neg_neg])).2
    simp only at this
    rwa [show t - 2 + (χ.order : ℤ) - t + 2 = k - 1 by omega] at this
end PartC
end MOORDERS

/-! ### part D -/
namespace MOORDERS
section PartD
open F1 F16 F74 FANCHAR Polynomial
open MOPOLY (MoPoly)

/-- `[k]` is zero at `2 cos (j π / k)` -/
theorem S_zero {k j : ℕ} (h0 : 0 < j) (h1 : j < k) : (Chebyshev.S ℝ ((k : ℤ) - 1)).eval (2 * Real.cos (j * Real.pi / k)) = 0 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hj : (0 : ℝ) < j := by exact_mod_cast h0
  have h := Chebyshev.S_two_mul_real_cos (j * Real.pi / k) ((k : ℤ) - 1)
  have hs : 0 < Real.sin (j * Real.pi / k) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; positivity
    · rw [div_lt_iff₀ hk, mul_comm]; exact mul_lt_mul_of_pos_left (by exact_mod_cast h1) Real.pi_pos
  rw [show ((((k : ℤ) - 1 : ℤ) : ℝ) + 1) * (j * Real.pi / k) = j * Real.pi by push_cast; field_simp; ring, Real.sin_nat_mul_pi] at h
  exact (mul_eq_zero.1 h).resolve_right hs.ne'

theorem Psi_dvd {q : ℕ} {Q : ℚ[X]} {P : ℝ[X]} (h : Q.map (algebraMap ℚ ℝ) = P) (h0 : P.eval (2 * Real.cos (2 * Real.pi / q)) = 0) : Psi q ∣ P := by
  rw [← h]
  refine Polynomial.map_dvd _ (minpoly.dvd _ _ ?_)
  rwa [aeval_def, ← eval_map, h]

theorem S_rat (n : ℤ) : (Chebyshev.S ℚ n).map (algebraMap ℚ ℝ) = Chebyshev.S ℝ n := Chebyshev.map_S _ _

/-- `2 cos (2 π / q)` is a root of `C_q - 2` -/
theorem Psi_dvd_C (q : ℕ) (hq : 0 < q) : Psi q ∣ Chebyshev.C ℝ q - 2 := by
  refine Psi_dvd (Q := Chebyshev.C ℚ q - 2) (by simp [Polynomial.map_sub, Chebyshev.map_C]) ?_
  have hk : (0 : ℝ) < q := by exact_mod_cast hq
  rw [eval_sub, Chebyshev.C_two_mul_real_cos]
  push_cast
  rw [show (q : ℝ) * (2 * Real.pi / q) = 2 * Real.pi by field_simp, Real.cos_two_pi]
  norm_num

theorem cos_int (q : ℕ) (hq : 0 < q) : IsIntegral ℚ (2 * Real.cos (2 * Real.pi / q)) := by
  have hk : (0 : ℝ) < q := by exact_mod_cast hq
  by_contra hn
  have h := Psi_dvd_C q hq
  unfold Psi at h
  rw [minpoly.eq_zero hn, Polynomial.map_zero, zero_dvd_iff] at h
  have h2 := congrArg (eval (2 * Real.cos (Real.pi / q))) h
  rw [eval_sub, Chebyshev.C_two_mul_real_cos] at h2
  push_cast at h2
  rw [show (q : ℝ) * (Real.pi / q) = Real.pi by field_simp, Real.cos_pi] at h2
  norm_num at h2

/-- the conjugates `2 cos (2 π p / q)`, `p` prime to `q` -/
theorem Psi_conj {q p : ℕ} (hq : 0 < q) (hp : p.Coprime q) : (Psi q).eval (2 * Real.cos (2 * Real.pi * p / q)) = 0 := by
  have hirr : Irreducible (cyclotomic q ℚ) := cyclotomic.irreducible_rat hq
  have := Fact.mk hirr
  have hζ := Complex.isPrimitiveRoot_exp q hq.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / q) with hζd
  have root : ∀ p : ℕ, p.Coprime q → (cyclotomic q ℚ).eval₂ (algebraMap ℚ ℂ) (ζ ^ p) = 0 := fun p hp => by
    rw [← eval_map, map_cyclotomic]
    exact (hζ.pow_of_coprime p hp).isRoot_cyclotomic hq
  have val : ∀ p : ℕ, ζ ^ p + (ζ ^ p)⁻¹ = ((2 * Real.cos (2 * Real.pi * p / q) : ℝ) : ℂ) := fun p => by
    push_cast
    rw [hζd, ← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.two_cos]
    congr 2 <;> ring
  let f : ∀ p : ℕ, p.Coprime q → (AdjoinRoot (cyclotomic q ℚ) →ₐ[ℚ] ℂ) := fun p hp => AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℂ) (ζ ^ p) (root p hp)
  have hf : ∀ p hp, f p hp (AdjoinRoot.root _ + (AdjoinRoot.root _)⁻¹) = ((2 * Real.cos (2 * Real.pi * p / q) : ℝ) : ℂ) := fun p hp => by
    rw [← val, map_add, map_inv₀]
    have : f p hp (AdjoinRoot.root _) = ζ ^ p := AdjoinRoot.liftAlgHom_root ..
    rw [this]
  set ψ := minpoly ℚ (2 * Real.cos (2 * Real.pi / q)) with hψ
  have e1 : aeval ((2 * Real.cos (2 * Real.pi * (1 : ℕ) / q) : ℝ) : ℂ) ψ = 0 := by
    have h := minpoly.aeval ℚ (2 * Real.cos (2 * Real.pi / q))
    have h2 := aeval_algebraMap_apply ℂ (2 * Real.cos (2 * Real.pi / q)) ψ
    rw [h, map_zero] at h2
    simpa using h2
  rw [← hf 1 (Nat.coprime_one_left q), aeval_algHom_apply] at e1
  have e2 := (f 1 (Nat.coprime_one_left q)).toRingHom.injective (e1.trans (map_zero _).symm)
  have e3 : aeval ((2 * Real.cos (2 * Real.pi * p / q) : ℝ) : ℂ) ψ = 0 := by
    rw [← hf p hp, aeval_algHom_apply, e2, map_zero]
  have h2 := aeval_algebraMap_apply ℂ (2 * Real.cos (2 * Real.pi * p / q)) ψ
  have e4 : algebraMap ℝ ℂ (aeval (2 * Real.cos (2 * Real.pi * p / q)) ψ) = 0 := by rw [← h2]; exact e3
  unfold Psi
  rw [eval_map, ← aeval_def]
  exact (map_eq_zero _).1 e4

/-- `Psi_q` divides `[k]` for `q = k` odd and for `q = 2k` -/
theorem Psi_dvd_S {h q : ℕ} (h3 : 3 ≤ q) (hr : InRange h q) : ∃ k : ℕ, 2 ≤ k ∧ k ≤ h + 1 ∧ Psi q ∣ Chebyshev.S ℝ ((k : ℤ) - 1) := by
  rcases hr with ⟨-, h2⟩ | ⟨⟨k, hk⟩, h2⟩
  · refine ⟨q, by omega, h2, Psi_dvd (S_rat _) ?_⟩
    have := S_zero (k := q) (j := 2) (by norm_num) (by omega)
    exact_mod_cast this
  · refine ⟨k, by omega, by omega, Psi_dvd (S_rat _) ?_⟩
    have := S_zero (k := k) (j := 1) (by norm_num) (by omega)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [show 2 * Real.pi / (q : ℝ) = (1 : ℕ) * Real.pi / k by rw [hk]; push_cast; field_simp; ring]
    exact this

theorem cos_cmp {k h : ℕ} (hk : 2 ≤ k) (h1 : 2 * Real.cos (Real.pi / k) ≤ 2 * Real.cos (Real.pi / ((h : ℝ) + 1))) : k ≤ h + 1 := by
  by_contra hc
  push Not at hc
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h0 : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have h2 : (h : ℝ) + 1 < k := by exact_mod_cast hc
  have h3 : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by have := Real.pi_pos; positivity) (div_le_self Real.pi_pos.le h3) (div_lt_div_of_pos_left Real.pi_pos h0 h2)
  linarith

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
theorem rad_real {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P : ℝ[X]} (hP : MoPoly χ a a' P) {x : ℝ} (hx : P.eval x = 0) :
    |x| ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) := by
  have := rad cs χ hM ha ha' hP (z := (x : ℂ)) (by
    rw [IsRoot, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, hx, map_zero])
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

include hM in
/-- the range of `k` -/
theorem k_le {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P : ℝ[X]} (hP : MoPoly χ a a' P) {k : ℕ} (hd : Chebyshev.S ℝ ((k : ℤ) - 1) ∣ P) : k ≤ χ.order + 1 := by
  by_cases hk : 2 ≤ k
  · refine cos_cmp hk ((le_abs_self _).trans (rad_real cs χ hM ha ha' hP ?_))
    have := S_zero (k := k) (j := 1) (by norm_num) (by omega)
    rw [Nat.cast_one, one_mul] at this
    exact eval_eq_zero_of_dvd_of_eval_eq_zero hd this
  · omega

include hM in
/-- the range of `q` -/
theorem q_le {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P : ℝ[X]} (hP : MoPoly χ a a' P) {q : ℕ} (h3 : 3 ≤ q) (hd : Psi q ∣ P) : InRange χ.order q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rcases Nat.even_or_odd q with he | ho
  · right
    refine ⟨he, ?_⟩
    obtain ⟨k, hk⟩ := he
    have h1 := Psi_conj (q := q) (p := 1) (by omega) (Nat.coprime_one_left q)
    have h2 := (le_abs_self _).trans (rad_real cs χ hM ha ha' hP (eval_eq_zero_of_dvd_of_eval_eq_zero hd h1))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [show 2 * Real.pi * (1 : ℕ) / (q : ℝ) = Real.pi / k by rw [hk]; push_cast; field_simp; ring] at h2
    have := cos_cmp (by omega) h2
    omega
  · left
    refine ⟨ho, ?_⟩
    obtain ⟨p, hp⟩ := ho
    have hc : p.Coprime q := by
      rw [hp, Nat.coprime_mul_right_add_right p 1 2]
      exact Nat.coprime_one_right p
    have h1 := Psi_conj (q := q) (p := p) (by omega) hc
    have h2 := (neg_le_abs _).trans (rad_real cs χ hM ha ha' hP (eval_eq_zero_of_dvd_of_eval_eq_zero hd h1))
    rw [show 2 * Real.pi * (p : ℝ) / (q : ℝ) = Real.pi - Real.pi / q by
      have : (q : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      field_simp; rw [this]; ring, Real.cos_pi_sub] at h2
    exact cos_cmp (by omega) (by linarith)

include hM in
/-- Theorem 1 (1) -/
theorem thm1a (hcr : P6V.IsCryst M) (h3 : ∃ i j, M i j = 3) {k : ℕ} (hk : 1 ≤ k) :
    (∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ Chebyshev.S ℝ ((k : ℤ) - 1) ∣ P) ↔ k ≤ χ.order + 1 := by
  constructor
  · rintro ⟨a, a', P, ha, ha', hP, hd⟩
    exact k_le cs χ hM ha ha' hP hd
  · intro h
    obtain ⟨e0, e1, he⟩ := h3
    obtain ⟨ω, hω⟩ : ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω := F25.Glue.exists_isFundamentalWeights cs
    have h1 := (lab (M := M) (i := e0) (j := e1)).2.1 he
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h2
    · have h2 := SGINST.two_le_order cs χ hM
      obtain ⟨a, a', P, ha, ha', hP, -⟩ := reach cs χ hM hω hcr h1 (k := 2) le_rfl (by linarith [(by exact_mod_cast h2 : (2 : ℤ) ≤ χ.order)])
      exact ⟨a, a', P, ha, ha', hP, by simp⟩
    · exact reach cs χ hM hω hcr h1 (k := k) (by omega) (by omega)

include hM in
/-- Theorem 1 (2) -/
theorem thm1b (hcr : P6V.IsCryst M) (h3 : ∃ i j, M i j = 3) {q : ℕ} (hq : 3 ≤ q) :
    (∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ Psi q ∣ P) ↔ InRange χ.order q := by
  constructor
  · rintro ⟨a, a', P, ha, ha', hP, hd⟩
    exact q_le cs χ hM ha ha' hP hq hd
  · intro h
    obtain ⟨k, hk, hk', hd⟩ := Psi_dvd_S hq h
    obtain ⟨a, a', P, ha, ha', hP, hd'⟩ := (thm1a cs χ hM hcr h3 (k := k) (by omega)).2 hk'
    exact ⟨a, a', P, ha, ha', hP, hd.trans hd'⟩
end PartD
end MOORDERS

/-! ### part E -/
namespace MOORDERS
section PartE
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs)
open MOPOLY (At MoPoly)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "α" => (F16.simpleRoot : B → B →₀ ℝ)

include hM hω in
/-- two compatible labels: -/
theorem at_compat {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) {x y : ℤ × B} (hx : At χ a x) (hy : At χ b y) (h0 : y.1 ≤ x.1) (h1 : x.1 ≤ y.1 + χ.order + 1)
    (hne : a ≠ b) (h : Compat χ a b) : ip M (dd χ y) (ll χ ω x) = 0 := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have hR := FANPLACE.unitProof_FANPLACE.2.2.2.1 B W M cs hM χ ω hω st hst (fun x => ρ (χ.prod false) (dd χ x)) (fun _ => rfl)
  obtain ⟨hPx, m, hm, hdx⟩ := hx
  obtain ⟨hPy, n, hn, hdy⟩ := hy
  obtain ⟨x0, hx0, tx0, dx0⟩ := MOPOLY.at_exists cs χ hM ha 0
  obtain ⟨y0, hy0, ty0, dy0⟩ := MOPOLY.at_exists cs χ hM hb 0
  rw [MOPOLY.lft0] at dx0 dy0
  have la := MOPOLY.lev_le cs χ hM ha
  have lb := MOPOLY.lev_le cs χ hM hb
  have tx : x0.1 = levIdx χ a := by rw [tx0]; unfold time; ring
  have ty : y0.1 = levIdx χ b := by rw [ty0]; unfold time; ring
  have bx : ρ (χ.prod false) (dd χ x0) = a := by rw [dx0, FANPLACE.c0c0]
  have by' : ρ (χ.prod false) (dd χ y0) = b := by rw [dy0, FANPLACE.c0c0]
  have hxy : x0 ≠ y0 := fun e => hne (by rw [← bx, ← by', e])
  have lx0 : ll χ ω x0 = ρ (χ.prod false) (xv χ a) := by
    have := MOPOLY.ll_lift cs χ hω hx0 (b := a) (m := 0) (by rw [MOPOLY.lft0]; exact dx0)
    rwa [MOPOLY.lft0] at this
  suffices key : ip M b (lft χ (m - n) (xv χ a)) = 0 by
    rw [hdy, MOPOLY.ll_lift cs χ hω hPx hdx, FANPLACE.ip_rep, show m = n + (m - n) by ring, FANTWO.lft_add cs χ, MOPOLY.ip_lft]; exact key
  have hk : m - n = 0 ∨ m - n = 1 := by
    unfold time at hm hn
    have a3 : (0 : ℤ) ≤ levIdx χ a := by positivity
    have a4 : (0 : ℤ) ≤ levIdx χ b := by positivity
    have hL := MOPOLY.Lpos cs χ
    have e : (m - n) * ((χ.order : ℤ) + 2) = (x.1 - y.1) - levIdx χ a + levIdx χ b := by rw [hm, hn]; ring
    have u1 : -1 < m - n := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (show m - n ≤ -1 by omega) hL.le
      linarith
    have u2 : m - n < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (show 2 ≤ m - n by omega) hL.le
      linarith
    omega
  rcases hk with hk | hk
  · rw [hk, MOPOLY.lft0]
    have hle : y0.1 ≤ x0.1 := by
      unfold time at hm hn
      rw [tx, ty]
      have : m = n := by omega
      subst this; linarith
    have := (hR.2.2 x0 y0 hx0 hy0 (by rw [ty]; positivity) hle (by rw [tx]; exact la) hxy).1 (by simp only [bx, by']; exact h)
    rw [dy0, lx0, FANPLACE.ip_rep] at this; exact this
  · rw [hk]
    have hle : x0.1 ≤ y0.1 := by
      unfold time at hm hn
      rw [tx, ty]
      have : m = n + 1 := by omega
      subst this; linarith
    have e1 : ll χ ω (x0.1 + 2, x0.2) = -ρ (χ.prod false) (lft χ 1 (xv χ a)) := by
      rw [FANPLACE.ll_2, lx0, FANPLACE.gam_c0, ← map_neg]; congr 1
      unfold lft; rw [zpow_one, zpow_one, neg_one_smul, neg_neg]
    have h2 := FANPLACE.n4b cs χ hM hω hy0 hx0
    have h3 := (hR.2.2 y0 x0 hy0 hx0 (by rw [tx]; positivity) hle (by rw [ty]; exact lb) hxy.symm).1
      (by simp only [bx, by']; exact (F44.Bridge.compat_symm cs hM χ ha hb hne).1 h)
    rw [e1, FANPLACE.ip_neg', dy0, FANPLACE.ip_rep, h3] at h2
    linarith

theorem lists_mem {a : B → B →₀ ℝ} (ha : Lists χ a) : (∀ i, a i ∈ aPos cs) ∧ ∀ i j, i ≠ j → Compat χ (a i) (a j) := by
  have h := (F44.Bridge.mem_gammaC_iff χ _).1 ha.2.1
  exact ⟨fun i => h.1 (Finset.mem_image_of_mem a (Finset.mem_univ i)), fun i j hij => h.2 _ (Finset.mem_image_of_mem a (Finset.mem_univ i)) _ (Finset.mem_image_of_mem a (Finset.mem_univ j)) (ha.1.ne hij)⟩

variable {ℓ : B → ℝ} (hl : Len M ℓ)

/-- `v` is in the root lattice of the lengths `ℓ` -/
def Lat (ℓ : B → ℝ) (v : B →₀ ℝ) : Prop := ∀ i, ∃ m : ℤ, v i = m * ℓ i

theorem lat_sub {u v : B →₀ ℝ} (hu : Lat ℓ u) (hv : Lat ℓ v) : Lat ℓ (u - v) := fun i => by
  obtain ⟨a, ha⟩ := hu i
  obtain ⟨b, hb⟩ := hv i
  exact ⟨a - b, by rw [Finsupp.sub_apply, ha, hb]; push_cast; ring⟩

theorem lat_int {v : B →₀ ℝ} (hv : Lat ℓ v) (m : ℤ) : Lat ℓ ((m : ℝ) • v) := fun i => by
  obtain ⟨a, ha⟩ := hv i
  exact ⟨m * a, by rw [Finsupp.smul_apply, ha, smul_eq_mul]; push_cast; ring⟩

include hl in
theorem lat_act {v : B →₀ ℝ} (hv : Lat ℓ v) (w : W) : Lat ℓ (ρ w v) := fun i => by
  choose m hm using hv
  choose n hn using fun j => lat cs hl w j i
  refine ⟨∑ j, m j * n j, ?_⟩
  have h : v = ∑ i, v i • α i := by
    conv_lhs => rw [← Finsupp.univ_sum_single v]
    exact Finset.sum_congr rfl fun i _ => by rw [F16.simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h, map_sum, Finsupp.finsetSum_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hm j, mul_assoc, mul_comm (ℓ j), hn j]; ring

include hl in
theorem lat_dd (x : ℤ × B) : Lat ℓ (ℓ x.2 • dd χ x) := fun i => by
  obtain ⟨m, hm⟩ := lat cs hl (Fs χ x.1) x.2 i
  exact ⟨m, by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, ← hm]; rfl⟩

include hl hω in
/-- the coefficients of a lattice vector in a family of compatible places are integers for the scaled roots -/
theorem int_coef (c : B → ℤ × B) (g : B → ℝ) : ∀ (n : ℕ) (S : Finset B), S.card = n → (∀ i ∈ S, ip M (dd χ (c i)) (ll χ ω (c i)) = 1) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (c j).1 ≤ (c i).1 → ip M (dd χ (c j)) (ll χ ω (c i)) = 0) → Lat ℓ (∑ i ∈ S, g i • dd χ (c i)) → ∀ i ∈ S, ∃ m : ℤ, g i = m * ℓ (c i).2 := by
  intro n
  induction n with
  | zero => intro S hS _ _ _ i hi; rw [Finset.card_eq_zero.1 hS] at hi; exact absurd hi (Finset.notMem_empty _)
  | succ n ih =>
    intro S hS h1 h0 hv i hi
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S (fun i => (c i).1) ⟨i, hi⟩
    have hga : ip M (∑ i ∈ S, g i • dd χ (c i)) (ll χ ω (c a)) = g a := by
      rw [FANPLACE.ip_sum, Finset.sum_eq_single a]
      · rw [FANPLACE.ip_smul, h1 a ha, mul_one]
      · intro j hj hja; rw [FANPLACE.ip_smul, h0 a ha j hj hja.symm (hmax j hj), mul_zero]
      · exact fun h => absurd ha h
    obtain ⟨m, hm⟩ := lat_act cs hl hv (Fs χ (c a).1)⁻¹ (c a).2
    have hga' : g a = m * ℓ (c a).2 := by
      rw [← hm, ← hga, ← ip_om cs hω, ← FANPLACE.ip_rep cs (Fs χ (c a).1) _ ((1 / 2 : ℝ) • ω (c a).2), F16.Glue.geometricRepresentation_apply_inv_apply]; rfl
    by_cases hia : i = a
    · exact ⟨m, by rw [hia]; exact hga'⟩
    refine ih (S.erase a) (by rw [Finset.card_erase_of_mem ha, hS]; rfl) (fun i hi => h1 i (Finset.mem_of_mem_erase hi))
      (fun i hi j hj => h0 i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)) ?_ i (Finset.mem_erase.2 ⟨hia, hi⟩)
    have e : ∑ i ∈ S.erase a, g i • dd χ (c i) = ∑ i ∈ S, g i • dd χ (c i) - (m : ℝ) • (ℓ (c a).2 • dd χ (c a)) := by
      rw [← Finset.add_sum_erase S _ ha, smul_smul, ← hga', add_sub_cancel_left]
    rw [e]
    exact lat_sub hv (lat_int (lat_dd cs χ hl (c a)) m)

include hl in
/-- a node has the length of its image -/
theorem len_img {w : W} {i j : B} {s : ℝ} (hs : s = 1 ∨ s = -1) (h : α j = s • ρ w (α i)) : ℓ i = ℓ j := by
  have hv : ρ w (α i) j = s := by
    have : ρ w (α i) = s • α j := by rw [h, smul_smul]; rcases hs with h | h <;> rw [h] <;> norm_num
    rw [this, Finsupp.smul_apply, sr_self, smul_eq_mul, mul_one]
  obtain ⟨m, hm⟩ := lat cs hl w i j
  obtain ⟨n, hn⟩ := lat cs (len_dual hl) w i j
  rw [hv] at hm hn
  have pi := hl.1 i
  have pj := hl.1 j
  have hn' : s * ℓ j = n * ℓ i := by field_simp at hn; linarith
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hmn : m * n = 1 := by
    have : ((m * n : ℤ) : ℝ) = 1 := by
      apply mul_right_cancel₀ (mul_pos pi pj).ne'
      push_cast
      linear_combination (-(n : ℝ) * ℓ i) * hm - (s * ℓ i) * hn' + (ℓ i * ℓ j) * hs2
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with h1 | h1 <;> rcases hs with h2 | h2 <;> rw [h1, h2] at hm <;> push_cast at hm <;> linarith

include hl in
/-- the lifts of one label have nodes of one length -/
theorem len_lift {b : B →₀ ℝ} {x y : ℤ × B} (hx : At χ b x) (hy : At χ b y) : ℓ x.2 = ℓ y.2 := by
  obtain ⟨-, m, -, h1⟩ := hx
  obtain ⟨-, n, -, h2⟩ := hy
  have e1 : dd χ y = ((-1 : ℝ) ^ (n - m)) • ρ (χ.prod false * (χ.prod true * χ.prod false) ^ (n - m) * (χ.prod false)⁻¹) (dd χ x) := by
    rw [h2, h1, show n = (n - m) + m by ring, FANTWO.lft_add cs χ, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply]
    unfold lft
    simp only [map_smul, add_sub_cancel_right]
  set g := χ.prod false * (χ.prod true * χ.prod false) ^ (n - m) * (χ.prod false)⁻¹
  refine len_img cs hl (w := (Fs χ y.1)⁻¹ * g * Fs χ x.1) (s := (-1 : ℝ) ^ (n - m)) ?_ ?_
  · rcases Int.even_or_odd (n - m) with h | h
    · left; exact h.neg_one_zpow
    · right; exact h.neg_one_zpow
  · apply F16.Glue.geometricRepresentation_apply_injective cs (Fs χ y.1)
    rw [map_smul, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply]
    exact e1

include hM hω hl in
/-- the scaled coefficients of one label in the lifts of a cluster are integers -/
theorem int_exp {a : B → B →₀ ℝ} (ha : Lists χ a) {b : B →₀ ℝ} (hb : b ∈ aPos cs) {g : B → ℝ} {σ : B → ℤ} (h : b = ∑ i, g i • lft χ (σ i) (a i)) {t : ℤ}
    (hw : ∀ i, g i ≠ 0 → t ≤ time χ (a i) (σ i) ∧ time χ (a i) (σ i) ≤ t + χ.order + 1) {x : B → ℤ × B} {y : ℤ × B} (hx : ∀ i, At χ (a i) (x i)) (hy : At χ b y) :
    ∀ i, ∃ m : ℤ, ℓ y.2 * g i = ℓ (x i).2 * m := by
  classical
  obtain ⟨hma, hca⟩ := lists_mem cs χ ha
  choose c hc1 hc2 hc3 using fun i => MOPOLY.at_exists cs χ hM (hma i) (σ i)
  have hcA : ∀ i, At χ (a i) (c i) := fun i => ⟨hc1 i, σ i, hc2 i, hc3 i⟩
  obtain ⟨y0, hy1, hy2, hy3⟩ := MOPOLY.at_exists cs χ hM hb 0
  have hyA : At χ b y0 := ⟨hy1, 0, hy2, hy3⟩
  rw [MOPOLY.lft0] at hy3
  let S := Finset.univ.filter fun i => g i ≠ 0
  have e : ℓ y0.2 • dd χ y0 = ∑ i ∈ S, (ℓ y0.2 * g i) • dd χ (c i) := by
    rw [hy3]
    conv_lhs => rw [h]
    rw [map_sum, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hg : g i = 0
    · rw [if_neg (not_not.2 hg), hg, zero_smul, map_zero, smul_zero]
    · rw [if_pos hg, map_smul, smul_smul, hc3]
  have key := int_coef cs χ hω hl c (fun i => ℓ y0.2 * g i) _ S rfl (fun i _ => by rw [FANPLACE.n1e cs χ hM hω (hc1 i) (hc1 i) rfl, if_pos rfl])
    (fun i hi j hj hij hle => at_compat cs χ hM hω (hma i) (hma j) (hcA i) (hcA j) hle (by
      have h1 := hw i (Finset.mem_filter.1 hi).2
      have h2 := hw j (Finset.mem_filter.1 hj).2
      rw [hc2, hc2]; omega) (ha.1.ne hij) (hca i j hij)) (by rw [← e]; exact lat_dd cs χ hl y0)
  intro i
  by_cases hg : g i = 0
  · exact ⟨0, by rw [hg]; simp⟩
  · obtain ⟨m, hm⟩ := key i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hg⟩)
    refine ⟨m, ?_⟩
    rw [len_lift cs χ hl hy hyA, len_lift cs χ hl (hx i) (hcA i), mul_comm (ℓ (c i).2)]; exact hm

include hM in
/-- Proposition 2: the polynomial has integer coefficients -/
theorem int_poly (hcr : P6V.IsCryst M) {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P : ℝ[X]} (hP : MoPoly χ a a' P) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℝ) = P := by
  classical
  obtain ⟨ℓ, hl⟩ := len_ex cs hcr
  obtain ⟨ω, hω⟩ : ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω := F25.Glue.exists_isFundamentalWeights cs
  obtain ⟨G, hPr, hG, -⟩ := pr cs χ hM ha ha'
  obtain ⟨K, σ, hσ, hK, hKG⟩ := fwd cs χ hM ha ha' hPr hG
  obtain ⟨P', hm, hP', hd, he⟩ := MOPOLY.mo_det cs χ hM ha ha' hG
  obtain rfl := MOPOLY.mo_unique cs χ hM ha ha' hP hP'
  obtain ⟨hma, -⟩ := lists_mem cs χ ha
  obtain ⟨hmb, -⟩ := lists_mem cs χ ha'
  choose x hx1 hx2 hx3 using fun i => MOPOLY.at_exists cs χ hM (hma i) 0
  choose y hy1 hy2 hy3 using fun i => MOPOLY.at_exists cs χ hM (hmb i) 0
  have hxA : ∀ i, At χ (a i) (x i) := fun i => ⟨hx1 i, 0, hx2 i, hx3 i⟩
  have hyA : ∀ i, At χ (a' i) (y i) := fun i => ⟨hy1 i, 0, hy2 i, hy3 i⟩
  have hG1 : ∀ j i, ∃ m : ℤ, ℓ (y j).2 * G i j = ℓ (x i).2 * m := fun j =>
    int_exp cs χ hM hω hl ha (hmb j) (hG j) (t := (levIdx χ (a' j) : ℤ) - χ.order) (fun i _ => by
      have := hPr.time i j
      change (levIdx χ (a' j) : ℤ) - χ.order ≤ time χ (a i) (num χ (a i) (a' j)) ∧ time χ (a i) (num χ (a i) (a' j)) ≤ levIdx χ (a' j) + 1 at this
      omega) hxA (hyA j)
  have hK1 : ∀ i j, ∃ m : ℤ, ℓ (x i).2 * K i j = ℓ (y j).2 * m := fun i =>
    int_exp cs χ hM hω hl ha' (hma i) (hK i) (t := (levIdx χ (a i) : ℤ)) (fun j h => by have := hσ i j h; omega) hyA (hxA i)
  choose g hg using hG1
  choose k hk using hK1
  have hKG1 : ∀ b j, ∑ i, K i b * G i j = if b = j then 1 else 0 := by
    intro b j
    let S : Finset ℤ := insert 0 (Finset.univ.image fun i => σ i b + num χ (a i) (a' j))
    have h1 : ∑ n ∈ S, (∑ i, if σ i b + num χ (a i) (a' j) = n then K i b * G i j else 0) = ∑ n ∈ S, if b = j ∧ n = 0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun n _ => hKG b j n
    rw [Finset.sum_comm] at h1
    rw [Finset.sum_congr rfl fun i _ => (Finset.sum_ite_eq S (σ i b + num χ (a i) (a' j)) fun _ => K i b * G i j).trans (if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))] at h1
    rw [h1, Finset.sum_eq_single 0 (fun n _ hn => if_neg fun h => hn h.2) (fun h => absurd (Finset.mem_insert_self _ _) h)]
    simp
  let g' : Matrix B B ℤ := Matrix.of fun i j => g j i
  let k' : Matrix B B ℤ := Matrix.of fun j i => k i j
  have hkg : k' * g' = 1 := by
    ext b j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ((∑ i, k' b i * g' i j : ℤ) : ℝ) = if b = j then 1 else 0 := by
      have p1 := (hl.1 (y b).2).ne'
      have p2 := (hl.1 (y j).2).ne'
      have h2 : ℓ (y b).2 * ((∑ i, k' b i * g' i j : ℤ) : ℝ) = ℓ (y j).2 * if b = j then 1 else 0 := by
        rw [← hKG1 b j]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have p3 := (hl.1 (x i).2).ne'
        apply mul_left_cancel₀ p3
        simp only [g', k', Matrix.of_apply]
        linear_combination (-(ℓ (x i).2 * (g j i : ℝ))) * hk i b - (ℓ (x i).2 * K i b) * hg j i
      by_cases hbj : b = j
      · subst hbj; rw [if_pos rfl] at h2 ⊢; exact mul_left_cancel₀ p1 h2
      · rw [if_neg hbj, mul_zero] at h2; rw [if_neg hbj]; exact (mul_eq_zero.1 h2).resolve_left p1
    exact_mod_cast h1
  have hdu : k'.det * g'.det = 1 := by rw [← Matrix.det_mul, hkg, Matrix.det_one]
  let E : Matrix B B ℤ[X] := Matrix.of fun i j => Chebyshev.S ℤ (Eab χ a a' i j - 1) * C (g' i j)
  have r1 : (∏ j, ℓ (y j).2) * G.det = (∏ i, ℓ (x i).2) * (g'.det : ℝ) := by
    rw [← Matrix.det_mul_row, show ((g'.det : ℤ) : ℝ) = (g'.map (Int.castRingHom ℝ)).det from (Int.castRingHom ℝ).map_det g', ← Matrix.det_mul_column]
    congr 1; ext i j; simp only [Matrix.of_apply, Matrix.map_apply, g']; exact hg j i
  have r2 : (∏ j, C (ℓ (y j).2)) * (FTCUT.brP χ a a' G).det = (∏ i, C (ℓ (x i).2)) * E.det.map (Int.castRingHom ℝ) := by
    rw [← Matrix.det_mul_row, show E.det.map (Int.castRingHom ℝ) = (E.map (mapRingHom (Int.castRingHom ℝ))).det from (mapRingHom (Int.castRingHom ℝ)).map_det E, ← Matrix.det_mul_column]
    congr 1; ext1 i j
    simp only [Matrix.of_apply, Matrix.map_apply, E, FTCUT.brP, coe_mapRingHom, Polynomial.map_mul, Chebyshev.map_S, Polynomial.map_C]
    have : C (ℓ (y j).2) * C (G i j) = C (ℓ (x i).2) * C ((Int.castRingHom ℝ) (g' i j)) := by rw [← C_mul, ← C_mul]; congr 1; exact hg j i
    linear_combination (Chebyshev.S ℝ (Eab χ a a' i j - 1)) * this
  have r3 : C (g'.det : ℝ) * P = E.det.map (Int.castRingHom ℝ) := by
    have p0 : (∏ i, C (ℓ (x i).2) : ℝ[X]) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C_ne_zero.2 (hl.1 _).ne'
    apply mul_left_cancel₀ p0
    rw [← r2, he, ← mul_assoc, ← mul_assoc, ← map_prod, ← map_prod, ← C_mul, ← C_mul, r1]
  have r4 : (C (k'.det) * E.det).map (Int.castRingHom ℝ) = P := by
    rw [Polynomial.map_mul, ← r3, Polynomial.map_C, ← mul_assoc, ← C_mul, eq_intCast, ← Int.cast_mul, hdu]; simp
  refine ⟨_, ?_, r4⟩
  exact Polynomial.monic_of_injective (Int.castRingHom ℝ).injective_int (by rw [r4]; exact hm)
end PartE
end MOORDERS

/-! ### part F -/
namespace MOORDERS
section PartF
open F1 F16 F74 FANCHAR Polynomial
open MOPOLY (MoPoly)

theorem norm_one {v : ℂ} {x : ℝ} (hx : |x| ≤ 2) (h : v ^ 2 - x * v + 1 = 0) : ‖v‖ = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hc : 2 * Real.cos (Real.arccos (x / 2)) = x := by rw [Real.cos_arccos (by linarith) (by linarith)]; ring
  set t := Real.arccos (x / 2)
  have e : (v - Complex.exp (t * Complex.I)) * (v - Complex.exp ((-t : ℝ) * Complex.I)) = 0 := by
    have a1 : Complex.exp (t * Complex.I) * Complex.exp ((-t : ℝ) * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
    have a2 : Complex.exp (t * Complex.I) + Complex.exp ((-t : ℝ) * Complex.I) = x := by
      rw [← hc]; push_cast; rw [Complex.two_cos]
    linear_combination h + a1 - v * a2
  rcases mul_eq_zero.1 e with h | h <;> rw [sub_eq_zero.1 h, Complex.norm_exp_ofReal_mul_I]

/-- Kronecker's theorem for a monic integer polynomial with real roots of absolute value less than 2 -/
theorem kron {Q : ℤ[X]} (hQ : Q.Monic) {r : ℝ} (hr : r < 2) (hreal : ∀ z : ℂ, eval₂ (Int.castRingHom ℂ) z Q = 0 → z.im = 0 ∧ ‖z‖ ≤ r) {x : ℝ} (hx : eval₂ (Int.castRingHom ℂ) (x : ℂ) Q = 0) :
    ∃ q p : ℕ, 3 ≤ q ∧ p.Coprime q ∧ x = 2 * Real.cos (2 * Real.pi * p / q) := by
  have hxr := (hreal x hx).2
  rw [Complex.norm_real, Real.norm_eq_abs] at hxr
  obtain ⟨h1, h2⟩ := abs_le.1 (hxr.trans hr.le)
  have hc : 2 * Real.cos (Real.arccos (x / 2)) = x := by rw [Real.cos_arccos (by linarith) (by linarith)]; ring
  set t := Real.arccos (x / 2)
  set u := Complex.exp (t * Complex.I) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hux : u + u⁻¹ = x := by rw [hu, ← Complex.exp_neg, ← hc]; push_cast; rw [Complex.two_cos]; congr 2; ring
  have hu2 : u ^ 2 - x * u + 1 = 0 := by rw [← hux]; field_simp; ring
  have hxi : IsIntegral ℤ (x : ℂ) := ⟨Q, hQ, hx⟩
  have hui : IsIntegral ℤ u := by
    refine isIntegral_trans (A := integralClosure ℤ ℂ) u ⟨X ^ 2 - C ⟨(x : ℂ), hxi⟩ * X + 1, ?_, ?_⟩
    · have : (X ^ 2 - C (⟨(x : ℂ), hxi⟩ : integralClosure ℤ ℂ) * X + 1) = X ^ 2 + (-C ⟨(x : ℂ), hxi⟩ * X + 1) := by ring
      rw [this]
      refine monic_X_pow_add (lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt (degree_mul_le _ _) ?_) (by rw [degree_one]; norm_num)))
      rw [degree_X, degree_neg]
      exact lt_of_le_of_lt (add_le_add_left degree_C_le 1) (by norm_num)
    · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one]
      exact hu2
  let K := IntermediateField.adjoin ℚ ({u} : Set ℂ)
  have huQ : IsIntegral ℚ u := hui.tower_top
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional huQ
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let y : K := IntermediateField.AdjoinSimple.gen ℚ u
  have hy : (y : ℂ) = u := IntermediateField.AdjoinSimple.coe_gen ℚ u
  have hyi : IsIntegral ℤ y := by
    refine (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).1 ?_
    change IsIntegral ℤ (y : ℂ)
    rw [hy]; exact hui
  have hy0 : y ≠ 0 := fun h => hu0 (by rw [← hy, h]; rfl)
  have hQy : eval₂ (Int.castRingHom K) (y + y⁻¹) Q = 0 := by
    apply Subtype.val_injective
    have := hom_eval₂ Q (Int.castRingHom K) K.val.toRingHom (y + y⁻¹)
    change K.val.toRingHom _ = 0
    rw [this]
    have e : K.val.toRingHom (y + y⁻¹) = x := by
      rw [← hux, ← hy]; rfl
    rw [e, show K.val.toRingHom.comp (Int.castRingHom K) = Int.castRingHom ℂ from RingHom.ext_int _ _]; exact hx
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hyi (fun φ => by
    have h3 : eval₂ (Int.castRingHom ℂ) (φ y + (φ y)⁻¹) Q = 0 := by
      have := hom_eval₂ Q (Int.castRingHom K) φ (y + y⁻¹)
      rw [hQy, map_zero, show φ.comp (Int.castRingHom K) = Int.castRingHom ℂ from RingHom.ext_int _ _, map_add, map_inv₀] at this
      exact this.symm
    obtain ⟨h4, h5⟩ := hreal _ h3
    have h6 : φ y + (φ y)⁻¹ = ((φ y + (φ y)⁻¹).re : ℂ) := by apply Complex.ext <;> simp [h4]
    have h7 : φ y ≠ 0 := (map_ne_zero φ).2 hy0
    refine norm_one (x := (φ y + (φ y)⁻¹).re) ((Complex.abs_re_le_norm _).trans (h5.trans hr.le)) ?_
    rw [← h6]; field_simp; ring)
  have hun : u ^ n = 1 := by rw [← hy]; exact_mod_cast congrArg (fun z : K => (z : ℂ)) hpow
  obtain ⟨q, hq0, hq⟩ := IsPrimitiveRoot.exists_pos hun hn.ne'
  obtain ⟨p, -, hpq, hp⟩ := (Complex.isPrimitiveRoot_iff u q hq0.ne').1 hq
  have hxp : x = 2 * Real.cos (2 * Real.pi * p / q) := by
    have : ((x : ℝ) : ℂ) = ((2 * Real.cos (2 * Real.pi * p / q) : ℝ) : ℂ) := by
      rw [← hux, ← hp, ← Complex.exp_neg]; push_cast; rw [Complex.two_cos]; congr 2 <;> ring
    exact_mod_cast this
  refine ⟨q, p, ?_, hpq, hxp⟩
  by_contra hc3
  have hlt := abs_lt.1 (lt_of_le_of_lt hxr hr)
  rcases (by omega : q = 1 ∨ q = 2) with h | h
  · rw [hxp, h, show 2 * Real.pi * p / ((1 : ℕ) : ℝ) = (p : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_nat_mul_two_pi] at hlt
    linarith [hlt.2]
  · rw [h, Nat.coprime_two_right] at hpq
    obtain ⟨j, hj⟩ := hpq
    rw [hxp, h, hj, show 2 * Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi + (j : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_pi] at hlt
    linarith [hlt.1]

/-- all complex roots of `Psi q` are real -/
theorem Psi_real {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ((Psi q).map (algebraMap ℝ ℂ)).IsRoot z) : z.im = 0 := by
  have h := Polynomial.map_dvd (algebraMap ℝ ℂ) (Psi_dvd_C q hq)
  have h1 := eval_eq_zero_of_dvd_of_eval_eq_zero h hz
  obtain ⟨θ, hθ⟩ := Complex.cos_surjective (z / 2)
  have hz2 : z = 2 * Complex.cos θ := by rw [hθ]; ring
  rw [Polynomial.map_sub, Chebyshev.map_C, eval_sub, hz2, Chebyshev.C_two_mul_complex_cos] at h1
  have h2 : Complex.cos (q * θ) = 1 := by
    have : 2 * Complex.cos (q * θ) - 2 = 0 := by simpa using h1
    linear_combination this / 2
  obtain ⟨n, hn⟩ := Complex.cos_eq_one_iff.1 h2
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h3 : θ = ((n * (2 * Real.pi) / q : ℝ) : ℂ) := by push_cast; field_simp; linear_combination -hn
  rw [hz2, h3, ← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- a monic rational polynomial whose complex roots are conjugates of `2 cos (2 π / q)` is a product of the `Psi q` -/
theorem prod_psi (S : Set ℕ) : ∀ (n : ℕ) (Q : ℚ[X]), Q.natDegree = n → Q.Monic → (∀ x : ℂ, aeval x Q = 0 → ∃ q ∈ S, aeval x (minpoly ℚ (2 * Real.cos (2 * Real.pi / q))) = 0 ∧ 0 < q) →
    Q.map (algebraMap ℚ ℝ) ∈ Submonoid.closure {P : ℝ[X] | ∃ q ∈ S, P = Psi q} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q hn hQ h
    by_cases h0 : Q.natDegree = 0
    · rw [(hQ.natDegree_eq_zero.1 h0), Polynomial.map_one]; exact Submonoid.one_mem _
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ Q (fun hd => h0 (natDegree_eq_of_degree_eq_some hd))
      obtain ⟨q, hq, hxq, hq0⟩ := h x hx
      have hi := cos_int q hq0
      have hm : minpoly ℚ (2 * Real.cos (2 * Real.pi / q)) = minpoly ℚ x := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hxq (minpoly.monic hi)
      obtain ⟨R, hR⟩ := minpoly.dvd ℚ x hx
      rw [← hm] at hR
      have hRm : R.Monic := (minpoly.monic hi).of_mul_monic_left (hR ▸ hQ)
      have hdeg : R.natDegree < n := by
        rw [← hn, hR, (minpoly.monic hi).natDegree_mul hRm]
        have := minpoly.natDegree_pos hi; omega
      rw [hR, Polynomial.map_mul]
      refine Submonoid.mul_mem _ (Submonoid.subset_closure ⟨q, hq, rfl⟩) (ih _ hdeg R rfl hRm fun y hy => h y ?_)
      rw [hR, map_mul, hy, mul_zero]

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- Theorem 2 -/
theorem thm2 (hcr : P6V.IsCryst M) {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P : ℝ[X]} (hP : MoPoly χ a a' P) :
    (∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) ↔ P ∈ Submonoid.closure {Q : ℝ[X] | ∃ q : ℕ, (3 ≤ q ∧ InRange χ.order q) ∧ Q = Psi q} := by
  constructor
  · intro hre
    obtain ⟨Q, hQ, hQP⟩ := int_poly cs χ hM hcr ha ha' hP
    have hev : ∀ z : ℂ, eval₂ (Int.castRingHom ℂ) z Q = eval z (P.map (algebraMap ℝ ℂ)) := fun z => by
      rw [← hQP, Polynomial.map_map, eval_map]; congr 1
    have hr : 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) < 2 := by
      have h0 : (0 : ℝ) < (χ.order : ℝ) + 1 := by positivity
      have h3 : (1 : ℝ) ≤ (χ.order : ℝ) + 1 := by linarith [(Nat.cast_nonneg χ.order : (0 : ℝ) ≤ χ.order)]
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (div_le_self Real.pi_pos.le h3) (div_pos Real.pi_pos h0)
      rw [Real.cos_zero] at this; linarith
    have hk := fun x hx => kron hQ hr (fun z hz => ⟨hre z (by rw [IsRoot, ← hev]; exact hz), rad cs χ hM ha ha' hP (by rw [IsRoot, ← hev]; exact hz)⟩) (x := x) hx
    have hPQ : (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = P := by
      rw [Polynomial.map_map, ← hQP]; congr 1
    rw [← hPQ]
    refine prod_psi {q | 3 ≤ q ∧ InRange χ.order q} _ _ rfl (hQ.map _) fun z hz => ?_
    have hz' : eval₂ (Int.castRingHom ℂ) z Q = 0 := by
      rw [aeval_def, eval₂_map] at hz
      rw [← hz]; congr 1
    have him := hre z (by rw [IsRoot, ← hev]; exact hz')
    have hzr : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    rw [hzr] at hz' ⊢
    obtain ⟨q, p, hq3, hpq, hx⟩ := hk _ hz'
    have hroot : (Psi q).eval z.re = 0 := by rw [hx]; exact Psi_conj (by omega) hpq
    have hroot' : aeval (z.re : ℂ) (minpoly ℚ (2 * Real.cos (2 * Real.pi / q))) = 0 := by
      have h2 := aeval_algebraMap_apply ℂ z.re (minpoly ℚ (2 * Real.cos (2 * Real.pi / q)))
      unfold Psi at hroot
      rw [eval_map, ← aeval_def] at hroot
      rw [hroot, map_zero] at h2; exact h2
    refine ⟨q, ⟨hq3, ?_⟩, hroot', by omega⟩
    refine q_le cs χ hM ha ha' hP hq3 (Psi_dvd (Q := Q.map (Int.castRingHom ℚ)) hPQ ?_)
    -- the conjugate `2 cos (2 π / q)` is a root also
    have hi := cos_int q (by omega)
    have hdv : minpoly ℚ (2 * Real.cos (2 * Real.pi / q)) ∣ Q.map (Int.castRingHom ℚ) := by
      rw [minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hroot' (minpoly.monic hi)]
      exact minpoly.dvd _ _ (by rw [← hzr]; exact hz)
    have := Polynomial.map_dvd (algebraMap ℚ ℝ) hdv
    rw [hPQ] at this
    exact eval_eq_zero_of_dvd_of_eval_eq_zero this (by rw [eval_map, ← aeval_def]; exact minpoly.aeval _ _)
  · intro hc
    clear hP
    induction hc using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨q, ⟨h3, -⟩, rfl⟩ := hx
      intro z hz; exact Psi_real (by omega) hz
    | one => intro z hz; simp at hz
    | mul x y _ _ hx hy =>
      intro z hz
      rw [Polynomial.map_mul, root_mul] at hz
      exact hz.elim (hx z) (hy z)
end PartF
end MOORDERS

/-! ### part G -/
namespace MOORDERS
section PartG
open F1 F16 F74 FANCHAR Polynomial
open FANPLACE (Pl dd ll ip)
open MOPOLY (MoPoly)

/-- a determinant with one transversal -/
theorem det_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) (s : Equiv.Perm n) (h : ∀ s' : Equiv.Perm n, s' ≠ s → ∃ j, A (s' j) j = 0) :
    A.det = (Equiv.Perm.sign s : ℤ) * ∏ j, A (s j) j := by
  rw [Matrix.det_apply', Finset.sum_eq_single s]
  · intro s' _ hs
    obtain ⟨j, hj⟩ := h s' hs
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  · exact fun h => absurd (Finset.mem_univ _) h

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- Proposition 3: one transversal -/
theorem prop3 {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (s : Equiv.Perm B)
    (h : ∀ s' : Equiv.Perm B, s' ≠ s → ∃ j, G (s' j) j = 0) : MoPoly χ a a' (∏ j, Chebyshev.S ℝ (Eab χ a a' (s j) j - 1)) := by
  obtain ⟨P, -, hP, hd, he⟩ := MOPOLY.mo_det cs χ hM ha ha' hG
  rw [det_one _ s h] at hd he
  rw [det_one (FTCUT.brP χ a a' G) s fun s' hs => by
    obtain ⟨j, hj⟩ := h s' hs
    exact ⟨j, by unfold FTCUT.brP; rw [Matrix.of_apply, hj, C_0, mul_zero]⟩] at he
  have e : ((Equiv.Perm.sign s : ℤ) : ℝ[X]) * ∏ j, FTCUT.brP χ a a' G (s j) j = C (((Equiv.Perm.sign s : ℤ) : ℝ) * ∏ j, G (s j) j) * ∏ j, Chebyshev.S ℝ (Eab χ a a' (s j) j - 1) := by
    unfold FTCUT.brP
    simp only [Matrix.of_apply]
    rw [Finset.prod_mul_distrib, C_mul, map_prod, map_intCast]; ring
  rw [e] at he
  rw [mul_left_cancel₀ (C_ne_zero.2 hd) he]
  exact hP

include hM in
/-- the real roots `2 cos (2 π p / q)` -/
theorem thm1c (hcr : P6V.IsCryst M) (h3 : ∃ i j, M i j = 3) {q p : ℕ} (hq : 3 ≤ q) (hp : p.Coprime q) :
    (∃ (a a' : B → B →₀ ℝ) (P : ℝ[X]), Lists χ a ∧ Lists χ a' ∧ MoPoly χ a a' P ∧ P.eval (2 * Real.cos (2 * Real.pi * p / q)) = 0) ↔ InRange χ.order q := by
  rw [← thm1b cs χ hM hcr h3 hq]
  constructor
  · rintro ⟨a, a', P, ha, ha', hP, h0⟩
    refine ⟨a, a', P, ha, ha', hP, ?_⟩
    obtain ⟨Q, -, hQP⟩ := int_poly cs χ hM hcr ha ha' hP
    have hPQ : (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = P := by
      rw [Polynomial.map_map, ← hQP]; congr 1
    have hi := cos_int q (by omega)
    have h1 := Psi_conj (by omega : 0 < q) hp
    unfold Psi at h1 ⊢
    rw [eval_map, ← aeval_def] at h1
    rw [minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) h1 (minpoly.monic hi), ← hPQ]
    exact Polynomial.map_dvd _ (minpoly.dvd _ _ (by rw [aeval_def, ← eval_map, hPQ]; exact h0))
  · rintro ⟨a, a', P, ha, ha', hP, hd⟩
    exact ⟨a, a', P, ha, ha', hP, eval_eq_zero_of_dvd_of_eval_eq_zero hd (Psi_conj (by omega) hp)⟩
end PartG
end MOORDERS

namespace MOORDERS
theorem unitProof_MOORDERS : UNIT_MOORDERS := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨fun ω hω x x' hx hx' h2 hh hm => ⟨lemma1 cs χ hM hω hx hx' h2 hh hm, prop1 cs χ hM hω hx hx' h2 hh hm⟩, fun a a' ha ha' P hP => ⟨fun k => k_le cs χ hM ha ha' hP, fun q => q_le cs χ hM ha ha' hP, fun G hG s hs => ?_⟩,
    fun hcr a a' ha ha' P hP => ⟨int_poly cs χ hM hcr ha ha' hP, thm2 cs χ hM hcr ha ha' hP⟩,
    fun hcr h3 => ⟨fun k hk => thm1a cs χ hM hcr h3 hk, fun q hq => thm1b cs χ hM hcr h3 hq, fun q p hq hp => thm1c cs χ hM hcr h3 hq hp⟩⟩
  refine MOPOLY.mo_unique cs χ hM ha ha' hP (prop3 cs χ hM ha ha' hG s fun s' h' => ?_)
  by_contra hc
  push Not at hc
  exact h' ((hs s').1 hc)
end MOORDERS
