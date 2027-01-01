/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanthm3
public import Library.Steps.Fanatypea

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## The statement -/

namespace FANB3H

section Statement
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below)
open FANATYPEA (IsPolytope0)
open FANTHM3 (IsA3 IsA4 IsB3)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **The doubled cluster fan is polytopal by the values `H_i`**: there is a function `f` that is linear on each cone of the fan, is strictly convex, and has the value `H_i` at each vector `ζ^n g ω_i`;
the set `{f ≤ 1}` is a convex polytope with `0` in its interior, and the fan is the fan of its faces;
the set `Q_H` of the linear functions that are at most `H_i` at each `ζ^n g ω_i` is a convex polytope, and the fan is its normal fan. -/
def PolytopalBy {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) : Prop :=
  ∃ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f ∧
    (∀ (n : ℤ) (g : W) (i : B), f (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i) ∧
    (IsPolytope0 {z | f z ≤ 1} ∧ IsFaceFanOf cs χ ω k {z | f z ≤ 1}) ∧
    (∃ S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), S.Finite ∧ {L | Below cs χ ω H L} = convexHull ℝ S) ∧ IsNormalFanOf cs χ ω k {L | Below cs χ ω H L}

/-- For each finite Coxeter system with this matrix, either colouring
and the vector `H = (35, 59, 34 √2)`: the Coxeter number is `6`; `H` is a height for the matrix `N = N(W)`, that is `H_i > 0`, `H_(i*) = H_i` and `N H < 2 H` in each coordinate;
the spectral radius of `N` is less than `2`; there is a strictly convex function that is linear on each cone of the fan and has the values `H_i`, the fan is the fan of the faces of a convex polytope
with `0` in its interior, and it is the normal fan of a convex polytope.

Source: the geometry paper "Convex polytopes and cluster stability spaces from doubled cluster fans", Main Theorem A
and Theorem 5.2, for type B_3.

Hand proof: The standard matrix of type B_3 has three nodes in a path with edge numbers 3 and 4. So the statement is
the statement on a diagram of this shape (DIAGRAMB3), applied to the nodes 0, 1, 2.

Fidelity: Only type B_3. Both colourings are included. The heights are given by explicit numbers. The types A_3 and
A_4 are in other statements. -/
def TYPEB3 : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.B 3) W) (χ : Bicolouring cs) (ω : Fin 3 → Fin 3 →₀ ℝ), IsFundamentalWeights (_root_.CoxeterMatrix.B 3) ω →
    χ.order = 6 ∧
    (∀ N : Matrix (Fin 3) (Fin 3) ℝ, IsFanMatrix cs χ ω N → IsHeight cs ω N ![35, 59, 34 * √2] ∧ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ∀ k, IsDecoration cs χ k → PolytopalBy cs χ ω k ![35, 59, 34 * √2]

/-- three nodes, `Γ_ab = 1`, `Γ_bc = √2`, `Γ_ac = 0`, where `Γ_ij = 2 cos(π / m_ij)`, on any set of nodes. The diagram is irreducible.

Source: the geometry paper "Convex polytopes and cluster stability spaces from doubled cluster fans", Theorem 5.2 and
its proof.

Hand proof: Here h = 6 and theta = pi/8. Write c = cos(theta) and s = sin(theta), so 0.9238 < c < 0.9239 and 0.3826 <
s < 0.3827. Each node is its own opposite: h is even, so i -> i* keeps the colour, and the two edges have different
numbers. Take H = (35, 59, 34 sqrt(2)). The inequality N H < 2 H has three rows. The first is 59 + 70 = 129 < 140 c.
The second is c (35 + 68) + 59 s < 118. The third is sqrt(2) (59 c + 35 s) < 68 sqrt(2). All three follow from the
bounds on c and s. Now the theorem that such heights give a strictly convex function (Proposition 5.3 of that paper;
here UNIT_FANTHM3) gives this function, the polytope whose normal fan is the fan, and the polytope whose face fan is
the fan.

Fidelity: The numbers are those of the printed proof. The statement is for every irreducible system with three nodes
and this diagram, with either colouring. It is not only for the standard matrix. -/
def DIAGRAMB3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (a b c : B), IsB3 M a b c →
    IsIrreducible M ∧ ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ H : B → ℝ, H a = 35 → H b = 59 → H c = 34 * √2 →
      χ.order = 6 ∧
      (∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N → IsHeight cs ω N H ∧ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
      ∀ k, IsDecoration cs χ k → PolytopalBy cs χ ω k H

def NAMES : Prop :=
  ∀ (B : Type) [DecidableEq B] (M : CoxeterMatrix B),
    (∀ a b c, IsA3 M a b c ↔ ∃ e : B ≃ Fin 3, (e a = 0 ∧ e b = 1 ∧ e c = 2) ∧ ∀ i j, M i j = _root_.CoxeterMatrix.A 3 (e i) (e j)) ∧
    (∀ a b c d, IsA4 M a b c d ↔ ∃ e : B ≃ Fin 4, (e a = 0 ∧ e b = 1 ∧ e c = 2 ∧ e d = 3) ∧ ∀ i j, M i j = _root_.CoxeterMatrix.A 4 (e i) (e j)) ∧
    (∀ a b c, IsB3 M a b c ↔ ∃ e : B ≃ Fin 3, (e a = 0 ∧ e b = 1 ∧ e c = 2) ∧ ∀ i j, M i j = _root_.CoxeterMatrix.B 3 (e i) (e j))

/-- let `W` be finite and irreducible of rank at least 3, with either colouring. If the spectral radius of `N(W)` is less than `2`,
then the diagram is `A_3`, `A_4` or `B_3`.

Source: the geometry paper "Convex polytopes and cluster stability spaces from doubled cluster fans", Theorem 5.1, the
list of the groups.

Hand proof: The spectral radius of N is less than 2, so there is a positive vector H with N H < 2 H. In rank at least
3 this inequality leaves only three diagrams: the path with three nodes, the path with four nodes, and the path with
three nodes and one edge with the number 4. These are A_3, A_4 and B_3.

Fidelity: Rank at least 3. This is one direction only, and no polytope occurs in it: if rho(N) < 2, then W is one of
these types. The step from a polytope to rho(N) < 2 is UNIT_FANTIGHT, clause (3). The other direction is in other
statements. As Coxeter groups B_3 and C_3 are the same, so C_3 is not named. -/
def ONLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 3 ≤ Fintype.card B →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N → spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 →
      (∃ a b c, IsA3 M a b c) ∨ (∃ a b c d, IsA4 M a b c d) ∨ ∃ a b c, IsB3 M a b c

/-- if the fan is the normal fan of `Q_H`, then `Q_H` is the convex hull of a finite set.

Source: a step towards Theorem 5.1 of the geometry paper "Convex polytopes and cluster stability spaces from doubled
cluster fans": the set that is cut out by the inequalities is a polytope.

Hand proof: Let Q be the set of the linear functions that satisfy all the inequalities, and suppose that the fan is
its normal fan. For each maximal cone c choose the point p_c of Q whose normal cone is c. Each vector z lies in some
maximal cone c, and then the maximum of L(z) for L in Q is attained at p_c. Suppose that a point of Q is not in the
convex hull of the finitely many points p_c. Then a hyperplane separates it from this hull. The hyperplane is given by
the evaluation at some vector z, and this contradicts the choice of p_c for the cone of z. So Q is contained in the
convex hull of the points p_c. The other inclusion holds because Q is convex.

Fidelity: The statement supplies the word "polytope" (the convex hull of a finite set) for the normal fan clause of
the theorem, where the set is given by inequalities. -/
def QPOLYTOPE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ H : B → ℝ, IsNormalFanOf cs χ ω k {L | Below cs χ ω H L} →
      ∃ S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), S.Finite ∧ {L | Below cs χ ω H L} = convexHull ℝ S

def UNIT_FANB3H : Prop := TYPEB3 ∧ DIAGRAMB3 ∧ NAMES ∧ ONLY ∧ QPOLYTOPE

end Statement
end FANB3H

namespace FANB3H

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below)
open FANATYPEA (IsPolytope0)
open FANRAD (Gm Arm Dg)
open FANTHM2 (ConvexHeight)
open FANTHM3 (IsA3 IsA4 IsB3)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-! ## The diagrams and the matrices of Mathlib -/
section Names
variable {B : Type} [DecidableEq B] {M : CoxeterMatrix B}

theorem Gm_eq {i j : B} (h : i ≠ j) : Gm M i j = 2 * Real.cos (Real.pi / M i j) := by
  unfold FANRAD.Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_right h]

/-- the number `Γ_ij` determines the entry `m_ij` -/
theorem entry {i j : B} (h : i ≠ j) {n : ℕ} (hn : 1 ≤ n) (hg : Gm M i j = 2 * Real.cos (Real.pi / n)) : M i j = n := by
  have hπ := Real.pi_pos
  have rng : ∀ m : ℕ, Real.pi / m ∈ Set.Icc 0 Real.pi := fun m => by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hπ.le]
    · exact div_le_self hπ.le (by exact_mod_cast hm)
  rw [Gm_eq h] at hg
  have h1 := Real.injOn_cos (rng (M i j)) (rng n) (mul_left_cancel₀ two_ne_zero hg)
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have m0 : (M i j : ℝ) ≠ 0 := fun h0 => by
    rw [h0, div_zero] at h1
    exact (div_pos hπ (lt_of_le_of_ne (Nat.cast_nonneg n) n0.symm)).ne h1
  have h2 : (M i j : ℝ) = n := by
    field_simp at h1
    linarith
  exact_mod_cast h2

theorem two_cos (n : ℕ) : (n = 2 → 2 * Real.cos (Real.pi / n) = 0) ∧ (n = 3 → 2 * Real.cos (Real.pi / n) = 1) ∧ (n = 4 → 2 * Real.cos (Real.pi / n) = √2) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> push_cast
  · rw [Real.cos_pi_div_two]; ring
  · rw [Real.cos_pi_div_three]; ring
  · rw [Real.cos_pi_div_four]; ring

theorem ne_of {i j : B} (h : Gm M i j ≠ 0) : i ≠ j := fun e => h (by unfold FANRAD.Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_left e, mul_zero])

theorem entry2 {i j : B} (h : i ≠ j) : Gm M i j = 0 ↔ M i j = 2 :=
  ⟨fun hg => entry h (by norm_num) (hg.trans ((two_cos 2).1 rfl).symm), fun hm => by rw [Gm_eq h, hm]; exact (two_cos 2).1 rfl⟩
theorem entry3 {i j : B} (h : i ≠ j) : Gm M i j = 1 ↔ M i j = 3 :=
  ⟨fun hg => entry h (by norm_num) (hg.trans ((two_cos 3).2.1 rfl).symm), fun hm => by rw [Gm_eq h, hm]; exact (two_cos 3).2.1 rfl⟩
theorem entry4 {i j : B} (h : i ≠ j) : Gm M i j = √2 ↔ M i j = 4 :=
  ⟨fun hg => entry h (by norm_num) (hg.trans ((two_cos 4).2.2 rfl).symm), fun hm => by rw [Gm_eq h, hm]; exact (two_cos 4).2.2 rfl⟩

omit [DecidableEq B] in
/-- three different nodes `a, b, c` that are all nodes, as a numbering -/
theorem num3 {a b c : B} (all : ∀ x, x = a ∨ x = b ∨ x = c) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : ∃ e : B ≃ Fin 3, e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  have hb : Function.Bijective ![a, b, c] := by
    constructor
    · intro x y; fin_cases x <;> fin_cases y <;> simp [ab, bc, ac, ab.symm, bc.symm, ac.symm]
    · intro x
      rcases all x with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  exact ⟨(Equiv.ofBijective _ hb).symm, (Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl⟩

omit [DecidableEq B] in
theorem num4 {a b c d : B} (all : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ e : B ≃ Fin 4, e a = 0 ∧ e b = 1 ∧ e c = 2 ∧ e d = 3 := by
  have hb : Function.Bijective ![a, b, c, d] := by
    constructor
    · intro x y; fin_cases x <;> fin_cases y <;> simp [ab, bc, ac, ad, bd, cd, ab.symm, bc.symm, ac.symm, ad.symm, bd.symm, cd.symm]
    · intro x
      rcases all x with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  exact ⟨(Equiv.ofBijective _ hb).symm, (Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl⟩

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
theorem fin4 (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide

/-- the entries of the three matrices of Mathlib -/
theorem A3v : ∀ i j : Fin 3, _root_.CoxeterMatrix.A 3 i j = !![1, 3, 2; 3, 1, 3; 2, 3, 1] i j := fun i j => by fin_cases i <;> fin_cases j <;> rfl
theorem A4v : ∀ i j : Fin 4, _root_.CoxeterMatrix.A 4 i j = !![1, 3, 2, 2; 3, 1, 3, 2; 2, 3, 1, 3; 2, 2, 3, 1] i j := fun i j => by fin_cases i <;> fin_cases j <;> rfl
theorem B3v : ∀ i j : Fin 3, _root_.CoxeterMatrix.B 3 i j = !![1, 3, 2; 3, 1, 4; 2, 4, 1] i j := fun i j => by fin_cases i <;> fin_cases j <;> rfl

theorem nameA3 (a b c : B) : IsA3 M a b c ↔ ∃ e : B ≃ Fin 3, (e a = 0 ∧ e b = 1 ∧ e c = 2) ∧ ∀ i j, M i j = _root_.CoxeterMatrix.A 3 (e i) (e j) := by
  constructor
  · intro S
    have n1 : a ≠ b := ne_of (by rw [S.ab]; exact one_ne_zero)
    have n2 : b ≠ c := ne_of (by rw [S.bc]; exact one_ne_zero)
    have m1 := (entry3 n1).1 S.ab
    have m2 := (entry3 n2).1 S.bc
    have m3 := (entry2 S.ne).1 S.ac
    have m1' := (M.symmetric b a).trans m1
    have m2' := (M.symmetric c b).trans m2
    have m3' := (M.symmetric c a).trans m3
    obtain ⟨e, h1, h2, h3⟩ := num3 S.all n1 n2 S.ne
    refine ⟨e, ⟨h1, h2, h3⟩, fun i j => ?_⟩
    rw [A3v]
    rcases S.all i with rfl | rfl | rfl <;> rcases S.all j with rfl | rfl | rfl <;> simp [h1, h2, h3, m1, m2, m3, m1', m2', m3']
  · rintro ⟨e, ⟨h1, h2, h3⟩, hm⟩
    have ne : ∀ {x y : B}, e x ≠ e y → x ≠ y := fun h h' => h (by rw [h'])
    refine ⟨fun x => ?_, ne (by rw [h1, h3]; decide), (entry3 (ne (by rw [h1, h2]; decide))).2 ?_, (entry3 (ne (by rw [h2, h3]; decide))).2 ?_, (entry2 (ne (by rw [h1, h3]; decide))).2 ?_⟩
    · rcases fin3 (e x) with h | h | h
      exacts [Or.inl (e.injective (h.trans h1.symm)), Or.inr (Or.inl (e.injective (h.trans h2.symm))), Or.inr (Or.inr (e.injective (h.trans h3.symm)))]
    · rw [hm, h1, h2]; decide
    · rw [hm, h2, h3]; decide
    · rw [hm, h1, h3]; decide

theorem nameB3 (a b c : B) : IsB3 M a b c ↔ ∃ e : B ≃ Fin 3, (e a = 0 ∧ e b = 1 ∧ e c = 2) ∧ ∀ i j, M i j = _root_.CoxeterMatrix.B 3 (e i) (e j) := by
  constructor
  · intro S
    have n1 : a ≠ b := ne_of (by rw [S.ab]; exact one_ne_zero)
    have n2 : b ≠ c := ne_of (by rw [S.bc]; positivity)
    have m1 := (entry3 n1).1 S.ab
    have m2 := (entry4 n2).1 S.bc
    have m3 := (entry2 S.ne).1 S.ac
    have m1' := (M.symmetric b a).trans m1
    have m2' := (M.symmetric c b).trans m2
    have m3' := (M.symmetric c a).trans m3
    obtain ⟨e, h1, h2, h3⟩ := num3 S.all n1 n2 S.ne
    refine ⟨e, ⟨h1, h2, h3⟩, fun i j => ?_⟩
    rw [B3v]
    rcases S.all i with rfl | rfl | rfl <;> rcases S.all j with rfl | rfl | rfl <;> simp [h1, h2, h3, m1, m2, m3, m1', m2', m3']
  · rintro ⟨e, ⟨h1, h2, h3⟩, hm⟩
    have ne : ∀ {x y : B}, e x ≠ e y → x ≠ y := fun h h' => h (by rw [h'])
    refine ⟨fun x => ?_, ne (by rw [h1, h3]; decide), (entry3 (ne (by rw [h1, h2]; decide))).2 ?_, (entry4 (ne (by rw [h2, h3]; decide))).2 ?_, (entry2 (ne (by rw [h1, h3]; decide))).2 ?_⟩
    · rcases fin3 (e x) with h | h | h
      exacts [Or.inl (e.injective (h.trans h1.symm)), Or.inr (Or.inl (e.injective (h.trans h2.symm))), Or.inr (Or.inr (e.injective (h.trans h3.symm)))]
    · rw [hm, h1, h2]; decide
    · rw [hm, h2, h3]; decide
    · rw [hm, h1, h3]; decide

theorem nameA4 (a b c d : B) : IsA4 M a b c d ↔ ∃ e : B ≃ Fin 4, (e a = 0 ∧ e b = 1 ∧ e c = 2 ∧ e d = 3) ∧ ∀ i j, M i j = _root_.CoxeterMatrix.A 4 (e i) (e j) := by
  constructor
  · intro S
    have n1 : a ≠ b := ne_of (by rw [S.ab]; exact one_ne_zero)
    have n2 : b ≠ c := ne_of (by rw [S.bc]; exact one_ne_zero)
    have n3 : c ≠ d := ne_of (by rw [S.cd]; exact one_ne_zero)
    have m1 := (entry3 n1).1 S.ab
    have m2 := (entry3 n2).1 S.bc
    have m3 := (entry3 n3).1 S.cd
    have m4 := (entry2 S.nac).1 S.ac
    have m5 := (entry2 S.nad).1 S.ad
    have m6 := (entry2 S.nbd).1 S.bd
    have m1' := (M.symmetric b a).trans m1
    have m2' := (M.symmetric c b).trans m2
    have m3' := (M.symmetric d c).trans m3
    have m4' := (M.symmetric c a).trans m4
    have m5' := (M.symmetric d a).trans m5
    have m6' := (M.symmetric d b).trans m6
    obtain ⟨e, h1, h2, h3, h4⟩ := num4 S.all n1 S.nac S.nad n2 S.nbd n3
    refine ⟨e, ⟨h1, h2, h3, h4⟩, fun i j => ?_⟩
    rw [A4v]
    rcases S.all i with rfl | rfl | rfl | rfl <;> rcases S.all j with rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, m1, m2, m3, m4, m5, m6, m1', m2', m3', m4', m5', m6']
  · rintro ⟨e, ⟨h1, h2, h3, h4⟩, hm⟩
    have ne : ∀ {x y : B}, e x ≠ e y → x ≠ y := fun h h' => h (by rw [h'])
    refine ⟨fun x => ?_, ne (by rw [h1, h3]; decide), ne (by rw [h1, h4]; decide), ne (by rw [h2, h4]; decide), (entry3 (ne (by rw [h1, h2]; decide))).2 ?_, (entry3 (ne (by rw [h2, h3]; decide))).2 ?_,
      (entry3 (ne (by rw [h3, h4]; decide))).2 ?_, (entry2 (ne (by rw [h1, h3]; decide))).2 ?_, (entry2 (ne (by rw [h1, h4]; decide))).2 ?_, (entry2 (ne (by rw [h2, h4]; decide))).2 ?_⟩
    · rcases fin4 (e x) with h | h | h | h
      exacts [Or.inl (e.injective (h.trans h1.symm)), Or.inr (Or.inl (e.injective (h.trans h2.symm))), Or.inr (Or.inr (Or.inl (e.injective (h.trans h3.symm)))),
        Or.inr (Or.inr (Or.inr (e.injective (h.trans h4.symm))))]
    · rw [hm, h1, h2]; decide
    · rw [hm, h2, h3]; decide
    · rw [hm, h3, h4]; decide
    · rw [hm, h1, h3]; decide
    · rw [hm, h1, h4]; decide
    · rw [hm, h2, h4]; decide

/-- the diagram `a - b = c` is irreducible -/
theorem irr [Fintype B] {a b c : B} (S : IsB3 M a b c) : IsIrreducible M := by
  have adj : ∀ {x y : B}, Gm M x y ≠ 0 → (coxeterGraph M).Adj x y := fun h => by
    obtain ⟨h1, h2⟩ := FANRAD.adj_of_Gm h
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨h1, Or.inl h2⟩
  have r : ∀ x, (coxeterGraph M).Reachable x b := fun x => by
    rcases S.all x with rfl | rfl | rfl
    · exact (adj (by rw [S.ab]; exact one_ne_zero)).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact (adj (by rw [S.bc]; positivity)).reachable.symm
  have : Nonempty B := ⟨b⟩
  exact ⟨⟨b⟩, ⟨fun x y => (r x).trans (r y).symm⟩⟩

/-- the diagram `a - b = c` as an arm with the one edge `a - b` that ends at `b`, and the leaf `c` -/
theorem arm [Fintype B] {a b c : B} (S : IsB3 M a b c) : ∃ e : ℕ → B, e 1 = a ∧ e 2 = b ∧ Arm M e 1 ∧ e 1 ≠ c ∧ Gm M (e 2) c ^ 2 = 2 ∧
    (∀ l, l ≠ e 1 → l ≠ c → Gm M (e 2) l = 0) ∧ ∀ l, l ≠ e 2 → Gm M c l = 0 := by
  obtain ⟨n1, n2⟩ := S.nn
  obtain ⟨e, e1, e2⟩ : ∃ e : ℕ → B, e 1 = a ∧ e 2 = b := ⟨fun n => if n = 1 then a else b, rfl, rfl⟩
  refine ⟨e, e1, e2, fun k h1 hk j => ?_, by rw [e1]; exact S.ne, by rw [e2, S.bc, Real.sq_sqrt (by norm_num)], fun l l1 l2 => ?_, fun l l1 => ?_⟩
  · obtain rfl : k = 1 := by omega
    rw [ite_eq_right (fun h => absurd h.1 (by norm_num) : ¬ (2 ≤ 1 ∧ j = e (1 - 1))), add_zero, e1, show e (1 + 1) = b from e2]
    rcases S.all j with rfl | rfl | rfl
    · rw [ite_eq_right n1, FANTHM3.Gm_ii]
    · rw [ite_eq_left rfl, S.ab]
    · rw [ite_eq_right n2.symm, S.ac]
  · rw [e1] at l1; rw [e2]
    rcases S.all l with rfl | rfl | rfl
    exacts [absurd rfl l1, FANTHM3.Gm_ii _, absurd rfl l2]
  · rw [e2] at l1
    rcases S.all l with rfl | rfl | rfl
    exacts [by rw [FANRAD.Gm_symm]; exact S.ac, absurd rfl l1, FANTHM3.Gm_ii _]
end Names

/-! ## The set `Q_H` is a polytope -/
section Dual
variable {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

/-- a finite set of linear functions that has the largest value of `Q` at each vector has the convex hull `Q`, if `Q` is convex and contains it -/
theorem hull_of_max {Q S : Set (U →ₗ[ℝ] ℝ)} (hS : S.Finite) (hSQ : S ⊆ Q) (hQ : Convex ℝ Q) (hmax : ∀ z : U, ∃ p ∈ S, ∀ q ∈ Q, q z ≤ p z) : Q = convexHull ℝ S := by
  refine Set.Subset.antisymm (fun q hq => ?_) (convexHull_min hSQ hQ)
  by_contra hn
  let Φ : (U →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (U →ₗ[ℝ] ℝ)) → ℝ) := (Module.finBasis ℝ (U →ₗ[ℝ] ℝ)).equivFun
  have h1 : Φ q ∉ convexHull ℝ (Φ '' S) := fun h => by
    have h' : convexHull ℝ (Φ '' S) = Φ '' convexHull ℝ S := (Φ.toLinearMap.image_convexHull S).symm
    rw [h'] at h
    obtain ⟨p, hp, e⟩ := h
    exact hn (Φ.injective e ▸ hp)
  obtain ⟨g, u, g1, g2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Φ '' S)) ((hS.image Φ).isCompact_convexHull ℝ).isClosed h1
  obtain ⟨z, hz⟩ := (Module.evalEquiv ℝ U).surjective (g.toLinearMap ∘ₗ Φ.toLinearMap)
  have hz' : ∀ p : U →ₗ[ℝ] ℝ, g (Φ p) = p z := fun p => (LinearMap.congr_fun hz p).symm
  obtain ⟨p, hp, hm⟩ := hmax z
  have h2 := g1 _ (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)
  rw [hz'] at h2 g2
  exact absurd (hm q hq) (not_le.2 (h2.trans g2))
end Dual

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω hM in
theorem q_polytope {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {H : B → ℝ} (h : IsNormalFanOf cs χ ω k {L | Below cs χ ω H L}) :
    ∃ S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), S.Finite ∧ {L | Below cs χ ω H L} = convexHull ℝ S := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  choose p hp hc using h
  refine ⟨Set.range fun c : {c // c ∈ facets (Xi cs χ ω k)} => p c.1 c.2, Set.finite_range _, hull_of_max (Set.finite_range _) ?_ ?_ fun z => ?_⟩
  · rintro _ ⟨c, rfl⟩; exact hp c.1 c.2
  · intro L hL L' hL' s t hs ht hst n g i
    have h1 := mul_le_mul_of_nonneg_left (hL n g i) hs
    have h2 := mul_le_mul_of_nonneg_left (hL' n g i) ht
    show s * _ + t * _ ≤ _
    have h3 : s * H i + t * H i = H i := by rw [← add_mul, hst, one_mul]
    linarith
  · obtain ⟨c, h1, h2⟩ := hF.2.2.2.2 z trivial
    obtain ⟨d, h3, h4⟩ := FANPOLY.facet_cover cs χ hF c h1
    have h5 := FANREAL.cone_mono h4 h2
    rw [hc d h3] at h5
    exact ⟨p d h3, ⟨⟨d, h3⟩, rfl⟩, h5⟩

/-! ## The height -/

/-- the numbers `cos(π/8)` and `sin(π/8)` -/
theorem numbers {θ : ℝ} (hθ : θ = Real.pi / 8) (c0 : 0 < Real.cos θ) (s0 : 0 < Real.sin θ) :
    0.9238 < Real.cos θ ∧ Real.cos θ < 0.9239 ∧ 0.3826 < Real.sin θ ∧ Real.sin θ < 0.3827 := by
  have q1 : 1.41421 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have q2 : √2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have cc : Real.cos θ ^ 2 = (2 + √2) / 4 := by
    rw [Real.cos_sq, hθ, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
  have ss : Real.sin θ ^ 2 = (2 - √2) / 4 := by rw [Real.sin_sq, cc]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

variable {a b c : B} (S : IsB3 M a b c) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)

include hω hM hN S in
/-- **the vector `(35, 59, 34 √2)` is a height** -/
theorem height {H : B → ℝ} (ha : H a = 35) (hb : H b = 59) (hc : H c = 34 * √2) : χ.order = 6 ∧ IsHeight cs ω N H := by
  obtain ⟨n1, n2⟩ := S.nn
  have hc3 : 3 ≤ Fintype.card B := (FANTHM3.card3 S.univ n1 S.ne n2).ge
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have F := FANRAD.mkNf hω hM hN hv he hs1 hs2 ((unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN).2.1
  have G := FANRAD.mkDg cs hM hc3 (ord_two cs χ hω hM) hv he
  have s0 : 0 < Real.sin (ang χ) := FANTIGHT.sin_ang (χ := χ) hω hM
  have c0 : 0 < Real.cos (ang χ) := (FANRAD.ang_range (χ := χ) hω hM).2
  have s2 : 0 < √2 := by positivity
  have s22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have cb : Gm M c b = √2 := by rw [FANRAD.Gm_symm]; exact S.bc
  obtain ⟨e, e1, e2, A, k1, k2, k3, k4⟩ := arm S
  have R := FANDELTA3.B_rows hω hM hN hs2 G F A le_rfl (q := c) k1 k2 k3 k4
  have h6 : χ.order = 6 := R.1
  -- each node is its own opposite node
  have hst : ∀ i, st i = i := by
    have col : ∀ i, bit χ (st i) = bit χ i := fun i => by
      have h1 := hs1 i; have h2 := bit_le χ i; have h3 := bit_le χ (st i)
      omega
    have b1 := bit_adj χ (FANRAD.adj_of_Gm (show Gm M a b ≠ 0 by rw [S.ab]; exact one_ne_zero)).1 (FANRAD.adj_of_Gm (show Gm M a b ≠ 0 by rw [S.ab]; exact one_ne_zero)).2
    have b2 := bit_adj χ (FANRAD.adj_of_Gm (show Gm M c b ≠ 0 by rw [cb]; exact s2.ne')).1 (FANRAD.adj_of_Gm (show Gm M c b ≠ 0 by rw [cb]; exact s2.ne')).2
    have x1 := bit_le χ a; have x2 := bit_le χ b; have x3 := bit_le χ c
    have hb' : st b = b := by
      have h := col b
      rcases S.all (st b) with h' | h' | h'
      · rw [h'] at h; omega
      · exact h'
      · rw [h'] at h; omega
    have ne1 : (1 : ℝ) ≠ √2 := fun h => by rw [← h] at s22; norm_num at s22
    have ha' : st a = a := by
      have h := col a
      rcases S.all (st a) with h' | h' | h'
      · exact h'
      · rw [h'] at h; omega
      · have g := F.star a b
        rw [h', hb', cb, S.ab] at g
        exact absurd g.symm ne1
    have hc' : st c = c := by
      have h := col c
      rcases S.all (st c) with h' | h' | h'
      · have g := F.star c b
        rw [h', hb', cb, S.ab] at g
        exact absurd g ne1
      · rw [h'] at h; omega
      · exact h'
    intro i
    rcases S.all i with rfl | rfl | rfl <;> assumption
  have hp : ∀ i, 0 < H i := fun i => by
    rcases S.all i with rfl | rfl | rfl
    · rw [ha]; norm_num
    · rw [hb]; norm_num
    · rw [hc]; positivity
  have hinv : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → H i' = H i := fun i i' g h => FANTHM3.inv_of_star hω hs1 hs2 (y := H) (fun i => by rw [hst]) i i' g h
  have hθ : ang χ = Real.pi / 8 := by have := ang_mul χ; rw [h6] at this; push_cast at this; linarith
  obtain ⟨x1, x2, y1, y2⟩ := numbers hθ c0 s0
  -- the three rows
  have r1 := FANDELTA3.row_arm hs2 F ⟨hp, hinv⟩ A (a := 1) le_rfl le_rfl (by omega)
  obtain ⟨rb, rc⟩ := R.2.1 H
  have rb' : (N *ᵥ H) b = Real.cos (ang χ) * (H a + √2 * H c) + Real.sin (ang χ) * H b := by rw [← e1, ← e2]; exact rb
  have rc' : (N *ᵥ H) c = √2 * (Real.cos (ang χ) * H b + Real.sin (ang χ) * H a) := by rw [← e1, ← e2]; exact rc
  unfold FANDELTA3.Rn FANDELTA3.hs at r1
  norm_num at r1
  simp only [FANDELTA3.sn_one, FANTHM3.sn_two, e1, e2, ha, hb] at r1
  refine ⟨h6, hp, hinv, fun i => ?_⟩
  rcases S.all i with rfl | rfl | rfl
  · rw [ha]
    have w : 0 < Real.sin (ang χ) * (140 * Real.cos (ang χ) - 129) := mul_pos s0 (by linarith)
    have w' : 0 < 2 * Real.sin (ang χ) * Real.cos (ang χ) * (2 * 35 - (N *ᵥ H) i) := by linarith
    have := (mul_pos_iff_of_pos_left (show 0 < 2 * Real.sin (ang χ) * Real.cos (ang χ) by positivity)).1 w'
    linarith
  · rw [rb', ha, hb, hc, show √2 * (34 * √2) = 68 by linear_combination 34 * s22]
    linarith
  · rw [rc', ha, hb, hc]
    have : √2 * (Real.cos (ang χ) * 59 + Real.sin (ang χ) * 35) < √2 * 68 := mul_lt_mul_of_pos_left (by linarith) s2
    linarith

include hω S in
theorem main {H : B → ℝ} (ha : H a = 35) (hb : H b = 59) (hc : H c = 34 * √2) :
    χ.order = 6 ∧ (∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N → IsHeight cs ω N H ∧ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧ ∀ k, IsDecoration cs χ k → PolytopalBy cs χ ω k H := by
  have hM := irr S
  have hc2 : 2 ≤ Fintype.card B := by rw [FANTHM3.card3 S.univ S.nn.1 S.ne S.nn.2]; norm_num
  obtain ⟨N₀, hN₀, -⟩ := (unitProof_FANRHO B W M cs hM χ ω hω).2.1
  obtain ⟨k₀, hk₀⟩ := F78.decorationExists_glue B W M cs hM χ
  have U := fun (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N) k (hk : IsDecoration cs χ k) => FANTHM3.unitProof_FANTHM3 B W M cs hM hc2 χ ω hω k hk N hN
  have C := fun (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N) k (hk : IsDecoration cs χ k) => ((U N hN k hk).2.2.2.2.2.2 H (height hω hM S hN ha hb hc).2).2.2.2
  refine ⟨(height hω hM S hN₀ ha hb hc).1, fun N hN => ⟨(height hω hM S hN ha hb hc).2, ?_⟩, fun k hk => ?_⟩
  · obtain ⟨f, h1, -, h3, -⟩ := C N hN k₀ hk₀
    exact (U N hN k₀ hk₀).2.2.2.2.2.1.1 ⟨f, h1, h3⟩
  · obtain ⟨f, h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := C N₀ hN₀ k hk
    exact ⟨f, h1, h3, h2, ⟨⟨⟨_, h6, h7⟩, h8⟩, h9⟩, q_polytope hω hM hk h4, h4⟩

end Main

theorem unitProof_FANB3H : UNIT_FANB3H := by
  have hd : DIAGRAMB3 := fun B W _ _ M _ _ cs a b c S => ⟨irr S, fun χ ω hω H ha hb hc => main hω S ha hb hc⟩
  refine ⟨fun W _ _ cs χ ω hω => ?_, hd, fun B _ M => ⟨nameA3, nameA4, nameB3⟩, ?_, fun B W _ _ M _ _ cs hM χ ω hω k hk H h => q_polytope hω hM hk h⟩
  · exact (hd (Fin 3) W _ cs 0 1 2 ((nameB3 0 1 2).2 ⟨Equiv.refl _, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩)).2 χ ω hω _ rfl rfl rfl
  · intro B W _ _ M _ _ cs hM hc χ ω hω N hN hρ
    obtain ⟨H, hH⟩ := FANTHM3.height_ex hω hM hN hρ
    obtain ⟨v, st, hv, he, -, -⟩ := FANDELTA3.data hω hM hN
    rcases FANTHM3.shape hω hM hN hH hc (FANRAD.mkDg cs hM hc (ord_two cs χ hω hM) hv he) with ⟨e, -, S, -⟩ | ⟨e, -, S, -⟩ | ⟨e, q, -, -, -, -, -, S, -⟩
    exacts [Or.inl ⟨_, _, _, S⟩, Or.inr (Or.inl ⟨_, _, _, _, S⟩), Or.inr (Or.inr ⟨_, _, _, S⟩)]

end FANB3H
