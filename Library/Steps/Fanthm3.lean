/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanthm2
public import Library.Steps.Fandelta3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FANTHM3

section Statement
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below O1)
open FANTIGHT (Common CondE)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **The doubled cluster fan as a normal fan or a face fan, and the spectral radius of the matrix N.**

Source: the geometry paper "Convex polytopes and cluster stability spaces from doubled cluster fans", Main Theorem A
and Theorem 5.1, with the proposition after it that the numbers H_i give a strictly convex function.

Hand proof: Write h for the Coxeter number, theta = pi/(h+2), zeta = exp(i theta), and N for the matrix with
nonnegative entries of the statement.

(a) If N has spectral radius less than 2, then a partial sum H of the series of the vectors (1/2)^k N^k 1, with
enough terms, is positive and satisfies N H < 2 H. The matrix N commutes with the node symmetry i -> i*, so H_i =
H_(i*).

(b) If the fan is a normal fan or a face fan of a polytope, it carries a strictly convex function that is linear on
the cones. At each node the relation between neighbouring rays gives a strict inequality, because the two rays that it
compares are not in one cone. So a positive vector H with N H < 2 H exists, and the spectral radius is less than 2.

(c) Conversely let H be a positive vector with N H < 2 H and H_i = H_(i*). In rank 2 the claim is an explicit
inequality between sines and cosines for a linear function on the rays. In rank at least 3 the inequality forces the
diagram: a path with three nodes and h = 4, a path with four nodes and h = 5, or three nodes with one double edge and
h = 6. For each of the three diagrams one proves the pair sentence: if a real linear function L satisfies L <= H_i on
all vectors zeta^n g omega_i, and equality holds at two of them, then these two rays lie in a common cone. The
remaining cases of the pair sentence are finite calculations with the coordinates of the orbits of the weights;
general lemmas and the reversal of the order give the other angles.

(d) Let f be the function that is linear on each cone and has the value H_i at zeta^n g omega_i. The pair sentence
says that f is strictly convex. So the fan is the normal fan of the polytope Q_H = {L : L <= H_i on all these
vectors}, and it is the face fan of {f <= 1}, which is the convex hull of the vectors zeta^n g omega_i / H_i.

The printed proof of the sufficiency is different: it deforms the angle uniformly. The formal proof goes through the
three diagrams.

Fidelity: The rank is at least 2 here; rank 1 is not in this statement. The three conditions (normal fan, face fan,
strictly convex function) are each equivalent to the condition on the spectral radius. In rank at least 3 the list of
groups appears as (n, h) = (3,4), (4,5), (3,6). The set P in the conditions on the normal fan and on the face fan is
any set, not assumed to be a polytope; that a polytope exists comes from the clause on ConvexHeight and from
FANB3H.QPOLYTOPE. The statement adds the pair sentence and the explicit sets of the normal fan and the face fan. That
these groups do have spectral radius less than 2 is not part of this statement; for B_3 see the statement on type B_3.
The weights of the library are twice the printed ones, which changes H by a factor and no fan. -/
def UNIT_FANTHM3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →

      O1 cs χ ω N ∧

      (3 ≤ Fintype.card B → (∃ H : B → ℝ, IsHeight cs ω N H) →
        (Fintype.card B = 3 ∧ χ.order = 4) ∨ (Fintype.card B = 4 ∧ χ.order = 5) ∨ (Fintype.card B = 3 ∧ χ.order = 6)) ∧

      (spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 → ∃ H : B → ℝ, IsHeight cs ω N H) ∧

      ((∃ P, IsNormalFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧ ((∃ P, IsFaceFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
      ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
      -- for each `H > 0` with `H_i = H_(i*)` and `N(W) H < 2 H`
      ∀ H : B → ℝ, IsHeight cs ω N H →

        CondE χ H ∧

        Mid cs χ ω k H ∧

        (∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L → ∀ (i j : B) (g g' : W) (n n' : ℤ),
          L (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i → L (zL χ n' (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))) = H j →
            Common cs χ ω k (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) (zL χ n' (F16.CoxeterSystem.geometricRepresentation cs g' (ω j)))) ∧

        ConvexHeight cs χ ω k H
end Statement
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartT
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Tools for every `W` -/

theorem Gm_ii (i : B) : Gm M i i = 0 := by rw [← FANRAD.Gm_form]; simp

/-- the coordinate `k` of a reflected vector -/
theorem pr_ref (i k : B) (v : B →₀ ℝ) : ⟪simpleRoot k, ϱ (cs.simple i) v⟫ = if k = i then -⟪simpleRoot i, v⟫ else ⟪simpleRoot k, v⟫ + Gm M k i * ⟪simpleRoot i, v⟫ := by
  rw [F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, smul_eq_mul]
  split_ifs with h
  · subst h; rw [F16.Glue.geometricForm_simpleRoot_self]; ring
  · rw [← FANRAD.Gm_form, if_neg h]; ring

include hω in
theorem pr_wt (i k : B) : ⟪simpleRoot k, ω i⟫ = if k = i then 1 else 0 := hω i k

include hω in
theorem ref_ne {i k : B} (h : k ≠ i) : ϱ (cs.simple i) (ω k) = ω k := by
  rw [F16.Glue.geometricRepresentation_simple_apply, pr_wt hω, if_neg h.symm, mul_zero, zero_smul, sub_zero]

include cs hω in
theorem ext_pr {v w : B →₀ ℝ} (h : ∀ k, ⟪simpleRoot k, v⟫ = ⟪simpleRoot k, w⟫) : v = w := by
  refine Finsupp.ext fun j => ?_
  have e : ∀ v : B →₀ ℝ, v j = ∑ k, ⟪simpleRoot k, v⟫ * ω j k := fun v => by
    rw [← form_wt (M := M) hω v j, F16.Glue.geometricForm_comm]
    conv_lhs => rw [← Finsupp.univ_sum_single (ω j), map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Finsupp.single k (ω j k) = (ω j k) • (simpleRoot k : B →₀ ℝ) := by
      show _ = ω j k • Finsupp.single k (1 : ℝ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [e, e]; exact Finset.sum_congr rfl fun k _ => by rw [h]

include hω in
theorem ref_eq (i : B) : ϱ (cs.simple i) (ω i) = -ω i + ∑ j, Gm M i j • ω j := by
  refine ext_pr (cs := cs) hω fun k => ?_
  rw [pr_ref, map_add, map_neg, map_sum, pr_wt hω, pr_wt hω, if_pos rfl]
  simp only [map_smul, smul_eq_mul, pr_wt hω, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs with h
  · subst h; rw [Gm_ii]; ring
  · rw [FANRAD.Gm_symm]; ring

include hω in
/-- a vector can be made dominant for the reflections of `I` by an element that fixes the other weights -/
theorem dom (I : Set B) (z : B →₀ ℝ) : ∃ g : W, (∀ i, i ∉ I → ϱ g (ω i) = ω i) ∧ ∀ k ∈ I, 0 ≤ ⟪simpleRoot k, ϱ g z⟫ := by
  obtain ⟨g, hg, hm⟩ := Set.exists_max_image {g : W | ∀ i, i ∉ I → ϱ g (ω i) = ω i} (fun g => ⟪∑ j, ω j, ϱ g z⟫) (Set.toFinite _) ⟨1, fun i _ => F16.Glue.geometricRepresentation_one_apply cs _⟩
  refine ⟨g, hg, fun k hk => ?_⟩
  by_contra hn
  have h1 := hm (cs.simple k * g) (fun i hi => by
    rw [F16.Glue.geometricRepresentation_mul_apply, hg i hi, ref_ne hω (by rintro rfl; exact hi hk)])
  have h2 : ⟪∑ j, ω j, simpleRoot k⟫ = 1 := by
    rw [F16.Glue.geometricForm_comm, map_sum]
    simp only [pr_wt hω, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, h2, smul_eq_mul, mul_one] at h1
  linarith

theorem orb_ind {P : (B →₀ ℝ) → Prop} {j : B} (h0 : P (ω j)) (hs : ∀ i v, P v → P (ϱ (cs.simple i) v)) (g : W) : P (ϱ g (ω j)) := by
  induction g using cs.simple_induction_left with
  | one => rw [F16.Glue.geometricRepresentation_one_apply]; exact h0
  | mul_simple_left g i ih => rw [F16.Glue.geometricRepresentation_mul_apply]; exact hs i _ ih

theorem orb_all {P : (B →₀ ℝ) → Prop} (hs : ∀ i v, P v → P (ϱ (cs.simple i) v)) (g : W) {v : B →₀ ℝ} (hv : P v) : P (ϱ g v) := by
  induction g using cs.simple_induction_left with
  | one => rw [F16.Glue.geometricRepresentation_one_apply]; exact hv
  | mul_simple_left g i ih => rw [F16.Glue.geometricRepresentation_mul_apply]; exact hs i _ ih

include hω in
theorem orb_of {P : (B →₀ ℝ) → Prop} {j : B} (hs : ∀ i v, P v → P (ϱ (cs.simple i) v)) (hd : ∀ v, P v → (∀ k, 0 ≤ ⟪simpleRoot k, v⟫) → v = ω j) {v : B →₀ ℝ} (hv : P v) : ∃ g : W, v = ϱ g (ω j) := by
  obtain ⟨g, -, h⟩ := dom (cs := cs) hω Set.univ v
  have := hd _ (orb_all hs g hv) fun k => h k trivial
  exact ⟨g⁻¹, by rw [← this, F16.Glue.geometricRepresentation_inv_apply_apply]⟩

include hω in
/-- the normal form of a pair of vectors -/
theorem norm_pair {P : (B →₀ ℝ) → Prop} {i j : B} (h0 : P (ω j)) (hs : ∀ i v, P v → P (ϱ (cs.simple i) v)) (g g' : W) :
    ∃ (g₁ : W) (z : B →₀ ℝ), ϱ g (ω i) = ϱ g₁ (ω i) ∧ ϱ g' (ω j) = ϱ g₁ z ∧ P z ∧ ∀ k, k ≠ i → 0 ≤ ⟪simpleRoot k, z⟫ := by
  obtain ⟨u, h1, h2⟩ := dom (cs := cs) hω {k | k ≠ i} (ϱ (g⁻¹ * g') (ω j))
  have h3 := h1 i (fun h => h rfl)
  refine ⟨g * u⁻¹, ϱ u (ϱ (g⁻¹ * g') (ω j)), ?_, ?_, orb_all hs u (orb_ind h0 hs _), fun k hk => h2 k hk⟩
  · conv_rhs => rw [← h3, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
  · rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]

include hω hM in
/-- Lemma 1 in the given order -/
theorem T_dir {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} {y y' : B →₀ ℝ} {n : ℤ} {d : ℕ} {h1 h2 C a a' : ℝ} (p q : ℕ) (hd : p + q = d) (hd' : d ≤ χ.order + 2) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (t1 : L (zL χ n y) = h1) (t2 : L (zL χ (n + d) y') = h2) (b1 : ∀ n, L (zL χ n y) ≤ h1) (b2 : ∀ n, L (zL χ n y') ≤ h2) (hC : ∀ n, L (zL χ n (a • y + a' • y')) ≤ C) :
    a * (FANTIGHT.vs (ang χ) p * h1) + a' * (FANTIGHT.vs (ang χ) q * h2) ≤ C := by
  have c1 := mul_le_mul_of_nonneg_left (FANTIGHT.clock_left hω hM L t1 (b1 _) (p := p) (by omega)) ha
  have c2 := mul_le_mul_of_nonneg_left (FANTIGHT.clock_right hω hM L t2 (b2 _) (p := q) (by omega)) ha'
  have e : n + (d : ℤ) - q = n + p := by rw [← hd]; push_cast; ring
  rw [e] at c2
  have := hC (n + p)
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
  linarith

include hω hM in
/-- Lemma 1 in the other order -/
theorem T_rev {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} {y y' : B →₀ ℝ} {n : ℤ} {d : ℕ} {h1 h2 C a a' : ℝ} (p q : ℕ) (hd : d + p + q = χ.order + 2) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (t1 : L (zL χ n y) = h1) (t2 : L (zL χ (n + d) y') = h2) (b1 : ∀ n, L (zL χ n y) ≤ h1) (b2 : ∀ n, L (zL χ n y') ≤ h2) (hC : ∀ n, L (zL χ n (a • y - a' • y')) ≤ C) :
    a * (FANTIGHT.vs (ang χ) p * h1) + a' * (FANTIGHT.vs (ang χ) q * h2) ≤ C := by
  have c1 := mul_le_mul_of_nonneg_left (FANTIGHT.clock_right hω hM L t1 (b1 _) (p := p) (by omega)) ha
  have c2 := mul_le_mul_of_nonneg_left (FANTIGHT.clock_left hω hM L t2 (b2 _) (p := q) (by omega)) ha'
  have e : n + (d : ℤ) + q = n - p + (χ.order + 2) := by
    have : (d : ℤ) + p + q = χ.order + 2 := by exact_mod_cast hd
    linarith
  rw [e, zL_add_L] at c2
  simp only [map_neg] at c2
  have := hC (n - p)
  rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
  linarith

section Dk
variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- two places at the distance `r` with compatible labels, at the angle `r` -/
theorem comp_pl {p r : ℕ} {i j : B} (hp : bit χ i = p % 2) (hj : bit χ j = (p + r) % 2) (hr : p + r ≤ χ.order + 1) (h0 : ⟪rt cs χ (p, i), lv cs χ ω (p + r, j)⟫ = 0) (n : ℤ) (g : W) :
    Common cs χ ω k (zL χ n (ϱ g (lv cs χ ω (p, i)))) (zL χ (n + r) (ϱ g (lv cs χ ω (p + r, j)))) := by
  have h := FANTIGHT.common_move hω hM hk (FANTIGHT.same_copy hω hM hk hp hj (by omega) hr h0) (n - (p + 1)) g
  rw [show ((p + 1 : ℕ) : ℤ) + (n - (p + 1)) = n by push_cast; ring, show ((p + r + 1 : ℕ) : ℤ) + (n - (p + 1)) = n + r by push_cast; ring] at h
  exact h

include hω in
theorem fr1 {q : ℕ} {j : B} (h : bit χ j = (q + 1) % 2) : lv cs χ ω (q + 1, j) = ϱ (xw cs χ q) (ω j) := by
  rw [FANTIGHT.lv_next hω (q := q) (by omega)]; rfl
end Dk

end PartT
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartH
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The three diagrams in rank at least 3 and the heights -/

structure IsA3 (M : CoxeterMatrix B) (a b c : B) : Prop where
  all : ∀ x, x = a ∨ x = b ∨ x = c
  ne : a ≠ c
  ab : Gm M a b = 1
  bc : Gm M b c = 1
  ac : Gm M a c = 0

structure IsA4 (M : CoxeterMatrix B) (a b c d : B) : Prop where
  all : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d
  nac : a ≠ c
  nad : a ≠ d
  nbd : b ≠ d
  ab : Gm M a b = 1
  bc : Gm M b c = 1
  cd : Gm M c d = 1
  ac : Gm M a c = 0
  ad : Gm M a d = 0
  bd : Gm M b d = 0

structure IsB3 (M : CoxeterMatrix B) (a b c : B) : Prop where
  all : ∀ x, x = a ∨ x = b ∨ x = c
  ne : a ≠ c
  ab : Gm M a b = 1
  bc : Gm M b c = √2
  ac : Gm M a c = 0

theorem Gm_ne {i j : B} (h : Gm M i j ≠ 0) : i ≠ j := fun e => h (by rw [e, FANTHM3.Gm_ii])

variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H)

include hω hM hN hH in
theorem small (hc : 3 ≤ Fintype.card B) : Fintype.card B * χ.order ≤ 20 := by
  by_contra h
  have hr := FANRAD.refl_count cs χ hM
  obtain ⟨-, h3, h4, -⟩ := (unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN
  have ρ := FANRAD.rho_gt_two hω hM hc (by omega) hN h3 h4
  have ρ' := rho_le h3 hH.1 zero_le_two fun i => (hH.2.2 i).le
  rw [ENNReal.ofReal_ofNat] at ρ'
  exact absurd ρ (not_lt.2 ρ')

variable {v : B → ℝ} {e : ℕ → B} {m : ℕ}

theorem four_nodes (cs : CoxeterSystem M W) (χ : Bicolouring cs) (A : Arm M e m) (h : 3 ≤ m) : e 1 ≠ e 3 ∧ e 1 ≠ e 4 ∧ e 2 ≠ e 4 ∧ 4 ≤ Fintype.card B := by
  classical
  have b2 := A.bits χ 2 (by omega) (by omega)
  have b3 := A.bits χ 3 (by omega) (by omega)
  have b4 := A.bits χ 4 (by omega) (by omega)
  have b1 := bit_le χ (e 1)
  have n13 : e 1 ≠ e 3 := fun h' => (FANDELTA3.arm_one cs A (k := 2) (by omega) (by omega)).2 ⟨le_rfl, h'.symm⟩
  have n24 : e 2 ≠ e 4 := fun h' => (FANDELTA3.arm_one cs A (k := 3) (by omega) (by omega)).2 ⟨by omega, h'.symm⟩
  have nb : ∀ {x y : B}, bit χ x ≠ bit χ y → x ≠ y := fun h e => h (by rw [e])
  have n12 : e 1 ≠ e 2 := nb (by omega)
  have n14 : e 1 ≠ e 4 := nb (by omega)
  have n23 : e 2 ≠ e 3 := nb (by omega)
  have n34 : e 3 ≠ e 4 := nb (by omega)
  refine ⟨n13, n14, n24, ?_⟩
  have := Finset.card_le_univ ({e 1, e 2, e 3, e 4} : Finset B)
  rwa [Finset.card_insert_of_notMem (by simp [n12, n13, n14]), Finset.card_insert_of_notMem (by simp [n23, n24]), Finset.card_pair n34] at this

include hω hM hN hH in
/-- **the diagrams**: if heights exist in rank at least 3, the diagram is a path of 3 or 4 nodes with simple edges, or `a - b = c` with a double edge -/
theorem shape (hc : 3 ≤ Fintype.card B) (G : Dg M v (2 * Real.cos (Real.pi / χ.order))) :
    (∃ e, Full M e 2 ∧ IsA3 M (e 1) (e 2) (e 3) ∧ χ.order = 4) ∨ (∃ e, Full M e 3 ∧ IsA4 M (e 1) (e 2) (e 3) (e 4) ∧ χ.order = 5) ∨
      (∃ e q, Arm M e 1 ∧ e 1 ≠ q ∧ Gm M (e 2) q ^ 2 = 2 ∧ (∀ l, l ≠ e 1 → l ≠ q → Gm M (e 2) l = 0) ∧ (∀ l, l ≠ e 2 → Gm M q l = 0) ∧ IsB3 M (e 1) (e 2) q ∧ χ.order = 6) := by
  classical
  have h2 := ord_two cs χ hω hM
  have hs := small hω hM hN hH hc
  have h0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  by_cases hb : ∃ w, Big M w
  · right; right
    obtain ⟨w, hw⟩ := hb
    obtain ⟨u, hu⟩ := G.big_nbr hw
    obtain ⟨e, m, A, hm, rfl, rfl, len⟩ := FANDELTA3.end_arm h2 G hw hu
    have hq : ∃ q, q ≠ e m ∧ Gm M (e (m + 1)) q ^ 2 = 2 ∧ ∀ l, l ≠ e (m + 1) → Gm M q l = 0 := by
      by_contra hq
      have := FANDELTA3.count h2 G A hm hw hu len hq
      omega
    obtain ⟨q, q1, q2, q3⟩ := hq
    have others : ∀ l, l ≠ e m → l ≠ q → Gm M (e (m + 1)) l = 0 := fun l l1 l2 => by
      by_contra h3
      have h4 := G.one_le h3
      have h5 := FANRAD.D3 (M := M) (e (m + 1)) l1 l2 q1.symm
      have h6 := G.D_lt (e (m + 1))
      rw [hu, q2] at h5
      nlinarith
    have hord := FANDELTA3.order_B h2 G A hm cs q1.symm q2 others q3
    have hm1 : m = 1 := by
      have := Nat.mul_le_mul_right χ.order hc
      omega
    subst hm1
    refine ⟨e, q, A, q1.symm, q2, others, q3, ⟨fun x => ?_, q1.symm, by rw [G.symm]; exact hu, by rw [← q2, Real.sqrt_sq (G.nn _ _)], ?_⟩, by omega⟩
    · have := G.conn {x | x = e 1 ∨ x = e 2 ∨ x = q} ⟨e 1, Or.inl rfl⟩ (by
        rintro i (rfl | rfl | rfl) j hj
        · right; left
          have r := A 1 le_rfl le_rfl j
          by_contra hne
          rw [if_neg hne, if_neg (fun h => absurd h.1 (by norm_num))] at r
          exact hj (by rw [r]; norm_num)
        · by_contra hne
          simp only [Set.mem_setOf_eq, not_or] at hne
          exact hj (others j hne.1 hne.2.2)
        · right; left; by_contra hne; exact hj (q3 j hne)) x
      exact this
    · have r := q3 (e 1) (fun h => by
        have h5 := FANRAD.adj_of_Gm (show Gm M (e (1 + 1)) (e 1) ≠ 0 by rw [hu]; exact one_ne_zero)
        exact h5.1 h.symm)
      rw [G.symm]; exact r
  · push Not at hb
    have hsimp : ∀ i, FANRAD.Simp M i := fun i => by
      by_contra hs
      obtain ⟨p, -, -, h⟩ := G.leaf (hb i) hs
      exact hb p h
    obtain ⟨i⟩ := hM.1
    obtain ⟨e, m, hm, A, -, -⟩ := G.arm (hb i) (hsimp i)
    obtain ⟨e, m', h3, A', -, h4⟩ := Arm.up G h2 rfl χ.order e m hm A (by omega)
    have P := h4.resolve_left (hb _)
    have o := P.order G h2 (by field_simp) (by omega)
    have cov := P.all G (by omega)
    have b1 := bit_le χ (e 1)
    rcases (by omega : m' = 1 ∨ m' = 2 ∨ 3 ≤ m') with rfl | rfl | h5
    · exfalso
      have : (Finset.univ : Finset B) ⊆ {e 1, e 2} := fun x _ => by
        obtain ⟨k, k1, k2, rfl⟩ := cov x
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := Finset.card_le_two (a := e 1) (b := e 2)
      omega
    · left
      have r1 := P.1 1 (by omega) (by omega)
      have r2 := P.1 2 (by omega) (by omega)
      have n13 : e 1 ≠ e 3 := fun h' => (FANDELTA3.arm_one cs P.1 (k := 2) (by omega) (by omega)).2 ⟨le_rfl, h'.symm⟩
      refine ⟨e, P, ⟨fun x => ?_, n13, (FANDELTA3.arm_one cs P.1 (k := 1) (by omega) (by omega)).1, (FANDELTA3.arm_one cs P.1 (k := 2) (by omega) (by omega)).1, ?_⟩, by omega⟩
      · obtain ⟨k, k1, k2, rfl⟩ := cov x
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> simp
      · have b2 := P.1.bits χ 2 (by omega) (by omega)
        have b3 := P.1.bits χ 3 (by omega) (by omega)
        by_contra h
        have := bit_adj χ (FANRAD.adj_of_Gm h).1 (FANRAD.adj_of_Gm h).2
        omega
    · obtain ⟨n13, n14, n24, c4⟩ := four_nodes cs χ P.1 h5
      have hm3 : m' = 3 := by
        have := Nat.mul_le_mul_right χ.order c4
        omega
      subst hm3
      right; left
      have same : ∀ {x y : B}, bit χ x = bit χ y → Gm M x y = 0 := fun {x y} hxy => by
        by_contra h
        have := bit_adj χ (FANRAD.adj_of_Gm h).1 (FANRAD.adj_of_Gm h).2
        have := bit_le χ x; have := bit_le χ y
        omega
      have b2 := P.1.bits χ 2 (by omega) (by omega)
      have b3 := P.1.bits χ 3 (by omega) (by omega)
      have b4 := P.1.bits χ 4 (by omega) (by omega)
      refine ⟨e, P, ⟨fun x => ?_, n13, n14, n24, (FANDELTA3.arm_one cs P.1 (k := 1) (by omega) (by omega)).1, (FANDELTA3.arm_one cs P.1 (k := 2) (by omega) (by omega)).1, (FANDELTA3.arm_one cs P.1 (k := 3) (by omega) (by omega)).1,
        same (by omega), ?_, same (by omega)⟩, by omega⟩
      · obtain ⟨k, k1, k2, rfl⟩ := cov x
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> simp
      · have r := P.1 1 (by omega) (by omega) (e 4)
        rw [if_neg n24.symm, if_neg (fun h => absurd h.1 (by norm_num))] at r
        rw [r]; norm_num

end PartH
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartP
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Pairs of rays, every `W` -/

theorem ref2 (hω : IsFundamentalWeights M ω) (i : B) : ϱ (cs.simple i) (ω i) = ω i - (2 : ℝ) • simpleRoot i := by
  rw [F16.Glue.geometricRepresentation_simple_apply, FANTHM3.pr_wt hω, if_pos rfl, mul_one]

theorem ss (i : B) (v : B →₀ ℝ) : ϱ (cs.simple i) (ϱ (cs.simple i) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]

include hω in
theorem lvt {q : ℕ} {j : B} (h : bit χ j = q % 2) : lv cs χ ω (q + 2, j) = ϱ (xw cs χ q) (ϱ (cs.simple j) (ω j)) := by
  have h1 := two_rt (cs := cs) (χ := χ) hω h
  rw [ref2 hω, map_sub, map_smul]
  have h2 : ϱ (xw cs χ q) (simpleRoot j) = rt cs χ (q, j) := rfl
  have h3 : ϱ (xw cs χ q) (ω j) = lv cs χ ω (q, j) := rfl
  rw [h2, h3, h1]; abel

include hω in
theorem cl_wt {q : ℕ} {i : B} (h : bit χ i = q % 2) : ϱ (cl cs χ q) (ω i) = ϱ (cs.simple i) (ω i) := by
  have h1 := lvt (cs := cs) hω h
  rw [show q + 2 = q + 1 + 1 by ring, FANRAD.lv_skip hω (by omega)] at h1
  have h2 : lv cs χ ω (q + 1, i) = ϱ (xw cs χ q) (ϱ (cl cs χ q) (ω i)) := VIII93U.xw_succ (cs := cs) (χ := χ) q _
  rw [h2] at h1
  have h3 := congrArg (ϱ (xw cs χ q)⁻¹) h1
  rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h3

include hω in
/-- the vectors of two places at the distance `3` -/
theorem lv3 {i j : B} (h : bit χ i ≠ bit χ j) : ∃ u : W, lv cs χ ω (bit χ i, i) = ϱ u (ω i) ∧ lv cs χ ω (bit χ i + 3, j) = ϱ u (ϱ (cs.simple i) (ϱ (cs.simple j) (ω j))) := by
  have b1 := bit_le χ i; have b2 := bit_le χ j
  have hi : bit χ i = bit χ i % 2 := by omega
  refine ⟨xw cs χ (bit χ i) * (cl cs χ (bit χ i) * cs.simple i), ?_, ?_⟩
  · rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ← cl_wt hω hi, cl_cl]; rfl
  · rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ss, show bit χ i + 3 = bit χ i + 1 + 2 by ring, lvt hω (q := bit χ i + 1) (by omega)]
    exact VIII93U.xw_succ (cs := cs) (χ := χ) _ _

section PK
variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

theorem gu (g u : W) (v : B →₀ ℝ) : ϱ (g * u⁻¹) (ϱ u v) = ϱ g v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]

include hω hM hk in
/-- one colour, the angle `3`: `ω_i` and `s_j ω_j` -/
theorem C3 {i j : B} (h : bit χ i = bit χ j) (h2 : 2 ≤ χ.order) (n : ℤ) (g : W) :
    Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ (n + (3 : ℕ)) (ϱ g (ϱ (cs.simple j) (ω j)))) := by
  have b1 := bit_le χ i
  have h1 := FANTHM2.linked hω hM hk (q := bit χ i) (r := 2) (i := i) (j := j) (by omega) (by omega) h2 n (g * (xw cs χ (bit χ i))⁻¹)
  rw [lvt hω (by omega), gu, show lv cs χ ω (bit χ i, i) = ϱ (xw cs χ (bit χ i)) (ω i) from rfl, gu] at h1
  exact h1

include hω hM hk in
/-- two colours, the angle `4`: `ω_i` and `s_i s_j ω_j` -/
theorem L4 {i j : B} (h : bit χ i ≠ bit χ j) (h2 : 3 ≤ χ.order) (n : ℤ) (g : W) :
    Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ (n + (4 : ℕ)) (ϱ g (ϱ (cs.simple i) (ϱ (cs.simple j) (ω j))))) := by
  have b1 := bit_le χ i; have b2 := bit_le χ j
  obtain ⟨u, e1, e2⟩ := lv3 (cs := cs) (χ := χ) hω h
  have h1 := FANTHM2.linked hω hM hk (q := bit χ i) (r := 3) (i := i) (j := j) (by omega) (by omega) h2 n (g * u⁻¹)
  rw [e1, e2, gu, gu] at h1
  exact h1

variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H)

include hω hM hk hN hH in
/-- two colours, the angle `3`: `ω_i` and `s_i s_j ω_j` are in a common cone or are not both tight -/
theorem P3 {i j : B} (h : bit χ i ≠ bit χ j) (h4 : 4 ≤ χ.order) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g : W) (t1 : L (zL χ n (ϱ g (ω i))) = H i)
    (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g (ϱ (cs.simple i) (ϱ (cs.simple j) (ω j))))) = H j) :
    Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ (n + (3 : ℕ)) (ϱ g (ϱ (cs.simple i) (ϱ (cs.simple j) (ω j))))) := by
  have b1 := bit_le χ i; have b2 := bit_le χ j
  obtain ⟨u, e1, e2⟩ := lv3 (cs := cs) (χ := χ) hω h
  by_cases h0 : ⟪rt cs χ (bit χ i, i), lv cs χ ω (bit χ i + 3, j)⟫ = 0
  · have h1 := comp_pl hω hM hk (p := bit χ i) (r := 3) (i := i) (j := j) (by omega) (by omega) (by omega) h0 n (g * u⁻¹)
    rw [e1, e2, gu, gu] at h1
    exact h1
  · exfalso
    have hx : O1Pair cs χ ω (bit χ i, i) (bit χ i + 3, j) 3 := ⟨by dsimp only; omega, by dsimp only; omega, rfl, le_rfl, by omega, h0⟩
    have hex := (FANDELTA3.unitProof_FANDELTA3 B W M cs hM χ ω hω N hN).1 _ _ hx
    have r1 : ∀ m : ℤ, zwL cs χ (n - bit χ i) (g * u⁻¹) (zL χ m (lv cs χ ω (bit χ i, i))) = zL χ (n - bit χ i + m) (ϱ g (ω i)) := fun m => by rw [Rm_zL, e1, gu]
    have r2 : ∀ m : ℤ, zwL cs χ (n - bit χ i) (g * u⁻¹) (zL χ m (lv cs χ ω (bit χ i + 3, j))) = zL χ (n - bit χ i + m) (ϱ g (ϱ (cs.simple i) (ϱ (cs.simple j) (ω j)))) := fun m => by rw [Rm_zL, e2, gu]
    refine hex H hH (L ∘ₗ zwL cs χ (n - bit χ i) (g * u⁻¹)) (FANTIGHT.HBound.move hL _ _) i j ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ⟨?_, ?_⟩
    · rw [LinearMap.comp_apply]; unfold ray; rw [r1, ← t1]; congr 2; dsimp only; congr 1; ring
    · rw [LinearMap.comp_apply]; unfold ray; rw [r2, ← t2]; congr 2; dsimp only; congr 1; push_cast; ring

/-- the pair sentence at the angle `d` -/
def PairAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) (d : ℕ) : Prop :=
  ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L → ∀ (i j : B) (g g' : W) (n : ℤ),
    L (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i → L (zL χ (n + d) (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))) = H j →
      Common cs χ ω k (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) (zL χ (n + d) (F16.CoxeterSystem.geometricRepresentation cs g' (ω j)))

include hω hM hN hH in
theorem neg_orb (i : B) : ∃ (i' : B) (w : W), -ω i = ϱ w (ω i') ∧ H i' = H i := by
  obtain ⟨v, st, hv, he, hs2, F⟩ := FANDELTA3.data hω hM hN
  obtain ⟨q, hq⟩ : ∃ q, bit χ (st i) = (q + χ.order) % 2 := ⟨bit χ (st i) + χ.order, by have := bit_le χ (st i); omega⟩
  have h1 := hs2 (st i) q hq
  rw [F.stst] at h1
  refine ⟨st i, (xw cs χ q)⁻¹ * xw cs χ (q + χ.order), ?_, FANDELTA3.H_star hs2 ⟨hH.1, hH.2.1⟩ i⟩
  have h2 : ϱ (xw cs χ (q + χ.order)) (ω (st i)) = -ϱ (xw cs χ q) (ω i) := h1
  rw [F16.Glue.geometricRepresentation_mul_apply, h2, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply]

include hω hM hN hH in
/-- **the other order of a pair** -/
theorem PairAt.rev {d d' : ℕ} (hd : d + d' = χ.order + 2) (h : PairAt cs χ ω k H d) : PairAt cs χ ω k H d' := by
  intro L hL i j g g' n t1 t2
  obtain ⟨i', w, e, eH⟩ := neg_orb hω hM hN hH i
  have r : zL χ (n + d' + d) (ϱ (g * w) (ω i')) = zL χ n (ϱ g (ω i)) := by
    have h1 : (d : ℤ) + d' = χ.order + 2 := by exact_mod_cast hd
    have h2 : n + (d' : ℤ) + d = n + (χ.order + 2) := by linarith
    have h3 : ϱ g (-ω i) = -ϱ g (ω i) := map_neg _ _
    rw [F16.Glue.geometricRepresentation_mul_apply, ← e, h2, h3, zL_add_L, neg_neg]
  have := h L hL j i' g' (g * w) (n + d') t2 (by rw [r, t1, eH])
  rw [r] at this
  exact this.symm

include hω hM hH in
theorem no_same {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) {i : B} {g : W} {n : ℤ} {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ χ.order)
    (t1 : L (zL χ n (ϱ g (ω i))) = H i) (t2 : L (zL χ (n + d) (ϱ g (ω i))) = H i) : False :=
  FANTIGHT.plane hω hM hH.1 hL hd (by omega) n t1 t2

include hω hM hH in
theorem no_neg {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) {i : B} {g : W} {n : ℤ} {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ χ.order)
    (t1 : L (zL χ n (ϱ g (ω i))) = H i) (t2 : L (zL χ (n + d) (ϱ g (-ω i))) = H i) : False := by
  obtain ⟨d', hd2⟩ : ∃ d', d + d' = χ.order + 2 := ⟨χ.order + 2 - d, by omega⟩
  have e : (d : ℤ) + d' = χ.order + 2 := by exact_mod_cast hd2
  have r : zL χ (n + d) (ϱ g (-ω i)) = zL χ (n + d - (χ.order + 2)) (ϱ g (ω i)) := by
    have := zL_add_L (χ := χ) (n + d - (χ.order + 2)) (-ϱ g (ω i))
    have h3 : ϱ g (-ω i) = -ϱ g (ω i) := map_neg _ _
    rw [sub_add_cancel, neg_neg] at this
    rw [h3, this]
  rw [r] at t2
  refine FANTIGHT.plane hω hM hH.1 hL (d := d') (by omega) (by omega) (n + d - (χ.order + 2)) t2 ?_
  rw [show n + (d : ℤ) - (χ.order + 2) + d' = n by linarith]; exact t1
end PK

theorem mid_of {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {H : B → ℝ} (h : ∀ d, 3 ≤ d → d + 1 ≤ χ.order → PairAt cs χ ω k H d) : Mid cs χ ω k H :=
  fun L hL i j g g' n d h3 hd t1 t2 => h d h3 hd L hL i j g g' n t1 t2

theorem gam_eq (i j : B) : FANPERRON.Gam M i j = Gm M i j := FANRAD.Gm_form i j

/-- the numbers `V_p` -/
theorem vs0 (θ : ℝ) (h : Real.sin θ ≠ 0) : FANTIGHT.vs θ 0 = 1 := by unfold FANTIGHT.vs; simp [h]
theorem vs1 (θ : ℝ) (h : Real.sin θ ≠ 0) : FANTIGHT.vs θ 1 = 2 * Real.cos θ - 1 := by
  unfold FANTIGHT.vs; rw [show (((1 : ℕ) : ℝ) + 1) * θ = 2 * θ by push_cast; ring, Real.sin_two_mul, Nat.cast_one, one_mul]; field_simp
theorem vs2 (θ : ℝ) (h : Real.sin θ ≠ 0) : FANTIGHT.vs θ 2 = 4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1 := by
  unfold FANTIGHT.vs; rw [show (((2 : ℕ) : ℝ) + 1) * θ = 3 * θ by push_cast; ring, Real.sin_three_mul, Nat.cast_ofNat, Real.sin_two_mul, div_eq_iff h]
  have := Real.sin_sq θ
  linear_combination (-4 * Real.sin θ) * this
theorem vs3 (θ : ℝ) (h : Real.sin θ ≠ 0) : FANTIGHT.vs θ 3 = 8 * Real.cos θ ^ 3 - 4 * Real.cos θ ^ 2 - 4 * Real.cos θ + 1 := by
  unfold FANTIGHT.vs; rw [show (((3 : ℕ) : ℝ) + 1) * θ = 2 * (2 * θ) by push_cast; ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, Nat.cast_ofNat, Real.sin_three_mul, div_eq_iff h]
  have := Real.sin_sq θ
  linear_combination (4 * Real.sin θ) * this

end PartP
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartM
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Orbits in integer coordinates -/

include hω in
/-- the normal form of a pair, in a coordinate model of the orbit of `ω_j` -/
theorem mdl_norm {X : Type} {f : X → (B →₀ ℝ)} {O : Finset X} {j : B} {x0 : X} (hx0 : x0 ∈ O) (h0 : ω j = f x0) (hr : ∀ i, ∃ r : X → X, (∀ x, ϱ (cs.simple i) (f x) = f (r x)) ∧ ∀ x ∈ O, r x ∈ O) (i : B) (g g' : W) :
    ∃ (g₁ : W) (x : X), ϱ g (ω i) = ϱ g₁ (ω i) ∧ ϱ g' (ω j) = ϱ g₁ (f x) ∧ x ∈ O ∧ ∀ k, k ≠ i → 0 ≤ ⟪simpleRoot k, f x⟫ := by
  obtain ⟨g₁, z, e1, e2, ⟨x, hx, rfl⟩, h⟩ := norm_pair (cs := cs) hω (P := fun v => ∃ x ∈ O, v = f x) (i := i) (j := j) ⟨x0, hx0, h0⟩ (fun i v => by
    rintro ⟨x, hx, rfl⟩
    obtain ⟨r, h1, h2⟩ := hr i
    exact ⟨r x, h2 x hx, h1 x⟩) g g'
  exact ⟨g₁, x, e1, e2, hx, h⟩

include hω in
/-- each vector of the model is in the orbit -/
theorem mdl_orb {X : Type} {f : X → (B →₀ ℝ)} {O : Finset X} {j : B} {x0 : X} (h0 : ω j = f x0) (hr : ∀ i, ∃ r : X → X, (∀ x, ϱ (cs.simple i) (f x) = f (r x)) ∧ ∀ x ∈ O, r x ∈ O)
    (hd : ∀ x ∈ O, (∀ k, 0 ≤ ⟪simpleRoot k, f x⟫) → x = x0) {x : X} (hx : x ∈ O) : ∃ g : W, f x = ϱ g (ω j) :=
  orb_of (cs := cs) hω (P := fun v => ∃ x ∈ O, v = f x) (fun i v => by
    rintro ⟨x, hx, rfl⟩
    obtain ⟨r, h1, h2⟩ := hr i
    exact ⟨r x, h2 x hx, h1 x⟩) (by rintro v ⟨x, hx, rfl⟩ h; rw [hd x hx h, h0]) ⟨x, hx, rfl⟩

section MK
variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- one colour, two nodes, the angle `3` -/
theorem C3' {i j : B} (h : bit χ i = bit χ j) (hij : i ≠ j) (h2 : 2 ≤ χ.order) (n : ℤ) (g : W) :
    Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ (n + (3 : ℕ)) (ϱ g (ω j))) := by
  have h1 := C3 hω hM hk h h2 n (g * cs.simple j)
  rwa [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ss, ref_ne hω hij] at h1

variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H)

include hω hM hk hN hH in
/-- two colours, no edge, the angle `3` -/
theorem P3' {i j : B} (h : bit χ i ≠ bit χ j) (hg : Gm M j i = 0) (h4 : 4 ≤ χ.order) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g : W) (t1 : L (zL χ n (ϱ g (ω i))) = H i)
    (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g (ω j))) = H j) :
    Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ (n + (3 : ℕ)) (ϱ g (ω j))) := by
  have hij : i ≠ j := fun e => h (by rw [e])
  have e : ϱ (cs.simple i) (ϱ (cs.simple j) (ω j)) = ϱ (cs.simple j) (ω j) := by
    rw [F16.Glue.geometricRepresentation_simple_apply, pr_ref, if_neg hij, pr_wt hω, if_neg hij, FANRAD.Gm_symm, hg]; simp
  have e1 : ϱ (g * cs.simple j) (ω i) = ϱ g (ω i) := by rw [F16.Glue.geometricRepresentation_mul_apply, ref_ne hω hij]
  have e2 : ϱ (g * cs.simple j) (ϱ (cs.simple i) (ϱ (cs.simple j) (ω j))) = ϱ g (ω j) := by rw [F16.Glue.geometricRepresentation_mul_apply, e, ss]
  have h1 := P3 hω hM hk hN hH h h4 hL n (g * cs.simple j) (by rw [e1]; exact t1) (by rw [e2]; exact t2)
  rwa [e1, e2] at h1

include hω hM hk hN hH in
/-- the pair `ω_i`, `ω_j` at the angle `3` for `L = 6`, in the other order -/
theorem P3r {i j l : B} {u : W} (h : bit χ j ≠ bit χ l) (h4 : χ.order = 4) (hu : ϱ u (ω j) = ω j) (hu' : ϱ u (ϱ (cs.simple j) (ϱ (cs.simple l) (ω l))) = -ω i) (hl : H l = H i)
    {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g : W) (t1 : L (zL χ n (ϱ g (ω i))) = H i) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g (ω j))) = H j) :
    Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ (n + (3 : ℕ)) (ϱ g (ω j))) := by
  have e1 : ϱ (g * u) (ω j) = ϱ g (ω j) := by rw [F16.Glue.geometricRepresentation_mul_apply, hu]
  have e2 : zL χ (n + (3 : ℕ) + (3 : ℕ)) (ϱ (g * u) (ϱ (cs.simple j) (ϱ (cs.simple l) (ω l)))) = zL χ n (ϱ g (ω i)) := by
    have h3 : ϱ g (-ω i) = -ϱ g (ω i) := map_neg _ _
    rw [F16.Glue.geometricRepresentation_mul_apply, hu', h3, show n + ((3 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) = n + ((χ.order : ℤ) + 2) by rw [h4]; push_cast; ring, zL_add_L, neg_neg]
  have h1 := P3 hω hM hk hN hH h h4.ge hL (n + (3 : ℕ)) (g * u) (by rw [e1]; exact t2) (by rw [e2, hl]; exact t1)
  rw [e1, e2] at h1
  exact h1.symm
end MK

/-! ## The path with 4 nodes: the model -/
section A4
noncomputable def cb4 (ω : B → B →₀ ℝ) (a b c d : B) (x : ℤ × ℤ × ℤ × ℤ) : B →₀ ℝ := (x.1 : ℝ) • ω a + (x.2.1 : ℝ) • ω b + (x.2.2.1 : ℝ) • ω c + (x.2.2.2 : ℝ) • ω d

def O4a : Finset (ℤ × ℤ × ℤ × ℤ) := {(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1), (0, 0, 0, -1)}
def O4b : Finset (ℤ × ℤ × ℤ × ℤ) := {(0, 1, 0, 0), (1, -1, 1, 0), (1, 0, -1, 1), (1, 0, 0, -1), (-1, 0, 1, 0), (-1, 1, -1, 1), (-1, 1, 0, -1), (0, -1, 0, 1), (0, -1, 1, -1), (0, 0, -1, 0)}
def O4c : Finset (ℤ × ℤ × ℤ × ℤ) := {(0, -1, 0, 0), (-1, 1, -1, 0), (-1, 0, 1, -1), (-1, 0, 0, 1), (1, 0, -1, 0), (1, -1, 1, -1), (1, -1, 0, 1), (0, 1, 0, -1), (0, 1, -1, 1), (0, 0, 1, 0)}
def O4d : Finset (ℤ × ℤ × ℤ × ℤ) := {(-1, 0, 0, 0), (1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 1, -1), (0, 0, 0, 1)}

variable {a b c d : B}

theorem IsA4.nn (S : IsA4 M a b c d) : a ≠ b ∧ b ≠ c ∧ c ≠ d := ⟨Gm_ne (by rw [S.ab]; exact one_ne_zero), Gm_ne (by rw [S.bc]; exact one_ne_zero), Gm_ne (by rw [S.cd]; exact one_ne_zero)⟩

theorem IsA4.univ (S : IsA4 M a b c d) : (Finset.univ : Finset B) = {a, b, c, d} := by
  ext x; simpa using S.all x

theorem IsA4.sum (S : IsA4 M a b c d) (i : B) : ∑ j, Gm M i j • ω j = Gm M i a • ω a + (Gm M i b • ω b + (Gm M i c • ω c + Gm M i d • ω d)) := by
  obtain ⟨n1, n2, n3⟩ := S.nn
  rw [S.univ, Finset.sum_insert (by simp [n1, S.nac, S.nad]), Finset.sum_insert (by simp [n2, S.nbd]), Finset.sum_pair n3]

variable (S : IsA4 M a b c d)
include S

include hω in
theorem A4_ref (i : B) : (i = a → ∀ x, ϱ (cs.simple i) (cb4 ω a b c d x) = cb4 ω a b c d (-x.1, x.1 + x.2.1, x.2.2.1, x.2.2.2)) ∧
    (i = b → ∀ x, ϱ (cs.simple i) (cb4 ω a b c d x) = cb4 ω a b c d (x.1 + x.2.1, -x.2.1, x.2.1 + x.2.2.1, x.2.2.2)) ∧
    (i = c → ∀ x, ϱ (cs.simple i) (cb4 ω a b c d x) = cb4 ω a b c d (x.1, x.2.1 + x.2.2.1, -x.2.2.1, x.2.2.1 + x.2.2.2)) ∧
    (i = d → ∀ x, ϱ (cs.simple i) (cb4 ω a b c d x) = cb4 ω a b c d (x.1, x.2.1, x.2.2.1 + x.2.2.2, -x.2.2.2)) := by
  obtain ⟨n1, n2, n3⟩ := S.nn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl x <;> unfold cb4 <;> simp only [map_add, map_smul]
  · rw [ref_eq hω, S.sum, Gm_ii, S.ab, S.ac, S.ad, ref_ne hω n1.symm, ref_ne hω S.nac.symm, ref_ne hω S.nad.symm]; push_cast; module
  · rw [ref_eq hω, S.sum, Gm_ii, S.bc, S.bd, FANRAD.Gm_symm, S.ab, ref_ne hω n1, ref_ne hω n2.symm, ref_ne hω S.nbd.symm]; push_cast; module
  · rw [ref_eq hω, S.sum, Gm_ii, S.cd, FANRAD.Gm_symm _ a, S.ac, FANRAD.Gm_symm _ b, S.bc, ref_ne hω S.nac, ref_ne hω n2, ref_ne hω n3.symm]; push_cast; module
  · rw [ref_eq hω, S.sum, Gm_ii, FANRAD.Gm_symm _ a, S.ad, FANRAD.Gm_symm _ b, S.bd, FANRAD.Gm_symm _ c, S.cd, ref_ne hω S.nad, ref_ne hω S.nbd, ref_ne hω n3]; push_cast; module

include hω in
theorem A4_pr (x : ℤ × ℤ × ℤ × ℤ) : ⟪simpleRoot a, cb4 ω a b c d x⟫ = x.1 ∧ ⟪simpleRoot b, cb4 ω a b c d x⟫ = x.2.1 ∧ ⟪simpleRoot c, cb4 ω a b c d x⟫ = x.2.2.1 ∧ ⟪simpleRoot d, cb4 ω a b c d x⟫ = x.2.2.2 := by
  obtain ⟨n1, n2, n3⟩ := S.nn
  unfold cb4
  simp only [map_add, map_smul, smul_eq_mul, pr_wt hω]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [n1, n2, n3, n1.symm, n2.symm, n3.symm, S.nac, S.nad, S.nbd, S.nac.symm, S.nad.symm, S.nbd.symm]

include hω in
theorem A4_cl (i : B) : ∃ r : (ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ), (∀ x, ϱ (cs.simple i) (cb4 ω a b c d x) = cb4 ω a b c d (r x)) ∧ (∀ x ∈ O4a, r x ∈ O4a) ∧ (∀ x ∈ O4b, r x ∈ O4b) ∧ (∀ x ∈ O4c, r x ∈ O4c) ∧ ∀ x ∈ O4d, r x ∈ O4d := by
  obtain ⟨h1, h2, h3, h4⟩ := A4_ref (cs := cs) hω S i
  rcases S.all i with h | h | h | h
  · exact ⟨_, h1 h, by decide, by decide, by decide, by decide⟩
  · exact ⟨_, h2 h, by decide, by decide, by decide, by decide⟩
  · exact ⟨_, h3 h, by decide, by decide, by decide, by decide⟩
  · exact ⟨_, h4 h, by decide, by decide, by decide, by decide⟩

omit S in
theorem A4_w : ω a = cb4 ω a b c d (1, 0, 0, 0) ∧ ω b = cb4 ω a b c d (0, 1, 0, 0) ∧ ω c = cb4 ω a b c d (0, 0, 1, 0) ∧ ω d = cb4 ω a b c d (0, 0, 0, 1) := by
  unfold cb4; simp

include hω in
theorem A4_orb {x : ℤ × ℤ × ℤ × ℤ} : (x ∈ O4a → ∃ g : W, cb4 ω a b c d x = ϱ g (ω a)) ∧ (x ∈ O4b → ∃ g : W, cb4 ω a b c d x = ϱ g (ω b)) ∧ (x ∈ O4c → ∃ g : W, cb4 ω a b c d x = ϱ g (ω c)) ∧
    (x ∈ O4d → ∃ g : W, cb4 ω a b c d x = ϱ g (ω d)) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  have hd : ∀ x : ℤ × ℤ × ℤ × ℤ, (∀ k, 0 ≤ ⟪simpleRoot k, cb4 ω a b c d x⟫) → 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 := fun x h => by
    obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
    have q1 := h a; have q2 := h b; have q3 := h c; have q4 := h d
    rw [p1] at q1; rw [p2] at q2; rw [p3] at q3; rw [p4] at q4
    exact ⟨by exact_mod_cast q1, by exact_mod_cast q2, by exact_mod_cast q3, by exact_mod_cast q4⟩
  have cl := A4_cl (cs := cs) hω S
  refine ⟨fun hx => mdl_orb (cs := cs) hω w1 (fun i => ?_) (fun x h1 h2 => ?_) hx, fun hx => mdl_orb (cs := cs) hω w2 (fun i => ?_) (fun x h1 h2 => ?_) hx,
    fun hx => mdl_orb (cs := cs) hω w3 (fun i => ?_) (fun x h1 h2 => ?_) hx, fun hx => mdl_orb (cs := cs) hω w4 (fun i => ?_) (fun x h1 h2 => ?_) hx⟩
  · obtain ⟨r, h0, h1, h2, h3, h4⟩ := cl i; exact ⟨r, h0, h1⟩
  · exact (by decide : ∀ x ∈ O4a, (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2) → x = (1, 0, 0, 0)) x h1 (hd x h2)
  · obtain ⟨r, h0, h1, h2, h3, h4⟩ := cl i; exact ⟨r, h0, h2⟩
  · exact (by decide : ∀ x ∈ O4b, (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2) → x = (0, 1, 0, 0)) x h1 (hd x h2)
  · obtain ⟨r, h0, h1, h2, h3, h4⟩ := cl i; exact ⟨r, h0, h3⟩
  · exact (by decide : ∀ x ∈ O4c, (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2) → x = (0, 0, 1, 0)) x h1 (hd x h2)
  · obtain ⟨r, h0, h1, h2, h3, h4⟩ := cl i; exact ⟨r, h0, h4⟩
  · exact (by decide : ∀ x ∈ O4d, (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2) → x = (0, 0, 0, 1)) x h1 (hd x h2)
end A4

end PartM
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartN4
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω hM in
theorem T_dir1 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} {y y' : B →₀ ℝ} {n : ℤ} {d : ℕ} {h1 h2 C : ℝ} (p q : ℕ) (hd : p + q = d) (hd' : d ≤ χ.order + 2)
    (t1 : L (zL χ n y) = h1) (t2 : L (zL χ (n + d) y') = h2) (b1 : ∀ n, L (zL χ n y) ≤ h1) (b2 : ∀ n, L (zL χ n y') ≤ h2) (hC : ∀ n, L (zL χ n (y + y')) ≤ C) :
    FANTIGHT.vs (ang χ) p * h1 + FANTIGHT.vs (ang χ) q * h2 ≤ C := by
  have := T_dir hω hM p q hd hd' zero_le_one zero_le_one t1 t2 b1 b2 (C := C) (fun n => by rw [one_smul, one_smul]; exact hC n)
  rwa [one_mul, one_mul] at this

include hω hM in
theorem T_rev1 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} {y y' : B →₀ ℝ} {n : ℤ} {d : ℕ} {h1 h2 C : ℝ} (p q : ℕ) (hd : d + p + q = χ.order + 2)
    (t1 : L (zL χ n y) = h1) (t2 : L (zL χ (n + d) y') = h2) (b1 : ∀ n, L (zL χ n y) ≤ h1) (b2 : ∀ n, L (zL χ n y') ≤ h2) (hC : ∀ n, L (zL χ n (y - y')) ≤ C) :
    FANTIGHT.vs (ang χ) p * h1 + FANTIGHT.vs (ang χ) q * h2 ≤ C := by
  have := T_rev hω hM p q hd zero_le_one zero_le_one t1 t2 b1 b2 (C := C) (fun n => by rw [one_smul, one_smul]; exact hC n)
  rwa [one_mul, one_mul] at this

theorem bit_edge {i j : B} (h : Gm M i j ≠ 0) : bit χ i ≠ bit χ j := by
  have := bit_adj χ (FANRAD.adj_of_Gm h).1 (FANRAD.adj_of_Gm h).2
  omega

section A4p
variable {a b c d : B} (S : IsA4 M a b c d)

include S in
theorem A4_bits : bit χ a = 1 - bit χ b ∧ bit χ c = bit χ a ∧ bit χ d = bit χ b ∧ bit χ a ≤ 1 ∧ bit χ b ≤ 1 := by
  have h1 := bit_edge (χ := χ) (show Gm M a b ≠ 0 by rw [S.ab]; exact one_ne_zero)
  have h2 := bit_edge (χ := χ) (show Gm M b c ≠ 0 by rw [S.bc]; exact one_ne_zero)
  have h3 := bit_edge (χ := χ) (show Gm M c d ≠ 0 by rw [S.cd]; exact one_ne_zero)
  have := bit_le χ a; have := bit_le χ b; have := bit_le χ c; have := bit_le χ d
  omega

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H)
  (h5 : χ.order = 5) (hc : H c = H b) (hd : H d = H a) (hV : H a < FANTIGHT.vs (ang χ) 1 * H b ∧ 0 < FANTIGHT.vs (ang χ) 2 * H a ∧ 0 < FANTIGHT.vs (ang χ) 2 * H b ∧ FANTIGHT.vs (ang χ) 3 = 0)

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_aa {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨c1, c2, c3⟩ := A4_bits (χ := χ) S
  obtain ⟨n1, n2, n3⟩ := S.nn
  have R := fun x => A4_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O4a) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3, h4⟩ := A4_cl (cs := cs) hω S l; exact ⟨r, h0, h1⟩) a g g'
  have b2 : ∀ m, L (zL χ m (ϱ g₁ (cb4 ω a b c d x))) ≤ H a := fun m => by rw [← e2]; exact hL _ _ _
  have b1 : ∀ m, L (zL χ m (ϱ g₁ (ω a))) ≤ H a := fun m => hL _ _ _
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
  have qb : 0 ≤ x.2.1 := by have := hdom b n1.symm; rw [p2] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2.1 := by have := hdom c S.nac.symm; rw [p3] at this; exact_mod_cast this
  have qd : 0 ≤ x.2.2.2 := by have := hdom d S.nad.symm; rw [p4] at this; exact_mod_cast this
  have hl : x = (1, 0, 0, 0) ∨ x = (-1, 1, 0, 0) := (by decide : ∀ x ∈ O4a, 0 ≤ x.2.1 → 0 ≤ x.2.2.1 → 0 ≤ x.2.2.2 → x = (1, 0, 0, 0) ∨ x = (-1, 1, 0, 0)) x hx qb qc qd
  clear hx hdom p1 p2 p3 p4 qb qc qd
  rcases hl with rfl | rfl
  · rw [← w1] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · have e : cb4 ω a b c d (-1, 1, 0, 0) = ϱ (cs.simple a) (ω a) := by
      rw [w1, (R a).1 rfl]; norm_num
    rw [e]; exact C3 hω hM hk (by omega) (by omega) n g₁

include hω hM hH S h5 hc hd hV in
/-- two adjacent nodes, one element of `W`, the angle `3`: not both tight -/
theorem A4_rev_ab {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g₁ : W) (t1 : L (zL χ n (ϱ g₁ (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (ω b))) = H b) : False := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨w, hw⟩ := (A4_orb (cs := cs) hω S (x := (1, -1, 0, 0))).2.2.2 (by decide)
  have e : ϱ g₁ (ω a) - ϱ g₁ (ω b) = ϱ (g₁ * w) (ω d) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← hw, ← map_sub]; congr 1; unfold cb4; push_cast; module
  have T := T_rev1 hω hM 3 1 (by omega) t1 t2 (fun m => hL _ _ _) (fun m => hL _ _ _) (fun m => by rw [e]; exact hL m _ _)
  obtain ⟨v1, v2, v2', v3⟩ := hV
  try rw [v3, zero_mul] at T
  try rw [hc] at T
  try rw [hd] at T
  linarith

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_ab {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨c1, c2, c3⟩ := A4_bits (χ := χ) S
  obtain ⟨n1, n2, n3⟩ := S.nn
  have R := fun x => A4_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O4b) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3, h4⟩ := A4_cl (cs := cs) hω S l; exact ⟨r, h0, h2⟩) a g g'
  have b2 : ∀ m, L (zL χ m (ϱ g₁ (cb4 ω a b c d x))) ≤ H b := fun m => by rw [← e2]; exact hL _ _ _
  have b1 : ∀ m, L (zL χ m (ϱ g₁ (ω a))) ≤ H a := fun m => hL _ _ _
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
  have qb : 0 ≤ x.2.1 := by have := hdom b n1.symm; rw [p2] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2.1 := by have := hdom c S.nac.symm; rw [p3] at this; exact_mod_cast this
  have qd : 0 ≤ x.2.2.2 := by have := hdom d S.nad.symm; rw [p4] at this; exact_mod_cast this
  have hl : x = (0, 1, 0, 0) ∨ x = (-1, 0, 1, 0) := (by decide : ∀ x ∈ O4b, 0 ≤ x.2.1 → 0 ≤ x.2.2.1 → 0 ≤ x.2.2.2 → x = (0, 1, 0, 0) ∨ x = (-1, 0, 1, 0)) x hx qb qc qd
  clear hx hdom p1 p2 p3 p4 qb qc qd
  rcases hl with rfl | rfl
  · rw [← w2] at t2; exact absurd (A4_rev_ab hω hM S hH h5 hc hd hV hL n g₁ t1 t2) id
  · have e : cb4 ω a b c d (-1, 0, 1, 0) = ϱ (cs.simple a) (ϱ (cs.simple b) (ω b)) := by
      rw [w2, (R b).2.1 rfl, (R a).1 rfl]; norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_ac {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) = H c) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨c1, c2, c3⟩ := A4_bits (χ := χ) S
  obtain ⟨n1, n2, n3⟩ := S.nn
  have R := fun x => A4_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O4c) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3, h4⟩ := A4_cl (cs := cs) hω S l; exact ⟨r, h0, h3⟩) a g g'
  have b2 : ∀ m, L (zL χ m (ϱ g₁ (cb4 ω a b c d x))) ≤ H c := fun m => by rw [← e2]; exact hL _ _ _
  have b1 : ∀ m, L (zL χ m (ϱ g₁ (ω a))) ≤ H a := fun m => hL _ _ _
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
  have qb : 0 ≤ x.2.1 := by have := hdom b n1.symm; rw [p2] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2.1 := by have := hdom c S.nac.symm; rw [p3] at this; exact_mod_cast this
  have qd : 0 ≤ x.2.2.2 := by have := hdom d S.nad.symm; rw [p4] at this; exact_mod_cast this
  have hl : x = (0, 0, 1, 0) ∨ x = (-1, 0, 0, 1) := (by decide : ∀ x ∈ O4c, 0 ≤ x.2.1 → 0 ≤ x.2.2.1 → 0 ≤ x.2.2.2 → x = (0, 0, 1, 0) ∨ x = (-1, 0, 0, 1)) x hx qb qc qd
  clear hx hdom p1 p2 p3 p4 qb qc qd
  rcases hl with rfl | rfl
  · rw [← w3]; exact C3' hω hM hk (by omega) S.nac (by omega) n g₁
  · exfalso
    obtain ⟨w, hw⟩ := (A4_orb (cs := cs) hω S (x := (0, 0, 0, 1))).2.2.2 (by decide)
    have e : ϱ g₁ (ω a) + ϱ g₁ (cb4 ω a b c d (-1, 0, 0, 1)) = ϱ (g₁ * w) (ω d) := by
      rw [F16.Glue.geometricRepresentation_mul_apply, ← hw, ← map_add]; congr 1; unfold cb4; push_cast; module
    have T := T_dir1 hω hM 2 1 (by norm_num) (by omega) t1 t2 b1 b2 (fun m => by rw [e]; exact hL m _ _)
    obtain ⟨v1, v2, v2', v3⟩ := hV
    try rw [v3, zero_mul] at T
    try rw [hc] at T
    try rw [hd] at T
    linarith

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_ad {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω d))) = H d) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω d))) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨c1, c2, c3⟩ := A4_bits (χ := χ) S
  obtain ⟨n1, n2, n3⟩ := S.nn
  have R := fun x => A4_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O4d) (by decide) w4 (fun l => by obtain ⟨r, h0, h1, h2, h3, h4⟩ := A4_cl (cs := cs) hω S l; exact ⟨r, h0, h4⟩) a g g'
  have b2 : ∀ m, L (zL χ m (ϱ g₁ (cb4 ω a b c d x))) ≤ H d := fun m => by rw [← e2]; exact hL _ _ _
  have b1 : ∀ m, L (zL χ m (ϱ g₁ (ω a))) ≤ H a := fun m => hL _ _ _
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
  have qb : 0 ≤ x.2.1 := by have := hdom b n1.symm; rw [p2] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2.1 := by have := hdom c S.nac.symm; rw [p3] at this; exact_mod_cast this
  have qd : 0 ≤ x.2.2.2 := by have := hdom d S.nad.symm; rw [p4] at this; exact_mod_cast this
  have hl : x = (0, 0, 0, 1) ∨ x = (-1, 0, 0, 0) := (by decide : ∀ x ∈ O4d, 0 ≤ x.2.1 → 0 ≤ x.2.2.1 → 0 ≤ x.2.2.2 → x = (0, 0, 0, 1) ∨ x = (-1, 0, 0, 0)) x hx qb qc qd
  clear hx hdom p1 p2 p3 p4 qb qc qd
  rcases hl with rfl | rfl
  · rw [← w4] at t2 ⊢; exact P3' hω hM hk hN hH (by omega) (by rw [FANRAD.Gm_symm]; exact S.ad) (by omega) hL n g₁ t1 t2
  · rw [show cb4 ω a b c d (-1, 0, 0, 0) = -ω a by unfold cb4; simp, hd] at t2; exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hH S h5 hc hd hV in
/-- two adjacent nodes, one element of `W`, the angle `3`: not both tight -/
theorem A4_rev_ba {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g₁ : W) (t1 : L (zL χ n (ϱ g₁ (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (ω a))) = H a) : False := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨w, hw⟩ := (A4_orb (cs := cs) hω S (x := (-1, 1, 0, 0))).1 (by decide)
  have e : ϱ g₁ (ω b) - ϱ g₁ (ω a) = ϱ (g₁ * w) (ω a) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← hw, ← map_sub]; congr 1; unfold cb4; push_cast; module
  have T := T_rev1 hω hM 1 3 (by omega) t1 t2 (fun m => hL _ _ _) (fun m => hL _ _ _) (fun m => by rw [e]; exact hL m _ _)
  obtain ⟨v1, v2, v2', v3⟩ := hV
  try rw [v3, zero_mul] at T
  try rw [hc] at T
  try rw [hd] at T
  linarith

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_ba {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨c1, c2, c3⟩ := A4_bits (χ := χ) S
  obtain ⟨n1, n2, n3⟩ := S.nn
  have R := fun x => A4_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O4a) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3, h4⟩ := A4_cl (cs := cs) hω S l; exact ⟨r, h0, h1⟩) b g g'
  have b2 : ∀ m, L (zL χ m (ϱ g₁ (cb4 ω a b c d x))) ≤ H a := fun m => by rw [← e2]; exact hL _ _ _
  have b1 : ∀ m, L (zL χ m (ϱ g₁ (ω b))) ≤ H b := fun m => hL _ _ _
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
  have qa : 0 ≤ x.1 := by have := hdom a n1; rw [p1] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2.1 := by have := hdom c n2.symm; rw [p3] at this; exact_mod_cast this
  have qd : 0 ≤ x.2.2.2 := by have := hdom d S.nbd.symm; rw [p4] at this; exact_mod_cast this
  have hl : x = (1, 0, 0, 0) ∨ x = (0, -1, 1, 0) := (by decide : ∀ x ∈ O4a, 0 ≤ x.1 → 0 ≤ x.2.2.1 → 0 ≤ x.2.2.2 → x = (1, 0, 0, 0) ∨ x = (0, -1, 1, 0)) x hx qa qc qd
  clear hx hdom p1 p2 p3 p4 qa qc qd
  rcases hl with rfl | rfl
  · rw [← w1] at t2; exact absurd (A4_rev_ba hω hM S hH h5 hc hd hV hL n g₁ t1 t2) id
  · have e : cb4 ω a b c d (0, -1, 1, 0) = ϱ (cs.simple b) (ϱ (cs.simple a) (ω a)) := by
      rw [w1, (R a).1 rfl, (R b).2.1 rfl]; norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_bb {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨c1, c2, c3⟩ := A4_bits (χ := χ) S
  obtain ⟨n1, n2, n3⟩ := S.nn
  have R := fun x => A4_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O4b) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3, h4⟩ := A4_cl (cs := cs) hω S l; exact ⟨r, h0, h2⟩) b g g'
  have b2 : ∀ m, L (zL χ m (ϱ g₁ (cb4 ω a b c d x))) ≤ H b := fun m => by rw [← e2]; exact hL _ _ _
  have b1 : ∀ m, L (zL χ m (ϱ g₁ (ω b))) ≤ H b := fun m => hL _ _ _
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
  have qa : 0 ≤ x.1 := by have := hdom a n1; rw [p1] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2.1 := by have := hdom c n2.symm; rw [p3] at this; exact_mod_cast this
  have qd : 0 ≤ x.2.2.2 := by have := hdom d S.nbd.symm; rw [p4] at this; exact_mod_cast this
  have hl : x = (0, 1, 0, 0) ∨ x = (1, -1, 1, 0) ∨ x = (0, -1, 0, 1) := (by decide : ∀ x ∈ O4b, 0 ≤ x.1 → 0 ≤ x.2.2.1 → 0 ≤ x.2.2.2 → x = (0, 1, 0, 0) ∨ x = (1, -1, 1, 0) ∨ x = (0, -1, 0, 1)) x hx qa qc qd
  clear hx hdom p1 p2 p3 p4 qa qc qd
  rcases hl with rfl | rfl | rfl
  · rw [← w2] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · have e : cb4 ω a b c d (1, -1, 1, 0) = ϱ (cs.simple b) (ω b) := by
      rw [w2, (R b).2.1 rfl]; norm_num
    rw [e]; exact C3 hω hM hk (by omega) (by omega) n g₁
  · exfalso
    obtain ⟨w, hw⟩ := (A4_orb (cs := cs) hω S (x := (0, 0, 0, 1))).2.2.2 (by decide)
    have e : ϱ g₁ (ω b) + ϱ g₁ (cb4 ω a b c d (0, -1, 0, 1)) = ϱ (g₁ * w) (ω d) := by
      rw [F16.Glue.geometricRepresentation_mul_apply, ← hw, ← map_add]; congr 1; unfold cb4; push_cast; module
    have T := T_dir1 hω hM 2 1 (by norm_num) (by omega) t1 t2 b1 b2 (fun m => by rw [e]; exact hL m _ _)
    obtain ⟨v1, v2, v2', v3⟩ := hV
    try rw [v3, zero_mul] at T
    try rw [hc] at T
    try rw [hd] at T
    linarith

include hω hM hH S h5 hc hd hV in
/-- two adjacent nodes, one element of `W`, the angle `3`: not both tight -/
theorem A4_rev_bc {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g₁ : W) (t1 : L (zL χ n (ϱ g₁ (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (ω c))) = H c) : False := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨w, hw⟩ := (A4_orb (cs := cs) hω S (x := (0, 1, -1, 0))).2.2.2 (by decide)
  have e : ϱ g₁ (ω b) - ϱ g₁ (ω c) = ϱ (g₁ * w) (ω d) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← hw, ← map_sub]; congr 1; unfold cb4; push_cast; module
  have T := T_rev1 hω hM 3 1 (by omega) t1 t2 (fun m => hL _ _ _) (fun m => hL _ _ _) (fun m => by rw [e]; exact hL m _ _)
  obtain ⟨v1, v2, v2', v3⟩ := hV
  try rw [v3, zero_mul] at T
  try rw [hc] at T
  try rw [hd] at T
  linarith

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_bc {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) = H c) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨c1, c2, c3⟩ := A4_bits (χ := χ) S
  obtain ⟨n1, n2, n3⟩ := S.nn
  have R := fun x => A4_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O4c) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3, h4⟩ := A4_cl (cs := cs) hω S l; exact ⟨r, h0, h3⟩) b g g'
  have b2 : ∀ m, L (zL χ m (ϱ g₁ (cb4 ω a b c d x))) ≤ H c := fun m => by rw [← e2]; exact hL _ _ _
  have b1 : ∀ m, L (zL χ m (ϱ g₁ (ω b))) ≤ H b := fun m => hL _ _ _
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
  have qa : 0 ≤ x.1 := by have := hdom a n1; rw [p1] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2.1 := by have := hdom c n2.symm; rw [p3] at this; exact_mod_cast this
  have qd : 0 ≤ x.2.2.2 := by have := hdom d S.nbd.symm; rw [p4] at this; exact_mod_cast this
  have hl : x = (0, 0, 1, 0) ∨ x = (1, -1, 0, 1) ∨ x = (0, -1, 0, 0) := (by decide : ∀ x ∈ O4c, 0 ≤ x.1 → 0 ≤ x.2.2.1 → 0 ≤ x.2.2.2 → x = (0, 0, 1, 0) ∨ x = (1, -1, 0, 1) ∨ x = (0, -1, 0, 0)) x hx qa qc qd
  clear hx hdom p1 p2 p3 p4 qa qc qd
  rcases hl with rfl | rfl | rfl
  · rw [← w3] at t2; exact absurd (A4_rev_bc hω hM S hH h5 hc hd hV hL n g₁ t1 t2) id
  · have e : cb4 ω a b c d (1, -1, 0, 1) = ϱ (cs.simple b) (ϱ (cs.simple c) (ω c)) := by
      rw [w3, (R c).2.2.1 rfl, (R b).2.1 rfl]; norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2
  · rw [show cb4 ω a b c d (0, -1, 0, 0) = -ω b by unfold cb4; simp, hc] at t2; exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_bd {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω d))) = H d) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω d))) := by
  obtain ⟨w1, w2, w3, w4⟩ := A4_w (ω := ω) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨c1, c2, c3⟩ := A4_bits (χ := χ) S
  obtain ⟨n1, n2, n3⟩ := S.nn
  have R := fun x => A4_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O4d) (by decide) w4 (fun l => by obtain ⟨r, h0, h1, h2, h3, h4⟩ := A4_cl (cs := cs) hω S l; exact ⟨r, h0, h4⟩) b g g'
  have b2 : ∀ m, L (zL χ m (ϱ g₁ (cb4 ω a b c d x))) ≤ H d := fun m => by rw [← e2]; exact hL _ _ _
  have b1 : ∀ m, L (zL χ m (ϱ g₁ (ω b))) ≤ H b := fun m => hL _ _ _
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := A4_pr (M := M) hω S x
  have qa : 0 ≤ x.1 := by have := hdom a n1; rw [p1] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2.1 := by have := hdom c n2.symm; rw [p3] at this; exact_mod_cast this
  have qd : 0 ≤ x.2.2.2 := by have := hdom d S.nbd.symm; rw [p4] at this; exact_mod_cast this
  have hl : x = (0, 0, 0, 1) ∨ x = (1, -1, 0, 0) := (by decide : ∀ x ∈ O4d, 0 ≤ x.1 → 0 ≤ x.2.2.1 → 0 ≤ x.2.2.2 → x = (0, 0, 0, 1) ∨ x = (1, -1, 0, 0)) x hx qa qc qd
  clear hx hdom p1 p2 p3 p4 qa qc qd
  rcases hl with rfl | rfl
  · rw [← w4]; exact C3' hω hM hk (by omega) S.nbd (by omega) n g₁
  · exfalso
    obtain ⟨w, hw⟩ := (A4_orb (cs := cs) hω S (x := (1, 0, 0, 0))).1 (by decide)
    have e : ϱ g₁ (ω b) + ϱ g₁ (cb4 ω a b c d (1, -1, 0, 0)) = ϱ (g₁ * w) (ω a) := by
      rw [F16.Glue.geometricRepresentation_mul_apply, ← hw, ← map_add]; congr 1; unfold cb4; push_cast; module
    have T := T_dir1 hω hM 1 2 (by norm_num) (by omega) t1 t2 b1 b2 (fun m => by rw [e]; exact hL m _ _)
    obtain ⟨v1, v2, v2', v3⟩ := hV
    try rw [v3, zero_mul] at T
    try rw [hc] at T
    try rw [hd] at T
    linarith

theorem IsA4.symm (S : IsA4 M a b c d) : IsA4 M d c b a where
  all x := by rcases S.all x with h | h | h | h <;> simp [h]
  nac := S.nbd.symm
  nad := S.nad.symm
  nbd := S.nac.symm
  ab := by rw [FANRAD.Gm_symm]; exact S.cd
  bc := by rw [FANRAD.Gm_symm]; exact S.bc
  cd := by rw [FANRAD.Gm_symm]; exact S.ab
  ac := by rw [FANRAD.Gm_symm]; exact S.bd
  ad := by rw [FANRAD.Gm_symm]; exact S.ad
  bd := by rw [FANRAD.Gm_symm]; exact S.ac

include hω hM hk hN hH S h5 hc hd hV in
/-- **the pair sentence for the path with 4 nodes at the angle `3`** -/
theorem A4_pair : PairAt cs χ ω k H 3 := by
  intro L hL i j g g' n
  have S' := S.symm
  have hV' : H d < FANTIGHT.vs (ang χ) 1 * H c ∧ 0 < FANTIGHT.vs (ang χ) 2 * H d ∧ 0 < FANTIGHT.vs (ang χ) 2 * H c ∧ FANTIGHT.vs (ang χ) 3 = 0 := by rw [hc, hd]; exact hV
  rcases S.all i with h | h | h | h <;> rcases S.all j with h' | h' | h' | h' <;> rw [h, h'] <;> intro t1 t2
  · exact A4_aa hω hM S hk hN hH h5 hc hd hV hL g g' n t1 t2
  · exact A4_ab hω hM S hk hN hH h5 hc hd hV hL g g' n t1 t2
  · exact A4_ac hω hM S hk hN hH h5 hc hd hV hL g g' n t1 t2
  · exact A4_ad hω hM S hk hN hH h5 hc hd hV hL g g' n t1 t2
  · exact A4_ba hω hM S hk hN hH h5 hc hd hV hL g g' n t1 t2
  · exact A4_bb hω hM S hk hN hH h5 hc hd hV hL g g' n t1 t2
  · exact A4_bc hω hM S hk hN hH h5 hc hd hV hL g g' n t1 t2
  · exact A4_bd hω hM S hk hN hH h5 hc hd hV hL g g' n t1 t2
  · exact A4_bd hω hM S' hk hN hH h5 hc.symm hd.symm hV' hL g g' n t1 t2
  · exact A4_bc hω hM S' hk hN hH h5 hc.symm hd.symm hV' hL g g' n t1 t2
  · exact A4_bb hω hM S' hk hN hH h5 hc.symm hd.symm hV' hL g g' n t1 t2
  · exact A4_ba hω hM S' hk hN hH h5 hc.symm hd.symm hV' hL g g' n t1 t2
  · exact A4_ad hω hM S' hk hN hH h5 hc.symm hd.symm hV' hL g g' n t1 t2
  · exact A4_ac hω hM S' hk hN hH h5 hc.symm hd.symm hV' hL g g' n t1 t2
  · exact A4_ab hω hM S' hk hN hH h5 hc.symm hd.symm hV' hL g g' n t1 t2
  · exact A4_aa hω hM S' hk hN hH h5 hc.symm hd.symm hV' hL g g' n t1 t2

include hω hM hH S h5 hc hd hV in
theorem A4_rev {i j : B} (hij : Gm M i j ≠ 0) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g : W) (t1 : L (zL χ n (ϱ g (ω i))) = H i) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g (ω j))) = H j) : False := by
  have S' := S.symm
  have hV' : H d < FANTIGHT.vs (ang χ) 1 * H c ∧ 0 < FANTIGHT.vs (ang χ) 2 * H d ∧ 0 < FANTIGHT.vs (ang χ) 2 * H c ∧ FANTIGHT.vs (ang χ) 3 = 0 := by rw [hc, hd]; exact hV
  rcases S.all i with h | h | h | h <;> rcases S.all j with h' | h' | h' | h' <;> rw [h, h'] at hij <;> rw [h] at t1 <;> rw [h'] at t2
  · exact hij (Gm_ii _)
  · exact A4_rev_ab hω hM S hH h5 hc hd hV hL n g t1 t2
  · exact hij S.ac
  · exact hij S.ad
  · exact A4_rev_ba hω hM S hH h5 hc hd hV hL n g t1 t2
  · exact hij (Gm_ii _)
  · exact A4_rev_bc hω hM S hH h5 hc hd hV hL n g t1 t2
  · exact hij S.bd
  · exact hij S'.bd
  · exact A4_rev_bc hω hM S' hH h5 hc.symm hd.symm hV' hL n g t1 t2
  · exact hij (Gm_ii _)
  · exact A4_rev_ba hω hM S' hH h5 hc.symm hd.symm hV' hL n g t1 t2
  · exact hij S'.ad
  · exact hij S'.ac
  · exact A4_rev_ab hω hM S' hH h5 hc.symm hd.symm hV' hL n g t1 t2
  · exact hij (Gm_ii _)

include hω hM hk hN hH S h5 hc hd hV in
theorem A4_mid : Mid cs χ ω k H := mid_of fun d h3 h4 => by
  have P := A4_pair hω hM S hk hN hH h5 hc hd hV
  rcases (by omega : d = 3 ∨ d = 4) with rfl | rfl
  · exact P
  · exact PairAt.rev hω hM hN hH (by omega) P
end A4p

end PartN4
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartR4
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The heights: the path with 4 nodes -/
section R4
variable {a b c d : B} (S : IsA4 M a b c d) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H)

include hω hH S in
theorem A4_sym : H c = H b ∧ H d = H a := by
  obtain ⟨g, hg⟩ := (A4_orb (cs := cs) hω S (x := (0, 0, -1, 0))).2.1 (by decide)
  obtain ⟨g', hg'⟩ := (A4_orb (cs := cs) hω S (x := (0, 0, 0, -1))).1 (by decide)
  exact ⟨hH.2.1 b c g (by rw [← hg]; unfold cb4; simp), hH.2.1 a d g' (by rw [← hg']; unfold cb4; simp)⟩

theorem sn_two (θ : ℝ) : FANDELTA3.sn θ 2 = 2 * Real.sin θ * Real.cos θ := by
  unfold FANDELTA3.sn; rw [Nat.cast_ofNat, Real.sin_two_mul]
theorem sn_three (θ : ℝ) : FANDELTA3.sn θ 3 = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
  unfold FANDELTA3.sn; rw [Nat.cast_ofNat, Real.sin_three_mul]
  have := Real.sin_sq θ
  linear_combination (-4 * Real.sin θ) * this
theorem sn_four (θ : ℝ) : FANDELTA3.sn θ 4 = Real.sin θ * (8 * Real.cos θ ^ 3 - 4 * Real.cos θ) := by
  unfold FANDELTA3.sn; rw [show (((4 : ℕ) : ℝ)) * θ = 2 * (2 * θ) by push_cast; ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]; ring

include hω hM hN hH in
/-- the rows of the first two nodes of a path with at least 3 nodes -/
theorem row12 (hc3 : 3 ≤ Fintype.card B) {e : ℕ → B} {m : ℕ} (F : Full M e m) (hm : 2 ≤ m) :
    H (e 2) < (4 * Real.cos (ang χ) - 2) * H (e 1) ∧ Real.cos (ang χ) * H (e 3) + (4 * Real.cos (ang χ) ^ 3 - 2 * Real.cos (ang χ) + 1) * H (e 1) < (4 * Real.cos (ang χ) ^ 2 - 1) * H (e 2) := by
  obtain ⟨v, st, hv, he, hs2, Fn⟩ := FANDELTA3.data hω hM hN
  have h2 := ord_two cs χ hω hM
  have G := FANRAD.mkDg cs hM hc3 h2 hv he
  have h0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  have o := F.order G h2 (by field_simp) (by omega)
  have s0 : 0 < Real.sin (ang χ) := FANTIGHT.sin_ang (χ := χ) hω hM
  have r1 := FANDELTA3.rows (k := 1) hω hM hs2 G Fn ⟨hH.1, hH.2.1⟩ F.1 le_rfl (by omega) (by omega) (a := 1) le_rfl (by omega)
  have r2 := FANDELTA3.rows (k := 1) hω hM hs2 G Fn ⟨hH.1, hH.2.1⟩ F.1 le_rfl (by omega) (by omega) (a := 2) (by omega) (by omega)
  have p1 := hH.2.2 (e 1); have p2 := hH.2.2 (e 2)
  unfold FANDELTA3.Rn FANDELTA3.hs at r1 r2
  norm_num at r1 r2
  have q2 : 0 < FANDELTA3.sn (ang χ) 2 := by
    rw [sn_two]; have := (FANRAD.ang_range (χ := χ) hω hM).2; positivity
  have q3 : 0 < FANDELTA3.sn (ang χ) 3 := (FANDELTA3.signs (χ := χ) (k := 1) le_rfl (by omega)).1 3 (by omega) (by omega)
  have w1 : 0 < FANDELTA3.sn (ang χ) 2 * (2 * H (e 1) - (N *ᵥ H) (e 1)) := mul_pos q2 (by linarith)
  have w2 : 0 < FANDELTA3.sn (ang χ) 3 * (2 * H (e 2) - (N *ᵥ H) (e 2)) := mul_pos q3 (by linarith)
  rw [← r1] at w1
  rw [← r2] at w2
  simp only [FANDELTA3.sn_one, sn_two, sn_three, sn_four] at w1 w2
  constructor
  · refine lt_of_mul_lt_mul_left ?_ s0.le
    linarith
  · refine lt_of_mul_lt_mul_left ?_ (mul_pos two_pos s0).le
    linarith

include S in
theorem A4_cE {x : ℝ} (hc : H c = H b) (hd : H d = H a) (h1 : H b < 2 * x * H a) (h2 : H a + H b < 2 * x * H b) (i : B) : (FANPERRON.Gam M *ᵥ H) i < 2 * x * H i := by
  obtain ⟨n1, n2, n3⟩ := S.nn
  have e : (FANPERRON.Gam M *ᵥ H) i = Gm M i a * H a + (Gm M i b * H b + (Gm M i c * H c + Gm M i d * H d)) := by
    show ∑ j, FANPERRON.Gam M i j * H j = _
    simp only [gam_eq]
    rw [S.univ, Finset.sum_insert (by simp [n1, S.nac, S.nad]), Finset.sum_insert (by simp [n2, S.nbd]), Finset.sum_pair n3]
  rw [e]
  rcases S.all i with h | h | h | h <;> rw [h]
  · rw [Gm_ii, S.ab, S.ac, S.ad]; linarith
  · rw [Gm_ii, S.bc, S.bd, FANRAD.Gm_symm, S.ab]; linarith
  · rw [Gm_ii, S.cd, FANRAD.Gm_symm _ a, S.ac, FANRAD.Gm_symm _ b, S.bc, hc, hd]; linarith
  · rw [Gm_ii, FANRAD.Gm_symm _ a, S.ad, FANRAD.Gm_symm _ b, S.bd, FANRAD.Gm_symm _ c, S.cd, hc, hd]; linarith

include hω hM hN hH S in

theorem A4_hgt (hc3 : 3 ≤ Fintype.card B) (h5 : χ.order = 5) {e : ℕ → B} (F : Full M e 3) (ea : e 1 = a) (eb : e 2 = b) (ec : e 3 = c) :
    (H a < FANTIGHT.vs (ang χ) 1 * H b ∧ 0 < FANTIGHT.vs (ang χ) 2 * H a ∧ 0 < FANTIGHT.vs (ang χ) 2 * H b ∧ FANTIGHT.vs (ang χ) 3 = 0) ∧ CondE χ H := by
  obtain ⟨hc, hd⟩ := A4_sym (cs := cs) hω S hH
  obtain ⟨r1, r2⟩ := row12 hω hM hN hH hc3 F (by omega)
  rw [ea, eb] at r1
  rw [ea, eb, ec, hc] at r2
  have s0 : 0 < Real.sin (ang χ) := FANTIGHT.sin_ang (χ := χ) hω hM
  have ha := hH.1 a; have hb := hH.1 b
  have hθ : ang χ * 7 = Real.pi := by have := ang_mul χ; rw [h5] at this; push_cast at this; linarith
  have x0 : 0.89 ≤ Real.cos (ang χ) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ang χ)
    have h2 := Real.pi_lt_d2
    have h3 := ang_pos χ
    nlinarith
  have x1 := Real.cos_le_one (ang χ)
  have v3 : FANTIGHT.vs (ang χ) 3 = 0 := by
    rw [FANTHM2.vs_cos (ang_pos χ) (by linarith [ang_pos χ]), show (((3 : ℕ) : ℝ) + 1 / 2) * ang χ = Real.pi / 2 by push_cast; linarith, Real.cos_pi_div_two, zero_div]
  rw [vs1 _ s0.ne', vs2 _ s0.ne', v3]
  unfold FANTIGHT.CondE
  generalize Real.cos (ang χ) = x at *
  have k1 : H a < (2 * x - 1) * H b := by
    by_contra h
    push Not at h
    have q : 0 < 4 * x ^ 3 - 2 * x + 1 := by nlinarith [sq_nonneg (x - 1)]
    have h2 := mul_le_mul_of_nonneg_left h q.le
    have h3 : ((4 * x ^ 3 - 2 * x + 1) * (2 * x - 1) - (4 * x ^ 2 - 1 - x)) * H b < 0 := by nlinarith
    have h4 : 0 < (4 * x ^ 3 - 2 * x + 1) * (2 * x - 1) - (4 * x ^ 2 - 1 - x) := by
      have : (4 * x ^ 3 - 2 * x + 1) * (2 * x - 1) - (4 * x ^ 2 - 1 - x) = x * (8 * x ^ 3 - 4 * x ^ 2 - 8 * x + 5) := by ring
      rw [this]; refine mul_pos (by linarith) ?_
      nlinarith [mul_nonneg (sub_nonneg.2 x0) (sq_nonneg (x - 0.89)), sq_nonneg (x - 0.89)]
    exact absurd h3 (not_lt.2 (mul_pos h4 hb).le)
  have p2 : 0 < 4 * x ^ 2 - 2 * x - 1 := by nlinarith
  exact ⟨⟨k1, mul_pos p2 ha, mul_pos p2 hb, rfl⟩, A4_cE S hc hd (by nlinarith) (by linarith)⟩
end R4

end PartR4
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartN3g
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Three nodes: the coordinates -/
noncomputable def cb3 (p q r : B →₀ ℝ) (x : ℤ × ℤ × ℤ) : B →₀ ℝ := (x.1 : ℝ) • p + (x.2.1 : ℝ) • q + (x.2.2 : ℝ) • r

section A3
def O3a : Finset (ℤ × ℤ × ℤ) := {(1, 0, 0), (-1, 1, 0), (0, -1, 1), (0, 0, -1)}
def O3b : Finset (ℤ × ℤ × ℤ) := {(0, 1, 0), (1, -1, 1), (1, 0, -1), (-1, 0, 1), (-1, 1, -1), (0, -1, 0)}
def O3c : Finset (ℤ × ℤ × ℤ) := {(-1, 0, 0), (1, -1, 0), (0, 1, -1), (0, 0, 1)}

variable {a b c : B}

theorem IsA3.nn (S : IsA3 M a b c) : a ≠ b ∧ b ≠ c := ⟨Gm_ne (by rw [S.ab]; exact one_ne_zero), Gm_ne (by rw [S.bc]; exact one_ne_zero)⟩

theorem IsA3.univ (S : IsA3 M a b c) : (Finset.univ : Finset B) = {a, b, c} := by ext x; simpa using S.all x

theorem IsA3.symm (S : IsA3 M a b c) : IsA3 M c b a where
  all x := by rcases S.all x with h | h | h <;> simp [h]
  ne := S.ne.symm
  ab := by rw [FANRAD.Gm_symm]; exact S.bc
  bc := by rw [FANRAD.Gm_symm]; exact S.ab
  ac := by rw [FANRAD.Gm_symm]; exact S.ac

variable (S : IsA3 M a b c)
include S

theorem A3_bits : bit χ a = 1 - bit χ b ∧ bit χ c = bit χ a ∧ bit χ a ≤ 1 ∧ bit χ b ≤ 1 := by
  have h1 := bit_edge (χ := χ) (show Gm M a b ≠ 0 by rw [S.ab]; exact one_ne_zero)
  have h2 := bit_edge (χ := χ) (show Gm M b c ≠ 0 by rw [S.bc]; exact one_ne_zero)
  have := bit_le χ a; have := bit_le χ b; have := bit_le χ c
  omega

theorem A3_sum (i : B) : ∑ j, Gm M i j • ω j = Gm M i a • ω a + (Gm M i b • ω b + Gm M i c • ω c) := by
  obtain ⟨n1, n2⟩ := S.nn
  rw [S.univ, Finset.sum_insert (by simp [n1, S.ne]), Finset.sum_pair n2]

include hω in
theorem A3_ref (i : B) : (i = a → ∀ x, ϱ (cs.simple i) (cb3 (ω a) (ω b) (ω c) x) = cb3 (ω a) (ω b) (ω c) (-x.1, x.1 + x.2.1, x.2.2)) ∧
    (i = b → ∀ x, ϱ (cs.simple i) (cb3 (ω a) (ω b) (ω c) x) = cb3 (ω a) (ω b) (ω c) (x.1 + x.2.1, -x.2.1, x.2.1 + x.2.2)) ∧
    (i = c → ∀ x, ϱ (cs.simple i) (cb3 (ω a) (ω b) (ω c) x) = cb3 (ω a) (ω b) (ω c) (x.1, x.2.1 + x.2.2, -x.2.2)) := by
  obtain ⟨n1, n2⟩ := S.nn
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl x <;> unfold cb3 <;> simp only [map_add, map_smul]
  · rw [ref_eq hω, A3_sum S, Gm_ii, S.ab, S.ac, ref_ne hω n1.symm, ref_ne hω S.ne.symm]; push_cast; module
  · rw [ref_eq hω, A3_sum S, Gm_ii, S.bc, FANRAD.Gm_symm, S.ab, ref_ne hω n1, ref_ne hω n2.symm]; push_cast; module
  · rw [ref_eq hω, A3_sum S, Gm_ii, FANRAD.Gm_symm _ a, S.ac, FANRAD.Gm_symm _ b, S.bc, ref_ne hω S.ne, ref_ne hω n2]; push_cast; module

include hω in
theorem A3_pr (x : ℤ × ℤ × ℤ) : ⟪simpleRoot a, cb3 (ω a) (ω b) (ω c) x⟫ = x.1 ∧ ⟪simpleRoot b, cb3 (ω a) (ω b) (ω c) x⟫ = x.2.1 ∧ ⟪simpleRoot c, cb3 (ω a) (ω b) (ω c) x⟫ = x.2.2 := by
  obtain ⟨n1, n2⟩ := S.nn
  unfold cb3
  simp only [map_add, map_smul, smul_eq_mul, pr_wt hω]
  refine ⟨?_, ?_, ?_⟩ <;> simp [n1, n2, n1.symm, n2.symm, S.ne, S.ne.symm]

include hω in
theorem A3_cl (i : B) : ∃ r : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ), (∀ x, ϱ (cs.simple i) (cb3 (ω a) (ω b) (ω c) x) = cb3 (ω a) (ω b) (ω c) (r x)) ∧ (∀ x ∈ O3a, r x ∈ O3a) ∧ (∀ x ∈ O3b, r x ∈ O3b) ∧ ∀ x ∈ O3c, r x ∈ O3c := by
  obtain ⟨h1, h2, h3⟩ := A3_ref (cs := cs) hω S i
  rcases S.all i with h | h | h
  · exact ⟨_, h1 h, by decide, by decide, by decide⟩
  · exact ⟨_, h2 h, by decide, by decide, by decide⟩
  · exact ⟨_, h3 h, by decide, by decide, by decide⟩

omit S in
theorem cb3_w (p q r : B →₀ ℝ) : p = cb3 p q r (1, 0, 0) ∧ q = cb3 p q r (0, 1, 0) ∧ r = cb3 p q r (0, 0, 1) := by
  unfold cb3; simp

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H)
  (h4 : χ.order = 4) (hc : H c = H a)

include hω hH in
theorem A3_sym : H c = H a := by
  have R := fun x => A3_ref (cs := cs) hω S x
  obtain ⟨w1, w2, w3⟩ := cb3_w (ω a) (ω b) (ω c)
  refine hH.2.1 a c (cs.simple c * cs.simple b * cs.simple a) ?_
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
  conv_rhs => rw [w1, (R a).1 rfl, (R b).2.1 rfl, (R c).2.2 rfl]
  unfold cb3; norm_num

include hω hM hk hN hH S h4 hc in
theorem A3_aa {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3⟩ := cb3_w (ω a) (ω b) (ω c)
  obtain ⟨c1, c2, c3⟩ := A3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => A3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O3a) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := A3_cl (cs := cs) hω S l; exact ⟨r, h0, h1⟩) a g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := A3_pr (M := M) hω S x
  have qb : 0 ≤ x.2.1 := by have := hdom b n1.symm; rw [p2] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2 := by have := hdom c S.ne.symm; rw [p3] at this; exact_mod_cast this
  have hl : x = (1, 0, 0) ∨ x = (-1, 1, 0) := (by decide : ∀ x ∈ O3a, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (1, 0, 0) ∨ x = (-1, 1, 0)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl
  · rw [← w1] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · have e : cb3 (ω a) (ω b) (ω c) (-1, 1, 0) = ϱ (cs.simple a) (ω a) := by
      conv_rhs => rw [w1, (R a).1 rfl]
      norm_num
    rw [e]; exact C3 hω hM hk (by omega) (by omega) n g₁

include hω hM hk hN hH S h4 hc in
theorem A3_ab {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3⟩ := cb3_w (ω a) (ω b) (ω c)
  obtain ⟨c1, c2, c3⟩ := A3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => A3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O3b) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := A3_cl (cs := cs) hω S l; exact ⟨r, h0, h2⟩) a g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := A3_pr (M := M) hω S x
  have qb : 0 ≤ x.2.1 := by have := hdom b n1.symm; rw [p2] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2 := by have := hdom c S.ne.symm; rw [p3] at this; exact_mod_cast this
  have hl : x = (0, 1, 0) ∨ x = (-1, 0, 1) := (by decide : ∀ x ∈ O3b, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (0, 1, 0) ∨ x = (-1, 0, 1)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl
  · rw [← w2] at t2 ⊢
    refine P3r hω hM hk hN hH (l := c) (u := cs.simple a) (by omega) h4 (ref_ne hω n1.symm) ?_ hc hL n g₁ t1 t2
    conv_lhs => rw [w3, (R c).2.2 rfl, (R b).2.1 rfl, (R a).1 rfl]
    unfold cb3; norm_num
  · have e : cb3 (ω a) (ω b) (ω c) (-1, 0, 1) = ϱ (cs.simple a) (ϱ (cs.simple b) (ω b)) := by
      conv_rhs => rw [w2, (R b).2.1 rfl, (R a).1 rfl]
      norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2

include hω hM hk hN hH S h4 hc in
theorem A3_ac {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) = H c) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) := by
  obtain ⟨w1, w2, w3⟩ := cb3_w (ω a) (ω b) (ω c)
  obtain ⟨c1, c2, c3⟩ := A3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => A3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O3c) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := A3_cl (cs := cs) hω S l; exact ⟨r, h0, h3⟩) a g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := A3_pr (M := M) hω S x
  have qb : 0 ≤ x.2.1 := by have := hdom b n1.symm; rw [p2] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2 := by have := hdom c S.ne.symm; rw [p3] at this; exact_mod_cast this
  have hl : x = (0, 0, 1) ∨ x = (-1, 0, 0) := (by decide : ∀ x ∈ O3c, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (0, 0, 1) ∨ x = (-1, 0, 0)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl
  · rw [← w3]; exact C3' hω hM hk (by omega) S.ne (by omega) n g₁
  · rw [show cb3 (ω a) (ω b) (ω c) (-1, 0, 0) = -ω a by unfold cb3; simp, hc] at t2; exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hk hN hH S h4 hc in
theorem A3_ba {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3⟩ := cb3_w (ω a) (ω b) (ω c)
  obtain ⟨c1, c2, c3⟩ := A3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => A3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O3a) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := A3_cl (cs := cs) hω S l; exact ⟨r, h0, h1⟩) b g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := A3_pr (M := M) hω S x
  have qa : 0 ≤ x.1 := by have := hdom a n1; rw [p1] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2 := by have := hdom c n2.symm; rw [p3] at this; exact_mod_cast this
  have hl : x = (1, 0, 0) ∨ x = (0, -1, 1) := (by decide : ∀ x ∈ O3a, 0 ≤ x.1 → 0 ≤ x.2.2 → x = (1, 0, 0) ∨ x = (0, -1, 1)) x hx qa qc
  clear hx hdom p1 p2 p3 qa qc
  rcases hl with rfl | rfl
  · rw [← w1] at t2 ⊢
    refine P3r hω hM hk hN hH (l := b) (u := cs.simple b * cs.simple c) (by omega) h4 (by rw [F16.Glue.geometricRepresentation_mul_apply, ref_ne hω S.ne, ref_ne hω n1]) ?_ rfl hL n g₁ t1 t2
    rw [F16.Glue.geometricRepresentation_mul_apply]
    conv_lhs => rw [w2, (R b).2.1 rfl, (R a).1 rfl, (R c).2.2 rfl, (R b).2.1 rfl]
    unfold cb3; norm_num
  · have e : cb3 (ω a) (ω b) (ω c) (0, -1, 1) = ϱ (cs.simple b) (ϱ (cs.simple a) (ω a)) := by
      conv_rhs => rw [w1, (R a).1 rfl, (R b).2.1 rfl]
      norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2

include hω hM hk hN hH S h4 hc in
theorem A3_bb {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3⟩ := cb3_w (ω a) (ω b) (ω c)
  obtain ⟨c1, c2, c3⟩ := A3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => A3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (O := O3b) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := A3_cl (cs := cs) hω S l; exact ⟨r, h0, h2⟩) b g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := A3_pr (M := M) hω S x
  have qa : 0 ≤ x.1 := by have := hdom a n1; rw [p1] at this; exact_mod_cast this
  have qc : 0 ≤ x.2.2 := by have := hdom c n2.symm; rw [p3] at this; exact_mod_cast this
  have hl : x = (0, 1, 0) ∨ x = (1, -1, 1) ∨ x = (0, -1, 0) := (by decide : ∀ x ∈ O3b, 0 ≤ x.1 → 0 ≤ x.2.2 → x = (0, 1, 0) ∨ x = (1, -1, 1) ∨ x = (0, -1, 0)) x hx qa qc
  clear hx hdom p1 p2 p3 qa qc
  rcases hl with rfl | rfl | rfl
  · rw [← w2] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · have e : cb3 (ω a) (ω b) (ω c) (1, -1, 1) = ϱ (cs.simple b) (ω b) := by
      conv_rhs => rw [w2, (R b).2.1 rfl]
      norm_num
    rw [e]; exact C3 hω hM hk (by omega) (by omega) n g₁
  · rw [show cb3 (ω a) (ω b) (ω c) (0, -1, 0) = -ω b by unfold cb3; simp] at t2; exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hk hN hH S h4 hc in
/-- **the pair sentence for the path with 3 nodes** -/
theorem A3_pair : PairAt cs χ ω k H 3 := by
  intro L hL i j g g' n
  have S' := S.symm
  rcases S.all i with h | h | h <;> rcases S.all j with h' | h' | h' <;> rw [h, h'] <;> intro t1 t2
  · exact A3_aa hω hM S hk hN hH h4 hc hL g g' n t1 t2
  · exact A3_ab hω hM S hk hN hH h4 hc hL g g' n t1 t2
  · exact A3_ac hω hM S hk hN hH h4 hc hL g g' n t1 t2
  · exact A3_ba hω hM S hk hN hH h4 hc hL g g' n t1 t2
  · exact A3_bb hω hM S hk hN hH h4 hc hL g g' n t1 t2
  · exact A3_ba hω hM S' hk hN hH h4 hc.symm hL g g' n t1 t2
  · exact A3_ac hω hM S' hk hN hH h4 hc.symm hL g g' n t1 t2
  · exact A3_ab hω hM S' hk hN hH h4 hc.symm hL g g' n t1 t2
  · exact A3_aa hω hM S' hk hN hH h4 hc.symm hL g g' n t1 t2

include hω hM hk hN hH S h4 hc in
theorem A3_mid : Mid cs χ ω k H := mid_of fun d h3 h5 => by
  obtain rfl : d = 3 := by omega
  exact A3_pair hω hM S hk hN hH h4 hc

include hω hM hN hH S h4 in

theorem A3_hgt (hc3 : 3 ≤ Fintype.card B) {e : ℕ → B} (F : Full M e 2) (ea : e 1 = a) (eb : e 2 = b) (ec : e 3 = c) : CondE χ H := by
  have hc := A3_sym (cs := cs) hω S hH
  obtain ⟨n1, n2⟩ := S.nn
  obtain ⟨r1, r2⟩ := row12 hω hM hN hH hc3 F le_rfl
  rw [ea, eb] at r1
  rw [ea, eb, ec, hc] at r2
  have ha := hH.1 a; have hb := hH.1 b
  have hθ : ang χ = Real.pi / 6 := by have := ang_mul χ; rw [h4] at this; push_cast at this; linarith
  have x2 : Real.cos (ang χ) ^ 2 = 3 / 4 := by rw [hθ, Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have x0 : 0 < Real.cos (ang χ) := (FANRAD.ang_range (χ := χ) hω hM).2
  have x1 := Real.cos_le_one (ang χ)
  unfold FANTIGHT.CondE
  generalize Real.cos (ang χ) = x at *
  have x3 : x ^ 3 = 3 / 4 * x := by rw [pow_succ, x2]
  rw [x2, x3] at r2
  have x4 : 0.86 < x := by nlinarith
  have k1 : H b < 2 * x * H a := by nlinarith
  have k2 : 2 * H a < 2 * x * H b := by nlinarith
  intro i
  have e : (FANPERRON.Gam M *ᵥ H) i = Gm M i a * H a + (Gm M i b * H b + Gm M i c * H c) := by
    show ∑ j, FANPERRON.Gam M i j * H j = _
    simp only [gam_eq]
    rw [S.univ, Finset.sum_insert (by simp [n1, S.ne]), Finset.sum_pair n2]
  rw [e]
  rcases S.all i with h | h | h <;> rw [h]
  · rw [Gm_ii, S.ab, S.ac]; linarith
  · rw [Gm_ii, S.bc, FANRAD.Gm_symm, S.ab, hc]; linarith
  · rw [Gm_ii, FANRAD.Gm_symm _ a, S.ac, FANRAD.Gm_symm _ b, S.bc, hc]; linarith
end A3

end PartN3g
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartNB
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The double edge, `h = 6` -/
section B3
def OBa : Finset (ℤ × ℤ × ℤ) := {(-1, 0, 0), (1, -1, 0), (0, 1, -1), (0, -1, 1), (-1, 1, 0), (1, 0, 0)}
def OBb : Finset (ℤ × ℤ × ℤ) := {(0, -1, 0), (-1, 1, -1), (-1, -1, 1), (-2, 1, 0), (1, 0, -1), (1, -2, 1), (-1, 2, -1), (-1, 0, 1), (2, -1, 0), (1, 1, -1), (1, -1, 1), (0, 1, 0)}
def OBc : Finset (ℤ × ℤ × ℤ) := {(0, 0, -1), (0, -2, 1), (-2, 2, -1), (-2, 0, 1), (2, 0, -1), (2, -2, 1), (0, 2, -1), (0, 0, 1)}

theorem r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem r2' : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)

variable {a b c : B}

theorem IsB3.nn (S : IsB3 M a b c) : a ≠ b ∧ b ≠ c := ⟨Gm_ne (by rw [S.ab]; exact one_ne_zero), Gm_ne (by rw [S.bc]; positivity)⟩

theorem IsB3.univ (S : IsB3 M a b c) : (Finset.univ : Finset B) = {a, b, c} := by ext x; simpa using S.all x

variable (S : IsB3 M a b c)
include S

theorem B3_bits : bit χ a = 1 - bit χ b ∧ bit χ c = bit χ a ∧ bit χ a ≤ 1 ∧ bit χ b ≤ 1 := by
  have h1 := bit_edge (χ := χ) (show Gm M a b ≠ 0 by rw [S.ab]; exact one_ne_zero)
  have h2 := bit_edge (χ := χ) (show Gm M b c ≠ 0 by rw [S.bc]; positivity)
  have := bit_le χ a; have := bit_le χ b; have := bit_le χ c
  omega

theorem B3_sum (i : B) : ∑ j, Gm M i j • ω j = Gm M i a • ω a + (Gm M i b • ω b + Gm M i c • ω c) := by
  obtain ⟨n1, n2⟩ := S.nn
  rw [S.univ, Finset.sum_insert (by simp [n1, S.ne]), Finset.sum_pair n2]

include hω in
theorem B3_ref (i : B) : (i = a → ∀ x, ϱ (cs.simple i) (cb3 (ω a) (ω b) (√2 • ω c) x) = cb3 (ω a) (ω b) (√2 • ω c) (-x.1, x.1 + x.2.1, x.2.2)) ∧
    (i = b → ∀ x, ϱ (cs.simple i) (cb3 (ω a) (ω b) (√2 • ω c) x) = cb3 (ω a) (ω b) (√2 • ω c) (x.1 + x.2.1, -x.2.1, x.2.1 + x.2.2)) ∧
    (i = c → ∀ x, ϱ (cs.simple i) (cb3 (ω a) (ω b) (√2 • ω c) x) = cb3 (ω a) (ω b) (√2 • ω c) (x.1, x.2.1 + 2 * x.2.2, -x.2.2)) := by
  obtain ⟨n1, n2⟩ := S.nn
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl x <;> unfold cb3 <;> simp only [map_add, map_smul]
  · rw [ref_eq hω, B3_sum S, Gm_ii, S.ab, S.ac, ref_ne hω n1.symm, ref_ne hω S.ne.symm]; push_cast; module
  · rw [ref_eq hω, B3_sum S, Gm_ii, S.bc, FANRAD.Gm_symm, S.ab, ref_ne hω n1, ref_ne hω n2.symm]; push_cast; module
  · rw [ref_eq hω, B3_sum S, Gm_ii, FANRAD.Gm_symm _ a, S.ac, FANRAD.Gm_symm _ b, S.bc, ref_ne hω S.ne, ref_ne hω n2]
    have e : √2 • (-ω i + ((0 : ℝ) • ω a + (√2 • ω b + (0 : ℝ) • ω i))) = (2 : ℝ) • ω b - √2 • ω i := by
      rw [zero_smul, zero_smul, zero_add, add_zero, smul_add, smul_smul, r2, smul_neg]; abel
    rw [e]; push_cast; module

include hω in
theorem B3_pr (x : ℤ × ℤ × ℤ) : ⟪simpleRoot a, cb3 (ω a) (ω b) (√2 • ω c) x⟫ = x.1 ∧ ⟪simpleRoot b, cb3 (ω a) (ω b) (√2 • ω c) x⟫ = x.2.1 ∧ ⟪simpleRoot c, cb3 (ω a) (ω b) (√2 • ω c) x⟫ = x.2.2 * √2 := by
  obtain ⟨n1, n2⟩ := S.nn
  unfold cb3
  simp only [map_add, map_smul, smul_eq_mul, pr_wt hω]
  refine ⟨?_, ?_, ?_⟩ <;> simp [n1, n2, n1.symm, n2.symm, S.ne, S.ne.symm]

include hω in
theorem B3_pos (x : ℤ × ℤ × ℤ) (t : ℝ) (ht : 0 < t) : (0 ≤ ⟪simpleRoot a, t • cb3 (ω a) (ω b) (√2 • ω c) x⟫ → 0 ≤ x.1) ∧ (0 ≤ ⟪simpleRoot b, t • cb3 (ω a) (ω b) (√2 • ω c) x⟫ → 0 ≤ x.2.1) ∧
    (0 ≤ ⟪simpleRoot c, t • cb3 (ω a) (ω b) (√2 • ω c) x⟫ → 0 ≤ x.2.2) := by
  obtain ⟨p1, p2, p3⟩ := B3_pr (M := M) hω S x
  simp only [map_smul, smul_eq_mul]
  rw [p1, p2, p3]
  have s2 : 0 < √2 := by positivity
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact_mod_cast nonneg_of_mul_nonneg_right h ht
  · exact_mod_cast nonneg_of_mul_nonneg_right h ht
  · exact_mod_cast nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right h ht) s2

include hω in
theorem B3_cl (t : ℝ) (i : B) : ∃ r : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ), (∀ x, ϱ (cs.simple i) (t • cb3 (ω a) (ω b) (√2 • ω c) x) = t • cb3 (ω a) (ω b) (√2 • ω c) (r x)) ∧ (∀ x ∈ OBa, r x ∈ OBa) ∧ (∀ x ∈ OBb, r x ∈ OBb) ∧ ∀ x ∈ OBc, r x ∈ OBc := by
  obtain ⟨h1, h2, h3⟩ := B3_ref (cs := cs) hω S i
  rcases S.all i with h | h | h
  · exact ⟨_, fun x => by rw [map_smul, h1 h], by decide, by decide, by decide⟩
  · exact ⟨_, fun x => by rw [map_smul, h2 h], by decide, by decide, by decide⟩
  · exact ⟨_, fun x => by rw [map_smul, h3 h], by decide, by decide, by decide⟩

omit S in
theorem B3_w : ω a = (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0) ∧ ω b = (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0) ∧ ω c = (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1) := by
  unfold cb3; simp only [Int.cast_one, Int.cast_zero, zero_smul, one_smul, add_zero, zero_add, smul_smul, r2']; simp

include hω in
theorem B3_orb {x : ℤ × ℤ × ℤ} : (x ∈ OBa → ∃ g : W, cb3 (ω a) (ω b) (√2 • ω c) x = ϱ g (ω a)) ∧ (x ∈ OBb → ∃ g : W, cb3 (ω a) (ω b) (√2 • ω c) x = ϱ g (ω b)) ∧
    (x ∈ OBc → ∃ g : W, cb3 (ω a) (ω b) (√2 • ω c) x = √2 • ϱ g (ω c)) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  have hd : ∀ (t : ℝ) (x : ℤ × ℤ × ℤ), 0 < t → (∀ k, 0 ≤ ⟪simpleRoot k, t • cb3 (ω a) (ω b) (√2 • ω c) x⟫) → 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 := fun t x ht h => by
    obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x t ht
    exact ⟨p1 (h a), p2 (h b), p3 (h c)⟩
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨g, h⟩ := mdl_orb (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) w1 (fun i => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S 1 i; exact ⟨r, h0, h1⟩)
      (fun x h1 h2 => (by decide : ∀ x ∈ OBa, (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2) → x = (1, 0, 0)) x h1 (hd 1 x one_pos h2)) hx
    exact ⟨g, by rw [← h, one_smul]⟩
  · obtain ⟨g, h⟩ := mdl_orb (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) w2 (fun i => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S 1 i; exact ⟨r, h0, h2⟩)
      (fun x h1 h2 => (by decide : ∀ x ∈ OBb, (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2) → x = (0, 1, 0)) x h1 (hd 1 x one_pos h2)) hx
    exact ⟨g, by rw [← h, one_smul]⟩
  · obtain ⟨g, h⟩ := mdl_orb (cs := cs) hω (f := fun x => (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) x) w3 (fun i => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (√2)⁻¹ i; exact ⟨r, h0, h3⟩)
      (fun x h1 h2 => (by decide : ∀ x ∈ OBc, (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2) → x = (0, 0, 1)) x h1 (hd _ x (by positivity) h2)) hx
    exact ⟨g, by rw [← h, smul_smul, mul_comm, r2', one_smul]⟩

variable {H : B → ℝ}

include hω in
/-- the costs of the vectors with one, two and three entries -/
theorem B3_cost {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g : W) (m : ℤ) {x : ℤ × ℤ × ℤ} : (x ∈ OBa → L (zL χ m (ϱ g (cb3 (ω a) (ω b) (√2 • ω c) x))) ≤ H a) ∧
    (x ∈ OBb → L (zL χ m (ϱ g (cb3 (ω a) (ω b) (√2 • ω c) x))) ≤ H b) ∧ (x ∈ OBc → L (zL χ m (ϱ g (cb3 (ω a) (ω b) (√2 • ω c) x))) ≤ √2 * H c) := by
  obtain ⟨o1, o2, o3⟩ := B3_orb (cs := cs) hω S (x := x)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, e⟩ := o1 h; rw [e, ← F16.Glue.geometricRepresentation_mul_apply]; exact hL _ _ _
  · obtain ⟨w, e⟩ := o2 h; rw [e, ← F16.Glue.geometricRepresentation_mul_apply]; exact hL _ _ _
  · obtain ⟨w, e⟩ := o3 h; rw [e, map_smul, map_smul, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hL _ _ _) (by positivity)

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) (hH : IsHeight cs ω N H)
  (h6 : χ.order = 6) (hV : (0.8476 ≤ FANTIGHT.vs (ang χ) 1 ∧ 0.5664 ≤ FANTIGHT.vs (ang χ) 2 ∧ 0.198 ≤ FANTIGHT.vs (ang χ) 3) ∧ 0 < H a ∧ 1.6 * H a < H b ∧ H b < 1.7 * H a ∧ 1.86 * H a < √2 * H c ∧ √2 * H c < 1.97 * H a)

include hω in
/-- the vector of the place `(t + 4, a)` -/
theorem B3_S4e {t : ℕ} (ht : bit χ a = t % 2) : lv cs χ ω (t + 4, a) = ϱ (xw cs χ t) (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, -1)) := by
  obtain ⟨n1, n2⟩ := S.nn
  obtain ⟨c1, c2, c3, c4⟩ := B3_bits (χ := χ) S
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨w1, w2, w3⟩ := cb3_w (ω a) (ω b) (√2 • ω c)
  have hs : ϱ (cs.simple c) (√2 • ω c) = (2 : ℝ) • ω b - √2 • ω c := by
    conv_lhs => rw [w3, (R c).2.2 rfl]
    unfold cb3; norm_num; module
  have e1 : ϱ (cs.simple a) (ω a) = ω b - ω a := by
    conv_lhs => rw [w1, (R a).1 rfl]
    unfold cb3; norm_num; abel
  have e2 : ϱ (cs.simple b) (ω b) = ω a - ω b + √2 • ω c := by
    conv_lhs => rw [w2, (R b).2.1 rfl]
    unfold cb3; norm_num; abel
  rw [show t + 4 = t + 1 + 1 + 2 by ring, lvt hω (by omega), e1, VIII93U.xw_succ, VIII93U.xw_succ]
  congr 1
  rw [map_sub, cl_wt hω (q := t + 1) (i := b) (by omega), VIII93U.cl_ne cs χ hω (i := a) (l := t + 1) (by omega), e2, map_sub, map_add, map_sub, cl_wt hω (q := t) (i := a) (by omega),
    VIII93U.cl_ne cs χ hω (i := b) (l := t) (by omega), map_smul, cl_wt hω (q := t) (i := c) (by omega), ← map_smul (ϱ (cs.simple c)), hs]
  unfold cb3; push_cast; module

include hω in
theorem B3_S4z {t : ℕ} (ht : bit χ a = t % 2) : ⟪rt cs χ (t, a), lv cs χ ω (t + 4, a)⟫ = 0 := by
  rw [B3_S4e hω S ht]; show ⟪ϱ (xw cs χ t) (simpleRoot a), _⟫ = 0
  rw [F16.Glue.geometricForm_geometricRepresentation, (B3_pr (M := M) hω S _).1]; norm_num

include hω hM hk h6 in
/-- the two rays of the node `a` for orthogonal vectors at the angle `4`: a common cone -/
theorem B3_S4 (n : ℤ) (g : W) : Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (4 : ℕ)) (ϱ g (cb3 (ω a) (ω b) (√2 • ω c) (-1, 1, 0)))) := by
  obtain ⟨n1, n2⟩ := S.nn
  obtain ⟨c1, c2, c3, c4⟩ := B3_bits (χ := χ) S
  have R := fun x => B3_ref (cs := cs) hω S x
  have ht : bit χ a = bit χ a % 2 := by omega
  have h1 := comp_pl hω hM hk (p := bit χ a) (r := 4) (i := a) (j := a) (by omega) (by omega) (by omega) (B3_S4z hω S ht) n (g * (cs.simple b * cs.simple c) * (xw cs χ (bit χ a))⁻¹)
  rw [B3_S4e hω S ht, gu, show lv cs χ ω (bit χ a, a) = ϱ (xw cs χ (bit χ a)) (ω a) from rfl, gu, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ref_ne hω S.ne, ref_ne hω n1,
    F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, (R c).2.2 rfl, (R b).2.1 rfl] at h1
  exact h1

omit S in
theorem zL_mid (m : ℤ) (v : B →₀ ℝ) : zL χ (m + 2) v + zL χ (m - 2) v = (2 * Real.cos (2 * ang χ)) • zL χ m v := by
  rw [zL_apply, zL_apply, zL_apply]
  push_cast
  rw [show ((m : ℝ) + 2) * ang χ = m * ang χ + 2 * ang χ by ring, show ((m : ℝ) - 2) * ang χ = m * ang χ - 2 * ang χ by ring, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  refine Prod.ext ?_ ?_
  · show _ • v + _ • v = _ • _ • v
    module
  · show _ • v + _ • v = _ • _ • v
    module

include hω h6 hV in
/-- (5.3): two orthogonal vectors with two equal places at the angle `4` are not both tight -/
theorem B3_53 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g : W) (t1 : L (zL χ n (ϱ g (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b)
    (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g (cb3 (ω a) (ω b) (√2 • ω c) (2, -1, 0)))) = H b) : False := by
  set u := ϱ g (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) with hu
  set v := ϱ g (cb3 (ω a) (ω b) (√2 • ω c) (-1, 1, 0)) with hv
  have e1 : ϱ g (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) = u + v := by rw [hu, hv, ← map_add]; congr 1; unfold cb3; push_cast; module
  have e2 : ϱ g (cb3 (ω a) (ω b) (√2 • ω c) (2, -1, 0)) = u - v := by rw [hu, hv, ← map_sub]; congr 1; unfold cb3; push_cast; module
  have bu : ∀ m, L (zL χ m u) ≤ H a := fun m => (B3_cost hω S hL g m).1 (by decide)
  have bv : ∀ m, L (zL χ m v) ≤ H a := fun m => (B3_cost hω S hL g m).1 (by decide)
  have hθ : 2 * ang χ = Real.pi / 4 := by have := ang_mul χ; rw [h6] at this; push_cast at this; linarith
  have r1 := congrArg L (zL_mid (χ := χ) (n + 2) u)
  have r3 := congrArg L (zL_mid (χ := χ) (n - 2) v)
  have r4 : zL χ (n + (4 : ℕ)) v = zL χ (n - 2 - 2) (-v) := by
    rw [← zL_add_L, h6]; congr 2; push_cast; ring
  rw [e1, map_add, map_add] at t1
  rw [e2, map_sub, map_sub, r4, map_neg, map_neg] at t2
  rw [hθ, Real.cos_pi_div_four, map_add, map_smul, smul_eq_mul, show n + 2 + 2 = n + ((4 : ℕ) : ℤ) by push_cast; ring, add_sub_cancel_right] at r1
  rw [hθ, Real.cos_pi_div_four, map_add, map_smul, smul_eq_mul, sub_add_cancel] at r3
  have s1 := bu (n + 2); have s2 := bv (n - 2)
  have s3 : √2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s4 : 0 < √2 := by positivity
  have m1 := mul_le_mul_of_nonneg_left s1 s4.le
  have m2 := mul_le_mul_of_nonneg_left s2 s4.le
  have m3 := mul_lt_mul_of_pos_right s3 hV.2.1
  have h1 := hV.2.2.1
  have h0 := hV.2.1
  have a1 : L (zL χ (n + (4 : ℕ)) u) + L (zL χ n u) ≤ 1.42 * H a := by rw [r1]; linarith
  have a3 : L (zL χ n v) + L (zL χ (n - 2 - 2) v) ≤ 1.42 * H a := by rw [r3]; linarith
  rw [sub_neg_eq_add] at t2
  have b1 : L (zL χ n u) + L (zL χ n v) = H b := t1
  have b2 : L (zL χ (n + (4 : ℕ)) u) + L (zL χ (n - 2 - 2) v) = H b := t2
  clear r1 r3 t1 t2 m1 m2 m3
  generalize L (zL χ n u) = x1 at *
  generalize L (zL χ n v) = x2 at *
  generalize L (zL χ (n + (4 : ℕ)) u) = x3 at *
  generalize L (zL χ (n - 2 - 2) v) = x4 at *
  linarith

include hω hM hk hN hH S h6 hV in
theorem B3_aa3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBa) (x0 := (1, 0, 0)) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h1⟩) a g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n1.symm)
  have qc : 0 ≤ x.2.2 := p3 (hdom c S.ne.symm)
  have hl : x = (-1, 0, 0) ∨ x = (-1, 1, 0) ∨ x = (1, 0, 0) := (by decide : ∀ x ∈ OBa, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (-1, 0, 0) ∨ x = (-1, 1, 0) ∨ x = (1, 0, 0)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl | rfl
  · rw [show (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (-1, 0, 0) = -ω a by
      conv_rhs => rw [w1]
      rw [← smul_neg]; congr 1; unfold cb3; norm_num] at t2
    exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · have e : (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (-1, 1, 0) = ϱ (cs.simple a) (ω a) := by
      conv_rhs => rw [w1, map_smul, (R a).1 rfl]
      norm_num
    rw [e]; exact C3 hω hM hk (by omega) (by omega) n g₁
  · rw [← w1] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hH S h6 hV in
/-- two adjacent nodes, one element of `W`, the angle `3`: not both tight -/
theorem B3_rev_ab {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g₁ : W) (t1 : L (zL χ n (ϱ g₁ (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (ω b))) = H b) : False := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  rw [w2] at t2
  have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by
    conv_rhs => rw [← t1, w1, one_smul]
  have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by rw [← t2, one_smul]
  have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 0)) := by
    rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
  have T := T_rev hω hM (a := 2) (a' := 2) 3 2 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
    (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
  obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
  have m1 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ H a by linarith)
  have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
  linarith

include hω hM hk hN hH S h6 hV in
theorem B3_ab3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBb) (x0 := (0, 1, 0)) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h2⟩) a g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n1.symm)
  have qc : 0 ≤ x.2.2 := p3 (hdom c S.ne.symm)
  have hl : x = (-2, 1, 0) ∨ x = (-1, 0, 1) ∨ x = (0, 1, 0) := (by decide : ∀ x ∈ OBb, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (-2, 1, 0) ∨ x = (-1, 0, 1) ∨ x = (0, 1, 0)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by
      conv_rhs => rw [← t1, w1, one_smul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 1, 0)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 1, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-1, 1, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 2 1 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H a by linarith)
    have m2 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ H b by linarith)
    linarith
  · have e : (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (-1, 0, 1) = ϱ (cs.simple a) (ϱ (cs.simple b) (ω b)) := by
      conv_rhs => rw [w2, map_smul, (R b).2.1 rfl, map_smul, (R a).1 rfl]
      norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2
  · rw [← w2] at t2; exact absurd (B3_rev_ab hω hM S hH h6 hV hL n g₁ t1 t2) id

include hω hM hk hN hH S h6 hV in
theorem B3_ac3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) = H c) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBc) (x0 := (0, 0, 1)) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (√2)⁻¹ l; exact ⟨r, h0, h3⟩) a g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (√2)⁻¹ (by positivity)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n1.symm)
  have qc : 0 ≤ x.2.2 := p3 (hdom c S.ne.symm)
  have hl : x = (-2, 0, 1) ∨ x = (0, 0, 1) := (by decide : ∀ x ∈ OBc, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (-2, 0, 1) ∨ x = (0, 0, 1)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by
      conv_rhs => rw [← t1, w1, one_smul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 0, 1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 0, 1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-1, 0, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 2 1 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 2 * (H b)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H a by linarith)
    have m2 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ √2 * H c by linarith)
    linarith
  · rw [← w3]; exact C3' hω hM hk (by omega) S.ne (by omega) n g₁

include hω hM hH S h6 hV in
/-- two adjacent nodes, one element of `W`, the angle `3`: not both tight -/
theorem B3_rev_ba {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g₁ : W) (t1 : L (zL χ n (ϱ g₁ (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (ω a))) = H a) : False := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  rw [w1] at t2
  have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
    conv_rhs => rw [← t1, w2, one_smul]
  have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by rw [← t2, one_smul]
  have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-1, 1, 0)) := by
    rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
  have T := T_rev hω hM (a := 2) (a' := 2) 2 3 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).1 (by decide))
    (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
  obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
  have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
  have m2 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ H a by linarith)
  linarith

include hω hM hk hN hH S h6 hV in
theorem B3_ba3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBa) (x0 := (1, 0, 0)) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h1⟩) b g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a n1)
  have qc : 0 ≤ x.2.2 := p3 (hdom c n2.symm)
  have hl : x = (1, -1, 0) ∨ x = (0, -1, 1) ∨ x = (1, 0, 0) := (by decide : ∀ x ∈ OBa, 0 ≤ x.1 → 0 ≤ x.2.2 → x = (1, -1, 0) ∨ x = (0, -1, 1) ∨ x = (1, 0, 0)) x hx qa qc
  clear hx hdom p1 p2 p3 qa qc
  rcases hl with rfl | rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 0)))) = H a := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 1 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H a by linarith)
    linarith
  · have e : (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 1) = ϱ (cs.simple b) (ϱ (cs.simple a) (ω a)) := by
      conv_rhs => rw [w1, map_smul, (R a).1 rfl, map_smul, (R b).2.1 rfl]
      norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2
  · rw [← w1] at t2; exact absurd (B3_rev_ba hω hM S hH h6 hV hL n g₁ t1 t2) id

include hω hM hk hN hH S h6 hV in
theorem B3_bb3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBb) (x0 := (0, 1, 0)) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h2⟩) b g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a n1)
  have qc : 0 ≤ x.2.2 := p3 (hdom c n2.symm)
  have hl : x = (0, -1, 0) ∨ x = (1, -2, 1) ∨ x = (2, -1, 0) ∨ x = (1, -1, 1) ∨ x = (0, 1, 0) := (by decide : ∀ x ∈ OBb, 0 ≤ x.1 → 0 ≤ x.2.2 → x = (0, -1, 0) ∨ x = (1, -2, 1) ∨ x = (2, -1, 0) ∨ x = (1, -1, 1) ∨ x = (0, 1, 0)) x hx qa qc
  clear hx hdom p1 p2 p3 qa qc
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 0) = -ω b by
      conv_rhs => rw [w2]
      rw [← smul_neg]; congr 1; unfold cb3; norm_num] at t2
    exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -2, 1)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -2, 1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 1 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H b)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    linarith
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (2, -1, 0)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (2, -1, 0)) = (4 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 1 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 4 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    linarith
  · have e : (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 1) = ϱ (cs.simple b) (ω b) := by
      conv_rhs => rw [w2, map_smul, (R b).2.1 rfl]
      norm_num
    rw [e]; exact C3 hω hM hk (by omega) (by omega) n g₁
  · rw [← w2] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hH S h6 hV in
/-- two adjacent nodes, one element of `W`, the angle `3`: not both tight -/
theorem B3_rev_bc {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g₁ : W) (t1 : L (zL χ n (ϱ g₁ (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (ω c))) = H c) : False := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  rw [w3] at t2
  have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
    conv_rhs => rw [← t1, w2, one_smul]
  have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
    have := congrArg (fun z => √2 * z) t2
    rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
  have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, -1)) := by
    rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
  have T := T_rev hω hM (a := 2) (a' := 2) 3 2 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
    (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
  obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
  have m1 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ H b by linarith)
  have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
  linarith

include hω hM hk hN hH S h6 hV in
theorem B3_bc3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) = H c) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBc) (x0 := (0, 0, 1)) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (√2)⁻¹ l; exact ⟨r, h0, h3⟩) b g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (√2)⁻¹ (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a n1)
  have qc : 0 ≤ x.2.2 := p3 (hdom c n2.symm)
  have hl : x = (0, -2, 1) ∨ x = (2, -2, 1) ∨ x = (0, 0, 1) := (by decide : ∀ x ∈ OBc, 0 ≤ x.1 → 0 ≤ x.2.2 → x = (0, -2, 1) ∨ x = (2, -2, 1) ∨ x = (0, 0, 1)) x hx qa qc
  clear hx hdom p1 p2 p3 qa qc
  rcases hl with rfl | rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -2, 1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -2, 1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 2 1 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ √2 * H c by linarith)
    linarith
  · have e : (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) (2, -2, 1) = ϱ (cs.simple b) (ϱ (cs.simple c) (ω c)) := by
      conv_rhs => rw [w3, map_smul, (R c).2.2 rfl, map_smul, (R b).2.1 rfl]
      norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2
  · rw [← w3] at t2; exact absurd (B3_rev_bc hω hM S hH h6 hV hL n g₁ t1 t2) id

include hω hM hk hN hH S h6 hV in
theorem B3_ca3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω c))) = H c) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω c))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBa) (x0 := (1, 0, 0)) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h1⟩) c g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a S.ne)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n2)
  have hl : x = (0, 1, -1) ∨ x = (1, 0, 0) := (by decide : ∀ x ∈ OBa, 0 ≤ x.1 → 0 ≤ x.2.1 → x = (0, 1, -1) ∨ x = (1, 0, 0)) x hx qa qb
  clear hx hdom p1 p2 p3 qa qb
  rcases hl with rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, -1)))) = H a := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, -1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 1 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).1 (by decide))
      (C := 2 * (H b)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H a by linarith)
    linarith
  · rw [← w1]; exact C3' hω hM hk (by omega) S.ne.symm (by omega) n g₁

include hω hM hH S h6 hV in
/-- two adjacent nodes, one element of `W`, the angle `3`: not both tight -/
theorem B3_rev_cb {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g₁ : W) (t1 : L (zL χ n (ϱ g₁ (ω c))) = H c) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (ω b))) = H b) : False := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  rw [w2] at t2
  have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
    rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
  have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by rw [← t2, one_smul]
  have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 1)) := by
    rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
  have T := T_rev hω hM (a := 2) (a' := 2) 2 3 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
    (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
  obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
  have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
  have m2 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ H b by linarith)
  linarith

include hω hM hk hN hH S h6 hV in
theorem B3_cb3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω c))) = H c) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω c))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBb) (x0 := (0, 1, 0)) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h2⟩) c g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a S.ne)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n2)
  have hl : x = (1, 0, -1) ∨ x = (1, 1, -1) ∨ x = (0, 1, 0) := (by decide : ∀ x ∈ OBb, 0 ≤ x.1 → 0 ≤ x.2.1 → x = (1, 0, -1) ∨ x = (1, 1, -1) ∨ x = (0, 1, 0)) x hx qa qb
  clear hx hdom p1 p2 p3 qa qb
  rcases hl with rfl | rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, -1)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, -1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 1 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    linarith
  · have e : (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (1, 1, -1) = ϱ (cs.simple c) (ϱ (cs.simple b) (ω b)) := by
      conv_rhs => rw [w2, map_smul, (R b).2.1 rfl, map_smul, (R c).2.2 rfl]
      norm_num
    rw [e] at t2 ⊢; exact P3 hω hM hk hN hH (by omega) (by omega) hL n g₁ t1 t2
  · rw [← w2] at t2; exact absurd (B3_rev_cb hω hM S hH h6 hV hL n g₁ t1 t2) id

include hω hM hk hN hH S h6 hV in
theorem B3_cc3 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω c))) = H c) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) = H c) :
    Common cs χ ω k (zL χ n (ϱ g (ω c))) (zL χ (n + (3 : ℕ)) (ϱ g' (ω c))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBc) (x0 := (0, 0, 1)) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (√2)⁻¹ l; exact ⟨r, h0, h3⟩) c g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (√2)⁻¹ (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a S.ne)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n2)
  have hl : x = (0, 0, -1) ∨ x = (2, 0, -1) ∨ x = (0, 2, -1) ∨ x = (0, 0, 1) := (by decide : ∀ x ∈ OBc, 0 ≤ x.1 → 0 ≤ x.2.1 → x = (0, 0, -1) ∨ x = (2, 0, -1) ∨ x = (0, 2, -1) ∨ x = (0, 0, 1)) x hx qa qb
  clear hx hdom p1 p2 p3 qa qb
  rcases hl with rfl | rfl | rfl | rfl
  · rw [show (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) (0, 0, -1) = -ω c by
      conv_rhs => rw [w3]
      rw [← smul_neg]; congr 1; unfold cb3; norm_num] at t2
    exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (3 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (2, 0, -1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (2, 0, -1)) = (4 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 1 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 4 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    linarith
  · have e : (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) (0, 2, -1) = ϱ (cs.simple c) (ω c) := by
      conv_rhs => rw [w3, map_smul, (R c).2.2 rfl]
      norm_num
    rw [e]; exact C3 hω hM hk (by omega) (by omega) n g₁
  · rw [← w3] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hk hN hH S h6 hV in
theorem B3_aa4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (4 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBa) (x0 := (1, 0, 0)) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h1⟩) a g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n1.symm)
  have qc : 0 ≤ x.2.2 := p3 (hdom c S.ne.symm)
  have hl : x = (-1, 0, 0) ∨ x = (-1, 1, 0) ∨ x = (1, 0, 0) := (by decide : ∀ x ∈ OBa, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (-1, 0, 0) ∨ x = (-1, 1, 0) ∨ x = (1, 0, 0)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl | rfl
  · rw [show (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (-1, 0, 0) = -ω a by
      conv_rhs => rw [w1]
      rw [← smul_neg]; congr 1; unfold cb3; norm_num] at t2
    exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · rw [one_smul]; exact B3_S4 hω hM S hk h6 n g₁
  · rw [← w1] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hk hN hH S h6 hV in
theorem B3_ab4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω a))) (zL χ (n + (4 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBb) (x0 := (0, 1, 0)) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h2⟩) a g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n1.symm)
  have qc : 0 ≤ x.2.2 := p3 (hdom c S.ne.symm)
  have hl : x = (-2, 1, 0) ∨ x = (-1, 0, 1) ∨ x = (0, 1, 0) := (by decide : ∀ x ∈ OBb, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (-2, 1, 0) ∨ x = (-1, 0, 1) ∨ x = (0, 1, 0)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by
      conv_rhs => rw [← t1, w1, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 1, 0)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 1, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-1, 1, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 3 1 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ H a by linarith)
    have m2 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ H b by linarith)
    linarith
  · have e : (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (-1, 0, 1) = ϱ (cs.simple a) (ϱ (cs.simple b) (ω b)) := by
      conv_rhs => rw [w2, map_smul, (R b).2.1 rfl, map_smul, (R a).1 rfl]
      norm_num
    rw [e]; exact L4 hω hM hk (by omega) (by omega) n g₁
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by
      conv_rhs => rw [← t1, w1, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
    have T := T_rev hω hM (a := 2) (a' := 2) 3 1 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ H a by linarith)
    have m2 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ H b by linarith)
    linarith

include hω hM hk hN hH S h6 hV in
theorem B3_ac4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω a))) = H a) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω c))) = H c) :
    False := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBc) (x0 := (0, 0, 1)) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (√2)⁻¹ l; exact ⟨r, h0, h3⟩) a g g'
  rw [e1] at t1
  rw [e2] at t2
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (√2)⁻¹ (by positivity)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n1.symm)
  have qc : 0 ≤ x.2.2 := p3 (hdom c S.ne.symm)
  have hl : x = (-2, 0, 1) ∨ x = (0, 0, 1) := (by decide : ∀ x ∈ OBc, 0 ≤ x.2.1 → 0 ≤ x.2.2 → x = (-2, 0, 1) ∨ x = (0, 0, 1)) x hx qb qc
  clear hx hdom p1 p2 p3 qb qc
  rcases hl with rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by
      conv_rhs => rw [← t1, w1, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 0, 1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) + (1 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 0, 1)) = (1 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 1) 2 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 1 * (√2 * H c)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.2 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H a by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    linarith
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by
      conv_rhs => rw [← t1, w1, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) - (1 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) = (1 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (2, 0, -1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
    have T := T_rev hω hM (a := 2) (a' := 1) 2 2 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 1 * (√2 * H c)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.2 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H a by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    linarith

include hω hM hk hN hH S h6 hV in
theorem B3_ba4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω a))) = H a) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (4 : ℕ)) (ϱ g' (ω a))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBa) (x0 := (1, 0, 0)) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h1⟩) b g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a n1)
  have qc : 0 ≤ x.2.2 := p3 (hdom c n2.symm)
  have hl : x = (1, -1, 0) ∨ x = (0, -1, 1) ∨ x = (1, 0, 0) := (by decide : ∀ x ∈ OBa, 0 ≤ x.1 → 0 ≤ x.2.2 → x = (1, -1, 0) ∨ x = (0, -1, 1) ∨ x = (1, 0, 0)) x hx qa qc
  clear hx hdom p1 p2 p3 qa qc
  rcases hl with rfl | rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 0)))) = H a := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 1 3 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ H a by linarith)
    linarith
  · have e : (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 1) = ϱ (cs.simple b) (ϱ (cs.simple a) (ω a)) := by
      conv_rhs => rw [w1, map_smul, (R a).1 rfl, map_smul, (R b).2.1 rfl]
      norm_num
    rw [e]; exact L4 hω hM hk (by omega) (by omega) n g₁
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-1, 1, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
    have T := T_rev hω hM (a := 2) (a' := 2) 1 3 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ H a by linarith)
    linarith

include hω hM hk hN hH S h6 hV in
theorem B3_bb4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω b))) = H b) :
    False := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBb) (x0 := (0, 1, 0)) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h2⟩) b g g'
  rw [e1] at t1
  rw [e2] at t2
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a n1)
  have qc : 0 ≤ x.2.2 := p3 (hdom c n2.symm)
  have hl : x = (0, -1, 0) ∨ x = (1, -2, 1) ∨ x = (2, -1, 0) ∨ x = (1, -1, 1) ∨ x = (0, 1, 0) := (by decide : ∀ x ∈ OBb, 0 ≤ x.1 → 0 ≤ x.2.2 → x = (0, -1, 0) ∨ x = (1, -2, 1) ∨ x = (2, -1, 0) ∨ x = (1, -1, 1) ∨ x = (0, 1, 0)) x hx qa qc
  clear hx hdom p1 p2 p3 qa qc
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 0) = -ω b by
      conv_rhs => rw [w2]
      rw [← smul_neg]; congr 1; unfold cb3; norm_num] at t2
    exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -2, 1)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -2, 1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 2 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H b)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    linarith
  · rw [one_smul] at t2; rw [w2, one_smul] at t1; exact absurd (B3_53 hω S h6 hV hL n g₁ t1 t2) id
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 1)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, -1, 1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-1, 2, -1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
    have T := T_rev hω hM (a := 2) (a' := 2) 2 2 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H b)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    linarith
  · rw [← w2] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hk hN hH S h6 hV in
theorem B3_bc4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω b))) = H b) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω c))) = H c) :
    Common cs χ ω k (zL χ n (ϱ g (ω b))) (zL χ (n + (4 : ℕ)) (ϱ g' (ω c))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBc) (x0 := (0, 0, 1)) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (√2)⁻¹ l; exact ⟨r, h0, h3⟩) b g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (√2)⁻¹ (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a n1)
  have qc : 0 ≤ x.2.2 := p3 (hdom c n2.symm)
  have hl : x = (0, -2, 1) ∨ x = (2, -2, 1) ∨ x = (0, 0, 1) := (by decide : ∀ x ∈ OBc, 0 ≤ x.1 → 0 ≤ x.2.2 → x = (0, -2, 1) ∨ x = (2, -2, 1) ∨ x = (0, 0, 1)) x hx qa qc
  clear hx hdom p1 p2 p3 qa qc
  rcases hl with rfl | rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -2, 1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -2, 1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 2 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    linarith
  · have e : (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) (2, -2, 1) = ϱ (cs.simple b) (ϱ (cs.simple c) (ω c)) := by
      conv_rhs => rw [w3, map_smul, (R c).2.2 rfl, map_smul, (R b).2.1 rfl]
      norm_num
    rw [e]; exact L4 hω hM hk (by omega) (by omega) n g₁
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by
      conv_rhs => rw [← t1, w2, one_smul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, -1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
    have T := T_rev hω hM (a := 2) (a' := 2) 2 2 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    linarith

include hω hM hk hN hH S h6 hV in
theorem B3_ca4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω c))) = H c) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω a))) = H a) :
    False := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBa) (x0 := (1, 0, 0)) (by decide) w1 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h1⟩) c g g'
  rw [e1] at t1
  rw [e2] at t2
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a S.ne)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n2)
  have hl : x = (0, 1, -1) ∨ x = (1, 0, 0) := (by decide : ∀ x ∈ OBa, 0 ≤ x.1 → 0 ≤ x.2.1 → x = (0, 1, -1) ∨ x = (1, 0, 0)) x hx qa qb
  clear hx hdom p1 p2 p3 qa qb
  rcases hl with rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, -1)))) = H a := by rw [← t2, one_smul]
    have e : (1 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, -1)) = (1 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 2, -1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 1) (a' := 2) 2 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).1 (by decide))
      (C := 1 * (√2 * H c)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.2 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H a by linarith)
    linarith
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)))) = H a := by rw [← t2, one_smul]
    have e : (1 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) = (1 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (-2, 0, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
    have T := T_rev hω hM (a := 1) (a' := 2) 2 2 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).1 (by decide))
      (C := 1 * (√2 * H c)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).2.2 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H a by linarith)
    linarith

include hω hM hk hN hH S h6 hV in
theorem B3_cb4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω c))) = H c) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω b))) = H b) :
    Common cs χ ω k (zL χ n (ϱ g (ω c))) (zL χ (n + (4 : ℕ)) (ϱ g' (ω b))) := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBb) (x0 := (0, 1, 0)) (by decide) w2 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (1 : ℝ) l; exact ⟨r, h0, h2⟩) c g g'
  rw [e1] at t1 ⊢
  rw [e2] at t2 ⊢
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (1 : ℝ) (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a S.ne)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n2)
  have hl : x = (1, 0, -1) ∨ x = (1, 1, -1) ∨ x = (0, 1, 0) := (by decide : ∀ x ∈ OBb, 0 ≤ x.1 → 0 ≤ x.2.1 → x = (1, 0, -1) ∨ x = (1, 1, -1) ∨ x = (0, 1, 0)) x hx qa qb
  clear hx hdom p1 p2 p3 qa qb
  rcases hl with rfl | rfl | rfl
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, -1)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, -1)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 2 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    linarith
  · have e : (1 : ℝ) • cb3 (ω a) (ω b) (√2 • ω c) (1, 1, -1) = ϱ (cs.simple c) (ϱ (cs.simple b) (ω b)) := by
      conv_rhs => rw [w2, map_smul, (R b).2.1 rfl, map_smul, (R c).2.2 rfl]
      norm_num
    rw [e]; exact L4 hω hM hk (by omega) (by omega) n g₁
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)))) = H b := by rw [← t2, one_smul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 1, 0)) = (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
    have T := T_rev hω hM (a := 2) (a' := 2) 2 2 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.1 (by decide))
      (C := 2 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ H b by linarith)
    linarith

include hω hM hk hN hH S h6 hV in
theorem B3_cc4 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (g g' : W) (n : ℤ) (t1 : L (zL χ n (ϱ g (ω c))) = H c) (t2 : L (zL χ (n + (4 : ℕ)) (ϱ g' (ω c))) = H c) :
    False := by
  obtain ⟨w1, w2, w3⟩ := B3_w (ω := ω) (a := a) (b := b) (c := c)
  obtain ⟨c1, c2, c3⟩ := B3_bits (χ := χ) S
  obtain ⟨n1, n2⟩ := S.nn
  have R := fun x => B3_ref (cs := cs) hω S x
  obtain ⟨g₁, x, e1, e2, hx, hdom⟩ := mdl_norm (cs := cs) hω (f := fun x => (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) x) (O := OBc) (x0 := (0, 0, 1)) (by decide) w3 (fun l => by obtain ⟨r, h0, h1, h2, h3⟩ := B3_cl (cs := cs) hω S (√2)⁻¹ l; exact ⟨r, h0, h3⟩) c g g'
  rw [e1] at t1
  rw [e2] at t2
  obtain ⟨p1, p2, p3⟩ := B3_pos (M := M) hω S x (√2)⁻¹ (by positivity)
  have qa : 0 ≤ x.1 := p1 (hdom a S.ne)
  have qb : 0 ≤ x.2.1 := p2 (hdom b n2)
  have hl : x = (0, 0, -1) ∨ x = (2, 0, -1) ∨ x = (0, 2, -1) ∨ x = (0, 0, 1) := (by decide : ∀ x ∈ OBc, 0 ≤ x.1 → 0 ≤ x.2.1 → x = (0, 0, -1) ∨ x = (2, 0, -1) ∨ x = (0, 2, -1) ∨ x = (0, 0, 1)) x hx qa qb
  clear hx hdom p1 p2 p3 qa qb
  rcases hl with rfl | rfl | rfl | rfl
  · rw [show (√2)⁻¹ • cb3 (ω a) (ω b) (√2 • ω c) (0, 0, -1) = -ω c by
      conv_rhs => rw [w3]
      rw [← smul_neg]; congr 1; unfold cb3; norm_num] at t2
    exact absurd (no_neg hω hM hH hL (by norm_num) (by omega) t1 t2) id
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (2, 0, -1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) + (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (2, 0, -1)) = (4 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (1, 0, 0)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_add]; congr 1; unfold cb3; push_cast; module
    have T := T_dir hω hM (a := 2) (a' := 2) 2 2 (by norm_num) (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 4 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    linarith
  · exfalso
    have t1' : L (zL χ n (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)))) = √2 * H c := by
      rw [← (cb3_w (ω a) (ω b) (√2 • ω c)).2.2, map_smul, map_smul, map_smul, t1, smul_eq_mul]
    have t2' : L (zL χ (n + (4 : ℕ)) (ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 2, -1)))) = √2 * H c := by
      have := congrArg (fun z => √2 * z) t2
      rw [← this, map_smul, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (√2), r2', one_mul]
    have e : (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 0, 1)) - (2 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, 2, -1)) = (4 : ℝ) • ϱ g₁ (cb3 (ω a) (ω b) (√2 • ω c) (0, -1, 1)) := by
      rw [← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_smul (ϱ g₁), ← map_sub]; congr 1; unfold cb3; push_cast; module
    have T := T_rev hω hM (a := 2) (a' := 2) 2 2 (by omega) (by norm_num) (by norm_num) t1' t2' (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide)) (fun m => (B3_cost hω S hL g₁ m).2.2 (by decide))
      (C := 4 * (H a)) (fun m => by rw [e, map_smul, map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((B3_cost hω S hL g₁ m).1 (by decide)) (by norm_num))
    obtain ⟨⟨v1, v2, v3⟩, h0, h1, h1', h2, h2'⟩ := hV
    have m1 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    have m2 := mul_le_mul_of_nonneg_right v2 (show 0 ≤ √2 * H c by linarith)
    linarith
  · rw [← w3] at t2; exact absurd (no_same hω hM hH hL (by norm_num) (by omega) t1 t2) id

include hω hM hk hN hH S h6 hV in
/-- **the pair sentence for the double edge at the angles `3` and `4`** -/
theorem B3_pair : PairAt cs χ ω k H 3 ∧ PairAt cs χ ω k H 4 := by
  constructor <;> intro L hL i j g g' n <;> rcases S.all i with h | h | h <;> rcases S.all j with h' | h' | h' <;> rw [h, h'] <;> intro t1 t2
  · exact B3_aa3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_ab3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_ac3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_ba3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_bb3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_bc3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_ca3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_cb3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_cc3 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_aa4 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact B3_ab4 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact (B3_ac4 hω hM S hk hN hH h6 hV hL g g' n t1 t2).elim
  · exact B3_ba4 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact (B3_bb4 hω hM S hk hN hH h6 hV hL g g' n t1 t2).elim
  · exact B3_bc4 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact (B3_ca4 hω hM S hk hN hH h6 hV hL g g' n t1 t2).elim
  · exact B3_cb4 hω hM S hk hN hH h6 hV hL g g' n t1 t2
  · exact (B3_cc4 hω hM S hk hN hH h6 hV hL g g' n t1 t2).elim

include hω hM hH S h6 hV in
theorem B3_rev {i j : B} (hij : Gm M i j ≠ 0) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (n : ℤ) (g : W) (t1 : L (zL χ n (ϱ g (ω i))) = H i) (t2 : L (zL χ (n + (3 : ℕ)) (ϱ g (ω j))) = H j) : False := by
  rcases S.all i with h | h | h <;> rcases S.all j with h' | h' | h' <;> rw [h, h'] at hij <;> rw [h] at t1 <;> rw [h'] at t2
  · exact hij (Gm_ii _)
  · exact B3_rev_ab hω hM S hH h6 hV hL n g t1 t2
  · exact hij S.ac
  · exact B3_rev_ba hω hM S hH h6 hV hL n g t1 t2
  · exact hij (Gm_ii _)
  · exact B3_rev_bc hω hM S hH h6 hV hL n g t1 t2
  · exact hij (by rw [FANRAD.Gm_symm]; exact S.ac)
  · exact B3_rev_cb hω hM S hH h6 hV hL n g t1 t2
  · exact hij (Gm_ii _)

include hω hM hk hN hH S h6 hV in
theorem B3_mid : Mid cs χ ω k H := mid_of fun d h3 h4 => by
  obtain ⟨P, Q⟩ := B3_pair hω hM S hk hN hH h6 hV
  rcases (by omega : d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl
  · exact P
  · exact Q
  · exact PairAt.rev hω hM hN hH (by omega) P
end B3

end PartNB
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartRB
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The heights: the double edge -/
section RB
include hω hM in

theorem B3_hgt {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H) (hc3 : 3 ≤ Fintype.card B) (h6 : χ.order = 6) {e : ℕ → B} {q : B} (A : Arm M e 1) (hq1 : e 1 ≠ q)
    (hg : Gm M (e 2) q ^ 2 = 2) (hw : ∀ l, l ≠ e 1 → l ≠ q → Gm M (e 2) l = 0) (hq : ∀ l, l ≠ e 2 → Gm M q l = 0) (S : IsB3 M (e 1) (e 2) q) :
    ((0.8476 ≤ FANTIGHT.vs (ang χ) 1 ∧ 0.5664 ≤ FANTIGHT.vs (ang χ) 2 ∧ 0.198 ≤ FANTIGHT.vs (ang χ) 3) ∧
      0 < H (e 1) ∧ 1.6 * H (e 1) < H (e 2) ∧ H (e 2) < 1.7 * H (e 1) ∧ 1.86 * H (e 1) < √2 * H q ∧ √2 * H q < 1.97 * H (e 1)) ∧ CondE χ H := by
  obtain ⟨v, st, hv, he, hs2, Fn⟩ := FANDELTA3.data hω hM hN
  have h2 := ord_two cs χ hω hM
  have G := FANRAD.mkDg cs hM hc3 h2 hv he
  have s0 : 0 < Real.sin (ang χ) := FANTIGHT.sin_ang (χ := χ) hω hM
  have c0 : 0 < Real.cos (ang χ) := (FANRAD.ang_range (χ := χ) hω hM).2
  have r1 := FANDELTA3.row_arm hs2 Fn ⟨hH.1, hH.2.1⟩ A (a := 1) le_rfl le_rfl (by omega)
  obtain ⟨rb, rq⟩ := (FANDELTA3.B_rows hω hM hN hs2 G Fn A le_rfl hq1 hg hw hq).2.1 H
  have p1 := hH.2.2 (e 1); have p2 := hH.2.2 (e 2); have p3 := hH.2.2 q
  have rb' : (N *ᵥ H) (e 2) = Real.cos (ang χ) * (H (e 1) + √2 * H q) + Real.sin (ang χ) * H (e 2) := rb
  have rq' : (N *ᵥ H) q = √2 * (Real.cos (ang χ) * H (e 2) + Real.sin (ang χ) * H (e 1)) := rq
  rw [rb'] at p2
  rw [rq'] at p3
  unfold FANDELTA3.Rn FANDELTA3.hs at r1
  norm_num at r1
  have w1 : 0 < FANDELTA3.sn (ang χ) 2 * (2 * H (e 1) - (N *ᵥ H) (e 1)) := mul_pos (by rw [sn_two]; positivity) (by linarith)
  rw [← r1] at w1
  simp only [FANDELTA3.sn_one, sn_two] at w1
  have r3 : H (e 2) < (4 * Real.cos (ang χ) - 2) * H (e 1) := by
    refine lt_of_mul_lt_mul_left ?_ s0.le
    linarith
  have hθ : ang χ = Real.pi / 8 := by have := ang_mul χ; rw [h6] at this; push_cast at this; linarith
  have s2 : 0 < √2 := by positivity
  have q1 : 1.41421 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have q2 : √2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have cc : Real.cos (ang χ) ^ 2 = (2 + √2) / 4 := by
    rw [Real.cos_sq, hθ, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
  have ss' : Real.sin (ang χ) ^ 2 = (2 - √2) / 4 := by rw [Real.sin_sq, cc]; ring
  rw [vs1 _ s0.ne', vs2 _ s0.ne', vs3 _ s0.ne']
  have ha := hH.1 (e 1); have hb := hH.1 (e 2); have hq0 := hH.1 q
  obtain ⟨n1, n2⟩ := S.nn
  have gm : ∀ i, (FANPERRON.Gam M *ᵥ H) i = Gm M i (e 1) * H (e 1) + (Gm M i (e 2) * H (e 2) + Gm M i q * H q) := fun i => by
    show ∑ j, FANPERRON.Gam M i j * H j = _
    simp only [gam_eq]
    rw [S.univ, Finset.sum_insert (by simp [n1, S.ne]), Finset.sum_pair n2]
  unfold FANTIGHT.CondE
  simp only [gm]
  generalize Real.cos (ang χ) = x at *
  generalize Real.sin (ang χ) = s at *
  have x1 : 0.9238 < x := by nlinarith
  have x2 : x < 0.9239 := by nlinarith
  have y1 : 0.3826 < s := by nlinarith
  have y2 : s < 0.3827 := by nlinarith
  obtain ⟨K, hK⟩ : ∃ K, K = √2 * H q := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have i1 : x * H (e 2) + s * H (e 1) < K := by
    have := mul_lt_mul_of_pos_left p3 s2
    rw [← mul_assoc, r2, mul_left_comm, ← hK] at this
    linarith
  rw [← hK] at p2 ⊢
  have x3 : x ^ 3 = (2 + √2) / 4 * x := by rw [pow_succ, cc]
  have e1' : 0.9238 * H (e 2) ≤ x * H (e 2) := mul_le_mul_of_nonneg_right x1.le hb.le
  have e2' : 0.3826 * H (e 1) ≤ s * H (e 1) := mul_le_mul_of_nonneg_right y1.le ha.le
  have e3' : 0.9238 * (H (e 1) + K) ≤ x * (H (e 1) + K) := mul_le_mul_of_nonneg_right x1.le (by linarith)
  have e4' : 0.3826 * H (e 2) ≤ s * H (e 2) := mul_le_mul_of_nonneg_right y1.le hb.le
  have e5' : x * H (e 1) ≤ 0.9239 * H (e 1) := mul_le_mul_of_nonneg_right x2.le ha.le
  have e6' : 0.9238 * H (e 1) ≤ x * H (e 1) := mul_le_mul_of_nonneg_right x1.le ha.le
  have e7' : 0.9238 * K ≤ x * K := mul_le_mul_of_nonneg_right x1.le K0.le
  refine ⟨⟨⟨by linarith, by rw [cc]; linarith, by rw [x3, cc]; nlinarith⟩, ha, by linarith, by linarith, by linarith, by linarith⟩, fun i => ?_⟩
  rcases S.all i with h | h | h <;> rw [h]
  · rw [Gm_ii, S.ab, S.ac]; linarith
  · rw [Gm_ii, S.bc, FANRAD.Gm_symm, S.ab, ← hK]; linarith
  · rw [Gm_ii, FANRAD.Gm_symm _ (e 1), S.ac, FANRAD.Gm_symm _ (e 2), S.bc]
    refine lt_of_mul_lt_mul_left ?_ s2.le
    have : √2 * (2 * x * H q) = 2 * (x * K) := by rw [hK]; ring
    rw [this, zero_mul, zero_add, zero_mul, add_zero, ← mul_assoc, r2]
    linarith
end RB

/-! ## Rank at least 3: the theorem -/
section Fin3
variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H)

include hω hM hk hN hH in
theorem rank3 (hc : 3 ≤ Fintype.card B) : CondE χ H ∧ Mid cs χ ω k H := by
  obtain ⟨v, st, hv, he, hs2, Fn⟩ := FANDELTA3.data hω hM hN
  have G := FANRAD.mkDg cs hM hc (ord_two cs χ hω hM) hv he
  rcases shape hω hM hN hH hc G with ⟨e, F, S, h⟩ | ⟨e, F, S, h⟩ | ⟨e, q, A, h1, h2, h3, h4, S, h⟩
  · exact ⟨A3_hgt hω hM S hN hH h hc F rfl rfl rfl, A3_mid hω hM S hk hN hH h (A3_sym hω S hH)⟩
  · obtain ⟨hV, hE⟩ := A4_hgt hω hM S hN hH hc h F rfl rfl rfl
    obtain ⟨s1, s2⟩ := A4_sym (cs := cs) hω S hH
    exact ⟨hE, A4_mid hω hM S hk hN hH h s1 s2 hV⟩
  · obtain ⟨hV, hE⟩ := B3_hgt hω hM hN hH hc h A h1 h2 h3 h4 S
    exact ⟨hE, B3_mid hω hM S hk hN hH h hV⟩

include hω hM hk hN hH in
theorem rank3_convex (hc : 3 ≤ Fintype.card B) : ConvexHeight cs χ ω k H :=
  FANTHM2.assemble hω hM hk hN hH (rank3 hω hM hk hN hH hc).1 (rank3 hω hM hk hN hH hc).2
end Fin3

end PartRB
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartO
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

section O1
variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H)

include hω hM hN hH in

theorem top_pair {t T : ℕ} {i j : B} (hT : T + 1 = t + χ.order) (hi : bit χ i = t % 2) (hj : bit χ j = T % 2) (h0 : ⟪rt cs χ (t, i), lv cs χ ω (T, j)⟫ ≠ 0) :
    ∃ i', H i' = H i ∧ Gm M j i' ≠ 0 ∧ lv cs χ ω (t, i) = -ϱ (xw cs χ T) (ω i') := by
  obtain ⟨v, st, hv, he, hs2, F⟩ := FANDELTA3.data hω hM hN
  obtain ⟨st', s1, s2⟩ := star_ex cs χ hω hM
  have e0 : st (st i) = i := F.stst i
  have e1 : st' (st i) = i := by
    obtain ⟨q, hq⟩ : ∃ q, bit χ (st i) = (q + χ.order) % 2 := ⟨bit χ (st i) + χ.order, by have := bit_le χ (st i); omega⟩
    have h1 := (hs2 (st i) q hq).symm.trans (s2 (st i) q hq)
    rw [e0] at h1
    have h2 : ϱ (xw cs χ q) (ω i) = ϱ (xw cs χ q) (ω (st' (st i))) := neg_injective h1
    have h3 := congrArg (ϱ (xw cs χ q)⁻¹) h2
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h3
    exact (wt_inj (M := M) hω h3).symm
  have b1 := s1 (st i)
  rw [e1] at b1
  have b2 := bit_le χ i; have b3 := bit_le χ (st i); have b4 := bit_le χ j
  have k1 := hs2 (st i) t (by omega)
  have k2 := hs2 (st i) (t + 2) (by omega)
  rw [e0] at k1 k2
  have hr : rt cs χ (t, i) = -rt cs χ (T + 1, st i) := by
    have r1 := two_rt (cs := cs) (χ := χ) hω hi
    have r2 := two_rt (cs := cs) (χ := χ) hω (q := T + 1) (j := st i) (by omega)
    rw [show T + 1 + 2 = t + 2 + χ.order by omega, k2, hT, k1] at r2
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    show (2 : ℝ) • _ = (2 : ℝ) • -_
    rw [smul_neg, hT, r2, r1]; abel
  refine ⟨st i, FANDELTA3.H_star hs2 ⟨hH.1, hH.2.1⟩ i, fun hg => h0 ?_, ?_⟩
  · have f1 : rt cs χ (T + 1, st i) = ϱ (xw cs χ T) (ϱ (cl cs χ T) (simpleRoot (st i))) := VIII93U.xw_succ (cs := cs) (χ := χ) T _
    have f2 : ⟪ϱ (cl cs χ T) (simpleRoot (st i)), ω j⟫ = 0 := by
      rw [← VIII93U.cl_cl (cs := cs) (χ := χ) T (ω j), F16.Glue.geometricForm_geometricRepresentation, cl_wt hω hj, pr_ref, if_neg (fun h => by rw [h] at b3 b1; omega), pr_wt hω, if_neg (fun h => by rw [h] at b1; omega),
        FANRAD.Gm_symm, hg, zero_mul, add_zero]
    rw [hr, f1, map_neg, LinearMap.neg_apply]
    show -⟪ϱ (xw cs χ T) _, ϱ (xw cs χ T) (ω j)⟫ = 0
    rw [F16.Glue.geometricForm_geometricRepresentation, f2, neg_zero]
  · have k3 : lv cs χ ω (t + χ.order, st i) = ϱ (xw cs χ T) (ω (st i)) := by rw [← hT, FANRAD.lv_skip hω (by omega)]; rfl
    rw [← k3, k1, neg_neg]

include hω hM hN hH in
theorem O1_top (hR : ∀ {i j : B}, Gm M i j ≠ 0 → ∀ {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ}, Below cs χ ω H L → ∀ (n : ℤ) (g : W), L (zL χ n (ϱ g (ω i))) = H i → L (zL χ (n + (3 : ℕ)) (ϱ g (ω j))) = H j → False)
    {t T : ℕ} {i j : B} (hT : T + 1 = t + χ.order) (hi : bit χ i = t % 2) (hj : bit χ j = T % 2) (h0 : ⟪rt cs χ (t, i), lv cs χ ω (T, j)⟫ ≠ 0) : FANDELTA3.NotBoth cs χ ω H (t, i) (T, j) := by
  rintro L hL ⟨t1, t2⟩
  obtain ⟨i', e1, e2, e3⟩ := top_pair hω hM hN hH hT hi hj h0
  refine hR e2 hL (T : ℤ) (xw cs χ T) ?_ ?_
  · rw [← t2]; unfold ray; rw [add_zero]; rfl
  · rw [e1, ← t1]; unfold ray
    dsimp only
    have hT' : (T : ℤ) + (3 : ℕ) = t + (χ.order + 2) := by
      have : (T : ℤ) + 1 = t + χ.order := by exact_mod_cast hT
      push_cast; linarith
    rw [hT', zL_add_L, ← e3, add_zero]

section B3o
variable {a b c : B} (S : IsB3 M a b c) (h6 : χ.order = 6)
  (hV : (0.8476 ≤ FANTIGHT.vs (ang χ) 1 ∧ 0.5664 ≤ FANTIGHT.vs (ang χ) 2 ∧ 0.198 ≤ FANTIGHT.vs (ang χ) 3) ∧ 0 < H a ∧ 1.6 * H a < H b ∧ H b < 1.7 * H a ∧ 1.86 * H a < √2 * H c ∧ √2 * H c < 1.97 * H a)

include hω hM hk hN hH S h6 hV in
theorem B3_O14 {t : ℕ} {i j : B} (hi : bit χ i = t % 2) (hj : bit χ j = (t + 4) % 2) (h0 : ⟪rt cs χ (t, i), lv cs χ ω (t + 4, j)⟫ ≠ 0) : FANDELTA3.NotBoth cs χ ω H (t, i) (t + 4, j) := by
  rintro L hL ⟨t1, t2⟩
  obtain ⟨c1, c2, c3, c4⟩ := B3_bits (χ := χ) S
  have t1' : L (zL χ (t : ℤ) (ϱ (xw cs χ t) (ω i))) = H i := by rw [← t1]; unfold ray; rw [add_zero]; rfl
  have t2' : L (zL χ ((t : ℤ) + (4 : ℕ)) (ϱ (xw cs χ (t + 4)) (ω j))) = H j := by rw [← t2]; unfold ray; rw [add_zero]; push_cast; rfl
  rcases S.all i with h | h | h <;> rcases S.all j with h' | h' | h' <;> rw [h] at hi t1' h0 <;> rw [h'] at hj t2' h0
  · exact h0 (B3_S4z hω S hi)
  · omega
  · exact B3_ac4 hω hM S hk hN hH h6 hV hL _ _ _ t1' t2'
  · omega
  · exact B3_bb4 hω hM S hk hN hH h6 hV hL _ _ _ t1' t2'
  · omega
  · exact B3_ca4 hω hM S hk hN hH h6 hV hL _ _ _ t1' t2'
  · omega
  · exact B3_cc4 hω hM S hk hN hH h6 hV hL _ _ _ t1' t2'
end B3o

include hω hM hk hN in

theorem rank3_O1 (hc : 3 ≤ Fintype.card B) : FANROWCERT.O1 cs χ ω N := by
  rintro ⟨t, i⟩ ⟨T, j⟩ δ ⟨hi, hj, hT, h3, hd, h0⟩
  dsimp only at hi hj hT h0
  subst hT
  rcases Nat.lt_or_ge 3 δ with h4 | h4
  swap
  · obtain rfl : δ = 3 := by omega
    exact (FANDELTA3.unitProof_FANDELTA3 B W M cs hM χ ω hω N hN).1 _ _ ⟨hi, hj, rfl, h3, hd, h0⟩
  refine FANDELTA3.excl_of hω fun H hH => ?_
  obtain ⟨v, st, hv, he, hs2, Fn⟩ := FANDELTA3.data hω hM hN
  have G := FANRAD.mkDg cs hM hc (ord_two cs χ hω hM) hv he
  rcases shape hω hM hN hH hc G with ⟨e, F, S, h⟩ | ⟨e, F, S, h⟩ | ⟨e, q, A, h1, h2, h3', h4', S, h⟩
  · omega
  · obtain ⟨hV, hE⟩ := A4_hgt hω hM S hN hH hc h F rfl rfl rfl
    obtain ⟨s1, s2⟩ := A4_sym (cs := cs) hω S hH
    exact O1_top hω hM hN hH (fun hij => fun hL n g => A4_rev hω hM S hH h s1 s2 hV hij hL n g) (by omega) hi hj h0
  · obtain ⟨hV, hE⟩ := B3_hgt hω hM hN hH hc h A h1 h2 h3' h4' S
    rcases (by omega : δ = 4 ∨ δ = 5) with rfl | rfl
    · exact B3_O14 hω hM hk hN hH S h hV hi hj h0
    · exact O1_top hω hM hN hH (fun hij => fun hL n g => B3_rev hω hM S hH h hV hij hL n g) (by omega) hi hj h0
end O1

end PartO
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartK
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The criterion by the spectral radius -/

/-- a nonnegative matrix with a spectral radius less than `2` has a vector `H > 0` with `N H < 2 H`; `H` is a finite sum of the powers of `N` on the vector `1` -/
theorem ht_of_rho {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) (hρ : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) :
    ∃ n : ℕ, (∀ i, 0 < ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => 1) i) ∧
      ∀ i, (N *ᵥ fun j => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => 1) j) i < 2 * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => 1) i := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
  set A : Matrix ι ι ℂ := N.map (algebraMap ℝ ℂ) with hA
  have nn : ∀ (k : ℕ) (i : ι), 0 ≤ (N ^ k *ᵥ fun _ => (1 : ℝ)) i := by
    intro k
    induction k with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]; exact zero_le_one
    | succ k ih => intro i; rw [pow_succ' N k, ← Matrix.mulVec_mulVec]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (ih j)
  have Ak : ∀ (k : ℕ) (a : ι), (A ^ k *ᵥ fun _ => (1 : ℂ)) a = (((N ^ k *ᵥ fun _ => (1 : ℝ)) a : ℝ) : ℂ) := by
    intro k a
    have h1 : A ^ k = (N ^ k).map (algebraMap ℝ ℂ) := (Matrix.map_pow N (algebraMap ℝ ℂ) k).symm
    rw [h1]
    simp [Matrix.mulVec, dotProduct]
  have hρ' : spectralRadius ℂ A < ((2 : NNReal) : ENNReal) := by exact_mod_cast hρ
  have ev1 := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_lt_const hρ'
  obtain ⟨n, h3, h5⟩ := (ev1.and (Filter.eventually_ge_atTop 1)).exists
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  have h6 := ENNReal.rpow_lt_rpow h3 hn
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at h6
  have h7 : ‖A ^ n‖ < (2 : ℝ) ^ n := by exact_mod_cast h6
  have h8 : ∀ i, (1 / 2 : ℝ) ^ n * (N ^ n *ᵥ fun _ => (1 : ℝ)) i < 1 := fun i => by
    have : Nonempty ι := ⟨i⟩
    have q1 : ‖(A ^ n *ᵥ fun _ => (1 : ℂ)) i‖ ≤ ‖A ^ n‖ * ‖(fun _ : ι => (1 : ℂ))‖ := (norm_le_pi_norm _ i).trans (Matrix.linfty_opNorm_mulVec _ _)
    rw [Ak, Complex.norm_real, pi_norm_const, norm_one, mul_one] at q1
    have q2 := ((le_abs_self _).trans q1).trans_lt h7
    have q3 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    calc (1 / 2 : ℝ) ^ n * (N ^ n *ᵥ fun _ => (1 : ℝ)) i < (1 / 2 : ℝ) ^ n * 2 ^ n := mul_lt_mul_of_pos_left q2 q3
      _ = 1 := by rw [← mul_pow]; norm_num
  refine ⟨n, fun i => ?_, fun i => ?_⟩
  · refine Finset.sum_pos' (fun k _ => mul_nonneg (by positivity) (nn k i)) ⟨0, Finset.mem_range.2 (by omega), ?_⟩
    rw [pow_zero, pow_zero, Matrix.one_mulVec]; norm_num
  · have e1 : (N *ᵥ fun j => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => (1 : ℝ)) j) i = 2 * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * (N ^ (k + 1) *ᵥ fun _ => (1 : ℝ)) i := by
      show ∑ j, N i j * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => (1 : ℝ)) j = _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ' N k, ← Matrix.mulVec_mulVec]
      show _ = 2 * ((1 / 2 : ℝ) ^ (k + 1) * ∑ j, N i j * (N ^ k *ᵥ fun _ => (1 : ℝ)) j)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    have e2 := Finset.sum_range_succ' (fun k => (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => (1 : ℝ)) i) n
    rw [Finset.sum_range_succ] at e2
    have e3 : (1 / 2 : ℝ) ^ 0 * (N ^ 0 *ᵥ fun _ => (1 : ℝ)) i = 1 := by rw [pow_zero, pow_zero, Matrix.one_mulVec, one_mul]
    rw [e3] at e2
    rw [e1]
    have := h8 i
    linarith

section Cri
variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω hM hN hs1 hs2 in
/-- `N(W)` keeps the vectors that are invariant under `i ↦ i*` -/
theorem N_star {y : B → ℝ} (hy : ∀ i, y (st i) = y i) (i : B) : (N *ᵥ y) (st i) = (N *ᵥ y) i := by
  classical
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  obtain ⟨s, hi, hs', hs⟩ := FANRHO.first cs χ hM i
  have h1 := hs1 i
  have b1 := bit_le χ i
  have b3 := bit_le χ (st i)
  have hi' : bit χ (st i) = (s + χ.order) % 2 := by omega
  have C := (car_spec hω hM hs hi).1
  obtain ⟨e1, e2⟩ := (car_spec hω hM (i := st i) (s := s + χ.order) (by omega) hi').2 _ _ (FANROWCERT.tw_carrier hω hs1 hs2 hi C)
  rw [N_mul hω hM hP hN (s := s + χ.order) (by omega) hi', N_mul hω hM hP hN hs hi, ← e1]
  have hinv : Function.Involutive st := fun j => FANRHO.st_st hω hs1 hs2 j
  congr 1
  · rw [← Equiv.sum_comp (hinv.toPerm st)]
    refine Finset.sum_congr rfl fun j _ => ?_
    show P (st i) (st j) * y (st j) = _
    rw [FANROWCERT.P_star hω hM hP hs1 hs2, hy]
  · rw [Finset.sum_image (FANROWCERT.tw_inj hω hs1 hs2).injOn]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h3 : y (FANROWCERT.tw χ st x).2 = y x.2 := hy x.2
    rw [h3]
    congr 1
    unfold rr
    rw [← e2 _ (Finset.mem_image_of_mem _ hx), FANROWCERT.tw_ta]
    show Real.sin (ang χ) * (car cs χ ω (s + 1) i).2 (x.1 + χ.order - χ.order, st (st x.2)) / _ = _
    rw [Nat.add_sub_cancel, FANRHO.st_st hω hs1 hs2]

include hω hs1 hs2 in
/-- a vector that is invariant under `i ↦ i*` has the invariance in the definition of the heights -/
theorem inv_of_star {y : B → ℝ} (hy : ∀ i, y (st i) = y i) (i i' : B) (g : W) (h : ω i' = -ϱ g (ω i)) : y i' = y i := by
  obtain ⟨q, hq⟩ : ∃ q, bit χ i = (q + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
  have h2 : ϱ (xw cs χ (q + χ.order)) (ω i) = -ϱ (xw cs χ q) (ω (st i)) := hs2 i q hq
  have h3 : ω i = -ϱ ((xw cs χ (q + χ.order))⁻¹ * xw cs χ q) (ω (st i)) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← map_neg, ← h2, F16.Glue.geometricRepresentation_inv_apply_apply]
  have h4 : ω i' = ϱ (g * ((xw cs χ (q + χ.order))⁻¹ * xw cs χ q)) (ω (st i)) := by
    rw [h]
    conv_lhs => rw [h3]
    rw [map_neg, neg_neg, ← F16.Glue.geometricRepresentation_mul_apply]
  have h5 : ω (st i) = ω i' := by
    rw [h4]
    refine (FANTIGHT.dom_eq hω ?_).symm
    rw [← h4]
    intro l; show 0 ≤ ⟪simpleRoot l, ω i'⟫; rw [hω i' l]; split_ifs <;> norm_num
  rw [← wt_inj (M := M) hω h5, hy]
end Cri

include hω hM in
/-- **heights exist if the spectral radius of `N(W)` is less than `2`** (every `W`) -/
theorem height_ex {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) (hρ : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) : ∃ H, IsHeight cs ω N H := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨n, h1, h2⟩ := ht_of_rho ((unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN).2.1 hρ
  have hp : ∀ (k : ℕ) (i : B), (N ^ k *ᵥ fun _ => (1 : ℝ)) (st i) = (N ^ k *ᵥ fun _ => (1 : ℝ)) i := by
    intro k
    induction k with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]
    | succ k ih => intro i; rw [pow_succ' N k, ← Matrix.mulVec_mulVec]; exact N_star hω hM hN hs1 hs2 ih i
  exact ⟨_, h1, fun i i' g h => inv_of_star hω hs1 hs2 (y := fun j => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => (1 : ℝ)) j) (fun i => Finset.sum_congr rfl fun k _ => by rw [hp]) i i' g h, h2⟩

end PartK
end FANTHM3

namespace FANTHM3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)
open FANRAD (Gm Arm Full Big Dg)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartV
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

theorem card3 {a b c : B} (h : (Finset.univ : Finset B) = {a, b, c}) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Fintype.card B = 3 := by
  rw [← Finset.card_univ, h, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

theorem card4 {a b c d : B} (S : IsA4 M a b c d) : Fintype.card B = 4 := by
  obtain ⟨n1, n2, n3⟩ := S.nn
  rw [← Finset.card_univ, S.univ, Finset.card_insert_of_notMem (by simp [n1, S.nac, S.nad]), Finset.card_insert_of_notMem (by simp [n2, S.nbd]), Finset.card_pair n3]

include hω hM in

theorem all_main {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H) (hc : 2 ≤ Fintype.card B) :
    CondE χ H ∧ Mid cs χ ω k H ∧
      (∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L → ∀ (i j : B) (g g' : W) (n n' : ℤ), L (zL χ n (ϱ g (ω i))) = H i → L (zL χ n' (ϱ g' (ω j))) = H j →
        Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ n' (ϱ g' (ω j)))) ∧ ConvexHeight cs χ ω k H := by
  rcases (by omega : Fintype.card B = 2 ∨ 3 ≤ Fintype.card B) with h2 | h3
  · exact ((FANTHM2.unitProof_FANTHM2 B W M cs hM χ ω hω k hk N hN).2.2.1 h2).2.2 H hH
  · obtain ⟨hE, hmid⟩ := rank3 hω hM hk hN hH h3
    exact ⟨hE, hmid, fun L hL i j g g' n n' t1 t2 => FANTHM2.pairs hω hM hk hN hH hE hmid hL i j g g' n n' t1 t2, FANTHM2.assemble hω hM hk hN hH hE hmid⟩

theorem unitProof_FANTHM3 : UNIT_FANTHM3 := by
  intro B W _ _ M _ _ cs hM hc χ ω hω k hk N hN
  have two := (FANTHM2.unitProof_FANTHM2 B W M cs hM χ ω hω k hk N hN).2.2.1
  have main := fun H hH => all_main (k := k) hω hM hk hN (H := H) hH hc
  -- the criterion
  have ex := height_ex (cs := cs) (χ := χ) hω hM hN
  have back := (FANTIGHT.unitProof_FANTIGHT B W M cs hM χ ω hω k hk).2.2.1 N hN
  have fwd : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 → ∃ H, ConvexHeight cs χ ω k H := fun h => by
    obtain ⟨H, hH⟩ := ex h
    exact ⟨H, (main H hH).2.2.2⟩
  refine ⟨?_, fun h3 => ?_, ex, ⟨fun h => back (Or.inl h), fun h => ?_⟩, ⟨fun h => back (Or.inr (Or.inl h)), fun h => ?_⟩, ⟨fun h => back (Or.inr (Or.inr h)), fun h => ?_⟩, main⟩
  · rcases (by omega : Fintype.card B = 2 ∨ 3 ≤ Fintype.card B) with h2 | h3
    · exact (two h2).1
    · exact rank3_O1 hω hM hk hN h3
  · rintro ⟨H, hH⟩
    obtain ⟨v, st, hv, he, hs2, Fn⟩ := FANDELTA3.data hω hM hN
    have G := FANRAD.mkDg cs hM h3 (ord_two cs χ hω hM) hv he
    rcases shape hω hM hN hH h3 G with ⟨e, F, S, h⟩ | ⟨e, F, S, h⟩ | ⟨e, q, A, -, -, -, -, S, h⟩
    · exact Or.inl ⟨card3 S.univ S.nn.1 S.ne S.nn.2, h⟩
    · exact Or.inr (Or.inl ⟨card4 S, h⟩)
    · exact Or.inr (Or.inr ⟨card3 S.univ S.nn.1 S.ne S.nn.2, h⟩)
  · obtain ⟨H, f, h1, h2, h3, h4, -⟩ := fwd h
    exact ⟨_, h4⟩
  · obtain ⟨H, f, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := fwd h
    exact ⟨_, h9⟩
  · obtain ⟨H, f, h1, h2, h3, -⟩ := fwd h
    exact ⟨f, h1, h3⟩

end PartV
end FANTHM3
