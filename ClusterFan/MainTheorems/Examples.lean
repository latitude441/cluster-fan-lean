/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.TauCeti.Topology.WedgeSum
import all Library.ThirdParty.PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import ClusterFan.Challenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Small and degenerate cases of the definitions of the main theorems

=== HAND PROOF
Each example computes a definition at a small or degenerate argument, where a wrong definition would show: the dimension of the complex `{∅}`, links and induced subcomplexes of the boundary of a triangle, the empty sphere, the cones and the fan of the faces of a segment, the
half-plane, the listed types, the positions of the negative simple roots. The proofs are finite computations or one line of algebra; each comment names the definition.

=== FIDELITY
The examples are not statements of the papers. They do not cover the orbit complexes on `CPF(W)`, the matrices `G_ab` and `K_ab`, the linked pairs, `Fan_m`, the tropical space, or the homology of a concrete complex.
-/

namespace ClusterFan.Examples

open F1 F16 ClusterFan.Challenge

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## Simplicial complexes -/

/-- `F1.dim`: the complex `{∅}` has the dimension `-1`. -/
theorem dim_empty_face : F1.dim ({∅} : Finset (Finset ℕ)) = -1 := by decide

/-- `F1.dim`: an edge has the dimension `1`. -/
theorem dim_edge : F1.dim (({0, 1} : Finset ℕ).powerset) = 1 := by decide

/-- `F1.IsComplex`: a set of faces without the empty face is no complex. -/
theorem isComplex_needs_empty : ¬ F1.IsComplex ({{0}} : Finset (Finset ℕ)) := by
  rintro ⟨h, _⟩; simp at h

/-- `F1.IsPure`: an edge with a separate point is not pure. -/
theorem not_isPure_edge_point : ¬ F1.IsPure ({∅, {0}, {1}, {2}, {0, 1}} : Finset (Finset ℕ)) := by
  unfold F1.IsPure; decide

/-- `F1.IsPure`: two points are pure. -/
theorem isPure_two_points : F1.IsPure ({∅, {0}, {1}} : Finset (Finset ℕ)) := by
  unfold F1.IsPure; decide

/-- `F1.facets`: the facets of an edge with a separate point. -/
theorem facets_edge_point : F1.facets ({∅, {0}, {1}, {2}, {0, 1}} : Finset (Finset ℕ)) = {{2}, {0, 1}} := by decide

/-- `F1.link`: the link of a vertex of the boundary of a triangle is the two other points. -/
theorem link_triangle : F1.link ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} : Finset (Finset ℕ)) {0} = {∅, {1}, {2}} := by decide

/-- `F1.induced`: the subcomplex induced on two vertices of the boundary of a triangle is an edge. -/
theorem induced_triangle :
    F1.induced ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} : Finset (Finset ℕ)) {0, 1} = {∅, {0}, {1}, {0, 1}} := by decide

/-- `F16.verts`: the vertices are the points that are faces. -/
theorem verts_example : F16.verts ({∅, {0}, {2}} : Finset (Finset ℕ)) = {0, 2} := by decide

/-- `F16.atoms`: for a square and its half turn the invariant orbits `{0, 2}` and `{1, 3}` are not faces, so there is no atom. -/
theorem atoms_square : F16.atoms ({∅, {0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset ℕ))
    (fun i => (i + 2) % 4) = ∅ := by decide

/-- `F16.atoms`: for an edge and its reflection the only atom is the whole edge. -/
theorem atoms_edge : F16.atoms (({0, 1} : Finset ℕ).powerset) (fun i => 1 - i) = {{0, 1}} := by decide

/-- `REM8.IsConn`: the empty space is `(-2)`-connected and not `(-1)`-connected. -/
theorem isConn_empty : REM8.IsConn Empty (-2) ∧ ¬ REM8.IsConn Empty (-1) :=
  ⟨⟨fun h => absurd h (by norm_num), fun j hj => absurd hj (by omega)⟩, fun h => (h.1 le_rfl).elim Empty.elim⟩

/-- `P7C55S.SphereWedge`: the sphere of dimension `-1` is empty. -/
theorem sphereWedge_neg (k : ℕ) : IsEmpty (P7C55S.SphereWedge (-1) k) := by
  unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
  rw [ite_eq_left (by norm_num)]; exact inferInstanceAs (IsEmpty Empty)

/-- `P7C55S.SphereWedge`: a wedge of spheres of dimension `0` or more is not empty. -/
theorem sphereWedge_nonempty (d k : ℕ) : Nonempty (P7C55S.SphereWedge d k) := by
  unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
  rw [ite_eq_right (by omega)]; exact ⟨Quotient.mk _ (Sum.inl ())⟩

/-! ## Fans and polytopes, in the line `ℝ` -/

/-- `Challenge.hull`: the cone over no vector is `{0}`. -/
theorem hull_empty : hull (∅ : Set ℝ) = {0} := by simp [hull]

/-- `Challenge.hull`: the cone over `1` in `ℝ` is the half-line. -/
theorem hull_one : hull ({1} : Set ℝ) = Set.Ici 0 := by
  ext x; simp only [hull, SetLike.mem_coe, Submodule.mem_span_singleton, Set.mem_Ici]
  constructor
  · rintro ⟨a, ha⟩; rw [← ha, NNReal.smul_def, smul_eq_mul, mul_one]; exact a.2
  · intro hx; exact ⟨Real.toNNReal x, by rw [NNReal.smul_def, smul_eq_mul, mul_one, Real.coe_toNNReal x hx]⟩

/-- `Challenge.IsCompleteSimplicialFan`: a single half-line does not cover `ℝ`. -/
theorem not_complete : ¬ IsCompleteSimplicialFan ({{0}, Set.Ici 0} : Set (Set ℝ)) := by
  rintro ⟨-, -, -, -, h⟩; obtain ⟨σ, hσ, hz⟩ := h (-1); rcases hσ with rfl | rfl <;> norm_num at hz

/-- `Challenge.IsCompleteSimplicialFan`: the whole line is not a simplicial cone. -/
theorem not_simplicial : ¬ IsCompleteSimplicialFan ({Set.univ} : Set (Set ℝ)) := by
  rintro ⟨-, h, -⟩; obtain ⟨s, hs, hu⟩ := h _ rfl
  have hc : s.card ≤ 1 := by simpa using hs.finset_card_le_finrank
  have h1 : (1 : ℝ) ∈ hull (s : Set ℝ) := hu ▸ Set.mem_univ _
  have h2 : (-1 : ℝ) ∈ hull (s : Set ℝ) := hu ▸ Set.mem_univ _
  rcases Finset.card_le_one_iff_subset_singleton.1 hc with ⟨a, ha⟩
  have key : ∀ x ∈ hull (s : Set ℝ), ∃ c : NNReal, c • a = x := fun x hx =>
    Submodule.mem_span_singleton.1 (Submodule.span_mono (by exact_mod_cast ha) hx)
  obtain ⟨c, hc'⟩ := key _ h1; obtain ⟨d, hd⟩ := key _ h2
  simp only [NNReal.smul_def, smul_eq_mul] at hc' hd
  have hc0 := c.2; have hd0 := d.2
  rcases le_total 0 a with h | h
  · nlinarith [mul_nonneg hd0 h]
  · nlinarith [mul_nonneg hc0 (neg_nonneg.2 h)]

/-- `Challenge.IsPolytope`: a segment is a polytope, the half-line is not bounded and is none. -/
theorem isPolytope_segment : IsPolytope (Set.Icc (-1 : ℝ) 1) :=
  ⟨{-1, 1}, by simp, by rw [convexHull_pair, segment_eq_Icc (by norm_num)]⟩

theorem not_isPolytope_halfline : ¬ IsPolytope (Set.Ici (0 : ℝ)) := by
  rintro ⟨S, hS, h⟩
  have hb : Bornology.IsBounded (Set.Ici (0 : ℝ)) := h ▸ (isBounded_convexHull.2 hS.isBounded)
  exact not_bddAbove_Ici _ hb.bddAbove

/-- `Challenge.faceFan`: the half-line is a cone of the fan of the faces of the segment `[-1, 1]`, and the whole line is not. -/
theorem faceFan_segment : Set.Ici (0 : ℝ) ∈ faceFan (Set.Icc (-1 : ℝ) 1) ∧ Set.univ ∉ faceFan (Set.Icc (-1 : ℝ) 1) := by
  constructor
  · refine ⟨LinearMap.id, fun p hp => hp.2, ?_⟩
    rw [← hull_one]; congr 1; ext p
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, LinearMap.id_apply, Set.mem_Icc]
    constructor
    · rintro rfl; norm_num
    · exact fun h => h.2
  · rintro ⟨L, hL, h⟩
    have hlin : ∀ x : ℝ, L x = x * L 1 := fun x => by simpa using L.map_smul x 1
    have key : ∀ x ∈ hull {p : ℝ | p ∈ Set.Icc (-1 : ℝ) 1 ∧ L p = 1}, 0 ≤ L x := fun x hx => by
      refine Submodule.span_induction (p := fun x _ => 0 ≤ L x) ?_ (by simp) ?_ ?_ hx
      · rintro p ⟨-, hp⟩; rw [hp]; norm_num
      · intro x y _ _ hx hy; rw [map_add]; positivity
      · intro a x _ hx; rw [NNReal.smul_def, map_smul]; exact mul_nonneg a.2 hx
    have h1 := key 1 (h ▸ Set.mem_univ _); have h2 := key (-1) (h ▸ Set.mem_univ _)
    rw [hlin (-1)] at h2
    have h0 : L 1 = 0 := by linarith
    have hz : (1 : ℝ) ∈ hull {p : ℝ | p ∈ Set.Icc (-1 : ℝ) 1 ∧ L p = 1} := h ▸ Set.mem_univ _
    have he : {p : ℝ | p ∈ Set.Icc (-1 : ℝ) 1 ∧ L p = 1} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hp; rw [hlin p, h0] at hp; norm_num at hp
    rw [he, hull_empty] at hz; norm_num at hz

/-- `VIII11M.IsFaceOf`: `{0}` is a face of the half-line, and `{1}` is not. -/
theorem isFaceOf_halfline : VIII11M.IsFaceOf {(0 : ℝ)} (Set.Ici 0) ∧ ¬ VIII11M.IsFaceOf {(1 : ℝ)} (Set.Ici 0) := by
  constructor
  · refine ⟨LinearMap.id, fun z hz => hz, ?_⟩
    ext z; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, LinearMap.id_apply, Set.mem_Ici]
    exact ⟨fun h => ⟨h.ge, h⟩, fun h => h.2⟩
  · rintro ⟨l, -, h⟩
    have h0 : (0 : ℝ) ∈ ({1} : Set ℝ) := h ▸ ⟨Set.mem_Ici.2 le_rfl, map_zero l⟩
    norm_num at h0

/-! ## The half-plane and the types -/

/-- `CLCHART.Hhalf`: `1` and `i` lie in the half-plane, `0` and `-1` do not. -/
theorem hhalf_values : (1 : ℂ) ∈ CLCHART.Hhalf ∧ Complex.I ∈ CLCHART.Hhalf ∧ (0 : ℂ) ∉ CLCHART.Hhalf ∧ (-1 : ℂ) ∉ CLCHART.Hhalf := by
  refine ⟨⟨one_ne_zero, ?_, ?_⟩, ⟨Complex.I_ne_zero, ?_, ?_⟩, fun h => h.1 rfl, fun h => ?_⟩
  · rw [Complex.arg_one]
  · rw [Complex.arg_one]; exact Real.pi_pos
  · rw [Complex.arg_I]; positivity
  · rw [Complex.arg_I]; linarith [Real.pi_pos]
  · have := h.2.2; rw [Complex.arg_neg_one] at this; exact lt_irrefl _ this

/-- `Challenge.OfType` and `Challenge.Small`: `A_4` is a listed type for `m = 1` and not for `m = 2`. -/
theorem small_A4 : Small (CoxeterMatrix.A 4) 1 ∧ ¬ Small (CoxeterMatrix.A 4) 2 := by
  refine ⟨Or.inr (Or.inr ⟨rfl, Or.inl ⟨Equiv.refl _, fun _ _ => rfl⟩⟩), ?_⟩
  rintro (h | ⟨e, -⟩ | ⟨h, -⟩)
  · simp at h
  · simpa using Fintype.card_congr e
  · norm_num at h

/-- `Challenge.OfType`: `B_3` is not of type `A_3`. -/
theorem not_ofType_B3_A3 : ¬ OfType (CoxeterMatrix.B 3) (CoxeterMatrix.A 3) := by
  rintro ⟨e, he⟩
  have h : ∀ i j : Fin 3, (CoxeterMatrix.A 3).M i j ≠ 4 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.A]
  have h4 : ∃ i j : Fin 3, (CoxeterMatrix.B 3).M i j = 4 := by
    by_contra hn; push Not at hn
    have h01 := hn 0 1; have h12 := hn 1 2; have h10 := hn 1 0; have h21 := hn 2 1
    simp [CoxeterMatrix.B] at h01 h12 h10 h21
  obtain ⟨i, j, hij⟩ := h4
  exact h (e i) (e j) ((he i j).symm.trans hij)

/-! ## Roots, places and positions, for each Coxeter system and each colouring -/

section Cox
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

omit [Fintype B] [DecidableEq B] in
/-- `F16.CoxeterMatrix.geometricForm`: `(α_i, α_j) = -cos(π / m_ij)`; in particular `(α_i, α_i) = 1`. -/
theorem form_simple (i j : B) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / M.M i j) := by
  simp [F16.CoxeterMatrix.geometricForm, simpleRoot]

omit [Fintype B] [DecidableEq B] in
theorem form_self (i : B) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := by
  rw [form_simple]; simp

omit [DecidableEq B] in
/-- `P1OF.pos`: the printed positions `p(-α_i) = 0`, `i ∈ I_0`, and `p(-α_j) = mh + 1`, `j ∈ I_1`. -/
theorem pos_neg_white (m : ℕ) (i : B) (h : χ.colour i = false) : P1OF.pos χ m (-simpleRoot i, 1) = 0 :=
  ite_eq_left ⟨i, h, rfl⟩

omit [DecidableEq B] in
theorem pos_neg_black (m : ℕ) (j : B) (h : χ.colour j = true) : P1OF.pos χ m (-simpleRoot j, 1) = m * χ.order + 1 := by
  unfold P1OF.pos
  rw [ite_eq_right, ite_eq_left ⟨j, h, rfl⟩]
  rintro ⟨i, hi, e⟩
  have hij : simpleRoot j = simpleRoot i := neg_injective e
  have : j = i := by
    by_contra hne
    have := DFunLike.congr_fun hij j
    simp [simpleRoot, Ne.symm hne] at this
  rw [this, hi] at h; exact Bool.noConfusion h

omit [DecidableEq B] in
/-- `FUSSPL.Fw`: `F_0 = 1`, `F_1 = c_0`, `F_2 = c_0 c_1`, `F_(-1) = c_1` (because `F_0 = F_(-1) c_(-1)` and `c_(-1) = c_1` is an
involution). -/
theorem Fw_values : FUSSPL.Fw χ 0 = 1 ∧ FUSSPL.Fw χ 1 = χ.prod false ∧ FUSSPL.Fw χ 2 = χ.prod false * χ.prod true := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [FUSSPL.Fw]

omit [DecidableEq B] in
/-- `FUSSPL.dv`: the root of the place `(0, i)` is `α_i`. -/
theorem dv_zero (i : B) : FUSSPL.dv χ (0, i) = simpleRoot i := by
  simp [FUSSPL.dv, FUSSPL.Fw]

omit [Fintype B] [DecidableEq B] in
/-- `CLCHART.v0`: the first exchange matrix is skew-symmetric. -/
theorem v0_skew (i j : B) : CLCHART.v0 χ i j = -CLCHART.v0 χ j i := by
  unfold CLCHART.v0; rw [M.symmetric j i]
  cases χ.colour i <;> cases χ.colour j <;> simp

omit [Fintype B] [DecidableEq B] in
/-- `ROTCM.rotL`: multiplication by `e^(iπ/2) = i` maps `(x, y)` to `(-y, x)`. -/
theorem rotL_quarter (z : (B →₀ ℝ) × (B →₀ ℝ)) : ROTCM.rotL B (Real.pi / 2) z = (-z.2, z.1) := by
  simp [ROTCM.rotL]

omit [DecidableEq B] in
/-- `Challenge.dlift` and `Challenge.llift` for the lift number `0`: the label itself and `λ_b`. -/
theorem lift_zero (b : B →₀ ℝ) : dlift χ b 0 = b ∧ llift cs χ b 0 = TWU.lamV χ b := by
  simp [dlift, llift]

end Cox

end ClusterFan.Examples
