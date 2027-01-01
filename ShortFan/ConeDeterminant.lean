/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanexb
public import Library.Steps.Clstab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The determinant of the vectors of a maximal cone

=== SOURCE
The short paper on the doubled cluster fan. Section 1: "So in the real basis of the vectors u_a and i u_a, the determinant of the 2n vectors u_a and v_b is det(sin(π E_ab/(h+2)) G_ab)." Proof of Proposition 5.5: "By
(5.4) the determinant of the vectors (u_a), (v_b) in this basis is det (1, (G_ab cos(π E_ab/(h+2))); 0, (G_ab sin(π E_ab/(h+2)))) = det(sin(π E_ab/(h+2)) G_ab)." Example 1.4 (type A_2): "The determinants are 1 and
sin 2θ sin 4θ. […] At θ = π/5 it is the determinant of the four vectors u_a and v_b of a cone of Fan." After Proposition 5.5: "For the pair of clusters of Example 1.4, with a = (0,1) and a' = (1,2), (5.4) says that
v_b = -ζ³ u_a + ζ² u_{a'} and v_{b'} = -ζ⁴ u_a. In the basis of the proof of Proposition 5.5, the determinant is sin(2π/5) sin(4π/5) > 0."

=== HAND PROOF
(1) `rot_basis`. Let y_i be a basis of V, and u_i = (cos A_i y_i, sin A_i y_i) in V ⊕ iV, so i u_i = (-sin A_i y_i, cos A_i y_i). Let ∑ c_i u_i + ∑ d_i i u_i = 0. The real and the imaginary part give
c_i cos A_i - d_i sin A_i = 0 and c_i sin A_i + d_i cos A_i = 0, because the y_i are independent. So c_i = d_i = 0. There are 2n vectors in a space of dimension 2n, so they are a basis.
(2) `block_det`. Let v_j = ∑_i G_ij (cos t_ij u_i + sin t_ij i u_i). The matrix of (u_i), (v_j) in the basis (u_i), (i u_i) has the blocks 1, (cos t_ij G_ij) in the first row and 0, (sin t_ij G_ij) in the second row.
Its determinant is det(sin t_ij G_ij).
(3) `cone_det`. The points y_a = g l_a of the labels a of a cluster are a basis of V, since the l_a are independent (`CLSTAB.indep`) and g is invertible. By `FANEXB.vb` the vectors of the second copy are
v_b = ∑_a G_ab ζ^(E_ab) u_a, and ζ^m z = cos(mπ/(h+2)) z + sin(mπ/(h+2)) i z. So (1) and (2) with t_ab = E_ab π/(h+2) give the determinant.
(4) `cone_det_A2`. In type A_2 we have h + 2 = 5. By `FANEXB.typeA2` the matrix G of the two clusters has the rows (-1, -1) and (1, 0), and (sin(θ E_ab) G_ab) has the rows (-sin 3θ, -sin 4θ) and (sin 2θ, 0). So the
determinant at θ = π/5 is sin(2π/5) sin(4π/5). Both factors are positive, because 0 < 2π/5 < π and 0 < 4π/5 < π. The vertices of u_a and v_b are those of a maximal cone by the description of the facets of the fan
(`F79.mem_facets_xi_iff`), because r is the transition element of the two clusters.

=== FIDELITY
`cone_det_A2` is the last sentence of the example. `CoxeterMatrix.I 1` is the type A_2; the nodes 1, 2 of the print are 0, 1, and the colours are I_0 = {1}, I_1 = {2}. `a` lists the cluster C (the labels -α_1, α_2 of the places at
the times 0, 1), `a'` lists the cluster D (the labels α_1 + α_2, α_1 of the places b, b'), and G is the printed matrix. For each g in W, u i and v j are the vectors ρ_1[a_i; g l_a] and ρ_2[b_j; g r l_b] in V ⊕ iV, where r is the
transition element of (C, D) at the time 0; the set of the four vertices is a facet of the complex of the fan `Xi`, that is, a maximal cone. (-(u i).2, (u i).1) is i u_i. `b` is the basis of the print; it is given by its
values. `b.det` is the determinant in this basis, in the order u_a, u_{a'}, v_b, v_{b'}. The last clauses give its value, first as the determinant of the matrix of the example at θ = π/5 and then as the product of the
two sines, and its sign. The library writes the point of a vertex as c_0 l_a in place of l_a (`xv`, see the table in `FANEXB.TYPEA2B`), where c_0 is the product of the simple reflections of I_0. So the vectors for g are the
printed ones for g c_0, and the transition element is c_0 r c_0; g goes through all of W in the two forms, so the statement for all g is the same. `cone_det` is the general sentence of Section 1 for every finite irreducible W, all pairs of clusters and all g.
The hypotheses that name printed objects are, in `cone_det_A2`, k (`IsDecoration`: the position function p of the labels, modulo 2(h+2); it exists by `F78.decorationExists_glue`) and ω (`IsFundamentalWeights`: the basis dual to the
simple roots; it exists by `F44.Bridge.exists_fundamentalWeights`), and, in `cone_det`, the same k, the matrix G (`IsWindow`: the matrix of the numbers G_ab of the two clusters; it exists by `FANFLAG.ex_window`) and r (`FANTWO.IsTrans`: the
transition element of the two clusters at the time 0; it exists by `FANTWO.trans_exists`). There is no other hypothesis and no cited theorem.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SHORTFAN

section plane

variable {B V : Type} [Fintype B] [DecidableEq B] [AddCommGroup V] [Module ℝ V]

/-- (1) the vectors u_i = (cos A_i y_i, sin A_i y_i) and i u_i are a real basis of V ⊕ iV, if the y_i are independent and their number is the dimension of V -/
theorem rot_basis [FiniteDimensional ℝ V] {y : B → V} (hy : LinearIndependent ℝ y) (hc : Fintype.card B = Module.finrank ℝ V) (A : B → ℝ) (u : B → V × V)
    (hu : ∀ i, u i = (Real.cos (A i) • y i, Real.sin (A i) • y i)) :
    ∃ b : Module.Basis (B ⊕ B) ℝ (V × V), (∀ i, b (.inl i) = u i) ∧ ∀ i, b (.inr i) = (-(u i).2, (u i).1) := by
  have hli : LinearIndependent ℝ (Sum.elim u fun i => (-(u i).2, (u i).1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c h
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, hu] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, ← Finset.sum_add_distrib] at h1 h2
    have k1 := Fintype.linearIndependent_iff.1 hy (fun i => c (.inl i) * Real.cos (A i) - c (.inr i) * Real.sin (A i)) (by
      rw [← h1]; exact Finset.sum_congr rfl fun i _ => by module)
    have k2 := Fintype.linearIndependent_iff.1 hy (fun i => c (.inl i) * Real.sin (A i) + c (.inr i) * Real.cos (A i)) (by
      rw [← h2]; exact Finset.sum_congr rfl fun i _ => by module)
    rintro (i | i)
    · linear_combination Real.cos (A i) * k1 i + Real.sin (A i) * k2 i - c (.inl i) * Real.sin_sq_add_cos_sq (A i)
    · linear_combination Real.cos (A i) * k2 i - Real.sin (A i) * k1 i - c (.inr i) * Real.sin_sq_add_cos_sq (A i)
  refine ⟨Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_sum, Module.finrank_prod, hc])).ge, fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.mk_apply] <;> rfl

/-- (2) the block determinant -/
theorem block_det (b : Module.Basis (B ⊕ B) ℝ (V × V)) (v : B → V × V) (G t : Matrix B B ℝ)
    (hv : ∀ j, v j = ∑ i, G i j • (Real.cos (t i j) • b (.inl i) + Real.sin (t i j) • b (.inr i))) :
    b.det (Sum.elim (fun i => b (.inl i)) v) = (Matrix.of fun i j => Real.sin (t i j) * G i j).det := by
  have h : b.toMatrix (Sum.elim (fun i => b (.inl i)) v) = Matrix.fromBlocks 1 (Matrix.of fun i j => Real.cos (t i j) * G i j) 0 (Matrix.of fun i j => Real.sin (t i j) * G i j) := by
    ext x y
    rw [Module.Basis.toMatrix_apply]
    rcases x with i | i <;> rcases y with j | j
    · simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
    · simp [hv, Finsupp.single_apply, mul_comm]
    · simp
    · simp [hv, Finsupp.single_apply, mul_comm]
  rw [Module.Basis.det_apply, h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

end plane

open F1 F16 F74 FANCHAR
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- the vector of the first copy of the label a_i at g: ρ_1[a_i; g l_a] -/
noncomputable def uvec {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (a : B → B →₀ ℝ) (g : W) (i : B) :
    (B →₀ ℝ) × (B →₀ ℝ) := xiRay χ k ⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩⟩

/-- the vector of the second copy of the label a'_j at g': ρ_2[a'_j; g' l_b] -/
noncomputable def vvec {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (a' : B → B →₀ ℝ) (g' : W) (j : B) :
    (B →₀ ℝ) × (B →₀ ℝ) := xiRay χ k ⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs g' (xv χ (a' j))⟩⟩

/-- (3) **THE DETERMINANT OF THE VECTORS OF A MAXIMAL CONE**, for every finite irreducible Coxeter system, all pairs of clusters and all g: the vectors u_a and i u_a are a real basis of V ⊕ iV, and in this basis the determinant
of the vectors u_a, v_b is det(sin(π E_ab/(h+2)) G_ab). -/
theorem cone_det {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (ha : Lists χ a) (ha' : Lists χ a') (hG : IsWindow χ a a' G) (r : W) (hr : FANTWO.IsTrans χ a a' G 0 r) (g : W) :
    ∃ b : Module.Basis (B ⊕ B) ℝ ((B →₀ ℝ) × (B →₀ ℝ)), (∀ i, b (.inl i) = uvec cs χ k a g i) ∧ (∀ i, b (.inr i) = (-(uvec cs χ k a g i).2, (uvec cs χ k a g i).1)) ∧
      b.det (Sum.elim (uvec cs χ k a g) (vvec cs χ k a' (g * r))) = (Matrix.of fun i j => Real.sin (Real.pi / ((χ.order : ℝ) + 2) * (Eab χ a a' i j : ℝ)) * G i j).det := by
  have hy : LinearIndependent ℝ fun i => F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i)) :=
    (CLSTAB.indep cs χ ha hM).map' (F16.CoxeterSystem.geometricRepresentation cs g) (LinearMap.ker_eq_bot_of_injective fun x y h => by
      have := congrArg (F16.CoxeterSystem.geometricRepresentation cs g⁻¹) h
      rwa [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply] at this)
  obtain ⟨b, b1, b2⟩ := rot_basis hy (by simp) (fun i => xiAngle χ k ⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩⟩) (uvec cs χ k a g) fun i => rfl
  refine ⟨b, b1, b2, ?_⟩
  have h := block_det b (vvec cs χ k a' (g * r)) G (Matrix.of fun i j => Real.pi / ((χ.order : ℝ) + 2) * (Eab χ a a' i j : ℝ)) fun j => by
    refine (FANEXB.vb B W M cs hM χ k hk a a' G ha ha' hG r hr g j).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [b1, b2, Matrix.of_apply, mul_comm (Real.pi / _)]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [FANREAL.zpw, uvec, Prod.fst_add, Prod.smul_fst, smul_neg, sub_eq_add_neg]
    · simp only [FANREAL.zpw, uvec, Prod.snd_add, Prod.smul_snd, add_comm]
  rw [show (fun i => b (.inl i)) = uvec cs χ k a g from funext b1] at h
  exact h

/-- (4) **THE EXAMPLE OF TYPE A_2.** Let C = {-α_1, α_2} and D = {α_1 + α_2, α_1}. For each g in W the four vertices of the vectors u_a (a in C) and v_b (b in D) are those of a maximal cone of the fan. In the real basis of the
vectors u_a and i u_a their determinant is the determinant of the matrix (sin(θ E_ab) G_ab) at θ = π/5, and this is sin(2π/5) sin(4π/5) > 0. -/
theorem cone_det_A2 (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs) (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true)
    (ω : Fin 2 → Fin 2 →₀ ℝ) (hω : IsFundamentalWeights (CoxeterMatrix.I 1) ω) (k : (Fin 2 →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    ∃ (a a' : Fin 2 → Fin 2 →₀ ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (r : W), a = ![-simpleRoot 0, simpleRoot 1] ∧ a' = ![simpleRoot 0 + simpleRoot 1, simpleRoot 0] ∧ G = !![-1, -1; 1, 0] ∧
      Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ FANTWO.IsTrans χ a a' G 0 r ∧ ∀ g : W,
        ((Finset.univ.image fun i => (⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩⟩ : XiVtx (Fin 2))) ∪
          Finset.univ.image fun j => (⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (a' j))⟩⟩ : XiVtx (Fin 2))) ∈ facets (Xi cs χ ω k) ∧
        ∃ b : Module.Basis (Fin 2 ⊕ Fin 2) ℝ ((Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)), (∀ i, b (.inl i) = uvec cs χ k a g i) ∧ (∀ i, b (.inr i) = (-(uvec cs χ k a g i).2, (uvec cs χ k a g i).1)) ∧
          b.det (Sum.elim (uvec cs χ k a g) (vvec cs χ k a' (g * r))) = (Matrix.of fun i j => Real.sin (Real.pi / 5 * (Eab χ a a' i j : ℝ)) * G i j).det ∧
          b.det (Sum.elim (uvec cs χ k a g) (vvec cs χ k a' (g * r))) = Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) ∧
          0 < b.det (Sum.elim (uvec cs χ k a g) (vvec cs χ k a' (g * r))) := by
  obtain ⟨⟨ho, -⟩, a, a', G, e, e', eG, ha, ha', hG, -, hs, -⟩ := FANEXB.typeA2 W cs χ h0 h1 ω hω k hk
  have hM := FANEXB.irr2 cs χ
  obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM ha ha' hG 0
  refine ⟨a, a', G, r, e, e', eG, ha, ha', hG, hr, fun g => ⟨?_, ?_⟩⟩
  · rw [F79.mem_facets_xi_iff]
    exact ⟨_, _, ha.2, ha'.2, g, r, FANPAIRS.trans_sheet cs χ hM ha ha' hG hω hk hr, by rw [Finset.image_image, Finset.image_image]; rfl⟩
  · obtain ⟨b, b1, b2, h⟩ := cone_det _ cs hM χ k hk a a' G ha ha' hG r hr g
    rw [ho, show ((3 : ℕ) : ℝ) + 2 = 5 by norm_num] at h
    have h2 := h.trans (hs (Real.pi / 5)).2
    rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring, show 4 * (Real.pi / 5) = 4 * Real.pi / 5 by ring] at h2
    exact ⟨b, b1, b2, h, h2, by
      rw [h2]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))⟩

end SHORTFAN
