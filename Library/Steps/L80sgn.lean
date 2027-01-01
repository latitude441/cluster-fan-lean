/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sigfan
public import Library.Steps.L90typea
public import Library.Steps.Sign1gal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L80S

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- the top reduced homology groups over `ℤ` of `K(S, w)` and `K(SR, w)` (each in the
degree of the dimension of the complex) are free and finitely generated, and they have the same rank. -/
def SphereNumbersEq {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (w : W) : Prop :=
  (Module.Free ℤ (homology (Kfw cs χ Refl.S w) (dim (Kfw cs χ Refl.S w))) ∧
      Module.Finite ℤ (homology (Kfw cs χ Refl.S w) (dim (Kfw cs χ Refl.S w)))) ∧
    (Module.Free ℤ (homology (Kfw cs χ Refl.SR w) (dim (Kfw cs χ Refl.SR w))) ∧
      Module.Finite ℤ (homology (Kfw cs χ Refl.SR w) (dim (Kfw cs χ Refl.SR w)))) ∧
    Module.finrank ℤ (homology (Kfw cs χ Refl.S w) (dim (Kfw cs χ Refl.S w))) =
      Module.finrank ℤ (homology (Kfw cs χ Refl.SR w) (dim (Kfw cs χ Refl.SR w)))

/-- every finite irreducible Coxeter system, every colouring, every `w`, no premise. -/
def UNIT_L80SGN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (w : W), SphereNumbersEq cs χ w

/-- The trace sphere for every `w`, at one `(W, χ)`: `K(S, w)` and `K(SR, w)` are the two complementary induced subcomplexes of one homology sphere
of dimension `D(w) - 1`. -/
theorem sphAt {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (h : F79.MSign cs χ) (w : W) : F71.SphAt cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  obtain ⟨h91, h92, h93, h94, -, -, -⟩ := F80.Opt9x.hx9x
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  have hS := F78.xiSym_glue B W M cs hM χ ω hω k hk w
  obtain ⟨π, hπ⟩ := F74.exists_perm_xiT cs χ ω k w hS
  have hT := F74.xi_trace F74.traceFan cs hM χ ω hω k hk (L90A.xiAt_of_mSign cs hM χ h ω hω k hk)
    (F78.u1e_glue h91 h92 h93 h94 SIGFAN.middle B W M cs hM χ ω hω k hk) w hS π hπ
  have hF := F74.fanSphere _ _ (fixSigma cs w) _ _ hT.1
  rw [F74.finrank_fixSigma cs w] at hF
  exact F74.Sph.sphAt_of_sphere cs χ w _ _ hF _ _ (F74.Sph.verts_trace_subset cs χ ω k w π hπ)
    (F74.Sph.disjoint_halfAtoms _ _) hT.2.1 hT.2.2

theorem dimLe_all (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (w : W) : F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1) :=
  F71.dimLe_of_fixSq cs χ w (HXT2.finrank_fix_sq cs w) (F77.dim_upper_rel cs hM χ w
    (fun Q u => F77.gd2_all F77.t52_nonreal_top_le F77.t52_orbit_bound F81.multiAFace_in Q u)
    (fun Q u => F77.frame_comp F77.t55_sat_component F77.t55_intrinsic_comp F77.t56_fix_conj F77.t56_conj_component
      F77.t56_frame_conj F77.t56_exact_zero F77.t52_nonreal_top_le F77.t52_orbit_sum F77.t52_orbit_bound
      F81.multiAFace_in F81.r1Tripod_in F81.r2Inner_in F81.r3Bipart_in Q u))

/-- Duality in one sphere: -/
theorem topRank_of_sph {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (N : ℤ)
    (hS : F71.SphAt cs χ w N) (hD : F71.DimLe cs χ w N) :
    (Module.Free ℤ (homology (Kfw cs χ Refl.S w) (dim (Kfw cs χ Refl.S w))) ∧
        Module.Finite ℤ (homology (Kfw cs χ Refl.S w) (dim (Kfw cs χ Refl.S w)))) ∧
      (Module.Free ℤ (homology (Kfw cs χ Refl.SR w) (dim (Kfw cs χ Refl.SR w))) ∧
        Module.Finite ℤ (homology (Kfw cs χ Refl.SR w) (dim (Kfw cs χ Refl.SR w)))) ∧
      Module.finrank ℤ (homology (Kfw cs χ Refl.S w) (dim (Kfw cs χ Refl.S w))) =
        Module.finrank ℤ (homology (Kfw cs χ Refl.SR w) (dim (Kfw cs χ Refl.SR w))) := by
  obtain ⟨V, lo, ft, Sg, A, hsph, h0, h1⟩ := hS
  obtain ⟨d0, i0⟩ := F16.Glue.simpIso_homIso _ _ h0
  obtain ⟨d1, i1⟩ := F16.Glue.simpIso_homIso _ _ h1
  have hdim : dim (induced Sg A) + dim (induced Sg Aᶜ) ≤ N - 1 := by
    rw [d0, d1]
    exact hD
  obtain ⟨-, ⟨hfi0, hfr0⟩, ⟨hfi1, hfr1⟩, -, htop⟩ := F4.completion_top Sg N A hsph hdim
  rw [← d0, ← d1]
  let e0 := Classical.choice (i0 (dim (induced Sg A)))
  let e1 := Classical.choice (i1 (dim (induced Sg Aᶜ)))
  refine ⟨⟨Module.Free.of_equiv e0, Module.Finite.equiv e0⟩, ⟨Module.Free.of_equiv e1, Module.Finite.equiv e1⟩, ?_⟩
  rw [← e0.finrank_eq, ← e1.finrank_eq]
  exact htop

theorem sphereNumbersEq_of_mSign {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (h : F79.MSign cs χ) (w : W) : SphereNumbersEq cs χ w :=
  topRank_of_sph cs χ w _ (sphAt cs hM χ h w) (dimLe_all B W M cs hM χ w)

/-- Source. The fan paper, Example 13.6, the sentence that the numbers of spheres for S_1 o w and for S_2 o w are the same for every w; a weaker
form of Corollary 7.4 (homology in place of the homotopy type).

Hand proof. By the sign law the doubled cluster fan is complete, and the fixed fan of the map z -> w conj(z) is a complete simplicial fan in a space of
dimension D = D(w). So K(S, w) and K(SR, w) are isomorphic to the subcomplexes A and A' of one homology sphere of dimension D - 1 that are
induced on complementary sets of vertices. The dimensions satisfy dim K(S, w) + dim K(SR, w) <= D - 2. Then Alexander duality in this sphere
gives that both top homology groups are free and finitely generated and that the top homology group of A is isomorphic to the group of the homomorphisms from
the top homology group of A' to Z. So the two ranks are equal (`F4.completion_top`).

Fidelity. The statement is on ranks of the top reduced homology groups over Z and holds for all finite irreducible W, all colourings and all w.
It does not speak of the homotopy type. If the complex is {empty set}, the top degree is -1 and the rank is 1. -/
theorem unitProof_L80SGN : UNIT_L80SGN :=
  fun _ _ _ _ _ _ _ cs hM χ w => sphereNumbersEq_of_mSign cs hM χ (SIGN1GAL.unitProof_SIGN1GAL.1 _ _ _ cs hM χ) w

end L80S
