/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fancone
public import Library.Steps.Fanchar
public import Library.Steps.L85flow
public import Library.Steps.P7c55s
public import Library.Steps.P6thmb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANREST
open F1 F16 F18 F74 FANCHAR FANPLACE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
/-- the cone spanned by the roots of the places of `Z` -/
def pos (χ : Bicolouring cs) (Z : Finset (ℤ × B)) : Set (B →₀ ℝ) := {v | ∃ e : ℤ × B → ℝ, (∀ z ∈ Z, 0 ≤ e z) ∧ v = ∑ z ∈ Z, e z • dd χ z}
end Defs

/-- Theorem 2.5, in every frame `s`

Source: Theorem 2.5 and Lemma 2.7 of "Cluster parking functions and the doubled cluster fan" (Theorem 2.6 and Lemma
2.7 of "Convex polytopes and cluster stability spaces from doubled cluster fans"), for m = 1.

Hand proof: Each vector of V is a combination with positive coefficients of the vectors of the lifts of one compatible
family in the window, and this family with its coefficients is unique; both facts are proved in the library. If a
vector is in pos(Z) and in pos(Z'), delete the zero coefficients in both expressions; by uniqueness the two
expressions agree, so the vector is in pos(Z intersect Z'). If pos(Z) = pos(Z'), apply this to the sum of the vectors
of Z, whose coefficients are all positive; it gives Z in Z', and by symmetry Z = Z'. A family is linearly independent
by the matrix of the window. For the extension of a family Z to n = dim V members: points that are far in the
direction of the sum of the vectors of Z lie only in cones that contain Z, so the spans of the families that contain Z
cover V. A finite union of proper subspaces is not V, so one of these families spans V and has n members. The printed
text quotes the known theorem on the cluster fan and changes the frame; the formal proof is direct.

Fidelity: The window is [s - 1, s + h] for each integer s, and compatibility is the vanishing of the pairing of the
lifts. Only m = 1 is here, so Lemma 2.7 is covered for m = 1 only. The formal statement adds that each family extends
to one with n members. -/
def FAN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ s : ℤ,
      (∀ Z, Fam χ ω (s - 1) Z → ∀ Y, Y ⊆ Z → Fam χ ω (s - 1) Y) ∧
      (∀ Z, Fam χ ω (s - 1) Z → LinearIndependent ℝ (fun z : Z => dd χ z)) ∧
      (∀ Z Z', Fam χ ω (s - 1) Z → Fam χ ω (s - 1) Z' → pos χ Z ∩ pos χ Z' = pos χ (Z ∩ Z')) ∧
      (∀ v : B →₀ ℝ, ∃ Z, Fam χ ω (s - 1) Z ∧ v ∈ pos χ Z) ∧
      (∀ Z Z', Fam χ ω (s - 1) Z → Fam χ ω (s - 1) Z' → pos χ Z = pos χ Z' → Z = Z') ∧
      ∀ Z, Fam χ ω (s - 1) Z → Z.card ≤ Fintype.card B ∧ ∃ F, Fam χ ω (s - 1) F ∧ Z ⊆ F ∧ F.card = Fintype.card B

/-- Remark 4.16

Source: Remark 4.12 of "Cluster parking functions and the doubled cluster fan".

Hand proof: List a cluster C and take the pair of the rotated cluster and C. Its window matrix is the identity, all
diagonal times are h + 1, and the bracket matrix is -[h + 1] times the identity. So the determinant formula for the
characteristic polynomial gives det(m - (U + D)) = S(m)^n, where S is the Chebyshev polynomial with S(2 cos x) sin x =
sin((h + 1) x). At x = pi/(h + 1) the right side is sin(pi) = 0 and sin x is not 0, so 2 cos(pi/(h + 1)) is an
eigenvalue. Each real root is an eigenvalue of U + D, and the bound of the library for all pairs of clusters gives |m|
<= 2 cos(pi/(h + 1)). So the bound is attained.

Fidelity: The statement is that of the remark, for the explicit pair (rotated C, C) and for each such cluster C. -/
def RADIUS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ((Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) = 0 ∧
      ∀ m : ℝ, (Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval m = 0 → m ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) ∧
    ∀ b : B → B →₀ ℝ, Lists χ b → Lists χ (fun j => Rphi χ (b j)) ∧ IsWindow χ (fun j => Rphi χ (b j)) b (-1) ∧
      ∀ U D : Module.End ℝ (cutSeq χ (fun j => Rphi χ (b j)) b (-1)), IsUp χ (fun j => Rphi χ (b j)) b (-1) U → IsDn χ (fun j => Rphi χ (b j)) b (-1) D →
        ∀ m : ℝ, LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ (fun j => Rphi χ (b j)) b (-1))) - (U + D)) =
          (Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval m ^ Fintype.card B

/-- Corollary 6.4

Source: Corollary 7.4 of "Cluster parking functions and the doubled cluster fan".

Hand proof: The library shows that for each of the two reflections the orbit complex of the reflection times w is
homotopy equivalent to a wedge of N spheres of its own dimension, where N is the absolute value of the reduced Euler
number. It also shows that the reduced Euler numbers for S_1 w and S_2 w agree up to the sign (-1)^n. So the two
numbers N agree. The printed proof gets the equality from the duality of the two complexes; the formal proof gets it
from the Euler numbers.

Fidelity: One number of spheres is stated for both complexes, and the dimensions are the reflection rank of each class
minus 1. The complex with only the empty face counts as one sphere of dimension -1. -/
def SPHERES : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∃ k : ℕ, ∀ F : Refl,
    Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (Kfw Q.cs Q.chi F w)) (P7C55S.SphereWedge (SG2.rJ Q F w - 1) k))

def UNIT_FANREST : Prop := FAN ∧ RADIUS ∧ SPHERES
end FANREST

namespace FANREST
open F1 F16 F18 F74 FANCHAR FANPLACE
open HXT41 (levIdx)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- a complete simplicial fan in the whole space: each face lies in a face whose rays are a basis -/
theorem pure_fan {U : Type} [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan ⊤ ρ Φ) {S : Finset ι} (hS : S ∈ Φ) : ∃ F ∈ Φ, S ⊆ F ∧ F.card = Module.finrank ℝ U := by
  classical
  let I := {F : Finset ι // F ∈ Φ ∧ S ⊆ F}
  have : Finite I := Finite.of_injective (fun F : I => (⟨F.1, F.2.1⟩ : {F // F ∈ Φ})) fun F G h => Subtype.ext (congrArg (fun x : {F // F ∈ Φ} => x.1) h)
  let p : I → Submodule ℝ U := fun F => Submodule.span ℝ (Set.range fun a : F.1 => ρ a)
  have hu : (⋃ F, (p F : Set U)) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨F, hFΦ, hSF, l, hw, -⟩ := E8Shell.exists_far hF (w := w) Submodule.mem_top hS
    refine Set.mem_iUnion.2 ⟨⟨F, hFΦ, hSF⟩, ?_⟩
    rw [hw]
    exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
  obtain ⟨⟨F, hFΦ, hSF⟩, htop⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hu
  refine ⟨F, hFΦ, hSF, ?_⟩
  have h1 := finrank_span_eq_card (hF.2.2.1 F hFΦ)
  change Submodule.span ℝ (Set.range fun a : F => ρ a) = ⊤ at htop
  rw [htop, finrank_top, Fintype.card_coe] at h1
  exact h1.symm

section Fan
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
  (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (s : ℤ)

omit [DecidableEq B] [Finite W] in
theorem fam_mono {Z Y : Finset (ℤ × B)} (h : Fam χ ω s Z) (hY : Y ⊆ Z) : Fam χ ω s Y :=
  ⟨fun x hx => h.1 x (hY hx), fun x hx y hy => h.2 x (hY hx) y (hY hy)⟩

omit [DecidableEq B] [Finite W] in
/-- the zero coefficients deleted -/
theorem trim {Z : Finset (ℤ × B)} (h : Fam χ ω (s - 1) Z) {v : B →₀ ℝ} {e : ℤ × B → ℝ} (he : ∀ z ∈ Z, 0 ≤ e z) (hv : v = ∑ z ∈ Z, e z • dd χ z) :
    ∃ Y ⊆ Z, (∀ z ∈ Z, z ∈ Y ↔ 0 < e z) ∧ Fam χ ω (s - 1) Y ∧ (∀ z ∈ Y, 0 < e z) ∧ v = ∑ z ∈ Y, e z • dd χ z := by
  classical
  refine ⟨Z.filter fun z => 0 < e z, Finset.filter_subset _ _, fun z hz => by simp [hz], fam_mono cs χ ω _ h (Finset.filter_subset _ _), fun z hz => (Finset.mem_filter.1 hz).2, ?_⟩
  rw [hv, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  split_ifs with h0
  · rfl
  · rw [le_antisymm (not_lt.1 h0) (he z hz), zero_smul]

include hM hω in
theorem pos_inter {Z Z' : Finset (ℤ × B)} (h : Fam χ ω (s - 1) Z) (h' : Fam χ ω (s - 1) Z') : pos χ Z ∩ pos χ Z' = pos χ (Z ∩ Z') := by
  ext v
  constructor
  · rintro ⟨⟨e, he, hv⟩, e', he', hv'⟩
    obtain ⟨Y, hYZ, -, hY, hp, hs⟩ := trim cs χ ω s h he hv
    obtain ⟨Y', hYZ', -, hY', hp', hs'⟩ := trim cs χ ω s h' he' hv'
    obtain ⟨hYY, -⟩ := FANCONE.unitProof_FANCONE.1 B W M cs hM χ ω hω s v Y Y' e e' ⟨hY, hp, hs⟩ ⟨hY', hp', hs'⟩
    refine ⟨fun z => if z ∈ Y then e z else 0, fun z _ => ?_, ?_⟩
    · dsimp only; split_ifs with hz
      · exact (hp z hz).le
      · exact le_rfl
    · rw [hs, ← Finset.sum_subset (Finset.subset_inter hYZ (hYY ▸ hYZ')) (f := fun z => (if z ∈ Y then e z else 0) • dd χ z) fun z _ hz => by simp [hz]]
      exact Finset.sum_congr rfl fun z hz => by simp [hz]
  · have key : ∀ {X : Finset (ℤ × B)}, Z ∩ Z' ⊆ X → v ∈ pos χ (Z ∩ Z') → v ∈ pos χ X := by
      rintro X hX ⟨e, he, hv⟩
      refine ⟨fun z => if z ∈ Z ∩ Z' then e z else 0, fun z _ => ?_, ?_⟩
      · dsimp only; split_ifs with hz
        · exact he z hz
        · exact le_rfl
      · rw [hv, ← Finset.sum_subset hX (f := fun z => (if z ∈ Z ∩ Z' then e z else 0) • dd χ z) fun z _ hz => by rw [ite_eq_right hz, zero_smul]]
        exact Finset.sum_congr rfl fun z hz => by rw [ite_eq_left hz]
    exact fun hv => ⟨key Finset.inter_subset_left hv, key Finset.inter_subset_right hv⟩

include hM hω in
theorem pos_sub {Z Z' : Finset (ℤ × B)} (h : Fam χ ω (s - 1) Z) (h' : Fam χ ω (s - 1) Z') (he : pos χ Z = pos χ Z') : Z ⊆ Z' := by
  have h1 : (∑ z ∈ Z, (1 : ℝ) • dd χ z) ∈ pos χ Z' := he ▸ ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩
  obtain ⟨e', he', hv'⟩ := h1
  obtain ⟨Y', hYZ', -, hY', hp', hs'⟩ := trim cs χ ω s h' he' hv'
  obtain ⟨hYY, -⟩ := FANCONE.unitProof_FANCONE.1 B W M cs hM χ ω hω s _ Z Y' (fun _ => 1) e' ⟨h, fun _ _ => one_pos, rfl⟩ ⟨hY', hp', hs'⟩
  exact hYY ▸ hYZ'

include hM hω in
theorem cover (v : B →₀ ℝ) : ∃ Z, Fam χ ω (s - 1) Z ∧ v ∈ pos χ Z := by
  obtain ⟨Z, e, hZ, he, hv⟩ := (FANPLACE.unitProof_FANPLACE.2.2.2.2.2.1 B W M cs hM χ ω hω s v).1
  exact ⟨Z, hZ, e, fun z hz => (he z hz).le, hv⟩

include hM hω in
theorem indep {Z : Finset (ℤ × B)} (h : Fam χ ω (s - 1) Z) : LinearIndependent ℝ (fun z : Z => dd χ z) :=
  (FANPLACE.unitProof_FANPLACE.2.2.2.2.1 B W M cs hM χ ω hω (s - 1) Z h).2.1

include hM hω in
theorem extend {Z : Finset (ℤ × B)} (h : Fam χ ω (s - 1) Z) : ∃ F, Fam χ ω (s - 1) F ∧ Z ⊆ F ∧ F.card = Fintype.card B := by
  classical
  let O : LinearOrder (ℤ × B) := linearOrderOfSTO (WellOrderingRel (α := ℤ × B))
  let Φ : Finset (Finset (ℤ × B)) := ((Finset.Icc (s - 1) (s - 1 + χ.order + 1) ×ˢ (Finset.univ : Finset B)).powerset).filter fun Z => Fam χ ω (s - 1) Z
  have hΦ : ∀ Z, Z ∈ Φ ↔ Fam χ ω (s - 1) Z := fun Z => by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun h => h.2, fun h => ⟨fun z hz => ?_, h⟩⟩
    rw [Finset.mem_product, Finset.mem_Icc]
    exact ⟨(h.1 z hz).2, Finset.mem_univ _⟩
  have hF : @IsCompleteFan (B →₀ ℝ) _ _ (ℤ × B) O ⊤ (dd χ) Φ := by
    refine ⟨⟨(hΦ _).2 ⟨fun x hx => absurd hx (Finset.notMem_empty x), fun x hx => absurd hx (Finset.notMem_empty x)⟩, fun Z hZ Y hY => (hΦ _).2 (fam_mono cs χ ω _ ((hΦ _).1 hZ) hY)⟩,
      fun _ _ _ _ => Submodule.mem_top, fun Z hZ => indep cs hM χ ω hω s ((hΦ _).1 hZ), fun Z hZ Z' hZ' => ?_, fun v _ => ?_⟩
    · have h2 : coneOf (dd χ) Z ∩ coneOf (dd χ) Z' = coneOf (dd χ) (Z ∩ Z') := pos_inter cs hM χ ω hω s ((hΦ _).1 hZ) ((hΦ _).1 hZ')
      convert h2
    · obtain ⟨Z, hZ, hv⟩ := cover cs hM χ ω hω s v
      exact ⟨Z, (hΦ _).2 hZ, hv⟩
  obtain ⟨F, hFΦ, hZF, hc⟩ := @pure_fan (B →₀ ℝ) _ _ _ (ℤ × B) O (dd χ) Φ hF Z ((hΦ _).2 h)
  exact ⟨F, (hΦ _).1 hFΦ, hZF, by rw [hc, Module.finrank_finsupp_self]⟩
end Fan

theorem fan : FAN := by
  intro B W _ _ M _ _ cs hM χ ω hω s
  refine ⟨fun Z hZ Y hY => fam_mono cs χ ω _ hZ hY, fun Z hZ => indep cs hM χ ω hω s hZ, fun Z Z' hZ hZ' => pos_inter cs hM χ ω hω s hZ hZ', cover cs hM χ ω hω s,
    fun Z Z' hZ hZ' he => Finset.Subset.antisymm (pos_sub cs hM χ ω hω s hZ hZ' he) (pos_sub cs hM χ ω hω s hZ' hZ he.symm), fun Z hZ => ?_⟩
  obtain ⟨F, hF, hZF, hc⟩ := extend cs hM χ ω hω s hZ
  exact ⟨hc ▸ Finset.card_le_card hZF, F, hF, hZF, hc⟩

theorem radius : RADIUS := by
  intro B W _ _ M _ _ cs hM χ
  have main : ∀ b : B → B →₀ ℝ, Lists χ b → Lists χ (fun j => Rphi χ (b j)) ∧ IsWindow χ (fun j => Rphi χ (b j)) b (-1) ∧
      ∀ U D : Module.End ℝ (cutSeq χ (fun j => Rphi χ (b j)) b (-1)), IsUp χ (fun j => Rphi χ (b j)) b (-1) U → IsDn χ (fun j => Rphi χ (b j)) b (-1) D →
        ∀ m : ℝ, LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ (fun j => Rphi χ (b j)) b (-1))) - (U + D)) =
          (Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval m ^ Fintype.card B := by
    intro b hb
    have hW : IsWindow χ (fun j => Rphi χ (b j)) b (-1) := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [(num_R cs χ hM (mem_ap cs χ hb j)).1]; simp
      · intro i _ hij; simp [Matrix.one_apply_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    refine ⟨lists_R cs χ hM hb, hW, fun U D hU hD m => ?_⟩
    have hdet := (((unitProof_FANCHAR B W M cs hM χ).1 _ _ (lists_R cs χ hM hb) hb).2 _ hW).2.2 U D hU hD |>.1 m
    have hB : brM χ (fun j => Rphi χ (b j)) b (-1) m = -((Polynomial.Chebyshev.S ℝ (χ.order : ℤ)).eval m • (1 : Matrix B B ℝ)) := by
      ext i j
      unfold brM Eab
      rw [Matrix.of_apply, Matrix.neg_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [(num_R cs χ hM (mem_ap cs χ hb i)).2, show (levIdx χ (b i) : ℤ) + 1 - (levIdx χ (b i) - χ.order) - 1 = χ.order by ring, mul_neg]
      · rw [Matrix.one_apply_ne hij]; simp
    rw [hB, Matrix.det_neg, Matrix.det_neg, Matrix.det_smul, Matrix.det_one, mul_one, mul_one] at hdet
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hdet).symm
  refine ⟨⟨?_, fun m hm => ?_⟩, main⟩
  · have h1 := Polynomial.Chebyshev.S_two_mul_real_cos (Real.pi / ((χ.order : ℝ) + 1)) (χ.order : ℤ)
    have h2 : 0 < Real.sin (Real.pi / ((χ.order : ℝ) + 1)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast SGINST.two_le_order cs χ hM
      exact div_lt_self Real.pi_pos (by linarith)
    rw [show (((χ.order : ℤ) : ℝ) + 1) * (Real.pi / ((χ.order : ℝ) + 1)) = Real.pi by push_cast; field_simp, Real.sin_pi] at h1
    exact (mul_eq_zero.1 h1).resolve_right h2.ne'
  · obtain ⟨C, hC⟩ := exists_cluster cs χ
    obtain ⟨b, hb, -⟩ := exists_list cs χ hC
    obtain ⟨hR, hW, hd⟩ := main b hb
    obtain ⟨-, ⟨hf, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, hb2⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 _ _ hR hb).2 _ hW
    have : Nonempty B := hM.1
    have h0 := hd U D hU hD m
    rw [hm, zero_pow Fintype.card_ne_zero, det_gen] at h0
    have h3 : Module.End.HasEigenvalue ((U + D).baseChange ℂ) (m : ℂ) := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange]
      exact Polynomial.IsRoot.map (f := algebraMap ℝ ℂ) (x := m) h0
    have h4 := (hb2 U D hU hD).2 _ h3
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    exact (le_abs_self m).trans h4

theorem spheres : SPHERES := by
  intro Q w
  obtain ⟨k, hk, hS⟩ := (P7C55S.unitProof_P7C55S Q Refl.S w).1
  obtain ⟨k', hk', hSR⟩ := (P7C55S.unitProof_P7C55S Q Refl.SR w).1
  have h : SG2.NF Q Refl.S w = SG2.NF Q Refl.SR w := (P6THMB.unitProof_P6THMB Q w).2.2
  rw [← hk, ← hk'] at h
  have hkk : k = k' := by exact_mod_cast h
  subst hkk
  exact ⟨k, fun F => match F with
    | Refl.S => hS
    | Refl.SR => hSR⟩

theorem unitProof_FANREST : UNIT_FANREST := ⟨fan, radius, spheres⟩
end FANREST
