/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ShortFan.Bridge
public import Library.Steps.Fussclass

@[expose] public section

/-!
# The proofs of the statements of `Challenge.lean`

Each theorem has the name and the type of the theorem in `Challenge.lean`. The proofs use the library theorems for the sign law (`ClusterFan.MainTheorems.sol_A`), for the
fan (`ClusterFan.MainTheorems.sol_B`) and for the fixed complexes (`SHORTFAN.theorem_C`), and the comparison of the definitions in `ShortFan/Bridge.lean`.
-/

namespace DoubledFan

open F16 ShortFan.Bridge

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## The theorems -/

/-- The hypothesis `IsAction` of Theorems A, B and C can be satisfied: for each Coxeter system, finite or not, the action of `W` on `V` with `s_i v = v - 2 (α_i, v) α_i`
exists (the geometric representation). This is a standard fact, compared only to show that the theorems are not empty. -/
theorem action_exists (B W : Type) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) :
    ∃ ρ : Representation ℝ W (B →₀ ℝ), IsAction cs ρ :=
  ⟨F16.CoxeterSystem.geometricRepresentation cs, rep_simple cs⟩

/-- The variable `χ` of Theorems A, B and C can be given a value: the diagram of a finite irreducible `W` has a colouring with two colours such that simple reflections of
the same colour commute. This is a standard fact (the diagram is a tree), compared only to show that the theorems are not empty. -/
theorem colouring_exists (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) : Nonempty (Bicolouring cs) :=
  (FUSSCLASS.unitProof_FUSSCLASS B W M cs hM).1

/-- **Theorem A (the doubled cluster fan).** Let `W` be a finite irreducible reflection group of rank `n`. (1) The cones of `Fan` form a complete simplicial fan in `V ⊗
ℂ`, of real dimension `2n`, with exactly `|W| Cat(W)²` maximal cones, where `Cat(W)` is the number of clusters. The vectors `ρ_1(v)` and `ρ_2(v)`, for the vertices `v` of
`CPF(W)`, are not zero and span pairwise different rays, and each of these rays is a cone of the fan. (2) For each of the two copies, the rays over a set `A` of vertices
span a cone of the fan if and only if `A` is a face of `CPF(W)`. (3) The fan is invariant under `W`, under multiplication by `ζ = exp(πi/(h + 2))` and under complex
conjugation. -/
theorem theorem_A (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (ρ : Representation ℝ W (B →₀ ℝ)) (hρ : IsAction cs ρ) (χ : Bicolouring cs) (hM : IsIrreducible M) :
    -- (1) a complete simplicial fan with `|W| Cat(W)²` maximal cones; the rays are pairwise different, and each ray is a cone of the fan
    (IsCompleteSimplicialFan (Fan ρ χ) ∧
      (maxCones (Fan ρ χ)).ncard = Nat.card W * {C : Finset (B →₀ ℝ) | IsCluster ρ χ C}.ncard ^ 2 ∧
      (∀ (ν ν' : Bool), ∀ v ∈ verts (CPF ρ χ), ∀ v' ∈ verts (CPF ρ χ), hull {ray ρ χ ν v} = hull {ray ρ χ ν' v'} → ν = ν' ∧ v = v') ∧
      ∀ (ν : Bool), ∀ v ∈ verts (CPF ρ χ), ray ρ χ ν v ≠ 0 ∧ hull {ray ρ χ ν v} ∈ Fan ρ χ) ∧
    -- (2) the rays of one copy over a set `A` of vertices span a cone of the fan if and only if `A` is a face of `CPF(W)`
    (∀ (ν : Bool) (A : Finset (CPFVtx B)), A ⊆ verts (CPF ρ χ) →
      (hull (ray ρ χ ν '' (A : Set (CPFVtx B))) ∈ Fan ρ χ ↔ A ∈ CPF ρ χ)) ∧
    -- (3) the fan is invariant under `W`, under multiplication by `ζ` and under complex conjugation
    (∀ w : W, (fun σ => actC ρ w '' σ) '' Fan ρ χ = Fan ρ χ) ∧
    (fun σ => rot B (Real.pi / ((h χ : ℝ) + 2)) '' σ) '' Fan ρ χ = Fan ρ χ ∧
    (fun σ => conj '' σ) '' Fan ρ χ = Fan ρ χ := by
  obtain rfl := rep_unique cs hρ
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := ClusterFan.MainTheorems.sol_B B W M cs χ hM
  rw [Fan_eq χ hM, CPF_eq χ hM, ray_eq]
  refine ⟨⟨h1, h2, fun ν ν' v hv v' hv' h => ?_, fun ν v hv => h4 ν ⟨v, hv⟩⟩, h5, h6, h7, h8⟩
  obtain ⟨e1, e2⟩ := h3 ν ν' ⟨v, hv⟩ ⟨v', hv'⟩ h
  exact ⟨e1, congrArg Subtype.val e2⟩

/-- **Theorem B (sign law).** Let `C` and `D` be clusters, with their elements listed by `a` and `b`. The numbers `G_ab` and `E_ab` defined by `IsGE` exist and are
unique, and `det G ≠ 0`. For every real `θ` with `0 < θ < π/(h + 1)` the determinant of the matrix `sin(θ E_ab) G_ab` is not zero and has the sign of `det G`. The bound
is sharp: for every `W` there is a pair of clusters for which this determinant is zero at `θ = π/(h + 1)`. -/
theorem theorem_B (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (ρ : Representation ℝ W (B →₀ ℝ)) (hρ : IsAction cs ρ) (χ : Bicolouring cs) (hM : IsIrreducible M) :
    (∀ a b : B → B →₀ ℝ, Lists ρ χ a → Lists ρ χ b →
      ∃ (G : Matrix B B ℝ) (E : B → B → ℤ), IsGE ρ χ a b G E ∧ (∀ G' E', IsGE ρ χ a b G' E' → G' = G ∧ E' = E) ∧
        G.det ≠ 0 ∧
        ∀ θ : ℝ, 0 < θ → θ < Real.pi / ((h χ : ℝ) + 1) →
          (Matrix.of fun i j => Real.sin (θ * E i j) * G i j).det ≠ 0 ∧
          SignType.sign (Matrix.of fun i j => Real.sin (θ * E i j) * G i j).det = SignType.sign G.det) ∧
    ∃ (a b : B → B →₀ ℝ) (G : Matrix B B ℝ) (E : B → B → ℤ), Lists ρ χ a ∧ Lists ρ χ b ∧ IsGE ρ χ a b G E ∧
      (Matrix.of fun i j => Real.sin (Real.pi / ((h χ : ℝ) + 1) * E i j) * G i j).det = 0 := by
  obtain rfl := rep_unique cs hρ
  rw [isGE_eq]
  exact ClusterFan.MainTheorems.sol_A B W M cs χ hM

/-- **Theorem C (fixed complexes).** The maps `R` and `S` of `IsRS` exist. Let `F` be an element of the dihedral group that they generate, and let `w ∈ W`. The faces `s`
of `CPF(W)` with `(F ∘ w)(s) = s`, ordered by inclusion, form the face poset of a simplicial complex `K(F, w)`. This complex is pure, homotopy Cohen-Macaulay and
Cohen-Macaulay over `ℤ`, and the link of each of its faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link. (1) If `F
= R^j`, then `dim K(F, w) = s - 1`, where `s ≥ 0` is the multiplicity of `exp(-2πij/(h + 2))` as an eigenvalue of `w`. (2) Let `F` be a reflection, that is, no power of
`R`, and let `d = dim ker(w² - 1)`. There is a triangulation of the sphere `S^(d-1)` whose vertex set is the disjoint union of two sets, such that the subcomplexes
induced on the two sets are isomorphic to `K(F, w)` and to `K(R⁻¹F, w)`. For all `i` the reduced integral homology of `K(F, w)` in degree `i` is isomorphic to the reduced
integral cohomology of `K(R⁻¹F, w)` in degree `d - 2 - i`, and the dimensions of the two complexes have the sum `d - 2`. For the symmetric groups the Cohen-Macaulay
property is the conjecture of Josuat-Vergès (arXiv:2607.04999, Section 8.1). -/
theorem theorem_C (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (ρ : Representation ℝ W (B →₀ ℝ)) (hρ : IsAction cs ρ) (χ : Bicolouring cs) (hM : IsIrreducible M) :
    ∃ R S : Equiv.Perm ↥(verts (CPF ρ χ)), IsRS ρ χ (CPF ρ χ) R S ∧
      ∀ F ∈ Subgroup.closure ({R, S} : Set (Equiv.Perm ↥(verts (CPF ρ χ)))), ∀ w : W,
        -- the invariant faces, ordered by inclusion, form the face poset of a complex, and it has the common properties
        (IsComplex (KF ρ (CPF ρ χ) F w) ∧ PosetIso (CPF ρ χ) (after ρ (CPF ρ χ) F w) (KF ρ (CPF ρ χ) F w) ∧
          IsGood (KF ρ (CPF ρ χ) F w)) ∧
        -- (1) rotations
        (∀ j : ℤ, F = R ^ j → dim (KF ρ (CPF ρ χ) F w) = (mult ρ χ j w : ℤ) - 1) ∧
        -- (2) reflections
        (F ∉ Subgroup.zpowers R →
          (∃ (V : Type) (_ : LinearOrder V) (Sig : Finset (Finset V)) (P₁ P₂ : Finset V),
            IsComplex Sig ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = verts Sig ∧
            Nonempty (↥(Realization Sig) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (dimSq ρ w))) 1) ∧
            SimpIso (induced Sig P₁) (KF ρ (CPF ρ χ) F w) ∧ SimpIso (induced Sig P₂) (KF ρ (CPF ρ χ) (R⁻¹ * F) w)) ∧
          (∀ i : ℤ, Nonempty (homology (KF ρ (CPF ρ χ) F w) i ≃ₗ[ℤ]
            cohomology (KF ρ (CPF ρ χ) (R⁻¹ * F) w) ((dimSq ρ w : ℤ) - 2 - i))) ∧
          dim (KF ρ (CPF ρ χ) F w) + dim (KF ρ (CPF ρ χ) (R⁻¹ * F) w) = (dimSq ρ w : ℤ) - 2) := by
  obtain rfl := rep_unique cs hρ
  obtain ⟨R, S, hRS, h⟩ := SHORTFAN.theorem_C B W M cs χ hM
  rw [CPF_eq χ hM]
  refine ⟨R, S, ?_, fun F hF w => ?_⟩
  · exact { zeta := by rw [ray_eq]; exact hRS.zeta
            conjugation := by rw [ray_eq]; exact hRS.conj
            aut := hRS.aut
            comm := hRS.comm
            dihedral := hRS.dih }
  · obtain ⟨⟨a1, ⟨a2, a2'⟩, a3⟩, h1, h2⟩ := h F hF w
    refine ⟨⟨a1, ⟨?_, a2'⟩, isGood_of a3⟩, h1, fun hn => ?_⟩
    · have e : {s | s ∈ F16.cpf cs χ ∧ s.image (ClusterFan.Challenge.after cs χ F w) = s}
          = {τ | τ ∈ F16.cpf cs χ ∧ ∀ T ∈ ({ClusterFan.Challenge.after cs χ F w} : Set (CPFVtx B → CPFVtx B)), τ.image T = τ} := by
        ext s; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
      have a4 := a2
      rw [← e] at a4
      exact a4
    · obtain ⟨⟨V, i0, Sig, P₁, P₂, b1, b2, b3, ⟨b4⟩, b5, b6⟩, c1, c2⟩ := h2 hn
      exact ⟨⟨V, i0, Sig, P₁, P₂, b1, b2, b3, ⟨(S9Top.realHomeo b1).symm.trans b4⟩, b5, b6⟩, c1, c2⟩

end DoubledFan
