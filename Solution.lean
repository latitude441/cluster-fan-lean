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

Each theorem has the name and the type of the theorem in `Challenge.lean`. The proofs use the library theorems for the sign law (`ClusterFan.MainTheorems.sol_A`), for the fan
(`ClusterFan.MainTheorems.sol_B`) and for the fixed complexes (`SHORTFAN.theorem_C`), and the comparison of the definitions in `ShortFan/Bridge.lean`.
-/

namespace DoubledFan

open F16 ShortFan.Bridge

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## The theorems -/

/-- The action of `W` on `V` by reflections exists, for each Coxeter system. So the hypothesis `IsAction` below can be satisfied. -/
theorem action_exists (B W : Type) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) :
    ∃ ρ : Representation ℝ W (B →₀ ℝ), IsAction cs ρ := 
  ⟨F16.CoxeterSystem.geometricRepresentation cs, rep_simple cs⟩

/-- The colouring of the paper exists, for each finite irreducible `W`. -/
theorem colouring_exists (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) : Nonempty (Bicolouring cs) := 
  (FUSSCLASS.unitProof_FUSSCLASS B W M cs hM).1

/-- **Theorem A (the doubled cluster fan).** `|W| Cat(W)²` is the number of the maximal cones, with `Cat(W)` the number of clusters. -/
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

/-- **Theorem B (sign law).** For two clusters, given by lists `a`, `b`, the numbers `G` and `E` of the paper exist and are unique, `det G ≠ 0`,
and for `0 < θ < π/(h + 1)` the determinant of `sin(θ E_ab) G_ab` is not zero and has the sign of `det G`. For each `W` there is a pair of
clusters for which this determinant is zero at `θ = π/(h + 1)`. -/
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

/-- **Theorem C (fixed complexes).** A reflection of the dihedral group is an element that is no power of `R`. Homology and cohomology are
reduced and integral. -/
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
