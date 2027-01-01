/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.MainTheorems.Dihedral

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem C of the short paper on the doubled cluster fan, in one statement
-/

set_option linter.all false

namespace SHORTFAN
open F1 F16 F74 F18 ClusterFan.Challenge ClusterFan.MainTheorems

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- the isomorphism of homology and cohomology for each reflection, with the maps of the statement -/
theorem duality {ρ σ : Equiv.Perm (Vt cs χ)} (hρ : ∀ v, (ρ v).1 = Rx χ v.1) (hσ : ∀ v, (σ v).1 = Sx χ v.1) (F : Equiv.Perm (Vt cs χ))
    (hF : F ∈ Subgroup.closure ({ρ, σ} : Set (Equiv.Perm (Vt cs χ)))) (hn : F ∉ Subgroup.zpowers ρ) (w : W) (i : ℤ) :
    Nonempty (homology (KF cs χ F w) i ≃ₗ[ℤ] cohomology (KF cs χ (ρ⁻¹ * F) w) ((dimSq cs w : ℤ) - 2 - i)) := by
  have hK : ∀ G : Equiv.Perm (Vt cs χ), REFLX.KF (QQ cs χ hM) G w = ClusterFan.Challenge.KF cs χ G w := fun G =>
    (KF_congr cs χ G w (T := REFLX.mp (QQ cs χ hM) G w) fun v hv => by
      obtain ⟨h, e⟩ := after_eq cs χ G w hv
      have h' : act (QQ cs χ hM).cs w v ∈ verts (cpf (QQ cs χ hM).cs (QQ cs χ hM).chi) := h
      have e' : REFLX.mp (QQ cs χ hM) G w v = (G ⟨act cs w v, h⟩).1 := dite_eq_left h'
      rw [e, e']).symm
  obtain ⟨(R : Equiv.Perm (Vt cs χ)), (S : Equiv.Perm (Vt cs χ)), hR, hS, h2⟩ := REFLX.unitProof_REFLX.1 (QQ cs χ hM)
  have eR : R = ρ := Equiv.ext fun v => Subtype.ext ((hR v).trans (hρ v).symm)
  have eS : S = σ := Equiv.ext fun v => Subtype.ext ((hS v).trans (hσ v).symm)
  rw [eR, eS] at h2
  obtain ⟨-, h, -⟩ := h2 F hF hn w _ (dimSq_eq cs w)
  have k1 := hK F
  have k2 := hK (ρ⁻¹ * F)
  rw [← k1, ← k2]; exact h i
end

/-- **Theorem C (fixed complexes), in one statement.**

SOURCE: the short paper on the doubled cluster fan, Theorem C (label `thm:C`). `ClusterFan.Solution.Theorem_Main` has all parts of it except the isomorphism of homology and cohomology in part (2);
`ClusterFan.Corollary_6_10_a` has this isomorphism for each reflection, for other forms of the maps.

HAND PROOF. The maps `ρ`, `σ` of the two theorems are equal, because their values at each vertex are those of `Rx` and `Sx`. The complexes of the two theorems are equal, because the two maps `F ∘ w` agree at each vertex of `CPF(W)`.
So the two theorems together give the statement. The isomorphism itself is Alexander duality in the triangulated sphere `S^(d-1)` for the two complementary induced subcomplexes `K(F, w)` and `K(R^(-1) F, w)`.

FIDELITY. `ρ`, `σ` are the maps `R`, `S_1` on the vertices of `CPF(W)` (`IsRS`). `KF cs χ F w` is `K(F, w)`: `PosetIso` says that its face poset is the poset of the faces `τ` with `(F ∘ w)(τ) = τ`. `IsGood` is: pure, homotopy
Cohen-Macaulay, Cohen-Macaulay over `ℤ`, and the link of each face, the empty face included, is homotopy equivalent to a wedge of spheres of its dimension. Part (1): `mult cs χ j w` is the multiplicity of `exp(-2πij/(h + 2))`
as an eigenvalue of `w`. Part (2): "reflection" is "not a power of `ρ`"; `Sig` is a complex whose realization is homeomorphic to the unit sphere of `ℝ^d`. Homology and cohomology are reduced and over `ℤ`. -/
theorem theorem_C (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hM : IsIrreducible M) :
    ∃ ρ σ : Equiv.Perm (Vt cs χ), IsRS cs χ ρ σ ∧ ∀ F ∈ Subgroup.closure ({ρ, σ} : Set (Equiv.Perm (Vt cs χ))), ∀ w : W,
      (IsComplex (KF cs χ F w) ∧ FANGAPB.PosetIso (cpf cs χ) {after cs χ F w} (KF cs χ F w) ∧ IsGood (KF cs χ F w)) ∧
      -- (1)
      (∀ j : ℤ, F = ρ ^ j → dim (KF cs χ F w) = (mult cs χ j w : ℤ) - 1) ∧
      -- (2)
      (F ∉ Subgroup.zpowers ρ →
        (∃ (V : Type) (_ : LinearOrder V) (Sig : Finset (Finset V)) (P₁ P₂ : Finset V), IsComplex Sig ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = verts Sig ∧
          Nonempty (P7C55S.Realization Sig ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (dimSq cs w))) 1) ∧
          SimpIso (induced Sig P₁) (KF cs χ F w) ∧ SimpIso (induced Sig P₂) (KF cs χ (ρ⁻¹ * F) w)) ∧
        (∀ i : ℤ, Nonempty (homology (KF cs χ F w) i ≃ₗ[ℤ] cohomology (KF cs χ (ρ⁻¹ * F) w) ((dimSq cs w : ℤ) - 2 - i))) ∧
        dim (KF cs χ F w) + dim (KF cs χ (ρ⁻¹ * F) w) = (dimSq cs w : ℤ) - 2) := by
  obtain ⟨ρ, σ, hRS, h⟩ := sol_Main B W M cs χ hM
  refine ⟨ρ, σ, hRS, fun F hF w => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h F hF w
  exact ⟨h1, fun j hj => (h2 j hj).1, fun hn => ⟨(h3 hn).1, duality cs χ hM hRS.rot hRS.refl F hF hn w, (h3 hn).2⟩⟩

end SHORTFAN
