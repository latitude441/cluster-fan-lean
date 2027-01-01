/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Mirrorsplit
public import Library.Steps.Periodcite

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Statements for Section 8 and Appendix B of the geometry paper

Lemma 8.3 with its printed clauses only, Lemmas B.4, B.5 and B.6, and a second proof of Theorem 8.7, which follows the printed proof. The numbers are those of the present text of *Convex polytopes and cluster stability spaces from doubled cluster fans*.
-/

open Topology Filter

namespace ClusterFan
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open FANCHAR (Lists)
open JOIN68 (IsPi)

section Mirrors
variable (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- Lemma 8.3 of the geometry paper, the printed clauses only: for `(φ, ψ) = Π(z)` the three conditions are equivalent. No cited theorem. -/
theorem Mirror_lemma (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (P : VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ) (hP : VIII10C.IsPi cs χ k P) (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (hA : VIII10C.Belongs χ A s₀ e) (θ : VIII10C.TT cs χ → A.X)
    (hθ : VIII10C.IsTheta cs χ A s₀ e θ) (z : VC cs) :
    [VIII10C.Mir1 cs z, VIII10C.Mir2 cs χ (P z).1.1 (P z).2.1, (θ (P z).1, θ (P z).2) ∉ A.S].TFAE :=
  MIRRORLEM.mirror_lemma B W M cs hM χ ω hω k hk P hP A s₀ e hA θ hθ z

/-- The objects of Lemma 8.3 exist: the map `Π`, an exchange graph that belongs to `W`, and the map `ϑ`; `Π` and `ϑ` are unique. -/
theorem Mirror_lemma_data (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    (∃! P, VIII10C.IsPi cs χ k P) ∧
    (∀ (c b : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ c → Lists χ b → FANCHAR.IsWindow χ c b G → ∀ (x : B → ℝ) (i : B), VIII10C.qC cs χ c (∑ j, Finsupp.single (b j) (x j)) i = ∑ j, G i j * x j) ∧
    (∃ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), VIII10C.Belongs χ A s₀ e) ∧
    ∀ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), VIII10C.Belongs χ A s₀ e → (∃! θ, VIII10C.IsTheta cs χ A s₀ e θ) ∧ ∀ θ, VIII10C.IsTheta cs χ A s₀ e θ → Function.Bijective θ :=
  MIRRORLEM.mirror_objects B W M cs hM χ ω hω k hk

end Mirrors

section Charts
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {P : VC cs → TT χ × TT χ} (hP : IsPi cs χ k P)

include hM hk hP

/-- Lemma B.4 of the geometry paper. (1) There are a cluster `C_* ⊇ supp ψ₀` with `Π(z₀) ∈ U(C_*, A₀)` and a facet over `C_*` at `z₀`. (2) For such a cluster and facet the flat chart `Q` exists, and each flat chart is `i · conj (w_(C_*) ∘ Π)` near `z₀`. No cited theorem. -/
theorem Flat_chart_compare {z₀ : VC cs} (h0 : z₀ ∈ Reg cs) :
    (∃ (c : B → B →₀ ℝ) (hc : Lists χ c), (∀ v : Lbl cs, (P z₀).2.1 v ≠ 0 → ∃ i, c i = v.1) ∧ P z₀ ∈ FLISO3.UA χ hc (Finset.univ.filter fun i => (P z₀).2.1 (CLHALF.lab hc i) ≠ 0) ∧ ∃ g : W, z₀ ∈ APPB.St cs χ k c g) ∧
    ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) (g : W), P z₀ ∈ FLISO3.UA χ hc β → z₀ ∈ APPB.St cs χ k c g →
      (∃ Q, APPB.IsFlatChart k P z₀ hc g Q) ∧
      ∀ Q, APPB.IsFlatChart k P z₀ hc g Q → ∀ K, FLISO3.IsK χ c K → ∀ᶠ z in 𝓝 z₀, ∀ i, Q z i = Complex.I * starRingEnd ℂ (FLISO3.wC χ c K (P z) i) :=
  APPB.compare hM hk hP h0

/-- The space `M°` of Appendix B of the geometry paper: near a regular point a flat chart is a homeomorphism onto an open set, and two flat charts differ near a point by a real invertible matrix. So the flat charts are the charts of a complex structure. No cited theorem. -/
theorem Flat_chart_atlas {z₀ : VC cs} (h0 : z₀ ∈ Reg cs) {c : B → B →₀ ℝ} (hc : Lists χ c) {g : W} (hg : z₀ ∈ APPB.St cs χ k c g) {Q : VC cs → B → ℂ} (hQ : APPB.IsFlatChart k P z₀ hc g Q) :
    (∃ e : OpenPartialHomeomorph (Reg cs) (B → ℂ), (⟨z₀, h0⟩ : Reg cs) ∈ e.source ∧ ∀ z ∈ e.source, e z = Q z.1) ∧
    ∀ᶠ z₁ in 𝓝 z₀, ∀ (_ : z₁ ∈ Reg cs) (c₁ : B → B →₀ ℝ) (hc₁ : Lists χ c₁) (g₁ : W) (_ : z₁ ∈ APPB.St cs χ k c₁ g₁) (Q₁ : VC cs → B → ℂ), APPB.IsFlatChart k P z₁ hc₁ g₁ Q₁ →
      ∃ N : Matrix B B ℝ, IsUnit N ∧ ∀ᶠ z in 𝓝 z₁, Q₁ z = (N.map ((↑) : ℝ → ℂ)).mulVec (Q z) :=
  APPB.flat_atlas hM hk hP h0 hc hg hQ

/-- Lemma B.5 of the geometry paper: `Π` maps `V_ℂ^reg` onto `S_W` as a covering map, its fibres are the orbits of `W`, and in a flat chart it is antiholomorphic. No cited theorem. -/
theorem Flat_chart_cover :
    (∀ z : VC cs, P z ∈ CS χ ↔ z ∈ Reg cs) ∧
    (∀ h : ∀ z : Reg cs, P z.1 ∈ CS χ, IsCoveringMap (fun z : Reg cs => (⟨P z.1, h z⟩ : CS χ)) ∧ IsQuotientCoveringMap (fun z : Reg cs => (⟨P z.1, h z⟩ : CS χ)) W ∧ Function.Surjective (fun z : Reg cs => (⟨P z.1, h z⟩ : CS χ))) ∧
    (∀ z z' : Reg cs, P z.1 = P z'.1 ↔ ∃ g : W, g • z' = z) ∧
    ∀ z₀ ∈ Reg cs, ∀ (c' : B → B →₀ ℝ) (hc' : Lists χ c') (g : W), z₀ ∈ APPB.St cs χ k c' g → ∀ Q, APPB.IsFlatChart k P z₀ hc' g Q →
      ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) (K : B → Lbl cs → ℝ), FLISO3.IsK χ c K → P z₀ ∈ FLISO3.UA χ hc β →
        ∃ L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ), ∀ᶠ z in 𝓝 z₀, ∀ i, FLISO3.wC χ c K (P z) i = starRingEnd ℂ (L (Q z) i) :=
  APPB.pi_cover hM hk hP

end Charts

section Flat
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- Lemma B.6(1) of the geometry paper: the flat functions near a regular point are the holomorphic solutions of the system of Section 8. No cited theorem. -/
theorem Flat_functions_solutions (hM : IsIrreducible M) (e : Reg cs) (f : (B → ℂ) → ℂ) : APPB6.IsFlatFunction cs χ f (vc cs e.1) ↔ FLISO3.IsSolP cs χ f (vc cs e.1) :=
  APPB6.flat_functions hM e f

/-- Lemma B.6(2) of the geometry paper: if `f` is a solution near the conjugate of `x₀`, then `x ↦ conj f(conj x)` is a solution near `x₀`. No cited theorem. -/
theorem Flat_functions_conjugate (e : Reg cs) (f : (B → ℂ) → ℂ) (h : FLISO3.IsSolP cs χ f (FLISO3.bar (vc cs e.1))) :
    FLISO3.IsSolP cs χ (fun x => starRingEnd ℂ (f (FLISO3.bar x))) (vc cs e.1) :=
  APPB6.conj_solution e f h

/-- Theorem 8.7 of the geometry paper by its printed proof. `PERIODCITE.FullPeriod cs χ 1` is the cited part of Proposition A.13 of the paper on Milnor fibres, at the level `1`, in the words of the repository of that paper, where it has a formal proof. The conclusion is that of `Theorem_10_9_b`, which has no hypothesis and another proof. -/
theorem Complex_structure_printed (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (hA : PERIODCITE.FullPeriod cs χ 1) : FLISO3.S_hol cs hM χ :=
  PERIODCITE.stab_hol_cited cs hM χ hA

end Flat
end ClusterFan
