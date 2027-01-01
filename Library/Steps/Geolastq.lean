/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sympolyeq
public import Library.Steps.Fussclass

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of the two present papers. -/

namespace FANGAP

open F1 F16 F74 FANZETA FANPOLY SYMPOLY SYMPOLYEQ

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- the simplicial complex `Xi` of the doubled cluster fan has a facet, and the space of each polytope with this boundary complex has the dimension `2n` -/
theorem finrank_of_boundary {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M)
    {χ : Bicolouring cs} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {φ : XiVtx B → X} {P : Set X} (hP : IsBoundaryIso (Xi cs χ ω k) φ P) :
    Module.finrank ℝ X = 2 * Fintype.card B := by
  have hF := FANTIGHT.fan hω hM hk
  have hψ := polytope_fan hF.1 hP
  obtain ⟨c0, hc0, -⟩ := hF.2.2.2.2 0 trivial
  obtain ⟨c, hc, -⟩ := FUSSCLASS.facet_over hc0
  rw [← FANUNIQ.fan_card hψ hc, FANUNIQ.fan_card hF hc, Module.finrank_prod, Module.finrank_finsupp_self]
  ring

theorem strict_of_acts {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M)
    {χ : Bicolouring cs} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {φ : XiVtx B → X} {P : Set X} (hb : IsBoundaryIso (Xi cs χ ω k) φ P)
    {S : W → X →ᵃ[ℝ] X} {Z C : X →ᵃ[ℝ] X} (hS : ∀ w, ActsAs cs χ ω k φ (wmul cs w) (S w)) (hZ : ActsAs cs χ ω k φ (fun z => zmul χ (zmul χ z)) Z)
    (hC : ActsAs cs χ ω k φ conj C) : HasStrictlyConvex cs χ ω k := by
  obtain ⟨Θ, h1, -, -, -, -, -⟩ := unitProof_SYMPOLY B W M cs hM χ ω hω k hk X (finrank_of_boundary hM hω hk hb) φ P hb S Z C hS hZ hC
  have hF := FANTIGHT.fan hω hM hk
  set p := bary (Xi cs χ ω k) φ
  choose! t ht0 ht using h1
  have h2 : ∀ c, ∃ (l : X →ₗ[ℝ] ℝ) (a : ℝ), c ∈ Xi cs χ ω k → l p < a ∧ (∀ v ∈ F16.verts (Xi cs χ ω k), l (φ v) ≤ a) ∧ ∀ v ∈ F16.verts (Xi cs χ ω k), (v ∈ c ↔ l (φ v) = a) := fun c => by
    by_cases hc : c ∈ Xi cs χ ω k
    · obtain ⟨l, a, h3, h4, h5⟩ := face_functional hF.1 hb hc
      exact ⟨l, a, fun _ => ⟨bary_lt h3 h4, h3, h5⟩⟩
    · exact ⟨0, 0, fun h => absurd h hc⟩
  choose l a hla using h2
  refine strict_of_fun hω hM hk (fun c => (a c - l c p)⁻¹ • (l c).comp (Θ : VC B →ₗ[ℝ] X)) (fun v => (t v)⁻¹) fun c hc v hv => ?_
  obtain ⟨h3, h4, h5⟩ := hla c (Finset.mem_filter.1 hc).1
  have h6 : 0 < a c - l c p := sub_pos.2 h3
  have h7 := ht0 v hv
  have h8 : l c (Θ (xiRay χ k v)) = (t v)⁻¹ * (l c (φ v) - l c p) := by
    have := congrArg (l c) (ht v hv)
    rw [map_sub, map_smul, smul_eq_mul] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ h7.ne', one_mul]
  have h9 : ((a c - l c p)⁻¹ • (l c).comp (Θ : VC B →ₗ[ℝ] X)) (xiRay χ k v) = (t v)⁻¹ * ((a c - l c p)⁻¹ * (l c (φ v) - l c p)) := by
    show (a c - l c p)⁻¹ • l c (Θ (xiRay χ k v)) = _
    rw [h8, smul_eq_mul]; ring
  have hv' := mem_vtx.2 hv
  have ht1 : 0 < (t v)⁻¹ := inv_pos.2 h7
  rw [h9]
  constructor
  · refine mul_le_of_le_one_right ht1.le ?_
    rw [inv_mul_le_iff₀ h6, mul_one]
    linarith [h4 v hv']
  · rw [h5 v hv', mul_eq_left₀ ht1.ne', inv_mul_eq_iff_eq_mul₀ h6.ne', mul_one]
    exact ⟨fun e => by linarith, fun e => by linarith⟩

/--
**The last sentence of Question 7.1.**

Source: geometry paper, Section 7, Question 7.1: if `n ≥ 3` and `W` is not of type `A_3`, `A_4` or `B_3`, no convex polytope whose boundary complex is isomorphic to the simplicial complex of `Fan(W)` has all the symmetries
(`W`, multiplication by `ζ²`, complex conjugation, by affine maps that act on the vertices as on the rays of the fan).

What it says. `W` is a finite irreducible Coxeter group with at least three nodes, not of type `A_3`, `A_4`, `B_3` up to the names of the nodes. For each two-colouring `χ`, the weights `ω`, each decoration `k` (these fix the notation of
the fan; they exist by `data_exist`), each real space `X` of finite dimension, each set `P` in `X` and each isomorphism `φ` from the complex `Xi` of the fan onto the boundary complex of the polytope `P`, the maps do not all exist: there
are no affine maps `S w` (`w` in `W`), `Z`, `C` of `X` that act on the points `φ v` as `w`, `ζ²` and the conjugation act on the rays. All five hypotheses on `W` are the printed ones.

Proof. A facet of the boundary complex has `2n` vertices, so `X` has dimension `2n` (`finrank_of_boundary`; the dimension is not assumed). By Theorem 7.4 of the paper (`thm:sympoly`, `SYMPOLY`), with the barycentre as the origin the
fan of the faces of `P` is the image of `Fan(W)` under a linear isomorphism. So a strictly convex function that is linear on the cones exists (`strict_of_acts`). But a group with `n ≥ 3` that is not on the list has more than ten
reflections (`FUSSCLASS.many`), and then the rigidity theorem (`FANRAD`) says that no such function exists.

What it does not say. It does not say that a polytope with this boundary complex exists or not (this is the open question), and it does not say that one of the symmetries alone is impossible. The polytope spans `X`; a polytope in a larger
space is covered through its affine span. "More than ten reflections" uses the library's theorem on the shapes of Coxeter diagrams, not a computation over a list of groups.
-/
theorem question_last_sentence (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hn : 3 ≤ Fintype.card B) (hA3 : ¬ FUSSCLASS.OfType M (_root_.CoxeterMatrix.A 3)) (hA4 : ¬ FUSSCLASS.OfType M (_root_.CoxeterMatrix.A 4))
    (hB3 : ¬ FUSSCLASS.OfType M (_root_.CoxeterMatrix.B 3)) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] (φ : XiVtx B → X) (P : Set X) (hP : IsBoundaryIso (Xi cs χ ω k) φ P) :
    ¬ ∃ (S : W → X →ᵃ[ℝ] X) (Z C : X →ᵃ[ℝ] X), (∀ w, ActsAs cs χ ω k φ (wmul cs w) (S w)) ∧
        ActsAs cs χ ω k φ (fun z => zmul χ (zmul χ z)) Z ∧ ActsAs cs χ ω k φ conj C := by
  rintro ⟨S, Z, C, hS, hZ, hC⟩
  have hs : ¬ FANEND.SmallType M := fun h => by
    rcases FUSSCLASS.listed_one.2 h with h | h | ⟨-, h | h⟩
    · omega
    · exact hA3 h
    · exact hA4 h
    · exact hB3 h
  obtain ⟨h3, h10⟩ := FUSSCLASS.many cs hM χ hω hs
  obtain ⟨⟨N, hN, -⟩, h1⟩ := FANRAD.unitProof_FANRAD B W M cs hM h3 h10 χ ω hω
  exact ((h1 N hN).2 k hk).2.1 (strict_of_acts hM hω hk hP hS hZ hC)

/-- The colouring, the weights and the decoration in `question_last_sentence` exist, so that theorem is not empty.
Proof. The library theorem `FANRHO.data_exist` gives a two-colouring and the weights, and `F78.decorationExists_glue` gives a decoration for each two-colouring.
Fidelity. The paper takes these data as given. This theorem is not a printed statement. -/
theorem data_exist (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) :
    Nonempty (Bicolouring cs) ∧ (∃ ω, IsFundamentalWeights M ω) ∧ ∀ χ : Bicolouring cs, ∃ k, IsDecoration cs χ k := by
  obtain ⟨χ0, ω, -, -, hω, -, -⟩ := FANRHO.data_exist B W M cs hM
  exact ⟨⟨χ0⟩, ⟨ω, hω⟩, F78.decorationExists_glue B W M cs hM⟩

end FANGAP
