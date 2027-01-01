/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clmfd
public import Library.Steps.Clcross
public import Library.Steps.Reduceall
public import Library.Steps.Clbase
public import Library.Steps.Join68
public import Library.Steps.Viii10c
public import Library.Steps.Clbelt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
open Topology Filter
open scoped Manifold ContDiff
namespace HOLALL
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP

/-- "Analytic" (`ω`) is over `ℂ`.
(1) `HolForm`: there is a period map `Orb → S`: a homeomorphism that pulls the flat functions of `S` back to the space `Sol(W)`.
(2) There is a biholomorphic map `Ψ : Orb → S` whose chart coordinates are elements of `Sol(W)`. So `S` and `V_ℂ^reg / W` are isomorphic complex manifolds. For this map:
(3) the composition `V_ℂ^reg → Orb → S` is a local biholomorphism and a covering map, the quotient by the free action of `W`;
(4) `Ψ` is an isomorphism of the fundamental groups at each point;

Source. Main Theorem D, Theorem 7.6(2), and a part of Theorem 7.6(3) and (4), of the paper on the
geometry of the doubled cluster fan.

Hand proof. The main step is a homeomorphism Phi from V_C^reg/W onto S_W with this property: near each regular point
the flat charts, pulled back by Phi, are holomorphic with invertible derivative, and their coordinates span the
solutions of the differential system Sol(W). In rank 1 it is written down explicitly. In rank at least 2, take a basis
p of solutions adapted to the fundamental weights. A base step gives a flat map on one tube, the product of n upper
half-planes, whose value and frame are fixed at one point of a turned chamber. A gluing step gives such a map for each
cluster along the flips and shows that two neighbours agree on their common wall. Together the maps cover S_W; the
covering has one sheet, because the map is known on the real points of the base cluster. Its inverse is Phi. From Phi:
it is a homeomorphism that is locally biholomorphic, so it is biholomorphic. The quotient map from V_C^reg to
V_C^reg/W is a covering, because W acts freely there; so its composition with Phi is a covering that is locally
biholomorphic, and Phi induces an isomorphism of fundamental groups. For an exchange graph that belongs to W, the
homeomorphism theta from T_W to X carries S_W to S, so the composition is a homeomorphism from V_C^reg/W onto S.

Fidelity. This route differs from the printed one, and it does not use the proposition of a companion paper that the
printed proof cites. The base step and the gluing step are theorems of other files of this library; here they are only
described. The statement asserts that the map exists; it does not fix one map. For Theorem 7.6(3) it says only that
each chart coordinate of the map is a solution; that the n germs are a basis of the space of solutions is in
FLISO3.S_hol. The last clause, (6) TubeStar, is a step of the proof and is not in the print. The comparison with S is
stated here as a homeomorphism; the biholomorphic form is UNIT_BRCHART.
-/
def UNIT_HOLALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs),
    -- (1)
    HolForm cs χ ∧
    -- (2)
    (letI := CLMFD.sCharted χ hM
      ∃ Ψ : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ CS χ, CLMFD.SolCoord cs χ Ψ ∧
        -- (3)
        (IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (fun e : Reg cs => Ψ (oc cs e)) ∧ IsQuotientCoveringMap (fun e : Reg cs => Ψ (oc cs e)) W) ∧
        -- (4)
        (∀ x : Orb cs, Function.Bijective (FundamentalGroup.map (⟨Ψ, Ψ.continuous⟩ : C(Orb cs, CS χ)) x)) ∧
        -- (5)
        ∀ (A : TropAtlas) (s₀ : A.V) (o : B ≃ A.I s₀), (∀ i j, A.v s₀ (o i) (o j) = v0 χ i j) →
          ∃ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ o T ∧ ∃ Ω : Orb cs ≃ₜ A.S, ∀ x, (Ω x).1 = (T (Ψ x).1.1, T (Ψ x).1.2)) ∧
    -- (6)
    REDUCE.TubeStar cs χ

end HOLALL
end

/-! ## The two inputs, and the theorem from them -/
section
open Topology Filter
open scoped Manifold ContDiff
namespace HOLALL
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP

/-- As `χ` is any colouring, it is also there for `QGFan.op χ`. -/
def BaseAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    ∀ u : B → B →₀ ℝ, F8.IsFundamentalWeights M u → ∀ p, CLORTH.IsEdgeBasis cs χ u p → ∃ Γ₀, CLCROSS.Base cs χ p (fun _ => 1) Γ₀

def BridgeAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    ∀ u : B → B →₀ ℝ, F8.IsFundamentalWeights M u → ∀ p, CLORTH.IsEdgeBasis cs χ u p →
      (∃ Γ₀, CLCROSS.Base cs χ p (fun _ => 1) Γ₀) → (∃ Γ₀, CLCROSS.Base cs (QGFan.op χ) p (fun _ => 1) Γ₀) →
      ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∃ Γ₀, CLCROSS.Base cs χ p s Γ₀ ∧ CLCROSS.Bridge χ Γ₀

section Gen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- the system `Sol(W)` depends on the colouring only through the Coxeter number, so it is the same for the opposite colouring -/
theorem sol_op (f : (B → ℂ) → ℂ) (z : B → ℂ) : IsSol cs (QGFan.op χ) f z ↔ IsSol cs χ f z := by unfold IsSol; rw [QGFan.op_order]

/-- one edge basis serves both colourings -/
theorem edge_op {u : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hp : CLORTH.IsEdgeBasis cs χ u p) : CLORTH.IsEdgeBasis cs (QGFan.op χ) u p :=
  ⟨fun j => ⟨fun z hz => (sol_op χ _ _).2 ((hp.1 j).1 z hz), (hp.1 j).2⟩, hp.2⟩

variable {χ}

/-- the orbit map is the quotient covering of a free action of `W` -/
theorem oc_cov : IsQuotientCoveringMap (oc cs) W := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- a homeomorphism is an isomorphism of the fundamental groups -/
theorem pi_bij {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (Φ : X ≃ₜ Y) (x : X) : Function.Bijective (FundamentalGroup.map (⟨Φ, Φ.continuous⟩ : C(X, Y)) x) := by
  let f : C(X, Y) := ⟨Φ, Φ.continuous⟩
  let g : C(Y, X) := ⟨Φ.symm, Φ.symm.continuous⟩
  have h1 : g.comp f = ContinuousMap.id X := ContinuousMap.ext fun x => Φ.symm_apply_apply x
  have h2 : f.comp g = ContinuousMap.id Y := ContinuousMap.ext fun y => Φ.apply_symm_apply y
  have e1 : CategoryTheory.Functor.id (FundamentalGroupoid X) = (FundamentalGroupoid.map f).comp (FundamentalGroupoid.map g) := by rw [← FundamentalGroupoid.map_comp, h1, FundamentalGroupoid.map_id]
  have e2 : (FundamentalGroupoid.map g).comp (FundamentalGroupoid.map f) = CategoryTheory.Functor.id (FundamentalGroupoid Y) := by rw [← FundamentalGroupoid.map_comp, h2, FundamentalGroupoid.map_id]
  have E : (FundamentalGroupoid.map f).IsEquivalence := (CategoryTheory.Equivalence.mk (FundamentalGroupoid.map f) (FundamentalGroupoid.map g) (CategoryTheory.eqToIso e1) (CategoryTheory.eqToIso e2)).isEquivalence_functor
  obtain ⟨h3, h4⟩ := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (FundamentalGroupoid.map f)).map_bijective ⟨x⟩ ⟨x⟩
  refine ⟨fun a b h => ?_, fun c => ?_⟩
  · have h5 := h3 (congrArg CategoryTheory.End.asHom h)
    cases a; cases b; exact congrArg _ h5
  · obtain ⟨a, ha⟩ := h4 c.asHom
    refine ⟨⟨a⟩, ?_⟩
    cases c; exact congrArg _ ha

/-- `ϑ × ϑ` maps `S = CS χ` onto the space `A.S` of the exchange graph -/
theorem theta_S (hM : IsIrreducible M) {A : TropAtlas} {s₀ : A.V} {o : B ≃ A.I s₀} (hv : ∀ i j, A.v s₀ (o i) (o j) = v0 χ i j) {T : TT χ ≃ₜ A.X} (hT : JOIN68.IsTheta cs χ A s₀ o T) (z : TT χ × TT χ) :
    z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S := by
  obtain ⟨-, -, -, -, -, hG, -, -, -, -, -, ⟨hC, -⟩, -⟩ := CLHALF.unitProof_CLHALF B W M cs hM χ
  have hO := (hG _ (lists_O cs χ)).1
  have h1 : ∀ φ : TT χ, (fun i => (T φ).1 s₀ (o i)) = q χ CLCHART.O φ.1 := fun φ => funext fun i => hT _ hO φ i
  obtain ⟨x, y⟩ := z
  rw [hC x y, ((CLCHART.unitProof_CLCHART.1 A B (v0 χ) s₀ o hv).2 _)]
  show _ ↔ ((fun i => (T x).1 s₀ (o i), fun i => (T y).1 s₀ (o i)) : (B → ℝ) × (B → ℝ)) ∈ _
  rw [h1, h1]

end Gen

/-- `HolForm` for each finite irreducible `W`, from the two inputs; -/
theorem hol_all (H1 : BaseAll) (H2 : BridgeAll) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) : HolForm cs χ := by
  have h0 : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
  rcases (by omega : Fintype.card B = 1 ∨ 2 ≤ Fintype.card B) with h | h
  · exact (HOLA1.unitProof_HOLA1 B W M cs χ).1 h
  · obtain ⟨u, hu⟩ := F8.exists_isFundamentalWeights cs
    obtain ⟨-, -, -, -, -, hB⟩ := CLBOUND.unitProof_CLBOUND B W M cs hM χ
    obtain ⟨p, hp', hd, -⟩ := hB u hu
    have hp : CLORTH.IsEdgeBasis cs χ u p := ⟨hp', hd⟩
    obtain ⟨s, hs, Γ₀, h1, h2⟩ := H2 B W M cs hM h χ u hu p hp (H1 B W M cs hM h χ u hu p hp) (H1 B W M cs hM h (QGFan.op χ) u hu p (edge_op χ hp))
    exact CLCROSS.hol_of_base hM h hu hp hs h1 h2

/-- all clauses from the first one -/
theorem all_of_hol (H : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, HolForm cs χ) : UNIT_HOLALL := by
  intro B W _ _ M _ _ cs hM χ
  have h1 := H B W M cs hM χ
  let _ := CLMFD.sCharted χ hM
  refine ⟨h1, ?_, (REDUCEALL.unitProof_REDUCEALL B W M cs hM χ).1.1 h1⟩
  obtain ⟨Ψ, hΨ⟩ := (CLMFD.hol_iff χ hM).1 h1
  refine ⟨Ψ, hΨ, ⟨fun e => ?_, oc_cov.homeomorph_comp Ψ.toHomeomorph⟩, fun x => pi_bij Ψ.toHomeomorph x, fun A s₀ o hv => ?_⟩
  · exact (CLMFD.oc_local cs e).comp _ _ (Ψ.isLocalDiffeomorph (oc cs e))
  · obtain ⟨⟨k, hk⟩, hJ⟩ := JOIN68.viii_10_5 cs hM χ
    obtain ⟨⟨P, hP, -⟩, hJ'⟩ := hJ k hk
    obtain ⟨⟨T, hT, -⟩, -⟩ := (hJ' P hP).2 A s₀ o hv
    exact ⟨T, hT, Ψ.toHomeomorph.trans ((T.prodCongr T).subtype (theta_S hM hv hT)), fun x => rfl⟩

theorem from_two (H1 : BaseAll) (H2 : BridgeAll) : UNIT_HOLALL := all_of_hol fun _ _ _ _ _ _ _ _ hM χ => hol_all H1 H2 hM χ

end HOLALL
end

section
open Topology Filter
open scoped Manifold ContDiff
namespace HOLALL
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP

theorem base_all : BaseAll := fun _ _ _ _ _ _ _ _ hM h2 χ _ hu _ hp => CLBASE.baseEx hM h2 χ hu hp

theorem from_bridge (H : BridgeAll) : UNIT_HOLALL := from_two base_all H

/-- The quivers of Bridgeland and Ruddat. `W` simply laced (all bonds 2 or 3: the types `A`, `D`, `E_6`, `E_7`, `E_8`), `Q` ANY orientation of its diagram, `A` any exchange graph with the matrix of `Q` at some vertex. Then the biholomorphic map `Ψ : V_ℂ^reg / W → S`, followed by the
homeomorphism `T × T`, is a homeomorphism onto their cluster stability space `A.S`. -/
theorem ade (H : UNIT_HOLALL) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3)
    [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M) (χ : Bicolouring cs) (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e i) (e j) = VIII10C.quivM B i j) :
    letI := CLMFD.sCharted χ hM
    ∃ (Ψ : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ CS χ) (T : TT χ ≃ₜ A.X) (Ω : Orb cs ≃ₜ A.S), CLMFD.SolCoord cs χ Ψ ∧ (∃ (t : A.V) (o : B ≃ A.I t), (∀ i j, A.v t (o i) (o j) = v0 χ i j) ∧ JOIN68.IsTheta cs χ A t o T) ∧
      ∀ x, (Ω x).1 = (T (Ψ x).1.1, T (Ψ x).1.2) := by
  obtain ⟨t, o, ho⟩ := VIII10C.orient_belongs cs hM hs hQ χ A s₀ e he
  obtain ⟨-, ⟨Ψ, h1, -, -, h5⟩, -⟩ := H B W M cs hM χ
  obtain ⟨T, hT, Ω, hΩ⟩ := h5 A t o ho
  exact ⟨Ψ, T, Ω, h1, ⟨t, o, ho, hT⟩, hΩ⟩

end HOLALL
end

/-! ## The final theorem with no hypothesis -/
namespace HOLALL

theorem bridge_all : BridgeAll := CLBELT.bridge_all

theorem unitProof_HOLALL : UNIT_HOLALL := from_bridge bridge_all
end HOLALL
