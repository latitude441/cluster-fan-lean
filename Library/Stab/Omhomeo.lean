/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Tropical
public import Library.Stab.Smcdefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Omega is a homeomorphism from the stability conditions modulo twists to the cluster space, and charts go to charts. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
namespace OMHOMEO
open Topology Filter
open CLCHART (TropAtlas)
open BRCHART STABZ VIII10C.DG SMCD

section Source
variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- `U_σ = Up Y 0`: the objects with all phases `≥ 0` for `σ` are the extensions of the `Y_i[n]`, `n ≥ 0`. So `Y` is the family of the simple objects of the heart of `σ`. -/
def HeartIs (σ : Stab B) (Y : B → DQ B) : Prop := ∀ E, Uc σ E ↔ Up Y 0 E

/-- The charges `(Z(Y_i))_i` are LOCAL COORDINATES of `Stab(D)` at `σ`: they are a homeomorphism from an open set around `σ` to an open set of `ℂ^B`. -/
def ChargesLocal (Y : B → DQ B) (σ : Stab B) : Prop := ∃ e : OpenPartialHomeomorph (Stab B) (B → ℂ), σ ∈ e.source ∧ ∀ σ' ∈ e.source, e σ' = Zc Y σ'

/-- **NAMED HYPOTHESIS, node S5**: for a simple-minded collection `Y` with `U_σ = Up Y 0` the charges of the `Y_i` are local coordinates at `σ`. -/
def NodeS5 (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop := ∀ (Y : B → DQ B) (σ : Stab B), SMC Y → HeartIs σ Y → ChargesLocal Y σ

/-- **NAMED HYPOTHESIS, node G5 (b)**: each heart is reached from `S` by simple tilts. -/
def NodeG5b (S : B → DQ B) : Prop := ∀ σ : Stab B, ∃ Y, Rch S Y ∧ HeartIs σ Y

/-- **NAMED HYPOTHESIS, a part of node G2 (a)**: a reachable family is a simple-minded collection. -/
def NodeG2smc (S : B → DQ B) : Prop := ∀ Y, Rch S Y → SMC Y

/-- The cone `τ` of node G9: the face of `σ^s` on which the coordinates with the names of the `Y_i` of real charge are 0. -/
def face9 (A : TropAtlas) (s : A.V) (o : B ≃ A.I s) (Y : B → DQ B) (σ : Stab B) : Set A.X := {x | x ∈ sig A s ∧ ∀ i, (σ.Z (Y i)).im = 0 → x.1 s (o i) = 0}

/-- First clause of node G9, THE CELL: `Ω[σ] ∈ F(σ^s, τ)`, for the cone `τ` of `Σ` above. -/
def Cell9 (A : TropAtlas) (Ω : StabBr B → A.S) (Y : B → DQ B) (σ : Stab B) (s : A.V) (o : B ≃ A.I s) : Prop :=
  face9 A s o Y σ ∈ Sig A ∧ (Ω (cl σ)).1 ∈ Fcell A (sig A s) (face9 A s o Y σ)

/-- Second clause of node G9, THE LOCAL FORMULA: for `σ'` near `σ` the point `Ω[σ']` is in `U(σ^s, τ)`, and there `ϖ(σ^s, τ)` is `(Z_σ'(Y_i))_i`. The clause `∈ U(σ^s, τ)` says that `ϖ(σ^s, τ)` is defined at `Ω[σ']`; it cannot be left out for one single `w`. -/
def Formula9 (A : TropAtlas) (Ω : StabBr B → A.S) (Y : B → DQ B) (σ : Stab B) (s : A.V) (o : B ≃ A.I s) : Prop :=
  ∀ w, IsVarpi A s (face9 A s o Y σ) w → ∀ᶠ σ' in 𝓝 σ, (Ω (cl σ')).1 ∈ U A (sig A s) (face9 A s o Y σ) ∧ ∀ i, w (Ω (cl σ')).1 (o i) = σ'.Z (Y i)

/-- **NAMED HYPOTHESIS, node G9 without its first sentence** (steps 1 to 5): for a reachable `Y` with `U_σ = Up Y 0` there are a vertex `s` and a numbering `o` with the matrix of `Y`, the cell and the local formula. -/
def NodeG9loc (A : TropAtlas) (S : B → DQ B) (Ω : StabBr B → A.S) : Prop :=
  ∀ (σ : Stab B) (Y : B → DQ B), Rch S Y → HeartIs σ Y → ∃ (s : A.V) (o : B ≃ A.I s), (∀ i j, A.v s (o i) (o j) = vM Y i j) ∧ Cell9 A Ω Y σ s o ∧ Formula9 A Ω Y σ s o

/-- **NAMED HYPOTHESIS, the classes** (nodes M1 (d), G3 (a), K3 (b), as node G10 uses them): the classes of a reachable `Y` are a basis `[Y_i] = ∑_j g_ij [S_j]` over `ℤ`, and `χ(Y_i, Y_j)` is the matrix of `Y`. -/
def NodeClasses [DecidableEq B] (S : B → DQ B) : Prop :=
  ∀ Y, Rch S Y → ∃ g : Matrix B B ℤ, IsUnit g ∧ IsClass S Y g ∧ ∀ i j, (vM Y i j : ℝ) = ∑ k, ∑ l, (g i k : ℝ) * VIII10C.quivM B k l * g j l

end Source

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP

/-- **THE UNIT (step 6 of node G9).** `W` simply laced, irreducible, `Q` an orientation of its diagram, `A` an exchange graph with the matrix of `Q` at some vertex, `S` a family of objects of `D`, `Ω : Stab(D)/Br(D) → 𝒮` a bijection. Assume the nodes S5, G5 (b), G2 (a) (the part SMC) and the two clauses of G9 for `Ω`. Then `Ω` is a homeomorphism `Ω'`, and:
(1) CHARTS GO TO CHARTS. For each `σ` and each reachable `Y` with `U_σ = Up Y 0` there is a chart `e` of the source on `𝒮`, `Ω[σ]` in its domain, such that `e ∘ Ω` is a chart of the central charge in the basis `Y`: near each class `[σ']` of its domain it is `(Z(Y_i))_i` on a local lift; and near `σ` itself `e (Ω[σ']) = (Z_σ'(Y_i))_i`.
(2) With the classes: `STABZ.BR94Z A S` holds; and for the charts of the central charge in the basis `S` (the natural structure of `Stab(D)/Br(D)`): each one is, near each class of its domain, a chart of the atlas of `𝒮` after `Ω`, up to one linear isomorphism of `ℂ^B` (the change of the basis). -/
def UNIT_HOMEO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
      ∀ (S : B → DQ B) (Ω : StabBr B ≃ A.S), NodeS5 B → NodeG5b S → NodeG2smc S → NodeG9loc A S Ω →
        ∃ Ω' : StabBr B ≃ₜ A.S, (∀ x, Ω' x = Ω x) ∧
          -- (1)
          (∀ (σ : Stab B) (Y : B → DQ B), Rch S Y → HeartIs σ Y → ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ Ω' (cl σ) ∈ e.source ∧
            (∀ᶠ σ' in 𝓝 σ, Ω' (cl σ') ∈ e.source ∧ e (Ω' (cl σ')) = Zc Y σ') ∧
            ∃ h : OpenPartialHomeomorph (StabBr B) (B → ℂ), IsZChart Y h ∧ cl σ ∈ h.source ∧ ∀ x ∈ h.source, Ω' x ∈ e.source ∧ h x = e (Ω' x)) ∧
          -- (2)
          (NodeClasses S → BR94Z A S ∧ ∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → letI := cA; ∀ h, IsZChart S h → LinCh Ω' h)

end OMHOMEO
end

section
open Topology Filter
namespace OMHOMEO

/-- Pointwise topology: at `x` the map `Ω ∘ q` is `e⁻¹ ∘ f` near `x`, with a chart `e` and a map `f` that is open and continuous at `x`; so `Ω ∘ q` is open and continuous at `x`. -/
theorem nhds_core {X Q P E : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace E] {q : X → Q} {Ω : Q → P} {x : X} (e : OpenPartialHomeomorph P E) (f : X → E)
    (hf : map f (𝓝 x) = 𝓝 (f x)) (h : ∀ᶠ x' in 𝓝 x, Ω (q x') ∈ e.source ∧ e (Ω (q x')) = f x') : map (fun x' => Ω (q x')) (𝓝 x) = 𝓝 (Ω (q x)) := by
  obtain ⟨h0, h1⟩ := h.self_of_nhds
  have h2 : (fun x' => Ω (q x')) =ᶠ[𝓝 x] fun x' => e.symm (f x') := by
    filter_upwards [h] with x' h3
    rw [← h3.2, e.left_inv h3.1]
  have h4 : f x ∈ e.symm.source := by rw [← h1]; exact e.map_source h0
  rw [map_congr h2, ← Function.comp_def, ← map_map, hf, e.symm.map_nhds_eq h4, ← h1, e.left_inv h0]

/-- The topology of step 6: `q` is continuous, open and onto, `Ω` is a bijection, and near each `x` the map `Ω ∘ q` stays in the domain of a chart `e` and `e ∘ Ω ∘ q = f` with `f` open and continuous at `x`. Then `Ω` is a homeomorphism. -/
theorem homeo_core {X Q P E : Type*} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace P] [TopologicalSpace E] {q : X → Q} (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) (Ω : Q ≃ P)
    (H : ∀ x, ∃ (e : OpenPartialHomeomorph P E) (f : X → E), map f (𝓝 x) = 𝓝 (f x) ∧ ∀ᶠ x' in 𝓝 x, Ω (q x') ∈ e.source ∧ e (Ω (q x')) = f x') : IsHomeomorph Ω := by
  have h1 : ∀ y, map Ω (𝓝 y) = 𝓝 (Ω y) := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨e, f, hf, h⟩ := H x
    have h2 : map q (𝓝 x) = 𝓝 (q x) := le_antisymm hc.continuousAt (ho.nhds_le x)
    rw [← h2, map_map]
    exact nhds_core e f hf h
  exact ⟨continuous_iff_continuousAt.2 fun y => (h1 y).le, isOpenMap_iff_nhds_le.2 fun y => (h1 y).ge, Ω.bijective⟩

end OMHOMEO
end
section
open Topology Filter
namespace OMHOMEO
open CLCHART (TropAtlas)
open BRCHART STABZ VIII10C.DG SMCD

section Loc
variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- local coordinates are open and continuous at `σ` -/
theorem ChargesLocal.map_nhds {Y : B → DQ B} {σ : Stab B} (h : ChargesLocal Y σ) : map (Zc Y) (𝓝 σ) = 𝓝 (Zc Y σ) := by
  obtain ⟨e, h1, h2⟩ := h
  have h3 : Zc Y =ᶠ[𝓝 σ] e := by
    filter_upwards [e.open_source.mem_nhds h1] with σ' h4
    exact (h2 σ' h4).symm
  rw [map_congr h3, e.map_nhds_eq h1, h2 σ h1]

/-- a homeomorphism with the values `(Z(Y_i))_i` everywhere gives `ChargesLocal` (the form of S5) -/
theorem ChargesLocal.of {Y : B → DQ B} {σ : Stab B} (h : OpenPartialHomeomorph (Stab B) (B → ℂ)) (h1 : σ ∈ h.source) (h2 : ∀ τ, h τ = fun i => τ.Z (Y i)) : ChargesLocal Y σ :=
  ⟨h, h1, fun τ _ => h2 τ⟩

/-- The formula for EVERY `w` with `IsVarpi` gives the clause `Ω[σ'] ∈ U`: outside `U` a second `w` has other values. -/
theorem mem_of_all [Nonempty B] {A : TropAtlas} {Ω : StabBr B → A.S} {Y : B → DQ B} {σ : Stab B} {s : A.V} {τ : Set A.X} {o : B ≃ A.I s} {w : A.X × A.X → A.I s → ℂ} (hw : IsVarpi A s τ w)
    (H : ∀ w, IsVarpi A s τ w → ∀ᶠ σ' in 𝓝 σ, ∀ i, w (Ω (cl σ')).1 (o i) = σ'.Z (Y i)) : ∀ᶠ σ' in 𝓝 σ, (Ω (cl σ')).1 ∈ U A (sig A s) τ := by
  classical
  let w' : A.X × A.X → A.I s → ℂ := fun p => if p ∈ U A (sig A s) τ then w p else fun j => w p j + 1
  have h1 : Set.EqOn w' w (U A (sig A s) τ) := fun p hp => ite_eq_left hp
  have h2 : IsVarpi A s τ w' := ⟨hw.1.congr h1, fun a ha μ hμ p hp hpa => (h1 hp).trans (hw.2 a ha μ hμ p hp hpa)⟩
  filter_upwards [H w hw, H w' h2] with σ' h3 h4
  by_contra h5
  obtain ⟨i⟩ := ‹Nonempty B›
  have h6 : w' (Ω (cl σ')).1 (o i) = w (Ω (cl σ')).1 (o i) + 1 := congrFun (ite_eq_right h5) (o i)
  rw [h4 i, h3 i] at h6
  simp at h6

/-- THE CHART AT `Ω[σ]`: from the cell, the formula and T7 there is a chart `e` of `𝒮` with `e (Ω[σ']) = (Z_σ'(Y_i))_i` near `σ`. -/
theorem chart_at {A : TropAtlas} (hT : TROPICAL.T7 A B) {Ω : StabBr B → A.S} {Y : B → DQ B} {σ : Stab B} {s : A.V} {o : B ≃ A.I s} (hc : Cell9 A Ω Y σ s o) (hf : Formula9 A Ω Y σ s o) :
    ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ ∀ᶠ σ' in 𝓝 σ, Ω (cl σ') ∈ e.source ∧ e (Ω (cl σ')) = Zc Y σ' := by
  obtain ⟨-, -, hu, w, hw, -, -, hE⟩ := hT.2 _ hc.1 s fun x hx => hx.1
  obtain ⟨e, h1, h2, h3⟩ := hE o
  refine ⟨e, h1, ?_⟩
  filter_upwards [hf w hw] with σ' h4
  have h5 : Ω (cl σ') ∈ e.source := by rw [h2]; exact h4.1
  exact ⟨h5, funext fun i => (h3 _ h5 i).trans (h4.2 i)⟩

/-- STEP 6 for one bijection `Ω`: a chart of `𝒮` at each `Ω[σ]` that gives the charges of a `Y` with local coordinates. -/
theorem homeo_of {A : TropAtlas} (Ω : StabBr B ≃ A.S) (H : ∀ σ : Stab B, ∃ (Y : B → DQ B) (e : OpenPartialHomeomorph A.S (B → ℂ)), ChargesLocal Y σ ∧ ∀ᶠ σ' in 𝓝 σ, Ω (cl σ') ∈ e.source ∧ e (Ω (cl σ')) = Zc Y σ') :
    ∃ Ω' : StabBr B ≃ₜ A.S, ∀ x, Ω' x = Ω x :=
  ⟨(homeo_core cl_cont cl_open cl_surj Ω fun σ => by
    obtain ⟨Y, e, h1, h2⟩ := H σ
    exact ⟨e, Zc Y, h1.map_nhds, h2⟩).homeomorph, fun _ => rfl⟩

/-- the chart of the central charge that `Ω` and the chart `e` of `𝒮` give -/
theorem zchart_at {A : TropAtlas} (Ω : StabBr B ≃ₜ A.S) {Y : B → DQ B} {σ : Stab B} {e : OpenPartialHomeomorph A.S (B → ℂ)} (h : ∀ᶠ σ' in 𝓝 σ, Ω (cl σ') ∈ e.source ∧ e (Ω (cl σ')) = Zc Y σ') :
    ∃ h : OpenPartialHomeomorph (StabBr B) (B → ℂ), IsZChart Y h ∧ cl σ ∈ h.source ∧ ∀ x ∈ h.source, Ω x ∈ e.source ∧ h x = e (Ω x) := by
  obtain ⟨V, h5, h6, h7⟩ := eventually_nhds_iff.1 h
  have h8 : ∀ x, x ∈ ((Ω.toOpenPartialHomeomorph.trans e).restrOpen (cl '' V) (cl_open _ h6)).source ↔ Ω x ∈ e.source ∧ x ∈ cl '' V := fun x => by
    rw [OpenPartialHomeomorph.restrOpen_source]
    simp
  refine ⟨(Ω.toOpenPartialHomeomorph.trans e).restrOpen (cl '' V) (cl_open _ h6), fun x hx => ?_, (h8 _).2 ⟨(h5 σ h7).1, σ, h7, rfl⟩, fun x hx => ⟨((h8 x).1 hx).1, rfl⟩⟩
  obtain ⟨-, σ', h9, rfl⟩ := (h8 x).1 hx
  refine ⟨σ', rfl, ?_⟩
  filter_upwards [h6.mem_nhds h9] with τ hτ
  exact (h5 τ hτ).2

end Loc

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP

theorem unitProof_HOMEO : UNIT_HOMEO := by
  intro B W _ _ M _ _ cs hM hADE _ _ hQ A s₀ e₀ he S Ω h5 hG5 hG2 hG9
  obtain ⟨-, h⟩ := TROPICAL.unitProof_TROPICAL_ADE B W M cs hM hADE hQ
  have hT : TROPICAL.T7 A B := (h A s₀ e₀ he).2.2.2
  have hE : ∀ (σ : Stab B) (Y : B → DQ B), Rch S Y → HeartIs σ Y → ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ ∀ᶠ σ' in 𝓝 σ, Ω (cl σ') ∈ e.source ∧ e (Ω (cl σ')) = Zc Y σ' := fun σ Y hY hσ => by
    obtain ⟨s, o, -, hc, hf⟩ := hG9 σ Y hY hσ
    exact chart_at hT hc hf
  obtain ⟨Ω', hΩ⟩ := homeo_of Ω fun σ => by
    obtain ⟨Y, hY, hσ⟩ := hG5 σ
    obtain ⟨e, -, h2⟩ := hE σ Y hY hσ
    exact ⟨Y, e, h5 Y σ (hG2 Y hY) hσ, h2⟩
  have hΩ' : (Ω : StabBr B → A.S) = Ω' := funext fun x => (hΩ x).symm
  refine ⟨Ω', hΩ, fun σ Y hY hσ => ?_, fun hC => ?_⟩
  · obtain ⟨e, h1, h2⟩ := hE σ Y hY hσ
    simp only [← hΩ] at h2
    exact ⟨e, h1, h2.self_of_nhds.1, h2, zchart_at Ω' h2⟩
  · have hB : ∀ σ : Stab B, ∃ (s : A.V) (τ : Set A.X) (w : A.X × A.X → A.I s → ℂ) (o : B ≃ A.I s) (T : B → DQ B) (g : Matrix B B ℤ),
        τ ∈ Sig A ∧ τ ⊆ sig A s ∧ IsVarpi A s τ w ∧ (Ω' (cl σ)).1 ∈ Fcell A (sig A s) τ ∧ IsUnit g ∧ IsClass S T g ∧
          (∀ i j, A.v s (o i) (o j) = ∑ k, ∑ l, (g i k : ℝ) * VIII10C.quivM B k l * g j l) ∧ ∀ᶠ σ' in 𝓝 σ, ∀ i, w (Ω' (cl σ')).1 (o i) = σ'.Z (T i) := fun σ => by
      obtain ⟨Y, hY, hσ⟩ := hG5 σ
      obtain ⟨s, o, hv, hc, hf⟩ := hG9 σ Y hY hσ
      rw [hΩ'] at hc hf
      obtain ⟨g, hg, hS, hm⟩ := hC Y hY
      obtain ⟨-, -, -, w, hw, -⟩ := hT.2 _ hc.1 s fun x hx => hx.1
      exact ⟨s, _, w, o, Y, g, hc.1, fun x hx => hx.1, hw, hc.2, hg, hS, fun i j => (hv i j).trans (hm i j), (hf w hw).mono fun σ' h => h.2⟩
    refine ⟨⟨Ω', hB⟩, fun cA hA => ?_⟩
    letI := cA
    intro h hh
    refine lin_of (A := A) (S := S) (fun σ => ?_) hA hh
    obtain ⟨Y, hY, hσ⟩ := hG5 σ
    obtain ⟨e, h1, h2⟩ := hE σ Y hY hσ
    obtain ⟨g, hg, hS, -⟩ := hC Y hY
    obtain ⟨L, hL⟩ := mat_iso hg
    simp only [← hΩ] at h2
    refine ⟨e, L.symm, h1, h2.self_of_nhds.1, h2.mono fun σ' h3 => ⟨h3.1, ?_⟩⟩
    rw [L.eq_symm_apply, h3.2]
    funext i
    exact (hL (Zc S σ') i).trans (hS σ'.Z (isAdd_Z σ') i).symm

end OMHOMEO
end
