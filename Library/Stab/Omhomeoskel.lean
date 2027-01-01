/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Omhomeo
public import Library.Stab.B94skelb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Step G9 (b) in the common form of `SKEL`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OMHOMEO
open Topology Filter
open CLCHART (TropAtlas)
open BRCHART STABZ VIII10C.DG SMCD
section
variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- S5 with the basis of `K_0` from K2 gives the local coordinates -/
theorem nodeS5_of (h2 : SKEL.K2 B) (h5 : SKEL.S5 (DQ B) B) : NodeS5 B := fun Y σ hY hσ => by
  obtain ⟨⟨S, hS⟩, h⟩ := h2
  obtain ⟨b, -⟩ := (h S hS).2.1
  obtain ⟨α, e, -, -, h3, h4, -⟩ := h5 b Y hY σ hσ
  exact ⟨e, h3, fun σ' hσ' => funext fun i => h4 σ' hσ' i⟩

/-- G9a with a vertex from G6 gives the two clauses at each `σ` -/
theorem nodeG9loc_of (h6 : SKEL.G6 B) (h9 : SKEL.G9a B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) {A : TropAtlas} {s₀ : A.V} {e₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j)
    {q : (B → DQ B) → A.X → B → ℝ} (hq : SKEL.IsCoord S A s₀ e₀ q) {Ω : StabBr B ≃ A.S} (hΩ : SKEL.IsOm S A q Ω) : NodeG9loc A S Ω := fun σ Y hY hσ => by
  obtain ⟨q₀, -, hu, hc⟩ := h6 S hS A s₀ e₀ he
  obtain ⟨s, o, h1, h2⟩ := hc Y hY
  have h3 : ∀ x i, q Y x i = x.1 s (o i) := fun x i => by rw [hu q hq Y hY]; exact h1 x i
  obtain ⟨h4, h5, h7⟩ := h9 S hS A s₀ e₀ he q hq Ω hΩ σ Y hY hσ s o h3 h2
  exact ⟨s, o, fun i j => (h2 i j).symm, ⟨h4, h5⟩, h7⟩

/-- **Step 6 with all its clauses**, from the common statements: `Ω` is a homeomorphism `Ω'`; charts of the central charge in the bases `Y` go to charts of `𝒮`; with the classes: `BR94Z A S`, and the natural charts are linear images of charts of `𝒮`. -/
theorem g9_all (hB : SKEL.Dyn B) (h2 : SKEL.K2 B) (h5 : SKEL.S5 (DQ B) B) (h5b : SKEL.G5b B) (h2a : SKEL.G2a B) (h6 : SKEL.G6 B) (h9 : SKEL.G9a B)
    {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) {A : TropAtlas} {s₀ : A.V} {e₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j)
    {q : (B → DQ B) → A.X → B → ℝ} (hq : SKEL.IsCoord S A s₀ e₀ q) {Ω : StabBr B ≃ A.S} (hΩ : SKEL.IsOm S A q Ω) :
    ∃ Ω' : StabBr B ≃ₜ A.S, (∀ x, Ω' x = Ω x) ∧
      (∀ (σ : Stab B) (Y : B → DQ B), Rch S Y → HeartIs σ Y → ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ Ω' (cl σ) ∈ e.source ∧
        (∀ᶠ σ' in 𝓝 σ, Ω' (cl σ') ∈ e.source ∧ e (Ω' (cl σ')) = Zc Y σ') ∧
        ∃ h : OpenPartialHomeomorph (StabBr B) (B → ℂ), IsZChart Y h ∧ cl σ ∈ h.source ∧ ∀ x ∈ h.source, Ω' x ∈ e.source ∧ h x = e (Ω' x)) ∧
      (NodeClasses S → BR94Z A S ∧ ∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → letI := cA; ∀ h, IsZChart S h → LinCh Ω' h) := by
  obtain ⟨M, W, hG, hW, cs, hM, hADE, hQ⟩ := hB
  exact unitProof_HOMEO B W M cs hM hADE hQ A s₀ e₀ he S Ω (nodeS5_of h2 h5) (h5b S hS) (fun Y hY => (h2a S hS Y hY).1.1) (nodeG9loc_of h6 h9 hS he hq hΩ)

/-- **NODE G9b** in the common text -/
theorem g9b (hB : SKEL.Dyn B) (h2 : SKEL.K2 B) (h5 : SKEL.S5 (DQ B) B) (h5b : SKEL.G5b B) (h2a : SKEL.G2a B) (h6 : SKEL.G6 B) (h9 : SKEL.G9a B) : SKEL.G9b B := fun S hS A s₀ e₀ he q hq Ω hΩ => by
  obtain ⟨Ω', h, -⟩ := g9_all hB h2 h5 h5b h2a h6 h9 hS he hq hΩ
  have h' : (Ω : StabBr B → A.S) = Ω' := funext fun x => (h x).symm
  rw [h']
  exact Ω'.isHomeomorph
end
end OMHOMEO
