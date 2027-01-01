/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace Orbit

variable {X G : Type*} [Group G] [MulAction G X]

/-- an element `h` that maps edges to edges maps reachability forward, by
`SimpleGraph.Reachable.map` along the graph hom `a ↦ h • a` (a `SimpleGraph.Hom` is a `RelHom` of the adjacency
relations). -/
theorem reachable_smul_of_adj (Γ : SimpleGraph X) (h : G) (hh : ∀ a b, Γ.Adj a b → Γ.Adj (h • a) (h • b))
    {a b : X} (hab : Γ.Reachable a b) : Γ.Reachable (h • a) (h • b) :=
  hab.map ({ toFun := fun c => h • c, map_rel' := fun hc => hh _ _ hc } : Γ →g Γ)

/-- an element acting by a graph automorphism preserves reachability both ways. -/
theorem orbitGlue_reach (Γ : SimpleGraph X) (g : G) (hg : ∀ x y, Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y)
    (x y : X) : Γ.Reachable (g • x) (g • y) ↔ Γ.Reachable x y := by
  constructor
  · -- map the reachability of `(g • x, g • y)` by `g⁻¹`, an automorphism too (`g • g⁻¹ • a = a`)
    intro hr
    have hinv : ∀ a b, Γ.Adj a b → Γ.Adj (g⁻¹ • a) (g⁻¹ • b) := by
      intro a b hab
      apply (hg (g⁻¹ • a) (g⁻¹ • b)).mp
      simpa only [smul_inv_smul] using hab
    simpa only [inv_smul_smul] using reachable_smul_of_adj Γ g⁻¹ hinv hr
  · -- map the reachability of `(x, y)` by `g`
    exact reachable_smul_of_adj Γ g (fun a b hab => (hg a b).mpr hab)

/-- generators `z ∈ Z` acting by automorphisms with `zK ∩ K ≠ ∅`, and `K` meeting the
`⟨Z⟩`-orbit of every `v ∈ V₀`, put every `v ∈ V₀` in `K`. -/
theorem orbitGlue (Γ : SimpleGraph X) (Z : Set G)
    (hZ : ∀ z ∈ Z, ∀ x y, Γ.Adj (z • x) (z • y) ↔ Γ.Adj x y) (K : Γ.ConnectedComponent)
    (hmeet : ∀ z ∈ Z, ∃ x, Γ.connectedComponentMk x = K ∧ Γ.connectedComponentMk (z • x) = K)
    (V₀ : Set X) (hV₀ : ∀ v ∈ V₀, ∃ g ∈ Subgroup.closure Z, Γ.connectedComponentMk (g • v) = K) :
    ∀ v ∈ V₀, Γ.connectedComponentMk v = K := by
  -- every `g` in the closure of `Z` fixes `K` as a set: `[g • x] = K ↔ [x] = K` for all `x`
  -- (`Subgroup.closure_induction`: generators by (b) and `hmeet`, then one, products and inverses)
  have key : ∀ g ∈ Subgroup.closure Z, ∀ x,
      Γ.connectedComponentMk (g • x) = K ↔ Γ.connectedComponentMk x = K := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      intro x
      obtain ⟨x₀, hx₀, hzx₀⟩ := hmeet z hz
      have h1 : Γ.connectedComponentMk (z • x) = K ↔ Γ.Reachable (z • x) (z • x₀) := by
        rw [← SimpleGraph.ConnectedComponent.eq, hzx₀]
      have h2 : Γ.connectedComponentMk x = K ↔ Γ.Reachable x x₀ := by
        rw [← SimpleGraph.ConnectedComponent.eq, hx₀]
      rw [h1, h2]
      exact orbitGlue_reach Γ z (hZ z hz) x x₀
    | one =>
      intro x
      rw [one_smul]
    | mul a b _ _ ha hb =>
      intro x
      rw [mul_smul, ha, hb]
    | inv a _ ha =>
      intro x
      have hax := ha (a⁻¹ • x)
      rw [smul_inv_smul] at hax
      exact hax.symm
  -- `v ∈ V₀` has a translate `g • v ∈ K` with `g` in the closure of `Z`, hence `v ∈ K`
  intro v hv
  obtain ⟨g, hgZ, hgv⟩ := hV₀ v hv
  exact (key g hgZ v).mp hgv

end Orbit

end F31
