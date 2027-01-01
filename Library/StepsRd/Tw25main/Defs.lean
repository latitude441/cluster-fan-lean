/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Bbvemain.Main
public import Library.StepsRd.T488main.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `σ(g)`: the geometric representation of the factor, as a linear map. -/
noncomputable def sig (Q : CoxFactor) (g : Q.G) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation Q.cs g

/-- `δ y`: the diagram involution on `V = B →₀ ℝ` (`α_i ↦ α_{δ i}`). -/
noncomputable def dV {B : Type} (δ : Equiv.Perm B) (y : B →₀ ℝ) : B →₀ ℝ :=
  Finsupp.mapDomain δ y

/-- `π y = (y + δ y) / 2`: the projection onto `V^δ`. -/
noncomputable def piD {B : Type} (δ : Equiv.Perm B) (y : B →₀ ℝ) : B →₀ ℝ :=
  (1 / 2 : ℝ) • (y + dV δ y)

structure IsFold (Q : CoxFactor) (δ : Equiv.Perm Q.B) (Q' : CoxFactor) (orb : Q'.B → Finset Q.B)
    (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G) : Prop where
  /-- every simple reflection of `Q` lies in some orbit -/
  orb_cover : ∀ i : Q.B, ∃ b : Q'.B, i ∈ orb b
  /-- each label is a nonempty `δ`-orbit -/
  orb_ne : ∀ b : Q'.B, (orb b).Nonempty
  orb_eq : ∀ (b : Q'.B) (i : Q.B), i ∈ orb b → orb b = {i, δ i}
  /-- distinct labels, distinct orbits -/
  orb_inj : Function.Injective orb
  lm_inj : Function.Injective Lm
  /-- the image of `Lm` is `V^δ` -/
  lm_range : ∀ y : Q.B →₀ ℝ, y ∈ LinearMap.range Lm ↔ dV δ y = y
  /-- `Lm e_O = |O|^{-1/2} Σ_{i ∈ O} α_i` -/
  lm_simple : ∀ b : Q'.B,
    Lm (F16.simpleRoot b) = (Real.sqrt ((orb b).card : ℝ))⁻¹ • ∑ i ∈ orb b, F16.simpleRoot i
  psi_inj : Function.Injective ψ
  /-- the image of `ψ` is `Q^δ` -/
  psi_range : ∀ g : Q.G, g ∈ ψ.range ↔ ∀ y : Q.B →₀ ℝ, dV δ (sig Q g y) = sig Q g (dV δ y)
  /-- `Lm ∘ σ'(g) = σ(ψ g) ∘ Lm` -/
  equivar : ∀ (g : Q'.G) (y : Q'.B →₀ ℝ), Lm (sig Q' g y) = sig Q (ψ g) (Lm y)
  /-- colours are inherited -/
  colour : ∀ (b : Q'.B) (i : Q.B), i ∈ orb b → Q'.chi.colour b = Q.chi.colour i

/-- `J'`: the orbits inside `J` (for `δ(J) = J`, the orbits meeting `J`). -/
noncomputable def foldJ {Q : CoxFactor} {Q' : CoxFactor} (orb : Q'.B → Finset Q.B) (J : Finset Q.B) :
    Finset Q'.B :=
  Finset.univ.filter fun b => orb b ⊆ J

/-- `a'` lies on the ray of `π a`: `Lm a' = t · π a` for some `t > 0`. -/
def OnRay {Q Q' : CoxFactor} (δ : Equiv.Perm Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))
    (a' : Q'.B →₀ ℝ) (a : Q.B →₀ ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ Lm a' = t • piD δ a

/-- The vertex `(a, σ(w) x_a)` of `CPF(Q)`. -/
noncomputable def vtx (Q : CoxFactor) (w : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a, sig Q w (xv Q.chi a)⟩

end HXTW25
