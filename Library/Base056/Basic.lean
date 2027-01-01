/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- -w0 alpha_i =
alpha_theta(i)": `σ(w₀) α_i = -α_{θ i}` for every `i`. -/
def IsOpp (Q : CoxFactor) (θ : Equiv.Perm Q.B) : Prop :=
  ∀ i, F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (simpleRoot i) = -simpleRoot (θ i)

/-- intrinsic: some `z` acts as `-1` on `V`. -/
def NegOneIn (Q : CoxFactor) : Prop :=
  ∃ z : Q.G, ∀ v, F16.CoxeterSystem.geometricRepresentation Q.cs z v = -v

noncomputable def kH (Q : CoxFactor) : ℕ :=
  (Q.chi.order + 2) / 2

noncomputable def Dx (Q : CoxFactor) : CPFVtx Q.B → CPFVtx Q.B :=
  (Rx Q.chi)^[kH Q]

def other : Refl → Refl
  | Refl.S => Refl.SR
  | Refl.SR => Refl.S

noncomputable def Fpp (Q : CoxFactor) (F : Refl) : Refl :=
  if kH Q % 2 = 0 then F else other F

/-- so f + k = f'' + 2m". -/
noncomputable def mIdx (Q : CoxFactor) : Refl → ℕ
  | Refl.S => kH Q / 2
  | Refl.SR => (kH Q + 1) / 2

/-- Exchange of `A` and `B`; -/
def swapAB : Kind → Kind
  | Kind.A => Kind.B
  | Kind.B => Kind.A
  | Kind.C => Kind.C

/-- The map `F ∘ D ∘ u ∘ δ` (`δ` first): -/
noncomputable def TD (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) : CPFVtx Q.B → CPFVtx Q.B :=
  Fx Q.chi F ∘ Dx Q ∘ act Q.cs u ∘ dact δ

noncomputable def linP (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (y : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ y)

/-- `v` lies in a 2-orbit `{v, T v}` of `T` and
the point of `T v` is `ε` times the image of the point of `v` under the linear part `L`. -/
def CapSign {Q : CoxFactor} (T : CPFVtx Q.B → CPFVtx Q.B) (L : (Q.B →₀ ℝ) → Q.B →₀ ℝ) (v : CPFVtx Q.B)
    (ε : ℝ) : Prop :=
  T v ≠ v ∧ T (T v) = v ∧ (T v).pt = ε • L v.pt

/-- `D = w₀ ∘ δ_θ` on
vertices. -/
def LemmaHalf (Q : CoxFactor) (θ : Equiv.Perm Q.B) : Prop :=
  ∀ v ∈ verts (cpf Q.cs Q.chi), Dx Q v = act Q.cs (longest Q.cs Set.univ) (dact θ v)

def TwistAbsorb (Q : CoxFactor) (θ : Equiv.Perm Q.B) : Prop :=
  ∀ (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ →
    ∀ v ∈ verts (cpf Q.cs Q.chi), pieceT Q (some F) u (θ * δ) v = TD Q F (u * longest Q.cs Set.univ) δ v

end F56
