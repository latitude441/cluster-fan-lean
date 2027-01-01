/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Weights

variable {B : Type}

def IsFundWt [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (ω i) = if j = i then 1 else 0

noncomputable def omP (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) (t j : B) : B →₀ ℝ :=
  ω j - (F16.CoxeterMatrix.geometricForm M (ω j) (ω t) / F16.CoxeterMatrix.geometricForm M (ω t) (ω t)) • ω t

/-- `x ∈ Π_J`. -/
def InFlat [DecidableEq B] (ω : B → B →₀ ℝ) (t : B) (J : Finset B) (x : B →₀ ℝ) : Prop :=
  ∃ e : B → ℝ, x = ∑ i ∈ insert t J, e i • ω i

end Weights

section Labels

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def Fp [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (θ : Equiv.Perm B)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  F39.flab χ F (Finsupp.mapDomain θ a)

def InAset {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (a : B →₀ ℝ) : Prop :=
  ∃ i, χ.colour i = !F39.reflColour F ∧ a = -F16.simpleRoot i

def IsALabel {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (θ : Equiv.Perm B) (a : B →₀ ℝ) : Prop :=
  ∃ i, χ.colour i = !F39.reflColour F ∧ θ i = i ∧ a = -F16.simpleRoot i

def IsBLabel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (θ : Equiv.Perm B)
    (b : B →₀ ℝ) : Prop :=
  b ∈ F16.aPos cs ∧ Fp χ F θ b = b ∧ ¬ InAset χ F b

open Classical in

noncomputable def labSign {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (a : B →₀ ℝ) : ℝ :=
  if InAset χ F a then 1 else -1

open Classical in

def IsCapLabelPair [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (θ : Equiv.Perm B)
    (c d : B →₀ ℝ) : Prop :=
  c ≠ d ∧ ({c, d} : Finset (B →₀ ℝ)) ∈ F16.gammaC χ ∧ Fp χ F θ c = d ∧ Fp χ F θ d = c

noncomputable def capD [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (c d : B →₀ ℝ) :
    B →₀ ℝ :=
  F16.xv χ c + labSign χ F c • F16.xv χ d

noncomputable def capS [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (c d : B →₀ ℝ) :
    B →₀ ℝ :=
  F16.xv χ c - labSign χ F c • F16.xv χ d

/-- `x_a ∈ W . -/
def HasType [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a : B →₀ ℝ) (t : B) : Prop :=
  ∃ u₀ : W, ∃ c : ℝ, 0 < c ∧ F16.CoxeterSystem.geometricRepresentation cs u₀ (F16.xv χ a) = c • ω t

noncomputable def rho (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (t : B) (x : B →₀ ℝ) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B)) (Finsupp.mapDomain θ x)

/-- J)": a cap label pair
`{c, d}` and `u ∈ W` with `σ(u) x_c, σ(u) x_d ∈ Π_J`, `ρ_t` fixing `σ(u) d(c)` and negating `σ(u) s(c)`. -/
def CapFrameIn [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (ω : B → B →₀ ℝ) (t : B) (J : Finset B) : Prop :=
  ∃ (c d : B →₀ ℝ) (u : W), IsCapLabelPair χ F θ c d ∧
    InFlat ω t J (F16.CoxeterSystem.geometricRepresentation cs u (F16.xv χ c)) ∧
    InFlat ω t J (F16.CoxeterSystem.geometricRepresentation cs u (F16.xv χ d)) ∧
    rho cs θ t (F16.CoxeterSystem.geometricRepresentation cs u (capD χ F c d)) =
      F16.CoxeterSystem.geometricRepresentation cs u (capD χ F c d) ∧
    rho cs θ t (F16.CoxeterSystem.geometricRepresentation cs u (capS χ F c d)) =
      -F16.CoxeterSystem.geometricRepresentation cs u (capS χ F c d)

def NuSym (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (t : B) (z' : B →₀ ℝ) : Prop :=
  rho cs θ t z' = -z'

structure IsOrbitPoint [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (b' : B →₀ ℝ)
    (t : B) (J : Finset B) (e : B → ℝ) (z' : B →₀ ℝ) : Prop where
  /-- `z' ∈ W x_{b'}`. -/
  mem : ∃ w : W, F16.CoxeterSystem.geometricRepresentation cs w (F16.xv χ b') = z'

  notin : t ∉ J
  /-- the coefficients on the support are positive. -/
  pos : ∀ j ∈ J, 0 < e j
  /-- `z'` is the dominant point `∑_J e_j ω^P_j`. -/
  dom : z' = ∑ j ∈ J, e j • omP M ω t j

end Labels

end F59
