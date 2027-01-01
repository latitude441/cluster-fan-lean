/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base022.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F22.Defs

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Line

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/--
for every simple-bond path `x 0, …, x (2 q)` and every `g ∈ W_J`, `J = orthNodes M x`, each of `u g`, `g u`,
`u' g`, `g u'` (`u` the linear Coxeter element of the chain, `u'` the reverse word) maps `c_X = cX x` to `-c_X`. -/
def LineOdd (cs : CoxeterSystem M W) : Prop :=
  ∀ (q : ℕ) (x : Fin (2 * q + 1) → B), IsLabel3Path M x → ∀ g ∈ parabolic cs (orthNodes M x),
    ∀ w' ∈ ({cs.wordProd (List.ofFn x) * g, g * cs.wordProd (List.ofFn x),
        cs.wordProd (List.ofFn x).reverse * g, g * cs.wordProd (List.ofFn x).reverse} : Set W),
      CoxeterSystem.geometricRepresentation cs w' (cX x) = -cX x

end Line

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `2 x_v = v_X` for every `c_b`-fixed `v`. -/
def SPartFixS [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (χ.prod true) v = v →
    (2 : ℝ) • xv χ v = colPart χ false v

/-- for a root `r ∈ Φ_{≥-1}` fixed by `S`, outside the level `Π^(0)`
(so `λ_r = c_w`), with `x_r = y`, `c_w y = -y` and `σ(w') y = -y`, the map `T = S ∘ w'` of `K(S, w')` fixes the
vertex `⟨r, y⟩`, the singleton `{⟨r, y⟩}` is an atom of `CPF(W)` under `T`, and that atom is a vertex of
`K(S, w')`. -/
def VertexS [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (r y : B →₀ ℝ) (w' : W), r ∈ aPos cs → Sphi χ r = r → r ∉ lev χ 0 → xv χ r = y →
    CoxeterSystem.geometricRepresentation cs (χ.prod false) y = -y →
    CoxeterSystem.geometricRepresentation cs w' y = -y →
      Tmap χ Refl.S w' ⟨r, y⟩ = ⟨r, y⟩ ∧
        ({⟨r, y⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
        ({AtomOf.emb (CPFVtx B) {⟨r, y⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w'

def CaseB2P [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (q : ℕ), 1 ≤ q → ∀ p : Fin (2 * q + 2) → B, IsLabel3Path M p → χ.colour (p 0) = true →
    CoxeterMatrix.geometricForm M (b2cStar p)
        (CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)) < 0 →
    ∀ w' : W, CoxeterSystem.geometricRepresentation cs w' (yZero p) = -yZero p →
      let sg := b2cStar p + CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)
      Sphi χ (b2cStar p) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p) ∧
        sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = yZero p ∧
        CoxeterSystem.geometricRepresentation cs (χ.prod false) (yZero p) = -yZero p ∧
        CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
        Tmap χ Refl.S w' ⟨sg, yZero p⟩ = ⟨sg, yZero p⟩ ∧
        ({⟨sg, yZero p⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
        ({AtomOf.emb (CPFVtx B) {⟨sg, yZero p⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w'

end CPF

end F22.Defs
