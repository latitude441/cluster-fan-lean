/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base022.Glue
public import Library.Base022.Defs
public import Library.Base022.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F22

namespace LineB2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section CASEB2L

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Route: `y0 =
cX (Fin.tail p)` (`Model.yZero_eq_cX_tail`), `Fin.tail p` is a simple-bond path of `2 q + 1` nodes
(`Model.isLabel3Path_tail`), so `hL` gives `σ(w') y0 = -y0` for each of the four `w'`; then `hP`. -/
theorem caseB2_line [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (q : ℕ)
    (hq : 1 ≤ q) (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) (hp0 : χ.colour (p 0) = true)
    (hB2 : CoxeterMatrix.geometricForm M (b2cStar p)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)) < 0)
    {g : W} (hg : g ∈ parabolic cs (orthNodes M (Fin.tail p)))
    (hP : Defs.CaseB2P cs χ) (hL : Defs.LineOdd cs) :
    let sg := b2cStar p + CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)
    ∀ w' ∈ ({cs.wordProd (List.ofFn (Fin.tail p)) * g, g * cs.wordProd (List.ofFn (Fin.tail p)),
        cs.wordProd (List.ofFn (Fin.tail p)).reverse * g,
        g * cs.wordProd (List.ofFn (Fin.tail p)).reverse} : Set W),
      Sphi χ (b2cStar p) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p) ∧
        sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = yZero p ∧
        CoxeterSystem.geometricRepresentation cs (χ.prod false) (yZero p) = -yZero p ∧
        CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
        Tmap χ Refl.S w' ⟨sg, yZero p⟩ = ⟨sg, yZero p⟩ ∧
        ({⟨sg, yZero p⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
        ({AtomOf.emb (CPFVtx B) {⟨sg, yZero p⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w' := by
  intro sg w' hw'
  have hy : CoxeterSystem.geometricRepresentation cs w' (yZero p) = -yZero p := by
    rw [Model.yZero_eq_cX_tail]
    exact hL q (Fin.tail p) (Model.isLabel3Path_tail hp) g hg w' hw'
  exact hP q hq p hp hp0 hB2 w' hy

end CASEB2L

end LineB2

end F22
