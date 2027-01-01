/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base022.Glue
public import Library.Base022.Defs
public import Library.Base022.Model
public import Library.Base022.Spart
public import Library.Base022.Vertex
public import Library.Base022.Line
public import Library.Base022.LineB2
public import Library.Base022.CaseB2
public import Library.Base022.Ridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F22

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section B2U

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W`, every `q ≥ 1` (`N = 2 q + 2 ≥ 4`: `S = 2`, `c* + Fc* = σ(t w_P) α_{p_1}`, a positive root fixed by `σ(c_Y)` whose
`X`-coordinates are twice those of `c*`. The case `q = 0` is false (an edge of label 5 at `p 1` gives `S = (3 + √5)/2`). -/
theorem b2_root_unconditional [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (hq : 1 ≤ q)
    (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    (∀ k ∈ b2N M p, c k = c (p 0) ∧
        ∃ s : Fin (2 * q + 2), Odd (s : ℕ) ∧ (coxeterGraph M).Adj (p s) k ∧
          ∀ t : Fin (2 * q + 2), (coxeterGraph M).Adj (p t) k → t = s) ∧
      b2cStar p ∈ positiveRoots cs ∧ b2Fc cs c p ∈ positiveRoots cs ∧
      CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) = (1 - b2S M p) / 2 ∧
      b2S M p < 3 ∧
      (CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) < 0 →
        b2S M p = 2 ∧
          b2cStar p + b2Fc cs c p =
            CoxeterSystem.geometricRepresentation cs (b2t cs c p * b2wP cs p) (simpleRoot (p 0)) ∧
          b2cStar p + b2Fc cs c p ∈ positiveRoots cs ∧
          CoxeterSystem.geometricRepresentation cs (tElt cs c (c (p 0))) (b2cStar p + b2Fc cs c p) =
            b2cStar p + b2Fc cs c p ∧
          ∀ i, c i ≠ c (p 0) → (b2cStar p + b2Fc cs c p) i = 2 * b2cStar p i) := by
  exact Glue.b2_root_unconditional cs q hq p hp c hc

end B2U

section SPART

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` and every bicolouring `χ` (`c = c_b c_w`, `x_v = xv χ v`,
`v_X = colPart χ X v`):
(S:
(SR: `X` = black, `F = c_w` on its linear domain) `x_v + x_{c_w v} = c_w v_X` for every `v` ("s(c) = c_w c_X
(F = SR)"), and `2 x_v = c_w v_X` for every `c_w`-fixed `v` ("c_w b_X (SR)").
SBJ states this for `c` in the linear domain of `F` and for `F`-fixed roots `b`; No hypothesis on the labels: `hc` dropped). -/
theorem s_part [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ v : B →₀ ℝ,
        xv χ v + xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) = colPart χ false v) ∧
      (∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (χ.prod true) v = v →
        (2 : ℝ) • xv χ v = colPart χ false v) ∧
      (∀ v : B →₀ ℝ,
        xv χ v + xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
          CoxeterSystem.geometricRepresentation cs (χ.prod false) (colPart χ true v)) ∧
      ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (χ.prod false) v = v →
        (2 : ℝ) • xv χ v = CoxeterSystem.geometricRepresentation cs (χ.prod false) (colPart χ true v) := by
  exact Spart.s_part cs χ

end SPART

section LINE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system (no finiteness),
every `j ≥ 1`, every simple-bond path `x 0, …, x (2 j - 2)` (`IsLabel3Path`; the odd chain) and every `g` in the
standard parabolic subgroup `W_J`, `J = orthNodes M x` (the nodes off the chain orthogonal to all of it): Not stated: -/
theorem line_contain (cs : CoxeterSystem M W) {j : ℕ} (hj : 1 ≤ j) (x : Fin (2 * j - 1) → B)
    (hx : IsLabel3Path M x) {g : W} (hg : g ∈ parabolic cs (orthNodes M x)) :
    ∀ w' ∈ ({cs.wordProd (List.ofFn x) * g, g * cs.wordProd (List.ofFn x),
        cs.wordProd (List.ofFn x).reverse * g, g * cs.wordProd (List.ofFn x).reverse} : Set W),
      CoxeterSystem.geometricRepresentation cs w' (cX x) = -cX x ∧
        ∀ t : ℝ, CoxeterSystem.geometricRepresentation cs w' (t • cX x) = -(t • cX x) := by
  exact Line.line_contain cs hj x hx hg

end LINE

section CASEB2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- path form; For finite `W`, every bicolouring `χ`, every `q ≥ 1` and every induced label-3 path
`p` of `N = 2 q + 2` nodes with `p 0` black (`Y` = black, `F = S`; with `σ = c* + Fc*` (`sg` below),
`Fc* = F c*` (`Sphi`; -/
theorem caseB2_path [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (q : ℕ)
    (hq : 1 ≤ q) (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) (hp0 : χ.colour (p 0) = true)
    (hB2 : CoxeterMatrix.geometricForm M (b2cStar p)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)) < 0)
    (w' : W) (hw' : CoxeterSystem.geometricRepresentation cs w' (yZero p) = -yZero p) :
    let sg := b2cStar p + CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)
    Sphi χ (b2cStar p) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p) ∧
      sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = yZero p ∧
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (yZero p) = -yZero p ∧
      CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
      Tmap χ Refl.S w' ⟨sg, yZero p⟩ = ⟨sg, yZero p⟩ ∧
      ({⟨sg, yZero p⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
      ({AtomOf.emb (CPFVtx B) {⟨sg, yZero p⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w' := by
  exact CaseB2.caseB2_path cs χ q hq p hp hp0 hB2 w' hw' (s_part cs χ).2.1 (Vertex.vertexS cs χ)

theorem caseB2_line [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (q : ℕ)
    (hq : 1 ≤ q) (p : Fin (2 * q + 2) → B) (hp : IsLabel3Path M p) (hp0 : χ.colour (p 0) = true)
    (hB2 : CoxeterMatrix.geometricForm M (b2cStar p)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (b2cStar p)) < 0)
    {g : W} (hg : g ∈ parabolic cs (orthNodes M (Fin.tail p))) :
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
  exact LineB2.caseB2_line cs χ q hq p hp hp0 hB2 hg
    (fun q hq p hp hp0 hB2 w' hw' => caseB2_path cs χ q hq p hp hp0 hB2 w' hw') (Line.lineOdd cs)

theorem caseB2_ridge [Finite W] [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (K0 : Finset B) (hconn : IsConnectedOn M K0) (hswap : IsColourSwap χ K0) {a : B} (ha : a ∈ K0)
    (haY : χ.colour a = true) (C : Finset B) (hC : IsComponent M (K0.erase a) C) (q : ℕ) (hq : 1 ≤ q)
    (hcard : C.card = 2 * q + 1)
    (hB2 : CoxeterMatrix.geometricForm M (cStar a C)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C)) < 0) :
    let y0 := ∑ i ∈ C.filter (fun i => χ.colour i ≠ χ.colour a), simpleRoot i
    let sg := cStar a C + CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C)
    ∀ w' : W, CoxeterSystem.geometricRepresentation cs w' y0 = -y0 →
      Sphi χ (cStar a C) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (cStar a C) ∧
        sg ∈ positiveRoots cs ∧ sg ∈ aPos cs ∧ Sphi χ sg = sg ∧ xv χ sg = y0 ∧
        CoxeterSystem.geometricRepresentation cs (χ.prod false) y0 = -y0 ∧
        CoxeterSystem.geometricRepresentation cs w' (xv χ sg) = -xv χ sg ∧
        Tmap χ Refl.S w' ⟨sg, y0⟩ = ⟨sg, y0⟩ ∧
        ({⟨sg, y0⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') ∧
        ({AtomOf.emb (CPFVtx B) {⟨sg, y0⟩}} : Finset (AtomOf (CPFVtx B))) ∈ Kfw cs χ Refl.S w' := by
  exact Ridge.caseB2_ridge cs χ K0 hconn hswap ha haY C hC q hq hcard hB2
    (fun q hq p hp hp0 hB2 w' hw' => caseB2_path cs χ q hq p hp hp0 hB2 w' hw')

end CASEB2

end F22
