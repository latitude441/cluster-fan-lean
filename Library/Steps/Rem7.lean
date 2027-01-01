/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7e26
public import Library.Steps.P1r25
public import Library.Steps.P1sec2
public import Library.Steps.P7sec1
public import Library.Steps.P7t21
public import Library.Steps.P7l24d
public import Library.Steps.P7t25x
public import Library.Steps.X11h
public import Library.Steps.P1blc
public import Library.Steps.P1eqf
public import Library.Base049.OptStab
public import Library.Base073.Main
public import Library.Base073.Fix
public import Library.Steps.P5p81k
public import Library.Steps.P5c82
public import Library.Steps.P7meas
public import Library.Steps.P1c63p
public import Library.Steps.Oc
public import Library.Steps.P1pall
public import Library.Steps.P7p57c
public import Library.Steps.P7rot
public import Library.Steps.P4rkz
public import Library.Steps.P6oddn
public import Library.Steps.D1
public import Library.Steps.P4nzero
public import Library.Base069.TV
public import Library.Steps.P7t53
public import Library.Steps.Cap63
public import Library.Steps.Euls
public import Library.Steps.P7celc
public import Library.Steps.P7q61c
public import Library.Steps.P1l41
public import Library.StepsTwo.P2l1f
public import Library.Steps.P7thb
public import Library.Steps.P7p410
public import Library.Steps.P7refl
public import Library.Steps.P5l59b
public import Library.Steps.P7rotl
public import Library.Base047.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace REM7

section
open Finset F1 F16 FUSS P1OF

/-- The vertex map `(a, y) ↦ (H a, ε_a y)`. -/
noncomputable def isoV {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ε : (B →₀ ℝ) × ℕ → ℝ) (v : FussVtx B) : FussVtx B :=
  ⟨(P1T51B.H χ m (v.root, v.colour)).1, (P1T51B.H χ m (v.root, v.colour)).2, ε (v.root, v.colour) • v.pt⟩

open Classical in
/-- Section 2, the text after Definition 2.3, for `A₂` at `m = 1` with `J = {a}`, `J' = {b}`. -/
def HALFBLK : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (a b : B), a ≠ b → (∀ i, i = a ∨ i = b) → M a b = 3 → χ.colour a = true → χ.colour b = false →
    ∀ ρ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ 1 ρ → IsLabOrd cs (P1T51B.swapC χ) 1 ρ' →
      let C : Finset ((B →₀ ℝ) × ℕ) := {(-simpleRoot b, 1), (simpleRoot a, 1)}
      let C' : Finset ((B →₀ ℝ) × ℕ) := {(-simpleRoot b, 1), (-simpleRoot a, 1)}
      let E' : Finset ((B →₀ ℝ) × ℕ) := {(-simpleRoot a, 1), (simpleRoot b, 1)}
      let P : Finset ((B →₀ ℝ) × ℕ) := {(simpleRoot a, 1), (simpleRoot a + simpleRoot b, 1)}
      (IsCl χ 1 P ∧ Dset χ 1 ρ P = {(simpleRoot a + simpleRoot b, 1)} ∧ IsCl χ 1 (insert (-simpleRoot b, 1) (P.erase (simpleRoot a + simpleRoot b, 1))) ∧
        P1BLK.Dpos χ 1 ρ' P = ∅) ∧
      (IsCl χ 1 C ∧ Dset χ 1 ρ C = ∅ ∧ C.image (P1T51B.H χ 1) = C' ∧ IsCl (P1T51B.swapC χ) 1 C' ∧
        Dset (P1T51B.swapC χ) 1 ρ' C' = {(-simpleRoot b, 1)} ∧ IsCl (P1T51B.swapC χ) 1 E' ∧ Dset (P1T51B.swapC χ) 1 ρ' E' = ∅) ∧
      (lexLt ρ C P ∧ lexLt ρ' (P.image (P1T51B.H χ 1)) (C.image (P1T51B.H χ 1))) ∧
      ∀ ε : (B →₀ ℝ) × ℕ → ℝ,
        (∀ f ∈ gammaP χ 1, ∀ z : W, (pf χ f z).image (isoV χ 1 ε) = pf (P1T51B.swapC χ) (f.image (P1T51B.H χ 1)) (z * P1R25.xiFace cs χ f)) →
        (∅ ∈ P1BLK.parkBlock cs χ ∅ C 1 ∧ (∅ : Finset (FussVtx B)).image (isoV χ 1 ε) ∈ P1BLK.parkBlock cs (P1T51B.swapC χ) ∅ E' 1) ∧
        (∀ u : W, pf χ {(-simpleRoot b, 1)} u ∈ P1BLK.parkBlock cs χ ∅ C 1 ∧
          (pf χ {(-simpleRoot b, 1)} u).image (isoV χ 1 ε) ∈
            P1BLK.parkBlock cs (P1T51B.swapC χ) {(-simpleRoot b, 1)} C' (u * P1R25.xiFace cs χ {(-simpleRoot b, 1)})) ∧
        ¬ ∃ (F : Finset ((B →₀ ℝ) × ℕ)) (u : W), IsCl (P1T51B.swapC χ) 1 F ∧
          (P1BLK.parkBlock cs χ ∅ C 1).image (fun S => S.image (isoV χ 1 ε)) ⊆
            P1BLK.parkBlock cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) 1 ρ' F) F u

/-- Section 1, the sentence after Theorem 1.2: the case `b = -a`. -/
def NEGROOT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (γ : W),
    CAP12CW.IsCoxElt cs γ → ∀ a ∈ roots cs,
      rootRefl cs a * rootRefl cs (-a) = 1 ∧ PRINTBR.absOrd cs 1 γ ∧
      CAP11CX.Eform cs γ a (-a) = -(F16.CoxeterMatrix.geometricForm M a a) / 2 ∧ CAP11CX.Eform cs γ a (-a) ≠ 0
end

section
open Finset F1 F16 FUSS P1OF

/-- Section 2, the text on the half-step: signed weights, the Wall form at the simple roots, `H' H = R_m^m`, labels of one position. -/
def HALFTXT : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    let γ := χ.prod false * χ.prod true
    let E := CAP11CX.Eform cs γ
    let σ := CoxeterSystem.geometricRepresentation cs
    (∀ (b : B →₀ ℝ) (k : B),
      (χ.colour k = true → F16.CoxeterMatrix.geometricForm M (simpleRoot k) (TWU.lamV χ b) = 1 / 2 * b k) ∧
      (χ.colour k = false → F16.CoxeterMatrix.geometricForm M (simpleRoot k) (TWU.lamV χ b) = -(1 / 2 * b k))) ∧
    (∀ b : B →₀ ℝ, TWU.lamV χ (σ (χ.prod true) b) = -σ (χ.prod false) (TWU.lamV χ b)) ∧
    (∀ b : B →₀ ℝ, TWU.lamV (P1T51B.swapC χ) b = -TWU.lamV χ b) ∧
    (∀ (b : B →₀ ℝ) (i : B), χ.colour i = false → E (simpleRoot i) b = 1 / 2 * b i) ∧
    (∀ (b : B →₀ ℝ) (j : B), χ.colour j = true → E (simpleRoot j) b = -(1 / 2 * (σ (χ.prod true) b) j) ∧ E b (simpleRoot j) = 1 / 2 * b j) ∧
    ∀ x y : B →₀ ℝ, CAP11CX.Eform cs (χ.prod true * χ.prod false) (σ (χ.prod true) x) (σ (χ.prod true) y) = E x y) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ a ∈ labelsM cs m, P1T51B.H (P1T51B.swapC χ) m (P1T51B.H χ m a) = (rotP χ m)^[m] a ∧
        P1T51B.H χ m (P1T51B.H (P1T51B.swapC χ) m a) = (rotP (P1T51B.swapC χ) m)^[m] a ∧
        pos χ m ((rotP χ m)^[m] a) + 2 ≡ pos χ m a [MOD m * χ.order + 2]) ∧
      (∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, a ≠ b → pos χ m a = pos χ m b → CompatP χ m a b) ∧
      (∀ C, IsCl χ m C → ∀ a ∈ C, ∀ a' a'' : (B →₀ ℝ) × ℕ, IsCl χ m (insert a' (C.erase a)) → IsCl χ m (insert a'' (C.erase a)) →
        a' ≠ a'' → pos χ m a' ≠ pos χ m a'') ∧
      (∀ ρ₁ ρ₂ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ₁ → IsLabOrd cs χ m ρ₂ → ∀ C, IsCl χ m C → Dset χ m ρ₁ C = Dset χ m ρ₂ C) ∧
      ∀ ρ₁ ρ₂ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ₁ → IsLabOrd cs (P1T51B.swapC χ) m ρ₂ → ∀ C, IsCl χ m C →
        P1BLK.Dpos χ m ρ₁ C = P1BLK.Dpos χ m ρ₂ C
end

section
open Finset F1 F16 FUSS P1OF

/-- Section 2, the text before Definition 2.2: the completions of `C \ a` are `m + 1` labels, and replacing `a` by an earlier completion
gives an earlier cluster in the lexicographic order. -/
def LEXCOMP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ C, IsCl χ m C → ∀ a ∈ C,
      {a' : (B →₀ ℝ) × ℕ | IsCl χ m (insert a' (C.erase a))}.ncard = m + 1 ∧
      ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ → ∀ a' : (B →₀ ℝ) × ℕ, IsCl χ m (insert a' (C.erase a)) →
        (lexLt ρ (insert a' (C.erase a)) C ↔ ρ a' < ρ a)

/-- Section 6: `E_w = {z ∈ V ⊗ ℂ : w z̄ = z} = ker(w - 1) ⊕ i ker(w + 1)`; `z = x + i y` is the pair `(x, y)`. -/
def EWSPLIT : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W),
    ∃ E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)),
      (∀ x y, (x, y) ∈ E ↔ (CoxeterSystem.geometricRepresentation cs w x, CoxeterSystem.geometricRepresentation cs w (-y)) = (x, y)) ∧
      E = (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1)).prod (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1)) ∧
      Module.finrank ℝ E = Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1)) +
        Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1))
end

section
open Finset F1 F16 FUSS P1OF PaperVII.CoxeterBlocks

/-- Section 2, the text after the first-cluster lemma: wall normals, dual roots and the Coxeter element `Kr_f`. -/
def KRCOX : Prop :=
  ∀ (I W : Type) [Fintype I] [DecidableEq I] (M : CoxeterMatrix I) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ rank : Label I → ℕ, IsLabOrd cs χ m rank →
    ∀ C : Finset (Label I), IsCl χ m C → ∀ f ⊆ C,
      let n := wallNormal χ m .full C
      (∀ a ∈ C, n a = CoxeterSystem.geometricRepresentation cs (χ.prod false) (wallR cs (lamL χ) C a) ∧ n a ∈ roots cs ∧
        (∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M (n a) (point χ b) = 0)) ∧
      (∀ (L₁ : List (Label I)) (a : Label I) (L₂ : List (Label I)), orderedLabels rank C = L₁ ++ a :: L₂ →
        CoxeterSystem.geometricRepresentation cs ((L₁.map fun b => rootRefl cs b.1).prod) a.1 = n a ∨
        CoxeterSystem.geometricRepresentation cs ((L₁.map fun b => rootRefl cs b.1).prod) a.1 = - n a) ∧
      leftOver χ rank f = ((((orderedLabels rank C).filter fun a => decide (a ∉ f)).reverse).map fun a => rootRefl cs (n a)).prod ∧
      (∀ w : W, w ∈ pointStab χ f ↔ χ.prod false * w * χ.prod false ∈ P1C53B.WF cs χ f) ∧
      (Dset χ m rank C ⊆ f →
        D2.IsSimpleSys (residualRoots χ f) ((C \ f).image n) ∧ ((C \ f).image n).card = (C \ f).card ∧
        pointStab χ f = standardParabolic (cs := cs) n (C \ f))
end

section
open Finset

/-- (Ext): an exact sequence `0 → M → E → ℤ[G/U] → 0` of `ℤG`-modules with `M = ℤ[Y]` a permutation lattice splits. -/
def EXT : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (U : Subgroup G) (Y : Type) [Finite Y] [MulAction G Y]
    (E : Type) [AddCommGroup E] (ρ : Representation ℤ G E)
    (i : MonoidAlgebra ℤ Y →ₗ[ℤ] E) (q : E →ₗ[ℤ] MonoidAlgebra ℤ (G ⧸ U)),
    Function.Injective i → Function.Surjective q → (∀ e, q e = 0 ↔ ∃ p, i p = e) →
    (∀ g p, i (Representation.ofMulAction ℤ G Y g p) = ρ g (i p)) →
    (∀ g e, q (ρ g e) = Representation.ofMulAction ℤ G (G ⧸ U) g (q e)) →
    ∃ s : MonoidAlgebra ℤ (G ⧸ U) →ₗ[ℤ] E, (∀ x, q (s x) = x) ∧
      ∀ g x, s (Representation.ofMulAction ℤ G (G ⧸ U) g x) = ρ g (s x)

/-- `H¹(U, M) = 0` for a permutation lattice `M = ℤ[Y]` of a finite group `U`: every crossed homomorphism is principal;
in particular `Hom(V, ℤ) = 0`. -/
def H1ZERO : Prop :=
  (∀ (U : Type) [Group U] [Finite U] (Y : Type) [Finite Y] [MulAction U Y] (c : U → MonoidAlgebra ℤ Y),
    (∀ g h, c (g * h) = c g + Representation.ofMulAction ℤ U Y g (c h)) →
      ∃ m, ∀ g, c g = Representation.ofMulAction ℤ U Y g m - m) ∧
  ∀ (V : Type) [Group V] [Finite V] (f : V →* Multiplicative ℤ), f = 1

/-- The swap and the diagonal sign lattice of the group of order `2`: equal over `ℚ`, not over `ℤ`. -/
def NOTINT : Prop :=
  ∃ A D : Matrix (Fin 2) (Fin 2) ℤ, A * A = 1 ∧ D * D = 1 ∧ (A.trace = D.trace) ∧
    (∃ P : Matrix (Fin 2) (Fin 2) ℚ, IsUnit P ∧ P * A.map (Int.cast : ℤ → ℚ) = D.map (Int.cast : ℤ → ℚ) * P) ∧
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℤ, IsUnit P ∧ P * A = D * P
end

section
open Finset F1 F16

attribute [local instance] F16.CPFVtx.linearOrder

/-- The `0`-chain `[p] - [q]`, as a function on the faces. -/
def dif {V : Type} [DecidableEq V] (p q : V) (t : Finset V) : ℤ := (if t = {p} then 1 else 0) - (if t = {q} then 1 else 0)

/-- Section 3: the smallest case `W = A₁`, `m = 1`. -/
def A1BASIS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i : B), (∀ j, j = i) →
    ∃ ap am bp bm : CPFVtx B,
      ([ap, am, bp, bm].Nodup ∧ ap.root = simpleRoot i ∧ am.root = simpleRoot i ∧ bp.root = -simpleRoot i ∧ bm.root = -simpleRoot i ∧
        am.pt = -ap.pt ∧ bm.pt = -bp.pt) ∧
      cpf cs χ = {∅, {ap}, {am}, {bp}, {bm}} ∧
      (act cs (cs.simple i) ap = am ∧ act cs (cs.simple i) am = ap ∧ act cs (cs.simple i) bp = bm ∧ act cs (cs.simple i) bm = bp) ∧
      (∀ w : W, w = 1 ∨ w = cs.simple i) ∧
      let β : Fin 3 → Finset (CPFVtx B) → ℤ := ![dif ap am, dif bp ap, dif am bm]
      (∀ k, (fun t => β k t.1) ∈ LinearMap.ker (bd (cpf cs χ) 0 (0 - 1))) ∧
      LinearMap.range (bd (cpf cs χ) (0 + 1) 0) = ⊥ ∧
      (∀ z ∈ LinearMap.ker (bd (cpf cs χ) 0 (0 - 1)), ∃! x : Fin 3 → ℤ, ∀ t, z t = ∑ k, x k * β k t.1) ∧
      ∀ t : Finset (CPFVtx B),
        β 0 (t.image (act cs (cs.simple i))) = -β 0 t ∧ β 1 (t.image (act cs (cs.simple i))) = -β 2 t
end

section
open Finset F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The setwise stabiliser `N(Y)` of a subspace. -/
def stabSub {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) : Subgroup W where
  carrier := {g | Y.map (CoxeterSystem.geometricRepresentation cs g) = Y}
  mul_mem' := by
    intro a b ha hb
    change Y.map (CoxeterSystem.geometricRepresentation cs (a * b)) = Y
    rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
    rw [show Y.map (CoxeterSystem.geometricRepresentation cs b) = Y from hb]
    exact ha
  one_mem' := by
    change Y.map (CoxeterSystem.geometricRepresentation cs 1) = Y
    rw [map_one]; exact Submodule.map_id Y
  inv_mem' := by
    intro a ha
    change Y.map (CoxeterSystem.geometricRepresentation cs a⁻¹) = Y
    conv_lhs => rw [← show Y.map (CoxeterSystem.geometricRepresentation cs a) = Y from ha]
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    exact Submodule.map_id Y

/-- Sections 3 and 4: stabilisers of the faces, the faces inside a flat, and the number of the faces over `f` of a given span. -/
def FACESTAB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ),
    (∀ S ∈ cpfL cs χ m, ∀ v ∈ S, ∀ v' ∈ S, v.root = v'.root → v.colour = v'.colour → v = v') ∧
    (∀ S ∈ cpfL cs χ m, ∀ w : W,
      (S.image (P1BLK.actVtx cs w) = S ↔ ∀ v ∈ S, P1BLK.actVtx cs w v = v) ∧
      (S.image (P1BLK.actVtx cs w) = S ↔ ∀ x ∈ P1BLC.spanPts S, CoxeterSystem.geometricRepresentation cs w x = x)) ∧
    (∀ S ∈ cpfL cs χ m, ∃ p ∈ P1BLC.spanPts S,
      (∀ w : W, CoxeterSystem.geometricRepresentation cs w p = p ↔ S.image (P1BLK.actVtx cs w) = S) ∧
      (∀ w : W, ¬ P1BLC.spanPts S ≤ PRINTBR.fixSp cs w → p ∉ PRINTBR.fixSp cs w) ∧
      ∃ (x : W) (K : Set B), ∀ w : W, S.image (P1BLK.actVtx cs w) = S ↔ x⁻¹ * w * x ∈ F16.parabolic cs K) ∧
    (∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y → ∀ S ∈ cpfL cs χ m,
      (P1BLC.spanPts S ≤ Y ↔ ∀ w : W, (∀ y ∈ Y, CoxeterSystem.geometricRepresentation cs w y = y) → S.image (P1BLK.actVtx cs w) = S)) ∧
    ∀ (f : Finset ((B →₀ ℝ) × ℕ)) (Y : Submodule ℝ (B →₀ ℝ)), (∃ z : W, P1BLC.spanPts (pf χ f z) = Y) →
      {S | ∃ z : W, S = pf χ f z ∧ P1BLC.spanPts S = Y}.ncard * Nat.card (P1EQF.WX cs Y) = Nat.card (stabSub cs Y)
end

section
open Finset F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The series of the text: the sum over the flats `X ⊆ U` of `(-1)^(dim X) χ(X, -t) (s / (1 - s))^(dim X)`. -/
noncomputable def flatSer {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (t : ℤ) (U : Submodule ℝ (B →₀ ℝ)) : PowerSeries ℤ :=
  ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ U),
    PowerSeries.C ((-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-t)) * P5C82.geomTail 1 ^ Module.finrank ℝ X

/-- Section 4: the graded trace of `w` on the face ring of either parking complex, and the Hilbert series. -/
def GRTR : Prop :=
  (1 - PowerSeries.X) * P5C82.geomTail 1 = PowerSeries.X ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (K : Finset (Finset (FussVtx B))) (t : ℤ),
      ((K = cpfL cs χ m ∧ t = (m : ℤ) * (P2L2.hC χ : ℤ) + 1) ∨ (K = P1T51B.cpfPos cs χ m ∧ t = (m : ℤ) * (P2L2.hC χ : ℤ) - 1)) →
      (∀ S ∈ K, S.card = Module.finrank ℝ (P1BLC.spanPts S)) ∧
      ∀ (k : Type) [Field k],
        (∀ w : W,
          (∃ f : P5P81K.FaceRing k K →ₐ[k] P5P81K.FaceRing k K,
            ∀ v, f (P5P81K.cls k K (MvPolynomial.X v)) = P5P81K.cls k K (MvPolynomial.X (P1BLK.actVtx cs w v))) ∧
          ∀ f : P5P81K.FaceRing k K →ₐ[k] P5P81K.FaceRing k K,
            (∀ v, f (P5P81K.cls k K (MvPolynomial.X v)) = P5P81K.cls k K (MvPolynomial.X (P1BLK.actVtx cs w v))) →
            ∃ h : ∀ d : ℕ, ∀ x ∈ P5P81K.piece k K d, f x ∈ P5P81K.piece k K d,
              PowerSeries.mk (fun d => LinearMap.trace k (P5P81K.piece k K d) (f.toLinearMap.restrict (h d))) =
                PowerSeries.map (Int.castRingHom k) (flatSer cs μ t (PRINTBR.fixSp cs w))) ∧
        PowerSeries.mk (fun d => (Module.finrank k (P5P81K.piece k K d) : ℤ)) = flatSer cs μ t ⊤
end

section
open Finset F1 F16 F18
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The multiplicity of the regular representation. -/
noncomputable def aR (Q : CoxFactor) : ℤ := (((Q.chi.order : ℤ) + 1) ^ Fintype.card Q.B - (-1) ^ Fintype.card Q.B) / ((Q.chi.order : ℤ) + 2)

/-- The `η`-eigenspace of `R` on the top cycles over `ℂ`. -/
noncomputable def eigC (Q : CoxFactor) (η : ℂ) : Submodule ℂ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  LinearMap.ker (P7P57C.bdC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) ⊓
    LinearMap.ker (P7P57C.pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi) - η • LinearMap.id)

def ROTMOD : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    ((Q.chi.order : ℤ) + 2) * aR Q = ((Q.chi.order : ℤ) + 1) ^ Fintype.card Q.B - (-1) ^ Fintype.card Q.B ∧
    (Module.finrank ℂ (eigC Q 1) : ℤ) = aR Q + (-1) ^ Fintype.card Q.B ∧
    (∀ η : ℂ, η ^ (Q.chi.order + 2) = 1 → η ≠ 1 → (Module.finrank ℂ (eigC Q η) : ℤ) = aR Q) ∧
    P7P57C.Uall Q = eigC Q ((-1) ^ (Fintype.card Q.B + 1)) ∧
    (Odd (Fintype.card Q.B) → (Module.finrank ℂ (P7P57C.Uall Q) : ℤ) = aR Q - 1) ∧
    (Even (Fintype.card Q.B) → Even Q.chi.order → (Module.finrank ℂ (P7P57C.Uall Q) : ℤ) = aR Q) ∧
    (Odd Q.chi.order → Module.finrank ℂ (P7P57C.Uall Q) = 0) ∧
    (Odd (Fintype.card Q.B) ∨ (Even (Fintype.card Q.B) ∧ Even Q.chi.order) ∨ Odd Q.chi.order)
end

section
open Finset F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Section 5: the Coxeter number is odd only for `A_n` with `n` even and for `I_2(p)` with `p` odd. -/
def HODD : Prop :=
  ∀ Q : CoxFactor, Odd Q.chi.order →
    (Even (Fintype.card Q.B) ∧ ∃ e : Q.B ≃ Fin (Fintype.card Q.B), ∀ i j, Q.M i j = CoxeterMatrix.A (Fintype.card Q.B) (e i) (e j)) ∨
    (Fintype.card Q.B = 2 ∧ ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ ∀ i j, i ≠ j → Q.M i j = p)
end

section
open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The Coxeter matrix of `D₄`; the node `1` (the `α₂` of the text) is the branch node. -/
def d4 : Matrix (Fin 4) (Fin 4) ℕ := !![1, 3, 2, 2; 3, 1, 3, 3; 2, 3, 1, 2; 2, 3, 2, 1]

/-- The example after Theorem 5.5. -/
def D4EX : Prop :=
  ∀ (Q : CoxFactor) (e : Q.B ≃ Fin 4), (∀ i j, Q.M i j = d4 (e i) (e j)) →
    ∃ u : Fin 4 → (Q.B →₀ ℝ),
      (simpleRoot (e.symm 0) = u 0 - u 1 ∧ simpleRoot (e.symm 1) = u 1 - u 2 ∧ simpleRoot (e.symm 2) = u 2 - u 3 ∧
        simpleRoot (e.symm 3) = u 2 + u 3) ∧
      (∀ i j, F16.CoxeterMatrix.geometricForm Q.M (u i) (u j) = if i = j then 1 / 2 else 0) ∧
      ∃ w : Q.G, F16.CoxeterSystem.geometricRepresentation Q.cs w (u 0) = u 1 ∧ F16.CoxeterSystem.geometricRepresentation Q.cs w (u 1) = - u 0 ∧ F16.CoxeterSystem.geometricRepresentation Q.cs w (u 2) = u 3 ∧ F16.CoxeterSystem.geometricRepresentation Q.cs w (u 3) = - u 2 ∧
        (∀ x, F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) x = -x) ∧
        (∀ x, (F16.CoxeterSystem.geometricRepresentation Q.cs w x = x ∨ F16.CoxeterSystem.geometricRepresentation Q.cs w x = -x) → x = 0) ∧
        PRINTBR.reflLen Q.cs (w * w) = 4 ∧
        (∀ r ∈ roots Q.cs, ∀ x, (F16.CoxeterSystem.geometricRepresentation Q.cs w x = x ∨ F16.CoxeterSystem.geometricRepresentation Q.cs w x = -x) → F16.CoxeterMatrix.geometricForm Q.M r x = 0) ∧
        RHOP.bw Q w = 1 ∧
        ∀ F F' : F16.Refl, (∀ j, HXRF.InJ Q F j ↔ e j = 1) → (∀ j, HXRF.InJ Q F' j ↔ e j ≠ 1) →
          RHOP.sizeJ Q F = 1 ∧ RHOP.sizeJ Q F' = 3 ∧
          RHOP.corrJ Q F w = -2 ∧ RHOP.corrJ Q F' w = 2 ∧ RHOP.twoR Q F w = 0 ∧ RHOP.twoR Q F' w = 0 ∧
          2 * RHOP.sizeJ Q F - (PRINTBR.reflLen Q.cs (w * w) : ℤ) = 2 * (-1) ∧
          2 * RHOP.sizeJ Q F' - (PRINTBR.reflLen Q.cs (w * w) : ℤ) = 2 * 1 ∧
          (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1))) = 0
end

section
open Finset F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- The number of the vertices on `Y` that `d ∘ w` fixes. -/
noncomputable def fixOn (Q : F18.CoxFactor) (d : Refl) (w : Q.G) (Y : Submodule ℝ (Q.B →₀ ℝ)) : ℕ :=
  ((verts (cpf Q.cs Q.chi)).filter fun v : CPFVtx Q.B => v.pt ∈ Y ∧ Tmap Q.chi d w v = v).card

/-- Section 6, the text before Theorem 6.2: on a `w`-stable line one of the two reflection measures is `2` and the other `0` when `h` is
even (each is `1` when `h` is odd). -/
def MEAS : Prop :=
  ∀ Q : F18.CoxFactor, ∀ Y : Submodule ℝ (Q.B →₀ ℝ), Module.finrank ℝ Y = 1 →
    (letI : Fintype Q.G := Fintype.ofFinite Q.G; letI : DecidableEq Q.G := Classical.decEq Q.G; P2T1.IsFlat Q.cs Y) →
    ∀ w : Q.G, Y.map (CoxeterSystem.geometricRepresentation Q.cs w) = Y →
      (Even Q.chi.order → (fixOn Q Refl.S w Y = 2 ∧ fixOn Q Refl.SR w Y = 0) ∨ (fixOn Q Refl.S w Y = 0 ∧ fixOn Q Refl.SR w Y = 2)) ∧
      (Odd Q.chi.order → fixOn Q Refl.S w Y = 1 ∧ fixOn Q Refl.SR w Y = 1)
end

section
open Finset F1 F16 FUSS P1OF
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Section 2, the slices: every positive root `b` lies in exactly one slice `s`; the positions of the labels; `c_J` permutes the positive roots
other than the `α_j`, `j ∈ J`, and takes slice `s` to slice `s - 1` of the exchanged colouring, and the `α_j`, `j ∈ J`, are the last slice there. -/
def SLICES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs,
      (∀ b ∈ positiveRoots cs, ∃! s : ℕ, InSlice χ s b) ∧
      (∀ m : ℕ, (∀ b ∈ positiveRoots cs, ∀ s k : ℕ, InSlice χ s b → pos χ m (b, k) = s + (k - 1) * χ.order) ∧
        (∀ i, χ.colour i = false → pos χ m (-simpleRoot i, 1) = 0) ∧ ∀ j, χ.colour j = true → pos χ m (-simpleRoot j, 1) = m * χ.order + 1) ∧
      (∀ b ∈ positiveRoots cs, (∀ j, χ.colour j = true → b ≠ simpleRoot j) →
        CoxeterSystem.geometricRepresentation cs (χ.prod true) b ∈ positiveRoots cs ∧
        (∀ j, χ.colour j = true → CoxeterSystem.geometricRepresentation cs (χ.prod true) b ≠ simpleRoot j) ∧
        ∀ s : ℕ, InSlice χ s b → 1 < s ∧ InSlice (P1T51B.swapC χ) (s - 1) (CoxeterSystem.geometricRepresentation cs (χ.prod true) b)) ∧
      ∀ b ∈ positiveRoots cs, InSlice (P1T51B.swapC χ) χ.order b ↔ ∃ j, χ.colour j = true ∧ b = simpleRoot j

/-- Section 5, after the proof on the parity cells: -/
def XSUM : Prop :=
  ∀ Q : F18.CoxFactor, Even Q.chi.order → ∀ w : Q.G,
    (Even (Fintype.card Q.B) → P7CELC.XF Q w Refl.S = P7CELC.XF Q w Refl.SR) ∧
    (Odd (Fintype.card Q.B) → P7CELC.XF Q w Refl.S + P7CELC.XF Q w Refl.SR = 1)
end

section
open Finset F1 F16 F18
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Section 6, the paragraph on `A_3`: the one-dimensional flats form two orbits of `W`, with `4` and `3` elements; two different labels whose lines are in the
orbit of `3` elements are never compatible. -/
def A3LINES : Prop :=
  ∀ (Q : CoxFactor) (e : Q.B ≃ Fin 3), (∀ i j, Q.M (e.symm i) (e.symm j) = _root_.CoxeterMatrix.A 3 i j) →
    ∃ X₄ X₃ : Submodule ℝ (Q.B →₀ ℝ),
      {X | ∃ g : Q.G, X = X₄.map (CoxeterSystem.geometricRepresentation Q.cs g)}.ncard = 4 ∧
      {X | ∃ g : Q.G, X = X₃.map (CoxeterSystem.geometricRepresentation Q.cs g)}.ncard = 3 ∧
      (∀ X : Submodule ℝ (Q.B →₀ ℝ), (Module.finrank ℝ X = 1 ∧ P2T1.IsFlat Q.cs X) ↔
        (∃ g : Q.G, X = X₄.map (CoxeterSystem.geometricRepresentation Q.cs g)) ∨ ∃ g : Q.G, X = X₃.map (CoxeterSystem.geometricRepresentation Q.cs g)) ∧
      ∀ a ∈ aPos Q.cs, ∀ b ∈ aPos Q.cs, a ≠ b →
        (∃ g : Q.G, Submodule.span ℝ {xv Q.chi a} = X₃.map (CoxeterSystem.geometricRepresentation Q.cs g)) →
        (∃ g : Q.G, Submodule.span ℝ {xv Q.chi b} = X₃.map (CoxeterSystem.geometricRepresentation Q.cs g)) → ¬ Compat Q.chi a b
end

section
open Finset F1 F16 FUSS P1OF
attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Section 2, the paragraph on compatibility: a power of `R_m^m` carries each label to a negative simple root; `H R_m^m = R'_m^m H`; `H` fixes `-α_i`, `i ∈ J'`, and
does not change the coefficient of `α_i` in a label. -/
def POWERS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ a ∈ labelsM cs m, ∃ (k : ℕ) (i : B), ((rotP χ m)^[m])^[k] a = (-simpleRoot i, 1)) ∧
      (∀ a ∈ labelsM cs m, P1T51B.H χ m ((rotP χ m)^[m] a) = (rotP (P1T51B.swapC χ) m)^[m] (P1T51B.H χ m a)) ∧
      ∀ i, χ.colour i = false → P1T51B.H χ m (-simpleRoot i, 1) = (-simpleRoot i, 1) ∧ ∀ a ∈ labelsM cs m, (P1T51B.H χ m a).1 i = a.1 i

/-- Section 5, after the proof of the rotation: if `-1 ∈ W`, then `h` is even and `R^((h+2)/2)` is the action of `-1` on the vertices. -/
def HALFROT : Prop :=
  ∀ Q : F18.CoxFactor, 2 ≤ Fintype.card Q.B → ∀ z : Q.G, (∀ v, CoxeterSystem.geometricRepresentation Q.cs z v = -v) →
    Even Q.chi.order ∧ ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[(Q.chi.order + 2) / 2] v = act Q.cs z v
end

section
open Finset F1 F16

/-- Introduction and Section 4: `∑ 2 a aᵀ / (a, a)` over the positive roots is `h` for `W` irreducible, and over the positive roots of an irreducible component
`C` of the pointwise stabiliser of a flat `Y` it is the Coxeter number `h_C` on the span of the roots of `C`. -/
def COXSUM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (F26.IsIrreducible M → ∀ (χ : Bicolouring cs) (v : B →₀ ℝ),
      ∑ᶠ a ∈ positiveRoots cs, (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a = (χ.order : ℝ) • v) ∧
    ∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C →
      ∀ v ∈ Submodule.span ℝ {a | a ∈ roots cs ∧ rootRefl cs a ∈ C},
        ∑ᶠ a ∈ {a | a ∈ positiveRoots cs ∧ rootRefl cs a ∈ C},
          (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a = (P2L1F.coxNumC cs C : ℝ) • v
end

section
open Finset F1 F16 FUSS P1OF TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The boundary map of the oriented chains with coefficients in the ring `A`: the integral boundary matrix, applied to `A`-valued chains. -/
def bdA (A : Type) [Ring A] {V : Type} [LinearOrder V] (K : Finset (Finset V)) (m n : ℤ) : (faces K m → A) →ₗ[A] (faces K n → A) where
  toFun x t := ∑ s, bdMatrix K m n t s • x s
  map_add' x y := by funext t; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => (mul_smul_comm _ _ _).symm

/-- Reduced simplicial homology with coefficients in the ring `A` (cycles modulo the boundaries that are cycles, as for `ℤ`). -/
abbrev homA (A : Type) [Ring A] {V : Type} [LinearOrder V] (K : Finset (Finset V)) (n : ℤ) : Type :=
  LinearMap.ker (bdA A K n (n - 1)) ⧸ (LinearMap.range (bdA A K (n + 1) n)).comap (LinearMap.ker (bdA A K n (n - 1))).subtype

open Classical in
/-- The action of `w ∈ W` on the oriented chains with coefficients in `A`: at `t` the orientation sign times the coefficient at `w⁻¹ t`. -/
noncomputable def actA (A : Type) [Ring A] {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)
    (K : Finset (Finset (FussVtx B))) (k : ℤ) (c : faces K k → A) : faces K k → A :=
  fun t =>
    if h : t.1.image (P1BLK.actVtx cs w⁻¹) ∈ faces K k then
      P7P38.invSign (P1BLK.actVtx cs w) (t.1.image (P1BLK.actVtx cs w⁻¹)) • c ⟨t.1.image (P1BLK.actVtx cs w⁻¹), h⟩
    else 0

/-- For the complex `K` with the set of blocks `Bl`: the top homology over the ring `A` is the base change of the integral one, and it is the
permutation module of the blocks over `A`, twisted by `det`. -/
def OVERRING {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (K : Finset (Finset (FussVtx B))) (Bl : Set (Finset (Finset (FussVtx B)))) : Prop :=
  ∀ (A : Type) [Ring A],
    (∃ e : A ⊗[ℤ] homology K ((Fintype.card B : ℤ) - 1) ≃ₗ[A] homA A K ((Fintype.card B : ℤ) - 1),
      ∀ (a : A) (z : LinearMap.ker (bd K ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1)))
        (y : LinearMap.ker (bdA A K ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1))),
        (∀ t, y.1 t = z.1 t • a) → e (a ⊗ₜ[ℤ] Submodule.Quotient.mk z) = Submodule.Quotient.mk y) ∧
    ∃ Θ : homA A K ((Fintype.card B : ℤ) - 1) ≃ₗ[A] ↥(Finsupp.supported A A Bl),
      ∀ (w : W) (s : ℤ), (s : ℝ) = LinearMap.det (CoxeterSystem.geometricRepresentation cs w) →
        ∀ (y y' : LinearMap.ker (bdA A K ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1))) (f f' : ↥(Finsupp.supported A A Bl)),
          y'.1 = actA A cs w K ((Fintype.card B : ℤ) - 1) y.1 →
          Θ (Submodule.Quotient.mk y) = f →
          (f' : Finset (Finset (FussVtx B)) →₀ A) = Finsupp.mapDomain (P7P38.blockAct cs w) (f : Finset (Finset (FussVtx B)) →₀ A) →
          Θ (Submodule.Quotient.mk y') = s • f'

/-- Section 3, after the remarks: "Theorem 3.5 fixes the lattice, hence the top homology over every ring", for both parking complexes. -/
def EVERYRING : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      OVERRING cs (cpfL cs χ m) (P7THB.blocks χ (IsCl χ m) (Dset χ m ρ)) ∧
      OVERRING cs (P1T51B.cpfPos cs χ m)
        (P7THB.blocks χ (fun C => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (P1BLK.Dpos χ m ρ'))
end

section
open Finset F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Section 6, the text before Theorem 6.2, the whole sentence. (1) `F ∘ w` permutes the vertices of the parking complex; the empty face is a face, the only
one of span `0`, and `a_0(S, w) - (-1)^n a_0(SR, w) = 1 - (-1)^n`. (2) `B_2`, `w = 1`: `K(S, 1)` and `K(SR, 1)` have four vertices each; each vertex lies on a
line; no line holds a vertex of both; on the line of a simple root one of `a_X(S, 1)`, `a_X(SR, 1)` is `2` and the other `0`. -/
def B2LINES : Prop :=
  (∀ (Q : CoxFactor) (w : Q.G),
    (∀ F : Refl, ∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧
    (∅ ∈ LTJ.Xc Q ∧ ∀ s ∈ LTJ.Xc Q, P7P410.spanF Q s = ⊥ ↔ s = ∅) ∧
    ∀ gS gSR : Equiv.Perm (LTJ.Vt Q), (∀ v, (gS v : CPFVtx Q.B) = Tmap Q.chi Refl.S w v) → (∀ v, (gSR v : CPFVtx Q.B) = Tmap Q.chi Refl.SR w v) →
      P7P410.aX Q ⊥ gS - (-1) ^ Fintype.card Q.B * P7P410.aX Q ⊥ gSR = 1 - (-1) ^ Fintype.card Q.B) ∧
  ∀ (Q : CoxFactor) (i j : Q.B), i ≠ j → (∀ k, k = i ∨ k = j) → Q.M i j = 4 →
    (verts (Kfw Q.cs Q.chi Refl.S 1)).card = 4 ∧ (verts (Kfw Q.cs Q.chi Refl.SR 1)).card = 4 ∧
    (∀ F : Refl, ∀ O ∈ verts (Kfw Q.cs Q.chi F 1), Module.finrank ℝ (CAPNUX.spanOf Q O.val) = 1) ∧
    (∀ O ∈ verts (Kfw Q.cs Q.chi Refl.S 1), ∀ O' ∈ verts (Kfw Q.cs Q.chi Refl.SR 1), CAPNUX.spanOf Q O.val ≠ CAPNUX.spanOf Q O'.val) ∧
    ∀ k : Q.B, P2T1.IsFlat Q.cs (Submodule.span ℝ {simpleRoot k}) ∧
      ∀ gS gSR : Equiv.Perm (LTJ.Vt Q), (∀ v, (gS v : CPFVtx Q.B) = Tmap Q.chi Refl.S 1 v) → (∀ v, (gSR v : CPFVtx Q.B) = Tmap Q.chi Refl.SR 1 v) →
        (P7P410.aX Q (Submodule.span ℝ {simpleRoot k}) gS = 2 ∧ P7P410.aX Q (Submodule.span ℝ {simpleRoot k}) gSR = 0) ∨
        (P7P410.aX Q (Submodule.span ℝ {simpleRoot k}) gS = 0 ∧ P7P410.aX Q (Submodule.span ℝ {simpleRoot k}) gSR = 2)
end

section
open Finset F1 F16 FUSS P1OF
attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Section 5, the text after the corollary on the rotation on the labels: the order of `R_m` on the labels is `(mh + 2)/2` if `-1 ∈ W`, and `mh + 2` otherwise. -/
def RMORD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ((∃ z : W, ∀ v, CoxeterSystem.geometricRepresentation cs z v = -v) →
        Even (m * χ.order + 2) ∧ IsLeast {k : ℕ | 0 < k ∧ ∀ a ∈ labelsM cs m, (rotP χ m)^[k] a = a} ((m * χ.order + 2) / 2)) ∧
      ((¬ ∃ z : W, ∀ v, CoxeterSystem.geometricRepresentation cs z v = -v) →
        IsLeast {k : ℕ | 0 < k ∧ ∀ a ∈ labelsM cs m, (rotP χ m)^[k] a = a} (m * χ.order + 2))
end

def UNIT_REM7 : Prop :=
  NEGROOT ∧ HALFTXT ∧ LEXCOMP ∧ HALFBLK ∧ KRCOX ∧ EXT ∧ H1ZERO ∧ NOTINT ∧ A1BASIS ∧
  FACESTAB ∧ GRTR ∧ ROTMOD ∧ HODD ∧ D4EX ∧ MEAS ∧ EWSPLIT ∧ SLICES ∧ XSUM ∧ A3LINES ∧ POWERS ∧ HALFROT ∧ COXSUM ∧ EVERYRING ∧ B2LINES ∧ RMORD

end REM7

namespace REM7

section
open Finset F1 F16 FUSS P1OF

namespace A2
theorem negroot : NEGROOT := by
  intro B W _ _ M _ _ cs γ hγ a ha
  obtain ⟨w, i, h⟩ := ha
  have h1 : rootRefl cs a = w * cs.simple i * w⁻¹ := by
    obtain ⟨v, j, hv, hv'⟩ := Classical.epsilon_spec (p := IsRootReflection cs a) ⟨_, w, i, h, rfl⟩
    exact hv'.trans (F16.Glue.conj_eq_of_root_eq cs (hv.trans h.symm))
  have h2 : rootRefl cs (-a) = w * cs.simple i * w⁻¹ := by
    have hq : CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) = -a := by
      rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot, h]
    obtain ⟨v, j, hv, hv'⟩ := Classical.epsilon_spec (p := IsRootReflection cs (-a)) ⟨_, w * cs.simple i, i, hq, rfl⟩
    refine hv'.trans ((F16.Glue.conj_eq_of_root_eq cs (hv.trans hq.symm)).trans ?_)
    group
  have hE := ((CAP11CX.unitProof_CAP11CX B W M cs γ hγ).2 a a).2.1
  have hneg : CAP11CX.Eform cs γ a (-a) = - CAP11CX.Eform cs γ a a := by unfold CAP11CX.Eform; rw [map_neg]
  have hpos := F16.Glue.geometricForm_pos cs a (F16.Glue.root_ne_zero cs ⟨w, i, h⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h2]
    have := cs.simple_mul_simple_self i
    calc _ = w * (cs.simple i * cs.simple i) * w⁻¹ := by group
      _ = 1 := by rw [this]; group
  · have h0 : PRINTBR.reflLen cs (1 : W) = 0 := by
      unfold PRINTBR.reflLen
      exact Nat.sInf_eq_zero.2 (Or.inl ⟨[], rfl, by simp, rfl⟩)
    unfold PRINTBR.absOrd; rw [h0]; simp
  · rw [hneg, hE]; ring
  · rw [hneg, hE]; linarith

theorem mem_pb {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (D C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (S : Finset (FussVtx B)) :
    S ∈ P1BLK.parkBlock cs χ D C u ↔ ∃ f, D ⊆ f ∧ f ⊆ C ∧ ∃ v ∈ P1C53B.WF cs χ D, S = pf χ f (u * v) := by
  simp only [P1BLK.parkBlock, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Prod.exists]
  constructor
  · rintro ⟨f, v, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨f, h2, h1, v, h3, h4.symm⟩
  · rintro ⟨f, h2, h1, v, h3, h4⟩
    exact ⟨f, v, ⟨⟨h1, h2⟩, h3⟩, h4.symm⟩

theorem mem_pf {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) (v : FussVtx B) :
    v ∈ pf χ f z ↔ ∃ a ∈ f, (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) = v := by
  simp only [pf, Finset.mem_image]

theorem halfblk : HALFBLK := by
  classical
  intro B W _ M _ _ cs χ a b hab hc h3 ha hb ρ ρ' hρ hρ' C C' E' P
  obtain ⟨l1, l2, l3, l4, l5, ⟨h1, h2, h3'⟩, l7, s0, s1, s2, s3, s4, l8, l9⟩ := P7E26.unitProof_P7E26 B W M cs χ a b hab hc h3 ha hb
  have hc' : ∀ i, i = b ∨ i = a := fun i => (hc i).symm
  obtain ⟨m1, m2, m3, m4, m5, ⟨k1, k2, k3⟩, -⟩ := P7E26.unitProof_P7E26 B W M cs (P1T51B.swapC χ) b a hab.symm hc' ((M.symmetric _ _).trans h3)
    (by simp [P1T51B.swapC, hb]) (by simp [P1T51B.swapC, ha])
  have eC : C = P7E26.cl a b 0 := rfl
  have eP : P = P7E26.cl a b 2 := rfl
  have eC' : C' = P7E26.cl b a 1 := by simp [C', P7E26.cl, P7E26.lb, Finset.pair_comm]
  have eE' : E' = P7E26.cl b a 0 := rfl
  have H0 : P1T51B.H χ 1 (-simpleRoot b, 1) = (-simpleRoot b, 1) := by
    unfold P1T51B.H; rw [ite_eq_left ⟨b, hb, rfl⟩]
  have H1 : P1T51B.H χ 1 (simpleRoot a, 1) = (-simpleRoot a, 1) := h1
  have H2 : P1T51B.H χ 1 (simpleRoot a + simpleRoot b, 1) = (simpleRoot b, 1) := h2
  have iC : C.image (P1T51B.H χ 1) = C' := by simp [C, C', H0, H1]
  have iP : P.image (P1T51B.H χ 1) = E' := by simp [P, E', H1, H2]
  have hba : (-simpleRoot b : B →₀ ℝ) ≠ -simpleRoot a := by
    intro h; apply hab; have := congrArg (fun v : B →₀ ℝ => v a) h; simp [simpleRoot, hab.symm] at this
  have hbb : (-simpleRoot b : B →₀ ℝ) ≠ simpleRoot b := by
    intro h; have := congrArg (fun v : B →₀ ℝ => v b) h; simp [simpleRoot] at this; linarith
  have uniq0 : ∀ F, IsCl (P1T51B.swapC χ) 1 F → Dset (P1T51B.swapC χ) 1 ρ' F = ∅ → F = E' := by
    intro F hF hD
    obtain ⟨k, rfl⟩ := (m3 F).1 hF
    rw [(m5 ρ' hρ').2] at hD
    fin_cases k
    · rfl
    all_goals simp [P7E26.rf] at hD
  have pfe : ∀ (κ : Bicolouring cs) (u : W), pf κ ∅ u = ∅ := fun κ u => by simp [pf]
  have one0 : ∀ κ : Bicolouring cs, ∀ u : W, u ∈ P1C53B.WF cs κ ∅ := by intro κ u; simp [P1C53B.WF]
  have sb : ({(-simpleRoot b, 1)} : Finset ((B →₀ ℝ) × ℕ)) ⊆ C := by simp [C]
  have hgb : ({(-simpleRoot b, 1)} : Finset ((B →₀ ℝ) × ℕ)) ∈ gammaP χ 1 := P1FCP.gammaP_sub χ 1 ((l3 _).2 ⟨0, rfl⟩).1 sb
  refine ⟨⟨(l3 _).2 ⟨2, rfl⟩, (l5 ρ hρ).2 2, ?_, (l9 ρ' hρ').2.1⟩, ⟨(l3 _).2 ⟨0, rfl⟩, (l5 ρ hρ).2 0, iC, ?_, ?_, (m3 _).2 ⟨0, rfl⟩, (m5 ρ' hρ').2 0⟩,
    ⟨((l5 ρ hρ).1 0 2).2 (by decide), ?_⟩, ?_⟩
  · have h12 : (simpleRoot a : B →₀ ℝ) ≠ simpleRoot a + simpleRoot b := by
      intro h; have := congrArg (fun v : B →₀ ℝ => v b) h; simp [simpleRoot, hab] at this
    have : P.erase (simpleRoot a + simpleRoot b, 1) = {(simpleRoot a, 1)} := by
      ext x; simp only [P, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact h'
        · exact absurd h' h
      · rintro rfl; exact ⟨fun h => h12 (congrArg Prod.fst h), Or.inl rfl⟩
    rw [this]; exact (l3 _).2 ⟨0, rfl⟩
  · rw [eC']; exact (m3 _).2 ⟨1, rfl⟩
  · rw [eC']; exact (m5 ρ' hρ').2 1
  · rw [iC, iP, eC', eE']; exact ((m5 ρ' hρ').1 0 1).2 (by decide)
  · intro ε hε
    have hin : ∀ u : W, pf χ {(-simpleRoot b, 1)} u ∈ P1BLK.parkBlock cs χ ∅ C 1 := by
      intro u
      exact (mem_pb _ _ _ _ _ _).2 ⟨_, Finset.empty_subset _, sb, u, one0 _ _, by simp⟩
    have himg : ∀ u : W, (pf χ {(-simpleRoot b, 1)} u).image (isoV χ 1 ε) = pf (P1T51B.swapC χ) {(-simpleRoot b, 1)} (u * P1R25.xiFace cs χ {(-simpleRoot b, 1)}) := by
      intro u; rw [hε _ hgb, Finset.image_singleton, H0]
    have he0 : ∅ ∈ P1BLK.parkBlock cs χ ∅ C 1 :=
      (mem_pb _ _ _ _ _ _).2 ⟨∅, subset_rfl, Finset.empty_subset _, 1, one0 _ _, (pfe _ _).symm⟩
    refine ⟨⟨he0, ?_⟩, fun u => ⟨hin u, ?_⟩, ?_⟩
    · rw [Finset.image_empty]
      exact (mem_pb _ _ _ _ _ _).2 ⟨∅, subset_rfl, Finset.empty_subset _, 1, one0 _ _, (pfe _ _).symm⟩
    · rw [himg]
      exact (mem_pb _ _ _ _ _ _).2 ⟨_, subset_rfl, by simp [C'], 1, by simp [P1C53B.WF], by simp⟩
    · rintro ⟨F, u, hF, hsub⟩
      have hD : Dset (P1T51B.swapC χ) 1 ρ' F = ∅ := by
        have := hsub (Finset.mem_image_of_mem _ he0)
        rw [Finset.image_empty] at this
        obtain ⟨f, this, -, v, -, hp⟩ := (mem_pb _ _ _ _ _ _).1 this
        have hf0 : f = ∅ := by simpa [pf] using hp.symm
        rw [hf0] at this
        exact Finset.subset_empty.1 this
      have hFE := uniq0 F hF hD
      have := hsub (Finset.mem_image_of_mem _ (hin 1))
      rw [himg] at this
      obtain ⟨f, -, hfF, v, -, hp⟩ := (mem_pb _ _ _ _ _ _).1 this
      have hmem : (⟨-simpleRoot b, 1, CoxeterSystem.geometricRepresentation cs (1 * P1R25.xiFace cs χ {(-simpleRoot b, 1)}) (lamL (P1T51B.swapC χ) (-simpleRoot b, 1))⟩ : FussVtx B) ∈
          pf (P1T51B.swapC χ) f (u * v) := by
        rw [← hp]; exact (mem_pf _ _ _ _).2 ⟨_, Finset.mem_singleton_self _, rfl⟩
      obtain ⟨x, hx, hx'⟩ := (mem_pf _ _ _ _).1 hmem
      have hx1 : x.1 = -simpleRoot b := congrArg FussVtx.root hx'
      have := hfF hx
      rw [hFE] at this
      simp only [E', Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · rw [h] at hx1; exact hba hx1.symm
      · rw [h] at hx1; exact hbb hx1.symm

end A2
end

section
open Finset F1 F16 FUSS P1OF
open private wall_eq_paper from Library.Steps.P7t21
open private HXP7L24DAux.lexLt_exchange_iff from Library.Steps.P7l24d

namespace S2
section
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M

theorem lp (b : B →₀ ℝ) (k : B) :
    (χ.colour k = true → β (simpleRoot k) (TWU.lamV χ b) = 1 / 2 * b k) ∧
    (χ.colour k = false → β (simpleRoot k) (TWU.lamV χ b) = -(1 / 2 * b k)) := by
  have h : 2 * β (simpleRoot k) (TWU.lamV χ b) = b k * TWU.epsCol χ k := HXP1L42Aux.lam_pair (cs := cs) χ b k
  constructor <;> intro hk <;> simp [TWU.epsCol, hk] at h <;> linarith

theorem sq (e : Bool) (x : B →₀ ℝ) : σ (χ.prod e) (σ (χ.prod e) x) = x := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, HXP1L41Aux.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

theorem lamc (b : B →₀ ℝ) : TWU.lamV χ (σ (χ.prod true) b) = -σ (χ.prod false) (TWU.lamV χ b) := by
  have hD : ∀ v : B →₀ ℝ, σ (χ.prod false) (TWU.lamV χ v) - σ (χ.prod true) (TWU.lamV χ v) = v := fun v => HXP1L61Aux.colour_difference cs χ v
  have h1 := hD (σ (χ.prod true) b)
  have h2 := congrArg (σ (χ.prod true)) (hD b)
  rw [map_sub, sq] at h2
  have h3 : σ (χ.prod false) (TWU.lamV χ (σ (χ.prod true) b) + σ (χ.prod false) (TWU.lamV χ b)) =
      σ (χ.prod true) (TWU.lamV χ (σ (χ.prod true) b) + σ (χ.prod false) (TWU.lamV χ b)) := by
    rw [map_add, map_add, sq]
    have e1 := sub_eq_iff_eq_add.1 h1
    have e2 := sub_eq_iff_eq_add.1 h2
    rw [e1, e2]; abel
  have h4 := F16.Glue.lemma0_fix cs χ (TWU.lamV χ (σ (χ.prod true) b) + σ (χ.prod false) (TWU.lamV χ b)) (by
    rw [F16.Glue.geometricRepresentation_mul_apply, h3, sq])
  exact eq_neg_of_add_eq_zero_left h4

theorem lams (b : B →₀ ℝ) : TWU.lamV (P1T51B.swapC χ) b = -TWU.lamV χ b := by
  unfold TWU.lamV
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← neg_smul]
  congr 1
  cases h : χ.colour i <;> simp [TWU.epsCol, P1T51B.swapC, h]

theorem bs (e : Bool) (x y : B →₀ ℝ) : β (σ (χ.prod e) x) y = β x (σ (χ.prod e) y) := by
  have := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod e) x (σ (χ.prod e) y)
  rwa [sq] at this

theorem bneg (i : B) : σ (χ.prod (χ.colour i)) (simpleRoot i) = -simpleRoot i :=
  HXP1L41Aux.prod_simpleRoot_self cs χ rfl

theorem bw (v : B →₀ ℝ) (j : B) : β v (TWU.lamV χ (simpleRoot j)) = 1 / 2 * v j * TWU.epsCol χ j := by
  classical
  have hv : v = ∑ i, v i • simpleRoot i := (HXP1L41Aux.simple_expansion v).symm
  have h : ∀ i, β (simpleRoot i) (TWU.lamV χ (simpleRoot j)) = if i = j then 1 / 2 * TWU.epsCol χ j else 0 := by
    intro i
    have h : 2 * β (simpleRoot i) (TWU.lamV χ (simpleRoot j)) = (simpleRoot j : B →₀ ℝ) i * TWU.epsCol χ i := HXP1L42Aux.lam_pair (cs := cs) χ _ i
    split_ifs with hij
    · subst hij; rw [show (simpleRoot i : B →₀ ℝ) i = 1 by simp [simpleRoot]] at h; linarith
    · simp [simpleRoot, Finsupp.single_apply, Ne.symm hij] at h; exact h
  conv_lhs => rw [hv]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, LinearMap.smul_apply, h, ite_eq_left rfl]; simp only [smul_eq_mul]; ring
  · intro i _ hi; rw [map_smul, LinearMap.smul_apply, h, ite_eq_right hi, smul_zero]
  · simp

theorem wf (x y : B →₀ ℝ) : CAP11CX.Eform cs (χ.prod false * χ.prod true) x y = β x (σ (χ.prod false) (TWU.lamV χ y)) :=
  wall_eq_paper cs χ x y

theorem part1 :
    let γ := χ.prod false * χ.prod true
    let E := CAP11CX.Eform cs γ
    (∀ (b : B →₀ ℝ) (i : B), χ.colour i = false → E (simpleRoot i) b = 1 / 2 * b i) ∧
    (∀ (b : B →₀ ℝ) (j : B), χ.colour j = true → E (simpleRoot j) b = -(1 / 2 * (σ (χ.prod true) b) j) ∧ E b (simpleRoot j) = 1 / 2 * b j) ∧
    ∀ x y : B →₀ ℝ, CAP11CX.Eform cs (χ.prod true * χ.prod false) (σ (χ.prod true) x) (σ (χ.prod true) y) = E x y := by
  intro γ E
  refine ⟨?_, ?_, ?_⟩
  · intro b i hi
    have h := bneg cs χ i
    rw [hi] at h
    rw [show E (simpleRoot i) b = _ from wf cs χ _ _, ← bs, h, map_neg, LinearMap.neg_apply, (lp cs χ b i).2 hi, neg_neg]
  · intro b j hj
    constructor
    · rw [show E (simpleRoot j) b = _ from wf cs χ _ _, ← neg_neg (σ (χ.prod false) (TWU.lamV χ b)), ← lamc, map_neg, (lp cs χ _ j).1 hj]
    · rw [show E b (simpleRoot j) = _ from wf cs χ _ _, ← bs, bw, HXP1L41Aux.prod_apply_of_colour_ne cs χ false b (by simp [hj])]
      simp [TWU.epsCol, hj]
  · intro x y
    have hs : ∀ e, (P1T51B.swapC χ).prod e = χ.prod (!e) := fun e => HXP1T51BAux.Half.swap_prod χ e
    have h := wf cs (P1T51B.swapC χ) (σ (χ.prod true) x) (σ (χ.prod true) y)
    rw [hs, hs] at h
    simp only [Bool.not_false, Bool.not_true] at h
    rw [h, bs, sq, lams, lamc, neg_neg]
    exact (wf cs χ x y).symm
end

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem pos0 (hir : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) (ha : a ∈ labelsM cs m) (h : pos χ m a = 0) :
    ∃ i, χ.colour i = false ∧ a = (-simpleRoot i, 1) := by
  obtain ⟨x, k⟩ := a
  obtain ⟨-, -, hx | ⟨⟨i, rfl⟩, rfl⟩⟩ := (HXP1L41Aux.label_iff m x k).1 ha
  · obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists χ hir true hx
    rw [HXP1L41Aux.pos_pos χ m hx.2, HXP1L41Aux.slice_value χ hir hn hl] at h
    omega
  · rw [HXP1L41Aux.pos_neg] at h
    cases hi : χ.colour i with
    | true => simp [hi] at h
    | false => exact ⟨i, hi, rfl⟩

theorem same (hir : IsIrreducible M) (m : ℕ) (hm : 1 ≤ m) (p : ℕ) : ∀ χ : Bicolouring cs, ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, a ≠ b →
    pos χ m a = p → pos χ m b = p → CompatP χ m a b := by
  induction p with
  | zero =>
    intro χ a ha b hb hab h1 h2
    obtain ⟨i, -, rfl⟩ := pos0 cs hir χ m a ha h1
    obtain ⟨j, -, rfl⟩ := pos0 cs hir χ m b hb h2
    have hij : i ≠ j := by rintro rfl; exact hab rfl
    exact ⟨0, i, rfl, by simp [simpleRoot, Finsupp.single_apply, Ne.symm hij]⟩
  | succ p ih =>
    intro χ a ha b hb hab h1 h2
    obtain ⟨bij, comp, dn, -, -⟩ := P1SEC2.unitProof_P1SEC2.1 B W M cs hir χ m hm
    refine (comp a ha b hb hab).1 (ih (P1T51B.swapC χ) _ (bij.1 ha) _ (bij.1 hb) (fun h => hab (bij.2.1 ha hb h)) ?_ ?_)
    · rw [dn a ha (by omega), h1]; rfl
    · rw [dn b hb (by omega), h2]; rfl

theorem gmem (χ : Bicolouring cs) (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) :
    f ∈ gammaP χ m ↔ f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatP χ m a b := by
  simp only [gammaP, Finset.mem_filter, Finset.mem_powerset]

theorem fresh (χ : Bicolouring cs) (m : ℕ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {a a' : (B →₀ ℝ) × ℕ} (ha : a ∈ C)
    (h : IsCl χ m (insert a' (C.erase a))) : a' ∉ C.erase a := by
  intro h'
  have h1 := h.2.trans hC.2.symm
  rw [Finset.insert_eq_of_mem h'] at h1
  have := Finset.card_erase_lt_of_mem ha
  omega

theorem compl (hir : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (C) (hC : IsCl χ m C) (a) (ha : a ∈ C) (a' a'' : (B →₀ ℝ) × ℕ)
    (h1 : IsCl χ m (insert a' (C.erase a))) (h2 : IsCl χ m (insert a'' (C.erase a))) (hne : a' ≠ a'') : pos χ m a' ≠ pos χ m a'' := by
  intro hp
  have f2 := fresh cs χ m hC ha h2
  obtain ⟨l1, c1⟩ := (gmem cs χ m _).1 h1.1
  obtain ⟨l2, c2⟩ := (gmem cs χ m _).1 h2.1
  have m1 := l1 (Finset.mem_insert_self _ _)
  have m2 := l2 (Finset.mem_insert_self _ _)
  have hG : insert a'' (insert a' (C.erase a)) ∈ gammaP χ m := by
    refine (gmem cs χ m _).2 ⟨Finset.insert_subset m2 l1, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with ex | hx
    · rcases Finset.mem_insert.1 hy with ey | hy
      · exact absurd (ex.trans ey.symm) hxy
      · rcases Finset.mem_insert.1 hy with ey | hy
        · rw [ex, ey]; exact same cs hir m hm _ χ _ m2 _ m1 hne.symm hp.symm rfl
        · exact c2 _ (ex ▸ Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hy) hxy
    · rcases Finset.mem_insert.1 hy with ey | hy
      · rcases Finset.mem_insert.1 hx with ex | hx
        · rw [ex, ey]; exact same cs hir m hm _ χ _ m1 _ m2 hne hp rfl
        · exact c2 _ (Finset.mem_insert_of_mem hx) _ (ey ▸ Finset.mem_insert_self _ _) hxy
      · exact c1 _ hx _ hy hxy
  obtain ⟨D, hD, hsub⟩ := (P1SEC2.unitProof_P1SEC2.2.1 B W M cs hir χ m hm).2.2.2.1 _ hG
  have k1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hne.symm, f2⟩), h1.2, hD.2] at k1
  omega

theorem exch (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ) {S : Finset ((B →₀ ℝ) × ℕ)}
    {x y : (B →₀ ℝ) × ℕ} (hX : IsCl χ m (insert x S)) (hY : IsCl χ m (insert y S)) (hx : x ∉ S) (hy : y ∉ S) :
    lexLt ρ (insert x S) (insert y S) ↔ ρ x < ρ y := by
  have hd : (inferInstance : DecidableEq ((B →₀ ℝ) × ℕ)) = Classical.decEq _ := Subsingleton.elim _ _
  have h1 : ∀ z, @insert _ _ (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) z S = insert z S := by
    intro z; ext w; simp only [Finset.mem_insert]
  have key := @HXP7L24DAux.lexLt_exchange_iff
  have k := @key B W _ _ _ M cs χ m ρ hρ S x y (by convert hX) (by convert hY) hx hy
  convert k

theorem dle (hir : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ₁ ρ₂ : (B →₀ ℝ) × ℕ → ℕ) (h1 : IsLabOrd cs χ m ρ₁)
    (h2 : IsLabOrd cs χ m ρ₂) (C) (hC : IsCl χ m C) : Dset χ m ρ₁ C ⊆ Dset χ m ρ₂ C := by
  intro a ha
  simp only [Dset, Finset.mem_filter] at ha ⊢
  obtain ⟨haC, C', hC', hsub, hlt⟩ := ha
  have hsub' : C.erase a ⊆ C' := fun x hx => hsub (by simp only [Finset.mem_erase] at hx ⊢; exact hx)
  refine ⟨haC, C', hC', hsub, ?_⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsub', (Finset.card_erase_add_one haC).trans (hC.2.trans hC'.2.symm)⟩
  have hCe : insert a (C.erase a) = C := Finset.insert_erase haC
  subst hb
  have hba : b ≠ a := by
    rintro rfl; rw [hCe] at hlt; exact HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hlt hlt
  have f1 := fresh cs χ m hC haC hC'
  have f2 : a ∉ C.erase a := Finset.notMem_erase a C
  have hCl : IsCl χ m (insert a (C.erase a)) := by rw [hCe]; exact hC
  have e1 := exch cs χ m ρ₁ h1 hC' hCl f1 f2
  have e2 := exch cs χ m ρ₂ h2 hC' hCl f1 f2
  rw [hCe] at e1 e2
  have l1 := ((gmem cs χ m _).1 hC'.1).1 (Finset.mem_insert_self _ _)
  have l2 := ((gmem cs χ m _).1 hC.1).1 haC
  have hr := e1.1 hlt
  rcases lt_trichotomy (pos χ m b) (pos χ m a) with h | h | h
  · exact e2.2 (h2.2 b l1 a l2 h)
  · exact absurd h (compl cs hir χ m hm C hC a haC b a hC' hCl hba)
  · have := h1.2 a l2 b l1 h; omega

theorem halftxt : HALFTXT := by
  refine ⟨?_, ?_⟩
  · intro B W _ _ M _ _ cs χ
    exact ⟨lp cs χ, lamc cs χ, lams cs χ, (part1 cs χ).1, (part1 cs χ).2.1, (part1 cs χ).2.2⟩
  · intro B W _ _ M _ _ cs hir χ m hm
    have sw : P1T51B.swapC (P1T51B.swapC χ) = χ := HXP1T51BAux.Half.swap_swap χ
    have so : (P1T51B.swapC χ).order = χ.order := HXP1L41Aux.swap_order χ
    have dd : ∀ κ : Bicolouring cs, ∀ ρ₁ ρ₂ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs κ m ρ₁ → IsLabOrd cs κ m ρ₂ → ∀ C, IsCl κ m C →
        Dset κ m ρ₁ C = Dset κ m ρ₂ C := fun κ ρ₁ ρ₂ h1 h2 C hC =>
      Finset.Subset.antisymm (dle cs hir κ m hm ρ₁ ρ₂ h1 h2 C hC) (dle cs hir κ m hm ρ₂ ρ₁ h2 h1 C hC)
    refine ⟨?_, fun a ha b hb hab h => same cs hir m hm _ χ a ha b hb hab h rfl, compl cs hir χ m hm, dd χ, ?_⟩
    · intro a ha
      have t1 := HXP1T51BAux.Half.halfStep_twice χ m hm ha
      have t2 := HXP1T51BAux.Half.halfStep_twice (P1T51B.swapC χ) m hm ha
      rw [sw] at t2
      refine ⟨t1, t2, ?_⟩
      rw [← t1]
      obtain ⟨bij, -, dn, up, -⟩ := P1SEC2.unitProof_P1SEC2.1 B W M cs hir χ m hm
      obtain ⟨-, -, dn', up', -⟩ := P1SEC2.unitProof_P1SEC2.1 B W M cs hir (P1T51B.swapC χ) m hm
      rw [sw, so] at up'
      rw [sw] at dn'
      have hb := bij.1 ha
      by_cases h0 : pos χ m a = 0
      · have h1 := up a ha h0
        have h2 := dn' _ hb (by rw [h1]; omega)
        rw [h2, h1, h0, Nat.add_sub_cancel]; exact (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
      · have h1 := dn a ha (by omega)
        by_cases h1' : pos χ m a = 1
        · have h2 := up' _ hb (by rw [h1, h1'])
          rw [h2, h1', show m * χ.order + 1 + 2 = (m * χ.order + 2) + 1 by ring]
          exact Nat.add_modEq_left
        · have h2 := dn' _ hb (by rw [h1]; omega)
          rw [h2, h1, show pos χ m a - 1 - 1 + 2 = pos χ m a by omega]
    · intro ρ₁ ρ₂ h1 h2 C hC
      unfold P1BLK.Dpos
      have hHC : IsCl (P1T51B.swapC χ) m (C.image (P1T51B.H χ m)) :=
        (HXP1T51BAux.halfStep_cluster_iff χ hm ((gmem cs χ m _).1 hC.1).1).2 hC
      ext a
      simp only [Finset.mem_filter]
      rw [show Dset (P1T51B.swapC χ) m ρ₁ _ = _ from dd _ ρ₁ ρ₂ h1 h2 _ (by convert hHC)]
end
end S2
end

/-! ### MI -/
section
open Finset F1 F16 FUSS P1OF

namespace MI
theorem lexcomp : LEXCOMP := by
  classical
  intro B W _ _ M _ _ cs hir χ m hm C hC a ha
  constructor
  · have hsub : C.erase a ∈ gammaP χ m := by
      rw [REM7.S2.gmem]
      obtain ⟨h1, h2⟩ := (REM7.S2.gmem cs χ m C).1 hC.1
      exact ⟨(Finset.erase_subset _ _).trans h1, fun x hx y hy => h2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
    have h := (P1SEC2.unitProof_P1SEC2.2.1 B W M cs hir χ m hm).2.2.2.2 (C.erase a) hsub (by rw [Finset.card_erase_add_one ha]; exact hC.2)
    rw [← h]
    refine Set.ncard_congr (fun a' _ => insert a' (C.erase a)) ?_ ?_ ?_
    · intro a' h'; exact ⟨h', Finset.subset_insert _ _⟩
    · intro x y hx hy he
      have := REM7.S2.fresh cs χ m hC ha hx
      have hm' : x ∈ insert y (C.erase a) := by rw [← he]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hm' with h | h
      · exact h
      · exact absurd h this
    · rintro D ⟨hD, hs⟩
      have hs' : C.erase a ⊆ D := fun x hx => hs (by simp only [Finset.mem_erase] at hx ⊢; exact hx)
      obtain ⟨b, -, hb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hs', (Finset.card_erase_add_one ha).trans (hC.2.trans hD.2.symm)⟩
      exact ⟨b, by change IsCl χ m _; rw [hb]; exact hD, hb⟩
  · intro ρ hρ a' h'
    have hCe : insert a (C.erase a) = C := Finset.insert_erase ha
    have := REM7.S2.exch cs χ m ρ hρ h' (by rw [hCe]; exact hC) (REM7.S2.fresh cs χ m hC ha h') (Finset.notMem_erase a C)
    rwa [hCe] at this

theorem ewsplit : EWSPLIT := by
  intro B W _ M _ _ cs w
  refine ⟨_, ?_, rfl, ?_⟩
  · intro x y
    rw [Submodule.mem_prod, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply, Module.End.one_apply,
      Prod.mk.injEq, sub_eq_zero, map_neg, neg_eq_iff_add_eq_zero]
  · have f1 : Module.Free ℝ ↥(LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1)) :=
      @Module.Free.of_divisionRing ℝ _ _ (Submodule.addCommGroup _) _
    have f2 : Module.Free ℝ ↥(LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1)) :=
      @Module.Free.of_divisionRing ℝ _ _ (Submodule.addCommGroup _) _
    rw [← Module.finrank_prod]
    exact LinearEquiv.finrank_eq
      { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
        invFun := fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
end MI
end

/-! ### KR -/
section
open Finset F1 F16 FUSS P1OF PaperVII.CoxeterBlocks

namespace KR
open private compatible_iff full_wall_data from Library.Steps.P7t25x
variable {I W : Type} [Fintype I] [DecidableEq I] {M : CoxeterMatrix I} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the leftover of a sub-word -/
theorem word {G A : Type*} [Group G] (t : A → G) (p : A → Bool) (L : List A) (v : A → G)
    (hv : ∀ (L₁ : List A) (a : A) (L₂ : List A), L = L₁ ++ a :: L₂ → v a = (L₁.map t).prod * t a * (L₁.map t).prod⁻¹) :
    (L.map t).prod * ((L.filter p).map t).prod⁻¹ = (((L.filter fun a => !p a).reverse).map v).prod := by
  induction L generalizing v with
  | nil => simp
  | cons x L ih =>
    have h := ih (fun a => (t x)⁻¹ * v a * t x) (by
      intro L₁ a L₂ e
      have := hv (x :: L₁) a L₂ (by rw [e]; rfl)
      simp only [this, List.map_cons, List.prod_cons]; group)
    have hc : ∀ l : List A, (l.map fun a => (t x)⁻¹ * v a * t x).prod = (t x)⁻¹ * (l.map v).prod * t x := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]; group
    rw [hc] at h
    have hx : v x = t x := by simpa using hv [] x L rfl
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])]
      simp only [List.map_cons, List.prod_cons, mul_inv_rev]
      calc _ = t x * ((L.map t).prod * ((L.filter p).map t).prod⁻¹) * (t x)⁻¹ := by group
        _ = _ := by rw [h]; group
    · rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos (by simp [hp])]
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one]
      calc _ = t x * ((L.map t).prod * ((L.filter p).map t).prod⁻¹) := by group
        _ = _ := by rw [h, hx]; group

theorem spec {r : I →₀ ℝ} (hr : r ∈ roots cs) : IsRootReflection cs r (rootRefl cs r) := by
  obtain ⟨w, i, h⟩ := hr
  exact Classical.epsilon_spec (p := IsRootReflection cs r) ⟨_, w, i, h, rfl⟩

theorem uniq {r : I →₀ ℝ} {t u : W} (ht : IsRootReflection cs r t) (hu : IsRootReflection cs r u) : t = u := by
  obtain ⟨a, i, ha, rfl⟩ := ht
  obtain ⟨b, j, hb, rfl⟩ := hu
  exact F16.Glue.conj_eq_of_root_eq cs (ha.trans hb.symm)

theorem conj {r : I →₀ ℝ} {t : W} (h : IsRootReflection cs r t) (w : W) :
    IsRootReflection cs (CoxeterSystem.geometricRepresentation cs w r) (w * t * w⁻¹) := by
  obtain ⟨a, i, ha, rfl⟩ := h
  exact ⟨w * a, i, by rw [F16.Glue.geometricRepresentation_mul_apply, ha], by group⟩

theorem neg {r : I →₀ ℝ} {t : W} (h : IsRootReflection cs r t) : IsRootReflection cs (-r) t := by
  obtain ⟨w, i, hw, rfl⟩ := h
  exact ⟨w * cs.simple i, i, by rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot, hw], by group⟩

theorem roots_map {r : I →₀ ℝ} (hr : r ∈ roots cs) (w : W) : CoxeterSystem.geometricRepresentation cs w r ∈ roots cs := by
  obtain ⟨a, i, h⟩ := hr
  exact ⟨w * a, i, by rw [F16.Glue.geometricRepresentation_mul_apply, h]⟩

/-- a fixed vector of a root reflection is orthogonal to the root -/
theorem orth {r x : I →₀ ℝ} {t : W} (h : IsRootReflection cs r t) (hx : CoxeterSystem.geometricRepresentation cs t x = x) :
    F16.CoxeterMatrix.geometricForm M r x = 0 := by
  obtain ⟨w, i, hw, rfl⟩ := h
  have h1 : CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) r = -r := by
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ← hw,
      F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg]
  have h2 := F16.Glue.geometricForm_geometricRepresentation cs (w * cs.simple i * w⁻¹) r x
  rw [h1, hx, map_neg, LinearMap.neg_apply] at h2
  linarith

theorem ordered_sorted {χ : Bicolouring cs} {m : ℕ} {rank : Label I → ℕ} (hr : IsLabOrd cs χ m rank) {f : Finset (Label I)}
    (hf : f ⊆ labelsM cs m) : (orderedLabels rank f).Pairwise (fun a b => rank a < rank b) ∧
      (orderedLabels rank f).Nodup ∧ ∀ a, a ∈ orderedLabels rank f ↔ a ∈ f := by
  let l := orderedLabels rank f
  have hp : l.Perm f.toList := List.mergeSort_perm _ _
  have hmem (a : Label I) : a ∈ l ↔ a ∈ f := hp.mem_iff.trans Finset.mem_toList
  have hn : l.Nodup := hp.nodup_iff.mpr f.nodup_toList
  have hle : l.Pairwise (fun a b => rank a ≤ rank b) := by
    simpa [l, orderedLabels] using List.pairwise_mergeSort (le := fun a b => decide (rank a ≤ rank b))
      (by simpa using fun a b c => @le_trans ℕ _ (rank a) (rank b) (rank c))
      (by simpa using fun a b => le_total (rank a) (rank b)) f.toList
  refine ⟨?_, hn, hmem⟩
  apply (hle.and hn).imp_of_mem
  intro a b ha hb hab
  exact hab.1.lt_of_ne fun he => hab.2 (hr.1 (hf ((hmem a).1 ha)) (hf ((hmem b).1 hb)) he)

theorem ordered_filter {χ : Bicolouring cs} {m : ℕ} {rank : Label I → ℕ} (hr : IsLabOrd cs χ m rank) {C f : Finset (Label I)}
    (hC : C ⊆ labelsM cs m) (hf : f ⊆ C) :
    (orderedLabels rank C).filter (fun a => decide (a ∈ f)) = orderedLabels rank f := by
  obtain ⟨h1, h2, h3⟩ := ordered_sorted hr hC
  obtain ⟨g1, g2, g3⟩ := ordered_sorted hr (hf.trans hC)
  apply List.Perm.eq_of_pairwise (le := fun a b => rank a < rank b) _ (h1.filter _) g1
  · rw [List.perm_ext_iff_of_nodup (h2.filter _) g2]
    intro a
    rw [List.mem_filter, h3, g3]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hf h, h⟩⟩
  · intro a b _ _ hab hba
    exact absurd hab hba.asymm

theorem main (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (rank : Label I → ℕ) (hr : IsLabOrd cs χ m rank)
    (C : Finset (Label I)) (hC : IsCl χ m C) (f : Finset (Label I)) (hf : f ⊆ C) :
      let n := wallNormal χ m .full C
      (∀ a ∈ C, n a = CoxeterSystem.geometricRepresentation cs (χ.prod false) (wallR cs (lamL χ) C a) ∧ n a ∈ roots cs ∧
        (∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M (n a) (point χ b) = 0)) ∧
      (∀ (L₁ : List (Label I)) (a : Label I) (L₂ : List (Label I)), orderedLabels rank C = L₁ ++ a :: L₂ →
        CoxeterSystem.geometricRepresentation cs ((L₁.map fun b => rootRefl cs b.1).prod) a.1 = n a ∨
        CoxeterSystem.geometricRepresentation cs ((L₁.map fun b => rootRefl cs b.1).prod) a.1 = - n a) ∧
      leftOver χ rank f = ((((orderedLabels rank C).filter fun a => decide (a ∉ f)).reverse).map fun a => rootRefl cs (n a)).prod ∧
      (∀ w : W, w ∈ pointStab χ f ↔ χ.prod false * w * χ.prod false ∈ P1C53B.WF cs χ f) ∧
      (Dset χ m rank C ⊆ f →
        D2.IsSimpleSys (residualRoots χ f) ((C \ f).image n) ∧ ((C \ f).image n).card = (C \ f).card ∧
        pointStab χ f = standardParabolic (cs := cs) n (C \ f)) := by
  intro n
  let k := χ.prod false
  have hlab := P1F3R.cl_sub_labels χ m hC
  have hpt (a : Label I) (ha : a ∈ C) : point χ a = CoxeterSystem.geometricRepresentation cs k (lamL χ a) :=
    (P7DICT.unitProof_P7DICT.1 I W M cs hirr χ m hm).2.2 a (hlab ha)
  have hroot (a : Label I) (ha : a ∈ C) : a.1 ∈ roots cs := HXP1L24EAux.label_root cs (hlab ha)
  obtain ⟨h1, h2, h3⟩ := ordered_sorted hr hlab
  have hprod : ((orderedLabels rank C).map fun b => rootRefl cs b.1).prod = P7DICT.gamC χ :=
    (P1L61.unitProof_P1L61 I W M cs hirr χ m hm rank hr C hC.1).2 hC
  have A : ∀ a ∈ C, n a = CoxeterSystem.geometricRepresentation cs k (wallR cs (lamL χ) C a) ∧ n a ∈ roots cs ∧
        (∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M (n a) (point χ b) = 0) := by
    intro a ha
    have h := P1MIN2.l44_proved I W M cs hirr χ m hm C hC a ha
    refine ⟨rfl, F16.Glue.geometricRepresentation_mem_roots cs k h.1.1, fun b hb hne => ?_⟩
    rw [hpt b hb]
    exact (F16.Glue.geometricForm_geometricRepresentation cs k _ _).trans (h.2.1 b hb hne)
  have Bd : ∀ (L₁ : List (Label I)) (a : Label I) (L₂ : List (Label I)), orderedLabels rank C = L₁ ++ a :: L₂ →
        CoxeterSystem.geometricRepresentation cs ((L₁.map fun b => rootRefl cs b.1).prod) a.1 = n a ∨
        CoxeterSystem.geometricRepresentation cs ((L₁.map fun b => rootRefl cs b.1).prod) a.1 = - n a := by
    intro L₁ a L₂ e
    have ha : a ∈ C := (h3 a).1 (by rw [e]; simp)
    set p := (L₁.map fun b => rootRefl cs b.1).prod
    set β' := CoxeterSystem.geometricRepresentation cs p a.1
    have hβ : IsRootReflection cs β' (p * rootRefl cs a.1 * p⁻¹) := conj (spec (hroot a ha)) p
    have hβr : β' ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs p (hroot a ha)
    have hlo : P1L61.gam χ * (P1L61.uf cs rank (C.erase a))⁻¹ = p * rootRefl cs a.1 * p⁻¹ := by
      have hfil : orderedLabels rank (C.erase a) = L₁ ++ L₂ := by
        rw [← ordered_filter hr hlab (Finset.erase_subset a C), e, List.filter_append, List.filter_cons_of_neg (by simp)]
        have hnd := h2
        rw [e] at hnd
        have hall : ∀ x ∈ L₁ ++ L₂, x ∈ C.erase a := by
          intro x hx
          have hxC : x ∈ C := (h3 x).1 (by rw [e]; simp at hx ⊢; tauto)
          refine Finset.mem_erase.2 ⟨?_, hxC⟩
          rintro rfl
          have := (List.nodup_middle.1 hnd)
          exact (List.nodup_cons.1 this).1 hx
        rw [← List.filter_append, List.filter_eq_self]
        intro x hx
        simpa using hall x hx
      change P7DICT.gamC χ * (((orderedLabels rank (C.erase a)).map fun b => rootRefl cs b.1).prod)⁻¹ = _
      rw [← hprod, hfil, e]
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_inv_rev]
      group
      rfl
    have horth : ∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M β' (point χ b) = 0 := by
      intro b hb hne
      apply orth hβ
      have := (P1L61.unitProof_P1L61 I W M cs hirr χ m hm rank hr (C.erase a) (P1FCP.gammaP_sub χ m hC.1 (Finset.erase_subset _ _))).1 b
        (Finset.mem_erase.2 ⟨hne, hb⟩)
      rw [hlo] at this
      rw [hpt b hb]; exact this
    let s := CoxeterSystem.geometricRepresentation cs k⁻¹ β'
    have hs : s ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs k⁻¹ hβr
    have hks : CoxeterSystem.geometricRepresentation cs k s = β' := F16.Glue.geometricRepresentation_apply_inv_apply cs k β'
    have hso : ∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M s (lamL χ b) = 0 := by
      intro b hb hne
      have := horth b hb hne
      rwa [hpt b hb, ← hks, F16.Glue.geometricForm_geometricRepresentation] at this
    have huniq := ((P1SEC2.unitProof_P1SEC2.2.2.1 I W M cs hirr χ m hm).2.1 C hC a ha).2
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hs with hpos | hneg
    · left
      rw [← hks, huniq s hpos hso]; rfl
    · right
      have := huniq (-s) hneg (fun b hb hne => by rw [map_neg, LinearMap.neg_apply, hso b hb hne, neg_zero])
      rw [← hks, ← neg_neg s, this, map_neg]; rfl
  refine ⟨A, Bd, ?_, ?_, ?_⟩
  · have hw := word (fun b : Label I => rootRefl cs b.1) (fun a => decide (a ∈ f)) (orderedLabels rank C) (fun a => rootRefl cs (n a)) (by
      intro L₁ a L₂ e
      have ha : a ∈ C := (h3 a).1 (by rw [e]; simp)
      have hq := conj (spec (hroot a ha)) ((L₁.map fun b => rootRefl cs b.1).prod)
      rcases Bd L₁ a L₂ e with h | h
      · rw [h] at hq
        exact uniq (spec (A a ha).2.1) hq
      · rw [h] at hq
        have := neg hq
        rw [neg_neg] at this
        exact uniq (spec (A a ha).2.1) this)
    rw [ordered_filter hr hlab hf, hprod] at hw
    change P7DICT.gamC χ * (((orderedLabels rank f).map fun b => rootRefl cs b.1).prod)⁻¹ = _
    rw [hw]
    congr 4
  · intro w
    have hstab := (P7DICT.unitProof_P7DICT.2.2.1 I W M cs hirr χ m hm f (P1FCP.gammaP_sub χ m hC.1 hf)).2
    have hkk : k * k = 1 := HXP1T51BAux.Half.prod_mul_self χ false
    have hki : k⁻¹ = k := inv_eq_of_mul_eq_one_left hkk
    change w ∈ P7DICT.ptStab cs (P7DICT.xSpan χ f) ↔ _
    rw [hstab]
    constructor
    · rintro ⟨g, hg, rfl⟩
      change k * (k * g * k⁻¹) * k ∈ _
      have : k * (k * g * k⁻¹) * k = g := by rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← mul_assoc, hkk, one_mul]
      rw [this]; exact hg
    · intro h
      refine ⟨k * w * k, h, ?_⟩
      change k * (k * w * k) * k⁻¹ = w
      rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, hkk, one_mul]
  · intro hD
    exact (full_wall_data hirr χ hm hr hC hD hf).2

end KR

theorem krcox : KRCOX := by
  intro I W _ _ M _ _ cs hirr χ m hm rank hr C hC f hf
  exact KR.main hirr χ m hm rank hr C hC f hf
end

/-! ### SM -/
section
open Finset

open private equivariantLifts from Library.Steps.X11h

theorem ext : EXT := by
  intro G _ _ U Y _ _ E _ ρ i q hi hq hex hiG hqG
  obtain ⟨v, hv, hvG⟩ := equivariantLifts ρ i q hi hq hiG hqG hex
  let d := MonoidAlgebra.basis (G ⧸ U) ℤ
  have hs (x : G ⧸ U) : d.constr ℤ v (d x) = v x := d.constr_basis ℤ v x
  refine ⟨d.constr ℤ v, fun p => ?_, fun g p => ?_⟩
  · have he : q.comp (d.constr ℤ v) = LinearMap.id := d.ext fun x => by
      change q (d.constr ℤ v (d x)) = d x
      rw [hs, hv, MonoidAlgebra.basis_apply]
    exact LinearMap.congr_fun he p
  · have he : (d.constr ℤ v).comp (Representation.ofMulAction ℤ G (G ⧸ U) g) = (ρ g).comp (d.constr ℤ v) := d.ext fun x => by
      change d.constr ℤ v (Representation.ofMulAction ℤ G (G ⧸ U) g (d x)) = ρ g (d.constr ℤ v (d x))
      rw [show Representation.ofMulAction ℤ G (G ⧸ U) g (d x) = d (g • x) by simp [d], hs, hs, hvG]
    exact LinearMap.congr_fun he p

theorem h1zero : H1ZERO := by
  constructor
  · intro U _ _ Y _ _ c hc
    let σ : Representation ℤ U (MonoidAlgebra ℤ Y × ℤ) :=
      { toFun := fun g => LinearMap.prod ((Representation.ofMulAction ℤ U Y g).comp (LinearMap.fst ℤ _ _) +
            (LinearMap.toSpanSingleton ℤ _ (c g)).comp (LinearMap.snd ℤ _ _)) (LinearMap.snd ℤ _ _)
        map_one' := by
          have h1 : c 1 = 0 := by simpa using hc 1 1
          apply LinearMap.ext; rintro ⟨x, k⟩; simp [h1]
        map_mul' := by
          intro g h
          apply LinearMap.ext; rintro ⟨x, k⟩
          simp [hc, map_mul]
          abel }
    have hσ (g : U) (x : MonoidAlgebra ℤ Y) (k : ℤ) : σ g (x, k) = (Representation.ofMulAction ℤ U Y g x + k • c g, k) := rfl
    let _ : MulAction U Unit := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    let d := MonoidAlgebra.basis Unit ℤ
    obtain ⟨v, hv, hvG⟩ := equivariantLifts (X := Unit) σ (LinearMap.inl ℤ _ _)
      ((LinearMap.toSpanSingleton ℤ _ (MonoidAlgebra.single () 1)).comp (LinearMap.snd ℤ _ _))
      LinearMap.inl_injective
      (by
        intro p
        refine ⟨(0, p.coeff ()), ?_⟩
        apply MonoidAlgebra.coeff_injective
        ext x
        simp)
      (by intro g x; change (_, _) = (_, _); simp)
      (by
        rintro g ⟨x, k⟩
        rw [hσ]
        apply MonoidAlgebra.coeff_injective
        ext x
        simp)
      (by
        rintro ⟨x, k⟩
        constructor
        · intro h
          have := congrArg (fun p : MonoidAlgebra ℤ Unit => p.coeff ()) h
          simp at this
          exact ⟨x, by simp [this]⟩
        · rintro ⟨p, hp⟩
          have := (Prod.ext_iff.1 hp).2
          simp at this
          simp [← this])
    have hk : (v ()).2 = 1 := by
      have := congrArg (fun p : MonoidAlgebra ℤ Unit => p.coeff ()) (hv ())
      simpa using this
    refine ⟨-(v ()).1, fun g => ?_⟩
    have h := (Prod.ext_iff.1 (hvG g ())).1
    rw [show v () = ((v ()).1, (v ()).2) from rfl, hσ, hk] at h
    have h' : Representation.ofMulAction ℤ U Y g (v ()).1 + c g = (v ()).1 := by simpa using h
    rw [map_neg, sub_neg_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, add_comm]
    exact h'
  · intro V _ _ f
    ext v
    have h : f v ^ orderOf v = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    have h2 := congrArg Multiplicative.toAdd h
    simp only [toAdd_pow, toAdd_one, smul_eq_mul, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h2
    exact Multiplicative.toAdd.injective (h2.resolve_left (orderOf_pos v).ne')

theorem notint : NOTINT := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], by decide, by decide, by decide, ⟨!![1, 1; 1, -1], ?_, ?_⟩, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]; norm_num [Matrix.det_fin_two]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨P, hP, h⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, Int.isUnit_iff] at hP
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    rw [h1, show P 1 1 = - P 1 0 by linarith] at hP
    rcases hP with hP | hP <;> · ring_nf at hP; omega
end

section
open Finset F1 F16

attribute [local instance] F16.CPFVtx.linearOrder

namespace A1

theorem four {V : Type} [LinearOrder V] (p q r s : V) (h : [p, q, r, s].Nodup) (K : Finset (Finset V))
    (hK : K = {∅, {p}, {q}, {r}, {s}}) :
    (∀ z : Chains K 0, z ∈ LinearMap.ker (bd K 0 (0 - 1)) ↔
      ∀ (h1 : {p} ∈ faces K 0) (h2 : {q} ∈ faces K 0) (h3 : {r} ∈ faces K 0) (h4 : {s} ∈ faces K 0),
        z ⟨_, h1⟩ + z ⟨_, h2⟩ + z ⟨_, h3⟩ + z ⟨_, h4⟩ = 0) ∧
    LinearMap.range (bd K (0 + 1) 0) = ⊥ ∧ faces K 0 = {{p}, {q}, {r}, {s}} := by
  have hf : faces K 0 = {{p}, {q}, {r}, {s}} := by
    ext t
    simp only [faces, hK, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | h | h | h | h, hc⟩
      · simp at hc
      all_goals simp [h]
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  refine ⟨?_, ?_, hf⟩
  · intro z
    have key : ∀ t, bd K 0 (0 - 1) z t = ∑ u, z u := by
      intro t
      have ht : t.1 = ∅ := by
        have := (Finset.mem_filter.1 t.2).2
        rw [← Finset.card_eq_zero]; omega
      change ∑ u, bdMatrix _ 0 (0 - 1) t u * z u = _
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu : (u : Finset V).card = 1 := by have := (Finset.mem_filter.1 u.2).2; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hu
      have h1 : bdMatrix K 0 (0 - 1) t u = 1 := by
        unfold bdMatrix
        rw [hv, ht]
        rw [Finset.sum_singleton, ite_eq_left (by simp)]
        have hz : ({v} : Finset V).filter (fun u => u < v) = ∅ := by ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]; rintro ⟨rfl, h⟩; exact lt_irrefl _ h
        unfold sign; rw [hz]; simp
      rw [h1, one_mul]
    have hsum : ∀ (h1 : {p} ∈ faces K 0) (h2 : {q} ∈ faces K 0)
        (h3 : {r} ∈ faces K 0) (h4 : {s} ∈ faces K 0),
        ∑ u, z u = z ⟨_, h1⟩ + z ⟨_, h2⟩ + z ⟨_, h3⟩ + z ⟨_, h4⟩ := by
      intro k1 k2 k3 k4
      let g : Finset V → ℤ := fun t => if h : t ∈ faces K 0 then z ⟨t, h⟩ else 0
      have hg : ∀ t (h : t ∈ faces K 0), g t = z ⟨t, h⟩ := fun t h => dite_eq_left h
      have e1 : ∑ u, z u = ∑ t ∈ faces K 0, g t := by
        exact (Finset.sum_congr rfl fun (u : faces K 0) _ => (hg u.1 u.2).symm).trans (Finset.sum_coe_sort (faces K 0) g)
      rw [e1, ← hg _ k1, ← hg _ k2, ← hg _ k3, ← hg _ k4, hf]
      clear_value g
      rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]), Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
      ring
    constructor
    · intro hz k1 k2 k3 k4
      have h0 : (∅ : Finset V) ∈ faces K (0 - 1) := by simp [faces, hK]
      have := congrFun (LinearMap.mem_ker.1 hz) ⟨∅, h0⟩
      rw [key, hsum k1 k2 k3 k4] at this
      exact this
    · intro hz
      refine LinearMap.mem_ker.2 (funext fun t => ?_)
      have m (x) (hx : x ∈ ({{p}, {q}, {r}, {s}} : Finset (Finset V))) : x ∈ faces K 0 := hf ▸ hx
      rw [key, hsum (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) (m _ (by simp)), hz]; rfl
  · have he : IsEmpty (faces K (0 + 1)) := by
      refine ⟨fun u => ?_⟩
      have h := Finset.mem_filter.1 u.2
      have h1 : u.1 ∈ ({∅, {p}, {q}, {r}, {s}} : Finset (Finset V)) := by
        have h1 := h.1; exact (congrArg (fun L => u.1 ∈ L) hK).mp h1
      have h2 := h.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | h | h | h <;> rw [h] at h2 <;> simp at h2
    rw [LinearMap.range_eq_bot]
    ext z t
    exact Finset.sum_of_isEmpty _

theorem a1basis : A1BASIS := by
  classical
  intro B W _ _ M _ _ cs χ i hi
  have hs : ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (cs.simple i) v = -v := by
    intro v
    have hv : v = v i • simpleRoot i := by ext j; rw [hi j]; simp [simpleRoot]
    rw [hv, map_smul, F16.Glue.geometricRepresentation_simple_simpleRoot, smul_neg]
  have hne : (simpleRoot i : B →₀ ℝ) ≠ 0 := by simp [simpleRoot]
  have hnn : (simpleRoot i : B →₀ ℝ) ≠ -simpleRoot i := by
    intro h; have := congrArg (fun v : B →₀ ℝ => v i) h; simp [simpleRoot] at this; linarith
  have hW : ∀ w : W, w = 1 ∨ w = cs.simple i := by
    intro w
    induction w using cs.simple_induction_left with
    | one => exact Or.inl rfl
    | mul_simple_left w j ih =>
      rw [hi j]
      rcases ih with rfl | rfl
      · right; rw [mul_one]
      · left; exact cs.simple_mul_simple_self i
  have hc : χ.prod true * χ.prod false = cs.simple i := by
    rcases hW (χ.prod true * χ.prod false) with h | h
    · exfalso
      have := F16.Glue.lemma0_fix cs χ (simpleRoot i) (by rw [h]; exact F16.Glue.geometricRepresentation_one_apply cs _)
      exact hne this
    · exact h
  have hx : ∀ a : B →₀ ℝ, xv χ a = (1 / 2 : ℝ) • a := by
    intro a
    have h := Classical.epsilon_spec (p := fun x : B →₀ ℝ =>
      x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) ⟨(1 / 2 : ℝ) • a, by rw [hc, hs]; module⟩
    change xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a at h
    rw [hc, hs] at h
    nth_rewrite 2 [← h]; module
  have hR : Rphi χ (simpleRoot i) = -simpleRoot i ∧ Rphi χ (-simpleRoot i) = simpleRoot i := by
    unfold Rphi
    rw [hc, hs, hs, neg_neg]
    constructor <;> split_ifs <;> simp
  have hcomp : ∀ a b : B →₀ ℝ, (a = simpleRoot i ∨ a = -simpleRoot i) → (b = simpleRoot i ∨ b = -simpleRoot i) → ¬ Compat χ a b := by
    rintro a b - hb ⟨k, j, -, h⟩
    have : ∀ k, (Rphi χ)^[k] b = simpleRoot i ∨ (Rphi χ)^[k] b = -simpleRoot i := by
      intro k
      induction k with
      | zero => exact hb
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hR.1
        · exact Or.inl hR.2
    rw [hi j] at h
    rcases this k with h' | h' <;> rw [h'] at h <;> simp [simpleRoot] at h
  have hA : ∀ a, a ∈ aPos cs ↔ a = simpleRoot i ∨ a = -simpleRoot i := by
    intro a
    unfold aPos
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro (⟨⟨w, j, rfl⟩, -⟩ | ⟨j, rfl⟩)
      · rw [hi j]
        rcases hW w with rfl | rfl
        · left; exact F16.Glue.geometricRepresentation_one_apply cs _
        · right; exact hs _
      · rw [hi j]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · left
        refine ⟨⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _⟩, ?_⟩
        intro j; rw [hi j]; simp [simpleRoot]
      · exact Or.inr ⟨i, rfl⟩
  have hG : ∀ f, f ∈ gammaC χ ↔ f = ∅ ∨ f = {simpleRoot i} ∨ f = {-simpleRoot i} := by
    intro f
    unfold gammaC
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      rcases f.eq_empty_or_nonempty with h | ⟨a, ha⟩
      · exact Or.inl h
      · right
        have haa : f = {a} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩
          by_contra hab
          exact hcomp b a ((hA b).1 (h1 hb)) ((hA a).1 (h1 ha)) (h2 b hb a ha hab)
        rcases (hA a).1 (h1 ha) with h | h
        · left; rw [haa, h]
        · right; rw [haa, h]
    · rintro (rfl | rfl | rfl)
      · simp
      · refine ⟨by simpa using (hA _).2 (Or.inl rfl), ?_⟩
        intro a ha b hb hab; rw [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
      · refine ⟨by simpa using (hA _).2 (Or.inr rfl), ?_⟩
        intro a ha b hb hab; rw [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  let y : B →₀ ℝ := (1 / 2 : ℝ) • simpleRoot i
  have hy : y ≠ -y := by
    intro h; have := congrArg (fun v : B →₀ ℝ => v i) h; simp [y, simpleRoot] at this; linarith
  let ap : CPFVtx B := ⟨simpleRoot i, y⟩
  let am : CPFVtx B := ⟨simpleRoot i, -y⟩
  let bp : CPFVtx B := ⟨-simpleRoot i, y⟩
  let bm : CPFVtx B := ⟨-simpleRoot i, -y⟩
  have nd : [ap, am, bp, bm].Nodup := by
    simp [ap, am, bp, bm, hy, hnn]
  have hK : cpf cs χ = {∅, {ap}, {am}, {bp}, {bm}} := by
    ext t
    unfold cpf
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists, hG, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨f, w, rfl | rfl | rfl, rfl⟩
      · simp
      · rcases hW w with rfl | rfl
        · right; left; simp [hx, F16.Glue.geometricRepresentation_one_apply, ap, y]
        · right; right; left; simp only [Finset.image_singleton, hx, hs]; rfl
      · rcases hW w with rfl | rfl
        · right; right; right; right; simp [hx, F16.Glue.geometricRepresentation_one_apply, bm, y]
        · right; right; right; left; simp only [Finset.image_singleton, hx, hs, bp, y, smul_neg, neg_neg]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨∅, 1, Or.inl rfl, by simp⟩
      · exact ⟨_, 1, Or.inr (Or.inl rfl), by simp [hx, F16.Glue.geometricRepresentation_one_apply, ap, y]⟩
      · exact ⟨_, cs.simple i, Or.inr (Or.inl rfl), by simp only [Finset.image_singleton, hx, hs]; rfl⟩
      · exact ⟨_, cs.simple i, Or.inr (Or.inr rfl), by simp only [Finset.image_singleton, hx, hs, bp, y, smul_neg, neg_neg]⟩
      · exact ⟨_, 1, Or.inr (Or.inr rfl), by simp [hx, F16.Glue.geometricRepresentation_one_apply, bm, y]⟩
  have a1 : act cs (cs.simple i) ap = am := by simp only [act, hs, ap, am]
  have a2 : act cs (cs.simple i) am = ap := by simp only [act, hs, ap, am, neg_neg]
  have a3 : act cs (cs.simple i) bp = bm := by simp only [act, hs, bp, bm]
  have a4 : act cs (cs.simple i) bm = bp := by simp only [act, hs, bp, bm, neg_neg]
  obtain ⟨f1, f2, f3⟩ := four ap am bp bm nd (cpf cs χ) hK
  have m (x) (hx : x ∈ ({{ap}, {am}, {bp}, {bm}} : Finset (Finset (CPFVtx B)))) : x ∈ faces (cpf cs χ) 0 := f3 ▸ hx
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd'
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := nd'
  refine ⟨ap, am, bp, bm, ⟨nd, rfl, rfl, rfl, rfl, rfl, rfl⟩, hK, ⟨a1, a2, a3, a4⟩, hW, ?_, f2, ?_, ?_⟩
  · intro k
    rw [f1]
    intro _ _ _ _
    fin_cases k <;> simp [dif, n1, n2, n3, n4, n5, n6, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6]
  · intro z hz
    have h0 := (f1 z).1 hz (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) (m _ (by simp))
    refine ⟨![z ⟨{ap}, m _ (by simp)⟩ + z ⟨{bp}, m _ (by simp)⟩, z ⟨{bp}, m _ (by simp)⟩, -z ⟨{bm}, m _ (by simp)⟩], ?_, ?_⟩
    · rintro ⟨t, ht⟩
      have ht' := ht
      rw [f3] at ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;>
        simp [Fin.sum_univ_three, dif, n1, n2, n3, n4, n5, n6, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6]
      linarith
    · intro x hx
      have e1 := hx ⟨{ap}, m _ (by simp)⟩
      have e2 := hx ⟨{bp}, m _ (by simp)⟩
      have e3 := hx ⟨{bm}, m _ (by simp)⟩
      simp [Fin.sum_univ_three, dif, n1, n2, n3, n4, n5, n6, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6] at e1 e2 e3
      funext k
      fin_cases k <;> simp <;> linarith
  · intro t
    have inv : ∀ v, act cs (cs.simple i) (act cs (cs.simple i) v) = v := by
      intro v; simp only [act, hs, neg_neg]
    have hq : ∀ p q, act cs (cs.simple i) p = q → (t.image (act cs (cs.simple i)) = {q} ↔ t = {p}) := by
      intro p q hpq
      constructor
      · intro h
        have := congrArg (Finset.image (act cs (cs.simple i))) h
        rw [Finset.image_image, Finset.image_singleton, ← hpq, inv] at this
        rw [← this]; ext x; simp [inv]
      · rintro rfl; simp [hpq]
    simp only [Matrix.cons_val, dif, hq _ _ a1, hq _ _ a2, hq _ _ a3, hq _ _ a4]
    constructor <;> ring

end A1
end

/-! ### FL -/
section
open Finset F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

namespace FL
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem mem_pf (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) (v : FussVtx B) :
    v ∈ pf χ f z ↔ ∃ a ∈ f, (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) = v := by
  simp only [pf, Finset.mem_image]

theorem lab (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) (v v' : FussVtx B) (h : v ∈ pf χ f z) (h' : v' ∈ pf χ f z)
    (h1 : v.root = v'.root) (h2 : v.colour = v'.colour) : v = v' := by
  obtain ⟨a, -, rfl⟩ := (mem_pf cs χ f z v).1 h
  obtain ⟨b, -, rfl⟩ := (mem_pf cs χ f z v').1 h'
  have : a = b := Prod.ext h1 h2
  rw [this]

theorem le_iff (S : Finset (FussVtx B)) (Y : Submodule ℝ (B →₀ ℝ)) : P1BLC.spanPts S ≤ Y ↔ ∀ v ∈ S, v.pt ∈ Y := by
  classical
  unfold P1BLC.spanPts
  rw [Submodule.span_le]
  constructor
  · intro h v hv; exact h (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact h v hv

theorem fixS (S : Finset (FussVtx B)) (w : W) :
    (∀ v ∈ S, P1BLK.actVtx cs w v = v) ↔ ∀ x ∈ P1BLC.spanPts S, CoxeterSystem.geometricRepresentation cs w x = x := by
  have h := le_iff S (LinearMap.eqLocus (CoxeterSystem.geometricRepresentation cs w) LinearMap.id)
  constructor
  · intro hv x hx
    exact h.2 (fun v hv' => congrArg FussVtx.pt (hv v hv')) hx
  · intro hx v hv
    have := h.1 hx v hv
    unfold P1BLK.actVtx
    rw [show CoxeterSystem.geometricRepresentation cs w v.pt = v.pt from this]

theorem imS (f : Finset ((B →₀ ℝ) × ℕ)) (z w : W) :
    (pf χ f z).image (P1BLK.actVtx cs w) = pf χ f z ↔ ∀ v ∈ pf χ f z, P1BLK.actVtx cs w v = v := by
  constructor
  · intro h v hv
    have : P1BLK.actVtx cs w v ∈ pf χ f z := by rw [← h]; exact Finset.mem_image_of_mem _ hv
    exact lab cs χ f z _ _ this hv rfl rfl
  · intro h
    conv_rhs => rw [← Finset.image_id (s := pf χ f z)]
    exact Finset.image_congr (fun v hv => h v hv)

theorem mul_pf (f : Finset ((B →₀ ℝ) × ℕ)) (w z : W) : pf χ f (w * z) = (pf χ f z).image (P1BLK.actVtx cs w) := P1FCP.pf_mul cs χ f w z

theorem span_act (S : Finset (FussVtx B)) (w : W) :
    P1BLC.spanPts (S.image (P1BLK.actVtx cs w)) = (P1BLC.spanPts S).map (CoxeterSystem.geometricRepresentation cs w) := by
  unfold P1BLC.spanPts
  rw [Submodule.map_span]
  congr 1
  ext x; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩

theorem facestab : FACESTAB := by
  classical
  intro B W _ _ M _ _ cs χ m
  have hS : ∀ S ∈ cpfL cs χ m, ∃ f z, S = pf χ f z := by
    intro S hS
    simp only [cpfL, Finset.mem_image] at hS
    obtain ⟨p, -, hp⟩ := hS
    exact ⟨p.1, p.2, hp.symm⟩
  have h2 : ∀ S ∈ cpfL cs χ m, ∀ w : W, (S.image (P1BLK.actVtx cs w) = S ↔ ∀ v ∈ S, P1BLK.actVtx cs w v = v) := by
    intro S h w; obtain ⟨f, z, rfl⟩ := hS S h; exact imS cs χ f z w
  have h3 : ∀ S ∈ cpfL cs χ m, ∀ w : W, (S.image (P1BLK.actVtx cs w) = S ↔ ∀ x ∈ P1BLC.spanPts S, CoxeterSystem.geometricRepresentation cs w x = x) :=
    fun S h w => (h2 S h w).trans (fixS cs S w)
  refine ⟨?_, fun S h w => ⟨h2 S h w, h3 S h w⟩, ?_, ?_, ?_⟩
  · intro S h v hv v' hv' e1 e2; obtain ⟨f, z, rfl⟩ := hS S h; exact lab cs χ f z v v' hv hv' e1 e2
  · intro S h
    obtain ⟨y, hyU, hy⟩ := F49.OptStab.exists_generic cs (P1BLC.spanPts S)
    have hp : ∀ w : W, CoxeterSystem.geometricRepresentation cs w y = y ↔ S.image (P1BLK.actVtx cs w) = S := by
      intro w
      rw [h3 S h w]
      refine ⟨fun hg => ?_, fun hg => hg y hyU⟩
      exact F49.OptStab.closure_fix cs {t : W | cs.IsReflection t ∧ F16.CoxeterSystem.geometricRepresentation cs t y = y}
        (P1BLC.spanPts S : Set (B →₀ ℝ)) (fun t ht => hy t ht.1 ht.2) w (F49.OptStab.fix_point cs y w hg)
    have hfx : ∀ (w : W) (x : B →₀ ℝ), x ∈ PRINTBR.fixSp cs w ↔ CoxeterSystem.geometricRepresentation cs w x = x := by
      intro w x
      change x ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) ↔ _
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    refine ⟨y, hyU, hp, ?_, ?_⟩
    · intro w hw hyw
      apply hw
      intro x hx
      exact (hfx w x).2 ((h3 S h w).1 ((hp w).1 ((hfx w y).1 hyw)) x hx)
    · obtain ⟨⟨x, K, hK⟩, -⟩ := F73.Fix.fixer_conj_parabolic cs (P1BLC.spanPts S)
      refine ⟨x, K, fun w => ?_⟩
      rw [h3 S h w, ← F73.RootApi.mem_map_conj, ← hK, F73.RootApi.mem_fixer_iff]
  · intro Y hY S h
    rw [le_iff]
    constructor
    · intro hv w hw
      exact (h2 S h w).2 (fun v hv' => by unfold P1BLK.actVtx; rw [hw _ (hv v hv')])
    · intro hw v hv
      obtain ⟨A, -, hA⟩ := hY
      have hfx : ∀ (w : W) (x : B →₀ ℝ), x ∈ PRINTBR.fixSp cs w ↔ CoxeterSystem.geometricRepresentation cs w x = x := by
        intro w x
        change x ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) ↔ _
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      have hA' := hA
      rw [hA]
      simp only [Submodule.mem_iInf]
      intro t ht
      have := (h2 S h t).1 (hw t (fun y hy => by
        rw [hA'] at hy
        exact (hfx t y).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hy t) ht))) v hv
      exact (hfx t _).2 (congrArg FussVtx.pt this)
  · rintro f Y ⟨z0, h0⟩
    let F : stabSub cs Y → Finset (FussVtx B) := fun n => pf χ f (n.1 * z0)
    let H : Subgroup (stabSub cs Y) := (P1EQF.WX cs Y).subgroupOf (stabSub cs Y)
    have hle : P1EQF.WX cs Y ≤ stabSub cs Y := by
      intro g hg
      change Y.map (CoxeterSystem.geometricRepresentation cs g) = Y
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; rw [show CoxeterSystem.geometricRepresentation cs g y = y from hg y hy]; exact hy
      · intro hx; exact ⟨x, hx, hg x hx⟩
    have hF : ∀ a b : stabSub cs Y, F a = F b ↔ a⁻¹ * b ∈ H := by
      intro a b
      have e : F a = F b ↔ (pf χ f z0).image (P1BLK.actVtx cs (a.1⁻¹ * b.1)) = pf χ f z0 := by
        change pf χ f (a.1 * z0) = pf χ f (b.1 * z0) ↔ _
        rw [← mul_pf]
        constructor
        · intro h
          have := congrArg (Finset.image (P1BLK.actVtx cs a.1⁻¹)) h
          rw [← mul_pf, ← mul_pf, inv_mul_cancel_left, ← mul_assoc] at this
          exact this.symm
        · intro h
          rw [mul_pf cs χ f a.1 z0, ← h, ← mul_pf]; congr 1; group
      rw [e, imS, fixS, h0]
      rfl
    let G : stabSub cs Y ⧸ H → {S | ∃ z : W, S = pf χ f z ∧ P1BLC.spanPts S = Y} :=
      Quotient.lift (fun n => ⟨F n, n.1 * z0, rfl, by
        change P1BLC.spanPts (pf χ f (n.1 * z0)) = Y
        rw [mul_pf, span_act, h0]; exact n.2⟩)
        (fun a b hab => Subtype.ext ((hF a b).2 (QuotientGroup.leftRel_apply.1 hab)))
    have hG : Function.Bijective G := by
      constructor
      · intro a b
        induction a using QuotientGroup.induction_on
        induction b using QuotientGroup.induction_on
        intro h
        exact QuotientGroup.eq.2 ((hF _ _).1 (congrArg Subtype.val h))
      · rintro ⟨S, z, rfl, hz⟩
        have hn : z * z0⁻¹ ∈ stabSub cs Y := by
          change Y.map _ = Y
          have : pf χ f z = (pf χ f z0).image (P1BLK.actVtx cs (z * z0⁻¹)) := by rw [← mul_pf]; congr 1; group
          rw [this, span_act, h0] at hz; exact hz
        exact ⟨QuotientGroup.mk ⟨_, hn⟩, Subtype.ext (by change pf χ f (z * z0⁻¹ * z0) = _; congr 1; group)⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective G hG), Subgroup.card_eq_card_quotient_mul_card_subgroup H]
    congr 1
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).symm

end FL
end

/-! ### GR -/
section
open Finset F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

namespace Ring
open MvPolynomial P5P81K Classical
section
variable {V : Type} [DecidableEq V]

theorem faceMon_mem_antidiag {Δ : Finset (Finset V)} {d : ℕ} (a : FaceMon Δ d) :
    a.1 ∈ Finset.finsuppAntidiag (Δ.biUnion id) d := by
  have hsub : a.1.support ⊆ Δ.biUnion id := fun v hv => Finset.mem_biUnion.2 ⟨_, a.2.1, hv⟩
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, hsub⟩
  have h2 := a.2.2
  rw [Finsupp.degree_apply] at h2
  refine (Finset.sum_subset hsub (fun v _ hv => ?_)).symm.trans h2
  simpa [Finsupp.mem_support_iff] using hv

theorem finite_faceMon' (Δ : Finset (Finset V)) (d : ℕ) : Finite (FaceMon Δ d) :=
  Finite.of_injective (fun a : FaceMon Δ d => (⟨a.1, faceMon_mem_antidiag a⟩ :
      {x // x ∈ Finset.finsuppAntidiag (Δ.biUnion id) d}))
    (fun a b h => Subtype.ext (by have := congrArg Subtype.val h; exact this))

theorem degree_mapDomain (φ : Equiv.Perm V) (a : V →₀ ℕ) : (a.mapDomain φ).degree = a.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.mapDomain_support_of_injective φ.injective,
    Finset.sum_image (fun x _ y _ h => φ.injective h)]
  simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]

theorem mapDomain_mem' {Δ : Finset (Finset V)} {d : ℕ} (φ : Equiv.Perm V)
    (hφ : ∀ s ∈ Δ, s.image φ ∈ Δ) (a : FaceMon Δ d) :
    (a.1.mapDomain φ).support ∈ Δ ∧ (a.1.mapDomain φ).degree = d := by
  constructor
  · rw [Finsupp.mapDomain_support_of_injective φ.injective]
    exact hφ _ a.2.1
  · rw [degree_mapDomain]
    exact a.2.2

/-- The basis of the degree-`d` piece by the face monomials, for any vertex type. -/
theorem exists_basis (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (R : Type) [CommRing R] (d : ℕ) :
    ∃ b : Module.Basis (FaceMon Δ d) R (piece R Δ d), ∀ a, (b a : FaceRing R Δ) = cls R Δ (monomial a.1 1) := by
  have hli := li_w (R := R) Δ hΔ.2 d
  have hsp := span_w (R := R) Δ d
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp), fun a => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]

/-- The trace on the degree-`d` piece is the number of fixed face monomials, for any vertex type. -/
theorem core (Δ : Finset (Finset V)) (φ : Equiv.Perm V) (hΔ : IsComplex Δ)
    (hφ : ∀ s ∈ Δ, s.image φ ∈ Δ) (R : Type) [CommRing R] (f : FaceRing R Δ →ₐ[R] FaceRing R Δ)
    (hf : ∀ v, f (cls R Δ (X v)) = cls R Δ (X (φ v))) (d : ℕ) :
    ∃ h : ∀ x ∈ piece R Δ d, f x ∈ piece R Δ d,
      LinearMap.trace R (piece R Δ d) (f.toLinearMap.restrict h) =
        (Nat.card {a : FaceMon Δ d // a.1.mapDomain φ = a.1} : R) := by
  have hφinv : ∀ s ∈ Δ, s.image φ.symm ∈ Δ := by
    intro s hs
    apply mem_of_image_mem φ hφ
    rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    exact hs
  obtain ⟨b, hb⟩ := exists_basis Δ hΔ R d
  let π : FaceMon Δ d ≃ FaceMon Δ d :=
    { toFun := fun a => ⟨a.1.mapDomain φ, mapDomain_mem' φ hφ a⟩
      invFun := fun a => ⟨a.1.mapDomain φ.symm, mapDomain_mem' φ.symm hφinv a⟩
      left_inv := fun a => Subtype.ext (Finsupp.ext fun i => by
        simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, Equiv.symm_apply_apply])
      right_inv := fun a => Subtype.ext (Finsupp.ext fun i => by
        simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, Equiv.apply_symm_apply]) }
  have hact := act_cls φ f hf
  have hmaps : ∀ x ∈ piece R Δ d, f x ∈ piece R Δ d := by
    intro x hx
    unfold piece at hx ⊢
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hx
    refine Submodule.mem_map.2 ⟨rename φ p, ?_, ?_⟩
    · exact (mem_homogeneousSubmodule d _).2 (((mem_homogeneousSubmodule d p).1 hp).rename_isHomogeneous)
    · simp only [AlgHom.toLinearMap_apply]
      exact (hact p).symm
  have hfb : ∀ a, f (b a) = b (π a) := by
    intro a
    rw [hb, hb, hact, rename_monomial]
    all_goals rfl
  haveI : Finite (FaceMon Δ d) := finite_faceMon' Δ d
  haveI : Fintype (FaceMon Δ d) := Fintype.ofFinite _
  refine ⟨hmaps, ?_⟩
  have hdiag : ∀ a, (LinearMap.toMatrix b b (f.toLinearMap.restrict hmaps)) a a = if π a = a then 1 else 0 := by
    intro a
    rw [LinearMap.toMatrix_apply]
    have hr : (f.toLinearMap.restrict hmaps) (b a) = b (π a) := by
      apply Subtype.ext
      show f.toLinearMap (b a : FaceRing R Δ) = _
      rw [AlgHom.toLinearMap_apply]
      exact hfb a
    rw [hr, Module.Basis.repr_self, Finsupp.single_apply]
  rw [LinearMap.trace_eq_matrix_trace (b := b)]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag]
  rw [Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Subtype.ext_iff

/-- Nat.card of face monomials with a property = ncard of the matching functions. -/
theorem card_bridge (Δ : Finset (Finset V)) (d : ℕ) (P : (V →₀ ℕ) → Prop) (Q : (V → ℕ) → Finset V → Prop)
    (hPQ : ∀ a : FaceMon Δ d, P a.1 ↔ Q ⇑a.1 a.1.support) :
    Nat.card {a : FaceMon Δ d // P a.1} =
      Set.ncard {g : V → ℕ | ∃ s ∈ Δ, (∀ v, g v ≠ 0 ↔ v ∈ s) ∧ ∑ v ∈ s, g v = d ∧ Q g s} := by
  have hinj : Function.Injective (fun a : {a : FaceMon Δ d // P a.1} => (⇑a.1.1 : V → ℕ)) :=
    fun a b h => Subtype.ext (Subtype.ext (DFunLike.coe_injective h))
  have hset : {g : V → ℕ | ∃ s ∈ Δ, (∀ v, g v ≠ 0 ↔ v ∈ s) ∧ ∑ v ∈ s, g v = d ∧ Q g s} =
      Set.range (fun a : {a : FaceMon Δ d // P a.1} => (⇑a.1.1 : V → ℕ)) := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨s, hs, hsupp, hsum, hQ⟩
      let a : V →₀ ℕ := Finsupp.onFinset s g (fun v hv => (hsupp v).1 hv)
      have hag : ⇑a = g := funext fun v => Finsupp.onFinset_apply
      have has : a.support = s := by
        ext v
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply]
        exact hsupp v
      have hdeg : a.degree = d := by
        rw [Finsupp.degree_apply, has]
        simp only [a, Finsupp.onFinset_apply]
        exact hsum
      let A : FaceMon Δ d := ⟨a, by rw [has]; exact hs, hdeg⟩
      have hQA : Q ⇑A.1 A.1.support := by
        show Q ⇑a a.support
        rw [hag, has]
        exact hQ
      exact ⟨⟨A, (hPQ A).2 hQA⟩, hag⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.1.1.support, a.1.2.1, fun v => Finsupp.mem_support_iff.symm,
        (Finsupp.degree_apply _).symm.trans a.1.2.2, (hPQ a.1).1 a.2⟩
  rw [hset, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofInjective _ hinj)

/-- A face whose monomial is fixed is mapped onto itself. -/
theorem fix_iff_on_face (φ : Equiv.Perm V) (T : V → V) (a : V →₀ ℕ)
    (hT : ∀ v ∈ a.support, φ v = T v) :
    a.mapDomain φ = a ↔ ∀ v ∈ a.support, a (T v) = a v := by
  rw [mapDomain_fix_iff]
  constructor
  · intro h v hv
    rw [← hT v hv]
    exact h v
  · intro h
    have hin : ∀ v ∈ a.support, φ v ∈ a.support := by
      intro v hv
      rw [Finsupp.mem_support_iff, hT v hv, h v hv]
      exact Finsupp.mem_support_iff.1 hv
    have himg : a.support.image φ = a.support := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
        exact hin v hv
      · rw [Finset.card_image_of_injective _ φ.injective]
    intro v
    by_cases hv : v ∈ a.support
    · rw [hT v hv]
      exact h v hv
    · have hv0 : a v = 0 := by simpa [Finsupp.mem_support_iff] using hv
      rw [hv0]
      by_contra hne
      have hφv : φ v ∈ a.support := Finsupp.mem_support_iff.2 hne
      rw [← himg] at hφv
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 hφv
      exact hv (φ.injective huv ▸ hu)

end
end Ring

namespace GR
open private mon_series from Library.Steps.P5c82
open private HXP1BLC2Aux.finrankPF HXP1BLC2Aux.spanPF_flat from Library.Steps.P1blc

theorem geom : (1 - PowerSeries.X) * P5C82.geomTail 1 = PowerSeries.X := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X]
  unfold P5C82.geomTail
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    cases n <;> simp

section
variable {V : Type} [DecidableEq V]

/-- monomials with a condition on the support -/
theorem bridge (K : Finset (Finset V)) (d : ℕ) (P : (V →₀ ℕ) → Prop) (Q : Finset V → Prop) [DecidablePred Q]
    (h : ∀ a : P5P81K.FaceMon K d, P a.1 ↔ Q a.1.support) :
    Nat.card {a : P5P81K.FaceMon K d // P a.1} = P5C82.monCount (K.filter Q) d := by
  classical
  have := REM7.Ring.card_bridge K d P (fun _ s => Q s) h
  rw [this]
  unfold P5C82.monCount
  congr 1
  ext g
  simp only [Set.mem_setOf_eq, Finset.mem_filter]
  constructor
  · rintro ⟨s, h1, h2, h3, h4⟩; exact ⟨s, ⟨h1, h4⟩, h2, h3⟩
  · rintro ⟨s, ⟨h1, h4⟩, h2, h3⟩; exact ⟨s, h1, h2, h3, h4⟩
end

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the faces grouped by their span -/
theorem group (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (t : ℤ) (K : Finset (Finset (FussVtx B)))
    (hc : ∀ S ∈ K, S.card = Module.finrank ℝ (P1BLC.spanPts S)) (hf : ∀ S ∈ K, P2T1.IsFlat cs (P1BLC.spanPts S))
    (hn : ∀ X, P2T1.IsFlat cs X → ((K.filter fun S => P1BLC.spanPts S = X).card : ℤ) = (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-t))
    (U : Submodule ℝ (B →₀ ℝ)) [DecidablePred fun S : Finset (FussVtx B) => P1BLC.spanPts S ≤ U] :
    ∑ s ∈ K.filter (fun S => P1BLC.spanPts S ≤ U), P5C82.geomTail 1 ^ s.card = flatSer cs μ t U := by
  classical
  unfold flatSer
  have e : ∀ X : Submodule ℝ (B →₀ ℝ), (∑ᶠ (_ : P2T1.IsFlat cs X ∧ X ≤ U),
      PowerSeries.C ((-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-t)) * P5C82.geomTail 1 ^ Module.finrank ℝ X) =
      ∑ s ∈ (K.filter fun S => P1BLC.spanPts S ≤ U).filter (fun S => P1BLC.spanPts S = X), P5C82.geomTail 1 ^ s.card := by
    intro X
    by_cases h : P2T1.IsFlat cs X ∧ X ≤ U
    · rw [finsum_eq_if, ite_eq_left h, ← hn X h.1]
      have : (K.filter fun S => P1BLC.spanPts S ≤ U).filter (fun S => P1BLC.spanPts S = X) = K.filter fun S => P1BLC.spanPts S = X := by
        ext S; simp only [Finset.mem_filter]
        exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, by rw [h'.2]; exact h.2⟩, h'.2⟩⟩
      rw [this, Finset.sum_congr rfl (g := fun _ => P5C82.geomTail 1 ^ Module.finrank ℝ X), Finset.sum_const, nsmul_eq_mul]
      · simp
      · intro S hS
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
        rw [hc S h1, h2]
    · rw [finsum_eq_if, ite_eq_right h, Finset.filter_eq_empty_iff.2, Finset.sum_empty]
      intro S hS hX
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
      exact h (by rw [← hX]; exact ⟨hf S h1, h2⟩)
  rw [finsum_congr e, finsum_eq_sum_of_support_subset (s := (K.filter fun S => P1BLC.spanPts S ≤ U).image P1BLC.spanPts)]
  · exact (Finset.sum_fiberwise_of_maps_to (fun S hS => Finset.mem_image_of_mem _ hS) _).symm
  · intro X hX
    rw [Function.mem_support] at hX
    obtain ⟨S, hS, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨S, h1, h2⟩)

theorem actInv (w w' : W) (h : w' * w = 1) (v : FussVtx B) : P1BLK.actVtx cs w' (P1BLK.actVtx cs w v) = v := by
  unfold P1BLK.actVtx
  rw [← F16.Glue.geometricRepresentation_mul_apply, h, F16.Glue.geometricRepresentation_one_apply]

theorem grtr : GRTR := by
  classical
  refine ⟨geom, ?_⟩
  intro B W _ _ M _ _ cs hir χ m hm μ hμ K t hK
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨ρ, hρ⟩ := Paper53.exists_wordOrder (cs := cs) (χ := χ) (m := m)
  obtain ⟨ρ', hρ'⟩ := Paper53.exists_wordOrder (cs := cs) (χ := P1T51B.swapC χ) (m := m)
  have hme := (P7MEAS.unitProof_P7MEAS B W M cs hir χ m hm μ hμ ρ hρ ρ' hρ').1
  have hsub : K ⊆ cpfL cs χ m := by
    rcases hK with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Finset.Subset.refl _
    · intro S hS; exact ((HXP1PALLAux.mem_cpfPos_iff_whole cs χ m S).1 hS).1
  have hcx : IsComplex K := by
    rcases hK with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact P1FCP.cpfL_isComplex cs χ m
    · exact HXP1C63PAux.positiveComplex χ m
  have hn : ∀ X, P2T1.IsFlat cs X → ((K.filter fun S => P1BLC.spanPts S = X).card : ℤ) = (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-t) := by
    intro X hX
    rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · convert (hme X hX).1.2
    · convert (hme X hX).2.2
  have hS : ∀ S ∈ K, ∃ f ∈ gammaP χ m, ∃ z, S = pf χ f z := by
    intro S h
    have h := hsub h
    simp only [cpfL, Finset.mem_image, Finset.mem_product] at h
    obtain ⟨p, hp, h⟩ := h
    exact ⟨p.1, hp.1, p.2, h.symm⟩
  have hc : ∀ S ∈ K, S.card = Module.finrank ℝ (P1BLC.spanPts S) := by
    intro S h
    obtain ⟨f, hf, z, rfl⟩ := hS S h
    rw [HXP1BLC2Aux.finrankPF cs χ hir hm hf z]
    exact P1FCP.pf_card χ f z
  have hf : ∀ S ∈ K, P2T1.IsFlat cs (P1BLC.spanPts S) := by
    intro S h
    obtain ⟨f, hf, z, rfl⟩ := hS S h
    obtain ⟨C, hC, hfC⟩ := (P1SEC2.unitProof_P1SEC2.2.1 B W M cs hir χ m hm).2.2.2.1 f hf
    exact HXP1BLC2Aux.spanPF_flat cs χ hir hm hC hfC z
  have fs := REM7.FL.facestab B W M cs χ m
  have hdim : ∀ w : W, ∀ S ∈ K, (S.image (P1BLK.actVtx cs w) = S ↔ P1BLC.spanPts S ≤ PRINTBR.fixSp cs w) := by
    intro w S h
    rw [(fs.2.1 S (hsub h) w).2]
    refine forall₂_congr fun x _ => ?_
    change _ ↔ x ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨hc, fun k _ => ⟨fun w => ?_, ?_⟩⟩
  · let φ : Equiv.Perm (FussVtx B) := ⟨P1BLK.actVtx cs w, P1BLK.actVtx cs w⁻¹, actInv cs w w⁻¹ (inv_mul_cancel w), actInv cs w⁻¹ w (mul_inv_cancel w)⟩
    have hφ : ∀ S ∈ K, S.image φ ∈ K := by
      intro S h
      have h' : S.image φ ∈ cpfL cs χ m := by
        obtain ⟨f, hf, z, rfl⟩ := hS S h
        have : (pf χ f z).image φ = pf χ f (w * z) := (REM7.FL.mul_pf cs χ f w z).symm
        rw [this]
        simp only [cpfL, Finset.mem_image, Finset.mem_product]
        exact ⟨(f, w * z), ⟨hf, Finset.mem_univ _⟩, rfl⟩
      rcases hK with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact h'
      · refine (HXP1PALLAux.mem_cpfPos_iff_whole cs χ m _).2 ⟨h', fun v hv => ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        exact ((HXP1PALLAux.mem_cpfPos_iff_whole cs χ m S).1 h).2 u hu
    refine ⟨P5P81K.exists_act φ hφ, fun f hf => ?_⟩
    have core := fun d => REM7.Ring.core K φ hcx hφ k f hf d
    refine ⟨fun d => (core d).choose, ?_⟩
    rw [← group cs μ t K hc ‹∀ S ∈ K, P2T1.IsFlat cs (P1BLC.spanPts S)› hn, ← mon_series]
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk, (core d).choose_spec,
      bridge K d (fun a => a.mapDomain φ = a) (fun S => P1BLC.spanPts S ≤ PRINTBR.fixSp cs w)]
    · simp
    · intro a
      rw [← hdim w _ a.2.1]
      constructor
      · intro h
        conv_rhs => rw [← h]
        exact (Finsupp.mapDomain_support_of_injective φ.injective _).symm
      · intro h
        have hv := ((fs.2.1 _ (hsub a.2.1) w).1).1 h
        refine (REM7.Ring.fix_iff_on_face φ φ a.1 (fun _ _ => rfl)).2 (fun v hv' => ?_)
        rw [show φ v = v from hv v hv']
  · rw [← group cs μ t K hc hf hn, ← mon_series]
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    obtain ⟨b, -⟩ := REM7.Ring.exists_basis K hcx k d
    rw [Module.finrank_eq_nat_card_basis b, ← bridge K d (fun _ => True) (fun S => P1BLC.spanPts S ≤ ⊤) (fun a => by simp)]
    exact congrArg _ (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm)

end GR
end

section
open Finset F1 F16 F18
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace K5
open scoped TensorProduct
open private boundary_pushC_of_isSimpAut from Library.Steps.Rotho
open private pushMapC_comp pushMapC_id pushMapC_agrees rotation_period push_preserves_cycles from Library.Steps.P7p57c

theorem psr_tmul {L : Type} [Field L] {τ : Type*} [Fintype τ] [DecidableEq τ] (c : L) (x : τ → ℤ) :
    TensorProduct.piScalarRight ℤ L L τ (c ⊗ₜ[ℤ] x) = c • ((Int.castRingHom L) ∘ x) := by
  funext i
  simp [Algebra.smul_def, mul_comm]

theorem psr_base {L : Type} [Field L] {τ σ : Type*} [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ] (N : Matrix σ τ ℤ)
    (x : L ⊗[ℤ] (τ → ℤ)) : TensorProduct.piScalarRight ℤ L L σ (N.mulVecLin.baseChange L x) =
      (N.map (Int.castRingHom L)).mulVecLin (TensorProduct.piScalarRight ℤ L L τ x) := by
  induction x with
  | tmul c z =>
    simp only [LinearMap.baseChange_tmul, psr_tmul, map_smul]
    congr 1
    funext i
    exact RingHom.map_mulVec (Int.castRingHom L) N z i
  | add x y hx hy => simp only [map_add, hx, hy]

theorem trace_ker {L : Type} [Field L] [CharZero L] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix κ ι ℤ) (A : Matrix ι ι ℤ)
    (hZ : ∀ x ∈ D.mulVecLin.ker, A.mulVecLin x ∈ D.mulVecLin.ker)
    (hC : ∀ x ∈ (D.map (Int.castRingHom L)).mulVecLin.ker,
      (A.map (Int.castRingHom L)).mulVecLin x ∈ (D.map (Int.castRingHom L)).mulVecLin.ker) :
    LinearMap.trace L _ ((A.map (Int.castRingHom L)).mulVecLin.restrict hC) =
      ((LinearMap.trace ℤ _ (A.mulVecLin.restrict hZ) : ℤ) : L) := by
  let b := D.mulVecLin
  let bC := (D.map (Int.castRingHom L)).mulVecLin
  let f := A.mulVecLin
  let fC := (A.map (Int.castRingHom L)).mulVecLin
  let e := TensorProduct.piScalarRight ℤ L L ι
  let e' := TensorProduct.piScalarRight ℤ L L κ
  have hmap : (b.baseChange L).ker.map e.toLinearMap = bC.ker := by
    ext y : 1
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hz : b.baseChange L x = 0 := LinearMap.mem_ker.mp hx
      change bC (e x) = 0
      have hh : e' (b.baseChange L x) = bC (e x) := psr_base D x
      rw [← hh, hz, map_zero]
    · intro hy
      have hz : bC y = 0 := LinearMap.mem_ker.mp hy
      refine ⟨e.symm y, LinearMap.mem_ker.mpr (e'.injective ?_), e.apply_symm_apply y⟩
      have hh : e' (b.baseChange L (e.symm y)) = bC (e (e.symm y)) := psr_base D (e.symm y)
      rw [hh, e.apply_symm_apply, hz, map_zero]
  let E : L ⊗[ℤ] b.ker ≃ₗ[L] bC.ker := (LinearMap.tensorKerEquiv L L b).trans (e.ofSubmodules _ _ hmap)
  have hE (c : L) (x : b.ker) : (E (c ⊗ₜ[ℤ] x) : ι → L) = e (c ⊗ₜ[ℤ] (x : ι → ℤ)) := rfl
  let g := f.restrict hZ
  let gC := fC.restrict hC
  have hcomm : gC.comp E.toLinearMap = E.toLinearMap.comp (g.baseChange L) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c x
    apply Subtype.ext
    change fC (E (c ⊗ₜ[ℤ] x)).val = (E (g.baseChange L (c ⊗ₜ[ℤ] x))).val
    rw [LinearMap.baseChange_tmul, hE, hE]
    exact (psr_base A (c ⊗ₜ[ℤ] (x : ι → ℤ))).symm
  have hconj : gC = E.conj (g.baseChange L) := by
    apply LinearMap.ext
    intro y
    simpa [LinearEquiv.conj_apply] using DFunLike.congr_fun hcomm (E.symm y)
  change LinearMap.trace L bC.ker gC = _
  rw [hconj, LinearMap.trace_conj', LinearMap.trace_baseChange]
  rfl

/-- An operator of finite order with constant traces: the dimensions of its eigenspaces. -/
theorem eig_dim {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : V →ₗ[ℂ] V) (N : ℕ) (hN : 0 < N)
    (hR : R ^ N = 1) (c : ℂ) (hc : ∀ k, 0 < k → k < N → LinearMap.trace ℂ V (R ^ k) = c) (η : ℂ) (hη : η ^ N = 1) :
    (N : ℂ) * Module.finrank ℂ (LinearMap.ker (R - η • LinearMap.id)) =
      Module.finrank ℂ V + c * ((∑ k ∈ range N, (η⁻¹) ^ k) - 1) := by
  have h0 : η ≠ 0 := by rintro rfl; simp [hN.ne'] at hη
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set E := LinearMap.ker (R - η • LinearMap.id)
  have hmem (v : V) : v ∈ E ↔ R v = η • v := by simp [E, LinearMap.mem_ker, sub_eq_zero]
  let P : V →ₗ[ℂ] V := (N : ℂ)⁻¹ • ∑ k ∈ range N, (η⁻¹) ^ k • R ^ k
  have hproj : LinearMap.IsProj E P := by
    constructor
    · intro v
      rw [hmem]
      have key : R * (∑ k ∈ range N, (η⁻¹) ^ k • R ^ k) = η • ∑ k ∈ range N, (η⁻¹) ^ k • R ^ k := by
        have h1 : ∀ k, R * ((η⁻¹) ^ k • R ^ k) = η • ((η⁻¹) ^ (k + 1) • R ^ (k + 1)) := by
          intro k
          rw [mul_smul_comm, ← pow_succ', smul_smul, pow_succ (η⁻¹), mul_comm ((η⁻¹) ^ k), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
        rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.smul_sum]
        congr 1
        have a := Finset.sum_range_succ (fun k => (η⁻¹) ^ k • R ^ k) N
        have b := Finset.sum_range_succ' (fun k => (η⁻¹) ^ k • R ^ k) N
        rw [a] at b
        have e : (η⁻¹) ^ N • R ^ N = (η⁻¹) ^ 0 • R ^ 0 := by rw [hR, inv_pow, hη]; simp
        rw [e] at b
        exact (add_right_cancel b).symm
      have := congrArg (fun f : V →ₗ[ℂ] V => (N : ℂ)⁻¹ • f v) key
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
      simp only [P, LinearMap.smul_apply, map_smul]
      rw [this, smul_comm]
    · intro v hv
      rw [hmem] at hv
      have hp (k : ℕ) : (R ^ k) v = η ^ k • v := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hp, smul_smul]
      have : ∀ k ∈ range N, ((η⁻¹) ^ k * η ^ k) • v = v := by
        intro k _
        rw [← mul_pow, inv_mul_cancel₀ h0, one_pow, one_smul]
      rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hNC, one_smul]
  have ht := hproj.trace
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [P, map_smul, map_sum] at ht
  rw [Finset.sum_range_succ'] at ht ⊢
  have hs : ∀ k ∈ range M, (η⁻¹) ^ (k + 1) • LinearMap.trace ℂ V (R ^ (k + 1)) = (η⁻¹) ^ (k + 1) * c := by
    intro k hk
    rw [hc (k + 1) (by omega) (by have := mem_range.mp hk; omega), smul_eq_mul]
  rw [Finset.sum_congr rfl hs, ← Finset.sum_mul] at ht
  rw [← ht]
  simp only [pow_zero, smul_eq_mul, LinearMap.trace_one]
  field_simp
  ring

theorem geom (N : ℕ) (η : ℂ) (hη : η ^ N = 1) (h1 : η ≠ 1) : ∑ k ∈ range N, (η⁻¹) ^ k = 0 := by
  have h : η⁻¹ ≠ 1 := by simpa using h1
  rw [geom_sum_eq h, inv_pow, hη]; simp

theorem push_iter (Q : CoxFactor) (d : ℤ) (k : ℕ) :
    P7P57C.pushMapC (cpf Q.cs Q.chi) d ((Rx Q.chi)^[k]) = P7P57C.pushMapC (cpf Q.cs Q.chi) d (Rx Q.chi) ^ k := by
  induction k with
  | zero => simpa only [Function.iterate_zero, pow_zero] using pushMapC_id (cpf Q.cs Q.chi) d
  | succ m ih =>
    rw [Function.iterate_succ', pushMapC_comp (fun _ hs => HXLTJAux.face_sub_verts Q hs) (F52.Shared.rx_isSimpAut Q)
      (F52.Shared.rx_iter_isSimpAut Q m) d, ih, pow_succ']
    rfl

theorem period (Q : CoxFactor) : P7P57C.pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi) ^ (Q.chi.order + 2) = 1 :=
  rotation_period Q

theorem main (Q : CoxFactor) (hn : 2 ≤ Fintype.card Q.B) (η : ℂ) (hη : η ^ (Q.chi.order + 2) = 1) :
    (((Q.chi.order + 2 : ℕ) : ℂ)) * Module.finrank ℂ (eigC Q η) =
      ((Q.chi.order : ℂ) + 1) ^ Fintype.card Q.B + (-1) ^ Fintype.card Q.B * ((∑ k ∈ range (Q.chi.order + 2), (η⁻¹) ^ k) - 1) := by
  let Δ := cpf Q.cs Q.chi
  let d := dim Δ
  let H := LinearMap.ker (P7P57C.bdC Δ d (d - 1))
  let Rc := P7P57C.pushMapC Δ d (Rx Q.chi)
  have hf : ∀ s ∈ Δ, s ⊆ verts Δ := fun _ hs => HXLTJAux.face_sub_verts Q hs
  have hk (k : ℕ) : ∀ z ∈ H, (Rc ^ k) z ∈ H := by
    intro z hz
    have := push_preserves_cycles Δ _ (F52.Shared.rx_iter_isSimpAut Q k) hf d z hz
    rwa [push_iter] at this
  have h1 : ∀ z ∈ H, Rc z ∈ H := by simpa using hk 1
  let R := Rc.restrict h1
  have hRk (k : ℕ) : R ^ k = (Rc ^ k).restrict (hk k) := Module.End.pow_restrict k h1 (hk k)
  have hZ (k : ℕ) : ∀ x ∈ (bdMatrix Δ d (d - 1)).mulVecLin.ker,
      (P4THIV.pushMatrix Δ d ((Rx Q.chi)^[k])).mulVecLin x ∈ (bdMatrix Δ d (d - 1)).mulVecLin.ker := by
    intro x hx
    have := boundary_pushC_of_isSimpAut Δ _ (F52.Shared.rx_iter_isSimpAut Q k) hf d (d - 1) x
    rw [LinearMap.mem_ker] at hx ⊢
    change bd Δ d (d - 1) x = 0 at hx
    change bd Δ d (d - 1) (P4THIV.pushC Δ d _ x) = 0
    rw [this, hx, map_zero]
  have hrank : (Module.finrank ℂ H : ℂ) = ((Q.chi.order : ℂ) + 1) ^ Fintype.card Q.B := by
    have hr := P4RKZ.unitProof_P4RKZ Q
    have t := trace_ker (L := ℂ) (bdMatrix Δ d (d - 1)) 1 (by intro x hx; simpa using hx) (by intro x hx; simpa using hx)
    have e1 : (1 : Matrix (faces Δ d) (faces Δ d) ℤ).mulVecLin.restrict (p := (bdMatrix Δ d (d - 1)).mulVecLin.ker)
        (q := (bdMatrix Δ d (d - 1)).mulVecLin.ker) (by intro x hx; simpa using hx) = 1 := by
      apply LinearMap.ext; intro x; apply Subtype.ext; simp
    have e2 : ((1 : Matrix (faces Δ d) (faces Δ d) ℤ).map (Int.castRingHom ℂ)).mulVecLin.restrict (p := H)
        (q := H) (by intro x hx; simpa using hx) = 1 := by
      apply LinearMap.ext; intro x; apply Subtype.ext; simp
    have t' : LinearMap.trace ℂ H (1 : H →ₗ[ℂ] H) = ((LinearMap.trace ℤ (bdMatrix Δ d (d - 1)).mulVecLin.ker 1 : ℤ) : ℂ) := by
      rw [← e1, ← e2]; exact t
    rw [LinearMap.trace_one, LinearMap.trace_one] at t'
    have hr' : Module.finrank ℤ (bdMatrix Δ d (d - 1)).mulVecLin.ker = (Q.chi.order + 1) ^ Fintype.card Q.B := by
      refine hr.trans ?_
      congr 2
    rw [t', hr']; push_cast; rfl
  have htr (k : ℕ) (h0 : 0 < k) (hlt : k < Q.chi.order + 2) : LinearMap.trace ℂ H (R ^ k) = (-1) ^ Fintype.card Q.B := by
    obtain ⟨-, hT, ht⟩ := (P7ROT.unitProof_P7ROT Q hn).2.2 k h0 hlt
    have tQ := trace_ker (L := ℚ) (bdMatrix Δ d (d - 1)) (P4THIV.pushMatrix Δ d ((Rx Q.chi)^[k])) (hZ k) hT
    have tC := trace_ker (L := ℂ) (bdMatrix Δ d (d - 1)) (P4THIV.pushMatrix Δ d ((Rx Q.chi)^[k])) (hZ k)
      (by intro z hz; have := hk k z hz; rw [← push_iter] at this; exact this)
    have h2 := tQ.symm.trans ht
    have h3 : LinearMap.trace ℤ _ ((P4THIV.pushMatrix Δ d ((Rx Q.chi)^[k])).mulVecLin.restrict (hZ k)) = (-1) ^ Fintype.card Q.B := by
      exact_mod_cast h2
    rw [h3] at tC
    rw [hRk]
    have h4 : (Rc ^ k).restrict (hk k) = (((P4THIV.pushMatrix Δ d ((Rx Q.chi)^[k])).map (Int.castRingHom ℂ)).mulVecLin.restrict
        (by intro z hz; have := hk k z hz; rw [← push_iter] at this; exact this)) := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      exact (LinearMap.congr_fun (push_iter Q d k) x.1).symm
    rw [h4]
    refine tC.trans ?_
    push_cast; rfl
  have hper : R ^ (Q.chi.order + 2) = 1 := by
    rw [hRk]
    apply LinearMap.ext; intro x; apply Subtype.ext
    change (Rc ^ (Q.chi.order + 2)) x.1 = x.1
    rw [show Rc ^ (Q.chi.order + 2) = 1 from rotation_period Q]; rfl
  have hfin : Module.finrank ℂ (LinearMap.ker (R - η • LinearMap.id)) = Module.finrank ℂ (eigC Q η) := by
    have : (LinearMap.ker (R - η • LinearMap.id)).map H.subtype = eigC Q η := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_ker, eigC, Submodule.mem_inf]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, congrArg Subtype.val hx⟩
      · rintro ⟨hz, hx⟩
        exact ⟨⟨z, hz⟩, Subtype.ext hx, rfl⟩
    rw [← this]
    exact (Submodule.finrank_map_subtype_eq _ _).symm
  have := eig_dim R (Q.chi.order + 2) (by omega) hper _ htr η hη
  rw [hfin, hrank] at this
  exact this

end K5

theorem rotmod : ROTMOD := by
  intro Q hn
  have hdvd : ((Q.chi.order : ℤ) + 2) ∣ ((Q.chi.order : ℤ) + 1) ^ Fintype.card Q.B - (-1) ^ Fintype.card Q.B := by
    have := sub_dvd_pow_sub_pow ((Q.chi.order : ℤ) + 1) (-1) (Fintype.card Q.B)
    have e : (Q.chi.order : ℤ) + 1 - (-1) = Q.chi.order + 2 := by ring
    rwa [e] at this
  have ha : ((Q.chi.order : ℤ) + 2) * aR Q = ((Q.chi.order : ℤ) + 1) ^ Fintype.card Q.B - (-1) ^ Fintype.card Q.B :=
    Int.mul_ediv_cancel' hdvd
  have hpos : ((Q.chi.order : ℤ) + 2) ≠ 0 := by positivity
  have he1 : (Module.finrank ℂ (eigC Q 1) : ℤ) = aR Q + (-1) ^ Fintype.card Q.B := by
    have h := K5.main Q hn 1 (one_pow _)
    have h' : ((Q.chi.order : ℤ) + 2) * (Module.finrank ℂ (eigC Q 1) : ℤ) =
        ((Q.chi.order : ℤ) + 1) ^ Fintype.card Q.B + (-1) ^ Fintype.card Q.B * ((Q.chi.order : ℤ) + 1) := by
      have : ((((Q.chi.order : ℤ) + 2) * (Module.finrank ℂ (eigC Q 1) : ℤ) : ℤ) : ℂ) =
        ((((Q.chi.order : ℤ) + 1) ^ Fintype.card Q.B + (-1) ^ Fintype.card Q.B * ((Q.chi.order : ℤ) + 1) : ℤ) : ℂ) := by
        push_cast
        push_cast at h
        rw [h]
        simp only [inv_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
        push_cast
        ring
      exact_mod_cast this
    apply mul_left_cancel₀ hpos
    linear_combination h' - ha
  have he2 : ∀ η : ℂ, η ^ (Q.chi.order + 2) = 1 → η ≠ 1 → (Module.finrank ℂ (eigC Q η) : ℤ) = aR Q := by
    intro η hη h1
    have h := K5.main Q hn η hη
    rw [K5.geom _ η hη h1] at h
    apply mul_left_cancel₀ hpos
    rw [ha]
    have : ((((Q.chi.order : ℤ) + 2) * (Module.finrank ℂ (eigC Q η) : ℤ) : ℤ) : ℂ) =
        ((((Q.chi.order : ℤ) + 1) ^ Fintype.card Q.B - (-1) ^ Fintype.card Q.B : ℤ) : ℂ) := by
      push_cast
      push_cast at h
      rw [h]; ring
    exact_mod_cast this
  have hU : P7P57C.Uall Q = eigC Q ((-1) ^ (Fintype.card Q.B + 1)) := rfl
  refine ⟨ha, he1, he2, hU, ?_, ?_, ?_, ?_⟩
  · intro ho
    rw [hU, ho.add_one.neg_one_pow, he1, ho.neg_one_pow]; ring
  · intro ho hh
    rw [hU, ho.add_one.neg_one_pow]
    exact he2 _ ((hh.add even_two : Even (Q.chi.order + 2)).neg_one_pow) (by norm_num)
  · intro hh
    have hev := P6ODDN.unitProof_P6ODDN Q hh
    rw [hU, hev.add_one.neg_one_pow]
    have : eigC Q (-1) = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨-, hz⟩
      have hz1 : P7P57C.pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi) z = (-1 : ℂ) • z := by
        simpa [LinearMap.mem_ker, sub_eq_zero, add_eq_zero_iff_eq_neg] using hz
      have hp (k : ℕ) : (P7P57C.pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi) ^ k) z = ((-1 : ℂ) ^ k) • z := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hz1, smul_smul, pow_succ]
      have h2 := hp (Q.chi.order + 2)
      rw [K5.period Q,
        (hh.add_even even_two : Odd (Q.chi.order + 2)).neg_one_pow] at h2
      have h3 : z = -z := by simpa using h2
      have : z = 0 := by
        funext i
        have := congrFun h3 i
        simp only [Pi.neg_apply] at this
        have h4 : (2 : ℂ) * z i = 0 := by linear_combination this
        simpa using h4
      simpa using this
    rw [this]; simp
  · rcases Nat.even_or_odd Q.chi.order with h | h
    · rcases Nat.even_or_odd (Fintype.card Q.B) with h' | h'
      · exact Or.inr (Or.inl ⟨h', h⟩)
      · exact Or.inl h'
    · exact Or.inr (Or.inr h)
end

/-! ### HO -/
section
open Finset F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace HO
open private noOddOrderOfBranch from Library.Steps.P4nzero

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (a : V)
include hc

theorem pred (v : V) (hv : v ≠ a) : ∃ u, G.Adj u v ∧ G.dist a v = G.dist a u + 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v a
  cases p with
  | nil => exact absurd rfl hv
  | cons h q =>
    rename_i u
    refine ⟨u, h.symm, ?_⟩
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
    have h1 := SimpleGraph.dist_le q
    rw [SimpleGraph.dist_comm] at h1
    have h2 := hc.dist_triangle (u := a) (v := u) (w := v)
    rw [(SimpleGraph.dist_eq_one_iff_adj).2 h.symm] at h2
    omega

theorem dinj (h1 : (G.neighborSet a).ncard ≤ 1) (h2 : ∀ v, (G.neighborSet v).ncard ≤ 2) (k : ℕ) :
    ∀ u v, G.dist a u = k → G.dist a v = k → u = v := by
  classical
  induction k with
  | zero =>
    intro u v hu hv
    rw [hc.dist_eq_zero_iff] at hu hv
    exact hu.symm.trans hv
  | succ k ih =>
    intro u v hu hv
    have ne : ∀ w, G.dist a w = k + 1 → w ≠ a := by
      rintro w hw rfl; rw [SimpleGraph.dist_self] at hw; omega
    obtain ⟨u', au, du⟩ := pred G hc a u (ne u hu)
    obtain ⟨v', av, dv⟩ := pred G hc a v (ne v hv)
    have e := ih u' v' (by omega) (by omega)
    subst e
    by_contra huv
    by_cases hx : u' = a
    · subst hx
      have : ({u, v} : Set V).ncard ≤ 1 := (Set.ncard_le_ncard (by
        rintro w (rfl | rfl); exacts [au, av]) (Set.toFinite _)).trans h1
      rw [Set.ncard_pair huv] at this; omega
    · obtain ⟨y, ay, dy⟩ := pred G hc a u' hx
      have hs : ({y, u, v} : Set V).ncard ≤ 2 := (Set.ncard_le_ncard (by
        rintro w (rfl | rfl | rfl); exacts [ay.symm, au, av]) (Set.toFinite _)).trans (h2 u')
      have hyu : y ≠ u := by rintro rfl; omega
      have hyv : y ≠ v := by rintro rfl; omega
      rw [Set.ncard_insert_of_notMem (by simp [hyu, hyv]), Set.ncard_pair huv] at hs
      omega

theorem down (j : ℕ) : ∀ v, j ≤ G.dist a v → ∃ u, G.dist a u = j := by
  intro v
  induction hd : G.dist a v generalizing v with
  | zero => intro h; exact ⟨v, by omega⟩
  | succ d ih =>
    intro h
    by_cases hj : j = d + 1
    · exact ⟨v, by omega⟩
    · obtain ⟨u, -, hu⟩ := pred G hc a v (by rintro rfl; rw [SimpleGraph.dist_self] at hd; omega)
      exact ih u (by omega) (by omega)

theorem path (h1 : (G.neighborSet a).ncard ≤ 1) (h2 : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ i j, G.Adj i j ↔ (e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val := by
  classical
  have inj : Function.Injective (G.dist a) := fun u v h => dinj G hc a h1 h2 _ u v h rfl
  have lt : ∀ v, G.dist a v < Fintype.card V := by
    intro v
    have : Finset.range (G.dist a v + 1) ⊆ Finset.univ.image (G.dist a) := by
      intro j hj
      obtain ⟨u, hu⟩ := down G hc a j v (by simpa [Nat.lt_succ_iff] using hj)
      exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, hu⟩
    have h := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ] at h
    omega
  let f : V → Fin (Fintype.card V) := fun v => ⟨G.dist a v, lt v⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun u v h => inj (congrArg Fin.val h), by simp⟩
  have back : ∀ i j, G.dist a i + 1 = G.dist a j → G.Adj i j := by
    intro i j h
    obtain ⟨u, au, du⟩ := pred G hc a j (by rintro rfl; rw [SimpleGraph.dist_self] at h; omega)
    rwa [inj (show G.dist a u = G.dist a i by omega)] at au
  refine ⟨Equiv.ofBijective f hf, fun i j => ?_⟩
  change _ ↔ G.dist a i + 1 = G.dist a j ∨ G.dist a j + 1 = G.dist a i
  constructor
  · intro h
    have t1 := hc.dist_triangle (u := a) (v := i) (w := j)
    have t2 := hc.dist_triangle (u := a) (v := j) (w := i)
    rw [(SimpleGraph.dist_eq_one_iff_adj).2 h] at t1
    rw [(SimpleGraph.dist_eq_one_iff_adj).2 h.symm] at t2
    have : G.dist a i ≠ G.dist a j := fun e => h.ne (inj e)
    omega
  · rintro (h | h)
    · exact back i j h
    · exact (back j i h).symm
end

theorem cos3 (m : ℕ) (h : 3 ≤ m) : 1 / 2 ≤ Real.cos (Real.pi / m) := by
  rw [← Real.cos_pi_div_three]
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast h
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · exact div_le_self Real.pi_pos.le (by norm_num)
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm

theorem cos5 (m : ℕ) (h : 5 ≤ m) : 4 / 5 ≤ Real.cos (Real.pi / m) := by
  have h5 : 4 / 5 ≤ Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]
    have : (2.2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  refine h5.trans ?_
  have hm : (5 : ℝ) ≤ m := by exact_mod_cast h
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · exact div_le_self Real.pi_pos.le (by norm_num)
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm

theorem cos2 (m : ℕ) (h : 2 ≤ m) : 0 ≤ Real.cos (Real.pi / m) := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · have : 0 ≤ Real.pi / m := by positivity
    have := Real.pi_pos
    linarith
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm

/-- no chain with the labels `3, p, 3`, `p ≥ 5` -/
theorem chain (Q : CoxFactor) (k i j l : Q.B) (h : [k, i, j, l].Nodup) (h1 : 3 ≤ Q.M k i) (h2 : 5 ≤ Q.M i j) (h3 : 3 ≤ Q.M j l) : False := by
  have two : ∀ x y : Q.B, x ≠ y → 2 ≤ Q.M x y := by
    intro x y hxy
    have := Q.M.off_diagonal x y hxy
    have := F16.Glue.coxeterMatrix_ne_zero Q.cs x y
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at h
  obtain ⟨⟨ki, kj, kl⟩, ⟨ij, il⟩, jl⟩ := h
  let β := F16.CoxeterMatrix.geometricForm Q.M
  let α : Q.B → Q.B →₀ ℝ := fun x => simpleRoot x
  have hb : ∀ x y, β (α x) (α y) = -Real.cos (Real.pi / Q.M x y) := fun x y => F16.Glue.geometricForm_simpleRoot_simpleRoot x y
  have hs : ∀ x, β (α x) (α x) = 1 := fun x => F16.Glue.geometricForm_simpleRoot_self x
  have hsy : ∀ x y, β (α x) (α y) = β (α y) (α x) := fun x y => F16.Glue.geometricForm_comm _ _
  let v : Q.B →₀ ℝ := α k + (2 : ℝ) • α i + (2 : ℝ) • α j + α l
  have hv : v ≠ 0 := by
    intro h0
    have := congrArg (fun f : Q.B →₀ ℝ => f k) h0
    simp [v, α, simpleRoot, Finsupp.single_apply, Ne.symm ki, Ne.symm kj, Ne.symm kl] at this
  have hpos : 0 < β v v := F16.Glue.geometricForm_pos Q.cs v hv
  have e : β v v = 10 + 2 * (2 * β (α k) (α i) + 2 * β (α k) (α j) + β (α k) (α l) + 4 * β (α i) (α j) + 2 * β (α i) (α l) + 2 * β (α j) (α l)) := by
    simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs]
    rw [hsy i k, hsy j k, hsy l k, hsy j i, hsy l i, hsy l j]
    ring
  rw [e, hb, hb, hb, hb, hb, hb] at hpos
  have a1 := cos3 _ h1
  have a2 := cos5 _ h2
  have a3 := cos3 _ h3
  have a4 := cos2 _ (two k j kj)
  have a5 := cos2 _ (two k l kl)
  have a6 := cos2 _ (two i l il)
  linarith

/-- the character of `W` that a map constant along the odd labels gives, and its value at the opposed node -/
theorem charOpp (Q : CoxFactor) (p : Q.B → Prop) (hp : ∀ i j, Odd (Q.M i j) → (p i ↔ p j)) (i : Q.B) :
    p (F9.opp Q.cs Set.univ i) ↔ p i := by
  classical
  let f (i : Q.B) : ℤˣ := if p i then -1 else 1
  have hf : Q.M.IsLiftable f := by
    intro i j
    rcases Nat.even_or_odd (Q.M i j) with he | ho
    · obtain ⟨k, hk⟩ := he
      rw [hk, ← two_mul, pow_mul]
      by_cases hi : p i <;> by_cases hj : p j <;> simp [f, hi, hj]
    · have h := hp i j ho
      by_cases hi : p i <;> simp [f, hi, ← h]
  let ψ : Q.G →* ℤˣ := Q.cs.lift ⟨f, hf⟩
  have hs (j : Q.B) : ψ (Q.cs.simple j) = f j := Q.cs.lift_apply_simple hf j
  have hsq : F9.longest Q.cs Set.univ * F9.longest Q.cs Set.univ = 1 := F9.Glue.longest_mul_self Q.cs
  have h : f (F9.opp Q.cs Set.univ i) = f i := by
    rw [← hs, ← (F9.Glue.opp_univ_spec Q.cs).2.1, map_mul, map_mul, mul_right_comm, ← map_mul, hsq, map_one, one_mul, hs]
  by_cases h1 : p (F9.opp Q.cs Set.univ i) <;> by_cases h2 : p i <;> simp [f, h1, h2] at h ⊢

theorem hodd : HODD := by
  classical
  intro Q ho
  obtain ⟨hinv, -, hM⟩ := F9.Glue.opp_univ_spec Q.cs
  have hfix : ∀ i, F9.opp Q.cs Set.univ i ≠ i := (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.1 ho
  have hev : Even (Fintype.card Q.B) := P6ODDN.unitProof_P6ODDN Q ho
  set δ := F9.opp Q.cs Set.univ with hδ
  have hD := (D1.unitProof_D1 Q.B Q.G Q.M Q.cs Q.irr).1
  have htree := hD.1
  have hdeg : ∀ b, ¬ D1.IsBranch Q.M b := fun b hb => noOddOrderOfBranch Q ho hb
  unfold D1.IsBranch at hdeg
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph Q.B, G = F26.coxeterGraph Q.M := ⟨_, rfl⟩
  rw [← hG] at htree
  simp only [← hG] at hdeg
  have hadj : ∀ i j, G.Adj i j ↔ i ≠ j ∧ Q.M i j ≠ 2 := fun i j => by rw [hG]; exact F8.PD.coxeterGraph_adj_iff
  have h0 := F16.Glue.coxeterMatrix_ne_zero Q.cs
  have hc : G.Connected := htree.1
  have hne : Nonempty Q.B := hc.nonempty
  have hcard : 2 ≤ Fintype.card Q.B := by
    have := Fintype.card_pos (α := Q.B); obtain ⟨r, hr⟩ := hev; omega
  by_cases H : ∃ i j, G.Adj i j ∧ Q.M i j ≠ 3
  · right
    obtain ⟨i, j, hij, h3⟩ := H
    obtain ⟨nij, h2⟩ := (hadj i j).1 hij
    have hsw : δ i = j ∧ δ j = i := by
      rcases F69.TV.heavy_unique Q nij (hinv.injective.ne nij) ⟨h2, h3⟩ (by rw [hM]; exact ⟨h2, h3⟩) with ⟨h, -⟩ | ⟨h, h'⟩
      · exact absurd h.symm (hfix i)
      · exact ⟨h'.symm, h.symm⟩
    have hodd : Odd (Q.M i j) := by
      by_contra hn
      have hbr : G.IsBridge s(i, j) := SimpleGraph.isAcyclic_iff_forall_edge_isBridge.1 htree.2 (by exact hij)
      have hb := (SimpleGraph.isBridge_iff.1 hbr)
      have := charOpp Q (fun x => (G.deleteEdges {s(i, j)}).Reachable i x) (by
        intro x y hxy
        by_cases e : x = y
        · rw [e]
        have hA : (G.deleteEdges {s(i, j)}).Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨(hadj x y).2 ⟨e, fun h => by rw [h] at hxy; exact absurd hxy (by decide)⟩, ?_⟩
          intro h
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hn hxy
          · rw [Q.M.symmetric] at hxy; exact hn hxy
        exact ⟨fun h => h.trans hA.reachable, fun h => h.trans hA.symm.reachable⟩) i
      rw [← hδ, hsw.1] at this
      exact hb (this.2 (SimpleGraph.Reachable.refl _))
    have h1 := Q.M.off_diagonal i j nij
    have h5 : 5 ≤ Q.M i j := by
      have := h0 i j
      obtain ⟨r, hr⟩ := hodd; omega
    have key : ∀ x y, δ x = y → δ y = x → 5 ≤ Q.M x y → ∀ k, G.Adj x k → k = y := by
      intro x y e1 e2 hxy k hk
      by_contra hky
      have three : ∀ u v, G.Adj u v → 3 ≤ Q.M u v := by
        intro u v h
        have a1 := Q.M.off_diagonal u v h.ne
        have a2 := ((hadj u v).1 h).2
        have a3 := h0 u v
        omega
      have hk' : G.Adj y (δ k) := by
        rw [hadj] at hk ⊢
        rw [← e1, hM]
        exact ⟨hinv.injective.ne hk.1, hk.2⟩
      have hxyne : x ≠ y := by rintro rfl; exact hfix _ e1
      refine chain Q k x y (δ k) ?_ (three _ _ hk.symm) hxy (three _ _ hk')
      have n1 : k ≠ δ k := (hfix k).symm
      have n2 : x ≠ δ k := by
        intro h; apply hky; rw [← hinv k, ← h, e1]
      simp [hk.ne', hky, n1, hxyne, n2, hk'.ne]
    have all : ∀ x, x = i ∨ x = j := by
      intro x
      by_contra hx
      obtain ⟨p⟩ := hc.preconnected i x
      obtain ⟨d, -, d1, d2⟩ := p.exists_boundary_dart {i, j} (by simp) (by simpa using hx)
      have ha := d.adj
      rcases d1 with h | h
      · rw [h] at ha
        exact d2 (Or.inr (key i j hsw.1 hsw.2 h5 _ ha))
      · rw [h] at ha
        exact d2 (Or.inl (key j i hsw.2 hsw.1 (by rw [Q.M.symmetric]; exact h5) _ ha))
    refine ⟨?_, Q.M i j, hodd, by omega, ?_⟩
    · have : (Finset.univ : Finset Q.B) = {i, j} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact all x
      rw [← Finset.card_univ, this, Finset.card_pair nij]
    · intro x y hxy
      rcases all x with rfl | rfl <;> rcases all y with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact Q.M.symmetric _ _
      · exact absurd rfl hxy
  · left
    push Not at H
    refine ⟨hev, ?_⟩
    have : Nontrivial Q.B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have : DecidableRel G.Adj := Classical.decRel _
    obtain ⟨a, ha⟩ := htree.exists_vert_degree_one_of_nontrivial
    obtain ⟨e, he⟩ := path G hc a (by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at ha
      exact ha.le) (fun v => by have := hdeg v; omega)
    refine ⟨e, fun i j => ?_⟩
    change _ = if e i = e j then 1 else (if (e j : ℕ) + 1 = e i ∨ (e i : ℕ) + 1 = e j then 3 else 2)
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact Q.M.diagonal i
    · rw [ite_eq_right (fun h => hij (e.injective h))]
      by_cases h : G.Adj i j
      · rw [ite_eq_left ((he i j).1 h).symm]; exact H i j h
      · rw [ite_eq_right (fun h' => h ((he i j).2 h'.symm))]
        by_contra h2; exact h ((hadj i j).2 ⟨hij, h2⟩)

end HO
end

section
open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace D4
noncomputable abbrev al {Q : CoxFactor} (e : Q.B ≃ Fin 4) (i : Fin 4) : Q.B →₀ ℝ := simpleRoot (e.symm i)

def c (i j : Fin 4) : ℝ := if d4 i j = 1 then 2 else if d4 i j = 3 then -1 else 0

theorem form_c (Q : CoxFactor) (e : Q.B ≃ Fin 4) (he : ∀ i j, Q.M i j = d4 (e i) (e j)) (i j : Fin 4) :
    F16.CoxeterMatrix.geometricForm Q.M (al e i) (al e j) = c i j / 2 := by
  have h : Q.M (e.symm i) (e.symm j) = d4 i j := by rw [he]; simp
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h]
  have h3 : d4 i j = 1 ∨ d4 i j = 2 ∨ d4 i j = 3 := by clear h; fin_cases i <;> fin_cases j <;> simp [d4]
  unfold c
  rcases h3 with h | h | h <;> rw [h] <;> norm_num

theorem tab (Q : CoxFactor) (e : Q.B ≃ Fin 4) (he : ∀ i j, Q.M i j = d4 (e i) (e j)) (i j : Fin 4) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple (e.symm i)) (al e j) = al e j - c i j • al e i := by
  have := F16.Glue.geometricRepresentation_simple_apply Q.cs (e.symm i) (al e j)
  rw [form_c Q e he] at this
  rw [show F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple (e.symm i)) (al e j) = _ from this]
  congr 2; ring

noncomputable def lt {Q : CoxFactor} (e : Q.B ≃ Fin 4) : Fin 4 → (Q.B →₀ ℝ) :=
  ![al e 0 + al e 1 + (1 / 2 : ℝ) • (al e 2 + al e 3), al e 1 + (1 / 2 : ℝ) • (al e 2 + al e 3), (1 / 2 : ℝ) • (al e 2 + al e 3),
    (1 / 2 : ℝ) • (al e 3 - al e 2)]

noncomputable def w0 (Q : CoxFactor) (e : Q.B ≃ Fin 4) : Q.G :=
  Q.cs.simple (e.symm 2) * (Q.cs.simple (e.symm 0) * (Q.cs.simple (e.symm 1) * (Q.cs.simple (e.symm 3) *
    (Q.cs.simple (e.symm 2) * Q.cs.simple (e.symm 1)))))

set_option maxHeartbeats 2000000 in
theorem main : D4EX := by
  intro Q e he
  have rm := F16.Glue.geometricRepresentation_mul_apply Q.cs
  refine ⟨lt e, ⟨?_, ?_, ?_, ?_⟩, ?_, w0 Q e, ?_⟩
  · simp only [lt, al, Matrix.cons_val]; module
  · simp only [lt, al, Matrix.cons_val]; module
  · simp only [lt, al, Matrix.cons_val]; module
  · simp only [lt, al, Matrix.cons_val]; module
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [lt, form_c Q e he, c, d4, -one_div] <;> norm_num
  have h0 : F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e) (lt e 0) = lt e 1 := by
    simp only [lt, w0, rm, map_add, map_sub, map_smul, map_neg, tab Q e he, Matrix.cons_val]
    norm_num [c, d4]
    try module
  have h1 : F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e) (lt e 1) = - lt e 0 := by
    simp only [lt, w0, rm, map_add, map_sub, map_smul, map_neg, tab Q e he, Matrix.cons_val]
    norm_num [c, d4]
    try module
  have h2 : F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e) (lt e 2) = lt e 3 := by
    simp only [lt, w0, rm, map_add, map_sub, map_smul, map_neg, tab Q e he, Matrix.cons_val]
    norm_num [c, d4]
    try module
  have h3 : F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e) (lt e 3) = - lt e 2 := by
    simp only [lt, w0, rm, map_add, map_sub, map_smul, map_neg, tab Q e he, Matrix.cons_val]
    norm_num [c, d4]
    try module
  have hl : ∀ i, F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e * w0 Q e) (lt e i) = - lt e i := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, rm, h0, h1]
    · simp only [Fin.mk_one, rm, h1, map_neg, h0]
    · simp only [Fin.reduceFinMk, rm, h2, h3]
    · simp only [Fin.reduceFinMk, rm, h3, map_neg, h2]
  have hs : ∀ x, F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e * w0 Q e) x = -x := by
    have : F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e * w0 Q e) = -LinearMap.id := by
      apply Finsupp.lhom_ext'
      intro b
      apply LinearMap.ext_ring
      change F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e * w0 Q e) (simpleRoot b) = -simpleRoot b
      obtain ⟨k, rfl⟩ := e.symm.surjective b
      have l0 : simpleRoot (e.symm 0) = lt e 0 - lt e 1 := by simp only [lt, al, Matrix.cons_val]; module
      have l1 : simpleRoot (e.symm 1) = lt e 1 - lt e 2 := by simp only [lt, al, Matrix.cons_val]; module
      have l2 : simpleRoot (e.symm 2) = lt e 2 - lt e 3 := by simp only [lt, al, Matrix.cons_val]; module
      have l3 : simpleRoot (e.symm 3) = lt e 2 + lt e 3 := by simp only [lt, al, Matrix.cons_val]; module
      fin_cases k
      · simp only [Fin.zero_eta, l0, map_sub, hl]; module
      · simp only [Fin.mk_one, l1, map_sub, hl]; module
      · simp only [Fin.reduceFinMk, l2, map_sub, hl]; module
      · simp only [Fin.reduceFinMk, l3, map_add, hl]; module
    intro x; rw [this]; rfl
  have half : ∀ x : Q.B →₀ ℝ, x = -x → x = 0 := by
    intro x h
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; simp
    simpa using this
  have hf : ∀ x, (F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e) x = x ∨
      F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e) x = -x) → x = 0 := by
    intro x hx
    apply half
    have := hs x
    rw [rm] at this
    rcases hx with h | h
    · rw [h, h] at this; exact this
    · rw [h, map_neg, h, neg_neg] at this; exact this
  have hB : Fintype.card Q.B = 4 := by rw [Fintype.card_congr e]; rfl
  have hk : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e * w0 Q e) - 1)) = 0 := by
    have : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e * w0 Q e) - 1) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      apply half
      have : F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q e * w0 Q e) x = x := by simpa [sub_eq_zero] using hx
      rw [hs] at this; exact this.symm
    rw [this]; simp
  obtain ⟨hK, ⟨hsz1, hsz2, hsz⟩, ⟨htw, hrl⟩, hco, hbw, -⟩ := P7T53.unitProof_P7T53 Q (w0 Q e)
  have hr4 : PRINTBR.reflLen Q.cs (w0 Q e * w0 Q e) = 4 := by rw [hk, hB] at hrl; omega
  have hnn : ∀ F, 0 ≤ RHOP.twoR Q F (w0 Q e) ∧ RHOP.twoR Q F (w0 Q e) = 2 * RHOP.sizeJ Q F - 4 - RHOP.corrJ Q F (w0 Q e) := by
    intro F
    obtain ⟨-, hcm, hA, -, -⟩ := hK F
    have hne : (Kfw Q.cs Q.chi F (w0 Q e)).Nonempty := ⟨∅, hcm.1.1⟩
    obtain ⟨A, hA1, hA2⟩ := (Kfw Q.cs Q.chi F (w0 Q e)).exists_max_image Finset.card hne
    have h := hA A hA1 (fun A' hA' hs => (Finset.eq_of_subset_of_card_le hs (hA2 A' hA')).symm)
    rw [hr4] at h
    have h' : RHOP.twoR Q F (w0 Q e) = 2 * (A.card : ℤ) := by rw [h.2]; rfl
    refine ⟨by rw [h']; positivity, by rw [h', h.1]; push_cast; ring⟩
  have hz : ∀ F, RHOP.twoR Q F (w0 Q e) = 0 := by
    rw [hk] at htw
    have a := (hnn .S).1
    have b := (hnn .SR).1
    intro F; cases F <;> omega
  have hsize : ∀ F, (∀ j, HXRF.InJ Q F j ↔ e j = 1) → RHOP.sizeJ Q F = 1 := by
    intro F h
    classical
    have : (Finset.univ.filter fun j => HXRF.InJ Q F j) = {e.symm 1} := by
      ext j; simp [h, Equiv.eq_symm_apply]
    have h2 := (congrArg Finset.card this).trans (Finset.card_singleton _)
    unfold RHOP.sizeJ
    have h3 : ((Finset.univ.filter fun j => HXRF.InJ Q F j).card : ℤ) = 1 := by rw [h2]; rfl
    convert h3
  have hsize' : ∀ F, (∀ j, HXRF.InJ Q F j ↔ e j ≠ 1) → RHOP.sizeJ Q F = 3 := by
    intro F h
    classical
    have : (Finset.univ.filter fun j => HXRF.InJ Q F j) = Finset.univ.erase (e.symm 1) := by
      ext j; simp [h, Equiv.eq_symm_apply]
    have hc : ((Finset.univ : Finset Q.B).erase (e.symm 1)).card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hB]
    have h2 := (congrArg Finset.card this).trans hc
    unfold RHOP.sizeJ
    have h3 : ((Finset.univ.filter fun j => HXRF.InJ Q F j).card : ℤ) = 3 := by rw [h2]; rfl
    convert h3
  have hs1 : RHOP.sizeJ Q .S = 1 ∨ RHOP.sizeJ Q .S = 3 := by
    have hne : ∀ j, e j ≠ 1 → Q.chi.colour j ≠ Q.chi.colour (e.symm 1) := by
      intro j hj hcol
      have h2 := F16.Glue.coxeterMatrix_eq_two_of_colour_eq Q.chi (by rintro rfl; simp at hj) hcol
      rw [he, Equiv.apply_symm_apply] at h2
      generalize e j = k at h2 hj
      fin_cases k <;> simp [d4] at h2 hj
    cases hb : Q.chi.colour (e.symm 1) with
    | false =>
      left; apply hsize
      intro j
      change Q.chi.colour j = false ↔ _
      constructor
      · intro h; by_contra hj; exact hne j hj (h.trans hb.symm)
      · intro h; rw [← hb, ← h, Equiv.symm_apply_apply]
    | true =>
      right; apply hsize'
      intro j
      change Q.chi.colour j = false ↔ _
      constructor
      · rintro h h1; rw [← h1, Equiv.symm_apply_apply, h] at hb; cases hb
      · intro h; have := hne j h; rw [hb] at this; simpa using this
  refine ⟨h0, h1, h2, h3, hs, hf, hr4, ?_, ?_, ?_⟩
  · intro r _ x hx
    rw [hf x hx, map_zero]
  · have a := hnn .S
    rw [hz] at a
    have hc0 : RHOP.corrJ Q .S (w0 Q e) ≠ 0 := by rcases hs1 with h | h <;> rw [h] at a <;> omega
    have : RHOP.bw Q (w0 Q e) ≠ 0 := by
      intro h; apply hc0; unfold RHOP.corrJ; rw [h]; simp
    omega
  · intro F F' hF hF'
    have a := hnn F
    have b := hnn F'
    have a1 := hsize F hF
    have b1 := hsize' F' hF'
    rw [hz, a1] at a
    rw [hz, b1] at b
    refine ⟨a1, b1, by omega, by omega, hz F, hz F', by rw [a1, hr4]; norm_num, by rw [b1, hr4]; norm_num, hk⟩

end D4
end

/-! ### ME -/
section
open Finset F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem ME.meas : MEAS := by
  intro Q Y h1 hY w hw
  obtain ⟨-, ho, he⟩ := CAP63.unitProof_CAP63 Q Y h1 hY w hw
  have e : ∀ d, CAP63.lamY Q d w Y = (fixOn Q d w Y : ℤ) - 1 := fun d => rfl
  simp only [e] at ho he
  constructor
  · intro h; rcases he h with h | h <;> omega
  · intro h; have := ho h; omega
end

/-! ### SX -/
section
open Finset F1 F16 FUSS P1OF
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

namespace SX

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem ex (hirr : IsIrreducible M) (χ : Bicolouring cs) {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) : ∃ n, InSlice χ (n + 1) b := by
  obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists χ hirr true hb
  exact ⟨n, (HXP1L41Aux.inSlice_succ χ n b).2 ⟨hn, hl⟩⟩

theorem val (hirr : IsIrreducible M) (χ : Bicolouring cs) {b : B →₀ ℝ} {s : ℕ} (h : InSlice χ s b) : sliceOf χ b = s := by
  cases s with
  | zero => exact absurd h.1 (by omega)
  | succ n =>
    obtain ⟨h1, h2⟩ := (HXP1L41Aux.inSlice_succ χ n b).1 h
    exact HXP1L41Aux.slice_value χ hirr h1 h2

theorem slices : SLICES := by
  intro B W _ _ M _ _ cs hirr χ
  refine ⟨fun b hb => ?_, fun m => ⟨fun b hb s k h => ?_, fun i hi => ?_, fun j hj => ?_⟩, fun b hb ho => ?_, fun b hb => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := ex hirr χ hb
    exact ⟨n + 1, hn, fun s hs => (val hirr χ hs).symm.trans (val hirr χ hn)⟩
  · rw [HXP1L41Aux.pos_pos χ m hb.2, val hirr χ h]
  · rw [HXP1L41Aux.pos_neg, hi]; rfl
  · rw [HXP1L41Aux.pos_neg, hj]; rfl
  · have ho' : HXP1L41Aux.Ordinary χ true b := by rintro ⟨i, hi, h⟩; exact ho i hi h
    obtain ⟨h1, h2⟩ := HXP1L41Aux.class_ordinary χ hb ho'
    refine ⟨h1, fun j hj h => h2 ⟨j, hj, h⟩, fun s hs => ?_⟩
    have e : sliceOf χ b = sliceOf (P1T51B.swapC χ) (CoxeterSystem.geometricRepresentation cs (χ.prod true) b) + 1 :=
      HXP1L41Aux.ordinary_slice χ hirr hb (by rintro ⟨i, hi, h⟩; exact ho i hi h)
    obtain ⟨n, hn⟩ := ex hirr (P1T51B.swapC χ) h1
    have e2 := val hirr _ hn
    have e3 := val hirr χ hs
    rw [e2, e3] at e
    subst e
    exact ⟨by omega, hn⟩
  · by_contra ho
    have ho' : HXP1L41Aux.Ordinary χ true b := ho
    obtain ⟨h1, h2⟩ := HXP1L41Aux.class_ordinary χ hb ho'
    have e : sliceOf χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) b) =
        sliceOf (P1T51B.swapC χ) (CoxeterSystem.geometricRepresentation cs (χ.prod true) (CoxeterSystem.geometricRepresentation cs (χ.prod true) b)) + 1 :=
      HXP1L41Aux.ordinary_slice χ hirr h1 h2
    have ec : CoxeterSystem.geometricRepresentation cs (χ.prod true) (CoxeterSystem.geometricRepresentation cs (χ.prod true) b) = b :=
      HXP1L41Aux.cancel_class χ true b
    rw [ec, val hirr _ h] at e
    obtain ⟨n, hn⟩ := ex hirr χ h1
    rw [val hirr χ hn] at e
    have := hn.2.1
    omega
  · rintro ⟨j, hj, rfl⟩
    have h0 : 0 < χ.order := orderOf_pos _
    have hs : (P1T51B.swapC χ).colour j = !true := by simp [P1T51B.swapC, hj]
    have h := HXP1L41Aux.layer_last (P1T51B.swapC χ) hirr true j hs
    have so : (P1T51B.swapC χ).order = χ.order := HXP1L41Aux.swap_order χ
    rw [so] at h
    have h2 := (HXP1L41Aux.inSlice_succ (P1T51B.swapC χ) (χ.order - 1) (simpleRoot j)).2 ⟨by rw [so]; omega, h⟩
    rwa [Nat.sub_add_cancel h0] at h2

theorem xsum : XSUM := by
  intro Q he w
  have h := (EULS.unitProof_EULS Q w).1
  have r := (P7CELC.unitProof_P7CELC Q he w).2.1
  rw [r Refl.S, r Refl.SR] at h
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · rw [hn.neg_one_pow] at h; omega
  · rw [hn.neg_one_pow] at h; omega

end SX
end

section
open Finset F1 F16 F18
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

namespace A3
open HXP7Q61CAux

def C4 : Finset Code := {![3, 2, 1], ![-1, 2, 1], ![-1, -2, 1], ![-1, -2, -3]}
def C3 : Finset Code := {![1, 2, 1], ![1, 0, 1], ![1, 0, -1]}

theorem cl4 : ∀ k : Fin 3, ∀ c ∈ C4, ∃ c' ∈ C4, rf k c = c' ∨ rf k c = -c' := by decide
theorem cl3 : ∀ k : Fin 3, ∀ c ∈ C3, ∃ c' ∈ C3, rf k c = c' ∨ rf k c = -c' := by decide
theorem con4 : ∀ c ∈ C4, ∃ l ∈ [[], [0], [1, 0], [2, 1, 0]], l.foldr rf ![3, 2, 1] = c := by decide
theorem con3 : ∀ c ∈ C3, ∃ l ∈ [[], [1], [2, 1]], l.foldr rf ![1, 2, 1] = c := by decide
theorem sep : ∀ c ∈ C4 ∪ C3, ∀ d ∈ C4 ∪ C3, (∀ i j : Fin 3, c i * d j = c j * d i) → c = d := by decide
theorem disj : ∀ c ∈ C4, c ∉ C3 := by decide
theorem lab43 : ∀ b : Bool, ∀ v ∈ labs, (∃ c ∈ C4, ptc b v = c ∨ ptc b v = -c) ∨ ∃ c ∈ C3, ptc b v = 2 • c ∨ ptc b v = -(2 • c) := by decide
theorem hit : ∀ b : Bool, (∃ c ∈ C4, ptc b (sr 0) = c ∨ ptc b (sr 0) = -c) ∧ ∃ c ∈ C3, ptc b (sr 1) = 2 • c ∨ ptc b (sr 1) = -(2 • c) := by decide
theorem nocomp : ∀ b : Bool, ∀ v ∈ labs, ∀ w ∈ labs, v ≠ w → (∃ c ∈ C3, ptc b v = 2 • c ∨ ptc b v = -(2 • c)) →
    (∃ c ∈ C3, ptc b w = 2 • c ∨ ptc b w = -(2 • c)) → ∀ k : Fin 6, ∀ i : Fin 3, (rotc b)^[k.val] v = -sr i → ((rotc b)^[k.val] w) i ≠ 0 := by
  decide +kernel

variable (Q : CoxFactor) (e : Q.B ≃ Fin 3)

noncomputable def Ln (v : Code) : Submodule ℝ (Q.B →₀ ℝ) := Submodule.span ℝ {dec Q e v}

theorem Ln_neg (v : Code) : Ln Q e (-v) = Ln Q e v := by
  unfold Ln; rw [dec_neg, ← Set.neg_singleton, Submodule.span_neg]

theorem Ln_two (v : Code) : Ln Q e (2 • v) = Ln Q e v := by
  unfold Ln
  have h : dec Q e (2 • v) = (2 : ℝ) • dec Q e v := by ext i; simp [dec_apply]
  rw [h]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ two_ne_zero) _

theorem Ln_inj {c d : Code} (hc : c ∈ C4 ∪ C3) (hd : d ∈ C4 ∪ C3) (h : Ln Q e c = Ln Q e d) : c = d := by
  refine sep c hc d hd fun i j => ?_
  have h1 : dec Q e c ∈ Ln Q e d := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  have g : ∀ k : Fin 3, (c k : ℝ) = r * d k := by
    intro k
    have := DFunLike.congr_fun hr (e.symm k)
    simp only [Finsupp.smul_apply, dec_apply, Equiv.apply_symm_apply, smul_eq_mul] at this
    exact this.symm
  have : (c i : ℝ) * d j = c j * d i := by rw [g i, g j]; ring
  exact_mod_cast this

variable (hM : ∀ i j, Q.M (e.symm i) (e.symm j) = _root_.CoxeterMatrix.A 3 i j)

include hM in
theorem Ln_rf (k : Fin 3) (v : Code) :
    (Ln Q e v).map (CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple (e.symm k))) = Ln Q e (rf k v) := by
  unfold Ln; rw [Submodule.map_span, Set.image_singleton, rf_dec Q e hM]

theorem map_mul' (g g' : Q.G) (X : Submodule ℝ (Q.B →₀ ℝ)) : X.map (CoxeterSystem.geometricRepresentation Q.cs (g * g')) =
    (X.map (CoxeterSystem.geometricRepresentation Q.cs g')).map (CoxeterSystem.geometricRepresentation Q.cs g) := by
  rw [map_mul]; exact Submodule.map_comp _ _ X

theorem map_one' (X : Submodule ℝ (Q.B →₀ ℝ)) : X.map (CoxeterSystem.geometricRepresentation Q.cs 1) = X := by
  rw [map_one]; exact Submodule.map_id X

include hM in
theorem orb {C : Finset Code} {c₀ : Code} (h0 : c₀ ∈ C) (hcl : ∀ k : Fin 3, ∀ c ∈ C, ∃ c' ∈ C, rf k c = c' ∨ rf k c = -c')
    (hcon : ∀ c ∈ C, ∃ l : List (Fin 3), l.foldr rf c₀ = c) (X : Submodule ℝ (Q.B →₀ ℝ)) :
    (∃ g : Q.G, X = (Ln Q e c₀).map (CoxeterSystem.geometricRepresentation Q.cs g)) ↔ ∃ c ∈ C, X = Ln Q e c := by
  constructor
  · rintro ⟨g, rfl⟩
    have key : ∀ g : Q.G, ∀ c ∈ C, ∃ c' ∈ C, (Ln Q e c).map (CoxeterSystem.geometricRepresentation Q.cs g) = Ln Q e c' := by
      intro g
      induction g using Q.cs.simple_induction with
      | simple i =>
        intro c hc
        obtain ⟨k, rfl⟩ := e.symm.surjective i
        obtain ⟨c', hc', h | h⟩ := hcl k c hc
        · exact ⟨c', hc', by rw [Ln_rf Q e hM, h]⟩
        · exact ⟨c', hc', by rw [Ln_rf Q e hM, h, Ln_neg]⟩
      | one => intro c hc; exact ⟨c, hc, map_one' Q _⟩
      | mul a b ha hb =>
        intro c hc
        obtain ⟨c1, h1, e1⟩ := hb c hc
        obtain ⟨c2, h2, e2⟩ := ha c1 h1
        exact ⟨c2, h2, by rw [map_mul', e1, e2]⟩
    exact key g c₀ h0
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨l, rfl⟩ := hcon c hc
    clear hc
    induction l with
    | nil => exact ⟨1, (map_one' Q _).symm⟩
    | cons k l ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨Q.cs.simple (e.symm k) * g, by rw [map_mul', ← hg, Ln_rf Q e hM]; rfl⟩

theorem card {C : Finset Code} (hC : C ⊆ C4 ∪ C3) : {X | ∃ c ∈ C, X = Ln Q e c}.ncard = C.card := by
  have h : {X | ∃ c ∈ C, X = Ln Q e c} = Ln Q e '' (↑C : Set Code) := by ext X; simp [eq_comm]
  rw [h, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro c hc d hd hcd
  exact Ln_inj Q e (hC hc) (hC hd) hcd

include hM in
theorem line {v : Code} (hv : v ∈ labs) : Submodule.span ℝ {xv Q.chi (dec Q e v)} = Ln Q e (ptc (Q.chi.colour (e.symm 0)) v) := by
  rw [xv_code Q e hM hv]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) _

theorem a3lines : A3LINES := by
  intro Q e hM
  have hn : 2 ≤ Fintype.card Q.B := by rw [Fintype.card_congr e]; decide
  have o4 := orb Q e hM (C := C4) (c₀ := ![3, 2, 1]) (by decide) cl4 fun c hc => (con4 c hc).imp fun _ h => h.2
  have o3 := orb Q e hM (C := C3) (c₀ := ![1, 2, 1]) (by decide) cl3 fun c hc => (con3 c hc).imp fun _ h => h.2
  have hcode : ∀ v ∈ labs, (∃ c ∈ C3, Ln Q e (ptc (Q.chi.colour (e.symm 0)) v) = Ln Q e c) →
      ∃ c ∈ C3, ptc (Q.chi.colour (e.symm 0)) v = 2 • c ∨ ptc (Q.chi.colour (e.symm 0)) v = -(2 • c) := by
    intro v hv ⟨c, hc, h⟩
    rcases lab43 (Q.chi.colour (e.symm 0)) v hv with ⟨d, hd, h1⟩ | h1
    · exfalso
      have h2 : Ln Q e d = Ln Q e c := by rw [← h]; rcases h1 with h1 | h1 <;> rw [h1]; rw [Ln_neg]
      have h3 := Ln_inj Q e (Finset.mem_union_left _ hd) (Finset.mem_union_right _ hc) h2
      exact disj d hd (h3 ▸ hc)
    · exact h1
  have fl := ((P7ROT.unitProof_P7ROT Q hn).2.1).1
  refine ⟨Ln Q e ![3, 2, 1], Ln Q e ![1, 2, 1], ?_, ?_, fun X => ?_, fun a ha b hb hab h1 h2 hc => ?_⟩
  · simp only [o4]; rw [card Q e Finset.subset_union_left]; decide
  · simp only [o3]; rw [card Q e Finset.subset_union_right]; decide
  · have st : ∀ (L : Submodule ℝ (Q.B →₀ ℝ)) (g : Q.G), (Module.finrank ℝ L = 1 ∧ P2T1.IsFlat Q.cs L) →
        (Module.finrank ℝ (L.map (CoxeterSystem.geometricRepresentation Q.cs g)) = 1 ∧ P2T1.IsFlat Q.cs (L.map (CoxeterSystem.geometricRepresentation Q.cs g))) := by
      intro L g hL
      obtain ⟨v, hv, rfl⟩ := (fl L).1 hL
      exact (fl _).2 ⟨act Q.cs g v, F56.Base.act_mem_verts Q g hv, by rw [Submodule.map_span, Set.image_singleton]; rfl⟩
    have fs : ∀ k : Fin 3, Module.finrank ℝ (Ln Q e (ptc (Q.chi.colour (e.symm 0)) (sr k))) = 1 ∧ P2T1.IsFlat Q.cs (Ln Q e (ptc (Q.chi.colour (e.symm 0)) (sr k))) := by
      intro k
      rw [← line Q e hM ((codes_labs (Q.chi.colour (e.symm 0))).2.2 k).1]
      refine (fl _).2 ⟨⟨dec Q e (sr k), xv Q.chi (dec Q e (sr k))⟩, (F44.Vert.mem_verts_cpf Q.cs Q.chi _).2 ⟨?_, 1, ?_⟩, rfl⟩
      · rw [dec_sr, F16.CpfApi.mem_aPos]
        exact Or.inl (HXP1L41Aux.simpleRoot_mem_positiveRoots Q.cs _)
      · rw [F16.Glue.geometricRepresentation_one_apply]
    have back : ∀ (L₀ L : Submodule ℝ (Q.B →₀ ℝ)) (g g' : Q.G), L = L₀.map (CoxeterSystem.geometricRepresentation Q.cs g) →
        L₀.map (CoxeterSystem.geometricRepresentation Q.cs g') = L.map (CoxeterSystem.geometricRepresentation Q.cs (g' * g⁻¹)) := by
      rintro L₀ L g g' rfl
      rw [← map_mul', inv_mul_cancel_right]
    obtain ⟨⟨c, hc, h4⟩, d, hd, h3⟩ := hit (Q.chi.colour (e.symm 0))
    have e4 : Ln Q e (ptc (Q.chi.colour (e.symm 0)) (sr 0)) = Ln Q e c := by rcases h4 with h | h <;> rw [h]; rw [Ln_neg]
    have e3 : Ln Q e (ptc (Q.chi.colour (e.symm 0)) (sr 1)) = Ln Q e d := by rcases h3 with h | h <;> rw [h]; rw [Ln_two]; rw [Ln_neg, Ln_two]
    constructor
    · intro hX
      obtain ⟨v, hv, rfl⟩ := (fl X).1 hX
      obtain ⟨h1, u, h2⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi _).1 hv
      obtain ⟨x, hx, h5⟩ := label_code Q e hM h1
      have h6 : Submodule.span ℝ {v.pt} = (Ln Q e (ptc (Q.chi.colour (e.symm 0)) x)).map (CoxeterSystem.geometricRepresentation Q.cs u) := by
        rw [← line Q e hM hx, Submodule.map_span, Set.image_singleton, ← h5, h2]
      rcases lab43 (Q.chi.colour (e.symm 0)) x hx with ⟨c', hc', h7⟩ | ⟨c', hc', h7⟩
      · left
        have h8 : Ln Q e (ptc (Q.chi.colour (e.symm 0)) x) = Ln Q e c' := by rcases h7 with h | h <;> rw [h]; rw [Ln_neg]
        obtain ⟨g, hg⟩ := (o4 _).2 ⟨c', hc', rfl⟩
        exact ⟨u * g, by rw [h6, h8, hg, map_mul']⟩
      · right
        have h8 : Ln Q e (ptc (Q.chi.colour (e.symm 0)) x) = Ln Q e c' := by rcases h7 with h | h <;> rw [h]; rw [Ln_two]; rw [Ln_neg, Ln_two]
        obtain ⟨g, hg⟩ := (o3 _).2 ⟨c', hc', rfl⟩
        exact ⟨u * g, by rw [h6, h8, hg, map_mul']⟩
    · rintro (⟨g', rfl⟩ | ⟨g', rfl⟩)
      · obtain ⟨g, hg⟩ := (o4 _).2 ⟨c, hc, rfl⟩
        rw [back _ _ g g' hg, ← e4]; exact st _ _ (fs 0)
      · obtain ⟨g, hg⟩ := (o3 _).2 ⟨d, hd, rfl⟩
        rw [back _ _ g g' hg, ← e3]; exact st _ _ (fs 1)
  · obtain ⟨v, hv, rfl⟩ := label_code Q e hM ha
    obtain ⟨w, hw, rfl⟩ := label_code Q e hM hb
    rw [line Q e hM hv] at h1; rw [line Q e hM hw] at h2
    obtain ⟨k, i, h3, h4⟩ := hc
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    rw [iter_dec Q e hM, ← dec_sr, ← dec_neg] at h3
    rw [iter_dec Q e hM, dec_apply, Equiv.apply_symm_apply] at h4
    have p1 := (codes_labs (Q.chi.colour (e.symm 0))).2.1 v hv
    have p2 := (codes_labs (Q.chi.colour (e.symm 0))).2.1 w hw
    have p1' : Function.IsPeriodicPt (rotc (Q.chi.colour (e.symm 0))) 6 v := p1
    have p2' : Function.IsPeriodicPt (rotc (Q.chi.colour (e.symm 0))) 6 w := p2
    refine nocomp (Q.chi.colour (e.symm 0)) v hv w hw (fun h => hab (congrArg _ h)) (hcode v hv ((o3 _).1 h1)) (hcode w hw ((o3 _).1 h2))
      ⟨k % 6, Nat.mod_lt _ (by norm_num)⟩ j ?_ ?_
    · change (rotc _)^[k % 6] v = _
      rw [p1'.iterate_mod_apply]; exact dec_inj Q e h3
    · change ((rotc _)^[k % 6] w) j = 0
      rw [p2'.iterate_mod_apply]; exact_mod_cast h4

end A3
end

/-! ### PW -/
section
open Finset F1 F16 FUSS P1OF
attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

namespace PW

theorem powers : POWERS := by
  intro B W _ _ M _ _ cs hir χ m hm
  have sw : P1T51B.swapC (P1T51B.swapC χ) = χ := HXP1T51BAux.Half.swap_swap χ
  have tw := fun a ha => (S2.halftxt.2 B W M cs hir χ m hm).1 a ha
  obtain ⟨bij, -⟩ := P1SEC2.unitProof_P1SEC2.1 B W M cs hir χ m hm
  obtain ⟨bij', -⟩ := P1SEC2.unitProof_P1SEC2.1 B W M cs hir (P1T51B.swapC χ) m hm
  have mem : ∀ a ∈ labelsM cs m, (rotP χ m)^[m] a ∈ labelsM cs m := by
    intro a ha
    rw [← (tw a ha).1]; exact bij'.1 (bij.1 ha)
  have cases' : ∀ a ∈ labelsM cs m, (∃ i, a = (-simpleRoot i, 1)) ∨ 1 ≤ pos χ m a ∧ pos χ m a ≤ m * χ.order := by
    rintro ⟨x, k⟩ ha
    obtain ⟨h1, h2, hx | ⟨⟨i, rfl⟩, rfl⟩⟩ := (HXP1L41Aux.label_iff m x k).1 ha
    · right
      obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists χ hir true hx
      rw [HXP1L41Aux.pos_pos χ m hx.2, HXP1L41Aux.slice_value χ hir hn hl]
      obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      constructor
      · omega
      · nlinarith [Nat.zero_le (d * χ.order)]
    · exact Or.inl ⟨i, rfl⟩
  refine ⟨?_, fun a ha => ?_, fun i hi => ⟨?_, fun a _ => ?_⟩⟩
  · have key : ∀ p : ℕ, ∀ a ∈ labelsM cs m, pos χ m a = p → ∃ (k : ℕ) (i : B), ((rotP χ m)^[m])^[k] a = (-simpleRoot i, 1) := by
      intro p
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        intro a ha hp
        rcases cases' a ha with ⟨i, h⟩ | ⟨h1, h2⟩
        · exact ⟨0, i, h⟩
        rcases cases' _ (mem a ha) with ⟨i, h⟩ | ⟨h3, h4⟩
        · exact ⟨1, i, h⟩
        have h5 := (tw a ha).2.2
        have h6 : pos χ m ((rotP χ m)^[m] a) + 2 = pos χ m a := by
          rcases Nat.lt_or_ge (pos χ m ((rotP χ m)^[m] a) + 2) (m * χ.order + 2) with h7 | h7
          · exact Nat.ModEq.eq_of_lt_of_lt h5 h7 (by omega)
          · exfalso
            have h8 : pos χ m ((rotP χ m)^[m] a) + 2 = m * χ.order + 2 := by omega
            rw [h8] at h5
            have h9 := (Nat.modEq_zero_iff_dvd.1 (h5.symm.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)))
            exact absurd (Nat.le_of_dvd (by omega) h9) (by omega)
        obtain ⟨k, i, h⟩ := ih _ (by omega) _ (mem a ha) rfl
        exact ⟨k + 1, i, by rw [Function.iterate_succ_apply]; exact h⟩
    exact fun a ha => key _ a ha rfl
  · rw [← (tw a ha).1]
    have h := HXP1T51BAux.Half.halfStep_twice (P1T51B.swapC χ) m hm (a := P1T51B.H χ m a) (bij.1 ha)
    rw [sw] at h; exact h
  · have h := HXP1L41Aux.H_neg χ m i 1
    rw [hi] at h; exact h
  · have hc : ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (χ.prod true) v i = v i := fun v =>
      HXP1L41Aux.prod_apply_of_colour_ne cs χ true v (by simp [hi])
    have hs : ∀ j, χ.colour j = true → simpleRoot j i = (0 : ℝ) := by
      intro j hj
      have : j ≠ i := by rintro rfl; rw [hi] at hj; exact absurd hj (by decide)
      simp [simpleRoot, Finsupp.single_apply, this]
    unfold P1T51B.H
    split_ifs with h1 h2 h3 h4
    all_goals first
      | rfl
      | exact hc _
      | (obtain ⟨j, hj, he⟩ := h2; rw [he]; simp [hs j hj])
      | (obtain ⟨j, hj, he⟩ := h3; rw [he]; simp [hs j hj])
      | skip

theorem halfrot : HALFROT := by
  intro Q hn z hz
  obtain ⟨⟨hper, -⟩, ⟨hl, hline⟩, hfree⟩ := P7ROT.unitProof_P7ROT Q hn
  have key : ∀ v ∈ verts (cpf Q.cs Q.chi), ∃ k, 2 * k = Q.chi.order + 2 ∧ (Rx Q.chi)^[k] v = act Q.cs z v := by
    intro v hv
    have hz2 : act Q.cs z (act Q.cs z v) = v := by
      unfold act; simp only [hz, neg_neg]
    have h0 : v.pt ≠ 0 := by
      intro h
      have := ((hl _).2 ⟨v, hv, rfl⟩).1
      rw [h, Submodule.span_zero_singleton, finrank_bot] at this
      exact absurd this (by decide)
    have hne : act Q.cs z v ≠ v := by
      intro h
      have h1 := congrArg CPFVtx.pt h
      change CoxeterSystem.geometricRepresentation Q.cs z v.pt = v.pt at h1
      rw [hz] at h1
      exact h0 (self_eq_neg.1 h1.symm)
    obtain ⟨k, hk, hkv⟩ := ((hline v hv).1 _ (F56.Base.act_mem_verts Q z hv)).1 (by
      change CoxeterSystem.geometricRepresentation Q.cs z v.pt ∈ _
      rw [hz]; exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
    refine ⟨k, ?_, hkv⟩
    have h2 : (Rx Q.chi)^[k + k] v = v := by
      rw [Function.iterate_add_apply, hkv, F56.Rot.iterate_rx_act Q z k hv, hkv, hz2]
    have hk0 : k ≠ 0 := by rintro rfl; exact hne hkv.symm
    rcases Nat.lt_trichotomy (k + k) (Q.chi.order + 2) with h | h | h
    · exact absurd h2 ((hfree _ (by omega) h).1.1 v hv)
    · omega
    · exfalso
      obtain ⟨r, hr⟩ : ∃ r, k + k = r + (Q.chi.order + 2) := ⟨k + k - (Q.chi.order + 2), by omega⟩
      rw [hr, Function.iterate_add_apply, hper v hv] at h2
      exact (hfree r (by omega) (by omega)).1.1 v hv h2
  constructor
  · obtain ⟨i⟩ := Q.irr.1
    have hv : (⟨simpleRoot i, xv Q.chi (simpleRoot i)⟩ : CPFVtx Q.B) ∈ verts (cpf Q.cs Q.chi) :=
      (F44.Vert.mem_verts_cpf Q.cs Q.chi _).2 ⟨(F16.CpfApi.mem_aPos _ _).2 (Or.inl (HXP1L41Aux.simpleRoot_mem_positiveRoots Q.cs i)), 1, by
        rw [F16.Glue.geometricRepresentation_one_apply]⟩
    obtain ⟨k, hk, -⟩ := key _ hv
    exact ⟨k - 1, by omega⟩
  · intro v hv
    obtain ⟨k, hk, h⟩ := key v hv
    rwa [show (Q.chi.order + 2) / 2 = k by omega]

end PW
end

/-! ### CX -/
section
open Finset F1 F16

namespace CX

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

omit [Fintype B] [Finite W] in
theorem pos_root {a : B →₀ ℝ} (ha : a ∈ positiveRoots cs) : a ∈ roots cs := by
  obtain ⟨t, ⟨w, i, hw, -⟩, -⟩ := (F16.Glue.rootReflection_bijective cs).1 a ha
  exact ⟨w, i, hw⟩

theorem move (C : Set W) (hC : ∀ t ∈ C, cs.IsReflection t) (v : B →₀ ℝ) :
    ∑ᶠ a ∈ {a | a ∈ positiveRoots cs ∧ rootRefl cs a ∈ C},
      (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a =
      ∑ t ∈ (Set.toFinite C).toFinset, (v - CoxeterSystem.geometricRepresentation cs t v) := by
  rw [← finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite C)]
  refine finsum_mem_eq_of_bijOn (rootRefl cs) ⟨fun a ha => ha.2, fun a ha b hb h => ?_, fun t ht => ?_⟩ fun a ha => ?_
  · have h1 := F73.RootApi.rootRefl_spec cs (pos_root cs ha.1)
    have h2 := F73.RootApi.rootRefl_spec cs (pos_root cs hb.1)
    rw [← h] at h2
    exact ((F16.Glue.rootReflection_bijective cs).2 _ (hC _ ha.2)).unique ⟨ha.1, h1⟩ ⟨hb.1, h2⟩
  · obtain ⟨a, ⟨ha, hr⟩, -⟩ := (F16.Glue.rootReflection_bijective cs).2 t (hC t ht)
    have e := F73.RootApi.rootRefl_eq_of_isRootReflection cs hr
    exact ⟨a, ⟨ha, e ▸ ht⟩, e.symm⟩
  · have hr := pos_root cs ha.1
    rw [F73.RootApi.rootRefl_apply cs hr, F73.RootApi.form_root_self cs hr, div_one, sub_sub_cancel]

theorem coxsum : COXSUM := by
  intro B W _ _ M _ _ cs
  letI : Fintype W := Fintype.ofFinite W
  have gen : ∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2L1F.IsComp cs Y C →
      ∀ v ∈ (F16.CoxeterMatrix.geometricForm M).orthogonal (P2L1F.interH cs C),
        ∑ᶠ a ∈ {a | a ∈ positiveRoots cs ∧ rootRefl cs a ∈ C},
          (2 * F16.CoxeterMatrix.geometricForm M a v / F16.CoxeterMatrix.geometricForm M a a) • a = (P2L1F.coxNumC cs C : ℝ) • v := by
    intro Y C hC v hv
    rw [move cs C (fun t ht => (HXP2L1FAux.comp_subset cs hC ht).1) v]
    exact HXP2L1FAux.component_laplacian cs hC v hv
  refine ⟨fun hir χ v => ?_, fun Y C _ hC v hv => gen Y C hC v ?_⟩
  · have h := gen ⊥ _ ((HXP2L1FAux.isComp_bot_iff cs hir _).2 rfl) v (by
      rw [HXP2L1FAux.interH_all_reflections cs χ]
      intro x hx
      rw [(Submodule.mem_bot ℝ).1 hx]
      exact LinearMap.map_zero₂ _ _)
    rw [HXP2L1FAux.coxNumC_all_reflections cs hir χ] at h
    have e : {a | a ∈ positiveRoots cs ∧ rootRefl cs a ∈ P2L1F.reflsOf cs ⊥} = positiveRoots cs := by
      ext a
      refine ⟨fun h => h.1, fun ha => ⟨ha, ?_, bot_le⟩⟩
      obtain ⟨w, i, -, ht⟩ := F73.RootApi.rootRefl_spec cs (pos_root cs ha)
      exact ⟨w, i, ht⟩
    rw [e] at h
    rw [h, Rat.cast_natCast]
    rfl
  · refine Submodule.span_le.2 ?_ hv
    rintro a ⟨ha, hC'⟩ x hx
    have hx' := (iInf₂_le (rootRefl cs a) hC' : P2L1F.interH cs C ≤ PRINTBR.fixSp cs (rootRefl cs a)) hx
    have h1 := (F73.RootApi.rootRefl_fix_iff cs ha x).1 (HXPRINTBR.mem_fix.mp hx')
    first
      | exact h1
      | (rw [F16.Glue.geometricForm_comm]; exact h1)

end CX
end

/-! ### ER -/
section
open Finset F1 F16 FUSS P1OF TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder
open private HXP1BLC2Aux.finrankPF from Library.Steps.P1blc

namespace ER
section Gen
variable {F F' F'' β : Type} [Fintype F] [DecidableEq F] [Fintype F'] [DecidableEq F'] [Fintype F'']

theorem lin (φ : (F → ℤ) →ₗ[ℤ] ℤ) (x : F → ℤ) : φ x = ∑ s, φ (Pi.single s 1) * x s := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show (Pi.single s (x s) : F → ℤ) = x s • Pi.single s 1 by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]

theorem linT (φ : (F → ℤ) →ₗ[ℤ] (F' → ℤ)) (x : F → ℤ) (t : F') : φ x t = ∑ s, φ (Pi.single s 1) t * x s :=
  lin ((LinearMap.proj t).comp φ) x

/-- If the image of `d₁` is the kernel of `d₂`, then `d₁` is regular: `d₁ g d₁ = d₁` for an integral `g`. -/
theorem reg (d₁ : (F → ℤ) →ₗ[ℤ] (F' → ℤ)) (d₂ : (F' → ℤ) →ₗ[ℤ] (F'' → ℤ)) (h1 : ∀ x, d₂ (d₁ x) = 0) (h2 : ∀ y, d₂ y = 0 → ∃ x, d₁ x = y) :
    ∃ g : (F' → ℤ) →ₗ[ℤ] (F → ℤ), ∀ x, d₁ (g (d₁ x)) = d₁ x := by
  obtain ⟨τ, hτ⟩ := LinearMap.exists_rightInverse_of_surjective d₂.rangeRestrict (LinearMap.range_rangeRestrict d₂)
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective d₁.rangeRestrict (LinearMap.range_rangeRestrict d₁)
  have hτ' : ∀ y, d₂ (τ y) = y.1 := fun y => congrArg Subtype.val (LinearMap.congr_fun hτ y)
  have hσ' : ∀ y, d₁ (σ y) = y.1 := fun y => congrArg Subtype.val (LinearMap.congr_fun hσ y)
  let π : (F' → ℤ) →ₗ[ℤ] LinearMap.range d₁ := LinearMap.codRestrict _ (LinearMap.id - τ ∘ₗ d₂.rangeRestrict) (fun y => by
    obtain ⟨x, hx⟩ := h2 (y - τ (d₂.rangeRestrict y)) (by rw [map_sub, hτ']; exact sub_self _)
    exact ⟨x, hx⟩)
  refine ⟨σ ∘ₗ π, fun x => ?_⟩
  change d₁ (σ (π (d₁ x))) = d₁ x
  rw [hσ']
  change d₁ x - τ (d₂.rangeRestrict (d₁ x)) = d₁ x
  have : d₂.rangeRestrict (d₁ x) = 0 := Subtype.ext (h1 x)
  rw [this, map_zero, sub_zero]

variable {A : Type} [Ring A]

/-- An `A`-combination of integral vectors. -/
noncomputable def comb (ζ : β → F → ℤ) (q : β →₀ A) : F → A := fun t => q.sum fun b a => ζ b t • a

theorem comb_add (ζ : β → F → ℤ) (p q : β →₀ A) : comb ζ (p + q) = comb ζ p + comb ζ q := by
  classical
  funext t
  exact Finsupp.sum_add_index' (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)

theorem comb_smul (ζ : β → F → ℤ) (a : A) (q : β →₀ A) : comb ζ (a • q) = a • comb ζ q := by
  funext t
  change (a • q).sum _ = a * q.sum _
  rw [Finsupp.sum_smul_index' (fun _ => smul_zero _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun b _ => (mul_smul_comm _ _ _).symm

theorem comb_zsmul (ζ : β → F → ℤ) (n : ℤ) (q : β →₀ A) : comb ζ (n • q) = n • comb ζ q := by
  rw [← Int.cast_smul_eq_zsmul A n q, comb_smul, Int.cast_smul_eq_zsmul]

/-- An integral functional, extended to `A`, on a combination. -/
theorem fun_comb (φ : (F → ℤ) →ₗ[ℤ] ℤ) (ζ : β → F → ℤ) (q : β →₀ A) :
    ∑ s, φ (Pi.single s 1) • comb ζ q s = q.sum fun b a => φ (ζ b) • a := by
  simp only [comb, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lin φ (ζ b), Finset.sum_smul]
  exact Finset.sum_congr rfl fun s _ => (smul_smul _ _ _)

variable {Bl : Set β}

open Classical in
/-- The integral cycle of the index `b`. -/
noncomputable def zt (d : (F → ℤ) →ₗ[ℤ] (F' → ℤ)) (Θ : LinearMap.ker d ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ Bl)) (b : β) : F → ℤ :=
  if h : b ∈ Bl then (Θ.symm ⟨Finsupp.single b 1, Finsupp.single_mem_supported ℤ 1 h⟩).1 else 0

theorem zt_sum (d : (F → ℤ) →ₗ[ℤ] (F' → ℤ)) (Θ : LinearMap.ker d ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ Bl)) (p : ↥(Finsupp.supported ℤ ℤ Bl)) (t : F) :
    (Θ.symm p).1 t = p.1.sum fun b n => zt d Θ b t * n := by
  classical
  have hmem : ∀ b ∈ p.1.support, b ∈ Bl := fun b hb => (Finsupp.mem_supported ℤ p.1).1 p.2 hb
  have e : p = ∑ b ∈ p.1.support.attach, p.1 b.1 • (⟨Finsupp.single b.1 1, Finsupp.single_mem_supported ℤ 1 (hmem b.1 b.2)⟩ : ↥(Finsupp.supported ℤ ℤ Bl)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finset.sum_attach p.1.support (fun b => Finsupp.single b (p.1 b))]
    exact (Finsupp.sum_single p.1).symm
  conv_lhs => rw [e]
  rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Eq.trans ?_ (Finset.sum_attach p.1.support fun b => zt d Θ b t * p.1 b)
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul]
  simp only [zt, dite_eq_left (hmem b.1 b.2), SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- The kernel over `A` is the free module on the index set, through the integral cycles. -/
theorem overA (d : (F → ℤ) →ₗ[ℤ] (F' → ℤ)) (g : (F' → ℤ) →ₗ[ℤ] (F → ℤ)) (hg : ∀ x, d (g (d x)) = d x)
    (Θ : LinearMap.ker d ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ Bl)) (dA : (F → A) →ₗ[A] (F' → A)) (hd : ∀ x t, dA x t = ∑ s, d (Pi.single s 1) t • x s) :
    ∃ E : ↥(Finsupp.supported A A Bl) ≃ₗ[A] LinearMap.ker dA, ∀ q, (E q).1 = comb (zt d Θ) q.1 := by
  classical
  have hz : ∀ b, d (zt d Θ b) = 0 := by
    intro b
    unfold zt
    split_ifs with h
    · exact (Θ.symm ⟨Finsupp.single b 1, Finsupp.single_mem_supported ℤ 1 h⟩).2
    · exact map_zero d
  have hmem : ∀ q : β →₀ A, comb (zt d Θ) q ∈ LinearMap.ker dA := by
    intro q
    refine LinearMap.mem_ker.2 (funext fun t => ?_)
    rw [hd]
    refine (fun_comb ((LinearMap.proj t).comp d) (zt d Θ) q).trans ?_
    refine Finset.sum_eq_zero fun b _ => ?_
    change (d (zt d Θ b) t) • _ = _
    rw [hz]; exact zero_smul _ _
  let P : (F → ℤ) →ₗ[ℤ] LinearMap.ker d := LinearMap.codRestrict _ (LinearMap.id - g ∘ₗ d) (fun x => by
    refine LinearMap.mem_ker.2 ?_
    change d (x - g (d x)) = 0
    rw [map_sub, hg, sub_self])
  have hP : ∀ x t, (P x).1 t = x t - g (d x) t := fun _ _ => rfl
  let L : ↥(Finsupp.supported A A Bl) →ₗ[A] LinearMap.ker dA :=
    { toFun := fun q => ⟨comb (zt d Θ) q.1, hmem q.1⟩
      map_add' := fun p q => Subtype.ext (comb_add _ _ _)
      map_smul' := fun a q => Subtype.ext (comb_smul _ _ _) }
  have hL : Function.Bijective L := by
    constructor
    · have hval : ∀ (q : ↥(Finsupp.supported A A Bl)) (b : β), b ∈ Bl →
          q.1 b = ∑ s, (Θ (P (Pi.single s 1))).1 b • comb (zt d Θ) q.1 s := by
        intro q b hb
        let φ : (F → ℤ) →ₗ[ℤ] ℤ := (Finsupp.lapply b) ∘ₗ (Finsupp.supported ℤ ℤ Bl).subtype ∘ₗ Θ.toLinearMap ∘ₗ P
        have h1 : ∑ s, (Θ (P (Pi.single s 1))).1 b • comb (zt d Θ) q.1 s = q.1.sum fun c a => φ (zt d Θ c) • a :=
          fun_comb φ (zt d Θ) q.1
        have h2 : ∀ c ∈ Bl, φ (zt d Θ c) = if c = b then 1 else 0 := by
          intro c hc
          have h3 : P (zt d Θ c) = Θ.symm ⟨Finsupp.single c 1, Finsupp.single_mem_supported ℤ 1 hc⟩ := by
            apply Subtype.ext
            funext t
            rw [hP, hz, map_zero]
            simp only [Pi.zero_apply, sub_zero, zt, dite_eq_left hc]
          change (Θ (P (zt d Θ c))).1 b = _
          rw [h3, LinearEquiv.apply_symm_apply]
          exact Finsupp.single_apply
        rw [h1, Finsupp.sum, Finset.sum_congr rfl (g := fun c => if c = b then q.1 c else 0)]
        · rw [Finset.sum_ite_eq']
          split_ifs with h
          · rfl
          · exact Finsupp.notMem_support_iff.1 h
        · intro c hc
          rw [h2 c ((Finsupp.mem_supported A q.1).1 q.2 hc)]
          split_ifs <;> simp
      intro p q hpq
      have h0 : comb (zt d Θ) p.1 = comb (zt d Θ) q.1 := congrArg Subtype.val hpq
      have hout : ∀ (q : ↥(Finsupp.supported A A Bl)) (b : β), b ∉ Bl → q.1 b = 0 := by
        intro q b hb
        by_contra h
        exact hb ((Finsupp.mem_supported A q.1).1 q.2 (Finsupp.mem_support_iff.2 h))
      apply Subtype.ext
      ext b
      by_cases hb : b ∈ Bl
      · exact (hval p b hb).trans (h0 ▸ (hval q b hb).symm)
      · exact (hout p b hb).trans (hout q b hb).symm
    · intro x
      let q : β →₀ A := ∑ s, Finsupp.mapRange (fun n : ℤ => n • x.1 s) (zero_smul _ _) (Θ (P (Pi.single s 1))).1
      have hq : q ∈ Finsupp.supported A A Bl := by
        refine Submodule.sum_mem _ fun s _ => ?_
        rw [Finsupp.mem_supported]
        refine (Finset.coe_subset.2 Finsupp.support_mapRange).trans ?_
        exact (Finsupp.mem_supported ℤ _).1 (Θ (P (Pi.single s 1))).2
      refine ⟨⟨q, hq⟩, Subtype.ext (funext fun t => ?_)⟩
      change comb (zt d Θ) q t = x.1 t
      have e1 : comb (zt d Θ) q t = ∑ s, (P (Pi.single s 1)).1 t • x.1 s := by
        have : ∀ T : Finset F, comb (zt d Θ) (∑ s ∈ T, Finsupp.mapRange (fun n : ℤ => n • x.1 s) (zero_smul _ _) (Θ (P (Pi.single s 1))).1) t =
            ∑ s ∈ T, (P (Pi.single s 1)).1 t • x.1 s := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp [comb]
          | insert s T hs ih =>
            rw [Finset.sum_insert hs, Finset.sum_insert hs, comb_add, Pi.add_apply, ih]
            congr 1
            unfold comb
            rw [Finsupp.sum_mapRange_index (fun _ => smul_zero _)]
            have := zt_sum d Θ (Θ (P (Pi.single s 1))) t
            rw [LinearEquiv.symm_apply_apply] at this
            rw [this, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
            exact Finset.sum_congr rfl fun b _ => smul_smul _ _ _
        exact this Finset.univ
      rw [e1]
      have e2 : ∑ s, g (d (Pi.single s 1)) t • x.1 s = 0 := by
        have h3 : ∀ s, g (d (Pi.single s 1)) t = ∑ u, g (Pi.single u 1) t * d (Pi.single s 1) u := fun s => linT g _ t
        simp only [h3, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        have h4 : dA x.1 u = 0 := congrFun (LinearMap.mem_ker.1 x.2) u
        rw [hd] at h4
        simp only [mul_smul, ← Finset.smul_sum]
        rw [h4, smul_zero]
      simp only [hP, sub_smul, Finset.sum_sub_distrib, e2, sub_zero]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hs; rw [Pi.single_eq_of_ne (Ne.symm hs), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨LinearEquiv.ofBijective L hL, fun q => rfl⟩
end Gen

section Cx
variable {V : Type} [LinearOrder V]

theorem regK (K : Finset (Finset V)) (hK : IsComplex K) (k k' : ℤ) (h : k' = k + 1) (hs : Subsingleton (homology K k)) :
    ∃ g : Chains K k →ₗ[ℤ] Chains K k', ∀ x, bd K k' k (g (bd K k' k x)) = bd K k' k x := by
  subst h
  refine reg (bd K (k + 1) k) (bd K k (k - 1)) (fun x => HXLATFUAux.Lattice.bd_squared hK rfl x) (fun y hy => ?_)
  have h0 : (Submodule.Quotient.mk ⟨y, LinearMap.mem_ker.2 hy⟩ : homology K k) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  exact h0

theorem emptyAbove (K : Finset (Finset V)) (d : ℤ) (h : ∀ S ∈ K, (S.card : ℤ) ≤ d + 1) : IsEmpty (faces K (d + 1)) := by
  refine ⟨fun t => ?_⟩
  have ht := Finset.mem_filter.mp t.2
  have := h _ ht.1
  omega

theorem botZ (K : Finset (Finset V)) (d : ℤ) [IsEmpty (faces K (d + 1))] :
    (LinearMap.range (bd K (d + 1) d)).comap (LinearMap.ker (bd K d (d - 1))).subtype = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨c, hc⟩
  have hc0 : c = 0 := funext fun t => isEmptyElim t
  rw [hc0, map_zero] at hc
  exact Subtype.ext hc.symm

theorem botA (A : Type) [Ring A] (K : Finset (Finset V)) (d : ℤ) [IsEmpty (faces K (d + 1))] :
    (LinearMap.range (bdA A K (d + 1) d)).comap (LinearMap.ker (bdA A K d (d - 1))).subtype = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨c, hc⟩
  have hc0 : c = 0 := funext fun t => isEmptyElim t
  rw [hc0, map_zero] at hc
  exact Subtype.ext hc.symm
end Cx

section Main
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem actA_comb (A : Type) [Ring A] (w : W) (K : Finset (Finset (FussVtx B))) (k : ℤ) {β : Type} (ζ : β → faces K k → ℤ) (q : β →₀ A) (t : faces K k) :
    actA A cs w K k (comb ζ q) t = q.sum fun b a => P7P38.actC cs w K k (ζ b) t • a := by
  classical
  unfold actA P7P38.actC
  split_ifs with h
  · unfold comb
    rw [Finsupp.smul_sum]
    exact Finsupp.sum_congr fun b _ => smul_smul _ _ _
  · simp [Finsupp.sum]

theorem overring (K : Finset (Finset (FussVtx B))) (Bl : Set (Finset (Finset (FussVtx B)))) (hK : IsComplex K)
    (hc : ∀ S ∈ K, S.card ≤ Fintype.card B) (hv : ∀ k : ℤ, k ≠ (Fintype.card B : ℤ) - 1 → Subsingleton (homology K k))
    (hw : ∀ (w : W), ∀ b ∈ Bl, P7P38.blockAct cs w b ∈ Bl)
    (hbd : ∀ (w : W) (i j : ℤ) (c : Chains K i), bd K i j (P7P38.actC cs w K i c) = P7P38.actC cs w K j (bd K i j c))
    (Θ₀ : homology K ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ Bl))
    (hΘ : ∀ (w : W) (s : ℤ), (s : ℝ) = LinearMap.det (CoxeterSystem.geometricRepresentation cs w) →
      ∀ (z z' : LinearMap.ker (bd K ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1))) (f f' : ↥(Finsupp.supported ℤ ℤ Bl)),
        (z' : Chains K ((Fintype.card B : ℤ) - 1)) = P7P38.actC cs w K ((Fintype.card B : ℤ) - 1) (z : Chains K ((Fintype.card B : ℤ) - 1)) →
        Θ₀ (Submodule.Quotient.mk z) = f →
        (f' : Finset (Finset (FussVtx B)) →₀ ℤ) = Finsupp.mapDomain (P7P38.blockAct cs w) (f : Finset (Finset (FussVtx B)) →₀ ℤ) →
        Θ₀ (Submodule.Quotient.mk z') = s • f') : OVERRING cs K Bl := by
  classical
  intro A _
  generalize hd : (Fintype.card B : ℤ) - 1 = d at *
  haveI : IsEmpty (faces K (d + 1)) := emptyAbove K d fun S hS => by have := hc S hS; omega
  obtain ⟨g, hg⟩ := regK K hK (d - 1) d (by ring) (hv _ (by omega))
  let Θ : LinearMap.ker (bd K d (d - 1)) ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ Bl) := (Submodule.quotEquivOfEqBot _ (botZ K d)).symm.trans Θ₀
  have hΘm : ∀ z, Θ z = Θ₀ (Submodule.Quotient.mk z) := fun z => rfl
  obtain ⟨E, hE⟩ := overA (A := A) (bd K d (d - 1)) g hg Θ (bdA A K d (d - 1)) (fun x t => by
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    change _ = (bdMatrix K d (d - 1)).mulVec (Pi.single s 1) t
    rw [Matrix.mulVec_single_one]; rfl)
  let ΘA : homA A K d ≃ₗ[A] ↥(Finsupp.supported A A Bl) := (Submodule.quotEquivOfEqBot _ (botA A K d)).trans E.symm
  have hΘA : ∀ y, ΘA (Submodule.Quotient.mk y) = E.symm y := fun y => rfl
  refine ⟨⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) (Θ₀.trans (Finsupp.supportedEquivFinsupp Bl))).trans
      ((TensorProduct.finsuppScalarRight ℤ A A Bl).trans ((Finsupp.supportedEquivFinsupp (R := A) (M := A) Bl).symm.trans ΘA.symm)), ?_⟩, ΘA, ?_⟩
  · intro a z y hy
    have key : E.symm y = (Finsupp.supportedEquivFinsupp (R := A) (M := A) Bl).symm
        (TensorProduct.finsuppScalarRight ℤ A A Bl (a ⊗ₜ[ℤ] (Finsupp.supportedEquivFinsupp Bl (Θ₀ (Submodule.Quotient.mk z))))) := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [hE]
      funext t
      rw [hy t]
      have h1 := zt_sum (bd K d (d - 1)) Θ (Θ z) t
      rw [LinearEquiv.symm_apply_apply] at h1
      have h2 : ((Finsupp.supportedEquivFinsupp (R := A) (M := A) Bl).symm
          (TensorProduct.finsuppScalarRight ℤ A A Bl (a ⊗ₜ[ℤ] (Finsupp.supportedEquivFinsupp Bl (Θ₀ (Submodule.Quotient.mk z)))))).1 =
          Finsupp.mapRange (fun n : ℤ => n • a) (zero_smul _ _) (Θ z).1 := by
        ext b
        rw [Finsupp.mapRange_apply]
        generalize hx : TensorProduct.finsuppScalarRight ℤ A A Bl (a ⊗ₜ[ℤ] (Finsupp.supportedEquivFinsupp Bl (Θ₀ (Submodule.Quotient.mk z)))) = x
        by_cases hb : b ∈ Bl
        · have h3 := DFunLike.congr_fun (LinearEquiv.apply_symm_apply (Finsupp.supportedEquivFinsupp (R := A) (M := A) Bl) x) ⟨b, hb⟩
          refine Eq.trans ?_ (h3.trans ?_)
          · rfl
          · rw [← hx, TensorProduct.finsuppScalarRight_apply_tmul_apply]; rfl
        · have h4 : ((Finsupp.supportedEquivFinsupp (R := A) (M := A) Bl).symm x).1 b = 0 := by
            by_contra h
            exact hb ((Finsupp.mem_supported A _).1 ((Finsupp.supportedEquivFinsupp (R := A) (M := A) Bl).symm x).2 (Finsupp.mem_support_iff.2 h))
          rw [h4]
          have : (Θ z).1 b = 0 := by
            by_contra h
            exact hb ((Finsupp.mem_supported ℤ _).1 (Θ z).2 (Finsupp.mem_support_iff.2 h))
          rw [this, zero_smul]
      rw [h2]
      refine Eq.trans (congrArg (· • a) h1) ?_
      unfold comb
      rw [Finsupp.sum_mapRange_index (fun _ => smul_zero _), Finsupp.sum, Finsupp.sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun b _ => (smul_smul _ _ _).symm
    change ΘA.symm ((Finsupp.supportedEquivFinsupp (R := A) (M := A) Bl).symm
        (TensorProduct.finsuppScalarRight ℤ A A Bl (a ⊗ₜ[ℤ] (Finsupp.supportedEquivFinsupp Bl (Θ₀ (Submodule.Quotient.mk z)))))) = _
    rw [← key, ← hΘA, LinearEquiv.symm_apply_apply]
  · intro w s hs y y' f f' hy hf hf'
    rw [hΘA] at hf ⊢
    have hy0 : y = E f := by rw [← hf, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [hy, hE]
    change _ = comb (zt (bd K d (d - 1)) Θ) (s • f'.1)
    rw [comb_zsmul, hy0, hE, hf']
    funext t
    rw [actA_comb]
    rw [Pi.smul_apply]
    unfold comb
    rw [Finsupp.sum_mapDomain_index (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbB : b ∈ Bl := (Finsupp.mem_supported A _).1 f.2 hb
    have h1 : P7P38.actC cs w K d (zt (bd K d (d - 1)) Θ b) = s • zt (bd K d (d - 1)) Θ (P7P38.blockAct cs w b) := by
      let z := Θ.symm ⟨Finsupp.single b 1, Finsupp.single_mem_supported ℤ 1 hbB⟩
      have hz : P7P38.actC cs w K d z.1 ∈ LinearMap.ker (bd K d (d - 1)) := by
        rw [LinearMap.mem_ker, hbd, LinearMap.mem_ker.1 z.2]
        funext t; simp [P7P38.actC]
      have h2 := hΘ w s hs z ⟨_, hz⟩ ⟨Finsupp.single b 1, Finsupp.single_mem_supported ℤ 1 hbB⟩
        ⟨Finsupp.single (P7P38.blockAct cs w b) 1, Finsupp.single_mem_supported ℤ 1 (hw w b hbB)⟩ rfl
        (by rw [← hΘm]; exact LinearEquiv.apply_symm_apply _ _) Finsupp.mapDomain_single.symm
      rw [← hΘm, ← LinearEquiv.eq_symm_apply, map_zsmul] at h2
      have h3 := congrArg Subtype.val h2
      simp only [zt, dite_eq_left hbB, dite_eq_left (hw w b hbB)]
      exact h3
    exact (congrArg (fun c : faces K d → ℤ => c t • f.1 b) h1).trans (mul_smul s (zt (bd K d (d - 1)) Θ (P7P38.blockAct cs w b) t) (f.1 b))

theorem everyring : EVERYRING := by
  classical
  intro B W _ _ M _ _ cs hir χ m hm ρ hρ ρ' hρ'
  have hS : ∀ S ∈ cpfL cs χ m, S.card ≤ Fintype.card B := by
    intro S h
    simp only [cpfL, Finset.mem_image, Finset.mem_product] at h
    obtain ⟨p, hp, h⟩ := h
    rw [← h]
    refine (Nat.le_of_eq (P1FCP.pf_card χ p.1 p.2)).trans ?_
    rw [← HXP1BLC2Aux.finrankPF cs χ hir hm hp.1 p.2]
    exact (Submodule.finrank_le _).trans (by simp)
  have hsub : P1T51B.cpfPos cs χ m ⊆ cpfL cs χ m := fun S h => ((HXP1PALLAux.mem_cpfPos_iff_whole cs χ m S).1 h).1
  have key : ∀ (family : Finset ((B →₀ ℝ) × ℕ) → Prop) (D : Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ)) (K : Finset (Finset (FussVtx B))),
      IsComplex K → (∀ S ∈ K, S.card ≤ Fintype.card B) → P7THB.Splitting cs χ family D K →
      (∀ (w : W) (i j : ℤ) (c : Chains K i), bd K i j (P7P38.actC cs w K i c) = P7P38.actC cs w K j (bd K i j c)) →
      OVERRING cs K (P7THB.blocks χ family D) := by
    rintro family D K hK hc ⟨h1, -, -, ⟨Θ, hΘ⟩, e, he⟩ hb
    refine overring cs K _ hK hc h1 (fun w b hb => ?_) hb Θ hΘ
    obtain ⟨⟨C, q⟩, hq⟩ := e.surjective ⟨b, hb⟩
    induction q using QuotientGroup.induction_on with | H z => ?_
    have h := (he C z).2 w
    rw [hq] at h
    change P7P38.blockAct cs w b = _ at h
    rw [h]
    exact Subtype.property _
  have h35 := P7THB.unitProof_P7T35 B W M cs hir χ m hm ρ hρ ρ' hρ'
  have eF : P7P38.cpfFlatF cs χ m ⊤ = cpfL cs χ m := by
    unfold P7P38.cpfFlatF
    exact Finset.ext fun S => by rw [P1FCP.mem_filter_any]; simp
  have eP : P7P38.cpfFlatP cs χ m ⊤ = P1T51B.cpfPos cs χ m := by
    unfold P7P38.cpfFlatP
    exact Finset.ext fun S => by rw [P1FCP.mem_filter_any]; simp
  have hF := fun w : W => HXP7P38Aux.bd_actC_full cs χ m ⊤ w (fun _ _ => Submodule.mem_top)
  have hP := fun w : W => HXP7P38Aux.bd_actC_positive cs χ m ⊤ w (fun _ _ => Submodule.mem_top)
  rw [eF] at hF
  rw [eP] at hP
  exact ⟨key _ _ _ (P1FCP.cpfL_isComplex cs χ m) hS h35.1 hF, key _ _ _ (HXP1C63PAux.positiveComplex χ m) (fun S h => hS S (hsub h)) h35.2 hP⟩
end Main
end ER
end

section
open Finset F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
open private span_flat_rank from Library.Steps.P7p410

namespace B2

theorem act_one' (Q : CoxFactor) (v : CPFVtx Q.B) : act Q.cs 1 v = v := by
  unfold act; rw [F16.Glue.geometricRepresentation_one_apply]

theorem perm (Q : CoxFactor) (F : Refl) (w : Q.G) : ∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v := by
  classical
  let f : LTJ.Vt Q → LTJ.Vt Q := fun v => ⟨Tmap Q.chi F w v, F56.Base.fx_mem_verts Q F (F56.Base.act_mem_verts Q w v.2)⟩
  have hf : Function.Injective f := by
    intro v v' h
    have h1 : Fx Q.chi F (act Q.cs w v) = Fx Q.chi F (act Q.cs w v') := congrArg Subtype.val h
    have h2 : act Q.cs w v = act Q.cs w v' := by
      rw [← F56.Base.fx_fx Q F (F56.Base.act_mem_verts Q w v.2), h1, F56.Base.fx_fx Q F (F56.Base.act_mem_verts Q w v'.2)]
    have h3 : ∀ x : CPFVtx Q.B, act Q.cs w⁻¹ (act Q.cs w x) = x := by
      intro x
      have : CoxeterSystem.geometricRepresentation Q.cs w⁻¹ (CoxeterSystem.geometricRepresentation Q.cs w x.pt) = x.pt := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      unfold act; rw [this]
    exact Subtype.ext (by rw [← h3 v, h2, h3])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun v => rfl⟩

theorem span_single (Q : CoxFactor) (v : LTJ.Vt Q) : P7P410.spanF Q {v} = Submodule.span ℝ {(v : CPFVtx Q.B).pt} := by
  unfold P7P410.spanF CAPNUX.spanOf
  congr 1
  ext x
  simp [eq_comm]

theorem sing_mem (Q : CoxFactor) (v : LTJ.Vt Q) : ({v} : Finset (LTJ.Vt Q)) ∈ LTJ.Xc Q := by
  rw [HXLTJAux.mem_xc, Finset.map_singleton]
  exact (Finset.mem_filter.1 v.2).2

theorem bot_iff (Q : CoxFactor) (s : Finset (LTJ.Vt Q)) (hs : s ∈ LTJ.Xc Q) : P7P410.spanF Q s = ⊥ ↔ s = ∅ := by
  have h := (span_flat_rank Q hs).2
  constructor
  · intro h0
    rw [h0, finrank_bot] at h
    exact Finset.card_eq_zero.1 h.symm
  · rintro rfl
    rw [Finset.card_empty] at h
    exact Submodule.finrank_eq_zero.1 h

theorem empty_mem (Q : CoxFactor) : ∅ ∈ LTJ.Xc Q := by
  rw [HXLTJAux.mem_xc, Finset.map_empty]
  exact (cpf_isComplex Q.cs Q.chi).1

theorem aX_bot (Q : CoxFactor) (g : Equiv.Perm (LTJ.Vt Q)) : P7P410.aX Q ⊥ g = 1 := by
  classical
  unfold P7P410.aX
  rw [Finset.sum_eq_single ∅]
  · have h : ∀ x, g x ∈ (∅ : Finset (LTJ.Vt Q)) ↔ x ∈ (∅ : Finset (LTJ.Vt Q)) := by simp
    rw [dite_eq_left h]
    have : g.subtypePerm (p := fun x => x ∈ (∅ : Finset (LTJ.Vt Q))) h = 1 := Equiv.ext fun x => absurd x.2 (Finset.notMem_empty _)
    rw [this]; simp
  · intro s hs hne
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    exact absurd ((bot_iff Q s h1).1 h2) hne
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨empty_mem Q, (bot_iff Q ∅ (empty_mem Q)).2 rfl⟩) h

/-- On a line, `a_X(F, w)` is the number of the vertices on it that `F ∘ w` fixes. -/
theorem aX_line (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q)) (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (X : Submodule ℝ (Q.B →₀ ℝ)) (hX : Module.finrank ℝ X = 1) : P7P410.aX Q X g = (fixOn Q F w X : ℚ) := by
  classical
  have hsp : ∀ v : LTJ.Vt Q, P7P410.spanF Q {v} = X ↔ (v : CPFVtx Q.B).pt ∈ X := by
    intro v
    rw [span_single]
    constructor
    · rintro rfl; exact Submodule.mem_span_singleton_self _
    · intro h
      refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 h) ?_
      rw [hX, finrank_span_singleton (F56.Rot.pt_ne_zero Q v.2)]
  have hset : (LTJ.Xc Q).filter (fun s => P7P410.spanF Q s = X) =
      ((Finset.univ : Finset (LTJ.Vt Q)).filter fun v : LTJ.Vt Q => v.1.pt ∈ X).image fun v : LTJ.Vt Q => ({v} : Finset (LTJ.Vt Q)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (span_flat_rank Q h1).2
      rw [h2, hX] at h3
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h3.symm
      exact ⟨v, (hsp v).1 h2, rfl⟩
    · rintro ⟨v, h1, rfl⟩
      exact ⟨sing_mem Q v, (hsp v).2 h1⟩
  have e1 : P7P410.aX Q X g = ∑ v ∈ (Finset.univ : Finset (LTJ.Vt Q)).filter (fun v : LTJ.Vt Q => v.1.pt ∈ X), if g v = v then (1 : ℚ) else 0 := by
    unfold P7P410.aX
    refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) (Eq.trans (Finset.sum_image (g := fun v : LTJ.Vt Q => ({v} : Finset (LTJ.Vt Q)))
      (s := (Finset.univ : Finset (LTJ.Vt Q)).filter (fun v : LTJ.Vt Q => v.1.pt ∈ X)) fun a _ b _ h => Finset.singleton_injective h) ?_)
    · convert hset
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : g v = v
    · have h1 : ∀ x, g x ∈ ({v} : Finset (LTJ.Vt Q)) ↔ x ∈ ({v} : Finset (LTJ.Vt Q)) := by
        intro x
        simp only [Finset.mem_singleton]
        exact ⟨fun h2 => g.injective (h2.trans h.symm), fun h2 => by rw [h2, h]⟩
      rw [ite_eq_left h, dite_eq_left h1]
      have : g.subtypePerm (p := fun x => x ∈ ({v} : Finset (LTJ.Vt Q))) h1 = 1 := Equiv.ext fun x => Subtype.ext (by
        have h2 := Finset.mem_singleton.1 x.2
        change g x.1 = x.1
        rw [h2, h])
      rw [this]; simp
    · rw [ite_eq_right h, dite_eq_right]
      intro h1
      exact h (Finset.mem_singleton.1 ((h1 v).2 (Finset.mem_singleton_self v)))
  rw [e1, Finset.sum_boole]
  congr 1
  unfold fixOn
  refine Finset.card_bij (fun (v : LTJ.Vt Q) _ => v.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨v.2, hv.1, by rw [← hg, hv.2]⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨⟨v, hv.1⟩, ⟨hv.2.1, Subtype.ext (by rw [hg]; exact hv.2.2)⟩, rfl⟩

/-- `w = 1`: a vertex that `F` moves goes to a vertex with the opposite point. -/
theorem fixed_iff (Q : CoxFactor) (F : Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Fx Q.chi F v = v ↔ ∃ i, Q.chi.colour i = P7REFL.fixCls F ∧ v.root = -simpleRoot i) ∧ (Fx Q.chi F v ≠ v → (Fx Q.chi F v).pt = -v.pt) := by
  classical
  have h := (P7REFL.unitProof_P7REFL Q).2.1 F v hv
  by_cases hc : ∃ i, Q.chi.colour i = P7REFL.fixCls F ∧ v.root = -simpleRoot i
  · rw [ite_eq_left hc] at h
    exact ⟨⟨fun _ => hc, fun _ => h⟩, fun h1 => absurd h h1⟩
  · rw [ite_eq_right hc] at h
    refine ⟨⟨fun h1 => ?_, fun h1 => absurd h1 hc⟩, fun _ => by rw [h]⟩
    exfalso
    have h2 : v.pt = -v.pt := by conv_lhs => rw [← h1, h]
    exact F56.Rot.pt_ne_zero Q hv (self_eq_neg.1 h2)

/-- At `w = 1` the vertices of `K(F, 1)` are the single vertices that `F` fixes, for every `W`. -/
theorem atoms_one (Q : CoxFactor) (F : Refl) (O : Finset (CPFVtx Q.B)) :
    O ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F 1) ↔ ∃ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F v = v ∧ O = {v} := by
  classical
  have hT : ∀ v, Tmap Q.chi F 1 v = Fx Q.chi F v := fun v => by unfold Tmap; rw [act_one']
  have hv1 : ∀ v, v ∈ verts (cpf Q.cs Q.chi) ↔ {v} ∈ cpf Q.cs Q.chi := by
    intro v
    unfold verts
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self v⟩, h⟩⟩
  rw [F16.OrbitApi.mem_atoms_iff]
  constructor
  · rintro ⟨h1, ⟨v, hv⟩, h3, h4⟩
    have hO : ∀ x ∈ O, x ∈ verts (cpf Q.cs Q.chi) := fun x hx =>
      (hv1 x).2 ((cpf_isComplex Q.cs Q.chi).2 _ h1 _ (Finset.singleton_subset_iff.2 hx))
    by_cases hf : Fx Q.chi F v = v
    · refine ⟨v, hO v hv, hf, (h4 {v} ((hv1 v).1 (hO v hv)) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v) ?_).symm⟩
      rw [Finset.image_singleton, hT, hf]
    · exfalso
      have hu : Fx Q.chi F v ∈ O := by
        have : Tmap Q.chi F 1 v ∈ O.image (Tmap Q.chi F 1) := Finset.mem_image_of_mem _ hv
        rw [h3, hT] at this; exact this
      have hp := (fixed_iff Q F (hO v hv)).2 hf
      let a : LTJ.Vt Q := ⟨v, hO v hv⟩
      let b : LTJ.Vt Q := ⟨Fx Q.chi F v, hO _ hu⟩
      have hab : a ≠ b := fun h => hf (congrArg Subtype.val h).symm
      have hs : ({a, b} : Finset (LTJ.Vt Q)) ∈ LTJ.Xc Q := by
        rw [HXLTJAux.mem_xc]
        refine (cpf_isComplex Q.cs Q.chi).2 _ h1 _ fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        rcases Finset.mem_insert.1 hy with h | h
        · rw [h]; exact hv
        · rw [Finset.mem_singleton.1 h]; exact hu
      have h5 := (span_flat_rank Q hs).2
      rw [Finset.card_pair hab] at h5
      have h6 : P7P410.spanF Q {a, b} ≤ Submodule.span ℝ {v.pt} := by
        unfold P7P410.spanF CAPNUX.spanOf
        rw [Submodule.span_le]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact Submodule.mem_span_singleton_self _
        · rw [Finset.mem_singleton.1 h]
          change (Fx Q.chi F v).pt ∈ _
          rw [hp]; exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
      have h7 := (Submodule.finrank_mono h6).trans (finrank_span_singleton (F56.Rot.pt_ne_zero Q (hO v hv))).le
      omega
  · rintro ⟨v, hv, hf, rfl⟩
    refine ⟨(hv1 v).1 hv, Finset.singleton_nonempty v, by rw [Finset.image_singleton, hT, hf], fun t _ h2 h3 _ => ?_⟩
    exact (Finset.subset_singleton_iff.1 h2).resolve_left h3.ne_empty

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (k l : B)

noncomputable def Dt (x y : ℝ) : B →₀ ℝ := x • simpleRoot k + y • simpleRoot l

theorem Dt_k (hkl : k ≠ l) (x y : ℝ) : Dt k l x y k = x := by simp [Dt, simpleRoot, hkl.symm]
theorem Dt_l (hkl : k ≠ l) (x y : ℝ) : Dt k l x y l = y := by simp [Dt, simpleRoot, hkl]

variable (hM : M k l = 4)
include hM

theorem form_kl : F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot l) = -(√2 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
  push_cast
  rw [Real.cos_pi_div_four]

theorem form_lk : F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot k) = -(√2 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, M.symmetric, hM]
  push_cast
  rw [Real.cos_pi_div_four]

theorem sk (x y : ℝ) : CoxeterSystem.geometricRepresentation cs (cs.simple k) (Dt k l x y) = Dt k l (-x + √2 * y) y := by
  rw [F16.Glue.geometricRepresentation_simple_apply]
  unfold Dt
  rw [map_add, map_smul, map_smul, F16.Glue.geometricForm_simpleRoot_self, form_kl k l hM]
  simp only [smul_eq_mul]
  module

theorem sl (x y : ℝ) : CoxeterSystem.geometricRepresentation cs (cs.simple l) (Dt k l x y) = Dt k l x (-y + √2 * x) := by
  rw [F16.Glue.geometricRepresentation_simple_apply]
  unfold Dt
  rw [map_add, map_smul, map_smul, F16.Glue.geometricForm_simpleRoot_self, form_lk k l hM]
  simp only [smul_eq_mul]
  module

omit hM in
theorem neg_Dt (x y : ℝ) : Dt k l (-x) (-y) = -Dt k l x y := by unfold Dt; module

/-- The four points of the orbit. -/
noncomputable def P4 : Finset (B →₀ ℝ) := {Dt k l 1 (√2 / 2), Dt k l (-1) (-(√2 / 2)), Dt k l 0 (√2 / 2), Dt k l 0 (-(√2 / 2))}

omit hM in
theorem P4_card (hkl : k ≠ l) : (P4 k l).card = 4 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have ne : ∀ x y x' y' : ℝ, (x ≠ x' ∨ y ≠ y') → Dt k l x y ≠ Dt k l x' y' := by
    intro x y x' y' h h1
    rcases h with h | h
    · apply h; rw [← Dt_k k l hkl x y, h1, Dt_k k l hkl]
    · apply h; rw [← Dt_l k l hkl x y, h1, Dt_l k l hkl]
  unfold P4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · rw [Finset.mem_singleton]; exact ne _ _ _ _ (Or.inr (by intro h; linarith))
  · rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact ne _ _ _ _ (Or.inl (by norm_num)) h
    · exact ne _ _ _ _ (Or.inl (by norm_num)) h
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact ne _ _ _ _ (Or.inl (by norm_num)) h
    · exact ne _ _ _ _ (Or.inl (by norm_num)) h
    · exact ne _ _ _ _ (Or.inl (by norm_num)) h

theorem P4_orbit (hc : ∀ i, i = k ∨ i = l) (p₀ : B →₀ ℝ) (h0 : p₀ ∈ P4 k l) (p : B →₀ ℝ) :
    p ∈ P4 k l ↔ ∃ u : W, p = CoxeterSystem.geometricRepresentation cs u p₀ := by
  have hr : √2 * (√2 / 2) = 1 := by have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
  have a1 : CoxeterSystem.geometricRepresentation cs (cs.simple k) (Dt k l 1 (√2 / 2)) = Dt k l 0 (√2 / 2) := by
    rw [sk cs k l hM, hr]; congr 1; ring
  have a2 : CoxeterSystem.geometricRepresentation cs (cs.simple k) (Dt k l 0 (√2 / 2)) = Dt k l 1 (√2 / 2) := by
    rw [sk cs k l hM, hr]; congr 1; ring
  have a3 : CoxeterSystem.geometricRepresentation cs (cs.simple l) (Dt k l 1 (√2 / 2)) = Dt k l 1 (√2 / 2) := by
    rw [sl cs k l hM]; congr 1; ring
  have a4 : CoxeterSystem.geometricRepresentation cs (cs.simple l) (Dt k l 0 (√2 / 2)) = Dt k l 0 (-(√2 / 2)) := by
    rw [sl cs k l hM]; congr 1; ring
  have n1 : Dt k l (-1) (-(√2 / 2)) = -Dt k l 1 (√2 / 2) := neg_Dt k l _ _
  have n0 : Dt k l 0 (-(√2 / 2)) = -Dt k l 0 (√2 / 2) := by rw [← neg_Dt, neg_zero]
  have mem : ∀ q, q ∈ P4 k l ↔ q = Dt k l 1 (√2 / 2) ∨ q = -Dt k l 1 (√2 / 2) ∨ q = Dt k l 0 (√2 / 2) ∨ q = -Dt k l 0 (√2 / 2) := by
    intro q; unfold P4; rw [n1, n0]; simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [n0] at a4
  have cl : ∀ i, ∀ q ∈ P4 k l, CoxeterSystem.geometricRepresentation cs (cs.simple i) q ∈ P4 k l := by
    intro i q hq
    rw [mem] at hq ⊢
    rcases hc i with rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · rw [a1]; simp
    · rw [map_neg, a1]; simp
    · rw [a2]; simp
    · rw [map_neg, a2]; simp
    · rw [a3]; simp
    · rw [map_neg, a3]; simp
    · rw [a4]; simp
    · rw [map_neg, a4]; simp
  have tr : ∀ q ∈ P4 k l, ∃ u : W, q = CoxeterSystem.geometricRepresentation cs u (Dt k l 0 (√2 / 2)) := by
    intro q hq
    rw [mem] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨cs.simple k, a2.symm⟩
    · exact ⟨cs.simple k * cs.simple l, by rw [map_mul, Module.End.mul_apply, a4, map_neg, a2]⟩
    · exact ⟨1, by rw [map_one]; rfl⟩
    · exact ⟨cs.simple l, a4.symm⟩
  constructor
  · intro hp
    obtain ⟨u, hu⟩ := tr p hp
    obtain ⟨u₀, hu₀⟩ := tr p₀ h0
    refine ⟨u * u₀⁻¹, ?_⟩
    rw [hu, hu₀, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  · rintro ⟨u, rfl⟩
    induction u using cs.simple_induction_left with
    | one => rw [map_one]; exact h0
    | mul_simple_left w i ih => rw [map_mul, Module.End.mul_apply]; exact cl i _ ih

omit hM [Finite W] in
theorem prod_one (χ : Bicolouring cs) (hc : ∀ i, i = k ∨ i = l) (hkl : χ.colour k ≠ χ.colour l) : χ.prod (χ.colour k) = cs.simple k := by
  have h : ∀ (s : Finset B) (hs : s = {k}) (cm : Set.Pairwise (s : Set B) fun a b => Commute (cs.simple a) (cs.simple b)),
      s.noncommProd cs.simple cm = cs.simple k := by
    intro s hs cm; subst hs; exact Finset.noncommProd_singleton _ _
  refine h _ ?_ _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h1; rcases hc i with h2 | h2
    · exact h2
    · rw [h2] at h1; exact absurd h1.symm hkl
  · rintro rfl; rfl

theorem xv_mem (χ : Bicolouring cs) (hc : ∀ i, i = k ∨ i = l) (hkl : k ≠ l) : xv χ (-simpleRoot k) ∈ P4 k l := by
  have hr : √2 * (√2 / 2) = 1 := by have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
  have hcol : χ.colour k ≠ χ.colour l := by
    intro h; have := F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hkl h; omega
  have pk := prod_one cs k l χ hc hcol
  have pl := prod_one cs l k χ (fun i => (hc i).symm) hcol.symm
  cases hk : χ.colour k
  · have hl : χ.colour l = true := by
      cases h : χ.colour l
      · exact absurd (hk.trans h.symm) hcol
      · rfl
    rw [hk] at pk; rw [hl] at pl
    have : xv χ (-simpleRoot k) = Dt k l 0 (√2 / 2) := by
      rw [F44.Bridge.xv_eq_iff, pk, pl, map_mul, Module.End.mul_apply, sk cs k l hM, sl cs k l hM]
      have e : -(√2 / 2) + √2 * (-0 + √2 * (√2 / 2)) = √2 / 2 := by rw [hr]; ring
      rw [e, hr]
      unfold Dt; module
    rw [this]; unfold P4; simp
  · have hl : χ.colour l = false := by
      cases h : χ.colour l
      · rfl
      · exact absurd (hk.trans h.symm) hcol
    rw [hk] at pk; rw [hl] at pl
    have : xv χ (-simpleRoot k) = Dt k l (-1) (-(√2 / 2)) := by
      rw [F44.Bridge.xv_eq_iff, pk, pl, map_mul, Module.End.mul_apply, sl cs k l hM, sk cs k l hM]
      have e : -(-(√2 / 2)) + √2 * (-1) = -(√2 / 2) := by ring
      have e' : -(-1) + √2 * (-(√2 / 2)) = 0 := by rw [mul_neg, hr]; ring
      rw [e, e']
      unfold Dt; module
    rw [this]; unfold P4; simp
end Two

theorem fixed_two (Q : CoxFactor) (F : Refl) (k l : Q.B) (hkl : k ≠ l) (hc : ∀ i, i = k ∨ i = l) (hM : Q.M k l = 4)
    (hF : Q.chi.colour k = P7REFL.fixCls F) (v : CPFVtx Q.B) :
    (v ∈ verts (cpf Q.cs Q.chi) ∧ Fx Q.chi F v = v) ↔ v.root = -simpleRoot k ∧ v.pt ∈ P4 k l := by
  have hcol : Q.chi.colour k ≠ Q.chi.colour l := by
    intro h; have := F16.Glue.coxeterMatrix_eq_two_of_colour_eq Q.chi hkl h; omega
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, h3, h4⟩ := (fixed_iff Q F h1).1.1 h2
    have hik : i = k := by
      rcases hc i with h | h
      · exact h
      · rw [h, ← hF] at h3; exact absurd h3.symm hcol
    subst hik
    obtain ⟨-, u, h5⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 h1
    exact ⟨h4, (P4_orbit Q.cs i l hM hc _ (xv_mem Q.cs i l hM Q.chi hc hkl) _).2 ⟨u, by rw [h5, h4]⟩⟩
  · rintro ⟨h1, h2⟩
    have h3 : v ∈ verts (cpf Q.cs Q.chi) := by
      obtain ⟨u, hu⟩ := (P4_orbit Q.cs k l hM hc _ (xv_mem Q.cs k l hM Q.chi hc hkl) _).1 h2
      refine (F44.Vert.mem_verts_cpf Q.cs Q.chi v).2 ⟨?_, u, by rw [hu, h1]⟩
      rw [h1, F16.CpfApi.mem_aPos]
      exact Or.inr ⟨k, rfl⟩
    exact ⟨h3, (fixed_iff Q F h3).1.2 ⟨k, hF, h1⟩⟩

theorem verts_iff (Q : CoxFactor) (F : Refl) (k l : Q.B) (hkl : k ≠ l) (hc : ∀ i, i = k ∨ i = l) (hM : Q.M k l = 4)
    (hF : Q.chi.colour k = P7REFL.fixCls F) (O : AtomOf (CPFVtx Q.B)) :
    O ∈ verts (Kfw Q.cs Q.chi F 1) ↔ ∃ y ∈ P4 k l, O = ⟨{⟨-simpleRoot k, y⟩}⟩ := by
  unfold Kfw
  rw [F16.OrbitApi.verts_orbitC, Finset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨v, h1, h2, rfl⟩ := (atoms_one Q F s).1 hs
    obtain ⟨h3, h4⟩ := (fixed_two Q F k l hkl hc hM hF v).1 ⟨h1, h2⟩
    exact ⟨v.pt, h4, by rw [← h3]; rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := (fixed_two Q F k l hkl hc hM hF ⟨-simpleRoot k, y⟩).2 ⟨rfl, hy⟩
    exact ⟨_, (atoms_one Q F _).2 ⟨_, h1, h2, rfl⟩, rfl⟩

theorem span_atom (Q : CoxFactor) (v : CPFVtx Q.B) : CAPNUX.spanOf Q {v} = Submodule.span ℝ {v.pt} := by
  unfold CAPNUX.spanOf; congr 1; ext x; simp [eq_comm]

theorem card4 (Q : CoxFactor) (F : Refl) (k l : Q.B) (hkl : k ≠ l) (hc : ∀ i, i = k ∨ i = l) (hM : Q.M k l = 4)
    (hF : Q.chi.colour k = P7REFL.fixCls F) : (verts (Kfw Q.cs Q.chi F 1)).card = 4 := by
  classical
  have e : verts (Kfw Q.cs Q.chi F 1) = (P4 k l).image fun y => (⟨{⟨-simpleRoot k, y⟩}⟩ : AtomOf (CPFVtx Q.B)) := by
    ext O
    rw [verts_iff Q F k l hkl hc hM hF, Finset.mem_image]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, h2.symm⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, h2.symm⟩⟩
  rw [e, Finset.card_image_of_injective, P4_card k l hkl]
  intro y y' h
  exact congrArg CPFVtx.pt (Finset.singleton_injective (congrArg AtomOf.val h))

theorem lines (Q : CoxFactor) (k l : Q.B) (hkl : k ≠ l) (y y' : Q.B →₀ ℝ) (hy : y ∈ P4 k l) (hy' : y' ∈ P4 l k) :
    Submodule.span ℝ {y} ≠ Submodule.span ℝ {y'} := by
  intro h
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (0 : ℝ) < √2 := by positivity
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self y)
  have g : y k * y' l = y l * y' k := by
    rw [← hr]; simp only [Finsupp.smul_apply, smul_eq_mul]; ring
  simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hy hy'
  rcases hy with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;>
    rw [Dt_k k l hkl, Dt_l k l hkl, Dt_k l k hkl.symm, Dt_l l k hkl.symm] at g <;> nlinarith

theorem b2lines : B2LINES := by
  classical
  refine ⟨fun Q w => ⟨fun F => perm Q F w, ⟨empty_mem Q, bot_iff Q⟩, fun gS gSR _ _ => ?_⟩, ?_⟩
  · rw [aX_bot, aX_bot]; ring
  intro Q i j hij hc hM
  have hM' : Q.M j i = 4 := (Q.M.symmetric _ _).trans hM
  have hc' : ∀ k, k = j ∨ k = i := fun k => (hc k).symm
  have hcol : Q.chi.colour i ≠ Q.chi.colour j := by
    intro h; have := F16.Glue.coxeterMatrix_eq_two_of_colour_eq Q.chi hij h; omega
  -- the node `k` of the class that `F` fixes
  obtain ⟨k, l, hkl, hck, hMk, hk, hl⟩ : ∃ k l : Q.B, k ≠ l ∧ (∀ a, a = k ∨ a = l) ∧ Q.M k l = 4 ∧ Q.chi.colour k = false ∧ Q.chi.colour l = true := by
    cases h1 : Q.chi.colour i <;> cases h2 : Q.chi.colour j
    · exact absurd (h1.trans h2.symm) hcol
    · exact ⟨i, j, hij, hc, hM, h1, h2⟩
    · exact ⟨j, i, hij.symm, hc', hM', h2, h1⟩
    · exact absurd (h1.trans h2.symm) hcol
  have hMl : Q.M l k = 4 := (Q.M.symmetric _ _).trans hMk
  have hcl : ∀ a, a = l ∨ a = k := fun a => (hck a).symm
  have vS := verts_iff Q Refl.S k l hkl hck hMk hk
  have vR := verts_iff Q Refl.SR l k hkl.symm hcl hMl hl
  have hcard : Fintype.card Q.B = 2 := by
    rw [← Finset.card_univ, show (Finset.univ : Finset Q.B) = {k, l} by ext a; simpa using hck a, Finset.card_pair hkl]
  have rk : ∀ F : Refl, ∀ O ∈ verts (Kfw Q.cs Q.chi F 1), Module.finrank ℝ (CAPNUX.spanOf Q O.val) = 1 := by
    intro F O hO
    unfold Kfw at hO
    rw [F16.OrbitApi.verts_orbitC, Finset.mem_map] at hO
    obtain ⟨s, hs, rfl⟩ := hO
    obtain ⟨v, h1, -, rfl⟩ := (atoms_one Q F s).1 hs
    exact (congrArg (fun X : Submodule ℝ (Q.B →₀ ℝ) => Module.finrank ℝ X) (span_atom Q v)).trans (finrank_span_singleton (F56.Rot.pt_ne_zero Q h1))
  have heven : Even Q.chi.order := by
    by_contra h
    rcases HO.hodd Q (Nat.not_even_iff_odd.1 h) with ⟨-, e, he⟩ | ⟨-, p, hp, -, he⟩
    · have h1 := he i j
      rw [hM] at h1
      simp only [CoxeterMatrix.A, Matrix.of_apply] at h1
      split_ifs at h1 <;> omega
    · have := he i j hij
      rw [hM] at this
      rw [← this] at hp
      exact absurd hp (by decide)
  refine ⟨card4 Q _ k l hkl hck hMk hk, card4 Q _ l k hkl.symm hcl hMl hl, rk, fun O hO O' hO' => ?_, fun a => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (vS O).1 hO
    obtain ⟨y', hy', rfl⟩ := (vR O').1 hO'
    change CAPNUX.spanOf Q {_} ≠ CAPNUX.spanOf Q {_}
    rw [span_atom, span_atom]
    exact lines Q k l hkl y y' hy hy'
  · -- the line of a simple root is the line of a vertex
    obtain ⟨b, hab, hcb, hMb⟩ : ∃ b : Q.B, b ≠ a ∧ (∀ c, c = b ∨ c = a) ∧ Q.M b a = 4 := by
      rcases hck a with rfl | rfl
      · exact ⟨l, hkl.symm, hcl, hMl⟩
      · exact ⟨k, hkl, hck, hMk⟩
    have h2 : (√2 / 2 : ℝ) ≠ 0 := by positivity
    have hX : Submodule.span ℝ {(simpleRoot a : Q.B →₀ ℝ)} = Submodule.span ℝ {Dt b a 0 (√2 / 2)} := by
      have : Dt b a 0 (√2 / 2) = (√2 / 2 : ℝ) • (simpleRoot a : Q.B →₀ ℝ) := by unfold Dt; rw [zero_smul, zero_add]
      rw [this]; exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h2) _).symm
    have hm : Dt b a 0 (√2 / 2) ∈ P4 b a := by unfold P4; simp
    obtain ⟨u, hu⟩ := (P4_orbit Q.cs b a hMb hcb _ (xv_mem Q.cs b a hMb Q.chi hcb hab) _).1 hm
    have hv : (⟨-simpleRoot b, Dt b a 0 (√2 / 2)⟩ : CPFVtx Q.B) ∈ verts (cpf Q.cs Q.chi) := by
      refine (F44.Vert.mem_verts_cpf Q.cs Q.chi _).2 ⟨?_, u, hu⟩
      rw [F16.CpfApi.mem_aPos]
      exact Or.inr ⟨b, rfl⟩
    have hfl := (((P7ROT.unitProof_P7ROT Q (by rw [hcard])).2.1).1 (Submodule.span ℝ {(simpleRoot a : Q.B →₀ ℝ)})).2 ⟨_, hv, hX⟩
    refine ⟨hfl.2, fun gS gSR h3 h4 => ?_⟩
    rw [aX_line Q _ _ gS h3 _ hfl.1, aX_line Q _ _ gSR h4 _ hfl.1]
    have h5 := (ME.meas Q _ hfl.1 hfl.2 1 (by rw [map_one]; exact Submodule.map_id _)).1 heven
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5, h6]
    · left; norm_num
    · right; norm_num
end B2
end

/-! ### RO -/
section
open Finset F1 F16 FUSS P1OF
attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

namespace RO
section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)

open Classical in
/-- The number of steps from the label `(b, 1)` to `(R b, 1)`. -/
noncomputable def st (b : B →₀ ℝ) : ℕ := if b ∈ positiveRoots cs then m else 1

noncomputable def tm (cs : CoxeterSystem M W) (R : (B →₀ ℝ) → (B →₀ ℝ)) (m : ℕ) (b : B →₀ ℝ) (j : ℕ) : ℕ := ∑ i ∈ range j, st (cs := cs) m (R^[i] b)

variable (hm : 1 ≤ m)
include hm

theorem st_pos (b : B →₀ ℝ) : 0 < st (cs := cs) m b := by unfold st; split_ifs <;> omega

theorem inside (b : B →₀ ℝ) (t : ℕ) (ht : t < st (cs := cs) m b) : (rotP χ m)^[t] (b, 1) = (b, t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hb : b ∈ positiveRoots cs := by
      by_contra h
      unfold st at ht; rw [ite_eq_right h] at ht; omega
    unfold st at ht; rw [ite_eq_left hb] at ht
    unfold rotP
    rw [ite_eq_left ⟨hb, by change t + 1 < m; omega⟩]

theorem step (b : B →₀ ℝ) : (rotP χ m)^[st (cs := cs) m b] (b, 1) = (RP χ b, 1) := by
  have h0 := st_pos (cs := cs) m hm b
  obtain ⟨t, ht⟩ : ∃ t, st (cs := cs) m b = t + 1 := ⟨st (cs := cs) m b - 1, by omega⟩
  rw [ht, Function.iterate_succ_apply', inside χ m hm b t (by omega)]
  unfold rotP
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  change t + 1 < m at h2
  unfold st at ht; rw [ite_eq_left h1] at ht; omega

theorem run (b : B →₀ ℝ) (j : ℕ) : (rotP χ m)^[tm cs (RP χ) m b j] (b, 1) = ((RP χ)^[j] b, 1) := by
  induction j with
  | zero => simp [tm]
  | succ j ih =>
    unfold tm at ih ⊢
    rw [Finset.sum_range_succ, add_comm, Function.iterate_add_apply, ih, step χ m hm, Function.iterate_succ_apply']

theorem back (k : ℕ) : ∀ b b' : B →₀ ℝ, (rotP χ m)^[k] (b, 1) = (b', 1) → ∃ j, k = tm cs (RP χ) m b j ∧ (RP χ)^[j] b = b' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b b' h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, by simp [tm], congrArg Prod.fst h⟩
    rcases Nat.lt_or_ge k (st (cs := cs) m b) with h1 | h1
    · rw [inside χ m hm b k h1] at h
      have := congrArg Prod.snd h
      change k + 1 = 1 at this
      omega
    · have h0 := st_pos (cs := cs) m hm b
      obtain ⟨r, rfl⟩ : ∃ r, k = r + st (cs := cs) m b := ⟨k - st (cs := cs) m b, by omega⟩
      rw [Function.iterate_add_apply, step χ m hm] at h
      obtain ⟨j, h2, h3⟩ := ih r (by omega) _ _ h
      refine ⟨j + 1, ?_, by rw [Function.iterate_succ_apply]; exact h3⟩
      unfold tm at h2 ⊢
      rw [Finset.sum_range_succ', h2]
      rfl

theorem tm_mono (b : B →₀ ℝ) {i j : ℕ} (h : i ≤ j) : tm cs (RP χ) m b i ≤ tm cs (RP χ) m b j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

open Classical in
omit hm in
theorem tm_eq (b : B →₀ ℝ) (p ν : ℕ) (h : ((range p).filter fun i => (RP χ)^[i] b ∉ positiveRoots cs).card = ν) (hν : ν ≤ p) :
    tm cs (RP χ) m b p = m * (p - ν) + ν := by
  classical
  unfold tm st
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have h1 := Finset.card_filter_add_card_filter_not (s := range p) (fun i => (RP χ)^[i] b ∈ positiveRoots cs)
  rw [Finset.card_range] at h1
  have h' : ((range p).filter fun i => ¬ (RP χ)^[i] b ∈ positiveRoots cs).card = ν := by convert h
  rw [h'] at h1 ⊢
  have h2 : ((range p).filter fun i => (RP χ)^[i] b ∈ positiveRoots cs).card = p - ν := by omega
  rw [h2]
end

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem RP_swap : RP χ = Rphi (P1T51B.swapC χ) := P1F1.RP_eq_Rphi_swap χ

theorem neg_notpos (i : B) : (-simpleRoot i : B →₀ ℝ) ∉ positiveRoots cs := by
  intro h
  have := h.2 i
  simp [simpleRoot] at this
  linarith

/-- The data of one orbit of `R` on the roots: the period `p`, and the time of one turn of `R_m`. -/
theorem orbit (hir : IsIrreducible M) (m : ℕ) (b : B →₀ ℝ) (hb : b ∈ aPos cs) :
    (Function.minimalPeriod (RP χ) b = χ.order + 2 ∧ tm cs (RP χ) m b (Function.minimalPeriod (RP χ) b) = m * χ.order + 2) ∨
    (2 * Function.minimalPeriod (RP χ) b = χ.order + 2 ∧ 2 * tm cs (RP χ) m b (Function.minimalPeriod (RP χ) b) = m * χ.order + 2) := by
  classical
  have hmap : ∀ i, (RP χ)^[i] b ∈ aPos cs := by
    intro i
    induction i with
    | zero => exact hb
    | succ i ih => rw [Function.iterate_succ_apply', congrFun (RP_swap χ) _]; exact F47.Shared.rphi_mem_aPos cs _ ih
  have hord : (P1T51B.swapC χ).order = χ.order := HXP1L41Aux.swap_order χ
  have h59 := P5L59B.unitProof_P5L59B.1 B W M cs hir (P1T51B.swapC χ) b hb
  rw [← RP_swap, hord] at h59
  set p := Function.minimalPeriod (RP χ) b with hp
  -- the times at which the orbit is at a negative simple root
  have key : ∀ N : Finset B, P5L59B.negs (P1T51B.swapC χ) b = ↑N → 0 < p →
      ((range p).filter fun i => (RP χ)^[i] b ∉ positiveRoots cs).card = N.card := by
    intro N hN hp0
    have h1 : ((range p).filter fun i => (RP χ)^[i] b ∉ positiveRoots cs).image (fun i => (RP χ)^[i] b) = N.image fun i => -simpleRoot i := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨h2, h3⟩, rfl⟩
        obtain ⟨l, hl⟩ := ((F16.CpfApi.mem_aPos cs _).1 (hmap i)).resolve_left h3
        refine ⟨l, ?_, hl.symm⟩
        have : l ∈ P5L59B.negs (P1T51B.swapC χ) b := ⟨i, by rw [← RP_swap]; exact hl⟩
        rw [hN] at this; exact this
      · rintro ⟨l, hl, rfl⟩
        have : l ∈ P5L59B.negs (P1T51B.swapC χ) b := by rw [hN]; exact hl
        obtain ⟨k, hk⟩ := this
        rw [← RP_swap] at hk
        have h2 : (RP χ)^[k % p] b = -simpleRoot l := by rw [← hk]; exact Function.iterate_mod_minimalPeriod_eq
        exact ⟨k % p, ⟨Nat.mod_lt _ hp0, by rw [h2]; exact neg_notpos l⟩, h2⟩
    have h2 : Set.InjOn (fun i => (RP χ)^[i] b) ↑((range p).filter fun i => (RP χ)^[i] b ∉ positiveRoots cs) := by
      intro i hi j hj hij
      have hi' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi' hj').1 hij
    rw [← Finset.card_image_of_injOn h2, h1, Finset.card_image_of_injective]
    intro i j hij
    have := neg_injective hij
    exact Finsupp.single_left_injective one_ne_zero this
  rcases h59 with ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩
  · left
    refine ⟨h2, ?_⟩
    rw [tm_eq χ m b p 2 (by rw [key {i, P5L59B.iot cs i} (by rw [h3]; simp) (by omega), Finset.card_pair h1.symm]) (by omega), h2]
    rfl
  · right
    refine ⟨h2, ?_⟩
    rw [tm_eq χ m b p 1 (by rw [key {i} (by rw [h3]; simp) (by omega), Finset.card_singleton]) (by omega)]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq] at h2 ⊢
    have h4 : χ.order = 2 * q := by omega
    rw [h4, Nat.add_sub_cancel]; ring
end

theorem rmord : RMORD := by
  classical
  intro B W _ _ M _ _ cs hir χ m hm
  let Q : F18.CoxFactor := ⟨B, M, W, cs, P1T51B.swapC χ, hir⟩
  have hord : (P1T51B.swapC χ).order = χ.order := HXP1L41Aux.swap_order χ
  have hR : RP χ = Rphi (P1T51B.swapC χ) := RP_swap χ
  obtain ⟨-, r1, r2, -⟩ := P7ROTL.unitProof_P7ROTL Q
  have hroot : ∀ (k : ℕ) (v : CPFVtx B), ((Rx (P1T51B.swapC χ))^[k] v).root = (RP χ)^[k] v.root := by
    intro k v
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hR]; rfl
  have hvert : ∀ b ∈ aPos cs, (⟨b, xv (P1T51B.swapC χ) b⟩ : CPFVtx B) ∈ verts (cpf cs (P1T51B.swapC χ)) := fun b hb =>
    (F44.Vert.mem_verts_cpf cs _ _).2 ⟨hb, 1, by rw [F16.Glue.geometricRepresentation_one_apply]⟩
  -- a label is reached from the label of the same root and colour `1`
  have hlab : ∀ (T : ℕ), (∀ b ∈ aPos cs, (rotP χ m)^[T] (b, 1) = (b, 1)) → ∀ a ∈ labelsM cs m, (rotP χ m)^[T] a = a := by
    rintro T hT ⟨x, k⟩ ha
    obtain ⟨h1, h2, h3⟩ := (HXP1L41Aux.label_iff m x k).1 ha
    have hx : x ∈ aPos cs := (F16.CpfApi.mem_aPos cs x).2 (h3.imp id fun h => h.1)
    have h4 : (rotP χ m)^[k - 1] (x, 1) = (x, k) := by
      rw [inside χ m hm x (k - 1) ?_, Nat.sub_add_cancel h1]
      unfold st
      rcases h3 with h3 | ⟨-, rfl⟩
      · rw [ite_eq_left h3]; omega
      · split_ifs <;> omega
    rw [← h4, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hT x hx]
  have hlab1 : ∀ b ∈ aPos cs, ((b, 1) : (B →₀ ℝ) × ℕ) ∈ labelsM cs m := fun b hb =>
    (HXP1L41Aux.label_iff m b 1).2 ⟨le_rfl, hm, ((F16.CpfApi.mem_aPos cs b).1 hb).imp id fun h => ⟨h, rfl⟩⟩
  -- the time of one turn is the period
  have hturn : ∀ b, (rotP χ m)^[tm cs (RP χ) m b (Function.minimalPeriod (RP χ) b)] (b, 1) = (b, 1) := by
    intro b; rw [run χ m hm, Function.iterate_minimalPeriod]
  have hmin : ∀ b, ∀ k, 0 < k → (rotP χ m)^[k] (b, 1) = (b, 1) → tm cs (RP χ) m b (Function.minimalPeriod (RP χ) b) ≤ k := by
    intro b k hk h
    obtain ⟨j, h1, h2⟩ := back χ m hm k b b h
    have hj : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [tm] at h1; omega
      · exact hj
    rw [h1]
    exact tm_mono χ m hm b (Nat.le_of_dvd hj (Function.IsPeriodicPt.minimalPeriod_dvd h2))
  obtain ⟨i₀⟩ := hir.1
  have hi₀ : (-simpleRoot i₀ : B →₀ ℝ) ∈ aPos cs := (F16.CpfApi.mem_aPos cs _).2 (Or.inr ⟨i₀, rfl⟩)
  constructor
  · intro hz
    -- every orbit is short
    have hshort : ∀ b ∈ aPos cs, 2 * tm cs (RP χ) m b (Function.minimalPeriod (RP χ) b) = m * χ.order + 2 := by
      intro b hb
      rcases orbit χ hir m b hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exfalso
        have h3 := (r1 hz).2.2 _ (hvert b hb)
        change {a | ∃ k : ℕ, a = ((Rx (P1T51B.swapC χ))^[k] ⟨b, xv (P1T51B.swapC χ) b⟩).root}.ncard = ((P1T51B.swapC χ).order + 2) / 2 at h3
        simp only [hroot, hord] at h3
        have h4 : {a | ∃ k : ℕ, a = (RP χ)^[k] b} = ↑((range (χ.order + 2)).image fun k => (RP χ)^[k] b) := by
          ext x
          simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨k % (χ.order + 2), Nat.mod_lt _ (by omega), by rw [← h1]; exact Function.iterate_mod_minimalPeriod_eq⟩
          · rintro ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
        rw [h4, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range] at h3
        · omega
        · intro i hi j hj hij
          rw [Finset.coe_range, Set.mem_Iio] at hi hj
          exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [h1]; exact hi) (by rw [h1]; exact hj)).1 hij
      · exact h2
    have h0 := hshort _ hi₀
    refine ⟨⟨tm cs (RP χ) m (-simpleRoot i₀) (Function.minimalPeriod (RP χ) (-simpleRoot i₀)), by omega⟩, ⟨by omega, hlab _ fun b hb => ?_⟩, ?_⟩
    · have := hshort b hb
      rw [show (m * χ.order + 2) / 2 = tm cs (RP χ) m b (Function.minimalPeriod (RP χ) b) by omega]
      exact hturn b
    · rintro k ⟨hk, h⟩
      have := hmin _ k hk (h _ (hlab1 _ hi₀))
      omega
  · intro hz
    -- one orbit is long
    obtain ⟨b, hb, hlong⟩ : ∃ b ∈ aPos cs, tm cs (RP χ) m b (Function.minimalPeriod (RP χ) b) = m * χ.order + 2 := by
      by_contra hno
      push Not at hno
      have hall : ∀ b ∈ aPos cs, 2 * Function.minimalPeriod (RP χ) b = χ.order + 2 := by
        intro b hb
        rcases orbit χ hir m b hb with ⟨-, h1⟩ | ⟨h2, -⟩
        · exact absurd h1 (hno b hb)
        · exact h2
      have h1 := hall _ hi₀
      obtain ⟨v, hv, hne⟩ := (r2 hz).2 (Function.minimalPeriod (RP χ) (-simpleRoot i₀)) (by omega) (by
        change _ < (P1T51B.swapC χ).order + 2; rw [hord]; omega)
      apply hne
      change ((Rx (P1T51B.swapC χ))^[_] v).root = v.root
      rw [hroot]
      have h2 := hall v.root ((F44.Vert.mem_verts_cpf cs _ _).1 hv).1
      rw [show Function.minimalPeriod (RP χ) (-simpleRoot i₀) = Function.minimalPeriod (RP χ) v.root by omega]
      exact Function.iterate_minimalPeriod
    refine ⟨⟨by omega, hlab _ fun b' hb' => ?_⟩, ?_⟩
    · rcases orbit χ hir m b' hb' with ⟨-, h1⟩ | ⟨-, h1⟩
      · rw [← h1]; exact hturn b'
      · rw [← h1, two_mul, Function.iterate_add_apply, hturn, hturn]
    · rintro k ⟨hk, h⟩
      rw [← hlong]
      exact hmin b k hk (h _ (hlab1 b hb))
end RO
end

theorem unitProof_REM7 : UNIT_REM7 :=
  ⟨A2.negroot, S2.halftxt, MI.lexcomp, A2.halfblk, krcox, ext, h1zero, notint, A1.a1basis, FL.facestab, GR.grtr, rotmod, HO.hodd, D4.main, ME.meas, MI.ewsplit, SX.slices, SX.xsum, A3.a3lines, PW.powers, PW.halfrot, CX.coxsum, ER.everyring, B2.b2lines, RO.rmord⟩

end REM7
