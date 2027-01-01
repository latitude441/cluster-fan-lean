/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0b
public import Library.Steps.G3w
public import Library.Steps.R7
public import Library.Steps.E4ab
public import Library.Steps.W2
public import Library.Steps.W3
public import Library.Steps.K1
public import Library.Steps.K6ap
public import Library.Steps.K6c
public import Library.Steps.K3p
public import Library.Steps.T3c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace K6B

open F26

/--
the face `[S, g]` is stable under `F ∘ w`: `F S = S`, `w g λ_b = -g λ_{F b}` for the labels `b ∈ S` that are not fixed
negative simple labels (`b ∉ {-α_j :
The faces of `K(F, w)` are the pairs `[S, g]` with this condition. -/
def IsStable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (w g : W) (S : Finset (B →₀ ℝ)) : Prop :=
  E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) ∧
    (∀ b ∈ S, (∀ j : B, χ.colour j = e → b ≠ -simpleRoot j) →
      CoxeterSystem.geometricRepresentation cs w
          (CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b)) =
        -CoxeterSystem.geometricRepresentation cs g
          (E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b))) ∧
    (∀ j : B, χ.colour j = e → -simpleRoot j ∈ S →
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)) =
        CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j))

/-- a label set `S` is *free* if it holds no fixed negative simple label `-α_j`, `j ∈ J` (`J` = the
colour class `e` of `χ`). -/
def IsFree {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Prop :=
  ∀ j : B, χ.colour j = e → -simpleRoot j ∉ S

def InAq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w gq : W) (k : B) : Prop :=
  χ.colour k = e ∧
    CoxeterSystem.geometricRepresentation cs (R0B.conj w gq) (TWM.fundW M k) = TWM.fundW M k

/-- `I' = I \ A_q` as an index type: the indices `i` with `¬ InAq`. -/
abbrev Iprime {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w gq : W) : Type :=
  {i : B // ¬ InAq cs χ e w gq i}

/-- `T ↦ T`: a vector of `V' = V_{I'}` (coordinates in the simple roots `α_i`, `i ∈ I'`) read as the vector of
`V` with the same coordinates at `I'` and `0` at `A_q` (`Finsupp.mapDomain` of the inclusion `I' → I`). -/
noncomputable def emb {B : Type} {P : B → Prop} (b : {i : B // P i} →₀ ℝ) : B →₀ ℝ :=
  Finsupp.mapDomain Subtype.val b

open Classical in
/-- the labels `-α_k`, `k ∈ A_q` (the set `A'` of all of them), the `A_q` of "`A_q ∪ T`". -/
noncomputable def AqLabels {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w gq : W) : Finset (B →₀ ℝ) :=
  (Finset.univ.filter (fun k : B => InAq cs χ e w gq k)).image (fun k => -simpleRoot k)

/-- a face of the block of `(q, u)`: -/
def IsBlockFace {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p : Finset (B →₀ ℝ) × W) : Prop :=
  R0.IsFree χ e p.1 ∧ p.2 ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u p.2 p.1

open Classical in
/--
Then `T ↦ T` (`emb`) is a bijection from the free faces `[S, g_q h]` (`h ∈ G`) of `U_q` onto the faces `[T, h2]` of the
block of `(W', q', u)` (`ψ h2 = h`): (i) every free face of `U_q` is `emb T` for a face of the block; (ii) every face of
the block gives a free face of `U_q`; (iii) two faces of the block are equal iff their images are equal faces of `U_q`;
(iv) with the same atoms; (v) `A_q ∪ T` is new at `q` iff `T` is new (for `q'`). -/
def UNIT_K6B : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    -- U_q has a face [S, g_q h] (h ∈ G) that is new at q
    (∃ h : W, CoxeterSystem.geometricRepresentation cs h q = q ∧
      ∃ S ∈ F16.gammaC (Glue.toF16 χ), IsStable χ e w (gq * h) S ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    -- q' the orthogonal projection of q to V' = V_{I'}
    ∀ q' : B →₀ ℝ, (∀ k : B, InAq cs χ e w gq k → q' k = 0) →
      (∀ i : B, ¬ InAq cs χ e w gq i → E1.formP M (simpleRoot i) (q - q') = 0) →
    -- W' = W_{I'} as its own Coxeter system, with the colouring (J \ A_q) ⊔ J'
    ∀ (W2 : Type) [Group W2] [Finite W2] (M2 : CoxeterMatrix (Iprime cs χ e w gq)) (cs2 : CoxeterSystem M2 W2),
      (∀ i j : Iprime cs χ e w gq, M2 i j = M i.1 j.1) →
    ∀ ψ : W2 →* W, Function.Injective ψ → (∀ i : Iprime cs χ e w gq, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ χ2 : Bicolouring cs2, (∀ i : Iprime cs χ e w gq, χ2.colour i = χ.colour i.1) →
    ∀ q2 : Iprime cs χ e w gq →₀ ℝ, emb q2 = q' →
    ∀ u2 : W2, ψ u2 = R0B.conj w gq →
      -- (i) every free face [S, g_q h] of U_q is T ↦ T of a face [T, h2] of the block, ψ h2 = h
      (∀ h : W, CoxeterSystem.geometricRepresentation cs h q = q → ∀ S ∈ F16.gammaC (Glue.toF16 χ),
        IsStable χ e w (gq * h) S → IsFree χ e S →
        ∃ T : Finset (Iprime cs χ e w gq →₀ ℝ), S = T.image emb ∧
          ∃ h2 : W2, ψ h2 = h ∧ IsBlockFace χ2 e q2 u2 (T, h2)) ∧
      -- (ii) every face [T, h2] of the block gives the free face [T, g_q ψ h2] of U_q
      (∀ (T : Finset (Iprime cs χ e w gq →₀ ℝ)) (h2 : W2), IsBlockFace χ2 e q2 u2 (T, h2) →
        CoxeterSystem.geometricRepresentation cs (ψ h2) q = q ∧ T.image emb ∈ F16.gammaC (Glue.toF16 χ) ∧
          IsStable χ e w (gq * ψ h2) (T.image emb) ∧ IsFree χ e (T.image emb)) ∧
      -- (iii) [T, h2] = [T, h2'] in the block iff [T, g_q ψ h2] = [T, g_q ψ h2'] in U_q
      (∀ (T : Finset (Iprime cs χ e w gq →₀ ℝ)) (h2 h2' : W2),
        IsBlockFace χ2 e q2 u2 (T, h2) → IsBlockFace χ2 e q2 u2 (T, h2') →
        ((∀ b ∈ T, CoxeterSystem.geometricRepresentation cs2 h2 (E1.lamP (Glue.toF16 χ2) e b) =
            CoxeterSystem.geometricRepresentation cs2 h2' (E1.lamP (Glue.toF16 χ2) e b)) ↔
          (∀ b ∈ T.image emb, CoxeterSystem.geometricRepresentation cs (gq * ψ h2) (E1.lamP (Glue.toF16 χ) e b) =
            CoxeterSystem.geometricRepresentation cs (gq * ψ h2') (E1.lamP (Glue.toF16 χ) e b)))) ∧
      -- (iv) the same atoms
      (∀ T : Finset (Iprime cs χ e w gq →₀ ℝ), R0.IsFree χ2 e T →
        R3.atoms χ e (T.image emb) = (R3.atoms χ2 e T).image (fun o => o.image emb)) ∧
      -- (v) A_q ∪ T is new at q iff T is new (for q')
      (∀ (T : Finset (Iprime cs χ e w gq →₀ ℝ)) (h2 : W2), IsBlockFace χ2 e q2 u2 (T, h2) →
        (R7.IsNew χ e q (AqLabels cs χ e w gq ∪ T.image emb) ↔ R7.IsNew χ2 e q2 T))

end K6B

namespace K6BPAux

open F26

section Form

variable {B : Type} {M : CoxeterMatrix B}

theorem fadd (x u v : B →₀ ℝ) : E1.formP M x (u + v) = E1.formP M x u + E1.formP M x v := by
  unfold E1.formP
  rw [map_add]
  ring

theorem fsub (x u v : B →₀ ℝ) : E1.formP M x (u - v) = E1.formP M x u - E1.formP M x v := by
  unfold E1.formP
  rw [map_sub]
  ring

theorem fsmul (x : B →₀ ℝ) (r : ℝ) (u : B →₀ ℝ) : E1.formP M x (r • u) = r * E1.formP M x u := by
  unfold E1.formP
  rw [map_smul, smul_eq_mul]
  ring

theorem fneg (x u : B →₀ ℝ) : E1.formP M x (-u) = -E1.formP M x u := by
  unfold E1.formP
  rw [map_neg]
  ring

theorem fsymm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by
  unfold E1.formP
  rw [F16.Glue.geometricForm_comm]

theorem fsubl (u v x : B →₀ ℝ) : E1.formP M (u - v) x = E1.formP M u x - E1.formP M v x := by
  rw [fsymm, fsub, fsymm x u, fsymm x v]

theorem fsmull (r : ℝ) (u x : B →₀ ℝ) : E1.formP M (r • u) x = r * E1.formP M u x := by
  rw [fsymm, fsmul, fsymm x u]

theorem fnegl (u x : B →₀ ℝ) : E1.formP M (-u) x = -E1.formP M u x := by
  rw [fsymm, fneg, fsymm x u]

/-- `(γ, c μ + v) = c (γ, μ) + (γ, v)`. -/
theorem fexp (γ μ v : B →₀ ℝ) (c : ℝ) : E1.formP M γ (c • μ + v) = c * E1.formP M γ μ + E1.formP M γ v := by
  rw [fadd, fsmul]

theorem mem_cc (y : B →₀ ℝ) : y ∈ F8.closedChamber M ↔ ∀ i, 0 ≤ E1.formP M (simpleRoot i) y := by
  constructor
  · intro h i
    have h1 : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y := h i
    unfold E1.formP
    exact mul_nonneg (by norm_num) h1
  · intro h
    show ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y
    intro i
    have h1 := h i
    unfold E1.formP at h1
    have h2 : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y := by linarith
    exact h2

end Form

section Cox

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem mul_apply (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (a * b) v =
      CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs b v) :=
  F26.Glue.geometricRepresentation_mul_apply cs a b v

theorem inv_apply_apply (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs a⁻¹ (CoxeterSystem.geometricRepresentation cs a v) = v :=
  F26.Glue.geometricRepresentation_inv_apply_apply cs a v

theorem apply_inv_apply (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs a⁻¹ v) = v :=
  F26.Glue.geometricRepresentation_apply_inv_apply cs a v

/-- The form is `W`-invariant. -/
theorem formP_inv (cs : CoxeterSystem M W) (x : W) (a b : B →₀ ℝ) :
    E1.formP M (CoxeterSystem.geometricRepresentation cs x a) (CoxeterSystem.geometricRepresentation cs x b) =
      E1.formP M a b := by
  have h := F26.Glue.geometricForm_geometricRepresentation cs x a b
  unfold E1.formP
  exact congrArg (fun t => 2 * t) h

theorem form_conj (cs : CoxeterSystem M W) (w : W) (a v : B →₀ ℝ) :
    E1.formP M a (CoxeterSystem.geometricRepresentation cs w v) =
      E1.formP M (CoxeterSystem.geometricRepresentation cs w⁻¹ a) v := by
  rw [← formP_inv cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ a) v, apply_inv_apply]

theorem mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F26.Glue.geometricRepresentation_mem_roots cs w hβ

end Cox

end K6BPAux

namespace K6BP

open F26 K6B

open Classical in

def P1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    -- U_q has a face [S, g_q h] (h ∈ G) that is new at q
    (∃ h : W, CoxeterSystem.geometricRepresentation cs h q = q ∧
      ∃ S ∈ F16.gammaC (Glue.toF16 χ), IsStable χ e w (gq * h) S ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    -- q' the orthogonal projection of q to V' = V_{I'}
    ∀ q' : B →₀ ℝ, (∀ k : B, InAq cs χ e w gq k → q' k = 0) →
      (∀ i : B, ¬ InAq cs χ e w gq i → E1.formP M (simpleRoot i) (q - q') = 0) →
    -- W' = W_{I'} as its own Coxeter system, with the colouring (J \ A_q) ⊔ J'
    ∀ (W2 : Type) [Group W2] [Finite W2] (M2 : CoxeterMatrix (Iprime cs χ e w gq)) (cs2 : CoxeterSystem M2 W2),
      (∀ i j : Iprime cs χ e w gq, M2 i j = M i.1 j.1) →
    ∀ ψ : W2 →* W, Function.Injective ψ → (∀ i : Iprime cs χ e w gq, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ χ2 : Bicolouring cs2, (∀ i : Iprime cs χ e w gq, χ2.colour i = χ.colour i.1) →
    ∀ q2 : Iprime cs χ e w gq →₀ ℝ, emb q2 = q' →
    ∀ u2 : W2, ψ u2 = R0B.conj w gq →
      (∀ h : W, CoxeterSystem.geometricRepresentation cs h q = q → ∀ S ∈ F16.gammaC (Glue.toF16 χ),
        IsStable χ e w (gq * h) S → IsFree χ e S →
        ∃ T : Finset (Iprime cs χ e w gq →₀ ℝ), S = T.image emb ∧
          ∃ h2 : W2, ψ h2 = h ∧ IsBlockFace χ2 e q2 u2 (T, h2))

open Classical in

def P2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    -- U_q has a face [S, g_q h] (h ∈ G) that is new at q
    (∃ h : W, CoxeterSystem.geometricRepresentation cs h q = q ∧
      ∃ S ∈ F16.gammaC (Glue.toF16 χ), IsStable χ e w (gq * h) S ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    -- q' the orthogonal projection of q to V' = V_{I'}
    ∀ q' : B →₀ ℝ, (∀ k : B, InAq cs χ e w gq k → q' k = 0) →
      (∀ i : B, ¬ InAq cs χ e w gq i → E1.formP M (simpleRoot i) (q - q') = 0) →
    -- W' = W_{I'} as its own Coxeter system, with the colouring (J \ A_q) ⊔ J'
    ∀ (W2 : Type) [Group W2] [Finite W2] (M2 : CoxeterMatrix (Iprime cs χ e w gq)) (cs2 : CoxeterSystem M2 W2),
      (∀ i j : Iprime cs χ e w gq, M2 i j = M i.1 j.1) →
    ∀ ψ : W2 →* W, Function.Injective ψ → (∀ i : Iprime cs χ e w gq, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ χ2 : Bicolouring cs2, (∀ i : Iprime cs χ e w gq, χ2.colour i = χ.colour i.1) →
    ∀ q2 : Iprime cs χ e w gq →₀ ℝ, emb q2 = q' →
    ∀ u2 : W2, ψ u2 = R0B.conj w gq →
      (∀ (T : Finset (Iprime cs χ e w gq →₀ ℝ)) (h2 : W2), IsBlockFace χ2 e q2 u2 (T, h2) →
        CoxeterSystem.geometricRepresentation cs (ψ h2) q = q ∧ T.image emb ∈ F16.gammaC (Glue.toF16 χ) ∧
          IsStable χ e w (gq * ψ h2) (T.image emb) ∧ IsFree χ e (T.image emb))

open Classical in

def P3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    -- U_q has a face [S, g_q h] (h ∈ G) that is new at q
    (∃ h : W, CoxeterSystem.geometricRepresentation cs h q = q ∧
      ∃ S ∈ F16.gammaC (Glue.toF16 χ), IsStable χ e w (gq * h) S ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    -- q' the orthogonal projection of q to V' = V_{I'}
    ∀ q' : B →₀ ℝ, (∀ k : B, InAq cs χ e w gq k → q' k = 0) →
      (∀ i : B, ¬ InAq cs χ e w gq i → E1.formP M (simpleRoot i) (q - q') = 0) →
    -- W' = W_{I'} as its own Coxeter system, with the colouring (J \ A_q) ⊔ J'
    ∀ (W2 : Type) [Group W2] [Finite W2] (M2 : CoxeterMatrix (Iprime cs χ e w gq)) (cs2 : CoxeterSystem M2 W2),
      (∀ i j : Iprime cs χ e w gq, M2 i j = M i.1 j.1) →
    ∀ ψ : W2 →* W, Function.Injective ψ → (∀ i : Iprime cs χ e w gq, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ χ2 : Bicolouring cs2, (∀ i : Iprime cs χ e w gq, χ2.colour i = χ.colour i.1) →
    ∀ q2 : Iprime cs χ e w gq →₀ ℝ, emb q2 = q' →
    ∀ u2 : W2, ψ u2 = R0B.conj w gq →
      (∀ (T : Finset (Iprime cs χ e w gq →₀ ℝ)) (h2 h2' : W2),
        IsBlockFace χ2 e q2 u2 (T, h2) → IsBlockFace χ2 e q2 u2 (T, h2') →
        ((∀ b ∈ T, CoxeterSystem.geometricRepresentation cs2 h2 (E1.lamP (Glue.toF16 χ2) e b) =
            CoxeterSystem.geometricRepresentation cs2 h2' (E1.lamP (Glue.toF16 χ2) e b)) ↔
          (∀ b ∈ T.image emb, CoxeterSystem.geometricRepresentation cs (gq * ψ h2) (E1.lamP (Glue.toF16 χ) e b) =
            CoxeterSystem.geometricRepresentation cs (gq * ψ h2') (E1.lamP (Glue.toF16 χ) e b))))

open Classical in

def P4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    -- U_q has a face [S, g_q h] (h ∈ G) that is new at q
    (∃ h : W, CoxeterSystem.geometricRepresentation cs h q = q ∧
      ∃ S ∈ F16.gammaC (Glue.toF16 χ), IsStable χ e w (gq * h) S ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    -- q' the orthogonal projection of q to V' = V_{I'}
    ∀ q' : B →₀ ℝ, (∀ k : B, InAq cs χ e w gq k → q' k = 0) →
      (∀ i : B, ¬ InAq cs χ e w gq i → E1.formP M (simpleRoot i) (q - q') = 0) →
    -- W' = W_{I'} as its own Coxeter system, with the colouring (J \ A_q) ⊔ J'
    ∀ (W2 : Type) [Group W2] [Finite W2] (M2 : CoxeterMatrix (Iprime cs χ e w gq)) (cs2 : CoxeterSystem M2 W2),
      (∀ i j : Iprime cs χ e w gq, M2 i j = M i.1 j.1) →
    ∀ ψ : W2 →* W, Function.Injective ψ → (∀ i : Iprime cs χ e w gq, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ χ2 : Bicolouring cs2, (∀ i : Iprime cs χ e w gq, χ2.colour i = χ.colour i.1) →
    ∀ q2 : Iprime cs χ e w gq →₀ ℝ, emb q2 = q' →
    ∀ u2 : W2, ψ u2 = R0B.conj w gq →
      (∀ T : Finset (Iprime cs χ e w gq →₀ ℝ), R0.IsFree χ2 e T →
        R3.atoms χ e (T.image emb) = (R3.atoms χ2 e T).image (fun o => o.image emb))

open Classical in

def P5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    -- U_q has a face [S, g_q h] (h ∈ G) that is new at q
    (∃ h : W, CoxeterSystem.geometricRepresentation cs h q = q ∧
      ∃ S ∈ F16.gammaC (Glue.toF16 χ), IsStable χ e w (gq * h) S ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    -- q' the orthogonal projection of q to V' = V_{I'}
    ∀ q' : B →₀ ℝ, (∀ k : B, InAq cs χ e w gq k → q' k = 0) →
      (∀ i : B, ¬ InAq cs χ e w gq i → E1.formP M (simpleRoot i) (q - q') = 0) →
    -- W' = W_{I'} as its own Coxeter system, with the colouring (J \ A_q) ⊔ J'
    ∀ (W2 : Type) [Group W2] [Finite W2] (M2 : CoxeterMatrix (Iprime cs χ e w gq)) (cs2 : CoxeterSystem M2 W2),
      (∀ i j : Iprime cs χ e w gq, M2 i j = M i.1 j.1) →
    ∀ ψ : W2 →* W, Function.Injective ψ → (∀ i : Iprime cs χ e w gq, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ χ2 : Bicolouring cs2, (∀ i : Iprime cs χ e w gq, χ2.colour i = χ.colour i.1) →
    ∀ q2 : Iprime cs χ e w gq →₀ ℝ, emb q2 = q' →
    ∀ u2 : W2, ψ u2 = R0B.conj w gq →
      (∀ (T : Finset (Iprime cs χ e w gq →₀ ℝ)) (h2 : W2), IsBlockFace χ2 e q2 u2 (T, h2) →
        (R7.IsNew χ e q (AqLabels cs χ e w gq ∪ T.image emb) ↔ R7.IsNew χ2 e q2 T))

theorem unit_of_pieces (h1 : P1) (h2 : P2) (h3 : P3) (h4 : P4) (h5 : P5) : K6B.UNIT_K6B := by
  intro B W _ M _ _ cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 _ _ M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2
  exact ⟨h1 B W M cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2, h2 B W M cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2, h3 B W M cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2, h4 B W M cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2, h5 B W M cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2⟩

end K6BP

namespace K6BPAux

open F26

/-! ### The shared facts: `emb` is linear and injective, the form and the representation commute with it -/

section Emb

variable {B : Type} {P : B → Prop}

theorem emb_apply (x : {i : B // P i} →₀ ℝ) (i : {i : B // P i}) : K6B.emb x i.1 = x i :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i

theorem emb_apply_not (x : {i : B // P i} →₀ ℝ) (k : B) (hk : ¬ P k) : K6B.emb x k = 0 := by
  unfold K6B.emb
  apply Finsupp.mapDomain_notin_range
  rintro ⟨i, rfl⟩
  exact hk i.2

theorem emb_injective : Function.Injective (fun x : {i : B // P i} →₀ ℝ => K6B.emb x) := by
  intro x y h
  exact Finsupp.mapDomain_injective Subtype.val_injective h

theorem emb_add (x y : {i : B // P i} →₀ ℝ) : K6B.emb (x + y) = K6B.emb x + K6B.emb y :=
  Finsupp.mapDomain_add

theorem emb_sub (x y : {i : B // P i} →₀ ℝ) : K6B.emb (x - y) = K6B.emb x - K6B.emb y :=
  Finsupp.mapDomain_sub

theorem emb_neg (x : {i : B // P i} →₀ ℝ) : K6B.emb (-x) = -K6B.emb x := by
  rw [neg_eq_zero_sub, emb_sub, neg_eq_zero_sub]
  unfold K6B.emb
  rw [Finsupp.mapDomain_zero]

theorem emb_smul (c : ℝ) (x : {i : B // P i} →₀ ℝ) : K6B.emb (c • x) = c • K6B.emb x :=
  Finsupp.mapDomain_smul c x

theorem emb_simple (i : {i : B // P i}) : K6B.emb (simpleRoot i) = simpleRoot i.1 :=
  Finsupp.mapDomain_single

theorem emb_simple16 (i : {i : B // P i}) : K6B.emb (F16.simpleRoot i) = F16.simpleRoot i.1 :=
  Finsupp.mapDomain_single

/-- `(α_i, emb x)` in `W` is `(α_i, x)` in `W'` (the matrix of `W'` is the restriction). -/
theorem form_emb {M : CoxeterMatrix B} {M2 : CoxeterMatrix {i : B // P i}} (hM : ∀ i j, M2 i j = M i.1 j.1)
    (i : {i : B // P i}) (x : {i : B // P i} →₀ ℝ) :
    E1.formP M (simpleRoot i.1) (K6B.emb x) = E1.formP M2 (simpleRoot i) x := by
  unfold E1.formP F16.CoxeterMatrix.geometricForm K6B.emb simpleRoot
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
    Finsupp.linearCombination_mapDomain]
  congr 3
  funext j
  simp only [Function.comp, hM]

theorem form_emb16 {M : CoxeterMatrix B} {M2 : CoxeterMatrix {i : B // P i}} (hM : ∀ i j, M2 i j = M i.1 j.1)
    (i : {i : B // P i}) (x : {i : B // P i} →₀ ℝ) :
    E1.formP M (F16.simpleRoot i.1) (K6B.emb x) = E1.formP M2 (F16.simpleRoot i) x :=
  form_emb hM i x

end Emb

section Rep

variable {B W W2 : Type} {M : CoxeterMatrix B} [Group W] [Group W2] {P : B → Prop}
  {M2 : CoxeterMatrix {i : B // P i}}

theorem simple_apply' (cs : CoxeterSystem M W) (i : B) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) x = x - E1.formP M (simpleRoot i) x • simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_apply cs i x

/-- The shared fact of the representation: `ψ g (emb x) = emb (g x)`. -/
theorem rep_emb (cs : CoxeterSystem M W) (cs2 : CoxeterSystem M2 W2) (hM : ∀ i j, M2 i j = M i.1 j.1)
    (ψ : W2 →* W) (hψs : ∀ i, ψ (cs2.simple i) = cs.simple i.1) (g : W2) (x : {i : B // P i} →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (ψ g) (K6B.emb x) =
      K6B.emb (CoxeterSystem.geometricRepresentation cs2 g x) := by
  revert x
  refine cs2.simple_induction_left (p := fun g => ∀ x : {i : B // P i} →₀ ℝ,
    CoxeterSystem.geometricRepresentation cs (ψ g) (K6B.emb x) =
      K6B.emb (CoxeterSystem.geometricRepresentation cs2 g x)) g ?_ ?_
  · intro x
    simp only [map_one, Module.End.one_apply]
  · intro g i ih x
    rw [map_mul, hψs, F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply, ih,
      simple_apply' cs, simple_apply' cs2, emb_sub, emb_smul, form_emb hM, emb_simple]

/-- `ψ g` fixes every vector orthogonal to the simple roots of `I'`. -/
theorem rep_fix_orth (cs : CoxeterSystem M W) (cs2 : CoxeterSystem M2 W2)
    (ψ : W2 →* W) (hψs : ∀ i, ψ (cs2.simple i) = cs.simple i.1) (g : W2) (ν : B →₀ ℝ)
    (hν : ∀ i : {i : B // P i}, E1.formP M (simpleRoot i.1) ν = 0) :
    CoxeterSystem.geometricRepresentation cs (ψ g) ν = ν := by
  refine cs2.simple_induction_left (p := fun g => CoxeterSystem.geometricRepresentation cs (ψ g) ν = ν) g ?_ ?_
  · simp only [map_one, Module.End.one_apply]
  · intro g i ih
    show CoxeterSystem.geometricRepresentation cs (ψ (cs2.simple i * g)) ν = ν
    rw [map_mul, hψs, F26.Glue.geometricRepresentation_mul_apply, ih, simple_apply' cs, hν i, zero_smul, sub_zero]

end Rep

section Lam

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem fsum (x : B →₀ ℝ) (f : B → B →₀ ℝ) :
    E1.formP M x (∑ i, f i) = ∑ i, E1.formP M x (f i) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]

/-- `(α_k, λ_x) = ± x_k`: `x_k` for `k ∈ J`, `-x_k` for `k ∈ J'`. -/
theorem form_simple_lam (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (e : Bool) (x : B →₀ ℝ) (k : B) :
    E1.formP M (simpleRoot k) (E1.lamP χ e x) = if χ.colour k = e then x k else -x k := by
  classical
  unfold E1.lamP
  rw [fsum]
  have hw : ∀ i, E1.formP M (simpleRoot k) (TWM.fundW M i) = if k = i then 1 else 0 := by
    intro i
    rw [fsymm, HXE1Aux.weight_pair cs i (simpleRoot k)]
    unfold simpleRoot
    rw [Finsupp.single_apply]
  simp only [fsmul, hw, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

end Lam

section Flab

variable {B W W2 : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Group W2] [Finite W] [Finite W2]
  {P : B → Prop} [Fintype {i : B // P i}] {M2 : CoxeterMatrix {i : B // P i}}

/-- `F` commutes with `emb` when every node outside `I'` has the colour `e` (so `J' ⊆ I'`). -/
theorem Flab_emb {cs : CoxeterSystem M W} {cs2 : CoxeterSystem M2 W2} (hM : ∀ i j, M2 i j = M i.1 j.1)
    (χ : Bicolouring cs) (χ2 : Bicolouring cs2) (e : Bool) (hχ : ∀ i, χ2.colour i = χ.colour i.1)
    (hP : ∀ k, ¬ P k → χ.colour k = e) (b : {i : B // P i} →₀ ℝ) :
    E3A.Flab (Glue.toF16 χ) e (K6B.emb b) = K6B.emb (E3A.Flab (Glue.toF16 χ2) e b) := by
  have c1 : ∀ k, (Glue.toF16 χ).colour k = χ.colour k := fun _ => rfl
  have c2 : ∀ k, (Glue.toF16 χ2).colour k = χ2.colour k := fun _ => rfl
  unfold E3A.Flab
  by_cases h2 : ∃ j : {i : B // P i}, (Glue.toF16 χ2).colour j = e ∧ b = -F16.simpleRoot j
  · obtain ⟨j, hj, rfl⟩ := h2
    have h1 : ∃ j' : B, (Glue.toF16 χ).colour j' = e ∧ K6B.emb (-F16.simpleRoot j) = -F16.simpleRoot j' :=
      ⟨j.1, by rw [c1, ← hχ, ← c2]; exact hj, by rw [emb_neg, emb_simple16]⟩
    rw [if_pos h1, if_pos ⟨j, hj, rfl⟩]
  · have h1 : ¬ ∃ j' : B, (Glue.toF16 χ).colour j' = e ∧ K6B.emb b = -F16.simpleRoot j' := by
      rintro ⟨j', hj', heq⟩
      by_cases hPj : P j'
      · apply h2
        refine ⟨⟨j', hPj⟩, by rw [c2, hχ, ← c1]; exact hj', ?_⟩
        apply emb_injective
        show K6B.emb b = K6B.emb (-F16.simpleRoot (⟨j', hPj⟩ : {i : B // P i}))
        rw [heq, emb_neg, emb_simple16]
      · have := congrArg (fun v => v j') heq
        simp only [emb_apply_not _ _ hPj, Finsupp.neg_apply] at this
        unfold F16.simpleRoot at this
        simp at this
    rw [if_neg h1, if_neg h2]
    ext k
    by_cases hk : χ.colour k = !e
    · have hPk : P k := by
        by_contra hn
        have := hP k hn
        rw [this] at hk
        cases e <;> simp at hk
      obtain ⟨i, rfl⟩ : ∃ i : {i : B // P i}, i.1 = k := ⟨⟨k, hPk⟩, rfl⟩
      rw [HXE1Aux.cJ_coord_same (Glue.toF16 χ) (!e) _ i.1 (by rw [c1]; exact hk), emb_apply, emb_apply,
        HXE1Aux.cJ_coord_same (Glue.toF16 χ2) (!e) _ i (by rw [c2, hχ]; exact hk), form_emb16 hM]
    · have hk' : χ.colour k = !!e := by
        cases h : χ.colour k <;> cases e <;> simp_all
      rw [HXE1Aux.cJ_coord_other (Glue.toF16 χ) (!e) _ k (by rw [c1]; exact hk')]
      by_cases hPk : P k
      · obtain ⟨i, rfl⟩ : ∃ i : {i : B // P i}, i.1 = k := ⟨⟨k, hPk⟩, rfl⟩
        rw [emb_apply, emb_apply, HXE1Aux.cJ_coord_other (Glue.toF16 χ2) (!e) _ i (by rw [c2, hχ]; exact hk')]
      · rw [emb_apply_not _ _ hPk, emb_apply_not _ _ hPk]

end Flab

end K6BPAux

namespace K6BP

open F26 K6B

open Classical in
/-- the nodes outside `I'` are in
`A_q ⊆ J`, so the orbit `{b, F b}` goes to the orbit `{emb b, F (emb b)}`. -/
theorem p4 : P4 := by
  intro B W _ M _ _ cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 _ _ M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2
  intro T _
  have hP : ∀ k, ¬ ¬ InAq cs χ e w gq k → χ.colour k = e := fun k hk => (not_not.mp hk).1
  have hF := fun b => K6BPAux.Flab_emb hM χ χ2 e hχ hP b
  ext o
  simp only [R3.atoms, Finset.mem_image, exists_exists_and_eq_and]
  refine exists_congr (fun b => and_congr_right (fun _ => ?_))
  rw [hF b]
  constructor
  · rintro rfl
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy | hy, rfl⟩ <;> simp [hy]
    · rintro (rfl | rfl)
      · exact ⟨b, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
  · rintro rfl
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨b, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨y, hy | hy, rfl⟩ <;> simp [hy]

end K6BP

namespace K6BPAux

open F26

section Nu

variable {B W W2 : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Group W2] [Finite W] [Finite W2]
  {P : B → Prop} [Fintype {i : B // P i}] {M2 : CoxeterMatrix {i : B // P i}}

/-- `ν_b = λ_{emb b} - emb λ'_b` is orthogonal to the simple roots of `I'` (the paper's `ν_b`). -/
theorem nu_orth {cs : CoxeterSystem M W} {cs2 : CoxeterSystem M2 W2} (hM : ∀ i j, M2 i j = M i.1 j.1)
    (χ : Bicolouring cs) (χ2 : Bicolouring cs2) (e : Bool) (hχ : ∀ i, χ2.colour i = χ.colour i.1)
    (b : {i : B // P i} →₀ ℝ) (i : {i : B // P i}) :
    E1.formP M (simpleRoot i.1)
      (E1.lamP (Glue.toF16 χ) e (K6B.emb b) - K6B.emb (E1.lamP (Glue.toF16 χ2) e b)) = 0 := by
  rw [fsub, form_simple_lam cs (Glue.toF16 χ) e (K6B.emb b) i.1, form_emb hM,
    form_simple_lam cs2 (Glue.toF16 χ2) e b i, emb_apply]
  show (if χ.colour i.1 = e then b i else -b i) - (if χ2.colour i = e then b i else -b i) = 0
  rw [hχ i, sub_self]

/-- `ψ g λ_{emb b} = emb (g λ'_b) + ν_b`. -/
theorem rep_lam {cs : CoxeterSystem M W} {cs2 : CoxeterSystem M2 W2} (hM : ∀ i j, M2 i j = M i.1 j.1)
    (ψ : W2 →* W) (hψs : ∀ i, ψ (cs2.simple i) = cs.simple i.1)
    (χ : Bicolouring cs) (χ2 : Bicolouring cs2) (e : Bool) (hχ : ∀ i, χ2.colour i = χ.colour i.1)
    (g : W2) (b : {i : B // P i} →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (ψ g) (E1.lamP (Glue.toF16 χ) e (K6B.emb b)) =
      K6B.emb (CoxeterSystem.geometricRepresentation cs2 g (E1.lamP (Glue.toF16 χ2) e b)) +
        (E1.lamP (Glue.toF16 χ) e (K6B.emb b) - K6B.emb (E1.lamP (Glue.toF16 χ2) e b)) := by
  have hsplit : E1.lamP (Glue.toF16 χ) e (K6B.emb b) =
      K6B.emb (E1.lamP (Glue.toF16 χ2) e b) +
        (E1.lamP (Glue.toF16 χ) e (K6B.emb b) - K6B.emb (E1.lamP (Glue.toF16 χ2) e b)) := by abel
  conv_lhs => rw [hsplit]
  rw [map_add, rep_emb cs cs2 hM ψ hψs, rep_fix_orth cs cs2 ψ hψs g _ (nu_orth hM χ χ2 e hχ b)]

end Nu

end K6BPAux

namespace K6BP

open F26 K6B

open Classical in

theorem p3 : P3 := by
  intro B W _ M _ _ cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 _ _ M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2
  intro T h2 h2' _ _
  have key : ∀ (g : W2) (b : Iprime cs χ e w gq →₀ ℝ),
      CoxeterSystem.geometricRepresentation cs (gq * ψ g) (E1.lamP (Glue.toF16 χ) e (emb b)) =
        CoxeterSystem.geometricRepresentation cs gq
          (emb (CoxeterSystem.geometricRepresentation cs2 g (E1.lamP (Glue.toF16 χ2) e b)) +
            (E1.lamP (Glue.toF16 χ) e (emb b) - emb (E1.lamP (Glue.toF16 χ2) e b))) := by
    intro g b
    rw [F26.Glue.geometricRepresentation_mul_apply, K6BPAux.rep_lam hM ψ hψs χ χ2 e hχ g b]
  constructor
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [key, key, h a ha]
  · intro h b hb
    have h1 := h (emb b) (Finset.mem_image_of_mem _ hb)
    rw [key, key] at h1
    have h3 := congrArg (CoxeterSystem.geometricRepresentation cs gq⁻¹) h1
    rw [F26.Glue.geometricRepresentation_inv_apply_apply, F26.Glue.geometricRepresentation_inv_apply_apply] at h3
    exact K6BPAux.emb_injective (add_right_cancel h3)

end K6BP

namespace K6BPAux

open F26

section Five

variable {B W W2 : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Group W2] [Finite W] [Finite W2]
  {P : B → Prop} {M2 : CoxeterMatrix {i : B // P i}}

/-- The form in the first argument through `emb`: -/
theorem form_emb_left (hM : ∀ i j, M2 i j = M i.1 j.1) (Y : B →₀ ℝ) (Y2 : {i : B // P i} →₀ ℝ)
    (hY : ∀ i : {i : B // P i}, E1.formP M (simpleRoot i.1) Y = E1.formP M2 (simpleRoot i) Y2)
    (x : {i : B // P i} →₀ ℝ) : E1.formP M (K6B.emb x) Y = E1.formP M2 x Y2 := by
  induction x using Finsupp.induction_linear with
  | zero =>
    have h0 : K6B.emb (0 : {i : B // P i} →₀ ℝ) = 0 := Finsupp.mapDomain_zero
    rw [h0]
    unfold E1.formP
    simp
  | add x y hx hy =>
    rw [emb_add, fsymm, fadd, fsymm Y, fsymm Y, hx, hy, fsymm (M := M2) (x + y), fadd, fsymm (M := M2) Y2 x,
      fsymm (M := M2) Y2 y]
  | single i c =>
    have h1 : K6B.emb (Finsupp.single i c) = c • simpleRoot i.1 := by
      unfold K6B.emb simpleRoot
      rw [Finsupp.mapDomain_single, Finsupp.smul_single_one]
    have h2 : (Finsupp.single i c : {i : B // P i} →₀ ℝ) = c • simpleRoot i := by
      unfold simpleRoot
      rw [Finsupp.smul_single_one]
    rw [h1, h2, fsmull, fsmull, hY i]

/-- `(γ, λ_x) = Σ_i ± x_i γ_i`; at `x = -α_k`, `k ∈ J`: `(γ, λ_{-α_k}) = -γ_k`. -/
theorem form_lam_negsimple (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) (k : B)
    (hk : χ.colour k = e) : E1.formP M γ (E1.lamP χ e (-simpleRoot k)) = -γ k := by
  classical
  unfold E1.lamP
  rw [fsum]
  have hw : ∀ i, E1.formP M γ (TWM.fundW M i) = γ i := by
    intro i
    rw [fsymm, HXE1Aux.weight_pair cs i γ]
  simp only [fsmul, hw]
  rw [Finset.sum_eq_single k]
  · unfold simpleRoot
    simp [hk]
  · intro i _ hik
    unfold simpleRoot
    simp [Finsupp.single_apply, Ne.symm hik]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- An image of a root of `W'` is a root of `W`. -/
theorem emb_root (cs : CoxeterSystem M W) (cs2 : CoxeterSystem M2 W2) (hM : ∀ i j, M2 i j = M i.1 j.1)
    (ψ : W2 →* W) (hψs : ∀ i, ψ (cs2.simple i) = cs.simple i.1) {γ2 : {i : B // P i} →₀ ℝ}
    (h : γ2 ∈ roots cs2) : K6B.emb γ2 ∈ roots cs := by
  obtain ⟨w2, i, rfl⟩ := h
  exact ⟨ψ w2, i.1, by rw [← emb_simple i, rep_emb cs cs2 hM ψ hψs]⟩

theorem emb_nonneg_iff (γ2 : {i : B // P i} →₀ ℝ) : (∀ k, 0 ≤ K6B.emb γ2 k) ↔ ∀ i, 0 ≤ γ2 i := by
  constructor
  · intro h i
    rw [← emb_apply]
    exact h i.1
  · intro h k
    by_cases hk : P k
    · obtain ⟨i, rfl⟩ : ∃ i : {i : B // P i}, i.1 = k := ⟨⟨k, hk⟩, rfl⟩
      rw [emb_apply]
      exact h i
    · rw [emb_apply_not _ _ hk]

end Five

end K6BPAux

namespace K6BP

open F26 K6B

/-- the roots of `W` supported on `I'` are the images of the roots
of `W' = W_{I'}` (`Φ_M = Φ ∩ V_M`, read for `W_M` as its own Coxeter system). -/
def SFroots : Prop :=
  ∀ (B W W2 : Type) [Fintype B] [Group W] [Group W2] [Finite W] [Finite W2] (M : CoxeterMatrix B) (P : B → Prop)
    (M2 : CoxeterMatrix {i : B // P i}) (cs : CoxeterSystem M W) (cs2 : CoxeterSystem M2 W2),
    (∀ i j, M2 i j = M i.1 j.1) → ∀ ψ : W2 →* W, (∀ i, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ (χ : Bicolouring cs) (χ2 : Bicolouring cs2), (∀ i, χ2.colour i = χ.colour i.1) →
    ∀ γ ∈ roots cs, (∀ k, ¬ P k → γ k = 0) → ∃ γ2 ∈ roots cs2, K6B.emb γ2 = γ

open Classical in
/-- a root orthogonal to the labels `-α_k`, `k ∈ A_q`, has
coordinate `0` on `A_q`, so it is `emb γ2` for a root `γ2` of `W'`; positivity, `(γ, q) = (γ2, q2)'` and
`(γ, λ_{emb b}) = (γ2, λ'_b)'` carry over. -/
theorem p5_of_roots (hR : SFroots) : P5 := by
  intro B W _ M _ _ cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 _ _ M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2
  intro T h2 _
  -- (γ2, q2)' = (emb γ2, q)
  have hqY : ∀ i : Iprime cs χ e w gq, E1.formP M (simpleRoot i.1) q = E1.formP M2 (simpleRoot i) q2 := by
    intro i
    have h1 := hq1 i.1 i.2
    rw [K6BPAux.fsub] at h1
    rw [← K6BPAux.form_emb hM, hq2]
    linarith
  have hq : ∀ γ2 : Iprime cs χ e w gq →₀ ℝ, E1.formP M (emb γ2) q = E1.formP M2 γ2 q2 :=
    fun γ2 => K6BPAux.form_emb_left hM q q2 hqY γ2
  have hl : ∀ (γ2 b : Iprime cs χ e w gq →₀ ℝ),
      E1.formP M (emb γ2) (E1.lamP (Glue.toF16 χ) e (emb b)) = E1.formP M2 γ2 (E1.lamP (Glue.toF16 χ2) e b) := by
    intro γ2 b
    have hY : ∀ i : Iprime cs χ e w gq, E1.formP M (simpleRoot i.1) (E1.lamP (Glue.toF16 χ) e (emb b)) =
        E1.formP M2 (simpleRoot i) (E1.lamP (Glue.toF16 χ2) e b) := by
      intro i
      have h1 := K6BPAux.nu_orth hM χ χ2 e hχ b i
      rw [K6BPAux.fsub, K6BPAux.form_emb hM] at h1
      linarith
    exact K6BPAux.form_emb_left hM _ _ hY γ2
  have hAq : ∀ k : B, InAq cs χ e w gq k → -simpleRoot k ∈ AqLabels cs χ e w gq := by
    intro k hk
    unfold AqLabels
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩
  have hAq' : ∀ b ∈ AqLabels cs χ e w gq, ∃ k, InAq cs χ e w gq k ∧ b = -simpleRoot k := by
    intro b hb
    unfold AqLabels at hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩
  constructor
  · -- LHS → RHS
    intro hL γ2 hγ2 hS2
    have hγ2' := (F26.Glue.mem_positiveRoots_iff cs2 γ2).mp hγ2.1
    apply hL (emb γ2)
    · refine ⟨(F26.Glue.mem_positiveRoots_iff cs (emb γ2)).mpr
        ⟨K6BPAux.emb_root cs cs2 hM ψ hψs hγ2'.1, (K6BPAux.emb_nonneg_iff γ2).mpr hγ2'.2⟩, ?_⟩
      rw [hq]
      exact hγ2.2
    · refine ⟨K6BPAux.emb_root cs cs2 hM ψ hψs hγ2'.1, ?_⟩
      intro b hb
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨k, hk, rfl⟩ := hAq' b hb
        rw [K6BPAux.form_lam_negsimple cs (Glue.toF16 χ) e _ k hk.1,
          K6BPAux.emb_apply_not _ _ (fun h => h hk), neg_zero]
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        rw [hl]
        exact hS2.2 a ha
  · -- RHS → LHS
    intro hR2 γ hγ hS
    have hγ' := (F26.Glue.mem_positiveRoots_iff cs γ).mp hγ.1
    have hsupp : ∀ k, ¬ ¬ InAq cs χ e w gq k → γ k = 0 := by
      intro k hk
      have hk' := not_not.mp hk
      have h1 := hS.2 (-simpleRoot k) (Finset.mem_union_left _ (hAq k hk'))
      rw [K6BPAux.form_lam_negsimple cs (Glue.toF16 χ) e _ k hk'.1] at h1
      linarith
    obtain ⟨γ2, hγ2, rfl⟩ := hR B W W2 M (fun i => ¬ InAq cs χ e w gq i) M2 cs cs2 hM ψ hψs χ χ2 hχ γ hS.1 hsupp
    apply hR2 γ2
    · refine ⟨(F26.Glue.mem_positiveRoots_iff cs2 γ2).mpr ⟨hγ2, (K6BPAux.emb_nonneg_iff γ2).mp hγ'.2⟩, ?_⟩
      rw [← hq]
      exact hγ.2
    · refine ⟨hγ2, ?_⟩
      intro b hb
      rw [← hl]
      exact hS.2 (emb b) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))

end K6BP

namespace K6BP

open F26 K6B

/-- the labels of `W_M` carried to `V` are the
labels of `W` supported on `M`): a positive root of `W` supported on `I'` is a label of `W` supported on `I'`, so the
image of a label of `W'`, which is not a negative simple root (its coordinates are `≥ 0`), so a positive root of `W'`;
a negative root is minus a positive one. -/
theorem sfroots : SFroots := by
  intro B W W2 _ _ _ _ _ M P M2 cs cs2 hM ψ hψs χ χ2 hχ γ hγ hsupp
  haveI : Fintype {i : B // P i} := Fintype.ofFinite _
  have hA := (E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) {i : B // P i} W2 M2 cs2 (Glue.toF16 χ2) Subtype.val
    Subtype.val_injective hM hχ).1
  have pos_case : ∀ β ∈ positiveRoots cs, (∀ k, ¬ P k → β k = 0) → ∃ β2 ∈ roots cs2, K6B.emb β2 = β := by
    intro β hβ hs
    have hb : β ∈ F16.aPos cs := (F16.mem_aPos cs β).mpr (Or.inl hβ)
    obtain ⟨b', hb', heq⟩ := (hA β).mpr ⟨hb, fun k hk => hs k (fun hPk => hk ⟨k, hPk⟩ rfl)⟩
    rcases (F16.mem_aPos cs2 b').mp hb' with h | ⟨i, rfl⟩
    · exact ⟨b', h.1, heq⟩
    · exfalso
      have h1 := ((F26.Glue.mem_positiveRoots_iff cs β).mp hβ).2 i.1
      rw [← heq] at h1
      have h2 : Finsupp.mapDomain Subtype.val (-F16.simpleRoot i) i.1 = -1 := by
        rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
        unfold F16.simpleRoot
        simp
      linarith
  have hd := (F26.Glue.root_nonneg_or_nonpos cs γ hγ).1
  rcases hd with hpos | hneg
  · exact pos_case γ ((F26.Glue.mem_positiveRoots_iff cs γ).mpr ⟨hγ, hpos⟩) hsupp
  · have hn : -γ ∈ positiveRoots cs := by
      refine (F26.Glue.mem_positiveRoots_iff cs (-γ)).mpr ⟨(F26.Glue.neg_mem_roots_iff cs γ).mpr hγ, ?_⟩
      intro i
      simp only [Finsupp.neg_apply]
      linarith [hneg i]
    obtain ⟨β2, hβ2, heq⟩ := pos_case (-γ) hn (fun k hk => by simp [hsupp k hk])
    refine ⟨-β2, (F26.Glue.neg_mem_roots_iff cs2 β2).mpr hβ2, ?_⟩
    rw [K6BPAux.emb_neg, heq, neg_neg]

/-- `p5_of_roots` with the shared fact on roots. -/
theorem p5 : P5 := p5_of_roots sfroots

end K6BP

namespace K6BPAux

open F26

section Two

variable {B W W2 : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Group W2] [Finite W] [Finite W2]
  {P : B → Prop} [Fintype {i : B // P i}] {M2 : CoxeterMatrix {i : B // P i}}

/-- A vector orthogonal to every simple root is `0` (the form is positive definite for finite `W`). -/
theorem eq_zero_of_orth (cs : CoxeterSystem M W) (v : B →₀ ℝ) (h : ∀ k, E1.formP M (simpleRoot k) v = 0) :
    v = 0 := by
  by_contra hv
  have h1 : 0 < F16.CoxeterMatrix.geometricForm M v v := F26.Glue.geometricForm_pos cs v hv
  have h2 : E1.formP M v v = 0 := by
    rw [HXE1Aux.expandR]
    apply Finset.sum_eq_zero
    intro l _
    rw [fsymm, show E1.formP M (F16.simpleRoot l) v = 0 from h l, mul_zero]
  unfold E1.formP at h2
  linarith

theorem lam_add_F_coord (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (e : Bool) (b : B →₀ ℝ)
    (hb : ¬ ∃ j : B, χ.colour j = e ∧ b = -F16.simpleRoot j) (l : B) (hl : χ.colour l = !e) :
    (E1.lamP χ e b + E1.lamP χ e (E3A.Flab χ e b)) l = 0 := by
  have hF : E3A.Flab χ e b = F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) b := by
    unfold E3A.Flab
    rw [if_neg hb]
  have h1 := HXE1Aux.lam_cJ χ (!e) b
  rw [HXE1Aux.lamP_not, HXE1Aux.lamP_not, Bool.not_not, map_neg, neg_neg] at h1
  have h2 : E1.lamP χ e (E3A.Flab χ e b) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (E1.lamP χ e b) := by
    rw [hF, ← h1, neg_neg]
  rw [h2, Finsupp.add_apply, Finsupp.neg_apply, HXE1Aux.cJ_coord_other χ e _ l hl]
  ring

/-- `ν_b + ν_{F b} = 0` (the paper: `M_o ∈ V'`, so `ν_{F b} = -ν_b`), for a label `b` of `W'` that is not a fixed
negative simple label, when every node outside `I'` has the colour `e`. -/
theorem nu_F {cs : CoxeterSystem M W} {cs2 : CoxeterSystem M2 W2} (hM : ∀ i j, M2 i j = M i.1 j.1)
    (χ : Bicolouring cs) (χ2 : Bicolouring cs2) (e : Bool) (hχ : ∀ i, χ2.colour i = χ.colour i.1)
    (hP : ∀ k, ¬ P k → χ.colour k = e) (b : {i : B // P i} →₀ ℝ)
    (hb : ¬ ∃ j : {i : B // P i}, (Glue.toF16 χ2).colour j = e ∧ b = -F16.simpleRoot j) :
    (E1.lamP (Glue.toF16 χ) e (K6B.emb b) - K6B.emb (E1.lamP (Glue.toF16 χ2) e b)) +
      (E1.lamP (Glue.toF16 χ) e (K6B.emb (E3A.Flab (Glue.toF16 χ2) e b)) -
        K6B.emb (E1.lamP (Glue.toF16 χ2) e (E3A.Flab (Glue.toF16 χ2) e b))) = 0 := by
  apply eq_zero_of_orth cs
  intro k
  rw [fadd]
  by_cases hk : P k
  · obtain ⟨i, rfl⟩ : ∃ i : {i : B // P i}, i.1 = k := ⟨⟨k, hk⟩, rfl⟩
    rw [nu_orth hM χ χ2 e hχ b i, nu_orth hM χ χ2 e hχ _ i, add_zero]
  · have hz : ∀ x : {i : B // P i} →₀ ℝ, E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e (K6B.emb x)) = 0 := by
      intro x
      rw [form_simple_lam cs (Glue.toF16 χ) e _ k, emb_apply_not _ _ hk]
      simp
    rw [fsub, fsub, hz, hz]
    set Z := E1.lamP (Glue.toF16 χ2) e b + E1.lamP (Glue.toF16 χ2) e (E3A.Flab (Glue.toF16 χ2) e b) with hZ
    have hZc : ∀ i : {i : B // P i}, χ2.colour i = !e → Z i = 0 :=
      fun i hi => lam_add_F_coord cs2 (Glue.toF16 χ2) e b hb i hi
    have hsum : E1.formP M (simpleRoot k) (K6B.emb Z) = 0 := by
      rw [HXE1Aux.expandR]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : P l
      · obtain ⟨i, rfl⟩ : ∃ i : {i : B // P i}, i.1 = l := ⟨⟨l, hl⟩, rfl⟩
        rw [emb_apply]
        by_cases hc : χ2.colour i = !e
        · rw [hZc i hc, zero_mul]
        · have hc' : χ.colour k = χ.colour i.1 := by
            rw [hP k hk, ← hχ i]
            cases h : χ2.colour i <;> cases e <;> simp_all
          have hne : k ≠ i.1 := fun h => hk (h ▸ i.2)
          have hG : E1.formP M (simpleRoot k) (F16.simpleRoot i.1) = 0 := HXE1Aux.G_same (Glue.toF16 χ) hne hc'
          rw [hG, mul_zero]
      · rw [emb_apply_not _ _ hl, zero_mul]
    rw [hZ, emb_add, fadd] at hsum
    linarith

end Two

end K6BPAux

namespace K6BP

open F26 K6B

open Classical in
/-- a face `[T, h2]` of the block gives the free face `[emb T, g_q ψ h2]` of `U_q`: `ψ h2` fixes
`q = emb q2 + (q - q')`; `F` commutes with
`emb`; realisation in `W'` gives the condition in `W` (`ψ h2 λ_{emb b} = emb (h2 λ'_b) + ν_b`,
`ν_{F b} = -ν_b`); no `-α_j`, `j ∈ J`, lies in `emb T`. -/
theorem p2 : P2 := by
  intro B W _ M _ _ cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 _ _ M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2
  intro T h2 hbf
  obtain ⟨hfree2, hstab, hreal⟩ := hbf
  obtain ⟨hT2, hFT2, hneg2⟩ := hfree2
  have hP : ∀ k, ¬ ¬ InAq cs χ e w gq k → χ.colour k = e := fun k hk => (not_not.mp hk).1
  have hF := fun b => K6BPAux.Flab_emb hM χ χ2 e hχ hP b
  have E := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) (Iprime cs χ e w gq) W2 M2 cs2 (Glue.toF16 χ2) Subtype.val
    Subtype.val_injective hM hχ
  -- no fixed negative simple label in T
  have hnfix : ∀ a ∈ T, ¬ ∃ j : Iprime cs χ e w gq, (Glue.toF16 χ2).colour j = e ∧ a = -F16.simpleRoot j := by
    rintro a ha ⟨j, hj, rfl⟩
    exact hneg2 j hj ha
  -- (d) IsFree
  have hfree : IsFree χ e (T.image emb) := by
    intro j hj hmem
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
    by_cases hPj : ¬ InAq cs χ e w gq j
    · apply hneg2 ⟨j, hPj⟩ (by rw [hχ]; exact hj)
      have : a = -simpleRoot (⟨j, hPj⟩ : Iprime cs χ e w gq) := by
        apply K6BPAux.emb_injective
        show emb a = emb (-simpleRoot (⟨j, hPj⟩ : Iprime cs χ e w gq))
        rw [heq, K6BPAux.emb_neg, K6BPAux.emb_simple]
      rw [← this]
      exact ha
    · have h0 : emb a j = 0 := K6BPAux.emb_apply_not a j hPj
      have h1 : (-simpleRoot j : B →₀ ℝ) j = -1 := by
        unfold simpleRoot
        simp
      rw [heq, h1] at h0
      norm_num at h0
  refine ⟨?_, ?_, ?_, hfree⟩
  · -- (a) ψ h2 fixes q
    have hν : ∀ i : Iprime cs χ e w gq, E1.formP M (simpleRoot i.1) (q - q') = 0 := fun i => hq1 i.1 i.2
    have hsplit : q = emb q2 + (q - q') := by rw [hq2]; abel
    have hstab' : CoxeterSystem.geometricRepresentation cs2 h2 q2 = q2 := hstab
    conv_lhs => rw [hsplit]
    rw [map_add, K6BPAux.rep_emb cs cs2 hM ψ hψs, hstab', K6BPAux.rep_fix_orth cs cs2 ψ hψs h2 _ hν, hq2]
    abel
  · -- (b) a cluster face of W
    rw [F16.CpfApi.mem_gammaC_iff] at hT2 ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact ((E.1 (emb a)).mp ⟨a, hT2.1 ha, rfl⟩).1
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have hab : a ≠ b := fun h => hxy (h ▸ rfl)
      exact (E.2 a (hT2.1 ha) b (hT2.1 hb)).mpr (hT2.2 a ha b hb hab)
  · -- (c) stable under F ∘ w
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.coe_image, Set.image_image]
      have : (fun x => E3A.Flab (Glue.toF16 χ) e (emb x)) = (fun x => emb (E3A.Flab (Glue.toF16 χ2) e x)) := by
        funext x
        exact hF x
      rw [this, ← Set.image_image (fun x => emb x) (E3A.Flab (Glue.toF16 χ2) e), hFT2]
    · intro x hx _
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have hwg : w * gq = gq * R0B.conj w gq := by unfold R0B.conj; group
      have hr := hreal a ha
      unfold R0B.conj at hr
      have hr2 : CoxeterSystem.geometricRepresentation cs2 (u2 * h2) (E1.lamP (Glue.toF16 χ2) e a) =
          -CoxeterSystem.geometricRepresentation cs2 h2
            (E1.lamP (Glue.toF16 χ2) e (E3A.Flab (Glue.toF16 χ2) e a)) := by
        rw [← map_neg, ← hr, ← F26.Glue.geometricRepresentation_mul_apply,
          show h2 * (h2⁻¹ * u2 * h2) = u2 * h2 by group]
      rw [← F26.Glue.geometricRepresentation_mul_apply, ← mul_assoc, hwg, mul_assoc,
        F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply,
        F26.Glue.geometricRepresentation_mul_apply, ← map_neg]
      congr 1
      rw [← hu2, K6BPAux.rep_lam hM ψ hψs χ χ2 e hχ h2 a, map_add, K6BPAux.rep_emb cs cs2 hM ψ hψs,
        K6BPAux.rep_fix_orth cs cs2 ψ hψs u2 _ (K6BPAux.nu_orth hM χ χ2 e hχ a), hF a,
        K6BPAux.rep_lam hM ψ hψs χ χ2 e hχ h2 (E3A.Flab (Glue.toF16 χ2) e a),
        ← F26.Glue.geometricRepresentation_mul_apply, hr2, K6BPAux.emb_neg]
      have hn := K6BPAux.nu_F hM χ χ2 e hχ hP a (hnfix a ha)
      rw [eq_neg_of_add_eq_zero_left hn]
      abel
    · intro j hj hmem
      exact absurd hmem (hfree j hj)

end K6BP

-- stab_fix, fix_of_stab) and the proof of its piece PieceFree (conjunct (1) of Lemma 14.3: b_k = 0 for

namespace K6BPK3

open F26

section Aux

variable {B W : Type} {M : CoxeterMatrix B} [Group W]

theorem conj_apply_iff (cs : CoxeterSystem M W) (w g : W) (a c : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (g⁻¹ * w * g) a = c ↔
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g a) =
        CoxeterSystem.geometricRepresentation cs g c := by
  rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro h
    rw [← h, F26.Glue.geometricRepresentation_apply_inv_apply]
  · intro h
    rw [h, F26.Glue.geometricRepresentation_inv_apply_apply]

theorem formP_inv (cs : CoxeterSystem M W) (x : W) (a b : B →₀ ℝ) :
    E1.formP M (CoxeterSystem.geometricRepresentation cs x a) (CoxeterSystem.geometricRepresentation cs x b) =
      E1.formP M a b := by
  have h := F26.Glue.geometricForm_geometricRepresentation cs x a b
  unfold E1.formP
  exact congrArg (fun t => 2 * t) h

theorem inv_of_apply (cs : CoxeterSystem M W) (g : W) {p q : B →₀ ℝ}
    (h : CoxeterSystem.geometricRepresentation cs g q = p) :
    CoxeterSystem.geometricRepresentation cs g⁻¹ p = q := by
  rw [← h, F26.Glue.geometricRepresentation_inv_apply_apply]

theorem rep_cancel (cs : CoxeterSystem M W) (g : W) {a c : B →₀ ℝ}
    (h : CoxeterSystem.geometricRepresentation cs g a = CoxeterSystem.geometricRepresentation cs g c) : a = c := by
  have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g⁻¹) h
  rwa [F26.Glue.geometricRepresentation_inv_apply_apply, F26.Glue.geometricRepresentation_inv_apply_apply] at h2

theorem stab_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) (p : B →₀ ℝ)
    (hp : ∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0)
    (x : W) (hx : CoxeterSystem.geometricRepresentation cs x p = p)
    (y : B →₀ ℝ) (hy : CoxeterSystem.geometricRepresentation cs w y = y) :
    CoxeterSystem.geometricRepresentation cs x y = y := by
  have hW2 := W2.unitProof_W2 B W M cs
  have hmem := (hW2.2 {p} x).mp (fun z hz => by
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hx)
  have hmem' : x ∈ Subgroup.closure {t : W | ∃ γ ∈ F16.roots cs, F16.IsRootReflection cs γ t ∧
      ∀ z ∈ ({y} : Set (B →₀ ℝ)), W2.formP M γ z = 0} := by
    refine Subgroup.closure_mono ?_ hmem
    rintro t ⟨γ, hγ, ht, hX⟩
    refine ⟨γ, hγ, ht, ?_⟩
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hγp : E1.formP M γ p = 0 := hX p (Set.mem_singleton _)
    by_contra hne
    have hne' : E1.formP M γ z ≠ 0 := hne
    exact hp γ hγ ⟨z, hy, hne'⟩ hγp
  exact (hW2.2 {y} x).mpr hmem' y (Set.mem_singleton _)

theorem fix_of_stab [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) (p : B →₀ ℝ)
    (hp : ∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0)
    (q : B →₀ ℝ) (gq h : W) (hgq : CoxeterSystem.geometricRepresentation cs gq q = p)
    (hh : CoxeterSystem.geometricRepresentation cs h q = q)
    (y : B →₀ ℝ) (hy : CoxeterSystem.geometricRepresentation cs (R0B.conj w gq) y = y) :
    CoxeterSystem.geometricRepresentation cs h y = y := by
  rw [show R0B.conj w gq = gq⁻¹ * w * gq from rfl, conj_apply_iff] at hy
  have hx : CoxeterSystem.geometricRepresentation cs (gq * h * gq⁻¹) p = p := by
    rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply,
      inv_of_apply cs gq hgq, hh, hgq]
  have h2 := stab_fix cs w p hp (gq * h * gq⁻¹) hx _ hy
  rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply,
    F26.Glue.geometricRepresentation_inv_apply_apply] at h2
  exact rep_cancel cs gq h2

end Aux

/-- in a free face `[S, g_q h]` of `U_q`, `b_k = 0` for `k ∈ A_q`. -/
theorem free_zero {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ)
    (hp : ∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0)
    (q : B →₀ ℝ) (gq : W) (hgq : CoxeterSystem.geometricRepresentation cs gq q = p) (h : W)
    (hh : CoxeterSystem.geometricRepresentation cs h q = q) (S : Finset (B →₀ ℝ))
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (hst : K6B.IsStable χ e w (gq * h) S) (hfree : K6B.IsFree χ e S)
    (k : B) (hk : K6B.InAq cs χ e w gq k) (b : B →₀ ℝ) (hb : b ∈ S) : b k = 0 := by
  have hS' : S ⊆ F16.aPos cs := ((F16.CpfApi.mem_gammaC_iff (Glue.toF16 χ) S).mp hS).1
  have hbA : b ∈ F16.aPos cs := hS' hb
  have hnf : ∀ j : B, χ.colour j = e → b ≠ -simpleRoot j := by
    intro j hj hbj
    exact hfree j hj (hbj ▸ hb)
  have hnf' : ¬ ∃ j : B, (Glue.toF16 χ).colour j = e ∧ b = -F16.simpleRoot j := by
    rintro ⟨j, hj, hbj⟩
    exact hnf j hj hbj
  obtain ⟨-, -, -, -, -, hF6, -, hP8, -, -, -⟩ := W3.unitProof_W3 B W M cs (Glue.toF16 χ) e
  have hF : E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) =
      -CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e) (E1.lamP (Glue.toF16 χ) e b) :=
    hF6 b hbA hnf'
  have hs := hst.2.1 b hb hnf
  rw [hF, map_neg, neg_neg] at hs
  have hωh : CoxeterSystem.geometricRepresentation cs h (TWM.fundW M k) = TWM.fundW M k :=
    fix_of_stab cs w p hp q gq h hgq hh _ hk.2
  have hωw : CoxeterSystem.geometricRepresentation cs w
        (CoxeterSystem.geometricRepresentation cs (gq * h) (TWM.fundW M k)) =
      CoxeterSystem.geometricRepresentation cs (gq * h) (TWM.fundW M k) := by
    rw [F26.Glue.geometricRepresentation_mul_apply, hωh]
    exact (conj_apply_iff cs w gq _ _).mp hk.2
  have key : E1.formP M (TWM.fundW M k) (E1.lamP (Glue.toF16 χ) e b) =
      E1.formP M (TWM.fundW M k)
        (CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e) (E1.lamP (Glue.toF16 χ) e b)) := by
    rw [← formP_inv cs (gq * h) (TWM.fundW M k) (E1.lamP (Glue.toF16 χ) e b),
      ← formP_inv cs w (CoxeterSystem.geometricRepresentation cs (gq * h) (TWM.fundW M k))
        (CoxeterSystem.geometricRepresentation cs (gq * h) (E1.lamP (Glue.toF16 χ) e b)),
      hs, hωw, formP_inv]
  have hpc : (CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e) (E1.lamP (Glue.toF16 χ) e b)) k =
      (E1.lamP (Glue.toF16 χ) e b) k - E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e b) :=
    HXE1Aux.cJ_coord_same (Glue.toF16 χ) e _ k hk.1
  rw [HXE1Aux.weight_pair cs k, HXE1Aux.weight_pair cs k, hpc] at key
  have hpk : E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e b) = b k := hP8 b k hk.1
  rw [hpk] at key
  linarith

end K6BPK3

namespace K6BP

open F26 K6B

open Classical in
/-- `F` commutes with `emb`; `h q' = q'`; the condition at `g_q ψ h2` gives realisation in `W'`
(`ψ h2 λ_{emb b} = emb (h2 λ'_b) + ν_b`, `ν_{F b} = -ν_b`). -/
theorem p1_of_K6A (hK6A : K6A.UNIT_K6A) : P1 := by
  intro B W _ M _ _ cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1 W2 _ _ M2 cs2 hM ψ hψ hψs χ2 hχ q2 hq2 u2 hu2
  intro h hh S hS hst hfree
  have hA := hK6A B W M cs hirr hcard χ e w p hp hgen q hq gq hgq hnew q' hq0 hq1
  have hP : ∀ k, ¬ ¬ InAq cs χ e w gq k → χ.colour k = e := fun k hk => (not_not.mp hk).1
  have hF := fun b => K6BPAux.Flab_emb hM χ χ2 e hχ hP b
  have E := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) (Iprime cs χ e w gq) W2 M2 cs2 (Glue.toF16 χ2) Subtype.val
    Subtype.val_injective hM hχ
  -- h = ψ h2
  have hW : h ∈ K6A.Wpar cs χ e w gq := hA.1 h hh
  have hrange : K6A.Wpar cs χ e w gq ≤ ψ.range := by
    unfold K6A.Wpar
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨cs2.simple ⟨i.1, i.2⟩, hψs _⟩
  obtain ⟨h2, rfl⟩ := hrange hW
  -- b_k = 0 on A_q
  have hzero : ∀ k, InAq cs χ e w gq k → ∀ b ∈ S, b k = 0 :=
    fun k hk b hb => K6BPK3.free_zero cs χ e w p hgen q gq hgq (ψ h2) hh S hS hst hfree k hk b hb
  let r : (B →₀ ℝ) → (Iprime cs χ e w gq →₀ ℝ) := fun b => Finsupp.subtypeDomain (fun i => ¬ InAq cs χ e w gq i) b
  have hround : ∀ b ∈ S, emb (r b) = b := by
    intro b hb
    ext k
    by_cases hk : ¬ InAq cs χ e w gq k
    · obtain ⟨i, rfl⟩ : ∃ i : Iprime cs χ e w gq, i.1 = k := ⟨⟨k, hk⟩, rfl⟩
      rw [K6BPAux.emb_apply]
      rfl
    · rw [K6BPAux.emb_apply_not (P := fun i => ¬ InAq cs χ e w gq i) (r b) k hk, hzero k (not_not.mp hk) b hb]
  have hSa : S ⊆ F16.aPos cs := ((F16.CpfApi.mem_gammaC_iff (Glue.toF16 χ) S).mp hS).1
  have hScomp := ((F16.CpfApi.mem_gammaC_iff (Glue.toF16 χ) S).mp hS).2
  have hra : ∀ b ∈ S, r b ∈ F16.aPos cs2 := by
    intro b hb
    obtain ⟨b', hb', heq⟩ := (E.1 b).mpr ⟨hSa hb, fun k hk => by
      have hk' : InAq cs χ e w gq k := by
        by_contra hn
        exact hk ⟨k, hn⟩ rfl
      exact hzero k hk' b hb⟩
    have : b' = r b := by
      apply K6BPAux.emb_injective
      show emb b' = emb (r b)
      rw [hround b hb]
      exact heq
    rw [← this]
    exact hb'
  set T := S.image r with hTdef
  have hST : S = T.image emb := by
    ext x
    rw [hTdef]
    simp only [Finset.mem_image]
    constructor
    · intro hx
      exact ⟨r x, ⟨x, hx, rfl⟩, hround x hx⟩
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      rw [hround b hb]
      exact hb
  have hTmem : ∀ a ∈ T, ∃ b ∈ S, r b = a ∧ emb a = b := by
    intro a ha
    rw [hTdef] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b, hb, rfl, hround b hb⟩
  -- no fixed negative simple label of W' in T
  have hnfix : ∀ a ∈ T, ¬ ∃ j : Iprime cs χ e w gq, (Glue.toF16 χ2).colour j = e ∧ a = -F16.simpleRoot j := by
    rintro a ha ⟨j, hj, rfl⟩
    obtain ⟨b, hb, -, hab⟩ := hTmem _ ha
    apply hfree j.1 (by rw [← hχ]; exact hj)
    have : b = -simpleRoot j.1 := by
      rw [← hab, K6BPAux.emb_neg]
      exact congrArg Neg.neg (K6BPAux.emb_simple16 j)
    rw [← this]
    exact hb
  refine ⟨T, hST, h2, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- T is a cluster face of W'
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl, -⟩ := hTmem a ha
      exact hra b hb
    · intro a ha a' ha' hne
      obtain ⟨b, hb, rfl, hb1⟩ := hTmem a ha
      obtain ⟨b', hb', rfl, hb1'⟩ := hTmem a' ha'
      have hbb : b ≠ b' := fun h => hne (h ▸ rfl)
      have hc := hScomp b hb b' hb' hbb
      refine (E.2 (r b) (hra b hb) (r b') (hra b' hb')).mp ?_
      have e1 : Finsupp.mapDomain Subtype.val (r b) = b := hb1
      have e2 : Finsupp.mapDomain Subtype.val (r b') = b' := hb1'
      rw [e1, e2]
      exact hc
  · -- F' T = T
    have hre : ∀ y : Iprime cs χ e w gq →₀ ℝ, r (emb y) = y := by
      intro y
      ext i
      exact K6BPAux.emb_apply y i
    have hFS := hst.1
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ T := ha
      obtain ⟨b, hb, -, hab⟩ := hTmem a ha'
      have h1 : E3A.Flab (Glue.toF16 χ) e (emb a) ∈ (S : Set (B →₀ ℝ)) := by
        rw [← hFS]
        exact ⟨emb a, by rw [hab]; exact hb, rfl⟩
      rw [hF a] at h1
      have h2' : r (emb (E3A.Flab (Glue.toF16 χ2) e a)) ∈ T := by
        rw [hTdef]
        exact Finset.mem_image_of_mem r h1
      rw [hre] at h2'
      exact h2'
    · intro hx
      have hx' : x ∈ T := hx
      obtain ⟨b, hb, -, hxb⟩ := hTmem x hx'
      have h1 : emb x ∈ E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) := by
        rw [hFS, hxb]
        exact hb
      obtain ⟨c, hc, hcx⟩ := h1
      obtain ⟨a, ha, -, hac⟩ := hTmem (r c) (by rw [hTdef]; exact Finset.mem_image_of_mem r hc)
      have hca : c = emb (r c) := (hround c hc).symm
      rw [hca, hF] at hcx
      exact ⟨r c, by rw [hTdef]; exact Finset.mem_image_of_mem r hc, K6BPAux.emb_injective hcx⟩
  · -- no -α_j, j ∈ J \ A_q
    intro j hj hmem
    exact hnfix _ hmem ⟨j, hj, rfl⟩
  · -- h2 fixes q2
    have hq' : CoxeterSystem.geometricRepresentation cs (ψ h2) q' = q' := ((hA.2.1 (ψ h2)).mp hh).2
    show CoxeterSystem.geometricRepresentation cs2 h2 q2 = q2
    apply K6BPAux.emb_injective
    show emb (CoxeterSystem.geometricRepresentation cs2 h2 q2) = emb q2
    rw [← K6BPAux.rep_emb cs cs2 hM ψ hψs, hq2, hq']
  · -- realised at h2
    intro a ha
    obtain ⟨b, hb, -, hab⟩ := hTmem a ha
    have hnf : ∀ j : B, χ.colour j = e → b ≠ -simpleRoot j := by
      intro j hj hbj
      exact hfree j hj (hbj ▸ hb)
    have hs := hst.2.1 b hb hnf
    rw [← hab, hF a] at hs
    have hwg : w * gq = gq * R0B.conj w gq := by unfold R0B.conj; group
    rw [← F26.Glue.geometricRepresentation_mul_apply, ← mul_assoc, hwg, mul_assoc,
      F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply,
      F26.Glue.geometricRepresentation_mul_apply, ← map_neg] at hs
    have hs2 := K6BPK3.rep_cancel cs gq hs
    rw [← hu2, K6BPAux.rep_lam hM ψ hψs χ χ2 e hχ h2 a, map_add, K6BPAux.rep_emb cs cs2 hM ψ hψs,
      K6BPAux.rep_fix_orth cs cs2 ψ hψs u2 _ (K6BPAux.nu_orth hM χ χ2 e hχ a),
      K6BPAux.rep_lam hM ψ hψs χ χ2 e hχ h2 (E3A.Flab (Glue.toF16 χ2) e a)] at hs2
    have hn := K6BPAux.nu_F hM χ χ2 e hχ hP a (hnfix a ha)
    rw [eq_neg_of_add_eq_zero_left hn] at hs2
    have hs3 : emb (CoxeterSystem.geometricRepresentation cs2 u2
        (CoxeterSystem.geometricRepresentation cs2 h2 (E1.lamP (Glue.toF16 χ2) e a))) =
        emb (-CoxeterSystem.geometricRepresentation cs2 h2
          (E1.lamP (Glue.toF16 χ2) e (E3A.Flab (Glue.toF16 χ2) e a))) := by
      rw [K6BPAux.emb_neg]
      have := hs2
      rw [neg_add] at this
      exact add_right_cancel this
    have hs4 := K6BPAux.emb_injective hs3
    unfold R0B.conj
    rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply, hs4, map_neg,
      F26.Glue.geometricRepresentation_inv_apply_apply]

end K6BP

namespace K6BP

theorem unit_of_K6A (hK6A : K6A.UNIT_K6A) : K6B.UNIT_K6B :=
  unit_of_pieces (p1_of_K6A hK6A) p2 p3 p4 p5

end K6BP

theorem K6B.unitProof_K6B : K6B.UNIT_K6B := K6BP.unit_of_K6A K6C.unitProof_K6C

theorem K6B.IsStable_bridge : @K6B.IsStable = @K1.IsStable := rfl

-- I' = {i : P i} of nodes whose complement has the colour e (so A = I \ I' is a subset of J), W' = W_{I'} as its own
-- Coxeter system (restricted matrix, psi s_i = s_i), the colouring of I' restricted, emb = T |-> T.
namespace K6BN

open F26

open Classical in
/-- The labels `-α_k` with `k` outside `I'` (the set `D_A` of the outside reply). -/
noncomputable def DLabels {B : Type} [Fintype B] (P : B → Prop) : Finset (B →₀ ℝ) :=
  (Finset.univ.filter (fun k : B => ¬ P k)).image (fun k => -simpleRoot k)

/-- for `v ∈ W'` and a label `b` of `W'` that is not a
fixed negative simple label, `ψ v λ_{emb b} + λ_{F (emb b)} = emb (v λ'_b + λ'_{F' b})`. -/
def ID1 : Prop :=
  ∀ (B W W2 : Type) [Fintype B] [Group W] [Group W2] [Finite W] [Finite W2] (M : CoxeterMatrix B) (P : B → Prop)
    [Fintype {i : B // P i}] (M2 : CoxeterMatrix {i : B // P i}) (cs : CoxeterSystem M W) (cs2 : CoxeterSystem M2 W2),
    (∀ i j, M2 i j = M i.1 j.1) → ∀ ψ : W2 →* W, (∀ i, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ (χ : Bicolouring cs) (χ2 : Bicolouring cs2) (e : Bool), (∀ i, χ2.colour i = χ.colour i.1) →
    (∀ k, ¬ P k → χ.colour k = e) →
    ∀ (v : W2) (b : {i : B // P i} →₀ ℝ),
      (¬ ∃ j : {i : B // P i}, (Glue.toF16 χ2).colour j = e ∧ b = -F16.simpleRoot j) →
      CoxeterSystem.geometricRepresentation cs (ψ v) (E1.lamP (Glue.toF16 χ) e (K6B.emb b)) +
          E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e (K6B.emb b)) =
        K6B.emb (CoxeterSystem.geometricRepresentation cs2 v (E1.lamP (Glue.toF16 χ2) e b) +
          E1.lamP (Glue.toF16 χ2) e (E3A.Flab (Glue.toF16 χ2) e b))

/-- for `h, h'' ∈ W'` and every vector `b` of `V'`,
`ψ h λ_{emb b} - ψ h'' λ_{emb b} = emb (h λ'_b - h'' λ'_b)`. -/
def ID2 : Prop :=
  ∀ (B W W2 : Type) [Fintype B] [Group W] [Group W2] [Finite W] [Finite W2] (M : CoxeterMatrix B) (P : B → Prop)
    [Fintype {i : B // P i}] (M2 : CoxeterMatrix {i : B // P i}) (cs : CoxeterSystem M W) (cs2 : CoxeterSystem M2 W2),
    (∀ i j, M2 i j = M i.1 j.1) → ∀ ψ : W2 →* W, (∀ i, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ (χ : Bicolouring cs) (χ2 : Bicolouring cs2) (e : Bool), (∀ i, χ2.colour i = χ.colour i.1) →
    ∀ (h h'' : W2) (b : {i : B // P i} →₀ ℝ),
      CoxeterSystem.geometricRepresentation cs (ψ h) (E1.lamP (Glue.toF16 χ) e (K6B.emb b)) -
          CoxeterSystem.geometricRepresentation cs (ψ h'') (E1.lamP (Glue.toF16 χ) e (K6B.emb b)) =
        K6B.emb (CoxeterSystem.geometricRepresentation cs2 h (E1.lamP (Glue.toF16 χ2) e b) -
          CoxeterSystem.geometricRepresentation cs2 h'' (E1.lamP (Glue.toF16 χ2) e b))

open Classical in
/-- for `q ∈ V` and `q2 ∈ V'` with
`(α_i, q) = (α_i, q2)'` for `i ∈ I'` (`emb q2` is the orthogonal projection of `q` to `V'`) and every set `T` of
vectors of `V'`: `N(q) ∩ Φ_{D_A ∪ emb T} = emb (N'(q2) ∩ Φ'_T)`. -/
def ID3 : Prop :=
  ∀ (B W W2 : Type) [Fintype B] [Group W] [Group W2] [Finite W] [Finite W2] (M : CoxeterMatrix B) (P : B → Prop)
    [Fintype {i : B // P i}] (M2 : CoxeterMatrix {i : B // P i}) (cs : CoxeterSystem M W) (cs2 : CoxeterSystem M2 W2),
    (∀ i j, M2 i j = M i.1 j.1) → ∀ ψ : W2 →* W, (∀ i, ψ (cs2.simple i) = cs.simple i.1) →
    ∀ (χ : Bicolouring cs) (χ2 : Bicolouring cs2) (e : Bool), (∀ i, χ2.colour i = χ.colour i.1) →
    (∀ k, ¬ P k → χ.colour k = e) →
    ∀ (q : B →₀ ℝ) (q2 : {i : B // P i} →₀ ℝ),
      (∀ i : {i : B // P i}, E1.formP M (simpleRoot i.1) q = E1.formP M2 (simpleRoot i) q2) →
    ∀ (T : Finset ({i : B // P i} →₀ ℝ)) (γ : B →₀ ℝ),
      (γ ∈ R0.NQ cs q ∧ γ ∈ G3.PhiS χ e (DLabels P ∪ T.image K6B.emb)) ↔
        ∃ γ2 : {i : B // P i} →₀ ℝ, K6B.emb γ2 = γ ∧ γ2 ∈ R0.NQ cs2 q2 ∧ γ2 ∈ G3.PhiS χ2 e T

theorem id2 : ID2 := by
  intro B W W2 _ _ _ _ _ M P _ M2 cs cs2 hM ψ hψs χ χ2 e hχ h h'' b
  rw [K6BPAux.rep_lam hM ψ hψs χ χ2 e hχ h b, K6BPAux.rep_lam hM ψ hψs χ χ2 e hχ h'' b, K6BPAux.emb_sub]
  abel

theorem id1 : ID1 := by
  intro B W W2 _ _ _ _ _ M P _ M2 cs cs2 hM ψ hψs χ χ2 e hχ hP v b hb
  have hnu := K6BPAux.nu_F hM χ χ2 e hχ hP b hb
  rw [K6BPAux.Flab_emb hM χ χ2 e hχ hP b, K6BPAux.rep_lam hM ψ hψs χ χ2 e hχ v b, K6BPAux.emb_add,
    ← sub_eq_zero, ← hnu]
  abel

open Classical in
theorem id3 : ID3 := by
  intro B W W2 _ _ _ _ _ M P _ M2 cs cs2 hM ψ hψs χ χ2 e hχ hP q q2 hqY T γ
  have hq : ∀ γ2 : {i : B // P i} →₀ ℝ, E1.formP M (K6B.emb γ2) q = E1.formP M2 γ2 q2 :=
    fun γ2 => K6BPAux.form_emb_left hM q q2 hqY γ2
  have hl : ∀ (γ2 b : {i : B // P i} →₀ ℝ),
      E1.formP M (K6B.emb γ2) (E1.lamP (Glue.toF16 χ) e (K6B.emb b)) =
        E1.formP M2 γ2 (E1.lamP (Glue.toF16 χ2) e b) := by
    intro γ2 b
    have hY : ∀ i : {i : B // P i}, E1.formP M (simpleRoot i.1) (E1.lamP (Glue.toF16 χ) e (K6B.emb b)) =
        E1.formP M2 (simpleRoot i) (E1.lamP (Glue.toF16 χ2) e b) := by
      intro i
      have h1 := K6BPAux.nu_orth hM χ χ2 e hχ b i
      rw [K6BPAux.fsub, K6BPAux.form_emb hM] at h1
      linarith
    exact K6BPAux.form_emb_left hM _ _ hY γ2
  have hD : ∀ k : B, ¬ P k → -simpleRoot k ∈ DLabels P := by
    intro k hk
    unfold DLabels
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩
  have hD' : ∀ b ∈ DLabels P, ∃ k, ¬ P k ∧ b = -simpleRoot k := by
    intro b hb
    unfold DLabels at hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩
  constructor
  · rintro ⟨hγ, hS⟩
    have hγ' := (F26.Glue.mem_positiveRoots_iff cs γ).mp hγ.1
    have hsupp : ∀ k, ¬ P k → γ k = 0 := by
      intro k hk
      have h1 := hS.2 (-simpleRoot k) (Finset.mem_union_left _ (hD k hk))
      rw [K6BPAux.form_lam_negsimple cs (Glue.toF16 χ) e _ k (hP k hk)] at h1
      linarith
    obtain ⟨γ2, hγ2, rfl⟩ := K6BP.sfroots B W W2 M P M2 cs cs2 hM ψ hψs χ χ2 hχ γ hS.1 hsupp
    refine ⟨γ2, rfl, ⟨(F26.Glue.mem_positiveRoots_iff cs2 γ2).mpr ⟨hγ2, (K6BPAux.emb_nonneg_iff γ2).mp hγ'.2⟩, ?_⟩,
      hγ2, ?_⟩
    · rw [← hq]
      exact hγ.2
    · intro b hb
      rw [← hl]
      exact hS.2 (K6B.emb b) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
  · rintro ⟨γ2, rfl, hγ2, hS2⟩
    have hγ2' := (F26.Glue.mem_positiveRoots_iff cs2 γ2).mp hγ2.1
    refine ⟨⟨(F26.Glue.mem_positiveRoots_iff cs (K6B.emb γ2)).mpr
        ⟨K6BPAux.emb_root cs cs2 hM ψ hψs hγ2'.1, (K6BPAux.emb_nonneg_iff γ2).mpr hγ2'.2⟩, ?_⟩,
      K6BPAux.emb_root cs cs2 hM ψ hψs hγ2'.1, ?_⟩
    · rw [hq]
      exact hγ2.2
    · intro b hb
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨k, hk, rfl⟩ := hD' b hb
        rw [K6BPAux.form_lam_negsimple cs (Glue.toF16 χ) e _ k (hP k hk), K6BPAux.emb_apply_not _ _ hk, neg_zero]
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        rw [hl]
        exact hS2.2 a ha

end K6BN

theorem K6B.IsFree_bridge : @K6B.IsFree = @K3.IsFree := rfl
theorem K6B.InAq_bridge : @K6B.InAq = @K3.InAq := rfl
theorem K6B.IsBlockFace_bridge : @K6B.IsBlockFace = @T3.IsBlockFace := rfl
