/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0b
public import Library.Steps.W2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace K1

open F26

/-- @stable: the face `[S, g]` is stable under `F ∘ w`: `F S = S`, `w g λ_b = -g λ_{F b}` for the labels `b ∈ S`
that are not fixed negative simple labels (`b ∉ {-α_j :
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

/-- `W` irreducible of rank `n ≥ 1`, `J` = the colour class `e`, `w ∈ W`,
`p ∈ Fix(w)` off the hyperplanes of the roots not orthogonal to `Fix(w)`, `Q = W p`. `u_q ∈ G_q` is elliptic in `G_q`; any `g ∈ W` with `g⁻¹ p = q`: `h = g_q⁻¹ g ∈ G_q`, and
`[S, g]` is a face of `K(F, w)` (the condition, `IsStable`) iff `F S = S`, `u_q^h λ_b = -λ_{F b}` for the labels
`b ∈ S` that are not fixed negative simple labels, and `u_q^h ω_j = ω_j` for `-α_j ∈ S`, `j ∈ J` (`u_q^h = h⁻¹ u_q h`). -/
def UNIT_K1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
      -- u_q ∈ G_q is elliptic in G_q
      (R0B.conj w gq ∈ R0B.Stab cs q ∧ R0B.IsElliptic cs q (R0B.conj w gq)) ∧
      -- the faces [S, g] of CPF(W) with g⁻¹ p = q
      ∀ (S : Finset (B →₀ ℝ)) (g : W), S ∈ F16.gammaC (Glue.toF16 χ) →
        CoxeterSystem.geometricRepresentation cs g⁻¹ p = q →
        gq⁻¹ * g ∈ R0B.Stab cs q ∧
        (IsStable χ e w g S ↔
          (E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) ∧
            (∀ b ∈ S, (∀ j : B, χ.colour j = e → b ≠ -simpleRoot j) →
              CoxeterSystem.geometricRepresentation cs (R0B.conj (R0B.conj w gq) (gq⁻¹ * g))
                  (E1.lamP (Glue.toF16 χ) e b) =
                -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) ∧
            (∀ j : B, χ.colour j = e → -simpleRoot j ∈ S →
              CoxeterSystem.geometricRepresentation cs (R0B.conj (R0B.conj w gq) (gq⁻¹ * g)) (TWM.fundW M j) =
                TWM.fundW M j)))

end K1

namespace K1PAux

open F26

variable {B W : Type} {M : CoxeterMatrix B} [Group W]

/-- `σ(g⁻¹ w g) a = c` iff `w (g a) = g c`. -/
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

/-- `σ(g⁻¹ w g) a = -c` iff `w (g a) = -g c`. -/
theorem conj_apply_neg_iff (cs : CoxeterSystem M W) (w g : W) (a c : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (g⁻¹ * w * g) a = -c ↔
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g a) =
        -CoxeterSystem.geometricRepresentation cs g c := by
  rw [conj_apply_iff, map_neg]

/-- The product `(x, y)` is `W`-invariant. -/
theorem formP_inv (cs : CoxeterSystem M W) (x : W) (a b : B →₀ ℝ) :
    E1.formP M (CoxeterSystem.geometricRepresentation cs x a) (CoxeterSystem.geometricRepresentation cs x b) =
      E1.formP M a b := by
  have h := F26.Glue.geometricForm_geometricRepresentation cs x a b
  unfold E1.formP
  exact congrArg (fun t => 2 * t) h

/-- `g q = p` gives `g⁻¹ p = q`. -/
theorem inv_of_apply (cs : CoxeterSystem M W) (g : W) {p q : B →₀ ℝ}
    (h : CoxeterSystem.geometricRepresentation cs g q = p) :
    CoxeterSystem.geometricRepresentation cs g⁻¹ p = q := by
  rw [← h, F26.Glue.geometricRepresentation_inv_apply_apply]

end K1PAux

namespace K1P

open F26

/-- Piece FixU: `u_q = g_q⁻¹ w g_q` fixes `q` (`w p = p`, `g_q q = p`). -/
def PieceFixU : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (w : W) (p q : B →₀ ℝ) (gq : W),
    CoxeterSystem.geometricRepresentation cs w p = p →
    CoxeterSystem.geometricRepresentation cs gq q = p →
    R0B.conj w gq ∈ R0B.Stab cs q

/-- Piece FixH: `h = g_q⁻¹ g` fixes `q` (`g_q q = p`, `g⁻¹ p = q`). -/
def PieceFixH : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p q : B →₀ ℝ) (gq g : W),
    CoxeterSystem.geometricRepresentation cs gq q = p →
    CoxeterSystem.geometricRepresentation cs g⁻¹ p = q →
    gq⁻¹ * g ∈ R0B.Stab cs q

/-- Piece Ell: -/
def PieceEll : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (w : W) (p q : B →₀ ℝ) (gq : W),
    CoxeterSystem.geometricRepresentation cs w p = p →
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    CoxeterSystem.geometricRepresentation cs gq q = p →
    ∀ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (R0B.conj w gq) y = y ↔
      ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ y = 0

/-- Piece Eqv: the condition (stable) of `[S, g]` is equivalent to the same condition for `u_q^h`, `h = g_q⁻¹ g`
(for every `w`, `g_q`, `g`, `S`; no hypothesis is needed). -/
def PieceEqv : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w gq g : W) (S : Finset (B →₀ ℝ)),
    (K1.IsStable χ e w g S ↔
      (E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) ∧
        (∀ b ∈ S, (∀ j : B, χ.colour j = e → b ≠ -simpleRoot j) →
          CoxeterSystem.geometricRepresentation cs (R0B.conj (R0B.conj w gq) (gq⁻¹ * g))
              (E1.lamP (Glue.toF16 χ) e b) =
            -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) ∧
        (∀ j : B, χ.colour j = e → -simpleRoot j ∈ S →
          CoxeterSystem.geometricRepresentation cs (R0B.conj (R0B.conj w gq) (gq⁻¹ * g)) (TWM.fundW M j) =
            TWM.fundW M j)))

theorem unit_of_pieces (h1 : PieceFixU) (h2 : PieceFixH) (h3 : PieceEll) (h4 : PieceEqv) : K1.UNIT_K1 := by
  intro B W _ M _ _ cs _hirr _hcard χ e w p hwp hp q _hq gq hgq
  have hu : R0B.conj w gq ∈ R0B.Stab cs q := h1 B W M cs w p q gq hwp hgq
  refine ⟨⟨hu, ?_⟩, ?_⟩
  · unfold R0B.IsElliptic
    exact ⟨hu, h3 B W M cs w p q gq hwp hp hgq⟩
  · intro S g _hS hg
    exact ⟨h2 B W M cs p q gq g hgq hg, h4 B W M cs χ e w gq g S⟩

end K1P

namespace K1P

open F26

theorem pieceFixU_proof : PieceFixU := by
  intro B W _ M _ _ cs w p q gq hwp hgq
  show CoxeterSystem.geometricRepresentation cs (gq⁻¹ * w * gq) q = q
  rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply, hgq, hwp]
  exact K1PAux.inv_of_apply cs gq hgq

theorem pieceFixH_proof : PieceFixH := by
  intro B W _ M _ _ cs p q gq g hgq hg
  show CoxeterSystem.geometricRepresentation cs (gq⁻¹ * g) q = q
  have hgq' : CoxeterSystem.geometricRepresentation cs g q = p := by
    rw [← hg, F26.Glue.geometricRepresentation_apply_inv_apply]
  rw [F26.Glue.geometricRepresentation_mul_apply, hgq']
  exact K1PAux.inv_of_apply cs gq hgq

end K1P

namespace K1P

open F26

theorem pieceEqv_proof : PieceEqv := by
  intro B W _ M _ _ cs χ e w gq g S
  have hc : R0B.conj (R0B.conj w gq) (gq⁻¹ * g) = g⁻¹ * w * g := by
    unfold R0B.conj
    group
  rw [hc]
  unfold K1.IsStable
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · exact forall_congr' fun b => imp_congr_right fun _ => imp_congr_right fun _ =>
      (K1PAux.conj_apply_neg_iff cs w g _ _).symm
  · exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ =>
      (K1PAux.conj_apply_iff cs w g _ _).symm

end K1P

namespace K1P

open F26

theorem pieceEll_proof : PieceEll := by
  intro B W _ M _ _ cs w p q gq hwp hp hgq y
  rw [show R0B.conj w gq = gq⁻¹ * w * gq from rfl, K1PAux.conj_apply_iff]
  have hq' : CoxeterSystem.geometricRepresentation cs gq⁻¹ p = q := K1PAux.inv_of_apply cs gq hgq
  constructor
  · intro hz γ hγ
    obtain ⟨hγr, hγq⟩ := hγ
    have hδ : CoxeterSystem.geometricRepresentation cs gq γ ∈ roots cs :=
      F26.Glue.geometricRepresentation_mem_roots cs gq hγr
    have hδp : E1.formP M (CoxeterSystem.geometricRepresentation cs gq γ) p = 0 := by
      rw [← hgq, K1PAux.formP_inv]
      exact hγq
    by_contra hne
    have hne' : E1.formP M (CoxeterSystem.geometricRepresentation cs gq γ)
        (CoxeterSystem.geometricRepresentation cs gq y) ≠ 0 := by
      rw [K1PAux.formP_inv]
      exact hne
    exact hp _ hδ ⟨_, hz, hne'⟩ hδp
  · intro h
    have hW2 := W2.unitProof_W2 B W M cs
    have hmem := (hW2.2 {x | CoxeterSystem.geometricRepresentation cs w x = x} w).mp (fun x hx => hx)
    have hmem' : w ∈ Subgroup.closure {t : W | ∃ γ ∈ F16.roots cs, F16.IsRootReflection cs γ t ∧
        ∀ x ∈ ({CoxeterSystem.geometricRepresentation cs gq y} : Set (B →₀ ℝ)), W2.formP M γ x = 0} := by
      refine Subgroup.closure_mono ?_ hmem
      rintro t ⟨γ, hγ, ht, hX⟩
      refine ⟨γ, hγ, ht, ?_⟩
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hγp : E1.formP M γ p = 0 := hX p hwp
      have hγ' : CoxeterSystem.geometricRepresentation cs gq⁻¹ γ ∈ roots cs :=
        F26.Glue.geometricRepresentation_mem_roots cs gq⁻¹ hγ
      have h0 : E1.formP M (CoxeterSystem.geometricRepresentation cs gq⁻¹ γ) q = 0 := by
        rw [← hq', K1PAux.formP_inv]
        exact hγp
      have h1 : E1.formP M (CoxeterSystem.geometricRepresentation cs gq⁻¹ γ) y = 0 := h _ ⟨hγ', h0⟩
      have h2 : E1.formP M γ (CoxeterSystem.geometricRepresentation cs gq y) = 0 := by
        rw [← F26.Glue.geometricRepresentation_apply_inv_apply cs gq γ, K1PAux.formP_inv]
        exact h1
      exact h2
    exact (hW2.2 {CoxeterSystem.geometricRepresentation cs gq y} w).mpr hmem' _ (Set.mem_singleton _)

end K1P

theorem K1.unitProof_K1 : K1.UNIT_K1 := by
  exact K1P.unit_of_pieces K1P.pieceFixU_proof K1P.pieceFixH_proof K1P.pieceEll_proof K1P.pieceEqv_proof
