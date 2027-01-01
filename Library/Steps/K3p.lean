/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0b
public import Library.Steps.W2
public import Library.Steps.W3
public import Library.Steps.E1
public import Library.Steps.E3a
public import Library.Steps.P1a
public import Library.Base048.EdgeAux
public import Library.Base049.BaseApi
public import Library.Steps.K1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace K3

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

/-- Auxiliary statement. -/
def InAq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w gq : W) (k : B) : Prop :=
  χ.colour k = e ∧
    CoxeterSystem.geometricRepresentation cs (R0B.conj w gq) (TWM.fundW M k) = TWM.fundW M k

/-- `W` irreducible of
rank `n ≥ 1`, `J` = the colour class `e`, `w ∈ W`, `p ∈ Fix(w)` off the hyperplanes of the roots not orthogonal to `Fix(w)`,
`Q = W p`.  Fix `q ∈ Q` and `g_q` with `g_q q = p`;
(1) If `[S, g_q h] ∈ U_q` is free and `k ∈ A_q`, then `b_k = 0` (`b k`) for every `b ∈ S`.
(2) The faces of `U_q` are the unions `A' ∪ T` of a set `A'` of labels `-α_k`, `k ∈ A_q`, and a free face `T` of `U_q`
(the same form `g_q h`); and the point of the label `-α_k`, `k ∈ A_q`, in such a face is `-g_q ω_k`. -/
def UNIT_K3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    ∀ h : W, CoxeterSystem.geometricRepresentation cs h q = q →
    -- (1) a free face [S, g_q h] of U_q and k ∈ A_q: b_k = 0 for b ∈ S
    (∀ S : Finset (B →₀ ℝ), S ∈ F16.gammaC (Glue.toF16 χ) → IsStable χ e w (gq * h) S → IsFree χ e S →
      ∀ k : B, InAq cs χ e w gq k → ∀ b ∈ S, b k = 0) ∧
    -- (2) the faces of U_q with the form g_q h are the unions A' ∪ T
    (∀ S : Finset (B →₀ ℝ),
      (S ∈ F16.gammaC (Glue.toF16 χ) ∧ IsStable χ e w (gq * h) S) ↔
        ∃ A' T : Finset (B →₀ ℝ), (∀ a ∈ A', ∃ k : B, InAq cs χ e w gq k ∧ a = -simpleRoot k) ∧
          T ∈ F16.gammaC (Glue.toF16 χ) ∧ IsStable χ e w (gq * h) T ∧ IsFree χ e T ∧ S = A' ∪ T) ∧
    -- the point of the label -α_k, k ∈ A_q, in a face of the form [S, g_q h] is -g_q ω_k
    (∀ k : B, InAq cs χ e w gq k →
      CoxeterSystem.geometricRepresentation cs (gq * h) (E1.lamP (Glue.toF16 χ) e (-simpleRoot k)) =
        -CoxeterSystem.geometricRepresentation cs gq (TWM.fundW M k))

end K3

namespace K3PAux

open F26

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

/-- `g a = g c` gives `a = c`. -/
theorem rep_cancel (cs : CoxeterSystem M W) (g : W) {a c : B →₀ ℝ}
    (h : CoxeterSystem.geometricRepresentation cs g a = CoxeterSystem.geometricRepresentation cs g c) : a = c := by
  have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g⁻¹) h
  rwa [F26.Glue.geometricRepresentation_inv_apply_apply, F26.Glue.geometricRepresentation_inv_apply_apply] at h2

/-- FixStab: -/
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

/-- For `h q = q`, `g_q q = p` and `u y = y` (`u = g_q⁻¹ w g_q`): `h y = y`. -/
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

/-- The class formula at a node of colour `e`: -/
theorem prod_coord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B)
    (hk : χ.colour k = e) (y : B →₀ ℝ) :
    (CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e) y) k = y k - E1.formP M (simpleRoot k) y := by
  classical
  have h16 : CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e) y =
      y - ∑ i ∈ Finset.univ.filter (fun i => (Glue.toF16 χ).colour i = e),
        (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y) • F16.simpleRoot i :=
    F49.BaseApi.prod_apply16 cs (Glue.toF16 χ) e y
  have hsum : ∀ (s : Finset B) (f : B → B →₀ ℝ), (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k :=
    fun s f => map_sum (Finsupp.applyAddHom k) f s
  rw [h16, Finsupp.sub_apply, hsum, Finset.sum_eq_single k]
  · simp [F16.simpleRoot, E1.formP, F26.simpleRoot]
  · intro i _ hik
    simp [F16.simpleRoot, Finsupp.single_apply, hik]
  · intro hk'
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hk'

/-- `F` fixes the fixed negative simple labels. -/
theorem flab_fix [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (j : B)
    (hj : χ.colour j = e) : E3A.Flab (Glue.toF16 χ) e (-simpleRoot j) = -simpleRoot j := by
  unfold E3A.Flab
  exact if_pos ⟨j, hj, rfl⟩

/-- `-α_j = -α_k` gives `j = k`. -/
theorem negSimple_inj {j k : B} (h : -simpleRoot j = -simpleRoot k) : j = k := by
  have h2 := neg_inj.mp h
  unfold F26.simpleRoot at h2
  exact (Finsupp.single_left_inj one_ne_zero).mp h2

end K3PAux

namespace K3P

open F26

/-- Piece Free, part (1): on a free face `[S, g_q h]` of `U_q`, `b_k = 0` for `k ∈ A_q` and `b ∈ S`. -/
def PieceFree : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    CoxeterSystem.geometricRepresentation cs w p = p →
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    ∀ h : W, CoxeterSystem.geometricRepresentation cs h q = q →
    ∀ S : Finset (B →₀ ℝ), S ∈ F16.gammaC (Glue.toF16 χ) → K3.IsStable χ e w (gq * h) S → K3.IsFree χ e S →
      ∀ k : B, K3.InAq cs χ e w gq k → ∀ b ∈ S, b k = 0

/-- Piece Fwd, part (2) forwards: a face of `U_q` of the form `g_q h` is a union `A' ∪ T`. -/
def PieceFwd : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    CoxeterSystem.geometricRepresentation cs w p = p →
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    ∀ h : W, CoxeterSystem.geometricRepresentation cs h q = q →
    ∀ S : Finset (B →₀ ℝ), (S ∈ F16.gammaC (Glue.toF16 χ) ∧ K3.IsStable χ e w (gq * h) S) →
        ∃ A' T : Finset (B →₀ ℝ), (∀ a ∈ A', ∃ k : B, K3.InAq cs χ e w gq k ∧ a = -simpleRoot k) ∧
          T ∈ F16.gammaC (Glue.toF16 χ) ∧ K3.IsStable χ e w (gq * h) T ∧ K3.IsFree χ e T ∧ S = A' ∪ T

/-- Piece Bwd, part (2) backwards: a union `A' ∪ T` is a face of `U_q` of the form `g_q h`. -/
def PieceBwd : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    CoxeterSystem.geometricRepresentation cs w p = p →
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    ∀ h : W, CoxeterSystem.geometricRepresentation cs h q = q →
    ∀ S : Finset (B →₀ ℝ),
      (∃ A' T : Finset (B →₀ ℝ), (∀ a ∈ A', ∃ k : B, K3.InAq cs χ e w gq k ∧ a = -simpleRoot k) ∧
          T ∈ F16.gammaC (Glue.toF16 χ) ∧ K3.IsStable χ e w (gq * h) T ∧ K3.IsFree χ e T ∧ S = A' ∪ T) →
        (S ∈ F16.gammaC (Glue.toF16 χ) ∧ K3.IsStable χ e w (gq * h) S)

/-- Piece Pt, part (3): the point of the label `-α_k`, `k ∈ A_q`, in a face of the form `[S, g_q h]` is `-g_q ω_k`. -/
def PiecePt : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    CoxeterSystem.geometricRepresentation cs w p = p →
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    ∀ h : W, CoxeterSystem.geometricRepresentation cs h q = q →
    ∀ k : B, K3.InAq cs χ e w gq k →
      CoxeterSystem.geometricRepresentation cs (gq * h) (E1.lamP (Glue.toF16 χ) e (-simpleRoot k)) =
        -CoxeterSystem.geometricRepresentation cs gq (TWM.fundW M k)

theorem unit_of_pieces (h1 : PieceFree) (h2 : PieceFwd) (h3 : PieceBwd) (h4 : PiecePt) : K3.UNIT_K3 := by
  intro B W _ M _ _ cs hirr hcard χ e w p hwp hp q hq gq hgq h hh
  exact ⟨h1 B W M cs hirr hcard χ e w p hwp hp q hq gq hgq h hh,
    fun S => ⟨h2 B W M cs hirr hcard χ e w p hwp hp q hq gq hgq h hh S,
      h3 B W M cs hirr hcard χ e w p hwp hp q hq gq hgq h hh S⟩,
    h4 B W M cs hirr hcard χ e w p hwp hp q hq gq hgq h hh⟩

end K3P

namespace K3P

open F26

theorem piecePt_proof : PiecePt := by
  intro B W _ M _ _ cs _hirr _hcard χ e w p _hwp hp q _hq gq hgq h hh k hk
  obtain ⟨-, -, -, -, -, -, -, -, -, hN, -⟩ := W3.unitProof_W3 B W M cs (Glue.toF16 χ) e
  have hl : E1.lamP (Glue.toF16 χ) e (-simpleRoot k) = -TWM.fundW M k := hN k hk.1
  have hωh : CoxeterSystem.geometricRepresentation cs h (TWM.fundW M k) = TWM.fundW M k :=
    K3PAux.fix_of_stab cs w p hp q gq h hgq hh _ hk.2
  rw [hl, map_neg, F26.Glue.geometricRepresentation_mul_apply, hωh]

end K3P

namespace K3P

open F26

theorem pieceFree_proof : PieceFree := by
  intro B W _ M _ _ cs _hirr _hcard χ e w p _hwp hp q _hq gq hgq h hh S hS hst hfree k hk b hb
  have hS' : S ⊆ F16.aPos cs := by
    simp only [F16.gammaC, Finset.mem_filter, Finset.mem_powerset] at hS
    exact hS.1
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
    K3PAux.fix_of_stab cs w p hp q gq h hgq hh _ hk.2
  have hωw : CoxeterSystem.geometricRepresentation cs w
        (CoxeterSystem.geometricRepresentation cs (gq * h) (TWM.fundW M k)) =
      CoxeterSystem.geometricRepresentation cs (gq * h) (TWM.fundW M k) := by
    rw [F26.Glue.geometricRepresentation_mul_apply, hωh]
    exact (K3PAux.conj_apply_iff cs w gq _ _).mp hk.2
  have key : E1.formP M (TWM.fundW M k) (E1.lamP (Glue.toF16 χ) e b) =
      E1.formP M (TWM.fundW M k)
        (CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e) (E1.lamP (Glue.toF16 χ) e b)) := by
    rw [← K3PAux.formP_inv cs (gq * h) (TWM.fundW M k) (E1.lamP (Glue.toF16 χ) e b),
      ← K3PAux.formP_inv cs w (CoxeterSystem.geometricRepresentation cs (gq * h) (TWM.fundW M k))
        (CoxeterSystem.geometricRepresentation cs (gq * h) (E1.lamP (Glue.toF16 χ) e b)),
      hs, hωw, K3PAux.formP_inv]
  rw [HXE1Aux.weight_pair cs k, HXE1Aux.weight_pair cs k, K3PAux.prod_coord cs χ e k hk.1] at key
  have hpk : E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e b) = b k := hP8 b k hk.1
  rw [hpk] at key
  linarith

end K3P

namespace K3P

open F26

theorem pieceFwd_proof : PieceFwd := by
  intro B W _ M _ _ cs _hirr _hcard χ e w p _hwp hp q _hq gq hgq h hh S hSS
  haveI hdec : DecidablePred (fun a : B →₀ ℝ => ∃ j : B, χ.colour j = e ∧ a = -simpleRoot j) :=
    Classical.decPred _
  obtain ⟨hS, hst⟩ := hSS
  have hS2 := hS
  simp only [F16.gammaC, Finset.mem_filter, Finset.mem_powerset] at hS2
  obtain ⟨hSA, hSpair⟩ := hS2
  refine ⟨S.filter (fun a => ∃ j : B, χ.colour j = e ∧ a = -simpleRoot j),
    S.filter (fun a => ¬ ∃ j : B, χ.colour j = e ∧ a = -simpleRoot j), ?_, ?_, ?_, ?_, ?_⟩
  · -- the part A' lies in A_q
    intro a ha
    obtain ⟨haS, j, hj, rfl⟩ := Finset.mem_filter.mp ha
    refine ⟨j, ⟨hj, ?_⟩, rfl⟩
    have h3 := hst.2.2 j hj haS
    rw [F26.Glue.geometricRepresentation_mul_apply] at h3
    have hy : CoxeterSystem.geometricRepresentation cs (R0B.conj w gq)
        (CoxeterSystem.geometricRepresentation cs h (TWM.fundW M j)) =
        CoxeterSystem.geometricRepresentation cs h (TWM.fundW M j) := by
      rw [show R0B.conj w gq = gq⁻¹ * w * gq from rfl, K3PAux.conj_apply_iff]
      exact h3
    have hinv : CoxeterSystem.geometricRepresentation cs h⁻¹ q = q := K3PAux.inv_of_apply cs h hh
    have hfix := K3PAux.fix_of_stab cs w p hp q gq h⁻¹ hgq hinv _ hy
    rw [F26.Glue.geometricRepresentation_inv_apply_apply] at hfix
    rw [← hfix] at hy
    exact hy
  · -- T is a cluster face
    simp only [F16.gammaC, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(Finset.filter_subset _ _).trans hSA, ?_⟩
    intro a ha b hb hab
    exact hSpair a ha.1 b hb.1 hab
  · -- T is stable
    refine ⟨?_, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨b, hbT, rfl⟩
        have hbT' := Finset.mem_filter.mp (Finset.mem_coe.mp hbT)
        have hFS : E3A.Flab (Glue.toF16 χ) e b ∈ S := by
          have h0 : E3A.Flab (Glue.toF16 χ) e b ∈ E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) :=
            Set.mem_image_of_mem _ (Finset.mem_coe.mpr hbT'.1)
          rw [hst.1] at h0
          exact Finset.mem_coe.mp h0
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hFS, ?_⟩)
        rintro ⟨j, hj, hjb⟩
        apply hbT'.2
        refine ⟨j, hj, ?_⟩
        by_contra hne
        have hbA : b ∈ F16.aPos cs := hSA hbT'.1
        have hjA : -simpleRoot j ∈ F16.aPos cs := HXE3AAux.neg_mem (cs := cs) j
        have h1 := HXE3AAux.tau_ne (Glue.toF16 χ) (!e) hbA hjA hne
        rw [← HXE3AAux.flab_eq, ← HXE3AAux.flab_eq] at h1
        apply h1
        rw [hjb, K3PAux.flab_fix χ e j hj]
      · intro hxT
        have hxT' := Finset.mem_filter.mp (Finset.mem_coe.mp hxT)
        have h0 : x ∈ E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) := by
          rw [hst.1]
          exact Finset.mem_coe.mpr hxT'.1
        obtain ⟨s, hsS, hsx⟩ := h0
        refine ⟨s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hsS, ?_⟩), hsx⟩
        rintro ⟨j, hj, rfl⟩
        apply hxT'.2
        exact ⟨j, hj, by rw [← hsx, K3PAux.flab_fix χ e j hj]⟩
    · intro b hb hnf
      exact hst.2.1 b (Finset.mem_of_mem_filter b hb) hnf
    · intro j hj hjT
      exact ((Finset.mem_filter.mp hjT).2 ⟨j, hj, rfl⟩).elim
  · -- T is free
    intro j hj hjT
    exact (Finset.mem_filter.mp hjT).2 ⟨j, hj, rfl⟩
  · -- S = A' ∪ T
    ext x
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hP : ∃ j : B, χ.colour j = e ∧ x = -simpleRoot j
      · exact Or.inl ⟨hx, hP⟩
      · exact Or.inr ⟨hx, hP⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx

end K3P

namespace K3P

open F26

theorem pieceBwd_proof : PieceBwd := by
  intro B W _ M _ _ cs hirr hcard χ e w p hwp hp q hq gq hgq h hh S hex
  obtain ⟨A', T, hA', hT, hTst, hTfree, rfl⟩ := hex
  have hFix : ∀ k : B, K3.InAq cs χ e w gq k →
      CoxeterSystem.geometricRepresentation cs h (TWM.fundW M k) = TWM.fundW M k :=
    fun k hk => K3PAux.fix_of_stab cs w p hp q gq h hgq hh _ hk.2
  have hT0 : ∀ k : B, K3.InAq cs χ e w gq k → ∀ b ∈ T, b k = 0 :=
    pieceFree_proof B W M cs hirr hcard χ e w p hwp hp q hq gq hgq h hh T hT hTst hTfree
  have hC1 : F48.CompatC1 (Glue.toF16 χ) := HXP1AAux.hC1 cs (Glue.toF16 χ)
  have hT2 := hT
  simp only [F16.gammaC, Finset.mem_filter, Finset.mem_powerset] at hT2
  obtain ⟨hTA, hTpair⟩ := hT2
  have hAA : A' ⊆ F16.aPos cs := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := hA' a ha
    exact HXE3AAux.neg_mem (cs := cs) k
  -- `-α_k` against a label `b ∈ aPos` with `b_k = 0`
  have hneg : ∀ (k : B) (b : B →₀ ℝ), b ∈ F16.aPos cs → b k = 0 →
      F16.Compat (Glue.toF16 χ) (-simpleRoot k) b :=
    fun k b hb hbk => (F48.EdgeAux.compat_neg_simpleRoot_iff cs (Glue.toF16 χ) hC1 k hb).mpr hbk
  have hnegA : ∀ (k l : B), k ≠ l → F16.Compat (Glue.toF16 χ) (-simpleRoot k) (-simpleRoot l) := by
    intro k l hkl
    apply hneg k _ (HXE3AAux.neg_mem (cs := cs) l)
    classical
    simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hkl]
  constructor
  · -- `A' ∪ T` is a cluster face
    simp only [F16.gammaC, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset hAA hTA, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haA | haT <;> rcases Finset.mem_union.mp hb with hbA | hbT
    · obtain ⟨k, -, rfl⟩ := hA' a haA
      obtain ⟨l, -, rfl⟩ := hA' b hbA
      exact hnegA k l (fun hkl => hab (by rw [hkl]))
    · obtain ⟨k, hk, rfl⟩ := hA' a haA
      exact hneg k b (hTA hbT) (hT0 k hk b hbT)
    · obtain ⟨k, hk, rfl⟩ := hA' b hbA
      exact (hC1.1 _ (hAA hbA) a (hTA haT)).mp (hneg k a (hTA haT) (hT0 k hk a haT))
    · exact hTpair a haT b hbT hab
  · -- `A' ∪ T` is stable
    refine ⟨?_, ?_, ?_⟩
    · have hEq : Set.EqOn (E3A.Flab (Glue.toF16 χ) e) id (A' : Set (B →₀ ℝ)) := by
        intro a ha
        obtain ⟨k, hk, rfl⟩ := hA' a (Finset.mem_coe.mp ha)
        exact K3PAux.flab_fix χ e k hk.1
      rw [Finset.coe_union, Set.image_union, hEq.image_eq, Set.image_id, hTst.1]
    · intro b hb hnf
      rcases Finset.mem_union.mp hb with hbA | hbT
      · obtain ⟨k, hk, rfl⟩ := hA' b hbA
        exact (hnf k hk.1 rfl).elim
      · exact hTst.2.1 b hbT hnf
    · intro j hj hjS
      rcases Finset.mem_union.mp hjS with hjA | hjT
      · obtain ⟨k, hk, hjk⟩ := hA' _ hjA
        have hjk' : j = k := K3PAux.negSimple_inj hjk
        subst hjk'
        rw [F26.Glue.geometricRepresentation_mul_apply, hFix j hk]
        exact (K3PAux.conj_apply_iff cs w gq _ _).mp hk.2
      · exact (hTfree j hj hjT).elim

end K3P

theorem K3.unitProof_K3 : K3.UNIT_K3 := by
  exact K3P.unit_of_pieces K3P.pieceFree_proof K3P.pieceFwd_proof K3P.pieceBwd_proof K3P.piecePt_proof

theorem K3.IsStable_bridge : @K3.IsStable = @K1.IsStable := rfl
