/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Library.Base016.MainOpt
public import Library.Base048.XApi
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT207

open F1 F16

open scoped Polynomial

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

-- word for word: sections Xi .. Window.

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `h = χ.order`, and `0` if there is none.  On `aPos` it is THE
level of `a` (`levIdx_spec`, `levIdx_eq`). -/
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

/-- the level index read in `ℤ/2(h+2)`, i.e. `ζ(a) = exp(iπ levIdx(a)/(h+2))`
(`k(R^m(-α_i)) = 2m`, `k(R^m(α_j)) = 2m+1`; `k(α_i) = h` for `i` white, `k(-α_j) = h+1` for `j` black). -/
noncomputable def kDec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    ZMod (2 * (χ.order + 2)) :=
  (levIdx χ a : ZMod (2 * (χ.order + 2)))

end Witness

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the
product of the `t_a = rootRefl cs a`, `a ∈ C ∩ Π^(i)`.  Only the levels `0 .. h+1` occur (`Π^(h+2) = Π^(0)` as
sets). -/
noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

/--  `v_C(θ) = U_C(θ)⁻¹ c`, `c = c_b c_w = χ.prod true * χ.prod false`
(`v_C(θ)` runs down a maximal chain `1 = v_C(h+1) < ⋯ < v_C(-1) = c` of `[1, c]`). -/
noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  The labels `x_a = (1 - c)⁻¹ a`,
`a ∈ C`, of every cluster `C` span `V`.  (A cluster is a reduced reflection factorisation of `c = c_b c_w` in level
order: the `x_a` of such a list are independent). -/
def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Inputs2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Fomin-Zelevinsky, Fomin-Reading; not in proj): every
cluster has `|B|` elements. -/
def ClusterPure [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → C.card = Fintype.card B

end Inputs2

section Window

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a^`: `a` itself if its level is `≤ θ` ("in the window"),
else its deck lift `-c⁻¹ a` (the deck transformation `T⁻¹`). -/
noncomputable def winLift [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if levIdx χ a ≤ θ then a
  else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) a

/-- `ε_b(a)`. `1` in the window, `-1` for a lifted root. -/
noncomputable def winSign [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℝ :=
  if levIdx χ a ≤ θ then 1 else -1

/-- `E(a, b)`. `κ(a)` is the level `k_a` in the window and
`k_a - (h + 2)` for a lifted root (an integer: no natural subtraction). -/
noncomputable def elapsed [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℤ :=
  (θ : ℤ) - (if levIdx χ a ≤ θ then (levIdx χ a : ℤ) else (levIdx χ a : ℤ) - ((χ.order : ℤ) + 2))

end Window

section Orient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def OrG (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det (Matrix.of fun i j =>
          Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j)) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

/--  (GO) AT ONE `(W, χ)`: the window matrix `G` itself has determinant of sign `o(C) o(C')` (the weight
`φ = 1` of the fork's Conjecture RR). -/
def GoSign (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det G) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

def GoDet (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      Matrix.det G * (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a =
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a'

end Orient

section PairDef

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The window data of a pair of clusters, indexed by `Fin n`: `h = χ.order` and, up to an enumeration `e : B ≃ Fin n`,
`E` and `G'` are the elapsed times and the window coordinates of two clusters `a` and `a'`. -/
def U3PairAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (h n : ℕ) (E : Fin n → Fin n → ℤ)
    (G' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  χ.order = h ∧ ∃ (e : B ≃ Fin n) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
    Function.Injective a ∧ Function.Injective a' ∧
      IsCluster χ (Finset.univ.image a) ∧ IsCluster χ (Finset.univ.image a') ∧
      (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) ∧
      (∀ i j, E i j = elapsed χ (levIdx χ (a' (e.symm j)) + 1) (a (e.symm i))) ∧
      ∀ i j, G' i j = G (e.symm i) (e.symm j)

end PairDef

section T207

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the roots of a cluster, enumerated by `B`, have a non-zero determinant in the standard basis of
`V`, given `ClusterSpans` (the labels `x_a = (1 - c)⁻¹ a` span `V`, and `1 - c` is bijective). -/
theorem cluster_det_ne_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hCS : ClusterSpans χ)
    (a : B → B →₀ ℝ) (ha : Function.Injective a) (hC : IsCluster χ (Finset.univ.image a)) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a ≠ 0 := by
  let _ := ha
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
  have hbij : Function.Bijective L := (F16.one_sub_cox_bijective cs χ).1
  have hL_xv : ∀ v : B →₀ ℝ, L (xv χ v) = v := by
    intro v
    dsimp only [L]
    rw [LinearMap.sub_apply, LinearMap.id_apply]
    exact F48.XApi.xv_spec cs χ v
  have hcoe : ((Finset.univ.image a : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) = Set.range a := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hspan_xv : Submodule.span ℝ (xv χ '' Set.range a) = ⊤ := by
    have h0 := hCS (Finset.univ.image a) hC
    rwa [hcoe] at h0
  have himg : L '' (xv χ '' Set.range a) = Set.range a := by
    ext y
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      rw [hL_xv v]
      exact hv
    · intro hy
      exact ⟨xv χ y, ⟨y, hy, rfl⟩, hL_xv y⟩
  have hmap_top : (⊤ : Submodule ℝ (B →₀ ℝ)).map L = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := hbij.2 y
    exact Submodule.mem_map.mpr ⟨x, Submodule.mem_top, hx⟩
  have hspan_a : Submodule.span ℝ (Set.range a) = ⊤ := by
    rw [← himg, ← Submodule.map_span L (xv χ '' Set.range a), hspan_xv, hmap_top]
  have hcard : Fintype.card B = Module.finrank ℝ (B →₀ ℝ) :=
    (Module.finrank_finsupp_self (R := ℝ) (ι := B)).symm
  have hli_a : LinearIndependent ℝ a :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_a.ge hcard
  exact ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).is_basis_iff_det.mp ⟨hli_a, hspan_a⟩).ne_zero

theorem det_ne_zero_of_goDet (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hGD : GoDet cs χ)
    (hCS : ClusterSpans χ) {h n : ℕ} {E : Fin n → Fin n → ℤ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hP : U3PairAt cs χ h n E G) : G.det ≠ 0 := by
  obtain ⟨_, e, a, a', G0, ha, ha', hC, hC', hexp, _, hG_eq⟩ := hP
  have hsub : G = G0.submatrix e.symm e.symm := by
    ext i j
    exact hG_eq i j
  rw [hsub, Matrix.det_submatrix_equiv_self e.symm G0]
  have hprod : G0.det * (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a =
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a' :=
    hGD a a' ha ha' hC hC' G0 hexp
  have hda' : (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a' ≠ 0 :=
    cluster_det_ne_zero χ hCS a' ha' hC'
  intro h0
  rw [h0, zero_mul] at hprod
  exact hda' hprod.symm

theorem det_ne_zero_of_goSign (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hGS : GoSign cs χ)
    (hCS : ClusterSpans χ) {h n : ℕ} {E : Fin n → Fin n → ℤ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hP : U3PairAt cs χ h n E G) : G.det ≠ 0 := by
  obtain ⟨_, e, a, a', G0, ha, ha', hC, hC', hexp, _, hG_eq⟩ := hP
  have hsub : G = G0.submatrix e.symm e.symm := by
    ext i j
    exact hG_eq i j
  rw [hsub, Matrix.det_submatrix_equiv_self e.symm G0]
  have hsign := hGS a a' ha ha' hC hC' G0 hexp
  set da : ℝ := (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a
  set da' : ℝ := (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a'
  have hda : da ≠ 0 := cluster_det_ne_zero χ hCS a ha hC
  have hda' : da' ≠ 0 := cluster_det_ne_zero χ hCS a' ha' hC'
  have hprod_ne : SignType.sign da * SignType.sign da' ≠ 0 := by
    rcases lt_trichotomy da 0 with ha_neg | ha_z | ha_pos
    · rcases lt_trichotomy da' 0 with ha'_neg | ha'_z | ha'_pos
      · rw [_root_.sign_neg ha_neg, _root_.sign_neg ha'_neg]; decide
      · exact absurd ha'_z hda'
      · rw [_root_.sign_neg ha_neg, _root_.sign_pos ha'_pos]; decide
    · exact absurd ha_z hda
    · rcases lt_trichotomy da' 0 with ha'_neg | ha'_z | ha'_pos
      · rw [_root_.sign_pos ha_pos, _root_.sign_neg ha'_neg]; decide
      · exact absurd ha'_z hda'
      · rw [_root_.sign_pos ha_pos, _root_.sign_pos ha'_pos]; decide
  intro h0
  rw [h0, _root_.sign_zero] at hsign
  exact hprod_ne hsign.symm

end T207

section Closed

def GoDetAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, GoDet cs χ

def ClusterSpansAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, ClusterSpans χ

def DetU3All : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ),
        U3PairAt cs χ h n E G → G.det ≠ 0

theorem detU3All_of_goDet (hGD : GoDetAll) (hCS : ClusterSpansAll) : DetU3All := by
  intro B W hFB hDB M hGW hFW cs hM χ h n E G hP
  exact det_ne_zero_of_goDet cs χ (hGD B W M cs hM χ) (hCS B W M cs hM χ) hP

end Closed

end HXT207
