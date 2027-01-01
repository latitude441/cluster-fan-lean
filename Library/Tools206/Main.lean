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

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT206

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

section TaskProps

def T65_elapsed_mem : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ :
    Bicolouring cs), ∀ (p : ℕ), p ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), 0 ≤ elapsed χ (p + 1) a ∧ elapsed χ (p + 1) a ≤
    (χ.order : ℤ) + 2

def T65_window_support_sine_pos : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs, (∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ
    (levIdx χ a)) → ClusterSpans χ → ClusterPure χ → (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ),
    p ≤ χ.order + 1 → b ∈ lev χ p → labelY cs χ C p b = CoxeterSystem.geometricRepresentation cs (chainV χ C p) (xv χ
    b)) → (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ), ∃ g : (B →₀ ℝ) → ℝ, v = ∑ a ∈ C, g a •
    winLift χ θ a) → (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ), v = ∑ a ∈ C,
    g a • winLift χ θ a → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ v) = ∑ a ∈ C, (winSign χ θ a *
    g a) • xv χ a) → ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ), p ≤ χ.order + 1 → b ∈ lev χ p →
    ∀ (g : (B →₀ ℝ) → ℝ), b = ∑ a ∈ C, g a • winLift χ (p + 1) a → ∀ a ∈ C, g a ≠ 0 → 0 < Real.sin (Real.pi * (elapsed
    χ (p + 1) a : ℝ) / ((χ.order : ℝ) + 2))

/-- their types word for word) at every finite irreducible `(W, χ)`. -/
def T65Inputs : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs, (∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ
    (levIdx χ a)) ∧ ClusterSpans χ ∧ ClusterPure χ ∧ (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ),
    p ≤ χ.order + 1 → b ∈ lev χ p → labelY cs χ C p b = CoxeterSystem.geometricRepresentation cs (chainV χ C p) (xv χ
    b)) ∧ (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ), ∃ g : (B →₀ ℝ) → ℝ, v = ∑ a ∈ C, g a •
    winLift χ θ a) ∧ (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ), v = ∑ a ∈ C,
    g a • winLift χ θ a → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ v) = ∑ a ∈ C, (winSign χ θ a *
    g a) • xv χ a)

end TaskProps

section Range

/-- The integer step: an integer `e` with `0 ≤ e ≤ h + 2` and `sin(π e / (h + 2)) > 0` lies in `1 .. h + 1`. -/
theorem range_of_sin_pos (h : ℕ) (e : ℤ) (he0 : 0 ≤ e) (he2 : e ≤ (h : ℤ) + 2)
    (hs : 0 < Real.sin (Real.pi * (e : ℝ) / ((h : ℝ) + 2))) : 1 ≤ e ∧ e ≤ (h : ℤ) + 1 := by
  have hne0 : e ≠ 0 := by
    intro heq
    subst heq
    have hzero : Real.pi * ((0 : ℤ) : ℝ) / ((h : ℝ) + 2) = 0 := by simp
    rw [hzero, Real.sin_zero] at hs
    exact lt_irrefl (0 : ℝ) hs
  have hneTop : e ≠ (h : ℤ) + 2 := by
    intro heq
    subst heq
    have hden : ((h : ℝ) + 2) ≠ 0 := by
      apply ne_of_gt
      exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg h) zero_lt_two
    have hpi : Real.pi * (((h : ℤ) + 2 : ℤ) : ℝ) / ((h : ℝ) + 2) = Real.pi := by
      have hcast : (((h : ℤ) + 2 : ℤ) : ℝ) = (h : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      exact mul_div_cancel_right₀ Real.pi hden
    rw [hpi, Real.sin_pi] at hs
    exact lt_irrefl (0 : ℝ) hs
  refine ⟨?_, ?_⟩
  · omega
  · omega

theorem windowRange_u3 (hmem : T65_elapsed_mem) (hsin : T65_window_support_sine_pos) (hin : T65Inputs) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), U3PairAt cs χ h n E G →
        ∀ i j, G i j ≠ 0 → 1 ≤ E i j ∧ E i j ≤ (h : ℤ) + 1 := by
  intro B W _ _ M _ _ cs hM χ h n E G hU i j hGnz
  rcases hU with ⟨hord, e, a, a', G0, ha, ha', hC, hC', hsum, hE, hGeq⟩
  rcases hin B W M cs hM χ with ⟨hSPEC, hCS, hPURE, hSL, hEX, hWL⟩
  rw [hGeq i j] at hGnz
  let i0 : B := e.symm i
  let j0 : B := e.symm j
  have : Nonempty B := ⟨j0⟩
  let b : B →₀ ℝ := a' j0
  let p : ℕ := levIdx χ b
  let g : (B →₀ ℝ) → ℝ := fun x => G0 (Function.invFun a x) j0
  have hbpos : b ∈ aPos cs := by
    rcases hC' with ⟨hγ, _⟩
    have hsub : Finset.univ.image a' ⊆ aPos cs :=
      ((CpfApi.mem_gammaC_iff χ (Finset.univ.image a')).mp hγ).1
    exact hsub (Finset.mem_image_of_mem a' (Finset.mem_univ j0))
  have hp : p ≤ χ.order + 1 ∧ b ∈ lev χ p := hSPEC hbpos
  have hraw : b = ∑ i : B, G0 i j0 • winLift χ (p + 1) (a i) := hsum j0
  have hcoef : ∀ t : B, g (a t) = G0 t j0 := by
    intro t
    simpa [g] using congrArg (fun u => G0 u j0) (Function.leftInverse_invFun ha t)
  have hsumb : b = ∑ x ∈ Finset.univ.image a, g x • winLift χ (p + 1) x := by
    have hinj : Set.InjOn a (↑(Finset.univ : Finset B)) := by
      intro x _ y _ hxy
      exact ha hxy
    rw [Finset.sum_image hinj]
    rw [hraw]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [hcoef t]
  have hmemC : a i0 ∈ Finset.univ.image a :=
    Finset.mem_image_of_mem a (Finset.mem_univ i0)
  have hgne : g (a i0) ≠ 0 := by
    rw [hcoef i0]
    simpa [i0, j0] using hGnz
  have hsinE :
      0 < Real.sin (Real.pi * (elapsed χ (p + 1) (a i0) : ℝ) / ((χ.order : ℝ) + 2)) :=
    hsin B W M cs hM χ hSPEC hCS hPURE hSL hEX hWL (Finset.univ.image a) hC b p hp.1 hp.2 g
      hsumb (a i0) hmemC hgne
  have hEij : E i j = elapsed χ (p + 1) (a i0) := by
    simpa [i0, j0, b, p] using hE i j
  have hbd := hmem B W M cs χ p hp.1 (a i0)
  have h0 : 0 ≤ E i j := by simpa [hEij] using hbd.1
  have h2 : E i j ≤ (h : ℤ) + 2 := by simpa [hEij, hord] using hbd.2
  have hs : 0 < Real.sin (Real.pi * (E i j : ℝ) / ((h : ℝ) + 2)) := by
    simpa [hEij, hord] using hsinE
  exact range_of_sin_pos h (E i j) h0 h2 hs

end Range

end HXT206
