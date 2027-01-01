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
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT197

open F1 F16

open scoped Polynomial

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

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

section DualRoot

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (GO 2.2 `U_>`, `Λ_>`): `levRange χ C i j = 1` when `j ≤ i`. -/
noncomputable def levRange [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (i < l ∧ l ≤ j))).map (F48.levProd χ C)).prod

/-- for `k_a ≤ θ` (`a` in the window, time `k_a`) the later lifts are the roots of `C` of levels `k_a < l ≤ θ`:
`ρ = U_> a`; for `k_a > θ` (`a` lifted to `-c⁻¹ a`, time `k_a - (h+2)`) the later lifts are `-c⁻¹ e`, `k_e > k_a`, then
all of `U(θ)`: `ρ = U(θ) c⁻¹ Λ_> c (-c⁻¹ a) = -U(θ) c⁻¹ Λ_> a`. -/
noncomputable def dualRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  if levIdx χ a ≤ θ then CoxeterSystem.geometricRepresentation cs (levRange χ C (levIdx χ a) θ) a
  else -CoxeterSystem.geometricRepresentation cs
    (chainU χ C θ * (χ.prod true * χ.prod false)⁻¹ * levRange χ C (levIdx χ a) (χ.order + 1)) a

/-- two different
roots of one level `l ≤ h + 1` are orthogonal. the glue supplies it. -/
def LevOrth [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ l : ℕ, l ≤ χ.order + 1 → ∀ e ∈ lev χ l, ∀ f ∈ lev χ l, e ≠ f → F16.CoxeterMatrix.geometricForm M e f = 0

/-- on `Φ_{≥-1}` the level index
is THE level. -/
def LevPart [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ {a : B →₀ ℝ} (_ha : a ∈ aPos cs), levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a)) ∧
    ∀ {a : B →₀ ℝ} {p : ℕ} (_hp : p ≤ χ.order + 1) (_ha : a ∈ lev χ p), levIdx χ a = p

/-- a cluster in level order is a reflection factorisation of `c`:
`f(h+1) ⋯ f(1) f(0) = c` for every cluster. `clusterFactor_of_proj`. -/
def ClusterFactor [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → F48.jvProd χ C = χ.prod true * χ.prod false

end DualRoot

section Gallery

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `g_(2m+1) = c^m`, `g_(2m+2) = c^m t-` (`c = t- t+ = χ.prod true * χ.prod false`,
`t- = c_b = χ.prod true`, `t+ = c_w = χ.prod false`):  `/`, `%` on `ℤ` are
Lean's Euclidean ones (`(-1) / 2 = -1`, `(-1) % 2 = 1`). -/
noncomputable def gT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) : W :=
  (χ.prod true * χ.prod false) ^ ((t - 1) / 2) * (if t % 2 = 0 then χ.prod true else 1)

/-- The set `{σ(g_t) α_v : v ∈ I(t)}`, where `I(t) = I-` (black, `true`) for odd `t` and `I(t) = I+` (white, `false`) for even
`t`: the vectors of the lifted roots of time `t` (for `0 ≤ t ≤ h + 1` the level `t`:
`lev_eq_frameB`; the deck shift `(t, v) ↦ (t + h + 2, -c v)`: `frameB_deck`). -/
noncomputable def frameB [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) : Set (B →₀ ℝ) :=
  {v | ∃ i, χ.colour i = decide (t % 2 = 1) ∧
    v = CoxeterSystem.geometricRepresentation cs (gT χ t) (simpleRoot i)}

noncomputable def posSys [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) : Set (B →₀ ℝ) :=
  CoxeterSystem.geometricRepresentation cs (gT χ t) '' positiveRoots cs

/-- for pairwise orthogonal roots, e.g. `S ⊆ B~_t`, the order does not matter. -/
noncomputable def reflProd (cs : CoxeterSystem M W) (S : Finset (B →₀ ℝ)) : W :=
  (S.toList.map (rootRefl cs)).prod

end Gallery

section Inputs3

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
for almost positive roots `a`, `b` with `k_a > k_b`, `a ∥ b ⟺ ω(b, a) = B(b, x_a) = 0`.  (Its `⟸` is used here.) -/
def EulerCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, levIdx χ b < levIdx χ a →
    (Compat χ a b ↔ F16.CoxeterMatrix.geometricForm M b (xv χ a) = 0)

/-- different roots of equal or adjacent levels are compatible. -/
def LevBelt [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ {a b : B →₀ ℝ} {p q : ℕ} (_hp : p ≤ χ.order + 1) (_hqp : q ≤ p) (_hpq : p ≤ q + 1)
    (_ha : a ∈ lev χ p) (_hb : b ∈ lev χ q) (_hab : a ≠ b), Compat χ a b

/-- levels differing by `1` modulo `h + 2`: a root of level `h + 1` and a
root of level `0` are compatible (`R` maps them to levels `1` and `2`). -/
def LevBeltWrap [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a b : B →₀ ℝ, a ∈ lev χ (χ.order + 1) → b ∈ lev χ 0 → Compat χ a b

/-- `posSys_succ`, `reflProd_frame`, `posSys_eq_frames`, `frameB_add_order`, `frameB_deck`,
`frameB_time_unique`, `lev_eq_frameB`, `frameB_orthogonal`. -/
def FRFacts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (t : ℤ) (v : B →₀ ℝ),
    v ∈ posSys cs χ (t + 1) ↔ (v ∈ posSys cs χ t ∧ v ∉ frameB cs χ t) ∨ -v ∈ frameB cs χ t) ∧
  (∀ (t : ℤ) (S : Finset (B →₀ ℝ)), (↑S : Set (B →₀ ℝ)) ⊆ frameB cs χ t →
    (∀ v ∈ posSys cs χ t, v ∉ S →
        CoxeterSystem.geometricRepresentation cs (reflProd cs S) v ∈ posSys cs χ t) ∧
      ∀ β ∈ S, CoxeterSystem.geometricRepresentation cs (reflProd cs S) β = -β) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ posSys cs χ t ↔ ∃ j : ℕ, j < χ.order ∧ v ∈ frameB cs χ (t + j)) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ frameB cs χ (t + χ.order) ↔ -v ∈ frameB cs χ t) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ frameB cs χ (t + ((χ.order : ℤ) + 2)) ↔
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) v ∈ frameB cs χ t) ∧
  (∀ {t t' : ℤ} {v : B →₀ ℝ}, v ∈ frameB cs χ t → v ∈ frameB cs χ t' →
    (t - t') % (2 * (χ.order : ℤ)) = 0) ∧
  (∀ (t : ℕ), t ≤ χ.order + 1 → lev χ t = frameB cs χ (t : ℤ)) ∧
  (∀ (t : ℤ) {u v : B →₀ ℝ}, u ∈ frameB cs χ t → v ∈ frameB cs χ t → u ≠ v →
    F16.CoxeterMatrix.geometricForm M u v = 0)

/-- `levProd_mul_self`, `levProd_apply_mem`, `levProd_apply_orth`, `dualRoot_step`,
`dualRoot_step_top`, `dualRoot_wrap`, `dualRoot_wrap_top`, `cf0_window`, `window_coeff_dualRoot`, `orth_dualRoot`,
`dualRoot_mem_roots`. -/
def WFFacts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 →
    F48.levProd χ C l * F48.levProd χ C l = 1) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C → a ∈ lev χ l →
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) a = -a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ) (v : B →₀ ℝ),
    (∀ e ∈ C, e ∈ lev χ l → F16.CoxeterMatrix.geometricForm M e v = 0) →
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v = v) ∧
  (∀ (C : Finset (B →₀ ℝ)) (θ : ℕ), θ + 1 ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), levIdx χ a ≠ θ + 1 →
    dualRoot cs χ C (θ + 1) a =
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1)) (dualRoot cs χ C θ a)) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ), θ + 1 ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C →
    levIdx χ a = θ + 1 → dualRoot cs χ C (θ + 1) a = a ∧ dualRoot cs χ C θ a = a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → levIdx χ a ≠ 0 →
    dualRoot cs χ C (χ.order + 1) a =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (dualRoot cs χ C 0 a))) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → a ∈ lev χ 0 →
    dualRoot cs χ C (χ.order + 1) a = -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a ∧
      dualRoot cs χ C 0 a = a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ), θ ≤ χ.order + 1 →
    chainU χ C θ * ((χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) *
      (χ.prod true * χ.prod false)) = χ.prod true * χ.prod false) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (b : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ),
    b = ∑ e ∈ C, g e • winLift χ θ e → ∀ (a : B →₀ ℝ), a ∈ C →
    g a = -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)))) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (e a : B →₀ ℝ), e ∈ C → a ∈ C →
    2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ (dualRoot cs χ C θ a)) = if e = a then 1 else 0) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (a : B →₀ ℝ), a ∈ C →
    dualRoot cs χ C θ a ∈ roots cs)

def ClockSign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    dualRoot cs χ C (levIdx χ a2) a = -a2

/-- `a2` above `a` in `W_θ(C)` (smaller elapsed time) gives
`ρ_a^(θ) ∈ Ψ_θ = Φ(θ + 1)`; below gives `ρ_a^(θ) ∈ -Φ(θ + 1)`. -/
def ClockLemma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ θ : ℕ, θ ≤ χ.order + 1 →
      (elapsed χ θ a2 < elapsed χ θ a → dualRoot cs χ C θ a ∈ posSys cs χ ((θ : ℤ) + 1)) ∧
      (elapsed χ θ a < elapsed χ θ a2 → -dualRoot cs χ C θ a ∈ posSys cs χ ((θ : ℤ) + 1))

end Inputs3

section Orient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def FlipSign {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ), Function.Injective a → v ∉ Set.range a →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image (Function.update a i v)) →
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a *
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) < 0

def FlipDet {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ), Function.Injective a → v ∉ Set.range a →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image (Function.update a i v)) →
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) =
        -(Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a

end Orient

section Inputs4

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the levels of exchange partners differ by `2 .. h`. -/
def PartnerGap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → ∀ (a2 : B →₀ ℝ), a2 ∉ C →
    IsCluster χ (insert a2 (C.erase a)) →
    levIdx χ a + 2 ≤ levIdx χ a2 + χ.order + 2 ∧ levIdx χ a2 + 2 ≤ levIdx χ a + χ.order + 2 ∧
      (levIdx χ a + 2 ≤ levIdx χ a2 ∨ levIdx χ a2 + 2 ≤ levIdx χ a)

def FRMore [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (t : ℤ), gT χ (t + 1) = gT χ t * χ.prod (decide (t % 2 = 1))) ∧
  (∀ (ω : B → B →₀ ℝ),
    (∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0) →
    ∀ (s : ℤ) (v : B), χ.colour v = decide (s % 2 = 1) →
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (xv χ (CoxeterSystem.geometricRepresentation cs (gT χ s) (simpleRoot v))) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gT χ (s + 2)) (ω v))

/-- the window coordinate at `a` of an almost positive root `b` is `≥ 0` if the partner `a2` is below `a`
(larger elapsed time) and `≤ 0` if it is above. -/
def OrdSign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ b ∈ aPos cs, ∀ g : (B →₀ ℝ) → ℝ, b = ∑ e ∈ C, g e • winLift χ (levIdx χ b + 1) e →
      (elapsed χ (levIdx χ b + 1) a < elapsed χ (levIdx χ b + 1) a2 → 0 ≤ g a) ∧
      (elapsed χ (levIdx χ b + 1) a2 < elapsed χ (levIdx χ b + 1) a → g a ≤ 0)

end Inputs4

section Gram

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every cluster `C`
and all compatible `e, f ∈ Φ_{≥-1}` (of levels `p`, `q`), `B(y(C, e), y(C, f)) = B(x_e, x_f)`. the scale of `B` does not matter. -/
def GramLabel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

end Gram

section Wall

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def wallRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (a : B →₀ ℝ) : B →₀ ℝ :=
  -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) (dualRoot cs χ C (χ.order + 1) a)

def Crossing [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a a2 b : B →₀ ℝ) : Prop :=
  Xor' (levIdx χ b + 1 < levIdx χ a) (levIdx χ b + 1 < levIdx χ a2)

/-- its conclusion word for word, the binders after its named hypotheses `hSPEC`, `hCFL`, `hCFH` as `∀` (those
three discharged by the glue).  The label is the window coordinates times the signs `winSign`, in the basis `x_e`. -/
def LabelWindow [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ) (g : (B →₀ ℝ) → ℝ),
    b = ∑ a ∈ C, g a • winLift χ (p + 1) a →
    labelY cs χ C p b = ∑ a ∈ C, (winSign χ (p + 1) a * g a) • xv χ a

/-- window coordinates exist. -/
def WindowExpand [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (b : B →₀ ℝ),
    b = ∑ a ∈ C, -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) • winLift χ θ a

/-- for clusters `C`, `C'` and `a ∈ C`, the window
coordinates at `a` of the roots `b ∈ C'` (each in its own window `levIdx b + 1`) are all `≥ 0` or all `≤ 0`. -/
def SCG [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ C' : Finset (B →₀ ℝ), IsCluster χ C' → ∀ a ∈ C,
    ∀ g : (B →₀ ℝ) → (B →₀ ℝ) → ℝ, (∀ b ∈ C', b = ∑ e ∈ C, g b e • winLift χ (levIdx χ b + 1) e) →
      (∀ b ∈ C', 0 ≤ g b a) ∨ (∀ b ∈ C', g b a ≤ 0)

end Wall

section Inputs8

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def MutRule [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ m m' : (B →₀ ℝ) → ℝ, a2 = ∑ e ∈ C, m e • winLift χ (levIdx χ a2 + 1) e →
      a = ∑ e ∈ insert a2 (C.erase a), m' e • winLift χ (levIdx χ a + 1) e →
    ∀ b ∈ aPos cs, ∀ g g2 : (B →₀ ℝ) → ℝ, b = ∑ e ∈ C, g e • winLift χ (levIdx χ b + 1) e →
      b = ∑ e ∈ insert a2 (C.erase a), g2 e • winLift χ (levIdx χ b + 1) e →
      g2 a2 = -g a ∧
        (elapsed χ (levIdx χ b + 1) a2 < elapsed χ (levIdx χ b + 1) a → ∀ e ∈ C.erase a, g2 e = g e + m e * g a) ∧
        (elapsed χ (levIdx χ b + 1) a < elapsed χ (levIdx χ b + 1) a2 → ∀ e ∈ C.erase a, g2 e = g e + m' e * g a)

end Inputs8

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

/-- for every finite irreducible `(W, χ)`. -/
def OrGAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, OrG cs χ

/-- for every finite irreducible `(W, χ)` (classical; named). -/
def FlipSignAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, FlipSign χ

section CQ

/-- The clock matrix of a function `φ : ℤ → ℝ`: the entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` the window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

/--  `σ(e) = sin(π e/(h+2))`. -/
noncomputable def sineClock (h : ℕ) (e : ℤ) : ℝ :=
  Real.sin (Real.pi * (e : ℝ) / ((h : ℝ) + 2))

/-- along the cosine clock `t ↦ cos(t (E - (h+2)/2)) ∘ G`,
`0 ≤ t ≤ π/(h+2)`, the determinant never vanishes. -/
def NondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)),
    (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det ≠ 0

/--  AM ("absolutely monotone at the corner" after the shift `x = x_c + y`): every coefficient `≥ 0`. -/
def IsAM (f : ℝ[X]) : Prop :=
  ∀ i : ℕ, 0 ≤ f.coeff i

/-- entry `(i, j)` is `T_(2E i j - h - 2)(u) * G i j` (CQ writes `T_|2E-h-2|`; `T_(-k) = T_k`).  `Z(cos(t/2))` is the
determinant of the cosine clock `cos(t(E - (h+2)/2)) ∘ G`, `Z(1) = det G`. -/
noncomputable def cornerDet (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  Matrix.det (Matrix.of fun i j => Polynomial.Chebyshev.T ℝ (2 * E i j - (h : ℤ) - 2) * Polynomial.C (G i j))

/-- NOT
proved. `det G ≠ 0` and every coefficient of `s0 Z(u0 + y)` is `≥ 0`,
`s0 = sign det G`, `u0 = cos(π/(2h))`. -/
def CAM (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.det ≠ 0 ∧
    IsAM (Polynomial.taylor (Real.cos (Real.pi / (2 * (h : ℝ))))
      (Polynomial.C ((SignType.sign G.det : SignType) : ℝ) * cornerDet h E G))

/-- whenever
`Z = T_h^r Z_r`, `s0 Z_r(u0) ≥ 0` (at a non-maximal level `Z_r(u0) = 0`; CQ states it per peeled block, and the
product of the block conditions is this one).  Implied by `CAM` (`peelSide_of_cam`). -/
def PeelSide (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (r : ℕ) (Zr : ℝ[X]), cornerDet h E G = Polynomial.Chebyshev.T ℝ (h : ℤ) ^ r * Zr →
    0 ≤ ((SignType.sign G.det : SignType) : ℝ) * Zr.eval (Real.cos (Real.pi / (2 * (h : ℝ))))

def CAMAll (Pair : (h n : ℕ) → (Fin n → Fin n → ℤ) → Matrix (Fin n) (Fin n) ℝ → Prop) : Prop :=
  ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), Pair h n E G → CAM h E G

/-- The condition `sign det G = sign det R`. It is used with `R = R_C⁻¹ R_C'` (the coordinates of
the roots of `C'` in the basis `C`, rows and columns in the orders of `G`). -/
def GO {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  SignType.sign G.det = SignType.sign R.det

end CQ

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

section Named

def CAMAllU3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, CAMAll (U3PairAt cs χ)

def EulerCompatAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, EulerCompat cs χ

def GramLabelAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, GramLabel cs χ

/-- its `labelY_window`, for every finite irreducible `(W, χ)`. -/
def ProjAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      LevPart cs χ ∧ LevBelt cs χ ∧ LevBeltWrap cs χ ∧ ClusterSpans χ ∧ LabelWindow cs χ

def FRWFAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      FRFacts cs χ ∧ FRMore cs χ ∧ LevOrth cs χ ∧ ClusterFactor cs χ ∧ WFFacts cs χ ∧ WindowExpand cs χ

/-- the conclusion is `PartnerGap`'s body. -/
def T192Gap : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), LevBelt cs χ → LevBeltWrap cs χ → LevPart cs χ → PartnerGap cs χ

def T192Sign : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      EulerCompat cs χ → LevBelt cs χ → LevBeltWrap cs χ → FRFacts cs χ → WFFacts cs χ → ClusterFactor cs χ →
        LevOrth cs χ → LevPart cs χ → ClockSign cs χ

def T192Clock : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      EulerCompat cs χ → LevBelt cs χ → LevBeltWrap cs χ → FRFacts cs χ → WFFacts cs χ → ClusterFactor cs χ →
        LevOrth cs χ → LevPart cs χ → ClockLemma cs χ

def T193Det : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ClockSign cs χ → PartnerGap cs χ → WFFacts cs χ → LevOrth cs χ → LevPart cs χ → FlipDet χ

def T193Flip : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ClockSign cs χ → PartnerGap cs χ → WFFacts cs χ → LevOrth cs χ → LevPart cs χ → ClusterSpans χ → FlipSign χ

def T193Ord : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ClockLemma cs χ → FRFacts cs χ → FRMore cs χ → WFFacts cs χ → ClusterFactor cs χ → LevOrth cs χ →
        LevPart cs χ → OrdSign cs χ

def T194SCG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      WFFacts cs χ → ClusterFactor cs χ → LevOrth cs χ → LevPart cs χ → ClusterSpans χ → LabelWindow cs χ →
        OrdSign cs χ → PartnerGap cs χ → GramLabel cs χ → SCG cs χ

def T195Mut : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ClockSign cs χ → PartnerGap cs χ → WFFacts cs χ → ClusterFactor cs χ → LevOrth cs χ → LevPart cs χ →
        WindowExpand cs χ → ClusterSpans χ → MutRule cs χ

def T196Det : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      SCG cs χ → OrdSign cs χ → MutRule cs χ → FlipDet χ → PartnerGap cs χ → WindowExpand cs χ → ClusterSpans χ →
        GoDet cs χ

def T196Sign : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, GoDet cs χ → ClusterSpans χ → GoSign cs χ

def T115OrG : Prop :=
  ∀ (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G R : Matrix (Fin n) (Fin n) ℝ),
    GO G R → NondegCos h E G → SignType.sign (wt (sineClock h) E G).det = SignType.sign R.det

def T185ND : Prop :=
  ∀ (Pair : (h n : ℕ) → (Fin n → Fin n → ℤ) → Matrix (Fin n) (Fin n) ℝ → Prop), CAMAll Pair →
    (∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), Pair h n E G → 1 ≤ h) →
    (∀ (h : ℕ), 1 ≤ h → ∀ {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ),
      CAM h E G → NondegCos h E G) →
    ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), Pair h n E G → NondegCos h E G

/-- the CQ stager's tasks. -/
def CamNondeg : Prop :=
  ∀ (h : ℕ), 1 ≤ h → ∀ {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ),
    CAM h E G → NondegCos h E G

end Named

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- ONE `(W, χ)`: -/
theorem orG_of_goSign_nondeg (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hT115 : T115OrG)
    (hND : ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ),
      U3PairAt cs χ h n E G → NondegCos h E G)
    (hGO : GoSign cs χ) : OrG cs χ := by
  classical
  intro a a' ha ha' hC hC' G hG
  let n := Fintype.card B
  let e : B ≃ Fin n := Fintype.equivFin B
  let E : Fin n → Fin n → ℤ := fun i j =>
    elapsed χ (levIdx χ (a' (e.symm j)) + 1) (a (e.symm i))
  let G' : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex e e G
  let A : Matrix B B ℝ := Matrix.of fun i j =>
    Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j
  have hp : U3PairAt cs χ χ.order n E G' := by
    refine ⟨rfl, e, a, a', G, ha, ha', hC, hC', hG, ?_, ?_⟩
    · intro i j; rfl
    · intro i j; rfl
  have hn := hND χ.order n E G' hp
  have hh := hT115 χ.order E G' G' (show GO G' G' from rfl) hn
  have hw : wt (sineClock χ.order) E G' = Matrix.reindex e e A := by
    ext i j
    rfl
  rw [hw] at hh
  change SignType.sign (Matrix.det (Matrix.reindex e e A)) =
    SignType.sign (Matrix.det (Matrix.reindex e e G)) at hh
  rw [Matrix.det_reindex_self, Matrix.det_reindex_self] at hh
  exact hh.trans (hGO a a' ha ha' hC hC' G hG)

/-- ONE `(W, χ)`: -/
theorem goSign_of_tasks (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hG2 : GramLabel cs χ)
    (hP : LevPart cs χ ∧ LevBelt cs χ ∧ LevBeltWrap cs χ ∧ ClusterSpans χ ∧ LabelWindow cs χ)
    (hT : FRFacts cs χ ∧ FRMore cs χ ∧ LevOrth cs χ ∧ ClusterFactor cs χ ∧ WFFacts cs χ ∧ WindowExpand cs χ)
    (t192g : T192Gap) (t192s : T192Sign) (t192c : T192Clock) (t193d : T193Det) (t193o : T193Ord) (t194 : T194SCG)
    (t195 : T195Mut) (t196d : T196Det) (t196s : T196Sign) : GoSign cs χ := by
  rcases hP with ⟨hLP, hBELT, hWRAP, hSP, hLW⟩
  rcases hT with ⟨hFR, hXV, hLO, hCF, hWF, hWE⟩
  have hPG := t192g B W M cs χ hBELT hWRAP hLP
  have hSG := t192s B W M cs hM χ hEC hBELT hWRAP hFR hWF hCF hLO hLP
  have hCL := t192c B W M cs hM χ hEC hBELT hWRAP hFR hWF hCF hLO hLP
  have hOS := t193o B W M cs hM χ hCL hFR hXV hWF hCF hLO hLP
  have hFD := t193d B W M cs hM χ hSG hPG hWF hLO hLP
  have hSCG := t194 B W M cs hM χ hWF hCF hLO hLP hSP hLW hOS hPG hG2
  have hMUT := t195 B W M cs hM χ hSG hPG hWF hCF hLO hLP hWE hSP
  have hGD := t196d B W M cs hM χ hSCG hOS hMUT hFD hPG hWE hSP
  exact t196s B W M cs hM χ hGD hSP

end Glue

theorem flipSignAll_of_tasks (hEC : EulerCompatAll) (hP : ProjAll) (hT : FRWFAll) (t192g : T192Gap)
    (t192s : T192Sign) (t193f : T193Flip) : FlipSignAll := by
  intro B W _ _ M _ _ cs hM χ
  rcases hP B W M cs hM χ with ⟨hLP, hBELT, hWRAP, hSP, hLW⟩
  rcases hT B W M cs hM χ with ⟨hFR, hXV, hLO, hCF, hWF, hWE⟩
  have hPG := t192g B W M cs χ hBELT hWRAP hLP
  have hSG := t192s B W M cs hM χ (hEC B W M cs hM χ) hBELT hWRAP hFR hWF hCF hLO hLP
  exact t193f B W M cs hM χ hSG hPG hWF hLO hLP hSP

theorem orGAll_of_tasks (hEC : EulerCompatAll) (hG2 : GramLabelAll) (hCAM : CAMAllU3) (hP : ProjAll)
    (hT : FRWFAll) (t192g : T192Gap) (t192s : T192Sign) (t192c : T192Clock) (t193d : T193Det) (t193o : T193Ord)
    (t194 : T194SCG) (t195 : T195Mut) (t196d : T196Det) (t196s : T196Sign) (hT115 : T115OrG) (hT185 : T185ND)
    (hD : CamNondeg) : OrGAll := by
  intro B W _ _ M _ _ cs hM χ
  have hh : ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ),
      U3PairAt cs χ h n E G → 1 ≤ h := by
    intro h n E G hp
    rw [← hp.1]
    exact orderOf_pos (χ.prod true * χ.prod false)
  have hND := hT185 (U3PairAt cs χ) (hCAM B W M cs hM χ) hh hD
  have hGO := goSign_of_tasks cs hM χ (hEC B W M cs hM χ) (hG2 B W M cs hM χ)
    (hP B W M cs hM χ) (hT B W M cs hM χ) t192g t192s t192c t193d t193o t194 t195 t196d t196s
  exact orG_of_goSign_nondeg cs hM χ hT115 hND hGO

end HXT197
