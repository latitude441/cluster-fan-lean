/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base077.Basic
public import Library.Base078.Basic
public import Library.Base079.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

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

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- its statement as a Prop, `hCP` left to
the consumer; a compatible pair `e, f` of `Φ_{≥-1}`, `e` of level `p ≤ h + 1`, `f` of level
`q ≤ p`, has `B(x_e, f) = 0`. -/
def FormXvCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f → ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p →
    e ∈ lev χ p → f ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ e) f = 0

/-- 5 <= d <= h - 3"; -/
def G2Middle [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q + 5 ≤ p → p + 3 ≤ q + χ.order → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

end Inputs

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  The indices of colour
`decide (k % 2 = 1)`: white (`I+`) for even `k`, black (`I-`) for odd `k`, in a fixed order (`Finset.toList`). -/
noncomputable def blockLetters [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))).toList

/-- `g_0 = t+ = c_w = χ.prod false` and `g_(k+1) = g_k ρ_k`, where `ρ_k = χ.prod (decide (k % 2 = 1))`
(`t+ = c_w` for even `k`, `t- = c_b` for odd `k`; `c = c_b c_w = t- t+`, `t+` acting first). -/
noncomputable def gLev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ → W
  | 0 => χ.prod false
  | k + 1 => gLev χ k * χ.prod (decide (k % 2 = 1))

/-- the root at the position `(k, t)` of the word `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)`. -/
noncomputable def posRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (gLev χ k) (simpleRoot t)

open Classical in
/-- the `t` of `blockLetters χ k` with
`posRoot cs χ k t ∉ C` (the positions of `Q` at level `k` that are not in `C`). -/
noncomputable def keptLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (k : ℕ) : List B :=
  (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∉ C))

/-- the kept letters of the levels `i, i + 1, …, j - 1`, level by level (`j - i` is natural
subtraction: the empty word when `j ≤ i`). -/
noncomputable def keptWord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : List B :=
  ((List.range' i (j - i)).map (keptLetters cs χ C)).flatten

noncomputable def keptProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  cs.wordProd (keptWord cs χ C i j)

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

/-- natural subtraction as in `keptWord`. -/
noncomputable def rhoProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) : W :=
  cs.wordProd (blockWord χ i (j - i))

end Pos

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  `x ≤ y` iff some reduced word
of `y` has a subword (a `List.Sublist`) whose product is `x`.
"Proposition 1.3.4 (Subword Property). Let v = s1 · · · sr be a reduced expression. Then u ≤ v if and only if there
exists a reduced expression si1 · · · sik of u such that 1 ≤ i1 ≤ · · · ≤ ik ≤ r." -/
def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- `z` has no right descent in `J`. -/
def NoRightDescent (cs : CoxeterSystem M W) (J : Set B) (z : W) : Prop :=
  ∀ s ∈ J, cs.length z < cs.length (z * cs.simple s)

/-- `z` has no left descent in `I`. -/
def NoLeftDescent (cs : CoxeterSystem M W) (I : Set B) (z : W) : Prop :=
  ∀ s ∈ I, cs.length z < cs.length (cs.simple s * z)

/-- an element of `x W_J` with no right descent in `J`, chosen by
`Classical.epsilon` (one exists: strip right descents in `J`; it is unique, Bjorner-Brenti Prop 2.4.4). -/
noncomputable def projR (cs : CoxeterSystem M W) (J : Set B) (x : W) : W :=
  Classical.epsilon (fun z : W => (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z)

/-- `y` lies in the parabolic double coset `W_I x W_J`. -/
def InDCoset (cs : CoxeterSystem M W) (I J : Set B) (x y : W) : Prop :=
  ∃ u ∈ parabolic cs I, ∃ v ∈ parabolic cs J, y = u * x * v

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every cluster `C` the kept letters of
`Q = ρ_0 ρ_1 ⋯ ρ_(h+1)` form a reduced word of `w₀` (the clusters are facets of the subword complex `Δ(Q, w₀)`). "Theorem 2.2. The subword complex ∆(cw◦(c), w◦) is
isomorphic to the c-cluster complex. The isomorphism is given by sending the letter ci of c to the negative root
−αci, and the letter wi of w◦(c) to the positive root w1 · · · wi−1(αwi)."  The fork's verdict: exact on 10 crystallographic groups, both bipartitions.  CLS's written proof covers
two-element faces only; clusters in facets: -/
def ClusterIsFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C →
    cs.IsReduced (keptWord cs χ C 0 (χ.order + 2)) ∧
      cs.wordProd (keptWord cs χ C 0 (χ.order + 2)) = F16.longest cs Set.univ

/-- Bjorner-Brenti Cor 2.2.5: `x ≤ y ⇒ x⁻¹ ≤ y⁻¹` in the Bruhat order.
"Proposition 1.3.6. Let W be a finite Coxeter group with maximum element w0 . Then the following are equivalent:
(i) u ≤ v; (ii) u−1 ≤ v −1".  The fork's verdict: -/
def BruhatInv (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → bruhatLE cs x⁻¹ y⁻¹

/-- Bjorner-Brenti Prop 2.3.4: `x ≤ y ⇔ w₀ y ≤ w₀ x`.  Source: -/
def BruhatW0 [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y ↔ bruhatLE cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x)

/-- Bjorner-Brenti Prop 2.5.1: `x ↦ x^J` is order-preserving. -/
def ProjMono (cs : CoxeterSystem M W) : Prop :=
  ∀ (J : Set B) (x y : W), bruhatLE cs x y → bruhatLE cs (projR cs J x) (projR cs J y)

/-- a double coset `W_I x W_J`
contains at most one element of `^I W ∩ W^J`. "Proposition 2.7. Let (W, S) be a Coxeter system, and fix I, J ⊆ S. (a) Every parabolic double
coset in WI \W/WJ has a unique minimal element with respect to Bruhat order. As Bruhat order is graded by length,
this element is also the unique element of minimal length. -/
def DCosetMinUnique (cs : CoxeterSystem M W) : Prop :=
  ∀ (I J : Set B) (z z' : W), NoLeftDescent cs I z → NoRightDescent cs J z → NoLeftDescent cs I z' →
    NoRightDescent cs J z' → InDCoset cs I J z z' → z = z'

/-- Steinberg, Bourbaki Lie V par. 6 Ex. not part of the fork's check: for
every `i` the `h` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+h-1)` form a reduced word of `w₀`. -/
def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

/-- Bourbaki Lie V par. 3.3 Prop. not part of the fork's check:
`Stab_W(ω_t) = W_(S - t)`. -/
def StabOmega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (t : B) (w : W), CoxeterSystem.geometricRepresentation cs w (ω t) = ω t ↔ w ∈ parabolic cs {t}ᶜ

end NamedInputs

/-! ## The task Props (each staged task's theorem as a Prop, its hypotheses first; hypotheses, never axioms) -/
section TaskProps

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- its statement as a Prop. -/
def TypeLev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  IsIrreducible M → ∀ p : ℕ, p ≤ χ.order + 1 → ∀ b : B →₀ ℝ,
    (b ∈ lev χ p ↔ ∃ t, χ.colour t = decide (p % 2 = 1) ∧ b = posRoot cs χ p t)

/-- its statement as a Prop. -/
def TypeLabelForm [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsIrreducible M → IsFundamentalWeights M ω → ∀ (C : Finset (B →₀ ℝ)) (p q : ℕ), q ≤ p → p ≤ χ.order + 1 →
    ∀ te tf : B, χ.colour te = decide (p % 2 = 1) → χ.colour tf = decide (q % 2 = 1) →
      CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
        (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
          (CoxeterSystem.geometricRepresentation cs (keptProd cs χ C (q + 2) (min (p + 2) (χ.order + 2))) (ω te))

/-- its statement as a Prop. -/
def TypeXForm [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ p q : ℕ, q ≤ p → ∀ te tf : B, χ.colour te = decide (p % 2 = 1) →
    χ.colour tf = decide (q % 2 = 1) →
      CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) =
        (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te))

/-- its statement as a Prop. -/
def TypeEuler [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ p q : ℕ, q ≤ p → ∀ te tf : B, χ.colour te = decide (p % 2 = 1) →
    CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (posRoot cs χ q tf) =
      (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot tf)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te))

/-- its statement as a Prop. -/
def IntervalUpper [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → ∀ (C : Finset (B →₀ ℝ)) (j k : ℕ), k ≤ j + χ.order →
    bruhatLE cs (keptProd cs χ C j k) (rhoProd cs χ j k)

/-- its statement as a Prop. -/
def IntervalLower [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ClusterIsFacet cs χ → SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ C : Finset (B →₀ ℝ), IsCluster χ C →
    ∀ j k : ℕ, j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 2 →
      bruhatLE cs (rhoProd cs χ (j + 2) k) (keptProd cs χ C j k)

/-- its statement as a Prop. -/
def DCosetConvex (cs : CoxeterSystem M W) : Prop :=
  BruhatInv cs → ProjMono cs → DCosetMinUnique cs → ∀ (I J : Set B) (x a b y : W), InDCoset cs I J x a →
    InDCoset cs I J x b → bruhatLE cs a y → bruhatLE cs y b → InDCoset cs I J x y

/-- its statement as a Prop. -/
def EndpointsDCoset [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  StabOmega cs ω → ∀ j k : ℕ, j + 2 ≤ k → ∀ tp : B, χ.colour tp = decide (j % 2 = 1) →
    ∀ tq : B, CoxeterMatrix.geometricForm M (simpleRoot tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) = 0 →
      InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k) (rhoProd cs χ j k)

/--  For a cluster `C`, a window `[j, k)` with `2 ≤ k - j ≤ h`, `k ≤ h + 2`, and
`tp` of the colour of `j`: if the Euler form `B(α_tp, M ω_tq)` vanishes, then `F(u) = F(M)`, `F(v) = B(ω_tp, v ω_tq)`,
`u = τ_j ⋯ τ_(k-1)` (the kept letters of `C`), `M = ρ_j ⋯ ρ_(k-1)`. -/
def WindowEuler [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ (j k : ℕ) (tp tq : B), j + 2 ≤ k → k ≤ j + χ.order →
    k ≤ χ.order + 2 → χ.colour tp = decide (j % 2 = 1) →
    CoxeterMatrix.geometricForm M (simpleRoot tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) = 0 →
    CoxeterMatrix.geometricForm M (ω tp)
        (CoxeterSystem.geometricRepresentation cs (keptProd cs χ C j k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq))

end TaskProps

section BruhatLib

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (Bjorner-Brenti Def 2.1.1, one step of the Bruhat order): `x = y t` for a reflection `t` with
`ℓ(x) < ℓ(y)`. -/
def bruhatStep (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ x = y * t ∧ cs.length x < cs.length y

/-- the Bruhat order as the reflexive-transitive closure of `bruhatStep` (Bjorner-Brenti's `u ≤ w`). -/
def bruhatT (cs : CoxeterSystem M W) : W → W → Prop :=
  Relation.ReflTransGen (bruhatStep cs)

/-- (Bjorner-Brenti Thm 2.2.2, subword => order): the product of ANY sublist of a reduced word
of `y` is below `y` in `bruhatT`. -/
def SubwordToChain (cs : CoxeterSystem M W) : Prop :=
  ∀ ws ws' : List B, cs.IsReduced ws → ws'.Sublist ws → bruhatT cs (cs.wordProd ws') (cs.wordProd ws)

/-- (Bjorner-Brenti Thm 2.2.2, order => subword, strong form): -/
def ChainToSubword (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatT cs x y → ∀ ws : List B, cs.IsReduced ws → cs.wordProd ws = y →
    ∃ ws' : List B, ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- `bruhatLE` does not depend on the reduced word): -/
def SubwordProperty (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → ∀ ws : List B, cs.IsReduced ws → cs.wordProd ws = y →
    ∃ ws' : List B, ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- `bruhatLE` is transitive. -/
def BruhatTrans (cs : CoxeterSystem M W) : Prop :=
  ∀ x y z : W, bruhatLE cs x y → bruhatLE cs y z → bruhatLE cs x z

end BruhatLib

section N1Props

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
"2. If δ(T ) = π, then there are two distinct σ ∈ T such that T r σ represents π.": -/
def RidgeDeltaWord [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ (T : List B) (i : ℕ), i < T.length → cs.IsReduced (T.eraseIdx i) →
    cs.wordProd (T.eraseIdx i) = F16.longest cs Set.univ →
      ∃ j < T.length, j ≠ i ∧ cs.IsReduced (T.eraseIdx j) ∧ cs.wordProd (T.eraseIdx j) = F16.longest cs Set.univ

/-- the facets of `Δ(Q, π)` are the
complements of the subwords of `Q` that are reduced words of `π`:
the kept letters of `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)` (the positions whose root is not in `D`) form a reduced word of `w₀`.
`ClusterIsFacet` says exactly: every cluster is a `DeltaFacet`. -/
def DeltaFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Finset (B →₀ ℝ)) :
    Prop :=
  cs.IsReduced (keptWord cs χ D 0 (χ.order + 2)) ∧
    cs.wordProd (keptWord cs χ D 0 (χ.order + 2)) = F16.longest cs Set.univ

open Classical in
/-- every ridge of `Δ(Q, w₀)` lies in a second facet.  If `insert β P`
is a facet (`β ∈ Φ_{≥-1}`, `β ∉ P`), then so is `insert β' P` for some `β' ∈ Φ_{≥-1}`, `β' ∉ P`, `β' ≠ β`. -/
def RidgeDeltaRoots [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (P : Finset (B →₀ ℝ)) (β : B →₀ ℝ), β ∈ aPos cs → β ∉ P → DeltaFacet cs χ (insert β P) →
    ∃ β' ∈ aPos cs, β' ∉ P ∧ β' ≠ β ∧ DeltaFacet cs χ (insert β' P)

/-- if the position `(j, tp)` is in `C`, the kept letters of the
levels `j .. k-1` lie below `s_tp ρ_j ⋯ ρ_(k-1)`. -/
def KeptLeTpRho [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → ∀ (C : Finset (B →₀ ℝ)) (j k : ℕ) (tp : B), j < k → k ≤ j + χ.order →
    χ.colour tp = decide (j % 2 = 1) → posRoot cs χ j tp ∈ C →
      bruhatLE cs (keptProd cs χ C j k) (cs.simple tp * rhoProd cs χ j k)

def RhoLeKeptFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ D : Finset (B →₀ ℝ), DeltaFacet cs χ D →
    ∀ j k : ℕ, j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 2 →
      bruhatLE cs (rhoProd cs χ (j + 2) k) (keptProd cs χ D j k)

/-- if `D` is a facet of `Δ` and the position `(k, tq)` is in
`D`, then `ρ_(j+2) ⋯ ρ_(k-1) s_tq` lies below the kept letters of the levels `j .. k-1`. -/
def RhoTqLeKept [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ D : Finset (B →₀ ℝ), DeltaFacet cs χ D →
    ∀ (j k : ℕ) (tq : B), j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 1 → χ.colour tq = decide (k % 2 = 1) →
      posRoot cs χ k tq ∈ D → bruhatLE cs (rhoProd cs χ (j + 2) k * cs.simple tq) (keptProd cs χ D j k)

/-- its statement as a Prop. -/
def EndpointIdentity [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ j k : ℕ, j + 2 ≤ k → ∀ tp : B, χ.colour tp = decide (j % 2 = 1) → ∀ tq : B,
    CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) +
        2 * CoxeterMatrix.geometricForm M (simpleRoot tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq))

/-- every facet of `Δ(Q, w₀)` inside `Φ_{≥-1}` is a face of
the cluster complex (its roots are pairwise compatible). -/
def FacetCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ D : Finset (B →₀ ℝ), D ⊆ aPos cs → DeltaFacet cs χ D → D ∈ gammaC χ

end N1Props

section HelperProps

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T84_lev_iff_posRoot : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) {p : ℕ} (hp : p ≤ χ.order + 1) (b : B →₀ ℝ),
    b ∈ lev χ p ↔ ∃ t, χ.colour t = decide (p % 2 = 1) ∧ b = posRoot cs χ p t

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T84_form_labelY_posRoot : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
      (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
      (C : Finset (B →₀ ℝ)) {p q : ℕ} (hqp : q ≤ p) (hp : p ≤ χ.order + 1) {te tf : B}
      (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1)),
    CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
        (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
          (CoxeterSystem.geometricRepresentation cs (keptProd cs χ C (q + 2) (min (p + 2) (χ.order + 2))) (ω te))

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T84_form_xv_posRoot : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
      (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) {p q : ℕ} (hqp : q ≤ p) {te tf : B}
      (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1)),
    CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) =
        (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te))

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T84_form_xv_posRoot_root : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
      (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) {p q : ℕ} (hqp : q ≤ p) {te : B}
      (tf : B) (hte : χ.colour te = decide (p % 2 = 1)),
    CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (posRoot cs χ q tf) =
        (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot tf)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te))

/-- the conjunction of its Props above (the hypothesis
`hT84`). -/
def HX84 : Prop :=
  T84_lev_iff_posRoot ∧ T84_form_labelY_posRoot ∧ T84_form_xv_posRoot ∧ T84_form_xv_posRoot_root

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T85_kept_le_rho : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
      (hN3 : SteinbergWord cs χ) (C : Finset (B →₀ ℝ)) {j k : ℕ} (hk : k ≤ j + χ.order),
    bruhatLE cs (keptProd cs χ C j k) (rhoProd cs χ j k)

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T85_rho_le_kept : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
      (hN1 : ClusterIsFacet cs χ) (hN3 : SteinbergWord cs χ) (hInv : BruhatInv cs) (hW0 : BruhatW0 cs)
      (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {j k : ℕ} (h2 : j + 2 ≤ k) (hk : k ≤ j + χ.order)
      (htop : k ≤ χ.order + 2),
    bruhatLE cs (rhoProd cs χ (j + 2) k) (keptProd cs χ C j k)

/-- the conjunction of its Props above (the hypothesis
`hT85`). -/
def HX85 : Prop :=
  T85_kept_le_rho ∧ T85_rho_le_kept

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T86_dcoset_convex : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hInv : BruhatInv cs) (hMono : ProjMono cs)
      (hUniq : DCosetMinUnique cs) (I J : Set B) {x a b y : W} (ha : InDCoset cs I J x a) (hb : InDCoset cs I J x b)
      (hay : bruhatLE cs a y) (hyb : bruhatLE cs y b),
    InDCoset cs I J x y

/-- the conjunction of its Props above (the hypothesis
`hT86`). -/
def HX86 : Prop :=
  T86_dcoset_convex

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T87_endpoint_identity : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
      (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) {j k : ℕ} (h2 : j + 2 ≤ k) {tp : B}
      (htp : χ.colour tp = decide (j % 2 = 1)) (tq : B),
    CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) =
        CoxeterMatrix.geometricForm M (ω tp)
            (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) +
          2 * CoxeterMatrix.geometricForm M (simpleRoot tp)
            (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq))

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T87_endpoints_dcoset : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
      (ω : B → B →₀ ℝ) (hN4 : StabOmega cs ω) {j k : ℕ} (h2 : j + 2 ≤ k) {tp : B}
      (htp : χ.colour tp = decide (j % 2 = 1)) (tq : B)
      (hE : CoxeterMatrix.geometricForm M (simpleRoot tp)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) = 0),
    InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k) (rhoProd cs χ j k)

/-- the conjunction of its Props above (the hypothesis
`hT87`). -/
def HX87 : Prop :=
  T87_endpoint_identity ∧ T87_endpoints_dcoset

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T88_window_euler : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
      (ω : B → B →₀ ℝ) (hN1 : ClusterIsFacet cs χ) (hInv : BruhatInv cs)
      (hW0 : BruhatW0 cs) (hMono : ProjMono cs) (hUniq : DCosetMinUnique cs) (hN3 : SteinbergWord cs χ)
      (hN4 : StabOmega cs ω) (hUp : IntervalUpper cs χ) (hLo : IntervalLower cs χ) (hCv : DCosetConvex cs)
      (hEnd : EndpointsDCoset cs χ ω),
    WindowEuler cs χ ω

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T88_g2Middle_of_window : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
      (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
      (hLev : TypeLev cs χ) (hLab : TypeLabelForm cs χ ω) (hX : TypeXForm cs χ ω) (hEu : TypeEuler cs χ ω)
      (hFX : FormXvCompat cs χ) (hWE : WindowEuler cs χ ω),
    G2Middle cs χ

/-- the conjunction of its Props above (the hypothesis
`hT88`). -/
def HX88 : Prop :=
  T88_window_euler ∧ T88_g2Middle_of_window

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T89_bruhatInv : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W),
    BruhatInv cs

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T89_stabOmega_of_fundamental : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
      (hω : IsFundamentalWeights M ω),
    StabOmega cs ω

/-- the conjunction of its Props above (the hypothesis
`hT89`). -/
def HX89 : Prop :=
  T89_bruhatInv ∧ T89_stabOmega_of_fundamental

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T103_steinbergWord : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs),
    SteinbergWord cs χ

/-- the conjunction of its Props above (the hypothesis
`hT103`). -/
def HX103 : Prop :=
  T103_steinbergWord

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T104_dcosetMinUnique : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W),
    DCosetMinUnique cs

/-- the conjunction of its Props above (the hypothesis
`hT104`). -/
def HX104 : Prop :=
  T104_dcosetMinUnique

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T105_subwordToChain : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W),
    SubwordToChain cs

/-- the conjunction of its Props above (the hypothesis
`hT105`). -/
def HX105 : Prop :=
  T105_subwordToChain

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T106_chainToSubword : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W),
    ChainToSubword cs

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T106_subwordProperty : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hL1 : SubwordToChain cs),
    SubwordProperty cs

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T106_bruhatTrans : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hSP : SubwordProperty cs),
    BruhatTrans cs

/-- the conjunction of its Props above (the hypothesis
`hT106`). -/
def HX106 : Prop :=
  T106_chainToSubword ∧ T106_subwordProperty ∧ T106_bruhatTrans

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T107_bruhatW0 : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W) (hL1 : SubwordToChain cs) (hL2 : ChainToSubword cs),
    BruhatW0 cs

/-- the conjunction of its Props above (the hypothesis
`hT107`). -/
def HX107 : Prop :=
  T107_bruhatW0

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T108_projMono : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hSP : SubwordProperty cs) (hTr : BruhatTrans cs),
    ProjMono cs

/-- the conjunction of its Props above (the hypothesis
`hT108`). -/
def HX108 : Prop :=
  T108_projMono

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T120_ridge_delta : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W),
    RidgeDeltaWord cs

/-- the conjunction of its Props above (the hypothesis
`hT120`). -/
def HX120 : Prop :=
  T120_ridge_delta

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T121_ridgeDelta_roots : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
      (hLev : TypeLev cs χ) (hRD : RidgeDeltaWord cs),
    RidgeDeltaRoots cs χ

/-- the conjunction of its Props above (the hypothesis
`hT121`). -/
def HX121 : Prop :=
  T121_ridgeDelta_roots

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T122_kept_le_tp_rho : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    KeptLeTpRho cs χ

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T122_rho_le_kept_facet : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    RhoLeKeptFacet cs χ

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T122_rho_tq_le_kept : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    RhoTqLeKept cs χ

/-- the conjunction of its Props above (the hypothesis
`hT122`). -/
def HX122 : Prop :=
  T122_kept_le_tp_rho ∧ T122_rho_le_kept_facet ∧ T122_rho_tq_le_kept

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T123_facetCompat : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (hN3 : SteinbergWord cs χ)
      (hInv : BruhatInv cs) (hW0 : BruhatW0 cs) (hMono : ProjMono cs) (hUniq : DCosetMinUnique cs)
      (hN4 : StabOmega cs ω) (hLev : TypeLev cs χ) (hEu : TypeEuler cs χ ω) (hEI : EndpointIdentity cs χ ω)
      (hUp : IntervalUpper cs χ) (hCv : DCosetConvex cs) (hB1 : KeptLeTpRho cs χ) (hB4 : RhoLeKeptFacet cs χ)
      (hB2 : RhoTqLeKept cs χ),
    FacetCompat cs χ

/-- the conjunction of its Props above (the hypothesis
`hT123`). -/
def HX123 : Prop :=
  T123_facetCompat

/-- binders and conclusion byte for byte;
the section binders `{B W : Type} [Group W] {M : CoxeterMatrix B}` prefixed. -/
def T124_clusterIsFacet : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
      (hN3 : SteinbergWord cs χ) (hLev : TypeLev cs χ) (hFC : FacetCompat cs χ) (hRR : RidgeDeltaRoots cs χ),
    ClusterIsFacet cs χ

/-- the conjunction of its Props above (the hypothesis
`hT124`). -/
def HX124 : Prop :=
  T124_clusterIsFacet

end HelperProps

section AllProps

/-- for every finite irreducible `(W, χ)` every cluster is a facet of the subword complex. -/
def ClusterIsFacetAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, ClusterIsFacet cs χ

def WindowEulerAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → WindowEuler cs χ ω

end AllProps

section BUNDLES

def HXF78 : Prop :=
  ∀ (hU3 : F78.XiUnfoldedAll) (hMID : F78.G2MiddleAll)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hEdge : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ F71.BothEig cs w → IsCM (Kfw cs χ F w))
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95),
    MainTheorem

def HXF79 : Prop :=
  ∀ (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll) (hT77 : F79.HX77) (hT79 : F79.HX79), F79.XiUnfoldedAll

def HXF80 : Prop :=
  ∀ (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll) (hMID : F78.G2MiddleAll)
    (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart)
    (hT77 : F79.HX77) (hT79 : F79.HX79)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95)
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hF78 : HXF78) (hF79 : HXF79),
    MainTheorem

end BUNDLES

end F81
