/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base044.Main
public import Library.Base048.XApi
public import Library.Base048.RootApi
public import Library.Base048.Main
public import Library.Base072.Main
public import Library.Base072.Lev
public import Library.Base049.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT88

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

section Theorem

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma dcoset_form (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hN4 : StabOmega cs ω) (tp tq : B) (x y : W)
    (hy : InDCoset cs {tp}ᶜ {tq}ᶜ x y) :
    CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs y (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs x (ω tq)) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hy
  have hfa := (hN4 tp a).mpr ha
  have hfb := (hN4 tq b).mpr hb
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, hfb]
  calc
    _ = CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs a (ω tp))
        (CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs x (ω tq))) := by rw [hfa]
    _ = _ := Glue.geometricForm_geometricRepresentation cs a _ _

/--  Hand proof: fix `C`, `[j, k)`,
`tp`, `tq` with the Euler form `0`; put `u = keptProd cs χ C j k`, `L = rhoProd cs χ (j + 2) k`,
`M = rhoProd cs χ j k`, `I = {tp}ᶜ`, `J = {tq}ᶜ`. `M ∈ W_I L W_J`.
`L ≤ u ≤ M`. `L ∈ W_I L W_J` with `u = v = 1`): `u ∈ W_I L W_J`, so
`u = a' M b'` with `a' ∈ W_I`, `b' ∈ W_J` (double cosets are equal or disjoint: `M = a L b`, so `L = a⁻¹ M b⁻¹`). `a'⁻¹` fixes `ω_tp` and `b'` fixes `ω_tq`, so `F(u) = B(σ(a')⁻¹ ω_tp, σ(M) σ(b') ω_tq) =
F(M)` (σ an isometry). -/
theorem window_euler [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hN1 : ClusterIsFacet cs χ) (hInv : BruhatInv cs)
    (hW0 : BruhatW0 cs) (hMono : ProjMono cs) (hUniq : DCosetMinUnique cs) (hN3 : SteinbergWord cs χ)
    (hN4 : StabOmega cs ω) (hUp : IntervalUpper cs χ) (hLo : IntervalLower cs χ) (hCv : DCosetConvex cs)
    (hEnd : EndpointsDCoset cs χ ω) :
    WindowEuler cs χ ω := by
  intro C hC j k tp tq hjk hkh hk htp hE
  have hM := hEnd hN4 j k hjk tp htp tq hE
  have hL : InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k) (rhoProd cs χ (j + 2) k) := by
    exact ⟨1, (parabolic cs {tp}ᶜ).one_mem, 1, (parabolic cs {tq}ᶜ).one_mem, by simp⟩
  have hu := hCv hInv hMono hUniq {tp}ᶜ {tq}ᶜ _ _ _ _ hL hM
    (hLo hN1 hN3 hInv hW0 C hC j k hjk hkh hk) (hUp hN3 C j k hkh)
  exact (dcoset_form cs ω hN4 tp tq _ _ hu).trans (dcoset_form cs ω hN4 tp tq _ _ hM).symm

lemma colour_succ (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
  have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
  simp only [he, decide_not]

lemma colour_two (k : ℕ) : decide ((k + 2) % 2 = 1) = decide (k % 2 = 1) := by
  rw [show (k + 2) % 2 = k % 2 by omega]

lemma mem_blockLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) :
    t ∈ blockLetters χ k ↔ χ.colour t = decide (k % 2 = 1) := by
  simp [blockLetters]

lemma block_comm [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    ∀ a ∈ blockLetters χ k, ∀ b ∈ blockLetters χ k, Commute (cs.simple a) (cs.simple b) := by
  intro a ha b hb
  exact χ.comm a b (((mem_blockLetters cs χ k a).mp ha).trans ((mem_blockLetters cs χ k b).mp hb).symm)

lemma word_block [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) := by
  classical
  let S : Finset B := Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))
  have hc : (S.toList.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro a ha b hb _
    have ha' : χ.colour a = decide (k % 2 = 1) := by simpa [S] using ha
    have hb' : χ.colour b = decide (k % 2 = 1) := by simpa [S] using hb
    exact χ.comm a b (ha'.trans hb'.symm)
  have he := Finset.noncommProd_toFinset S.toList cs.simple hc S.nodup_toList
  simpa only [S, Finset.toList_toFinset, blockLetters, CoxeterSystem.wordProd, Bicolouring.prod] using he.symm

lemma words_succ (cs : CoxeterSystem M W) (f : ℕ → List B) (i n : ℕ) :
    cs.wordProd (((List.range' i (n + 1)).map f).flatten) =
      cs.wordProd (((List.range' i n).map f).flatten) * cs.wordProd (f (i + n)) := by
  rw [← List.range'_append (s := i) (m := n) (n := 1)]
  simp [List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]

lemma words_split (cs : CoxeterSystem M W) (f : ℕ → List B) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    cs.wordProd (((List.range' i (k - i)).map f).flatten) =
      cs.wordProd (((List.range' i (j - i)).map f).flatten) *
        cs.wordProd (((List.range' j (k - j)).map f).flatten) := by
  rw [show k - i = (j - i) + (k - j) by omega, ← List.range'_append]
  simp only [Nat.one_mul, show i + (j - i) = j by omega,
    List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]

lemma keptProd_succ [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) (hij : i ≤ j) :
    keptProd cs χ C i (j + 1) = keptProd cs χ C i j * cs.wordProd (keptLetters cs χ C j) := by
  unfold keptProd keptWord
  rw [show j + 1 - i = (j - i) + 1 by omega, words_succ, show i + (j - i) = j by omega]

lemma keptProd_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    keptProd cs χ C i k = keptProd cs χ C i j * keptProd cs χ C j k :=
  words_split cs (keptLetters cs χ C) i j k hij hjk

lemma keptProd_empty [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) (hji : j ≤ i) : keptProd cs χ C i j = 1 := by
  simp [keptProd, keptWord, Nat.sub_eq_zero_of_le hji, CoxeterSystem.wordProd]

lemma rhoProd_empty [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j : ℕ) (hji : j ≤ i) : rhoProd cs χ i j = 1 := by
  simp [rhoProd, blockWord, Nat.sub_eq_zero_of_le hji, CoxeterSystem.wordProd]

lemma rhoProd_succ [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j : ℕ) (hij : i ≤ j) :
    rhoProd cs χ i (j + 1) = rhoProd cs χ i j * χ.prod (decide (j % 2 = 1)) := by
  unfold rhoProd blockWord
  rw [show j + 1 - i = (j - i) + 1 by omega, words_succ,
    show i + (j - i) = j by omega, word_block]

lemma rhoProd_single [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : ℕ) :
    rhoProd cs χ i (i + 1) = χ.prod (decide (i % 2 = 1)) := by
  rw [rhoProd_succ cs χ i i le_rfl, rhoProd_empty cs χ i i le_rfl, one_mul]

lemma keptProd_single [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (k : ℕ) :
    keptProd cs χ C k (k + 1) = cs.wordProd (keptLetters cs χ C k) := by
  simp [keptProd, keptWord]

lemma blockLetters_two [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : ℕ) :
    blockLetters χ (i + 2) = blockLetters χ i := by
  simp only [blockLetters, colour_two]

lemma blockWord_two [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i n : ℕ) :
    blockWord χ (i + 2) n = blockWord χ i n := by
  unfold blockWord
  simp only [List.range'_eq_map_range, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [show i + 2 + k = (i + k) + 2 by omega, blockLetters_two]

lemma rhoProd_two [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) :
    rhoProd cs χ (i + 2) (j + 2) = rhoProd cs χ i j := by
  simp only [rhoProd, show j + 2 - (i + 2) = j - i by omega, blockWord_two]

lemma window_action [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (p q : ℕ)
    (hqp : q ≤ p) (hp : p ≤ χ.order + 1) (t : B) (ht : χ.colour t = decide (p % 2 = 1)) :
    CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (min (p + 2) (χ.order + 2))) (ω t) =
      CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω t) := by
  by_cases hph : p ≤ χ.order
  · rw [Nat.min_eq_left (by omega), rhoProd_two]
  · have he : p = χ.order + 1 := by omega
    have hne : χ.colour t ≠ decide ((p + 1) % 2 = 1) := by
      rw [ht, colour_succ]
      cases decide (p % 2 = 1) <;> decide
    have hfix := F44.Orth.prod_weight_ne cs χ hω hne
    by_cases hq : q < p
    · calc
        _ = CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (p + 1)) (ω t) := by
          rw [Nat.min_eq_right (by omega), show χ.order + 2 = p + 1 by omega]
        _ = CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (p + 2)) (ω t) := by
          rw [show p + 2 = (p + 1) + 1 by omega, rhoProd_succ cs χ (q + 2) (p + 1) (by omega),
            Glue.geometricRepresentation_mul_apply, hfix]
        _ = _ := by rw [rhoProd_two]
    · have hqe : q = p := by omega
      subst q
      rw [rhoProd_empty cs χ (p + 2) _ (by omega), rhoProd_empty cs χ p p le_rfl]

lemma form_pair_of_long_window [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (hLev : TypeLev cs χ) (hLab : TypeLabelForm cs χ ω) (hX : TypeXForm cs χ ω) (hEu : TypeEuler cs χ ω)
    (hFX : FormXvCompat cs χ) (hWE : WindowEuler cs χ ω)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (p q : ℕ) (hqp : q ≤ p) (hp : p ≤ χ.order + 1)
    (te tf : B) (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1))
    (he : posRoot cs χ p te ∈ aPos cs) (hf : posRoot cs χ q tf ∈ aPos cs)
    (hef : Compat χ (posRoot cs χ p te) (posRoot cs χ q tf))
    (hwin : q + 2 + 2 ≤ min (p + 2) (χ.order + 2)) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
      CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) := by
  have helev := (hLev hM p hp _).mpr ⟨te, hte, rfl⟩
  have hflev := (hLev hM q (by omega) _).mpr ⟨tf, htf, rfl⟩
  have hE := hFX _ _ he hf hef p q hp hqp
    helev hflev
  rw [hEu hω p q hqp te tf hte] at hE
  have hEw : CoxeterMatrix.geometricForm M (simpleRoot tf)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (min (p + 2) (χ.order + 2))) (ω te)) = 0 := by
    rw [window_action cs χ ω hω p q hqp hp te hte]
    linarith
  have hw := hWE C hC (q + 2) (min (p + 2) (χ.order + 2)) tf te hwin (by omega)
    (Nat.min_le_right _ _) (by rw [colour_two]; exact htf) hEw
  rw [hLab hM hω C p q hqp hp te tf hte htf, hX hω p q hqp te tf hte htf,
    hw, window_action cs χ ω hω p q hqp hp te hte]

/-- let `C` be a cluster, `e ∈ lev p`, `f ∈ lev q` compatible, `q + 5 ≤ p ≤ h + 1`,
`p + 3 ≤ q + h`.  `hLev`: `e = g_p α_te`, `f = g_q α_tf` (colours of `p`, `q`).  `hFX`: `B(x_e, f) = 0`, so by `hEu`
`B(α_tf, σ(ρ_q ⋯ ρ_(p-1)) ω_te) = 0`.  Put `j = q + 2`, `k = min (p + 2) (h + 2)`: `j + 2 ≤ k`, `k ≤ j + h`,
`k ≤ h + 2`, and `tf` has the colour of `j`.  `rhoProd cs χ (i + 2) (i' + 2) = rhoProd cs χ i i'` (the blocks depend
on parity only), and for `p = h + 1` the extra block `ρ_(h+2)` (the colour of `h`) fixes `ω_te`; so the Euler form
of the window `[j, k)` is `0` and `B(ω_tf, ρ_q ⋯ ρ_(p-1) ω_te) = B(ω_tf, σ(rhoProd cs χ j k) ω_te)`.  `hWE` at
`(C, j, k, tf, te)`, then `hLab` and `hX` give `B(y(C, e), y(C, f)) = B(x_e, x_f)`. -/
theorem g2Middle_of_window [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (hLev : TypeLev cs χ) (hLab : TypeLabelForm cs χ ω) (hX : TypeXForm cs χ ω) (hEu : TypeEuler cs χ ω)
    (hFX : FormXvCompat cs χ) (hWE : WindowEuler cs χ ω) :
    G2Middle cs χ := by
  intro C hC e he f hf hef p q hp hgap htop hep hfq
  obtain ⟨te, hte, rfl⟩ := (hLev hM p hp e).mp hep
  obtain ⟨tf, htf, rfl⟩ := (hLev hM q (by omega) f).mp hfq
  exact form_pair_of_long_window cs hM χ ω hω hLev hLab hX hEu hFX hWE
    C hC p q (by omega) hp te tf hte htf he hf hef (by omega)

lemma word_apply [DecidableEq B] (cs : CoxeterSystem M W) (l : List B) (hn : l.Nodup)
    (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v =
      v - ∑ t ∈ l.toFinset, (2 * CoxeterMatrix.geometricForm M (simpleRoot t) v) • simpleRoot t := by
  have hcomm : (l.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro a ha b hb _
    exact hc a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
  have h := F70.Ncp.noncommProd_apply cs l.toFinset hcomm v
  rw [Finset.noncommProd_toFinset l cs.simple hcomm hn] at h
  exact h

lemma word_weight_fix [DecidableEq B] (cs : CoxeterSystem M W)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (l : List B) (hn : l.Nodup)
    (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) (t : B) (ht : t ∉ l) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (ω t) = ω t := by
  rw [word_apply cs l hn hc]
  have hz : ∑ a ∈ l.toFinset, (2 * CoxeterMatrix.geometricForm M (simpleRoot a) (ω t)) • simpleRoot a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have hat : a ≠ t := by rintro rfl; exact ht (List.mem_toFinset.mp ha)
    rw [hω t a]
    simp [hat]
  rw [hz, sub_zero]

lemma word_form_ne [DecidableEq B] (cs : CoxeterSystem M W)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (l : List B) (hn : l.Nodup)
    (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) (te tf : B) (hne : te ≠ tf) :
    CoxeterMatrix.geometricForm M (ω tf) (CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (ω te)) =
      CoxeterMatrix.geometricForm M (ω tf) (ω te) := by
  rw [word_apply cs l hn hc, map_sub, map_sum]
  have hz : ∑ a ∈ l.toFinset, CoxeterMatrix.geometricForm M (ω tf)
      ((2 * CoxeterMatrix.geometricForm M (simpleRoot a) (ω te)) • simpleRoot a) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [map_smul, smul_eq_mul, Glue.geometricForm_comm (M := M) (ω tf) (simpleRoot a), hω tf a, hω te a]
    split_ifs <;> simp_all
  rw [hz, sub_zero]

lemma kept_mem_block [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (j : ℕ) {t : B} (ht : t ∈ keptLetters cs χ C j) : t ∈ blockLetters χ j :=
  (List.mem_filter.mp ht).1

lemma kept_comm [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (j : ℕ) :
    ∀ a ∈ keptLetters cs χ C j, ∀ b ∈ keptLetters cs χ C j, Commute (cs.simple a) (cs.simple b) := by
  intro a ha b hb
  exact block_comm cs χ j a (kept_mem_block cs χ C j ha) b (kept_mem_block cs χ C j hb)

lemma kept_nodup [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (j : ℕ) :
    (keptLetters cs χ C j).Nodup := (Finset.nodup_toList _).filter _

lemma kept_small_fix [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (C : Finset (B →₀ ℝ)) (j k : ℕ)
    (hk : k ≤ j + 1) (t : B) (ht : χ.colour t ≠ decide (j % 2 = 1)) :
    CoxeterSystem.geometricRepresentation cs (keptProd cs χ C j k) (ω t) = ω t := by
  by_cases hkj : k ≤ j
  · rw [keptProd_empty cs χ C j k hkj, Glue.geometricRepresentation_one_apply]
  · have hk' : k = j + 1 := by omega
    subst k
    rw [keptProd_single]
    apply word_weight_fix cs ω hω _ (kept_nodup cs χ C j) (kept_comm cs χ C j)
    intro hmem
    exact ht ((mem_blockLetters cs χ j t).mp (kept_mem_block cs χ C j hmem))

lemma gram_ordered [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (hLev : TypeLev cs χ) (hLab : TypeLabelForm cs χ ω) (hX : TypeXForm cs χ ω) (hEu : TypeEuler cs χ ω)
    (hFX : FormXvCompat cs χ) (hWE : WindowEuler cs χ ω)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (p q : ℕ) (hqp : q ≤ p) (hp : p ≤ χ.order + 1)
    (te tf : B) (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1))
    (he : posRoot cs χ p te ∈ aPos cs) (hf : posRoot cs χ q tf ∈ aPos cs)
    (hef : Compat χ (posRoot cs χ p te) (posRoot cs χ q tf)) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
      CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) := by
  by_cases hwin : q + 2 + 2 ≤ min (p + 2) (χ.order + 2)
  · exact form_pair_of_long_window cs hM χ ω hω hLev hLab hX hEu hFX hWE
      C hC p q hqp hp te tf hte htf he hf hef hwin
  rw [hLab hM hω C p q hqp hp te tf hte htf, hX hω p q hqp te tf hte htf]
  congr 1
  by_cases heq : p = q
  · subst p
    rw [keptProd_empty cs χ C (q + 2) _ (Nat.min_le_left _ _), rhoProd_empty cs χ q q le_rfl]
  by_cases hone : p = q + 1
  · have hne : χ.colour te ≠ decide ((q + 2) % 2 = 1) := by
      rw [hte, hone, colour_succ, colour_two]
      cases decide (q % 2 = 1) <;> decide
    rw [kept_small_fix cs χ ω hω C (q + 2) _ (by omega) te hne, hone, rhoProd_single,
      F44.Orth.prod_weight_ne cs χ hω (by simpa only [colour_two] using hne)]
  have hpq : p = q + 2 := by omega
  have hcut : min (p + 2) (χ.order + 2) = (q + 2) + 1 := by omega
  have hcol : χ.colour te = decide ((q + 2) % 2 = 1) := by rw [hte, hpq]
  have hE := hFX _ _ he hf hef p q hp hqp
    ((hLev hM p hp _).mpr ⟨te, hte, rfl⟩) ((hLev hM q (by omega) _).mpr ⟨tf, htf, rfl⟩)
  rw [hEu hω p q hqp te tf hte, ← window_action cs χ ω hω p q hqp hp te hte,
    hcut, rhoProd_single, F44.Orth.prod_weight_eq cs χ hω hcol] at hE
  have hne : te ≠ tf := by
    intro heq
    subst tf
    rw [map_sub, map_smul, smul_eq_mul, hω te te, Glue.geometricForm_simpleRoot_self] at hE
    norm_num at hE
  rw [← window_action cs χ ω hω p q hqp hp te hte, hcut, keptProd_single, rhoProd_single]
  rw [word_form_ne cs ω hω _ (kept_nodup cs χ C (q + 2)) (kept_comm cs χ C (q + 2)) te tf hne,
    F44.Orth.prod_weight_eq cs χ hω hcol, map_sub, map_smul, smul_eq_mul,
    Glue.geometricForm_comm (M := M) (ω tf) (simpleRoot te), hω tf te]
  simp [hne]

/--  Hand proof:  Gap 0: both windows empty.  Gap 1: `τ_(q+2)` and `ρ_q` have the colour of `q` and fix `ω_te`.
Gap `≥ 2` with `p ≤ h`, or `p = h + 1` with `q + 2 ≤ h`: as in `g2Middle_of_window` (window `[q + 2, min (p + 2)
(h + 2))`, of length `2..h`).  `p = h + 1`, `q = h - 1`: the window `[h + 1, h + 2)` has length one; `tf ≠ te`
(for `tf = te` the Euler form is `(1/2) B(α_t, ρ_(h-1) ω_t) = -1/2`, against `hFX`), so `τ_(h+1)` and `ρ_(h+1)` both
send `ω_te` to `ω_te` or `ω_te - 2 α_te`, and `B(ω_tf, α_te) = 0`: both sides are `(1/4) B(ω_tf, ω_te)`. -/
theorem gramLabel_of_window [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (hLev : TypeLev cs χ) (hLab : TypeLabelForm cs χ ω) (hX : TypeXForm cs χ ω) (hEu : TypeEuler cs χ ω)
    (hFX : FormXvCompat cs χ) (hWE : WindowEuler cs χ ω) :
    GramLabel cs χ := by
  intro C hC e he f hf hef p q hp hq hep hfq
  obtain ⟨te, hte, rfl⟩ := (hLev hM p hp e).mp hep
  obtain ⟨tf, htf, rfl⟩ := (hLev hM q hq f).mp hfq
  by_cases hqp : q ≤ p
  · exact gram_ordered cs hM χ ω hω hLev hLab hX hEu hFX hWE
      C hC p q hqp hp te tf hte htf he hf hef
  · rw [Glue.geometricForm_comm (M := M) (labelY cs χ C p _),
      Glue.geometricForm_comm (M := M) (xv χ (posRoot cs χ p te))]
    exact gram_ordered cs hM χ ω hω hLev hLab hX hEu hFX hWE
      C hC q p (by omega) hq tf te htf hte hf he (((F49.compat_c1 cs χ).1 _ he _ hf).mp hef)

end Theorem

end HXT88
