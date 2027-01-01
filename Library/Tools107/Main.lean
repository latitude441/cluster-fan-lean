/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT107

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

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

section W0

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ℓ(w₀ v) + ℓ(v) = ℓ(w₀)` for finite `W`.  Hand proof: -/
theorem length_longest_mul [Finite W] (cs : CoxeterSystem M W) (v : W) :
    cs.length (F16.longest cs Set.univ * v) + cs.length v = cs.length (F16.longest cs Set.univ) := by
  simpa [F16.Glue.longest_eq_F9] using (F9.Glue.longest_univ_spec cs).1 v

/-- `x <_1 y` gives `w₀ y <_1 w₀ x`.  Hand proof: `x = y t` gives `w₀ y = w₀ x t⁻¹ = (w₀ x) t`
(`CoxeterSystem.IsReflection.inv`), and `ℓ(w₀ y) = ℓ(w₀) - ℓ(y) < ℓ(w₀) - ℓ(x) = ℓ(w₀ x)`
(`length_longest_mul` at `x` and `y`; `omega`). -/
theorem bruhatStep_longest [Finite W] (cs : CoxeterSystem M W) {x y : W} (h : bruhatStep cs x y) :
    bruhatStep cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x) := by
  obtain ⟨t, ht, hxy, hlen⟩ := h
  refine ⟨t, ht, ?_, ?_⟩
  · have htinv : t⁻¹ = t := CoxeterSystem.IsReflection.inv ht
    have hy : y = x * t⁻¹ := by
      rw [hxy, mul_assoc, mul_inv_cancel, mul_one]
    rw [hy, mul_assoc, htinv]
  · have hx := length_longest_mul cs x
    have hy := length_longest_mul cs y
    omega

/--  Hand proof: induction on the chain (`Relation.ReflTransGen.rec`); a step `z <_1 y`
on top of `x ≤_T z` gives `w₀ y <_1 w₀ z` (`bruhatStep_longest`) below `w₀ z ≤_T w₀ x`
(`Relation.ReflTransGen.head`). -/
theorem bruhatT_longest [Finite W] (cs : CoxeterSystem M W) {x y : W} (h : bruhatT cs x y) :
    bruhatT cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x) := by
  unfold bruhatT at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (bruhatStep_longest cs hstep) ih

/--  Hand proof: (1) `bruhatLE cs x y ↔
bruhatT cs x y`: `→` is `hL1` at the witnesses of `x ≤ y`; `←` is `hL2` at a reduced word of `y`
(`CoxeterSystem.exists_isReduced`).  (2) `→`: `x ≤ y`, so `x ≤_T y`, so `w₀ y ≤_T w₀ x` (`bruhatT_longest`), so
`w₀ y ≤ w₀ x`.  (3) `←`: `w₀ y ≤ w₀ x` gives, by (2), `w₀ (w₀ x) ≤ w₀ (w₀ y)`, i.e. `w₀ w₀ = 1`; `mul_assoc`, `one_mul`). -/
theorem bruhatW0 [Finite W] (cs : CoxeterSystem M W) (hL1 : SubwordToChain cs) (hL2 : ChainToSubword cs) :
    BruhatW0 cs := by
  have hleT (a b : W) : bruhatLE cs a b ↔ bruhatT cs a b := by
    constructor
    · intro h
      obtain ⟨ws, ws', hred, hb, hsub, ha⟩ := h
      have hT := hL1 ws ws' hred hsub
      simpa [ha, hb] using hT
    · intro h
      obtain ⟨ws, hred, hb⟩ := cs.exists_isReduced b
      have hT : bruhatT cs a (cs.wordProd ws) := by simpa [hb] using h
      obtain ⟨ws', hsub, ha⟩ := hL2 a (cs.wordProd ws) hT ws hred rfl
      exact ⟨ws, ws', hred, hb.symm, hsub, ha⟩
  have hw0 : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 := by
    simpa [F16.Glue.longest_eq_F9] using F9.Glue.longest_mul_self cs
  have hfwd (a b : W) (h : bruhatLE cs a b) :
      bruhatLE cs (F16.longest cs Set.univ * b) (F16.longest cs Set.univ * a) := by
    have hT : bruhatT cs a b := (hleT a b).1 h
    have hrev : bruhatT cs (F16.longest cs Set.univ * b) (F16.longest cs Set.univ * a) :=
      bruhatT_longest cs hT
    exact (hleT _ _).2 hrev
  intro x y
  constructor
  · exact hfwd x y
  · intro h
    have hswap :=
      hfwd (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x) h
    have hx : F16.longest cs Set.univ * (F16.longest cs Set.univ * x) = x := by
      rw [← mul_assoc, hw0, one_mul]
    have hy : F16.longest cs Set.univ * (F16.longest cs Set.univ * y) = y := by
      rw [← mul_assoc, hw0, one_mul]
    simpa [hx, hy] using hswap

end W0

end HXT107
