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

namespace HXT105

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

/-! ## LIB-1: the lifting lemma and subword => order (Bjorner-Brenti Lemma 2.2.1, Thm 2.2.2) -/
section Lib1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a right descent `i` of `w` gives `w s_i <_1 w`.  Hand proof: `t = s_i`
(`CoxeterSystem.isReflection_simple`), `w s_i = w s_i`. -/
theorem bruhatStep_mul_simple (cs : CoxeterSystem M W) {w : W} (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) : bruhatStep cs (w * cs.simple i) w := by
  exact ⟨cs.simple i, cs.isReflection_simple i, rfl, h⟩

/-- if `x <_1 y` then `x s ≤_T y` or `x s ≤_T y s`.
Hand proof: `x = y t`, `t` a reflection, `ℓ(x) < ℓ(y)`.  (a) `x s = y`: the left side, `Relation.ReflTransGen.refl`.
(b) `ℓ(x s) < ℓ(x)`: `x s <_1 x <_1 y` (`bruhatStep_mul_simple`), the left side.  (c) Otherwise
`ℓ(x s) = ℓ(x) + 1` (`CoxeterSystem.length_mul_simple`, `length_mul_simple_ne`) and `x s ≠ y`.  Put
`t' = s t s` (a reflection: `CoxeterSystem.IsReflection.conj`, `s⁻¹ = s`); then `x s = y t s = (y s) t'`.  The
lengths of `x s` and `y s` differ (`CoxeterSystem.IsReflection.length_mul_left_ne`).  If `ℓ(x s) < ℓ(y s)`:
`x s <_1 y s`, the right side.  If `ℓ(x s) > ℓ(y s)`: as `ℓ(x s) = ℓ(x) + 1 ≤ ℓ(y)` and `ℓ(y s) = ℓ(y) ± 1`, we get
`ℓ(y s) = ℓ(y) - 1`, `ℓ(x s) = ℓ(y)`; take a reduced word `ζ` of `y s` (`CoxeterSystem.exists_isReduced`), so
`ζ ++ [s]` is a reduced word of `y`;
`j = |ζ|` gives `x = π ζ = y s`, so `x s = y`: excluded.  `j < |ζ|` gives `x = π(ζ.eraseIdx j) s`
(`List.eraseIdx_append_of_lt_length`), so `x s = π(ζ.eraseIdx j)` has length `≤ |ζ| - 1 = ℓ(y) - 2`
(`CoxeterSystem.length_wordProd_le`): against `ℓ(x s) = ℓ(y)`. -/
theorem lift_step (cs : CoxeterSystem M W) {x y : W} (h : bruhatStep cs x y) (s : B) :
    bruhatT cs (x * cs.simple s) y ∨ bruhatT cs (x * cs.simple s) (y * cs.simple s) := by
  classical
  by_cases heq : x * cs.simple s = y
  · exact Or.inl (heq ▸ Relation.ReflTransGen.refl)
  by_cases hdown : cs.length (x * cs.simple s) < cs.length x
  · exact Or.inl ((Relation.ReflTransGen.single (bruhatStep_mul_simple cs s hdown)).tail h)
  obtain ⟨t, ht, hxy, hlen⟩ := h
  let t' := cs.simple s * t * cs.simple s
  have ht' : cs.IsReflection t' := by
    simpa only [cs.inv_simple] using ht.conj (cs.simple s)
  have he : x * cs.simple s = (y * cs.simple s) * t' := by
    rw [hxy]
    simp only [t', mul_assoc, cs.simple_mul_simple_cancel_left]
  by_cases hlt : cs.length (x * cs.simple s) < cs.length (y * cs.simple s)
  · exact Or.inr (Relation.ReflTransGen.single ⟨t', ht', he, hlt⟩)
  exfalso
  have hne : cs.length (x * cs.simple s) ≠ cs.length (y * cs.simple s) := by
    rw [he]
    exact ht'.length_mul_left_ne _
  have hxlen := cs.length_mul_simple x s
  have hylen := cs.length_mul_simple y s
  have hxeq : cs.length (x * cs.simple s) = cs.length y := by omega
  have hydec : cs.length (y * cs.simple s) + 1 = cs.length y := by omega
  obtain ⟨z, hz, hyz⟩ := cs.exists_isReduced (y * cs.simple s)
  have hw : cs.wordProd (z ++ [s]) = y := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hyz, cs.simple_mul_simple_cancel_right]
  have hinv : cs.IsRightInversion (cs.wordProd (z ++ [s])) t := by
    refine ⟨ht, ?_⟩
    rw [hw, ← hxy]
    exact hlen
  obtain ⟨j, hj, hdelete⟩ := F2.CoxParabolic.strongExchange_right cs hinv
  rw [hw, ← hxy] at hdelete
  have hjle : j ≤ z.length := by
    simp only [List.length_append, List.length_singleton] at hj
    omega
  by_cases hjend : j = z.length
  · apply heq
    rw [hdelete, hjend, List.eraseIdx_append_of_length_le le_rfl]
    simp only [Nat.sub_self, List.eraseIdx_zero, List.tail_cons, List.append_nil, ← hyz,
      cs.simple_mul_simple_cancel_right]
  · have hjlt : j < z.length := by omega
    have hprod : x * cs.simple s = cs.wordProd (z.eraseIdx j) := by
      rw [hdelete, List.eraseIdx_append_of_lt_length hjlt, cs.wordProd_append,
        cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]
    have hb := cs.length_wordProd_le (z.eraseIdx j)
    rw [← hprod, List.length_eraseIdx_of_lt hjlt] at hb
    have hzlen := hz.eq
    rw [← hyz] at hzlen
    omega

/-- if `x ≤_T y` then `x s ≤_T y` or `x s ≤_T y s`.  Hand proof: induction
on the chain (`Relation.ReflTransGen.rec`, steps added at the top).  `x = y`: the right side (`refl`).  `x ≤_T z`,
`z <_1 y`, and by induction `x s ≤_T z` or `x s ≤_T z s`; `lift_step` at `z <_1 y` gives `z s ≤_T y` or
`z s ≤_T y s`.  If `x s ≤_T z`: `x s ≤_T z <_1 y`, the left side.  If `x s ≤_T z s`: compose with the
alternative for `z s` (`Relation.ReflTransGen.trans`). -/
theorem lift_chain (cs : CoxeterSystem M W) {x y : W} (h : bruhatT cs x y) (s : B) :
    bruhatT cs (x * cs.simple s) y ∨ bruhatT cs (x * cs.simple s) (y * cs.simple s) := by
  induction h with
  | refl => exact Or.inr Relation.ReflTransGen.refl
  | @tail y z hxy hyz ih =>
    rcases ih with ih | ih
    · exact Or.inl (ih.tail hyz)
    · rcases lift_step cs hyz s with hy | hy
      · exact Or.inl (ih.trans hy)
      · exact Or.inr (ih.trans hy)

/-- for a reduced word `ws` and any sublist `ws'`,
`π(ws') ≤_T π(ws)`.  Hand proof: induction on `ws` from the right (`List.reverseRecOn`, or strong induction on
the length with `List.eq_nil_or_concat'`).  `[]`: `ws' = []`, `refl`.  `ws = ws₀ ++ [s]`: `ws₀` is reduced
(`CoxeterSystem.IsReduced.take`), `π ws = π ws₀ * s_s` (`CoxeterSystem.wordProd_append`) and
`π ws₀ <_1 π ws` (`bruhatStep_mul_simple` at `π ws`, since `π ws * s_s = π ws₀` and `ℓ(π ws₀) < ℓ(π ws)`).  By
`List.sublist_append_iff`, `ws' = r₁ ++ r₂` with `r₁ <+ ws₀`, `r₂ <+ [s]`.  `r₂ = []`: by induction
`π ws' ≤_T π ws₀ <_1 π ws`.  `r₂ = [s]`: by induction `π r₁ ≤_T π ws₀`; `lift_chain` at `s` gives
`π r₁ s ≤_T π ws₀` (then `<_1 π ws`) or `π r₁ s ≤_T π ws₀ s = π ws`; and `π ws' = π r₁ s`. -/
theorem subwordToChain (cs : CoxeterSystem M W) : SubwordToChain cs := by
  intro ws
  induction ws using List.reverseRecOn with
  | nil =>
    intro ws' hred hsub
    have he : ws' = [] := List.sublist_nil.mp hsub
    subst ws'
    exact Relation.ReflTransGen.refl
  | append_singleton ws s ih =>
    intro ws' hred hsub
    have hred0 : cs.IsReduced ws := by
      simpa only [List.take_left] using hred.take ws.length
    have hlen0 := hred0.eq
    have hlen := hred.eq
    simp only [List.length_append, List.length_singleton] at hlen
    have hstep : bruhatStep cs (cs.wordProd ws) (cs.wordProd (ws ++ [s])) := by
      have he : cs.wordProd (ws ++ [s]) * cs.simple s = cs.wordProd ws := by
        rw [cs.wordProd_append, cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]
      have hlt : cs.length (cs.wordProd (ws ++ [s]) * cs.simple s) <
          cs.length (cs.wordProd (ws ++ [s])) := by rw [he]; omega
      simpa only [he] using bruhatStep_mul_simple cs s hlt
    obtain ⟨r1, r2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
    rcases List.sublist_singleton.mp h2 with rfl | rfl
    · rw [List.append_nil]
      exact (ih r1 hred0 h1).tail hstep
    · rw [cs.wordProd_append, cs.wordProd_singleton]
      rcases lift_chain cs (ih r1 hred0 h1) s with h | h
      · exact h.tail hstep
      · simpa only [cs.wordProd_append, cs.wordProd_singleton] using h

end Lib1

end HXT105
