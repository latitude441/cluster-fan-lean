/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base049.Main
public import Library.Base072.Lev

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT61

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `dk = (k_b + 1) - k_a` taken
in `(-(h+2), h+2]`, so `|dk| = min d (2(h+2) - d)` with `d ∈ 0 ..< 2(h+2)` the residue. -/
noncomputable def absDk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v w : CPFVtx B) : ℕ :=
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)

/-- the vertex `v = (a, y)` of `X+` and the
vertex `w = (b, y')` of `X-` are adjacent iff the pair of rays `(y, y')` is `W`-conjugate to
`(ω_i, u ω_j)`, `u = t_e t_{-e} t_e ⋯` with `max(|dk| - 2, 0)` factors (`ℕ` subtraction), `e` the colour of `i`
(`t_e = χ.prod e`).  Rays, not vectors: positive multiples `t`, `s` are allowed (the labels `y ∈ W x_a` are
`W`-translates of positive multiples of fundamental weights). -/
def mixedAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) : Prop :=
  ∃ (g : W) (i j : B) (t s : ℝ), 0 < t ∧ 0 < s ∧
    CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i ∧
    CoxeterSystem.geometricRepresentation cs g w.pt =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2)) (ω j)

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

/-- every `(a, x_a)`, `a ∈ C`, is
`mixedAdj` to every `(b, σ(r) x_b)`, `b ∈ C'`. -/
def SheetAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (C C' : Finset (B →₀ ℝ)) (r : W) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C', mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩

end Xi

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

open Classical in
/-- k_f + 2 ≤ k_a ≤ k_e + 1}` of a pair
of levels `q = k_f ≤ p = k_e` (levels `≤ h + 1` only). -/
noncomputable def stretch [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (p q : ℕ) : Finset (B →₀ ℝ) :=
  C.filter (fun a => ∃ m : ℕ, q + 2 ≤ m ∧ m ≤ p + 1 ∧ m ≤ χ.order + 1 ∧ a ∈ lev χ m)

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

/-- `E(u, v) = B(u, x_v)`: for every cluster `C`, all compatible `e, f` with levels
`q = k_f ≤ p = k_e`, and every `g ∈ span S+` with `E(e - g, s) = 0` for all `s ∈ S+` (there is exactly one such
`g`), `E(f, g) = 0`.
no theorem of this task uses it. -/
def GramStretch [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p → e ∈ lev χ p → f ∈ lev χ q →
      ∀ g ∈ Submodule.span ℝ (↑(stretch χ C p q) : Set (B →₀ ℝ)),
        (∀ s ∈ stretch χ C p q, CoxeterMatrix.geometricForm M (e - g) (xv χ s) = 0) →
          CoxeterMatrix.geometricForm M f (xv χ g) = 0

end Gram

/-! ## The named inputs (hypotheses, never axioms) -/
section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- hand proof count 0, not formalized; over every cluster `C`, the label `y(C, b)` of every `b ∈ Φ_{≥-1}` of level `p` is adjacent to every
`(a, x_a)`, `a ∈ C`. -/
def LabelsAdjacent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ aPos cs, ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
    ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, labelY cs χ C p b⟩

/-- over a cluster, at most one point of an
orbit is adjacent to all of `(C, 1)+`. -/
def LabelUnique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ (b y : B →₀ ℝ) (g : W),
    (∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, y⟩) →
    (∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs g y⟩) →
      CoxeterSystem.geometricRepresentation cs g y = y

/-- hand proof
count 0, not formalized: over a cluster `C`, the label of each `b ∈ C` is `x_b`. -/
def LabelsOfCluster [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ C, ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
    labelY cs χ C p b = xv χ b

/-- the reflection `t_l` fixes `x_{a_j}` for all `j ≠ l`, and it is not
`1`, so it moves `x_{a_l}` (the `x_a` span); hand proof count 0, not formalized: for `b` in a cluster `C` some
`t ∈ W` fixes every `x_b'`, `b' ∈ C - b`, and moves `x_b`. -/
def RidgeReflection [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ C, ∃ t : W,
    (∀ b' ∈ C, b' ≠ b → CoxeterSystem.geometricRepresentation cs t (xv χ b') = xv χ b') ∧
      CoxeterSystem.geometricRepresentation cs t (xv χ b) ≠ xv χ b

open Classical in
/-- exactly one root leaves and exactly one enters. -/
def IsFlip [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (D D' : Finset (B →₀ ℝ)) : Prop :=
  IsCluster χ D ∧ IsCluster χ D' ∧ (D \ D').card = 1 ∧ (D' \ D).card = 1

/-- not in proj): the exchange graph of the clusters is
connected. -/
def FlipConnected [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C C' : Finset (B →₀ ℝ), IsCluster χ C → IsCluster χ C' → Relation.ReflTransGen (IsFlip χ) C C'

/--  The labels `x_a = (1 - c)⁻¹ a`,
`a ∈ C`, of every cluster `C` span `V`.  (A cluster is a reduced reflection factorisation of `c = c_b c_w` in level
order: the `x_a` of such a list are independent). -/
def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Sheets

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma extend_cluster [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (B →₀ ℝ)) (hs : s ∈ gammaC χ) : ∃ D, IsCluster χ D ∧ s ⊆ D := by
  classical
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image
    ((gammaC χ).filter (s ⊆ ·)) Finset.card ⟨s, Finset.mem_filter.mpr ⟨hs, Finset.Subset.refl _⟩⟩
  obtain ⟨hD, hsub⟩ := Finset.mem_filter.mp hD
  refine ⟨D, ⟨hD, ?_⟩, hsub⟩
  intro E hE hDE
  exact Finset.eq_of_subset_of_card_le hDE (hmax E (Finset.mem_filter.mpr ⟨hE, hsub.trans hDE⟩))

lemma pair_cluster [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e f : B →₀ ℝ) (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) :
    ∃ D, IsCluster χ D ∧ e ∈ D ∧ f ∈ D := by
  classical
  have hfe := (F49.compat_c1 cs χ).1 e he f hf |>.mp hef
  have hs : ({e, f} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
    apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
    constructor
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hef
      · exact hfe
      · exact (hab rfl).elim
  obtain ⟨D, hD, hsub⟩ := extend_cluster cs χ _ hs
  exact ⟨D, hD, hsub (by simp), hsub (by simp)⟩

/-- `r(C, C')` is orthogonal, `C'` any cluster containing `e` and `f`).  `{e, f}`
is a face (`Compat` is symmetric on `Φ_{≥-1}`:
`σ(r) x_e` and `y(C, e)` are both adjacent to all of `(C, 1)+`, so they are equal (`LabelUnique`, `g = v r⁻¹`);
the same for `f`; `σ(r)` preserves `B`. -/
theorem gram_of_oneSheet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hLA : LabelsAdjacent cs χ ω k) (hLU : LabelUnique cs χ ω k)
    (hU1 : ∀ C C' : Finset (B →₀ ℝ), IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) :
    GramLabel cs χ := by
  intro C hC e he f hf hef p q hp hq hep hfq
  obtain ⟨D, hD, heD, hfD⟩ := pair_cluster cs χ e f he hf hef
  obtain ⟨r, hr⟩ := hU1 C D hC hD
  have heq (b : B →₀ ℝ) (hb : b ∈ aPos cs) (hbD : b ∈ D)
      (m : ℕ) (hm : m ≤ χ.order + 1) (hbm : b ∈ lev χ m) :
      labelY cs χ C m b = CoxeterSystem.geometricRepresentation cs r (xv χ b) := by
    have hx : CoxeterSystem.geometricRepresentation cs (chainV χ C (m + 1) * r⁻¹)
        (CoxeterSystem.geometricRepresentation cs r (xv χ b)) = labelY cs χ C m b := by
      rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply]
      rfl
    have hh := hLU C hC b (CoxeterSystem.geometricRepresentation cs r (xv χ b))
      (chainV χ C (m + 1) * r⁻¹) (fun a ha => hr a ha b hbD)
      (by intro a ha; rw [hx]; exact hLA C hC b hb m hm hbm a ha)
    rwa [hx] at hh
  rw [heq e he heD p hp hep, heq f hf hfD q hq hfq]
  exact Glue.geometricForm_geometricRepresentation cs r _ _

lemma zero_of_pairings [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (D : Finset (B →₀ ℝ)) (hD : IsCluster χ D)
    (z : B →₀ ℝ) (hz : ∀ b ∈ D, CoxeterMatrix.geometricForm M z (xv χ b) = 0) : z = 0 := by
  have hl : CoxeterMatrix.geometricForm M z = 0 := by
    apply LinearMap.ext_on (hCS D hD)
    rintro x ⟨b, hb, rfl⟩
    exact hz b hb
  by_contra hn
  have hp := Glue.geometricForm_pos cs z hn
  have he := DFunLike.congr_fun hl z
  change CoxeterMatrix.geometricForm M z z = 0 at he
  linarith

lemma two_ridge_choices [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (D : Finset (B →₀ ℝ)) (hD : IsCluster χ D)
    (b : B →₀ ℝ) (hb : b ∈ D) (t : W)
    (ht : ∀ a ∈ D, a ≠ b → CoxeterSystem.geometricRepresentation cs t (xv χ a) = xv χ a)
    (htb : CoxeterSystem.geometricRepresentation cs t (xv χ b) ≠ xv χ b)
    (z : B →₀ ℝ)
    (hz : ∀ a ∈ D, a ≠ b → CoxeterMatrix.geometricForm M z (xv χ a) =
      CoxeterMatrix.geometricForm M (xv χ b) (xv χ a))
    (hzn : CoxeterMatrix.geometricForm M z z = CoxeterMatrix.geometricForm M (xv χ b) (xv χ b)) :
    z = xv χ b ∨ z = CoxeterSystem.geometricRepresentation cs t (xv χ b) := by
  let x := xv χ b
  let w := CoxeterSystem.geometricRepresentation cs t x - x
  let d := z - x
  let Q := CoxeterMatrix.geometricForm M
  have hw (a : B →₀ ℝ) (ha : a ∈ D) (hab : a ≠ b) : Q w (xv χ a) = 0 := by
    have hh := Glue.geometricForm_geometricRepresentation cs t x (xv χ a)
    rw [ht a ha hab] at hh
    dsimp [Q, w]
    rw [map_sub, LinearMap.sub_apply, hh, sub_self]
  have hd (a : B →₀ ℝ) (ha : a ∈ D) (hab : a ≠ b) : Q d (xv χ a) = 0 := by
    dsimp [Q, d, x]
    rw [map_sub, LinearMap.sub_apply, hz a ha hab, sub_self]
  have hwne : w ≠ 0 := sub_ne_zero.mpr htb
  have hww : 0 < Q w w := Glue.geometricForm_pos cs w hwne
  have htw : CoxeterSystem.geometricRepresentation cs t x = x + w := by
    dsimp [w]
    abel
  have hsym : Q w x = Q x w := Glue.geometricForm_comm _ _
  have hnw : 2 * Q x w + Q w w = 0 := by
    have hh := Glue.geometricForm_geometricRepresentation cs t x x
    rw [htw] at hh
    change Q (x + w) (x + w) = Q x x at hh
    simp only [map_add, LinearMap.add_apply] at hh
    linarith
  have hwx : Q w x ≠ 0 := by intro hh; linarith
  have hline : (Q w x) • d - (Q d x) • w = 0 := by
    apply zero_of_pairings cs χ hCS D hD
    intro a ha
    change Q ((Q w x) • d - (Q d x) • w) (xv χ a) = 0
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst a
      change Q w x * Q d x - Q d x * Q w x = 0
      ring
    · rw [hd a ha hab, hw a ha hab]
      ring
  let κ := Q d x / Q w x
  have hdκ : d = κ • w := by
    have hh := congrArg (fun y : B →₀ ℝ => (Q w x)⁻¹ • y) (sub_eq_zero.mp hline)
    simpa only [smul_smul, inv_mul_cancel₀ hwx, one_smul, κ, div_eq_mul_inv, mul_comm] using hh
  have hzκ : z = x + κ • w := by rw [← hdκ]; dsimp [d]; abel
  have hnz : 2 * κ * Q x w + κ * κ * Q w w = 0 := by
    change Q z z = Q x x at hzn
    rw [hzκ] at hzn
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hzn
    rw [hsym] at hzn
    nlinarith
  have hpoly : κ * (κ - 1) * Q w w = 0 := by
    have hh := congrArg (fun r : ℝ => κ * r) hnw
    nlinarith
  have hk := (mul_eq_zero.mp hpoly).resolve_right (ne_of_gt hww)
  rcases mul_eq_zero.mp hk with hk | hk
  · left
    simpa only [hk, zero_smul, add_zero] using hzκ
  · right
    have hk1 : κ = 1 := by linarith
    rw [hk1, one_smul, ← htw] at hzκ
    exact hzκ

/--  The core of `oneSheet_of_gram`: free of `k` and of the rule.  Induction along a flip
path from `C` (`FlipConnected`); base `r = 1` (`LabelsOfCluster`); at a flip `D -> D'`, `D' - D = {b2}`: `w = σ(t) x_b2 - x_b2 ≠ 0` (`RidgeReflection`) is orthogonal to them; a vector orthogonal to all `x_b`,
`b ∈ D'`, is `0` (`ClusterSpans`, `B` positive definite), so `z - x_b2 = κ w`, and the lengths give
`κ (κ - 1) B(w, w) = 0`: `z = x_b2` (take `r`) or `z = σ(t) x_b2` (take `r t`). -/
theorem labelSheet_of_gram [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hLC : LabelsOfCluster cs χ) (hRR : RidgeReflection cs χ) (hFC : FlipConnected χ)
    (hCS : ClusterSpans χ) (hG : GramLabel cs χ) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (hC' : IsCluster χ C') :
    ∃ r : W, ∀ b ∈ C', ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
      CoxeterSystem.geometricRepresentation cs r (xv χ b) = labelY cs χ C p b := by
  classical
  have hpath := hFC C C' hC hC'
  induction hpath with
  | refl =>
    refine ⟨1, ?_⟩
    intro b hb p hp hbp
    rw [Glue.geometricRepresentation_one_apply, hLC C hC b hb p hp hbp]
  | @tail D E hpath hflip ih =>
    obtain ⟨hD, hE, _, hcard⟩ := hflip
    obtain ⟨r, hr⟩ := ih hD
    obtain ⟨b, hnew⟩ := Finset.card_eq_one.mp hcard
    have hbE : b ∈ E := (Finset.mem_sdiff.mp (show b ∈ E \ D by rw [hnew]; simp)).1
    have hcommon (a : B →₀ ℝ) (ha : a ∈ E) (hab : a ≠ b) : a ∈ D := by
      by_contra hn
      have hh : a ∈ E \ D := Finset.mem_sdiff.mpr ⟨ha, hn⟩
      rw [hnew, Finset.mem_singleton] at hh
      exact hab hh
    have hlevels := (F72.Rot.levelsL1_of cs hM χ).2.1
    have hbPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp hE.1).1 hbE
    obtain ⟨p, ⟨hp, hbp⟩, _⟩ := hlevels b hbPos
    obtain ⟨t, ht, htb⟩ := hRR E hE b hbE
    let z := CoxeterSystem.geometricRepresentation cs r⁻¹ (labelY cs χ C p b)
    have hzrep : CoxeterSystem.geometricRepresentation cs r z = labelY cs χ C p b :=
      Glue.geometricRepresentation_apply_inv_apply cs r _
    have hz (a : B →₀ ℝ) (ha : a ∈ E) (hab : a ≠ b) :
        CoxeterMatrix.geometricForm M z (xv χ a) =
          CoxeterMatrix.geometricForm M (xv χ b) (xv χ a) := by
      have haPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp hE.1).1 ha
      obtain ⟨q, ⟨hq, haq⟩, _⟩ := hlevels a haPos
      have hcompat := ((F16.CpfApi.mem_gammaC_iff χ _).mp hE.1).2 b hbE a ha hab.symm
      calc
        _ = CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs r z)
            (CoxeterSystem.geometricRepresentation cs r (xv χ a)) :=
          (Glue.geometricForm_geometricRepresentation cs r z (xv χ a)).symm
        _ = CoxeterMatrix.geometricForm M (labelY cs χ C p b) (labelY cs χ C q a) := by
          rw [hzrep, hr a (hcommon a ha hab) q hq haq]
        _ = _ := hG C hC b hbPos a haPos hcompat p q hp hq hbp haq
    have hzn : CoxeterMatrix.geometricForm M z z =
        CoxeterMatrix.geometricForm M (xv χ b) (xv χ b) := by
      dsimp [z, labelY]
      rw [Glue.geometricForm_geometricRepresentation, Glue.geometricForm_geometricRepresentation]
    rcases two_ridge_choices cs χ hCS E hE b hbE t ht htb z hz hzn with hz | hz
    · refine ⟨r, ?_⟩
      intro a ha q hq haq
      by_cases hab : a = b
      · subst a
        have hqp := F72.Lev.lev_unique cs hM χ haq hbp hq hp
        subst q
        rwa [hz] at hzrep
      · exact hr a (hcommon a ha hab) q hq haq
    · refine ⟨r * t, ?_⟩
      intro a ha q hq haq
      rw [Glue.geometricRepresentation_mul_apply]
      by_cases hab : a = b
      · subst a
        have hqp := F72.Lev.lev_unique cs hM χ haq hbp hq hp
        subst q
        rwa [hz] at hzrep
      · rw [ht a ha hab]
        exact hr a (hcommon a ha hab) q hq haq

/-- `labelSheet_of_gram`, then every `σ(r) x_b = y(C, b)` is adjacent to all of
`(C, 1)+` (`LabelsAdjacent`; every `b ∈ C'` has a level). -/
theorem oneSheet_of_gram [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hLA : LabelsAdjacent cs χ ω k) (hLC : LabelsOfCluster cs χ) (hRR : RidgeReflection cs χ)
    (hFC : FlipConnected χ) (hCS : ClusterSpans χ) (hG : GramLabel cs χ) (C C' : Finset (B →₀ ℝ))
    (hC : IsCluster χ C) (hC' : IsCluster χ C') :
    ∃ r : W, SheetAdj cs χ ω k C C' r := by
  obtain ⟨r, hr⟩ := labelSheet_of_gram cs hM χ hLC hRR hFC hCS hG C C' hC hC'
  refine ⟨r, ?_⟩
  intro a ha b hb
  have hbPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp hC'.1).1 hb
  obtain ⟨p, ⟨hp, hbp⟩, _⟩ := (F72.Rot.levelsL1_of cs hM χ).2.1 b hbPos
  rw [hr b hb p hp hbp]
  exact hLA C hC b hbPos p hp hbp a ha

/-- needs the exchange graph connected. -/
theorem oneSheet_iff_gram [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hLA : LabelsAdjacent cs χ ω k) (hLU : LabelUnique cs χ ω k) (hLC : LabelsOfCluster cs χ)
    (hRR : RidgeReflection cs χ) (hFC : FlipConnected χ) (hCS : ClusterSpans χ) :
    (∀ C C' : Finset (B →₀ ℝ), IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) ↔
      GramLabel cs χ := by
  exact ⟨gram_of_oneSheet cs χ ω k hLA hLU,
    fun hG C C' hC hC' => oneSheet_of_gram cs hM χ ω k hLA hLC hRR hFC hCS hG C C' hC hC'⟩

end Sheets

end HXT61
