/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base016.Glue
public import Library.Base048.XApi
public import Library.Base048.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT80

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

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `h = χ.order`, and `0` if there is none.  On `aPos` it is THE
level of `a` (`levIdx_spec`, `levIdx_eq`). -/
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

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

/-- its statement as a Prop, `hM` left to the
consumer: two different roots of a cluster, `a` of level `p` and `b` of level `q ≤ p`, have `B(x_a, b) = 0`. -/
def ClusterPairwise [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a b : B →₀ ℝ, a ∈ C → b ∈ C → a ≠ b → ∀ p q : ℕ,
    p ≤ χ.order + 1 → q ≤ p → a ∈ lev χ p → b ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ a) b = 0

/-- "the rule's pair (ω_i, u ω_j) is a pair in X_m × X_m' with
|m' - m| = ||dk| - 1| ...; (x_a, x_b) is one of them if k_b ≥ k_a - 1 and (x_a, c x_b) is if k_b ≤ k_a - 2"; hand
proof count 0, not formalized:  For `a, b ∈ Φ_{≥-1}` of levels `p`, `q`: `(a, x_a)`
is adjacent to `(b, x_b)` if `p ≤ q + 1`, and to `(b, σ(c) x_b)` if `q + 2 ≤ p`. -/
def BaseAdjacent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 → a ∈ lev χ p → b ∈ lev χ q →
    (p ≤ q + 1 → mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, xv χ b⟩) ∧
      (q + 2 ≤ p → mixedAdj cs χ ω k ⟨a, xv χ a⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)⟩)

end Inputs2

section Sheets

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos_of_isCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a : B →₀ ℝ}
    (ha : a ∈ C) : a ∈ aPos cs := by
  unfold IsCluster at hC
  classical
  have hsub : C ⊆ aPos cs := by
    have hg : C ∈ gammaC χ := hC.1
    unfold gammaC at hg
    rw [Finset.mem_filter, Finset.mem_powerset] at hg
    exact hg.1
  exact hsub ha

theorem baseAdjacent_of_mix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b))) :
    BaseAdjacent cs χ ω k := by
  intro a ha b hb p q hp hq hap hbq
  have hia : levIdx χ a = p := hLEV hp hap
  have hib : levIdx χ b = q := hLEV hq hbq
  constructor
  · intro hpq
    have hne : ¬ levIdx χ b + 2 ≤ levIdx χ a := by
      rw [hia, hib]
      omega
    have hiff := hMIX ha hb 1 1
    simp only [F16.Glue.geometricRepresentation_one_apply] at hiff
    refine hiff.2 ⟨1, F16.Glue.geometricRepresentation_one_apply cs (xv χ a), ?_⟩
    rw [ite_eq_right hne, pow_zero, F16.Glue.geometricRepresentation_one_apply,
      F16.Glue.geometricRepresentation_one_apply]
  · intro hpq
    have hle : levIdx χ b + 2 ≤ levIdx χ a := by
      rw [hia, hib]
      exact hpq
    have hiff := hMIX ha hb 1 (χ.prod true * χ.prod false)
    simp only [F16.Glue.geometricRepresentation_one_apply] at hiff
    refine hiff.2 ⟨1, F16.Glue.geometricRepresentation_one_apply cs (xv χ a), ?_⟩
    rw [ite_eq_left hle, pow_one, F16.Glue.geometricRepresentation_one_apply]

/-- every cluster `C` is completely adjacent to itself with the sheet `1`. -/
theorem sheetAdj_self [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)))
    (hPW : ClusterPairwise cs χ) :
    ∀ C, IsCluster χ C → SheetAdj cs χ ω k C C 1 := by
  intro C hC a ha b hb
  have haP : a ∈ aPos cs := mem_aPos_of_isCluster hC ha
  have hbP : b ∈ aPos cs := mem_aPos_of_isCluster hC hb
  obtain ⟨hpA, hlevA⟩ := hSPEC haP
  obtain ⟨_hpB, hlevB⟩ := hSPEC hbP
  have hiff := hMIX haP hbP 1 1
  simp only [F16.Glue.geometricRepresentation_one_apply] at hiff ⊢
  by_cases hle : levIdx χ b + 2 ≤ levIdx χ a
  · have hne : a ≠ b := by
      intro hab
      rw [hab] at hle
      omega
    have hqle : levIdx χ b ≤ levIdx χ a := by omega
    have hB0 : CoxeterMatrix.geometricForm M (xv χ a) b = 0 :=
      hPW C hC a b ha hb hne (levIdx χ a) (levIdx χ b) hpA hqle hlevA hlevB
    have hcomm : CoxeterMatrix.geometricForm M b (xv χ a) = 0 := by
      rw [← F16.Glue.geometricForm_comm (xv χ a) b]
      exact hB0
    have hbroot : b ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs hbP
    have ht :
        CoxeterSystem.geometricRepresentation cs (rootRefl cs b) (xv χ a) = xv χ a := by
      rw [F48.RootApi.rootRefl_apply cs hbroot, hcomm, mul_zero, zero_smul, sub_zero]
    have hcx :
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) =
          xv χ b - b := by
      have hspec := F48.XApi.xv_spec cs χ b
      refine eq_sub_of_add_eq ?_
      rw [add_comm]
      exact (sub_eq_iff_eq_add.mp hspec).symm
    have hcoef : (2 : ℝ) * CoxeterMatrix.geometricForm M b (xv χ b - b) = -1 := by
      have hself : CoxeterMatrix.geometricForm M b b = 1 :=
        F48.RootApi.geometricForm_root_self cs hbroot
      have hxv : CoxeterMatrix.geometricForm M (xv χ b) b = 1 / 2 :=
        F48.XApi.geometricForm_xv_self cs χ hbroot
      rw [LinearMap.map_sub, ← F16.Glue.geometricForm_comm (xv χ b) b, hxv, hself]
      norm_num
    have htb :
        CoxeterSystem.geometricRepresentation cs (rootRefl cs b)
          (CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^
              (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
          xv χ b := by
      rw [ite_eq_left hle, pow_one, hcx, F48.RootApi.rootRefl_apply cs hbroot, hcoef, neg_one_smul,
        sub_neg_eq_add, sub_add_cancel]
    exact hiff.2 ⟨rootRefl cs b, ht, htb⟩
  · refine hiff.2 ⟨1, F16.Glue.geometricRepresentation_one_apply cs (xv χ a), ?_⟩
    rw [ite_eq_right hle, pow_zero, F16.Glue.geometricRepresentation_one_apply,
      F16.Glue.geometricRepresentation_one_apply]

/-- on an adjacent pair
`(a, x_a) ~ (b, σ(r) x_b)` the inner product is `B(x_a, σ(c^e) x_b)`. -/
theorem inner_of_mixedAdj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)))
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (r : W)
    (hab : mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩) :
    CoxeterMatrix.geometricForm M (xv χ a) (CoxeterSystem.geometricRepresentation cs r (xv χ b)) =
      CoxeterMatrix.geometricForm M (xv χ a)
        (CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) := by
  have hiff := hMIX ha hb 1 r
  simp only [F16.Glue.geometricRepresentation_one_apply] at hiff
  obtain ⟨u, hu1, hu2⟩ := hiff.1 hab
  have hpres :=
    F16.Glue.geometricForm_geometricRepresentation cs u (xv χ a)
      (CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^
          (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b))
  rw [hu1, hu2] at hpres
  exact hpres

/-- for
`a` in a cluster `C`, any vector `b` and any `p`, `B(x_a, y(C, b)) = B(x_a, σ(c^e) x_b)` with `e = 1` iff
`p + 2 ≤ levIdx a` (`y(C, b) = labelY cs χ C p b`). -/
theorem inner_labelY [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {a : B →₀ ℝ} (ha : a ∈ C) (b : B →₀ ℝ) (p : ℕ) :
    CoxeterMatrix.geometricForm M (xv χ a) (labelY cs χ C p b) =
      CoxeterMatrix.geometricForm M (xv χ a)
        (CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (if p + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) := by
  have haP : a ∈ aPos cs := mem_aPos_of_isCluster hC ha
  obtain ⟨hq, hlev⟩ := hSPEC haP
  by_cases hle : p + 2 ≤ levIdx χ a
  · have hfix := hCFH C hC a ha (levIdx χ a) (p + 1) hq (by omega) hlev
    rw [labelY, chainV, F16.Glue.geometricRepresentation_mul_apply, ite_eq_left hle, pow_one]
    have hpres :=
      F16.Glue.geometricForm_geometricRepresentation cs (chainU χ C (p + 1)) (xv χ a)
        (CoxeterSystem.geometricRepresentation cs (chainU χ C (p + 1))⁻¹
          (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)))
    rw [hfix, F16.Glue.geometricRepresentation_apply_inv_apply] at hpres
    exact hpres.symm
  · have hfix := hCFL C hC a ha (levIdx χ a) (p + 1) hq (by omega) hlev
    rw [labelY, ite_eq_right hle, pow_zero, F16.Glue.geometricRepresentation_one_apply]
    have hpres :=
      F16.Glue.geometricForm_geometricRepresentation cs (chainV χ C (p + 1)) (xv χ a) (xv χ b)
    rw [hfix] at hpres
    exact hpres

/-- if `(C, 1)+` and `(C', r)-` are completely
adjacent, then `σ(r) x_b = y(C, b)` for every root `b` of `C'`.  (So a pair of clusters has at most one sheet.) -/
theorem sheet_label [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (hCS : ClusterSpans χ) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hC' : IsCluster χ C') (r : W)
    (hr : SheetAdj cs χ ω k C C' r) :
    ∀ b ∈ C', ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
      CoxeterSystem.geometricRepresentation cs r (xv χ b) = labelY cs χ C p b := by
  intro b hb p hp hbLev
  have hbP : b ∈ aPos cs := mem_aPos_of_isCluster hC' hb
  have hidx : levIdx χ b = p := hLEV hp hbLev
  let diff : B →₀ ℝ :=
    CoxeterSystem.geometricRepresentation cs r (xv χ b) - labelY cs χ C p b
  have horth : ∀ a ∈ C, CoxeterMatrix.geometricForm M (xv χ a) diff = 0 := by
    intro a ha
    have haP : a ∈ aPos cs := mem_aPos_of_isCluster hC ha
    have h1 := inner_of_mixedAdj cs χ ω k hMIX haP hbP r (hr a ha b hb)
    have h2 := inner_labelY cs χ hSPEC hCFL hCFH C hC ha b p
    rw [hidx] at h1
    change CoxeterMatrix.geometricForm M (xv χ a)
      (CoxeterSystem.geometricRepresentation cs r (xv χ b) - labelY cs χ C p b) = 0
    rw [LinearMap.map_sub, h1, h2, sub_self]
  have hz : diff ∈ Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) := by
    rw [hCS C hC]
    exact Submodule.mem_top
  have hzero : CoxeterMatrix.geometricForm M diff diff = 0 := by
    refine Submodule.span_induction
      (p := fun x _ => CoxeterMatrix.geometricForm M x diff = 0)
      (mem := fun y hy => by
        obtain ⟨a, ha, rfl⟩ := hy
        exact horth a ha)
      (zero := by
        rw [LinearMap.map_zero]
        exact LinearMap.zero_apply diff)
      (add := fun x y _ _ hpx hpy => by
        rw [LinearMap.map_add, LinearMap.add_apply, hpx, hpy, add_zero])
      (smul := fun t x _ hpx => by
        rw [LinearMap.map_smul, LinearMap.smul_apply, hpx, smul_zero])
      hz
  have hdz : diff = 0 := by
    by_contra hne
    have hpos := F16.Glue.geometricForm_pos cs diff hne
    rw [hzero] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  change CoxeterSystem.geometricRepresentation cs r (xv χ b) - labelY cs χ C p b = 0 at hdz
  exact sub_eq_zero.mp hdz

end Sheets

end HXT80
