/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base073.Bridge
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT60

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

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

/-! ## The named input (classical, not in proj; a hypothesis, never an axiom) -/

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  The labels `x_a = (1 - c)⁻¹ a`,
`a ∈ C`, of every cluster `C` span `V`.  (A cluster is a reduced reflection factorisation of `c = c_b c_w` in level
order: the `x_a` of such a list are independent). -/
def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Sheets

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- translating both points of an adjacent pair by one `h ∈ W` keeps it adjacent. -/
theorem mixedAdj_translate [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) (h : W) (hvw : mixedAdj cs χ ω k v w) :
    mixedAdj cs χ ω k ⟨v.root, CoxeterSystem.geometricRepresentation cs h v.pt⟩
      ⟨w.root, CoxeterSystem.geometricRepresentation cs h w.pt⟩ := by
  obtain ⟨g, i, j, t, s, ht, hs, hv, hw⟩ := hvw
  refine ⟨g * h⁻¹, i, j, t, s, ht, hs, ?_, ?_⟩
  · simpa only [absDk, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply] using hv
  · simpa only [absDk, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply] using hw

/-- the facets are `(C, g)+ ∪ (C', g r)-`: the
vertices `(a, g x_a)`, `a ∈ C`, and `(b, g' x_b)`, `b ∈ C'`, are all adjacent iff `SheetAdj C C' (g⁻¹ g')`. -/
theorem fullAdj_iff_sheetAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (C C' : Finset (B →₀ ℝ)) (g g' : W) :
    (∀ a ∈ C, ∀ b ∈ C', mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩) ↔
      SheetAdj cs χ ω k C C' (g⁻¹ * g') := by
  constructor
  · intro h a ha b hb
    have ht := mixedAdj_translate cs χ ω k _ _ g⁻¹ (h a ha b hb)
    simpa only [Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply] using ht
  · intro h a ha b hb
    have ht := mixedAdj_translate cs χ ω k _ _ g (h a ha b hb)
    simpa only [Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_apply_inv_apply] using ht

lemma weight_chamber [Fintype B] [DecidableEq B] (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (i : B) (t : ℝ) (ht : 0 ≤ t) :
    ∀ j, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (t • ω i) := by
  intro j
  rw [map_smul, hω]
  split_ifs <;> simp_all only [smul_eq_mul, mul_one, mul_zero, le_refl]

lemma weight_orbit_unique [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (i j : B) (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x : B →₀ ℝ) (p q : W)
    (hp : CoxeterSystem.geometricRepresentation cs p x = t • ω i)
    (hq : CoxeterSystem.geometricRepresentation cs q x = s • ω j) : i = j ∧ t = s := by
  unfold IsFundamentalWeights at hω
  have he : CoxeterSystem.geometricRepresentation cs (q * p⁻¹) (t • ω i) = s • ω j := by
    rw [← hp, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply, hq]
  have hc := F73.Bridge.eq_of_mem_closedChamber cs (weight_chamber ω hω i t ht.le)
    (w := q * p⁻¹) (by rw [he]; exact weight_chamber ω hω j s hs.le)
  rw [he] at hc
  have hi := congrArg (CoxeterMatrix.geometricForm M (simpleRoot i)) hc
  simp only [map_smul, hω, ite_true, smul_eq_mul, mul_one] at hi
  have hij : i = j := by
    by_contra hn
    simp only [if_neg hn, mul_zero] at hi
    linarith
  subst j
  simp only [ite_true, mul_one] at hi
  exact ⟨rfl, hi.symm⟩

/-- if `(a, y)`, `(b, z)` are adjacent and so
are `(a, σ(g) y)`, `(b, σ(g') z)`, then the two pairs have the same inner product.  (The closed chamber meets each
orbit once, so `i`, `t`, `j`, `s` and the word `u` of the rule are fixed by the two orbits and the two roots.) -/
theorem form_eq_of_mixedAdj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (a b y z : B →₀ ℝ) (g g' : W)
    (h₁ : mixedAdj cs χ ω k ⟨a, y⟩ ⟨b, z⟩)
    (h₂ : mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g y⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs g' z⟩) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g y)
        (CoxeterSystem.geometricRepresentation cs g' z) =
      CoxeterMatrix.geometricForm M y z := by
  obtain ⟨p, i, j, t, s, ht, hs, hy, hz⟩ := h₁
  obtain ⟨q, i', j', t', s', ht', hs', hy', hz'⟩ := h₂
  have he := weight_orbit_unique cs ω hω i i' t t' ht ht' y p (q * g) hy
    (by simpa only [Glue.geometricRepresentation_mul_apply] using hy')
  rcases he with ⟨hi, htEq⟩
  subst i'
  subst t'
  let u := altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i))
    (absDk χ k ⟨a, y⟩ ⟨b, z⟩ - 2)
  change CoxeterSystem.geometricRepresentation cs p z =
    s • CoxeterSystem.geometricRepresentation cs u (ω j) at hz
  change CoxeterSystem.geometricRepresentation cs q (CoxeterSystem.geometricRepresentation cs g' z) =
    s' • CoxeterSystem.geometricRepresentation cs u (ω j') at hz'
  have hp : CoxeterSystem.geometricRepresentation cs (u⁻¹ * p) z = s • ω j := by
    rw [Glue.geometricRepresentation_mul_apply, hz, map_smul,
      Glue.geometricRepresentation_inv_apply_apply]
  have hq : CoxeterSystem.geometricRepresentation cs (u⁻¹ * (q * g')) z = s' • ω j' := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
      hz', map_smul, Glue.geometricRepresentation_inv_apply_apply]
  have he2 := weight_orbit_unique cs ω hω j j' s s' hs hs' z _ _ hp hq
  rcases he2 with ⟨hj, hsEq⟩
  subst j'
  subst s'
  calc
    _ = CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs q (CoxeterSystem.geometricRepresentation cs g y))
        (CoxeterSystem.geometricRepresentation cs q (CoxeterSystem.geometricRepresentation cs g' z)) :=
      (Glue.geometricForm_geometricRepresentation cs q _ _).symm
    _ = CoxeterMatrix.geometricForm M (t • ω i)
        (s • CoxeterSystem.geometricRepresentation cs u (ω j)) := by rw [hy', hz']
    _ = CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs p y)
        (CoxeterSystem.geometricRepresentation cs p z) := by rw [hy, hz]
    _ = _ := Glue.geometricForm_geometricRepresentation cs p y z

lemma eq_of_cluster_pairings [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (y z : B →₀ ℝ)
    (h : ∀ a ∈ C, CoxeterMatrix.geometricForm M (xv χ a) y =
      CoxeterMatrix.geometricForm M (xv χ a) z) : y = z := by
  have hl : (CoxeterMatrix.geometricForm M).flip y = (CoxeterMatrix.geometricForm M).flip z := by
    apply LinearMap.ext_on (hCS C hC)
    rintro v ⟨a, ha, rfl⟩
    exact h a ha
  have hd : CoxeterMatrix.geometricForm M (y - z) (y - z) = 0 := by
    rw [map_sub]
    have he := DFunLike.congr_fun hl (y - z)
    change CoxeterMatrix.geometricForm M (y - z) y = CoxeterMatrix.geometricForm M (y - z) z at he
    rw [he, sub_self]
  by_contra hn
  have hp := Glue.geometricForm_pos cs (y - z) (sub_ne_zero.mpr hn)
  linarith

/-- over a cluster `C` and a root `b`, at
most one point of an orbit `W y` is adjacent to every vertex `(a, x_a)`, `a ∈ C`, of `(C, 1)+`. -/
theorem label_unique [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b y : B →₀ ℝ) (g : W)
    (hy : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, y⟩)
    (hgy : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs g y⟩) :
    CoxeterSystem.geometricRepresentation cs g y = y := by
  apply eq_of_cluster_pairings cs χ hCS C hC
  intro a ha
  have ht := form_eq_of_mixedAdj cs χ ω hω k a b (xv χ a) y 1 g (hy a ha)
    (by simpa only [Glue.geometricRepresentation_one_apply] using hgy a ha)
  simpa only [Glue.geometricRepresentation_one_apply] using ht

/-- `r⁻¹ x_a` depends only on `(a, C')`: over a cluster `C'` and a root
`a`, at most one point of an orbit `W z` is adjacent to every vertex `(b, x_b)`, `b ∈ C'`, of `(C', 1)-`. -/
theorem label_unique_left [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C' : Finset (B →₀ ℝ)) (hC' : IsCluster χ C') (a z : B →₀ ℝ) (g : W)
    (hz : ∀ b ∈ C', mixedAdj cs χ ω k ⟨a, z⟩ ⟨b, xv χ b⟩)
    (hgz : ∀ b ∈ C', mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g z⟩ ⟨b, xv χ b⟩) :
    CoxeterSystem.geometricRepresentation cs g z = z := by
  apply eq_of_cluster_pairings cs χ hCS C' hC'
  intro b hb
  have ht := form_eq_of_mixedAdj cs χ ω hω k a b z (xv χ b) g 1 (hz b hb)
    (by simpa only [Glue.geometricRepresentation_one_apply] using hgz b hb)
  simpa only [Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] using ht

lemma sheet_label_eq [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hCS : ClusterSpans χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b : B →₀ ℝ) (r r' : W)
    (hr : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩)
    (hr' : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs r' (xv χ b)⟩) :
    CoxeterSystem.geometricRepresentation cs r (xv χ b) =
      CoxeterSystem.geometricRepresentation cs r' (xv χ b) := by
  have he := label_unique cs χ ω hω k hCS C hC b
    (CoxeterSystem.geometricRepresentation cs r (xv χ b)) (r' * r⁻¹) hr
    (by simpa only [Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply] using hr')
  simpa only [Glue.geometricRepresentation_mul_apply,
    Glue.geometricRepresentation_inv_apply_apply] using he.symm

theorem sheet_unique [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hC' : IsCluster χ C') (r r' : W)
    (hr : SheetAdj cs χ ω k C C' r) (hr' : SheetAdj cs χ ω k C C' r') :
    r = r' := by
  apply Glue.geometricRepresentation_injective cs
  apply LinearMap.ext_on (hCS C' hC')
  rintro v ⟨b, hb, rfl⟩
  exact sheet_label_eq cs χ ω hω k hCS C hC b r r'
    (fun a ha => hr a ha b hb) (fun a ha => hr' a ha b hb)

theorem oneSheet_of_exists [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hC' : IsCluster χ C')
    (hex : ∃ r : W, SheetAdj cs χ ω k C C' r) :
    ∃! r : W, SheetAdj cs χ ω k C C' r := by
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, hr, fun r' hr' => sheet_unique cs χ ω hω k hCS C C' hC hC' r' r hr' hr⟩

/-- two sheets out of one cluster `C`
agree on the common labels, `r x_b = r₂ x_b` for `b ∈ C' ∩ C'₂` (both are THE label over `b` adjacent to `(C, 1)+`). -/
theorem sheet_labels_agree [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C C' C'₂ : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (r r₂ : W)
    (hr : SheetAdj cs χ ω k C C' r) (hr₂ : SheetAdj cs χ ω k C C'₂ r₂) (b : B →₀ ℝ) (hb : b ∈ C')
    (hb₂ : b ∈ C'₂) :
    CoxeterSystem.geometricRepresentation cs r (xv χ b) = CoxeterSystem.geometricRepresentation cs r₂ (xv χ b) := by
  exact sheet_label_eq cs χ ω hω k hCS C hC b r r₂
    (fun a ha => hr a ha b hb) (fun a ha => hr₂ a ha b hb₂)

/-- two sheets into
one cluster `C'` agree on the common dual labels, `r⁻¹ x_a = r₂⁻¹ x_a` for `a ∈ C ∩ C₂`. -/
theorem sheet_dualLabels_agree [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hCS : ClusterSpans χ) (C C₂ C' : Finset (B →₀ ℝ))
    (hC' : IsCluster χ C') (r r₂ : W) (hr : SheetAdj cs χ ω k C C' r) (hr₂ : SheetAdj cs χ ω k C₂ C' r₂)
    (a : B →₀ ℝ) (ha : a ∈ C) (ha₂ : a ∈ C₂) :
    CoxeterSystem.geometricRepresentation cs r⁻¹ (xv χ a) =
      CoxeterSystem.geometricRepresentation cs r₂⁻¹ (xv χ a) := by
  have hleft : ∀ b ∈ C', mixedAdj cs χ ω k
      ⟨a, CoxeterSystem.geometricRepresentation cs r⁻¹ (xv χ a)⟩ ⟨b, xv χ b⟩ := by
    intro b hb
    have ht := mixedAdj_translate cs χ ω k _ _ r⁻¹ (hr a ha b hb)
    simpa only [Glue.geometricRepresentation_inv_apply_apply] using ht
  have hright : ∀ b ∈ C', mixedAdj cs χ ω k
      ⟨a, CoxeterSystem.geometricRepresentation cs r₂⁻¹ (xv χ a)⟩ ⟨b, xv χ b⟩ := by
    intro b hb
    have ht := mixedAdj_translate cs χ ω k _ _ r₂⁻¹ (hr₂ a ha₂ b hb)
    simpa only [Glue.geometricRepresentation_inv_apply_apply] using ht
  have he := label_unique_left cs χ ω hω k hCS C' hC' a
    (CoxeterSystem.geometricRepresentation cs r⁻¹ (xv χ a)) (r₂⁻¹ * r) hleft
    (by simpa only [Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_apply_inv_apply] using hright)
  simpa only [Glue.geometricRepresentation_mul_apply,
    Glue.geometricRepresentation_apply_inv_apply] using he.symm

end Sheets

end HXT60
