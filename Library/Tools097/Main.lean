/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base016.CpfApi
public import Library.Base048.XApi
public import Library.Base044.Main
public import Library.Base044.Orth
public import Library.Base072.Rot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT97

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

/-! ## 3. The vertex type, the ray map, the Coxeter-plane rule, `Ξ(W)` -/

/-- a vertex `vtx` of `X = CPF(W)` in the copy `X+`
(`half = false`, placed at `Φ(v) = ζ(a) y`) or `X-` (`half = true`, placed at `ν Φ(v)`, one half step on). -/
structure XiVtx (B : Type) where
  /-- `false` = the copy `X+`, `true` = the copy `X-`. -/
  half : Bool
  /-- The vertex of `CPF(W)`. -/
  vtx : CPFVtx B

/-- A linear order on `XiVtx B` (any would do). -/
@[instance_reducible]
noncomputable def XiVtx.linearOrder (B : Type) : LinearOrder (XiVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] XiVtx.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `π (k_a + half) / (h + 2)` (`k_a` read in `0 ..< 2(h+2)`). -/
noncomputable def xiAngle [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : XiVtx B) : ℝ :=
  Real.pi * (((k v.vtx.root).val : ℝ) + (if v.half then 1 else 0)) / ((χ.order : ℝ) + 2)

/-- `V ⊗ ℂ = V × V` (real part, imaginary part);
the vertex `(half, (a, y))` goes to `exp(iθ) y = (cos θ • y, sin θ • y)`, `θ = xiAngle`. -/
noncomputable def xiRay [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : XiVtx B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (xiAngle χ k v) • v.vtx.pt, Real.sin (xiAngle χ k v) • v.vtx.pt)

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

open Classical in
/-- `s+ ∪ s-` with `s+` a facet of `X = CPF(W)` in the copy `X+`,
`s-` a facet of `X` in the copy `X-`, and every vertex of `s+` `mixedAdj` to every vertex of `s-`. -/
noncomputable def xiFacets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (XiVtx B)) :=
  ((F1.facets (cpf cs χ) ×ˢ F1.facets (cpf cs χ)).filter
      (fun p => ∀ v ∈ p.1, ∀ w ∈ p.2, mixedAdj cs χ ω k v w)).image
    fun p => p.1.image (XiVtx.mk false) ∪ p.2.image (XiVtx.mk true)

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

section Props

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the real parts
of the rays of any two real vertices (`sin (xiAngle) = 0`) of a facet are weight rays of one common chamber. -/
def XiRealPairs [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ F ∈ xiFacets cs χ ω k, ∀ u ∈ F, ∀ v ∈ F, Real.sin (xiAngle χ k u) = 0 → Real.sin (xiAngle χ k v) = 0 →
    ∃ (g : W) (i j : B) (t t' : ℝ), 0 < t ∧ 0 < t' ∧
      (xiRay χ k u).1 = t • CoxeterSystem.geometricRepresentation cs g (ω i) ∧
      (xiRay χ k v).1 = t' • CoxeterSystem.geometricRepresentation cs g (ω j)

end Props

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem sin_pos_aux {x N : ℝ} (h1 : 0 < x) (h2 : x < N) : 0 < Real.sin (Real.pi * x / N) := by
  have hN : 0 < N := h1.trans h2
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos h1) hN
  · rw [div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left h2 Real.pi_pos

theorem lev_zero_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 0 ↔ ∃ j, χ.colour j = false ∧ a = -simpleRoot j := by
  simp [lev]

theorem lev_top_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ (χ.order + 1) ↔ ∃ j, χ.colour j = true ∧ a = -simpleRoot j := by
  rw [(F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)).2]
  exact Iff.rfl

theorem neg_simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∈ aPos cs :=
  (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)

theorem levIdx_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    {i : B} (hi : χ.colour i = false) : levIdx χ (-simpleRoot i) = 0 :=
  hEQ (Nat.zero_le _) ((lev_zero_iff χ _).2 ⟨i, hi, rfl⟩)

theorem levIdx_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    {j : B} (hj : χ.colour j = true) : levIdx χ (-simpleRoot j) = χ.order + 1 :=
  hEQ le_rfl ((lev_top_iff cs hirr χ _).2 ⟨j, hj, rfl⟩)

theorem xiAngle_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (v : XiVtx B) (hv : v.vtx.root ∈ aPos cs) (hle : levIdx χ v.vtx.root ≤ χ.order + 1) :
    xiAngle χ k v =
      Real.pi * ((levIdx χ v.vtx.root : ℝ) + (if v.half then 1 else 0)) / ((χ.order : ℝ) + 2) := by
  unfold xiAngle
  rw [hDEC _ hv]
  unfold kDec
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem xiAngle_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (v : XiVtx B) {i : B} (hi : χ.colour i = false) (hroot : v.vtx.root = -simpleRoot i)
    (hhalf : v.half = false) : xiAngle χ k v = 0 := by
  have hv : v.vtx.root ∈ aPos cs := by rw [hroot]; exact neg_simpleRoot_mem_aPos cs i
  have hl : levIdx χ v.vtx.root = 0 := by rw [hroot]; exact levIdx_white χ hEQ hi
  have hx : (if v.half then (1 : ℝ) else 0) = 0 := by simp [hhalf]
  rw [xiAngle_eq cs χ k hDEC v hv (by omega), hl, hx]
  simp

theorem xiAngle_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (v : XiVtx B) {j : B} (hj : χ.colour j = true) (hroot : v.vtx.root = -simpleRoot j)
    (hhalf : v.half = true) : xiAngle χ k v = Real.pi := by
  have hv : v.vtx.root ∈ aPos cs := by rw [hroot]; exact neg_simpleRoot_mem_aPos cs j
  have hl : levIdx χ v.vtx.root = χ.order + 1 := by rw [hroot]; exact levIdx_black cs hirr χ hEQ hj
  have hx : (if v.half then (1 : ℝ) else 0) = 1 := by simp [hhalf]
  have hN : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  rw [xiAngle_eq cs χ k hDEC v hv (by omega), hl, hx, div_eq_iff hN]
  push_cast
  ring

theorem xiRay_fst_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (v : XiVtx B) {i : B} (hi : χ.colour i = false) (hroot : v.vtx.root = -simpleRoot i)
    (hhalf : v.half = false) : (xiRay χ k v).1 = v.vtx.pt := by
  show Real.cos (xiAngle χ k v) • v.vtx.pt = v.vtx.pt
  rw [xiAngle_white cs χ k hDEC hEQ v hi hroot hhalf, Real.cos_zero, one_smul]

theorem xiRay_fst_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (v : XiVtx B) {j : B} (hj : χ.colour j = true) (hroot : v.vtx.root = -simpleRoot j)
    (hhalf : v.half = true) : (xiRay χ k v).1 = -v.vtx.pt := by
  show Real.cos (xiAngle χ k v) • v.vtx.pt = -v.vtx.pt
  rw [xiAngle_black cs hirr χ k hDEC hEQ v hj hroot hhalf, Real.cos_pi, neg_one_smul]

theorem mem_image_mk (P : Finset (CPFVtx B)) (b : Bool) (v : XiVtx B) :
    (∃ w ∈ P, XiVtx.mk b w = v) ↔ v.half = b ∧ v.vtx ∈ P := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨rfl, hw⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v.vtx, h2, by subst h1; rfl⟩

theorem mem_vtx_iff {P : Finset (CPFVtx B)} {f : Finset (B →₀ ℝ)} {ρ : (B →₀ ℝ) → (B →₀ ℝ)}
    (h : ∀ v : CPFVtx B, v ∈ P ↔ ∃ a ∈ f, (⟨a, ρ a⟩ : CPFVtx B) = v) (w : CPFVtx B) :
    w ∈ P ↔ w.root ∈ f ∧ w.pt = ρ w.root := by
  rw [h]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨w.root, h1, ?_⟩
    cases w
    simp_all

theorem xv_neg_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {i : B} (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) := by
  apply (F48.XApi.xv_eq_iff cs χ _ _).mpr
  rw [map_smul, Glue.geometricRepresentation_mul_apply,
    ← Glue.geometricRepresentation_mul_apply (w := χ.prod false), F44.Bridge.prod_mul_self,
    Glue.geometricRepresentation_one_apply,
    F44.Orth.prod_weight_ne cs χ hω (b := true) (by rw [hi]; decide),
    F44.Orth.prod_weight_eq cs χ hω hi]
  module

theorem xv_neg_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {j : B} (hj : χ.colour j = true) :
    xv χ (-simpleRoot j) = -((1 / 2 : ℝ) • ω j) := by
  rw [F48.XApi.xv_neg cs χ]
  congr 1
  apply (F48.XApi.xv_eq_iff cs χ _ _).mpr
  rw [map_smul, Glue.geometricRepresentation_mul_apply,
    F44.Orth.prod_weight_ne cs χ hω (b := false) (by rw [hj]; decide),
    F44.Orth.prod_weight_eq cs χ hω hj]
  module

end Helpers

/-! ## The theorems -/

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a facet of `Ξ(W)` is `P.image (XiVtx.mk false) ∪ P'.image (XiVtx.mk true)` for
facets `P = {(a, σ(u) x_a) : a ∈ f}` and `P' = {(b, σ(u') x_b) : b ∈ f'}` of `CPF(W)` (`f, f' ∈ gammaC χ`, so
`f, f' ⊆ aPos cs`; ONE `u` for `P`, ONE `u'` for `P'`) with every vertex of `P` `mixedAdj` to every vertex of `P'`
(`xiFacets`). -/
theorem mem_xiFacets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {F : Finset (XiVtx B)}
    (hF : F ∈ xiFacets cs χ ω k) :
    ∃ (f f' : Finset (B →₀ ℝ)) (u u' : W), f ⊆ aPos cs ∧ f' ⊆ aPos cs ∧
      (∀ v : XiVtx B, v ∈ F ↔
        (v.half = false ∧ v.vtx.root ∈ f ∧
            v.vtx.pt = CoxeterSystem.geometricRepresentation cs u (xv χ v.vtx.root)) ∨
          (v.half = true ∧ v.vtx.root ∈ f' ∧
            v.vtx.pt = CoxeterSystem.geometricRepresentation cs u' (xv χ v.vtx.root))) ∧
      ∀ a ∈ f, ∀ b ∈ f', mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs u' (xv χ b)⟩ := by
  classical
  unfold xiFacets at hF
  obtain ⟨⟨P, P'⟩, hp, rfl⟩ := Finset.mem_image.1 hF
  obtain ⟨hPP, hadj⟩ := Finset.mem_filter.1 hp
  obtain ⟨hP, hP'⟩ := Finset.mem_product.1 hPP
  obtain ⟨f, hf, u, hu⟩ := (F16.CpfApi.mem_cpf_iff cs χ P).1 (F1.Glue.mem_facets_iff.1 hP).1
  obtain ⟨f', hf', u', hu'⟩ := (F16.CpfApi.mem_cpf_iff cs χ P').1 (F1.Glue.mem_facets_iff.1 hP').1
  refine ⟨f, f', u, u', ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1,
    ((F16.CpfApi.mem_gammaC_iff χ f').1 hf').1, ?_, ?_⟩
  · intro v
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, mem_image_mk, mem_image_mk,
      mem_vtx_iff hu, mem_vtx_iff hu']
  · intro a ha b hb
    exact hadj _ ((hu _).2 ⟨a, ha, rfl⟩) _ ((hu' _).2 ⟨b, hb, rfl⟩)

/-- over an almost positive root, `sin (xiAngle) = 0` iff the vertex is `-α_i` in
`X+` with `i` white (angle `0`) or `-α_j` in `X-` with `j` black (angle `π`).  Hand proof: `k a = kDec a` has value
`p = levIdx a ≤ h + 1` (`hDEC`, `hSPEC`; `p < 2 (h + 2)`), so the angle `π (p + half) / N` lies in `[0, π]` and its sine
vanishes iff `p + half ∈ {0, N}`: the converse by `hEQ` on these levels. -/
theorem sin_xiAngle_eq_zero_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (v : XiVtx B) (hv : v.vtx.root ∈ aPos cs) :
    Real.sin (xiAngle χ k v) = 0 ↔
      (v.half = false ∧ ∃ i, χ.colour i = false ∧ v.vtx.root = -simpleRoot i) ∨
        (v.half = true ∧ ∃ j, χ.colour j = true ∧ v.vtx.root = -simpleRoot j) := by
  obtain ⟨hle, hmem⟩ := hSPEC hv
  constructor
  · intro hsin
    rw [xiAngle_eq cs χ k hDEC v hv hle] at hsin
    rcases Bool.eq_false_or_eq_true v.half with hh | hh
    · have hx : (if v.half then (1 : ℝ) else 0) = 1 := by simp [hh]
      rw [hx] at hsin
      right
      refine ⟨hh, ?_⟩
      rcases Nat.lt_or_ge (levIdx χ v.vtx.root) (χ.order + 1) with hlt | hge
      · exfalso
        have hp : (0 : ℝ) < (levIdx χ v.vtx.root : ℝ) + 1 := by positivity
        have hq : (levIdx χ v.vtx.root : ℝ) + 1 < (χ.order : ℝ) + 2 := by
          have : levIdx χ v.vtx.root + 1 < χ.order + 2 := by omega
          exact_mod_cast this
        exact (sin_pos_aux hp hq).ne' hsin
      · have h1 : levIdx χ v.vtx.root = χ.order + 1 := le_antisymm hle hge
        rw [h1] at hmem
        exact (lev_top_iff cs hirr χ _).1 hmem
    · have hx : (if v.half then (1 : ℝ) else 0) = 0 := by simp [hh]
      rw [hx, add_zero] at hsin
      left
      refine ⟨hh, ?_⟩
      rcases Nat.eq_zero_or_pos (levIdx χ v.vtx.root) with h0 | hpos
      · rw [h0] at hmem
        exact (lev_zero_iff χ _).1 hmem
      · exfalso
        have hp : (0 : ℝ) < (levIdx χ v.vtx.root : ℝ) := by exact_mod_cast hpos
        have hq : (levIdx χ v.vtx.root : ℝ) < (χ.order : ℝ) + 2 := by
          have : levIdx χ v.vtx.root < χ.order + 2 := by omega
          exact_mod_cast this
        exact (sin_pos_aux hp hq).ne' hsin
  · rintro (⟨hh, i, hi, hr⟩ | ⟨hh, j, hj, hr⟩)
    · rw [xiAngle_white cs χ k hDEC hEQ v hi hr hh]
      exact Real.sin_zero
    · rw [xiAngle_black cs hirr χ k hDEC hEQ v hj hr hh]
      exact Real.sin_pi

/-- the vertex `(-α_i, σ(u) x_{-α_i})` in the copy of `i`'s colour (`X+` for `i`
white, `X-` for `i` black) has real part `½ σ(u t+) ω_i`.  Hand proof: white `i`: angle `0`, `x_{-α_i} = ½ σ(t+) ω_i`;
black `i`: -/
theorem xiRay_fst_of_real [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (v : XiVtx B) (u : W) (i : B) (hroot : v.vtx.root = -simpleRoot i) (hhalf : v.half = χ.colour i)
    (hpt : v.vtx.pt = CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot i))) :
    (xiRay χ k v).1 = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (u * χ.prod false) (ω i) := by
  rcases Bool.eq_false_or_eq_true (χ.colour i) with hc | hc
  · rw [xiRay_fst_black cs hirr χ k hDEC hEQ v hc hroot (hhalf.trans hc), hpt,
      xv_neg_black cs χ hω hc, Glue.geometricRepresentation_mul_apply,
      F44.Orth.prod_weight_ne cs χ hω (by rw [hc]; decide), map_neg, neg_neg, map_smul]
  · rw [xiRay_fst_white cs χ k hDEC hEQ v hc hroot (hhalf.trans hc), hpt,
      xv_neg_white cs χ hω hc, Glue.geometricRepresentation_mul_apply, map_smul]

/-- if the real vertex `(-α_i, σ(g) x_{-α_i})` (`i` white) and the real vertex
`(-α_j, σ(g') x_{-α_j})` (`j` black) are `mixedAdj`, ONE `u` gives `σ(g) x_{-α_i} = ½ σ(u t+) ω_i` and
`σ(g') x_{-α_j} = -½ σ(u t+) ω_j`.  Hand proof: `hADJ` with `levIdx (-α_j) + 2 = h + 3 > 0 = levIdx (-α_i)`, so `e = 0`
and one `u` maps `(x_{-α_i}, x_{-α_j})` to the pair; -/
theorem mixedAdj_real [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hADJ : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ g g' : W,
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)))
    {i j : B} (hi : χ.colour i = false) (hj : χ.colour j = true) (g g' : W)
    (hadj : mixedAdj cs χ ω k ⟨-simpleRoot i, CoxeterSystem.geometricRepresentation cs g (xv χ (-simpleRoot i))⟩
      ⟨-simpleRoot j, CoxeterSystem.geometricRepresentation cs g' (xv χ (-simpleRoot j))⟩) :
    ∃ u : W, CoxeterSystem.geometricRepresentation cs g (xv χ (-simpleRoot i)) =
        (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (u * χ.prod false) (ω i) ∧
      CoxeterSystem.geometricRepresentation cs g' (xv χ (-simpleRoot j)) =
        -((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (u * χ.prod false) (ω j)) := by
  have ha := neg_simpleRoot_mem_aPos cs i
  have hb := neg_simpleRoot_mem_aPos cs j
  obtain ⟨u, hu1, hu2⟩ := (hADJ ha hb g g').1 hadj
  have hli : levIdx χ (-simpleRoot i) = 0 := levIdx_white χ hEQ hi
  have hlj : levIdx χ (-simpleRoot j) = χ.order + 1 := levIdx_black cs hirr χ hEQ hj
  rw [hli, hlj, if_neg (by omega), pow_zero, map_one, Module.End.one_apply] at hu2
  refine ⟨u, ?_, ?_⟩
  · rw [← hu1, xv_neg_white cs χ hω hi, map_smul, Glue.geometricRepresentation_mul_apply]
  · rw [← hu2, xv_neg_black cs χ hω hj, Glue.geometricRepresentation_mul_apply,
      F44.Orth.prod_weight_ne cs χ hω (by rw [hj]; decide), map_neg, map_smul]

/-- the sixth field of
`XiChecks`).  Hand proof: by `mem_xiFacets` and `sin_xiAngle_eq_zero_iff` each of `u`, `v` is a real vertex
`(-α_m, σ(u_0) x_{-α_m})` in the copy of `m`'s colour, so its real part is `½ σ(u_0 t+) ω_m` (`xiRay_fst_of_real`);
two vertices of ONE copy share `u_0` (one facet of `CPF(W)`): take `g = u_0 t+`; a mixed pair is `mixedAdj`
(`xiFacets`' filter, in the order `X+`, `X-`), so `mixedAdj_real` gives ONE `u` for both: take `g = u t+`;
`t = t' = ½`. -/
theorem xiRealPairs [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hADJ : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ g g' : W,
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b))) :
    XiRealPairs cs χ ω k := by
  intro F hF x hx y hy hsx hsy
  obtain ⟨f, f', u, u', hf, hf', hmem, hadj⟩ := mem_xiFacets cs χ ω k hF
  have key : ∀ z ∈ F, Real.sin (xiAngle χ k z) = 0 →
      (z.half = false ∧ ∃ i, χ.colour i = false ∧ z.vtx.root = -simpleRoot i ∧ -simpleRoot i ∈ f ∧
          z.vtx.pt = CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot i))) ∨
        (z.half = true ∧ ∃ j, χ.colour j = true ∧ z.vtx.root = -simpleRoot j ∧ -simpleRoot j ∈ f' ∧
          z.vtx.pt = CoxeterSystem.geometricRepresentation cs u' (xv χ (-simpleRoot j))) := by
    intro z hz hs
    rcases (hmem z).1 hz with ⟨hh, hr, hp⟩ | ⟨hh, hr, hp⟩
    · rcases (sin_xiAngle_eq_zero_iff cs hirr χ k hDEC hSPEC hEQ z (hf hr)).1 hs with
        ⟨-, i, hi, hri⟩ | ⟨hh', -⟩
      · exact Or.inl ⟨hh, i, hi, hri, by rw [← hri]; exact hr, by rw [← hri]; exact hp⟩
      · exact absurd (hh.symm.trans hh') Bool.false_ne_true
    · rcases (sin_xiAngle_eq_zero_iff cs hirr χ k hDEC hSPEC hEQ z (hf' hr)).1 hs with
        ⟨hh', -⟩ | ⟨-, j, hj, hrj⟩
      · exact absurd (hh'.symm.trans hh) Bool.false_ne_true
      · exact Or.inr ⟨hh, j, hj, hrj, by rw [← hrj]; exact hr, by rw [← hrj]; exact hp⟩
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  rcases key x hx hsx with ⟨hxh, i, hi, hxr, hif, hxp⟩ | ⟨hxh, i, hi, hxr, hif, hxp⟩ <;>
    rcases key y hy hsy with ⟨hyh, j, hj, hyr, hjf, hyp⟩ | ⟨hyh, j, hj, hyr, hjf, hyp⟩
  · exact ⟨u * χ.prod false, i, j, 1 / 2, 1 / 2, h2, h2,
      xiRay_fst_of_real cs hirr χ hω k hDEC hEQ x u i hxr (hxh.trans hi.symm) hxp,
      xiRay_fst_of_real cs hirr χ hω k hDEC hEQ y u j hyr (hyh.trans hj.symm) hyp⟩
  · obtain ⟨w, hw1, hw2⟩ := mixedAdj_real cs hirr χ hω k hEQ hADJ hi hj u u' (hadj _ hif _ hjf)
    refine ⟨w * χ.prod false, i, j, 1 / 2, 1 / 2, h2, h2, ?_, ?_⟩
    · rw [xiRay_fst_white cs χ k hDEC hEQ x hi hxr hxh, hxp, hw1]
    · rw [xiRay_fst_black cs hirr χ k hDEC hEQ y hj hyr hyh, hyp, hw2, neg_neg]
  · obtain ⟨w, hw1, hw2⟩ := mixedAdj_real cs hirr χ hω k hEQ hADJ hj hi u u' (hadj _ hjf _ hif)
    refine ⟨w * χ.prod false, i, j, 1 / 2, 1 / 2, h2, h2, ?_, ?_⟩
    · rw [xiRay_fst_black cs hirr χ k hDEC hEQ x hi hxr hxh, hxp, hw2, neg_neg]
    · rw [xiRay_fst_white cs χ k hDEC hEQ y hj hyr hyh, hyp, hw1]
  · exact ⟨u' * χ.prod false, i, j, 1 / 2, 1 / 2, h2, h2,
      xiRay_fst_of_real cs hirr χ hω k hDEC hEQ x u' i hxr (hxh.trans hi.symm) hxp,
      xiRay_fst_of_real cs hirr χ hω k hDEC hEQ y u' j hyr (hyh.trans hj.symm) hyp⟩

end Theorems

end HXT97
