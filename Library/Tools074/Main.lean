/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT74

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## 2. Weights and the decoration `ζ` (angle index `k`) -/

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

/--  `Twist m y' y k' k` says
`ζ^(k') y' = ζ^k y` in `V ⊗ ℂ` for `ζ = exp(iπ/m)` and `y' = ± y` (the sign `s_F(a)` absorbed as a half turn
`+ m`): either `y' = y` and `k' = k`, or `y' = -y` and `k' = k + m`. -/
def Twist {n : ℕ} (m : ℕ) (y' y : B →₀ ℝ) (k' k : ZMod n) : Prop :=
  (y' = y ∧ k' = k) ∨ (y' = -y ∧ k' = k + (m : ZMod n))

/--  `k : Φ_{≥-1} → ℤ/2(h+2)` is the angle index of `ζ(a) = exp(iπ k_a/(h+2))`
(values off `aPos` unused): `k(-α_i) = 0` for `i` white (`ζ = 1`), `k(α_j) = 1` for `j` black (`ζ = ν`);
* (R):
* (S):
Each rule is required at the base vertex `(a, x_a)`; a sign other than `±1` makes the predicate false. -/
def IsDecoration [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ i, χ.colour i = false → k (-simpleRoot i) = 0) ∧
    (∀ j, χ.colour j = true → k (simpleRoot j) = 1) ∧
    (∀ a ∈ aPos cs, Twist (χ.order + 2) (Rx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Rphi χ a)) (k a + 2)) ∧
    ∀ a ∈ aPos cs, Twist (χ.order + 2) (Sx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Sphi χ a)) (-k a)

/-- every finite irreducible `(W, χ)` has a decoration. -/
def DecorationExists : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, ∃ k, IsDecoration cs χ k

/-- unique once normalised: two decorations agree on `Φ_{≥-1}`. -/
def DecorationUnique : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (k k' : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
      IsDecoration cs χ k → IsDecoration cs χ k' → ∀ a ∈ aPos cs, k a = k' a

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

/-- every subset of a facet. -/
noncomputable def Xi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (XiVtx B)) :=
  (xiFacets cs χ ω k).biUnion Finset.powerset

noncomputable def xiT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w : W) (v : XiVtx B) : XiVtx B :=
  ⟨v.half, Tmap χ (if v.half then Refl.SR else Refl.S) w v.vtx⟩

end Xi

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def XiSymAt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) : Prop :=
  (Xi cs χ ω k).image (fun c => c.image (xiT χ w)) = Xi cs χ ω k

end Inputs

/-- for every finite irreducible `(W, χ)`, fundamental weights `ω` and decoration `k`,
every `σ_w` is a symmetry of `Ξ(W)`. -/
def XiSym : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ w : W, XiSymAt cs χ ω k w

/-- w-free: `conj = σ_1` is a symmetry of `Ξ(W)`. -/
def XiConj : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiSymAt cs χ ω k 1

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma act_one (cs : CoxeterSystem M W) (v : CPFVtx B) :
    act cs 1 v = v := by
  cases v
  simp only [act, F16.Glue.geometricRepresentation_one_apply]

private lemma act_mul (cs : CoxeterSystem M W) (u u' : W) (v : CPFVtx B) :
    act cs (u * u') v = act cs u (act cs u' v) := by
  cases v
  simp only [act, F16.Glue.geometricRepresentation_mul_apply]

private lemma act_inv_act (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) :
    act cs u⁻¹ (act cs u v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

private lemma act_act_inv (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) :
    act cs u (act cs u⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

private lemma image_act_inv_image_act (cs : CoxeterSystem M W) (u : W) (s : Finset (CPFVtx B)) :
    (s.image (act cs u)).image (act cs u⁻¹) = s := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [act_inv_act]
    exact hz
  · intro hx
    exact ⟨act cs u x, ⟨x, hx, rfl⟩, act_inv_act cs u x⟩

private lemma image_act_image_act_inv (cs : CoxeterSystem M W) (u : W) (s : Finset (CPFVtx B)) :
    (s.image (act cs u⁻¹)).image (act cs u) = s := by
  simpa only [inv_inv] using image_act_inv_image_act cs u⁻¹ s

/-- the face of `(f, g)` goes to the face of `(f, u g)`. -/
theorem act_mem_facets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    {s : Finset (CPFVtx B)} (hs : s ∈ F1.facets (cpf cs χ)) :
    s.image (act cs u) ∈ F1.facets (cpf cs χ) := by
  unfold F1.facets at hs ⊢
  rw [Finset.mem_filter] at hs ⊢
  refine ⟨F16.act_mem_cpf cs χ s hs.1 u, fun t ht hsub => ?_⟩
  have hsub' : s ⊆ t.image (act cs u⁻¹) := by
    rw [← image_act_inv_image_act cs u s]
    exact Finset.image_subset_image hsub
  have hst : s = t.image (act cs u⁻¹) :=
    hs.2 (t.image (act cs u⁻¹)) (F16.act_mem_cpf cs χ t ht u⁻¹) hsub'
  calc
    s.image (act cs u) = (t.image (act cs u⁻¹)).image (act cs u) :=
      congrArg (fun r => r.image (act cs u)) hst
    _ = t := image_act_image_act_inv cs u t

private lemma mixedAdj_act_imp [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (u : W) {v w : CPFVtx B}
    (h : mixedAdj cs χ ω k (act cs u v) (act cs u w)) :
    mixedAdj cs χ ω k v w := by
  rcases h with ⟨g, i, j, t, s, ht, hs, hv, hw⟩
  refine ⟨g * u, i, j, t, s, ht, hs, ?_, ?_⟩
  · rw [F16.Glue.geometricRepresentation_mul_apply]
    exact hv
  · rw [F16.Glue.geometricRepresentation_mul_apply]
    exact hw

/-- `mixedAdj (u v) (u w) ↔ mixedAdj v w` (witness `g ↔ g u`; `absDk` reads the roots). -/
theorem mixedAdj_act [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (u : W) (v w : CPFVtx B) :
    mixedAdj cs χ ω k (act cs u v) (act cs u w) ↔ mixedAdj cs χ ω k v w := by
  refine ⟨mixedAdj_act_imp cs χ ω k u, fun h => ?_⟩
  have h' : mixedAdj cs χ ω k (act cs u⁻¹ (act cs u v)) (act cs u⁻¹ (act cs u w)) := by
    rwa [act_inv_act, act_inv_act]
  exact mixedAdj_act_imp cs χ ω k u⁻¹ h'

theorem xiT_eq_comp [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W) (x : XiVtx B) :
    xiT χ u x = xiT χ 1 (⟨x.half, act cs u x.vtx⟩ : XiVtx B) := by
  simp only [xiT, Tmap, act_one]

private lemma xiFacet_act_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (u : W)
    {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) :
    F.image (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B)) ∈ xiFacets cs χ ω k := by
  unfold xiFacets at hF ⊢
  rw [Finset.mem_image] at hF ⊢
  rcases hF with ⟨⟨s₁, s₂⟩, hp, rfl⟩
  let s₁' := s₁.image (act cs u)
  let s₂' := s₂.image (act cs u)
  have mem_s₁' : ∀ v', v' ∈ s₁' ↔ ∃ v ∈ s₁, act cs u v = v' := fun _ => Finset.mem_image
  have mem_s₂' : ∀ w', w' ∈ s₂' ↔ ∃ w ∈ s₂, act cs u w = w' := fun _ => Finset.mem_image
  classical
  rw [Finset.mem_filter, Finset.mem_product] at hp
  refine ⟨(s₁', s₂'), ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨act_mem_facets cs χ u hp.1.1, act_mem_facets cs χ u hp.1.2⟩, ?_⟩
    intro v' hv' w' hw'
    rcases (mem_s₁' v').mp hv' with ⟨v, hv, rfl⟩
    rcases (mem_s₂' w').mp hw' with ⟨w, hw, rfl⟩
    exact (mixedAdj_act cs χ ω k u v w).mpr (hp.2 v hv w hw)
  · ext y
    simp only [Finset.mem_union, Finset.mem_image, mem_s₁', mem_s₂']
    constructor
    · rintro (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨_, ⟨b, hb, rfl⟩, rfl⟩)
      · exact ⟨⟨false, a⟩, Or.inl ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨⟨true, b⟩, Or.inr ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨x, (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), rfl⟩
      · exact Or.inl ⟨act cs u a, ⟨a, ha, rfl⟩, rfl⟩
      · exact Or.inr ⟨act cs u b, ⟨b, hb, rfl⟩, rfl⟩

private lemma xi_act_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (u : W)
    {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) :
    c.image (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B)) ∈ Xi cs χ ω k := by
  unfold Xi at hc ⊢
  rw [Finset.mem_biUnion] at hc ⊢
  rcases hc with ⟨F, hF, hcF⟩
  rw [Finset.mem_powerset] at hcF
  exact ⟨F.image (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B)),
    xiFacet_act_mem cs χ ω k u hF, Finset.mem_powerset.mpr (Finset.image_subset_image hcF)⟩

private lemma xiVtx_act_inv_act (cs : CoxeterSystem M W) (u : W) (x : XiVtx B) :
    (⟨x.half, act cs u⁻¹ (act cs u x.vtx)⟩ : XiVtx B) = x := by
  cases x
  simp only [act_inv_act]

private lemma image_xiAct_inv_image_xiAct (cs : CoxeterSystem M W) (u : W) (c : Finset (XiVtx B)) :
    (c.image (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B))).image
      (fun x => (⟨x.half, act cs u⁻¹ x.vtx⟩ : XiVtx B)) = c := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨h, v⟩, hz, rfl⟩, rfl⟩
    simpa only [act_inv_act] using hz
  · intro hx
    exact ⟨⟨x.half, act cs u x.vtx⟩, ⟨x, hx, rfl⟩, xiVtx_act_inv_act cs u x⟩

private lemma image_xiAct_image_xiAct_inv (cs : CoxeterSystem M W) (u : W) (c : Finset (XiVtx B)) :
    (c.image (fun x => (⟨x.half, act cs u⁻¹ x.vtx⟩ : XiVtx B))).image
      (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B)) = c := by
  simpa only [inv_inv] using image_xiAct_inv_image_xiAct cs u⁻¹ c

/-- `act u` on both halves maps the face set of `Ξ` onto itself. -/
theorem xi_act_invariant [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (u : W) :
    (Xi cs χ ω k).image (fun c => c.image (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B))) = Xi cs χ ω k := by
  ext d
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact xi_act_mem cs χ ω k u hc
  · intro hd
    exact ⟨d.image (fun x => (⟨x.half, act cs u⁻¹ x.vtx⟩ : XiVtx B)),
      xi_act_mem cs χ ω k u⁻¹ hd, image_xiAct_image_xiAct_inv cs u d⟩

private lemma image_xiT_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    (c : Finset (XiVtx B)) :
    c.image (xiT χ u) =
      (c.image (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B))).image (xiT χ 1) := by
  rw [Finset.image_image]
  congr 1
  funext x
  exact xiT_eq_comp cs χ u x

/-- if `σ_1` is a symmetry of `Ξ(W)`, so is every `σ_u`. -/
theorem xiSymAt_of_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (h1 : XiSymAt cs χ ω k 1) (u : W) :
    XiSymAt cs χ ω k u := by
  unfold XiSymAt at h1 ⊢
  calc
    (Xi cs χ ω k).image (fun c => c.image (xiT χ u))
        = (Xi cs χ ω k).image
            (fun c => (c.image (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B))).image (xiT χ 1)) := by
          congr 1
          funext c
          exact image_xiT_eq cs χ u c
    _ = ((Xi cs χ ω k).image
          (fun c => c.image (fun x => (⟨x.half, act cs u x.vtx⟩ : XiVtx B)))).image
          (fun d => d.image (xiT χ 1)) := by
          symm
          rw [Finset.image_image]
          rfl
    _ = (Xi cs χ ω k).image (fun d => d.image (xiT χ 1)) := by
          rw [xi_act_invariant cs χ ω k u]
    _ = Xi cs χ ω k := h1

end Theorems

/-- the conj symmetry alone (w-free) gives `XiSym`. -/
theorem xiSym_of_xiConj (hC : XiConj) : XiSym := by
  unfold XiSym
  unfold XiConj at hC
  intro B W _ _ M _ _ cs hirr χ ω hω k hk w
  exact xiSymAt_of_one cs χ ω k (hC B W M cs hirr χ ω hω k hk) w

end HXT74
