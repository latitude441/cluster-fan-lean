/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base019.Supp
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base047.OptApi
public import Library.Base048.XApi
public import Library.Base072.Main
public import Library.Base073.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT45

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

/-! ## 4. the star of a real chamber (checked against Theorem ST) -/

section Star

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `side = true` gives `C_ε = {-α_i : i white} ∪ {±α_j : j black}` (`+α_j` iff
`e j`); `side = false` gives `C'_ε' = {-α_j : j black} ∪ {±α_i : i white}` (`+α_i` iff `e i`). -/
noncomputable def starCluster [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B → Bool)
    (side : Bool) : Finset (B →₀ ℝ) :=
  Finset.univ.image fun i =>
    if χ.colour i = side then (if e i then simpleRoot i else -simpleRoot i) else -simpleRoot i

open Classical in

noncomputable def starFacet [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) (e : B → Bool) :
    Finset (XiVtx B) :=
  (starCluster χ e true).image (fun a =>
      (⟨false, ⟨a, CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ a)⟩⟩ : XiVtx B)) ∪
    (starCluster χ e false).image (fun b =>
      (⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ b)⟩⟩ : XiVtx B))

open Classical in
/-- the vertices over `-α_i`, `i` white, in `X+` and over `-α_j`, `j` black,
in `X-`, with the points `σ(g c_w) x_a` (the rays `σ(g) ω_i` and `-σ(g) ω_j`). -/
noncomputable def starBase [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) : Finset (XiVtx B) :=
  (Finset.univ.filter (fun i => χ.colour i = false)).image (fun i =>
      (⟨false, ⟨-simpleRoot i,
        CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot i))⟩⟩ : XiVtx B)) ∪
    (Finset.univ.filter (fun j => χ.colour j = true)).image (fun j =>
      (⟨true, ⟨-simpleRoot j,
        CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot j))⟩⟩ : XiVtx B))

end Star

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma mem_star [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e : B → Bool) (side : Bool) (a : B →₀ ℝ) :
    a ∈ starCluster χ e side ↔ ∃ i,
      (χ.colour i = side ∧ e i = true ∧ a = simpleRoot i) ∨
      ((χ.colour i ≠ side ∨ e i = false) ∧ a = -simpleRoot i) := by
  classical
  simp only [starCluster, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_cases hc : χ.colour i = side <;> cases he : e i <;> simp_all
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_cases hc : χ.colour i = side <;> cases he : e i <;> simp_all

lemma star_choice_mem [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e : B → Bool) (side : Bool) (i : B) :
    (if χ.colour i = side then (if e i then simpleRoot i else -simpleRoot i)
      else -simpleRoot i) ∈ starCluster χ e side := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma star_neg_mem [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e : B → Bool) (side : Bool) (i : B) (hi : χ.colour i ≠ side) :
    -simpleRoot i ∈ starCluster χ e side :=
  (mem_star cs χ e side _).mpr ⟨i, Or.inr ⟨Or.inl hi, rfl⟩⟩

lemma compat_neg_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j : B) (hij : i ≠ j) : Compat χ (-simpleRoot i) (-simpleRoot j) := by
  apply (F72.Rot.compat_neg_simpleRoot cs χ i (F44.Vert.neg_simpleRoot_mem_aPos cs j)).mpr
  simp [simpleRoot, Ne.symm hij]

lemma compat_pos_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (i j : B) (hij : i ≠ j) (hc : χ.colour i = χ.colour j) :
    Compat χ (simpleRoot i) (simpleRoot j) := by
  cases hi : χ.colour i with
  | false =>
    have hj : χ.colour j = false := hc.symm.trans hi
    apply ((F72.Rot.compat_rot cs hirr χ _ (F44.Vert.simpleRoot_mem_aPos cs i)).2 _
      (F44.Vert.simpleRoot_mem_aPos cs j)).1.mpr
    rw [F44.Vert.rphi_white χ hi, F44.Vert.rphi_white χ hj]
    exact compat_neg_neg cs χ i j hij
  | true =>
    have hj : χ.colour j = true := hc.symm.trans hi
    have h := ((F72.Rot.compat_rot cs hirr χ _ (F44.Vert.neg_simpleRoot_mem_aPos cs i)).2 _
      (F44.Vert.neg_simpleRoot_mem_aPos cs j)).1.mp (compat_neg_neg cs χ i j hij)
    simpa only [F44.Vert.rphi_black χ hi, F44.Vert.rphi_black χ hj] using h

lemma compat_pos_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (i j : B) (hij : i ≠ j) : Compat χ (simpleRoot i) (-simpleRoot j) := by
  apply ((F72.Rot.compat_rot cs hirr χ _ (F44.Vert.simpleRoot_mem_aPos cs i)).2 _
    (F44.Vert.neg_simpleRoot_mem_aPos cs j)).2.mpr
  apply (F72.Rot.compat_neg_simpleRoot cs χ j (F44.Vert.simpleRoot_mem_aPos cs i)).mpr
  simp [simpleRoot, hij]

lemma no_both [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (i : B) :
    ¬ (simpleRoot i ∈ f ∧ -simpleRoot i ∈ f) := by
  rintro ⟨hp, hn⟩
  have hc := (F16.CpfApi.mem_gammaC_iff χ f).mp hf
  have h := hc.2 _ hn _ hp (Ne.symm (F44.Vert.simpleRoot_ne_neg i i))
  have hz := (F72.Rot.compat_neg_simpleRoot cs χ i (hc.1 hp)).mp h
  norm_num [Glue.simpleRoot_apply_self] at hz

/-- the star clusters are compatible sets. -/
theorem starCluster_mem_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : B → Bool) (side : Bool) :
    starCluster χ e side ∈ gammaC χ := by
  classical
  apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
  constructor
  · intro a ha
    obtain ⟨i, hi⟩ := (mem_star cs χ e side a).mp ha
    rcases hi with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact F44.Vert.simpleRoot_mem_aPos cs i
    · exact F44.Vert.neg_simpleRoot_mem_aPos cs i
  · intro a ha b hb hab
    obtain ⟨i, hi⟩ := (mem_star cs χ e side a).mp ha
    obtain ⟨j, hj⟩ := (mem_star cs χ e side b).mp hb
    have hij : i ≠ j := by
      rintro rfl
      rcases hi with ⟨hc, he, rfl⟩ | ⟨hn, rfl⟩ <;>
        rcases hj with ⟨hc', he', rfl⟩ | ⟨hn', rfl⟩ <;> simp_all
    rcases hi with ⟨hc, _, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hj with ⟨hc', _, rfl⟩ | ⟨_, rfl⟩
    · exact compat_pos_pos cs hirr χ i j hij (hc.trans hc'.symm)
    · exact compat_pos_neg cs hirr χ i j hij
    · apply (F72.Rot.compat_neg_simpleRoot cs χ i (F44.Vert.simpleRoot_mem_aPos cs j)).mpr
      simp [simpleRoot, Ne.symm hij]
    · exact compat_neg_neg cs χ i j hij

lemma face_signed [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (side : Bool) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ)
    (hneg : ∀ i, χ.colour i = !side → -simpleRoot i ∈ f)
    (b : B →₀ ℝ) (hb : b ∈ f) : ∃ i, b = simpleRoot i ∨ b = -simpleRoot i := by
  classical
  by_cases hn : ∃ i, b = -simpleRoot i
  · obtain ⟨i, hi⟩ := hn
    exact ⟨i, Or.inr hi⟩
  have hface := (F16.CpfApi.mem_gammaC_iff χ f).mp hf
  have hz : ∀ i, χ.colour i ≠ side → b i = 0 := by
    intro i hi
    have hc : χ.colour i = !side := by cases hi' : χ.colour i <;> cases side <;> simp_all
    apply (F72.Rot.compat_neg_simpleRoot cs χ i (hface.1 hb)).mp
    exact hface.2 _ (hneg i hc) _ hb (fun he => hn ⟨i, he.symm⟩)
  apply F19.Supp.supp_c cs b (F44.Vert.mem_roots_of_mem_aPos cs (hface.1 hb))
  intro i j hi hj hadj
  have hci : χ.colour i = side := by by_contra hn; exact hi (hz i hn)
  have hcj : χ.colour j = side := by by_contra hn; exact hj (hz j hn)
  exact Glue.colour_ne_of_adj χ hadj (hci.trans hcj.symm)

/-- the star clusters are maximal compatible sets. -/
theorem starCluster_maximal [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : B → Bool) (side : Bool) {D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ)
    (hsub : starCluster χ e side ⊆ D) :
    D = starCluster χ e side := by
  classical
  apply Finset.Subset.antisymm _ hsub
  intro b hb
  obtain ⟨i, hi⟩ := face_signed cs χ side hD
    (fun i hi => hsub (star_neg_mem cs χ e side i (by cases side <;> simp_all))) b hb
  rcases hi with rfl | rfl
  · by_cases hc : χ.colour i = side
    · cases he : e i with
      | false =>
        exact False.elim (no_both cs χ hD i ⟨hb,
          hsub ((mem_star cs χ e side _).mpr ⟨i, Or.inr ⟨Or.inr he, rfl⟩⟩)⟩)
      | true => exact (mem_star cs χ e side _).mpr ⟨i, Or.inl ⟨hc, he, rfl⟩⟩
    · exact False.elim (no_both cs χ hD i ⟨hb, hsub (star_neg_mem cs χ e side i hc)⟩)
  · by_cases hc : χ.colour i = side
    · cases he : e i with
      | false => exact (mem_star cs χ e side _).mpr ⟨i, Or.inr ⟨Or.inr he, rfl⟩⟩
      | true =>
        exact False.elim (no_both cs χ hD i
          ⟨hsub ((mem_star cs χ e side _).mpr ⟨i, Or.inl ⟨hc, he, rfl⟩⟩), hb⟩)
    · exact star_neg_mem cs χ e side i hc

/-- a maximal compatible set containing every `-α_i` of the colour `!side` is a star
cluster of that side. -/
theorem eq_starCluster [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (side : Bool) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ)
    (hmax : ∀ D ∈ gammaC χ, f ⊆ D → D = f) (hneg : ∀ i, χ.colour i = !side → -simpleRoot i ∈ f) :
    ∃ e : B → Bool, f = starCluster χ e side := by
  classical
  let e : B → Bool := fun i => decide (simpleRoot i ∈ f)
  refine ⟨e, (hmax _ (starCluster_mem_gammaC cs hirr χ e side) ?_).symm⟩
  intro b hb
  obtain ⟨i, hi⟩ := face_signed cs χ side hf hneg b hb
  rcases hi with rfl | rfl
  · have hc : χ.colour i = side := by
      by_contra hn
      have hi : χ.colour i = !side := by cases hc : χ.colour i <;> cases side <;> simp_all
      exact no_both cs χ hf i ⟨hb, hneg i hi⟩
    exact (mem_star cs χ e side _).mpr ⟨i, Or.inl ⟨hc, by simp [e, hb], rfl⟩⟩
  · have hn : simpleRoot i ∉ f := fun hp => no_both cs χ hf i ⟨hp, hb⟩
    exact (mem_star cs χ e side _).mpr ⟨i, Or.inr ⟨Or.inr (by simp [e, hn]), rfl⟩⟩

/-- every star facet contains the real chamber `τ_g`. -/
theorem starBase_subset [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) (e : B → Bool) :
    starBase cs χ g ⊆ starFacet cs χ g e := by
  classical
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hc := (Finset.mem_filter.mp hi).2
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨-simpleRoot i,
      star_neg_mem cs χ e true i (by simp [hc]), rfl⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hc := (Finset.mem_filter.mp hi).2
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨-simpleRoot i,
      star_neg_mem cs χ e false i (by simp [hc]), rfl⟩

lemma cpf_image_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (u : W) :
    (f.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) ∈ cpf cs χ := by
  classical
  apply (F16.CpfApi.mem_cpf_iff cs χ _).mpr
  exact ⟨f, hf, u, fun v => Finset.mem_image⟩

lemma cpf_data [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) (hs : s ∈ cpf cs χ) :
    ∃ f ∈ gammaC χ, ∃ u : W,
      s = f.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) := by
  classical
  obtain ⟨f, hf, u, he⟩ := (F16.CpfApi.mem_cpf_iff cs χ s).mp hs
  exact ⟨f, hf, u, Finset.ext (fun v => (he v).trans Finset.mem_image.symm)⟩

lemma cpf_image_facet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ)
    (hmax : ∀ D ∈ gammaC χ, f ⊆ D → D = f) (u : W) :
    (f.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) ∈
      F1.facets (cpf cs χ) := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨cpf_image_mem cs χ f hf u, ?_⟩
  intro s hs hsub
  obtain ⟨D, hD, v, rfl⟩ := cpf_data cs χ s hs
  have hDf : D = f := hmax D hD (by
    intro a ha
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (hsub (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    have hba : b = a := congrArg CPFVtx.root he
    exact hba ▸ hb)
  subst D
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg CPFVtx.root h),
    Finset.card_image_of_injective _ (fun a b h => congrArg CPFVtx.root h)]

lemma cpf_facet_data [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) (hs : s ∈ F1.facets (cpf cs χ)) :
    ∃ f ∈ gammaC χ, (∀ D ∈ gammaC χ, f ⊆ D → D = f) ∧ ∃ u : W,
      s = f.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) := by
  classical
  obtain ⟨hs, hmax⟩ := Finset.mem_filter.mp hs
  obtain ⟨f, hf, u, rfl⟩ := cpf_data cs χ s hs
  refine ⟨f, hf, ?_, u, rfl⟩
  intro D hD hsub
  have he := hmax _ (cpf_image_mem cs χ D hD u) (Finset.image_subset_image hsub)
  have hr := congrArg (Finset.image CPFVtx.root) he
  simpa only [Finset.image_image, Function.comp_def, Finset.image_id'] using hr.symm

lemma level_simple [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (i : B) : levIdx χ (simpleRoot i) = (if χ.colour i then 1 else χ.order) ∧
      levIdx χ (-simpleRoot i) = (if χ.colour i then χ.order + 1 else 0) := by
  have htop := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  cases hc : χ.colour i with
  | false =>
    simp only [hc, Bool.false_eq_true, ite_false]
    constructor
    · apply hLEV (by omega)
      rw [htop.1]
      exact ⟨i, hc, rfl⟩
    · apply hLEV (by omega)
      simpa [lev] using (show ∃ j, χ.colour j = false ∧ -simpleRoot i = -simpleRoot j from ⟨i, hc, rfl⟩)
  | true =>
    simp only [hc, ite_true]
    constructor
    · apply hLEV (by omega)
      simpa [lev] using (show ∃ j, χ.colour j = true ∧ simpleRoot i = simpleRoot j from ⟨i, hc, rfl⟩)
    · apply hLEV (by omega)
      rw [htop.2]
      exact ⟨i, hc, rfl⟩

lemma star_gap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : B → Bool)
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    {a b : B →₀ ℝ} (ha : a ∈ starCluster χ e true) (hb : b ∈ starCluster χ e false)
    (hgap : levIdx χ b + 2 ≤ levIdx χ a) :
    ∃ i j, χ.colour i = true ∧ χ.colour j = false ∧ a = -simpleRoot i ∧ b = -simpleRoot j := by
  obtain ⟨i, hi⟩ := (mem_star cs χ e true a).mp ha
  obtain ⟨j, hj⟩ := (mem_star cs χ e false b).mp hb
  have hli := level_simple cs hirr χ hLEV i
  have hlj := level_simple cs hirr χ hLEV j
  rcases hi with ⟨hc, _, rfl⟩ | ⟨_, rfl⟩
  · rw [hli.1, hc] at hgap
    simp only [ite_true] at hgap
    omega
  · rcases hj with ⟨hc, _, rfl⟩ | ⟨_, rfl⟩
    · rw [hli.2, hlj.1, hc] at hgap
      cases hc' : χ.colour i <;> simp_all <;> omega
    · rw [hli.2, hlj.2] at hgap
      cases hi : χ.colour i <;> cases hj : χ.colour j
      all_goals simp only [hi, hj, Bool.false_eq_true, ite_false, ite_true] at hgap
      · omega
      · omega
      · exact ⟨i, j, hi, hj, rfl, rfl⟩
      · omega

lemma prod_weight [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) =
      if χ.colour i = e then ω i - (2 : ℝ) • simpleRoot i else ω i := by
  classical
  unfold IsFundamentalWeights at hω
  rw [F47.OptApi.prod_apply']
  simp only [hω, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq']
  by_cases hi : χ.colour i = e <;> simp [hi]

/-- every star facet is a facet of `Ξ(W)`. -/
theorem starFacet_mem [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hBLACK : ∀ {j : B}, χ.colour j = true → xv χ (simpleRoot j) = (1 / 2 : ℝ) • ω j)
    (hWHITE : ∀ {i : B}, χ.colour i = false →
      xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i))
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)))
    (g : W) (e : B → Bool) :
    starFacet cs χ g e ∈ xiFacets cs χ ω k := by
  classical
  let v := g * χ.prod false
  let P := (starCluster χ e true).image
    (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs v (xv χ a)⟩ : CPFVtx B))
  let P' := (starCluster χ e false).image
    (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs v (xv χ a)⟩ : CPFVtx B))
  have hP := cpf_image_facet cs χ _ (starCluster_mem_gammaC cs hirr χ e true)
    (fun D hD hsub => starCluster_maximal cs hirr χ e true hD hsub) v
  have hP' := cpf_image_facet cs χ _ (starCluster_mem_gammaC cs hirr χ e false)
    (fun D hD hsub => starCluster_maximal cs hirr χ e false hD hsub) v
  apply Finset.mem_image.mpr
  refine ⟨(P, P'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP, hP'⟩, ?_⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have haPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp
      (starCluster_mem_gammaC cs hirr χ e true)).1 ha
    have hbPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp
      (starCluster_mem_gammaC cs hirr χ e false)).1 hb
    apply (hMIX haPos hbPos v v).mpr
    by_cases hgap : levIdx χ b + 2 ≤ levIdx χ a
    · obtain ⟨i, j, hi, hj, rfl, rfl⟩ := star_gap cs hirr χ e hLEV ha hb hgap
      have hcw : CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) = ω i := by
        rw [prod_weight cs χ hω]
        simp [hi]
      have hcb : CoxeterSystem.geometricRepresentation cs (χ.prod true) (ω j) = ω j := by
        rw [prod_weight cs χ hω]
        simp [hj]
      have hax : CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot i)) =
          xv χ (-simpleRoot i) := by
        rw [F48.XApi.xv_neg, hBLACK hi, map_neg, map_smul, hcw]
      have hbw : CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot j)) =
          (1 / 2 : ℝ) • ω j := by
        rw [hWHITE hj, map_smul, ← Glue.geometricRepresentation_mul_apply,
          F44.Bridge.prod_mul_self, Glue.geometricRepresentation_one_apply]
      have hbc : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (xv χ (-simpleRoot j)) = (1 / 2 : ℝ) • ω j := by
        rw [Glue.geometricRepresentation_mul_apply, hbw, map_smul, hcb]
      refine ⟨g, ?_, ?_⟩
      · change _ = CoxeterSystem.geometricRepresentation cs (g * χ.prod false) _
        rw [Glue.geometricRepresentation_mul_apply, hax]
      · simp only [if_pos hgap, pow_one]
        change _ = CoxeterSystem.geometricRepresentation cs (g * χ.prod false) _
        rw [hbc, Glue.geometricRepresentation_mul_apply, hbw]
    · refine ⟨v, rfl, ?_⟩
      simp only [if_neg hgap, pow_zero, Glue.geometricRepresentation_one_apply]
  · simp only [P, P', v, starFacet, Finset.image_image, Function.comp_def]

lemma starCluster_congr [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e e' : B → Bool) (side : Bool) (h : ∀ i, χ.colour i = side → e i = e' i) :
    starCluster χ e side = starCluster χ e' side := by
  classical
  unfold starCluster
  apply Finset.image_congr
  intro i _
  by_cases hc : χ.colour i = side
  · simp only [if_pos hc, h i hc]
  · simp only [if_neg hc]

lemma cpf_image_point [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (u : W) (v : CPFVtx B) :
    v ∈ f.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) ↔
      v.root ∈ f ∧ CoxeterSystem.geometricRepresentation cs u (xv χ v.root) = v.pt := by
  classical
  constructor
  · rintro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨ha, rfl⟩
  · rintro ⟨hr, hp⟩
    refine Finset.mem_image.mpr ⟨v.root, hr, ?_⟩
    cases v
    simp_all

lemma xi_union_false (P P' : Finset (CPFVtx B)) (v : CPFVtx B) :
    (⟨false, v⟩ : XiVtx B) ∈ P.image (XiVtx.mk false) ∪ P'.image (XiVtx.mk true) ↔ v ∈ P := by
  classical
  simp [Finset.mem_image, XiVtx.mk.injEq]

lemma xi_union_true (P P' : Finset (CPFVtx B)) (v : CPFVtx B) :
    (⟨true, v⟩ : XiVtx B) ∈ P.image (XiVtx.mk false) ∪ P'.image (XiVtx.mk true) ↔ v ∈ P' := by
  classical
  simp [Finset.mem_image, XiVtx.mk.injEq]

lemma base_white_mem [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W)
    (i : B) (hi : χ.colour i = false) :
    (⟨false, ⟨-simpleRoot i, CoxeterSystem.geometricRepresentation cs (g * χ.prod false)
      (xv χ (-simpleRoot i))⟩⟩ : XiVtx B) ∈ starBase cs χ g := by
  classical
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩

lemma base_black_mem [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W)
    (i : B) (hi : χ.colour i = true) :
    (⟨true, ⟨-simpleRoot i, CoxeterSystem.geometricRepresentation cs (g * χ.prod false)
      (xv χ (-simpleRoot i))⟩⟩ : XiVtx B) ∈ starBase cs χ g := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩

lemma same_line_action [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a b : B →₀ ℝ) (u v : W) (hab : a = b ∨ a = -b)
    (h : ∃ w : W, CoxeterSystem.geometricRepresentation cs w (xv χ a) =
        CoxeterSystem.geometricRepresentation cs u (xv χ a) ∧
      CoxeterSystem.geometricRepresentation cs w (xv χ b) =
        CoxeterSystem.geometricRepresentation cs v (xv χ b)) :
    CoxeterSystem.geometricRepresentation cs u (xv χ a) = CoxeterSystem.geometricRepresentation cs v (xv χ a) ∧
    CoxeterSystem.geometricRepresentation cs u (xv χ b) = CoxeterSystem.geometricRepresentation cs v (xv χ b) := by
  obtain ⟨w, ha, hb⟩ := h
  rcases hab with rfl | rfl
  · exact ⟨ha.symm.trans hb, ha.symm.trans hb⟩
  · rw [F48.XApi.xv_neg, map_neg, map_neg] at ha
    have he := (neg_injective ha).symm.trans hb
    refine ⟨?_, he⟩
    rw [F48.XApi.xv_neg, map_neg, map_neg, he]

lemma action_eq_on_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (u v : W) (h : ∀ i, CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot i)) =
      CoxeterSystem.geometricRepresentation cs v (xv χ (-simpleRoot i))) : u = v := by
  have hpos (i : B) : CoxeterSystem.geometricRepresentation cs u (xv χ (simpleRoot i)) =
      CoxeterSystem.geometricRepresentation cs v (xv χ (simpleRoot i)) := by
    have hi := h i
    rw [F48.XApi.xv_neg, map_neg, map_neg] at hi
    exact neg_injective hi
  have hall (a : B →₀ ℝ) : CoxeterSystem.geometricRepresentation cs u (xv χ a) =
      CoxeterSystem.geometricRepresentation cs v (xv χ a) := by
    induction a using Finsupp.induction_linear with
    | zero =>
      have hz : xv χ 0 = 0 := (F48.XApi.xv_eq_iff cs χ 0 0).mpr (by simp)
      simp only [hz, map_zero]
    | add a b ha hb => simp only [F48.XApi.xv_add, map_add, ha, hb]
    | single i r =>
      rw [← Finsupp.smul_single_one i r]
      change CoxeterSystem.geometricRepresentation cs u (xv χ (r • simpleRoot i)) =
        CoxeterSystem.geometricRepresentation cs v (xv χ (r • simpleRoot i))
      simp only [F48.XApi.xv_smul, map_smul, hpos]
  apply Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro x
  have hx := (F48.XApi.xv_eq_iff cs χ
    (x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) x).mpr rfl
  rw [← hx]
  exact hall _

/-- the facets of `Ξ(W)` containing `τ_g` are exactly the `2^n`
star facets `F_g(ε, ε')`. -/
theorem xi_star [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hBLACK : ∀ {j : B}, χ.colour j = true → xv χ (simpleRoot j) = (1 / 2 : ℝ) • ω j)
    (hWHITE : ∀ {i : B}, χ.colour i = false →
      xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i))
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)))
    (g : W) (F : Finset (XiVtx B)) :
    (F ∈ xiFacets cs χ ω k ∧ starBase cs χ g ⊆ F) ↔ ∃ e : B → Bool, F = starFacet cs χ g e := by
  classical
  constructor
  · rintro ⟨hF, hbase⟩
    obtain ⟨⟨P, P'⟩, hPP, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hfac, hadj⟩ := Finset.mem_filter.mp hPP
    obtain ⟨hfacP, hfacP'⟩ := Finset.mem_product.mp hfac
    obtain ⟨f, hf, hmax, u, hP⟩ := cpf_facet_data cs χ P hfacP
    obtain ⟨f', hf', hmax', u', hP'⟩ := cpf_facet_data cs χ P' hfacP'
    let v := g * χ.prod false
    have hw (i : B) (hi : χ.colour i = false) : -simpleRoot i ∈ f ∧
        CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot i)) =
          CoxeterSystem.geometricRepresentation cs v (xv χ (-simpleRoot i)) := by
      have hh := (xi_union_false P P' _).mp (hbase (base_white_mem cs χ g i hi))
      rw [hP] at hh
      exact (cpf_image_point cs χ f u _).mp hh
    have hb (i : B) (hi : χ.colour i = true) : -simpleRoot i ∈ f' ∧
        CoxeterSystem.geometricRepresentation cs u' (xv χ (-simpleRoot i)) =
          CoxeterSystem.geometricRepresentation cs v (xv χ (-simpleRoot i)) := by
      have hh := (xi_union_true P P' _).mp (hbase (base_black_mem cs χ g i hi))
      rw [hP'] at hh
      exact (cpf_image_point cs χ f' u' _).mp hh
    obtain ⟨e₁, he₁⟩ := eq_starCluster cs hirr χ true hf hmax (fun i hi => (hw i hi).1)
    obtain ⟨e₂, he₂⟩ := eq_starCluster cs hirr χ false hf' hmax' (fun i hi => (hb i hi).1)
    have hjoint (a b : B →₀ ℝ) (ha : a ∈ f) (hb' : b ∈ f')
        (hgap : ¬levIdx χ b + 2 ≤ levIdx χ a) :
        ∃ z : W, CoxeterSystem.geometricRepresentation cs z (xv χ a) =
            CoxeterSystem.geometricRepresentation cs u (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs z (xv χ b) =
            CoxeterSystem.geometricRepresentation cs u' (xv χ b) := by
      have haPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp hf).1 ha
      have hbPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp hf').1 hb'
      have hp : (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) ∈ P := by
        rw [hP]
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hp' : (⟨b, CoxeterSystem.geometricRepresentation cs u' (xv χ b)⟩ : CPFVtx B) ∈ P' := by
        rw [hP']
        exact Finset.mem_image.mpr ⟨b, hb', rfl⟩
      have hh := (hMIX haPos hbPos u u').mp (hadj _ hp _ hp')
      simpa only [if_neg hgap, pow_zero, Glue.geometricRepresentation_one_apply] using hh
    have heq (i : B) :
        (CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot i)) =
          CoxeterSystem.geometricRepresentation cs v (xv χ (-simpleRoot i))) ∧
        (CoxeterSystem.geometricRepresentation cs u' (xv χ (-simpleRoot i)) =
          CoxeterSystem.geometricRepresentation cs v (xv χ (-simpleRoot i))) := by
      have hl := level_simple cs hirr χ hLEV i
      cases hi : χ.colour i with
      | false =>
        let b := if e₂ i then simpleRoot i else -simpleRoot i
        have hbf : b ∈ f' := by
          rw [he₂]
          simpa only [hi, ite_true] using star_choice_mem cs χ e₂ false i
        have hgap : ¬levIdx χ b + 2 ≤ levIdx χ (-simpleRoot i) := by
          rw [hl.2, hi]
          simp
        have hline : -simpleRoot i = b ∨ -simpleRoot i = -b := by
          cases hh : e₂ i <;> simp [b, hh]
        have hsame := (same_line_action cs χ (-simpleRoot i) b u u' hline
          (hjoint _ _ (hw i hi).1 hbf hgap)).1
        exact ⟨(hw i hi).2, hsame.symm.trans (hw i hi).2⟩
      | true =>
        let a := if e₁ i then simpleRoot i else -simpleRoot i
        have haf : a ∈ f := by
          rw [he₁]
          simpa only [hi, ite_true] using star_choice_mem cs χ e₁ true i
        have hgap : ¬levIdx χ (-simpleRoot i) + 2 ≤ levIdx χ a := by
          cases hh : e₁ i <;> simp [a, hh, hl.1, hl.2, hi]
        have hline : a = -simpleRoot i ∨ a = -(-simpleRoot i) := by
          cases hh : e₁ i <;> simp [a, hh]
        have hsame := (same_line_action cs χ a (-simpleRoot i) u u' hline
          (hjoint _ _ haf (hb i hi).1 hgap)).2
        exact ⟨hsame.trans (hb i hi).2, (hb i hi).2⟩
    have hu : u = v := action_eq_on_xv cs χ u v (fun i => (heq i).1)
    have hu' : u' = v := action_eq_on_xv cs χ u' v (fun i => (heq i).2)
    let e : B → Bool := fun i => if χ.colour i then e₁ i else e₂ i
    have hc₁ : starCluster χ e true = starCluster χ e₁ true :=
      starCluster_congr cs χ e e₁ true (by intro i hi; simp [e, hi])
    have hc₂ : starCluster χ e false = starCluster χ e₂ false :=
      starCluster_congr cs χ e e₂ false (by intro i hi; simp [e, hi])
    refine ⟨e, ?_⟩
    rw [hP, hP', hu, hu', he₁, he₂]
    simp only [starFacet, hc₁, hc₂, Finset.image_image, Function.comp_def, v]
  · rintro ⟨e, rfl⟩
    exact ⟨starFacet_mem cs hirr χ hω k hLEV hBLACK hWHITE hMIX g e,
      starBase_subset cs χ g e⟩

end Theorems

end HXT45
