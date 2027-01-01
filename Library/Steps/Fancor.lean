/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrad
public import Library.Steps.Viii1step
public import Library.Steps.Fanex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANCOR

open F1 F16 F74 FANPOLY VIII1STEP

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- Each finite Coxeter system with the Coxeter matrix `M` has exactly `N` reflections. -/
def Refl {B : Type} (M : CoxeterMatrix B) (N : ℕ) : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W), Nat.card {t : W // cs.IsReflection t} = N

/-- for either colouring each convex function that is linear on each cone is linear, no strictly convex function
is linear on each cone, and the fan is neither the fan of the faces nor the normal fan of a convex polytope.

Source: geometry paper, Theorem 4.1, for the parameter m = 1.

Hand proof: This is an application of one theorem of this library. That theorem says: if n >= 3 and W has more than 10 reflections, then for each
colouring, each choice of the weights and each decoration, a convex function that is linear on each cone of the doubled cluster fan is linear. As a
linear function is not strictly convex, there is no strictly convex function of this kind. The face fan or the normal fan of a polytope would give
such a function. So the fan is neither of the two.

Fidelity: Only m = 1 is here; m >= 2 is a separate theorem. The condition is "more than 10 reflections" and not a condition on h; the number of
reflections is n h/2. Stated for all colourings, weights and decorations. -/
def CRITERION : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B), IsIrreducible M → 3 ≤ Fintype.card B →
    (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W), 10 < Nat.card {t : W // cs.IsReflection t}) → VIII93U.RigidFan M

/-- they have `15`, `15`, `16`, `12` and `24` reflections, and their doubled cluster fans are rigid.

Source: not printed in the present papers; two numbered statements of an earlier version, and a step towards Theorem 4.1 of the geometry paper.

Hand proof: The number of reflections is n h/2. This gives 3*10/2 = 15 for H3, 5*6/2 = 15 for A5, 4*8/2 = 16 for B4, 4*6/2 = 12 for D4 and 4*12/2 = 24
for F4. All five diagrams are connected, n >= 3, and all numbers are larger than 10. So the criterion above applies to each of them.

Fidelity: The statement is an instance of the criterion for five Coxeter matrices, together with the number of reflections of each. The parameter is m
= 1. -/
def TYPES : Prop :=
  (Refl CoxeterMatrix.H₃ 15 ∧ VIII93U.RigidFan CoxeterMatrix.H₃) ∧ (Refl (CoxeterMatrix.A 5) 15 ∧ VIII93U.RigidFan (CoxeterMatrix.A 5)) ∧
    (Refl (CoxeterMatrix.B 4) 16 ∧ VIII93U.RigidFan (CoxeterMatrix.B 4)) ∧ (Refl FANPOLY.D4 12 ∧ VIII93U.RigidFan FANPOLY.D4) ∧
    (Refl CoxeterMatrix.F₄ 24 ∧ VIII93U.RigidFan CoxeterMatrix.F₄)

/-- a maximal proper face. -/
def IsFacetP {U : Type} [AddCommGroup U] [Module ℝ U] (P F : Set U) : Prop :=
  (IsFaceP P F ∧ F ≠ P) ∧ ∀ F', IsFaceP P F' → F' ≠ P → F ⊆ F' → F = F'

/-- `P` is the convex hull of the vectors `ρ₁(v)`, `ρ₂(v)` of all vertices `v` of `CPF(W)`.
The order of the Coxeter element is `h`, and `P` has dimension 4. The vertices (extreme points) of `P` are the vectors `ρ_ν(v)`, and there are `2h(h+2)` of them. `P` has `2h(h+2)^2`
facets. The facets are the proper faces of dimension 3. `F ↦` the cone over `F` is a bijection from the facets of `P` to the maximal cones of the doubled cluster fan. -/
def POLYTOPE : Prop :=
  ∀ h : ℕ, 3 ≤ h → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (h - 2)) W) (χ : Bicolouring cs) (ω : Fin 2 → Fin 2 →₀ ℝ),
    IsFundamentalWeights (CoxeterMatrix.I (h - 2)) ω → ∀ k, IsDecoration cs χ k → ∀ P, P = convexHull ℝ (raysP cs χ k) →
      χ.order = h ∧ Module.finrank ℝ (vectorSpan ℝ P) = 4 ∧
      (P.extremePoints ℝ = raysP cs χ k ∧ (P.extremePoints ℝ).ncard = 2 * h * (h + 2)) ∧
      {F | IsFacetP P F}.ncard = 2 * h * (h + 2) ^ 2 ∧
      (∀ F, IsFacetP P F ↔ (IsFaceP P F ∧ F ≠ P) ∧ Module.finrank ℝ (vectorSpan ℝ F) = 3) ∧
      Set.BijOn coneOver {F | IsFacetP P F} {K | ∃ c ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) c}

def UNIT_FANCOR : Prop := CRITERION ∧ TYPES ∧ POLYTOPE

end FANCOR

namespace FANCOR

open F1 F16 F74 FANPOLY VIII1STEP

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-! ## Part 1. The criterion and the five types -/

theorem criterion : CRITERION := by
  intro B _ _ M hM h3 h10 W _ _ cs χ ω hω k hk
  obtain ⟨⟨N, hN, -⟩, h⟩ := FANRAD.unitProof_FANRAD B W M cs hM h3 (h10 W cs) χ ω hω
  exact (h N hN).2 k hk

/-- twice the number of the reflections is `n h`; a colouring and the weights exist -/
theorem refl_of {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (hM : IsIrreducible M) {h N : ℕ} (hN : Fintype.card B * h = 2 * N)
    (ho : ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → χ.order = h) : Refl M N := by
  intro W _ _ cs
  obtain ⟨χ, ω, -, -, hω, -, -⟩ := FANRHO.data_exist B W M cs hM
  have h1 := FANRAD.refl_count cs χ hM
  rw [ho W cs χ ω hω, hN] at h1
  omega

theorem type_of {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (hM : IsIrreducible M) (h3 : 3 ≤ Fintype.card B) {N : ℕ} (hN : 10 < N) (h : Refl M N) :
    Refl M N ∧ VIII93U.RigidFan M :=
  ⟨h, criterion B M hM h3 fun W _ _ cs => by rw [h W cs]; exact hN⟩

theorem types : TYPES := by
  refine ⟨type_of FANPOLY.TH3.irr (by simp) (by norm_num) (refl_of (h := 10) FANPOLY.TH3.irr (by simp) fun W _ _ cs χ ω hω => FANPOLY.TH3.order cs χ hω),
    type_of (VIII93U.TA.irr le_rfl) (by simp) (by norm_num) (refl_of (h := 6) (VIII93U.TA.irr le_rfl) (by simp) fun W _ _ cs χ ω hω => VIII93U.TA.order cs χ le_rfl),
    type_of (VIII93U.TB.irr le_rfl) (by simp) (by norm_num) (refl_of (h := 8) (VIII93U.TB.irr le_rfl) (by simp) fun W _ _ cs χ ω hω => VIII93U.TB.order cs χ le_rfl),
    type_of FANPOLY.TD4.irr (by simp) (by norm_num) (refl_of (h := 6) FANPOLY.TD4.irr (by simp) fun W _ _ cs χ ω hω => FANPOLY.TD4.order cs χ hω),
    type_of VIII93U.TF.irr (by simp) (by norm_num) (refl_of (h := 12) VIII93U.TF.irr (by simp) fun W _ _ cs χ ω hω => VIII93U.TF.order cs χ)⟩

/-! ## Part 2. The proper faces of `{f ≤ 1}` and the cones of the fan -/

section Fan
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U} {Φ : Finset (Finset ι)}
variable {f : U → ℝ} (hF : IsCompleteFan ⊤ ρ Φ) (hlin : ∀ c ∈ Φ, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf ρ c, f z = L z) (hsub : ∀ z z', f (z + z') ≤ f z + f z')
  (h1 : ∀ a, {a} ∈ Φ → f (ρ a) = 1)

include hF hlin hsub h1

omit hsub in
theorem f_zero : f 0 = 0 := by
  have := f_smul hF hlin h1 0 le_rfl
  rwa [zero_mul, smul_zero] at this

/-- on a proper face the function `f` is one -/
theorem face_one {F : Set U} (h : IsFaceP {z | f z ≤ 1} F) (hne : F ≠ {z | f z ≤ 1}) {p : U} (hp : p ∈ F) : f p = 1 := by
  obtain ⟨L, c, hL, rfl⟩ := h
  obtain ⟨hp1, hp2⟩ := hp
  refine le_antisymm hp1 ?_
  by_contra hlt
  push Not at hlt
  have key : ∀ v, L v ≤ 0 := by
    intro v
    have h0 := f_pos hF hlin h1 v
    have hε : 0 < (1 - f p) / (f v + 1) := div_pos (by linarith) (by linarith)
    have h2 := hL (p + ((1 - f p) / (f v + 1)) • v) (by
      show f _ ≤ 1
      have h3 := hsub p (((1 - f p) / (f v + 1)) • v)
      rw [f_smul hF hlin h1 v hε.le] at h3
      have h4 : (1 - f p) / (f v + 1) * f v ≤ 1 - f p := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith)
    rw [map_add, map_smul, smul_eq_mul, hp2] at h2
    by_contra h5
    push Not at h5
    have := mul_pos hε h5
    linarith
  have h0 : ∀ v, L v = 0 := fun v => le_antisymm (key v) (by have := key (-v); rw [map_neg] at this; linarith)
  refine hne ?_
  ext z
  exact ⟨fun hz => hz.1, fun hz => ⟨hz, by rw [h0, ← hp2, h0]⟩⟩

theorem face_sub {F F' : Set U} (h : IsFaceP {z | f z ≤ 1} F) (hne : F ≠ {z | f z ≤ 1}) (h' : IsFaceP {z | f z ≤ 1} F') (hne' : F' ≠ {z | f z ≤ 1})
    (hs : coneOver F ⊆ coneOver F') : F ⊆ F' := by
  intro p hp
  have e := face_one hF hlin hsub h1 h hne hp
  rcases hs (Or.inr ⟨1, zero_le_one, p, hp, (one_smul _ _).symm⟩) with h0 | ⟨t, ht, q, hq, h0⟩
  · rw [h0, f_zero hF hlin h1] at e; exact absurd e zero_ne_one
  · have e' := face_one hF hlin hsub h1 h' hne' hq
    rw [h0, f_smul hF hlin h1 q ht, e', mul_one] at e
    rw [h0, e, one_smul]; exact hq

omit hF hlin hsub h1 in
theorem over_mono {F F' : Set U} (hs : F ⊆ F') : coneOver F ⊆ coneOver F' := by
  rintro z (h | ⟨t, ht, p, hp, h⟩)
  · exact Or.inl h
  · exact Or.inr ⟨t, ht, p, hs hp, h⟩

omit hlin hsub h1 in
theorem cone_sub {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) (h : coneOf ρ c ⊆ coneOf ρ c') : c ⊆ c' := fun _ ha =>
  FANCOUNT.face_of_ray hF (vtx_of hF hc ha) hc' (h (ray_mem ha))

/-- the points of the face over the cone of `c` -/
theorem face_rays {F : Set U} (h : IsFaceP {z | f z ≤ 1} F) (hne : F ≠ {z | f z ≤ 1}) {c : Finset ι} (hc : c ∈ Φ) (e : coneOver F = coneOf ρ c) :
    vectorSpan ℝ F = vectorSpan ℝ (Set.range fun a : c => ρ (a : ι)) := by
  refine le_antisymm ?_ (vectorSpan_mono ℝ ?_)
  · rw [← direction_affineSpan ℝ (Set.range fun a : c => ρ (a : ι)), AffineSubspace.direction_eq_vectorSpan]
    refine vectorSpan_mono ℝ fun p hp => convexHull_subset_affineSpan _ ?_
    have e1 := face_one hF hlin hsub h1 h hne hp
    have h2 : p ∈ coneOf ρ c := e ▸ Or.inr ⟨1, zero_le_one, p, hp, (one_smul _ _).symm⟩
    obtain ⟨l, hl, rfl⟩ := h2
    rw [f_sum hF hlin h1 hc hl] at e1
    exact (convex_convexHull ℝ _).sum_mem hl e1 fun a ha => subset_convexHull ℝ _ ⟨⟨a, ha⟩, rfl⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    have h2 : ρ a ∈ coneOver F := e ▸ ray_mem ha
    have h3 := h1 a (vtx_of hF hc ha)
    rcases h2 with h0 | ⟨t, ht, q, hq, h0⟩
    · rw [h0, f_zero hF hlin h1] at h3; exact absurd h3 zero_ne_one
    · rw [h0, f_smul hF hlin h1 q ht, face_one hF hlin hsub h1 h hne hq, mul_one] at h3
      show ρ a ∈ F
      rw [h0, h3, one_smul]; exact hq

/-- the dimension of the face over the cone of `c` -/
theorem face_dim {F : Set U} (h : IsFaceP {z | f z ≤ 1} F) (hne : F ≠ {z | f z ≤ 1}) {c : Finset ι} (hc : c ∈ Φ) (e : coneOver F = coneOf ρ c) (n : ℕ) (hn : 0 < n) :
    Module.finrank ℝ (vectorSpan ℝ F) = n ↔ c.card = n + 1 := by
  rw [face_rays hF hlin hsub h1 h hne hc e]
  rcases c.eq_empty_or_nonempty with rfl | hne'
  · have : (Set.range fun a : (∅ : Finset ι) => ρ (a : ι)) = ∅ := Set.range_eq_empty _
    rw [this, vectorSpan_empty, finrank_bot, Finset.card_empty]
    omega
  · have hp := hne'.card_pos
    rw [((hF.2.2.1 c hc).affineIndependent ℝ).finrank_vectorSpan (n := c.card - 1) (by rw [Fintype.card_coe]; omega)]
    omega

end Fan

/-- the facets of `P = {f ≤ 1}` and the maximal cones -/
theorem facet_bij {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U} {Φ : Finset (Finset ι)} {f : U → ℝ} (hF : IsCompleteFan ⊤ ρ Φ)
    (hlin : ∀ c ∈ Φ, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf ρ c, f z = L z) (hsub : ∀ z z', f (z + z') ≤ f z + f z') (h1 : ∀ a, {a} ∈ Φ → f (ρ a) = 1)
    (hcones : {K | ∃ c ∈ Φ, K = coneOf ρ c} = {K | ∃ F, IsFaceP {z | f z ≤ 1} F ∧ F ≠ {z | f z ≤ 1} ∧ K = coneOver F}) :
    Set.BijOn coneOver {F | IsFacetP {z | f z ≤ 1} F} {K | ∃ c ∈ facets Φ, K = coneOf ρ c} := by
  have up : ∀ F, IsFaceP {z | f z ≤ 1} F → F ≠ {z | f z ≤ 1} → ∃ c ∈ Φ, coneOver F = coneOf ρ c := fun F h hne => by
    have : coneOver F ∈ {K | ∃ c ∈ Φ, K = coneOf ρ c} := by rw [hcones]; exact ⟨F, h, hne, rfl⟩
    exact this
  have dn : ∀ c ∈ Φ, ∃ F, IsFaceP {z | f z ≤ 1} F ∧ F ≠ {z | f z ≤ 1} ∧ coneOf ρ c = coneOver F := fun c hc => by
    have : coneOf ρ c ∈ {K | ∃ F, IsFaceP {z | f z ≤ 1} F ∧ F ≠ {z | f z ≤ 1} ∧ K = coneOver F} := by rw [← hcones]; exact ⟨c, hc, rfl⟩
    exact this
  refine ⟨?_, ?_, ?_⟩
  · rintro F ⟨⟨h, hne⟩, hmax⟩
    obtain ⟨c, hc, e⟩ := up F h hne
    refine ⟨c, Finset.mem_filter.2 ⟨hc, fun c' hc' hcc => ?_⟩, e⟩
    obtain ⟨F', h', hne', e'⟩ := dn c' hc'
    have h2 : coneOver F ⊆ coneOver F' := by
      rw [e, ← e']
      rintro z ⟨l, hl, rfl⟩
      refine ⟨fun a => if a ∈ c then l a else 0, fun a _ => by dsimp only; split_ifs with h; exacts [hl a h, le_rfl], ?_⟩
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hcc]
    have h3 := hmax F' h' hne' (face_sub hF hlin hsub h1 h hne h' hne' h2)
    subst h3
    exact FANCOUNT.cone_inj hF hc hc' (e.symm.trans e'.symm)
  · rintro F ⟨⟨h, hne⟩, -⟩ F' ⟨⟨h', hne'⟩, -⟩ e
    exact Set.Subset.antisymm (face_sub hF hlin hsub h1 h hne h' hne' e.le) (face_sub hF hlin hsub h1 h' hne' h hne e.ge)
  · rintro K ⟨c, hc, rfl⟩
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    obtain ⟨F, h, hne, e⟩ := dn c hc1
    refine ⟨F, ⟨⟨h, hne⟩, fun F' h' hne' hs => ?_⟩, e.symm⟩
    obtain ⟨c', hc', e'⟩ := up F' h' hne'
    have h2 : c ⊆ c' := cone_sub hF hc1 hc' (by rw [e, ← e']; exact over_mono hs)
    have h3 := hc2 c' hc' h2
    subst h3
    exact Set.Subset.antisymm hs (face_sub hF hlin hsub h1 h' hne' h hne (by rw [e', e]))

/-! ## Part 3. The polytope of type `I_2(h)` -/

theorem polytope : POLYTOPE := by
  classical
  intro h hh W _ _ cs χ ω hω k hk P hP
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨Fr⟩ := P6DIHBR.exists_frame hh cs χ
  have hM : IsIrreducible (CoxeterMatrix.I (h - 2)) := P6DIHBR.irr Fr
  obtain ⟨⟨-, ho, -, -⟩, ⟨n0, -⟩, -, -, -, n3⟩ := FANEX.rank2 h hh W cs χ ω hω k hk
  obtain ⟨hF, ⟨hpure, -⟩, -, ⟨hV, hdiff⟩, -⟩ := (FANCOUNT.unitProof_FANCOUNT (Fin 2) W _ cs hM χ).2 ω hω k hk
  obtain ⟨⟨f, f1, f2, f3, f4⟩, h2, h3, -⟩ := l92 cs χ hM (by simp) hω hk
  rw [← hP] at f4 h2 h3
  have hlin : ∀ c ∈ Xi cs χ ω k, ∃ L : ((Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z ∈ coneOf (xiRay χ k) c, f z = L z := fun c hc => f1 _ ⟨c, hc, rfl⟩
  have hone : ∀ a, {a} ∈ Xi cs χ ω k → f (xiRay χ k a) = 1 := fun a ha => f3 _ ⟨a.half, a.vtx, xi_vtx ha, rfl⟩
  have hcones : {K | ∃ c ∈ Xi cs χ ω k, K = coneOf (xiRay χ k) c} = {K | ∃ F, IsFaceP {z | f z ≤ 1} F ∧ F ≠ {z | f z ≤ 1} ∧ K = coneOver F} := by
    rw [← f4]; exact h2
  have hB := facet_bij hF hlin f2.1 hone hcones
  have hp4 : ∀ c ∈ facets (Xi cs χ ω k), c.card = 3 + 1 := fun c hc => by rw [hpure c hc]; simp
  have hcov := FANEX.cover cs χ ω k
  have hcard : (facets (Xi cs χ ω k)).card = 2 * h * (h + 2) ^ 2 := by
    rw [← FANEX.top_faces (N := 3) hp4 hcov]; exact n3
  have hdim : ∀ F, IsFacetP P F ↔ (IsFaceP P F ∧ F ≠ P) ∧ Module.finrank ℝ (vectorSpan ℝ F) = 3 := by
    intro F
    rw [f4]
    constructor
    · intro hf
      refine ⟨hf.1, ?_⟩
      obtain ⟨c, hc, e⟩ := hB.mapsTo hf
      exact (face_dim hF hlin f2.1 hone hf.1.1 hf.1.2 (Finset.mem_filter.1 hc).1 e 3 (by norm_num)).2 (hp4 c hc)
    · rintro ⟨⟨h5, h6⟩, h7⟩
      refine ⟨⟨h5, h6⟩, fun F' h5' h6' hs => ?_⟩
      have up : ∀ F, IsFaceP {z | f z ≤ 1} F → F ≠ {z | f z ≤ 1} → ∃ c ∈ Xi cs χ ω k, coneOver F = coneOf (xiRay χ k) c := fun F h hne => by
        have : coneOver F ∈ {K | ∃ c ∈ Xi cs χ ω k, K = coneOf (xiRay χ k) c} := by rw [hcones]; exact ⟨F, h, hne, rfl⟩
        exact this
      obtain ⟨c, hc, e⟩ := up F h5 h6
      obtain ⟨c', hc', e'⟩ := up F' h5' h6'
      have h8 := (face_dim hF hlin f2.1 hone h5 h6 hc e 3 (by norm_num)).1 h7
      have h9 : c ⊆ c' := cone_sub hF hc hc' (by rw [← e, ← e']; exact over_mono hs)
      obtain ⟨d, hd, hcd⟩ := hcov c' hc'
      have h10 : c = c' := Finset.eq_of_subset_of_card_le h9 (by rw [h8, ← hp4 d hd]; exact Finset.card_le_card hcd)
      subst h10
      exact Set.Subset.antisymm hs (face_sub hF hlin f2.1 hone h5' h6' h5 h6 (by rw [e, e']))
  refine ⟨ho, ?_, ⟨h3, ?_⟩, ?_, hdim, f4 ▸ hB⟩
  · -- the dimension of `P`
    have h0 : (0 : (Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)) ∈ P := by rw [f4]; show f 0 ≤ 1; rw [f_zero hF hlin hone]; exact zero_le_one
    have ht : vectorSpan ℝ P = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      obtain ⟨c, hc, l, -, rfl⟩ := hF.2.2.2.2 z trivial
      refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
      have h5 : xiRay χ k a ∈ P := by rw [f4]; exact (hone a (vtx_of hF hc ha)).le
      have := vsub_mem_vectorSpan ℝ h5 h0
      rwa [vsub_eq_sub, sub_zero] at this
    rw [ht, finrank_top, Module.finrank_prod, Module.finrank_finsupp_self]; simp
  · -- the number of the vertices
    rw [h3]
    have e : raysP cs χ k = (fun p : Bool × CPFVtx (Fin 2) => xiRay χ k ⟨p.1, p.2⟩) '' ((Finset.univ ×ˢ verts (cpf cs χ) : Finset (Bool × CPFVtx (Fin 2))) : Set (Bool × CPFVtx (Fin 2))) := by
      ext z
      constructor
      · rintro ⟨b, v, hv, rfl⟩; exact ⟨(b, v), Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, hv⟩), rfl⟩
      · rintro ⟨⟨b, v⟩, hv, rfl⟩; exact ⟨b, v, (Finset.mem_product.1 (Finset.mem_coe.1 hv)).2, rfl⟩
    have hverts : (verts (cpf cs χ)).card = h * (h + 2) := by
      rw [← n0]
      refine Finset.card_bij (fun v _ => {v}) (fun v hv => ?_) (fun v _ v' _ h => Finset.singleton_injective h) fun s hs => ?_
      · exact Finset.mem_filter.2 ⟨(F18.JoinApi.mem_verts_iff _ v).1 hv, by simp⟩
      · obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (by omega : s.card = 1)
        exact ⟨v, (F18.JoinApi.mem_verts_iff _ v).2 hs1, rfl⟩
    rw [e, Set.InjOn.ncard_image ?_, Set.ncard_coe_finset, Finset.card_product, hverts, Finset.card_univ, Fintype.card_bool]
    · ring
    · rintro ⟨b, v⟩ hv ⟨b', v'⟩ hv' heq
      by_contra hne
      refine hdiff ⟨b, v⟩ ⟨b', v'⟩ (Finset.mem_product.1 (Finset.mem_coe.1 hv)).2 (Finset.mem_product.1 (Finset.mem_coe.1 hv')).2 (fun h' => hne ?_) 1 one_pos ?_
      · obtain ⟨h5, h6⟩ := XiVtx.mk.inj h'
        exact Prod.ext h5 h6
      · rw [one_smul]; exact heq
  · -- the number of the facets
    rw [f4, hB.ncard_eq]
    have e : {K | ∃ c ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) c} = coneOf (xiRay χ k) '' (facets (Xi cs χ ω k) : Set (Finset (XiVtx (Fin 2)))) := by
      ext K; exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
    rw [e, Set.InjOn.ncard_image ?_, Set.ncard_coe_finset, hcard]
    intro c hc c' hc' h
    exact FANCOUNT.cone_inj hF (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).1 h

theorem unitProof_FANCOR : UNIT_FANCOR := ⟨criterion, types, polytope⟩

end FANCOR
