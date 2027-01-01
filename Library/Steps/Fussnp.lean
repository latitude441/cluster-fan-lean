/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrad
public import Library.Steps.Fussfan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSNP

section Statement
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-! ### Functions and polytopes on a fan -/

section Fans
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*}

/-- `f` is linear on each cone of the fan with the rays `r a` and the ray sets `c ∈ Φ`. -/
def LinearOnFan (r : ι → U) (Φ : Finset (Finset ι)) (f : U → ℝ) : Prop :=
  ∀ c ∈ Φ, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf r c, f z = L z

/-- `f` is strictly convex on the fan: `f (z + z') ≤ f z + f z'`, with equality only if `z` and `z'` lie in a common cone of the fan. -/
def StrictlyConvexOnFan (r : ι → U) (Φ : Finset (Finset ι)) (f : U → ℝ) : Prop :=
  (∀ z z', f (z + z') ≤ f z + f z') ∧ ∀ z z', f (z + z') = f z + f z' → ∃ c ∈ Φ, z ∈ coneOf r c ∧ z' ∈ coneOf r c

/-- The maximal cones of the fan are the cones over the faces of `P`: for each maximal cone there is a linear function `L` with `L ≤ 1` on `P` such that the cone
consists of the nonnegative multiples of the points `p` of `P` with `L p = 1`. (For a convex polytope with `0` in its interior: the fan is the fan of the faces.) -/
def IsFaceFan [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) (P : Set U) : Prop :=
  ∀ c ∈ facets Φ, ∃ L : U →ₗ[ℝ] ℝ, (∀ p ∈ P, L p ≤ 1) ∧ coneOf r c = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p}

/-- The fan is the normal fan of the set `P` of linear functions: each maximal cone is the set of the vectors `z` at which some `p ∈ P` has the largest value of
all elements of `P`. (For a convex polytope `P` in the dual space: the fan is the normal fan.) -/
def IsNormalFan [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) (P : Set (U →ₗ[ℝ] ℝ)) : Prop :=
  ∀ c ∈ facets Φ, ∃ p ∈ P, coneOf r c = {z | ∀ q ∈ P, q z ≤ p z}

/-- **The fan with the rays `r a` and the ray sets `Φ` is rigid and not polytopal**: each convex function on the space that is linear on each cone of the fan is linear; no strictly convex function
is linear on the cones; the fan is not the fan of the faces of a set `P`, and it is not the normal fan of a set `P` of linear functions. -/
def NotPolytopal [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  (∀ f : U → ℝ, LinearOnFan r Φ f → ConvexOn ℝ Set.univ f → ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
    (¬ ∃ f, LinearOnFan r Φ f ∧ StrictlyConvexOnFan r Φ f) ∧ (¬ ∃ P, IsFaceFan r Φ P) ∧ ¬ ∃ P, IsNormalFan r Φ P

end Fans

/-! ### The fan `X(W, m)` -/

/-- The rays of `X(W, m)` in `V ⊕ iV = V × V`: -/
noncomputable def rays {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : Cop Bool (FUSS.FussVtx B)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  FUSSRAY.ray χ m a.cp a.vx

/-- **`Φ` is the m-fold cluster fan `X(W, m)`**, given by its ray sets: (`Φ` does not depend on `vt`: The linking rule of the source is the theorem `link_rule`.) -/
def IsClusterFan {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (Φ : Finset (Finset (Cop Bool (FUSS.FussVtx B)))) : Prop :=
  ∃ vt, FUSSFAN.Mdl cs χ m vt ∧ Φ = FUSSFAN.Xi cs χ m vt

/-! ### The matrix `N(μ, φ)` -/

section Mat
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- The angle `τ_x = (t - time of x) μ + φ`. -/
noncomputable def tu (μ φ : ℝ) (t : ℕ) (x : ℕ × B) : ℝ := ((t : ℝ) - x.1) * μ + φ

/-- The entry `N_ij` for the angles `μ`, `φ`, from the carrier `X`, `b` of the node `i` at the time `t`:
`[j joined to i] (cos μ Γ_ij - sin μ ∑_(x in X) b_x cot(τ_x) ⟨d_(t,j), l_x⟩) + ∑_(x in X, x = (., j)) sin μ b_x / sin(τ_x)`, with `Γ_ij = -2 ⟪simpleRoot i, simpleRoot j⟫`. -/
noncomputable def entM (μ φ : ℝ) (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ℝ :=
  (if i ≠ j ∧ M i j ≠ 2 then
      Real.cos μ * -(2 * ⟪simpleRoot i, simpleRoot j⟫) - Real.sin μ * ∑ x ∈ X, b x * Real.cot (tu μ φ t x) * ⟪rt cs χ (t, j), lv cs χ ω x⟫
    else 0) +
    ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (tu μ φ t x)

/-- **`N` is the matrix `N(μ, φ)`**: -/
def IsAngleMatrix (μ φ : ℝ) (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) : Prop :=
  ∀ (i : B) (t : ℕ), χ.order ≤ t → bit χ i ≠ t % 2 → ∃ X b, CarrierAt cs χ ω t i X b ∧ ∀ j, N i j = entM cs χ μ φ ω t X b i j

end Mat

/--
(1) for all real `μ`, `φ` with `h μ + 2 φ = π` and `0 < 2 φ ≤ μ` there is exactly one matrix `N(μ, φ)`; **if the rank is at least `3` and `h > 4`, its spectral radius is greater than `2`**;
(2) for each `m ≥ 2` there is exactly one fan `X(W, m)`; it is a complete simplicial fan on the rays of two copies of `CPF^(m)(W)`, and `W`, the rotation `R`, the complex conjugation and `exp(πi/L)` keep it;
(3) if the spectral radius of `N(mπ/L, π/L)` is greater than `2`, then `X(W, m)` is rigid and not polytopal;
(4) **if the rank is at least `3` and `h > 4`, then for each `m ≥ 2` the fan `X(W, m)` is rigid and not polytopal**: each convex function that is linear on each cone is linear, no strictly convex function is linear
on the cones, and the fan is neither the fan of the faces nor the normal fan of a convex polytope.

Source. Main Theorem B and Theorem 4.1 of the paper on the geometry of the doubled cluster fan, for m >= 2.

Hand proof. Let L = mh + 2, mu = m pi/L and phi = pi/L. For each node i there is one linear relation between rays of
neighbouring cones, and it defines the row i of a matrix N(mu, phi) with entries >= 0 that are positive on the edges
of the diagram; the matrix is unique. (Criterion) If the rank is at least 3 and h > 4, there is a vector y >= 0, y not
0, with 2 y <= N y in each coordinate and strict in one coordinate: for a path it is given by explicit sines, and for
a diagram with a node of high degree or a large label it is given on the arms from that node. N is irreducible, so its
spectral radius is greater than 2. (Convex functions) Let f be a convex function on the complexification of V that is
linear on each cone of the fan. Average f over the finite group generated by W and exp(i pi/L), which keeps the fan;
call the average F. It is invariant, and it is convex and linear on cones. F(0) = 0, and 2 F(0) <= F(z) + F(-z) with
F(-z) = F(z) gives F >= 0. The relation of row i and convexity give sum_j N_ij F_j <= 2 F_i for the values F_i on the
rays. A nonnegative vector with N F <= 2 F must be 0 when the spectral radius is greater than 2. So F = 0. Now f(z) +
f(-z) >= 0 for each z, and the average of f is 0; so f(z) + f(-z) = 0. A convex function that is linear on cones,
subadditive and odd is additive, hence linear. (Consequences) So no function that is linear on the cones is strictly
convex: f(z) + f(-z) = f(0) would then put z and -z in one cone. The face fan of a polytope with 0 inside and the
normal fan of a polytope each give a convex function that is linear on cones and separates the cones; so the fan is
neither of them.

Fidelity. Only m >= 2; the case m = 1 is another theorem. The claims on face fans and normal fans are stated for
arbitrary sets in place of polytopes, which is stronger. The criterion with the spectral radius is part of the
statement; for rank less than 3 or h <= 4 only this criterion is stated. The statement also gives that the fan exists,
is unique and has the symmetries.
-/
def UNIT_FUSSNP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ μ φ : ℝ, 0 < φ → 2 * φ ≤ μ → (χ.order : ℝ) * μ + 2 * φ = Real.pi →
      (∃! N : Matrix B B ℝ, IsAngleMatrix cs χ μ φ ω N) ∧
      (3 ≤ Fintype.card B → 4 < χ.order → ∀ N : Matrix B B ℝ, IsAngleMatrix cs χ μ φ ω N → 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)))) ∧
    ∀ m : ℕ, 2 ≤ m → (∃! Φ, IsClusterFan cs χ m Φ) ∧ ∀ Φ, IsClusterFan cs χ m Φ →
      (FUSSRED.IsFussFan cs χ m Φ ∧ FUSSRED.ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (FUSSA1.zt χ m) ∈ Φ) ∧
      (∀ (ω : B → B →₀ ℝ) (N : Matrix B B ℝ), IsFundamentalWeights M ω → IsAngleMatrix cs χ (m * Real.pi / (m * χ.order + 2)) (Real.pi / (m * χ.order + 2)) ω N →
        2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) → NotPolytopal (rays χ m) Φ) ∧
      (3 ≤ Fintype.card B → 4 < χ.order → NotPolytopal (rays χ m) Φ)

end Statement

/-! ## Part 0. Convex functions on a complete fan with a finite group -/

section Part0
open F1 F16 F74

/-! ## Piecewise linear functions on a fan: definitions and general lemmas -/

section Gen
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)}

theorem cone_sum {c : Finset ι} {α : Type*} (S : Finset α) (l : α → ℝ) (v : α → U) (hl : ∀ y ∈ S, 0 ≤ l y) (hv : ∀ y ∈ S, v y ∈ coneOf r c) :
    ∑ y ∈ S, l y • v y ∈ coneOf r c := by
  classical
  choose! g hg0 hg using hv
  refine ⟨fun a => ∑ y ∈ S, l y * g y a, fun a ha => Finset.sum_nonneg fun y hy => mul_nonneg (hl y hy) (hg0 y hy a ha), ?_⟩
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  conv_lhs => rw [hg y hy, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]

theorem cone_ray {c : Finset ι} {a : ι} (ha : a ∈ c) : r a ∈ coneOf r c := by
  classical
  refine ⟨fun x => if x = a then 1 else 0, fun x _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ha]

theorem cone_mono {c c' : Finset ι} (h : c ⊆ c') {z : U} (hz : z ∈ coneOf r c) : z ∈ coneOf r c' := by
  obtain ⟨l, hl, e⟩ := hz
  rw [e]
  exact cone_sum c l r hl fun a ha => cone_ray (h ha)

theorem facet_over {c : Finset ι} (hc : c ∈ Φ) : ∃ f ∈ facets Φ, c ⊆ f := by
  obtain ⟨f, hf, hm⟩ := (Φ.filter (c ⊆ ·)).exists_max_image Finset.card ⟨c, Finset.mem_filter.2 ⟨hc, subset_rfl⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
  refine ⟨f, F1.Glue.mem_facets_iff.2 ⟨h1, fun t ht hs => ?_⟩, h2⟩
  exact Finset.eq_of_subset_of_card_le hs (hm t (Finset.mem_filter.2 ⟨ht, h2.trans hs⟩))

theorem facet_mem {c : Finset ι} (hc : c ∈ facets Φ) : c ∈ Φ := (F1.Glue.mem_facets_iff.1 hc).1

/-- a convex function has, at a nonnegative combination of vectors of one cone, the value of the linear function of the cone -/
theorem lin_comb {f : U → ℝ} (hf : LinearOnFan r Φ f) {c : Finset ι} (hc : c ∈ Φ) {α : Type*} (S : Finset α) (l : α → ℝ) (v : α → U) (hl : ∀ y ∈ S, 0 ≤ l y)
    (hv : ∀ y ∈ S, v y ∈ coneOf r c) : f (∑ y ∈ S, l y • v y) = ∑ y ∈ S, l y * f (v y) := by
  obtain ⟨L, hL⟩ := hf c hc
  rw [hL _ (cone_sum S l v hl hv), map_sum]
  exact Finset.sum_congr rfl fun y hy => by rw [map_smul, smul_eq_mul, hL _ (hv y hy)]

/-- a set of linear maps that keeps the fan, is closed under the right factors, and holds `1` and `-1` -/
structure Sym (r : ι → U) (Φ : Finset (Finset ι)) (S : Finset (U →ₗ[ℝ] U)) : Prop where
  one : LinearMap.id ∈ S
  neg : -LinearMap.id ∈ S
  mul : ∀ g ∈ S, ∀ T ∈ S, T ∘ₗ g ∈ S
  inj : ∀ g ∈ S, ∀ T ∈ S, ∀ T' ∈ S, T ∘ₗ g = T' ∘ₗ g → T = T'
  fan : ∀ g ∈ S, ∀ c ∈ Φ, ∃ c' ∈ Φ, ∀ z ∈ coneOf r c, g z ∈ coneOf r c'

/-- a convex function that is linear on the cones and has all the symmetries -/
structure Good (r : ι → U) (Φ : Finset (Finset ι)) (S : Finset (U →ₗ[ℝ] U)) (F : U → ℝ) : Prop where
  pl : LinearOnFan r Φ F
  sub : ∀ z z', F (z + z') ≤ F z + F z'
  inv : ∀ g ∈ S, ∀ z, F (g z) = F z

theorem avg_good {S : Finset (U →ₗ[ℝ] U)} (hS : Sym r Φ S) {f : U → ℝ} (hf : LinearOnFan r Φ f) (hs : ∀ z z', f (z + z') ≤ f z + f z') :
    Good r Φ S fun z => ∑ T ∈ S, f (T z) := by
  classical
  refine ⟨fun c hc => ?_, fun z z' => ?_, fun g hg z => ?_⟩
  · have h1 : ∀ T ∈ S, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf r c, f (T z) = L z := fun T hT => by
      obtain ⟨c', hc', h⟩ := hS.fan T hT c hc
      obtain ⟨L, hL⟩ := hf c' hc'
      exact ⟨L ∘ₗ T, fun z hz => hL _ (h z hz)⟩
    choose! L hL using h1
    exact ⟨∑ T ∈ S, L T, fun z hz => by rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun T hT => hL T hT z hz⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun T _ => by rw [map_add]; exact hs _ _
  · have h1 : S.image (fun T => T ∘ₗ g) = S := by
      refine Finset.eq_of_subset_of_card_le (fun T hT => ?_) ?_
      · obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
        exact hS.mul g hg T' hT'
      · rw [Finset.card_image_of_injOn fun T hT T' hT' h => hS.inj g hg T hT T' hT' h]
    conv_rhs => rw [← h1]
    rw [Finset.sum_image fun T hT T' hT' h => hS.inj g hg T hT T' hT' h]
    rfl

/-- if every symmetric convex function that is linear on the cones is zero, then every convex function that is linear on the cones is linear -/
theorem rigid_of {S : Finset (U →ₗ[ℝ] U)} (hS : Sym r Φ S) (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) (H : ∀ F, Good r Φ S F → ∀ z, F z = 0)
    {f : U → ℝ} (hf : LinearOnFan r Φ f) (hs : ∀ z z', f (z + z') ≤ f z + f z') : ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z := by
  have h0 : f 0 = 0 := by
    obtain ⟨c, hc, h⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨L, hL⟩ := hf c hc
    rw [hL 0 h, map_zero]
  have hA := H _ (avg_good hS hf hs)
  have hp : ∀ z, 0 ≤ f z + f (-z) := fun z => by have := hs z (-z); rwa [add_neg_cancel, h0] at this
  have hneg : ∀ z, f (-z) = -f z := by
    intro z
    have e1 : ∑ T ∈ S, (f (T z) + f (-T z)) = 0 := by
      have h1 := hA z
      have h2 := hA (-z)
      simp only [map_neg] at h1 h2
      rw [Finset.sum_add_distrib, h1, h2, add_zero]
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => hp _).1 e1 _ hS.one
    rw [LinearMap.id_apply] at e2; linarith
  have hadd : ∀ z z', f (z + z') = f z + f z' := fun z z' => by
    refine le_antisymm (hs z z') ?_
    have := hs (-z) (-z')
    rw [← neg_add, hneg, hneg, hneg] at this; linarith
  have hpos : ∀ (t : ℝ) z, 0 ≤ t → f (t • z) = t * f z := fun t z ht => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    have := lin_comb hf hc {()} (fun _ => t) (fun _ => z) (fun _ _ => ht) (fun _ _ => hz)
    simpa using this
  refine ⟨{ toFun := f, map_add' := hadd, map_smul' := fun t z => ?_ }, fun z => rfl⟩
  rw [RingHom.id_apply, smul_eq_mul]
  rcases le_total 0 t with h | h
  · exact hpos t z h
  · have := hpos (-t) z (by linarith)
    rw [show (-t) • z = -(t • z) from neg_smul t z, hneg] at this; linarith

theorem pointed (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) {c : Finset ι} (hc : c ∈ Φ) {z : U} (h : z ∈ coneOf r c) (h' : -z ∈ coneOf r c) : z = 0 := by
  obtain ⟨l, hl, e1⟩ := h
  obtain ⟨l', hl', e2⟩ := h'
  have e3 : ∑ a ∈ c, (l a + l' a) • r a = 0 := by
    rw [Finset.sum_congr rfl fun a _ => add_smul (l a) (l' a) (r a), Finset.sum_add_distrib, ← e1, ← e2, add_neg_cancel]
  have e4 : ∀ a ∈ c, l a = 0 := fun a ha => by
    have := ROTCM.eq_zero_of (hF.2.2.1 _ hc) e3 ha
    have := hl a ha; have := hl' a ha; linarith
  rw [e1]; exact Finset.sum_eq_zero fun a ha => by rw [e4 a ha, zero_smul]

theorem glue (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ)
    (H : ∀ f, LinearOnFan r Φ f → (∀ z z', f (z + z') ≤ f z + f z') → ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z) (L : Finset ι → U →ₗ[ℝ] ℝ)
    (hL : ∀ c ∈ facets Φ, ∀ c' ∈ facets Φ, ∀ z ∈ coneOf r c, L c' z ≤ L c z) : ∃ L0 : U →ₗ[ℝ] ℝ, ∀ c ∈ facets Φ, ∀ z ∈ coneOf r c, L c z = L0 z := by
  have hne : (facets Φ).Nonempty := by
    obtain ⟨c, hc, -⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨f, hf, -⟩ := facet_over hc
    exact ⟨f, hf⟩
  let g : U → ℝ := fun z => (facets Φ).sup' hne fun c => L c z
  have hg : ∀ c ∈ facets Φ, ∀ z ∈ coneOf r c, g z = L c z := fun c hc z hz =>
    le_antisymm (Finset.sup'_le _ _ fun c' hc' => hL c hc c' hc' z hz) (Finset.le_sup' (fun c => L c z) hc)
  obtain ⟨L0, h0⟩ := H g (by
    rintro c hc
    obtain ⟨f, hf, hcf⟩ := facet_over hc
    exact ⟨L f, fun z hz => hg f hf z (cone_mono hcf hz)⟩) (fun z z' => Finset.sup'_le _ _ fun c hc => by
      rw [map_add]; exact add_le_add (Finset.le_sup' (fun c => L c z) hc) (Finset.le_sup' (fun c => L c z') hc))
  exact ⟨L0, fun c hc z hz => by rw [← hg c hc z hz, h0]⟩

/-- on a rigid complete fan no strictly convex function is linear on the cones, and the fan is neither the fan of the faces of a set nor a normal fan -/
theorem corollaries [Nontrivial U] (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ)
    (H : ∀ f, LinearOnFan r Φ f → (∀ z z', f (z + z') ≤ f z + f z') → ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z) :
    (¬ ∃ f, LinearOnFan r Φ f ∧ StrictlyConvexOnFan r Φ f) ∧ (¬ ∃ P, IsFaceFan r Φ P) ∧ ¬ ∃ P, IsNormalFan r Φ P := by
  obtain ⟨z0, hz0⟩ := exists_ne (0 : U)
  have hcov : ∀ z, ∃ c ∈ facets Φ, z ∈ coneOf r c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨f, hf, h⟩ := facet_over hc
    exact ⟨f, hf, cone_mono h hz⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf, hs, hs'⟩
    obtain ⟨L, hL⟩ := H f hf hs
    obtain ⟨c, hc, h1, h2⟩ := hs' z0 (-z0) (by rw [hL, hL, hL, map_add])
    exact hz0 (pointed hF hc h1 h2)
  · rintro ⟨P, hP⟩
    unfold IsFaceFan at hP
    choose! L hL1 hL2 using hP
    obtain ⟨L0, h0⟩ := glue hF H L (by
      intro c hc c' hc' z hz
      rw [hL2 c hc] at hz
      obtain ⟨t, ht, p, hp, e, rfl⟩ := hz
      rw [map_smul, map_smul, e, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hL1 c' hc' p hp) ht)
    have h1 : ∀ z, 0 ≤ L0 z ∧ (L0 z = 0 → z = 0) := fun z => by
      obtain ⟨c, hc, hz⟩ := hcov z
      have h2 := h0 c hc z hz
      rw [hL2 c hc] at hz
      obtain ⟨t, ht, p, -, e, rfl⟩ := hz
      rw [map_smul, e, smul_eq_mul, mul_one] at h2
      exact ⟨by rw [← h2]; exact ht, fun h3 => by rw [h2, h3, zero_smul]⟩
    refine hz0 ((h1 z0).2 (le_antisymm ?_ (h1 z0).1))
    have := (h1 (-z0)).1
    rw [map_neg] at this; linarith
  · rintro ⟨P, hP⟩
    unfold IsNormalFan at hP
    choose! p hp1 hp2 using hP
    obtain ⟨L0, h0⟩ := glue hF H p (by
      intro c hc c' hc' z hz
      rw [hp2 c hc] at hz
      exact hz _ (hp1 c' hc'))
    have h1 : ∀ q ∈ P, ∀ z, q z ≤ L0 z := fun q hq z => by
      obtain ⟨c, hc, hz⟩ := hcov z
      rw [← h0 c hc z hz]
      rw [hp2 c hc] at hz
      exact hz q hq
    have h2 : ∀ q ∈ P, ∀ z, q z = L0 z := fun q hq z => by
      have h3 := h1 q hq (-z)
      rw [map_neg, map_neg] at h3
      linarith [h1 q hq z]
    obtain ⟨c, hc, -⟩ := hcov 0
    have h3 : ∀ z, z ∈ coneOf r c := fun z => by
      rw [hp2 c hc]
      intro q hq
      rw [h2 q hq, h2 _ (hp1 c hc)]
    exact hz0 (pointed hF (facet_mem hc) (h3 _) (h3 _))

end Gen

end Part0

/-! ## Part 1. The rows of the matrix -/

section Part1
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (Gm Gm_form Gm_symm Gm_nonneg lv_skip per_fun Arm Lk Lk_pos adj_of_Gm two_sum)

/-! ## The rows of the matrix `N(μ, φ)` -/

/-- the two angles of a matrix for the Coxeter number `h`: `h μ + 2 φ = π` -/
structure Par (h : ℕ) (μ φ : ℝ) : Prop where
  mu : 0 < μ
  ph : 0 < φ
  sum : (h : ℝ) * μ + 2 * φ = Real.pi

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- the vector `∑ b_x cot (τ_x) l_x` -/
noncomputable def wvM (μ φ : ℝ) (ω : B → B →₀ ℝ) (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) : B →₀ ℝ := ∑ x ∈ X, (b x * Real.cot (tu μ φ t x)) • lv cs χ ω x

/-- the coefficient of `l_(t,j)` in the relation of a row -/
noncomputable def pcM (μ φ : ℝ) (ω : B → B →₀ ℝ) (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : ℝ :=
  ⟪rt cs χ (s + 1, j), Real.cos μ • (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - Real.sin μ • wvM cs χ μ φ ω (s + 1) X b⟫

/-- the part of the frame of a row -/
noncomputable def zvM (μ φ : ℝ) (ω : B → B →₀ ℝ) (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i : B) : B →₀ ℝ :=
  Real.cos μ • (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - Real.sin μ • wvM cs χ μ φ ω (s + 1) X b
end Defs

section Row
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {μ φ : ℝ} (P0 : Par χ.order μ φ) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

theorem tu_succ (s : ℕ) (x : ℕ × B) : tu μ φ (s + 1) x = ((s : ℝ) + 1 - x.1) * μ + φ := by unfold tu; push_cast; ring

include P0 in
theorem sin_tu {s : ℕ} {x : ℕ × B} (h1 : s + 2 ≤ x.1 + χ.order) (h2 : x.1 ≤ s) : 0 < Real.sin (tu μ φ (s + 1) x) ∧ 0 < Real.sin (tu μ φ (s + 1) x - μ) := by
  have h1' : ((s : ℝ) + 2) ≤ x.1 + χ.order := by exact_mod_cast h1
  have h2' : (x.1 : ℝ) ≤ s := by exact_mod_cast h2
  have ha := P0.mu; have hb := P0.ph; have hL := P0.sum
  rw [tu_succ]
  have a1 : 0 ≤ ((s : ℝ) - x.1) * μ := mul_nonneg (by linarith) ha.le
  have a2 : 0 ≤ ((x.1 : ℝ) + χ.order - s - 2) * μ := mul_nonneg (by linarith) ha.le
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

include P0 in
theorem Par.sin_mu (h2 : 2 ≤ χ.order) : 0 < Real.sin μ ∧ 0 < Real.cos μ := by
  have ha := P0.mu; have hb := P0.ph; have hL := P0.sum
  have h2' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have h3 := mul_le_mul_of_nonneg_right h2' ha.le
  exact ⟨Real.sin_pos_of_pos_of_lt_pi ha (by linarith), Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

include P0 in
theorem cot_mirror (t : ℕ) (x : ℕ × B) (y : ℕ × B) (h : (y.1 : ℝ) = 2 * t - χ.order - x.1) : Real.cot (tu μ φ t y) = -Real.cot (tu μ φ t x) := by
  have e : tu μ φ t y = Real.pi - tu μ φ t x := by
    unfold tu; rw [h, ← P0.sum]; ring
  rw [e, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

include P0 hω hM in
/-- the vector `sum b_x cot (τ_x θ) l_x` is orthogonal to the roots of the colour of `i` -/
theorem wv_perp {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    {j : B} (hj : bit χ j = s % 2) : ⟪rt cs χ (s + 1, j), wvM cs χ μ φ ω (s + 1) X b⟫ = 0 := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨m1, m2, m3, l1, -⟩ := C.mirror hω hM hs1 hs2 hi hs hs'
  have hT := C.times hω hM hi hs hs'
  have fixed : ϱ (mr cs χ s) (wvM cs χ μ φ ω (s + 1) X b) = wvM cs χ μ φ ω (s + 1) X b := by
    unfold wvM
    rw [map_sum]
    refine Finset.sum_nbij' (mir χ st s) (mir χ st s) m1 m1 m3 m3 fun x hx => ?_
    have h1 := hT x hx
    have h2 : (((mir χ st s x).1 : ℕ) : ℝ) = 2 * ((s + 1 : ℕ) : ℝ) - χ.order - x.1 := by
      show ((2 * (s + 1) - χ.order - x.1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [cot_mirror P0 (s + 1) x _ h2, m2 x hx, l1 x hx, map_smul, mul_neg, neg_smul, smul_neg, neg_neg]
  have h3 := F16.Glue.geometricForm_geometricRepresentation cs (mr cs χ s) (rt cs χ (s + 1, j)) (wvM cs χ μ φ ω (s + 1) X b)
  rw [fixed, mr_rt cs χ hω s hj, map_neg, LinearMap.neg_apply] at h3
  linarith

include P0 hω hM in
/-- the coefficients of the relation of a row -/
theorem pc_eq {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (j : B) :
    (bit χ j = s % 2 → pcM cs χ μ φ ω s X b i j = 0) ∧ 0 ≤ pcM cs χ μ φ ω s X b i j ∧ (i ≠ j ∧ M i j ≠ 2 → 0 < pcM cs χ μ φ ω s X b i j) ∧
      pcM cs χ μ φ ω s X b i j = if i ≠ j ∧ M i j ≠ 2 then
        Real.cos μ * -(2 * ⟪simpleRoot i, simpleRoot j⟫) - Real.sin μ * ∑ x ∈ X, b x * Real.cot (tu μ φ (s + 1) x) * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ else 0 := by
  have hT := C.times hω hM hi hs hs'
  have e0 : pcM cs χ μ φ ω s X b i j = Real.cos μ * (if i = j then 0 else -(2 * ⟪simpleRoot i, simpleRoot j⟫)) - Real.sin μ * ⟪rt cs χ (s + 1, j), wvM cs χ μ φ ω (s + 1) X b⟫ := by
    unfold pcM; rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul]
  have e1 : ⟪rt cs χ (s + 1, j), wvM cs χ μ φ ω (s + 1) X b⟫ = ∑ x ∈ X, b x * Real.cot (tu μ φ (s + 1) x) * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := by
    unfold wvM; rw [map_sum]; simp only [map_smul, smul_eq_mul]
  have same : bit χ j = s % 2 → pcM cs χ μ φ ω s X b i j = 0 ∧ ¬ (i ≠ j ∧ M i j ≠ 2) := by
    intro hj
    have hc : χ.colour i = χ.colour j := by
      rw [(col_iff cs χ i s).2 hi, (col_iff cs χ j s).2 hj]
    refine ⟨?_, fun h => h.2 (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h.1 hc)⟩
    rw [e0, wv_perp P0 hω hM C hi hs hs' hj]
    by_cases h : i = j
    · rw [ite_eq_left h]; ring
    · rw [ite_eq_right h, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h hc]; ring
  by_cases hj : bit χ j = s % 2
  · obtain ⟨h1, h2⟩ := same hj
    exact ⟨fun _ => h1, h1.ge, fun h => absurd h h2, by rw [h1, ite_eq_right h2]⟩
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    have g0 : ∀ x ∈ X, 0 ≤ ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := fun x hx => by
      have h1 := hT x hx
      have h2 := bit_le χ j
      exact sgn cs χ hω hM (x := (s + 1, j)) (y := x) (by show bit χ j = (s + 1) % 2; omega) (C.plc x hx) (by show x.1 < s + 1; omega) (by show s + 1 + 1 ≤ _; omega)
    have P := C.pair hω (j := j) hi
    have e2 : pcM cs χ μ φ ω s X b i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ * (Real.sin (tu μ φ (s + 1) x - μ) / Real.sin (tu μ φ (s + 1) x)) := by
      rw [e0, e1, ite_eq_right hij, ← P, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 := (sin_tu P0 (hT x hx).1 (hT x hx).2).1
      rw [Real.sin_sub, Real.cot_eq_cos_div_sin]
      field_simp
    have pos : ∀ x ∈ X, 0 ≤ b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := fun x hx => mul_nonneg (C.pos x hx).le (g0 x hx)
    have rat : ∀ x ∈ X, 0 < Real.sin (tu μ φ (s + 1) x - μ) / Real.sin (tu μ φ (s + 1) x) := fun x hx => by
      have h1 := sin_tu P0 (hT x hx).1 (hT x hx).2
      exact div_pos h1.2 h1.1
    have nn : 0 ≤ pcM cs χ μ φ ω s X b i j := by
      rw [e2]; exact Finset.sum_nonneg fun x hx => mul_nonneg (pos x hx) (rat x hx).le
    refine ⟨fun h => absurd h hj, nn, fun h => ?_, ?_⟩
    · refine lt_of_le_of_ne nn fun h0 => ?_
      rw [e2] at h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (pos x hx) (rat x hx).le).1 h0.symm
      have h2 : ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ = 0 := Finset.sum_eq_zero fun x hx => (mul_eq_zero.1 (h1 x hx)).resolve_right (rat x hx).ne'
      rw [P] at h2
      have h3 : ⟪simpleRoot i, simpleRoot j⟫ < 0 := by
        rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
        have h4 := F16.Glue.coxeterMatrix_ne_zero cs i j
        have h5 : M i j ≠ 1 := M.off_diagonal i j hij
        have h6 : 3 ≤ M i j := by have := h.2; omega
        have h7 : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast h6
        have h9 := Real.pi_pos
        have h10 : 0 < Real.pi / M i j := by positivity
        have h11 : Real.pi / M i j < Real.pi / 2 := by
          rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
        have h8 : 0 < Real.cos (Real.pi / M i j) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h11⟩
        linarith
      linarith
    · by_cases h : i ≠ j ∧ M i j ≠ 2
      · rw [ite_eq_left h, e0, e1, ite_eq_right hij]
      · rw [ite_eq_right h]
        have h2 : M i j = 2 := by by_contra h'; exact h ⟨hij, h'⟩
        have h3 : ⟪simpleRoot i, simpleRoot j⟫ = 0 := by
          rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h2]; simp
        rw [h3, mul_zero, neg_zero] at P
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg pos).1 P
        rw [e2]
        exact Finset.sum_eq_zero fun x hx => by rw [h4 x hx, zero_mul]

include P0 hω hM in
/-- the row as a sum over the frame and the carrier -/
theorem row_sum {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (y : B → ℝ) :
    ∑ j, entM cs χ μ φ ω (s + 1) X b i j * y j = ∑ j, pcM cs χ μ φ ω s X b i j * y j + ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2 := by
  classical
  rw [← Finset.sum_fiberwise X (fun x : ℕ × B => x.2) fun x => Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold entM
  rw [← (pc_eq P0 hω hM C hi hs hs' j).2.2.2, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

include P0 hω hM hv he in
/-- **the row of the Perron vector** -/
theorem row_perron {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) :
    ∑ j, entM cs χ μ φ ω (s + 1) X b i j * v j =
      (2 * Real.cos μ * Real.cos (Real.pi / χ.order) + 2 * Real.sin μ * Real.sin (Real.pi / χ.order)) * v i +
        ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * v x.2 * (1 - Real.cos (tu μ φ (s + 1) x - ((s : ℝ) + 1 - x.1) * (Real.pi / χ.order))) := by
  rw [row_sum P0 hω hM C hi hs hs']
  have hT := C.times hω hM hi hs hs'
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, Q, hPQ⟩ := per_fun hω he (((s : ℝ) + 1) * ψ)
  rw [← hψ] at hPQ ⊢
  have P1 := (hPQ s i hi).1
  have P2 := (hPQ (s + 2) i (by omega)).1
  have Q1 := (hPQ s i hi).2
  have Q2 := (hPQ (s + 2) i (by omega)).2
  push_cast at P1 P2 Q1 Q2
  rw [show (s : ℝ) * ψ - (s + 1) * ψ = -ψ by ring] at P1 Q1
  rw [show ((s : ℝ) + 2) * ψ - (s + 1) * ψ = ψ by ring] at P2 Q2
  rw [Real.cos_neg] at P1
  rw [Real.sin_neg] at Q1
  -- the part of the frame
  have e1 : ∑ j, pcM cs χ μ φ ω s X b i j * v j = P (zvM cs χ μ φ ω s X b i) := by
    conv_rhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (zvM cs χ μ φ ω s X b i), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    show pcM cs χ μ φ ω s X b i j * v j = pcM cs χ μ φ ω s X b i j * P (lv cs χ ω (s + 1, j))
    have hb := bit_le χ j
    by_cases hj : bit χ j = s % 2
    · rw [(pc_eq P0 hω hM C hi hs hs' j).1 hj, zero_mul, zero_mul]
    · rw [(hPQ (s + 1) j (by omega)).1]
      push_cast
      rw [sub_self, Real.cos_zero, mul_one]
  have e2 : P (zvM cs χ μ φ ω s X b i) = 2 * Real.cos μ * Real.cos ψ * v i - Real.sin μ * ∑ x ∈ X, b x * Real.cot (tu μ φ (s + 1) x) * (v x.2 * Real.cos (((s : ℝ) + 1 - x.1) * ψ)) := by
    unfold zvM wvM
    rw [map_sub, map_smul, map_smul, map_add, P1, P2, map_sum, smul_eq_mul, smul_eq_mul]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1, x.2) from rfl, (hPQ x.1 x.2 (C.plc x hx)).1, ← Real.cos_neg]
      congr 3; ring
  have e3 : 2 * Real.sin ψ * v i = ∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by
    have h1 := congrArg Q C.eq
    rw [Nat.add_sub_cancel, map_sub, Q1, show s + 1 + 1 = s + 2 from rfl, Q2, map_sum] at h1
    have h2 : ∑ x ∈ X, Q (b x • lv cs χ ω x) = -∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1, x.2) from rfl, (hPQ x.1 x.2 (C.plc x hx)).2,
        show (x.1 : ℝ) * ψ - (s + 1) * ψ = -(((s : ℝ) + 1 - x.1) * ψ) by ring, Real.sin_neg]; ring
    rw [h2] at h1
    linarith
  rw [e1, e2]
  have e4 : (2 * Real.cos μ * Real.cos ψ + 2 * Real.sin μ * Real.sin ψ) * v i =
      2 * Real.cos μ * Real.cos ψ * v i + Real.sin μ * ∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by rw [← e3]; ring
  rw [e4, Finset.mul_sum, Finset.mul_sum, sub_add, add_assoc, sub_eq_add_neg, neg_sub]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h2 := (sin_tu P0 (hT x hx).1 (hT x hx).2).1
  rw [Real.cos_sub, Real.cot_eq_cos_div_sin]
  field_simp
  ring

include P0 hω hM in
/-- the lower bound of the entries if all places of the carrier are half a turn away: `N_ij ≥ cos μ Γ_ij` -/
theorem ent_low {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    (h : ∀ x ∈ X, tu μ φ (s + 1) x = Real.pi / 2) (j : B) : Real.cos μ * Gm M i j ≤ entM cs χ μ φ ω (s + 1) X b i j := by
  have hT := C.times hω hM hi hs hs'
  have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
  have r0 : 0 ≤ ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := Finset.sum_nonneg fun x hx => by
    have hx := (Finset.mem_filter.1 hx).1
    exact div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_tu P0 (hT x hx).1 (hT x hx).2).1.le
  have e : entM cs χ μ φ ω (s + 1) X b i j = pcM cs χ μ φ ω s X b i j + ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := by
    unfold entM; rw [← (pc_eq P0 hω hM C hi hs hs' j).2.2.2]
  suffices h' : Real.cos μ * Gm M i j ≤ pcM cs χ μ φ ω s X b i j by rw [e]; linarith
  have w0 : ⟪rt cs χ (s + 1, j), wvM cs χ μ φ ω (s + 1) X b⟫ = 0 := by
    unfold wvM
    rw [map_sum]
    exact Finset.sum_eq_zero fun x hx => by rw [h x hx, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero, zero_smul, map_zero]
  unfold pcM
  rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul, Gm_form, w0]
  linarith

include P0 hω hM in
theorem ent_nonneg {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (j : B) :
    0 ≤ entM cs χ μ φ ω (s + 1) X b i j ∧ (i ≠ j → M i j ≠ 2 → 0 < entM cs χ μ φ ω (s + 1) X b i j) := by
  have hT := C.times hω hM hi hs hs'
  have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
  have h3 : 0 ≤ ∑ x ∈ X with x.2 = j, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := Finset.sum_nonneg fun x hx => by
    have hx := (Finset.mem_filter.1 hx).1
    exact div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_tu P0 (hT x hx).1 (hT x hx).2).1.le
  obtain ⟨-, h4, h5, h6⟩ := pc_eq P0 hω hM C hi hs hs' j
  unfold entM
  rw [← h6]
  exact ⟨by linarith, fun h7 h8 => by have := h5 ⟨h7, h8⟩; linarith⟩

include P0 hω hM in
/-- **the row of an arm node** -/
theorem arm_row {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
    (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j)) {e : ℕ → B} {m : ℕ} (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) (hkh : 2 * k ≤ χ.order) {s : ℕ} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ}
    (C : CarrierAt cs χ ω (s + 1) (e k) X b) (hi : bit χ (e k) = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (y : B → ℝ) :
    Real.sin ((k : ℝ) * μ + φ) * ∑ j, entM cs χ μ φ ω (s + 1) X b (e k) j * y j =
      Real.sin (((k : ℝ) - 1) * μ + φ) * y (e (k + 1)) + (if 2 ≤ k then Real.sin (((k : ℝ) + 1) * μ + φ) * y (e (k - 1)) else 0) + Real.sin μ * (y (e 1) + y (st (e 1))) := by
  classical
  have hb := A.bits χ k h1 (by omega)
  have hle := bit_le χ (e 1)
  have hst := hs1 (e 1)
  have C0 := A.carrier hω hs1 hs2 h1 hk hkh hi hs'
  obtain ⟨hX, hb0⟩ := carrier_unique hω hM hi hs C C0
  have ha := P0.mu; have hph := P0.ph
  have hL := P0.sum
  have hkr : 2 * (k : ℝ) ≤ χ.order := by exact_mod_cast hkh
  have h1r : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have hs'r : (χ.order : ℝ) ≤ s + 1 := by exact_mod_cast hs'
  have S1 : 0 < Real.sin ((k : ℝ) * μ + φ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hkr ha.le])
  -- the sums over the carrier
  have sumV : ∀ f : ℕ × B → (B →₀ ℝ), ∑ x ∈ X, b x • f x = f (s + 1 - k, e 1) + f (s + 1 + k - χ.order, st (e 1)) := fun f => by
    rw [← two_sum, ← hX]
    exact Finset.sum_congr rfl fun x hx => by rw [hb0 x hx]
  have sumR : ∀ f : ℕ × B → ℝ, ∑ x ∈ X, b x * f x = f (s + 1 - k, e 1) + f (s + 1 + k - χ.order, st (e 1)) := fun f => by
    rw [← two_sum, ← hX]
    exact Finset.sum_congr rfl fun x hx => by rw [hb0 x hx]; rfl
  have t1 : tu μ φ (s + 1) (s + 1 - k, e 1) = (k : ℝ) * μ + φ := by
    unfold tu
    show ((((s + 1 : ℕ) : ℝ)) - ((s + 1 - k : ℕ) : ℝ)) * μ + φ = _
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have t2 : tu μ φ (s + 1) (s + 1 + k - χ.order, st (e 1)) = Real.pi - ((k : ℝ) * μ + φ) := by
    unfold tu
    show ((((s + 1 : ℕ) : ℝ)) - ((s + 1 + k - χ.order : ℕ) : ℝ)) * μ + φ = _
    rw [Nat.cast_sub (by omega), ← hL]; push_cast; ring
  rw [row_sum P0 hω hM C hi hs hs' y]
  -- the part of the carrier
  have e2 : ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2 = Real.sin μ / Real.sin ((k : ℝ) * μ + φ) * (y (e 1) + y (st (e 1))) := by
    rw [show ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2 = ∑ x ∈ X, b x * (Real.sin μ / Real.sin (tu μ φ (s + 1) x) * y x.2) from
      Finset.sum_congr rfl fun x _ => by ring, sumR, t1, t2, Real.sin_pi_sub]
    ring
  -- the part of the frame
  obtain ⟨Y, hY⟩ : ∃ Y : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ p, Y p = ∑ j, ⟪rt cs χ (s + 1, j), p⟫ * y j :=
    ⟨∑ j, y j • F16.CoxeterMatrix.geometricForm M (rt cs χ (s + 1, j)), fun p => by
      rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]⟩
  have Yl : ∀ l, Y (lv cs χ ω (s + 1, l)) = y l := fun l => by
    rw [hY, Finset.sum_congr rfl fun j _ => by rw [pr_same cs χ hω]]; simp
  have e1 : ∑ j, pcM cs χ μ φ ω s X b (e k) j * y j = Y (zvM cs χ μ φ ω s X b (e k)) := by rw [hY]; rfl
  have I1 := A.I (χ := χ) hω k hk (s + 1 - k) (by omega)
  rw [show s + 1 - k + k = s + 1 by omega] at I1
  have I2 := A.II (χ := χ) hω k hk s (by omega)
  have w := A.wave (χ := χ) hω h1 hk hi
  have hx' : lv cs χ ω (s + 1 + k - χ.order, st (e 1)) = -lv cs χ ω (s + 1 + k, e 1) := by
    have := hs2 (e 1) (s + 1 + k - χ.order) (by omega)
    rw [show s + 1 + k - χ.order + χ.order = s + 1 + k by omega] at this
    rw [this, neg_neg]
  have e3 : Real.sin ((k : ℝ) * μ + φ) • zvM cs χ μ φ ω s X b (e k) = Real.sin (((k : ℝ) - 1) * μ + φ) • Lk χ ω e (k + 1) (s + 1) + Real.sin (((k : ℝ) + 1) * μ + φ) • Lk χ ω e (k - 1) (s + 1) := by
    have u1 : wvM cs χ μ φ ω (s + 1) X b = Real.cot ((k : ℝ) * μ + φ) • (Lk χ ω e (k + 1) (s + 1) - Lk χ ω e (k - 1) (s + 1)) := by
      unfold wvM
      rw [show ∑ x ∈ X, (b x * Real.cot (tu μ φ (s + 1) x)) • lv cs χ ω x = ∑ x ∈ X, b x • (Real.cot (tu μ φ (s + 1) x) • lv cs χ ω x) from Finset.sum_congr rfl fun x _ => mul_smul _ _ _,
        sumV, t1, t2, hx', Real.cot_eq_cos_div_sin (Real.pi - _), Real.sin_pi_sub, Real.cos_pi_sub, neg_div, ← Real.cot_eq_cos_div_sin, neg_smul, smul_neg, neg_neg, ← smul_add, ← I1, ← I2]
      congr 1
      have : Lk χ ω e (k + 1) (s + 1) - Lk χ ω e k (s + 1 + 1) + (Lk χ ω e (k + 1) (s + 1) - Lk χ ω e k s) =
        Lk χ ω e (k + 1) (s + 1) + Lk χ ω e (k + 1) (s + 1) - (Lk χ ω e k s + Lk χ ω e k (s + 2)) := by abel
      rw [this, w]; abel
    unfold zvM
    rw [← Lk_pos h1, ← Lk_pos h1, w, u1]
    have c1 : Real.sin (((k : ℝ) - 1) * μ + φ) = Real.sin ((k : ℝ) * μ + φ) * (Real.cos μ - Real.sin μ * Real.cot ((k : ℝ) * μ + φ)) := by
      rw [show ((k : ℝ) - 1) * μ + φ = ((k : ℝ) * μ + φ) - μ by ring, Real.sin_sub, Real.cot_eq_cos_div_sin]
      field_simp
    have c2 : Real.sin (((k : ℝ) + 1) * μ + φ) = Real.sin ((k : ℝ) * μ + φ) * (Real.cos μ + Real.sin μ * Real.cot ((k : ℝ) * μ + φ)) := by
      rw [show ((k : ℝ) + 1) * μ + φ = (k : ℝ) * μ + φ + μ by ring, Real.sin_add, Real.cot_eq_cos_div_sin]
      field_simp
    rw [c1, c2]
    module
  have e4 := congrArg Y e3
  rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Lk_pos (by omega), Yl] at e4
  have e5 : Real.sin (((k : ℝ) + 1) * μ + φ) * Y (Lk χ ω e (k - 1) (s + 1)) = if 2 ≤ k then Real.sin (((k : ℝ) + 1) * μ + φ) * y (e (k - 1)) else 0 := by
    by_cases a : 2 ≤ k
    · rw [ite_eq_left a, Lk_pos (by omega), Yl]
    · rw [ite_eq_right a]; unfold Lk; rw [ite_eq_left (by omega), map_zero, mul_zero]
  rw [mul_add, e1, e4, e5, e2]
  congr 1
  field_simp

end Row

end Part1

/-! ## Part 2. The numbers -/

section Part2
open FANRAD (lam lam_eq lam_nonneg lam_le sψ_pos)

/-! ## Real numbers: the test vectors on an arm and on a path -/

section Num

/-- the general form of a solution of the rows of an arm -/
noncomputable def gs (μ φ A c : ℝ) (j : ℕ) : ℝ := A * Real.sin ((j : ℝ) * μ) + j * c * Real.cos ((j : ℝ) * μ + φ)

theorem gs_zero (μ φ A c : ℝ) : gs μ φ A c 0 = 0 := by unfold gs; simp

theorem gs_lin (μ φ A c : ℝ) (j : ℕ) : gs μ φ A c (j + 2) + gs μ φ A c j = 2 * Real.cos μ * gs μ φ A c (j + 1) - 2 * Real.sin μ * c * Real.sin (((j : ℝ) + 1) * μ + φ) := by
  unfold gs
  push_cast
  rw [show ((j : ℝ) + 2) * μ + φ = (((j : ℝ) + 1) * μ + φ) + μ by ring, show (j : ℝ) * μ + φ = (((j : ℝ) + 1) * μ + φ) - μ by ring,
    show ((j : ℝ) + 2) * μ = ((j : ℝ) + 1) * μ + μ by ring, show (j : ℝ) * μ = ((j : ℝ) + 1) * μ - μ by ring, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
  ring

/-- the row of a node of an arm for the vector `gs` -/
theorem gs_rec (μ φ A c : ℝ) (k : ℕ) :
    Real.sin ((k : ℝ) * μ + φ) * gs μ φ A c (k + 2) + Real.sin (((k : ℝ) + 2) * μ + φ) * gs μ φ A c k + 2 * Real.sin μ * gs μ φ A c 1 =
      2 * Real.sin (((k : ℝ) + 1) * μ + φ) * gs μ φ A c (k + 1) + 2 * Real.sin μ * (A * Real.sin μ * (1 - Real.cos φ) - c * (Real.cos μ - Real.cos (μ + φ))) := by
  obtain ⟨x, hx⟩ : ∃ x, x = ((k : ℝ) + 1) * μ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x + φ := ⟨_, rfl⟩
  unfold gs
  push_cast
  rw [show ((k : ℝ) + 2) * μ + φ = y + μ by rw [hy, hx]; ring, show (k : ℝ) * μ + φ = y - μ by rw [hy, hx]; ring, show ((k : ℝ) + 1) * μ + φ = y by rw [hy, hx],
    show ((k : ℝ) + 2) * μ = x + μ by rw [hx]; ring, show (k : ℝ) * μ = x - μ by rw [hx]; ring, ← hx, one_mul]
  have p := Real.sin_sq_add_cos_sq μ
  have p' := Real.sin_sq_add_cos_sq y
  have e : Real.cos φ = Real.cos y * Real.cos x + Real.sin y * Real.sin x := by rw [← Real.cos_sub, hy]; congr 1; ring
  rw [e, Real.sin_add y μ, Real.sin_sub y μ, Real.cos_add y μ, Real.cos_sub y μ, Real.sin_add x μ, Real.sin_sub x μ]
  linear_combination (2 * A * Real.sin y * Real.sin x + 2 * (k + 1) * c * Real.sin y * Real.cos y) * p - 2 * c * Real.sin μ * Real.cos μ * p'

theorem x_cos_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi / 2) : x * Real.cos x ≤ Real.sin x := by
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have := Real.le_tan h0 h1
  rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at this

theorem sin_scale {t x : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ Real.pi) : t * Real.sin x ≤ Real.sin (t * x) := by
  have := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) (show x ∈ Set.Icc 0 Real.pi from ⟨hx, hx'⟩)
    (show 0 ≤ 1 - t by linarith) h0 (by ring)
  simpa using this

variable {h : ℕ} {μ φ ψ : ℝ} (P : Par h μ φ) (hψ : (h : ℝ) * ψ = Real.pi)

/-- the vector on an arm that ends at a big node -/
noncomputable def ar (μ φ : ℝ) (j : ℕ) : ℝ := gs μ φ (Real.sin (μ + φ / 2)) (Real.sin μ * Real.sin (φ / 2)) j

theorem cos_dbl (φ : ℝ) : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 ∧ Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
  have h1 := Real.sin_two_mul (φ / 2)
  have h2 := Real.cos_two_mul (φ / 2)
  have p := Real.sin_sq_add_cos_sq (φ / 2)
  rw [show 2 * (φ / 2) = φ by ring] at h1 h2
  exact ⟨by linarith, h1⟩

theorem ar_rec (μ φ : ℝ) (k : ℕ) :
    Real.sin ((k : ℝ) * μ + φ) * ar μ φ (k + 2) + Real.sin (((k : ℝ) + 2) * μ + φ) * ar μ φ k + 2 * Real.sin μ * ar μ φ 1 = 2 * Real.sin (((k : ℝ) + 1) * μ + φ) * ar μ φ (k + 1) := by
  unfold ar
  rw [gs_rec, add_eq_left]
  obtain ⟨c1, c2⟩ := cos_dbl φ
  rw [Real.cos_add μ φ, c1, c2, Real.sin_add]
  ring

theorem ar_one (μ φ : ℝ) : ar μ φ 1 = Real.sin μ * Real.cos (φ / 2) * Real.sin (μ + φ) := by
  unfold ar gs
  obtain ⟨c1, c2⟩ := cos_dbl φ
  have p := Real.sin_sq_add_cos_sq (φ / 2)
  push_cast
  rw [one_mul, Real.cos_add μ φ, Real.sin_add μ φ, c1, c2, Real.sin_add]
  linear_combination (-2 * Real.sin μ * Real.cos μ * Real.sin (φ / 2)) * p

theorem ar_two (μ φ : ℝ) : ar μ φ 2 = 2 * Real.sin μ * Real.cos (μ + φ / 2) * Real.sin (μ + φ) := by
  have h1 := gs_lin μ φ (Real.sin (μ + φ / 2)) (Real.sin μ * Real.sin (φ / 2)) 0
  rw [gs_zero, zero_add, zero_add] at h1
  have h2 := ar_one μ φ
  unfold ar at h2 ⊢
  rw [h2] at h1
  push_cast at h1
  rw [add_zero, zero_add, one_mul] at h1
  rw [h1, Real.cos_add μ (φ / 2)]
  ring

include P in
theorem Par.half {j : ℕ} (hj : 2 * j ≤ h) : (j : ℝ) * μ + φ ≤ Real.pi / 2 := by
  have h1 : 2 * (j : ℝ) ≤ h := by exact_mod_cast hj
  have := mul_le_mul_of_nonneg_right h1 P.mu.le
  have := P.sum
  linarith

include P in
theorem Par.sinE {j : ℕ} (hj : j ≤ h) : 0 < Real.sin ((j : ℝ) * μ + φ) := by
  have h1 : (j : ℝ) ≤ h := by exact_mod_cast hj
  have h2 := mul_le_mul_of_nonneg_right h1 P.mu.le
  have := P.sum; have := P.ph; have := P.mu
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

include P in
theorem gs_pos {A c : ℝ} (hA : 0 < A) (hc : 0 ≤ c) {j : ℕ} (h1 : 1 ≤ j) (hj : 2 * j ≤ h) : 0 < gs μ φ A c j := by
  have a1 := P.half hj
  have m0 := P.mu; have p0 := P.ph
  have hπ := Real.pi_pos
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have xj : 0 < (j : ℝ) * μ := by positivity
  have sj : 0 < Real.sin ((j : ℝ) * μ) := Real.sin_pos_of_pos_of_lt_pi xj (by linarith)
  have cj : 0 ≤ Real.cos ((j : ℝ) * μ + φ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, a1⟩
  unfold gs
  have : 0 < A * Real.sin ((j : ℝ) * μ) := mul_pos hA sj
  have : 0 ≤ (j : ℝ) * c * Real.cos ((j : ℝ) * μ + φ) := by positivity
  linarith

/-! ### the numbers for `h ≥ 6` and `2 φ ≤ μ` -/

variable (h6 : 6 ≤ h) (hle : 2 * φ ≤ μ)

/-- the elementary facts on the angles: `d = ψ - μ` is small -/
structure AF (h : ℕ) (μ φ ψ : ℝ) : Prop where
  h6 : (6 : ℝ) ≤ h
  ψ0 : 0 < ψ
  ψ6 : ψ ≤ Real.pi / 6
  μ0 : 0 < μ
  φ0 : 0 < φ
  d0 : 0 < ψ - μ
  φd : 2 * φ = h * (ψ - μ)
  d1 : (h + 1) * (ψ - μ) ≤ ψ
  sμ : 0 < Real.sin μ
  cμ : 0 < Real.cos μ
  sψ : 0 < Real.sin ψ
  cψ : 0 < Real.cos ψ
  sq : 0 < Real.sin (φ / 2)
  sE : 0 < Real.sin (μ + φ)
  cq : 0 < Real.cos (μ + φ / 2)
  h3 : 3 ≤ h * Real.sin ψ
  rat : h * Real.sin ψ ≤ (h + 1) * Real.sin μ
  hψ : (h : ℝ) * ψ = Real.pi

include P hψ h6 hle in
theorem mkAF : AF h μ φ ψ := by
  have h6' : (6 : ℝ) ≤ h := by exact_mod_cast h6
  have hπ := Real.pi_pos
  have m0 := P.mu; have p0 := P.ph; have hs := P.sum
  have ψ0 : 0 < ψ := (mul_pos_iff_of_pos_left (show (0 : ℝ) < h by linarith)).1 (by rw [hψ]; exact hπ)
  have ψ6 : ψ ≤ Real.pi / 6 := by nlinarith
  have φd : 2 * φ = h * (ψ - μ) := by rw [mul_sub, hψ]; linarith
  have d0 : 0 < ψ - μ := by
    by_contra hn
    have := mul_nonneg (show (0 : ℝ) ≤ h by linarith) (neg_nonneg.2 (not_lt.1 hn))
    linarith
  have d1 : (h + 1) * (ψ - μ) ≤ ψ := by linarith
  have sμ : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)
  have sψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi ψ0 (by linarith)
  refine ⟨h6', ψ0, ψ6, m0, p0, d0, φd, d1, sμ, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, sψ, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_, ?_, hψ⟩
  · have := sin_scale (t := 6 / h) (x := Real.pi / 6) (by positivity) (by rw [div_le_one (by linarith)]; exact h6') (by linarith) (by linarith)
    rw [Real.sin_pi_div_six, show 6 / (h : ℝ) * (Real.pi / 6) = ψ by rw [← hψ]; field_simp] at this
    have h2 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)
    have h3 : (h : ℝ) * (6 / h * (1 / 2)) = 3 := by field_simp; norm_num
    linarith
  · have t1 : μ / ψ ≤ 1 := by rw [div_le_one ψ0]; linarith
    have := sin_scale (t := μ / ψ) (x := ψ) (by positivity) t1 ψ0.le (by linarith)
    rw [div_mul_cancel₀ _ ψ0.ne', div_mul_eq_mul_div, div_le_iff₀ ψ0] at this
    have h4 : h * ψ ≤ (h + 1) * μ := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 sψ.le
    have h7 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h + 1 by linarith)
    refine le_of_mul_le_mul_right ?_ ψ0
    linarith

/-- the difference `cos ψ cos (φ/2) - cos (μ + φ/2)` -/
noncomputable def DD (μ φ ψ : ℝ) : ℝ := Real.cos ψ * Real.cos (φ / 2) - Real.cos (μ + φ / 2)

set_option maxHeartbeats 1000000 in
/-- **the key inequality** -/
theorem AF.key (F : AF h μ φ ψ) : lam μ ψ * Real.cos (μ + φ / 2) ≤ 2 * Real.sin μ * Real.sin ψ * DD μ φ ψ := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = h := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ψ - μ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (H - 4) / 4 * d := ⟨_, rfl⟩
  have h6 := F.h6; have ψ0 := F.ψ0; have ψ6 := F.ψ6; have d0 := F.d0; have φd := F.φd; have d1 := F.d1; have h3 := F.h3; have rat := F.rat
  have sμ := F.sμ; have sψ := F.sψ; have cψ := F.cψ; have hψ := F.hψ
  rw [← hH] at h6 φd d1 h3 rat hψ
  rw [← hd] at d0 φd d1
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have a1 : μ + φ / 2 = ψ + e := by rw [he]; linarith
  have a2 : φ / 2 = e + d := by rw [he]; linarith
  have k0 : 0 < (H - 4) / 4 := by linarith
  have e0 : 0 < e := by rw [he]; exact mul_pos k0 d0
  have e1 : 4 * e ≤ ψ := by
    rw [he]
    have : (H - 4) * d ≤ (H + 1) * d := mul_le_mul_of_nonneg_right (by linarith) d0.le
    linarith
  have e2 : H * e ≤ 0.8 := by
    have := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ H by linarith)
    rw [hψ] at this; linarith
  -- the difference
  have b1 : DD μ φ ψ = Real.sin ψ * Real.sin e - Real.cos ψ * (Real.cos e - Real.cos (e + d)) := by
    unfold DD; rw [a1, a2, Real.cos_add ψ e]; ring
  have b2 : Real.cos e - Real.cos (e + d) ≤ d * (e + d / 2) := by
    rw [Real.cos_sub_cos, show (e + (e + d)) / 2 = e + d / 2 by ring, show (e - (e + d)) / 2 = -(d / 2) by ring, Real.sin_neg]
    have c1 := Real.sin_le (show 0 ≤ e + d / 2 by linarith)
    have c2 := Real.sin_le (show 0 ≤ d / 2 by linarith)
    have c3 : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by nlinarith)
    have := mul_le_mul c1 c2 c3 (by linarith)
    linarith
  have b3 : e - e ^ 3 / 4 ≤ Real.sin e := by
    have c1 := Real.sin_gt_sub_cube e0
    have c2 : 0 < e ^ 3 := by positivity
    linarith
  have b4 : ψ * Real.cos ψ ≤ Real.sin ψ := x_cos_le ψ0.le (by linarith)
  have se : 0 ≤ Real.sin e := Real.sin_nonneg_of_nonneg_of_le_pi e0.le (by linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = ψ * (e - e ^ 3 / 4) - d * (e + d / 2) := ⟨_, rfl⟩
  have b5 : Real.cos ψ * X ≤ DD μ φ ψ := by
    rw [b1, hX]
    have c1 := mul_le_mul_of_nonneg_right b4 se
    have c2 := mul_le_mul_of_nonneg_left b3 (mul_pos ψ0 cψ).le
    have c3 := mul_le_mul_of_nonneg_left b2 cψ.le
    linarith
  -- the size of `X`
  have x1 : (H + 1) * ((H - 4) / 4) * e ^ 2 ≤ 0.16 := by
    have c1 : (H + 1) * ((H - 4) / 4) ≤ H ^ 2 / 4 := by
      have : (H + 1) * ((H - 4) / 4) = H ^ 2 / 4 - (3 * H + 4) / 4 := by ring
      linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (sq_nonneg e)
    have c3 : (H * e) ^ 2 ≤ 0.8 ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) e0.le) e2 2
    have c4 : H ^ 2 / 4 * e ^ 2 = (H * e) ^ 2 / 4 := by ring
    rw [c4] at c2
    norm_num at c3
    linarith
  have x2 : d ^ 2 * (H * (H - 4) / 4 - 0.54) ≤ X := by
    have c1 : 0 ≤ e - e ^ 3 / 4 := by
      have d1 : e ≤ 1 := by linarith
      have d2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le d1
      have d3 := mul_nonneg e0.le (sub_nonneg.2 d2)
      have d4 : e ^ 3 = e * e ^ 2 := by ring
      linarith
    have c2 := mul_le_mul_of_nonneg_right d1 c1
    have c3 : (H + 1) * d * (e - e ^ 3 / 4) = d ^ 2 * ((H + 1) * ((H - 4) / 4)) - d ^ 2 * ((H + 1) * ((H - 4) / 4) * e ^ 2) / 4 := by
      rw [show e ^ 3 = e ^ 2 * e by ring]
      conv_lhs => rw [show (H + 1) * d * (e - e ^ 2 * e / 4) = (H + 1) * d * (1 - e ^ 2 / 4) * e by ring, he]
      rw [he]; ring
    have c4 := mul_le_mul_of_nonneg_left x1 (sq_nonneg d)
    have c5 : d * (e + d / 2) = d ^ 2 * ((H - 4) / 4 + 1 / 2) := by rw [he]; ring
    rw [hX, c5]
    rw [c3] at c2
    linarith
  have x3 : H * (H + 1) * d ^ 2 ≤ 18 * X := by
    have c1 : H * (H + 1) ≤ 18 * (H * (H - 4) / 4 - 0.54) := by
      have d1 := mul_nonneg (sub_nonneg.2 h6) (show 0 ≤ 7 / 2 * H + 2 by linarith)
      have d2 : (H - 6) * (7 / 2 * H + 2) = 7 / 2 * H ^ 2 - 19 * H - 12 := by ring
      have d3 : 18 * (H * (H - 4) / 4 - 0.54) - H * (H + 1) = 7 / 2 * H ^ 2 - 19 * H - 9.72 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right c1 (sq_nonneg d)
    linarith
  have x4 : 9 ≤ H * (H + 1) * (Real.sin μ * Real.sin ψ) := by
    have c1 := mul_le_mul h3 h3 (by norm_num) (by linarith)
    have c2 := mul_le_mul_of_nonneg_left rat (show 0 ≤ H * Real.sin ψ by linarith)
    linarith
  have hh : 0 < H * (H + 1) := by positivity
  have X0 : 0 ≤ X := by
    have := mul_nonneg hh.le (sq_nonneg d); linarith
  have x5 : d ^ 2 ≤ 2 * (Real.sin μ * Real.sin ψ) * X := by
    refine le_of_mul_le_mul_left ?_ hh
    have := mul_le_mul_of_nonneg_right x4 X0
    linarith
  have l1 : lam μ ψ ≤ d ^ 2 := by rw [hd]; exact lam_le μ ψ
  have l2 : Real.cos (μ + φ / 2) ≤ Real.cos ψ := by
    rw [a1]; exact Real.cos_le_cos_of_nonneg_of_le_pi ψ0.le (by linarith) (by linarith)
  have ss : 0 < Real.sin μ * Real.sin ψ := mul_pos sμ sψ
  calc lam μ ψ * Real.cos (μ + φ / 2) ≤ d ^ 2 * Real.cos ψ := mul_le_mul l1 l2 F.cq.le (sq_nonneg d)
    _ ≤ 2 * (Real.sin μ * Real.sin ψ) * X * Real.cos ψ := mul_le_mul_of_nonneg_right x5 cψ.le
    _ = 2 * (Real.sin μ * Real.sin ψ) * (Real.cos ψ * X) := by ring
    _ ≤ 2 * (Real.sin μ * Real.sin ψ) * DD μ φ ψ := mul_le_mul_of_nonneg_left b5 (by linarith)
    _ = _ := by ring

theorem AF.lam_pos (F : AF h μ φ ψ) : 0 < lam μ ψ := by
  rw [lam_eq]
  have h1 := F.d0; have h2 := F.μ0; have h3 := F.ψ6
  have hπ := Real.pi_pos
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := ψ - μ) le_rfl (by linarith) h1
  rw [Real.cos_zero] at this; linarith

theorem AF.DD_pos (F : AF h μ φ ψ) : 0 < DD μ φ ψ := by
  have h1 := F.key
  have h2 := mul_pos F.lam_pos F.cq
  have h3 : 0 < 2 * Real.sin μ * Real.sin ψ := mul_pos (mul_pos two_pos F.sμ) F.sψ
  exact (mul_pos_iff_of_pos_left h3).1 (h2.trans_le h1)

/-- the defect of two successive quotients -/
noncomputable def Zm (μ φ ψ : ℝ) (j : ℕ) : ℝ := ar μ φ j * Real.sin (((j : ℝ) + 1) * ψ) - ar μ φ (j + 1) * Real.sin ((j : ℝ) * ψ)

theorem Zm_step (μ φ ψ : ℝ) (j : ℕ) : Zm μ φ ψ (j + 1) = Zm μ φ ψ j + 2 * Real.sin (((j : ℝ) + 1) * ψ) *
    (Real.sin μ * (Real.sin μ * Real.sin (φ / 2)) * Real.sin (((j : ℝ) + 1) * μ + φ) - (Real.cos μ - Real.cos ψ) * ar μ φ (j + 1)) := by
  have h1 := gs_lin μ φ (Real.sin (μ + φ / 2)) (Real.sin μ * Real.sin (φ / 2)) j
  have h2 : Real.sin (((j : ℝ) + 2) * ψ) + Real.sin ((j : ℝ) * ψ) = 2 * Real.cos ψ * Real.sin (((j : ℝ) + 1) * ψ) := by
    rw [show ((j : ℝ) + 2) * ψ = ((j : ℝ) + 1) * ψ + ψ by ring, show (j : ℝ) * ψ = ((j : ℝ) + 1) * ψ - ψ by ring, Real.sin_add, Real.sin_sub]; ring
  unfold Zm ar
  push_cast
  rw [show (j : ℝ) + 1 + 1 = j + 2 by ring, show j + 1 + 1 = j + 2 by ring]
  linear_combination gs μ φ (Real.sin (μ + φ / 2)) (Real.sin μ * Real.sin (φ / 2)) (j + 1) * h2 - Real.sin (((j : ℝ) + 1) * ψ) * h1

theorem Zm_one (μ φ ψ : ℝ) : Zm μ φ ψ 1 = 2 * Real.sin ψ * Real.sin μ * Real.sin (μ + φ) * DD μ φ ψ := by
  unfold Zm DD
  rw [show 1 + 1 = 2 from rfl, ar_one, ar_two]
  push_cast
  rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, Real.sin_two_mul]; ring

include P in
theorem ar_pos (F : AF h μ φ ψ) {j : ℕ} (h1 : 1 ≤ j) (hj : 2 * j ≤ h) : 0 < ar μ φ j := by
  have hπ := Real.pi_pos
  have := P.sum; have := F.μ0; have := F.φ0; have h6 := F.h6
  have h7 := mul_le_mul_of_nonneg_right h6 F.μ0.le
  exact gs_pos P (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (mul_pos F.sμ F.sq).le h1 hj

include P hle in
/-- the terms of the defect are not negative, for `h ≥ 8` -/
theorem term_nonneg (F : AF h μ φ ψ) (h8 : 8 ≤ h) {j : ℕ} (hj : 2 * j ≤ h) :
    (Real.cos μ - Real.cos ψ) * ar μ φ j ≤ Real.sin μ * (Real.sin μ * Real.sin (φ / 2)) * Real.sin ((j : ℝ) * μ + φ) := by
  obtain ⟨q, hq⟩ : ∃ q, q = φ / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ψ - μ := ⟨_, rfl⟩
  have h8' : (8 : ℝ) ≤ h := by exact_mod_cast h8
  have hπ := Real.pi_pos
  have μ0 := F.μ0; have φ0 := F.φ0; have ψ6 := F.ψ6; have ψ0 := F.ψ0; have d0 := F.d0; have φd := F.φd; have sμ := F.sμ; have sψ := F.sψ; have sq := F.sq; have cμ := F.cμ
  rw [← hd] at d0 φd
  rw [← hq] at sq ⊢
  have q0 : 0 < q := by linarith
  have dq : h * d = 4 * q := by linarith
  have a1 := P.half hj
  have jm : 0 ≤ (j : ℝ) * μ := by positivity
  have E0 : 0 < Real.sin ((j : ℝ) * μ + φ) := P.sinE (by omega)
  have c1 : Real.cos μ - Real.cos ψ ≤ d * Real.sin ψ := by
    rw [Real.cos_sub_cos, show (μ - ψ) / 2 = -(d / 2) by rw [hd]; ring, Real.sin_neg]
    have b1 : Real.sin ((μ + ψ) / 2) ≤ Real.sin ψ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have b2 := Real.sin_le (show 0 ≤ d / 2 by linarith)
    have b3 : 0 ≤ Real.sin ((μ + ψ) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have := mul_le_mul b1 b2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) sψ.le
    linarith
  have A0 : 0 < Real.sin (μ + q) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- the size of the vector
  have c2 : μ * ar μ φ j ≤ (μ * Real.sin (μ + q) + Real.sin μ * Real.sin q) * Real.sin ((j : ℝ) * μ + φ) := by
    have b1 : Real.sin ((j : ℝ) * μ) ≤ Real.sin ((j : ℝ) * μ + φ) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) a1 (by linarith)
    have b2 : (j : ℝ) * μ * Real.cos ((j : ℝ) * μ + φ) ≤ Real.sin ((j : ℝ) * μ + φ) := by
      have cj : 0 ≤ Real.cos ((j : ℝ) * μ + φ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, a1⟩
      have b3 : (j : ℝ) * μ * Real.cos ((j : ℝ) * μ + φ) ≤ ((j : ℝ) * μ + φ) * Real.cos ((j : ℝ) * μ + φ) := mul_le_mul_of_nonneg_right (by linarith) cj
      rcases a1.lt_or_eq with h9 | h9
      · exact b3.trans (x_cos_le (by linarith) h9)
      · rw [h9, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
    have b4 := mul_le_mul_of_nonneg_left b1 (mul_pos μ0 A0).le
    have b5 := mul_le_mul_of_nonneg_left b2 (mul_pos sμ sq).le
    unfold ar gs
    rw [← hq]
    linarith
  have c3 : h * d * (μ * Real.sin (μ + q) + Real.sin μ * Real.sin q) ≤ 6 * μ * (Real.sin μ * Real.sin q) := by
    have b1 := x_cos_le q0.le (by linarith)
    have b2 := x_cos_le μ0.le (by linarith)
    have b3 := mul_le_mul_of_nonneg_left b1 (mul_pos μ0 sμ).le
    have b4 := mul_le_mul_of_nonneg_left b2 (mul_pos q0 sq).le
    have b5 : 4 * q * (Real.sin μ * Real.sin q) ≤ μ * (Real.sin μ * Real.sin q) := mul_le_mul_of_nonneg_right (by linarith) (mul_pos sμ sq).le
    rw [dq, Real.sin_add]
    linarith
  have c4 : 6 * Real.sin ψ ≤ h * Real.sin μ := by
    have b1 : 6 * ((h : ℝ) + 1) ≤ h * h := by nlinarith
    have b2 := mul_le_mul_of_nonneg_right b1 sψ.le
    have b3 := mul_le_mul_of_nonneg_left F.rat (show (0 : ℝ) ≤ h by linarith)
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < h + 1 by linarith)
    linarith
  have r0 : 0 ≤ ar μ φ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · unfold ar; rw [gs_zero]
    · exact (ar_pos P F h1 hj).le
  have hμ : 0 < (h : ℝ) * μ := by positivity
  refine le_of_mul_le_mul_left ?_ hμ
  calc (h : ℝ) * μ * ((Real.cos μ - Real.cos ψ) * ar μ φ j) ≤ (h : ℝ) * μ * (d * Real.sin ψ * ar μ φ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 r0) hμ.le
    _ = (h * d) * Real.sin ψ * (μ * ar μ φ j) := by ring
    _ ≤ (h * d) * Real.sin ψ * ((μ * Real.sin (μ + q) + Real.sin μ * Real.sin q) * Real.sin ((j : ℝ) * μ + φ)) :=
        mul_le_mul_of_nonneg_left c2 (mul_nonneg (by rw [dq]; linarith) sψ.le)
    _ = (h * d * (μ * Real.sin (μ + q) + Real.sin μ * Real.sin q)) * (Real.sin ψ * Real.sin ((j : ℝ) * μ + φ)) := by ring
    _ ≤ (6 * μ * (Real.sin μ * Real.sin q)) * (Real.sin ψ * Real.sin ((j : ℝ) * μ + φ)) := mul_le_mul_of_nonneg_right c3 (mul_pos sψ E0).le
    _ = (6 * Real.sin ψ) * (μ * (Real.sin μ * Real.sin q) * Real.sin ((j : ℝ) * μ + φ)) := by ring
    _ ≤ (h * Real.sin μ) * (μ * (Real.sin μ * Real.sin q) * Real.sin ((j : ℝ) * μ + φ)) := mul_le_mul_of_nonneg_right c4 (by positivity)
    _ = _ := by ring

include P hle in
theorem Zm_mono (F : AF h μ φ ψ) {j : ℕ} (h1 : 1 ≤ j) (hj : 2 * j + 4 ≤ h) : Zm μ φ ψ 1 ≤ Zm μ φ ψ j := by
  induction j, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ j h1 ih =>
    refine (ih (by omega)).trans ?_
    rw [Zm_step]
    have h3 := term_nonneg P hle F (by omega) (j := j + 1) (by omega)
    have h2 := sψ_pos F.hψ (j := j + 1) (by omega) (by omega)
    push_cast at h2 h3
    have := mul_nonneg h2.le (sub_nonneg.2 h3)
    linarith

theorem AF.Zm1 (F : AF h μ φ ψ) : 0 < Zm μ φ ψ 1 := by
  rw [Zm_one]
  exact mul_pos (mul_pos (mul_pos (mul_pos two_pos F.sψ) F.sμ) F.sE) F.DD_pos

include P hle in
/-- the quotients `ar j / sin (j ψ)` decrease -/
theorem quot_anti (F : AF h μ φ ψ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 2 * n + 2 ≤ h) : ar μ φ n * Real.sin ((k : ℝ) * ψ) ≤ ar μ φ k * Real.sin ((n : ℝ) * ψ) := by
  have hψ := F.hψ
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hkn ih =>
    have h1 := ih (by omega)
    have h2 := F.Zm1.le.trans (Zm_mono P hle F (j := n) (by omega) (by omega))
    unfold Zm at h2
    have s1 := sψ_pos hψ (j := n) (by omega) (by omega)
    have s2 := sψ_pos hψ (j := n + 1) (by omega) (by omega)
    have s3 := sψ_pos hψ (j := k) (by omega) (by omega)
    push_cast at s2 ⊢
    refine le_of_mul_le_mul_right ?_ s1
    have h3 := mul_le_mul_of_nonneg_right h1 s2.le
    have h4 := mul_le_mul_of_nonneg_right (sub_nonneg.1 h2) s3.le
    linarith

include P hle in
/-- **the gain at a big node** is larger than the loss -/
theorem gain_big (F : AF h μ φ ψ) {m : ℕ} (hm : 1 ≤ m) (hj : 2 * m + 4 ≤ h) :
    lam μ ψ < Real.cos μ * (ar μ φ m / ar μ φ (m + 1) - Real.sin ((m : ℝ) * ψ) / Real.sin (((m : ℝ) + 1) * ψ)) := by
  have hψ := F.hψ
  have hπ := Real.pi_pos
  have b1 := ar_pos P F (j := m + 1) (by omega) (by omega)
  have s1 := sψ_pos hψ (j := m + 1) (by omega) (by omega)
  have q := quot_anti P hle F (k := 2) (n := m + 1) (by omega) (by omega) (by omega)
  have z := Zm_mono P hle F hm hj
  have hj' : 2 * (m : ℝ) + 4 ≤ h := by exact_mod_cast hj
  have ψ0 := F.ψ0
  have a1 : ((m : ℝ) + 1) * ψ ≤ Real.pi / 2 - ψ := by
    have := mul_le_mul_of_nonneg_right hj' ψ0.le
    rw [hψ] at this; linarith
  have c1 : Real.sin (((m : ℝ) + 1) * ψ) ≤ Real.cos ψ := by
    rw [← Real.sin_pi_div_two_sub]
    have a0 : 0 ≤ ((m : ℝ) + 1) * ψ := by positivity
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a1
  push_cast at s1 q
  rw [Real.sin_two_mul, ar_two] at q
  rw [div_sub_div _ _ b1.ne' s1.ne', ← mul_div_assoc, lt_div_iff₀ (mul_pos b1 s1)]
  change _ < Real.cos μ * Zm μ φ ψ m
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left z F.cμ.le)
  rw [Zm_one]
  have K := F.key
  have sμ := F.sμ; have cμ := F.cμ; have sψ := F.sψ; have cψ := F.cψ; have sE := F.sE; have cq := F.cq; have D0 := F.DD_pos; have l0 := F.lam_pos
  have s2 : 0 < 2 * Real.sin ψ * Real.cos ψ := by positivity
  refine lt_of_mul_lt_mul_right ?_ s2.le
  have t1 : Real.sin μ * Real.cos ψ < Real.cos μ * Real.sin ψ := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := ψ - μ) F.d0 (by have := F.μ0; have := F.ψ6; linarith)
    rw [Real.sin_sub] at this; linarith
  calc lam μ ψ * (ar μ φ (m + 1) * Real.sin (((m : ℝ) + 1) * ψ)) * (2 * Real.sin ψ * Real.cos ψ)
      = (lam μ ψ * Real.sin (((m : ℝ) + 1) * ψ)) * (ar μ φ (m + 1) * (2 * Real.sin ψ * Real.cos ψ)) := by ring
    _ ≤ (lam μ ψ * Real.sin (((m : ℝ) + 1) * ψ)) * (2 * Real.sin μ * Real.cos (μ + φ / 2) * Real.sin (μ + φ) * Real.sin (((m : ℝ) + 1) * ψ)) :=
        mul_le_mul_of_nonneg_left q (mul_pos l0 s1).le
    _ = (2 * Real.sin μ * Real.sin (μ + φ)) * (lam μ ψ * Real.cos (μ + φ / 2)) * Real.sin (((m : ℝ) + 1) * ψ) ^ 2 := by ring
    _ ≤ (2 * Real.sin μ * Real.sin (μ + φ)) * (lam μ ψ * Real.cos (μ + φ / 2)) * Real.cos ψ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s1.le c1 2) (mul_pos (mul_pos (mul_pos two_pos sμ) sE) (mul_pos l0 cq)).le
    _ ≤ (2 * Real.sin μ * Real.sin (μ + φ)) * (2 * Real.sin μ * Real.sin ψ * DD μ φ ψ) * Real.cos ψ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K (mul_pos (mul_pos two_pos sμ) sE).le) (sq_nonneg _)
    _ = (4 * Real.sin μ * Real.sin (μ + φ) * Real.sin ψ * DD μ φ ψ * Real.cos ψ) * (Real.sin μ * Real.cos ψ) := by ring
    _ < (4 * Real.sin μ * Real.sin (μ + φ) * Real.sin ψ * DD μ φ ψ * Real.cos ψ) * (Real.cos μ * Real.sin ψ) := mul_lt_mul_of_pos_left t1 (by positivity)
    _ = _ := by ring

include P hle in
/-- **the gain at the end of an arm** -/
theorem gain_end (F : AF h μ φ ψ) {m : ℕ} (hm : 1 ≤ m) (hj : 2 * m + 4 ≤ h) :
    (1 + DD μ φ ψ / Real.cos (μ + φ / 2)) * (Real.sin ψ * ar μ φ (m + 1)) ≤ ar μ φ 1 * Real.sin (((m : ℝ) + 1) * ψ) := by
  have q := quot_anti P hle F (k := 2) (n := m + 1) (by omega) (by omega) (by omega)
  push_cast at q
  rw [Real.sin_two_mul, ar_two] at q
  have cq := F.cq
  have hφ := F.φ0; have h1 := F.φd; have h2 := F.d1; have h3 := F.ψ6; have h5 := F.ψ0
  have cp : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by have := F.d0; linarith [Real.pi_pos]⟩
  have e : 1 + DD μ φ ψ / Real.cos (μ + φ / 2) = Real.cos ψ * Real.cos (φ / 2) / Real.cos (μ + φ / 2) := by
    unfold DD; rw [eq_div_iff cq.ne', add_mul, div_mul_cancel₀ _ cq.ne']; ring
  rw [e, div_mul_eq_mul_div, div_le_iff₀ cq, ar_one]
  have := mul_le_mul_of_nonneg_left q cp.le
  linarith

theorem AF.gain0 (F : AF h μ φ ψ) : 0 ≤ DD μ φ ψ / Real.cos (μ + φ / 2) ∧ lam μ ψ ≤ 2 * Real.sin μ * Real.sin ψ * (DD μ φ ψ / Real.cos (μ + φ / 2)) := by
  refine ⟨div_nonneg F.DD_pos.le F.cq.le, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ F.cq]; exact F.key

/-! ### the vector on a path -/

/-- the vector on a path -/
noncomputable def pk (h : ℕ) (μ φ : ℝ) (j : ℕ) : ℝ := gs μ φ ((h : ℝ) / 2) (Real.sin φ) j

theorem pk_zero (h : ℕ) (μ φ : ℝ) : pk h μ φ 0 = 0 := gs_zero _ _ _ _

theorem pk_rec (h : ℕ) (μ φ : ℝ) (k : ℕ) :
    Real.sin ((k : ℝ) * μ + φ) * pk h μ φ (k + 2) + Real.sin (((k : ℝ) + 2) * μ + φ) * pk h μ φ k + 2 * Real.sin μ * pk h μ φ 1 =
      2 * Real.sin (((k : ℝ) + 1) * μ + φ) * pk h μ φ (k + 1) + 4 * Real.sin μ * Real.sin (φ / 2) ^ 2 * (((h : ℝ) / 2 - 1) * Real.sin μ - Real.sin (μ + φ)) := by
  unfold pk
  rw [gs_rec]
  congr 1
  obtain ⟨c1, c2⟩ := cos_dbl φ
  have p := Real.sin_sq_add_cos_sq (φ / 2)
  rw [Real.cos_add, Real.sin_add, c1, c2]
  linear_combination (-8 * Real.sin μ ^ 2 * Real.sin (φ / 2) ^ 2) * p

include P in
theorem pk_symm {k : ℕ} (hk : k ≤ h) : pk h μ φ (h - k) = pk h μ φ k := by
  have h1 : (h : ℝ) * μ = Real.pi - 2 * φ := by linarith [P.sum]
  unfold pk gs
  rw [Nat.cast_sub hk, show ((h : ℝ) - k) * μ = Real.pi - ((k : ℝ) * μ + φ + φ) by rw [sub_mul, h1]; ring,
    show Real.pi - ((k : ℝ) * μ + φ + φ) + φ = Real.pi - ((k : ℝ) * μ + φ) by ring, Real.sin_pi_sub, Real.cos_pi_sub]
  have e : Real.sin ((k : ℝ) * μ) = Real.sin ((k : ℝ) * μ + φ) * Real.cos φ - Real.cos ((k : ℝ) * μ + φ) * Real.sin φ := by rw [← Real.sin_sub]; congr 1; ring
  rw [e, Real.sin_add ((k : ℝ) * μ + φ) φ]; ring

include P in
theorem pk_pos (h2 : 2 ≤ h) {k : ℕ} (h1 : 1 ≤ k) (hk : k < h) : 0 < pk h μ φ k := by
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have m0 := P.mu; have p0 := P.ph; have := P.sum
  have sφ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi p0.le (by nlinarith)
  rcases Nat.lt_or_ge h (2 * k) with h9 | h9
  · rw [← pk_symm P hk.le]; exact gs_pos P (by linarith) sφ (by omega) (by omega)
  · exact gs_pos P (by linarith) sφ h1 h9

include P hle in
/-- the surplus on a path is positive for `h ≥ 5` -/
theorem pk_gain (h5 : 5 ≤ h) : 0 < 4 * Real.sin μ * Real.sin (φ / 2) ^ 2 * (((h : ℝ) / 2 - 1) * Real.sin μ - Real.sin (μ + φ)) := by
  have h5' : (5 : ℝ) ≤ h := by exact_mod_cast h5
  have m0 := P.mu; have p0 := P.ph; have hs := P.sum
  have hπ := Real.pi_pos
  have hm := mul_le_mul_of_nonneg_right h5' m0.le
  have sμ : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)
  have cμ : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b1 := x_cos_le m0.le (by linarith)
  have b2 := Real.sin_lt p0
  have b3 : Real.sin (μ + φ) < 3 / 2 * Real.sin μ := by
    rw [Real.sin_add]
    have c1 := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) sμ.le
    have c2 := mul_lt_mul_of_pos_left b2 cμ
    have c3 := mul_le_mul_of_nonneg_left hle cμ.le
    linarith
  have b4 := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 2 ≤ h / 2 - 1 by linarith) sμ.le
  exact mul_pos (by positivity) (by linarith)

end Num

end Part2

/-! ## Part 3. The row of a leaf at a multiple edge -/

section Part3
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (Gm Gm_form Gm_symm Gm_nonneg lv_skip per_fun Arm Lk Lk_pos adj_of_Gm two_sum)

/-! ## The row of a leaf at a multiple edge -/

section Leaf
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))
variable {e : ℕ → B} {a : ℕ}

include hω hM in
/-- the product of the root of a place and the vector of a later place is not positive -/
theorem sgn_le {p q : ℕ} {i j : B} (hi : bit χ i = p % 2) (hj : bit χ j = q % 2) (h1 : p < q) (h2 : q ≤ p + χ.order) : ⟪rt cs χ (p, i), lv cs χ ω (q, j)⟫ ≤ 0 := by
  rw [antisym cs χ hω hi hj, neg_nonpos]
  rcases (by omega : q = p + 1 ∨ q = p + 2 ∨ p + 2 < q) with rfl | rfl | h3
  · rw [show p + 2 = p + 1 + 1 from rfl, lv_skip hω (q := p + 1) (i := i) (by omega), pr_same cs χ hω]; split_ifs <;> norm_num
  · rw [pr_same cs χ hω]; split_ifs <;> norm_num
  · exact sgn cs χ hω hM (x := (q, j)) (y := (p + 2, i)) hj (by show bit χ i = (p + 2) % 2; omega) h3 (by show q + 1 ≤ p + 2 + χ.order; omega)

include hω hM hs1 hs2 in
/-- **the carrier of a leaf**: `q` is a leaf, joined with `Γ = g` to the end `p = e_(a+1)` of the arm `e_1, …, e_a`, and `p` has no further neighbours -/
theorem leaf_carrier (A : Arm M e a) (ha : 1 ≤ a) {q : B} {g : ℝ} (g0 : 0 < g) (hg : Gm M q (e (a + 1)) = g) (hq : ∀ j, j ≠ e (a + 1) → Gm M q j = 0)
    (hpa : Gm M (e (a + 1)) (e a) = 1) (hp : ∀ j, j ≠ e a → j ≠ q → Gm M (e (a + 1)) j = 0) (hval : g ^ 2 = 2 ∨ g ^ 2 = g + 1) (hlen : 2 * a + 4 ≤ χ.order)
    {s : ℕ} (hi : bit χ q = s % 2) (hs' : χ.order ≤ s + 1) :
    ∃ X b, CarrierAt cs χ ω (s + 1) q X b ∧ ∀ x ∈ X, x.2 = e 1 ∨ x.2 = st (e 1) := by
  obtain ⟨p, hpe⟩ : ∃ p, p = e (a + 1) := ⟨_, rfl⟩
  have hbit := A.bits χ (a + 1) (by omega) (by omega)
  rw [← hpe] at hg hq hpa hp hbit
  have hle := bit_le χ (e 1)
  have hst := hs1 (e 1)
  have hle' := bit_le χ (st (e 1))
  have hgqp : Gm M p q = g := by rw [Gm_symm]; exact hg
  have nqp : q ≠ p := (adj_of_Gm (by rw [hg]; exact g0.ne')).1
  have hbp : bit χ q + bit χ p = 1 := bit_adj χ nqp (adj_of_Gm (by rw [hg]; exact g0.ne')).2
  have neq : e a ≠ q := fun h => by
    rw [h, hgqp] at hpa
    rw [hpa] at hval; norm_num at hval
  -- the waves
  have wq : ∀ σ, bit χ q = σ % 2 → lv cs χ ω (σ, q) + lv cs χ ω (σ + 2, q) = g • lv cs χ ω (σ + 1, p) := fun σ h => by
    rw [FANRAD.wave hω h, Finset.sum_eq_single p (fun j _ hj => by rw [hq j hj, zero_smul]) (fun h => absurd (Finset.mem_univ p) h), hg]
  have wp : ∀ σ, bit χ p = σ % 2 → lv cs χ ω (σ, p) + lv cs χ ω (σ + 2, p) = lv cs χ ω (σ + 1, e a) + g • lv cs χ ω (σ + 1, q) := fun σ h => by
    rw [FANRAD.wave hω h, Finset.sum_eq_add (e a) q neq (fun j _ hj => by rw [hp j hj.1 hj.2, zero_smul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
      hpa, hgqp, one_smul]
  have E1 : g • lv cs χ ω (s, q) = lv cs χ ω (s + 1, p) + lv cs χ ω (s + 1 - (a + 2), e 1) := by
    have I1 := A.I (χ := χ) hω a le_rfl (s + 1 - (a + 2)) (by omega)
    rw [Lk_pos (by omega), Lk_pos ha, ← hpe, show s + 1 - (a + 2) + a + 1 = s by omega] at I1
    have w := wp (s + 1 - (a + 2) + a) (by omega)
    rw [show s + 1 - (a + 2) + a + 2 = s + 1 by omega, show s + 1 - (a + 2) + a + 1 = s by omega] at w
    rw [← I1]
    have : g • lv cs χ ω (s, q) = lv cs χ ω (s + 1 - (a + 2) + a, p) + lv cs χ ω (s + 1, p) - lv cs χ ω (s, e a) := by rw [w]; abel
    rw [this]; abel
  have E2 : ∀ σ, bit χ q = σ % 2 → g • lv cs χ ω (σ + 2, q) = lv cs χ ω (σ + 1, p) + lv cs χ ω (σ + 3 + a, e 1) := fun σ h => by
    have I2 := A.II (χ := χ) hω a le_rfl (σ + 2) (by omega)
    rw [Lk_pos (by omega), Lk_pos ha, ← hpe] at I2
    have w := wp (σ + 1) (by omega)
    rw [show σ + 3 + a = σ + 2 + 1 + a by omega, ← I2]
    have : g • lv cs χ ω (σ + 2, q) = lv cs χ ω (σ + 1, p) + lv cs χ ω (σ + 1 + 2, p) - lv cs χ ω (σ + 1 + 1, e a) := by rw [w]; abel
    rw [this]; abel
  have hx' : lv cs χ ω (s + 3 + a, e 1) = -lv cs χ ω (s + 1 + (a + 2) - χ.order, st (e 1)) := by
    have := hs2 (e 1) (s + 1 + (a + 2) - χ.order) (by omega)
    rwa [show s + 1 + (a + 2) - χ.order + χ.order = s + 3 + a by omega] at this
  have hr' : rt cs χ (s + 3 + a, e 1) = -rt cs χ (s + 1 + (a + 2) - χ.order, st (e 1)) := by
    have := rt_star cs χ hω hs1 hs2 (e 1) (s + 1 + (a + 2) - χ.order) (by omega)
    rwa [show s + 1 + (a + 2) - χ.order + χ.order = s + 3 + a by omega] at this
  -- the product of the two places
  have r1 : rt cs χ (s + 3 + a, e 1) = g • rt cs χ (s + 2, q) - rt cs χ (s + 1, p) := by
    have a1 := two_rt cs χ hω (q := s + 3 + a) (j := e 1) (by omega)
    have a2 := two_rt cs χ hω (q := s + 2) (j := q) (by omega)
    have a3 := two_rt cs χ hω (q := s + 1) (j := p) (by omega)
    have b1 := E2 s hi
    have b2 := E2 (s + 2) (by omega)
    rw [show s + 2 + 3 + a = s + 3 + a + 2 by omega] at b2
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    show (2 : ℝ) • rt cs χ (s + 3 + a, e 1) = (2 : ℝ) • (g • rt cs χ (s + 2, q) - rt cs χ (s + 1, p))
    rw [smul_sub, smul_comm, a1, a2, a3, smul_sub, b1, b2]
    rw [show s + 2 + 1 = s + 1 + 2 by omega]; abel
  have v1 : ⟪rt cs χ (s + 1, p), lv cs χ ω (s + 1, p)⟫ = 1 := by rw [pr_same cs χ hω, ite_eq_left rfl]
  have v2 : ⟪rt cs χ (s + 1, p), lv cs χ ω (s, q)⟫ = g := by
    have h1 := up_eq (cs := cs) (χ := χ) hω (j := p) hi
    rw [Gm_form, hg, map_add, show s + 2 = s + 1 + 1 from rfl, lv_skip hω (q := s + 1) (i := q) (by omega), pr_same cs χ hω, ite_eq_right nqp.symm, add_zero] at h1
    exact h1
  have v3 : ⟪rt cs χ (s + 2, q), lv cs χ ω (s + 1, p)⟫ = g := by
    have h1 := up_eq (cs := cs) (χ := χ) hω (s := s + 1) (i := p) (j := q) (by omega)
    rw [Gm_form, hgqp, map_add, show s + 1 + 2 = s + 1 + 1 + 1 from rfl, lv_skip hω (q := s + 1 + 1) (i := p) (by omega), pr_same cs χ hω, ite_eq_right nqp, add_zero] at h1
    exact h1
  have v4 : ⟪rt cs χ (s + 2, q), lv cs χ ω (s, q)⟫ = g ^ 2 - 1 := by
    have h1 : lv cs χ ω (s, q) = g • lv cs χ ω (s + 1, p) - lv cs χ ω (s + 2, q) := by rw [← wq s hi]; abel
    rw [h1, map_sub, map_smul, v3, pr_same cs χ hω, ite_eq_left rfl, smul_eq_mul]; ring
  have cc : ⟪rt cs χ (s + 1 + (a + 2) - χ.order, st (e 1)), lv cs χ ω (s + 1 - (a + 2), e 1)⟫ = -(g ^ 4 - 3 * g ^ 2 + 1) := by
    have h1 : lv cs χ ω (s + 1 - (a + 2), e 1) = g • lv cs χ ω (s, q) - lv cs χ ω (s + 1, p) := by rw [E1]; abel
    have h2 : ⟪rt cs χ (s + 3 + a, e 1), lv cs χ ω (s + 1 - (a + 2), e 1)⟫ = g ^ 4 - 3 * g ^ 2 + 1 := by
      rw [r1, h1]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [v1, v2, v3, v4]; ring
    rw [hr', map_neg, LinearMap.neg_apply] at h2
    linarith
  have cmpBA : (s + 1 + (a + 2) - χ.order, st (e 1)) ≠ (s + 1 - (a + 2), e 1) → ⟪rt cs χ (s + 1 + (a + 2) - χ.order, st (e 1)), lv cs χ ω (s + 1 - (a + 2), e 1)⟫ = 0 := by
    intro hne
    rcases hval with h2 | h2
    · exfalso
      have c1 : ⟪rt cs χ (s + 1 + (a + 2) - χ.order, st (e 1)), lv cs χ ω (s + 1 - (a + 2), e 1)⟫ = 1 := by
        rw [cc, show g ^ 4 = (g ^ 2) ^ 2 by ring, h2]; norm_num
      rcases Nat.lt_or_ge (s + 1 + (a + 2) - χ.order) (s + 1 - (a + 2)) with h3 | h3
      · have := sgn_le hω hM (p := s + 1 + (a + 2) - χ.order) (q := s + 1 - (a + 2)) (i := st (e 1)) (j := e 1) (χ := χ) (by omega) (by omega) h3 (by omega)
        linarith
      · have h4 : s + 1 + (a + 2) - χ.order = s + 1 - (a + 2) := by omega
        rw [h4, pr_same cs χ hω] at c1
        by_cases h5 : st (e 1) = e 1
        · exact hne (by rw [h4, h5])
        · rw [ite_eq_right h5] at c1; norm_num at c1
    · rw [cc, show g ^ 4 = (g ^ 2) ^ 2 by ring, h2]; linear_combination -h2
  refine ⟨{(s + 1 - (a + 2), e 1), (s + 1 + (a + 2) - χ.order, st (e 1))},
    fun z => g⁻¹ * ((if z = (s + 1 - (a + 2), e 1) then 1 else 0) + (if z = (s + 1 + (a + 2) - χ.order, st (e 1)) then 1 else 0)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨by show s + 1 ≤ s + 1 - (a + 2) + χ.order; omega, by show s + 1 - (a + 2) ≤ s + 1 + 1; omega⟩
    · rw [Finset.mem_singleton.1 hx]
      exact ⟨by show s + 1 ≤ s + 1 + (a + 2) - χ.order + χ.order; omega, by show s + 1 + (a + 2) - χ.order ≤ s + 1 + 1; omega⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · show bit χ (e 1) = (s + 1 - (a + 2)) % 2; omega
    · rw [Finset.mem_singleton.1 hx]; show bit χ (st (e 1)) = (s + 1 + (a + 2) - χ.order) % 2; omega
  · intro x hx y hy hxy hle2
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · rw [Finset.mem_singleton.1 hy] at hxy hle2 ⊢
      have h5 : s + 1 - (a + 2) ≤ s + 1 + (a + 2) - χ.order := hle2
      have h6 : s + 1 + (a + 2) - χ.order = s + 1 - (a + 2) := by omega
      rw [h6, pr_same cs χ hω, ite_eq_right]
      intro h7; exact hxy (by rw [h6, ← h7])
    · rw [Finset.mem_singleton.1 hx] at hxy ⊢; exact cmpBA hxy
    · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
  · intro x hx
    refine mul_pos (inv_pos.2 g0) ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [ite_eq_left rfl]; split_ifs <;> norm_num
    · rw [Finset.mem_singleton.1 hx, ite_eq_left (rfl : (s + 1 + (a + 2) - χ.order, st (e 1)) = _)]; split_ifs <;> norm_num
  · simp only [mul_smul]
    rw [← Finset.smul_sum, two_sum, Nat.add_sub_cancel]
    have h8 : lv cs χ ω (s + 1 + (a + 2) - χ.order, st (e 1)) = -lv cs χ ω (s + 3 + a, e 1) := by rw [hx', neg_neg]
    rw [h8, eq_inv_smul_iff₀ g0.ne', smul_sub, E1, show s + 1 + 1 = s + 2 from rfl, E2 s hi]
    abel
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.1 hx]; exact Or.inr rfl

variable {μ φ : ℝ} (P0 : Par χ.order μ φ)
variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

include hω he in
/-- the sine part of the Perron function on a carrier -/
theorem perron_sin {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) :
    2 * Real.sin (Real.pi / χ.order) * v i = ∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * (Real.pi / χ.order))) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, Q, hPQ⟩ := per_fun (cs := cs) (χ := χ) hω he (((s : ℝ) + 1) * ψ)
  rw [← hψ] at hPQ ⊢
  have Q1 := (hPQ s i hi).2
  have Q2 := (hPQ (s + 2) i (by omega)).2
  push_cast at Q1 Q2
  rw [show (s : ℝ) * ψ - (s + 1) * ψ = -ψ by ring, Real.sin_neg] at Q1
  rw [show ((s : ℝ) + 2) * ψ - (s + 1) * ψ = ψ by ring] at Q2
  have h1 := congrArg Q C.eq
  rw [Nat.add_sub_cancel, map_sub, Q1, show s + 1 + 1 = s + 2 from rfl, Q2, map_sum] at h1
  have h2 : ∑ x ∈ X, Q (b x • lv cs χ ω x) = -∑ x ∈ X, b x * (v x.2 * Real.sin (((s : ℝ) + 1 - x.1) * ψ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1, x.2) from rfl, (hPQ x.1 x.2 (C.plc x hx)).2,
      show (x.1 : ℝ) * ψ - (s + 1) * ψ = -(((s : ℝ) + 1 - x.1) * ψ) by ring, Real.sin_neg]; ring
  rw [h2] at h1
  linarith

include P0 hω hM hv he in
/-- **the row of a node whose carrier lies on nodes with a gain** -/
theorem gain_row {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    {y : B → ℝ} (hy : ∀ j, v j ≤ y j) {G : ℝ} (G0 : 0 ≤ G) (hG : ∀ x ∈ X, (1 + G) * v x.2 ≤ y x.2) :
    (2 - FANRAD.lam μ (Real.pi / χ.order) + 2 * Real.sin μ * Real.sin (Real.pi / χ.order) * G) * v i ≤ ∑ j, entM cs χ μ φ ω (s + 1) X b i j * y j := by
  have hT := C.times hω hM hi hs hs'
  have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
  have R1 := row_perron P0 hω hM hv he C hi hs hs'
  have R2 := row_sum P0 hω hM C hi hs hs' v
  rw [row_sum P0 hω hM C hi hs hs' y]
  have S := perron_sin hω he C hi
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
  rw [← hψ] at R1 S ⊢
  have r0 : ∀ x ∈ X, 0 ≤ Real.sin μ * b x := fun x hx => mul_nonneg s0.le (C.pos x hx).le
  have r1 : ∀ x ∈ X, 0 ≤ Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := fun x hx => div_nonneg (r0 x hx) (sin_tu P0 (hT x hx).1 (hT x hx).2).1.le
  have r2 : ∀ x ∈ X, Real.sin μ * b x ≤ Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) := fun x hx => by
    rw [le_div_iff₀ (sin_tu P0 (hT x hx).1 (hT x hx).2).1]
    exact mul_le_of_le_one_right (r0 x hx) (Real.sin_le_one _)
  have a1 : ∑ j, pcM cs χ μ φ ω s X b i j * v j ≤ ∑ j, pcM cs χ μ φ ω s X b i j * y j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (pc_eq P0 hω hM C hi hs hs' j).2.1
  have a2 : ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * v x.2 + G * ∑ x ∈ X, Real.sin μ * b x * v x.2 ≤ ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * y x.2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have b1 := mul_le_mul_of_nonneg_left (hG x hx) (r1 x hx)
    have b2 := mul_le_mul_of_nonneg_right (r2 x hx) (mul_nonneg G0 (hv x.2).le)
    linarith
  have a3 : 2 * Real.sin μ * Real.sin ψ * v i ≤ ∑ x ∈ X, Real.sin μ * b x * v x.2 := by
    have : 2 * Real.sin μ * Real.sin ψ * v i = Real.sin μ * (2 * Real.sin ψ * v i) := by ring
    rw [this, S, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have := mul_le_mul_of_nonneg_left (Real.sin_le_one (((s : ℝ) + 1 - x.1) * ψ)) (mul_nonneg (r0 x hx) (hv x.2).le)
    linarith
  have a4 : 0 ≤ ∑ x ∈ X, Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x) * v x.2 * (1 - Real.cos (tu μ φ (s + 1) x - ((s : ℝ) + 1 - x.1) * ψ)) :=
    Finset.sum_nonneg fun x hx => mul_nonneg (mul_nonneg (r1 x hx) (hv x.2).le) (sub_nonneg.2 (Real.cos_le_one _))
  have a5 := mul_le_mul_of_nonneg_left a3 G0
  rw [R2] at R1
  have a6 : 2 - FANRAD.lam μ ψ = 2 * Real.cos μ * Real.cos ψ + 2 * Real.sin μ * Real.sin ψ := by unfold FANRAD.lam; ring
  rw [a6]
  linarith

end Leaf

end Part3

/-! ## Part 4. The test vectors and the spectral radius -/

section Part4
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (Gm Gm_form Gm_symm Gm_nonneg Arm adj_of_Gm sψ_pos Dg Dq Big Simp D1 D2 D3 Full)

/-! ## The test vector -/

section Test
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- the facts on the matrix `N` that the test vector uses; `st` is the opposite node, `v` is the Perron vector -/
structure NfM (M : CoxeterMatrix B) (h : ℕ) (μ φ ψ : ℝ) (v : B → ℝ) (st : B → B) (N : Matrix B B ℝ) : Prop where
  per : ∀ i, (2 - FANRAD.lam μ ψ) * v i ≤ ∑ j, N i j * v j
  dom : h % 2 = 0 → ∀ i, (∀ j, F13.OddJoined M i j → v j ≤ v i) → ∀ j, Real.cos μ * Gm M i j ≤ N i j
  arm : ∀ (e : ℕ → B) (m : ℕ), Arm M e m → ∀ k, 1 ≤ k → k ≤ m → 2 * k ≤ h → ∀ y : B → ℝ,
    Real.sin ((k : ℝ) * μ + φ) * ∑ j, N (e k) j * y j =
      Real.sin (((k : ℝ) - 1) * μ + φ) * y (e (k + 1)) + (if 2 ≤ k then Real.sin (((k : ℝ) + 1) * μ + φ) * y (e (k - 1)) else 0) + Real.sin μ * (y (e 1) + y (st (e 1)))
  leaf : ∀ (e : ℕ → B) (a : ℕ) (q : B) (g : ℝ), Arm M e a → 1 ≤ a → 2 * a + 4 ≤ h → 0 < g → Gm M q (e (a + 1)) = g → (∀ j, j ≠ e (a + 1) → Gm M q j = 0) →
    Gm M (e (a + 1)) (e a) = 1 → (∀ j, j ≠ e a → j ≠ q → Gm M (e (a + 1)) j = 0) → (g ^ 2 = 2 ∨ g ^ 2 = g + 1) →
    ∀ y : B → ℝ, (∀ j, v j ≤ y j) → ∀ G : ℝ, 0 ≤ G → (1 + G) * v (e 1) ≤ y (e 1) → (1 + G) * v (st (e 1)) ≤ y (st (e 1)) →
      (2 - FANRAD.lam μ ψ + 2 * Real.sin μ * Real.sin ψ * G) * v q ≤ ∑ j, N q j * y j
  nn : ∀ i j, 0 ≤ N i j
  star : ∀ i j, Gm M (st i) (st j) = Gm M i j
  stst : ∀ i, st (st i) = i
  vst : ∀ i, v (st i) = v i
  cnj : ∀ i, F13.OddJoined M i (st i)
  par : ∀ i, st i = i → h % 2 = 0

variable {e : ℕ → B} {m : ℕ} {st : B → B} {v : B → ℝ} {h : ℕ} {μ φ ψ : ℝ}

/-- **the case of a path**: no big node -/
theorem path_case {N : Matrix B B ℝ} (G : Dg M v (2 * Real.cos ψ)) (F : NfM M h μ φ ψ v st N) (h5 : 5 ≤ h) (P : Par h μ φ) (hle : 2 * φ ≤ μ) (hψ : (h : ℝ) * ψ = Real.pi)
    (hB : ∀ b, ¬ Big M b) : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
  classical
  have h2 : 2 ≤ h := by omega
  have h5' : (5 : ℝ) ≤ h := by exact_mod_cast h5
  have ψe : ψ = Real.pi / h := by field_simp; linarith
  have kap : 2 * Real.cos ψ = 2 * Real.cos (Real.pi / h) := by rw [ψe]
  have hs : ∀ i, Simp M i := fun i => by
    by_contra h
    obtain ⟨p, -, -, hp⟩ := G.leaf (hB i) h
    exact hB p hp
  obtain ⟨i₀⟩ : Nonempty B := Fintype.card_pos_iff.1 (by have := G.card; omega)
  obtain ⟨e₀, m₀, hm₀, A₀, -, -⟩ := G.arm (hB i₀) (hs i₀)
  obtain ⟨e₁, m₁, h1, -, -, h3⟩ := FANRAD.Arm.up G h2 kap h e₀ m₀ hm₀ A₀ (by omega)
  have F₁ : Full M e₁ m₁ := h3.resolve_left (hB _)
  have ord₁ := F₁.order G h2 hψ (by omega)
  have s0 : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi P.mu (by
    have := mul_le_mul_of_nonneg_right h5' P.mu.le; have := P.sum; have := P.ph; have := P.mu; linarith)
  have pp : ∀ k, 1 ≤ k → k < h → 0 < pk h μ φ k := fun k h7 h8 => pk_pos P h2 h7 h8
  -- the largest value over all full paths
  have fin : ∀ i, {r : ℝ | ∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ k ≤ m + 1 ∧ e k = i ∧ r = pk h μ φ k}.Finite := fun i => by
    refine ((Finset.range h).image fun k => pk h μ φ k).finite_toSet.subset ?_
    rintro r ⟨e, m, k, hm, F', h7, h8, -, rfl⟩
    have := F'.order G h2 hψ hm
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  have ex : ∀ i, ∃ r : ℝ, (∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ k ≤ m + 1 ∧ e k = i ∧ r = pk h μ φ k) ∧ ∀ e m k, 1 ≤ m → Full M e m → 1 ≤ k → k ≤ m + 1 → e k = i → pk h μ φ k ≤ r := fun i => by
    obtain ⟨k, h7, h8, h9⟩ := F₁.all G (by omega) i
    obtain ⟨r, hr, hmax⟩ := Set.exists_max_image _ id (fin i) ⟨_, e₁, m₁, k, by omega, F₁, h7, h8, h9, rfl⟩
    exact ⟨r, hr, fun e m k a1 a2 a3 a4 a5 => hmax _ ⟨e, m, k, a1, a2, a3, a4, a5, rfl⟩⟩
  choose y yr ym using ex
  have strict : ∀ i, 2 * y i < ∑ j, N i j * y j := fun i => by
    obtain ⟨e, m, k, hm, F', h7, h8, h9, hy⟩ : ∃ e m k, 1 ≤ m ∧ Full M e m ∧ 1 ≤ k ∧ 2 * k ≤ h ∧ e k = i ∧ y i = pk h μ φ k := by
      obtain ⟨e, m, k, hm, F', h7, h8, h9, hy⟩ := yr i
      have o := F'.order G h2 hψ hm
      rcases Nat.lt_or_ge h (2 * k) with h10 | h10
      · refine ⟨fun k => e (m + 2 - k), m, h - k, hm, F'.rev hm, by omega, by omega, ?_, ?_⟩
        · show e (m + 2 - (h - k)) = i
          rw [show m + 2 - (h - k) = k by omega]; exact h9
        · rw [hy, pk_symm P (by omega)]
      · exact ⟨e, m, k, hm, F', h7, h10, h9, hy⟩
    have o := F'.order G h2 hψ hm
    have row := F.arm e m F'.1 k h7 (by omega) h8 y
    rw [h9] at row
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have t1 := ym _ e m (k + 1 + 1) hm F' (by omega) (by omega) rfl
    have t3 := ym _ e m 1 hm F' le_rfl (by omega) rfl
    have t4 := ym _ (fun k => st (e k)) m 1 hm (F'.star F.star F.stst) le_rfl (by omega) rfl
    have p1 := P.sinE (j := k) (by omega)
    have p2 := P.sinE (j := k + 1) (by omega)
    have p3 := P.sinE (j := k + 2) (by omega)
    have hrec := pk_rec h μ φ k
    have hone := pk_gain P hle h5
    push_cast at p2 p3 row
    rw [show (k : ℝ) + 1 - 1 = k by ring, show (k : ℝ) + 1 + 1 = k + 2 by ring] at row
    have t2 : Real.sin (((k : ℝ) + 2) * μ + φ) * pk h μ φ k ≤ if 1 ≤ k then Real.sin (((k : ℝ) + 2) * μ + φ) * y (e k) else 0 := by
      by_cases h10 : 1 ≤ k
      · rw [ite_eq_left h10]
        exact mul_le_mul_of_nonneg_left (ym _ e m k hm F' (by omega) (by omega) rfl) p3.le
      · rw [ite_eq_right h10, show k = 0 by omega, pk_zero, mul_zero]
    have u1 := mul_le_mul_of_nonneg_left t1 p1.le
    have u3 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) s0.le
    refine lt_of_mul_lt_mul_left ?_ p2.le
    rw [row, hy]
    rw [show k + 1 + 1 = k + 2 from rfl] at u1 ⊢
    linarith
  refine ⟨y, i₀, fun i => ?_, fun i => (strict i).le, strict i₀⟩
  obtain ⟨e, m, k, hm, F', h7, h8, -, hy⟩ := yr i
  have o := F'.order G h2 hψ hm
  rw [hy]; exact (pp k h7 (by omega)).le

set_option maxHeartbeats 2000000 in
/-- **the case with a big node** -/
theorem big_case {N : Matrix B B ℝ} (G : Dg M v (2 * Real.cos ψ)) (F : NfM M h μ φ ψ v st N) (h2 : 2 ≤ h) (P : Par h μ φ) (hle : 2 * φ ≤ μ) (hψ : (h : ℝ) * ψ = Real.pi)
    (hb0 : ∃ b, Big M b) : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
  classical
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have ψe : ψ = Real.pi / h := by field_simp; linarith
  have kap : 2 * Real.cos ψ = 2 * Real.cos (Real.pi / h) := by rw [ψe]
  obtain ⟨b₀, hb₀⟩ := hb0
  have bdom : ∀ b, Big M b → ∀ j, F13.OddJoined M b j → v j ≤ v b := fun b hb j hj => by
    rcases G.big_max hb hj with h | h
    · exact (congrArg v h).le
    · exact h.le
  have bst : ∀ b, Big M b → st b = b := fun b hb => by
    rcases G.big_max hb (F.cnj b) with h | h
    · exact h
    · rw [F.vst] at h; exact absurd h (lt_irrefl _)
  have hev : h % 2 = 0 := F.par b₀ (bst b₀ hb₀)
  -- the simple neighbours of a big node are ends of arms
  have nbr : ∀ b a, Big M b → Gm M b a = 1 → ∃ (e : ℕ → B) (m : ℕ), 1 ≤ m ∧ Arm M e m ∧ e m = a ∧ e (m + 1) = b ∧ 2 * m + 4 ≤ h := by
    intro b a hb hab
    have hab' : Gm M a b = 1 := by rw [G.symm]; exact hab
    have ha := G.big_simple hb hab
    obtain ⟨e, m, k, h1, hk, hek, A, hB⟩ := G.arm_big h2 kap hb₀ ha (G.simp_of ha hab')
    have row := A k h1 hk b
    rw [hek, hab'] at row
    have h3 : b = e (k + 1) := by
      by_contra h4
      rw [ite_eq_right h4, zero_add] at row
      by_cases h5 : 2 ≤ k ∧ b = e (k - 1)
      · exact A.Dle G (k := k - 1) (by omega) (by omega) (h5.2 ▸ hb)
      · rw [ite_eq_right h5] at row; norm_num at row
    have h4 : k = m := by
      by_contra h5
      exact A.Dle G (k := k + 1) (by omega) (by omega) (h3 ▸ hb)
    subst h4
    exact ⟨e, k, h1, A, hek, h3.symm, A.len G h2 kap h1 hB⟩
  have h6 : 6 ≤ h := by
    obtain ⟨a, ha⟩ := G.big_nbr hb₀
    obtain ⟨e, m, h1, -, -, -, h3⟩ := nbr b₀ a hb₀ ha
    omega
  have Q := mkAF P hψ h6 hle
  have s0 := Q.sμ; have c0 := Q.cμ; have S0 := Q.sψ
  -- the largest value over all arms
  have fin : ∀ i, {r : ℝ | ∃ e m k, 1 ≤ k ∧ k ≤ m ∧ Arm M e m ∧ Big M (e (m + 1)) ∧ e k = i ∧ r = v (e (m + 1)) * (ar μ φ k / ar μ φ (m + 1))}.Finite := fun i => by
    refine ((Finset.univ ×ˢ (Finset.range h ×ˢ Finset.range h)).image fun x : B × ℕ × ℕ => v x.1 * (ar μ φ x.2.2 / ar μ φ (x.2.1 + 1))).finite_toSet.subset ?_
    rintro r ⟨e, m, k, h1, hk, A, -, -, rfl⟩
    have := A.lt G h2 kap
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(e (m + 1), m, k), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_range.2 (by show m < h; omega), Finset.mem_range.2 (by show k < h; omega)⟩⟩, rfl⟩)
  have ex : ∀ i, ∃ r : ℝ, (Big M i → r = v i) ∧
      (¬ Big M i → Simp M i → (∃ e m k, 1 ≤ k ∧ k ≤ m ∧ Arm M e m ∧ Big M (e (m + 1)) ∧ e k = i ∧ r = v (e (m + 1)) * (ar μ φ k / ar μ φ (m + 1))) ∧
        ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → Big M (e (m + 1)) → e k = i → v (e (m + 1)) * (ar μ φ k / ar μ φ (m + 1)) ≤ r) ∧
      (¬ Big M i → ¬ Simp M i → r = v i) := fun i => by
    by_cases hB : Big M i
    · exact ⟨v i, fun _ => rfl, fun h => absurd hB h, fun h => absurd hB h⟩
    by_cases hS : Simp M i
    · obtain ⟨e, m, k, h1, hk, hek, A, hB'⟩ := G.arm_big h2 kap hb₀ hB hS
      obtain ⟨r, hr, hmax⟩ := Set.exists_max_image _ id (fin i) ⟨_, e, m, k, h1, hk, A, hB', hek, rfl⟩
      exact ⟨r, fun h => absurd h hB, fun _ _ => ⟨hr, fun e m k h1 hk A hB' hek => hmax _ ⟨e, m, k, h1, hk, A, hB', hek, rfl⟩⟩, fun _ h => absurd hS h⟩
    · exact ⟨v i, fun h => absurd h hB, fun _ h => absurd h hS, fun _ _ => rfl⟩
  choose y yB yS yL using ex
  have yA : ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → Big M (e (m + 1)) → v (e (m + 1)) * (ar μ φ k / ar μ φ (m + 1)) ≤ y (e k) := fun e m k h1 hk A hB =>
    (yS _ (A.Dle G h1 hk) (G.simp_of (A.Dle G h1 hk) (A.one G h1 hk))).2 e m k h1 hk A hB rfl
  have vA : ∀ e m k, 1 ≤ k → k ≤ m → Arm M e m → v (e k) * Real.sin (((m : ℝ) + 1) * ψ) = v (e (m + 1)) * Real.sin ((k : ℝ) * ψ) := fun e m k h1 hk A => by
    have a1 := A.sin G kap k h1 (by omega)
    have a2 := A.sin G kap (m + 1) (by omega) le_rfl
    rw [← ψe] at a1 a2
    push_cast at a2
    refine mul_right_cancel₀ S0.ne' ?_
    linear_combination Real.sin (((m : ℝ) + 1) * ψ) * a1 - Real.sin ((k : ℝ) * ψ) * a2
  have Sm : ∀ m, 2 * m + 4 ≤ h → 0 < Real.sin (((m : ℝ) + 1) * ψ) := fun m hm => by
    have := sψ_pos hψ (j := m + 1) (by omega) (by omega)
    push_cast at this; exact this
  have yV : ∀ i, v i ≤ y i := fun i => by
    by_cases hi : Big M i
    · exact (yB i hi).ge
    by_cases hs : Simp M i
    · obtain ⟨e, m, k, h1, hk, hek, A, hB⟩ := G.arm_big h2 kap hb₀ hi hs
      have len := A.len G h2 kap (by omega) hB
      have a1 := yA e m k h1 hk A hB
      have a2 := vA e m k h1 hk A
      have a3 := quot_anti P hle Q (k := k) (n := m + 1) h1 (by omega) (by omega)
      push_cast at a3
      have bm := ar_pos P Q (j := m + 1) (by omega) (by omega)
      rw [← hek]
      refine le_trans ?_ a1
      refine le_of_mul_le_mul_right ?_ (Sm m len)
      rw [a2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (G.pos _).le
      rw [div_mul_eq_mul_div, le_div_iff₀ bm]; linarith
    · exact (yL i hi hs).ge
  have y0 : ∀ j, 0 ≤ y j := fun j => (G.pos j).le.trans (yV j)
  -- the rows of the arm nodes
  have simple_row : ∀ i, ¬ Big M i → Simp M i → 2 * y i ≤ ∑ j, N i j * y j := by
    intro i hi hs
    obtain ⟨⟨e, m, k, h1, hk, A, hB, hek, hy⟩, -⟩ := yS i hi hs
    have len := A.len G h2 kap (by omega) hB
    have row := F.arm e m A k h1 hk (by omega) y
    rw [hek] at row
    have bm := ar_pos P Q (j := m + 1) (by omega) (by omega)
    obtain ⟨R, hR⟩ : ∃ R, R = v (e (m + 1)) / ar μ φ (m + 1) := ⟨_, rfl⟩
    have val : ∀ k, 1 ≤ k → k ≤ m + 1 → R * ar μ φ k ≤ y (e k) := fun k a1 a2 => by
      rcases (by omega : k ≤ m ∨ k = m + 1) with a3 | rfl
      · have := yA e m k a1 a3 A hB
        rw [hR, div_mul_eq_mul_div, mul_div_assoc]; exact this
      · rw [yB _ hB, hR, div_mul_cancel₀ _ bm.ne']
    have val' : R * ar μ φ 1 ≤ y (st (e 1)) := by
      have a1 : v (st (e (m + 1))) * (ar μ φ 1 / ar μ φ (m + 1)) ≤ y (st (e 1)) :=
        yA (fun k => st (e k)) m 1 le_rfl (by omega) (A.star F.star F.stst) (by show Big M (st (e (m + 1))); rw [bst _ hB]; exact hB)
      rw [F.vst] at a1
      rw [hR, div_mul_eq_mul_div, mul_div_assoc]; exact a1
    have hy' : y i = R * ar μ φ k := by rw [hy, hR, div_mul_eq_mul_div, mul_div_assoc]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have p1 := P.sinE (j := k) (by omega)
    have p2 := P.sinE (j := k + 1) (by omega)
    have p3 := P.sinE (j := k + 2) (by omega)
    have hrec := ar_rec μ φ k
    push_cast at p2 p3 row
    rw [show (k : ℝ) + 1 - 1 = k by ring, show (k : ℝ) + 1 + 1 = k + 2 by ring] at row
    have t2 : Real.sin (((k : ℝ) + 2) * μ + φ) * (R * ar μ φ k) ≤ if 1 ≤ k then Real.sin (((k : ℝ) + 2) * μ + φ) * y (e k) else 0 := by
      by_cases h10 : 1 ≤ k
      · rw [ite_eq_left h10]
        exact mul_le_mul_of_nonneg_left (val k (by omega) (by omega)) p3.le
      · rw [ite_eq_right h10, show k = 0 by omega]; unfold ar; rw [gs_zero, mul_zero, mul_zero]
    have u1 := mul_le_mul_of_nonneg_left (val (k + 1 + 1) (by omega) (by omega)) p1.le
    have u3 := mul_le_mul_of_nonneg_left (add_le_add (val 1 le_rfl (by omega)) val') s0.le
    refine le_of_mul_le_mul_left ?_ p2
    rw [row, hy']
    have rR := congrArg (fun z => R * z) hrec
    rw [show k + 1 + 1 = k + 2 from rfl] at u1 ⊢
    linarith
  -- the rows of the leaves at a multiple edge
  have leaf_row : ∀ q, ¬ Big M q → ¬ Simp M q → 2 * y q ≤ ∑ j, N q j * y j := by
    intro q hq hs
    obtain ⟨p, hp2, hp0, hpB⟩ := G.leaf hq hs
    obtain ⟨a, hpa⟩ := G.big_nbr hpB
    obtain ⟨e, m, hm, A, hem, hep, len⟩ := nbr p a hpB hpa
    have g0 : 0 < Gm M q p := lt_of_le_of_ne (G.nn q p) fun h => by rw [← h] at hp2; norm_num at hp2
    have hval : Gm M q p ^ 2 = 2 ∨ Gm M q p ^ 2 = Gm M q p + 1 := by
      rcases G.val q p with h | h | h | h
      · rw [h.1] at hp2; norm_num at hp2
      · rw [h.1] at hp2; norm_num at hp2
      · exact Or.inl h.1
      · exact Or.inr h.1
    have haq : a ≠ q := fun h => by rw [h, G.symm] at hpa; rw [hpa] at hp2; norm_num at hp2
    have only : ∀ j, j ≠ e m → j ≠ q → Gm M (e (m + 1)) j = 0 := fun j h1 h3 => by
      rw [hem] at h1; rw [hep]
      by_contra h4
      have a1 := D3 (M := M) p haq (Ne.symm h1) (Ne.symm h3)
      have a2 := G.one_le h4
      have a3 := G.D_lt p
      rw [hpa, G.symm p q] at a1
      linarith only [a1, a3, hp2, pow_le_pow_left₀ zero_le_one a2 2]
    have hB' : Big M (e (m + 1)) := by rw [hep]; exact hpB
    have bm := ar_pos P Q (j := m + 1) (by omega) (by omega)
    have ge := gain_end P hle Q hm len
    obtain ⟨g1, g2⟩ := Q.gain0
    have v1 := vA e m 1 le_rfl hm A
    push_cast at v1
    rw [one_mul] at v1
    have gn : (1 + DD μ φ ψ / Real.cos (μ + φ / 2)) * v (e 1) ≤ v (e (m + 1)) * (ar μ φ 1 / ar μ φ (m + 1)) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos (Sm m len) bm)
      have e1 : v (e (m + 1)) * (ar μ φ 1 / ar μ φ (m + 1)) * (Real.sin (((m : ℝ) + 1) * ψ) * ar μ φ (m + 1)) = v (e (m + 1)) * (ar μ φ 1 * Real.sin (((m : ℝ) + 1) * ψ)) := by
        field_simp
      rw [e1]
      have := mul_le_mul_of_nonneg_left ge (G.pos (e (m + 1))).le
      refine le_trans (le_of_eq ?_) this
      linear_combination (1 + DD μ φ ψ / Real.cos (μ + φ / 2)) * ar μ φ (m + 1) * v1
    have y1 := yA e m 1 le_rfl hm A hB'
    have y2 : v (st (e (m + 1))) * (ar μ φ 1 / ar μ φ (m + 1)) ≤ y (st (e 1)) :=
      yA (fun k => st (e k)) m 1 le_rfl hm (A.star F.star F.stst) (by show Big M (st (e (m + 1))); rw [bst _ hB']; exact hB')
    rw [F.vst] at y2
    have R := F.leaf e m q (Gm M q p) A hm len g0 (by rw [hep]) (by rw [hep]; exact hp0) (by rw [hep, hem]; exact hpa) only hval y yV _ g1 (gn.trans y1) (by rw [F.vst]; exact gn.trans y2)
    rw [yL q hq hs]
    refine le_trans ?_ R
    exact mul_le_mul_of_nonneg_right (by linarith) (G.pos q).le
  -- the rows of the big nodes
  have big_row : ∀ b, Big M b → 2 * y b < ∑ j, N b j * y j := by
    intro b hb
    have pb := G.pos b
    have D' := F.dom hev b (bdom b hb)
    obtain ⟨a, ha⟩ := G.big_nbr hb
    obtain ⟨e, m, hm, A, hem, hb', len⟩ := nbr b a hb ha
    have a1 := yA e m m hm le_rfl A (by rw [hb']; exact hb)
    have a2 := vA e m m hm le_rfl A
    rw [hem, hb'] at a1 a2
    have a3 : v a = v b * (Real.sin ((m : ℝ) * ψ) / Real.sin (((m : ℝ) + 1) * ψ)) := by rw [← mul_div_assoc, eq_div_iff (Sm m len).ne']; exact a2
    have g := mul_lt_mul_of_pos_left (gain_big P hle Q hm len) pb
    have t1 : ∑ j, N b j * v j + N b a * (y a - v a) ≤ ∑ j, N b j * y j := by
      have h1 : ∑ j, N b j * y j - ∑ j, N b j * v j = ∑ j, N b j * (y j - v j) := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have h3 := Finset.single_le_sum (f := fun j => N b j * (y j - v j)) (fun j _ => mul_nonneg (F.nn b j) (sub_nonneg.2 (yV j))) (Finset.mem_univ a)
      rw [← h1] at h3
      linarith
    have t2 := mul_le_mul_of_nonneg_right (D' a) (sub_nonneg.2 (yV a))
    rw [ha, mul_one] at t2
    have t3 := mul_le_mul_of_nonneg_left (show v b * (ar μ φ m / ar μ φ (m + 1)) - v a ≤ y a - v a by linarith) c0.le
    have t4 := F.per b
    rw [yB b hb]
    rw [a3] at t2 t3
    rw [a3] at t1
    linarith
  refine ⟨y, b₀, y0, fun i => ?_, big_row b₀ hb₀⟩
  by_cases hB : Big M i
  · exact (big_row i hB).le
  by_cases hS : Simp M i
  · exact simple_row i hB hS
  · exact leaf_row i hB hS

end Test

/-! ## The matrix `N(μ, φ)` has the facts of the test vector -/

section Rows
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {μ φ : ℝ} (P0 : Par χ.order μ φ) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ μ φ ω N)

include hM hN in
theorem N_data (i : B) : ∃ s X b, bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 ∧ CarrierAt cs χ ω (s + 1) i X b ∧ ∀ j, N i j = entM cs χ μ φ ω (s + 1) X b i j := by
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  obtain ⟨X, b, C, hX⟩ := hN i (s + 1) h3 (by omega)
  exact ⟨s, X, b, h1, h2, h3, C, hX⟩

variable {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)
variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include P0 hω hM hN hv he hs1 hs2 in
/-- all facts together -/
theorem mkNfM : NfM M χ.order μ φ (Real.pi / χ.order) v st N where
  per i := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    have e : ∑ j, N i j * v j = ∑ j, entM cs χ μ φ ω (s + 1) X b i j * v j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    have := gain_row hω hM P0 hv he C hi hs hs' (fun j => le_rfl) le_rfl (fun x _ => by rw [add_zero, one_mul])
    rw [e]; rwa [mul_zero, add_zero] at this
  dom hev i hdom j := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    have hD := FANRAD.dom_times hω hM hv he C hi hs hs' fun j hj => hdom j (FANRAD.orbit_odd (cs := cs) hj)
    obtain ⟨n, hn⟩ : ∃ n, χ.order = 2 * n := ⟨χ.order / 2, by omega⟩
    have hn' : (χ.order : ℝ) = 2 * n := by rw [hn]; push_cast; ring
    have hL := P0.sum
    rw [hn'] at hL
    rw [hX j]
    refine ent_low P0 hω hM C hi hs hs' (fun x hx => ?_) j
    have h3 := hD x hx
    have h4 : x.1 + n = s + 1 := by omega
    have h5 : (x.1 : ℝ) + n = s + 1 := by exact_mod_cast h4
    rw [tu_succ, show (s : ℝ) + 1 - x.1 = n by linarith]; linarith
  arm e m A k h1 hk hkh y := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN (e k)
    have E : ∑ j, N (e k) j * y j = ∑ j, entM cs χ μ φ ω (s + 1) X b (e k) j * y j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    rw [E]; exact arm_row P0 hω hM hs1 hs2 A h1 hk hkh C hi hs hs' y
  leaf e a q g A ha len g0 hg hq hpa hp hval y hy G G0 h1 h2 := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN q
    have E : ∑ j, N q j * y j = ∑ j, entM cs χ μ φ ω (s + 1) X b q j * y j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    obtain ⟨X', b', C', hX'⟩ := leaf_carrier hω hM hs1 hs2 A ha g0 hg hq hpa hp hval len hi hs'
    obtain ⟨hXX, -⟩ := carrier_unique hω hM hi hs C' C
    rw [E]
    refine gain_row hω hM P0 hv he C hi hs hs' hy G0 fun x hx => ?_
    rcases hX' x (by rw [hXX]; exact hx) with h | h
    · rw [h]; exact h1
    · rw [h]; exact h2
  nn i j := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    rw [hX j]; exact (ent_nonneg P0 hω hM C hi hs hs' j).1
  star := FANRAD.Gm_star hω hs1 hs2
  stst := st_st hω hs1 hs2
  vst := FANRAD.v_star hω hs1 hs2 he (ord_pos cs χ)
  cnj i := by
    obtain ⟨q, hq⟩ : ∃ q, bit χ i = (q + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
    refine FANRAD.orbit_odd (cs := cs) ⟨(xw cs χ q)⁻¹ * xw cs χ (q + χ.order), Or.inr ?_⟩
    have h1 : ϱ (xw cs χ (q + χ.order)) (simpleRoot i) = -ϱ (xw cs χ q) (simpleRoot (st i)) := rt_star cs χ hω hs1 hs2 i q hq
    rw [F16.Glue.geometricRepresentation_mul_apply, h1, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply]
  par i hi := by have := hs1 i; rw [hi] at this; omega

include P0 hω hM hN in
theorem N_pos : (∀ i j, 0 ≤ N i j) ∧ ∀ i j, i ≠ j → M i j ≠ 2 → 0 < N i j := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i <;> rw [hX j]
  · exact (ent_nonneg P0 hω hM C hi hs hs' j).1
  · exact (ent_nonneg P0 hω hM C hi hs hs' j).2

include P0 hω hM hN in
/-- **the spectral radius**: for each finite irreducible Coxeter group of rank `≥ 3` with Coxeter number `h > 4`, and all angles with `h μ + 2 φ = π` and `0 < 2 φ ≤ μ`,
the spectral radius of `N(μ, φ)` is greater than `2` -/
theorem rho_gt_two (hc : 3 ≤ Fintype.card B) (h4 : 4 < χ.order) (hle : 2 * φ ≤ μ) : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
  have h2 := ord_two cs χ hω hM
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have G := FANRAD.mkDg cs hM hc h2 hv he
  have F := mkNfM P0 hω hM hN hv he hs1 hs2
  have hψ : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by
    have : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
    field_simp
  obtain ⟨h0, hE⟩ := N_pos P0 hω hM hN
  obtain ⟨y, b, y0, hy, hb⟩ : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
    by_cases hB : ∃ b, Big M b
    · exact big_case G F h2 P0 hle hψ hB
    · exact path_case G F h4 P0 hle hψ (fun b hb => hB ⟨b, hb⟩)
  refine FANRAD.rho_gt h0 hM.2 (fun i j h => ?_) y0 hy hb
  obtain ⟨h3, h4⟩ := (SimpleGraph.fromRel_adj _ i j).1 h
  exact hE i j h3 (h4.elim id fun h5 => by rwa [M.symmetric i j])

end Rows

end Part4

/-! ## Part 5. The places of the carriers and the places of the fan -/

section Part5
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-! ## The places of the carriers and the places of the fan -/

section Bridge
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

theorem gT_xw (q : ℕ) : HXT190.gT χ (q : ℤ) = xw cs χ q := by
  induction q with
  | zero =>
    have h := HXT190.gT_succ χ 0
    have h1 : HXT190.gT χ (0 + 1) = 1 := by norm_num [HXT190.gT]
    rw [h1] at h
    have h2 : χ.prod false * χ.prod false = 1 := F44.Bridge.prod_mul_self cs χ false
    show HXT190.gT χ 0 = χ.prod false
    have h3 : HXT190.gT χ 0 * χ.prod false = 1 := by rw [h]; rfl
    calc HXT190.gT χ 0 = HXT190.gT χ 0 * (χ.prod false * χ.prod false) := by rw [h2, mul_one]
      _ = χ.prod false := by rw [← mul_assoc, h3, one_mul]
  | succ q ih =>
    rw [Nat.cast_succ, HXT190.gT_succ, ih]
    show xw cs χ q * _ = xw cs χ q * χ.prod _
    congr 2
    exact decide_eq_decide.2 (by omega)

/-- the place `(q, j)` as a place of the fan: the time and the root -/
noncomputable def pl (x : ℕ × B) : ℤ × (B →₀ ℝ) := ((x.1 : ℤ), rt cs χ x)

theorem bit_col {j : B} {q : ℕ} : bit χ j = q % 2 ↔ χ.colour j = SGINST.tc (q : ℤ) := by
  unfold FANPOLY.bit SGINST.tc
  cases χ.colour j
  · constructor
    · intro h; exact (decide_eq_false (by simp at h; omega)).symm
    · intro h; have := of_decide_eq_false h.symm; simp; omega
  · constructor
    · intro h; exact (decide_eq_true (by simp at h; omega)).symm
    · intro h; have := of_decide_eq_true h.symm; simp; omega

theorem rt_sg (q : ℕ) (j : B) : SGINST.rt cs χ (q : ℤ) j = rt cs χ (q, j) := by
  unfold SGINST.rt rt; rw [gT_xw]

theorem pl_is {x : ℕ × B} (h : bit χ x.2 = x.1 % 2) : FUSSP1.IsPl cs χ (pl cs χ x) :=
  ⟨x.2, (bit_col cs χ).1 h, (rt_sg cs χ x.1 x.2).symm⟩

/-- each place of the fan with a time `≥ 0` is a place `(q, j)` -/
theorem pl_of {x : ℤ × (B →₀ ℝ)} (h : FUSSP1.IsPl cs χ x) (h0 : 0 ≤ x.1) : ∃ y : ℕ × B, bit χ y.2 = y.1 % 2 ∧ x = pl cs χ y := by
  obtain ⟨i, h1, h2⟩ := h
  obtain ⟨t, d⟩ := x
  dsimp only at h0 h1 h2
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact ⟨(q, i), (bit_col cs χ).2 h1, Prod.ext rfl (by rw [h2]; exact rt_sg cs χ q i)⟩

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω hM in
theorem lw_pl {x : ℕ × B} (h : bit χ x.2 = x.1 % 2) : FUSSP1.lw χ (pl cs χ x) = (1 / 2 : ℝ) • lv cs χ ω x := by
  refine FUSSFAN.xv_of cs χ hM ?_
  have h1 := two_rt cs χ hω h
  rw [lv_two] at h1
  show (1 / 2 : ℝ) • lv cs χ ω x - ϱ (SGINST.cox cs χ) ((1 / 2 : ℝ) • lv cs χ ω x) = rt cs χ x
  rw [map_smul, ← smul_sub]
  show (1 / 2 : ℝ) • (lv cs χ ω x - ϱ (χ.prod true * χ.prod false) (lv cs χ ω x)) = rt cs χ x
  rw [← h1, smul_smul]; norm_num

variable {m : ℕ} (hm : 1 ≤ m)

include hω hM hm in
/-- a list of places in `[0, h + 1]` with products zero lists an m-cluster -/
theorem lst_of {z : B → ℕ × B} (h1 : ∀ i, (z i).1 ≤ χ.order + 1) (h2 : ∀ i, bit χ (z i).2 = (z i).1 % 2) (h3 : Function.Injective z)
    (h4 : ∀ i j, i ≠ j → (z i).1 ≤ (z j).1 → ⟪rt cs χ (z i), lv cs χ ω (z j)⟫ = 0) : FUSSP1.Lst cs χ m fun i => pl cs χ (z i) := by
  have ho := ord_two cs χ hω hM
  refine FUSSFAN.mk_lst cs χ hM (fun i => ⟨pl_is cs χ (h2 i), Int.natCast_nonneg _, ?_⟩) (fun i j h => h3 ?_) fun i j hij hle => ?_
  · show ((z i).1 : ℤ) < (m : ℤ) * χ.order + 2
    have a1 := h1 i
    have a2 : χ.order ≤ m * χ.order := Nat.le_mul_of_pos_left _ hm
    have a3 : (z i).1 < m * χ.order + 2 := by omega
    exact_mod_cast a3
  · have h5 : ((z i).1 : ℤ) = (z j).1 := congrArg Prod.fst h
    exact rt_inj cs χ hω hM (h1 i) (h1 j) (h2 i) (h2 j) (congrArg Prod.snd h)
  · have h5 : (z i).1 ≤ (z j).1 := Int.ofNat_le.1 hle
    rw [lw_pl cs χ hω hM (h2 j), map_smul]
    show (1 / 2 : ℝ) • ⟪rt cs χ (z i), lv cs χ ω (z j)⟫ = 0
    rw [h4 i j hij h5, smul_zero]

include hω hM in
/-- **the first facet**: the places of a carrier are in a list of places of `[0, h + 1]` with products zero -/
theorem carrier_list {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) :
    ∃ z : B → ℕ × B, (∀ i, (z i).1 ≤ χ.order + 1) ∧ (∀ i, bit χ (z i).2 = (z i).1 % 2) ∧ Function.Injective z ∧
      (∀ i j, i ≠ j → (z i).1 ≤ (z j).1 → ⟪rt cs χ (z i), lv cs χ ω (z j)⟫ = 0) ∧ ∀ x ∈ X, ∃ i, z i = x := by
  classical
  have P := C.toPos hω hi hs
  obtain ⟨-, g, hg, hXg, hgc⟩ := F60.gamma_pure cs χ _ (P.gam hω hM)
  have hg' := (F16.CpfApi.mem_gammaC_iff χ g).1 hg
  have : Nonempty B := hM.1
  choose! f f1 f2 f3 using fun (a : B →₀ ℝ) (ha : a ∈ aPos cs) => rt_surj cs χ hω hM ha
  have e : B ≃ g := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hgc])
  have k := fun i => hg'.1 (e i).2
  have kI : Function.Injective fun i => f (e i) := fun i j h => by
    have h1 : (e i : B →₀ ℝ) = e j := by rw [← f3 _ (k i), ← f3 _ (k j)]; exact congrArg _ h
    exact e.injective (Subtype.ext h1)
  refine ⟨fun i => f (e i), fun i => f1 _ (k i), fun i => f2 _ (k i), kI, fun i j hij hle => ?_, fun x hx => ?_⟩
  · refine (compat_pl cs χ hω hM hle (f1 _ (k j)) (f2 _ (k i)) (f2 _ (k j))).1 ?_
    rw [f3 _ (k i), f3 _ (k j)]
    exact hg'.2 _ (e i).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h))
  · have h1 : rt cs χ x ∈ g := hXg (Finset.mem_image_of_mem _ hx)
    refine ⟨e.symm ⟨_, h1⟩, ?_⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact rt_inj cs χ hω hM (f1 _ (hg'.1 h1)) (P.win x hx) (f2 _ (hg'.1 h1)) (P.plc x hx) (f3 _ (hg'.1 h1))

/-- the places at the times `h` and `h + 1` -/
noncomputable def tp (χ : Bicolouring cs) (j : B) : ℕ × B := (if bit χ j = χ.order % 2 then χ.order else χ.order + 1, j)

theorem tp_bit (j : B) : bit χ (tp cs χ j).2 = (tp cs χ j).1 % 2 := by
  have := bit_le χ j
  unfold tp; dsimp only; split_ifs with h
  · exact h
  · omega

theorem tp_time {j : B} {t : ℕ} (h1 : χ.order ≤ t) (h2 : t ≤ χ.order + 1) (h : bit χ j = t % 2) : tp cs χ j = (t, j) := by
  unfold tp; split_ifs with h3
  · rw [show χ.order = t by omega]
  · rw [show χ.order + 1 = t by omega]

theorem tp_cases (j : B) : (tp cs χ j).1 = χ.order ∨ (tp cs χ j).1 = χ.order + 1 := by
  unfold tp; dsimp only; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

include hω in
/-- **the second facet** -/
theorem tp_zero {i j : B} (hij : i ≠ j) (hle : (tp cs χ i).1 ≤ (tp cs χ j).1) : ⟪rt cs χ (tp cs χ i), lv cs χ ω (tp cs χ j)⟫ = 0 := by
  have b1 := tp_bit cs χ i
  have b2 := tp_bit cs χ j
  have e1 : tp cs χ i = ((tp cs χ i).1, i) := rfl
  have e2 : tp cs χ j = ((tp cs χ j).1, j) := rfl
  rcases (by have := tp_cases cs χ i; have := tp_cases cs χ j; omega : (tp cs χ j).1 = (tp cs χ i).1 ∨ (tp cs χ j).1 = (tp cs χ i).1 + 1) with h | h
  · rw [e1, e2, h, pr_same cs χ hω, ite_eq_right hij]
  · rw [e1, e2, h, lv_skip hω (by change bit χ j = _ at b2; omega), pr_same cs χ hω, ite_eq_right hij]

end Bridge

end Part5

/-! ## Part 6. The group of the fan and the relation of a row -/

section Part6
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)
open FUSSRAY (ray wL)
open FUSSRED (Cop)
open R3EVEN (fuAct fuR)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Fan
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v
local notation "Vx" => FUSS.FussVtx B
local notation "VC" => (B →₀ ℝ) × (B →₀ ℝ)

/-- `exp(iθ) v` -/
noncomputable def Z (θ : ℝ) (v : B →₀ ℝ) : VC := ROTCM.rotL B θ (v, 0)

theorem Z_eq (θ : ℝ) (v : B →₀ ℝ) : Z θ v = (Real.cos θ • v, Real.sin θ • v) := by
  unfold Z; rw [ROTCM.rotL_apply]; dsimp only; rw [smul_zero, smul_zero, sub_zero, add_zero]

theorem Z_smul (θ c : ℝ) (v : B →₀ ℝ) : Z θ (c • v) = c • Z θ v := by
  rw [Z_eq, Z_eq, Prod.smul_mk, smul_comm, smul_comm (Real.sin θ)]

/-! ### The group of the fan -/

theorem rot_wL (θ : ℝ) (w : W) (z : VC) : ROTCM.rotL B θ (wL cs w z) = wL cs w (ROTCM.rotL B θ z) := by
  rw [ROTCM.rotL_apply, ROTCM.rotL_apply]
  show (Real.cos θ • ϱ w z.1 - Real.sin θ • ϱ w z.2, Real.sin θ • ϱ w z.1 + Real.cos θ • ϱ w z.2) = (ϱ w (Real.cos θ • z.1 - Real.sin θ • z.2), ϱ w (Real.sin θ • z.1 + Real.cos θ • z.2))
  rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul]

theorem wL_mul (w w' : W) (z : VC) : wL cs (w * w') z = wL cs w (wL cs w' z) := by
  show (ϱ (w * w') z.1, ϱ (w * w') z.2) = (ϱ w (ϱ w' z.1), ϱ w (ϱ w' z.2))
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]

theorem wL_one (z : VC) : wL cs 1 z = z := by
  show (ϱ 1 z.1, ϱ 1 z.2) = z
  rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]

/-- the map `exp(π i n / L) w`, `L = mh + 2` -/
noncomputable def sy (m n : ℕ) (w : W) : VC →ₗ[ℝ] VC := ROTCM.rotL B ((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2))) ∘ₗ wL cs w

theorem sy_apply (m n : ℕ) (w : W) (z : VC) : sy cs χ m n w z = ROTCM.rotL B ((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (wL cs w z) := rfl

theorem sy_mul (m n n' : ℕ) (w w' : W) : sy cs χ m n' w' ∘ₗ sy cs χ m n w = sy cs χ m (n' + n) (w' * w) := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, sy_apply, sy_apply, sy_apply, ← rot_wL, wL_mul, ← ROTCM.rotL_add]
  congr 2; push_cast; ring

theorem LR_pos (m : ℕ) : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity

theorem sy_mod (m n : ℕ) (w : W) : sy cs χ m (n % (2 * (m * χ.order + 2))) w = sy cs χ m n w := by
  refine LinearMap.ext fun z => ?_
  have hL := (LR_pos cs χ m).ne'
  obtain ⟨k, hk⟩ : ∃ k, n = n % (2 * (m * χ.order + 2)) + 2 * (m * χ.order + 2) * k := ⟨_, (Nat.mod_add_div _ _).symm⟩
  have h1 : (n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) = ((n % (2 * (m * χ.order + 2)) : ℕ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) + (k : ℕ) * (2 * Real.pi) := by
    have h2 : (n : ℝ) = ((n % (2 * (m * χ.order + 2)) : ℕ) : ℝ) + 2 * ((m : ℝ) * χ.order + 2) * k := by exact_mod_cast hk
    rw [h2]; field_simp
  rw [sy_apply, sy_apply, h1, ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem sy_neg (m : ℕ) : sy cs χ m (m * χ.order + 2) 1 = -LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  have hL := (LR_pos cs χ m).ne'
  have h1 : ((m * χ.order + 2 : ℕ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) = Real.pi := by push_cast; field_simp
  rw [sy_apply, h1, wL_one, ROTCM.rotL_apply, Real.cos_pi, Real.sin_pi]
  refine Prod.ext ?_ ?_ <;> simp

open Classical in
/-- the group generated by `W` and `exp(π i / L)` -/
noncomputable def syms (m : ℕ) : Finset (VC →ₗ[ℝ] VC) :=
  letI := Fintype.ofFinite W
  ((Finset.range (2 * (m * χ.order + 2))) ×ˢ (Finset.univ : Finset W)).image fun p => sy cs χ m p.1 p.2

theorem mem_syms {m : ℕ} {T : VC →ₗ[ℝ] VC} : T ∈ syms cs χ m ↔ ∃ (n : ℕ) (w : W), T = sy cs χ m n w := by
  classical
  let := Fintype.ofFinite W
  unfold syms
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, -, rfl⟩; exact ⟨p.1, p.2, rfl⟩
  · rintro ⟨n, w, rfl⟩
    exact ⟨(n % (2 * (m * χ.order + 2)), w), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)), Finset.mem_univ _⟩, sy_mod cs χ m n w⟩

theorem cone_map {c c' : Finset (Cop Bool Vx)} {m : ℕ} (g : VC →ₗ[ℝ] VC) (h : ∀ a ∈ c, g (rays χ m a) ∈ coneOf (rays χ m) c') {z : VC} (hz : z ∈ coneOf (rays χ m) c) :
    g z ∈ coneOf (rays χ m) c' := by
  obtain ⟨l, hl, e⟩ := hz
  rw [e, map_sum]
  have := cone_sum c l (fun a => g (rays χ m a)) hl h
  simpa only [map_smul] using this

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hM : IsIrreducible M) (hV : FUSSFAN.Mdl cs χ m vt) (hm : 1 ≤ m)

include hM hV hm in
/-- `W` and `exp(π i / L)` keep the fan -/
theorem sy_fan (n : ℕ) (w : W) : ∀ c ∈ FUSSFAN.Xi cs χ m vt, ∃ c' ∈ FUSSFAN.Xi cs χ m vt, ∀ z ∈ coneOf (rays χ m) c, sy cs χ m n w z ∈ coneOf (rays χ m) c' := by
  have h1 : ∀ c ∈ FUSSFAN.Xi cs χ m vt, ∃ c' ∈ FUSSFAN.Xi cs χ m vt, ∀ z ∈ coneOf (rays χ m) c, wL cs w z ∈ coneOf (rays χ m) c' := fun c hc => by
    obtain ⟨A, A', hP, hcA⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    refine ⟨_, (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, FUSSFAN.Pr_W cs χ hV hm hP w, subset_rfl⟩, fun z hz => cone_map cs χ (wL cs w) (fun a ha => ?_) hz⟩
    have key : ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ b, ray χ m b (fuAct cs w v) = wL cs w (ray χ m b v) := fun v hv b =>
      ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).1 v hv).1 w |>.2 b
    rcases (FUSSFAN.mem_cc).1 (hcA ha) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have := cone_ray (r := rays χ m) (a := ⟨false, fuAct cs w a.vx⟩) ((FUSSFAN.mem_cc (A := A.image (fuAct cs w)) (A' := A'.image (fuAct cs w))).2 (Or.inl ⟨rfl, Finset.mem_image_of_mem _ h3⟩))
      show wL cs w (ray χ m a.cp a.vx) ∈ _
      rw [h2, ← key _ (FUSSFAN.fa_vert cs χ hM hV hm hP.1.1 h3)]; exact this
    · have := cone_ray (r := rays χ m) (a := ⟨true, fuAct cs w a.vx⟩) ((FUSSFAN.mem_cc (A := A.image (fuAct cs w)) (A' := A'.image (fuAct cs w))).2 (Or.inr ⟨rfl, Finset.mem_image_of_mem _ h3⟩))
      show wL cs w (ray χ m a.cp a.vx) ∈ _
      rw [h2, ← key _ (FUSSFAN.fa_vert cs χ hM hV hm hP.2.1.1 h3)]; exact this
  have h2 : ∀ c ∈ FUSSFAN.Xi cs χ m vt, ∃ c' ∈ FUSSFAN.Xi cs χ m vt, ∀ z ∈ coneOf (rays χ m) c, ROTCM.rotL B (Real.pi / ((m : ℝ) * χ.order + 2)) z ∈ coneOf (rays χ m) c' := fun c hc => by
    obtain ⟨A, A', hP, hcA⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    refine ⟨_, (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, FUSSFAN.Pr_zt cs χ hM hV hm hP, subset_rfl⟩, fun z hz => cone_map cs χ (ROTCM.rotL B _) (fun a ha => ?_) hz⟩
    show ROTCM.rotL B _ (ray χ m a.cp a.vx) ∈ _
    rcases (FUSSFAN.mem_cc).1 (hcA ha) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hv := FUSSFAN.vfacts cs χ hM hV hm (FUSSFAN.fa_vert cs χ hM hV hm hP.1.1 h4)
      rw [h3, hv.2.2.1]
      exact cone_ray (r := rays χ m) (a := ⟨true, a.vx⟩) ((FUSSFAN.mem_cc).2 (Or.inr ⟨rfl, h4⟩))
    · have h5 := FUSSFAN.fa_vert cs χ hM hV hm hP.2.1.1 h4
      have h6 : (fuR χ m)^[m * χ.order + 1] a.vx ∈ verts (P1OF.cpfL cs χ m) := by
        have h7 : ∀ k : ℕ, (fuR χ m)^[k] a.vx ∈ verts (P1OF.cpfL cs χ m) := fun k => by
          induction k with
          | zero => exact h5
          | succ k ih => rw [Function.iterate_succ_apply']; exact (FUSSFAN.vfacts cs χ hM hV hm ih).1
        exact h7 _
      have hv := (FUSSFAN.vfacts cs χ hM hV hm h6).2.2.2
      rw [← Function.iterate_succ_apply' (fuR χ m), (FUSSFAN.vfacts cs χ hM hV hm h5).2.1] at hv
      rw [h3, hv]
      exact cone_ray (r := rays χ m) (a := ⟨false, (fuR χ m)^[m * χ.order + 1] a.vx⟩) ((FUSSFAN.mem_cc).2 (Or.inl ⟨rfl, Finset.mem_image_of_mem _ h4⟩))
  intro c hc
  induction n with
  | zero =>
    obtain ⟨c', h3, h4⟩ := h1 c hc
    refine ⟨c', h3, fun z hz => ?_⟩
    rw [sy_apply, Nat.cast_zero, zero_mul, ROTCM.rotL_apply, Real.cos_zero, Real.sin_zero, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_add]
    exact h4 z hz
  | succ n ih =>
    obtain ⟨c', h3, h4⟩ := ih
    obtain ⟨c'', h5, h6⟩ := h2 c' h3
    refine ⟨c'', h5, fun z hz => ?_⟩
    have := h6 _ (h4 z hz)
    rw [sy_apply, ← ROTCM.rotL_add] at this
    rw [sy_apply, show ((n + 1 : ℕ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) = Real.pi / ((m : ℝ) * χ.order + 2) + (n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) by push_cast; ring]
    exact this

include hM hV hm in
theorem syms_sym : Sym (rays χ m) (FUSSFAN.Xi cs χ m vt) (syms cs χ m) where
  one := (mem_syms cs χ).2 ⟨0, 1, LinearMap.ext fun z => by
    rw [sy_apply, wL_one, Nat.cast_zero, zero_mul, ROTCM.rotL_apply, Real.cos_zero, Real.sin_zero, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_add]; rfl⟩
  neg := (mem_syms cs χ).2 ⟨_, _, (sy_neg cs χ m).symm⟩
  mul g hg T hT := by
    obtain ⟨n, w, rfl⟩ := (mem_syms cs χ).1 hg
    obtain ⟨n', w', rfl⟩ := (mem_syms cs χ).1 hT
    exact (mem_syms cs χ).2 ⟨_, _, sy_mul cs χ m n n' w w'⟩
  inj g hg T hT T' hT' h := by
    obtain ⟨n, w, rfl⟩ := (mem_syms cs χ).1 hg
    refine LinearMap.ext fun z => ?_
    have h1 : sy cs χ m n w (ROTCM.rotL B (-((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (wL cs w⁻¹ z)) = z := by
      rw [sy_apply, ← rot_wL, ← ROTCM.rotL_add, add_neg_cancel, ← wL_mul, mul_inv_cancel, wL_one, ROTCM.rotL_apply, Real.cos_zero, Real.sin_zero, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_add]
    have h2 := LinearMap.congr_fun h (ROTCM.rotL B (-((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (wL cs w⁻¹ z))
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, h1] at h2
  fan g hg c hc := by
    obtain ⟨n, w, rfl⟩ := (mem_syms cs χ).1 hg
    exact sy_fan cs χ hM hV hm n w c hc

/-! ### The relation of a row, and one cone -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {μ φ : ℝ}

include hω in
/-- **the relation of a row** for the angles `μ`, `φ` -/
theorem rel_row (P0 : Par χ.order μ φ) (hM : IsIrreducible M) {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order)
    (hs' : χ.order ≤ s + 1) :
    Z ((s : ℝ) * μ + φ) (lv cs χ ω (s, i)) + Z (((s : ℝ) + 2) * μ + φ) (lv cs χ ω (s + 2, i)) =
      ∑ j, pcM cs χ μ φ ω s X b i j • Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) +
        ∑ x ∈ X, (Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x)) • Z ((x.1 : ℝ) * μ) (lv cs χ ω x) := by
  have hT := C.times hω hM hi hs hs'
  obtain ⟨u, hu⟩ : ∃ u, u = lv cs χ ω (s, i) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = lv cs χ ω (s + 2, i) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = ((s : ℝ) + 1) * μ + φ := ⟨_, rfl⟩
  have key : ∀ p q : ℝ, ∑ j, pcM cs χ μ φ ω s X b i j • p • lv cs χ ω (s + 1, j) +
      ∑ x ∈ X, (Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x)) • (p * Real.cos (tu μ φ (s + 1) x) + q * Real.sin (tu μ φ (s + 1) x)) • lv cs χ ω x =
      (p * Real.cos μ + q * Real.sin μ) • u + (p * Real.cos μ - q * Real.sin μ) • u' := fun p q => by
    have a1 : ∑ j, pcM cs χ μ φ ω s X b i j • p • lv cs χ ω (s + 1, j) = p • (Real.cos μ • (u + u') - Real.sin μ • wvM cs χ μ φ ω (s + 1) X b) := by
      conv_rhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (Real.cos μ • (u + u') - Real.sin μ • wvM cs χ μ φ ω (s + 1) X b), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, hu, hu']; rfl
    have a2 : ∑ x ∈ X, (Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x)) • (p * Real.cos (tu μ φ (s + 1) x) + q * Real.sin (tu μ φ (s + 1) x)) • lv cs χ ω x =
        (p * Real.sin μ) • wvM cs χ μ φ ω (s + 1) X b + (q * Real.sin μ) • (u - u') := by
      have h1 : u - u' = ∑ x ∈ X, b x • lv cs χ ω x := by rw [hu, hu']; exact C.eq
      rw [h1]; unfold wvM
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h2 := (sin_tu P0 (hT x hx).1 (hT x hx).2).1
      rw [smul_smul, smul_smul, smul_smul, ← add_smul, Real.cot_eq_cos_div_sin]
      congr 1; field_simp
    rw [a1, a2]; module
  have k1 := key (Real.cos α) (Real.sin α)
  have k2 := key (Real.sin α) (-Real.cos α)
  have e1 : (s : ℝ) * μ + φ = α - μ := by rw [hα]; ring
  have e2 : ((s : ℝ) + 2) * μ + φ = α + μ := by rw [hα]; ring
  have e3 : ∀ x : ℕ × B, (x.1 : ℝ) * μ = α - tu μ φ (s + 1) x := fun x => by rw [hα]; unfold tu; push_cast; ring
  rw [← hu, ← hu', ← hα, e1, e2]
  simp only [e3, Z_eq]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_mk]
    rw [Real.cos_sub, Real.cos_add, ← k1]
    simp only [Real.cos_sub]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_mk]
    rw [Real.sin_sub, Real.sin_add]
    have : ∀ x : ℕ × B, Real.sin (α - tu μ φ (s + 1) x) = Real.sin α * Real.cos (tu μ φ (s + 1) x) + -Real.cos α * Real.sin (tu μ φ (s + 1) x) := fun x => by rw [Real.sin_sub]; ring
    simp only [this]
    rw [k2]; module

end Fan

end Part6

/-! ## Part 7. An invariant convex function is zero -/

section Part7
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)
open FUSSRAY (ray wL)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Zero
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v
local notation "Vx" => FUSS.FussVtx B
local notation "VC" => (B →₀ ℝ) × (B →₀ ℝ)

/-- a cone is closed under nonnegative factors -/
theorem cone_smul {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} {r : ι → U} {c : Finset ι} {t : ℝ} (ht : 0 ≤ t) {z : U} (hz : z ∈ coneOf r c) : t • z ∈ coneOf r c := by
  obtain ⟨l, hl, e⟩ := hz
  exact ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [e, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _⟩

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hM : IsIrreducible M) (hV : FUSSFAN.Mdl cs χ m vt) (hm : 1 ≤ m)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

/-- the vertex of a place -/
noncomputable def vp (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (x : ℕ × B) : Vx := vt (pl cs χ x) (ϱ 1 (FUSSP1.lw χ (pl cs χ x)))

include hM hV hω in
/-- the ray of the vertex of a place: `2 r₁ = exp(iμt) l`, `2 r₂ = exp(i(μt + φ)) l` with `μ = mπ/L`, `φ = π/L` -/
theorem ray_vp {x : ℕ × B} (h : bit χ x.2 = x.1 % 2) (b : Bool) :
    Z ((x.1 : ℝ) * ((m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) + if b then Real.pi / ((m : ℝ) * χ.order + 2) else 0) (lv cs χ ω x) = (2 : ℝ) • rays χ m ⟨b, vp cs χ vt x⟩ := by
  have h1 : rays χ m ⟨b, vp cs χ vt x⟩ = _ := hV.ray (pl cs χ x) (pl_is cs χ h) 1 b
  rw [h1, F16.Glue.geometricRepresentation_one_apply, lw_pl cs χ hω hM h]
  show _ = (2 : ℝ) • Z _ ((1 / 2 : ℝ) • lv cs χ ω x)
  rw [Z_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  congr 1
  show _ = Real.pi * ((m : ℝ) * ((x.1 : ℤ) : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)
  rw [Int.cast_natCast]
  split_ifs <;> ring

include hM hV hω hm in
/-- **one cone**: the places of a carrier in the first copy and the places at the times `h`, `h + 1` in the second copy -/
theorem one_cone {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) :
    ∃ c ∈ FUSSFAN.Xi cs χ m vt, (∀ x ∈ X, (⟨false, vp cs χ vt x⟩ : Cop Bool Vx) ∈ c) ∧ ∀ j, (⟨true, vp cs χ vt (tp cs χ j)⟩ : Cop Bool Vx) ∈ c := by
  classical
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := carrier_list cs χ hω hM C hi hs
  have ho := ord_two cs χ hω hM
  have L1 := lst_of cs χ hω hM hm z1 z2 z3 z4
  have t1 : ∀ j, (tp cs χ j).1 ≤ χ.order + 1 := fun j => by have := tp_cases cs χ j; omega
  have L2 := lst_of cs χ hω hM hm t1 (tp_bit cs χ) (fun i j h => congrArg Prod.snd h : Function.Injective (tp cs χ)) (fun i j => tp_zero cs χ hω)
  have F1 := (hV.full _).2 ⟨_, 1, L1, rfl⟩
  have F2 := (hV.full _).2 ⟨_, 1, L2, rfl⟩
  have hL : (χ.order : ℤ) + 1 < FUSSP1.per χ m := by
    show (χ.order : ℤ) + 1 < (m : ℤ) * χ.order + 2
    have a2 : χ.order ≤ m * χ.order := Nat.le_mul_of_pos_left _ hm
    have a3 : (χ.order : ℤ) ≤ (m : ℤ) * χ.order := by exact_mod_cast a2
    omega
  have hP : FUSSFAN.Pr cs χ m vt (Finset.univ.image fun i => vp cs χ vt (z i)) (Finset.univ.image fun j => vp cs χ vt (tp cs χ j)) := by
    refine ⟨F1, F2, fun v hv v' hv' => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
    have p1 := pl_is cs χ (z2 i)
    have p2 := pl_is cs χ (tp_bit cs χ j)
    have b1 := z2 i
    have b2 := tp_bit cs χ j
    have a1 := z1 i
    have e1 : z i = ((z i).1, (z i).2) := rfl
    have e2 : tp cs χ j = ((tp cs χ j).1, j) := rfl
    have hbj : bit χ j = (tp cs χ j).1 % 2 := b2
    have lk : 0 ≤ ((tp cs χ j).1 : ℤ) - (z i).1 → (((tp cs χ j).1 : ℤ) - (z i).1 ≤ χ.order ∨ ⟪rt cs χ (z i), FUSSP1.lw χ (pl cs χ (tp cs χ j))⟫ = 0) →
        FUSSFAN.LK cs χ m vt (vp cs χ vt (z i)) (vp cs χ vt (tp cs χ j)) := fun h1 h2 =>
      ⟨pl cs χ (z i), pl cs χ (tp cs χ j), 1, p1, p2, h1, by
        show ((tp cs χ j).1 : ℤ) - (z i).1 < _
        have := t1 j; omega, h2, rfl, rfl⟩
    rcases tp_cases cs χ j with h | h
    · rcases (by omega : (z i).1 ≤ χ.order ∨ (z i).1 = χ.order + 1) with h3 | h3
      · exact lk (by omega) (Or.inl (by omega))
      · -- the place of the first copy is later: the wrap rule
        refine FUSSFAN.wrap cs χ hM hV p2 p1 ?_ ?_ ?_ 1
        · show 0 < ((z i).1 : ℤ) - (tp cs χ j).1; omega
        · show ((z i).1 : ℤ) - (tp cs χ j).1 < _; omega
        · rw [lw_pl cs χ hω hM b1, map_smul]
          show (1 / 2 : ℝ) • ⟪rt cs χ (tp cs χ j), lv cs χ ω (z i)⟫ = 0
          have hne : j ≠ (z i).2 := fun h4 => by have h8 := congrArg (bit χ) h4; omega
          rw [e1, e2, h, h3, lv_skip hω (by rw [b1]; omega), pr_same cs χ hω, ite_eq_right hne, smul_zero]
    · rcases (by omega : 1 ≤ (z i).1 ∨ (z i).1 = 0) with h3 | h3
      · exact lk (by omega) (Or.inl (by omega))
      · refine lk (by omega) (Or.inr ?_)
        obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
        have h5 := hs1 j
        have h6 := bit_le χ j
        have h7 := bit_le χ (st j)
        have hne : (z i).2 ≠ st j := fun h4 => by rw [h4] at b1; omega
        rw [lw_pl cs χ hω hM b2, map_smul, e1, e2, h, h3, show χ.order + 1 = 1 + χ.order by omega, hs2 j 1 (by omega), map_neg,
          show ((1 : ℕ), st j) = (0 + 1, st j) from rfl, lv_skip hω (by omega), pr_same cs χ hω, ite_eq_right hne, neg_zero, smul_zero]
  refine ⟨_, (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, hP, subset_rfl⟩, fun x hx => ?_, fun j => ?_⟩
  · obtain ⟨i, rfl⟩ := z5 x hx
    exact (FUSSFAN.mem_cc).2 (Or.inl ⟨rfl, Finset.mem_image_of_mem (fun i => vp cs χ vt (z i)) (Finset.mem_univ i)⟩)
  · exact (FUSSFAN.mem_cc).2 (Or.inr ⟨rfl, Finset.mem_image_of_mem (fun j => vp cs χ vt (tp cs χ j)) (Finset.mem_univ j)⟩)

include hM hV hω hm in
/-- **an invariant convex function that is linear on the cones is zero** if the spectral radius of `N(mπ/L, π/L)` is greater than `2` -/
theorem good_zero {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ ((m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) (Real.pi / ((m : ℝ) * χ.order + 2)) ω N)
    (hρ : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ))) (hF : IsCompleteFan (⊤ : Submodule ℝ VC) (rays χ m) (FUSSFAN.Xi cs χ m vt)) {F : VC → ℝ}
    (G : Good (rays χ m) (FUSSFAN.Xi cs χ m vt) (syms cs χ m) F) (z : VC) : F z = 0 := by
  classical
  have hL := LR_pos cs χ m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Real.pi / ((m : ℝ) * χ.order + 2) := ⟨_, rfl⟩
  have hμφ : μ = m * φ := by rw [hμ, hφ]; ring
  have P0 : Par χ.order μ φ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]; positivity
    · rw [hφ]; positivity
    · rw [hμ, hφ]; field_simp
  rw [← hμ, ← hφ] at hN
  -- the values of `F` on the orbit of a node
  obtain ⟨y, hy⟩ : ∃ y : B → ℝ, y = fun j => F (ω j, 0) := ⟨_, rfl⟩
  have orb : ∀ (n : ℕ) (g : W) (j : B), F (Z ((n : ℝ) * φ) (ϱ g (ω j))) = y j := fun n g j => by
    have h1 : Z ((n : ℝ) * φ) (ϱ g (ω j)) = sy cs χ m n g (ω j, 0) := by
      rw [sy_apply, ← hφ]
      show _ = ROTCM.rotL B _ (ϱ g (ω j), ϱ g 0)
      rw [map_zero]; rfl
    rw [h1, G.inv _ ((mem_syms cs χ).2 ⟨n, g, rfl⟩), hy]
  have F0 : F 0 = 0 := by
    obtain ⟨c, hc, h0⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨L, hL'⟩ := G.pl c hc
    rw [hL' 0 h0, map_zero]
  have Fn : ∀ z, 0 ≤ F z := fun z => by
    have h1 := G.sub z (-z)
    have h2 := G.inv _ (syms_sym cs χ hM hV hm).neg z
    rw [add_neg_cancel, F0] at h1
    have h3 : F (-z) = F z := h2
    linarith
  -- the inequality of a row
  have row : ∀ i, ∑ j, N i j * y j ≤ 2 * y i := fun i => by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    have hT := C.times hω hM hi hs hs'
    have R := rel_row cs χ hω P0 hM C hi hs hs'
    obtain ⟨c, hc, c1, c2⟩ := one_cone cs χ hM hV hm hω C hi hs
    have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
    have e1 : ∑ j, pcM cs χ μ φ ω s X b i j • Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) =
        ∑ j with bit χ j = (s + 1) % 2, pcM cs χ μ φ ω s X b i j • Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) := by
      symm
      refine Finset.sum_filter_of_ne fun j _ h => ?_
      by_contra h'
      have := bit_le χ j
      exact h (by rw [(pc_eq P0 hω hM C hi hs hs' j).1 (by omega), zero_smul])
    have e2 : ∑ j with bit χ j = (s + 1) % 2, pcM cs χ μ φ ω s X b i j * y j = ∑ j, pcM cs χ μ φ ω s X b i j * y j := by
      refine Finset.sum_filter_of_ne fun j _ h => ?_
      by_contra h'
      have := bit_le χ j
      exact h (by rw [(pc_eq P0 hω hM C hi hs hs' j).1 (by omega), zero_mul])
    have I := lin_comb G.pl hc ((Finset.univ.filter fun j => bit χ j = (s + 1) % 2).disjSum X)
      (Sum.elim (fun j => pcM cs χ μ φ ω s X b i j) fun x => Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x))
      (Sum.elim (fun j => Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j))) fun x => Z ((x.1 : ℝ) * μ) (lv cs χ ω x))
      (by
        intro x hx
        rcases Finset.mem_disjSum.1 hx with ⟨j, -, rfl⟩ | ⟨x, hx', rfl⟩
        · exact (pc_eq P0 hω hM C hi hs hs' j).2.1
        · exact div_nonneg (mul_nonneg s0.le (C.pos x hx').le) (sin_tu P0 (hT x hx').1 (hT x hx').2).1.le)
      (by
        intro x hx
        rcases Finset.mem_disjSum.1 hx with ⟨j, hj, rfl⟩ | ⟨x, hx', rfl⟩
        · have hj' := (Finset.mem_filter.1 hj).2
          have h1 := ray_vp cs χ hM hV hω (x := (s + 1, j)) hj' true
          rw [← hμ, ← hφ] at h1
          push_cast at h1
          rw [ite_eq_left rfl] at h1
          show Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) ∈ _
          rw [h1, ← tp_time cs χ hs' (by omega) hj']
          exact cone_smul zero_le_two (cone_ray (c2 j))
        · have h1 := ray_vp cs χ hM hV hω (C.plc x hx') false
          rw [← hμ, ite_eq_right (by decide), add_zero] at h1
          show Z ((x.1 : ℝ) * μ) (lv cs χ ω x) ∈ _
          rw [h1]
          exact cone_smul zero_le_two (cone_ray (c1 x hx')))
    rw [Finset.sum_disjSum, Finset.sum_disjSum] at I
    simp only [Sum.elim_inl, Sum.elim_inr] at I
    rw [← e1, ← R] at I
    have v1 : ∀ j, F (Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j))) = y j := fun j => by
      have := orb ((s + 1) * m + 1) (xw cs χ (s + 1)) j
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v2 : ∀ x : ℕ × B, F (Z ((x.1 : ℝ) * μ) (lv cs χ ω x)) = y x.2 := fun x => by
      have := orb (x.1 * m) (xw cs χ x.1) x.2
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v3 : F (Z ((s : ℝ) * μ + φ) (lv cs χ ω (s, i))) = y i := by
      have := orb (s * m + 1) (xw cs χ s) i
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v4 : F (Z (((s : ℝ) + 2) * μ + φ) (lv cs χ ω (s + 2, i))) = y i := by
      have := orb ((s + 2) * m + 1) (xw cs χ (s + 2)) i
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    simp only [v1, v2] at I
    rw [e2, ← row_sum P0 hω hM C hi hs hs' y] at I
    have I2 := G.sub (Z ((s : ℝ) * μ + φ) (lv cs χ ω (s, i))) (Z (((s : ℝ) + 2) * μ + φ) (lv cs χ ω (s + 2, i)))
    rw [I, v3, v4] at I2
    have E : ∑ j, N i j * y j = ∑ j, entM cs χ μ φ ω (s + 1) X b i j * y j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    rw [E]; linarith
  obtain ⟨h0, hE⟩ := N_pos P0 hω hM hN
  have y0 : ∀ j, y j = 0 := fun j => heights_zero h0 hM.2 (fun i j h => by
    obtain ⟨h3, h4⟩ := (SimpleGraph.fromRel_adj _ i j).1 h
    exact hE i j h3 (h4.elim id fun h5 => by rwa [M.symmetric i j])) (fun i => by rw [hy]; exact Fn _) row hρ j
  -- all rays
  obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
  obtain ⟨L, hL'⟩ := G.pl c hc
  obtain ⟨A, A', hP, hcA⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
  have hr : ∀ a ∈ c, L (rays χ m a) = 0 := fun a ha => by
    have hv : a.vx ∈ verts (P1OF.cpfL cs χ m) := by
      rcases (FUSSFAN.mem_cc).1 (hcA ha) with ⟨-, h⟩ | ⟨-, h⟩
      · exact FUSSFAN.fa_vert cs χ hM hV hm hP.1.1 h
      · exact FUSSFAN.fa_vert cs χ hM hV hm hP.2.1.1 h
    obtain ⟨x, g, hx, hvx⟩ := (hV.vert _).1 hv
    obtain ⟨p, hp, rfl⟩ := pl_of cs χ hx.1 hx.2.1
    have h1 : rays χ m a = _ := (congrArg (ray χ m a.cp) hvx).trans (hV.ray _ hx.1 g a.cp)
    rw [lw_pl cs χ hω hM hp] at h1
    have h2 : (2 : ℝ) • rays χ m a = Z (((p.1 * m + if a.cp then 1 else 0 : ℕ) : ℝ) * φ) (ϱ (g * xw cs χ p.1) (ω p.2)) := by
      rw [h1, map_smul]
      show (2 : ℝ) • Z _ ((1 / 2 : ℝ) • ϱ g (ϱ (xw cs χ p.1) (ω p.2))) = _
      rw [Z_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, F16.Glue.geometricRepresentation_mul_apply]
      congr 1
      show Real.pi * ((m : ℝ) * ((p.1 : ℤ) : ℝ) + if a.cp then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = _
      rw [Int.cast_natCast, hφ]
      split_ifs <;> push_cast <;> ring
    have h3 : (2 : ℝ) • rays χ m a ∈ coneOf (rays χ m) c := cone_smul zero_le_two (cone_ray ha)
    have h4 := hL' _ h3
    rw [h2, orb, y0, ← h2, map_smul, smul_eq_mul] at h4
    linarith
  obtain ⟨l, hl, e⟩ := hz
  rw [hL' z ⟨l, hl, e⟩, e, map_sum]
  exact Finset.sum_eq_zero fun a ha => by rw [map_smul, hr a ha, smul_zero]

end Zero

end Part7

/-! ## Part 8. Existence of the matrix, the criterion -/

section Part8
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)
open FUSSRAY (ray wL)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {μ φ : ℝ} {ω : B → B →₀ ℝ}

/-- the row does not change if all times grow by `2` -/
theorem entM_up (t : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ) (i j : B) : entM cs χ μ φ ω (t + 2) (X.image up) b i j = entM cs χ μ φ ω t X (fun x => b (up x)) i j := by
  have e0 : ∀ x : ℕ × B, tu μ φ (t + 2) (up x) = tu μ φ t x := fun x => by unfold tu up; push_cast; ring
  unfold entM
  rw [Finset.sum_image up_inj.injOn, Finset.sum_filter, Finset.sum_filter, Finset.sum_image up_inj.injOn]
  simp only [e0]
  have e3 : ∀ x : ℕ × B, ⟪rt cs χ (t + 2, j), lv cs χ ω (up x)⟫ = ⟪rt cs χ (t, j), lv cs χ ω x⟫ := fun x => by
    rw [lv_up, show ((t + 2, j) : ℕ × B) = up (t, j) from rfl, rt_up, F16.Glue.geometricForm_geometricRepresentation]
  simp only [e3]
  rfl

theorem entM_congr {t : ℕ} {X : Finset (ℕ × B)} {b b' : ℕ × B → ℝ} (h : ∀ x ∈ X, b x = b' x) (i j : B) : entM cs χ μ φ ω t X b i j = entM cs χ μ φ ω t X b' i j := by
  unfold entM
  rw [Finset.sum_congr rfl fun x hx => by rw [h x hx], Finset.sum_congr (s₁ := X.filter fun x => x.2 = j) rfl fun x hx => by rw [h x (Finset.mem_filter.1 hx).1]]

variable (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

theorem rowM_all {i : B} {t : ℕ} (ht : 1 ≤ t) {X₀ : Finset (ℕ × B)} {b₀ : ℕ × B → ℝ} (C₀ : CarrierAt cs χ ω t i X₀ b₀) (k : ℕ) :
    ∃ X b, CarrierAt cs χ ω (t + 2 * k) i X b ∧ ∀ j, entM cs χ μ φ ω t X₀ b₀ i j = entM cs χ μ φ ω (t + 2 * k) X b i j := by
  induction k with
  | zero => exact ⟨X₀, b₀, C₀, fun j => rfl⟩
  | succ k ih =>
    obtain ⟨X, b, C, he⟩ := ih
    have hb : (fun x : ℕ × B => (fun y : ℕ × B => b (y.1 - 2, y.2)) (up x)) = b := by
      funext x; show b (x.1 + 2 - 2, x.2) = b x; rw [Nat.add_sub_cancel]
    rw [show t + 2 * (k + 1) = t + 2 * k + 2 by ring]
    exact ⟨X.image up, fun y => b (y.1 - 2, y.2), (carrier_up (by omega) _ _).2 (by rw [hb]; exact C), fun j => by rw [entM_up, hb]; exact he j⟩

include hω hM in
/-- **there is exactly one matrix `N(μ, φ)`** -/
theorem angle_unique (μ φ : ℝ) : ∃! N : Matrix B B ℝ, IsAngleMatrix cs χ μ φ ω N := by
  classical
  choose s s1 s2 s3 using first cs χ hM
  choose X₀ b₀ C₀ using fun i => carrier_ex hω hM (s1 i) (s2 i) (s3 i)
  refine ⟨fun i j => entM cs χ μ φ ω (s i + 1) (X₀ i) (b₀ i) i j, fun i t ht hp => ?_, fun N hN => ?_⟩
  · have h1 := s1 i; have h2 := s2 i; have h3 := s3 i; have h4 := bit_le χ i
    obtain ⟨k, rfl⟩ : ∃ k, t = s i + 1 + 2 * k := ⟨(t - (s i + 1)) / 2, by omega⟩
    exact rowM_all (by omega) (C₀ i) k
  · funext i j
    have h1 := s1 i; have h2 := s2 i; have h3 := s3 i
    obtain ⟨X, b, C, he⟩ := hN i (s i + 1) (by omega) (by omega)
    obtain ⟨h4, h5⟩ := carrier_unique hω hM h1 h2 C (C₀ i)
    rw [he j, ← h4]
    exact entM_congr h5 i j

/-! ### The fan -/

/-- a convex function that is linear on the cones of a complete fan is subadditive -/
theorem subadd_of_convex {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ)
    {f : U → ℝ} (hf : LinearOnFan r Φ f) (hc : ConvexOn ℝ Set.univ f) (z z' : U) : f (z + z') ≤ f z + f z' := by
  obtain ⟨c, hcΦ, h1⟩ := hF.2.2.2.2 (z + z') trivial
  obtain ⟨L, hL⟩ := hf c hcΦ
  have h2 := cone_smul (t := 1 / 2) (by norm_num) h1
  have h3 := hc.2 (Set.mem_univ z) (Set.mem_univ z') (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [← smul_add, hL _ h2, map_smul, ← hL _ h1, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h3
  linarith

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hm : 2 ≤ m)

include hM hV hm in
/-- the fan is an invariant Fuss fan -/
theorem xi_fuss : FUSSRED.IsFussFan cs χ m (FUSSFAN.Xi cs χ m vt) ∧ FUSSRED.ConjInv χ m (FUSSFAN.Xi cs χ m vt) ∧
    ∀ c ∈ FUSSFAN.Xi cs χ m vt, c.image (FUSSA1.zt χ m) ∈ FUSSFAN.Xi cs χ m vt := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hc⟩ := FUSSFAN.cert cs χ hM hV hm
  have key : ∀ (T : Cop Bool (FUSS.FussVtx B) → Cop Bool (FUSS.FussVtx B)), (∀ A A', FUSSFAN.Pr cs χ m vt A A' → ∃ C C', FUSSFAN.Pr cs χ m vt C C' ∧ (FUSSFAN.cc A A').image T = FUSSFAN.cc C C') →
      ∀ c ∈ FUSSFAN.Xi cs χ m vt, c.image T ∈ FUSSFAN.Xi cs χ m vt := fun T hT c hc => by
    obtain ⟨A, A', h, h1⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    obtain ⟨C, C', h2, h3⟩ := hT A A' h
    exact (FUSSFAN.mem_Xi cs χ).2 ⟨C, C', h2, h3 ▸ Finset.image_subset_image h1⟩
  refine ⟨⟨?_, FUSSFAN.halves cs χ hM hV hm1, fun w => key _ fun A A' h => ?_, key _ fun A A' h => ?_⟩, key _ fun A A' h => ?_, key _ fun A A' h => ?_⟩
  · exact F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hc
  · exact ⟨_, _, FUSSFAN.Pr_W cs χ hV hm1 h w, FUSSFAN.im_lft _ _ _⟩
  · exact ⟨_, _, FUSSFAN.Pr_R cs χ hM hV hm1 h, FUSSFAN.im_lft _ _ _⟩
  · exact ⟨_, _, FUSSFAN.Pr_S cs χ hM hV hm1 h, FUSSFAN.im_lft _ _ _⟩
  · exact ⟨_, _, FUSSFAN.Pr_zt cs χ hM hV hm1 h, FUSSFAN.im_cc cs χ _ _⟩

include hω hM hV hm in
/-- **the criterion**: if the spectral radius of `N(mπ/L, π/L)` is greater than `2`, then the fan `X(W, m)` has only linear convex functions -/
theorem rigid_of_rho {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ ((m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) (Real.pi / ((m : ℝ) * χ.order + 2)) ω N)
    (hρ : 2 < spectralRadius ℂ (N.map (algebraMap ℝ ℂ))) :
    (∀ f, LinearOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f → ConvexOn ℝ Set.univ f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
      (¬ ∃ f, LinearOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f ∧ StrictlyConvexOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f) ∧
      (¬ ∃ P, IsFaceFan (rays χ m) (FUSSFAN.Xi cs χ m vt) P) ∧ ¬ ∃ P, IsNormalFan (rays χ m) (FUSSFAN.Xi cs χ m vt) P := by
  have hm1 : 1 ≤ m := by omega
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (rays χ m) (FUSSFAN.Xi cs χ m vt) := (xi_fuss hM hV hm).1.1
  have H := fun f hf hs => rigid_of (f := f) (syms_sym cs χ hM hV hm1) hF (fun F G => good_zero cs χ hM hV hm1 hω hN hρ hF G) hf hs
  obtain ⟨i⟩ := hM.1
  have : Nontrivial ((B →₀ ℝ) × (B →₀ ℝ)) := ⟨(simpleRoot i, 0), 0, fun h => by
    have := DFunLike.congr_fun (congrArg Prod.fst h) i
    simp [simpleRoot] at this⟩
  exact ⟨fun f hf hc => H f hf (subadd_of_convex hF hf hc), corollaries hF H⟩

end Main

end Part8

section Part9
open F1 F16 F74 VIII93U FANRHO
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Uniq
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {m : ℕ} (hM : IsIrreducible M) (hm : 1 ≤ m)

include hM hm in
/-- two models of the vertices agree -/
theorem mdl_eq {vt vt' : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hV' : FUSSFAN.Mdl cs χ m vt') {x : ℤ × (B →₀ ℝ)} (hx : FUSSP1.IsPl cs χ x) (g : W) :
    vt x (ϱ g (FUSSP1.lw χ x)) = vt' x (ϱ g (FUSSP1.lw χ x)) := by
  classical
  have ver : ∀ {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}, FUSSFAN.Mdl cs χ m vt → vt x (ϱ g (FUSSP1.lw χ x)) ∈ verts (P1OF.cpfL cs χ m) := fun {vt} hV => by
    have h := hV.win {x} x.1 g (fun y hy => by
        rw [Finset.mem_singleton.1 hy]
        have := FUSSP1.per_pos cs χ m
        exact ⟨hx, le_rfl, by linarith⟩) (fun y hy z hz hne => absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hne)
    exact FUSSFAN.fa_vert cs χ hM hV hm h (Finset.mem_image_of_mem (fun x => vt x (ϱ g (FUSSP1.lw χ x))) (Finset.mem_singleton_self x))
  refine (((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).2.1 _ (ver hV) false).2 _ (ver hV') false 1 one_pos ?_).2
  rw [one_smul, hV.ray x hx g false, hV'.ray x hx g false]

include hM hm in
theorem lk_eq {vt vt' : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hV' : FUSSFAN.Mdl cs χ m vt') {v v' : FUSS.FussVtx B} (h : FUSSFAN.LK cs χ m vt v v') :
    FUSSFAN.LK cs χ m vt' v v' := by
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨x, x', w, h1, h2, h3, h4, h5, by rw [h6, mdl_eq cs χ hM hm hV hV' h1], by rw [h7, mdl_eq cs χ hM hm hV hV' h2]⟩

include hM hm in
/-- **the fan does not depend on the model of the vertices** -/
theorem xi_eq {vt vt' : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) (hV' : FUSSFAN.Mdl cs χ m vt') : FUSSFAN.Xi cs χ m vt = FUSSFAN.Xi cs χ m vt' := by
  refine Finset.ext fun c => ?_
  rw [FUSSFAN.mem_Xi, FUSSFAN.mem_Xi]
  constructor <;> rintro ⟨A, A', ⟨h1, h2, h3⟩, h4⟩
  · exact ⟨A, A', ⟨h1, h2, fun v hv v' hv' => lk_eq cs χ hM hm hV hV' (h3 v hv v' hv')⟩, h4⟩
  · exact ⟨A, A', ⟨h1, h2, fun v hv v' hv' => lk_eq cs χ hM hm hV' hV (h3 v hv v' hv')⟩, h4⟩

end Uniq

section Rule
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- **the linking rule of the source**: w l_x]` and `v' = [x'; w l_x']` -/
theorem link_rule {m : ℕ} (hM : IsIrreducible M) (hm : 1 ≤ m) {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) {v v' : FUSS.FussVtx B}
    (hv : v ∈ verts (P1OF.cpfL cs χ m)) :
    FUSSFAN.LK cs χ m vt v v' ↔ (v = v' ∨ ({v, v'} : Finset (FUSS.FussVtx B)) ∈ P1OF.cpfL cs χ m) ∨
      ∃ (x x' : ℤ × (B →₀ ℝ)) (w : W), FUSSP1.IsPl cs χ x ∧ FUSSP1.IsPl cs χ x' ∧ 0 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ χ.order ∧
        v = vt x (ϱ w (FUSSP1.lw χ x)) ∧ v' = vt x' (ϱ w (FUSSP1.lw χ x')) := by
  classical
  have ho : (0 : ℤ) ≤ χ.order := Int.natCast_nonneg _
  have hL : (χ.order : ℤ) < FUSSP1.per χ m := by
    show (χ.order : ℤ) < (m : ℤ) * χ.order + 2
    have a2 : χ.order ≤ m * χ.order := Nat.le_mul_of_pos_left _ hm
    have a3 : (χ.order : ℤ) ≤ (m : ℤ) * χ.order := by exact_mod_cast a2
    omega
  constructor
  · rintro ⟨x, x', w, h1, h2, h3, h4, h5, h6, h7⟩
    by_cases h : x'.1 - x.1 ≤ χ.order
    · exact Or.inr ⟨x, x', w, h1, h2, h3, h, h6, h7⟩
    · refine Or.inl (Or.inr ?_)
      rw [h6, h7]
      exact FUSSFAN.edge cs χ hV h1 h2 (by omega) h4 (h5.resolve_left h) w
  · rintro ((rfl | h) | ⟨x, x', w, h1, h2, h3, h4, h5, h6⟩)
    · obtain ⟨x, g, hx, rfl⟩ := (hV.vert _).1 hv
      exact ⟨x, x, g, hx.1, hx.1, by rw [sub_self], by rw [sub_self]; exact FUSSP1.per_pos cs χ m, Or.inl (by rw [sub_self]; exact ho), rfl, rfl⟩
    · obtain ⟨f, hf, hs, hc⟩ := hV.pure _ h
      obtain ⟨z, u, hz, rfl⟩ := (hV.full f).1 ⟨hf, hc⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hs (Finset.mem_insert_self _ _))
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rw [← hi, ← hj]
      exact FUSSFAN.LK_self cs χ hM hV hz u i j
    · exact ⟨x, x', w, h1, h2, h3, by omega, Or.inl h4, h5, h6⟩

/-- **the cones of `X(W, m)` as in the source**: the ray sets are the subsets of `r₁(A) ∪ r₂(A')` for the pairs of facets `A`, `A'` of `K` such that each pair in `A × A'` is linked -/
theorem mem_rule {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} {c : Finset (Cop Bool (FUSS.FussVtx B))} :
    c ∈ FUSSFAN.Xi cs χ m vt ↔ ∃ A A', ((A ∈ P1OF.cpfL cs χ m ∧ A.card = Fintype.card B) ∧ (A' ∈ P1OF.cpfL cs χ m ∧ A'.card = Fintype.card B) ∧
      ∀ v ∈ A, ∀ v' ∈ A', FUSSFAN.LK cs χ m vt v v') ∧ c ⊆ A.image (Cop.mk false) ∪ A'.image (Cop.mk true) := FUSSFAN.mem_Xi cs χ

end Rule

theorem unitProof_FUSSNP : UNIT_FUSSNP := by
  intro B W _ _ M _ _ cs hM χ
  have mp : ∀ {μ φ : ℝ}, 0 < φ → 2 * φ ≤ μ → (χ.order : ℝ) * μ + 2 * φ = Real.pi → Par χ.order μ φ := fun h1 h2 h3 => ⟨by linarith, h1, h3⟩
  refine ⟨fun ω hω μ φ h1 h2 h3 => ⟨angle_unique hω hM μ φ, fun hc h4 N hN => rho_gt_two (mp h1 h2 h3) hω hM hN hc h4 h2⟩, fun m hm => ⟨?_, ?_⟩⟩
  · obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (show 1 ≤ m by omega)
    exact ⟨_, ⟨vt, hV, rfl⟩, by rintro Φ ⟨vt', hV', rfl⟩; exact xi_eq cs χ hM (by omega) hV' hV⟩
  rintro Φ ⟨vt, hV, rfl⟩
  refine ⟨xi_fuss hM hV hm, fun ω N hω hN hρ => rigid_of_rho hω hM hV hm hN hρ, fun hc h4 => ?_⟩
  obtain ⟨-, ω, -, -, hω, -⟩ := data_exist B W M cs hM
  obtain ⟨N, hN, -⟩ := angle_unique (χ := χ) hω hM (m * Real.pi / (m * χ.order + 2)) (Real.pi / (m * χ.order + 2))
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL := LR_pos cs χ m
  refine rigid_of_rho hω hM hV hm hN (rho_gt_two (mp (by positivity) ?_ ?_) hω hM hN hc h4 ?_)
  · rw [← mul_div_assoc]; gcongr
  · field_simp
  · rw [← mul_div_assoc]; gcongr

/-- **for each finite irreducible Coxeter group of rank `≥ 3`** there is a two-colouring (the diagram is a tree); and for each two-colouring `χ`, if the Coxeter number `χ.order` is greater than `4`, then for
each `m ≥ 2` the fan `X(W, m)` exists, it is a complete simplicial fan, and it is not polytopal -/
theorem not_polytopal (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (hc : 3 ≤ Fintype.card B) :
    Nonempty (Bicolouring cs) ∧ ∀ χ : Bicolouring cs, 4 < χ.order → ∀ m : ℕ, 2 ≤ m → ∃ Φ, IsClusterFan cs χ m Φ ∧ IsCompleteFan ⊤ (rays χ m) Φ ∧ NotPolytopal (rays χ m) Φ := by
  obtain ⟨χ₀, -⟩ := data_exist B W M cs hM
  refine ⟨⟨χ₀⟩, fun χ h4 m hm => ?_⟩
  obtain ⟨⟨Φ, hΦ, -⟩, h⟩ := (unitProof_FUSSNP B W M cs hM χ).2 m hm
  exact ⟨Φ, hΦ, (h Φ hΦ).1.1.1, (h Φ hΦ).2.2 hc h4⟩

end Part9

end FUSSNP
