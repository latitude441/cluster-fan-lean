/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6sec3
public import Library.Steps.P6s3
public import Library.Steps.P6deg
public import Library.Steps.P6ori
public import Library.Steps.P1l34
public import Library.Steps.Faneqv
public import Library.Steps.Fansphere
public import Library.Base074.Main
public import Library.Steps.P6i3
public import Library.Steps.Conj86full
public import Library.Steps.Rhoint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VI1STEP
open F16 P6V

/-- Two clusters are adjacent and their common wall lies in `r^⊥`: they are different, they have all labels but one in common, `r` is a root, and
`(l_b, r) = 0` for each common label `b`. -/
def Adjacent {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ))
    (r : B →₀ ℝ) : Prop :=
  C ≠ C' ∧ (∃ E : Finset (B →₀ ℝ), E ⊆ C ∧ E ⊆ C' ∧ E.card + 1 = C.card ∧ ∀ b ∈ E, F16.CoxeterMatrix.geometricForm M (lpt χ b) r = 0) ∧ r ∈ roots cs

/-- Lemma 3.8. -/
def FOLDS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ∀ D ∈ clusters χ, ∀ r : B →₀ ℝ, Adjacent χ C C' r →
      ∃ s : W, (∀ v, F16.CoxeterSystem.geometricRepresentation cs s v = reflectIn M r v) ∧
        ∀ ρ ρ' : W, Partner χ C D ρ → Partner χ C' D ρ' →
          (ρ' = ρ ∨ ρ' = s * ρ) ∧
          ∀ g g' : (B →₀ ℝ) → (B →₀ ℝ), (∀ e ∈ D, P6SEC3.IsG χ C e (g e)) → (∀ e ∈ D, P6SEC3.IsG χ C' e (g' e)) →
            (∀ e ∈ D, g' e = g e) ∨ (∀ e ∈ D, g' e = reflectIn M r (g e))

end VI1STEP

namespace VI1STEP
open F1 F16
attribute [local instance] P6V.rootOrder
attribute [-instance] Finsupp.instDecidableEq

/-- `f` maps the vertices of `K` to vertices; `φ` is the map that `f` induces on the reduced integral homology `H_d(K; ℤ)`: the class of the cycle `z` goes to
the class of the image chain `f_# z`, `f_# [x_0, ..., x_d] = [f x_0, ..., f x_d]`. -/
def IsInducedMap {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℤ) (f : V → V) (φ : homology K d →ₗ[ℤ] homology K d) : Prop :=
  ∀ z : LinearMap.ker (bd K d (d - 1)), ∃ h : FANEQV.push K d f z.1 ∈ LinearMap.ker (bd K d (d - 1)),
    φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨FANEQV.push K d f z.1, h⟩

/-- The map `f` of the sphere `K` of dimension `d` has the degree `m`: it induces the multiplication by `m` on `H_d(K; ℤ)`. -/
def HasDegree {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℤ) (f : V → V) (m : ℤ) : Prop :=
  ∃ φ : homology K d →ₗ[ℤ] homology K d, IsInducedMap K d f φ ∧ ∀ x, φ x = m • x

open Classical in
/-- Lemma 4.2. -/
def DEGREES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B →
    ∀ χ : Bicolouring cs,
      -- the sphere `|G|` of dimension `n - 1`
      (Nonempty (↥(P5C511S.Realization (gammaC χ)) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card B))) 1)) ∧
        IsHomologySphere (gammaC χ) ((Fintype.card B : ℤ) - 1) ∧ Nonempty (homology (gammaC χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] ℤ)) ∧
      (∀ e : Bool,
        -- `F` is a simplicial automorphism of `G`
        (Set.BijOn (F49.tauC χ e) (aPos cs) (aPos cs) ∧ ∀ f : Finset (B →₀ ℝ), f ⊆ aPos cs → (f ∈ gammaC χ ↔ f.image (F49.tauC χ e) ∈ gammaC χ)) ∧
        -- its degree is `(-1)^|J'|`
        (∀ m : ℤ, HasDegree (gammaC χ) ((Fintype.card B : ℤ) - 1) (F49.tauC χ e) m ↔ m = (-1) ^ (Finset.univ.filter fun j => χ.colour j = e).card) ∧

        ∀ C ∈ gammaC χ, C.card = Fintype.card B → ∀ L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), (∀ a ∈ C, L (P6V.lpt χ a) = P6V.lpt χ (F49.tauC χ e a)) →
          LinearMap.det L = (-1) ^ (Finset.univ.filter fun j => χ.colour j = e).card) ∧
      ∀ s r : ℤ, HasDegree (gammaC χ) ((Fintype.card B : ℤ) - 1) (F49.tauC χ true) s → HasDegree (gammaC χ) ((Fintype.card B : ℤ) - 1) (F49.tauC χ false) r →
        s * r = (-1) ^ Fintype.card B

end VI1STEP

namespace VI1STEP
open F16 F18
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Theorem C, which is Theorem 9.1.

Source: Theorem 8.6 of the paper on the doubled fan (the trace of a rotation on the top homology).

Hand proof: The rotation R is a permutation of the vertices with R^(h+2) = 1, and h+2 is its exact
order; so R^k has the order (h+2)/gcd(h+2,k). An integral power R^k equals R^m for the residue m of
k modulo h+2, and gcd(h+2,k) = gcd(h+2,m); so we may take k >= 0. The map a R^k is a simplicial
automorphism, so it induces maps on the reduced homology. The library theorem on its trace is proved
in two steps. First, the trace is the signed number of the fixed faces, and this number is counted
for the root of unity that belongs to R^k with the parking functions of W; it gives (-1)^n
(-h-1)^(dim ker(w - mu0)). Second, let mu be any root of unity of the same order. A field
automorphism sigma with sigma(mu0) = mu can be chosen to fix the h-th roots of unity. The trace of
the Coxeter element is -n + sum of (2 cos(pi/m_ij))^2 over the pairs with different colours, and it
is a sum of h-th roots of unity, so sigma fixes it. As sigma does not increase any of these squares,
it fixes each square and changes the numbers 2 cos(pi/m_ij) only by signs. The diagram is a tree, so
the signs come from a diagonal matrix, and the ranks of w - mu0 and w - mu are equal.

Fidelity: The statement also contains the existence of R and of the action of w as permutations of
the vertices and the order of R^k. The second step is the printed proof. The first step is by a
count of fixed faces; the printed proof takes it from the theorem on orbit complexes. -/
def ROTATIONS : Prop :=
  ∀ Q : CoxFactor,
    (∃ R : Equiv.Perm (LTJ.Vt Q), ∀ v, (R v).1 = Rx Q.chi v.1) ∧ (∀ w : Q.G, ∃ a : Equiv.Perm (LTJ.Vt Q), ∀ v, (a v).1 = act Q.cs w v.1) ∧
    ∀ R : Equiv.Perm (LTJ.Vt Q), (∀ v, (R v).1 = Rx Q.chi v.1) → ∀ k : ℤ,
      orderOf (R ^ k) = (Q.chi.order + 2) / Int.gcd (Q.chi.order + 2) k ∧
      ∀ (w : Q.G) (a : Equiv.Perm (LTJ.Vt Q)), (∀ v, (a v).1 = act Q.cs w v.1) →
        ∀ μ : ℂ, orderOf μ = (Q.chi.order + 2) / Int.gcd (Q.chi.order + 2) k →
          (∃ φ, LTJ.Induced Q (a * R ^ k) φ) ∧ ∀ φ, LTJ.Induced Q (a * R ^ k) φ →
            LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
              (-1 : ℚ) ^ Fintype.card Q.B * (-(Q.chi.order : ℚ) - 1) ^ Module.finrank ℂ
                (LinearMap.ker ((F16.CoxeterSystem.geometricRepresentation Q.cs w).baseChange ℂ - μ • (LinearMap.id : TensorProduct ℝ ℂ (Q.B →₀ ℝ) →ₗ[ℂ] TensorProduct ℝ ℂ (Q.B →₀ ℝ))))

end VI1STEP

namespace VI1STEP
open MvPolynomial NCCount

/-- `Park_c(M)`: the tuples `(C; v_0, ..., v_M)` with `v_0 v_1 ⋯ v_M = c`, `∑ ℓ_T(v_i) = n` and `C` a left coset of `W(v_0)`, the group of the elements of `W`
that fix each vector which `v_0` fixes. -/
def Park {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (M : ℕ) : Set (Set W × (Fin (M + 1) → W)) :=
  {p | (List.ofFn p.2).prod = c ∧ ∑ i, refLen W (p.2 i) = n ∧
    ∃ u : W, p.1 = {g | ∃ t : W, (∀ v : EuclideanSpace ℝ (Fin n), (p.2 0).1 v = v → t.1 v = v) ∧ g = u * t}}

/-- The generator `g (C; v_0, ..., v_M) = (C b⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(M-1))`, `b = c v_M c⁻¹`. -/
def parkGen {G : Type} [Group G] (c : G) {M : ℕ} (p : Set G × (Fin (M + 1) → G)) : Set G × (Fin (M + 1) → G) :=
  let b := c * p.2 (Fin.last M) * c⁻¹
  ({g | ∃ t ∈ p.1, g = t * b⁻¹},
    fun i => if i.val = 0 then b * p.2 0 * b⁻¹ else if i.val = 1 then b else p.2 ⟨i.val - 1, by omega⟩)

/-- The action of `u ∈ W` on `V_ℂ = ℂ^n`. -/
noncomputable def actC {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (u : W) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Matrix.toLin' (Matrix.of fun i j => (((u.1 (EuclideanSpace.single j 1)) i : ℝ) : ℂ))

/-- Theorem 9.3. -/
def PARKING : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (M : ℕ), IsFinIrrRefl W → IsCoxeterElt W c → 1 ≤ M →
    ∀ x : Module.Basis (Fin n) ℂ (Module.Dual ℂ (Fin n → ℂ)), ∃ θ : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ i, (θ i).IsHomogeneous (M * orderOf c + 1)) ∧
      -- (1)
      ((∀ v, (∀ i, eval v (θ i) = 0) ↔ v = 0) ∧ Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range θ)) ∧
        ∀ T : Module.Dual ℂ (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, (∀ i, T (x i) = θ i) →
          ∀ (u : W) (l : Module.Dual ℂ (Fin n → ℂ)) (v : Fin n → ℂ), eval v (T (l ∘ₗ actC u)) = eval (actC u v) (T l)) ∧
      -- (2)
      ({v | ∀ i, eval v (θ i) = x i v}.ncard = (M * orderOf c + 1) ^ n ∧
        ∀ e : Fin n → Fin n → ℂ, (∀ i j, x i (e j) = if i = j then 1 else 0) → ∀ v, (∀ i, eval v (θ i) = x i v) →
          IsUnit (Matrix.of fun i j => fderiv ℂ (fun y => eval y (θ i) - x i y) v (e j))) ∧
      -- (3)
      ∃ Ψ : (Fin n → ℂ) → Set W × (Fin (M + 1) → W), Set.BijOn Ψ {v | ∀ i, eval v (θ i) = x i v} (Park W c M) ∧
        ∀ v ∈ {v | ∀ i, eval v (θ i) = x i v},
          (∀ u : W, actC u v ∈ {v | ∀ i, eval v (θ i) = x i v} ∧ Ψ (actC u v) = ({g | ∃ t ∈ (Ψ v).1, g = u * t}, (Ψ v).2)) ∧
          Complex.exp (2 * Real.pi * Complex.I / (M * orderOf c)) • v ∈ {v | ∀ i, eval v (θ i) = x i v} ∧
          Ψ (Complex.exp (2 * Real.pi * Complex.I / (M * orderOf c)) • v) = parkGen c (Ψ v)

end VI1STEP

namespace VI1STEP

/-- The clauses of the earlier paper on twisted integral duality: Lemma 3.8, Lemma 4.2, Theorem C = Theorem 9.1 with the order of `R^k`, Theorem 9.3. -/
def UNIT_VI1STEP : Prop := FOLDS ∧ DEGREES ∧ ROTATIONS ∧ PARKING

end VI1STEP

namespace VI1STEP.Fold
open F16 P6V Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

omit [Fintype B] in
theorem reflect_neg (r v : B →₀ ℝ) : reflectIn M (-r) v = reflectIn M r v := by
  unfold reflectIn
  simp only [map_neg, LinearMap.neg_apply, neg_neg, smul_neg]
  rw [mul_neg, neg_div, neg_smul, neg_neg]

/-- the reflection of a root is the action of an element of `W`, and this element is the root reflection -/
theorem root_reflection {r : B →₀ ℝ} {t : W} (h : IsRootReflection cs r t) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs t v = reflectIn M r v := by
  obtain ⟨w, i, hi, rfl⟩ := h
  have hr : F16.CoxeterMatrix.geometricForm M r r = 1 := hi ▸ F16.Glue.geometricForm_root_self cs w i
  rw [F16.Glue.geometricRepresentation_conj_apply, hi]
  unfold reflectIn
  rw [hr, div_one, F16.Glue.geometricForm_comm v r]

theorem folds : FOLDS := by
  intro B W _ M _ _ cs hirr χ C hC C' hC' D hD r ⟨hne, ⟨E, hE, hE', hcard, h0⟩, hr⟩
  -- the positive root of the wall
  obtain ⟨p, hp, hrp⟩ : ∃ p ∈ positiveRoots cs, r = p ∨ r = -p := by
    rcases (F8.root_nonneg_or_nonpos cs r hr).1 with h | h
    · exact ⟨r, ⟨hr, h⟩, Or.inl rfl⟩
    · exact ⟨-r, ⟨(F8.neg_mem_roots_iff cs r).2 hr, fun j => by simpa using neg_nonneg.mpr (h j)⟩, Or.inr (neg_neg r).symm⟩
  have hrefl : ∀ v, reflectIn M r v = reflectIn M p v := fun v => by
    rcases hrp with rfl | rfl
    · rfl
    · exact reflect_neg p v
  have hcc : C.card = C'.card := (HXP6S3Aux.card_of_mem_clusters hC).trans (HXP6S3Aux.card_of_mem_clusters hC').symm
  have hEI : E = C ∩ C' := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_inter hE hE') ?_
    have h1 : (C ∩ C').card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h =>
      hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h) hcc.ge)⟩)
    omega
  have hw : IsWall χ C C' p := by
    refine ⟨hne, by rw [← hEI]; exact hcard, hp, fun b hb => ?_⟩
    have := h0 b (by rw [hEI]; exact hb)
    rcases hrp with rfl | rfl
    · exact this
    · rwa [map_neg, neg_eq_zero] at this
  obtain ⟨s, hs, hsu⟩ := (F16.Glue.rootReflection_bijective cs).1 p hp
  refine ⟨s, fun v => (root_reflection hs v).trans (hrefl v).symm, fun ρ ρ' hρ hρ' => ⟨?_, fun g g' hg hg' => ?_⟩⟩
  · rcases HXP6S3Aux.partners_across_wall hirr hC hD hw hρ hρ' with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [← hsu _ h]; group)
  · rcases (HXP6SEC3Aux.partners_folds hirr (χ := χ)).2.2 C hC C' hC' D hD p hw g g' hg hg' with h | h
    · exact Or.inl h
    · exact Or.inr fun e he => (h e he).trans (hrefl _).symm

end VI1STEP.Fold

namespace VI1STEP.Deg
open F1 F16
attribute [local instance] P6V.rootOrder
attribute [-instance] Finsupp.instDecidableEq
open private tupleDet coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori

section Fan
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- the cones of the clusters form a complete simplicial fan with the rays `l_a = λ(a)` -/
theorem fan : F74.IsCompleteFan (⊤ : Submodule ℝ (B →₀ ℝ)) (TWU.lamV χ) (gammaC χ) := by
  refine ⟨F16.CpfApi.gammaC_isComplex cs χ, fun _ _ _ _ => Submodule.mem_top, fun c hc => HXP1L34Aux.face_independent χ hc, fun c hc c' hc' => ?_, fun x _ => ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨t, ht, hx⟩, ⟨u, hu, hx'⟩⟩
      have h := HXP1L34Aux.coefficients_unique χ hc hc' t u ht hu (hx.symm.trans hx')
      refine ⟨t, fun a ha => ht a (Finset.mem_inter.1 ha).1, ?_⟩
      rw [hx]
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_
      have := h a
      rw [ite_eq_left ha, ite_eq_right fun h' => hna (Finset.mem_inter.2 ⟨ha, h'⟩)] at this
      rw [this, zero_smul]
    · rintro ⟨t, ht, hx⟩
      refine ⟨⟨fun a => if a ∈ c ∩ c' then t a else 0, fun a _ => ?_, ?_⟩, ⟨fun a => if a ∈ c ∩ c' then t a else 0, fun a _ => ?_, ?_⟩⟩
      · dsimp only; split_ifs with h
        exacts [ht a h, le_rfl]
      · rw [hx]
        refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun a ha => ?_) fun a ha => ?_
        · dsimp only; rw [ite_eq_right (Finset.mem_sdiff.1 ha).2, zero_smul]
        · dsimp only; rw [ite_eq_left ha]
      · dsimp only; split_ifs with h
        exacts [ht a h, le_rfl]
      · rw [hx]
        refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right (fun a ha => ?_) fun a ha => ?_
        · dsimp only; rw [ite_eq_right (Finset.mem_sdiff.1 ha).2, zero_smul]
        · dsimp only; rw [ite_eq_left ha]
  · obtain ⟨C, hC, t, ht, hx⟩ := (HXP1L34Aux.cluster_cover_support χ).1 x
    exact ⟨C, hC.1, t, ht, hx⟩

theorem rank_top : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = Fintype.card B := by
  rw [finrank_top, Module.finrank_finsupp_self]

theorem sphere : IsHomologySphere (gammaC χ) ((Fintype.card B : ℤ) - 1) := by
  have h := F74.fanSphere _ _ _ _ _ (fan χ)
  rwa [rank_top] at h

theorem homeo : Nonempty (↥(P5C511S.Realization (gammaC χ)) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (Fintype.card B))) 1)) := by
  have h := (FANSPHERE.unitProof_FANSPHERE.2.1 _ _ _ _ _ (fan χ)).2
  rwa [rank_top] at h

theorem top : Nonempty (homology (gammaC χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] ℤ) := by
  have h := ((sphere χ).2 ∅ (sphere χ).1.1 ((Fintype.card B : ℤ) - 1)).1 (by simp)
  rwa [F1.Sphere.link_empty] at h

end Fan

section Abstract
variable {V : Type} [LinearOrder V] {K : Finset (Finset V)} {d : ℤ}

/-- in the top dimension a class is zero only for the zero cycle -/
theorem mk_inj (h0 : faces K (d + 1) = ∅) {z z' : LinearMap.ker (bd K d (d - 1))}
    (h : (Submodule.Quotient.mk z : homology K d) = Submodule.Quotient.mk z') : z = z' := by
  rw [Submodule.Quotient.eq] at h
  obtain ⟨c, hc⟩ := h
  have : IsEmpty (faces K (d + 1)) := by rw [h0]; exact Finset.isEmpty_coe_sort.2 rfl
  have hc0 : c = 0 := funext fun x => isEmptyElim x
  rw [hc0, map_zero] at hc
  exact sub_eq_zero.1 (Subtype.ext hc.symm)

/-- one cycle that is not zero and goes to its multiple by `ε` determines the degree -/
theorem degree_of_cycle (h0 : faces K (d + 1) = ∅) (hZ : Nonempty (homology K d ≃ₗ[ℤ] ℤ)) {f : V → V} {ε : ℤ} (c : LinearMap.ker (bd K d (d - 1)))
    (hc : c ≠ 0) (hf : FANEQV.push K d f c.1 = ε • c.1) (m : ℤ) : HasDegree K d f m ↔ m = ε := by
  obtain ⟨E⟩ := hZ
  let q : LinearMap.ker (bd K d (d - 1)) →ₗ[ℤ] ℤ := (E.toLinearMap : homology K d →ₗ[ℤ] ℤ) ∘ₗ Submodule.mkQ ((LinearMap.range (bd K (d + 1) d)).comap (LinearMap.ker (bd K d (d - 1))).subtype)
  have hq : Function.Injective q := fun x y h => mk_inj h0 (E.injective h)
  have hqc : q c ≠ 0 := fun h => hc (hq (h.trans (map_zero q).symm))
  -- the image chain of each cycle
  have hall : ∀ z : LinearMap.ker (bd K d (d - 1)), FANEQV.push K d f z.1 = ε • z.1 := fun z => by
    have h1 : q c • z = q z • c := hq (by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm])
    have h2 : q c • z.1 = q z • c.1 := congrArg Subtype.val h1
    have h3 : q c • FANEQV.push K d f z.1 = q c • (ε • z.1) := by
      rw [← map_smul, h2, map_smul, hf, smul_comm, ← h2, smul_comm]
    funext x
    have h4 := congrFun h3 x
    exact mul_left_cancel₀ hqc h4
  have hmem : ∀ z : LinearMap.ker (bd K d (d - 1)), FANEQV.push K d f z.1 ∈ LinearMap.ker (bd K d (d - 1)) := fun z => by
    rw [hall z]; exact Submodule.smul_mem _ _ z.2
  constructor
  · rintro ⟨φ, h1, h2⟩
    obtain ⟨h, h3⟩ := h1 c
    rw [h2, ← Submodule.Quotient.mk_smul] at h3
    have h4 := congrArg Subtype.val (mk_inj h0 h3)
    have h5 : m • c = ε • c := Subtype.ext (h4.trans hf)
    have h6 := congrArg q h5
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h6
    exact mul_right_cancel₀ hqc h6
  · rintro rfl
    refine ⟨m • LinearMap.id, fun z => ⟨hmem z, ?_⟩, fun x => rfl⟩
    change m • (Submodule.Quotient.mk z : homology K d) = _
    rw [← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (hall z).symm)

end Abstract

section Clusters
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) {n : ℕ}

local notation "V" => (B →₀ ℝ)

omit [Finite W] in
theorem tupleDet_perm (e : B ≃ Fin (n + 1)) (f : Fin (n + 1) → V) (σ : Equiv.Perm (Fin (n + 1))) :
    tupleDet χ e (f ∘ σ) = (Equiv.Perm.sign σ : ℝ) * tupleDet χ e f := by
  let q := e.symm.permCongr σ
  let A : Matrix B B ℝ := Matrix.of fun i j => TWU.lamV χ (f (e j)) i
  have h : A.submatrix id q = Matrix.of (fun (i j : B) => TWU.lamV χ ((f ∘ σ) (e j)) i) := by
    ext i j
    simp [A, q, Matrix.submatrix_apply]
  change (Matrix.of fun (i j : B) => TWU.lamV χ ((f ∘ σ) (e j)) i).det = _
  rw [← h, Matrix.det_permute']
  simp [q, A, tupleDet]

theorem sign_unit (u : ℤˣ) (x : ℝ) : (SignType.sign (((u : ℤ) : ℝ) * x) : ℤ) = (u : ℤ) * (SignType.sign x : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Left.sign_neg]

open Classical in
/-- the cycle of the determinant signs is multiplied by `(-1)^|J'|` -/
theorem push_cycle (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (hrank : n + 1 = Fintype.card B) (en : B ≃ Fin (n + 1)) (e : Bool) :
    FANEQV.push (gammaC χ) ((Fintype.card B : ℤ) - 1) (F49.tauC χ e) (fun t => coefficient χ en t.1) =
      ((-1) ^ (Finset.univ.filter fun j => χ.colour j = e).card : ℤ) • fun t => coefficient χ en t.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := (P6DEG.unitProof_P6DEG B W M cs hirr hn χ).1 e
  have hinv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 e
  have hsub : ∀ s ∈ gammaC χ, s ⊆ aPos cs := fun s hs => F60.Gamma.subset_aPos_of_mem_gammaC hs
  have hii : ∀ s ∈ gammaC χ, (s.image (F49.tauC χ e)).image (F49.tauC χ e) = s := fun s hs => by
    rw [Finset.image_image]
    refine (Finset.image_congr fun a ha => ?_).trans Finset.image_id
    exact hinv a (hsub s hs ha)
  have h3' : ∀ s ∈ gammaC χ, s.image (F49.tauC χ e) ∈ gammaC χ := fun s hs => by convert h3 s hs
  funext t
  obtain ⟨ht, htc⟩ := F1.Glue.mem_faces_iff.1 t.2
  have htn : t.1.card = n + 1 := by omega
  have hs := h3' _ ht
  have hsc : (t.1.image (F49.tauC χ e)).card = n + 1 := by
    rw [Finset.card_image_of_injOn (h2.mono (Finset.coe_subset.2 (hsub _ ht)))]; exact htn
  have hsf : t.1.image (F49.tauC χ e) ∈ faces (gammaC χ) ((Fintype.card B : ℤ) - 1) := F1.Glue.mem_faces_iff.2 ⟨hs, by omega⟩
  set s := t.1.image (F49.tauC χ e) with hsdef
  have hst : s.image (F49.tauC χ e) = t.1 := hii _ ht
  change ∑ r : faces (gammaC χ) ((Fintype.card B : ℤ) - 1), (if (r : Finset V).image (F49.tauC χ e) = t.1 then FANEQV.isg (F49.tauC χ e) (r : Finset V) else 0) *
    coefficient χ en r.1 = _ * coefficient χ en t.1
  rw [Finset.sum_eq_single ⟨s, hsf⟩]
  · have hst' : (s.image (F49.tauC χ e)).card = n + 1 := by rw [hst]; exact htn
    -- the permutation that sorts the image
    have hex : ∀ i, ∃ j, (s.image (F49.tauC χ e)).orderEmbOfFin hst' j = F49.tauC χ e (s.orderEmbOfFin hsc i) := fun i => by
      have : F49.tauC χ e (s.orderEmbOfFin hsc i) ∈ Set.range ((s.image (F49.tauC χ e)).orderEmbOfFin hst') := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
      exact this
    choose σ₀ hσ₀ using hex
    have hinj : Function.Injective σ₀ := fun i j hij => by
      have h := (hσ₀ i).symm.trans ((congrArg _ hij).trans (hσ₀ j))
      exact (s.orderEmbOfFin hsc).injective (h2 (hsub s hs (Finset.orderEmbOfFin_mem _ _ _)) (hsub s hs (Finset.orderEmbOfFin_mem _ _ _)) h)
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.1 hinj)
    have hisg : FANEQV.isg (F49.tauC χ e) s = Equiv.Perm.sign σ := FANEQV.isg_perm _ s hsc hst' σ hσ₀
    have hcf : ∀ (u : Finset V) (hu : u ∈ gammaC χ) (huc : u.card = n + 1), coefficient χ en u = (SignType.sign (tupleDet χ en (u.orderEmbOfFin huc)) : ℤ) :=
      fun u hu huc => by unfold coefficient; rw [dite_eq_left ⟨hu, huc⟩]
    have hdet : tupleDet χ en (fun i => F49.tauC χ e (s.orderEmbOfFin hsc i)) =
        (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = e).card * tupleDet χ en (s.orderEmbOfFin hsc) := by
      have := h4 s hs (hsc.trans hrank) (en.trans (s.orderIsoOfFin hsc).toEquiv)
      unfold tupleDet
      convert this using 2 <;> rfl
    have hperm : tupleDet χ en (fun i => F49.tauC χ e (s.orderEmbOfFin hsc i)) = (Equiv.Perm.sign σ : ℝ) * tupleDet χ en (t.1.orderEmbOfFin htn) := by
      rw [← tupleDet_perm]
      congr 1
      funext i
      have h := hσ₀ i
      have hh : (s.image (F49.tauC χ e)).orderEmbOfFin hst' (σ₀ i) = t.1.orderEmbOfFin htn (σ₀ i) := by congr 1; simp only [hst]
      exact (hh.symm.trans h).symm
    rw [ite_eq_left hst, hisg, hcf s hs hsc, hcf t.1 ht htn]
    have hu : ((-1 : ℤˣ) ^ (Finset.univ.filter fun j => χ.colour j = e).card : ℤˣ) = ((-1 : ℤˣ) ^ (Finset.univ.filter fun j => χ.colour j = e).card : ℤˣ) := rfl
    have key := congrArg (fun x : ℝ => (SignType.sign x : ℤ)) (hdet.symm.trans hperm)
    have e1 := sign_unit ((-1 : ℤˣ) ^ (Finset.univ.filter fun j => χ.colour j = e).card) (tupleDet χ en (s.orderEmbOfFin hsc))
    have e2 := sign_unit (Equiv.Perm.sign σ) (tupleDet χ en (t.1.orderEmbOfFin htn))
    push_cast at e1 e2 key
    rw [e1, e2] at key
    have hp : ((-1 : ℤ) ^ (Finset.univ.filter fun j => χ.colour j = e).card) * (-1 : ℤ) ^ (Finset.univ.filter fun j => χ.colour j = e).card = 1 := by
      rw [← mul_pow]; simp
    have hq : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := Int.units_coe_mul_self _
    linear_combination ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((-1 : ℤ) ^ (Finset.univ.filter fun j => χ.colour j = e).card) * key
      - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (SignType.sign (tupleDet χ en (s.orderEmbOfFin hsc)) : ℤ) * hp
      + ((-1 : ℤ) ^ (Finset.univ.filter fun j => χ.colour j = e).card) * (SignType.sign (tupleDet χ en (t.1.orderEmbOfFin htn)) : ℤ) * hq
  · intro r _ hr
    rw [ite_eq_right, zero_mul]
    intro h
    refine hr (Subtype.ext ?_)
    have := hii _ (F1.Glue.mem_faces_iff.1 r.2).1
    rw [h] at this
    exact this.symm
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq B] in
theorem colours (c : B → Bool) : (-1 : ℤ) ^ (Finset.univ.filter fun j => c j = true).card * (-1) ^ (Finset.univ.filter fun j => c j = false).card =
    (-1) ^ Fintype.card B := by
  rw [← pow_add]
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B)) (fun j => c j = true)
  rw [Finset.card_univ] at h
  rw [← h]
  congr 2

end Clusters

theorem degrees : DEGREES := by
  intro B W _ _ M _ _ cs hirr hn χ
  obtain ⟨n, hrank⟩ : ∃ n, n + 1 = Fintype.card B := ⟨Fintype.card B - 1, by omega⟩
  let en : B ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hrank.symm
  have h0 : faces (gammaC χ) ((Fintype.card B : ℤ) - 1 + 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨h1, h2⟩ := F1.Glue.mem_faces_iff.1 hs
    have := (F60.gamma_pure cs χ s h1).1
    omega
  -- the cycle of the determinant signs
  have hcyc : bd (gammaC χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) (fun t => coefficient χ en t.1) = 0 := by
    have h := coefficient_cycle χ en hrank hirr hn
    unfold P6V.IsTopCycle at h
    rw [show (Fintype.card B : ℤ) - 1 - 1 = (Fintype.card B : ℤ) - 2 by ring]
    exact h
  have hne : (⟨fun t => coefficient χ en t.1, hcyc⟩ : LinearMap.ker (bd (gammaC χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1))) ≠ 0 := by
    intro h
    obtain ⟨C, hC, -, hc⟩ := (F60.gamma_pure cs χ ∅ (sphere χ).1.1).2
    have h1 := congrFun (congrArg Subtype.val h) ⟨C, F1.Glue.mem_faces_iff.2 ⟨hC, by omega⟩⟩
    have h2 : coefficient χ en C = 0 := h1
    rcases coefficient_unit χ en hC (hc.trans hrank.symm) with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
  have hdeg : ∀ (e : Bool) (m : ℤ), HasDegree (gammaC χ) ((Fintype.card B : ℤ) - 1) (F49.tauC χ e) m ↔ m = (-1) ^ (Finset.univ.filter fun j => χ.colour j = e).card :=
    fun e m => degree_of_cycle h0 (top χ) ⟨_, hcyc⟩ hne (push_cycle χ hirr hn hrank en e) m
  refine ⟨⟨homeo χ, sphere χ, top χ⟩, fun e => ⟨⟨?_, ?_⟩, hdeg e, ?_⟩, fun s r hs hr => ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := (P6DEG.unitProof_P6DEG B W M cs hirr hn χ).1 e
    exact ⟨fun a ha => h1 a ha, h2, fun a ha => ⟨_, h1 a ha, (F49.BaseApi.tau_eq16 cs χ).2.2.2 e a ha⟩⟩
  · obtain ⟨h1, h2, h3', -⟩ := (P6DEG.unitProof_P6DEG B W M cs hirr hn χ).1 e
    have h3 : ∀ f ∈ gammaC χ, f.image (F49.tauC χ e) ∈ gammaC χ := fun f hf => by convert h3' f hf
    intro f hf
    refine ⟨fun h => h3 f h, fun h => ?_⟩
    have := h3 _ h
    rw [Finset.image_image] at this
    have e1 : f.image (F49.tauC χ e ∘ F49.tauC χ e) = f :=
      (Finset.image_congr fun a ha => (F49.BaseApi.tau_eq16 cs χ).2.2.2 e a (hf ha)).trans Finset.image_id
    rwa [e1] at this
  · intro C hC hc L hL'
    have hlam : ∀ a : B →₀ ℝ, P6V.lpt χ a = TWU.lamV χ a := fun a => by
      have h1 := P6I3.unitProof_P6I3 B W M cs χ a
      rw [HXE1Aux.lamP_true] at h1
      exact h1
    have hL : ∀ a ∈ C, L (TWU.lamV χ a) = TWU.lamV χ (F49.tauC χ e a) := fun a ha => by rw [← hlam, ← hlam]; exact hL' a ha
    let σ : B ≃ C := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hc])
    have h4 := (P6DEG.unitProof_P6DEG B W M cs hirr hn χ).1 e |>.2.2.2 C hC hc σ
    let b : Module.Basis B ℝ (B →₀ ℝ) := Finsupp.basisSingleOne
    have hb : ∀ v : B → B →₀ ℝ, (Matrix.of fun i k => v k i).det = b.det v := fun v => by
      rw [Module.Basis.det_apply]; congr 1
    rw [hb, hb] at h4
    have h5 : (fun k => TWU.lamV χ (F49.tauC χ e (σ k : B →₀ ℝ))) = L ∘ fun k => TWU.lamV χ (σ k : B →₀ ℝ) := by
      funext k; exact (hL _ (σ k).2).symm
    rw [h5, b.det_comp] at h4
    have hli : LinearIndependent ℝ fun k => TWU.lamV χ (σ k : B →₀ ℝ) := (HXP1L34Aux.face_independent χ hC).comp σ σ.injective
    have hne : b.det (fun k => TWU.lamV χ (σ k : B →₀ ℝ)) ≠ 0 :=
      ((b.is_basis_iff_det).1 ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_finsupp_self])⟩).ne_zero
    exact mul_right_cancel₀ hne h4
  · rw [(hdeg _ _).1 hs, (hdeg _ _).1 hr]
    exact colours χ.colour

end VI1STEP.Deg

namespace VI1STEP.Rot
open F16 F18
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem iter {Q : CoxFactor} {R : Equiv.Perm (LTJ.Vt Q)} (hR : ∀ v, (R v).1 = Rx Q.chi v.1) (m : ℕ) (v : LTJ.Vt Q) :
    ((R ^ m) v).1 = (Rx Q.chi)^[m] v.1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hR, ih, Function.iterate_succ_apply']

theorem order {Q : CoxFactor} {R : Equiv.Perm (LTJ.Vt Q)} (hR : ∀ v, (R v).1 = Rx Q.chi v.1) : orderOf R = Q.chi.order + 2 := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (F52.Shared.rx_dvd Q _ fun v hv => ?_)
  · ext v : 2
    exact (iter hR _ v).trans (RT.rx_period v.2)
  · have := iter hR (orderOf R) ⟨v, hv⟩
    rw [pow_orderOf_eq_one] at this
    exact this.symm

/-- an integral power is a natural power, with the same greatest common divisor -/
theorem reduce {Q : CoxFactor} {R : Equiv.Perm (LTJ.Vt Q)} (hR : ∀ v, (R v).1 = Rx Q.chi v.1) (k : ℤ) :
    ∃ m : ℕ, R ^ k = R ^ m ∧ Int.gcd (Q.chi.order + 2) k = Nat.gcd (Q.chi.order + 2) m := by
  have h0 : (0 : ℤ) < (Q.chi.order : ℤ) + 2 := by positivity
  refine ⟨(k % ((Q.chi.order : ℤ) + 2)).toNat, ?_, ?_⟩
  · have h1 := Int.emod_nonneg k h0.ne'
    rw [← zpow_natCast, Int.toNat_of_nonneg h1]
    have h2 := zpow_mod_orderOf R k
    rw [order hR] at h2
    push_cast at h2
    exact h2.symm
  · have h1 := Int.emod_nonneg k h0.ne'
    have h2 : (Nat.gcd (Q.chi.order + 2) (k % ((Q.chi.order : ℤ) + 2)).toNat) = Int.gcd ((Q.chi.order : ℤ) + 2) (k % ((Q.chi.order : ℤ) + 2)) := by
      rw [Int.gcd_def]
      congr 1
      omega
    rw [h2, Int.gcd_comm _ (k % _), Int.gcd_emod, Int.gcd_comm]

theorem eigen (Q : CoxFactor) (w : Q.G) (μ : ℂ) : Module.finrank ℂ
    (LinearMap.ker ((F16.CoxeterSystem.geometricRepresentation Q.cs w).baseChange ℂ - μ • (LinearMap.id : TensorProduct ℝ ℂ (Q.B →₀ ℝ) →ₗ[ℂ] TensorProduct ℝ ℂ (Q.B →₀ ℝ)))) = RT.eigD Q.cs w μ := by
  unfold RT.eigD
  rw [Module.End.eigenspace_def]
  rfl

theorem rotations : ROTATIONS := by
  intro Q
  refine ⟨?_, fun w => ?_, fun R hR k => ?_⟩
  · obtain ⟨g, hg⟩ := (C86.conj86_full Q 1 1 (Complex.exp (2 * Real.pi * Complex.I / ((Q.chi.order + 2 : ℕ) : ℂ)))
      (by rw [Nat.gcd_one_right, Nat.div_one]; exact (Complex.isPrimitiveRoot_exp _ (by omega)).eq_orderOf.symm)).1
    exact ⟨g, fun v => by rw [hg, F52.Shared.rx_iter_act Q 1 1 v.1 v.2]; simp [act]⟩
  · obtain ⟨g, hg⟩ := (C86.conj86_full Q 0 w 1 (by rw [Nat.gcd_zero_right, Nat.div_self (by omega), orderOf_one])).1
    exact ⟨g, hg⟩
  · obtain ⟨m, hm, hgcd⟩ := reduce hR k
    rw [hm, hgcd]
    refine ⟨?_, fun w a ha μ hμ => ?_⟩
    · rw [(isOfFinOrder_of_finite R).orderOf_pow, order hR]
    · rw [eigen]
      have hg : ∀ v, ((a * R ^ m) v).1 = (Rx Q.chi)^[m] (act Q.cs w v.1) := fun v => by
        rw [Equiv.Perm.mul_apply, ha, iter hR, F52.Shared.rx_iter_act Q m w v.1 v.2]
      exact (C86.unit_CONJ86FULL Q m w μ hμ).2 _ hg

end VI1STEP.Rot

namespace VI1STEP.Rho
open MvPolynomial NCCount C86

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}

theorem actC_apply (u : W) (v : Fin n → ℂ) : actC u v = (cM W u).mulVec v := by
  unfold actC; rw [Matrix.toLin'_apply]; rfl

theorem park_eq {c : W} (hlen : refLen W c = n) (M : ℕ) : RPark W c M = Park W c M := by
  ext p
  unfold RPark Park
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hlen]
  constructor
  · rintro ⟨⟨u, h1⟩, h2, h3⟩; exact ⟨h2, h3, u, h1⟩
  · rintro ⟨h2, h3, u, h1⟩; exact ⟨⟨u, h1⟩, h2, h3⟩

theorem gen_eq (c : W) {m : ℕ} {p : Set W × (Fin (m + 2) → W)} (h : (List.ofFn p.2).prod = c) : Rgen W c p = parkGen c p := by
  have h1 : (List.ofFn (Fin.init p.2)).prod * p.2 (Fin.last (m + 1)) = c := by
    rw [← h, List.ofFn_succ' p.2, List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl
  have h2 : (List.ofFn (Fin.init p.2)).prod * c⁻¹ = (c * p.2 (Fin.last (m + 1)) * c⁻¹)⁻¹ := by
    rw [eq_mul_inv_of_mul_eq h1]; group
  unfold Rgen parkGen
  refine Prod.ext ?_ ?_
  · change {g | ∃ t ∈ p.1, g = t * ((List.ofFn (Fin.init p.2)).prod * c⁻¹)} = {g | ∃ t ∈ p.1, g = t * (c * p.2 (Fin.last (m + 1)) * c⁻¹)⁻¹}
    rw [h2]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · change p.2 i.succ.castSucc = if i.val + 1 + 1 = 0 then c * p.2 (Fin.last (m + 1)) * c⁻¹ * p.2 0 * (c * p.2 (Fin.last (m + 1)) * c⁻¹)⁻¹ else
          if i.val + 1 + 1 = 1 then c * p.2 (Fin.last (m + 1)) * c⁻¹ else p.2 ⟨i.val + 1 + 1 - 1, _⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1

/-- the linear map that sends the standard coordinate `k` to `θ_k` -/
noncomputable def lift (θ : Fin n → MvPolynomial (Fin n) ℂ) : Module.Dual ℂ (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun l := ∑ k, l (Pi.single k 1) • θ k
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [mul_smul, Finset.smul_sum]

theorem dual_apply (l : Module.Dual ℂ (Fin n → ℂ)) (v : Fin n → ℂ) : l v = ∑ k, l (Pi.single k 1) * v k := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (Pi.single k (v k) : Fin n → ℂ) = v k • Pi.single k 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

theorem eval_lift (θ : Fin n → MvPolynomial (Fin n) ℂ) (l : Module.Dual ℂ (Fin n → ℂ)) (v : Fin n → ℂ) :
    eval v (lift θ l) = l fun k => eval v (θ k) := by
  rw [dual_apply]
  change eval v (∑ k, l (Pi.single k 1) • θ k) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_eval]

theorem lift_proj (θ : Fin n → MvPolynomial (Fin n) ℂ) (k : Fin n) : lift θ (LinearMap.proj k) = θ k := by
  change ∑ j, (LinearMap.proj k : Module.Dual ℂ (Fin n → ℂ)) (Pi.single j 1) • θ j = _
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj.symm]
  · simp

/-- a vector is determined by its coordinates -/
theorem coord_ext (x : Module.Basis (Fin n) ℂ (Module.Dual ℂ (Fin n → ℂ))) {v w : Fin n → ℂ} (h : ∀ i, x i v = x i w) : v = w := by
  have h1 : (Module.Dual.eval ℂ (Fin n → ℂ) v) = Module.Dual.eval ℂ (Fin n → ℂ) w := x.ext h
  funext k
  exact LinearMap.congr_fun h1 (LinearMap.proj k)

theorem hasFDeriv (p : MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) :
    HasFDerivAt (fun y => eval y p) (∑ k, eval v (pderiv k p) • (ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ)) v := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    refine (hasFDerivAt_const (𝕜 := ℂ) a v).congr_fderiv ?_
    rw [eq_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    ext y
    simp [pderiv_C]
  | add p q hp hq =>
    simp only [map_add]
    refine (HasFDerivAt.fun_add hp hq).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (add_smul _ _ _).symm
  | mul_X p i hp =>
    have := hp.mul (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ) (x := v))
    simp only [map_mul, eval_X]
    refine this.congr_fderiv ?_
    ext y
    simp only [ContinuousLinearMap.proj_apply, add_apply, smul_apply, smul_eq_mul, Derivation.leibniz, map_add,
      map_mul, eval_X, sum_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; rw [pderiv_X_of_ne hk.symm]; simp
      · simp
    · exact Finset.sum_congr rfl fun k _ => by ring

theorem parking : PARKING := by
  intro n W c M hW hc hM x
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hlen : refLen W c = n := by
    have := (exists_points hW (cox_inv hc) m).1
    rwa [refLen_inv] at this
  obtain ⟨θ, h1, h2, h2', h3, h4, h5, Φ, h6, h7, h8⟩ := unit_RHOINT n W c m hW hc
  have hev : ∀ (l : Module.Dual ℂ (Fin n → ℂ)) (v : Fin n → ℂ), eval v (lift θ l) = l fun k => eval v (θ k) := eval_lift θ
  -- the solutions are the same
  have hS : {v | ∀ i, eval v (lift θ (x i)) = x i v} = VT θ := by
    ext v
    rw [Set.mem_ofPred_eq]
    unfold VT
    rw [Set.mem_ofPred_eq]
    constructor
    · intro h i
      have := coord_ext x (v := fun k => eval v (θ k)) (w := v) fun i => (hev _ _).symm.trans (h i)
      rw [map_sub, eval_X, sub_eq_zero]; exact congrFun this i
    · intro h i
      rw [hev]; congr 1; funext k
      have := h k; rwa [map_sub, eval_X, sub_eq_zero] at this
  have hω : (((m + 1 : ℕ) : ℂ) * orderOf c) = (((m + 1 : ℕ) : ℂ) * (orderOf c : ℂ)) := rfl
  refine ⟨fun i => lift θ (x i), fun i => ?_, ⟨fun v => ⟨fun h => h2 v fun i => ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, Φ, ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun k _ => (homogeneousSubmodule (Fin n) ℂ _).smul_mem _ (h1 k)
  · have := coord_ext x (v := fun k => eval v (θ k)) (w := 0) fun i => by rw [← hev, map_zero]; exact h i
    exact congrFun this i
  · rintro rfl i
    change eval 0 (lift θ (x i)) = 0
    rw [hev, show (fun k => eval 0 (θ k)) = 0 from funext fun k => ?_, map_zero]
    have := NCL.Dat.hom_eval (h1 k) (0 : ℂ) (0 : Fin n → ℂ)
    rwa [zero_smul, zero_pow (by omega), zero_mul] at this
  · have e : Ideal.span (Set.range fun i => lift θ (x i)) = Ideal.span (Set.range θ) := by
      refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩
        change ∑ k, x i (Pi.single k 1) • θ k ∈ Ideal.span (Set.range θ)
        exact Ideal.sum_mem _ fun k _ => by rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
      · rintro _ ⟨k, rfl⟩
        rw [← lift_proj θ k, ← x.sum_repr (LinearMap.proj k), map_sum]
        exact Ideal.sum_mem _ fun i _ => by rw [map_smul, MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [e]; exact h2'
  · intro T hT u l v
    have e : T = lift θ := x.ext hT
    rw [e, hev, hev, LinearMap.comp_apply]
    congr 1
    funext i
    rw [actC_apply, actC_apply, h3]; rfl
  · rw [hS, h4]
  · intro e he v hv
    have hv' : v ∈ VT θ := hS ▸ hv
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k => x i (Pi.single k 1)
    let E : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => e j k
    have hPE : P * E = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, ← he i j, dual_apply]; rfl
    have hJ : (Matrix.of fun i j => fderiv ℂ (fun y => eval y (lift θ (x i)) - x i y) v (e j)) =
        P * (Matrix.of fun i j => eval v (pderiv j (θ i - X i))) * E := by
      ext i j
      have hd : HasFDerivAt (fun y => eval y (lift θ (x i)) - x i y) ((∑ k, eval v (pderiv k (lift θ (x i))) • (ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ)) - LinearMap.toContinuousLinearMap (x i)) v :=
        (hasFDeriv _ v).sub (LinearMap.toContinuousLinearMap (x i)).hasFDerivAt
      rw [Matrix.of_apply, hd.fderiv, Matrix.mul_apply]
      have hk : ∀ k, (P * Matrix.of fun i j => eval v (pderiv j (θ i - X i))) i k = eval v (pderiv k (lift θ (x i))) - x i (Pi.single k 1) := fun k => by
        rw [Matrix.mul_apply]
        change ∑ t, x i (Pi.single t 1) * eval v (pderiv k (θ t - X t)) = eval v (pderiv k (∑ t, x i (Pi.single t 1) • θ t)) - _
        simp only [map_sub, mul_sub, Finset.sum_sub_distrib, map_sum, Derivation.map_smul, smul_eval]
        congr 1
        rw [Finset.sum_eq_single k]
        · simp
        · intro t _ ht; rw [pderiv_X_of_ne ht]; simp
        · simp
      simp only [hk]
      change (∑ k, eval v (pderiv k (lift θ (x i))) • (ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ)) (e j) - x i (e j) = _
      rw [dual_apply (x i) (e j), sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        change eval v _ * e j k - _ = _ * e j k
        ring
    rw [hJ, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul]
    have hdet : P.det * E.det = 1 := by rw [← Matrix.det_mul, hPE, Matrix.det_one]
    exact ((IsUnit.of_mul_eq_one _ hdet).mul (isUnit_iff_ne_zero.2 (h5 v hv'))).mul (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hdet))
  · rw [hS, ← park_eq hlen]; exact h6
  · rw [hS]
    intro v hv
    refine ⟨fun u => ?_, ?_, ?_⟩
    · rw [actC_apply]; exact h7 u v hv
    · exact (h8 v hv).1
    · rw [← gen_eq c (h6.1 hv).2.1]; exact (h8 v hv).2

end VI1STEP.Rho

theorem VI1STEP.unitProof_VI1STEP : VI1STEP.UNIT_VI1STEP :=
  ⟨Fold.folds, Deg.degrees, Rot.rotations, Rho.parking⟩
