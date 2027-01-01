/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sign1fan
public import Library.Steps.P6kconj
public import Library.Steps.Fansphere
public import Library.Tools005.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L90SPH

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `κ(w) = dim ker(w² - 1)`, in the reflection representation of the group. -/
noncomputable def kap (cs : CoxeterSystem M W) (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w ^ 2 - 1))

/-- `g` on a vertex of the doubled complex: `g` acts on the vertex of `CPF(W)` and keeps the copy. -/
noncomputable def xiAct (cs : CoxeterSystem M W) (g : W) (v : XiVtx B) : XiVtx B := ⟨v.half, act cs g v.vtx⟩

/-- `g` on an atom (a set of vertices): the image. -/
noncomputable def xiAtomAct (cs : CoxeterSystem M W) (g : W) (A : AtomOf (XiVtx B)) : AtomOf (XiVtx B) := ⟨A.val.image (xiAct cs g)⟩

/-- `g` on `V + iV`: `g` on the real and on the imaginary part. -/
noncomputable def cAct (cs : CoxeterSystem M W) (g : W) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs g) (F16.CoxeterSystem.geometricRepresentation cs g)

/-- The invariant positive definite form of `V + iV`: `(x + iy, x' + iy') = (x, x') + (y, y')`. -/
noncomputable def cForm (M : CoxeterMatrix B) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : ℝ :=
  CoxeterMatrix.geometricForm M z.1 z'.1 + CoxeterMatrix.geometricForm M z.2 z'.2

end Defs

/-- **The answer to the printed question.** For every finite irreducible `W`, every colouring and every `w` there are ONE finite simplicial complex `Δ` of
dimension `κ - 1`, `κ = dim ker(w² - 1)`, and a set `X` of its vertices such that:
the subcomplex induced on `X` is isomorphic to `K(F, w)` for this colouring, and the subcomplex induced on the complementary set of vertices is isomorphic to
`K(F, w)` for the exchanged colouring. The printed `F` of a colouring is the map `SR` of the library; the last clause says that `K(SR, w)` for the exchanged
colouring is `K(S, w)` for the given one. -/
def QUESTION : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (w : W),
      ∃ (V : Type) (_ : LinearOrder V) (Δ : Finset (Finset V)) (X : Finset V),
        IsComplex Δ ∧ dim Δ = (kap cs w : ℤ) - 1 ∧
        Nonempty (↥(P5C511S.Realization Δ) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (kap cs w))) 1)) ∧
        X ⊆ verts Δ ∧ SimpIso (induced Δ X) (Kfw cs χ Refl.SR w) ∧
        SimpIso (induced Δ (verts Δ \ X)) (Kfw cs (F62.swapChi χ) Refl.SR w) ∧
        SimpIso (Kfw cs (F62.swapChi χ) Refl.SR w) (Kfw cs χ Refl.S w)

/-- **One row, explicitly.** `Δ` is the orbit complex of the doubled cluster fan under `z ↦ w (conj z)` (a permutation `π` of the vertex type that is this map on the
faces). -/
def RowAt {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (Δ : Finset (Finset (AtomOf (XiVtx B)))) : Prop :=
  -- a complete simplicial fan in the fixed space, on the orbit sums of the rays, and a homology sphere with all links
  (IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) Δ ∧ IsHomologySphere Δ ((kap cs w : ℤ) - 1)) ∧
  -- the two colour classes: complementary, and induced copies of `K(S, w)` and `K(SR, w)` by the maps `atomEmb`, which respect the group
  (Disjoint (halfAtoms Δ false) (halfAtoms Δ true) ∧ halfAtoms Δ false ∪ halfAtoms Δ true = verts Δ ∧
    (∀ b : Bool, induced Δ (halfAtoms Δ b) = (Kfw cs χ (if b then Refl.SR else Refl.S) w).image (Finset.map (F74.RowIso.atomEmb b))) ∧
    ∀ (b : Bool) (g : W) (A : AtomOf (CPFVtx B)), F74.RowIso.atomEmb b (P6KCONJ.atomAct cs g A) = xiAtomAct cs g (F74.RowIso.atomEmb b A)) ∧
  -- the centraliser of `w` acts on `Δ`, keeps both classes, and moves the rays linearly
  ((∀ A, xiAtomAct cs 1 A = A) ∧ (∀ g g' A, xiAtomAct cs (g * g') A = xiAtomAct cs g (xiAtomAct cs g' A)) ∧
    (∀ g A, orbitSum (xiRay χ k) (xiAtomAct cs g A) = cAct cs g (orbitSum (xiRay χ k) A)) ∧
    ∀ g ∈ Subgroup.centralizer ({w} : Set W), Δ.image (Finset.image (xiAtomAct cs g)) = Δ ∧
      ∀ b, (halfAtoms Δ b).image (xiAtomAct cs g) = halfAtoms Δ b) ∧

  ∃ (L : fixSigma cs w ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (kap cs w)))
    (θ : Subgroup.centralizer ({w} : Set W) →* (EuclideanSpace ℝ (Fin (kap cs w)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (kap cs w))))
    (e : ↥(P5C511S.Realization Δ) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (kap cs w))) 1)),
    (∀ z z' : fixSigma cs w, inner ℝ (L z) (L z') = cForm M z z') ∧
    FANSPHERE.IsRadial (orbitSum (xiRay χ k)) Δ L e ∧
    (∀ c ∈ Δ, ∀ t : ↥(P5C511S.Realization Δ), (∀ A ∉ c, t.1 A = 0) ↔
      ∃ z : fixSigma cs w, (z : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (orbitSum (xiRay χ k)) c ∧ (e t : EuclideanSpace ℝ (Fin (kap cs w))) = L z) ∧
    (∀ (g : Subgroup.centralizer ({w} : Set W)) (z : fixSigma cs w), ∃ h : cAct cs g z ∈ fixSigma cs w, θ g (L z) = L ⟨cAct cs g z, h⟩) ∧
    ∀ (g : Subgroup.centralizer ({w} : Set W)) (t : ↥(P5C511S.Realization Δ)),
      ∃ h : (fun A => t.1 (xiAtomAct cs (g : W)⁻¹ A)) ∈ P5C511S.Realization Δ, (e ⟨_, h⟩ : EuclideanSpace ℝ (Fin (kap cs w))) = θ g (e t)

/-- **All rows.** For every finite irreducible `W`, every colouring, the fundamental weights, every decoration and every `w`. -/
def ROWS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ w : W,
      ∃ π : XiVtx B ≃ XiVtx B, (∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) ∧ RowAt cs χ k w (orbitC (Xi cs χ ω k) π)

/-- **The doubled complex itself** is a triangulation of the sphere of dimension `2n - 1`, `n` the number of nodes.

Source. The sentence "The complex of the fan triangulates `S^3`" of Example 13.2 of "Cluster parking functions and the doubled cluster fan", for every finite irreducible group.

Hand proof. The doubled cluster fan is a complete simplicial fan in `V + V`: its cones cover the space and meet in common faces. The dimension of `V + V` is `2n`. A point of the geometric realization is a convex combination of the vertices of
one face; send it to the same combination of the ray vectors, divided by its length. This map is continuous. It is one-to-one and onto the unit sphere, because each nonzero vector lies in the open cone of exactly one face, with unique
coefficients. The realization is compact, so the map is a homeomorphism.

Fidelity. More general than the example: every finite irreducible `W` of rank `n` and the sphere of dimension `2n-1`; the example is `n = 2`. The statement is on the topological space only: it does not say that the sphere is combinatorial. -/
def UPSTAIRS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      Nonempty (↥(P5C511S.Realization (Xi cs χ ω k)) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card B))) 1))

def UNIT_L90SPH : Prop := QUESTION ∧ ROWS ∧ UPSTAIRS

end L90SPH

set_option linter.unusedSectionVars false

namespace L90SPH

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- Euclidean coordinates for a symmetric form that is positive on a subspace of dimension `n`. -/
theorem exists_coord {U : Type} [AddCommGroup U] [Module ℝ U] (E : Submodule ℝ U) [FiniteDimensional ℝ E] (b : U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (hs : ∀ x y, b x y = b y x) (hp : ∀ x ∈ E, x ≠ 0 → 0 < b x x) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ∃ L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x y : E, inner ℝ (L x) (L y) = b x y := by
  subst hn
  let c : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => b x y
      conj_inner_symm := fun x y => by simpa using hs y x
      re_inner_nonneg := fun x => by
        by_cases hx : (x : U) = 0
        · simp [hx]
        · simpa using (hp x x.2 hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra hn
        exact (hp x x.2 fun h => hn (Subtype.ext h)).ne' hx }
  let : NormedAddCommGroup E := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  let o := stdOrthonormalBasis ℝ E
  exact ⟨o.repr.toLinearEquiv, fun x y => o.repr.inner_map_map x y⟩

section Row

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem rho_mul (cs : CoxeterSystem M W) (g g' : W) (v : B →₀ ℝ) : ρ cs (g * g') v = ρ cs g (ρ cs g' v) := by
  rw [map_mul]; rfl

theorem xiAct_one (cs : CoxeterSystem M W) (v : XiVtx B) : xiAct cs 1 v = v := by
  unfold xiAct; rw [F74.Def.act_one]

theorem xiAct_mul (cs : CoxeterSystem M W) (g g' : W) (v : XiVtx B) : xiAct cs (g * g') v = xiAct cs g (xiAct cs g' v) := by
  unfold xiAct; rw [HXP6KCONJAux.act_mul]

theorem xiAct_inv (cs : CoxeterSystem M W) (g : W) (v : XiVtx B) : xiAct cs g (xiAct cs g⁻¹ v) = v := by
  rw [← xiAct_mul, mul_inv_cancel, xiAct_one]

theorem xiAct_inv' (cs : CoxeterSystem M W) (g : W) (v : XiVtx B) : xiAct cs g⁻¹ (xiAct cs g v) = v := by
  rw [← xiAct_mul, inv_mul_cancel, xiAct_one]

theorem xiAct_inj (cs : CoxeterSystem M W) (g : W) : Function.Injective (xiAct (B := B) cs g) :=
  Function.LeftInverse.injective (xiAct_inv' cs g)

theorem atomAct_one (cs : CoxeterSystem M W) (A : AtomOf (XiVtx B)) : xiAtomAct cs 1 A = A := by
  have : xiAct (B := B) cs 1 = id := funext (xiAct_one cs)
  unfold xiAtomAct
  rw [this, Finset.image_id]

theorem atomAct_mul (cs : CoxeterSystem M W) (g g' : W) (A : AtomOf (XiVtx B)) :
    xiAtomAct cs (g * g') A = xiAtomAct cs g (xiAtomAct cs g' A) := by
  have : xiAct (B := B) cs (g * g') = xiAct cs g ∘ xiAct cs g' := funext (xiAct_mul cs g g')
  unfold xiAtomAct
  rw [this, ← Finset.image_image]

/-- The atom action as a permutation of the atom type. -/
noncomputable def atomPerm (cs : CoxeterSystem M W) (g : W) : AtomOf (XiVtx B) ≃ AtomOf (XiVtx B) where
  toFun := xiAtomAct cs g
  invFun := xiAtomAct cs g⁻¹
  left_inv A := by rw [← atomAct_mul, inv_mul_cancel, atomAct_one]
  right_inv A := by rw [← atomAct_mul, mul_inv_cancel, atomAct_one]

/-- `W` keeps the facets of the doubled complex, so the complex. -/
theorem Xi_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (g : W)
    {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : c.image (xiAct cs g) ∈ Xi cs χ ω k := by
  classical
  have hfac : ∀ p ∈ F1.facets (cpf cs χ), p.image (act cs g) ∈ F1.facets (cpf cs χ) := by
    intro p hp
    rw [F74.Act.mem_facets_cpf_iff] at hp ⊢
    obtain ⟨C, hC, u, rfl⟩ := hp
    refine ⟨C, hC, g * u, ?_⟩
    rw [Finset.image_image]
    refine Finset.image_congr fun a _ => ?_
    simp only [Function.comp, act, rho_mul]
  unfold Xi at hc ⊢
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  unfold xiFacets at hf
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp1
  refine Finset.mem_biUnion.2 ⟨(p.1.image (act cs g)).image (XiVtx.mk false) ∪ (p.2.image (act cs g)).image (XiVtx.mk true), ?_, ?_⟩
  · unfold xiFacets
    refine Finset.mem_image.2 ⟨(p.1.image (act cs g), p.2.image (act cs g)), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hfac _ h1, hfac _ h2⟩, ?_⟩, rfl⟩
    intro v hv v' hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv'
    exact (F74.Act.mixedAdj_act cs χ ω k g x y).2 (hp2 x hx y hy)
  · refine Finset.mem_powerset.2 ((Finset.image_subset_image (Finset.mem_powerset.1 hcf)).trans ?_)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy))

theorem image_inv (cs : CoxeterSystem M W) (g : W) (s : Finset (XiVtx B)) : (s.image (xiAct cs g)).image (xiAct cs g⁻¹) = s := by
  rw [Finset.image_image, show xiAct (B := B) cs g⁻¹ ∘ xiAct cs g = id from funext (xiAct_inv' cs g), Finset.image_id]

theorem Xi_act_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (g : W)
    (c : Finset (XiVtx B)) : c.image (xiAct cs g) ∈ Xi cs χ ω k ↔ c ∈ Xi cs χ ω k :=
  ⟨fun h => image_inv cs g c ▸ Xi_act cs χ ω k g⁻¹ h, Xi_act cs χ ω k g⟩

/-- The two maps commute on the vertices, for `g` in the centraliser. -/
theorem xiT_act (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {w g : W} (hg : g * w = w * g) {v : XiVtx B}
    (hv : v.vtx ∈ verts (cpf cs χ)) : xiT χ w (xiAct cs g v) = xiAct cs g (xiT χ w v) := by
  have h := HXP6KCONJAux.Fx_act cs hM χ (if v.half then Refl.SR else Refl.S) g (HXP6KCONJAux.act_verts cs χ w hv)
  have e : act cs w (act cs g v.vtx) = act cs g (act cs w v.vtx) := by
    rw [HXP6KCONJAux.act_mul, HXP6KCONJAux.act_mul, hg]
  change (⟨v.half, Fx χ (if v.half then Refl.SR else Refl.S) (act cs w (act cs g v.vtx))⟩ : XiVtx B) =
    ⟨v.half, act cs g (Fx χ (if v.half then Refl.SR else Refl.S) (act cs w v.vtx))⟩
  rw [e, h]

theorem xiRay_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (g : W) (v : XiVtx B) :
    xiRay χ k (xiAct cs g v) = cAct cs g (xiRay χ k v) := by
  have ha : xiAngle χ k (xiAct cs g v) = xiAngle χ k v := rfl
  unfold xiRay cAct
  rw [ha, LinearMap.prodMap_apply, map_smul, map_smul]
  rfl

theorem orbitSum_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (g : W) (A : AtomOf (XiVtx B)) :
    orbitSum (xiRay χ k) (xiAtomAct cs g A) = cAct cs g (orbitSum (xiRay χ k) A) := by
  unfold orbitSum xiAtomAct
  rw [map_sum, Finset.sum_image fun a _ b _ h => xiAct_inj cs g h]
  exact Finset.sum_congr rfl fun v _ => xiRay_act cs χ k g v

theorem mem_verts_iff {V : Type} [LinearOrder V] (X : Finset (Finset V)) (v : V) : v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, h, Finset.mem_singleton_self v⟩, h⟩⟩

theorem half_act (cs : CoxeterSystem M W) {Δ : Finset (Finset (AtomOf (XiVtx B)))} (g : W) (hΔ : ∀ s ∈ Δ, s.image (xiAtomAct cs g) ∈ Δ) (b : Bool)
    {A : AtomOf (XiVtx B)} (hA : A ∈ halfAtoms Δ b) : xiAtomAct cs g A ∈ halfAtoms Δ b := by
  unfold halfAtoms at hA ⊢
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
  refine Finset.mem_filter.2 ⟨?_, ?_⟩
  · rw [mem_verts_iff] at h1 ⊢
    simpa only [Finset.image_singleton] using hΔ _ h1
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (show v ∈ A.val.image (xiAct cs g) from hv)
    exact h2 u hu

/-- `dim ker(w² - 1) = dim ker(w - 1) + dim ker(w + 1)`. -/
theorem kap_eq (cs : CoxeterSystem M W) (w : W) : kap cs w = F71.eDim cs w := by
  have hker : LinearMap.ker (ρ cs w ^ 2 - 1) = LinearMap.ker (ρ cs w - 1) ⊔ LinearMap.ker (ρ cs w + 1) := by
    apply le_antisymm
    · intro v hv
      have h2 : ρ cs w (ρ cs w v) = v := by
        have := LinearMap.mem_ker.1 hv
        rw [LinearMap.sub_apply, pow_two, Module.End.mul_apply, Module.End.one_apply] at this
        exact sub_eq_zero.1 this
      refine Submodule.mem_sup.2 ⟨(2⁻¹ : ℝ) • (v + ρ cs w v), ?_, (2⁻¹ : ℝ) • (v - ρ cs w v), ?_, ?_⟩
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_smul, map_add, h2, add_comm, sub_self]
      · rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, map_smul, map_sub, h2, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
      · module
    · refine sup_le (fun v hv => ?_) fun v hv => ?_
      · have h1 : ρ cs w v = v := sub_eq_zero.1 (by simpa using hv)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, pow_two, Module.End.mul_apply, Module.End.one_apply, h1, h1, sub_self]
      · have h1 : ρ cs w v = -v := eq_neg_of_add_eq_zero_left (by simpa using hv)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, pow_two, Module.End.mul_apply, Module.End.one_apply, h1, map_neg, h1, neg_neg, sub_self]
  have hinf : LinearMap.ker (ρ cs w - 1) ⊓ LinearMap.ker (ρ cs w + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
    have h1' : ρ cs w v = v := sub_eq_zero.1 (by simpa using h1)
    have h2' : ρ cs w v = -v := eq_neg_of_add_eq_zero_left (by simpa using h2)
    exact (Submodule.mem_bot ℝ).2 (self_eq_neg.1 (h1'.symm.trans h2'))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (ρ cs w - 1)) (LinearMap.ker (ρ cs w + 1))
  rw [hinf, finrank_bot, add_zero, ← hker] at h
  exact h

theorem cAct_mem (cs : CoxeterSystem M W) {w g : W} (hg : g * w = w * g) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : z ∈ fixSigma cs w) :
    cAct cs g z ∈ fixSigma cs w := by
  have hc : ∀ v, ρ cs w (ρ cs g v) = ρ cs g (ρ cs w v) := fun v => by rw [← rho_mul, ← rho_mul, hg]
  rw [F74.Def.fixSigma_eq_prod, Submodule.mem_prod] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  have h1' : ρ cs w z.1 = z.1 := sub_eq_zero.1 (by simpa using h1)
  have h2' : ρ cs w z.2 = -z.2 := eq_neg_of_add_eq_zero_left (by simpa using h2)
  constructor
  · change ρ cs g z.1 ∈ _
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hc, h1', sub_self]
  · change ρ cs g z.2 ∈ _
    rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, hc, h2', map_neg, neg_add_cancel]

theorem cAct_mul (cs : CoxeterSystem M W) (g g' : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : cAct cs (g * g') z = cAct cs g (cAct cs g' z) := by
  unfold cAct
  simp only [LinearMap.prodMap_apply, rho_mul]

theorem cAct_one (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : cAct cs 1 z = z := by
  unfold cAct
  simp only [LinearMap.prodMap_apply, map_one, Module.End.one_apply, Prod.mk.eta]

theorem mem_cent {w g : W} (hg : g ∈ Subgroup.centralizer ({w} : Set W)) : g * w = w * g :=
  (Subgroup.mem_centralizer_iff.1 hg w rfl).symm

/-- `cForm` as a bilinear map. -/
theorem exists_bilin (M : CoxeterMatrix B) : ∃ b : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z z', b z z' = cForm M z z' :=
  ⟨LinearMap.mk₂ ℝ (cForm M)
    (fun x y z => by simp only [cForm, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun r x y => by simp only [cForm, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y z => by simp only [cForm, Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun r x y => by simp only [cForm, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring), fun _ _ => rfl⟩

theorem cForm_act (cs : CoxeterSystem M W) (g : W) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : cForm M (cAct cs g z) (cAct cs g z') = cForm M z z' := by
  change CoxeterMatrix.geometricForm M (ρ cs g z.1) (ρ cs g z'.1) + CoxeterMatrix.geometricForm M (ρ cs g z.2) (ρ cs g z'.2) = _
  rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation]
  rfl

theorem cForm_pos (cs : CoxeterSystem M W) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : z ≠ 0) : 0 < cForm M z z := by
  have h0 : ∀ v : B →₀ ℝ, 0 ≤ CoxeterMatrix.geometricForm M v v := fun v => by
    by_cases hv : v = 0
    · rw [hv, map_zero]
    · exact (F16.Glue.geometricForm_pos cs v hv).le
  unfold cForm
  by_cases h1 : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun h => hz (Prod.ext h1 h)
    exact add_pos_of_nonneg_of_pos (h0 _) (F16.Glue.geometricForm_pos cs _ h2)
  · exact add_pos_of_pos_of_nonneg (F16.Glue.geometricForm_pos cs _ h1) (h0 _)

/-- The centraliser as orthogonal maps, in coordinates that carry `cForm` to the inner product. -/
theorem exists_theta (cs : CoxeterSystem M W) (w : W) {n : ℕ} (L : fixSigma cs w ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ z z' : fixSigma cs w, inner ℝ (L z) (L z') = cForm M z z') :
    ∃ θ : Subgroup.centralizer ({w} : Set W) →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ (g : Subgroup.centralizer ({w} : Set W)) (z : fixSigma cs w), θ g (L z) = L ⟨cAct cs g z, cAct_mem cs (mem_cent g.2) z.2⟩ := by
  let ψ : Subgroup.centralizer ({w} : Set W) → (fixSigma cs w →ₗ[ℝ] fixSigma cs w) := fun g =>
    (cAct cs (g : W)).restrict fun z hz => cAct_mem cs (mem_cent g.2) hz
  have hψ : ∀ g g' z, ψ (g * g') z = ψ g (ψ g' z) := fun g g' z => Subtype.ext (cAct_mul cs g g' z)
  have hψ1 : ∀ z, ψ 1 z = z := fun z => Subtype.ext (cAct_one cs z)
  let E (g : Subgroup.centralizer ({w} : Set W)) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofLinearMap (L.toLinearMap ∘ₗ ψ g ∘ₗ L.symm.toLinearMap) (L.toLinearMap ∘ₗ ψ g⁻¹ ∘ₗ L.symm.toLinearMap)
      (LinearMap.ext fun x => by simp [← hψ, hψ1]) (LinearMap.ext fun x => by simp [← hψ, hψ1])
  have hE : ∀ g x, E g x = L (ψ g (L.symm x)) := fun _ _ => rfl
  let I (g : Subgroup.centralizer ({w} : Set W)) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ⟨E g, fun x => by
      have h2 : ‖E g x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hE, hL]
        have := hL (L.symm x) (L.symm x)
        rw [L.apply_symm_apply] at this
        rw [this]
        exact cForm_act cs g _ _
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2⟩
  have hI : ∀ g x, I g x = L (ψ g (L.symm x)) := fun _ _ => rfl
  refine ⟨MonoidHom.mk' I fun g g' => ?_, fun g z => ?_⟩
  · refine LinearIsometryEquiv.ext fun x => ?_
    change I (g * g') x = I g (I g' x)
    rw [hI, hI, hI, L.symm_apply_apply, hψ]
  · change I g (L z) = _
    rw [hI, L.symm_apply_apply]
    rfl

theorem atomEmb_act (cs : CoxeterSystem M W) (b : Bool) (g : W) (A : AtomOf (CPFVtx B)) :
    F74.RowIso.atomEmb b (P6KCONJ.atomAct cs g A) = xiAtomAct cs g (F74.RowIso.atomEmb b A) := by
  classical
  change (⟨(A.val.image (act cs g)).image (XiVtx.mk b)⟩ : AtomOf (XiVtx B)) = ⟨(A.val.image (XiVtx.mk b)).image (xiAct cs g)⟩
  rw [Finset.image_image, Finset.image_image]
  rfl

end Row

theorem u1e : U1E := by
  obtain ⟨h91, h92, h93, h94, -, -, -⟩ := F80.Opt9x.hx9x
  exact F78.u1e_glue h91 h92 h93 h94 SIGFAN.middle

theorem rows : ROWS := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk w
  have hXI : XIAt cs χ ω k := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hS := F78.xiSym_glue B W M cs hM χ ω hω k hk w
  obtain ⟨π, hπ⟩ := F74.exists_perm_xiT cs χ ω k w hS
  have hU := u1e B W M cs hM χ ω hω k hk
  have hFan : IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) := F74.xi_trace_fan F74.traceFan cs χ ω k hk hXI w hS π hπ
  refine ⟨π, hπ, ?_⟩
  -- the centraliser keeps the orbit complex
  have hAct : ∀ g : W, g * w = w * g → (orbitC (Xi cs χ ω k) π).image (Finset.image (xiAtomAct cs g)) = orbitC (Xi cs χ ω k) π := fun g hg =>
    (HXP6KCONJAux.orbitC_conj (Xi cs χ ω k) π π (xiAct cs g) (xiAct cs g⁻¹) (xiAct_inv cs g) (xiAct_inv' cs g) (Xi_act_iff cs χ ω k g)
      fun s hs v hv => by
        rw [hπ s hs v hv, hπ _ (Xi_act cs χ ω k g hs) _ (Finset.mem_image_of_mem _ hv)]
        exact xiT_act cs hM χ hg (F74.Def.mem_verts_of_mem_Xi cs χ ω k hs hv)).symm
  have hAct' : ∀ g : W, g * w = w * g → ∀ s ∈ orbitC (Xi cs χ ω k) π, s.image (xiAtomAct cs g) ∈ orbitC (Xi cs χ ω k) π := fun g hg s hs => by
    have := Finset.mem_image_of_mem (Finset.image (xiAtomAct cs g)) hs
    rwa [hAct g hg] at this
  have hinv : ∀ g : W, g * w = w * g → g⁻¹ * w = w * g⁻¹ := fun g hg => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_inv_cancel_right]
  have hdim : Module.finrank ℝ (fixSigma cs w) = kap cs w := (F74.finrank_fixSigma cs w).trans (kap_eq cs w).symm
  have hH := F74.fanSphere _ _ (fixSigma cs w) _ _ hFan
  rw [hdim] at hH
  refine ⟨⟨hFan, hH⟩, ⟨F74.Sph.disjoint_halfAtoms _ _, ?_, F74.RowIso.induced_half_eq cs χ ω k hU w π hπ, atomEmb_act cs⟩,
    ⟨atomAct_one cs, atomAct_mul cs, orbitSum_act cs χ k, fun g hg => ⟨hAct g (mem_cent hg), fun b => ?_⟩⟩, ?_⟩
  · refine Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (F74.Sph.verts_trace_subset cs χ ω k w π hπ)
  · have hg' := mem_cent hg
    refine Finset.Subset.antisymm (fun A hA => ?_) fun A hA => ?_
    · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
      exact half_act cs g (hAct' g hg') b hA'
    · refine Finset.mem_image.2 ⟨xiAtomAct cs g⁻¹ A, half_act cs g⁻¹ (hAct' _ (hinv g hg')) b hA, ?_⟩
      rw [← atomAct_mul, mul_inv_cancel, atomAct_one]
  · obtain ⟨b, hb⟩ := exists_bilin M
    have := FANSPHERE.finite_of_fan hFan
    obtain ⟨L, hL⟩ := exists_coord (fixSigma cs w) b
      (fun x y => by rw [hb, hb]; unfold cForm; rw [F16.Glue.geometricForm_comm x.1, F16.Glue.geometricForm_comm x.2])
      (fun x _ hx => by rw [hb]; exact cForm_pos cs hx) hdim
    have hL' : ∀ z z' : fixSigma cs w, inner ℝ (L z) (L z') = cForm M z z' := fun z z' => (hL z z').trans (hb _ _)
    obtain ⟨θ, hθ⟩ := exists_theta cs w L hL'
    obtain ⟨e, he, hc⟩ := FANSPHERE.radial hFan L
    refine ⟨L, θ, e, hL', he, hc, fun g z => ⟨_, hθ g z⟩, fun g t => ?_⟩
    exact FANSPHERE.equivariant L e he (cAct cs g) (fun z hz => cAct_mem cs (mem_cent g.2) hz) (atomPerm cs g) (θ g).toLinearIsometry
      (hAct' g (mem_cent g.2)) (fun _ _ A _ => orbitSum_act cs χ k g A) (hθ g) t

theorem question : QUESTION := by
  intro B W _ _ M _ _ cs hM χ w
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  obtain ⟨π, -, ⟨hF, hH⟩, ⟨hd, hu, hi, -⟩, -, L, θ, e, -⟩ := rows B W M cs hM χ ω hω k hk w
  have hiso : ∀ b : Bool, SimpIso (induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) b)) (Kfw cs χ (if b then Refl.SR else Refl.S) w) := by
    intro b
    rw [hi b]
    exact Glue.simpIso_symm _ _ ((Glue.simpIso_iff_F11 _ _).2
      (F11.Iso.simpIso_image (F74.RowIso.atomEmb b) (Kfw cs χ (if b then Refl.SR else Refl.S) w) (Kfw_isComplex cs χ (if b then Refl.SR else Refl.S) w)))
  have hswap : SimpIso (Kfw cs (F62.swapChi χ) Refl.SR w) (Kfw cs χ Refl.S w) := by
    have h := HXT5.swap_simpIso cs hM (F62.swapChi χ) w
    rwa [F62.Shared.swapChi_swapChi] at h
  refine ⟨AtomOf (XiVtx B), inferInstance, orbitC (Xi cs χ ω k) π, halfAtoms (orbitC (Xi cs χ ω k) π) true, hF.1,
    F7.Sph.dim_of_sphere _ _ hH, ⟨e⟩, Finset.filter_subset _ _, hiso true, ?_, hswap⟩
  have : verts (orbitC (Xi cs χ ω k) π) \ halfAtoms (orbitC (Xi cs χ ω k) π) true = halfAtoms (orbitC (Xi cs χ ω k) π) false := by
    rw [← hu, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
  rw [this]
  exact Glue.simpIso_trans _ _ _ (hiso false) (Glue.simpIso_symm _ _ hswap)

theorem upstairs : UPSTAIRS := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have h := (FANSPHERE.unitProof_FANSPHERE.2.1 _ _ _ _ _ (SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk)).2
  have hd : Module.finrank ℝ (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) = 2 * Fintype.card B := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_finsupp_self, two_mul]
  rwa [hd] at h

theorem unitProof_L90SPH : UNIT_L90SPH := ⟨question, rows, upstairs⟩

end L90SPH
