/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sympoly
public import Library.Steps.Fantight
public import Library.Steps.Fanrad

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SYMPOLYEQ

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY SYMPOLY

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

/-- The space `V ⊕ iV`: pairs of a real and an imaginary part. -/
abbrev VC (B : Type) : Type := (B →₀ ℝ) × (B →₀ ℝ)

/-- `P` is a convex polytope: the convex hull of a finite set. -/
def IsPolytope {X : Type} [AddCommGroup X] [Module ℝ X] (P : Set X) : Prop := ∃ s : Finset X, P = convexHull ℝ (s : Set X)

/-- `0` is an interior point of the convex set `P`: each vector has a positive multiple in `P`. (In a space of finite dimension this is the topological interior.) -/
def ZeroInside {X : Type} [AddCommGroup X] [Module ℝ X] (P : Set X) : Prop := ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ ε • x ∈ P

/-- The fan of the faces of `P`, `0` inside `P`: the set of the cones over the proper faces of `P`. -/
def faceFan {X : Type} [AddCommGroup X] [Module ℝ X] (P : Set X) : Set (Set X) := {K | ∃ G, IsProperFace P G ∧ K = coneOver 0 G}

/-- The normal fan of a set `P` of linear functions (a polytope in the dual space): the set of the normal cones of the points `p` of `P`; the normal cone of `p` is
the set of the vectors `z` at which `p` has the largest value of all elements of `P`. (The normal cone of a face is the normal cone of each of its inner points.) -/
def normalFan {X : Type} [AddCommGroup X] [Module ℝ X] (P : Set (X →ₗ[ℝ] ℝ)) : Set (Set X) := {K | ∃ p ∈ P, K = {z | ∀ q ∈ P, q z ≤ p z}}

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

noncomputable def zetaE {cs : CoxeterSystem M W} (χ : Bicolouring cs) : VC B ≃ₗ[ℝ] VC B where
  toFun := zmul χ
  map_add' z z' := by rw [← zpw_one, zpw_lin]
  map_smul' r z := by rw [RingHom.id_apply, ← zpw_one, zpw_smul]
  invFun := zpw χ (-1)
  left_inv z := by rw [← zpw_one, ← zpw_add]; norm_num [zpw_zero]
  right_inv z := by rw [← zpw_one, ← zpw_add]; norm_num [zpw_zero]

noncomputable def conjE (B : Type) : VC B ≃ₗ[ℝ] VC B where
  toFun := conj
  map_add' z z' := by ext <;> simp [conj, add_comm]
  map_smul' r z := by ext <;> simp [conj]
  invFun := conj
  left_inv z := by simp [conj]
  right_inv z := by simp [conj]

/-- The group `⟨ζ, c⟩`, `c` the complex conjugation. -/
noncomputable def groupZC {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Subgroup (VC B ≃ₗ[ℝ] VC B) := Subgroup.closure {zetaE χ, conjE B}

/-- The group `⟨ζ², c⟩`. -/
noncomputable def groupZZC {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Subgroup (VC B ≃ₗ[ℝ] VC B) := Subgroup.closure {zetaE χ ^ 2, conjE B}

/-- The group `⟨ζ⟩`. -/
noncomputable def groupZ {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Subgroup (VC B ≃ₗ[ℝ] VC B) := Subgroup.closure {zetaE χ}

/-- The action of the element `g = (w, γ)` of `W × Γ` on `V ⊕ iV`: `z ↦ w (γ z)`. -/
noncomputable def actG (cs : CoxeterSystem M W) {Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)} (g : W × Γ) (z : VC B) : VC B :=
  wmul cs g.1 ((g.2 : VC B ≃ₗ[ℝ] VC B) z)

/-- The doubled cluster complex `D(W)` is the boundary complex of a convex polytope `P` of dimension `2n` in a real space `X` of dimension `2n`, by an isomorphism `φ`,
and the group `W × Γ` acts on `X` by affine symmetries of `P` (affine bijections of `X` that map `P` onto `P`) that move the vertices `φ v` of `P` as the group moves
the vertices of `D(W)`. -/
def HasSymPolytope (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : FiniteDimensional ℝ X) (φ : XiVtx B → X) (P : Set X) (T : W × Γ →* (X ≃ᵃ[ℝ] X)),
    Module.finrank ℝ X = 2 * Fintype.card B ∧ IsBoundaryIso (Xi cs χ ω k) φ P ∧
      ∀ g : W × Γ, T g '' P = P ∧ ActsAs cs χ ω k φ (actG cs g) (T g)

/-- The doubled cluster fan is the fan of the faces of a convex polytope with `0` in its interior. -/
def HasFaceFan (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∃ P : Set (VC B), IsPolytope P ∧ ZeroInside P ∧ faceFan P = cones cs χ ω k

/-- There is a strictly convex function that is linear on each cone of the doubled cluster fan. -/
def HasStrictlyConvex (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∃ f : VC B → ℝ, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f

/-- The doubled cluster fan is the normal fan of a convex polytope (in the dual space). -/
def HasNormalFan (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∃ P : Set (VC B →ₗ[ℝ] ℝ), IsPolytope P ∧ normalFan P = cones cs χ ω k

end Defs

/-- For every finite irreducible `W` of rank `n` and each two-colouring these are equivalent:
(i) the doubled cluster complex is the boundary complex of a convex polytope of dimension `2n` on which `W × ⟨ζ², c⟩` acts by affine symmetries through the
isomorphism; (ii) the same with `W × ⟨ζ, c⟩`; (iii) the doubled cluster fan is the fan of the faces of a convex polytope with `0` in its interior; (iv) there is a strictly
convex function that is linear on each cone of the fan; (v) the fan is the normal fan of a convex polytope. -/
def UNIT_SYMPOLYEQ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      List.TFAE [HasSymPolytope cs χ ω k (groupZZC χ), HasSymPolytope cs χ ω k (groupZC χ), HasFaceFan cs χ ω k, HasStrictlyConvex cs χ ω k, HasNormalFan cs χ ω k]

/-- Let `S` be a complete simplicial fan in a real space `X` of dimension `2n` with the complex `D(W)`, `ψ v` any nonzero
vector on the ray of `S` for the vertex `v`. Let `A` be a homomorphism from `W × ⟨ζ², c⟩` to the linear maps of `X` such that `A g` maps the ray of `v` onto the ray of `g v`,
for each `g` and each vertex `v`. Then there is a linear isomorphism `Θ` from `V ⊕ iV` onto `X` that maps the ray of `v` in the doubled cluster fan onto the ray of `v` in `S` and
the cone of each face of `D(W)` onto its cone in `S`; and `A g Θ = Θ g` for each `g`. -/
def UNIT_SYMFANRAYS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X], Module.finrank ℝ X = 2 * Fintype.card B →
        ∀ (ψ : XiVtx B → X), IsCompleteFan (⊤ : Submodule ℝ X) ψ (Xi cs χ ω k) →
          ∀ A : W × groupZZC χ →* Module.End ℝ X,
            (∀ g v v', {v} ∈ Xi cs χ ω k → {v'} ∈ Xi cs χ ω k → xiRay χ k v' = actG cs g (xiRay χ k v) → ∃ t : ℝ, 0 < t ∧ A g (ψ v) = t • ψ v') →
              ∃ Θ : VC B ≃ₗ[ℝ] X,
                (∀ v, {v} ∈ Xi cs χ ω k → ∃ t : ℝ, 0 < t ∧ ψ v = t • Θ (xiRay χ k v)) ∧
                (∀ c ∈ Xi cs χ ω k, coneOf ψ c = Θ '' coneOf (xiRay χ k) c) ∧
                ∀ g z, A g (Θ z) = Θ (actG cs g z)

/-- Let the doubled cluster fan be the fan of the faces of a convex polytope, and let `i ↦ i*`, `ω_(i*) = -w₀ ω_i`, have at least
two orbits on the nodes: there are nodes `i ≠ j` with `j ≠ i*`, that is, `ω_j` is not in `-W ω_i`. Then there are a convex polytope `P` in `V ⊕ iV` and an isomorphism `φ` from `D(W)` onto
its boundary complex such that `W × ⟨ζ⟩` acts on `P` by the linear symmetries `z ↦ g z`, and no linear isomorphism of `V ⊕ iV` carries the ray of each vertex `v`
of the doubled cluster fan to the ray of `φ v`. -/
def UNIT_SYMTWIST : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      HasFaceFan cs χ ω k → (∃ i j : B, i ≠ j ∧ ∀ w : W, ω j ≠ -F16.CoxeterSystem.geometricRepresentation cs w (ω i)) →
        ∃ (P : Set (VC B)) (φ : XiVtx B → VC B), IsBoundaryIso (Xi cs χ ω k) φ P ∧
          (∀ g : W × groupZ χ, actG cs g '' P = P ∧ ActsAs cs χ ω k φ (actG cs g) (actG cs g)) ∧
          ¬ ∃ Θ : VC B ≃ₗ[ℝ] VC B, ∀ v, {v} ∈ Xi cs χ ω k → ∃ t : ℝ, 0 < t ∧ φ v = t • Θ (xiRay χ k v)

/-- If the rank of `W` is at least 3 and `W` has more than 10 reflections, then the doubled cluster complex is not the boundary
complex of a convex polytope of dimension `2n` on which `W × ⟨ζ², c⟩` acts by affine symmetries through the isomorphism. -/
def UNIT_NOSYMPOLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    3 ≤ Fintype.card B → 10 < Nat.card {t : W // cs.IsReflection t} →
      ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ¬ HasSymPolytope cs χ ω k (groupZZC χ)

end SYMPOLYEQ

/-! ## Part A. General lemmas: a criterion for the boundary complex, small moves of the vertices, change of the vectors on the rays -/
namespace SYMPOLYEQ

open F1 F74 SYMPOLY

section Crit
variable {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type} [LinearOrder ι]

/-- the points `φ v` span the space positively; each face `c` of `Φ` has a linear function that is `≤ 1` on all `φ v`, with equality exactly on `c`; and each set of vertices on
which such a function is `1` is a face -/
structure Crit (Φ : Finset (Finset ι)) (φ : ι → E) : Prop where
  cx : IsComplex Φ
  nz : ∃ x : E, x ≠ 0
  cov : ∀ x : E, x ∈ coneOf φ (F16.verts Φ)
  face : ∀ c ∈ Φ, ∃ l : E →ₗ[ℝ] ℝ, (∀ v ∈ F16.verts Φ, l (φ v) ≤ 1) ∧ ∀ v ∈ F16.verts Φ, (l (φ v) = 1 ↔ v ∈ c)
  conv : ∀ c ⊆ F16.verts Φ, ∀ l : E →ₗ[ℝ] ℝ, (∀ v ∈ F16.verts Φ, l (φ v) ≤ 1) → (∀ v ∈ c, l (φ v) = 1) → c ∈ Φ

variable {Φ : Finset (Finset ι)} {φ : ι → E}

theorem cone_le {V : Finset ι} {l : E →ₗ[ℝ] ℝ} (h : ∀ v ∈ V, l (φ v) ≤ 0) {x : E} (hx : x ∈ coneOf φ V) : l x ≤ 0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [map_sum]
  exact Finset.sum_nonpos fun v hv => by rw [map_smul]; exact mul_nonpos_of_nonneg_of_nonpos (ha v hv) (h v hv)

theorem fun_zero {V : Finset ι} (cov : ∀ x : E, x ∈ coneOf φ V) {l : E →ₗ[ℝ] ℝ} (h : ∀ v ∈ V, l (φ v) ≤ 0) : l = 0 := by
  refine LinearMap.ext fun x => le_antisymm (cone_le h (cov x)) ?_
  have := cone_le h (cov (-x))
  rw [map_neg] at this
  show 0 ≤ l x
  linarith

theorem pos_of_lt {V : Finset ι} (cov : ∀ x : E, x ∈ coneOf φ V) {l : E →ₗ[ℝ] ℝ} {a : ℝ} (h : ∀ v ∈ V, l (φ v) ≤ a) (hlt : ∃ v ∈ V, l (φ v) < a) : 0 < a := by
  by_contra hn
  have h0 := fun_zero cov (l := l) fun v hv => (h v hv).trans (not_lt.1 hn)
  obtain ⟨v, hv, h1⟩ := hlt
  rw [h0] at h1
  exact hn h1

theorem hull_face {V c : Finset ι} (hcV : c ⊆ V) {l : E →ₗ[ℝ] ℝ} {a : ℝ} (hle : ∀ v ∈ V, l (φ v) ≤ a) (hc : ∀ v ∈ V, (l (φ v) = a ↔ v ∈ c)) :
    convexHull ℝ (φ '' (c : Set ι)) = {p | p ∈ convexHull ℝ (φ '' (V : Set ι)) ∧ l p = a} := by
  classical
  ext p
  constructor
  · intro hp
    exact ⟨convexHull_mono (Set.image_mono (Finset.coe_subset.2 hcV)) hp, hull_eq (fun v hv => (hc v (hcV hv)).2 hv) hp⟩
  · rintro ⟨hp, hpa⟩
    obtain ⟨w, hw0, hw1, rfl⟩ := mem_hull hp
    have hz := weight_zero hle hw0 hw1 hpa
    have hz' : ∀ v ∈ V, v ∉ c → w v = 0 := fun v hv hvc => hz v hv fun h => hvc ((hc v hv).1 h)
    have e1 : ∑ v ∈ V, w v • φ v = ∑ v ∈ c, w v • φ v := (Finset.sum_subset hcV fun v hv hvc => by rw [hz' v hv hvc, zero_smul]).symm
    have e2 : ∑ v ∈ c, w v = 1 := by rw [← hw1]; exact Finset.sum_subset hcV fun v hv hvc => hz' v hv hvc
    rw [e1]; exact hull_of (fun v hv => hw0 v (hcV hv)) e2

namespace Crit

theorem ne (h : Crit Φ φ) : (F16.verts Φ).Nonempty := by
  obtain ⟨x, hx⟩ := h.nz
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  obtain ⟨l, -, h1⟩ := h.cov x
  rw [h0, Finset.sum_empty] at h1
  exact hx h1

theorem zero_mem (h : Crit Φ φ) : (0 : E) ∈ convexHull ℝ (φ '' (F16.verts Φ : Set ι)) := by
  classical
  obtain ⟨v0, hv0⟩ := h.ne
  obtain ⟨a, ha, h1⟩ := h.cov (-φ v0)
  have hs : 0 < ∑ v ∈ F16.verts Φ, a v + 1 := by have := Finset.sum_nonneg ha; linarith
  have e1 : ∑ v ∈ F16.verts Φ, (a v + if v = v0 then 1 else 0) = ∑ v ∈ F16.verts Φ, a v + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (F16.verts Φ) v0 fun _ => (1 : ℝ), if_pos hv0]
  have e2 : ∑ v ∈ F16.verts Φ, (a v + if v = v0 then 1 else 0) • φ v = 0 := by
    simp only [add_smul]
    rw [Finset.sum_add_distrib, ← h1]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' (F16.verts Φ) v0 fun v => φ v, if_pos hv0, neg_add_cancel]
  have h2 := hull_of (φ := φ) (V := F16.verts Φ) (w := fun v => (∑ v ∈ F16.verts Φ, a v + 1)⁻¹ * (a v + if v = v0 then 1 else 0))
    (fun v hv => mul_nonneg (inv_nonneg.2 hs.le) (add_nonneg (ha v hv) (by split_ifs <;> norm_num))) (by rw [← Finset.mul_sum, e1, inv_mul_cancel₀ hs.ne'])
  have e3 : ∑ v ∈ F16.verts Φ, ((∑ v ∈ F16.verts Φ, a v + 1)⁻¹ * (a v + if v = v0 then 1 else 0)) • φ v = 0 := by
    simp only [mul_smul]
    rw [← Finset.smul_sum, e2, smul_zero]
  rwa [e3] at h2

theorem exists_lt (h : Crit Φ φ) {l : E →ₗ[ℝ] ℝ} : ∃ v ∈ F16.verts Φ, l (φ v) < 1 := by
  by_contra hn
  push Not at hn
  have h0 := fun_zero h.cov (l := -l) fun v hv => by have := hn v hv; rw [LinearMap.neg_apply]; linarith
  obtain ⟨v, hv⟩ := h.ne
  have h1 := hn v hv
  rw [neg_eq_zero.1 h0, LinearMap.zero_apply] at h1
  linarith

/-- **the criterion**: the convex hull of the points `φ v` is a polytope with the boundary complex `Φ` -/
theorem boundary (h : Crit Φ φ) : IsBoundaryIso Φ φ (convexHull ℝ (φ '' (F16.verts Φ : Set ι))) := by
  classical
  have hsub : ∀ c ∈ Φ, c ⊆ F16.verts Φ := fun c hc v hv => mem_vtx.2 (h.cx.2 _ hc _ (Finset.singleton_subset_iff.2 hv))
  have hmem : ∀ v ∈ F16.verts Φ, φ v ∈ convexHull ℝ (φ '' (F16.verts Φ : Set ι)) := fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have hinj : Set.InjOn φ (F16.verts Φ : Set ι) := fun v hv v' hv' e => by
    obtain ⟨l, -, h2⟩ := h.face _ (mem_vtx.1 hv)
    have h3 := (h2 v hv).2 (Finset.mem_singleton_self v)
    rw [e] at h3
    exact (Finset.mem_singleton.1 ((h2 v' hv').1 h3)).symm
  refine ⟨rfl, ?_, hinj, ?_, fun c hcV => ⟨fun hc => ?_, fun hG => ?_⟩⟩
  · -- the affine span
    refine eq_top_iff.2 fun x _ => ?_
    have z0 : (0 : E) ∈ affineSpan ℝ (convexHull ℝ (φ '' (F16.verts Φ : Set ι))) := subset_affineSpan ℝ _ h.zero_mem
    obtain ⟨a, -, hx⟩ := h.cov x
    have h1 : x ∈ (affineSpan ℝ (convexHull ℝ (φ '' (F16.verts Φ : Set ι)))).direction := by
      rw [hx]
      refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
      have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (hmem v hv)) z0
      rwa [vsub_eq_sub, sub_zero] at this
    have h2 := AffineSubspace.vadd_mem_of_mem_direction h1 z0
    rwa [vadd_eq_add, add_zero] at h2
  · -- the extreme points
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨l, h1, h2⟩ := h.face _ (mem_vtx.1 hv)
    have hf := hull_face (Finset.singleton_subset_iff.2 hv) h1 h2
    rw [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hf
    have hl : l (φ v) = 1 := (h2 v hv).2 (Finset.mem_singleton_self v)
    refine mem_extremePoints.2 ⟨hmem v hv, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, b, ha, hb, hab, e⟩ := hxy
    have lx := hull_le h1 hx
    have ly := hull_le h1 hy
    have e1 : a * l x + b * l y = 1 := by rw [← hl, ← e, map_add, map_smul, map_smul]; rfl
    have ex : l x = 1 := by nlinarith
    have ey : l y = 1 := by nlinarith
    have mx : x ∈ ({φ v} : Set E) := by rw [hf]; exact ⟨hx, ex⟩
    have my : y ∈ ({φ v} : Set E) := by rw [hf]; exact ⟨hy, ey⟩
    exact ⟨mx, my⟩
  · -- a face of the complex gives a proper face
    obtain ⟨l, h1, h2⟩ := h.face c hc
    refine ⟨fun e => ?_, l, 1, fun p hp => hull_le h1 hp, hull_face hcV h1 h2⟩
    obtain ⟨v, hv, h3⟩ := h.exists_lt (l := l)
    have h4 := hmem v hv
    rw [← e, hull_face hcV h1 h2] at h4
    exact h3.ne h4.2
  · -- a proper face is given by a face of the complex
    obtain ⟨hne, l, a, hle, hF⟩ := hG
    have hle' : ∀ v ∈ F16.verts Φ, l (φ v) ≤ a := fun v hv => hle _ (hmem v hv)
    have hca : ∀ v ∈ c, l (φ v) = a := fun v hv => by
      have : φ v ∈ convexHull ℝ (φ '' (c : Set ι)) := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
      rw [hF] at this; exact this.2
    have ha : 0 < a := by
      refine pos_of_lt h.cov hle' ?_
      by_contra hn
      push Not at hn
      refine hne (Set.Subset.antisymm (convexHull_mono (Set.image_mono (Finset.coe_subset.2 hcV))) fun p hp => ?_)
      rw [hF]
      exact ⟨hp, hull_eq (fun v hv => le_antisymm (hle' v hv) (hn v hv)) hp⟩
    refine h.conv c hcV (a⁻¹ • l) (fun v hv => ?_) fun v hv => ?_
    · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_le_iff₀ ha, mul_one]; exact hle' v hv
    · rw [LinearMap.smul_apply, smul_eq_mul, hca v hv, inv_mul_cancel₀ ha.ne']

/-- the cones over the faces of the polytope are the cones over the points of the faces of the complex -/
theorem faceFan_eq (h : Crit Φ φ) : faceFan (convexHull ℝ (φ '' (F16.verts Φ : Set ι))) = {K | ∃ c ∈ Φ, K = coneOf φ c} := by
  have hb := h.boundary
  have hsub : ∀ c ∈ Φ, c ⊆ F16.verts Φ := fun c hc v hv => mem_vtx.2 (h.cx.2 _ hc _ (Finset.singleton_subset_iff.2 hv))
  have e : ∀ c : Finset ι, coneOver 0 (convexHull ℝ (φ '' (c : Set ι))) = coneOf φ c := fun c => by
    rw [coneOver_hull]; simp only [sub_zero]
  ext K
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨c, hc, rfl⟩ := proper_face hb hG
    exact ⟨c, hc, e c⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, (hb.2.2.2.2 c (hsub c hc)).1 hc, (e c).symm⟩

theorem inside (h : Crit Φ φ) : ZeroInside (convexHull ℝ (φ '' (F16.verts Φ : Set ι))) := fun x => by
  obtain ⟨a, ha, hx⟩ := h.cov x
  have hs := Finset.sum_nonneg ha
  rcases hs.eq_or_lt with h0 | h0
  · refine ⟨1, one_pos, ?_⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonneg ha).1 h0.symm
    have : x = 0 := by rw [hx]; exact Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul]
    rw [this, smul_zero]; exact h.zero_mem
  · refine ⟨(∑ v ∈ F16.verts Φ, a v)⁻¹, inv_pos.2 h0, ?_⟩
    rw [hx, Finset.smul_sum]
    simp only [smul_smul]
    exact hull_of (fun v hv => mul_nonneg (inv_nonneg.2 h0.le) (ha v hv)) (by rw [← Finset.mul_sum, inv_mul_cancel₀ h0.ne'])

end Crit

/-- small numbers -/
theorem small_eps {κ : Type} (s : Finset κ) (p q : κ → ℝ) (hq : ∀ v ∈ s, 0 < q v) : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ s, ε * p v < q v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert a s _ ih =>
    obtain ⟨ε, h0, h1⟩ := ih fun v hv => hq v (Finset.mem_insert_of_mem hv)
    have hqa := hq a (Finset.mem_insert_self a s)
    have hp : 0 < |p a| + 1 := by positivity
    have hd : 0 < q a / (2 * (|p a| + 1)) := by positivity
    refine ⟨min ε (q a / (2 * (|p a| + 1))), lt_min h0 hd, fun v hv => ?_⟩
    have hm : 0 < min ε (q a / (2 * (|p a| + 1))) := lt_min h0 hd
    rcases Finset.mem_insert.1 hv with rfl | hv
    · have h2 : min ε (q v / (2 * (|p v| + 1))) * p v ≤ q v / (2 * (|p v| + 1)) * (|p v| + 1) :=
        calc _ ≤ min ε (q v / (2 * (|p v| + 1))) * (|p v| + 1) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hm.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
      have h3 : q v / (2 * (|p v| + 1)) * (|p v| + 1) = q v / 2 := by field_simp
      rw [h3] at h2; linarith
    · rcases le_or_gt (p v) 0 with hpv | hpv
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hm.le hpv) (hq v (Finset.mem_insert_of_mem hv))
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hpv.le) (h1 v hv)

/-- positive multiples of the vectors on the rays give the same cones -/
theorem cone_scale {ψ ψ' : ι → E} {s : ι → ℝ} {c : Finset ι} (hs : ∀ v ∈ c, 0 < s v) (h : ∀ v ∈ c, ψ' v = s v • ψ v) : coneOf ψ' c = coneOf ψ c := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun v => a v * s v, fun v hv => mul_nonneg (ha v hv) (hs v hv).le, Finset.sum_congr rfl fun v hv => by rw [h v hv, smul_smul]⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun v => a v * (s v)⁻¹, fun v hv => mul_nonneg (ha v hv) (inv_nonneg.2 (hs v hv).le), Finset.sum_congr rfl fun v hv => ?_⟩
    rw [h v hv, smul_smul, mul_assoc, inv_mul_cancel₀ (hs v hv).ne', mul_one]

/-- positive multiples of the vectors on the rays give the same complete simplicial fan -/
theorem fan_scale {ψ ψ' : ι → E} {s : ι → ℝ} (hF : IsCompleteFan (⊤ : Submodule ℝ E) ψ Φ) (hs : ∀ v, {v} ∈ Φ → 0 < s v) (h : ∀ v, {v} ∈ Φ → ψ' v = s v • ψ v) :
    IsCompleteFan (⊤ : Submodule ℝ E) ψ' Φ := by
  have hv : ∀ c ∈ Φ, ∀ v ∈ c, {v} ∈ Φ := fun c hc v hv => hF.1.2 _ hc _ (Finset.singleton_subset_iff.2 hv)
  have hc' : ∀ c ∈ Φ, coneOf ψ' c = coneOf ψ c := fun c hc => cone_scale (fun v h1 => hs v (hv c hc v h1)) fun v h1 => h v (hv c hc v h1)
  refine ⟨hF.1, fun _ _ _ _ => trivial, fun c hc => ?_, fun c hc c' h' => ?_, fun x _ => ?_⟩
  · have h1 := hF.2.2.1 c hc
    have h2 := h1.units_smul fun v : c => Units.mk0 (s v) (hs v (hv c hc v v.2)).ne'
    have e : (fun v : c => ψ' (v : ι)) = (fun v : c => Units.mk0 (s v) (hs v (hv c hc v v.2)).ne') • fun v : c => ψ (v : ι) := funext fun v => h v (hv c hc v v.2)
    rw [e]; exact h2
  · have hi : c ∩ c' ∈ Φ := hF.1.2 _ hc _ Finset.inter_subset_left
    rw [hc' c hc, hc' c' h', hc' _ hi]; exact hF.2.2.2.1 c hc c' h'
  · obtain ⟨c, hc, h1⟩ := hF.2.2.2.2 x trivial
    exact ⟨c, hc, by rw [hc' c hc]; exact h1⟩

end Crit

end SYMPOLYEQ

/-! ## Part P. Small moves of the vertices of a simplicial polytope keep the boundary complex -/
namespace SYMPOLYEQ

open F1 F74 SYMPOLY Filter Topology

section Pert
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type} [LinearOrder ι]

theorem exists_basis {d : Finset ι} {φ : ι → E} (hI : LinearIndependent ℝ fun v : d => φ v) (hS : Submodule.span ℝ (φ '' (d : Set ι)) = ⊤) :
    ∃ b : Module.Basis d ℝ E, ∀ v : d, b v = φ v :=
  ⟨Module.Basis.mk hI (by rw [← hS]; refine Submodule.span_mono ?_; rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩), fun v => by rw [Module.Basis.mk_apply]⟩

/-- a small move of a basis: there are linear maps near the identity that carry the moved vectors back -/
theorem back {d : Finset ι} {φ : ι → E} {φ' : ℝ → ι → E} (b : Module.Basis d ℝ E) (hb : ∀ v : d, b v = φ v)
    (ht : ∀ v ∈ d, Tendsto (fun δ => φ' δ v) (𝓝 0) (𝓝 (φ v))) :
    ∃ N : ℝ → E →L[ℝ] E, Tendsto N (𝓝 0) (𝓝 1) ∧ ∀ᶠ δ in 𝓝 0, Function.Injective (N δ) ∧ ∀ v ∈ d, N δ (φ' δ v) = φ v := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let co : d → E →L[ℝ] ℝ := fun v => LinearMap.toContinuousLinearMap (b.coord v)
  let Mm : ℝ → E →L[ℝ] E := fun δ => ∑ v : d, (co v).smulRight (φ' δ v)
  have hMx : ∀ δ x, Mm δ x = ∑ v : d, b.repr x v • φ' δ v := fun δ x => by
    simp only [Mm, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]; rfl
  have h1 : ∑ v : d, (co v).smulRight (φ v) = (1 : E →L[ℝ] E) := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply]
    conv_rhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun v _ => by rw [hb v]; rfl
  have hT : Tendsto Mm (𝓝 0) (𝓝 1) := by
    rw [← h1]
    refine tendsto_finsetSum _ fun v _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ E E (co v)).continuous.tendsto _).comp (ht v v.2)
  have hMv : ∀ δ, ∀ v : d, Mm δ (φ v) = φ' δ v := fun δ v => by
    rw [hMx, ← hb v, Module.Basis.repr_self, Finset.sum_eq_single v]
    · rw [Finsupp.single_eq_same, one_smul]
    · intro u _ hu
      rw [Finsupp.single_apply, if_neg (Ne.symm hu), zero_smul]
    · exact fun h => absurd (Finset.mem_univ v) h
  have hu : ∀ᶠ δ in 𝓝 (0 : ℝ), IsUnit (Mm δ) := hT.eventually (Units.nhds (1 : (E →L[ℝ] E)ˣ))
  refine ⟨fun δ => Ring.inverse (Mm δ), ?_, ?_⟩
  · have h2 := (NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)).tendsto
    rw [Units.val_one, Ring.inverse_one] at h2
    exact h2.comp hT
  · filter_upwards [hu] with δ hδ
    have e1 := Ring.mul_inverse_cancel _ hδ
    have e2 := Ring.inverse_mul_cancel _ hδ
    have h3 : ∀ x, Mm δ (Ring.inverse (Mm δ) x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) e1
    refine ⟨fun x y hxy => ?_, fun v hv => ?_⟩
    · have h4 := congrArg (Mm δ) hxy
      rwa [h3, h3] at h4
    · have h4 : Ring.inverse (Mm δ) (Mm δ (φ v)) = φ v := congrArg (fun T : E →L[ℝ] E => T (φ v)) e2
      rwa [hMv δ ⟨v, hv⟩] at h4

theorem tendsto_app {N : ℝ → E →L[ℝ] E} {x : ℝ → E} {N0 : E →L[ℝ] E} {x0 : E} (h1 : Tendsto N (𝓝 0) (𝓝 N0)) (h2 : Tendsto x (𝓝 0) (𝓝 x0)) :
    Tendsto (fun δ => N δ (x δ)) (𝓝 0) (𝓝 (N0 x0)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto (N0, x0)).comp (h1.prodMk_nhds h2)

/-- **small moves**: if the vertices of a simplicial polytope with a complete fan move a little and the set of the moved vertices stays symmetric to `0`, the boundary complex does not change -/
theorem crit_perturb {Φ : Finset (Finset ι)} {φ : ι → E} {φ' : ℝ → ι → E} (h : Crit Φ φ) (hF : IsCompleteFan (⊤ : Submodule ℝ E) φ Φ)
    (hfac : ∀ c ∈ Φ, ∃ d ∈ Φ, c ⊆ d ∧ Submodule.span ℝ (φ '' (d : Set ι)) = ⊤)
    (hanti : ∀ δ, ∀ v ∈ F16.verts Φ, ∃ v' ∈ F16.verts Φ, φ' δ v' = -φ' δ v)
    (ht : ∀ v ∈ F16.verts Φ, Tendsto (fun δ => φ' δ v) (𝓝 0) (𝓝 (φ v))) : ∀ᶠ δ in 𝓝 0, Crit Φ (φ' δ) := by
  classical
  have hsub : ∀ c ∈ Φ, c ⊆ F16.verts Φ := fun c hc v hv => mem_vtx.2 (h.cx.2 _ hc _ (Finset.singleton_subset_iff.2 hv))
  -- the representation by the moved basis
  have rep : ∀ {d : Finset ι} (b : Module.Basis d ℝ E), (∀ v : d, b v = φ v) → ∀ {δ : ℝ} {N : E →L[ℝ] E}, Function.Injective N → (∀ v ∈ d, N (φ' δ v) = φ v) →
      ∀ x, x = ∑ v : d, b.repr (N x) v • φ' δ v := by
    intro d b hb δ N hN hv x
    refine hN ?_
    rw [map_sum]
    conv_lhs => rw [← b.sum_repr (N x)]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul, hv v v.2, hb v]
  -- (1) the moved points span positively
  have H1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x : E, x ∈ coneOf (φ' δ) (F16.verts Φ) := by
    obtain ⟨d, hd, -, hS⟩ := hfac ∅ h.cx.1
    obtain ⟨b, hb⟩ := exists_basis (hF.2.2.1 d hd) hS
    obtain ⟨N, -, hN⟩ := back b hb fun v hv => ht v (hsub d hd hv)
    filter_upwards [hN] with δ hδ x
    rw [rep b hb hδ.1 hδ.2 x]
    refine cone_sum _ _ fun v _ => ?_
    have hv := hsub d hd v.2
    rcases le_or_gt 0 (b.repr (N δ x) v) with h0 | h0
    · exact cone_smul (FANCOUNT.ray_mem hv) h0
    · obtain ⟨v', hv', e⟩ := hanti δ v hv
      have := cone_smul (FANCOUNT.ray_mem (ρ := φ' δ) hv') (neg_pos.2 h0).le
      rwa [e, smul_neg, neg_smul, neg_neg] at this
  -- (2) each face stays a face
  have H2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ c ∈ Φ, ∃ l : E →ₗ[ℝ] ℝ, (∀ v ∈ F16.verts Φ, l (φ' δ v) ≤ 1) ∧ ∀ v ∈ F16.verts Φ, (l (φ' δ v) = 1 ↔ v ∈ c) := by
    refine (eventually_all_finset Φ).2 fun c hc => ?_
    obtain ⟨d, hd, hcd, hS⟩ := hfac c hc
    obtain ⟨b, hb⟩ := exists_basis (hF.2.2.1 d hd) hS
    obtain ⟨N, hN1, hN⟩ := back b hb fun v hv => ht v (hsub d hd hv)
    obtain ⟨l, l1, l2⟩ := h.face c hc
    let L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
    have h3 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ v ∈ F16.verts Φ, v ∉ d → L (N δ (φ' δ v)) < 1 := by
      refine (eventually_all_finset _).2 fun v hv => ?_
      by_cases hvd : v ∈ d
      · exact Eventually.of_forall fun δ h4 => absurd hvd h4
      · have h4 : l (φ v) < 1 := lt_of_le_of_ne (l1 v hv) fun e => hvd (hcd ((l2 v hv).1 e))
        have h5 : Tendsto (fun δ => L (N δ (φ' δ v))) (𝓝 0) (𝓝 (L ((1 : E →L[ℝ] E) (φ v)))) :=
          (L.continuous.tendsto _).comp (tendsto_app hN1 (ht v hv))
        exact (h5.eventually (gt_mem_nhds h4)).mono fun δ h6 _ => h6
    filter_upwards [hN, h3] with δ hδ hδ3
    refine ⟨l.comp (N δ : E →ₗ[ℝ] E), fun v hv => ?_, fun v hv => ?_⟩
    · by_cases hvd : v ∈ d
      · show l (N δ (φ' δ v)) ≤ 1
        rw [hδ.2 v hvd]; exact l1 v hv
      · exact (hδ3 v hv hvd).le
    · by_cases hvd : v ∈ d
      · show l (N δ (φ' δ v)) = 1 ↔ v ∈ c
        rw [hδ.2 v hvd]; exact l2 v hv
      · exact ⟨fun e => absurd e (hδ3 v hv hvd).ne, fun e => absurd (hcd e) hvd⟩
  -- (3) no other set of vertices becomes a face
  have H3 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ c ∈ (F16.verts Φ).powerset, ∀ l : E →ₗ[ℝ] ℝ, (∀ v ∈ F16.verts Φ, l (φ' δ v) ≤ 1) → (∀ v ∈ c, l (φ' δ v) = 1) → c ∈ Φ := by
    refine (eventually_all_finset _).2 fun c hcV => ?_
    have hcV := Finset.mem_powerset.1 hcV
    by_cases hc : c ∈ Φ
    · exact Eventually.of_forall fun δ l _ _ => hc
    obtain ⟨c0, hc0, hz⟩ := hF.2.2.2.2 (∑ v ∈ c, φ v) trivial
    obtain ⟨d, hd, hcd, hS⟩ := hfac c0 hc0
    obtain ⟨a, ha, hza⟩ := FANREAL.cone_mono hcd hz
    obtain ⟨b, hb⟩ := exists_basis (hF.2.2.1 d hd) hS
    obtain ⟨N, hN1, hN⟩ := back b hb fun v hv => ht v (hsub d hd hv)
    obtain ⟨l, l1, l2⟩ := h.face d hd
    -- the sum of the coordinates of the old point
    have hsum : ∑ u ∈ d, a u < c.card := by
      have e1 : ∑ u ∈ d, a u = ∑ v ∈ c, l (φ v) := by
        rw [← map_sum, hza, map_sum]
        exact Finset.sum_congr rfl fun u hu => by rw [map_smul, (l2 u (hsub d hd hu)).2 hu, smul_eq_mul, mul_one]
      have hn : ∃ v ∈ c, v ∉ d := by
        by_contra hn
        push Not at hn
        exact hc (h.cx.2 d hd c hn)
      obtain ⟨v, hv, hvd⟩ := hn
      rw [e1, Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      exact Finset.sum_lt_sum (fun u hu => l1 u (hcV hu)) ⟨v, hv, lt_of_le_of_ne (l1 v (hcV hv)) fun e => hvd ((l2 v (hcV hv)).1 e)⟩
    have hrep : ∀ u : d, b.repr (∑ v ∈ c, φ v) u = a u := fun u => by
      have e1 : ∑ v ∈ c, φ v = ∑ u : d, a u • b u := by
        rw [hza, ← Finset.sum_coe_sort d fun u => a u • φ u]
        exact Finset.sum_congr rfl fun u _ => by rw [hb u]
      rw [e1, b.repr_sum_self]
    have hT : Tendsto (fun δ => ∑ u : d, |b.repr (N δ (∑ v ∈ c, φ' δ v)) u|) (𝓝 0) (𝓝 (∑ u : d, |a u|)) := by
      refine tendsto_finsetSum _ fun u _ => ?_
      rw [← hrep u]
      let co : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord u)
      have h5 : Tendsto (fun δ => co (N δ (∑ v ∈ c, φ' δ v))) (𝓝 0) (𝓝 (co ((1 : E →L[ℝ] E) (∑ v ∈ c, φ v)))) :=
        (co.continuous.tendsto _).comp (tendsto_app hN1 (tendsto_finsetSum _ fun v hv => ht v (hcV hv)))
      exact h5.abs
    have hlt : ∑ u : d, |a u| < c.card := by
      rw [Finset.sum_coe_sort d fun u => |a u|]
      refine lt_of_le_of_lt (le_of_eq (Finset.sum_congr rfl fun u hu => abs_of_nonneg (ha u hu))) hsum
    filter_upwards [hN, hT.eventually (gt_mem_nhds hlt)] with δ hδ hδ2 l' l3 l4
    exfalso
    have habs : ∀ u ∈ F16.verts Φ, |l' (φ' δ u)| ≤ 1 := fun u hu => by
      obtain ⟨u', hu', e⟩ := hanti δ u hu
      have h6 := l3 u' hu'
      rw [e, map_neg] at h6
      exact abs_le.2 ⟨by linarith, l3 u hu⟩
    have e2 : l' (∑ v ∈ c, φ' δ v) = c.card := by
      rw [map_sum, Finset.sum_congr rfl l4]; simp
    have e3 : l' (∑ v ∈ c, φ' δ v) ≤ ∑ u : d, |b.repr (N δ (∑ v ∈ c, φ' δ v)) u| := by
      conv_lhs => rw [rep b hb hδ.1 hδ.2 (∑ v ∈ c, φ' δ v)]
      rw [map_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [map_smul, smul_eq_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (habs u (hsub d hd u.2))
    rw [e2] at e3
    linarith
  filter_upwards [H1, H2, H3] with δ h1 h2 h3
  exact ⟨h.cx, h.nz, h1, h2, fun c hc => h3 c (Finset.mem_powerset.2 hc)⟩

end Pert

end SYMPOLYEQ

/-! ## Part X. The doubled cluster fan: the polytope of a strictly convex function, and back -/
namespace SYMPOLYEQ

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY SYMPOLY

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Conj
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem conj_add (z z' : VC B) : conj (z + z') = conj z + conj z' := by ext <;> simp [conj, add_comm]
theorem conj_conj (z : VC B) : conj (conj z) = z := by simp [conj]
theorem conj_zpw (χ : Bicolouring cs) (n : ℤ) (z : VC B) : conj (zpw χ n z) = zpw χ (-n) (conj z) := by
  unfold zpw conj
  have e : ((-n : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = -((n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))) := by push_cast; ring
  rw [e, Real.cos_neg, Real.sin_neg]
  ext <;> simp
  ring
theorem conj_wmul (w : W) (z : VC B) : conj (wmul cs w z) = wmul cs w (conj z) := by simp [conj, wmul]
end Conj

section X
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
theorem exists_vtx : ∃ v, {v} ∈ Xi cs χ ω k := by
  obtain ⟨b, e, ⟨f, hf, hbe⟩, -, -⟩ := base_facts cs hM χ hω k hk
  obtain ⟨i0⟩ := hM.1
  exact ⟨b i0, single_mem (FANTIGHT.fan hω hM hk) hf (hbe i0).1⟩

include hω hM hk in
theorem facet_ne {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) : c.Nonempty := by
  obtain ⟨v, hv⟩ := exists_vtx hω hM hk
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have := (Finset.mem_filter.1 hc).2 _ hv (Finset.empty_subset _)
  exact Finset.singleton_ne_empty v this.symm

include hω hM hk in
theorem vtx_of {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {v : XiVtx B} (hv : v ∈ c) : {v} ∈ Xi cs χ ω k := single_mem (FANTIGHT.fan hω hM hk) hc hv

include hω hM hk in
theorem in_facet (z : VC B) : ∃ d ∈ facets (Xi cs χ ω k), z ∈ coneOf (xiRay χ k) d := by
  obtain ⟨c0, hc0, hz⟩ := (FANTIGHT.fan hω hM hk).2.2.2.2 z trivial
  obtain ⟨d, hd, hcd⟩ := facet_cover cs χ (FANTIGHT.fan hω hM hk) c0 hc0
  exact ⟨d, hd, FANREAL.cone_mono hcd hz⟩

include hω hM hk in
/-- a strictly convex function that is linear on the cones, made invariant under `W`, `ζ` and the conjugation -/
theorem exists_sym (h : HasStrictlyConvex cs χ ω k) : ∃ F : VC B → ℝ, LinearOnCones cs χ ω k F ∧ StrictlyConvex cs χ ω k F ∧ (∀ (w : W) z, F (wmul cs w z) = F z) ∧
    (∀ (n : ℤ) z, F (zpw χ n z) = F z) ∧ (∀ z, F (conj z) = F z) ∧ ∀ v, {v} ∈ Xi cs χ ω k → 0 < F (xiRay χ k v) := by
  have hF := FANTIGHT.fan hω hM hk
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨hG, hG'⟩ := FANTIGHT.strict_avg hω hM hk hf hs
  set G := avg cs χ f
  have hcj := (unitProof_FANZETA B W M cs hM χ ω hω k hk).1.2.2
  have a1 : LinearOnCones cs χ ω k (fun z => G z + G (conj z)) := fun K hK => by
    obtain ⟨L1, h1⟩ := hG.pl K hK
    have hK' : conj '' K ∈ cones cs χ ω k := by rw [← hcj]; exact ⟨K, hK, rfl⟩
    obtain ⟨L2, h2⟩ := hG.pl _ hK'
    exact ⟨L1 + L2.comp (conjE B : VC B →ₗ[ℝ] VC B), fun z hz => by
      show G z + G (conj z) = L1 z + L2 (conj z)
      rw [h1 z hz, h2 _ ⟨z, hz, rfl⟩]⟩
  have a2 : StrictlyConvex cs χ ω k (fun z => G z + G (conj z)) := by
    have hsub : ∀ z z', G (conj (z + z')) ≤ G (conj z) + G (conj z') := fun z z' => by rw [conj_add]; exact hG.sub _ _
    refine ⟨fun z z' => ?_, fun z z' h => hG' z z' ?_⟩
    · have h1 := hG.sub z z'
      have h2 := hsub z z'
      show G (z + z') + G (conj (z + z')) ≤ G z + G (conj z) + (G z' + G (conj z'))
      linarith
    · have h1 := hG.sub z z'
      have h2 := hsub z z'
      have h3 : G (z + z') + G (conj (z + z')) = G z + G (conj z) + (G z' + G (conj z')) := h
      linarith
  have a4 : ∀ (n : ℤ) z, G (zpw χ n z) + G (conj (zpw χ n z)) = G z + G (conj z) := fun n z => by rw [conj_zpw, hG.zn, hG.zn]
  refine ⟨fun z => G z + G (conj z), a1, a2, fun w z => ?_, a4, fun z => ?_, fun v hv => ?_⟩
  · show G (wmul cs w z) + G (conj (wmul cs w z)) = _
    rw [conj_wmul, hG.w, hG.w]
  · show G (conj z) + G (conj (conj z)) = _
    rw [conj_conj, add_comm]
  · -- positive on the rays
    set F : VC B → ℝ := fun z => G z + G (conj z)
    have h0 : F 0 = 0 := by
      obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 0 trivial
      obtain ⟨L, hL⟩ := a1 _ ⟨c, hc, rfl⟩
      rw [hL 0 hz, map_zero]
    have hneg : F (-xiRay χ k v) = F (xiRay χ k v) := by
      have := a4 (χ.order + 2 : ℕ) (xiRay χ k v)
      rw [zpw_half] at this
      exact this
    have h1 := a2.1 (xiRay χ k v) (-xiRay χ k v)
    rw [add_neg_cancel, h0, hneg] at h1
    rcases (show 0 ≤ F (xiRay χ k v) by linarith).eq_or_lt with h2 | h2
    · exfalso
      obtain ⟨_, ⟨c, hc, rfl⟩, ⟨a, ha, e1⟩, ⟨b, hb, e2⟩⟩ := a2.2 (xiRay χ k v) (-xiRay χ k v) (by rw [add_neg_cancel, h0, hneg, ← h2, add_zero])
      have e3 : ∑ u ∈ c, (a u + b u) • xiRay χ k u = 0 := by
        rw [Finset.sum_congr rfl fun u _ => add_smul (a u) (b u) (xiRay χ k u), Finset.sum_add_distrib, ← e1, ← e2, add_neg_cancel]
      have h3 : ∀ u ∈ c, a u = 0 := fun u hu => by
        have h4 := ROTCM.eq_zero_of (hF.2.2.1 c hc) e3 hu
        have h5 := ha u hu
        have h6 := hb u hu
        have h4' : a u + b u = 0 := h4
        linarith
      refine FANTIGHT.ray_ne hω hM hk hv ?_
      rw [e1]
      exact Finset.sum_eq_zero fun u hu => by rw [h3 u hu, zero_smul]
    · exact h2

include hω hM hk in
/-- linear functions of the maximal cones that are at most `H` on the rays, with equality exactly on the rays of their cones, give a strictly convex function -/
theorem strict_of_fun (L : Finset (XiVtx B) → (VC B →ₗ[ℝ] ℝ)) (H : XiVtx B → ℝ)
    (h : ∀ c ∈ facets (Xi cs χ ω k), ∀ v, {v} ∈ Xi cs χ ω k → L c (xiRay χ k v) ≤ H v ∧ (L c (xiRay χ k v) = H v ↔ v ∈ c)) : HasStrictlyConvex cs χ ω k := by
  have hX : ∀ {c}, c ∈ facets (Xi cs χ ω k) → c ∈ Xi cs χ ω k := fun hc => (Finset.mem_filter.1 hc).1
  refine FANTIGHT.strict_of_max hω hM hk L fun c hc z => ⟨fun hz c' hc' => ?_, fun hz => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hz
    rw [map_sum, map_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hv1 := vtx_of hω hM hk (hX hc) hv
    rw [map_smul, map_smul, (h c hc v hv1).2.2 hv]
    exact mul_le_mul_of_nonneg_left (h c' hc' v hv1).1 (ha v hv)
  · obtain ⟨d, hd, a, ha, rfl⟩ := in_facet hω hM hk z
    have h1 := hz d hd
    rw [map_sum, map_sum] at h1
    have h2 : ∀ v ∈ d, 0 ≤ a v * (H v - L c (xiRay χ k v)) := fun v hv =>
      mul_nonneg (ha v hv) (sub_nonneg.2 (h c hc v (vtx_of hω hM hk (hX hd) hv)).1)
    have h3 : ∑ v ∈ d, a v * (H v - L c (xiRay χ k v)) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg h2)
      have h4 : ∑ v ∈ d, a v * (H v - L c (xiRay χ k v)) = ∑ v ∈ d, L d (a v • xiRay χ k v) - ∑ v ∈ d, L c (a v • xiRay χ k v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [map_smul, map_smul, (h d hd v (vtx_of hω hM hk (hX hd) hv)).2.2 hv, smul_eq_mul, smul_eq_mul]; ring
      rw [h4]; linarith
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h3
    refine cone_sum (ρ := xiRay χ k) d (fun v => a v • xiRay χ k v) fun v hv => ?_
    rcases mul_eq_zero.1 (h5 v hv) with h6 | h6
    · rw [h6, zero_smul]; exact cone_zero c
    · exact cone_smul (FANCOUNT.ray_mem ((h c hc v (vtx_of hω hM hk (hX hd) hv)).2.1 (sub_eq_zero.1 h6).symm)) (ha v hv)

/-- the point of the ray `v` where `F = 1` -/
noncomputable def pt (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (F : VC B → ℝ) (v : XiVtx B) : VC B := (F (xiRay χ k v))⁻¹ • xiRay χ k v

variable {F : VC B → ℝ} (hl : LinearOnCones cs χ ω k F) (hs : StrictlyConvex cs χ ω k F) (hp : ∀ v, {v} ∈ Xi cs χ ω k → 0 < F (xiRay χ k v))

include hω hM hk hl hs hp in
/-- **the polytope `{F ≤ 1}`**: the points `pt v` satisfy the criterion for the complex of the fan -/
theorem crit_of_strict : Crit (Xi cs χ ω k) (pt χ k F) := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  have hX : ∀ {c}, c ∈ facets (Xi cs χ ω k) → c ∈ Xi cs χ ω k := fun hc => (Finset.mem_filter.1 hc).1
  have hsub : ∀ c ∈ Xi cs χ ω k, c ⊆ F16.verts (Xi cs χ ω k) := fun c hc v hv => mem_vtx.2 (vtx_of hω hM hk hc hv)
  have ev : ∀ (l : VC B →ₗ[ℝ] ℝ) v, l (pt χ k F v) = (F (xiRay χ k v))⁻¹ * l (xiRay χ k v) := fun l v => by unfold pt; rw [map_smul, smul_eq_mul]
  have ele : ∀ (l : VC B →ₗ[ℝ] ℝ) v, {v} ∈ Xi cs χ ω k → (l (pt χ k F v) ≤ 1 ↔ l (xiRay χ k v) ≤ F (xiRay χ k v)) := fun l v hv => by
    rw [ev, inv_mul_le_iff₀ (hp v hv), mul_one]
  have eeq : ∀ (l : VC B →ₗ[ℝ] ℝ) v, {v} ∈ Xi cs χ ω k → (l (pt χ k F v) = 1 ↔ l (xiRay χ k v) = F (xiRay χ k v)) := fun l v hv => by
    rw [ev, inv_mul_eq_iff_eq_mul₀ (hp v hv).ne', mul_one]
  refine ⟨hF.1, ?_, fun x => ?_, fun c hc => ?_, fun c hcV l h1 h2 => ?_⟩
  · obtain ⟨v, hv⟩ := exists_vtx hω hM hk
    exact ⟨_, FANTIGHT.ray_ne hω hM hk hv⟩
  · obtain ⟨c, hc, hx⟩ := hF.2.2.2.2 x trivial
    have : coneOf (pt χ k F) (F16.verts (Xi cs χ ω k)) = coneOf (xiRay χ k) (F16.verts (Xi cs χ ω k)) :=
      SYMPOLYEQ.cone_scale (fun v hv => inv_pos.2 (hp v (mem_vtx.1 hv))) fun v _ => rfl
    rw [this]
    exact FANREAL.cone_mono (hsub c hc) hx
  · -- a linear function for each face
    obtain ⟨d, hd, hcd⟩ := facet_cover cs χ hF c hc
    obtain ⟨L, hL⟩ := hl _ ⟨d, hX hd, rfl⟩
    obtain ⟨g, ⟨g1, g2⟩, -⟩ := FANTIGHT.heights hω hM hk (fun v => if v ∈ c then 0 else 1)
    obtain ⟨μ, hμ⟩ := g1 _ ⟨d, hX hd, rfl⟩
    have hμv : ∀ v ∈ d, μ (xiRay χ k v) = if v ∈ c then 0 else 1 := fun v hv => by
      rw [← hμ _ (FANCOUNT.ray_mem hv)]; exact g2 v (vtx_of hω hM hk (hX hd) hv)
    have hLv : ∀ v ∈ d, L (xiRay χ k v) = F (xiRay χ k v) := fun v hv => (hL _ (FANCOUNT.ray_mem hv)).symm
    have hLn : ∀ v, {v} ∈ Xi cs χ ω k → v ∉ d → L (xiRay χ k v) < F (xiRay χ k v) := fun v hv hvd => by
      have h1 := FANTIGHT.facet_le hω hM hk hs hd hL (xiRay χ k v)
      exact lt_of_le_of_ne h1.1 fun e => hvd (FANTIGHT.ray_mem hω hM hk hv (hX hd) (h1.2 e))
    obtain ⟨ε, hε, hsm⟩ := small_eps ((F16.verts (Xi cs χ ω k)).filter fun v => v ∉ d) (fun v => -μ (xiRay χ k v)) (fun v => F (xiRay χ k v) - L (xiRay χ k v))
      fun v hv => sub_pos.2 (hLn v (mem_vtx.1 (Finset.mem_filter.1 hv).1) (Finset.mem_filter.1 hv).2)
    have key : ∀ v, {v} ∈ Xi cs χ ω k → (L - ε • μ) (xiRay χ k v) ≤ F (xiRay χ k v) ∧ ((L - ε • μ) (xiRay χ k v) = F (xiRay χ k v) ↔ v ∈ c) := fun v hv => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hvd : v ∈ d
      · rw [hLv v hvd, hμv v hvd]
        by_cases hvc : v ∈ c
        · simp [hvc]
        · rw [if_neg hvc, mul_one]
          exact ⟨by linarith, fun e => absurd e (by linarith), fun e => absurd e hvc⟩
      · have h3 := hsm v (Finset.mem_filter.2 ⟨mem_vtx.2 hv, hvd⟩)
        have h4 : L (xiRay χ k v) - ε * μ (xiRay χ k v) < F (xiRay χ k v) := by linarith
        exact ⟨h4.le, fun e => absurd e h4.ne, fun e => absurd (hcd e) hvd⟩
    exact ⟨L - ε • μ, fun v hv => (ele _ v (mem_vtx.1 hv)).2 (key v (mem_vtx.1 hv)).1, fun v hv => (eeq _ v (mem_vtx.1 hv)).trans (key v (mem_vtx.1 hv)).2⟩
  · -- a set of vertices with a common supporting function is a face
    have hB : FANTIGHT.Below cs χ ω k F l := fun v hv => (ele l v hv).1 (h1 v (mem_vtx.2 hv))
    obtain ⟨d, hd, hz⟩ := in_facet hω hM hk (∑ v ∈ c, xiRay χ k v)
    obtain ⟨L, hL⟩ := hl _ ⟨d, hX hd, rfl⟩
    have h3 := FANTIGHT.below_le hω hM hk hl hB (∑ v ∈ c, xiRay χ k v)
    rw [hL _ hz, map_sum, map_sum] at h3
    have h4 : ∀ v ∈ c, L (xiRay χ k v) ≤ F (xiRay χ k v) := fun v _ => (FANTIGHT.facet_le hω hM hk hs hd hL _).1
    have h5 : ∑ v ∈ c, l (xiRay χ k v) = ∑ v ∈ c, F (xiRay χ k v) := Finset.sum_congr rfl fun v hv => (eeq l v (mem_vtx.1 (hcV hv))).1 (h2 v hv)
    rw [h5] at h3
    have h6 := (Finset.sum_eq_sum_iff_of_le h4).1 (le_antisymm (Finset.sum_le_sum h4) h3)
    refine hF.1.2 d (hX hd) c fun v hv => ?_
    exact FANTIGHT.ray_mem hω hM hk (mem_vtx.1 (hcV hv)) (hX hd) ((FANTIGHT.facet_le hω hM hk hs hd hL _).2 (h6 v hv))

include hω hM hk hp in
theorem cone_pt_eq {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : coneOf (pt χ k F) c = coneOf (xiRay χ k) c :=
  SYMPOLYEQ.cone_scale (fun v hv => inv_pos.2 (hp v (vtx_of hω hM hk hc hv))) fun v _ => rfl

theorem hull_polytope {E ι : Type} [AddCommGroup E] [Module ℝ E] (V : Finset ι) (φ : ι → E) : IsPolytope (convexHull ℝ (φ '' (V : Set ι))) := by
  classical
  exact ⟨V.image φ, by rw [Finset.coe_image]⟩

include hω hM hk in
/-- (iv) ⟹ (iii) -/
theorem face_of_strict (h : HasStrictlyConvex cs χ ω k) : HasFaceFan cs χ ω k := by
  obtain ⟨F, hl, hs, -, -, -, hp⟩ := exists_sym hω hM hk h
  have hc := crit_of_strict hω hM hk hl hs hp
  refine ⟨_, hull_polytope _ _, hc.inside, ?_⟩
  rw [hc.faceFan_eq]
  ext K
  constructor
  · rintro ⟨c, h1, rfl⟩; exact ⟨c, h1, cone_pt_eq hω hM hk hp h1⟩
  · rintro ⟨c, h1, rfl⟩; exact ⟨c, h1, (cone_pt_eq hω hM hk hp h1).symm⟩

include hω hM hk in
/-- (iii) ⟹ (iv) -/
theorem strict_of_face (h : HasFaceFan cs χ ω k) : HasStrictlyConvex cs χ ω k := by
  obtain ⟨P, -, h0, hP⟩ := h
  refine FANTIGHT.strict_of_face hω hM hk (P := P) fun c hc => ?_
  have hcX := (Finset.mem_filter.1 hc).1
  have h1 : coneOf (xiRay χ k) c ∈ faceFan P := by rw [hP]; exact ⟨c, hcX, rfl⟩
  obtain ⟨G, ⟨hne, l, a, hle, rfl⟩, hK⟩ := h1
  have ha : 0 < a := by
    by_contra hn
    refine hne (Set.Subset.antisymm (fun p hp => hp.1) fun p hp => ⟨hp, ?_⟩)
    have h2 : ∀ x, l x ≤ 0 := fun x => by
      obtain ⟨ε, h3, h4⟩ := h0 x
      have h5 := (hle _ h4).trans (not_lt.1 hn)
      rw [map_smul, smul_eq_mul] at h5
      exact nonpos_of_mul_nonpos_right h5 h3
    have h6 := h2 (-p)
    rw [map_neg] at h6
    have h7 : l p = 0 := le_antisymm (h2 p) (by linarith)
    obtain ⟨ε, -, h8⟩ := h0 0
    have h9 := hle _ h8
    rw [smul_zero, map_zero] at h9
    rw [h7]; exact le_antisymm h9 (not_lt.1 hn)
  obtain ⟨v, hv⟩ := facet_ne hω hM hk hc
  have hray : xiRay χ k v ∈ coneOf (xiRay χ k) c := FANCOUNT.ray_mem hv
  rw [hK] at hray
  obtain ⟨p0, hp0⟩ : ∃ p, p ∈ P ∧ l p = a := by
    rcases hray with h2 | ⟨t, -, p, hp, -⟩
    · exact absurd h2 (FANTIGHT.ray_ne hω hM hk (vtx_of hω hM hk hcX hv))
    · exact ⟨p, hp⟩
  have hla : ∀ p, (a⁻¹ • l) p = 1 ↔ l p = a := fun p => by
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ ha.ne', mul_one]
  refine ⟨a⁻¹ • l, fun p hp => ?_, ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_le_iff₀ ha, mul_one]; exact hle p hp
  · rw [hK]
    ext x
    constructor
    · rintro (rfl | ⟨t, ht, p, hp, rfl⟩)
      · exact ⟨0, le_rfl, p0, hp0.1, (hla p0).2 hp0.2, (zero_smul _ _).symm⟩
      · exact ⟨t, ht, p, hp.1, (hla p).2 hp.2, by rw [sub_zero]⟩
    · rintro ⟨t, ht, p, hp, h2, rfl⟩
      exact Or.inr ⟨t, ht, p, ⟨hp, (hla p).1 h2⟩, by rw [sub_zero]⟩

include hω hM hk in

theorem strict_of_normal (h : HasNormalFan cs χ ω k) : HasStrictlyConvex cs χ ω k := by
  obtain ⟨P, -, hP⟩ := h
  refine FANTIGHT.strict_of_normal hω hM hk (P := P) fun c hc => ?_
  have h1 : coneOf (xiRay χ k) c ∈ normalFan P := by rw [hP]; exact ⟨c, (Finset.mem_filter.1 hc).1, rfl⟩
  exact h1

include hω hM hk in
theorem cone_inter (D : Finset (Finset (XiVtx B))) (hD : D.Nonempty) (h : ∀ d ∈ D, d ∈ Xi cs χ ω k) :
    ∃ c ∈ Xi cs χ ω k, ∀ z, z ∈ coneOf (xiRay χ k) c ↔ ∀ d ∈ D, z ∈ coneOf (xiRay χ k) d := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  induction hD using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, h a (Finset.mem_singleton_self a), fun z => by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨c, hc, h1⟩ := ih fun d hd => h d (Finset.mem_cons_of_mem hd)
    have haX := h a (Finset.mem_cons_self a s)
    refine ⟨a ∩ c, hF.1.2 _ haX _ Finset.inter_subset_left, fun z => ?_⟩
    rw [← hF.2.2.2.1 a haX c hc]
    constructor
    · rintro ⟨h2, h3⟩ d hd
      rcases Finset.mem_cons.1 hd with rfl | hd
      · exact h2
      · exact (h1 z).1 h3 d hd
    · intro h2
      exact ⟨h2 a (Finset.mem_cons_self a s), (h1 z).2 fun d hd => h2 d (Finset.mem_cons_of_mem hd)⟩

include hω hM hk in
/-- each cone is the intersection of the maximal cones that contain it -/
theorem cone_facets {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {z : VC B} (h : ∀ d ∈ facets (Xi cs χ ω k), c ⊆ d → z ∈ coneOf (xiRay χ k) d) : z ∈ coneOf (xiRay χ k) c := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  have hX : ∀ {c}, c ∈ facets (Xi cs χ ω k) → c ∈ Xi cs χ ω k := fun hc => (Finset.mem_filter.1 hc).1
  obtain ⟨d, hd, hcd⟩ := facet_cover cs χ hF c hc
  obtain ⟨a, ha, hz⟩ := h d hd hcd
  have h0 : ∀ v ∈ d, v ∉ c → a v = 0 := fun v hv hvc => by
    obtain ⟨d', hd', h1, h2⟩ := FANTIGHT.wall hF hd hv
    have h3 : z ∈ coneOf (xiRay χ k) d ∩ coneOf (xiRay χ k) d' := ⟨⟨a, ha, hz⟩, h d' hd' fun u hu => h1 u (hcd hu) fun e => hvc (e ▸ hu)⟩
    rw [hF.2.2.2.1 d (hX hd) d' (hX hd')] at h3
    obtain ⟨b, -, hb⟩ := h3
    have h4 : ∑ u ∈ d, (a u - if u ∈ d' then b u else 0) • xiRay χ k u = 0 := by
      have e3 : ∀ u ∈ d, (a u - if u ∈ d' then b u else 0) • xiRay χ k u = a u • xiRay χ k u - if u ∈ d' then b u • xiRay χ k u else 0 := fun u _ => by
        split_ifs <;> module
      rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, sub_eq_zero, ← hz]
      exact hb
    have h5 : a v - (if v ∈ d' then b v else 0) = 0 := ROTCM.eq_zero_of (hF.2.2.1 d (hX hd)) h4 hv
    rwa [if_neg h2, sub_zero] at h5
  refine ⟨a, fun v hv => ha v (hcd hv), ?_⟩
  rw [hz]
  exact (Finset.sum_subset hcd fun v hv hvc => by rw [h0 v hv hvc, zero_smul]).symm

include hω hM hk in

theorem normal_of_strict (h : HasStrictlyConvex cs χ ω k) : HasNormalFan cs χ ω k := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  have hX : ∀ {c}, c ∈ facets (Xi cs χ ω k) → c ∈ Xi cs χ ω k := fun hc => (Finset.mem_filter.1 hc).1
  obtain ⟨F, hl, hs⟩ := h
  have h1 : ∀ d, ∃ L : VC B →ₗ[ℝ] ℝ, d ∈ facets (Xi cs χ ω k) → ∀ z ∈ coneOf (xiRay χ k) d, F z = L z := fun d => by
    by_cases hd : d ∈ facets (Xi cs χ ω k)
    · obtain ⟨L, hL⟩ := hl _ ⟨d, hX hd, rfl⟩
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose L hL using h1
  have hle : ∀ d ∈ facets (Xi cs χ ω k), ∀ z, L d z ≤ F z ∧ (L d z = F z ↔ z ∈ coneOf (xiRay χ k) d) := fun d hd z => by
    have := FANTIGHT.facet_le hω hM hk hs hd (hL d hd) z
    exact ⟨this.1, this.2, fun hz => (hL d hd z hz).symm⟩
  set S := (facets (Xi cs χ ω k)).image L with hS
  have hSle : ∀ y ∈ S, ∀ z, y z ≤ F z := fun y hy z => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
    exact (hle d hd z).1
  -- the value of a convex combination
  have hval : ∀ (w : (VC B →ₗ[ℝ] ℝ) → ℝ) z, (∑ y ∈ S, w y • y) z = ∑ y ∈ S, w y * y z := fun w z => by
    rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun y _ => by rw [LinearMap.smul_apply, smul_eq_mul]
  have hPle : ∀ p ∈ convexHull ℝ (S : Set (VC B →ₗ[ℝ] ℝ)), ∀ z, p z ≤ F z := fun p hp z => by
    obtain ⟨w, w0, w1, rfl⟩ := Finset.mem_convexHull'.1 hp
    rw [hval]
    calc _ ≤ ∑ y ∈ S, w y * F z := Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hSle y hy z) (w0 y hy)
      _ = F z := by rw [← Finset.sum_mul, w1, one_mul]
  -- the normal cone of a point is the set where it is equal to `F`
  have hN : ∀ p ∈ convexHull ℝ (S : Set (VC B →ₗ[ℝ] ℝ)), {z | ∀ q ∈ convexHull ℝ (S : Set (VC B →ₗ[ℝ] ℝ)), q z ≤ p z} = {z | p z = F z} := fun p hp => by
    ext z
    constructor
    · intro hz
      obtain ⟨d, hd, hzd⟩ := in_facet hω hM hk z
      have h2 : L d z ≤ p z := hz _ (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem L hd)))
      rw [(hle d hd z).2.2 hzd] at h2
      exact le_antisymm (hPle p hp z) h2
    · intro hz q hq
      have hz' : p z = F z := hz
      rw [hz']; exact hPle q hq z
  refine ⟨convexHull ℝ (S : Set (VC B →ₗ[ℝ] ℝ)), ⟨S, rfl⟩, ?_⟩
  ext K
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hN p hp]
    obtain ⟨w, w0, w1, rfl⟩ := Finset.mem_convexHull'.1 hp
    have hne : ((facets (Xi cs χ ω k)).filter fun d => w (L d) ≠ 0).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
      have : ∑ y ∈ S, w y = 0 := Finset.sum_eq_zero fun y hy => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
        exact not_not.1 (hn hd)
      rw [w1] at this; exact one_ne_zero this
    obtain ⟨c, hc, h2⟩ := cone_inter hω hM hk _ hne fun d hd => hX (Finset.mem_filter.1 hd).1
    refine ⟨c, hc, Set.ext fun z => Iff.trans ?_ (h2 z).symm⟩
    have h3 : ∀ y ∈ S, 0 ≤ w y * (F z - y z) := fun y hy => mul_nonneg (w0 y hy) (sub_nonneg.2 (hSle y hy z))
    have h4 : ∑ y ∈ S, w y * (F z - y z) = F z - (∑ y ∈ S, w y • y) z := by
      rw [hval]
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w1, one_mul]
    constructor
    · intro hz d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
      have hz' : (∑ y ∈ S, w y • y) z = F z := hz
      rw [hz', sub_self] at h4
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 h4 _ (Finset.mem_image_of_mem L hd1)
      exact (hle d hd1 z).2.1 (sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hd2)).symm
    · intro hz
      have h5 : ∑ y ∈ S, w y * (F z - y z) = 0 := Finset.sum_eq_zero fun y hy => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
        by_cases h6 : w (L d) = 0
        · rw [h6, zero_mul]
        · rw [(hle d hd z).2.2 (hz d (Finset.mem_filter.2 ⟨hd, h6⟩)), sub_self, mul_zero]
      rw [h5] at h4
      show (∑ y ∈ S, w y • y) z = F z
      linarith
  · rintro ⟨c, hc, rfl⟩
    -- the mean of the functions of the maximal cones that contain `c`
    set T := ((facets (Xi cs χ ω k)).filter fun d => c ⊆ d).image L with hT
    have hTS : T ⊆ S := Finset.image_subset_image (Finset.filter_subset _ _)
    have hTne : T.Nonempty := by
      obtain ⟨d, hd, hcd⟩ := facet_cover cs χ hF c hc
      exact ⟨L d, Finset.mem_image_of_mem L (Finset.mem_filter.2 ⟨hd, hcd⟩)⟩
    have hT0 : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.card_pos.2 hTne)
    have hpm : ∑ y ∈ T, (T.card : ℝ)⁻¹ • y ∈ convexHull ℝ (S : Set (VC B →ₗ[ℝ] ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 hTS) (Finset.mem_convexHull'.2 ⟨fun _ => (T.card : ℝ)⁻¹, fun _ _ => (inv_pos.2 hT0).le,
        by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hT0.ne'], rfl⟩)
    refine ⟨_, hpm, ?_⟩
    rw [hN _ hpm]
    ext z
    have h4 : ∑ y ∈ T, (T.card : ℝ)⁻¹ * (F z - y z) = F z - (∑ y ∈ T, (T.card : ℝ)⁻¹ • y) z := by
      rw [LinearMap.sum_apply]
      simp only [mul_sub, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT0.ne', one_mul]
    constructor
    · intro hz
      have h5 : ∑ y ∈ T, (T.card : ℝ)⁻¹ * (F z - y z) = 0 := Finset.sum_eq_zero fun y hy => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
        rw [(hle d hd1 z).2.2 (FANREAL.cone_mono hd2 hz), sub_self, mul_zero]
      rw [h5] at h4
      show (∑ y ∈ T, (T.card : ℝ)⁻¹ • y) z = F z
      linarith
    · intro hz
      have hz' : (∑ y ∈ T, (T.card : ℝ)⁻¹ • y) z = F z := hz
      rw [hz', sub_self] at h4
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (inv_pos.2 hT0).le (sub_nonneg.2 (hSle y (hTS hy) z))).1 h4
      refine cone_facets hω hM hk hc fun d hd hcd => ?_
      have h6 := h5 (L d) (Finset.mem_image_of_mem L (Finset.mem_filter.2 ⟨hd, hcd⟩))
      exact (hle d hd z).2.1 (sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left (inv_pos.2 hT0).ne')).symm

end X

end SYMPOLYEQ

/-! ## Part G. The groups `W × ⟨ζ, c⟩`, `W × ⟨ζ², c⟩`, `W × ⟨ζ⟩` and the symmetric polytope -/
namespace SYMPOLYEQ

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY SYMPOLY

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem im_eq {E : Type} [AddCommGroup E] [Module ℝ E] {R : Set E} (hR : R.Finite) (γ : E ≃ₗ[ℝ] E) (h : ∀ x ∈ R, γ x ∈ R) : γ '' R = R := by
  refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) ?_ hR
  rw [Set.ncard_image_of_injective _ γ.injective]

section G
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem zetaE_apply (z : VC B) : zetaE χ z = zmul χ z := rfl
theorem conjE_apply (z : VC B) : conjE B z = conj z := rfl
theorem zeta2_apply (z : VC B) : (zetaE χ ^ 2) z = zmul χ (zmul χ z) := by rw [pow_two]; rfl

theorem le1 : groupZZC χ ≤ groupZC χ := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x (rfl | rfl)
  · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) 2
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem le2 : groupZ χ ≤ groupZC χ := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x rfl
  exact Subgroup.subset_closure (Set.mem_insert _ _)

theorem wmul_smul (w : W) (r : ℝ) (z : VC B) : wmul cs w (r • z) = r • wmul cs w z := by simp [wmul]
theorem wmul_one (z : VC B) : wmul cs 1 z = z := by simp [wmul]

/-- `w` as a linear isomorphism of `V ⊕ iV` -/
noncomputable def wE (cs : CoxeterSystem M W) : W →* (VC B ≃ₗ[ℝ] VC B) where
  toFun w :=
    { toFun := wmul cs w
      map_add' := wmul_lin cs w
      map_smul' := wmul_smul w
      invFun := wmul cs w⁻¹
      left_inv := fun z => by rw [← wmul_mul, inv_mul_cancel, wmul_one]
      right_inv := fun z => by rw [← wmul_mul, mul_inv_cancel, wmul_one] }
  map_one' := LinearEquiv.ext fun z => wmul_one z
  map_mul' w w' := LinearEquiv.ext fun z => wmul_mul cs w w' z

theorem wE_apply (w : W) (z : VC B) : wE cs w z = wmul cs w z := rfl

/-- the elements of `⟨ζ, c⟩` commute with `W` -/
theorem comm_w {γ : VC B ≃ₗ[ℝ] VC B} (h : γ ∈ groupZC χ) (w : W) : wE cs w * γ = γ * wE cs w := by
  have h1 : groupZC χ ≤ Subgroup.centralizer {wE cs w} := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x (rfl | rfl)
    · refine Subgroup.mem_centralizer_singleton_iff.2 (LinearEquiv.ext fun z => ?_)
      show zmul χ (wmul cs w z) = wmul cs w (zmul χ z)
      rw [← zpw_one, wmul_zpw]
    · refine Subgroup.mem_centralizer_singleton_iff.2 (LinearEquiv.ext fun z => ?_)
      exact conj_wmul w z
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h1 h)).symm

/-- the action of `W × Γ` as a homomorphism -/
noncomputable def homG (cs : CoxeterSystem M W) {χ : Bicolouring cs} {Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)} (hΓ : Γ ≤ groupZC χ) : W × Γ →* (VC B ≃ₗ[ℝ] VC B) :=
  MonoidHom.noncommCoprod (wE cs) Γ.subtype fun w γ => comm_w (hΓ γ.2) w

theorem homG_apply {Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)} (hΓ : Γ ≤ groupZC χ) (g : W × Γ) (z : VC B) : homG cs hΓ g z = actG cs g z := rfl

theorem actG_mul {Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)} (hΓ : Γ ≤ groupZC χ) (g g' : W × Γ) (z : VC B) : actG cs (g * g') z = actG cs g (actG cs g' z) := by
  rw [← homG_apply hΓ, map_mul]; rfl

/-- linear isomorphisms as affine isomorphisms -/
def toAff (E : Type) [AddCommGroup E] [Module ℝ E] : (E ≃ₗ[ℝ] E) →* (E ≃ᵃ[ℝ] E) where
  toFun γ := γ.toAffineEquiv
  map_one' := by ext; rfl
  map_mul' γ γ' := by ext; rfl

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

/-- the finite set of the ray vectors -/
noncomputable def Rays (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Set (VC B) := xiRay χ k '' (F16.verts (Xi cs χ ω k) : Set (XiVtx B))

theorem rays_fin : (Rays cs χ ω k).Finite := (Finset.finite_toSet _).image _

include hω hM hk in
theorem rays_im {γ : VC B ≃ₗ[ℝ] VC B} (h : γ ∈ groupZC χ) : γ '' Rays cs χ ω k = Rays cs χ ω k := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine im_eq rays_fin _ ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨v', h1, h2⟩ := FANTIGHT.ray_zeta hω hM hk (mem_vtx.1 hv)
      exact ⟨v', mem_vtx.2 h1, h2⟩
    · refine im_eq rays_fin _ ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨-, -, -, τ, h1, h2⟩ := fan_facts cs hM χ hω k hk
      exact ⟨τ v, mem_vtx.2 (single_im h1 (mem_vtx.1 hv)), h2 v (mem_vtx.1 hv)⟩
  | one => exact Set.image_id _
  | mul x y _ _ ih1 ih2 =>
    have : (⇑(x * y) : VC B → VC B) = x ∘ y := rfl
    rw [this, Set.image_comp, ih2, ih1]
  | inv x _ ih =>
    have : (⇑(x⁻¹) : VC B → VC B) '' (x '' Rays cs χ ω k) = Rays cs χ ω k := by
      rw [← Set.image_comp]
      have e : (⇑(x⁻¹) : VC B → VC B) ∘ x = id := funext fun z => LinearEquiv.symm_apply_apply x z
      rw [e, Set.image_id]
    rwa [ih] at this

include hω hM hk in
/-- the group permutes the rays -/
theorem rays_act {Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)} (hΓ : Γ ≤ groupZC χ) (g : W × Γ) {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) :
    ∃ v', {v'} ∈ Xi cs χ ω k ∧ xiRay χ k v' = actG cs g (xiRay χ k v) := by
  have h1 : (g.2 : VC B ≃ₗ[ℝ] VC B) (xiRay χ k v) ∈ Rays cs χ ω k := by
    rw [← rays_im hω hM hk (hΓ g.2.2)]; exact ⟨_, ⟨v, mem_vtx.2 hv, rfl⟩, rfl⟩
  obtain ⟨u, hu, h2⟩ := h1
  obtain ⟨v', h3, h4⟩ := FANTIGHT.ray_act (cs := cs) (χ := χ) (ω := ω) (k := k) g.1 (mem_vtx.1 hu)
  exact ⟨v', h3, by rw [h4, h2]; rfl⟩

include hω hM hk in
theorem ray_inj {v v' : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) (hv' : {v'} ∈ Xi cs χ ω k) (h : xiRay χ k v = xiRay χ k v') : v = v' :=
  vtx_eq (FANTIGHT.fan hω hM hk) hv hv' zero_le_one (by rw [h, one_smul])

include hω hM hk in
/-- `⟨ζ, c⟩` is finite: an element is given by its permutation of the rays -/
theorem finite_ZC : Finite (groupZC χ) := by
  have hm : ∀ (γ : groupZC χ) (x : Rays cs χ ω k), (γ : VC B ≃ₗ[ℝ] VC B) x ∈ Rays cs χ ω k := fun γ x => by
    have : (γ : VC B ≃ₗ[ℝ] VC B) x ∈ (γ : VC B ≃ₗ[ℝ] VC B) '' Rays cs χ ω k := ⟨x, x.2, rfl⟩
    rwa [rays_im hω hM hk γ.2] at this
  have : Finite (Rays cs χ ω k) := (rays_fin (cs := cs) (χ := χ) (ω := ω) (k := k)).to_subtype
  refine Finite.of_injective (fun γ : groupZC χ => fun x : Rays cs χ ω k => (⟨_, hm γ x⟩ : Rays cs χ ω k)) fun γ γ' h => ?_
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (span_ext (FANTIGHT.fan hω hM hk) fun v hv => ?_))
  exact congrArg Subtype.val (congrFun h ⟨_, ⟨v, mem_vtx.2 hv, rfl⟩⟩)

/-- a function that is invariant under `ζ^n` and the conjugation is invariant under `⟨ζ, c⟩` -/
theorem inv_ZC {F : VC B → ℝ} (h1 : ∀ (n : ℤ) z, F (zpw χ n z) = F z) (h2 : ∀ z, F (conj z) = F z) {γ : VC B ≃ₗ[ℝ] VC B} (h : γ ∈ groupZC χ) : ∀ z, F (γ z) = F z := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · intro z; rw [zetaE_apply, ← zpw_one]; exact h1 1 z
    · exact h2
  | one => exact fun z => rfl
  | mul x y _ _ ih1 ih2 => exact fun z => (ih1 (y z)).trans (ih2 z)
  | inv x _ ih => exact fun z => by rw [← ih (x⁻¹ z)]; exact congrArg F (LinearEquiv.apply_symm_apply x z)

include hω hM hk in
/-- a polytope with the criterion whose points are moved by the group is mapped onto itself -/
theorem sym_im {φ : XiVtx B → VC B} {Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)} (hΓ : Γ ≤ groupZC χ) (h : ∀ g : W × Γ, ActsAs cs χ ω k φ (actG cs g) (actG cs g)) (g : W × Γ) :
    actG cs g '' convexHull ℝ (φ '' (F16.verts (Xi cs χ ω k) : Set (XiVtx B))) = convexHull ℝ (φ '' (F16.verts (Xi cs χ ω k) : Set (XiVtx B))) := by
  have h1 : homG cs hΓ g '' (φ '' (F16.verts (Xi cs χ ω k) : Set (XiVtx B))) = φ '' (F16.verts (Xi cs χ ω k) : Set (XiVtx B)) := by
    refine im_eq ((Finset.finite_toSet _).image _) _ ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨v', h2, h3⟩ := rays_act hω hM hk hΓ g (mem_vtx.1 hv)
    exact ⟨v', mem_vtx.2 h2, (h g v v' (mem_vtx.1 hv) h2 h3).symm⟩
  have h2 := (homG cs hΓ g : VC B →ₗ[ℝ] VC B).image_convexHull (φ '' (F16.verts (Xi cs χ ω k) : Set (XiVtx B)))
  have h3 : (homG cs hΓ g : VC B →ₗ[ℝ] VC B) '' (φ '' (F16.verts (Xi cs χ ω k) : Set (XiVtx B))) = φ '' (F16.verts (Xi cs χ ω k) : Set (XiVtx B)) := h1
  rw [h3] at h2
  exact h2

theorem finrank_VC (B : Type) [Fintype B] : Module.finrank ℝ (VC B) = 2 * Fintype.card B := by
  rw [Module.finrank_prod, Module.finrank_finsupp_self]; ring

/-- the points `pt v` of an invariant function are moved by the group -/
theorem pt_acts {F : VC B → ℝ} (hw : ∀ (w : W) z, F (wmul cs w z) = F z) (hz : ∀ (n : ℤ) z, F (zpw χ n z) = F z) (hc : ∀ z, F (conj z) = F z)
    {Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)} (hΓ : Γ ≤ groupZC χ) (g : W × Γ) : ActsAs cs χ ω k (pt χ k F) (actG cs g) (actG cs g) := fun v v' _ _ h => by
  have h1 : F (xiRay χ k v') = F (xiRay χ k v) := by
    rw [h]; unfold actG; rw [hw, inv_ZC hz hc (hΓ g.2.2)]
  unfold pt
  rw [h1, h, ← homG_apply hΓ, map_smul]; rfl

include hω hM hk in
/-- (iv) ⟹ (ii), and also (i) -/
theorem sym_of_strict (h : HasStrictlyConvex cs χ ω k) {Γ : Subgroup (VC B ≃ₗ[ℝ] VC B)} (hΓ : Γ ≤ groupZC χ) : HasSymPolytope cs χ ω k Γ := by
  obtain ⟨F, hl, hs, hw, hz, hc, hp⟩ := exists_sym hω hM hk h
  have hC := crit_of_strict hω hM hk hl hs hp
  exact ⟨VC B, inferInstance, inferInstance, inferInstance, pt χ k F, _, (toAff (VC B)).comp (homG cs hΓ), finrank_VC B, hC.boundary,
    fun g => ⟨sym_im hω hM hk hΓ (pt_acts hw hz hc hΓ) g, pt_acts hw hz hc hΓ g⟩⟩

include hω hM hk in
/-- (i) ⟹ (iv): the functions of the facets give a strictly convex function -/
theorem strict_of_sym (h : HasSymPolytope cs χ ω k (groupZZC χ)) : HasStrictlyConvex cs χ ω k := by
  obtain ⟨X, i1, i2, i3, φ, P, T, hdim, hb, hT⟩ := h
  have g1 : zetaE χ ^ 2 ∈ groupZZC χ := Subgroup.subset_closure (Set.mem_insert _ _)
  have g2 : conjE B ∈ groupZZC χ := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨Θ, h1, -, -, -, -, -⟩ := unitProof_SYMPOLY B W M cs hM χ ω hω k hk X hdim φ P hb (fun w => (T (w, 1) : X →ᵃ[ℝ] X)) (T (1, ⟨_, g1⟩) : X →ᵃ[ℝ] X) (T (1, ⟨_, g2⟩) : X →ᵃ[ℝ] X)
    (fun w v v' hv hv' e => (hT (w, 1)).2 v v' hv hv' e)
    (fun v v' hv hv' e => (hT (1, ⟨_, g1⟩)).2 v v' hv hv' (by rw [e]; unfold actG; rw [wmul_one]; exact (zeta2_apply _).symm))
    (fun v v' hv hv' e => (hT (1, ⟨_, g2⟩)).2 v v' hv hv' (by rw [e]; unfold actG; rw [wmul_one]; rfl))
  have hF := FANTIGHT.fan hω hM hk
  set p := bary (Xi cs χ ω k) φ
  choose! t ht0 ht using h1
  have h2 : ∀ c, ∃ (l : X →ₗ[ℝ] ℝ) (a : ℝ), c ∈ Xi cs χ ω k → l p < a ∧ (∀ v ∈ F16.verts (Xi cs χ ω k), l (φ v) ≤ a) ∧ ∀ v ∈ F16.verts (Xi cs χ ω k), (v ∈ c ↔ l (φ v) = a) := fun c => by
    by_cases hc : c ∈ Xi cs χ ω k
    · obtain ⟨l, a, h3, h4, h5⟩ := face_functional hF.1 hb hc
      exact ⟨l, a, fun _ => ⟨bary_lt h3 h4, h3, h5⟩⟩
    · exact ⟨0, 0, fun h => absurd h hc⟩
  choose l a hla using h2
  refine strict_of_fun hω hM hk (fun c => (a c - l c p)⁻¹ • (l c).comp (Θ : VC B →ₗ[ℝ] X)) (fun v => (t v)⁻¹) fun c hc v hv => ?_
  obtain ⟨h3, h4, h5⟩ := hla c (Finset.mem_filter.1 hc).1
  have h6 : 0 < a c - l c p := sub_pos.2 h3
  have h7 := ht0 v hv
  have h8 : l c (Θ (xiRay χ k v)) = (t v)⁻¹ * (l c (φ v) - l c p) := by
    have := congrArg (l c) (ht v hv)
    rw [map_sub, map_smul, smul_eq_mul] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ h7.ne', one_mul]
  have h9 : ((a c - l c p)⁻¹ • (l c).comp (Θ : VC B →ₗ[ℝ] X)) (xiRay χ k v) = (t v)⁻¹ * ((a c - l c p)⁻¹ * (l c (φ v) - l c p)) := by
    show (a c - l c p)⁻¹ • l c (Θ (xiRay χ k v)) = _
    rw [h8, smul_eq_mul]; ring
  have hv' := mem_vtx.2 hv
  have ht1 : 0 < (t v)⁻¹ := inv_pos.2 h7
  rw [h9]
  constructor
  · refine mul_le_of_le_one_right ht1.le ?_
    rw [inv_mul_le_iff₀ h6, mul_one]
    linarith [h4 v hv']
  · rw [h5 v hv', mul_eq_left₀ ht1.ne', inv_mul_eq_iff_eq_mul₀ h6.ne', mul_one]
    exact ⟨fun e => by linarith, fun e => by linarith⟩

end G

theorem unitProof_SYMPOLYEQ : UNIT_SYMPOLYEQ := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  tfae_have 2 → 1 := by
    rintro ⟨X, i1, i2, i3, φ, P, T, h1, h2, h3⟩
    exact ⟨X, i1, i2, i3, φ, P, T.comp ((MonoidHom.id W).prodMap (Subgroup.inclusion le1)), h1, h2, fun g => h3 (g.1, Subgroup.inclusion le1 g.2)⟩
  tfae_have 1 → 4 := strict_of_sym hω hM hk
  tfae_have 4 → 2 := fun h => sym_of_strict hω hM hk h le_rfl
  tfae_have 4 → 3 := face_of_strict hω hM hk
  tfae_have 3 → 4 := strict_of_face hω hM hk
  tfae_have 4 → 5 := normal_of_strict hω hM hk
  tfae_have 5 → 4 := strict_of_normal hω hM hk
  tfae_finish

theorem unitProof_NOSYMPOLY : UNIT_NOSYMPOLY := by
  intro B W _ _ M _ _ cs hM h3 h10 χ ω hω k hk h
  obtain ⟨⟨N, hN, -⟩, h1⟩ := FANRAD.unitProof_FANRAD B W M cs hM h3 h10 χ ω hω
  exact ((h1 N hN).2 k hk).2.1 (strict_of_sym hω hM hk h)

end SYMPOLYEQ

/-! ## Part R. The form with rays: an invariant inner product gives vectors that the group permutes -/
namespace SYMPOLYEQ

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY SYMPOLY

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem unitProof_SYMFANRAYS : UNIT_SYMFANRAYS := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk X _ _ _ hdim ψ hψ A hA
  classical
  have f1 : Finite (groupZC χ) := finite_ZC hω hM hk
  have f2 : Finite (groupZZC χ) := Finite.of_injective (Subgroup.inclusion le1) (Subgroup.inclusion_injective le1)
  let _ : Fintype (W × groupZZC χ) := Fintype.ofFinite _
  -- an invariant inner product
  obtain ⟨Q, -, hQp, q, hQ⟩ := exists_form (fun g : W × groupZZC χ => (A g : X →ₗ[ℝ] X)) 1 (by rw [map_one]; rfl)
  have hinv : ∀ g u v, Q (A g u) (A g v) = Q u v := fun g u v => by
    rw [hQ, hQ]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun j => ?_
    show q (A j (A g u)) (A j (A g v)) = q (A (j * g) u) (A (j * g) v)
    rw [map_mul]; rfl
  have hψ0 : ∀ v, {v} ∈ Xi cs χ ω k → ψ v ≠ 0 := fun v hv =>
    (hψ.2.2.1 _ hv).ne_zero (⟨v, Finset.mem_singleton_self v⟩ : ({v} : Finset (XiVtx B)))

  obtain ⟨N, hNd⟩ : ∃ N : XiVtx B → ℝ, ∀ v, N v = Real.sqrt (Q (ψ v) (ψ v)) := ⟨_, fun _ => rfl⟩
  have hN : ∀ v, {v} ∈ Xi cs χ ω k → 0 < N v := fun v hv => by rw [hNd]; exact Real.sqrt_pos.2 (hQp _ (hψ0 v hv))
  obtain ⟨ψ', hψd⟩ : ∃ ψ' : XiVtx B → X, ∀ v, ψ' v = (N v)⁻¹ • ψ v := ⟨_, fun _ => rfl⟩
  have hψ' : IsCompleteFan (⊤ : Submodule ℝ X) ψ' (Xi cs χ ω k) := fan_scale hψ (s := fun v => (N v)⁻¹) (fun v hv => inv_pos.2 (hN v hv)) fun v _ => hψd v
  have hact : ∀ (g : W × groupZZC χ) v v', {v} ∈ Xi cs χ ω k → {v'} ∈ Xi cs χ ω k → xiRay χ k v' = actG cs g (xiRay χ k v) → A g (ψ' v) = ψ' v' := fun g v v' hv hv' e => by
    obtain ⟨t, ht, h1⟩ := hA g v v' hv hv' e
    have h2 : N v = t * N v' := by
      rw [hNd, hNd, ← hinv g (ψ v) (ψ v), h1, map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht.le]
    rw [hψd, hψd, map_smul, h1, smul_smul, h2, mul_inv, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  have g1 : zetaE χ ^ 2 ∈ groupZZC χ := Subgroup.subset_closure (Set.mem_insert _ _)
  have g2 : conjE B ∈ groupZZC χ := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := unitProof_SYMFAN B W M cs hM χ ω hω k hk X hdim ψ' hψ' (fun w => A (w, 1)) (A (1, ⟨_, g1⟩)) (A (1, ⟨_, g2⟩))
    (fun w v v' hv hv' e => hact (w, 1) v v' hv hv' e)
    (fun v v' hv hv' e => hact (1, ⟨_, g1⟩) v v' hv hv' (by rw [e]; unfold actG; rw [wmul_one]; exact (zeta2_apply _).symm))
    (fun v v' hv hv' e => hact (1, ⟨_, g2⟩) v v' hv hv' (by rw [e]; unfold actG; rw [wmul_one]; rfl))
  refine ⟨Θ, fun v hv => ?_, fun c hc => ?_, ?_⟩
  · obtain ⟨t, ht, e⟩ := h1 v hv
    refine ⟨N v * t, mul_pos (hN v hv) ht, ?_⟩
    rw [mul_smul, ← e, hψd, smul_inv_smul₀ (hN v hv).ne']
  · rw [← h2 c hc]
    exact (SYMPOLYEQ.cone_scale (s := fun v => (N v)⁻¹) (fun v hv => inv_pos.2 (hN v (vtx_of hω hM hk hc hv))) fun v _ => hψd v).symm
  · -- the actions
    have key : ∀ (γ : VC B ≃ₗ[ℝ] VC B) (h : γ ∈ groupZZC χ), ∀ z, A (1, ⟨γ, h⟩) (Θ z) = Θ (γ z) := by
      intro γ h
      induction h using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · intro z; rw [zeta2_apply]; exact h4 z
        · exact h5
      | one =>
        intro z
        have e : ((1 : W), (⟨1, Subgroup.one_mem _⟩ : groupZZC χ)) = 1 := rfl
        have : A ((1 : W), (⟨1, Subgroup.one_mem _⟩ : groupZZC χ)) = 1 := by rw [e, map_one]
        exact congrArg (fun T : Module.End ℝ X => T (Θ z)) this
      | mul x y hx hy ih1 ih2 =>
        intro z
        have e : ((1 : W), (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : groupZZC χ)) = (1, ⟨x, hx⟩) * (1, ⟨y, hy⟩) := Prod.ext (one_mul 1).symm rfl
        have e2 : A ((1 : W), (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : groupZZC χ)) (Θ z) = A (1, ⟨x, hx⟩) (A (1, ⟨y, hy⟩) (Θ z)) := by rw [e, map_mul]; rfl
        exact e2.trans (by rw [ih2, ih1]; rfl)
      | inv x hx ih =>
        intro z
        have e : ((1 : W), (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : groupZZC χ)) * (1, ⟨x, hx⟩) = 1 := Prod.ext (one_mul 1) (Subtype.ext (inv_mul_cancel x))
        have e2 : A ((1 : W), (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : groupZZC χ)) (A (1, ⟨x, hx⟩) (Θ (x⁻¹ z))) = Θ (x⁻¹ z) := by
          have e3 : A ((1 : W), (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : groupZZC χ)) * A (1, ⟨x, hx⟩) = 1 := by rw [← map_mul, e, map_one]
          exact congrArg (fun T : Module.End ℝ X => T (Θ (x⁻¹ z))) e3
        have e4 : x (x⁻¹ z) = z := LinearEquiv.apply_symm_apply x z
        rw [ih, e4] at e2
        exact e2
    rintro ⟨w, γ, hγ⟩ z
    have e : ((w, ⟨γ, hγ⟩) : W × groupZZC χ) = (w, 1) * (1, ⟨γ, hγ⟩) := Prod.ext (mul_one w).symm (one_mul _).symm
    have e2 : A (w, ⟨γ, hγ⟩) (Θ z) = A (w, 1) (A (1, ⟨γ, hγ⟩) (Θ z)) := by rw [e, map_mul]; rfl
    rw [e2, key γ hγ z, h3]; rfl

end SYMPOLYEQ

/-! ## Part T. Without the conjugation: a symmetric polytope with another fan -/
namespace SYMPOLYEQ

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY SYMPOLY VIII93U Filter Topology

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- small moves by rotations, in a space without a chosen norm -/
theorem crit_perturb_lin {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι] {Φ : Finset (Finset ι)} {φ β : ι → X} (s : ι → ℝ)
    (h : Crit Φ φ) (hF : IsCompleteFan (⊤ : Submodule ℝ X) φ Φ) (hfac : ∀ c ∈ Φ, ∃ d ∈ Φ, c ⊆ d ∧ Submodule.span ℝ (φ '' (d : Set ι)) = ⊤)
    (hanti : ∀ δ : ℝ, ∀ v ∈ F16.verts Φ, ∃ v' ∈ F16.verts Φ, Real.cos (δ * s v') • φ v' + Real.sin (δ * s v') • β v' = -(Real.cos (δ * s v) • φ v + Real.sin (δ * s v) • β v)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), Crit Φ fun v => Real.cos (δ * s v) • φ v + Real.sin (δ * s v) • β v := by
  let e : X ≃ₗ[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := (Module.finBasis ℝ X).equivFun
  let i1 : NormedAddCommGroup X := NormedAddCommGroup.induced X (Fin (Module.finrank ℝ X) → ℝ) e e.injective
  let i2 : NormedSpace ℝ X := NormedSpace.induced ℝ X (Fin (Module.finrank ℝ X) → ℝ) e
  refine crit_perturb (φ' := fun (δ : ℝ) v => Real.cos (δ * s v) • φ v + Real.sin (δ * s v) • β v) h hF hfac hanti fun v _ => ?_
  have h1 : Continuous fun δ : ℝ => Real.cos (δ * s v) • φ v + Real.sin (δ * s v) • β v :=
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).smul continuous_const).add ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).smul continuous_const)
  have h2 := h1.tendsto 0
  simpa using h2

section Orbit
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the orbit of a fundamental weight spans `V`, because the diagram is connected -/
theorem orbit_span (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i0 : B) :
    Submodule.span ℝ (Set.range fun w : W => ϱ w (ω i0)) = ⊤ := by
  set S := Submodule.span ℝ (Set.range fun w : W => ϱ w (ω i0)) with hS
  have hinv : ∀ (g : W) x, x ∈ S → ϱ g x ∈ S := fun g x hx => by
    have h1 : S ≤ S.comap (ϱ g) := Submodule.span_le.2 (by
      rintro _ ⟨w, rfl⟩
      show ϱ g (ϱ w (ω i0)) ∈ S
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      exact Submodule.subset_span ⟨g * w, rfl⟩)
    exact h1 hx
  have h0 : (simpleRoot i0 : B →₀ ℝ) ∈ S := by
    have h1 : ω i0 ∈ S := Submodule.subset_span ⟨1, F16.Glue.geometricRepresentation_one_apply cs _⟩
    have h2 := hinv (cs.simple i0) _ h1
    rw [F16.Glue.geometricRepresentation_simple_apply, hω i0 i0, ite_eq_left rfl] at h2
    have h3 := S.smul_mem (1 / 2 : ℝ) (S.sub_mem h1 h2)
    have h4 : (1 / 2 : ℝ) • (ω i0 - (ω i0 - (2 * 1 : ℝ) • (simpleRoot i0 : B →₀ ℝ))) = simpleRoot i0 := by module
    rwa [h4] at h3
  have hadj : ∀ i j, (F16.coxeterGraph M).Adj i j → (simpleRoot i : B →₀ ℝ) ∈ S → (simpleRoot j : B →₀ ℝ) ∈ S := fun i j h hi => by
    obtain ⟨hij, h2⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    have hM2 : M j i ≠ 2 := by
      rcases h2 with h2 | h2
      · rwa [M.symmetric i j] at h2
      · exact h2
    have hM0 := F16.Glue.coxeterMatrix_ne_zero cs j i
    have hM1 := M.off_diagonal j i (Ne.symm hij)
    have hM3 : (3 : ℝ) ≤ M j i := by
      have : 3 ≤ M j i := by omega
      exact_mod_cast this
    have hpi := Real.pi_pos
    have hcos : 0 < Real.cos (Real.pi / M j i) := by
      have h3 : Real.pi / (M j i : ℝ) ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) hM3
      have h4 : 0 < Real.pi / (M j i : ℝ) := div_pos hpi (by linarith)
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h3 := hinv (cs.simple j) _ hi
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot] at h3
    have h4 := S.smul_mem (2 * Real.cos (Real.pi / M j i))⁻¹ (S.sub_mem h3 hi)
    have h5 : (2 * Real.cos (Real.pi / M j i))⁻¹ • ((simpleRoot i : B →₀ ℝ) - (2 * -Real.cos (Real.pi / M j i)) • (simpleRoot j : B →₀ ℝ) - simpleRoot i) = simpleRoot j := by
      have h6 : (simpleRoot i : B →₀ ℝ) - (2 * -Real.cos (Real.pi / M j i)) • (simpleRoot j : B →₀ ℝ) - simpleRoot i = (2 * Real.cos (Real.pi / M j i)) • simpleRoot j := by module
      rw [h6, inv_smul_smul₀ (mul_pos two_pos hcos).ne']
    rwa [h5] at h4
  have hwalk : ∀ {u v : B} (_ : (F16.coxeterGraph M).Walk u v), (simpleRoot u : B →₀ ℝ) ∈ S → (simpleRoot v : B →₀ ℝ) ∈ S := by
    intro u v p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hadj _ _ h hu)
  refine eq_top_iff.2 fun x _ => ?_
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨p⟩ := hM.2.preconnected i0 i
  have h1 := S.smul_mem (x i) (hwalk p h0)
  have h2 : x i • (simpleRoot i : B →₀ ℝ) = Finsupp.single i (x i) := by simp [simpleRoot]
  rwa [h2] at h1

end Orbit

section Twist
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem zpw_rot (n : ℤ) (z : VC B) : zpw χ n z = rot (n * (Real.pi / ((χ.order : ℝ) + 2))) z := by rw [rot_apply]; rfl

theorem rot_zpw (δ : ℝ) (n : ℤ) (z : VC B) : rot δ (zpw χ n z) = zpw χ n (rot δ z) := by
  rw [zpw_rot, zpw_rot, ← rot_add, ← rot_add, add_comm]

theorem rot_wmul (δ : ℝ) (w : W) (z : VC B) : rot δ (wmul cs w z) = wmul cs w (rot δ z) := (sg2_rot cs w δ z).symm

/-- the elements of `⟨ζ⟩` are the powers of `ζ` -/
theorem groupZ_zpw {γ : VC B ≃ₗ[ℝ] VC B} (h : γ ∈ groupZ χ) : ∃ n : ℤ, ∀ z, γ z = zpw χ n z := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl
    exact ⟨1, fun z => by rw [zpw_one]; rfl⟩
  | one => exact ⟨0, fun z => by rw [zpw_zero]; rfl⟩
  | mul x y _ _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    exact ⟨n + m, fun z => by rw [zpw_add, ← hm, ← hn]; rfl⟩
  | inv x _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨-n, fun z => x.injective ?_⟩
    rw [hn (zpw χ (-n) z), ← zpw_add, add_neg_cancel, zpw_zero]
    exact LinearEquiv.apply_symm_apply x z

theorem zeta_pow (n : ℕ) (z : VC B) : (zetaE χ ^ n) z = zpw χ n z := by
  induction n with
  | zero => rw [Nat.cast_zero, zpw_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    show zmul χ ((zetaE χ ^ n) z) = _
    rw [ih, ← zpw_one, ← zpw_add]; congr 1; push_cast; ring

/-- the vectors on the rays `ζ^n g ω_i` of one node `i` -/
def OnRay (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (i : B) (z : VC B) : Prop :=
  ∃ (n : ℤ) (g : W), (2 : ℝ) • z = zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))

theorem onRay_act {ω : B → B →₀ ℝ} {i : B} {z : VC B} (h : OnRay cs χ ω i z) (m : ℤ) (w : W) : OnRay cs χ ω i (wmul cs w (zpw χ m z)) := by
  obtain ⟨n, g, h1⟩ := h
  refine ⟨m + n, w * g, ?_⟩
  have h2 := FANTIGHT.Rm_zL (cs := cs) (χ := χ) m n w (F16.CoxeterSystem.geometricRepresentation cs g (ω i))
  rw [← h1] at h2
  rw [F16.Glue.geometricRepresentation_mul_apply, ← h2, ← wmul_smul, ← zpw_smul, wmul_zpw]; rfl

theorem onRay_iff {ω : B → B →₀ ℝ} {i : B} (g : W × groupZ χ) (z : VC B) : OnRay cs χ ω i (actG cs g z) ↔ OnRay cs χ ω i z := by
  obtain ⟨n, hn⟩ := groupZ_zpw g.2.2
  have e : actG cs g z = wmul cs g.1 (zpw χ n z) := by unfold actG; rw [hn]
  rw [e]
  refine ⟨fun h => ?_, fun h => onRay_act h n g.1⟩
  have h1 := onRay_act h (-n) g.1⁻¹
  rwa [← wmul_zpw, ← zpw_add, neg_add_cancel, zpw_zero, ← wmul_mul, inv_mul_cancel, wmul_one] at h1

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- a node `j` outside the class of `i`: the ray of `ω_j` is not a ray of the node `i` -/
theorem not_onRay {i j : B} (hij : i ≠ j) (h : ∀ w : W, ω j ≠ -F16.CoxeterSystem.geometricRepresentation cs w (ω i)) {z : VC B} (hz : (2 : ℝ) • z = (ω j, 0)) : ¬ OnRay cs χ ω i z := by
  rintro ⟨n, g, h1⟩
  rw [hz, zL_apply] at h1
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only at h2 h3
  have hx : F16.CoxeterSystem.geometricRepresentation cs g (ω i) ≠ 0 := fun h0 =>
    omega_ne0 hω i (F16.Glue.geometricRepresentation_apply_injective cs g (by rw [h0, map_zero]))
  have h4 := (smul_eq_zero.1 h3.symm).resolve_right hx
  have h5 := Real.sin_sq_add_cos_sq ((n : ℝ) * ang χ)
  rw [h4] at h5
  have h6 : (Real.cos ((n : ℝ) * ang χ) - 1) * (Real.cos ((n : ℝ) * ang χ) + 1) = 0 := by linarith [h5, sq (Real.cos ((n : ℝ) * ang χ))]
  rcases mul_eq_zero.1 h6 with h7 | h7
  · rw [show Real.cos ((n : ℝ) * ang χ) = 1 by linarith, one_smul] at h2
    exact hij ((ray_facts cs hM χ hω k hk).1 g i j 1 one_pos (by rw [one_smul, h2]))
  · rw [show Real.cos ((n : ℝ) * ang χ) = -1 by linarith, neg_smul, one_smul] at h2
    exact h g h2

end Twist

theorem unitProof_SYMTWIST : UNIT_SYMTWIST := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk hP hor
  classical
  obtain ⟨i, j, hij, hstar⟩ := hor
  have hF := FANTIGHT.fan hω hM hk
  obtain ⟨F, hl, hs, hw, hz, hc, hp⟩ := exists_sym hω hM hk (strict_of_face hω hM hk hP)
  have hC := crit_of_strict hω hM hk hl hs hp
  have hX : ∀ {c}, c ∈ facets (Xi cs χ ω k) → c ∈ Xi cs χ ω k := fun hc => (Finset.mem_filter.1 hc).1
  -- the rays of the node `i` are turned by the angle `δ`
  let s : XiVtx B → ℝ := fun v => if OnRay cs χ ω i (xiRay χ k v) then 1 else 0
  let φ : ℝ → XiVtx B → VC B := fun δ v => rot (δ * s v) (pt χ k F v)
  have hφ : ∀ δ v, φ δ v = Real.cos (δ * s v) • pt χ k F v + Real.sin (δ * s v) • rot (Real.pi / 2) (pt χ k F v) := fun δ v => by
    show rot (δ * s v) (pt χ k F v) = _
    rw [rot_apply, rot_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext <;> simp [sub_eq_add_neg, add_comm]
  have hrs : ∀ (δ : ℝ) (g : W × groupZ χ) z, rot δ (actG cs g z) = actG cs g (rot δ z) := fun δ g z => by
    obtain ⟨n, hn⟩ := groupZ_zpw g.2.2
    unfold actG
    rw [hn, hn, rot_wmul, rot_zpw]
  have hact : ∀ δ (g : W × groupZ χ), ActsAs cs χ ω k (φ δ) (actG cs g) (actG cs g) := fun δ g v v' hv hv' e => by
    have h1 := pt_acts (k := k) (ω := ω) hw hz hc le2 g v v' hv hv' e
    have h2 : s v' = s v := by
      show (if OnRay cs χ ω i (xiRay χ k v') then (1 : ℝ) else 0) = if OnRay cs χ ω i (xiRay χ k v) then 1 else 0
      rw [e]; simp only [onRay_iff]
    show actG cs g (rot (δ * s v) (pt χ k F v)) = rot (δ * s v') (pt χ k F v')
    rw [h2, ← h1, hrs]
  -- the element `-1` of `⟨ζ⟩`
  have hneg : ∃ g : W × groupZ χ, ∀ z, actG cs g z = -z := by
    refine ⟨(1, ⟨zetaE χ ^ (χ.order + 2), Subgroup.pow_mem _ (Subgroup.subset_closure rfl) _⟩), fun z => ?_⟩
    unfold actG
    rw [wmul_one]
    exact (zeta_pow _ z).trans (zpw_half cs χ z)
  have hanti : ∀ δ : ℝ, ∀ v ∈ F16.verts (Xi cs χ ω k), ∃ v' ∈ F16.verts (Xi cs χ ω k), φ δ v' = -φ δ v := fun δ v hv => by
    obtain ⟨g, hg⟩ := hneg
    obtain ⟨v', h1, h2⟩ := rays_act hω hM hk le2 g (mem_vtx.1 hv)
    exact ⟨v', mem_vtx.2 h1, by rw [← hact δ g v v' (mem_vtx.1 hv) h1 h2, hg]⟩
  have hFp : IsCompleteFan (⊤ : Submodule ℝ (VC B)) (pt χ k F) (Xi cs χ ω k) := fan_scale hF (s := fun v => (F (xiRay χ k v))⁻¹) (fun v hv => inv_pos.2 (hp v hv)) fun v _ => rfl
  have hfac : ∀ c ∈ Xi cs χ ω k, ∃ d ∈ Xi cs χ ω k, c ⊆ d ∧ Submodule.span ℝ (pt χ k F '' (d : Set (XiVtx B))) = ⊤ := fun c hc => by
    obtain ⟨d, hd, hcd⟩ := facet_cover cs χ hF c hc
    refine ⟨d, hX hd, hcd, ?_⟩
    have h1 : Submodule.span ℝ (xiRay χ k '' (d : Set (XiVtx B))) = ⊤ := HXT8.span_facet (E := (⊤ : Submodule ℝ (VC B))) hF d hd
    rw [eq_top_iff, ← h1]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    have h2 := hp v (vtx_of hω hM hk (hX hd) hv)
    have h3 : xiRay χ k v = F (xiRay χ k v) • pt χ k F v := by unfold pt; rw [smul_inv_smul₀ h2.ne']
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  have hev := crit_perturb_lin (β := fun v => rot (Real.pi / 2) (pt χ k F v)) s hC hFp hfac fun δ v hv => by
    obtain ⟨v', h1, h2⟩ := hanti δ v hv
    exact ⟨v', h1, by rw [← hφ, ← hφ, h2]⟩
  -- a small angle
  obtain ⟨δ, hδ1, hδ0, hδ2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have hδ1' : Crit (Xi cs χ ω k) (φ δ) := by
    have e : φ δ = fun v => Real.cos (δ * s v) • pt χ k F v + Real.sin (δ * s v) • rot (Real.pi / 2) (pt χ k F v) := funext (hφ δ)
    rw [e]; exact hδ1
  refine ⟨_, φ δ, hδ1'.boundary, fun g => ⟨sym_im hω hM hk le2 (hact δ) g, hact δ g⟩, ?_⟩
  rintro ⟨Θ, hΘ⟩
  -- the map `rot (-δ) Θ` keeps the real part of the orbit of `ω_i`, so the whole real part
  let G : VC B →ₗ[ℝ] VC B := (rot (-δ)).comp (Θ : VC B →ₗ[ℝ] VC B)
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ2
  have hG : ∀ x : B →₀ ℝ, (G (x, 0)).2 = 0 := by
    let K : Submodule ℝ (B →₀ ℝ) := LinearMap.ker ((LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ)).comp (G.comp (LinearMap.inl ℝ (B →₀ ℝ) (B →₀ ℝ))))
    have hK : K = ⊤ := by
      rw [eq_top_iff, ← orbit_span cs hM hω i]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, rfl⟩
      obtain ⟨v, hv, h1⟩ := FANTIGHT.ray_bwd hω hM hk 0 g i
      have h2 : zL χ 0 (F16.CoxeterSystem.geometricRepresentation cs g (ω i)) = (F16.CoxeterSystem.geometricRepresentation cs g (ω i), 0) := by
        rw [zL_apply]; simp
      have hs1 : s v = 1 := if_pos ⟨0, g, h1⟩
      obtain ⟨t, ht, h3⟩ := hΘ v hv
      have h4 : G (xiRay χ k v) = t⁻¹ • pt χ k F v := by
        have h5 : Θ (xiRay χ k v) = t⁻¹ • φ δ v := by rw [h3, inv_smul_smul₀ ht.ne']
        show rot (-δ) (Θ (xiRay χ k v)) = _
        rw [h5, map_smul]
        show t⁻¹ • rot (-δ) (rot (δ * s v) (pt χ k F v)) = _
        rw [hs1, mul_one, ← rot_add, neg_add_cancel, rot_zero]
      have h6 : (xiRay χ k v).2 = 0 := by
        have := congrArg Prod.snd (h1.trans h2)
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      show (G (F16.CoxeterSystem.geometricRepresentation cs g (ω i), 0)).2 = 0
      rw [← h2, ← h1, map_smul, h4]
      show (2 : ℝ) • t⁻¹ • (F (xiRay χ k v))⁻¹ • (xiRay χ k v).2 = 0
      rw [h6, smul_zero, smul_zero, smul_zero]
    intro x
    have : x ∈ K := by rw [hK]; trivial
    exact this
  -- the vertex on the ray of `ω_j` is not turned
  obtain ⟨u, hu, h1⟩ := FANTIGHT.ray_bwd hω hM hk 0 1 j
  have h2 : (2 : ℝ) • xiRay χ k u = (ω j, 0) := by
    rw [h1, zL_apply, F16.Glue.geometricRepresentation_one_apply]; simp
  have hs0 : s u = 0 := if_neg (not_onRay hω hM hk hij hstar h2)
  obtain ⟨t, ht, h3⟩ := hΘ u hu
  have h4 : G (ω j, 0) = (t⁻¹ * (F (xiRay χ k u))⁻¹) • rot (-δ) ((ω j, 0) : VC B) := by
    have h5 : Θ (xiRay χ k u) = t⁻¹ • φ δ u := by rw [h3, inv_smul_smul₀ ht.ne']
    have h6 : φ δ u = (F (xiRay χ k u))⁻¹ • xiRay χ k u := by
      show rot (δ * s u) (pt χ k F u) = _
      rw [hs0, mul_zero, rot_zero]; rfl
    rw [← h2, map_smul, map_smul]
    show (2 : ℝ) • rot (-δ) (Θ (xiRay χ k u)) = _
    rw [h5, h6, map_smul, map_smul]
    module
  have h5 := hG (ω j)
  rw [h4, rot_real] at h5
  have h6 : (t⁻¹ * (F (xiRay χ k u))⁻¹) • Real.sin (-δ) • ω j = 0 := h5
  have h7 := (smul_eq_zero.1 h6).resolve_left (mul_pos (inv_pos.2 ht) (inv_pos.2 (hp u hu))).ne'
  have h8 := (smul_eq_zero.1 h7).resolve_right (omega_ne0 hω j)
  rw [Real.sin_neg] at h8
  linarith

end SYMPOLYEQ
