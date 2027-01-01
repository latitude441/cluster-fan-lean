/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base079.Basic
public import Library.Base079.Rays
public import Library.Base079.SepFun
public import Library.Base079.Facets
public import Library.Base079.FacetDet
public import Library.Base079.Indep
public import Library.Base079.SepMinus
public import Library.Base079.SepPlus
public import Library.Base079.U3Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F79

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY ClusterSpans)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiRay_eq_rayOf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v : XiVtx B) : xiRay χ k v = rayOf (xiAngle χ k v) v.vtx.pt := by
  exact F79.Rays.xiRay_eq_rayOf χ k v

/-- `act` keeps the root; `σ(g)` is linear. -/
theorem xiRay_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (g : W) (h : Bool) (v : CPFVtx B) :
    xiRay χ k ⟨h, act cs g v⟩ =
      LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs g) (CoxeterSystem.geometricRepresentation cs g)
        (xiRay χ k ⟨h, v⟩) := by
  exact F79.Rays.xiRay_act cs χ k g h v

/-- `levIdx ≤ h + 1
< 2(h+2)`, so the `ZMod` value is the level. -/
theorem xiAngle_of_isDecoration (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (h : Bool) (v : CPFVtx B)
    (hv : v.root ∈ aPos cs) :
    xiAngle χ k ⟨h, v⟩ = Real.pi * ((levIdx χ v.root : ℝ) + (if h then 1 else 0)) / ((χ.order : ℝ) + 2) := by
  exact F79.Rays.xiAngle_of_isDecoration cs hM χ k hk h v hv

/--
Proof: `r = u⁻¹ u'`.  No named hypothesis. -/
theorem mem_facets_xi_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c : Finset (XiVtx B)) :
    c ∈ facets (Xi cs χ ω k) ↔ ∃ C C' : Finset (B →₀ ℝ), IsCluster χ C ∧ IsCluster χ C' ∧ ∃ u r : W,
      SheetAdj cs χ ω k C C' r ∧
        c = C.image (fun a => (⟨false, ⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩⟩ : XiVtx B)) ∪
          C'.image (fun b => (⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs (u * r) (xv χ b)⟩⟩ : XiVtx B)) := by
  exact F79.Facets.mem_facets_xi_iff cs χ ω k c

/-- for a sheet `r` of two
clusters enumerated by `B` (`a`, `a'`), in the doubled label basis `x_C ⊕ x_C` (`b i = x_(a i)`) the determinant of the
`2n` rays of the facet `(C, 1)+ ∪ (C', r)-` (X+ rays first, in the order of `a`; then X- rays, in the order of `a'`) is
`det(σ ∘ G(C, C'))` for the window coordinates `G`.  Proof: `b.repr` gives `Y`; -/
theorem facet_det (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (a a' : B → B →₀ ℝ) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : IsCluster χ (Finset.univ.image a)) (hC' : IsCluster χ (Finset.univ.image a')) (r : W)
    (hr : SheetAdj cs χ ω k (Finset.univ.image a) (Finset.univ.image a') r)
    (b : Module.Basis B ℝ (B →₀ ℝ)) (hb : ∀ i, b i = xv χ (a i))
    (G : Matrix B B ℝ) (hG : ∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) :
    (b.prod b).det (Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩)
        (fun j => xiRay χ k ⟨true, ⟨a' j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩)) =
      Matrix.det (Matrix.of fun i j =>
        Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j) := by
  exact F79.FacetDet.facet_det hT77 hT79 cs hM χ ω hω k hk a a' ha ha' hC hC' r hr b hb G hG

theorem sep_functional (hT79 : HX79) {κ U : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup U] [Module ℝ U]
    (e : Module.Basis κ ℝ U) (f : κ → U) (u : κ) (w : U)
    (hneg : e.det f * e.det (Function.update f u w) < 0) :
    ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (f u) = 1 ∧ (∀ v, v ≠ u → ℓ (f v) = 0) ∧ ℓ w < 0 := by
  exact F79.SepFun.sep_functional hT79 e f u w hneg

/-- the fork's Lemma O (a) and Cor.  Proof: enumerate `C`, `C'` by `B`
(`ClusterPure`); the roots `a = (1 - c) x_a` are a basis; -/
theorem xi_indep (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ) :
    ∀ c ∈ facets (Xi cs χ ω k), LinearIndependent ℝ (fun a : c => xiRay χ k (a : XiVtx B)) := by
  exact F79.Indep.xi_indep hT77 hT79 cs hM χ ω hω k hk hORG

/-- if `c'` is a second facet through the
ridge `c - {a}`, `a` an X- vertex, the coordinate functional of `c`'s rays at `a` separates.  Proof: both X+ parts are
`σ(u)(C, 1)+` (cards), so `σ(u') = σ(u)` (`x_C` spans); opposite signs; -/
theorem xi_sep_minus (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ)
    (hFZF : FlipSign χ) :
    ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, a.half = true → ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
        ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0 := by
  exact F79.SepMinus.xi_sep_minus hT77 hT79 cs hM χ ω hω k hk hORG hFZF

/--
Proof: both X- parts are `σ(u r) (C', 1)-` (cards); -/
theorem xi_sep_plus (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ)
    (hFZF : FlipSign χ) :
    ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, a.half = false → ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
        ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0 := by
  exact F79.SepPlus.xi_sep_plus hT77 hT79 cs hM χ ω hω k hk hORG hFZF

theorem xiUnfolded_rel (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ)
    (hFZF : FlipSign χ) : XiUnfolded cs χ ω k := by
  exact F79.U3Main.xiUnfolded_rel hT77 hT79 cs hM χ ω hω k hk hORG hFZF

end U3

theorem xiUnfoldedAll_rel (hORG : OrGAll) (hFZF : FlipSignAll) (hT77 : HX77) (hT79 : HX79) :
    XiUnfoldedAll := by
  exact F79.U3Main.xiUnfoldedAll_rel hORG hFZF hT77 hT79

end F79
