/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussnp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

namespace QPOINT
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO
open FUSSNP (LinearOnFan rays IsClusterFan)

section Gen
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*}

/-- The normal fan of the set `P` of linear functions is a coarsening of the fan with the rays `r a` and the ray sets `c ∈ Φ`: on each maximal cone of the fan, one `p ∈ P` has the largest value of all elements of `P`. (For a convex polytope `P` in the
dual space, of any dimension: each maximal cone of the fan lies in a normal cone of `P`.) -/
def Coarsens [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) (P : Set (U →ₗ[ℝ] ℝ)) : Prop :=
  ∀ c ∈ facets Φ, ∃ p ∈ P, coneOf r c ⊆ {z | ∀ q ∈ P, q z ≤ p z}

/-- if each convex function that is linear on the cones of a complete fan is linear, then only the points have a normal fan that coarsens the fan -/
theorem point [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ)
    (H : ∀ f : U → ℝ, LinearOnFan r Φ f → ConvexOn ℝ Set.univ f → ∃ L : U →ₗ[ℝ] ℝ, ∀ z, f z = L z) (P : Set (U →ₗ[ℝ] ℝ)) :
    Coarsens r Φ P ↔ ∃ p, P = {p} := by
  have hcov : ∀ z, ∃ c ∈ facets Φ, z ∈ coneOf r c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨f, hf, h⟩ := FUSSNP.facet_over hc
    exact ⟨f, hf, FUSSNP.cone_mono h hz⟩
  constructor
  · intro h
    have hmax : ∀ z, ∃ p ∈ P, ∀ q ∈ P, q z ≤ p z := fun z => by
      obtain ⟨c, hc, hz⟩ := hcov z
      obtain ⟨p, hp, hs⟩ := h c hc
      exact ⟨p, hp, hs hz⟩
    choose p hp hq using hmax
    obtain ⟨L, hL⟩ := H (fun z => p z z) (fun c hc => by
      obtain ⟨f, hf, hcf⟩ := FUSSNP.facet_over hc
      obtain ⟨p', hp', hs⟩ := h f hf
      exact ⟨p', fun z hz => le_antisymm (hs (FUSSNP.cone_mono hcf hz) _ (hp z)) (hq z _ hp')⟩) ⟨convex_univ, fun x _ y _ a b ha hb _ => by
        show p (a • x + b • y) (a • x + b • y) ≤ a • p x x + b • p y y
        rw [map_add, map_smul, map_smul]
        exact add_le_add (smul_le_smul_of_nonneg_left (hq x _ (hp _)) ha) (smul_le_smul_of_nonneg_left (hq y _ (hp _)) hb)⟩
    have hall : ∀ q ∈ P, q = L := fun q hqP => by
      ext z
      have h1 : q z ≤ L z := by rw [← hL z]; exact hq z q hqP
      have h2 : q (-z) ≤ L (-z) := by rw [← hL (-z)]; exact hq (-z) q hqP
      rw [map_neg, map_neg] at h2
      linarith
    exact ⟨L, Set.eq_singleton_iff_unique_mem.2 ⟨hall _ (hp 0) ▸ hp 0, hall⟩⟩
  · rintro ⟨p, rfl⟩ c -
    exact ⟨p, rfl, fun z _ q hq => by rw [Set.mem_singleton_iff.1 hq]⟩
end Gen

section Statement
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- **Rigidity for polytopes of every dimension.** In rank at least 3 (for `m = 1` with more than 10 reflections, for `m ≥ 2` with `h > 4`), a set `P` of linear functions on `V ⊕ iV`, for example a convex polytope of any dimension in the dual space, has a normal
fan that coarsens the `m`-fold doubled cluster fan if and only if `P` is a point. -/
def UNIT_QPOINT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 3 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    (10 < Nat.card {t : W // cs.IsReflection t} → ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ P : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), Coarsens (xiRay χ k) (Xi cs χ ω k) P ↔ ∃ p, P = {p}) ∧
    (4 < χ.order → ∀ m : ℕ, 2 ≤ m → (∃! Φ, IsClusterFan cs χ m Φ) ∧ ∀ Φ, IsClusterFan cs χ m Φ →
      ∀ P : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), Coarsens (rays χ m) Φ P ↔ ∃ p, P = {p})

/-- Source. Corollary 4.11 of the geometry paper: for a rigid type no nontrivial polytope, of any dimension, has a normal fan that the fan refines.

Hand proof. Let `f(z)` be the largest value `p(z)`, `p ∈ P`. It exists for each `z`, because the maximal cones cover the space and on each of them one `p ∈ P` is the largest. So `f` is linear on each cone, and as a maximum of linear functions it is convex. By Theorem 4.1 of the geometry paper
there is a linear function `L` with `f = L`. For `q ∈ P` and each `z` we get `q(z) ≤ L(z)` and `q(-z) ≤ L(-z)`, so `q = L`. As `P` is not empty, `P = {L}`. Conversely, for a point the condition is clear.

Fidelity. The fans, their rays and their cones are those of the formal Theorem 4.1 of that paper (UNIT_FANRAD for `m = 1`, UNIT_FUSSNP for `m ≥ 2`), with the same conditions on the type. `P` is an arbitrary set of linear functions, which includes the convex polytopes of every
dimension in the dual space. `Coarsens` is the condition `IsNormalFanOf` of the library with an inclusion in place of the equality of cones. The printed statement is the implication from left to right; the converse is added. -/
theorem unitProof_QPOINT : UNIT_QPOINT := by
  intro B W _ _ M _ _ cs hM hc χ
  refine ⟨fun h10 ω hω k hk P => ?_, fun h4 m hm => ?_⟩
  · have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
    obtain ⟨⟨N, hN, -⟩, h⟩ := FANRAD.unitProof_FANRAD B W M cs hM hc h10 χ ω hω
    exact point hF (fun f hf hcv => ((h N hN).2 k hk).1 f (by rintro K ⟨c, hc, rfl⟩; exact hf c hc) hcv) P
  · obtain ⟨h1, h2⟩ := (FUSSNP.unitProof_FUSSNP B W M cs hM χ).2 m hm
    exact ⟨h1, fun Φ hΦ P => point (h2 Φ hΦ).1.1.1 ((h2 Φ hΦ).2.2 hc h4).1 P⟩
end Statement

/-- **false variant, refuted**: without the rigidity the conclusion fails; on the complete fan of the line with the rays `1` and `-1` the segment `{x, -x}` is not a point and has a normal fan that coarsens the fan -/
theorem plant : ∃ P : Set (ℝ →ₗ[ℝ] ℝ), Coarsens (fun b : Bool => if b then (1 : ℝ) else -1) {∅, {true}, {false}} P ∧ ¬ ∃ p, P = {p} := by
  refine ⟨{LinearMap.id, -LinearMap.id}, fun c hc => ?_, ?_⟩
  · have hc' := (F1.Glue.mem_facets_iff.1 hc).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl | rfl
    · refine ⟨LinearMap.id, Or.inl rfl, ?_⟩
      rintro z ⟨l, hl, rfl⟩ q _
      simp
    · refine ⟨LinearMap.id, Or.inl rfl, ?_⟩
      rintro z ⟨l, hl, rfl⟩ q hq
      have := hl true (by simp)
      rcases hq with rfl | rfl <;> simp <;> linarith
    · refine ⟨-LinearMap.id, Or.inr rfl, ?_⟩
      rintro z ⟨l, hl, rfl⟩ q hq
      have := hl false (by simp)
      rcases hq with rfl | rfl <;> simp <;> linarith
  · rintro ⟨p, hp⟩
    have h1 : LinearMap.id = p := by have : LinearMap.id ∈ ({p} : Set (ℝ →ₗ[ℝ] ℝ)) := hp ▸ Or.inl rfl
                                     exact this
    have h2 : -LinearMap.id = p := by have : -LinearMap.id ∈ ({p} : Set (ℝ →ₗ[ℝ] ℝ)) := hp ▸ Or.inr rfl
                                      exact this
    have h3 := LinearMap.congr_fun (h1.trans h2.symm) 1
    simp at h3
    linarith
end QPOINT
