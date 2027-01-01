/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.Defs
public import Library.Base001.Main
public import Library.Base002.CsContract

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7.Sph

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- Auxiliary statement. -/
theorem skeletonConnected_of_homology_zero [Fintype V] (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (h0 : Subsingleton (homology Δ 0)) : SkeletonConnected Δ := by
  have hz := (F1.Bridge.bridgeFacts.vanish_iff Δ 0 hΔ).1 h0
  intro u w hu hw
  let R : V → V → Prop := fun a b => ({a, b} : Finset V) ∈ Δ
  let U : Finset V :=
    @Finset.filter V (fun x => Relation.ReflTransGen R u x) (Classical.decPred _) Finset.univ
  have hmemU : ∀ x, x ∈ U ↔ Relation.ReflTransGen R u x := by
    intro x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
  have hU : ∀ s ∈ Δ, ∀ x ∈ s, x ∈ U → s ⊆ U := by
    intro s hs x hx hxU y hy
    have hxy : ({x, y} : Finset V) ∈ Δ :=
      hΔ.2 s hs _ (Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩)
    exact (hmemU y).2 (((hmemU x).1 hxU).tail hxy)
  by_contra hne
  exact F1.Orient.no_split F1.Chain.chainFacts hz U hU hu hw
    ((hmemU u).2 Relation.ReflTransGen.refl) (fun hwU => hne ((hmemU w).1 hwU))

/-- a `ℤ`-homology `d`-sphere has dimension `d` (a face with `d + 1` vertices exists, and none has
more). -/
theorem dim_of_sphere (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) : dim Δ = d := by
  obtain ⟨F, hF, -, hFc⟩ := F1.Sphere.sphere_facet Δ d hΔ ∅ hΔ.1.1
  have hle : Δ.sup Finset.card ≤ F.card := by
    refine Finset.sup_le (fun s hs => ?_)
    have := F1.Sphere.sphere_card_le Δ d hΔ s hs
    omega
  have hge : F.card ≤ Δ.sup Finset.card := Finset.le_sup (f := Finset.card) hF
  have heq : Δ.sup Finset.card = F.card := le_antisymm hle hge
  unfold dim
  rw [heq]
  omega

/-- a `ℤ`-homology `d`-sphere is pure (all facets have `d + 1` vertices and `dim Δ = d`). -/
theorem isPure_of_sphere [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) :
    IsPure Δ := by
  intro s hs
  have hc := F2.CsContract.card_facet_of_sphere Δ d hΔ s hs
  rw [dim_of_sphere Δ d hΔ]
  omega

/-- the strong connectivity of `ℤ`-homology `d`-spheres, by induction on `n = d + 1 : ℕ`. -/
theorem stronglyConnected_aux [Fintype V] (hA : SCLinksProp V) :
    ∀ (n : ℕ) (Δ : Finset (Finset V)) (d : ℤ), d + 1 = (n : ℤ) → IsHomologySphere Δ d →
      StronglyConnected Δ := by
  intro n
  induction n with
  | zero =>
    intro Δ d hd hΔ F hF G hG
    have hFc := F2.CsContract.card_facet_of_sphere Δ d hΔ F hF
    have hGc := F2.CsContract.card_facet_of_sphere Δ d hΔ G hG
    have hF0 : F = ∅ := Finset.card_eq_zero.1 (by omega)
    have hG0 : G = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hF0 hG0
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro Δ d hd hΔ
    rcases Nat.eq_zero_or_pos n with hn | hn
    · -- `d = 0`: the facets are vertices; two distinct ones meet in the ridge `∅`.
      subst hn
      intro F hF G hG
      have hFc := F2.CsContract.card_facet_of_sphere Δ d hΔ F hF
      have hGc := F2.CsContract.card_facet_of_sphere Δ d hΔ G hG
      have hF1 : F.card = 1 := by omega
      have hG1 : G.card = 1 := by omega
      by_cases hFG : F = G
      · subst hFG
        exact Relation.ReflTransGen.refl
      · apply Relation.ReflTransGen.single
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hF1
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hG1
        have huw : u ≠ w := fun h => hFG (by rw [h])
        have hinter : ({u} : Finset V) ∩ {w} = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 huw)
        refine ⟨hF, hG, ?_, ?_⟩ <;> rw [hinter] <;> simp
    ·
      have hsk : SkeletonConnected Δ := by
        apply skeletonConnected_of_homology_zero Δ hΔ.1
        have h := (hΔ.2 ∅ hΔ.1.1 0).2 (by
          simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
          omega)
        rwa [F1.Sphere.link_empty] at h
      refine hA Δ hΔ.1 (isPure_of_sphere Δ d hΔ) hsk (fun v hv => ?_)
      refine ih (link Δ {v}) (d - (({v} : Finset V).card : ℤ)) ?_
        (F1.Sphere.sphere_link Δ d {v} hΔ hv)
      simp only [Finset.card_singleton, Nat.cast_one]
      omega

theorem isHomologySphere_stronglyConnected' [Fintype V] (hA : SCLinksProp V) (Δ : Finset (Finset V)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) : IsPure Δ ∧ StronglyConnected Δ := by
  refine ⟨isPure_of_sphere Δ d hΔ, ?_⟩
  have hd : 0 ≤ d + 1 := by
    have h := F1.Sphere.sphere_card_le Δ d hΔ ∅ hΔ.1.1
    simp only [Finset.card_empty, Nat.cast_zero] at h
    exact h
  exact stronglyConnected_aux hA (d + 1).toNat Δ d (Int.toNat_of_nonneg hd).symm hΔ

end F7.Sph
