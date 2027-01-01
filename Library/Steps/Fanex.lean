/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fancount
public import Library.Steps.P6dihgen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANEX

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- Rank two. Let `W` be of type `I_2(m)`, `m ≥ 3`, with any colouring. (1) `W` has `2m` elements, `h = m`, there are `m + 2` labels (almost positive roots),
and the orbit of each fundamental weight has `m` elements. (2) The complex `CPF(W)` has `m(m+2)` vertices and `2m(m+2)` edges. (3) The doubled cluster fan `Xi`
has `2m(m+2)` rays, `2m(m+2)(m+3)` cones of dimension two, `4m(m+2)^2` cones of dimension three and `2m(m+2)^2` cones of dimension four (`faces X d` is the set
of the faces of `X` with `d + 1` vertices).

Source. Example 13.2 of "Cluster parking functions and the doubled cluster fan": the numbers.

Hand proof. The dihedral group has `2m` elements and `m` reflections, and the product of the two simple reflections has the order `m`. So `h = m` and there are `m + 2` labels: `m` positive roots and two negative simple roots. The stabiliser of
a fundamental weight has two elements, so its orbit has `m` elements. A vertex of the complex of the parking functions is a label with an element of the orbit of its weight, so there are `m(m+2)` vertices. There are `m + 2` clusters, each with two
labels, and an edge is a cluster with an element of `W`, so there are `2m(m+2)` edges.
The doubled complex has two copies of the vertices, `2m(m+2)`, and its maximal cones are counted by the order of `W` times the square of the number of the clusters, `2m(m+2)^2`. Each cone of dimension three is in exactly two maximal cones, and each
maximal cone has four walls, so there are `4m(m+2)^2` cones of dimension three. The complex has the homology of a sphere of dimension three, so the Euler number is zero, and this gives `2m(m+2)(m+3)` cones of dimension two.

Fidelity. The same numbers for every `m >= 3`, for both colourings. The sentence that the complex triangulates the sphere is `L90SPH.UPSTAIRS`. The library index of the diagram is `m - 2`. -/
def RANK2 : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (ω : Fin 2 → Fin 2 →₀ ℝ), IsFundamentalWeights (CoxeterMatrix.I (m - 2)) ω → ∀ k, IsDecoration cs χ k →
      (Nat.card W = 2 * m ∧ χ.order = m ∧ (aPos cs).card = m + 2 ∧ ∀ i, {y | ∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (ω i)}.ncard = m) ∧
      ((faces (cpf cs χ) 0).card = m * (m + 2) ∧ (faces (cpf cs χ) 1).card = 2 * m * (m + 2)) ∧
      (faces (Xi cs χ ω k) 0).card = 2 * m * (m + 2) ∧ (faces (Xi cs χ ω k) 1).card = 2 * m * (m + 2) * (m + 3) ∧
      (faces (Xi cs χ ω k) 2).card = 4 * m * (m + 2) ^ 2 ∧ (faces (Xi cs χ ω k) 3).card = 2 * m * (m + 2) ^ 2

/-- Type `A_2 = I_2(3)`: the fan has `30` rays, `180` cones of dimension two, `300` cones of dimension three and `150` cones of dimension four.

Source. Example 13.2 of "Cluster parking functions and the doubled cluster fan", the last sentence.

Hand proof. This is `FANEX.RANK2` for `m = 3`: `2*3*5 = 30`, `2*3*5*6 = 180`, `4*3*25 = 300`, `2*3*25 = 150`.

Fidelity. The same numbers; the paper lists them as 30 vertices, 150 tetrahedra, 300 triangles and 180 edges. The group is given as the dihedral type with `m = 3`. -/
def TYPEA2 : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs)
    (ω : Fin 2 → Fin 2 →₀ ℝ), IsFundamentalWeights (CoxeterMatrix.I 1) ω → ∀ k, IsDecoration cs χ k →
      (faces (Xi cs χ ω k) 0).card = 30 ∧ (faces (Xi cs χ ω k) 1).card = 180 ∧ (faces (Xi cs χ ω k) 2).card = 300 ∧ (faces (Xi cs χ ω k) 3).card = 150

/-- Rank one (type `A_1`), with any colouring: `W` has two elements, `h = 2`, there are two labels, and each of them is a cluster (there are two clusters). The fan
has eight rays and eight cones of dimension two.

Source. Example 13.1 of "Cluster parking functions and the doubled cluster fan"; Example 2.29 of "Convex polytopes and cluster stability spaces from doubled cluster fans".

Hand proof. The group has the elements 1 and `s`, so the Coxeter element is `s` and `h = 2`. The roots are `alpha` and `-alpha`, and both are labels. A cluster has one element, so the clusters are the two sets with one label. The number of
the maximal cones is the order of `W` times the square of the number of the clusters, `2 * 4 = 8`. Each maximal cone has two rays, and each ray is in two maximal cones, so there are also eight rays.

Fidelity. The numbers of the printed example. The description of the rays by powers of `zeta` and the matrices of the example are not in this statement. -/
def RANK1 : Prop :=
  ∀ (M : CoxeterMatrix (Fin 1)) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : Fin 1 → Fin 1 →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      (Nat.card W = 2 ∧ χ.order = 2 ∧ (aPos cs).card = 2 ∧ ∀ C : Finset (Fin 1 →₀ ℝ), IsCluster χ C ↔ ∃ a ∈ aPos cs, C = {a}) ∧
      (faces (Xi cs χ ω k) 0).card = 8 ∧ (faces (Xi cs χ ω k) 1).card = 8

/-- the face numbers of the examples. -/
def UNIT_FANEX : Prop := RANK2 ∧ TYPEA2 ∧ RANK1

end FANEX

namespace FANEX

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Euler
variable {V : Type} [LinearOrder V] {Δ : Finset (Finset V)}

theorem bd_sq (hΔ : IsComplex Δ) (n : ℤ) : bdMatrix Δ n (n - 1) * bdMatrix Δ (n + 1) n = 0 := by
  ext ⟨r, hr⟩ ⟨s, hs⟩
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hs' := Finset.mem_filter.1 hs
  have hstep : ∀ v ∈ s, s.erase v ∈ faces Δ n := fun v hv => Finset.mem_filter.2 ⟨hΔ.2 _ hs'.1 _ (Finset.erase_subset _ _), by
    have := Finset.card_erase_add_one hv
    have h2 := hs'.2
    omega⟩
  have h1 : ∀ v ∈ s, (∑ t : faces Δ n, (∑ w ∈ (t : Finset V), if (t : Finset V).erase w = r then sign (t : Finset V) w else 0) * (if s.erase v = (t : Finset V) then sign s v else 0)) =
      ∑ w ∈ s.erase v, (if (s.erase v).erase w = r then sign (s.erase v) w else 0) * sign s v := by
    intro v hv
    rw [Finset.sum_eq_single ⟨s.erase v, hstep v hv⟩]
    · rw [ite_eq_left rfl, Finset.sum_mul]
    · intro t _ hne
      rw [ite_eq_right (fun h => hne (Subtype.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc _ = ∑ t : faces Δ n, ∑ v ∈ s, (∑ w ∈ (t : Finset V), if (t : Finset V).erase w = r then sign (t : Finset V) w else 0) * (if s.erase v = (t : Finset V) then sign s v else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [bdMatrix]
        rw [Finset.mul_sum]
    _ = ∑ v ∈ s, ∑ w ∈ s.erase v, (if (s.erase v).erase w = r then sign (s.erase v) w else 0) * sign s v := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl h1
    _ = 0 := by
        refine F1.Chain.sum_erase_antisymm s _ fun v hv w hw hvw => ?_
        rw [Finset.erase_right_comm]
        split_ifs
        · have := F1.Chain.sign_erase_swap s v w hv hw hvw
          linarith
        · simp

/-- the rank of the boundary map out of the dimension `n` -/
noncomputable def rk (Δ : Finset (Finset V)) (n : ℤ) : ℕ := Module.finrank ℤ (LinearMap.range (bd Δ n (n - 1)))

theorem rk_step (hΔ : IsComplex Δ) (n : ℤ) : (faces Δ n).card = rk Δ n + (Module.finrank ℤ (homology Δ n) + rk Δ (n + 1)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (bd Δ n (n - 1))
  have h2 : Module.finrank ℤ (Chains Δ n) = (faces Δ n).card := by rw [Module.finrank_pi, Fintype.card_coe]
  have h3 := Submodule.finrank_quotient_add_finrank ((LinearMap.range (bd Δ (n + 1) n)).comap (LinearMap.ker (bd Δ n (n - 1))).subtype)
  have hle : LinearMap.range (bd Δ (n + 1) n) ≤ LinearMap.ker (bd Δ n (n - 1)) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    unfold bd
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, bd_sq hΔ, Matrix.zero_mulVec]
  have h4 : Module.finrank ℤ ((LinearMap.range (bd Δ (n + 1) n)).comap (LinearMap.ker (bd Δ n (n - 1))).subtype) = rk Δ (n + 1) := by
    rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
    unfold rk
    rw [add_sub_cancel_right]
  rw [h4] at h3
  have h1' : rk Δ n + Module.finrank ℤ (LinearMap.ker (bd Δ n (n - 1))) = Module.finrank ℤ (Chains Δ n) := h1
  have h3' : Module.finrank ℤ (homology Δ n) + rk Δ (n + 1) = Module.finrank ℤ (LinearMap.ker (bd Δ n (n - 1))) := h3
  omega

theorem rk_zero {n : ℤ} (h : faces Δ n = ∅) : rk Δ n = 0 := by
  have h1 := LinearMap.finrank_range_le (bd Δ n (n - 1))
  have h2 : Module.finrank ℤ (Chains Δ n) = (faces Δ n).card := by rw [Module.finrank_pi, Fintype.card_coe]
  have h3 : (faces Δ n).card = 0 := by rw [h]; rfl
  unfold rk; omega

/-- the Euler relation of a homology sphere of dimension three -/
theorem euler3 (hS : IsHomologySphere Δ 3) (h4 : ∀ s ∈ Δ, s.card ≤ 4) :
    (faces Δ 1).card + (faces Δ 3).card = (faces Δ 0).card + (faces Δ 2).card := by
  have hΔ := hS.1
  have hl : link Δ ∅ = Δ := by unfold link; simp
  have hh := hS.2 ∅ hΔ.1
  rw [hl] at hh
  have h0 : ∀ n : ℤ, n ≠ 3 → Module.finrank ℤ (homology Δ n) = 0 := fun n hn => by
    have := (hh n).2 (by simpa using hn)
    exact Module.finrank_zero_of_subsingleton
  have h3 : Module.finrank ℤ (homology Δ 3) = 1 := by
    obtain ⟨e⟩ := (hh 3).1 (by simp)
    rw [e.finrank_eq, Module.finrank_self]
  have e4 : rk Δ 4 = 0 := rk_zero (Finset.filter_eq_empty_iff.2 fun s hs h => by have := h4 s hs; omega)
  have em : rk Δ (-1) = 0 := by
    unfold rk
    have h5 : faces Δ (-1 - 1) = ∅ := Finset.filter_eq_empty_iff.2 fun s hs h => by omega
    have h6 := Submodule.finrank_le (LinearMap.range (bd Δ (-1) (-1 - 1)))
    have h7 : Module.finrank ℤ (Chains Δ (-1 - 1)) = (faces Δ (-1 - 1)).card := by rw [Module.finrank_pi, Fintype.card_coe]
    have h8 : (faces Δ (-1 - 1)).card = 0 := by rw [h5]; rfl
    omega
  have fm : (faces Δ (-1)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨∅, Finset.ext fun s => ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · intro h; have := (Finset.mem_filter.1 h).2; exact Finset.card_eq_zero.1 (by omega)
    · rintro rfl; exact Finset.mem_filter.2 ⟨hΔ.1, by simp⟩
  have s3 := rk_step hΔ 3
  have s2 := rk_step hΔ 2
  have s1 := rk_step hΔ 1
  have s0 := rk_step hΔ 0
  have sm := rk_step hΔ (-1)
  rw [h3] at s3
  rw [h0 _ (by norm_num)] at s2 s1 s0 sm
  norm_num at s3 s2 s1 s0 sm
  omega

/-- the count of the ridges of a closed complex -/
theorem ridge_count {N : ℕ} (hpure : ∀ c ∈ facets Δ, c.card = N + 1) (hcov : ∀ t ∈ Δ, ∃ c ∈ facets Δ, t ⊆ c) (hΔ : IsComplex Δ)
    (hcl : ∀ c ∈ facets Δ, ∀ a ∈ c, ∃! c', c' ∈ facets Δ ∧ c' ≠ c ∧ c.erase a ⊆ c') :
    (N + 1) * (facets Δ).card = 2 * (Δ.filter fun t => t.card = N).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := facets Δ) (t := Δ.filter fun t => t.card = N) (fun c t => t ⊆ c)
  rw [Finset.sum_congr rfl (g := fun _ => N + 1), Finset.sum_const, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const] at h
  · simp only [smul_eq_mul] at h; linarith
  · intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    obtain ⟨c, hc, htc⟩ := hcov t ht1
    obtain ⟨a, ha, hat⟩ : ∃ a ∈ c, a ∉ t := by
      by_contra hn
      push_neg at hn
      have := Finset.card_le_card (show c ⊆ t from hn)
      rw [hpure c hc] at this; omega
    have hte : t = c.erase a := Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨htc, hat⟩) (by rw [Finset.card_erase_of_mem ha, hpure c hc]; omega)
    obtain ⟨c', ⟨h1, h2, h3⟩, h4⟩ := hcl c hc a ha
    rw [Finset.card_eq_two]
    refine ⟨c, c', h2.symm, Finset.ext fun x => ?_⟩
    rw [Finset.mem_bipartiteBelow, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hx2⟩
      by_cases hxc : x = c
      · exact Or.inl hxc
      · exact Or.inr (h4 x ⟨hx, hxc, hte ▸ hx2⟩)
    · rintro (rfl | rfl)
      · exact ⟨hc, htc⟩
      · exact ⟨h1, hte ▸ h3⟩
  · intro c hc
    have : Finset.bipartiteAbove (fun c t => t ⊆ c) (Δ.filter fun t => t.card = N) c = c.powersetCard N := by
      ext t
      rw [Finset.mem_bipartiteAbove, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hΔ.2 c (Finset.mem_filter.1 hc).1 t h.1, h.2⟩, h.1⟩⟩
    rw [this, Finset.card_powersetCard, hpure c hc, Nat.choose_succ_self_right]

end Euler

/-- a map with all fibres of two elements -/
theorem two_to_one {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (f : α → β) (S : Finset β) (hS : ∀ y, y ∈ S ↔ ∃ x, f x = y)
    (σ : α → α) (hσ : ∀ x, σ x ≠ x) (hf : ∀ x x', f x' = f x ↔ x' = x ∨ x' = σ x) : Fintype.card α = 2 * S.card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α)) (t := S) (f := f) (fun x _ => (hS _).2 ⟨x, rfl⟩)
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
  intro y hy
  obtain ⟨x, rfl⟩ := (hS y).1 hy
  rw [Finset.card_eq_two]
  refine ⟨x, σ x, (hσ x).symm, Finset.ext fun x' => ?_⟩
  simp [hf]

section Shared
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- each face of the doubled complex is in a facet -/
theorem cover (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : ∀ t ∈ Xi cs χ ω k, ∃ c ∈ facets (Xi cs χ ω k), t ⊆ c := fun t ht => by
  rw [F76.XiBase.facets_xi]
  unfold Xi at ht
  obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 ht
  exact ⟨c, hc, Finset.mem_powerset.1 htc⟩

theorem top_faces {V : Type} [LinearOrder V] {Δ : Finset (Finset V)} {N : ℕ} (hpure : ∀ c ∈ facets Δ, c.card = N + 1) (hcov : ∀ t ∈ Δ, ∃ c ∈ facets Δ, t ⊆ c) :
    faces Δ N = facets Δ := by
  ext s
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨c, hc, hsc⟩ := hcov s h1
    rw [Finset.eq_of_subset_of_card_le hsc (by rw [hpure c hc]; omega)]; exact hc
  · intro h
    have := hpure s h
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h).1, by omega⟩

/-- each ridge of the doubled complex is in two facets -/
theorem closed (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, ∃! c', c' ∈ facets (Xi cs χ ω k) ∧ c' ≠ c ∧ c.erase a ⊆ c' := by
  refine F78.ClosedGlue.xiClosed_glue cs hM χ ω hω k hk fun C C' hC hC' => ?_
  obtain ⟨r, hr⟩ := ROTCM.u1e B W _ cs hM χ ω hω k hk C C' hC hC'
  refine ⟨r, hr, fun r' hr' => ?_⟩
  have hspan : HXT60.ClusterSpans χ := fun C hC => by
    have hg := (F76.OneSheet.isCluster_iff cs χ C).mp hC
    have hs := F76.OneSheet.span_xv_eq_top cs χ C hg.1 hg.2
    rwa [show Set.range (fun a : C => xv χ (a : B →₀ ℝ)) = xv χ '' (C : Set (B →₀ ℝ)) from by rw [Set.image_eq_range]; rfl] at hs
  exact HXT60.sheet_unique cs χ ω hω k hspan C C' hC hC' r' r hr' hr

end Shared

theorem rank2 : RANK2 := by
  classical
  intro m hm W _ _ cs χ ω hω k hk
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨F⟩ := P6DIHBR.exists_frame hm cs χ
  have hM : IsIrreducible (CoxeterMatrix.I (m - 2)) := P6DIHBR.irr F
  have hW := P6DIHBR.card_W F
  have hord := P6DIHBR.order_eq' F
  have : NeZero (m + 2) := ⟨by omega⟩
  have hlab : (aPos cs).card = m + 2 := by
    have : aPos cs = Finset.univ.image F.L := by
      ext a
      rw [Finset.mem_image]
      exact ⟨fun h => let ⟨x, hx⟩ := F.surj a h; ⟨x, Finset.mem_univ _, hx⟩, fun ⟨x, _, hx⟩ => hx ▸ F.mem x⟩
    rw [this, Finset.card_image_of_injective _ F.inj, Finset.card_univ, ZMod.card]
  have hlpt : ∀ x, P6DIHBR.v F x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (F.L x)) := fun x => rfl
  have htr : ∀ x (u u' : W), F16.CoxeterSystem.geometricRepresentation cs u' (P6DIHBR.v F x) = F16.CoxeterSystem.geometricRepresentation cs u (P6DIHBR.v F x) ↔
      u' = u ∨ u' = u * P6DIHBR.tr F x := by
    intro x u u'
    have h := P6DIHBR.tr_fix F x (u⁻¹ * u')
    rw [F16.Glue.geometricRepresentation_mul_apply, inv_mul_eq_one, inv_mul_eq_iff_eq_mul] at h
    rw [eq_comm (a := u') (b := u), ← h]
    constructor
    · intro e; rw [e, F16.Glue.geometricRepresentation_inv_apply_apply]
    · intro e
      have := congrArg (F16.CoxeterSystem.geometricRepresentation cs u) e
      rwa [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, one_mul] at this
  have htr1 : ∀ x (u : W), u * P6DIHBR.tr F x ≠ u := fun x u h => by
    have h1 : P6DIHBR.tr F x = 1 := mul_eq_left.1 h
    have h2 := (P6DIHBR.tr_refl F x)
    rw [h1] at h2
    have h3 := h2.odd_length
    rw [cs.length_one] at h3
    exact absurd h3 (by decide)
  have horb : ∀ i, {y | ∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (ω i)}.ncard = m := by
    intro i
    obtain ⟨x, hx⟩ : ∃ x, (2 : ℝ) • P6DIHBR.v F x = ω i := by
      have hinj : ∀ j, χ.colour j = χ.colour i → j = i := by
        intro j hj
        have hwb : F.w ≠ F.b := fun h => by have h1 := F.hw; have h2 := F.hb; rw [h, h2] at h1; exact absurd h1 (by decide)
        have key : ∀ i : Fin 2, i = F.w ∨ i = F.b := by
          intro i; revert hwb; generalize F.w = w; generalize F.b = b; revert i w b; decide
        rcases key i with rfl | rfl <;> rcases key j with rfl | rfl
        · rfl
        · rw [F.hw, F.hb] at hj; exact absurd hj (by decide)
        · rw [F.hw, F.hb] at hj; exact absurd hj (by decide)
        · rfl
      cases hc : χ.colour i
      · refine ⟨0, ?_⟩
        have : F.w = i := hinj _ (by rw [F.hw, hc])
        rw [hlpt, F.zero, this, HXT42.xv_neg_simpleRoot_white cs χ hω hc, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
          F16.Glue.geometricRepresentation_one_apply, smul_smul]
        norm_num
      · refine ⟨1, ?_⟩
        have : F.b = i := hinj _ (by rw [F.hb, hc])
        rw [hlpt, F.one, this, HXT42.xv_simpleRoot_black cs χ hω hc, map_smul, HXT71.prod_omega cs χ hω false (by rw [hc]; decide), smul_smul]
        norm_num
    have hset : {y | ∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (ω i)} =
        ((Finset.univ.image fun g : W => F16.CoxeterSystem.geometricRepresentation cs g (ω i) : Finset (Fin 2 →₀ ℝ)) : Set (Fin 2 →₀ ℝ)) := by
      ext y; simp [eq_comm]
    rw [hset, Set.ncard_coe_finset]
    have := two_to_one (fun g : W => F16.CoxeterSystem.geometricRepresentation cs g (ω i)) (Finset.univ.image fun g : W => F16.CoxeterSystem.geometricRepresentation cs g (ω i))
      (fun y => by simp) (fun g => g * P6DIHBR.tr F x) (fun g => htr1 x g) (fun g g' => by
        rw [← hx, map_smul, map_smul, ← htr x g g']
        exact ⟨fun h => smul_right_injective _ (two_ne_zero) h, fun h => by rw [h]⟩)
    rw [← Nat.card_eq_fintype_card, hW] at this
    omega
  have hE := P6DIHFIN.card_facets F
  -- the vertices of the parking complex
  have hvc : (verts (cpf cs χ)).card = m * (m + 2) := by
    have := two_to_one (fun p : ZMod (m + 2) × W => (⟨F.L p.1, F16.CoxeterSystem.geometricRepresentation cs p.2 (P6DIHBR.v F p.1)⟩ : CPFVtx (Fin 2))) (verts (cpf cs χ))
      (fun y => by
        rw [F44.Vert.mem_verts_cpf]
        constructor
        · rintro ⟨h1, u, h2⟩
          obtain ⟨x, hx⟩ := F.surj _ h1
          refine ⟨(x, u * (χ.prod false)⁻¹), ?_⟩
          simp only
          rw [hlpt, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply, hx, ← h2]
        · rintro ⟨p, rfl⟩
          exact ⟨F.mem _, p.2 * χ.prod false, by simp only; rw [hlpt, F16.Glue.geometricRepresentation_mul_apply]⟩)
      (fun p => (p.1, p.2 * P6DIHBR.tr F p.1)) (fun p h => htr1 _ _ (congrArg Prod.snd h)) (fun p p' => by
        constructor
        · intro h
          have h1 := F.inj (congrArg CPFVtx.root h)
          have h2 := congrArg CPFVtx.pt h
          simp only at h1 h2
          obtain ⟨x, u⟩ := p; obtain ⟨x', u'⟩ := p'
          simp only at h1 h2
          subst h1
          rcases (htr _ u u').1 h2 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · rfl
          · simp only
            rw [(htr p.1 p.2 _).2 (Or.inr rfl)])
    rw [Fintype.card_prod, ZMod.card, ← Nat.card_eq_fintype_card (α := W), hW] at this
    nlinarith
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 (Fin 2) W _ cs hM χ ω hω k hk
  have hfc : ∀ {V : Type} [LinearOrder V] (X : Finset (Finset V)), IsComplex X → (faces X 0).card = (verts X).card := by
    intro V _ X hX
    refine (Finset.card_bij (fun v _ => ({v} : Finset V)) (fun v hv => ?_) (fun v _ v' _ h => Finset.singleton_injective h) fun s hs => ?_).symm
    · exact Finset.mem_filter.2 ⟨(F18.JoinApi.mem_verts_iff X v).1 hv, by simp⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 by omega)
      exact ⟨v, (F18.JoinApi.mem_verts_iff X v).2 h1, rfl⟩
  have hcC : IsComplex (cpf cs χ) := F16.CpfApi.cpf_isComplex cs χ
  have hv0 : (verts (Xi cs χ ω k)).card = 2 * (verts (cpf cs χ)).card := by
    have hunit := (FANCOUNT.unitProof_FANCOUNT (Fin 2) W _ cs hM χ).2 ω hω k hk
    have : verts (Xi cs χ ω k) = ((Finset.univ : Finset Bool) ×ˢ verts (cpf cs χ)).image fun p => (⟨p.1, p.2⟩ : XiVtx (Fin 2)) := by
      ext v
      rw [F18.JoinApi.mem_verts_iff, Finset.mem_image]
      constructor
      · intro h
        exact ⟨(v.half, v.vtx), Finset.mem_product.2 ⟨Finset.mem_univ _, F74.Def.mem_verts_of_mem_Xi cs χ ω k h (Finset.mem_singleton_self v)⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact hunit.2.2.2.1.1 p.1 p.2 (Finset.mem_product.1 hp).2
    rw [this, Finset.card_image_of_injective _ (fun p q h => Prod.ext (XiVtx.mk.inj h).1 (XiVtx.mk.inj h).2), Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have hcat : FANCOUNT.Cat χ = m + 2 := by
    rw [← P6DIHFIN.card_clusters F]
    unfold FANCOUNT.Cat
    rw [← Nat.card_eq_finsetCard (P6V.clusters χ)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun C => ?_)
    rw [F76.OneSheet.isCluster_iff, HXP6S4CAux.cluster_iff_top_face]
  have hunit := (FANCOUNT.unitProof_FANCOUNT (Fin 2) W _ cs hM χ).2 ω hω k hk
  have hpure : ∀ c ∈ facets (Xi cs χ ω k), c.card = 3 + 1 := fun c hc => by rw [hunit.2.1.1 c hc]; rfl
  have hcov := cover cs χ ω k
  have h4 : ∀ s ∈ Xi cs χ ω k, s.card ≤ 4 := fun s hs => by
    obtain ⟨c, hc, hsc⟩ := hcov s hs
    have := Finset.card_le_card hsc
    rwa [hpure c hc] at this
  have hf3 : faces (Xi cs χ ω k) 3 = facets (Xi cs χ ω k) := top_faces (N := 3) hpure hcov
  have hF3 : (facets (Xi cs χ ω k)).card = 2 * m * (m + 2) ^ 2 := by rw [hunit.2.1.2, hW, hcat]
  have hcl := closed cs χ hM hω k hk
  have hr := ridge_count (N := 3) hpure hcov hF.1 hcl
  have hf2 : faces (Xi cs χ ω k) 2 = (Xi cs χ ω k).filter fun t => t.card = 3 := by
    refine Finset.filter_congr fun s _ => ?_
    omega
  have hS : IsHomologySphere (Xi cs χ ω k) 3 := by
    have h := F75.fanSphere ((Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)) (XiVtx (Fin 2)) ⊤ (xiRay χ k) (Xi cs χ ω k) hF
    have e : ((Module.finrank ℝ (⊤ : Submodule ℝ ((Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ))) : ℤ) - 1) = 3 := by
      rw [finrank_top, Module.finrank_prod, Module.finrank_finsupp_self, Fintype.card_fin]; norm_num
    rw [e] at h; exact h
  have he := euler3 hS h4
  have h0 := hfc _ hF.1
  rw [hv0, hvc] at h0
  rw [hF3, ← hf2] at hr
  rw [hf3, hF3, h0] at he
  refine ⟨⟨hW, hord, hlab, horb⟩, ⟨by rw [hfc _ hcC, hvc], hE⟩, by rw [h0]; ring, ?_, ?_, by rw [hf3, hF3]⟩
  · nlinarith
  · nlinarith

theorem rank1 : RANK1 := by
  classical
  intro M W _ _ cs χ ω hω k hk
  have hM : IsIrreducible M := by
    refine ⟨⟨0⟩, ?_⟩
    haveI : Subsingleton (Fin 1) := inferInstance
    exact { preconnected := fun u v => by rw [Subsingleton.elim u v], nonempty := ⟨0⟩ }
  have hs1 : cs.simple 0 ≠ 1 := fun h => by
    have := cs.length_simple 0
    rw [h, cs.length_one] at this; exact absurd this (by decide)
  have hW2 : ∀ g : W, g = 1 ∨ g = cs.simple 0 := by
    intro g
    refine cs.simple_induction_left (p := fun g => g = 1 ∨ g = cs.simple 0) g (Or.inl rfl) ?_
    intro w i hw
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rcases hw with rfl | rfl
    · exact Or.inr (mul_one _)
    · exact Or.inl (cs.simple_mul_simple_self 0)
  have hW : Nat.card W = 2 := by
    have : Fintype W := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_two]
    exact ⟨1, cs.simple 0, hs1.symm, Finset.ext fun g => by simp [hW2 g]⟩
  have hord : χ.order = 2 := by
    have h1 := SGINST.two_le_order cs χ hM
    have h2 : χ.order ∣ Nat.card W := orderOf_dvd_natCard _
    rw [hW] at h2
    exact le_antisymm (Nat.le_of_dvd two_pos h2) h1
  have hαs : F16.CoxeterSystem.geometricRepresentation cs (cs.simple 0) (simpleRoot 0) = -simpleRoot 0 := by
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self]; module
  have hne : (simpleRoot 0 : Fin 1 →₀ ℝ) ≠ -simpleRoot 0 := fun h => by
    have := DFunLike.congr_fun h 0
    simp only [simpleRoot, Finsupp.single_eq_same, Finsupp.neg_apply] at this
    linarith
  have hap : aPos cs = {simpleRoot 0, -simpleRoot 0} := by
    ext a
    rw [F16.CpfApi.mem_aPos, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨i, h⟩)
      · obtain ⟨⟨w, i, h2⟩, -⟩ := h
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rcases hW2 w with rfl | rfl
        · rw [F16.Glue.geometricRepresentation_one_apply] at h2; exact Or.inl h2.symm
        · rw [hαs] at h2; exact Or.inr h2.symm
      · have hi : i = 0 := Subsingleton.elim _ _
        subst hi; exact Or.inr h
    · rintro (rfl | rfl)
      · exact Or.inl (F26.Glue.simpleRoot_mem_positiveRoots cs 0)
      · exact Or.inr ⟨0, rfl⟩
  have hapc : (aPos cs).card = 2 := by rw [hap]; exact Finset.card_pair hne
  have hclu : ∀ C : Finset (Fin 1 →₀ ℝ), IsCluster χ C ↔ ∃ a ∈ aPos cs, C = {a} := by
    intro C
    rw [F76.OneSheet.isCluster_iff, F16.CpfApi.mem_gammaC_iff, Fintype.card_fin, Finset.card_eq_one]
    constructor
    · rintro ⟨⟨h1, -⟩, a, rfl⟩
      exact ⟨a, h1 (Finset.mem_singleton_self a), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨Finset.singleton_subset_iff.2 ha, fun x hx y hy h => ?_⟩, a, rfl⟩
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) h
  have hcat : FANCOUNT.Cat χ = 2 := by
    unfold FANCOUNT.Cat
    rw [← hapc, ← Nat.card_eq_finsetCard (aPos cs)]
    refine (Nat.card_congr (Equiv.ofBijective (fun a : aPos cs => (⟨{(a : Fin 1 →₀ ℝ)}, (hclu _).2 ⟨a, a.2, rfl⟩⟩ : {C : Finset (Fin 1 →₀ ℝ) // IsCluster χ C})) ⟨?_, ?_⟩)).symm
    · intro a b h
      exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
    · rintro ⟨C, hC⟩
      obtain ⟨a, ha, rfl⟩ := (hclu C).1 hC
      exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨hF, ⟨hp, hc⟩, -⟩ := (FANCOUNT.unitProof_FANCOUNT (Fin 1) W M cs hM χ).2 ω hω k hk
  rw [hW, hcat] at hc
  have hpure : ∀ c ∈ facets (Xi cs χ ω k), c.card = 1 + 1 := fun c hc => by rw [hp c hc]; rfl
  have hcov := cover cs χ ω k
  have hr := ridge_count (N := 1) hpure hcov hF.1 (closed cs χ hM hω k hk)
  have hf1 : faces (Xi cs χ ω k) 1 = facets (Xi cs χ ω k) := top_faces (N := 1) hpure hcov
  have hf0 : faces (Xi cs χ ω k) 0 = (Xi cs χ ω k).filter fun t => t.card = 1 := Finset.filter_congr fun s _ => by omega
  rw [← hf0, hc] at hr
  exact ⟨⟨hW, hord, hapc, hclu⟩, by omega, by rw [hf1, hc]; norm_num⟩

theorem unitProof_FANEX : UNIT_FANEX := by
  refine ⟨rank2, fun W _ _ cs χ ω hω k hk => ?_, rank1⟩
  obtain ⟨-, -, h0, h1, h2, h3⟩ := rank2 3 le_rfl W cs χ ω hω k hk
  exact ⟨h0, h1, h2, h3⟩

end FANEX
