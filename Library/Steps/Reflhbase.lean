/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rothty
public import Library.Steps.Rothom
public import Library.Steps.Lfold

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! # Tools: homotopy Cohen-Macaulay complexes, and the trace of one automorphism -/

namespace REFLH

open F1 F16
open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder

/-- `K` is pure of dimension `n - 1`, Cohen-Macaulay over `ℤ` and homotopy Cohen-Macaulay; and for each face `A` of `K` the link of `A` has
dimension `n - |A| - 1` and is homotopy equivalent to a wedge of `|χ~(lk A)|` spheres of this dimension. -/
def HCMW {V : Type} [LinearOrder V] (K : Finset (Finset V)) (n : ℤ) : Prop :=
  IsPure K ∧ dim K = n - 1 ∧ IsCM K ∧ REM8.IsHCM K ∧
    ∀ A ∈ K, (A.card : ℤ) ≤ n ∧ dim (link K A) = n - A.card - 1 ∧
      Nonempty (P7C55S.Realization (link K A) ≃ₕ P7C55S.SphereWedge (n - A.card - 1) (LCTRE.rchi (link K A)).natAbs)

section
variable {V V' : Type} [LinearOrder V] [LinearOrder V'] {K : Finset (Finset V)}

theorem facet_above {A : Finset V} (hA : A ∈ K) : ∃ F ∈ facets K, A ⊆ F := by
  obtain ⟨F, hF, hm⟩ := (K.filter fun s => A ⊆ s).exists_max_image Finset.card ⟨A, Finset.mem_filter.2 ⟨hA, Finset.Subset.refl _⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hF
  exact ⟨F, Finset.mem_filter.2 ⟨h1, fun t ht hFt => Finset.eq_of_subset_of_card_le hFt (hm t (Finset.mem_filter.2 ⟨ht, h2.trans hFt⟩))⟩, h2⟩

/-- a pure homotopy Cohen-Macaulay complex: all links are wedges -/
theorem hcmw_of (hp : IsPure K) (hc : IsCM K) (hh : REM8.IsHCM K) {n : ℤ} (hd : dim K = n - 1) : HCMW K n := by
  refine ⟨hp, hd, hc, hh, fun A hA => ?_⟩
  obtain ⟨F, hF, hAF⟩ := facet_above hA
  have hFK := (Finset.mem_filter.1 hF).1
  have h1 : (F.card : ℤ) = n := by have := hp F hF; omega
  have h2 := Finset.card_le_card hAF
  have h3 : ∀ t ∈ K, (t.card : ℤ) ≤ n := fun t ht => by
    have := Finset.le_sup (f := Finset.card) ht
    unfold dim at hd; omega
  have hL := ROTHTY.link_cx hh.1 hA
  have h4 : ∀ t ∈ link K A, t.card ≤ F.card - A.card := fun t ht => by
    obtain ⟨-, a, b⟩ := Finset.mem_filter.1 ht
    have := h3 _ b
    rw [Finset.card_union_of_disjoint a] at this
    push_cast at this; omega
  have h5 : ∃ t ∈ link K A, t.card = F.card - A.card :=
    ⟨F \ A, Finset.mem_filter.2 ⟨hh.1.2 F hFK _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hAF]⟩, Finset.card_sdiff_of_subset hAF⟩
  have h6 := ROTHTY.dim_of h4 h5
  have e : (((F.card - A.card : ℕ) : ℤ) - 1) = n - A.card - 1 := by rw [Nat.cast_sub h2, h1]
  have h7 := ROTHTY.wedge_of_null hL h4 h5 fun j hj f => (hh.2 A hA).2 j (by rw [h6]; omega) f
  rw [e] at h6 h7
  exact ⟨by omega, h6, h7⟩

theorem hcm_push (f : V ↪ V') (h : REM8.IsHCM K) : REM8.IsHCM (K.image (Finset.map f)) := by
  refine ⟨ROTHTY.cx_map f h.1, fun s hs => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hs
  rw [ROTHTY.link_map, ROTHTY.dimm_map]
  obtain ⟨e⟩ := ROTHTY.real_homeo f (ROTHTY.link_cx h.1 hσ)
  exact ROTHTY.conn_homeo e.symm (h.2 σ hσ)

/-- the property passes through an isomorphism -/
theorem hcm_iso {K' : Finset (Finset V')} (h : F16.SimpIso K K') (hh : REM8.IsHCM K') (hK : IsComplex K) : REM8.IsHCM K := by
  obtain ⟨e, he⟩ := (F16.Glue.simpIso_iff_F11 K K').mp h
  obtain ⟨hX, hY, h⟩ := (F11.Iso.isSimpIsoMap_iff_relabel K K' e).mp he
  have h1 := F11.Iso.push_res K hX
  have h2 := F11.Iso.push_res K' hY
  have c0 : IsComplex (F11.Iso.res K) := by
    refine ⟨(F11.Iso.mem_res K hX _).2 (by simpa using hK.1), fun s hs t ht => (F11.Iso.mem_res K hX _).2 (hK.2 _ ((F11.Iso.mem_res K hX _).1 hs) _ (Finset.map_subset_map.2 ht))⟩
  have c1 : IsComplex (F11.Iso.res K') := by
    refine ⟨(F11.Iso.mem_res K' hY _).2 (by simpa using hh.1.1), fun s hs t ht => (F11.Iso.mem_res K' hY _).2 (hh.1.2 _ ((F11.Iso.mem_res K' hY _).1 hs) _ (Finset.map_subset_map.2 ht))⟩
  have h3 : REM8.IsHCM (F11.Iso.res K') := ROTHTY.hcm_map _ c1 (by rw [← h2] at hh; exact hh)
  have h4 : (F11.Iso.res K).image (Finset.map e.toEmbedding) = F11.Iso.res K' := by
    rw [← h]
    ext t
    constructor
    · intro ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact (F4.RelPreds.mem_relabel_map e _ s).2 hs
    · intro ht
      have e1 : t = (t.map e.symm.toEmbedding).map e.toEmbedding := by ext x; simp
      rw [e1] at ht ⊢
      exact Finset.mem_image_of_mem _ ((F4.RelPreds.mem_relabel_map e _ _).1 ht)
  have h5 : REM8.IsHCM (F11.Iso.res K) := ROTHTY.hcm_map e.toEmbedding c0 (by rw [← h4] at h3; convert h3)
  rw [← h1]
  exact hcm_push _ h5

end

/-! ## The trace -/
section
open ROTCM ROTHOM
variable {V V' : Type} [LinearOrder V] [LinearOrder V'] {X : Finset (Finset V)}

/-- The trace of an automorphism `T` of a Cohen-Macaulay complex `X` on its one homology group over `ℤ` is, up to sign, the reduced Euler number of the
orbit complex of `T`. -/
theorem trace_aut (hX : IsComplex X) (hCM : IsCM X) {s : ℕ} (hd : dim X = (s : ℤ) - 1) (T : V → V) (hi : Set.InjOn T (verts X : Set V))
    (hT : ∀ t ∈ X, t.image T ∈ X) :
    (∃ φ, IndZ X ((s : ℤ) - 1) T φ) ∧ ∀ φ, IndZ X ((s : ℤ) - 1) T φ → LinearMap.trace ℤ _ φ = -((-1 : ℤ) ^ s * LCTRE.rchi (orbitC X T)) := by
  have hv : ∀ v ∈ verts X, T v ∈ verts X := fun v h => by
    have h1 := hT _ ((ROTHOM.mem_verts_iff hX).1 h)
    rw [Finset.image_singleton] at h1
    exact (ROTHOM.mem_verts_iff hX).2 h1
  let f : Vs X → Vs X := fun a => ⟨T a.1, hv _ a.2⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (hi (Finset.mem_coe.2 a.2) (Finset.mem_coe.2 b.2) (congrArg Subtype.val h))
  let γ : Equiv.Perm (Vs X) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hγ : ∀ a : Vs X, (γ a : V) = T a := fun a => rfl
  have hmap : ∀ σ ∈ Xs X, σ.map γ.toEmbedding ∈ Xs X := fun σ hσ => by
    rw [mem_Xs] at hσ ⊢
    have := hT _ hσ
    convert this using 1
    ext x; simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.subtype_apply, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨γ a, ⟨a, ha, rfl⟩, rfl⟩
  obtain ⟨⟨φQ, hφQ⟩, h2⟩ := trace_top hX hCM hd γ hmap
  obtain ⟨h4, h5⟩ := trace_ZQ hX hd T γ hγ hmap φQ hφQ
  refine ⟨h4, fun φ hφ => ?_⟩
  have h6 := (h5 φ hφ).trans (h2 φQ hφQ)
  have h7 := rchiK_abs (𝒯 := ∅) (T := T) (g := γ) (U := fun v : Vs X => ({v.1} : Finset V)) hX (Xs_isCx hX)
    (fun A => by
      rw [mem_Xs]
      have e : A.map (Function.Embedding.subtype _) = A.biUnion fun v : Vs X => ({v.1} : Finset V) := by
        ext x; simp [eq_comm]
      rw [e])
    (fun a => Finset.singleton_nonempty _)
    (fun a b v ha hb => Subtype.ext ((Finset.mem_singleton.1 ha).symm.trans (Finset.mem_singleton.1 hb)))
    (fun s hs _ v hv => ⟨⟨v, sub_verts' hX hs hv⟩, Finset.mem_singleton_self v, Finset.singleton_subset_iff.2 hv⟩)
    (fun A _ T hT => absurd hT (Set.notMem_empty T))
    (fun a => by rw [Finset.image_singleton]; rfl)
  rw [Set.empty_union, orbitS_singleton] at h7
  rw [h7] at h6
  have h8 : ((LinearMap.trace ℤ (homology X ((s : ℤ) - 1)) φ : ℤ) : ℚ) = ((-((-1 : ℤ) ^ s * LCTRE.rchi (orbitC X T)) : ℤ) : ℚ) := by
    rw [h6]; push_cast; ring
  exact_mod_cast h8

/-- the orbit complex of no map is the complex itself -/
theorem orbit_none (hX : IsComplex X) : SimpIso X (orbitS X ∅) := by
  have e : orbitS X ∅ = orbitC X id := by
    rw [← orbitS_singleton]
    exact orbitS_congr fun s _ => ⟨fun _ T hT => by rw [Set.mem_singleton_iff.1 hT, Finset.image_id], fun _ T hT => absurd hT (Set.notMem_empty T)⟩
  rw [e]; exact LFOLD.orbit_id_iso hX

end

end REFLH
