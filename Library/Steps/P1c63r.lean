/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1koszo
public import Library.Steps.P1c63p
public import Library.Steps.P1lvd
public import Library.Steps.P1topk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C63R

open F1 F16 FUSS P1OF P1KOSZ

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- The vertex set of a complex: the vertices `v` with `{v} ∈ Δ` (the union of its faces). -/
noncomputable def vtxSet {V : Type} (Δ : Finset (Finset V)) : Finset V := Δ.biUnion id

open Classical in
/-- The complex relabelled on its own vertex set: the subsets `T` of the vertices whose image in `V` is a face of `Δ`. -/
noncomputable def onVtx {V : Type} (Δ : Finset (Finset V)) : Finset (Finset ↥(vtxSet Δ)) :=
  Finset.univ.filter fun T => T.map (Function.Embedding.subtype _) ∈ Δ

open Classical in
/-- **Hochster's formula in total degree** (named cited hypothesis; Hochster 1977, Bruns-Herzog Theorem 5.5.1 with the Koszul form of Tor):
`β_{i,j}(k[Δ]) = ∑_{|Y| = j} dim H~_{j-i-1}(Δ|_Y; k)`. -/
def HOCHK : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V] (Δ : Finset (Finset V)), IsComplex Δ →
    ∀ i j : ℕ, kBetti K Δ i j =
      ∑ Y ∈ (Finset.univ : Finset (Finset V)).filter (fun Y => Y.card = j),
        Module.finrank K (P1C75F.homologyK K (Δ.filter fun s => s ⊆ Y) ((j : ℤ) - i - 1))

open Classical in
/-- The last module of the minimal resolution of `K[Σ]` is `S(-N)^β`, `β = dim H~_{n-1}(Σ; K) ≥ 1`, `N` the number of vertices. -/
def LASTMOD {V : Type} [LinearOrder V] (K : Type) [Field K] (Dl : Finset (Finset V)) (n : ℕ) : Prop :=
  n ≤ (vtxSet Dl).card ∧
  (∀ i j : ℕ, (vtxSet Dl).card < i + n → kBetti K (onVtx Dl) i j = 0) ∧
  (∀ i j : ℕ, i + n = (vtxSet Dl).card → j ≠ (vtxSet Dl).card → kBetti K (onVtx Dl) i j = 0) ∧
  (∀ i : ℕ, i + n = (vtxSet Dl).card →
    kBetti K (onVtx Dl) i (vtxSet Dl).card = Module.finrank K (P1C75F.homologyK K Dl ((n : ℤ) - 1)) ∧
    1 ≤ Module.finrank K (P1C75F.homologyK K Dl ((n : ℤ) - 1)))

open Classical in
/-- **Corollary 6.3 (3) of the earlier paper on shellings**, both parking complexes, relative to Hochster's formula. -/
def C63R : Prop :=
  HOCHK → ∀ (K : Type) [Field K] (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      LASTMOD K (P1T51B.cpfPos cs χ m) (Fintype.card B) ∧
      (IsIrreducible M → LASTMOD K (cpfL cs χ m) (Fintype.card B))

/-- Corollary 6.3 (3) of the earlier paper on shellings, relative to Hochster's formula. -/
def UNIT_P1C63R : Prop := C63R

end P1C63R

namespace HXP1C63RAux

open Classical F1 P1C63R P1C75F
open scoped BigOperators

section Relabelling

variable {A V : Type}
variable {L : Finset (Finset A)} {D : Finset (Finset V)}

private noncomputable def faceEquiv (e : A ↪ V)
    (h : ∀ s : Finset V, s ∈ D ↔ ∃ t ∈ L, t.map e = s) (q : ℤ) :
    ↥(faces L q) ≃ ↥(faces D q) := by
  let f (t : ↥(faces L q)) : ↥(faces D q) :=
    ⟨t.val.map e, by
      obtain ⟨ht, hc⟩ := (Sphere.mem_faces L q t.val).mp t.property
      exact (Sphere.mem_faces D q _).mpr ⟨(h _).mpr ⟨t.val, ht, rfl⟩, by simpa using hc⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t he
    exact Subtype.ext (Finset.map_injective e (congrArg Subtype.val he))
  · intro s
    obtain ⟨hs, hc⟩ := (Sphere.mem_faces D q s.val).mp s.property
    obtain ⟨t, ht, he⟩ := (h s.val).mp hs
    have hc' : (t.card : ℤ) = q + 1 := by simpa [← he] using hc
    exact ⟨⟨t, (Sphere.mem_faces L q t).mpr ⟨ht, hc'⟩⟩, Subtype.ext he⟩

private theorem faceEquiv_val (e : A ↪ V)
    (h : ∀ s : Finset V, s ∈ D ↔ ∃ t ∈ L, t.map e = s) (q : ℤ) (s : ↥(faces L q)) :
    (faceEquiv e h q s).val = s.val.map e := rfl

variable [LinearOrder A] [LinearOrder V]

private theorem boundary_entry (e : A ↪ V)
    (h : ∀ s : Finset V, s ∈ D ↔ ∃ t ∈ L, t.map e = s)
    (he : ∀ a b : A, e a < e b ↔ a < b) (m n : ℤ)
    (t : ↥(faces L n)) (s : ↥(faces L m)) :
    bdMatrix D m n (faceEquiv e h n t) (faceEquiv e h m s) = bdMatrix L m n t s := by
  classical
  simp only [bdMatrix, faceEquiv_val, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  -- The embedding preserves the vertices below the deleted vertex.
  simp only [← Finset.map_erase, (Finset.map_injective e).eq_iff, F1.sign, Finset.filter_map,
    Function.comp_apply, he, Finset.card_map]

private noncomputable def chainEquiv (K : Type) [Field K] (e : A ↪ V)
    (h : ∀ s : Finset V, s ∈ D ↔ ∃ t ∈ L, t.map e = s) (q : ℤ) :
    ChainsK K L q ≃ₗ[K] ChainsK K D q :=
  LinearEquiv.funCongrLeft K K (faceEquiv e h q).symm

private theorem boundary_commutes (K : Type) [Field K] (e : A ↪ V)
    (h : ∀ s : Finset V, s ∈ D ↔ ∃ t ∈ L, t.map e = s)
    (he : ∀ a b : A, e a < e b ↔ a < b) (m n : ℤ) (z : ChainsK K L m) :
    bdK K D m n (chainEquiv K e h m z) = chainEquiv K e h n (bdK K L m n z) := by
  have hmat : (bdMatrix L m n).map (Int.cast : ℤ → K) =
      Matrix.reindex (faceEquiv e h n).symm (faceEquiv e h m).symm
        ((bdMatrix D m n).map (Int.cast : ℤ → K)) := by
    ext t s
    exact congrArg (Int.cast : ℤ → K) (boundary_entry e h he m n t s).symm
  have hmap : bdK K L m n =
      (chainEquiv K e h n).symm.toLinearMap ∘ₗ
        bdK K D m n ∘ₗ (chainEquiv K e h m).toLinearMap := by
    unfold bdK
    rw [hmat]
    exact Matrix.mulVecLin_reindex _ _ _
  rw [hmap]
  simp

private theorem homology_finrank_relabel (K : Type) [Field K] (e : A ↪ V)
    (h : ∀ s : Finset V, s ∈ D ↔ ∃ t ∈ L, t.map e = s)
    (he : ∀ a b : A, e a < e b ↔ a < b) (q : ℤ) :
    Module.finrank K (homologyK K L q) = Module.finrank K (homologyK K D q) := by
  let E := chainEquiv K e h q
  let ZL := LinearMap.ker (bdK K L q (q - 1))
  let ZD := LinearMap.ker (bdK K D q (q - 1))
  let BL := LinearMap.range (bdK K L (q + 1) q)
  let BD := LinearMap.range (bdK K D (q + 1) q)
  have hz : ZL.map E.toLinearMap = ZD := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    change bdK K L q (q - 1) x = 0 ↔ bdK K D q (q - 1) (E x) = 0
    rw [boundary_commutes K e h he]
    constructor
    · intro hx
      rw [hx, map_zero]
    · intro hx
      exact (chainEquiv K e h (q - 1)).injective (hx.trans (map_zero _).symm)
  have hb (x : ChainsK K L q) : E x ∈ BD ↔ x ∈ BL := by
    change (∃ z, bdK K D (q + 1) q z = E x) ↔ ∃ z, bdK K L (q + 1) q z = x
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := (chainEquiv K e h (q + 1)).surjective z
      exact ⟨w, E.injective ((boundary_commutes K e h he _ _ w).symm.trans hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨chainEquiv K e h (q + 1) z, boundary_commutes K e h he _ _ z⟩
  let EZ := E.ofSubmodules ZL ZD hz
  have hBZ : (BL.comap ZL.subtype).map EZ.toLinearMap = BD.comap ZD.subtype := by
    ext y
    obtain ⟨x, rfl⟩ := EZ.surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    change x.val ∈ BL ↔ E x.val ∈ BD
    exact (hb x.val).symm
  -- The two cycle spaces and their boundary subspaces have equal dimensions.
  have hcycles := EZ.finrank_eq
  have hboundaries := (EZ.ofSubmodules _ _ hBZ).finrank_eq
  have hL := (BL.comap ZL.subtype).finrank_quotient_add_finrank
  have hD := (BD.comap ZD.subtype).finrank_quotient_add_finrank
  change Module.finrank K (ZL ⧸ BL.comap ZL.subtype) =
    Module.finrank K (ZD ⧸ BD.comap ZD.subtype)
  omega

end Relabelling

section Vertices

variable {V : Type}

private theorem subset_vertices {X : Finset (Finset V)} {s : Finset V} (hs : s ∈ X) :
    s ⊆ vtxSet X := by
  classical
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨s, hs, hv⟩

private theorem mem_on_vertices {X : Finset (Finset V)} {s : Finset ↥(vtxSet X)} :
    s ∈ onVtx X ↔ s.map (Function.Embedding.subtype _) ∈ X := by
  simp [onVtx]

private theorem on_vertices_complex {X : Finset (Finset V)} (hX : IsComplex X) :
    IsComplex (onVtx X) := by
  refine ⟨mem_on_vertices.mpr ?_, ?_⟩
  · simpa only [Finset.map_empty] using hX.1
  · intro s hs t ht
    exact mem_on_vertices.mpr
      (hX.2 _ (mem_on_vertices.mp hs) _ (Finset.map_subset_map.mpr ht))

private theorem map_vertices_subset (X : Finset (Finset V)) (Y : Finset ↥(vtxSet X)) :
    Y.map (Function.Embedding.subtype _) ⊆ vtxSet X := by
  intro v hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
  exact x.property

private theorem map_vertices_univ (X : Finset (Finset V)) :
    (Finset.univ : Finset ↥(vtxSet X)).map (Function.Embedding.subtype _) = vtxSet X := by
  apply Finset.Subset.antisymm (map_vertices_subset X _)
  intro v hv
  exact Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩

variable [LinearOrder V]

private theorem restriction_faces (X : Finset (Finset V)) (Y : Finset ↥(vtxSet X))
    (s : Finset V) :
    s ∈ X.filter (fun t => Disjoint t (vtxSet X \ Y.map (Function.Embedding.subtype _))) ↔
      ∃ t ∈ (onVtx X).filter (fun t => t ⊆ Y), t.map (Function.Embedding.subtype _) = s := by
  classical
  let e : ↥(vtxSet X) ↪ V := Function.Embedding.subtype _
  constructor
  · intro hs
    obtain ⟨hsX, hd⟩ := Finset.mem_filter.mp hs
    let t := s.subtype (· ∈ vtxSet X)
    have ht : t.map e = s := Finset.subtype_map_of_mem (subset_vertices hsX)
    have hY : s ⊆ Y.map e := by
      intro v hv
      by_contra hvY
      exact Finset.disjoint_left.mp hd hv (Finset.mem_sdiff.mpr ⟨subset_vertices hsX hv, hvY⟩)
    have htX : t.map e ∈ X := ht.symm ▸ hsX
    have htY : t.map e ⊆ Y.map e := ht.symm ▸ hY
    exact ⟨t, Finset.mem_filter.mpr
      ⟨mem_on_vertices.mpr htX, Finset.map_subset_map.mp htY⟩, ht⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htX, htY⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨mem_on_vertices.mp htX, Finset.disjoint_left.mpr ?_⟩
    intro v hv hU
    exact (Finset.mem_sdiff.mp hU).2 ((Finset.map_subset_map.mpr htY) hv)

private theorem restriction_finrank (K : Type) [Field K] (X : Finset (Finset V))
    (Y : Finset ↥(vtxSet X)) (q : ℤ) :
    Module.finrank K (homologyK K ((onVtx X).filter fun t => t ⊆ Y) q) =
      Module.finrank K
        (homologyK K (X.filter fun t => Disjoint t (vtxSet X \ Y.map (Function.Embedding.subtype _))) q) :=
  homology_finrank_relabel K (Function.Embedding.subtype _) (restriction_faces X Y) (fun _ _ => Iff.rfl) q

private theorem delete_empty (X : Finset (Finset V)) :
    (X.filter fun s => Disjoint s (∅ : Finset V)) = X := by
  ext s
  simp

private theorem last_module (hoch : HOCHK) (K : Type) [Field K] (X : Finset (Finset V))
    (n : ℕ) (hX : IsDCMK K X) (hdim : dim X = (n : ℤ) - 1) :
    LASTMOD K X n := by
  classical
  let N := (vtxSet X).card
  let allV : Finset ↥(vtxSet X) := Finset.univ
  have hall : allV.card = N := by
    simpa only [Finset.card_map] using congrArg Finset.card (map_vertices_univ X)
  have hDelta := on_vertices_complex hX.1.1
  have hn : n ≤ N := by
    obtain ⟨s, hs, hcard⟩ := F10.PureConn.exists_card_dim ⟨∅, hX.1.1.1⟩
    have hle : s.card ≤ N := Finset.card_le_card (subset_vertices hs)
    omega
  have vanish (i j : ℕ) (hi : N ≤ i + n) (hij : N < i + n ∨ j ≠ N) :
      P1KOSZ.kBetti K (onVtx X) i j = 0 := by
    rw [hoch K _ (onVtx X) hDelta i j]
    apply Finset.sum_eq_zero
    intro Y hY
    have hYcard : Y.card = j := (Finset.mem_filter.mp hY).2
    have hj : j ≤ N := by
      rw [← hYcard, ← hall]
      exact Finset.card_le_card (Finset.subset_univ _)
    rw [restriction_finrank K X Y]
    let U := vtxSet X \ Y.map (Function.Embedding.subtype _)
    change Module.finrank K (homologyK K (X.filter fun s => Disjoint s U) ((j : ℤ) - i - 1)) = 0
    by_cases hYall : Y = allV
    · have hU : U = ∅ := by
        simp only [U, hYall, allV, map_vertices_univ, Finset.sdiff_self]
      have hdegree : (j : ℤ) - i - 1 < dim X := by
        rw [hYall, hall] at hYcard
        omega
      rw [hU, delete_empty]
      let _ := HXP1TOPKAux.homology_subsingleton_below_dim K hX.1 hdegree
      exact Module.finrank_zero_of_subsingleton
    · have hsub := map_vertices_subset X Y
      have hU : U.Nonempty := by
        apply Finset.sdiff_nonempty.mpr
        intro hreverse
        apply hYall
        apply Finset.map_injective (Function.Embedding.subtype (· ∈ vtxSet X))
        rw [Finset.Subset.antisymm hsub hreverse]
        exact (map_vertices_univ X).symm
      have hUcard : U.card = N - j := by
        simp only [U, Finset.card_sdiff_of_subset hsub, Finset.card_map, hYcard, N]
      have hdegree : (j : ℤ) - i - 1 ≤ dim X - (U.card : ℤ) := by
        rw [hdim, hUcard]
        omega
      let _ := P1LVD.unitProof_P1LVD.2 K V X hX U hU _ hdegree
      exact Module.finrank_zero_of_subsingleton
  refine ⟨hn, fun i j h => vanish i j (Nat.le_of_lt h) (Or.inl h),
    fun i j hi hj => vanish i j (Nat.le_of_eq hi.symm) (Or.inr hj), ?_⟩
  intro i hi
  refine ⟨?_, ?_⟩
  · change i + n = N at hi
    change P1KOSZ.kBetti K (onVtx X) i N = _
    have hsingle : (Finset.univ : Finset (Finset ↥(vtxSet X))).filter
        (fun Y => Y.card = N) = {allV} := by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hY
        exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
      · rintro rfl
        exact hall
    have hdegree : (N : ℤ) - i - 1 = (n : ℤ) - 1 := by omega
    rw [hoch K _ (onVtx X) hDelta i N, hsingle, Finset.sum_singleton, hdegree,
      restriction_finrank K X allV, map_vertices_univ, Finset.sdiff_self, delete_empty]
  · exact Eq.mp (congrArg (fun q : ℤ => 1 ≤ Module.finrank K (homologyK K X q)) hdim)
      (P1TOPK.unitProof_P1TOPK K V X hX)

end Vertices

section Parking

open F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

private theorem dim_of_face_card {V : Type} [LinearOrder V] {X : Finset (Finset V)} {n : ℕ}
    (hex : ∃ s ∈ X, s.card = n) (hbound : ∀ s ∈ X, s.card ≤ n) :
    dim X = (n : ℤ) - 1 := by
  obtain ⟨s, hs, hcard⟩ := hex
  have hlo : n ≤ X.sup Finset.card := by
    rw [← hcard]
    exact Finset.le_sup hs
  simp only [dim, le_antisymm (Finset.sup_le_iff.mpr hbound) hlo]

private theorem positive_dim (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ}
    (hm : 1 ≤ m) (hX : IsComplex (P1T51B.cpfPos cs χ m)) :
    dim (P1T51B.cpfPos cs χ m) = (Fintype.card B : ℤ) - 1 := by
  classical
  by_cases hB : Nonempty B
  · obtain ⟨b⟩ := hB
    have hnonneg : IsNonneg (simpleRoot b) := by
      intro i
      simp only [simpleRoot, Finsupp.single_apply]
      split <;> norm_num
    have hpos : simpleRoot b ∈ positiveRoots cs :=
      ⟨F16.Glue.simpleRoot_mem_roots cs b, hnonneg⟩
    have ha : simpleRoot b ∈ aPos cs :=
      (F16.mem_aPos cs _).mpr (Or.inl hpos)
    let a : (B →₀ ℝ) × ℕ := (simpleRoot b, 1)
    have hl : a ∈ labelsM cs m := by
      unfold labelsM
      exact P1FCP.mem_filter_any.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩, Or.inl hpos⟩
    have hf : {a} ∈ gammaP χ m := by
      unfold gammaP
      refine P1FCP.mem_filter_any.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hl), ?_⟩
      intro x hx y hy hxy
      exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    have hs : pf χ {a} 1 ∈ P1T51B.cpfPos cs χ m :=
      (HXP1T51BAux.mem_cpfPos_iff χ).mpr ⟨{a}, 1, hf, by simpa using hpos, rfl⟩
    have hsne : (pf χ {a} 1).Nonempty := by
      rw [← Finset.card_pos, P1FCP.pf_card]
      simp
    obtain ⟨N, Fc, τ, hI, _⟩ := HXP1C63PAux.prescribeNonempty cs χ hm hs hsne
    obtain ⟨i, hi, _⟩ := hI.2 ∅ hX.1
    have h0 : 0 < N := by omega
    obtain ⟨hc, hτ, hfirst⟩ := hI.1 0 h0
    have hmem : Fc 0 ∈ P1T51B.cpfPos cs χ m :=
      ((hfirst (Fc 0) Finset.Subset.rfl).mpr hτ).1
    refine dim_of_face_card ⟨Fc 0, hmem, hc⟩ fun s hs => ?_
    obtain ⟨j, hj, hsub⟩ := hI.2 s hs
    exact (Finset.card_le_card hsub).trans (hI.1 j hj).1.le
  · let _ : IsEmpty B := ⟨fun b => hB ⟨b⟩⟩
    have hzero : P1T51B.cpfPos cs χ m = {∅} := by
      ext s
      constructor
      · intro hs
        obtain ⟨f, w, _, hf, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).mp hs
        have he : f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
          obtain ⟨_, b, _⟩ := (hf a ha).1
          exact isEmptyElim b
        simp [he, pf]
      · intro hs
        rw [Finset.mem_singleton.mp hs]
        exact hX.1
    simp [hzero, dim]

private theorem full_dim (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ}
    (hm : 1 ≤ m) (hirr : IsIrreducible M) (hX : IsComplex (cpfL cs χ m)) :
    dim (cpfL cs χ m) = (Fintype.card B : ℤ) - 1 := by
  classical
  have extend (s : Finset (FussVtx B)) (hs : s ∈ cpfL cs χ m) :
      ∃ t ∈ cpfL cs χ m, t.card = Fintype.card B ∧ s ⊆ t := by
    unfold cpfL at hs ⊢
    obtain ⟨⟨f, w⟩, hfw, rfl⟩ := P1FCP.mem_image_any.mp hs
    obtain ⟨C, hC, hfC⟩ := HXP1C75AAux.P1MIN4.lem43b_proved B W M cs hirr χ m hm f
      (Finset.mem_product.mp hfw).1
    exact ⟨pf χ C w, P1FCP.mem_image_any.mpr
      ⟨(C, w), Finset.mem_product.mpr ⟨hC.1, (Finset.mem_product.mp hfw).2⟩, rfl⟩,
      (P1FCP.pf_card χ C w).trans hC.2, (P1FCP.pf_sub_iff χ f C w).mpr hfC⟩
  obtain ⟨t, ht, hc, _⟩ := extend ∅ hX.1
  refine dim_of_face_card ⟨t, ht, hc⟩ fun s hs => ?_
  obtain ⟨u, _, hu, hsu⟩ := extend s hs
  exact (Finset.card_le_card hsu).trans hu.le

end Parking

end HXP1C63RAux

theorem P1C63R.unitProof_P1C63R : P1C63R.UNIT_P1C63R := by
  intro hoch K _ B W _ _ M _ _ cs χ m hm
  let _ := FUSS.FussVtx.linearOrder B
  have hpos := ((P1C63P.unitProof_P1C63P B W M cs χ m hm).2.1 K).1
  refine ⟨HXP1C63RAux.last_module hoch K _ _ hpos
    (HXP1C63RAux.positive_dim cs χ hm hpos.1.1), ?_⟩
  intro hirr
  have hfull := (P1C75F.unitProof_P1C75F K B W M cs hirr χ m hm).1
  exact HXP1C63RAux.last_module hoch K _ _ hfull (HXP1C63RAux.full_dim cs χ hm hirr hfull.1.1)
