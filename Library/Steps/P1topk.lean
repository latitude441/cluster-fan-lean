/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Library.Steps.P1c75f

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1TOPK

open F1

/-- **Top homology of a doubly Cohen--Macaulay complex** (the earlier paper on shellings, Corollary 7.5 (c), "b ≥ 1"): if `Δ` is doubly
Cohen--Macaulay over the field `K`, its reduced homology over `K` in degree `dim Δ` is nonzero. -/
def TOPK : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [LinearOrder V] (Δ : Finset (Finset V)), P1C75F.IsDCMK K Δ →
    1 ≤ Module.finrank K (P1C75F.homologyK K Δ (dim Δ))

/-- the top reduced homology of a doubly Cohen--Macaulay complex over a field is nonzero. -/
def UNIT_P1TOPK : Prop := TOPK

end P1TOPK

namespace HXP1TOPKAux

open F1 P1C75F
open F10 F10.PureConn

variable (K : Type) [Field K] {V : Type} [LinearOrder V]

theorem homology_subsingleton_iff_cycles_fill (X : Finset (Finset V)) (n : ℤ) :
    Subsingleton (homologyK K X n) ↔
      ∀ z : ChainsK K X n, bdK K X n (n - 1) z = 0 →
        ∃ w, bdK K X (n + 1) n w = z := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h z hz => h (show (⟨z, hz⟩ : LinearMap.ker _) ∈ ⊤ from trivial),
    fun h z _ => h z.val z.property⟩

/-- Integer coordinate vectors span the chain space after changing coefficients. -/
theorem linearMaps_eq_of_int_coordinates {ι M : Type} [Fintype ι] [AddCommGroup M] [Module K M]
    {f g : (ι → K) →ₗ[K] M}
    (h : ∀ z : ι → ℤ, f (fun j => (z j : K)) = g (fun j => (z j : K))) : f = g := by
  classical
  apply LinearMap.pi_ext
  intro i k
  let e : ι → ℤ := fun j => if j = i then 1 else 0
  have he : (Pi.single i k : ι → K) = k • (fun j => (e j : K)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [e]
    · simp [e, hj]
  rw [he, map_smul, map_smul, h]

theorem mulVecLin_int_coordinates {ι κ : Type} [Fintype ι] (M : Matrix κ ι ℤ) (z : ι → ℤ) :
    (M.map (Int.cast : ℤ → K)).mulVecLin (fun j => (z j : K)) =
      fun t => (M.mulVecLin z t : K) := by
  funext t
  simp [Matrix.mulVec, dotProduct]

theorem bdK_int_coordinates (X : Finset (Finset V)) (m n : ℤ) (z : Chains X m) :
    bdK K X m n (fun t => (z t : K)) = fun t => (bd X m n z t : K) :=
  mulVecLin_int_coordinates K _ _

theorem bdK_bdK {X : Finset (Finset V)} (hX : IsComplex X) (m n k : ℤ)
    (x : ChainsK K X m) : bdK K X n k (bdK K X m n x) = 0 := by
  have h : (bdK K X n k).comp (bdK K X m n) = 0 := by
    apply linearMaps_eq_of_int_coordinates K
    intro z
    simp only [LinearMap.comp_apply, bdK_int_coordinates, F6.RelChain.bdBd X hX.2 m n k,
      LinearMap.zero_apply, Pi.zero_apply, Int.cast_zero]
    rfl
  exact LinearMap.congr_fun h x

theorem homology_subsingleton_below_dim {X : Finset (Finset V)} (h : IsCMK K X) {i : ℤ}
    (hi : i < dim X) : Subsingleton (homologyK K X i) := by
  simpa only [Sphere.link_empty] using h.2 ∅ h.1.1 i (by simpa only [Sphere.link_empty] using hi)

theorem isCMK_link {X : Finset (Finset V)} (h : IsCMK K X) {s : Finset V} (hs : s ∈ X) :
    IsCMK K (link X s) := by
  refine ⟨Sphere.isComplex_link X s h.1 hs, fun t ht i hi => ?_⟩
  have hst : s ∪ t ∈ X := by
    simpa only [Finset.union_comm] using ((Sphere.mem_link X s t).1 ht).2.2
  rw [Sphere.link_link X s t h.1 ht] at hi ⊢
  exact h.2 _ hst i hi

/-- Component sums annihilate field boundaries. -/
theorem mem_compVerts_of_field_H0 {X : Finset (Finset V)} (hX : IsComplex X)
    (h0 : Subsingleton (homologyK K X 0)) {c v : V} (hc : {c} ∈ X) (hv : {v} ∈ X) :
    v ∈ compVerts X c := by
  classical
  by_contra hvR
  let R := compVerts X c
  let row : Matrix Unit (faces X 0) ℤ := fun _ t => if t.val ⊆ R then 1 else 0
  let ε := (row.map (Int.cast : ℤ → K)).mulVecLin
  have εcast (z : Chains X 0) :
      ε (fun t => (z t : K)) = fun _ : Unit => (epsR X R z : K) :=
    mulVecLin_int_coordinates K row z
  have hkill : ε.comp (bdK K X (0 + 1) 0) = 0 := by
    apply linearMaps_eq_of_int_coordinates K
    intro y
    rw [LinearMap.comp_apply, bdK_int_coordinates, εcast]
    have he := epsR_bd hX R (fun _ hρ _ hu huR => subset_compVerts hX hρ hu huR)
      (0 + 1) (by norm_num) y
    rw [he]
    funext u
    simp
  let z := pt X v - pt X c
  have hz : bd X 0 (0 - 1) z = 0 := by
    funext t
    simp only [z, map_sub, Pi.sub_apply, bd_pt hv, bd_pt hc, sub_self, Pi.zero_apply]
  have hzK : bdK K X 0 (0 - 1) (fun t => (z t : K)) = 0 := by
    rw [bdK_int_coordinates, hz]
    funext t
    simp
  obtain ⟨w, hw⟩ := (homology_subsingleton_iff_cycles_fill K X 0).1 h0 _ hzK
  have he := LinearMap.congr_fun hkill w
  rw [LinearMap.comp_apply, hw, εcast, LinearMap.zero_apply] at he
  have hval := congrFun he ()
  have hcR : c ∈ R := self_mem_compVerts hc
  change v ∉ R at hvR
  change (epsR X R z : K) = 0 at hval
  simp [z, epsR_sub, epsR_pt _ hv, epsR_pt _ hc, hvR, hcR] at hval

theorem isPure_of_isCMK {X : Finset (Finset V)} (h : IsCMK K X) : IsPure X := by
  suffices aux : ∀ (n : ℕ) (Y : Finset (Finset V)), IsCMK K Y →
      dim Y + 1 ≤ n → IsPure Y from aux _ X h (Int.self_le_toNat _)
  intro n
  induction n with
  | zero =>
    intro Y _ hn
    exact pure_of_dim_le_zero (by omega)
  | succ n ih =>
    intro Y hY hn
    by_cases hd : dim Y ≤ 0
    · exact pure_of_dim_le_zero hd
    have hlk (v : V) (hv : {v} ∈ Y) : IsPure (link Y {v}) :=
      ih _ (isCMK_link K hY hv) (by have := dim_link_le hY.1 hv; omega)
    obtain ⟨t, ht, htc⟩ := exists_card_dim ⟨∅, hY.1.1⟩
    obtain ⟨c, hct⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    have hc : {c} ∈ Y := hY.1.2 _ ht _ (Finset.singleton_subset_iff.2 hct)
    have heq : component Y c = Y := by
      ext ρ
      rw [mem_component']
      refine ⟨And.left, fun hρ => ⟨hρ, fun v hv => ?_⟩⟩
      exact mem_compVerts_of_field_H0 K hY.1 (homology_subsingleton_below_dim K hY (by omega)) hc
        (hY.1.2 _ hρ _ (Finset.singleton_subset_iff.2 hv))
    simpa only [heq] using component_isPure' Y hY.1 hlk c hc

/-- A face of a field-Cohen--Macaulay complex has the expected link dimension. -/
theorem dim_link_of_isCMK {X : Finset (Finset V)} (hX : IsCMK K X)
    {s : Finset V} (hs : s ∈ X) : dim (link X s) = dim X - s.card := by
  obtain ⟨F, hF, hsF⟩ := facet_above hs
  have hFX := (mem_facets'.1 hF).1
  have hsize := isPure_of_isCMK K hX F hF
  have hd : F \ s ∈ link X s := (Sphere.mem_link _ _ _).2
    ⟨hX.1.2 _ hFX _ Finset.sdiff_subset, Finset.sdiff_disjoint,
      by rwa [Finset.sdiff_union_of_subset hsF]⟩
  apply dim_eq_of hd
  · have := Finset.card_sdiff_add_card_eq_card hsF
    omega
  · intro t ht
    obtain ⟨_, hdis, hu⟩ := (Sphere.mem_link _ _ _).1 ht
    have hb := card_le_dim hu
    rw [Finset.card_union_of_disjoint hdis] at hb
    omega

/-- Deleting a vertex of a link preserves the linking face and commutes with its link. -/
theorem deletion_at_link_vertex {X : Finset (Finset V)} {s : Finset V} (hs : s ∈ X)
    {v : V} (hv : {v} ∈ link X s) :
    s ∈ P1C75A.del X v ∧ P1C75A.del (link X s) v = link (P1C75A.del X v) s := by
  have hvs := Finset.disjoint_singleton_left.mp ((Sphere.mem_link X s {v}).1 hv).2.1
  refine ⟨Finset.mem_filter.mpr ⟨hs, hvs⟩, ?_⟩
  ext t
  simp only [P1C75A.del, link, Finset.mem_filter, Finset.mem_union, not_or]
  tauto

/-- Lemma 7.4 over the given field, for the link of any face. -/
theorem isDCMK_link {X : Finset (Finset V)} (hX : IsDCMK K X)
    {s : Finset V} (hs : s ∈ X) : IsDCMK K (link X s) := by
  refine ⟨isCMK_link K hX.1 hs, ?_⟩
  intro v hv
  obtain ⟨hsD, he⟩ := deletion_at_link_vertex hs hv
  obtain ⟨hD, hd⟩ := hX.2 v ((Sphere.mem_link X s {v}).1 hv).1
  rw [he]
  exact ⟨isCMK_link K hD hsD, by rw [dim_link_of_isCMK K hD hsD, dim_link_of_isCMK K hX.1 hs, hd]⟩

/-- Removing the vertex identifies the faces through it with the link faces one degree lower. -/
theorem face_count_delete_link {X : Finset (Finset V)} (hX : IsComplex X) (v : V) (n : ℤ) :
    (faces X n).card =
      (faces (P1C75A.del X v) n).card + (faces (link X {v}) (n - 1)).card := by
  classical
  let T := faces X n
  have ha : (T.filter fun s => v ∉ s) = faces (P1C75A.del X v) n := by
    ext s
    simp only [T, Sphere.mem_faces, P1C75A.del, Finset.mem_filter]
    tauto
  have hl : (T.filter fun s => v ∈ s).card = (faces (link X {v}) (n - 1)).card := by
    refine Finset.card_bij' (fun s _ => s.erase v) (fun t _ => insert v t) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsT, hv⟩ := Finset.mem_filter.1 hs
      obtain ⟨hsX, hc⟩ := (Sphere.mem_faces X n s).1 hsT
      exact (Sphere.mem_faces (link X {v}) (n - 1) _).2
        ⟨erase_mem_link hX hsX hv, by have := card_erase_int hv; omega⟩
    · intro t ht
      obtain ⟨htL, hc⟩ := (Sphere.mem_faces _ _ _).1 ht
      obtain ⟨hin, hv⟩ := insert_of_mem_link htL
      refine Finset.mem_filter.2 ⟨(Sphere.mem_faces _ _ _).2 ⟨hin, ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hv]
      omega
    · intro s hs
      exact Finset.insert_erase (Finset.mem_filter.1 hs).2
    · intro t ht
      exact Finset.erase_insert (insert_of_mem_link ((Sphere.mem_faces _ _ _).1 ht).1).2
  have h := Finset.card_filter_add_card_filter_not (s := T) (fun s => v ∈ s)
  rw [hl, ha, Nat.add_comm] at h
  exact h.symm

local notation "Zdim" => (fun (X : Finset (Finset V)) (n : ℤ) =>
  Module.finrank K (LinearMap.ker (bdK K X n (n - 1))))

/-- Rank--nullity in degree `n`, when exactness holds in degree `n - 1`. -/
theorem cycle_finranks_add {X : Finset (Finset V)} (hX : IsCMK K X) (n : ℤ)
    (hn : n ≤ dim X) : Zdim X (n - 1) + Zdim X n = (faces X n).card := by
  have he : LinearMap.range (bdK K X n (n - 1)) =
      LinearMap.ker (bdK K X (n - 1) (n - 1 - 1)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact bdK_bdK K hX.1 _ _ _ x
    · intro z hz
      have hfill := (homology_subsingleton_iff_cycles_fill K X (n - 1)).1
        (homology_subsingleton_below_dim K hX (by omega)) z hz
      rw [show n - 1 + 1 = n by omega] at hfill
      exact hfill
  have hr := (bdK K X n (n - 1)).finrank_range_add_finrank_ker
  rw [he] at hr
  simpa only [ChainsK, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hr

theorem cycle_finrank_below (X : Finset (Finset V)) (n : ℤ) (hn : n < -1) :
    Zdim X n = 0 := by
  have := Sphere.isEmpty_faces_of_lt X n hn
  exact Module.finrank_zero_of_subsingleton

/-- There are no incoming boundaries in top degree. -/
theorem top_homology_finrank (X : Finset (Finset V)) :
    Module.finrank K (homologyK K X (dim X)) = Zdim X (dim X) := by
  let n := dim X
  have : IsEmpty (faces X (n + 1)) := ⟨fun t => by
    obtain ⟨ht, hc⟩ := (Sphere.mem_faces X _ _).1 t.property
    have hle := card_le_dim ht
    dsimp [n] at hc
    omega⟩
  have hb : (LinearMap.range (bdK K X (n + 1) n)).comap
      (LinearMap.ker (bdK K X n (n - 1))).subtype = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro z hz
    obtain ⟨w, hw⟩ := hz
    change bdK K X (n + 1) n w = z.val at hw
    apply Subtype.ext
    change z.val = 0
    rw [← hw, Subsingleton.elim w 0, map_zero]
  exact (Submodule.quotEquivOfEqBot _ hb).finrank_eq

/-- The augmented complex in dimension `-1` has top Betti number one. -/
theorem top_betti_of_dim_neg_one {X : Finset (Finset V)} (hX : IsCMK K X)
    (hd : dim X = -1) : Module.finrank K (homologyK K X (dim X)) = 1 := by
  rw [top_homology_finrank K X, hd]
  have hf : faces X (-1) = {∅} := by
    ext s
    by_cases hs : s = ∅
    · subst s
      simp [faces, hX.1.1]
    · simp [faces, hs]
  have h := cycle_finranks_add K hX (-1) (by omega)
  simpa only [hf, Finset.card_singleton, cycle_finrank_below K X (-1 - 1) (by decide),
    zero_add] using h

/-- Face counts and exactness determine the ranks of cycles, starting below degree `-1`. -/
theorem cycle_finrank_delete_link {X : Finset (Finset V)} (hX : IsCMK K X)
    {v : V} (hv : {v} ∈ X) (hA : IsCMK K (P1C75A.del X v))
    (hdA : dim (P1C75A.del X v) = dim X) (n : ℤ) (hn : n ≤ dim X) :
    Zdim X n = Zdim (P1C75A.del X v) n + Zdim (link X {v}) (n - 1) := by
  let A := P1C75A.del X v
  let L := link X {v}
  change IsCMK K A at hA
  change dim A = dim X at hdA
  have hL : IsCMK K L := isCMK_link K hX hv
  have hdL : dim L = dim X - 1 := dim_link_of_pure hX.1 (isPure_of_isCMK K hX) hv
  suffices aux : ∀ m : ℕ, ∀ j : ℤ, j ≤ (m : ℤ) - 2 → j ≤ dim X →
      Zdim X j = Zdim A j + Zdim L (j - 1) from
    aux (n + 2).toNat n (by omega) hn
  intro m
  induction m with
  | zero =>
    intro j hj _
    simp only [cycle_finrank_below K X j (by omega), cycle_finrank_below K A j (by omega),
      cycle_finrank_below K L (j - 1) (by omega), add_zero]
  | succ m ih =>
    intro j hj hd
    have hi := ih (j - 1) (by omega) (by omega)
    have hx := cycle_finranks_add K hX j hd
    have ha := cycle_finranks_add K hA j (by omega)
    have hl := cycle_finranks_add K hL (j - 1) (by omega)
    have hf : (faces X j).card = (faces A j).card + (faces L (j - 1)).card :=
      face_count_delete_link hX.1 v j
    omega

/-- The top Betti number is additive under deletion and passage to the vertex link. -/
theorem top_betti_delete_link {X : Finset (Finset V)} (hX : IsDCMK K X)
    {v : V} (hv : {v} ∈ X) :
    Module.finrank K (homologyK K X (dim X)) =
      Module.finrank K (homologyK K (P1C75A.del X v) (dim (P1C75A.del X v))) +
      Module.finrank K (homologyK K (link X {v}) (dim (link X {v}))) := by
  obtain ⟨hA, hdA⟩ := hX.2 v hv
  have hdL := dim_link_of_pure hX.1.1 (isPure_of_isCMK K hX.1) hv
  rw [top_homology_finrank K X, top_homology_finrank K (P1C75A.del X v),
    top_homology_finrank K (link X {v}), hdA, hdL]
  exact cycle_finrank_delete_link K hX.1 hv hA hdA _ le_rfl

theorem top_betti_pos_of_dim_bound (m : ℕ) (X : Finset (Finset V)) (hX : IsDCMK K X)
    (hm : dim X + 1 ≤ m) : 1 ≤ Module.finrank K (homologyK K X (dim X)) := by
  induction m generalizing X with
  | zero =>
    have hc := card_le_dim hX.1.1.1
    have hd : dim X = -1 := by omega
    rw [top_betti_of_dim_neg_one K hX.1 hd]
  | succ m ih =>
    by_cases hd : dim X = -1
    · rw [top_betti_of_dim_neg_one K hX.1 hd]
    obtain ⟨s, hs, hcard⟩ := exists_card_dim ⟨∅, hX.1.1.1⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < s.card by omega)
    have hvX : {v} ∈ X := hX.1.1.2 s hs _ (Finset.singleton_subset_iff.2 hv)
    have hdL := dim_link_of_pure hX.1.1 (isPure_of_isCMK K hX.1) hvX
    have hl := ih (link X {v}) (isDCMK_link K hX hvX) (by omega)
    rw [top_betti_delete_link K hX hvX]
    omega

end HXP1TOPKAux

theorem P1TOPK.unitProof_P1TOPK : P1TOPK.UNIT_P1TOPK := by
  intro K _ V _ X hX
  exact HXP1TOPKAux.top_betti_pos_of_dim_bound K _ X hX (Int.self_le_toNat _)
