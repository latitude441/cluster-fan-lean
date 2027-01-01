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

namespace P1LVD

open F1

/-- **Deletions of a Cohen--Macaulay complex** (the earlier paper on shellings, proof of Corollary 7.5 (c), first step): if `L` is Cohen--Macaulay
over the field `K` and `U` is a finite set, then `H~_i(L - U; K) = 0` for every `i < dim L - |U|`. -/
def DELCM : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [LinearOrder V] (L : Finset (Finset V)), P1C75F.IsCMK K L →
    ∀ (U : Finset V) (i : ℤ), i < dim L - (U.card : ℤ) →
      Subsingleton (P1C75F.homologyK K (L.filter fun s => Disjoint s U) i)

/-- **One degree more** (the earlier paper on shellings, proof of Corollary 7.5 (c), second step): if `D` is doubly Cohen--Macaulay over the
field `K` and `U` is a nonempty finite set, then `H~_i(D - U; K) = 0` for every `i ≤ dim D - |U|`. -/
def DELDCM : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [LinearOrder V] (D : Finset (Finset V)), P1C75F.IsDCMK K D →
    ∀ (U : Finset V), U.Nonempty → ∀ i : ℤ, i ≤ dim D - (U.card : ℤ) →
      Subsingleton (P1C75F.homologyK K (D.filter fun s => Disjoint s U) i)

/-- both steps. -/
def UNIT_P1LVD : Prop := DELCM ∧ DELDCM

end P1LVD

namespace HXP1LVDAux

open F1 P1C75F
open F10 F10.PureConn

variable (K : Type) [Field K] {V : Type} [LinearOrder V]

private theorem homology_iff_fills (X : Finset (Finset V)) (n : ℤ) :
    Subsingleton (homologyK K X n) ↔
      ∀ z : ChainsK K X n, bdK K X n (n - 1) z = 0 →
        ∃ w, bdK K X (n + 1) n w = z := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h z hz => h (show (⟨z, hz⟩ : LinearMap.ker _) ∈ ⊤ from trivial),
    fun h z _ => h z.val z.property⟩

/-- Integer coordinate vectors span the chain space after changing coefficients. -/
private theorem agree_on_integer_chains {ι M : Type} [Fintype ι] [AddCommGroup M] [Module K M]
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

private theorem cast_matrix_action {ι κ : Type} [Fintype ι] (M : Matrix κ ι ℤ) (z : ι → ℤ) :
    (M.map (Int.cast : ℤ → K)).mulVecLin (fun j => (z j : K)) =
      fun t => (M.mulVecLin z t : K) := by
  funext t
  simp [Matrix.mulVec, dotProduct]

private theorem cast_boundary (X : Finset (Finset V)) (m n : ℤ) (z : Chains X m) :
    bdK K X m n (fun t => (z t : K)) = fun t => (bd X m n z t : K) :=
  cast_matrix_action K _ _

private theorem boundary_boundary {X : Finset (Finset V)} (hX : IsComplex X) (m n k : ℤ)
    (x : ChainsK K X m) : bdK K X n k (bdK K X m n x) = 0 := by
  have h : (bdK K X n k).comp (bdK K X m n) = 0 := by
    apply agree_on_integer_chains K
    intro z
    simp only [LinearMap.comp_apply, cast_boundary, F6.RelChain.bdBd X hX.2 m n k,
      LinearMap.zero_apply, Pi.zero_apply, Int.cast_zero]
    rfl
  exact LinearMap.congr_fun h x

private theorem cm_empty_face {X : Finset (Finset V)} (h : IsCMK K X) {i : ℤ}
    (hi : i < dim X) : Subsingleton (homologyK K X i) := by
  simpa only [Sphere.link_empty] using h.2 ∅ h.1.1 i (by simpa only [Sphere.link_empty] using hi)

private theorem cm_link {X : Finset (Finset V)} (h : IsCMK K X) {s : Finset V} (hs : s ∈ X) :
    IsCMK K (link X s) := by
  refine ⟨Sphere.isComplex_link X s h.1 hs, fun t ht i hi => ?_⟩
  have hst : s ∪ t ∈ X := by
    simpa only [Finset.union_comm] using ((Sphere.mem_link X s t).1 ht).2.2
  rw [Sphere.link_link X s t h.1 ht] at hi ⊢
  exact h.2 _ hst i hi

/-- Component sums annihilate field boundaries. -/
private theorem connected_of_field_H0 {X : Finset (Finset V)} (hX : IsComplex X)
    (h0 : Subsingleton (homologyK K X 0)) {c v : V} (hc : {c} ∈ X) (hv : {v} ∈ X) :
    v ∈ compVerts X c := by
  classical
  by_contra hvR
  let R := compVerts X c
  let row : Matrix Unit (faces X 0) ℤ := fun _ t => if t.val ⊆ R then 1 else 0
  let ε := (row.map (Int.cast : ℤ → K)).mulVecLin
  have εcast (z : Chains X 0) :
      ε (fun t => (z t : K)) = fun _ : Unit => (epsR X R z : K) :=
    cast_matrix_action K row z
  have hkill : ε.comp (bdK K X (0 + 1) 0) = 0 := by
    apply agree_on_integer_chains K
    intro y
    rw [LinearMap.comp_apply, cast_boundary, εcast]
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
    rw [cast_boundary, hz]
    funext t
    simp
  obtain ⟨w, hw⟩ := (homology_iff_fills K X 0).1 h0 _ hzK
  have he := LinearMap.congr_fun hkill w
  rw [LinearMap.comp_apply, hw, εcast, LinearMap.zero_apply] at he
  have hval := congrFun he ()
  have hcR : c ∈ R := self_mem_compVerts hc
  change v ∉ R at hvR
  change (epsR X R z : K) = 0 at hval
  simp [z, epsR_sub, epsR_pt _ hv, epsR_pt _ hc, hvR, hcR] at hval

private theorem pure_of_cm {X : Finset (Finset V)} (h : IsCMK K X) : IsPure X := by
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
      ih _ (cm_link K hY hv) (by have := dim_link_le hY.1 hv; omega)
    obtain ⟨t, ht, htc⟩ := exists_card_dim ⟨∅, hY.1.1⟩
    obtain ⟨c, hct⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    have hc : {c} ∈ Y := hY.1.2 _ ht _ (Finset.singleton_subset_iff.2 hct)
    have heq : component Y c = Y := by
      ext ρ
      rw [mem_component']
      refine ⟨And.left, fun hρ => ⟨hρ, fun v hv => ?_⟩⟩
      exact connected_of_field_H0 K hY.1 (cm_empty_face K hY (by omega)) hc
        (hY.1.2 _ hρ _ (Finset.singleton_subset_iff.2 hv))
    simpa only [heq] using component_isPure' Y hY.1 hlk c hc

/-- Copy the coefficients at common faces. For an inclusion this is extension
by zero in one direction and restriction in the other. -/
private def copyChain (A X : Finset (Finset V)) (n : ℤ) :
    ChainsK K A n →ₗ[K] ChainsK K X n where
  toFun z t := if h : t.val ∈ A then
    z ⟨t.val, (Sphere.mem_faces A n _).2 ⟨h, ((Sphere.mem_faces X n _).1 t.property).2⟩⟩
    else 0
  map_add' z w := by
    funext t
    by_cases h : t.val ∈ A <;> simp [h]
  map_smul' k z := by
    funext t
    by_cases h : t.val ∈ A <;> simp [h]

private theorem copy_cast (A X : Finset (Finset V)) (n : ℤ) (z : Chains A n) :
    copyChain K A X n (fun t => (z t : K)) = fun t => (F6.extZero A X n z t : K) := by
  funext t
  have ht := ((Sphere.mem_faces X n t.val).1 t.property).2
  by_cases h : t.val ∈ A
  · have hA := (Sphere.mem_faces A n t.val).2 ⟨h, ht⟩
    simp [copyChain, F6.extZero, h, hA]
  · have hA : t.val ∉ faces A n := fun htA => h (((Sphere.mem_faces A n _).1 htA).1)
    simp [copyChain, F6.extZero, h, hA]

private theorem boundary_copy {A X : Finset (Finset V)} (hA : IsComplex A) (hAX : A ⊆ X)
    (m n : ℤ) (z : ChainsK K A m) :
    bdK K X m n (copyChain K A X m z) = copyChain K A X n (bdK K A m n z) := by
  have h : (bdK K X m n).comp (copyChain K A X m) =
      (copyChain K A X n).comp (bdK K A m n) := by
    apply agree_on_integer_chains K
    intro c
    simp only [LinearMap.comp_apply, copy_cast, cast_boundary, F6.bd_extZero hA.2 hAX]
  exact LinearMap.congr_fun h z

private theorem copy_injective {A X : Finset (Finset V)} (hAX : A ⊆ X) (n : ℤ) :
    Function.Injective (copyChain K A X n) := by
  intro a b hab
  funext t
  have ht := (Sphere.mem_faces A n t.val).1 t.property
  let s : faces X n := ⟨t.val, (Sphere.mem_faces X n t.val).2 ⟨hAX ht.1, ht.2⟩⟩
  simpa [copyChain, s, ht.1] using congrFun hab s

private theorem copy_through {A B : Finset (Finset V)} (hAB : A ⊆ B) (X : Finset (Finset V))
    (n : ℤ) (a : ChainsK K A n) :
    copyChain K B X n (copyChain K A B n a) = copyChain K A X n a := by
  funext t
  by_cases ha : t.val ∈ A
  · simp [copyChain, ha, hAB ha]
  · by_cases hb : t.val ∈ B <;> simp [copyChain, ha, hb]

private theorem copy_restriction (A X : Finset (Finset V)) (n : ℤ) (z : ChainsK K X n)
    (t : faces X n) :
    copyChain K A X n (copyChain K X A n z) t = if t.val ∈ A then z t else 0 := by
  have ht := ((Sphere.mem_faces X n t.val).1 t.property).1
  by_cases ha : t.val ∈ A <;> simp [copyChain, ha, ht]

private theorem lift_supported {A X : Finset (Finset V)} {n : ℤ} (z : ChainsK K X n)
    (hs : ∀ t : faces X n, t.val ∉ A → z t = 0) :
    ∃ a, copyChain K A X n a = z := by
  refine ⟨copyChain K X A n z, ?_⟩
  funext t
  rw [copy_restriction]
  by_cases h : t.val ∈ A <;> simp [h, hs]

/-- The part of a filling outside A is supported on B. Its boundary is supported
on the intersection, where it can be filled once more. -/
private theorem vanishing_of_cover {A B X : Finset (Finset V)}
    (hA : IsComplex A) (hB : IsComplex B) (hX : IsComplex X)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (cover : X ⊆ A ∪ B) (n : ℤ)
    (hHX : Subsingleton (homologyK K X n)) (hHI : Subsingleton (homologyK K (A ∩ B) n)) :
    Subsingleton (homologyK K A n) := by
  classical
  have hIA : A ∩ B ⊆ A := Finset.inter_subset_left
  have hIX : A ∩ B ⊆ X := hIA.trans hAX
  have hI : IsComplex (A ∩ B) := by
    refine ⟨Finset.mem_inter.2 ⟨hA.1, hB.1⟩, fun s hs t hts => ?_⟩
    exact Finset.mem_inter.2 ⟨hA.2 s (Finset.mem_inter.1 hs).1 t hts,
      hB.2 s (Finset.mem_inter.1 hs).2 t hts⟩
  apply (homology_iff_fills K A n).2
  intro z hz
  have hzX : bdK K X n (n-1) (copyChain K A X n z) = 0 := by
    rw [boundary_copy K hA hAX, hz, map_zero]
  obtain ⟨w, hw⟩ := (homology_iff_fills K X n).1 hHX _ hzX
  let a := copyChain K X A (n+1) w
  let b := w - copyChain K A X (n+1) a
  have hb : ∀ t : faces X (n+1), t.val ∉ B → b t = 0 := by
    intro t ht
    have htX := ((Sphere.mem_faces X _ _).1 t.property).1
    have ha := (Finset.mem_union.1 (cover htX)).resolve_right ht
    simp [b, a, copy_restriction, ha]
  obtain ⟨b', hb'⟩ := lift_supported K b hb
  have hyA : bdK K X (n+1) n b = copyChain K A X n (z - bdK K A (n+1) n a) := by
    simp only [b, map_sub, hw, boundary_copy K hA hAX]
  have hyI : ∀ t : faces X n, t.val ∉ A ∩ B → bdK K X (n+1) n b t = 0 := by
    intro t ht
    by_cases ha : t.val ∈ A
    · have hn : t.val ∉ B := fun hb => ht (Finset.mem_inter.2 ⟨ha, hb⟩)
      rw [← hb', boundary_copy K hB hBX]
      simp [copyChain, hn]
    · rw [hyA]
      simp [copyChain, ha]
  obtain ⟨q, hq⟩ := lift_supported K _ hyI
  have hcycle : bdK K (A ∩ B) n (n-1) q = 0 := by
    apply copy_injective K hIX (n-1)
    rw [← boundary_copy K hI hIX, hq, boundary_boundary K hX, map_zero]
  obtain ⟨p, hp⟩ := (homology_iff_fills K (A ∩ B) n).1 hHI q hcycle
  have hcorr : copyChain K (A ∩ B) A n q = z - bdK K A (n+1) n a := by
    apply copy_injective K hAX n
    rw [copy_through K hIA, hq, hyA]
  refine ⟨a + copyChain K (A ∩ B) A (n+1) p, ?_⟩
  rw [map_add, boundary_copy K hI hIA, hp, hcorr]
  abel

private theorem complex_avoiding {X : Finset (Finset V)} (hX : IsComplex X) (U : Finset V) :
    IsComplex (X.filter fun s => Disjoint s U) := by
  refine ⟨Finset.mem_filter.2 ⟨hX.1, by simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨hsX, hdis⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨hX.2 _ hsX _ hts, hdis.mono_left hts⟩

private theorem del_of_absent {X : Finset (Finset V)} (hX : IsComplex X) {v : V}
    (hv : {v} ∉ X) : P1C75A.del X v = X := by
  apply Finset.filter_true_of_mem
  exact fun s hs hvs => hv (hX.2 s hs _ (Finset.singleton_subset_iff.2 hvs))

private theorem link_avoiding (L : Finset (Finset V)) {U : Finset V} {u : V} (hu : u ∉ U) :
    link (L.filter fun s => Disjoint s U) {u} =
      (link L {u}).filter fun s => Disjoint s U := by
  ext t
  simp only [Sphere.mem_link, Finset.mem_filter, Finset.disjoint_union_left,
    Finset.disjoint_singleton_left, hu, not_false_eq_true, and_true]
  tauto

private theorem delete_vertex_vanishing {X : Finset (Finset V)} (hX : IsComplex X) {u : V}
    (hu : {u} ∈ X) (i : ℤ) (hHX : Subsingleton (homologyK K X i))
    (hHL : Subsingleton (homologyK K (link X {u}) i)) :
    Subsingleton (homologyK K (P1C75A.del X u) i) := by
  classical
  let A := P1C75A.del X u
  let B := X.filter fun s => insert u s ∈ X
  have hA : IsComplex A := by
    simpa only [A, P1C75A.del, Finset.disjoint_singleton_right] using
      complex_avoiding hX {u}
  have hB : IsComplex B := by
    refine ⟨Finset.mem_filter.2 ⟨hX.1, by simpa using hu⟩, fun s hs t hts => ?_⟩
    obtain ⟨hsX, hus⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨hX.2 _ hsX _ hts, hX.2 _ hus _ (Finset.insert_subset_insert u hts)⟩
  have hI : A ∩ B = link X {u} := by
    ext s
    have he : s ∪ {u} = insert u s := by rw [Finset.insert_eq, Finset.union_comm]
    simp only [A, B, P1C75A.del, Finset.mem_inter, Finset.mem_filter, Sphere.mem_link,
      Finset.disjoint_singleton_right, he]
    tauto
  refine vanishing_of_cover K hA hB hX (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    ?_ i hHX (hI ▸ hHL)
  intro s hs
  apply Finset.mem_union.2
  by_cases hus : u ∈ s
  · exact Or.inr (Finset.mem_filter.2 ⟨hs, by rwa [Finset.insert_eq_of_mem hus]⟩)
  · exact Or.inl (Finset.mem_filter.2 ⟨hs, hus⟩)

/-- The induction varies the complex as well as the deleted set, so it
applies to the link with the same smaller set of deletions. -/
theorem deletions_cm : P1LVD.DELCM := by
  classical
  intro K _ V _ L hL U
  induction U using Finset.induction_on generalizing L with
  | empty =>
    intro i hi
    simpa using cm_empty_face K hL (i := i) (by simpa using hi)
  | @insert u U hu ih =>
    intro i hi
    rw [Finset.card_insert_of_notMem hu] at hi
    let X := L.filter fun s => Disjoint s U
    have hX : IsComplex X := complex_avoiding hL.1 U
    have hHX : Subsingleton (homologyK K X i) := ih L hL i (by omega)
    have he : (L.filter fun s => Disjoint s (insert u U)) = P1C75A.del X u := by
      ext s
      simp only [P1C75A.del, X, Finset.mem_filter, Finset.disjoint_insert_right]
      tauto
    rw [he]
    by_cases hv : {u} ∈ X
    · apply delete_vertex_vanishing K hX hv i hHX
      have hvL : {u} ∈ L := (Finset.mem_filter.1 hv).1
      change Subsingleton (homologyK K (link (L.filter fun s => Disjoint s U) {u}) i)
      rw [link_avoiding L hu]
      apply ih (link L {u}) (cm_link K hL hvL) i
      rw [dim_link_of_pure hL.1 (pure_of_cm K hL) hvL]
      omega
    · rwa [del_of_absent hX hv]

theorem deletions_dcm : P1LVD.DELDCM := by
  classical
  intro K _ V _ D hD U hU i hi
  have hpos := Finset.card_pos.2 hU
  obtain ⟨v, hv⟩ := hU
  have hd : IsCMK K (P1C75A.del D v) ∧ dim (P1C75A.del D v) = dim D := by
    by_cases h : {v} ∈ D
    · exact hD.2 v h
    · rw [del_of_absent hD.1.1 h]
      exact ⟨hD.1, rfl⟩
  have he (T : Finset V) : (D.filter fun s => Disjoint s (insert v T)) =
      (P1C75A.del D v).filter fun s => Disjoint s T := by
    ext s
    simp only [P1C75A.del, Finset.mem_filter, Finset.disjoint_insert_right]
    tauto
  have heU := he (U.erase v)
  rw [Finset.insert_erase hv] at heU
  rw [heU]
  apply deletions_cm K V _ hd.1 _ i
  rw [hd.2, Finset.card_erase_of_mem hv]
  omega

end HXP1LVDAux

theorem P1LVD.unitProof_P1LVD : P1LVD.UNIT_P1LVD := by
  exact ⟨HXP1LVDAux.deletions_cm, HXP1LVDAux.deletions_dcm⟩
