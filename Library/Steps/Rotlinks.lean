/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rothom
public import Library.Steps.Permcm
public import Library.Steps.L85cyc
public import Library.Base012.Struct
public import Library.Base031.CM
public import Library.Base039.Restrict
public import Library.Base065.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! Part A: the signed number of faces and the largest face, over joins, images and cycles of components -/

namespace ROTLINKS

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Cnt

/-- `K` has a face, the sum of `(-1)^|A|` over all faces `A` (the empty face included) is `e`, and the largest face has `d` vertices. -/
def Cnt {V : Type} [LinearOrder V] (K : Finset (Finset V)) (e : ℤ) (d : ℕ) : Prop :=
  K.Nonempty ∧ ∑ A ∈ K, (-1 : ℤ) ^ A.card = e ∧ K.sup Finset.card = d

theorem cnt_image {V V' : Type} [LinearOrder V] [LinearOrder V'] (φ : V → V') (K : Finset (Finset V)) (hφ : Set.InjOn φ ↑(K.biUnion id)) {e : ℤ} {d : ℕ}
    (h : Cnt K e d) : Cnt (K.image (Finset.image φ)) e d := by
  obtain ⟨h0, h1, h2⟩ := h
  have hv : ∀ s ∈ K, ∀ v ∈ s, v ∈ (↑(K.biUnion id) : Set V) := fun s hs v hv =>
    Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨s, hs, hv⟩)
  have hc : ∀ s ∈ K, (s.image φ).card = s.card := fun s hs =>
    Finset.card_image_of_injOn fun a ha b hb e => hφ (hv s hs a ha) (hv s hs b hb) e
  have hinj : Set.InjOn (Finset.image φ) (↑K : Set (Finset V)) := by
    have key : ∀ s ∈ K, ∀ t ∈ K, s.image φ = t.image φ → s ⊆ t := by
      intro s hs t ht e v hvs
      have : φ v ∈ t.image φ := e ▸ Finset.mem_image_of_mem φ hvs
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 this
      rwa [← hφ (hv t ht w hw) (hv s hs v hvs) hwv]
    intro s hs t ht e
    exact Finset.Subset.antisymm (key s hs t ht e) (key t ht s hs e.symm)
  refine ⟨h0.image _, ?_, ?_⟩
  · rw [Finset.sum_image hinj, ← h1]
    exact Finset.sum_congr rfl fun s hs => by rw [hc s hs]
  · rw [Finset.sup_image, ← h2]
    exact Finset.sup_congr rfl fun s hs => hc s hs

theorem cnt_join {V V' : Type} [LinearOrder V] [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) {e e' : ℤ} {d d' : ℕ}
    (hK : Cnt K e d) (hL : Cnt L e' d') : Cnt (F2.join K L) (e * e') (d + d') := by
  obtain ⟨h0, h1, h2⟩ := hK
  obtain ⟨h0', h1', h2'⟩ := hL
  have hc : ∀ (s : Finset V) (t : Finset V'), (F2.joinFace s t).card = s.card + t.card := by
    intro s t
    rw [F2.joinFace, Finset.card_map, Finset.card_disjSum]
  have hinj : Set.InjOn (fun p : Finset V × Finset V' => F2.joinFace p.1 p.2) (↑(K ×ˢ L) : Set _) := by
    rintro ⟨s, t⟩ _ ⟨s', t'⟩ _ e
    have e' : F2.joinFace s t = F2.joinFace s' t' := e
    refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun y => ?_)
    · rw [← HXREDJAux.mem_inl' s t x, e', HXREDJAux.mem_inl']
    · rw [← HXREDJAux.mem_inr' s t y, e', HXREDJAux.mem_inr']
  refine ⟨(h0.product h0').image _, ?_, ?_⟩
  · unfold F2.join
    rw [Finset.sum_image hinj, Finset.sum_product, ← h1, ← h1', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hc, pow_add]
  · unfold F2.join
    rw [Finset.sup_image, ← h2, ← h2']
    refine le_antisymm (Finset.sup_le ?_) ?_
    · rintro ⟨s, t⟩ hst
      obtain ⟨hs, ht⟩ := Finset.mem_product.1 hst
      change (F2.joinFace s t).card ≤ _
      rw [hc]
      exact Nat.add_le_add (Finset.le_sup (f := Finset.card) hs) (Finset.le_sup (f := Finset.card) ht)
    · obtain ⟨s, hs, es⟩ := Finset.exists_mem_eq_sup K h0 Finset.card
      obtain ⟨t, ht, et⟩ := Finset.exists_mem_eq_sup L h0' Finset.card
      rw [es, et, ← hc]
      exact Finset.le_sup (f := Finset.card ∘ fun p : Finset V × Finset V' => F2.joinFace p.1 p.2) (Finset.mk_mem_product hs ht)

theorem cnt_orbj {V V' : Type} [LinearOrder V] [LinearOrder V'] (Y : Finset (Finset V)) (Z : Finset (Finset V')) (T : V → V) (T' : V' → V') (hY : ∅ ∈ Y) (hZ : ∅ ∈ Z)
    {e e' : ℤ} {d d' : ℕ} (h1 : Cnt (orbitC Y T) e d) (h2 : Cnt (orbitC Z T') e' d') : Cnt (orbitC (F2.join Y Z) (REDJ.sumMap T T')) (e * e') (d + d') := by
  rw [HXREDJAux.orbj_A Y Z T T' hY hZ]
  exact cnt_image _ _ (HXREDJAux.atomIn_injOn Y Z T T') (cnt_join _ _ h1 h2)

theorem cnt_orbit_image {V V' : Type} [LinearOrder V] [LinearOrder V'] (Y : Finset (Finset V)) (T : V → V) (T' : V' → V') (φ : V → V') (R : Set V)
    (hR : ∀ s ∈ Y, ∀ v ∈ s, v ∈ R) (hTR : ∀ s ∈ Y, ∀ v ∈ s, T v ∈ R) (hinj : Set.InjOn φ R) (hcomm : ∀ s ∈ Y, ∀ v ∈ s, T' (φ v) = φ (T v))
    {e : ℤ} {d : ℕ} (hK : Cnt (orbitC Y T) e d) : Cnt (orbitC (Y.image (Finset.image φ)) T') e d := by
  rw [HXBRGAux.orbitC_image Y T T' φ R hR hTR hinj hcomm]
  refine cnt_image (HXBRGAux.atomMap φ) _ ?_ hK
  intro a ha b hb he
  obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨B', hB, hbB⟩ := Finset.mem_biUnion.1 hb
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ((OrbitApi.mem_orbitC_iff.1 hA).1 haA)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ((OrbitApi.mem_orbitC_iff.1 hB).1 hbB)
  have e : s.image φ = t.image φ := congrArg AtomOf.val he
  rw [(HXBRGAux.image_eq_iff_of_injOn hinj (hR s (OrbitApi.mem_atoms_iff.1 hs).1) (hR t (OrbitApi.mem_atoms_iff.1 ht).1)).1 e]

theorem cnt_point {V : Type} [LinearOrder V] : Cnt ({∅} : Finset (Finset V)) 1 0 :=
  ⟨Finset.singleton_nonempty _, by simp, by simp⟩

theorem cnt_empty {V : Type} [LinearOrder V] (T : V → V) : Cnt (orbitC ({∅} : Finset (Finset V)) T) 1 0 := by
  have hat : atoms ({∅} : Finset (Finset V)) T = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨h1, h2, _⟩ := OrbitApi.mem_atoms_iff.1 hs
    exact h2.ne_empty (Finset.mem_singleton.1 h1)
  have : orbitC ({∅} : Finset (Finset V)) T = {∅} := by
    ext A
    rw [OrbitApi.mem_orbitC_iff, hat, Finset.map_empty, Finset.subset_empty]
    constructor
    · exact fun h => Finset.mem_singleton.2 h.1
    · intro hA
      obtain rfl := Finset.mem_singleton.1 hA
      exact ⟨rfl, by simp⟩
  rw [this]
  exact cnt_point

end Cnt

open HXL85CYC

section Cyc

variable {U : Type} [LinearOrder U] {I : Type} [DecidableEq I] {Y : Finset (Finset U)} {κ : U → I} {π : Equiv.Perm I} {T : U → U}

theorem cnt_cyc (h : Setup Y κ π T) (i : I) (r : ℕ) (hr : 0 < r) (hi : (π ^ r) i = i) (hd : ∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l)
    {e : ℤ} {d : ℕ} (hS : Cnt (orbitC (ovr Y κ {i}) (T^[r])) e d) : Cnt (orbitC (ovr Y κ (cyc π i r)) T) e d := by
  rw [orbitC_cyc h i r hr hi hd]
  refine (cnt_image (spreadA T r) _ ?_ hS)
  have key : ∀ a : AtomOf U, a ∈ (orbitC (ovr Y κ {i}) (T^[r])).biUnion id → part κ i (spreadA T r a).val = a.val := by
    intro a ha
    obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
    exact part_zero h i r hr hd (OrbitApi.mem_atoms_iff.1 (mem_atomsA.1 ((OrbitApi.mem_orbitC_iff.1 hA).1 haA))).1
  intro a ha b hb e
  have e1 := key a ha
  rw [e, key b hb] at e1
  cases a; cases b; exact congrArg AtomOf.mk e1.symm

/-- over two disjoint sets of components that the permutation keeps, the counts multiply -/
theorem cnt_split (h : Setup Y κ π T) (C D : Finset I) (hCD : Disjoint C D) (hC : ∀ i ∈ C, π i ∈ C) (hD : ∀ i ∈ D, π i ∈ D)
    {e e' : ℤ} {d d' : ℕ} (h1 : Cnt (orbitC (ovr Y κ C) T) e d) (h2 : Cnt (orbitC (ovr Y κ D) T) e' d') :
    Cnt (orbitC (ovr Y κ (C ∪ D)) T) (e * e') (d + d') := by
  have hE : ∀ D : Finset I, ∅ ∈ ovr Y κ D := fun D => mem_ovr.2 ⟨h.cx.1, by simp⟩
  have hj := cnt_orbj _ _ _ _ (hE C) (hE D) h1 h2
  let φ : U ⊕ₗ U → U := fun z => Sum.elim id id (ofLex z)
  have hφ : ∀ s t : Finset U, (F2.joinFace s t).image φ = s ∪ t := by
    intro s t
    ext v
    rw [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ((HXREDJAux.mem_inl' _ _ _).1 hz)
      · exact Or.inr ((HXREDJAux.mem_inr' _ _ _).1 hz)
    · rintro (hv | hv)
      · exact ⟨toLex (Sum.inl v), (HXREDJAux.mem_inl' _ _ _).2 hv, rfl⟩
      · exact ⟨toLex (Sum.inr v), (HXREDJAux.mem_inr' _ _ _).2 hv, rfl⟩
  have him : (F2.join (ovr Y κ C) (ovr Y κ D)).image (Finset.image φ) = ovr Y κ (C ∪ D) := by
    ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
      obtain ⟨hs, hsC⟩ := mem_ovr.1 hs
      obtain ⟨ht, htD⟩ := mem_ovr.1 ht
      rw [hφ]
      refine mem_ovr.2 ⟨h.join _ fun i => ?_, fun v hv => ?_⟩
      · by_cases hi : i ∈ C
        · refine h.sub hs fun v hv => ?_
          obtain ⟨hv', e⟩ := mem_part.1 hv
          rcases Finset.mem_union.1 hv' with hv' | hv'
          · exact hv'
          · exact absurd (e ▸ htD v hv') (Finset.disjoint_left.1 hCD hi)
        · refine h.sub ht fun v hv => ?_
          obtain ⟨hv', e⟩ := mem_part.1 hv
          rcases Finset.mem_union.1 hv' with hv' | hv'
          · exact absurd (e ▸ hsC v hv') hi
          · exact hv'
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_union_left _ (hsC v hv)
        · exact Finset.mem_union_right _ (htD v hv)
    · intro hs
      obtain ⟨hs, hsD⟩ := mem_ovr.1 hs
      refine ⟨F2.joinFace (s.filter fun v => κ v ∈ C) (s.filter fun v => κ v ∈ D), (HXREDJAux.mem_jn _ _ _).2
        ⟨_, mem_ovr.2 ⟨h.sub hs (Finset.filter_subset _ _), fun v hv => (Finset.mem_filter.1 hv).2⟩,
          _, mem_ovr.2 ⟨h.sub hs (Finset.filter_subset _ _), fun v hv => (Finset.mem_filter.1 hv).2⟩, rfl⟩, ?_⟩
      rw [hφ, ← Finset.filter_or]
      exact Finset.filter_true_of_mem fun v hv => Finset.mem_union.1 (hsD v hv)
  rw [← him]
  refine cnt_orbit_image _ (REDJ.sumMap T T) T φ
    {z | (∃ x, z = toLex (Sum.inl x) ∧ κ x ∈ C) ∨ (∃ x, z = toLex (Sum.inr x) ∧ κ x ∈ D)} ?_ ?_ ?_ ?_ hj
  · intro z hz v hv
    obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, rfl, (mem_ovr.1 hs).2 x ((HXREDJAux.mem_inl' _ _ _).1 hv)⟩
    · exact Or.inr ⟨y, rfl, (mem_ovr.1 ht).2 y ((HXREDJAux.mem_inr' _ _ _).1 hv)⟩
  · intro z hz v hv
    obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx := (HXREDJAux.mem_inl' _ _ _).1 hv
      refine Or.inl ⟨T x, rfl, ?_⟩
      rw [h.ovr _ (mem_ovr.1 hs).1 _ hx]
      exact hC _ ((mem_ovr.1 hs).2 x hx)
    · have hx := (HXREDJAux.mem_inr' _ _ _).1 hv
      refine Or.inr ⟨T y, rfl, ?_⟩
      rw [h.ovr _ (mem_ovr.1 ht).1 _ hx]
      exact hD _ ((mem_ovr.1 ht).2 y hx)
  · rintro z (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩) z' (⟨x', rfl, hx'⟩ | ⟨x', rfl, hx'⟩) e
    · rw [show x = x' from e]
    · rw [show x = x' from e] at hx
      exact absurd hx' (Finset.disjoint_left.1 hCD hx)
    · rw [show x = x' from e] at hx
      exact absurd hx (Finset.disjoint_left.1 hCD hx')
    · rw [show x = x' from e]
  · intro z _ v _
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rfl

/-- `R` holds one component of each cycle of `π`; the signed number of faces of the orbit complex is the product, and the largest
face the sum, of those of the return maps `T^(r_i)` on the components `i ∈ R`, where `r_i` is the length of the cycle of `i`. -/
theorem cnt_all [Fintype I] (h : Setup Y κ π T) (e : I → ℤ) (d : I → ℕ) : ∀ (n : ℕ) (D R : Finset I), D.card = n → (∀ i ∈ D, π i ∈ D) → R ⊆ D →
    (∀ i ∈ D, ∃! a, a ∈ R ∧ π.SameCycle a i) →
    (∀ i ∈ R, Cnt (orbitC (ovr Y κ {i}) (T^[Function.minimalPeriod π i])) (e i) (d i)) →
    Cnt (orbitC (ovr Y κ D) T) (∏ i ∈ R, e i) (∑ i ∈ R, d i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D R hn hD hRD hR hS
    rcases R.eq_empty_or_nonempty with rfl | ⟨i, hiR⟩
    · have hDe : D = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        obtain ⟨a, ⟨ha, -⟩, -⟩ := hR i hi
        simp at ha
      subst hDe
      have : ovr Y κ ∅ = {∅} := by
        ext s
        rw [mem_ovr, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hs⟩
          exact Finset.eq_empty_of_forall_notMem fun v hv => by simpa using hs v hv
        · rintro rfl; exact ⟨h.cx.1, by simp⟩
      rw [this, Finset.prod_empty, Finset.sum_empty]; exact cnt_empty T
    · have hi : i ∈ D := hRD hiR
      set r := Function.minimalPeriod π i with hrdef
      have hper : i ∈ Function.periodicPts π :=
        Function.Injective.mem_periodicPts π.injective i
      have hr : 0 < r := Function.minimalPeriod_pos_of_mem_periodicPts hper
      have hpow : ∀ k, (π ^ k) i = π^[k] i := fun k => by rw [Equiv.Perm.iterate_eq_pow]
      have hri : (π ^ r) i = i := by rw [hpow]; exact Function.iterate_minimalPeriod
      have hd : ∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l := by
        intro k hk l hl e
        rw [hpow, hpow] at e
        exact Function.iterate_injOn_Iio_minimalPeriod hk hl e
      have hC : ∀ j ∈ cyc π i r, π j ∈ cyc π i r := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
        rw [Finset.mem_range] at hk
        by_cases hk' : k + 1 < r
        · exact Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 hk', by rw [pow_succ']; rfl⟩
        · have : k + 1 = r := by omega
          refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 hr, ?_⟩
          have e : π ((π ^ k) i) = (π ^ (k + 1)) i := by rw [pow_succ']; rfl
          rw [e, this, hri]; rfl
      have hCD : cyc π i r ⊆ D := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
        clear hj hk
        induction k with
        | zero => exact hi
        | succ k ihk => rw [pow_succ']; exact hD _ ihk
      have hiC : i ∈ cyc π i r := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hr, rfl⟩
      have hsc : ∀ j ∈ cyc π i r, π.SameCycle i j := by
        intro j hj
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
        exact ⟨k, by simp⟩
      have hD' : ∀ j ∈ D \ cyc π i r, π j ∈ D \ cyc π i r := by
        intro j hj
        obtain ⟨hjD, hjC⟩ := Finset.mem_sdiff.1 hj
        refine Finset.mem_sdiff.2 ⟨hD j hjD, fun hc => hjC ?_⟩
        have hb : (cyc π i r).image π = cyc π i r :=
          Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hC)
            (le_of_eq (Finset.card_image_of_injective _ π.injective).symm)
        rw [← hb] at hc
        obtain ⟨j', hj', e⟩ := Finset.mem_image.1 hc
        rwa [π.injective e] at hj'
      have hR' : R.erase i ⊆ D \ cyc π i r := by
        intro a ha
        obtain ⟨hai, haR⟩ := Finset.mem_erase.1 ha
        refine Finset.mem_sdiff.2 ⟨hRD haR, fun hc => hai ?_⟩
        exact (hR a (hRD haR)).unique ⟨haR, Equiv.Perm.SameCycle.refl _ _⟩ ⟨hiR, hsc a hc⟩
      have hR2 : ∀ j ∈ D \ cyc π i r, ∃! a, a ∈ R.erase i ∧ π.SameCycle a j := by
        intro j hj
        obtain ⟨hjD, hjC⟩ := Finset.mem_sdiff.1 hj
        obtain ⟨a, ⟨haR, haj⟩, hu⟩ := hR j hjD
        refine ⟨a, ⟨Finset.mem_erase.2 ⟨?_, haR⟩, haj⟩, fun b hb => hu b ⟨(Finset.mem_erase.1 hb.1).2, hb.2⟩⟩
        rintro rfl
        apply hjC
        obtain ⟨k, hk, e⟩ := haj.exists_pow_eq'
        have e2 : (π ^ (k % r)) a = j := by
          rw [← e, hpow, hpow]
          exact Function.iterate_mod_minimalPeriod_eq
        exact Finset.mem_image.2 ⟨k % r, Finset.mem_range.2 (Nat.mod_lt _ hr), e2⟩
      have h1 := cnt_cyc h i r hr hri hd (hS i hiR)
      have h2 := ih (D \ cyc π i r).card (by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCD ⟨i, hiC⟩)) _ (R.erase i) rfl hD' hR' hR2 (fun j hj => hS j (Finset.mem_erase.1 hj).2)
      have h3 := cnt_split h _ _ Finset.disjoint_sdiff hC hD' h1 h2
      rwa [Finset.union_sdiff_of_subset hCD, Finset.mul_prod_erase R e hiR, Finset.add_sum_erase R d hiR] at h3

end Cyc

end ROTLINKS

/-! Part B: the link of a face of a fixed complex, for every set of maps -/

namespace ROTLINKS

open F1 F16 F18 ROTCM ROTHOM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Gen

variable {V : Type} [LinearOrder V]

theorem dim_link_pure {K : Finset (Finset V)} (hK : IsComplex K) (hp : IsPure K) {A : Finset V} (hA : A ∈ K) : dim (link K A) = dim K - A.card := by
  refine le_antisymm (F31.CM.cm_dim_link_le K hK A hA) ?_
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (K.filter (A ⊆ ·)) Finset.card ⟨A, Finset.mem_filter.2 ⟨hA, subset_rfl⟩⟩
  obtain ⟨hFK, hAF⟩ := Finset.mem_filter.1 hF
  have hfac : F ∈ facets K := by
    unfold facets
    refine Finset.mem_filter.2 ⟨hFK, fun t ht hFt => ?_⟩
    exact Finset.eq_of_subset_of_card_le hFt (hmax t (Finset.mem_filter.2 ⟨ht, hAF.trans hFt⟩))
  have h1 := hp F hfac
  have h2 : F \ A ∈ link K A := by
    unfold link
    refine Finset.mem_filter.2 ⟨hK.2 F hFK _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩
    rwa [Finset.sdiff_union_of_subset hAF]
  have h3 : (F \ A).card ≤ (link K A).sup Finset.card := Finset.le_sup (f := Finset.card) h2
  have h4 := Finset.card_sdiff_add_card_eq_card hAF
  rw [← h1]
  unfold dim
  omega

/-- What is claimed for a complex `K`, the number `s` (`s - 1` is the dimension) and the rank `n`:
`K` is pure and Cohen-Macaulay over `ℤ`, `dim K = s - 1`; its reduced Euler number is `-(-1)^s n`; its reduced integer homology in degree `s - 1`
is free of finite rank `n`, and it is zero in each other degree. -/
def CMR (K : Finset (Finset V)) (s n : ℕ) : Prop :=
  (IsPure K ∧ IsCM K ∧ dim K = (s : ℤ) - 1) ∧
  LCTRE.rchi K = -(-1) ^ s * (n : ℤ) ∧
  (Module.Free ℤ (homology K ((s : ℤ) - 1)) ∧ Module.Finite ℤ (homology K ((s : ℤ) - 1)) ∧
    Module.finrank ℤ (homology K ((s : ℤ) - 1)) = n) ∧
  ∀ i : ℤ, i ≠ (s : ℤ) - 1 → Subsingleton (homology K i)

theorem cm_rank {K : Finset (Finset V)} (hCM : IsCM K) {s : ℕ} (hd : dim K = (s : ℤ) - 1) :
    LCTRE.rchi K = -(-1) ^ s * (Module.finrank ℤ (homology K ((s : ℤ) - 1)) : ℤ) := by
  have h1 := LeanExpC235.C235_top_betti _ _ hCM hd
  have h2 : LeanExpC235.redEuler K = LCTRE.rchi K := by
    unfold LeanExpC235.redEuler LCTRE.rchi
    rw [Finset.sum_neg_distrib]
  have h3 : (((((s : ℤ) - 1).negOnePow : ℤˣ)) : ℤ) = -(-1) ^ s := by
    rw [Int.negOnePow_sub, Int.negOnePow_one, Int.negOnePow_def, zpow_natCast]
    simp
  rw [h2, h3] at h1
  rw [h1, ← mul_assoc]
  have h4 : (-(-1 : ℤ) ^ s) * (-(-1) ^ s) = 1 := by
    rw [neg_mul_neg, ← mul_pow]; norm_num
  rw [h4, one_mul]

theorem cmr_of_cm {K : Finset (Finset V)} (hCM : IsCM K) {s : ℕ} (hd : dim K = (s : ℤ) - 1) :
    CMR K s (Module.finrank ℤ (homology K ((s : ℤ) - 1))) := by
  have hf := top_free _ _ (no_faces _ _ hd)
  exact ⟨⟨F10.isPure_of_isCM _ hCM, hCM, hd⟩, cm_rank hCM hd, ⟨hf.1, hf.2, rfl⟩, fun i hi => HXG1DAux.homology_ne_dim _ hCM i (by rw [hd]; exact hi)⟩

theorem rchi_cnt {K : Finset (Finset V)} {e : ℤ} {d : ℕ} (h : Cnt K e d) : LCTRE.rchi K = -e := by
  unfold LCTRE.rchi
  rw [← h.2.1, Finset.sum_neg_distrib]

theorem dim_cnt {K : Finset (Finset V)} {e : ℤ} {d : ℕ} (h : Cnt K e d) : dim K = (d : ℤ) - 1 := by
  unfold dim
  rw [h.2.2]

theorem cnt_self {K : Finset (Finset V)} (h : K.Nonempty) : Cnt K (-LCTRE.rchi K) (K.sup Finset.card) := by
  refine ⟨h, ?_, rfl⟩
  unfold LCTRE.rchi
  rw [Finset.sum_neg_distrib, neg_neg]

/-- the rank from the signed number of faces -/
theorem cmr_of_cnt {K : Finset (Finset V)} (hCM : IsCM K) {s n : ℕ} (h : Cnt K ((-1) ^ s * (n : ℤ)) s) : CMR K s n := by
  have hd := dim_cnt h
  have h0 := cmr_of_cm hCM hd
  have h1 := h0.2.1
  rw [rchi_cnt h, neg_mul] at h1
  have h2 : (n : ℤ) = Module.finrank ℤ (homology K ((s : ℤ) - 1)) :=
    mul_left_cancel₀ (pow_ne_zero s (by norm_num : (-1 : ℤ) ≠ 0)) (neg_injective h1)
  have h3 : n = Module.finrank ℤ (homology K ((s : ℤ) - 1)) := by exact_mod_cast h2
  rw [h3]; exact h0

end Gen

/-- Then `m ≤ s`, and `lk_K(A)` is pure and Cohen-Macaulay over `ℤ` of dimension `s - m - 1`;
its reduced homology is free of finite rank in degree `s - m - 1` and zero elsewhere. -/
theorem link_cm (Q : CoxFactor) (H : Set (ℕ × Q.G)) {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) :
    A.card ≤ Module.finrank ℂ (EC Q.chi H) ∧ ∃ n, CMR (link (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) A) (Module.finrank ℂ (EC Q.chi H) - A.card) n := by
  have hrow := rows_cm Q H
  have hd := dim_eq Q H
  have h1 : A.card ≤ Module.finrank ℂ (EC Q.chi H) := by
    have h2 : A.card ≤ (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)).sup Finset.card := Finset.le_sup (f := Finset.card) hA
    unfold dim at hd
    omega
  refine ⟨h1, _, cmr_of_cm (F12.Struct.isCM_link _ hrow.2.1 A hA) ?_⟩
  rw [dim_link_pure hrow.2.1.1 hrow.1 hA, hd]
  push_cast [h1]
  ring

end ROTLINKS

/-! Part C: the permutation of the components of a face stabiliser -/

namespace ROTLINKS

open F1 F16 F18 ROTCM ROTHOM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Perm

variable (Q : CoxFactor) {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} (hP : IsParaPres Q.cs Q.chi t pres)

include hP in
theorem comm_iota : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y) :=
  fun j k hjk x x' => F18.OptApi.iota_commute Q.cs Q.chi t pres hP hjk x x'

include hP in
theorem pelt_single (c : Fin pres.r) (g : (pres.Q c).G) : pelt pres (Pi.mulSingle c g) = pres.iota c g := by
  rw [F18.OptApi.pelt_eq_noncommPiCoprod pres (comm_iota Q hP), MonoidHom.noncommPiCoprod_mulSingle]

include hP in
theorem mem_stab_iff (g : Q.G) : g ∈ stabF Q.cs t ↔ pres.y⁻¹ * g * pres.y ∈ F16.parabolic Q.cs (⋃ j, Set.range (pres.e j)) := by
  rw [hP.2.2.2.2.2.2, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

include hP in
theorem exists_pelt {g : Q.G} (hg : g ∈ stabF Q.cs t) : ∃ h : ∀ j, (pres.Q j).G, pelt pres h = g := by
  have h := (F18.OptApi.pelt_injective_range Q.cs Q.chi t pres hP).2
  have h2 : g ∈ Set.range (pelt pres) := by rw [h]; exact hg
  exact h2

include hP in
theorem pelt_mem (h : ∀ j, (pres.Q j).G) : pelt pres h ∈ stabF Q.cs t := by
  have h1 := (F18.OptApi.pelt_injective_range Q.cs Q.chi t pres hP).2
  have h2 : pelt pres h ∈ (stabF Q.cs t : Set Q.G) := by rw [← h1]; exact ⟨h, rfl⟩
  exact h2

include hP in
theorem iota_mem (c : Fin pres.r) (g : (pres.Q c).G) : pres.iota c g ∈ stabF Q.cs t := by
  rw [← pelt_single Q hP]; exact pelt_mem Q hP _

include hP in
/-- the stabiliser keeps each factor under conjugation -/
theorem conj_iota {z : Q.G} (hz : z ∈ stabF Q.cs t) (c : Fin pres.r) (x : (pres.Q c).G) : ∃ x', z * pres.iota c x * z⁻¹ = pres.iota c x' := by
  obtain ⟨h, rfl⟩ := exists_pelt Q hP hz
  refine ⟨h c * x * (h c)⁻¹, ?_⟩
  rw [← pelt_single Q hP, ← pelt_single Q hP, F18.OptApi.pelt_eq_noncommPiCoprod pres (comm_iota Q hP), F18.OptApi.pelt_eq_noncommPiCoprod pres (comm_iota Q hP),
    F18.OptApi.pelt_eq_noncommPiCoprod pres (comm_iota Q hP), ← map_mul, ← map_inv, ← map_mul]
  congr 1
  funext j
  by_cases hj : j = c
  · subst hj; simp
  · simp [Pi.mulSingle_eq_of_ne hj]

include hP in

theorem exists_perm (u : Q.G) (hu : ∀ g ∈ stabF Q.cs t, u * g * u⁻¹ ∈ stabF Q.cs t) :
    ∃ π : Equiv.Perm (Fin pres.r), ∀ (c : Fin pres.r) (g : (pres.Q c).G), ∃ g' : (pres.Q (π c)).G, u * pres.iota c g * u⁻¹ = pres.iota (π c) g' := by
  classical
  obtain ⟨hgen, hmat, hcol, hinj, hcross, hiota, hstab⟩ := id hP
  let J : Set Q.B := ⋃ j, Set.range (pres.e j)
  let n : Q.G := pres.y⁻¹ * u * pres.y
  have hn : ∀ i ∈ J, n * Q.cs.simple i * n⁻¹ ∈ F16.parabolic Q.cs J := by
    intro i hi
    have h1 : pres.y * Q.cs.simple i * pres.y⁻¹ ∈ stabF Q.cs t := by
      rw [mem_stab_iff Q hP]
      have : pres.y⁻¹ * (pres.y * Q.cs.simple i * pres.y⁻¹) * pres.y = Q.cs.simple i := by group
      rw [this]
      exact F16.Glue.simple_mem_parabolic Q.cs hi
    have h2 := (mem_stab_iff Q hP _).1 (hu _ h1)
    have e : n * Q.cs.simple i * n⁻¹ = pres.y⁻¹ * (u * (pres.y * Q.cs.simple i * pres.y⁻¹) * u⁻¹) * pres.y := by
      simp only [n]; group
    rw [e]; exact h2
  obtain ⟨q0, ν, hq0, hnq, hν⟩ := F52.LpApi.normalizer_perm_roots Q.cs J n hn
  have h1 : ∀ (c : Fin pres.r) (i : (pres.Q c).B), ∃ x : Σ j, (pres.Q j).B,
      F16.CoxeterSystem.geometricRepresentation Q.cs ν (simpleRoot (pres.e c i)) = simpleRoot (pres.e x.1 x.2) := by
    intro c i
    obtain ⟨i', hi', e⟩ := hν (pres.e c i) (Set.mem_iUnion.2 ⟨c, i, rfl⟩)
    obtain ⟨d, k, rfl⟩ := Set.mem_iUnion.1 hi'
    exact ⟨⟨d, k⟩, e⟩
  choose f hf using h1
  have hconj : ∀ c i, ν * Q.cs.simple (pres.e c i) * ν⁻¹ = Q.cs.simple (pres.e (f c i).1 (f c i).2) := by
    intro c i
    have h2 := F16.Glue.conj_eq_of_root_eq Q.cs (w := ν) (w' := 1) (i := pres.e c i) (j := pres.e (f c i).1 (f c i).2)
      (by rw [hf, F16.Glue.geometricRepresentation_one_apply])
    simpa using h2
  -- neighbours go to the same factor
  have hadj : ∀ c i i', (coxeterGraph (pres.Q c).M).Adj i i' → (f c i).1 = (f c i').1 := by
    intro c i i' hii
    by_contra hne
    have hc := F18.OptApi.simple_commute_of_two Q.cs (hcross _ _ (f c i).2 (f c i').2 hne)
    rw [← hconj, ← hconj] at hc
    have hc2 : Commute (Q.cs.simple (pres.e c i)) (Q.cs.simple (pres.e c i')) := by
      have h3 := hc.eq
      have h4 : ν * (Q.cs.simple (pres.e c i) * Q.cs.simple (pres.e c i')) * ν⁻¹ = ν * (Q.cs.simple (pres.e c i') * Q.cs.simple (pres.e c i)) * ν⁻¹ := by
        calc _ = ν * Q.cs.simple (pres.e c i) * ν⁻¹ * (ν * Q.cs.simple (pres.e c i') * ν⁻¹) := by group
          _ = ν * Q.cs.simple (pres.e c i') * ν⁻¹ * (ν * Q.cs.simple (pres.e c i) * ν⁻¹) := h3
          _ = _ := by group
      exact mul_left_cancel (mul_right_cancel h4)
    have h5 : (Q.cs.simple (pres.e c i) * Q.cs.simple (pres.e c i')) ^ 2 = 1 := by
      rw [hc2.mul_pow, pow_two, pow_two, Q.cs.simple_mul_simple_self, Q.cs.simple_mul_simple_self, one_mul]
    have h6 := orderOf_dvd_of_pow_eq_one h5
    rw [F16.Glue.orderOf_simple_mul_simple, ← hmat] at h6
    obtain ⟨hne', hM⟩ := hii
    have hM2 : (pres.Q c).M i i' ≠ 2 := by
      rcases hM with hM | hM
      · exact hM
      · rwa [(pres.Q c).M.symmetric]
    have hM1 : (pres.Q c).M i i' ≠ 1 := (pres.Q c).M.off_diagonal i i' hne'
    rcases (Nat.dvd_prime Nat.prime_two).1 h6 with h7 | h7
    · exact hM1 h7
    · exact hM2 h7
  have hconst : ∀ c i i', (f c i).1 = (f c i').1 := by
    intro c i i'
    obtain ⟨w⟩ := (pres.Q c).irr.2.preconnected i i'
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj c _ _ h).trans ih
  have hne : ∀ c, Nonempty (pres.Q c).B := fun c => (pres.Q c).irr.1
  let D : Fin pres.r → Fin pres.r := fun c => (f c (hne c).some).1
  have hD : ∀ c i, (f c i).1 = D c := fun c i => hconst c i _
  have hsurj : Function.Surjective D := by
    have hFi : Function.Injective (fun x : Σ j, (pres.Q j).B => f x.1 x.2) := by
      intro x x' e
      have e1 := hf x.1 x.2
      have e2 := hf x'.1 x'.2
      have e' : f x.1 x.2 = f x'.1 x'.2 := e
      rw [e', ← e2] at e1
      have e3 := F16.Glue.geometricRepresentation_apply_injective Q.cs ν e1
      have e4 : pres.e x.1 x.2 = pres.e x'.1 x'.2 := by
        have := Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) e3
        exact this
      exact hinj e4
    have hFs := Finite.injective_iff_surjective.1 hFi
    intro d
    obtain ⟨x, hx⟩ := hFs ⟨d, (hne d).some⟩
    refine ⟨x.1, ?_⟩
    rw [← hD x.1 x.2]
    exact congrArg Sigma.fst hx
  refine ⟨Equiv.ofBijective D (Finite.surjective_iff_bijective.1 hsurj), fun c g => ?_⟩
  change ∃ g' : (pres.Q (D c)).G, u * pres.iota c g * u⁻¹ = pres.iota (D c) g'
  have hz : pres.y * q0 * pres.y⁻¹ ∈ stabF Q.cs t := by
    rw [mem_stab_iff Q hP]
    have : pres.y⁻¹ * (pres.y * q0 * pres.y⁻¹) * pres.y = q0 := by group
    rw [this]; exact hq0
  have hs : ∀ i, ∃ g' : (pres.Q (D c)).G, u * pres.iota c ((pres.Q c).cs.simple i) * u⁻¹ = pres.iota (D c) g' := by
    intro i
    have key : ∀ x : Σ j, (pres.Q j).B, x.1 = D c → ∃ k : (pres.Q (D c)).B, pres.e x.1 x.2 = pres.e (D c) k := by
      rintro ⟨d, k⟩ h2
      dsimp only at h2
      subst h2
      exact ⟨k, rfl⟩
    obtain ⟨k, hk⟩ := key (f c i) (hD c i)
    obtain ⟨x', hx'⟩ := conj_iota Q hP hz (D c) ((pres.Q (D c)).cs.simple k)
    refine ⟨x', ?_⟩
    rw [← hx', hgen, hgen, ← hk, ← hconj]
    have hu' : u = pres.y * (q0 * ν) * pres.y⁻¹ := by
      rw [← hnq]; simp only [n]; group
    rw [hu']; group
  induction g using (pres.Q c).cs.simple_induction_left with
  | one => exact ⟨1, by simp⟩
  | mul_simple_left w i hw =>
    obtain ⟨g1, h1⟩ := hs i
    obtain ⟨g2, h2⟩ := hw
    refine ⟨g1 * g2, ?_⟩
    rw [map_mul, map_mul, ← h1, ← h2]; group

end Perm

end ROTLINKS

/-! Part D: the link of a face of the fixed complex of one map is a product over the cycles of components -/

namespace ROTLINKS

open F1 F16 F18 ROTCM ROTHOM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Defs

/-- **The splitting of the link of a face** `t` of `P(W)`. `pres` writes the stabiliser `P = W_t` of `t` as the direct product of irreducible parabolic subgroups
`P_c = ι_c(Q_c)`; `Φ` maps the vertices of the join of the `P(Q_c)` one-to-one onto the vertices of the link of `t`, it keeps the faces, and it commutes with `P`. -/
structure LinkSplit (Q : CoxFactor) (t : Finset (CPFVtx Q.B)) (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B) : Prop where
  mem : t ∈ cpf Q.cs Q.chi
  para : IsParaPres Q.cs Q.chi t pres
  rank : rankP pres + t.card = Fintype.card Q.B
  bij : Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) t))
  face : ∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) t
  eqv : ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres), Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x)

open Classical in
/-- **The part of the link of `t` over the component `c`**: the faces of the link all of whose vertices are fixed by each of the other factors `P_(c')`, `c' ≠ c`. -/
noncomputable def lkPart (Q : CoxFactor) (t : Finset (CPFVtx Q.B)) (pres : ParaPres Q.B Q.G) (c : Fin pres.r) : Finset (Finset (CPFVtx Q.B)) :=
  (link (cpf Q.cs Q.chi) t).filter fun s => ∀ v ∈ s, ∀ c' ≠ c, ∀ g : (pres.Q c').G, act Q.cs (pres.iota c' g) v = v

end Defs

theorem mem_lkPart {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {c : Fin pres.r} {s : Finset (CPFVtx Q.B)} :
    s ∈ lkPart Q t pres c ↔ s ∈ link (cpf Q.cs Q.chi) t ∧ ∀ v ∈ s, ∀ c' ≠ c, ∀ g : (pres.Q c').G, act Q.cs (pres.iota c' g) v = v := by
  classical
  unfold lkPart
  exact Finset.mem_filter

theorem exists_split (Q : CoxFactor) {t : Finset (CPFVtx Q.B)} (ht : t ∈ cpf Q.cs Q.chi) : ∃ pres Φ, LinkSplit Q t pres Φ := by
  obtain ⟨pres, Φ, h1, h2, h3, h4, h5⟩ := F65.face_link_rev Q t ht
  exact ⟨pres, Φ, ht, h1, h2, h3, h4, h5⟩

/-- only `0` is fixed by the whole group -/
theorem fixed_zero (Q : CoxFactor) {x : Q.B →₀ ℝ} (hx : ∀ g : Q.G, F16.CoxeterSystem.geometricRepresentation Q.cs g x = x) : x = 0 := by
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos Q.cs x hne
  have h2 : ∀ i, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 := by
    intro i
    have h3 := hx (Q.cs.simple i)
    rw [F16.Glue.geometricRepresentation_simple_apply, sub_eq_self] at h3
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 (F16.Glue.simpleRoot_ne_zero i)
  have h5 : F16.CoxeterMatrix.geometricForm Q.M x = 0 := by
    refine Finsupp.lhom_ext fun i b => ?_
    have : (Finsupp.single i b : Q.B →₀ ℝ) = b • simpleRoot i := by
      unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, F16.Glue.geometricForm_comm, h2, smul_zero, LinearMap.zero_apply]
  rw [h5, LinearMap.zero_apply] at h1
  exact lt_irrefl _ h1

theorem pt_ne (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : v.pt ≠ 0 := by
  have h := (F18.JoinApi.mem_verts_iff _ _).1 hv
  exact (pts_indep Q h).ne_zero ⟨v, Finset.mem_singleton_self v⟩

section Split

variable {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

theorem lk_sub {s : Finset (CPFVtx Q.B)} (hs : s ∈ link (cpf Q.cs Q.chi) t) : s ∈ cpf Q.cs Q.chi := ((F1.Sphere.mem_link _ _ _).1 hs).1

include h in
theorem lk_cx : IsComplex (link (cpf Q.cs Q.chi) t) := F1.Sphere.isComplex_link _ _ (F16.CpfApi.cpf_isComplex Q.cs Q.chi) h.mem

include h in
theorem lk_verts {s : Finset (CPFVtx Q.B)} (hs : s ∈ link (cpf Q.cs Q.chi) t) {v : CPFVtx Q.B} (hv : v ∈ s) : v ∈ verts (link (cpf Q.cs Q.chi) t) :=
  (F18.JoinApi.mem_verts_iff _ _).2 ((lk_cx h).2 s hs _ (Finset.singleton_subset_iff.2 hv))

theorem lk_vX {v : CPFVtx Q.B} (hv : v ∈ verts (link (cpf Q.cs Q.chi) t)) : v ∈ verts (cpf Q.cs Q.chi) :=
  (F18.JoinApi.mem_verts_iff _ _).2 (lk_sub ((F18.JoinApi.mem_verts_iff _ _).1 hv))

include h in
/-- a vertex over one component is fixed by the other factors -/
theorem fix_other {x : PVtx pres} (hx : x ∈ verts (cpfP pres)) {c : Fin pres.r} (hc : c ≠ (ofLex x).1) (g : (pres.Q c).G) :
    act Q.cs (pres.iota c g) (Φ x) = Φ x := by
  rw [← pelt_single Q h.para, ← h.eqv _ x hx]
  congr 1
  obtain ⟨j, v, rfl⟩ := F49.ProdApi.exists_toLex x
  change (toLex ⟨j, act (pres.Q j).cs ((Pi.mulSingle c g : ∀ k, (pres.Q k).G) j) v⟩ : PVtx pres) = toLex ⟨j, v⟩
  have hc' : j ≠ c := Ne.symm hc
  rw [Pi.mulSingle_eq_of_ne hc', F18.OptApi.act_one_apply]

include h in
/-- a vertex over one component is moved by an element of its own factor -/
theorem move_own {x : PVtx pres} (hx : x ∈ verts (cpfP pres)) : ∃ g : (pres.Q (ofLex x).1).G, act Q.cs (pres.iota (ofLex x).1 g) (Φ x) ≠ Φ x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j, v, rfl⟩ := F49.ProdApi.exists_toLex x
  have hv := (F49.ProdApi.mem_verts_cpfP j v).1 hx
  have key : ∀ g : (pres.Q j).G, act (pres.Q j).cs g v = v := by
    intro g
    have h1 : act Q.cs (pres.iota j g) (Φ (toLex ⟨j, v⟩)) = Φ (toLex ⟨j, v⟩) := hcon g
    rw [← pelt_single Q h.para, ← h.eqv _ _ hx] at h1
    have e : pact pres (Pi.mulSingle j g) (toLex ⟨j, v⟩) = toLex ⟨j, act (pres.Q j).cs g v⟩ := by
      change (toLex ⟨j, act (pres.Q j).cs ((Pi.mulSingle j g : ∀ k, (pres.Q k).G) j) v⟩ : PVtx pres) = _
      rw [Pi.mulSingle_eq_same]
    rw [e] at h1
    have h2 : (toLex ⟨j, act (pres.Q j).cs g v⟩ : PVtx pres) ∈ verts (cpfP pres) :=
      (F49.ProdApi.mem_verts_cpfP j _).2 (F56.Base.act_mem_verts _ g hv)
    have h3 := toLex.injective (h.bij.2.1 h2 hx h1)
    exact eq_of_heq (Sigma.mk.inj_iff.1 h3).2
  exact pt_ne _ hv (fixed_zero _ fun g => congrArg CPFVtx.pt (key g))

open Classical in
/-- the component of a vertex of the link -/
noncomputable def kap (Φ : PVtx pres → CPFVtx Q.B) (i0 : Fin pres.r) (v : CPFVtx Q.B) : Fin pres.r :=
  if hv : ∃ x ∈ verts (cpfP pres), Φ x = v then (ofLex hv.choose).1 else i0

include h in
theorem kap_eq (i0 : Fin pres.r) {x : PVtx pres} (hx : x ∈ verts (cpfP pres)) : kap Φ i0 (Φ x) = (ofLex x).1 := by
  have hv : ∃ x' ∈ verts (cpfP pres), Φ x' = Φ x := ⟨x, hx, rfl⟩
  unfold kap
  rw [dif_pos hv, h.bij.2.1 hv.choose_spec.1 hx hv.choose_spec.2]

include h in
theorem kap_of (i0 : Fin pres.r) {v : CPFVtx Q.B} (hv : v ∈ verts (link (cpf Q.cs Q.chi) t)) {c : Fin pres.r} {g : (pres.Q c).G}
    (hg : act Q.cs (pres.iota c g) v ≠ v) : kap Φ i0 v = c := by
  obtain ⟨x, hx, rfl⟩ := h.bij.2.2 hv
  rw [kap_eq h i0 hx]
  by_contra hne
  exact hg (fix_other h hx (Ne.symm hne) g)

variable (p : ℕ × Q.G)

theorem rowT_act (g : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    rowT Q.chi p (act Q.cs g v) = act Q.cs (p.2 * g * p.2⁻¹) (rowT Q.chi p v) := by
  have h1 := rowT_mul Q p (0, g) hv
  have h2 := rowT_mul Q (0, p.2 * g * p.2⁻¹) p hv
  have e : ((0 : ℕ) + p.1, p.2 * g * p.2⁻¹ * p.2) = (p.1 + 0, p.2 * g) := by
    rw [inv_mul_cancel_right, zero_add, add_zero]
  dsimp only at h1 h2
  rw [e, h1] at h2
  exact h2

theorem rowT_inj {v w : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) (hw : w ∈ verts (cpf Q.cs Q.chi)) (e : rowT Q.chi p v = rowT Q.chi p w) : v = w :=
  (aut Q p).1.2.1 hv hw e

variable (hT : t.image (rowT Q.chi p) = t)

include h hT in
theorem norm_stab (g : Q.G) (hg : g ∈ stabF Q.cs t) : p.2 * g * p.2⁻¹ ∈ stabF Q.cs t := by
  have hX := F16.CpfApi.cpf_isComplex Q.cs Q.chi
  refine (F18.StabApi.mem_stabF_iff Q.cs Q.chi t h.mem _).2 fun w hw => ?_
  rw [← hT] at hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  rw [← rowT_act p g (face_verts Q h.mem hv), (F18.StabApi.mem_stabF_iff Q.cs Q.chi t h.mem g).1 hg v hv]

include h hT in
theorem lk_image {s : Finset (CPFVtx Q.B)} (hs : s ∈ link (cpf Q.cs Q.chi) t) : s.image (rowT Q.chi p) ∈ link (cpf Q.cs Q.chi) t := by
  obtain ⟨h1, h2, h3⟩ := (F1.Sphere.mem_link _ _ _).1 hs
  refine (F1.Sphere.mem_link _ _ _).2 ⟨face_image Q p h1, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro w hw hwt
    rw [← hT] at hwt
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v', hv', e⟩ := Finset.mem_image.1 hwt
    rw [rowT_inj p (face_verts Q h.mem hv') (face_verts Q h1 hv) e] at hv'
    exact Finset.disjoint_left.1 h2 hv hv'
  · have h4 := face_image Q p h3
    rwa [Finset.image_union, hT] at h4

/-- the rule that ties `π` to the map: `u P_c u⁻¹ ⊆ P_(π c)` -/
def IsCompPerm (Q : CoxFactor) (pres : ParaPres Q.B Q.G) (u : Q.G) (π : Equiv.Perm (Fin pres.r)) : Prop :=
  ∀ (c : Fin pres.r) (g : (pres.Q c).G), ∃ g' : (pres.Q (π c)).G, u * pres.iota c g * u⁻¹ = pres.iota (π c) g'

variable {π : Equiv.Perm (Fin pres.r)} (hπ : IsCompPerm Q pres p.2 π)

include h hT hπ in
theorem setup (i0 : Fin pres.r) : HXL85CYC.Setup (link (cpf Q.cs Q.chi) t) (kap Φ i0) π (rowT Q.chi p) where
  cx := lk_cx h
  join := by
    intro s hs
    have hsv : ∀ v ∈ s, v ∈ verts (link (cpf Q.cs Q.chi) t) := fun v hv =>
      lk_verts h (hs (kap Φ i0 v)) (HXL85CYC.mem_part.2 ⟨hv, rfl⟩)
    have pre : ∀ s' : Finset (CPFVtx Q.B), (∀ v ∈ s', v ∈ verts (link (cpf Q.cs Q.chi) t)) →
        ((verts (cpfP pres)).filter fun x => Φ x ∈ s').image Φ = s' := by
      intro s' hs'
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.1 hx).2
      · intro hv
        obtain ⟨x, hx, rfl⟩ := h.bij.2.2 (hs' v hv)
        exact ⟨x, Finset.mem_filter.2 ⟨hx, hv⟩, rfl⟩
    have h1 : ((verts (cpfP pres)).filter fun x => Φ x ∈ s) ∈ cpfP pres := by
      unfold cpfP
      refine (F18.JoinApi.mem_joinF_iff _ _).2 fun j => ?_
      have h2 : ((verts (cpfP pres)).filter fun x => Φ x ∈ HXL85CYC.part (kap Φ i0) j s) ∈ cpfP pres :=
        (h.face _ (Finset.filter_subset _ _)).2 (by rw [pre _ fun v hv => lk_verts h (hs j) hv]; exact hs j)
      unfold cpfP at h2
      obtain ⟨tj, htj, h3⟩ := (F18.JoinApi.mem_joinF_iff _ _).1 h2 j
      refine ⟨tj, htj, fun v => ?_⟩
      rw [← h3 v, Finset.mem_filter, Finset.mem_filter, HXL85CYC.mem_part]
      constructor
      · rintro ⟨hx, hv⟩; exact ⟨hx, hv, kap_eq h i0 hx⟩
      · rintro ⟨hx, hv, -⟩; exact ⟨hx, hv⟩
    have h4 := (h.face _ (Finset.filter_subset _ _)).1 h1
    rwa [pre s hsv] at h4
  ovr := by
    intro s hs v hv
    have hvl := lk_verts h hs hv
    have hvX := lk_vX hvl
    obtain ⟨x, hx, rfl⟩ := h.bij.2.2 hvl
    obtain ⟨g, hg⟩ := move_own h hx
    obtain ⟨g', hg'⟩ := hπ _ g
    rw [kap_eq h i0 hx]
    refine kap_of h i0 (lk_verts h (lk_image h p hT hs) (Finset.mem_image_of_mem _ hv)) (g := g') ?_
    rw [← hg', ← rowT_act p _ hvX]
    exact fun e => hg (rowT_inj p (F56.Base.act_mem_verts _ _ hvX) hvX e)
  face := fun s hs => lk_image h p hT hs
  inj := fun s hs s' hs' v hv w hw e => rowT_inj p (face_verts Q (lk_sub hs) hv) (face_verts Q (lk_sub hs') hw) e

include h in
theorem ovr_part (i0 c : Fin pres.r) : HXL85CYC.ovr (link (cpf Q.cs Q.chi) t) (kap Φ i0) {c} = lkPart Q t pres c := by
  ext s
  rw [HXL85CYC.mem_ovr, mem_lkPart]
  refine and_congr_right fun hs => forall₂_congr fun v hv => ?_
  have hvl := lk_verts h hs hv
  obtain ⟨x, hx, rfl⟩ := h.bij.2.2 hvl
  rw [Finset.mem_singleton, kap_eq h i0 hx]
  constructor
  · rintro rfl c' hc' g
    exact fix_other h hx hc' g
  · intro hall
    by_contra hne
    obtain ⟨g, hg⟩ := move_own h hx
    exact hg (hall _ hne g)

include h hT hπ in
/-- the count for the orbit complex of the link of `t` -/
theorem cnt_link (R : Finset (Fin pres.r)) (hR : ∀ c, ∃! a, a ∈ R ∧ π.SameCycle a c) (e : Fin pres.r → ℤ) (d : Fin pres.r → ℕ)
    (hS : ∀ c ∈ R, Cnt (orbitC (lkPart Q t pres c) ((rowT Q.chi p)^[Function.minimalPeriod π c])) (e c) (d c)) :
    Cnt (orbitC (link (cpf Q.cs Q.chi) t) (rowT Q.chi p)) (∏ c ∈ R, e c) (∑ c ∈ R, d c) := by
  rcases isEmpty_or_nonempty (Fin pres.r) with hE | ⟨⟨i0⟩⟩
  · have hR0 : R = ∅ := Finset.eq_empty_of_isEmpty R
    have hl : link (cpf Q.cs Q.chi) t = {∅} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨(lk_cx h).1, fun s hs => ?_⟩
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨x, -, -⟩ := h.bij.2.2 (lk_verts h hs hv)
      exact hE.elim (ofLex x).1
    rw [hR0, hl, Finset.prod_empty, Finset.sum_empty]
    exact cnt_empty _
  · have hset := setup h p hT hπ i0
    have hu : HXL85CYC.ovr (link (cpf Q.cs Q.chi) t) (kap Φ i0) Finset.univ = link (cpf Q.cs Q.chi) t := by
      ext s; rw [HXL85CYC.mem_ovr]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Finset.mem_univ _⟩⟩
    have h1 := cnt_all hset e d _ Finset.univ R rfl (fun _ _ => Finset.mem_univ _) (Finset.subset_univ _) (fun c _ => hR c)
      (fun c hc => by rw [ovr_part h]; exact hS c hc)
    rwa [hu] at h1

end Split

end ROTLINKS

/-! Part E: the part of the link over one component is Cohen-Macaulay, and its dimension -/

namespace ROTLINKS

open F1 F16 F18 ROTCM ROTHOM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Gen

variable {V : Type} [LinearOrder V]

/-- a set of maps whose invariant faces are the `T`-invariant faces with a property `P` gives the orbit complex of `T` on the faces with `P` -/
theorem orbitS_sub {Y Y' : Finset (Finset V)} {𝒯 : Set (V → V)} {T : V → V} {P : Finset V → Prop} (hY : ∀ s, s ∈ Y' ↔ s ∈ Y ∧ P s)
    (hI : ∀ s ∈ Y, Inv 𝒯 s ↔ P s ∧ s.image T = s) : orbitS Y 𝒯 = orbitC Y' T := by
  have hat : atomsS Y 𝒯 = atoms Y' T := by
    ext s
    rw [mem_atomsS, OrbitApi.mem_atoms_iff, hY]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨h5, h6⟩ := (hI s h1).1 h3
      exact ⟨⟨h1, h5⟩, h2, h6, fun t ht hts htn htT => h4 t ((hY t).1 ht).1 hts htn ((hI t ((hY t).1 ht).1).2 ⟨((hY t).1 ht).2, htT⟩)⟩
    · rintro ⟨⟨h1, h5⟩, h2, h6, h4⟩
      exact ⟨h1, h2, (hI s h1).2 ⟨h5, h6⟩, fun t ht hts htn htT => h4 t ((hY t).2 ⟨ht, ((hI t ht).1 htT).1⟩) hts htn ((hI t ht).1 htT).2⟩
  ext A
  rw [mem_orbitS, OrbitApi.mem_orbitC_iff, hat, hY]
  refine and_congr_right fun hA => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  rw [← hat] at hA
  exact ((hI _ h).1 (union_inv hA)).1

end Gen

section Lk

variable (Q : CoxFactor)

/-- the link of a face of a fixed complex is the fixed complex of the link -/
theorem link_orbitS (H : Set (ℕ × Q.G)) {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) :
    link (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) A = orbitS (link (cpf Q.cs Q.chi) (A.biUnion AtomOf.val)) (rowT Q.chi '' H) := by
  obtain ⟨p, h1, h2, -⟩ := reduction_proof Q H
  have h3 : orbitS (link (cpf Q.cs Q.chi) (A.biUnion AtomOf.val)) (rowT Q.chi '' H) = orbitS (link (cpf Q.cs Q.chi) (A.biUnion AtomOf.val)) {rowT Q.chi p} := by
    refine orbitS_congr fun s hs => ?_
    rw [inv_singleton, ← h1 s (lk_sub hs)]
    constructor
    · exact fun h q hq => h _ ⟨q, hq, rfl⟩
    · rintro h _ ⟨q, hq, rfl⟩; exact h q hq
  rw [h2] at hA ⊢
  rw [h3, orbitS_singleton]
  exact (F39.Restrict.link_orbitC _ (F16.CpfApi.cpf_isComplex Q.cs Q.chi) _ A hA).1

/-- the pairs `(0, g)` of the elements of `D`, and one more pair `p` -/
def HD (D : Set Q.G) (p : ℕ × Q.G) : Set (ℕ × Q.G) := ((fun g => ((0 : ℕ), g)) '' D) ∪ {p}

theorem inv_HD (D : Set Q.G) (p : ℕ × Q.G) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    Inv (rowT Q.chi '' HD Q D p) s ↔ (∀ v ∈ s, ∀ g ∈ D, act Q.cs g v = v) ∧ s.image (rowT Q.chi p) = s := by
  have h1 := inv_iff_pts Q D hs
  have h2 : (∀ v ∈ s, v.pt ∈ fixSet Q.cs D) ↔ ∀ v ∈ s, ∀ g ∈ D, act Q.cs g v = v :=
    forall₂_congr fun v _ => by
      rw [mem_fixSet]
      exact forall₂_congr fun g _ => (F53.StabApi.act_eq_self_iff Q.cs g v).symm
  rw [← h2, ← h1]
  unfold HD
  rw [Set.image_union, inv_union, Set.image_singleton, inv_singleton]

variable {Q} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

/-- the elements of all factors `P_(c')` -/
def allF (pres : ParaPres Q.B Q.G) : Set Q.G := {z | ∃ (c' : Fin pres.r) (g : (pres.Q c').G), z = pres.iota c' g}

/-- the elements of the factors `P_(c')` with `c' ≠ c` -/
def othF (pres : ParaPres Q.B Q.G) (c : Fin pres.r) : Set Q.G := {z | ∃ c' ≠ c, ∃ g : (pres.Q c').G, z = pres.iota c' g}

include h in
/-- the numbers of the part over `c`, from the two fixed spaces -/
theorem part_dims (c : Fin pres.r) (p : ℕ × Q.G) (hT : t.image (rowT Q.chi p) = t) :
    Module.finrank ℂ (EC Q.chi (HD Q (allF pres) p)) ≤ Module.finrank ℂ (EC Q.chi (HD Q (othF pres c) p)) ∧
    ∃ n, CMR (orbitC (lkPart Q t pres c) (rowT Q.chi p))
      (Module.finrank ℂ (EC Q.chi (HD Q (othF pres c) p)) - Module.finrank ℂ (EC Q.chi (HD Q (allF pres) p))) n := by
  have hX := F16.CpfApi.cpf_isComplex Q.cs Q.chi
  have hfix : ∀ v ∈ t, ∀ (c' : Fin pres.r) (g : (pres.Q c').G), act Q.cs (pres.iota c' g) v = v := fun v hv c' g =>
    (F18.StabApi.mem_stabF_iff Q.cs Q.chi t h.mem _).1 (iota_mem Q h.para c' g) v hv
  have hto : Inv (rowT Q.chi '' HD Q (othF pres c) p) t := (inv_HD Q _ p h.mem).2 ⟨by
    rintro v hv _ ⟨c', -, g, rfl⟩; exact hfix v hv c' g, hT⟩
  obtain ⟨A, hA, hAt⟩ := exists_face hX h.mem hto
  -- the same atoms for the two sets of maps
  have hsame : ∀ b ⊆ t, b ∈ cpf Q.cs Q.chi → (Inv (rowT Q.chi '' HD Q (othF pres c) p) b ↔ Inv (rowT Q.chi '' HD Q (allF pres) p) b) := by
    intro b hb hbX
    rw [inv_HD Q _ p hbX, inv_HD Q _ p hbX]
    refine and_congr_left fun _ => ⟨fun _ => ?_, fun _ => ?_⟩
    · rintro v hv _ ⟨c', g, rfl⟩; exact hfix v (hb hv) c' g
    · rintro v hv _ ⟨c', -, g, rfl⟩; exact hfix v (hb hv) c' g
  have hA' : A ∈ orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' HD Q (allF pres) p) := by
    refine mem_orbitS.2 ⟨fun a ha => ?_, by rw [hAt]; exact h.mem⟩
    have hav := atom_val ((mem_orbitS.1 hA).1 ha)
    have hat : a.val ⊆ t := by rw [← hAt]; exact Finset.subset_biUnion_of_mem AtomOf.val ha
    obtain ⟨h1, h2, h3, h4⟩ := mem_atomsS.1 hav
    refine Finset.mem_map.2 ⟨a.val, mem_atomsS.2 ⟨h1, h2, (hsame _ hat h1).1 h3, fun b hb hba hbn hbT => h4 b hb hba hbn ((hsame b (hba.trans hat) hb).2 hbT)⟩, rfl⟩
  obtain ⟨h1, n, h2⟩ := link_cm Q _ hA
  obtain ⟨h3, n', h4⟩ := link_cm Q _ hA'
  rw [link_orbitS Q _ hA, hAt] at h2
  rw [link_orbitS Q _ hA', hAt] at h4
  have e1 : orbitS (link (cpf Q.cs Q.chi) t) (rowT Q.chi '' HD Q (othF pres c) p) = orbitC (lkPart Q t pres c) (rowT Q.chi p) := by
    refine orbitS_sub (P := fun s => ∀ v ∈ s, ∀ g ∈ othF pres c, act Q.cs g v = v) (fun s => ?_) fun s hs => inv_HD Q _ p (lk_sub hs)
    rw [mem_lkPart]
    refine and_congr_right fun _ => forall₂_congr fun v _ => ⟨?_, ?_⟩
    · rintro h _ ⟨c', hc', g, rfl⟩; exact h c' hc' g
    · intro h c' hc' g; exact h _ ⟨c', hc', g, rfl⟩
  have e2 : orbitS (link (cpf Q.cs Q.chi) t) (rowT Q.chi '' HD Q (allF pres) p) = {∅} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨(orbitS_isComplex (lk_cx h)).1, fun S hS => ?_⟩
    have h5 := mem_orbitS.1 hS
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨h6, ⟨v, hv⟩, h7, -⟩ := mem_atomsS.1 (atom_val (h5.1 ha))
    have h8 := ((inv_HD Q _ p (lk_sub h6)).1 h7).1 v hv
    obtain ⟨x, hx, rfl⟩ := h.bij.2.2 (lk_verts h h6 hv)
    obtain ⟨g, hg⟩ := move_own h hx
    exact hg (h8 _ ⟨_, g, rfl⟩)
  rw [e1] at h2
  rw [e2] at h4
  have h9 := h4.1.2.2
  rw [F16.Glue.dim_singleton_empty] at h9
  have h10 : A.card = Module.finrank ℂ (EC Q.chi (HD Q (allF pres) p)) := by omega
  rw [h10] at h1 h2
  exact ⟨h1, n, h2⟩

end Lk

end ROTLINKS

/-! Part F: the dimension of the part over one component is the dimension of a fixed space on `V_c` -/

namespace ROTLINKS

open F1 F16 F18 ROTCM ROTHOM
open scoped TensorProduct

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Defs

/-- **The complex space of the component** `c`: `(V_c)_ℂ ⊆ V_ℂ` is spanned by the roots `y α_(e_c(i))`, `i ∈ B_c`, of the factor `P_c` -/
noncomputable def VcC (Q : CoxFactor) (pres : ParaPres Q.B Q.G) (c : Fin pres.r) : Submodule ℂ (VC Q.B) :=
  Submodule.span ℂ (Set.range fun i : (pres.Q c).B =>
    (1 : ℂ) ⊗ₜ[ℝ] (F16.CoxeterSystem.geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c i))))

/-- `s_c`: the dimension of the space of the `x ∈ (V_c)_ℂ` with `ζ^(2 j) u x = x`, for `p = (j, u)` -/
noncomputable def sC (Q : CoxFactor) (pres : ParaPres Q.B Q.G) (c : Fin pres.r) (p : ℕ × Q.G) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (linC Q.chi p - 1) ⊓ VcC Q pres c : Submodule ℂ (VC Q.B))

end Defs

section Lin

variable (Q : CoxFactor)

theorem linC_mul (p q : ℕ × Q.G) (x : VC Q.B) : linC Q.chi (p.1 + q.1, p.2 * q.2) x = linC Q.chi p (linC Q.chi q x) := by
  apply (thE Q.B).injective
  rw [thE_lin, thE_lin, thE_lin, rowL_mul]

theorem linA_mul (g g' : Q.G) (x : VC Q.B) : linC Q.chi (0, g * g') x = linC Q.chi (0, g) (linC Q.chi (0, g') x) := linC_mul Q (0, g) (0, g') x

theorem linA_tmul (g : Q.G) (a : ℂ) (v : Q.B →₀ ℝ) :
    linC Q.chi (0, g) (a ⊗ₜ[ℝ] v) = a ⊗ₜ[ℝ] (F16.CoxeterSystem.geometricRepresentation Q.cs g v) := by
  unfold linC
  rw [LinearMap.smul_apply, LinearMap.baseChange_tmul]
  simp

theorem linA_one (x : VC Q.B) : linC Q.chi (0, (1 : Q.G)) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul c v => rw [linA_tmul, F16.Glue.geometricRepresentation_one_apply]

theorem linC_conj (p : ℕ × Q.G) (g : Q.G) (x : VC Q.B) : linC Q.chi p (linC Q.chi (0, g) x) = linC Q.chi (0, p.2 * g * p.2⁻¹) (linC Q.chi p x) := by
  rw [← linC_mul, ← linC_mul]
  dsimp only
  rw [inv_mul_cancel_right, zero_add, add_zero]

theorem mem_ker_lin (p : ℕ × Q.G) (x : VC Q.B) : x ∈ LinearMap.ker (linC Q.chi p - 1) ↔ linC Q.chi p x = x := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

theorem mem_HD (D : Set Q.G) (p : ℕ × Q.G) (x : VC Q.B) : x ∈ EC Q.chi (HD Q D p) ↔ (∀ g ∈ D, linC Q.chi (0, g) x = x) ∧ linC Q.chi p x = x := by
  rw [mem_EC]
  unfold HD
  constructor
  · intro h
    exact ⟨fun g hg => h _ (Or.inl ⟨g, hg, rfl⟩), h _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ q (⟨g, hg, rfl⟩ | hq)
    · exact h1 g hg
    · rw [Set.mem_singleton_iff] at hq; rw [hq]; exact h2

variable {Q} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} (hP : IsParaPres Q.cs Q.chi t pres)

include hP in
/-- a simple reflection of `P_c` moves a vector by a multiple of its root -/
theorem refl_apply (c : Fin pres.r) (i : (pres.Q c).B) (v : Q.B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (pres.iota c ((pres.Q c).cs.simple i)) v =
      v - (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (pres.e c i)) (F16.CoxeterSystem.geometricRepresentation Q.cs pres.y⁻¹ v)) •
        F16.CoxeterSystem.geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c i)) := by
  rw [hP.1, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply,
    map_sub, map_smul, F16.Glue.geometricRepresentation_apply_inv_apply]

include hP in
/-- `g x - x ∈ (V_c)_ℂ` for `g ∈ P_c` -/
theorem sub_mem_VcC (c : Fin pres.r) (g : (pres.Q c).G) (x : VC Q.B) : linC Q.chi (0, pres.iota c g) x - x ∈ VcC Q pres c := by
  induction g using (pres.Q c).cs.simple_induction_left generalizing x with
  | one => rw [map_one, linA_one, sub_self]; exact Submodule.zero_mem _
  | mul_simple_left w i hw =>
    rw [map_mul, linA_mul]
    have h1 : ∀ z : VC Q.B, linC Q.chi (0, pres.iota c ((pres.Q c).cs.simple i)) z - z ∈ VcC Q pres c := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ hx hy
      | tmul a v =>
        rw [linA_tmul, refl_apply hP, ← TensorProduct.tmul_sub, sub_sub_cancel_left, TensorProduct.tmul_neg, TensorProduct.tmul_smul]
        refine Submodule.neg_mem _ ?_
        have e : ∀ (b : ℝ) (w : Q.B →₀ ℝ), b • (a ⊗ₜ[ℝ] w : VC Q.B) = ((b : ℂ) * a) • ((1 : ℂ) ⊗ₜ[ℝ] w) := by
          intro b w
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one, Complex.real_smul]
        rw [e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h2 := Submodule.add_mem _ (h1 (linC Q.chi (0, pres.iota c w) x)) (hw x)
    rwa [sub_add_sub_cancel] at h2

include hP in
/-- the other factors fix `(V_c)_ℂ` -/
theorem fix_VcC {c c' : Fin pres.r} (hc : c' ≠ c) (g : (pres.Q c').G) {x : VC Q.B} (hx : x ∈ VcC Q pres c) : linC Q.chi (0, pres.iota c' g) x = x := by
  have h1 : ∀ (i : (pres.Q c').B) (k : (pres.Q c).B), F16.CoxeterSystem.geometricRepresentation Q.cs (pres.iota c' ((pres.Q c').cs.simple i))
      (F16.CoxeterSystem.geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c k))) = F16.CoxeterSystem.geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c k)) := by
    intro i k
    rw [refl_apply hP, F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, hP.2.2.2.2.1 _ _ i k hc]
    simp
  have h2 : ∀ i : (pres.Q c').B, ∀ x ∈ VcC Q pres c, linC Q.chi (0, pres.iota c' ((pres.Q c').cs.simple i)) x = x := by
    intro i x hx
    unfold VcC at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; dsimp only; rw [linA_tmul, h1]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  induction g using (pres.Q c').cs.simple_induction_left with
  | one => rw [map_one, linA_one]
  | mul_simple_left w i hw => rw [map_mul, linA_mul, hw, h2 i x hx]

/-- the sum of the images under a factor -/
noncomputable def sumF (Q : CoxFactor) (pres : ParaPres Q.B Q.G) (c : Fin pres.r) (x : VC Q.B) : VC Q.B :=
  letI : Fintype (pres.Q c).G := Fintype.ofFinite _
  ∑ g : (pres.Q c).G, linC Q.chi (0, pres.iota c g) x

include hP in
/-- the sum over `P_c` kills `(V_c)_ℂ` -/
theorem sumF_VcC (c : Fin pres.r) {x : VC Q.B} (hx : x ∈ VcC Q pres c) : sumF Q pres c x = 0 := by
  let _ : Fintype (pres.Q c).G := Fintype.ofFinite _
  unfold VcC at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    dsimp only
    have h1 : linC Q.chi (0, pres.iota c ((pres.Q c).cs.simple k)) ((1 : ℂ) ⊗ₜ[ℝ] (F16.CoxeterSystem.geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c k)))) =
        -((1 : ℂ) ⊗ₜ[ℝ] (F16.CoxeterSystem.geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c k)))) := by
      rw [linA_tmul, refl_apply hP, F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricForm_simpleRoot_self, ← TensorProduct.tmul_neg]
      congr 1
      module
    set x := (1 : ℂ) ⊗ₜ[ℝ] (F16.CoxeterSystem.geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c k))) with hxdef
    have h2 : sumF Q pres c x = -sumF Q pres c x := by
      calc sumF Q pres c x = ∑ g : (pres.Q c).G, linC Q.chi (0, pres.iota c (g * (pres.Q c).cs.simple k)) x := by
            unfold sumF
            exact (Equiv.sum_comp (Equiv.mulRight ((pres.Q c).cs.simple k)) (fun g => linC Q.chi (0, pres.iota c g) x)).symm
        _ = ∑ g : (pres.Q c).G, -linC Q.chi (0, pres.iota c g) x := Finset.sum_congr rfl fun g _ => by rw [map_mul, linA_mul, h1, map_neg]
        _ = -sumF Q pres c x := by unfold sumF; rw [Finset.sum_neg_distrib]
    have h3 : (2 : ℂ) • sumF Q pres c x = 0 := by
      rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  | zero => unfold sumF; exact Finset.sum_eq_zero fun g _ => map_zero _
  | add x y _ _ hx hy =>
    have : sumF Q pres c (x + y) = sumF Q pres c x + sumF Q pres c y := by
      unfold sumF; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ => map_add _ _ _
    rw [this, hx, hy, add_zero]
  | smul a x _ hx =>
    have : sumF Q pres c (a • x) = a • sumF Q pres c x := by
      unfold sumF; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun g _ => map_smul _ _ _
    rw [this, hx, smul_zero]

include hP in
/-- the fixed space of `p` and the other factors is the direct sum of the fixed space of `p` and all factors, and the fixed space of `p`
on `(V_c)_ℂ` -/
theorem dim_split (c : Fin pres.r) (p : ℕ × Q.G) (hp : ∀ g : (pres.Q c).G, ∃ g', p.2 * pres.iota c g * p.2⁻¹ = pres.iota c g') :
    Module.finrank ℂ (EC Q.chi (HD Q (othF pres c) p)) = Module.finrank ℂ (EC Q.chi (HD Q (allF pres) p)) + sC Q pres c p := by
  let _ : Fintype (pres.Q c).G := Fintype.ofFinite _
  have hinj : Function.Injective (pres.iota c) := hP.2.2.2.2.2.1 c
  have hN0 : (Fintype.card (pres.Q c).G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hNfix : ∀ x : VC Q.B, (∀ g : (pres.Q c).G, linC Q.chi (0, pres.iota c g) x = x) → sumF Q pres c x = (Fintype.card (pres.Q c).G : ℂ) • x := by
    intro x hx
    unfold sumF
    rw [Finset.sum_congr rfl fun g _ => hx g, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hsup : EC Q.chi (HD Q (othF pres c) p) = EC Q.chi (HD Q (allF pres) p) ⊔ (LinearMap.ker (linC Q.chi p - 1) ⊓ VcC Q pres c) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨h1, h2⟩ := (mem_HD Q _ p x).1 hx
      let x0 : VC Q.B := (Fintype.card (pres.Q c).G : ℂ)⁻¹ • sumF Q pres c x
      have a1 : ∀ g : (pres.Q c).G, linC Q.chi (0, pres.iota c g) (sumF Q pres c x) = sumF Q pres c x := by
        intro g
        unfold sumF
        rw [map_sum]
        refine (Finset.sum_congr rfl fun g' _ => ?_).trans (Equiv.sum_comp (Equiv.mulLeft g) (fun g' => linC Q.chi (0, pres.iota c g') x))
        rw [← linA_mul, ← map_mul]; rfl
      have a2 : ∀ c' ≠ c, ∀ g : (pres.Q c').G, linC Q.chi (0, pres.iota c' g) (sumF Q pres c x) = sumF Q pres c x := by
        intro c' hc' g
        unfold sumF
        rw [map_sum]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [← linA_mul, (F18.OptApi.iota_commute Q.cs Q.chi t pres hP hc' g g').eq, linA_mul, h1 _ ⟨c', hc', g, rfl⟩]
      have a3 : linC Q.chi p (sumF Q pres c x) = sumF Q pres c x := by
        choose σ hσ using hp
        have hσi : Function.Injective σ := by
          intro g g' e
          have e1 := hσ g
          rw [e, ← hσ g'] at e1
          exact hinj (mul_left_cancel (mul_right_cancel e1))
        have hσb : Function.Bijective σ := Finite.injective_iff_bijective.1 hσi
        unfold sumF
        rw [map_sum]
        refine (Finset.sum_congr rfl fun g' _ => ?_).trans (Equiv.sum_comp (Equiv.ofBijective σ hσb) (fun g' => linC Q.chi (0, pres.iota c g') x))
        rw [linC_conj, hσ, h2]; rfl
      have b1 : x0 ∈ EC Q.chi (HD Q (allF pres) p) := by
        refine Submodule.smul_mem _ _ ((mem_HD Q _ p _).2 ⟨?_, a3⟩)
        rintro _ ⟨c', g, rfl⟩
        by_cases hc' : c' = c
        · subst hc'; exact a1 g
        · exact a2 c' hc' g
      have b2 : x - x0 ∈ LinearMap.ker (linC Q.chi p - 1) ⊓ VcC Q pres c := by
        refine Submodule.mem_inf.2 ⟨?_, ?_⟩
        · rw [mem_ker_lin, map_sub, h2]
          congr 1
          change linC Q.chi p (_ • _) = _
          rw [map_smul, a3]
        · have e : x - x0 = -((Fintype.card (pres.Q c).G : ℂ)⁻¹ • ∑ g : (pres.Q c).G, (linC Q.chi (0, pres.iota c g) x - x)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul, inv_mul_cancel₀ hN0, one_smul, neg_sub]
            rfl
          rw [e]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => sub_mem_VcC hP c g x))
      have : x = x0 + (x - x0) := by abel
      rw [this]
      exact Submodule.add_mem_sup b1 b2
    · refine sup_le (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨h1, h2⟩ := (mem_HD Q _ p x).1 hx
        refine (mem_HD Q _ p x).2 ⟨?_, h2⟩
        rintro _ ⟨c', -, g, rfl⟩; exact h1 _ ⟨c', g, rfl⟩
      · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
        refine (mem_HD Q _ p x).2 ⟨?_, (mem_ker_lin Q p x).1 h1⟩
        rintro _ ⟨c', hc', g, rfl⟩; exact fix_VcC hP hc' g h2
  have hinf : EC Q.chi (HD Q (allF pres) p) ⊓ (LinearMap.ker (linC Q.chi p - 1) ⊓ VcC Q pres c) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
    have h3 := hNfix x fun g => ((mem_HD Q _ p x).1 h1).1 _ ⟨c, g, rfl⟩
    rw [sumF_VcC hP c (Submodule.mem_inf.1 h2).2] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left hN0
  have h := Submodule.finrank_sup_add_finrank_inf_eq (EC Q.chi (HD Q (allF pres) p)) (LinearMap.ker (linC Q.chi p - 1) ⊓ VcC Q pres c)
  rw [hinf, finrank_bot, add_zero, ← hsup] at h
  exact h

end Lin

/-- Then the fixed complex of the part over `c` is pure and
Cohen-Macaulay over `ℤ`, its dimension is `s_c - 1`, and its reduced homology is free in degree `s_c - 1` and zero elsewhere. -/
theorem part_cm {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ) (c : Fin pres.r)
    (p : ℕ × Q.G) (hT : t.image (rowT Q.chi p) = t) (hp : ∀ g : (pres.Q c).G, ∃ g', p.2 * pres.iota c g * p.2⁻¹ = pres.iota c g') :
    ∃ n, CMR (orbitC (lkPart Q t pres c) (rowT Q.chi p)) (sC Q pres c p) n := by
  obtain ⟨-, n, h1⟩ := part_dims h c p hT
  rw [dim_split h.para c p hp, Nat.add_sub_cancel_left] at h1
  exact ⟨n, h1⟩

end ROTLINKS

namespace ROTLINKS

open F1 F16 F18 ROTCM ROTHOM
open scoped TensorProduct

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Defs

/-- the pair of the power `T^r` of `T = R^j ∘ u`, `p = (j, u)` -/
def powP {W : Type} [Group W] (p : ℕ × W) (r : ℕ) : ℕ × W := (p.1 * r, p.2 ^ r)

/-- `R` holds exactly one element of each cycle of `π` -/
def IsReps {n : ℕ} (π : Equiv.Perm (Fin n)) (R : Finset (Fin n)) : Prop := ∀ c, ∃! a, a ∈ R ∧ π.SameCycle a c

def LINKS : Prop :=
  ∀ (Q : CoxFactor) (H : Set (ℕ × Q.G)) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H) →
    A.card ≤ Module.finrank ℂ (EC Q.chi H) ∧ ∃ n, CMR (link (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) A) (Module.finrank ℂ (EC Q.chi H) - A.card) n

/-- for each face `t` of `P(W)` the stabiliser is a product `∏ P_c` as in `LinkSplit`; if `T = R^j ∘ u` keeps `t`, then `u` permutes the `P_c`,
by a permutation `π` that has a set `R` with one element of each cycle. -/
def SPLITS : Prop :=
  ∀ (Q : CoxFactor) (t : Finset (CPFVtx Q.B)), t ∈ cpf Q.cs Q.chi →
    ∃ pres Φ, LinkSplit Q t pres Φ ∧ ∀ (j : ℕ) (u : Q.G), t.image (rowT Q.chi (j, u)) = t →
      ∃ π, IsCompPerm Q pres u π ∧ ∃ R, IsReps π R

def PRODUCT : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)) →
    ∀ pres Φ, LinkSplit Q (A.biUnion AtomOf.val) pres Φ → ∀ π, IsCompPerm Q pres u π →
      ∃ n : Fin pres.r → ℕ,
        (∀ c, CMR (orbitC (lkPart Q (A.biUnion AtomOf.val) pres c) ((rowT Q.chi (j, u))^[Function.minimalPeriod π c]))
          (sC Q pres c (powP (j, u) (Function.minimalPeriod π c))) (n c)) ∧
        ∀ R, IsReps π R →
          A.card + ∑ c ∈ R, sC Q pres c (powP (j, u) (Function.minimalPeriod π c)) = Module.finrank ℂ (LinearMap.ker (linC Q.chi (j, u) - 1)) ∧
          CMR (link (orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u))) A) (Module.finrank ℂ (LinearMap.ker (linC Q.chi (j, u) - 1)) - A.card) (∏ c ∈ R, n c)

/-- the return map of `T = R^j ∘ u` on the part over `c` is a map `R_c^k ∘ w` of `P(Q_c)`, where `Q_c` is the component -/
def IsRowAt (Q : CoxFactor) (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B) (T : CPFVtx Q.B → CPFVtx Q.B) (c : Fin pres.r) : Prop :=
  ∃ (k : ℕ) (w : (pres.Q c).G), ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
    T (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, rowT (pres.Q c).chi (k, w) v⟩)

/-- the formula of the link statement for one face `A`: `m + ∑ s_c = s`, and the link is Cohen-Macaulay of dimension `s - m - 1` with top rank `∏ (h_c + 1)^(s_c)` -/
def FormAt (Q : CoxFactor) (j : ℕ) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))) (pres : ParaPres Q.B Q.G) (π : Equiv.Perm (Fin pres.r)) (R : Finset (Fin pres.r)) : Prop :=
  A.card + ∑ c ∈ R, sC Q pres c (powP (j, u) (Function.minimalPeriod π c)) = Module.finrank ℂ (LinearMap.ker (linC Q.chi (j, u) - 1)) ∧
  CMR (link (orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u))) A) (Module.finrank ℂ (LinearMap.ker (linC Q.chi (j, u) - 1)) - A.card)
    (∏ c ∈ R, ((pres.Q c).chi.order + 1) ^ sC Q pres c (powP (j, u) (Function.minimalPeriod π c)))

def ROWFORM : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)) →
    ∀ pres Φ, LinkSplit Q (A.biUnion AtomOf.val) pres Φ → ∀ π, IsCompPerm Q pres u π → ∀ R, IsReps π R →
      (∀ c ∈ R, sC Q pres c (powP (j, u) (Function.minimalPeriod π c)) = 0 ∨ IsRowAt Q pres Φ ((rowT Q.chi (j, u))^[Function.minimalPeriod π c]) c) →
        FormAt Q j u A pres π R

/-- `j = 0` is the case of a map `T = u ∈ W` -/
def PERIODFORM : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)) →
    ∀ pres Φ, LinkSplit Q (A.biUnion AtomOf.val) pres Φ → ∀ π, IsCompPerm Q pres u π → ∀ R, IsReps π R →
      (∀ c ∈ R, Q.chi.order + 2 ∣ j * Function.minimalPeriod π c) → FormAt Q j u A pres π R

/-- the product is over all components -/
def WFORM : Prop :=
  ∀ (Q : CoxFactor) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ orbitC (cpf Q.cs Q.chi) (act Q.cs u) →
    ∀ pres Φ, LinkSplit Q (A.biUnion AtomOf.val) pres Φ →
      A.card + ∑ c, sC Q pres c (0, u) = Module.finrank ℂ (LinearMap.ker (linC Q.chi (0, u) - 1)) ∧
      CMR (link (orbitC (cpf Q.cs Q.chi) (act Q.cs u)) A) (Module.finrank ℂ (LinearMap.ker (linC Q.chi (0, u) - 1)) - A.card)
        (∏ c, ((pres.Q c).chi.order + 1) ^ sC Q pres c (0, u))

/-- if `T = R^j ∘ u` keeps the face `t` and `u` normalises `P_c`, then the reduced Euler number of the fixed complex of the part
over `c` is `-(-h_c - 1)^(s_c)`. This is NOT proved here. -/
def ONECOMP : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (t : Finset (CPFVtx Q.B)) (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B), LinkSplit Q t pres Φ →
    t.image (rowT Q.chi (j, u)) = t → ∀ c, (∀ g : (pres.Q c).G, ∃ g', u * pres.iota c g * u⁻¹ = pres.iota c g') →
      LCTRE.rchi (orbitC (lkPart Q t pres c) (rowT Q.chi (j, u))) = -(-((pres.Q c).chi.order : ℤ) - 1) ^ sC Q pres c (j, u)

/-- `R_c^k ∘ w ∘ δ` with a diagram automorphism `δ` of `Q_c` that keeps the colours -/
def IsExtRowAt (Q : CoxFactor) (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B) (T : CPFVtx Q.B → CPFVtx Q.B) (c : Fin pres.r) : Prop :=
  ∃ (k : ℕ) (w : (pres.Q c).G) (δ : Equiv.Perm (pres.Q c).B), IsColDiag (pres.Q c) δ ∧ ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
    T (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, rowT (pres.Q c).chi (k, w) (dact δ v)⟩)

/-- first half of the open input: a map `T = R^j ∘ u` that keeps `t`, with `u` normalising `P_c`, acts on the part over `c` as an extended rotation. NOT proved here. -/
def RETURNS : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (t : Finset (CPFVtx Q.B)) (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B), LinkSplit Q t pres Φ →
    t.image (rowT Q.chi (j, u)) = t → ∀ c, (∀ g : (pres.Q c).G, ∃ g', u * pres.iota c g * u⁻¹ = pres.iota c g') → IsExtRowAt Q pres Φ (rowT Q.chi (j, u)) c

/-- second half of the open input, the count for the extended rotations of ONE irreducible group: `K` has the reduced Euler number `-(-h - 1)^(dim K + 1)`. NOT proved here for `δ ≠ 1`. -/
def TWISTS : Prop :=
  ∀ (Q : CoxFactor) (k : ℕ) (w : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ∀ s : ℕ,
    dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = (s : ℤ) - 1 →
      LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = -(-(Q.chi.order : ℤ) - 1) ^ s

def LINKFORM : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)) →
    ∀ pres Φ, LinkSplit Q (A.biUnion AtomOf.val) pres Φ → ∀ π, IsCompPerm Q pres u π → ∀ R, IsReps π R → FormAt Q j u A pres π R

/-- Source. Lemma 9.5 of "Cluster parking functions and the doubled cluster fan" (the member `SPLITS`), and a part of Theorem 9.7 and of Example 9.8 of the same paper (the other members).

Hand proof. Let `T = R^j u`, `s` the dimension of the space of its fixed vectors, and `A` a face of the orbit complex of `T`; its orbits form a face `t` of the parking complex with `T t = t`.
`LINKS`: the orbit complex is Cohen-Macaulay of dimension `s-1`, and a link in a Cohen-Macaulay complex is Cohen-Macaulay; its dimension is `s - |A| - 1`, and its homology is free and only in the top degree.
`SPLITS`: the stabiliser of `t` is a parabolic subgroup, so it is a product of irreducible groups `P_c`, and the link of `t` is, with the action of the stabiliser, the join of the parking complexes of the `P_c`. If `T t = t`, then `u`
normalises the stabiliser; conjugation with `u` permutes the irreducible factors. Choose one factor in each cycle of this permutation.
`PRODUCT`: `T` permutes the factors of the join. A face that `T` keeps is given by its part over one factor in each cycle, and this part is kept by the power `T^r` that returns to the factor for the first time. So the orbit complex of the link is a join of
the orbit complexes of the return maps, one for each cycle. The ranks of the top homology multiply, and the dimensions add up: `|A| + sum s_c = s`.
`ROWFORM`: if the return map acts on the factor as a power of its rotation times an element of the factor, then the known Euler number for such maps gives the rank `(h_c + 1)^(s_c)`. If `s_c = 0`, the part is the complex with the empty face only and
the rank is 1.
`PERIODFORM`: if `h+2` divides `j r`, then `T^r` is the action of `u^r`, an element of the stabiliser, so `ROWFORM` applies. `WFORM`: for `j = 0` the element `u` is in the stabiliser, each factor is its own cycle, and the product is over all factors.
The last two members are implications: the general formula follows if the Euler number of each return map is `-(-h_c - 1)^(s_c)`; and this follows if each return map is a rotation with an element of the factor and a diagram automorphism, and if the count for such
maps is known. The hypotheses of these implications are not proved in this statement.

Fidelity. Lemma 9.5 is stated for the stabiliser as a product of irreducible parabolic subgroups with an equivariant bijection on the vertices of the link that keeps the faces. Of Theorem 9.7 this statement has the full formula only under the conditions of `ROWFORM`,
`PERIODFORM` and `WFORM`; in general it has the product of the ranks and the reduction to the count for one irreducible group. `k` and `j` are natural numbers, with the sign `+` in the exponent of the rotation number. -/
def UNIT_ROTLINKS : Prop := LINKS ∧ SPLITS ∧ PRODUCT ∧ ROWFORM ∧ PERIODFORM ∧ WFORM ∧ (ONECOMP → LINKFORM) ∧ (RETURNS → TWISTS → ONECOMP)

end Defs

section Proofs

variable {Q : CoxFactor}

theorem rowT_zero_one (v : CPFVtx Q.B) : rowT Q.chi (0, 1) v = v := F18.OptApi.act_one_apply Q.cs v

theorem rowT_pow (p : ℕ × Q.G) (r : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : (rowT Q.chi p)^[r] v = rowT Q.chi (powP p r) v := by
  induction r with
  | zero =>
    unfold powP
    rw [Function.iterate_zero_apply, mul_zero, pow_zero, rowT_zero_one]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, ← rowT_mul Q p (powP p r) hv]
    unfold powP
    congr 2
    · dsimp only; ring
    · dsimp only; rw [pow_succ']

theorem image_pow (p : ℕ × Q.G) (r : ℕ) {t : Finset (CPFVtx Q.B)} (ht : t ∈ cpf Q.cs Q.chi) (hT : t.image (rowT Q.chi p) = t) :
    t.image (rowT Q.chi (powP p r)) = t := by
  calc t.image (rowT Q.chi (powP p r)) = t.image ((rowT Q.chi p)^[r]) := Finset.image_congr fun v hv => (rowT_pow p r (face_verts Q ht hv)).symm
    _ = t := HXL85CYC.inv_iter hT r

theorem conj_pow {pres : ParaPres Q.B Q.G} {u : Q.G} {π : Equiv.Perm (Fin pres.r)} (hπ : IsCompPerm Q pres u π) (c : Fin pres.r) (r : ℕ) (g : (pres.Q c).G) :
    ∃ g' : (pres.Q ((π ^ r) c)).G, u ^ r * pres.iota c g * (u ^ r)⁻¹ = pres.iota ((π ^ r) c) g' := by
  induction r with
  | zero => exact ⟨g, by rw [pow_zero, one_mul, inv_one, mul_one]; rfl⟩
  | succ r ih =>
    obtain ⟨g1, h1⟩ := ih
    obtain ⟨g2, h2⟩ := hπ _ g1
    have e : (π ^ (r + 1)) c = π ((π ^ r) c) := by rw [pow_succ']; rfl
    rw [e]
    refine ⟨g2, ?_⟩
    rw [← h2, ← h1, pow_succ']; group

theorem conj_period {pres : ParaPres Q.B Q.G} {u : Q.G} {π : Equiv.Perm (Fin pres.r)} (hπ : IsCompPerm Q pres u π) (c : Fin pres.r) (g : (pres.Q c).G) :
    ∃ g' : (pres.Q c).G, u ^ Function.minimalPeriod π c * pres.iota c g * (u ^ Function.minimalPeriod π c)⁻¹ = pres.iota c g' := by
  have h := conj_pow hπ c (Function.minimalPeriod π c) g
  have e : (π ^ Function.minimalPeriod π c) c = c := by
    rw [← Equiv.Perm.iterate_eq_pow]; exact Function.iterate_minimalPeriod
  rwa [e] at h

theorem part_congr {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} (c : Fin pres.r) (p : ℕ × Q.G) (r : ℕ) :
    orbitC (lkPart Q t pres c) ((rowT Q.chi p)^[r]) = orbitC (lkPart Q t pres c) (rowT Q.chi (powP p r)) :=
  HXL85CYC.orbitC_congr _ _ _ fun s hs v hv => rowT_pow p r (face_verts Q (lk_sub (mem_lkPart.1 hs).1) hv)

theorem mem_orbit {p : ℕ × Q.G} {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi p)) :
    A.biUnion AtomOf.val ∈ cpf Q.cs Q.chi ∧ (A.biUnion AtomOf.val).image (rowT Q.chi p) = A.biUnion AtomOf.val := by
  rw [← orbitS_singleton, mem_orbitS] at hA
  exact ⟨hA.2, inv_singleton.1 (union_inv hA.1)⟩

theorem cmr_cnt {V : Type} [LinearOrder V] {K : Finset (Finset V)} {s n : ℕ} (h : CMR K s n) : Cnt K ((-1) ^ s * (n : ℤ)) s := by
  have h1 := cnt_self (K := K) ⟨∅, h.1.2.1.1.1⟩
  have h2 := h.1.2.2
  rw [h.2.1] at h1
  have h3 : K.sup Finset.card = s := by unfold dim at h2; omega
  rw [h3] at h1
  convert h1 using 1
  ring

theorem links_proof : LINKS := fun Q H A hA => link_cm Q H hA

theorem exists_reps {n : ℕ} (π : Equiv.Perm (Fin n)) : ∃ R, IsReps π R := by
  classical
  let S := Equiv.Perm.SameCycle.setoid π
  have h1 : ∀ c : Fin n, π.SameCycle (Quotient.mk S c).out c := fun c => Quotient.exact (Quotient.out_eq (Quotient.mk S c))
  refine ⟨Finset.univ.image fun c => (Quotient.mk S c).out, fun c => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ c), h1 c⟩, ?_⟩⟩
  rintro a ⟨ha, hac⟩
  obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 ha
  have h2 : Quotient.mk S c' = Quotient.mk S c := Quotient.sound ((h1 c').symm.trans hac)
  rw [h2]

theorem splits_proof : SPLITS := by
  intro Q t ht
  obtain ⟨pres, Φ, h⟩ := exists_split Q ht
  refine ⟨pres, Φ, h, fun j u hT => ?_⟩
  obtain ⟨π, hπ⟩ := exists_perm Q h.para u fun g hg => norm_stab h (j, u) hT g hg
  exact ⟨π, hπ, exists_reps π⟩

theorem product_proof : PRODUCT := by
  intro Q j u A hA pres Φ h π hπ
  obtain ⟨ht, hT⟩ := mem_orbit hA
  have h1 : ∀ c, ∃ n, CMR (orbitC (lkPart Q (A.biUnion AtomOf.val) pres c) ((rowT Q.chi (j, u))^[Function.minimalPeriod π c]))
      (sC Q pres c (powP (j, u) (Function.minimalPeriod π c))) n := by
    intro c
    rw [part_congr]
    exact part_cm h c _ (image_pow _ _ ht hT) (conj_period hπ c)
  choose n hn using h1
  refine ⟨n, hn, fun R hR => ?_⟩
  have h2 := cnt_link h (j, u) hT hπ R hR _ _ (fun c _ => cmr_cnt (hn c))
  have hA' := hA
  rw [← orbitS_singleton, ← Set.image_singleton] at hA'
  obtain ⟨h3, n', h4⟩ := link_cm Q {(j, u)} hA'
  rw [Set.image_singleton, orbitS_singleton, EC_single] at h4
  rw [EC_single] at h3
  rw [← (F39.Restrict.link_orbitC _ (F16.CpfApi.cpf_isComplex Q.cs Q.chi) _ A hA).1] at h2
  have h5 := h4.1.2.2
  rw [dim_cnt h2] at h5
  have h6 : ∑ c ∈ R, sC Q pres c (powP (j, u) (Function.minimalPeriod π c)) = Module.finrank ℂ (LinearMap.ker (linC Q.chi (j, u) - 1)) - A.card := by omega
  refine ⟨by omega, ?_⟩
  rw [← h6]
  refine cmr_of_cnt h4.1.2.1 ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h2
  rw [Nat.cast_prod]
  exact h2

/-- the rank of the part over `c` when its Euler number is known -/
theorem rank_of_rchi {V : Type} [LinearOrder V] {K : Finset (Finset V)} {s n h : ℕ} (hK : CMR K s n) (h1 : LCTRE.rchi K = -(-(h : ℤ) - 1) ^ s) : n = (h + 1) ^ s := by
  rw [hK.2.1] at h1
  have h2 : (-(h : ℤ) - 1) ^ s = (-1) ^ s * ((h : ℤ) + 1) ^ s := by rw [← mul_pow]; congr 1; ring
  rw [h2, neg_mul] at h1
  have h3 : (n : ℤ) = ((h : ℤ) + 1) ^ s := mul_left_cancel₀ (pow_ne_zero s (by norm_num : (-1 : ℤ) ≠ 0)) (neg_injective h1)
  exact_mod_cast h3

/-- the formula follows from the Euler numbers of the parts -/
theorem form_of_rchi {j : ℕ} {u : Q.G} {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)))
    {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q (A.biUnion AtomOf.val) pres Φ) {π : Equiv.Perm (Fin pres.r)} (hπ : IsCompPerm Q pres u π)
    {R : Finset (Fin pres.r)} (hR : IsReps π R)
    (hc : ∀ c ∈ R, LCTRE.rchi (orbitC (lkPart Q (A.biUnion AtomOf.val) pres c) (rowT Q.chi (powP (j, u) (Function.minimalPeriod π c)))) =
      -(-((pres.Q c).chi.order : ℤ) - 1) ^ sC Q pres c (powP (j, u) (Function.minimalPeriod π c))) : FormAt Q j u A pres π R := by
  obtain ⟨n, hn, h1⟩ := product_proof Q j u A hA pres Φ h π hπ
  obtain ⟨h2, h3⟩ := h1 R hR
  refine ⟨h2, ?_⟩
  rw [Finset.prod_congr rfl fun c hcR => rank_of_rchi (hn c) (by rw [part_congr]; exact hc c hcR)] at h3
  exact h3

/-- the part over `c` is the image of `P(Q_c)` -/
theorem part_image {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ) (c : Fin pres.r) :
    (cpf (pres.Q c).cs (pres.Q c).chi).image (Finset.image fun v => Φ (toLex ⟨c, v⟩)) = lkPart Q t pres c := by
  have hX := F16.CpfApi.cpf_isComplex (pres.Q c).cs (pres.Q c).chi
  have hemb : ∀ s : Finset (CPFVtx (pres.Q c).B), (∀ v ∈ s, v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi)) →
      (s ∈ cpf (pres.Q c).cs (pres.Q c).chi ↔ s.image (fun v => Φ (toLex ⟨c, v⟩)) ∈ link (cpf Q.cs Q.chi) t) := by
    intro s hs
    have e : s.image (fun v => Φ (toLex ⟨c, v⟩)) = (s.image fun v => (toLex ⟨c, v⟩ : PVtx pres)).image Φ := by rw [Finset.image_image]; rfl
    rw [e, ← h.face _ (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact (F49.ProdApi.mem_verts_cpfP c v).2 (hs v hv))]
    have hm : ∀ (j : Fin pres.r) (v : CPFVtx (pres.Q j).B), (toLex ⟨j, v⟩ : PVtx pres) ∈ s.image (fun v => (toLex ⟨c, v⟩ : PVtx pres)) ↔ ∃ w ∈ s, (⟨c, w⟩ : Σ j, CPFVtx (pres.Q j).B) = ⟨j, v⟩ := by
      intro j v
      rw [Finset.mem_image]
      exact exists_congr fun w => and_congr_right fun _ => toLex.injective.eq_iff
    unfold cpfP
    rw [F18.JoinApi.mem_joinF_iff]
    constructor
    · intro hsX j
      by_cases hj : c = j
      · subst hj
        refine ⟨s, hsX, fun v => ?_⟩
        rw [hm]
        constructor
        · rintro ⟨w, hw, e⟩
          rw [← eq_of_heq (Sigma.mk.inj_iff.1 e).2]; exact hw
        · exact fun hv => ⟨v, hv, rfl⟩
      · refine ⟨∅, (F16.CpfApi.cpf_isComplex _ _).1, fun v => ?_⟩
        rw [hm]
        constructor
        · rintro ⟨w, hw, e⟩
          exact absurd (congrArg Sigma.fst e) hj
        · exact fun hv => absurd hv (Finset.notMem_empty v)
    · intro hall
      obtain ⟨s', hs', h1⟩ := hall c
      have : s = s' := by
        ext v
        rw [← h1 v, hm]
        constructor
        · exact fun hv => ⟨v, hv, rfl⟩
        · rintro ⟨w, hw, e⟩
          rw [← eq_of_heq (Sigma.mk.inj_iff.1 e).2]; exact hw
      rw [this]; exact hs'
  ext s
  rw [Finset.mem_image, mem_lkPart]
  constructor
  · rintro ⟨s0, hs0, rfl⟩
    have hv0 : ∀ v ∈ s0, v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) := fun v hv => face_verts (pres.Q c) hs0 hv
    refine ⟨(hemb s0 hv0).1 hs0, fun v hv c' hc' g => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact fix_other h ((F49.ProdApi.mem_verts_cpfP c w).2 (hv0 w hw)) hc' g
  · rintro ⟨hs, hfix⟩
    have hpre : ∀ v ∈ s, ∃ w ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), Φ (toLex ⟨c, w⟩) = v := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := h.bij.2.2 (lk_verts h hs hv)
      obtain ⟨g, hg⟩ := move_own h hx
      obtain ⟨j, w, rfl⟩ := F49.ProdApi.exists_toLex x
      have hj : j = c := by
        by_contra hne
        exact hg (hfix _ hv j hne g)
      subst hj
      exact ⟨w, (F49.ProdApi.mem_verts_cpfP j w).1 hx, rfl⟩
    let s0 := (verts (cpf (pres.Q c).cs (pres.Q c).chi)).filter fun w => Φ (toLex ⟨c, w⟩) ∈ s
    have e : s0.image (fun v => Φ (toLex ⟨c, v⟩)) = s := by
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact (Finset.mem_filter.1 hw).2
      · intro hv
        obtain ⟨w, hw, rfl⟩ := hpre v hv
        exact ⟨w, Finset.mem_filter.2 ⟨hw, hv⟩, rfl⟩
    exact ⟨s0, (hemb s0 fun v hv => (Finset.mem_filter.1 hv).1).2 (by rw [e]; exact hs), e⟩

/-- **transport of the count**: if the return map is a map `T'` of `P(Q_c)`, the counts of the two orbit complexes agree -/
theorem cnt_part {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ) (c : Fin pres.r) {T : CPFVtx Q.B → CPFVtx Q.B}
    {T' : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B} (hT' : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), T' v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi))
    (hTT : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), T (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, T' v⟩)) {e : ℤ} {d : ℕ}
    (h1 : Cnt (orbitC (cpf (pres.Q c).cs (pres.Q c).chi) T') e d) : Cnt (orbitC (lkPart Q t pres c) T) e d := by
  have h3 := cnt_orbit_image (cpf (pres.Q c).cs (pres.Q c).chi) T' T (fun v => Φ (toLex ⟨c, v⟩)) ↑(verts (cpf (pres.Q c).cs (pres.Q c).chi))
    (fun s hs v hv => face_verts _ hs hv) (fun s hs v hv => hT' _ (face_verts _ hs hv))
    (fun v hv v' hv' e => by
      have e1 := toLex.injective (h.bij.2.1 ((F49.ProdApi.mem_verts_cpfP c v).2 hv) ((F49.ProdApi.mem_verts_cpfP c v').2 hv') e)
      exact eq_of_heq (Sigma.mk.inj_iff.1 e1).2)
    (fun s hs v hv => hTT v (face_verts _ hs hv)) h1
  rwa [part_image h] at h3

/-- **the count when the return map is a row** of the component -/
theorem rchi_row {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ) (c : Fin pres.r) {T : CPFVtx Q.B → CPFVtx Q.B}
    (hrow : IsRowAt Q pres Φ T c) {s n : ℕ} (hK : CMR (orbitC (lkPart Q t pres c) T) s n) :
    LCTRE.rchi (orbitC (lkPart Q t pres c) T) = -(-((pres.Q c).chi.order : ℤ) - 1) ^ s := by
  obtain ⟨k, w, hkw⟩ := hrow
  obtain ⟨⟨-, hcm, hd⟩, hn, -, -⟩ := (onemap_proof (pres.Q c) k w).1
  have h1 := cnt_self (K := orbitC (cpf (pres.Q c).cs (pres.Q c).chi) (rowT (pres.Q c).chi (k, w))) ⟨∅, hcm.1.1⟩
  have h2 : (orbitC (cpf (pres.Q c).cs (pres.Q c).chi) (rowT (pres.Q c).chi (k, w))).sup Finset.card = Module.finrank ℂ (LinearMap.ker (linC (pres.Q c).chi (k, w) - 1)) := by
    unfold dim at hd; omega
  rw [h2, hn] at h1
  have h3 := cnt_part h c (fun v hv => rowT_mem _ _ hv) hkw h1
  have h4 := dim_cnt h3
  rw [hK.1.2.2] at h4
  have h5 : s = Module.finrank ℂ (LinearMap.ker (linC (pres.Q c).chi (k, w) - 1)) := by omega
  rw [rchi_cnt h3, h5, neg_neg]

/-- the two halves of the open input give the open input -/
theorem onecomp_of (h1 : RETURNS) (h2 : TWISTS) : ONECOMP := by
  intro Q j u t pres Φ h hT c hc
  obtain ⟨k, w, δ, hδ, hk⟩ := h1 Q j u t pres Φ h hT c hc
  obtain ⟨n, hK⟩ := part_cm h c (j, u) hT hc
  let T' : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B := fun v => rowT (pres.Q c).chi (k, w) (dact δ v)
  have hne : (orbitC (cpf (pres.Q c).cs (pres.Q c).chi) T').Nonempty := ⟨∅, OrbitApi.mem_orbitC_iff.2 ⟨Finset.empty_subset _, by
    rw [Finset.biUnion_empty]; exact (F16.CpfApi.cpf_isComplex _ _).1⟩⟩
  have h3 := cnt_part (T' := T') h c (fun v hv => rowT_mem _ _ (F56.Base.dact_mem_verts _ hδ hv)) hk (cnt_self hne)
  have h4 := dim_cnt h3
  rw [hK.1.2.2] at h4
  have h5 : dim (orbitC (cpf (pres.Q c).cs (pres.Q c).chi) T') = (sC Q pres c (j, u) : ℤ) - 1 := by
    unfold dim; omega
  rw [rchi_cnt h3, neg_neg]
  exact h2 (pres.Q c) k w δ hδ _ h5

/-- for `s = 0` the complex is `{∅}` -/
theorem rchi_zero {V : Type} [LinearOrder V] {K : Finset (Finset V)} {n : ℕ} (hK : CMR K 0 n) (h : ℕ) : LCTRE.rchi K = -(-(h : ℤ) - 1) ^ 0 := by
  have h1 := hK.1.2.2
  have h2 : K = {∅} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hK.1.2.1.1.1, fun s hs => ?_⟩
    have h3 : s.card ≤ K.sup Finset.card := Finset.le_sup (f := Finset.card) hs
    unfold dim at h1
    exact Finset.card_eq_zero.1 (by omega)
  rw [h2, rchi_cnt cnt_point, pow_zero]

theorem rowform_proof : ROWFORM := by
  intro Q j u A hA pres Φ h π hπ R hR hrow
  obtain ⟨n, hn, -⟩ := product_proof Q j u A hA pres Φ h π hπ
  refine form_of_rchi hA h hπ hR fun c hc => ?_
  rcases hrow c hc with h0 | h1
  · have h2 := hn c
    rw [part_congr, h0] at h2
    rw [h0]
    exact rchi_zero h2 _
  · rw [← part_congr]
    exact rchi_row h c h1 (hn c)

/-- an element of the stabiliser acts on the part over `c` as an element of `Q_c` -/
theorem row_of_stab {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ) (c : Fin pres.r) {z : Q.G}
    (hz : z ∈ stabF Q.cs t) {T : CPFVtx Q.B → CPFVtx Q.B} (hT : ∀ v ∈ verts (cpf Q.cs Q.chi), T v = act Q.cs z v) : IsRowAt Q pres Φ T c := by
  obtain ⟨g, rfl⟩ := exists_pelt Q h.para hz
  refine ⟨0, g c, fun v hv => ?_⟩
  have hx := (F49.ProdApi.mem_verts_cpfP c v).2 hv
  rw [hT _ (lk_vX (h.bij.1 hx)), ← h.eqv g _ hx]
  rfl

theorem periodform_proof : PERIODFORM := by
  intro Q j u A hA pres Φ h π hπ R hR hdiv
  obtain ⟨ht, hT⟩ := mem_orbit hA
  refine rowform_proof Q j u A hA pres Φ h π hπ R hR fun c hc => ?_
  have h1 : ∀ v ∈ verts (cpf Q.cs Q.chi), (rowT Q.chi (j, u))^[Function.minimalPeriod π c] v = act Q.cs (u ^ Function.minimalPeriod π c) v := by
    intro v hv
    rw [rowT_pow _ _ hv]
    exact rowT_mod Q (b := 0) (by rw [Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd (hdiv c hc)) _ hv
  refine Or.inr (row_of_stab h c (z := u ^ Function.minimalPeriod π c) ?_ h1)
  change (A.biUnion AtomOf.val).image (act Q.cs (u ^ Function.minimalPeriod π c)) = A.biUnion AtomOf.val
  have h2 := image_pow (j, u) (Function.minimalPeriod π c) ht hT
  conv_rhs => rw [← h2]
  exact Finset.image_congr fun v hv => by rw [← h1 v (face_verts Q ht hv), rowT_pow _ _ (face_verts Q ht hv)]

theorem wform_proof : WFORM := by
  intro Q u A hA pres Φ h
  have hA' : A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (0, u)) := hA
  obtain ⟨ht, hT⟩ := mem_orbit hA'
  have hπ : IsCompPerm Q pres u 1 := fun c g => conj_iota Q h.para (show u ∈ stabF Q.cs (A.biUnion AtomOf.val) from hT) c g
  have hR : IsReps (1 : Equiv.Perm (Fin pres.r)) Finset.univ := fun c => ⟨c, ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩, fun a ha => by
    simpa using ha.2⟩
  have hper : ∀ c, Function.minimalPeriod (1 : Equiv.Perm (Fin pres.r)) c = 1 := fun c => by
    rw [Equiv.Perm.coe_one]; exact Function.minimalPeriod_id
  have hp : powP ((0 : ℕ), u) 1 = (0, u) := by unfold powP; simp
  have h1 := periodform_proof Q 0 u A hA' pres Φ h 1 hπ Finset.univ hR fun c _ => by rw [zero_mul]; exact dvd_zero _
  unfold FormAt at h1
  simp only [hper, hp] at h1
  exact h1

theorem linkform_of (hone : ONECOMP) : LINKFORM := by
  intro Q j u A hA pres Φ h π hπ R hR
  obtain ⟨ht, hT⟩ := mem_orbit hA
  exact form_of_rchi hA h hπ hR fun c _ => hone Q _ _ _ pres Φ h (image_pow _ _ ht hT) c (conj_period hπ c)

end Proofs

end ROTLINKS

theorem ROTLINKS.unitProof_ROTLINKS : ROTLINKS.UNIT_ROTLINKS :=
  ⟨ROTLINKS.links_proof, ROTLINKS.splits_proof, ROTLINKS.product_proof, ROTLINKS.rowform_proof, ROTLINKS.periodform_proof, ROTLINKS.wform_proof, ROTLINKS.linkform_of, ROTLINKS.onecomp_of⟩
