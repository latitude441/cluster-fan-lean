/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.StepsRd.Bbvemain.Defs

namespace HXBBVE

open F1

section Abstract

variable {V : Type*} [LinearOrder V]

private lemma max'_eq_of_eq {s t : Finset V} (h : s = t)
    (hs : s.Nonempty) (ht : t.Nonempty) : s.max' hs = t.max' ht := by
  subst h
  rfl

private lemma bpMatch_mem_spec {Δ : Finset (Finset V)} {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d) {p : Finset V × Finset V}
    (hp : p ∈ bpMatch Δ lo hi) :
    ∃ t ∈ Δ, ∃ hne : (hi t \ lo t).Nonempty,
      let m := (hi t \ lo t).max' hne
      m ∉ t ∧ p = (t, insert m t) ∧
      insert m t ∈ Δ ∧ lo (insert m t) = lo t ∧ hi (insert m t) = hi t := by
  rw [bpMatch, Finset.mem_biUnion] at hp
  rcases hp with ⟨t, ht, hpt⟩
  split_ifs at hpt with hne hmem
  · simp at hpt
  · rw [Finset.mem_singleton] at hpt
    set m := (hi t \ lo t).max' hne
    have hsub := h.sub t ht
    have hm_mem : m ∈ hi t \ lo t := Finset.max'_mem _ hne
    have hm_hi : m ∈ hi t := (Finset.mem_sdiff.mp hm_mem).1
    have hivl := h.ivl t ht (insert m t)
      (hsub.1.trans (Finset.subset_insert m t))
      (Finset.insert_subset_iff.mpr ⟨hm_hi, hsub.2⟩)
    exact ⟨t, ht, hne, hmem, hpt, hivl.1, hivl.2.1, hivl.2.2.1⟩
  · simp at hpt

private lemma bpMatch_unique_at {Δ : Finset (Finset V)} {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d)
    {x : Finset V} {p : Finset V × Finset V}
    (hp : p ∈ bpMatch Δ lo hi) (hpx : p.1 = x ∨ p.2 = x) :
    ∃ hxne : (hi x \ lo x).Nonempty,
      p = if (hi x \ lo x).max' hxne ∈ x then (x.erase ((hi x \ lo x).max' hxne), x)
          else (x, insert ((hi x \ lo x).max' hxne) x) := by
  rcases bpMatch_mem_spec h hp with ⟨t, ht, hne, hm_not, hp_eq, -, hlo_ins, hhi_ins⟩
  set m := (hi t \ lo t).max' hne
  rcases hpx with hp1 | hp2
  · have htx : t = x := by rw [← hp1, hp_eq]
    subst htx
    refine ⟨hne, ?_⟩
    split_ifs with hc
    · exact absurd hc hm_not
    · exact hp_eq
  · have hinsx : insert m t = x := by rw [← hp2, hp_eq]
    have hlo : lo x = lo t := by rw [← hinsx, hlo_ins]
    have hhi : hi x = hi t := by rw [← hinsx, hhi_ins]
    have hdiff : hi x \ lo x = hi t \ lo t := by rw [hlo, hhi]
    have hxne : (hi x \ lo x).Nonempty := hdiff ▸ hne
    have hmx : (hi x \ lo x).max' hxne = m := max'_eq_of_eq hdiff hxne hne
    have hm_x : (hi x \ lo x).max' hxne ∈ x := by
      rw [hmx, ← hinsx]
      exact Finset.mem_insert_self m t
    refine ⟨hxne, ?_⟩
    split_ifs
    rw [hmx, ← hinsx, Finset.erase_insert hm_not]
    exact hp_eq

theorem bpMatch_isMatching (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d) : F2.IsMatching Δ (bpMatch Δ lo hi) := by
  let _ := hΔ
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases bpMatch_mem_spec h hp with ⟨t, ht, hne, hm_not, hp_eq, hins_mem, -, -⟩
    rw [hp_eq]
    exact ⟨ht, hins_mem, Finset.subset_insert _ t, Finset.card_insert_of_notMem hm_not⟩
  · intro x _hx
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [Finset.mem_filter] at hp hq
    obtain ⟨hxne1, rfl⟩ := bpMatch_unique_at h hp.1 hp.2
    obtain ⟨hxne2, rfl⟩ := bpMatch_unique_at h hq.1 hq.2
    rfl

end Abstract

end HXBBVE

namespace HXBBVE

open F1

section Abstract

variable {V : Type*} [LinearOrder V]

private lemma isCover_exists {s t : Finset V} (hcov : F2.IsCover s t) :
    ∃ v ∈ t, v ∉ s ∧ t = insert v s ∧ s = t.erase v := by
  rcases hcov with ⟨hsub, hcard⟩
  have hne : (t \ s).Nonempty := by
    by_contra h
    have hts : t ⊆ s := fun v hv => by_contra fun hvs => h ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvs⟩⟩
    have := Finset.card_le_card hts
    omega
  obtain ⟨v, hv⟩ := hne
  rw [Finset.mem_sdiff] at hv
  rcases hv with ⟨hvt, hvs⟩
  have hins : insert v s ⊆ t := Finset.insert_subset_iff.mpr ⟨hvt, hsub⟩
  have hins_card : (insert v s).card = t.card := by
    rw [Finset.card_insert_of_notMem hvs, hcard]
  have h_eq : insert v s = t := Finset.eq_of_subset_of_card_le hins hins_card.ge
  have h_erase : s = t.erase v := by
    rw [← h_eq, Finset.erase_insert hvs]
  exact ⟨v, hvt, hvs, h_eq.symm, h_erase⟩

private def bpSec (lo hi : Finset V → Finset V) (x : Finset V) : ℕ :=
  if h : (hi x \ lo x).Nonempty then
    let m := (hi x \ lo x).max' h
    2 * (x \ insert m (lo x)).card + if m ∈ x then 0 else 1
  else 0

private lemma bpSec_eq_of_ne {lo hi : Finset V → Finset V} {x : Finset V}
    (hx : (hi x \ lo x).Nonempty) :
    bpSec lo hi x = 2 * (x \ insert ((hi x \ lo x).max' hx) (lo x)).card +
      if (hi x \ lo x).max' hx ∈ x then 0 else 1 := by
  simp [bpSec, hx]

private lemma hasseEdge_measure_lt {Δ : Finset (Finset V)} {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d)
    {x y : Finset V} (hedge : F2.HasseEdge Δ (bpMatch Δ lo hi) x y) :
    rk y < rk x ∨ (rk y = rk x ∧ bpSec lo hi y < bpSec lo hi x) := by
  rcases hedge with ⟨hx, hy, ⟨_hcov, hmatch⟩ | ⟨hcov, hnotmatch⟩⟩
  · rcases bpMatch_mem_spec h hmatch with ⟨t, _ht, hne, hm_not, hp_eq, -, -, -⟩
    have hxt : x = t := congrArg Prod.fst hp_eq
    have hyt : y = insert ((hi t \ lo t).max' hne) t := congrArg Prod.snd hp_eq
    subst hxt
    subst hyt
    set m := (hi x \ lo x).max' hne
    have hsub := h.sub x hx
    have hm_hi : m ∈ hi x := (Finset.mem_sdiff.mp (Finset.max'_mem _ hne)).1
    have hivl := h.ivl x hx (insert m x)
      (hsub.1.trans (Finset.subset_insert m x))
      (Finset.insert_subset_iff.mpr ⟨hm_hi, hsub.2⟩)
    have hlo : lo (insert m x) = lo x := hivl.2.1
    have hhi : hi (insert m x) = hi x := hivl.2.2.1
    have hrk : rk (insert m x) = rk x := hivl.2.2.2
    refine Or.inr ⟨hrk, ?_⟩
    have hdiff : hi (insert m x) \ lo (insert m x) = hi x \ lo x := by rw [hhi, hlo]
    have hyne : (hi (insert m x) \ lo (insert m x)).Nonempty := hdiff ▸ hne
    have hmy : (hi (insert m x) \ lo (insert m x)).max' hyne = m := max'_eq_of_eq hdiff hyne hne
    have hm_def : (hi x \ lo x).max' hne = m := rfl
    rw [bpSec_eq_of_ne hyne, bpSec_eq_of_ne hne, hmy, hm_def, hlo]
    have hsdiff : insert m x \ insert m (lo x) = x \ insert m (lo x) := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      tauto
    rw [hsdiff]
    simp only [Finset.mem_insert_self, hm_not, ↓reduceIte]
    omega
  · rcases isCover_exists hcov with ⟨v, hv_x, _hv_y, hx_ins, hy_er⟩
    by_cases hv_lo : v ∈ lo x
    · have hdown := h.down x hx v hv_lo
      rw [← hy_er] at hdown
      exact Or.inl hdown
    · have hsub := h.sub x hx
      have hlo_sub_y : lo x ⊆ y := fun u hu => by
        rw [hy_er]
        exact Finset.mem_erase.mpr ⟨fun huv => hv_lo (huv ▸ hu), hsub.1 hu⟩
      have hy_sub_hi : y ⊆ hi x := by
        rw [hy_er]
        exact (Finset.erase_subset v x).trans hsub.2
      have hivl := h.ivl x hx y hlo_sub_y hy_sub_hi
      have hlo : lo y = lo x := hivl.2.1
      have hhi : hi y = hi x := hivl.2.2.1
      have hrk : rk y = rk x := hivl.2.2.2
      refine Or.inr ⟨hrk, ?_⟩
      have hv_diff : v ∈ hi x \ lo x := Finset.mem_sdiff.mpr ⟨hsub.2 hv_x, hv_lo⟩
      have hxne : (hi x \ lo x).Nonempty := ⟨v, hv_diff⟩
      have hdiff : hi y \ lo y = hi x \ lo x := by rw [hhi, hlo]
      have hyne : (hi y \ lo y).Nonempty := hdiff ▸ hxne
      set m := (hi x \ lo x).max' hxne
      have hmy : (hi y \ lo y).max' hyne = m := max'_eq_of_eq hdiff hyne hxne
      have hvm : v ≠ m := by
        intro heq
        apply hnotmatch
        rw [bpMatch, Finset.mem_biUnion]
        refine ⟨y, hy, ?_⟩
        have hm_not_y : (hi y \ lo y).max' hyne ∉ y := by rwa [hmy, ← heq]
        simp only [hyne, ↓reduceDIte, hm_not_y, ↓reduceIte, Finset.mem_singleton]
        rw [hmy, ← heq, ← hx_ins]
      have hm_def : (hi x \ lo x).max' hxne = m := rfl
      rw [bpSec_eq_of_ne hyne, bpSec_eq_of_ne hxne, hmy, hm_def, hlo]
      have hv_in : v ∈ x \ insert m (lo x) :=
        Finset.mem_sdiff.mpr ⟨hv_x, by simp [hvm, hv_lo]⟩
      have hy_sdiff : y \ insert m (lo x) = (x \ insert m (lo x)).erase v := by
        rw [hy_er]
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      have hcard_lt : (y \ insert m (lo x)).card < (x \ insert m (lo x)).card := by
        rw [hy_sdiff]
        exact Finset.card_erase_lt_of_mem hv_in
      split_ifs <;> omega

private lemma transGen_measure_lt {Δ : Finset (Finset V)} {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d)
    {x y : Finset V} (hxy : Relation.TransGen (F2.HasseEdge Δ (bpMatch Δ lo hi)) x y) :
    rk y < rk x ∨ (rk y = rk x ∧ bpSec lo hi y < bpSec lo hi x) := by
  induction hxy with
  | single hedge => exact hasseEdge_measure_lt h hedge
  | tail _ hedge ih =>
    have hstep := hasseEdge_measure_lt h hedge
    rcases ih with hlt | ⟨heq, hsec⟩ <;> rcases hstep with hlt2 | ⟨heq2, hsec2⟩
    · exact Or.inl (lt_trans hlt2 hlt)
    · exact Or.inl (heq2 ▸ hlt)
    · exact Or.inl (heq ▸ hlt2)
    · exact Or.inr ⟨heq2.trans heq, lt_trans hsec2 hsec⟩

theorem bpMatch_isAcyclic (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d) : F2.IsAcyclic Δ (bpMatch Δ lo hi) := by
  let _ := hΔ
  intro x hx
  rcases transGen_measure_lt h hx with hlt | ⟨-, hlt⟩ <;> exact lt_irrefl _ hlt

end Abstract

end HXBBVE

namespace HXBBVE

open F1

section Abstract

variable {V : Type*} [LinearOrder V]

theorem bpMatch_critical (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d) :
    ∀ s ∈ F2.critical Δ (bpMatch Δ lo hi), (s.card : ℤ) = d + 1 := by
  let _ := hΔ
  intro s hs
  rw [F2.critical, Finset.mem_filter] at hs
  rcases hs with ⟨hsΔ, hs_crit⟩
  apply h.crit s hsΔ
  have hsub := h.sub s hsΔ
  apply Finset.Subset.antisymm (hsub.1.trans hsub.2)
  by_contra hnot
  obtain ⟨x, hx_hi, hx_nlo⟩ := Finset.not_subset.mp hnot
  have hne : (hi s \ lo s).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hx_hi, hx_nlo⟩⟩
  set m := (hi s \ lo s).max' hne
  have hm_diff : m ∈ hi s \ lo s := Finset.max'_mem _ hne
  have hm_not_lo : m ∉ lo s := (Finset.mem_sdiff.mp hm_diff).2
  by_cases hm_s : m ∈ s
  · set t := s.erase m
    have ht_lo : lo s ⊆ t := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun hmy => hm_not_lo (hmy ▸ hy), hsub.1 hy⟩
    have ht_hi : t ⊆ hi s := (Finset.erase_subset m s).trans hsub.2
    obtain ⟨htΔ, hlo_t, hhi_t, -⟩ := h.ivl s hsΔ t ht_lo ht_hi
    have hdiff : hi t \ lo t = hi s \ lo s := by rw [hhi_t, hlo_t]
    have htne : (hi t \ lo t).Nonempty := hdiff.symm ▸ hne
    have hmt : (hi t \ lo t).max' htne = m := max'_eq_of_eq hdiff htne hne
    have hm_not_t : (hi t \ lo t).max' htne ∉ t := by
      rw [hmt]
      exact Finset.notMem_erase m s
    have hp_mem : (t, insert m t) ∈ bpMatch Δ lo hi := by
      rw [bpMatch, Finset.mem_biUnion]
      refine ⟨t, htΔ, ?_⟩
      rw [dite_eq_left htne, ite_eq_right hm_not_t, hmt, Finset.mem_singleton]
    have hne2 := (hs_crit (t, insert m t) hp_mem).2
    exact absurd (Finset.insert_erase hm_s) hne2
  · have hp_mem : (s, insert m s) ∈ bpMatch Δ lo hi := by
      rw [bpMatch, Finset.mem_biUnion]
      refine ⟨s, hsΔ, ?_⟩
      rw [dite_eq_left hne, ite_eq_right hm_s, Finset.mem_singleton]
    have hne1 := (hs_crit (s, insert m s) hp_mem).1
    exact absurd rfl hne1

end Abstract

end HXBBVE

namespace HXBBVE

open F1

section Abstract

variable {V : Type*} [LinearOrder V]

private def emb (U : Finset V) : {v : V // v ∈ U} ↪o V :=
  OrderEmbedding.subtype (· ∈ U)

private lemma map_subtype_eq {U : Finset V} {s : Finset V} (hs : s ⊆ U) :
    (s.subtype (· ∈ U)).map (emb U).toEmbedding = s := by
  ext x
  simp only [Finset.mem_map, Finset.mem_subtype, emb]
  constructor
  · rintro ⟨⟨y, _⟩, hys, rfl⟩
    exact hys
  · intro hxs
    exact ⟨⟨x, hs hxs⟩, hxs, rfl⟩

private lemma subtype_map_eq {U : Finset V} (s : Finset {v : V // v ∈ U}) :
    (s.map (emb U).toEmbedding).subtype (· ∈ U) = s := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_subtype, Finset.mem_map, emb]
  constructor
  · rintro ⟨⟨y, _⟩, hys, hyx⟩
    cases hyx
    exact hys
  · intro hxs
    exact ⟨⟨x, hx⟩, hxs, rfl⟩

private lemma map_erase_emb {U : Finset V} (s : Finset {v : V // v ∈ U}) (u : {v : V // v ∈ U}) :
    (s.map (emb U).toEmbedding).erase ((emb U).toEmbedding u) = (s.erase u).map (emb U).toEmbedding := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_map]
  constructor
  · rintro ⟨hxne, w, hws, rfl⟩
    exact ⟨w, ⟨fun h => hxne (congrArg (emb U).toEmbedding h), hws⟩, rfl⟩
  · rintro ⟨w, ⟨hwne, hws⟩, rfl⟩
    exact ⟨fun h => hwne ((emb U).toEmbedding.injective h), w, hws, rfl⟩

private lemma sign_map {U : Finset V} (s : Finset {v : V // v ∈ U}) (u : {v : V // v ∈ U}) :
    F1.sign (s.map (emb U).toEmbedding) ((emb U).toEmbedding u) = F1.sign s u := by
  have hfilt : {x ∈ s.map (emb U).toEmbedding | x < (emb U).toEmbedding u} =
      ({w ∈ s | w < u}).map (emb U).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨w, hws, rfl⟩, hwu⟩
      exact ⟨w, ⟨hws, (emb U).lt_iff_lt.mp hwu⟩, rfl⟩
    · rintro ⟨w, ⟨hws, hwu⟩, rfl⟩
      exact ⟨⟨w, hws, rfl⟩, (emb U).lt_iff_lt.mpr hwu⟩
  simp only [F1.sign, hfilt, Finset.card_map]

private def imageComplex (Δ : Finset (Finset V)) (U : Finset V) :
    Finset (Finset {v : V // v ∈ U}) :=
  Δ.image (Finset.subtype (· ∈ U))

private lemma mem_imageComplex {Δ : Finset (Finset V)} {U : Finset V}
    (hU : ∀ s ∈ Δ, s ⊆ U) (s : Finset {v : V // v ∈ U}) :
    s ∈ imageComplex Δ U ↔ s.map (emb U).toEmbedding ∈ Δ := by
  simp only [imageComplex, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [map_subtype_eq (hU t ht)]
    exact ht
  · intro hs
    exact ⟨s.map (emb U).toEmbedding, hs, subtype_map_eq s⟩

private lemma bdMatrix_image (Δ : Finset (Finset V)) (hU : ∀ s ∈ Δ, s ⊆ Δ.biUnion id) (m n : ℤ)
    (s : ↥(F1.faces (imageComplex Δ (Δ.biUnion id)) m))
    (t : ↥(F1.faces (imageComplex Δ (Δ.biUnion id)) n)) :
    F1.bdMatrix Δ m n
        ⟨t.1.map (emb (Δ.biUnion id)).toEmbedding, by
          have ht := t.2
          simp only [F1.faces, Finset.mem_filter, mem_imageComplex hU] at ht ⊢
          exact ⟨ht.1, by rw [Finset.card_map]; exact ht.2⟩⟩
        ⟨s.1.map (emb (Δ.biUnion id)).toEmbedding, by
          have hs := s.2
          simp only [F1.faces, Finset.mem_filter, mem_imageComplex hU] at hs ⊢
          exact ⟨hs.1, by rw [Finset.card_map]; exact hs.2⟩⟩ =
      F1.bdMatrix (imageComplex Δ (Δ.biUnion id)) m n t s := by
  simp only [F1.bdMatrix]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_erase_emb, sign_map]
  simp only [(Finset.map_injective (emb (Δ.biUnion id)).toEmbedding).eq_iff]
  split_ifs
  · rfl
  · exfalso; rename_i h1 h2; apply h2; ext x; simpa only [Finset.mem_erase] using Finset.ext_iff.mp h1 x
  · exfalso; rename_i h1 h2; apply h1; ext x; simpa only [Finset.mem_erase] using Finset.ext_iff.mp h2 x
  · rfl

private def faceEquiv (Δ : Finset (Finset V)) (hU : ∀ s ∈ Δ, s ⊆ Δ.biUnion id) (n : ℤ) :
    ↥(F1.faces (imageComplex Δ (Δ.biUnion id)) n) ≃ ↥(F1.faces Δ n) where
  toFun s := ⟨s.1.map (emb (Δ.biUnion id)).toEmbedding, by
    have hs := s.2
    simp only [F1.faces, Finset.mem_filter, mem_imageComplex hU] at hs ⊢
    exact ⟨hs.1, by rw [Finset.card_map]; exact hs.2⟩⟩
  invFun t := ⟨t.1.subtype (· ∈ Δ.biUnion id), by
    have ht := t.2
    simp only [F1.faces, Finset.mem_filter, mem_imageComplex hU] at ht ⊢
    have hsub := map_subtype_eq (hU t.1 ht.1)
    refine ⟨?_, ?_⟩
    · rw [hsub]; exact ht.1
    · rw [← Finset.card_map (emb (Δ.biUnion id)).toEmbedding, hsub]; exact ht.2⟩
  left_inv s := Subtype.ext (subtype_map_eq s.1)
  right_inv t := by
    have ht := t.2
    simp only [F1.faces, Finset.mem_filter] at ht
    exact Subtype.ext (map_subtype_eq (hU t.1 ht.1))

private def chainEquiv (Δ : Finset (Finset V)) (hU : ∀ s ∈ Δ, s ⊆ Δ.biUnion id) (n : ℤ) :
    F1.Chains (imageComplex Δ (Δ.biUnion id)) n ≃ₗ[ℤ] F1.Chains Δ n where
  toFun c t := c ((faceEquiv Δ hU n).symm t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c s := c (faceEquiv Δ hU n s)
  left_inv c := by ext s; simp
  right_inv c := by ext t; simp

private lemma chainEquiv_apply (Δ : Finset (Finset V)) (hU : ∀ s ∈ Δ, s ⊆ Δ.biUnion id) (n : ℤ)
    (c : F1.Chains (imageComplex Δ (Δ.biUnion id)) n) (t : ↥(F1.faces Δ n)) :
    chainEquiv Δ hU n c t = c ((faceEquiv Δ hU n).symm t) := rfl

private lemma bd_chainEquiv (Δ : Finset (Finset V)) (hU : ∀ s ∈ Δ, s ⊆ Δ.biUnion id)
    (m n : ℤ) (c : F1.Chains (imageComplex Δ (Δ.biUnion id)) m) :
    F1.bd Δ m n (chainEquiv Δ hU m c) =
      chainEquiv Δ hU n (F1.bd (imageComplex Δ (Δ.biUnion id)) m n c) := by
  ext t
  obtain ⟨t', rfl⟩ := (faceEquiv Δ hU n).surjective t
  simp only [F1.bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, chainEquiv_apply,
    Equiv.symm_apply_apply]
  rw [← Fintype.sum_equiv (faceEquiv Δ hU m).symm
    (fun s => F1.bdMatrix Δ m n (faceEquiv Δ hU n t') s * c ((faceEquiv Δ hU m).symm s))
    (fun s => F1.bdMatrix (imageComplex Δ (Δ.biUnion id)) m n t' s * c s)]
  intro s
  have hs := bdMatrix_image Δ hU m n ((faceEquiv Δ hU m).symm s) t'
  change F1.bdMatrix Δ m n (faceEquiv Δ hU n t') (faceEquiv Δ hU m ((faceEquiv Δ hU m).symm s)) =
    F1.bdMatrix (imageComplex Δ (Δ.biUnion id)) m n t' ((faceEquiv Δ hU m).symm s) at hs
  rw [Equiv.apply_symm_apply] at hs
  change F1.bdMatrix Δ m n (faceEquiv Δ hU n t') s * c ((faceEquiv Δ hU m).symm s) =
    F1.bdMatrix (imageComplex Δ (Δ.biUnion id)) m n t' ((faceEquiv Δ hU m).symm s) *
      c ((faceEquiv Δ hU m).symm s)
  rw [hs]

/-- an acyclic matching all of whose
critical faces have `d + 1` vertices gives `H~_i(Δ; ℤ) = 0` for every `i ≠ d`. -/
theorem morse_vanishing (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (M : Finset (Finset V × Finset V))
    (hM : F2.IsMatching Δ M) (hacyc : F2.IsAcyclic Δ M) (d : ℤ)
    (hcrit : ∀ s ∈ F2.critical Δ M, (s.card : ℤ) = d + 1) :
    ∀ i : ℤ, i ≠ d → Subsingleton (homology Δ i) := by
  let U : Finset V := Δ.biUnion id
  have hU : ∀ s ∈ Δ, s ⊆ U := fun s hs => Finset.subset_biUnion_of_mem id hs
  let Δ' := imageComplex Δ U
  have hΔ' : IsComplex Δ' := by
    refine ⟨?_, ?_⟩
    · rw [mem_imageComplex hU, Finset.map_empty]
      exact hΔ.1
    · intro s hs t hts
      rw [mem_imageComplex hU] at hs ⊢
      exact hΔ.2 _ hs _ (Finset.map_subset_map.mpr hts)
  let mapF : Finset {v : V // v ∈ U} × Finset {v : V // v ∈ U} → Finset V × Finset V :=
    Prod.map (Finset.map (emb U).toEmbedding) (Finset.map (emb U).toEmbedding)
  have hmapF_inj : Function.Injective mapF :=
    Prod.map_injective.mpr ⟨Finset.map_injective _, Finset.map_injective _⟩
  let M' : Finset (Finset {v : V // v ∈ U} × Finset {v : V // v ∈ U}) :=
    M.image (Prod.map (Finset.subtype (· ∈ U)) (Finset.subtype (· ∈ U)))
  have hmemM' : ∀ s t : Finset {v : V // v ∈ U},
      (s, t) ∈ M' ↔ (s.map (emb U).toEmbedding, t.map (emb U).toEmbedding) ∈ M := by
    intro s t
    simp only [M', Finset.mem_image, Prod.ext_iff, Prod.map_fst, Prod.map_snd]
    constructor
    · rintro ⟨q, hq, hq1, hq2⟩
      obtain ⟨h1, h2, _⟩ := hM.1 q hq
      have heq1 : s.map (emb U).toEmbedding = q.1 := by rw [← hq1, map_subtype_eq (hU q.1 h1)]
      have heq2 : t.map (emb U).toEmbedding = q.2 := by rw [← hq2, map_subtype_eq (hU q.2 h2)]
      rw [heq1, heq2]
      exact hq
    · intro hst
      exact ⟨(s.map (emb U).toEmbedding, t.map (emb U).toEmbedding), hst,
        subtype_map_eq s, subtype_map_eq t⟩
  have hcov : ∀ s t : Finset {v : V // v ∈ U},
      F2.IsCover (s.map (emb U).toEmbedding) (t.map (emb U).toEmbedding) ↔ F2.IsCover s t := by
    intro s t
    simp only [F2.IsCover, Finset.map_subset_map, Finset.card_map]
  have hM' : F2.IsMatching Δ' M' := by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, t⟩ hp
      rw [hmemM'] at hp
      obtain ⟨hs, ht, hc⟩ := hM.1 _ hp
      exact ⟨(mem_imageComplex hU s).mpr hs, (mem_imageComplex hU t).mpr ht, (hcov s t).mp hc⟩
    · intro x hx
      have hx' : x.map (emb U).toEmbedding ∈ Δ := (mem_imageComplex hU x).mp hx
      refine le_trans (Finset.card_le_card_of_injOn mapF ?_ ?_) (hM.2 _ hx')
      · rintro ⟨s, t⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
        refine ⟨(hmemM' s t).mp hp.1, ?_⟩
        rcases hp.2 with rfl | rfl
        · left; rfl
        · right; rfl
      · intro a _ b _ h; exact hmapF_inj h
  have hacyc' : F2.IsAcyclic Δ' M' := by
    have hstep : ∀ a b, F2.HasseEdge Δ' M' a b →
        F2.HasseEdge Δ M (a.map (emb U).toEmbedding) (b.map (emb U).toEmbedding) := by
      rintro a b ⟨ha, hb, h⟩
      refine ⟨(mem_imageComplex hU a).mp ha, (mem_imageComplex hU b).mp hb, ?_⟩
      rcases h with ⟨hc, hm⟩ | ⟨hc, hm⟩
      · left; exact ⟨(hcov a b).mpr hc, (hmemM' a b).mp hm⟩
      · right; exact ⟨(hcov b a).mpr hc, fun h' => hm ((hmemM' b a).mpr h')⟩
    have hlift : ∀ a b, Relation.TransGen (F2.HasseEdge Δ' M') a b →
        Relation.TransGen (F2.HasseEdge Δ M)
          (a.map (emb U).toEmbedding) (b.map (emb U).toEmbedding) := by
      intro a b hab
      induction hab with
      | single h => exact Relation.TransGen.single (hstep _ _ h)
      | tail _ h ih => exact Relation.TransGen.tail ih (hstep _ _ h)
    intro x hx
    exact hacyc _ (hlift x x hx)
  have hcrit' : ∀ s ∈ F2.critical Δ' M', (s.card : ℤ) = d + 1 := by
    intro s hs
    simp only [F2.critical, Finset.mem_filter] at hs
    have hs1 : s.map (emb U).toEmbedding ∈ Δ := (mem_imageComplex hU s).mp hs.1
    have hs_map : s.map (emb U).toEmbedding ∈ F2.critical Δ M := by
      simp only [F2.critical, Finset.mem_filter]
      refine ⟨hs1, fun q hq => ?_⟩
      obtain ⟨hq1, hq2, _⟩ := hM.1 q hq
      have hq' : (q.1.subtype (· ∈ U), q.2.subtype (· ∈ U)) ∈ M' := by
        rw [hmemM', map_subtype_eq (hU q.1 hq1), map_subtype_eq (hU q.2 hq2)]
        exact hq
      obtain ⟨h1, h2⟩ := hs.2 _ hq'
      refine ⟨fun heq => h1 ?_, fun heq => h2 ?_⟩
      · apply Finset.map_injective (emb U).toEmbedding
        rw [map_subtype_eq (hU q.1 hq1), heq]
      · apply Finset.map_injective (emb U).toEmbedding
        rw [map_subtype_eq (hU q.2 hq2), heq]
    simpa only [Finset.card_map] using hcrit _ hs_map
  have hmorse := (@F2.morse_homology {v : V // v ∈ U} _ (Fintype.ofFinset U (fun _ => Iff.rfl))
    Δ' hΔ' M' hM' hacyc' d hcrit').1
  intro i hi
  obtain ⟨e⟩ := F4.RelChain.homologyLike_equiv
    (F1.bd Δ' (i + 1) i) (F1.bd Δ' i (i - 1))
    (F1.bd Δ (i + 1) i) (F1.bd Δ i (i - 1))
    (chainEquiv Δ hU (i + 1)) (chainEquiv Δ hU i) (chainEquiv Δ hU (i - 1))
    (fun c => (bd_chainEquiv Δ hU (i + 1) i c).symm)
    (fun c => (bd_chainEquiv Δ hU i (i - 1) c).symm)
  exact ⟨fun a b => e.symm.injective (@Subsingleton.elim _ (hmorse i hi) (e.symm a) (e.symm b))⟩

end Abstract

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private lemma submodule_subset_finset_biUnion {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : Submodule ℝ V) {ι : Type*} (S : Finset ι) (K : ι → Submodule ℝ V)
    (h : ∀ x ∈ H, ∃ i ∈ S, x ∈ K i) : ∃ i ∈ S, H ≤ K i := by
  classical
  induction S using Finset.induction with
  | empty =>
    obtain ⟨i, hi, _⟩ := h 0 H.zero_mem
    simp at hi
  | @insert a S ha ih =>
    by_cases hKa : H ≤ K a
    · exact ⟨a, Finset.mem_insert_self a S, hKa⟩
    · by_cases hS : ∀ x ∈ H, ∃ i ∈ S, x ∈ K i
      · obtain ⟨i, hiS, hi⟩ := ih hS
        exact ⟨i, Finset.mem_insert_of_mem hiS, hi⟩
      · exfalso
        push Not at hS
        obtain ⟨v, hvH, hvS⟩ := hS
        have hu : ∃ u ∈ H, u ∉ K a := by
          by_contra hc
          push Not at hc
          exact hKa hc
        obtain ⟨u, huH, hua⟩ := hu
        let f : ℝ → V := fun t => u + t • v
        have hfH : ∀ t : ℝ, f t ∈ H := fun t => H.add_mem huH (H.smul_mem t hvH)
        have hsub_a : ({t : ℝ | f t ∈ K a}).Subsingleton := by
          intro t₁ ht₁ t₂ ht₂
          by_contra hne
          have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
          have hmem : (t₁ - t₂) • v ∈ K a := by
            have h1 : f t₁ - f t₂ ∈ K a := (K a).sub_mem ht₁ ht₂
            have h2 : f t₁ - f t₂ = (t₁ - t₂) • v := by
              simp only [f]
              rw [add_sub_add_left_eq_sub, sub_smul]
            rwa [h2] at h1
          have hvKa : v ∈ K a := by
            simpa [smul_smul, hsub] using (K a).smul_mem (t₁ - t₂)⁻¹ hmem
          have huKa : u ∈ K a := by
            have h1 : f t₁ - t₁ • v ∈ K a := (K a).sub_mem ht₁ ((K a).smul_mem t₁ hvKa)
            simpa [f] using h1
          exact hua huKa
        have hsub_S : ∀ i ∈ S, ({t : ℝ | f t ∈ K i}).Subsingleton := by
          intro i hiS t₁ ht₁ t₂ ht₂
          by_contra hne
          have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
          have hmem : (t₁ - t₂) • v ∈ K i := by
            have h1 : f t₁ - f t₂ ∈ K i := (K i).sub_mem ht₁ ht₂
            have h2 : f t₁ - f t₂ = (t₁ - t₂) • v := by
              simp only [f]
              rw [add_sub_add_left_eq_sub, sub_smul]
            rwa [h2] at h1
          have hvKi : v ∈ K i := by
            simpa [smul_smul, hsub] using (K i).smul_mem (t₁ - t₂)⁻¹ hmem
          exact hvS i hiS hvKi
        have hTfin : (({t : ℝ | f t ∈ K a}) ∪ ⋃ i ∈ S, {t : ℝ | f t ∈ K i}).Finite := by
          refine Set.Finite.union hsub_a.finite ?_
          exact S.finite_toSet.biUnion fun i hi => (hsub_S i hi).finite
        have hTunv : (({t : ℝ | f t ∈ K a}) ∪ ⋃ i ∈ S, {t : ℝ | f t ∈ K i}) = Set.univ := by
          ext t
          simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ, iff_true]
          obtain ⟨i, hi, hfi⟩ := h (f t) (hfH t)
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact Or.inl hfi
          · exact Or.inr ⟨i, hiS, hfi⟩
        rw [hTunv] at hTfin
        exact Set.infinite_univ hTfin

private lemma submodule_subset_iUnion_of_finite {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : Submodule ℝ V) {ι : Type*} [Finite ι] (K : ι → Submodule ℝ V)
    (h : (H : Set V) ⊆ ⋃ i, (K i : Set V)) : ∃ i, H ≤ K i := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := submodule_subset_finset_biUnion H Finset.univ K (fun x hx => by
    have hx' : x ∈ ⋃ i, (K i : Set V) := h hx
    rw [Set.mem_iUnion] at hx'
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, Finset.mem_univ i, hi⟩)
  exact ⟨i, hi⟩

private def altEndingIn {B : Type*} (j i : B) : ℕ → List B
  | 0 => []
  | k + 1 => altEndingIn i j k ++ [j]

private lemma altEndingIn_length {B : Type*} (j i : B) (k : ℕ) :
    (altEndingIn j i k).length = k := by
  induction k generalizing j i with
  | zero => rfl
  | succ k ih => simp [altEndingIn, ih]

private lemma altEndingIn_succ_left {B : Type*} (j i : B) (k : ℕ) :
    altEndingIn j i (k + 1) = (if Even k then j else i) :: altEndingIn j i k := by
  induction k generalizing j i with
  | zero => simp [altEndingIn]
  | succ k ih =>
    have h1 : altEndingIn j i (k + 2) = altEndingIn i j (k + 1) ++ [j] := rfl
    rw [h1, ih i j]
    have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    by_cases hk : Even k
    · simp [hk, hev, altEndingIn]
    · simp [hk, hev, altEndingIn]

private lemma exists_alt_descent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (v : W), cs.length v ≤ n → ∀ (i j : B),
      ¬ cs.IsRightDescent v i → cs.IsRightDescent v j →
      ∃ (u : W) (k : ℕ), 0 < k ∧ ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        cs.length u + k = cs.length v ∧ v = u * cs.wordProd (altEndingIn j i k) := by
  intro n
  induction n with
  | zero =>
    intro v hv i j _ hdj
    have hlen := (CoxeterSystem.isRightDescent_iff cs).mp hdj
    omega
  | succ n ih =>
    intro v hv i j hni hdj
    let v' := v * cs.simple j
    have hlenv' : cs.length v' + 1 = cs.length v := (CoxeterSystem.isRightDescent_iff cs).mp hdj
    have hv'n : cs.length v' ≤ n := by omega
    have hnj' : ¬ cs.IsRightDescent v' j := by
      intro hdj'
      have h1 := (CoxeterSystem.isRightDescent_iff cs).mp hdj'
      have hmul : v' * cs.simple j = v := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hmul] at h1
      omega
    by_cases hdi' : cs.IsRightDescent v' i
    · obtain ⟨u, k', hk', hnj, hni', hlen, hprod⟩ := ih v' hv'n j i hnj' hdi'
      refine ⟨u, k' + 1, Nat.succ_pos k', hni', hnj, by omega, ?_⟩
      have hv_eq : v = v' * cs.simple j := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hv_eq, hprod, altEndingIn, cs.wordProd_append, mul_assoc]
      simp [CoxeterSystem.wordProd]
    · refine ⟨v', 1, Nat.one_pos, hdi', hnj', hlenv', ?_⟩
      have hv_eq : v = v' * cs.simple j := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hv_eq]
      simp [altEndingIn, CoxeterSystem.wordProd]

private def cheb (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * c * cheb c (n + 1) - cheb c n

private lemma cheb_one (n : ℕ) : cheb 1 n = (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      rw [cheb, ih (n + 1) (by omega), ih n (by omega)]
      push_cast
      ring

private lemma sin_mul_cheb (θ : ℝ) (n : ℕ) :
    Real.sin θ * cheb (Real.cos θ) n = Real.sin ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      rw [cheb, mul_sub, ← mul_assoc, mul_comm (Real.sin θ) (2 * Real.cos θ), mul_assoc,
        ih (n + 1) (by omega), ih n (by omega)]
      have hadd : Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
            Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        have : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        rw [this, Real.sin_add]
      have hsub : Real.sin ((n : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
            Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        have : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [this, Real.sin_sub]
      linarith

private lemma cheb_nonneg {m n : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ n ≤ m)) :
    0 ≤ cheb (Real.cos (Real.pi / (m : ℝ))) n := by
  rcases hm with rfl | ⟨hm2, hnm⟩
  · simp [cheb_one]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hθ_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
    have hθ_lt : Real.pi / (m : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hmul_nonneg : 0 ≤ (n : ℝ) * (Real.pi / (m : ℝ)) := by positivity
    have hmul_le : (n : ℝ) * (Real.pi / (m : ℝ)) ≤ Real.pi := by
      have hn_le : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      calc (n : ℝ) * (Real.pi / (m : ℝ))
          ≤ (m : ℝ) * (Real.pi / (m : ℝ)) := mul_le_mul_of_nonneg_right hn_le hθ_pos.le
        _ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'
    have hsin_n : 0 ≤ Real.sin ((n : ℝ) * (Real.pi / (m : ℝ))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hmul_nonneg hmul_le
    rw [← sin_mul_cheb] at hsin_n
    exact nonneg_of_mul_nonneg_right hsin_n hsin_pos

private lemma altEndingIn_add {B : Type*} (a b : B) (d m : ℕ) :
    altEndingIn a b (d + m) =
      (if Even m then altEndingIn a b d else altEndingIn b a d) ++ altEndingIn a b m := by
  induction m generalizing a b with
  | zero => simp [altEndingIn]
  | succ m ih =>
    have h1 : altEndingIn a b (d + (m + 1)) = altEndingIn b a (d + m) ++ [a] := rfl
    rw [h1, ih b a, List.append_assoc]
    have hev : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
    by_cases hm : Even m
    · simp [hm, hev, altEndingIn]
    · simp [hm, hev, altEndingIn]

private lemma wordProd_altEndingIn_even {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (t : ℕ) :
    cs.wordProd (altEndingIn j i (2 * t)) = (cs.simple i * cs.simple j) ^ t := by
  induction t with
  | zero => simp [altEndingIn, CoxeterSystem.wordProd]
  | succ t ih =>
    have h1 : altEndingIn j i (2 * (t + 1)) = (altEndingIn j i (2 * t) ++ [i]) ++ [j] := rfl
    rw [h1, cs.wordProd_append, cs.wordProd_append, ih]
    simp only [CoxeterSystem.wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [pow_succ, mul_assoc]

private lemma wordProd_altEndingIn_odd {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (t : ℕ) :
    cs.wordProd (altEndingIn j i (2 * t + 1)) = (cs.simple j * cs.simple i) ^ t * cs.simple j := by
  have h1 : altEndingIn j i (2 * t + 1) = altEndingIn i j (2 * t) ++ [j] := rfl
  rw [h1, cs.wordProd_append, wordProd_altEndingIn_even]
  simp [CoxeterSystem.wordProd]

private lemma inv_simple_mul_simple_pow {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) (t : ℕ) :
    ((cs.simple i * cs.simple j) ^ t)⁻¹ = (cs.simple j * cs.simple i) ^ t := by
  have hinv_i : (cs.simple i)⁻¹ = cs.simple i := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
  have hinv_j : (cs.simple j)⁻¹ = cs.simple j := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
  rw [← inv_pow, mul_inv_rev, hinv_i, hinv_j]

private lemma wordProd_altEndingIn_swap {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) :
    cs.wordProd (altEndingIn j i (M.M i j)) = cs.wordProd (altEndingIn i j (M.M i j)) := by
  have hpow : (cs.simple i * cs.simple j) ^ M.M i j = 1 := cs.simple_mul_simple_pow i j
  rcases Nat.even_or_odd (M.M i j) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hm : M.M i j = 2 * t := by omega
    rw [hm, wordProd_altEndingIn_even, wordProd_altEndingIn_even]
    rw [hm, two_mul, pow_add] at hpow
    have hinv : (cs.simple i * cs.simple j) ^ t = ((cs.simple i * cs.simple j) ^ t)⁻¹ :=
      eq_inv_of_mul_eq_one_left hpow
    rw [hinv, inv_simple_mul_simple_pow]
  · have hm : M.M i j = 2 * t + 1 := ht
    rw [hm, wordProd_altEndingIn_odd, wordProd_altEndingIn_odd]
    have hinv_ji : ((cs.simple j * cs.simple i) ^ (2 * t + 1)) = 1 := by
      rw [← inv_simple_mul_simple_pow, ← hm, hpow, inv_one]
    have hinv_i : (cs.simple i)⁻¹ = cs.simple i := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
    have hmul : ((cs.simple j * cs.simple i) ^ t * cs.simple j) *
        ((cs.simple i * cs.simple j) ^ t * cs.simple i)⁻¹ = 1 := by
      rw [mul_inv_rev, hinv_i, inv_simple_mul_simple_pow]
      calc ((cs.simple j * cs.simple i) ^ t * cs.simple j) *
            (cs.simple i * (cs.simple j * cs.simple i) ^ t)
          = (cs.simple j * cs.simple i) ^ t * (cs.simple j * cs.simple i) *
              (cs.simple j * cs.simple i) ^ t := by group
        _ = (cs.simple j * cs.simple i) ^ (2 * t + 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
        _ = 1 := hinv_ji
    exact eq_of_mul_inv_eq_one hmul

private lemma isNonneg_single {B : Type*} (i : B) : IsNonneg (simpleRoot i) := by
  classical
  intro j
  simp only [simpleRoot, Finsupp.single_apply]
  split_ifs <;> norm_num

private lemma isNonneg_smul {B : Type*} {r : ℝ} {v : B →₀ ℝ} (hr : 0 ≤ r) (hv : IsNonneg v) :
    IsNonneg (r • v) := fun j => by
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hr (hv j)

private lemma isNonneg_add {B : Type*} {u v : B →₀ ℝ} (hu : IsNonneg u) (hv : IsNonneg v) :
    IsNonneg (u + v) := fun j => by
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact add_nonneg (hu j) (hv j)

private lemma geometricForm_simpleRoot_self {B : Type*} (M : CoxeterMatrix B) (i : B) :
    M.geometricForm (simpleRoot i) (simpleRoot i) = 1 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal i]
  simp

private lemma altEndingIn_geomRep {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (k : ℕ) :
    cs.geometricRepresentation (cs.wordProd (altEndingIn j i k)) (simpleRoot i) =
      (if Even k then cheb (Real.cos (Real.pi / (M.M i j : ℝ))) (k + 1)
        else cheb (Real.cos (Real.pi / (M.M i j : ℝ))) k) • simpleRoot i +
      (if Even k then cheb (Real.cos (Real.pi / (M.M i j : ℝ))) k
        else cheb (Real.cos (Real.pi / (M.M i j : ℝ))) (k + 1)) • simpleRoot j := by
  let c := Real.cos (Real.pi / (M.M i j : ℝ))
  have hfi : M.geometricForm (simpleRoot i) (simpleRoot i) = 1 :=
    geometricForm_simpleRoot_self M i
  have hfj : M.geometricForm (simpleRoot j) (simpleRoot j) = 1 :=
    geometricForm_simpleRoot_self M j
  have hfij : M.geometricForm (simpleRoot i) (simpleRoot j) = -c := by
    rw [Glue.geometricForm_simpleRoot_simpleRoot]
  have hfji : M.geometricForm (simpleRoot j) (simpleRoot i) = -c := by
    rw [Glue.geometricForm_comm, hfij]
  have hsi_i : cs.geometricRepresentation (cs.simple i) (simpleRoot i) = -simpleRoot i := by
    rw [Glue.geometricRepresentation_simple_apply, hfi]
    module
  have hsi_j : cs.geometricRepresentation (cs.simple i) (simpleRoot j) =
      (2 * c) • simpleRoot i + simpleRoot j := by
    rw [Glue.geometricRepresentation_simple_apply, hfij]
    module
  have hsj_j : cs.geometricRepresentation (cs.simple j) (simpleRoot j) = -simpleRoot j := by
    rw [Glue.geometricRepresentation_simple_apply, hfj]
    module
  have hsj_i : cs.geometricRepresentation (cs.simple j) (simpleRoot i) =
      simpleRoot i + (2 * c) • simpleRoot j := by
    rw [Glue.geometricRepresentation_simple_apply, hfji]
    module
  induction k with
  | zero =>
    simp [altEndingIn, CoxeterSystem.wordProd, cheb]
  | succ k ih =>
    rw [altEndingIn_succ_left]
    have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte, CoxeterSystem.wordProd, List.map_cons, List.prod_cons]
      change cs.geometricRepresentation (cs.simple j * cs.wordProd (altEndingIn j i k))
          (simpleRoot i) = _
      rw [map_mul, Module.End.mul_apply, ih, map_add, map_smul, map_smul, hsj_i, hsj_j]
      simp only [hev, hk, not_true_eq_false, ↓reduceIte]
      have hcheb : cheb c (k + 2) = 2 * c * cheb c (k + 1) - cheb c k := rfl
      rw [hcheb]
      module
    · simp only [hk, ↓reduceIte, CoxeterSystem.wordProd, List.map_cons, List.prod_cons]
      change cs.geometricRepresentation (cs.simple i * cs.wordProd (altEndingIn j i k))
          (simpleRoot i) = _
      rw [map_mul, Module.End.mul_apply, ih, map_add, map_smul, map_smul, hsi_i, hsi_j]
      simp only [hev, hk, not_false_eq_true, ↓reduceIte]
      have hcheb : cheb c (k + 2) = 2 * c * cheb c (k + 1) - cheb c k := rfl
      rw [hcheb]
      module

private lemma nonneg_of_not_isRightDescent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W), cs.length w ≤ n → ∀ i : B, ¬ cs.IsRightDescent w i →
      IsNonneg (cs.geometricRepresentation w (simpleRoot i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw i hni
    by_cases hw1 : w = 1
    · subst hw1
      simp only [map_one, Module.End.one_apply]
      exact isNonneg_single i
    · obtain ⟨j, hdj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hji : j ≠ i := fun h => hni (h ▸ hdj)
      obtain ⟨u, k, hk_pos, huni, hunj, hlen, hprod⟩ :=
        exists_alt_descent cs (cs.length w) w le_rfl i j hni hdj
      have hk_bound : M.M i j = 0 ∨ (2 ≤ M.M i j ∧ k + 1 ≤ M.M i j) := by
        by_cases hm0 : M.M i j = 0
        · exact Or.inl hm0
        · right
          have hm1 : M.M i j ≠ 1 := M.off_diagonal i j hji.symm
          have hm2 : 2 ≤ M.M i j := by omega
          refine ⟨hm2, ?_⟩
          by_contra hk_gt
          have hmk : M.M i j ≤ k := by omega
          let m := M.M i j
          let d := k + 1 - m
          have hd_pos : 1 ≤ d := by omega
          have hdm : d + m = k + 1 := by omega
          have h_split : altEndingIn i j (k + 1) =
              (if Even m then altEndingIn i j d else altEndingIn j i d) ++ altEndingIn i j m := by
            rw [← hdm, altEndingIn_add]
          let pref := if Even m then altEndingIn i j d else altEndingIn j i d
          have hpref_len : pref.length = d := by
            by_cases hm_ev : Even m <;> simp [pref, hm_ev, altEndingIn_length]
          have hpref_ne : pref ≠ [] := by
            intro h
            rw [h] at hpref_len
            simp at hpref_len
            omega
          let pref' := pref.dropLast
          have hpref'_len : pref'.length + 1 = d := by
            rw [List.length_dropLast, hpref_len]
            omega
          have hlast_eq : pref.getLast hpref_ne = if Even m then i else j := by
            have hd_eq : d = (d - 1) + 1 := by omega
            by_cases hm_ev : Even m
            · simp only [pref, hm_ev, ↓reduceIte]
              have h_alt : altEndingIn i j d = altEndingIn j i (d - 1) ++ [i] := by
                rw [hd_eq]; rfl
              simp [h_alt]
            · simp only [pref, hm_ev, ↓reduceIte]
              have h_alt : altEndingIn j i d = altEndingIn i j (d - 1) ++ [j] := by
                rw [hd_eq]; rfl
              simp [h_alt]
          have hm_eq : m = (m - 1) + 1 := by omega
          have halt_tail : altEndingIn j i m =
              (if Even m then i else j) :: altEndingIn j i (m - 1) := by
            conv_lhs => rw [hm_eq]
            rw [altEndingIn_succ_left]
            have hev : Even (m - 1) ↔ ¬ Even m := by
              have : m = (m - 1) + 1 := hm_eq
              rw [this, Nat.even_add_one]
              simp
            by_cases hm_ev : Even m <;> simp [hm_ev, hev]
          have hprod_si : w * cs.simple i =
              u * cs.wordProd (pref' ++ altEndingIn j i (m - 1)) := by
            have h1 : altEndingIn i j (k + 1) = altEndingIn j i k ++ [i] := rfl
            have h2 : w * cs.simple i = u * cs.wordProd (altEndingIn i j (k + 1)) := by
              rw [hprod, h1, cs.wordProd_append, mul_assoc]
              simp [CoxeterSystem.wordProd]
            rw [h2, h_split]
            change u * cs.wordProd (pref ++ altEndingIn i j m) = _
            rw [cs.wordProd_append, ← wordProd_altEndingIn_swap cs i j]
            have hpref_split : pref = pref' ++ [pref.getLast hpref_ne] :=
              (List.dropLast_append_getLast hpref_ne).symm
            rw [hpref_split, hlast_eq, halt_tail, cs.wordProd_append, cs.wordProd_append]
            have hcons : cs.wordProd ((if Even m then i else j) :: altEndingIn j i (m - 1)) =
                cs.simple (if Even m then i else j) * cs.wordProd (altEndingIn j i (m - 1)) := by
              simp [CoxeterSystem.wordProd]
            rw [hcons]
            have hsingle : cs.wordProd [if Even m then i else j] =
                cs.simple (if Even m then i else j) := by
              simp [CoxeterSystem.wordProd]
            rw [hsingle]
            have hsq : cs.simple (if Even m then i else j) * cs.simple (if Even m then i else j) = 1 := by
              rw [← sq, cs.simple_sq]
            rw [mul_assoc (cs.wordProd pref'), ← mul_assoc (cs.simple _), hsq, one_mul]
          have hlen_si := (CoxeterSystem.not_isRightDescent_iff cs).mp hni
          have hle1 : cs.length (w * cs.simple i) ≤
              cs.length u + cs.length (cs.wordProd (pref' ++ altEndingIn j i (m - 1))) := by
            rw [hprod_si]
            exact cs.length_mul_le _ _
          have hle2 : cs.length (cs.wordProd (pref' ++ altEndingIn j i (m - 1))) ≤
              (pref' ++ altEndingIn j i (m - 1)).length := cs.length_wordProd_le _
          have hlen_word : (pref' ++ altEndingIn j i (m - 1)).length = k - 1 := by
            rw [List.length_append, altEndingIn_length]
            omega
          omega
      have hu_len : cs.length u < n := by omega
      have hui : IsNonneg (cs.geometricRepresentation u (simpleRoot i)) :=
        ih (cs.length u) hu_len u le_rfl i huni
      have huj : IsNonneg (cs.geometricRepresentation u (simpleRoot j)) :=
        ih (cs.length u) hu_len u le_rfl j hunj
      rw [hprod, map_mul, Module.End.mul_apply, altEndingIn_geomRep, map_add, map_smul, map_smul]
      refine isNonneg_add (isNonneg_smul ?_ hui) (isNonneg_smul ?_ huj)
      · by_cases hk_ev : Even k
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg hk_bound
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg (hk_bound.imp_right fun ⟨h2, hle⟩ => ⟨h2, by omega⟩)
      · by_cases hk_ev : Even k
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg (hk_bound.imp_right fun ⟨h2, hle⟩ => ⟨h2, by omega⟩)
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg hk_bound

private lemma nonneg_neg_of_isRightDescent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (h : cs.IsRightDescent w i) :
    IsNonneg (-cs.geometricRepresentation w (simpleRoot i)) := by
  let w' := w * cs.simple i
  have hlen : cs.length w' + 1 = cs.length w := (CoxeterSystem.isRightDescent_iff cs).mp h
  have hnw' : ¬ cs.IsRightDescent w' i := by
    intro h'
    have h1 := (CoxeterSystem.isRightDescent_iff cs).mp h'
    have hmul : w' * cs.simple i = w := by
      dsimp [w']
      rw [mul_assoc, ← sq, cs.simple_sq i, mul_one]
    rw [hmul] at h1
    omega
  have hnn := nonneg_of_not_isRightDescent cs (cs.length w') w' le_rfl i hnw'
  have heq : cs.geometricRepresentation w' (simpleRoot i) =
      -cs.geometricRepresentation w (simpleRoot i) := by
    dsimp [w']
    rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
      geometricForm_simpleRoot_self]
    have h2 : simpleRoot i - (2 * 1 : ℝ) • simpleRoot i = -simpleRoot i := by module
    rw [h2, map_neg]
  rwa [heq] at hnn

/-- `Fan(Q)` coarsens the Coxeter fan): every facet of a maximal cone `σ_C` spans a reflecting
hyperplane; for `a ∈ C` there is a positive root orthogonal to `x_b`, `b ∈ C \ {a}`, and not to `x_a`. -/
theorem wall_exists (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ clusters Q) (a : Q.B →₀ ℝ) (ha : a ∈ C) :
    ∃ β, IsWall Q C a β := by
  have hC_mem := Finset.mem_filter.mp hC
  have hC_gamma : C ∈ gammaC Q.chi := hC_mem.1
  have hC_card : C.card = Fintype.card Q.B := hC_mem.2
  have hCa_gamma : C.erase a ∈ gammaC Q.chi := by
    simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hC_gamma ⊢
    exact ⟨Finset.Subset.trans (Finset.erase_subset a C) hC_gamma.1,
      fun x hx y hy hxy => hC_gamma.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy⟩
  have hLI : LinearIndependent ℝ (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) :=
    (F72.full_face_fix Q.cs Q.irr Q.chi C hC_gamma).1
  obtain ⟨z, hz⟩ := (F72.full_face_fix Q.cs Q.irr Q.chi (C.erase a) hCa_gamma).2
  let H : Submodule ℝ (Q.B →₀ ℝ) := Submodule.span ℝ (xv Q.chi '' ↑(C.erase a))
  have hH_eq : (Q.cs.geometricRepresentation z - 1).ker = H := hz
  have hspan_top : Submodule.span ℝ (xv Q.chi '' ↑C) = ⊤ := by
    have : Nonempty C := ⟨⟨a, ha⟩⟩
    have hcard : Fintype.card C = Module.finrank ℝ (Q.B →₀ ℝ) := by
      rw [Fintype.card_coe, hC_card, Module.finrank_finsupp_self]
    have htop := hLI.span_eq_top_of_card_eq_finrank hcard
    have hrange : Set.range (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) = xv Q.chi '' ↑C := by
      ext v
      simp
    rwa [hrange] at htop
  have ha_not_mem : xv Q.chi a ∉ H := by
    intro hmem
    have himg : xv Q.chi '' ↑(C.erase a) =
        (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) '' {x : C | x ≠ ⟨a, ha⟩} := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, ne_eq, Set.mem_ofPred_eq,
        Subtype.exists]
      constructor
      · rintro ⟨b, ⟨hba, hbC⟩, rfl⟩
        exact ⟨b, hbC, fun h => hba (congrArg Subtype.val h), rfl⟩
      · rintro ⟨b, hbC, hba, rfl⟩
        exact ⟨b, ⟨fun h => hba (Subtype.ext h), hbC⟩, rfl⟩
    have hnot : (⟨a, ha⟩ : C) ∉ ({x : C | x ≠ ⟨a, ha⟩} : Set C) := by simp
    have := hLI.notMem_span_image hnot
    dsimp [H] at hmem
    rw [himg] at hmem
    exact this hmem
  have hz1 : z ≠ 1 := by
    intro h
    subst h
    have hmem : xv Q.chi a ∈ (Q.cs.geometricRepresentation 1 - 1).ker := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_one, Module.End.one_apply, sub_self]
    rw [hH_eq] at hmem
    exact ha_not_mem hmem
  -- Construct x₀ in the open fundamental chamber
  let Φ : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B → ℝ) :=
    { toFun := fun y i => Q.M.geometricForm (simpleRoot i) y
      map_add' := fun y₁ y₂ => by ext i; simp [map_add]
      map_smul' := fun r y => by ext i; simp [map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy0 : ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) y = 0 := fun i => congrFun hy i
    have hsum : y = ∑ i : Q.B, y i • simpleRoot i := by
      calc y = y.sum Finsupp.single := (Finsupp.sum_single y).symm
        _ = ∑ i ∈ y.support, Finsupp.single i (y i) := rfl
        _ = ∑ i : Q.B, Finsupp.single i (y i) :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
              simp only [Finsupp.mem_support_iff, not_not] at hi
              simp [hi]
        _ = ∑ i : Q.B, y i • simpleRoot i :=
            Finset.sum_congr rfl fun i _ => by simp [simpleRoot, Finsupp.smul_single]
    have hform : Q.M.geometricForm y y = 0 := by
      conv_lhs => arg 1; rw [hsum]
      simp [map_sum, map_smul, hy0]
    by_contra hne
    have hpos := Glue.geometricForm_pos Q.cs y hne
    linarith
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hΦ_inj
    · rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card]
  obtain ⟨x₀, hx₀⟩ := hΦ_surj (fun _ => 1)
  have hx₀_apply : ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) x₀ = 1 :=
    fun i => congrFun hx₀ i
  -- Every x ∈ H lies in some root hyperplane
  have hH_union : (H : Set (Q.B →₀ ℝ)) ⊆
      ⋃ (p : Q.G × Q.B), ((Q.M.geometricForm (Q.cs.geometricRepresentation p.1 (simpleRoot p.2))).ker : Set (Q.B →₀ ℝ)) := by
    intro x hx
    have hx_fix : Q.cs.geometricRepresentation z x = x := by
      have hx' : x ∈ (Q.cs.geometricRepresentation z - 1).ker := hH_eq.symm ▸ hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx'
      exact hx'
    let f : Q.G → ℝ := fun w => Q.M.geometricForm x₀ (Q.cs.geometricRepresentation w⁻¹ x)
    obtain ⟨w, hw_max⟩ := Finite.exists_max f
    let y := Q.cs.geometricRepresentation w⁻¹ x
    have hy_nonneg : ∀ i : Q.B, 0 ≤ Q.M.geometricForm (simpleRoot i) y := by
      intro i
      have hle : f (w * Q.cs.simple i) ≤ f w := hw_max (w * Q.cs.simple i)
      have hinv_s : (Q.cs.simple i)⁻¹ = Q.cs.simple i :=
        inv_eq_iff_mul_eq_one.mpr (by rw [← sq, Q.cs.simple_sq])
      have hw' : (w * Q.cs.simple i)⁻¹ = Q.cs.simple i * w⁻¹ := by
        rw [mul_inv_rev, hinv_s]
      have hf1 : f (w * Q.cs.simple i) =
          Q.M.geometricForm x₀ (Q.cs.geometricRepresentation (Q.cs.simple i) y) := by
        dsimp [f, y]
        rw [hw', map_mul, Module.End.mul_apply]
      rw [hf1, Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
        Glue.geometricForm_comm x₀ (simpleRoot i), hx₀_apply i, smul_eq_mul, mul_one] at hle
      dsimp [f, y] at hle
      linarith
    have hy_not_pos : ¬ (∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) y) := by
      intro hy_pos
      let u := w⁻¹ * z * w
      have hu1 : u ≠ 1 := by
        intro h
        apply hz1
        have : z = w * u * w⁻¹ := by dsimp [u]; group
        rw [h, mul_one, mul_inv_cancel] at this
        exact this
      have huy : Q.cs.geometricRepresentation u y = y := by
        dsimp [u, y]
        rw [mul_assoc, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        have hw_cancel : Q.cs.geometricRepresentation w (Q.cs.geometricRepresentation w⁻¹ x) = x := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [hw_cancel, hx_fix]
      have hu_inv1 : u⁻¹ ≠ 1 := inv_ne_one.mpr hu1
      obtain ⟨i, hdi⟩ := Q.cs.exists_rightDescent_of_ne_one hu_inv1
      let γ := -Q.cs.geometricRepresentation u⁻¹ (simpleRoot i)
      have hγ_nn : IsNonneg γ := nonneg_neg_of_isRightDescent Q.cs u⁻¹ i hdi
      have hγ_form : Q.M.geometricForm γ γ = 1 := by
        simp only [γ, map_neg, LinearMap.neg_apply, neg_neg,
          Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
      have hγ_ne : γ ≠ 0 := by
        intro h0
        rw [h0] at hγ_form
        simp at hγ_form
      have hγ_pos_coord : ∃ j : Q.B, 0 < γ j := by
        by_contra hno
        push Not at hno
        apply hγ_ne
        ext j
        exact le_antisymm (hno j) (hγ_nn j)
      have hγ_sum : γ = ∑ j : Q.B, γ j • simpleRoot j := by
        calc γ = γ.sum Finsupp.single := (Finsupp.sum_single γ).symm
          _ = ∑ j ∈ γ.support, Finsupp.single j (γ j) := rfl
          _ = ∑ j : Q.B, Finsupp.single j (γ j) :=
              Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
                simp only [Finsupp.mem_support_iff, not_not] at hj
                simp [hj]
          _ = ∑ j : Q.B, γ j • simpleRoot j :=
              Finset.sum_congr rfl fun j _ => by simp [simpleRoot, Finsupp.smul_single]
      have hγ_y_pos : 0 < Q.M.geometricForm γ y := by
        conv_rhs => rw [hγ_sum]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_pos' (fun j _ => mul_nonneg (hγ_nn j) (hy_pos j).le) ?_
        obtain ⟨j, hj⟩ := hγ_pos_coord
        exact ⟨j, Finset.mem_univ j, mul_pos hj (hy_pos j)⟩
      have hcontra : Q.M.geometricForm (simpleRoot i) y = -Q.M.geometricForm γ y := by
        have h1 := F59.BaseApi.bh_form_sigma_right Q.cs u (simpleRoot i) y
        rw [huy] at h1
        dsimp [γ]
        rw [map_neg, LinearMap.neg_apply, ← h1]
        ring
      have hpos_i := hy_pos i
      linarith
    have hex_zero : ∃ i : Q.B, Q.M.geometricForm (simpleRoot i) y = 0 := by
      by_contra hno
      push Not at hno
      exact hy_not_pos fun i => lt_of_le_of_ne (hy_nonneg i) (Ne.symm (hno i))
    obtain ⟨i, hi⟩ := hex_zero
    rw [Set.mem_iUnion]
    refine ⟨(w, i), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hx_eq : x = Q.cs.geometricRepresentation w y := by
      dsimp [y]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    conv_lhs => rw [hx_eq]
    rw [Glue.geometricForm_geometricRepresentation, hi]
  obtain ⟨⟨w, i⟩, hle⟩ := submodule_subset_iUnion_of_finite H _ hH_union
  let β₀ := Q.cs.geometricRepresentation w (simpleRoot i)
  have hβ₀_ker : H ≤ (Q.M.geometricForm β₀).ker := hle
  have hβ₀_a : Q.M.geometricForm β₀ (xv Q.chi a) ≠ 0 := by
    intro ha0
    have hC_sub_ker : Submodule.span ℝ (xv Q.chi '' ↑C) ≤ (Q.M.geometricForm β₀).ker := by
      rw [Submodule.span_le]
      rintro v ⟨b, hbC, rfl⟩
      by_cases hba : b = a
      · subst hba
        exact ha0
      · exact hβ₀_ker (Submodule.subset_span ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hba, hbC⟩), rfl⟩)
    rw [hspan_top] at hC_sub_ker
    have hβ_mem : β₀ ∈ (Q.M.geometricForm β₀).ker := hC_sub_ker Submodule.mem_top
    rw [LinearMap.mem_ker] at hβ_mem
    have hβ_form : Q.M.geometricForm β₀ β₀ = 1 := by
      dsimp [β₀]
      rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
    linarith
  have hβ₀_b : ∀ b ∈ C, b ≠ a → fm Q β₀ (xv Q.chi b) = 0 := by
    intro b hbC hba
    have hmem : xv Q.chi b ∈ (Q.M.geometricForm β₀).ker :=
      hβ₀_ker (Submodule.subset_span ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hba, hbC⟩), rfl⟩)
    exact hmem
  by_cases hdw : Q.cs.IsRightDescent w i
  · refine ⟨-β₀, ⟨⟨⟨w * Q.cs.simple i, i, ?_⟩, nonneg_neg_of_isRightDescent Q.cs w i hdw⟩, ?_, ?_⟩⟩
    · rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
        geometricForm_simpleRoot_self]
      have h2 : simpleRoot i - (2 * 1 : ℝ) • simpleRoot i = -simpleRoot i := by module
      rw [h2, map_neg]
    · intro b hbC hba
      simp only [fm, map_neg, LinearMap.neg_apply, neg_eq_zero]
      exact hβ₀_b b hbC hba
    · simp only [fm, map_neg, LinearMap.neg_apply, neg_ne_zero]
      exact hβ₀_a
  · refine ⟨β₀, ⟨⟨⟨w, i, rfl⟩, nonneg_of_not_isRightDescent Q.cs (Q.cs.length w) w le_rfl i hdw⟩,
      hβ₀_b, hβ₀_a⟩⟩

theorem wallRoot_spec (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ clusters Q) (a : Q.B →₀ ℝ) (ha : a ∈ C) :
    IsWall Q C a (wallRoot Q C a) :=
  Classical.epsilon_spec (wall_exists Q C hC a ha)

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FanSel

def isLeftD {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) : Prop :=
  cs.IsRightDescent w⁻¹ i

noncomputable def Inv {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (w : W) : Finset (B →₀ ℝ) := by
  classical exact ((aPos cs).filter IsNonneg).filter (fun β => ¬ IsNonneg (cs.geometricRepresentation w⁻¹ β))

def leR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u w : W) : Prop :=
  cs.length u + cs.length (u⁻¹ * w) = cs.length w

def inParabolic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W) : Prop :=
  ∃ L : List B, (∀ i ∈ L, i ∈ K) ∧ w = cs.wordProd L

end FanSel

namespace FanSelS1

open FanSel

private def altEndingIn {B : Type*} (j i : B) : ℕ → List B
  | 0 => []
  | k + 1 => altEndingIn i j k ++ [j]

private lemma altEndingIn_length {B : Type*} (j i : B) (k : ℕ) :
    (altEndingIn j i k).length = k := by
  induction k generalizing j i with
  | zero => rfl
  | succ k ih => simp [altEndingIn, ih]

private lemma altEndingIn_succ_left {B : Type*} (j i : B) (k : ℕ) :
    altEndingIn j i (k + 1) = (if Even k then j else i) :: altEndingIn j i k := by
  induction k generalizing j i with
  | zero => simp [altEndingIn]
  | succ k ih =>
    have h1 : altEndingIn j i (k + 2) = altEndingIn i j (k + 1) ++ [j] := rfl
    rw [h1, ih i j]
    have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    by_cases hk : Even k
    · simp [hk, hev, altEndingIn]
    · simp [hk, hev, altEndingIn]

private lemma exists_alt_descent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (v : W), cs.length v ≤ n → ∀ (i j : B),
      ¬ cs.IsRightDescent v i → cs.IsRightDescent v j →
      ∃ (u : W) (k : ℕ), 0 < k ∧ ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        cs.length u + k = cs.length v ∧ v = u * cs.wordProd (altEndingIn j i k) := by
  intro n
  induction n with
  | zero =>
    intro v hv i j _ hdj
    have hlen := (CoxeterSystem.isRightDescent_iff cs).mp hdj
    omega
  | succ n ih =>
    intro v hv i j hni hdj
    let v' := v * cs.simple j
    have hlenv' : cs.length v' + 1 = cs.length v := (CoxeterSystem.isRightDescent_iff cs).mp hdj
    have hv'n : cs.length v' ≤ n := by omega
    have hnj' : ¬ cs.IsRightDescent v' j := by
      intro hdj'
      have h1 := (CoxeterSystem.isRightDescent_iff cs).mp hdj'
      have hmul : v' * cs.simple j = v := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hmul] at h1
      omega
    by_cases hdi' : cs.IsRightDescent v' i
    · obtain ⟨u, k', hk', hnj, hni', hlen, hprod⟩ := ih v' hv'n j i hnj' hdi'
      refine ⟨u, k' + 1, Nat.succ_pos k', hni', hnj, by omega, ?_⟩
      have hv_eq : v = v' * cs.simple j := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hv_eq, hprod, altEndingIn, cs.wordProd_append, mul_assoc]
      simp [CoxeterSystem.wordProd]
    · refine ⟨v', 1, Nat.one_pos, hdi', hnj', hlenv', ?_⟩
      have hv_eq : v = v' * cs.simple j := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hv_eq]
      simp [altEndingIn, CoxeterSystem.wordProd]

private def cheb (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * c * cheb c (n + 1) - cheb c n

private lemma cheb_one (n : ℕ) : cheb 1 n = (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      rw [cheb, ih (n + 1) (by omega), ih n (by omega)]
      push_cast
      ring

private lemma sin_mul_cheb (θ : ℝ) (n : ℕ) :
    Real.sin θ * cheb (Real.cos θ) n = Real.sin ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      rw [cheb, mul_sub, ← mul_assoc, mul_comm (Real.sin θ) (2 * Real.cos θ), mul_assoc,
        ih (n + 1) (by omega), ih n (by omega)]
      have hadd : Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
            Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        have : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        rw [this, Real.sin_add]
      have hsub : Real.sin ((n : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
            Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        have : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [this, Real.sin_sub]
      linarith

private lemma cheb_nonneg {m n : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ n ≤ m)) :
    0 ≤ cheb (Real.cos (Real.pi / (m : ℝ))) n := by
  rcases hm with rfl | ⟨hm2, hnm⟩
  · simp [cheb_one]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hθ_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
    have hθ_lt : Real.pi / (m : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hmul_nonneg : 0 ≤ (n : ℝ) * (Real.pi / (m : ℝ)) := by positivity
    have hmul_le : (n : ℝ) * (Real.pi / (m : ℝ)) ≤ Real.pi := by
      have hn_le : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      calc (n : ℝ) * (Real.pi / (m : ℝ))
          ≤ (m : ℝ) * (Real.pi / (m : ℝ)) := mul_le_mul_of_nonneg_right hn_le hθ_pos.le
        _ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'
    have hsin_n : 0 ≤ Real.sin ((n : ℝ) * (Real.pi / (m : ℝ))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hmul_nonneg hmul_le
    rw [← sin_mul_cheb] at hsin_n
    exact nonneg_of_mul_nonneg_right hsin_n hsin_pos

private lemma altEndingIn_add {B : Type*} (a b : B) (d m : ℕ) :
    altEndingIn a b (d + m) =
      (if Even m then altEndingIn a b d else altEndingIn b a d) ++ altEndingIn a b m := by
  induction m generalizing a b with
  | zero => simp [altEndingIn]
  | succ m ih =>
    have h1 : altEndingIn a b (d + (m + 1)) = altEndingIn b a (d + m) ++ [a] := rfl
    rw [h1, ih b a, List.append_assoc]
    have hev : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
    by_cases hm : Even m
    · simp [hm, hev, altEndingIn]
    · simp [hm, hev, altEndingIn]

private lemma wordProd_altEndingIn_even {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (t : ℕ) :
    cs.wordProd (altEndingIn j i (2 * t)) = (cs.simple i * cs.simple j) ^ t := by
  induction t with
  | zero => simp [altEndingIn, CoxeterSystem.wordProd]
  | succ t ih =>
    have h1 : altEndingIn j i (2 * (t + 1)) = (altEndingIn j i (2 * t) ++ [i]) ++ [j] := rfl
    rw [h1, cs.wordProd_append, cs.wordProd_append, ih]
    simp only [CoxeterSystem.wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [pow_succ, mul_assoc]

private lemma wordProd_altEndingIn_odd {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (t : ℕ) :
    cs.wordProd (altEndingIn j i (2 * t + 1)) = (cs.simple j * cs.simple i) ^ t * cs.simple j := by
  have h1 : altEndingIn j i (2 * t + 1) = altEndingIn i j (2 * t) ++ [j] := rfl
  rw [h1, cs.wordProd_append, wordProd_altEndingIn_even]
  simp [CoxeterSystem.wordProd]

private lemma inv_simple_mul_simple_pow {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) (t : ℕ) :
    ((cs.simple i * cs.simple j) ^ t)⁻¹ = (cs.simple j * cs.simple i) ^ t := by
  have hinv_i : (cs.simple i)⁻¹ = cs.simple i := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
  have hinv_j : (cs.simple j)⁻¹ = cs.simple j := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
  rw [← inv_pow, mul_inv_rev, hinv_i, hinv_j]

private lemma wordProd_altEndingIn_swap {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) :
    cs.wordProd (altEndingIn j i (M.M i j)) = cs.wordProd (altEndingIn i j (M.M i j)) := by
  have hpow : (cs.simple i * cs.simple j) ^ M.M i j = 1 := cs.simple_mul_simple_pow i j
  rcases Nat.even_or_odd (M.M i j) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hm : M.M i j = 2 * t := by omega
    rw [hm, wordProd_altEndingIn_even, wordProd_altEndingIn_even]
    rw [hm, two_mul, pow_add] at hpow
    have hinv : (cs.simple i * cs.simple j) ^ t = ((cs.simple i * cs.simple j) ^ t)⁻¹ :=
      eq_inv_of_mul_eq_one_left hpow
    rw [hinv, inv_simple_mul_simple_pow]
  · have hm : M.M i j = 2 * t + 1 := ht
    rw [hm, wordProd_altEndingIn_odd, wordProd_altEndingIn_odd]
    have hinv_ji : ((cs.simple j * cs.simple i) ^ (2 * t + 1)) = 1 := by
      rw [← inv_simple_mul_simple_pow, ← hm, hpow, inv_one]
    have hinv_i : (cs.simple i)⁻¹ = cs.simple i := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
    have hmul : ((cs.simple j * cs.simple i) ^ t * cs.simple j) *
        ((cs.simple i * cs.simple j) ^ t * cs.simple i)⁻¹ = 1 := by
      rw [mul_inv_rev, hinv_i, inv_simple_mul_simple_pow]
      calc ((cs.simple j * cs.simple i) ^ t * cs.simple j) *
            (cs.simple i * (cs.simple j * cs.simple i) ^ t)
          = (cs.simple j * cs.simple i) ^ t * (cs.simple j * cs.simple i) *
              (cs.simple j * cs.simple i) ^ t := by group
        _ = (cs.simple j * cs.simple i) ^ (2 * t + 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
        _ = 1 := hinv_ji
    exact eq_of_mul_inv_eq_one hmul

lemma isNonneg_single {B : Type*} (i : B) : IsNonneg (simpleRoot i) := by
  classical
  intro j
  simp only [simpleRoot, Finsupp.single_apply]
  split_ifs <;> norm_num

lemma isNonneg_smul {B : Type*} {r : ℝ} {v : B →₀ ℝ} (hr : 0 ≤ r) (hv : IsNonneg v) :
    IsNonneg (r • v) := fun j => by
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hr (hv j)

lemma isNonneg_add {B : Type*} {u v : B →₀ ℝ} (hu : IsNonneg u) (hv : IsNonneg v) :
    IsNonneg (u + v) := fun j => by
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact add_nonneg (hu j) (hv j)

lemma geometricForm_simpleRoot_self {B : Type*} (M : CoxeterMatrix B) (i : B) :
    M.geometricForm (simpleRoot i) (simpleRoot i) = 1 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal i]
  simp

private lemma altEndingIn_geomRep {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (k : ℕ) :
    cs.geometricRepresentation (cs.wordProd (altEndingIn j i k)) (simpleRoot i) =
      (if Even k then cheb (Real.cos (Real.pi / (M.M i j : ℝ))) (k + 1)
        else cheb (Real.cos (Real.pi / (M.M i j : ℝ))) k) • simpleRoot i +
      (if Even k then cheb (Real.cos (Real.pi / (M.M i j : ℝ))) k
        else cheb (Real.cos (Real.pi / (M.M i j : ℝ))) (k + 1)) • simpleRoot j := by
  let c := Real.cos (Real.pi / (M.M i j : ℝ))
  have hfi : M.geometricForm (simpleRoot i) (simpleRoot i) = 1 :=
    geometricForm_simpleRoot_self M i
  have hfj : M.geometricForm (simpleRoot j) (simpleRoot j) = 1 :=
    geometricForm_simpleRoot_self M j
  have hfij : M.geometricForm (simpleRoot i) (simpleRoot j) = -c := by
    rw [Glue.geometricForm_simpleRoot_simpleRoot]
  have hfji : M.geometricForm (simpleRoot j) (simpleRoot i) = -c := by
    rw [Glue.geometricForm_comm, hfij]
  have hsi_i : cs.geometricRepresentation (cs.simple i) (simpleRoot i) = -simpleRoot i := by
    rw [Glue.geometricRepresentation_simple_apply, hfi]
    module
  have hsi_j : cs.geometricRepresentation (cs.simple i) (simpleRoot j) =
      (2 * c) • simpleRoot i + simpleRoot j := by
    rw [Glue.geometricRepresentation_simple_apply, hfij]
    module
  have hsj_j : cs.geometricRepresentation (cs.simple j) (simpleRoot j) = -simpleRoot j := by
    rw [Glue.geometricRepresentation_simple_apply, hfj]
    module
  have hsj_i : cs.geometricRepresentation (cs.simple j) (simpleRoot i) =
      simpleRoot i + (2 * c) • simpleRoot j := by
    rw [Glue.geometricRepresentation_simple_apply, hfji]
    module
  induction k with
  | zero =>
    simp [altEndingIn, CoxeterSystem.wordProd, cheb]
  | succ k ih =>
    rw [altEndingIn_succ_left]
    have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte, CoxeterSystem.wordProd, List.map_cons, List.prod_cons]
      change cs.geometricRepresentation (cs.simple j * cs.wordProd (altEndingIn j i k))
          (simpleRoot i) = _
      rw [map_mul, Module.End.mul_apply, ih, map_add, map_smul, map_smul, hsj_i, hsj_j]
      simp only [hev, hk, not_true_eq_false, ↓reduceIte]
      have hcheb : cheb c (k + 2) = 2 * c * cheb c (k + 1) - cheb c k := rfl
      rw [hcheb]
      module
    · simp only [hk, ↓reduceIte, CoxeterSystem.wordProd, List.map_cons, List.prod_cons]
      change cs.geometricRepresentation (cs.simple i * cs.wordProd (altEndingIn j i k))
          (simpleRoot i) = _
      rw [map_mul, Module.End.mul_apply, ih, map_add, map_smul, map_smul, hsi_i, hsi_j]
      simp only [hev, hk, not_false_eq_true, ↓reduceIte]
      have hcheb : cheb c (k + 2) = 2 * c * cheb c (k + 1) - cheb c k := rfl
      rw [hcheb]
      module

lemma nonneg_of_not_isRightDescent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W), cs.length w ≤ n → ∀ i : B, ¬ cs.IsRightDescent w i →
      IsNonneg (cs.geometricRepresentation w (simpleRoot i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw i hni
    by_cases hw1 : w = 1
    · subst hw1
      simp only [map_one, Module.End.one_apply]
      exact isNonneg_single i
    · obtain ⟨j, hdj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hji : j ≠ i := fun h => hni (h ▸ hdj)
      obtain ⟨u, k, hk_pos, huni, hunj, hlen, hprod⟩ :=
        exists_alt_descent cs (cs.length w) w le_rfl i j hni hdj
      have hk_bound : M.M i j = 0 ∨ (2 ≤ M.M i j ∧ k + 1 ≤ M.M i j) := by
        by_cases hm0 : M.M i j = 0
        · exact Or.inl hm0
        · right
          have hm1 : M.M i j ≠ 1 := M.off_diagonal i j hji.symm
          have hm2 : 2 ≤ M.M i j := by omega
          refine ⟨hm2, ?_⟩
          by_contra hk_gt
          have hmk : M.M i j ≤ k := by omega
          let m := M.M i j
          let d := k + 1 - m
          have hd_pos : 1 ≤ d := by omega
          have hdm : d + m = k + 1 := by omega
          have h_split : altEndingIn i j (k + 1) =
              (if Even m then altEndingIn i j d else altEndingIn j i d) ++ altEndingIn i j m := by
            rw [← hdm, altEndingIn_add]
          let pref := if Even m then altEndingIn i j d else altEndingIn j i d
          have hpref_len : pref.length = d := by
            by_cases hm_ev : Even m <;> simp [pref, hm_ev, altEndingIn_length]
          have hpref_ne : pref ≠ [] := by
            intro h
            rw [h] at hpref_len
            simp at hpref_len
            omega
          let pref' := pref.dropLast
          have hpref'_len : pref'.length + 1 = d := by
            rw [List.length_dropLast, hpref_len]
            omega
          have hlast_eq : pref.getLast hpref_ne = if Even m then i else j := by
            have hd_eq : d = (d - 1) + 1 := by omega
            by_cases hm_ev : Even m
            · simp only [pref, hm_ev, ↓reduceIte]
              have h_alt : altEndingIn i j d = altEndingIn j i (d - 1) ++ [i] := by
                rw [hd_eq]; rfl
              simp [h_alt]
            · simp only [pref, hm_ev, ↓reduceIte]
              have h_alt : altEndingIn j i d = altEndingIn i j (d - 1) ++ [j] := by
                rw [hd_eq]; rfl
              simp [h_alt]
          have hm_eq : m = (m - 1) + 1 := by omega
          have halt_tail : altEndingIn j i m =
              (if Even m then i else j) :: altEndingIn j i (m - 1) := by
            conv_lhs => rw [hm_eq]
            rw [altEndingIn_succ_left]
            have hev : Even (m - 1) ↔ ¬ Even m := by
              have : m = (m - 1) + 1 := hm_eq
              rw [this, Nat.even_add_one]
              simp
            by_cases hm_ev : Even m <;> simp [hm_ev, hev]
          have hprod_si : w * cs.simple i =
              u * cs.wordProd (pref' ++ altEndingIn j i (m - 1)) := by
            have h1 : altEndingIn i j (k + 1) = altEndingIn j i k ++ [i] := rfl
            have h2 : w * cs.simple i = u * cs.wordProd (altEndingIn i j (k + 1)) := by
              rw [hprod, h1, cs.wordProd_append, mul_assoc]
              simp [CoxeterSystem.wordProd]
            rw [h2, h_split]
            change u * cs.wordProd (pref ++ altEndingIn i j m) = _
            rw [cs.wordProd_append, ← wordProd_altEndingIn_swap cs i j]
            have hpref_split : pref = pref' ++ [pref.getLast hpref_ne] :=
              (List.dropLast_append_getLast hpref_ne).symm
            rw [hpref_split, hlast_eq, halt_tail, cs.wordProd_append, cs.wordProd_append]
            have hcons : cs.wordProd ((if Even m then i else j) :: altEndingIn j i (m - 1)) =
                cs.simple (if Even m then i else j) * cs.wordProd (altEndingIn j i (m - 1)) := by
              simp [CoxeterSystem.wordProd]
            rw [hcons]
            have hsingle : cs.wordProd [if Even m then i else j] =
                cs.simple (if Even m then i else j) := by
              simp [CoxeterSystem.wordProd]
            rw [hsingle]
            have hsq : cs.simple (if Even m then i else j) * cs.simple (if Even m then i else j) = 1 := by
              rw [← sq, cs.simple_sq]
            rw [mul_assoc (cs.wordProd pref'), ← mul_assoc (cs.simple _), hsq, one_mul]
          have hlen_si := (CoxeterSystem.not_isRightDescent_iff cs).mp hni
          have hle1 : cs.length (w * cs.simple i) ≤
              cs.length u + cs.length (cs.wordProd (pref' ++ altEndingIn j i (m - 1))) := by
            rw [hprod_si]
            exact cs.length_mul_le _ _
          have hle2 : cs.length (cs.wordProd (pref' ++ altEndingIn j i (m - 1))) ≤
              (pref' ++ altEndingIn j i (m - 1)).length := cs.length_wordProd_le _
          have hlen_word : (pref' ++ altEndingIn j i (m - 1)).length = k - 1 := by
            rw [List.length_append, altEndingIn_length]
            omega
          omega
      have hu_len : cs.length u < n := by omega
      have hui : IsNonneg (cs.geometricRepresentation u (simpleRoot i)) :=
        ih (cs.length u) hu_len u le_rfl i huni
      have huj : IsNonneg (cs.geometricRepresentation u (simpleRoot j)) :=
        ih (cs.length u) hu_len u le_rfl j hunj
      rw [hprod, map_mul, Module.End.mul_apply, altEndingIn_geomRep, map_add, map_smul, map_smul]
      refine isNonneg_add (isNonneg_smul ?_ hui) (isNonneg_smul ?_ huj)
      · by_cases hk_ev : Even k
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg hk_bound
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg (hk_bound.imp_right fun ⟨h2, hle⟩ => ⟨h2, by omega⟩)
      · by_cases hk_ev : Even k
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg (hk_bound.imp_right fun ⟨h2, hle⟩ => ⟨h2, by omega⟩)
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg hk_bound

lemma nonneg_neg_of_isRightDescent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (h : cs.IsRightDescent w i) :
    IsNonneg (-cs.geometricRepresentation w (simpleRoot i)) := by
  let w' := w * cs.simple i
  have hlen : cs.length w' + 1 = cs.length w := (CoxeterSystem.isRightDescent_iff cs).mp h
  have hnw' : ¬ cs.IsRightDescent w' i := by
    intro h'
    have h1 := (CoxeterSystem.isRightDescent_iff cs).mp h'
    have hmul : w' * cs.simple i = w := by
      dsimp [w']
      rw [mul_assoc, ← sq, cs.simple_sq i, mul_one]
    rw [hmul] at h1
    omega
  have hnn := nonneg_of_not_isRightDescent cs (cs.length w') w' le_rfl i hnw'
  have heq : cs.geometricRepresentation w' (simpleRoot i) =
      -cs.geometricRepresentation w (simpleRoot i) := by
    dsimp [w']
    rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
      geometricForm_simpleRoot_self]
    have h2 : simpleRoot i - (2 * 1 : ℝ) • simpleRoot i = -simpleRoot i := by module
    rw [h2, map_neg]
  rwa [heq] at hnn

lemma root_dichotomy {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    IsNonneg β ∨ IsNonneg (-β) := by
  rcases hβ with ⟨w, i, rfl⟩
  by_cases h : cs.IsRightDescent w i
  · exact Or.inr (nonneg_neg_of_isRightDescent cs w i h)
  · exact Or.inl (nonneg_of_not_isRightDescent cs (cs.length w) w le_rfl i h)

lemma fins_eq_sum_simpleRoot {B : Type*} [Fintype B] (v : B →₀ ℝ) :
    v = ∑ i : B, v i • simpleRoot i := by
  calc v = v.sum Finsupp.single := (Finsupp.sum_single v).symm
    _ = ∑ i ∈ v.support, Finsupp.single i (v i) := rfl
    _ = ∑ i : B, Finsupp.single i (v i) :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          simp only [Finsupp.mem_support_iff, not_not] at hi
          simp [hi]
    _ = ∑ i : B, v i • simpleRoot i :=
        Finset.sum_congr rfl fun i _ => by simp [simpleRoot, Finsupp.smul_single]

lemma finsupp_finset_sum_apply {α B : Type*} (S : Finset α) (f : α → (B →₀ ℝ)) (k : B) :
    (∑ j ∈ S, f j) k = ∑ j ∈ S, f j k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha]

lemma mem_aPos_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}
    (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i : B, a = -simpleRoot i := by
  classical
  simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists, positiveRoots, roots, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.symm⟩
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.symm⟩

lemma root_ne_zero {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) : b ≠ 0 := by
  intro h0
  rcases hb with ⟨w, i, rfl⟩
  have h1 : M.geometricForm (cs.geometricRepresentation w (simpleRoot i))
      (cs.geometricRepresentation w (simpleRoot i)) = 1 := by
    rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
  rw [h0, map_zero] at h1
  norm_num at h1

private noncomputable def posRoots {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) : Finset (B →₀ ℝ) := by
  classical exact (aPos cs).filter IsNonneg

private lemma mem_posRoots {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} {β : B →₀ ℝ} :
    β ∈ posRoots cs ↔ β ∈ positiveRoots cs := by
  classical
  dsimp [posRoots]
  rw [Finset.mem_filter, mem_aPos_iff]
  constructor
  · rintro ⟨h1 | ⟨i, rfl⟩, hnn⟩
    · exact h1
    · have := hnn i
      simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at this
      linarith
  · intro h
    refine ⟨Or.inl h, h.2⟩

lemma neg_isNonneg_iff_not_isNonneg {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {r : B →₀ ℝ}
    (hr : r ∈ roots cs) : IsNonneg (-r) ↔ ¬ IsNonneg r := by
  constructor
  · intro hneg hpos
    apply root_ne_zero cs hr
    ext i
    have h1 := hpos i
    have h2 := hneg i
    simp only [Finsupp.coe_neg, Pi.neg_apply] at h2
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linarith
  · intro hnot
    exact (root_dichotomy cs hr).resolve_left hnot

lemma repr_mem_roots {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (w : W) {r : B →₀ ℝ}
    (hr : r ∈ roots cs) : cs.geometricRepresentation w r ∈ roots cs := by
  rcases hr with ⟨u, i, hu⟩
  refine ⟨w * u, i, ?_⟩
  rw [map_mul, Module.End.mul_apply, hu]

lemma simple_mul_simple {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    cs.simple i * cs.simple i = 1 := by
  rw [← sq, cs.simple_sq]

lemma simple_inv {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    (cs.simple i)⁻¹ = cs.simple i :=
  inv_eq_iff_mul_eq_one.mpr (simple_mul_simple cs i)

lemma repr_simple_apply {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    cs.geometricRepresentation (cs.simple i) v =
      v - (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
  rw [Glue.geometricRepresentation_simple_apply]

lemma root_form_self_eq_one {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {r : B →₀ ℝ}
    (hr : r ∈ roots cs) : M.geometricForm r r = 1 := by
  rcases hr with ⟨u, i, rfl⟩
  have hid := F59.BaseApi.bh_form_sigma_right cs u (cs.geometricRepresentation u (simpleRoot i)) (simpleRoot i)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hid
  rw [hid]
  exact geometricForm_simpleRoot_self M i

lemma isLeftD_iff_length_add {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (w : W) (i : B) :
    isLeftD cs w i ↔ cs.length (cs.simple i * w) + 1 = cs.length w := by
  dsimp [isLeftD]
  rw [CoxeterSystem.isRightDescent_iff cs]
  have h1 : cs.length (w⁻¹ * cs.simple i) = cs.length (cs.simple i * w) := by
    rw [← cs.length_inv (cs.simple i * w), mul_inv_rev, simple_inv]
  rw [h1, cs.length_inv]

lemma not_isLeftD_iff_length {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (w : W) (i : B) :
    ¬ isLeftD cs w i → cs.length w < cs.length (cs.simple i * w) := by
  intro h
  have h1 := (CoxeterSystem.not_isRightDescent_iff cs).mp h
  have h2 : cs.length (w⁻¹ * cs.simple i) = cs.length (cs.simple i * w) := by
    rw [← cs.length_inv (cs.simple i * w), mul_inv_rev, simple_inv]
  rw [h2, cs.length_inv] at h1
  omega

private lemma exists_leftDescent_of_ne_one {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {w : W} (hw : w ≠ 1) :
    ∃ i : B, isLeftD cs w i := by
  have hinv : w⁻¹ ≠ 1 := fun h => hw (inv_eq_one.mp h)
  exact cs.exists_rightDescent_of_ne_one hinv

lemma mem_Inv {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} {w : W} {β : B →₀ ℝ} :
    β ∈ Inv cs w ↔ β ∈ positiveRoots cs ∧ ¬ IsNonneg (cs.geometricRepresentation w⁻¹ β) := by
  classical
  dsimp [FanSel.Inv]
  change β ∈ (posRoots cs).filter _ ↔ _
  rw [Finset.mem_filter, mem_posRoots]

lemma Inv_one {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) : Inv cs (1 : W) = ∅ := by
  ext β
  simp only [Finset.notMem_empty, iff_false, mem_Inv, inv_one, map_one, Module.End.one_apply]
  intro ⟨hpos, hnot⟩
  exact hnot hpos.2

lemma Inv_simple {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    Inv cs (cs.simple i) = {simpleRoot i} := by
  ext β
  rw [Finset.mem_singleton, mem_Inv, simple_inv]
  constructor
  · rintro ⟨⟨hβr, hβnn⟩, hnot⟩
    have hs_mem : cs.geometricRepresentation (cs.simple i) β ∈ roots cs := repr_mem_roots cs (cs.simple i) hβr
    have hs_neg : IsNonneg (-cs.geometricRepresentation (cs.simple i) β) :=
      (neg_isNonneg_iff_not_isNonneg cs hs_mem).mpr hnot
    have hcoord_zero : ∀ k : B, k ≠ i → β k = 0 := by
      intro k hki
      have h1 := hβnn k
      have h2 := hs_neg k
      rw [Finsupp.coe_neg, Pi.neg_apply, repr_simple_apply, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_eq_of_ne hki,
        mul_zero, sub_zero] at h2
      linarith
    have hβ_smul : β = (β i) • simpleRoot i := by
      conv_lhs => rw [fins_eq_sum_simpleRoot β]
      rw [Finset.sum_eq_single i]
      · intro k _ hki; rw [hcoord_zero k hki, zero_smul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hsq : (β i) * (β i) = 1 := by
      have h1 := root_form_self_eq_one cs hβr
      conv_lhs at h1 => rw [hβ_smul]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self, mul_one] at h1
      exact h1
    have hbi_nn : 0 ≤ β i := hβnn i
    have hbi : β i = 1 := by nlinarith
    rw [hβ_smul, hbi, one_smul]
  · rintro rfl
    refine ⟨⟨Glue.simpleRoot_mem_roots cs i, isNonneg_single i⟩, ?_⟩
    rw [repr_simple_apply, geometricForm_simpleRoot_self]
    intro hnn
    have h0 := hnn i
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      simpleRoot, Finsupp.single_eq_same] at h0
    linarith

lemma simple_apply_posRoot_of_ne {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {i : B} {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    cs.geometricRepresentation (cs.simple i) β ∈ positiveRoots cs ∧
      cs.geometricRepresentation (cs.simple i) β ≠ simpleRoot i := by
  have hs_mem : cs.geometricRepresentation (cs.simple i) β ∈ roots cs := repr_mem_roots cs (cs.simple i) hβ.1
  by_cases hneg : IsNonneg (cs.geometricRepresentation (cs.simple i) β)
  · refine ⟨⟨hs_mem, hneg⟩, ?_⟩
    intro heq
    apply hne
    have := congrArg (cs.geometricRepresentation (cs.simple i)) heq
    rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply] at this
    exfalso
    have h0 := hβ.2 i
    rw [this, repr_simple_apply, geometricForm_simpleRoot_self] at h0
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      simpleRoot, Finsupp.single_eq_same] at h0
    linarith
  · exfalso
    have hβ_inv : β ∈ Inv cs (cs.simple i) := mem_Inv.mpr ⟨hβ, by rw [simple_inv]; exact hneg⟩
    rw [Inv_simple, Finset.mem_singleton] at hβ_inv
    exact hne hβ_inv

lemma Inv_mul_simple_of_not_isRightDescent {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (w : W) (i : B)
    (hnd : ¬ cs.IsRightDescent w i) :
    Inv cs (w * cs.simple i) = insert (cs.geometricRepresentation w (simpleRoot i)) (Inv cs w) ∧
      cs.geometricRepresentation w (simpleRoot i) ∉ Inv cs w := by
  have hu_pos : cs.geometricRepresentation w (simpleRoot i) ∈ positiveRoots cs :=
    ⟨repr_mem_roots cs w (Glue.simpleRoot_mem_roots cs i), nonneg_of_not_isRightDescent cs (cs.length w) w le_rfl i hnd⟩
  have hu_not : cs.geometricRepresentation w (simpleRoot i) ∉ Inv cs w := by
    rw [mem_Inv]
    intro ⟨_, hnot⟩
    apply hnot
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    exact isNonneg_single i
  refine ⟨?_, hu_not⟩
  ext β
  rw [Finset.mem_insert, mem_Inv, mem_Inv]
  by_cases hβu : β = cs.geometricRepresentation w (simpleRoot i)
  · subst hβu
    simp only [true_or, iff_true]
    refine ⟨hu_pos, ?_⟩
    rw [mul_inv_rev, simple_inv, map_mul, Module.End.mul_apply]
    have hcomp : cs.geometricRepresentation w⁻¹ (cs.geometricRepresentation w (simpleRoot i)) = simpleRoot i := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hcomp, repr_simple_apply, geometricForm_simpleRoot_self]
    intro hnn
    have h0 := hnn i
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      simpleRoot, Finsupp.single_eq_same] at h0
    linarith
  · simp only [hβu, false_or]
    rw [mul_inv_rev, simple_inv, map_mul, Module.End.mul_apply]
    have hr_ne : cs.geometricRepresentation w⁻¹ β ≠ simpleRoot i := by
      intro h
      apply hβu
      have := congrArg (cs.geometricRepresentation w) h
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
      exact this
    constructor
    · rintro ⟨hβp, hnot⟩
      refine ⟨hβp, ?_⟩
      intro hnn
      have hs := (simple_apply_posRoot_of_ne cs ⟨repr_mem_roots cs w⁻¹ hβp.1, hnn⟩ hr_ne).1.2
      exact hnot hs
    · rintro ⟨hβp, hnot⟩
      refine ⟨hβp, ?_⟩
      intro hnn
      apply hnot
      have hs_mem : cs.geometricRepresentation (cs.simple i) (cs.geometricRepresentation w⁻¹ β) ∈ roots cs :=
        repr_mem_roots cs (cs.simple i) (repr_mem_roots cs w⁻¹ hβp.1)
      have hs_ne : cs.geometricRepresentation (cs.simple i) (cs.geometricRepresentation w⁻¹ β) ≠ simpleRoot i := by
        intro heq
        have h1 := congrArg (cs.geometricRepresentation (cs.simple i)) heq
        rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply] at h1
        rw [repr_simple_apply, geometricForm_simpleRoot_self] at h1
        have hs2 : cs.geometricRepresentation w⁻¹ β = -simpleRoot i := by
          rw [h1]; ext k; simp [simpleRoot, Finsupp.single_apply]; split_ifs <;> ring
        have h2 := congrArg (cs.geometricRepresentation w) hs2
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, map_neg] at h2
        have hp := hβp.2
        rw [h2] at hp
        have heq0 : cs.geometricRepresentation w (simpleRoot i) = 0 := by
          ext k
          have hk1 := hu_pos.2 k
          have hk2 := hp k
          simp only [Finsupp.coe_neg, Pi.neg_apply] at hk2
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          linarith
        exact root_ne_zero cs hu_pos.1 heq0
      have := (simple_apply_posRoot_of_ne cs ⟨hs_mem, hnn⟩ hs_ne).1.2
      rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply] at this
      exact this

lemma Inv_card_eq_length {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ w : W, (Inv cs w).card = cs.length w := by
  intro w
  induction hlen : cs.length w using Nat.strong_induction_on generalizing w with
  | h k ih =>
    by_cases hw : w = 1
    · subst hw; rw [Inv_one, Finset.card_empty, ← hlen, cs.length_one]
    · rcases cs.exists_rightDescent_of_ne_one hw with ⟨i, hi⟩
      have hlen_hi : cs.length (w * cs.simple i) + 1 = cs.length w :=
        (CoxeterSystem.isRightDescent_iff cs).mp hi
      have hlt : cs.length (w * cs.simple i) < k := by rw [← hlen]; omega
      have hnd : ¬ cs.IsRightDescent (w * cs.simple i) i := by
        rw [CoxeterSystem.isRightDescent_iff cs, mul_assoc, simple_mul_simple, mul_one]
        omega
      have hinv := Inv_mul_simple_of_not_isRightDescent cs (w * cs.simple i) i hnd
      rw [mul_assoc, simple_mul_simple, mul_one] at hinv
      rw [hinv.1, Finset.card_insert_of_notMem hinv.2, ih _ hlt _ rfl]
      omega

private lemma symmDiff_card_simple_mul {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) (u w : W) :
    ((Inv cs (cs.simple i * u) \ Inv cs (cs.simple i * w)).card +
     (Inv cs (cs.simple i * w) \ Inv cs (cs.simple i * u)).card) =
      ((Inv cs u \ Inv cs w).card + (Inv cs w \ Inv cs u).card) := by
  classical
  let sd := fun x y : W => (Inv cs x \ Inv cs y) ∪ (Inv cs y \ Inv cs x)
  have hdisj : ∀ x y : W, Disjoint (Inv cs x \ Inv cs y) (Inv cs y \ Inv cs x) := by
    intro x y
    rw [Finset.disjoint_left]
    intro β h1 h2
    simp only [Finset.mem_sdiff] at h1 h2
    exact h2.2 h1.1
  let φ : (B →₀ ℝ) → (B →₀ ℝ) := fun β =>
    if β = simpleRoot i then simpleRoot i else cs.geometricRepresentation (cs.simple i) β
  have hmem_pos : ∀ x β, β ∈ Inv cs x → β ∈ positiveRoots cs := fun x β h => (mem_Inv.mp h).1
  have h_mem_left : ∀ x : W, simpleRoot i ∈ Inv cs x ↔ isLeftD cs x i := by
    intro x
    rw [mem_Inv]
    dsimp [isLeftD]
    constructor
    · intro ⟨_, hnot⟩
      by_contra hnd
      exact hnot (nonneg_of_not_isRightDescent cs (cs.length x⁻¹) x⁻¹ le_rfl i hnd)
    · intro hd
      refine ⟨⟨Glue.simpleRoot_mem_roots cs i, isNonneg_single i⟩, ?_⟩
      exact (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs x⁻¹ (Glue.simpleRoot_mem_roots cs i))).mp
        (nonneg_neg_of_isRightDescent cs x⁻¹ i hd)
  have hflip : ∀ x : W, simpleRoot i ∈ Inv cs (cs.simple i * x) ↔ simpleRoot i ∉ Inv cs x := by
    intro x
    rw [h_mem_left, h_mem_left]
    by_cases hd : isLeftD cs x i
    · have hnd : ¬ isLeftD cs (cs.simple i * x) i := by
        rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
        have := (isLeftD_iff_length_add cs x i).mp hd
        omega
      simp [hd, hnd]
    · have hd' : isLeftD cs (cs.simple i * x) i := by
        rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
        have := not_isLeftD_iff_length cs x i hd
        have hle := cs.length_mul_le (cs.simple i) x
        rw [cs.length_simple] at hle
        omega
      simp [hd, hd']
  have hother : ∀ x : W, ∀ β ∈ positiveRoots cs, β ≠ simpleRoot i →
      (cs.geometricRepresentation (cs.simple i) β ∈ Inv cs (cs.simple i * x) ↔ β ∈ Inv cs x) := by
    intro x β hβp hne
    rw [mem_Inv, mem_Inv]
    have hid : cs.geometricRepresentation (cs.simple i * x)⁻¹ (cs.geometricRepresentation (cs.simple i) β) =
        cs.geometricRepresentation x⁻¹ β := by
      rw [mul_inv_rev, simple_inv, ← Module.End.mul_apply, ← map_mul, mul_assoc, simple_mul_simple, mul_one]
    rw [hid]
    simp only [(simple_apply_posRoot_of_ne cs hβp hne).1, hβp, true_and]
  have hbi : Finset.card (sd (cs.simple i * u) (cs.simple i * w)) = Finset.card (sd u w) := by
    refine Finset.card_bij (fun β _ => φ β) ?_ ?_ ?_
    · intro β hβ
      simp only [sd, Finset.mem_union, Finset.mem_sdiff] at hβ ⊢
      by_cases hbi : β = simpleRoot i
      · subst hbi
        simp only [φ, ↓reduceIte]
        rcases hβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨by_contra fun hc => h2 ((hflip w).mpr hc), (hflip u).mp h1⟩
        · left; exact ⟨by_contra fun hc => h2 ((hflip u).mpr hc), (hflip w).mp h1⟩
      · simp only [φ, hbi, ↓reduceIte]
        have hβp : β ∈ positiveRoots cs := by
          rcases hβ with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hmem_pos _ _ h1
          · exact hmem_pos _ _ h1
        have hback := fun x => hother x (cs.geometricRepresentation (cs.simple i) β)
          (simple_apply_posRoot_of_ne cs hβp hbi).1 (simple_apply_posRoot_of_ne cs hβp hbi).2
        simp only [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply] at hback
        rcases hβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨(hback u).mp h1, fun hc => h2 ((hback w).mpr hc)⟩
        · right; exact ⟨(hback w).mp h1, fun hc => h2 ((hback u).mpr hc)⟩
    · intro β₁ hβ₁ β₂ hβ₂ heq
      have h1p : β₁ ∈ positiveRoots cs := by
        simp only [sd, Finset.mem_union, Finset.mem_sdiff] at hβ₁
        rcases hβ₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hmem_pos _ _ h
      have h2p : β₂ ∈ positiveRoots cs := by
        simp only [sd, Finset.mem_union, Finset.mem_sdiff] at hβ₂
        rcases hβ₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hmem_pos _ _ h
      by_cases h1 : β₁ = simpleRoot i <;> by_cases h2 : β₂ = simpleRoot i
      · rw [h1, h2]
      · simp only [φ, h1, h2, ↓reduceIte] at heq
        exfalso; exact (simple_apply_posRoot_of_ne cs h2p h2).2 heq.symm
      · simp only [φ, h1, h2, ↓reduceIte] at heq
        exfalso; exact (simple_apply_posRoot_of_ne cs h1p h1).2 heq
      · simp only [φ, h1, h2, ↓reduceIte] at heq
        have := congrArg (cs.geometricRepresentation (cs.simple i)) heq
        rwa [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply,
          ← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply] at this
    · intro γ hγ
      refine ⟨φ γ, ?_, ?_⟩
      · simp only [sd, Finset.mem_union, Finset.mem_sdiff] at hγ ⊢
        by_cases hgi : γ = simpleRoot i
        · subst hgi
          simp only [φ, ↓reduceIte]
          rcases hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨(hflip w).mpr h2, fun hc => (hflip u).mp hc h1⟩
          · left; exact ⟨(hflip u).mpr h2, fun hc => (hflip w).mp hc h1⟩
        · simp only [φ, hgi, ↓reduceIte]
          have hγp : γ ∈ positiveRoots cs := by
            rcases hγ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hmem_pos _ _ h1
          rcases hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨(hother u γ hγp hgi).mpr h1, fun hc => h2 ((hother w γ hγp hgi).mp hc)⟩
          · right; exact ⟨(hother w γ hγp hgi).mpr h1, fun hc => h2 ((hother u γ hγp hgi).mp hc)⟩
      · have hγp : γ ∈ positiveRoots cs := by
          simp only [sd, Finset.mem_union, Finset.mem_sdiff] at hγ
          rcases hγ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hmem_pos _ _ h
        by_cases h1 : γ = simpleRoot i
        · simp [φ, h1]
        · have h2 := (simple_apply_posRoot_of_ne cs hγp h1).2
          simp only [φ, h1, h2, ↓reduceIte, ← Module.End.mul_apply, ← map_mul, simple_mul_simple,
            map_one, Module.End.one_apply]
  have hc1 := Finset.card_union_of_disjoint (hdisj (cs.simple i * u) (cs.simple i * w))
  have hc2 := Finset.card_union_of_disjoint (hdisj u w)
  dsimp [sd] at hc1 hc2 hbi
  rw [hc1, hc2] at hbi
  exact hbi

private lemma length_inv_mul_eq_symmDiff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u w : W) :
    cs.length (u⁻¹ * w) = (Inv cs w \ Inv cs u).card + (Inv cs u \ Inv cs w).card := by
  induction hlen : cs.length u using Nat.strong_induction_on generalizing u w with
  | h k ih =>
    by_cases hu : u = 1
    · subst hu
      rw [inv_one, one_mul, Inv_one, Finset.sdiff_empty, Finset.empty_sdiff, Finset.card_empty, add_zero,
        Inv_card_eq_length]
    · rcases exists_leftDescent_of_ne_one cs hu with ⟨i, hi⟩
      have hlen_hi := (isLeftD_iff_length_add cs u i).mp hi
      have hlt : cs.length (cs.simple i * u) < k := by rw [← hlen]; omega
      have heq_mul : (cs.simple i * u)⁻¹ * (cs.simple i * w) = u⁻¹ * w := by
        rw [mul_inv_rev, simple_inv, mul_assoc, ← mul_assoc (cs.simple i), simple_mul_simple, one_mul]
      have hih := ih _ hlt (cs.simple i * u) (cs.simple i * w) rfl
      rw [heq_mul, symmDiff_card_simple_mul] at hih
      omega

lemma leR_iff_Inv_subset {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u w : W) :
    leR cs u w ↔ Inv cs u ⊆ Inv cs w := by
  classical
  dsimp [leR]
  rw [← Inv_card_eq_length cs u, ← Inv_card_eq_length cs w, length_inv_mul_eq_symmDiff]
  have hu : (Inv cs u).card = (Inv cs u ∩ Inv cs w).card + (Inv cs u \ Inv cs w).card := by
    rw [add_comm]; exact (Finset.card_sdiff_add_card_inter (Inv cs u) (Inv cs w)).symm
  have hw : (Inv cs w).card = (Inv cs u ∩ Inv cs w).card + (Inv cs w \ Inv cs u).card := by
    rw [Finset.inter_comm, add_comm]; exact (Finset.card_sdiff_add_card_inter (Inv cs w) (Inv cs u)).symm
  rw [hu, hw]
  constructor
  · intro heq
    have h0 : (Inv cs u \ Inv cs w).card = 0 := by omega
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
  · intro hsub
    have h0 : (Inv cs u \ Inv cs w).card = 0 := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hsub)
    omega

lemma leR_trans {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {u v w : W}
    (h1 : leR cs u v) (h2 : leR cs v w) : leR cs u w :=
  (leR_iff_Inv_subset cs u w).mpr (Finset.Subset.trans ((leR_iff_Inv_subset cs u v).mp h1)
    ((leR_iff_Inv_subset cs v w).mp h2))

lemma simple_leR_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) (w : W) :
    leR cs (cs.simple i) w ↔ isLeftD cs w i := by
  rw [leR_iff_Inv_subset, Inv_simple, Finset.singleton_subset_iff, mem_Inv]
  dsimp [isLeftD]
  constructor
  · intro ⟨_, hnot⟩
    by_contra hnd
    exact hnot (nonneg_of_not_isRightDescent cs (cs.length w⁻¹) w⁻¹ le_rfl i hnd)
  · intro hd
    refine ⟨⟨Glue.simpleRoot_mem_roots cs i, isNonneg_single i⟩, ?_⟩
    have hr := repr_mem_roots cs w⁻¹ (Glue.simpleRoot_mem_roots cs i)
    exact (neg_isNonneg_iff_not_isNonneg cs hr).mp (nonneg_neg_of_isRightDescent cs w⁻¹ i hd)

lemma leR_simple_mul_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) {u w : W}
    (hu : isLeftD cs u i) (hw : isLeftD cs w i) :
    leR cs (cs.simple i * u) (cs.simple i * w) ↔ leR cs u w := by
  dsimp [leR]
  have heq : (cs.simple i * u)⁻¹ * (cs.simple i * w) = u⁻¹ * w := by
    rw [mul_inv_rev, simple_inv, mul_assoc, ← mul_assoc (cs.simple i), simple_mul_simple, one_mul]
  have hlu := (isLeftD_iff_length_add cs u i).mp hu
  have hlw := (isLeftD_iff_length_add cs w i).mp hw
  rw [heq]
  omega

lemma inParabolic_one {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) :
    inParabolic cs K 1 :=
  ⟨[], fun _ h => (List.not_mem_nil h).elim, cs.wordProd_nil.symm⟩

lemma inParabolic_mul {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {u v : W}
    (hu : inParabolic cs K u) (hv : inParabolic cs K v) : inParabolic cs K (u * v) := by
  rcases hu with ⟨L1, hL1, rfl⟩
  rcases hv with ⟨L2, hL2, rfl⟩
  refine ⟨L1 ++ L2, fun i hi => ?_, (cs.wordProd_append L1 L2).symm⟩
  rcases List.mem_append.mp hi with h | h
  · exact hL1 i h
  · exact hL2 i h

lemma inParabolic_simple {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {K : Finset B} {k : B}
    (hk : k ∈ K) : inParabolic cs K (cs.simple k) :=
  ⟨[k], fun i hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hk, (cs.wordProd_singleton k).symm⟩

lemma inParabolic_inv {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {y : W}
    (hy : inParabolic cs K y) : inParabolic cs K y⁻¹ := by
  rcases hy with ⟨L, hL, rfl⟩
  induction L with
  | nil => simp [inParabolic_one]
  | cons k L ih =>
    rw [cs.wordProd_cons, mul_inv_rev, simple_inv]
    exact inParabolic_mul cs K (ih fun i hi => hL i (List.mem_cons_of_mem k hi))
      (inParabolic_simple cs (hL k List.mem_cons_self))

lemma inParabolic_repr_outside {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {y : W}
    (hy : inParabolic cs K y) (v : B →₀ ℝ) {j : B} (hj : j ∉ K) :
    (cs.geometricRepresentation y v) j = v j := by
  rcases hy with ⟨L, hL, rfl⟩
  induction L generalizing v with
  | nil => simp
  | cons k L ih =>
    rw [cs.wordProd_cons, map_mul, Module.End.mul_apply]
    have hk : k ∈ K := hL k List.mem_cons_self
    have hstep := ih v (fun i hi => hL i (List.mem_cons_of_mem k hi))
    rw [repr_simple_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      simpleRoot, Finsupp.single_eq_of_ne (fun h => by subst h; exact hj hk), mul_zero, sub_zero]
    exact hstep

private lemma span_simple_inv_of_inParabolic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {y : W}
    (hy : inParabolic cs K y) (v : B →₀ ℝ) (hv : ∀ j, j ∉ K → v j = 0) :
    ∀ j, j ∉ K → (cs.geometricRepresentation y⁻¹ v) j = 0 := by
  intro j hj
  rw [inParabolic_repr_outside cs K (inParabolic_inv cs K hy) v hj, hv j hj]

lemma Inv_subset_of_inParabolic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {y : W}
    (hy : inParabolic cs K y) {β : B →₀ ℝ} (hβ : β ∈ Inv cs y) :
    ∀ j, j ∉ K → β j = 0 := by
  have hβm := mem_Inv.mp hβ
  have hneg : IsNonneg (-cs.geometricRepresentation y⁻¹ β) :=
    (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs y⁻¹ hβm.1.1)).mpr hβm.2
  intro j hj
  have h1 := hβm.1.2 j
  have h2 := hneg j
  rw [Finsupp.coe_neg, Pi.neg_apply, inParabolic_repr_outside cs K (inParabolic_inv cs K hy) β hj] at h2
  linarith

lemma isNonneg_finset_sum {B : Type} {α : Type*} (s : Finset α) (f : α → (B →₀ ℝ))
    (hf : ∀ a ∈ s, IsNonneg (f a)) : IsNonneg (∑ a ∈ s, f a) := by
  intro j
  rw [finsupp_finset_sum_apply]
  exact Finset.sum_nonneg fun a ha => hf a ha j

lemma proj_exists {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    ∃ y : W, leR cs y w ∧ inParabolic cs K y ∧
      ∀ β : B →₀ ℝ, β ∈ Inv cs y ↔ β ∈ Inv cs w ∧ ∀ j, j ∉ K → β j = 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let A : Finset W := Finset.univ.filter (fun y => leR cs y w ∧ inParabolic cs K y)
  have h1 : (1 : W) ∈ A := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (leR_iff_Inv_subset cs 1 w).mpr (by rw [Inv_one]; exact Finset.empty_subset _),
      inParabolic_one cs K⟩
  rcases A.exists_max_image cs.length ⟨1, h1⟩ with ⟨y, hyA, hmax⟩
  rw [Finset.mem_filter] at hyA
  rcases hyA.2 with ⟨hy_le, hy_para⟩
  refine ⟨y, hy_le, hy_para, fun β => ?_⟩
  constructor
  · intro hβ
    exact ⟨(leR_iff_Inv_subset cs y w).mp hy_le hβ, Inv_subset_of_inParabolic cs K hy_para hβ⟩
  · rintro ⟨hβw, hβ_supp⟩
    have hno_des : ∀ k ∈ K, ¬ isLeftD cs (y⁻¹ * w) k := by
      intro k hk hd
      have h1 : (y * cs.simple k)⁻¹ * w = cs.simple k * (y⁻¹ * w) := by
        rw [mul_inv_rev, simple_inv, mul_assoc]
      have h2 := (isLeftD_iff_length_add cs (y⁻¹ * w) k).mp hd
      have h3 : cs.length (y * cs.simple k) ≤ cs.length y + 1 := by
        simpa [cs.length_simple] using cs.length_mul_le y (cs.simple k)
      have h4 : cs.length w ≤ cs.length (y * cs.simple k) + cs.length ((y * cs.simple k)⁻¹ * w) := by
        have := cs.length_mul_le (y * cs.simple k) ((y * cs.simple k)⁻¹ * w)
        simpa [mul_assoc] using this
      rw [h1] at h4
      have h5 : cs.length y + cs.length (y⁻¹ * w) = cs.length w := hy_le
      have hylen : cs.length (y * cs.simple k) + cs.length ((y * cs.simple k)⁻¹ * w) = cs.length w := by
        rw [h1]; omega
      have hy'_len : cs.length (y * cs.simple k) = cs.length y + 1 := by omega
      have hy'_mem : y * cs.simple k ∈ A := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hylen, inParabolic_mul cs K hy_para (inParabolic_simple cs hk)⟩
      have := hmax _ hy'_mem
      omega
    by_contra hβ_not
    have hβm := mem_Inv.mp hβw
    have hγ_nn : IsNonneg (cs.geometricRepresentation y⁻¹ β) := by
      by_contra hnot
      exact hβ_not (mem_Inv.mpr ⟨hβm.1, hnot⟩)
    let γ := cs.geometricRepresentation y⁻¹ β
    have hγ_eq : γ = ∑ k ∈ K, (γ k) • simpleRoot k := by
      conv_lhs => rw [fins_eq_sum_simpleRoot γ]
      symm
      exact Finset.sum_subset (Finset.subset_univ K) fun j _ hjK => by
        rw [span_simple_inv_of_inParabolic cs K hy_para β hβ_supp j hjK, zero_smul]
    have hwinv : cs.geometricRepresentation w⁻¹ β =
        ∑ k ∈ K, (γ k) • cs.geometricRepresentation (y⁻¹ * w)⁻¹ (simpleRoot k) := by
      calc cs.geometricRepresentation w⁻¹ β
          = cs.geometricRepresentation ((y⁻¹ * w)⁻¹ * y⁻¹) β := by
              rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
        _ = cs.geometricRepresentation (y⁻¹ * w)⁻¹ γ := by
              rw [map_mul, Module.End.mul_apply]
        _ = cs.geometricRepresentation (y⁻¹ * w)⁻¹ (∑ k ∈ K, (γ k) • simpleRoot k) := by
              conv_lhs => rw [hγ_eq]
        _ = ∑ k ∈ K, (γ k) • cs.geometricRepresentation (y⁻¹ * w)⁻¹ (simpleRoot k) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
    have hwinv_nn : IsNonneg (cs.geometricRepresentation w⁻¹ β) := by
      rw [hwinv]
      refine isNonneg_finset_sum K _ fun k hk => ?_
      refine isNonneg_smul (hγ_nn k) ?_
      have hnd' : ¬ cs.IsRightDescent (y⁻¹ * w)⁻¹ k := hno_des k hk
      exact nonneg_of_not_isRightDescent cs (cs.length (y⁻¹ * w)⁻¹) (y⁻¹ * w)⁻¹ le_rfl k hnd'
    exact hβm.2 hwinv_nn

private noncomputable def proj_local {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W) : W :=
  Classical.choose (proj_exists cs K w)

private lemma proj_leR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    leR cs (proj_local cs K w) w :=
  (Classical.choose_spec (proj_exists cs K w)).1

private lemma mem_Inv_proj {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W)
    (β : B →₀ ℝ) :
    β ∈ Inv cs (proj_local cs K w) ↔ β ∈ Inv cs w ∧ ∀ j, j ∉ K → β j = 0 :=
  (Classical.choose_spec (proj_exists cs K w)).2.2 β

private lemma Inv_le_of_leftDescents {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {u : W}
    (hu : ∀ k ∈ K, isLeftD cs u k) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs)
    (hβ_supp : ∀ j, j ∉ K → β j = 0) : β ∈ Inv cs u := by
  rw [mem_Inv]
  refine ⟨hβ, ?_⟩
  have hneg_k : ∀ k ∈ K, IsNonneg (-cs.geometricRepresentation u⁻¹ (simpleRoot k)) := fun k hk =>
    nonneg_neg_of_isRightDescent cs u⁻¹ k (hu k hk)
  have hβ_eq : β = ∑ k ∈ K, (β k) • simpleRoot k := by
    conv_lhs => rw [fins_eq_sum_simpleRoot β]
    symm
    exact Finset.sum_subset (Finset.subset_univ K) fun j _ hjK => by
      rw [hβ_supp j hjK, zero_smul]
  have hneg_uinv : IsNonneg (-cs.geometricRepresentation u⁻¹ β) := by
    have hsum : IsNonneg (-cs.geometricRepresentation u⁻¹ (∑ k ∈ K, (β k) • simpleRoot k)) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine isNonneg_finset_sum K _ fun k hk => ?_
      rw [map_smul, ← smul_neg]
      exact isNonneg_smul (hβ.2 k) (hneg_k k hk)
    rwa [← hβ_eq] at hsum
  exact (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs u⁻¹ hβ.1)).mp hneg_uinv

private lemma longest_exists {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∃ w₀ : W, ∀ w : W, leR cs w w₀ := by
  let : Fintype W := Fintype.ofFinite W
  rcases Finset.univ.exists_max_image cs.length Finset.univ_nonempty with ⟨w₀, _, hmax⟩
  refine ⟨w₀, fun w => ?_⟩
  rw [leR_iff_Inv_subset]
  intro β hβ
  have hβp := (mem_Inv.mp hβ).1
  have hdes : ∀ i ∈ (Finset.univ : Finset B), isLeftD cs w₀ i := by
    intro i _
    by_contra hnd
    have hlt := not_isLeftD_iff_length cs w₀ i hnd
    have hle := hmax (cs.simple i * w₀) (Finset.mem_univ _)
    omega
  exact Inv_le_of_leftDescents cs Finset.univ hdes hβp (fun j hj => (hj (Finset.mem_univ j)).elim)

private lemma meetR_exists {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ u v : W, ∃ m : W, leR cs m u ∧ leR cs m v ∧ ∀ x : W, leR cs x u → leR cs x v → leR cs x m := by
  intro u
  induction hlen : cs.length u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    intro v
    classical
    let : Fintype W := Fintype.ofFinite W
    let S : Finset W := Finset.univ.filter (fun x => leR cs x u ∧ leR cs x v)
    have h1S : (1 : W) ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (leR_iff_Inv_subset cs 1 u).mpr (by rw [Inv_one]; exact Finset.empty_subset _),
        (leR_iff_Inv_subset cs 1 v).mpr (by rw [Inv_one]; exact Finset.empty_subset _)⟩
    rcases S.exists_max_image cs.length ⟨1, h1S⟩ with ⟨m, hmS, hm_max⟩
    have hm_le := (Finset.mem_filter.mp hmS).2
    refine ⟨m, hm_le.1, hm_le.2, fun x hxu hxv => ?_⟩
    by_cases hx : x = 1
    · subst hx; rw [leR_iff_Inv_subset, Inv_one]; exact Finset.empty_subset _
    · rcases exists_leftDescent_of_ne_one cs hx with ⟨i, hxi⟩
      have hsi_x : leR cs (cs.simple i) x := (simple_leR_iff cs i x).mpr hxi
      have hui : isLeftD cs u i := (simple_leR_iff cs i u).mp (leR_trans cs hsi_x hxu)
      have hvi : isLeftD cs v i := (simple_leR_iff cs i v).mp (leR_trans cs hsi_x hxv)
      have hlt : cs.length (cs.simple i * u) < k := by
        have := (isLeftD_iff_length_add cs u i).mp hui; rw [← hlen]; omega
      have hmi : isLeftD cs m i := by
        by_contra hnot
        have hm1 : m ≠ 1 := by
          intro h1; subst h1
          have hsi_S : cs.simple i ∈ S := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (simple_leR_iff cs i u).mpr hui, (simple_leR_iff cs i v).mpr hvi⟩
          have hle := hm_max _ hsi_S
          rw [cs.length_one, cs.length_simple] at hle
          omega
        rcases exists_leftDescent_of_ne_one cs hm1 with ⟨j, hmj⟩
        have hsj_m : leR cs (cs.simple j) m := (simple_leR_iff cs j m).mpr hmj
        have huj : isLeftD cs u j := (simple_leR_iff cs j u).mp (leR_trans cs hsj_m hm_le.1)
        have hvj : isLeftD cs v j := (simple_leR_iff cs j v).mp (leR_trans cs hsj_m hm_le.2)
        let K : Finset B := {i, j}
        let w_ij := proj_local cs K u
        have hwij_le_u : leR cs w_ij u := proj_leR cs K u
        have hwij_le_v : leR cs w_ij v := by
          rw [leR_iff_Inv_subset]
          intro β hβ
          have hβm := (mem_Inv_proj cs K u β).mp hβ
          have hβp := (mem_Inv.mp hβm.1).1
          refine Inv_le_of_leftDescents cs K (fun r hr => ?_) hβp hβm.2
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact hvi
          · exact hvj
        have hwij_j : isLeftD cs w_ij j := by
          rw [← simple_leR_iff, leR_iff_Inv_subset, Inv_simple, Finset.singleton_subset_iff]
          refine (mem_Inv_proj cs K u (simpleRoot j)).mpr ⟨?_, ?_⟩
          · exact (leR_iff_Inv_subset cs (cs.simple j) u).mp ((simple_leR_iff cs j u).mpr huj)
              (by rw [Inv_simple, Finset.mem_singleton])
          · intro r hr
            simp only [simpleRoot]
            rw [Finsupp.single_eq_of_ne (fun h => hr (by
              simp only [K, Finset.mem_insert, Finset.mem_singleton]; right; exact h))]
        have hwij_i : isLeftD cs w_ij i := by
          rw [← simple_leR_iff, leR_iff_Inv_subset, Inv_simple, Finset.singleton_subset_iff]
          refine (mem_Inv_proj cs K u (simpleRoot i)).mpr ⟨?_, ?_⟩
          · exact (leR_iff_Inv_subset cs (cs.simple i) u).mp ((simple_leR_iff cs i u).mpr hui)
              (by rw [Inv_simple, Finset.mem_singleton])
          · intro r hr
            simp only [simpleRoot]
            rw [Finsupp.single_eq_of_ne (fun h => hr (by
              simp only [K, Finset.mem_insert, Finset.mem_singleton]; left; exact h))]
        have hlt_j : cs.length (cs.simple j * u) < k := by
          have := (isLeftD_iff_length_add cs u j).mp huj; rw [← hlen]; omega
        rcases ih _ hlt_j (cs.simple j * u) rfl (cs.simple j * v) with ⟨m', hm'_u, hm'_v, hm'_max⟩
        have hnd_su : ¬ isLeftD cs (cs.simple j * u) j := by
          rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
          have := (isLeftD_iff_length_add cs u j).mp huj; omega
        have hnd_m' : ¬ isLeftD cs m' j := fun hdm' =>
          hnd_su ((simple_leR_iff cs j (cs.simple j * u)).mp
            (leR_trans cs ((simple_leR_iff cs j m').mpr hdm') hm'_u))
        have hdj_m' : isLeftD cs (cs.simple j * m') j := by
          rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
          have := not_isLeftD_iff_length cs m' j hnd_m'
          have hle := cs.length_mul_le (cs.simple j) m'
          rw [cs.length_simple] at hle
          omega
        have hjm'_u : leR cs (cs.simple j * m') u := by
          refine (leR_simple_mul_iff cs j hdj_m' huj).mp ?_
          rwa [← mul_assoc, simple_mul_simple, one_mul]
        have hjm'_v : leR cs (cs.simple j * m') v := by
          refine (leR_simple_mul_iff cs j hdj_m' hvj).mp ?_
          rwa [← mul_assoc, simple_mul_simple, one_mul]
        have hjm'_S : cs.simple j * m' ∈ S := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hjm'_u, hjm'_v⟩
        have hm_m' : leR cs (cs.simple j * m) m' :=
          hm'_max (cs.simple j * m) ((leR_simple_mul_iff cs j hmj huj).mpr hm_le.1)
            ((leR_simple_mul_iff cs j hmj hvj).mpr hm_le.2)
        have hm_eq_jm' : m = cs.simple j * m' := by
          have h1 : leR cs m (cs.simple j * m') := by
            refine (leR_simple_mul_iff cs j hmj hdj_m').mp ?_
            rwa [← mul_assoc, simple_mul_simple, one_mul]
          have hlen1 := hm_max _ hjm'_S
          dsimp [leR] at h1
          have h0 : cs.length (m⁻¹ * (cs.simple j * m')) = 0 := by omega
          exact inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h0)
        have hwij_m' : leR cs (cs.simple j * w_ij) m' :=
          hm'_max (cs.simple j * w_ij) ((leR_simple_mul_iff cs j hwij_j huj).mpr hwij_le_u)
            ((leR_simple_mul_iff cs j hwij_j hvj).mpr hwij_le_v)
        have hwij_m : leR cs w_ij m := by
          rw [hm_eq_jm']
          refine (leR_simple_mul_iff cs j hwij_j hdj_m').mp ?_
          rwa [← mul_assoc, simple_mul_simple, one_mul]
        exact hnot ((simple_leR_iff cs i m).mp (leR_trans cs ((simple_leR_iff cs i w_ij).mpr hwij_i) hwij_m))
      rcases ih _ hlt (cs.simple i * u) rfl (cs.simple i * v) with ⟨m₁, hm1_u, hm1_v, hm1_max⟩
      have hnd_su : ¬ isLeftD cs (cs.simple i * u) i := by
        rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
        have := (isLeftD_iff_length_add cs u i).mp hui; omega
      have hnd_m1 : ¬ isLeftD cs m₁ i := fun hd =>
        hnd_su ((simple_leR_iff cs i (cs.simple i * u)).mp
          (leR_trans cs ((simple_leR_iff cs i m₁).mpr hd) hm1_u))
      have hdi_m1 : isLeftD cs (cs.simple i * m₁) i := by
        rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
        have := not_isLeftD_iff_length cs m₁ i hnd_m1
        have hle := cs.length_mul_le (cs.simple i) m₁
        rw [cs.length_simple] at hle
        omega
      have him1_u : leR cs (cs.simple i * m₁) u := by
        refine (leR_simple_mul_iff cs i hdi_m1 hui).mp ?_
        rwa [← mul_assoc, simple_mul_simple, one_mul]
      have him1_v : leR cs (cs.simple i * m₁) v := by
        refine (leR_simple_mul_iff cs i hdi_m1 hvi).mp ?_
        rwa [← mul_assoc, simple_mul_simple, one_mul]
      have hm_m1 : leR cs (cs.simple i * m) m₁ :=
        hm1_max (cs.simple i * m) ((leR_simple_mul_iff cs i hmi hui).mpr hm_le.1)
          ((leR_simple_mul_iff cs i hmi hvi).mpr hm_le.2)
      have hm_le_him1 : leR cs m (cs.simple i * m₁) := by
        refine (leR_simple_mul_iff cs i hmi hdi_m1).mp ?_
        rwa [← mul_assoc, simple_mul_simple, one_mul]
      have hm_eq_him1 : m = cs.simple i * m₁ := by
        have him1_S : cs.simple i * m₁ ∈ S := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, him1_u, him1_v⟩
        have hlen1 := hm_max _ him1_S
        dsimp [leR] at hm_le_him1
        have h0 : cs.length (m⁻¹ * (cs.simple i * m₁)) = 0 := by omega
        exact inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h0)
      have hx_m1 : leR cs (cs.simple i * x) m₁ :=
        hm1_max (cs.simple i * x) ((leR_simple_mul_iff cs i hxi hui).mpr hxu)
          ((leR_simple_mul_iff cs i hxi hvi).mpr hxv)
      rw [hm_eq_him1]
      refine (leR_simple_mul_iff cs i hxi hdi_m1).mp ?_
      rwa [← mul_assoc, simple_mul_simple, one_mul]

lemma joinR_exists {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u v : W) :
    ∃ j : W, leR cs u j ∧ leR cs v j ∧ ∀ z : W, leR cs u z → leR cs v z → leR cs j z := by
  classical
  let : Fintype W := Fintype.ofFinite W
  rcases longest_exists cs with ⟨w₀, hw₀⟩
  let U : Finset W := Finset.univ.filter (fun z => leR cs u z ∧ leR cs v z)
  have hw₀_U : w₀ ∈ U := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hw₀ u, hw₀ v⟩
  rcases U.exists_min_image cs.length ⟨w₀, hw₀_U⟩ with ⟨j, hjU, hj_min⟩
  have hj_le := (Finset.mem_filter.mp hjU).2
  refine ⟨j, hj_le.1, hj_le.2, fun z huz hvz => ?_⟩
  rcases meetR_exists cs j z with ⟨g, hgj, hgz, hgmax⟩
  have hug : leR cs u g := hgmax u hj_le.1 huz
  have hvg : leR cs v g := hgmax v hj_le.2 hvz
  have hgU : g ∈ U := by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hug, hvg⟩
  have hlen1 := hj_min _ hgU
  dsimp [leR] at hgj
  have h0 : cs.length (g⁻¹ * j) = 0 := by omega
  have heq : g = j := inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h0)
  rwa [← heq]

end FanSelS1

namespace FanSel

noncomputable def proj {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W) : W :=
  Classical.choose (FanSelS1.proj_exists cs K w)

lemma proj_spec {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    leR cs (proj cs K w) w ∧ inParabolic cs K (proj cs K w) ∧
      ∀ β : B →₀ ℝ, β ∈ Inv cs (proj cs K w) ↔ β ∈ Inv cs w ∧ ∀ j, j ∉ K → β j = 0 :=
  Classical.choose_spec (FanSelS1.proj_exists cs K w)

noncomputable def joinR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u v : W) : W :=
  Classical.choose (FanSelS1.joinR_exists cs u v)

lemma joinR_spec {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u v : W) :
    leR cs u (joinR cs u v) ∧ leR cs v (joinR cs u v) ∧
      ∀ z : W, leR cs u z → leR cs v z → leR cs (joinR cs u v) z :=
  Classical.choose_spec (FanSelS1.joinR_exists cs u v)

noncomputable def Sortable {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) : List B → W → Prop
  | [], v => v = 1
  | s :: L', v => by
    classical
    exact if h : isLeftD cs v s then
      Sortable cs (L' ++ [s]) (cs.simple s * v)
    else
      inParabolic cs L'.toFinset v ∧ Sortable cs L' v
termination_by L v => (L.length, cs.length v)
decreasing_by
  · rw [show (L' ++ [s]).length = (s :: L').length by simp]
    apply Prod.Lex.right
    have h1 := (CoxeterSystem.isRightDescent_iff cs).mp h
    have hinv : (cs.simple s)⁻¹ = cs.simple s :=
      inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
    have h2 : cs.length (v⁻¹ * cs.simple s) = cs.length (cs.simple s * v) := by
      rw [← cs.length_inv (cs.simple s * v), mul_inv_rev, hinv]
    rw [h2, cs.length_inv] at h1
    omega
  · exact Prod.Lex.left _ _ (by simp)

end FanSel

namespace FanSelS1

open FanSel

namespace FanSelS1Sub1

private lemma leR_antisymm {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {a b : W}
    (h1 : leR cs a b) (h2 : leR cs b a) : a = b := by
  dsimp [leR] at h1 h2
  have h0 : cs.length (a⁻¹ * b) = 0 := by omega
  exact inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h0)

private lemma proj_mono {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B)
    {a b : W} (h : leR cs a b) : leR cs (proj cs K a) (proj cs K b) := by
  rw [leR_iff_Inv_subset] at h ⊢
  intro β hβ
  have hβa := (proj_spec cs K a).2.2 β |>.mp hβ
  exact (proj_spec cs K b).2.2 β |>.mpr ⟨h hβa.1, hβa.2⟩

private lemma not_isLeftD_dK {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B)
    (w₀ : W) :
    ∀ k ∈ K, ¬ isLeftD cs ((proj cs K w₀)⁻¹ * w₀) k := by
  let w₀K := proj cs K w₀
  let dK := w₀K⁻¹ * w₀
  have hw₀K_le : leR cs w₀K w₀ := (proj_spec cs K w₀).1
  have hw₀K_para : inParabolic cs K w₀K := (proj_spec cs K w₀).2.1
  intro k hk hd
  have h1 : (w₀K * cs.simple k)⁻¹ * w₀ = cs.simple k * dK := by
    dsimp [dK]
    rw [mul_inv_rev, simple_inv, mul_assoc]
  have h2 := (isLeftD_iff_length_add cs dK k).mp hd
  have h3 : cs.length (w₀K * cs.simple k) ≤ cs.length w₀K + 1 := by
    simpa [cs.length_simple] using cs.length_mul_le w₀K (cs.simple k)
  have h4 : cs.length w₀ ≤ cs.length (w₀K * cs.simple k) + cs.length ((w₀K * cs.simple k)⁻¹ * w₀) := by
    have := cs.length_mul_le (w₀K * cs.simple k) ((w₀K * cs.simple k)⁻¹ * w₀)
    simpa [mul_assoc] using this
  rw [h1] at h4
  have h5 : cs.length w₀K + cs.length dK = cs.length w₀ := hw₀K_le
  have hk_len : cs.length (w₀K * cs.simple k) = cs.length w₀K + 1 := by omega
  have hk_le : leR cs (w₀K * cs.simple k) w₀ := by
    dsimp [leR]
    rw [h1]
    omega
  have hk_para : inParabolic cs K (w₀K * cs.simple k) :=
    inParabolic_mul cs K hw₀K_para (inParabolic_simple cs hk)
  have hsub : Inv cs (w₀K * cs.simple k) ⊆ Inv cs w₀K := by
    intro β hβ
    exact ((proj_spec cs K w₀).2.2 β).mpr
      ⟨(leR_iff_Inv_subset cs _ _).mp hk_le hβ, Inv_subset_of_inParabolic cs K hk_para hβ⟩
  have hcard : (Inv cs (w₀K * cs.simple k)).card ≤ (Inv cs w₀K).card :=
    Finset.card_le_card hsub
  rw [Inv_card_eq_length, Inv_card_eq_length] at hcard
  omega

private lemma repr_dK_inv_nonneg_of_supp {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B)
    {dK : W} (hdK : ∀ k ∈ K, ¬ isLeftD cs dK k) {v : B →₀ ℝ}
    (hv_nn : IsNonneg v) (hv_supp : ∀ j, j ∉ K → v j = 0) :
    IsNonneg (cs.geometricRepresentation dK⁻¹ v) := by
  have hv_eq : v = ∑ k ∈ K, (v k) • simpleRoot k := by
    conv_lhs => rw [fins_eq_sum_simpleRoot v]
    symm
    exact Finset.sum_subset (Finset.subset_univ K) fun j _ hjK => by
      rw [hv_supp j hjK, zero_smul]
  have hrepr : cs.geometricRepresentation dK⁻¹ v =
      ∑ k ∈ K, (v k) • cs.geometricRepresentation dK⁻¹ (simpleRoot k) := by
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  rw [hrepr]
  refine isNonneg_finset_sum K _ fun k hk => ?_
  refine isNonneg_smul (hv_nn k) ?_
  exact nonneg_of_not_isRightDescent cs (cs.length dK⁻¹) dK⁻¹ le_rfl k (hdK k hk)

private lemma mem_Inv_mul_dK {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B)
    {w₀ : W} (hw₀ : ∀ u : W, leR cs u w₀) {z : W} (hz : inParabolic cs K z) (β : B →₀ ℝ) :
    β ∈ Inv cs (z * ((proj cs K w₀)⁻¹ * w₀)) ↔
      β ∈ Inv cs z ∨ (β ∈ positiveRoots cs ∧ ∃ j, j ∉ K ∧ β j ≠ 0) := by
  let w₀K := proj cs K w₀
  let dK := w₀K⁻¹ * w₀
  change β ∈ Inv cs (z * dK) ↔ _
  by_cases hsupp : ∀ j, j ∉ K → β j = 0
  · have hno : ¬ (β ∈ positiveRoots cs ∧ ∃ j, j ∉ K ∧ β j ≠ 0) := by
      rintro ⟨_, j, hjK, hne⟩
      exact hne (hsupp j hjK)
    simp only [hno, or_false]
    have hdK : ∀ k ∈ K, ¬ isLeftD cs dK k := not_isLeftD_dK cs K w₀
    let γ := cs.geometricRepresentation z⁻¹ β
    have hγ_supp : ∀ j, j ∉ K → γ j = 0 := by
      intro j hjK
      dsimp [γ]
      rw [inParabolic_repr_outside cs K (inParabolic_inv cs K hz) β hjK, hsupp j hjK]
    have hzdK_eq : cs.geometricRepresentation (z * dK)⁻¹ β = cs.geometricRepresentation dK⁻¹ γ := by
      dsimp [γ]
      rw [mul_inv_rev, map_mul, Module.End.mul_apply]
    rw [mem_Inv, mem_Inv, hzdK_eq]
    constructor
    · rintro ⟨hβp, hnot⟩
      refine ⟨hβp, fun hγ_nn => hnot (repr_dK_inv_nonneg_of_supp cs K hdK hγ_nn hγ_supp)⟩
    · rintro ⟨hβp, hnot⟩
      refine ⟨hβp, fun hdK_nn => ?_⟩
      have hγ_mem : γ ∈ roots cs := repr_mem_roots cs z⁻¹ hβp.1
      have hγ_neg : IsNonneg (-γ) := (neg_isNonneg_iff_not_isNonneg cs hγ_mem).mpr hnot
      have hneg_supp : ∀ j, j ∉ K → (-γ) j = 0 := fun j hjK => by
        simp only [Finsupp.coe_neg, Pi.neg_apply, hγ_supp j hjK, neg_zero]
      have hdK_neg : IsNonneg (-cs.geometricRepresentation dK⁻¹ γ) := by
        rw [← map_neg]
        exact repr_dK_inv_nonneg_of_supp cs K hdK hγ_neg hneg_supp
      exact ((neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs dK⁻¹ hγ_mem)).mp hdK_neg) hdK_nn
  · push Not at hsupp
    rcases hsupp with ⟨j, hjK, hbj_ne⟩
    constructor
    · intro hβ
      right
      exact ⟨(mem_Inv.mp hβ).1, j, hjK, hbj_ne⟩
    · intro h
      have hβp : β ∈ positiveRoots cs := by
        rcases h with hβz | ⟨hβp, _⟩
        · exact (mem_Inv.mp hβz).1
        · exact hβp
      rw [mem_Inv]
      refine ⟨hβp, ?_⟩
      have hbj_pos : 0 < β j := lt_of_le_of_ne (hβp.2 j) hbj_ne.symm
      let z' := z * w₀K⁻¹
      have hz' : inParabolic cs K z' :=
        inParabolic_mul cs K hz (inParabolic_inv cs K (proj_spec cs K w₀).2.1)
      let α := cs.geometricRepresentation z'⁻¹ β
      have hα_mem : α ∈ roots cs := repr_mem_roots cs z'⁻¹ hβp.1
      have hα_j : α j = β j := inParabolic_repr_outside cs K (inParabolic_inv cs K hz') β hjK
      have hnot_neg : ¬ IsNonneg (-α) := by
        intro hnn
        have := hnn j
        simp only [Finsupp.coe_neg, Pi.neg_apply] at this
        linarith
      have hα_nn : IsNonneg α := (root_dichotomy cs hα_mem).resolve_right hnot_neg
      have hw₀_des : ∀ k : B, isLeftD cs w₀ k := fun k =>
        (simple_leR_iff cs k w₀).mp (hw₀ (cs.simple k))
      have hw₀_neg : ∀ k : B, IsNonneg (-cs.geometricRepresentation w₀⁻¹ (simpleRoot k)) := fun k =>
        nonneg_neg_of_isRightDescent cs w₀⁻¹ k (hw₀_des k)
      have hneg_w₀ : IsNonneg (-cs.geometricRepresentation w₀⁻¹ α) := by
        have hsum : IsNonneg (-cs.geometricRepresentation w₀⁻¹ (∑ k : B, (α k) • simpleRoot k)) := by
          rw [map_sum, ← Finset.sum_neg_distrib]
          refine isNonneg_finset_sum Finset.univ _ fun k _ => ?_
          rw [map_smul, ← smul_neg]
          exact isNonneg_smul (hα_nn k) (hw₀_neg k)
        rwa [← fins_eq_sum_simpleRoot α] at hsum
      have heq_mul : (z * dK)⁻¹ = w₀⁻¹ * z'⁻¹ := by
        simp only [dK, z', mul_inv_rev, inv_inv, mul_assoc]
      rw [heq_mul, map_mul, Module.End.mul_apply]
      exact (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs w₀⁻¹ hα_mem)).mp hneg_w₀

private lemma leR_mul_dK_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B)
    {w₀ : W} (hw₀ : ∀ u : W, leR cs u w₀) (w : W) {z : W} (hz : inParabolic cs K z) :
    leR cs w (z * ((proj cs K w₀)⁻¹ * w₀)) ↔ leR cs (proj cs K w) z := by
  rw [leR_iff_Inv_subset, leR_iff_Inv_subset]
  constructor
  · intro hsub β hβ
    have hβw := ((proj_spec cs K w).2.2 β).mp hβ
    rcases (mem_Inv_mul_dK cs K hw₀ hz β).mp (hsub hβw.1) with h1 | ⟨_, j, hjK, hne⟩
    · exact h1
    · exact (hne (hβw.2 j hjK)).elim
  · intro hsub β hβ
    apply (mem_Inv_mul_dK cs K hw₀ hz β).mpr
    by_cases hsupp : ∀ j, j ∉ K → β j = 0
    · left
      exact hsub (((proj_spec cs K w).2.2 β).mpr ⟨hβ, hsupp⟩)
    · push Not at hsupp
      right
      exact ⟨(mem_Inv.mp hβ).1, hsupp⟩

end FanSelS1Sub1

lemma proj_joinR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (K : Finset B) (x y : W) :
    proj cs K (joinR cs x y) = joinR cs (proj cs K x) (proj cs K y) := by
  rcases longest_exists cs with ⟨w₀, hw₀⟩
  let w₀K := proj cs K w₀
  let dK := w₀K⁻¹ * w₀
  let z := joinR cs (proj cs K x) (proj cs K y)
  have hxK_le : leR cs (proj cs K x) w₀K := FanSelS1Sub1.proj_mono cs K (hw₀ x)
  have hyK_le : leR cs (proj cs K y) w₀K := FanSelS1Sub1.proj_mono cs K (hw₀ y)
  have hz_le_w₀K : leR cs z w₀K := (joinR_spec cs (proj cs K x) (proj cs K y)).2.2 w₀K hxK_le hyK_le
  have hz_le_proj : leR cs z (proj cs K z) := by
    rw [leR_iff_Inv_subset]
    intro β hβ
    have hβw := (leR_iff_Inv_subset cs z w₀K).mp hz_le_w₀K hβ
    exact ((proj_spec cs K z).2.2 β).mpr
      ⟨hβ, Inv_subset_of_inParabolic cs K (proj_spec cs K w₀).2.1 hβw⟩
  have hz_proj_eq : proj cs K z = z :=
    FanSelS1Sub1.leR_antisymm cs (proj_spec cs K z).1 hz_le_proj
  have hz_para : inParabolic cs K z := by
    rw [← hz_proj_eq]
    exact (proj_spec cs K z).2.1
  have hle1 : leR cs (proj cs K (joinR cs x y)) z := by
    refine (FanSelS1Sub1.leR_mul_dK_iff cs K hw₀ (joinR cs x y) hz_para).mp ?_
    refine (joinR_spec cs x y).2.2 (z * dK) ?_ ?_
    · exact (FanSelS1Sub1.leR_mul_dK_iff cs K hw₀ x hz_para).mpr
        (joinR_spec cs (proj cs K x) (proj cs K y)).1
    · exact (FanSelS1Sub1.leR_mul_dK_iff cs K hw₀ y hz_para).mpr
        (joinR_spec cs (proj cs K x) (proj cs K y)).2.1
  have hle2 : leR cs z (proj cs K (joinR cs x y)) := by
    refine (joinR_spec cs (proj cs K x) (proj cs K y)).2.2 (proj cs K (joinR cs x y)) ?_ ?_
    · exact FanSelS1Sub1.proj_mono cs K (joinR_spec cs x y).1
    · exact FanSelS1Sub1.proj_mono cs K (joinR_spec cs x y).2.1
  exact FanSelS1Sub1.leR_antisymm cs hle1 hle2

end FanSelS1

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

namespace FanSelS1

open FanSel

namespace FanSelS1Sub2

lemma geometricForm_simpleRoot_nonpos_of_ne {B : Type} {M : CoxeterMatrix B}
    {i j : B} (hij : i ≠ j) :
    M.geometricForm (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot]
  have hm : M.M i j ≠ 1 := M.off_diagonal i j hij
  by_cases h0 : M.M i j = 0
  · simp [h0]
  · have hm2 : 2 ≤ M.M i j := by omega
    have hm_pos : (0 : ℝ) < (M.M i j : ℝ) := by positivity
    have hθ_nonneg : 0 ≤ Real.pi / (M.M i j : ℝ) := by positivity
    have hθ_le : Real.pi / (M.M i j : ℝ) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left Real.pi_nonneg (by positivity)
      exact_mod_cast hm2
    have hcos : 0 ≤ Real.cos (Real.pi / (M.M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
    linarith

lemma geometricForm_simpleRoot_eq_sum {B : Type} [Fintype B] {M : CoxeterMatrix B}
    (s : B) (S : Finset B) (u : B →₀ ℝ) (hu : ∀ j, j ∉ S → u j = 0) :
    M.geometricForm (simpleRoot s) u =
      ∑ k ∈ S, u k * M.geometricForm (simpleRoot s) (simpleRoot k) := by
  have hsum : u = ∑ k ∈ S, u k • simpleRoot k := by
    conv_lhs => rw [fins_eq_sum_simpleRoot u]
    exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      rw [hu j hj, zero_smul]).symm
  conv_lhs => rw [hsum]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma repr_simple_apply_ne {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {s k : B} (hks : k ≠ s) (u : B →₀ ℝ) :
    (cs.geometricRepresentation (cs.simple s) u) k = u k := by
  rw [repr_simple_apply]
  have hs0 : (simpleRoot s : B →₀ ℝ) k = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne hks]
  simp [hs0]

noncomputable def omega {B : Type} [DecidableEq B] (M : CoxeterMatrix B) :
    List B → (B →₀ ℝ) → (B →₀ ℝ) → ℝ
  | [], _, _ => 0
  | s :: L', u, v =>
    omega M L' u v +
      u s * (∑ k ∈ L'.toFinset, v k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) -
      v s * (∑ k ∈ L'.toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k)))

lemma omega_zero_left {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    (L : List B) (u v : B →₀ ℝ) (hu : ∀ k ∈ L.toFinset, u k = 0) :
    omega M L u v = 0 := by
  induction L with
  | nil => simp [omega]
  | cons s L' ih =>
    simp only [omega]
    have hs : u s = 0 := hu s (by simp)
    have hih := ih (fun k hk => hu k (by simp [List.mem_toFinset.mp hk]))
    have hsum : (∑ k ∈ L'.toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hu k (by simp [List.mem_toFinset.mp hk]), zero_mul]
    rw [hih, hs, hsum]
    ring

lemma omega_zero_right {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    (L : List B) (u v : B →₀ ℝ) (hv : ∀ k ∈ L.toFinset, v k = 0) :
    omega M L u v = 0 := by
  induction L with
  | nil => simp [omega]
  | cons s L' ih =>
    simp only [omega]
    have hs : v s = 0 := hv s (by simp)
    have hih := ih (fun k hk => hv k (by simp [List.mem_toFinset.mp hk]))
    have hsum : (∑ k ∈ L'.toFinset, v k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hv k (by simp [List.mem_toFinset.mp hk]), zero_mul]
    rw [hih, hs, hsum]
    ring

lemma omega_congr {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    (L : List B) {u₁ u₂ v₁ v₂ : B →₀ ℝ}
    (hu : ∀ k ∈ L.toFinset, u₁ k = u₂ k)
    (hv : ∀ k ∈ L.toFinset, v₁ k = v₂ k) :
    omega M L u₁ v₁ = omega M L u₂ v₂ := by
  induction L with
  | nil => simp [omega]
  | cons s L' ih =>
    simp only [omega]
    have hs1 : u₁ s = u₂ s := hu s (by simp)
    have hs2 : v₁ s = v₂ s := hv s (by simp)
    have hih := ih (fun k hk => hu k (by simp [List.mem_toFinset.mp hk]))
      (fun k hk => hv k (by simp [List.mem_toFinset.mp hk]))
    have hsum1 : (∑ k ∈ L'.toFinset, v₁ k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) =
        (∑ k ∈ L'.toFinset, v₂ k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) :=
      Finset.sum_congr rfl fun k hk => by rw [hv k (by simp [List.mem_toFinset.mp hk])]
    have hsum2 : (∑ k ∈ L'.toFinset, u₁ k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) =
        (∑ k ∈ L'.toFinset, u₂ k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) :=
      Finset.sum_congr rfl fun k hk => by rw [hu k (by simp [List.mem_toFinset.mp hk])]
    rw [hih, hs1, hs2, hsum1, hsum2]

lemma omega_filter {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    (L : List B) (K' : Finset B) {u v : B →₀ ℝ}
    (hu : ∀ j, j ∉ K' → u j = 0) (hv : ∀ j, j ∉ K' → v j = 0) :
    omega M (L.filter (· ∈ K')) u v = omega M L u v := by
  induction L with
  | nil => simp [omega]
  | cons s L' ih =>
    by_cases hs : s ∈ K'
    · rw [List.filter_cons_of_pos (by simpa using hs), omega, omega, ih]
      have hto : (L'.filter (· ∈ K')).toFinset = L'.toFinset.filter (· ∈ K') := by
        ext k; simp
      have hs1 : (∑ k ∈ (L'.filter (· ∈ K')).toFinset, v k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) =
          ∑ k ∈ L'.toFinset, v k * (-M.geometricForm (simpleRoot s) (simpleRoot k)) := by
        rw [hto]
        apply Finset.sum_filter_of_ne
        intro k _ hk
        by_contra hkK
        exact hk (by rw [hv k hkK, zero_mul])
      have hs2 : (∑ k ∈ (L'.filter (· ∈ K')).toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) =
          ∑ k ∈ L'.toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k)) := by
        rw [hto]
        apply Finset.sum_filter_of_ne
        intro k _ hk
        by_contra hkK
        exact hk (by rw [hu k hkK, zero_mul])
      rw [hs1, hs2]
    · rw [List.filter_cons_of_neg (by simpa using hs), omega, ih, hu s hs, hv s hs]
      ring

lemma omega_append_single {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    (L' : List B) (hL' : L'.Nodup) (s : B) (hs : s ∉ L') (u v : B →₀ ℝ) :
    omega M (L' ++ [s]) u v = omega M L' u v +
      (∑ t ∈ L'.toFinset, u t * (v s * (-M.geometricForm (simpleRoot t) (simpleRoot s)))) -
      (∑ t ∈ L'.toFinset, v t * (u s * (-M.geometricForm (simpleRoot t) (simpleRoot s)))) := by
  induction L' with
  | nil => simp [omega]
  | cons t L'' ih =>
    rw [List.nodup_cons] at hL'
    have hs'' : s ∉ L'' := fun h => hs (by simp [h])
    have ih' := ih hL'.2 hs''
    have hcons : (t :: L'') ++ [s] = t :: (L'' ++ [s]) := rfl
    have hto1 : (L'' ++ [s]).toFinset = insert s L''.toFinset := by
      ext k; simp [or_comm]
    have hto2 : (t :: L'').toFinset = insert t L''.toFinset := by simp
    have hs_not : s ∉ L''.toFinset := by simpa using hs''
    have ht_not : t ∉ L''.toFinset := by simpa using hL'.1
    rw [hcons, omega, omega, ih', hto1, hto2,
      Finset.sum_insert hs_not, Finset.sum_insert hs_not,
      Finset.sum_insert ht_not, Finset.sum_insert ht_not]
    ring

lemma omega_shift {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (s : B) (L' : List B) (hnd : (s :: L').Nodup) (u w : B →₀ ℝ)
    (hu : ∀ j, j ∉ (s :: L').toFinset → u j = 0)
    (hw : ∀ j, j ∉ (s :: L').toFinset → w j = 0) :
    omega M (L' ++ [s]) (cs.geometricRepresentation (cs.simple s) u)
      (cs.geometricRepresentation (cs.simple s) w) = omega M (s :: L') u w := by
  rw [List.nodup_cons] at hnd
  have hsL' : s ∉ L' := hnd.1
  have hL' : L'.Nodup := hnd.2
  let u' := cs.geometricRepresentation (cs.simple s) u
  let w' := cs.geometricRepresentation (cs.simple s) w
  change omega M (L' ++ [s]) u' w' = omega M (s :: L') u w
  rw [omega_append_single M L' hL' s hsL' u' w']
  have hu'_eq : ∀ k ∈ L'.toFinset, u' k = u k := by
    intro k hk
    exact repr_simple_apply_ne cs (fun h => hsL' (by rw [← h]; exact List.mem_toFinset.mp hk)) u
  have hw'_eq : ∀ k ∈ L'.toFinset, w' k = w k := by
    intro k hk
    exact repr_simple_apply_ne cs (fun h => hsL' (by rw [← h]; exact List.mem_toFinset.mp hk)) w
  rw [omega_congr M L' hu'_eq hw'_eq]
  have hgu : M.geometricForm (simpleRoot s) u =
      u s - ∑ k ∈ L'.toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k)) := by
    rw [geometricForm_simpleRoot_eq_sum s (insert s L'.toFinset) u (by simpa using hu)]
    rw [Finset.sum_insert (by simpa using hsL'), geometricForm_simpleRoot_self, mul_one]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hgw : M.geometricForm (simpleRoot s) w =
      w s - ∑ k ∈ L'.toFinset, w k * (-M.geometricForm (simpleRoot s) (simpleRoot k)) := by
    rw [geometricForm_simpleRoot_eq_sum s (insert s L'.toFinset) w (by simpa using hw)]
    rw [Finset.sum_insert (by simpa using hsL'), geometricForm_simpleRoot_self, mul_one]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hus' : u' s = 2 * (∑ k ∈ L'.toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) - u s := by
    dsimp [u']
    rw [repr_simple_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show (simpleRoot s : B →₀ ℝ) s = 1 by simp [simpleRoot], hgu]
    ring
  have hws' : w' s = 2 * (∑ k ∈ L'.toFinset, w k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) - w s := by
    dsimp [w']
    rw [repr_simple_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show (simpleRoot s : B →₀ ℝ) s = 1 by simp [simpleRoot], hgw]
    ring
  have hs1 : (∑ t ∈ L'.toFinset, u' t * (w' s * (-M.geometricForm (simpleRoot t) (simpleRoot s)))) =
      w' s * ∑ t ∈ L'.toFinset, u t * (-M.geometricForm (simpleRoot s) (simpleRoot t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hu'_eq t ht, Glue.geometricForm_comm]
    ring
  have hs2 : (∑ t ∈ L'.toFinset, w' t * (u' s * (-M.geometricForm (simpleRoot t) (simpleRoot s)))) =
      u' s * ∑ t ∈ L'.toFinset, w t * (-M.geometricForm (simpleRoot s) (simpleRoot t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hw'_eq t ht, Glue.geometricForm_comm]
    ring
  rw [hs1, hs2, hus', hws']
  simp only [omega]
  ring

lemma omega_step_diff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (s t : B) (L'' : List B) (hnd : (s :: t :: L'').Nodup) (u w : B →₀ ℝ)
    (hu : ∀ j, j ∉ (s :: t :: L'').toFinset → u j = 0)
    (hw : ∀ j, j ∉ (s :: t :: L'').toFinset → w j = 0) :
    omega M (s :: (L'' ++ [t])) (cs.geometricRepresentation (cs.simple t) u)
        (cs.geometricRepresentation (cs.simple t) w) -
      omega M (s :: t :: L'') u w =
      2 * M.geometricForm (simpleRoot t) (simpleRoot s) * (u s * w t - w s * u t) := by
  rw [List.nodup_cons, List.nodup_cons] at hnd
  have hst : s ≠ t := fun h => hnd.1 (by simp [h])
  have hsL'' : s ∉ L'' := fun h => hnd.1 (by simp [h])
  have htL'' : t ∉ L'' := hnd.2.1
  have hL'' : L''.Nodup := hnd.2.2
  let u' := cs.geometricRepresentation (cs.simple t) u
  let w' := cs.geometricRepresentation (cs.simple t) w
  change omega M (s :: (L'' ++ [t])) u' w' - omega M (s :: t :: L'') u w = _
  have hu'_ne : ∀ k ∈ L''.toFinset, u' k = u k := fun k hk =>
    repr_simple_apply_ne cs (fun h => htL'' (by rw [← h]; exact List.mem_toFinset.mp hk)) u
  have hw'_ne : ∀ k ∈ L''.toFinset, w' k = w k := fun k hk =>
    repr_simple_apply_ne cs (fun h => htL'' (by rw [← h]; exact List.mem_toFinset.mp hk)) w
  have hu's : u' s = u s := repr_simple_apply_ne cs hst u
  have hw's : w' s = w s := repr_simple_apply_ne cs hst w
  have hgu : M.geometricForm (simpleRoot t) u =
      u t + u s * M.geometricForm (simpleRoot t) (simpleRoot s) -
        ∑ k ∈ L''.toFinset, u k * (-M.geometricForm (simpleRoot t) (simpleRoot k)) := by
    rw [geometricForm_simpleRoot_eq_sum t (insert s (insert t L''.toFinset)) u (by simpa using hu)]
    rw [Finset.sum_insert (by simp [hst, hsL'']), Finset.sum_insert (by simpa using htL''),
      geometricForm_simpleRoot_self, mul_one]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hgw : M.geometricForm (simpleRoot t) w =
      w t + w s * M.geometricForm (simpleRoot t) (simpleRoot s) -
        ∑ k ∈ L''.toFinset, w k * (-M.geometricForm (simpleRoot t) (simpleRoot k)) := by
    rw [geometricForm_simpleRoot_eq_sum t (insert s (insert t L''.toFinset)) w (by simpa using hw)]
    rw [Finset.sum_insert (by simp [hst, hsL'']), Finset.sum_insert (by simpa using htL''),
      geometricForm_simpleRoot_self, mul_one]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hu't : u' t = 2 * (∑ k ∈ L''.toFinset, u k * (-M.geometricForm (simpleRoot t) (simpleRoot k))) -
      2 * u s * M.geometricForm (simpleRoot t) (simpleRoot s) - u t := by
    dsimp [u']
    rw [repr_simple_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show (simpleRoot t : B →₀ ℝ) t = 1 by simp [simpleRoot], hgu]
    ring
  have hw't : w' t = 2 * (∑ k ∈ L''.toFinset, w k * (-M.geometricForm (simpleRoot t) (simpleRoot k))) -
      2 * w s * M.geometricForm (simpleRoot t) (simpleRoot s) - w t := by
    dsimp [w']
    rw [repr_simple_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show (simpleRoot t : B →₀ ℝ) t = 1 by simp [simpleRoot], hgw]
    ring
  simp only [omega]
  rw [omega_append_single M L'' hL'' t htL'' u' w', omega_congr M L'' hu'_ne hw'_ne]
  have hto1 : (L'' ++ [t]).toFinset = insert t L''.toFinset := by ext k; simp [or_comm]
  have hto2 : (t :: L'').toFinset = insert t L''.toFinset := by simp
  have ht_not : t ∉ L''.toFinset := by simpa using htL''
  rw [hto1, hto2, Finset.sum_insert ht_not, Finset.sum_insert ht_not,
    Finset.sum_insert ht_not, Finset.sum_insert ht_not]
  have hs1 : (∑ k ∈ L''.toFinset, w' k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) =
      ∑ k ∈ L''.toFinset, w k * (-M.geometricForm (simpleRoot s) (simpleRoot k)) :=
    Finset.sum_congr rfl fun k hk => by rw [hw'_ne k hk]
  have hs2 : (∑ k ∈ L''.toFinset, u' k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) =
      ∑ k ∈ L''.toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k)) :=
    Finset.sum_congr rfl fun k hk => by rw [hu'_ne k hk]
  have hs3 : (∑ k ∈ L''.toFinset, u' k * (w' t * (-M.geometricForm (simpleRoot k) (simpleRoot t)))) =
      w' t * ∑ k ∈ L''.toFinset, u k * (-M.geometricForm (simpleRoot t) (simpleRoot k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hu'_ne k hk, Glue.geometricForm_comm]
    ring
  have hs4 : (∑ k ∈ L''.toFinset, w' k * (u' t * (-M.geometricForm (simpleRoot k) (simpleRoot t)))) =
      u' t * ∑ k ∈ L''.toFinset, w k * (-M.geometricForm (simpleRoot t) (simpleRoot k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hw'_ne k hk, Glue.geometricForm_comm]
    ring
  rw [hs1, hs2, hs3, hs4, hu's, hw's, hu't, hw't, Glue.geometricForm_comm (simpleRoot s) (simpleRoot t)]
  ring

lemma geometricForm_eq_zero_of_M_eq_two {B : Type} {M : CoxeterMatrix B}
    {a b : B} (hm : M.M a b = 2) :
    M.geometricForm (simpleRoot a) (simpleRoot b) = 0 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, hm]
  simp [Real.cos_pi_div_two]

lemma omega_swap_end {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    (L₁ : List B) (a b : B) (hm : M.M a b = 2) (u v : B →₀ ℝ) :
    omega M (L₁ ++ [a, b]) u v = omega M (L₁ ++ [b, a]) u v := by
  have hgab : M.geometricForm (simpleRoot a) (simpleRoot b) = 0 :=
    geometricForm_eq_zero_of_M_eq_two hm
  have hgba : M.geometricForm (simpleRoot b) (simpleRoot a) = 0 := by
    rw [Glue.geometricForm_comm, hgab]
  induction L₁ with
  | nil =>
    simp [omega, hgab, hgba]
  | cons c L' ih =>
    have h1 : (c :: L') ++ [a, b] = c :: (L' ++ [a, b]) := rfl
    have h2 : (c :: L') ++ [b, a] = c :: (L' ++ [b, a]) := rfl
    have hto : (L' ++ [a, b]).toFinset = (L' ++ [b, a]).toFinset := by
      ext k; simp; tauto
    rw [h1, h2, omega, omega, ih, hto]

lemma mem_Inv_simple_mul_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {s : B} {v : W} (hvs : isLeftD cs v s) (β : B →₀ ℝ) :
    β ∈ Inv cs (cs.simple s * v) ↔
      β ∈ positiveRoots cs ∧ β ≠ simpleRoot s ∧ cs.geometricRepresentation (cs.simple s) β ∈ Inv cs v := by
  constructor
  · intro hβ
    have hnd : ¬ isLeftD cs (cs.simple s * v) s := by
      rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
      have := (isLeftD_iff_length_add cs v s).mp hvs
      omega
    have hne : β ≠ simpleRoot s := by
      intro rfl
      exact hnd ((simple_leR_iff cs s (cs.simple s * v)).mp
        ((leR_iff_Inv_subset cs (cs.simple s) (cs.simple s * v)).mpr (by
          rw [Inv_simple, Finset.singleton_subset_iff]; exact hβ)))
    have hβp := (mem_Inv.mp hβ).1
    have hs_pos := (simple_apply_posRoot_of_ne cs hβp hne).1
    refine ⟨hβp, hne, mem_Inv.mpr ⟨hs_pos, ?_⟩⟩
    have hnot := (mem_Inv.mp hβ).2
    rw [mul_inv_rev, simple_inv, map_mul, Module.End.mul_apply] at hnot
    exact hnot
  · rintro ⟨hβp, hne, hs_inv⟩
    refine mem_Inv.mpr ⟨hβp, ?_⟩
    rw [mul_inv_rev, simple_inv, map_mul, Module.End.mul_apply]
    exact (mem_Inv.mp hs_inv).2

lemma mem_Inv_simple_mul_iff' {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {s : B} {v : W} (hvs : isLeftD cs v s) {α : B →₀ ℝ}
    (hαp : α ∈ positiveRoots cs) (hne : α ≠ simpleRoot s) :
    cs.geometricRepresentation (cs.simple s) α ∈ Inv cs (cs.simple s * v) ↔ α ∈ Inv cs v := by
  have hs := simple_apply_posRoot_of_ne cs hαp hne
  rw [mem_Inv_simple_mul_iff cs hvs, ← Module.End.mul_apply, ← map_mul,
    simple_mul_simple, map_one, Module.End.one_apply]
  exact ⟨fun h => h.2.2, fun h => ⟨hs.1, hs.2, h⟩⟩

lemma mem_Inv_simple_mul_of_not_leftD {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {s : B} {w : W} (hns : ¬ isLeftD cs w s) (β : B →₀ ℝ) :
    β ∈ Inv cs (cs.simple s * w) ↔
      β = simpleRoot s ∨
        (β ∈ positiveRoots cs ∧ β ≠ simpleRoot s ∧ cs.geometricRepresentation (cs.simple s) β ∈ Inv cs w) := by
  have hds : isLeftD cs (cs.simple s * w) s := by
    rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
    have := not_isLeftD_iff_length cs w s hns
    have hle := cs.length_mul_le (cs.simple s) w
    rw [cs.length_simple] at hle
    omega
  by_cases hβs : β = simpleRoot s
  · subst hβs
    have hmem : simpleRoot s ∈ Inv cs (cs.simple s * w) :=
      (leR_iff_Inv_subset cs (cs.simple s) _).mp ((simple_leR_iff cs s _).mpr hds)
        (by rw [Inv_simple, Finset.mem_singleton])
    simp [hmem]
  · simp only [hβs, false_or]
    have hiff := mem_Inv_simple_mul_iff cs hds (cs.geometricRepresentation (cs.simple s) β)
    rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply,
      ← mul_assoc, simple_mul_simple, one_mul] at hiff
    constructor
    · intro hβw
      have hβp := (mem_Inv.mp hβw).1
      have hs_pos := (simple_apply_posRoot_of_ne cs hβp hβs).1
      have hs_ne := (simple_apply_posRoot_of_ne cs hβp hβs).2
      exact ⟨hβp, hβs, hiff.mpr ⟨hs_pos, hs_ne, hβw⟩⟩
    · rintro ⟨hβp, _, hmem⟩
      exact (hiff.mp hmem).2.2

def C_local {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L : List B) (v : W) : Prop :=
  ∀ α β γ : B →₀ ℝ,
    α ∈ positiveRoots cs → β ∈ positiveRoots cs → γ ∈ positiveRoots cs →
    (∀ j, j ∉ L.toFinset → α j = 0) →
    (∀ j, j ∉ L.toFinset → β j = 0) →
    (∀ j, j ∉ L.toFinset → γ j = 0) →
    ∀ p q : ℝ, 0 < p → 0 < q → γ = p • α + q • β →
    0 < omega M L α β → γ ∈ Inv cs v → α ∈ Inv cs v

def C {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L : List B) (v : W) : Prop :=
  inParabolic cs L.toFinset v ∧ C_local cs L v

lemma positiveRoot_of_repr_inParabolic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {K : Finset B} {w : W} (hw : inParabolic cs K w) {s : B} (hs : s ∉ K) :
    cs.geometricRepresentation w (simpleRoot s) ∈ positiveRoots cs ∧
      (∀ j, j ∉ insert s K → (cs.geometricRepresentation w (simpleRoot s)) j = 0) := by
  have hmem : cs.geometricRepresentation w (simpleRoot s) ∈ roots cs :=
    repr_mem_roots cs w (Glue.simpleRoot_mem_roots cs s)
  have hnn : IsNonneg (cs.geometricRepresentation w (simpleRoot s)) := by
    by_contra hnot
    have hinv : simpleRoot s ∈ Inv cs w⁻¹ :=
      mem_Inv.mpr ⟨⟨Glue.simpleRoot_mem_roots cs s, isNonneg_single s⟩, by simpa⟩
    have hwinv : inParabolic cs K w⁻¹ := inParabolic_inv cs K hw
    have h0 := Inv_subset_of_inParabolic cs K hwinv hinv s hs
    simp [simpleRoot] at h0
  refine ⟨⟨hmem, hnn⟩, fun j hj => ?_⟩
  have hjk : j ∉ K := fun h => hj (Finset.mem_insert_of_mem h)
  have hjs : j ≠ s := fun h => hj (h ▸ Finset.mem_insert_self s K)
  rw [inParabolic_repr_outside cs K hw (simpleRoot s) hjk]
  simp [simpleRoot, Finsupp.single_eq_of_ne hjs]

lemma inParabolic_of_sortable {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (n m : ℕ) (L : List B) (v : W),
      L.length ≤ n → cs.length v ≤ m → Sortable cs L v → inParabolic cs L.toFinset v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L v hn hm hv
      cases L with
      | nil =>
        simp only [Sortable] at hv
        subst hv
        exact inParabolic_one cs ∅
      | cons s L' =>
        by_cases hds : isLeftD cs v s
        · have hv' : Sortable cs (L' ++ [s]) (cs.simple s * v) := by simpa [Sortable, hds] using hv
          have hlt : cs.length (cs.simple s * v) < m := by
            have := (isLeftD_iff_length_add cs v s).mp hds
            omega
          have hpar := ihm _ hlt (L' ++ [s]) (cs.simple s * v) (by simpa using hn) le_rfl hv'
          have hto : (L' ++ [s]).toFinset = (s :: L').toFinset := by ext k; simp [or_comm]
          rw [hto] at hpar
          have hmul := inParabolic_mul cs (s :: L').toFinset
            (inParabolic_simple cs (by simp : s ∈ (s :: L').toFinset)) hpar
          simpa [← mul_assoc, simple_mul_simple] using hmul
        · have hv' : inParabolic cs L'.toFinset v ∧ Sortable cs L' v := by
            simpa [Sortable, hds] using hv
          rcases hv'.1 with ⟨M_list, hM, rfl⟩
          exact ⟨M_list, fun k hk => by simp [hM k hk], rfl⟩

lemma inParabolic_of_sortable' {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {L : List B} {v : W} (hv : Sortable cs L v) : inParabolic cs L.toFinset v :=
  inParabolic_of_sortable cs L.length (cs.length v) L v le_rfl le_rfl hv

lemma not_mem_Inv_aux {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (s : B) (L_orig : List B) (hnd_orig : (s :: L_orig).Nodup)
    (v : W) (hCv : C_local cs (s :: L_orig) v) :
    ∀ (n m : ℕ) (L' : List B) (v₁ w_pref : W),
      L'.length ≤ n → cs.length v₁ ≤ m →
      (s :: L').Nodup → L'.toFinset ⊆ L_orig.toFinset →
      inParabolic cs L_orig.toFinset w_pref →
      (∀ β ∈ Inv cs v₁, cs.geometricRepresentation w_pref β ∈ positiveRoots cs ∧
        ∀ j, j ∉ L_orig.toFinset → (cs.geometricRepresentation w_pref β) j = 0) →
      (∀ β ∈ Inv cs v₁, β s = 0) →
      cs.geometricRepresentation w_pref (simpleRoot s) ∉ Inv cs v →
      (∀ u w : B →₀ ℝ, (∀ j, j ∉ (s :: L').toFinset → u j = 0) → 0 ≤ u s → w ∈ Inv cs v₁ →
        omega M (s :: L') u w ≤
          omega M (s :: L_orig) (cs.geometricRepresentation w_pref u) (cs.geometricRepresentation w_pref w)) →
      Sortable cs L' v₁ →
      cs.geometricRepresentation (w_pref * v₁) (simpleRoot s) ∉ Inv cs v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L' v₁ w_pref hn hm hnd' hsub hpar hv1_pos hv1_s hw_es hw_om hv1_sort
      have hv1_par : inParabolic cs L'.toFinset v₁ := inParabolic_of_sortable' cs hv1_sort
      cases L' with
      | nil =>
        simp only [Sortable] at hv1_sort
        subst hv1_sort
        simpa using hw_es
      | cons t L'' =>
        rw [List.nodup_cons] at hnd'
        have hs_not : s ∉ t :: L'' := hnd'.1
        have htL'' : t ∉ L'' := (List.nodup_cons.mp hnd'.2).1
        have hL'' : L''.Nodup := (List.nodup_cons.mp hnd'.2).2
        have hst : s ≠ t := fun h => hs_not (by simp [h])
        have ht_orig : t ∈ L_orig.toFinset := hsub (by simp)
        have hs_orig : s ∉ L_orig.toFinset := by
          have := (List.nodup_cons.mp hnd_orig).1
          simpa using this
        have hL''_orig : L''.toFinset ⊆ L_orig.toFinset := fun k hk =>
          hsub (by simp [List.mem_toFinset.mp hk])
        by_cases hdt : isLeftD cs v₁ t
        · have hv1_sort' : Sortable cs (L'' ++ [t]) (cs.simple t * v₁) := by
            simpa [Sortable, hdt] using hv1_sort
          let v₂ := cs.simple t * v₁
          let w_next := w_pref * cs.simple t
          let L_next := L'' ++ [t]
          have hnd_next : (s :: L_next).Nodup := by
            rw [List.nodup_cons]
            refine ⟨fun h => ?_, ?_⟩
            · simp only [L_next, List.mem_append, List.mem_singleton] at h
              rcases h with h | rfl
              · exact hs_not (List.mem_cons_of_mem t h)
              · exact hst rfl
            · exact hL''.append (List.nodup_singleton t) (by simpa using htL'')
          have hlen_next : L_next.length ≤ n := by
            simpa [L_next] using hn
          have hlt_v2 : cs.length v₂ < cs.length v₁ := by
            dsimp [v₂]
            have := (isLeftD_iff_length_add cs v₁ t).mp hdt
            omega
          have hv2_lt : cs.length v₂ < m := by omega
          have hsub_next : L_next.toFinset ⊆ L_orig.toFinset := by
            intro k hk
            simp only [L_next, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_union, Finset.mem_insert] at hk
            rcases hk with hk | hk
            · exact hL''_orig hk
            · have : k = t := by simpa using hk
              subst this; exact ht_orig
          have hpar_next : inParabolic cs L_orig.toFinset w_next :=
            inParabolic_mul cs L_orig.toFinset hpar (inParabolic_simple cs ht_orig)
          have hv2_pos : ∀ β ∈ Inv cs v₂, cs.geometricRepresentation w_next β ∈ positiveRoots cs ∧
              ∀ j, j ∉ L_orig.toFinset → (cs.geometricRepresentation w_next β) j = 0 := by
            intro β hβ
            have hβs : cs.geometricRepresentation (cs.simple t) β ∈ Inv cs v₁ :=
              ((mem_Inv_simple_mul_iff cs hdt β).mp hβ).2.2
            have h1 := hv1_pos _ hβs
            simpa [w_next, map_mul, Module.End.mul_apply] using h1
          have hv2_s : ∀ β ∈ Inv cs v₂, β s = 0 := by
            intro β hβ
            have hβs : cs.geometricRepresentation (cs.simple t) β ∈ Inv cs v₁ :=
              ((mem_Inv_simple_mul_iff cs hdt β).mp hβ).2.2
            have h0 := hv1_s _ hβs
            rwa [repr_simple_apply_ne cs hst β] at h0
          have het_v1 : simpleRoot t ∈ Inv cs v₁ :=
            (leR_iff_Inv_subset cs (cs.simple t) v₁).mp ((simple_leR_iff cs t v₁).mpr hdt)
              (by rw [Inv_simple, Finset.mem_singleton])
          have hw_es_next : cs.geometricRepresentation w_next (simpleRoot s) ∉ Inv cs v := by
            intro hmem
            let c : ℝ := -2 * M.geometricForm (simpleRoot t) (simpleRoot s)
            have hc_nn : 0 ≤ c := by
              have hgn : M.geometricForm (simpleRoot t) (simpleRoot s) ≤ 0 :=
                geometricForm_simpleRoot_nonpos_of_ne hst.symm
              dsimp [c]; linarith
            have hnext_eq : cs.geometricRepresentation w_next (simpleRoot s) =
                cs.geometricRepresentation w_pref (simpleRoot s) +
                  c • cs.geometricRepresentation w_pref (simpleRoot t) := by
              dsimp [w_next, c]
              rw [map_mul, Module.End.mul_apply, repr_simple_apply, map_sub, map_smul]
              ext j
              simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
                Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            by_cases hc0 : c = 0
            · rw [hc0, zero_smul, add_zero] at hnext_eq
              rw [hnext_eq] at hmem
              exact hw_es hmem
            · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
              have hzero_st : omega M (t :: L'') (simpleRoot s) (simpleRoot t) = 0 :=
                omega_zero_left M (t :: L'') (simpleRoot s) (simpleRoot t) fun k hk => by
                  have hks : k ≠ s := fun h => hs_not (by subst h; exact List.mem_toFinset.mp hk)
                  simp [simpleRoot, Finsupp.single_eq_of_ne hks]
              have hom1 : 0 < omega M (s :: t :: L'') (simpleRoot s) (simpleRoot t) := by
                rw [omega, hzero_st, zero_add]
                have hsum_t : (∑ k ∈ (t :: L'').toFinset,
                    (simpleRoot t : B →₀ ℝ) k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) =
                    -M.geometricForm (simpleRoot s) (simpleRoot t) := by
                  rw [List.toFinset_cons, Finset.sum_insert (by simpa using htL'')]
                  have hrest : (∑ k ∈ L''.toFinset, (simpleRoot t : B →₀ ℝ) k *
                      (-M.geometricForm (simpleRoot s) (simpleRoot k))) = 0 := by
                    refine Finset.sum_eq_zero fun k hk => ?_
                    have hkt : k ≠ t := fun h => htL'' (by subst h; exact List.mem_toFinset.mp hk)
                    simp [simpleRoot, Finsupp.single_eq_of_ne hkt]
                  rw [hrest, add_zero, show (simpleRoot t : B →₀ ℝ) t = 1 by simp [simpleRoot], one_mul]
                have hsum_s : (∑ k ∈ (t :: L'').toFinset,
                    (simpleRoot s : B →₀ ℝ) k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) = 0 := by
                  refine Finset.sum_eq_zero fun k hk => ?_
                  have hks : k ≠ s := fun h => hs_not (by subst h; exact List.mem_toFinset.mp hk)
                  simp [simpleRoot, Finsupp.single_eq_of_ne hks]
                have hss1 : (simpleRoot s : B →₀ ℝ) s = 1 := by simp [simpleRoot]
                have hts0 : (simpleRoot t : B →₀ ℝ) s = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne hst]
                rw [hsum_t, hsum_s, hss1, hts0, Glue.geometricForm_comm]
                dsimp [c] at hc_pos
                linarith
              have hom_le := hw_om (simpleRoot s) (simpleRoot t) (fun j hj => by
                have hjs : j ≠ s := fun h => hj (by subst h; simp)
                simp [simpleRoot, Finsupp.single_eq_of_ne hjs])
                (by simp [simpleRoot]) het_v1
              have hom_pos : 0 < omega M (s :: L_orig)
                  (cs.geometricRepresentation w_pref (simpleRoot s))
                  (cs.geometricRepresentation w_pref (simpleRoot t)) := lt_of_lt_of_le hom1 hom_le
              have hws_pos := positiveRoot_of_repr_inParabolic cs hpar hs_orig
              have hwt_pos := hv1_pos (simpleRoot t) het_v1
              have hwnext_pos : cs.geometricRepresentation w_next (simpleRoot s) ∈ positiveRoots cs := by
                have hpar_s : cs.geometricRepresentation w_next (simpleRoot s) ∈ positiveRoots cs ∧
                    ∀ j, j ∉ insert s L_orig.toFinset →
                      (cs.geometricRepresentation w_next (simpleRoot s)) j = 0 :=
                  positiveRoot_of_repr_inParabolic cs hpar_next hs_orig
                exact hpar_s.1
              have hwnext_supp : ∀ j, j ∉ (s :: L_orig).toFinset →
                  (cs.geometricRepresentation w_next (simpleRoot s)) j = 0 := by
                simpa [List.toFinset_cons] using (positiveRoot_of_repr_inParabolic cs hpar_next hs_orig).2
              have hwt_supp : ∀ j, j ∉ (s :: L_orig).toFinset →
                  (cs.geometricRepresentation w_pref (simpleRoot t)) j = 0 := by
                intro j hj
                exact hwt_pos.2 j (fun h => hj (by simp [h]))
              exact hw_es (hCv _ _ _ hws_pos.1 hwt_pos.1 hwnext_pos
                (by simpa using hws_pos.2) hwt_supp hwnext_supp
                1 c zero_lt_one hc_pos (by simp [hnext_eq]) hom_pos hmem)
          have hw_om_next : ∀ u w : B →₀ ℝ,
              (∀ j, j ∉ (s :: L_next).toFinset → u j = 0) → 0 ≤ u s → w ∈ Inv cs v₂ →
              omega M (s :: L_next) u w ≤
                omega M (s :: L_orig) (cs.geometricRepresentation w_next u)
                  (cs.geometricRepresentation w_next w) := by
            intro u w hu_supp hus hw_v2
            let u₁ := cs.geometricRepresentation (cs.simple t) u
            let w₁ := cs.geometricRepresentation (cs.simple t) w
            have hw1_inv : w₁ ∈ Inv cs v₁ := ((mem_Inv_simple_mul_iff cs hdt w).mp hw_v2).2.2
            have hu1_supp : ∀ j, j ∉ (s :: t :: L'').toFinset → u₁ j = 0 := by
              intro j hj
              have hj' : j ≠ t := fun h => hj (by simp [h])
              have hj'' : j ∉ (s :: L_next).toFinset := by
                intro hmem; apply hj
                simp only [L_next, List.toFinset_cons, List.toFinset_append, List.toFinset_nil,
                  Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at hmem ⊢
                rcases hmem with rfl | hmem | rfl <;> tauto
              dsimp [u₁]
              rw [repr_simple_apply_ne cs hj', hu_supp j hj'']
            have hw1_supp : ∀ j, j ∉ (s :: t :: L'').toFinset → w₁ j = 0 := by
              intro j hj
              have hj' : j ∉ (t :: L'').toFinset := fun h =>
                hj (List.mem_toFinset.mpr (List.mem_cons_of_mem s (List.mem_toFinset.mp h)))
              exact Inv_subset_of_inParabolic cs (t :: L'').toFinset hv1_par hw1_inv j hj'
            have hnd_full : (s :: t :: L'').Nodup :=
              List.nodup_cons.mpr ⟨hs_not, List.nodup_cons.mpr ⟨htL'', hL''⟩⟩
            have hstep := omega_step_diff cs s t L'' hnd_full u₁ w₁ hu1_supp hw1_supp
            have hu_eq : cs.geometricRepresentation (cs.simple t) u₁ = u := by
              dsimp [u₁]; rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply]
            have hw_eq : cs.geometricRepresentation (cs.simple t) w₁ = w := by
              dsimp [w₁]; rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply]
            rw [hu_eq, hw_eq] at hstep
            have hdiff_le : 2 * M.geometricForm (simpleRoot t) (simpleRoot s) * (u₁ s * w₁ t - w₁ s * u₁ t) ≤ 0 := by
              have hgn : M.geometricForm (simpleRoot t) (simpleRoot s) ≤ 0 :=
                geometricForm_simpleRoot_nonpos_of_ne hst.symm
              have hu1s : 0 ≤ u₁ s := by dsimp [u₁]; rwa [repr_simple_apply_ne cs hst]
              have hw1s : w₁ s = 0 := hv1_s w₁ hw1_inv
              have hw1t : 0 ≤ w₁ t := (mem_Inv.mp hw1_inv).1.2 t
              rw [hw1s, zero_mul, sub_zero]
              have hprod : 0 ≤ u₁ s * w₁ t := mul_nonneg hu1s hw1t
              exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hprod
            have hle1 : omega M (s :: L_next) u w ≤ omega M (s :: t :: L'') u₁ w₁ := by
              dsimp [L_next]; linarith
            have hle2 := hw_om u₁ w₁ hu1_supp (by dsimp [u₁]; rwa [repr_simple_apply_ne cs hst]) hw1_inv
            have hwnu : cs.geometricRepresentation w_next u = cs.geometricRepresentation w_pref u₁ := by
              dsimp [w_next, u₁]; rw [map_mul, Module.End.mul_apply]
            have hwnw : cs.geometricRepresentation w_next w = cs.geometricRepresentation w_pref w₁ := by
              dsimp [w_next, w₁]; rw [map_mul, Module.End.mul_apply]
            rw [hwnu, hwnw]
            exact le_trans hle1 hle2
          have hmul_eq : w_pref * v₁ = w_next * v₂ := by
            dsimp [w_next, v₂]
            rw [mul_assoc, ← mul_assoc (cs.simple t), simple_mul_simple, one_mul]
          rw [hmul_eq]
          exact ihm (cs.length v₂) hv2_lt L_next v₂ w_next hlen_next le_rfl hnd_next hsub_next
            hpar_next hv2_pos hv2_s hw_es_next hw_om_next hv1_sort'
        · have hv1_sort' : inParabolic cs L''.toFinset v₁ ∧ Sortable cs L'' v₁ := by
            simpa [Sortable, hdt] using hv1_sort
          have hnd'' : (s :: L'').Nodup := List.nodup_cons.mpr ⟨fun h => hs_not (by simp [h]), hL''⟩
          have hv1_pos'' : ∀ β ∈ Inv cs v₁, cs.geometricRepresentation w_pref β ∈ positiveRoots cs ∧
              ∀ j, j ∉ L_orig.toFinset → (cs.geometricRepresentation w_pref β) j = 0 := hv1_pos
          have hw_om'' : ∀ u w : B →₀ ℝ, (∀ j, j ∉ (s :: L'').toFinset → u j = 0) → 0 ≤ u s → w ∈ Inv cs v₁ →
              omega M (s :: L'') u w ≤
                omega M (s :: L_orig) (cs.geometricRepresentation w_pref u)
                  (cs.geometricRepresentation w_pref w) := by
            intro u w hu_supp hus hw_inv
            have hut : u t = 0 := hu_supp t (by simp [hst.symm, htL''])
            have hwt : w t = 0 := Inv_subset_of_inParabolic cs L''.toFinset hv1_sort'.1 hw_inv t (by simpa using htL'')
            have homeq : omega M (s :: L'') u w = omega M (s :: t :: L'') u w := by
              have ht_om : omega M (t :: L'') u w = omega M L'' u w := by
                rw [omega]; simp [hut, hwt]
              have h1 : omega M (s :: L'') u w = omega M L'' u w +
                  u s * (∑ k ∈ L''.toFinset, w k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) -
                  w s * (∑ k ∈ L''.toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) := by rw [omega]
              have h2 : omega M (s :: t :: L'') u w = omega M (t :: L'') u w +
                  u s * (∑ k ∈ (t :: L'').toFinset, w k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) -
                  w s * (∑ k ∈ (t :: L'').toFinset, u k * (-M.geometricForm (simpleRoot s) (simpleRoot k))) := by rw [omega]
              rw [h1, h2, ht_om, List.toFinset_cons, Finset.sum_insert (by simpa using htL''),
                Finset.sum_insert (by simpa using htL''), hut, hwt]
              ring
            rw [homeq]
            exact hw_om u w (fun j hj => by
              by_cases hjt : j = t
              · subst hjt; exact hut
              · exact hu_supp j (fun hmem => hj (by
                  simp only [List.toFinset_cons, Finset.mem_insert] at hmem ⊢
                  rcases hmem with rfl | hmem
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr hmem)))) hus hw_inv
          exact ihn L''.length (by simp only [List.length_cons] at hn; omega) (cs.length v₁) L'' v₁ w_pref le_rfl le_rfl
            hnd'' hL''_orig hpar hv1_pos'' hv1_s hw_es hw_om'' hv1_sort'.2

lemma not_mem_Inv_of_C_of_Sortable {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (s : B) (L' : List B) (hnd : (s :: L').Nodup)
    (v : W) (hns : ¬ isLeftD cs v s) (hCv : C_local cs (s :: L') v)
    (v₀ : W) (hv0 : Sortable cs L' v₀) :
    cs.geometricRepresentation v₀ (simpleRoot s) ∉ Inv cs v := by
  have hs_not : s ∉ L' := (List.nodup_cons.mp hnd).1
  have hv0_par : inParabolic cs L'.toFinset v₀ := inParabolic_of_sortable' cs hv0
  have hes_not : cs.geometricRepresentation (1 : W) (simpleRoot s) ∉ Inv cs v := by
    rw [map_one, Module.End.one_apply]
    intro h
    exact hns ((simple_leR_iff cs s v).mp ((leR_iff_Inv_subset cs (cs.simple s) v).mpr
      (by rw [Inv_simple, Finset.singleton_subset_iff]; exact h)))
  have h1 := not_mem_Inv_aux cs s L' hnd v hCv L'.length (cs.length v₀) L' v₀ 1
    le_rfl le_rfl hnd (Finset.Subset.refl _) (inParabolic_one cs L'.toFinset)
    (fun β hβ => by
      rw [map_one, Module.End.one_apply]
      exact ⟨(mem_Inv.mp hβ).1, Inv_subset_of_inParabolic cs L'.toFinset hv0_par hβ⟩)
    (fun β hβ => Inv_subset_of_inParabolic cs L'.toFinset hv0_par hβ s (by simpa using hs_not))
    hes_not
    (fun u w _ _ _ => by simp only [map_one, Module.End.one_apply, le_refl])
    hv0
  simpa using h1

lemma sortable_iff_C_aux {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (n m : ℕ) (L : List B) (v : W),
      L.length ≤ n → cs.length v ≤ m → L.Nodup → (Sortable cs L v ↔ C cs L v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L v hn hm hnd
      cases L with
      | nil =>
        simp only [Sortable, C, List.toFinset_nil]
        constructor
        · rintro rfl
          refine ⟨inParabolic_one cs ∅, fun α β γ _ _ _ _ _ _ _ _ _ _ _ _ hγ => ?_⟩
          rw [Inv_one] at hγ
          exact absurd hγ (Finset.notMem_empty _)
        · rintro ⟨hpar, _⟩
          have hinv : Inv cs v = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro β hβ
            apply root_ne_zero cs (mem_Inv.mp hβ).1.1
            ext j
            exact Inv_subset_of_inParabolic cs ∅ hpar hβ j (Finset.notMem_empty _)
          have hlen : cs.length v = 0 := by rw [← Inv_card_eq_length cs v, hinv, Finset.card_empty]
          exact cs.length_eq_zero_iff.mp hlen
      | cons s L' =>
        have hs_not : s ∉ L' := (List.nodup_cons.mp hnd).1
        have hL' : L'.Nodup := (List.nodup_cons.mp hnd).2
        have hnd_rot : (L' ++ [s]).Nodup :=
          hL'.append (List.nodup_singleton s) (by simpa using hs_not)
        have hto_rot : (L' ++ [s]).toFinset = (s :: L').toFinset := by ext k; simp [or_comm]
        by_cases hds : isLeftD cs v s
        · have hlt : cs.length (cs.simple s * v) < m := by
            have := (isLeftD_iff_length_add cs v s).mp hds
            omega
          have hih := ihm _ hlt (L' ++ [s]) (cs.simple s * v) (by simpa using hn) le_rfl hnd_rot
          have hsort_eq : Sortable cs (s :: L') v ↔ Sortable cs (L' ++ [s]) (cs.simple s * v) := by
            simp [Sortable, hds]
          rw [hsort_eq, hih]
          constructor
          · rintro ⟨hpar', hC'⟩
            refine ⟨?_, ?_⟩
            · rw [hto_rot] at hpar'
              have hmul := inParabolic_mul cs (s :: L').toFinset
                (inParabolic_simple cs (by simp : s ∈ (s :: L').toFinset)) hpar'
              simpa [← mul_assoc, simple_mul_simple] using hmul
            · intro α β γ hαp hβp hγp hαs hβs hγs p q hp hq hγeq hom hγv
              by_cases hα_es : α = simpleRoot s
              · subst hα_es
                exact (leR_iff_Inv_subset cs (cs.simple s) v).mp ((simple_leR_iff cs s v).mpr hds)
                  (by rw [Inv_simple, Finset.mem_singleton])
              · by_cases hβ_es : β = simpleRoot s
                · subst hβ_es
                  exfalso
                  have hom_le : omega M (s :: L') α (simpleRoot s) ≤ 0 := by
                    have hL'_0 : omega M L' α (simpleRoot s) = 0 :=
                      omega_zero_right M L' α (simpleRoot s) fun k hk => by
                        have hks : k ≠ s := fun h => hs_not (by subst h; exact List.mem_toFinset.mp hk)
                        simp [simpleRoot, Finsupp.single_eq_of_ne hks]
                    have hsum_0 : (∑ k ∈ L'.toFinset, (simpleRoot s : B →₀ ℝ) k *
                        (-M.geometricForm (simpleRoot s) (simpleRoot k))) = 0 := by
                      refine Finset.sum_eq_zero fun k hk => ?_
                      have hks : k ≠ s := fun h => hs_not (by subst h; exact List.mem_toFinset.mp hk)
                      simp [simpleRoot, Finsupp.single_eq_of_ne hks]
                    have hsum_nn : 0 ≤ ∑ k ∈ L'.toFinset, α k * (-M.geometricForm (simpleRoot s) (simpleRoot k)) := by
                      refine Finset.sum_nonneg fun k hk => mul_nonneg (hαp.2 k) ?_
                      have hks : s ≠ k := fun h => hs_not (by subst h; exact List.mem_toFinset.mp hk)
                      linarith [@geometricForm_simpleRoot_nonpos_of_ne _ M s k hks]
                    rw [omega, hL'_0, hsum_0]
                    have hss1 : (simpleRoot s : B →₀ ℝ) s = 1 := by simp [simpleRoot]
                    rw [hss1]
                    linarith
                  linarith
                · by_cases hγ_es : γ = simpleRoot s
                  · subst hγ_es
                    have hα_zero : ∀ j, j ≠ s → α j = 0 := by
                      intro j hjs
                      have hjγ : (simpleRoot s : B →₀ ℝ) j = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne hjs]
                      have hsum0 : p * α j + q * β j = 0 := by
                        have := (Finsupp.ext_iff.mp hγeq j).symm
                        simpa [hjγ] using this
                      have h1 := mul_nonneg hp.le (hαp.2 j)
                      have h2 := mul_nonneg hq.le (hβp.2 j)
                      have hpa : p * α j = 0 := by linarith
                      exact (mul_eq_zero.mp hpa).resolve_left hp.ne'
                    have hα_smul : α = α s • simpleRoot s := by
                      ext j
                      by_cases hj : j = s
                      · subst hj; simp [simpleRoot]
                      · simp [hα_zero j hj, simpleRoot, Finsupp.single_eq_of_ne hj]
                    have hform : M.geometricForm α α = (α s)^2 := by
                      conv_lhs => rw [hα_smul]
                      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self]
                      ring
                    rw [root_form_self_eq_one cs hαp.1] at hform
                    have hsq : (α s - 1) * (α s + 1) = 0 := by linarith
                    have hαs1 : α s = 1 := by
                      rcases mul_eq_zero.mp hsq with h | h
                      · linarith
                      · linarith [hαp.2 s]
                    exfalso; apply hα_es
                    rw [hα_smul, hαs1, one_smul]
                  · let α' := cs.geometricRepresentation (cs.simple s) α
                    let β' := cs.geometricRepresentation (cs.simple s) β
                    let γ' := cs.geometricRepresentation (cs.simple s) γ
                    have hα' := simple_apply_posRoot_of_ne cs hαp hα_es
                    have hβ' := simple_apply_posRoot_of_ne cs hβp hβ_es
                    have hγ' := simple_apply_posRoot_of_ne cs hγp hγ_es
                    have hsupp : ∀ (x : B →₀ ℝ), (∀ j, j ∉ (s :: L').toFinset → x j = 0) →
                        ∀ j, j ∉ (L' ++ [s]).toFinset → (cs.geometricRepresentation (cs.simple s) x) j = 0 := by
                      intro x hx j hj
                      rw [hto_rot] at hj
                      have hjs : j ≠ s := fun h => hj (by simp [h])
                      rw [repr_simple_apply_ne cs hjs, hx j hj]
                    have hγ'v : γ' ∈ Inv cs (cs.simple s * v) :=
                      (mem_Inv_simple_mul_iff' cs hds hγp hγ_es).mpr hγv
                    have hγ'eq : γ' = p • α' + q • β' := by
                      dsimp [α', β', γ']
                      rw [hγeq, map_add, map_smul, map_smul]
                    have hom' : 0 < omega M (L' ++ [s]) α' β' := by
                      dsimp [α', β']
                      rwa [omega_shift cs s L' hnd α β hαs hβs]
                    have hα'v := hC' α' β' γ' hα'.1 hβ'.1 hγ'.1
                      (hsupp α hαs) (hsupp β hβs) (hsupp γ hγs) p q hp hq hγ'eq hom' hγ'v
                    exact (mem_Inv_simple_mul_iff' cs hds hαp hα_es).mp hα'v
          · rintro ⟨hpar, hC⟩
            refine ⟨?_, ?_⟩
            · rw [hto_rot]
              exact inParabolic_mul cs (s :: L').toFinset
                (inParabolic_simple cs (by simp : s ∈ (s :: L').toFinset)) hpar
            · intro α' β' γ' hα'p hβ'p hγ'p hα's hβ's hγ's p q hp hq hγ'eq hom' hγ'v
              by_cases hα'_es : α' = simpleRoot s
              · subst hα'_es
                exfalso
                have hom_le : omega M (L' ++ [s]) (simpleRoot s) β' ≤ 0 := by
                  have hs_not' : s ∉ L' := hs_not
                  rw [omega_append_single M L' hL' s hs_not']
                  have hL'_0 : omega M L' (simpleRoot s) β' = 0 :=
                    omega_zero_left M L' (simpleRoot s) β' fun k hk => by
                      have hks : k ≠ s := fun h => hs_not (by subst h; exact List.mem_toFinset.mp hk)
                      simp [simpleRoot, Finsupp.single_eq_of_ne hks]
                  have hsum1 : (∑ t ∈ L'.toFinset, (simpleRoot s : B →₀ ℝ) t *
                      (β' s * (-M.geometricForm (simpleRoot t) (simpleRoot s)))) = 0 := by
                    refine Finset.sum_eq_zero fun t ht => ?_
                    have hts : t ≠ s := fun h => hs_not (by subst h; exact List.mem_toFinset.mp ht)
                    simp [simpleRoot, Finsupp.single_eq_of_ne hts]
                  have hsum2 : 0 ≤ ∑ t ∈ L'.toFinset, β' t *
                      ((simpleRoot s : B →₀ ℝ) s * (-M.geometricForm (simpleRoot t) (simpleRoot s))) := by
                    refine Finset.sum_nonneg fun t ht => mul_nonneg (hβ'p.2 t) (mul_nonneg (by simp [simpleRoot]) ?_)
                    have hts : t ≠ s := fun h => hs_not (by rw [← h]; exact List.mem_toFinset.mp ht)
                    linarith [@geometricForm_simpleRoot_nonpos_of_ne _ M t s hts]
                  rw [hL'_0, hsum1]
                  linarith
                linarith
              · have hγ'_es : γ' ≠ simpleRoot s := ((mem_Inv_simple_mul_iff cs hds γ').mp hγ'v).2.1
                let γ := cs.geometricRepresentation (cs.simple s) γ'
                have hγv : γ ∈ Inv cs v := ((mem_Inv_simple_mul_iff cs hds γ').mp hγ'v).2.2
                have hαp := (simple_apply_posRoot_of_ne cs hα'p hα'_es).1
                have hα_ne : cs.geometricRepresentation (cs.simple s) α' ≠ simpleRoot s :=
                  (simple_apply_posRoot_of_ne cs hα'p hα'_es).2
                by_cases hβ'_es : β' = simpleRoot s
                · subst hβ'_es
                  have hγ_eq : γ + q • simpleRoot s = p • cs.geometricRepresentation (cs.simple s) α' := by
                    dsimp [γ]
                    rw [hγ'eq, map_add, map_smul, map_smul]
                    have hss : cs.geometricRepresentation (cs.simple s) (simpleRoot s) = -simpleRoot s := by
                      rw [repr_simple_apply, geometricForm_simpleRoot_self]; module
                    rw [hss]
                    ext j; simp
                  have hneg_γ : IsNonneg (-(cs.geometricRepresentation v⁻¹ γ)) :=
                    (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs v⁻¹ (mem_Inv.mp hγv).1.1)).mpr
                      (mem_Inv.mp hγv).2
                  have hes_inv : simpleRoot s ∈ Inv cs v :=
                    (leR_iff_Inv_subset cs (cs.simple s) v).mp ((simple_leR_iff cs s v).mpr hds)
                      (by rw [Inv_simple, Finset.mem_singleton])
                  have hneg_es : IsNonneg (-(cs.geometricRepresentation v⁻¹ (simpleRoot s))) :=
                    (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs v⁻¹ (mem_Inv.mp hes_inv).1.1)).mpr
                      (mem_Inv.mp hes_inv).2
                  have hneg_pα : IsNonneg (-(cs.geometricRepresentation v⁻¹
                      (p • cs.geometricRepresentation (cs.simple s) α'))) := by
                    rw [← hγ_eq, map_add, map_smul, neg_add, ← smul_neg]
                    exact isNonneg_add hneg_γ (isNonneg_smul hq.le hneg_es)
                  have hneg_α : IsNonneg (-(cs.geometricRepresentation v⁻¹
                      (cs.geometricRepresentation (cs.simple s) α'))) := by
                    rw [map_smul, ← smul_neg] at hneg_pα
                    intro j
                    have := hneg_pα j
                    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
                    exact nonneg_of_mul_nonneg_right this hp
                  have hnot_α : ¬ IsNonneg (cs.geometricRepresentation v⁻¹
                      (cs.geometricRepresentation (cs.simple s) α')) :=
                    (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs v⁻¹ hαp.1)).mp hneg_α
                  have hαv : cs.geometricRepresentation (cs.simple s) α' ∈ Inv cs v :=
                    mem_Inv.mpr ⟨hαp, hnot_α⟩
                  have := (mem_Inv_simple_mul_iff' cs hds hαp hα_ne).mpr hαv
                  rwa [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply] at this
                · let α := cs.geometricRepresentation (cs.simple s) α'
                  let β := cs.geometricRepresentation (cs.simple s) β'
                  have hβp := (simple_apply_posRoot_of_ne cs hβ'p hβ'_es).1
                  have hγp := (simple_apply_posRoot_of_ne cs hγ'p hγ'_es).1
                  have hsupp : ∀ (x : B →₀ ℝ), (∀ j, j ∉ (L' ++ [s]).toFinset → x j = 0) →
                      ∀ j, j ∉ (s :: L').toFinset → (cs.geometricRepresentation (cs.simple s) x) j = 0 := by
                    intro x hx j hj
                    have hjs : j ≠ s := fun h => hj (by simp [h])
                    rw [repr_simple_apply_ne cs hjs, hx j (by rwa [hto_rot])]
                  have hom : 0 < omega M (s :: L') α β := by
                    rw [← omega_shift cs s L' hnd α β (hsupp α' hα's) (hsupp β' hβ's)]
                    have haa : cs.geometricRepresentation (cs.simple s) α = α' := by
                      dsimp [α]; rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply]
                    have hbb : cs.geometricRepresentation (cs.simple s) β = β' := by
                      dsimp [β]; rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply]
                    rwa [haa, hbb]
                  have hγeq : γ = p • α + q • β := by
                    dsimp [α, β, γ]
                    rw [hγ'eq, map_add, map_smul, map_smul]
                  have hαv := hC α β γ hαp hβp hγp (hsupp α' hα's) (hsupp β' hβ's) (hsupp γ' hγ's)
                    p q hp hq hγeq hom hγv
                  have := (mem_Inv_simple_mul_iff' cs hds hαp hα_ne).mpr hαv
                  rwa [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply] at this
        · have hih := ihn L'.length (by simp only [List.length_cons] at hn; omega) (cs.length v) L' v le_rfl le_rfl hL'
          have hsort_eq : Sortable cs (s :: L') v ↔ inParabolic cs L'.toFinset v ∧ Sortable cs L' v := by
            simp [Sortable, hds]
          rw [hsort_eq, hih]
          constructor
          · rintro ⟨_, hpar', hC'⟩
            refine ⟨?_, ?_⟩
            · rcases hpar' with ⟨M_list, hM, rfl⟩
              exact ⟨M_list, fun k hk => by simp [hM k hk], rfl⟩
            · intro α β γ hαp hβp hγp hαs hβs hγs p q hp hq hγeq hom hγv
              have hγ0 : γ s = 0 := Inv_subset_of_inParabolic cs L'.toFinset hpar' hγv s (by simpa using hs_not)
              have hsum0 : p * α s + q * β s = 0 := by
                have := (Finsupp.ext_iff.mp hγeq s).symm
                simpa [hγ0] using this
              have hpa_nn : 0 ≤ p * α s := mul_nonneg hp.le (hαp.2 s)
              have hqb_nn : 0 ≤ q * β s := mul_nonneg hq.le (hβp.2 s)
              have hα0 : α s = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hp.ne'
              have hβ0 : β s = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hq.ne'
              have hsupp : ∀ (x : B →₀ ℝ), x s = 0 → (∀ j, j ∉ (s :: L').toFinset → x j = 0) →
                  ∀ j, j ∉ L'.toFinset → x j = 0 := by
                intro x hxs hx j hj
                by_cases hjs : j = s
                · subst hjs; exact hxs
                · exact hx j (by simp [hjs, hj])
              have hom' : 0 < omega M L' α β := by
                simpa [omega, hα0, hβ0] using hom
              exact hC' α β γ hαp hβp hγp (hsupp α hα0 hαs) (hsupp β hβ0 hβs) (hsupp γ hγ0 hγs)
                p q hp hq hγeq hom' hγv
          · rintro ⟨hpar, hC⟩
            have hpar' : inParabolic cs L'.toFinset v := by
              let v₀ := proj cs L'.toFinset v
              have hv0_le : leR cs v₀ v := (proj_spec cs L'.toFinset v).1
              have hv0_par : inParabolic cs L'.toFinset v₀ := (proj_spec cs L'.toFinset v).2.1
              have hv0_C : C cs L' v₀ := by
                refine ⟨hv0_par, fun α β γ hαp hβp hγp hαs hβs hγs p q hp hq hγeq hom hγv0 => ?_⟩
                have hγv : γ ∈ Inv cs v := ((proj_spec cs L'.toFinset v).2.2 γ).mp hγv0 |>.1
                have hsupp : ∀ (x : B →₀ ℝ), (∀ j, j ∉ L'.toFinset → x j = 0) →
                    ∀ j, j ∉ (s :: L').toFinset → x j = 0 := fun x hx j hj =>
                  hx j (fun h => hj (by simp [h]))
                have hom' : 0 < omega M (s :: L') α β := by
                  have hα0 := hαs s (by simpa using hs_not)
                  have hβ0 := hβs s (by simpa using hs_not)
                  simpa [omega, hα0, hβ0] using hom
                have hαv := hC α β γ hαp hβp hγp (hsupp α hαs) (hsupp β hβs) (hsupp γ hγs)
                  p q hp hq hγeq hom' hγv
                exact ((proj_spec cs L'.toFinset v).2.2 α).mpr ⟨hαv, hαs⟩
              have hv0_sort : Sortable cs L' v₀ := (ihn L'.length (by simp only [List.length_cons] at hn; omega) (cs.length v₀) L' v₀ le_rfl le_rfl hL').mpr hv0_C
              by_cases heq : v₀ = v
              · rwa [← heq]
              · exfalso
                let d := v₀⁻¹ * v
                have hd1 : d ≠ 1 := fun h => heq (inv_mul_eq_one.mp h)
                have hd_par : inParabolic cs (s :: L').toFinset d := by
                  rcases hv0_par with ⟨M₀, hM₀, hMeq₀⟩
                  have hv0_in : inParabolic cs (s :: L').toFinset v₀ :=
                    ⟨M₀, fun k hk => by simp [hM₀ k hk], hMeq₀⟩
                  exact inParabolic_mul cs _ (inParabolic_inv cs _ hv0_in) hpar
                rcases exists_leftDescent_of_ne_one cs hd1 with ⟨k, hdk⟩
                have hk_in : k ∈ (s :: L').toFinset := by
                  have hek : simpleRoot k ∈ Inv cs d :=
                    (leR_iff_Inv_subset cs (cs.simple k) d).mp ((simple_leR_iff cs k d).mpr hdk)
                      (by rw [Inv_simple, Finset.mem_singleton])
                  by_contra hnot
                  have h0 := Inv_subset_of_inParabolic cs (s :: L').toFinset hd_par hek k hnot
                  simp [simpleRoot] at h0
                have hnd_v0k : ¬ cs.IsRightDescent v₀ k := by
                  intro hrv
                  have h1 := (cs.isRightDescent_iff).mp hrv
                  have h2 := (isLeftD_iff_length_add cs d k).mp hdk
                  have hmul : v = (v₀ * cs.simple k) * (cs.simple k * d) := by
                    dsimp [d]; rw [mul_assoc, ← mul_assoc (cs.simple k), simple_mul_simple, one_mul, mul_inv_cancel_left]
                  have hle : cs.length v ≤ cs.length (v₀ * cs.simple k) + cs.length (cs.simple k * d) := by
                    conv_lhs => rw [hmul]
                    exact cs.length_mul_le _ _
                  dsimp [leR] at hv0_le
                  dsimp [d] at h2 hle
                  omega
                have hvk_pos : cs.geometricRepresentation v₀ (simpleRoot k) ∈ positiveRoots cs :=
                  ⟨repr_mem_roots cs v₀ (Glue.simpleRoot_mem_roots cs k),
                    nonneg_of_not_isRightDescent cs (cs.length v₀) v₀ le_rfl k hnd_v0k⟩
                have hvk_inv : cs.geometricRepresentation v₀ (simpleRoot k) ∈ Inv cs v := by
                  refine mem_Inv.mpr ⟨hvk_pos, ?_⟩
                  have hveq : v⁻¹ * v₀ = d⁻¹ := by dsimp [d]; group
                  rw [← Module.End.mul_apply, ← map_mul, hveq]
                  exact (mem_Inv.mp ((leR_iff_Inv_subset cs (cs.simple k) d).mp ((simple_leR_iff cs k d).mpr hdk)
                    (by rw [Inv_simple, Finset.mem_singleton]))).2
                have hks : k = s := by
                  by_contra hne
                  have hkL' : k ∈ L'.toFinset := by
                    simp only [List.toFinset_cons, Finset.mem_insert] at hk_in
                    exact hk_in.resolve_left hne
                  have hvk_supp : ∀ j, j ∉ L'.toFinset → (cs.geometricRepresentation v₀ (simpleRoot k)) j = 0 := by
                    intro j hj
                    rw [inParabolic_repr_outside cs L'.toFinset hv0_par (simpleRoot k) hj]
                    have hjk : j ≠ k := fun h => hj (by subst h; exact hkL')
                    simp [simpleRoot, Finsupp.single_eq_of_ne hjk]
                  have hvk_v0 : cs.geometricRepresentation v₀ (simpleRoot k) ∈ Inv cs v₀ :=
                    ((proj_spec cs L'.toFinset v).2.2 _).mpr ⟨hvk_inv, hvk_supp⟩
                  have hnn := (mem_Inv.mp hvk_v0).2
                  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hnn
                  exact hnn (isNonneg_single k)
                rw [hks] at hvk_inv
                exact not_mem_Inv_of_C_of_Sortable cs s L' hnd v hds hC v₀ hv0_sort hvk_inv
            refine ⟨hpar', hpar', fun α β γ hαp hβp hγp hαs hβs hγs p q hp hq hγeq hom hγv => ?_⟩
            have hα0 : α s = 0 := by
              have hγ0 : γ s = 0 := Inv_subset_of_inParabolic cs L'.toFinset hpar' hγv s (by simpa using hs_not)
              have hsum0 : p * α s + q * β s = 0 := by
                have := (Finsupp.ext_iff.mp hγeq s).symm
                simpa [hγ0] using this
              have h1 : 0 ≤ p * α s := mul_nonneg hp.le (hαp.2 s)
              have h2 : 0 ≤ q * β s := mul_nonneg hq.le (hβp.2 s)
              exact (mul_eq_zero.mp (by linarith)).resolve_left hp.ne'
            have hβ0 : β s = 0 := by
              have hγ0 : γ s = 0 := Inv_subset_of_inParabolic cs L'.toFinset hpar' hγv s (by simpa using hs_not)
              have hsum0 : p * α s + q * β s = 0 := by
                have := (Finsupp.ext_iff.mp hγeq s).symm
                simpa [hγ0] using this
              have h1 : 0 ≤ p * α s := mul_nonneg hp.le (hαp.2 s)
              have h2 : 0 ≤ q * β s := mul_nonneg hq.le (hβp.2 s)
              exact (mul_eq_zero.mp (by linarith)).resolve_left hq.ne'
            exact hC α β γ hαp hβp hγp (fun j hj => hαs j (fun h => hj (by simp [h])))
              (fun j hj => hβs j (fun h => hj (by simp [h]))) (fun j hj => hγs j (fun h => hj (by simp [h])))
              p q hp hq hγeq (by simpa [omega, hα0, hβ0] using hom) hγv

lemma sortable_iff_C {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L : List B) (hL : L.Nodup) (v : W) : Sortable cs L v ↔ C cs L v :=
  sortable_iff_C_aux cs L.length (cs.length v) L v le_rfl le_rfl hL

lemma proj_sortable {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L : List B) (hL : L.Nodup) (K' : Finset B) (v : W) (hv : Sortable cs L v) :
    Sortable cs (L.filter (· ∈ K')) (proj cs K' v) := by
  have hL' : (L.filter (· ∈ K')).Nodup := hL.filter _
  rw [sortable_iff_C cs (L.filter (· ∈ K')) hL']
  have hC := (sortable_iff_C cs L hL v).mp hv
  let p := proj cs K' v
  refine ⟨?_, ?_⟩
  · have hp_par : inParabolic cs K' p := (proj_spec cs K' v).2.1
    have hp_le : leR cs p v := (proj_spec cs K' v).1
    have hinv_sub : Inv cs p ⊆ Inv cs v := (leR_iff_Inv_subset cs p v).mp hp_le
    -- Actually proj cs K' v has Inv ⊆ Inv v ∩ Pos(K') ⊆ Pos(K' ∩ L.toFinset)!
    -- Wait: we know inParabolic cs L.toFinset v and inParabolic cs K' p; how to show inParabolic (K' ∩ L.toFinset) p?
    -- `proj cs (L.filter (· ∈ K')).toFinset p` = p! Because every β ∈ Inv p is supported in L.toFinset (from Inv p ⊆ Inv v and inParabolic L v) AND in K'!
    let K_int := (L.filter (· ∈ K')).toFinset
    have hK_int : ∀ j, j ∈ K_int ↔ j ∈ K' ∧ j ∈ L.toFinset := by
      intro j; simp [K_int, and_comm]
    let p' := proj cs K_int p
    have hp'_eq : p' = p := by
      apply FanSelS1Sub1.leR_antisymm cs (proj_spec cs K_int p).1
      rw [leR_iff_Inv_subset]
      intro β hβ
      refine ((proj_spec cs K_int p).2.2 β).mpr ⟨hβ, fun j hj => ?_⟩
      rw [hK_int, not_and_or] at hj
      rcases hj with hjK | hjL
      · exact ((proj_spec cs K' v).2.2 β).mp hβ |>.2 j hjK
      · exact Inv_subset_of_inParabolic cs L.toFinset hC.1 (hinv_sub hβ) j hjL
    change inParabolic cs K_int p
    rw [← hp'_eq]
    exact (proj_spec cs K_int p).2.1
  · intro α β γ hαp hβp hγp hαs hβs hγs r q hr hq hγeq hom hγp_inv
    have hγv : γ ∈ Inv cs v := ((proj_spec cs K' v).2.2 γ).mp hγp_inv |>.1
    have hsupp : ∀ (x : B →₀ ℝ), (∀ j, j ∉ (L.filter (· ∈ K')).toFinset → x j = 0) →
        ∀ j, j ∉ L.toFinset → x j = 0 := fun x hx j hj => hx j (by simp [hj])
    have hsuppK : ∀ (x : B →₀ ℝ), (∀ j, j ∉ (L.filter (· ∈ K')).toFinset → x j = 0) →
        ∀ j, j ∉ K' → x j = 0 := fun x hx j hj => hx j (by simp [hj])
    have hom' : 0 < omega M L α β := by
      rwa [← omega_filter M L K' (hsuppK α hαs) (hsuppK β hβs)]
    have hαv := hC.2 α β γ hαp hβp hγp (hsupp α hαs) (hsupp β hβs) (hsupp γ hγs)
      r q hr hq hγeq hom' hγv
    exact ((proj_spec cs K' v).2.2 α).mpr ⟨hαv, hsuppK α hαs⟩

lemma sortable_of_filter {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L : List B) (hL : L.Nodup) (K' : Finset B) (v : W)
    (hv : Sortable cs (L.filter (· ∈ K')) v) : Sortable cs L v := by
  have hL' : (L.filter (· ∈ K')).Nodup := hL.filter _
  have hC' := (sortable_iff_C cs _ hL' v).mp hv
  rw [sortable_iff_C cs L hL v]
  refine ⟨?_, ?_⟩
  · rcases hC'.1 with ⟨M_list, hM, rfl⟩
    refine ⟨M_list, fun k hk => ?_, rfl⟩
    have hmk := hM k hk
    simp only [List.mem_toFinset, List.mem_filter] at hmk ⊢
    exact hmk.1
  · intro α β γ hαp hβp hγp hαs hβs hγs p q hp hq hγeq hom hγv
    have hγ0 : ∀ j, j ∉ (L.filter (· ∈ K')).toFinset → γ j = 0 :=
      Inv_subset_of_inParabolic cs _ hC'.1 hγv
    have hα0 : ∀ j, j ∉ (L.filter (· ∈ K')).toFinset → α j = 0 := by
      intro j hj
      have hsum0 : p * α j + q * β j = 0 := by
        have := (Finsupp.ext_iff.mp hγeq j).symm
        simpa [hγ0 j hj] using this
      have h1 : 0 ≤ p * α j := mul_nonneg hp.le (hαp.2 j)
      have h2 : 0 ≤ q * β j := mul_nonneg hq.le (hβp.2 j)
      exact (mul_eq_zero.mp (by linarith)).resolve_left hp.ne'
    have hβ0 : ∀ j, j ∉ (L.filter (· ∈ K')).toFinset → β j = 0 := by
      intro j hj
      have hsum0 : p * α j + q * β j = 0 := by
        have := (Finsupp.ext_iff.mp hγeq j).symm
        simpa [hγ0 j hj] using this
      have h1 : 0 ≤ p * α j := mul_nonneg hp.le (hαp.2 j)
      have h2 : 0 ≤ q * β j := mul_nonneg hq.le (hβp.2 j)
      exact (mul_eq_zero.mp (by linarith)).resolve_left hq.ne'
    have hαK : ∀ j, j ∉ K' → α j = 0 := fun j hj => hα0 j (by simp [hj])
    have hβK : ∀ j, j ∉ K' → β j = 0 := fun j hj => hβ0 j (by simp [hj])
    have hom' : 0 < omega M (L.filter (· ∈ K')) α β := by
      rwa [omega_filter M L K' hαK hβK]
    exact hC'.2 α β γ hαp hβp hγp hα0 hβ0 hγ0 p q hp hq hγeq hom' hγv

noncomputable def meetR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u v : W) : W :=
  Classical.choose (meetR_exists cs u v)

lemma meetR_spec {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u v : W) :
    leR cs (meetR cs u v) u ∧ leR cs (meetR cs u v) v ∧
      ∀ x : W, leR cs x u → leR cs x v → leR cs x (meetR cs u v) :=
  Classical.choose_spec (meetR_exists cs u v)

lemma sortable_meetR_aux {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (n k : ℕ) (L : List B) (u v : W),
      L.length ≤ n → cs.length (meetR cs u v) ≤ k → L.Nodup →
      Sortable cs L u → Sortable cs L v → Sortable cs L (meetR cs u v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro k
    induction k using Nat.strong_induction_on with
    | h k ihk =>
      intro L u v hn hk hnd hu hv
      let m := meetR cs u v
      change Sortable cs L m
      cases L with
      | nil =>
        simp only [Sortable] at hu ⊢
        subst hu
        exact FanSelS1Sub1.leR_antisymm cs (meetR_spec cs 1 v).1
          ((leR_iff_Inv_subset cs 1 m).mpr (by rw [Inv_one]; exact Finset.empty_subset _))
      | cons s L' =>
        have hs_not : s ∉ L' := (List.nodup_cons.mp hnd).1
        have hL' : L'.Nodup := (List.nodup_cons.mp hnd).2
        by_cases hdm : isLeftD cs m s
        · have hsm : leR cs (cs.simple s) m := (simple_leR_iff cs s m).mpr hdm
          have hdu : isLeftD cs u s := (simple_leR_iff cs s u).mp (leR_trans cs hsm (meetR_spec cs u v).1)
          have hdv : isLeftD cs v s := (simple_leR_iff cs s v).mp (leR_trans cs hsm (meetR_spec cs u v).2.1)
          have hu' : Sortable cs (L' ++ [s]) (cs.simple s * u) := by simpa [Sortable, hdu] using hu
          have hv' : Sortable cs (L' ++ [s]) (cs.simple s * v) := by simpa [Sortable, hdv] using hv
          have hm_eq : meetR cs (cs.simple s * u) (cs.simple s * v) = cs.simple s * m := by
            let m' := meetR cs (cs.simple s * u) (cs.simple s * v)
            change m' = cs.simple s * m
            have hnd_su : ¬ isLeftD cs (cs.simple s * u) s := by
              rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
              have := (isLeftD_iff_length_add cs u s).mp hdu; omega
            have hnd_m' : ¬ isLeftD cs m' s := fun hd =>
              hnd_su ((simple_leR_iff cs s (cs.simple s * u)).mp
                (leR_trans cs ((simple_leR_iff cs s m').mpr hd) (meetR_spec cs (cs.simple s * u) (cs.simple s * v)).1))
            have hsm_ds : isLeftD cs (cs.simple s * m') s := by
              rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
              have := not_isLeftD_iff_length cs m' s hnd_m'
              have hle := cs.length_mul_le (cs.simple s) m'
              rw [cs.length_simple] at hle; omega
            have hm'1 : leR cs (cs.simple s * m') u :=
              (leR_simple_mul_iff cs s hsm_ds hdu).mp (by
                simpa [← mul_assoc, simple_mul_simple] using (meetR_spec cs (cs.simple s * u) (cs.simple s * v)).1)
            have hm'2 : leR cs (cs.simple s * m') v :=
              (leR_simple_mul_iff cs s hsm_ds hdv).mp (by
                simpa [← mul_assoc, simple_mul_simple] using (meetR_spec cs (cs.simple s * u) (cs.simple s * v)).2.1)
            have h1 : leR cs (cs.simple s * m') m := (meetR_spec cs u v).2.2 _ hm'1 hm'2
            have h1' : leR cs m' (cs.simple s * m) := by
              simpa [← mul_assoc, simple_mul_simple] using (leR_simple_mul_iff cs s hsm_ds hdm).mpr h1
            have h2u : leR cs (cs.simple s * m) (cs.simple s * u) :=
              (leR_simple_mul_iff cs s hdm hdu).mpr (meetR_spec cs u v).1
            have h2v : leR cs (cs.simple s * m) (cs.simple s * v) :=
              (leR_simple_mul_iff cs s hdm hdv).mpr (meetR_spec cs u v).2.1
            have h2' : leR cs (cs.simple s * m) m' :=
              (meetR_spec cs (cs.simple s * u) (cs.simple s * v)).2.2 _ h2u h2v
            exact FanSelS1Sub1.leR_antisymm cs h1' h2'
          have hlt : cs.length (meetR cs (cs.simple s * u) (cs.simple s * v)) < k := by
            rw [hm_eq]
            have := (isLeftD_iff_length_add cs m s).mp hdm
            dsimp [m] at this ⊢
            omega
          have hnd_rot : (L' ++ [s]).Nodup := hL'.append (List.nodup_singleton s) (by simpa using hs_not)
          have hres := ihk _ hlt (L' ++ [s]) (cs.simple s * u) (cs.simple s * v) (by simpa using hn) le_rfl hnd_rot hu' hv'
          rw [hm_eq] at hres
          simpa [Sortable, hdm] using hres
        · have hnot_both : ¬ isLeftD cs u s ∨ ¬ isLeftD cs v s := by
            by_contra hboth
            push Not at hboth
            have hsm : leR cs (cs.simple s) m :=
              (meetR_spec cs u v).2.2 _ ((simple_leR_iff cs s u).mpr hboth.1) ((simple_leR_iff cs s v).mpr hboth.2)
            exact hdm ((simple_leR_iff cs s m).mp hsm)
          have hm_par : inParabolic cs L'.toFinset m := by
            have hm_le_L' : ∀ w : W, leR cs m w → Sortable cs (s :: L') w → ¬ isLeftD cs w s →
                inParabolic cs L'.toFinset m := by
              intro w hmw hw hwns
              have hw' : inParabolic cs L'.toFinset w ∧ Sortable cs L' w := by simpa [Sortable, hwns] using hw
              let pm := proj cs L'.toFinset m
              have hpm_eq : pm = m := by
                apply FanSelS1Sub1.leR_antisymm cs (proj_spec cs L'.toFinset m).1
                rw [leR_iff_Inv_subset]
                intro β hβ
                refine ((proj_spec cs L'.toFinset m).2.2 β).mpr ⟨hβ, ?_⟩
                have hβw : β ∈ Inv cs w := (leR_iff_Inv_subset cs m w).mp hmw hβ
                exact Inv_subset_of_inParabolic cs L'.toFinset hw'.1 hβw
              rw [← hpm_eq]
              exact (proj_spec cs L'.toFinset m).2.1
            rcases hnot_both with hnu | hnv
            · exact hm_le_L' u (meetR_spec cs u v).1 hu hnu
            · exact hm_le_L' v (meetR_spec cs u v).2.1 hv hnv
          have hfil : (s :: L').filter (· ∈ L'.toFinset) = L' := by
            rw [List.filter_cons_of_neg (by simpa using hs_not)]
            rw [List.filter_eq_self]
            intro a ha; simp [ha]
          have hpu : Sortable cs L' (proj cs L'.toFinset u) := by
            have hp := proj_sortable cs (s :: L') hnd L'.toFinset u hu
            rwa [hfil] at hp
          have hpv : Sortable cs L' (proj cs L'.toFinset v) := by
            have hp := proj_sortable cs (s :: L') hnd L'.toFinset v hv
            rwa [hfil] at hp
          have hm_eq : meetR cs (proj cs L'.toFinset u) (proj cs L'.toFinset v) = m := by
            let m' := meetR cs (proj cs L'.toFinset u) (proj cs L'.toFinset v)
            change m' = m
            have hm'_u : leR cs m' u := leR_trans cs (meetR_spec cs _ _).1 (proj_spec cs L'.toFinset u).1
            have hm'_v : leR cs m' v := leR_trans cs (meetR_spec cs _ _).2.1 (proj_spec cs L'.toFinset v).1
            have h1 : leR cs m' m := (meetR_spec cs u v).2.2 _ hm'_u hm'_v
            have hm_pu : leR cs m (proj cs L'.toFinset u) := by
              rw [leR_iff_Inv_subset]
              intro β hβ
              exact ((proj_spec cs L'.toFinset u).2.2 β).mpr
                ⟨(leR_iff_Inv_subset cs m u).mp (meetR_spec cs u v).1 hβ,
                  Inv_subset_of_inParabolic cs L'.toFinset hm_par hβ⟩
            have hm_pv : leR cs m (proj cs L'.toFinset v) := by
              rw [leR_iff_Inv_subset]
              intro β hβ
              exact ((proj_spec cs L'.toFinset v).2.2 β).mpr
                ⟨(leR_iff_Inv_subset cs m v).mp (meetR_spec cs u v).2.1 hβ,
                  Inv_subset_of_inParabolic cs L'.toFinset hm_par hβ⟩
            have h2 : leR cs m m' := (meetR_spec cs _ _).2.2 _ hm_pu hm_pv
            exact FanSelS1Sub1.leR_antisymm cs h1 h2
          have hres := ihn L'.length (by simp only [List.length_cons] at hn; omega) (cs.length (meetR cs _ _)) L'
            (proj cs L'.toFinset u) (proj cs L'.toFinset v) le_rfl le_rfl hL' hpu hpv
          rw [hm_eq] at hres
          simpa [Sortable, hdm] using ⟨hm_par, hres⟩

lemma sortable_meetR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L : List B) (hL : L.Nodup) (u v : W) (hu : Sortable cs L u) (hv : Sortable cs L v) :
    Sortable cs L (meetR cs u v) :=
  sortable_meetR_aux cs L.length (cs.length (meetR cs u v)) L u v le_rfl le_rfl hL hu hv

lemma sortable_joinR_initial_not_leftD {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (a b : B) (L₁ : List B) (hnd : (a :: b :: L₁).Nodup)
    (x : W) (hx : Sortable cs (b :: L₁) x) (hnb : ¬ isLeftD cs x b)
    (ih : Sortable cs (a :: L₁) (joinR cs (cs.simple a) x)) :
    Sortable cs (a :: b :: L₁) (joinR cs (cs.simple a) x) := by
  let y := joinR cs (cs.simple a) x
  have hda : isLeftD cs y a := (simple_leR_iff cs a y).mp (joinR_spec cs (cs.simple a) x).1
  have hy_sub : Sortable cs (L₁ ++ [a]) (cs.simple a * y) := by
    dsimp [y] at hda ⊢
    simpa [Sortable, hda] using ih
  have hy_par : inParabolic cs (a :: L₁).toFinset y := inParabolic_of_sortable' cs ih
  have hb_not : b ∉ (a :: L₁).toFinset := by
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hab : a ≠ b := fun h => hnd.1 (by simp [h])
    simp [hab.symm, hnd.2.1]
  have hy_say_par : inParabolic cs (L₁ ++ [a]).toFinset (cs.simple a * y) := by
    have hto : (L₁ ++ [a]).toFinset = (a :: L₁).toFinset := by ext k; simp [or_comm]
    rw [hto]
    exact inParabolic_mul cs _ (inParabolic_simple cs (by simp)) hy_par
  have hnd_b : ¬ isLeftD cs (cs.simple a * y) b := by
    intro hdb
    have heb : simpleRoot b ∈ Inv cs (cs.simple a * y) :=
      (leR_iff_Inv_subset cs (cs.simple b) _).mp ((simple_leR_iff cs b _).mpr hdb)
        (by rw [Inv_simple, Finset.mem_singleton])
    have hto : (L₁ ++ [a]).toFinset = (a :: L₁).toFinset := by ext k; simp [or_comm]
    have hb_in : b ∉ (L₁ ++ [a]).toFinset := by rwa [hto]
    have h0 := Inv_subset_of_inParabolic cs _ hy_say_par heb b hb_in
    simp [simpleRoot] at h0
  have hy_say_par' : inParabolic cs (insert a L₁.toFinset) (cs.simple a * y) := by
    simpa using hy_say_par
  change Sortable cs (a :: b :: L₁) y
  simpa [Sortable, hda, hnd_b] using ⟨hy_say_par', hy_sub⟩

lemma repr_simple_eq_self_of_M_eq_two {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {a b : B} (hm : M.M a b = 2) :
    cs.geometricRepresentation (cs.simple b) (simpleRoot a) = simpleRoot a := by
  have hg : M.geometricForm (simpleRoot b) (simpleRoot a) = 0 := by
    rw [Glue.geometricForm_comm, geometricForm_eq_zero_of_M_eq_two hm]
  rw [repr_simple_apply, hg]
  simp

lemma simple_comm_of_M_eq_two {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {a b : B} (hm : M.M a b = 2) :
    cs.simple a * cs.simple b = cs.simple b * cs.simple a := by
  have hsq : (cs.simple a * cs.simple b) ^ 2 = 1 := by
    rw [← hm]; exact cs.simple_mul_simple_pow a b
  have h1 : (cs.simple a * cs.simple b) * (cs.simple a * cs.simple b) = 1 := by
    simpa [pow_two] using hsq
  have hinv : cs.simple a * cs.simple b = (cs.simple a * cs.simple b)⁻¹ :=
    eq_inv_of_mul_eq_one_left h1
  rwa [mul_inv_rev, simple_inv, simple_inv] at hinv

lemma not_isLeftD_joinR_of_M_eq_two {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {a b : B} (hab : a ≠ b) (hm : M.M a b = 2)
    {x' : W} (hnb : ¬ isLeftD cs x' b) :
    ¬ isLeftD cs (joinR cs (cs.simple a) x') b := by
  rcases longest_exists cs with ⟨w₀, hw₀⟩
  have hw₀_pos : ∀ β ∈ positiveRoots cs, β ∈ Inv cs w₀ := by
    intro β hβ
    have hdes : ∀ i ∈ (Finset.univ : Finset B), isLeftD cs w₀ i :=
      fun i _ => (simple_leR_iff cs i w₀).mp (hw₀ (cs.simple i))
    exact Inv_le_of_leftDescents cs Finset.univ hdes hβ (fun j hj => (hj (Finset.mem_univ j)).elim)
  have hdb_w0 : isLeftD cs w₀ b := (simple_leR_iff cs b w₀).mp (hw₀ (cs.simple b))
  let d := cs.simple b * w₀
  have hnd_d : ¬ isLeftD cs d b := by
    intro hdb
    rw [isLeftD_iff_length_add] at hdb hdb_w0
    dsimp [d] at hdb
    rw [← mul_assoc, simple_mul_simple, one_mul] at hdb
    omega
  have hsa_d : leR cs (cs.simple a) d := by
    rw [leR_iff_Inv_subset, Inv_simple, Finset.singleton_subset_iff]
    have ha_ne : simpleRoot a ≠ simpleRoot b := fun h => by
      have := Finsupp.ext_iff.mp h a
      simp [simpleRoot, Finsupp.single_eq_of_ne hab] at this
    refine (mem_Inv_simple_mul_iff cs hdb_w0 (simpleRoot a)).mpr
      ⟨⟨Glue.simpleRoot_mem_roots cs a, isNonneg_single a⟩, ha_ne, ?_⟩
    rw [repr_simple_eq_self_of_M_eq_two cs hm]
    exact hw₀_pos _ ⟨Glue.simpleRoot_mem_roots cs a, isNonneg_single a⟩
  have hx'_d : leR cs x' d := by
    rw [leR_iff_Inv_subset]
    intro β hβ
    have hβp := (mem_Inv.mp hβ).1
    have hne : β ≠ simpleRoot b := by
      intro rfl
      exact hnb ((simple_leR_iff cs b x').mp ((leR_iff_Inv_subset cs (cs.simple b) x').mpr
        (by rw [Inv_simple, Finset.singleton_subset_iff]; exact hβ)))
    exact (mem_Inv_simple_mul_iff cs hdb_w0 β).mpr
      ⟨hβp, hne, hw₀_pos _ (simple_apply_posRoot_of_ne cs hβp hne).1⟩
  have hj_d : leR cs (joinR cs (cs.simple a) x') d :=
    (joinR_spec cs (cs.simple a) x').2.2 d hsa_d hx'_d
  intro hjb
  exact hnd_d ((simple_leR_iff cs b d).mp (leR_trans cs ((simple_leR_iff cs b _).mpr hjb) hj_d))

lemma sortable_joinR_initial_comm {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (a b : B) (L₁ : List B) (hnd : (a :: b :: L₁).Nodup)
    (hm : M.M a b = 2)
    (x : W) (hdb : isLeftD cs x b)
    (ih : Sortable cs (a :: L₁ ++ [b]) (joinR cs (cs.simple a) (cs.simple b * x))) :
    Sortable cs (a :: b :: L₁) (joinR cs (cs.simple a) x) := by
  have hab : a ≠ b := by
    rw [List.nodup_cons] at hnd
    exact fun h => hnd.1 (by simp [h])
  let x' := cs.simple b * x
  have hnb_x' : ¬ isLeftD cs x' b := by
    intro h
    rw [isLeftD_iff_length_add] at h hdb
    dsimp [x'] at h
    rw [← mul_assoc, simple_mul_simple, one_mul] at h
    omega
  let y' := joinR cs (cs.simple a) x'
  have hnb_y' : ¬ isLeftD cs y' b := not_isLeftD_joinR_of_M_eq_two cs hab hm hnb_x'
  have hda_y' : isLeftD cs y' a := (simple_leR_iff cs a y').mp (joinR_spec cs (cs.simple a) x').1
  have hdb_sy' : isLeftD cs (cs.simple b * y') b := by
    rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
    have := not_isLeftD_iff_length cs y' b hnb_y'
    have hle := cs.length_mul_le (cs.simple b) y'
    rw [cs.length_simple] at hle
    omega
  have ha_ne : simpleRoot a ≠ simpleRoot b := fun h => by
    have := Finsupp.ext_iff.mp h a
    simp [simpleRoot, Finsupp.single_eq_of_ne hab] at this
  have hy_eq : joinR cs (cs.simple a) x = cs.simple b * y' := by
    apply FanSelS1Sub1.leR_antisymm cs
    · refine (joinR_spec cs (cs.simple a) x).2.2 (cs.simple b * y') ?_ ?_
      · rw [leR_iff_Inv_subset, Inv_simple, Finset.singleton_subset_iff]
        refine (mem_Inv_simple_mul_of_not_leftD cs hnb_y' (simpleRoot a)).mpr (Or.inr
          ⟨⟨Glue.simpleRoot_mem_roots cs a, isNonneg_single a⟩, ha_ne, ?_⟩)
        rw [repr_simple_eq_self_of_M_eq_two cs hm]
        exact (leR_iff_Inv_subset cs (cs.simple a) y').mp (joinR_spec cs (cs.simple a) x').1
          (by rw [Inv_simple, Finset.mem_singleton])
      · refine (leR_simple_mul_iff cs b hdb hdb_sy').mp ?_
        simpa [← mul_assoc, simple_mul_simple] using (joinR_spec cs (cs.simple a) x').2.1
    · have hdz : isLeftD cs (joinR cs (cs.simple a) x) b :=
        (simple_leR_iff cs b _).mp (leR_trans cs ((simple_leR_iff cs b x).mpr hdb)
          (joinR_spec cs (cs.simple a) x).2.1)
      refine (leR_simple_mul_iff cs b hdb_sy' hdz).mp ?_
      rw [← mul_assoc, simple_mul_simple, one_mul]
      have hnd_z : ¬ isLeftD cs (cs.simple b * joinR cs (cs.simple a) x) b := by
        intro hmem
        rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul] at hmem
        have := (isLeftD_iff_length_add cs (joinR cs (cs.simple a) x) b).mp hdz
        omega
      refine (joinR_spec cs (cs.simple a) x').2.2 (cs.simple b * joinR cs (cs.simple a) x) ?_ ?_
      · rw [leR_iff_Inv_subset, Inv_simple, Finset.singleton_subset_iff]
        have hinv_a := (leR_iff_Inv_subset cs (cs.simple a) _).mp (joinR_spec cs (cs.simple a) x).1
          (by rw [Inv_simple, Finset.mem_singleton])
        have heq_jz : joinR cs (cs.simple a) x = cs.simple b * (cs.simple b * joinR cs (cs.simple a) x) := by
          rw [← mul_assoc, simple_mul_simple, one_mul]
        rw [heq_jz] at hinv_a
        have hres := ((mem_Inv_simple_mul_of_not_leftD cs hnd_z (simpleRoot a)).mp hinv_a).resolve_left ha_ne
        have hres2 := hres.2.2
        rwa [repr_simple_eq_self_of_M_eq_two cs hm] at hres2
      · exact (leR_simple_mul_iff cs b hdb hdz).mpr (joinR_spec cs (cs.simple a) x).2.1
  rw [hy_eq]
  have hda_sy' : isLeftD cs (cs.simple b * y') a := by
    rw [← hy_eq]
    exact (simple_leR_iff cs a _).mp (joinR_spec cs (cs.simple a) x).1
  have hm_ba : M.M b a = 2 := by rw [M.symmetric, hm]
  have hnb_say' : ¬ isLeftD cs (cs.simple a * y') b := by
    intro hmem
    have heb : simpleRoot b ∈ Inv cs (cs.simple a * y') :=
      (leR_iff_Inv_subset cs (cs.simple b) _).mp ((simple_leR_iff cs b _).mpr hmem)
        (by rw [Inv_simple, Finset.mem_singleton])
    have heq_y' : y' = cs.simple a * (cs.simple a * y') := by
      rw [← mul_assoc, simple_mul_simple, one_mul]
    have hnd_say'_a : ¬ isLeftD cs (cs.simple a * y') a := by
      intro hmem2
      rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul] at hmem2
      have := (isLeftD_iff_length_add cs y' a).mp hda_y'
      omega
    have heb_y' : simpleRoot b ∈ Inv cs y' := by
      rw [heq_y']
      refine (mem_Inv_simple_mul_of_not_leftD cs hnd_say'_a (simpleRoot b)).mpr (Or.inr
        ⟨⟨Glue.simpleRoot_mem_roots cs b, isNonneg_single b⟩, ha_ne.symm, ?_⟩)
      rwa [repr_simple_eq_self_of_M_eq_two cs hm_ba]
    exact hnb_y' ((simple_leR_iff cs b y').mp ((leR_iff_Inv_subset cs (cs.simple b) y').mpr
      (by rw [Inv_simple]; exact Finset.singleton_subset_iff.mpr heb_y')))
  have hdb_bsay' : isLeftD cs (cs.simple b * (cs.simple a * y')) b := by
    rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
    have := not_isLeftD_iff_length cs (cs.simple a * y') b hnb_say'
    have hle := cs.length_mul_le (cs.simple b) (cs.simple a * y')
    rw [cs.length_simple] at hle
    omega
  have hsort_ba : Sortable cs ((L₁ ++ [b]) ++ [a]) (cs.simple a * y') := by
    have ih' : Sortable cs (a :: (L₁ ++ [b])) y' := ih
    rw [Sortable] at ih'
    simpa [hda_y'] using ih'
  have hL₁ : L₁.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have ha_not : a ∉ L₁ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have hb_not : b ∉ L₁ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hnd_ab : (L₁ ++ [a, b]).Nodup := by
    rw [show L₁ ++ [a, b] = (L₁ ++ [a]) ++ [b] by simp]
    exact (hL₁.append (List.nodup_singleton a) (by simpa using ha_not)).append
      (List.nodup_singleton b) (by simp [hab.symm, hb_not])
  have hnd_ba : (L₁ ++ [b, a]).Nodup := by
    rw [show L₁ ++ [b, a] = (L₁ ++ [b]) ++ [a] by simp]
    exact (hL₁.append (List.nodup_singleton b) (by simpa using hb_not)).append
      (List.nodup_singleton a) (by simp [hab, ha_not])
  have hsort_ab : Sortable cs (L₁ ++ [a, b]) (cs.simple a * y') := by
    have hC_ba := (sortable_iff_C cs (L₁ ++ [b, a]) hnd_ba (cs.simple a * y')).mp
      (by simpa [List.append_assoc] using hsort_ba)
    rw [sortable_iff_C cs (L₁ ++ [a, b]) hnd_ab]
    have hto : (L₁ ++ [a, b]).toFinset = (L₁ ++ [b, a]).toFinset := by ext k; simp; tauto
    refine ⟨by rw [hto]; exact hC_ba.1, fun α β γ hαp hβp hγp hαs hβs hγs p q hp hq hγeq hom hγv => ?_⟩
    rw [omega_swap_end M L₁ a b hm] at hom
    exact hC_ba.2 α β γ hαp hβp hγp (fun j hj => hαs j (by rwa [hto]))
      (fun j hj => hβs j (by rwa [hto])) (fun j hj => hγs j (by rwa [hto]))
      p q hp hq hγeq hom hγv
  have hcomm := simple_comm_of_M_eq_two cs hm
  have hswap_w : cs.simple b * (cs.simple a * (cs.simple b * y')) = cs.simple a * y' := by
    calc cs.simple b * (cs.simple a * (cs.simple b * y'))
        = cs.simple b * ((cs.simple a * cs.simple b) * y') := by rw [mul_assoc (cs.simple a)]
      _ = cs.simple b * ((cs.simple b * cs.simple a) * y') := by rw [hcomm]
      _ = (cs.simple b * cs.simple b) * (cs.simple a * y') := by simp only [mul_assoc]
      _ = cs.simple a * y' := by rw [simple_mul_simple, one_mul]
  have hgoal_sub : Sortable cs ((L₁ ++ [a]) ++ [b]) (cs.simple b * (cs.simple a * (cs.simple b * y'))) := by
    rw [hswap_w, List.append_assoc]
    exact hsort_ab
  have hdb_ab : isLeftD cs (cs.simple a * (cs.simple b * y')) b := by
    rw [← mul_assoc, hcomm, mul_assoc]
    exact hdb_bsay'
  have hstep1 : Sortable cs (b :: (L₁ ++ [a])) (cs.simple a * (cs.simple b * y')) := by
    rw [Sortable]
    simpa [hdb_ab] using hgoal_sub
  rw [Sortable]
  simpa [hda_sy'] using hstep1

section
variable {B W : Type} [Group W] {M : CoxeterMatrix B}
  [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)

private lemma inv_refl (w : W) : leR cs w w :=
  (leR_iff_Inv_subset cs _ _).2 Finset.Subset.rfl

private lemma root_des (w : W) (s : B) :
    simpleRoot s ∈ Inv cs w ↔ isLeftD cs w s := by
  rw [← simple_leR_iff, leR_iff_Inv_subset, Inv_simple, Finset.singleton_subset_iff]

private lemma flip_des (w : W) (s : B) :
    isLeftD cs (cs.simple s * w) s ↔ ¬isLeftD cs w s := by
  simp only [isLeftD, cs.isRightDescent_inv_iff]
  exact (cs.isLeftDescent_iff_not_isLeftDescent_mul).not_left.symm

private lemma unflip (s : B) (w : W) : cs.simple s * (cs.simple s * w) = w := by
  rw [← mul_assoc, simple_mul_simple, one_mul]

private lemma des_up {u w : W} {s : B} (hu : isLeftD cs u s) (h : leR cs u w) :
    isLeftD cs w s :=
  (simple_leR_iff cs _ _).mp (leR_trans cs ((simple_leR_iff cs _ _).mpr hu) h)

private lemma len_mono {u w : W} (hu : leR cs u w) : cs.length u ≤ cs.length w := by
  dsimp [leR] at hu
  omega

private lemma mul_lift {s : B} {u w : W} (hw : isLeftD cs w s)
    (h : leR cs u (cs.simple s * w)) :
    leR cs (cs.simple s * u) w ∧ isLeftD cs (cs.simple s * u) s := by
  have hn : ¬isLeftD cs u s := fun hd => (flip_des cs w s).mp (des_up cs hd h) hw
  have hd := (flip_des cs u s).2 hn
  exact ⟨(leR_simple_mul_iff cs s hd hw).mp (by rwa [unflip]), hd⟩

private lemma rot_nd {s : B} {L : List B} (h : (s :: L).Nodup) : (L ++ [s]).Nodup :=
  (List.nodup_cons.mp h).2.append (List.nodup_singleton s) (by simpa using (List.nodup_cons.mp h).1)

noncomputable def down : List B → W → W
  | [], _ => 1
  | s :: L, w => by
    classical
    exact if h : isLeftD cs w s then cs.simple s * down (L ++ [s]) (cs.simple s * w)
      else down L w
termination_by L w => (L.length, cs.length w)
decreasing_by
  · rw [show (L ++ [s]).length = (s :: L).length by simp]
    apply Prod.Lex.right
    have hh := cs.isLeftDescent_iff.mp (cs.isRightDescent_inv_iff.mp h)
    omega
  · exact Prod.Lex.left _ _ (by simp)

private lemma down_spec (L : List B) (w : W) :
    leR cs (down cs L w) w ∧ Sortable cs L (down cs L w) := by
  classical
  fun_induction down cs L w with
  | case1 w =>
    rw [Sortable]
    exact ⟨by rw [leR_iff_Inv_subset, Inv_one]; exact Finset.empty_subset _, rfl⟩
  | case2 s L w hd ih =>
    obtain ⟨hl, hd'⟩ := mul_lift cs hd ih.1
    refine ⟨hl, ?_⟩
    rw [Sortable, dif_pos hd', unflip]
    exact ih.2
  | case3 s L w hn ih =>
    have hn' : ¬isLeftD cs (down cs L w) s := fun h => hn (des_up cs h ih.1)
    rw [Sortable, dif_neg hn']
    exact ⟨ih.1, inParabolic_of_sortable' cs ih.2, ih.2⟩

private lemma fix_orthogonal (v : W) (d : B →₀ ℝ)
    (hh : ∀ β ∈ Inv cs v, M.geometricForm d β = 0) :
    cs.geometricRepresentation v⁻¹ d = d := by
  induction hlen : cs.length v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases he : v = 1
    · simp [he]
    obtain ⟨t, ht⟩ := exists_leftDescent_of_ne_one cs he
    have h0 := hh _ ((root_des cs _ _).2 ht)
    have hfix : cs.geometricRepresentation (cs.simple t) d = d := by
      rw [repr_simple_apply, Glue.geometricForm_comm, h0]; simp
    have hlen' := (isLeftD_iff_length_add cs _ _).mp ht
    have hres := ih (cs.length (cs.simple t * v)) (by omega) (cs.simple t * v) (fun β hβ => by
      have g := hh _ ((mem_Inv_simple_mul_iff cs ht β).mp hβ).2.2
      rwa [F59.BaseApi.bh_form_sigma_right, simple_inv, hfix] at g) rfl
    simpa [mul_inv_rev, simple_inv, map_mul, Module.End.mul_apply, hfix] using hres

private def Supported (L : List B) (d : B →₀ ℝ) := ∀ j, j ∉ L.toFinset → d j = 0

private lemma rot_set (s : B) (L : List B) : (L ++ [s]).toFinset = (s :: L).toFinset := by
  ext j; simp [or_comm]

private lemma refl_twice (s : B) (v : B →₀ ℝ) :
    cs.geometricRepresentation (cs.simple s) (cs.geometricRepresentation (cs.simple s) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply]

private lemma supp_shift {s : B} {L : List B} {d : B →₀ ℝ} :
    Supported (L ++ [s]) (cs.geometricRepresentation (cs.simple s) d) ↔ Supported (s :: L) d := by
  unfold Supported
  rw [rot_set]
  constructor <;> intro h j hj
  · simpa only [repr_simple_apply_ne cs (show j ≠ s from fun he => hj (by simp [he]))] using h j hj
  · rw [repr_simple_apply_ne cs (show j ≠ s from fun he => hj (by simp [he]))]
    exact h j hj

private lemma init_orth {s : B} {L : List B} (hs : s ∉ L) {β : B →₀ ℝ}
    (hp : β ∈ positiveRoots cs) (hb : Supported L β)
    (hom : omega M (s :: L) (simpleRoot s) β ≤ 0) : M.geometricForm (simpleRoot s) β = 0 := by
  have hzs : ∀ k ∈ L.toFinset, (simpleRoot s : B →₀ ℝ) k = 0 := by
    intro k hk
    have hks : k ≠ s := fun he => hs (he ▸ List.mem_toFinset.mp hk)
    simp [simpleRoot, Finsupp.single_eq_of_ne hks]
  have hb0 := hb s (by simpa using hs)
  rw [omega, omega_zero_left M _ _ _ hzs, hb0] at hom
  simp only [simpleRoot, Finsupp.single_eq_same, zero_add, one_mul, zero_mul, sub_zero] at hom
  rw [geometricForm_simpleRoot_eq_sum s L.toFinset β hb]
  simp only [mul_neg, Finset.sum_neg_distrib] at hom
  have hle : (∑ k ∈ L.toFinset, β k * M.geometricForm (simpleRoot s) (simpleRoot k)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    exact mul_nonpos_of_nonneg_of_nonpos (hp.2 k) (geometricForm_simpleRoot_nonpos_of_ne
      (fun he => hs (he ▸ List.mem_toFinset.mp hk)))
  change -(∑ k ∈ L.toFinset, β k * M.geometricForm (simpleRoot s) (simpleRoot k)) ≤ 0 at hom
  linarith

private lemma wall_of_down_ne (L : List B) (hL : L.Nodup) (w y : W) (d : B →₀ ℝ)
    (hdy : d ∈ Inv cs y) (hdw : d ∉ Inv cs w)
    (he : ∀ β, β ≠ d → (β ∈ Inv cs w ↔ β ∈ Inv cs y))
    (hne : down cs L w ≠ down cs L y)
    (hom : Supported L d → ∀ β ∈ Inv cs (down cs L w), omega M L d β ≤ 0) :
    Supported L d ∧ ∃ k, cs.geometricRepresentation (down cs L w)⁻¹ d = simpleRoot k := by
  classical
  cases L with
  | nil => exact False.elim (hne (by rw [down, down]))
  | cons s L =>
    have hsub : leR cs w y := (leR_iff_Inv_subset cs _ _).mpr (by
      intro β hβ
      by_cases heq : β = d
      · exact heq ▸ hdy
      · exact (he _ heq).1 hβ)
    by_cases hw : isLeftD cs w s
    · have hy := des_up cs hw hsub
      have hdne : d ≠ simpleRoot s := fun h => hdw (h ▸ (root_des cs w s).2 hw)
      let d' := cs.geometricRepresentation (cs.simple s) d
      have hp := (mem_Inv.mp hdy).1
      have hw' := (mem_Inv_simple_mul_iff' cs hw hp hdne)
      have hy' := (mem_Inv_simple_mul_iff' cs hy hp hdne)
      rw [down, dif_pos hw, down, dif_pos hy] at hne
      have hu := (down_spec cs (L ++ [s]) (cs.simple s * w)).1
      have hd_u := (mul_lift cs hw hu).2
      have hrec := wall_of_down_ne (L ++ [s]) (rot_nd hL) (cs.simple s * w) (cs.simple s * y) d'
        (hy'.2 hdy) (fun h => hdw (hw'.1 h)) (fun β hb => by
          rw [mem_Inv_simple_mul_iff cs hw, mem_Inv_simple_mul_iff cs hy]
          apply and_congr_right; intro _
          apply and_congr_right; intro _
          apply he
          intro eq
          apply hb
          dsimp [d']
          rw [← eq, refl_twice]) (fun h => hne (congrArg _ h)) (fun hd' β hβ => by
            let b := cs.geometricRepresentation (cs.simple s) β
            have hbpos := (mem_Inv.mp hβ).1
            have hbne : β ≠ simpleRoot s := by
              intro eq
              have hbad := des_up cs ((root_des cs _ _).1 (eq ▸ hβ)) hu
              exact (flip_des cs w s).mp hbad hw
            have hbs : b ∈ Inv cs (cs.simple s * down cs (L ++ [s]) (cs.simple s * w)) := by
              apply ((mem_Inv_simple_mul_iff cs hd_u β).mp ?_).2.2
              rwa [unflip]
            have hbmem : b ∈ Inv cs (down cs (s :: L) w) := by rwa [down, dif_pos hw]
            have hbSupp := Inv_subset_of_inParabolic cs _ (inParabolic_of_sortable' cs
              (down_spec cs (s :: L) w).2) hbmem
            have hdSupp := (supp_shift cs).1 hd'
            have h := hom hdSupp b (by rwa [down, dif_pos hw])
            have hs := omega_shift cs s L hL d b hdSupp hbSupp
            dsimp [b] at hs
            rw [refl_twice] at hs
            simpa only [d', hs] using h)
      refine ⟨(supp_shift cs).1 hrec.1, ?_⟩
      rw [down, dif_pos hw, mul_inv_rev, simple_inv, map_mul, Module.End.mul_apply]
      exact hrec.2
    · by_cases hy : isLeftD cs y s
      · have hd : simpleRoot s = d := by
          by_contra hn
          exact hw ((root_des cs _ _).1 ((he _ hn).2 ((root_des cs _ _).2 hy)))
        subst d
        have hsupp : Supported (s :: L) (simpleRoot s : B →₀ ℝ) := by
          intro j hj
          have hjs : j ≠ s := fun h => hj (by simp [h])
          simp [simpleRoot, Finsupp.single_eq_of_ne hjs]
        refine ⟨hsupp, s, ?_⟩
        rw [down, dif_neg hw]
        apply fix_orthogonal
        intro β hβ
        have hβs := Inv_subset_of_inParabolic cs _ (inParabolic_of_sortable' cs (down_spec cs L w).2) hβ
        exact init_orth cs (List.nodup_cons.mp hL).1 (mem_Inv.mp hβ).1 hβs
          (hom hsupp _ (by rwa [down, dif_neg hw]))
      · rw [down, dif_neg hw, down, dif_neg hy] at hne
        have hsnot : s ∉ L.toFinset := by simpa using (List.nodup_cons.mp hL).1
        have extendS : Supported L d → Supported (s :: L) d :=
          fun h j hj => h j (fun hmem => hj (by simp [hmem]))
        have hrec := wall_of_down_ne L (List.nodup_cons.mp hL).2 w y d hdy hdw he hne
          (fun hd β hβ => by
            have hβs := Inv_subset_of_inParabolic cs _ (inParabolic_of_sortable' cs (down_spec cs L w).2) hβ
            have h := hom (extendS hd) β (by rwa [down, dif_neg hw])
            simpa [omega, hd s hsnot, hβs s hsnot] using h)
        rw [down, dif_neg hw]
        exact ⟨extendS hrec.1, hrec.2⟩
termination_by (L.length, cs.length w)
decreasing_by
  · subst_vars
    apply Prod.Lex.right' _ (by simp)
    have hh := (isLeftD_iff_length_add cs _ _).mp hw
    omega
  · subst_vars
    exact Prod.Lex.left _ _ (by simp)

private lemma final_omega (L : List B) (hL : L.Nodup) (a : B) (ha : a ∉ L)
    {β : B →₀ ℝ} (hp : β ∈ positiveRoots cs) : omega M (L ++ [a]) (simpleRoot a) β ≤ 0 := by
  have hz : ∀ k ∈ L.toFinset, (simpleRoot a : B →₀ ℝ) k = 0 := by
    intro k hk
    have hka : k ≠ a := fun he => ha (he ▸ List.mem_toFinset.mp hk)
    simp [simpleRoot, Finsupp.single_eq_of_ne hka]
  rw [omega_append_single M L hL a ha, omega_zero_left M _ _ _ hz,
    Finset.sum_eq_zero (fun k hk => by rw [hz k hk, zero_mul]), zero_add, zero_sub]
  apply neg_nonpos_of_nonneg
  apply Finset.sum_nonneg
  intro k hk
  have hka : k ≠ a := fun he => ha (he ▸ List.mem_toFinset.mp hk)
  simp only [simpleRoot, Finsupp.single_eq_same, one_mul]
  exact mul_nonneg (hp.2 k) (neg_nonneg.mpr (geometricForm_simpleRoot_nonpos_of_ne hka))

private lemma conj_wall {w : W} {s k : B}
    (he : cs.geometricRepresentation w⁻¹ (simpleRoot s) = simpleRoot k) :
    cs.simple s * w = w * cs.simple k := by
  apply Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro u
  have hroot : cs.geometricRepresentation w (simpleRoot k) = simpleRoot s := by
    rw [← he, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  simp only [map_mul, Module.End.mul_apply, repr_simple_apply, map_sub, map_smul,
    F59.BaseApi.bh_form_sigma_right cs w, he, hroot]

private lemma le_of_wall {w : W} {s : B} (hn : ¬isLeftD cs w s)
    (he : ∃ k, cs.geometricRepresentation w⁻¹ (simpleRoot s) = simpleRoot k) :
    leR cs w (cs.simple s * w) := by
  obtain ⟨k, hk⟩ := he
  have hlen := (isLeftD_iff_length_add cs _ _).mp ((flip_des cs w s).2 hn)
  rw [unflip] at hlen
  change cs.length w + cs.length (w⁻¹ * (cs.simple s * w)) = _
  rw [conj_wall cs hk, inv_mul_cancel_left, cs.length_simple]
  rwa [← conj_wall cs hk]

private lemma join_wall {L : List B} {s : B} {x : W} (hx : inParabolic cs L.toFinset x)
    (hs : s ∉ L) :
    let z := joinR cs (cs.simple s) x
    leR cs x (cs.simple s * z) ∧
    Inv cs z = insert (simpleRoot s) (Inv cs (cs.simple s * z)) := by
  classical
  let z := joinR cs (cs.simple s) x
  have hz := joinR_spec cs (cs.simple s) x
  change leR cs x (cs.simple s * z) ∧ Inv cs z = insert (simpleRoot s) (Inv cs (cs.simple s * z))
  have hdz : isLeftD cs z s := (simple_leR_iff cs _ _).1 hz.1
  have hnx : ¬ isLeftD cs x s := by
    intro hd
    have h := Inv_subset_of_inParabolic cs _ hx ((root_des cs _ _).2 hd) s (by simpa using hs)
    simp [simpleRoot] at h
  let d := x⁻¹ * z
  have hd : d ≠ 1 := fun h => hnx ((inv_mul_eq_one.mp h : x = z) ▸ hdz)
  obtain ⟨k, hk⟩ := cs.exists_rightDescent_of_ne_one hd
  have hdk := cs.isRightDescent_iff.mp hk
  have hlen : cs.length x + cs.length d = cs.length z := hz.2.1
  let u := z * cs.simple k
  have hxu : x⁻¹ * u = d * cs.simple k := by simp [u, d, mul_assoc]
  have hle := cs.length_mul_le x (d * cs.simple k)
  have he : x * (d * cs.simple k) = u := by simp [d, u, ← mul_assoc]
  rw [he] at hle
  have huk : u * cs.simple k = z := by simp [u, mul_assoc, simple_mul_simple]
  have hup := cs.length_mul_le u (cs.simple k)
  rw [huk, cs.length_simple] at hup
  have hxu' : leR cs x u := by change cs.length x + cs.length (x⁻¹ * u) = _; rw [hxu]; omega
  have hlen' : cs.length u + 1 = cs.length z := by omega
  have hnu : ¬isLeftD cs u s := by
    intro hu
    have he2 := len_mono cs (hz.2.2 u ((simple_leR_iff cs _ _).2 hu) hxu')
    change cs.length z ≤ _ at he2
    omega
  have hnuk : ¬cs.IsRightDescent u k := by
    intro h
    have := cs.isRightDescent_iff.mp h
    rw [huk] at this
    omega
  have hI := (Inv_mul_simple_of_not_isRightDescent cs u k hnuk).1
  rw [huk] at hI
  have hsI := (root_des cs z s).2 hdz
  rw [hI, Finset.mem_insert] at hsI
  have hroot := hsI.resolve_right (fun h => hnu ((root_des cs _ _).1 h))
  have hroot' : cs.geometricRepresentation u⁻¹ (simpleRoot s) = simpleRoot k := by
    rw [hroot, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have he2 : cs.simple s * u = z := (conj_wall cs hroot').trans huk
  have he3 : cs.simple s * z = u := by rw [← he2, unflip]
  rw [he3]
  exact ⟨hxu', by rwa [← hroot] at hI⟩

private lemma par_top_sort (L : List B) (hL : L.Nodup) (K : Finset B)
    (hK : K ⊆ L.toFinset) (w : W) (hdes : ∀ i ∈ K, isLeftD cs w i) :
    Sortable cs L (proj cs K w) := by
  apply sortable_of_filter cs L hL K
  apply (sortable_iff_C cs _ (hL.filter _) _).2
  have hset : (L.filter (· ∈ K)).toFinset = K := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (hK h), h⟩⟩
  refine ⟨by rw [hset]; exact (proj_spec cs K w).2.1, ?_⟩
  intro α β γ hα _ _ hsα _ _ _ _ _ _ _ _ _
  rw [hset] at hsα
  exact ((proj_spec cs K w).2.2 α).2 ⟨Inv_le_of_leftDescents cs K hdes hα hsα, hsα⟩

private lemma proj_has_des {K : Finset B} {i : B} {w : W} (hi : i ∈ K) (hd : isLeftD cs w i) :
    isLeftD cs (proj cs K w) i := by
  rw [← root_des]
  refine ((proj_spec cs K w).2.2 _).2 ⟨(root_des cs _ _).2 hd, ?_⟩
  intro j hj
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  simp [simpleRoot, Finsupp.single_eq_of_ne hji]

private lemma down_has_des (L : List B) (hL : L.Nodup) (s : B) (hs : s ∈ L) (w : W)
    (hd : isLeftD cs w s)
    (ih : ∀ (L' : List B), L'.length ≤ L.length → L'.Nodup → ∀ u : W,
      cs.length u < cs.length w → ∀ v : W, Sortable cs L' v → leR cs v u → leR cs v (down cs L' u)) :
    isLeftD cs (down cs L w) s := by
  classical
  induction L with
  | nil => simp at hs
  | cons t L rec =>
    by_cases ht : isLeftD cs w t
    · rw [down, dif_pos ht]
      have hu := (down_spec cs (L ++ [t]) (cs.simple t * w)).1
      have hdu := (mul_lift cs ht hu).2
      by_cases he : s = t
      · rwa [he]
      let K : Finset B := {s,t}
      have hKs : s ∈ K := by simp [K]
      have hKt : t ∈ K := by simp [K]
      let g := proj cs K w
      have hg := par_top_sort cs (t :: L) hL K (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact List.mem_toFinset.mpr hs
        · have : i = t := Finset.mem_singleton.mp hi
          simp [this]) w (by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | h
            · exact hd
            · simpa [Finset.mem_singleton.mp h] using ht)
      have hdt : isLeftD cs g t := proj_has_des cs hKt ht
      have hds : isLeftD cs g s := proj_has_des cs hKs hd
      have hsort : Sortable cs (L ++ [t]) (cs.simple t * g) := by
        change Sortable cs (t :: L) g at hg
        rw [Sortable, dif_pos hdt] at hg
        exact hg
      have hlt := (isLeftD_iff_length_add cs w t).mp ht
      have hle := ih (L ++ [t]) (by simp) (rot_nd hL) (cs.simple t * w) (by omega) _ hsort
        ((leR_simple_mul_iff cs t hdt ht).2 (proj_spec cs K w).1)
      exact des_up cs hds ((leR_simple_mul_iff cs t hdt hdu).1 (by rwa [unflip]))
    · rw [down, dif_neg ht]
      have hst : s ≠ t := fun he => ht (he ▸ hd)
      apply rec (List.nodup_cons.mp hL).2 (List.mem_cons.mp hs |>.resolve_left hst)
      exact fun L' hlen => ih L' (by simp at hlen ⊢; omega)

private lemma sortable_trailing (L : List B) (hL : L.Nodup) (s : B) (hs : s ∉ L)
    {x : W} (hx : Sortable cs L x) : Sortable cs (L ++ [s]) x := by
  apply sortable_of_filter cs (L ++ [s]) (rot_nd (List.nodup_cons.mpr ⟨hs, hL⟩)) L.toFinset
  have hself : L.filter (· ∈ L.toFinset) = L := List.filter_eq_self.mpr (by simp)
  rw [List.filter_append, hself]
  simpa [hs] using hx

private lemma down_max (w : W) (L : List B) (hL : L.Nodup) (x : W)
    (hx : Sortable cs L x) (hle : leR cs x w) : leR cs x (down cs L w) := by
  classical
  induction hn : cs.length w using Nat.strong_induction_on generalizing w L x with
  | h n ih =>
    induction L generalizing x with
    | nil =>
      rw [Sortable] at hx
      rw [hx, down]
      exact inv_refl cs 1
    | cons s L rec =>
      have hh := List.nodup_cons.mp hL
      by_cases hw : isLeftD cs w s
      · have hlt := (isLeftD_iff_length_add cs w s).mp hw
        have hrot := rot_nd hL
        let D := down cs (L ++ [s]) (cs.simple s * w)
        have hD := mul_lift cs hw (down_spec cs (L ++ [s]) (cs.simple s * w)).1
        rw [down, dif_pos hw]
        change leR cs x (cs.simple s * D)
        by_cases hdx : isLeftD cs x s
        · rw [Sortable, dif_pos hdx] at hx
          apply (leR_simple_mul_iff cs s hdx hD.2).1
          rw [unflip]
          exact ih _ (by omega) _ _ hrot _ hx ((leR_simple_mul_iff cs s hdx hw).2 hle) rfl
        · rw [Sortable, dif_neg hdx] at hx
          let z := joinR cs (cs.simple s) x
          have hz := joinR_spec cs (cs.simple s) x
          have hdz : isLeftD cs z s := (simple_leR_iff cs _ _).mp hz.1
          have hzw : leR cs z w := hz.2.2 w ((simple_leR_iff cs _ _).2 hw) hle
          have hzl := len_mono cs hzw
          have hszl := (isLeftD_iff_length_add cs z s).mp hdz
          have hwall := join_wall cs hx.1 hh.1
          change leR cs x (cs.simple s * z) ∧ Inv cs z = insert (simpleRoot s) (Inv cs (cs.simple s * z)) at hwall
          let v := down cs (L ++ [s]) (cs.simple s * z)
          have hv := down_spec cs (L ++ [s]) (cs.simple s * z)
          have hnv : ¬isLeftD cs v s := fun hd => (flip_des cs z s).1 (des_up cs hd hv.1) hdz
          have hdhi : isLeftD cs (down cs (L ++ [s]) z) s :=
            down_has_des cs _ hrot s (by simp) z hdz (fun L' _ hL' u hlt' v' hv' huv =>
              ih _ (by omega) u L' hL' v' hv' huv rfl)
          have hdiff : v ≠ down cs (L ++ [s]) z := fun he => hnv (he ▸ hdhi)
          have hlow : simpleRoot s ∉ Inv cs (cs.simple s * z) :=
            fun h => (flip_des cs z s).mp ((root_des cs _ _).mp h) hdz
          have hwallv := wall_of_down_ne cs (L ++ [s]) hrot (cs.simple s * z) z (simpleRoot s)
            ((root_des cs _ _).mpr hdz) hlow (fun β hb => by rw [hwall.2]; simp [hb]) hdiff
            (fun _ β hβ => final_omega cs L hh.2 s hh.1 (mem_Inv.mp hβ).1)
          have hxv : leR cs x v := ih _ (by omega) _ _ hrot _ (sortable_trailing cs L hh.2 s hh.1 hx.2) hwall.1 rfl
          have hvD : leR cs v D := ih _ (by omega) _ _ hrot _ hv.2
            (leR_trans cs hv.1 ((leR_simple_mul_iff cs s hdz hw).2 hzw)) rfl
          have hlast : leR cs (cs.simple s * v) (cs.simple s * D) :=
            (leR_simple_mul_iff cs s ((flip_des cs v s).2 hnv) hD.2).mp (by simpa only [unflip] using hvD)
          exact leR_trans cs hxv (leR_trans cs (le_of_wall cs hnv hwallv.2) hlast)
      · have hnx : ¬isLeftD cs x s := fun hd => hw (des_up cs hd hle)
        rw [Sortable, dif_neg hnx] at hx
        rw [down, dif_neg hw]
        exact rec hh.2 x hx.2 hle

lemma initial_via_down (L : List B) (hL : L.Nodup) (s : B) (hs : s ∉ L)
    (x : W) (hx : Sortable cs L x) : Sortable cs (s :: L) (joinR cs (cs.simple s) x) := by
  classical
  let z := joinR cs (cs.simple s) x
  have hz := joinR_spec cs (cs.simple s) x
  have hd : isLeftD cs z s := (simple_leR_iff cs s z).mp hz.1
  have hnd := List.nodup_cons.mpr ⟨hs, hL⟩
  have hpar := inParabolic_of_sortable' cs hx
  have hnx : ¬isLeftD cs x s := by
    intro h
    have hzero := Inv_subset_of_inParabolic cs _ hpar ((root_des cs _ _).2 h) s (by simpa using hs)
    simp [simpleRoot] at hzero
  have hx' : Sortable cs (s :: L) x := by
    rw [Sortable, dif_neg hnx]
    exact ⟨hpar,hx⟩
  have hspec := down_spec cs (s :: L) z
  have hdx : leR cs x (down cs (s :: L) z) := down_max cs z _ hnd x hx' hz.2.1
  have hds : isLeftD cs (down cs (s :: L) z) s := by
    rw [down, dif_pos hd]
    exact (mul_lift cs hd (down_spec cs (L ++ [s]) (cs.simple s * z)).1).2
  have he := FanSelS1Sub1.leR_antisymm cs hspec.1 (hz.2.2 _ ((simple_leR_iff cs _ _).2 hds) hdx)
  change Sortable cs (s :: L) z
  exact he ▸ hspec.2

end

lemma sortable_joinR_initial_aux {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (n m : ℕ) (L0 : List B) (hL0 : L0.Nodup) (a : B) (ha : a ∉ L0) (x : W),
      L0.length ≤ n → cs.length x ≤ m → Sortable cs L0 x →
      Sortable cs (a :: L0) (joinR cs (cs.simple a) x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L0 hL0 a ha x hn hm hx
      cases L0 with
      | nil =>
        simp only [Sortable] at hx
        subst hx
        have hj : joinR cs (cs.simple a) 1 = cs.simple a := by
          apply FanSelS1Sub1.leR_antisymm cs
          · exact (joinR_spec cs (cs.simple a) 1).2.2 _ ((leR_iff_Inv_subset cs _ _).mpr Finset.Subset.rfl)
              ((leR_iff_Inv_subset cs 1 (cs.simple a)).mpr (by rw [Inv_one]; exact Finset.empty_subset _))
          · exact (joinR_spec cs (cs.simple a) 1).1
        rw [hj]
        have hda : isLeftD cs (cs.simple a) a := (simple_leR_iff cs a (cs.simple a)).mp
          ((leR_iff_Inv_subset cs _ _).mpr Finset.Subset.rfl)
        have hnd1 : ¬ isLeftD cs (1 : W) a := by
          rw [isLeftD_iff_length_add]; simp
        rw [Sortable]
        simp only [hda, ↓reduceIte, List.nil_append, simple_mul_simple]
        rw [Sortable]
        simp [hnd1, inParabolic_one, Sortable]
      | cons b L₁ =>
        by_cases hdb : isLeftD cs x b
        · by_cases hm2 : M.M a b = 2
          · have hnd : (a :: b :: L₁).Nodup := List.nodup_cons.mpr ⟨ha, hL0⟩
            have hbL₁ : b ∉ L₁ := (List.nodup_cons.mp hL0).1
            have hL₁ : L₁.Nodup := (List.nodup_cons.mp hL0).2
            have hnd_rot : (L₁ ++ [b]).Nodup := hL₁.append (List.nodup_singleton b) (by simpa using hbL₁)
            have ha_rot : a ∉ L₁ ++ [b] := fun h => ha (by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)
            have hx' : Sortable cs (L₁ ++ [b]) (cs.simple b * x) := by simpa [Sortable, hdb] using hx
            have hlt : cs.length (cs.simple b * x) < m := by
              have := (isLeftD_iff_length_add cs x b).mp hdb; omega
            have hih := ihm _ hlt (L₁ ++ [b]) hnd_rot a ha_rot (cs.simple b * x)
              (by simpa using hn) le_rfl hx'
            exact sortable_joinR_initial_comm cs a b L₁ hnd hm2 x hdb hih
          · exact initial_via_down cs (b :: L₁) hL0 a ha x hx
        · have hx' : inParabolic cs L₁.toFinset x ∧ Sortable cs L₁ x := by
            simpa [Sortable, hdb] using hx
          have hnd : (a :: b :: L₁).Nodup := List.nodup_cons.mpr ⟨ha, hL0⟩
          have hL₁ : L₁.Nodup := (List.nodup_cons.mp hL0).2
          have haL₁ : a ∉ L₁ := fun h => ha (by simp [h])
          have hih := ihn L₁.length (by simp at hn; omega) (cs.length x) L₁ hL₁ a haL₁ x le_rfl le_rfl hx'.2
          exact sortable_joinR_initial_not_leftD cs a b L₁ hnd x hx hdb hih

end FanSelS1Sub2

lemma sortable_joinR_initial {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L0 : List B) (hL0 : L0.Nodup) (a : B) (ha : a ∉ L0) (x : W)
    (hx : Sortable cs L0 x) :
    Sortable cs (a :: L0) (joinR cs (cs.simple a) x) :=
  FanSelS1Sub2.sortable_joinR_initial_aux cs L0.length (cs.length x) L0 hL0 a ha x le_rfl le_rfl hx

end FanSelS1

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FanSelS1Main

open FanSel FanSelS1

lemma nodup_append_singleton {B : Type} {a : B} {L : List B} (ha : a ∉ L) (hL : L.Nodup) :
    (L ++ [a]).Nodup :=
  List.nodup_append.mpr ⟨hL, List.nodup_singleton a, fun _ hx1 _ hx2 heq => by
    subst heq; rw [List.mem_singleton] at hx2; subst hx2; exact ha hx1⟩

lemma leR_refl {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u : W) :
    leR cs u u := by
  dsimp [leR]
  rw [inv_mul_cancel, cs.length_one, add_zero]

lemma leR_antisymm {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {u v : W}
    (h1 : leR cs u v) (h2 : leR cs v u) : u = v := by
  dsimp [leR] at h1 h2
  have h0 : cs.length (u⁻¹ * v) = 0 := by omega
  exact inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h0)

lemma one_leR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    leR cs 1 w := by
  rw [leR_iff_Inv_subset, Inv_one]
  exact Finset.empty_subset _

lemma leR_of_Inv_eq {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {u v : W}
    (h : Inv cs u = Inv cs v) : u = v :=
  leR_antisymm cs ((leR_iff_Inv_subset cs u v).mpr (by rw [h]))
    ((leR_iff_Inv_subset cs v u).mpr (by rw [h]))

lemma proj_leR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    leR cs (proj cs K w) w :=
  (proj_spec cs K w).1

lemma proj_inParabolic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    inParabolic cs K (proj cs K w) :=
  (proj_spec cs K w).2.1

lemma mem_Inv_proj {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (w : W)
    (β : B →₀ ℝ) :
    β ∈ Inv cs (proj cs K w) ↔ β ∈ Inv cs w ∧ ∀ j, j ∉ K → β j = 0 :=
  (proj_spec cs K w).2.2 β

lemma proj_mono {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {u v : W}
    (huv : leR cs u v) : leR cs (proj cs K u) (proj cs K v) := by
  rw [leR_iff_Inv_subset]
  intro β hβ
  rw [mem_Inv_proj] at hβ ⊢
  exact ⟨(leR_iff_Inv_subset cs u v).mp huv hβ.1, hβ.2⟩

lemma proj_eq_self {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {K : Finset B} {u : W}
    (hu : inParabolic cs K u) : proj cs K u = u := by
  refine leR_of_Inv_eq cs ?_
  ext β
  rw [mem_Inv_proj]
  exact ⟨fun h => h.1, fun h => ⟨h, Inv_subset_of_inParabolic cs K hu h⟩⟩

lemma proj_simple_of_not_mem {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {K : Finset B} {s : B}
    (hs : s ∉ K) : proj cs K (cs.simple s) = 1 := by
  refine leR_of_Inv_eq cs ?_
  rw [Inv_one]
  ext β
  simp only [Finset.notMem_empty, mem_Inv_proj, Inv_simple, Finset.mem_singleton]
  rw [iff_false]
  rintro ⟨rfl, hsupp⟩
  have h0 := hsupp s hs
  simp [simpleRoot] at h0

lemma joinR_one_left {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (u : W) :
    joinR cs 1 u = u :=
  leR_antisymm cs ((joinR_spec cs 1 u).2.2 u (one_leR cs u) (leR_refl cs u))
    (joinR_spec cs 1 u).2.1

lemma proj_joinR_simple {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {K : Finset B} {s : B}
    (hs : s ∉ K) {u : W} (hu : inParabolic cs K u) :
    proj cs K (joinR cs (cs.simple s) u) = u := by
  rw [proj_joinR, proj_simple_of_not_mem cs hs, joinR_one_left, proj_eq_self cs hu]

lemma not_isLeftD_of_inParabolic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {K : Finset B} {w : W}
    (hw : inParabolic cs K w) {s : B} (hs : s ∉ K) : ¬ isLeftD cs w s := by
  intro hd
  have hmem : simpleRoot s ∈ Inv cs w := by
    rw [← Finset.singleton_subset_iff, ← Inv_simple cs, ← leR_iff_Inv_subset]
    exact (simple_leR_iff cs s w).mpr hd
  have h0 := Inv_subset_of_inParabolic cs K hw hmem s hs
  simp [simpleRoot] at h0

lemma not_isLeftD_one {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (s : B) :
    ¬ isLeftD cs 1 s := by
  intro hd
  have h := (simple_leR_iff cs s (1 : W)).mpr hd
  rw [leR_iff_Inv_subset, Inv_simple, Inv_one, Finset.singleton_subset_iff] at h
  exact Finset.notMem_empty _ h

lemma not_isLeftD_simple_mul {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {v : W} {s : B}
    (hd : isLeftD cs v s) : ¬ isLeftD cs (cs.simple s * v) s := by
  intro hnd
  rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul] at hnd
  have := (isLeftD_iff_length_add cs v s).mp hd
  omega

lemma isLeftD_simple_mul_of_not {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {v : W} {s : B}
    (hnd : ¬ isLeftD cs v s) : isLeftD cs (cs.simple s * v) s := by
  rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
  have hlt := not_isLeftD_iff_length cs v s hnd
  have hle := cs.length_mul_le (cs.simple s) v
  rw [cs.length_simple] at hle
  omega

lemma not_isLeftD_of_leR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {u v : W} {s : B}
    (huv : leR cs u v) (hv : ¬ isLeftD cs v s) : ¬ isLeftD cs u s := fun hu =>
  hv ((simple_leR_iff cs s v).mp (leR_trans cs ((simple_leR_iff cs s u).mpr hu) huv))

lemma inParabolic_mono {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {K₁ K₂ : Finset B}
    (hsub : K₁ ⊆ K₂) {w : W} (hw : inParabolic cs K₁ w) : inParabolic cs K₂ w := by
  rcases hw with ⟨L, hL, rfl⟩
  exact ⟨L, fun i hi => hsub (hL i hi), rfl⟩

lemma Sortable_nil {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (v : W) :
    Sortable cs [] v ↔ v = 1 := by
  rw [Sortable]

lemma Sortable_cons_pos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {s : B} (L' : List B) {v : W}
    (h : isLeftD cs v s) :
    Sortable cs (s :: L') v ↔ Sortable cs (L' ++ [s]) (cs.simple s * v) := by
  rw [Sortable]
  simp [h]

lemma Sortable_cons_neg {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {s : B} (L' : List B) {v : W}
    (h : ¬ isLeftD cs v s) :
    Sortable cs (s :: L') v ↔ inParabolic cs L'.toFinset v ∧ Sortable cs L' v := by
  rw [Sortable]
  simp [h]

lemma Sortable_one {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ L : List B, Sortable cs L 1
  | [] => (Sortable_nil cs 1).mpr rfl
  | s :: L' => (Sortable_cons_neg cs L' (not_isLeftD_one cs s)).mpr
      ⟨inParabolic_one cs L'.toFinset, Sortable_one cs L'⟩

lemma Sortable_inParabolic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (k m : ℕ) (L : List B) (v : W), L.length = k → cs.length v = m →
      Sortable cs L v → inParabolic cs L.toFinset v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k _ =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L v hLk hvm hv
      match L with
      | [] =>
        rw [Sortable_nil] at hv
        subst hv
        exact inParabolic_one cs _
      | s :: L' =>
        by_cases hd : isLeftD cs v s
        · rw [Sortable_cons_pos cs L' hd] at hv
          have hlt : cs.length (cs.simple s * v) < m := by
            have := (isLeftD_iff_length_add cs v s).mp hd
            omega
          have hlen : (L' ++ [s]).length = k := by simpa using hLk
          have hp := ihm _ hlt (L' ++ [s]) (cs.simple s * v) hlen rfl hv
          have hset : (L' ++ [s]).toFinset = (s :: L').toFinset := by
            ext x
            simp
          rw [hset] at hp
          have hv_eq : v = cs.simple s * (cs.simple s * v) := by
            rw [← mul_assoc, simple_mul_simple, one_mul]
          rw [hv_eq]
          exact inParabolic_mul cs _ (inParabolic_simple cs (by simp)) hp
        · rw [Sortable_cons_neg cs L' hd] at hv
          exact inParabolic_mono cs (by intro x hx; simp [hx]) hv.1

lemma sortable_insert_unused {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (s : B) :
    ∀ (k m : ℕ) (L1 L2 : List B) (u : W), (L1 ++ L2).length = k → cs.length u = m →
      s ∉ L1 ++ L2 → Sortable cs (L1 ++ L2) u → Sortable cs (L1 ++ s :: L2) u := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L1 L2 u hLen hum hs hu
      match L1 with
      | [] =>
        simp only [List.nil_append] at hs hu ⊢
        have hp := Sortable_inParabolic cs L2.length (cs.length u) L2 u rfl rfl hu
        have hnd : ¬ isLeftD cs u s := not_isLeftD_of_inParabolic cs hp (by simpa using hs)
        exact (Sortable_cons_neg cs L2 hnd).mpr ⟨hp, hu⟩
      | b :: L1' =>
        simp only [List.cons_append] at hs hu ⊢
        by_cases hd : isLeftD cs u b
        · rw [Sortable_cons_pos cs (L1' ++ L2) hd] at hu
          rw [Sortable_cons_pos cs (L1' ++ s :: L2) hd]
          have hlt : cs.length (cs.simple b * u) < m := by
            have := (isLeftD_iff_length_add cs u b).mp hd
            omega
          have hlen' : (L1' ++ (L2 ++ [b])).length = k := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hLen ⊢
            omega
          have hs' : s ∉ L1' ++ (L2 ++ [b]) := by
            intro hmem
            apply hs
            simp only [List.mem_append, List.mem_singleton] at hmem
            simp only [List.mem_cons, List.mem_append]
            tauto
          rw [List.append_assoc] at hu
          have hres := ihm _ hlt L1' (L2 ++ [b]) (cs.simple b * u) hlen' rfl hs' hu
          rwa [← List.cons_append, ← List.append_assoc] at hres
        · rw [Sortable_cons_neg cs (L1' ++ L2) hd] at hu
          rw [Sortable_cons_neg cs (L1' ++ s :: L2) hd]
          have hsub : (L1' ++ L2).toFinset ⊆ (L1' ++ s :: L2).toFinset := by
            intro x hx
            simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx ⊢
            rcases hx with hx1 | hx2
            · exact Or.inl hx1
            · exact Or.inr (Or.inr hx2)
          have hlt_k : (L1' ++ L2).length < k := by
            simp only [List.length_cons, List.length_append] at hLen ⊢
            omega
          have hs' : s ∉ L1' ++ L2 := fun hmem => hs (List.mem_cons_of_mem b hmem)
          exact ⟨inParabolic_mono cs hsub hu.1, ihk _ hlt_k m L1' L2 u rfl hum hs' hu.2⟩

lemma sortable_simple_last {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (s : B) :
    ∀ (L' : List B), s ∉ L' → Sortable cs (L' ++ [s]) (cs.simple s)
  | [], _ => by
    have hd : isLeftD cs (cs.simple s) s := (simple_leR_iff cs s (cs.simple s)).mp (leR_refl cs _)
    rw [List.nil_append, Sortable_cons_pos cs [] hd, List.nil_append, simple_mul_simple]
    exact Sortable_one cs [s]
  | b :: L0, hs => by
    have hbs : b ≠ s := fun h => hs (h ▸ List.mem_cons_self)
    have hnd : ¬ isLeftD cs (cs.simple s) b := by
      intro hd
      have hle := (simple_leR_iff cs b (cs.simple s)).mpr hd
      rw [leR_iff_Inv_subset, Inv_simple, Inv_simple, Finset.singleton_subset_iff,
        Finset.mem_singleton] at hle
      have hbi : (simpleRoot b : B →₀ ℝ) b = (simpleRoot s : B →₀ ℝ) b := congrArg (fun f => f b) hle
      simp [simpleRoot, hbs] at hbi
    rw [List.cons_append, Sortable_cons_neg cs (L0 ++ [s]) hnd]
    refine ⟨inParabolic_simple cs (by simp), sortable_simple_last cs s L0 fun h => hs (List.mem_cons_of_mem b h)⟩

noncomputable def piDown {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) : List B → W → W
  | [], _ => 1
  | s :: L', w => by
    classical
    exact if h : isLeftD cs w s then
      cs.simple s * piDown cs (L' ++ [s]) (cs.simple s * w)
    else
      piDown cs L' (proj cs L'.toFinset w)
termination_by L w => (L.length, cs.length w)
decreasing_by
  · rw [show (L' ++ [s]).length = (s :: L').length by simp]
    apply Prod.Lex.right
    have h1 := (CoxeterSystem.isRightDescent_iff cs).mp h
    have hinv : (cs.simple s)⁻¹ = cs.simple s :=
      inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
    have h2 : cs.length (w⁻¹ * cs.simple s) = cs.length (cs.simple s * w) := by
      rw [← cs.length_inv (cs.simple s * w), mul_inv_rev, hinv]
    rw [h2, cs.length_inv] at h1
    omega
  · exact Prod.Lex.left _ _ (by simp)

lemma piDown_nil {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    piDown cs [] w = 1 := by
  rw [piDown]

lemma piDown_cons_pos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {s : B} (L' : List B) {w : W}
    (h : isLeftD cs w s) :
    piDown cs (s :: L') w = cs.simple s * piDown cs (L' ++ [s]) (cs.simple s * w) := by
  rw [piDown]
  simp [h]

lemma piDown_cons_neg {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {s : B} (L' : List B) {w : W}
    (h : ¬ isLeftD cs w s) :
    piDown cs (s :: L') w = piDown cs L' (proj cs L'.toFinset w) := by
  rw [piDown]
  simp [h]

lemma piDown_leR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (k m : ℕ) (L : List B) (w : W), L.length = k → cs.length w = m →
      leR cs (piDown cs L w) w := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L w hLk hwm
      match L with
      | [] =>
        rw [piDown_nil]
        exact one_leR cs w
      | s :: L' =>
        by_cases hd : isLeftD cs w s
        · rw [piDown_cons_pos cs L' hd]
          have hlt : cs.length (cs.simple s * w) < m := by
            have := (isLeftD_iff_length_add cs w s).mp hd
            omega
          have hlen' : (L' ++ [s]).length = k := by simpa using hLk
          have hih := ihm _ hlt (L' ++ [s]) (cs.simple s * w) hlen' rfl
          have hnd_sw : ¬ isLeftD cs (cs.simple s * w) s := not_isLeftD_simple_mul cs hd
          have hnd_pi : ¬ isLeftD cs (piDown cs (L' ++ [s]) (cs.simple s * w)) s :=
            not_isLeftD_of_leR cs hih hnd_sw
          have hpi_des : isLeftD cs (cs.simple s * piDown cs (L' ++ [s]) (cs.simple s * w)) s :=
            isLeftD_simple_mul_of_not cs hnd_pi
          refine (leR_simple_mul_iff cs s hpi_des hd).mp ?_
          rwa [← mul_assoc, simple_mul_simple, one_mul]
        · rw [piDown_cons_neg cs L' hd]
          have hlt_k : L'.length < k := by
            simp only [List.length_cons] at hLk
            omega
          exact leR_trans cs (ihk _ hlt_k (cs.length (proj cs L'.toFinset w)) L'
            (proj cs L'.toFinset w) rfl rfl) (proj_leR cs L'.toFinset w)

lemma piDown_sortable {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (k m : ℕ) (L : List B) (w : W), L.length = k → cs.length w = m →
      Sortable cs L (piDown cs L w) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L w hLk hwm
      match L with
      | [] =>
        rw [piDown_nil, Sortable_nil]
      | s :: L' =>
        by_cases hd : isLeftD cs w s
        · rw [piDown_cons_pos cs L' hd]
          have hlt : cs.length (cs.simple s * w) < m := by
            have := (isLeftD_iff_length_add cs w s).mp hd
            omega
          have hlen' : (L' ++ [s]).length = k := by simpa using hLk
          have hle_sub : leR cs (piDown cs (L' ++ [s]) (cs.simple s * w)) (cs.simple s * w) :=
            piDown_leR cs k (cs.length (cs.simple s * w)) (L' ++ [s]) (cs.simple s * w) hlen' rfl
          have hnd_pi : ¬ isLeftD cs (piDown cs (L' ++ [s]) (cs.simple s * w)) s :=
            not_isLeftD_of_leR cs hle_sub (not_isLeftD_simple_mul cs hd)
          have hdes : isLeftD cs (cs.simple s * piDown cs (L' ++ [s]) (cs.simple s * w)) s :=
            isLeftD_simple_mul_of_not cs hnd_pi
          rw [Sortable_cons_pos cs L' hdes, ← mul_assoc, simple_mul_simple, one_mul]
          exact ihm _ hlt (L' ++ [s]) (cs.simple s * w) hlen' rfl
        · rw [piDown_cons_neg cs L' hd]
          have hlt_k : L'.length < k := by
            simp only [List.length_cons] at hLk
            omega
          have hsort := ihk _ hlt_k (cs.length (proj cs L'.toFinset w)) L'
            (proj cs L'.toFinset w) rfl rfl
          have hle_y : leR cs (piDown cs L' (proj cs L'.toFinset w)) w :=
            leR_trans cs (piDown_leR cs L'.length (cs.length (proj cs L'.toFinset w)) L'
              (proj cs L'.toFinset w) rfl rfl) (proj_leR cs L'.toFinset w)
          have hnd_y : ¬ isLeftD cs (piDown cs L' (proj cs L'.toFinset w)) s :=
            not_isLeftD_of_leR cs hle_y hd
          rw [Sortable_cons_neg cs L' hnd_y]
          exact ⟨Sortable_inParabolic cs L'.length _ L' _ rfl rfl hsort, hsort⟩

lemma piDown_eq_self {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (k m : ℕ) (L : List B) (v : W), L.length = k → cs.length v = m →
      Sortable cs L v → piDown cs L v = v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L v hLk hvm hv
      match L with
      | [] =>
        rw [Sortable_nil] at hv
        rw [piDown_nil, hv]
      | s :: L' =>
        by_cases hd : isLeftD cs v s
        · rw [Sortable_cons_pos cs L' hd] at hv
          rw [piDown_cons_pos cs L' hd]
          have hlt : cs.length (cs.simple s * v) < m := by
            have := (isLeftD_iff_length_add cs v s).mp hd
            omega
          have hlen' : (L' ++ [s]).length = k := by simpa using hLk
          rw [ihm _ hlt (L' ++ [s]) (cs.simple s * v) hlen' rfl hv, ← mul_assoc, simple_mul_simple, one_mul]
        · rw [Sortable_cons_neg cs L' hd] at hv
          rw [piDown_cons_neg cs L' hd, proj_eq_self cs hv.1]
          have hlt_k : L'.length < k := by
            simp only [List.length_cons] at hLk
            omega
          exact ihk _ hlt_k m L' v rfl hvm hv.2

lemma piDown_mono {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (k m : ℕ) (L : List B) (u v : W), L.length = k → L.Nodup → cs.length v = m →
      leR cs u v → leR cs (piDown cs L u) (piDown cs L v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro L u v hLk hNodup hvm huv
      match L with
      | [] =>
        rw [piDown_nil, piDown_nil]
        exact leR_refl cs 1
      | a :: L0 =>
        have ha : a ∉ L0 := (List.nodup_cons.mp hNodup).1
        have hL0 : L0.Nodup := (List.nodup_cons.mp hNodup).2
        have hL0a_nodup : (L0 ++ [a]).Nodup := nodup_append_singleton ha hL0
        by_cases hu : isLeftD cs u a <;> by_cases hv : isLeftD cs v a
        · rw [piDown_cons_pos cs L0 hu, piDown_cons_pos cs L0 hv]
          have hlt : cs.length (cs.simple a * v) < m := by
            have := (isLeftD_iff_length_add cs v a).mp hv
            omega
          have hlen' : (L0 ++ [a]).length = k := by simpa using hLk
          have hsub_le : leR cs (cs.simple a * u) (cs.simple a * v) :=
            (leR_simple_mul_iff cs a hu hv).mpr huv
          have hih := ihm _ hlt (L0 ++ [a]) (cs.simple a * u) (cs.simple a * v) hlen' hL0a_nodup rfl hsub_le
          have hnd_piu : ¬ isLeftD cs (piDown cs (L0 ++ [a]) (cs.simple a * u)) a :=
            not_isLeftD_of_leR cs (piDown_leR cs k _ (L0 ++ [a]) (cs.simple a * u) hlen' rfl)
              (not_isLeftD_simple_mul cs hu)
          have hnd_piv : ¬ isLeftD cs (piDown cs (L0 ++ [a]) (cs.simple a * v)) a :=
            not_isLeftD_of_leR cs (piDown_leR cs k _ (L0 ++ [a]) (cs.simple a * v) hlen' rfl)
              (not_isLeftD_simple_mul cs hv)
          refine (leR_simple_mul_iff cs a (isLeftD_simple_mul_of_not cs hnd_piu)
            (isLeftD_simple_mul_of_not cs hnd_piv)).mp ?_
          rwa [← mul_assoc, simple_mul_simple, one_mul, ← mul_assoc, simple_mul_simple, one_mul]
        · exfalso
          exact hv ((simple_leR_iff cs a v).mp (leR_trans cs ((simple_leR_iff cs a u).mpr hu) huv))
        · rw [piDown_cons_neg cs L0 hu, piDown_cons_pos cs L0 hv]
          set x := piDown cs L0 (proj cs L0.toFinset u)
          set j := joinR cs (cs.simple a) x
          have hxu : leR cs x u := by
            have := piDown_leR cs (a :: L0).length _ (a :: L0) u rfl rfl
            rwa [piDown_cons_neg cs L0 hu] at this
          have hxv : leR cs x v := leR_trans cs hxu huv
          have hav : leR cs (cs.simple a) v := (simple_leR_iff cs a v).mpr hv
          have hjv : leR cs j v := (joinR_spec cs (cs.simple a) x).2.2 v hav hxv
          have haj : leR cs (cs.simple a) j := (joinR_spec cs (cs.simple a) x).1
          have hxj : leR cs x j := (joinR_spec cs (cs.simple a) x).2.1
          have hj_des : isLeftD cs j a := (simple_leR_iff cs a j).mp haj
          have hx_sort : Sortable cs L0 x :=
            piDown_sortable cs L0.length _ L0 (proj cs L0.toFinset u) rfl rfl
          have hj_sort : Sortable cs (a :: L0) j := sortable_joinR_initial cs L0 hL0 a ha x hx_sort
          rw [Sortable_cons_pos cs L0 hj_des] at hj_sort
          have hlen' : (L0 ++ [a]).length = k := by simpa using hLk
          have hpi_j : piDown cs (L0 ++ [a]) (cs.simple a * j) = cs.simple a * j :=
            piDown_eq_self cs k _ (L0 ++ [a]) (cs.simple a * j) hlen' rfl hj_sort
          have hlt : cs.length (cs.simple a * v) < m := by
            have := (isLeftD_iff_length_add cs v a).mp hv
            omega
          have hsj_sv : leR cs (cs.simple a * j) (cs.simple a * v) :=
            (leR_simple_mul_iff cs a hj_des hv).mpr hjv
          have hih := ihm _ hlt (L0 ++ [a]) (cs.simple a * j) (cs.simple a * v) hlen' hL0a_nodup rfl hsj_sv
          rw [hpi_j] at hih
          have hnd_piv : ¬ isLeftD cs (piDown cs (L0 ++ [a]) (cs.simple a * v)) a :=
            not_isLeftD_of_leR cs (piDown_leR cs k _ (L0 ++ [a]) (cs.simple a * v) hlen' rfl)
              (not_isLeftD_simple_mul cs hv)
          have hdes_piv : isLeftD cs (cs.simple a * piDown cs (L0 ++ [a]) (cs.simple a * v)) a :=
            isLeftD_simple_mul_of_not cs hnd_piv
          have hj_pi : leR cs j (cs.simple a * piDown cs (L0 ++ [a]) (cs.simple a * v)) := by
            refine (leR_simple_mul_iff cs a hj_des hdes_piv).mp ?_
            rwa [← mul_assoc, simple_mul_simple, one_mul]
          exact leR_trans cs hxj hj_pi
        · rw [piDown_cons_neg cs L0 hu, piDown_cons_neg cs L0 hv]
          have hlt_k : L0.length < k := by
            simp only [List.length_cons] at hLk
            omega
          exact ihk _ hlt_k _ L0 (proj cs L0.toFinset u) (proj cs L0.toFinset v) rfl hL0 rfl
            (proj_mono cs L0.toFinset huv)

lemma sortable_joinR {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {L : List B} (hL : L.Nodup) {x y : W}
    (hx : Sortable cs L x) (hy : Sortable cs L y) :
    Sortable cs L (joinR cs x y) := by
  set j := joinR cs x y
  have hxj : leR cs x j := (joinR_spec cs x y).1
  have hyj : leR cs y j := (joinR_spec cs x y).2.1
  have hpx : leR cs x (piDown cs L j) := by
    have := piDown_mono cs L.length (cs.length j) L x j rfl hL rfl hxj
    rwa [piDown_eq_self cs L.length (cs.length x) L x rfl rfl hx] at this
  have hpy : leR cs y (piDown cs L j) := by
    have := piDown_mono cs L.length (cs.length j) L y j rfl hL rfl hyj
    rwa [piDown_eq_self cs L.length (cs.length y) L y rfl rfl hy] at this
  have hj_le : leR cs j (piDown cs L j) := (joinR_spec cs x y).2.2 _ hpx hpy
  have hpi_le : leR cs (piDown cs L j) j := piDown_leR cs L.length (cs.length j) L j rfl rfl
  have heq : piDown cs L j = j := leR_antisymm cs hpi_le hj_le
  rw [← heq]
  exact piDown_sortable cs L.length (cs.length j) L j rfl rfl

noncomputable def sortSet {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Fintype W] (cs : CoxeterSystem M W) (L : List B) : Finset W := by
  classical exact Finset.univ.filter (fun w => Sortable cs L w)

def rot1 {B : Type} : List B → List B
  | [] => []
  | s :: L' => L' ++ [s]

lemma rot1_nodup {B : Type} : ∀ {L : List B}, L.Nodup → (rot1 L).Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => nodup_append_singleton (List.nodup_cons.mp h).1 (List.nodup_cons.mp h).2

lemma rot1_iterate_append {B : Type} :
    ∀ (L1 L2 : List B), rot1^[L1.length] (L1 ++ L2) = L2 ++ L1
  | [], L2 => by simp
  | a :: L1', L2 => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append]
    change rot1^[L1'.length] ((L1' ++ L2) ++ [a]) = L2 ++ a :: L1'
    rw [List.append_assoc, rot1_iterate_append L1' (L2 ++ [a]), List.append_assoc]
    rfl

lemma rot1_iterate_self {B : Type} (L : List B) : rot1^[L.length] L = L := by
  simpa using rot1_iterate_append L []

lemma sortCard_le_rotate {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Fintype W] (cs : CoxeterSystem M W)
    (s : B) (L' : List B) (hL' : L'.Nodup) (hs : s ∉ L') :
    (sortSet cs (s :: L')).card ≤ (sortSet cs (L' ++ [s])).card := by
  classical
  let A := sortSet cs (s :: L')
  let Bset := sortSet cs (L' ++ [s])
  let A0 := A.filter (fun v => ¬ isLeftD cs v s)
  let A1 := A.filter (fun v => isLeftD cs v s)
  let B0 := Bset.filter (fun w => ¬ isLeftD cs w s)
  let B1 := Bset.filter (fun w => isLeftD cs w s)
  have hA_union : A0 ∪ A1 = A := by
    ext v
    simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
    tauto
  have hA_disj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    simp only [A0, A1, Finset.mem_filter] at h0 h1
    exact h0.2 h1.2
  have hB_union : B0 ∪ B1 = Bset := by
    ext w
    simp only [B0, B1, Finset.mem_union, Finset.mem_filter]
    tauto
  have hB_disj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    simp only [B0, B1, Finset.mem_filter] at h0 h1
    exact h0.2 h1.2
  have hA_card : A.card = A0.card + A1.card := by
    rw [← hA_union, Finset.card_union_of_disjoint hA_disj]
  have hB_card : Bset.card = B0.card + B1.card := by
    rw [← hB_union, Finset.card_union_of_disjoint hB_disj]
  have hs_fin : s ∉ L'.toFinset := by simpa using hs
  have hA0_eq : A0 = sortSet cs L' := by
    ext v
    dsimp [A0, A, sortSet]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hv⟩, hnd⟩
      exact ⟨Finset.mem_univ _, ((Sortable_cons_neg cs L' hnd).mp hv).2⟩
    · rintro ⟨_, hv⟩
      have hp := Sortable_inParabolic cs L'.length (cs.length v) L' v rfl rfl hv
      have hnd := not_isLeftD_of_inParabolic cs hp hs_fin
      exact ⟨⟨Finset.mem_univ _, (Sortable_cons_neg cs L' hnd).mpr ⟨hp, hv⟩⟩, hnd⟩
  have hA1_B0 : A1.card = B0.card := by
    refine Finset.card_bij (fun v _ => cs.simple s * v) ?_ ?_ ?_
    · intro v hv
      dsimp [A1, A] at hv
      rw [Finset.mem_filter] at hv
      have hv_sort : Sortable cs (s :: L') v := by
        dsimp [sortSet] at hv
        exact (Finset.mem_filter.mp hv.1).2
      dsimp [B0, Bset, sortSet]
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, (Sortable_cons_pos cs L' hv.2).mp hv_sort⟩,
        not_isLeftD_simple_mul cs hv.2⟩
    · intro v₁ _ v₂ _ heq
      exact mul_left_cancel heq
    · intro w hw
      dsimp [B0, Bset] at hw
      rw [Finset.mem_filter] at hw
      have hw_sort : Sortable cs (L' ++ [s]) w := by
        dsimp [sortSet] at hw
        exact (Finset.mem_filter.mp hw.1).2
      have hdes := isLeftD_simple_mul_of_not cs hw.2
      refine ⟨cs.simple s * w, ?_, by rw [← mul_assoc, simple_mul_simple, one_mul]⟩
      dsimp [A1, A, sortSet]
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, hdes⟩
      rw [Sortable_cons_pos cs L' hdes, ← mul_assoc, simple_mul_simple, one_mul]
      exact hw_sort
  have hL's_nodup : (L' ++ [s]).Nodup := nodup_append_singleton hs hL'
  have hL'_B1 : (sortSet cs L').card ≤ B1.card := by
    refine Finset.card_le_card_of_injOn (fun u => joinR cs (cs.simple s) u) ?_ ?_
    · intro u hu
      have hu_sort : Sortable cs L' u := by
        dsimp [sortSet] at hu
        exact (Finset.mem_filter.mp hu).2
      have hu' : Sortable cs (L' ++ [s]) u := by
        simpa using sortable_insert_unused cs s L'.length (cs.length u) L' [] u (by simp) rfl
          (by simpa using hs) (by simpa using hu_sort)
      have hs' : Sortable cs (L' ++ [s]) (cs.simple s) := sortable_simple_last cs s L' hs
      dsimp [B1, Bset, sortSet]
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, sortable_joinR cs hL's_nodup hs' hu'⟩,
        (simple_leR_iff cs s _).mp (joinR_spec cs (cs.simple s) u).1⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : Sortable cs L' u₁ := by
        dsimp [sortSet] at hu₁
        exact (Finset.mem_filter.mp hu₁).2
      have h2 : Sortable cs L' u₂ := by
        dsimp [sortSet] at hu₂
        exact (Finset.mem_filter.mp hu₂).2
      have hp₁ := Sortable_inParabolic cs L'.length (cs.length u₁) L' u₁ rfl rfl h1
      have hp₂ := Sortable_inParabolic cs L'.length (cs.length u₂) L' u₂ rfl rfl h2
      have hc := congrArg (proj cs L'.toFinset) heq
      rwa [proj_joinR_simple cs hs_fin hp₁, proj_joinR_simple cs hs_fin hp₂] at hc
  change A.card ≤ Bset.card
  rw [hA_card, hB_card, hA0_eq, hA1_B0]
  omega

lemma sortCard_le_rot1 {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Fintype W] (cs : CoxeterSystem M W) :
    ∀ {L : List B}, L.Nodup → (sortSet cs L).card ≤ (sortSet cs (rot1 L)).card
  | [], _ => le_rfl
  | s :: L', h => sortCard_le_rotate cs s L' (List.nodup_cons.mp h).2 (List.nodup_cons.mp h).1

lemma sortCard_le_rot1_iterate {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Fintype W] (cs : CoxeterSystem M W) :
    ∀ (k : ℕ) {L : List B}, L.Nodup → (sortSet cs L).card ≤ (sortSet cs (rot1^[k] L)).card
  | 0, _, _ => le_rfl
  | k + 1, L, h => by
    rw [Function.iterate_succ_apply]
    exact le_trans (sortCard_le_rot1 cs h) (sortCard_le_rot1_iterate cs k (rot1_nodup h))

lemma sortCard_eq_rotate {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Fintype W] (cs : CoxeterSystem M W)
    (s : B) (L' : List B) (hL' : L'.Nodup) (hs : s ∉ L') :
    (sortSet cs (s :: L')).card = (sortSet cs (L' ++ [s])).card := by
  have hnodup : (s :: L').Nodup := List.nodup_cons.mpr ⟨hs, hL'⟩
  have h1 := sortCard_le_rotate cs s L' hL' hs
  have h2 := sortCard_le_rot1_iterate cs L'.length (rot1_nodup hnodup)
  have hrot : rot1^[L'.length] (rot1 (s :: L')) = s :: L' := by
    rw [← Function.iterate_succ_apply (f := rot1) L'.length (s :: L'), ← Nat.add_one, ← List.length_cons]
    exact rot1_iterate_self (s :: L')
  change (sortSet cs (rot1 (s :: L'))).card ≤ (sortSet cs (rot1^[L'.length] (rot1 (s :: L')))).card at h2
  rw [hrot] at h2
  dsimp [rot1] at h2
  omega

end FanSelS1Main

namespace FanSel

/-- Reading (2007) bijection between `L'`-sortable elements and
`(L' ++ [s])`-sortable elements with left descent `s` via right-weak-order join and parabolic projection. -/
theorem sortable_join_bijection {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L' : List B) (hL' : L'.Nodup) (s : B) (hs : s ∉ L') :
    (∀ u : W, Sortable cs L' u →
      Sortable cs (L' ++ [s]) (joinR cs (cs.simple s) u) ∧
        proj cs L'.toFinset (joinR cs (cs.simple s) u) = u) ∧
    (∀ v' : W, Sortable cs (L' ++ [s]) v' → isLeftD cs v' s →
      Sortable cs L' (proj cs L'.toFinset v') ∧
        joinR cs (cs.simple s) (proj cs L'.toFinset v') = v') := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have hs_fin : s ∉ L'.toFinset := by simpa using hs
  have hL's_nodup : (L' ++ [s]).Nodup := FanSelS1Main.nodup_append_singleton hs hL'
  have hpart1 : ∀ u : W, Sortable cs L' u →
      Sortable cs (L' ++ [s]) (joinR cs (cs.simple s) u) ∧
        proj cs L'.toFinset (joinR cs (cs.simple s) u) = u := by
    intro u hu
    have hu' : Sortable cs (L' ++ [s]) u := by
      simpa using FanSelS1Main.sortable_insert_unused cs s L'.length (cs.length u) L' [] u (by simp) rfl
        (by simpa using hs) (by simpa using hu)
    have hs' : Sortable cs (L' ++ [s]) (cs.simple s) := FanSelS1Main.sortable_simple_last cs s L' hs
    have hp := FanSelS1Main.Sortable_inParabolic cs L'.length (cs.length u) L' u rfl rfl hu
    exact ⟨FanSelS1Main.sortable_joinR cs hL's_nodup hs' hu', FanSelS1Main.proj_joinR_simple cs hs_fin hp⟩
  refine ⟨hpart1, ?_⟩
  let A := FanSelS1Main.sortSet cs (s :: L')
  let Bset := FanSelS1Main.sortSet cs (L' ++ [s])
  let A0 := A.filter (fun v => ¬ isLeftD cs v s)
  let A1 := A.filter (fun v => isLeftD cs v s)
  let B0 := Bset.filter (fun w => ¬ isLeftD cs w s)
  let B1 := Bset.filter (fun w => isLeftD cs w s)
  have hA_card : A.card = A0.card + A1.card := by
    have hAu : A0 ∪ A1 = A := by ext v; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]; tauto
    have hAd : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro v h0 h1; simp only [A0, A1, Finset.mem_filter] at h0 h1; exact h0.2 h1.2
    rw [← hAu, Finset.card_union_of_disjoint hAd]
  have hB_card : Bset.card = B0.card + B1.card := by
    have hBu : B0 ∪ B1 = Bset := by ext w; simp only [B0, B1, Finset.mem_union, Finset.mem_filter]; tauto
    have hBd : Disjoint B0 B1 := by
      rw [Finset.disjoint_left]; intro w h0 h1; simp only [B0, B1, Finset.mem_filter] at h0 h1; exact h0.2 h1.2
    rw [← hBu, Finset.card_union_of_disjoint hBd]
  have hA0_eq : A0 = FanSelS1Main.sortSet cs L' := by
    ext v
    dsimp [A0, A, FanSelS1Main.sortSet]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hv⟩, hnd⟩
      exact ⟨Finset.mem_univ _, ((FanSelS1Main.Sortable_cons_neg cs L' hnd).mp hv).2⟩
    · rintro ⟨_, hv⟩
      have hp := FanSelS1Main.Sortable_inParabolic cs L'.length (cs.length v) L' v rfl rfl hv
      have hnd := FanSelS1Main.not_isLeftD_of_inParabolic cs hp hs_fin
      exact ⟨⟨Finset.mem_univ _, (FanSelS1Main.Sortable_cons_neg cs L' hnd).mpr ⟨hp, hv⟩⟩, hnd⟩
  have hA1_B0 : A1.card = B0.card := by
    refine Finset.card_bij (fun v _ => cs.simple s * v) ?_ ?_ ?_
    · intro v hv
      dsimp [A1, A] at hv
      rw [Finset.mem_filter] at hv
      have hv_sort : Sortable cs (s :: L') v := by
        dsimp [FanSelS1Main.sortSet] at hv
        exact (Finset.mem_filter.mp hv.1).2
      dsimp [B0, Bset, FanSelS1Main.sortSet]
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, (FanSelS1Main.Sortable_cons_pos cs L' hv.2).mp hv_sort⟩,
        FanSelS1Main.not_isLeftD_simple_mul cs hv.2⟩
    · intro v₁ _ v₂ _ heq
      exact mul_left_cancel heq
    · intro w hw
      dsimp [B0, Bset] at hw
      rw [Finset.mem_filter] at hw
      have hw_sort : Sortable cs (L' ++ [s]) w := by
        dsimp [FanSelS1Main.sortSet] at hw
        exact (Finset.mem_filter.mp hw.1).2
      have hdes := FanSelS1Main.isLeftD_simple_mul_of_not cs hw.2
      refine ⟨cs.simple s * w, ?_, by rw [← mul_assoc, FanSelS1.simple_mul_simple, one_mul]⟩
      dsimp [A1, A, FanSelS1Main.sortSet]
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, hdes⟩
      rw [FanSelS1Main.Sortable_cons_pos cs L' hdes, ← mul_assoc, FanSelS1.simple_mul_simple, one_mul]
      exact hw_sort
  have hEq : A.card = Bset.card := FanSelS1Main.sortCard_eq_rotate cs s L' hL' hs
  have hB1_card : B1.card = (FanSelS1Main.sortSet cs L').card := by
    rw [← hA0_eq]; omega
  let f : W → W := fun u => joinR cs (cs.simple s) u
  have him_sub : (FanSelS1Main.sortSet cs L').image f ⊆ B1 := by
    intro v' hv'
    rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
    have hu_sort : Sortable cs L' u := by
      dsimp [FanSelS1Main.sortSet] at hu
      exact (Finset.mem_filter.mp hu).2
    dsimp [B1, Bset, FanSelS1Main.sortSet]
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, (hpart1 u hu_sort).1⟩,
      (FanSelS1.simple_leR_iff cs s _).mp (joinR_spec cs (cs.simple s) u).1⟩
  have hinj : (FanSelS1Main.sortSet cs L' : Set W).InjOn f := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1_sort : Sortable cs L' u₁ := by
      dsimp [FanSelS1Main.sortSet] at hu₁
      exact (Finset.mem_filter.mp hu₁).2
    have h2_sort : Sortable cs L' u₂ := by
      dsimp [FanSelS1Main.sortSet] at hu₂
      exact (Finset.mem_filter.mp hu₂).2
    have h1 := (hpart1 u₁ h1_sort).2
    have h2 := (hpart1 u₂ h2_sort).2
    dsimp [f] at heq
    rw [← h1, ← h2, heq]
  have him_eq : (FanSelS1Main.sortSet cs L').image f = B1 :=
    Finset.eq_of_subset_of_card_le him_sub (by rw [Finset.card_image_of_injOn hinj, hB1_card])
  intro v' hv' hdes
  have hv'_B1 : v' ∈ B1 := by
    dsimp [B1, Bset, FanSelS1Main.sortSet]
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hv'⟩, hdes⟩
  rw [← him_eq, Finset.mem_image] at hv'_B1
  rcases hv'_B1 with ⟨u, hu, rfl⟩
  have hu_sort : Sortable cs L' u := by
    dsimp [FanSelS1Main.sortSet] at hu
    exact (Finset.mem_filter.mp hu).2
  rw [(hpart1 u hu_sort).2]
  exact ⟨hu_sort, rfl⟩

end FanSel

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FanSel

noncomputable def sigmaS {B W : Type} [Group W] {M : CoxeterMatrix B}
    [DecidableEq B] (cs : CoxeterSystem M W) (s : B) (a : B →₀ ℝ) : B →₀ ℝ := by
  classical
  exact if a = -simpleRoot s then simpleRoot s
    else if ∃ j : B, j ≠ s ∧ a = -simpleRoot j then a
    else cs.geometricRepresentation (cs.simple s) a

noncomputable def cl {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) : List B → W → Finset (B →₀ ℝ)
  | [], _ => ∅
  | s :: L', v => by
    classical
    exact if h : isLeftD cs v s then
      (cl cs (L' ++ [s]) (cs.simple s * v)).image (sigmaS cs s)
    else
      insert (-simpleRoot s) (cl cs L' v)
termination_by L v => (L.length, cs.length v)
decreasing_by
  · rw [show (L' ++ [s]).length = (s :: L').length by simp]
    apply Prod.Lex.right
    have h1 := (CoxeterSystem.isRightDescent_iff cs).mp h
    have hinv : (cs.simple s)⁻¹ = cs.simple s :=
      inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
    have h2 : cs.length (v⁻¹ * cs.simple s) = cs.length (cs.simple s * v) := by
      rw [← cs.length_inv (cs.simple s * v), mul_inv_rev, hinv]
    rw [h2, cs.length_inv] at h1
    omega
  · exact Prod.Lex.left _ _ (by simp)

namespace FanSelS2Sub

open FanSelS1 FanSelS1.FanSelS1Sub2 FanSelS1Main

variable {B W : Type} [Group W] {M : CoxeterMatrix B}
  [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)

private abbrev V (B : Type) := B →₀ ℝ
private abbrev Weight (B : Type) := V B →ₗ[ℝ] ℝ

private def Supp (L : List B) (x : V B) := ∀ j, j ∉ L.toFinset → x j = 0
private def Fits (L : List B) (p : Weight B) (w : W) :=
  ∀ b ∈ positiveRoots cs, Supp L b →
    (b ∈ Inv cs w → p b ≤ 0) ∧ (b ∉ Inv cs w → 0 ≤ p b)
private def Cell (L : List B) (p : Weight B) (v : W) :=
  ∃ w, piDown cs L w = v ∧ Fits cs L p w

private lemma root_pos (i : B) : simpleRoot i ∈ positiveRoots cs :=
  ⟨Glue.simpleRoot_mem_roots cs i, isNonneg_single i⟩

private lemma des_mem (s : B) (v : W) : isLeftD cs v s ↔ simpleRoot s ∈ Inv cs v := by
  rw [← simple_leR_iff, leR_iff_Inv_subset, Inv_simple, Finset.singleton_subset_iff]

private lemma neg_self (s : B) :
    cs.geometricRepresentation (cs.simple s) (simpleRoot s) = -simpleRoot s := by
  rw [repr_simple_apply, geometricForm_simpleRoot_self]
  module

private lemma undo (s : B) (w : W) : cs.simple s * (cs.simple s * w) = w := by
  rw [← mul_assoc, simple_mul_simple, one_mul]

private lemma twice (s : B) (v : V B) :
    cs.geometricRepresentation (cs.simple s) (cs.geometricRepresentation (cs.simple s) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply]

private lemma neg_root {b : V B} (h : b ∈ roots cs) : -b ∈ roots cs := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨w * cs.simple i, i, by simp [map_mul, Module.End.mul_apply, neg_self]⟩

private lemma weight_min (p : Weight B) :
    ∃ w : W, ∀ b ∈ positiveRoots cs, b ∈ Inv cs w ↔ p b < 0 := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  let A := Finset.univ.filter fun w : W => ∀ b ∈ Inv cs w, p b < 0
  have ha (w : W) : w ∈ A ↔ ∀ b ∈ Inv cs w, p b < 0 := by simp [A]
  obtain ⟨w, hw, hmax⟩ := A.exists_max_image cs.length
    ⟨1, (ha 1).2 (by simp [Inv_one])⟩
  have hn (i : B) : 0 ≤ p (cs.geometricRepresentation w (simpleRoot i)) := by
    by_cases hd : cs.IsRightDescent w i
    · have hp : -cs.geometricRepresentation w (simpleRoot i) ∈ positiveRoots cs :=
        ⟨neg_root cs (repr_mem_roots cs w (Glue.simpleRoot_mem_roots cs i)),
         nonneg_neg_of_isRightDescent cs w i hd⟩
      have hm : -cs.geometricRepresentation w (simpleRoot i) ∈ Inv cs w := by
        apply mem_Inv.mpr
        refine ⟨hp, ?_⟩
        rw [map_neg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        intro h
        have := h i
        norm_num [simpleRoot] at this
      have := (ha w).1 hw _ hm
      rw [map_neg] at this
      linarith
    · by_contra! hneg
      have hmem : w * cs.simple i ∈ A := by
        apply (ha _).2
        rw [(Inv_mul_simple_of_not_isRightDescent cs w i hd).1]
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hneg
        · exact (ha w).1 hw b hb
      have := hmax _ hmem
      have := (cs.not_isRightDescent_iff).mp hd
      omega
  refine ⟨w, fun b hb => ⟨fun hm => (ha w).1 hw _ hm, ?_⟩⟩
  intro hlt
  by_contra hm
  have hpos : IsNonneg (cs.geometricRepresentation w⁻¹ b) := by
    by_contra h
    exact hm (mem_Inv.mpr ⟨hb, h⟩)
  let d := cs.geometricRepresentation w⁻¹ b
  have he : cs.geometricRepresentation w d = b := by
    dsimp [d]; rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hnn : 0 ≤ p (cs.geometricRepresentation w d) := by
    conv_rhs => rw [fins_eq_sum_simpleRoot d]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hpos i) (hn i)
  rw [he] at hnn
  linarith

private lemma weight_max (p : Weight B) :
    ∃ w : W, ∀ b ∈ positiveRoots cs, b ∈ Inv cs w ↔ p b ≤ 0 := by
  obtain ⟨v, hv⟩ := weight_min cs (-p)
  obtain ⟨t, ht⟩ := FanSelS1.longest_exists cs
  have ht' {b : V B} (hb : b ∈ positiveRoots cs) : b ∈ Inv cs t :=
    FanSelS1.Inv_le_of_leftDescents cs Finset.univ
      (fun i _ => (simple_leR_iff cs i t).1 (ht _)) hb (by simp)
  refine ⟨v * t, fun b hb => ?_⟩
  have hr := repr_mem_roots cs v⁻¹ hb.1
  have e : b ∈ Inv cs (v * t) ↔ b ∉ Inv cs v := by
    rw [mem_Inv, mem_Inv, and_iff_right hb, and_iff_right hb, not_not,
      mul_inv_rev, map_mul, Module.End.mul_apply]
    constructor
    · intro hn
      by_contra hh
      have hm := (mem_Inv.mp (ht' ⟨neg_root cs hr, (neg_isNonneg_iff_not_isNonneg cs hr).2 hh⟩)).2
      rw [map_neg] at hm
      exact hm ((neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs t⁻¹ hr)).2 hn)
    · exact fun hh => (mem_Inv.mp (ht' ⟨hr, hh⟩)).2
  simpa [hv b hb] using e

private lemma simple_sort {L : List B} (hL : L.Nodup) {s : B} (hs : s ∈ L) :
    Sortable cs L (cs.simple s) := by
  apply sortable_of_filter cs L hL {s}
  have hf : L.filter (· ∈ ({s} : Finset B)) = [s] := by
    induction L with
    | nil => simp at hs
    | cons a L ih =>
      rw [List.nodup_cons] at hL
      rcases List.mem_cons.mp hs with he | hm
      · subst a
        simp
        rintro a ha rfl
        exact hL.1 ha
      · have hn : a ≠ s := fun h => hL.1 (h ▸ hm)
        simpa [hn] using ih hL.2 hm
  rw [hf]
  exact sortable_simple_last cs s [] (by simp)

private lemma down_des {L : List B} (hL : L.Nodup) {s : B} (hs : s ∈ L) (w : W) :
    isLeftD cs (piDown cs L w) s ↔ isLeftD cs w s := by
  rw [← simple_leR_iff, ← simple_leR_iff]
  refine ⟨fun h => leR_trans cs h (piDown_leR cs _ _ _ _ rfl rfl), fun h => ?_⟩
  have hm := piDown_mono cs _ _ L _ _ rfl hL rfl h
  rwa [piDown_eq_self cs _ _ _ _ rfl rfl (simple_sort cs hL hs)] at hm

private lemma filter_last {L : List B} {s : B} (hs : s ∉ L) :
    (L ++ [s]).filter (· ∈ L.toFinset) = L := by
  have hl : L.filter (· ∈ L.toFinset) = L :=
    List.filter_eq_self.mpr (by simp)
  simp [List.filter_append, hl, hs]

private lemma down_proj {L : List B} (hL : L.Nodup) {s : B} (hs : s ∉ L) (w : W) :
    proj cs L.toFinset (piDown cs (L ++ [s]) w) = piDown cs L (proj cs L.toFinset w) := by
  let T := L ++ [s]
  have hT : T.Nodup := nodup_append_singleton hs hL
  let v := piDown cs T w
  let x := piDown cs L (proj cs L.toFinset w)
  have hv := piDown_sortable cs _ _ T w rfl rfl
  have hx := piDown_sortable cs _ _ L (proj cs L.toFinset w) rfl rfl
  have hp := proj_sortable cs T hT L.toFinset _ hv
  change Sortable cs ((L ++ [s]).filter _) (proj cs L.toFinset v) at hp
  rw [filter_last hs] at hp
  have hxT := sortable_of_filter cs T hT L.toFinset x (by
    change Sortable cs ((L ++ [s]).filter _) x
    rwa [filter_last hs])
  have hx_le := piDown_leR cs _ _ L (proj cs L.toFinset w) rfl rfl
  have hw : leR cs x w := leR_trans cs hx_le (FanSelS1Main.proj_leR cs _ _)
  have h1 := piDown_mono cs _ _ T x w rfl hT rfl hw
  rw [piDown_eq_self cs _ _ T x rfl rfl hxT] at h1
  have h2 := piDown_mono cs _ _ L _ _ rfl hL rfl
    (FanSelS1Main.proj_mono cs L.toFinset (piDown_leR cs _ _ T w rfl rfl))
  change leR cs (piDown cs L (proj cs L.toFinset v)) x at h2
  rw [piDown_eq_self cs _ _ _ _ rfl rfl hp] at h2
  apply FanSelS1Main.leR_antisymm cs h2
  have hm := FanSelS1Main.proj_mono cs L.toFinset h1
  rwa [proj_eq_self cs (inParabolic_of_sortable' cs hx)] at hm

private lemma supp_simple {L : List B} {i : B} (h : i ∈ L) : Supp L (simpleRoot i : V B) := by
  intro j hj
  have hn : j ≠ i := fun he => hj (he ▸ List.mem_toFinset.mpr h)
  simp [simpleRoot, Finsupp.single_eq_of_ne hn]

private lemma supp_rot (s : B) (L : List B) (b : V B) :
    Supp (L ++ [s]) b ↔ Supp (s :: L) b := by
  have he : (L ++ [s]).toFinset = (s :: L).toFinset := by ext j; simp
  simp only [Supp, he]

private lemma supp_refl {L : List B} {s : B} (hs : s ∈ L) (b : V B) :
    Supp L (cs.geometricRepresentation (cs.simple s) b) ↔ Supp L b := by
  unfold Supp
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  rw [repr_simple_apply_ne cs (show j ≠ s from fun he => hj (he ▸ List.mem_toFinset.mpr hs))]

private lemma supp_mono {L T : List B} (h : ∀ i ∈ L, i ∈ T) {b : V B}
    (hb : Supp L b) : Supp T b :=
  fun j hj => hb j (fun hmem => hj (List.mem_toFinset.mpr (h j (List.mem_toFinset.mp hmem))))

private lemma fits_proj (L : List B) (p : Weight B) (w : W) :
    Fits cs L p (proj cs L.toFinset w) ↔ Fits cs L p w := by
  unfold Fits
  apply forall_congr'; intro b
  apply forall_congr'; intro hb
  apply forall_congr'; intro h
  unfold Supp at h
  rw [FanSelS1Main.mem_Inv_proj, and_iff_left h]

private lemma fits_congr {L : List B} {p q : Weight B} {w : W}
    (he : ∀ b, Supp L b → p b = q b) : Fits cs L p w ↔ Fits cs L q w := by
  unfold Fits
  apply forall_congr'; intro b
  apply forall_congr'; intro hb
  apply forall_congr'; intro h
  rw [he b h]

private lemma cell_congr {L : List B} {p q : Weight B} {v : W}
    (he : ∀ b, Supp L b → p b = q b) : Cell cs L p v ↔ Cell cs L q v := by
  unfold Cell
  exact exists_congr fun _ => and_congr_right fun _ => fits_congr cs he

private lemma down_par (L : List B) (hL : L.Nodup) (w : W) :
    piDown cs L (proj cs L.toFinset w) = piDown cs L w := by
  have hv := piDown_sortable cs _ _ L w rfl rfl
  have h1 := FanSelS1Main.proj_mono cs L.toFinset (piDown_leR cs _ _ L w rfl rfl)
  rw [proj_eq_self cs (inParabolic_of_sortable' cs hv)] at h1
  have h2 := piDown_mono cs _ _ L _ _ rfl hL rfl h1
  rw [piDown_eq_self cs _ _ _ _ rfl rfl hv] at h2
  exact FanSelS1Main.leR_antisymm cs
    (piDown_mono cs _ _ L _ _ rfl hL rfl (FanSelS1Main.proj_leR cs _ _)) h2

private lemma proj_single {w : W} {s : B} (hn : ¬isLeftD cs w s) :
    proj cs {s} w = 1 := by
  by_contra he
  obtain ⟨j, hj⟩ := FanSelS1.exists_leftDescent_of_ne_one cs he
  have hjs : j = s := by
    by_contra h
    exact not_isLeftD_of_inParabolic cs (FanSelS1Main.proj_inParabolic cs {s} w) (by simpa using h) hj
  subst j
  exact (not_isLeftD_of_leR cs (FanSelS1Main.proj_leR cs _ _) hn) hj

private lemma join_nondes {x y : W} {s : B} (hx : ¬isLeftD cs x s) (hy : ¬isLeftD cs y s) :
    ¬isLeftD cs (joinR cs x y) s := by
  intro hd
  have hm := FanSelS1Main.proj_mono cs {s} ((simple_leR_iff cs s _).2 hd)
  rw [proj_eq_self cs (inParabolic_simple cs (Finset.mem_singleton_self s)),
    proj_joinR, proj_single cs hx, proj_single cs hy, joinR_one_left] at hm
  exact not_isLeftD_one cs s ((simple_leR_iff cs _ _).1 hm)

private def Side (d : Prop) (a : ℝ) := (d → a ≤ 0) ∧ (¬d → 0 ≤ a)

private lemma lift_fit {L : List B} {s : B} (hs : s ∉ L) (p : Weight B)
    (d : Prop) (hd : Side d (p (simpleRoot s))) {t : W}
    (hpar : inParabolic cs L.toFinset t) (hf : Fits cs L p t) (T : List B) :
    ∃ w, proj cs L.toFinset w = t ∧ (isLeftD cs w s ↔ d) ∧ Fits cs T p w := by
  classical
  obtain ⟨lo, hl⟩ := weight_min cs p
  obtain ⟨hi, hh⟩ := weight_max cs p
  have hlh : leR cs lo hi := (leR_iff_Inv_subset cs _ _).2 fun b hb =>
    (hh b (mem_Inv.mp hb).1).2 (((hl b (mem_Inv.mp hb).1).1 hb).le)
  have hth : leR cs t hi := (leR_iff_Inv_subset cs _ _).2 fun b hb =>
    (hh b (mem_Inv.mp hb).1).2 ((hf b (mem_Inv.mp hb).1 (Inv_subset_of_inParabolic cs _ hpar hb)).1 hb)
  have hlp : leR cs (proj cs L.toFinset lo) t := by
    rw [leR_iff_Inv_subset]
    intro b hb
    obtain ⟨hm, hs'⟩ := (FanSelS1Main.mem_Inv_proj cs _ _ _).1 hb
    by_contra hn
    exact ((hl b (mem_Inv.mp hm).1).1 hm).not_ge ((hf b (mem_Inv.mp hm).1 hs').2 hn)
  let z := joinR cs lo t
  have hz : proj cs L.toFinset z = t := by
    dsimp [z]; rw [proj_joinR, proj_eq_self cs hpar]
    exact FanSelS1Main.leR_antisymm cs ((joinR_spec cs _ _).2.2 _ hlp (leR_refl cs _))
      (joinR_spec cs _ _).2.1
  have hzh : leR cs z hi := (joinR_spec cs _ _).2.2 _ hlh hth
  have hfit {w : W} (hw : leR cs lo w) (hw' : leR cs w hi) : Fits cs T p w := by
    intro b hb _
    exact ⟨fun hm => (hh b hb).1 ((leR_iff_Inv_subset cs _ _).1 hw' hm),
      fun hn => le_of_not_gt (fun hp => hn ((leR_iff_Inv_subset cs _ _).1 hw ((hl b hb).2 hp)))⟩
  by_cases h : d
  · let w := joinR cs (cs.simple s) z
    have hp : proj cs L.toFinset w = t := by
      dsimp [w]; rw [proj_joinR, proj_simple_of_not_mem cs (by simpa using hs), joinR_one_left, hz]
    have hsh := (des_mem cs s hi).2 ((hh _ (root_pos cs s)).2 (hd.1 h))
    exact ⟨w, hp, iff_of_true ((simple_leR_iff cs _ _).1 (joinR_spec cs _ _).1) h,
      hfit (leR_trans cs (joinR_spec cs lo t).1 (joinR_spec cs _ z).2.1)
        ((joinR_spec cs _ _).2.2 _ ((simple_leR_iff cs s hi).2 hsh) hzh)⟩
  · have hlo : ¬isLeftD cs lo s := fun hy =>
      ((hl _ (root_pos cs s)).1 ((des_mem cs s lo).1 hy)).not_ge (hd.2 h)
    exact ⟨z, hz, iff_of_false (join_nondes cs hlo (not_isLeftD_of_inParabolic cs hpar
      (by simpa using hs))) h, hfit (joinR_spec cs lo t).1 hzh⟩

private lemma cut_cell {L T : List B} (hL : L.Nodup) {s : B} (hs : s ∉ L)
    (hst : s ∈ T) (hsub : ∀ i ∈ L, i ∈ T) (u v : W) (d : Prop)
    (hdown : ∀ w, piDown cs T w = v ↔ (isLeftD cs w s ↔ d) ∧
      piDown cs L (proj cs L.toFinset w) = u) (p : Weight B) :
    Cell cs T p v ↔ Side d (p (simpleRoot s)) ∧ Cell cs L p u := by
  constructor
  · rintro ⟨w, hw, hf⟩
    obtain ⟨h1, h2⟩ := (hdown w).1 hw
    have h3 := hf _ (root_pos cs s) (supp_simple hst)
    rw [← des_mem, h1] at h3
    exact ⟨h3, _, h2, (fits_proj cs L p w).2 fun b hb hh => hf b hb (supp_mono hsub hh)⟩
  · rintro ⟨hside, w, hw, hf⟩
    obtain ⟨y, hp, hd, hy⟩ := lift_fit cs hs p d hside
      (FanSelS1Main.proj_inParabolic cs L.toFinset w) ((fits_proj cs L p w).2 hf) T
    exact ⟨y, (hdown y).2 ⟨hd, by rwa [hp, down_par cs L hL]⟩, hy⟩

private lemma cut_first {L : List B} (hL : L.Nodup) {s : B} (hs : s ∉ L)
    {u : W} (hu : ¬isLeftD cs u s) (p : Weight B) :
    Cell cs (s :: L) p u ↔ 0 ≤ p (simpleRoot s) ∧ Cell cs L p u := by
  have h := cut_cell cs hL hs (List.mem_cons_self (a := s) (l := L))
    (fun i hi => List.mem_cons_of_mem s hi) u u False (fun w => by
      have hdes := down_des cs (List.nodup_cons.mpr ⟨hs,hL⟩) List.mem_cons_self w
      by_cases hd : isLeftD cs w s
      · simp [hd, show piDown cs (s :: L) w ≠ u from fun he => hu (he ▸ hdes.2 hd)]
      · simp [hd, piDown_cons_neg cs L hd]) p
  simpa [Side] using h

private lemma cut_last {L : List B} (hL : L.Nodup) {s : B} (hs : s ∉ L)
    {u : W} (hu : Sortable cs L u) (p : Weight B) :
    Cell cs (L ++ [s]) p (joinR cs (cs.simple s) u) ↔ p (simpleRoot s) ≤ 0 ∧ Cell cs L p u := by
  have hh := sortable_join_bijection cs L hL s hs
  have h := cut_cell cs hL hs (T := L ++ [s]) (by simp) (fun i hi => by simp [hi]) u
    (joinR cs (cs.simple s) u) True (fun w => by
      have hdes := down_des cs (nodup_append_singleton hs hL) (s := s) (by simp) w
      have hdj := (simple_leR_iff cs s _).1 (joinR_spec cs (cs.simple s) u).1
      rw [← down_proj cs hL hs w]
      constructor
      · intro he
        exact ⟨iff_of_true (hdes.1 (he ▸ hdj)) trivial, he ▸ (hh.1 u hu).2⟩
      · rintro ⟨hd, hp⟩
        have he := (hh.2 _ (piDown_sortable cs _ _ _ _ rfl rfl) (hdes.2 (hd.2 trivial))).2
        rwa [hp, eq_comm] at he) p
  simpa [Side] using h

private lemma fit_signed (L : List B) (p : Weight B) (w : W) :
    Fits cs L p w ↔ ∀ b ∈ roots cs, Supp L b →
      IsNonneg (cs.geometricRepresentation w⁻¹ b) → 0 ≤ p b := by
  have hneg {b : V B} : Supp L (-b) ↔ Supp L b := by simp [Supp]
  constructor
  · intro h b hb hs hn
    rcases root_dichotomy cs hb with hp | hp
    · exact (h b ⟨hb, hp⟩ hs).2 (fun hm => (mem_Inv.mp hm).2 hn)
    · have hm : -b ∈ Inv cs w := mem_Inv.mpr ⟨⟨neg_root cs hb, hp⟩, by
        rw [map_neg, neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs _ hb), not_not]
        exact hn⟩
      simpa using (h (-b) (mem_Inv.mp hm).1 (hneg.2 hs)).1 hm
  · intro h b hb hs
    constructor
    · intro hm
      have hn := (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs _ hb.1)).2 (mem_Inv.mp hm).2
      have := h (-b) (neg_root cs hb.1) (hneg.2 hs) (by rwa [map_neg])
      simpa using this
    · intro hm
      apply h b hb.1 hs
      by_contra hn
      exact hm (mem_Inv.mpr ⟨hb, hn⟩)

private lemma fits_rotate {L : List B} {s : B} {p q : Weight B}
    (h : ∀ x, Supp (s :: L) x → q (cs.geometricRepresentation (cs.simple s) x) = p x)
    (w : W) : Fits cs (s :: L) p w ↔ Fits cs (L ++ [s]) q (cs.simple s * w) := by
  rw [fit_signed, fit_signed]
  have hs := supp_refl cs (L := s :: L) (s := s) List.mem_cons_self
  constructor
  · intro hf b hb hbS hn
    have hS := (hs b).2 ((supp_rot s L b).1 hbS)
    have hh := h _ hS
    rw [twice] at hh
    rw [hh]
    exact hf _ (repr_mem_roots cs _ hb) hS (by simpa only [mul_inv_rev, simple_inv,
      map_mul, Module.End.mul_apply] using hn)
  · intro hf b hb hbS hn
    rw [← h b hbS]
    exact hf _ (repr_mem_roots cs _ hb) ((supp_rot s L _).2 ((hs b).2 hbS)) (by
      simpa only [mul_inv_rev, simple_inv, map_mul, Module.End.mul_apply, twice] using hn)

private lemma cell_rotate {L : List B} {s : B} (hL : (s :: L).Nodup) {p q : Weight B}
    (h : ∀ x, Supp (s :: L) x → q (cs.geometricRepresentation (cs.simple s) x) = p x)
    {v : W} (hv : isLeftD cs v s) :
    Cell cs (s :: L) p v ↔ Cell cs (L ++ [s]) q (cs.simple s * v) := by
  have hnd := nodup_append_singleton (List.nodup_cons.mp hL).1 (List.nodup_cons.mp hL).2
  constructor
  · rintro ⟨w, hw, hf⟩
    have hd := (down_des cs hL List.mem_cons_self w).1 (hw ▸ hv)
    rw [piDown_cons_pos cs L hd] at hw
    exact ⟨_, by rw [← hw, undo], (fits_rotate cs h w).1 hf⟩
  · rintro ⟨w, hw, hf⟩
    have hn : ¬isLeftD cs w s := fun hd =>
      not_isLeftD_simple_mul cs hv (hw ▸ (down_des cs hnd (by simp) w).2 hd)
    have hd := isLeftD_simple_mul_of_not cs hn
    refine ⟨cs.simple s * w, ?_, (fits_rotate cs h _).2 (by rwa [undo])⟩
    rw [piDown_cons_pos cs L hd, undo, hw, undo]

private lemma cell_side {L : List B} (hL : L.Nodup) {s : B} (hs : s ∈ L)
    {p : Weight B} {v : W} (h : Cell cs L p v) : Side (isLeftD cs v s) (p (simpleRoot s)) := by
  obtain ⟨w, rfl, hf⟩ := h
  have hh := hf _ (root_pos cs s) (supp_simple hs)
  simpa only [Side, down_des cs hL hs w, des_mem cs s w] using hh

private noncomputable def coord (i : B) : Weight B where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def skew (M : CoxeterMatrix B) (L : List B) (b : V B) : Weight B where
  toFun := omega M L b
  map_add' x y := by
    induction L with
    | nil => simp [omega]
    | cons s L ih =>
      simp only [omega, ih, Finsupp.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      ring
  map_smul' r x := by
    induction L with
    | nil => simp [omega]
    | cons s L ih =>
      simp only [omega, ih, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_assoc, ← Finset.mul_sum, mul_add, mul_sub]
      ring

private noncomputable def euler (M : CoxeterMatrix B) (L : List B) (b : V B) : Weight B :=
  skew M L b - M.geometricForm b

private noncomputable def ray (M : CoxeterMatrix B) (L : List B) (b : V B) : Weight B := by
  classical
  exact if h : ∃ i : B, b = -simpleRoot i then coord h.choose else euler M L b

private lemma neg_inj {i j : B} (h : (-simpleRoot i : V B) = -simpleRoot j) : i = j := by
  by_contra hn
  have he := congrArg (fun x : V B => x i) h
  simp [simpleRoot, Finsupp.single_eq_of_ne hn] at he

private lemma ray_neg (L : List B) (i : B) : ray M L (-simpleRoot i) = coord i := by
  classical
  have h : ∃ j : B, (-simpleRoot i : V B) = -simpleRoot j := ⟨i, rfl⟩
  rw [ray, dif_pos h, ← neg_inj h.choose_spec]

private lemma pos_ne_neg {b : V B} (hb : IsNonneg b) (i : B) : b ≠ -simpleRoot i := by
  rintro rfl
  have := hb i
  norm_num [simpleRoot] at this

private lemma ray_pos {b : V B} (hb : IsNonneg b) (L : List B) (x : V B) :
    ray M L b x = omega M L b x - M.geometricForm b x := by
  have h : ¬∃ j : B, b = -simpleRoot j := fun ⟨j, hj⟩ => pos_ne_neg hb j hj
  rw [ray, dif_neg h]
  rfl

private def Valid (L : List B) (b : V B) :=
  Supp L b ∧ (b ∈ positiveRoots cs ∨ ∃ j : B, b = -simpleRoot j)

private def Selected (L : List B) (v : W) (b : V B) :=
  Valid cs L b ∧ Cell cs L (ray M L b) v

private lemma sig_neg (s : B) : sigmaS cs s (-simpleRoot s) = simpleRoot s := by simp [sigmaS]
private lemma sig_other {s j : B} (h : j ≠ s) : sigmaS cs s (-simpleRoot j) = -simpleRoot j := by
  rw [sigmaS, if_neg (fun he => h (neg_inj he)), if_pos ⟨j,h,rfl⟩]
private lemma sig_pos {b : V B} (h : IsNonneg b) (s : B) :
    sigmaS cs s b = cs.geometricRepresentation (cs.simple s) b := by
  simp [sigmaS, pos_ne_neg h]

private lemma valid_rot {L : List B} {s : B} {b : V B} (h : Valid cs (s :: L) b) :
    Valid cs (L ++ [s]) (sigmaS cs s b) ∧ sigmaS cs s (sigmaS cs s b) = b := by
  obtain ⟨hs, hp | ⟨j, rfl⟩⟩ := h
  · rw [sig_pos cs hp.2]
    have hS := (supp_rot s L _).2 ((supp_refl cs (s := s) List.mem_cons_self b).2 hs)
    by_cases he : b = simpleRoot s
    · subst b
      rw [neg_self] at *
      exact ⟨⟨hS, Or.inr ⟨s, rfl⟩⟩, sig_neg cs s⟩
    · have hh := (simple_apply_posRoot_of_ne cs hp he).1
      exact ⟨⟨hS, Or.inl hh⟩, by rw [sig_pos cs hh.2, twice]⟩
  · by_cases he : j = s
    · subst j
      rw [sig_neg, sig_pos cs (isNonneg_single s), neg_self]
      exact ⟨⟨(supp_rot s L _).2 (supp_simple List.mem_cons_self), Or.inl (root_pos cs s)⟩, rfl⟩
    · rw [sig_other cs he, sig_other cs he]
      exact ⟨⟨(supp_rot s L _).2 hs, Or.inr ⟨j,rfl⟩⟩,rfl⟩

private lemma valid_back {L : List B} {s : B} {b : V B} (h : Valid cs (L ++ [s]) b) :
    Valid cs (s :: L) (sigmaS cs s b) ∧ sigmaS cs s (sigmaS cs s b) = b := by
  have hh := valid_rot cs (s := s) (L := L) (b := b) ⟨(supp_rot s L b).1 h.1, h.2⟩
  exact ⟨⟨(supp_rot s L _).1 hh.1.1, hh.1.2⟩, hh.2⟩

private lemma geom_head {L : List B} {s : B} (hs : s ∉ L) {x : V B}
    (hx : Supp (s :: L) x) :
    M.geometricForm (simpleRoot s) x =
      x s + ∑ k ∈ L.toFinset, x k * M.geometricForm (simpleRoot s) (simpleRoot k) := by
  rw [geometricForm_simpleRoot_eq_sum s (insert s L.toFinset) x (by simpa [Supp] using hx),
    Finset.sum_insert (by simpa using hs), geometricForm_simpleRoot_self, mul_one]

private lemma zero_on_tail {L : List B} {s : B} (hs : s ∉ L) :
    ∀ i ∈ L.toFinset, (simpleRoot s : V B) i = 0 := by
  intro i hi
  simp [simpleRoot, Finsupp.single_eq_of_ne (show i ≠ s from fun h => hs (h ▸ List.mem_toFinset.mp hi))]

private lemma first_eval {L : List B} {s : B} (hs : s ∉ L) {b : V B}
    (hb : IsNonneg b) (hS : Supp (s :: L) b) :
    ray M (s :: L) b (simpleRoot s) = -b s := by
  have hz := zero_on_tail hs
  rw [ray_pos hb, omega, omega_zero_right M L _ _ hz, Finset.sum_eq_zero
    (fun i hi => by rw [hz i hi, zero_mul]), Glue.geometricForm_comm b, geom_head hs hS]
  simp only [simpleRoot, Finsupp.single_eq_same, mul_zero, zero_add, one_mul, zero_sub,
    mul_neg, Finset.sum_neg_distrib]
  ring

private lemma first_simple {L : List B} {s : B} (hs : s ∉ L) {x : V B}
    (hx : Supp (s :: L) x) :
    ray M (s :: L) (simpleRoot s) x = (cs.geometricRepresentation (cs.simple s) x) s := by
  have hz := zero_on_tail hs
  have h0 : (∑ i ∈ L.toFinset, (simpleRoot s : V B) i * (-M.geometricForm (simpleRoot s) (simpleRoot i))) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])
  rw [ray_pos (isNonneg_single s), omega, omega_zero_left M L _ _ hz, h0,
    repr_simple_apply, geom_head hs hx]
  simp only [simpleRoot, Finsupp.single_eq_same, mul_zero, zero_add, one_mul, sub_zero,
    mul_neg, Finset.sum_neg_distrib, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, mul_one]
  ring

private lemma last_simple {L : List B} (hL : L.Nodup) {s : B} (hs : s ∉ L) {x : V B}
    (hx : Supp (s :: L) x) : ray M (L ++ [s]) (simpleRoot s) x = -x s := by
  have hz := zero_on_tail hs
  rw [ray_pos (isNonneg_single s), omega_append_single M L hL s hs,
    omega_zero_left M L _ _ hz, Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul]),
    geom_head hs hx]
  simp only [show (simpleRoot s : V B) s = 1 by simp [simpleRoot], one_mul, zero_add, zero_sub, mul_neg,
    Finset.sum_neg_distrib, neg_neg]
  simp only [Glue.geometricForm_comm (simpleRoot s)]
  ring

private lemma weight_rot {L : List B} {s : B} (hL : (s :: L).Nodup) {b : V B}
    (hv : Valid cs (s :: L) b) (hne : b ≠ -simpleRoot s) {x : V B} (hx : Supp (s :: L) x) :
    ray M (L ++ [s]) (sigmaS cs s b) (cs.geometricRepresentation (cs.simple s) x) =
      ray M (s :: L) b x := by
  obtain ⟨hS, hp | ⟨j, rfl⟩⟩ := hv
  · by_cases he : b = simpleRoot s
    · subst b
      rw [sig_pos cs (isNonneg_single s), neg_self, ray_neg, first_simple cs (List.nodup_cons.mp hL).1 hx]
      rfl
    · have hp' := (simple_apply_posRoot_of_ne cs hp he).1
      rw [sig_pos cs hp.2, ray_pos hp'.2, ray_pos hp.2, omega_shift cs s L hL b x hS hx,
        Glue.geometricForm_geometricRepresentation]
  · have hj : j ≠ s := fun h => hne (h ▸ rfl)
    rw [sig_other cs hj, ray_neg, ray_neg]
    exact repr_simple_apply_ne cs hj x

private lemma cell_flat {L : List B} {u : W} (hu : Sortable cs L u)
    {p : Weight B} (h : ∀ x, Supp L x → p x = 0) : Cell cs L p u :=
  ⟨u, piDown_eq_self cs _ _ _ _ rfl rfl hu, fun b _ hb => by simp [h b hb]⟩

private lemma supp_head {L : List B} {s : B} {b : V B} (h : Supp (s :: L) b)
    (hz : b s = 0) : Supp L b := by
  intro j hj
  by_cases he : j = s
  · exact he ▸ hz
  · exact h j (by simp [he, hj])

private lemma weight_restrict {L : List B} {s : B} (hs : s ∉ L) {b : V B}
    (hb : Valid cs L b) {x : V B} (hx : Supp L x) : ray M (s :: L) b x = ray M L b x := by
  obtain ⟨hh, hp | ⟨j,rfl⟩⟩ := hb
  · rw [ray_pos hp.2, ray_pos hp.2, omega, hh s (by simpa using hs), hx s (by simpa using hs)]
    ring
  · rw [ray_neg, ray_neg]

private lemma first_nonneg_iff {L : List B} {s : B} (hs : s ∉ L) {b : V B}
    (h : Valid cs (s :: L) b) (hn : b ≠ -simpleRoot s) :
    (0 ≤ ray M (s :: L) b (simpleRoot s) ↔ Supp L b) ∧
      ray M (s :: L) b (simpleRoot s) ≤ 0 := by
  obtain ⟨hS, hp | ⟨j,rfl⟩⟩ := h
  · rw [first_eval hs hp.2 hS]
    have hpos := hp.2 s
    exact ⟨⟨fun hx => supp_head hS (by linarith), fun h => by rw [h s (by simpa using hs)]; simp⟩,
      by linarith⟩
  · have hj : j ≠ s := fun h => hn (h ▸ rfl)
    have he : (simpleRoot s : V B) j = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne hj]
    have he' : (-simpleRoot j : V B) s = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne hj.symm]
    rw [ray_neg]
    change (0 ≤ (simpleRoot s : V B) j ↔ _) ∧ (simpleRoot s : V B) j ≤ 0
    rw [he]
    exact ⟨iff_of_true le_rfl (supp_head hS he'), le_rfl⟩

private lemma sel_first {L : List B} (hL : L.Nodup) {s : B} (hs : s ∉ L)
    {u : W} (hu : Sortable cs L u) (hn : ¬isLeftD cs u s) (b : V B) :
    Selected cs (s :: L) u b ↔ b = -simpleRoot s ∨ Selected cs L u b := by
  by_cases hb : b = -simpleRoot s
  · subst b
    have hsneg : Supp (s :: L) (-simpleRoot s : V B) := by
      simpa [Supp] using (supp_simple (i := s) (L := s :: L) List.mem_cons_self)
    have hcell := cell_flat cs hu (p := coord s) (fun _ hx => hx s (by simpa using hs))
    refine iff_of_true ⟨⟨hsneg, Or.inr ⟨s,rfl⟩⟩, ?_⟩ (Or.inl rfl)
    rw [ray_neg, cut_first cs hL hs hn]
    exact ⟨by change 0 ≤ (simpleRoot s : V B) s; simp [simpleRoot], hcell⟩
  · simp only [hb, false_or]
    constructor
    · rintro ⟨hV,hC⟩
      obtain ⟨ha,hc⟩ := (cut_first cs hL hs hn _).1 hC
      have hv : Valid cs L b := ⟨(first_nonneg_iff cs hs hV hb).1.1 ha,hV.2⟩
      exact ⟨hv, (cell_congr cs (fun _ h => weight_restrict cs hs hv h)).1 hc⟩
    · rintro ⟨hv,hc⟩
      have hv' : Valid cs (s :: L) b := ⟨supp_mono (fun _ h => List.mem_cons_of_mem s h) hv.1,hv.2⟩
      exact ⟨hv', (cut_first cs hL hs hn _).2 ⟨(first_nonneg_iff cs hs hv' hb).1.2 hv.1,
        (cell_congr cs (fun _ h => weight_restrict cs hs hv h)).2 hc⟩⟩

private lemma sel_rotate {L : List B} {s : B} (hL : (s :: L).Nodup) {v : W}
    (hd : isLeftD cs v s) {b : V B} (hb : Valid cs (s :: L) b) :
    Selected cs (s :: L) v b ↔ Selected cs (L ++ [s]) (cs.simple s * v) (sigmaS cs s b) := by
  have hV := (valid_rot cs hb).1
  simp only [Selected, hb, hV, true_and]
  by_cases he : b = -simpleRoot s
  · subst b
    rw [sig_neg, ray_neg]
    have hx : Supp (s :: L) (simpleRoot s : V B) := supp_simple List.mem_cons_self
    have hl := List.nodup_cons.mp hL
    have hnd := nodup_append_singleton hl.1 hl.2
    apply iff_of_false
    · intro hc
      have hh := (cell_side cs hL List.mem_cons_self hc).1 hd
      change (simpleRoot s : V B) s ≤ 0 at hh
      norm_num [simpleRoot] at hh
    · intro hc
      have hh := (cell_side cs hnd (s := s) (by simp) hc).2 (not_isLeftD_simple_mul cs hd)
      rw [last_simple hl.2 hl.1 hx] at hh
      norm_num [simpleRoot] at hh
  · exact cell_rotate cs hL (fun x hx => weight_rot cs hL hb he hx) hd

private lemma sel_join {L : List B} (hL : L.Nodup) {s : B} (hs : s ∉ L)
    {u : W} (hu : Sortable cs L u) {b : V B} (hb : Valid cs (s :: L) b) :
    Selected cs (L ++ [s]) (joinR cs (cs.simple s) u) (sigmaS cs s b) ↔ Selected cs (s :: L) u b := by
  have hn := not_isLeftD_of_inParabolic cs (inParabolic_of_sortable' cs hu) (s := s) (by simpa using hs)
  have hV := (valid_rot cs hb).1
  have hx : Supp (s :: L) (simpleRoot s : V B) := supp_simple List.mem_cons_self
  have hnd := List.nodup_cons.mpr ⟨hs,hL⟩
  by_cases he : b = -simpleRoot s
  · subst b
    have hr := (sel_first cs hL hs hu hn (-simpleRoot s)).2 (Or.inl rfl)
    refine iff_of_true ⟨hV, ?_⟩ hr
    rw [sig_neg, cut_last cs hL hs hu]
    constructor
    · rw [last_simple hL hs hx]
      norm_num [simpleRoot]
    · apply cell_flat cs hu
      intro x h
      rw [last_simple hL hs (supp_mono (fun _ h => List.mem_cons_of_mem s h) h),
        h s (by simpa using hs), neg_zero]
  · let p := ray M (s :: L) b
    let q := ray M (L ++ [s]) (sigmaS cs s b)
    have trans (x : V B) (hx' : Supp (s :: L) x) :
        q (cs.geometricRepresentation (cs.simple s) x) = p x := weight_rot cs hnd hb he hx'
    have hsign := trans (simpleRoot s) hx
    rw [neg_self, map_neg] at hsign
    have hle : p (simpleRoot s) ≤ 0 := (first_nonneg_iff cs hs hb he).2
    have hrest (h : 0 ≤ p (simpleRoot s)) : Cell cs L q u ↔ Cell cs L p u := by
      have heq : q (simpleRoot s) = 0 := by linarith
      apply cell_congr cs
      intro x hX
      have hh := trans x (supp_mono (fun _ h => List.mem_cons_of_mem s h) hX)
      rwa [repr_simple_apply, map_sub, map_smul, smul_eq_mul, heq, mul_zero, sub_zero] at hh
    simp only [Selected, hb, hV, true_and, cut_first cs hL hs hn, cut_last cs hL hs hu]
    change (q (simpleRoot s) ≤ 0 ∧ Cell cs L q u) ↔ 0 ≤ p (simpleRoot s) ∧ Cell cs L p u
    constructor
    · rintro ⟨h,hc⟩
      have h' : 0 ≤ p (simpleRoot s) := by linarith
      exact ⟨h', (hrest h').1 hc⟩
    · rintro ⟨h,hc⟩
      exact ⟨by linarith, (hrest h).2 hc⟩

private lemma valid_nil (b : V B) : ¬ Valid cs [] b := by
  rintro ⟨h,hp | ⟨i,rfl⟩⟩
  · apply root_ne_zero cs hp.1
    ext j
    exact h j (by simp)
  · have hh := h i (by simp)
    norm_num [simpleRoot] at hh

private lemma cl_spec (L : List B) (hL : L.Nodup) (v : W) (hv : Sortable cs L v) (b : V B) :
    b ∈ cl cs L v ↔ Selected cs L v b := by
  classical
  cases L with
  | nil =>
    simp only [cl, Finset.notMem_empty, false_iff]
    exact fun h => valid_nil cs b h.1
  | cons s L =>
    have hl := List.nodup_cons.mp hL
    by_cases hd : isLeftD cs v s
    · have ht := (Sortable_cons_pos cs L hd).1 hv
      have hnd := nodup_append_singleton hl.1 hl.2
      rw [cl, dif_pos hd, Finset.mem_image]
      constructor
      · rintro ⟨a,ha,rfl⟩
        have hr := (cl_spec (L ++ [s]) hnd (cs.simple s * v) ht a).1 ha
        have hh := valid_back cs hr.1
        exact (sel_rotate cs hL hd hh.1).2 (by rwa [hh.2])
      · intro h
        have hh := valid_rot cs h.1
        exact ⟨_, (cl_spec (L ++ [s]) hnd (cs.simple s * v) ht _).2 ((sel_rotate cs hL hd h.1).1 h),
          hh.2⟩
    · have ht := ((Sortable_cons_neg cs L hd).1 hv).2
      rw [cl, dif_neg hd, Finset.mem_insert, sel_first cs hl.2 hl.1 ht hd b, cl_spec L hl.2 v ht b]
termination_by (L.length, cs.length v)
decreasing_by
  all_goals subst_vars
  · apply Prod.Lex.right' _ (by simp)
    have hh := (isLeftD_iff_length_add cs _ _).1 hd
    omega
  · apply Prod.Lex.right' _ (by simp)
    have hh := (isLeftD_iff_length_add cs _ _).1 hd
    omega
  · exact Prod.Lex.left _ _ (by simp)

lemma join_cluster (L : List B) (hL : L.Nodup) (s : B) (hs : s ∉ L) (u : W)
    (hu : Sortable cs L u) :
    cl cs (L ++ [s]) (joinR cs (cs.simple s) u) =
      (insert (-simpleRoot s) (cl cs L u)).image (sigmaS cs s) := by
  classical
  have hv := ((sortable_join_bijection cs L hL s hs).1 u hu).1
  have hn := not_isLeftD_of_inParabolic cs (inParabolic_of_sortable' cs hu) (s := s) (by simpa using hs)
  ext a
  rw [cl_spec cs _ (nodup_append_singleton hs hL) _ hv, Finset.mem_image]
  constructor
  · intro h
    have hb := valid_back cs h.1
    have he := (sel_join cs hL hs hu hb.1).1 (by rwa [hb.2])
    exact ⟨_, Finset.mem_insert.mpr (((sel_first cs hL hs hu hn _).1 he).imp_right
      (cl_spec cs L hL u hu _).2), hb.2⟩
  · rintro ⟨b,hb,rfl⟩
    have h := (sel_first cs hL hs hu hn b).2 ((Finset.mem_insert.mp hb).imp_right
      (cl_spec cs L hL u hu b).1)
    exact (sel_join cs hL hs hu h.1).2 h

end FanSelS2Sub

/-- Reading-Speyer (2009) compatibility of `cl` with right-weak-order join by a simple reflection. -/
theorem cl_join_simple {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (L' : List B) (hL' : L'.Nodup) (s : B) (hs : s ∉ L') (u : W)
    (hu : Sortable cs L' u) :
    cl cs (L' ++ [s]) (joinR cs (cs.simple s) u) =
      (insert (-simpleRoot s) (cl cs L' u)).image (sigmaS cs s) := by
  exact FanSelS2Sub.join_cluster cs L' hL' s hs u hu

end FanSel

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FanSelMain

open FanSel FanSelS1

private lemma commute_simple_form_zero {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hne : i ≠ j)
    (hcomm : Commute (cs.simple i) (cs.simple j)) :
    M.geometricForm (simpleRoot i) (simpleRoot j) = 0 := by
  have h1 : cs.geometricRepresentation (cs.simple i * cs.simple j) (simpleRoot j) =
      cs.geometricRepresentation (cs.simple j * cs.simple i) (simpleRoot j) := by rw [hcomm.eq]
  have hji : M.geometricForm (simpleRoot j) (simpleRoot i) =
      M.geometricForm (simpleRoot i) (simpleRoot j) := Glue.geometricForm_comm _ _
  have hjj : M.geometricForm (simpleRoot j) (simpleRoot j) = 1 := geometricForm_simpleRoot_self M j
  have hsj_j : cs.geometricRepresentation (cs.simple j) (simpleRoot j) = -simpleRoot j := by
    rw [Glue.geometricRepresentation_simple_apply, hjj]; module
  have hlhs : cs.geometricRepresentation (cs.simple i * cs.simple j) (simpleRoot j) =
      -simpleRoot j + (2 * M.geometricForm (simpleRoot i) (simpleRoot j)) • simpleRoot i := by
    rw [map_mul, Module.End.mul_apply, hsj_j, Glue.geometricRepresentation_simple_apply, map_neg]; module
  have hrhs : cs.geometricRepresentation (cs.simple j * cs.simple i) (simpleRoot j) =
      (-1 + 4 * M.geometricForm (simpleRoot i) (simpleRoot j) *
        M.geometricForm (simpleRoot i) (simpleRoot j)) • simpleRoot j -
      (2 * M.geometricForm (simpleRoot i) (simpleRoot j)) • simpleRoot i := by
    rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
      Glue.geometricRepresentation_simple_apply, map_sub, map_smul, hjj, hji]; module
  have hcoord := congrArg (fun (v : B →₀ ℝ) => v i) (hlhs.symm.trans (h1.trans hrhs))
  classical
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Finsupp.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hcoord
  have hsi : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have hsj : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hne
  rw [hsi, hsj] at hcoord
  linarith

private lemma wordProd_comm_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [DecidableEq B] (cs : CoxeterSystem M W) :
    ∀ (L : List B), L.Nodup →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → M.geometricForm (simpleRoot a) (simpleRoot b) = 0) →
      ∀ v : B →₀ ℝ, cs.geometricRepresentation (cs.wordProd L) v =
        v - ∑ i ∈ L.toFinset, (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
  intro L hnodup hperp v
  induction L with
  | nil => simp [CoxeterSystem.wordProd]
  | cons a L ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨haL, hL⟩
    have hperpL : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → M.geometricForm (simpleRoot x) (simpleRoot y) = 0 :=
      fun x hx y hy => hperp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hprod : cs.wordProd (a :: L) = cs.simple a * cs.wordProd L := by simp [CoxeterSystem.wordProd]
    rw [hprod, map_mul, Module.End.mul_apply, ih hL hperpL]
    have ha_perp_L : ∀ i ∈ L.toFinset, M.geometricForm (simpleRoot a) (simpleRoot i) = 0 := by
      intro i hi; rw [List.mem_toFinset] at hi
      exact hperp a List.mem_cons_self i (List.mem_cons_of_mem a hi) (fun heq => haL (heq ▸ hi))
    have hform_a : M.geometricForm (simpleRoot a)
        (v - ∑ i ∈ L.toFinset, (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i) =
        M.geometricForm (simpleRoot a) v := by
      rw [map_sub, map_sum]
      have hsum0 : (∑ i ∈ L.toFinset, M.geometricForm (simpleRoot a)
          ((2 * M.geometricForm (simpleRoot i) v) • simpleRoot i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [map_smul, ha_perp_L i hi, smul_eq_mul, mul_zero]
      rw [hsum0, sub_zero]
    rw [Glue.geometricRepresentation_simple_apply, hform_a]
    rw [List.toFinset_cons, Finset.sum_insert (by rwa [List.mem_toFinset])]
    module

private lemma wordProd_comm_sq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (L : List B),
      (∀ a ∈ L, ∀ b ∈ L, Commute (cs.simple a) (cs.simple b)) →
      cs.wordProd L * cs.wordProd L = 1 := by
  intro L hcomm
  induction L with
  | nil => simp [CoxeterSystem.wordProd]
  | cons a L ih =>
    have hcommL : ∀ x ∈ L, ∀ y ∈ L, Commute (cs.simple x) (cs.simple y) :=
      fun x hx y hy => hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hcomm_aL : Commute (cs.simple a) (cs.wordProd L) := by
      clear ih
      induction L with
      | nil => simp [CoxeterSystem.wordProd]
      | cons b M_l ihM =>
        have h1 : Commute (cs.simple a) (cs.simple b) :=
          hcomm a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self)
        have h2 : Commute (cs.simple a) (cs.wordProd M_l) :=
          ihM (fun x hx y hy => hcomm x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto))
            (fun x hx y hy => hcommL x (List.mem_cons_of_mem b hx) y (List.mem_cons_of_mem b hy))
        have hprod : cs.wordProd (b :: M_l) = cs.simple b * cs.wordProd M_l := by simp [CoxeterSystem.wordProd]
        rw [hprod]; exact h1.mul_right h2
    have hprod : cs.wordProd (a :: L) = cs.simple a * cs.wordProd L := by simp [CoxeterSystem.wordProd]
    have hsq_a : cs.simple a * cs.simple a = 1 := by rw [← sq, cs.simple_sq]
    rw [hprod]
    calc (cs.simple a * cs.wordProd L) * (cs.simple a * cs.wordProd L)
        = cs.simple a * (cs.wordProd L * cs.simple a) * cs.wordProd L := by group
      _ = cs.simple a * (cs.simple a * cs.wordProd L) * cs.wordProd L := by rw [hcomm_aL.eq]
      _ = (cs.simple a * cs.simple a) * (cs.wordProd L * cs.wordProd L) := by group
      _ = 1 := by rw [hsq_a, ih hcommL, one_mul]

private lemma finset_noncommProd_eq_wordProd {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [DecidableEq B] (cs : CoxeterSystem M W) :
    ∀ (S : Finset B) (hcomm : (S : Set B).Pairwise fun a b => Commute (cs.simple a) (cs.simple b)),
      ∃ L : List B, L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ S) ∧
        S.noncommProd cs.simple hcomm = cs.wordProd L := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨[], List.nodup_nil, by simp, by simp [CoxeterSystem.wordProd]⟩
  | @insert a S ha ih =>
    intro hcomm
    have hcommS : (S : Set B).Pairwise fun x y => Commute (cs.simple x) (cs.simple y) :=
      hcomm.mono (Finset.subset_insert a S)
    obtain ⟨L, hL_nd, hL_mem, hL_prod⟩ := ih hcommS
    refine ⟨a :: L, List.nodup_cons.mpr ⟨fun h => ha ((hL_mem a).mp h), hL_nd⟩, ?_, ?_⟩
    · intro i; rw [List.mem_cons, hL_mem, Finset.mem_insert]
    · rw [Finset.noncommProd_insert_of_notMem S a cs.simple hcomm ha, hL_prod]
      simp [CoxeterSystem.wordProd]

private lemma neg_simpleRoot_ne_pos {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) (i : B) :
    b ≠ -simpleRoot i := by
  intro heq; have h1 : 0 ≤ b i := hb.2 i; rw [heq] at h1; simp [simpleRoot] at h1; linarith

private lemma neg_simpleRoot_ne_of_ne {B : Type*} {i j : B} (h : i ≠ j) :
    (-simpleRoot i : B →₀ ℝ) ≠ -simpleRoot j := by
  intro heq
  have hc := congrArg (fun v : B →₀ ℝ => v i) heq
  classical
  simp [Finsupp.coe_neg, simpleRoot, Finsupp.single_apply, h.symm] at hc

private lemma list_toFinset_erase_nodup {B : Type*} [DecidableEq B] :
    ∀ (L : List B) (i : B), L.Nodup → (L.erase i).toFinset = L.toFinset.erase i := by
  intro L i hnd
  ext x; rw [List.mem_toFinset, Finset.mem_erase, List.mem_toFinset]
  exact hnd.mem_erase_iff

private lemma list_erase_append_nodup {B : Type*} [DecidableEq B] {L' : List B} {s i : B}
    (_hs : s ∉ L') (his : i ≠ s) :
    (L' ++ [s]).erase i = L'.erase i ++ [s] := by
  by_cases hi : i ∈ L'
  · rw [List.erase_append_left _ hi]
  · rw [List.erase_append_right _ hi, List.erase_of_not_mem hi, List.erase_cons_tail (by simp [his.symm]),
      List.erase_nil]

private lemma list_erase_filter_mem {B : Type*} [DecidableEq B] :
    ∀ (L : List B) (J : Finset B) (i : B), L.Nodup →
      (L.filter (fun j => decide (j ∈ J))).erase i = L.filter (fun j => decide (j ∈ J.erase i)) := by
  intro L J i hnd
  induction L with
  | nil => simp
  | cons a L' ih =>
    rw [List.nodup_cons] at hnd
    have ha_notin : a ∉ L'.filter (fun j => decide (j ∈ J)) := by
      rw [List.mem_filter]; exact fun h => hnd.1 h.1
    by_cases hai : a = i
    · subst hai
      have hsub : L'.filter (fun j => decide (j ∈ J)) = L'.filter (fun j => decide (j ∈ J.erase a)) := by
        refine List.filter_congr fun j hj => ?_
        have hja : j ≠ a := fun h => hnd.1 (h ▸ hj)
        simp [Finset.mem_erase, hja]
      by_cases haJ : a ∈ J
      · rw [List.filter_cons_of_pos (by simp [haJ]), List.filter_cons_of_neg (by simp),
          List.erase_cons_head, hsub]
      · rw [List.filter_cons_of_neg (by simp [haJ]), List.filter_cons_of_neg (by simp),
          List.erase_of_not_mem ha_notin, hsub]
    · by_cases haJ : a ∈ J
      · have haJ' : a ∈ J.erase i := Finset.mem_erase.mpr ⟨hai, haJ⟩
        rw [List.filter_cons_of_pos (by simp [haJ]), List.filter_cons_of_pos (by simp [haJ']),
          List.erase_cons_tail (by simp [hai]), ih hnd.2]
      · have haJ' : a ∉ J.erase i := fun h => haJ (Finset.mem_of_mem_erase h)
        rw [List.filter_cons_of_neg (by simp [haJ]), List.filter_cons_of_neg (by simp [haJ']),
          ih hnd.2]

private lemma append_filter_erase {B : Type*} [DecidableEq B] {L1 L2 : List B}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hdisj : ∀ j, j ∈ L1 → j ∈ L2 → False) (J : Finset B) (i : B) :
    ((L1.filter (fun j => decide (j ∈ J))) ++ (L2.filter (fun j => decide (j ∈ J)))).erase i =
      (L1.filter (fun j => decide (j ∈ J.erase i))) ++ (L2.filter (fun j => decide (j ∈ J.erase i))) := by
  by_cases hi : i ∈ L1.filter (fun j => decide (j ∈ J))
  · rw [List.erase_append_left _ hi, list_erase_filter_mem _ _ _ h1]
    congr 1; symm; refine List.filter_congr fun j hj => ?_
    have hji : j ≠ i := fun h => hdisj i (List.mem_filter.mp hi).1 (h ▸ hj)
    simp [Finset.mem_erase, hji]
  · rw [List.erase_append_right _ hi, list_erase_filter_mem _ _ _ h2]
    congr 1; rw [← list_erase_filter_mem _ _ _ h1, List.erase_of_not_mem hi]

private def inCone {B : Type} (S : Finset (B →₀ ℝ)) (v : B →₀ ℝ) : Prop :=
  ∃ c : (B →₀ ℝ) → ℝ, (∀ s ∈ S, 0 ≤ c s) ∧ v = ∑ s ∈ S, (c s) • s

private lemma inCone_mono {B : Type} {S T : Finset (B →₀ ℝ)} (hST : S ⊆ T) {v : B →₀ ℝ}
    (hv : inCone S v) : inCone T v := by
  classical
  rcases hv with ⟨c, hc_nn, rfl⟩
  refine ⟨fun t => if t ∈ S then c t else 0, fun t _ => ?_, ?_⟩
  · by_cases ht : t ∈ S <;> simp [ht, hc_nn]
  · calc ∑ s ∈ S, (c s) • s
        = ∑ s ∈ S, (if s ∈ S then c s else (0 : ℝ)) • s :=
            Finset.sum_congr rfl fun s hs => by simp [hs]
      _ = ∑ t ∈ T, (if t ∈ S then c t else (0 : ℝ)) • t :=
            Finset.sum_subset hST fun t _ htS => by simp [htS]

section

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}

private lemma simpleRoot_mem_aPos {cs : CoxeterSystem M W} (i : B) : simpleRoot i ∈ aPos cs :=
  (mem_aPos_iff _).mpr (Or.inl ⟨Glue.simpleRoot_mem_roots cs i, isNonneg_single i⟩)

private lemma neg_simpleRoot_mem_aPos {cs : CoxeterSystem M W} (i : B) : -simpleRoot i ∈ aPos cs :=
  (mem_aPos_iff _).mpr (Or.inr ⟨i, rfl⟩)

private lemma eq_of_leR_of_Inv_eq (cs : CoxeterSystem M W) {y w : W}
    (hle : leR cs y w) (hinv : ∀ β, β ∈ Inv cs y ↔ β ∈ Inv cs w) : y = w := by
  have hset : Inv cs y = Inv cs w := by ext β; exact hinv β
  have hlen : cs.length y = cs.length w := by
    rw [← Inv_card_eq_length cs y, ← Inv_card_eq_length cs w, hset]
  dsimp [leR] at hle
  have h0 : cs.length (y⁻¹ * w) = 0 := by omega
  by_contra hne
  have hz : y⁻¹ * w ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hz
  have hli := (CoxeterSystem.isRightDescent_iff cs).mp hi
  omega

private lemma simple_of_pos_supp_subset_colour {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {eps : Bool} {a : B →₀ ℝ} (ha : a ∈ positiveRoots cs)
    (hsupp : ∀ j : B, χ.colour j ≠ eps → a j = 0) :
    ∃ i : B, χ.colour i = eps ∧ a = simpleRoot i := by
  have hne0 : a ≠ 0 := root_ne_zero cs ha.1
  have hex : ∃ i : B, a i ≠ 0 := by by_contra h; push Not at h; apply hne0; ext k; exact h k
  obtain ⟨i, hi_ne⟩ := hex
  have hi_pos : 0 < a i := lt_of_le_of_ne (ha.2 i) (Ne.symm hi_ne)
  have hi_col : χ.colour i = eps := by by_contra hne; exact hi_ne (hsupp i hne)
  have hall_zero : ∀ j : B, j ≠ i → a j = 0 := by
    intro j hji; by_contra hj_ne
    have hj_pos : 0 < a j := lt_of_le_of_ne (ha.2 j) (Ne.symm hj_ne)
    have hj_col : χ.colour j = eps := by by_contra hne; exact hj_ne (hsupp j hne)
    have hform_j : M.geometricForm (simpleRoot j) a = a j := by
      conv_lhs => arg 2; rw [fins_eq_sum_simpleRoot a]
      rw [map_sum, Finset.sum_eq_single j]
      · rw [map_smul, geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
      · intro k _ hkj; rw [map_smul, smul_eq_mul]
        by_cases hk_col : χ.colour k = eps
        · rw [commute_simple_form_zero cs hkj.symm (χ.comm j k (hj_col.trans hk_col.symm)), mul_zero]
        · rw [hsupp k hk_col, zero_mul]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hsja_root : cs.geometricRepresentation (cs.simple j) a ∈ roots cs :=
      repr_mem_roots cs (cs.simple j) ha.1
    have hsja_eq : cs.geometricRepresentation (cs.simple j) a = a - (2 * a j) • simpleRoot j := by
      rw [Glue.geometricRepresentation_simple_apply, hform_j]
    have hcoord_j : (cs.geometricRepresentation (cs.simple j) a) j = -a j := by
      rw [hsja_eq]; simp [simpleRoot]; ring
    have hcoord_i : (cs.geometricRepresentation (cs.simple j) a) i = a i := by
      rw [hsja_eq]; simp [simpleRoot, Finsupp.single_eq_of_ne hji.symm]
    rcases root_dichotomy cs hsja_root with hpos | hneg
    · have := hpos j; linarith
    · have := hneg i; simp at this; linarith
  have ha_eq : a = a i • simpleRoot i := by
    ext k; by_cases hki : k = i
    · subst hki; simp [simpleRoot]
    · simp [simpleRoot, Finsupp.single_eq_of_ne hki, hall_zero k hki]
  have ha_form : M.geometricForm a a = 1 := by
    rcases ha.1 with ⟨w, k, rfl⟩
    rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
  have hai_sq : a i * a i = 1 := by
    calc a i * a i = M.geometricForm (a i • simpleRoot i) (a i • simpleRoot i) := by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self]; ring
      _ = M.geometricForm a a := by rw [← ha_eq]
      _ = 1 := ha_form
  have hai_one : a i = 1 := by nlinarith
  exact ⟨i, hi_col, by rw [ha_eq, hai_one, one_smul]⟩

private lemma mem_gammaC_iff {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  dsimp [gammaC]
  trans f ∈ (aPos cs).powerset ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b
  · convert (@Finset.mem_filter (Finset (B →₀ ℝ))
      (fun f => ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b)
      (Classical.decPred _) (aPos cs).powerset f)
  · rw [Finset.mem_powerset]

private noncomputable def aPosJ (cs : CoxeterSystem M W) (J : Finset B) : Finset (B →₀ ℝ) := by
  classical exact (aPos cs).filter (fun a => ∀ j, j ∉ J → a j = 0)

private lemma mem_aPosJ {cs : CoxeterSystem M W} {J : Finset B} {a : B →₀ ℝ} :
    a ∈ aPosJ cs J ↔ a ∈ aPos cs ∧ ∀ j, j ∉ J → a j = 0 := by
  classical dsimp [aPosJ]; rw [Finset.mem_filter]

private lemma aPosJ_univ (cs : CoxeterSystem M W) : aPosJ cs Finset.univ = aPos cs := by
  ext a; simp [mem_aPosJ]

private lemma aPosJ_empty (cs : CoxeterSystem M W) : aPosJ cs ∅ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha; have ham := mem_aPosJ.mp ha
  rcases (mem_aPos_iff a).mp ham.1 with hpos | ⟨i, rfl⟩
  · apply root_ne_zero cs hpos.1; ext j; exact ham.2 j (Finset.notMem_empty j)
  · have hc := ham.2 i (Finset.notMem_empty i); simp [Finsupp.coe_neg, simpleRoot] at hc

private noncomputable def prodJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool) : W :=
  (Finset.univ.filter (fun i : B => i ∈ J ∧ χ.colour i = ε)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j ((Finset.mem_filter.mp hi).2.2.trans (Finset.mem_filter.mp hj).2.2.symm))

private lemma prodJ_univ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ε : Bool) :
    prodJ χ Finset.univ ε = χ.prod ε := by
  dsimp [prodJ, Bicolouring.prod]; congr 1; ext i; simp

private lemma prodJ_apply {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool) (v : B →₀ ℝ) :
    cs.geometricRepresentation (prodJ χ J ε) v =
      v - ∑ j ∈ Finset.univ.filter (fun i : B => i ∈ J ∧ χ.colour i = ε),
        (2 * M.geometricForm (simpleRoot j) v) • simpleRoot j := by
  let S := Finset.univ.filter (fun i : B => i ∈ J ∧ χ.colour i = ε)
  have hcomm : Set.Pairwise ↑S fun i j => cs.simple i * cs.simple j = cs.simple j * cs.simple i :=
    fun i hi j hj _ => χ.comm i j ((Finset.mem_filter.mp hi).2.2.trans (Finset.mem_filter.mp hj).2.2.symm)
  rcases finset_noncommProd_eq_wordProd cs S hcomm with ⟨L, hLnodup, hLmem, hLprod⟩
  change cs.geometricRepresentation (S.noncommProd cs.simple _) v = _
  rw [hLprod, wordProd_comm_apply cs L hLnodup (fun i hi j hj hij =>
    commute_simple_form_zero cs hij
      (χ.comm i j ((Finset.mem_filter.mp ((hLmem i).mp hi)).2.2.trans
        (Finset.mem_filter.mp ((hLmem j).mp hj)).2.2.symm))) v]
  congr 1
  have hset : L.toFinset = S := by ext i; rw [List.mem_toFinset, hLmem]
  change ∑ i ∈ L.toFinset, (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i =
    ∑ i ∈ S, (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i
  rw [hset]

private lemma prodJ_sq {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool) :
    prodJ χ J ε * prodJ χ J ε = 1 := by
  let S := Finset.univ.filter (fun i : B => i ∈ J ∧ χ.colour i = ε)
  have hcomm : Set.Pairwise ↑S fun i j => cs.simple i * cs.simple j = cs.simple j * cs.simple i :=
    fun i hi j hj _ => χ.comm i j ((Finset.mem_filter.mp hi).2.2.trans (Finset.mem_filter.mp hj).2.2.symm)
  rcases finset_noncommProd_eq_wordProd cs S hcomm with ⟨L, _, hLmem, hLprod⟩
  change S.noncommProd cs.simple _ * S.noncommProd cs.simple _ = 1
  rw [hLprod]
  exact wordProd_comm_sq cs L (fun i hi j hj =>
    χ.comm i j ((Finset.mem_filter.mp ((hLmem i).mp hi)).2.2.trans
      (Finset.mem_filter.mp ((hLmem j).mp hj)).2.2.symm))

private lemma prodJ_coord_of_ne {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool)
    {k : B} (hk : ¬ (k ∈ J ∧ χ.colour k = ε)) (v : B →₀ ℝ) :
    (cs.geometricRepresentation (prodJ χ J ε) v) k = v k := by
  rw [prodJ_apply, Finsupp.coe_sub, Pi.sub_apply, finsupp_finset_sum_apply]
  have h0 : ∑ j ∈ Finset.univ.filter (fun i : B => i ∈ J ∧ χ.colour i = ε),
      ((2 * M.geometricForm (simpleRoot j) v) • simpleRoot j) k = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hjk : j ≠ k := fun h => hk (h ▸ (Finset.mem_filter.mp hj).2)
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_eq_of_ne hjk.symm, mul_zero]
  rw [h0, sub_zero]

private lemma prodJ_coord_of_mem {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) {ε : Bool}
    {k : B} (hk : k ∈ J) (hcol : χ.colour k = ε) (v : B →₀ ℝ) :
    (cs.geometricRepresentation (prodJ χ J ε) v) k = v k - 2 * M.geometricForm (simpleRoot k) v := by
  rw [prodJ_apply, Finsupp.coe_sub, Pi.sub_apply, finsupp_finset_sum_apply]
  have hsum : ∑ j ∈ Finset.univ.filter (fun i : B => i ∈ J ∧ χ.colour i = ε),
      ((2 * M.geometricForm (simpleRoot j) v) • simpleRoot j) k =
      2 * M.geometricForm (simpleRoot k) v := by
    rw [Finset.sum_eq_single k]
    · simp [simpleRoot]
    · intro j _ hjk
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, simpleRoot, Finsupp.single_eq_of_ne hjk.symm, mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hcol⟩)
  rw [hsum]

private lemma prodJ_neg_simple_same {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    {ε : Bool} {i : B} (hi : i ∈ J) (hcol : χ.colour i = ε) :
    cs.geometricRepresentation (prodJ χ J ε) (simpleRoot i) = -simpleRoot i := by
  rw [prodJ_apply]
  have hsum : ∑ j ∈ Finset.univ.filter (fun m : B => m ∈ J ∧ χ.colour m = ε),
      (2 * M.geometricForm (simpleRoot j) (simpleRoot i)) • simpleRoot j = (2 : ℝ) • simpleRoot i := by
    rw [Finset.sum_eq_single i]
    · rw [geometricForm_simpleRoot_self, mul_one]
    · intro j hj hji
      rw [commute_simple_form_zero cs hji (χ.comm j i ((Finset.mem_filter.mp hj).2.2.trans hcol.symm)),
        mul_zero, zero_smul]
    · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hcol⟩)
  rw [hsum]
  ext k; simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_apply]
  split_ifs <;> ring

private noncomputable def tauJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (ε : Bool) (a : B →₀ ℝ) : B →₀ ℝ := by
  classical
  exact if ∃ i ∈ J, χ.colour i ≠ ε ∧ a = -simpleRoot i then a
    else cs.geometricRepresentation (prodJ χ J ε) a

private noncomputable def RphiJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  tauJ χ J true (tauJ χ J false a)

private noncomputable def CompatJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (a b : B →₀ ℝ) : Prop :=
  ∃ (k : ℕ) (i : B), i ∈ J ∧ (RphiJ χ J)^[k] a = -simpleRoot i ∧ ((RphiJ χ J)^[k] b) i = 0

private lemma tauJ_mem_aPosJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPosJ cs J) : tauJ χ J ε a ∈ aPosJ cs J := by
  classical
  have ham := mem_aPosJ.mp ha
  dsimp [tauJ]
  split_ifs with hneg
  · exact ha
  · refine mem_aPosJ.mpr ⟨?_, fun j hj => ?_⟩
    · have ha1 := ham.1
      rw [mem_aPos_iff] at ha1
      rcases ha1 with hpos | ⟨i, rfl⟩
      · by_cases hsimp : ∃ i ∈ J, χ.colour i = ε ∧ a = simpleRoot i
        · rcases hsimp with ⟨i, hiJ, hcol, rfl⟩
          rw [prodJ_neg_simple_same χ J hiJ hcol]; exact neg_simpleRoot_mem_aPos i
        · have hex : ∃ m : B, ¬ (m ∈ J ∧ χ.colour m = ε) ∧ 0 < a m := by
            by_contra hall
            have hsupp_col : ∀ m : B, χ.colour m ≠ ε → a m = 0 := fun m hm =>
              le_antisymm (not_lt.mp fun hlt => hall ⟨m, fun h => hm h.2, hlt⟩) (hpos.2 m)
            rcases simple_of_pos_supp_subset_colour χ hpos hsupp_col with ⟨i, hcol, rfl⟩
            have hiJ : i ∈ J := by
              by_contra hi; have := ham.2 i hi
              simp only [simpleRoot, Finsupp.single_eq_same] at this; linarith
            exact hsimp ⟨i, hiJ, hcol, rfl⟩
          rcases hex with ⟨m, hm, ham_pos⟩
          have hroot : cs.geometricRepresentation (prodJ χ J ε) a ∈ roots cs :=
            repr_mem_roots cs (prodJ χ J ε) hpos.1
          have hnn : IsNonneg (cs.geometricRepresentation (prodJ χ J ε) a) := by
            by_contra hnot
            have hm_le := ((neg_isNonneg_iff_not_isNonneg cs hroot).mpr hnot) m
            rw [Finsupp.coe_neg, Pi.neg_apply, prodJ_coord_of_ne χ J ε hm] at hm_le; linarith
          exact (mem_aPos_iff _).mpr (Or.inl ⟨hroot, hnn⟩)
      · have hiJ : i ∈ J := by
          by_contra hi; have := ham.2 i hi
          simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at this; linarith
        have hcol : χ.colour i = ε := by by_contra hne; exact hneg ⟨i, hiJ, hne, rfl⟩
        rw [map_neg, prodJ_neg_simple_same χ J hiJ hcol, neg_neg]
        exact simpleRoot_mem_aPos i
    · rw [prodJ_coord_of_ne χ J ε (fun h => hj h.1) a, ham.2 j hj]

private noncomputable def T_PL {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (ε : Bool) (v : B →₀ ℝ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun k =>
    if k ∈ J ∧ χ.colour k = ε then
      -v k - ∑ j ∈ Finset.univ.filter (fun j => j ∈ J ∧ j ≠ k),
        2 * M.geometricForm (simpleRoot k) (simpleRoot j) * max (v j) 0
    else v k

private lemma T_PL_apply {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (ε : Bool) (v : B →₀ ℝ) (k : B) :
    T_PL χ J ε v k =
      if k ∈ J ∧ χ.colour k = ε then
        -v k - ∑ j ∈ Finset.univ.filter (fun j => j ∈ J ∧ j ≠ k),
          2 * M.geometricForm (simpleRoot k) (simpleRoot j) * max (v j) 0
      else v k := by simp [T_PL]

private lemma T_PL_invol {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (ε : Bool) (v : B →₀ ℝ) : T_PL χ J ε (T_PL χ J ε v) = v := by
  ext k
  by_cases hk : k ∈ J ∧ χ.colour k = ε
  · have hsum : ∑ j ∈ Finset.univ.filter (fun j => j ∈ J ∧ j ≠ k),
        2 * M.geometricForm (simpleRoot k) (simpleRoot j) * max (T_PL χ J ε v j) 0 =
      ∑ j ∈ Finset.univ.filter (fun j => j ∈ J ∧ j ≠ k),
        2 * M.geometricForm (simpleRoot k) (simpleRoot j) * max (v j) 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_m := (Finset.mem_filter.mp hj).2
      by_cases hcol : χ.colour j = ε
      · simp [commute_simple_form_zero cs hj_m.2.symm (χ.comm k j (hk.2.trans hcol.symm))]
      · rw [T_PL_apply]; have hne : ¬ (j ∈ J ∧ χ.colour j = ε) := fun h => hcol h.2; simp [hne]
    rw [T_PL_apply, T_PL_apply]; simp only [hk, and_self, ↓reduceIte, hsum]; ring
  · simp [T_PL_apply, hk]

private lemma T_PL_eq_prodJ_of_nonneg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool)
    {v : B →₀ ℝ} (hnn : ∀ j ∈ J, 0 ≤ v j) (hsupp : ∀ j, j ∉ J → v j = 0) :
    T_PL χ J ε v = cs.geometricRepresentation (prodJ χ J ε) v := by
  ext k
  rw [T_PL_apply]
  by_cases hk : k ∈ J ∧ χ.colour k = ε
  · simp only [hk, and_self, ↓reduceIte]
    rw [prodJ_coord_of_mem χ J hk.1 hk.2 v]
    have hform : M.geometricForm (simpleRoot k) v =
        v k + ∑ j ∈ Finset.univ.filter (fun j => j ∈ J ∧ j ≠ k),
          M.geometricForm (simpleRoot k) (simpleRoot j) * v j := by
      conv_lhs => rw [fins_eq_sum_simpleRoot v]
      rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        map_smul, smul_eq_mul, geometricForm_simpleRoot_self, mul_one]
      congr 1
      have hsub : Finset.univ.filter (fun j => j ∈ J ∧ j ≠ k) ⊆ Finset.univ.erase k := fun j hj =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.2, Finset.mem_univ j⟩
      have hswap : ∑ j ∈ Finset.univ.erase k, (M.geometricForm (simpleRoot k)) (v j • simpleRoot j) =
          ∑ j ∈ Finset.univ.erase k, M.geometricForm (simpleRoot k) (simpleRoot j) * v j :=
        Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hswap]; symm
      exact Finset.sum_subset hsub fun j hj hjn => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hjn
        rw [hsupp j (fun hjJ => hjn hjJ (Finset.ne_of_mem_erase hj)), mul_zero]
    have hmax_sum : ∑ j ∈ Finset.univ.filter (fun j => j ∈ J ∧ j ≠ k),
        2 * M.geometricForm (simpleRoot k) (simpleRoot j) * max (v j) 0 =
      ∑ j ∈ Finset.univ.filter (fun j => j ∈ J ∧ j ≠ k),
        2 * M.geometricForm (simpleRoot k) (simpleRoot j) * v j :=
      Finset.sum_congr rfl fun j hj => by rw [max_eq_left (hnn j (Finset.mem_filter.mp hj).2.1)]
    rw [hmax_sum, hform, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  · simp only [hk, ↓reduceIte]; exact (prodJ_coord_of_ne χ J ε hk v).symm

private lemma T_PL_eq_tauJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPosJ cs J) : T_PL χ J ε a = tauJ χ J ε a := by
  classical
  have ham := mem_aPosJ.mp ha
  rcases (mem_aPos_iff a).mp ham.1 with hpos | ⟨i, rfl⟩
  · have htau : tauJ χ J ε a = cs.geometricRepresentation (prodJ χ J ε) a := by
      dsimp [tauJ]; split_ifs with h
      · rcases h with ⟨i, _, _, heq⟩; exact (neg_simpleRoot_ne_pos hpos i heq).elim
      · rfl
    rw [htau]; exact T_PL_eq_prodJ_of_nonneg χ J ε (fun j _ => hpos.2 j) ham.2
  · have hiJ : i ∈ J := by
      by_contra hi; have := ham.2 i hi
      simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at this; linarith
    have htpl : T_PL χ J ε (-simpleRoot i) = if χ.colour i = ε then simpleRoot i else -simpleRoot i := by
      ext k; rw [T_PL_apply]
      have hmax0 : ∀ j : B, max ((-simpleRoot i) j) 0 = 0 := fun j => by
        rw [max_eq_right]; simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_apply]
        split_ifs <;> linarith
      simp only [hmax0, mul_zero, Finset.sum_const_zero, sub_zero]
      by_cases hcol : χ.colour i = ε <;> by_cases hki : k = i
      · subst hki; simp [hcol, hiJ, simpleRoot]
      · simp [hcol, simpleRoot, hki]
      · subst hki; simp [hcol]
      · simp [hcol, simpleRoot, hki]
    dsimp [tauJ]; rw [htpl]
    split_ifs with hcol hex hex
    · rcases hex with ⟨j, _, hjne, heq⟩
      have hij : i = j := by by_contra hne; exact neg_simpleRoot_ne_of_ne hne heq
      subst hij; exact (hjne hcol).elim
    · rw [map_neg, prodJ_neg_simple_same χ J hiJ hcol, neg_neg]
    · rfl
    · exact (hex ⟨i, hiJ, hcol, rfl⟩).elim

private lemma tauJ_invol {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPosJ cs J) : tauJ χ J ε (tauJ χ J ε a) = a := by
  rw [← T_PL_eq_tauJ χ J ε (tauJ_mem_aPosJ χ J ε ha), ← T_PL_eq_tauJ χ J ε ha, T_PL_invol]

private lemma tauJ_injOn {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (ε : Bool) :
    Set.InjOn (tauJ χ J ε) (aPosJ cs J) := fun _ ha _ hb h => by
  have h1 := congrArg (tauJ χ J ε) h
  rwa [tauJ_invol χ J ε ha, tauJ_invol χ J ε hb] at h1

private lemma RphiJ_mem_aPosJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    {a : B →₀ ℝ} (ha : a ∈ aPosJ cs J) : RphiJ χ J a ∈ aPosJ cs J :=
  tauJ_mem_aPosJ χ J true (tauJ_mem_aPosJ χ J false ha)

private lemma RphiJ_iterate_mem_aPosJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    {a : B →₀ ℝ} (ha : a ∈ aPosJ cs J) (k : ℕ) : (RphiJ χ J)^[k] a ∈ aPosJ cs J := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact RphiJ_mem_aPosJ χ J ih

private lemma no_fixed_pos_cJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (v : B →₀ ℝ) (hsupp : ∀ j, j ∉ J → v j = 0)
    (hfix : cs.geometricRepresentation (prodJ χ J true * prodJ χ J false) v = v) :
    v = 0 := by
  have heq : cs.geometricRepresentation (prodJ χ J false) v =
      cs.geometricRepresentation (prodJ χ J true) v := by
    calc cs.geometricRepresentation (prodJ χ J false) v
        = cs.geometricRepresentation (prodJ χ J true * (prodJ χ J true * prodJ χ J false)) v := by
            rw [← mul_assoc, prodJ_sq, one_mul]
      _ = cs.geometricRepresentation (prodJ χ J true)
            (cs.geometricRepresentation (prodJ χ J true * prodJ χ J false) v) := by
            rw [map_mul, Module.End.mul_apply]
      _ = cs.geometricRepresentation (prodJ χ J true) v := by rw [hfix]
  have hform : ∀ k ∈ J, M.geometricForm (simpleRoot k) v = 0 := fun k hk => by
    have hc := congrArg (fun u : B →₀ ℝ => u k) heq
    by_cases hcol : χ.colour k = false
    · rw [prodJ_coord_of_mem χ J hk hcol v, prodJ_coord_of_ne χ J true (fun h => by simp [hcol] at h) v] at hc
      linarith
    · have hcol_t : χ.colour k = true := Bool.eq_true_of_not_eq_false hcol
      rw [prodJ_coord_of_ne χ J false (fun h => hcol h.2) v, prodJ_coord_of_mem χ J hk hcol_t v] at hc
      linarith
  have hvv : M.geometricForm v v = 0 := by
    conv_lhs => arg 1; rw [fins_eq_sum_simpleRoot v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ J
    · rw [hform k hk, mul_zero]
    · rw [hsupp k hk, zero_mul]
  by_contra hne
  have hpos := Glue.geometricForm_pos cs v hne
  linarith

private lemma orbit_sum_eq_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (v : B →₀ ℝ)
    (hsupp : ∀ k j, j ∉ J → cs.geometricRepresentation ((prodJ χ J true * prodJ χ J false) ^ k) v j = 0) :
    ∑ k ∈ Finset.range (orderOf (prodJ χ J true * prodJ χ J false)),
      cs.geometricRepresentation ((prodJ χ J true * prodJ χ J false) ^ k) v = 0 := by
  let cJ := prodJ χ J true * prodJ χ J false
  have hfin : IsOfFinOrder cJ := isOfFinOrder_of_finite cJ
  let N := orderOf cJ
  have hN_pos : 0 < N := orderOf_pos cJ
  have hN_eq : cJ ^ N = 1 := pow_orderOf_eq_one cJ
  let S : B →₀ ℝ := ∑ k ∈ Finset.range N, cs.geometricRepresentation (cJ ^ k) v
  have hS_supp : ∀ j, j ∉ J → S j = 0 := fun j hj => by
    rw [finsupp_finset_sum_apply]
    exact Finset.sum_eq_zero fun k _ => hsupp k j hj
  have hS_fix : cs.geometricRepresentation cJ S = S := by
    dsimp [S]; rw [map_sum]
    have hshift : ∑ k ∈ Finset.range N, cs.geometricRepresentation cJ (cs.geometricRepresentation (cJ ^ k) v) =
        ∑ k ∈ Finset.range N, cs.geometricRepresentation (cJ ^ (k + 1)) v :=
      Finset.sum_congr rfl fun k _ => by rw [← Module.End.mul_apply, ← map_mul, ← pow_succ']
    have hsum_eq : ∑ k ∈ Finset.range N, cs.geometricRepresentation (cJ ^ (k + 1)) v = S := by
      dsimp [S]; have hN1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
      conv_lhs => rw [← hN1, Finset.sum_range_succ, hN1, hN_eq]
      conv_rhs => rw [← hN1, Finset.sum_range_succ', pow_zero]
    rw [hshift, hsum_eq]
  exact no_fixed_pos_cJ χ J S hS_supp hS_fix

private lemma bicolour_c_one_sub_bijective {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Function.Bijective
      ((1 : Module.End ℝ (B →₀ ℝ)) - cs.geometricRepresentation (χ.prod true * χ.prod false)) := by
  have hinj : Function.Injective
      ((1 : Module.End ℝ (B →₀ ℝ)) - cs.geometricRepresentation (χ.prod true * χ.prod false)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    simp only [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
    have hfix : cs.geometricRepresentation (prodJ χ Finset.univ true * prodJ χ Finset.univ false) v = v := by
      rw [prodJ_univ, prodJ_univ]; exact hv.symm
    exact no_fixed_pos_cJ χ Finset.univ v (fun j hj => (hj (Finset.mem_univ j)).elim) hfix
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma xv_spec {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - cs.geometricRepresentation (χ.prod true * χ.prod false) (xv χ a) = a :=
  Classical.epsilon_spec ((bicolour_c_one_sub_bijective χ).surjective a)

private lemma xv_eq_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x a : B →₀ ℝ) :
    x - cs.geometricRepresentation (χ.prod true * χ.prod false) x = a ↔ x = xv χ a := by
  constructor
  · intro hx
    apply (bicolour_c_one_sub_bijective χ).injective
    change x - cs.geometricRepresentation _ x = xv χ a - cs.geometricRepresentation _ (xv χ a)
    rw [hx, xv_spec]
  · rintro rfl; exact xv_spec χ a

private lemma xv_add {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    xv χ (a + b) = xv χ a + xv χ b := by
  symm; rw [← xv_eq_iff]
  have ha := xv_spec χ a; have hb := xv_spec χ b
  rw [map_add]
  calc (xv χ a + xv χ b) -
        (cs.geometricRepresentation (χ.prod true * χ.prod false) (xv χ a) +
         cs.geometricRepresentation (χ.prod true * χ.prod false) (xv χ b))
      = (xv χ a - cs.geometricRepresentation (χ.prod true * χ.prod false) (xv χ a)) +
        (xv χ b - cs.geometricRepresentation (χ.prod true * χ.prod false) (xv χ b)) := by module
    _ = a + b := by rw [ha, hb]

private lemma xv_smul {cs : CoxeterSystem M W} (χ : Bicolouring cs) (r : ℝ) (a : B →₀ ℝ) :
    xv χ (r • a) = r • xv χ a := by
  symm; rw [← xv_eq_iff]; have ha := xv_spec χ a; rw [map_smul, ← smul_sub, ha]

private noncomputable def xvEquiv {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) where
  toFun := xv χ
  map_add' := xv_add χ
  map_smul' := xv_smul χ
  invFun x := x - cs.geometricRepresentation (χ.prod true * χ.prod false) x
  left_inv a := by dsimp; exact xv_spec χ a
  right_inv x := by dsimp; exact (bicolour_c_one_sub_bijective χ).injective (xv_spec χ _)

private lemma RphiJ_orbit_hits_neg_simple {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    {a : B →₀ ℝ} (ha : a ∈ aPosJ cs J) :
    ∃ (k : ℕ) (i : B), i ∈ J ∧ (RphiJ χ J)^[k] a = -simpleRoot i := by
  classical
  by_contra hno
  have hall_pos : ∀ k : ℕ, (RphiJ χ J)^[k] a ∈ positiveRoots cs := fun k => by
    have hk := mem_aPosJ.mp (RphiJ_iterate_mem_aPosJ χ J ha k)
    rcases (mem_aPos_iff _).mp hk.1 with hpos | ⟨i, hi⟩
    · exact hpos
    · exfalso
      have hiJ : i ∈ J := by
        by_contra hin; have hc := hk.2 i hin
        rw [hi, Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at hc; linarith
      exact hno ⟨k, i, hiJ, hi⟩
  have hpow : ∀ k : ℕ, (RphiJ χ J)^[k] a =
      cs.geometricRepresentation ((prodJ χ J true * prodJ χ J false) ^ k) a := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hstep1 : tauJ χ J false ((RphiJ χ J)^[k] a) =
          cs.geometricRepresentation (prodJ χ J false) ((RphiJ χ J)^[k] a) := by
        dsimp [tauJ]; split_ifs with h1
        · rcases h1 with ⟨i, _, _, heq⟩; exact (neg_simpleRoot_ne_pos (hall_pos k) i heq).elim
        · rfl
      have hstep2 : tauJ χ J true (cs.geometricRepresentation (prodJ χ J false) ((RphiJ χ J)^[k] a)) =
          cs.geometricRepresentation (prodJ χ J true)
            (cs.geometricRepresentation (prodJ χ J false) ((RphiJ χ J)^[k] a)) := by
        dsimp [tauJ]; split_ifs with h2
        · rcases h2 with ⟨i, hiJ, hne, heq⟩
          exfalso; apply hno ⟨k + 1, i, hiJ, ?_⟩
          rw [Function.iterate_succ_apply']; dsimp [RphiJ]; rw [hstep1]; dsimp [tauJ]
          split_ifs with h2'
          · exact heq
          · exact (h2' ⟨i, hiJ, hne, heq⟩).elim
        · rfl
      dsimp [RphiJ]
      rw [hstep1, hstep2, ih, pow_succ', map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply]
  let cJ := prodJ χ J true * prodJ χ J false
  let N := orderOf cJ
  have hN_pos : 0 < N := orderOf_pos cJ
  let S : B →₀ ℝ := ∑ k ∈ Finset.range N, cs.geometricRepresentation (cJ ^ k) a
  have hS0 : S = 0 := orbit_sum_eq_zero χ J a fun k j hj => by
    rw [← hpow k]; exact (mem_aPosJ.mp (RphiJ_iterate_mem_aPosJ χ J ha k)).2 j hj
  have ha0 : a ≠ 0 := root_ne_zero cs (hall_pos 0).1
  have hex : ∃ j : B, 0 < a j := by
    by_contra h; push Not at h; apply ha0; ext j; exact le_antisymm (h j) ((hall_pos 0).2 j)
  rcases hex with ⟨j₀, hj₀⟩
  have hSj₀ : 0 < S j₀ := by
    dsimp [S]
    rw [finsupp_finset_sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hN_pos)]
    have h0 : cs.geometricRepresentation (cJ ^ 0) a j₀ = a j₀ := by simp
    have hrest : 0 ≤ ∑ k ∈ (Finset.range N).erase 0, cs.geometricRepresentation (cJ ^ k) a j₀ :=
      Finset.sum_nonneg fun k _ => by rw [← hpow k]; exact (hall_pos k).2 j₀
    linarith
  rw [hS0] at hSj₀; simp at hSj₀

private noncomputable def gammaCJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) :
    Finset (Finset (B →₀ ℝ)) := by
  classical exact (aPosJ cs J).powerset.filter fun f => ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatJ χ J a b

private lemma mem_gammaCJ_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B)
    (f : Finset (B →₀ ℝ)) :
    f ∈ gammaCJ χ J ↔ f ⊆ aPosJ cs J ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatJ χ J a b := by
  classical dsimp [gammaCJ]; rw [Finset.mem_filter, Finset.mem_powerset]

private lemma eq_neg_simple_of_coord_neg {cs : CoxeterSystem M W} {a : B →₀ ℝ} (ha : a ∈ aPos cs)
    {j : B} (hj : a j < 0) : a = -simpleRoot j := by
  rw [mem_aPos_iff] at ha
  rcases ha with hpos | ⟨m, rfl⟩
  · exfalso; exact not_lt_of_ge (hpos.2 j) hj
  · by_cases hmj : m = j
    · subst hmj; rfl
    · exfalso; simp [Finsupp.coe_neg, simpleRoot, Finsupp.single_eq_of_ne (Ne.symm hmj)] at hj

private lemma neg_simple_mem_aPosJ (cs : CoxeterSystem M W) (J : Finset B) {i : B} (hi : i ∈ J) :
    -simpleRoot i ∈ aPosJ cs J := by
  rw [mem_aPosJ]
  refine ⟨neg_simpleRoot_mem_aPos i, fun j hj => ?_⟩
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  simp [Finsupp.coe_neg, simpleRoot, Finsupp.single_eq_of_ne hji]

private lemma RphiJ_univ {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ} (_ha : a ∈ aPos cs) :
    RphiJ χ Finset.univ a = Rphi χ a := by
  classical
  dsimp [RphiJ, Rphi]
  split_ifs with h1 h2
  · rcases h1 with ⟨i, hi_f, rfl⟩
    have ht1 : tauJ χ Finset.univ false (simpleRoot i) = -simpleRoot i := by
      dsimp [tauJ]; split_ifs with hx
      · rcases hx with ⟨j, _, _, heq⟩
        exact (neg_simpleRoot_ne_pos ⟨Glue.simpleRoot_mem_roots cs i, isNonneg_single i⟩ j heq).elim
      · exact prodJ_neg_simple_same χ Finset.univ (Finset.mem_univ i) hi_f
    rw [ht1]; dsimp [tauJ]; split_ifs with hy
    · rfl
    · exact (hy ⟨i, Finset.mem_univ i, by simp [hi_f], rfl⟩).elim
  · rcases h2 with ⟨i, hi_t, rfl⟩
    have ht1 : tauJ χ Finset.univ false (-simpleRoot i) = -simpleRoot i := by
      dsimp [tauJ]; split_ifs with hx
      · rfl
      · exact (hx ⟨i, Finset.mem_univ i, by simp [hi_t], rfl⟩).elim
    rw [ht1]; dsimp [tauJ]; split_ifs with hy
    · rcases hy with ⟨j, _, hj_nt, heq⟩
      have hij : i = j := by by_contra hne; exact neg_simpleRoot_ne_of_ne hne heq
      subst hij; exact (hj_nt hi_t).elim
    · rw [map_neg, prodJ_neg_simple_same χ Finset.univ (Finset.mem_univ i) hi_t, neg_neg]
  · have ht1 : tauJ χ Finset.univ false a = cs.geometricRepresentation (prodJ χ Finset.univ false) a := by
      dsimp [tauJ]; split_ifs with hx
      · rcases hx with ⟨i, _, hi_nf, rfl⟩; exact (h2 ⟨i, Bool.eq_true_of_not_eq_false hi_nf, rfl⟩).elim
      · rfl
    rw [ht1]; dsimp [tauJ]; split_ifs with hy
    · rcases hy with ⟨i, _, hi_nt, heq⟩
      have hi_f : χ.colour i = false := Bool.eq_false_iff.mpr hi_nt
      have ha_eq : a = simpleRoot i := by
        calc a = cs.geometricRepresentation (prodJ χ Finset.univ false * prodJ χ Finset.univ false) a := by
                rw [prodJ_sq, map_one, Module.End.one_apply]
          _ = cs.geometricRepresentation (prodJ χ Finset.univ false) (-simpleRoot i) := by
                rw [map_mul, Module.End.mul_apply, heq]
          _ = simpleRoot i := by
                rw [map_neg, prodJ_neg_simple_same χ Finset.univ (Finset.mem_univ i) hi_f, neg_neg]
      exact (h1 ⟨i, hi_f, ha_eq⟩).elim
    · rw [← Module.End.mul_apply, ← map_mul, prodJ_univ, prodJ_univ]

private lemma Rphi_mem_aPos {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a ∈ aPos cs := by
  rw [← RphiJ_univ χ ha, ← aPosJ_univ cs]; exact RphiJ_mem_aPosJ χ Finset.univ (by rwa [aPosJ_univ])

private lemma CompatJ_univ_iff_Compat {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    CompatJ χ Finset.univ a b ↔ Compat χ a b := by
  have hiter : ∀ k : ℕ, ∀ x ∈ aPos cs, (RphiJ χ Finset.univ)^[k] x = (Rphi χ)^[k] x := by
    intro k x hx; induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, RphiJ_univ χ hx,
        ih (Rphi χ x) (Rphi_mem_aPos χ hx)]
  constructor
  · rintro ⟨k, i, _, ha_eq, hb_eq⟩
    exact ⟨k, i, by rw [← hiter k a ha]; exact ha_eq, by rw [← hiter k b hb]; exact hb_eq⟩
  · rintro ⟨k, i, ha_eq, hb_eq⟩
    exact ⟨k, i, Finset.mem_univ i, by rw [hiter k a ha]; exact ha_eq, by rw [hiter k b hb]; exact hb_eq⟩

/-! ## Bridge between `Sortable`/`cl` and `tauJ`/`CompatJ` -/

private lemma sigmaS_neg_self (cs : CoxeterSystem M W) (s : B) :
    sigmaS cs s (-simpleRoot s) = simpleRoot s := by
  classical dsimp [sigmaS]; simp

private lemma sigmaS_neg_ne (cs : CoxeterSystem M W) {s j : B} (h : j ≠ s) :
    sigmaS cs s (-simpleRoot j) = -simpleRoot j := by
  classical dsimp [sigmaS]
  split_ifs with h1 h2
  · exact (neg_simpleRoot_ne_of_ne h h1).elim
  · rfl
  · exact (h2 ⟨j, h, rfl⟩).elim

private lemma sigmaS_pos (cs : CoxeterSystem M W) (s : B) {a : B →₀ ℝ} (ha : a ∈ positiveRoots cs) :
    sigmaS cs s a = cs.geometricRepresentation (cs.simple s) a := by
  classical dsimp [sigmaS]
  split_ifs with h1 h2
  · exact (neg_simpleRoot_ne_pos ha s h1).elim
  · rcases h2 with ⟨j, _, heq⟩; exact (neg_simpleRoot_ne_pos ha j heq).elim
  · rfl

private lemma sigmaS_pos_self (cs : CoxeterSystem M W) (s : B) :
    sigmaS cs s (simpleRoot s) = -simpleRoot s := by
  rw [sigmaS_pos cs s ⟨Glue.simpleRoot_mem_roots cs s, isNonneg_single s⟩,
    Glue.geometricRepresentation_simple_apply, geometricForm_simpleRoot_self]
  module

private lemma sigmaS_mem_aPos (cs : CoxeterSystem M W) (s : B)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : sigmaS cs s a ∈ aPos cs := by
  rcases (mem_aPos_iff a).mp ha with hpos | ⟨k, rfl⟩
  · by_cases has : a = simpleRoot s
    · subst has; rw [sigmaS_pos_self]; exact neg_simpleRoot_mem_aPos s
    · rw [sigmaS_pos cs s hpos]
      exact (mem_aPos_iff _).mpr (Or.inl (simple_apply_posRoot_of_ne cs hpos has).1)
  · by_cases hks : k = s
    · subst hks; rw [sigmaS_neg_self]; exact simpleRoot_mem_aPos k
    · rw [sigmaS_neg_ne cs hks]; exact ha

private lemma sigmaS_invol_aPos (cs : CoxeterSystem M W) (s : B)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : sigmaS cs s (sigmaS cs s a) = a := by
  rcases (mem_aPos_iff a).mp ha with hpos | ⟨k, rfl⟩
  · by_cases has : a = simpleRoot s
    · subst has; rw [sigmaS_pos_self, sigmaS_neg_self]
    · rw [sigmaS_pos cs s hpos, sigmaS_pos cs s (simple_apply_posRoot_of_ne cs hpos has).1,
        ← Module.End.mul_apply, ← map_mul, simple_mul_simple, map_one, Module.End.one_apply]
  · by_cases hks : k = s
    · subst hks; rw [sigmaS_neg_self, sigmaS_pos_self]
    · rw [sigmaS_neg_ne cs hks, sigmaS_neg_ne cs hks]

private lemma sigmaS_injOn (cs : CoxeterSystem M W) (s : B) : Set.InjOn (sigmaS cs s) (aPos cs) :=
  fun _ ha _ hb h => by
    have h1 := congrArg (sigmaS cs s) h
    rwa [sigmaS_invol_aPos cs s ha, sigmaS_invol_aPos cs s hb] at h1

private lemma sigmaS_comm_of_commute (cs : CoxeterSystem M W) {a b : B}
    (hab : a ≠ b) (hcomm : Commute (cs.simple a) (cs.simple b))
    {x : B →₀ ℝ} (hx : x ∈ aPos cs) :
    sigmaS cs a (sigmaS cs b x) = sigmaS cs b (sigmaS cs a x) := by
  have hba_form := commute_simple_form_zero cs hab.symm hcomm.symm
  have hab_form := commute_simple_form_zero cs hab hcomm
  have hsa_b : cs.geometricRepresentation (cs.simple a) (simpleRoot b) = simpleRoot b := by
    rw [Glue.geometricRepresentation_simple_apply, hab_form, mul_zero, zero_smul, sub_zero]
  have hsb_a : cs.geometricRepresentation (cs.simple b) (simpleRoot a) = simpleRoot a := by
    rw [Glue.geometricRepresentation_simple_apply, hba_form, mul_zero, zero_smul, sub_zero]
  have hsig_a_pos_b : sigmaS cs a (simpleRoot b) = simpleRoot b := by
    rw [sigmaS_pos cs a ⟨Glue.simpleRoot_mem_roots cs b, isNonneg_single b⟩, hsa_b]
  have hsig_b_pos_a : sigmaS cs b (simpleRoot a) = simpleRoot a := by
    rw [sigmaS_pos cs b ⟨Glue.simpleRoot_mem_roots cs a, isNonneg_single a⟩, hsb_a]
  rcases (mem_aPos_iff x).mp hx with hpos | ⟨j, rfl⟩
  · by_cases hxa : x = simpleRoot a
    · subst hxa; rw [hsig_b_pos_a, sigmaS_pos_self, sigmaS_neg_ne cs hab]
    · by_cases hxb : x = simpleRoot b
      · subst hxb; rw [hsig_a_pos_b, sigmaS_pos_self, sigmaS_neg_ne cs hab.symm]
      · have hsax_pos := (simple_apply_posRoot_of_ne cs hpos hxa).1
        have hsbx_pos := (simple_apply_posRoot_of_ne cs hpos hxb).1
        rw [sigmaS_pos cs b hpos, sigmaS_pos cs a hpos, sigmaS_pos cs a hsbx_pos,
          sigmaS_pos cs b hsax_pos, ← Module.End.mul_apply, ← map_mul, hcomm.eq, map_mul, Module.End.mul_apply]
  · by_cases hja : j = a
    · subst hja; rw [sigmaS_neg_ne cs hab, sigmaS_neg_self, hsig_b_pos_a]
    · by_cases hjb : j = b
      · subst hjb; rw [sigmaS_neg_ne cs hab.symm, sigmaS_neg_self, hsig_a_pos_b]
      · rw [sigmaS_neg_ne cs hjb, sigmaS_neg_ne cs hja, sigmaS_neg_ne cs hjb]

private lemma inParabolic_mono (cs : CoxeterSystem M W) {K₁ K₂ : Finset B}
    (hK : K₁ ⊆ K₂) {y : W} (hy : inParabolic cs K₁ y) : inParabolic cs K₂ y := by
  rcases hy with ⟨L, hL, rfl⟩; exact ⟨L, fun i hi => hK (hL i hi), rfl⟩

private lemma inParabolic_iff_Inv_subset (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    inParabolic cs K w ↔ ∀ β ∈ Inv cs w, ∀ j, j ∉ K → β j = 0 := by
  constructor
  · exact Inv_subset_of_inParabolic cs K
  · intro h
    have hsp := proj_spec cs K w
    have heq : proj cs K w = w := eq_of_leR_of_Inv_eq cs hsp.1 fun β => by
      rw [hsp.2.2 β]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h β h1⟩⟩
    rw [← heq]; exact hsp.2.1

private lemma inParabolic_inter (cs : CoxeterSystem M W) {K₁ K₂ : Finset B} {w : W}
    (h1 : inParabolic cs K₁ w) (h2 : inParabolic cs K₂ w) : inParabolic cs (K₁ ∩ K₂) w := by
  rw [inParabolic_iff_Inv_subset] at h1 h2 ⊢
  intro β hβ j hj
  rw [Finset.mem_inter, not_and_or] at hj
  rcases hj with hj1 | hj2 <;> [exact h1 β hβ j hj1; exact h2 β hβ j hj2]

private lemma inParabolic_not_isLeftD (cs : CoxeterSystem M W) {K : Finset B} {w : W}
    (hw : inParabolic cs K w) {s : B} (hs : s ∉ K) : ¬ isLeftD cs w s := by
  intro hd
  have h1 := (nonneg_neg_of_isRightDescent cs w⁻¹ s hd) s
  rw [Finsupp.coe_neg, Pi.neg_apply, inParabolic_repr_outside cs K (inParabolic_inv cs K hw) _ hs,
    simpleRoot, Finsupp.single_eq_same] at h1
  linarith

private lemma Sortable_nil (cs : CoxeterSystem M W) (v : W) : Sortable cs [] v ↔ v = 1 := by rw [Sortable]

private lemma Sortable_cons_pos (cs : CoxeterSystem M W) {s : B} {L' : List B} {v : W}
    (h : isLeftD cs v s) : Sortable cs (s :: L') v ↔ Sortable cs (L' ++ [s]) (cs.simple s * v) := by
  conv_lhs => rw [Sortable]
  split_ifs <;> first | exact Iff.rfl | contradiction

private lemma Sortable_cons_neg (cs : CoxeterSystem M W) {s : B} {L' : List B} {v : W}
    (h : ¬ isLeftD cs v s) : Sortable cs (s :: L') v ↔ inParabolic cs L'.toFinset v ∧ Sortable cs L' v := by
  conv_lhs => rw [Sortable]
  split_ifs <;> first | exact Iff.rfl | contradiction

private lemma cl_nil (cs : CoxeterSystem M W) (v : W) : cl cs [] v = ∅ := by rw [cl]

private lemma cl_cons_pos (cs : CoxeterSystem M W) {s : B} {L' : List B} {v : W}
    (h : isLeftD cs v s) : cl cs (s :: L') v = (cl cs (L' ++ [s]) (cs.simple s * v)).image (sigmaS cs s) := by
  conv_lhs => rw [cl]
  split_ifs <;> first | rfl | contradiction

private lemma cl_cons_neg (cs : CoxeterSystem M W) {s : B} {L' : List B} {v : W}
    (h : ¬ isLeftD cs v s) : cl cs (s :: L') v = insert (-simpleRoot s) (cl cs L' v) := by
  conv_lhs => rw [cl]
  split_ifs <;> first | rfl | contradiction

private lemma Sortable_induction (cs : CoxeterSystem M W) (P : List B → W → Prop)
    (hbase : ∀ v : W, P [] v)
    (hpos : ∀ (s : B) (L' : List B) (v : W), isLeftD cs v s → P (L' ++ [s]) (cs.simple s * v) → P (s :: L') v)
    (hneg : ∀ (s : B) (L' : List B) (v : W), ¬ isLeftD cs v s → P L' v → P (s :: L') v) :
    ∀ (L : List B) (v : W), P L v := by
  have hlen : ∀ (n k : ℕ) (L : List B) (v : W), L.length = n → cs.length v = k → P L v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro L v hL hv
        cases L with
        | nil => exact hbase v
        | cons s L' =>
          by_cases hd : isLeftD cs v s
          · apply hpos s L' v hd
            have hlt : cs.length (cs.simple s * v) < k := by
              have := (isLeftD_iff_length_add cs v s).mp hd; omega
            exact ihk (cs.length (cs.simple s * v)) hlt (L' ++ [s]) (cs.simple s * v) (by simp [← hL]) rfl
          · apply hneg s L' v hd
            exact ihn L'.length (by simp [← hL]) (cs.length v) L' v rfl rfl
  intro L v; exact hlen L.length (cs.length v) L v rfl rfl

private lemma nodup_append_singleton_of_nodup_cons {s : B} {L' : List B}
    (h : (s :: L').Nodup) : (L' ++ [s]).Nodup := by
  rw [List.nodup_cons] at h
  exact List.nodup_append.mpr ⟨h.2, List.nodup_singleton s, fun a ha b hb => by
    rw [List.mem_singleton] at hb; subst hb; exact fun heq => h.1 (heq ▸ ha)⟩

private lemma Sortable_inParabolic (cs : CoxeterSystem M W) :
    ∀ (L : List B) (v : W), Sortable cs L v → inParabolic cs L.toFinset v := by
  apply Sortable_induction cs (fun L v => Sortable cs L v → inParabolic cs L.toFinset v)
  · intro v h; rw [Sortable_nil] at h; subst h; exact inParabolic_one cs _
  · intro s L' v hs ih hsort
    rw [Sortable_cons_pos cs hs] at hsort
    have hsub : (L' ++ [s]).toFinset = (s :: L').toFinset := by ext x; simp [or_comm]
    have hp := ih hsort; rw [hsub] at hp
    have hmul : v = cs.simple s * (cs.simple s * v) := by rw [← mul_assoc, simple_mul_simple, one_mul]
    rw [hmul]; exact inParabolic_mul cs _ (inParabolic_simple cs (by simp)) hp
  · intro s L' v hs _ hsort
    rw [Sortable_cons_neg cs hs] at hsort
    exact inParabolic_mono cs (by intro x hx; simp at hx ⊢; right; exact hx) hsort.1

private lemma cl_mem_neg_or_Inv (cs : CoxeterSystem M W) :
    ∀ (L : List B) (v : W), Sortable cs L v →
      ∀ β ∈ cl cs L v, (∃ j ∈ L.toFinset, β = -simpleRoot j) ∨ β ∈ Inv cs v := by
  apply Sortable_induction cs
    (fun L v => Sortable cs L v → ∀ β ∈ cl cs L v, (∃ j ∈ L.toFinset, β = -simpleRoot j) ∨ β ∈ Inv cs v)
  · intro v _ β hβ; rw [cl_nil] at hβ; simp at hβ
  · intro s L' v hs ih hsort β hβ
    rw [Sortable_cons_pos cs hs] at hsort
    rw [cl_cons_pos cs hs, Finset.mem_image] at hβ
    rcases hβ with ⟨γ, hγ, rfl⟩
    have hset : (L' ++ [s]).toFinset = (s :: L').toFinset := by ext x; simp
    rcases ih hsort γ hγ with ⟨j, hj, rfl⟩ | hγ_inv
    · by_cases hjs : j = s
      · subst hjs; rw [sigmaS_neg_self]; right; rw [mem_Inv]
        refine ⟨⟨Glue.simpleRoot_mem_roots cs j, isNonneg_single j⟩, ?_⟩
        exact (neg_isNonneg_iff_not_isNonneg cs (repr_mem_roots cs v⁻¹ (Glue.simpleRoot_mem_roots cs j))).mp
          (nonneg_neg_of_isRightDescent cs v⁻¹ j hs)
      · rw [sigmaS_neg_ne cs hjs, hset] at *; exact Or.inl ⟨j, hset ▸ hj, rfl⟩
    · have hγm := mem_Inv.mp hγ_inv
      have hnd_sv : ¬ cs.IsRightDescent (v⁻¹ * cs.simple s) s := by
        have h1 : ¬ isLeftD cs (cs.simple s * v) s := by
          rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
          have := (isLeftD_iff_length_add cs v s).mp hs; omega
        dsimp [isLeftD] at h1; rwa [mul_inv_rev, simple_inv] at h1
      have hγ_ne : γ ≠ simpleRoot s := by
        intro heq; subst heq
        have h2 := hγm.2; rw [mul_inv_rev, simple_inv] at h2
        exact h2 (nonneg_of_not_isRightDescent cs (cs.length (v⁻¹ * cs.simple s)) _ le_rfl s hnd_sv)
      rw [sigmaS_pos cs s hγm.1]; right; rw [mem_Inv]
      refine ⟨(simple_apply_posRoot_of_ne cs hγm.1 hγ_ne).1, ?_⟩
      have hcomp : cs.geometricRepresentation v⁻¹ (cs.geometricRepresentation (cs.simple s) γ) =
          cs.geometricRepresentation (cs.simple s * v)⁻¹ γ := by
        rw [mul_inv_rev, simple_inv, ← Module.End.mul_apply, ← map_mul]
      rw [hcomp]; exact hγm.2
  · intro s L' v hs ih hsort β hβ
    rw [Sortable_cons_neg cs hs] at hsort
    rw [cl_cons_neg cs hs, Finset.mem_insert] at hβ
    rcases hβ with rfl | hβ'
    · exact Or.inl ⟨s, by simp, rfl⟩
    · rcases ih hsort.2 β hβ' with ⟨j, hj, rfl⟩ | hinv
      · exact Or.inl ⟨j, by simp [hj], rfl⟩
      · exact Or.inr hinv

private lemma cl_subset_aPosJ (cs : CoxeterSystem M W) {L : List B} {v : W} (hsort : Sortable cs L v) :
    cl cs L v ⊆ aPosJ cs L.toFinset := by
  intro β hβ
  have hv := Sortable_inParabolic cs L v hsort
  rcases cl_mem_neg_or_Inv cs L v hsort β hβ with ⟨j, hj, rfl⟩ | hinv
  · exact neg_simple_mem_aPosJ cs L.toFinset hj
  · exact mem_aPosJ.mpr ⟨(mem_aPos_iff _).mpr (Or.inl (mem_Inv.mp hinv).1),
      Inv_subset_of_inParabolic cs L.toFinset hv hinv⟩

private lemma cl_neg_simple_inParabolic (cs : CoxeterSystem M W) :
    ∀ (L : List B) (v : W), L.Nodup → Sortable cs L v → ∀ i ∈ L.toFinset,
      (-simpleRoot i ∈ cl cs L v ↔ inParabolic cs (L.toFinset.erase i) v) := by
  apply Sortable_induction cs
    (fun L v => L.Nodup → Sortable cs L v → ∀ i ∈ L.toFinset,
      (-simpleRoot i ∈ cl cs L v ↔ inParabolic cs (L.toFinset.erase i) v))
  · intro v _ _ i hi; simp at hi
  · intro s L' v hs ih hnodup hsort i hi
    have hnodup' := nodup_append_singleton_of_nodup_cons hnodup
    rw [Sortable_cons_pos cs hs] at hsort
    rw [cl_cons_pos cs hs, Finset.mem_image]
    have hset : (L' ++ [s]).toFinset = (s :: L').toFinset := by ext x; simp
    by_cases his : i = s
    · subst his
      constructor
      · rintro ⟨γ, hγ, heq⟩
        have hγ_aPos : γ ∈ aPos cs := (mem_aPosJ.mp (cl_subset_aPosJ cs hsort hγ)).1
        have hγ_eq : γ = simpleRoot i := by
          have := congrArg (sigmaS cs i) heq
          rwa [sigmaS_invol_aPos cs i hγ_aPos, sigmaS_neg_self] at this
        subst hγ_eq
        rcases cl_mem_neg_or_Inv cs (L' ++ [i]) (cs.simple i * v) hsort _ hγ with ⟨j, _, heq⟩ | hinv
        · exact (neg_simpleRoot_ne_pos ⟨Glue.simpleRoot_mem_roots cs i, isNonneg_single i⟩ j heq).elim
        · exfalso
          have hnd_sv : ¬ cs.IsRightDescent (v⁻¹ * cs.simple i) i := by
            have h1 : ¬ isLeftD cs (cs.simple i * v) i := by
              rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]
              have := (isLeftD_iff_length_add cs v i).mp hs; omega
            dsimp [isLeftD] at h1; rwa [mul_inv_rev, simple_inv] at h1
          have h2 := (mem_Inv.mp hinv).2; rw [mul_inv_rev, simple_inv] at h2
          exact h2 (nonneg_of_not_isRightDescent cs (cs.length (v⁻¹ * cs.simple i)) _ le_rfl i hnd_sv)
      · intro hp; exact (inParabolic_not_isLeftD cs hp (Finset.notMem_erase i _) hs).elim
    · have hi' : i ∈ (L' ++ [s]).toFinset := by rw [hset]; exact hi
      have hiff := ih hnodup' hsort i hi'
      have hsig_i := sigmaS_neg_ne cs his
      have hmem_iff : (∃ γ ∈ cl cs (L' ++ [s]) (cs.simple s * v), sigmaS cs s γ = -simpleRoot i) ↔
          -simpleRoot i ∈ cl cs (L' ++ [s]) (cs.simple s * v) := by
        constructor
        · rintro ⟨γ, hγ, heq⟩
          have hγ_aPos : γ ∈ aPos cs := (mem_aPosJ.mp (cl_subset_aPosJ cs hsort hγ)).1
          have h1 := congrArg (sigmaS cs s) heq
          rw [sigmaS_invol_aPos cs s hγ_aPos, hsig_i] at h1; rwa [h1] at hγ
        · intro h; exact ⟨-simpleRoot i, h, hsig_i⟩
      rw [hmem_iff, hiff, hset]
      have hs_mem : s ∈ (s :: L').toFinset.erase i := Finset.mem_erase.mpr ⟨Ne.symm his, by simp⟩
      constructor
      · intro hp
        have hmul : v = cs.simple s * (cs.simple s * v) := by rw [← mul_assoc, simple_mul_simple, one_mul]
        rw [hmul]; exact inParabolic_mul cs _ (inParabolic_simple cs hs_mem) hp
      · intro hp; exact inParabolic_mul cs _ (inParabolic_simple cs hs_mem) hp
  · intro s L' v hs ih hnodup hsort i hi
    rw [List.nodup_cons] at hnodup
    rw [Sortable_cons_neg cs hs] at hsort
    rw [cl_cons_neg cs hs, Finset.mem_insert]
    by_cases his : i = s
    · subst his
      have heq_set : (i :: L').toFinset.erase i = L'.toFinset := by
        ext x; simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨hne, rfl | h⟩
          · exact (hne rfl).elim
          · exact h
        · intro h; exact ⟨fun h' => hnodup.1 (h' ▸ h), Or.inr h⟩
      rw [heq_set]; simp [hsort.1]
    · have hiL' : i ∈ L'.toFinset := by
        rw [List.mem_toFinset] at hi ⊢; exact (List.mem_cons.mp hi).resolve_left his
      simp only [neg_simpleRoot_ne_of_ne his, false_or, ih hnodup.2 hsort.2 i hiL']
      constructor
      · intro hp; exact inParabolic_mono cs (by
          intro x hx; simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons] at hx ⊢
          exact ⟨hx.1, Or.inr hx.2⟩) hp
      · intro hp
        have hinter := inParabolic_inter cs hsort.1 hp
        refine inParabolic_mono cs (fun x hx => ?_) hinter
        simp only [Finset.mem_inter, Finset.mem_erase, List.mem_toFinset, List.mem_cons] at hx ⊢
        exact ⟨hx.2.1, hx.1⟩

private lemma Sortable_erase_iff_and_cl_eq (cs : CoxeterSystem M W) :
    ∀ (L : List B) (v : W), L.Nodup → ∀ i ∈ L.toFinset, inParabolic cs (L.toFinset.erase i) v →
      (Sortable cs L v ↔ Sortable cs (L.erase i) v) ∧
        (Sortable cs L v → cl cs L v = insert (-simpleRoot i) (cl cs (L.erase i) v)) := by
  apply Sortable_induction cs
    (fun L v => L.Nodup → ∀ i ∈ L.toFinset, inParabolic cs (L.toFinset.erase i) v →
      (Sortable cs L v ↔ Sortable cs (L.erase i) v) ∧
        (Sortable cs L v → cl cs L v = insert (-simpleRoot i) (cl cs (L.erase i) v)))
  · intro v _ i hi; simp at hi
  · intro s L' v hs ih hnodup i hi hp
    have hnd_cons := List.nodup_cons.mp hnodup
    have hnodup' := nodup_append_singleton_of_nodup_cons hnodup
    have his : i ≠ s := fun h => by subst h; exact inParabolic_not_isLeftD cs hp (Finset.notMem_erase i _) hs
    have hset : (L' ++ [s]).toFinset = (s :: L').toFinset := by ext x; simp [or_comm]
    have hs_mem : s ∈ (s :: L').toFinset.erase i := Finset.mem_erase.mpr ⟨Ne.symm his, by simp⟩
    have hp' : inParabolic cs ((L' ++ [s]).toFinset.erase i) (cs.simple s * v) := by
      rw [hset]; exact inParabolic_mul cs _ (inParabolic_simple cs hs_mem) hp
    rcases ih hnodup' i (by rw [hset]; exact hi) hp' with ⟨hiff, hcl⟩
    have herase_cons : (s :: L').erase i = s :: (L'.erase i) := List.erase_cons_tail (by simp [Ne.symm his])
    have herase_app : (L' ++ [s]).erase i = L'.erase i ++ [s] := list_erase_append_nodup hnd_cons.1 his
    rw [herase_app] at hiff hcl
    have hsort_L := Sortable_cons_pos cs (L' := L') hs
    have hsort_E : Sortable cs ((s :: L').erase i) v ↔ Sortable cs (L'.erase i ++ [s]) (cs.simple s * v) := by
      rw [herase_cons]; exact Sortable_cons_pos cs hs
    refine ⟨by rw [hsort_L, hsort_E]; exact hiff, fun hsort => ?_⟩
    have hsort' := hsort_L.mp hsort
    rw [cl_cons_pos cs hs, herase_cons, cl_cons_pos cs hs, hcl hsort', Finset.image_insert, sigmaS_neg_ne cs his]
  · intro s L' v hs ih hnodup i hi hp
    have hnd_cons := List.nodup_cons.mp hnodup
    by_cases his : i = s
    · subst his
      have herase : (i :: L').erase i = L' := List.erase_cons_head i L'
      have hset : (i :: L').toFinset.erase i = L'.toFinset := by
        rw [← list_toFinset_erase_nodup (i :: L') i hnodup, herase]
      rw [hset] at hp
      have hsort_L := Sortable_cons_neg cs (L' := L') hs
      refine ⟨by rw [hsort_L, herase]; exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩, fun _ => ?_⟩
      rw [herase, cl_cons_neg cs hs]
    · have hiL' : i ∈ L'.toFinset := by
        rw [List.mem_toFinset] at hi ⊢; exact (List.mem_cons.mp hi).resolve_left his
      have herase_cons : (s :: L').erase i = s :: (L'.erase i) := List.erase_cons_tail (by simp [Ne.symm his])
      have hsort_L := Sortable_cons_neg cs (L' := L') hs
      have hsort_E : Sortable cs ((s :: L').erase i) v ↔
          inParabolic cs (L'.erase i).toFinset v ∧ Sortable cs (L'.erase i) v := by
        rw [herase_cons]; exact Sortable_cons_neg cs hs
      by_cases hpara : inParabolic cs L'.toFinset v
      · have hpL' : inParabolic cs (L'.toFinset.erase i) v := by
          have hinter := inParabolic_inter cs hpara hp
          refine inParabolic_mono cs (fun x hx => ?_) hinter
          simp only [Finset.mem_inter, Finset.mem_erase, List.mem_toFinset, List.mem_cons] at hx ⊢
          exact ⟨hx.2.1, hx.1⟩
        rcases ih hnd_cons.2 i hiL' hpL' with ⟨hiff, hcl⟩
        have hp_erase : inParabolic cs (L'.erase i).toFinset v := by
          rwa [list_toFinset_erase_nodup L' i hnd_cons.2]
        refine ⟨by rw [hsort_L, hsort_E]; exact ⟨fun h => ⟨hp_erase, hiff.mp h.2⟩, fun h => ⟨hpara, hiff.mpr h.2⟩⟩,
          fun hsort => ?_⟩
        rw [cl_cons_neg cs hs, herase_cons, cl_cons_neg cs hs, hcl (hsort_L.mp hsort).2, Finset.insert_comm]
      · have hnot_E : ¬ inParabolic cs (L'.erase i).toFinset v := fun h => hpara (inParabolic_mono cs (by
          rw [list_toFinset_erase_nodup L' i hnd_cons.2]; exact Finset.erase_subset i _) h)
        refine ⟨by rw [hsort_L, hsort_E]; simp [hpara, hnot_E], fun hsort => (hpara (hsort_L.mp hsort).1).elim⟩

private lemma cl_neg_simple_coord_zero (cs : CoxeterSystem M W) {L : List B} (hL : L.Nodup) {v : W}
    (hsort : Sortable cs L v) {i : B} (hi_mem : -simpleRoot i ∈ cl cs L v)
    {b : B →₀ ℝ} (hb_mem : b ∈ cl cs L v) (hb_ne : b ≠ -simpleRoot i) : b i = 0 := by
  have ha := mem_aPosJ.mp (cl_subset_aPosJ cs hsort hi_mem)
  have hiL : i ∈ L.toFinset := by
    by_contra hni; have hc := ha.2 i hni
    simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at hc; linarith
  have hp := (cl_neg_simple_inParabolic cs L v hL hsort i hiL).mp hi_mem
  have hcl_eq := (Sortable_erase_iff_and_cl_eq cs L v hL i hiL hp).2 hsort
  rw [hcl_eq, Finset.mem_insert] at hb_mem
  have hbE := hb_mem.resolve_left hb_ne
  have hb_sub := cl_subset_aPosJ cs ((Sortable_erase_iff_and_cl_eq cs L v hL i hiL hp).1.mp hsort) hbE
  refine (mem_aPosJ.mp hb_sub).2 i ?_
  rw [list_toFinset_erase_nodup L i hL]; exact Finset.notMem_erase i L.toFinset

private lemma cl_card (cs : CoxeterSystem M W) :
    ∀ (L : List B) (v : W), L.Nodup → Sortable cs L v → (cl cs L v).card = L.length := by
  apply Sortable_induction cs (fun L v => L.Nodup → Sortable cs L v → (cl cs L v).card = L.length)
  · intro v _ _; rw [cl_nil]; simp
  · intro s L' v hs ih hnodup hsort
    have hnodup' := nodup_append_singleton_of_nodup_cons hnodup
    rw [Sortable_cons_pos cs hs] at hsort; rw [cl_cons_pos cs hs]
    have hinj : Set.InjOn (sigmaS cs s) (cl cs (L' ++ [s]) (cs.simple s * v)) := fun a ha b hb =>
      sigmaS_injOn cs s (mem_aPosJ.mp (cl_subset_aPosJ cs hsort ha)).1
        (mem_aPosJ.mp (cl_subset_aPosJ cs hsort hb)).1
    rw [Finset.card_image_of_injOn hinj, ih hnodup' hsort, List.length_append, List.length_singleton,
      List.length_cons]
  · intro s L' v hs ih hnodup hsort
    have hnd_cons := List.nodup_cons.mp hnodup
    rw [Sortable_cons_neg cs hs] at hsort; rw [cl_cons_neg cs hs]
    have hnot : -simpleRoot s ∉ cl cs L' v := fun hin => by
      have hc := (mem_aPosJ.mp (cl_subset_aPosJ cs hsort.2 hin)).2 s (by simp [hnd_cons.1])
      simp [simpleRoot] at hc
    rw [Finset.card_insert_of_notMem hnot, ih hnd_cons.2 hsort.2, List.length_cons]

private lemma cl_sigmaS_equiv (cs : CoxeterSystem M W) {L' : List B} (hL' : L'.Nodup) {s : B} (hs : s ∉ L') :
    (∀ v : W, Sortable cs (s :: L') v →
      ∃ v' : W, Sortable cs (L' ++ [s]) v' ∧ cl cs (L' ++ [s]) v' = (cl cs (s :: L') v).image (sigmaS cs s)) ∧
    (∀ v' : W, Sortable cs (L' ++ [s]) v' →
      ∃ v : W, Sortable cs (s :: L') v ∧ cl cs (s :: L') v = (cl cs (L' ++ [s]) v').image (sigmaS cs s)) := by
  have hbij := sortable_join_bijection cs L' hL' s hs
  have himg_invol : ∀ (S : Finset (B →₀ ℝ)), (∀ x ∈ S, x ∈ aPos cs) →
      (S.image (sigmaS cs s)).image (sigmaS cs s) = S := by
    intro S hS; rw [Finset.image_image]; ext x; simp only [Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [sigmaS_invol_aPos cs s (hS y hy)]
    · intro hx; exact ⟨x, hx, sigmaS_invol_aPos cs s (hS x hx)⟩
  constructor
  · intro v hv
    by_cases hdv : isLeftD cs v s
    · rw [Sortable_cons_pos cs hdv] at hv
      refine ⟨cs.simple s * v, hv, ?_⟩
      rw [cl_cons_pos cs hdv]; symm
      exact himg_invol _ fun x hx => (mem_aPosJ.mp (cl_subset_aPosJ cs hv hx)).1
    · rw [Sortable_cons_neg cs hdv] at hv
      refine ⟨joinR cs (cs.simple s) v, (hbij.1 v hv.2).1, ?_⟩
      rw [cl_join_simple cs L' hL' s hs v hv.2, cl_cons_neg cs hdv]
  · intro v' hv'
    by_cases hdv' : isLeftD cs v' s
    · obtain ⟨hsort_u, hjoin_u⟩ := hbij.2 v' hv' hdv'
      let u := proj cs L'.toFinset v'
      have hu_para : inParabolic cs L'.toFinset u := (proj_spec cs L'.toFinset v').2.1
      have hnd_u : ¬ isLeftD cs u s := inParabolic_not_isLeftD cs hu_para (by simp [hs])
      have hsort_su : Sortable cs (s :: L') u := (Sortable_cons_neg cs hnd_u).mpr ⟨hu_para, hsort_u⟩
      refine ⟨u, hsort_su, ?_⟩
      have hcl_j := cl_join_simple cs L' hL' s hs u hsort_u
      rw [hjoin_u, ← cl_cons_neg cs hnd_u] at hcl_j
      rw [hcl_j]; symm
      exact himg_invol _ fun x hx => (mem_aPosJ.mp (cl_subset_aPosJ cs hsort_su hx)).1
    · let v := cs.simple s * v'
      have hdv : isLeftD cs v s := by
        rw [isLeftD_iff_length_add, ← mul_assoc, simple_mul_simple, one_mul]; dsimp [v]
        have hlt := not_isLeftD_iff_length cs v' s hdv'
        have hle := cs.length_mul_le (cs.simple s) v'; rw [cs.length_simple] at hle; omega
      have hsv : cs.simple s * v = v' := by dsimp [v]; rw [← mul_assoc, simple_mul_simple, one_mul]
      have hsort_v : Sortable cs (s :: L') v := by rw [Sortable_cons_pos cs hdv, hsv]; exact hv'
      refine ⟨v, hsort_v, ?_⟩; rw [cl_cons_pos cs hdv, hsv]

private lemma cl_rotate_list (cs : CoxeterSystem M W) :
    ∀ (A R : List B), (A ++ R).Nodup →
      (∀ a ∈ A, ∀ b ∈ A, Commute (cs.simple a) (cs.simple b)) →
      (∀ v : W, Sortable cs (A ++ R) v →
        ∃ v' : W, Sortable cs (R ++ A) v' ∧
          cl cs (R ++ A) v' = (cl cs (A ++ R) v).image (fun x => A.foldr (sigmaS cs) x)) ∧
      (∀ v' : W, Sortable cs (R ++ A) v' →
        ∃ v : W, Sortable cs (A ++ R) v ∧
          cl cs (A ++ R) v = (cl cs (R ++ A) v').image (fun x => A.foldr (sigmaS cs) x)) := by
  intro A
  induction A with
  | nil =>
    intro R _ _
    exact ⟨fun v hv => ⟨v, by simpa using hv, by simp⟩, fun v' hv' => ⟨v', by simpa using hv', by simp⟩⟩
  | @cons a A' ih =>
    intro R hnd hcomm
    have hnd_cons := List.nodup_cons.mp hnd
    have ha_notin : a ∉ A' ++ R := hnd_cons.1
    have hnd_rot : (A' ++ (R ++ [a])).Nodup := by
      have h1 : (A' ++ R ++ [a]).Nodup := List.nodup_append.mpr
        ⟨hnd_cons.2, List.nodup_singleton a, fun x hx y hy => by
          rw [List.mem_singleton] at hy; subst hy; exact fun h => ha_notin (h ▸ hx)⟩
      simpa [List.append_assoc] using h1
    have hcomm' : ∀ x ∈ A', ∀ y ∈ A', Commute (cs.simple x) (cs.simple y) :=
      fun x hx y hy => hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hfold_comm : ∀ (L_sub : List B), L_sub.Nodup → a ∉ L_sub →
        (∀ x ∈ L_sub, Commute (cs.simple a) (cs.simple x)) →
        ∀ x ∈ aPos cs, L_sub.foldr (sigmaS cs) (sigmaS cs a x) = sigmaS cs a (L_sub.foldr (sigmaS cs) x) := by
      intro L_sub
      induction L_sub with
      | nil => intro _ _ _ x _; rfl
      | cons b L_sub' ihL =>
        intro hndL haL hcommL x hx
        have hndL' := (List.nodup_cons.mp hndL).2
        have haL' : a ∉ L_sub' := fun h => haL (List.mem_cons_of_mem b h)
        have hcommL' : ∀ y ∈ L_sub', Commute (cs.simple a) (cs.simple y) :=
          fun y hy => hcommL y (List.mem_cons_of_mem b hy)
        have hfold_mem : ∀ (M_l : List B) (y : B →₀ ℝ), y ∈ aPos cs → M_l.foldr (sigmaS cs) y ∈ aPos cs := by
          intro M_l y hy; induction M_l with
          | nil => exact hy
          | cons m _ ihM => exact sigmaS_mem_aPos cs m ihM
        have hab : a ≠ b := fun h => haL (h ▸ List.mem_cons_self)
        simp only [List.foldr_cons]
        rw [ihL hndL' haL' hcommL' x hx,
          sigmaS_comm_of_commute cs hab.symm (hcommL b List.mem_cons_self).symm (hfold_mem L_sub' x hx)]
    have ha_notin_A' : a ∉ A' := fun h => ha_notin (List.mem_append_left R h)
    have hnd_A' : A'.Nodup := (List.nodup_append.mp hnd_cons.2).1
    have hcomm_aA' : ∀ x ∈ A', Commute (cs.simple a) (cs.simple x) :=
      fun x hx => hcomm a List.mem_cons_self x (List.mem_cons_of_mem a hx)
    have hnd2 : (A' ++ R).Nodup := hnd_cons.2
    rcases cl_sigmaS_equiv cs hnd2 ha_notin with ⟨heq_fwd, heq_bwd⟩
    rcases ih (R ++ [a]) hnd_rot hcomm' with ⟨hrot_fwd, hrot_bwd⟩
    constructor
    · intro v hv
      obtain ⟨v₁, hv₁, hcl₁⟩ := heq_fwd v hv
      have hv₁' : Sortable cs (A' ++ (R ++ [a])) v₁ := by simpa [List.append_assoc] using hv₁
      obtain ⟨v', hv', hcl'⟩ := hrot_fwd v₁ hv₁'
      refine ⟨v', by simpa [List.append_assoc] using hv', ?_⟩
      rw [show R ++ a :: A' = (R ++ [a]) ++ A' by simp [List.append_assoc], hcl',
        show A' ++ (R ++ [a]) = (A' ++ R) ++ [a] by simp [List.append_assoc]]
      change Finset.image (fun x => List.foldr (sigmaS cs) x A') (cl cs ((A' ++ R) ++ [a]) v₁) = _
      rw [hcl₁, Finset.image_image]
      exact Finset.image_congr fun x hx =>
        hfold_comm A' hnd_A' ha_notin_A' hcomm_aA' x (mem_aPosJ.mp (cl_subset_aPosJ cs hv hx)).1
    · intro v' hv'
      obtain ⟨v₁, hv₁, hcl₁⟩ := hrot_bwd v' (by simpa [List.append_assoc] using hv')
      obtain ⟨v, hv, hcl⟩ := heq_bwd v₁ (by simpa [List.append_assoc] using hv₁)
      refine ⟨v, hv, ?_⟩
      change cl cs (a :: (A' ++ R)) v = _
      rw [hcl, show A' ++ R ++ [a] = A' ++ (R ++ [a]) by simp [List.append_assoc],
        hcl₁, show R ++ a :: A' = (R ++ [a]) ++ A' by simp [List.append_assoc], Finset.image_image]
      rfl

private noncomputable def L_false_univ {cs : CoxeterSystem M W} (χ : Bicolouring cs) : List B :=
  (Finset.univ.filter (fun i : B => χ.colour i = false)).toList

private noncomputable def L_true_univ {cs : CoxeterSystem M W} (χ : Bicolouring cs) : List B :=
  (Finset.univ.filter (fun i : B => χ.colour i = true)).toList

private noncomputable def LF {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) : List B :=
  (L_false_univ χ).filter (fun i => decide (i ∈ J))

private noncomputable def LT {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) : List B :=
  (L_true_univ χ).filter (fun i => decide (i ∈ J))

private noncomputable def LJ {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) : List B :=
  LF χ J ++ LT χ J

private noncomputable def LJ' {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) : List B :=
  LT χ J ++ LF χ J

private lemma LF_nodup {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) : (LF χ J).Nodup :=
  (Finset.nodup_toList _).filter _

private lemma LT_nodup {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) : (LT χ J).Nodup :=
  (Finset.nodup_toList _).filter _

private lemma mem_LF_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (i : B) :
    i ∈ LF χ J ↔ i ∈ J ∧ χ.colour i = false := by simp [LF, L_false_univ, and_comm]

private lemma mem_LT_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (i : B) :
    i ∈ LT χ J ↔ i ∈ J ∧ χ.colour i = true := by simp [LT, L_true_univ, and_comm]

private lemma LJ_nodup {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) : (LJ χ J).Nodup := by
  refine List.nodup_append.mpr ⟨LF_nodup χ J, LT_nodup χ J, fun a ha b hb heq => by
    subst heq; have h1 := ((mem_LF_iff χ J a).mp ha).2; have h2 := ((mem_LT_iff χ J a).mp hb).2
    rw [h1] at h2; cases h2⟩

private lemma LJ'_nodup {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) : (LJ' χ J).Nodup := by
  refine List.nodup_append.mpr ⟨LT_nodup χ J, LF_nodup χ J, fun a ha b hb heq => by
    subst heq; have h1 := ((mem_LT_iff χ J a).mp ha).2; have h2 := ((mem_LF_iff χ J a).mp hb).2
    rw [h1] at h2; cases h2⟩

private lemma LJ_toFinset {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) :
    (LJ χ J).toFinset = J := by
  ext i; rw [List.mem_toFinset, LJ, List.mem_append, mem_LF_iff, mem_LT_iff]; cases χ.colour i <;> simp

private lemma LJ'_toFinset {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) :
    (LJ' χ J).toFinset = J := by
  ext i; rw [List.mem_toFinset, LJ', List.mem_append, mem_LT_iff, mem_LF_iff]; cases χ.colour i <;> simp

private lemma LJ_erase {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (i : B) :
    (LJ χ J).erase i = LJ χ (J.erase i) :=
  append_filter_erase (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun j h1 h2 => by
      have c1 : χ.colour j = false := by simpa [L_false_univ] using h1
      have c2 : χ.colour j = true := by simpa [L_true_univ] using h2
      rw [c1] at c2; cases c2)
    J i

private lemma LJ'_erase {cs : CoxeterSystem M W} (χ : Bicolouring cs) (J : Finset B) (i : B) :
    (LJ' χ J).erase i = LJ' χ (J.erase i) :=
  append_filter_erase (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun j h1 h2 => by
      have c1 : χ.colour j = true := by simpa [L_true_univ] using h1
      have c2 : χ.colour j = false := by simpa [L_false_univ] using h2
      rw [c1] at c2; cases c2)
    J i

private lemma tauJ_eq_foldr_sigmaS (χ : Bicolouring cs) (J : Finset B) (ε : Bool)
    {S_list : List B} (hnd : S_list.Nodup) (hmem : ∀ i, i ∈ S_list ↔ i ∈ J ∧ χ.colour i = ε)
    {a : B →₀ ℝ} (ha : a ∈ aPosJ cs J) :
    S_list.foldr (sigmaS cs) a = tauJ χ J ε a := by
  classical
  have hcomm_list : ∀ L_sub : List B, (∀ i ∈ L_sub, χ.colour i = ε) →
      ∀ x ∈ L_sub, ∀ y ∈ L_sub, x ≠ y → M.geometricForm (simpleRoot x) (simpleRoot y) = 0 :=
    fun L_sub hcol x hx y hy hne =>
      commute_simple_form_zero cs hne (χ.comm x y ((hcol x hx).trans (hcol y hy).symm))
  have hfold_neg : ∀ (L_sub : List B), L_sub.Nodup → (∀ i ∈ L_sub, χ.colour i = ε) →
      ∀ k : B, L_sub.foldr (sigmaS cs) (-simpleRoot k) =
        if k ∈ L_sub then simpleRoot k else -simpleRoot k := by
    intro L_sub; induction L_sub with
    | nil => intro _ _ k; simp
    | cons m L_sub' ih =>
      intro hndL hcolL k
      have hndL' := (List.nodup_cons.mp hndL).2
      have hm_notin := (List.nodup_cons.mp hndL).1
      have hcolL' : ∀ i ∈ L_sub', χ.colour i = ε := fun i hi => hcolL i (List.mem_cons_of_mem m hi)
      rw [List.foldr_cons, ih hndL' hcolL' k]
      by_cases hkL : k ∈ L_sub'
      · have hmk : m ≠ k := fun h => hm_notin (h ▸ hkL)
        simp only [hkL, ↓reduceIte, List.mem_cons, or_true]
        rw [sigmaS_pos cs m ⟨Glue.simpleRoot_mem_roots cs k, isNonneg_single k⟩,
          Glue.geometricRepresentation_simple_apply,
          commute_simple_form_zero cs hmk (χ.comm m k ((hcolL m List.mem_cons_self).trans (hcolL' k hkL).symm)),
          mul_zero, zero_smul, sub_zero]
      · simp only [hkL, ↓reduceIte, List.mem_cons, or_false]
        by_cases hmk : k = m
        · subst hmk; simp only [↓reduceIte, sigmaS_neg_self]
        · simp only [hmk, ↓reduceIte]; exact sigmaS_neg_ne cs hmk
  rcases (mem_aPos_iff a).mp (mem_aPosJ.mp ha).1 with hpos | ⟨k, rfl⟩
  · have htau : tauJ χ J ε a = cs.geometricRepresentation (prodJ χ J ε) a := by
      dsimp [tauJ]; split_ifs with h
      · rcases h with ⟨i, _, _, heq⟩; exact (neg_simpleRoot_ne_pos hpos i heq).elim
      · rfl
    rw [htau]
    by_cases hsimp : ∃ k ∈ S_list, a = simpleRoot k
    · rcases hsimp with ⟨k, hkS, rfl⟩
      have hk_m := (hmem k).mp hkS
      rw [prodJ_neg_simple_same χ J hk_m.1 hk_m.2]
      have hfold_pos : ∀ (L_sub : List B), L_sub.Nodup → (∀ i ∈ L_sub, χ.colour i = ε) →
          L_sub.foldr (sigmaS cs) (simpleRoot k) = if k ∈ L_sub then -simpleRoot k else simpleRoot k := by
        intro L_sub; induction L_sub with
        | nil => intro _ _; simp
        | cons m L_sub' ih =>
          intro hndL hcolL
          have hndL' := (List.nodup_cons.mp hndL).2
          have hm_notin := (List.nodup_cons.mp hndL).1
          have hcolL' : ∀ i ∈ L_sub', χ.colour i = ε := fun i hi => hcolL i (List.mem_cons_of_mem m hi)
          rw [List.foldr_cons, ih hndL' hcolL']
          by_cases hkL : k ∈ L_sub'
          · have hmk : m ≠ k := fun h => hm_notin (h ▸ hkL)
            simp only [hkL, ↓reduceIte, List.mem_cons, or_true]; exact sigmaS_neg_ne cs hmk.symm
          · simp only [hkL, ↓reduceIte, List.mem_cons, or_false]
            by_cases hmk : k = m
            · subst hmk; simp only [↓reduceIte]; exact sigmaS_pos_self cs k
            · simp only [hmk, ↓reduceIte]
              rw [sigmaS_pos cs m ⟨Glue.simpleRoot_mem_roots cs k, isNonneg_single k⟩,
                Glue.geometricRepresentation_simple_apply,
                commute_simple_form_zero cs (Ne.symm hmk)
                  (χ.comm m k ((hcolL m List.mem_cons_self).trans hk_m.2.symm)),
                mul_zero, zero_smul, sub_zero]
      rw [hfold_pos S_list hnd (fun i hi => ((hmem i).mp hi).2)]; simp [hkS]
    · have hsub_fold : ∀ (L_sub : List B), L_sub.Nodup → (∀ i ∈ L_sub, i ∈ S_list) →
          L_sub.foldr (sigmaS cs) a = cs.geometricRepresentation (cs.wordProd L_sub) a ∧
          L_sub.foldr (sigmaS cs) a ∈ positiveRoots cs := by
        intro L_sub; induction L_sub with
        | nil => intro _ _; simp [CoxeterSystem.wordProd, hpos]
        | cons m L_sub' ih =>
          intro hndL hsubL
          have hndL' := (List.nodup_cons.mp hndL).2
          have hsubL' : ∀ i ∈ L_sub', i ∈ S_list := fun i hi => hsubL i (List.mem_cons_of_mem m hi)
          rcases ih hndL' hsubL' with ⟨ih_eq, ih_pos⟩
          have hmS := hsubL m List.mem_cons_self
          have hm_ne : cs.geometricRepresentation (cs.wordProd L_sub') a ≠ simpleRoot m := by
            intro heq
            have hword_sq : cs.wordProd L_sub' * cs.wordProd L_sub' = 1 :=
              wordProd_comm_sq cs L_sub' fun x hx y hy =>
                χ.comm x y ((((hmem x).mp (hsubL' x hx)).2).trans (((hmem y).mp (hsubL' y hy)).2).symm)
            have ha_eq : a = cs.geometricRepresentation (cs.wordProd L_sub') (simpleRoot m) := by
              calc a = cs.geometricRepresentation (cs.wordProd L_sub' * cs.wordProd L_sub') a := by
                      rw [hword_sq, map_one, Module.End.one_apply]
                _ = cs.geometricRepresentation (cs.wordProd L_sub') (simpleRoot m) := by
                      rw [map_mul, Module.End.mul_apply, heq]
            have hm_notin : m ∉ L_sub' := (List.nodup_cons.mp hndL).1
            rw [wordProd_comm_apply cs L_sub' hndL'
              (hcomm_list L_sub' fun i hi => ((hmem i).mp (hsubL' i hi)).2)] at ha_eq
            have hsum0 : ∑ i ∈ L_sub'.toFinset,
                (2 * M.geometricForm (simpleRoot i) (simpleRoot m)) • simpleRoot i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                rw [List.mem_toFinset] at hi
                have him : i ≠ m := fun h => hm_notin (h ▸ hi)
                rw [commute_simple_form_zero cs him
                  (χ.comm i m (((hmem i).mp (hsubL' i hi)).2.trans ((hmem m).mp hmS).2.symm)),
                  mul_zero, zero_smul]
            rw [hsum0, sub_zero] at ha_eq; exact hsimp ⟨m, hmS, ha_eq⟩
          rw [List.foldr_cons, ih_eq]
          rw [ih_eq] at ih_pos
          rw [sigmaS_pos cs m ih_pos, cs.wordProd_cons, map_mul, Module.End.mul_apply]
          exact ⟨rfl, (simple_apply_posRoot_of_ne cs ih_pos hm_ne).1⟩
      rw [(hsub_fold S_list hnd (fun _ h => h)).1]
      rw [wordProd_comm_apply cs S_list hnd (hcomm_list S_list fun i hi => ((hmem i).mp hi).2), prodJ_apply]
      congr 2; ext i; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  · have hkJ : k ∈ J := by
      by_contra hnk; have hc := (mem_aPosJ.mp ha).2 k hnk
      simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at hc; linarith
    rw [hfold_neg S_list hnd (fun i hi => ((hmem i).mp hi).2) k]
    dsimp [tauJ]
    by_cases hk_col : χ.colour k = ε
    · have hkS : k ∈ S_list := (hmem k).mpr ⟨hkJ, hk_col⟩
      simp only [hkS, ↓reduceIte]
      split_ifs with hneg
      · rcases hneg with ⟨j, _, hjne, heq⟩
        have hkj : k = j := by by_contra hne; exact neg_simpleRoot_ne_of_ne hne heq
        subst hkj; exact (hjne hk_col).elim
      · rw [map_neg, prodJ_neg_simple_same χ J hkJ hk_col, neg_neg]
    · have hkS : k ∉ S_list := fun h => hk_col ((hmem k).mp h).2
      simp only [hkS, ↓reduceIte]
      split_ifs with hneg
      · rfl
      · exact (hneg ⟨k, hkJ, hk_col, rfl⟩).elim

private def isClusterS (χ : Bicolouring cs) (J : Finset B) (C : Finset (B →₀ ℝ)) : Prop :=
  ∃ v : W, Sortable cs (LJ χ J) v ∧ C = cl cs (LJ χ J) v

private def isClusterS' (χ : Bicolouring cs) (J : Finset B) (C : Finset (B →₀ ℝ)) : Prop :=
  ∃ v : W, Sortable cs (LJ' χ J) v ∧ C = cl cs (LJ' χ J) v

private lemma isClusterS_subset_aPosJ {χ : Bicolouring cs} {J : Finset B} {C : Finset (B →₀ ℝ)}
    (hC : isClusterS χ J C) : C ⊆ aPosJ cs J := by
  rcases hC with ⟨v, hv, rfl⟩; have h := cl_subset_aPosJ cs hv; rwa [LJ_toFinset] at h

private lemma isClusterS'_subset_aPosJ {χ : Bicolouring cs} {J : Finset B} {C : Finset (B →₀ ℝ)}
    (hC : isClusterS' χ J C) : C ⊆ aPosJ cs J := by
  rcases hC with ⟨v, hv, rfl⟩; have h := cl_subset_aPosJ cs hv; rwa [LJ'_toFinset] at h

private lemma isClusterS_image_tauJ_false (χ : Bicolouring cs) (J : Finset B) {C : Finset (B →₀ ℝ)} :
    (isClusterS χ J C → isClusterS' χ J (C.image (tauJ χ J false))) ∧
    (isClusterS' χ J C → isClusterS χ J (C.image (tauJ χ J false))) := by
  have hcommF : ∀ a ∈ LF χ J, ∀ b ∈ LF χ J, Commute (cs.simple a) (cs.simple b) := fun a ha b hb =>
    χ.comm a b (((mem_LF_iff χ J a).mp ha).2.trans ((mem_LF_iff χ J b).mp hb).2.symm)
  rcases cl_rotate_list cs (LF χ J) (LT χ J) (LJ_nodup χ J) hcommF with ⟨hfwd, hbwd⟩
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨v', hv', hcl⟩ := hfwd v hv
    refine ⟨v', hv', ?_⟩
    dsimp [LJ, LJ'] at *; rw [hcl]
    refine Finset.image_congr fun a ha => ?_
    have ha' := isClusterS_subset_aPosJ ⟨v, hv, rfl⟩ ha
    exact (tauJ_eq_foldr_sigmaS χ J false (LF_nodup χ J) (mem_LF_iff χ J) ha').symm
  · rintro ⟨v', hv', rfl⟩
    obtain ⟨v, hv, hcl⟩ := hbwd v' hv'
    refine ⟨v, hv, ?_⟩
    dsimp [LJ, LJ'] at *; rw [hcl]
    refine Finset.image_congr fun a ha => ?_
    have ha' := isClusterS'_subset_aPosJ ⟨v', hv', rfl⟩ ha
    exact (tauJ_eq_foldr_sigmaS χ J false (LF_nodup χ J) (mem_LF_iff χ J) ha').symm

private lemma isClusterS'_image_tauJ_true (χ : Bicolouring cs) (J : Finset B) {C : Finset (B →₀ ℝ)} :
    (isClusterS' χ J C → isClusterS χ J (C.image (tauJ χ J true))) ∧
    (isClusterS χ J C → isClusterS' χ J (C.image (tauJ χ J true))) := by
  have hcommT : ∀ a ∈ LT χ J, ∀ b ∈ LT χ J, Commute (cs.simple a) (cs.simple b) := fun a ha b hb =>
    χ.comm a b (((mem_LT_iff χ J a).mp ha).2.trans ((mem_LT_iff χ J b).mp hb).2.symm)
  rcases cl_rotate_list cs (LT χ J) (LF χ J) (LJ'_nodup χ J) hcommT with ⟨hfwd, hbwd⟩
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨v', hv', hcl⟩ := hfwd v hv
    refine ⟨v', hv', ?_⟩
    dsimp [LJ, LJ'] at *; rw [hcl]
    refine Finset.image_congr fun a ha => ?_
    have ha' := isClusterS'_subset_aPosJ ⟨v, hv, rfl⟩ ha
    exact (tauJ_eq_foldr_sigmaS χ J true (LT_nodup χ J) (mem_LT_iff χ J) ha').symm
  · rintro ⟨v', hv', rfl⟩
    obtain ⟨v, hv, hcl⟩ := hbwd v' hv'
    refine ⟨v, hv, ?_⟩
    dsimp [LJ, LJ'] at *; rw [hcl]
    refine Finset.image_congr fun a ha => ?_
    have ha' := isClusterS_subset_aPosJ ⟨v', hv', rfl⟩ ha
    exact (tauJ_eq_foldr_sigmaS χ J true (LT_nodup χ J) (mem_LT_iff χ J) ha').symm

private lemma isClusterS_image_RphiJ (χ : Bicolouring cs) (J : Finset B) {C : Finset (B →₀ ℝ)} :
    isClusterS χ J C → isClusterS χ J (C.image (RphiJ χ J)) := fun hC => by
  have himg : C.image (RphiJ χ J) = (C.image (tauJ χ J false)).image (tauJ χ J true) := by
    rw [Finset.image_image]; rfl
  rw [himg]; exact (isClusterS'_image_tauJ_true χ J).1 ((isClusterS_image_tauJ_false χ J).1 hC)

private lemma isClusterS_pullback_RphiJ (χ : Bicolouring cs) (J : Finset B) {C : Finset (B →₀ ℝ)}
    (hC : isClusterS χ J C) : ∃ D : Finset (B →₀ ℝ), isClusterS χ J D ∧ D.image (RphiJ χ J) = C := by
  let D1 := C.image (tauJ χ J true)
  have hD1 : isClusterS' χ J D1 := (isClusterS'_image_tauJ_true χ J).2 hC
  let D := D1.image (tauJ χ J false)
  refine ⟨D, (isClusterS_image_tauJ_false χ J).2 hD1, ?_⟩
  ext x; simp only [D, D1, Finset.mem_image, RphiJ]
  constructor
  · rintro ⟨a, ⟨b, ⟨c, hcC, rfl⟩, rfl⟩, rfl⟩
    have hc_aPos := isClusterS_subset_aPosJ hC hcC
    rwa [tauJ_invol χ J false (tauJ_mem_aPosJ χ J true hc_aPos), tauJ_invol χ J true hc_aPos]
  · intro hxC
    have hx_aPos := isClusterS_subset_aPosJ hC hxC
    refine ⟨tauJ χ J false (tauJ χ J true x), ⟨tauJ χ J true x, ⟨x, hxC, rfl⟩, rfl⟩, ?_⟩
    rw [tauJ_invol χ J false (tauJ_mem_aPosJ χ J true hx_aPos), tauJ_invol χ J true hx_aPos]

private lemma image_iterate_succ {α : Type*} [DecidableEq α] (f : α → α) (m : ℕ) (S : Finset α) :
    S.image (f^[m + 1]) = (S.image (f^[m])).image f := by
  rw [Finset.image_image]; exact Finset.image_congr fun x _ => Function.iterate_succ_apply' f m x

private lemma isClusterS_iterate_image (χ : Bicolouring cs) (J : Finset B) (m : ℕ)
    {C : Finset (B →₀ ℝ)} (hC : isClusterS χ J C) :
    isClusterS χ J (C.image ((RphiJ χ J)^[m])) := by
  induction m with
  | zero => simpa using hC
  | succ m ih => rw [image_iterate_succ]; exact isClusterS_image_RphiJ χ J ih

private lemma isClusterS_iterate_pullback (χ : Bicolouring cs) (J : Finset B) (m : ℕ)
    {D : Finset (B →₀ ℝ)} (hD : isClusterS χ J D) :
    ∃ D₀ : Finset (B →₀ ℝ), isClusterS χ J D₀ ∧ D₀.image ((RphiJ χ J)^[m]) = D := by
  induction m generalizing D with
  | zero => exact ⟨D, hD, by simp⟩
  | succ m ih =>
    obtain ⟨D1, hD1, hD1_eq⟩ := isClusterS_pullback_RphiJ χ J hD
    obtain ⟨D0, hD0, hD0_eq⟩ := ih hD1
    refine ⟨D0, hD0, ?_⟩
    rw [image_iterate_succ, hD0_eq, hD1_eq]

private lemma RphiJ_injOn (χ : Bicolouring cs) (J : Finset B) : Set.InjOn (RphiJ χ J) (aPosJ cs J) :=
  fun _ ha _ hb h => tauJ_injOn χ J false ha hb
    (tauJ_injOn χ J true (tauJ_mem_aPosJ χ J false ha) (tauJ_mem_aPosJ χ J false hb) h)

private lemma RphiJ_iterate_injOn (χ : Bicolouring cs) (J : Finset B) (k : ℕ) :
    Set.InjOn ((RphiJ χ J)^[k]) (aPosJ cs J) := by
  intro a ha b hb h
  induction k generalizing a b with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact RphiJ_injOn χ J ha hb (ih (RphiJ_mem_aPosJ χ J ha) (RphiJ_mem_aPosJ χ J hb) h)

private lemma isClusterS_lift_erase (χ : Bicolouring cs) (J : Finset B) {i : B} (hi : i ∈ J)
    {C' : Finset (B →₀ ℝ)} (hC' : isClusterS χ (J.erase i) C') :
    isClusterS χ J (insert (-simpleRoot i) C') := by
  rcases hC' with ⟨v, hv, rfl⟩
  have hi_mem : i ∈ (LJ χ J).toFinset := by rw [LJ_toFinset]; exact hi
  have hv_para : inParabolic cs ((LJ χ J).toFinset.erase i) v := by
    rw [LJ_toFinset, ← LJ_toFinset χ (J.erase i)]; exact Sortable_inParabolic cs _ v hv
  have hpair := Sortable_erase_iff_and_cl_eq cs (LJ χ J) v (LJ_nodup χ J) i hi_mem hv_para
  rw [LJ_erase] at hpair
  have hv_J : Sortable cs (LJ χ J) v := hpair.1.mpr hv
  exact ⟨v, hv_J, (hpair.2 hv_J).symm⟩

private lemma isClusterS'_lift_erase (χ : Bicolouring cs) (J : Finset B) {i : B} (hi : i ∈ J)
    {C' : Finset (B →₀ ℝ)} (hC' : isClusterS' χ (J.erase i) C') :
    isClusterS' χ J (insert (-simpleRoot i) C') := by
  rcases hC' with ⟨v, hv, rfl⟩
  have hi_mem : i ∈ (LJ' χ J).toFinset := by rw [LJ'_toFinset]; exact hi
  have hv_para : inParabolic cs ((LJ' χ J).toFinset.erase i) v := by
    rw [LJ'_toFinset, ← LJ'_toFinset χ (J.erase i)]; exact Sortable_inParabolic cs _ v hv
  have hpair := Sortable_erase_iff_and_cl_eq cs (LJ' χ J) v (LJ'_nodup χ J) i hi_mem hv_para
  rw [LJ'_erase] at hpair
  have hv_J : Sortable cs (LJ' χ J) v := hpair.1.mpr hv
  exact ⟨v, hv_J, (hpair.2 hv_J).symm⟩

private lemma isClusterS_one (χ : Bicolouring cs) (J : Finset B) :
    isClusterS χ J (J.image (fun i : B => -simpleRoot i)) := by
  classical
  have hsort1 : ∀ L : List B, Sortable cs L 1 := fun L => by
    induction L with
    | nil => rw [Sortable_nil]
    | cons s L' ih =>
      have hnd : ¬ isLeftD cs (1 : W) s := inParabolic_not_isLeftD cs (inParabolic_one cs ∅) (by simp)
      rw [Sortable_cons_neg cs hnd]; exact ⟨inParabolic_one cs _, ih⟩
  have hcl1 : ∀ L : List B, cl cs L 1 = L.toFinset.image (fun i : B => -simpleRoot i) := fun L => by
    induction L with
    | nil => rw [cl_nil]; simp
    | cons s L' ih =>
      have hnd : ¬ isLeftD cs (1 : W) s := inParabolic_not_isLeftD cs (inParabolic_one cs ∅) (by simp)
      rw [cl_cons_neg cs hnd, ih, List.toFinset_cons, Finset.image_insert]
  refine ⟨1, hsort1 (LJ χ J), ?_⟩; rw [hcl1, LJ_toFinset]

private lemma CompatJ_iff_exists_isClusterS (χ : Bicolouring cs) (J : Finset B)
    {a b : B →₀ ℝ} (ha : a ∈ aPosJ cs J) (hb : b ∈ aPosJ cs J) :
    CompatJ χ J a b ↔ a ≠ b ∧ ∃ C : Finset (B →₀ ℝ), isClusterS χ J C ∧ a ∈ C ∧ b ∈ C := by
  constructor
  · rintro ⟨k, i, hiJ, ha_eq, hb_eq⟩
    have hab : a ≠ b := fun h => by
      subst h; rw [ha_eq] at hb_eq
      simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at hb_eq; linarith
    refine ⟨hab, ?_⟩
    let b' := (RphiJ χ J)^[k] b
    have hb'_mem : b' ∈ aPosJ cs (J.erase i) := by
      have hm := mem_aPosJ.mp (RphiJ_iterate_mem_aPosJ χ J hb k)
      refine mem_aPosJ.mpr ⟨hm.1, fun j hj => ?_⟩
      rw [Finset.mem_erase, not_and_or, not_not] at hj
      rcases hj with rfl | hjJ; exact hb_eq; exact hm.2 j hjJ
    obtain ⟨m, j, hjK, hb'_m⟩ := RphiJ_orbit_hits_neg_simple χ (J.erase i) hb'_mem
    obtain ⟨CK, hCK, hCK_img⟩ := isClusterS_iterate_pullback χ (J.erase i) m (isClusterS_one χ (J.erase i))
    have hb'_CK : b' ∈ CK := by
      have hj_in : (RphiJ χ (J.erase i))^[m] b' ∈ (J.erase i).image (fun r : B => -simpleRoot r) := by
        rw [hb'_m]; exact Finset.mem_image_of_mem _ hjK
      rw [← hCK_img, Finset.mem_image] at hj_in
      rcases hj_in with ⟨x, hxCK, hxeq⟩
      have heq := RphiJ_iterate_injOn χ (J.erase i) m hb'_mem (isClusterS_subset_aPosJ hCK hxCK) hxeq.symm
      rwa [heq]
    let C' := insert (-simpleRoot i) CK
    have hC' : isClusterS χ J C' := isClusterS_lift_erase χ J hiJ hCK
    obtain ⟨C, hC, hC_img⟩ := isClusterS_iterate_pullback χ J k hC'
    have haC : a ∈ C := by
      have ha_in : (RphiJ χ J)^[k] a ∈ C' := by rw [ha_eq]; exact Finset.mem_insert_self _ _
      rw [← hC_img, Finset.mem_image] at ha_in
      rcases ha_in with ⟨x, hxC, hxeq⟩
      rwa [RphiJ_iterate_injOn χ J k ha (isClusterS_subset_aPosJ hC hxC) hxeq.symm]
    have hbC : b ∈ C := by
      have hb_in : (RphiJ χ J)^[k] b ∈ C' := Finset.mem_insert_of_mem hb'_CK
      rw [← hC_img, Finset.mem_image] at hb_in
      rcases hb_in with ⟨x, hxC, hxeq⟩
      rwa [RphiJ_iterate_injOn χ J k hb (isClusterS_subset_aPosJ hC hxC) hxeq.symm]
    exact ⟨C, hC, haC, hbC⟩
  · rintro ⟨hab, C, hC, haC, hbC⟩
    obtain ⟨k, i, hiJ, ha_eq⟩ := RphiJ_orbit_hits_neg_simple χ J ha
    rcases isClusterS_iterate_image χ J k hC with ⟨v, hv, hCk_eq⟩
    have ha_in : -simpleRoot i ∈ cl cs (LJ χ J) v := by
      rw [← hCk_eq, ← ha_eq]; exact Finset.mem_image_of_mem _ haC
    have hb_in : (RphiJ χ J)^[k] b ∈ cl cs (LJ χ J) v := by
      rw [← hCk_eq]; exact Finset.mem_image_of_mem _ hbC
    have hne : (RphiJ χ J)^[k] b ≠ -simpleRoot i := by
      rw [← ha_eq]; intro heq; apply hab
      exact (RphiJ_iterate_injOn χ J k ha hb heq.symm)
    exact ⟨k, i, hiJ, ha_eq, cl_neg_simple_coord_zero cs (LJ_nodup χ J) hv ha_in hb_in hne⟩

private lemma compatJ_neg_simple (χ : Bicolouring cs) (J : Finset B) {i : B} (hi : i ∈ J)
    {b : B →₀ ℝ} (hb : b ∈ aPosJ cs J) (h : CompatJ χ J (-simpleRoot i) b) : b i = 0 := by
  obtain ⟨hne, C, ⟨v, hv, rfl⟩, haC, hbC⟩ :=
    (CompatJ_iff_exists_isClusterS χ J (neg_simple_mem_aPosJ cs J hi) hb).mp h
  exact cl_neg_simple_coord_zero cs (LJ_nodup χ J) hv haC hbC hne.symm

private lemma T_PL_linear_on_set (χ : Bicolouring cs) (J : Finset B) (ε : Bool)
    {T : Finset (B →₀ ℝ)} (hT_sub : T ⊆ aPosJ cs J)
    (hT_zero : ∀ j ∈ J, -simpleRoot j ∈ T → ∀ a ∈ T, a ≠ -simpleRoot j → a j = 0)
    {c : (B →₀ ℝ) → ℝ} (hc_nn : ∀ a ∈ T, 0 ≤ c a) :
    T_PL χ J ε (∑ a ∈ T, c a • a) = ∑ a ∈ T, c a • tauJ χ J ε a := by
  classical
  have hmax : ∀ j ∈ J, max ((∑ a ∈ T, c a • a) j) 0 = ∑ a ∈ T, c a * max (a j) 0 := fun j hj => by
    by_cases hneg : -simpleRoot j ∈ T
    · have hzero := hT_zero j hj hneg
      have hsum_v : (∑ a ∈ T, c a • a) j = -c (-simpleRoot j) := by
        rw [finsupp_finset_sum_apply, Finset.sum_eq_single (-simpleRoot j)]
        · simp [simpleRoot]
        · intro a haT hne; rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hzero a haT hne, mul_zero]
        · intro hno; exact (hno hneg).elim
      have hsum_m : ∑ a ∈ T, c a * max (a j) 0 = 0 := Finset.sum_eq_zero fun a haT => by
        by_cases ha_eq : a = -simpleRoot j
        · subst ha_eq; rw [max_eq_right (by simp [Finsupp.coe_neg, simpleRoot]), mul_zero]
        · rw [hzero a haT ha_eq, max_self, mul_zero]
      rw [hsum_v, hsum_m, max_eq_right]; linarith [hc_nn (-simpleRoot j) hneg]
    · have hann : ∀ a ∈ T, 0 ≤ a j := fun a haT => by
        by_contra hlt; push Not at hlt
        exact hneg (eq_neg_simple_of_coord_neg (mem_aPosJ.mp (hT_sub haT)).1 hlt ▸ haT)
      have hsum_nn : 0 ≤ (∑ a ∈ T, c a • a) j := by
        rw [finsupp_finset_sum_apply]
        exact Finset.sum_nonneg fun a haT => by
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (hc_nn a haT) (hann a haT)
      rw [max_eq_left hsum_nn, finsupp_finset_sum_apply]
      refine Finset.sum_congr rfl fun a haT => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, max_eq_left (hann a haT)]
  ext k; rw [T_PL_apply, finsupp_finset_sum_apply]
  have hsum_term : (∑ a ∈ T, c a • tauJ χ J ε a) k = ∑ a ∈ T, c a * (T_PL χ J ε a) k := by
    rw [finsupp_finset_sum_apply]
    exact Finset.sum_congr rfl fun a haT => by
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, T_PL_eq_tauJ χ J ε (hT_sub haT)]
  rw [hsum_term]; simp_rw [T_PL_apply]
  by_cases hk : k ∈ J ∧ χ.colour k = ε
  · simp only [hk, and_self, ↓reduceIte]
    simp_rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hmax j (Finset.mem_filter.mp hj).2.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => by rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma inCone_T_PL_image_set (χ : Bicolouring cs) (J : Finset B) (ε : Bool)
    {T : Finset (B →₀ ℝ)} (hT_sub : T ⊆ aPosJ cs J)
    (hT_zero : ∀ j ∈ J, -simpleRoot j ∈ T → ∀ a ∈ T, a ≠ -simpleRoot j → a j = 0)
    {v : B →₀ ℝ} (hv : inCone T v) : inCone (T.image (tauJ χ J ε)) (T_PL χ J ε v) := by
  classical
  rcases hv with ⟨c, hc_nn, rfl⟩
  rw [T_PL_linear_on_set χ J ε hT_sub hT_zero hc_nn]
  refine ⟨fun y => ∑ a ∈ T.filter (fun a => tauJ χ J ε a = y), c a,
    fun _ _ => Finset.sum_nonneg fun a ha => hc_nn a (Finset.mem_filter.mp ha).1, ?_⟩
  calc ∑ a ∈ T, c a • tauJ χ J ε a
      = ∑ y ∈ T.image (tauJ χ J ε), ∑ a ∈ T.filter (fun a => tauJ χ J ε a = y), c a • tauJ χ J ε a :=
          (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem _ ha) _).symm
    _ = ∑ y ∈ T.image (tauJ χ J ε), (∑ a ∈ T.filter (fun a => tauJ χ J ε a = y), c a) • y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

private lemma RphiJ_preserves_CompatJ (χ : Bicolouring cs) (J : Finset B)
    {a b : B →₀ ℝ} (ha : a ∈ aPosJ cs J) (hb : b ∈ aPosJ cs J) (h : CompatJ χ J a b) :
    CompatJ χ J (RphiJ χ J a) (RphiJ χ J b) := by
  obtain ⟨hne, C, hC, haC, hbC⟩ := (CompatJ_iff_exists_isClusterS χ J ha hb).mp h
  refine (CompatJ_iff_exists_isClusterS χ J (RphiJ_mem_aPosJ χ J ha) (RphiJ_mem_aPosJ χ J hb)).mpr
    ⟨fun heq => hne (RphiJ_injOn χ J ha hb heq), C.image (RphiJ χ J),
      isClusterS_image_RphiJ χ J hC, Finset.mem_image_of_mem _ haC, Finset.mem_image_of_mem _ hbC⟩

private lemma isClusterS_erase_of_neg_simple (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (J : Finset B) {C : Finset (B →₀ ℝ)} (hC : isClusterS χ J C)
    {i : B} (hiJ : i ∈ J) (hneg : -simpleRoot i ∈ C) :
    isClusterS χ (J.erase i) (C.erase (-simpleRoot i)) := by
  rcases hC with ⟨v, hv, rfl⟩
  have hnd := LJ_nodup χ J
  have hi_mem : i ∈ (LJ χ J).toFinset := by rw [LJ_toFinset]; exact hiJ
  have hp := (cl_neg_simple_inParabolic cs (LJ χ J) v hnd hv i hi_mem).mp hneg
  have hpair := Sortable_erase_iff_and_cl_eq cs (LJ χ J) v hnd i hi_mem hp
  rw [LJ_erase] at hpair
  have hv' : Sortable cs (LJ χ (J.erase i)) v := hpair.1.mp hv
  have hcl_eq := hpair.2 hv
  have hnotin : -simpleRoot i ∉ cl cs (LJ χ (J.erase i)) v := fun hin => by
    have hc := (mem_aPosJ.mp (cl_subset_aPosJ cs hv' hin)).2 i (by rw [LJ_toFinset]; exact Finset.notMem_erase i J)
    simp [simpleRoot] at hc
  refine ⟨v, hv', ?_⟩; rw [hcl_eq, Finset.erase_insert hnotin]

private lemma complete_and_face_J (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (n : ℕ) (J : Finset B), J.card = n →
      (∀ v : B →₀ ℝ, (∀ j, j ∉ J → v j = 0) → ∃ C, isClusterS χ J C ∧ inCone C v) ∧
      (∀ C₁, isClusterS χ J C₁ → ∀ A ⊆ C₁, ∀ C₂, isClusterS χ J C₂ →
        inCone C₂ (∑ a ∈ A, a) → A ⊆ C₂) ∧
      (∀ T ∈ gammaCJ χ J, ∀ C, isClusterS χ J C → inCone C (∑ a ∈ T, a) → T ⊆ C) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J hJcard; subst hJcard
    by_cases hJne : J.Nonempty
    · have hS_zero : ∀ {K : Finset B} {C : Finset (B →₀ ℝ)}, isClusterS χ K C →
          ∀ j ∈ K, -simpleRoot j ∈ C → ∀ a ∈ C, a ≠ -simpleRoot j → a j = 0 := by
        rintro K C ⟨v, hv, rfl⟩ j _ hj a ha hne
        exact cl_neg_simple_coord_zero cs (LJ_nodup χ K) hv hj ha hne
      have hS'_zero : ∀ {K : Finset B} {C : Finset (B →₀ ℝ)}, isClusterS' χ K C →
          ∀ j ∈ K, -simpleRoot j ∈ C → ∀ a ∈ C, a ≠ -simpleRoot j → a j = 0 := by
        rintro K C ⟨v, hv, rfl⟩ j _ hj a ha hne
        exact cl_neg_simple_coord_zero cs (LJ'_nodup χ K) hv hj ha hne
      have hA : ∀ v : B →₀ ℝ, (∀ j, j ∉ J → v j = 0) → ∃ C, isClusterS χ J C ∧ inCone C v := by
        intro v hv_supp
        let alt : ℕ → B →₀ ℝ := fun m => Nat.rec v (fun k cur => T_PL χ J (decide (k % 2 = 1)) cur) m
        have halt_supp : ∀ m j, j ∉ J → alt m j = 0 := fun m => by
          induction m with
          | zero => exact hv_supp
          | succ m ihm =>
            intro j hj; change T_PL χ J (decide (m % 2 = 1)) (alt m) j = 0; rw [T_PL_apply]
            have hnj : ¬ (j ∈ J ∧ χ.colour j = decide (m % 2 = 1)) := fun h => hj h.1
            simp only [hnj, ↓reduceIte]; exact ihm j hj
        have hex_nonpos : ∃ (m : ℕ) (i : B), i ∈ J ∧ alt m i ≤ 0 := by
          by_contra hno; push Not at hno
          have hpow_even : ∀ k : ℕ,
              alt (2 * k) = cs.geometricRepresentation ((prodJ χ J true * prodJ χ J false) ^ k) v := by
            intro k; induction k with
            | zero => simp [alt]
            | succ k ihk =>
              have hstep1 : alt (2 * k + 1) = cs.geometricRepresentation (prodJ χ J false) (alt (2 * k)) := by
                change T_PL χ J (decide ((2 * k) % 2 = 1)) (alt (2 * k)) = _
                rw [show decide ((2 * k) % 2 = 1) = false by simp [Nat.mul_mod_right]]
                exact T_PL_eq_prodJ_of_nonneg χ J false (fun j hj => le_of_lt (hno (2 * k) j hj)) (halt_supp (2 * k))
              have hstep2 : alt ((2 * k + 1) + 1) = cs.geometricRepresentation (prodJ χ J true) (alt (2 * k + 1)) := by
                change T_PL χ J (decide ((2 * k + 1) % 2 = 1)) (alt (2 * k + 1)) = _
                rw [show decide ((2 * k + 1) % 2 = 1) = true by simp [Nat.add_mod]]
                exact T_PL_eq_prodJ_of_nonneg χ J true (fun j hj => le_of_lt (hno (2 * k + 1) j hj)) (halt_supp (2 * k + 1))
              rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hstep2, hstep1, ihk, pow_succ', map_mul, map_mul,
                Module.End.mul_apply, Module.End.mul_apply]
          let cJ := prodJ χ J true * prodJ χ J false
          let N := orderOf cJ
          have hN_pos : 0 < N := orderOf_pos cJ
          let S : B →₀ ℝ := ∑ k ∈ Finset.range N, cs.geometricRepresentation (cJ ^ k) v
          have hS0 : S = 0 := orbit_sum_eq_zero χ J v fun k j hj => by
            rw [← hpow_even k]; exact halt_supp (2 * k) j hj
          rcases hJne with ⟨i₀, hi₀⟩
          have hSi₀ : 0 < S i₀ := by
            dsimp [S]
            rw [finsupp_finset_sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hN_pos)]
            have h0 : 0 < cs.geometricRepresentation (cJ ^ 0) v i₀ := by
              rw [pow_zero, map_one, Module.End.one_apply]
              change 0 < alt 0 i₀
              exact hno 0 i₀ hi₀
            have hrest : 0 ≤ ∑ k ∈ (Finset.range N).erase 0, cs.geometricRepresentation (cJ ^ k) v i₀ :=
              Finset.sum_nonneg fun k _ => by rw [← hpow_even k]; exact le_of_lt (hno (2 * k) i₀ hi₀)
            linarith
          rw [hS0] at hSi₀; simp at hSi₀
        rcases hex_nonpos with ⟨m, i, hiJ, hwi⟩
        let w := alt m
        let w' : B →₀ ℝ := w - (w i) • simpleRoot i
        have hw'_supp : ∀ j, j ∉ J.erase i → w' j = 0 := fun j hj => by
          rw [Finset.mem_erase, not_and_or, not_not] at hj
          change (w - w i • simpleRoot i) j = 0
          rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, simpleRoot]
          rcases hj with rfl | hjJ
          · simp
          · rw [halt_supp m j hjJ, Finsupp.single_eq_of_ne (fun h => by subst h; exact hjJ hiJ), mul_zero, sub_zero]
        have hlt : (J.erase i).card < J.card := Finset.card_erase_lt_of_mem hiJ
        have hpull : ∀ k : ℕ,
            ((if Even k then ∃ C, isClusterS χ J C ∧ inCone C (alt k)
              else ∃ C, isClusterS' χ J C ∧ inCone C (alt k))) →
            ∃ C, isClusterS χ J C ∧ inCone C v := fun k => by
          induction k with
          | zero => have h0 : Even 0 := ⟨0, rfl⟩; simp only [h0, ↓reduceIte]; exact id
          | succ k ihk =>
            intro hk; apply ihk
            have heq : alt k = T_PL χ J (decide (k % 2 = 1)) (alt (k + 1)) := by
              change alt k = T_PL χ J (decide (k % 2 = 1)) (T_PL χ J (decide (k % 2 = 1)) (alt k)); rw [T_PL_invol]
            have hev_succ : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
            by_cases hev : Even k
            · have hdec : decide (k % 2 = 1) = false := by
                rcases hev with ⟨t, rfl⟩; simp [show t + t = 2 * t by omega, Nat.mul_mod_right]
              simp only [hev, hev_succ, not_true_eq_false, ↓reduceIte] at hk ⊢
              rcases hk with ⟨Ck, hCk, hconek⟩
              refine ⟨Ck.image (tauJ χ J false), (isClusterS_image_tauJ_false χ J).2 hCk, ?_⟩
              rw [heq, hdec]; exact inCone_T_PL_image_set χ J false (isClusterS'_subset_aPosJ hCk) (hS'_zero hCk) hconek
            · have hdec : decide (k % 2 = 1) = true := by
                rcases Nat.even_or_odd k with hk_e | ⟨t, rfl⟩
                · exact (hev hk_e).elim
                · simp [Nat.add_mod]
              simp only [hev, hev_succ, not_false_eq_true, ↓reduceIte] at hk ⊢
              rcases hk with ⟨Ck, hCk, hconek⟩
              refine ⟨Ck.image (tauJ χ J true), (isClusterS'_image_tauJ_true χ J).2 hCk, ?_⟩
              rw [heq, hdec]; exact inCone_T_PL_image_set χ J true (isClusterS_subset_aPosJ hCk) (hS_zero hCk) hconek
        have hlift_cone : ∀ (C' : Finset (B →₀ ℝ)), (∀ x ∈ C', x ∈ aPosJ cs (J.erase i)) →
            inCone C' w' → inCone (insert (-simpleRoot i) C') w := fun C' hC'_sub ⟨c', hc'_nn, hc'_sum⟩ => by
          have hneg_notin : -simpleRoot i ∉ C' := fun hin => by
            have hc := (mem_aPosJ.mp (hC'_sub _ hin)).2 i (Finset.notMem_erase i J); simp [simpleRoot] at hc
          refine ⟨fun a => if a = -simpleRoot i then -(w i) else c' a, fun a ha => ?_, ?_⟩
          · dsimp only; split_ifs with hneg; linarith; exact hc'_nn a ((Finset.mem_insert.mp ha).resolve_left hneg)
          · rw [Finset.sum_insert hneg_notin]; simp only [ite_true]
            have hrest : ∑ x ∈ C', (if x = -simpleRoot i then -w i else c' x) • x = ∑ x ∈ C', c' x • x :=
              Finset.sum_congr rfl fun x hx => by simp [show x ≠ -simpleRoot i from fun h => hneg_notin (h ▸ hx)]
            rw [hrest, ← hc'_sum]; dsimp [w']; module
        apply hpull m
        by_cases hevm : Even m
        · simp only [hevm, ↓reduceIte]
          obtain ⟨C', hC', hcone'⟩ := (ih (J.erase i).card hlt (J.erase i) rfl).1 w' hw'_supp
          exact ⟨insert (-simpleRoot i) C', isClusterS_lift_erase χ J hiJ hC',
            hlift_cone C' (isClusterS_subset_aPosJ hC') hcone'⟩
        · simp only [hevm, ↓reduceIte]
          let u' := T_PL χ (J.erase i) false w'
          have hu'_supp : ∀ j, j ∉ J.erase i → u' j = 0 := fun j hj => by
            dsimp [u']; rw [T_PL_apply]
            have hnj : ¬ (j ∈ J.erase i ∧ χ.colour j = false) := fun h => hj h.1
            simp only [hnj, ↓reduceIte]; exact hw'_supp j hj
          obtain ⟨C₀, hC₀, hcone₀⟩ := (ih (J.erase i).card hlt (J.erase i) rfl).1 u' hu'_supp
          let C' := C₀.image (tauJ χ (J.erase i) false)
          have hC' : isClusterS' χ (J.erase i) C' := (isClusterS_image_tauJ_false χ (J.erase i)).1 hC₀
          have hcone' : inCone C' w' := by
            rw [show w' = T_PL χ (J.erase i) false u' by dsimp [u']; rw [T_PL_invol]]
            exact inCone_T_PL_image_set χ (J.erase i) false (isClusterS_subset_aPosJ hC₀) (hS_zero hC₀) hcone₀
          exact ⟨insert (-simpleRoot i) C', isClusterS'_lift_erase χ J hiJ hC',
            hlift_cone C' (isClusterS'_subset_aPosJ hC') hcone'⟩
      have hRphi_cone_S : ∀ {X Y : Finset (B →₀ ℝ)}, X ⊆ aPosJ cs J →
          (∀ a ∈ X, ∀ b ∈ X, a ≠ b → CompatJ χ J a b) → isClusterS χ J Y → inCone Y (∑ a ∈ X, a) →
          inCone (Y.image (RphiJ χ J)) (∑ a ∈ X.image (RphiJ χ J), a) := by
        intro X Y hX_sub hX_compat hY hcone0
        have hX_zero : ∀ j ∈ J, -simpleRoot j ∈ X → ∀ a ∈ X, a ≠ -simpleRoot j → a j = 0 :=
          fun j hj hneg a ha hne => compatJ_neg_simple χ J hj (hX_sub ha) (hX_compat _ hneg _ ha hne.symm)
        let X1 := X.image (tauJ χ J false)
        let Y1 := Y.image (tauJ χ J false)
        have hX1_sub : X1 ⊆ aPosJ cs J := fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact tauJ_mem_aPosJ χ J false (hX_sub ha)
        have hY1 : isClusterS' χ J Y1 := (isClusterS_image_tauJ_false χ J).1 hY
        have hsum1 : ∑ a ∈ X1, a = T_PL χ J false (∑ a ∈ X, a) := by
          rw [Finset.sum_image (fun x hx y hy hxy => tauJ_injOn χ J false (hX_sub hx) (hX_sub hy) hxy)]
          have h1 := T_PL_linear_on_set χ J false hX_sub hX_zero (c := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
          simp only [one_smul] at h1; exact h1.symm
        have hcone1 : inCone Y1 (∑ a ∈ X1, a) := by
          rw [hsum1]; exact inCone_T_PL_image_set χ J false (isClusterS_subset_aPosJ hY) (hS_zero hY) hcone0
        have hX1_zero : ∀ j ∈ J, -simpleRoot j ∈ X1 → ∀ a ∈ X1, a ≠ -simpleRoot j → a j = 0 := by
          intro j hj hneg a ha hne
          rcases Finset.mem_image.mp hneg with ⟨x, hxX, hxeq⟩
          rcases Finset.mem_image.mp ha with ⟨y, hyX, rfl⟩
          have hxy : x ≠ y := fun h => hne (by rw [← h, hxeq])
          obtain ⟨_, C, hC, hxC, hyC⟩ :=
            (CompatJ_iff_exists_isClusterS χ J (hX_sub hxX) (hX_sub hyX)).mp (hX_compat x hxX y hyX hxy)
          exact hS'_zero ((isClusterS_image_tauJ_false χ J).1 hC) j hj (hxeq ▸ Finset.mem_image_of_mem _ hxC)
            (tauJ χ J false y) (Finset.mem_image_of_mem _ hyC) hne
        have hsum2 : ∑ a ∈ X.image (RphiJ χ J), a = T_PL χ J true (∑ a ∈ X1, a) := by
          have himgX : X.image (RphiJ χ J) = X1.image (tauJ χ J true) := by rw [Finset.image_image]; rfl
          rw [himgX, Finset.sum_image (fun x hx y hy hxy => tauJ_injOn χ J true (hX1_sub hx) (hX1_sub hy) hxy)]
          have h1 := T_PL_linear_on_set χ J true hX1_sub hX1_zero (c := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
          simp only [one_smul] at h1; exact h1.symm
        have himgY : Y.image (RphiJ χ J) = Y1.image (tauJ χ J true) := by rw [Finset.image_image]; rfl
        rw [himgY, hsum2]
        exact inCone_T_PL_image_set χ J true (isClusterS'_subset_aPosJ hY1) (hS'_zero hY1) hcone1
      have hRphi_cone_iter : ∀ (m : ℕ) {X Y : Finset (B →₀ ℝ)}, X ⊆ aPosJ cs J →
          (∀ a ∈ X, ∀ b ∈ X, a ≠ b → CompatJ χ J a b) → isClusterS χ J Y → inCone Y (∑ a ∈ X, a) →
          X.image ((RphiJ χ J)^[m]) ⊆ aPosJ cs J ∧
          (∀ a ∈ X.image ((RphiJ χ J)^[m]), ∀ b ∈ X.image ((RphiJ χ J)^[m]), a ≠ b → CompatJ χ J a b) ∧
          isClusterS χ J (Y.image ((RphiJ χ J)^[m])) ∧
          inCone (Y.image ((RphiJ χ J)^[m])) (∑ a ∈ X.image ((RphiJ χ J)^[m]), a) := fun m => by
        induction m with
        | zero => intro X Y hX hXc hY hcone; simpa using ⟨hX, hXc, hY, hcone⟩
        | succ m ihm =>
          intro X Y hX hXc hY hcone
          rcases ihm hX hXc hY hcone with ⟨hXm, hXmc, hYm, hconem⟩
          rw [image_iterate_succ, image_iterate_succ]
          refine ⟨fun y hy => ?_, fun a ha b hb hab => ?_, isClusterS_image_RphiJ χ J hYm,
            hRphi_cone_S hXm hXmc hYm hconem⟩
          · rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact RphiJ_mem_aPosJ χ J (hXm ha)
          · rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
            exact RphiJ_preserves_CompatJ χ J (hXm hx) (hXm hy) (hXmc x hx y hy (fun h => hab (congrArg _ h)))
      have hface_core : ∀ (X Y : Finset (B →₀ ℝ)), X ⊆ aPosJ cs J →
          (∀ a ∈ X, ∀ b ∈ X, a ≠ b → CompatJ χ J a b) → isClusterS χ J Y → inCone Y (∑ a ∈ X, a) →
          (∀ (k : ℕ) (i : B) (hiJ : i ∈ J), -simpleRoot i ∈ Y.image ((RphiJ χ J)^[k]) →
            (X.image ((RphiJ χ J)^[k])).erase (-simpleRoot i) ⊆ (Y.image ((RphiJ χ J)^[k])).erase (-simpleRoot i) →
            X ⊆ Y) ∧
          (∀ (k : ℕ) (i : B) (hiJ : i ∈ J), -simpleRoot i ∈ X.image ((RphiJ χ J)^[k]) →
            -simpleRoot i ∈ Y.image ((RphiJ χ J)^[k]) ∧
            isClusterS χ (J.erase i) ((Y.image ((RphiJ χ J)^[k])).erase (-simpleRoot i)) ∧
            inCone ((Y.image ((RphiJ χ J)^[k])).erase (-simpleRoot i))
              (∑ a ∈ (X.image ((RphiJ χ J)^[k])).erase (-simpleRoot i), a)) := by
        intro X Y hX hXc hY hcone
        constructor
        · intro k i hiJ hneg_in_Yk hsub'
          have hXk_sub_Yk : X.image ((RphiJ χ J)^[k]) ⊆ Y.image ((RphiJ χ J)^[k]) := fun a ha => by
            by_cases ha_neg : a = -simpleRoot i
            · rwa [ha_neg]
            · exact Finset.mem_of_mem_erase (hsub' (Finset.mem_erase.mpr ⟨ha_neg, ha⟩))
          intro a haX
          rcases Finset.mem_image.mp (hXk_sub_Yk (Finset.mem_image_of_mem _ haX)) with ⟨b, hbY, hbeq⟩
          exact (RphiJ_iterate_injOn χ J k (hX haX) (isClusterS_subset_aPosJ hY hbY) hbeq.symm) ▸ hbY
        · intro k i hiJ hneg_in_Xk
          rcases hRphi_cone_iter k hX hXc hY hcone with ⟨hXk_sub, hXk_c, hYk, hconek⟩
          let Xk := X.image ((RphiJ χ J)^[k])
          let Yk := Y.image ((RphiJ χ J)^[k])
          have hz_i : (∑ a ∈ Xk, a) i = -1 := by
            rw [finsupp_finset_sum_apply, Finset.sum_eq_single (-simpleRoot i)]
            · simp [Finsupp.coe_neg, simpleRoot]
            · intro a ha hne; exact compatJ_neg_simple χ J hiJ (hXk_sub ha) (hXk_c _ hneg_in_Xk a ha (Ne.symm hne))
            · intro hno; exact (hno hneg_in_Xk).elim
          rcases hconek with ⟨c, hc_nn, hc_sum⟩
          have hYk_sub := isClusterS_subset_aPosJ hYk
          have hneg_in_Yk : -simpleRoot i ∈ Yk := by
            by_contra hnin
            have hnn_sum : 0 ≤ (∑ a ∈ Yk, c a • a) i := by
              rw [finsupp_finset_sum_apply]
              exact Finset.sum_nonneg fun a ha => by
                rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                refine mul_nonneg (hc_nn a ha) ?_
                by_contra hlt; push Not at hlt
                exact hnin (eq_neg_simple_of_coord_neg (mem_aPosJ.mp (hYk_sub ha)).1 hlt ▸ ha)
            rw [← hc_sum, hz_i] at hnn_sum; linarith
          have hc_neg : c (-simpleRoot i) = 1 := by
            have hci := congrArg (fun v : B →₀ ℝ => v i) hc_sum
            change (∑ a ∈ Xk, a) i = (∑ a ∈ Yk, c a • a) i at hci
            rw [hz_i, finsupp_finset_sum_apply, Finset.sum_eq_single (-simpleRoot i)] at hci
            · have hsi : (simpleRoot i) i = 1 := Finsupp.single_eq_same
              rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_neg, Pi.neg_apply, hsi] at hci; linarith
            · intro a ha hne
              rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hS_zero hYk i hiJ hneg_in_Yk a ha hne, mul_zero]
            · intro hno; exact (hno hneg_in_Yk).elim
          refine ⟨hneg_in_Yk, isClusterS_erase_of_neg_simple cs χ J hYk hiJ hneg_in_Yk,
            c, fun a ha => hc_nn a (Finset.mem_of_mem_erase ha), ?_⟩
          have hsum_X : ∑ a ∈ Xk, a = (-simpleRoot i) + ∑ a ∈ Xk.erase (-simpleRoot i), a :=
            (Finset.add_sum_erase Xk _ hneg_in_Xk).symm
          have hsum_Y : ∑ a ∈ Yk, c a • a =
              c (-simpleRoot i) • (-simpleRoot i) + ∑ a ∈ Yk.erase (-simpleRoot i), c a • a :=
            (Finset.add_sum_erase Yk _ hneg_in_Yk).symm
          rw [hc_neg, one_smul] at hsum_Y; rw [hsum_X, hsum_Y] at hc_sum; exact add_left_cancel hc_sum
      have hB : ∀ C₁, isClusterS χ J C₁ → ∀ A ⊆ C₁, ∀ C₂, isClusterS χ J C₂ →
          inCone C₂ (∑ a ∈ A, a) → A ⊆ C₂ := by
        intro C₁ hC₁ A hAC₁ C₂ hC₂ hcone
        by_cases hAe : A = ∅
        · subst hAe; exact Finset.empty_subset _
        · rcases Finset.nonempty_iff_ne_empty.mpr hAe with ⟨a₀, ha₀A⟩
          have hA_sub : A ⊆ aPosJ cs J := Finset.Subset.trans hAC₁ (isClusterS_subset_aPosJ hC₁)
          have hA_compat : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → CompatJ χ J a b := fun a ha b hb hab =>
            (CompatJ_iff_exists_isClusterS χ J (hA_sub ha) (hA_sub hb)).mpr
              ⟨hab, C₁, hC₁, hAC₁ ha, hAC₁ hb⟩
          obtain ⟨k, i, hiJ, hk_eq⟩ := RphiJ_orbit_hits_neg_simple χ J (hA_sub ha₀A)
          have hneg_in_Ak : -simpleRoot i ∈ A.image ((RphiJ χ J)^[k]) := by
            rw [← hk_eq]; exact Finset.mem_image_of_mem _ ha₀A
          rcases hface_core A C₂ hA_sub hA_compat hC₂ hcone with ⟨hlift, hstep⟩
          rcases hstep k i hiJ hneg_in_Ak with ⟨hneg_in_C₂k, hC₂', hcone'⟩
          have hC₁k := isClusterS_iterate_image χ J k hC₁
          have hneg_in_C₁k : -simpleRoot i ∈ C₁.image ((RphiJ χ J)^[k]) := by
            rw [← hk_eq]; exact Finset.mem_image_of_mem _ (hAC₁ ha₀A)
          have hsub_erase : (A.image ((RphiJ χ J)^[k])).erase (-simpleRoot i) ⊆
              (C₁.image ((RphiJ χ J)^[k])).erase (-simpleRoot i) :=
            Finset.erase_subset_erase _ (Finset.image_subset_image hAC₁)
          have hsub' := (ih (J.erase i).card (Finset.card_erase_lt_of_mem hiJ) (J.erase i) rfl).2.1
            ((C₁.image ((RphiJ χ J)^[k])).erase (-simpleRoot i))
            (isClusterS_erase_of_neg_simple cs χ J hC₁k hiJ hneg_in_C₁k)
            ((A.image ((RphiJ χ J)^[k])).erase (-simpleRoot i)) hsub_erase
            ((C₂.image ((RphiJ χ J)^[k])).erase (-simpleRoot i)) hC₂' hcone'
          exact hlift k i hiJ hneg_in_C₂k hsub'
      have hL2_step : ∀ {i : B}, i ∈ J → ∀ a ∈ aPosJ cs (J.erase i), ∀ b ∈ aPosJ cs (J.erase i),
          CompatJ χ J a b → CompatJ χ (J.erase i) a b := by
        intro i hiJ a ha b hb hab
        have haJ : a ∈ aPosJ cs J := by
          have ham := mem_aPosJ.mp ha
          exact mem_aPosJ.mpr ⟨ham.1, fun j hj => ham.2 j (fun h => hj (Finset.mem_of_mem_erase h))⟩
        have hbJ : b ∈ aPosJ cs J := by
          have hbm := mem_aPosJ.mp hb
          exact mem_aPosJ.mpr ⟨hbm.1, fun j hj => hbm.2 j (fun h => hj (Finset.mem_of_mem_erase h))⟩
        obtain ⟨hne, C₁, hC₁, haC₁, hbC₁⟩ := (CompatJ_iff_exists_isClusterS χ J haJ hbJ).mp hab
        have hv_supp : ∀ j, j ∉ J.erase i → (a + b) j = 0 := fun j hj => by
          rw [Finsupp.coe_add, Pi.add_apply, (mem_aPosJ.mp ha).2 j hj, (mem_aPosJ.mp hb).2 j hj, add_zero]
        obtain ⟨C', hC', hcone'⟩ :=
          (ih (J.erase i).card (Finset.card_erase_lt_of_mem hiJ) (J.erase i) rfl).1 (a + b) hv_supp
        let C₂ := insert (-simpleRoot i) C'
        have hcone₂ : inCone C₂ (∑ x ∈ ({a, b} : Finset (B →₀ ℝ)), x) := by
          rw [Finset.sum_pair hne]; exact inCone_mono (Finset.subset_insert _ _) hcone'
        have hsub : ({a, b} : Finset (B →₀ ℝ)) ⊆ C₂ :=
          hB C₁ hC₁ {a, b} (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact haC₁
            · rw [Finset.mem_singleton.mp hx']; exact hbC₁) C₂ (isClusterS_lift_erase χ J hiJ hC') hcone₂
        have ha_ne : a ≠ -simpleRoot i := fun h => by
          have hc := (mem_aPosJ.mp ha).2 i (Finset.notMem_erase i J)
          rw [h, Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at hc; linarith
        have hb_ne : b ≠ -simpleRoot i := fun h => by
          have hc := (mem_aPosJ.mp hb).2 i (Finset.notMem_erase i J)
          rw [h, Finsupp.coe_neg, Pi.neg_apply, simpleRoot, Finsupp.single_eq_same] at hc; linarith
        exact (CompatJ_iff_exists_isClusterS χ (J.erase i) ha hb).mpr ⟨hne, C', hC',
          (Finset.mem_insert.mp (hsub (Finset.mem_insert_self a {b}))).resolve_left ha_ne,
          (Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).resolve_left hb_ne⟩
      have hC : ∀ T ∈ gammaCJ χ J, ∀ C, isClusterS χ J C → inCone C (∑ a ∈ T, a) → T ⊆ C := by
        intro T hT C hC hcone
        by_cases hTe : T = ∅
        · subst hTe; exact Finset.empty_subset _
        · rcases Finset.nonempty_iff_ne_empty.mpr hTe with ⟨a₀, ha₀T⟩
          have hTm := (mem_gammaCJ_iff χ J T).mp hT
          obtain ⟨k, i, hiJ, hk_eq⟩ := RphiJ_orbit_hits_neg_simple χ J (hTm.1 ha₀T)
          have hneg_in_Tk : -simpleRoot i ∈ T.image ((RphiJ χ J)^[k]) := by
            rw [← hk_eq]; exact Finset.mem_image_of_mem _ ha₀T
          rcases hface_core T C hTm.1 hTm.2 hC hcone with ⟨hlift, hstep⟩
          rcases hstep k i hiJ hneg_in_Tk with ⟨hneg_in_Ck, hC', hcone'⟩
          rcases hRphi_cone_iter k hTm.1 hTm.2 hC hcone with ⟨hTk_sub, hTk_c, _, _⟩
          let T' := (T.image ((RphiJ χ J)^[k])).erase (-simpleRoot i)
          have hT'_mem : T' ∈ gammaCJ χ (J.erase i) := by
            rw [mem_gammaCJ_iff]
            have hT'_sub : T' ⊆ aPosJ cs (J.erase i) := fun a ha => by
              rcases Finset.mem_erase.mp ha with ⟨hne, haTk⟩
              have ham := mem_aPosJ.mp (hTk_sub haTk)
              refine mem_aPosJ.mpr ⟨ham.1, fun j hj => ?_⟩
              rw [Finset.mem_erase, not_and_or, not_not] at hj
              rcases hj with rfl | hjJ
              · exact compatJ_neg_simple χ J hiJ (hTk_sub haTk) (hTk_c _ hneg_in_Tk a haTk (Ne.symm hne))
              · exact ham.2 j hjJ
            exact ⟨hT'_sub, fun a ha b hb hab => hL2_step hiJ a (hT'_sub ha) b (hT'_sub hb)
              (hTk_c a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)⟩
          have hsub' := (ih (J.erase i).card (Finset.card_erase_lt_of_mem hiJ) (J.erase i) rfl).2.2
            T' hT'_mem ((C.image ((RphiJ χ J)^[k])).erase (-simpleRoot i)) hC' hcone'
          exact hlift k i hiJ hneg_in_Ck hsub'
      exact ⟨hA, hB, hC⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hJne; subst hJne
      refine ⟨fun v hv0 => ⟨∅, ⟨1, by rw [LJ, LF, LT]; simp [Sortable_nil], by rw [LJ, LF, LT]; simp [cl_nil]⟩,
          ⟨fun _ => 0, fun _ _ => le_rfl, by ext j; simp [hv0 j]⟩⟩,
        fun C₁ hC₁ A hAC₁ _ _ _ => by
          have hC₁e : C₁ = ∅ := Finset.subset_empty.mp (by rw [← aPosJ_empty cs]; exact isClusterS_subset_aPosJ hC₁)
          subst hC₁e; rw [Finset.subset_empty.mp hAC₁]; exact Finset.empty_subset _,
        fun T hT _ _ _ => by
          have hTe : T = ∅ := Finset.subset_empty.mp (by rw [← aPosJ_empty cs]; exact ((mem_gammaCJ_iff χ ∅ T).mp hT).1)
          rw [hTe]; exact Finset.empty_subset _⟩

end

/-! ## Fan reduction to completeness + face property -/

private lemma p0_exists (Q : CoxFactor) :
    ∃ p₀ : Q.B →₀ ℝ, (∀ i : Q.B, fm Q (simpleRoot i) p₀ = 1) ∧
      ∀ β ∈ positiveRoots Q.cs, 0 < fm Q β p₀ := by
  let Φ : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B → ℝ) :=
    { toFun := fun y i => fm Q (simpleRoot i) y
      map_add' := fun y₁ y₂ => by ext i; simp [fm, map_add]
      map_smul' := fun r y => by ext i; simp [fm, map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy0 : ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) y = 0 := fun i => congrFun hy i
    have hform : Q.M.geometricForm y y = 0 := by
      conv_lhs => arg 1; rw [fins_eq_sum_simpleRoot y]
      simp [map_sum, map_smul, hy0]
    by_contra hne
    have hpos := Glue.geometricForm_pos Q.cs y hne
    linarith
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card])).mp hΦ_inj
  obtain ⟨p₀, hp₀⟩ := hΦ_surj (fun _ => 1)
  have hp₀_i : ∀ i : Q.B, fm Q (simpleRoot i) p₀ = 1 := fun i => congrFun hp₀ i
  refine ⟨p₀, hp₀_i, fun β hβ => ?_⟩
  have hβ_ne : β ≠ 0 := root_ne_zero Q.cs hβ.1
  have hex : ∃ j : Q.B, 0 < β j := by
    by_contra hno; push Not at hno; apply hβ_ne; ext j; exact le_antisymm (hno j) (hβ.2 j)
  obtain ⟨j, hj⟩ := hex
  conv_rhs => rw [fins_eq_sum_simpleRoot β]
  simp only [fm, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · have hi := hp₀_i i; dsimp [fm] at hi; rw [hi, mul_one]; exact hβ.2 i
  · have hji := hp₀_i j; dsimp [fm] at hji; rw [hji, mul_one]; exact hj

private lemma isClusterS_mem_clusters {Q : CoxFactor} {C : Finset (Q.B →₀ ℝ)}
    (hC : isClusterS Q.chi Finset.univ C) : C ∈ clusters Q := by
  have hsub : C ⊆ aPos Q.cs := by rw [← aPosJ_univ]; exact isClusterS_subset_aPosJ hC
  refine Finset.mem_filter.mpr ⟨(mem_gammaC_iff Q.chi C).mpr ⟨hsub, ?_⟩, ?_⟩
  · intro a ha b hb hab
    rw [← CompatJ_univ_iff_Compat Q.chi (hsub ha) (hsub hb)]
    exact (CompatJ_iff_exists_isClusterS Q.chi Finset.univ (by rw [aPosJ_univ]; exact hsub ha)
      (by rw [aPosJ_univ]; exact hsub hb)).mpr ⟨hab, C, hC, ha, hb⟩
  · rcases hC with ⟨v, hv, rfl⟩
    rw [cl_card Q.cs _ v (LJ_nodup Q.chi Finset.univ) hv]
    have hcard : (LJ Q.chi Finset.univ).length = (LJ Q.chi Finset.univ).toFinset.card :=
      (List.toFinset_card_of_nodup (LJ_nodup Q.chi Finset.univ)).symm
    rw [hcard, LJ_toFinset, Finset.card_univ]

private lemma wallRoot_form_xv_ne_zero (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ clusters Q)
    {c : Q.B →₀ ℝ} (hc : c ∈ C) :
    Q.M.geometricForm (wallRoot Q C c) (xv Q.chi c) ≠ 0 := by
  intro hzero
  have hwall := wallRoot_spec Q C hC c hc
  have hLI := (F72.full_face_fix Q.cs Q.irr Q.chi C (Finset.mem_filter.mp hC).1).1
  have hcard : Fintype.card C = Module.finrank ℝ (Q.B →₀ ℝ) := by
    rw [Fintype.card_coe, (Finset.mem_filter.mp hC).2, Module.finrank_finsupp_self]
  have hspan_top : Submodule.span ℝ (xv Q.chi '' ↑C) = ⊤ := by
    have : Nonempty C := ⟨⟨c, hc⟩⟩
    have htop := hLI.span_eq_top_of_card_eq_finrank hcard
    have hrange : Set.range (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) = xv Q.chi '' ↑C := by ext v; simp
    rwa [hrange] at htop
  have hker : Submodule.span ℝ (xv Q.chi '' ↑C) ≤ (Q.M.geometricForm (wallRoot Q C c)).ker := by
    rw [Submodule.span_le]
    rintro v ⟨d, hd, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_cases hdc : d = c
    · subst hdc; exact hzero
    · exact hwall.2.1 d hd hdc
  rw [hspan_top] at hker
  have hww : Q.M.geometricForm (wallRoot Q C c) (wallRoot Q C c) = 0 := hker Submodule.mem_top
  have hne : wallRoot Q C c ≠ 0 := root_ne_zero Q.cs hwall.1.1
  have hpos := Glue.geometricForm_pos Q.cs _ hne
  linarith

private noncomputable def clusterCoord (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ))
    (c w : Q.B →₀ ℝ) : ℝ :=
  Q.M.geometricForm (wallRoot Q C c) (xv Q.chi w) /
    Q.M.geometricForm (wallRoot Q C c) (xv Q.chi c)

private lemma clusterCoord_add (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (c u v : Q.B →₀ ℝ) :
    clusterCoord Q C c (u + v) = clusterCoord Q C c u + clusterCoord Q C c v := by
  dsimp [clusterCoord]; rw [xv_add, map_add, add_div]

private lemma clusterCoord_smul (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (c : Q.B →₀ ℝ) (r : ℝ)
    (v : Q.B →₀ ℝ) :
    clusterCoord Q C c (r • v) = r * clusterCoord Q C c v := by
  dsimp [clusterCoord]; rw [xv_smul, map_smul, smul_eq_mul, mul_div_assoc]

private lemma clusterCoord_of_mem (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ clusters Q)
    {c d : Q.B →₀ ℝ} (hc : c ∈ C) (hd : d ∈ C) :
    clusterCoord Q C c d = if d = c then 1 else 0 := by
  dsimp [clusterCoord]
  by_cases h : d = c
  · subst h; simp [div_self (wallRoot_form_xv_ne_zero Q hC hc)]
  · simp only [h, ↓reduceIte]
    have hwall := (wallRoot_spec Q C hC c hc).2.1 d hd h
    dsimp [fm] at hwall; rw [hwall, zero_div]

private lemma inCone_iff_clusterCoord_nonneg (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ clusters Q)
    (w : Q.B →₀ ℝ) :
    inCone C w ↔ ∀ c ∈ C, 0 ≤ clusterCoord Q C c w := by
  have hLI := (F72.full_face_fix Q.cs Q.irr Q.chi C (Finset.mem_filter.mp hC).1).1
  have hcard : Fintype.card C = Module.finrank ℝ (Q.B →₀ ℝ) := by
    rw [Fintype.card_coe, (Finset.mem_filter.mp hC).2, Module.finrank_finsupp_self]
  have hspan_top : Submodule.span ℝ (xv Q.chi '' ↑C) = ⊤ := by
    by_cases hCne : C.Nonempty
    · have : Nonempty C := ⟨⟨hCne.choose, hCne.choose_spec⟩⟩
      have htop := hLI.span_eq_top_of_card_eq_finrank hcard
      have hrange : Set.range (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) = xv Q.chi '' ↑C := by ext v; simp
      rwa [hrange] at htop
    · rw [Finset.not_nonempty_iff_eq_empty] at hCne; subst hCne
      have hB0 : Fintype.card Q.B = 0 := by simpa using (Finset.mem_filter.mp hC).2.symm
      have : IsEmpty Q.B := Fintype.card_eq_zero_iff.mp hB0
      ext v
      simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, Submodule.mem_top,
        iff_true]
      exact Subsingleton.elim _ _
  have hxv0 : xv Q.chi 0 = 0 := by have h := xv_smul Q.chi 0 (0 : Q.B →₀ ℝ); simpa using h
  have hlin : ∀ (S : Finset (Q.B →₀ ℝ)) (c : Q.B →₀ ℝ) (f : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)),
      clusterCoord Q C c (∑ d ∈ S, f d) = ∑ d ∈ S, clusterCoord Q C c (f d) := by
    intro S c f; induction S using Finset.cons_induction with
    | empty => simp [clusterCoord, hxv0]
    | cons d S hd ih => rw [Finset.sum_cons, clusterCoord_add, ih, Finset.sum_cons]
  have hw_span : w = ∑ d ∈ C, (clusterCoord Q C d w) • d := by
    have hmem : xv Q.chi w ∈ Submodule.span ℝ ((C.image (xv Q.chi) : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ)) := by
      rw [Finset.coe_image, hspan_top]; exact Submodule.mem_top
    rcases Submodule.mem_span_finset.mp hmem with ⟨g, hg⟩
    have hinj : Set.InjOn (xv Q.chi) C := fun x _ y _ heq => (xvEquiv Q.chi).injective heq
    rw [Finset.sum_image hinj] at hg
    have hw_eq : w = ∑ d ∈ C, (g (xv Q.chi d)) • d := by
      apply (xvEquiv Q.chi).injective
      calc xv Q.chi w = ∑ d ∈ C, g (xv Q.chi d) • xv Q.chi d := hg.2.symm
        _ = ∑ d ∈ C, xv Q.chi (g (xv Q.chi d) • d) := Finset.sum_congr rfl fun d _ => (xv_smul Q.chi _ _).symm
        _ = xv Q.chi (∑ d ∈ C, g (xv Q.chi d) • d) := by
              symm; change (xvEquiv Q.chi) (∑ d ∈ C, g (xv Q.chi d) • d) = _; rw [map_sum]; rfl
    have hcoeff : ∀ c ∈ C, clusterCoord Q C c w = g (xv Q.chi c) := by
      intro c hc
      conv_lhs => rw [hw_eq]
      rw [hlin, Finset.sum_eq_single c]
      · rw [clusterCoord_smul, clusterCoord_of_mem Q hC hc hc]; simp
      · intro d hd hdc; rw [clusterCoord_smul, clusterCoord_of_mem Q hC hc hd]; simp [hdc]
      · intro hnot; exact (hnot hc).elim
    conv_lhs => rw [hw_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hcoeff d hd]
  constructor
  · rintro ⟨a, ha_nn, rfl⟩ c hc
    rw [hlin, Finset.sum_eq_single c]
    · rw [clusterCoord_smul, clusterCoord_of_mem Q hC hc hc]; simp [ha_nn c hc]
    · intro d hd hdc; rw [clusterCoord_smul, clusterCoord_of_mem Q hC hc hd]; simp [hdc]
    · intro hnot; exact (hnot hc).elim
  · intro hnn; exact ⟨fun c => clusterCoord Q C c w, hnn, hw_span⟩

lemma sel_exists_main (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) :
    ∃ C, IsSel Q T C := by
  classical
  have hcf := complete_and_face_J Q.cs Q.chi (Finset.univ : Finset Q.B).card Finset.univ rfl
  rcases p0_exists Q with ⟨p₀, hp₀⟩
  let q₀ : Q.B →₀ ℝ := (xvEquiv Q.chi).symm p₀
  let z_T : Q.B →₀ ℝ := ∑ a ∈ T, a
  have hC_seq : ∀ k : ℕ, ∃ C, isClusterS Q.chi Finset.univ C ∧
      inCone C (z_T + ((1 : ℝ) / ((k : ℝ) + 1)) • q₀) :=
    fun k => hcf.1 _ (fun j hj => (hj (Finset.mem_univ j)).elim)
  let f : ℕ → Finset (Q.B →₀ ℝ) := fun k => Classical.choose (hC_seq k)
  have hf_S : ∀ k, isClusterS Q.chi Finset.univ (f k) := fun k => (Classical.choose_spec (hC_seq k)).1
  have hf_mem : ∀ k, f k ∈ clusters Q := fun k => isClusterS_mem_clusters (hf_S k)
  have hf_cone : ∀ k, inCone (f k) (z_T + ((1 : ℝ) / ((k : ℝ) + 1)) • q₀) :=
    fun k => (Classical.choose_spec (hC_seq k)).2
  have hpig : ∃ C ∈ clusters Q, ∀ N : ℕ, ∃ k ≥ N, f k = C := by
    by_contra hnot; push Not at hnot
    let M : ℕ := (clusters Q).sup (fun C => if h : C ∈ clusters Q then Classical.choose (hnot C h) else 0)
    have hM_mem : f M ∈ clusters Q := hf_mem M
    have hM_le : Classical.choose (hnot (f M) hM_mem) ≤ M := by
      have h1 := Finset.le_sup (f := fun C => if h : C ∈ clusters Q then Classical.choose (hnot C h) else 0) hM_mem
      simpa [hM_mem] using h1
    exact (Classical.choose_spec (hnot (f M) hM_mem) M hM_le) rfl
  rcases hpig with ⟨C, hC, hC_inf⟩
  have hC_S : isClusterS Q.chi Finset.univ C := by
    rcases hC_inf 0 with ⟨k₀, _, hk₀⟩; rw [← hk₀]; exact hf_S k₀
  have hz_coord : ∀ c ∈ C, 0 ≤ clusterCoord Q C c z_T := by
    intro c hc; by_contra hlt
    have hlt' : clusterCoord Q C c z_T < 0 := lt_of_not_ge hlt
    have hpos : 0 < -clusterCoord Q C c z_T := by linarith
    rcases exists_nat_gt (|clusterCoord Q C c q₀| / (-clusterCoord Q C c z_T)) with ⟨N, hN⟩
    rcases hC_inf N with ⟨k, hkN, hfk⟩
    have hcone_k := hf_cone k
    rw [hfk, inCone_iff_clusterCoord_nonneg Q hC] at hcone_k
    have hk_c := hcone_k c hc
    rw [clusterCoord_add, clusterCoord_smul] at hk_c
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hN_le : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast le_trans hkN (Nat.le_succ k)
    have hlt2 : |clusterCoord Q C c q₀| / (-clusterCoord Q C c z_T) < (k : ℝ) + 1 := lt_of_lt_of_le hN hN_le
    have hmul : |clusterCoord Q C c q₀| < ((k : ℝ) + 1) * (-clusterCoord Q C c z_T) := (div_lt_iff₀ hpos).mp hlt2
    have hdiv : |clusterCoord Q C c q₀| / ((k : ℝ) + 1) < -clusterCoord Q C c z_T := (div_lt_iff₀' hk_pos).mpr hmul
    have habs : (1 / ((k : ℝ) + 1)) * clusterCoord Q C c q₀ ≤ |clusterCoord Q C c q₀| / ((k : ℝ) + 1) := by
      have h1 := le_abs_self (clusterCoord Q C c q₀); rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h1 hk_pos.le
    linarith
  have hz_cone : inCone C z_T := (inCone_iff_clusterCoord_nonneg Q hC z_T).mpr hz_coord
  have hT_m := (mem_gammaC_iff Q.chi T).mp hT
  have hT_J : T ∈ gammaCJ Q.chi Finset.univ := by
    rw [mem_gammaCJ_iff]
    refine ⟨by rw [aPosJ_univ]; exact hT_m.1, fun a ha b hb hab => ?_⟩
    exact (CompatJ_univ_iff_Compat Q.chi (hT_m.1 ha) (hT_m.1 hb)).mpr (hT_m.2 a ha b hb hab)
  have hTC : T ⊆ C := hcf.2.2 T hT_J C hC_S hz_cone
  rcases hC_inf 0 with ⟨k, _, hfk⟩
  have hcone_k := hf_cone k
  rw [hfk, inCone_iff_clusterCoord_nonneg Q hC] at hcone_k
  refine ⟨C, hC, hTC, fun c hc hcT => ?_⟩
  have hwall := wallRoot_spec Q C hC c hc
  have hz_zero : Q.M.geometricForm (wallRoot Q C c) (xv Q.chi z_T) = 0 := by
    have hxv_z : xv Q.chi z_T = ∑ a ∈ T, xv Q.chi a := by
      change (xvEquiv Q.chi) (∑ a ∈ T, a) = _; rw [map_sum]; rfl
    rw [hxv_z, map_sum]
    exact Finset.sum_eq_zero fun a ha => hwall.2.1 a (hTC ha) (fun h => hcT (h ▸ ha))
  have hp0_pos : 0 < Q.M.geometricForm (wallRoot Q C c) p₀ := hp₀.2 (wallRoot Q C c) hwall.1
  have hkc := hcone_k c hc
  rw [clusterCoord_add, clusterCoord_smul] at hkc
  have hcz : clusterCoord Q C c z_T = 0 := by dsimp [clusterCoord]; rw [hz_zero, zero_div]
  have hcq : clusterCoord Q C c q₀ = Q.M.geometricForm (wallRoot Q C c) p₀ /
      Q.M.geometricForm (wallRoot Q C c) (xv Q.chi c) := by
    dsimp [clusterCoord, q₀]
    change Q.M.geometricForm (wallRoot Q C c) ((xvEquiv Q.chi) ((xvEquiv Q.chi).symm p₀)) / _ = _
    rw [LinearEquiv.apply_symm_apply]
  rw [hcz, zero_add, hcq] at hkc
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hdiv_nn : 0 ≤ Q.M.geometricForm (wallRoot Q C c) p₀ /
      Q.M.geometricForm (wallRoot Q C c) (xv Q.chi c) := nonneg_of_mul_nonneg_right hkc hk_pos
  have hden_ne : Q.M.geometricForm (wallRoot Q C c) (xv Q.chi c) ≠ 0 :=
    wallRoot_form_xv_ne_zero Q hC hc
  by_contra hle
  have hle' : Q.M.geometricForm (wallRoot Q C c) (xv Q.chi c) ≤ 0 := le_of_not_gt hle
  have hlt : Q.M.geometricForm (wallRoot Q C c) (xv Q.chi c) < 0 := lt_of_le_of_ne hle' hden_ne
  have hdiv_lt : Q.M.geometricForm (wallRoot Q C c) p₀ /
      Q.M.geometricForm (wallRoot Q C c) (xv Q.chi c) < 0 := div_neg_of_pos_of_neg hp0_pos hlt
  linarith

end FanSelMain

/-- completeness of `Fan(Q)`: every face `T` of `Γ` has a
selected cluster. -/
theorem sel_exists (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) : ∃ C, IsSel Q T C := by
  exact FanSelMain.sel_exists_main Q T hT

theorem sel_spec (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) : IsSel Q T (sel Q T) :=
  Classical.epsilon_spec (sel_exists Q T hT)

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private lemma finsupp_sum_apply_fsu {ι B M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → B →₀ M) (b : B) :
    (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp

private lemma finsupp_eq_sum_simpleRoot_fsu {B : Type*} [Fintype B] (v : B →₀ ℝ) :
    v = ∑ i : B, v i • simpleRoot i := by
  classical
  calc v = v.sum Finsupp.single := (Finsupp.sum_single v).symm
    _ = ∑ i ∈ v.support, Finsupp.single i (v i) := rfl
    _ = ∑ i : B, Finsupp.single i (v i) :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          simp only [Finsupp.mem_support_iff, not_not] at hi
          simp [hi]
    _ = ∑ i : B, v i • simpleRoot i :=
        Finset.sum_congr rfl fun i _ => by simp [simpleRoot, Finsupp.smul_single]

private lemma simpleRoot_apply {B : Type*} [DecidableEq B] (i j : B) :
    simpleRoot i j = if i = j then 1 else 0 := by
  classical
  simp [simpleRoot, Finsupp.single_apply]

private lemma comm_geometricForm_zero {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    (hcomm : Commute (cs.simple i) (cs.simple j)) :
    M.geometricForm (simpleRoot i) (simpleRoot j) = 0 := by
  classical
  have h1 : cs.geometricRepresentation (cs.simple i * cs.simple j) (simpleRoot i) =
      cs.geometricRepresentation (cs.simple j * cs.simple i) (simpleRoot i) := by
    rw [hcomm.eq]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h1
  simp only [Glue.geometricRepresentation_simple_apply, geometricForm_simpleRoot_self,
    map_sub, map_smul, Glue.geometricForm_comm (simpleRoot j) (simpleRoot i)] at h1
  have hcoord := congrArg (fun f : B →₀ ℝ => f j) h1
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, simpleRoot_apply, hij, ↓reduceIte] at hcoord
  linarith

private lemma geometricForm_simpleRoot_nonpos_of_ne {B : Type*} {M : CoxeterMatrix B}
    {i j : B} (hij : i ≠ j) :
    M.geometricForm (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot]
  have hm1 : M.M i j ≠ 1 := M.off_diagonal i j hij
  by_cases hm0 : M.M i j = 0
  · simp [hm0]
  · have hm2 : 2 ≤ M.M i j := by omega
    have hm_pos : (0 : ℝ) < (M.M i j : ℝ) := by positivity
    have hle : Real.pi / (M.M i j : ℝ) ≤ Real.pi / 2 := by
      gcongr
      exact_mod_cast hm2
    have hnonneg : 0 ≤ Real.pi / (M.M i j : ℝ) := by positivity
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    linarith

private lemma prod_subset_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [DecidableEq B] (cs : CoxeterSystem M W) (S : Finset B)
    (hcomm : (S : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j))
    (v : B →₀ ℝ) :
    cs.geometricRepresentation (S.noncommProd cs.simple hcomm) v =
      v - ∑ i ∈ S, (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
  induction S using Finset.induction with
  | empty =>
    simp
  | @insert a S ha ih =>
    have hcommS : (S : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    rw [map_mul, Module.End.mul_apply, ih hcommS, Glue.geometricRepresentation_simple_apply]
    have hform : M.geometricForm (simpleRoot a)
        (v - ∑ i ∈ S, (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i) =
        M.geometricForm (simpleRoot a) v := by
      rw [map_sub, map_sum]
      have hsum0 : ∑ i ∈ S, M.geometricForm (simpleRoot a)
          ((2 * M.geometricForm (simpleRoot i) v) • simpleRoot i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        have hca : Commute (cs.simple a) (cs.simple i) :=
          hcomm (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) hne
        rw [map_smul, comm_geometricForm_zero cs hne hca, smul_eq_mul, mul_zero]
      rw [hsum0, sub_zero]
    rw [hform, Finset.sum_insert ha]
    abel

private lemma prod_subset_sq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [DecidableEq B] (cs : CoxeterSystem M W) (S : Finset B)
    (hcomm : (S : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j)) :
    (S.noncommProd cs.simple hcomm) * (S.noncommProd cs.simple hcomm) = 1 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have hcommS : (S : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have ha_comm : Commute (cs.simple a) (S.noncommProd cs.simple hcommS) := by
      refine Finset.noncommProd_commute _ _ _ _ fun i hi => ?_
      exact hcomm (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    calc (cs.simple a * S.noncommProd cs.simple hcommS) *
          (cs.simple a * S.noncommProd cs.simple hcommS)
        = (cs.simple a * cs.simple a) *
          (S.noncommProd cs.simple hcommS * S.noncommProd cs.simple hcommS) := by
            rw [mul_assoc, ← mul_assoc (S.noncommProd cs.simple hcommS) (cs.simple a),
              ← ha_comm.eq, mul_assoc (cs.simple a), ← mul_assoc (cs.simple a)]
      _ = 1 * 1 := by rw [← sq, cs.simple_sq, ih hcommS]
      _ = 1 := one_mul 1

private def flipBicolouring {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all)

private lemma bicolouring_prod_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (Finset.univ.filter fun i => χ.colour i = b).noncommProd cs.simple (fun i hi j hj _ => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact χ.comm i j (hi.trans hj.symm)) := by
  rfl

private lemma bicolouring_prod_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) :
    cs.geometricRepresentation (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
  rw [bicolouring_prod_eq]
  exact prod_subset_apply cs _ _ v

private lemma bicolouring_prod_sq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  rw [bicolouring_prod_eq]
  exact prod_subset_sq cs _ _

private lemma flipBicolouring_prod {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (flipBicolouring χ).prod b = χ.prod (!b) := by
  simp only [Bicolouring.prod, flipBicolouring]
  congr 1
  ext i
  cases χ.colour i <;> cases b <;> simp

private lemma one_sub_coxeter_inj {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Function.Injective ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
      cs.geometricRepresentation (χ.prod true * χ.prod false)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_mul, Module.End.mul_apply,
    sub_eq_zero] at hv
  let splus := cs.geometricRepresentation (χ.prod true)
  let sminus := cs.geometricRepresentation (χ.prod false)
  have hv' : (v - sminus v) + (sminus v - splus (sminus v)) = 0 := by
    rw [← hv]
    abel
  have h1 : v - sminus v = ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = false),
      (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
    dsimp [sminus]
    rw [bicolouring_prod_apply]
    abel
  have h2 : sminus v - splus (sminus v) = ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = true),
      (2 * M.geometricForm (simpleRoot i) (sminus v)) • simpleRoot i := by
    dsimp [splus]
    conv_lhs => arg 2; rw [bicolouring_prod_apply]
    abel
  have hcoord : ∀ i : B, (v - sminus v) i + (sminus v - splus (sminus v)) i = 0 := fun i => by
    have := congrArg (fun f : B →₀ ℝ => f i) hv'
    simpa using this
  have hfalse : ∀ i : B, χ.colour i = false → M.geometricForm (simpleRoot i) v = 0 := by
    intro i hi
    have hci := hcoord i
    rw [h1, h2] at hci
    simp only [finsupp_sum_apply_fsu, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, simpleRoot_apply] at hci
    have hs1 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
        2 * M.geometricForm (simpleRoot x) v * (if x = i then 1 else 0) =
        2 * M.geometricForm (simpleRoot i) v := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hni; exfalso; apply hni; simp [hi]
    have hs2 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = true),
        2 * M.geometricForm (simpleRoot x) (sminus v) * (if x = i then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxi : x ≠ i := fun h => by rw [h, hi] at hx; simp at hx
      simp [hxi]
    rw [hs1, hs2, add_zero] at hci
    linarith
  have hsminus_eq : sminus v = v := by
    have h0 : v - sminus v = 0 := by
      rw [h1]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hfalse i hi, mul_zero, zero_smul]
    exact (sub_eq_zero.mp h0).symm
  have htrue : ∀ i : B, χ.colour i = true → M.geometricForm (simpleRoot i) v = 0 := by
    intro i hi
    have hci := hcoord i
    rw [h1, h2, hsminus_eq] at hci
    simp only [finsupp_sum_apply_fsu, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, simpleRoot_apply] at hci
    have hs1 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
        2 * M.geometricForm (simpleRoot x) v * (if x = i then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxi : x ≠ i := fun h => by rw [h, hi] at hx; simp at hx
      simp [hxi]
    have hs2 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = true),
        2 * M.geometricForm (simpleRoot x) v * (if x = i then 1 else 0) =
        2 * M.geometricForm (simpleRoot i) v := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [hxi]
      · intro hni; exfalso; apply hni; simp [hi]
    rw [hs1, hs2, zero_add] at hci
    linarith
  have hall : ∀ i : B, M.geometricForm (simpleRoot i) v = 0 := fun i => by
    cases hi : χ.colour i
    · exact hfalse i hi
    · exact htrue i hi
  by_contra hv0
  have hpos := Glue.geometricForm_pos cs v hv0
  have hform0 : M.geometricForm v v = 0 := by
    conv_lhs => arg 1; rw [finsupp_eq_sum_simpleRoot_fsu v]
    simp [map_sum, map_smul, hall]
  linarith

private lemma xv_spec {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a : B →₀ ℝ) :
    xv χ a - cs.geometricRepresentation (χ.prod true * χ.prod false) (xv χ a) = a := by
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    LinearMap.id - cs.geometricRepresentation (χ.prod true * χ.prod false)
  have hinj : Function.Injective L := one_sub_coxeter_inj χ
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hinj
    · rfl
  exact Classical.epsilon_spec (hsurj a)

private lemma aPos_mem_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] {cs : CoxeterSystem M W} (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i : B, a = -simpleRoot i := by
  classical
  simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists, positiveRoots, roots, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨⟨w, i, rfl⟩, hnn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hnn⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨⟨w, i, rfl⟩, hnn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hnn⟩
    · exact Or.inr ⟨i, rfl⟩

private lemma roots_dichotomy {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    IsNonneg r ∨ IsNonneg (-r) := by
  obtain ⟨w, i, rfl⟩ := hr
  by_cases h : cs.IsRightDescent w i
  · exact Or.inr (nonneg_neg_of_isRightDescent cs w i h)
  · exact Or.inl (nonneg_of_not_isRightDescent cs (cs.length w) w le_rfl i h)

private noncomputable def sigmaMinus {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i : B, χ.colour i = true ∧ a = -simpleRoot i then a
  else cs.geometricRepresentation (χ.prod false) a

private lemma sigmaMinus_neg_simpleRoot_of_true {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i : B} (hi : χ.colour i = true) :
    sigmaMinus χ (-simpleRoot i) = -simpleRoot i := by
  unfold sigmaMinus
  split_ifs with h
  · rfl
  · exact absurd ⟨i, hi, rfl⟩ h

private lemma sigmaMinus_involutive {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    sigmaMinus χ (sigmaMinus χ a) = a := by
  classical
  by_cases h1 : ∃ i : B, χ.colour i = true ∧ a = -simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := h1
    rw [sigmaMinus_neg_simpleRoot_of_true χ hi, sigmaMinus_neg_simpleRoot_of_true χ hi]
  · conv_lhs => arg 2; rw [sigmaMinus]; simp only [h1, ↓reduceIte]
    rw [sigmaMinus]
    by_cases h2 : ∃ i : B, χ.colour i = true ∧
        cs.geometricRepresentation (χ.prod false) a = -simpleRoot i
    · simp only [h2, ↓reduceIte]
      obtain ⟨i, hi, heq⟩ := h2
      exfalso
      apply h1
      have hai : a i = -1 := by
        have hcoord := congrArg (fun f : B →₀ ℝ => f i) heq
        rw [bicolouring_prod_apply] at hcoord
        simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, simpleRoot_apply, Finsupp.coe_neg, Pi.neg_apply] at hcoord
        have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
            2 * M.geometricForm (simpleRoot x) a * (if x = i then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxi : x ≠ i := fun h => by rw [h, hi] at hx; simp at hx
          simp [hxi]
        rw [hs0, sub_zero] at hcoord
        simpa using hcoord
      rcases (aPos_mem_iff a).mp ha with ⟨_, hnn⟩ | ⟨j, rfl⟩
      · have := hnn i; linarith
      · by_cases hij : j = i
        · exact ⟨i, hi, hij ▸ rfl⟩
        · simp [simpleRoot_apply, hij] at hai
    · simp only [h2, ↓reduceIte]
      rw [← Module.End.mul_apply, ← map_mul, bicolouring_prod_sq, map_one,
        Module.End.one_apply]

private lemma bicolouring_prod_neg_simpleRoot_self {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i : B} {b : Bool} (hi : χ.colour i = b) :
    cs.geometricRepresentation (χ.prod b) (simpleRoot i) = -simpleRoot i := by
  rw [bicolouring_prod_apply]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = b),
      (2 * M.geometricForm (simpleRoot j) (simpleRoot i)) • simpleRoot j =
      (2 : ℝ) • simpleRoot i := by
    rw [Finset.sum_eq_single i]
    · rw [geometricForm_simpleRoot_self, mul_one]
    · intro j hj hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hcomm := χ.comm j i (hj.trans hi.symm)
      rw [comm_geometricForm_zero cs hji hcomm, mul_zero, zero_smul]
    · intro hni
      exfalso; apply hni; simp [hi]
  rw [hsum]
  module

private lemma sigmaMinus_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    sigmaMinus χ a ∈ aPos cs := by
  classical
  dsimp [sigmaMinus]
  split_ifs with h1
  · exact ha
  · rcases (aPos_mem_iff a).mp ha with ⟨ha_root, ha_nn⟩ | ⟨i, rfl⟩
    · have hsa_root : cs.geometricRepresentation (χ.prod false) a ∈ roots cs := by
        obtain ⟨w, l, rfl⟩ := ha_root
        exact ⟨χ.prod false * w, l, by rw [map_mul, Module.End.mul_apply]⟩
      rcases roots_dichotomy hsa_root with hnn | hneg
      · exact (aPos_mem_iff _).mpr (Or.inl ⟨hsa_root, hnn⟩)
      · have htrue0 : ∀ j : B, χ.colour j = true → a j = 0 := by
          intro j hj
          have hcoord := hneg j
          rw [Finsupp.coe_neg, Pi.neg_apply, bicolouring_prod_apply] at hcoord
          simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, simpleRoot_apply] at hcoord
          have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
              2 * M.geometricForm (simpleRoot x) a * (if x = j then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hxj : x ≠ j := fun h => by rw [h, hj] at hx; simp at hx
            simp [hxj]
          rw [hs0, sub_zero] at hcoord
          exact le_antisymm (by linarith) (ha_nn j)
        have hex_k : ∃ k : B, χ.colour k = false ∧ a = a k • simpleRoot k := by
          have ha_ne : a ≠ 0 := by
            intro h0
            obtain ⟨w, l, hwl⟩ := ha_root
            have hfm : M.geometricForm a a = 1 := by
              rw [← hwl, Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
            simp [h0] at hfm
          have hpos_k : ∃ k : B, 0 < a k := by
            by_contra hno; push Not at hno
            apply ha_ne; ext j; exact le_antisymm (hno j) (ha_nn j)
          obtain ⟨k, hk_pos⟩ := hpos_k
          have hk_col : χ.colour k = false := by
            by_contra hc
            have hct : χ.colour k = true := Bool.eq_true_of_not_eq_false hc
            linarith [htrue0 k hct]
          refine ⟨k, hk_col, ?_⟩
          have hother0 : ∀ l : B, l ≠ k → a l = 0 := by
            intro l hlk
            by_cases hl_col : χ.colour l = true
            · exact htrue0 l hl_col
            · have hl_f : χ.colour l = false := Bool.eq_false_of_not_eq_true hl_col
              by_contra hl0
              have hl_pos : 0 < a l := lt_of_le_of_ne (ha_nn l) (Ne.symm hl0)
              let r := cs.geometricRepresentation (cs.simple k) a
              have hr_root : r ∈ roots cs := by
                obtain ⟨w, m, rfl⟩ := ha_root
                exact ⟨cs.simple k * w, m, by rw [map_mul, Module.End.mul_apply]⟩
              have hform_ka : M.geometricForm (simpleRoot k) a = a k := by
                conv_lhs => arg 2; rw [finsupp_eq_sum_simpleRoot_fsu a]
                rw [map_sum]
                rw [Finset.sum_eq_single k]
                · rw [map_smul, geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
                · intro m _ hmk
                  by_cases hm_col : χ.colour m = true
                  · rw [htrue0 m hm_col, zero_smul, map_zero]
                  · have hm_f : χ.colour m = false := Bool.eq_false_of_not_eq_true hm_col
                    rw [map_smul, comm_geometricForm_zero cs hmk.symm (χ.comm k m (hk_col.trans hm_f.symm)),
                      smul_eq_mul, mul_zero]
                · intro h; exfalso; exact h (Finset.mem_univ k)
              have hrk : r k = -a k := by
                dsimp [r]
                rw [Glue.geometricRepresentation_simple_apply, hform_ka]
                simp [simpleRoot_apply]
                ring
              have hrl : r l = a l := by
                dsimp [r]
                rw [Glue.geometricRepresentation_simple_apply, hform_ka]
                simp [simpleRoot_apply, hlk.symm]
              rcases roots_dichotomy hr_root with hr_nn | hr_neg
              · linarith [hr_nn k]
              · have := hr_neg l; simp at this; linarith
          ext j
          by_cases hjk : j = k
          · subst hjk; simp [simpleRoot_apply]
          · simp [simpleRoot_apply, Ne.symm hjk, hother0 j hjk]
        obtain ⟨k, hk_col, ha_eq⟩ := hex_k
        have hfm : M.geometricForm a a = 1 := by
          obtain ⟨w, l, rfl⟩ := ha_root
          rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
        rw [ha_eq] at hfm
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
          geometricForm_simpleRoot_self, mul_one] at hfm
        have hak1 : a k = 1 := by nlinarith [ha_nn k]
        have ha_sk : a = simpleRoot k := by rw [ha_eq, hak1, one_smul]
        rw [ha_sk, bicolouring_prod_neg_simpleRoot_self χ hk_col]
        exact (aPos_mem_iff _).mpr (Or.inr ⟨k, rfl⟩)
    · have hi_f : χ.colour i = false := by
        by_contra hc
        exact h1 ⟨i, Bool.eq_true_of_not_eq_false hc, rfl⟩
      rw [map_neg, bicolouring_prod_neg_simpleRoot_self χ hi_f, neg_neg]
      exact (aPos_mem_iff _).mpr (Or.inl ⟨⟨1, i, by simp⟩, isNonneg_single i⟩)

private lemma Rphi_eq_sigma {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a = sigmaMinus (flipBicolouring χ) (sigmaMinus χ a) := by
  classical
  have hflip_t : ∀ i, (flipBicolouring χ).colour i = true ↔ χ.colour i = false := by
    intro i; simp [flipBicolouring]
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := h1
    have hR : Rphi χ (simpleRoot i) = -simpleRoot i := by
      dsimp [Rphi]
      simp only [show ∃ i_1, χ.colour i_1 = false ∧ simpleRoot i = simpleRoot i_1 from ⟨i, hi, rfl⟩,
        ↓reduceIte]
    have hns : ¬ ∃ j, χ.colour j = true ∧ simpleRoot i = -simpleRoot j := by
      rintro ⟨j, _, heq⟩
      have := congrArg (fun f : B →₀ ℝ => f i) heq
      simp only [simpleRoot_apply, ↓reduceIte, Finsupp.coe_neg, Pi.neg_apply] at this
      split_ifs at this <;> linarith
    rw [hR]
    conv_rhs => arg 2; rw [sigmaMinus]; simp only [hns, ↓reduceIte, bicolouring_prod_neg_simpleRoot_self χ hi]
    exact (sigmaMinus_neg_simpleRoot_of_true (flipBicolouring χ) ((hflip_t i).mpr hi)).symm
  · by_cases h2 : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := h2
      have hR : Rphi χ (-simpleRoot i) = simpleRoot i := by
        dsimp [Rphi]
        simp only [h1, ↓reduceIte,
          show ∃ i_1, χ.colour i_1 = true ∧ -simpleRoot i = -simpleRoot i_1 from ⟨i, hi, rfl⟩]
        module
      have hnf : ¬ ∃ j, (flipBicolouring χ).colour j = true ∧ -simpleRoot i = -simpleRoot j := by
        rintro ⟨j, hj, heq⟩
        have hji : i = j := by
          by_contra hne
          have := congrArg (fun f : B →₀ ℝ => f i) heq
          simp [simpleRoot_apply, Ne.symm hne] at this
        rw [← hji, hflip_t, hi] at hj
        simp at hj
      rw [hR, sigmaMinus_neg_simpleRoot_of_true χ hi]
      rw [sigmaMinus]
      simp only [hnf, ↓reduceIte, flipBicolouring_prod, Bool.not_false,
        map_neg, bicolouring_prod_neg_simpleRoot_self χ hi, neg_neg]
    · have hR : Rphi χ a = cs.geometricRepresentation (χ.prod true * χ.prod false) a := by
        dsimp [Rphi]
        simp only [h1, h2, ↓reduceIte]
      have hnf : ¬ ∃ j, (flipBicolouring χ).colour j = true ∧
          cs.geometricRepresentation (χ.prod false) a = -simpleRoot j := by
        rintro ⟨j, hj, heq⟩
        have hjf : χ.colour j = false := (hflip_t j).mp hj
        have ha_eq : a = simpleRoot j := by
          calc a = cs.geometricRepresentation (χ.prod false * χ.prod false) a := by
                rw [bicolouring_prod_sq, map_one, Module.End.one_apply]
            _ = cs.geometricRepresentation (χ.prod false) (-simpleRoot j) := by
                rw [map_mul, Module.End.mul_apply, heq]
            _ = simpleRoot j := by
                rw [map_neg, bicolouring_prod_neg_simpleRoot_self χ hjf, neg_neg]
        exact h1 ⟨j, hjf, ha_eq⟩
      rw [hR]
      conv_rhs => arg 2; rw [sigmaMinus]; simp only [h2, ↓reduceIte]
      rw [sigmaMinus]
      simp only [hnf, ↓reduceIte, flipBicolouring_prod, Bool.not_false, map_mul, Module.End.mul_apply]

private lemma sigmaMinus_eq_flip {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    flipBicolouring (flipBicolouring χ) = χ := by
  cases χ; simp [flipBicolouring]

private lemma Rphi_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a ∈ aPos cs := by
  rw [Rphi_eq_sigma χ ha]
  exact sigmaMinus_mem_aPos _ (sigmaMinus_mem_aPos _ ha)

private lemma Rphi_iter_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (Rphi χ)^[k] a ∈ aPos cs := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Rphi_mem_aPos χ ih

private lemma Rphi_injOn_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Set.InjOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) := by
  intro a ha b hb hab
  rw [Finset.mem_coe] at ha hb
  rw [Rphi_eq_sigma χ ha, Rphi_eq_sigma χ hb] at hab
  have h1 := congrArg (sigmaMinus (flipBicolouring χ)) hab
  rw [sigmaMinus_involutive _ (sigmaMinus_mem_aPos χ ha),
    sigmaMinus_involutive _ (sigmaMinus_mem_aPos χ hb)] at h1
  have h2 := congrArg (sigmaMinus χ) h1
  rwa [sigmaMinus_involutive χ ha, sigmaMinus_involutive χ hb] at h2

private lemma Rphi_iter_injOn_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    Set.InjOn (Rphi χ)^[k] (aPos cs : Set (B →₀ ℝ)) := by
  induction k with
  | zero => intro a _ b _ h; exact h
  | succ k ih =>
    intro a ha b hb h
    simp only [Function.iterate_succ_apply'] at h
    exact ih ha hb (Rphi_injOn_aPos χ (Rphi_iter_mem_aPos χ k ha) (Rphi_iter_mem_aPos χ k hb) h)

private lemma Rphi_periodic {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    ∃ m : ℕ, 0 < m ∧ (Rphi χ)^[m] a = a ∧ (Rphi χ)^[m] b = b := by
  let f : ℕ → (B →₀ ℝ) × (B →₀ ℝ) := fun k => ((Rphi χ)^[k] a, (Rphi χ)^[k] b)
  have hmem : ∀ k, f k ∈ ((aPos cs) ×ˢ (aPos cs) : Finset _) := fun k =>
    Finset.mem_product.mpr ⟨Rphi_iter_mem_aPos χ k ha, Rphi_iter_mem_aPos χ k hb⟩
  obtain ⟨k₁, k₂, hlt, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (⟨f k, hmem k⟩ : ((aPos cs) ×ˢ (aPos cs))))
  have hpair : f k₁ = f k₂ := congrArg Subtype.val heq
  clear heq
  have go : ∀ k1 k2, k1 < k2 → f k1 = f k2 →
      ∃ m : ℕ, 0 < m ∧ (Rphi χ)^[m] a = a ∧ (Rphi χ)^[m] b = b := by
    intro k1 k2 hkl hpair
    refine ⟨k2 - k1, Nat.sub_pos_of_lt hkl, ?_, ?_⟩
    · have h1 := congrArg Prod.fst hpair
      dsimp [f] at h1
      have hadd : k2 = k1 + (k2 - k1) := (Nat.add_sub_of_le hkl.le).symm
      rw [hadd, Function.iterate_add_apply] at h1
      exact Rphi_iter_injOn_aPos χ k1 (Rphi_iter_mem_aPos χ (k2 - k1) ha) ha h1.symm
    · have h2 := congrArg Prod.snd hpair
      dsimp [f] at h2
      have hadd : k2 = k1 + (k2 - k1) := (Nat.add_sub_of_le hkl.le).symm
      rw [hadd, Function.iterate_add_apply] at h2
      exact Rphi_iter_injOn_aPos χ k1 (Rphi_iter_mem_aPos χ (k2 - k1) hb) hb h2.symm
  rcases Nat.lt_or_gt_of_ne hlt with hkl | hkl
  · exact go k₁ k₂ hkl hpair
  · exact go k₂ k₁ hkl hpair.symm

private lemma Rphi_flip_sigmaMinus {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (Rphi (flipBicolouring χ))^[k] (sigmaMinus χ a) = sigmaMinus χ ((Rphi χ)^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hmem : (Rphi χ)^[k] a ∈ aPos cs := Rphi_iter_mem_aPos χ k ha
    rw [Rphi_eq_sigma (flipBicolouring χ) (sigmaMinus_mem_aPos χ hmem), sigmaMinus_eq_flip,
      Rphi_eq_sigma χ hmem]

private lemma sigmaMinus_coord_of_colour_true {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i : B} (hi : χ.colour i = true) (v : B →₀ ℝ) :
    (sigmaMinus χ v) i = v i := by
  dsimp [sigmaMinus]
  split_ifs
  · rfl
  · rw [bicolouring_prod_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, simpleRoot_apply]
    have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = false),
        2 * M.geometricForm (simpleRoot x) v * (if x = i then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxi : x ≠ i := fun h => by rw [h, hi] at hx; simp at hx
      simp [hxi]
    rw [hs0, sub_zero]

private lemma compat_sigmaMinus {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ a b → Compat (flipBicolouring χ) (sigmaMinus χ a) (sigmaMinus χ b) := by
  rintro ⟨k, i, hka, hkb⟩
  have hk_pos : ∃ k' : ℕ, 0 < k' ∧ (Rphi χ)^[k'] a = -simpleRoot i ∧ ((Rphi χ)^[k'] b) i = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨m, hm, hma, hmb⟩ := Rphi_periodic χ ha hb
      exact ⟨m, hm, by rw [hma]; exact hka, by rw [hmb]; exact hkb⟩
    · exact ⟨k, hk, hka, hkb⟩
  obtain ⟨k', hk', hk'a, hk'b⟩ := hk_pos
  by_cases hi : χ.colour i = true
  · refine ⟨k', i, ?_, ?_⟩
    · rw [Rphi_flip_sigmaMinus χ k' ha, hk'a]
      exact sigmaMinus_neg_simpleRoot_of_true χ hi
    · rw [Rphi_flip_sigmaMinus χ k' hb, sigmaMinus_coord_of_colour_true χ hi, hk'b]
  · have hif : χ.colour i = false := Bool.eq_false_of_not_eq_true hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
    have hma_mem : (Rphi χ)^[m] a ∈ aPos cs := Rphi_iter_mem_aPos χ m ha
    have hmb_mem : (Rphi χ)^[m] b ∈ aPos cs := Rphi_iter_mem_aPos χ m hb
    have hstep_a : sigmaMinus (flipBicolouring χ) (sigmaMinus χ ((Rphi χ)^[m] a)) = -simpleRoot i := by
      rw [← Rphi_eq_sigma χ hma_mem, ← Function.iterate_succ_apply' (Rphi χ) m a]
      exact hk'a
    have hflip_i : (flipBicolouring χ).colour i = true := by simp [flipBicolouring, hif]
    have hsigma_a : sigmaMinus χ ((Rphi χ)^[m] a) = -simpleRoot i := by
      have hinv := congrArg (sigmaMinus (flipBicolouring χ)) hstep_a
      rw [sigmaMinus_involutive _ (sigmaMinus_mem_aPos χ hma_mem)] at hinv
      rw [hinv, sigmaMinus_neg_simpleRoot_of_true (flipBicolouring χ) hflip_i]
    refine ⟨m, i, ?_, ?_⟩
    · rw [Rphi_flip_sigmaMinus χ m ha, hsigma_a]
    · rw [Rphi_flip_sigmaMinus χ m hb]
      have hstep_b : sigmaMinus (flipBicolouring χ) (sigmaMinus χ ((Rphi χ)^[m] b)) =
          (Rphi χ)^[m + 1] b := by
        rw [← Rphi_eq_sigma χ hmb_mem, ← Function.iterate_succ_apply' (Rphi χ) m b]
      have hcoord : (sigmaMinus (flipBicolouring χ) (sigmaMinus χ ((Rphi χ)^[m] b))) i =
          (sigmaMinus χ ((Rphi χ)^[m] b)) i :=
        sigmaMinus_coord_of_colour_true (flipBicolouring χ) hflip_i _
      rw [hstep_b] at hcoord
      rw [← hcoord, hk'b]

/-! ### Stage 3a: Perron-Frobenius eigenvector & chamber uniqueness -/

private lemma coxeterMatrix_ne_zero (Q : CoxFactor) {i j : Q.B} (hij : i ≠ j) :
    Q.M.M i j ≠ 0 := by
  intro h0
  let z : Q.B →₀ ℝ := simpleRoot i + simpleRoot j
  have hz_ne : z ≠ 0 := by
    intro h
    have hcoord := congrArg (fun f : Q.B →₀ ℝ => f i) h
    simp [z, simpleRoot_apply, Ne.symm hij] at hcoord
  have hpos := Glue.geometricForm_pos Q.cs z hz_ne
  have hj0 : Q.M.M j i = 0 := by rw [Q.M.symmetric]; exact h0
  have hform : Q.M.geometricForm z z = 0 := by
    dsimp [z]
    simp only [map_add, LinearMap.add_apply, geometricForm_simpleRoot_self,
      Glue.geometricForm_simpleRoot_simpleRoot, h0, hj0, Nat.cast_zero, div_zero, Real.cos_zero]
    ring
  linarith

private noncomputable def adjMat (Q : CoxFactor) (i j : Q.B) : ℝ :=
  if i = j then 0 else -2 * Q.M.geometricForm (simpleRoot i) (simpleRoot j)

private lemma adjMat_symm (Q : CoxFactor) (i j : Q.B) : adjMat Q i j = adjMat Q j i := by
  dsimp [adjMat]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, Glue.geometricForm_comm]

private lemma adjMat_nonneg (Q : CoxFactor) (i j : Q.B) : 0 ≤ adjMat Q i j := by
  dsimp [adjMat]
  split_ifs with h
  · exact le_rfl
  · have := geometricForm_simpleRoot_nonpos_of_ne (M := Q.M) h
    linarith

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : ι, f i x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i).add ih

private lemma coxeterGraph_adj_iff_adjMat_pos (Q : CoxFactor) (i j : Q.B) :
    (coxeterGraph Q.M).Adj i j ↔ 0 < adjMat Q i j := by
  by_cases hij : i = j
  · subst hij
    simp [adjMat]
  · have hadj : (coxeterGraph Q.M).Adj i j ↔ Q.M.M i j ≠ 2 := by
      dsimp [coxeterGraph, SimpleGraph.fromRel]
      simp [hij, Q.M.symmetric]
    rw [hadj]
    dsimp [adjMat]
    simp only [hij, ↓reduceIte, Glue.geometricForm_simpleRoot_simpleRoot]
    have hm1 : Q.M.M i j ≠ 1 := Q.M.off_diagonal i j hij
    have hm0 : Q.M.M i j ≠ 0 := coxeterMatrix_ne_zero Q hij
    constructor
    · intro hm2
      have hm3 : 3 ≤ Q.M.M i j := by omega
      have hpos : (0 : ℝ) < Real.pi / (Q.M.M i j : ℝ) := by positivity
      have hlt : Real.pi / (Q.M.M i j : ℝ) < Real.pi / 2 := by
        have : (2 : ℝ) < (Q.M.M i j : ℝ) := by exact_mod_cast (by omega : 2 < Q.M.M i j)
        exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two this
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
    · intro hpos hm2
      rw [hm2, Nat.cast_two, Real.cos_pi_div_two] at hpos
      linarith

private lemma perron_frobenius (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B) :
    ∃ (v : Q.B → ℝ) (lam : ℝ),
      (∀ i, 0 < v i) ∧ (∑ i : Q.B, v i ^ 2 = 1) ∧ 0 < lam ∧ lam < 2 ∧
      ∀ i : Q.B, ∑ j : Q.B, adjMat Q i j * v j = lam * v i := by
  classical
  let Qform : (Q.B → ℝ) → ℝ := fun w => ∑ i : Q.B, ∑ j : Q.B, adjMat Q i j * w i * w j
  let S : Set (Q.B → ℝ) := {w : Q.B → ℝ | ∑ i : Q.B, w i ^ 2 = 1}
  have hS_closed : IsClosed S := by
    refine isClosed_singleton.preimage ?_
    exact continuous_sum_univ (fun i (w : Q.B → ℝ) => w i ^ 2) fun i => (continuous_apply i).pow 2
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : Q.B => Set.Icc (-1 : ℝ) 1 := by
    intro w hw i _
    have hsq : w i ^ 2 ≤ 1 := by
      calc w i ^ 2 ≤ ∑ j : Q.B, w j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
        _ = 1 := hw
    have habs : |w i| ≤ 1 := by nlinarith [sq_abs (w i), abs_nonneg (w i)]
    exact abs_le.mp habs
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨i_init⟩ := Q.irr.1
  let w_init : Q.B → ℝ := fun i => if i = i_init then 1 else 0
  have hw_init : w_init ∈ S := by
    change ∑ i : Q.B, w_init i ^ 2 = 1
    rw [Finset.sum_eq_single i_init]
    · simp [w_init]
    · intro i _ hi; simp [w_init, hi]
    · intro h; exfalso; exact h (Finset.mem_univ i_init)
  have hS_ne : S.Nonempty := ⟨w_init, hw_init⟩
  have hQ_cont : Continuous Qform := by
    refine continuous_sum_univ _ fun i => continuous_sum_univ _ fun j => ?_
    exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  obtain ⟨w, hwS, hwMax⟩ := hS_compact.exists_isMaxOn hS_ne hQ_cont.continuousOn
  let v : Q.B → ℝ := fun i => |w i|
  have hv_nn : ∀ i, 0 ≤ v i := fun i => abs_nonneg (w i)
  have hvS : v ∈ S := by
    change ∑ i : Q.B, |w i| ^ 2 = 1
    simp only [sq_abs]
    exact hwS
  have hv_ge_w : Qform w ≤ Qform v := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hmul : w i * w j ≤ |w i| * |w j| := by
      calc w i * w j ≤ |w i * w j| := le_abs_self _
        _ = |w i| * |w j| := abs_mul _ _
    have ha := adjMat_nonneg Q i j
    nlinarith
  have hvMax : ∀ u ∈ S, Qform u ≤ Qform v := fun u hu => le_trans (hwMax hu) hv_ge_w
  let Av : Q.B → ℝ := fun i => ∑ j : Q.B, adjMat Q i j * v j
  let lam : ℝ := Qform v
  have hsymm_form : ∀ f g : Q.B → ℝ,
      ∑ i : Q.B, f i * (∑ j : Q.B, adjMat Q i j * g j) =
      ∑ i : Q.B, g i * (∑ j : Q.B, adjMat Q i j * f j) := by
    intro f g
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [adjMat_symm]
    ring
  have hQ_inner : ∀ f : Q.B → ℝ, Qform f = ∑ i : Q.B, f i * (∑ j : Q.B, adjMat Q i j * f j) := by
    intro f
    dsimp [Qform]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hv_Av : ∑ i : Q.B, v i * Av i = lam := (hQ_inner v).symm
  let r : Q.B → ℝ := fun i => Av i - lam * v i
  have hvr : ∑ i : Q.B, v i * r i = 0 := by
    calc ∑ i : Q.B, v i * r i = ∑ i : Q.B, (v i * Av i - lam * v i ^ 2) :=
          Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
      _ = (∑ i : Q.B, v i * Av i) - lam * (∑ i : Q.B, v i ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = lam - lam * 1 := by rw [hv_Av, hvS]
      _ = 0 := by ring
  let R2 : ℝ := ∑ i : Q.B, r i ^ 2
  have hr_Av : ∑ i : Q.B, r i * Av i = R2 := by
    calc ∑ i : Q.B, r i * Av i = ∑ i : Q.B, (r i ^ 2 + lam * (v i * r i)) :=
          Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
      _ = R2 + lam * (∑ i : Q.B, v i * r i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = R2 := by rw [hvr, mul_zero, add_zero]
  have hR2_zero : R2 = 0 := by
    by_contra hR2_ne
    have hR2_nonneg : 0 ≤ R2 := Finset.sum_nonneg fun i _ => sq_nonneg (r i)
    have hR2_pos : 0 < R2 := lt_of_le_of_ne hR2_nonneg (Ne.symm hR2_ne)
    let Qr := Qform r
    let t : ℝ := R2 / (|Qr - lam * R2| + 1)
    have ht_pos : 0 < t := by positivity
    let D2 : ℝ := 1 + t ^ 2 * R2
    have hD2_pos : 0 < D2 := by positivity
    let D : ℝ := Real.sqrt D2
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2_pos
    have hD_sq : D ^ 2 = D2 := Real.sq_sqrt hD2_pos.le
    let u : Q.B → ℝ := fun i => (v i + t * r i) / D
    have hnorm : ∑ i : Q.B, (v i + t * r i) ^ 2 = D2 := by
      have hexp : ∀ i : Q.B, (v i + t * r i) ^ 2 =
          v i ^ 2 + 2 * t * (v i * r i) + t ^ 2 * r i ^ 2 := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hvS, hvr, mul_zero, add_zero]
    have huS : u ∈ S := by
      change ∑ i : Q.B, ((v i + t * r i) / D) ^ 2 = 1
      calc ∑ i : Q.B, ((v i + t * r i) / D) ^ 2
          = (∑ i : Q.B, (v i + t * r i) ^ 2) / D ^ 2 := by
            simp_rw [div_pow, ← Finset.sum_div]
        _ = D2 / D2 := by rw [hnorm, hD_sq]
        _ = 1 := div_self hD2_pos.ne'
    have hQ_vtr : Qform (fun i => v i + t * r i) = lam + 2 * t * R2 + t ^ 2 * Qr := by
      have hexp : ∀ i, (v i + t * r i) * (∑ j : Q.B, adjMat Q i j * (v j + t * r j)) =
          v i * Av i + t * (r i * Av i + v i * (∑ j : Q.B, adjMat Q i j * r j)) +
          t ^ 2 * (r i * (∑ j : Q.B, adjMat Q i j * r j)) := by
        intro i
        have hs : ∑ j : Q.B, adjMat Q i j * (v j + t * r j) =
            Av i + t * ∑ j : Q.B, adjMat Q i j * r j := by
          have hterm : ∀ j : Q.B, adjMat Q i j * (v j + t * r j) =
              adjMat Q i j * v j + t * (adjMat Q i j * r j) := fun j => by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        rw [hs]
        ring
      rw [hQ_inner]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcross : ∑ i : Q.B, v i * (∑ j : Q.B, adjMat Q i j * r j) = R2 := by
        rw [hsymm_form]; exact hr_Av
      rw [hv_Av, hQ_inner r |>.symm]
      have hsum_cross : ∑ i : Q.B, (r i * Av i + v i * (∑ j : Q.B, adjMat Q i j * r j)) = 2 * R2 := by
        rw [Finset.sum_add_distrib, hr_Av, hcross]; ring
      rw [hsum_cross]
      dsimp [Qr]
      ring
    have hQu : Qform u = Qform (fun i => v i + t * r i) / D2 := by
      rw [hQ_inner u, hQ_inner (fun i => v i + t * r i), Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u]
      rw [← hD_sq]
      field_simp [hD_pos.ne']
    have hbound : -R2 < t * (Qr - lam * R2) := by
      have h1 : t * |Qr - lam * R2| < R2 := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < |Qr - lam * R2| + 1)]
        nlinarith [abs_nonneg (Qr - lam * R2)]
      have h2 := neg_abs_le (Qr - lam * R2)
      nlinarith
    have hstrict : lam * D2 < Qform (fun i => v i + t * r i) := by
      rw [hQ_vtr]
      dsimp [D2]
      nlinarith
    have hQu_gt : lam < Qform u := by
      rw [hQu, lt_div_iff₀ hD2_pos]
      exact hstrict
    exact absurd (hvMax u huS) (not_le.mpr hQu_gt)
  have hAv_eq : ∀ i : Q.B, Av i = lam * v i := by
    intro i
    have hri_sq : r i ^ 2 = 0 := by
      have hle : r i ^ 2 ≤ R2 := Finset.single_le_sum (fun j _ => sq_nonneg (r j)) (Finset.mem_univ i)
      rw [hR2_zero] at hle
      exact le_antisymm hle (sq_nonneg (r i))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hri_sq)
  have hcard1 : 1 < Fintype.card Q.B := by omega
  obtain ⟨i0, i1, hi01⟩ := Fintype.one_lt_card_iff.mp hcard1
  have hex_adj : ∃ j0 : Q.B, (coxeterGraph Q.M).Adj i0 j0 := by
    obtain ⟨p⟩ := Q.irr.2 i0 i1
    cases p with
    | nil => exact absurd rfl hi01
    | @cons _ b _ h _ => exact ⟨b, h⟩
  obtain ⟨j0, hadj0⟩ := hex_adj
  have hij0 : i0 ≠ j0 := hadj0.ne
  have hA_pos0 : 0 < adjMat Q i0 j0 := (coxeterGraph_adj_iff_adjMat_pos Q i0 j0).mp hadj0
  let w_test : Q.B → ℝ := fun i => if i = i0 ∨ i = j0 then 1 / Real.sqrt 2 else 0
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hw_test_S : w_test ∈ S := by
    change ∑ i : Q.B, w_test i ^ 2 = 1
    have hsum : ∑ i : Q.B, w_test i ^ 2 =
        w_test i0 ^ 2 + w_test j0 ^ 2 +
        ∑ i ∈ (Finset.univ.erase i0).erase j0, w_test i ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hj_in : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij0.symm, Finset.mem_univ j0⟩
      rw [← Finset.add_sum_erase _ _ hj_in]
      ring
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase j0, w_test i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_erase] at hi
      simp [w_test, hi.1, hi.2.1]
    rw [hsum, hrest, add_zero]
    simp [w_test]
    norm_num
  have hQ_test : Qform w_test = adjMat Q i0 j0 := by
    have hsplit : ∀ f : Q.B → ℝ,
        ∑ i : Q.B, f i = f i0 + f j0 + ∑ i ∈ (Finset.univ.erase i0).erase j0, f i := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hj_in : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij0.symm, Finset.mem_univ j0⟩
      rw [← Finset.add_sum_erase _ _ hj_in]
      ring
    dsimp [Qform]
    simp_rw [hsplit (fun i => ∑ j : Q.B, adjMat Q i j * w_test i * w_test j)]
    have hinner : ∀ i : Q.B,
        (i = i0 ∨ i = j0) →
        (∑ j : Q.B, adjMat Q i j * w_test i * w_test j) =
        adjMat Q i i0 * w_test i * w_test i0 + adjMat Q i j0 * w_test i * w_test j0 := by
      intro i _
      rw [hsplit (fun j => adjMat Q i j * w_test i * w_test j)]
      have hz : ∑ j ∈ (Finset.univ.erase i0).erase j0, adjMat Q i j * w_test i * w_test j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_erase] at hj
        simp [w_test, hj.1, hj.2.1]
      rw [hz, add_zero]
    have houter0 : ∑ i ∈ (Finset.univ.erase i0).erase j0,
        (∑ j : Q.B, adjMat Q i j * w_test i * w_test j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
      simp only [Finset.mem_erase] at hi
      simp [w_test, hi.1, hi.2.1]
    rw [hinner i0 (Or.inl rfl), hinner j0 (Or.inr rfl), houter0, add_zero]
    have hself0 : adjMat Q i0 i0 = 0 := by simp [adjMat]
    have hself1 : adjMat Q j0 j0 = 0 := by simp [adjMat]
    have hwt0 : w_test i0 = 1 / Real.sqrt 2 := by simp [w_test]
    have hwt1 : w_test j0 = 1 / Real.sqrt 2 := by simp [w_test]
    rw [hself0, hself1, hwt0, hwt1, adjMat_symm Q j0 i0]
    calc 0 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
          adjMat Q i0 j0 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
          (adjMat Q i0 j0 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
          0 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2))
        = 2 * adjMat Q i0 j0 * ((1 / Real.sqrt 2) ^ 2) := by ring
      _ = adjMat Q i0 j0 := by rw [hsq2]; ring
  have hlam_pos : 0 < lam := lt_of_lt_of_le hA_pos0 (hQ_test ▸ hvMax w_test hw_test_S)
  have hex_vpos : ∃ k0 : Q.B, 0 < v k0 := by
    by_contra hno
    push Not at hno
    have hv0 : ∀ i : Q.B, v i = 0 := fun i => le_antisymm (hno i) (hv_nn i)
    have hzero : ∑ i : Q.B, v i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hv0 i]
    have hvS' : ∑ i : Q.B, v i ^ 2 = 1 := hvS
    linarith
  obtain ⟨k0, hk0_pos⟩ := hex_vpos
  have hv_pos : ∀ i : Q.B, 0 < v i := by
    have hv_step : ∀ {a b : Q.B}, (coxeterGraph Q.M).Adj a b → 0 < v b → 0 < v a := by
      intro a b hadj hb
      have hab : 0 < adjMat Q a b := (coxeterGraph_adj_iff_adjMat_pos Q a b).mp hadj
      have hterm : adjMat Q a b * v b ≤ ∑ j : Q.B, adjMat Q a j * v j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (adjMat_nonneg Q a j) (hv_nn j)) (Finset.mem_univ b)
      have hpos_prod : 0 < adjMat Q a b * v b := mul_pos hab hb
      have hlam_va : 0 < lam * v a := by
        calc 0 < adjMat Q a b * v b := hpos_prod
          _ ≤ Av a := hterm
          _ = lam * v a := hAv_eq a
      exact (mul_pos_iff_of_pos_left hlam_pos).mp hlam_va
    have hv_walk : ∀ {x y : Q.B}, (coxeterGraph Q.M).Walk x y → 0 < v y → 0 < v x := by
      intro x y p hy
      induction p with
      | nil => exact hy
      | cons hadj _ ih => exact hv_step hadj (ih hy)
    intro i
    obtain ⟨p⟩ := Q.irr.2 i k0
    exact hv_walk p hk0_pos
  have hlam_lt2 : lam < 2 := by
    let vRoot : Q.B →₀ ℝ := ∑ i : Q.B, v i • simpleRoot i
    have hvRoot_ne : vRoot ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun f : Q.B →₀ ℝ => f k0) h0
      simp only [vRoot, finsupp_sum_apply_fsu, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        simpleRoot_apply, Finsupp.coe_zero, Pi.zero_apply] at hcoord
      have hsum : ∑ i : Q.B, v i * (if i = k0 then 1 else 0) = v k0 := by
        rw [Finset.sum_eq_single k0]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exfalso; exact h (Finset.mem_univ k0)
      rw [hsum] at hcoord
      linarith
    have hform_pos := Glue.geometricForm_pos Q.cs vRoot hvRoot_ne
    have hform_eq : Q.M.geometricForm vRoot vRoot = 1 - lam / 2 := by
      dsimp [vRoot]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hsplit : ∀ i : Q.B,
          v i * (∑ j : Q.B, v j * Q.M.geometricForm (simpleRoot j) (simpleRoot i)) =
          v i ^ 2 - (1 / 2 : ℝ) * (v i * ∑ j : Q.B, adjMat Q i j * v j) := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum]
        have hdiag : ∀ j : Q.B,
            v i * (v j * Q.M.geometricForm (simpleRoot j) (simpleRoot i)) =
            (if i = j then v i ^ 2 else 0) - (1 / 2 : ℝ) * (v i * (adjMat Q i j * v j)) := by
          intro j
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, geometricForm_simpleRoot_self, adjMat, mul_zero, zero_mul, sub_zero]
            ring
          · rw [Glue.geometricForm_comm (simpleRoot j) (simpleRoot i)]
            simp only [hij, ↓reduceIte, adjMat]
            ring
        simp_rw [hdiag, Finset.sum_sub_distrib]
        have hsum_diag : ∑ j : Q.B, (if i = j then v i ^ 2 else 0) = v i ^ 2 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exfalso; exact h (Finset.mem_univ i)
        rw [hsum_diag, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ i : Q.B, v i ^ 2) - 1 / 2 * (∑ i : Q.B, v i * Av i) = 1 - lam / 2
      rw [hvS, hv_Av]
      ring
    linarith
  exact ⟨v, lam, hv_pos, hvS, hlam_pos, hlam_lt2, hAv_eq⟩

private lemma chambers_unique (Q : CoxFactor) {x : Q.B →₀ ℝ}
    (hx : ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) x)
    {w : Q.G} (hw : Q.cs.geometricRepresentation w x = x) : w = 1 := by
  by_contra hw1
  have hwinv1 : w⁻¹ ≠ 1 := inv_ne_one.mpr hw1
  obtain ⟨i, hdi⟩ := Q.cs.exists_rightDescent_of_ne_one hwinv1
  let γ := -Q.cs.geometricRepresentation w⁻¹ (simpleRoot i)
  have hγ_nn : IsNonneg γ := nonneg_neg_of_isRightDescent Q.cs w⁻¹ i hdi
  have hγ_form : Q.M.geometricForm γ γ = 1 := by
    simp only [γ, map_neg, LinearMap.neg_apply, neg_neg,
      Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0] at hγ_form
    simp at hγ_form
  have hγ_pos_coord : ∃ j : Q.B, 0 < γ j := by
    by_contra hno
    push Not at hno
    apply hγ_ne
    ext j
    exact le_antisymm (hno j) (hγ_nn j)
  have hγ_x_pos : 0 < Q.M.geometricForm γ x := by
    conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu γ]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hγ_nn j) (hx j).le) ?_
    obtain ⟨j, hj⟩ := hγ_pos_coord
    exact ⟨j, Finset.mem_univ j, mul_pos hj (hx j)⟩
  have hcontra : Q.M.geometricForm (simpleRoot i) x = -Q.M.geometricForm γ x := by
    have h1 := F59.BaseApi.bh_form_sigma_right Q.cs w (simpleRoot i) x
    rw [hw] at h1
    dsimp [γ]
    rw [map_neg, LinearMap.neg_apply, ← h1]
    ring
  linarith [hx i]

/-! ### Stage 3b: 2D Coxeter plane, dihedral order `m_0`, and longest element `w_0` -/

private lemma cos_lt_one_of_pos_of_lt_two_pi {x : ℝ} (h0 : 0 < x) (h2pi : x < 2 * Real.pi) :
    Real.cos x < 1 := by
  have h1 : 0 < x / 2 := by linarith
  have h2 : x / 2 < Real.pi := by linarith
  have hsin : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have hx : x = x / 2 + x / 2 := by ring
    conv_lhs => rw [hx, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  nlinarith [sq_pos_of_pos hsin]

private lemma cos_add_nat_two_pi (x : ℝ) (k : ℕ) :
    Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]
    linarith

private lemma sin_add_nat_two_pi (x : ℝ) (k : ℕ) :
    Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, Real.sin_add, Real.cos_two_pi, Real.sin_two_pi]
    linarith

private lemma exists_nat_mul_two_pi_of_cos_eq_one {ψ : ℝ} (hpos : 0 < ψ) (hcos : Real.cos ψ = 1) :
    ∃ k : ℕ, 0 < k ∧ ψ = (k : ℝ) * (2 * Real.pi) := by
  let q : ℕ := Nat.floor (ψ / (2 * Real.pi))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hq_le : (q : ℝ) ≤ ψ / (2 * Real.pi) := Nat.floor_le (div_nonneg hpos.le h2pi_pos.le)
  have hq_lt : ψ / (2 * Real.pi) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  let r : ℝ := ψ - (q : ℝ) * (2 * Real.pi)
  have hr_nn : 0 ≤ r := by
    have := (le_div_iff₀ h2pi_pos).mp hq_le
    dsimp [r]; linarith
  have hr_lt : r < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp hq_lt
    dsimp [r]; linarith
  have hcos_r : Real.cos r = 1 := by
    have hψ : ψ = r + (q : ℝ) * (2 * Real.pi) := by dsimp [r]; ring
    rw [hψ, cos_add_nat_two_pi] at hcos
    exact hcos
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr_ne)
    linarith [cos_lt_one_of_pos_of_lt_two_pi hr_pos hr_lt]
  have hψ_eq : ψ = (q : ℝ) * (2 * Real.pi) := by dsimp [r] at hr0; linarith
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq0 : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq_eq0, Nat.cast_zero, zero_mul] at hψ_eq
    linarith
  exact ⟨q, hq_pos, hψ_eq⟩

private lemma exists_mul_mod_eq_one_of_coprime {k m : ℕ} (hm : 3 ≤ m) (hcop : Nat.Coprime k m) :
    ∃ a q : ℕ, a * k = m * q + 1 := by
  classical
  let S := Finset.range m
  let f : ℕ → ℕ := fun x => (x * k) % m
  have himg_sub : S.image f ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_range] at hx hy
    have go : ∀ a b : ℕ, a < m → b < m → a ≤ b → (a * k) % m = (b * k) % m → a = b := by
      intro a b ha hb hab heq
      have hmod : (b - a) * k % m = 0 := by
        have hm1 : (a * k) % m = (b * k) % m := heq
        have hd : m ∣ (b * k - a * k) := by
          exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right k hab)).mp hm1
        rw [← Nat.sub_mul] at hd
        exact Nat.mod_eq_zero_of_dvd hd
      have hdvd : m ∣ (b - a) * k := Nat.dvd_of_mod_eq_zero hmod
      have hdvd' : m ∣ (b - a) := hcop.symm.dvd_of_dvd_mul_right hdvd
      have hlt : b - a < m := by omega
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
      omega
    rcases le_total x y with hle | hle
    · exact go x y hx hy hle hxy
    · exact (go y x hy hx hle hxy.symm).symm
  have hcard_eq : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  have himg_eq : S.image f = S := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
  have h1_mem : 1 ∈ S.image f := himg_eq.symm ▸ Finset.mem_range.mpr (by omega)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1_mem
  refine ⟨a, (a * k) / m, ?_⟩
  have hdm := Nat.div_add_mod (a * k) m
  dsimp [f] at ha
  omega

private lemma coxPlane_basis (Q : CoxFactor) (v : Q.B → ℝ) (lam : ℝ)
    (_hv_pos : ∀ i : Q.B, 0 < v i) (hvS : ∑ i : Q.B, v i ^ 2 = 1)
    (hlam_pos : 0 < lam) (hlam_lt2 : lam < 2)
    (hAv_eq : ∀ i : Q.B, ∑ j : Q.B, adjMat Q i j * v j = lam * v i) :
    ∃ (e1 e2 : Q.B →₀ ℝ) (θ : ℝ) (i_plus : Q.B),
      Q.chi.colour i_plus = true ∧
      0 < θ ∧ θ < Real.pi / 2 ∧
      Q.M.geometricForm e1 e1 = 1 ∧
      Q.M.geometricForm e2 e2 = 1 ∧
      Q.M.geometricForm e1 e2 = 0 ∧
      (∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod true) (Real.cos φ • e1 + Real.sin φ • e2) =
        Real.cos (θ - φ) • e1 + Real.sin (θ - φ) • e2) ∧
      (∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod false) (Real.cos φ • e1 + Real.sin φ • e2) =
        Real.cos (-θ - φ) • e1 + Real.sin (-θ - φ) • e2) ∧
      (∀ i : Q.B, ∀ φ : ℝ,
        (Q.chi.colour i = true →
          Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
            Real.sqrt 2 * v i * Real.sin (θ / 2 - φ)) ∧
        (Q.chi.colour i = false →
          Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
            Real.sqrt 2 * v i * Real.sin (θ / 2 + φ))) := by
  classical
  let Splus := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = true)
  let Sminus := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = false)
  let uplus : Q.B →₀ ℝ := ∑ i ∈ Splus, v i • simpleRoot i
  let uminus : Q.B →₀ ℝ := ∑ j ∈ Sminus, v j • simpleRoot j
  have hcol_disj : ∀ i j : Q.B, Q.chi.colour i = Q.chi.colour j → i ≠ j →
      Q.M.geometricForm (simpleRoot i) (simpleRoot j) = 0 :=
    fun i j hc hij => comm_geometricForm_zero Q.cs hij (Q.chi.comm i j hc)
  have huplus_dot : ∀ i : Q.B, Q.chi.colour i = true →
      Q.M.geometricForm (simpleRoot i) uplus = v i := by
    intro i hi
    dsimp [uplus]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
    · intro j hj hji
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [map_smul, hcol_disj i j (hi.trans hj.symm) hji.symm, smul_eq_mul, mul_zero]
    · intro hni
      exfalso; apply hni; simp [Splus, hi]
  have huminus_dot : ∀ j : Q.B, Q.chi.colour j = false →
      Q.M.geometricForm (simpleRoot j) uminus = v j := by
    intro j hj
    dsimp [uminus]
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
    · intro k hk hkj
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [map_smul, hcol_disj j k (hj.trans hk.symm) hkj.symm, smul_eq_mul, mul_zero]
    · intro hnj
      exfalso; apply hnj; simp [Sminus, hj]
  have huplus_uminus_i : ∀ i : Q.B, Q.chi.colour i = true →
      Q.M.geometricForm (simpleRoot i) uminus = -(1 / 2 : ℝ) * lam * v i := by
    intro i hi
    dsimp [uminus]
    rw [map_sum]
    have hsplit : ∑ j ∈ Sminus, Q.M.geometricForm (simpleRoot i) (v j • simpleRoot j) =
        -(1 / 2 : ℝ) * ∑ j : Q.B, adjMat Q i j * v j := by
      have hterm : ∀ j : Q.B, -(1 / 2 : ℝ) * (adjMat Q i j * v j) =
          if Q.chi.colour j = false then Q.M.geometricForm (simpleRoot i) (v j • simpleRoot j) else 0 := by
        intro j
        by_cases hj : Q.chi.colour j = false
        · simp only [hj, ↓reduceIte, map_smul, smul_eq_mul]
          have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; simp at hj
          simp [adjMat, hij]
          ring
        · have hj_t : Q.chi.colour j = true := Bool.eq_true_of_not_eq_false hj
          simp only [hj]
          by_cases hij : i = j
          · subst hij; simp [adjMat]
          · simp [adjMat, hij, hcol_disj i j (hi.trans hj_t.symm) hij]
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
    rw [hsplit, hAv_eq i]
    ring
  have huminus_uplus_j : ∀ j : Q.B, Q.chi.colour j = false →
      Q.M.geometricForm (simpleRoot j) uplus = -(1 / 2 : ℝ) * lam * v j := by
    intro j hj
    dsimp [uplus]
    rw [map_sum]
    have hsplit : ∑ i ∈ Splus, Q.M.geometricForm (simpleRoot j) (v i • simpleRoot i) =
        -(1 / 2 : ℝ) * ∑ i : Q.B, adjMat Q j i * v i := by
      have hterm : ∀ i : Q.B, -(1 / 2 : ℝ) * (adjMat Q j i * v i) =
          if Q.chi.colour i = true then Q.M.geometricForm (simpleRoot j) (v i • simpleRoot i) else 0 := by
        intro i
        by_cases hi : Q.chi.colour i = true
        · simp only [hi, ↓reduceIte, map_smul, smul_eq_mul]
          have hji : j ≠ i := fun h => by subst h; rw [hj] at hi; simp at hi
          simp [adjMat, hji]
          ring
        · have hi_f : Q.chi.colour i = false := Bool.eq_false_of_not_eq_true hi
          simp only [hi]
          by_cases hji : j = i
          · subst hji; simp [adjMat]
          · simp [adjMat, hji, hcol_disj j i (hj.trans hi_f.symm) hji]
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
    rw [hsplit, hAv_eq j]
    ring
  have hcross1 : Q.M.geometricForm uplus uminus = -(1 / 2 : ℝ) * lam * ∑ i ∈ Splus, v i ^ 2 := by
    dsimp [uplus]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcongr : ∑ i ∈ Splus, v i * Q.M.geometricForm (simpleRoot i) uminus =
        ∑ i ∈ Splus, -(1 / 2 : ℝ) * lam * v i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [huplus_uminus_i i hi]
      ring
    rw [hcongr, ← Finset.mul_sum]
  have hcross2 : Q.M.geometricForm uminus uplus = -(1 / 2 : ℝ) * lam * ∑ j ∈ Sminus, v j ^ 2 := by
    dsimp [uminus]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcongr : ∑ j ∈ Sminus, v j * Q.M.geometricForm (simpleRoot j) uplus =
        ∑ j ∈ Sminus, -(1 / 2 : ℝ) * lam * v j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [huminus_uplus_j j hj]
      ring
    rw [hcongr, ← Finset.mul_sum]
  have hsum_pm_eq : ∑ i ∈ Splus, v i ^ 2 = ∑ j ∈ Sminus, v j ^ 2 := by
    have hcomm := Glue.geometricForm_comm (M := Q.M) uplus uminus
    rw [hcross1, hcross2] at hcomm
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    nlinarith
  have hsum_split : (∑ i ∈ Splus, v i ^ 2) + (∑ j ∈ Sminus, v j ^ 2) = 1 := by
    have hdisj : Disjoint Splus Sminus := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Splus, Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rw [hi1] at hi2; simp at hi2
    have hunion : Splus ∪ Sminus = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Splus, Sminus, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases Q.chi.colour i <;> simp
    rw [← Finset.sum_union hdisj, hunion]
    exact hvS
  have hnorm_p : ∑ i ∈ Splus, v i ^ 2 = (1 / 2 : ℝ) := by linarith
  have hnorm_m : ∑ j ∈ Sminus, v j ^ 2 = (1 / 2 : ℝ) := by linarith
  have hSplus_ne : Splus.Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty.mp hno, Finset.sum_empty] at hnorm_p
    linarith
  have hfu_pp : Q.M.geometricForm uplus uplus = 1 / 2 := by
    conv_lhs => arg 1; dsimp [uplus]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcongr : ∑ i ∈ Splus, v i * Q.M.geometricForm (simpleRoot i) uplus = ∑ i ∈ Splus, v i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [huplus_dot i hi]; ring
    rw [hcongr, hnorm_p]
  have hfu_mm : Q.M.geometricForm uminus uminus = 1 / 2 := by
    conv_lhs => arg 1; dsimp [uminus]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcongr : ∑ j ∈ Sminus, v j * Q.M.geometricForm (simpleRoot j) uminus = ∑ j ∈ Sminus, v j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [huminus_dot j hj]; ring
    rw [hcongr, hnorm_m]
  have hfu_pm : Q.M.geometricForm uplus uminus = -lam / 4 := by
    rw [hcross1, hnorm_p]; ring
  have hfu_mp : Q.M.geometricForm uminus uplus = -lam / 4 := by
    rw [Glue.geometricForm_comm, hfu_pm]
  let splus := Q.cs.geometricRepresentation (Q.chi.prod true)
  let sminus := Q.cs.geometricRepresentation (Q.chi.prod false)
  have hsplus_p : splus uplus = -uplus := by
    dsimp [splus]
    rw [bicolouring_prod_apply]
    have hsum : ∑ i ∈ Splus, (2 * Q.M.geometricForm (simpleRoot i) uplus) • simpleRoot i = (2 : ℝ) • uplus := by
      dsimp [uplus]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [huplus_dot i hi, smul_smul]
    change uplus - ∑ i ∈ Splus, (2 * Q.M.geometricForm (simpleRoot i) uplus) • simpleRoot i = -uplus
    rw [hsum]; module
  have hsminus_m : sminus uminus = -uminus := by
    dsimp [sminus]
    rw [bicolouring_prod_apply]
    have hsum : ∑ j ∈ Sminus, (2 * Q.M.geometricForm (simpleRoot j) uminus) • simpleRoot j = (2 : ℝ) • uminus := by
      dsimp [uminus]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [huminus_dot j hj, smul_smul]
    change uminus - ∑ j ∈ Sminus, (2 * Q.M.geometricForm (simpleRoot j) uminus) • simpleRoot j = -uminus
    rw [hsum]; module
  have hsplus_m : splus uminus = uminus + lam • uplus := by
    dsimp [splus]
    rw [bicolouring_prod_apply]
    have hsum : ∑ i ∈ Splus, (2 * Q.M.geometricForm (simpleRoot i) uminus) • simpleRoot i = -lam • uplus := by
      dsimp [uplus]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [huplus_uminus_i i hi, smul_smul]
      congr 1; ring
    change uminus - ∑ i ∈ Splus, (2 * Q.M.geometricForm (simpleRoot i) uminus) • simpleRoot i = uminus + lam • uplus
    rw [hsum]; module
  have hsminus_p : sminus uplus = uplus + lam • uminus := by
    dsimp [sminus]
    rw [bicolouring_prod_apply]
    have hsum : ∑ j ∈ Sminus, (2 * Q.M.geometricForm (simpleRoot j) uplus) • simpleRoot j = -lam • uminus := by
      dsimp [uminus]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [huminus_uplus_j j hj, smul_smul]
      congr 1; ring
    change uplus - ∑ j ∈ Sminus, (2 * Q.M.geometricForm (simpleRoot j) uplus) • simpleRoot j = uplus + lam • uminus
    rw [hsum]; module
  let θ : ℝ := Real.arccos (lam / 2)
  have hcos_θ : Real.cos θ = lam / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hθ_pos : 0 < θ := by
    by_contra hle
    have h0 : θ = 0 := le_antisymm (not_lt.mp hle) hθ_nn
    rw [h0, Real.cos_zero] at hcos_θ
    linarith
  have hθ_lt : θ < Real.pi / 2 := by
    by_contra hle
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ_le_pi (not_lt.mp hle)
    rw [Real.cos_pi_div_two, hcos_θ] at h1
    linarith
  have hsin_h_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_h_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h : θ = θ / 2 + θ / 2 := by ring
    conv_lhs => rw [h]
    rw [Real.sin_add]; ring
  have hsin_h_sq : 2 * Real.sin (θ / 2) ^ 2 = 1 - lam / 2 := by
    have h : θ = θ / 2 + θ / 2 := by ring
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [h]
      rw [Real.cos_add]
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith
  have hcos_h_sq : 2 * Real.cos (θ / 2) ^ 2 = 1 + lam / 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  let d1 : ℝ := Real.sqrt 2 * Real.sin (θ / 2)
  let d2 : ℝ := Real.sqrt 2 * Real.cos (θ / 2)
  have hd1_pos : 0 < d1 := by positivity
  have hd2_pos : 0 < d2 := by positivity
  have hd1_sq : d1 ^ 2 = 1 - lam / 2 := by
    dsimp [d1]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  have hd2_sq : d2 ^ 2 = 1 + lam / 2 := by
    dsimp [d2]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  let e1 : Q.B →₀ ℝ := (1 / d1) • (uplus + uminus)
  let e2 : Q.B →₀ ℝ := (1 / d2) • (uminus - uplus)
  have he1_norm : Q.M.geometricForm e1 e1 = 1 := by
    dsimp [e1]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply]
    rw [hfu_pp, hfu_pm, hfu_mp, hfu_mm]
    have hmul : 1 / d1 * (1 / d1 * (1 / 2 + -lam / 4) + 1 / d1 * (-lam / 4 + 1 / 2)) = (1 - lam / 2) / d1 ^ 2 := by ring
    rw [hmul, hd1_sq, div_self (by linarith)]
  have he2_norm : Q.M.geometricForm e2 e2 = 1 := by
    dsimp [e2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply]
    rw [hfu_pp, hfu_pm, hfu_mp, hfu_mm]
    have hmul : 1 / d2 * (1 / d2 * (1 / 2 - -lam / 4) - 1 / d2 * (-lam / 4 - 1 / 2)) = (1 + lam / 2) / d2 ^ 2 := by ring
    rw [hmul, hd2_sq, div_self (by linarith)]
  have he12_ortho : Q.M.geometricForm e1 e2 = 0 := by
    dsimp [e1, e2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply,
      map_sub]
    rw [hfu_pp, hfu_pm, hfu_mp, hfu_mm]; ring
  have he21_ortho : Q.M.geometricForm e2 e1 = 0 := by
    rw [Glue.geometricForm_comm, he12_ortho]
  have hsplus_e1 : splus e1 = Real.cos θ • e1 + Real.sin θ • e2 := by
    have hupm : uplus + uminus = d1 • e1 := by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hd1_pos.ne', one_smul]
    have hump : uminus - uplus = d2 • e2 := by dsimp [e2]; rw [smul_smul, mul_one_div_cancel hd2_pos.ne', one_smul]
    have h1 : splus (uplus + uminus) = (lam / 2) • (uplus + uminus) + (1 - lam / 2) • (uminus - uplus) := by
      rw [map_add, hsplus_p, hsplus_m]; module
    have hsin_rel : (1 - lam / 2) * d2 = Real.sin θ * d1 := by
      have hsq : 1 - lam / 2 = 2 * Real.sin (θ / 2) ^ 2 := by linarith
      rw [hsq, hsin_θ]
      dsimp [d1, d2]; ring
    have h2 : d1 • splus e1 = d1 • (Real.cos θ • e1 + Real.sin θ • e2) := by
      calc d1 • splus e1 = splus (d1 • e1) := (map_smul splus d1 e1).symm
        _ = splus (uplus + uminus) := by rw [hupm]
        _ = (lam / 2) • (d1 • e1) + (1 - lam / 2) • (d2 • e2) := by rw [h1, hupm, hump]
        _ = (Real.cos θ * d1) • e1 + (Real.sin θ * d1) • e2 := by
            rw [smul_smul (lam / 2) d1 e1, smul_smul (1 - lam / 2) d2 e2, hcos_θ, hsin_rel]
        _ = d1 • (Real.cos θ • e1 + Real.sin θ • e2) := by
            rw [smul_add, smul_smul d1 (Real.cos θ) e1, smul_smul d1 (Real.sin θ) e2,
              mul_comm d1 (Real.cos θ), mul_comm d1 (Real.sin θ)]
    calc splus e1 = (1 / d1) • (d1 • splus e1) := by rw [smul_smul (1 / d1) d1 (splus e1), one_div_mul_cancel hd1_pos.ne', one_smul]
      _ = (1 / d1) • (d1 • (Real.cos θ • e1 + Real.sin θ • e2)) := congrArg ((1 / d1) • ·) h2
      _ = Real.cos θ • e1 + Real.sin θ • e2 := by rw [smul_smul (1 / d1) d1 _, one_div_mul_cancel hd1_pos.ne', one_smul]
  have hsplus_e2 : splus e2 = Real.sin θ • e1 - Real.cos θ • e2 := by
    have hupm : uplus + uminus = d1 • e1 := by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hd1_pos.ne', one_smul]
    have hump : uminus - uplus = d2 • e2 := by dsimp [e2]; rw [smul_smul, mul_one_div_cancel hd2_pos.ne', one_smul]
    have h1 : splus (uminus - uplus) = (1 + lam / 2) • (uplus + uminus) - (lam / 2) • (uminus - uplus) := by
      rw [map_sub, hsplus_p, hsplus_m]; module
    have hsin_rel : (1 + lam / 2) * d1 = Real.sin θ * d2 := by
      have hsq : 1 + lam / 2 = 2 * Real.cos (θ / 2) ^ 2 := by linarith
      rw [hsq, hsin_θ]
      dsimp [d1, d2]; ring
    have h2 : d2 • splus e2 = d2 • (Real.sin θ • e1 - Real.cos θ • e2) := by
      calc d2 • splus e2 = splus (d2 • e2) := (map_smul splus d2 e2).symm
        _ = splus (uminus - uplus) := by rw [hump]
        _ = (1 + lam / 2) • (d1 • e1) - (lam / 2) • (d2 • e2) := by rw [h1, hupm, hump]
        _ = (Real.sin θ * d2) • e1 - (Real.cos θ * d2) • e2 := by
            rw [smul_smul (1 + lam / 2) d1 e1, smul_smul (lam / 2) d2 e2, hcos_θ, hsin_rel]
        _ = d2 • (Real.sin θ • e1 - Real.cos θ • e2) := by
            rw [smul_sub, smul_smul d2 (Real.sin θ) e1, smul_smul d2 (Real.cos θ) e2,
              mul_comm d2 (Real.sin θ), mul_comm d2 (Real.cos θ)]
    calc splus e2 = (1 / d2) • (d2 • splus e2) := by rw [smul_smul (1 / d2) d2 (splus e2), one_div_mul_cancel hd2_pos.ne', one_smul]
      _ = (1 / d2) • (d2 • (Real.sin θ • e1 - Real.cos θ • e2)) := congrArg ((1 / d2) • ·) h2
      _ = Real.sin θ • e1 - Real.cos θ • e2 := by rw [smul_smul (1 / d2) d2 _, one_div_mul_cancel hd2_pos.ne', one_smul]
  have hsminus_e1 : sminus e1 = Real.cos θ • e1 - Real.sin θ • e2 := by
    have hupm : uplus + uminus = d1 • e1 := by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hd1_pos.ne', one_smul]
    have hump : uminus - uplus = d2 • e2 := by dsimp [e2]; rw [smul_smul, mul_one_div_cancel hd2_pos.ne', one_smul]
    have h1 : sminus (uplus + uminus) = (lam / 2) • (uplus + uminus) - (1 - lam / 2) • (uminus - uplus) := by
      rw [map_add, hsminus_p, hsminus_m]; module
    have hsin_rel : (1 - lam / 2) * d2 = Real.sin θ * d1 := by
      have hsq : 1 - lam / 2 = 2 * Real.sin (θ / 2) ^ 2 := by linarith
      rw [hsq, hsin_θ]
      dsimp [d1, d2]; ring
    have h2 : d1 • sminus e1 = d1 • (Real.cos θ • e1 - Real.sin θ • e2) := by
      calc d1 • sminus e1 = sminus (d1 • e1) := (map_smul sminus d1 e1).symm
        _ = sminus (uplus + uminus) := by rw [hupm]
        _ = (lam / 2) • (d1 • e1) - (1 - lam / 2) • (d2 • e2) := by rw [h1, hupm, hump]
        _ = (Real.cos θ * d1) • e1 - (Real.sin θ * d1) • e2 := by
            rw [smul_smul (lam / 2) d1 e1, smul_smul (1 - lam / 2) d2 e2, hcos_θ, hsin_rel]
        _ = d1 • (Real.cos θ • e1 - Real.sin θ • e2) := by
            rw [smul_sub, smul_smul d1 (Real.cos θ) e1, smul_smul d1 (Real.sin θ) e2,
              mul_comm d1 (Real.cos θ), mul_comm d1 (Real.sin θ)]
    calc sminus e1 = (1 / d1) • (d1 • sminus e1) := by rw [smul_smul (1 / d1) d1 (sminus e1), one_div_mul_cancel hd1_pos.ne', one_smul]
      _ = (1 / d1) • (d1 • (Real.cos θ • e1 - Real.sin θ • e2)) := congrArg ((1 / d1) • ·) h2
      _ = Real.cos θ • e1 - Real.sin θ • e2 := by rw [smul_smul (1 / d1) d1 _, one_div_mul_cancel hd1_pos.ne', one_smul]
  have hsminus_e2 : sminus e2 = -Real.sin θ • e1 - Real.cos θ • e2 := by
    have hupm : uplus + uminus = d1 • e1 := by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hd1_pos.ne', one_smul]
    have hump : uminus - uplus = d2 • e2 := by dsimp [e2]; rw [smul_smul, mul_one_div_cancel hd2_pos.ne', one_smul]
    have h1 : sminus (uminus - uplus) = -(1 + lam / 2) • (uplus + uminus) - (lam / 2) • (uminus - uplus) := by
      rw [map_sub, hsminus_p, hsminus_m]; module
    have hsin_rel : (1 + lam / 2) * d1 = Real.sin θ * d2 := by
      have hsq : 1 + lam / 2 = 2 * Real.cos (θ / 2) ^ 2 := by linarith
      rw [hsq, hsin_θ]
      dsimp [d1, d2]; ring
    have h2 : d2 • sminus e2 = d2 • (-Real.sin θ • e1 - Real.cos θ • e2) := by
      calc d2 • sminus e2 = sminus (d2 • e2) := (map_smul sminus d2 e2).symm
        _ = sminus (uminus - uplus) := by rw [hump]
        _ = -(1 + lam / 2) • (d1 • e1) - (lam / 2) • (d2 • e2) := by rw [h1, hupm, hump]
        _ = -(Real.sin θ * d2) • e1 - (Real.cos θ * d2) • e2 := by
            rw [smul_smul (-(1 + lam / 2)) d1 e1, smul_smul (lam / 2) d2 e2, hcos_θ,
              show -(1 + lam / 2) * d1 = -((1 + lam / 2) * d1) by ring, hsin_rel]
        _ = d2 • (-Real.sin θ • e1 - Real.cos θ • e2) := by
            rw [smul_sub, smul_smul d2 (-Real.sin θ) e1, smul_smul d2 (Real.cos θ) e2]; module
    calc sminus e2 = (1 / d2) • (d2 • sminus e2) := by rw [smul_smul (1 / d2) d2 (sminus e2), one_div_mul_cancel hd2_pos.ne', one_smul]
      _ = (1 / d2) • (d2 • (-Real.sin θ • e1 - Real.cos θ • e2)) := congrArg ((1 / d2) • ·) h2
      _ = -Real.sin θ • e1 - Real.cos θ • e2 := by rw [smul_smul (1 / d2) d2 _, one_div_mul_cancel hd2_pos.ne', one_smul]
  let rotVec : ℝ → (Q.B →₀ ℝ) := fun φ => Real.cos φ • e1 + Real.sin φ • e2
  let cG : Q.G := Q.chi.prod true * Q.chi.prod false
  have hsplus_rot : ∀ φ : ℝ, splus (rotVec φ) = rotVec (θ - φ) := by
    intro φ
    dsimp [rotVec]
    rw [map_add, map_smul splus (Real.cos φ) e1, map_smul splus (Real.sin φ) e2,
      hsplus_e1, hsplus_e2, Real.cos_sub, Real.sin_sub]
    module
  have hsminus_rot : ∀ φ : ℝ, sminus (rotVec φ) = rotVec (-θ - φ) := by
    intro φ
    dsimp [rotVec]
    rw [map_add, map_smul sminus (Real.cos φ) e1, map_smul sminus (Real.sin φ) e2,
      hsminus_e1, hsminus_e2]
    have h1 : Real.cos (-θ - φ) = Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ := by
      rw [sub_eq_add_neg, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]; ring
    have h2 : Real.sin (-θ - φ) = -Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ := by
      rw [sub_eq_add_neg, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]; ring
    rw [h1, h2]
    module
  have hc_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation cG (rotVec φ) = rotVec (φ + 2 * θ) := by
    intro φ
    dsimp [cG]
    rw [map_mul, Module.End.mul_apply]
    change splus (sminus (rotVec φ)) = rotVec (φ + 2 * θ)
    rw [hsminus_rot, hsplus_rot]
    congr 1; ring
  have hc_pow_rot : ∀ (n : ℕ) (φ : ℝ),
      Q.cs.geometricRepresentation (cG ^ n) (rotVec φ) = rotVec (φ + (n : ℝ) * (2 * θ)) := by
    intro n φ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hc_rot]
      congr 1; push_cast; ring
  have he1_rot : rotVec 0 = e1 := by simp [rotVec]
  have hroot_rot : ∀ i : Q.B, ∀ φ : ℝ,
      (Q.chi.colour i = true → Q.M.geometricForm (simpleRoot i) (rotVec φ) =
        Real.sqrt 2 * v i * Real.sin (θ / 2 - φ)) ∧
      (Q.chi.colour i = false → Q.M.geometricForm (simpleRoot i) (rotVec φ) =
        Real.sqrt 2 * v i * Real.sin (θ / 2 + φ)) := by
    intro i φ
    have hrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    have hroot_calc : ∀ s vi : ℝ, s ≠ 0 →
        (1 / (Real.sqrt 2 * s)) * (2 * s ^ 2 * vi) = Real.sqrt 2 * vi * s := by
      intro s vi hs
      calc (1 / (Real.sqrt 2 * s)) * (2 * s ^ 2 * vi)
          = (Real.sqrt 2 * vi * s) * ((Real.sqrt 2 * s) / (Real.sqrt 2 * s)) := by
              conv_lhs => rhs; lhs; lhs; rw [← hsq2]
              ring
        _ = Real.sqrt 2 * vi * s := by rw [div_self (mul_ne_zero hrt2_ne hs), mul_one]
    have hfe1_p : Q.chi.colour i = true → Q.M.geometricForm (simpleRoot i) e1 = Real.sqrt 2 * v i * Real.sin (θ / 2) := by
      intro hi
      dsimp [e1, d1]
      rw [map_smul, map_add, huplus_dot i hi, huplus_uminus_i i hi, smul_eq_mul,
        show v i + -(1 / 2) * lam * v i = (1 - lam / 2) * v i by ring, ← hsin_h_sq]
      exact hroot_calc (Real.sin (θ / 2)) (v i) hsin_h_pos.ne'
    have hfe2_p : Q.chi.colour i = true → Q.M.geometricForm (simpleRoot i) e2 = -Real.sqrt 2 * v i * Real.cos (θ / 2) := by
      intro hi
      dsimp [e2, d2]
      rw [map_smul, map_sub, huplus_uminus_i i hi, huplus_dot i hi, smul_eq_mul,
        show -(1 / 2) * lam * v i - v i = -((1 + lam / 2) * v i) by ring, ← hcos_h_sq,
        mul_neg, hroot_calc (Real.cos (θ / 2)) (v i) hcos_h_pos.ne']
      ring
    have hfe1_m : Q.chi.colour i = false → Q.M.geometricForm (simpleRoot i) e1 = Real.sqrt 2 * v i * Real.sin (θ / 2) := by
      intro hi
      dsimp [e1, d1]
      rw [map_smul, map_add, huminus_uplus_j i hi, huminus_dot i hi, smul_eq_mul,
        show -(1 / 2) * lam * v i + v i = (1 - lam / 2) * v i by ring, ← hsin_h_sq]
      exact hroot_calc (Real.sin (θ / 2)) (v i) hsin_h_pos.ne'
    have hfe2_m : Q.chi.colour i = false → Q.M.geometricForm (simpleRoot i) e2 = Real.sqrt 2 * v i * Real.cos (θ / 2) := by
      intro hi
      dsimp [e2, d2]
      rw [map_smul, map_sub, huminus_dot i hi, huminus_uplus_j i hi, smul_eq_mul,
        show v i - -(1 / 2) * lam * v i = (1 + lam / 2) * v i by ring, ← hcos_h_sq]
      exact hroot_calc (Real.cos (θ / 2)) (v i) hcos_h_pos.ne'
    constructor
    · intro hi
      dsimp [rotVec]
      rw [map_add, map_smul _ (Real.cos φ) e1, map_smul _ (Real.sin φ) e2,
        smul_eq_mul, smul_eq_mul, hfe1_p hi, hfe2_p hi, Real.sin_sub]
      ring
    · intro hi
      dsimp [rotVec]
      rw [map_add, map_smul _ (Real.cos φ) e1, map_smul _ (Real.sin φ) e2,
        smul_eq_mul, smul_eq_mul, hfe1_m hi, hfe2_m hi, Real.sin_add]
      ring
  obtain ⟨i_plus, hi_plus⟩ := hSplus_ne
  simp only [Splus, Finset.mem_filter, Finset.mem_univ, true_and] at hi_plus
  exact ⟨e1, e2, θ, i_plus, hi_plus, hθ_pos, hθ_lt, he1_norm, he2_norm, he12_ortho,
    hsplus_rot, hsminus_rot, hroot_rot⟩

private lemma coxPlane_order (Q : CoxFactor) (v : Q.B → ℝ) (e1 e2 : Q.B →₀ ℝ) (θ : ℝ) (i0 : Q.B)
    (hv_pos : ∀ i : Q.B, 0 < v i) (hi0 : Q.chi.colour i0 = true)
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (he1_norm : Q.M.geometricForm e1 e1 = 1) (he12_ortho : Q.M.geometricForm e1 e2 = 0)
    (hsplus_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod true) (Real.cos φ • e1 + Real.sin φ • e2) =
      Real.cos (θ - φ) • e1 + Real.sin (θ - φ) • e2)
    (hsminus_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod false) (Real.cos φ • e1 + Real.sin φ • e2) =
      Real.cos (-θ - φ) • e1 + Real.sin (-θ - φ) • e2)
    (hroot_rot : ∀ i : Q.B, ∀ φ : ℝ,
      (Q.chi.colour i = true →
        Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
          Real.sqrt 2 * v i * Real.sin (θ / 2 - φ)) ∧
      (Q.chi.colour i = false →
        Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
          Real.sqrt 2 * v i * Real.sin (θ / 2 + φ))) :
    ∃ m0 : ℕ, 3 ≤ m0 ∧ θ = Real.pi / (m0 : ℝ) ∧
      (Q.chi.prod true * Q.chi.prod false) ^ m0 = 1 := by
  classical
  let rotVec : ℝ → (Q.B →₀ ℝ) := fun φ => Real.cos φ • e1 + Real.sin φ • e2
  let cG : Q.G := Q.chi.prod true * Q.chi.prod false
  let splus := Q.cs.geometricRepresentation (Q.chi.prod true)
  have hc_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation cG (rotVec φ) = rotVec (φ + 2 * θ) := by
    intro φ
    dsimp [cG, rotVec]
    rw [map_mul, Module.End.mul_apply, hsminus_rot φ, hsplus_rot (-θ - φ)]
    rw [show θ - (-θ - φ) = φ + 2 * θ by ring]
  have hc_pow_rot : ∀ (n : ℕ) (φ : ℝ),
      Q.cs.geometricRepresentation (cG ^ n) (rotVec φ) = rotVec (φ + (n : ℝ) * (2 * θ)) := by
    intro n φ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hc_rot]
      congr 1; push_cast; ring
  have he1_rot : rotVec 0 = e1 := by simp [rotVec]
  have hchamber_rot : ∀ φ : ℝ, -θ / 2 < φ → φ < θ / 2 →
      ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) (rotVec φ) := by
    intro φ hlo hhi i
    have hsin_p : 0 < Real.sin (θ / 2 - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin_m : 0 < Real.sin (θ / 2 + φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hv_i := hv_pos i
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    rcases Bool.dichotomy (Q.chi.colour i) with hc | hc
    · rw [(hroot_rot i φ).2 hc]; positivity
    · rw [(hroot_rot i φ).1 hc]; positivity
  have he1_chamber : ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) e1 := by
    rw [← he1_rot]
    exact hchamber_rot 0 (by linarith) (by linarith)
  have hex_period : ∃ m : ℕ, 0 < m ∧ Real.cos ((m : ℝ) * (2 * θ)) = 1 := by
    have hord_pos : 0 < orderOf cG := orderOf_pos cG
    have hpow1 : cG ^ orderOf cG = 1 := pow_orderOf_eq_one cG
    have hrot : rotVec ((orderOf cG : ℝ) * (2 * θ)) = e1 := by
      have h := hc_pow_rot (orderOf cG) 0
      rw [hpow1, map_one, Module.End.one_apply, he1_rot, zero_add] at h
      exact h.symm
    have hform := congrArg (Q.M.geometricForm e1) hrot
    dsimp [rotVec] at hform
    rw [map_add, map_smul _ _ e1, map_smul _ _ e2, he1_norm, he12_ortho, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at hform
    exact ⟨orderOf cG, hord_pos, hform⟩
  let m0 := Nat.find hex_period
  have hm0_spec : 0 < m0 ∧ Real.cos ((m0 : ℝ) * (2 * θ)) = 1 := Nat.find_spec hex_period
  have hm0_min : ∀ m : ℕ, m < m0 → ¬ (0 < m ∧ Real.cos ((m : ℝ) * (2 * θ)) = 1) :=
    fun m hm => Nat.find_min hex_period hm
  have hm0_ne1 : m0 ≠ 1 := by
    intro h1
    have hcos1 := hm0_spec.2
    rw [h1, Nat.cast_one, one_mul] at hcos1
    linarith [cos_lt_one_of_pos_of_lt_two_pi (by linarith : 0 < 2 * θ) (by linarith [Real.pi_pos] : 2 * θ < 2 * Real.pi)]
  have hm0_ne2 : m0 ≠ 2 := by
    intro h2
    have hcos2 := hm0_spec.2
    rw [h2, Nat.cast_two] at hcos2
    linarith [cos_lt_one_of_pos_of_lt_two_pi (by linarith : 0 < 2 * (2 * θ)) (by linarith [Real.pi_pos] : 2 * (2 * θ) < 2 * Real.pi)]
  have hm0_ge3 : 3 ≤ m0 := by have := hm0_spec.1; omega
  obtain ⟨k, hk_pos, hmk_eq⟩ :=
    exists_nat_mul_two_pi_of_cos_eq_one (mul_pos (Nat.cast_pos.mpr hm0_spec.1) (by linarith)) hm0_spec.2
  have hθ_eq : θ = (k : ℝ) * Real.pi / (m0 : ℝ) := by
    have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
    field_simp [hm0_ne]
    linarith
  have hcop : Nat.Coprime k m0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    let d := Nat.gcd k m0
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m0 hk_pos
    have hd_gt1 : 1 < d := by omega
    have hdk : d ∣ k := Nat.gcd_dvd_left k m0
    have hdm : d ∣ m0 := Nat.gcd_dvd_right k m0
    let k' := k / d
    let m' := m0 / d
    have hk_eq : k = k' * d := (Nat.div_mul_cancel hdk).symm
    have hm_eq : m0 = m' * d := (Nat.div_mul_cancel hdm).symm
    have hm'_pos : 0 < m' := by
      by_contra h0
      have : m' = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, zero_mul] at hm_eq
      omega
    have hm'_lt : m' < m0 := Nat.div_lt_self hm0_spec.1 hd_gt1
    have hcos' : Real.cos ((m' : ℝ) * (2 * θ)) = 1 := by
      have hm'_eq : (m' : ℝ) * (2 * θ) = (k' : ℝ) * (2 * Real.pi) := by
        have hd_ne : (d : ℝ) ≠ 0 := by positivity
        have h1 : (m0 : ℝ) = (m' : ℝ) * (d : ℝ) := by exact_mod_cast hm_eq
        have h2 : (k : ℝ) = (k' : ℝ) * (d : ℝ) := by exact_mod_cast hk_eq
        rw [h1, h2] at hmk_eq
        have hmul_d : ((m' : ℝ) * (2 * θ)) * (d : ℝ) = ((k' : ℝ) * (2 * Real.pi)) * (d : ℝ) := by
          linarith
        exact mul_right_cancel₀ hd_ne hmul_d
      rw [hm'_eq]
      simp
    exact hm0_min m' hm'_lt ⟨hm'_pos, hcos'⟩
  have hk_lt_3 : k < 3 := by
    by_contra hk_ge3
    push Not at hk_ge3
    obtain ⟨a, q, haq⟩ := exists_mul_mod_eq_one_of_coprime hm0_ge3 hcop
    let φ0 : ℝ := θ / 2 - 2 * Real.pi / (m0 : ℝ)
    have hlo : -θ / 2 < φ0 := by
      have hk_real : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
      have : 2 * Real.pi / (m0 : ℝ) < (k : ℝ) * Real.pi / (m0 : ℝ) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hk_real Real.pi_pos) hm0_pos
      dsimp [φ0]
      linarith
    have hhi : φ0 < θ / 2 := by
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
      have : 0 < 2 * Real.pi / (m0 : ℝ) := by positivity
      dsimp [φ0]; linarith
    have hc_rot_a : Q.cs.geometricRepresentation (cG ^ a) (rotVec φ0) = rotVec (θ / 2) := by
      rw [hc_pow_rot]
      have hang : φ0 + (a : ℝ) * (2 * θ) = θ / 2 + (q : ℝ) * (2 * Real.pi) := by
        have hcast : (a : ℝ) * (k : ℝ) = (m0 : ℝ) * (q : ℝ) + 1 := by exact_mod_cast haq
        have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
        dsimp [φ0]
        rw [hθ_eq]
        calc (k : ℝ) * Real.pi / (m0 : ℝ) / 2 - 2 * Real.pi / (m0 : ℝ) + (a : ℝ) * (2 * ((k : ℝ) * Real.pi / (m0 : ℝ)))
            = ((k : ℝ) * Real.pi - 4 * Real.pi + 4 * ((a : ℝ) * (k : ℝ)) * Real.pi) / (2 * (m0 : ℝ)) := by
                field_simp [hm0_ne]; ring
          _ = ((k : ℝ) * Real.pi - 4 * Real.pi + 4 * ((m0 : ℝ) * (q : ℝ) + 1) * Real.pi) / (2 * (m0 : ℝ)) := by
                rw [hcast]
          _ = (k : ℝ) * Real.pi / (m0 : ℝ) / 2 + (q : ℝ) * (2 * Real.pi) := by
                field_simp [hm0_ne]; ring
      rw [hang]
      dsimp [rotVec]
      rw [cos_add_nat_two_pi, sin_add_nat_two_pi]
    have hzero : Q.M.geometricForm (simpleRoot i0) (Q.cs.geometricRepresentation (cG ^ a) (rotVec φ0)) = 0 := by
      rw [hc_rot_a]
      dsimp [rotVec]
      rw [(hroot_rot i0 (θ / 2)).1 hi0, sub_self, Real.sin_zero, mul_zero]
    let γ := Q.cs.geometricRepresentation (cG ^ a)⁻¹ (simpleRoot i0)
    have hγ_zero : Q.M.geometricForm γ (rotVec φ0) = 0 := by
      dsimp [γ]
      rw [← hzero]
      calc Q.M.geometricForm (Q.cs.geometricRepresentation (cG ^ a)⁻¹ (simpleRoot i0)) (rotVec φ0)
          = Q.M.geometricForm (Q.cs.geometricRepresentation (cG ^ a) (Q.cs.geometricRepresentation (cG ^ a)⁻¹ (simpleRoot i0)))
              (Q.cs.geometricRepresentation (cG ^ a) (rotVec φ0)) :=
            (Glue.geometricForm_geometricRepresentation Q.cs (cG ^ a) _ _).symm
        _ = Q.M.geometricForm (simpleRoot i0) (Q.cs.geometricRepresentation (cG ^ a) (rotVec φ0)) := by
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hγ_root : γ ∈ roots Q.cs := ⟨(cG ^ a)⁻¹, i0, rfl⟩
    have hγ_form : Q.M.geometricForm γ γ = 1 := by
      dsimp [γ]; rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
    have hγ_ne : γ ≠ 0 := by intro h; rw [h] at hγ_form; simp at hγ_form
    have hpos_all := hchamber_rot φ0 hlo hhi
    rcases roots_dichotomy hγ_root with hnn | hneg
    · have hex : ∃ j : Q.B, 0 < γ j := by
        by_contra hno; push Not at hno; apply hγ_ne; ext j; exact le_antisymm (hno j) (hnn j)
      have hpos : 0 < Q.M.geometricForm γ (rotVec φ0) := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu γ]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_pos' (fun j _ => mul_nonneg (hnn j) (hpos_all j).le) ?_
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_univ j, mul_pos hj (hpos_all j)⟩
      linarith
    · have hneg_ne : -γ ≠ 0 := neg_ne_zero.mpr hγ_ne
      have hex : ∃ j : Q.B, 0 < (-γ) j := by
        by_contra hno; push Not at hno; apply hneg_ne; ext j; exact le_antisymm (hno j) (hneg j)
      have hpos : 0 < Q.M.geometricForm (-γ) (rotVec φ0) := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu (-γ)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_pos' (fun j _ => mul_nonneg (hneg j) (hpos_all j).le) ?_
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_univ j, mul_pos hj (hpos_all j)⟩
      simp only [map_neg, LinearMap.neg_apply] at hpos
      linarith
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    rw [hk2] at hcop
    have hm0_odd : ¬ 2 ∣ m0 := fun h => by
      have := Nat.dvd_gcd (dvd_refl 2) h
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
      omega
    have hm0_ge5 : 5 ≤ m0 := by
      have : (2 : ℝ) * Real.pi / (m0 : ℝ) < Real.pi / 2 := by
        rw [hk2, Nat.cast_two] at hθ_eq
        linarith
      have : (4 : ℝ) < (m0 : ℝ) := by
        have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
        have hlt_pi : (4 : ℝ) * Real.pi < (m0 : ℝ) * Real.pi := by
          have h1 : (2 : ℝ) * Real.pi / (m0 : ℝ) < Real.pi / 2 := by assumption
          rw [div_lt_div_iff₀ hm0_pos zero_lt_two] at h1
          linarith
        exact lt_of_mul_lt_mul_right hlt_pi Real.pi_pos.le
      have hm0_gt4 : 4 < m0 := by exact_mod_cast this
      omega
    let q := (m0 - 1) / 2
    have hm0_eq : m0 = 2 * q + 1 := by omega
    have hc_rot_q1 : Q.cs.geometricRepresentation (cG ^ (q + 1)) e1 = rotVec θ := by
      rw [← he1_rot, hc_pow_rot]
      have hang : 0 + ((q + 1 : ℕ) : ℝ) * (2 * θ) = θ + (1 : ℕ) * (2 * Real.pi) := by
        have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
        have hq_real : (m0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm0_eq
        rw [hθ_eq, hk2, Nat.cast_two]
        field_simp [hm0_ne]
        push_cast
        rw [hq_real]
        ring
      rw [hang]
      dsimp [rotVec]
      rw [cos_add_nat_two_pi, sin_add_nat_two_pi]
    have hfix : Q.cs.geometricRepresentation (Q.chi.prod true * cG ^ (q + 1)) e1 = e1 := by
      rw [map_mul, Module.End.mul_apply, hc_rot_q1]
      change splus (rotVec θ) = e1
      dsimp [rotVec, splus]
      rw [hsplus_rot θ, sub_self]
      exact he1_rot
    have hprod_eq1 : Q.chi.prod true * cG ^ (q + 1) = 1 := chambers_unique Q he1_chamber hfix
    have hsp_sq : Q.chi.prod true * Q.chi.prod true = 1 := bicolouring_prod_sq Q.chi true
    have hsm_sq : Q.chi.prod false * Q.chi.prod false = 1 := bicolouring_prod_sq Q.chi false
    have hsp_eq : Q.chi.prod true = cG ^ (q + 1) := by
      calc Q.chi.prod true = Q.chi.prod true * (Q.chi.prod true * cG ^ (q + 1)) := by rw [hprod_eq1, mul_one]
        _ = (Q.chi.prod true * Q.chi.prod true) * cG ^ (q + 1) := by group
        _ = cG ^ (q + 1) := by rw [hsp_sq, one_mul]
    have hcomm_sp_c : Q.chi.prod true * cG = cG * Q.chi.prod true := by
      rw [hsp_eq]; exact (Commute.pow_self cG (q + 1)).eq
    have hcomm_sp_sm : Q.chi.prod true * Q.chi.prod false = Q.chi.prod false * Q.chi.prod true := by
      have h1 : Q.chi.prod true * (Q.chi.prod true * Q.chi.prod false) =
          (Q.chi.prod true * Q.chi.prod false) * Q.chi.prod true := hcomm_sp_c
      rw [← mul_assoc, hsp_sq, one_mul] at h1
      calc Q.chi.prod true * Q.chi.prod false
          = Q.chi.prod true * (Q.chi.prod true * Q.chi.prod false * Q.chi.prod true) := by rw [← h1]
        _ = (Q.chi.prod true * Q.chi.prod true) * (Q.chi.prod false * Q.chi.prod true) := by group
        _ = Q.chi.prod false * Q.chi.prod true := by rw [hsp_sq, one_mul]
    have hc2_eq1 : cG ^ 2 = 1 := by
      dsimp [cG]
      rw [sq]
      calc (Q.chi.prod true * Q.chi.prod false) * (Q.chi.prod true * Q.chi.prod false)
          = Q.chi.prod true * (Q.chi.prod false * Q.chi.prod true) * Q.chi.prod false := by group
        _ = Q.chi.prod true * (Q.chi.prod true * Q.chi.prod false) * Q.chi.prod false := by rw [← hcomm_sp_sm]
        _ = (Q.chi.prod true * Q.chi.prod true) * (Q.chi.prod false * Q.chi.prod false) := by group
        _ = 1 := by rw [hsp_sq, hsm_sq, mul_one]
    have hcos2 : Real.cos ((2 : ℕ) * (2 * θ)) = 1 := by
      have h := hc_pow_rot 2 0
      rw [hc2_eq1, map_one, Module.End.one_apply, he1_rot, zero_add] at h
      have hform := congrArg (Q.M.geometricForm e1) h.symm
      dsimp [rotVec] at hform
      rw [map_add, map_smul _ _ e1, map_smul _ _ e2, he1_norm, he12_ortho, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at hform
      exact hform
    exact absurd hcos2 (ne_of_lt (cos_lt_one_of_pos_of_lt_two_pi (by push_cast; linarith) (by push_cast; linarith [Real.pi_pos])))
  have hk1 : k = 1 := by omega
  have hθ_pi : θ = Real.pi / (m0 : ℝ) := by
    rw [hθ_eq, hk1, Nat.cast_one, one_mul]
  have hc_m0 : cG ^ m0 = 1 := by
    apply chambers_unique Q he1_chamber
    rw [← he1_rot, hc_pow_rot]
    have hang : 0 + (m0 : ℝ) * (2 * θ) = 0 + (1 : ℕ) * (2 * Real.pi) := by
      have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
      rw [hθ_pi]; push_cast; field_simp [hm0_ne]
    rw [hang]
    dsimp [rotVec]
    rw [cos_add_nat_two_pi, sin_add_nat_two_pi]
  exact ⟨m0, hm0_ge3, hθ_pi, hc_m0⟩

private lemma coxPlane_w0 (Q : CoxFactor) (v : Q.B → ℝ) (e1 e2 : Q.B →₀ ℝ) (θ : ℝ) (m0 : ℕ)
    (hv_pos : ∀ i : Q.B, 0 < v i) (hm0_ge3 : 3 ≤ m0)
    (hθ_pi : θ = Real.pi / (m0 : ℝ))
    (hc_m0 : (Q.chi.prod true * Q.chi.prod false) ^ m0 = 1)
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hsplus_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod true) (Real.cos φ • e1 + Real.sin φ • e2) =
      Real.cos (θ - φ) • e1 + Real.sin (θ - φ) • e2)
    (hsminus_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation (Q.chi.prod false) (Real.cos φ • e1 + Real.sin φ • e2) =
      Real.cos (-θ - φ) • e1 + Real.sin (-θ - φ) • e2)
    (hroot_rot : ∀ i : Q.B, ∀ φ : ℝ,
      (Q.chi.colour i = true →
        Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
          Real.sqrt 2 * v i * Real.sin (θ / 2 - φ)) ∧
      (Q.chi.colour i = false →
        Q.M.geometricForm (simpleRoot i) (Real.cos φ • e1 + Real.sin φ • e2) =
          Real.sqrt 2 * v i * Real.sin (θ / 2 + φ))) :
    ∃ (w0 : Q.G) (star : Q.B → Q.B),
      w0 * w0 = 1 ∧
      (∀ i : Q.B, star (star i) = i) ∧
      (∀ i : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i)) ∧
      (∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
        Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot i) ∈ positiveRoots Q.cs) ∧
      (∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
        Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs) ∧
      ((Even m0 ∧
          ∃ q : ℕ, m0 = 2 * q ∧ w0 = (Q.chi.prod true * Q.chi.prod false) ^ q ∧
            ∀ i : Q.B, Q.chi.colour (star i) = Q.chi.colour i) ∨
       (Odd m0 ∧
          ∃ q : ℕ, m0 = 2 * q + 1 ∧
            w0 = Q.chi.prod false * (Q.chi.prod true * Q.chi.prod false) ^ q ∧
            w0 = (Q.chi.prod true * Q.chi.prod false) ^ q * Q.chi.prod true ∧
            ∀ i : Q.B, Q.chi.colour (star i) = !(Q.chi.colour i))) := by
  classical
  let rotVec : ℝ → (Q.B →₀ ℝ) := fun φ => Real.cos φ • e1 + Real.sin φ • e2
  let cG : Q.G := Q.chi.prod true * Q.chi.prod false
  let splus := Q.cs.geometricRepresentation (Q.chi.prod true)
  let sminus := Q.cs.geometricRepresentation (Q.chi.prod false)
  have hcos_h_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_rot : ∀ φ : ℝ, Q.cs.geometricRepresentation cG (rotVec φ) = rotVec (φ + 2 * θ) := by
    intro φ
    dsimp [cG, rotVec]
    rw [map_mul, Module.End.mul_apply, hsminus_rot φ, hsplus_rot (-θ - φ)]
    rw [show θ - (-θ - φ) = φ + 2 * θ by ring]
  have hc_pow_rot : ∀ (n : ℕ) (φ : ℝ),
      Q.cs.geometricRepresentation (cG ^ n) (rotVec φ) = rotVec (φ + (n : ℝ) * (2 * θ)) := by
    intro n φ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hc_rot]
      congr 1; push_cast; ring
  have he1_rot : rotVec 0 = e1 := by simp [rotVec]
  have hchamber_rot : ∀ φ : ℝ, -θ / 2 < φ → φ < θ / 2 →
      ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) (rotVec φ) := by
    intro φ hlo hhi i
    have hsin_p : 0 < Real.sin (θ / 2 - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin_m : 0 < Real.sin (θ / 2 + φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hv_i := hv_pos i
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    dsimp [rotVec]
    rcases Bool.dichotomy (Q.chi.colour i) with hc | hc
    · rw [(hroot_rot i φ).2 hc]; positivity
    · rw [(hroot_rot i φ).1 hc]; positivity
  have he1_chamber : ∀ i : Q.B, 0 < Q.M.geometricForm (simpleRoot i) e1 := by
    rw [← he1_rot]
    exact hchamber_rot 0 (by linarith) (by linarith)
  have he1_neg : rotVec Real.pi = -e1 := by
    dsimp [rotVec]
    rw [Real.cos_pi, Real.sin_pi]
    module
  have hw0_exists : ∃ (w0 : Q.G),
      w0 * w0 = 1 ∧
      Q.cs.geometricRepresentation w0 e1 = -e1 ∧
      ((Even m0 ∧ ∃ q : ℕ, m0 = 2 * q ∧ w0 = cG ^ q ∧ Q.cs.geometricRepresentation w0 e2 = -e2) ∨
       (Odd m0 ∧ ∃ q : ℕ, m0 = 2 * q + 1 ∧ w0 = Q.chi.prod false * cG ^ q ∧ w0 = cG ^ q * Q.chi.prod true ∧
         Q.cs.geometricRepresentation w0 e2 = e2)) := by
    rcases Nat.even_or_odd m0 with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hm0_eq : m0 = 2 * q := by omega
      let w0 := cG ^ q
      have hw0_sq : w0 * w0 = 1 := by
        dsimp [w0]; rw [← pow_add, ← two_mul, ← hm0_eq]; exact hc_m0
      have hw0_e1 : Q.cs.geometricRepresentation w0 e1 = -e1 := by
        dsimp [w0]
        conv_lhs => arg 2; rw [← he1_rot]
        rw [hc_pow_rot]
        have hang : 0 + (q : ℝ) * (2 * θ) = Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang, he1_neg]
      have hw0_e2 : Q.cs.geometricRepresentation w0 e2 = -e2 := by
        have he2_rot : rotVec (Real.pi / 2) = e2 := by
          dsimp [rotVec]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; module
        dsimp [w0]
        conv_lhs => arg 2; rw [← he2_rot]
        rw [hc_pow_rot]
        have hang : Real.pi / 2 + (q : ℝ) * (2 * θ) = Real.pi / 2 + Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang]
        dsimp [rotVec]
        rw [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
        module
      exact ⟨w0, hw0_sq, hw0_e1, Or.inl ⟨⟨q, hq⟩, q, hm0_eq, rfl, hw0_e2⟩⟩
    · have hm0_eq : m0 = 2 * q + 1 := hq
      let w0 := Q.chi.prod false * cG ^ q
      let w0' := cG ^ q * Q.chi.prod true
      have hw0_e1 : Q.cs.geometricRepresentation w0 e1 = -e1 := by
        dsimp [w0]
        rw [map_mul, Module.End.mul_apply]
        conv_lhs => arg 2; arg 2; rw [← he1_rot]
        rw [hc_pow_rot]
        change sminus (rotVec (0 + (q : ℝ) * (2 * θ))) = -e1
        dsimp [rotVec, sminus]
        rw [hsminus_rot]
        have hang : -θ - (0 + (q : ℝ) * (2 * θ)) = -Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
        module
      have hw0'_e1 : Q.cs.geometricRepresentation w0' e1 = -e1 := by
        dsimp [w0']
        rw [map_mul, Module.End.mul_apply]
        conv_lhs => arg 2; arg 2; rw [← he1_rot]
        change Q.cs.geometricRepresentation (cG ^ q) (splus (rotVec 0)) = -e1
        dsimp [rotVec, splus]
        rw [hsplus_rot 0]
        change Q.cs.geometricRepresentation (cG ^ q) (rotVec (θ - 0)) = -e1
        rw [hc_pow_rot]
        have hang : (θ - 0) + (q : ℝ) * (2 * θ) = Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang, he1_neg]
      have hw0_prod1 : w0' * w0 = 1 := by
        dsimp [w0', w0]
        calc (cG ^ q * Q.chi.prod true) * (Q.chi.prod false * cG ^ q)
            = cG ^ q * (Q.chi.prod true * Q.chi.prod false) * cG ^ q := by group
          _ = cG ^ (2 * q + 1) := by
              change cG ^ q * cG * cG ^ q = cG ^ (2 * q + 1)
              rw [← pow_succ, ← pow_add]; congr 1; omega
          _ = 1 := by rw [← hm0_eq]; exact hc_m0
      have hw0_eq : w0 = w0' := by
        have hfix2 : Q.cs.geometricRepresentation (w0⁻¹ * w0') e1 = e1 := by
          rw [map_mul, Module.End.mul_apply, hw0'_e1]
          have := congrArg (Q.cs.geometricRepresentation w0⁻¹) hw0_e1
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
          exact this.symm
        have h1 := chambers_unique Q he1_chamber hfix2
        exact eq_of_inv_mul_eq_one h1
      have hw0_sq : w0 * w0 = 1 := by rw [← hw0_eq] at hw0_prod1; exact hw0_prod1
      have hw0_e2 : Q.cs.geometricRepresentation w0 e2 = e2 := by
        have he2_rot : rotVec (Real.pi / 2) = e2 := by
          dsimp [rotVec]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; module
        dsimp [w0]
        rw [map_mul, Module.End.mul_apply]
        conv_lhs => arg 2; arg 2; rw [← he2_rot]
        rw [hc_pow_rot]
        change sminus (rotVec (Real.pi / 2 + (q : ℝ) * (2 * θ))) = e2
        dsimp [rotVec, sminus]
        rw [hsminus_rot]
        have hang : -θ - (Real.pi / 2 + (q : ℝ) * (2 * θ)) = Real.pi / 2 - 2 * Real.pi := by
          have hm0_ne : (m0 : ℝ) ≠ 0 := by positivity
          have hq_real : (m0 : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hm0_eq
          rw [hθ_pi]; field_simp [hm0_ne]; rw [hq_real]; ring
        rw [hang, Real.cos_sub, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        module
      exact ⟨w0, hw0_sq, hw0_e1, Or.inr ⟨⟨q, hq⟩, q, hm0_eq, rfl, hw0_eq, hw0_e2⟩⟩
  obtain ⟨w0, hw0_sq, hw0_e1, hw0_parity⟩ := hw0_exists
  have hw0_pos_roots : ∀ β : Q.B →₀ ℝ, β ∈ positiveRoots Q.cs →
      -Q.cs.geometricRepresentation w0 β ∈ positiveRoots Q.cs := by
    intro β ⟨hβ_root, hβ_nn⟩
    have hβ_ne : β ≠ 0 := by
      obtain ⟨w, l, hwl⟩ := hβ_root
      intro h0
      have hfm : Q.M.geometricForm β β = 1 := by
        rw [← hwl, Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
      simp [h0] at hfm
    have hβ_pos_coord : ∃ j : Q.B, 0 < β j := by
      by_contra hno; push Not at hno; apply hβ_ne; ext j; exact le_antisymm (hno j) (hβ_nn j)
    have hβ_e1_pos : 0 < Q.M.geometricForm β e1 := by
      conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu β]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_pos' (fun j _ => mul_nonneg (hβ_nn j) (he1_chamber j).le) ?_
      obtain ⟨j, hj⟩ := hβ_pos_coord
      exact ⟨j, Finset.mem_univ j, mul_pos hj (he1_chamber j)⟩
    have hwβ_root : Q.cs.geometricRepresentation w0 β ∈ roots Q.cs := by
      obtain ⟨w, l, rfl⟩ := hβ_root
      exact ⟨w0 * w, l, by rw [map_mul, Module.End.mul_apply]⟩
    have hneg_root : -Q.cs.geometricRepresentation w0 β ∈ roots Q.cs := by
      obtain ⟨w, l, hwl⟩ := hwβ_root
      exact ⟨w * Q.cs.simple l, l, by
        rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
          geometricForm_simpleRoot_self, map_sub, map_smul, hwl]; module⟩
    have hwβ_e1 : Q.M.geometricForm (Q.cs.geometricRepresentation w0 β) e1 < 0 := by
      have hform : Q.M.geometricForm (Q.cs.geometricRepresentation w0 β) (-e1) = Q.M.geometricForm β e1 := by
        rw [← hw0_e1, Glue.geometricForm_geometricRepresentation]
      simp only [map_neg] at hform
      linarith
    rcases roots_dichotomy hwβ_root with hw_nn | hw_neg
    · have hge0 : 0 ≤ Q.M.geometricForm (Q.cs.geometricRepresentation w0 β) e1 := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu (Q.cs.geometricRepresentation w0 β)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn j) (he1_chamber j).le
      linarith
    · exact ⟨hneg_root, hw_neg⟩
  have hstar_ex : ∀ i : Q.B, ∃ j : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot j := by
    intro i
    let γ := -Q.cs.geometricRepresentation w0 (simpleRoot i)
    have hγ_pos : γ ∈ positiveRoots Q.cs :=
      hw0_pos_roots (simpleRoot i) ⟨⟨1, i, by rw [map_one, Module.End.one_apply]⟩, isNonneg_single i⟩
    have hsum : ∑ j : Q.B, γ j • (-Q.cs.geometricRepresentation w0 (simpleRoot j)) = simpleRoot i := by
      have h1 : -Q.cs.geometricRepresentation w0 γ = simpleRoot i := by
        dsimp [γ]
        rw [map_neg, neg_neg, ← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply]
      rw [← h1]
      conv_rhs => arg 1; arg 2; rw [finsupp_eq_sum_simpleRoot_fsu γ]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]; module
    have hex_j : ∃ j : Q.B, 0 < γ j := by
      by_contra hno; push Not at hno
      have h0 : γ = 0 := by ext j; exact le_antisymm (hno j) (hγ_pos.2 j)
      have hfm : Q.M.geometricForm γ γ = 1 := by
        dsimp [γ]
        simp only [map_neg, LinearMap.neg_apply, neg_neg, Glue.geometricForm_geometricRepresentation,
          geometricForm_simpleRoot_self]
      simp [h0] at hfm
    obtain ⟨j, hj_pos⟩ := hex_j
    let δ := -Q.cs.geometricRepresentation w0 (simpleRoot j)
    have hδ_pos : δ ∈ positiveRoots Q.cs :=
      hw0_pos_roots (simpleRoot j) ⟨⟨1, j, by rw [map_one, Module.End.one_apply]⟩, isNonneg_single j⟩
    have hother0 : ∀ l : Q.B, l ≠ i → δ l = 0 := by
      intro l hli
      have hterm : γ j * δ l ≤ (simpleRoot i) l := by
        have := congrArg (fun f : Q.B →₀ ℝ => f l) hsum
        rw [finsupp_sum_apply_fsu] at this
        have hle : (γ j • (-Q.cs.geometricRepresentation w0 (simpleRoot j))) l ≤
            ∑ m : Q.B, (γ m • (-Q.cs.geometricRepresentation w0 (simpleRoot m))) l := by
          refine Finset.single_le_sum
            (f := fun m : Q.B => (γ m • (-Q.cs.geometricRepresentation w0 (simpleRoot m))) l)
            (fun m _ => ?_) (Finset.mem_univ j)
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hm_pos := hw0_pos_roots (simpleRoot m)
            ⟨⟨1, m, by rw [map_one, Module.End.one_apply]⟩, isNonneg_single m⟩
          exact mul_nonneg (hγ_pos.2 m) (hm_pos.2 l)
        rw [this] at hle
        change (γ j • δ) l ≤ (simpleRoot i) l at hle
        simpa [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using hle
      have hsi_l : (simpleRoot i) l = 0 := by simp [simpleRoot_apply, Ne.symm hli]
      rw [hsi_l] at hterm
      have hnonneg : 0 ≤ δ l := hδ_pos.2 l
      nlinarith
    have hδ_eq : δ = δ i • simpleRoot i := by
      ext l
      by_cases hli : l = i
      · subst hli; simp [simpleRoot_apply]
      · simp [simpleRoot_apply, Ne.symm hli, hother0 l hli]
    have hδ_form : Q.M.geometricForm δ δ = 1 := by
      dsimp [δ]
      simp only [map_neg, LinearMap.neg_apply, neg_neg, Glue.geometricForm_geometricRepresentation,
        geometricForm_simpleRoot_self]
    rw [hδ_eq] at hδ_form
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self, mul_one] at hδ_form
    have hδ_i1 : δ i = 1 := by nlinarith [hδ_pos.2 i]
    have hδ_si : δ = simpleRoot i := by rw [hδ_eq, hδ_i1, one_smul]
    refine ⟨j, ?_⟩
    have h1 := congrArg (Q.cs.geometricRepresentation w0) hδ_si
    dsimp [δ] at h1
    rw [map_neg, ← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply] at h1
    exact h1.symm
  choose star hstar using hstar_ex
  have hstar_inv : ∀ i : Q.B, star (star i) = i := by
    intro i
    have h1 := congrArg (Q.cs.geometricRepresentation w0) (hstar i)
    rw [← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply, map_neg, hstar (star i),
      neg_neg] at h1
    have hcoord := congrArg (fun f : Q.B →₀ ℝ => f i) h1
    simp only [simpleRoot_apply, ↓reduceIte] at hcoord
    by_contra hne
    have hne' : star (star i) ≠ i := hne
    simp [hne'] at hcoord
  have hstar_colour : ∀ (s : ℝ), (s = -1 ∨ s = 1) → Q.cs.geometricRepresentation w0 e2 = s • e2 →
      ∀ i : Q.B, (s = -1 → Q.chi.colour (star i) = Q.chi.colour i) ∧
        (s = 1 → Q.chi.colour (star i) = !(Q.chi.colour i)) := by
    intro s hs hwe2 i
    have hfe2_eq : Q.M.geometricForm (simpleRoot (star i)) e2 = -s * Q.M.geometricForm (simpleRoot i) e2 := by
      have h1 : Q.M.geometricForm (simpleRoot (star i)) e2 =
          -Q.M.geometricForm (Q.cs.geometricRepresentation w0 (simpleRoot i)) e2 := by
        rw [hstar i, map_neg, LinearMap.neg_apply, neg_neg]
      rw [h1]
      have h2 : Q.M.geometricForm (Q.cs.geometricRepresentation w0 (simpleRoot i)) (s • e2) =
          Q.M.geometricForm (simpleRoot i) e2 := by
        rw [← hwe2, Glue.geometricForm_geometricRepresentation]
      rw [map_smul, smul_eq_mul] at h2
      rcases hs with rfl | rfl <;> linarith
    have hsign_i : (Q.chi.colour i = true → Q.M.geometricForm (simpleRoot i) e2 < 0) ∧
        (Q.chi.colour i = false → 0 < Q.M.geometricForm (simpleRoot i) e2) := by
      have h1 := (hroot_rot i (Real.pi / 2)).1
      have h2 := (hroot_rot i (Real.pi / 2)).2
      have hrot_e2 : Real.cos (Real.pi / 2) • e1 + Real.sin (Real.pi / 2) • e2 = e2 := by
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; module
      rw [hrot_e2] at h1 h2
      constructor
      · intro hi
        rw [h1 hi]
        have hsin : Real.sin (θ / 2 - Real.pi / 2) = -Real.cos (θ / 2) := by
          rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hsin]
        have hvi := hv_pos i
        have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
        have hprod : 0 < Real.sqrt 2 * v i * Real.cos (θ / 2) := by positivity
        linarith
      · intro hi
        rw [h2 hi]
        have hsin : Real.sin (θ / 2 + Real.pi / 2) = Real.cos (θ / 2) := by
          rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hsin]
        have hvi := hv_pos i
        have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
        positivity
    have hsign_si : (Q.chi.colour (star i) = true → Q.M.geometricForm (simpleRoot (star i)) e2 < 0) ∧
        (Q.chi.colour (star i) = false → 0 < Q.M.geometricForm (simpleRoot (star i)) e2) := by
      have h1 := (hroot_rot (star i) (Real.pi / 2)).1
      have h2 := (hroot_rot (star i) (Real.pi / 2)).2
      have hrot_e2 : Real.cos (Real.pi / 2) • e1 + Real.sin (Real.pi / 2) • e2 = e2 := by
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; module
      rw [hrot_e2] at h1 h2
      constructor
      · intro hi
        rw [h1 hi]
        have hsin : Real.sin (θ / 2 - Real.pi / 2) = -Real.cos (θ / 2) := by
          rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hsin]
        have hvi := hv_pos (star i)
        have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
        have hprod : 0 < Real.sqrt 2 * v (star i) * Real.cos (θ / 2) := by positivity
        linarith
      · intro hi
        rw [h2 hi]
        have hsin : Real.sin (θ / 2 + Real.pi / 2) = Real.cos (θ / 2) := by
          rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hsin]
        have hvi := hv_pos (star i)
        have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
        positivity
    constructor
    · intro hs1
      rw [hs1] at hfe2_eq
      cases hci : Q.chi.colour i <;> cases hcs : Q.chi.colour (star i)
      · rfl
      · exfalso; linarith [hsign_i.2 hci, hsign_si.1 hcs]
      · exfalso; linarith [hsign_i.1 hci, hsign_si.2 hcs]
      · rfl
    · intro hs1
      rw [hs1] at hfe2_eq
      cases hci : Q.chi.colour i <;> cases hcs : Q.chi.colour (star i)
      · exfalso; linarith [hsign_i.2 hci, hsign_si.2 hcs]
      · rfl
      · rfl
      · exfalso; linarith [hsign_i.1 hci, hsign_si.1 hcs]
  have hc_pos_of_true : ∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
      Q.cs.geometricRepresentation (cG ^ m) (simpleRoot i) ∈ positiveRoots Q.cs := by
    intro i hi m hm
    let γ := Q.cs.geometricRepresentation (cG ^ m) (simpleRoot i)
    have hγ_root : γ ∈ roots Q.cs := ⟨cG ^ m, i, rfl⟩
    have hinv_rot : Q.cs.geometricRepresentation (cG ^ m)⁻¹ (rotVec 0) =
        rotVec (-(m : ℝ) * (2 * θ)) := by
      have h1 := hc_pow_rot m (-(m : ℝ) * (2 * θ))
      have h0 : -(m : ℝ) * (2 * θ) + (m : ℝ) * (2 * θ) = 0 := by ring
      rw [h0] at h1
      have h2 := congrArg (Q.cs.geometricRepresentation (cG ^ m)⁻¹) h1
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h2
      exact h2.symm
    have hγ_e1 : Q.M.geometricForm γ e1 =
        Real.sqrt 2 * v i * Real.sin ((2 * (m : ℝ) + 1 / 2) * θ) := by
      calc Q.M.geometricForm γ e1
          = Q.M.geometricForm (Q.cs.geometricRepresentation (cG ^ m)⁻¹ γ)
              (Q.cs.geometricRepresentation (cG ^ m)⁻¹ e1) :=
            (Glue.geometricForm_geometricRepresentation Q.cs (cG ^ m)⁻¹ γ e1).symm
        _ = Q.M.geometricForm (simpleRoot i) (rotVec (-(m : ℝ) * (2 * θ))) := by
            have hleft : Q.cs.geometricRepresentation (cG ^ m)⁻¹ γ = simpleRoot i := by
              dsimp [γ]
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hleft, ← he1_rot, hinv_rot]
        _ = Real.sqrt 2 * v i * Real.sin (θ / 2 - -(m : ℝ) * (2 * θ)) := by
            dsimp [rotVec]; exact (hroot_rot i _).1 hi
        _ = Real.sqrt 2 * v i * Real.sin ((2 * (m : ℝ) + 1 / 2) * θ) := by congr 2; ring
    have hang_pos : 0 < (2 * (m : ℝ) + 1 / 2) * θ := by positivity
    have hang_lt : (2 * (m : ℝ) + 1 / 2) * θ < Real.pi := by
      have hm_real : 2 * (m : ℝ) + 1 / 2 < (m0 : ℝ) := by
        have : (2 * m + 1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ m0)
        linarith
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
      rw [hθ_pi, mul_div_assoc', div_lt_iff₀ hm0_pos, mul_comm Real.pi (m0 : ℝ)]
      exact mul_lt_mul_of_pos_right hm_real Real.pi_pos
    have hsin_pos : 0 < Real.sin ((2 * (m : ℝ) + 1 / 2) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt
    have hvi := hv_pos i
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hform_pos : 0 < Q.M.geometricForm γ e1 := by rw [hγ_e1]; positivity
    rcases roots_dichotomy hγ_root with hnn | hneg
    · exact ⟨hγ_root, hnn⟩
    · exfalso
      have hge0 : 0 ≤ Q.M.geometricForm (-γ) e1 := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu (-γ)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hneg j) (he1_chamber j).le
      simp only [map_neg, LinearMap.neg_apply] at hge0
      linarith
  have hc_splus_pos_of_false : ∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
      Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs := by
    intro i hi m hm
    let γ := Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true) (simpleRoot i)
    have hγ_root : γ ∈ roots Q.cs := ⟨cG ^ m * Q.chi.prod true, i, rfl⟩
    have hsp_inv : (Q.chi.prod true)⁻¹ = Q.chi.prod true :=
      inv_eq_iff_mul_eq_one.mpr (bicolouring_prod_sq Q.chi true)
    have hinv_rot : Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true)⁻¹ e1 =
        rotVec ((2 * (m : ℝ) + 1) * θ) := by
      have hinv_eq : (cG ^ m * Q.chi.prod true)⁻¹ = Q.chi.prod true * (cG ^ m)⁻¹ := by
        rw [mul_inv_rev, hsp_inv]
      have h1 := hc_pow_rot m (-(m : ℝ) * (2 * θ))
      have h0 : -(m : ℝ) * (2 * θ) + (m : ℝ) * (2 * θ) = 0 := by ring
      rw [h0, he1_rot] at h1
      have h2 := congrArg (Q.cs.geometricRepresentation (cG ^ m)⁻¹) h1
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h2
      rw [hinv_eq, map_mul, Module.End.mul_apply, ← h2]
      change splus (rotVec (-(m : ℝ) * (2 * θ))) = rotVec ((2 * (m : ℝ) + 1) * θ)
      dsimp [rotVec, splus]
      rw [hsplus_rot]
      rw [show θ - -(m : ℝ) * (2 * θ) = (2 * (m : ℝ) + 1) * θ by ring]
    have hγ_e1 : Q.M.geometricForm γ e1 =
        Real.sqrt 2 * v i * Real.sin ((2 * (m : ℝ) + 3 / 2) * θ) := by
      calc Q.M.geometricForm γ e1
          = Q.M.geometricForm (Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true)⁻¹ γ)
              (Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true)⁻¹ e1) :=
            (Glue.geometricForm_geometricRepresentation Q.cs _ γ e1).symm
        _ = Q.M.geometricForm (simpleRoot i) (rotVec ((2 * (m : ℝ) + 1) * θ)) := by
            have hleft : Q.cs.geometricRepresentation (cG ^ m * Q.chi.prod true)⁻¹ γ = simpleRoot i := by
              dsimp [γ]
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hleft, hinv_rot]
        _ = Real.sqrt 2 * v i * Real.sin (θ / 2 + (2 * (m : ℝ) + 1) * θ) := by
            dsimp [rotVec]; exact (hroot_rot i _).2 hi
        _ = Real.sqrt 2 * v i * Real.sin ((2 * (m : ℝ) + 3 / 2) * θ) := by congr 2; ring
    have hang_pos : 0 < (2 * (m : ℝ) + 3 / 2) * θ := by positivity
    have hang_lt : (2 * (m : ℝ) + 3 / 2) * θ < Real.pi := by
      have hm_real : 2 * (m : ℝ) + 3 / 2 < (m0 : ℝ) := by
        have : (2 * m + 2 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm
        linarith
      have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by positivity
      rw [hθ_pi, mul_div_assoc', div_lt_iff₀ hm0_pos, mul_comm Real.pi (m0 : ℝ)]
      exact mul_lt_mul_of_pos_right hm_real Real.pi_pos
    have hsin_pos : 0 < Real.sin ((2 * (m : ℝ) + 3 / 2) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt
    have hvi := hv_pos i
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hform_pos : 0 < Q.M.geometricForm γ e1 := by rw [hγ_e1]; positivity
    rcases roots_dichotomy hγ_root with hnn | hneg
    · exact ⟨hγ_root, hnn⟩
    · exfalso
      have hge0 : 0 ≤ Q.M.geometricForm (-γ) e1 := by
        conv_rhs => rw [finsupp_eq_sum_simpleRoot_fsu (-γ)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hneg j) (he1_chamber j).le
      simp only [map_neg, LinearMap.neg_apply] at hge0
      linarith
  refine ⟨w0, star, hw0_sq, hstar_inv, hstar, hc_pos_of_true, hc_splus_pos_of_false, ?_⟩
  rcases hw0_parity with ⟨heven, q, hq_eq, hw0_eq, hwe2⟩ | ⟨hodd, q, hq_eq, hw0_eq, hw0_eq', hwe2⟩
  · refine Or.inl ⟨heven, q, hq_eq, hw0_eq, fun i => ?_⟩
    exact (hstar_colour (-1) (Or.inl rfl) (by rw [neg_one_smul]; exact hwe2) i).1 rfl
  · refine Or.inr ⟨hodd, q, hq_eq, hw0_eq, hw0_eq', fun i => ?_⟩
    exact (hstar_colour 1 (Or.inr rfl) (by rw [one_smul]; exact hwe2) i).2 rfl

private lemma coxeterPlane_data (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B) :
    ∃ (m0 : ℕ) (w0 : Q.G) (star : Q.B → Q.B),
      3 ≤ m0 ∧
      (Q.chi.prod true * Q.chi.prod false) ^ m0 = 1 ∧
      w0 * w0 = 1 ∧
      (∀ i : Q.B, star (star i) = i) ∧
      (∀ i : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i)) ∧
      (∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
        Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot i) ∈ positiveRoots Q.cs) ∧
      (∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
        Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs) ∧
      ((Even m0 ∧
          ∃ q : ℕ, m0 = 2 * q ∧ w0 = (Q.chi.prod true * Q.chi.prod false) ^ q ∧
            ∀ i : Q.B, Q.chi.colour (star i) = Q.chi.colour i) ∨
       (Odd m0 ∧
          ∃ q : ℕ, m0 = 2 * q + 1 ∧
            w0 = Q.chi.prod false * (Q.chi.prod true * Q.chi.prod false) ^ q ∧
            w0 = (Q.chi.prod true * Q.chi.prod false) ^ q * Q.chi.prod true ∧
            ∀ i : Q.B, Q.chi.colour (star i) = !(Q.chi.colour i))) := by
  obtain ⟨v, lam, hv_pos, hvS, hlam_pos, hlam_lt2, hAv_eq⟩ := perron_frobenius Q hcard
  obtain ⟨e1, e2, θ, i0, hi0, hθ_pos, hθ_lt, he1_norm, _, he12_ortho,
    hsplus_rot, hsminus_rot, hroot_rot⟩ := coxPlane_basis Q v lam hv_pos hvS hlam_pos hlam_lt2 hAv_eq
  obtain ⟨m0, hm0_ge3, hθ_pi, hc_m0⟩ :=
    coxPlane_order Q v e1 e2 θ i0 hv_pos hi0 hθ_pos hθ_lt he1_norm he12_ortho hsplus_rot hsminus_rot hroot_rot
  obtain ⟨w0, star, hw0_sq, hstar_inv, hstar, hc1, hc2, hpar⟩ :=
    coxPlane_w0 Q v e1 e2 θ m0 hv_pos hm0_ge3 hθ_pi hc_m0 hθ_pos hθ_lt hsplus_rot hsminus_rot hroot_rot
  exact ⟨m0, w0, star, hm0_ge3, hc_m0, hw0_sq, hstar_inv, hstar, hc1, hc2, hpar⟩

/-! ### Stage 3d: Compatibility with `-simpleRoot i` (`compat_neg_simpleRoot`) -/

private lemma geomRep_pow_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (g : W) (m : ℕ) (v : B →₀ ℝ) :
    cs.geometricRepresentation (g ^ m) v = (cs.geometricRepresentation g)^[m] v := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, Function.iterate_succ_apply', ih]

private lemma positiveRoots_mem_iff {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] {cs : CoxeterSystem M W} (r : B →₀ ℝ) :
    r ∈ positiveRoots cs ↔ r ∈ roots cs ∧ IsNonneg r := by
  simp only [positiveRoots, Set.mem_ofPred_eq]

private lemma simpleRoot_mem_positiveRoots {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs := by
  rw [positiveRoots_mem_iff]
  refine ⟨⟨1, i, by simp⟩, isNonneg_single i⟩

private lemma neg_mem_roots {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    -r ∈ roots cs := by
  obtain ⟨w, i, rfl⟩ := hr
  refine ⟨w * cs.simple i, i, ?_⟩
  rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
    geometricForm_simpleRoot_self]
  have h2 : (simpleRoot i : B →₀ ℝ) - (2 * 1 : ℝ) • simpleRoot i = -simpleRoot i := by module
  rw [h2, map_neg]

private lemma neg_simpleRoot_notMem_positiveRoots {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∉ positiveRoots cs := by
  intro h
  rw [positiveRoots_mem_iff] at h
  have h0 := h.2 i
  simp [simpleRoot_apply] at h0
  linarith

private lemma neg_simpleRoot_inj {B : Type*} [DecidableEq B] {i j : B}
    (h : (-simpleRoot i : B →₀ ℝ) = -simpleRoot j) : i = j := by
  have hc := congrArg (fun f : B →₀ ℝ => f i) h
  simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot_apply, ↓reduceIte] at hc
  by_contra hne
  have hne' : j ≠ i := fun h1 => hne h1.symm
  simp [hne'] at hc

private lemma sigmaMinus_of_pos {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) :
    sigmaMinus χ γ = cs.geometricRepresentation (χ.prod false) γ := by
  unfold sigmaMinus
  split_ifs with h1
  · exfalso
    rcases h1 with ⟨i, _, rfl⟩
    exact neg_simpleRoot_notMem_positiveRoots cs i hγ
  · rfl

private lemma Rphi_eq_coxeter_of_pos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs)
    (hc : cs.geometricRepresentation (χ.prod true * χ.prod false) γ ∈ positiveRoots cs) :
    Rphi χ γ = cs.geometricRepresentation (χ.prod true * χ.prod false) γ := by
  have hγ_aPos : γ ∈ aPos cs := (aPos_mem_iff γ).mpr (Or.inl hγ)
  rw [Rphi_eq_sigma χ hγ_aPos, sigmaMinus_of_pos χ hγ]
  unfold sigmaMinus
  split_ifs with h1
  · exfalso
    rcases h1 with ⟨j, hjf, heq⟩
    have hj_false : χ.colour j = false := by simpa [flipBicolouring] using hjf
    have hc_coord : (cs.geometricRepresentation (χ.prod true * χ.prod false) γ) j = -1 := by
      rw [map_mul, Module.End.mul_apply, heq, bicolouring_prod_apply]
      simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.coe_neg, Pi.neg_apply, simpleRoot_apply]
      have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = true),
          2 * M.geometricForm (simpleRoot x) (-simpleRoot j) * (if x = j then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxj : x ≠ j := fun h => by rw [h, hj_false] at hx; simp at hx
        simp [hxj]
      rw [hs0, sub_zero]
      simp
    rw [positiveRoots_mem_iff] at hc
    have h0 := hc.2 j
    linarith
  · rw [flipBicolouring_prod, Bool.not_false, ← Module.End.mul_apply, ← map_mul]

private lemma exists_iter_neg_simpleRoot (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    {b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs) :
    ∃ (m : ℕ) (l : Q.B), (Rphi Q.chi)^[m] b = -simpleRoot l := by
  classical
  by_cases hb_pos : b ∈ positiveRoots Q.cs
  · obtain ⟨m0, _, _, hm0_ge3, hc_m0, _⟩ := coxeterPlane_data Q hcard
    let cG : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
      Q.cs.geometricRepresentation (Q.chi.prod true * Q.chi.prod false)
    have hex_not : ∃ m : ℕ, cG^[m] b ∉ positiveRoots Q.cs := by
      by_contra hall
      push Not at hall
      let S : Q.B →₀ ℝ := ∑ m ∈ Finset.range m0, cG^[m] b
      have hcS : cG S = S := by
        dsimp [S]
        rw [map_sum]
        have hshift : ∑ m ∈ Finset.range m0, cG (cG^[m] b) =
            ∑ m ∈ Finset.range m0, cG^[m + 1] b :=
          Finset.sum_congr rfl fun m _ => (Function.iterate_succ_apply' cG m b).symm
        have hcm0 : cG^[m0] b = b := by
          dsimp [cG]
          rw [← geomRep_pow_apply, hc_m0, map_one, Module.End.one_apply]
        have hsum1 : b + ∑ m ∈ Finset.range m0, cG^[m + 1] b =
            ∑ m ∈ Finset.range (m0 + 1), cG^[m] b := by
          rw [Finset.sum_range_succ' (fun m => cG^[m] b) m0, Function.iterate_zero_apply, add_comm]
        have hsum2 : ∑ m ∈ Finset.range m0, cG^[m] b + b =
            ∑ m ∈ Finset.range (m0 + 1), cG^[m] b := by
          rw [Finset.sum_range_succ (fun m => cG^[m] b) m0, hcm0]
        rw [hshift]
        exact add_left_cancel (hsum1.trans (by rw [← hsum2, add_comm]))
      have hS0 : S = 0 := by
        apply one_sub_coxeter_inj Q.chi
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_zero]
        change S - cG S = 0
        rw [hcS, sub_self]
      have hb_ne0 : b ≠ 0 := by
        have hb_root := (positiveRoots_mem_iff b).mp hb_pos |>.1
        obtain ⟨w, i, rfl⟩ := hb_root
        intro h0
        have hf : Q.M.geometricForm (Q.cs.geometricRepresentation w (simpleRoot i))
            (Q.cs.geometricRepresentation w (simpleRoot i)) = 1 := by
          rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
        simp [h0] at hf
      have hb_j0 : ∃ j0 : Q.B, 0 < b j0 := by
        by_contra hno
        push Not at hno
        have hb_nn := (positiveRoots_mem_iff b).mp hb_pos |>.2
        apply hb_ne0
        ext j
        exact le_antisymm (hno j) (hb_nn j)
      obtain ⟨j0, hj0⟩ := hb_j0
      have hSj0 : 0 < S j0 := by
        dsimp [S]
        rw [finsupp_sum_apply_fsu]
        have hmem0 : (0 : ℕ) ∈ Finset.range m0 := Finset.mem_range.mpr (by omega)
        have hnonneg : ∀ m ∈ Finset.range m0, 0 ≤ (cG^[m] b) j0 := fun m _ =>
          ((positiveRoots_mem_iff _).mp (hall m)).2 j0
        have hsplit := Finset.add_sum_erase (Finset.range m0) (fun m => (cG^[m] b) j0) hmem0
        have hrest : 0 ≤ ∑ m ∈ (Finset.range m0).erase 0, (cG^[m] b) j0 :=
          Finset.sum_nonneg fun m hm => hnonneg m (Finset.mem_of_mem_erase hm)
        rw [Function.iterate_zero_apply] at hsplit
        linarith
      rw [hS0, Finsupp.coe_zero, Pi.zero_apply] at hSj0
      linarith
    let m1 := Nat.find hex_not
    have hm1_spec : cG^[m1] b ∉ positiveRoots Q.cs := Nat.find_spec hex_not
    have hm1_pos : 0 < m1 := by
      by_contra h0
      have hm1_0 : m1 = 0 := by omega
      rw [hm1_0, Function.iterate_zero_apply] at hm1_spec
      exact hm1_spec hb_pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm1_pos.ne'
    have hlt_pos : ∀ r ≤ k, cG^[r] b ∈ positiveRoots Q.cs := fun r hr => by
      by_contra hnot
      have hle := Nat.find_min' hex_not hnot
      omega
    have hiter_eq : ∀ r ≤ k, (Rphi Q.chi)^[r] b = cG^[r] b := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        exact Rphi_eq_coxeter_of_pos Q.chi (hlt_pos r (by omega))
          (by rw [← Function.iterate_succ_apply' cG r b]; exact hlt_pos (r + 1) hr)
    let γ := cG^[k] b
    have hγ_pos : γ ∈ positiveRoots Q.cs := hlt_pos k le_rfl
    have hγ_aPos : γ ∈ aPos Q.cs := (aPos_mem_iff γ).mpr (Or.inl hγ_pos)
    have hcγ_not : cG γ ∉ positiveRoots Q.cs := by
      dsimp [γ]
      rw [← Function.iterate_succ_apply' cG k b, ← hk]
      exact hm1_spec
    have hsγ_aPos : sigmaMinus Q.chi γ ∈ aPos Q.cs := sigmaMinus_mem_aPos Q.chi hγ_aPos
    by_cases hsγ_pos : sigmaMinus Q.chi γ ∈ positiveRoots Q.cs
    · have hR_eq : Rphi Q.chi γ = cG γ := by
        rw [Rphi_eq_sigma Q.chi hγ_aPos, sigmaMinus_of_pos (flipBicolouring Q.chi) hsγ_pos,
          sigmaMinus_of_pos Q.chi hγ_pos, flipBicolouring_prod, Bool.not_false,
          ← Module.End.mul_apply, ← map_mul]
      have hR_aPos : Rphi Q.chi γ ∈ aPos Q.cs := Rphi_mem_aPos Q.chi hγ_aPos
      rw [hR_eq] at hR_aPos
      rcases (aPos_mem_iff (cG γ)).mp hR_aPos with hc_pos | ⟨l, hl⟩
      · exact absurd hc_pos hcγ_not
      · refine ⟨k + 1, l, ?_⟩
        rw [Function.iterate_succ_apply', hiter_eq k le_rfl]
        change Rphi Q.chi γ = -simpleRoot l
        rw [hR_eq, hl]
    · rcases (aPos_mem_iff (sigmaMinus Q.chi γ)).mp hsγ_aPos with hs_pos | ⟨l, hl⟩
      · exact absurd hs_pos hsγ_pos
      · have hflip_l : (flipBicolouring Q.chi).colour l = true := by
          by_contra hnf
          have hfl : (flipBicolouring Q.chi).colour l = false := Bool.eq_false_of_not_eq_true hnf
          have htrue : Q.chi.colour l = true := by
            simpa [flipBicolouring] using hfl
          have hcoord := sigmaMinus_coord_of_colour_true Q.chi htrue γ
          rw [hl] at hcoord
          simp only [Finsupp.coe_neg, Pi.neg_apply, simpleRoot_apply, ↓reduceIte] at hcoord
          have h0 := (positiveRoots_mem_iff γ).mp hγ_pos |>.2 l
          linarith
        refine ⟨k + 1, l, ?_⟩
        rw [Function.iterate_succ_apply', hiter_eq k le_rfl]
        change Rphi Q.chi γ = -simpleRoot l
        rw [Rphi_eq_sigma Q.chi hγ_aPos, hl]
        exact sigmaMinus_neg_simpleRoot_of_true (flipBicolouring Q.chi) hflip_l
  · rcases (aPos_mem_iff b).mp hb with hb_p | ⟨l, hl⟩
    · exact absurd hb_p hb_pos
    · exact ⟨0, l, hl⟩

private lemma bicolouring_prod_neg_simpleRoot_of_ne {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i : B} {b : Bool} (hi : χ.colour i ≠ b) :
    (cs.geometricRepresentation (χ.prod b) (-simpleRoot i)) i = -1 := by
  rw [bicolouring_prod_apply]
  simp only [Finsupp.coe_sub, Pi.sub_apply, finsupp_sum_apply_fsu, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.coe_neg, Pi.neg_apply, simpleRoot_apply, ↓reduceIte]
  have hs0 : ∑ x ∈ Finset.univ.filter (fun x => χ.colour x = b),
      2 * M.geometricForm (simpleRoot x) (-simpleRoot i) * (if x = i then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hxi : x ≠ i := fun h => hi (h ▸ hx)
    simp [hxi]
  rw [hs0, sub_zero]

private lemma negW0_coord {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (w0 : W) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (x : B →₀ ℝ) (i : B) :
    (-cs.geometricRepresentation w0 x) (star i) = x i := by
  have hexp : -cs.geometricRepresentation w0 x = ∑ j : B, x j • simpleRoot (star j) := by
    conv_lhs => arg 1; arg 2; rw [finsupp_eq_sum_simpleRoot_fsu x]
    simp only [map_sum, map_smul, hstar, Finset.sum_neg_distrib, neg_neg, smul_neg]
  rw [hexp, finsupp_sum_apply_fsu]
  rw [Finset.sum_eq_single i]
  · simp [simpleRoot_apply]
  · intro j _ hji
    have hne : star j ≠ star i := fun h => hji (by simpa [hstar_inv] using congrArg star h)
    simp [simpleRoot_apply, hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma negW0_mem_aPos {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}
    (w0 : W) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    -cs.geometricRepresentation w0 a ∈ aPos cs := by
  rw [aPos_mem_iff] at ha ⊢
  rcases ha with ha_pos | ⟨i, rfl⟩
  · refine Or.inl ?_
    rw [positiveRoots_mem_iff] at ha_pos ⊢
    refine ⟨?_, fun j => ?_⟩
    · obtain ⟨w, i, rfl⟩ := ha_pos.1
      exact neg_mem_roots ⟨w0 * w, i, by rw [map_mul, Module.End.mul_apply]⟩
    · have hj := negW0_coord w0 star hstar_inv hstar a (star j)
      rw [hstar_inv j] at hj
      rw [hj]
      exact ha_pos.2 (star j)
  · refine Or.inr ⟨star i, ?_⟩
    rw [map_neg, neg_neg, hstar i]

private lemma negW0_prod {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (w0 : W) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (χ₁ χ₂ : Bicolouring cs) (hcol : ∀ j : B, χ₁.colour (star j) = χ₂.colour j)
    (b : Bool) (v : B →₀ ℝ) :
    -cs.geometricRepresentation w0 (cs.geometricRepresentation (χ₁.prod b) v) =
      cs.geometricRepresentation (χ₂.prod b) (-cs.geometricRepresentation w0 v) := by
  rw [bicolouring_prod_apply, bicolouring_prod_apply, map_sub, map_sum, neg_sub]
  have hterm : ∑ i ∈ Finset.univ.filter (fun i => χ₁.colour i = b),
      cs.geometricRepresentation w0 ((2 * M.geometricForm (simpleRoot i) v) • simpleRoot i) =
      -∑ k ∈ Finset.univ.filter (fun k => χ₂.colour k = b),
        (2 * M.geometricForm (simpleRoot k) (-cs.geometricRepresentation w0 v)) • simpleRoot k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => star i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hcol (star i), hstar_inv i, hi]
    · intro i₁ _ i₂ _ h
      simpa [hstar_inv] using congrArg star h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨star k, by simp [hcol k, hk], hstar_inv k⟩
    · intro i _
      rw [map_smul, hstar i]
      have hform : M.geometricForm (simpleRoot i) v =
          M.geometricForm (simpleRoot (star i)) (-cs.geometricRepresentation w0 v) := by
        calc M.geometricForm (simpleRoot i) v
            = M.geometricForm (cs.geometricRepresentation w0 (simpleRoot i))
                (cs.geometricRepresentation w0 v) :=
              (Glue.geometricForm_geometricRepresentation cs w0 (simpleRoot i) v).symm
          _ = M.geometricForm (-simpleRoot (star i)) (cs.geometricRepresentation w0 v) := by
              rw [hstar i]
          _ = M.geometricForm (simpleRoot (star i)) (-cs.geometricRepresentation w0 v) := by
              simp [map_neg]
      rw [hform]
      module
  rw [hterm]
  abel

private lemma negW0_sigmaMinus {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (w0 : W) (hw0_sq : w0 * w0 = 1) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (χ₁ χ₂ : Bicolouring cs) (hcol : ∀ j : B, χ₁.colour (star j) = χ₂.colour j)
    (v : B →₀ ℝ) :
    -cs.geometricRepresentation w0 (sigmaMinus χ₁ v) =
      sigmaMinus χ₂ (-cs.geometricRepresentation w0 v) := by
  have hiff : (∃ i : B, χ₁.colour i = true ∧ v = -simpleRoot i) ↔
      (∃ k : B, χ₂.colour k = true ∧ -cs.geometricRepresentation w0 v = -simpleRoot k) := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨star i, ?_, ?_⟩
      · rw [← hcol (star i), hstar_inv i, hi]
      · rw [map_neg, neg_neg, hstar i]
    · rintro ⟨k, hk, heq⟩
      refine ⟨star k, ?_, ?_⟩
      · rw [hcol k, hk]
      · have h1 := congrArg (fun x => -cs.geometricRepresentation w0 x) heq
        rw [map_neg, neg_neg, ← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply,
          map_neg, neg_neg, hstar k] at h1
        exact h1
  unfold sigmaMinus
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact negW0_prod w0 star hstar_inv hstar χ₁ χ₂ hcol false v

private lemma negW0_Rphi_iter {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W}
    (w0 : W) (hw0_sq : w0 * w0 = 1) (star : B → B) (hstar_inv : ∀ i, star (star i) = i)
    (hstar : ∀ i : B, cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (χ₁ χ₂ : Bicolouring cs) (hcol : ∀ j : B, χ₁.colour (star j) = χ₂.colour j)
    (r : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    -cs.geometricRepresentation w0 ((Rphi χ₁)^[r] a) =
      (Rphi χ₂)^[r] (-cs.geometricRepresentation w0 a) := by
  have hcol_flip : ∀ j : B, (flipBicolouring χ₁).colour (star j) = (flipBicolouring χ₂).colour j := by
    intro j; simp [flipBicolouring, hcol j]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hmem : (Rphi χ₁)^[r] a ∈ aPos cs := Rphi_iter_mem_aPos χ₁ r ha
    have hmem2 : -cs.geometricRepresentation w0 ((Rphi χ₁)^[r] a) ∈ aPos cs :=
      negW0_mem_aPos w0 star hstar_inv hstar hmem
    rw [Rphi_eq_sigma χ₁ hmem, ← ih, Rphi_eq_sigma χ₂ hmem2]
    rw [negW0_sigmaMinus w0 hw0_sq star hstar_inv hstar (flipBicolouring χ₁) (flipBicolouring χ₂) hcol_flip,
      negW0_sigmaMinus w0 hw0_sq star hstar_inv hstar χ₁ χ₂ hcol]

private lemma orbit_step_pos_even (Q : CoxFactor) (m0 q : ℕ) (w0 : Q.G) (star : Q.B → Q.B)
    (hm0_ge3 : 3 ≤ m0) (hq_eq : m0 = 2 * q)
    (hw0_eq : w0 = (Q.chi.prod true * Q.chi.prod false) ^ q)
    (hstar : ∀ i : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (hc1 : ∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
      Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot i) ∈ positiveRoots Q.cs)
    (hc2 : ∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
      Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs)
    (hcol : ∀ i : Q.B, Q.chi.colour (star i) = Q.chi.colour i)
    (i : Q.B) :
    (∀ r : ℕ, 0 < r → r < q + 1 → (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs) ∧
    (Rphi Q.chi)^[q + 1] (-simpleRoot i) = -simpleRoot (star i) := by
  have hq_ge2 : 2 ≤ q := by omega
  let c : Q.G := Q.chi.prod true * Q.chi.prod false
  let splus : Q.G := Q.chi.prod true
  let sminus : Q.G := Q.chi.prod false
  by_cases hi : Q.chi.colour i = true
  · have horb : ∀ r : ℕ, 1 ≤ r → r ≤ q →
        (Rphi Q.chi)^[r] (-simpleRoot i) = Q.cs.geometricRepresentation (c ^ (r - 1)) (simpleRoot i) ∧
        (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs := by
      intro r hr1 hrq
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h1 : Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
            have ha : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨i, rfl⟩)
            rw [Rphi_eq_sigma Q.chi ha, sigmaMinus_neg_simpleRoot_of_true Q.chi hi]
            unfold sigmaMinus
            split_ifs with h1
            · exfalso
              rcases h1 with ⟨j, hj, heq⟩
              have hij := neg_simpleRoot_inj heq
              rw [← hij] at hj
              have hfl : Q.chi.colour i = false := by simpa [flipBicolouring] using hj
              rw [hi] at hfl; simp at hfl
            · rw [flipBicolouring_prod, Bool.not_false, map_neg,
                bicolouring_prod_neg_simpleRoot_self Q.chi hi, neg_neg]
          rw [Function.iterate_one, h1]
          refine ⟨by simp, by simpa using hc1 i hi 0 (by omega)⟩
        · obtain ⟨ih_eq, ih_pos⟩ := ih (by omega) (by omega)
          have hnext_pos : Q.cs.geometricRepresentation (c ^ r) (simpleRoot i) ∈ positiveRoots Q.cs :=
            hc1 i hi r (by omega)
          have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (r - 1)) (simpleRoot i)) =
              Q.cs.geometricRepresentation (c ^ r) (simpleRoot i) := by
            rw [← Module.End.mul_apply, ← map_mul, ← pow_succ']
            have hidx : r - 1 + 1 = r := by omega
            rw [hidx]
          rw [Function.iterate_succ_apply',
            Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact hnext_pos), ih_eq, hstep]
          exact ⟨by simp, hnext_pos⟩
    refine ⟨fun r hr1 hr2 => (horb r hr1 (by omega)).2, ?_⟩
    have hq_mem := (horb q (by omega) le_rfl)
    rw [Function.iterate_succ_apply', hq_mem.1]
    have hsm : Q.cs.geometricRepresentation (sminus * c ^ (q - 1)) (simpleRoot i) =
        simpleRoot (star i) := by
      have h1 : Q.cs.geometricRepresentation (splus * (sminus * c ^ (q - 1))) (simpleRoot i) =
          -simpleRoot (star i) := by
        have hmul : splus * (sminus * c ^ (q - 1)) = w0 := by
          rw [hw0_eq, ← mul_assoc]
          change c * c ^ (q - 1) = c ^ q
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hmul, hstar i]
      have h2 := congrArg (Q.cs.geometricRepresentation splus) h1
      rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, bicolouring_prod_sq Q.chi true, one_mul,
        map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi ((hcol i).trans hi), neg_neg] at h2
      exact h2
    have ha_q : Q.cs.geometricRepresentation (c ^ (q - 1)) (simpleRoot i) ∈ aPos Q.cs :=
      (aPos_mem_iff _).mpr (Or.inl (hq_mem.1 ▸ hq_mem.2))
    rw [Rphi_eq_sigma Q.chi ha_q, sigmaMinus_of_pos Q.chi (hq_mem.1 ▸ hq_mem.2)]
    have hsm' : Q.cs.geometricRepresentation sminus (Q.cs.geometricRepresentation (c ^ (q - 1)) (simpleRoot i)) =
        simpleRoot (star i) := by
      rw [← Module.End.mul_apply, ← map_mul]; exact hsm
    rw [hsm', sigmaMinus_of_pos (flipBicolouring Q.chi) (simpleRoot_mem_positiveRoots Q.cs (star i)),
      flipBicolouring_prod, Bool.not_false]
    exact bicolouring_prod_neg_simpleRoot_self Q.chi ((hcol i).trans hi)
  · have hif : Q.chi.colour i = false := Bool.eq_false_of_not_eq_true hi
    have horb : ∀ r : ℕ, 1 ≤ r → r ≤ q - 1 →
        (Rphi Q.chi)^[r] (-simpleRoot i) = Q.cs.geometricRepresentation (c ^ (r - 1) * splus) (simpleRoot i) ∧
        (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs := by
      intro r hr1 hrq
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h1 : Rphi Q.chi (-simpleRoot i) = Q.cs.geometricRepresentation splus (simpleRoot i) := by
            have ha : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨i, rfl⟩)
            rw [Rphi_eq_sigma Q.chi ha]
            have hsm : sigmaMinus Q.chi (-simpleRoot i) = simpleRoot i := by
              unfold sigmaMinus
              split_ifs with h1
              · exfalso
                rcases h1 with ⟨j, hj, heq⟩
                have hij := neg_simpleRoot_inj heq
                rw [← hij] at hj
                rw [hj] at hif; simp at hif
              · rw [map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi hif, neg_neg]
            rw [hsm, sigmaMinus_of_pos (flipBicolouring Q.chi) (simpleRoot_mem_positiveRoots Q.cs i),
              flipBicolouring_prod, Bool.not_false]
          rw [Function.iterate_one, h1]
          refine ⟨by simp, by simpa using hc2 i hif 0 (by omega)⟩
        · obtain ⟨ih_eq, ih_pos⟩ := ih (by omega) (by omega)
          have hnext_pos : Q.cs.geometricRepresentation (c ^ r * splus) (simpleRoot i) ∈ positiveRoots Q.cs :=
            hc2 i hif r (by omega)
          have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (r - 1) * splus) (simpleRoot i)) =
              Q.cs.geometricRepresentation (c ^ r * splus) (simpleRoot i) := by
            rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← pow_succ']
            have hidx : r - 1 + 1 = r := by omega
            rw [hidx]
          rw [Function.iterate_succ_apply',
            Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact hnext_pos), ih_eq, hstep]
          exact ⟨by simp, hnext_pos⟩
    have hq_star : Q.cs.geometricRepresentation (c ^ (q - 1) * splus) (simpleRoot i) = simpleRoot (star i) := by
      have h1 : Q.cs.geometricRepresentation ((c ^ (q - 1) * splus) * sminus) (-simpleRoot i) =
          simpleRoot (star i) := by
        have hmul : (c ^ (q - 1) * splus) * sminus = w0 := by
          rw [hw0_eq, mul_assoc]
          change c ^ (q - 1) * c = c ^ q
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hmul, map_neg, hstar i, neg_neg]
      rw [map_mul, Module.End.mul_apply, map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi hif, neg_neg] at h1
      exact h1
    have hq_eq_R : (Rphi Q.chi)^[q] (-simpleRoot i) = simpleRoot (star i) := by
      obtain ⟨ih_eq, ih_pos⟩ := horb (q - 1) (by omega) le_rfl
      have hq12 : q - 1 - 1 = q - 2 := by omega
      rw [hq12] at ih_eq
      have hidx : q - 1 + 1 = q := by omega
      have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (q - 2) * splus) (simpleRoot i)) =
          simpleRoot (star i) := by
        rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← pow_succ']
        have hidx2 : q - 2 + 1 = q - 1 := by omega
        rw [hidx2]
        exact hq_star
      rw [← hidx, Function.iterate_succ_apply',
        Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact simpleRoot_mem_positiveRoots Q.cs (star i)),
        ih_eq, hstep]
    refine ⟨fun r hr1 hr2 => ?_, ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr2) with hrlt | rfl
      · exact (horb r hr1 (by omega)).2
      · rw [hq_eq_R]
        exact simpleRoot_mem_positiveRoots Q.cs (star i)
    · rw [Function.iterate_succ_apply', hq_eq_R]
      have ha_star : (simpleRoot (star i) : Q.B →₀ ℝ) ∈ aPos Q.cs :=
        (aPos_mem_iff _).mpr (Or.inl (simpleRoot_mem_positiveRoots Q.cs (star i)))
      rw [Rphi_eq_sigma Q.chi ha_star, sigmaMinus_of_pos Q.chi (simpleRoot_mem_positiveRoots Q.cs (star i)),
        bicolouring_prod_neg_simpleRoot_self Q.chi ((hcol i).trans hif)]
      refine sigmaMinus_neg_simpleRoot_of_true (flipBicolouring Q.chi) ?_
      simp [flipBicolouring, (hcol i).trans hif]

private lemma orbit_step_pos_odd (Q : CoxFactor) (m0 q : ℕ) (w0 : Q.G) (star : Q.B → Q.B)
    (hm0_ge3 : 3 ≤ m0) (hq_eq : m0 = 2 * q + 1)
    (hw0_eq1 : w0 = Q.chi.prod false * (Q.chi.prod true * Q.chi.prod false) ^ q)
    (hw0_eq2 : w0 = (Q.chi.prod true * Q.chi.prod false) ^ q * Q.chi.prod true)
    (hstar : ∀ i : Q.B, Q.cs.geometricRepresentation w0 (simpleRoot i) = -simpleRoot (star i))
    (hc1 : ∀ i : Q.B, Q.chi.colour i = true → ∀ m : ℕ, 2 * m < m0 →
      Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m) (simpleRoot i) ∈ positiveRoots Q.cs)
    (hc2 : ∀ i : Q.B, Q.chi.colour i = false → ∀ m : ℕ, 2 * m + 2 < m0 →
      Q.cs.geometricRepresentation ((Q.chi.prod true * Q.chi.prod false) ^ m * Q.chi.prod true) (simpleRoot i) ∈ positiveRoots Q.cs)
    (hcol : ∀ i : Q.B, Q.chi.colour (star i) = !(Q.chi.colour i))
    (i : Q.B) :
    let k0 := if Q.chi.colour i = true then q + 2 else q + 1
    (∀ r : ℕ, 0 < r → r < k0 → (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs) ∧
    (Rphi Q.chi)^[k0] (-simpleRoot i) = -simpleRoot (star i) ∧
    sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] (-simpleRoot i)) = -simpleRoot (star i) := by
  have hq_ge1 : 1 ≤ q := by omega
  let c : Q.G := Q.chi.prod true * Q.chi.prod false
  let splus : Q.G := Q.chi.prod true
  let sminus : Q.G := Q.chi.prod false
  by_cases hi : Q.chi.colour i = true
  · have horb : ∀ r : ℕ, 1 ≤ r → r ≤ q + 1 →
        (Rphi Q.chi)^[r] (-simpleRoot i) = Q.cs.geometricRepresentation (c ^ (r - 1)) (simpleRoot i) ∧
        (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs := by
      intro r hr1 hrq
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h1 : Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
            have ha : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨i, rfl⟩)
            rw [Rphi_eq_sigma Q.chi ha, sigmaMinus_neg_simpleRoot_of_true Q.chi hi]
            unfold sigmaMinus
            split_ifs with h1
            · exfalso
              rcases h1 with ⟨j, hj, heq⟩
              have hij := neg_simpleRoot_inj heq
              rw [← hij] at hj
              have hfl : Q.chi.colour i = false := by simpa [flipBicolouring] using hj
              rw [hi] at hfl; simp at hfl
            · rw [flipBicolouring_prod, Bool.not_false, map_neg,
                bicolouring_prod_neg_simpleRoot_self Q.chi hi, neg_neg]
          rw [Function.iterate_one, h1]
          exact ⟨by simp, by simpa using hc1 i hi 0 (by omega)⟩
        · obtain ⟨ih_eq, ih_pos⟩ := ih (by omega) (by omega)
          have hnext_pos : Q.cs.geometricRepresentation (c ^ r) (simpleRoot i) ∈ positiveRoots Q.cs :=
            hc1 i hi r (by omega)
          have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (r - 1)) (simpleRoot i)) =
              Q.cs.geometricRepresentation (c ^ r) (simpleRoot i) := by
            rw [← Module.End.mul_apply, ← map_mul, ← pow_succ']
            have hidx : r - 1 + 1 = r := by omega
            rw [hidx]
          rw [Function.iterate_succ_apply',
            Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact hnext_pos), ih_eq, hstep]
          exact ⟨by simp, hnext_pos⟩
    have hsm_q1 : sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] (-simpleRoot i)) = -simpleRoot (star i) := by
      obtain ⟨hq1_eq, hq1_pos⟩ := horb (q + 1) (by omega) le_rfl
      rw [hq1_eq, sigmaMinus_of_pos Q.chi (hq1_eq ▸ hq1_pos)]
      simp only [Nat.add_sub_cancel]
      rw [← Module.End.mul_apply, ← map_mul]
      change Q.cs.geometricRepresentation (sminus * c ^ q) (simpleRoot i) = -simpleRoot (star i)
      rw [← hw0_eq1, hstar i]
    have hR_q2 : (Rphi Q.chi)^[q + 2] (-simpleRoot i) = -simpleRoot (star i) := by
      have ha_q1 : (Rphi Q.chi)^[q + 1] (-simpleRoot i) ∈ aPos Q.cs :=
        (aPos_mem_iff _).mpr (Or.inl (horb (q + 1) (by omega) le_rfl).2)
      rw [show q + 2 = (q + 1) + 1 from rfl, Function.iterate_succ_apply',
        Rphi_eq_sigma Q.chi ha_q1, hsm_q1]
      refine sigmaMinus_neg_simpleRoot_of_true (flipBicolouring Q.chi) ?_
      simp [flipBicolouring, hcol i, hi]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h => absurd hi h)]
    exact ⟨fun r hr1 hr2 => (horb r hr1 (by omega)).2, hR_q2, hsm_q1⟩
  · have hif : Q.chi.colour i = false := Bool.eq_false_of_not_eq_true hi
    have horb : ∀ r : ℕ, 1 ≤ r → r ≤ q →
        (Rphi Q.chi)^[r] (-simpleRoot i) = Q.cs.geometricRepresentation (c ^ (r - 1) * splus) (simpleRoot i) ∧
        (Rphi Q.chi)^[r] (-simpleRoot i) ∈ positiveRoots Q.cs := by
      intro r hr1 hrq
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h1 : Rphi Q.chi (-simpleRoot i) = Q.cs.geometricRepresentation splus (simpleRoot i) := by
            have ha : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨i, rfl⟩)
            rw [Rphi_eq_sigma Q.chi ha]
            have hsm : sigmaMinus Q.chi (-simpleRoot i) = simpleRoot i := by
              unfold sigmaMinus
              split_ifs with h1
              · exfalso
                rcases h1 with ⟨j, hj, heq⟩
                have hij := neg_simpleRoot_inj heq
                rw [← hij] at hj
                rw [hj] at hif; simp at hif
              · rw [map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi hif, neg_neg]
            rw [hsm, sigmaMinus_of_pos (flipBicolouring Q.chi) (simpleRoot_mem_positiveRoots Q.cs i),
              flipBicolouring_prod, Bool.not_false]
          rw [Function.iterate_one, h1]
          refine ⟨by simp, by simpa using hc2 i hif 0 (by omega)⟩
        · obtain ⟨ih_eq, ih_pos⟩ := ih (by omega) (by omega)
          have hnext_pos : Q.cs.geometricRepresentation (c ^ r * splus) (simpleRoot i) ∈ positiveRoots Q.cs :=
            hc2 i hif r (by omega)
          have hstep : Q.cs.geometricRepresentation c (Q.cs.geometricRepresentation (c ^ (r - 1) * splus) (simpleRoot i)) =
              Q.cs.geometricRepresentation (c ^ r * splus) (simpleRoot i) := by
            rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← pow_succ']
            have hidx : r - 1 + 1 = r := by omega
            rw [hidx]
          rw [Function.iterate_succ_apply',
            Rphi_eq_coxeter_of_pos Q.chi ih_pos (by rw [ih_eq, hstep]; exact hnext_pos), ih_eq, hstep]
          exact ⟨by simp, hnext_pos⟩
    have hq1_eq_R : (Rphi Q.chi)^[q + 1] (-simpleRoot i) = -simpleRoot (star i) := by
      obtain ⟨hq_eq_val, hq_pos⟩ := horb q (by omega) le_rfl
      have hstar_true : Q.chi.colour (star i) = true := by rw [hcol i, hif]; rfl
      have hsm : Q.cs.geometricRepresentation (sminus * (c ^ (q - 1) * splus)) (simpleRoot i) =
          simpleRoot (star i) := by
        have h1 : Q.cs.geometricRepresentation (splus * (sminus * (c ^ (q - 1) * splus))) (simpleRoot i) =
            -simpleRoot (star i) := by
          have hmul : splus * (sminus * (c ^ (q - 1) * splus)) = w0 := by
            rw [hw0_eq2, ← mul_assoc, ← mul_assoc]
            change (c * c ^ (q - 1)) * splus = c ^ q * splus
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hmul, hstar i]
        have h2 := congrArg (Q.cs.geometricRepresentation splus) h1
        rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, bicolouring_prod_sq Q.chi true, one_mul,
          map_neg, bicolouring_prod_neg_simpleRoot_self Q.chi hstar_true, neg_neg] at h2
        exact h2
      have ha_q : Q.cs.geometricRepresentation (c ^ (q - 1) * splus) (simpleRoot i) ∈ aPos Q.cs :=
        (aPos_mem_iff _).mpr (Or.inl (hq_eq_val ▸ hq_pos))
      rw [Function.iterate_succ_apply', hq_eq_val, Rphi_eq_sigma Q.chi ha_q,
        sigmaMinus_of_pos Q.chi (hq_eq_val ▸ hq_pos)]
      have hsm' : Q.cs.geometricRepresentation sminus
          (Q.cs.geometricRepresentation (c ^ (q - 1) * splus) (simpleRoot i)) = simpleRoot (star i) := by
        rw [← Module.End.mul_apply, ← map_mul]; exact hsm
      rw [hsm', sigmaMinus_of_pos (flipBicolouring Q.chi) (simpleRoot_mem_positiveRoots Q.cs (star i)),
        flipBicolouring_prod, Bool.not_false]
      exact bicolouring_prod_neg_simpleRoot_self Q.chi hstar_true
    have hsm_q1 : sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] (-simpleRoot i)) = -simpleRoot (star i) := by
      rw [hq1_eq_R]
      exact sigmaMinus_neg_simpleRoot_of_true Q.chi (by rw [hcol i, hif]; rfl)
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    exact ⟨fun r hr1 hr2 => (horb r hr1 (by omega)).2, hq1_eq_R, hsm_q1⟩

private lemma compat_neg_simpleRoot (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    {i : Q.B} {b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs) (hc : Compat Q.chi (-simpleRoot i) b) :
    b i = 0 := by
  obtain ⟨m0, w0, star, hm0_ge3, _, hw0_sq, hstar_inv, hstar, hc1, hc2, hpar⟩ :=
    coxeterPlane_data Q hcard
  have hw0_inv : ∀ y : Q.B →₀ ℝ,
      -Q.cs.geometricRepresentation w0 (-Q.cs.geometricRepresentation w0 y) = y := by
    intro y
    rw [map_neg, neg_neg, ← Module.End.mul_apply, ← map_mul, hw0_sq, map_one, Module.End.one_apply]
  have hstep_data : ∀ (j : Q.B) (y : Q.B →₀ ℝ), y ∈ aPos Q.cs →
      ∃ k0 : ℕ, 1 ≤ k0 ∧
        (∀ r : ℕ, 0 < r → r < k0 → (Rphi Q.chi)^[r] (-simpleRoot j) ∈ positiveRoots Q.cs) ∧
        (Rphi Q.chi)^[k0] (-simpleRoot j) = -simpleRoot (star j) ∧
        ((Rphi Q.chi)^[k0] y) (star j) = y j := by
    intro j y hy
    obtain ⟨m, l, hm_eq⟩ := exists_iter_neg_simpleRoot Q hcard hy
    obtain ⟨P, hP_pos, _, hPy⟩ := Rphi_periodic Q.chi hy hy
    have hPm : ∃ t : ℕ, m ≤ t * P := ⟨m, Nat.le_mul_of_pos_right m hP_pos⟩
    obtain ⟨t, ht⟩ := hPm
    let r : ℕ := t * P - m
    have hy_orb : y = (Rphi Q.chi)^[r] (-simpleRoot l) := by
      have hpow : (Rphi Q.chi)^[t * P] y = y := by
        clear ht r
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply, hPy, ih]
      have hadd : r + m = t * P := Nat.sub_add_cancel ht
      calc y = (Rphi Q.chi)^[t * P] y := hpow.symm
        _ = (Rphi Q.chi)^[r + m] y := by rw [hadd]
        _ = (Rphi Q.chi)^[r] ((Rphi Q.chi)^[m] y) := Function.iterate_add_apply (Rphi Q.chi) r m y
        _ = (Rphi Q.chi)^[r] (-simpleRoot l) := by rw [hm_eq]
    have hl_aPos : (-simpleRoot l : Q.B →₀ ℝ) ∈ aPos Q.cs := (aPos_mem_iff _).mpr (Or.inr ⟨l, rfl⟩)
    rcases hpar with ⟨_, q, hq_eq, hw0_eq, hcol⟩ | ⟨_, q, hq_eq, hw0_eq1, hw0_eq2, hcol⟩
    · have hj_orb := orbit_step_pos_even Q m0 q w0 star hm0_ge3 hq_eq hw0_eq hstar hc1 hc2 hcol j
      have hl_orb := orbit_step_pos_even Q m0 q w0 star hm0_ge3 hq_eq hw0_eq hstar hc1 hc2 hcol l
      refine ⟨q + 1, by omega, hj_orb.1, hj_orb.2, ?_⟩
      have hcomm : (Rphi Q.chi)^[q + 1] y = -Q.cs.geometricRepresentation w0 y := by
        calc (Rphi Q.chi)^[q + 1] y
            = (Rphi Q.chi)^[q + 1] ((Rphi Q.chi)^[r] (-simpleRoot l)) := by rw [hy_orb]
          _ = (Rphi Q.chi)^[r] ((Rphi Q.chi)^[q + 1] (-simpleRoot l)) := by
              rw [← Function.iterate_add_apply, Nat.add_comm (q + 1) r, Function.iterate_add_apply]
          _ = (Rphi Q.chi)^[r] (-simpleRoot (star l)) := by rw [hl_orb.2]
          _ = (Rphi Q.chi)^[r] (-Q.cs.geometricRepresentation w0 (-simpleRoot l)) := by
              rw [map_neg, neg_neg, hstar l]
          _ = -Q.cs.geometricRepresentation w0 ((Rphi Q.chi)^[r] (-simpleRoot l)) :=
              (negW0_Rphi_iter w0 hw0_sq star hstar_inv hstar Q.chi Q.chi hcol r hl_aPos).symm
          _ = -Q.cs.geometricRepresentation w0 y := by rw [← hy_orb]
      rw [hcomm]
      exact negW0_coord w0 star hstar_inv hstar y j
    · have hj_orb := orbit_step_pos_odd Q m0 q w0 star hm0_ge3 hq_eq hw0_eq1 hw0_eq2 hstar hc1 hc2 hcol j
      have hl_orb := orbit_step_pos_odd Q m0 q w0 star hm0_ge3 hq_eq hw0_eq1 hw0_eq2 hstar hc1 hc2 hcol l
      dsimp only at hj_orb hl_orb
      have hcomm_sm : sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] y) = -Q.cs.geometricRepresentation w0 y := by
        have hcol' : ∀ z : Q.B, Q.chi.colour (star z) = (flipBicolouring Q.chi).colour z := by
          intro z; simp [flipBicolouring, hcol z]
        calc sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] y)
            = sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] ((Rphi Q.chi)^[r] (-simpleRoot l))) := by rw [hy_orb]
          _ = sigmaMinus Q.chi ((Rphi Q.chi)^[r] ((Rphi Q.chi)^[q + 1] (-simpleRoot l))) := by
              rw [← Function.iterate_add_apply, Nat.add_comm (q + 1) r, Function.iterate_add_apply]
          _ = (Rphi (flipBicolouring Q.chi))^[r] (sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] (-simpleRoot l))) :=
              (Rphi_flip_sigmaMinus Q.chi r (Rphi_iter_mem_aPos Q.chi (q + 1) hl_aPos)).symm
          _ = (Rphi (flipBicolouring Q.chi))^[r] (-simpleRoot (star l)) := by rw [hl_orb.2.2]
          _ = (Rphi (flipBicolouring Q.chi))^[r] (-Q.cs.geometricRepresentation w0 (-simpleRoot l)) := by
              rw [map_neg, neg_neg, hstar l]
          _ = -Q.cs.geometricRepresentation w0 ((Rphi Q.chi)^[r] (-simpleRoot l)) :=
              (negW0_Rphi_iter w0 hw0_sq star hstar_inv hstar Q.chi (flipBicolouring Q.chi) hcol' r hl_aPos).symm
          _ = -Q.cs.geometricRepresentation w0 y := by rw [← hy_orb]
      by_cases hjc : Q.chi.colour j = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hjc h)] at hj_orb
        refine ⟨q + 2, by omega, hj_orb.1, hj_orb.2.1, ?_⟩
        have hq2 : (Rphi Q.chi)^[q + 2] y =
            sigmaMinus (flipBicolouring Q.chi) (-Q.cs.geometricRepresentation w0 y) := by
          have ha_q1 : (Rphi Q.chi)^[q + 1] y ∈ aPos Q.cs := Rphi_iter_mem_aPos Q.chi (q + 1) hy
          rw [show q + 2 = (q + 1) + 1 from rfl, Function.iterate_succ_apply',
            Rphi_eq_sigma Q.chi ha_q1, hcomm_sm]
        have hflip_star : (flipBicolouring Q.chi).colour (star j) = true := by
          simp [flipBicolouring, hcol j, hjc]
        rw [hq2, sigmaMinus_coord_of_colour_true (flipBicolouring Q.chi) hflip_star]
        exact negW0_coord w0 star hstar_inv hstar y j
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hjc)] at hj_orb
        refine ⟨q + 1, by omega, hj_orb.1, hj_orb.2.1, ?_⟩
        have hjf : Q.chi.colour j = false := Bool.eq_false_of_not_eq_true hjc
        have hstar_true : Q.chi.colour (star j) = true := by rw [hcol j, hjf]; rfl
        have hcoord : ((Rphi Q.chi)^[q + 1] y) (star j) =
            (sigmaMinus Q.chi ((Rphi Q.chi)^[q + 1] y)) (star j) :=
          (sigmaMinus_coord_of_colour_true Q.chi hstar_true _).symm
        rw [hcoord, hcomm_sm]
        exact negW0_coord w0 star hstar_inv hstar y j
  obtain ⟨k, l, hka, hkb⟩ := hc
  revert i b
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i b hb hka hkb
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Function.iterate_zero_apply] at hka hkb
      have hil := neg_simpleRoot_inj hka
      rw [hil]
      exact hkb
    · obtain ⟨k0, hk0_pos, hk0_lt, hk0_end, hk0_coord⟩ := hstep_data i b hb
      have hk0_le : k0 ≤ k := by
        by_contra hlt
        push Not at hlt
        have hpos := hk0_lt k hk_pos hlt
        rw [hka] at hpos
        exact neg_simpleRoot_notMem_positiveRoots Q.cs l hpos
      have hk'_lt : k - k0 < k := Nat.sub_lt hk_pos hk0_pos
      have hadd : (k - k0) + k0 = k := Nat.sub_add_cancel hk0_le
      have hka' : (Rphi Q.chi)^[k - k0] (-simpleRoot (star i)) = -simpleRoot l := by
        rw [← hk0_end, ← Function.iterate_add_apply, hadd]
        exact hka
      have hb' : (Rphi Q.chi)^[k0] b ∈ aPos Q.cs := Rphi_iter_mem_aPos Q.chi k0 hb
      have hkb' : ((Rphi Q.chi)^[k - k0] ((Rphi Q.chi)^[k0] b)) l = 0 := by
        rw [← Function.iterate_add_apply, hadd]
        exact hkb
      have hres := ih (k - k0) hk'_lt hb' hka' hkb'
      rw [← hk0_coord, hres]

/-! ### Stage 2: Piecewise-linear transport `tMinus` / `tRphi` & disjoint interiors (`cone_inter_eq`) -/

private def flipCoxFactor (Q : CoxFactor) : CoxFactor where
  B := Q.B
  M := Q.M
  G := Q.G
  cs := Q.cs
  chi := flipBicolouring Q.chi
  irr := Q.irr

private def isPosCone {B : Type*} (D : Finset (B →₀ ℝ)) (u : B →₀ ℝ) : Prop :=
  ∃ c : (B →₀ ℝ) → ℝ, (∀ a ∈ D, 0 < c a) ∧ u = ∑ a ∈ D, c a • a

private noncomputable def tMinus {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (u : B →₀ ℝ) : B →₀ ℝ :=
  cs.geometricRepresentation (χ.prod false) u +
    ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = true),
      max 0 (-u i) • (-simpleRoot i - cs.geometricRepresentation (χ.prod false) (-simpleRoot i))

private noncomputable def tRphi {B W : Type*} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (u : B →₀ ℝ) : B →₀ ℝ :=
  tMinus (flipBicolouring χ) (tMinus χ u)

private lemma gammaC_mem_iff {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (D : Finset (B →₀ ℝ)) :
    D ∈ gammaC χ ↔ D ⊆ aPos cs ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Compat χ a b := by
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

private lemma clusters_mem_iff (Q : CoxFactor) (D : Finset (Q.B →₀ ℝ)) :
    D ∈ clusters Q ↔ D ∈ gammaC Q.chi ∧ D.card = Fintype.card Q.B := by
  simp only [clusters, Finset.mem_filter]

private lemma sigmaMinus_gammaC {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ) :
    D.image (sigmaMinus χ) ∈ gammaC (flipBicolouring χ) := by
  rw [gammaC_mem_iff] at hD ⊢
  refine ⟨fun a' ha' => ?_, fun a' ha' b' hb' hab => ?_⟩
  · obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp ha'
    exact sigmaMinus_mem_aPos χ (hD.1 haD)
  · obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp hb'
    have hne : a ≠ b := fun h => hab (h ▸ rfl)
    exact compat_sigmaMinus χ (hD.1 haD) (hD.1 hbD) (hD.2 a haD b hbD hne)

private lemma Rphi_clusters (Q : CoxFactor) {D : Finset (Q.B →₀ ℝ)} (hD : D ∈ clusters Q) :
    D.image (Rphi Q.chi) ∈ clusters Q := by
  rw [clusters_mem_iff] at hD ⊢
  have hD_sub : D ⊆ aPos Q.cs := ((gammaC_mem_iff Q.chi D).mp hD.1).1
  have h1 : D.image (sigmaMinus Q.chi) ∈ gammaC (flipBicolouring Q.chi) :=
    sigmaMinus_gammaC Q.chi hD.1
  have h2 : (D.image (sigmaMinus Q.chi)).image (sigmaMinus (flipBicolouring Q.chi)) ∈
      gammaC (flipBicolouring (flipBicolouring Q.chi)) :=
    sigmaMinus_gammaC (flipBicolouring Q.chi) h1
  have himg : D.image (Rphi Q.chi) =
      (D.image (sigmaMinus Q.chi)).image (sigmaMinus (flipBicolouring Q.chi)) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun a ha => Rphi_eq_sigma Q.chi (hD_sub ha)
  rw [sigmaMinus_eq_flip, ← himg] at h2
  refine ⟨h2, ?_⟩
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => Rphi_injOn_aPos Q.chi (hD_sub ha) (hD_sub hb) hab)]
  exact hD.2

private lemma tMinus_preserves_cone (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    {D : Finset (Q.B →₀ ℝ)} (hD : D ∈ gammaC Q.chi) {u : Q.B →₀ ℝ} (hu : isPosCone D u) :
    isPosCone (D.image (sigmaMinus Q.chi)) (tMinus Q.chi u) := by
  obtain ⟨hD_sub, hD_compat⟩ := (gammaC_mem_iff Q.chi D).mp hD
  obtain ⟨c, hc_pos, hu_eq⟩ := hu
  refine ⟨fun a' => c (sigmaMinus Q.chi a'), fun a' ha' => ?_, ?_⟩
  · obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp ha'
    dsimp only
    rw [sigmaMinus_involutive Q.chi (hD_sub haD)]
    exact hc_pos a haD
  · have hinj : Set.InjOn (sigmaMinus Q.chi) ↑D := by
      intro a ha b hb hab
      have h1 := congrArg (sigmaMinus Q.chi) hab
      rwa [sigmaMinus_involutive Q.chi (hD_sub ha), sigmaMinus_involutive Q.chi (hD_sub hb)] at h1
    have hsum1 : ∑ a' ∈ D.image (sigmaMinus Q.chi), c (sigmaMinus Q.chi a') • a' =
        ∑ a ∈ D, c a • sigmaMinus Q.chi a := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [sigmaMinus_involutive Q.chi (hD_sub ha)]
    rw [hsum1]
    let sminus := Q.cs.geometricRepresentation (Q.chi.prod false)
    let g : Q.B → (Q.B →₀ ℝ) := fun i => -simpleRoot i - sminus (-simpleRoot i)
    have hsm_decomp : ∀ a ∈ aPos Q.cs, sigmaMinus Q.chi a =
        sminus a + ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
          (if a = -simpleRoot i then (1 : ℝ) else 0) • g i := by
      intro a _
      unfold sigmaMinus
      split_ifs with h1
      · obtain ⟨i0, hi0, rfl⟩ := h1
        have hsum_i : ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
            (if (-simpleRoot i0 : Q.B →₀ ℝ) = -simpleRoot i then (1 : ℝ) else 0) • g i = g i0 := by
          rw [Finset.sum_eq_single i0]
          · simp
          · intro i _ hii0
            have hne : (-simpleRoot i0 : Q.B →₀ ℝ) ≠ -simpleRoot i :=
              fun h => hii0 (neg_simpleRoot_inj h).symm
            simp [hne]
          · intro hi0_not; exfalso; exact hi0_not (by simp [hi0])
        rw [hsum_i]
        dsimp [g, sminus]
        abel
      · have hsum_0 : ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
            (if a = -simpleRoot i then (1 : ℝ) else 0) • g i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne : a ≠ -simpleRoot i := fun heq => h1 ⟨i, hi, heq⟩
          simp [hne]
        rw [hsum_0, add_zero]
    have hsum_eq : ∑ a ∈ D, c a • sigmaMinus Q.chi a =
        sminus u + ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
          (∑ a ∈ D, if a = -simpleRoot i then c a else 0) • g i := by
      calc ∑ a ∈ D, c a • sigmaMinus Q.chi a
          = ∑ a ∈ D, (c a • sminus a +
              ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
                (if a = -simpleRoot i then c a else 0) • g i) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hsm_decomp a (hD_sub ha), smul_add, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
        _ = (∑ a ∈ D, c a • sminus a) +
              ∑ a ∈ D, ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
                (if a = -simpleRoot i then c a else 0) • g i := Finset.sum_add_distrib
        _ = sminus (∑ a ∈ D, c a • a) +
              ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
                ∑ a ∈ D, (if a = -simpleRoot i then c a else 0) • g i := by
            rw [map_sum]
            simp only [map_smul]
            rw [Finset.sum_comm]
        _ = sminus u + ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = true),
              (∑ a ∈ D, if a = -simpleRoot i then c a else 0) • g i := by
            rw [← hu_eq]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_smul]
    rw [hsum_eq]
    dsimp [tMinus]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    by_cases himem : -simpleRoot i ∈ D
    · have hsum_c : ∑ a ∈ D, (if a = -simpleRoot i then c a else 0) = c (-simpleRoot i) := by
        rw [Finset.sum_eq_single (-simpleRoot i)]
        · simp
        · intro a _ hne; simp [hne]
        · intro hno; exact absurd himem hno
      have hui : u i = -c (-simpleRoot i) := by
        rw [hu_eq, finsupp_sum_apply_fsu, Finset.sum_eq_single (-simpleRoot i)]
        · simp [simpleRoot_apply]
        · intro a ha hne
          have hac : a i = 0 :=
            compat_neg_simpleRoot Q hcard (hD_sub ha) (hD_compat (-simpleRoot i) himem a ha hne.symm)
          simp [hac]
        · intro hno; exact absurd himem hno
      rw [hsum_c, hui, neg_neg, max_eq_right (hc_pos (-simpleRoot i) himem).le]
    · have hsum_0 : ∑ a ∈ D, (if a = -simpleRoot i then c a else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne : a ≠ -simpleRoot i := fun h => himem (h ▸ ha)
        simp [hne]
      have hui_nn : 0 ≤ u i := by
        rw [hu_eq, finsupp_sum_apply_fsu]
        refine Finset.sum_nonneg fun a ha => ?_
        refine mul_nonneg (hc_pos a ha).le ?_
        rcases (aPos_mem_iff a).mp (hD_sub ha) with hpos | ⟨j, rfl⟩
        · exact (positiveRoots_mem_iff a).mp hpos |>.2 i
        · have hji : j ≠ i := fun h => himem (h ▸ ha)
          simp [simpleRoot_apply, hji]
      rw [hsum_0, max_eq_left (by linarith)]

private lemma tRphi_iter_preserves_cone (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    {D : Finset (Q.B →₀ ℝ)} (hD : D ∈ clusters Q) {u : Q.B →₀ ℝ} (hu : isPosCone D u)
    (k : ℕ) :
    D.image (Rphi Q.chi)^[k] ∈ clusters Q ∧
    isPosCone (D.image (Rphi Q.chi)^[k]) ((tRphi Q.chi)^[k] u) := by
  induction k with
  | zero =>
    have himg : D.image (Rphi Q.chi)^[0] = D := by
      ext x; simp
    rw [himg, Function.iterate_zero_apply]
    exact ⟨hD, hu⟩
  | succ k ih =>
    obtain ⟨ih_cl, ih_cone⟩ := ih
    have hcard_flip : 2 ≤ Fintype.card (flipCoxFactor Q).B := hcard
    have ih_gamma : D.image (Rphi Q.chi)^[k] ∈ gammaC Q.chi := ((clusters_mem_iff Q _).mp ih_cl).1
    have hcone1 : isPosCone ((D.image (Rphi Q.chi)^[k]).image (sigmaMinus Q.chi))
        (tMinus Q.chi ((tRphi Q.chi)^[k] u)) :=
      tMinus_preserves_cone Q hcard ih_gamma ih_cone
    have hgamma1 : (D.image (Rphi Q.chi)^[k]).image (sigmaMinus Q.chi) ∈
        gammaC (flipCoxFactor Q).chi :=
      sigmaMinus_gammaC Q.chi ih_gamma
    have hcone2 := tMinus_preserves_cone (flipCoxFactor Q) hcard_flip hgamma1 hcone1
    have himg_k1 : D.image (Rphi Q.chi)^[k + 1] =
        ((D.image (Rphi Q.chi)^[k]).image (sigmaMinus Q.chi)).image (sigmaMinus (flipBicolouring Q.chi)) := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun a ha => ?_
      rw [Function.iterate_succ_apply']
      exact Rphi_eq_sigma Q.chi (Rphi_iter_mem_aPos Q.chi k
        (((gammaC_mem_iff Q.chi D).mp ((clusters_mem_iff Q D).mp hD).1).1 ha))
    have hcl_k1 : D.image (Rphi Q.chi)^[k + 1] ∈ clusters Q := by
      have himg_R : D.image (Rphi Q.chi)^[k + 1] = (D.image (Rphi Q.chi)^[k]).image (Rphi Q.chi) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun a _ => Function.iterate_succ_apply' (Rphi Q.chi) k a
      rw [himg_R]
      exact Rphi_clusters Q ih_cl
    refine ⟨hcl_k1, ?_⟩
    rw [himg_k1, Function.iterate_succ_apply']
    exact hcone2

private lemma cone_inter_eq (Q : CoxFactor) (hcard : 2 ≤ Fintype.card Q.B)
    (C C' : Finset (Q.B →₀ ℝ)) (hC : C ∈ clusters Q) (hC' : C' ∈ clusters Q)
    {u : Q.B →₀ ℝ} (huC : isPosCone C u) (huC' : isPosCone C' u) :
    C = C' := by
  have hsub : ∀ D₁ D₂ : Finset (Q.B →₀ ℝ), D₁ ∈ clusters Q → D₂ ∈ clusters Q →
      isPosCone D₁ u → isPosCone D₂ u → D₁ ⊆ D₂ := by
    intro D₁ D₂ hD1 hD2 hu1 hu2 a ha1
    have hD1_sub : D₁ ⊆ aPos Q.cs := ((gammaC_mem_iff Q.chi D₁).mp ((clusters_mem_iff Q D₁).mp hD1).1).1
    obtain ⟨k, i, hka⟩ := exists_iter_neg_simpleRoot Q hcard (hD1_sub ha1)
    obtain ⟨hE1_cl, hE1_cone⟩ := tRphi_iter_preserves_cone Q hcard hD1 hu1 k
    obtain ⟨hE2_cl, hE2_cone⟩ := tRphi_iter_preserves_cone Q hcard hD2 hu2 k
    let E₁ := D₁.image (Rphi Q.chi)^[k]
    let E₂ := D₂.image (Rphi Q.chi)^[k]
    let w := (tRphi Q.chi)^[k] u
    obtain ⟨hE1_sub, hE1_compat⟩ := (gammaC_mem_iff Q.chi E₁).mp ((clusters_mem_iff Q E₁).mp hE1_cl).1
    obtain ⟨hE2_sub, _⟩ := (gammaC_mem_iff Q.chi E₂).mp ((clusters_mem_iff Q E₂).mp hE2_cl).1
    have hneg_in_E1 : -simpleRoot i ∈ E₁ := Finset.mem_image.mpr ⟨a, ha1, hka⟩
    have hwi_neg : w i < 0 := by
      obtain ⟨c₁, hc₁_pos, hw_eq⟩ := hE1_cone
      have hwi_eq : w i = -c₁ (-simpleRoot i) := by
        dsimp [w]
        rw [hw_eq, finsupp_sum_apply_fsu, Finset.sum_eq_single (-simpleRoot i)]
        · simp [simpleRoot_apply]
        · intro x hx hne
          have hxc : x i = 0 :=
            compat_neg_simpleRoot Q hcard (hE1_sub hx)
              (hE1_compat (-simpleRoot i) hneg_in_E1 x hx hne.symm)
          simp [hxc]
        · intro hno; exact absurd hneg_in_E1 hno
      rw [hwi_eq]
      linarith [hc₁_pos (-simpleRoot i) hneg_in_E1]
    have hneg_in_E2 : -simpleRoot i ∈ E₂ := by
      obtain ⟨c₂, hc₂_pos, hw_eq⟩ := hE2_cone
      have hex_neg : ∃ x ∈ E₂, x i < 0 := by
        by_contra hall
        push Not at hall
        have hw_nn : 0 ≤ w i := by
          dsimp [w]
          rw [hw_eq, finsupp_sum_apply_fsu]
          exact Finset.sum_nonneg fun x hx => mul_nonneg (hc₂_pos x hx).le (hall x hx)
        linarith
      obtain ⟨x, hxE2, hxi⟩ := hex_neg
      rcases (aPos_mem_iff x).mp (hE2_sub hxE2) with hx_pos | ⟨j, rfl⟩
      · have h0 := (positiveRoots_mem_iff x).mp hx_pos |>.2 i
        linarith
      · have hji : j = i := by
          by_contra hne
          simp [simpleRoot_apply, hne] at hxi
        rw [hji] at hxE2
        exact hxE2
    obtain ⟨a', ha'2, hka'⟩ := Finset.mem_image.mp hneg_in_E2
    have hD2_sub : D₂ ⊆ aPos Q.cs := ((gammaC_mem_iff Q.chi D₂).mp ((clusters_mem_iff Q D₂).mp hD2).1).1
    have ha_eq : a' = a :=
      Rphi_iter_injOn_aPos Q.chi k (hD2_sub ha'2) (hD1_sub ha1) (hka'.trans hka.symm)
    exact ha_eq ▸ ha'2
  exact Finset.Subset.antisymm (hsub C C' hC hC' huC huC') (hsub C' C hC' hC huC' huC)

/-! ### Stage 1: Uniqueness of selected cluster (`sel_unique`) -/

private lemma cluster_xv_span_top (Q : CoxFactor) (hcard_pos : 0 < Fintype.card Q.B)
    (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ clusters Q) :
    Submodule.span ℝ (xv Q.chi '' ↑C) = ⊤ := by
  obtain ⟨hC_gamma, hC_card⟩ := (clusters_mem_iff Q C).mp hC
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hC_card ▸ hcard_pos)
  have : Nonempty C := ⟨⟨a₀, ha₀⟩⟩
  have hLI : LinearIndependent ℝ (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) :=
    (F72.full_face_fix Q.cs Q.irr Q.chi C hC_gamma).1
  have hcard : Fintype.card C = Module.finrank ℝ (Q.B →₀ ℝ) := by
    rw [Fintype.card_coe, hC_card, Module.finrank_finsupp_self]
  have htop := hLI.span_eq_top_of_card_eq_finrank hcard
  have hrange : Set.range (fun x : C => xv Q.chi (x : Q.B →₀ ℝ)) = xv Q.chi '' ↑C := by
    ext v; simp
  rwa [hrange] at htop

private lemma exists_openChamberVec (Q : CoxFactor) :
    ∃ x₀ : Q.B →₀ ℝ, ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) x₀ = 1 := by
  let Φ : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B → ℝ) :=
    { toFun := fun y i => Q.M.geometricForm (simpleRoot i) y
      map_add' := fun y₁ y₂ => by ext i; simp [map_add]
      map_smul' := fun r y => by ext i; simp [map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy0 : ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) y = 0 := fun i => congrFun hy i
    have hform : Q.M.geometricForm y y = 0 := by
      conv_lhs => arg 1; rw [finsupp_eq_sum_simpleRoot_fsu y]
      simp [map_sum, map_smul, hy0]
    by_contra hne
    have hpos := Glue.geometricForm_pos Q.cs y hne
    linarith
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hΦ_inj
    · rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card]
  obtain ⟨x₀, hx₀⟩ := hΦ_surj (fun _ => 1)
  exact ⟨x₀, fun i => congrFun hx₀ i⟩

private lemma fm_pos_of_positiveRoot (Q : CoxFactor) {β x₀ : Q.B →₀ ℝ}
    (hβ : β ∈ positiveRoots Q.cs) (hx₀ : ∀ i : Q.B, Q.M.geometricForm (simpleRoot i) x₀ = 1) :
    0 < fm Q β x₀ := by
  rw [positiveRoots_mem_iff] at hβ
  have hβ_ne0 : β ≠ 0 := by
    obtain ⟨w, i, rfl⟩ := hβ.1
    intro h0
    have hf : Q.M.geometricForm (Q.cs.geometricRepresentation w (simpleRoot i))
        (Q.cs.geometricRepresentation w (simpleRoot i)) = 1 := by
      rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
    simp [h0] at hf
  have hβ_j0 : ∃ j0 : Q.B, 0 < β j0 := by
    by_contra hno
    push Not at hno
    apply hβ_ne0
    ext j
    exact le_antisymm (hno j) (hβ.2 j)
  obtain ⟨j0, hj0⟩ := hβ_j0
  have hfm_eq : fm Q β x₀ = ∑ i : Q.B, β i := by
    change Q.M.geometricForm β x₀ = ∑ i : Q.B, β i
    conv_lhs => arg 1; rw [finsupp_eq_sum_simpleRoot_fsu β]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hx₀, mul_one]
  rw [hfm_eq]
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => β i) (Finset.mem_univ j0)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j0, β i :=
    Finset.sum_nonneg fun i _ => hβ.2 i
  linarith

private lemma mem_span_finset_exists_fun {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset V) {v : V} (hv : v ∈ Submodule.span ℝ (s : Set V)) :
    ∃ c : V → ℝ, v = ∑ y ∈ s, c y • y := by
  classical
  induction hv using Submodule.span_induction with
  | mem y hy =>
    refine ⟨fun z => if z = y then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [hzy]
    · intro hno; exact absurd (Finset.mem_coe.mp hy) hno
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨cx, rfl⟩ := ihx
    obtain ⟨cy, rfl⟩ := ihy
    refine ⟨fun z => cx z + cy z, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => (add_smul (cx z) (cy z) z).symm
  | smul r x _ ihx =>
    obtain ⟨cx, rfl⟩ := ihx
    refine ⟨fun z => r * cx z, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => smul_smul r (cx z) z

/-- distinct maximal cones have disjoint
interiors: the selected cluster of a face is unique. -/
theorem sel_unique (Q : CoxFactor) (T C C' : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (h : IsSel Q T C)
    (h' : IsSel Q T C') : C = C' := by
  have _ := hT
  obtain ⟨hC_cl, hTC, hdown⟩ := h
  obtain ⟨hC'_cl, hTC', hdown'⟩ := h'
  by_cases hcard0 : Fintype.card Q.B = 0
  · have hc0 : C.card = 0 := ((clusters_mem_iff Q C).mp hC_cl).2.trans hcard0
    have hc0' : C'.card = 0 := ((clusters_mem_iff Q C').mp hC'_cl).2.trans hcard0
    rw [Finset.card_eq_zero.mp hc0, Finset.card_eq_zero.mp hc0']
  · have hcard_pos : 0 < Fintype.card Q.B := Nat.pos_of_ne_zero hcard0
    obtain ⟨x₀, hx₀⟩ := exists_openChamberVec Q
    have hexpand : ∀ (D : Finset (Q.B →₀ ℝ)), D ∈ clusters Q → T ⊆ D →
        (∀ a ∈ D, a ∉ T → IsDown Q D a) →
        ∃ c : (Q.B →₀ ℝ) → ℝ,
          x₀ = ∑ a ∈ D, c a • xv Q.chi a ∧ ∀ a ∈ D, a ∉ T → 0 < c a := by
      intro D hD_cl _ hD_down
      have hspan := cluster_xv_span_top Q hcard_pos D hD_cl
      have hx_mem : x₀ ∈ Submodule.span ℝ ((D.image (xv Q.chi) : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ)) := by
        rw [Finset.coe_image, hspan]
        exact Submodule.mem_top
      obtain ⟨g, hg_eq⟩ := mem_span_finset_exists_fun (D.image (xv Q.chi)) hx_mem
      have hinj : Set.InjOn (xv Q.chi) ↑D := by
        have hLI := (F72.full_face_fix Q.cs Q.irr Q.chi D ((clusters_mem_iff Q D).mp hD_cl).1).1
        intro a ha b hb hab
        have hsub_eq : (⟨a, ha⟩ : D) = ⟨b, hb⟩ := hLI.injective hab
        exact congrArg Subtype.val hsub_eq
      refine ⟨fun a => g (xv Q.chi a), ?_, fun a ha haT => ?_⟩
      · rw [hg_eq, Finset.sum_image hinj]
      · have hwall := wallRoot_spec Q D hD_cl a ha
        have hpos_beta : 0 < fm Q (wallRoot Q D a) x₀ :=
          fm_pos_of_positiveRoot Q hwall.1 hx₀
        have hx₀_D : x₀ = ∑ b ∈ D, g (xv Q.chi b) • xv Q.chi b := by
          rw [hg_eq, Finset.sum_image hinj]
        have hfm_eq : fm Q (wallRoot Q D a) x₀ =
            g (xv Q.chi a) * fm Q (wallRoot Q D a) (xv Q.chi a) := by
          have hfm_lhs : fm Q (wallRoot Q D a) x₀ =
              Q.M.geometricForm (wallRoot Q D a) (∑ b ∈ D, g (xv Q.chi b) • xv Q.chi b) := by
            rw [← hx₀_D]; rfl
          rw [hfm_lhs, map_sum, Finset.sum_eq_single a]
          · rw [map_smul, smul_eq_mul]; rfl
          · intro b hb hba
            rw [map_smul, smul_eq_mul]
            change g (xv Q.chi b) * fm Q (wallRoot Q D a) (xv Q.chi b) = 0
            rw [hwall.2.1 b hb hba, mul_zero]
          · intro hno; exact absurd ha hno
        have hdown_a : 0 < fm Q (wallRoot Q D a) (xv Q.chi a) := hD_down a ha haT
        have hmul_pos : 0 < g (xv Q.chi a) * fm Q (wallRoot Q D a) (xv Q.chi a) := by
          rw [← hfm_eq]; exact hpos_beta
        exact pos_of_mul_pos_left hmul_pos hdown_a.le
    obtain ⟨c, hx₀_C, hc_pos⟩ := hexpand C hC_cl hTC hdown
    obtain ⟨c', hx₀_C', hc'_pos⟩ := hexpand C' hC'_cl hTC' hdown'
    let M : ℝ := 1 + ∑ a ∈ C, |c a| + ∑ a ∈ C', |c' a|
    have hM_pos : 0 < M := by
      dsimp [M]
      have h1 : 0 ≤ ∑ a ∈ C, |c a| := Finset.sum_nonneg fun a _ => abs_nonneg _
      have h2 : 0 ≤ ∑ a ∈ C', |c' a| := Finset.sum_nonneg fun a _ => abs_nonneg _
      linarith
    let ε : ℝ := 1 / (2 * M)
    have hε_pos : 0 < ε := by positivity
    let v : Q.B →₀ ℝ := (∑ t ∈ T, xv Q.chi t) + ε • x₀
    let coeff : ((Q.B →₀ ℝ) → ℝ) → (Q.B →₀ ℝ) → ℝ :=
      fun cf a => (if a ∈ T then 1 else 0) + ε * cf a
    have hcoeff_C : ∀ a ∈ C, 0 < coeff c a := by
      intro a ha
      dsimp [coeff]
      by_cases haT : a ∈ T
      · rw [ite_eq_left_iff.mpr (fun h => absurd haT h)]
        have hle_sum : |c a| ≤ ∑ b ∈ C, |c b| :=
          Finset.single_le_sum (fun b _ => abs_nonneg (c b)) ha
        have h2 : 0 ≤ ∑ b ∈ C', |c' b| := Finset.sum_nonneg fun b _ => abs_nonneg _
        have hca_le_M : |c a| ≤ M := by dsimp [M]; linarith
        have hε_mul : ε * |c a| ≤ 1 / 2 := by
          have h1 : ε * |c a| ≤ ε * M := mul_le_mul_of_nonneg_left hca_le_M hε_pos.le
          have h2 : ε * M = 1 / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
          linarith
        have hneg : -(1 / 2 : ℝ) ≤ ε * c a := by
          have := neg_abs_le (ε * c a)
          rw [abs_mul, abs_of_pos hε_pos] at this
          linarith
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h haT), zero_add]
        exact mul_pos hε_pos (hc_pos a ha haT)
    have hcoeff_C' : ∀ a ∈ C', 0 < coeff c' a := by
      intro a ha
      dsimp [coeff]
      by_cases haT : a ∈ T
      · rw [ite_eq_left_iff.mpr (fun h => absurd haT h)]
        have hle_sum : |c' a| ≤ ∑ b ∈ C', |c' b| :=
          Finset.single_le_sum (fun b _ => abs_nonneg (c' b)) ha
        have h1 : 0 ≤ ∑ b ∈ C, |c b| := Finset.sum_nonneg fun b _ => abs_nonneg _
        have hca_le_M : |c' a| ≤ M := by dsimp [M]; linarith
        have hε_mul : ε * |c' a| ≤ 1 / 2 := by
          have h1' : ε * |c' a| ≤ ε * M := mul_le_mul_of_nonneg_left hca_le_M hε_pos.le
          have h2' : ε * M = 1 / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
          linarith
        have hneg : -(1 / 2 : ℝ) ≤ ε * c' a := by
          have := neg_abs_le (ε * c' a)
          rw [abs_mul, abs_of_pos hε_pos] at this
          linarith
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h haT), zero_add]
        exact mul_pos hε_pos (hc'_pos a ha haT)
    let L : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
      LinearMap.id - Q.cs.geometricRepresentation (Q.chi.prod true * Q.chi.prod false)
    have hL_xv : ∀ a : Q.B →₀ ℝ, L (xv Q.chi a) = a := fun a => xv_spec Q.chi a
    have hv_sum : ∀ (D : Finset (Q.B →₀ ℝ)) (cf : (Q.B →₀ ℝ) → ℝ),
        T ⊆ D → x₀ = ∑ a ∈ D, cf a • xv Q.chi a →
        v = ∑ a ∈ D, coeff cf a • xv Q.chi a := by
      intro D cf hTD hx₀_D
      dsimp [v, coeff]
      have hT_split : ∑ t ∈ T, xv Q.chi t =
          ∑ a ∈ D, (if a ∈ T then (1 : ℝ) else 0) • xv Q.chi a := by
        have hs1 : ∑ a ∈ D, (if a ∈ T then (1 : ℝ) else 0) • xv Q.chi a =
            ∑ a ∈ D.filter (· ∈ T), xv Q.chi a := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [hs1]
        congr 1
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h1 => ⟨hTD h1, h1⟩, fun h1 => h1.2⟩
      calc (∑ t ∈ T, xv Q.chi t) + ε • x₀
          = (∑ a ∈ D, (if a ∈ T then (1 : ℝ) else 0) • xv Q.chi a) +
              ε • (∑ a ∈ D, cf a • xv Q.chi a) := by rw [hT_split, ← hx₀_D]
        _ = (∑ a ∈ D, (if a ∈ T then (1 : ℝ) else 0) • xv Q.chi a) +
              ∑ a ∈ D, (ε * cf a) • xv Q.chi a := by
            rw [Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun a _ => smul_smul ε (cf a) (xv Q.chi a)
        _ = ∑ a ∈ D, ((if a ∈ T then (1 : ℝ) else 0) + ε * cf a) • xv Q.chi a := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => (add_smul _ _ _).symm
    let u : Q.B →₀ ℝ := L v
    have huC : isPosCone C u := by
      refine ⟨coeff c, hcoeff_C, ?_⟩
      dsimp [u]
      rw [hv_sum C c hTC hx₀_C, map_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hL_xv]
    have huC' : isPosCone C' u := by
      refine ⟨coeff c', hcoeff_C', ?_⟩
      dsimp [u]
      rw [hv_sum C' c' hTC' hx₀_C', map_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hL_xv]
    by_cases hcard1 : Fintype.card Q.B = 1
    · have hc1 : C.card = 1 := ((clusters_mem_iff Q C).mp hC_cl).2.trans hcard1
      have hc1' : C'.card = 1 := ((clusters_mem_iff Q C').mp hC'_cl).2.trans hcard1
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨a', rfl⟩ := Finset.card_eq_one.mp hc1'
      obtain ⟨r₁, hr₁_pos, hu₁⟩ := huC
      obtain ⟨r₂, hr₂_pos, hu₂⟩ := huC'
      have hr₁ := hr₁_pos a (Finset.mem_singleton_self a)
      have hr₂ := hr₂_pos a' (Finset.mem_singleton_self a')
      simp only [Finset.sum_singleton] at hu₁ hu₂
      have hnorm : ∀ x ∈ aPos Q.cs, Q.M.geometricForm x x = 1 := by
        intro x hx
        rcases (aPos_mem_iff x).mp hx with hpos | ⟨i, rfl⟩
        · obtain ⟨w, i, rfl⟩ := (positiveRoots_mem_iff x).mp hpos |>.1
          rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
        · simp [map_neg, geometricForm_simpleRoot_self]
      have ha_aPos : a ∈ aPos Q.cs :=
        ((gammaC_mem_iff Q.chi {a}).mp ((clusters_mem_iff Q {a}).mp hC_cl).1).1
          (Finset.mem_singleton_self a)
      have ha'_aPos : a' ∈ aPos Q.cs :=
        ((gammaC_mem_iff Q.chi {a'}).mp ((clusters_mem_iff Q {a'}).mp hC'_cl).1).1
          (Finset.mem_singleton_self a')
      have hf1 : Q.M.geometricForm u u = r₁ a * r₁ a := by
        rw [hu₁]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hnorm a ha_aPos, mul_one]
      have hf2 : Q.M.geometricForm u u = r₂ a' * r₂ a' := by
        rw [hu₂]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hnorm a' ha'_aPos, mul_one]
      have hreq : r₁ a = r₂ a' := by nlinarith
      have hsm : r₁ a • a = r₁ a • a' := by rw [← hu₁, hu₂, hreq]
      have ha_eq : a = a' := by
        have := congrArg ((r₁ a)⁻¹ • ·) hsm
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ hr₁.ne', one_smul, one_smul] at this
      rw [ha_eq]
    · have hcard2 : 2 ≤ Fintype.card Q.B := by omega
      exact cone_inter_eq Q hcard2 C C' hC_cl hC'_cl huC huC'

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FanLemmaSAux

open FanSelMain

lemma sortable_cluster {Q : CoxFactor} {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ clusters Q) :
    isClusterS Q.chi Finset.univ C := by
  classical
  have cf := complete_and_face_J Q.cs Q.chi _ Finset.univ rfl
  have hc := (mem_gammaC_iff Q.chi C).mp (Finset.mem_filter.mp hC).1
  have hJ : C ∈ gammaCJ Q.chi Finset.univ := by
    rw [mem_gammaCJ_iff]
    exact ⟨by rw [aPosJ_univ]; exact hc.1, fun a ha b hb e =>
      (CompatJ_univ_iff_Compat Q.chi (hc.1 ha) (hc.1 hb)).mpr (hc.2 a ha b hb e)⟩
  obtain ⟨D, hD, hsum⟩ := cf.1 (∑ a ∈ C, a) (fun j hj => (hj (Finset.mem_univ j)).elim)
  have hCD := cf.2.2 C hJ D hD hsum
  have e := Finset.eq_of_subset_of_card_le hCD
    (((Finset.mem_filter.mp (isClusterS_mem_clusters hD)).2 : D.card = Fintype.card Q.B).le.trans
      ((Finset.mem_filter.mp hC).2 : C.card = Fintype.card Q.B).ge)
  exact e ▸ hD

lemma dominant_face (Q : CoxFactor) :
    isClusterS Q.chi Finset.univ (Finset.univ.image (F72.rhoLev Q.chi)) := by
  classical
  have h := isClusterS_image_RphiJ Q.chi Finset.univ (isClusterS_one Q.chi Finset.univ)
  rw [Finset.image_image] at h
  convert h using 2
  funext i
  change F72.rhoLev Q.chi i = RphiJ Q.chi Finset.univ (-simpleRoot i)
  rw [RphiJ_univ Q.chi (neg_simpleRoot_mem_aPos i), (F72.Points.point_ids Q.cs Q.chi i).1]

lemma nonneg_empty (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (h : IsSel Q ∅ C)
    {β : Q.B →₀ ℝ} (hβ : β ∈ positiveRoots Q.cs) : ∀ a ∈ C, 0 ≤ fm Q β (xv Q.chi a) := by
  classical
  let D := Finset.univ.image (F72.rhoLev Q.chi)
  have hD : isClusterS Q.chi Finset.univ D := dominant_face Q
  have hC := sortable_cluster h.1
  have cf := complete_and_face_J Q.cs Q.chi _ Finset.univ rfl
  have hcone : inCone C (∑ a ∈ D, a) := by
    apply (inCone_iff_clusterCoord_nonneg Q h.1 _).mpr
    intro c hc
    have he : xv Q.chi (∑ a ∈ D, a) = ∑ a ∈ D, xv Q.chi a := by
      change (xvEquiv Q.chi) _ = _
      rw [map_sum]; rfl
    dsimp only [clusterCoord]; rw [he, map_sum]
    apply div_nonneg _ (h.2.2 c hc (Finset.notMem_empty _)).le
    apply Finset.sum_nonneg
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [F72.Points.form_xv_rhoLev]
    exact div_nonneg ((wallRoot_spec Q C h.1 c hc).1.2 i) (by norm_num)
  have hDC : D ⊆ C := cf.2.1 D hD D (Finset.Subset.refl D) C hC hcone
  have e := Finset.eq_of_subset_of_card_le hDC
    (((Finset.mem_filter.mp h.1).2 : C.card = Fintype.card Q.B).le.trans
      ((Finset.mem_filter.mp (isClusterS_mem_clusters hD)).2 : D.card = Fintype.card Q.B).ge)
  intro a ha
  rw [← e] at ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  change 0 ≤ Q.M.geometricForm β _
  rw [F72.Points.form_xv_rhoLev]
  exact div_nonneg (hβ.2 i) (by norm_num)

lemma positive_somewhere (Q : CoxFactor) {T C : Finset (Q.B →₀ ℝ)} (h : IsSel Q T C)
    {β : Q.B →₀ ℝ} (hβ : β ∈ positiveRoots Q.cs) (hz : ∀ a ∈ T, fm Q β (xv Q.chi a) = 0) :
    ∃ a ∈ C \ T, 0 < fm Q β (xv Q.chi a) := by
  classical
  obtain ⟨p, _, hp⟩ := p0_exists Q
  have hpos := hp β hβ
  let e := xvEquiv Q.chi
  let q := e.symm p
  let coef := fun a => clusterCoord Q C a q
  have he : xv Q.chi q = p := e.apply_symm_apply p
  have hd (a) (ha : a ∈ C) (ht : a ∉ T) : 0 < coef a := by
    dsimp only [coef, clusterCoord]; rw [he]
    exact div_pos (hp _ (wallRoot_spec Q C h.1 a ha).1) (h.2.2 a ha ht)
  have expand : q = ∑ a ∈ C, coef a • a := by
    let z := q - ∑ a ∈ C, coef a • a
    have hz0 : ∀ b ∈ C, clusterCoord Q C b z = 0 := by
      intro b hb
      have hsum : ∀ S : Finset (Q.B →₀ ℝ),
          clusterCoord Q C b (∑ a ∈ S, coef a • a) = ∑ a ∈ S, coef a * clusterCoord Q C b a := by
        intro S; induction S using Finset.cons_induction with
        | empty =>
          have hh := clusterCoord_smul Q C b 0 (0 : Q.B →₀ ℝ)
          simpa using hh
        | cons a S ha ih => rw [Finset.sum_cons, clusterCoord_add, clusterCoord_smul, ih, Finset.sum_cons]
      dsimp only [z]
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (∑ a ∈ C, coef a • a), clusterCoord_add, clusterCoord_smul,
        hsum, Finset.sum_eq_single_of_mem b hb]
      · rw [clusterCoord_of_mem Q h.1 hb hb]; simp [coef]
      · intro a ha hab; simp [clusterCoord_of_mem Q h.1 hb ha, hab]
    have hzcone := (inCone_iff_clusterCoord_nonneg Q h.1 z).mpr fun b hb => (hz0 b hb).ge
    obtain ⟨k, _, hk⟩ := hzcone
    have hzero : z = 0 := by
      rw [hk]
      apply Finset.sum_eq_zero
      intro b hb
      have hh := hz0 b hb
      rw [hk] at hh
      dsimp only [clusterCoord] at hh
      change Q.M.geometricForm (wallRoot Q C b) (e (∑ a ∈ C, k a • a)) / _ = 0 at hh
      rw [map_sum, map_sum, Finset.sum_eq_single_of_mem b hb] at hh
      · simp only [map_smul, smul_eq_mul] at hh
        have hne := wallRoot_form_xv_ne_zero Q h.1 hb
        change k b * Q.M.geometricForm (wallRoot Q C b) (xv Q.chi b) / _ = 0 at hh
        rw [mul_div_cancel_right₀ _ hne] at hh
        rw [hh, zero_smul]
      · intro a ha hab
        simp only [map_smul, smul_eq_mul]
        have hh := (wallRoot_spec Q C h.1 b hb).2.1 a ha hab
        change _ * fm Q (wallRoot Q C b) (xv Q.chi a) = 0
        rw [hh, mul_zero]
    exact sub_eq_zero.mp hzero
  have hev : p = ∑ a ∈ C, coef a • xv Q.chi a := by
    calc p = e q := he.symm
         _ = e (∑ a ∈ C, coef a • a) := congrArg e expand
         _ = _ := by rw [map_sum]; apply Finset.sum_congr rfl; intro a _; exact map_smul e _ _
  change 0 < Q.M.geometricForm β p at hpos
  rw [hev, map_sum] at hpos
  by_contra hn
  push Not at hn
  apply hpos.not_ge
  apply Finset.sum_nonpos
  intro a ha; rw [map_smul, smul_eq_mul]
  by_cases ht : a ∈ T
  · change coef a * fm Q β (xv Q.chi a) ≤ 0; rw [hz a ht, mul_zero]
  · exact mul_nonpos_of_nonneg_of_nonpos (hd a ha ht).le (hn a (Finset.mem_sdiff.mpr ⟨ha, ht⟩))

lemma wall_coordinates (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (β : Q.B →₀ ℝ) (hβ : β ∈ positiveRoots Q.cs)
    (hperp : ∀ a ∈ T, fm Q β (xv Q.chi a) = 0) :
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ a, c a = if a ∈ C \ T then
      fm Q β (xv Q.chi a) / fm Q (wallRoot Q C a) (xv Q.chi a) else 0) ∧
      β = ∑ a ∈ C \ T, c a • wallRoot Q C a := by
  classical
  let c := fun a => if a ∈ C \ T then
    fm Q β (xv Q.chi a) / fm Q (wallRoot Q C a) (xv Q.chi a) else 0
  refine ⟨c, fun _ => rfl, ?_⟩
  let v := β - ∑ a ∈ C \ T, c a • wallRoot Q C a
  have hvan : ∀ b ∈ C, Q.M.geometricForm v (xv Q.chi b) = 0 := by
    intro b hb
    dsimp only [v]
    rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, sub_eq_zero]
    by_cases hbT : b ∈ T
    · change fm Q β (xv Q.chi b) = _
      rw [hperp b hbT]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
      have hz := (wallRoot_spec Q C h.1 a haC).2.1 b hb (fun e => haT (e ▸ hbT))
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [show Q.M.geometricForm (wallRoot Q C a) (xv Q.chi b) = 0 from hz, mul_zero]
    · have hmem := Finset.mem_sdiff.mpr ⟨hb, hbT⟩
      rw [Finset.sum_eq_single_of_mem b hmem]
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        change fm Q β (xv Q.chi b) = c b * fm Q (wallRoot Q C b) (xv Q.chi b)
        simp only [c, if_pos hmem, div_mul_cancel₀ _ (ne_of_gt (h.2.2 b hb hbT))]
      · intro a ha hab
        have hz := (wallRoot_spec Q C h.1 a (Finset.mem_sdiff.mp ha).1).2.1 b hb hab.symm
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [show Q.M.geometricForm (wallRoot Q C a) (xv Q.chi b) = 0 from hz, mul_zero]
  obtain ⟨w, i, hi⟩ := hβ.1
  have hpos : 0 < C.card := by
    rw [(Finset.mem_filter.mp h.1).2]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  letI : Nonempty C := ⟨⟨a, ha⟩⟩
  have hli := (F72.full_face_fix Q.cs Q.irr Q.chi C (Finset.mem_filter.mp h.1).1).1
  have hcard : Fintype.card C = Module.finrank ℝ (Q.B →₀ ℝ) := by
    rw [Fintype.card_coe, (Finset.mem_filter.mp h.1).2, Module.finrank_finsupp_self]
  have hker : Submodule.span ℝ (Set.range (fun a : C => xv Q.chi a.val)) ≤
      (Q.M.geometricForm v).ker := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact hvan b b.property
  rw [hli.span_eq_top_of_card_eq_finrank hcard] at hker
  have hvv : Q.M.geometricForm v v = 0 := hker Submodule.mem_top
  apply sub_eq_zero.mp
  change v = 0
  by_contra hn
  exact (Glue.geometricForm_pos Q.cs v hn).ne' hvv

/- A chamber at a generic point of the flat, with ties broken toward the dominant chamber. -/
lemma adapted_chamber (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) :
    ∃ w : Q.G, ∀ r ∈ roots Q.cs,
      (∀ t ∈ T, fm Q r (xv Q.chi t) = 0) →
      (r ∈ positiveRoots Q.cs ↔ IsNonneg (Q.cs.geometricRepresentation w⁻¹ r)) ∧
      ∀ i, Q.cs.geometricRepresentation w⁻¹ r i ≠ 0 →
        (Q.cs.geometricRepresentation w (simpleRoot i) ∈ positiveRoots Q.cs ∧
          ∀ t ∈ T, fm Q (Q.cs.geometricRepresentation w (simpleRoot i)) (xv Q.chi t) = 0) := by
  classical
  let H := Submodule.span ℝ (xv Q.chi '' (T : Set (Q.B →₀ ℝ)))
  let K := fun p : Q.G × Q.B => (Q.M.geometricForm (Q.cs.geometricRepresentation p.1 (simpleRoot p.2))).ker
  letI := Fintype.ofFinite Q.G
  let S := Finset.univ.filter (fun i : Q.G × Q.B => ¬H ≤ K i)
  have hex : ∃ u ∈ H, ∀ i ∈ S, u ∉ K i := by
    by_contra h
    push Not at h
    obtain ⟨i, hi, hle⟩ := submodule_subset_finset_biUnion H S K h
    exact (Finset.mem_filter.mp hi).2 hle
  obtain ⟨u, hu, hgen⟩ := hex
  have hflat (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
      Q.M.geometricForm r u = 0 ↔ ∀ t ∈ T, fm Q r (xv Q.chi t) = 0 := by
    obtain ⟨v, i, rfl⟩ := hr
    have hh : H ≤ K (v,i) ↔ ∀ t ∈ T, fm Q (Q.cs.geometricRepresentation v (simpleRoot i)) (xv Q.chi t) = 0 := by
      change Submodule.span ℝ _ ≤ _ ↔ _
      rw [Submodule.span_le]; constructor
      · intro e t ht; exact e ⟨t, ht, rfl⟩
      · rintro e _ ⟨t, ht, rfl⟩; exact e t ht
    rw [← hh]
    exact ⟨fun hz => by
      by_contra hn
      exact hgen (v,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩) hz,
      fun h => h hu⟩
  obtain ⟨p, hpi, hp⟩ := p0_exists Q
  let val := fun (v : Q.G) (x : Q.B →₀ ℝ) => Q.M.geometricForm (Q.cs.geometricRepresentation v p) x
  obtain ⟨v, hv⟩ := Finite.exists_max (fun v => val v u)
  let A := Finset.univ.filter (fun g : Q.G => val g u = val v u)
  obtain ⟨w, hwA, hwmax⟩ := A.exists_max_image (fun g => val g p)
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hw := (Finset.mem_filter.mp hwA).2
  let g := fun i : Q.B => Q.cs.geometricRepresentation w (simpleRoot i)
  have step (i : Q.B) (x : Q.B →₀ ℝ) :
      val (w * Q.cs.simple i) x = val w x - 2 * Q.M.geometricForm (g i) x := by
    dsimp [val, g]
    rw [map_mul, Module.End.mul_apply, Glue.geometricRepresentation_simple_apply,
      show Q.M.geometricForm (simpleRoot i) p = 1 from hpi i, mul_one, map_sub, map_smul,
      map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hgu (i : Q.B) : 0 ≤ Q.M.geometricForm (g i) u := by
    have h := hv (w * Q.cs.simple i)
    change val (w * Q.cs.simple i) u ≤ val v u at h
    rw [step, ← hw] at h; linarith
  have hgr (i : Q.B) : g i ∈ roots Q.cs := ⟨w, i, rfl⟩
  have hgp (i : Q.B) (hi : Q.M.geometricForm (g i) u = 0) : g i ∈ positiveRoots Q.cs := by
    have hmem : w * Q.cs.simple i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [step, hi]; simpa using hw⟩
    have hh := hwmax _ hmem
    change val (w * Q.cs.simple i) p ≤ val w p at hh
    rw [step] at hh
    rcases FanSelS1.root_dichotomy Q.cs (hgr i) with h | h
    · exact ⟨hgr i, h⟩
    · have hneg : -g i ∈ positiveRoots Q.cs := ⟨(Glue.neg_mem_roots_iff Q.cs _).mpr (hgr i), h⟩
      have hlt := hp _ hneg
      simp only [fm, map_neg, LinearMap.neg_apply] at hlt
      linarith
  refine ⟨w, fun r hr ht => ?_⟩
  let d := Q.cs.geometricRepresentation w⁻¹ r
  have hD : d ∈ roots Q.cs := FanSelS1.repr_mem_roots Q.cs _ hr
  have hsum : r = ∑ i : Q.B, d i • g i := by
    calc r = Q.cs.geometricRepresentation w d := by
           dsimp [d]; rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
         _ = _ := by
           conv_lhs => rw [FanSelS1.fins_eq_sum_simpleRoot d]
           simp only [map_sum, map_smul, g]
  have hz : ∑ i : Q.B, d i * Q.M.geometricForm (g i) u = 0 := by
    have hh := (hflat r hr).mpr ht
    conv_lhs at hh => arg 1; rw [hsum]
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using hh
  have hmm (i : Q.B) (hi : d i ≠ 0) : Q.M.geometricForm (g i) u = 0 := by
    have hz' : d i * Q.M.geometricForm (g i) u = 0 := by
      rcases FanSelS1.root_dichotomy Q.cs hD with h | h
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (h j) (hgu j))).mp hz i (Finset.mem_univ _)
      · exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg
          (by simpa using h j) (hgu j))).mp hz i (Finset.mem_univ _)
    exact (mul_eq_zero.mp hz').resolve_left hi
  have hcoord (i j : Q.B) (hi : d i ≠ 0) : 0 ≤ g i j := (hgp i (hmm i hi)).2 j
  refine ⟨⟨fun hpos => ?_, fun hnn => ⟨hr, fun j => ?_⟩⟩, fun i hi =>
    ⟨hgp i (hmm i hi), (hflat _ (hgr i)).mp (hmm i hi)⟩⟩
  · rcases FanSelS1.root_dichotomy Q.cs hD with h | h
    · exact h
    · exfalso
      apply FanSelS1.root_ne_zero Q.cs hr
      ext j
      apply le_antisymm _ (hpos.2 j)
      conv_lhs => rw [hsum]
      rw [FanSelS1.finsupp_finset_sum_apply]; apply Finset.sum_nonpos
      intro i _; by_cases hi : d i = 0
      · simp [hi]
      · exact mul_nonpos_of_nonpos_of_nonneg (by simpa using h i) (hcoord i j hi)
  · conv_rhs => rw [hsum]
    rw [FanSelS1.finsupp_finset_sum_apply]; apply Finset.sum_nonneg
    intro i _; by_cases hi : d i = 0
    · simp [hi]
    · exact mul_nonneg (hnn i) (hcoord i j hi)

lemma simple_of_no_split (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (w : Q.G) (hw : ∀ r ∈ roots Q.cs, (∀ t ∈ T, fm Q r (xv Q.chi t) = 0) →
      (r ∈ positiveRoots Q.cs ↔ IsNonneg (Q.cs.geometricRepresentation w⁻¹ r)) ∧
      ∀ i, Q.cs.geometricRepresentation w⁻¹ r i ≠ 0 →
        (Q.cs.geometricRepresentation w (simpleRoot i) ∈ positiveRoots Q.cs ∧
          ∀ t ∈ T, fm Q (Q.cs.geometricRepresentation w (simpleRoot i)) (xv Q.chi t) = 0))
    (a : Q.B →₀ ℝ) (ha : a ∈ C \ T)
    (hn : ∀ u ∈ positiveRoots Q.cs, ∀ v ∈ positiveRoots Q.cs, ∀ k : ℝ, 0 < k →
        (∀ t ∈ T, fm Q u (xv Q.chi t) = 0) → (∀ t ∈ T, fm Q v (xv Q.chi t) = 0) →
        wallRoot Q C a = u + k • v → wallRoot Q C a = v) :
    ∃ i : Q.B, Q.cs.geometricRepresentation w⁻¹ (wallRoot Q C a) = simpleRoot i := by
  let r := wallRoot Q C a
  obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
  have hr := wallRoot_spec Q C h.1 a haC
  have ht : ∀ t ∈ T, fm Q r (xv Q.chi t) = 0 := fun t ht =>
    hr.2.1 t (h.2.1 ht) (fun e => haT (e ▸ ht))
  let d := Q.cs.geometricRepresentation w⁻¹ r
  have hd : d ∈ positiveRoots Q.cs := ⟨FanSelS1.repr_mem_roots Q.cs _ hr.1.1,
    (hw r hr.1.1 ht).1.mp hr.1⟩
  have hex : ∃ i, 0 < d i * Q.M.geometricForm (simpleRoot i) d := by
    by_contra hno
    push Not at hno
    have hh := FanSelS1.root_form_self_eq_one Q.cs hd.1
    rw [F72.Prim.form_expand] at hh
    linarith [Finset.sum_nonpos (s := Finset.univ) (fun i _ => hno i)]
  obtain ⟨i, hi⟩ := hex
  have hdi : 0 < d i := lt_of_le_of_ne (hd.2 i) (by intro he; rw [← he, zero_mul] at hi; exact hi.false)
  have hk : 0 < 2 * Q.M.geometricForm (simpleRoot i) d := by
    have := pos_of_mul_pos_right hi (hd.2 i); linarith
  refine ⟨i, ?_⟩
  by_contra hne
  have hs := (FanSelS1.simple_apply_posRoot_of_ne Q.cs hd hne).1
  let u := Q.cs.geometricRepresentation w (Q.cs.geometricRepresentation (Q.cs.simple i) d)
  let v := Q.cs.geometricRepresentation w (simpleRoot i)
  let k := 2 * Q.M.geometricForm (simpleRoot i) d
  have hwi := (hw r hr.1.1 ht).2 i hdi.ne'
  have he : r = u + k • v := by
    dsimp [u, v, k]
    rw [Glue.geometricRepresentation_simple_apply, map_sub, map_smul, sub_add_cancel]
    dsimp [d]; rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have htu : ∀ t ∈ T, fm Q u (xv Q.chi t) = 0 := by
    intro t ht'
    have hh := ht t ht'
    change Q.M.geometricForm r _ = 0 at hh
    rw [he, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, show Q.M.geometricForm v _ = 0 from hwi.2 t ht', mul_zero, add_zero] at hh
    exact hh
  have hu := FanSelS1.repr_mem_roots Q.cs w hs.1
  have hup : u ∈ positiveRoots Q.cs := (hw u hu htu).1.mpr (by
    dsimp [u]; rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]; exact hs.2)
  have hev := hn u hup v hwi.1 k hk htu hwi.2 he
  change r = v at hev
  apply hne
  change Q.cs.geometricRepresentation w⁻¹ r = _
  rw [hev]; dsimp [v]
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma of_common_chamber (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (β : Q.B →₀ ℝ) (hβ : β ∈ positiveRoots Q.cs) (ht : ∀ t ∈ T, fm Q β (xv Q.chi t) = 0)
    (w : Q.G) (hs : ∀ a ∈ C \ T, ∃ i : Q.B,
      Q.cs.geometricRepresentation w⁻¹ (wallRoot Q C a) = simpleRoot i) :
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ β = ∑ a ∈ C \ T, c a • wallRoot Q C a := by
  classical
  obtain ⟨c, hc, he⟩ := wall_coordinates Q T C h β hβ ht
  have eval (a) (ha : a ∈ C \ T) : ∃ i : Q.B, (Q.cs.geometricRepresentation w⁻¹ β) i = c a := by
    obtain ⟨i, hi⟩ := hs a ha
    refine ⟨i, ?_⟩
    conv_lhs => rw [he]
    rw [map_sum, FanSelS1.finsupp_finset_sum_apply, Finset.sum_eq_single_of_mem a ha]
    · simp [map_smul, hi, simpleRoot]
    · intro b hb hba
      obtain ⟨j, hj⟩ := hs b hb
      have hij : i ≠ j := by
        rintro rfl
        have eqr := congrArg (Q.cs.geometricRepresentation w) (hj.trans hi.symm)
        simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at eqr
        have hz := (wallRoot_spec Q C h.1 b (Finset.mem_sdiff.mp hb).1).2.1 a (Finset.mem_sdiff.mp ha).1 hba.symm
        exact (ne_of_gt (h.2.2 a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2)) (eqr ▸ hz)
      simp [map_smul, hj, simpleRoot, Finsupp.single_eq_of_ne hij]
  rcases FanSelS1.root_dichotomy Q.cs (FanSelS1.repr_mem_roots Q.cs w⁻¹ hβ.1) with hn | hn
  · refine ⟨c, fun a => ?_, he⟩
    by_cases ha : a ∈ C \ T
    · obtain ⟨i, hi⟩ := eval a ha
      exact hi ▸ hn i
    · rw [hc a, if_neg ha]
  · obtain ⟨a, ha, hpos⟩ := positive_somewhere Q h hβ ht
    obtain ⟨i, hi⟩ := eval a ha
    have hca : 0 < c a := by
      rw [hc a, if_pos ha]
      exact div_pos hpos (h.2.2 a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2)
    have hneg := hn i
    simp only [Finsupp.coe_neg, Pi.neg_apply, hi] at hneg
    linarith

lemma nonnegative_coordinates (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (β : Q.B →₀ ℝ) (hβ : β ∈ positiveRoots Q.cs) (ht : ∀ t ∈ T, fm Q β (xv Q.chi t) = 0)
    (hs : ∀ a ∈ C \ T, ∀ u ∈ positiveRoots Q.cs, ∀ v ∈ positiveRoots Q.cs, ∀ k : ℝ, 0 < k →
        (∀ t ∈ T, fm Q u (xv Q.chi t) = 0) → (∀ t ∈ T, fm Q v (xv Q.chi t) = 0) →
        wallRoot Q C a = u + k • v → wallRoot Q C a = v) :
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ β = ∑ a ∈ C \ T, c a • wallRoot Q C a := by
  obtain ⟨w, hw⟩ := adapted_chamber Q T
  exact of_common_chamber Q T C h β hβ ht w fun a ha => simple_of_no_split Q T C h w hw a ha (hs a ha)

lemma atomic_simple (Q : CoxFactor) (i : Q.B) {u v : Q.B →₀ ℝ}
    (hu : u ∈ positiveRoots Q.cs) (hv : v ∈ positiveRoots Q.cs)
    {k : ℝ} (hk : 0 < k) (he : simpleRoot i = u + k • v) : simpleRoot i = v := by
  classical
  have hzero (j : Q.B) (hj : j ≠ i) : v j = 0 := by
    have hh := DFunLike.congr_fun he j
    simp only [simpleRoot, Finsupp.single_eq_of_ne hj, Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hh
    have := hu.2 j
    have := hv.2 j
    nlinarith
  have hvi : v = v i • simpleRoot i := by
    ext j
    by_cases h : j = i
    · simp [h, simpleRoot]
    · simp [hzero j h, simpleRoot, Finsupp.single_eq_of_ne h]
  have hh := FanSelS1.root_form_self_eq_one Q.cs hv.1
  conv_lhs at hh => rw [hvi]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self, mul_one] at hh
  have h1 : v i = 1 := by nlinarith [hv.2 i]
  simpa only [h1, one_smul] using hvi.symm

noncomputable def pair (Q : CoxFactor) : List Q.B → (Q.B →₀ ℝ) → (Q.B →₀ ℝ) → ℝ
  | [], _, _ => 0
  | s :: L, z, a => pair Q L z a - z s * a s -
      (∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * z j) * max (a s) 0

def Sup {Q : CoxFactor} (L : List Q.B) (z : Q.B →₀ ℝ) : Prop :=
  ∀ j, j ∉ L → z j = 0

lemma pair_congr (Q : CoxFactor) (L : List Q.B) {z z' a a' : Q.B →₀ ℝ}
    (hz : ∀ j ∈ L, z j = z' j) (ha : ∀ j ∈ L, a j = a' j) :
    pair Q L z a = pair Q L z' a' := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    have hzt : ∀ j ∈ L, z j = z' j := fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hat : ∀ j ∈ L, a j = a' j := fun j hj => ha j (List.mem_cons_of_mem _ hj)
    have he : (∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * z j) =
        ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * z' j :=
      Finset.sum_congr rfl fun j hj => by rw [hzt j (List.mem_toFinset.mp hj)]
    simp only [pair, ih hzt hat, he, hz s List.mem_cons_self, ha s List.mem_cons_self]

@[simp] lemma pair_zero_left (Q : CoxFactor) (L : List Q.B) (a : Q.B →₀ ℝ) :
    pair Q L 0 a = 0 := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [pair, ih]

private lemma pair_zero_right (Q : CoxFactor) (L : List Q.B) (z : Q.B →₀ ℝ) :
    pair Q L z 0 = 0 := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [pair, ih]

lemma pair_simple_left (Q : CoxFactor) (s : Q.B) (L : List Q.B) (a : Q.B →₀ ℝ)
    (hs : s ∉ L) : pair Q (s :: L) (simpleRoot s) a = -a s := by
  have h0 (j : Q.B) (hj : j ∈ L) : simpleRoot s j = 0 := by
    have hjs : j ≠ s := fun e => hs (e ▸ hj)
    simp [simpleRoot, Finsupp.single_eq_of_ne hjs]
  have ht : pair Q L (simpleRoot s) a = 0 :=
    (pair_congr Q L (z' := 0) (fun j hj => h0 j hj) (fun _ _ => rfl)).trans (pair_zero_left Q L a)
  have he : (∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * simpleRoot s j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [h0 j (List.mem_toFinset.mp hj), mul_zero]
  rw [pair, ht, he]
  simp [simpleRoot]

lemma pair_neg_simple_right (Q : CoxFactor) (s : Q.B) (L : List Q.B) (z : Q.B →₀ ℝ)
    (hs : s ∉ L) : pair Q (s :: L) z (-simpleRoot s) = z s := by
  have h0 (j : Q.B) (hj : j ∈ L) : (-simpleRoot s) j = 0 := by
    have hjs : j ≠ s := fun e => hs (e ▸ hj)
    simp [simpleRoot, Finsupp.single_eq_of_ne hjs]
  have ht : pair Q L z (-simpleRoot s) = 0 :=
    (pair_congr Q L (a' := 0) (fun _ _ => rfl) (fun j hj => h0 j hj)).trans (pair_zero_right Q L z)
  rw [pair, ht]
  norm_num [simpleRoot]

private lemma pair_append_one (Q : CoxFactor) (s : Q.B) (L : List Q.B) (z a : Q.B →₀ ℝ)
    (hn : L.Nodup) (hs : s ∉ L) :
    pair Q (L ++ [s]) z a = pair Q L z a - z s * (a s +
      ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * max (a j) 0) := by
  induction L with
  | nil => simp [pair]
  | cons i L ih =>
    have hiL := (List.nodup_cons.mp hn).1
    have hsL : s ∉ L := fun h => hs (List.mem_cons_of_mem i h)
    have hif : i ∉ L.toFinset := by simpa using hiL
    have hsf : s ∉ L.toFinset := by simpa using hsL
    have hset : (L ++ [s]).toFinset = insert s L.toFinset := by ext j; simp [or_comm]
    have hsym : Q.M.geometricForm (simpleRoot i) (simpleRoot s) =
        Q.M.geometricForm (simpleRoot s) (simpleRoot i) := Glue.geometricForm_comm _ _
    simp only [List.cons_append, pair, ih (List.nodup_cons.mp hn).2 hsL, List.toFinset_cons,
      hset, Finset.sum_insert hif, Finset.sum_insert hsf, hsym]
    ring

lemma pair_reflect_off (Q : CoxFactor) (s : Q.B) (z : Q.B →₀ ℝ) (j : Q.B) (hj : j ≠ s) :
    Q.cs.geometricRepresentation (Q.cs.simple s) z j = z j := by
  rw [Glue.geometricRepresentation_simple_apply]
  simp [simpleRoot, Finsupp.single_eq_of_ne hj]

lemma pair_reflect_at (Q : CoxFactor) (s : Q.B) (L : List Q.B) (z : Q.B →₀ ℝ)
    (hs : s ∉ L) (hz : Sup (Q := Q) (s :: L) z) :
    Q.cs.geometricRepresentation (Q.cs.simple s) z s = -z s -
      ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * z j := by
  have he : z = ∑ j ∈ (s :: L).toFinset, z j • simpleRoot j := by
    calc z = ∑ j : Q.B, z j • simpleRoot j := FanSelS1.fins_eq_sum_simpleRoot z
         _ = _ := (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
           rw [hz j (fun h => hj (List.mem_toFinset.mpr h)), zero_smul])).symm
  have hform : Q.M.geometricForm (simpleRoot s) z = z s +
      ∑ j ∈ L.toFinset, z j * Q.M.geometricForm (simpleRoot s) (simpleRoot j) := by
    conv_lhs => arg 2; rw [he]
    simp [List.toFinset_cons, Finset.sum_insert (show s ∉ L.toFinset by simpa using hs),
      map_sum, map_smul, Glue.geometricForm_simpleRoot_self]
  rw [Glue.geometricRepresentation_simple_apply, hform]
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    simpleRoot, Finsupp.single_eq_same, mul_one, mul_add, Finset.mul_sum]
  have hh : (∑ j ∈ L.toFinset, 2 * (z j * Q.M.geometricForm (Finsupp.single s 1) (Finsupp.single j 1))) =
      ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (Finsupp.single s 1) (Finsupp.single j 1)) * z j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hh]
  ring

lemma pair_rotate (Q : CoxFactor) (s : Q.B) (L : List Q.B) (z a : Q.B →₀ ℝ)
    (hn : (s :: L).Nodup) (ha : a ∈ aPos Q.cs) (hne : a ≠ -simpleRoot s)
    (hzs : Sup (Q := Q) (s :: L) z) (has : Sup (Q := Q) (s :: L) a) :
    pair Q (L ++ [s]) (Q.cs.geometricRepresentation (Q.cs.simple s) z) (FanSel.sigmaS Q.cs s a) =
      pair Q (s :: L) z a := by
  have hs := (List.nodup_cons.mp hn).1
  have hjne (j : Q.B) (hj : j ∈ L) : j ≠ s := fun e => hs (e ▸ hj)
  have hz (j : Q.B) (hj : j ∈ L) := pair_reflect_off Q s z j (hjne j hj)
  rw [pair_append_one Q s L _ _ (List.nodup_cons.mp hn).2 hs]
  rcases (FanSelS1.mem_aPos_iff a).mp ha with hp | ⟨k, rfl⟩
  · rw [FanSelMain.sigmaS_pos Q.cs s hp]
    have ha' (j : Q.B) (hj : j ∈ L) := pair_reflect_off Q s a j (hjne j hj)
    rw [pair_congr Q L hz ha', pair_reflect_at Q s L z hs hzs, pair_reflect_at Q s L a hs has]
    have he : (∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) *
        max (Q.cs.geometricRepresentation (Q.cs.simple s) a j) 0) =
        ∑ j ∈ L.toFinset, (2 * Q.M.geometricForm (simpleRoot s) (simpleRoot j)) * a j :=
      Finset.sum_congr rfl fun j hj => by
        rw [ha' j (List.mem_toFinset.mp hj), max_eq_left (hp.2 j)]
    rw [he, pair, max_eq_left (hp.2 s)]
    ring
  · have hks : k ≠ s := by rintro rfl; exact hne rfl
    rw [FanSelMain.sigmaS_neg_ne Q.cs hks, pair_congr Q L hz (fun _ _ => rfl)]
    have hm (j : Q.B) : max ((-simpleRoot k) j) 0 = 0 := by
      apply max_eq_right
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_nonpos]
      exact FanSelS1.isNonneg_single k j
    have hzero : (-simpleRoot k) s = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne hks.symm]
    simp only [pair, hm, mul_zero, Finset.sum_const_zero, hzero, max_self, add_zero, sub_zero]

open FanSel

private lemma cl_label {Q : CoxFactor} {L : List Q.B} {w : Q.G} {a : Q.B →₀ ℝ}
    (hs : Sortable Q.cs L w) (ha : a ∈ cl Q.cs L w) :
    a ∈ aPos Q.cs ∧ Sup (Q := Q) L a := by
  obtain ⟨h, h'⟩ := mem_aPosJ.mp (cl_subset_aPosJ Q.cs hs ha)
  exact ⟨h, fun j hj => h' j (by simpa using hj)⟩

private lemma reflect_twice (Q : CoxFactor) (s : Q.B) (z : Q.B →₀ ℝ) :
    Q.cs.geometricRepresentation (Q.cs.simple s) (Q.cs.geometricRepresentation (Q.cs.simple s) z) = z := by
  rw [← Module.End.mul_apply, ← map_mul, FanSelS1.simple_mul_simple, map_one, Module.End.one_apply]

private lemma reflect_sup (Q : CoxFactor) (s : Q.B) (L : List Q.B) {z : Q.B →₀ ℝ}
    (hz : Sup (Q := Q) (s :: L) z) :
    Sup (Q := Q) (L ++ [s]) (Q.cs.geometricRepresentation (Q.cs.simple s) z) := by
  intro j hj
  have hjs : j ≠ s := fun e => hj (by simp [e])
  rw [FanSelS1.FanSelS1Sub2.repr_simple_apply_ne Q.cs hjs]
  exact hz j (by simpa [or_comm] using hj)

private lemma tail_sup (Q : CoxFactor) {s : Q.B} {L : List Q.B} {z : Q.B →₀ ℝ}
    (hz : Sup (Q := Q) (s :: L) z) (h : z s = 0) : Sup (Q := Q) L z := by
  intro j hj
  by_cases e : j = s
  · simpa [e] using h
  · exact hz j (by simp [e, hj])

private lemma descent_label {Q : CoxFactor} {s : Q.B} {L : List Q.B} {w : Q.G}
    (hd : isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    {a : Q.B →₀ ℝ} (ha : a ∈ cl Q.cs (s :: L) w) :
    a ≠ -simpleRoot s ∧ 0 ≤ a s := by
  have hne : a ≠ -simpleRoot s := by
    intro e
    have hp := (cl_neg_simple_inParabolic Q.cs (s :: L) w hn hs s (by simp)).mp (e ▸ ha)
    exact (inParabolic_not_isLeftD Q.cs hp (Finset.notMem_erase s _)) hd
  refine ⟨hne, ?_⟩
  rcases (FanSelS1.mem_aPos_iff _).mp (cl_label hs ha).1 with hp | ⟨j, rfl⟩
  · exact hp.2 s
  · have hsj : s ≠ j := fun e => hne (by rw [e])
    simp [simpleRoot, Finsupp.single_eq_of_ne hsj]

private lemma rotate_label {Q : CoxFactor} {s : Q.B} {L : List Q.B} {w : Q.G}
    (hd : isLeftD Q.cs w s) (hs : Sortable Q.cs (s :: L) w)
    {a : Q.B →₀ ℝ} (ha : a ∈ cl Q.cs (s :: L) w) :
    sigmaS Q.cs s a ∈ cl Q.cs (L ++ [s]) (Q.cs.simple s * w) := by
  rw [cl_cons_pos Q.cs hd] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  rwa [sigmaS_invol_aPos Q.cs s (cl_label ((FanSelMain.Sortable_cons_pos Q.cs hd).mp hs) hb).1]

private lemma rotate_eval {Q : CoxFactor} {s : Q.B} {L : List Q.B} {w : Q.G}
    (hd : isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    {a z : Q.B →₀ ℝ} (ha : a ∈ cl Q.cs (s :: L) w) (hz : Sup (Q := Q) (s :: L) z) :
    pair Q (L ++ [s]) (Q.cs.geometricRepresentation (Q.cs.simple s) z) (sigmaS Q.cs s a) =
      pair Q (s :: L) z a :=
  pair_rotate Q s L z a hn (cl_label hs ha).1 (descent_label hd hn hs ha).1 hz (cl_label hs ha).2

private lemma tail_eval {Q : CoxFactor} {s : Q.B} {L : List Q.B} {w : Q.G}
    (hn : s ∉ L) (hs : Sortable Q.cs L w) {a : Q.B →₀ ℝ} (ha : a ∈ cl Q.cs L w) (z : Q.B →₀ ℝ) :
    pair Q (s :: L) z a = pair Q L z a := by
  simp [pair, (cl_label hs ha).2 s hn]

private lemma chart_separates (Q : CoxFactor) :
    ∀ (L : List Q.B) (w : Q.G), L.Nodup → Sortable Q.cs L w →
      ∀ z, Sup (Q := Q) L z → (∀ a ∈ cl Q.cs L w, pair Q L z a = 0) → z = 0 := by
  classical
  apply Sortable_induction Q.cs
  · intro w _ _ z hz _
    ext j; exact hz j (by simp)
  · intro s L w hd ih hn hs z hz he
    have hs' := (FanSelMain.Sortable_cons_pos Q.cs hd).mp hs
    have e := ih (nodup_append_singleton_of_nodup_cons hn) hs' _ (reflect_sup Q s L hz) (by
      intro b hb
      have ha : sigmaS Q.cs s b ∈ cl Q.cs (s :: L) w := by
        rw [cl_cons_pos Q.cs hd]; exact Finset.mem_image_of_mem _ hb
      have h := rotate_eval hd hn hs ha hz
      rw [sigmaS_invol_aPos Q.cs s (cl_label hs' hb).1] at h
      exact h.trans (he _ ha))
    have eq := congrArg (Q.cs.geometricRepresentation (Q.cs.simple s)) e
    simpa only [reflect_twice, map_zero] using eq
  · intro s L w hd ih hn hs z hz he
    have hn' := List.nodup_cons.mp hn
    have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
    rw [cl_cons_neg Q.cs hd] at he
    have h0 := he _ (Finset.mem_insert_self _ _)
    rw [pair_neg_simple_right Q s L z hn'.1] at h0
    apply ih hn'.2 hs' z (tail_sup Q hz h0)
    intro a ha
    exact (tail_eval hn'.1 hs' ha z).symm.trans (he _ (Finset.mem_insert_of_mem ha))

def Oriented (Q : CoxFactor) (I : List Q.B) (z : Q.B →₀ ℝ) : Prop :=
  (z ∈ positiveRoots Q.cs ∧ ∀ i ∈ I, z ≠ simpleRoot i) ∨ ∃ i ∈ I, z = -simpleRoot i

lemma orientation_coord (Q : CoxFactor) (s : Q.B) (I : List Q.B) (z : Q.B →₀ ℝ)
    (ho : Oriented Q I z) (hz : z ≠ -simpleRoot s) : 0 ≤ z s := by
  classical
  rcases ho with ⟨hp, _⟩ | ⟨i, _, rfl⟩
  · exact hp.2 s
  · have hsi : s ≠ i := by rintro rfl; exact hz rfl
    simp [simpleRoot, Finsupp.single_eq_of_ne hsi]

lemma orientation_restrict (Q : CoxFactor) (s : Q.B) (I : List Q.B) (z : Q.B →₀ ℝ)
    (ho : Oriented Q I z) (hs : I = [] ∨ ∃ J, I = s :: J) (hz : z s = 0) :
    Oriented Q I.tail z := by
  classical
  rcases hs with rfl | ⟨J, rfl⟩
  · exact ho
  · rcases ho with ⟨hp, hn⟩ | ⟨i, hi, he⟩
    · exact Or.inl ⟨hp, fun j hj => hn j (List.mem_cons_of_mem _ hj)⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · rw [he] at hz
        norm_num [simpleRoot] at hz
      · exact Or.inr ⟨i, hi, he⟩

lemma orientation_rotate (Q : CoxFactor) (s : Q.B) (I : List Q.B) (z : Q.B →₀ ℝ)
    (ho : Oriented Q I z) (hs : I = [] ∨ ∃ J, I = s :: J)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Commute (Q.cs.simple i) (Q.cs.simple j)) (hn : I.Nodup)
    (hne : z ≠ simpleRoot s) :
    Oriented Q I.tail (Q.cs.geometricRepresentation (Q.cs.simple s) z) := by
  classical
  rcases hs with rfl | ⟨J, rfl⟩
  · rcases ho with ⟨hp, _⟩ | ⟨i, hi, _⟩
    · exact Or.inl ⟨(FanSelS1.simple_apply_posRoot_of_ne Q.cs hp hne).1, by simp⟩
    · simp at hi
  · have hsj (j : Q.B) (hj : j ∈ J) : s ≠ j := by rintro rfl; exact (List.nodup_cons.mp hn).1 hj
    have hfix (j : Q.B) (hj : j ∈ J) :
        Q.cs.geometricRepresentation (Q.cs.simple s) (simpleRoot j) = simpleRoot j := by
      rw [Glue.geometricRepresentation_simple_apply, commute_simple_form_zero Q.cs (hsj _ hj)
        (hc _ List.mem_cons_self _ (List.mem_cons_of_mem _ hj)), mul_zero, zero_smul, sub_zero]
    rcases ho with ⟨hp, hex⟩ | ⟨i, hi, he⟩
    · refine Or.inl ⟨(FanSelS1.simple_apply_posRoot_of_ne Q.cs hp hne).1, ?_⟩
      intro j hj he
      apply hex j (List.mem_cons_of_mem _ hj)
      have e := congrArg (Q.cs.geometricRepresentation (Q.cs.simple s)) he
      rwa [← Module.End.mul_apply, ← map_mul, FanSelS1.simple_mul_simple, map_one,
        Module.End.one_apply, hfix j hj] at e
    · by_cases his : i = s
      · subst i
        have hspos : Q.cs.geometricRepresentation (Q.cs.simple s) (-simpleRoot s) = simpleRoot s := by
          rw [map_neg, Glue.geometricRepresentation_simple_apply, Glue.geometricForm_simpleRoot_self]
          module
        rw [he, hspos]
        exact Or.inl ⟨⟨Glue.simpleRoot_mem_roots Q.cs s, FanSelS1.isNonneg_single s⟩,
          fun j hj h => neg_simpleRoot_ne_of_ne (hsj j hj) (congrArg Neg.neg h)⟩
      · have hi' := (List.mem_cons.mp hi).resolve_left his
        exact Or.inr ⟨i, hi', by rw [he, map_neg, hfix i hi']⟩

lemma orientation_start (Q : CoxFactor) (z : Q.B →₀ ℝ) (hz : z ∈ positiveRoots Q.cs) :
    Oriented Q (LF Q.chi Finset.univ) (Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ false) z) := by
  classical
  have hza : z ∈ aPosJ Q.cs Finset.univ := by
    rw [aPosJ_univ]; exact (FanSelS1.mem_aPos_iff _).mpr (Or.inl hz)
  have hza' := tauJ_mem_aPosJ Q.chi Finset.univ false hza
  have hnos : ¬ ∃ i ∈ (Finset.univ : Finset Q.B), Q.chi.colour i ≠ false ∧ z = -simpleRoot i :=
    fun ⟨i, _, _, he⟩ => neg_simpleRoot_ne_pos hz i he
  rw [tauJ, if_neg hnos, aPosJ_univ] at hza'
  rcases (FanSelS1.mem_aPos_iff _).mp hza' with hp | ⟨i, he⟩
  · refine Or.inl ⟨hp, ?_⟩
    intro i hi he
    have hm := (mem_LF_iff Q.chi Finset.univ i).mp hi
    have e := congrArg (Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ false)) he
    rw [← Module.End.mul_apply, ← map_mul, prodJ_sq, map_one, Module.End.one_apply,
      prodJ_neg_simple_same Q.chi Finset.univ hm.1 hm.2] at e
    exact neg_simpleRoot_ne_pos hz i e
  · refine Or.inr ⟨i, (mem_LF_iff Q.chi Finset.univ i).mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    by_contra hcol
    have e := DFunLike.congr_fun he i
    rw [prodJ_coord_of_ne Q.chi Finset.univ false (fun h => hcol h.2)] at e
    have hnonneg := hz.2 i
    simp [simpleRoot] at e
    linarith

private lemma compat_tau_true (Q : CoxFactor) {a b : Q.B →₀ ℝ}
    (ha : a ∈ aPosJ Q.cs Finset.univ) (hb : b ∈ aPosJ Q.cs Finset.univ)
    (h : CompatJ Q.chi Finset.univ a b) :
    CompatJ Q.chi Finset.univ (tauJ Q.chi Finset.univ true a) (tauJ Q.chi Finset.univ true b) := by
  classical
  let J : Finset Q.B := Finset.univ
  have hstep (x y : Q.B →₀ ℝ) (hx : x ∈ aPosJ Q.cs J) (hy : y ∈ aPosJ Q.cs J)
      (hh : CompatJ Q.chi J (tauJ Q.chi J false x) (tauJ Q.chi J false y)) :
      CompatJ Q.chi J (tauJ Q.chi J true x) (tauJ Q.chi J true y) := by
    have hr := RphiJ_preserves_CompatJ Q.chi J (tauJ_mem_aPosJ Q.chi J false hx)
      (tauJ_mem_aPosJ Q.chi J false hy) hh
    simpa only [RphiJ, tauJ_invol Q.chi J false hx, tauJ_invol Q.chi J false hy] using hr
  have hbase (i : Q.B) (y : Q.B →₀ ℝ) (hy : y ∈ aPosJ Q.cs J) (hy0 : y i = 0)
      (ε : Bool) (hcol : Q.chi.colour i ≠ ε) :
      CompatJ Q.chi J (tauJ Q.chi J ε (-simpleRoot i)) (tauJ Q.chi J ε y) := by
    have hi : i ∈ J := Finset.mem_univ _
    refine ⟨0, i, hi, ?_, ?_⟩
    · change tauJ Q.chi J ε (-simpleRoot i) = -simpleRoot i
      exact if_pos ⟨i, hi, hcol, rfl⟩
    · change tauJ Q.chi J ε y i = 0
      rw [← T_PL_eq_tauJ Q.chi J ε hy, T_PL_apply, if_neg (fun h => hcol h.2), hy0]
  obtain ⟨k, i, _, he, hz⟩ := h
  induction k generalizing a b with
  | zero =>
    change a = -simpleRoot i at he
    change b i = 0 at hz
    subst a
    cases hc : Q.chi.colour i with
    | false => exact hbase i b hb hz true (by simp [hc])
    | true => exact hstep _ _ ha hb (hbase i b hb hz false (by simp [hc]))
  | succ k ih =>
    rw [Function.iterate_succ_apply] at he hz
    have hrec := ih (a := RphiJ Q.chi J a) (b := RphiJ Q.chi J b)
      (RphiJ_mem_aPosJ Q.chi J ha) (RphiJ_mem_aPosJ Q.chi J hb) he hz
    change CompatJ Q.chi J (tauJ Q.chi J true (RphiJ Q.chi J a))
      (tauJ Q.chi J true (RphiJ Q.chi J b)) at hrec
    apply hstep _ _ ha hb
    simpa only [RphiJ, tauJ_invol Q.chi J true (tauJ_mem_aPosJ Q.chi J false ha),
      tauJ_invol Q.chi J true (tauJ_mem_aPosJ Q.chi J false hb)] using hrec

lemma cluster_tau_true (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ∈ clusters Q) :
    isClusterS Q.chi Finset.univ (C.image (tauJ Q.chi Finset.univ true)) := by
  classical
  have hsort := sortable_cluster hC
  have hsub := isClusterS_subset_aPosJ hsort
  have hsub' : C.image (tauJ Q.chi Finset.univ true) ⊆ aPosJ Q.cs Finset.univ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact tauJ_mem_aPosJ Q.chi Finset.univ true (hsub hx)
  apply sortable_cluster
  refine Finset.mem_filter.mpr ⟨(mem_gammaC_iff Q.chi _).mpr ⟨by rwa [← aPosJ_univ], ?_⟩, ?_⟩
  · intro a ha b hb hab
    apply (CompatJ_univ_iff_Compat Q.chi (by rw [← aPosJ_univ]; exact hsub' ha)
      (by rw [← aPosJ_univ]; exact hsub' hb)).mp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    apply compat_tau_true Q (hsub hx) (hsub hy)
    exact (CompatJ_iff_exists_isClusterS Q.chi Finset.univ (hsub hx) (hsub hy)).mpr
      ⟨fun he => hab (congrArg _ he), C, hsort, hx, hy⟩
  · rw [Finset.card_image_of_injOn (fun _ hx _ hy h => tauJ_injOn Q.chi Finset.univ true
      (hsub hx) (hsub hy) h)]
    exact (Finset.mem_filter.mp hC).2

private def Witness (Q : CoxFactor) (I L : List Q.B) (w : Q.G) (z : Q.B →₀ ℝ) : Prop :=
  Oriented Q I z ∧ Sup (Q := Q) L z ∧ ∃ a ∈ cl Q.cs L w, 0 < pair Q L z a

private lemma prefix_step {B : Type} {I L : List B} {s : B} (hp : ∃ K, s :: L = I ++ K) :
    (I = [] ∨ ∃ J, I = s :: J) ∧ ∃ K, L = I.tail ++ K := by
  obtain ⟨K, hk⟩ := hp
  cases I with
  | nil => exact ⟨Or.inl rfl, L, rfl⟩
  | cons t J =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hk
    exact ⟨Or.inr ⟨J, rfl⟩, K, rfl⟩

private lemma witness_rotate {Q : CoxFactor} {s : Q.B} {I L : List Q.B} {w : Q.G}
    (hd : isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    (hp : ∃ K, s :: L = I ++ K) (hc : ∀ i ∈ I, ∀ j ∈ I, Commute (Q.cs.simple i) (Q.cs.simple j))
    {z : Q.B →₀ ℝ} (hz : Witness Q I (s :: L) w z) :
    Witness Q I.tail (L ++ [s]) (Q.cs.simple s * w) (Q.cs.geometricRepresentation (Q.cs.simple s) z) := by
  obtain ⟨ho, hz, a, ha, hpos⟩ := hz
  have hne : z ≠ simpleRoot s := by
    intro e; rw [e, pair_simple_left Q s L a (List.nodup_cons.mp hn).1] at hpos
    linarith [(descent_label hd hn hs ha).2]
  have hnI : I.Nodup := by
    obtain ⟨K, hK⟩ := hp; rw [hK] at hn; exact (List.nodup_append.mp hn).1
  exact ⟨orientation_rotate Q s I z ho (prefix_step hp).1 hc hnI hne, reflect_sup Q s L hz,
    sigmaS Q.cs s a, rotate_label hd hs ha, (rotate_eval hd hn hs ha hz).symm ▸ hpos⟩

private lemma witness_coord {Q : CoxFactor} {s : Q.B} {I L : List Q.B} {w : Q.G}
    (hd : ¬isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    {z : Q.B →₀ ℝ} (hz : Witness Q I (s :: L) w z) : 0 ≤ z s := by
  obtain ⟨ho, _, a, ha, he⟩ := hz
  apply orientation_coord Q s I z ho
  rintro rfl
  have hns := (List.nodup_cons.mp hn).1
  have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
  rw [cl_cons_neg Q.cs hd, Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · rw [pair_neg_simple_right Q s L _ hns] at he
    norm_num [simpleRoot] at he
  · rw [tail_eval hns hs' ha] at he
    have heq : pair Q L (-simpleRoot s) a = pair Q L 0 a := by
      apply pair_congr Q L _ (fun j _ => rfl)
      intro j hj
      simp [simpleRoot, Finsupp.single_eq_of_ne (show j ≠ s from fun e => hns (e ▸ hj))]
    simpa [heq] using he

private lemma witness_tail {Q : CoxFactor} {s : Q.B} {I L : List Q.B} {w : Q.G}
    (hd : ¬isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    (hp : ∃ K, s :: L = I ++ K) {z : Q.B →₀ ℝ} (hz : Witness Q I (s :: L) w z)
    (h0 : z s = 0) : Witness Q I.tail L w z := by
  obtain ⟨ho, hsup, a, ha, he⟩ := hz
  refine ⟨orientation_restrict Q s I z ho (prefix_step hp).1 h0, tail_sup Q hsup h0, a, ?_⟩
  have hns := (List.nodup_cons.mp hn).1
  have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
  rw [cl_cons_neg Q.cs hd, Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · rw [pair_neg_simple_right Q s L _ hns, h0] at he; exact he.false.elim
  · exact ⟨ha, (tail_eval hns hs' ha z) ▸ he⟩

private lemma head_wall {Q : CoxFactor} {s : Q.B} {I L : List Q.B} {w : Q.G}
    (hd : ¬isLeftD Q.cs w s) (hn : (s :: L).Nodup) (hs : Sortable Q.cs (s :: L) w)
    {d : Q.B →₀ ℝ} (hdw : Witness Q I (s :: L) w d)
    (hzero : ∀ a ∈ cl Q.cs (s :: L) w, a ≠ -simpleRoot s → pair Q (s :: L) d a = 0) :
    d = simpleRoot s := by
  classical
  have hn' := List.nodup_cons.mp hn
  have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
  obtain ⟨a, ha, hpos⟩ := hdw.2.2
  have hds : 0 < d s := by
    by_cases ea : a = -simpleRoot s
    · rwa [ea, pair_neg_simple_right Q s L d hn'.1] at hpos
    · rw [hzero a ha ea] at hpos; exact hpos.false.elim
  let z := d - d s • simpleRoot s
  have hzs (j : Q.B) (hj : j ≠ s) : z j = d j := by
    simp [z, simpleRoot, Finsupp.single_eq_of_ne hj]
  have hzt : Sup (Q := Q) L z := by
    intro j hj
    by_cases ej : j = s
    · simp [z, ej, simpleRoot]
    · exact (hzs j ej).trans (hdw.2.1 j (by simp [hj, ej]))
  have heq := chart_separates Q L w hn'.2 hs' z hzt (by
    intro b hb
    have hb0 := (cl_label hs' hb).2 s hn'.1
    have eb : b ≠ -simpleRoot s := by intro e; simp [e, simpleRoot] at hb0
    have hb' : b ∈ cl Q.cs (s :: L) w := by rw [cl_cons_neg Q.cs hd]; exact Finset.mem_insert_of_mem hb
    calc pair Q L z b = pair Q L d b := pair_congr Q L (fun j hj => hzs j (fun e => hn'.1 (e ▸ hj))) (fun _ _ => rfl)
         _ = _ := (tail_eval hn'.1 hs' hb d).symm.trans (hzero b hb' eb))
  have deq : d = d s • simpleRoot s := sub_eq_zero.mp heq
  have dr : d ∈ roots Q.cs := by
    rcases hdw.1 with ⟨hh, _⟩ | ⟨i, _, e⟩
    · exact hh.1
    · rw [e]; exact (Glue.neg_mem_roots_iff Q.cs _).mpr (Glue.simpleRoot_mem_roots Q.cs i)
  have one := FanSelS1.root_form_self_eq_one Q.cs dr
  conv_lhs at one => rw [deq]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self, mul_one] at one
  have h1 : d s = 1 := by nlinarith
  simpa only [h1, one_smul] using deq

private lemma chart_atomic (Q : CoxFactor) :
    ∀ (L : List Q.B) (w : Q.G), L.Nodup → Sortable Q.cs L w → ∀ I, (∃ K, L = I ++ K) →
      (∀ i ∈ I, ∀ j ∈ I, Commute (Q.cs.simple i) (Q.cs.simple j)) →
      ∀ (d u v p : Q.B →₀ ℝ) (k : ℝ), 0 < k → Witness Q I L w d →
      Witness Q I L w u → Witness Q I L w v → p ∈ cl Q.cs L w →
      (∀ a ∈ cl Q.cs L w, a ≠ p → pair Q L d a = 0) → d = u + k • v → d = v := by
  classical
  apply Sortable_induction Q.cs
  · intro w _ _ I _ _ d u v p k hk dd du dv hmem
    rw [cl_nil] at hmem; exact (Finset.notMem_empty _ hmem).elim
  · intro s L w hd ih hn hs I hp hc d u v p k hk dd du dv hm hz he
    have hs' := (FanSelMain.Sortable_cons_pos Q.cs hd).mp hs
    obtain ⟨K, hK⟩ := (prefix_step hp).2
    have e := ih (nodup_append_singleton_of_nodup_cons hn) hs' I.tail
      ⟨K ++ [s], by conv_lhs => rw [hK]; simp only [List.append_assoc]⟩
      (fun i hi j hj => hc i (List.mem_of_mem_tail hi) j (List.mem_of_mem_tail hj)) _ _ _
      (sigmaS Q.cs s p) k hk (witness_rotate hd hn hs hp hc dd) (witness_rotate hd hn hs hp hc du)
      (witness_rotate hd hn hs hp hc dv) (rotate_label hd hs hm) (by
        intro b hb hne
        have hb' : sigmaS Q.cs s b ∈ cl Q.cs (s :: L) w := by
          rw [cl_cons_pos Q.cs hd]; exact Finset.mem_image_of_mem _ hb
        have hbb := sigmaS_invol_aPos Q.cs s (cl_label hs' hb).1
        have hbp : sigmaS Q.cs s b ≠ p := fun e => hne (hbb.symm.trans (congrArg _ e))
        have eq := rotate_eval hd hn hs hb' dd.2.1
        rw [hbb] at eq; exact eq.trans (hz _ hb' hbp)) (by rw [he, map_add, map_smul])
    simpa only [reflect_twice] using congrArg (Q.cs.geometricRepresentation (Q.cs.simple s)) e
  · intro s L w hd ih hn hs I hp hc d u v p k hk dd du dv hm hz he
    have hn' := List.nodup_cons.mp hn
    have hs' := ((FanSelMain.Sortable_cons_neg Q.cs hd).mp hs).2
    have hin : -simpleRoot s ∈ cl Q.cs (s :: L) w := by rw [cl_cons_neg Q.cs hd]; exact Finset.mem_insert_self _ _
    by_cases ep : p = -simpleRoot s
    · subst p
      have ed := head_wall hd hn hs dd hz
      have hI : I = [] := by
        rcases (prefix_step hp).1 with h | ⟨J, rfl⟩
        · exact h
        · exfalso
          rcases dd.1 with ⟨_, hx⟩ | ⟨j, _, ej⟩
          · exact hx s (by simp) ed
          · exact neg_simpleRoot_ne_pos (cs := Q.cs) ⟨Glue.simpleRoot_mem_roots Q.cs s, FanSelS1.isNonneg_single s⟩ j (ed.symm.trans ej)
      have pos {z} (hh : Witness Q I (s :: L) w z) : z ∈ positiveRoots Q.cs := by
        rcases hh.1 with ⟨hz, _⟩ | ⟨j, hj, _⟩
        · exact hz
        · simp [hI] at hj
      rw [ed] at he ⊢
      exact atomic_simple Q s (pos du) (pos dv) hk he
    · have dz := hz _ hin (Ne.symm ep)
      rw [pair_neg_simple_right Q s L d hn'.1] at dz
      have hcoord := DFunLike.congr_fun he s
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, dz] at hcoord
      have u0 := witness_coord hd hn hs du
      have v0 := witness_coord hd hn hs dv
      have vz : v s = 0 := by nlinarith
      have uz : u s = 0 := by linarith [show k * v s = 0 by rw [vz, mul_zero]]
      rw [cl_cons_neg Q.cs hd, Finset.mem_insert] at hm
      apply ih hn'.2 hs' I.tail (prefix_step hp).2
        (fun i hi j hj => hc i (List.mem_of_mem_tail hi) j (List.mem_of_mem_tail hj)) d u v p k hk
        (witness_tail hd hn hs hp dd dz) (witness_tail hd hn hs hp du uz) (witness_tail hd hn hs hp dv vz)
        (hm.resolve_left ep) _ he
      intro b hb hbp
      have hb' : b ∈ cl Q.cs (s :: L) w := by rw [cl_cons_neg Q.cs hd]; exact Finset.mem_insert_of_mem hb
      exact (tail_eval hn'.1 hs' hb d).symm.trans (hz b hb' hbp)

private noncomputable def bridgeG (Q : CoxFactor) (i j : Q.B) : ℝ :=
  2 * Q.M.geometricForm (simpleRoot i) (simpleRoot j)

private lemma bridge_prepend (Q : CoxFactor) (z b : Q.B →₀ ℝ) (ε : Bool) (V : List Q.B) :
    ∀ U : List Q.B, U.Nodup → (∀ i ∈ U, Q.chi.colour i = ε) →
    pair Q (U ++ V) z b = pair Q V z b - ∑ i ∈ U.toFinset,
      (z i * b i + (∑ j ∈ V.toFinset, bridgeG Q i j * z j) * max (b i) 0) := by
  classical
  intro U
  induction U with
  | nil => simp
  | cons s U ih =>
    intro hn hc
    obtain ⟨hs, hu⟩ := List.nodup_cons.mp hn
    have hcU : ∀ i ∈ U, Q.chi.colour i = ε := fun i hi => hc i (List.mem_cons_of_mem _ hi)
    have hz : (∑ j ∈ (U ++ V).toFinset, bridgeG Q s j * z j) =
        ∑ j ∈ V.toFinset, bridgeG Q s j * z j := by
      symm
      apply Finset.sum_subset
      · intro j hj
        exact List.mem_toFinset.mpr (List.mem_append.mpr (.inr (List.mem_toFinset.mp hj)))
      · intro j hj hjV
        have hjU := (List.mem_append.mp (List.mem_toFinset.mp hj)).resolve_right
          (fun h => hjV (List.mem_toFinset.mpr h))
        have hsj : s ≠ j := fun h => hs (h ▸ hjU)
        simp [bridgeG, commute_simple_form_zero Q.cs hsj
          (Q.chi.comm s j ((hc s List.mem_cons_self).trans (hcU j hjU).symm))]
    change pair Q (U ++ V) z b - z s * b s -
      (∑ j ∈ (U ++ V).toFinset, bridgeG Q s j * z j) * max (b s) 0 = _
    rw [ih hu hcU, hz, List.toFinset_cons, Finset.sum_insert (by simpa using hs)]
    ring

private lemma bridge_colour_chart (Q : CoxFactor) (z a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    pair Q (LJ Q.chi Finset.univ) z (tauJ Q.chi Finset.univ true a) =
      (∑ j ∈ (LT Q.chi Finset.univ).toFinset, z j * a j) -
      (∑ i ∈ (LF Q.chi Finset.univ).toFinset, z i * a i) := by
  classical
  let F := LF Q.chi Finset.univ
  let P := LT Q.chi Finset.univ
  let b := tauJ Q.chi Finset.univ true a
  have hf (i : Q.B) : i ∈ F ↔ Q.chi.colour i = false := by simp [F, mem_LF_iff]
  have hp (i : Q.B) : i ∈ P ↔ Q.chi.colour i = true := by simp [P, mem_LT_iff]
  have he : T_PL Q.chi Finset.univ true a = b := T_PL_eq_tauJ Q.chi Finset.univ true
    (by rwa [aPosJ_univ])
  have bf (i : Q.B) (hi : i ∈ F.toFinset) : b i = a i := by
    rw [← he, T_PL_apply]
    simp [(hf i).mp (List.mem_toFinset.mp hi)]
  have bp (j : Q.B) (hj : j ∈ P.toFinset) :
      b j = -a j - ∑ i ∈ F.toFinset, bridgeG Q j i * max (a i) 0 := by
    have hj' := (hp j).mp (List.mem_toFinset.mp hj)
    rw [← he, T_PL_apply]
    simp only [Finset.mem_univ, hj', and_self, ↓reduceIte, true_and]
    congr 1
    symm
    apply Finset.sum_subset
    · intro i hi
      have hh := (hf i).mp (List.mem_toFinset.mp hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by subst i; rw [hj'] at hh; contradiction⟩
    · intro i hi hnot
      have hc : Q.chi.colour i = true := by
        cases h : Q.chi.colour i with
        | false => exact False.elim (hnot (List.mem_toFinset.mpr ((hf i).mpr h)))
        | true => rfl
      simp [bridgeG, commute_simple_form_zero Q.cs (Finset.mem_filter.mp hi).2.symm
        (Q.chi.comm j i (hj'.trans hc.symm))]
  have hP : pair Q P z b = -(∑ j ∈ P.toFinset, z j * b j) := by
    have h := bridge_prepend Q z b true [] P (LT_nodup Q.chi _) (fun i hi => (hp i).mp hi)
    simpa [pair] using h
  have hF := bridge_prepend Q z b false P F (LF_nodup Q.chi _) (fun i hi => (hf i).mp hi)
  change pair Q (F ++ P) z b = (∑ j ∈ P.toFinset, z j * a j) - ∑ i ∈ F.toFinset, z i * a i
  rw [hF, hP]
  have sf : (∑ i ∈ F.toFinset, (z i * b i + (∑ j ∈ P.toFinset, bridgeG Q i j * z j) * max (b i) 0)) =
      (∑ i ∈ F.toFinset, z i * a i) +
      ∑ i ∈ F.toFinset, ∑ j ∈ P.toFinset, bridgeG Q i j * z j * max (a i) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [bf i hi, Finset.sum_mul]
  have sp : (∑ j ∈ P.toFinset, z j * b j) = -(∑ j ∈ P.toFinset, z j * a j) -
      ∑ i ∈ F.toFinset, ∑ j ∈ P.toFinset, bridgeG Q i j * z j * max (a i) 0 := by
    rw [Finset.sum_comm (s := F.toFinset), ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [bp j hj, mul_sub, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : bridgeG Q j i = bridgeG Q i j := by unfold bridgeG; rw [Glue.geometricForm_comm]
    rw [hs]; ring
  rw [sf, sp]; ring

lemma pair_initial (Q : CoxFactor) (z a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    pair Q (LJ Q.chi Finset.univ) (Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ false) z)
      (tauJ Q.chi Finset.univ true a) = 2 * fm Q z (xv Q.chi a) := by
  classical
  let F := (LF Q.chi Finset.univ).toFinset
  let P := (LT Q.chi Finset.univ).toFinset
  let f := prodJ Q.chi Finset.univ false
  let t := prodJ Q.chi Finset.univ true
  let x := xv Q.chi a
  let y := Q.cs.geometricRepresentation f x
  let w := Q.cs.geometricRepresentation f z
  have hf (i : Q.B) : i ∈ F ↔ Q.chi.colour i = false := by simp [F, mem_LF_iff]
  have hp (i : Q.B) : i ∈ P ↔ Q.chi.colour i = true := by simp [P, mem_LT_iff]
  have hy : Q.cs.geometricRepresentation f y = x := by
    dsimp only [y]
    rw [← Module.End.mul_apply, ← map_mul, prodJ_sq, map_one, Module.End.one_apply]
  have haeq : x - Q.cs.geometricRepresentation t y = a := by
    dsimp only [x, y, t, f]
    rw [← Module.End.mul_apply, ← map_mul, prodJ_univ, prodJ_univ, xv_spec]
  have cp (i : Q.B) (hi : i ∈ P) : 2 * Q.M.geometricForm (simpleRoot i) y = a i := by
    have hc := (hp i).mp hi
    have hyx : y i = x i := prodJ_coord_of_ne Q.chi Finset.univ false (by simp [hc]) x
    have he := DFunLike.congr_fun haeq i
    change x i - Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ true) y i = a i at he
    rw [prodJ_coord_of_mem Q.chi _ (Finset.mem_univ _) hc y] at he
    linarith
  have cf (i : Q.B) (hi : i ∈ F) : 2 * Q.M.geometricForm (simpleRoot i) y = -a i := by
    have hc := (hf i).mp hi
    have hty : Q.cs.geometricRepresentation t y i = y i :=
      prodJ_coord_of_ne Q.chi Finset.univ true (by simp [hc]) y
    have hx := DFunLike.congr_fun hy i
    change Q.cs.geometricRepresentation (prodJ Q.chi Finset.univ false) y i = x i at hx
    rw [prodJ_coord_of_mem Q.chi _ (Finset.mem_univ _) hc y] at hx
    have he := DFunLike.congr_fun haeq i
    change x i - Q.cs.geometricRepresentation t y i = a i at he
    rw [hty] at he
    linarith
  have hu : P ∪ F = Finset.univ := by
    ext i; simp only [Finset.mem_union, hp, hf, Finset.mem_univ, iff_true]; cases Q.chi.colour i <;> simp
  have hd : Disjoint P F := Finset.disjoint_left.mpr fun i hi hj =>
    Bool.noConfusion (((hp i).mp hi).symm.trans ((hf i).mp hj))
  rw [bridge_colour_chart Q _ _ ha]
  change (∑ i ∈ P, w i * a i) - (∑ i ∈ F, w i * a i) = 2 * Q.M.geometricForm z x
  have hw : Q.M.geometricForm w y = Q.M.geometricForm z x := by
    dsimp only [w, y]
    rw [Glue.geometricForm_geometricRepresentation]
  rw [← hw, F72.Prim.form_expand, Finset.mul_sum, ← hu, Finset.sum_union hd]
  have h1 : (∑ i ∈ P, 2 * (w i * Q.M.geometricForm (simpleRoot i) y)) = ∑ i ∈ P, w i * a i :=
    Finset.sum_congr rfl fun i hi => by rw [← cp i hi]; ring
  have h2 : (∑ i ∈ F, 2 * (w i * Q.M.geometricForm (simpleRoot i) y)) = -(∑ i ∈ F, w i * a i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      calc 2 * (w i * Q.M.geometricForm (simpleRoot i) y) =
          w i * (2 * Q.M.geometricForm (simpleRoot i) y) := by ring
        _ = _ := by rw [cf i hi]; ring
  rw [h1, h2]; ring

lemma selected_wall_indecomposable (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (h : IsSel Q T C)
    (a : Q.B →₀ ℝ) (ha : a ∈ C \ T) (u : Q.B →₀ ℝ) (hu : u ∈ positiveRoots Q.cs)
    (v : Q.B →₀ ℝ) (hv : v ∈ positiveRoots Q.cs) (k : ℝ) (hk : 0 < k)
    (huT : ∀ b ∈ T, fm Q u (xv Q.chi b) = 0) (hvT : ∀ b ∈ T, fm Q v (xv Q.chi b) = 0)
    (he : wallRoot Q C a = u + k • v) : wallRoot Q C a = v := by
  classical
  let J : Finset Q.B := Finset.univ
  let L := LJ Q.chi J
  let I := LF Q.chi J
  let f := Q.cs.geometricRepresentation (prodJ Q.chi J false)
  let t := tauJ Q.chi J true
  let d := wallRoot Q C a
  obtain ⟨w, hw, hcl⟩ := cluster_tau_true Q C h.1
  have sub (b) (hb : b ∈ C) : b ∈ aPos Q.cs := (mem_gammaC_iff Q.chi C).mp (Finset.mem_filter.mp h.1).1 |>.1 hb
  have mem (b) (hb : b ∈ C) : t b ∈ cl Q.cs L w := hcl ▸ Finset.mem_image_of_mem t hb
  have witness (z : Q.B →₀ ℝ) (hz : z ∈ positiveRoots Q.cs)
      (hp : ∃ b ∈ C, 0 < fm Q z (xv Q.chi b)) : Witness Q I L w (f z) := by
    obtain ⟨b, hb, hpos⟩ := hp
    refine ⟨orientation_start Q z hz, ?_, t b, mem b hb, ?_⟩
    · intro j hj
      exact (hj (List.mem_toFinset.mp (by rw [show L.toFinset = J from LJ_toFinset _ _]; exact Finset.mem_univ _))).elim
    · exact (pair_initial Q z b (sub b hb)).symm ▸ (mul_pos (by norm_num : (0 : ℝ) < 2) hpos)
  obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
  have spec := wallRoot_spec Q C h.1 a haC
  have wp (z : Q.B →₀ ℝ) (hz : z ∈ positiveRoots Q.cs) (hzT : ∀ b ∈ T, fm Q z (xv Q.chi b) = 0) :
      Witness Q I L w (f z) := by
    obtain ⟨b, hb, hpos⟩ := positive_somewhere Q h hz hzT
    exact witness z hz ⟨b, (Finset.mem_sdiff.mp hb).1, hpos⟩
  have eq := chart_atomic Q L w (LJ_nodup Q.chi J) hw I ⟨LT Q.chi J, rfl⟩
    (fun i hi j hj => Q.chi.comm i j (((mem_LF_iff Q.chi J i).mp hi).2.trans ((mem_LF_iff Q.chi J j).mp hj).2.symm))
    (f d) (f u) (f v) (t a) k hk (witness d spec.1 ⟨a, haC, h.2.2 a haC haT⟩)
    (wp u hu huT) (wp v hv hvT) (mem a haC) (by
      intro y hy hyne
      rw [← hcl] at hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [pair_initial Q d b (sub b hb)]
      change 2 * fm Q (wallRoot Q C a) _ = 0
      rw [spec.2.1 b hb (fun e => hyne (congrArg t e)), mul_zero]) (by
        dsimp only [d]; rw [he, map_add, map_smul])
  have cancel (z) : f (f z) = z := by
    dsimp only [f]; rw [← Module.End.mul_apply, ← map_mul, prodJ_sq, map_one, Module.End.one_apply]
  simpa only [cancel] using congrArg f eq

end FanLemmaSAux

/-- the walls of `σ_{C_T}` through `σ_T` are the canonical
simple roots of `Q_T = Stab(σ_T)`: every positive root orthogonal to `σ_T` is a nonnegative combination of the wall
roots of `C_T` opposite the vertices `a ∈ C_T \ T`. -/
theorem lemmaS (Q : CoxFactor) (T C : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (h : IsSel Q T C)
    (β : Q.B →₀ ℝ) (hβ : β ∈ positiveRoots Q.cs) (hperp : ∀ a ∈ T, fm Q β (xv Q.chi a) = 0) :
    ∃ c : (Q.B →₀ ℝ) → ℝ, (∀ a, 0 ≤ c a) ∧ β = ∑ a ∈ C \ T, c a • wallRoot Q C a := by
  exact FanLemmaSAux.nonnegative_coordinates Q T C h β hβ hperp (FanLemmaSAux.selected_wall_indecomposable Q T C h)

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FanOrderAux

abbrev V (Q : CoxFactor) := Q.B →₀ ℝ

def Supported (Q : CoxFactor) (f : V Q → ℝ) : Prop :=
  ∀ C ∈ clusters Q, ∃ l : V Q →ₗ[ℝ] ℝ,
    (∀ a ∈ aPos Q.cs, l a ≤ f a) ∧ ∀ a ∈ C, l a = f a

def DC (Q : CoxFactor) (f : V Q → ℝ) : Prop :=
  ∃ g h : V Q → ℝ, Supported Q g ∧ Supported Q h ∧ ∀ a ∈ aPos Q.cs, f a = g a - h a

variable {Q : CoxFactor} {f g : V Q → ℝ}

lemma supported_lin (l : V Q →ₗ[ℝ] ℝ) : Supported Q l :=
  fun _ _ => ⟨l, fun _ _ => le_rfl, fun _ _ => rfl⟩

lemma supported_add (hf : Supported Q f) (hg : Supported Q g) :
    Supported Q (fun a => f a + g a) := by
  intro C hC
  obtain ⟨l, hl, el⟩ := hf C hC
  obtain ⟨m, hm, em⟩ := hg C hC
  exact ⟨l + m, fun a ha => add_le_add (hl a ha) (hm a ha),
    fun a ha => congrArg₂ (· + ·) (el a ha) (em a ha)⟩

lemma supported_mul (hf : Supported Q f) (r : ℝ) (hr : 0 ≤ r) :
    Supported Q (fun a => r * f a) := by
  intro C hC
  obtain ⟨l, hl, el⟩ := hf C hC
  exact ⟨r • l, fun a ha => mul_le_mul_of_nonneg_left (hl a ha) hr,
    fun a ha => congrArg (r * ·) (el a ha)⟩

lemma dc_congr (hf : DC Q f) (he : ∀ a ∈ aPos Q.cs, g a = f a) : DC Q g := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  exact ⟨u, v, hu, hv, fun a ha => (he a ha).trans (e a ha)⟩

lemma dc_lin (l : V Q →ₗ[ℝ] ℝ) : DC Q l :=
  ⟨l, 0, supported_lin l, supported_lin (0 : V Q →ₗ[ℝ] ℝ), fun _ _ => (sub_zero _).symm⟩

lemma dc_neg (hf : DC Q f) : DC Q (fun a => -f a) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  exact ⟨v, u, hv, hu, fun a ha => by dsimp only; rw [e a ha]; ring⟩

lemma dc_add (hf : DC Q f) (hg : DC Q g) : DC Q (fun a => f a + g a) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  obtain ⟨u', v', hu', hv', e'⟩ := hg
  exact ⟨_, _, supported_add hu hu', supported_add hv hv', fun a ha => by
    dsimp only; rw [e a ha, e' a ha]; ring⟩

lemma dc_mul (r : ℝ) (hf : DC Q f) : DC Q (fun a => r * f a) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  rcases le_total 0 r with hr | hr
  · exact ⟨_, _, supported_mul hu r hr, supported_mul hv r hr, fun a ha => by
      dsimp only; rw [e a ha]; ring⟩
  · exact ⟨_, _, supported_mul hv (-r) (neg_nonneg.mpr hr), supported_mul hu (-r) (neg_nonneg.mpr hr),
      fun a ha => by dsimp only; rw [e a ha]; ring⟩

lemma dc_sum {ι : Type*} (s : Finset ι) (u : ι → V Q → ℝ) (hu : ∀ i ∈ s, DC Q (u i)) :
    DC Q (fun a => ∑ i ∈ s, u i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact dc_lin (0 : V Q →ₗ[ℝ] ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact dc_add (hu i (Finset.mem_insert_self ..)) (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

def Coherent (Q : CoxFactor) (f : V Q → ℝ) : Prop :=
  ∀ C ∈ clusters Q, (∀ a ∈ C, 0 ≤ f a) ∨ (∀ a ∈ C, f a ≤ 0)

lemma dc_max (hf : DC Q f) (hs : Coherent Q f) : DC Q (fun a => max (f a) 0) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf
  refine ⟨fun a => max (u a) (v a), v, ?_, hv, fun a ha => ?_⟩
  · intro C hC
    have hsub := ((gammaC_mem_iff Q.chi C).mp (Finset.mem_filter.mp hC).1).1
    rcases hs C hC with hp | hn
    · obtain ⟨l, hl, el⟩ := hu C hC
      exact ⟨l, fun a ha => (hl a ha).trans (le_max_left ..), fun a ha => by
        dsimp only; rw [el a ha, max_eq_left]; linarith [hp a ha, e a (hsub ha)]⟩
    · obtain ⟨l, hl, el⟩ := hv C hC
      exact ⟨l, fun a ha => (hl a ha).trans (le_max_right ..), fun a ha => by
        dsimp only; rw [el a ha, max_eq_right]; linarith [hn a ha, e a (hsub ha)]⟩
  · dsimp only; rw [e a ha]
    rcases le_total (u a) (v a) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left h]

lemma sign_coord (χ : Bicolouring Q.cs) {C : Finset (V Q)} (hC : C ∈ gammaC χ) (i : Q.B) :
    (∀ a ∈ C, 0 ≤ a i) ∨ (∀ a ∈ C, a i ≤ 0) := by
  classical
  obtain ⟨hsub, hcomp⟩ := (gammaC_mem_iff χ C).mp hC
  by_cases hi : -simpleRoot i ∈ C
  · right; intro a ha
    by_cases e : a = -simpleRoot i
    · simp [e, simpleRoot]
    have hab := (FanSelMain.CompatJ_univ_iff_Compat χ (hsub hi) (hsub ha)).mpr
      (hcomp _ hi _ ha (Ne.symm e))
    exact (FanSelMain.compatJ_neg_simple χ Finset.univ (Finset.mem_univ i)
      (by rw [FanSelMain.aPosJ_univ]; exact hsub ha) hab).le
  · left; intro a ha
    rcases (aPos_mem_iff a).mp (hsub ha) with h | ⟨j, rfl⟩
    · exact h.2 i
    · have hne : i ≠ j := fun e => hi (e ▸ ha)
      simp [simpleRoot, Finsupp.single_eq_of_ne hne]

lemma coherent_image (χ : Bicolouring Q.cs) (p : V Q → V Q)
    (hp : ∀ C ∈ clusters Q, C.image p ∈ gammaC χ) (i : Q.B) :
    Coherent Q (fun a => p a i) := by
  intro C hC
  rcases sign_coord χ (hp C hC) i with h | h
  · exact Or.inl fun a ha => h _ (Finset.mem_image_of_mem _ ha)
  · exact Or.inr fun a ha => h _ (Finset.mem_image_of_mem _ ha)

lemma half_step (χ : Bicolouring Q.cs) (p : V Q → V Q)
    (ha : ∀ a ∈ aPos Q.cs, p a ∈ aPos Q.cs)
    (hc : ∀ C ∈ clusters Q, C.image p ∈ gammaC χ)
    (hd : ∀ i, DC Q (fun a => p a i)) (i : Q.B) :
    DC Q (fun a => sigmaMinus χ (p a) i) := by
  classical
  let S := Finset.univ.filter (fun j : Q.B => j ∈ (Finset.univ : Finset Q.B) ∧ j ≠ i)
  have hform (a : V Q) (ham : a ∈ aPos Q.cs) :
      sigmaMinus χ (p a) = FanSelMain.T_PL χ Finset.univ false (p a) := by
    rw [FanSelMain.T_PL_eq_tauJ χ Finset.univ false (by rw [FanSelMain.aPosJ_univ]; exact ha a ham)]
    simp [sigmaMinus, FanSelMain.tauJ, FanSelMain.prodJ_univ]
  by_cases hi : χ.colour i = false
  · have hsum := dc_sum S (fun j a => 2 * Q.M.geometricForm (simpleRoot i) (simpleRoot j) * max (p a j) 0)
      (fun j _ => dc_mul _ (dc_max (hd j) (coherent_image χ p hc j)))
    apply dc_congr (dc_add (dc_neg (hd i)) (dc_neg hsum))
    intro a ham
    rw [hform a ham, FanSelMain.T_PL_apply]
    simp [hi, S, sub_eq_add_neg]
  · apply dc_congr (hd i)
    intro a ham
    rw [hform a ham, FanSelMain.T_PL_apply]
    simp [hi]

lemma iterate_image (Q : CoxFactor) (k : ℕ) (C : Finset (V Q)) (hC : C ∈ clusters Q) :
    C.image (Rphi Q.chi)^[k] ∈ clusters Q := by
  induction k with
  | zero => simpa using hC
  | succ k ih =>
    have he : (Rphi Q.chi)^[k + 1] = Rphi Q.chi ∘ (Rphi Q.chi)^[k] :=
      funext (Function.iterate_succ_apply' _ _)
    simpa only [he, Finset.image_image] using Rphi_clusters Q ih

lemma dc_iterate (Q : CoxFactor) (k : ℕ) (i : Q.B) :
    DC Q (fun a => ((Rphi Q.chi)^[k] a) i) := by
  induction k generalizing i with
  | zero => exact dc_lin (Finsupp.lapply i)
  | succ k ih =>
    let p := (Rphi Q.chi)^[k]
    have ha : ∀ a ∈ aPos Q.cs, p a ∈ aPos Q.cs := fun _ h => Rphi_iter_mem_aPos Q.chi k h
    have hc : ∀ C ∈ clusters Q, C.image p ∈ gammaC Q.chi := fun C hC =>
      (Finset.mem_filter.mp (iterate_image Q k C hC)).1
    have hb : ∀ a ∈ aPos Q.cs, sigmaMinus Q.chi (p a) ∈ aPos Q.cs :=
      fun a h => sigmaMinus_mem_aPos Q.chi (ha a h)
    have he := half_step (flipBicolouring Q.chi) (fun a => sigmaMinus Q.chi (p a)) hb
      (fun C hC => by simpa [Finset.image_image, Function.comp_def] using sigmaMinus_gammaC Q.chi (hc C hC))
      (half_step Q.chi p ha hc ih) i
    exact dc_congr he fun a h => by
      rw [Function.iterate_succ_apply', Rphi_eq_sigma Q.chi (ha a h)]

lemma dc_indicator (r : V Q) (hr : r ∈ aPos Q.cs) :
    DC Q (fun a => if a = r then 1 else 0) := by
  classical
  obtain ⟨k, i, hi⟩ := (F49.rot_neg Q.cs Q.chi).1 r hr
  let p := (Rphi Q.chi)^[k]
  have hc := coherent_image Q.chi p
    (fun C hC => (Finset.mem_filter.mp (iterate_image Q k C hC)).1) i
  have hs : Coherent Q (fun a => -p a i) := by
    intro C hC
    rcases hc C hC with h | h
    · exact Or.inr fun a ha => neg_nonpos.mpr (h a ha)
    · exact Or.inl fun a ha => neg_nonneg.mpr (h a ha)
  apply dc_congr (dc_max (dc_neg (dc_iterate Q k i)) hs)
  intro a ha
  change (if a = r then 1 else 0) = max (-(p a i)) 0
  have he : p r = -simpleRoot i := hi
  by_cases har : a = r
  · subst a; simp [he, simpleRoot]
  · rw [if_neg har, max_eq_right]
    apply neg_nonpos.mpr
    have hpa : p a ∈ aPos Q.cs := Rphi_iter_mem_aPos Q.chi k ha
    rcases (aPos_mem_iff (p a)).mp hpa with hp | ⟨j, hj⟩
    · exact hp.2 i
    · have hij : i ≠ j := by
        rintro rfl
        exact har (Rphi_iter_injOn_aPos Q.chi k ha hr (hj.trans he.symm))
      simp [hj, simpleRoot, Finsupp.single_eq_of_ne hij]

lemma coeff_exists (Q : CoxFactor) (hn : 0 < Fintype.card Q.B) (p : V Q)
    (hp : ∀ β ∈ positiveRoots Q.cs, 0 < fm Q β p) :
    ∃ (q : V Q) (d : Finset (V Q) → V Q → ℝ),
      (∀ C ∈ clusters Q, q = ∑ a ∈ C, d C a • a) ∧
      ∀ T C, IsSel Q T C → ∀ a ∈ C, a ∉ T → 0 < d C a := by
  classical
  let e := FanSelMain.xvEquiv Q.chi
  let q := e.symm p
  have hex (C : Finset (V Q)) : ∃ d : V Q → ℝ,
      C ∈ clusters Q → p = ∑ a ∈ C, d a • xv Q.chi a := by
    by_cases hC : C ∈ clusters Q
    · have hsp := cluster_xv_span_top Q hn C hC
      have hm : p ∈ Submodule.span ℝ ((C.image (xv Q.chi) : Finset (V Q)) : Set (V Q)) := by
        rw [Finset.coe_image, hsp]; exact Submodule.mem_top
      obtain ⟨g, hg⟩ := mem_span_finset_exists_fun _ hm
      have hinj : Set.InjOn (xv Q.chi) C := fun _ _ _ _ hh => e.injective hh
      exact ⟨fun a => g (xv Q.chi a), fun _ => by rwa [Finset.sum_image hinj] at hg⟩
    · exact ⟨0, fun hc => (hC hc).elim⟩
  choose d hd using hex
  refine ⟨q, d, fun C hC => ?_, fun T C hs a ha haT => ?_⟩
  · apply e.injective
    rw [show e q = p from e.apply_symm_apply p, map_sum]
    simp only [map_smul]
    change p = ∑ a ∈ C, d C a • xv Q.chi a
    exact hd C hC
  · have hw := wallRoot_spec Q C hs.1 a ha
    have hpos := hp _ hw.1
    change 0 < Q.M.geometricForm (wallRoot Q C a) p at hpos
    rw [hd C hs.1, map_sum, Finset.sum_eq_single_of_mem a ha] at hpos
    · rw [map_smul, smul_eq_mul] at hpos
      exact pos_of_mul_pos_left hpos (hs.2.2 a ha haT).le
    · intro b hb hba
      have hz : Q.M.geometricForm (wallRoot Q C a) (xv Q.chi b) = 0 := hw.2.1 b hb hba
      rw [map_smul, smul_eq_mul, hz, mul_zero]

noncomputable def score (d : Finset (V Q) → V Q → ℝ) (C : Finset (V Q)) (f : V Q → ℝ) :=
  ∑ a ∈ C, d C a * f a

lemma score_sub {d : Finset (V Q) → V Q → ℝ} {C : Finset (V Q)} (hC : C ∈ clusters Q)
    {u v f : V Q → ℝ} (he : ∀ a ∈ aPos Q.cs, f a = u a - v a) :
    score d C f = score d C u - score d C v := by
  unfold score
  rw [← Finset.sum_sub_distrib]
  have hsub := ((gammaC_mem_iff Q.chi C).mp (Finset.mem_filter.mp hC).1).1
  exact Finset.sum_congr rfl fun a ha => by rw [he a (hsub ha), mul_sub]

def Dominates (d : Finset (V Q) → V Q → ℝ) (C D : Finset (V Q)) : Prop :=
  ∀ f, Supported Q f → score d D f ≤ score d C f

lemma dominates_sel {q : V Q} {d : Finset (V Q) → V Q → ℝ}
    (hq : ∀ C ∈ clusters Q, q = ∑ a ∈ C, d C a • a)
    (hd : ∀ T C, IsSel Q T C → ∀ a ∈ C, a ∉ T → 0 < d C a)
    {T C D : Finset (V Q)} (hs : IsSel Q T C) (hD : D ∈ clusters Q) (hTD : T ⊆ D) :
    Dominates d C D := by
  intro f hf
  obtain ⟨l, hl, el⟩ := hf D hD
  have hlin (E : Finset (V Q)) (hE : E ∈ clusters Q) : score d E l = l q := by
    rw [hq E hE, map_sum]; simp [score, map_smul]
  calc score d D f = score d D l := Finset.sum_congr rfl fun a ha => by rw [el a ha]
       _ = score d C l := (hlin D hD).trans (hlin C hs.1).symm
       _ ≤ score d C f := by
         apply Finset.sum_le_sum
         intro a ha
         by_cases hat : a ∈ T
         · rw [el a (hTD hat)]
         · have hsub := ((gammaC_mem_iff Q.chi C).mp (Finset.mem_filter.mp hs.1).1).1
           exact mul_le_mul_of_nonneg_left (hl a (hsub ha)) (hd T C hs a ha hat).le

lemma rank_of_coeff (Q : CoxFactor) (q : V Q) (d : Finset (V Q) → V Q → ℝ)
    (hq : ∀ C ∈ clusters Q, q = ∑ a ∈ C, d C a • a)
    (hd : ∀ T C, IsSel Q T C → ∀ a ∈ C, a ∉ T → 0 < d C a) :
    ∃ ρ, IsClRank Q ρ := by
  classical
  let upper := fun C => (clusters Q).filter fun E => Dominates d E C
  refine ⟨fun C => (upper C).card, fun T hT D hD hTD hne => ?_⟩
  let C := sel Q T
  have hs : IsSel Q T C := sel_spec Q T hT
  have hCD := dominates_sel hq hd hs hD hTD
  have hnot : ¬Dominates d D C := by
    intro hDC
    have hmiss : ¬ C ⊆ D := by
      intro hh
      apply hne
      apply (Finset.eq_of_subset_of_card_le hh _).symm
      exact ((clusters_mem_iff Q D).mp hD).2.le.trans ((clusters_mem_iff Q C).mp hs.1).2.ge
    obtain ⟨r, hr, hrD⟩ := Finset.not_subset.mp hmiss
    have hrT : r ∉ T := fun hh => hrD (hTD hh)
    have hrA := ((gammaC_mem_iff Q.chi C).mp (Finset.mem_filter.mp hs.1).1).1 hr
    obtain ⟨u, v, hu, hv, he⟩ := dc_indicator r hrA
    have ee (f : V Q → ℝ) (hf : Supported Q f) := le_antisymm (hDC f hf) (hCD f hf)
    have eqs := (score_sub hs.1 he).trans ((congrArg₂ (· - ·) (ee u hu) (ee v hv)).trans
      (score_sub hD he).symm)
    simp [score, hr, hrD] at eqs
    exact (hd T C hs r hr hrT).ne' eqs
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro E he
    obtain ⟨hE, hEC⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hE, fun f hf => (hCD f hf).trans (hEC f hf)⟩
  · intro ee
    have hm : D ∈ upper D := Finset.mem_filter.mpr ⟨hD, fun _ _ => le_rfl⟩
    rw [← ee] at hm
    exact hnot (Finset.mem_filter.mp hm).2

end FanOrderAux

/-- `ψ(v_C) = (v_C, p_0)` on the associahedron, or `N(C)`: a cluster rank
compatible with the selection exists. -/
theorem clRank_exists (Q : CoxFactor) : ∃ ρ, IsClRank Q ρ := by
  classical
  by_cases hn : 0 < Fintype.card Q.B
  · obtain ⟨p, _, hp⟩ := FanSelMain.p0_exists Q
    obtain ⟨q, d, hq, hd⟩ := FanOrderAux.coeff_exists Q hn p hp
    exact FanOrderAux.rank_of_coeff Q q d hq hd
  · refine ⟨fun _ => 0, fun T hT C hC _ hne => ?_⟩
    exfalso
    apply hne
    have empty (D) (hD : D ∈ clusters Q) : D = ∅ := Finset.card_eq_zero.mp (by
      rw [((clusters_mem_iff Q D).mp hD).2]; omega)
    rw [empty C hC, empty _ (sel_spec Q T hT).1]

theorem clRank_spec (Q : CoxFactor) : IsClRank Q (clRank Q) :=
  Classical.epsilon_spec (clRank_exists Q)

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem umin_spec (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) :
    umin Q s ∈ cosetOf Q s ∧ ∀ w ∈ cosetOf Q s, Q.cs.length (umin Q s) ≤ Q.cs.length w := by
  classical
  have hne : (cosetOf Q s).Nonempty := by
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    refine ⟨p.2, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
    rfl
  rcases hne with ⟨w₀, hw₀⟩
  have hex : ∃ n : ℕ, ∃ u ∈ cosetOf Q s, Q.cs.length u = n := ⟨Q.cs.length w₀, w₀, hw₀, rfl⟩
  rcases Nat.find_spec hex with ⟨u, hu, hlen⟩
  have hmin : u ∈ cosetOf Q s ∧ ∀ w ∈ cosetOf Q s, Q.cs.length u ≤ Q.cs.length w := by
    refine ⟨hu, fun w hw => ?_⟩
    rw [hlen]
    exact Nat.find_min' hex ⟨w, hw, rfl⟩
  exact Classical.epsilon_spec (p := fun u => u ∈ cosetOf Q s ∧ ∀ w ∈ cosetOf Q s, Q.cs.length u ≤ Q.cs.length w) ⟨u, hmin⟩

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private lemma geometricForm_simpleRoot_self_cmp {B : Type} (M : CoxeterMatrix B) (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := by
  simp [CoxeterMatrix.geometricForm, simpleRoot]

private lemma root_ne_zero' {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) : γ ≠ 0 := by
  rcases hγ with ⟨u, i, rfl⟩
  intro h0
  have h1 : (CoxeterSystem.geometricRepresentation cs u⁻¹)
      ((CoxeterSystem.geometricRepresentation cs u) (simpleRoot i)) = 0 := by
    rw [h0, map_zero]
  have h2 : (CoxeterSystem.geometricRepresentation cs u⁻¹)
      ((CoxeterSystem.geometricRepresentation cs u) (simpleRoot i)) = simpleRoot i := by
    change ((CoxeterSystem.geometricRepresentation cs u⁻¹ *
        CoxeterSystem.geometricRepresentation cs u) (simpleRoot i)) = simpleRoot i
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have h3 : simpleRoot i = (0 : B →₀ ℝ) := h2.symm.trans h1
  have h4 := congrArg (fun f : B →₀ ℝ ↦ f i) h3
  simp [simpleRoot] at h4

private lemma root_dichotomy' {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) :
    IsNonneg γ ∨ F9.IsNonpos γ := by
  rcases hγ with ⟨u, i, rfl⟩
  rcases CoxeterSystem.length_mul_simple cs u i with hlt | hgt
  · left
    exact Glue.nonneg_of_length_lt cs u i (by omega)
  · right
    exact F9.Glue.nonpos_of_length_gt cs u i (by omega)

private lemma exists_right_descent_of_length_pos {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} (hw : 0 < cs.length w) :
    ∃ j : B, cs.length (w * cs.simple j) + 1 = cs.length w := by
  have hne : w ≠ 1 := fun h1 ↦ by simp [h1] at hw
  obtain ⟨j, hj⟩ := CoxeterSystem.exists_rightDescent_of_ne_one cs hne
  exact ⟨j, (cs.isRightDescent_iff).mp hj⟩

private lemma length_mul_lt_of_isNonpos {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W), cs.length w = n → ∀ {β t : _},
      β ∈ positiveRoots cs → IsRootReflection cs β t →
      F9.IsNonpos ((CoxeterSystem.geometricRepresentation cs) w β) →
      cs.length (w * t) < cs.length w := by
  intro n
  induction n with
  | zero =>
    intro w hw0 β t hβ _ hnp
    have hw1 : w = 1 := (cs.length_eq_zero_iff).mp hw0
    subst hw1
    have hnp1 : F9.IsNonpos β := by simpa [map_one] using hnp
    have hzero : β = 0 := Finsupp.ext fun b ↦ le_antisymm (hnp1 b) (hβ.2 b)
    exact absurd hzero (root_ne_zero' cs hβ.1)
  | succ n ih =>
    intro w hwn β t hβ ht hnp
    have hwpos : 0 < cs.length w := by omega
    obtain ⟨j, hj⟩ := exists_right_descent_of_length_pos cs hwpos
    set w' := w * cs.simple j
    have hw' : cs.length w' = n := by dsimp [w'] at *; omega
    set β' := (CoxeterSystem.geometricRepresentation cs (cs.simple j)) β
    set t' := cs.simple j * t * cs.simple j
    have hβ'_roots : β' ∈ roots cs := Glue.geometricRepresentation_mem_roots cs (cs.simple j) hβ.1
    have ht' : IsRootReflection cs β' t' := by
      rcases ht with ⟨u, i, hu, rfl⟩
      refine ⟨cs.simple j * u, i, ?_, ?_⟩
      · rw [map_mul]
        change (CoxeterSystem.geometricRepresentation cs (cs.simple j))
            ((CoxeterSystem.geometricRepresentation cs u) (simpleRoot i)) = β'
        rw [hu]
      · simp only [t', mul_inv_rev, cs.inv_simple, mul_assoc]
    have hβ'_apply : β' = β - (2 * CoxeterMatrix.geometricForm M (simpleRoot j) β) • simpleRoot j :=
      Glue.geometricRepresentation_simple_apply cs j β
    by_cases hother : ∃ k : B, k ≠ j ∧ 0 < β k
    · obtain ⟨k, hkj, hkpos⟩ := hother
      have hkpos' : 0 < β' k := by
        rw [hβ'_apply, Finsupp.sub_apply, Finsupp.smul_apply]
        simp [simpleRoot, Ne.symm hkj, hkpos]
      have hnot_np : ¬ F9.IsNonpos β' := fun h ↦ not_lt_of_ge (h k) hkpos'
      have hnn' : IsNonneg β' := (root_dichotomy' cs hβ'_roots).resolve_right hnot_np
      have hnp' : F9.IsNonpos ((CoxeterSystem.geometricRepresentation cs w') β') := by
        have heq : (CoxeterSystem.geometricRepresentation cs w') β' =
            (CoxeterSystem.geometricRepresentation cs w) β := by
          change (CoxeterSystem.geometricRepresentation cs (w * cs.simple j) *
              CoxeterSystem.geometricRepresentation cs (cs.simple j)) β = _
          rw [← map_mul, cs.simple_mul_simple_cancel_right]
        rwa [heq]
      have hlt' : cs.length (w' * t') < cs.length w' := ih w' hw' ⟨hβ'_roots, hnn'⟩ ht' hnp'
      have hwt_eq : w * t = (w' * t') * cs.simple j := by
        dsimp [w', t']
        have hs1 : w * cs.simple j * cs.simple j = w := cs.simple_mul_simple_cancel_right j
        have hs2 : cs.simple j * t * cs.simple j * cs.simple j = cs.simple j * t :=
          cs.simple_mul_simple_cancel_right j
        calc w * t
            = w * cs.simple j * cs.simple j * t := by rw [hs1]
          _ = w * cs.simple j * (cs.simple j * t) := by simp only [mul_assoc]
          _ = w * cs.simple j * (cs.simple j * t * cs.simple j * cs.simple j) := by rw [hs2]
          _ = w * cs.simple j * (cs.simple j * t * cs.simple j) * cs.simple j := by simp only [mul_assoc]
      rw [hwt_eq]
      rcases CoxeterSystem.length_mul_simple cs (w' * t') j with h1 | h2 <;> omega
    · push Not at hother
      have hβ_eq : β = β j • simpleRoot j := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [simpleRoot]
        · have hle : β k ≤ 0 := hother k hkj
          have hge : 0 ≤ β k := hβ.2 k
          simp [simpleRoot, Ne.symm hkj, le_antisymm hle hge]
      have hfm1 : CoxeterMatrix.geometricForm M β β = 1 := by
        rcases ht with ⟨u, i, hu, _⟩
        rw [← hu, Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self_cmp]
      have hfm2 : CoxeterMatrix.geometricForm M β β = β j * β j := by
        conv_lhs => rw [hβ_eq]
        simp [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self_cmp]
      have hβj1 : β j = 1 := by
        have hsq : β j * β j = 1 := hfm2.symm.trans hfm1
        have hnnj : 0 ≤ β j := hβ.2 j
        nlinarith
      have hβ_simp : β = simpleRoot j := by
        rw [hβ_eq, hβj1, one_smul]
      have hact_eq : ∀ v : B →₀ ℝ,
          (CoxeterSystem.geometricRepresentation cs t) v =
          (CoxeterSystem.geometricRepresentation cs (cs.simple j)) v := by
        intro v
        rcases ht with ⟨u, i, hu, rfl⟩
        rw [Glue.geometricRepresentation_conj_apply, hu, hβ_simp,
            Glue.geometricRepresentation_simple_apply]
      have hrep_eq : CoxeterSystem.geometricRepresentation cs t =
          CoxeterSystem.geometricRepresentation cs (cs.simple j) := LinearMap.ext hact_eq
      have ht_eq : t = cs.simple j := Glue.geometricRepresentation_injective cs hrep_eq
      rw [ht_eq]
      dsimp [w'] at hj
      omega

/-- a shortest coset element `w` of a face `s` maps every positive root
orthogonal to the points of `s`'s roots to a positive root (else `w t_β` is shorter and in the coset). -/
theorem min_pos (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) (w : Q.G)
    (hw : w ∈ cosetOf Q s) (hmin : ∀ w' ∈ cosetOf Q s, Q.cs.length w ≤ Q.cs.length w') (β : Q.B →₀ ℝ)
    (hβ : β ∈ positiveRoots Q.cs) (hperp : ∀ v ∈ s, fm Q β (xv Q.chi v.root) = 0) :
    IsNonneg (act' Q w β) := by
  let _ := hs
  have hact_roots : act' Q w β ∈ roots Q.cs :=
    Glue.geometricRepresentation_mem_roots Q.cs w hβ.1
  rcases root_dichotomy' Q.cs hact_roots with hpos | hneg
  · exact hpos
  · exfalso
    set t := rootRefl Q.cs β
    have ht : IsRootReflection Q.cs β t := F48.RootApi.isRootReflection_rootRefl Q.cs hβ.1
    have hwt_mem : w * t ∈ cosetOf Q s := by
      intro v hv
      have hmul : act' Q (w * t) (xv Q.chi v.root) =
          act' Q w (act' Q t (xv Q.chi v.root)) := by
        dsimp [act']
        rw [map_mul]
        rfl
      have ht_fix : act' Q t (xv Q.chi v.root) = xv Q.chi v.root := by
        dsimp [act', t]
        rw [F44.Vert.rootRefl_apply Q.cs hβ.1]
        have hp : fm Q β (xv Q.chi v.root) = 0 := hperp v hv
        change xv Q.chi v.root - (2 * fm Q β (xv Q.chi v.root)) • β = xv Q.chi v.root
        rw [hp, mul_zero, zero_smul, sub_zero]
      rw [hmul, ht_fix]
      exact hw v hv
    have hle : Q.cs.length w ≤ Q.cs.length (w * t) := hmin (w * t) hwt_mem
    have hlt : Q.cs.length (w * t) < Q.cs.length w :=
      length_mul_lt_of_isNonpos Q.cs (Q.cs.length w) w rfl hβ ht hneg
    omega

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private lemma act'_mul (Q : CoxFactor) (w₁ w₂ : Q.G) (v : Q.B →₀ ℝ) :
    act' Q (w₁ * w₂) v = act' Q w₁ (act' Q w₂ v) := by
  dsimp [act']
  rw [map_mul]
  rfl

private lemma act'_one (Q : CoxFactor) (v : Q.B →₀ ℝ) : act' Q 1 v = v := by
  dsimp [act']
  simp

private lemma act'_simple (Q : CoxFactor) (i : Q.B) (v : Q.B →₀ ℝ) :
    act' Q (Q.cs.simple i) v = v - (2 * fm Q (simpleRoot i) v) • simpleRoot i :=
  Glue.geometricRepresentation_simple_apply Q.cs i v

private lemma act'_simple_self (Q : CoxFactor) (i : Q.B) :
    act' Q (Q.cs.simple i) (simpleRoot i) = - simpleRoot i := by
  rw [act'_simple]
  have h1 : fm Q (simpleRoot i) (simpleRoot i) = 1 := geometricForm_simpleRoot_self_cmp Q.M i
  rw [h1]
  module

private lemma neg_mem_roots' {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : -β ∈ roots cs := by
  rcases hβ with ⟨w, i, rfl⟩
  refine ⟨w * cs.simple i, i, ?_⟩
  rw [map_mul]
  change (CoxeterSystem.geometricRepresentation cs w)
      ((CoxeterSystem.geometricRepresentation cs (cs.simple i)) (simpleRoot i)) =
    -((CoxeterSystem.geometricRepresentation cs w) (simpleRoot i))
  rw [Glue.geometricRepresentation_simple_apply, geometricForm_simpleRoot_self_cmp]
  have hneg : simpleRoot i - (2 * (1 : ℝ)) • simpleRoot i = -simpleRoot i := by module
  rw [hneg, map_neg]

private lemma simpleRoot_mem_positiveRoots' {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ positiveRoots cs := by
  refine ⟨⟨1, i, by simp⟩, fun k => ?_⟩
  by_cases h : k = i
  · subst h; simp [simpleRoot]
  · simp [simpleRoot, Ne.symm h]

private lemma finsupp_sum_apply {B ι : Type*} (s : Finset ι) (f : ι → B →₀ ℝ) (k : B) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  simp

private lemma finsupp_eq_sum_simpleRoot {B : Type} [Fintype B] (u : B →₀ ℝ) :
    u = ∑ i : B, u i • simpleRoot i := by
  classical
  ext k
  rw [finsupp_sum_apply]
  simp [simpleRoot, Finsupp.single_apply]

private lemma finsupp_eq_sum_simpleRoot_of_supp {B : Type} [Fintype B] [DecidableEq B]
    {J : Finset B} {u : B →₀ ℝ} (hu : ∀ i ∉ J, u i = 0) :
    u = ∑ i ∈ J, u i • simpleRoot i := by
  conv_lhs => rw [finsupp_eq_sum_simpleRoot u]
  symm
  apply Finset.sum_subset (Finset.subset_univ J)
  intro i _ hiJ
  rw [hu i hiJ, zero_smul]

private def paraSubgroup (Q : CoxFactor) (J : Finset Q.B) : Subgroup Q.G :=
  Subgroup.closure (Q.cs.simple '' (J : Set Q.B))

private lemma paraSubgroup_mono (Q : CoxFactor) {J₁ J₂ : Finset Q.B} (hJ : J₁ ⊆ J₂) :
    paraSubgroup Q J₁ ≤ paraSubgroup Q J₂ := by
  apply Subgroup.closure_mono
  exact Set.image_mono hJ

private lemma paraSubgroup_univ (Q : CoxFactor) : paraSubgroup Q Finset.univ = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hlen : ∀ (n : ℕ) (w : Q.G), Q.cs.length w = n → w ∈ paraSubgroup Q Finset.univ := by
    intro n
    induction n with
    | zero =>
      intro w hw0
      rw [(Q.cs.length_eq_zero_iff).mp hw0]
      exact (paraSubgroup Q Finset.univ).one_mem
    | succ n ih =>
      intro w hwn
      have hwpos : 0 < Q.cs.length w := by omega
      obtain ⟨j, hj⟩ := exists_right_descent_of_length_pos Q.cs hwpos
      have hws : w * Q.cs.simple j ∈ paraSubgroup Q Finset.univ := ih _ (by omega)
      have hsj : Q.cs.simple j ∈ paraSubgroup Q Finset.univ :=
        Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
      have heq : w = (w * Q.cs.simple j) * Q.cs.simple j :=
        (Q.cs.simple_mul_simple_cancel_right j).symm
      rw [heq]
      exact (paraSubgroup Q Finset.univ).mul_mem hws hsj
  exact hlen (Q.cs.length g) g rfl

private lemma act'_paraSubgroup_not_mem (Q : CoxFactor) (J : Finset Q.B) {h : Q.G}
    (hh : h ∈ paraSubgroup Q J) : ∀ (v : Q.B →₀ ℝ) {i : Q.B}, i ∉ J → act' Q h v i = v i := by
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    intro v i hi
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [act'_simple, Finsupp.sub_apply, Finsupp.smul_apply]
    simp [simpleRoot, hji]
  | one =>
    intro v i _
    rw [act'_one]
  | mul x y _ _ ihx ihy =>
    intro v i hi
    rw [act'_mul, ihx _ hi, ihy _ hi]
  | inv x hx ihx =>
    intro v i hi
    have h1 : act' Q x (act' Q x⁻¹ v) = v := by
      rw [← act'_mul, mul_inv_cancel, act'_one]
    have h2 := ihx (act' Q x⁻¹ v) hi
    rw [h1] at h2
    exact h2.symm

private lemma rightDescent_mem_of_mem_paraSubgroup (Q : CoxFactor) {J : Finset Q.B} {h : Q.G}
    (hh : h ∈ paraSubgroup Q J) {j : Q.B}
    (hj : Q.cs.length (h * Q.cs.simple j) + 1 = Q.cs.length h) : j ∈ J := by
  by_contra hjJ
  have h1 : act' Q h (simpleRoot j) j = simpleRoot j j :=
    act'_paraSubgroup_not_mem Q J hh (simpleRoot j) hjJ
  have h2 : simpleRoot j j = 1 := by simp [simpleRoot]
  have hnp : F9.IsNonpos (act' Q h (simpleRoot j)) :=
    F9.Glue.nonpos_of_length_gt Q.cs h j (by omega)
  have h3 : act' Q h (simpleRoot j) j ≤ 0 := hnp j
  linarith

private lemma act'_paraSubgroup_fix (Q : CoxFactor) {J : Finset Q.B} {h : Q.G}
    (hh : h ∈ paraSubgroup Q J) {y : Q.B →₀ ℝ} (hy : ∀ j ∈ J, fm Q (simpleRoot j) y = 0) :
    act' Q h y = y := by
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    rw [act'_simple, hy j hj, mul_zero, zero_smul, sub_zero]
  | one =>
    exact act'_one Q y
  | mul x₁ x₂ _ _ ih1 ih2 =>
    rw [act'_mul, ih2, ih1]
  | inv x _ ih =>
    have h1 : act' Q x⁻¹ (act' Q x y) = y := by
      rw [← act'_mul, inv_mul_cancel, act'_one]
    rwa [ih] at h1

private lemma exists_conj_paraSubgroup_of_list (Q : CoxFactor) :
    ∀ (k : ℕ) (xs : List (Q.B →₀ ℝ)), xs.length = k → ∀ (J₀ : Finset Q.B),
      ∃ a ∈ paraSubgroup Q J₀, ∃ J ⊆ J₀,
        (∀ j ∈ J, ∀ x ∈ xs, fm Q (simpleRoot j) (act' Q a x) = 0) ∧
        (∀ g ∈ paraSubgroup Q J₀, (∀ x ∈ xs, act' Q g x = x) → a * g * a⁻¹ ∈ paraSubgroup Q J) := by
  intro k
  induction k with
  | zero =>
    intro xs hxs J₀
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hxs
    subst hnil
    refine ⟨1, (paraSubgroup Q J₀).one_mem, J₀, Finset.Subset.refl J₀, ?_, ?_⟩
    · intro j _ x hx
      simp at hx
    · intro g hg _
      simpa using hg
  | succ k ih =>
    intro xs hxs J₀
    cases xs with
    | nil => simp at hxs
    | cons x rest =>
    have hrest_len : rest.length = k := by simpa using hxs
    classical
    let : Fintype Q.G := Fintype.ofFinite Q.G
    let L : (Q.B →₀ ℝ) → ℝ := fun v => ∑ i : Q.B, v i
    let S : Finset Q.G := Finset.univ.filter (fun b => b ∈ paraSubgroup Q J₀)
    have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (paraSubgroup Q J₀).one_mem⟩⟩
    obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S (fun b => L (act' Q b x)) hS
    have hb : b ∈ paraSubgroup Q J₀ := (Finset.mem_filter.mp hbS).2
    let y : Q.B →₀ ℝ := act' Q b x
    have hL_simple : ∀ (j : Q.B) (v : Q.B →₀ ℝ),
        L (act' Q (Q.cs.simple j) v) = L v - 2 * fm Q (simpleRoot j) v := by
      intro j v
      dsimp [L]
      rw [act'_simple]
      have hsum : (∑ i : Q.B, (v - (2 * fm Q (simpleRoot j) v) • simpleRoot j) i) =
          (∑ i : Q.B, v i) - (2 * fm Q (simpleRoot j) v) * ∑ i : Q.B, simpleRoot j i := by
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      have hsr : (∑ i : Q.B, simpleRoot j i) = 1 := by
        simp [simpleRoot]
      rw [hsum, hsr, mul_one]
    have hy_nonneg : ∀ j ∈ J₀, 0 ≤ fm Q (simpleRoot j) y := by
      intro j hj
      have hsb : Q.cs.simple j * b ∈ paraSubgroup Q J₀ :=
        (paraSubgroup Q J₀).mul_mem (Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr hj, rfl⟩) hb
      have hle : L (act' Q (Q.cs.simple j * b) x) ≤ L (act' Q b x) :=
        hbmax (Q.cs.simple j * b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb⟩)
      rw [act'_mul] at hle
      change L (act' Q (Q.cs.simple j) y) ≤ L y at hle
      rw [hL_simple] at hle
      linarith
    let J₁ : Finset Q.B := J₀.filter (fun j => fm Q (simpleRoot j) y = 0)
    have hJ₁_sub : J₁ ⊆ J₀ := Finset.filter_subset _ _
    have hJ₁_fix : ∀ j ∈ J₁, fm Q (simpleRoot j) y = 0 := fun j hj => (Finset.mem_filter.mp hj).2
    have hmem_J₁ : ∀ (n : ℕ) (h : Q.G), Q.cs.length h = n → h ∈ paraSubgroup Q J₀ →
        act' Q h y = y → h ∈ paraSubgroup Q J₁ := by
      intro n
      induction n with
      | zero =>
        intro h hlen _ _
        rw [(Q.cs.length_eq_zero_iff).mp hlen]
        exact (paraSubgroup Q J₁).one_mem
      | succ n ihn =>
        intro h hlen hhJ₀ hhy
        have hhpos : 0 < Q.cs.length h := by omega
        obtain ⟨j, hj⟩ := exists_right_descent_of_length_pos Q.cs hhpos
        have hjJ₀ : j ∈ J₀ := rightDescent_mem_of_mem_paraSubgroup Q hhJ₀ hj
        have hsupp : ∀ i ∉ J₀, act' Q h (simpleRoot j) i = 0 := by
          intro i hi
          rw [act'_paraSubgroup_not_mem Q J₀ hhJ₀ (simpleRoot j) hi]
          have hji : j ≠ i := fun h => hi (h ▸ hjJ₀)
          simp [simpleRoot, hji]
        have hnp : F9.IsNonpos (act' Q h (simpleRoot j)) :=
          F9.Glue.nonpos_of_length_gt Q.cs h j (by omega)
        have hfm_eq : fm Q (act' Q h (simpleRoot j)) y = fm Q (simpleRoot j) y := by
          conv_lhs => rw [← hhy]
          exact Glue.geometricForm_geometricRepresentation Q.cs h (simpleRoot j) y
        have hdec : act' Q h (simpleRoot j) =
            ∑ i ∈ J₀, (act' Q h (simpleRoot j) i) • simpleRoot i :=
          finsupp_eq_sum_simpleRoot_of_supp hsupp
        have hfm_le : fm Q (act' Q h (simpleRoot j)) y ≤ 0 := by
          conv_lhs => rw [hdec]
          dsimp [fm]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          apply Finset.sum_nonpos
          intro i hi
          exact mul_nonpos_of_nonpos_of_nonneg (hnp i) (hy_nonneg i hi)
        have hfm_zero : fm Q (simpleRoot j) y = 0 :=
          le_antisymm (hfm_eq ▸ hfm_le) (hy_nonneg j hjJ₀)
        have hjJ₁ : j ∈ J₁ := Finset.mem_filter.mpr ⟨hjJ₀, hfm_zero⟩
        have hsj_J₁ : Q.cs.simple j ∈ paraSubgroup Q J₁ :=
          Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr hjJ₁, rfl⟩
        have hsj_J₀ : Q.cs.simple j ∈ paraSubgroup Q J₀ := paraSubgroup_mono Q hJ₁_sub hsj_J₁
        have hsj_fix : act' Q (Q.cs.simple j) y = y := by
          rw [act'_simple, hfm_zero, mul_zero, zero_smul, sub_zero]
        have hrec : h * Q.cs.simple j ∈ paraSubgroup Q J₁ := by
          apply ihn (h * Q.cs.simple j) (by omega)
          · exact (paraSubgroup Q J₀).mul_mem hhJ₀ hsj_J₀
          · rw [act'_mul, hsj_fix, hhy]
        have heq : h = (h * Q.cs.simple j) * Q.cs.simple j :=
          (Q.cs.simple_mul_simple_cancel_right j).symm
        rw [heq]
        exact (paraSubgroup Q J₁).mul_mem hrec hsj_J₁
    obtain ⟨a₁, ha₁, J, hJ_sub, hJ_orth, hJ_conj⟩ :=
      ih (rest.map (act' Q b)) (by simp [hrest_len]) J₁
    refine ⟨a₁ * b, (paraSubgroup Q J₀).mul_mem (paraSubgroup_mono Q hJ₁_sub ha₁) hb,
      J, hJ_sub.trans hJ₁_sub, ?_, ?_⟩
    · intro j hj z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz_rest
      · rw [act'_mul]
        change fm Q (simpleRoot j) (act' Q a₁ y) = 0
        rw [act'_paraSubgroup_fix Q ha₁ hJ₁_fix]
        exact hJ₁_fix j (hJ_sub hj)
      · rw [act'_mul]
        exact hJ_orth j hj (act' Q b z) (List.mem_map.mpr ⟨z, hz_rest, rfl⟩)
    · intro g hg hfix
      have hbgb : b * g * b⁻¹ ∈ paraSubgroup Q J₀ :=
        (paraSubgroup Q J₀).mul_mem ((paraSubgroup Q J₀).mul_mem hb hg)
          ((paraSubgroup Q J₀).inv_mem hb)
      have hbgb_y : act' Q (b * g * b⁻¹) y = y := by
        dsimp [y]
        rw [act'_mul, act'_mul]
        have hinv : act' Q b⁻¹ (act' Q b x) = x := by
          rw [← act'_mul, inv_mul_cancel, act'_one]
        rw [hinv, hfix x (List.mem_cons_self ..)]
      have hbgb_J₁ : b * g * b⁻¹ ∈ paraSubgroup Q J₁ :=
        hmem_J₁ (Q.cs.length (b * g * b⁻¹)) (b * g * b⁻¹) rfl hbgb hbgb_y
      have hbgb_rest : ∀ z' ∈ rest.map (act' Q b), act' Q (b * g * b⁻¹) z' = z' := by
        intro z' hz'
        rcases List.mem_map.mp hz' with ⟨z, hz_rest, rfl⟩
        rw [act'_mul, act'_mul]
        have hinv : act' Q b⁻¹ (act' Q b z) = z := by
          rw [← act'_mul, inv_mul_cancel, act'_one]
        rw [hinv, hfix z (List.mem_cons_of_mem x hz_rest)]
      have hres := hJ_conj (b * g * b⁻¹) hbgb_J₁ hbgb_rest
      have heq : a₁ * (b * g * b⁻¹) * a₁⁻¹ = (a₁ * b) * g * (a₁ * b)⁻¹ := by group
      rwa [heq] at hres

private lemma exists_pos_align (Q : CoxFactor) (a : Q.G) (J : Finset Q.B) :
    ∃ c ∈ paraSubgroup Q J, ∀ j ∈ J, IsNonneg (act' Q (a⁻¹ * c⁻¹) (simpleRoot j)) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let R_all : Finset (Q.B →₀ ℝ) :=
    ((Finset.univ : Finset Q.G) ×ˢ (Finset.univ : Finset Q.B)).image
      (fun p => act' Q p.1 (simpleRoot p.2))
  have hR_iff : ∀ β, β ∈ R_all ↔ β ∈ roots Q.cs := by
    intro β
    simp only [R_all, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    rfl
  let Φ_J_pos : Finset (Q.B →₀ ℝ) :=
    R_all.filter (fun β => IsNonneg β ∧ ∀ i ∉ J, β i = 0)
  let F : Q.G → Finset (Q.B →₀ ℝ) :=
    fun c => Φ_J_pos.filter (fun β => IsNonneg (act' Q (a⁻¹ * c⁻¹) β))
  let S : Finset Q.G := Finset.univ.filter (fun c => c ∈ paraSubgroup Q J)
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (paraSubgroup Q J).one_mem⟩⟩
  obtain ⟨c, hcS, hcmax⟩ := Finset.exists_max_image S (fun c => (F c).card) hS
  have hc : c ∈ paraSubgroup Q J := (Finset.mem_filter.mp hcS).2
  refine ⟨c, hc, ?_⟩
  intro j hj
  by_contra hnot
  have hj_roots : act' Q (a⁻¹ * c⁻¹) (simpleRoot j) ∈ roots Q.cs :=
    Glue.geometricRepresentation_mem_roots Q.cs (a⁻¹ * c⁻¹) (simpleRoot_mem_positiveRoots' Q.cs j).1
  have hj_np : F9.IsNonpos (act' Q (a⁻¹ * c⁻¹) (simpleRoot j)) :=
    (root_dichotomy' Q.cs hj_roots).resolve_left hnot
  let c' : Q.G := Q.cs.simple j * c
  have hc' : c' ∈ paraSubgroup Q J :=
    (paraSubgroup Q J).mul_mem (Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr hj, rfl⟩) hc
  have hc'inv : c'⁻¹ = c⁻¹ * Q.cs.simple j := by
    dsimp [c']
    rw [mul_inv_rev, Q.cs.inv_simple]
  let f : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) := act' Q (Q.cs.simple j)
  have hf_invol : Function.Involutive f := by
    intro β
    dsimp [f]
    have hsq : Q.cs.simple j * Q.cs.simple j = 1 := by simp
    rw [← act'_mul, hsq, act'_one]
  have hf_inj : Function.Injective f := hf_invol.injective
  have hsj_mem_Φ : simpleRoot j ∈ Φ_J_pos := by
    refine Finset.mem_filter.mpr ⟨(hR_iff _).mpr (simpleRoot_mem_positiveRoots' Q.cs j).1, ?_, ?_⟩
    · exact (simpleRoot_mem_positiveRoots' Q.cs j).2
    · intro i hi
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [simpleRoot, hji]
  have hsj_not_Fc : simpleRoot j ∉ F c := by
    intro hmem
    exact hnot (Finset.mem_filter.mp hmem).2
  have hsj_mem_Fc' : simpleRoot j ∈ F c' := by
    refine Finset.mem_filter.mpr ⟨hsj_mem_Φ, ?_⟩
    rw [hc'inv, ← mul_assoc, act'_mul, act'_simple_self]
    dsimp [act']
    rw [map_neg]
    intro k
    exact neg_nonneg.mpr (hj_np k)
  have himg_sub : (F c).image f ⊆ F c' := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨β, hβFc, rfl⟩
    have hβ_Φ : β ∈ Φ_J_pos := (Finset.mem_filter.mp hβFc).1
    have hβ_roots : β ∈ roots Q.cs := (hR_iff _).mp (Finset.mem_filter.mp hβ_Φ).1
    have hβ_nn : IsNonneg β := (Finset.mem_filter.mp hβ_Φ).2.1
    have hβ_supp : ∀ i ∉ J, β i = 0 := (Finset.mem_filter.mp hβ_Φ).2.2
    have hβ_act_nn : IsNonneg (act' Q (a⁻¹ * c⁻¹) β) := (Finset.mem_filter.mp hβFc).2
    have hβ_ne : β ≠ simpleRoot j := fun heq => hsj_not_Fc (heq ▸ hβFc)
    have hfβ_roots : f β ∈ roots Q.cs :=
      Glue.geometricRepresentation_mem_roots Q.cs (Q.cs.simple j) hβ_roots
    have hfβ_nn : IsNonneg (f β) := by
      rcases root_dichotomy' Q.cs hfβ_roots with hpos' | hnp'
      · exact hpos'
      · exfalso
        have hβ_eq : β = β j • simpleRoot j := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [simpleRoot]
          · have hk1 : f β k = β k := by
              dsimp [f]
              rw [act'_simple, Finsupp.sub_apply, Finsupp.smul_apply]
              simp [simpleRoot, Ne.symm hkj]
            have hle : β k ≤ 0 := hk1 ▸ hnp' k
            have hge : 0 ≤ β k := hβ_nn k
            simp [simpleRoot, Ne.symm hkj, le_antisymm hle hge]
        have hfm1 : fm Q β β = 1 := by
          rcases hβ_roots with ⟨u, i, rfl⟩
          dsimp [fm]
          rw [Glue.geometricForm_geometricRepresentation, geometricForm_simpleRoot_self_cmp]
        have hfm2 : fm Q β β = β j * β j := by
          conv_lhs => rw [hβ_eq]
          dsimp [fm]
          simp [map_smul, LinearMap.smul_apply, smul_eq_mul, geometricForm_simpleRoot_self_cmp]
        have hβj1 : β j = 1 := by
          have hsq : β j * β j = 1 := hfm2.symm.trans hfm1
          have hnnj : 0 ≤ β j := hβ_nn j
          nlinarith
        exact hβ_ne (by rw [hβ_eq, hβj1, one_smul])
    have hfβ_supp : ∀ i ∉ J, f β i = 0 := by
      intro i hi
      dsimp [f]
      have hsj_J : Q.cs.simple j ∈ paraSubgroup Q J :=
        Subgroup.subset_closure ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      rw [act'_paraSubgroup_not_mem Q J hsj_J β hi, hβ_supp i hi]
    have hfβ_Φ : f β ∈ Φ_J_pos :=
      Finset.mem_filter.mpr ⟨(hR_iff _).mpr hfβ_roots, hfβ_nn, hfβ_supp⟩
    refine Finset.mem_filter.mpr ⟨hfβ_Φ, ?_⟩
    rw [hc'inv, ← mul_assoc, act'_mul]
    change IsNonneg (act' Q (a⁻¹ * c⁻¹) (f (f β)))
    rw [hf_invol β]
    exact hβ_act_nn
  have hsj_not_img : simpleRoot j ∉ (F c).image f := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨β, hβFc, hfeq⟩
    have hβ_eq : β = -simpleRoot j := by
      calc β = f (f β) := (hf_invol β).symm
        _ = f (simpleRoot j) := by rw [hfeq]
        _ = -simpleRoot j := act'_simple_self Q j
    have hβ_nn : IsNonneg β := (Finset.mem_filter.mp (Finset.mem_filter.mp hβFc).1).2.1
    have hj_ge : 0 ≤ (-simpleRoot j) j := hβ_eq ▸ hβ_nn j
    simp [simpleRoot] at hj_ge
    linarith
  have hsub_ins : insert (simpleRoot j) ((F c).image f) ⊆ F c' := by
    intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl | hγ'
    · exact hsj_mem_Fc'
    · exact himg_sub hγ'
  have hcard_lt : (F c).card < (F c').card := by
    have h1 : (F c).card + 1 = (insert (simpleRoot j) ((F c).image f)).card := by
      rw [Finset.card_insert_of_notMem hsj_not_img, Finset.card_image_of_injective _ hf_inj]
    have h2 : (insert (simpleRoot j) ((F c).image f)).card ≤ (F c').card :=
      Finset.card_le_card hsub_ins
    omega
  have hle : (F c').card ≤ (F c).card :=
    hcmax c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)
  omega

/-- Steinberg + Dyer): a coset element that keeps every positive root
orthogonal to the face positive is THE shortest element `umin`. -/
theorem eq_umin_of_pos (Q : CoxFactor) (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) (w : Q.G)
    (hw : w ∈ cosetOf Q s)
    (hpos : ∀ β ∈ positiveRoots Q.cs, (∀ v ∈ s, fm Q β (xv Q.chi v.root) = 0) → IsNonneg (act' Q w β)) :
    w = umin Q s := by
  classical
  have hu_spec := umin_spec Q s hs
  have hu_mem : umin Q s ∈ cosetOf Q s := hu_spec.1
  have hu_min : ∀ w' ∈ cosetOf Q s, Q.cs.length (umin Q s) ≤ Q.cs.length w' := hu_spec.2
  have hu_pos : ∀ β ∈ positiveRoots Q.cs, (∀ v ∈ s, fm Q β (xv Q.chi v.root) = 0) →
      IsNonneg (act' Q (umin Q s) β) :=
    min_pos Q s hs (umin Q s) hu_mem hu_min
  let g : Q.G := (umin Q s)⁻¹ * w
  have hg_fix : ∀ v ∈ s, act' Q g (xv Q.chi v.root) = xv Q.chi v.root := by
    intro v hv
    dsimp [g]
    rw [act'_mul, hw v hv]
    have h1 : act' Q (umin Q s)⁻¹ (act' Q (umin Q s) (xv Q.chi v.root)) = xv Q.chi v.root := by
      rw [← act'_mul, inv_mul_cancel, act'_one]
    conv_lhs => rw [← hu_mem v hv]
    exact h1
  let xs : List (Q.B →₀ ℝ) := s.toList.map (fun v => xv Q.chi v.root)
  obtain ⟨a, _, J, _, hJ_orth, hJ_conj⟩ := exists_conj_paraSubgroup_of_list Q xs.length xs rfl Finset.univ
  have hg_conj : a * g * a⁻¹ ∈ paraSubgroup Q J := by
    apply hJ_conj g (by rw [paraSubgroup_univ]; trivial)
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact hg_fix v (Finset.mem_toList.mp hv)
  obtain ⟨c, hc, halign⟩ := exists_pos_align Q a J
  let d : Q.G := c * a
  let h : Q.G := d * g * d⁻¹
  have hd_inv : d⁻¹ = a⁻¹ * c⁻¹ := by dsimp [d]; rw [mul_inv_rev]
  have hh_mem : h ∈ paraSubgroup Q J := by
    have heq : h = c * (a * g * a⁻¹) * c⁻¹ := by dsimp [h, d]; group
    rw [heq]
    exact (paraSubgroup Q J).mul_mem ((paraSubgroup Q J).mul_mem hc hg_conj)
      ((paraSubgroup Q J).inv_mem hc)
  have hd_orth : ∀ j ∈ J, ∀ v ∈ s, fm Q (simpleRoot j) (act' Q d (xv Q.chi v.root)) = 0 := by
    intro j hj v hv
    have hx_mem : xv Q.chi v.root ∈ xs :=
      List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
    have ha_orth : ∀ k ∈ J, fm Q (simpleRoot k) (act' Q a (xv Q.chi v.root)) = 0 :=
      fun k hk => hJ_orth k hk (xv Q.chi v.root) hx_mem
    dsimp [d]
    rw [act'_mul, act'_paraSubgroup_fix Q hc ha_orth]
    exact ha_orth j hj
  by_cases hg1 : g = 1
  · have hEq : (umin Q s)⁻¹ * w = 1 := hg1
    exact (inv_mul_eq_one.mp hEq).symm
  · exfalso
    have hh1 : h ≠ 1 := by
      intro h0
      apply hg1
      have hd1 : d * g * d⁻¹ = 1 := h0
      calc g = d⁻¹ * (d * g * d⁻¹) * d := by group
        _ = d⁻¹ * 1 * d := by rw [hd1]
        _ = 1 := by group
    have hh_pos : 0 < Q.cs.length h := by
      by_contra hle
      have h0 : Q.cs.length h = 0 := by omega
      exact hh1 ((Q.cs.length_eq_zero_iff).mp h0)
    obtain ⟨j, hj⟩ := exists_right_descent_of_length_pos Q.cs hh_pos
    have hjJ : j ∈ J := rightDescent_mem_of_mem_paraSubgroup Q hh_mem hj
    let β : Q.B →₀ ℝ := act' Q d⁻¹ (simpleRoot j)
    have hβ_pos : β ∈ positiveRoots Q.cs := by
      refine ⟨Glue.geometricRepresentation_mem_roots Q.cs d⁻¹ (simpleRoot_mem_positiveRoots' Q.cs j).1, ?_⟩
      dsimp [β]
      rw [hd_inv]
      exact halign j hjJ
    have hβ_orth : ∀ v ∈ s, fm Q β (xv Q.chi v.root) = 0 := by
      intro v hv
      dsimp [β]
      have heq : fm Q (act' Q d⁻¹ (simpleRoot j)) (xv Q.chi v.root) =
          fm Q (simpleRoot j) (act' Q d (xv Q.chi v.root)) := by
        have hinv : act' Q d⁻¹ (act' Q d (xv Q.chi v.root)) = xv Q.chi v.root := by
          rw [← act'_mul, inv_mul_cancel, act'_one]
        conv_lhs => rw [← hinv]
        exact Glue.geometricForm_geometricRepresentation Q.cs d⁻¹ (simpleRoot j) (act' Q d (xv Q.chi v.root))
      rw [heq]
      exact hd_orth j hjJ v hv
    let u_neg : Q.B →₀ ℝ := - act' Q h (simpleRoot j)
    have hu_supp : ∀ i ∉ J, u_neg i = 0 := by
      intro i hi
      simp only [u_neg, Finsupp.neg_apply, neg_eq_zero]
      rw [act'_paraSubgroup_not_mem Q J hh_mem (simpleRoot j) hi]
      have hji : j ≠ i := fun h => hi (h ▸ hjJ)
      simp [simpleRoot, hji]
    have hu_nn : IsNonneg u_neg := by
      have hnp : F9.IsNonpos (act' Q h (simpleRoot j)) :=
        F9.Glue.nonpos_of_length_gt Q.cs h j (by omega)
      intro i
      simp only [u_neg, Finsupp.neg_apply, neg_nonneg]
      exact hnp i
    let γ : Q.B →₀ ℝ := act' Q d⁻¹ u_neg
    have hγ_roots : γ ∈ roots Q.cs := by
      apply Glue.geometricRepresentation_mem_roots Q.cs d⁻¹
      apply neg_mem_roots' Q.cs
      exact Glue.geometricRepresentation_mem_roots Q.cs h (simpleRoot_mem_positiveRoots' Q.cs j).1
    have hγ_nn : IsNonneg γ := by
      have hdec : u_neg = ∑ k ∈ J, u_neg k • simpleRoot k :=
        finsupp_eq_sum_simpleRoot_of_supp hu_supp
      dsimp [γ]
      rw [hdec]
      dsimp [act']
      simp only [map_sum, map_smul]
      intro i
      rw [finsupp_sum_apply]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      apply Finset.sum_nonneg
      intro k hk
      refine mul_nonneg (hu_nn k) ?_
      change 0 ≤ act' Q d⁻¹ (simpleRoot k) i
      rw [hd_inv]
      exact halign k hk i
    have hγ_pos : γ ∈ positiveRoots Q.cs := ⟨hγ_roots, hγ_nn⟩
    have hγ_orth : ∀ v ∈ s, fm Q γ (xv Q.chi v.root) = 0 := by
      intro v hv
      have hinv : act' Q d⁻¹ (act' Q d (xv Q.chi v.root)) = xv Q.chi v.root := by
        rw [← act'_mul, inv_mul_cancel, act'_one]
      have heq : fm Q γ (xv Q.chi v.root) = fm Q u_neg (act' Q d (xv Q.chi v.root)) := by
        dsimp [γ]
        conv_lhs => rw [← hinv]
        exact Glue.geometricForm_geometricRepresentation Q.cs d⁻¹ u_neg (act' Q d (xv Q.chi v.root))
      rw [heq, finsupp_eq_sum_simpleRoot_of_supp hu_supp]
      dsimp [fm]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro k hk
      change u_neg k * fm Q (simpleRoot k) (act' Q d (xv Q.chi v.root)) = 0
      rw [hd_orth k hk v hv, mul_zero]
    have hgw : act' Q w β = - act' Q (umin Q s) γ := by
      have hw_eq : w = umin Q s * g := by dsimp [g]; group
      have hg_eq : g = d⁻¹ * h * d := by dsimp [h]; group
      have hγ_eq : act' Q g β = -γ := by
        calc act' Q g β = act' Q (d⁻¹ * h * d) (act' Q d⁻¹ (simpleRoot j)) := by rw [hg_eq]
          _ = act' Q (d⁻¹ * h) (act' Q (d * d⁻¹) (simpleRoot j)) := by
              rw [← act'_mul, mul_assoc, act'_mul]
          _ = act' Q d⁻¹ (act' Q h (simpleRoot j)) := by
              rw [mul_inv_cancel, act'_one, act'_mul]
          _ = act' Q d⁻¹ (-u_neg) := by dsimp [u_neg]; rw [neg_neg]
          _ = -γ := by dsimp [γ, act']; rw [map_neg]
      rw [hw_eq, act'_mul, hγ_eq]
      dsimp [act']
      rw [map_neg]
    have hw_nn : IsNonneg (act' Q w β) := hpos β hβ_pos hβ_orth
    have hu_nn' : IsNonneg (act' Q (umin Q s) γ) := hu_pos γ hγ_pos hγ_orth
    have hu_ne : act' Q (umin Q s) γ ≠ 0 :=
      root_ne_zero' Q.cs (Glue.geometricRepresentation_mem_roots Q.cs (umin Q s) hγ_roots)
    have hu_zero : act' Q (umin Q s) γ = 0 := by
      ext i
      have h1 : 0 ≤ act' Q (umin Q s) γ i := hu_nn' i
      have h2 : 0 ≤ (- act' Q (umin Q s) γ) i := hgw ▸ hw_nn i
      rw [Finsupp.neg_apply] at h2
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    exact hu_ne hu_zero

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem isComplex_KE (Q : CoxFactor) (J : Finset Q.B) : IsComplex (KE Q J) := by
  have ⟨h0, hsub⟩ := cpf_isComplex Q.cs Q.chi
  refine ⟨?_, ?_⟩
  · simp [KE, h0]
  · intro s hs t hts
    simp only [KE, Finset.mem_filter] at hs ⊢
    exact ⟨hsub s hs.1 t hts, fun v hv => hs.2 v (hts hv)⟩

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private lemma mem_verts_iff {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    (v : V) : v ∈ verts Y ↔ {v} ∈ Y := by
  constructor
  · intro hv
    simp only [verts, Finset.mem_filter] at hv
    exact hv.2
  · intro hv
    simp only [verts, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    exact ⟨⟨{v}, hv, Finset.mem_singleton_self v⟩, hv⟩

private lemma mem_atoms_id {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    (hY : IsComplex Y) (s : Finset V) : s ∈ atoms Y id ↔ ∃ v, {v} ∈ Y ∧ s = {v} := by
  constructor
  · intro hs
    simp only [atoms, Finset.mem_filter, Finset.image_id] at hs
    rcases hs with ⟨hsY, ⟨v, hv⟩, _, hmin⟩
    have hvs : {v} ⊆ s := Finset.singleton_subset_iff.mpr hv
    have hvY : {v} ∈ Y := hY.2 s hsY {v} hvs
    exact ⟨v, hvY, (hmin {v} hvY hvs ⟨v, Finset.mem_singleton_self v⟩ trivial).symm⟩
  · rintro ⟨v, hvY, rfl⟩
    simp only [atoms, Finset.mem_filter, Finset.image_id]
    refine ⟨hvY, ⟨v, Finset.mem_singleton_self v⟩, trivial, ?_⟩
    intro t htY htv htne _
    rw [Finset.subset_singleton_iff] at htv
    rcases htv with rfl | rfl
    · simp at htne
    · rfl

private lemma mem_verts_orbitC_id {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    (hY : IsComplex Y) (a : AtomOf V) :
    a ∈ verts (orbitC Y id) ↔ ∃ v, {v} ∈ Y ∧ a = AtomOf.mk {v} := by
  constructor
  · intro ha
    simp only [verts, Finset.mem_filter] at ha
    have ha_orb := ha.2
    simp only [orbitC, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_singleton, forall_eq, Finset.mem_map] at ha_orb
    rcases ha_orb.1 with ⟨s, hs, hsa⟩
    rcases (mem_atoms_id hY s).mp hs with ⟨v, hvY, rfl⟩
    exact ⟨v, hvY, hsa.symm⟩
  · rintro ⟨v, hvY, rfl⟩
    have hsing : ({AtomOf.mk {v}} : Finset (AtomOf V)) ∈ orbitC Y id := by
      simp only [orbitC, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
        Finset.mem_singleton, forall_eq, Finset.mem_map]
      refine ⟨⟨{v}, (mem_atoms_id hY {v}).mpr ⟨v, hvY, rfl⟩, rfl⟩, ?_⟩
      simpa using hvY
    simp only [verts, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    exact ⟨⟨{AtomOf.mk {v}}, hsing, Finset.mem_singleton_self _⟩, hsing⟩

private lemma simpIso_orbitC_id {V : Type*} [LinearOrder V] (Y : Finset (Finset V))
    (hY : IsComplex Y) : SimpIso (orbitC Y id) Y := by
  let f : ↥(verts Y) → ↥(verts (orbitC Y id)) := fun ⟨v, hv⟩ =>
    ⟨AtomOf.mk {v}, (mem_verts_orbitC_id hY _).mpr ⟨v, (mem_verts_iff v).mp hv, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v1, _⟩ ⟨v2, _⟩ h12
      have hmk : AtomOf.mk {v1} = AtomOf.mk {v2} := congrArg Subtype.val h12
      have hset : ({v1} : Finset V) = {v2} := congrArg AtomOf.val hmk
      exact Subtype.ext (Finset.singleton_injective hset)
    · rintro ⟨a, ha⟩
      rcases (mem_verts_orbitC_id hY a).mp ha with ⟨v, hvY, rfl⟩
      exact ⟨⟨v, (mem_verts_iff v).mpr hvY⟩, rfl⟩
  let g : ↥(verts Y) ≃ ↥(verts (orbitC Y id)) := Equiv.ofBijective f hf
  let e : ↥(verts (orbitC Y id)) ≃ ↥(verts Y) := g.symm
  refine ⟨e, ?_, ?_, ?_⟩
  · intro A hA a ha
    simp only [orbitC, Finset.mem_filter, Finset.mem_powerset] at hA
    have ha_map := hA.1 ha
    rw [Finset.mem_map] at ha_map
    rcases ha_map with ⟨s, hs, rfl⟩
    rcases (mem_atoms_id hY s).mp hs with ⟨v, hvY, rfl⟩
    exact (mem_verts_orbitC_id hY _).mpr ⟨v, hvY, rfl⟩
  · intro t ht v hv
    exact (mem_verts_iff v).mpr (hY.2 t ht {v} (Finset.singleton_subset_iff.mpr hv))
  · intro s
    have hsub :
        Finset.map (Function.Embedding.subtype fun x => x ∈ verts (orbitC Y id)) s ∈
          (Finset.map (AtomOf.emb V) (atoms Y id)).powerset := by
      rw [Finset.mem_powerset]
      intro a ha
      rw [Finset.mem_map] at ha
      rcases ha with ⟨y, _, rfl⟩
      rcases (mem_verts_orbitC_id hY y.1).mp y.2 with ⟨v, hvY, hy⟩
      rw [Finset.mem_map]
      refine ⟨{v}, (mem_atoms_id hY {v}).mpr ⟨v, hvY, rfl⟩, ?_⟩
      change AtomOf.mk {v} = y.1
      exact hy.symm
    have hbi :
        (Finset.map (Function.Embedding.subtype fun x => x ∈ verts (orbitC Y id)) s).biUnion
            AtomOf.val =
          Finset.map (Function.Embedding.subtype fun x => x ∈ verts Y)
            (Finset.map e.toEmbedding s) := by
      ext v
      constructor
      · intro hv
        rw [Finset.mem_biUnion] at hv
        rcases hv with ⟨a, ha, hva⟩
        rw [Finset.mem_map] at ha
        rcases ha with ⟨y, hy, rfl⟩
        change v ∈ y.1.val at hva
        have hfy : f (e y) = y := g.apply_symm_apply y
        have hy_val : y.1 = AtomOf.mk {(e y).1} := (congrArg Subtype.val hfy).symm
        rw [hy_val] at hva
        have hv_eq : v = (e y).1 := Finset.mem_singleton.mp hva
        rw [Finset.mem_map]
        refine ⟨e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
        simpa using hv_eq.symm
      · intro hv
        rw [Finset.mem_map] at hv
        rcases hv with ⟨x, hx, rfl⟩
        rw [Finset.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hfy : f (e y) = y := g.apply_symm_apply y
        have hy_val : y.1 = AtomOf.mk {(e y).1} := (congrArg Subtype.val hfy).symm
        rw [Finset.mem_biUnion]
        refine ⟨y.1, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
        change (e y).1 ∈ y.1.val
        rw [hy_val]
        simp
    have hmem : ∀ A, A ∈ orbitC Y id ↔
        A ∈ (Finset.map (AtomOf.emb V) (atoms Y id)).powerset ∧ A.biUnion AtomOf.val ∈ Y := by
      intro A
      simp only [orbitC, Finset.mem_filter]
    rw [hmem, and_iff_right hsub, hbi]

/-- vanishing transfers. -/
theorem keo_homology (Q : CoxFactor) (J : Finset Q.B) (i : ℤ) (h : Subsingleton (homology (KE Q J) i)) :
    Subsingleton (homology (KEo Q J) i) := by
  have hdact : dact (1 : Equiv.Perm Q.B) = id := by
    funext v
    cases v
    simp [dact]
  have hiso : SimpIso (KEo Q J) (KE Q J) := by
    change SimpIso (orbitC (KE Q J) (dact 1)) (KE Q J)
    rw [hdact]
    exact simpIso_orbitC_id (KE Q J) (isComplex_KE Q J)
  have hhom : HomIso (KEo Q J) (KE Q J) := F16.Glue.simpIso_homIso (KEo Q J) (KE Q J) hiso
  rcases hhom.2 i with ⟨e⟩
  exact e.toEquiv.subsingleton

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `s = {(a, σ(u) x_a) : a ∈ T}`. -/
theorem face_KE (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J) :
    s ∈ cpf Q.cs Q.chi ∧ rts s ∈ gammaC Q.chi ∧ s = (rts s).image (vmap Q (umin Q s)) := by
  have hcpf : s ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hs).1
  refine ⟨hcpf, ?_, ?_⟩
  · rcases Finset.mem_image.mp hcpf with ⟨p, hp, hps⟩
    have hrts : rts s = p.1 := by
      rw [← hps]
      ext a
      simp [rts]
    rw [hrts]
    exact (Finset.mem_product.mp hp).1
  · have hu : umin Q s ∈ cosetOf Q s := (umin_spec Q s hcpf).1
    ext v
    constructor
    · intro hv
      have hvr : v.root ∈ rts s := by
        simp only [rts, Finset.mem_image]
        exact ⟨v, hv, rfl⟩
      refine Finset.mem_image.mpr ⟨v.root, hvr, ?_⟩
      have hpt : act' Q (umin Q s) (xv Q.chi v.root) = v.pt := hu v hv
      rcases v with ⟨r, p⟩
      exact congrArg (CPFVtx.mk r) hpt
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      simp only [rts, Finset.mem_image] at ha
      rcases ha with ⟨w, hw, rfl⟩
      have hpt : act' Q (umin Q s) (xv Q.chi w.root) = w.pt := hu w hw
      have hvw : vmap Q (umin Q s) w.root = w := by
        rcases w with ⟨r, p⟩
        exact congrArg (CPFVtx.mk r) hpt
      rw [hvw]
      exact hw

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private lemma cpf_subset (Q : CoxFactor) {s s' : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (hss : s' ⊆ s) : s' ∈ cpf Q.cs Q.chi := by
  classical
  rcases Finset.mem_image.mp hs with ⟨⟨T, w⟩, hTw, rfl⟩
  rcases Finset.mem_product.mp hTw with ⟨hT, hw⟩
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hT
  let f : (Q.B →₀ ℝ) → CPFVtx Q.B :=
    fun a => { root := a, pt := (CoxeterSystem.geometricRepresentation Q.cs w) (xv Q.chi a) }
  let T' : Finset (Q.B →₀ ℝ) := T.filter (fun a => f a ∈ s')
  have hT'_sub : T' ⊆ T := Finset.filter_subset _ _
  have hT'_mem : T' ∈ gammaC Q.chi := by
    simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hT'_sub.trans hT.1, fun a ha b hb hab => hT.2 a (hT'_sub ha) b (hT'_sub hb) hab⟩
  have himg : T'.image f = s' := by
    ext v
    simp only [T', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, hfa⟩, rfl⟩
      exact hfa
    · intro hv
      rcases Finset.mem_image.mp (hss hv) with ⟨a, haT, hfa⟩
      have hfa' : f a = v := hfa
      exact ⟨a, ⟨haT, hfa'.symm ▸ hv⟩, hfa'⟩
  refine Finset.mem_image.mpr ⟨(T', w), Finset.mem_product.mpr ⟨hT'_mem, hw⟩, himg⟩

theorem umin_mono (Q : CoxFactor) (s s' : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) (hss : s' ⊆ s) :
    Q.cs.length (umin Q s') ≤ Q.cs.length (umin Q s) ∧
      (Q.cs.length (umin Q s') = Q.cs.length (umin Q s) → umin Q s' = umin Q s) := by
  have hs' : s' ∈ cpf Q.cs Q.chi := cpf_subset Q hs hss
  have hsub : cosetOf Q s ⊆ cosetOf Q s' := fun w hw v hv => hw v (hss hv)
  have hu := umin_spec Q s hs
  have hu' := umin_spec Q s' hs'
  have huss' : umin Q s ∈ cosetOf Q s' := hsub hu.1
  refine ⟨hu'.2 (umin Q s) huss', fun hlen => ?_⟩
  have hmin' : ∀ w' ∈ cosetOf Q s', Q.cs.length (umin Q s) ≤ Q.cs.length w' := by
    intro w' hw'
    rw [← hlen]
    exact hu'.2 w' hw'
  have hpos' : ∀ β ∈ positiveRoots Q.cs, (∀ v ∈ s', fm Q β (xv Q.chi v.root) = 0) →
      IsNonneg (act' Q (umin Q s) β) :=
    min_pos Q s' hs' (umin Q s) huss' hmin'
  exact (eq_umin_of_pos Q s' hs' (umin Q s) huss' hpos').symm

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace KJWAux

lemma simpleRoot_pairing_one {B : Type*} (M : CoxeterMatrix B) (j : B) :
    M.geometricForm (simpleRoot j) (simpleRoot j) = 1 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal j]
  simp

end KJWAux

/-- `J_u ⊆ Down(C_T)`: for a face `s` of `K(E)` with `u = umin s`,
`C = C_T`, every `j ∈ J` has a vertex `a ∈ C \ T` whose wall is down with `u(β_a) = α_j`. -/
theorem jwall (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J) (j : Q.B)
    (hj : j ∈ J) :
    ∃ a ∈ blkC Q s, a ∉ rts s ∧ IsDown Q (blkC Q s) a ∧
      act' Q (umin Q s) (wallRoot Q (blkC Q s) a) = simpleRoot j := by
  classical
  let u := umin Q s
  let T := rts s
  let C := blkC Q s
  let β := act' Q u⁻¹ (simpleRoot j)
  obtain ⟨hcpf, hT, hface⟩ := face_KE Q J s hs
  have hsel : IsSel Q T C := sel_spec Q T hT
  obtain ⟨hu, hmin⟩ := umin_spec Q s hcpf
  have hflat := (Finset.mem_filter.mp hs).2
  have hmul : Q.cs.simple j * u ∈ cosetOf Q s := by
    intro v hv
    change Q.cs.geometricRepresentation (Q.cs.simple j * u) _ = _
    rw [Glue.geometricRepresentation_mul_apply]
    change Q.cs.geometricRepresentation (Q.cs.simple j) (act' Q u _) = _
    rw [hu v hv, FanSelS1.repr_simple_apply, hflat v hv j hj]
    simp
  have hnd : ¬ FanSel.isLeftD Q.cs u j := by
    intro hd
    have hshort := (FanSelS1.isLeftD_iff_length_add Q.cs u j).mp hd
    have hle : Q.cs.length u ≤ Q.cs.length (Q.cs.simple j * u) := hmin _ hmul
    omega
  have hβ : β ∈ positiveRoots Q.cs :=
    ⟨Glue.geometricRepresentation_mem_roots Q.cs u⁻¹ (Glue.simpleRoot_mem_roots Q.cs j),
      FanSelS1.nonneg_of_not_isRightDescent Q.cs _ u⁻¹ le_rfl j hnd⟩
  have hperp : ∀ a ∈ T, fm Q β (xv Q.chi a) = 0 := by
    intro a ha
    have hv : vmap Q u a ∈ s := hface.symm ▸ Finset.mem_image_of_mem _ ha
    exact (F59.BaseApi.bh_form_sigma_right Q.cs u (simpleRoot j) (xv Q.chi a)).symm.trans
      (hflat _ hv j hj)
  obtain ⟨c, hc, hsum⟩ := lemmaS Q T C hT hsel β hβ hperp
  have hpos (a) (ha : a ∈ C \ T) : act' Q u (wallRoot Q C a) ∈ positiveRoots Q.cs := by
    obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
    have hw := wallRoot_spec Q C hsel.1 a haC
    refine ⟨Glue.geometricRepresentation_mem_roots Q.cs u hw.1.1,
      min_pos Q s hcpf u hu hmin _ hw.1 ?_⟩
    intro v hv
    have hvT : v.root ∈ T := by
      simp only [T, rts, Finset.mem_image]
      exact ⟨v, hv, rfl⟩
    exact hw.2.1 _ (hsel.2.1 hvT) (fun he => haT (he ▸ hvT))
  by_contra hnone
  let L := Q.cs.geometricRepresentation (Q.cs.simple j * u)
  have hnn : IsNonneg (L β) := by
    rw [hsum, map_sum]
    apply FanSelS1.isNonneg_finset_sum
    intro a ha
    obtain ⟨haC, haT⟩ := Finset.mem_sdiff.mp ha
    have hne : act' Q u (wallRoot Q C a) ≠ simpleRoot j :=
      fun he => hnone ⟨a, haC, haT, hsel.2.2 a haC haT, he⟩
    rw [map_smul]
    apply FanSelS1.isNonneg_smul (hc a)
    change IsNonneg (Q.cs.geometricRepresentation (Q.cs.simple j * u) _)
    rw [Glue.geometricRepresentation_mul_apply]
    exact (FanSelS1.simple_apply_posRoot_of_ne Q.cs (hpos a ha) hne).1.2
  have hbad := hnn j
  change 0 ≤ (Q.cs.geometricRepresentation (Q.cs.simple j * u)
      (Q.cs.geometricRepresentation u⁻¹ (simpleRoot j))) j at hbad
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply,
    FanSelS1.repr_simple_apply, KJWAux.simpleRoot_pairing_one] at hbad
  norm_num [simpleRoot, Finsupp.sub_apply, Finsupp.smul_apply] at hbad

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- every face of `K(E)` lies in its own interval. -/
theorem K_sub (Q : CoxFactor) (J : Finset Q.B) : ∀ s ∈ KE Q J, lo Q s ⊆ s ∧ s ⊆ hi Q J s := by
  classical
  intro s hs
  obtain ⟨hcpf, hT, hface⟩ := face_KE Q J s hs
  let u := umin Q s
  let C := blkC Q s
  have hsel : IsSel Q (rts s) C := sel_spec Q _ hT
  obtain ⟨hu, hmin⟩ := umin_spec Q s hcpf
  constructor
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    obtain ⟨haC, hkeep⟩ := Finset.mem_filter.mp ha
    apply hface.symm ▸ Finset.mem_image_of_mem _
    by_contra haT
    have hw := wallRoot_spec Q C hsel.1 a haC
    apply hkeep
    refine ⟨hsel.2.2 a haC haT, min_pos Q s hcpf u hu hmin _ hw.1 ?_⟩
    intro v hv
    have hroot : v.root ∈ rts s := by
      simp only [rts, Finset.mem_image]
      exact ⟨v, hv, rfl⟩
    exact hw.2.1 _ (hsel.2.1 hroot) (fun he => haT (he ▸ hroot))
  · intro v hv
    have hv' := hv
    rw [hface] at hv'
    rcases Finset.mem_image.mp hv' with ⟨a, ha, rfl⟩
    have haC := hsel.2.1 ha
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haC, ?_⟩, rfl⟩
    rintro ⟨_, j, hj, he⟩
    apply (wallRoot_spec Q C hsel.1 a haC).2.2
    have hflat := (Finset.mem_filter.mp hs).2 _ hv j hj
    change fm Q (simpleRoot j) (act' Q u (xv Q.chi a)) = 0 at hflat
    rw [← he] at hflat
    exact (Glue.geometricForm_geometricRepresentation Q.cs u _ _).symm.trans hflat

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Proposition 3.1 (1): the interval of a face of `K(E)` lies
in `K(E)`. -/
theorem ivl_mem (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J)
    (t : Finset (CPFVtx Q.B)) (h1 : lo Q s ⊆ t) (h2 : t ⊆ hi Q J s) : t ∈ KE Q J := by
  classical
  have hC : blkC Q s ∈ clusters Q :=
    (sel_spec Q (rts s) (face_KE Q J s hs).2.1).1
  have hfull : (blkC Q s).image (vmap Q (umin Q s)) ∈ cpf Q.cs Q.chi := by
    apply Finset.mem_image.mpr
    refine ⟨(blkC Q s, umin Q s), Finset.mem_product.mpr ⟨?_, by simp⟩, rfl⟩
    exact (Finset.mem_filter.mp hC).1
  refine Finset.mem_filter.mpr ⟨(cpf_isComplex Q.cs Q.chi).2 _ hfull _ ?_, ?_⟩
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (h2 hv)
    exact Finset.mem_image.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩
  · intro v hv j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (h2 hv)
    obtain ⟨hbC, hallowed⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, haC, _, hdown, hjwall⟩ := jwall Q J s hs j hj
    have hne : b ≠ a := by
      rintro rfl
      exact hallowed ⟨hdown, j, hj, hjwall⟩
    change fm Q (simpleRoot j) (act' Q (umin Q s) (xv Q.chi b)) = 0
    rw [← hjwall]
    exact (Glue.geometricForm_geometricRepresentation Q.cs (umin Q s) _ _).trans
      ((wallRoot_spec Q (blkC Q s) hC a haC).2.1 b hbC hne)

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the faces of one interval select the same cluster. -/
theorem ivl_sel (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J)
    (t : Finset (CPFVtx Q.B)) (h1 : lo Q s ⊆ t) (h2 : t ⊆ hi Q J s) : blkC Q t = blkC Q s := by
  classical
  have hT := (face_KE Q J t (ivl_mem Q J s hs t h1 h2)).2.1
  apply sel_unique Q (rts t) (blkC Q t) (blkC Q s) hT (sel_spec Q (rts t) hT)
  refine ⟨(sel_spec Q (rts s) (face_KE Q J s hs).2.1).1, ?_, ?_⟩
  · intro a ha
    simp only [rts, Finset.mem_image] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (h2 hv)
    exact (Finset.mem_filter.mp hb).1
  · intro a ha hout
    by_contra hdown
    have hv : vmap Q (umin Q s) a ∈ lo Q s :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, fun h => hdown h.1⟩, rfl⟩
    apply hout
    simp only [rts, Finset.mem_image]
    exact ⟨_, h1 hv, rfl⟩

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Lemma (S): the faces of one interval have the same
shortest coset element. -/
theorem ivl_umin (Q : CoxFactor) (J : Finset Q.B) (s : Finset (CPFVtx Q.B)) (hs : s ∈ KE Q J)
    (t : Finset (CPFVtx Q.B)) (h1 : lo Q s ⊆ t) (h2 : t ⊆ hi Q J s) : umin Q t = umin Q s := by
  classical
  have ht := face_KE Q J t (ivl_mem Q J s hs t h1 h2)
  have hsel : IsSel Q (rts t) (blkC Q s) := by
    rw [← ivl_sel Q J s hs t h1 h2]
    exact sel_spec Q (rts t) ht.2.1
  symm
  apply eq_umin_of_pos Q t ht.1
  · intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (h2 hv)
    rfl
  · intro β hβ hperp
    have hroot : ∀ a ∈ rts t, fm Q β (xv Q.chi a) = 0 := by
      intro a ha
      simp only [rts, Finset.mem_image] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      exact hperp v hv
    obtain ⟨c, hc, hsum⟩ := lemmaS Q (rts t) (blkC Q s) ht.2.1 hsel β hβ hroot
    have hpos : ∀ a ∈ blkC Q s \ rts t, IsNonneg (act' Q (umin Q s) (wallRoot Q (blkC Q s) a)) := by
      intro a ha
      obtain ⟨haC, hout⟩ := Finset.mem_sdiff.mp ha
      by_contra hn
      have hv : vmap Q (umin Q s) a ∈ lo Q s :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haC, fun h => hn h.2⟩, rfl⟩
      apply hout
      simp only [rts, Finset.mem_image]
      exact ⟨_, h1 hv, rfl⟩
    rw [hsum]
    intro i
    calc
      0 ≤ ∑ a ∈ blkC Q s \ rts t, c a * act' Q (umin Q s) (wallRoot Q (blkC Q s) a) i :=
        Finset.sum_nonneg fun a ha => mul_nonneg (hc a) (hpos a ha i)
      _ = _ := by simp [act', Finsupp.smul_apply, smul_eq_mul]

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- deleting a vertex of `lo s` lowers the rank: the
new face is in `M_u` (shorter `umin`, Proposition 3.1 (2)) or selects an earlier cluster (`ρ` drops, Step 2). -/
theorem K_down (Q : CoxFactor) (J : Finset Q.B) : ∀ s ∈ KE Q J, ∀ v ∈ lo Q s, rk Q (s.erase v) < rk Q s := by
  classical
  intro s hs v hv
  let t := s.erase v
  have hsub : t ⊆ s := Finset.erase_subset _ _
  have ht := (isComplex_KE Q J).2 s hs t hsub
  have hsface := face_KE Q J s hs
  have htface := face_KE Q J t ht
  have hCs : IsSel Q (rts s) (blkC Q s) := sel_spec Q _ hsface.2.1
  have hCt : IsSel Q (rts t) (blkC Q t) := sel_spec Q _ htface.2.1
  obtain ⟨hle, heq⟩ := umin_mono Q s t hsface.1 hsub
  let M := (clusters Q).sup (clRank Q)
  change Q.cs.length (umin Q t) * (M + 1) + clRank Q (blkC Q t) <
    Q.cs.length (umin Q s) * (M + 1) + clRank Q (blkC Q s)
  by_cases hlen : Q.cs.length (umin Q t) = Q.cs.length (umin Q s)
  · have hu := heq hlen
    obtain ⟨a, ha, hva⟩ := Finset.mem_image.mp hv
    obtain ⟨haC, hbad⟩ := Finset.mem_filter.mp ha
    have hrt : rts t ⊆ rts s := by
      intro b hb
      simp only [rts, Finset.mem_image] at hb ⊢
      obtain ⟨w, hw, rfl⟩ := hb
      exact ⟨w, hsub hw, rfl⟩
    have hout : a ∉ rts t := by
      simp only [rts, Finset.mem_image]
      rintro ⟨w, hw, hwa⟩
      have hpt := (umin_spec Q s hsface.1).1 w (hsub hw)
      have hgraph : vmap Q (umin Q s) w.root = w := by
        cases w with
        | mk b p => exact congrArg (CPFVtx.mk b) hpt
      apply (Finset.mem_erase.mp hw).1
      exact hgraph.symm.trans ((congrArg (vmap Q (umin Q s)) hwa).trans hva)
    have hw := wallRoot_spec Q (blkC Q s) hCs.1 a haC
    have hpos : IsNonneg (act' Q (umin Q s) (wallRoot Q (blkC Q s) a)) := by
      rw [← hu]
      obtain ⟨htcos, htmin⟩ := umin_spec Q t htface.1
      apply min_pos Q t htface.1 _ htcos htmin _ hw.1
      intro w hwt
      have hwr : w.root ∈ rts t := by
        simp only [rts, Finset.mem_image]
        exact ⟨w, hwt, rfl⟩
      exact hw.2.1 _ (hCs.2.1 (hrt hwr)) (fun e => hout (e ▸ hwr))
    have hne : blkC Q s ≠ sel Q (rts t) := by
      intro he
      have hsel : IsSel Q (rts t) (blkC Q s) := by rw [he]; exact hCt
      exact hbad ⟨hsel.2.2 a haC hout, hpos⟩
    have hr := clRank_spec Q (rts t) htface.2.1 (blkC Q s) hCs.1 (hrt.trans hCs.2.1) hne
    rw [hlen]
    exact Nat.add_lt_add_left hr _
  · have hbound : clRank Q (blkC Q t) ≤ M := Finset.le_sup hCt.1
    have hstep : (Q.cs.length (umin Q t) + 1) * (M + 1) ≤ Q.cs.length (umin Q s) * (M + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hstep
    omega

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- a one-face interval has `|B| - |J| = d + 1` vertices. -/
theorem K_crit (Q : CoxFactor) (J : Finset Q.B) :
    ∀ s ∈ KE Q J, lo Q s = hi Q J s → (s.card : ℤ) = dE Q J + 1 := by
  classical
  intro s hs heq
  let C := blkC Q s
  let u := umin Q s
  let g := fun a => act' Q u (wallRoot Q C a)
  let p := fun a => IsDown Q C a ∧ ∃ j ∈ J, g a = simpleRoot j
  let E := C.filter p
  have hsel : IsSel Q (rts s) C := sel_spec Q _ (face_KE Q J s hs).2.1
  have hinj : Set.InjOn g (↑E) := by
    intro a ha b hb hab
    have haC : a ∈ C := (Finset.mem_filter.mp ha).1
    have hbC : b ∈ C := (Finset.mem_filter.mp hb).1
    have hw := congrArg (Q.cs.geometricRepresentation u⁻¹) hab
    change Q.cs.geometricRepresentation u⁻¹ (Q.cs.geometricRepresentation u _) =
      Q.cs.geometricRepresentation u⁻¹ (Q.cs.geometricRepresentation u _) at hw
    simp only [Glue.geometricRepresentation_inv_apply_apply] at hw
    by_contra hne
    apply (wallRoot_spec Q C hsel.1 a haC).2.2
    rw [hw]
    exact (wallRoot_spec Q C hsel.1 b hbC).2.1 a haC hne
  have hsimple : Function.Injective (simpleRoot (B := Q.B)) := by
    intro i j he
    by_contra hij
    have hc := congrArg (fun f : Q.B →₀ ℝ => f i) he
    simpa [simpleRoot, Finsupp.single_apply, hij, Ne.symm hij] using hc
  have himage : E.image g = J.image simpleRoot := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, he⟩ := (Finset.mem_filter.mp ha).2.2
      exact Finset.mem_image.mpr ⟨j, hj, he.symm⟩
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha, _, hd, he⟩ := jwall Q J s hs j hj
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hd, j, hj, he⟩, he⟩
  have hE : E.card = J.card := by
    simpa only [Finset.card_image_of_injOn hinj, Finset.card_image_of_injective _ hsimple]
      using congrArg Finset.card himage
  obtain ⟨hlo, hhi⟩ := K_sub Q J s hs
  have hshi : s = hi Q J s := Finset.Subset.antisymm hhi (heq ▸ hlo)
  have hvmap : Function.Injective (vmap Q u) := fun _ _ h => congrArg CPFVtx.root h
  have hsCard : s.card = (C.filter fun a => ¬ p a).card := by
    calc
      s.card = (hi Q J s).card := congrArg Finset.card hshi
      _ = _ := Finset.card_image_of_injective _ hvmap
  have hparts := Finset.card_filter_add_card_filter_not (s := C) p
  have hC : C.card = Fintype.card Q.B := (Finset.mem_filter.mp hsel.1).2
  change (C.filter p).card = J.card at hE
  unfold dE
  omega

end HXBBVE

namespace HXBBVE

open F1

section Abstract

variable {V : Type*} [LinearOrder V]

/-- For a Boolean partition (`IsBoolPart`) with the number `d`: `H~_i(Δ; ℤ) = 0` for `i ≠ d`. -/
theorem boolPart_vanishing (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) {lo hi : Finset V → Finset V}
    {rk : Finset V → ℕ} {d : ℤ} (h : IsBoolPart Δ lo hi rk d) :
    ∀ i : ℤ, i ≠ d → Subsingleton (homology Δ i) :=
  morse_vanishing Δ hΔ (bpMatch Δ lo hi) (bpMatch_isMatching Δ hΔ h) (bpMatch_isAcyclic Δ hΔ h) d
    (bpMatch_critical Δ hΔ h)

end Abstract

end HXBBVE

namespace HXBBVE

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem K_ivl (Q : CoxFactor) (J : Finset Q.B) :
    ∀ s ∈ KE Q J, ∀ t : Finset (CPFVtx Q.B), lo Q s ⊆ t → t ⊆ hi Q J s →
      t ∈ KE Q J ∧ lo Q t = lo Q s ∧ hi Q J t = hi Q J s ∧ rk Q t = rk Q s := by
  intro s hs t h1 h2
  have hC := ivl_sel Q J s hs t h1 h2
  have hu := ivl_umin Q J s hs t h1 h2
  refine ⟨ivl_mem Q J s hs t h1 h2, ?_, ?_, ?_⟩
  · simp only [lo]; rw [hC, hu]
  · simp only [hi]; rw [hC, hu]
  · simp only [rk, hC, hu]

theorem KE_boolPart (Q : CoxFactor) (J : Finset Q.B) : IsBoolPart (KE Q J) (lo Q) (hi Q J) (rk Q) (dE Q J) :=
  ⟨K_sub Q J, K_ivl Q J, K_down Q J, K_crit Q J⟩

theorem bbve_glue : BBVE := by
  intro Q J i hi
  exact keo_homology Q J i (boolPart_vanishing (KE Q J) (isComplex_KE Q J) (KE_boolPart Q J) i hi)

end HXBBVE
