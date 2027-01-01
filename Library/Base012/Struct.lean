/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base012.Basic
public import Library.Base012.Glue
public import Library.Base001.Sphere
public import Library.Base002.JoinChain
public import Library.Base011.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12.Struct

open F1 F12

attribute [local instance high] Finset.decidableDforallFinset

section Helpers

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

theorem inl_mem_jf (s : Finset α) (t : Finset β) (v : α) :
    toLex (Sum.inl v : α ⊕ β) ∈ joinFace s t ↔ v ∈ s :=
  F2.JoinChain.inl_mem_joinFace s t v

theorem inr_mem_jf (s : Finset α) (t : Finset β) (w : β) :
    toLex (Sum.inr w : α ⊕ β) ∈ joinFace s t ↔ w ∈ t :=
  F2.JoinChain.inr_mem_joinFace s t w

theorem jf_ext {u u' : Finset (α ⊕ₗ β)}
    (hl : ∀ v : α, toLex (Sum.inl v : α ⊕ β) ∈ u ↔ toLex (Sum.inl v : α ⊕ β) ∈ u')
    (hr : ∀ w : β, toLex (Sum.inr w : α ⊕ β) ∈ u ↔ toLex (Sum.inr w : α ⊕ β) ∈ u') : u = u' :=
  F2.JoinChain.joinFace_ext hl hr

theorem jf_inj {s s₁ : Finset α} {t t₁ : Finset β} (h : joinFace s t = joinFace s₁ t₁) :
    s = s₁ ∧ t = t₁ :=
  F2.JoinChain.joinFace_inj h

theorem jf_LR (u : Finset (α ⊕ₗ β)) : joinFace (F2.joinL u) (F2.joinR u) = u :=
  F2.JoinChain.joinFace_joinL_joinR u

theorem L_jf (s : Finset α) (t : Finset β) : F2.joinL (joinFace s t) = s :=
  F2.JoinChain.joinL_joinFace s t

theorem R_jf (s : Finset α) (t : Finset β) : F2.joinR (joinFace s t) = t :=
  F2.JoinChain.joinR_joinFace s t

theorem card_jf (s : Finset α) (t : Finset β) : (joinFace s t).card = s.card + t.card :=
  F2.JoinChain.card_joinFace s t

theorem jf_empty : joinFace (∅ : Finset α) (∅ : Finset β) = ∅ :=
  F2.JoinChain.joinFace_empty

theorem jf_mem_jn (K : Finset (Finset α)) (L : Finset (Finset β)) (s : Finset α) (t : Finset β) :
    joinFace s t ∈ join K L ↔ s ∈ K ∧ t ∈ L :=
  F2.JoinChain.joinFace_mem_join K L s t

theorem jf_subset_iff (a a' : Finset α) (b b' : Finset β) :
    joinFace a b ⊆ joinFace a' b' ↔ a ⊆ a' ∧ b ⊆ b' := by
  constructor
  · intro h
    have h1 := F2.JoinChain.joinL_mono h
    have h2 := F2.JoinChain.joinR_mono h
    rw [L_jf, L_jf] at h1
    rw [R_jf, R_jf] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ x hx
    revert hx
    refine F2.JoinChain.lex_cases
      (fun x => x ∈ joinFace a b → x ∈ joinFace a' b') ?_ ?_ x
    · intro v hv
      rw [inl_mem_jf] at hv ⊢
      exact h1 hv
    · intro w hw
      rw [inr_mem_jf] at hw ⊢
      exact h2 hw

theorem jf_inter (a a' : Finset α) (b b' : Finset β) :
    joinFace a b ∩ joinFace a' b' = joinFace (a ∩ a') (b ∩ b') := by
  apply jf_ext
  · intro v
    simp only [Finset.mem_inter, inl_mem_jf]
  · intro w
    simp only [Finset.mem_inter, inr_mem_jf]

theorem jf_compl [Fintype α] [Fintype β] (a : Finset α) (b : Finset β) :
    (joinFace a b)ᶜ = joinFace aᶜ bᶜ := by
  apply jf_ext
  · intro v
    simp only [Finset.mem_compl, inl_mem_jf]
  · intro w
    simp only [Finset.mem_compl, inr_mem_jf]

theorem ie {γ : Type*} [DecidableEq γ] (a M : Finset γ) : a ∩ M = ∅ ↔ ∀ y ∈ a, y ∉ M := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_inter, not_and]

theorem sc {γ : Type*} [DecidableEq γ] [Fintype γ] (a M : Finset γ) : a ⊆ Mᶜ ↔ a ∩ M = ∅ := by
  rw [ie]
  simp only [Finset.subset_iff, Finset.mem_compl]

theorem mi {γ : Type*} [LinearOrder γ] (Δ : Finset (Finset γ)) (s A : Finset γ) :
    s ∈ induced Δ A ↔ s ∈ Δ ∧ s ⊆ A := by
  unfold F1.induced
  exact Finset.mem_filter

end Helpers

section Extra

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB]

/-- a join face lies in the block complex iff its parts are faces and one of them misses
its bad set. -/
theorem joinFace_mem_blockComplex (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (a : Finset VA) (b : Finset VB) :
    joinFace a b ∈ blockComplex A B MA MB ↔ a ∈ A ∧ b ∈ B ∧ (a ∩ MA = ∅ ∨ b ∩ MB = ∅) := by
  unfold blockComplex
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a', b'⟩, hp, he⟩
    obtain ⟨rfl, rfl⟩ := jf_inj he
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, h⟩, rfl⟩

/-- the faces of the block complex are the join faces `a ⊔ b` of the definition. -/
theorem mem_blockComplex (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (u : Finset (VA ⊕ₗ VB)) :
    u ∈ blockComplex A B MA MB ↔
      ∃ a ∈ A, ∃ b ∈ B, (a ∩ MA = ∅ ∨ b ∩ MB = ∅) ∧ joinFace a b = u := by
  constructor
  · intro hu
    rw [← jf_LR u, joinFace_mem_blockComplex] at hu
    exact ⟨_, hu.1, _, hu.2.1, hu.2.2, jf_LR u⟩
  · rintro ⟨a, ha, b, hb, h, rfl⟩
    exact (joinFace_mem_blockComplex A B MA MB a b).2 ⟨ha, hb, h⟩

/-- the vertex `y` of the `A` side as a face of a join. -/
theorem joinFace_singleton_left (y : VA) :
    joinFace ({y} : Finset VA) (∅ : Finset VB) = {toLex (Sum.inl y)} := by
  apply jf_ext
  · intro v
    rw [inl_mem_jf]
    simp
  · intro w
    rw [inr_mem_jf]
    simp

/-- the vertex `z` of the `B` side as a face of a join. -/
theorem joinFace_singleton_right (z : VB) :
    joinFace (∅ : Finset VA) ({z} : Finset VB) = {toLex (Sum.inr z)} := by
  apply jf_ext
  · intro v
    rw [inl_mem_jf]
    simp
  · intro w
    rw [inr_mem_jf]
    simp

/-- the elements of `joinFace MA MB` (the bad vertex set `M` of `X`). -/
theorem mem_joinFace_iff (MA : Finset VA) (MB : Finset VB) (c : VA ⊕ₗ VB) :
    c ∈ joinFace MA MB ↔ (∃ y ∈ MA, c = toLex (Sum.inl y)) ∨ (∃ z ∈ MB, c = toLex (Sum.inr z)) := by
  refine F2.JoinChain.lex_cases (fun c => c ∈ joinFace MA MB ↔
    (∃ y ∈ MA, c = toLex (Sum.inl y)) ∨ (∃ z ∈ MB, c = toLex (Sum.inr z))) ?_ ?_ c
  · intro v
    rw [inl_mem_jf]
    simp
  · intro w
    rw [inr_mem_jf]
    simp

/-- `A[MAᶜ]` has a vertex iff `A` has a vertex outside `MA`. -/
theorem hasVertex_induced_compl_iff [Fintype VA] (A : Finset (Finset VA)) (MA : Finset VA) :
    HasVertex (induced A MAᶜ) ↔ ∃ a : VA, ({a} : Finset VA) ∈ A ∧ a ∉ MA := by
  unfold F12.HasVertex
  simp only [mi, Finset.singleton_subset_iff, Finset.mem_compl]

end Extra

section Gen

variable {V : Type} [LinearOrder V]

/-- links of a Cohen-Macaulay complex are Cohen-Macaulay. -/
theorem isCM_link (X : Finset (Finset V)) (h : IsCM X) (s : Finset V) (hs : s ∈ X) :
    IsCM (link X s) := by
  refine ⟨F1.Sphere.isComplex_link X s h.1 hs, ?_⟩
  intro u hu
  rw [F1.Sphere.link_link X s u h.1 hu]
  have hu' := (F1.Sphere.mem_link X s u).1 hu
  apply h.2
  rw [Finset.union_comm]
  exact hu'.2.2

end Gen

section STRUCT

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB]

theorem blockComplex_eq_noEdge (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) : blockComplex A B MA MB = noEdgeComplex A B (MA ×ˢ MB) := by
  unfold blockComplex noEdgeComplex
  congr 1
  apply Finset.filter_congr
  rintro ⟨a, b⟩ -
  simp only [ie, Finset.mem_product, not_and]
  constructor
  · rintro (h | h) y hy z hz hyM
    · exact absurd hyM (h y hy)
    · exact h z hz
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨y, hy, hyM⟩, ⟨z, hz, hzM⟩⟩ := hc
    exact h y hy z hz hyM hzM

theorem blockComplex_isComplex (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) : IsComplex (blockComplex A B MA MB) := by
  refine ⟨?_, ?_⟩
  · rw [← jf_empty, joinFace_mem_blockComplex]
    exact ⟨hA.1, hB.1, Or.inl (Finset.empty_inter _)⟩
  · intro s hs t hts
    obtain ⟨a, ha, b, hb, hc, rfl⟩ := (mem_blockComplex A B MA MB s).1 hs
    rw [← jf_LR t] at hts ⊢
    rw [jf_subset_iff] at hts
    rw [joinFace_mem_blockComplex]
    refine ⟨hA.2 a ha _ hts.1, hB.2 b hb _ hts.2, ?_⟩
    rw [ie, ie] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (fun y hy => h y (hts.1 hy))
    · exact Or.inr (fun z hz => h z (hts.2 hz))

theorem blockComplex_eq_union [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) :
    blockComplex A B MA MB = join (induced A MAᶜ) B ∪ join A (induced B MBᶜ) := by
  ext u
  rw [← jf_LR u]
  generalize F2.joinL u = a
  generalize F2.joinR u = b
  simp only [Finset.mem_union, joinFace_mem_blockComplex, jf_mem_jn, mi, sc]
  tauto

theorem join_inter_join [Fintype VA] [Fintype VB] (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) :
    join (induced A MAᶜ) B ∩ join A (induced B MBᶜ) = join (induced A MAᶜ) (induced B MBᶜ) := by
  ext u
  rw [← jf_LR u]
  generalize F2.joinL u = a
  generalize F2.joinR u = b
  simp only [Finset.mem_inter, jf_mem_jn, mi, sc]
  tauto

theorem blockComplex_bad_independent (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB) :
    IsIndependent (blockComplex A B MA MB) (joinFace MA MB) := by
  intro u hu u' hu' hne hmem
  obtain ⟨a, ha, b, hb, hc, hab⟩ := (mem_blockComplex A B MA MB _).1 hmem
  have hu1 : u ∈ joinFace a b := hab ▸ Finset.mem_insert_self u {u'}
  have hu2 : u' ∈ joinFace a b := hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
  rw [ie, ie] at hc
  rcases (mem_joinFace_iff MA MB u).1 hu with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩ <;>
    rcases (mem_joinFace_iff MA MB u').1 hu' with ⟨y', hy', rfl⟩ | ⟨z', hz', rfl⟩
  · have hne' : y ≠ y' := fun h => hne (by rw [h])
    have hae : a = {y, y'} := by
      rw [← L_jf a b, hab]
      ext v
      rw [F2.JoinChain.mem_joinL]
      simp
    exact hIA y hy y' hy' hne' (hae ▸ ha)
  · rcases hc with h | h
    · exact h y ((inl_mem_jf a b y).1 hu1) hy
    · exact h z' ((inr_mem_jf a b z').1 hu2) hz'
  · rcases hc with h | h
    · exact h y' ((inl_mem_jf a b y').1 hu2) hy'
    · exact h z ((inr_mem_jf a b z).1 hu1) hz
  · have hne' : z ≠ z' := fun h => hne (by rw [h])
    have hbe : b = {z, z'} := by
      rw [← R_jf a b, hab]
      ext v
      rw [F2.JoinChain.mem_joinR]
      simp
    exact hIB z hz z' hz' hne' (hbe ▸ hb)

theorem induced_blockComplex_good [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) :
    induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ = join (induced A MAᶜ) (induced B MBᶜ) := by
  ext u
  rw [← jf_LR u]
  generalize F2.joinL u = a
  generalize F2.joinR u = b
  simp only [mi, joinFace_mem_blockComplex, jf_mem_jn, jf_compl, jf_subset_iff, sc]
  tauto

theorem card_inter_bad [Fintype VA] [Fintype VB] (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hIA : IsIndependent A MA) (hIB : IsIndependent B MB) :
    ∀ s ∈ blockComplex A B MA MB, s ∉ join (induced A MAᶜ) (induced B MBᶜ) →
      (s ∩ joinFace MA MB).card = 1 := by
  intro s hs hsY
  obtain ⟨a, ha, b, hb, hc, rfl⟩ := (mem_blockComplex A B MA MB s).1 hs
  have h1 : (a ∩ MA).card ≤ 1 := by
    refine Finset.card_le_one.2 (fun y hy y' hy' => ?_)
    by_contra hne
    rw [Finset.mem_inter] at hy hy'
    refine hIA y hy.2 y' hy'.2 hne (hA.2 a ha _ ?_)
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hy.1
    · exact hy'.1
  have h2 : (b ∩ MB).card ≤ 1 := by
    refine Finset.card_le_one.2 (fun y hy y' hy' => ?_)
    by_contra hne
    rw [Finset.mem_inter] at hy hy'
    refine hIB y hy.2 y' hy'.2 hne (hB.2 b hb _ ?_)
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hy.1
    · exact hy'.1
  have hn : ¬ (a ∩ MA = ∅ ∧ b ∩ MB = ∅) := by
    intro h
    apply hsY
    rw [jf_mem_jn, mi, mi, sc, sc]
    exact ⟨⟨ha, h.1⟩, hb, h.2⟩
  rw [jf_inter, card_jf]
  rcases hc with h | h
  · have hb' : b ∩ MB ≠ ∅ := fun h' => hn ⟨h, h'⟩
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hb')
    rw [h, Finset.card_empty]
    omega
  · have ha' : a ∩ MA ≠ ∅ := fun h' => hn ⟨h', h⟩
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 ha')
    rw [h, Finset.card_empty]
    omega

theorem induced_blockComplex_left [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) (hB : IsComplex B) :
    induced (blockComplex A B MA MB) (joinFace (Finset.univ : Finset VA) (∅ : Finset VB)) =
      join A ({∅} : Finset (Finset VB)) := by
  ext u
  rw [← jf_LR u]
  generalize F2.joinL u = a
  generalize F2.joinR u = b
  rw [mi, joinFace_mem_blockComplex, jf_subset_iff, jf_mem_jn, Finset.mem_singleton,
    Finset.subset_empty]
  constructor
  · rintro ⟨⟨ha, -, -⟩, -, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, hB.1, Or.inr (Finset.empty_inter _)⟩, Finset.subset_univ _, rfl⟩

theorem induced_blockComplex_right [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) :
    induced (blockComplex A B MA MB) (joinFace (∅ : Finset VA) (Finset.univ : Finset VB)) =
      join ({∅} : Finset (Finset VA)) B := by
  ext u
  rw [← jf_LR u]
  generalize F2.joinL u = a
  generalize F2.joinR u = b
  rw [mi, joinFace_mem_blockComplex, jf_subset_iff, jf_mem_jn, Finset.mem_singleton,
    Finset.subset_empty]
  constructor
  · rintro ⟨⟨-, hb, -⟩, rfl, -⟩
    exact ⟨rfl, hb⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨⟨hA.1, hb, Or.inl (Finset.empty_inter _)⟩, rfl, Finset.subset_univ _⟩

theorem simpIso_induced_blockComplex [Fintype VA] [Fintype VB] (A : Finset (Finset VA))
    (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A)
    (hB : IsComplex B) :
    SimpIso (induced (blockComplex A B MA MB) (joinFace (Finset.univ : Finset VA) (∅ : Finset VB))) A ∧
      SimpIso (induced (blockComplex A B MA MB) (joinFace (∅ : Finset VA) (Finset.univ : Finset VB)))
        B := by
  refine ⟨?_, ?_⟩
  · rw [induced_blockComplex_left A B MA MB hB]
    exact F11.simpIso_join_empty_right (W := VB) A hA
  · rw [induced_blockComplex_right A B MA MB hA]
    exact F11.simpIso_join_empty_left (W := VA) B hB

end STRUCT

section JF

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem isCM_of_isCM_join (P : Finset (Finset V)) (Q : Finset (Finset V')) (h : IsCM (join P Q)) :
    IsCM P ∧ IsCM Q := by
  have hJ := h.1
  have h0 : joinFace (∅ : Finset V) (∅ : Finset V') ∈ join P Q := by
    rw [jf_empty]
    exact hJ.1
  rw [jf_mem_jn] at h0
  have hP : IsComplex P := by
    refine ⟨h0.1, fun s hs t hts => ?_⟩
    have hs' : joinFace s (∅ : Finset V') ∈ join P Q := (jf_mem_jn P Q s ∅).2 ⟨hs, h0.2⟩
    have := hJ.2 _ hs' (joinFace t (∅ : Finset V')) ((jf_subset_iff t s ∅ ∅).2 ⟨hts, subset_rfl⟩)
    exact ((jf_mem_jn P Q t ∅).1 this).1
  have hQ : IsComplex Q := by
    refine ⟨h0.2, fun s hs t hts => ?_⟩
    have hs' : joinFace (∅ : Finset V) s ∈ join P Q := (jf_mem_jn P Q ∅ s).2 ⟨h0.1, hs⟩
    have := hJ.2 _ hs' (joinFace (∅ : Finset V) t) ((jf_subset_iff ∅ ∅ t s).2 ⟨subset_rfl, hts⟩)
    exact ((jf_mem_jn P Q ∅ t).1 this).2
  refine ⟨?_, ?_⟩
  · have key : IsCM (join P ({∅} : Finset (Finset V'))) := by
      by_cases hQe : Q = {∅}
      · rw [← hQe]
        exact h
      · obtain ⟨t, ht, -⟩ := F11.exists_nonempty_facet Q hQ hQe
        have htQ : t ∈ Q := by
          unfold F1.facets at ht
          exact (Finset.mem_filter.1 ht).1
        have hmem : joinFace (∅ : Finset V) t ∈ join P Q := (jf_mem_jn P Q ∅ t).2 ⟨h0.1, htQ⟩
        have hl := isCM_link _ h _ hmem
        have e : link (join P Q) (joinFace (∅ : Finset V) t) = join P (link Q t) :=
          F11.link_join_right P Q t
        rw [e, F11.link_facet Q hQ t ht] at hl
        exact hl
    exact (F11.simpIso_isCM _ _ (F11.simpIso_join_empty_right (W := V') P hP)).1 key
  · have key : IsCM (join ({∅} : Finset (Finset V)) Q) := by
      by_cases hPe : P = {∅}
      · rw [← hPe]
        exact h
      · obtain ⟨t, ht, -⟩ := F11.exists_nonempty_facet P hP hPe
        have htP : t ∈ P := by
          unfold F1.facets at ht
          exact (Finset.mem_filter.1 ht).1
        have hmem : joinFace t (∅ : Finset V') ∈ join P Q := (jf_mem_jn P Q t ∅).2 ⟨htP, h0.2⟩
        have hl := isCM_link _ h _ hmem
        have e : link (join P Q) (joinFace t (∅ : Finset V')) = join (link P t) Q :=
          F11.link_join_left P Q t
        rw [e, F11.link_facet P hP t ht] at hl
        exact hl
    exact (F11.simpIso_isCM _ _ (F11.simpIso_join_empty_left (W := V) Q hQ)).1 key

end JF

end F12.Struct
