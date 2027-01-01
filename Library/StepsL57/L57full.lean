/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL57.L57full.Part4
public import Library.Base011.Iso
public import Library.Base002.Main
public import Library.StepsL57.Identc1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open TwistedCore
theorem lq92_RELSHPC : AST.RELSHPC := by
  exact fun hp hc => lq74_RELSHELL hp hc (lq74_TREEBIJ hp hc)

namespace LQ92PC

open AST
open Classical

section Kit

variable {t m : ℕ}

theorem compat_symm {v u : AV t m} (h : AST.Compatible v u) : AST.Compatible u v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun e => h1 e.symm, ?_, ?_, h5, h4, fun C a b => (h6 C b a).symm, fun C a b => (h7 C b a).symm⟩
  · unfold AST.Lam at *
    rcases h2 with h | h | h
    · left; unfold AST.Perp at *; omega
    · right; right; exact h
    · right; left; exact h
  · intro hp
    exact (h3 (by unfold AST.Perp at *; omega)).symm

theorem chain_agree {S : Finset (Fin t)} (c : AST.MaxChainOn S) (i j : Fin ((S.card + 1) / 2)) :
    AST.Agree (c.mem i) (c.mem j) := by
  intro C hi hj
  rcases le_total i j with h | h
  · exact (c.mono i j h C hi).symm
  · exact c.mono j i h C hj

theorem pq_even {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hA : AST.OpenA n L pos) :
    ((AST.setP L pos).card + (AST.setM L pos).card) % 2 = 0 := by
  obtain ⟨⟨hLpos, hn4, hneven, hwtn, hpar⟩, hk1, hq1⟩ := hA
  have h1 := LQ92Aux.wt_mod2 L Finset.univ
  have h2 : (Finset.univ.filter (fun C => L C % 2 = 1)) = AST.setP L pos ∪ AST.setM L pos := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, AST.setP, AST.setM, AST.IsP, AST.IsM]
    cases hpc : pos C <;> simp
  have h3 : Disjoint (AST.setP L pos) (AST.setM L pos) := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    simp only [AST.setP, AST.setM, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP, AST.IsM] at h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)
  rw [h2, Finset.card_union_of_disjoint h3] at h1
  unfold AST.wt at hwtn
  rw [hwtn] at h1
  omega

/-- The weight left outside a set of weight `n - 1` is one cycle of length one or nothing. -/
theorem out_one {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hA : AST.OpenA n L pos) {S : Finset (Fin t)}
    (hw : AST.wt L S = 2 * (n / 2) - 1) : ∑ x ∈ Finset.univ \ S, L x = 1 := by
  obtain ⟨⟨hLpos, hn4, hneven, hwtn, hpar⟩, hk1, hq1⟩ := hA
  have hsplit := Finset.sum_sdiff (f := L) (Finset.subset_univ S)
  unfold AST.wt at hw hwtn
  omega

theorem out_le {L : Fin t → ℕ} {S : Finset (Fin t)} (h1 : ∑ x ∈ Finset.univ \ S, L x = 1) {C : Fin t} (hC : C ∉ S) :
    L C ≤ 1 := by
  rw [← h1]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hC⟩)

theorem out_two {L : Fin t → ℕ} {S : Finset (Fin t)} (h1 : ∑ x ∈ Finset.univ \ S, L x = 1) (hL : ∀ C, 0 < L C)
    {C D : Fin t} (hC : C ∉ S) (hD : D ∉ S) : C = D := by
  by_contra hne
  have hsub : ({C, D} : Finset (Fin t)) ⊆ Finset.univ \ S := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hC⟩
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hD⟩
  have := Finset.sum_le_sum_of_subset (f := L) hsub
  rw [Finset.sum_pair hne, h1] at this
  have := hL C
  have := hL D
  omega

/-- Spin clauses are automatic (1.3): a left set of weight `n - 1` leaves `N` empty and `M` one cycle of length one. -/
theorem spin_left {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hA : AST.OpenA n L pos) {S : Finset (Fin t)}
    (hS : S ⊆ AST.setP L pos ∪ AST.setE L pos) (hw : AST.wt L S = 2 * (n / 2) - 1) :
    AST.setN L pos = ∅ ∧ ∃ C₀, AST.setM L pos = {C₀} ∧ L C₀ = 1 := by
  have h1 := out_one hA hw
  have hL := hA.1.1
  have hq1 := hA.2.2
  have hnotS : ∀ C, (C ∈ AST.setM L pos ∨ C ∈ AST.setN L pos) → C ∉ S := by
    intro C hC hCS
    have := hS hCS
    simp only [Finset.mem_union, AST.setP, AST.setE, AST.setM, AST.setN, Finset.mem_filter, Finset.mem_univ, true_and,
      AST.IsP, AST.IsE, AST.IsM, AST.IsN] at this hC
    rcases hC with h | h <;> rcases this with h' | h' <;> exact absurd (h.1.symm.trans h'.1) (by decide)
  refine ⟨?_, ?_⟩
  · by_contra hne
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hle := out_le h1 (hnotS C (Or.inr hC))
    simp only [AST.setN, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsN] at hC
    have := hL C
    omega
  · obtain ⟨C₀, hC₀⟩ := Finset.card_pos.1 (by omega : 0 < (AST.setM L pos).card)
    refine ⟨C₀, ?_, ?_⟩
    · apply Finset.eq_singleton_iff_unique_mem.2
      exact ⟨hC₀, fun C hC => out_two h1 hL (hnotS C (Or.inl hC)) (hnotS C₀ (Or.inl hC₀))⟩
    · have := out_le h1 (hnotS C₀ (Or.inl hC₀))
      have := hL C₀
      omega

theorem spin_right {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hA : AST.OpenA n L pos) {S : Finset (Fin t)}
    (hS : S ⊆ AST.setM L pos ∪ AST.setE L pos) (hw : AST.wt L S = 2 * (n / 2) - 1) :
    AST.setN L pos = ∅ ∧ ∃ C₀, AST.setP L pos = {C₀} ∧ L C₀ = 1 := by
  have h1 := out_one hA hw
  have hL := hA.1.1
  have hpar := hA.1.2.2.2.2
  have hpq := pq_even hA
  have hnotS : ∀ C, (C ∈ AST.setP L pos ∨ C ∈ AST.setN L pos) → C ∉ S := by
    intro C hC hCS
    have := hS hCS
    simp only [Finset.mem_union, AST.setP, AST.setE, AST.setM, AST.setN, Finset.mem_filter, Finset.mem_univ, true_and,
      AST.IsP, AST.IsE, AST.IsM, AST.IsN] at this hC
    rcases hC with h | h <;> rcases this with h' | h'
    · exact absurd (h.1.symm.trans h'.1) (by decide)
    · exact absurd h'.2 (by omega)
    · exact absurd h'.2 (by omega)
    · exact absurd (h.1.symm.trans h'.1) (by decide)
  have hN : AST.setN L pos = ∅ := by
    by_contra hne
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hle := out_le h1 (hnotS C (Or.inr hC))
    simp only [AST.setN, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsN] at hC
    have := hL C
    omega
  refine ⟨hN, ?_⟩
  have hp1 : 0 < (AST.setP L pos).card := by
    rw [hN, Finset.card_empty] at hpar
    omega
  obtain ⟨C₀, hC₀⟩ := Finset.card_pos.1 hp1
  refine ⟨C₀, ?_, ?_⟩
  · apply Finset.eq_singleton_iff_unique_mem.2
    exact ⟨hC₀, fun C hC => out_two h1 hL (hnotS C (Or.inl hC)) (hnotS C₀ (Or.inl hC₀))⟩
  · have := out_le h1 (hnotS C₀ (Or.inl hC₀))
    have := hL C₀
    omega

end Kit

end LQ92PC
namespace LQ92PC

open AST
open Classical

section Add

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- Kind of a valid vertex: its primary set lies in `P ∪ E` unless it is right, in `M ∪ E` unless it is left, in `E` if a block. -/
theorem prim_PE {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v) (h : AST.hi v ≠ n / 2 + 1) :
    AST.prim v ⊆ AST.setP L pos ∪ AST.setE L pos := by
  by_cases h0 : AST.lo v = 0
  · exact (hv.2.2.1 h0).1
  · have hI := hv.1
    unfold AST.IsInterval at hI
    have hb := (hv.2.2.2.2.1 (by unfold AST.IsBlock; omega)).1
    exact hb.trans Finset.subset_union_right

theorem prim_ME {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v) (h : AST.lo v ≠ 0) :
    AST.prim v ⊆ AST.setM L pos ∪ AST.setE L pos := by
  by_cases h0 : AST.hi v = n / 2 + 1
  · exact (hv.2.2.2.1 h0).1
  · have hI := hv.1
    unfold AST.IsInterval at hI
    have hb := (hv.2.2.2.2.1 (by unfold AST.IsBlock; omega)).1
    exact hb.trans Finset.subset_union_right

theorem prim_E {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v) (h0 : AST.lo v ≠ 0) (h : AST.hi v ≠ n / 2 + 1) :
    AST.prim v ⊆ AST.setE L pos := by
  have hI := hv.1
  unfold AST.IsInterval at hI
  exact (hv.2.2.2.2.1 (by unfold AST.IsBlock; omega)).1

theorem PE_disj {C : Fin t} (h1 : C ∈ AST.setP L pos) (h2 : C ∈ AST.setE L pos) : False := by
  simp only [AST.setP, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP, AST.IsE] at h1 h2
  omega

theorem ME_disj {C : Fin t} (h1 : C ∈ AST.setM L pos) (h2 : C ∈ AST.setE L pos) : False := by
  simp only [AST.setM, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM, AST.IsE] at h1 h2
  rw [h1.1] at h2
  exact absurd h2.1 (by decide)

theorem PM_disj {C : Fin t} (h1 : C ∈ AST.setP L pos) (h2 : C ∈ AST.setM L pos) : False := by
  simp only [AST.setM, AST.setP, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM, AST.IsP] at h1 h2
  rw [h1.1] at h2
  exact absurd h2.1 (by decide)

theorem of_mem_filter_pred {α : Type*} {p : α → Prop} {inst : DecidablePred p} {S : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst S) : p a := (Finset.mem_filter.1 h).2

/-- The recorded `X`-sign of a face vertex at a cycle of `P` is a member of the left chain. -/
theorem fX_P {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {x : AV t (n / 2)} (hx : x ∈ F)
    {C : Fin t} (hCP : C ∈ AST.setP L pos) (hC : AST.fX x C ≠ none) : ∃ j, AST.fX x C = cL.mem j C := by
  have hval := (Finset.mem_filter.1 (LQ92Red.of_mem_filter' hF)).2.1 x hx
  have hpc := of_mem_filter_pred hF x hx
  have hCd : C ∈ AST.dom (AST.fX x) := LQ92Aux.mem_dom.2 hC
  by_cases h0 : AST.lo x = 0
  · obtain ⟨j, hj⟩ := hpc.1 h0
    refine ⟨j, ?_⟩
    rw [hj]
    simp only [AST.restr]
    rw [if_pos hCP]
  · exfalso
    by_cases h1 : AST.hi x = n / 2 + 1
    · rw [(hval.2.2.2.1 h1).2.1] at hCd
      simp at hCd
    · have hI := hval.1
      unfold AST.IsInterval at hI
      have hb := hval.2.2.2.2.1 (by unfold AST.IsBlock; omega)
      rw [hb.2.1] at hCd
      exact PE_disj hCP (hb.1 hCd)

theorem fY_M {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {x : AV t (n / 2)} (hx : x ∈ F)
    {C : Fin t} (hCM : C ∈ AST.setM L pos) (hC : AST.fY x C ≠ none) : ∃ j, AST.fY x C = cR.mem j C := by
  have hval := (Finset.mem_filter.1 (LQ92Red.of_mem_filter' hF)).2.1 x hx
  have hpc := of_mem_filter_pred hF x hx
  have hCd : C ∈ AST.dom (AST.fY x) := LQ92Aux.mem_dom.2 hC
  by_cases h1 : AST.hi x = n / 2 + 1
  · obtain ⟨j, hj⟩ := hpc.2.1 h1
    refine ⟨j, ?_⟩
    rw [hj]
    simp only [AST.restr]
    rw [if_pos hCM]
  · exfalso
    by_cases h0 : AST.lo x = 0
    · rw [(hval.2.2.1 h0).2.2] at hCd
      simp at hCd
    · have hI := hval.1
      unfold AST.IsInterval at hI
      have hb := hval.2.2.2.2.1 (by unfold AST.IsBlock; omega)
      rw [hb.2.2] at hCd
      exact ME_disj hCM (hb.1 hCd)

/-- The new vertex of the split lemma (step 9), from its interval, primary set and the two sign sources. -/
noncomputable def newV (α β : ℕ) (hα : α < n / 2 + 2) (hβ : β < n / 2 + 2) (SJ : Finset (Fin t))
    (σL σR : Fin t → Option Bool) (gX gY : Fin t → Bool) : AV t (n / 2) :=
  (⟨α, hα⟩, ⟨β, hβ⟩, SJ,
    fun C => if C ∈ SJ ∧ β ≠ n / 2 + 1 then (if C ∈ AST.setP L pos then σL C else some (gX C)) else none,
    fun C => if C ∈ SJ ∧ α ≠ 0 then (if C ∈ AST.setM L pos then σR C else some (gY C)) else none)

end Add

end LQ92PC
namespace LQ92PC

open AST
open Classical

section Add2

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- A node with interval `[a, b]`, primary set `S` and children `K` (strictly separated, inside
`[a, b]`, with primary sets inside `S`), such that every face vertex contains the node, lies under a child, or is disjoint from it;
a new interval `[α, β]` properly inside `[a, b]`, holding an own cell `c` of the node, that adopts or avoids every child; a set `A` of
residual cycles of the right kind; sign sources for its footprints; the weight condition. Then the new vertex extends the face
inside the piece. -/
theorem add_vertex (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (a b : ℕ) (S : Finset (Fin t)) (K : Finset (AV t (n / 2)))
    (hb : b ≤ n / 2 + 1) (hK : K ⊆ F)
    (hKin : ∀ k ∈ K, AST.Sub a b (AST.lo k) (AST.hi k) ∧ AST.prim k ⊆ S)
    (hcls : ∀ x ∈ F, (AST.Sub (AST.lo x) (AST.hi x) a b ∧ S ⊆ AST.prim x) ∨
      (∃ k ∈ K, AST.Sub (AST.lo k) (AST.hi k) (AST.lo x) (AST.hi x) ∧ AST.prim x ⊆ AST.prim k) ∨
      (AST.Perp (AST.lo x) (AST.hi x) a b ∧ Disjoint (AST.prim x) S))
    (α β : ℕ) (hα : a ≤ α) (hαβ : α < β) (hβ : β ≤ b) (hne : (α, β) ≠ (a, b))
    (c : ℕ) (hc1 : α ≤ c) (hc2 : c < β) (hc3 : ∀ k ∈ K, ¬ (AST.lo k ≤ c ∧ c < AST.hi k))
    (hadopt : ∀ k ∈ K, AST.Sub α β (AST.lo k) (AST.hi k) ∨ AST.Perp (AST.lo k) (AST.hi k) α β)
    (A : Finset (Fin t)) (hAS : A ⊆ S) (hAK : ∀ k ∈ K, Disjoint A (AST.prim k))
    (hAL : α = 0 → A ⊆ AST.setP L pos ∪ AST.setE L pos)
    (hAR : β = n / 2 + 1 → A ⊆ AST.setM L pos ∪ AST.setE L pos)
    (hAB : α ≠ 0 → β ≠ n / 2 + 1 → A ⊆ AST.setE L pos)
    (σL σR : Fin t → Option Bool)
    (hσL : α = 0 → σL ∈ Set.range cL.mem ∧
      AST.dom σL = (A ∪ (K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k))).biUnion AST.prim) ∩ AST.setP L pos)
    (hσR : β = n / 2 + 1 → σR ∈ Set.range cR.mem ∧
      AST.dom σR = (A ∪ (K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k))).biUnion AST.prim) ∩ AST.setM L pos)
    (hw : AST.wt L (A ∪ (K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k))).biUnion AST.prim) = AST.cap (n / 2) α β) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  have hpc := of_mem_filter_pred hF
  set Kad := K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k)) with hKad
  set SJ := A ∪ Kad.biUnion AST.prim with hSJ
  have hKv : ∀ k ∈ K, AST.ValidVertex n L pos k := fun k hk => hval k (hK hk)
  have hKlt : ∀ k ∈ K, AST.lo k < AST.hi k := fun k hk => (hKv k hk).1.1
  have hnotfull : ¬ (α = 0 ∧ β = n / 2 + 1) := by
    rintro ⟨h1, h2⟩
    exact hne (by rw [show a = α by omega, show b = β by omega])
  -- the primary set lies in S and is a disjoint union
  have hSJS : SJ ⊆ S := by
    intro C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact hAS h
    · obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 h
      exact (hKin k (Finset.mem_filter.1 hk).1).2 hCk
  -- kinds of the primary set
  have hSJL : β ≠ n / 2 + 1 → α = 0 → SJ ⊆ AST.setP L pos ∪ AST.setE L pos := by
    intro hbm h0 C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact hAL h0 h
    · obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 h
      obtain ⟨hkK, hks⟩ := Finset.mem_filter.1 hk
      unfold AST.Sub at hks
      exact prim_PE (hKv k hkK) (by omega) hCk
  have hSJR : α ≠ 0 → β = n / 2 + 1 → SJ ⊆ AST.setM L pos ∪ AST.setE L pos := by
    intro h0 hbm C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact hAR hbm h
    · obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 h
      obtain ⟨hkK, hks⟩ := Finset.mem_filter.1 hk
      unfold AST.Sub at hks
      exact prim_ME (hKv k hkK) (by omega) hCk
  have hSJB : α ≠ 0 → β ≠ n / 2 + 1 → SJ ⊆ AST.setE L pos := by
    intro h0 hbm C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact hAB h0 hbm h
    · obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 h
      obtain ⟨hkK, hks⟩ := Finset.mem_filter.1 hk
      unfold AST.Sub at hks
      exact prim_E (hKv k hkK) (by omega) (by omega) hCk
  have hSJnotPE : β ≠ n / 2 + 1 → SJ ⊆ AST.setP L pos ∪ AST.setE L pos := by
    intro hbm
    by_cases h0 : α = 0
    · exact hSJL hbm h0
    · exact (hSJB h0 hbm).trans Finset.subset_union_right
  have hSJnotME : α ≠ 0 → SJ ⊆ AST.setM L pos ∪ AST.setE L pos := by
    intro h0
    by_cases hbm : β = n / 2 + 1
    · exact hSJR h0 hbm
    · exact (hSJB h0 hbm).trans Finset.subset_union_right
  let v : AV t (n / 2) := newV (L := L) (pos := pos) α β (by omega) (by omega) SJ σL σR gX gY
  have hlo : AST.lo v = α := rfl
  have hhi : AST.hi v = β := rfl
  have hprim : AST.prim v = SJ := rfl
  have hfX : ∀ C, AST.fX v C = if C ∈ SJ ∧ β ≠ n / 2 + 1 then (if C ∈ AST.setP L pos then σL C else some (gX C)) else none :=
    fun C => rfl
  have hfY : ∀ C, AST.fY v C = if C ∈ SJ ∧ α ≠ 0 then (if C ∈ AST.setM L pos then σR C else some (gY C)) else none :=
    fun C => rfl
  -- the domains
  have hdomX : β ≠ n / 2 + 1 → AST.dom (AST.fX v) = SJ := by
    intro hbm
    ext C
    rw [LQ92Aux.mem_dom, hfX]
    by_cases hC : C ∈ SJ
    · rw [if_pos ⟨hC, hbm⟩]
      by_cases hP : C ∈ AST.setP L pos
      · rw [if_pos hP]
        have h0 : α = 0 := by
          by_contra h0
          exact PE_disj hP (hSJB h0 hbm hC)
        have := (hσL h0).2
        have hm : C ∈ AST.dom σL := by rw [this]; exact Finset.mem_inter.2 ⟨hC, hP⟩
        exact ⟨fun _ => hC, fun _ => LQ92Aux.mem_dom.1 hm⟩
      · rw [if_neg hP]; simp [hC]
    · rw [if_neg (fun h => hC h.1)]; simp [hC]
  have hdomY : α ≠ 0 → AST.dom (AST.fY v) = SJ := by
    intro h0
    ext C
    rw [LQ92Aux.mem_dom, hfY]
    by_cases hC : C ∈ SJ
    · rw [if_pos ⟨hC, h0⟩]
      by_cases hM : C ∈ AST.setM L pos
      · rw [if_pos hM]
        have hbm : β = n / 2 + 1 := by
          by_contra hbm
          exact ME_disj hM (hSJB h0 hbm hC)
        have := (hσR hbm).2
        have hm : C ∈ AST.dom σR := by rw [this]; exact Finset.mem_inter.2 ⟨hC, hM⟩
        exact ⟨fun _ => hC, fun _ => LQ92Aux.mem_dom.1 hm⟩
      · rw [if_neg hM]; simp [hC]
    · rw [if_neg (fun h => hC h.1)]; simp [hC]
  have hdomX0 : β = n / 2 + 1 → AST.dom (AST.fX v) = ∅ := by
    intro hbm; ext C; rw [LQ92Aux.mem_dom, hfX, if_neg (fun h => h.2 hbm)]; simp
  have hdomY0 : α = 0 → AST.dom (AST.fY v) = ∅ := by
    intro h0; ext C; rw [LQ92Aux.mem_dom, hfY, if_neg (fun h => h.2 h0)]; simp
  -- validity
  have hvalid : AST.ValidVertex n L pos v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold AST.IsInterval; rw [hlo, hhi]; omega
    · rw [hprim, hlo, hhi]; exact hw
    · intro h0
      rw [hlo] at h0
      have hbm : β ≠ n / 2 + 1 := fun h => hnotfull ⟨h0, h⟩
      exact ⟨hSJL hbm h0, hdomX hbm, hdomY0 h0⟩
    · intro hbm
      rw [hhi] at hbm
      have h0 : α ≠ 0 := fun h => hnotfull ⟨h, hbm⟩
      exact ⟨hSJR h0 hbm, hdomX0 hbm, hdomY h0⟩
    · intro hblk
      unfold AST.IsBlock at hblk
      rw [hlo, hhi] at hblk
      exact ⟨hSJB (by omega) (by omega), hdomX (by omega), hdomY (by omega)⟩
    · intro hsp
      unfold AST.IsLeftSpin at hsp
      rw [hlo, hhi] at hsp
      apply spin_left hA (hSJL (by omega) hsp.1)
      rw [hw, hsp.1, hsp.2]
      unfold AST.cap
      split_ifs with h <;> omega
    · intro hsp
      unfold AST.IsRightSpin at hsp
      rw [hlo, hhi] at hsp
      apply spin_right hA (hSJR (by omega) hsp.2)
      rw [hw, hsp.1, hsp.2]
      unfold AST.cap
      split_ifs with h <;> omega
  -- signs agree with every face vertex
  have hagX : ∀ x ∈ F, AST.Agree (AST.fX v) (AST.fX x) := by
    intro x hx C h1 h2
    rw [hfX] at h1 ⊢
    by_cases hc : C ∈ SJ ∧ β ≠ n / 2 + 1
    · rw [if_pos hc] at h1 ⊢
      rcases Finset.mem_union.1 (hSJnotPE hc.2 hc.1) with hP | hE
      · rw [if_pos hP] at h1 ⊢
        have h0 : α = 0 := by
          by_contra h0
          exact PE_disj hP (hSJB h0 hc.2 hc.1)
        obtain ⟨⟨i, hi⟩, -⟩ := hσL h0
        obtain ⟨j, hj⟩ := fX_P hF hx hP h2
        rw [← hi, hj]
        rw [← hi] at h1
        rw [hj] at h2
        exact chain_agree cL i j C h1 h2
      · have hnP : C ∉ AST.setP L pos := fun hP => PE_disj hP hE
        rw [if_neg hnP]
        exact ((hpc x hx).2.2.1 C hE h2).symm
    · rw [if_neg hc] at h1; exact absurd rfl h1
  have hagY : ∀ x ∈ F, AST.Agree (AST.fY v) (AST.fY x) := by
    intro x hx C h1 h2
    rw [hfY] at h1 ⊢
    by_cases hc : C ∈ SJ ∧ α ≠ 0
    · rw [if_pos hc] at h1 ⊢
      rcases Finset.mem_union.1 (hSJnotME hc.2 hc.1) with hM | hE
      · rw [if_pos hM] at h1 ⊢
        have hbm : β = n / 2 + 1 := by
          by_contra hbm
          exact ME_disj hM (hSJB hc.2 hbm hc.1)
        obtain ⟨⟨i, hi⟩, -⟩ := hσR hbm
        obtain ⟨j, hj⟩ := fY_M hF hx hM h2
        rw [← hi, hj]
        rw [← hi] at h1
        rw [hj] at h2
        exact chain_agree cR i j C h1 h2
      · have hnM : C ∉ AST.setM L pos := fun hM => ME_disj hM hE
        rw [if_neg hnM]
        exact ((hpc x hx).2.2.2 C hE h2).symm
    · rw [if_neg hc] at h1; exact absurd rfl h1
  -- compatibility with every face vertex
  have hne2 : α ≠ a ∨ β ≠ b := by
    by_contra h; push_neg at h; exact hne (by rw [h.1, h.2])
  have hcompv : ∀ x ∈ F, AST.Compatible v x := by
    intro x hx
    have hxlt := (hval x hx).1.1
    have hagx := hagX x hx
    have hagy := hagY x hx
    rcases hcls x hx with ⟨h1, h1s⟩ | ⟨k, hk, h1, hxk⟩ | ⟨h1, h1s⟩
    · simp only [AST.Sub] at h1
      refine ⟨?_, ?_, ?_, ?_, ?_, hagx, hagy⟩ <;>
        simp only [hlo, hhi, hprim, AST.Lam, AST.Sub, AST.Perp, ne_eq, Prod.mk.injEq]
      · omega
      · omega
      · intro h; exfalso; omega
      · intro _; exact hSJS.trans h1s
      · intro h; exfalso; omega
    · have hk3 : c < AST.lo k ∨ AST.hi k ≤ c := by
        by_contra h; push_neg at h; exact hc3 k hk ⟨h.1, h.2⟩
      have hklt := hKlt k hk
      simp only [AST.Sub] at h1
      rcases hadopt k hk with h2 | h2
      · have h2' := h2
        simp only [AST.Sub] at h2'
        refine ⟨?_, ?_, ?_, ?_, ?_, hagx, hagy⟩ <;>
          simp only [hlo, hhi, hprim, AST.Lam, AST.Sub, AST.Perp, ne_eq, Prod.mk.injEq]
        · omega
        · omega
        · intro h; exfalso; omega
        · intro h; exfalso; omega
        · intro _
          exact hxk.trans (fun C hC => Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, h2⟩, hC⟩))
      · have h2' := h2
        simp only [AST.Perp] at h2'
        have hdk : Disjoint SJ (AST.prim k) := by
          rw [hSJ, Finset.disjoint_union_left, Finset.disjoint_biUnion_left]
          refine ⟨hAK k hk, ?_⟩
          intro k' hk'
          obtain ⟨hk'K, hk's⟩ := Finset.mem_filter.1 hk'
          have hk'lt := hKlt k' hk'K
          simp only [AST.Sub] at hk's
          have hkk : k' ≠ k := by
            rintro rfl; omega
          apply (hcomp k' (hK hk'K) k (hK hk) hkk).2.2.1
          simp only [AST.Perp]; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, hagx, hagy⟩ <;>
          simp only [hlo, hhi, hprim, AST.Lam, AST.Sub, AST.Perp, ne_eq, Prod.mk.injEq]
        · omega
        · omega
        · intro _; exact Disjoint.mono_right hxk hdk
        · intro h; exfalso; omega
        · intro h; exfalso; omega
    · simp only [AST.Perp] at h1
      refine ⟨?_, ?_, ?_, ?_, ?_, hagx, hagy⟩ <;>
        simp only [hlo, hhi, hprim, AST.Lam, AST.Sub, AST.Perp, ne_eq, Prod.mk.injEq]
      · omega
      · omega
      · intro _; exact Disjoint.mono_left hSJS h1s.symm
      · intro h; exfalso; omega
      · intro h; exfalso; omega
  -- the piece conditions of the new vertex
  have hpcv : (AST.IsLeft (AST.lo v) → AST.restr (AST.setP L pos) (AST.fX v) ∈ Set.range cL.mem) ∧
      (AST.IsRight (n / 2) (AST.hi v) → AST.restr (AST.setM L pos) (AST.fY v) ∈ Set.range cR.mem) ∧
      (∀ C ∈ AST.setE L pos, AST.fX v C ≠ none → AST.fX v C = some (gX C)) ∧
      (∀ C ∈ AST.setE L pos, AST.fY v C ≠ none → AST.fY v C = some (gY C)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      unfold AST.IsLeft at h0
      rw [hlo] at h0
      have hbm : β ≠ n / 2 + 1 := fun h => hnotfull ⟨h0, h⟩
      obtain ⟨hr, hd⟩ := hσL h0
      have he : AST.restr (AST.setP L pos) (AST.fX v) = σL := by
        funext C
        unfold AST.restr
        rw [hfX]
        by_cases hP : C ∈ AST.setP L pos
        · rw [if_pos hP]
          by_cases hC : C ∈ SJ
          · rw [if_pos ⟨hC, hbm⟩, if_pos hP]
          · rw [if_neg (fun h => hC h.1)]
            by_contra hne3
            have hm : C ∈ AST.dom σL := LQ92Aux.mem_dom.2 (Ne.symm hne3)
            rw [hd] at hm
            exact hC (Finset.mem_inter.1 hm).1
        · rw [if_neg hP]
          by_contra hne3
          have hm : C ∈ AST.dom σL := LQ92Aux.mem_dom.2 (Ne.symm hne3)
          rw [hd] at hm
          exact hP (Finset.mem_inter.1 hm).2
      rw [he]; exact hr
    · intro hbm
      unfold AST.IsRight at hbm
      rw [hhi] at hbm
      have h0 : α ≠ 0 := fun h => hnotfull ⟨h, hbm⟩
      obtain ⟨hr, hd⟩ := hσR hbm
      have he : AST.restr (AST.setM L pos) (AST.fY v) = σR := by
        funext C
        unfold AST.restr
        rw [hfY]
        by_cases hM : C ∈ AST.setM L pos
        · rw [if_pos hM]
          by_cases hC : C ∈ SJ
          · rw [if_pos ⟨hC, h0⟩, if_pos hM]
          · rw [if_neg (fun h => hC h.1)]
            by_contra hne3
            have hm : C ∈ AST.dom σR := LQ92Aux.mem_dom.2 (Ne.symm hne3)
            rw [hd] at hm
            exact hC (Finset.mem_inter.1 hm).1
        · rw [if_neg hM]
          by_contra hne3
          have hm : C ∈ AST.dom σR := LQ92Aux.mem_dom.2 (Ne.symm hne3)
          rw [hd] at hm
          exact hM (Finset.mem_inter.1 hm).2
      rw [he]; exact hr
    · intro C hE h
      rw [hfX] at h ⊢
      by_cases hc : C ∈ SJ ∧ β ≠ n / 2 + 1
      · rw [if_pos hc, if_neg (fun hP => PE_disj hP hE)]
      · rw [if_neg hc] at h; exact absurd rfl h
    · intro C hE h
      rw [hfY] at h ⊢
      by_cases hc : C ∈ SJ ∧ α ≠ 0
      · rw [if_pos hc, if_neg (fun hM => ME_disj hM hE)]
      · rw [if_neg hc] at h; exact absurd rfl h
  have hvF : v ∉ F := fun hv => (hcompv v hv).1 rfl
  refine ⟨v, hvF, ?_⟩
  apply LQ92Aux.mem_filter'
  · apply LQ92Aux.mem_filter' (Finset.mem_univ _)
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hvalid
      · exact hval y hy
    · intro y hy u hu hyu
      rcases Finset.mem_insert.1 hy with rfl | hy <;> rcases Finset.mem_insert.1 hu with rfl | hu
      · exact absurd rfl hyu
      · exact hcompv u hu
      · exact compat_symm (hcompv y hy)
      · exact hcomp y hy u hu hyu
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hpcv
    · exact hpc y hy

end Add2

end LQ92PC
namespace LQ99

open AST
open Classical

section Cells

variable {t m : ℕ}

/-- Own cells of a node `[a, b]` with children `K`: the cells `[c, c + 1]` of `[a, b]` in no child (step 3 of the hand proof). -/
noncomputable def own (a b : ℕ) (K : Finset (AV t m)) : Finset ℕ :=
  (Finset.Ico a b).filter (fun c => ∀ k ∈ K, ¬ (AST.lo k ≤ c ∧ c < AST.hi k))

theorem mem_own {a b : ℕ} {K : Finset (AV t m)} {c : ℕ} :
    c ∈ own a b K ↔ (a ≤ c ∧ c < b) ∧ ∀ k ∈ K, ¬ (AST.lo k ≤ c ∧ c < AST.hi k) := by
  unfold own; rw [Finset.mem_filter, Finset.mem_Ico]

/-- Cell count of a cut `[α, β]` of a node that adopts or avoids every child. -/
theorem cnt (K : Finset (AV t m)) (a b α β : ℕ) (hαβ : α ≤ β)
    (hperp : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → AST.Perp (AST.lo k) (AST.hi k) (AST.lo k') (AST.hi k'))
    (hin : ∀ k ∈ K, a ≤ AST.lo k ∧ AST.hi k ≤ b) (haα : a ≤ α) (hβb : β ≤ b)
    (hα : ∀ k ∈ K, AST.hi k < α ∨ α ≤ AST.lo k) (hβ : ∀ k ∈ K, AST.hi k ≤ β ∨ β < AST.lo k) :
    β - α = ((own a b K).filter (fun c => α ≤ c ∧ c < β)).card +
      ∑ k ∈ K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k)), (AST.hi k - AST.lo k) := by
  set Kad := K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k)) with hKad
  set O := (own a b K).filter (fun c => α ≤ c ∧ c < β) with hO
  have hdisj : (Kad : Set (AV t m)).PairwiseDisjoint (fun u => Finset.Ico (AST.lo u) (AST.hi u)) := by
    intro u hu u' hu' huu'
    have hp := hperp u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 u' (Finset.mem_filter.1 (Finset.mem_coe.1 hu')).1 huu'
    unfold AST.Perp at hp
    show Disjoint (Finset.Ico (AST.lo u) (AST.hi u)) (Finset.Ico (AST.lo u') (AST.hi u'))
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_Ico] at hx hx'
    omega
  have hcard : (Kad.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u))).card = ∑ u ∈ Kad, (AST.hi u - AST.lo u) := by
    rw [Finset.card_biUnion hdisj]
    simp
  have hdj : Disjoint O (Kad.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u))) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    have h1 := (mem_own.1 (Finset.mem_filter.1 hc).1).2
    obtain ⟨k, hk, hck⟩ := Finset.mem_biUnion.1 hc'
    rw [Finset.mem_Ico] at hck
    exact h1 k (Finset.mem_filter.1 hk).1 hck
  have hunion : Finset.Ico α β = O ∪ Kad.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u)) := by
    ext c
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_filter, mem_own, Finset.mem_biUnion]
    constructor
    · intro hc
      by_cases h : ∃ k ∈ K, AST.lo k ≤ c ∧ c < AST.hi k
      · obtain ⟨k, hk, h1, h2⟩ := h
        right
        refine ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, Finset.mem_Ico.2 ⟨h1, h2⟩⟩
        unfold AST.Sub
        rcases hα k hk with h3 | h3 <;> rcases hβ k hk with h4 | h4 <;> omega
      · left
        push_neg at h
        exact ⟨⟨⟨by omega, by omega⟩, fun k hk h' => absurd h'.2 (not_lt.2 (h k hk h'.1))⟩, hc⟩
    · rintro (⟨-, h⟩ | ⟨k, hk, hck⟩)
      · exact h
      · rw [Finset.mem_Ico] at hck
        have := (Finset.mem_filter.1 hk).2
        unfold AST.Sub at this
        omega
  have := congrArg Finset.card hunion
  rw [Nat.card_Ico, Finset.card_union_of_disjoint hdj, hcard] at this
  exact this

theorem exists_cut (O : Finset ℕ) (h : ℕ) (hh : h < O.card) :
    ∃ β ∈ O, (O.filter (fun c => c < β)).card = h := by
  have hex : ∃ x, h + 1 ≤ (O.filter (fun c => c < x + 1)).card := by
    refine ⟨O.sup id, ?_⟩
    have e : O.filter (fun c => c < O.sup id + 1) = O := by
      apply Finset.filter_true_of_mem
      intro c hc
      have := Finset.le_sup (f := id) hc
      simp only [id] at this
      omega
    rw [e]; omega
  set β := Nat.find hex with hβdef
  have hβ : h + 1 ≤ (O.filter (fun c => c < β + 1)).card := Nat.find_spec hex
  have hlow : (O.filter (fun c => c < β)).card ≤ h := by
    rcases Nat.eq_zero_or_pos β with h0 | hpos
    · have e : O.filter (fun c => c < β) = ∅ := by
        apply Finset.filter_false_of_mem; intro c _; omega
      rw [e]; simp
    · have hm := Nat.find_min hex (show β - 1 < β by omega)
      push_neg at hm
      have e : β - 1 + 1 = β := by omega
      rw [e] at hm; omega
  have hsplit : O.filter (fun c => c < β + 1) = O.filter (fun c => c < β) ∪ O.filter (fun c => c = β) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hc : c = β
      · right; exact ⟨h1, hc⟩
      · left; exact ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  have hle := Finset.card_union_le (O.filter (fun c => c < β)) (O.filter (fun c => c = β))
  rw [← hsplit] at hle
  have h1 : (O.filter (fun c => c = β)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro x hx y hy
    rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
  have hβO : β ∈ O := by
    by_contra hn
    have e : O.filter (fun c => c = β) = ∅ := by
      apply Finset.filter_false_of_mem
      intro c hc hcb
      exact hn (hcb ▸ hc)
    rw [e, Finset.card_empty] at hle
    omega
  exact ⟨β, hβO, by omega⟩

theorem exists_cut_right (O : Finset ℕ) (h : ℕ) (hh : h < O.card) :
    ∃ γ ∈ O, (O.filter (fun c => γ + 1 ≤ c)).card = h := by
  obtain ⟨γ, hγ, hc⟩ := exists_cut O (O.card - 1 - h) (by omega)
  refine ⟨γ, hγ, ?_⟩
  have e1 : (O.filter (fun c => c < γ + 1)).card + (O.filter (fun c => ¬ c < γ + 1)).card = O.card := by
    have hu : O = O.filter (fun c => c < γ + 1) ∪ O.filter (fun c => ¬ c < γ + 1) := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint (O.filter (fun c => c < γ + 1)) (O.filter (fun c => ¬ c < γ + 1)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    conv_rhs => rw [hu]
    rw [Finset.card_union_of_disjoint hd]
  have hsplit : O.filter (fun c => c < γ + 1) = insert γ (O.filter (fun c => c < γ)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hcg : c = γ
      · left; exact hcg
      · right; exact ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hγ, by omega⟩
      · exact ⟨h1, by omega⟩
  have hnot : γ ∉ O.filter (fun c => c < γ) := by simp
  rw [hsplit, Finset.card_insert_of_notMem hnot, hc] at e1
  have e2 : O.filter (fun c => ¬ c < γ + 1) = O.filter (fun c => γ + 1 ≤ c) := by
    ext c
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [e2] at e1
  omega

end Cells

section Moves

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- A node frame (steps 2-3 of the hand proof): interval `[a, b]`, primary set `S`, children `K` of the face `F`. -/
structure Frame (F : Finset (AV t (n / 2))) (a b : ℕ) (S : Finset (Fin t)) (K : Finset (AV t (n / 2))) : Prop where
  hab : a < b
  hb : b ≤ n / 2 + 1
  hK : K ⊆ F
  hKin : ∀ k ∈ K, AST.Sub a b (AST.lo k) (AST.hi k) ∧ AST.prim k ⊆ S
  hKperp : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → AST.Perp (AST.lo k) (AST.hi k) (AST.lo k') (AST.hi k')
  hcls : ∀ x ∈ F, (AST.Sub (AST.lo x) (AST.hi x) a b ∧ S ⊆ AST.prim x) ∨
      (∃ k ∈ K, AST.Sub (AST.lo k) (AST.hi k) (AST.lo x) (AST.hi x) ∧ AST.prim x ⊆ AST.prim k) ∨
      (AST.Perp (AST.lo x) (AST.hi x) a b ∧ Disjoint (AST.prim x) S)

/-- Weight of a new primary set: `A` plus the adopted children. -/
theorem wt_adopt {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {K : Finset (AV t (n / 2))} (hK : K ⊆ F)
    (hKperp : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → AST.Perp (AST.lo k) (AST.hi k) (AST.lo k') (AST.hi k'))
    (Kad : Finset (AV t (n / 2))) (hKad : Kad ⊆ K) (A : Finset (Fin t)) (hAK : ∀ k ∈ K, Disjoint A (AST.prim k)) :
    AST.wt L (A ∪ Kad.biUnion AST.prim) + (Kad.filter (fun k => AST.lo k = 0 ∨ AST.hi k = n / 2 + 1)).card =
      AST.wt L A + 2 * ∑ k ∈ Kad, (AST.hi k - AST.lo k) := by
  have hdisjK : (Kad : Set (AV t (n / 2))).PairwiseDisjoint AST.prim := by
    intro u hu w hw hne
    have hu' := hKad (Finset.mem_coe.1 hu)
    have hw' := hKad (Finset.mem_coe.1 hw)
    exact (hcomp u (hK hu') w (hK hw') hne).2.2.1 (hKperp u hu' w hw' hne)
  have hAU : Disjoint A (Kad.biUnion AST.prim) := by
    rw [Finset.disjoint_biUnion_right]
    intro k hk
    exact hAK k (hKad hk)
  unfold AST.wt
  rw [Finset.sum_union hAU, Finset.sum_biUnion hdisjK, Finset.card_filter, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hv := hval k (hK (hKad hk))
  have hw := hv.2.1
  unfold AST.wt at hw
  rw [hw]
  have hI := hv.1
  unfold AST.IsInterval at hI
  unfold AST.cap
  split_ifs <;> omega

/-- hand proof step 9 with `i = 1`: the new interval starts at the
left end `a` of the node and holds its first `h` own cells. -/
theorem moveL (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a b S K)
    (h : ℕ) (h1 : 1 ≤ h) (hs : h < (own a b K).card)
    (A : Finset (Fin t)) (hAS : A ⊆ S) (hAK : ∀ k ∈ K, Disjoint A (AST.prim k))
    (hAL : a = 0 → A ⊆ AST.setP L pos ∪ AST.setE L pos) (hAB : a ≠ 0 → A ⊆ AST.setE L pos)
    (σL : Fin t → Option Bool)
    (hσL : a = 0 → σL ∈ Set.range cL.mem ∧
      AST.dom σL = (A ∪ (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim) ∩ AST.setP L pos)
    (hw : AST.wt L A + (if a = 0 then 1 else 0) = 2 * h + (K.filter (fun k => AST.lo k = 0)).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  obtain ⟨β, hβO, hβc⟩ := exists_cut (own a b K) h hs
  have hβ' := mem_own.1 hβO
  have hab := fr.hab
  have hb := fr.hb
  have hin : ∀ k ∈ K, a ≤ AST.lo k ∧ AST.hi k ≤ b := fun k hk => (fr.hKin k hk).1
  have hlt : ∀ k ∈ K, AST.lo k < AST.hi k := fun k hk => (hval k (fr.hK hk)).1.1
  have hβK : ∀ k ∈ K, AST.hi k ≤ β ∨ β < AST.lo k := by
    intro k hk
    have := hβ'.2 k hk
    by_cases h' : AST.lo k ≤ β
    · left; by_contra h''; exact this ⟨h', by omega⟩
    · right; omega
  have hαK : ∀ k ∈ K, AST.hi k < a ∨ a ≤ AST.lo k := fun k hk => Or.inr (hin k hk).1
  have hfilt : (own a b K).filter (fun c => a ≤ c ∧ c < β) = (own a b K).filter (fun c => c < β) := by
    apply Finset.filter_congr
    intro c hc
    have := (mem_own.1 hc).1
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨this.1, h⟩
  have hcnt := cnt K a b a β (by omega) fr.hKperp hin le_rfl (by omega) hαK hβK
  rw [hfilt, hβc] at hcnt
  -- an own cell inside
  obtain ⟨c, hc⟩ : ((own a b K).filter (fun c => c < β)).Nonempty := by
    rw [← Finset.card_pos, hβc]; omega
  have hc' := Finset.mem_filter.1 hc
  have hcown := mem_own.1 hc'.1
  set Kad := K.filter (fun k => AST.Sub a β (AST.lo k) (AST.hi k)) with hKad
  have hKadK : Kad ⊆ K := Finset.filter_subset _ _
  have hfad : Kad.filter (fun k => AST.lo k = 0 ∨ AST.hi k = n / 2 + 1) = K.filter (fun k => AST.lo k = 0) := by
    ext k
    constructor
    · intro hk0
      obtain ⟨hk1, h4⟩ := Finset.mem_filter.1 hk0
      obtain ⟨hk, h23⟩ := Finset.mem_filter.1 hk1
      unfold AST.Sub at h23
      refine Finset.mem_filter.2 ⟨hk, ?_⟩
      rcases h4 with h4 | h4
      · exact h4
      · omega
    · intro hk0
      obtain ⟨hk, h0⟩ := Finset.mem_filter.1 hk0
      have := hin k hk
      rcases hβK k hk with h5 | h5
      · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hk, by unfold AST.Sub; omega⟩, Or.inl h0⟩
      · omega
  have hwa := wt_adopt hval hcomp fr.hK fr.hKperp Kad hKadK A hAK
  rw [hfad] at hwa
  have hdomeq : (A ∪ Kad.biUnion AST.prim) ∩ AST.setP L pos =
      (A ∪ (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim) ∩ AST.setP L pos := by
    rw [hKad]
    ext C
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨h2 | ⟨k, ⟨hk, -⟩, hCk⟩, hP⟩
      · exact ⟨Or.inl h2, hP⟩
      · refine ⟨Or.inr ⟨k, ⟨hk, ?_⟩, hCk⟩, hP⟩
        by_contra h0
        rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (fr.hK hk)) h0 hCk) with h5 | h5
        · exact LQ92PC.PM_disj hP h5
        · exact LQ92PC.PE_disj hP h5
    · rintro ⟨h2 | ⟨k, ⟨hk, h0⟩, hCk⟩, hP⟩
      · exact ⟨Or.inl h2, hP⟩
      · have := hin k hk
        rcases hβK k hk with h5 | h5
        · exact ⟨Or.inr ⟨k, ⟨hk, by unfold AST.Sub; omega⟩, hCk⟩, hP⟩
        · omega
  have hw' : AST.wt L (A ∪ Kad.biUnion AST.prim) = AST.cap (n / 2) a β := by
    unfold AST.cap
    split_ifs at hw ⊢ <;> omega
  obtain ⟨v, hvF, hv⟩ := LQ92PC.add_vertex hA hF a b S K hb fr.hK fr.hKin fr.hcls a β le_rfl (by omega) (by omega)
    (by intro e; simp only [Prod.mk.injEq] at e; omega) c hcown.1.1 hc'.2 (fun k hk h' => hcown.2 k hk h')
    (fun k hk => by
      rcases hβK k hk with h5 | h5
      · left; unfold AST.Sub; exact ⟨(hin k hk).1, h5⟩
      · right; unfold AST.Perp; right; exact h5)
    A hAS hAK hAL (fun h' => absurd h' (by omega)) (fun h0 _ => hAB h0) σL σL
    (fun h0 => ⟨(hσL h0).1, (hσL h0).2.trans hdomeq.symm⟩) (fun h' => absurd h' (by omega)) hw'
  exact ⟨v, hvF, hv⟩

/-- the new interval ends at the right end `b` of the node and
holds its last `h` own cells. -/
theorem moveR (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a b S K)
    (h : ℕ) (h1 : 1 ≤ h) (hs : h < (own a b K).card)
    (A : Finset (Fin t)) (hAS : A ⊆ S) (hAK : ∀ k ∈ K, Disjoint A (AST.prim k))
    (hAR : b = n / 2 + 1 → A ⊆ AST.setM L pos ∪ AST.setE L pos) (hAB : b ≠ n / 2 + 1 → A ⊆ AST.setE L pos)
    (σR : Fin t → Option Bool)
    (hσR : b = n / 2 + 1 → σR ∈ Set.range cR.mem ∧
      AST.dom σR = (A ∪ (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim) ∩ AST.setM L pos)
    (hw : AST.wt L A + (if b = n / 2 + 1 then 1 else 0) = 2 * h + (K.filter (fun k => AST.hi k = n / 2 + 1)).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  obtain ⟨γ, hγO, hγc⟩ := exists_cut_right (own a b K) h hs
  have hγ' := mem_own.1 hγO
  have hab := fr.hab
  have hb := fr.hb
  have hin : ∀ k ∈ K, a ≤ AST.lo k ∧ AST.hi k ≤ b := fun k hk => (fr.hKin k hk).1
  have hαK : ∀ k ∈ K, AST.hi k < γ + 1 ∨ γ + 1 ≤ AST.lo k := by
    intro k hk
    have := hγ'.2 k hk
    by_cases h' : AST.lo k ≤ γ
    · left; by_contra h''; exact this ⟨h', by omega⟩
    · right; omega
  have hβK : ∀ k ∈ K, AST.hi k ≤ b ∨ b < AST.lo k := fun k hk => Or.inl (hin k hk).2
  have hfilt : (own a b K).filter (fun c => γ + 1 ≤ c ∧ c < b) = (own a b K).filter (fun c => γ + 1 ≤ c) := by
    apply Finset.filter_congr
    intro c hc
    have := (mem_own.1 hc).1
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, this.2⟩
  obtain ⟨c, hc⟩ : ((own a b K).filter (fun c => γ + 1 ≤ c)).Nonempty := by
    rw [← Finset.card_pos, hγc]; omega
  have hc' := Finset.mem_filter.1 hc
  have hcown := mem_own.1 hc'.1
  have hcnt := cnt K a b (γ + 1) b (by omega) fr.hKperp hin (by omega) le_rfl hαK hβK
  rw [hfilt, hγc] at hcnt
  set Kad := K.filter (fun k => AST.Sub (γ + 1) b (AST.lo k) (AST.hi k)) with hKad
  have hKadK : Kad ⊆ K := Finset.filter_subset _ _
  have hfad : Kad.filter (fun k => AST.lo k = 0 ∨ AST.hi k = n / 2 + 1) =
      K.filter (fun k => AST.hi k = n / 2 + 1) := by
    ext k
    constructor
    · intro hk0
      obtain ⟨hk1, h4⟩ := Finset.mem_filter.1 hk0
      obtain ⟨hk, h23⟩ := Finset.mem_filter.1 hk1
      unfold AST.Sub at h23
      refine Finset.mem_filter.2 ⟨hk, ?_⟩
      rcases h4 with h4 | h4
      · omega
      · exact h4
    · intro hk0
      obtain ⟨hk, h0⟩ := Finset.mem_filter.1 hk0
      have := hin k hk
      rcases hαK k hk with h5 | h5
      · omega
      · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hk, by unfold AST.Sub; omega⟩, Or.inr h0⟩
  have hwa := wt_adopt hval hcomp fr.hK fr.hKperp Kad hKadK A hAK
  rw [hfad] at hwa
  have hdomeq : (A ∪ Kad.biUnion AST.prim) ∩ AST.setM L pos =
      (A ∪ (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim) ∩ AST.setM L pos := by
    rw [hKad]
    ext C
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨h2 | ⟨k, ⟨hk, -⟩, hCk⟩, hM⟩
      · exact ⟨Or.inl h2, hM⟩
      · refine ⟨Or.inr ⟨k, ⟨hk, ?_⟩, hCk⟩, hM⟩
        by_contra h0
        rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (fr.hK hk)) h0 hCk) with h5 | h5
        · exact LQ92PC.PM_disj h5 hM
        · exact LQ92PC.ME_disj hM h5
    · rintro ⟨h2 | ⟨k, ⟨hk, h0⟩, hCk⟩, hM⟩
      · exact ⟨Or.inl h2, hM⟩
      · have := hin k hk
        rcases hαK k hk with h5 | h5
        · omega
        · exact ⟨Or.inr ⟨k, ⟨hk, by unfold AST.Sub; omega⟩, hCk⟩, hM⟩
  have hw' : AST.wt L (A ∪ Kad.biUnion AST.prim) = AST.cap (n / 2) (γ + 1) b := by
    unfold AST.cap
    split_ifs at hw ⊢ <;> omega
  obtain ⟨v, hvF, hv⟩ := LQ92PC.add_vertex hA hF a b S K hb fr.hK fr.hKin fr.hcls (γ + 1) b (by omega) (by omega)
    le_rfl (by intro e; simp only [Prod.mk.injEq] at e; omega) c hc'.2 hcown.1.2 (fun k hk h' => hcown.2 k hk h')
    (fun k hk => by
      rcases hαK k hk with h5 | h5
      · right; unfold AST.Perp; left; exact h5
      · left; unfold AST.Sub; exact ⟨h5, (hin k hk).2⟩)
    A hAS hAK (fun h' => absurd h' (by omega)) hAR (fun _ hb' => hAB hb') σR σR
    (fun h' => absurd h' (by omega)) (fun hb' => ⟨(hσR hb').1, (hσR hb').2.trans hdomeq.symm⟩) hw'
  exact ⟨v, hvF, hv⟩

end Moves

end LQ99
namespace LQ99

open AST
open Classical

section Frames

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- The frame of a vertex `v` of a face: its children are the maximal vertices strictly inside it. -/
theorem frameV {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {v : AV t (n / 2)} (hv : v ∈ F) :
    Frame F (AST.lo v) (AST.hi v) (AST.prim v) (LQ92Aux.maxOf (LQ92Aux.insideSet F v)) := by
  have hlt : ∀ u ∈ F, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  have hsubI : LQ92Aux.insideSet F v ⊆ F := Finset.filter_subset _ _
  have hI := (hval v hv).1
  unfold AST.IsInterval at hI
  refine ⟨hI.1, hI.2.1, ?_, ?_, ?_, ?_⟩
  · intro k hk; exact hsubI (Finset.mem_filter.1 hk).1
  · intro k hk
    obtain ⟨hkF, hkv, hks⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hk).1
    exact ⟨hks, (hcomp k hkF v hv hkv).2.2.2.1 hks⟩
  · intro k hk k' hk' hne
    exact LQ92Aux.maxOf_perp F _ hsubI hcomp k k' hk hk' hne
  · intro x hx
    by_cases hxv : x = v
    · subst hxv; left; exact ⟨⟨le_rfl, le_rfl⟩, Finset.Subset.refl _⟩
    · have hc := hcomp v hv x hx (Ne.symm hxv)
      rcases hc.2.1 with hp | hp | hp
      · right; right
        refine ⟨?_, (hc.2.2.1 hp).symm⟩
        unfold AST.Perp at hp ⊢; omega
      · right; left
        have hxin : x ∈ LQ92Aux.insideSet F v := Finset.mem_filter.2 ⟨hx, hxv, hp⟩
        obtain ⟨w, hw, hwx⟩ := LQ92Aux.exists_maxOf F _ hsubI hlt hcomp x hxin
        refine ⟨w, hw, hwx, ?_⟩
        by_cases hwx' : w = x
        · subst hwx'; exact Finset.Subset.refl _
        · exact (hcomp x hx w (hsubI (Finset.mem_filter.1 hw).1) (Ne.symm hwx')).2.2.2.1 hwx
      · left; exact ⟨hp, hc.2.2.2.1 hp⟩

/-- The frame of the root `[0, m + 1]`: its children are the maximal vertices of the face. -/
theorem frameR {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) :
    Frame F 0 (n / 2 + 1) Finset.univ (LQ92Aux.maxOf F) := by
  have hlt : ∀ u ∈ F, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  refine ⟨by omega, le_rfl, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro k hk
    have hI := (hval k (Finset.mem_filter.1 hk).1).1
    unfold AST.IsInterval at hI
    exact ⟨⟨Nat.zero_le _, hI.2.1⟩, Finset.subset_univ _⟩
  · intro k hk k' hk' hne
    exact LQ92Aux.maxOf_perp F F (Finset.Subset.refl _) hcomp k k' hk hk' hne
  · intro x hx
    right; left
    obtain ⟨w, hw, hwx⟩ := LQ92Aux.exists_maxOf F F (Finset.Subset.refl _) hlt hcomp x hx
    refine ⟨w, hw, hwx, ?_⟩
    by_cases hwx' : w = x
    · subst hwx'; exact Finset.Subset.refl _
    · exact (hcomp x hx w (Finset.mem_filter.1 hw).1 (Ne.symm hwx')).2.2.2.1 hwx

/-- The residual of a vertex is its primary set minus its children's primary sets (step 2.2). -/
theorem resid_eq {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {v : AV t (n / 2)} (_hv : v ∈ F) :
    LQ92Aux.residV F v = AST.prim v \ (LQ92Aux.maxOf (LQ92Aux.insideSet F v)).biUnion AST.prim := by
  have hlt : ∀ u ∈ F, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  have hsubI : LQ92Aux.insideSet F v ⊆ F := Finset.filter_subset _ _
  ext C
  unfold LQ92Aux.residV
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨w, hw, hCw⟩ => h2 ⟨w, (Finset.mem_filter.1 hw).1, hCw⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨u, hu, hCu⟩
    obtain ⟨w, hw, hwu⟩ := LQ92Aux.exists_maxOf F _ hsubI hlt hcomp u hu
    apply h2
    refine ⟨w, hw, ?_⟩
    by_cases hwu' : w = u
    · subst hwu'; exact hCu
    · exact (hcomp u (hsubI hu) w (hsubI (Finset.mem_filter.1 hw).1) (Ne.symm hwu')).2.2.2.1 hwu hCu

/-- `w(R) + 2(b - a) = 2 s + w(S) + [left child] + [right child]`. -/
theorem node_id {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {a b : ℕ} {S : Finset (Fin t)}
    {K : Finset (AV t (n / 2))} (fr : Frame F a b S K) :
    AST.wt L (S \ K.biUnion AST.prim) + 2 * (b - a) = 2 * (own a b K).card + AST.wt L S +
      (K.filter (fun k => AST.lo k = 0)).card + (K.filter (fun k => AST.hi k = n / 2 + 1)).card := by
  have hU : K.biUnion AST.prim ⊆ S := Finset.biUnion_subset.2 (fun k hk => (fr.hKin k hk).2)
  have h1 : AST.wt L (S \ K.biUnion AST.prim) + AST.wt L (K.biUnion AST.prim) = AST.wt L S := by
    unfold AST.wt; exact Finset.sum_sdiff hU
  have h2 := wt_adopt hval hcomp fr.hK fr.hKperp K (Finset.Subset.refl _) ∅
    (fun k _ => Finset.disjoint_empty_left _)
  rw [Finset.empty_union] at h2
  have hin : ∀ k ∈ K, a ≤ AST.lo k ∧ AST.hi k ≤ b := fun k hk => (fr.hKin k hk).1
  have h3 := cnt K a b a b (le_of_lt fr.hab) fr.hKperp hin le_rfl le_rfl
    (fun k hk => Or.inr (hin k hk).1) (fun k hk => Or.inl (hin k hk).2)
  have e1 : (own a b K).filter (fun c => a ≤ c ∧ c < b) = own a b K := by
    apply Finset.filter_true_of_mem; intro c hc; exact (mem_own.1 hc).1
  have e2 : K.filter (fun k => AST.Sub a b (AST.lo k) (AST.hi k)) = K := by
    apply Finset.filter_true_of_mem; intro k hk; exact (fr.hKin k hk).1
  rw [e1, e2] at h3
  have e3 : K.filter (fun k => AST.lo k = 0 ∨ AST.hi k = n / 2 + 1) =
      K.filter (fun k => AST.lo k = 0) ∪ K.filter (fun k => AST.hi k = n / 2 + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hd : Disjoint (K.filter (fun k => AST.lo k = 0)) (K.filter (fun k => AST.hi k = n / 2 + 1)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have hI := (hval k (fr.hK (Finset.mem_filter.1 h1).1)).1
    unfold AST.IsInterval at hI
    exact hI.2.2 ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
  rw [e3, Finset.card_union_of_disjoint hd] at h2
  unfold AST.wt at h1 h2 ⊢
  rw [Finset.sum_empty] at h2
  omega

theorem left_le_one {F : Finset (AV t (n / 2))} {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))}
    (fr : Frame F a b S K) : (K.filter (fun k => AST.lo k = 0)).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro x hx y hy
  by_contra hne
  have hp := fr.hKperp x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 := (Finset.mem_filter.1 hy).2
  unfold AST.Perp at hp; omega

theorem right_le_one {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v) {a b : ℕ}
    {S : Finset (Fin t)} {K : Finset (AV t (n / 2))}
    (fr : Frame F a b S K) : (K.filter (fun k => AST.hi k = n / 2 + 1)).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro x hx y hy
  by_contra hne
  have hp := fr.hKperp x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 := (Finset.mem_filter.1 hy).2
  have h3 := (hval x (fr.hK (Finset.mem_filter.1 hx).1)).1.1
  have h4 := (hval y (fr.hK (Finset.mem_filter.1 hy).1)).1.1
  unfold AST.Perp at hp; omega

end Frames

section Chains

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem dom_mono {S : Finset (Fin t)} (c : AST.MaxChainOn S) {i j : Fin ((S.card + 1) / 2)} (h : i ≤ j) :
    AST.dom (c.mem i) ⊆ AST.dom (c.mem j) := by
  intro C hC
  rw [LQ92Aux.mem_dom] at hC ⊢
  rw [c.mono i j h C hC]; exact hC

/-- The chain member with domain size `2 j + 1`, indexed by a natural number (undefined everywhere past the chain). -/
noncomputable def memN {S : Finset (Fin t)} (c : AST.MaxChainOn S) (j : ℕ) : Fin t → Option Bool :=
  if h : j < (S.card + 1) / 2 then c.mem ⟨j, h⟩ else fun _ => none

theorem memN_eq {S : Finset (Fin t)} (c : AST.MaxChainOn S) {j : ℕ} (h : j < (S.card + 1) / 2) :
    memN c j = c.mem ⟨j, h⟩ := by
  unfold memN; rw [dif_pos h]

theorem memN_range {S : Finset (Fin t)} (c : AST.MaxChainOn S) {j : ℕ} (h : j < (S.card + 1) / 2) :
    memN c j ∈ Set.range c.mem := ⟨⟨j, h⟩, (memN_eq c h).symm⟩

theorem card_memN {S : Finset (Fin t)} (c : AST.MaxChainOn S) {j : ℕ} (h : j < (S.card + 1) / 2) :
    (AST.dom (memN c j)).card = 2 * j + 1 := by
  rw [memN_eq c h]; exact c.card_dom _

theorem memN_sub {S : Finset (Fin t)} (c : AST.MaxChainOn S) (j : ℕ) : AST.dom (memN c j) ⊆ S := by
  unfold memN
  split_ifs with h
  · exact c.dom_sub _
  · intro C hC; rw [LQ92Aux.mem_dom] at hC; exact absurd rfl hC

theorem memN_mono {S : Finset (Fin t)} (c : AST.MaxChainOn S) {i j : ℕ} (hij : i ≤ j) (hj : j < (S.card + 1) / 2) :
    AST.dom (memN c i) ⊆ AST.dom (memN c j) := by
  rw [memN_eq c (lt_of_le_of_lt hij hj), memN_eq c hj]
  exact dom_mono c (Fin.mk_le_mk.2 hij)

theorem mem_eq_memN {S : Finset (Fin t)} (c : AST.MaxChainOn S) (i : Fin ((S.card + 1) / 2)) :
    c.mem i = memN c i.val := (memN_eq c i.isLt).symm

theorem card_le_wt (hL : ∀ C, 0 < L C) (A : Finset (Fin t)) : A.card ≤ AST.wt L A := by
  unfold AST.wt; rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum (fun C _ => hL C)

theorem wt_odd_mod2 {A : Finset (Fin t)} (hA : ∀ C ∈ A, L C % 2 = 1) : AST.wt L A % 2 = A.card % 2 := by
  unfold AST.wt; rw [LQ92Aux.wt_mod2, Finset.filter_true_of_mem hA]

theorem P_odd {C : Fin t} (h : C ∈ AST.setP L pos) : L C % 2 = 1 := by
  simp only [AST.setP, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP] at h; exact h.2

theorem M_odd {C : Fin t} (h : C ∈ AST.setM L pos) : L C % 2 = 1 := by
  simp only [AST.setM, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM] at h; exact h.2

theorem E_even {C : Fin t} (h : C ∈ AST.setE L pos) : L C % 2 = 0 := by
  simp only [AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsE] at h; exact h.2

/-- The `P`-part of a left vertex of a face of the piece is a member of the left chain. -/
theorem left_part {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {x : AV t (n / 2)} (hx : x ∈ F)
    (h0 : AST.lo x = 0) : ∃ i, AST.dom (cL.mem i) = AST.prim x ∩ AST.setP L pos := by
  have hFa := LQ92Red.of_mem_filter' hF
  have hval := (Finset.mem_filter.1 hFa).2.1 x hx
  obtain ⟨i, hi⟩ := (LQ92PC.of_mem_filter_pred hF x hx).1 h0
  refine ⟨i, ?_⟩
  rw [hi, LQ92Aux.dom_restr, (hval.2.2.1 h0).2.1, Finset.inter_comm]

theorem right_part {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {x : AV t (n / 2)} (hx : x ∈ F)
    (h0 : AST.hi x = n / 2 + 1) : ∃ i, AST.dom (cR.mem i) = AST.prim x ∩ AST.setM L pos := by
  have hFa := LQ92Red.of_mem_filter' hF
  have hval := (Finset.mem_filter.1 hFa).2.1 x hx
  obtain ⟨i, hi⟩ := (LQ92PC.of_mem_filter_pred hF x hx).2.1 h0
  refine ⟨i, ?_⟩
  rw [hi, LQ92Aux.dom_restr, (hval.2.2.2.1 h0).2.2, Finset.inter_comm]

/-- The `P`-part held by the children of a node: nothing (no left child) or the left child's chain member. -/
theorem Dl_cases {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {a b : ℕ} {S : Finset (Fin t)}
    {K : Finset (AV t (n / 2))} (fr : Frame F a b S K) :
    (K.filter (fun k => AST.lo k = 0) = ∅) ∨
    ∃ k ∈ K, AST.lo k = 0 ∧ K.filter (fun k => AST.lo k = 0) = {k} ∧
      ∃ i, AST.dom (cL.mem i) = AST.prim k ∩ AST.setP L pos := by
  rcases (K.filter (fun k => AST.lo k = 0)).eq_empty_or_nonempty with he | ⟨k, hk⟩
  · exact Or.inl he
  · right
    obtain ⟨hkK, h0⟩ := Finset.mem_filter.1 hk
    refine ⟨k, hkK, h0, ?_, left_part hF (fr.hK hkK) h0⟩
    apply Finset.eq_singleton_iff_unique_mem.2
    refine ⟨hk, fun x hx => ?_⟩
    exact Finset.card_le_one.1 (left_le_one fr) x hx k hk

theorem Dr_cases {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {a b : ℕ} {S : Finset (Fin t)}
    {K : Finset (AV t (n / 2))} (fr : Frame F a b S K) :
    (K.filter (fun k => AST.hi k = n / 2 + 1) = ∅) ∨
    ∃ k ∈ K, AST.hi k = n / 2 + 1 ∧ K.filter (fun k => AST.hi k = n / 2 + 1) = {k} ∧
      ∃ i, AST.dom (cR.mem i) = AST.prim k ∩ AST.setM L pos := by
  have hFa := LQ92Red.of_mem_filter' hF
  have hval := (Finset.mem_filter.1 hFa).2.1
  rcases (K.filter (fun k => AST.hi k = n / 2 + 1)).eq_empty_or_nonempty with he | ⟨k, hk⟩
  · exact Or.inl he
  · right
    obtain ⟨hkK, h0⟩ := Finset.mem_filter.1 hk
    refine ⟨k, hkK, h0, ?_, right_part hF (fr.hK hkK) h0⟩
    apply Finset.eq_singleton_iff_unique_mem.2
    refine ⟨hk, fun x hx => ?_⟩
    exact Finset.card_le_one.1 (right_le_one hval fr) x hx k hk

end Chains

end LQ99
namespace LQ99

open AST
open Classical

section NodeMoves

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- hand proof 10.3, 11.1: -/
theorem moveLam (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F 0 b S K)
    (j : ℕ) (hj : j < ((AST.setP L pos).card + 1) / 2)
    (hjD : (((K.filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos).card + 1) / 2 = j)
    (hjS : AST.dom (memN cL j) ⊆ S)
    (hroom : AST.wt L (AST.dom (memN cL j) \ ((K.filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos))
      + 1 < 2 * (own 0 b K).card + (K.filter (fun k => AST.lo k = 0)).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  obtain ⟨D, hD⟩ : ∃ D, D = (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos := ⟨_, rfl⟩
  rw [← hD] at hjD hroom
  have hjP : AST.dom (memN cL j) ⊆ AST.setP L pos := memN_sub cL j
  have hDfacts : D ⊆ AST.dom (memN cL j) ∧ D.card % 2 = (K.filter (fun k => AST.lo k = 0)).card := by
    rcases Dl_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · have hD0 : D = ∅ := by rw [hD, he]; simp
      rw [hD0, he]; simp
    · have hDk : D = AST.dom (cL.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
      have hci := cL.card_dom i
      rw [hDk, hci] at hjD
      refine ⟨?_, ?_⟩
      · rw [hDk, mem_eq_memN]; exact memN_mono cL (by omega) hj
      · rw [hks, hDk, hci, Finset.card_singleton]; omega
  have hsL := left_le_one fr
  obtain ⟨A, hAdef⟩ : ∃ A, A = AST.dom (memN cL j) \ D := ⟨_, rfl⟩
  rw [← hAdef] at hroom
  have hAP : A ⊆ AST.setP L pos := by rw [hAdef]; exact Finset.sdiff_subset.trans hjP
  have hcardA : A.card + D.card = 2 * j + 1 := by
    rw [hAdef, Finset.card_sdiff_add_card_eq_card hDfacts.1, card_memN cL hj]
  have hwmod := wt_odd_mod2 (L := L) (A := A) (fun C hC => P_odd (pos := pos) (hAP hC))
  have hwge := card_le_wt hA.1.1 A
  have hD2 := hDfacts.2
  have hAS : A ⊆ S := by rw [hAdef]; exact Finset.sdiff_subset.trans hjS
  have hAK : ∀ k ∈ K, Disjoint A (AST.prim k) := by
    intro k hk
    rw [Finset.disjoint_left]
    intro C hCA hCk
    have hCP := hAP hCA
    by_cases h0 : AST.lo k = 0
    · have hCD : C ∈ D := by
        rw [hD]; exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, h0⟩, hCk⟩, hCP⟩
      rw [hAdef] at hCA
      exact (Finset.mem_sdiff.1 hCA).2 hCD
    · rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (fr.hK hk)) h0 hCk) with h5 | h5
      · exact LQ92PC.PM_disj hCP h5
      · exact LQ92PC.PE_disj hCP h5
  have hdom : AST.dom (memN cL j) = (A ∪ (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim) ∩ AST.setP L pos := by
    ext C
    rw [Finset.mem_inter, Finset.mem_union]
    constructor
    · intro hC
      refine ⟨?_, hjP hC⟩
      by_cases hCD : C ∈ D
      · right; rw [hD] at hCD; exact (Finset.mem_inter.1 hCD).1
      · left; rw [hAdef]; exact Finset.mem_sdiff.2 ⟨hC, hCD⟩
    · rintro ⟨hC | hC, hCP⟩
      · rw [hAdef] at hC; exact (Finset.mem_sdiff.1 hC).1
      · apply hDfacts.1; rw [hD]; exact Finset.mem_inter.2 ⟨hC, hCP⟩
  apply moveL hA hF fr ((AST.wt L A + 1 - (K.filter (fun k => AST.lo k = 0)).card) / 2) (by omega) (by omega) A hAS hAK
    (fun _ => hAP.trans Finset.subset_union_left) (fun h => absurd rfl h) (memN cL j)
    (fun _ => ⟨memN_range cL hj, hdom⟩)
  rw [if_pos rfl]
  omega

theorem moveRho (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a (n / 2 + 1) S K)
    (j : ℕ) (hj : j < ((AST.setM L pos).card + 1) / 2)
    (hjD : (((K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩ AST.setM L pos).card + 1) / 2 = j)
    (hjS : AST.dom (memN cR j) ⊆ S)
    (hroom : AST.wt L (AST.dom (memN cR j) \ ((K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩ AST.setM L pos))
      + 1 < 2 * (own a (n / 2 + 1) K).card + (K.filter (fun k => AST.hi k = n / 2 + 1)).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  obtain ⟨D, hD⟩ : ∃ D, D = (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩ AST.setM L pos := ⟨_, rfl⟩
  rw [← hD] at hjD hroom
  have hjP : AST.dom (memN cR j) ⊆ AST.setM L pos := memN_sub cR j
  have hDfacts : D ⊆ AST.dom (memN cR j) ∧ D.card % 2 = (K.filter (fun k => AST.hi k = n / 2 + 1)).card := by
    rcases Dr_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · have hD0 : D = ∅ := by rw [hD, he]; simp
      rw [hD0, he]; simp
    · have hDk : D = AST.dom (cR.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
      have hci := cR.card_dom i
      rw [hDk, hci] at hjD
      refine ⟨?_, ?_⟩
      · rw [hDk, mem_eq_memN]; exact memN_mono cR (by omega) hj
      · rw [hks, hDk, hci, Finset.card_singleton]; omega
  have hsR := right_le_one hval fr
  obtain ⟨A, hAdef⟩ : ∃ A, A = AST.dom (memN cR j) \ D := ⟨_, rfl⟩
  rw [← hAdef] at hroom
  have hAP : A ⊆ AST.setM L pos := by rw [hAdef]; exact Finset.sdiff_subset.trans hjP
  have hcardA : A.card + D.card = 2 * j + 1 := by
    rw [hAdef, Finset.card_sdiff_add_card_eq_card hDfacts.1, card_memN cR hj]
  have hwmod := wt_odd_mod2 (L := L) (A := A) (fun C hC => M_odd (pos := pos) (hAP hC))
  have hwge := card_le_wt hA.1.1 A
  have hD2 := hDfacts.2
  have hAS : A ⊆ S := by rw [hAdef]; exact Finset.sdiff_subset.trans hjS
  have hAK : ∀ k ∈ K, Disjoint A (AST.prim k) := by
    intro k hk
    rw [Finset.disjoint_left]
    intro C hCA hCk
    have hCP := hAP hCA
    by_cases h0 : AST.hi k = n / 2 + 1
    · have hCD : C ∈ D := by
        rw [hD]; exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, h0⟩, hCk⟩, hCP⟩
      rw [hAdef] at hCA
      exact (Finset.mem_sdiff.1 hCA).2 hCD
    · rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (fr.hK hk)) h0 hCk) with h5 | h5
      · exact LQ92PC.PM_disj h5 hCP
      · exact LQ92PC.ME_disj hCP h5
  have hdom : AST.dom (memN cR j) =
      (A ∪ (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim) ∩ AST.setM L pos := by
    ext C
    rw [Finset.mem_inter, Finset.mem_union]
    constructor
    · intro hC
      refine ⟨?_, hjP hC⟩
      by_cases hCD : C ∈ D
      · right; rw [hD] at hCD; exact (Finset.mem_inter.1 hCD).1
      · left; rw [hAdef]; exact Finset.mem_sdiff.2 ⟨hC, hCD⟩
    · rintro ⟨hC | hC, hCP⟩
      · rw [hAdef] at hC; exact (Finset.mem_sdiff.1 hC).1
      · apply hDfacts.1; rw [hD]; exact Finset.mem_inter.2 ⟨hC, hCP⟩
  apply moveR hA hF fr ((AST.wt L A + 1 - (K.filter (fun k => AST.hi k = n / 2 + 1)).card) / 2) (by omega) (by omega)
    A hAS hAK (fun _ => hAP.trans Finset.subset_union_left) (fun h => absurd rfl h) (memN cR j)
    (fun _ => ⟨memN_range cR hj, hdom⟩)
  rw [if_pos rfl]
  omega

/-- hand proof 10.1: a block, or a left interval adopting the left
child. -/
theorem moveLE (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a b S K)
    (C : Fin t) (hCE : C ∈ AST.setE L pos) (hCS : C ∈ S) (hCK : ∀ k ∈ K, C ∉ AST.prim k)
    (hlc : a = 0 → (K.filter (fun k => AST.lo k = 0)).Nonempty)
    (hroom : L C < 2 * (own a b K).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hev := E_even hCE
  have hpos := hA.1.1 C
  have hwC : AST.wt L {C} = L C := by unfold AST.wt; rw [Finset.sum_singleton]
  have hAK : ∀ k ∈ K, Disjoint {C} (AST.prim k) := fun k hk => Finset.disjoint_singleton_left.2 (hCK k hk)
  by_cases ha : a = 0
  · subst ha
    rcases Dl_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · exfalso
      have := hlc rfl
      rw [he] at this
      exact Finset.not_nonempty_empty this
    · have hdom : AST.dom (cL.mem i) =
          ({C} ∪ (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim) ∩ AST.setP L pos := by
        rw [hks, Finset.singleton_biUnion, hi]
        ext C'
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · subst h1; exact absurd hCE (fun h => LQ92PC.PE_disj h2 h)
          · exact ⟨h1, h2⟩
      apply moveL hA hF fr (L C / 2) (by omega) (by omega) {C} (Finset.singleton_subset_iff.2 hCS) hAK
        (fun _ => Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hCE)) (fun h => absurd rfl h) (cL.mem i)
        (fun _ => ⟨⟨i, rfl⟩, hdom⟩)
      rw [hwC, if_pos rfl, hks, Finset.card_singleton]
      omega
  · have he : K.filter (fun k => AST.lo k = 0) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk h0
      have := (fr.hKin k hk).1
      unfold AST.Sub at this
      omega
    apply moveL hA hF fr (L C / 2) (by omega) (by omega) {C} (Finset.singleton_subset_iff.2 hCS) hAK
      (fun h => absurd h ha) (fun _ => Finset.singleton_subset_iff.2 hCE) (fun _ => none) (fun h => absurd h ha)
    rw [hwC, if_neg ha, he, Finset.card_empty]
    omega

theorem moveRE (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a b S K)
    (C : Fin t) (hCE : C ∈ AST.setE L pos) (hCS : C ∈ S) (hCK : ∀ k ∈ K, C ∉ AST.prim k)
    (hrc : b = n / 2 + 1 → (K.filter (fun k => AST.hi k = n / 2 + 1)).Nonempty)
    (hroom : L C < 2 * (own a b K).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hev := E_even hCE
  have hpos := hA.1.1 C
  have hwC : AST.wt L {C} = L C := by unfold AST.wt; rw [Finset.sum_singleton]
  have hAK : ∀ k ∈ K, Disjoint {C} (AST.prim k) := fun k hk => Finset.disjoint_singleton_left.2 (hCK k hk)
  have hbm := fr.hb
  by_cases hb : b = n / 2 + 1
  · subst hb
    rcases Dr_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · exfalso
      have := hrc rfl
      rw [he] at this
      exact Finset.not_nonempty_empty this
    · have hdom : AST.dom (cR.mem i) =
          ({C} ∪ (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim) ∩ AST.setM L pos := by
        rw [hks, Finset.singleton_biUnion, hi]
        ext C'
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · subst h1; exact absurd hCE (fun h => LQ92PC.ME_disj h2 h)
          · exact ⟨h1, h2⟩
      apply moveR hA hF fr (L C / 2) (by omega) (by omega) {C} (Finset.singleton_subset_iff.2 hCS) hAK
        (fun _ => Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hCE)) (fun h => absurd rfl h) (cR.mem i)
        (fun _ => ⟨⟨i, rfl⟩, hdom⟩)
      rw [hwC, if_pos rfl, hks, Finset.card_singleton]
      omega
  · have he : K.filter (fun k => AST.hi k = n / 2 + 1) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk h0
      have := (fr.hKin k hk).1
      unfold AST.Sub at this
      omega
    apply moveR hA hF fr (L C / 2) (by omega) (by omega) {C} (Finset.singleton_subset_iff.2 hCS) hAK
      (fun h => absurd h hb) (fun _ => Finset.singleton_subset_iff.2 hCE) (fun _ => none) (fun h => absurd h hb)
    rw [hwC, if_neg hb, he, Finset.card_empty]
    omega

end NodeMoves

end LQ99
namespace LQ99

open AST
open Classical

section Vertex

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- The children of a vertex: the maximal vertices strictly inside it. -/
noncomputable abbrev kids (F : Finset (AV t (n / 2))) (v : AV t (n / 2)) : Finset (AV t (n / 2)) :=
  LQ92Aux.maxOf (LQ92Aux.insideSet F v)

/-- `dom f_j` minus `dom f_(j-1)`. -/
noncomputable def lamU {S : Finset (Fin t)} (c : AST.MaxChainOn S) (j : ℕ) : Finset (Fin t) :=
  AST.dom (memN c j) \ (if j = 0 then ∅ else AST.dom (memN c (j - 1)))

theorem lamU_sub {S : Finset (Fin t)} (c : AST.MaxChainOn S) (j : ℕ) : lamU c j ⊆ S :=
  Finset.sdiff_subset.trans (memN_sub c j)

theorem lamU_disj {S : Finset (Fin t)} (c : AST.MaxChainOn S) {i j : ℕ} (hij : i < j) (hj : j < (S.card + 1) / 2) :
    Disjoint (lamU c i) (lamU c j) := by
  rw [Finset.disjoint_left]
  intro C h1 h2
  unfold lamU at h1 h2
  rw [if_neg (by omega : j ≠ 0)] at h2
  exact (Finset.mem_sdiff.1 h2).2 (memN_mono c (by omega : i ≤ j - 1) (by omega) (Finset.mem_sdiff.1 h1).1)

theorem lamU_nonempty {S : Finset (Fin t)} (c : AST.MaxChainOn S) {j : ℕ} (hj : j < (S.card + 1) / 2) :
    (lamU c j).Nonempty := by
  unfold lamU
  rw [← Finset.card_pos]
  split_ifs with h0
  · rw [Finset.sdiff_empty, card_memN c hj]; omega
  · have hsub := memN_mono c (by omega : j - 1 ≤ j) hj
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [card_memN c hj, card_memN c (by omega)] at this
    omega

theorem wt_lt {A R : Finset (Fin t)} (hL : ∀ C, 0 < L C) (hAR : A ⊆ R) {C : Fin t} (hC : C ∈ R) (hCA : C ∉ A) :
    AST.wt L A < AST.wt L R := by
  unfold AST.wt
  rw [← Finset.sum_sdiff hAR]
  have h1 : L C ≤ ∑ x ∈ R \ A, L x :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨hC, hCA⟩)
  have := hL C
  omega

/-- A vertex of least length containing `C` holds `C` in its residual (step 2.2). -/
theorem min_vertex {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {C : Fin t} {v : AV t (n / 2)} (hv : v ∈ F)
    (hC : C ∈ AST.prim v) : ∃ w ∈ F, C ∈ LQ92Aux.residV F w := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (F.filter (fun u => C ∈ AST.prim u)) (fun u => AST.hi u - AST.lo u)
    ⟨v, Finset.mem_filter.2 ⟨hv, hC⟩⟩
  obtain ⟨hwF, hCw⟩ := Finset.mem_filter.1 hw
  refine ⟨w, hwF, Finset.mem_sdiff.2 ⟨hCw, ?_⟩⟩
  intro hin
  obtain ⟨u, hu, hCu⟩ := Finset.mem_biUnion.1 hin
  obtain ⟨huF, huw, hsub⟩ := Finset.mem_filter.1 hu
  have h1 := hmin u (Finset.mem_filter.2 ⟨huF, hCu⟩)
  have h2 := (hcomp u huF w hwF huw).1
  have h3 := (hval u huF).1.1
  unfold AST.Sub at hsub
  apply h2
  have e1 : AST.lo u = AST.lo w := by omega
  have e2 : AST.hi u = AST.hi w := by omega
  rw [e1, e2]

/-- The cell identity at a vertex (step 4), in the three forms used below. -/
theorem vtx_room {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {v : AV t (n / 2)} (hv : v ∈ F) :
    (AST.lo v = 0 → AST.wt L (LQ92Aux.residV F v) + 1 =
      2 * (own (AST.lo v) (AST.hi v) (kids F v)).card + ((kids F v).filter (fun k => AST.lo k = 0)).card) ∧
    (AST.hi v = n / 2 + 1 → AST.wt L (LQ92Aux.residV F v) + 1 =
      2 * (own (AST.lo v) (AST.hi v) (kids F v)).card + ((kids F v).filter (fun k => AST.hi k = n / 2 + 1)).card) ∧
    AST.wt L (LQ92Aux.residV F v) ≤ 2 * (own (AST.lo v) (AST.hi v) (kids F v)).card := by
  have fr : Frame F (AST.lo v) (AST.hi v) (AST.prim v) (kids F v) := frameV hval hcomp hv
  have hid := node_id hval hcomp fr
  rw [← resid_eq hval hcomp hv] at hid
  have hcap := (hval v hv).2.1
  have hI := (hval v hv).1
  unfold AST.IsInterval at hI
  have hsL := left_le_one fr
  have hsR := right_le_one hval fr
  have hA0 : AST.lo v ≠ 0 → ((kids F v).filter (fun k => AST.lo k = 0)).card = 0 := by
    intro h
    rw [Finset.card_eq_zero]
    apply Finset.filter_false_of_mem
    intro k hk hk0
    have := (fr.hKin k hk).1
    unfold AST.Sub at this
    omega
  have hB0 : AST.hi v ≠ n / 2 + 1 → ((kids F v).filter (fun k => AST.hi k = n / 2 + 1)).card = 0 := by
    intro h
    rw [Finset.card_eq_zero]
    apply Finset.filter_false_of_mem
    intro k hk hk0
    have := (fr.hKin k hk).1
    unfold AST.Sub at this
    omega
  unfold AST.cap at hcap
  by_cases h0 : AST.lo v = 0 <;> by_cases h1 : AST.hi v = n / 2 + 1
  · exact absurd ⟨h0, h1⟩ hI.2.2
  · have := hB0 h1
    rw [if_neg (by omega)] at hcap
    exact ⟨fun _ => by omega, fun h => absurd h h1, by omega⟩
  · have := hA0 h0
    rw [if_neg (by omega)] at hcap
    exact ⟨fun h => absurd h h0, fun _ => by omega, by omega⟩
  · have := hA0 h0
    have := hB0 h1
    rw [if_pos (by omega)] at hcap
    exact ⟨fun h => absurd h h0, fun h => absurd h h1, by omega⟩

/-- in a face of the piece that no vertex extends, a residual holding an even cycle
is that cycle alone. -/
theorem vtxE (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (hno : ¬ ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY) {v : AV t (n / 2)} (hv : v ∈ F)
    {C : Fin t} (hCR : C ∈ LQ92Aux.residV F v) (hCE : C ∈ AST.setE L pos) : LQ92Aux.residV F v ⊆ {C} := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  intro C2 hC2
  by_contra hne
  apply hno
  have fr : Frame F (AST.lo v) (AST.hi v) (AST.prim v) (kids F v) := frameV hval hcomp hv
  have hR := resid_eq hval hcomp hv
  have hCS : C ∈ AST.prim v := LQ92Aux.resid_sub _ _ hCR
  have hCK : ∀ k ∈ kids F v, C ∉ AST.prim k := by
    intro k hk hCk
    rw [hR] at hCR
    exact (Finset.mem_sdiff.1 hCR).2 (Finset.mem_biUnion.2 ⟨k, hk, hCk⟩)
  have hlt : AST.wt L {C} < AST.wt L (LQ92Aux.residV F v) :=
    wt_lt hA.1.1 (Finset.singleton_subset_iff.2 hCR) hC2 hne
  have hwC : AST.wt L {C} = L C := by unfold AST.wt; rw [Finset.sum_singleton]
  obtain ⟨-, -, hroom⟩ := vtx_room hval hcomp hv
  have hI := (hval v hv).1
  unfold AST.IsInterval at hI
  by_cases h0 : AST.lo v = 0
  · exact moveRE hA hF fr C hCE hCS hCK (fun h => absurd ⟨h0, h⟩ hI.2.2) (by omega)
  · exact moveLE hA hF fr C hCE hCS hCK (fun h => absurd h h0) (by omega)

theorem vtxL (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (hno : ¬ ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY) {v : AV t (n / 2)} (hv : v ∈ F)
    (h0 : AST.lo v = 0) {C0 : Fin t} (hC0 : C0 ∈ LQ92Aux.residV F v) (hC0P : C0 ∈ AST.setP L pos) :
    ∃ j, j < ((AST.setP L pos).card + 1) / 2 ∧ AST.dom (memN cL j) = AST.prim v ∩ AST.setP L pos ∧
      LQ92Aux.residV F v ⊆ lamU cL j := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  have fr : Frame F (AST.lo v) (AST.hi v) (AST.prim v) (kids F v) := frameV hval hcomp hv
  have hR := resid_eq hval hcomp hv
  obtain ⟨iv, hiv⟩ := left_part hF hv h0
  obtain ⟨D, hD⟩ : ∃ D, D = ((kids F v).filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos :=
    ⟨_, rfl⟩
  have hC0D : C0 ∉ D := by
    intro h
    rw [hD] at h
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 h).1
    rw [hR] at hC0
    exact (Finset.mem_sdiff.1 hC0).2 (Finset.mem_biUnion.2 ⟨k, (Finset.mem_filter.1 hk).1, hCk⟩)
  obtain ⟨j, hjiv, hjD, hDj⟩ : ∃ j, j ≤ iv.val ∧ (D.card + 1) / 2 = j ∧
      D = (if j = 0 then ∅ else AST.dom (memN cL (j - 1))) := by
    rcases Dl_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · have hD0 : D = ∅ := by rw [hD, he]; simp
      exact ⟨0, Nat.zero_le _, by rw [hD0]; simp, by rw [hD0, if_pos rfl]⟩
    · have hDk : D = AST.dom (cL.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
      have hlt : i.val < iv.val := by
        by_contra hge
        push_neg at hge
        have hsub := dom_mono cL (Fin.le_iff_val_le_val.2 hge)
        have hm : C0 ∈ AST.dom (cL.mem iv) := by
          rw [hiv]; exact Finset.mem_inter.2 ⟨LQ92Aux.resid_sub _ _ hC0, hC0P⟩
        exact hC0D (hDk ▸ hsub hm)
      refine ⟨i.val + 1, by omega, by rw [hDk, cL.card_dom]; omega, ?_⟩
      rw [if_neg (by omega), hDk, mem_eq_memN, Nat.add_sub_cancel]
  have hjl : j < ((AST.setP L pos).card + 1) / 2 := lt_of_le_of_lt hjiv iv.isLt
  have hjsub : AST.dom (memN cL j) ⊆ AST.prim v ∩ AST.setP L pos := by
    rw [← hiv, mem_eq_memN]; exact memN_mono cL hjiv iv.isLt
  have hDj' : D ⊆ AST.dom (memN cL j) := by
    rw [hDj]
    split_ifs with h
    · exact Finset.empty_subset _
    · exact memN_mono cL (by omega) hjl
  have hlam : lamU cL j = AST.dom (memN cL j) \ D := by unfold lamU; rw [hDj]
  have hAR : lamU cL j ⊆ LQ92Aux.residV F v := by
    rw [hlam, hR]
    intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_sdiff.1 hC
    have hCP := hjsub hC1
    refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hCP).1, ?_⟩
    intro hin
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    by_cases hk0 : AST.lo k = 0
    · exact hC2 (by
        rw [hD]
        exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, hk0⟩, hCk⟩, (Finset.mem_inter.1 hCP).2⟩)
    · rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (fr.hK hk)) hk0 hCk) with h5 | h5
      · exact LQ92PC.PM_disj (Finset.mem_inter.1 hCP).2 h5
      · exact LQ92PC.PE_disj (Finset.mem_inter.1 hCP).2 h5
  have hRA : LQ92Aux.residV F v ⊆ lamU cL j := by
    intro C2 hC2
    by_contra hn
    apply hno
    obtain ⟨hroomL, -, -⟩ := vtx_room hval hcomp hv
    have hlt := wt_lt hA.1.1 hAR hC2 hn
    have hrl := hroomL h0
    rw [hlam] at hlt
    rw [h0] at hrl
    have fr0 : Frame F 0 (AST.hi v) (AST.prim v) (kids F v) := by rw [← h0]; exact fr
    exact moveLam hA hF fr0 j hjl (by rw [← hD]; exact hjD) (hjsub.trans Finset.inter_subset_left)
      (by rw [← hD]; omega)
  refine ⟨j, hjl, ?_, hRA⟩
  apply Finset.Subset.antisymm hjsub
  intro C hC
  obtain ⟨hCv, hCP⟩ := Finset.mem_inter.1 hC
  by_cases hCR : C ∈ LQ92Aux.residV F v
  · exact Finset.sdiff_subset (hRA hCR)
  · have hin : C ∈ (kids F v).biUnion AST.prim := by
      rw [hR] at hCR
      by_contra hn
      exact hCR (Finset.mem_sdiff.2 ⟨hCv, hn⟩)
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    apply hDj'
    rw [hD]
    refine Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, hCk⟩, hCP⟩
    by_contra hk0
    rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (fr.hK hk)) hk0 hCk) with h5 | h5
    · exact LQ92PC.PM_disj hCP h5
    · exact LQ92PC.PE_disj hCP h5

theorem vtxR (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (hno : ¬ ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY) {v : AV t (n / 2)} (hv : v ∈ F)
    (h0 : AST.hi v = n / 2 + 1) {C0 : Fin t} (hC0 : C0 ∈ LQ92Aux.residV F v) (hC0P : C0 ∈ AST.setM L pos) :
    ∃ j, j < ((AST.setM L pos).card + 1) / 2 ∧ AST.dom (memN cR j) = AST.prim v ∩ AST.setM L pos ∧
      LQ92Aux.residV F v ⊆ lamU cR j := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  have fr : Frame F (AST.lo v) (AST.hi v) (AST.prim v) (kids F v) := frameV hval hcomp hv
  have hR := resid_eq hval hcomp hv
  obtain ⟨iv, hiv⟩ := right_part hF hv h0
  obtain ⟨D, hD⟩ : ∃ D, D = ((kids F v).filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩ AST.setM L pos :=
    ⟨_, rfl⟩
  have hC0D : C0 ∉ D := by
    intro h
    rw [hD] at h
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 h).1
    rw [hR] at hC0
    exact (Finset.mem_sdiff.1 hC0).2 (Finset.mem_biUnion.2 ⟨k, (Finset.mem_filter.1 hk).1, hCk⟩)
  obtain ⟨j, hjiv, hjD, hDj⟩ : ∃ j, j ≤ iv.val ∧ (D.card + 1) / 2 = j ∧
      D = (if j = 0 then ∅ else AST.dom (memN cR (j - 1))) := by
    rcases Dr_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · have hD0 : D = ∅ := by rw [hD, he]; simp
      exact ⟨0, Nat.zero_le _, by rw [hD0]; simp, by rw [hD0, if_pos rfl]⟩
    · have hDk : D = AST.dom (cR.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
      have hlt : i.val < iv.val := by
        by_contra hge
        push_neg at hge
        have hsub := dom_mono cR (Fin.le_iff_val_le_val.2 hge)
        have hm : C0 ∈ AST.dom (cR.mem iv) := by
          rw [hiv]; exact Finset.mem_inter.2 ⟨LQ92Aux.resid_sub _ _ hC0, hC0P⟩
        exact hC0D (hDk ▸ hsub hm)
      refine ⟨i.val + 1, by omega, by rw [hDk, cR.card_dom]; omega, ?_⟩
      rw [if_neg (by omega), hDk, mem_eq_memN, Nat.add_sub_cancel]
  have hjl : j < ((AST.setM L pos).card + 1) / 2 := lt_of_le_of_lt hjiv iv.isLt
  have hjsub : AST.dom (memN cR j) ⊆ AST.prim v ∩ AST.setM L pos := by
    rw [← hiv, mem_eq_memN]; exact memN_mono cR hjiv iv.isLt
  have hDj' : D ⊆ AST.dom (memN cR j) := by
    rw [hDj]
    split_ifs with h
    · exact Finset.empty_subset _
    · exact memN_mono cR (by omega) hjl
  have hlam : lamU cR j = AST.dom (memN cR j) \ D := by unfold lamU; rw [hDj]
  have hAR : lamU cR j ⊆ LQ92Aux.residV F v := by
    rw [hlam, hR]
    intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_sdiff.1 hC
    have hCP := hjsub hC1
    refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hCP).1, ?_⟩
    intro hin
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    by_cases hk0 : AST.hi k = n / 2 + 1
    · exact hC2 (by
        rw [hD]
        exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, hk0⟩, hCk⟩, (Finset.mem_inter.1 hCP).2⟩)
    · rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (fr.hK hk)) hk0 hCk) with h5 | h5
      · exact LQ92PC.PM_disj h5 (Finset.mem_inter.1 hCP).2
      · exact LQ92PC.ME_disj (Finset.mem_inter.1 hCP).2 h5
  have hRA : LQ92Aux.residV F v ⊆ lamU cR j := by
    intro C2 hC2
    by_contra hn
    apply hno
    obtain ⟨-, hroomR, -⟩ := vtx_room hval hcomp hv
    have hlt := wt_lt hA.1.1 hAR hC2 hn
    have hrl := hroomR h0
    rw [hlam] at hlt
    rw [h0] at hrl
    have fr0 : Frame F (AST.lo v) (n / 2 + 1) (AST.prim v) (kids F v) := by rw [← h0]; exact fr
    exact moveRho hA hF fr0 j hjl (by rw [← hD]; exact hjD) (hjsub.trans Finset.inter_subset_left)
      (by rw [← hD]; omega)
  refine ⟨j, hjl, ?_, hRA⟩
  apply Finset.Subset.antisymm hjsub
  intro C hC
  obtain ⟨hCv, hCP⟩ := Finset.mem_inter.1 hC
  by_cases hCR : C ∈ LQ92Aux.residV F v
  · exact Finset.sdiff_subset (hRA hCR)
  · have hin : C ∈ (kids F v).biUnion AST.prim := by
      rw [hR] at hCR
      by_contra hn
      exact hCR (Finset.mem_sdiff.2 ⟨hCv, hn⟩)
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    apply hDj'
    rw [hD]
    refine Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, hCk⟩, hCP⟩
    by_contra hk0
    rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (fr.hK hk)) hk0 hCk) with h5 | h5
    · exact LQ92PC.PM_disj h5 hCP
    · exact LQ92PC.ME_disj hCP h5

end Vertex

end LQ99
namespace LQ99

open AST
open Classical

section Count

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- The label set of the bound (2.3): even cycles, left size classes, right size classes. -/
noncomputable def Lam (L : Fin t → ℕ) (pos : Fin t → Bool) : Finset (Fin t ⊕ ℕ ⊕ ℕ) :=
  (AST.setE L pos).disjSum
    ((Finset.range (((AST.setP L pos).card + 1) / 2)).disjSum (Finset.range (((AST.setM L pos).card + 1) / 2)))

noncomputable def part (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos)) :
    Fin t ⊕ ℕ ⊕ ℕ → Finset (Fin t)
  | Sum.inl C => {C}
  | Sum.inr (Sum.inl j) => lamU cL j
  | Sum.inr (Sum.inr j) => lamU cR j

theorem lab_props (hA : AST.OpenA n L pos) {r : Finset (AV t (n / 2))} (hr : r ∈ AST.alloc n L pos) :
    (∀ v ∈ r, LQ92Aux.lab L pos r v ∈ Lam L pos) ∧ Set.InjOn (LQ92Aux.lab L pos r) (r : Set (AV t (n / 2))) := by
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hr).2
  have hlt : ∀ u ∈ r, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  refine ⟨?_, ?_⟩
  · intro v hv
    unfold Lam
    cases hl : LQ92Aux.lab L pos r v with
    | inl C => exact Finset.inl_mem_disjSum.2 (LQ92Aux.lab_inl hl).2
    | inr y =>
      refine Finset.inr_mem_disjSum.2 ?_
      cases y with
      | inl i =>
        refine Finset.inl_mem_disjSum.2 (Finset.mem_range.2 ?_)
        obtain ⟨-, h0, hi⟩ := LQ92Aux.lab_inrl hl
        have o := LQ92Aux.oddP' (hval v hv) h0
        have := Finset.card_le_card (Finset.inter_subset_left : AST.setP L pos ∩ AST.prim v ⊆ AST.setP L pos)
        omega
      | inr i =>
        refine Finset.inr_mem_disjSum.2 (Finset.mem_range.2 ?_)
        obtain ⟨hE, h0, hi⟩ := LQ92Aux.lab_inrr hl
        have o := LQ92Aux.oddM' (hval v hv) (LQ92Aux.right_of_noE hval hcomp hv hE h0)
        have := Finset.card_le_card (Finset.inter_subset_left : AST.setM L pos ∩ AST.prim v ⊆ AST.setM L pos)
        omega
  · intro v hv u hu h
    have hv' : v ∈ r := Finset.mem_coe.1 hv
    have hu' : u ∈ r := Finset.mem_coe.1 hu
    by_contra hne
    cases hl : LQ92Aux.lab L pos r v with
    | inl C =>
      rw [hl] at h
      exact Finset.disjoint_left.1 (LQ92Aux.resid_disj r hcomp v u hv' hu' hne) (LQ92Aux.lab_inl hl).1
        (LQ92Aux.lab_inl h.symm).1
    | inr y =>
      rw [hl] at h
      cases y with
      | inl i =>
        obtain ⟨hEv, h0v, hiv⟩ := LQ92Aux.lab_inrl hl
        obtain ⟨hEu, h0u, hiu⟩ := LQ92Aux.lab_inrl h.symm
        have ov := LQ92Aux.oddP' (hval v hv') h0v
        have ou := LQ92Aux.oddP' (hval u hu') h0u
        have hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨
            AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v) := by
          rcases (hcomp v hv' u hu' hne).2.1 with hp | hp | hp
          · unfold AST.Perp at hp; have := hlt v hv'; have := hlt u hu'; omega
          · exact Or.inl hp
          · exact Or.inr hp
        exact LQ92Aux.side_inj hval hcomp (AST.setP L pos) hv' hu' hne hnest
          ((LQ92Aux.resid_odd hval hcomp hv' hEv).1 h0v) ((LQ92Aux.resid_odd hval hcomp hu' hEu).1 h0u) (by omega)
      | inr i =>
        obtain ⟨hEv, h0v, hiv⟩ := LQ92Aux.lab_inrr hl
        obtain ⟨hEu, h0u, hiu⟩ := LQ92Aux.lab_inrr h.symm
        have hRv := LQ92Aux.right_of_noE hval hcomp hv' hEv h0v
        have hRu := LQ92Aux.right_of_noE hval hcomp hu' hEu h0u
        have ov := LQ92Aux.oddM' (hval v hv') hRv
        have ou := LQ92Aux.oddM' (hval u hu') hRu
        have hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨
            AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v) := by
          rcases (hcomp v hv' u hu' hne).2.1 with hp | hp | hp
          · unfold AST.Perp at hp; have := hlt v hv'; have := hlt u hu'; omega
          · exact Or.inl hp
          · exact Or.inr hp
        exact LQ92Aux.side_inj hval hcomp (AST.setM L pos) hv' hu' hne hnest
          ((LQ92Aux.resid_odd hval hcomp hv' hEv).2 hRv) ((LQ92Aux.resid_odd hval hcomp hu' hEu).2 hRu) (by omega)

theorem mem_Lam_P {j : ℕ} (h : (Sum.inr (Sum.inl j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos) :
    j < ((AST.setP L pos).card + 1) / 2 := by
  unfold Lam at h
  exact Finset.mem_range.1 (Finset.inl_mem_disjSum.1 (Finset.inr_mem_disjSum.1 h))

theorem mem_Lam_M {j : ℕ} (h : (Sum.inr (Sum.inr j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos) :
    j < ((AST.setM L pos).card + 1) / 2 := by
  unfold Lam at h
  exact Finset.mem_range.1 (Finset.inr_mem_disjSum.1 (Finset.inr_mem_disjSum.1 h))

theorem mem_Lam_E {C : Fin t} (h : (Sum.inl C : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos) : C ∈ AST.setE L pos := by
  unfold Lam at h
  exact Finset.inl_mem_disjSum.1 h

theorem N_not {C : Fin t} (h : C ∈ AST.setN L pos) :
    C ∉ AST.setP L pos ∧ C ∉ AST.setM L pos ∧ C ∉ AST.setE L pos := by
  simp only [AST.setN, AST.setP, AST.setM, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsN, AST.IsP,
    AST.IsM, AST.IsE] at h ⊢
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · rw [h.1] at h'; exact absurd h'.1 (by decide)
  · omega
  · rw [h.1] at h'; exact absurd h'.1 (by decide)

theorem part_kind (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    {y : Fin t ⊕ ℕ ⊕ ℕ} (hy : y ∈ Lam L pos) :
    part cL cR y ⊆ AST.setP L pos ∪ AST.setM L pos ∪ AST.setE L pos := by
  rcases y with C | j | j
  · intro x hx
    rw [show part cL cR (Sum.inl C) = {C} from rfl, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_union_right _ (mem_Lam_E hy)
  · exact (lamU_sub cL j).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact (lamU_sub cR j).trans (Finset.subset_union_right.trans Finset.subset_union_left)

theorem part_nonempty (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    {y : Fin t ⊕ ℕ ⊕ ℕ} (hy : y ∈ Lam L pos) : (part cL cR y).Nonempty := by
  rcases y with C | j | j
  · exact Finset.singleton_nonempty C
  · exact lamU_nonempty cL (mem_Lam_P hy)
  · exact lamU_nonempty cR (mem_Lam_M hy)

theorem disj_of {X Y T1 T2 : Finset (Fin t)} (h1 : X ⊆ T1) (h2 : Y ⊆ T2) (h : ∀ C, C ∈ T1 → C ∈ T2 → False) :
    Disjoint X Y := by
  rw [Finset.disjoint_left]
  intro C hX hY
  exact h C (h1 hX) (h2 hY)

/-- Parts of distinct labels are disjoint. -/
theorem part_disj (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    {y y' : Fin t ⊕ ℕ ⊕ ℕ} (hy : y ∈ Lam L pos) (hy' : y' ∈ Lam L pos) (hne : y ≠ y') :
    Disjoint (part cL cR y) (part cL cR y') := by
  have hPE : ∀ C, C ∈ AST.setP L pos → C ∈ AST.setE L pos → False := fun C h1 h2 => LQ92PC.PE_disj h1 h2
  have hEP : ∀ C, C ∈ AST.setE L pos → C ∈ AST.setP L pos → False := fun C h1 h2 => LQ92PC.PE_disj h2 h1
  have hME : ∀ C, C ∈ AST.setM L pos → C ∈ AST.setE L pos → False := fun C h1 h2 => LQ92PC.ME_disj h1 h2
  have hEM : ∀ C, C ∈ AST.setE L pos → C ∈ AST.setM L pos → False := fun C h1 h2 => LQ92PC.ME_disj h2 h1
  have hPM : ∀ C, C ∈ AST.setP L pos → C ∈ AST.setM L pos → False := fun C h1 h2 => LQ92PC.PM_disj h1 h2
  have hMP : ∀ C, C ∈ AST.setM L pos → C ∈ AST.setP L pos → False := fun C h1 h2 => LQ92PC.PM_disj h2 h1
  rcases y with C | j | j <;> rcases y' with C' | j' | j'
  · show Disjoint {C} {C'}
    rw [Finset.disjoint_singleton]
    exact fun h => hne (by rw [h])
  · exact disj_of (Finset.singleton_subset_iff.2 (mem_Lam_E hy)) (lamU_sub cL j') hEP
  · exact disj_of (Finset.singleton_subset_iff.2 (mem_Lam_E hy)) (lamU_sub cR j') hEM
  · exact disj_of (lamU_sub cL j) (Finset.singleton_subset_iff.2 (mem_Lam_E hy')) hPE
  · show Disjoint (lamU cL j) (lamU cL j')
    rcases Nat.lt_trichotomy j j' with h | h | h
    · exact lamU_disj cL h (mem_Lam_P hy')
    · exact absurd (by rw [h]) hne
    · exact (lamU_disj cL h (mem_Lam_P hy)).symm
  · exact disj_of (lamU_sub cL j) (lamU_sub cR j') hPM
  · exact disj_of (lamU_sub cR j) (Finset.singleton_subset_iff.2 (mem_Lam_E hy')) hME
  · exact disj_of (lamU_sub cR j) (lamU_sub cL j') hMP
  · show Disjoint (lamU cR j) (lamU cR j')
    rcases Nat.lt_trichotomy j j' with h | h | h
    · exact lamU_disj cR h (mem_Lam_M hy')
    · exact absurd (by rw [h]) hne
    · exact (lamU_disj cR h (mem_Lam_M hy)).symm

/-- in a face of the piece that no vertex extends, the part of an unused label lies in
no vertex. -/
theorem unused_free (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (hno : ¬ ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY)
    {y : Fin t ⊕ ℕ ⊕ ℕ} (hyΛ : y ∈ Lam L pos) (hyU : y ∉ F.image (LQ92Aux.lab L pos F)) :
    ∀ v ∈ F, Disjoint (part cL cR y) (AST.prim v) := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  intro v hv
  rw [Finset.disjoint_left]
  intro C hCy hCv
  obtain ⟨w, hw, hCw⟩ := min_vertex hval hcomp hv hCv
  apply hyU
  refine Finset.mem_image.2 ⟨w, hw, ?_⟩
  rcases y with C1 | j | j
  · have hCC : C = C1 := Finset.mem_singleton.1 hCy
    subst hCC
    have hCE := mem_Lam_E hyΛ
    cases hl : LQ92Aux.lab L pos F w with
    | inl C2 =>
      obtain ⟨hC2R, hC2E⟩ := LQ92Aux.lab_inl hl
      have := vtxE hA hF hno hw hC2R hC2E hCw
      rw [Finset.mem_singleton.1 this]
    | inr z =>
      exfalso
      rcases z with i | i
      · exact (LQ92Aux.lab_inrl hl).1 ⟨C, hCw, hCE⟩
      · exact (LQ92Aux.lab_inrr hl).1 ⟨C, hCw, hCE⟩
  · have hCP : C ∈ AST.setP L pos := lamU_sub cL j hCy
    have hvalw := hval w hw
    have h0 : AST.lo w = 0 := by
      by_contra h0
      rcases Finset.mem_union.1 (LQ92PC.prim_ME hvalw h0 (LQ92Aux.resid_sub _ _ hCw)) with h5 | h5
      · exact LQ92PC.PM_disj hCP h5
      · exact LQ92PC.PE_disj hCP h5
    obtain ⟨j', hj'l, hdom, hRsub⟩ := vtxL hA hF hno hw h0 hCw hCP
    have hnoE : ¬ ∃ C ∈ LQ92Aux.residV F w, C ∈ AST.setE L pos := by
      rintro ⟨C3, hC3, hC3E⟩
      exact LQ92PC.PE_disj (lamU_sub cL j' (hRsub hC3)) hC3E
    have hlab : LQ92Aux.lab L pos F w = Sum.inr (Sum.inl ((AST.setP L pos ∩ AST.prim w).card / 2)) := by
      unfold LQ92Aux.lab; rw [dif_neg hnoE, if_pos h0]
    have hcard : (AST.setP L pos ∩ AST.prim w).card = 2 * j' + 1 := by
      rw [Finset.inter_comm, ← hdom, card_memN cL hj'l]
    have hjj : j = j' := by
      have hC' := hRsub hCw
      rcases Nat.lt_trichotomy j j' with h | h | h
      · exact absurd hC' (Finset.disjoint_left.1 (lamU_disj cL h hj'l) hCy)
      · exact h
      · exact absurd hCy (Finset.disjoint_left.1 (lamU_disj cL h (mem_Lam_P hyΛ)) hC')
    rw [hlab, hcard, hjj]
    congr 2
    omega
  · have hCM : C ∈ AST.setM L pos := lamU_sub cR j hCy
    have hvalw := hval w hw
    have h1 : AST.hi w = n / 2 + 1 := by
      by_contra h1
      rcases Finset.mem_union.1 (LQ92PC.prim_PE hvalw h1 (LQ92Aux.resid_sub _ _ hCw)) with h5 | h5
      · exact LQ92PC.PM_disj h5 hCM
      · exact LQ92PC.ME_disj hCM h5
    have h0 : AST.lo w ≠ 0 := by
      have hI := hvalw.1
      unfold AST.IsInterval at hI
      intro h; exact hI.2.2 ⟨h, h1⟩
    obtain ⟨j', hj'l, hdom, hRsub⟩ := vtxR hA hF hno hw h1 hCw hCM
    have hnoE : ¬ ∃ C ∈ LQ92Aux.residV F w, C ∈ AST.setE L pos := by
      rintro ⟨C3, hC3, hC3E⟩
      exact LQ92PC.ME_disj (lamU_sub cR j' (hRsub hC3)) hC3E
    have hlab : LQ92Aux.lab L pos F w = Sum.inr (Sum.inr ((AST.setM L pos ∩ AST.prim w).card / 2)) := by
      unfold LQ92Aux.lab; rw [dif_neg hnoE, if_neg h0]
    have hcard : (AST.setM L pos ∩ AST.prim w).card = 2 * j' + 1 := by
      rw [Finset.inter_comm, ← hdom, card_memN cR hj'l]
    have hjj : j = j' := by
      have hC' := hRsub hCw
      rcases Nat.lt_trichotomy j j' with h | h | h
      · exact absurd hC' (Finset.disjoint_left.1 (lamU_disj cR h hj'l) hCy)
      · exact h
      · exact absurd hCy (Finset.disjoint_left.1 (lamU_disj cR h (mem_Lam_M hyΛ)) hC')
    rw [hlab, hcard, hjj]
    congr 2
    omega

/-- hand proof step 12): a face of a full piece with fewer than `R(T)` vertices
is extended by one vertex inside the piece. -/
theorem step (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) (hlt : F.card < AST.facetCard L pos) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  by_contra hno
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  have hltF : ∀ u ∈ F, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  obtain ⟨hmaps, hinj⟩ := lab_props hA hFa
  -- the unused labels
  obtain ⟨U, hUdef⟩ : ∃ U, U = Lam L pos \ F.image (LQ92Aux.lab L pos F) := ⟨_, rfl⟩
  have himg : F.image (LQ92Aux.lab L pos F) ⊆ Lam L pos := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact hmaps v hv
  have hcimg : (F.image (LQ92Aux.lab L pos F)).card = F.card := Finset.card_image_of_injOn hinj
  have hsd := Finset.card_sdiff_add_card_eq_card himg
  have hΛ : (Lam L pos).card = (AST.setE L pos).card + (((AST.setP L pos).card + 1) / 2 + ((AST.setM L pos).card + 1) / 2) := by
    unfold Lam; simp only [Finset.card_disjSum, Finset.card_range]
  rw [← hUdef, hcimg, hΛ] at hsd
  have hg1 : AST.gam L pos ≤ 1 := by unfold AST.gam; split_ifs <;> omega
  have hU : AST.gam L pos + 1 ≤ U.card := by
    unfold AST.facetCard at hlt
    omega
  have hUΛ : ∀ y ∈ U, y ∈ Lam L pos := fun y hy => (Finset.mem_sdiff.1 (hUdef ▸ hy)).1
  have hfree : ∀ y ∈ U, ∀ v ∈ F, Disjoint (part cL cR y) (AST.prim v) := by
    intro y hy
    rw [hUdef] at hy
    exact unused_free hA hF hno (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hy).2
  -- the root
  have frR : Frame F 0 (n / 2 + 1) Finset.univ (LQ92Aux.maxOf F) := frameR hval hcomp
  have hid0 := node_id hval hcomp frR
  obtain ⟨R0, hR0def⟩ : ∃ R0, R0 = Finset.univ \ (LQ92Aux.maxOf F).biUnion AST.prim := ⟨_, rfl⟩
  rw [← hR0def] at hid0
  have hwn : AST.wt L Finset.univ = n := hA.1.2.2.2.1
  have hn2 : n % 2 = 0 := hA.1.2.2.1
  have hsL1 := left_le_one frR
  have hsR1 := right_le_one hval frR
  have hinR0 : ∀ X : Finset (Fin t), (∀ v ∈ F, Disjoint X (AST.prim v)) → X ⊆ R0 := by
    intro X hX C hC
    rw [hR0def]
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
    intro hin
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    exact Finset.disjoint_left.1 (hX k (Finset.mem_filter.1 hk).1) hC hCk
  have hR0sub : ∀ y ∈ U, part cL cR y ⊆ R0 := fun y hy => hinR0 _ (hfree y hy)

  have hroom : ∀ yA ∈ Lam L pos, part cL cR yA ⊆ R0 → AST.wt L (part cL cR yA) + 1 ≤ AST.wt L R0 := by
    intro yA hyA hsub
    obtain ⟨X, hXR, hXne, hXd⟩ : ∃ X, X ⊆ R0 ∧ X.Nonempty ∧ Disjoint X (part cL cR yA) := by
      by_cases hN : AST.setN L pos = ∅
      · have hg : AST.gam L pos = 1 := by unfold AST.gam; rw [if_pos hN]
        have h1 := Finset.pred_card_le_card_erase (s := U) (a := yA)
        obtain ⟨y', hy'⟩ := Finset.card_pos.1 (by omega : 0 < (U.erase yA).card)
        obtain ⟨hne, hy'U⟩ := Finset.mem_erase.1 hy'
        exact ⟨part cL cR y', hR0sub y' hy'U, part_nonempty cL cR (hUΛ y' hy'U),
          part_disj cL cR (hUΛ y' hy'U) hyA hne⟩
      · refine ⟨AST.setN L pos, ?_, Finset.nonempty_iff_ne_empty.2 hN, ?_⟩
        · apply hinR0
          intro v hv
          rw [Finset.disjoint_left]
          intro C hCN hCv
          have hnot := N_not hCN
          by_cases h0 : AST.lo v = 0
          · rcases Finset.mem_union.1 (((hval v hv).2.2.1 h0).1 hCv) with h5 | h5
            · exact hnot.1 h5
            · exact hnot.2.2 h5
          · rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval v hv) h0 hCv) with h5 | h5
            · exact hnot.2.1 h5
            · exact hnot.2.2 h5
        · rw [Finset.disjoint_left]
          intro C hCN hCp
          have hnot := N_not hCN
          rcases Finset.mem_union.1 (part_kind cL cR hyA hCp) with h5 | h5
          · rcases Finset.mem_union.1 h5 with h6 | h6
            · exact hnot.1 h6
            · exact hnot.2.1 h6
          · exact hnot.2.2 h5
    have hu : part cL cR yA ∪ X ⊆ R0 := Finset.union_subset hsub hXR
    have hle : AST.wt L (part cL cR yA ∪ X) ≤ AST.wt L R0 := by
      unfold AST.wt; exact Finset.sum_le_sum_of_subset hu
    have heq : AST.wt L (part cL cR yA ∪ X) = AST.wt L (part cL cR yA) + AST.wt L X := by
      unfold AST.wt; exact Finset.sum_union hXd.symm
    have hX1 := card_le_wt hA.1.1 X
    have hX2 := Finset.card_pos.2 hXne
    omega
  by_cases hLm : ∃ j, (Sum.inr (Sum.inl j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ U
  ·
    obtain ⟨j0, hj0U⟩ := hLm
    have hj0l := mem_Lam_P (hUΛ _ hj0U)
    apply hno
    obtain ⟨D, hD⟩ : ∃ D, D = ((LQ92Aux.maxOf F).filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos :=
      ⟨_, rfl⟩
    obtain ⟨j, hjj0, hjD, hDj⟩ : ∃ j, j ≤ j0 ∧ (D.card + 1) / 2 = j ∧
        D = (if j = 0 then ∅ else AST.dom (memN cL (j - 1))) := by
      rcases Dl_cases hF frR with he | ⟨k, hkK, hk0, hks, i, hi⟩
      · have hD0 : D = ∅ := by rw [hD, he]; simp
        exact ⟨0, Nat.zero_le _, by rw [hD0]; simp, by rw [hD0, if_pos rfl]⟩
      · have hDk : D = AST.dom (cL.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
        have hlt' : i.val < j0 := by
          by_contra hge
          push_neg at hge
          obtain ⟨C, hC⟩ := lamU_nonempty cL hj0l
          have h1 : C ∈ AST.dom (cL.mem i) := by
            rw [mem_eq_memN]; exact memN_mono cL hge i.isLt (Finset.sdiff_subset hC)
          rw [hi] at h1
          exact Finset.disjoint_left.1 (hfree _ hj0U k (Finset.mem_filter.1 hkK).1) hC (Finset.mem_inter.1 h1).1
        refine ⟨i.val + 1, by omega, by rw [hDk, cL.card_dom]; omega, ?_⟩
        rw [if_neg (by omega), hDk, mem_eq_memN, Nat.add_sub_cancel]
    have hjl : j < ((AST.setP L pos).card + 1) / 2 := by omega
    have hlam : lamU cL j = AST.dom (memN cL j) \ D := by unfold lamU; rw [hDj]
    have hAR0 : lamU cL j ⊆ R0 := by
      rw [hlam, hR0def]
      intro C hC
      obtain ⟨hC1, hC2⟩ := Finset.mem_sdiff.1 hC
      have hCP := memN_sub cL j hC1
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
      intro hin
      obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
      by_cases hk0 : AST.lo k = 0
      · exact hC2 (by
          rw [hD]
          exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, hk0⟩, hCk⟩, hCP⟩)
      · rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (frR.hK hk)) hk0 hCk) with h5 | h5
        · exact LQ92PC.PM_disj hCP h5
        · exact LQ92PC.PE_disj hCP h5
    have hjΛ : (Sum.inr (Sum.inl j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos := by
      unfold Lam; exact Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 (Finset.mem_range.2 hjl))
    have hr := hroom _ hjΛ hAR0
    have hpart : part cL cR (Sum.inr (Sum.inl j)) = lamU cL j := rfl
    rw [hpart, hlam] at hr
    exact moveLam hA hF frR j hjl (by rw [← hD]; exact hjD) (Finset.subset_univ _) (by rw [← hD]; omega)
  · by_cases hRh : ∃ j, (Sum.inr (Sum.inr j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ U
    ·
      obtain ⟨j0, hj0U⟩ := hRh
      have hj0l := mem_Lam_M (hUΛ _ hj0U)
      apply hno
      obtain ⟨D, hD⟩ : ∃ D, D = ((LQ92Aux.maxOf F).filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩
          AST.setM L pos := ⟨_, rfl⟩
      obtain ⟨j, hjj0, hjD, hDj⟩ : ∃ j, j ≤ j0 ∧ (D.card + 1) / 2 = j ∧
          D = (if j = 0 then ∅ else AST.dom (memN cR (j - 1))) := by
        rcases Dr_cases hF frR with he | ⟨k, hkK, hk0, hks, i, hi⟩
        · have hD0 : D = ∅ := by rw [hD, he]; simp
          exact ⟨0, Nat.zero_le _, by rw [hD0]; simp, by rw [hD0, if_pos rfl]⟩
        · have hDk : D = AST.dom (cR.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
          have hlt' : i.val < j0 := by
            by_contra hge
            push_neg at hge
            obtain ⟨C, hC⟩ := lamU_nonempty cR hj0l
            have h1 : C ∈ AST.dom (cR.mem i) := by
              rw [mem_eq_memN]; exact memN_mono cR hge i.isLt (Finset.sdiff_subset hC)
            rw [hi] at h1
            exact Finset.disjoint_left.1 (hfree _ hj0U k (Finset.mem_filter.1 hkK).1) hC (Finset.mem_inter.1 h1).1
          refine ⟨i.val + 1, by omega, by rw [hDk, cR.card_dom]; omega, ?_⟩
          rw [if_neg (by omega), hDk, mem_eq_memN, Nat.add_sub_cancel]
      have hjl : j < ((AST.setM L pos).card + 1) / 2 := by omega
      have hlam : lamU cR j = AST.dom (memN cR j) \ D := by unfold lamU; rw [hDj]
      have hAR0 : lamU cR j ⊆ R0 := by
        rw [hlam, hR0def]
        intro C hC
        obtain ⟨hC1, hC2⟩ := Finset.mem_sdiff.1 hC
        have hCP := memN_sub cR j hC1
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
        intro hin
        obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
        by_cases hk0 : AST.hi k = n / 2 + 1
        · exact hC2 (by
            rw [hD]
            exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, hk0⟩, hCk⟩, hCP⟩)
        · rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (frR.hK hk)) hk0 hCk) with h5 | h5
          · exact LQ92PC.PM_disj h5 hCP
          · exact LQ92PC.ME_disj hCP h5
      have hjΛ : (Sum.inr (Sum.inr j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos := by
        unfold Lam; exact Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_range.2 hjl))
      have hr := hroom _ hjΛ hAR0
      have hpart : part cL cR (Sum.inr (Sum.inr j)) = lamU cR j := rfl
      rw [hpart, hlam] at hr
      exact moveRho hA hF frR j hjl (by rw [← hD]; exact hjD) (Finset.subset_univ _) (by rw [← hD]; omega)
    ·
      push_neg at hLm hRh
      obtain ⟨y, hyU⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
      rcases y with C | j | j
      · have hyΛ := hUΛ _ hyU
        have hCE := mem_Lam_E hyΛ
        have hCR0 : ({C} : Finset (Fin t)) ⊆ R0 := hR0sub _ hyU
        have hq1 := hA.2.2
        have h0Λ : (Sum.inr (Sum.inr 0) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos := by
          unfold Lam
          exact Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_range.2 (by omega)))
        have h0img : (Sum.inr (Sum.inr 0) : Fin t ⊕ ℕ ⊕ ℕ) ∈ F.image (LQ92Aux.lab L pos F) := by
          by_contra h
          exact hRh 0 (by rw [hUdef]; exact Finset.mem_sdiff.2 ⟨h0Λ, h⟩)
        obtain ⟨v, hv, hlv⟩ := Finset.mem_image.1 h0img
        obtain ⟨hE, h0, -⟩ := LQ92Aux.lab_inrr hlv
        have hRv := LQ92Aux.right_of_noE hval hcomp hv hE h0
        obtain ⟨w, hw, hwv⟩ := LQ92Aux.exists_maxOf F F (Finset.Subset.refl _) hltF hcomp v hv
        have hIw := (hval w (Finset.mem_filter.1 hw).1).1
        unfold AST.IsInterval at hIw
        unfold AST.Sub at hwv
        have hwR : AST.hi w = n / 2 + 1 := by omega
        have hKr : ((LQ92Aux.maxOf F).filter (fun k => AST.hi k = n / 2 + 1)).Nonempty :=
          ⟨w, Finset.mem_filter.2 ⟨hw, hwR⟩⟩
        have hsR := Finset.card_pos.2 hKr
        have hr := hroom _ hyΛ hCR0
        have hpart : part cL cR (Sum.inl C) = {C} := rfl
        have hwC : AST.wt L {C} = L C := by unfold AST.wt; rw [Finset.sum_singleton]
        rw [hpart, hwC] at hr
        have hCK : ∀ k ∈ LQ92Aux.maxOf F, C ∉ AST.prim k := fun k hk =>
          Finset.disjoint_singleton_left.1 (hfree _ hyU k (Finset.mem_filter.1 hk).1)
        apply hno
        exact moveRE hA hF frR C hCE (Finset.mem_univ _) hCK (fun _ => hKr) (by omega)
      · exact absurd hyU (hLm j)
      · exact absurd hyU (hRh j)

/-- **PCii** (piece purity): every face of a full piece lies in a face of the same piece with `R(T)` vertices. -/
theorem pcpure : AST.PCPure := by
  intro n t L pos hA cL cR gX gY s hs
  have hne : ((AST.piece n L pos cL cR gX gY).filter (fun r => s ⊆ r)).Nonempty :=
    ⟨s, Finset.mem_filter.2 ⟨hs, Finset.Subset.refl _⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hrP, hsr⟩ := Finset.mem_filter.1 hr
  refine ⟨r, hrP, hsr, ?_⟩
  have hle := LQ92Aux.bound n t L pos hA r (LQ92Red.of_mem_filter' hrP)
  by_contra hne'
  obtain ⟨v, hv, hins⟩ := step hA hrP (by omega)
  have := hmax (insert v r) (Finset.mem_filter.2 ⟨hins, hsr.trans (Finset.subset_insert _ _)⟩)
  rw [Finset.card_insert_of_notMem hv] at this
  omega

end Count

end LQ99

theorem unitProof_C5REL : AST.C5REL := by
  exact lq92_RELSHPC (LQ92Red.purpc LQ99.pcpure) (LQ92Red.pcpc LQ99.pcpure)

namespace LSL57FULL

open Classical F1 L57K L57C1

def UNIT_ALLOC : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (AI.AV t (n / 2))],
    AI.OpenA n L pos → IsCM (AI.alloc n L pos)

def UNIT_L57FULL : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), (∏ i : Fin (2 * M), tsgn (p.2 i)) = -1 →
    ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d →
      ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ) (pos : Fin t → Bool),
        L57ID.IsCycleEnum p cyc L pos → (AI.setE L pos).Nonempty →
        ∀ [LinearOrder (Finset (Vec × QVec))] [LinearOrder (L57J.Lab t (2 * M))]
          [LinearOrder (AI.AV t (2 * M / 2))],
          IsCM (Kp M d p) ∧ IsCM (AI.alloc (2 * M) L pos) ∧ IsCM (L57J.J11 (2 * M) L pos)

end LSL57FULL

theorem LSL57FULL.unitProof_ALLOC : LSL57FULL.UNIT_ALLOC :=
  unitProof_OPENARED unitProof_CHAINSH unitProof_FACETKEY (LQ92Red.purpc LQ99.pcpure) (LQ92Red.pcpc LQ99.pcpure) unitProof_C5REL

theorem LSL57FULL.unitProof_L57FULL : LSL57FULL.UNIT_L57FULL :=
  LSL57CORE.unitProof_L57CORE LSL57FULL.unitProof_ALLOC

