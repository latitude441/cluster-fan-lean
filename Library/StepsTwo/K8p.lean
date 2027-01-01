/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LFCSK8P

open F1 F16 F18 HXT486 HXRF SHL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def IvD {V : Type*} [LinearOrder V] (M : Finset (Finset V)) (m N : ℕ) (Fc τ : ℕ → Finset V) : Prop :=
  (∀ i < N, (Fc i).card = m ∧ τ i ⊆ Fc i ∧
      ∀ S, S ⊆ Fc i → ((S ∈ M ∧ ∀ j < i, ¬ S ⊆ Fc j) ↔ τ i ⊆ S)) ∧
    ∀ S ∈ M, ∃ i < N, S ⊆ Fc i

/-- Position `(i', k')` comes before `(i, k)` in the concatenated list: an earlier block, or the same block and an earlier
facet of its list. -/
abbrev LexLt (i' k' i k : ℕ) : Prop := i' < i ∨ (i' = i ∧ k' < k)

private theorem sub_of_union_disj {α : Type*} [DecidableEq α] {t G A : Finset α}
    (h : t ⊆ G ∪ A) (hd : Disjoint t A) : t ⊆ G := by
  intro x hx
  exact (Finset.mem_union.mp (h hx)).resolve_right (Finset.disjoint_left.mp hd hx)

theorem K8P (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (hnf : IsNF Q L u 1)
    (tb : Q.G → ℕ) (ht : IsBlockOrder Q L tb)
    (rep : ℕ → Q.G) (hrep : ∀ b, tb (rep (tb b)) = tb b)
    (zm : ℕ → Q.G) (hzm : ∀ i, IsBlockMin Q L (rep i) (zm i))
    (Nf mf : ℕ → ℕ) (G σ : ℕ → ℕ → Finset (AtomOf (CPFVtx Q.B)))
    (hgap : ∀ i, (∀ b, tb b ≠ i) → Nf i = 0)
    (hblk : ∀ b, IvD (Mblk Q F u 1 L (rep (tb b)) \ Mpblk Q F u 1 L tb (rep (tb b)))
      (mf (tb b)) (Nf (tb b)) (G (tb b)) (σ (tb b))) :
    (∀ i k, k < Nf i →
      σ i k ∪ Rblk Q F u 1 L (rep i) (zm i) ⊆ G i k ∪ Ablk Q F u 1 L (rep i) ∧
      (G i k ∪ Ablk Q F u 1 L (rep i)).card = mf i + (Ablk Q F u 1 L (rep i)).card ∧
      ∀ S, S ⊆ G i k ∪ Ablk Q F u 1 L (rep i) →
        ((S ∈ piece Q (some F) u 1 ∧
            ∀ i' k', k' < Nf i' → LexLt i' k' i k → ¬ S ⊆ G i' k' ∪ Ablk Q F u 1 L (rep i')) ↔
          σ i k ∪ Rblk Q F u 1 L (rep i) (zm i) ⊆ S)) ∧
    (∀ S ∈ piece Q (some F) u 1, ∃ i k, k < Nf i ∧ S ⊆ G i k ∪ Ablk Q F u 1 L (rep i)) := by
  classical
  have hN := NCON.unitProof_NCON Q F u L hnf tb ht
  -- a listed block value is a value of the block order, and its representative has that value
  have hrng : ∀ i k, k < Nf i → tb (rep i) = i := by
    intro i k hk
    by_cases h : ∃ b, tb b = i
    · obtain ⟨b, rfl⟩ := h
      exact hrep b
    · exact absurd (hgap i (fun b hb => h ⟨b, hb⟩)) (by omega)
  have hdat : ∀ i k, k < Nf i → IvD (Mblk Q F u 1 L (rep i) \ Mpblk Q F u 1 L tb (rep i)) (mf i) (Nf i) (G i) (σ i) := by
    intro i k hk
    have e := hrng i k hk
    have := hblk (rep i)
    rw [e] at this
    exact this
  -- membership in a block and in the earlier blocks
  have memU : ∀ b S, S ∈ Ublk Q F u 1 L b ↔ S ∈ piece Q (some F) u 1 ∧ InBlock Q L b S := by
    intro b S; unfold Ublk; rw [Finset.mem_filter]
  have memO : ∀ b S, S ∈ Oblk Q F u 1 L tb b ↔
      S ∈ Ublk Q F u 1 L b ∧ (S ∈ piece Q (some F) u 1 ∧ ∃ b', tb b' < tb b ∧ InBlock Q L b' S) := by
    intro b S; unfold Oblk Kbefore; rw [Finset.mem_filter, Finset.mem_filter]
  have hUc : ∀ b, IsComplex (Ublk Q F u 1 L b) := fun b => HXFRSTAux.blockComplex Q F u L b
  -- the listed facet (i, k) is a new face of its block
  have hFnew : ∀ i k, k < Nf i → G i k ∪ Ablk Q F u 1 L (rep i) ∈
      Ublk Q F u 1 L (rep i) \ Oblk Q F u 1 L tb (rep i) := by
    intro i k hk
    obtain ⟨hRA, _, hiff⟩ := hN (rep i) (zm i) (hzm i)
    obtain ⟨hcard, hsub, hint⟩ := (hdat i k hk).1 k hk
    have hGM := ((hint (G i k) (Finset.Subset.refl _)).2 hsub).1
    exact hiff _ |>.2 ⟨G i k, hGM, Ablk Q F u 1 L (rep i), hRA, Finset.Subset.refl _, rfl⟩
  -- the first block of a face
  have first : ∀ S ∈ piece Q (some F) u 1, ∃ i0, tb (rep i0) = i0 ∧
      S ∈ Ublk Q F u 1 L (rep i0) \ Oblk Q F u 1 L tb (rep i0) ∧ ∀ b', InBlock Q L b' S → i0 ≤ tb b' := by
    intro S hS
    obtain ⟨b1, hb1⟩ := U03Aux.face_in_block (F := F) (u := u) (δ := 1) L hS
    have hP : ∃ n, ∃ b, tb b = n ∧ InBlock Q L b S := ⟨tb b1, b1, rfl, ((memU b1 S).1 hb1).2⟩
    obtain ⟨b0, hb0, hin⟩ := Nat.find_spec hP
    have hmin : ∀ b', InBlock Q L b' S → Nat.find hP ≤ tb b' := fun b' h => Nat.find_min' hP ⟨b', rfl, h⟩
    have hrep0 : tb (rep (Nat.find hP)) = Nat.find hP := by rw [← hb0]; exact hrep b0
    have hinr : InBlock Q L (rep (Nat.find hP)) S :=
      U03Aux.inBlock_of_same ((ht.1 (rep (Nat.find hP)) b0).mp (by rw [hrep0, hb0])) hin
    refine ⟨Nat.find hP, hrep0, Finset.mem_sdiff.mpr ⟨(memU _ S).2 ⟨hS, hinr⟩, ?_⟩, hmin⟩
    intro hO
    obtain ⟨_, _, b', hlt, hb'⟩ := (memO _ S).1 hO
    have := hmin b' hb'
    omega
  -- a new face of the block of a listed value lies in a listed facet of that block
  have coverNew : ∀ i0, tb (rep i0) = i0 → ∀ S, S ∈ Ublk Q F u 1 L (rep i0) \ Oblk Q F u 1 L tb (rep i0) →
      ∃ k, k < Nf i0 ∧ S ⊆ G i0 k ∪ Ablk Q F u 1 L (rep i0) := by
    intro i0 hi0 S hS
    obtain ⟨_, _, hiff⟩ := hN (rep i0) (zm i0) (hzm i0)
    obtain ⟨t, htM, a, _, haA, rfl⟩ := (hiff S).1 hS
    have hd := hblk (rep i0)
    rw [hi0] at hd
    obtain ⟨k, hk, htG⟩ := hd.2 t htM
    exact ⟨k, hk, Finset.union_subset_union htG haA⟩
  refine ⟨?_, ?_⟩
  · intro i k hk
    have hti := hrng i k hk
    obtain ⟨hRA, hdis, hiff⟩ := hN (rep i) (zm i) (hzm i)
    obtain ⟨hcard, hsub, hint⟩ := (hdat i k hk).1 k hk
    have hGM := ((hint (G i k) (Finset.Subset.refl _)).2 hsub).1
    have hGA : Disjoint (G i k) (Ablk Q F u 1 L (rep i)) := hdis (G i k) (Finset.mem_sdiff.mp hGM).1
    refine ⟨Finset.union_subset_union hsub hRA, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hGA, hcard]
    intro S hS
    constructor
    · rintro ⟨hSK, hno⟩
      have hSU : S ∈ Ublk Q F u 1 L (rep i) := (hUc (rep i)).2 _ (Finset.mem_sdiff.mp (hFnew i k hk)).1 S hS
      have hSO : S ∉ Oblk Q F u 1 L tb (rep i) := by
        intro hO
        obtain ⟨_, _, b', hlt, hb'⟩ := (memO _ S).1 hO
        obtain ⟨i0, hi0, hnew0, hmin0⟩ := first S hSK
        obtain ⟨k0, hk0, hsub0⟩ := coverNew i0 hi0 S hnew0
        have := hmin0 b' hb'
        exact hno i0 k0 hk0 (Or.inl (by omega)) hsub0
      obtain ⟨t, htM, a, hRa, haA, rfl⟩ := (hiff _).1 (Finset.mem_sdiff.mpr ⟨hSU, hSO⟩)
      have htA : Disjoint t (Ablk Q F u 1 L (rep i)) := hdis t (Finset.mem_sdiff.mp htM).1
      have htG : t ⊆ G i k := sub_of_union_disj (Finset.subset_union_left.trans hS) htA
      have hst : σ i k ⊆ t := by
        refine (hint t htG).1 ⟨htM, fun j hj htj => ?_⟩
        exact hno i j (lt_trans hj hk) (Or.inr ⟨rfl, hj⟩) (Finset.union_subset_union htj haA)
      exact Finset.union_subset_union hst hRa
    · intro hτ
      have hσS : σ i k ⊆ S := Finset.subset_union_left.trans hτ
      have hRS : Rblk Q F u 1 L (rep i) (zm i) ⊆ S := Finset.subset_union_right.trans hτ
      set A := Ablk Q F u 1 L (rep i) with hAdef
      have hσA : Disjoint (σ i k) A := Finset.disjoint_of_subset_left hsub hGA
      have htG : S \ A ⊆ G i k := by
        intro x hx
        obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hS hxS)).resolve_right hxA
      have hσt : σ i k ⊆ S \ A := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hσS hx, Finset.disjoint_left.mp hσA hx⟩
      obtain ⟨htM, hearly⟩ := (hint (S \ A) htG).2 hσt
      have hSnew : S ∈ Ublk Q F u 1 L (rep i) \ Oblk Q F u 1 L tb (rep i) := by
        refine (hiff S).2 ⟨S \ A, htM, S ∩ A, ?_, Finset.inter_subset_right, (Finset.sdiff_union_inter S A).symm⟩
        exact Finset.subset_inter hRS hRA
      obtain ⟨hSU, hSO⟩ := Finset.mem_sdiff.mp hSnew
      refine ⟨((memU _ S).1 hSU).1, ?_⟩
      intro i' k' hk' hlex hsub'
      rcases hlex with hlt | ⟨rfl, hlt⟩
      · have hti' := hrng i' k' hk'
        have hSU' : S ∈ Ublk Q F u 1 L (rep i') := (hUc (rep i')).2 _ (Finset.mem_sdiff.mp (hFnew i' k' hk')).1 S hsub'
        apply hSO
        refine (memO _ S).2 ⟨hSU, ((memU _ S).1 hSU).1, rep i', ?_, ((memU _ S).1 hSU').2⟩
        omega
      · have hd' : Disjoint (S \ A) A := Finset.sdiff_disjoint
        exact hearly k' hlt (sub_of_union_disj (Finset.sdiff_subset.trans hsub') hd')
  · intro S hS
    obtain ⟨i0, hi0, hnew0, _⟩ := first S hS
    obtain ⟨k, hk, hsub⟩ := coverNew i0 hi0 S hnew0
    exact ⟨i0, k, hk, hsub⟩

end LFCSK8P
