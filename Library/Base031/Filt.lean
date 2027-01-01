/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.CplxGlue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace Filt

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- `K_{≤0} = K[univ \ VB] = (lk_K ∅)[univ \ VB]`, so the hypothesis
at the empty face gives `H~_i(K_{≤0}) = 0` for `i < D`. -/
theorem stage_zero_vanish [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) (VB : Finset V) (D : ℤ)
    (h : ∀ β ∈ K, β ⊆ VB → ∀ i : ℤ, i < D - (β.card : ℤ) →
      Subsingleton (homology (induced (link K β) (Finset.univ \ VB)) i)) :
    ∀ i : ℤ, i < D → Subsingleton (homology (F6.stage K VB 0) i) := by
  intro i hi
  have hb : i < D - ((∅ : Finset V).card : ℤ) := by
    rw [Finset.card_empty, Nat.cast_zero, sub_zero]
    exact hi
  have h0 := h ∅ hK.1 (Finset.empty_subset VB) i hb
  rw [CplxGlue.link_empty, CplxGlue.induced_univ_sdiff] at h0
  rw [F6.stage_zero]
  exact h0

theorem rel_succ_vanish [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) (VB : Finset V) (D : ℤ)
    (h : ∀ β ∈ K, β ⊆ VB → ∀ i : ℤ, i < D - (β.card : ℤ) →
      Subsingleton (homology (induced (link K β) (Finset.univ \ VB)) i)) (p : ℕ) :
    ∀ i : ℤ, i < D →
      Subsingleton (F6.relHomology (F6.stage K VB (p + 1)) (F6.stage K VB p) i) := by
  intro i hi
  have hrel := CplxGlue.rel_stage_subsingleton K VB hK (p + 1) (Nat.succ_le_succ (Nat.zero_le p)) i
    (fun τ hτ => by
      simp only [F6.capFaces, Finset.mem_filter] at hτ
      obtain ⟨hτK, hτVB, hτc⟩ := hτ
      rw [CplxGlue.capLink_eq_induced]
      apply h τ hτK hτVB
      rw [hτc]
      push_cast
      omega)
  rw [Nat.add_sub_cancel] at hrel
  exact hrel

/-- `H~_i(K_{≤p}) = 0` for every stage `p` and every `i < D` (induction on
`p`). -/
theorem stage_vanish [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) (VB : Finset V) (D : ℤ)
    (h : ∀ β ∈ K, β ⊆ VB → ∀ i : ℤ, i < D - (β.card : ℤ) →
      Subsingleton (homology (induced (link K β) (Finset.univ \ VB)) i)) :
    ∀ p : ℕ, ∀ i : ℤ, i < D → Subsingleton (homology (F6.stage K VB p) i) := by
  intro p
  induction p with
  | zero => exact stage_zero_vanish K hK VB D h
  | succ p ih =>
    intro i hi
    exact CplxGlue.homology_subsingleton_of_rel (F6.stage K VB p) (F6.stage K VB (p + 1))
      (F6.stage_isComplex K VB p hK) (F6.stage_isComplex K VB (p + 1) hK)
      (F6.stage_subset_succ K VB p) i (ih i hi) (rel_succ_vanish K hK VB D h p i hi)

/-- vanishing of `H~_i((lk_K β)[univ \ VB])` for `i < D - |β|` at every
face `β ⊆ VB` (the empty face included) gives `H~_i(K) = 0` for `i < D`. -/
theorem crossFilt [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) (VB : Finset V) (D : ℤ)
    (h : ∀ β ∈ K, β ⊆ VB → ∀ i : ℤ, i < D - (β.card : ℤ) →
      Subsingleton (homology (induced (link K β) (Finset.univ \ VB)) i)) :
    ∀ i : ℤ, i < D → Subsingleton (homology K i) := by
  intro i hi
  have htop := stage_vanish K hK VB D h VB.card i hi
  rw [F6.stage_of_card_le K VB VB.card le_rfl] at htop
  exact htop

end Filt

end F31
