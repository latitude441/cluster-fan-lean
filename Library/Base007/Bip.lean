/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.Defs
public import Library.Base007.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7.Bip

variable {V : Type*}

/-- `σ` is injective and preserves `M`. -/
noncomputable def coxeterGraphAut {B : Type*} (M : CoxeterMatrix B) (σ : B → B) (hσ : Function.Involutive σ)
    (hM : ∀ i j, M (σ i) (σ j) = M i j) : coxeterGraph M ≃g coxeterGraph M :=
  ⟨Function.Involutive.toPerm σ hσ, by
    intro a b
    show (coxeterGraph M).Adj (σ a) (σ b) ↔ (coxeterGraph M).Adj a b
    rw [F7.Bridge.coxeterGraph_adj_iff, F7.Bridge.coxeterGraph_adj_iff, hσ.injective.ne_iff, hM a b]⟩

/-- the automorphism `coxeterGraphAut M σ hσ hM` acts as `σ`. -/
theorem coxeterGraphAut_apply {B : Type*} (M : CoxeterMatrix B) (σ : B → B) (hσ : Function.Involutive σ)
    (hM : ∀ i j, M (σ i) (σ j) = M i j) (i : B) : coxeterGraphAut M σ hσ hM i = σ i :=
  rfl

/-- across an edge `u ~ v`, "`φ` keeps the colour" has the same truth value at `u` and at `v`
(`c` is proper and `φ` maps the edge to an edge). -/
theorem keep_iff_of_adj (G : SimpleGraph V) (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (φ : G ≃g G) {u v : V} (h : G.Adj u v) : c (φ u) = c u ↔ c (φ v) = c v := by
  have h1 := hc u v h
  have h2 := hc (φ u) (φ v) (φ.map_adj_iff.mpr h)
  revert h1 h2
  generalize c u = a
  generalize c v = b
  generalize c (φ u) = x
  generalize c (φ v) = y
  cases a <;> cases b <;> cases x <;> cases y <;> simp

/-- the same along a walk, hence between any two vertices joined by a walk. -/
theorem keep_iff_of_reachable (G : SimpleGraph V) (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (φ : G ≃g G) {u v : V} (h : G.Reachable u v) : c (φ u) = c u ↔ c (φ v) = c v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (keep_iff_of_adj G c hc φ hadj).trans ih

theorem bip_preserve_or_swap' (G : SimpleGraph V) (hG : G.Connected) (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (φ : G ≃g G) :
    (∀ v, c (φ v) = c v) ∨ (∀ v, c (φ v) ≠ c v) := by
  obtain ⟨v₀⟩ := hG.nonempty
  by_cases h0 : c (φ v₀) = c v₀
  · exact Or.inl fun v => (keep_iff_of_reachable G c hc φ (hG.preconnected v₀ v)).mp h0
  · exact Or.inr fun v hv => h0 ((keep_iff_of_reachable G c hc φ (hG.preconnected v₀ v)).mpr hv)

theorem bip_swap_ne' (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G) (hswap : ∀ v, c (φ v) ≠ c v) :
    ∀ v, φ v ≠ v := by
  intro v hv
  exact hswap v (congrArg c hv)

theorem bip_swap_card_even' [Fintype V] (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G)
    (hinv : ∀ v, φ (φ v) = v) (hswap : ∀ v, c (φ v) ≠ c v) :
    Even (Fintype.card V) := by
  classical
  have hXY : (Finset.univ.filter fun v => c v = true).card
      = (Finset.univ.filter fun v => ¬ c v = true).card := by
    apply Finset.card_nbij' (fun v => φ v) (fun v => φ v)
    · intro v hv
      have hv' : c v = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hs := hswap v
      rw [hv'] at hs
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · intro v hv
      have hv' : ¬ c v = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hs := hswap v
      rw [Bool.not_eq_true] at hv'
      rw [hv', ne_eq, Bool.not_eq_false] at hs
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · intro v _
      exact hinv v
    · intro v _
      exact hinv v
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun v => c v = true)
  rw [Finset.card_univ] at hsum
  exact ⟨(Finset.univ.filter fun v => c v = true).card, by omega⟩

theorem bip_coxeterGraph' {B : Type*} [Fintype B] (M : CoxeterMatrix B)
    (hconn : (coxeterGraph M).Connected) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (σ : B → B) (hσ : Function.Involutive σ)
    (hM : ∀ i j, M (σ i) (σ j) = M i j) :
    ((∀ i, c (σ i) = c i) ∨ (∀ i, c (σ i) ≠ c i)) ∧
      ((∀ i, c (σ i) ≠ c i) → (∀ i, σ i ≠ i) ∧ Even (Fintype.card B)) := by
  have hcp : ∀ u v, (coxeterGraph M).Adj u v → c u ≠ c v := by
    intro u v huv hcuv
    rw [F7.Bridge.coxeterGraph_adj_iff] at huv
    exact huv.2 (hc u v huv.1 hcuv)
  have hφ := coxeterGraphAut_apply M σ hσ hM
  refine ⟨?_, ?_⟩
  · have h := bip_preserve_or_swap' (coxeterGraph M) hconn c hcp (coxeterGraphAut M σ hσ hM)
    simp only [hφ] at h
    exact h
  · intro hswap
    have hswap' : ∀ v, c (coxeterGraphAut M σ hσ hM v) ≠ c v := fun v => by
      rw [hφ]
      exact hswap v
    refine ⟨fun i => ?_, ?_⟩
    · have h := bip_swap_ne' (coxeterGraph M) c (coxeterGraphAut M σ hσ hM) hswap' i
      rw [hφ] at h
      exact h
    · exact bip_swap_card_even' (coxeterGraph M) c (coxeterGraphAut M σ hσ hM)
        (fun v => by rw [hφ, hφ]; exact hσ v) hswap'

end F7.Bip
