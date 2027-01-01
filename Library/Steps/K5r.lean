/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0b
public import Library.Steps.G3w
public import Library.Steps.F4b
public import Library.Steps.K1
public import Library.Steps.K3p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace K5

open F26

/--
the face `[S, g]` is stable under `F ∘ w`: `F S = S`, `w g λ_b = -g λ_{F b}` for the labels `b ∈ S` that are not fixed
negative simple labels (`b ∉ {-α_j :
The faces of `K(F, w)` are the pairs `[S, g]` with this condition. -/
def IsStable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (w g : W) (S : Finset (B →₀ ℝ)) : Prop :=
  E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) ∧
    (∀ b ∈ S, (∀ j : B, χ.colour j = e → b ≠ -simpleRoot j) →
      CoxeterSystem.geometricRepresentation cs w
          (CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b)) =
        -CoxeterSystem.geometricRepresentation cs g
          (E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b))) ∧
    (∀ j : B, χ.colour j = e → -simpleRoot j ∈ S →
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)) =
        CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j))

/-- a label set `S` is *free* if it holds no fixed negative simple label `-α_j`, `j ∈ J` (`J` = the
colour class `e` of `χ`). -/
def IsFree {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Prop :=
  ∀ j : B, χ.colour j = e → -simpleRoot j ∉ S

def InAq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w gq : W) (k : B) : Prop :=
  χ.colour k = e ∧
    CoxeterSystem.geometricRepresentation cs (R0B.conj w gq) (TWM.fundW M k) = TWM.fundW M k

/-- The labels `-α_k`, `k ∈ A` (`A` a finite set of nodes): the set `A'` of fixed negative simple labels. -/
noncomputable def negLab {B : Type} (A : Finset B) : Finset (B →₀ ℝ) :=
  by classical exact A.image (fun k => -simpleRoot k)

/-- `W` irreducible of rank
`n ≥ 1`, `J` = the colour class `e`, `w ∈ W`, `p ∈ Fix(w)` off the hyperplanes of the roots not orthogonal to `Fix(w)`,
`Q = W p`; (α_k, q) < 0}`. -/
def UNIT_K5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    ∀ h : W, CoxeterSystem.geometricRepresentation cs h q = q →
    -- T a free face of U_q, of the form [T, g_q h]
    ∀ T : Finset (B →₀ ℝ), T ∈ F16.gammaC (Glue.toF16 χ) → IsStable χ e w (gq * h) T → IsFree χ e T →
    -- A' ⊆ A_q, and A_q itself as a finite set
    ∀ A' Aq : Finset B, (∀ k ∈ A', InAq cs χ e w gq k) → (∀ k : B, k ∈ Aq ↔ InAq cs χ e w gq k) →
    -- A' ∪ T new at q  ↔  R_q ⊆ A' and A_q ∪ T new at q
    ((∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e (negLab A' ∪ T)) ↔
      ((∀ k : B, InAq cs χ e w gq k → E1.formP M (simpleRoot k) q < 0 → k ∈ A') ∧
        ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e (negLab Aq ∪ T)))

end K5

namespace K5PAux

open F26

section Aux

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem simpleRoot_eq_single (i : B) : (simpleRoot i : B →₀ ℝ) = Finsupp.single i (1 : ℝ) := rfl

theorem mem_negLab (A : Finset B) (b : B →₀ ℝ) : b ∈ K5.negLab A ↔ ∃ k ∈ A, -simpleRoot k = b := by
  unfold K5.negLab
  convert (Finset.mem_image (f := fun k : B => -simpleRoot k) (s := A) (b := b)) using 2
  all_goals congr!

theorem negLab_mono {A A' : Finset B} (h : A ⊆ A') : K5.negLab A ⊆ K5.negLab A' := by
  intro b hb
  obtain ⟨k, hk, rfl⟩ := (mem_negLab A b).1 hb
  exact (mem_negLab A' _).2 ⟨k, h hk, rfl⟩

theorem formP_zero_left (q : B →₀ ℝ) : E1.formP M 0 q = 0 := by
  unfold E1.formP
  simp

theorem formP_add_left (x y q : B →₀ ℝ) : E1.formP M (x + y) q = E1.formP M x q + E1.formP M y q := by
  unfold E1.formP
  simp [map_add, LinearMap.add_apply]
  ring

theorem formP_smul_left (c : ℝ) (x q : B →₀ ℝ) : E1.formP M (c • x) q = c * E1.formP M x q := by
  unfold E1.formP
  simp [map_smul, LinearMap.smul_apply]
  ring

theorem pair_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b y : B →₀ ℝ)
    (h : ∀ i, b i * y i = 0) : E1.formP M y (E1.lamP (Glue.toF16 χ) e b) = 0 := by
  rw [HXE1Aux.fsymm, HXE1Aux.lamPair]
  apply Finset.sum_eq_zero
  intro i _
  rw [h i]
  simp

/-- `(α_k, λ_b) = 0` when `b_k = 0`. -/
theorem pair_simple_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (k : B)
    (hb : b k = 0) : E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e b) = 0 := by
  classical
  apply pair_zero
  intro i
  rw [simpleRoot_eq_single, Finsupp.single_apply]
  by_cases hik : k = i
  · subst hik; rw [hb]; ring
  · rw [if_neg hik]; ring

/-- `(y, λ_{-α_j}) = 0` when `y_j = 0`. -/
theorem pair_negsimple_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (j : B)
    (hy : y j = 0) : E1.formP M y (E1.lamP (Glue.toF16 χ) e (-simpleRoot j)) = 0 := by
  classical
  apply pair_zero
  intro i
  rw [Finsupp.neg_apply, simpleRoot_eq_single, Finsupp.single_apply]
  by_cases hji : j = i
  · subst hji; rw [hy]; ring
  · rw [if_neg hji]; ring

/-- `Φ_S ⊇ Φ_{S'}` for `S ⊆ S'`. -/
theorem PhiS_anti {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) {S S' : Finset (B →₀ ℝ)}
    (h : S ⊆ S') {γ : B →₀ ℝ} (hγ : γ ∈ G3.PhiS χ e S') : γ ∈ G3.PhiS χ e S :=
  ⟨hγ.1, fun b hb => hγ.2 b (h hb)⟩

end Aux

end K5PAux

namespace K5P

open F26

/-- Piece Fwd (forward direction, first part): if `b_k = 0` for every label `b ∈ T` and `k ∉ A'`, then
`α_k ∈ Φ_{A' ∪ T}` (`A' ∪ T` = `negLab A' ∪ T`). -/
def PieceFwd : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (A' : Finset B) (k : B),
    (∀ b ∈ T, b k = 0) → k ∉ A' → simpleRoot k ∈ G3.PhiS χ e (K5.negLab A' ∪ T)

/-- Piece Simple (the chamber step of "if N(q) meets Φ_S, it contains an element x of Π_S"), for every finite
Coxeter system, every label set `S` and every `q`; -/
def PieceSimple : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (q γ : B →₀ ℝ),
    γ ∈ R0.NQ cs q → γ ∈ G3.PhiS χ e S → ∃ x ∈ F4B.PiS (Glue.toF16 χ) e S, E1.formP M x q < 0

/-- Piece Step (the backward direction, second part): -/
def PieceStep : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (T : Finset (B →₀ ℝ)) (A0 : Finset B) (k : B) (hk : k ∉ A0),
    K5.negLab A0 ∪ T ∈ F16.gammaC (Glue.toF16 χ) → (∀ b ∈ T, b k = 0) →
    0 ≤ E1.formP M (simpleRoot k) q →
    (∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e (K5.negLab (Finset.cons k A0 hk) ∪ T)) →
    (∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e (K5.negLab A0 ∪ T))

/-- The assembly: -/
theorem unit_of_pieces (hK3 : K3.UNIT_K3) (hF : PieceFwd) (hS : PieceStep) : K5.UNIT_K5 := by
  intro B W _ M _ _ cs hirr hcard χ e w p hp hgen q hq gq hgq h hh T hT hst hfree A' Aq hA' hAq
  have hK := hK3 B W M cs hirr hcard χ e w p hp hgen q hq gq hgq h hh

  have hz : ∀ k : B, K5.InAq cs χ e w gq k → ∀ b ∈ T, b k = 0 :=
    fun k hk => hK.1 T hT hst hfree k hk

  have hface : ∀ A : Finset B, (∀ k ∈ A, K5.InAq cs χ e w gq k) →
      K5.negLab A ∪ T ∈ F16.gammaC (Glue.toF16 χ) := by
    intro A hA
    refine ((hK.2.1 (K5.negLab A ∪ T)).2 ⟨K5.negLab A, T, ?_, hT, hst, hfree, rfl⟩).1
    intro a ha
    obtain ⟨k, hk, rfl⟩ := (K5PAux.mem_negLab A a).1 ha
    exact ⟨k, hA k hk, rfl⟩
  have hA'Aq : A' ⊆ Aq := fun k hk => (hAq k).2 (hA' k hk)
  constructor
  · intro hnew
    refine ⟨?_, ?_⟩
    · intro k hk hneg
      by_contra hkA
      have h1 := hF B W M cs χ e T A' k (hz k hk) hkA
      exact hnew (simpleRoot k) ⟨F26.Glue.simpleRoot_mem_positiveRoots cs k, hneg⟩ h1
    · intro γ hγ hγS
      exact hnew γ hγ (K5PAux.PhiS_anti χ e (Finset.union_subset_union (K5PAux.negLab_mono hA'Aq) le_rfl) hγS)
  · rintro ⟨hR, hnewAq⟩
    -- remove the elements of A_q \ A' one by one
    have key : ∀ n : ℕ, ∀ A : Finset B, A.card = A'.card + n → A' ⊆ A → (∀ k ∈ A, K5.InAq cs χ e w gq k) →
        (∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e (K5.negLab A ∪ T)) →
        (∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e (K5.negLab A' ∪ T)) := by
      intro n
      induction n with
      | zero =>
        intro A hc hsub _ hnA
        have : A' = A := Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [this]
        exact hnA
      | succ n ih =>
        intro A hc hsub hA hnA
        obtain ⟨k, hkA, hkA'⟩ : ∃ k ∈ A, k ∉ A' := by
          by_contra hno
          push_neg at hno
          have := Finset.card_le_card (show A ⊆ A' from hno)
          omega
        obtain ⟨A0, hk0, rfl⟩ : ∃ (A0 : Finset B) (hk0 : k ∉ A0), A = Finset.cons k A0 hk0 := by
          classical
          exact ⟨A.erase k, Finset.notMem_erase k A, by rw [Finset.cons_eq_insert, Finset.insert_erase hkA]⟩
        have hA0 : ∀ j ∈ A0, K5.InAq cs χ e w gq j := fun j hj => hA j (Finset.mem_cons_of_mem hj)
        have hkq : 0 ≤ E1.formP M (simpleRoot k) q := by
          by_contra hlt
          exact hkA' (hR k (hA k hkA) (not_le.1 hlt))
        have hstep := hS B W M cs χ e q T A0 k hk0 (hface A0 hA0) (hz k (hA k hkA)) hkq hnA
        refine ih A0 ?_ ?_ hA0 hstep
        · rw [Finset.card_cons] at hc; omega
        · intro j hj
          rcases Finset.mem_cons.1 (hsub hj) with h1 | h1
          · exact absurd (h1 ▸ hj) hkA'
          · exact h1
    exact key (Aq.card - A'.card) Aq (by have := Finset.card_le_card hA'Aq; omega) hA'Aq
      (fun k hk => (hAq k).1 hk) hnewAq

end K5P

namespace K5P

open F26

theorem pieceFwd_proof : PieceFwd := by
  intro B W _ M _ _ cs χ e T A' k hT hk
  refine ⟨(F26.Glue.simpleRoot_mem_positiveRoots cs k).1, fun b hb => ?_⟩
  rcases Finset.mem_union.1 hb with hb | hb
  · obtain ⟨j, hj, rfl⟩ := (K5PAux.mem_negLab A' b).1 hb
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    have hs : (simpleRoot k : B →₀ ℝ) j = 0 := by
      classical
      rw [K5PAux.simpleRoot_eq_single, Finsupp.single_apply, if_neg (Ne.symm hjk)]
    exact K5PAux.pair_negsimple_zero χ e _ j hs
  · exact K5PAux.pair_simple_zero χ e b k (hT b hb)

end K5P

namespace K5P

open F26

theorem pieceSimple_proof : PieceSimple := by
  intro B W _ M _ _ cs χ e S q γ hγN hγS
  classical
  have hmem := fun {x : B →₀ ℝ} => HXF4BAux.mem_PosF (cs := cs) (Glue.toF16 χ) e S (γ := x)
  have hγP : γ ∈ HXF4BAux.PosF (Glue.toF16 χ) e S := hmem.2 ⟨hγS, hγN.1⟩
  have hPnn : ∀ x ∈ HXF4BAux.PosF (Glue.toF16 χ) e S, HXF4BAux.Nn x ∧ x ≠ 0 := fun x hx =>
    ⟨fun k => (hmem.1 hx).2.2 k, F16.Glue.root_ne_zero cs (hmem.1 hx).1.1⟩
  have hnorm : ∀ x ∈ HXF4BAux.PosF (Glue.toF16 χ) e S, HXF4BAux.Gf M x x = 2 :=
    fun x hx => HXF4BAux.root_norm cs (hmem.1 hx).1.1
  have hnp : ∀ β ∈ HXF4BAux.PosF (Glue.toF16 χ) e S, ∀ γ' ∈ HXF4BAux.PosF (Glue.toF16 χ) e S,
      ∀ t : ℝ, 0 < t → β = t • γ' → β = γ' := by
    intro β hβ γ' hγ' t ht h
    have h1 := hnorm β hβ
    have h2 := hnorm γ' hγ'
    rw [h] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [h2] at h1
    have ht1 : t = 1 := by nlinarith
    rw [h, ht1, one_smul]
  have hspan := HXF4BAux.gen _ (HXF4BAux.PosF (Glue.toF16 χ) e S) rfl hPnn hnp γ hγP
  by_contra hno
  push_neg at hno
  have hall : ∀ x ∈ ((HXF4BAux.PosF (Glue.toF16 χ) e S).filter (fun δ => δ ∉ Submodule.span NNReal
      (((HXF4BAux.PosF (Glue.toF16 χ) e S).erase δ : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))) : Set (B →₀ ℝ)),
      0 ≤ E1.formP M x q := by
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    exact hno x ((HXF4BAux.PiS_iff (Glue.toF16 χ) e S).2 ⟨hx'.1, hx'.2⟩)
  have hcone : ∀ y ∈ Submodule.span NNReal (((HXF4BAux.PosF (Glue.toF16 χ) e S).filter (fun δ => δ ∉ Submodule.span NNReal
      (((HXF4BAux.PosF (Glue.toF16 χ) e S).erase δ : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))) : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)),
      0 ≤ E1.formP M y q := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x h => exact hall x h
    | zero => rw [K5PAux.formP_zero_left]
    | add x y _ _ hx hy => rw [K5PAux.formP_add_left]; linarith
    | smul a x _ hx =>
      rw [NNReal.smul_def, K5PAux.formP_smul_left]; exact mul_nonneg (NNReal.coe_nonneg a) hx
  have hnn := hcone γ hspan
  linarith [hγN.2]

end K5P

namespace K5P

open F26

theorem step_of (hF : PieceFwd) (hSi : PieceSimple) : PieceStep := by
  intro B W _ M _ _ cs χ e q T A0 k hk0 hface hzT hkq hnew γ hγN hγS
  obtain ⟨x, hxPi, hxq⟩ := hSi B W M cs χ e (K5.negLab A0 ∪ T) q γ hγN hγS
  have hak : simpleRoot k ∈ G3.PhiS χ e (K5.negLab A0 ∪ T) := hF B W M cs χ e T A0 k hzT hk0
  have hF4 := F4B.unitProof_F4B B W M cs (Glue.toF16 χ) e (K5.negLab A0 ∪ T) hface k hak
  have hxne : x ≠ simpleRoot k := by
    rintro rfl
    linarith
  have hxk : x k = 0 := hF4.2 x hxPi hxne
  apply hnew x ⟨hxPi.2.1, hxq⟩
  refine ⟨hxPi.1.1, fun b hb => ?_⟩
  rcases Finset.mem_union.1 hb with hb | hb
  · obtain ⟨j, hj, rfl⟩ := (K5PAux.mem_negLab _ b).1 hb
    rcases Finset.mem_cons.1 hj with rfl | hj
    · exact K5PAux.pair_negsimple_zero χ e x _ hxk
    · exact hxPi.1.2 _ (Finset.mem_union_left _ ((K5PAux.mem_negLab A0 _).2 ⟨j, hj, rfl⟩))
  · exact hxPi.1.2 b (Finset.mem_union_right _ hb)

theorem pieceStep_proof : PieceStep := step_of pieceFwd_proof pieceSimple_proof

theorem unit_of_K3 (hK3 : K3.UNIT_K3) : K5.UNIT_K5 :=
  unit_of_pieces hK3 pieceFwd_proof pieceStep_proof

end K5P

theorem K5.IsStable_bridge : @K5.IsStable = @K1.IsStable := rfl
