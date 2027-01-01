/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.Main
public import Library.Base018.MainOpt
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT486

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 1. The named Props -/

/-- **LowCM**: every member of `A_v0` of index rank below `|B_Q|` is Cohen-Macaulay over `ℤ` (the VLess hypothesis
`∀ j, r j < n → IsCM (X j)` at `n = |B_Q|`). -/
def LowCM (Q : CoxFactor) : Prop :=
  ∀ j : AIdx, Ar j < Fintype.card Q.B → IsCM (AX j)

/-- **PieceLV_pure** (untwisted pure pieces): for every factor `Q` and every `u ∈ Q`, a join-irreducible
`O_u(CPF(Q))` has lower vanishing (given `LowCM Q`). -/
def PieceLV_pure : Prop :=
  ∀ (Q : CoxFactor) (u : Q.G), LowCM Q →
    JoinIrreducible (piece Q none u 1) → LowerVanishing (piece Q none u 1)

/-- **PieceLV_twist** (twisted pure pieces): for every factor `Q`, every `u ∈ Q` and every colour-preserving diagram
involution `δ ≠ 1` of `Q`, a join-irreducible `O_{u δ}(CPF(Q))` has lower vanishing (given `LowCM Q`). -/
def PieceLV_twist : Prop :=
  ∀ (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 → LowCM Q →
    JoinIrreducible (piece Q none u δ) → LowerVanishing (piece Q none u δ)

/-- **PieceLV_refl** (reflection pieces): for every factor `Q`, `F ∈ {S, SR}`, every `u ∈ Q` and every
colour-preserving diagram involution `δ` of `Q` (`δ = 1` allowed), a join-irreducible `O_{F u δ}(CPF(Q))` has lower
vanishing (given `LowCM Q`). -/
def PieceLV_refl : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → LowCM Q →
    JoinIrreducible (piece Q (some F) u δ) → LowerVanishing (piece Q (some F) u δ)

/-! ## 2. The glue lemmas -/

/-- the complex `{∅}` has lower vanishing (`dim {∅} = -1`; no faces below dimension `-1`). -/
theorem lowerVanishing_empty {V : Type*} [LinearOrder V] : LowerVanishing ({∅} : Finset (Finset V)) := by
  intro i hi
  have hd : dim ({∅} : Finset (Finset V)) = -1 := by simp [dim]
  rw [hd] at hi
  haveI : IsEmpty (faces ({∅} : Finset (Finset V)) i) := ⟨fun ⟨s, hs⟩ => by
    rw [faces, Finset.mem_filter, Finset.mem_singleton] at hs
    obtain ⟨rfl, h⟩ := hs
    simp at h
    omega⟩
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  apply Subtype.ext
  funext x
  exact isEmptyElim x

/-- join-irreducibility transfers along a simplicial isomorphism. -/
theorem joinIrreducible_of_simpIso {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V))
    (Y : Finset (Finset V')) (hX : JoinIrreducible X) (h : SimpIso X Y) : JoinIrreducible Y := by
  refine ⟨(Glue.simpIso_isComplex X Y h).1 hX.1, ?_⟩
  intro W W' _ _ _ _ Y' Z hY hZ hY0 hZ0 hiso
  exact hX.2 W W' Y' Z hY hZ hY0 hZ0 (Glue.simpIso_trans _ _ _ h hiso)

/-- one factor's rank is at most the rank of the presentation. -/
theorem card_le_rankP {B W : Type} [Group W] (pres : ParaPres B W) (j : Fin pres.r) :
    Fintype.card (pres.Q j).B ≤ rankP pres := by
  unfold rankP
  exact Finset.single_le_sum (f := fun j => Fintype.card (pres.Q j).B) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

/-- the VLess hypothesis at `n` gives `LowCM Q` for every factor of rank `≤ n`. -/
theorem lowCM_of_le (n : ℕ) (hCM : ∀ j : AIdx, Ar j < n → IsCM (AX j)) (Q : CoxFactor)
    (hQ : Fintype.card Q.B ≤ n) : LowCM Q := by
  intro j hj
  exact hCM j (lt_of_lt_of_le hj hQ)

/-! ## 3. The reduction -/

/-- the three piece Props give (V<) on `A_v0` with index rank `rank P`.  Named hypotheses:
`hP`, `hT`, `hR` (the three Props). -/
theorem vLess_of_pieceLV (hP : PieceLV_pure) (hT : PieceLV_twist) (hR : PieceLV_refl) : VLess AV AX Ar := by
  intro n hCM i hi hJI
  obtain ⟨_, hTs, π, _, g2, hA0, _, hA2, _, hA3⟩ := i.idx.adm
  rcases joinIrreducible_member i π g2 hA0 hA2 hJI with h0 | ⟨j, hIso, hJIj⟩
  · rw [h0]
    exact lowerVanishing_empty
  · have hle : Fintype.card (i.idx.pres.Q j).B ≤ n := by
      have := card_le_rankP i.idx.pres j
      simp only [Ar] at hi
      omega
    have hlow : LowCM (i.idx.pres.Q j) := lowCM_of_le n hCM _ hle
    refine (Glue.simpIso_lowerVanishing _ _ hIso).2 ?_
    by_cases hj : π j = j
    · obtain ⟨F, u, δ, _, hcol, hinv, _, _, hTj⟩ := hA3 j hj
      have hI := (orbPart_fixed i.idx.pres i.idx.T π j hj F u δ hTj).1
      have hJIp := joinIrreducible_of_simpIso _ _ hJIj hI
      refine (Glue.simpIso_lowerVanishing _ _ hI).2 ?_
      cases F with
      | none =>
        by_cases hδ : δ = 1
        · subst hδ
          exact hP _ u hlow hJIp
        · exact hT _ u δ hcol hinv hδ hlow hJIp
      | some F => exact hR _ F u δ hcol hinv hlow hJIp
    · have hI := (orbPart_swapped i.idx.pres i.idx.T π g2 hTs hA0 hA2 j hj).1
      exact (Glue.simpIso_lowerVanishing _ _ hI).2
        (hP _ _ hlow (joinIrreducible_of_simpIso _ _ hJIj hI))

/--  Named
hypotheses: `hP`, `hT`, `hR`. -/
theorem mainTheorem_of_pieceLV (hP : PieceLV_pure) (hT : PieceLV_twist) (hR : PieceLV_refl) : MainTheorem := by
  exact F67.mainTheorem_of_vLess (vLess_of_pieceLV hP hT hR)

/-! ## 4. Plant -/

/-- the void complex `∅` is
simplicially isomorphic to itself and is not a complex, so not join-irreducible. -/
theorem plant_G2_noJI : ¬ ∀ (X Y : Finset (Finset (Fin 1))), SimpIso X Y → JoinIrreducible Y := by
  intro h
  have hs : SimpIso (∅ : Finset (Finset (Fin 1))) (∅ : Finset (Finset (Fin 1))) := by
    refine ⟨Equiv.refl _, ?_, ?_, ?_⟩ <;> simp
  have h0 := (h ∅ ∅ hs).1.1
  simp at h0

end HXT486
