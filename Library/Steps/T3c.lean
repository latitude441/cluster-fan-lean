/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D2
public import Library.Steps.R7
public import Library.Steps.D3
public import Library.Steps.R6
public import Library.Steps.C2
public import Library.StepsL3s.Basept

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace T3

open F26

/-- a face of the block: -/
def IsBlockFace {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p : Finset (B →₀ ℝ) × W) : Prop :=
  R0.IsFree χ e p.1 ∧ p.2 ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u p.2 p.1

/-- the face `[S, g]` is contained in the face `[S', g']`: -/
def FaceLE {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (p p' : Finset (B →₀ ℝ) × W) : Prop :=
  p.1 ⊆ p'.1 ∧ ∀ b ∈ p.1, CoxeterSystem.geometricRepresentation cs p.2 (E1.lamP (Glue.toF16 χ) e b) =
    CoxeterSystem.geometricRepresentation cs p'.2 (E1.lamP (Glue.toF16 χ) e b)

/-- there are `t` faces `F_i = [S_i, g_i]` of the block (`Fs i`, `i : the face `[S, g_i]`): `S` is new and
`[S, g_i]` is contained in no `F_k` with `k < i` if and only if `τ_i ⊆ S` (as sets of atoms). -/
def UNIT_T3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∃ (t : ℕ) (Fs : Fin t → Finset (B →₀ ℝ) × W) (τ : Fin t → Finset (Finset (B →₀ ℝ))),
      -- the F_i: new faces of the block, each with r_J(u) atoms
      (∀ i, IsBlockFace χ e q u (Fs i) ∧ R7.IsNew χ e q (Fs i).1 ∧
        ((R3.atoms χ e (Fs i).1).card : ℚ) = D2.rK χ e Set.univ u) ∧
      -- tau_i: a set of atoms of F_i
      (∀ i, τ i ⊆ R3.atoms χ e (Fs i).1) ∧
      -- every new face is contained in some F_i
      (∀ p : Finset (B →₀ ℝ) × W, IsBlockFace χ e q u p → R7.IsNew χ e q p.1 → ∃ i, FaceLE χ e p (Fs i)) ∧
      -- the subsets S of F_i: new and in no earlier F_k iff tau_i is in S
      (∀ i, ∀ S : Finset (B →₀ ℝ), S ⊆ (Fs i).1 →
        E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) →
        ((R7.IsNew χ e q S ∧ ∀ k : Fin t, k < i → ¬ FaceLE χ e (S, (Fs i).2) (Fs k)) ↔ τ i ⊆ R3.atoms χ e S))

end T3

namespace T3P

open F26

namespace D12

open F26

def UNIT_D12 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    -- the chart cone `C` (the paper's `B`) and its new realised cell
    ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C →
    ∀ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S → R7.IsNew χ e q S →
    g' ∈ R0B.Stab cs q → R0B.IsRealised χ e u g' S →
    (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) →
    -- the chamber `D` of `L` with `C ⊆ D`
    ∀ D : Set (B →₀ ℝ), D3.IsLChamber cs q u D → C ⊆ D →
    ((D3.chartRays χ e q u D).ncard : ℚ) = D2.rK χ e Set.univ u

end D12

section Facts

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- Facts 1, 3 (iii) (second sentence) and 5 (covering): every new face `p = [S, g]` of the block lies in a listed facet
`F_k` over its own chamber `D(S) = κ p` (the facet `F_S` of Lemma 12.2 over `D(S)`, which is listed by fact 1). -/
def Fact1 (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) {t : ℕ} (Fs : Fin t → Finset (B →₀ ℝ) × W)
    (Dl : Fin t → Set (B →₀ ℝ)) (κ : Finset (B →₀ ℝ) × W → Set (B →₀ ℝ)) : Prop :=
  ∀ p : Finset (B →₀ ℝ) × W, T3.IsBlockFace χ e q u p → R7.IsNew χ e q p.1 →
    ∃ k, Dl k = κ p ∧ T3.FaceLE χ e p (Fs k)

/-- Fact 2 (the list): every `F_i` is a new face of the block, `τ_i` is a set of atoms of `F_i`, and the chambers come in
the order of the number of separating hyperplanes. -/
def Fact2 (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) {t : ℕ} (Fs : Fin t → Finset (B →₀ ℝ) × W)
    (τ : Fin t → Finset (Finset (B →₀ ℝ))) (Dl : Fin t → Set (B →₀ ℝ)) (sepN : Set (B →₀ ℝ) → ℕ) : Prop :=
  (∀ i, T3.IsBlockFace χ e q u (Fs i) ∧ R7.IsNew χ e q (Fs i).1 ∧ τ i ⊆ R3.atoms χ e (Fs i).1) ∧
    ∀ i k, i ≤ k → sepN (Dl i) ≤ sepN (Dl k)

/-- Fact 3 (iii) (first sentence): if a facet listed over `D'` contains a new face `p`, then `D' = D(S)` or `D'` comes after
`D(S)` (Lemma 13.1: more separating hyperplanes). -/
def Fact3 (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) {t : ℕ} (Fs : Fin t → Finset (B →₀ ℝ) × W)
    (Dl : Fin t → Set (B →₀ ℝ)) (κ : Finset (B →₀ ℝ) × W → Set (B →₀ ℝ)) (sepN : Set (B →₀ ℝ) → ℕ) : Prop :=
  ∀ (p : Finset (B →₀ ℝ) × W) (k : Fin t), T3.IsBlockFace χ e q u p → R7.IsNew χ e q p.1 →
    T3.FaceLE χ e p (Fs k) → κ p = Dl k ∨ sepN (κ p) < sepN (Dl k)

/-- Fact 4 (the claim inside one chamber, from Lemmas 12.3, 12.4, 13.2 (c) and facts 1, 3 (i), (ii)): for `S ⊆ F_i` a union
of atoms, `S` is new, `D(S)` is the chamber `D` of `F_i`, and `[S, g_i]` lies in no earlier facet listed over `D`, if and only
if `τ_i ⊆ S`. -/
def Fact4 (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) {t : ℕ} (Fs : Fin t → Finset (B →₀ ℝ) × W)
    (τ : Fin t → Finset (Finset (B →₀ ℝ))) (Dl : Fin t → Set (B →₀ ℝ)) (κ : Finset (B →₀ ℝ) × W → Set (B →₀ ℝ)) :
    Prop :=
  ∀ i, ∀ S : Finset (B →₀ ℝ), S ⊆ (Fs i).1 →
    E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) →
    ((R7.IsNew χ e q S ∧ κ (S, (Fs i).2) = Dl i ∧
        ∀ k : Fin t, k < i → Dl k = Dl i → ¬ T3.FaceLE χ e (S, (Fs i).2) (Fs k)) ↔ τ i ⊆ R3.atoms χ e S)

/-- Fact 5 (size): a facet listed over `D` has as many atoms as `D` has chart rays (`dim C(D)`), and `D` is a chamber of `L`
that contains the chart cone `B(S)` of a new realised cell (the hypotheses of Theorem 11.12). -/
def Fact5 (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) {t : ℕ} (Fs : Fin t → Finset (B →₀ ℝ) × W)
    (Dl : Fin t → Set (B →₀ ℝ)) : Prop :=
  ∀ i, (R3.atoms χ e (Fs i).1).card = (D3.chartRays χ e q u (Dl i)).ncard ∧ D3.IsLChamber cs q u (Dl i) ∧
    ∃ (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W), R6.IsChartCone χ e q u C ∧ R0.IsFree χ e S ∧
      R7.IsNew χ e q S ∧ g' ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u g' S ∧
      (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) ∧ C ⊆ Dl i

end Facts

/-- The pieces: for every instance of the setting of Section 7 there are data (the paper's list, fact 2) with facts 1-5. -/
def PieceData : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∃ (t : ℕ) (Fs : Fin t → Finset (B →₀ ℝ) × W) (τ : Fin t → Finset (Finset (B →₀ ℝ)))
      (Dl : Fin t → Set (B →₀ ℝ)) (κ : Finset (B →₀ ℝ) × W → Set (B →₀ ℝ)) (sepN : Set (B →₀ ℝ) → ℕ),
      Fact1 χ e q u Fs Dl κ ∧ Fact2 χ e q u Fs τ Dl sepN ∧ Fact3 χ e q u Fs Dl κ sepN ∧ Fact4 χ e q Fs τ Dl κ ∧
        Fact5 χ e q u Fs Dl

/-- A union of atoms `S` of a face `[S', g]` of the block gives the face `[S, g]` of the block (its subsets). -/
theorem blockFace_sub {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p : Finset (B →₀ ℝ) × W) (S : Finset (B →₀ ℝ))
    (hp : T3.IsBlockFace χ e q u p) (hS : S ⊆ p.1)
    (hF : E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ))) :
    T3.IsBlockFace χ e q u (S, p.2) := by
  unfold T3.IsBlockFace R0.IsFree R0B.IsRealised at hp ⊢
  obtain ⟨⟨hg, -, hneg⟩, hstab, hreal⟩ := hp
  refine ⟨⟨?_, hF, fun j hj hm => hneg j hj (hS hm)⟩, hstab, fun b hb => hreal b (hS hb)⟩
  simp only [F16.gammaC, Finset.mem_filter, Finset.mem_powerset] at hg ⊢
  exact ⟨hS.trans hg.1, fun a ha b hb hab => hg.2 a (hS ha) b (hS hb) hab⟩

/-- The combinatorial step 4 and step 5 of the paper: the data with facts 1-5 and Theorem 11.12 give the four clauses of
Theorem 13.3. -/
theorem unit_of_pieces (hD12 : D12.UNIT_D12) (hP : PieceData) : T3.UNIT_T3 := by
  unfold T3.UNIT_T3
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  obtain ⟨t, Fs, τ, Dl, κ, sepN, h1, h2, h3, h4, h5⟩ := hP B W M cs hirr hcard χ e q hq u hu
  unfold Fact1 at h1
  unfold Fact2 at h2
  unfold Fact3 at h3
  unfold Fact4 at h4
  unfold Fact5 at h5
  obtain ⟨h2a, h2b⟩ := h2
  refine ⟨t, Fs, τ, ?_, fun i => (h2a i).2.2, ?_, ?_⟩
  · intro i
    refine ⟨(h2a i).1, (h2a i).2.1, ?_⟩
    obtain ⟨hc, hD, C, S, g', hC, hfree, hnew, hg', hreal, hcell, hCD⟩ := h5 i
    rw [hc]
    exact hD12 B W M cs hirr hcard χ e q hq u hu C hC S g' hfree hnew hg' hreal hcell (Dl i) hD hCD
  · intro p hp hnew
    obtain ⟨k, -, hk⟩ := h1 p hp hnew
    exact ⟨k, hk⟩
  · intro i S hS hF
    have hbf : T3.IsBlockFace χ e q u (S, (Fs i).2) := blockFace_sub χ e q u (Fs i) S (h2a i).1 hS hF
    have hle : T3.FaceLE χ e (S, (Fs i).2) (Fs i) := by
      unfold T3.FaceLE
      exact ⟨hS, fun _ _ => rfl⟩
    constructor
    · rintro ⟨hnew, hno⟩
      by_cases hκ : κ (S, (Fs i).2) = Dl i
      · exact (h4 i S hS hF).1 ⟨hnew, hκ, fun k hk _ => hno k hk⟩
      · exfalso
        have hlt : sepN (κ (S, (Fs i).2)) < sepN (Dl i) := by
          rcases h3 (S, (Fs i).2) i hbf hnew hle with h | h
          · exact absurd h hκ
          · exact h
        obtain ⟨k, hk, hkle⟩ := h1 (S, (Fs i).2) hbf hnew
        by_cases hki : k < i
        · exact hno k hki hkle
        · have := h2b i k (not_lt.mp hki)
          rw [hk] at this
          omega
    · intro hτ
      obtain ⟨hnew, hκ, hno⟩ := (h4 i S hS hF).2 hτ
      refine ⟨hnew, fun k hk hkle => ?_⟩
      rcases h3 (S, (Fs i).2) k hbf hnew hkle with h | h
      · exact hno k hk (h.symm.trans hκ) hkle
      · have := h2b k i (le_of_lt hk)
        rw [hκ] at h
        omega

end T3P

/-! ## Piece "the list" (fact 2): the global list from one list per chamber

Step 2 of the paper lists the chambers `D` in the order of the number of separating hyperplanes (ties in any order) and,
for each `D`, the facets over `D`.  `LocalPieces` gives, for every instance, a finite set `Cs` of chambers, `κ`, `sepN`,
and for each `D ∈ Cs` a list `LF D 0, .., LF D (m D - 1)` with `τ`'s, with facts 1, 3, 4 and 5 stated chamber by chamber.
`pieceData_of_local` builds the one list of `PieceData` by sorting the pairs `(D, j)` by `(sepN D, index of D, j)`. -/

namespace T3P

open F26

/-- An index of the members of a finite set (any injective numbering; used to break ties between chambers). -/
noncomputable def cidx {α : Type} (C : Finset α) (D : α) : ℕ := by
  classical
  exact if h : D ∈ C then ((C.equivFin ⟨D, h⟩ : Fin C.card) : ℕ) else 0

theorem cidx_inj {α : Type} (C : Finset α) {D D' : α} (hD : D ∈ C) (hD' : D' ∈ C)
    (h : cidx C D = cidx C D') : D = D' := by
  classical
  unfold cidx at h
  rw [dif_pos hD, dif_pos hD'] at h
  have h2 := C.equivFin.injective (Fin.ext h)
  exact congrArg Subtype.val h2

/-- The pieces chamber by chamber: facts 1, 2, 3, 4, 5 for the lists over the single chambers. -/
def LocalPieces : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∃ (Cs : Finset (Set (B →₀ ℝ))) (κ : Finset (B →₀ ℝ) × W → Set (B →₀ ℝ)) (sepN : Set (B →₀ ℝ) → ℕ)
      (m : Set (B →₀ ℝ) → ℕ) (LF : Set (B →₀ ℝ) → ℕ → Finset (B →₀ ℝ) × W)
      (Lτ : Set (B →₀ ℝ) → ℕ → Finset (Finset (B →₀ ℝ))),
      -- fact 1 (with 3 (iii) and the covering of 5): a new face lies in a facet over its own chamber, which is listed
      (∀ p : Finset (B →₀ ℝ) × W, T3.IsBlockFace χ e q u p → R7.IsNew χ e q p.1 →
        κ p ∈ Cs ∧ ∃ j, j < m (κ p) ∧ T3.FaceLE χ e p (LF (κ p) j)) ∧
      -- fact 2: the facets over a chamber are new faces of the block, with sets of atoms τ
      (∀ D ∈ Cs, ∀ j, j < m D → T3.IsBlockFace χ e q u (LF D j) ∧ R7.IsNew χ e q (LF D j).1 ∧
        Lτ D j ⊆ R3.atoms χ e (LF D j).1) ∧
      -- fact 3 (iii)
      (∀ p : Finset (B →₀ ℝ) × W, T3.IsBlockFace χ e q u p → R7.IsNew χ e q p.1 →
        ∀ D ∈ Cs, ∀ j, j < m D → T3.FaceLE χ e p (LF D j) → κ p = D ∨ sepN (κ p) < sepN D) ∧
      -- fact 4: the claim inside one chamber
      (∀ D ∈ Cs, ∀ j, j < m D → ∀ S : Finset (B →₀ ℝ), S ⊆ (LF D j).1 →
        E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) →
        ((R7.IsNew χ e q S ∧ κ (S, (LF D j).2) = D ∧
            ∀ j', j' < j → ¬ T3.FaceLE χ e (S, (LF D j).2) (LF D j')) ↔ Lτ D j ⊆ R3.atoms χ e S)) ∧
      -- fact 5: the size, and the hypotheses of Theorem 11.12 for `D`
      (∀ D ∈ Cs, ∀ j, j < m D →
        (R3.atoms χ e (LF D j).1).card = (D3.chartRays χ e q u D).ncard ∧ D3.IsLChamber cs q u D ∧
        ∃ (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W), R6.IsChartCone χ e q u C ∧ R0.IsFree χ e S ∧
          R7.IsNew χ e q S ∧ g' ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u g' S ∧
          (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) ∧ C ⊆ D)

/-- Fact 2, the list: the lists over the single chambers, concatenated in the order of `sepN` (ties by the index of the
chamber), give the data of `PieceData`. -/
theorem pieceData_of_local (hL : LocalPieces) : PieceData := by
  unfold PieceData
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  obtain ⟨Cs, κ, sepN, m, LF, Lτ, l1, l2, l3, l4, l5⟩ := hL B W M cs hirr hcard χ e q hq u hu
  classical
  let items : Finset (Set (B →₀ ℝ) × ℕ) := (Cs ×ˢ Finset.range (Cs.sup m)).filter (fun x => x.2 < m x.1)
  have mem_items : ∀ x, x ∈ items ↔ x.1 ∈ Cs ∧ x.2 < m x.1 := by
    intro x
    simp only [items, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, lt_of_lt_of_le h2 (Finset.le_sup h1)⟩, h2⟩
  let keyf : Set (B →₀ ℝ) × ℕ → ℕ ×ₗ (ℕ ×ₗ ℕ) := fun x => toLex (sepN x.1, toLex (cidx Cs x.1, x.2))
  have keyinj : Set.InjOn keyf (items : Set (Set (B →₀ ℝ) × ℕ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_items] at hx hy
    simp only [keyf, toLex_inj, Prod.mk.injEq] at hxy
    obtain ⟨-, h2, h3⟩ := hxy
    exact Prod.ext (cidx_inj Cs hx.1 hy.1 h2) h3
  let keys := items.image keyf
  let emb := keys.orderEmbOfFin (rfl : keys.card = keys.card)
  let itm : Fin keys.card → Set (B →₀ ℝ) × ℕ := fun i =>
    Function.invFunOn keyf (items : Set (Set (B →₀ ℝ) × ℕ)) (emb i)
  have hitm : ∀ i, itm i ∈ items ∧ keyf (itm i) = emb i := by
    intro i
    have hm : emb i ∈ keys := Finset.orderEmbOfFin_mem keys rfl i
    rw [Finset.mem_image] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    have h := Function.invFunOn_pos (f := keyf) (s := (items : Set (Set (B →₀ ℝ) × ℕ)))
      ⟨x, Finset.mem_coe.mpr hx, hxe⟩
    exact ⟨Finset.mem_coe.mp h.1, h.2⟩
  have hsurj : ∀ x ∈ items, ∃ i, itm i = x := by
    intro x hx
    have hr : keyf x ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem keyf hx)
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, keyinj (Finset.mem_coe.mpr (hitm i).1) (Finset.mem_coe.mpr hx) ((hitm i).2.trans hi)⟩
  have hlt : ∀ i k, i < k ↔ keyf (itm i) < keyf (itm k) := by
    intro i k
    rw [(hitm i).2, (hitm k).2]
    exact emb.lt_iff_lt.symm
  have hle : ∀ i k, i ≤ k ↔ keyf (itm i) ≤ keyf (itm k) := by
    intro i k
    rw [(hitm i).2, (hitm k).2]
    exact emb.le_iff_le.symm
  refine ⟨keys.card, fun i => LF (itm i).1 (itm i).2, fun i => Lτ (itm i).1 (itm i).2, fun i => (itm i).1, κ, sepN,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- fact 1
    unfold Fact1
    intro p hp hn
    obtain ⟨hc, j, hj, hpj⟩ := l1 p hp hn
    obtain ⟨k, hk⟩ := hsurj (κ p, j) ((mem_items _).2 ⟨hc, hj⟩)
    refine ⟨k, ?_, ?_⟩
    · show (itm k).1 = κ p
      rw [hk]
    · show T3.FaceLE χ e p (LF (itm k).1 (itm k).2)
      rw [hk]
      exact hpj
  · -- fact 2
    unfold Fact2
    refine ⟨fun i => ?_, fun i k hik => ?_⟩
    · obtain ⟨hc, hj⟩ := (mem_items _).1 (hitm i).1
      exact l2 _ hc _ hj
    · have h := (hle i k).1 hik
      simp only [keyf, Prod.Lex.toLex_le_toLex] at h
      show sepN (itm i).1 ≤ sepN (itm k).1
      rcases h with h | ⟨h, -⟩
      · exact le_of_lt h
      · exact le_of_eq h
  · -- fact 3
    unfold Fact3
    intro p k hp hn hpk
    obtain ⟨hc, hj⟩ := (mem_items _).1 (hitm k).1
    exact l3 p hp hn _ hc _ hj hpk
  · -- fact 4
    unfold Fact4
    intro i S hS hF
    obtain ⟨hc, hj⟩ := (mem_items _).1 (hitm i).1
    refine Iff.trans ?_ (l4 _ hc _ hj S hS hF)
    show (R7.IsNew χ e q S ∧ κ (S, (LF (itm i).1 (itm i).2).2) = (itm i).1 ∧
        ∀ k : Fin keys.card, k < i → (itm k).1 = (itm i).1 →
          ¬ T3.FaceLE χ e (S, (LF (itm i).1 (itm i).2).2) (LF (itm k).1 (itm k).2)) ↔
      (R7.IsNew χ e q S ∧ κ (S, (LF (itm i).1 (itm i).2).2) = (itm i).1 ∧
        ∀ j', j' < (itm i).2 → ¬ T3.FaceLE χ e (S, (LF (itm i).1 (itm i).2).2) (LF (itm i).1 j'))
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · intro h j' hj' hfl
      have hmem : ((itm i).1, j') ∈ items := (mem_items _).2 ⟨hc, lt_trans hj' hj⟩
      obtain ⟨k, hk⟩ := hsurj _ hmem
      have hki : k < i := by
        rw [hlt, hk]
        simp only [keyf, Prod.Lex.toLex_lt_toLex, lt_irrefl, false_or, true_and]
        exact hj'
      apply h k hki (by rw [hk])
      rw [hk]
      exact hfl
    · intro h k hki hD hfl
      have hk2 := (hlt k i).1 hki
      simp only [keyf, Prod.Lex.toLex_lt_toLex] at hk2
      have hj2 : (itm k).2 < (itm i).2 := by
        rcases hk2 with h1 | ⟨-, h2⟩
        · rw [hD] at h1
          exact absurd h1 (lt_irrefl _)
        · rcases h2 with h3 | ⟨-, h4⟩
          · rw [hD] at h3
            exact absurd h3 (lt_irrefl _)
          · exact h4
      apply h (itm k).2 hj2
      rw [hD] at hfl
      exact hfl
  · -- fact 5
    unfold Fact5
    intro i
    obtain ⟨hc, hj⟩ := (mem_items _).1 (hitm i).1
    exact l5 _ hc _ hj

/-- The reduction with the list built: Theorem 11.12 and the pieces chamber by chamber give Theorem 13.3. -/
theorem unit_of_local (hD12 : D12.UNIT_D12) (hL : LocalPieces) : T3.UNIT_T3 :=
  unit_of_pieces hD12 (pieceData_of_local hL)

end T3P

namespace T3Q

open F26

def NewBF {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p : Finset (B →₀ ℝ) × W) : Prop :=
  T3.IsBlockFace χ e q u p ∧ R7.IsNew χ e q p.1

def Good {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p : Finset (B →₀ ℝ) × W) (D : Set (B →₀ ℝ)) : Prop :=
  D3.IsLChamber cs q u D ∧ R6.Cell χ e p.2 p.1 ⊆ D

noncomputable def baseCh {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) : Set (B →₀ ℝ) :=
  Classical.epsilon (fun D => D3.IsLChamber cs q u D)

noncomputable def sepC {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) : ℕ :=
  Set.ncard {γ : B →₀ ℝ | γ ∈ R0.PhiQ cs q ∧
    ∃ x ∈ D, ∃ b ∈ baseCh cs q u, E1.formP M γ x * E1.formP M γ b < 0}

/-- the chambers of `L` -/
def AllCh {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) : Set (Set (B →₀ ℝ)) :=
  {D | D3.IsLChamber cs q u D}

open Classical in
/-- an index of the chambers (ties of `sepC` are broken by it) -/
noncomputable def cix {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) : ℕ :=
  if h : (AllCh cs q u).Finite then T3P.cidx h.toFinset D else 0

/-- `sepN D`: the separation count `sepC D` with ties broken by the index of the chamber (`cix D < #chambers + 1`). -/
noncomputable def sepN {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) : ℕ :=
  cix cs q u D + sepC cs q u D * ((AllCh cs q u).ncard + 1)

theorem cix_lt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) (hfin : (AllCh cs q u).Finite) {D : Set (B →₀ ℝ)} (hD : D ∈ AllCh cs q u) :
    cix cs q u D < (AllCh cs q u).ncard + 1 := by
  classical
  have hD' : D ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2 hD
  have h1 : T3P.cidx hfin.toFinset D < hfin.toFinset.card := by
    unfold T3P.cidx
    rw [dif_pos hD']
    exact (hfin.toFinset.equivFin ⟨D, hD'⟩).isLt
  unfold cix
  rw [dif_pos hfin, Set.ncard_eq_toFinset_card _ hfin]
  omega

theorem sepN_inj {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) (hfin : (AllCh cs q u).Finite) {D D' : Set (B →₀ ℝ)} (hD : D ∈ AllCh cs q u)
    (hD' : D' ∈ AllCh cs q u) (h : sepN cs q u D = sepN cs q u D') : D = D' := by
  classical
  have e1 : (cix cs q u D + sepC cs q u D * ((AllCh cs q u).ncard + 1)) % ((AllCh cs q u).ncard + 1) =
      cix cs q u D := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (cix_lt cs q u hfin hD)]
  have e2 : (cix cs q u D' + sepC cs q u D' * ((AllCh cs q u).ncard + 1)) % ((AllCh cs q u).ncard + 1) =
      cix cs q u D' := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (cix_lt cs q u hfin hD')]
  unfold sepN at h
  have hc : cix cs q u D = cix cs q u D' := by
    rw [← e1, ← e2, h]
  unfold cix at hc
  rw [dif_pos hfin, dif_pos hfin] at hc
  exact T3P.cidx_inj hfin.toFinset ((Set.Finite.mem_toFinset hfin).2 hD) ((Set.Finite.mem_toFinset hfin).2 hD') hc

noncomputable def kap {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p : Finset (B →₀ ℝ) × W) : Set (B →₀ ℝ) :=
  Classical.epsilon (fun D => Good χ e q u p D ∧
    sepN cs q u D = sInf {n : ℕ | ∃ D', Good χ e q u p D' ∧ sepN cs q u D' = n})

theorem kap_spec {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p : Finset (B →₀ ℝ) × W)
    (h : ∃ D, Good χ e q u p D) :
    Good χ e q u p (kap χ e q u p) ∧
      ∀ D, Good χ e q u p D → sepN cs q u (kap χ e q u p) ≤ sepN cs q u D := by
  have hne : ({n : ℕ | ∃ D', Good χ e q u p D' ∧ sepN cs q u D' = n}).Nonempty := by
    obtain ⟨D, hD⟩ := h
    exact ⟨_, D, hD, rfl⟩
  have hs : ∃ D', Good χ e q u p D' ∧
      sepN cs q u D' = sInf {n : ℕ | ∃ D', Good χ e q u p D' ∧ sepN cs q u D' = n} := Nat.sInf_mem hne
  have he := Classical.epsilon_spec hs
  unfold kap
  refine ⟨he.1, fun D hD => ?_⟩
  rw [he.2]
  exact Nat.sInf_le ⟨D, hD, rfl⟩

noncomputable def canon {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (S : Finset (B →₀ ℝ)) (g : W) : W :=
  Classical.epsilon (fun g' : W => g' ∈ R0B.Stab cs q ∧ ∀ b ∈ S,
    CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
      CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b))

def FacS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) : Set (Finset (B →₀ ℝ) × W) :=
  {F | NewBF χ e q u F ∧ F.2 = canon χ e q F.1 F.2 ∧ kap χ e q u F = D ∧ (∃ D', Good χ e q u F D') ∧
    (R3.atoms χ e F.1).card = (D3.chartRays χ e q u D).ncard ∧
    ∃ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C ∧ (∀ x ∈ R6.CellInt χ e F.2 F.1, R6.FaceAt cs q x = C) ∧ C ⊆ D}

def CsS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Set (Set (B →₀ ℝ)) :=
  {D | ∃ p, NewBF χ e q u p ∧ (∃ D', Good χ e q u p D') ∧ kap χ e q u p = D}

open Classical in
noncomputable def Cs {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Finset (Set (B →₀ ℝ)) :=
  if h : (CsS χ e q u).Finite then h.toFinset else ∅

open Classical in
noncomputable def facL {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (D : Set (B →₀ ℝ)) : List (Finset (B →₀ ℝ) × W) :=
  if h : (FacS χ e q u D).Finite then h.toFinset.toList.mergeSort (fun a b => decide (key D b ≤ key D a)) else []

noncomputable def mm {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (D : Set (B →₀ ℝ)) : ℕ :=
  (facL χ e q u key D).length

noncomputable def LF {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (D : Set (B →₀ ℝ)) (j : ℕ) : Finset (B →₀ ℝ) × W :=
  if h : j < (facL χ e q u key D).length then (facL χ e q u key D)[j] else (∅, 1)

noncomputable def Ltau {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (tau : Set (B →₀ ℝ) → ℕ → Finset (Finset (B →₀ ℝ))) (D : Set (B →₀ ℝ)) (j : ℕ) :
    Finset (Finset (B →₀ ℝ)) :=
  (R3.atoms χ e (LF χ e q u key D j).1).filter (fun o => o ∈ tau D j)

theorem LF_mem {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (D : Set (B →₀ ℝ)) (j : ℕ) (hj : j < mm χ e q u key D) : LF χ e q u key D j ∈ FacS χ e q u D := by
  classical
  unfold mm at hj
  have hmem : LF χ e q u key D j ∈ facL χ e q u key D := by
    unfold LF
    rw [dif_pos hj]
    exact List.getElem_mem hj
  unfold facL at hmem
  by_cases hf : (FacS χ e q u D).Finite
  · rw [dif_pos hf] at hmem
    rw [List.mem_mergeSort, Finset.mem_toList, Set.Finite.mem_toFinset] at hmem
    exact hmem
  · rw [dif_neg hf] at hmem
    simp at hmem

theorem mem_LF {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (D : Set (B →₀ ℝ)) (hf : (FacS χ e q u D).Finite) (F : Finset (B →₀ ℝ) × W) (hF : F ∈ FacS χ e q u D) :
    ∃ j, j < mm χ e q u key D ∧ LF χ e q u key D j = F := by
  classical
  have hmem : F ∈ facL χ e q u key D := by
    unfold facL
    rw [dif_pos hf, List.mem_mergeSort, Finset.mem_toList, Set.Finite.mem_toFinset]
    exact hF
  obtain ⟨j, hj, hjF⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨j, hj, ?_⟩
  unfold LF
  rw [dif_pos hj]
  exact hjF

theorem mem_Cs {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (hf : (CsS χ e q u).Finite) (D : Set (B →₀ ℝ))
    (hD : D ∈ CsS χ e q u) : D ∈ Cs χ e q u := by
  classical
  unfold Cs
  rw [dif_pos hf, Set.Finite.mem_toFinset]
  exact hD

/-- Clause (5) of `LocalPieces` for these data (by construction; for any `key`). -/
theorem clause5 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ) :
    ∀ D ∈ Cs χ e q u, ∀ j, j < mm χ e q u key D →
      (R3.atoms χ e (LF χ e q u key D j).1).card = (D3.chartRays χ e q u D).ncard ∧ D3.IsLChamber cs q u D ∧
      ∃ (C : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) (g' : W), R6.IsChartCone χ e q u C ∧ R0.IsFree χ e S ∧
        R7.IsNew χ e q S ∧ g' ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u g' S ∧
        (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) ∧ C ⊆ D := by
  intro D _ j hj
  obtain ⟨hnew, _, hk, hgood, hcard, C, hC, hface, hCD⟩ := LF_mem χ e q u key D j hj
  have hsp := (kap_spec χ e q u _ hgood).1
  rw [hk] at hsp
  obtain ⟨hch, _⟩ := hsp
  obtain ⟨⟨hfree, hstab, hreal⟩, hn⟩ := hnew
  exact ⟨hcard, hch, C, _, _, hC, hfree, hn, hstab, hreal, hface, hCD⟩

/-- Clause (2) of `LocalPieces` for these data (by construction; for any `key` and `tau`). -/
theorem clause2 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (tau : Set (B →₀ ℝ) → ℕ → Finset (Finset (B →₀ ℝ))) :
    ∀ D ∈ Cs χ e q u, ∀ j, j < mm χ e q u key D → T3.IsBlockFace χ e q u (LF χ e q u key D j) ∧
      R7.IsNew χ e q (LF χ e q u key D j).1 ∧ Ltau χ e q u key tau D j ⊆ R3.atoms χ e (LF χ e q u key D j).1 := by
  intro D _ j hj
  obtain ⟨⟨hb, hn⟩, _⟩ := LF_mem χ e q u key D j hj
  refine ⟨hb, hn, ?_⟩
  unfold Ltau
  intro o ho
  exact (Finset.mem_filter.mp ho).1

/-! ### Clause (3): the cell of a smaller face lies in the cell of the larger one -/

open Classical in
theorem atom_sub {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)}
    (hfree : E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)))
    {o : Finset (B →₀ ℝ)} (ho : o ∈ R3.atoms χ e S) : o ⊆ S := by
  unfold R3.atoms at ho
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ho
  intro x hx
  rcases Finset.mem_insert.mp hx with h | h
  · rw [h]
    exact hb
  · rw [Finset.mem_singleton.mp h]
    have hm : E3A.Flab (Glue.toF16 χ) e b ∈ E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
    rw [hfree] at hm
    exact hm

open Classical in
theorem atoms_mono {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) {S₁ S₂ : Finset (B →₀ ℝ)} (h : S₁ ⊆ S₂) :
    R3.atoms χ e S₁ ⊆ R3.atoms χ e S₂ := by
  intro o ho
  unfold R3.atoms at ho ⊢
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ho
  exact Finset.mem_image.mpr ⟨b, h hb, rfl⟩

theorem vec_eq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) {g g' : W} {o : Finset (B →₀ ℝ)}
    (h : ∀ b ∈ o, CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b) =
      CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b)) :
    CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) =
      CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) := by
  unfold R3.MoOf
  rw [map_smul, map_smul, map_sum, map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun b hb => h b hb)

theorem mem_cell {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {e : Bool} {g : W} {S : Finset (B →₀ ℝ)} {y : B →₀ ℝ} :
    y ∈ R6.Cell χ e g S ↔ ∃ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ R3.atoms χ e S, 0 ≤ k o) ∧
      y = ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) := Iff.rfl

open Classical in
theorem cell_mono {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) {p F : Finset (B →₀ ℝ) × W}
    (hfree : E3A.Flab (Glue.toF16 χ) e '' (p.1 : Set (B →₀ ℝ)) = (p.1 : Set (B →₀ ℝ)))
    (hle : T3.FaceLE χ e p F) : R6.Cell χ e p.2 p.1 ⊆ R6.Cell χ e F.2 F.1 := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_cell.1 hy
  obtain ⟨hsub1, hlam⟩ := hle
  have hsub := atoms_mono χ e hsub1
  refine mem_cell.2 ⟨fun o => if o ∈ R3.atoms χ e p.1 then k o else 0, ?_, ?_⟩
  · intro o _
    dsimp only
    by_cases h : o ∈ R3.atoms χ e p.1
    · rw [if_pos h]
      exact hk o h
    · simp only [if_neg h, le_refl]
  · rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun o ho => ?_)
      dsimp only
      rw [if_pos ho, vec_eq χ e (fun b hb => hlam b (atom_sub χ e hfree ho hb))]
    · intro o _ ho
      dsimp only
      rw [if_neg ho, zero_smul]

/-! ### Clause (1), first part: the data are finite -/

theorem roots_fin' {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) :
    (roots cs).Finite := by
  refine (Set.finite_range (fun p : W × B => CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2))).subset ?_
  rintro β ⟨w, i, rfl⟩
  exact ⟨(w, i), rfl⟩

/-- the roots of `Φ_q` whose hyperplane does not contain `L` -/
def HyS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) (u : W) :
    Set (B →₀ ℝ) :=
  {γ | γ ∈ R0.PhiQ cs q ∧ ¬ ∀ z ∈ R0B.Lfix cs u, E1.formP M γ z = 0}

open Classical in
noncomputable def extS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) (σ : HyS cs q u → SignType) : (B →₀ ℝ) → SignType :=
  fun γ => if h : γ ∈ HyS cs q u then σ ⟨γ, h⟩ else 0

theorem extS_eq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) (σ : HyS cs q u → SignType) (γ : B →₀ ℝ) (h : γ ∈ HyS cs q u) :
    extS cs q u σ γ = σ ⟨γ, h⟩ := by
  unfold extS
  simp only [dif_pos h]

theorem allCh_finite {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (u : W) : (AllCh cs q u).Finite := by
  have hHy : (HyS cs q u).Finite := (roots_fin' cs).subset (fun γ hγ => hγ.1.1)
  haveI : Finite (HyS cs q u) := hHy.to_subtype
  refine (Set.finite_range (fun σ : HyS cs q u → SignType => R5.LFaceOf cs q u (extS cs q u σ))).subset ?_
  rintro D ⟨⟨τ, _, rfl⟩, _⟩
  refine ⟨fun γ => τ γ.1, ?_⟩
  show R5.LFaceOf cs q u (extS cs q u (fun γ => τ γ.1)) = R5.LFaceOf cs q u τ
  ext y
  simp only [R5.LFaceOf, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hL, h⟩
    refine ⟨hL, fun γ hγ hn => ?_⟩
    have hH : γ ∈ HyS cs q u := ⟨hγ, hn⟩
    have h2 := h γ hγ hn
    rw [extS_eq cs q u _ γ hH] at h2
    exact h2
  · rintro ⟨hL, h⟩
    refine ⟨hL, fun γ hγ hn => ?_⟩
    have hH : γ ∈ HyS cs q u := ⟨hγ, hn⟩
    rw [extS_eq cs q u _ γ hH]
    exact h γ hγ hn

theorem csS_finite {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : (CsS χ e q u).Finite := by
  refine (allCh_finite cs q u).subset ?_
  rintro D ⟨p, _, hg, rfl⟩
  exact (kap_spec χ e q u p hg).1.1

theorem facS_finite {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) : (FacS χ e q u D).Finite := by
  refine ((Finset.finite_toSet (F16.gammaC (Glue.toF16 χ))).prod (Set.finite_univ (α := W))).subset ?_
  rintro F ⟨⟨⟨⟨hg, _, _⟩, _, _⟩, _⟩, _⟩
  exact Set.mem_prod.2 ⟨Finset.mem_coe.2 hg, Set.mem_univ _⟩

/-! ### Clause (1), second part: every new face has a chamber of `L` holding its cell -/

open Filter Topology in
theorem small_t {ι : Type} (I : Finset ι) (c d : ι → ℝ) (hd : ∀ i ∈ I, d i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ I, c i + t * d i ≠ 0 ∧
      (c i ≠ 0 → SignType.sign (c i + t * d i) = SignType.sign (c i)) := by
  have key : ∀ i ∈ I, ∀ᶠ t in 𝓝[>] (0:ℝ),
      c i + t * d i ≠ 0 ∧ (c i ≠ 0 → SignType.sign (c i + t * d i) = SignType.sign (c i)) := by
    intro i hi
    have hcont : Continuous (fun t : ℝ => c i + t * d i) := by fun_prop
    have hf : Tendsto (fun t : ℝ => c i + t * d i) (𝓝 0) (𝓝 (c i)) := by
      simpa using hcont.tendsto 0
    rcases lt_trichotomy (c i) 0 with h | h | h
    · have h1 : ∀ᶠ t in 𝓝 (0:ℝ), c i + t * d i < 0 := hf.eventually (gt_mem_nhds h)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with t ht
      exact ⟨ne_of_lt ht, fun _ => by rw [sign_neg ht, sign_neg h]⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ⟨?_, fun h' => absurd h h'⟩
      rw [h, zero_add]
      exact mul_ne_zero (ne_of_gt ht) (hd i hi)
    · have h1 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < c i + t * d i := hf.eventually (lt_mem_nhds h)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with t ht
      exact ⟨ne_of_gt ht, fun _ => by rw [sign_pos ht, sign_pos h]⟩
  have hall := (Filter.eventually_all_finset I).2 key
  obtain ⟨t, ht, htpos⟩ := (hall.and self_mem_nhdsWithin).exists
  exact ⟨t, htpos, ht⟩

open Filter Topology in
theorem small_s {ι : Type} (I : Finset ι) (c d : ι → ℝ) (hc : ∀ i ∈ I, c i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ I, SignType.sign (c i + t * d i) = SignType.sign (c i) := by
  have key : ∀ i ∈ I, ∀ᶠ t in 𝓝[>] (0:ℝ), SignType.sign (c i + t * d i) = SignType.sign (c i) := by
    intro i hi
    have hcont : Continuous (fun t : ℝ => c i + t * d i) := by fun_prop
    have hf : Tendsto (fun t : ℝ => c i + t * d i) (𝓝 0) (𝓝 (c i)) := by
      simpa using hcont.tendsto 0
    rcases lt_or_gt_of_ne (hc i hi) with h | h
    · have h1 : ∀ᶠ t in 𝓝 (0:ℝ), c i + t * d i < 0 := hf.eventually (gt_mem_nhds h)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with t ht
      rw [sign_neg ht, sign_neg h]
    · have h1 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < c i + t * d i := hf.eventually (lt_mem_nhds h)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with t ht
      rw [sign_pos ht, sign_pos h]
  have hall := (Filter.eventually_all_finset I).2 key
  obtain ⟨t, ht, htpos⟩ := (hall.and self_mem_nhdsWithin).exists
  exact ⟨t, htpos, ht⟩

theorem generic_vec {B : Type} (E : Submodule ℝ (B →₀ ℝ)) (fs : Finset ((B →₀ ℝ) →ₗ[ℝ] ℝ)) :
    ∃ x ∈ E, ∀ f ∈ fs, f x = 0 → ∀ y ∈ E, f y = 0 := by
  classical
  let H (f : (B →₀ ℝ) →ₗ[ℝ] ℝ) := LinearMap.ker (f.comp E.subtype)
  let bad := (fs.image H).erase ⊤
  have htop : (⊤ : Submodule ℝ E) ∉ bad := Finset.notMem_erase _ _
  have hun : ⋃ p ∈ bad, (p : Set E) ≠ Set.univ :=
    Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := E) (s := bad) htop
  have outside (s : Set E) (h : s ≠ Set.univ) : ∃ x, x ∉ s := by
    by_contra! ha
    exact h (Set.eq_univ_of_forall ha)
  obtain ⟨x,hx⟩ := outside _ hun
  refine ⟨x.1,x.2,?_⟩
  intro f hf hz y hy
  have hall : H f = ⊤ := by
    by_contra h
    apply hx
    exact Set.mem_iUnion.mpr ⟨H f, Set.mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨f,hf,rfl⟩⟩, hz⟩⟩
  have hmem : (⟨y,hy⟩ : E) ∈ H f := hall ▸ Submodule.mem_top
  exact hmem

theorem lfix_comb {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {u : W}
    {y z : B →₀ ℝ} (hy : y ∈ R0B.Lfix cs u) (hz : z ∈ R0B.Lfix cs u) (t : ℝ) : y + t • z ∈ R0B.Lfix cs u := by
  have hy' : CoxeterSystem.geometricRepresentation cs u y = -y := hy
  have hz' : CoxeterSystem.geometricRepresentation cs u z = -z := hz
  show CoxeterSystem.geometricRepresentation cs u (y + t • z) = -(y + t • z)
  rw [map_add, map_smul, hy', hz', smul_neg, neg_add]

def LfixSub {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (u : W) :
    Submodule ℝ (B →₀ ℝ) where
  carrier := R0B.Lfix cs u
  add_mem' := by
    intro a b ha hb
    have h := lfix_comb ha hb 1
    rwa [one_smul] at h
  zero_mem' := by
    show CoxeterSystem.geometricRepresentation cs u 0 = -0
    rw [map_zero, neg_zero]
  smul_mem' := by
    intro c x hx
    have hx' : CoxeterSystem.geometricRepresentation cs u x = -x := hx
    show CoxeterSystem.geometricRepresentation cs u (c • x) = -(c • x)
    rw [map_smul, hx', smul_neg]

theorem formP_comb {B : Type} [Fintype B] (M : CoxeterMatrix B) (γ y b : B →₀ ℝ) (t : ℝ) :
    E1.formP M γ (y + t • b) = E1.formP M γ y + t * E1.formP M γ b := by
  have h : ∀ x, E1.formP M γ x = ((2 : ℝ) • F16.CoxeterMatrix.geometricForm M γ) x := fun x => rfl
  rw [h, h y, h b, map_add, map_smul, smul_eq_mul]

theorem sign_conds (a : ℝ) : (SignType.sign a = 0 → a = 0) ∧ (SignType.sign a = 1 → 0 ≤ a) ∧
    (SignType.sign a = -1 → a ≤ 0) :=
  ⟨fun h => sign_eq_zero_iff.mp h, fun h => le_of_lt (sign_eq_one_iff.mp h),
    fun h => le_of_lt (sign_eq_neg_one_iff.mp h)⟩

/-- Clause (1), the chamber: the cell lies in the chart cone `B` of a point `y` of its relative interior, `B ⊆ L`; the chamber
of `L` through `y + t b`, `b ∈ L` generic and `t > 0` small, holds `B`. -/
theorem g1a {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u)
    (p : Finset (B →₀ ℝ) × W) (hp : NewBF χ e q u p) : ∃ D, Good χ e q u p D := by
  classical
  obtain ⟨⟨hfree, hstab, hreal⟩, _⟩ := hp
  let y : B →₀ ℝ := ∑ o ∈ R3.atoms χ e p.1, (1 : ℝ) • CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o)
  have hyI : y ∈ R6.CellInt χ e p.2 p.1 := ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
  obtain ⟨_, _, _, hchart, hcellF, _⟩ :=
    R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu p.1 hfree p.2 hstab hreal y hyI
  obtain ⟨_, hCL, _⟩ := hchart
  have hyF : y ∈ R6.FaceAt cs q y := hcellF ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩
  have hyL : y ∈ R0B.Lfix cs u := hCL hyF
  have hHy : (HyS cs q u).Finite := (roots_fin' cs).subset (fun γ hγ => hγ.1.1)
  let fl : (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ) := fun γ => (2 : ℝ) • F16.CoxeterMatrix.geometricForm M γ
  have hfl : ∀ γ x, fl γ x = E1.formP M γ x := fun γ x => rfl
  obtain ⟨b, hbL, hb⟩ := generic_vec (LfixSub cs u) (hHy.toFinset.image fl)
  have hbne : ∀ γ ∈ hHy.toFinset, E1.formP M γ b ≠ 0 := by
    intro γ hγ h0
    have hγ' := (Set.Finite.mem_toFinset hHy).1 hγ
    apply hγ'.2
    intro z hz
    rw [← hfl]
    exact hb (fl γ) (Finset.mem_image_of_mem fl hγ) (by rw [hfl]; exact h0) z hz
  obtain ⟨t, _, ht⟩ := small_t hHy.toFinset (fun γ => E1.formP M γ y) (fun γ => E1.formP M γ b) hbne
  let x : B →₀ ℝ := y + t • b
  have hxL : x ∈ R0B.Lfix cs u := lfix_comb hyL hbL t
  have hxne : ∀ γ ∈ HyS cs q u, E1.formP M γ x ≠ 0 := by
    intro γ hγ
    rw [formP_comb]
    exact (ht γ ((Set.Finite.mem_toFinset hHy).2 hγ)).1
  let τ : (B →₀ ℝ) → SignType := fun γ => SignType.sign (E1.formP M γ x)
  have hxD : x ∈ R5.LFaceOf cs q u τ := by
    simp only [R5.LFaceOf, Set.mem_setOf_eq]
    exact ⟨hxL, fun γ _ _ => sign_conds _⟩
  refine ⟨R5.LFaceOf cs q u τ, ⟨⟨τ, ⟨x, hxL, fun γ _ _ => rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · -- the dimension: `span D = span L`
    have hspan : Submodule.span ℝ (R5.LFaceOf cs q u τ) = Submodule.span ℝ (R0B.Lfix cs u) := by
      apply le_antisymm
      · apply Submodule.span_mono
        intro z hz
        simp only [R5.LFaceOf, Set.mem_setOf_eq] at hz
        exact hz.1
      · rw [Submodule.span_le]
        intro w hw
        obtain ⟨s, hspos, hs⟩ := small_s hHy.toFinset (fun γ => E1.formP M γ x) (fun γ => E1.formP M γ w)
          (fun γ hγ => hxne γ ((Set.Finite.mem_toFinset hHy).1 hγ))
        have hxsw : x + s • w ∈ R5.LFaceOf cs q u τ := by
          simp only [R5.LFaceOf, Set.mem_setOf_eq]
          refine ⟨lfix_comb hxL hw s, fun γ hγ hn => ?_⟩
          have hs1 := hs γ ((Set.Finite.mem_toFinset hHy).2 ⟨hγ, hn⟩)
          rw [← formP_comb] at hs1
          show (SignType.sign (E1.formP M γ x) = 0 → _) ∧ (SignType.sign (E1.formP M γ x) = 1 → _) ∧
            (SignType.sign (E1.formP M γ x) = -1 → _)
          rw [← hs1]
          exact sign_conds _
        have hs0 : s ≠ 0 := ne_of_gt hspos
        have hw' : w = s⁻¹ • ((x + s • w) - x) := by
          simp [hs0]
        rw [hw']
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hxsw) (Submodule.subset_span hxD))
    rw [hspan]
  · -- the cell lies in `D`
    intro z hz
    have hzF := hcellF hz
    have hzL : z ∈ R0B.Lfix cs u := hCL hzF
    obtain ⟨_, hz2⟩ := hzF
    simp only [R5.LFaceOf, Set.mem_setOf_eq]
    refine ⟨hzL, fun γ hγ hn => ?_⟩
    have hγt := ht γ ((Set.Finite.mem_toFinset hHy).2 ⟨hγ, hn⟩)
    show (SignType.sign (E1.formP M γ x) = 0 → _) ∧ (SignType.sign (E1.formP M γ x) = 1 → _) ∧
            (SignType.sign (E1.formP M γ x) = -1 → _)
    by_cases hy0 : E1.formP M γ y = 0
    · have hz0 : E1.formP M γ z = 0 :=
        (hz2 γ hγ).1 (by show SignType.sign (E1.formP M γ y) = 0; rw [hy0, sign_zero])
      exact ⟨fun _ => hz0, fun _ => le_of_eq hz0.symm, fun _ => le_of_eq hz0⟩
    · have hs : SignType.sign (E1.formP M γ x) = SignType.sign (E1.formP M γ y) := by
        rw [formP_comb]
        exact hγt.2 hy0
      rw [hs]
      exact hz2 γ hγ

/-! ### Clause (1): the canonical representative -/

theorem real_transfer {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (u : W) {g g' : W} {S : Finset (B →₀ ℝ)}
    (hfree : E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)))
    (hag : ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
      CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b))
    (hr : R0B.IsRealised χ e u g S) : R0B.IsRealised χ e u g' S := by
  intro b hb
  have hFb : E3A.Flab (Glue.toF16 χ) e b ∈ S := by
    have hm : E3A.Flab (Glue.toF16 χ) e b ∈ E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
    rw [hfree] at hm
    exact hm
  have h1 := hr b hb
  unfold R0B.conj at h1 ⊢
  rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply] at h1 ⊢
  have h2 : CoxeterSystem.geometricRepresentation cs u
      (CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b)) =
      -(CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b))) := by
    have h3 := congrArg (CoxeterSystem.geometricRepresentation cs g) h1
    rw [F26.Glue.geometricRepresentation_apply_inv_apply, map_neg] at h3
    exact h3
  rw [hag b hb, h2, ← hag _ hFb, map_neg, F26.Glue.geometricRepresentation_inv_apply_apply]

theorem mem_cellInt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {e : Bool} {g : W} {S : Finset (B →₀ ℝ)} {y : B →₀ ℝ} :
    y ∈ R6.CellInt χ e g S ↔ ∃ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ R3.atoms χ e S, 0 < k o) ∧
      y = ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) := Iff.rfl

theorem cell_congr {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) {g g' : W} {S : Finset (B →₀ ℝ)}
    (hfree : E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)))
    (hag : ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
      CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b)) :
    R6.Cell χ e g' S = R6.Cell χ e g S ∧ R6.CellInt χ e g' S = R6.CellInt χ e g S := by
  have hv : ∀ o ∈ R3.atoms χ e S, CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) =
      CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) :=
    fun o ho => vec_eq χ e (fun b hb => hag b (atom_sub χ e hfree ho hb))
  have hsum : ∀ k : Finset (B →₀ ℝ) → ℝ,
      ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) =
        ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) :=
    fun k => Finset.sum_congr rfl (fun o ho => by rw [hv o ho])
  constructor
  · ext y
    constructor
    · intro hy
      obtain ⟨k, hk, rfl⟩ := mem_cell.1 hy
      exact mem_cell.2 ⟨k, hk, hsum k⟩
    · intro hy
      obtain ⟨k, hk, rfl⟩ := mem_cell.1 hy
      exact mem_cell.2 ⟨k, hk, (hsum k).symm⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨k, hk, rfl⟩ := mem_cellInt.1 hy
      exact mem_cellInt.2 ⟨k, hk, hsum k⟩
    · intro hy
      obtain ⟨k, hk, rfl⟩ := mem_cellInt.1 hy
      exact mem_cellInt.2 ⟨k, hk, (hsum k).symm⟩

theorem canon_congr {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) {S : Finset (B →₀ ℝ)} {g1 g2 : W}
    (h : ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs g1 (E1.lamP (Glue.toF16 χ) e b) =
      CoxeterSystem.geometricRepresentation cs g2 (E1.lamP (Glue.toF16 χ) e b)) :
    canon χ e q S g1 = canon χ e q S g2 := by
  have hpred : (fun g' : W => g' ∈ R0B.Stab cs q ∧ ∀ b ∈ S,
      CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
        CoxeterSystem.geometricRepresentation cs g1 (E1.lamP (Glue.toF16 χ) e b)) =
      (fun g' : W => g' ∈ R0B.Stab cs q ∧ ∀ b ∈ S,
      CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
        CoxeterSystem.geometricRepresentation cs g2 (E1.lamP (Glue.toF16 χ) e b)) := by
    funext g'
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun b hb => (h2 b hb).trans (h b hb)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun b hb => (h2 b hb).trans (h b hb).symm⟩
  unfold canon
  rw [hpred]

theorem kap_congr {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p p' : Finset (B →₀ ℝ) × W)
    (h : ∀ D, Good χ e q u p D ↔ Good χ e q u p' D) : kap χ e q u p = kap χ e q u p' := by
  have h' : ∀ D, Good χ e q u p D = Good χ e q u p' D := fun D => propext (h D)
  unfold kap
  simp only [h']

/-- every new face `p` lies in a new face `F` of the block
with `kap F = kap p`, as many atoms as `kap p` has chart rays, and a chart cone `C ⊆ kap p` of its cell. -/
def G1N {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∃ F : Finset (B →₀ ℝ) × W, NewBF χ e q u F ∧ kap χ e q u F = kap χ e q u p ∧
    (R3.atoms χ e F.1).card = (D3.chartRays χ e q u (kap χ e q u p)).ncard ∧
    (∃ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C ∧ (∀ x ∈ R6.CellInt χ e F.2 F.1, R6.FaceAt cs q x = C) ∧
      C ⊆ kap χ e q u p) ∧
    T3.FaceLE χ e p F

/-- every new face `p` of the block lies in a facet listed over its chamber `kap p`
(the paper's facet `F_S` of Lemma 12.2 over `D(S)`). -/
def G1 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∃ F ∈ FacS χ e q u (kap χ e q u p), T3.FaceLE χ e p F

theorem cellInt_sub' {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (g : W) (S : Finset (B →₀ ℝ)) : R6.CellInt χ e g S ⊆ R6.Cell χ e g S := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_cellInt.1 hy
  exact mem_cell.2 ⟨k, fun o ho => (hk o ho).le, rfl⟩

/-! ### Clause (1): the chart cone of a new face inside a chamber that holds its cell -/

theorem sign_eq_of (a b : ℝ) (h1 : SignType.sign a = 0 → b = 0) (h2 : SignType.sign a = 1 → 0 ≤ b)
    (h3 : SignType.sign a = -1 → b ≤ 0) (h1' : SignType.sign b = 0 → a = 0) :
    SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · exact absurd (h1' (by rw [hb, sign_zero])) (ne_of_lt ha)
  · exact absurd (h3 (sign_neg ha)) (not_le.mpr hb)
  · exact absurd (h1 (by rw [ha, sign_zero])) (ne_of_lt hb)
  · rw [ha, hb]
  · exact absurd (h1 (by rw [ha, sign_zero])) (ne_of_gt hb)
  · exact absurd (h2 (sign_pos ha)) (not_le.mpr hb)
  · exact absurd (h1' (by rw [hb, sign_zero])) (ne_of_gt ha)
  · rw [sign_pos ha, sign_pos hb]

/-- the cell lies in
`FaceAt y` for each `y` of the relative interior. -/
theorem faceAt_const {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u)
    (p : Finset (B →₀ ℝ) × W) (hp : NewBF χ e q u p) {y y' : B →₀ ℝ}
    (hy : y ∈ R6.CellInt χ e p.2 p.1) (hy' : y' ∈ R6.CellInt χ e p.2 p.1) :
    R6.FaceAt cs q y' = R6.FaceAt cs q y := by
  obtain ⟨⟨hfree, hstab, hreal⟩, _⟩ := hp
  obtain ⟨_, _, _, _, hc, _⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu p.1 hfree p.2 hstab hreal y hy
  obtain ⟨_, _, _, _, hc', _⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu p.1 hfree p.2 hstab hreal y' hy'
  have hy'F : y' ∈ R6.FaceAt cs q y := hc (cellInt_sub' χ e p.2 p.1 hy')
  have hyF : y ∈ R6.FaceAt cs q y' := hc' (cellInt_sub' χ e p.2 p.1 hy)
  obtain ⟨_, hA⟩ := hy'F
  obtain ⟨_, hB⟩ := hyF
  have hsign : ∀ γ ∈ R0.PhiQ cs q, SignType.sign (E1.formP M γ y') = SignType.sign (E1.formP M γ y) := by
    intro γ hγ
    exact sign_eq_of _ _ (hB γ hγ).1 (hB γ hγ).2.1 (hB γ hγ).2.2 (hA γ hγ).1
  ext z
  simp only [R6.FaceAt, R5.FanFaceOf, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun γ hγ => ?_⟩
    rw [← hsign γ hγ]
    exact h γ hγ
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun γ hγ => ?_⟩
    rw [hsign γ hγ]
    exact h γ hγ

/-- A new face `F` and a chamber `D` that holds its cell: the chart cone `FaceAt y` of the cell lies in `D`. -/
theorem chart_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u)
    (F : Finset (B →₀ ℝ) × W) (hF : NewBF χ e q u F) (D : Set (B →₀ ℝ)) (hD : Good χ e q u F D) :
    ∃ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C ∧ (∀ x ∈ R6.CellInt χ e F.2 F.1, R6.FaceAt cs q x = C) ∧ C ⊆ D := by
  let y : B →₀ ℝ := ∑ o ∈ R3.atoms χ e F.1, (1 : ℝ) • CoxeterSystem.geometricRepresentation cs F.2 (R3.MoOf χ e o)
  have hyI : y ∈ R6.CellInt χ e F.2 F.1 := ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
  have hF' := hF
  obtain ⟨⟨hfree, hstab, hreal⟩, _⟩ := hF'
  obtain ⟨_, _, _, hchart, _, _⟩ :=
    R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu F.1 hfree F.2 hstab hreal y hyI
  have hchart' := hchart
  obtain ⟨_, hCL, _⟩ := hchart'
  refine ⟨R6.FaceAt cs q y, hchart, fun x hx => faceAt_const hirr hcard χ e q hq u hu F hF hyI hx, ?_⟩
  obtain ⟨⟨⟨τ, _, rfl⟩, _⟩, hcellD⟩ := hD
  have hyD := hcellD (cellInt_sub' χ e F.2 F.1 hyI)
  simp only [R5.LFaceOf, Set.mem_setOf_eq] at hyD
  obtain ⟨_, hyD'⟩ := hyD
  intro z hz
  have hzL : z ∈ R0B.Lfix cs u := hCL hz
  obtain ⟨_, hzC⟩ := hz
  simp only [R5.LFaceOf, Set.mem_setOf_eq]
  refine ⟨hzL, fun γ hγ hn => ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩⟩
  · have hy0 := (hyD' γ hγ hn).1 h0
    exact (hzC γ hγ).1 (by show SignType.sign (E1.formP M γ y) = 0; rw [hy0, sign_zero])
  · have hy1 := (hyD' γ hγ hn).2.1 h1
    rcases eq_or_lt_of_le hy1 with h | h
    · exact le_of_eq ((hzC γ hγ).1 (by show SignType.sign (E1.formP M γ y) = 0; rw [← h, sign_zero])).symm
    · exact (hzC γ hγ).2.1 (sign_pos h)
  · have hy2 := (hyD' γ hγ hn).2.2 h2
    rcases lt_or_eq_of_le hy2 with h | h
    · exact (hzC γ hγ).2.2 (sign_neg h)
    · exact le_of_eq ((hzC γ hγ).1 (by show SignType.sign (E1.formP M γ y) = 0; rw [h, sign_zero]))

/-- every new face `p` of the block lies in a new face `F` of the
block with `kap F = kap p` and as many atoms as `kap p` has chart rays. -/
def G1F {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∃ F : Finset (B →₀ ℝ) × W, NewBF χ e q u F ∧ kap χ e q u F = kap χ e q u p ∧
    (R3.atoms χ e F.1).card = (D3.chartRays χ e q u (kap χ e q u p)).ncard ∧ T3.FaceLE χ e p F

theorem g1n_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : G1F χ e q u) : G1N χ e q u := by
  intro p hp
  obtain ⟨F, hF, hk, hc, hle⟩ := h p hp
  have hG := (kap_spec χ e q u F (g1a hirr hcard χ e q hq u hu F hF)).1
  rw [hk] at hG
  exact ⟨F, hF, hk, hc, chart_of hirr hcard χ e q hq u hu F hF _ hG, hle⟩

/-- replace `F = [S, g]` by its canonical representative `[S, canon S g]`. -/
theorem g1_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : G1N χ e q u) : G1 χ e q u := by
  intro p hp
  obtain ⟨F, hF, hk, hcard', ⟨C, hC, hface, hCD⟩, hle⟩ := h p hp
  obtain ⟨⟨hfree, hstab, hreal⟩, hnew⟩ := hF
  obtain ⟨hg0, hfl, hneg⟩ := hfree
  have hP : canon χ e q F.1 F.2 ∈ R0B.Stab cs q ∧ ∀ b ∈ F.1,
      CoxeterSystem.geometricRepresentation cs (canon χ e q F.1 F.2) (E1.lamP (Glue.toF16 χ) e b) =
        CoxeterSystem.geometricRepresentation cs F.2 (E1.lamP (Glue.toF16 χ) e b) :=
    Classical.epsilon_spec (p := fun g' : W => g' ∈ R0B.Stab cs q ∧ ∀ b ∈ F.1,
      CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
        CoxeterSystem.geometricRepresentation cs F.2 (E1.lamP (Glue.toF16 χ) e b)) ⟨F.2, hstab, fun _ _ => rfl⟩
  obtain ⟨hg'S, hag⟩ := hP
  have hcl := cell_congr χ e hfl hag
  have hNew' : NewBF χ e q u (F.1, canon χ e q F.1 F.2) :=
    ⟨⟨⟨hg0, hfl, hneg⟩, hg'S, real_transfer χ e u hfl hag hreal⟩, hnew⟩
  have hGood : ∀ D, Good χ e q u (F.1, canon χ e q F.1 F.2) D ↔ Good χ e q u F D := by
    intro D
    show D3.IsLChamber cs q u D ∧ R6.Cell χ e (canon χ e q F.1 F.2) F.1 ⊆ D ↔
      D3.IsLChamber cs q u D ∧ R6.Cell χ e F.2 F.1 ⊆ D
    rw [hcl.1]
  have hkap : kap χ e q u (F.1, canon χ e q F.1 F.2) = kap χ e q u p :=
    (kap_congr χ e q u _ _ hGood).trans hk
  refine ⟨(F.1, canon χ e q F.1 F.2), ⟨hNew', (canon_congr χ e q hag).symm, hkap,
    g1a hirr hcard χ e q hq u hu _ hNew', hcard', C, hC, ?_, hCD⟩, ?_⟩
  · intro x hx
    have hx' : x ∈ R6.CellInt χ e (canon χ e q F.1 F.2) F.1 := hx
    rw [hcl.2] at hx'
    exact hface x hx'
  · exact ⟨hle.1, fun b hb => (hle.2 b hb).trans (hag b (hle.1 hb)).symm⟩

/-- a new face in a facet over `D` has `kap p = D` or fewer
separating hyperplanes. -/
def G3 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∀ D, ∀ F ∈ FacS χ e q u D, T3.FaceLE χ e p F →
    kap χ e q u p = D ∨ sepN cs q u (kap χ e q u p) < sepN cs q u D

/-- Clause (3), proved: the chamber `D` of a facet `F ⊇ p` holds the cell of `p`, so `kap p` has `sepN ≤ sepN D`, with
equality only for `kap p = D` (ties of the separation count are broken by the index of the chamber). -/
theorem g3 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (hfin : (AllCh cs q u).Finite) : G3 χ e q u := by
  intro p hp D F hF hle
  obtain ⟨⟨⟨_, hfl, _⟩, _, _⟩, _⟩ := hp
  obtain ⟨_, _, hkF, hgF, _, _⟩ := hF
  have hspF := (kap_spec χ e q u F hgF).1
  rw [hkF] at hspF
  obtain ⟨hchD, hcellD⟩ := hspF
  have hgood : Good χ e q u p D := ⟨hchD, subset_trans (cell_mono χ e hfl hle) hcellD⟩
  have hsp := kap_spec χ e q u p ⟨D, hgood⟩
  obtain ⟨⟨hchk, _⟩, hmin⟩ := hsp
  by_cases hEq : kap χ e q u p = D
  · exact Or.inl hEq
  · exact Or.inr (lt_of_le_of_ne (hmin D hgood) (fun h => hEq (sepN_inj cs q u hfin hchk hchD h)))

def G4 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (tau : Set (B →₀ ℝ) → ℕ → Finset (Finset (B →₀ ℝ))) : Prop :=
  ∀ D ∈ Cs χ e q u, ∀ j, j < mm χ e q u key D → ∀ S : Finset (B →₀ ℝ), S ⊆ (LF χ e q u key D j).1 →
    E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) →
    ((R7.IsNew χ e q S ∧ kap χ e q u (S, (LF χ e q u key D j).2) = D ∧
        ∀ j', j' < j → ¬ T3.FaceLE χ e (S, (LF χ e q u key D j).2) (LF χ e q u key D j')) ↔
      Ltau χ e q u key tau D j ⊆ R3.atoms χ e S)

/-- for the order `key`, over every chamber `D ∈ Cs` and for every listed
facet `F_j = LF D j`, the faces `[S, g_j]` (`S ⊆ F_j` a union of atoms) that are new, have `kap = D` and lie in no earlier
facet over `D` are exactly those with `T ⊆ atoms S`, for a set `T` of atoms of `F_j` (an interval `[τ_j, F_j]`). -/
def G4I {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ) : Prop :=
  ∀ D ∈ Cs χ e q u, ∀ j, j < mm χ e q u key D → ∃ T : Finset (Finset (B →₀ ℝ)),
    T ⊆ R3.atoms χ e (LF χ e q u key D j).1 ∧
    ∀ S : Finset (B →₀ ℝ), S ⊆ (LF χ e q u key D j).1 →
      E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) →
      ((R7.IsNew χ e q S ∧ kap χ e q u (S, (LF χ e q u key D j).2) = D ∧
          ∀ j', j' < j → ¬ T3.FaceLE χ e (S, (LF χ e q u key D j).2) (LF χ e q u key D j')) ↔
        T ⊆ R3.atoms χ e S)

/-- Clause (4) from the interval form: -/
theorem g4_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ)
    (h : G4I χ e q u key) : ∃ tau, G4 χ e q u key tau := by
  refine ⟨(fun D j => @dite _ (D ∈ Cs χ e q u ∧ j < mm χ e q u key D) (Classical.propDecidable _)
      (fun hh => Classical.choose (h D hh.1 j hh.2)) (fun _ => ∅)), ?_⟩
  intro D hD j hj S hS hF
  have hT := Classical.choose_spec (h D hD j hj)
  have hL : Ltau χ e q u key (fun D j => @dite _ (D ∈ Cs χ e q u ∧ j < mm χ e q u key D) (Classical.propDecidable _)
      (fun hh => Classical.choose (h D hh.1 j hh.2)) (fun _ => ∅)) D j = Classical.choose (h D hD j hj) := by
    unfold Ltau
    ext o
    rw [Finset.mem_filter]
    simp only [dif_pos (show D ∈ Cs χ e q u ∧ j < mm χ e q u key D from ⟨hD, hj⟩)]
    constructor
    · rintro ⟨_, ho⟩
      exact ho
    · intro ho
      exact ⟨hT.1 ho, ho⟩
  rw [hL]
  exact hT.2 S hS hF

/-- The open goals together, for every instance. -/
def Goals : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    G1F χ e q u ∧ ∃ key, G4I χ e q u key

theorem local_of_goals (h : Goals) : T3P.LocalPieces := by
  unfold T3P.LocalPieces
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  obtain ⟨h1F, key, h4I⟩ := h B W M cs hirr hcard χ e q hq u hu
  have h1N := g1n_of hirr hcard χ e q hq u hu h1F
  have h1 := g1_of hirr hcard χ e q hq u hu h1N
  obtain ⟨tau, h4⟩ := g4_of χ e q u key h4I
  have h3 := g3 χ e q u (allCh_finite cs q u)
  have hCf := csS_finite χ e q u
  have hFf := facS_finite χ e q u
  refine ⟨Cs χ e q u, kap χ e q u, sepN cs q u, mm χ e q u key, LF χ e q u key, Ltau χ e q u key tau,
    ?_, clause2 χ e q u key tau, ?_, h4, clause5 χ e q u key⟩
  · intro p hb hn
    have hg := g1a hirr hcard χ e q hq u hu p ⟨hb, hn⟩
    obtain ⟨F, hF, hle⟩ := h1 p ⟨hb, hn⟩
    refine ⟨mem_Cs χ e q u hCf _ ⟨p, ⟨hb, hn⟩, hg, rfl⟩, ?_⟩
    obtain ⟨j, hj, hjF⟩ := mem_LF χ e q u key _ (hFf _) F hF
    exact ⟨j, hj, hjF ▸ hle⟩
  · intro p hb hn D _ j hj hle
    exact h3 p ⟨hb, hn⟩ D _ (LF_mem χ e q u key D j hj) hle

theorem unit_of_goals (hD12 : T3P.D12.UNIT_D12) (h : Goals) : T3.UNIT_T3 :=
  T3P.unit_of_local hD12 (local_of_goals h)

end T3Q

namespace T3R

open F26 T3Q

/-- every new face `p` of the block lies in a new face `F` of the block whose cell lies in the
chamber `kap p` and which has as many atoms as `kap p` has chart rays. -/
def G1C {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∃ F : Finset (B →₀ ℝ) × W, NewBF χ e q u F ∧ Good χ e q u F (kap χ e q u p) ∧
    (R3.atoms χ e F.1).card = (D3.chartRays χ e q u (kap χ e q u p)).ncard ∧ T3.FaceLE χ e p F

theorem kap_of_le {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (p F : Finset (B →₀ ℝ) × W)
    (hfl : E3A.Flab (Glue.toF16 χ) e '' (p.1 : Set (B →₀ ℝ)) = (p.1 : Set (B →₀ ℝ)))
    (hle : T3.FaceLE χ e p F) (hp : ∃ D, Good χ e q u p D) (hG : Good χ e q u F (kap χ e q u p)) :
    kap χ e q u F = kap χ e q u p := by
  obtain ⟨hk1, hk2⟩ := kap_spec χ e q u p hp
  obtain ⟨hF1, hF2⟩ := kap_spec χ e q u F ⟨_, hG⟩
  have hGp : Good χ e q u p (kap χ e q u F) := ⟨hF1.1, (cell_mono χ e hfl hle).trans hF1.2⟩
  have h1 := hF2 _ hG
  have h2 := hk2 _ hGp
  exact sepN_inj cs q u (allCh_finite cs q u) hF1.1 hk1.1 (le_antisymm h1 h2)

theorem g1f_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : G1C χ e q u) : G1F χ e q u := by
  intro p hp
  obtain ⟨F, hF, hG, hc, hle⟩ := h p hp
  have hpg := g1a hirr hcard χ e q hq u hu p hp
  obtain ⟨⟨⟨_, hfl, _⟩, _, _⟩, _⟩ := hp
  exact ⟨F, hF, kap_of_le χ e q u p F hfl hle hpg hG, hc, hle⟩

end T3R

namespace T3R

open F26 T3Q

/-- the cone on the chart
rays of `D`. -/
def ConeD {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {y | ∃ (s : Finset (B →₀ ℝ)) (k : (B →₀ ℝ) → ℝ), (↑s ⊆ ⋃₀ D3.chartRays χ e q u D) ∧ (∀ v ∈ s, 0 ≤ k v) ∧
    y = ∑ v ∈ s, k v • v}

theorem formP_add {B : Type} [Fintype B] (M : CoxeterMatrix B) (γ y z : B →₀ ℝ) :
    E1.formP M γ (y + z) = E1.formP M γ y + E1.formP M γ z := by
  have h := formP_comb M γ y z 1
  rwa [one_smul, one_mul] at h

theorem formP_smul {B : Type} [Fintype B] (M : CoxeterMatrix B) (γ y : B →₀ ℝ) (c : ℝ) :
    E1.formP M γ (c • y) = c * E1.formP M γ y := by
  have h := formP_comb M γ 0 y c
  have h0 : E1.formP M γ 0 = 0 := by
    have h2 := formP_comb M γ 0 0 1
    rw [one_smul, add_zero, one_mul] at h2
    linarith
  rwa [zero_add, h0, zero_add] at h

theorem lface_zero {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (q : B →₀ ℝ) (u : W) (τ : (B →₀ ℝ) → SignType) : (0 : B →₀ ℝ) ∈ R5.LFaceOf cs q u τ := by
  refine ⟨(LfixSub cs u).zero_mem, fun γ _ _ => ?_⟩
  have h0 : E1.formP M γ 0 = 0 := by
    have h2 := formP_smul M γ 0 0
    rwa [zero_smul, zero_mul] at h2
  rw [h0]
  exact ⟨fun _ => rfl, fun _ => le_refl 0, fun _ => le_refl 0⟩

theorem lface_add {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (q : B →₀ ℝ) (u : W) (τ : (B →₀ ℝ) → SignType) {y z : B →₀ ℝ}
    (hy : y ∈ R5.LFaceOf cs q u τ) (hz : z ∈ R5.LFaceOf cs q u τ) : y + z ∈ R5.LFaceOf cs q u τ := by
  refine ⟨(LfixSub cs u).add_mem hy.1 hz.1, fun γ hγ hn => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hy.2 γ hγ hn
  obtain ⟨b1, b2, b3⟩ := hz.2 γ hγ hn
  rw [formP_add]
  exact ⟨fun h => by rw [a1 h, b1 h, add_zero], fun h => add_nonneg (a2 h) (b2 h),
    fun h => add_nonpos (a3 h) (b3 h)⟩

theorem lface_smul {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (q : B →₀ ℝ) (u : W) (τ : (B →₀ ℝ) → SignType) {y : B →₀ ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hy : y ∈ R5.LFaceOf cs q u τ) : c • y ∈ R5.LFaceOf cs q u τ := by
  refine ⟨(LfixSub cs u).smul_mem c hy.1, fun γ hγ hn => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hy.2 γ hγ hn
  rw [formP_smul]
  exact ⟨fun h => by rw [a1 h, mul_zero], fun h => mul_nonneg hc (a2 h),
    fun h => by have h3 := a3 h; nlinarith⟩

/-- Step 1 (geometry): the cone `C(D)` on the chart rays of an L-chamber `D` lies in `D`. -/
theorem coneD_sub {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) {D : Set (B →₀ ℝ)} (hD : D3.IsLChamber cs q u D) :
    ConeD χ e q u D ⊆ D := by
  intro y hy
  obtain ⟨s, k, hs, hk, rfl⟩ := hy
  have hsD : ∀ v ∈ s, v ∈ D := by
    intro v hv
    obtain ⟨R, hR, hvR⟩ := Set.mem_sUnion.1 (hs hv)
    exact hR.1 hvR
  obtain ⟨⟨τ, _, hDτ⟩, _⟩ := hD
  rw [hDτ] at hsD ⊢
  exact Finset.sum_induction _ (· ∈ R5.LFaceOf cs q u τ) (fun a b ha hb => lface_add q u τ ha hb)
    (lface_zero q u τ) (fun v hv => lface_smul q u τ (hk v hv) (hsD v hv))

/-- facts 1 and 5 of the proof: Lemma 12.2's facet `F_S` over `D(S)`: every new face
`p` of the block lies in a new face `F` of the block whose cell lies in the cone `C(kap p)` on the chart rays of `kap p`,
with as many atoms as `kap p` has chart rays. -/
def G1P {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∃ F : Finset (B →₀ ℝ) × W, NewBF χ e q u F ∧
    R6.Cell χ e F.2 F.1 ⊆ ConeD χ e q u (kap χ e q u p) ∧
    (R3.atoms χ e F.1).card = (D3.chartRays χ e q u (kap χ e q u p)).ncard ∧ T3.FaceLE χ e p F

theorem g1c_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : G1P χ e q u) : G1C χ e q u := by
  intro p hp
  obtain ⟨F, hF, hC, hc, hle⟩ := h p hp
  have hk := (kap_spec χ e q u p (g1a hirr hcard χ e q hq u hu p hp)).1.1
  exact ⟨F, hF, ⟨hk, hC.trans (coneD_sub χ e q u hk)⟩, hc, hle⟩

theorem g1f_of_p {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : G1P χ e q u) : G1F χ e q u :=
  g1f_of hirr hcard χ e q hq u hu (g1c_of hirr hcard χ e q hq u hu h)

end T3R

namespace T3R

namespace T2AB2

open F26

/-- Auxiliary statement. -/
def ConeD {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {y | ∃ (s : Finset (B →₀ ℝ)) (k : (B →₀ ℝ) → ℝ), (↑s ⊆ ⋃₀ D3.chartRays χ e q u D) ∧ (∀ v ∈ s, 0 ≤ k v) ∧
    y = ∑ v ∈ s, k v • v}

/-- Auxiliary statement. -/
def NewIn {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (C : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {y | y ∈ C ∧ ∃ (v : B →₀ ℝ) (S : Finset (B →₀ ℝ)), R6.IsHat χ e q y v ∧ G4.IsCarrier χ e v S ∧ R7.IsNew χ e q S}

/-- `R` is a ray of the chamber `D` of `L`: -/
def IsRayOf {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) (u : W)
    (D R : Set (B →₀ ℝ)) : Prop :=
  R ⊆ D ∧ R5.IsLFace cs q u R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1

/-- the wall of the chamber `D` opposite to its ray through `v` is a descent wall of `D` (base chamber
`Db`): the hyperplane `γ^⊥ ∩ L` (`γ ∈ Φ_q`) that contains every other ray of `D` and not `v` separates `D` from `Db`: `(γ, ·)`
has opposite strict signs at `v` and at some point of `Db`. -/
def IsDescentAt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q : B →₀ ℝ) (u : W)
    (Db D : Set (B →₀ ℝ)) (v : B →₀ ℝ) : Prop :=
  ∃ γ ∈ R0.PhiQ cs q, (∀ R, IsRayOf cs q u D R → v ∉ R → ∀ x ∈ R, E1.formP M γ x = 0) ∧
    ∃ b ∈ Db, E1.formP M γ v * E1.formP M γ b < 0

open Classical in
/-- `w` is the coordinate form, on `E₀ = span C`, of the vector `v` of the basis `rv` of the simplicial cone `C`:
`w v' = 1` if `v' = v` and `0` for the other `v' ∈ rv`. -/
def IsCoordOf {B : Type} {E : Submodule ℝ (B →₀ ℝ)} (rv : Finset (B →₀ ℝ)) (v : B →₀ ℝ) (w : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ x : E, ∀ v' ∈ rv, (x : B →₀ ℝ) = v' → w x = if v' = v then 1 else 0

open Classical in
/-- `c` (a finite set of vectors of `E₀`) is the cell of a face `[S, g']` of the block that lies in `C`: -/
def IsCellIn {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) {E : Submodule ℝ (B →₀ ℝ)}
    (S : Finset (B →₀ ℝ)) (g' : W) (c : Finset E) : Prop :=
  R0.IsFree χ e S ∧ g' ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u g' S ∧ R6.Cell χ e g' S ⊆ C ∧
    c.image (fun x : E => (x : B →₀ ℝ)) =
      (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o))

open BASEPT in
/-- every finite irreducible Coxeter system of rank `n ≥ 2`, every colouring `χ`, both orders
`e`, every `q` with `(α_j, q) = 0` for `j ∈ J`, every elliptic `u ∈ G = Stab(q)`. `rv` one nonzero vector on each chart ray of `D` (so `C := C(D)` is the cone on `rv`); `g ∈ G` with
`g⁻¹ C ⊆ D_q` (the paper's `g⁻¹ C = Ĉ`); S(ŷ) new}` containing
`y₀`, meeting the cell of a realised new face. the coordinate forms of `C`, one per vector of `rv`), `𝒟` (`Ds`: those whose opposite
wall of `D` is a descent wall), `ℒ` (`Ls`: `y ↦ (γ, g⁻¹ y)`, `γ ∈ N⁺(Y)`, and `y ↦ -(γ, g⁻¹ y)`, `γ ∈ N⁻(Y)`) and `𝒦` (`K`: -/
def UNIT_T2AB2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ Db : Set (B →₀ ℝ), D3.IsLChamber cs q u Db →
    ∀ D : Set (B →₀ ℝ), D3.IsLChamber cs q u D →
    ∀ rv : Finset (B →₀ ℝ), (∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R) →
      (∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R) →
    ∀ g ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs g⁻¹) '' ConeD χ e q u D ⊆ R2.Dq χ e q →
    ∀ y₀ ∈ NewIn χ e q (ConeD χ e q u D),
    let C : Set (B →₀ ℝ) := ConeD χ e q u D
    let X : Set (B →₀ ℝ) := {y | y ∈ NewIn χ e q C ∧
      (y : B → ℝ) ∈ connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) '' NewIn χ e q C) (y₀ : B → ℝ)}
    let ginv : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := CoxeterSystem.geometricRepresentation cs g⁻¹
    (∃ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S ∧ R7.IsNew χ e q S ∧ g' ∈ R0B.Stab cs q ∧
      R0B.IsRealised χ e u g' S ∧ (X ∩ R6.Cell χ e g' S).Nonempty) →
    ∃ Y : Set (B →₀ ℝ), C2.IsPiece χ e (R0.NQ cs q) Y ∧ ginv '' X = Y ∩ ginv '' C ∧
    ∃ (Ws Ds Ls : Finset (Submodule.span ℝ C →ₗ[ℝ] ℝ)) (K : Finset (Finset (Submodule.span ℝ C))),
      (∀ w, w ∈ Ws ↔ ∃ v ∈ rv, IsCoordOf rv v w) ∧
      (∀ w, w ∈ Ds ↔ w ∈ Ws ∧ ∃ v ∈ rv, IsCoordOf rv v w ∧ IsDescentAt cs q u Db D v) ∧
      (∀ l, l ∈ Ls ↔ ((∃ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ y : Submodule.span ℝ C, l y = E1.formP M γ (ginv (y : B →₀ ℝ))) ∨
        (∃ γ ∈ C2.NMinus χ e (R0.NQ cs q) Y, ∀ y : Submodule.span ℝ C, l y = -E1.formP M γ (ginv (y : B →₀ ℝ))))) ∧
      (∀ c, c ∈ K ↔ ∃ (S : Finset (B →₀ ℝ)) (g' : W), IsCellIn χ e q u C S g' c) ∧
      -- (a)
      (Setting K Ws Ds Ls ∧ LinearIndependent ℝ (fun w : Ws => (w : Submodule.span ℝ C →ₗ[ℝ] ℝ)) ∧
        (fun y : Submodule.span ℝ C => (y : B →₀ ℝ)) '' Xset Ws Ls = X ∧
        Convex ℝ X ∧
        (∀ c, CellX K Ws Ls c ↔ ∃ (S : Finset (B →₀ ℝ)) (g' : W), IsCellIn χ e q u C S g' c ∧ R7.IsNew χ e q S ∧
          (R6.CellInt χ e g' S ∩ X).Nonempty) ∧
        (∀ y ∈ X, ∀ (v : B →₀ ℝ) (S : Finset (B →₀ ℝ)), R6.IsHat χ e q y v → G4.IsCarrier χ e v S →
          R0.IsFree χ e S ∧ R0B.IsRealised χ e u g S ∧ y ∈ R6.CellInt χ e g S)) ∧
      -- (b)
      ∃ p, IsBase K Ws Ds Ls p

end T2AB2

namespace B2

open BASEPT Filter Topology

def UNIT_B2.{u} : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (K : Finset (Finset E))
    (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)),
    Setting K Ws Ds Ls → ∀ p, IsBase K Ws Ds Ls p → ∀ S, CellX K Ws Ls S → ¬ InDescent Ds S →
      (∃! F, FacetX K Ws Ls F ∧ S ⊆ F ∧ NegOff p F S) ∧
      ∀ F, FacetX K Ws Ls F → S ⊆ F → NegOff p F S →
        ∀ s0 ∈ RelInt S, ∀ᶠ t in 𝓝[>] (0:ℝ), s0 - t • p ∈ RelInt F

end B2

end T3R

namespace T3R

open F26 T3Q BASEPT

/-- PRV: each L-chamber has a choice of one nonzero vector on each chart ray. -/
def PRV {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ D, D3.IsLChamber cs q u D → ∃ rv : Finset (B →₀ ℝ),
    (∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R) ∧ (∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R)

/-- over the chamber of a new face, `dim C(D)` is the number of chart rays of `D`. -/
def PDIM {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p →
    Module.finrank ℝ (Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p))) = (D3.chartRays χ e q u (kap χ e q u p)).ncard

/-- PG (`g⁻¹ C = Ĉ`): some `g ∈ G` maps `C(kap p)` into `D_q` by `g⁻¹`. -/
def PG {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∃ g ∈ R0B.Stab cs q,
    (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T2AB2.ConeD χ e q u (kap χ e q u p) ⊆ R2.Dq χ e q

/-- PY (step 1 and Theorem 7.6): the cell of a new face lies in `C(kap p)`, and a point of its relative interior is in
`NewIn C(kap p)`. -/
def PY {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → R6.Cell χ e p.2 p.1 ⊆ T2AB2.ConeD χ e q u (kap χ e q u p) ∧
    ∃ y0 ∈ R6.CellInt χ e p.2 p.1, y0 ∈ T2AB2.NewIn χ e q (T2AB2.ConeD χ e q u (kap χ e q u p))

/-- PND (step 1 with Lemma 13.1): the cell of a new face `p` is in no descent wall of `C(kap p)` (base chamber `baseCh`):
every coordinate form of `C(kap p)` whose opposite wall is a descent wall is nonzero at some vector `p.2 M_o` of the cell. -/
def PND {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∀ rv : Finset (B →₀ ℝ),
    (∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u (kap χ e q u p), v ∈ R) →
    (∀ R ∈ D3.chartRays χ e q u (kap χ e q u p), ∃! v, v ∈ rv ∧ v ∈ R) →
    ∀ w : Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p)) →ₗ[ℝ] ℝ,
      (∃ v ∈ rv, T2AB2.IsCoordOf rv v w ∧ T2AB2.IsDescentAt cs q u (baseCh cs q u) (kap χ e q u p) v) →
      ∃ o ∈ R3.atoms χ e p.1, ∃ x : Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p)),
        (x : B →₀ ℝ) = CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o) ∧ w x ≠ 0

/-- on the atoms of a free realised face the vectors `g M_o` are distinct. -/
def PINJ {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ (S : Finset (B →₀ ℝ)) (g : W), R0.IsFree χ e S → R0B.IsRealised χ e u g S →
    Set.InjOn (fun o => CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)) ↑(R3.atoms χ e S)

/-- PLE: a new face whose cell vectors are among the cell vectors of a new face `F` lies in `F`. -/
def PLE {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p F : Finset (B →₀ ℝ) × W, NewBF χ e q u p → NewBF χ e q u F →
    (∀ o ∈ R3.atoms χ e p.1, ∃ o' ∈ R3.atoms χ e F.1, CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o) =
      CoxeterSystem.geometricRepresentation cs F.2 (R3.MoOf χ e o')) → T3.FaceLE χ e p F

theorem vec_mem_cell {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (g : W) (S : Finset (B →₀ ℝ)) {o : Finset (B →₀ ℝ)} (ho : o ∈ R3.atoms χ e S) :
    CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) ∈ R6.Cell χ e g S := by
  classical
  refine mem_cell.2 ⟨fun o' => if o' = o then 1 else 0, fun o' _ => by show (0:ℝ) ≤ (if o' = o then 1 else 0); split_ifs <;> norm_num, ?_⟩
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' (R3.atoms χ e S) o, if_pos ho]

theorem g1p_of (hT2 : T2AB2.UNIT_T2AB2) (hB2 : B2.UNIT_B2.{0})
    {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u)
    (hRV : PRV χ e q u) (hDIM : PDIM χ e q u) (hG : PG χ e q u) (hY : PY χ e q u) (hND : PND χ e q u)
    (hINJ : PINJ χ e q u) (hLE : PLE χ e q u) : G1P χ e q u := by
  classical
  intro p hp
  have hD : D3.IsLChamber cs q u (kap χ e q u p) :=
    (kap_spec χ e q u p (g1a hirr hcard χ e q hq u hu p hp)).1.1
  have hDb : D3.IsLChamber cs q u (baseCh cs q u) :=
    Classical.epsilon_spec (p := fun D => D3.IsLChamber cs q u D) ⟨_, hD⟩
  obtain ⟨rv, hrv1, hrv2⟩ := hRV _ hD
  obtain ⟨g, hg, hgC⟩ := hG p hp
  obtain ⟨hcellC, y0, hy0int, hy0⟩ := hY p hp
  have hT := hT2 B W M cs hirr hcard χ e q hq u hu (baseCh cs q u) hDb (kap χ e q u p) hD rv hrv1 hrv2 g hg hgC y0 hy0
  dsimp only at hT
  obtain ⟨⟨hfree, hstab, hreal⟩, hnew⟩ := hp
  have hcc : (y0 : B → ℝ) ∈ connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) ''
      T2AB2.NewIn χ e q (T2AB2.ConeD χ e q u (kap χ e q u p))) (y0 : B → ℝ) :=
    mem_connectedComponentIn ⟨y0, hy0, rfl⟩
  have hy0cell : y0 ∈ R6.Cell χ e p.2 p.1 := cellInt_sub' χ e p.2 p.1 hy0int
  obtain ⟨Y, _, _, Ws, Ds, Ls, K, _, hDs, _, _, ⟨hSet, _, _, _, hCX, _⟩, p0, hp0⟩ :=
    hT ⟨p.1, p.2, hfree, hnew, hstab, hreal, y0, ⟨hy0, hcc⟩, hy0cell⟩
  have hin : ∀ x ∈ (R3.atoms χ e p.1).image (fun o => CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o)),
      x ∈ Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p)) := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
    exact Submodule.subset_span (hcellC (vec_mem_cell χ e p.2 p.1 ho))
  set cp : Finset (Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p))) :=
    ((R3.atoms χ e p.1).image (fun o => CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o))).subtype
      (· ∈ Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p))) with hcp
  have himg : cp.image (fun x : Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p)) => (x : B →₀ ℝ)) =
      (R3.atoms χ e p.1).image (fun o => CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_subtype.1 hy
    · intro hx
      exact Finset.mem_image.2 ⟨(⟨x, hin x hx⟩ : Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p))), Finset.mem_subtype.2 hx, rfl⟩
  have hcx : CellX K Ws Ls cp :=
    (hCX cp).2 ⟨p.1, p.2, ⟨hfree, hstab, hreal, hcellC, himg⟩, hnew, ⟨y0, hy0int, ⟨hy0, hcc⟩⟩⟩
  have hnd : ¬ InDescent Ds cp := by
    rintro ⟨w, hw, hw0⟩
    obtain ⟨o, ho, x, hx, hwx⟩ := hND p ⟨⟨hfree, hstab, hreal⟩, hnew⟩ rv hrv1 hrv2 w ((hDs w).1 hw).2
    apply hwx
    apply hw0 x
    apply Finset.mem_subtype.2
    rw [hx]
    exact Finset.mem_image_of_mem _ ho
  obtain ⟨⟨F, ⟨hFF, hcF, _⟩, _⟩, _⟩ := hB2 _ K Ws Ds Ls hSet p0 hp0 cp hcx hnd
  obtain ⟨S', g', ⟨hfree', hstab', hreal', hcsub', himg'⟩, hnew', _⟩ := (hCX F).1 hFF.1
  refine ⟨(S', g'), ⟨⟨hfree', hstab', hreal'⟩, hnew'⟩, hcsub', ?_, ?_⟩
  · have h1 : (F.image (fun x : Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p)) => (x : B →₀ ℝ))).card = F.card :=
      Finset.card_image_of_injective _ Subtype.coe_injective
    have h2 := hFF.2
    have h3 := hDIM p ⟨⟨hfree, hstab, hreal⟩, hnew⟩
    have h4 : ((R3.atoms χ e S').image
        (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o))).card = (R3.atoms χ e S').card :=
      Finset.card_image_of_injOn (hINJ S' g' hfree' hreal')
    rw [himg'] at h1
    show (R3.atoms χ e S').card = (D3.chartRays χ e q u (kap χ e q u p)).ncard
    omega
  · refine hLE p (S', g') ⟨⟨hfree, hstab, hreal⟩, hnew⟩ ⟨⟨hfree', hstab', hreal'⟩, hnew'⟩ ?_
    intro o ho
    have hx : (⟨CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o),
        hin _ (Finset.mem_image_of_mem _ ho)⟩ : Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p))) ∈ cp :=
      Finset.mem_subtype.2 (Finset.mem_image_of_mem _ ho)
    have hxF := Finset.mem_image_of_mem (fun x : Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p)) => (x : B →₀ ℝ)) (hcF hx)
    rw [himg'] at hxF
    obtain ⟨o', ho', h'⟩ := Finset.mem_image.1 hxF
    exact ⟨o', ho', h'.symm⟩

end T3R

namespace T3R

open F26 T3Q

/-- the cell of a new face lies in the cone `C(kap p)`. -/
def PCELL {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → R6.Cell χ e p.2 p.1 ⊆ T2AB2.ConeD χ e q u (kap χ e q u p)

theorem py_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : PCELL χ e q u) : PY χ e q u := by
  intro p hp
  refine ⟨h p hp, ?_⟩
  obtain ⟨⟨hfree, hstab, hreal⟩, hnew⟩ := hp
  have hy : (∑ o ∈ R3.atoms χ e p.1, (fun _ => (1 : ℝ)) o •
      CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o)) ∈ R6.CellInt χ e p.2 p.1 :=
    ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
  obtain ⟨hhat, _, hcar, _⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu p.1 hfree p.2 hstab hreal _ hy
  exact ⟨_, hy, h p ⟨⟨hfree, hstab, hreal⟩, hnew⟩ (cellInt_sub' χ e p.2 p.1 hy), _, p.1, hhat, hcar, hnew⟩

end T3R

namespace T3R

open F26 T3Q

theorem gammaC_sub' {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {S R : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC (Glue.toF16 χ))
    (hR : R ⊆ S) : R ∈ F16.gammaC (Glue.toF16 χ) := by
  rw [F16.CpfApi.mem_gammaC_iff] at hS ⊢
  exact ⟨hR.trans hS.1, fun a ha b hb hab => hS.2 a (hR ha) b (hR hb) hab⟩

theorem ple_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (hINJ : PINJ χ e q u) : PLE χ e q u := by
  classical
  intro p F hp hF hvec
  obtain ⟨⟨hfree, hstab, hreal⟩, _⟩ := hp
  obtain ⟨⟨hfree', hstab', hreal'⟩, _⟩ := hF
  obtain ⟨hgc', hfl', hneg'⟩ := hfree'
  let fl := E3A.Flab (Glue.toF16 χ) e
  let vg : Finset (B →₀ ℝ) → B →₀ ℝ := fun o => CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o)
  let vg' : Finset (B →₀ ℝ) → B →₀ ℝ := fun o => CoxeterSystem.geometricRepresentation cs F.2 (R3.MoOf χ e o)
  let S2 : Finset (B →₀ ℝ) := F.1.filter (fun b => ∃ o ∈ R3.atoms χ e p.1, vg' ({b, fl b} : Finset (B →₀ ℝ)) = vg o)
  have hS2sub : S2 ⊆ F.1 := Finset.filter_subset _ _
  have hinv : ∀ b ∈ F.1, fl (fl b) = b := fun b hb =>
    HXR4Aux.Flab_invol (Glue.toF16 χ) e (HXR4Aux.gammaC_sub hgc' hb)
  have hflmem : ∀ b ∈ F.1, fl b ∈ F.1 := by
    intro b hb
    have : fl b ∈ fl '' (F.1 : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
    rw [hfl'] at this
    exact this
  have hpair : ∀ b ∈ F.1, ({fl b, fl (fl b)} : Finset (B →₀ ℝ)) = {b, fl b} := by
    intro b hb
    rw [hinv b hb, Finset.pair_comm]
  have hS2fl : ∀ b ∈ S2, fl b ∈ S2 := by
    intro b hb
    obtain ⟨hbF, hex⟩ := Finset.mem_filter.1 hb
    refine Finset.mem_filter.2 ⟨hflmem b hbF, ?_⟩
    rw [hpair b hbF]
    exact hex
  have hfree2 : R0.IsFree χ e S2 := by
    refine ⟨gammaC_sub' χ hgc' hS2sub, ?_, fun j hj hm => hneg' j hj (hS2sub hm)⟩
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hS2fl b hb
    · intro hx
      have hxF : x ∈ F.1 := hS2sub hx
      exact ⟨fl x, hS2fl x hx, hinv x hxF⟩
  have hreal2 : R0B.IsRealised χ e u F.2 S2 := fun b hb => hreal' b (hS2sub hb)
  -- the two vector sets agree
  have hV : (R3.atoms χ e p.1).image vg = (R3.atoms χ e S2).image vg' := by
    ext x
    constructor
    · intro hx
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨o', ho', he⟩ := hvec o ho
      unfold R3.atoms at ho'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ho'
      have hb2 : b ∈ S2 := Finset.mem_filter.2 ⟨hb, o, ho, he.symm⟩
      exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨b, hb2, rfl⟩, he.symm⟩
    · intro hx
      obtain ⟨o'', ho'', rfl⟩ := Finset.mem_image.1 hx
      unfold R3.atoms at ho''
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ho''
      obtain ⟨_, o, ho, he⟩ := Finset.mem_filter.1 hb
      exact Finset.mem_image.2 ⟨o, ho, he.symm⟩
  have hsum1 : ∑ x ∈ (R3.atoms χ e p.1).image vg, x = ∑ o ∈ R3.atoms χ e p.1, vg o :=
    Finset.sum_image (fun a ha b hb hab => hINJ p.1 p.2 hfree hreal ha hb hab)
  have hsum2 : ∑ x ∈ (R3.atoms χ e S2).image vg', x = ∑ o ∈ R3.atoms χ e S2, vg' o :=
    Finset.sum_image (fun a ha b hb hab => hINJ S2 F.2 hfree2 hreal2 ha hb hab)
  have hy : (∑ o ∈ R3.atoms χ e p.1, (fun _ => (1 : ℝ)) o • vg o) ∈ R6.CellInt χ e p.2 p.1 :=
    ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
  have hy2 : (∑ o ∈ R3.atoms χ e p.1, (fun _ => (1 : ℝ)) o • vg o) ∈ R6.CellInt χ e F.2 S2 := by
    refine ⟨fun _ => 1, fun _ _ => one_pos, ?_⟩
    simp only [one_smul]
    rw [← hsum1, hV, hsum2]
  obtain ⟨_, _, _, _, _, huniq⟩ :=
    R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu p.1 hfree p.2 hstab hreal _ hy
  obtain ⟨hS2eq, hlam⟩ := huniq S2 hfree2 F.2 hstab' hreal2 hy2
  refine ⟨?_, fun b hb => (hlam b hb).symm⟩
  rw [← hS2eq]
  exact hS2sub

end T3R

namespace T3R

open F26 T3Q

theorem sum_ind {B : Type} (S o : Finset (B →₀ ℝ)) [∀ x, Decidable (x ∈ o)] (ho : o ⊆ S) (c : ℝ) (f : (B →₀ ℝ) → (B →₀ ℝ)) :
    ∑ x ∈ S, (if x ∈ o then c else 0) • f x = c • ∑ x ∈ o, f x := by
  rw [Finset.smul_sum]
  simp only [ite_smul, zero_smul]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨ho h, h⟩⟩

theorem pinj_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : PINJ χ e q u := by
  classical
  intro S g hfree _ o1 ho1 o2 ho2 heq
  have hinv : ∀ x, CoxeterSystem.geometricRepresentation cs g⁻¹ (CoxeterSystem.geometricRepresentation cs g x) = x := by
    intro x
    show (CoxeterSystem.geometricRepresentation cs g⁻¹ * CoxeterSystem.geometricRepresentation cs g) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hM : R3.MoOf χ e o1 = R3.MoOf χ e o2 := by
    have h := congrArg (CoxeterSystem.geometricRepresentation cs g⁻¹) heq
    simp only [hinv] at h
    exact h
  obtain ⟨hgc, hfl, _⟩ := hfree
  have hfl' : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S := by
    intro b hb
    have : E3A.Flab (Glue.toF16 χ) e b ∈ E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
    rw [hfl] at this
    exact this
  have hinvF : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = b := fun b hb =>
    HXR4Aux.Flab_invol (Glue.toF16 χ) e (HXR4Aux.gammaC_sub hgc hb)
  have hsub : ∀ b ∈ S, ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) ⊆ S := fun b hb =>
    Finset.insert_subset_iff.2 ⟨hb, Finset.singleton_subset_iff.2 (hfl' b hb)⟩
  unfold R3.atoms at ho1 ho2
  obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.1 ho1
  obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.1 ho2
  by_contra hne
  have hnot : b1 ∉ ({b2, E3A.Flab (Glue.toF16 χ) e b2} : Finset (B →₀ ℝ)) := by
    intro hm
    apply hne
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]
    · rw [Finset.mem_singleton] at h
      rw [h, hinvF b2 hb2, Finset.pair_comm]
  let o1 : Finset (B →₀ ℝ) := {b1, E3A.Flab (Glue.toF16 χ) e b1}
  let o2 : Finset (B →₀ ℝ) := {b2, E3A.Flab (Glue.toF16 χ) e b2}
  let T : (B →₀ ℝ) → ℝ := fun x =>
    (if x ∈ o1 then 1 / (o1.card : ℝ) else 0) - (if x ∈ o2 then 1 / (o2.card : ℝ) else 0)
  have h0 : ∑ x : S, T x • E1.lamP (Glue.toF16 χ) e x = 0 := by
    rw [Finset.sum_coe_sort S (fun x => T x • E1.lamP (Glue.toF16 χ) e x)]
    simp only [T, sub_smul, Finset.sum_sub_distrib]
    rw [sum_ind S o1 (hsub b1 hb1), sum_ind S o2 (hsub b2 hb2)]
    have h' : R3.MoOf χ e o1 = R3.MoOf χ e o2 := hM
    unfold R3.MoOf at h'
    rw [h', sub_self]
  have hz : T b1 = 0 :=
    Fintype.linearIndependent_iff.mp (HXV3Aux.lam_indep (Glue.toF16 χ) e S hgc) (fun x => T x) h0 ⟨b1, hb1⟩
  simp only [T] at hz
  rw [if_pos (Finset.mem_insert_self _ _), if_neg hnot, sub_zero] at hz
  have hpos : (0 : ℝ) < (o1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨b1, Finset.mem_insert_self _ _⟩
  have := div_pos one_pos hpos
  linarith

end T3R

namespace T3R

open F26 T3Q

def Goals3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    (PRV χ e q u ∧ PDIM χ e q u ∧ PG χ e q u ∧ PY χ e q u ∧ PND χ e q u ∧ PINJ χ e q u ∧ PLE χ e q u) ∧
      ∃ key, G4I χ e q u key

theorem goals_of (hT2 : T2AB2.UNIT_T2AB2) (hB2 : B2.UNIT_B2.{0}) (h : Goals3) : T3Q.Goals := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h4I⟩ := h B W M cs hirr hcard χ e q hq u hu
  exact ⟨g1f_of_p hirr hcard χ e q hq u hu (g1p_of hT2 hB2 hirr hcard χ e q hq u hu h1 h2 h3 h4 h5 h6 h7), h4I⟩

theorem unit_of_goals3 (hD12 : T3P.D12.UNIT_D12) (hT2 : T2AB2.UNIT_T2AB2) (hB2 : B2.UNIT_B2.{0}) (h : Goals3) :
    T3.UNIT_T3 :=
  T3Q.unit_of_goals hD12 (goals_of hT2 hB2 h)

end T3R

namespace T3R

open F26 T3Q

def Goals4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    (PRV χ e q u ∧ PDIM χ e q u ∧ PG χ e q u ∧ PCELL χ e q u ∧ PND χ e q u) ∧ ∃ key, G4I χ e q u key

theorem goals3_of (h : Goals4) : Goals3 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h4I⟩ := h B W M cs hirr hcard χ e q hq u hu
  exact ⟨⟨h1, h2, h3, py_of hirr hcard χ e q hq u hu h4, h5, pinj_of χ e q u,
    ple_of hirr hcard χ e q hq u hu (pinj_of χ e q u)⟩, h4I⟩

theorem unit_of_goals4 (hD12 : T3P.D12.UNIT_D12) (hT2 : T2AB2.UNIT_T2AB2) (hB2 : B2.UNIT_B2.{0}) (h : Goals4) :
    T3.UNIT_T3 :=
  unit_of_goals3 hD12 hT2 hB2 (goals3_of h)

end T3R

namespace T3R

open F26 T3Q

/-- PCC: for the chamber `D = kap p` of a new face, `C(D)` is a chart cone and contains every chart cone in `D`. -/
def PCC {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → R6.IsChartCone χ e q u (T2AB2.ConeD χ e q u (kap χ e q u p)) ∧
    ∀ C, R6.IsChartCone χ e q u C → C ⊆ kap χ e q u p → C ⊆ T2AB2.ConeD χ e q u (kap χ e q u p)

theorem pg_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (h : PCC χ e q u) : PG χ e q u := by
  intro p hp
  obtain ⟨_, _, g, hg, hgD, _⟩ := (h p hp).1
  exact ⟨g, hg, hgD⟩

theorem pcell_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : PCC χ e q u) : PCELL χ e q u := by
  intro p hp
  have hG := (kap_spec χ e q u p (g1a hirr hcard χ e q hq u hu p hp)).1
  obtain ⟨C, hC, hface, hCD⟩ := chart_of hirr hcard χ e q hq u hu p hp _ hG
  have hsub := (h p hp).2 C hC hCD
  obtain ⟨⟨hfree, hstab, hreal⟩, _⟩ := hp
  have hy : (∑ o ∈ R3.atoms χ e p.1, (fun _ => (1 : ℝ)) o •
      CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o)) ∈ R6.CellInt χ e p.2 p.1 :=
    ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
  obtain ⟨_, _, _, _, hcell, _⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu p.1 hfree p.2 hstab hreal _ hy
  rw [hface _ hy] at hcell
  exact hcell.trans hsub

def Goals5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    (PRV χ e q u ∧ PDIM χ e q u ∧ PCC χ e q u ∧ PND χ e q u) ∧ ∃ key, G4I χ e q u key

theorem goals4_of (h : Goals5) : Goals4 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  obtain ⟨⟨h1, h2, h3, h5⟩, h4I⟩ := h B W M cs hirr hcard χ e q hq u hu
  exact ⟨⟨h1, h2, pg_of χ e q u h3, pcell_of hirr hcard χ e q hq u hu h3, h5⟩, h4I⟩

theorem unit_of_goals5 (hD12 : T3P.D12.UNIT_D12) (hT2 : T2AB2.UNIT_T2AB2) (hB2 : B2.UNIT_B2.{0}) (h : Goals5) :
    T3.UNIT_T3 :=
  unit_of_goals4 hD12 hT2 hB2 (goals4_of h)

end T3R

namespace T3R

open F26 T3Q

def PGD {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p → ∃ g ∈ R0B.Stab cs q,
    (CoxeterSystem.geometricRepresentation cs g⁻¹) '' kap χ e q u p ⊆ R2.Dq χ e q

def PCL {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ p, NewBF χ e q u p →
    ∀ C, R6.IsChartCone χ e q u C → C ⊆ kap χ e q u p → C ⊆ T2AB2.ConeD χ e q u (kap χ e q u p)

theorem pg_of_d {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : PGD χ e q u) : PG χ e q u := by
  intro p hp
  have hD := (kap_spec χ e q u p (g1a hirr hcard χ e q hq u hu p hp)).1.1
  obtain ⟨g, hg, hgD⟩ := h p hp
  exact ⟨g, hg, (Set.image_mono (coneD_sub χ e q u hD)).trans hgD⟩

theorem pcc_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : PCL χ e q u) : PCELL χ e q u := by
  intro p hp
  have hG := (kap_spec χ e q u p (g1a hirr hcard χ e q hq u hu p hp)).1
  obtain ⟨C, hC, hface, hCD⟩ := chart_of hirr hcard χ e q hq u hu p hp _ hG
  have hsub := h p hp C hC hCD
  obtain ⟨⟨hfree, hstab, hreal⟩, _⟩ := hp
  have hy : (∑ o ∈ R3.atoms χ e p.1, (fun _ => (1 : ℝ)) o •
      CoxeterSystem.geometricRepresentation cs p.2 (R3.MoOf χ e o)) ∈ R6.CellInt χ e p.2 p.1 :=
    ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
  obtain ⟨_, _, _, _, hcell, _⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu p.1 hfree p.2 hstab hreal _ hy
  rw [hface _ hy] at hcell
  exact hcell.trans hsub

def Goals6 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    (PRV χ e q u ∧ PDIM χ e q u ∧ PGD χ e q u ∧ PCL χ e q u ∧ PND χ e q u) ∧ ∃ key, G4I χ e q u key

theorem goals4_of6 (h : Goals6) : Goals4 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h4I⟩ := h B W M cs hirr hcard χ e q hq u hu
  exact ⟨⟨h1, h2, pg_of_d hirr hcard χ e q hq u hu h3, pcc_of hirr hcard χ e q hq u hu h4, h5⟩, h4I⟩

theorem unit_of_goals6 (hD12 : T3P.D12.UNIT_D12) (hT2 : T2AB2.UNIT_T2AB2) (hB2 : B2.UNIT_B2.{0}) (h : Goals6) :
    T3.UNIT_T3 :=
  unit_of_goals4 hD12 hT2 hB2 (goals4_of6 h)

end T3R

namespace T3R

open F26 T3Q

def rayOf {B : Type} (v : B →₀ ℝ) : Set (B →₀ ℝ) := {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • v}

/-- the chart rays of an L-chamber are the rays through a linearly independent finite set of vectors. -/
def PB1 {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) : Prop :=
  ∀ D, D3.IsLChamber cs q u D → ∃ vs : Finset (B →₀ ℝ),
    LinearIndependent ℝ (fun v : vs => (v : B →₀ ℝ)) ∧ D3.chartRays χ e q u D = rayOf '' (vs : Set (B →₀ ℝ))

theorem li_prop {B : Type} {vs : Finset (B →₀ ℝ)} (hli : LinearIndependent ℝ (fun v : vs => (v : B →₀ ℝ)))
    {v w : B →₀ ℝ} (hv : v ∈ vs) (hw : w ∈ vs) {t : ℝ} (h : v = t • w) : v = w := by
  classical
  by_contra hne
  subst h
  have hne' : (⟨t • w, hv⟩ : vs) ≠ ⟨w, hw⟩ := fun h' => hne (congrArg Subtype.val h')
  have key := linearIndependent_iff'.1 hli {⟨t • w, hv⟩, ⟨w, hw⟩} (fun i => if i = ⟨t • w, hv⟩ then 1 else -t) ?_
    ⟨t • w, hv⟩ (Finset.mem_insert_self _ _)
  · simp at key
  · simp [Finset.sum_pair hne', hne'.symm]

theorem g1_ne_zero {B : Type} {vs : Finset (B →₀ ℝ)} (hli : LinearIndependent ℝ (fun v : vs => (v : B →₀ ℝ)))
    {v : B →₀ ℝ} (hv : v ∈ vs) : v ≠ 0 :=
  LinearIndependent.ne_zero (⟨v, hv⟩ : vs) hli

theorem prv_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (h : PB1 χ e q u) : PRV χ e q u := by
  intro D hD
  obtain ⟨vs, hli, hR⟩ := h D hD
  refine ⟨vs, fun v hv => ⟨g1_ne_zero hli hv, rayOf v, ?_, ⟨1, zero_le_one, (one_smul ℝ v).symm⟩⟩, fun R hRm => ?_⟩
  · rw [hR]; exact ⟨v, hv, rfl⟩
  · rw [hR] at hRm
    obtain ⟨w, hw, rfl⟩ := hRm
    refine ⟨w, ⟨hw, 1, zero_le_one, (one_smul ℝ w).symm⟩, fun v ⟨hv, t, _, hvt⟩ => li_prop hli hv hw hvt⟩

theorem pdim_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ)
    (hq : R0.IsBlockVec χ e q) (u : W) (hu : R0B.IsElliptic cs q u) (h : PB1 χ e q u) : PDIM χ e q u := by
  intro p hp
  have hD := (kap_spec χ e q u p (g1a hirr hcard χ e q hq u hu p hp)).1.1
  obtain ⟨vs, hli, hR⟩ := h _ hD
  have hspan : Submodule.span ℝ (T2AB2.ConeD χ e q u (kap χ e q u p)) = Submodule.span ℝ (vs : Set (B →₀ ℝ)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y ⟨s, k, hs, _, rfl⟩
      refine Submodule.sum_mem _ (fun v hv => Submodule.smul_mem _ _ ?_)
      obtain ⟨R, hRm, hvR⟩ := Set.mem_sUnion.1 (hs hv)
      rw [hR] at hRm
      obtain ⟨w, hw, rfl⟩ := hRm
      obtain ⟨t, _, rfl⟩ := hvR
      exact Submodule.smul_mem _ _ (Submodule.subset_span hw)
    · rw [Submodule.span_le]
      intro v hv
      apply Submodule.subset_span
      refine ⟨{v}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
      intro x hx
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact Set.mem_sUnion.2 ⟨rayOf x, by rw [hR]; exact ⟨x, hv, rfl⟩, 1, zero_le_one, (one_smul ℝ x).symm⟩
  have hrange : Set.range (fun v : vs => (v : B →₀ ℝ)) = (vs : Set (B →₀ ℝ)) := by
    ext x
    simp
  have h1 := finrank_span_eq_card hli
  rw [hrange, Fintype.card_coe] at h1
  have hinj : Set.InjOn rayOf (vs : Set (B →₀ ℝ)) := by
    intro v hv w hw hvw
    have hvr : v ∈ rayOf w := by
      rw [← hvw]
      exact ⟨1, zero_le_one, (one_smul ℝ v).symm⟩
    obtain ⟨t, _, ht⟩ := hvr
    exact li_prop hli hv hw ht
  rw [hspan, h1, hR, hinj.ncard_image, Set.ncard_coe_finset]

end T3R

namespace T3R

open F26 T3Q

def Goals7 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    (PB1 χ e q u ∧ PGD χ e q u ∧ PCL χ e q u ∧ PND χ e q u) ∧ ∃ key, G4I χ e q u key

theorem goals6_of7 (h : Goals7) : Goals6 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  obtain ⟨⟨h1, h3, h4, h5⟩, h4I⟩ := h B W M cs hirr hcard χ e q hq u hu
  exact ⟨⟨prv_of χ e q u h1, pdim_of hirr hcard χ e q hq u hu h1, h3, h4, h5⟩, h4I⟩

theorem unit_of_goals7 (hD12 : T3P.D12.UNIT_D12) (hT2 : T2AB2.UNIT_T2AB2) (hB2 : B2.UNIT_B2.{0}) (h : Goals7) :
    T3.UNIT_T3 :=
  unit_of_goals6 hD12 hT2 hB2 (goals6_of7 h)

end T3R

namespace T3C

/-- Theorem 13.3 of the main paper, relative to the type D input (Theorem 11.12) and the rank-two input. -/
def UNIT_T3C : Prop :=
  T3P.D12.UNIT_D12 → T3R.B2.UNIT_B2.{0} → T3.UNIT_T3

end T3C

namespace HXT3CAux

namespace PaperOrder

namespace T2C

open F26

/-- `f` is an order function: convex, equal on `cone(S)` to a linear form for every cluster face `S`
(`cone(S)` = the combinations of the `λ_b`, `b ∈ S`, with coefficients `≥ 0`), and `f (x + x') = f x + f x'` only if `x, x'`
lie in one common `cone(S'')`; -/
private def IsOrderFn {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (f : (B →₀ ℝ) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧
    (∀ S ∈ F16.gammaC (Glue.toF16 χ), ∃ L : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ y : B →₀ ℝ,
      (∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ y = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b) → f y = L y) ∧
    (∀ x x' : B →₀ ℝ, f (x + x') = f x + f x' → ∃ S ∈ F16.gammaC (Glue.toF16 χ),
      (∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ x = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b) ∧
      (∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ x' = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b))

end T2C

namespace HXF3Aux

open F16 Finset

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : Bicolouring cs) (e : Bool)

/-- `λ` as a linear automorphism of `V` (injective endomorphism of a finite-dimensional space). -/
private noncomputable def mu : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  LinearEquiv.ofInjectiveEndo (HXF2AAux.lamL χ e) (by
    intro x y h
    have := HXF2AAux.lamL_inj χ e (x - y) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.mp this)

private theorem mu_symm_lam (x : B →₀ ℝ) : (mu χ e).symm (HXF2AAux.lamL χ e x) = x := by
  have h : (mu χ e) x = HXF2AAux.lamL χ e x := rfl
  rw [← h, LinearEquiv.symm_apply_apply]

/-- `g_S := ℓ_S ∘ λ⁻¹`, so that `g_S (λ_b) = ℓ_S (b)`. -/
private noncomputable def g (ℓ : Finset (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ)) (S : Finset (B →₀ ℝ)) :
    (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  (ℓ S).comp (mu χ e).symm.toLinearMap

private theorem g_sum (ℓ : Finset (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ)) (S T : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ) :
    g χ e ℓ S (∑ b ∈ T, t b • E1.lamP χ e b) = ∑ b ∈ T, t b * ℓ S b := by
  rw [← HXF2AAux.lamL_sum]
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, mu_symm_lam, map_sum, map_smul, smul_eq_mul]

private theorem gam_sub {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) : S ⊆ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ S).1 hS).1

private theorem key_le (v : (B →₀ ℝ) → ℝ) (ℓ : Finset (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ))
    (hv : ∀ S ∈ gammaC χ, (∀ b ∈ S, ℓ S b = v b) ∧ (∀ b ∈ aPos cs, b ∉ S → ℓ S b < v b))
    {S T : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) (hT : T ∈ gammaC χ) (t : (B →₀ ℝ) → ℝ)
    (ht : ∀ b ∈ T, 0 ≤ t b) :
    ∑ b ∈ T, t b * ℓ S b ≤ ∑ b ∈ T, t b * v b := by
  apply Finset.sum_le_sum
  intro b hb
  apply mul_le_mul_of_nonneg_left _ (ht b hb)
  by_cases hbS : b ∈ S
  · exact le_of_eq ((hv S hS).1 b hbS)
  · exact le_of_lt ((hv S hS).2 b (gam_sub χ hT hb) hbS)

private theorem key_eq (v : (B →₀ ℝ) → ℝ) (ℓ : Finset (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ))
    (hv : ∀ S ∈ gammaC χ, (∀ b ∈ S, ℓ S b = v b) ∧ (∀ b ∈ aPos cs, b ∉ S → ℓ S b < v b))
    {S T : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) (hT : T ∈ gammaC χ) (t : (B →₀ ℝ) → ℝ)
    (ht : ∀ b ∈ T, 0 < t b) :
    ∑ b ∈ T, t b * ℓ S b = ∑ b ∈ T, t b * v b ↔ T ⊆ S := by
  constructor
  · intro h
    by_contra hn
    rw [Finset.not_subset] at hn
    obtain ⟨b0, hb0T, hb0S⟩ := hn
    have hlt : ∑ b ∈ T, t b * ℓ S b < ∑ b ∈ T, t b * v b := by
      apply Finset.sum_lt_sum
      · intro b hb
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (ht b hb))
        by_cases hbS : b ∈ S
        · exact le_of_eq ((hv S hS).1 b hbS)
        · exact le_of_lt ((hv S hS).2 b (gam_sub χ hT hb) hbS)
      · exact ⟨b0, hb0T, mul_lt_mul_of_pos_left ((hv S hS).2 b0 (gam_sub χ hT hb0T) hb0S) (ht b0 hb0T)⟩
    exact absurd h (ne_of_lt hlt)
  · intro h
    apply Finset.sum_congr rfl
    intro b hb
    rw [(hv S hS).1 b (h hb)]

private theorem empty_mem : (∅ : Finset (B →₀ ℝ)) ∈ gammaC χ := by
  rw [F16.CpfApi.mem_gammaC_iff]
  exact ⟨Finset.empty_subset _, by simp⟩

end HXF3Aux

/-- An order function for the chosen colouring and order. -/
private theorem exists_order_fn {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (col : F26.Bicolouring cs) (e : Bool) :
    ∃ f, T2C.IsOrderFn col e f := by
  let χ := F26.Glue.toF16 col
  obtain ⟨v, ℓ, hv⟩ := V2.unitProof_V2 B W M cs χ
  have hA := (F2A.unitProof_F2A B W M cs χ e).1
  have hC := (F2BC.unitProof_F2BC B W M cs χ e).2.1
  have hne : (F16.gammaC χ).Nonempty := ⟨∅, HXF3Aux.empty_mem χ⟩
  let G := HXF3Aux.g χ e ℓ
  let f : (B →₀ ℝ) → ℝ := fun x => (F16.gammaC χ).sup' hne (fun S => G S x)
  have hle : ∀ x, ∀ S ∈ F16.gammaC χ, G S x ≤ f x := fun x S hS =>
    Finset.le_sup' (fun S => G S x) hS
  -- the value of `f` at `∑_{b ∈ T} t_b λ_b` with `T` a cluster face and all `t_b > 0`
  have hval : ∀ T ∈ F16.gammaC χ, ∀ t : (B →₀ ℝ) → ℝ, (∀ b ∈ T, 0 < t b) →
      ∀ S ∈ F16.gammaC χ, (G S (∑ b ∈ T, t b • E1.lamP χ e b) = f (∑ b ∈ T, t b • E1.lamP χ e b) ↔ T ⊆ S) := by
    intro T hT t ht S hS
    have hfT : f (∑ b ∈ T, t b • E1.lamP χ e b) = ∑ b ∈ T, t b * v b := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro S' hS'
        show G S' _ ≤ _
        rw [HXF3Aux.g_sum]
        exact HXF3Aux.key_le χ v ℓ hv hS' hT t (fun b hb => le_of_lt (ht b hb))
      · have h1 := hle (∑ b ∈ T, t b • E1.lamP χ e b) T hT
        have h2 : G T (∑ b ∈ T, t b • E1.lamP χ e b) = ∑ b ∈ T, t b * v b := by
          show HXF3Aux.g χ e ℓ T _ = _
          rw [HXF3Aux.g_sum]
          exact (HXF3Aux.key_eq χ v ℓ hv hT hT t ht).2 (Finset.Subset.refl T)
        linarith
    rw [hfT]
    show HXF3Aux.g χ e ℓ S _ = _ ↔ _
    rw [HXF3Aux.g_sum]
    exact HXF3Aux.key_eq χ v ℓ hv hS hT t ht
  -- `g_S x = f x` puts `x` in `cone(S)`, and conversely
  have hcone : ∀ x : B →₀ ℝ, ∀ S ∈ F16.gammaC χ, (G S x = f x ↔
      ∃ u : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ u b) ∧ x = ∑ b ∈ S, u b • E1.lamP χ e b) := by
    intro x S hS
    obtain ⟨T, hT, t, ht, hx⟩ := hA x
    rw [hC x T hT t ht hx S hS, hx]
    exact hval T hT t ht S hS
  refine ⟨f, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    show (F16.gammaC χ).sup' hne (fun S => G S (a • x + b • y)) ≤ a • f x + b • f y
    apply Finset.sup'_le
    intro S hS
    show G S (a • x + b • y) ≤ a • f x + b • f y
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle x S hS) ha) (mul_le_mul_of_nonneg_left (hle y S hS) hb)
  · intro S hS
    refine ⟨G S, ?_⟩
    intro y hy
    exact ((hcone y S hS).2 hy).symm
  · intro x x' hxx
    obtain ⟨S, hS, hSm⟩ := Finset.exists_mem_eq_sup' hne (fun S => G S (x + x'))
    have hfS : f (x + x') = G S x + G S x' := by
      rw [← map_add]; exact hSm
    have h1 := hle x S hS
    have h2 := hle x' S hS
    have e1 : G S x = f x := by linarith
    have e2 : G S x' = f x' := by linarith
    exact ⟨S, hS, (hcone x S hS).1 e1, (hcone x' S hS).1 e2⟩

namespace T2C

open F26

/-- `c` is a cell of `X` with `m` vectors: its vectors are the `g' M_o`, `o` an atom of `S`, so it has `m` = the number of atoms of `S`. -/
private def IsCellOf {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C X c : Set (B →₀ ℝ)) (m : ℕ) : Prop :=
  ∃ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S ∧ g' ∈ R0B.Stab cs q ∧
    R0B.IsRealised χ e u g' S ∧ c = R6.Cell χ e g' S ∧ c ⊆ C ∧ (R6.CellInt χ e g' S ∩ X).Nonempty ∧
    (R3.atoms χ e S).card = m

/--
every finite irreducible Coxeter system of rank `n ≥ 2` (`1 < Fintype.card B`), every colouring `χ`, both orders `e`, every
`q` with `(α_j, q) = 0` for `j ∈ J`, every elliptic `u ∈ G = Stab(q)`. `φ` is concave (on all of `V`, so on `X`); there are linear forms `φ_F` with
`φ = φ_F` on `X ∩ F` for every facet `F` of `X` (a cell of `X` with `dim E₀` vectors); and `φ_F ≠ φ_F'` on `E₀` for any two
facets `F ≠ F'` of `X` whose common part `F ∩ F'` is a cell of `X` with `dim E₀ - 1` vectors. -/
private def UNIT_T2C : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ D : Set (B →₀ ℝ), D3.IsLChamber cs q u D →
    ∀ g ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D ⊆ R2.Dq χ e q →
    ∀ y₀ ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D),
    let C : Set (B →₀ ℝ) := T3R.T2AB2.ConeD χ e q u D
    let X : Set (B →₀ ℝ) := {y | y ∈ T3R.T2AB2.NewIn χ e q C ∧
      (y : B → ℝ) ∈ connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q C) (y₀ : B → ℝ)}
    let n : ℕ := Module.finrank ℝ (Submodule.span ℝ C)
    (∃ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S ∧ R7.IsNew χ e q S ∧ g' ∈ R0B.Stab cs q ∧
      R0B.IsRealised χ e u g' S ∧ (X ∩ R6.Cell χ e g' S).Nonempty) →
    ∀ f : (B →₀ ℝ) → ℝ, IsOrderFn χ e f →
    let φ : (B →₀ ℝ) → ℝ := fun y => -f (CoxeterSystem.geometricRepresentation cs g⁻¹ y)
    ConcaveOn ℝ Set.univ φ ∧
    ∃ φF : Set (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ),
      (∀ F, IsCellOf χ e q u C X F n → ∀ y ∈ X, y ∈ F → φ y = φF F y) ∧
      (∀ F F', IsCellOf χ e q u C X F n → IsCellOf χ e q u C X F' n → F ≠ F' →
        (∃ m, IsCellOf χ e q u C X (F ∩ F') m ∧ m + 1 = n) →
        ∃ y ∈ Submodule.span ℝ C, φF F y ≠ φF F' y)

end T2C

namespace T2CPAux

open F26

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

private theorem inv_rep (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v := by
  have h := HXR5.rep_rep_inv cs w⁻¹ v
  rwa [inv_inv] at h

private theorem pull_sum (cs : CoxeterSystem M W) (w : W) (T : Finset (Finset (B →₀ ℝ))) (k : Finset (B →₀ ℝ) → ℝ)
    (m : Finset (B →₀ ℝ) → B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (∑ o ∈ T, k o • CoxeterSystem.geometricRepresentation cs w (m o)) =
      ∑ o ∈ T, k o • m o := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [map_smul, inv_rep]

private theorem stab_mul {q : B →₀ ℝ} {a b : W} (ha : a ∈ R0B.Stab cs q) (hb : b ∈ R0B.Stab cs q) :
    a * b ∈ R0B.Stab cs q := by
  have ha' : CoxeterSystem.geometricRepresentation cs a q = q := ha
  have hb' : CoxeterSystem.geometricRepresentation cs b q = q := hb
  show CoxeterSystem.geometricRepresentation cs (a * b) q = q
  rw [HXR5.rep_mul, hb', ha']

private theorem stab_inv {q : B →₀ ℝ} {a : W} (ha : a ∈ R0B.Stab cs q) : a⁻¹ ∈ R0B.Stab cs q := by
  have ha' : CoxeterSystem.geometricRepresentation cs a q = q := ha
  show CoxeterSystem.geometricRepresentation cs a⁻¹ q = q
  calc CoxeterSystem.geometricRepresentation cs a⁻¹ q
      = CoxeterSystem.geometricRepresentation cs a⁻¹ (CoxeterSystem.geometricRepresentation cs a q) := by rw [ha']
    _ = q := inv_rep cs a q

private theorem mem_cell {χ : Bicolouring cs} {e : Bool} {g : W} {S : Finset (B →₀ ℝ)} {y : B →₀ ℝ} :
    y ∈ R6.Cell χ e g S ↔ ∃ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ R3.atoms χ e S, 0 ≤ k o) ∧
      y = ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) := Iff.rfl

private theorem mem_cellInt {χ : Bicolouring cs} {e : Bool} {g : W} {S : Finset (B →₀ ℝ)} {y : B →₀ ℝ} :
    y ∈ R6.CellInt χ e g S ↔ ∃ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ R3.atoms χ e S, 0 < k o) ∧
      y = ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) := Iff.rfl

private theorem mem_lamCone {χ : Bicolouring cs} {e : Bool} {S : Finset (B →₀ ℝ)} {y : B →₀ ℝ} :
    y ∈ G4.LamCone χ e S ↔ ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧
      y = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b := Iff.rfl

private theorem cellInt_sub (χ : Bicolouring cs) (e : Bool) (g : W) (S : Finset (B →₀ ℝ)) :
    R6.CellInt χ e g S ⊆ R6.Cell χ e g S := by
  intro y hy
  obtain ⟨k, hk, hy⟩ := mem_cellInt.1 hy
  exact mem_cell.2 ⟨k, fun o ho => (hk o ho).le, hy⟩

open Classical in
private theorem vec_mem_cell (χ : Bicolouring cs) (e : Bool) (g : W) (S : Finset (B →₀ ℝ)) {o : Finset (B →₀ ℝ)}
    (ho : o ∈ R3.atoms χ e S) :
    CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) ∈ R6.Cell χ e g S := by
  refine mem_cell.2 ⟨fun o' => if o' = o then 1 else 0, fun o' _ => by by_cases h : o' = o <;> simp [h], ?_⟩
  rw [Finset.sum_eq_single o]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd ho h

open Classical in
private theorem atoms_mono (χ : Bicolouring cs) (e : Bool) {S₁ S₂ : Finset (B →₀ ℝ)} (h : S₁ ⊆ S₂) :
    R3.atoms χ e S₁ ⊆ R3.atoms χ e S₂ := by
  intro o ho
  unfold R3.atoms at ho ⊢
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ho
  exact Finset.mem_image.mpr ⟨b, h hb, rfl⟩

open Classical in
private theorem sub_of_atoms (χ : Bicolouring cs) (e : Bool) {S₁ S₂ : Finset (B →₀ ℝ)}
    (hclo : ∀ b ∈ S₁, E3A.Flab (Glue.toF16 χ) e b ∈ S₁) (h : R3.atoms χ e S₂ ⊆ R3.atoms χ e S₁) : S₂ ⊆ S₁ := by
  intro b hb
  have hmem : ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) ∈ R3.atoms χ e S₁ := by
    apply h
    unfold R3.atoms
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
  unfold R3.atoms at hmem
  obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hmem
  have hbmem : b ∈ ({b', E3A.Flab (Glue.toF16 χ) e b'} : Finset (B →₀ ℝ)) := by
    rw [heq]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hbmem with h1 | h1
  · rw [h1]
    exact hb'
  · rw [Finset.mem_singleton.mp h1]
    exact hclo b' hb'

end T2CPAux

namespace T2CP

open F26

/-- for a free face `S` and an atom `o` of `S`, `M_o` lies in `cone(S)`. -/
private def MoCone : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)), R0.IsFree χ e S →
    ∀ o ∈ R3.atoms χ e S, R3.MoOf χ e o ∈ G4.LamCone χ e S

/-- first step: `g'⁻¹` maps the cell of a free face `[S, g']` into `cone(S)`. -/
private def CellCone : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S →
    ∀ y ∈ R6.Cell χ e g' S, CoxeterSystem.geometricRepresentation cs g'⁻¹ y ∈ G4.LamCone χ e S

/-- a point `y` of the cell of `[S, g']` with `g⁻¹ y ∈ D_q` (`g ∈ G`) has
`g'⁻¹ y = g⁻¹ y`. -/
private def HatEq : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u → ∀ S : Finset (B →₀ ℝ), R0.IsFree χ e S →
    ∀ g' ∈ R0B.Stab cs q, R0B.IsRealised χ e u g' S → ∀ g ∈ R0B.Stab cs q,
    ∀ y ∈ R6.Cell χ e g' S, CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R2.Dq χ e q →
      CoxeterSystem.geometricRepresentation cs g'⁻¹ y = CoxeterSystem.geometricRepresentation cs g⁻¹ y

/-- if `x = Σ k₁ M_o` (atoms of `S₁`), `x' = Σ k₂ M_o` and
`x + x' = Σ k₃ M_o` (atoms of `S₂`), all coefficients positive, and `x, x'` lie in one `cone(S'')`, then `S₁ ⊆ S₂`. -/
private def Strict : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (S₁ S₂ S'' : Finset (B →₀ ℝ))
    (k₁ k₂ k₃ : Finset (B →₀ ℝ) → ℝ), R0.IsFree χ e S₁ → R0.IsFree χ e S₂ → S'' ∈ F16.gammaC (Glue.toF16 χ) →
    (∀ o ∈ R3.atoms χ e S₁, 0 < k₁ o) → (∀ o ∈ R3.atoms χ e S₂, 0 < k₂ o) → (∀ o ∈ R3.atoms χ e S₂, 0 < k₃ o) →
    (∑ o ∈ R3.atoms χ e S₁, k₁ o • R3.MoOf χ e o) ∈ G4.LamCone χ e S'' →
    (∑ o ∈ R3.atoms χ e S₂, k₂ o • R3.MoOf χ e o) ∈ G4.LamCone χ e S'' →
    (∑ o ∈ R3.atoms χ e S₁, k₁ o • R3.MoOf χ e o) + (∑ o ∈ R3.atoms χ e S₂, k₂ o • R3.MoOf χ e o) =
      ∑ o ∈ R3.atoms χ e S₂, k₃ o • R3.MoOf χ e o →
    S₁ ⊆ S₂

/-- the cell of a free face realised at `g'`, inside a
subspace `P` with `dim P` = the number of atoms, has for every `y ∈ P` a point `z` of its relative interior with
`y + z` in its relative interior. -/
private def Span : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (u g' : W)
    (P : Submodule ℝ (B →₀ ℝ)), R0.IsFree χ e S → R0B.IsRealised χ e u g' S → R6.Cell χ e g' S ⊆ P →
    (R3.atoms χ e S).card = Module.finrank ℝ P →
    ∀ y ∈ P, ∃ z ∈ R6.CellInt χ e g' S, y + z ∈ R6.CellInt χ e g' S

private theorem unit_of_pieces (hCC : CellCone) (hH : HatEq) (hSt : Strict) (hSp : Span) : T2C.UNIT_T2C := by
  classical
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu D hD g hg hgC y₀ hy₀ C X n hmeet f hf φ
  -- the linear forms of `f` on the cones `cone(S)` (IsOrderFn (2))
  have hL : ∀ S : Finset (B →₀ ℝ), ∃ L : (B →₀ ℝ) →ₗ[ℝ] ℝ, S ∈ F16.gammaC (Glue.toF16 χ) →
      ∀ y ∈ G4.LamCone χ e S, f y = L y := by
    intro S
    by_cases hS : S ∈ F16.gammaC (Glue.toF16 χ)
    · obtain ⟨L, hL⟩ := hf.2.1 S hS
      exact ⟨L, fun _ y hy => hL y (T2CPAux.mem_lamCone.1 hy)⟩
    · exact ⟨0, fun h => (hS h).elim⟩
  choose Lf hLf using hL
  -- a face `[S, g']` for every facet
  have hp : ∀ F : Set (B →₀ ℝ), ∃ p : Finset (B →₀ ℝ) × W,
      (∃ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S ∧ g' ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u g' S ∧
        F = R6.Cell χ e g' S ∧ F ⊆ C ∧ (R3.atoms χ e S).card = n) →
      (R0.IsFree χ e p.1 ∧ p.2 ∈ R0B.Stab cs q ∧ R0B.IsRealised χ e u p.2 p.1 ∧
        F = R6.Cell χ e p.2 p.1 ∧ F ⊆ C ∧ (R3.atoms χ e p.1).card = n) := by
    intro F
    by_cases h : ∃ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S ∧ g' ∈ R0B.Stab cs q ∧
        R0B.IsRealised χ e u g' S ∧ F = R6.Cell χ e g' S ∧ F ⊆ C ∧ (R3.atoms χ e S).card = n
    · obtain ⟨S, g', h1⟩ := h
      exact ⟨(S, g'), fun _ => h1⟩
    · exact ⟨(∅, 1), fun h' => (h h').elim⟩
  choose pF hpF using hp
  have hcellF : ∀ F, T2C.IsCellOf χ e q u C X F n → (R0.IsFree χ e (pF F).1 ∧ (pF F).2 ∈ R0B.Stab cs q ∧
      R0B.IsRealised χ e u (pF F).2 (pF F).1 ∧ F = R6.Cell χ e (pF F).2 (pF F).1 ∧ F ⊆ C ∧
      (R3.atoms χ e (pF F).1).card = n) := by
    intro F hF
    obtain ⟨S, g', h1, h2, h3, h4, h5, -, h7⟩ := hF
    exact hpF F ⟨S, g', h1, h2, h3, h4, h5, h7⟩
  -- on a facet `F = [S, g']`: `g'⁻¹ y = g⁻¹ y` and `f (g⁻¹ y) = L_S (g'⁻¹ y)`
  have key : ∀ F, T2C.IsCellOf χ e q u C X F n → ∀ y ∈ F,
      CoxeterSystem.geometricRepresentation cs (pF F).2⁻¹ y = CoxeterSystem.geometricRepresentation cs g⁻¹ y ∧
      f (CoxeterSystem.geometricRepresentation cs g⁻¹ y) =
        Lf (pF F).1 (CoxeterSystem.geometricRepresentation cs (pF F).2⁻¹ y) := by
    intro F hF y hy
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hcellF F hF
    have hyc : y ∈ R6.Cell χ e (pF F).2 (pF F).1 := (Set.ext_iff.mp h4 y).mp hy
    have hD' : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R2.Dq χ e q :=
      hgC (Set.mem_image_of_mem _ (h5 hy))
    have heq := hH B W M cs hirr hcard χ e q hq u hu _ h1 _ h2 h3 g hg y hyc hD'
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact hLf _ h1.1 _ (hCC B W M cs χ e _ _ h1 y hyc)
  -- the vectors of a facet: `g' M_o = g M_o`, so the facet is the cell of `[S, g]`
  have hvec : ∀ F, T2C.IsCellOf χ e q u C X F n → ∀ o ∈ R3.atoms χ e (pF F).1,
      CoxeterSystem.geometricRepresentation cs (pF F).2 (R3.MoOf χ e o) =
        CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) := by
    intro F hF o ho
    obtain ⟨-, -, -, h4, -, -⟩ := hcellF F hF
    have hy : CoxeterSystem.geometricRepresentation cs (pF F).2 (R3.MoOf χ e o) ∈ F :=
      (Set.ext_iff.mp h4 _).mpr (T2CPAux.vec_mem_cell χ e _ _ ho)
    have h := (key F hF _ hy).1
    rw [T2CPAux.inv_rep] at h
    calc CoxeterSystem.geometricRepresentation cs (pF F).2 (R3.MoOf χ e o)
        = CoxeterSystem.geometricRepresentation cs g (CoxeterSystem.geometricRepresentation cs g⁻¹
            (CoxeterSystem.geometricRepresentation cs (pF F).2 (R3.MoOf χ e o))) := (HXR5.rep_rep_inv cs g _).symm
      _ = CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o) := by rw [← h]
  have hcellg : ∀ F, T2C.IsCellOf χ e q u C X F n → F = R6.Cell χ e g (pF F).1 := by
    intro F hF
    obtain ⟨-, -, -, h4, -, -⟩ := hcellF F hF
    refine h4.trans ?_
    ext y
    rw [T2CPAux.mem_cell, T2CPAux.mem_cell]
    constructor
    · rintro ⟨k, hk, hy⟩
      exact ⟨k, hk, hy.trans (Finset.sum_congr rfl (fun o ho => by rw [hvec F hF o ho]))⟩
    · rintro ⟨k, hk, hy⟩
      exact ⟨k, hk, hy.trans (Finset.sum_congr rfl (fun o ho => by rw [hvec F hF o ho]))⟩
  refine ⟨?_, fun F => -((Lf (pF F).1).comp (CoxeterSystem.geometricRepresentation cs (pF F).2⁻¹)), ?_, ?_⟩
  · -- (1) concavity
    have h1 := (hf.1.comp_linearMap (CoxeterSystem.geometricRepresentation cs g⁻¹)).neg
    rw [Set.preimage_univ] at h1
    exact h1
  · -- (2) linear on every facet
    intro F hF y _ hyF
    obtain ⟨-, h2⟩ := key F hF y hyF
    show -f (CoxeterSystem.geometricRepresentation cs g⁻¹ y) = _
    rw [h2]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply]
  · -- (3) the kink
    intro F F' hF hF' hne _
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcellF F hF
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hcellF F' hF'
    obtain ⟨y, hydef⟩ : ∃ y : B →₀ ℝ, y = ∑ o ∈ R3.atoms χ e (pF F).1,
        (1 : ℝ) • CoxeterSystem.geometricRepresentation cs (pF F).2 (R3.MoOf χ e o) := ⟨_, rfl⟩
    have hyI : y ∈ R6.CellInt χ e (pF F).2 (pF F).1 :=
      T2CPAux.mem_cellInt.2 ⟨fun _ => 1, fun _ _ => one_pos, hydef⟩
    have hyF : y ∈ F := (Set.ext_iff.mp h4 y).mpr (T2CPAux.cellInt_sub χ e _ _ hyI)
    have hyS : y ∈ Submodule.span ℝ C := Submodule.subset_span (h5 hyF)
    have hsub' : R6.Cell χ e (pF F').2 (pF F').1 ⊆ Submodule.span ℝ C := fun x hx =>
      Submodule.subset_span (h5' ((Set.ext_iff.mp h4' x).mpr hx))
    obtain ⟨z, hzI, hyzI⟩ := hSp B W M cs hirr hcard χ e (pF F').1 u (pF F').2 (Submodule.span ℝ C) h1' h3'
      hsub' h6' y hyS
    have hzF' : z ∈ F' := (Set.ext_iff.mp h4' z).mpr (T2CPAux.cellInt_sub χ e _ _ hzI)
    have hyzF' : y + z ∈ F' := (Set.ext_iff.mp h4' _).mpr (T2CPAux.cellInt_sub χ e _ _ hyzI)
    obtain ⟨ey, fy⟩ := key F hF y hyF
    obtain ⟨ez, fz⟩ := key F' hF' z hzF'
    obtain ⟨eyz, fyz⟩ := key F' hF' (y + z) hyzF'
    have hc := hcon y hyS
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, neg_inj] at hc
    have hadd : f (CoxeterSystem.geometricRepresentation cs g⁻¹ y + CoxeterSystem.geometricRepresentation cs g⁻¹ z) =
        f (CoxeterSystem.geometricRepresentation cs g⁻¹ y) + f (CoxeterSystem.geometricRepresentation cs g⁻¹ z) := by
      have hm : CoxeterSystem.geometricRepresentation cs g⁻¹ y + CoxeterSystem.geometricRepresentation cs g⁻¹ z =
          CoxeterSystem.geometricRepresentation cs g⁻¹ (y + z) := (map_add _ _ _).symm
      rw [hm, fyz, fy, fz, map_add, map_add, ← hc]
    obtain ⟨S'', hS'', hx1, hx2⟩ := hf.2.2 _ _ hadd
    obtain ⟨k₂, hk₂, hz⟩ := T2CPAux.mem_cellInt.1 hzI
    obtain ⟨k₃, hk₃, hyz⟩ := T2CPAux.mem_cellInt.1 hyzI
    have hy' : CoxeterSystem.geometricRepresentation cs g⁻¹ y =
        ∑ o ∈ R3.atoms χ e (pF F).1, (1 : ℝ) • R3.MoOf χ e o := by
      rw [← ey, hydef]
      exact T2CPAux.pull_sum cs _ _ _ _
    have hz' : CoxeterSystem.geometricRepresentation cs g⁻¹ z =
        ∑ o ∈ R3.atoms χ e (pF F').1, k₂ o • R3.MoOf χ e o := by
      rw [← ez, hz]
      exact T2CPAux.pull_sum cs _ _ _ _
    have hyz' : CoxeterSystem.geometricRepresentation cs g⁻¹ (y + z) =
        ∑ o ∈ R3.atoms χ e (pF F').1, k₃ o • R3.MoOf χ e o := by
      rw [← eyz, hyz]
      exact T2CPAux.pull_sum cs _ _ _ _
    have hsub12 : (pF F).1 ⊆ (pF F').1 :=
      hSt B W M cs hirr hcard χ e (pF F).1 (pF F').1 S'' (fun _ => 1) k₂ k₃ h1 h1' hS''
        (fun _ _ => one_pos) hk₂ hk₃ (by rw [← hy']; exact T2CPAux.mem_lamCone.2 hx1)
        (by rw [← hz']; exact T2CPAux.mem_lamCone.2 hx2) (by rw [← hy', ← hz', ← hyz', map_add])
    have hat : R3.atoms χ e (pF F).1 = R3.atoms χ e (pF F').1 :=
      Finset.eq_of_subset_of_card_le (T2CPAux.atoms_mono χ e hsub12) (by rw [h6, h6'])
    have hS12 : (pF F).1 = (pF F').1 := by
      refine Finset.Subset.antisymm hsub12 (T2CPAux.sub_of_atoms χ e (HXR6.free_basic χ e h1).2.1 ?_)
      intro o ho
      rw [hat]
      exact ho
    exact hne ((hcellg F hF).trans (by rw [hS12]; exact (hcellg F' hF').symm))

end T2CP

namespace T2CP

open F26

private theorem hatEq : HatEq := by
  classical
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu S hfree g' hg' hre g hg y hy hgy
  obtain ⟨rg, -, -, hD⟩ := HXR6.Dq_char hirr hcard χ e hq
  obtain ⟨k, hk, hyk⟩ := T2CPAux.mem_cell.1 hy
  have hI : (∑ o ∈ R3.atoms χ e S, (1 : ℝ) • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) ∈
      R6.CellInt χ e g' S := T2CPAux.mem_cellInt.2 ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
  have hMo := (HXR6.cell_data hirr hcard χ e hq hu hfree hg' hre hI).2.2.2.2.2
  have hpull : CoxeterSystem.geometricRepresentation cs g'⁻¹ y = ∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o := by
    rw [hyk]
    exact T2CPAux.pull_sum cs _ _ _ _
  have hDq : CoxeterSystem.geometricRepresentation cs g'⁻¹ y ∈ R2.Dq χ e q := by
    rw [hpull]
    exact HXR6.Dq_sum hD _ _ _ hMo hk
  have hmul : g'⁻¹ * g ∈ R0B.Stab cs q := T2CPAux.stab_mul (T2CPAux.stab_inv hg') hg
  have h2 : CoxeterSystem.geometricRepresentation cs (g'⁻¹ * g) (CoxeterSystem.geometricRepresentation cs g⁻¹ y) =
      CoxeterSystem.geometricRepresentation cs g'⁻¹ y := by
    rw [HXR5.rep_mul, HXR5.rep_rep_inv]
  have h3 := HXR5.face_fix cs q (HXR6.Dq_isFan hirr hcard χ e hq) hmul hgy (by rw [h2]; exact hDq)
  rw [h2] at h3
  exact h3

end T2CP

namespace T2CP

open F26

private theorem moCone : MoCone := by
  classical
  intro B W _ M _ _ cs χ e S hfree o ho
  obtain ⟨-, hclo, -, -⟩ := HXR6.free_basic χ e hfree
  have ho' := ho
  unfold R3.atoms at ho'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ho'
  have hsub : ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]
      exact hb
    · rw [Finset.mem_singleton.mp h]
      exact hclo b hb
  refine T2CPAux.mem_lamCone.2 ⟨fun x => if x ∈ ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) then
      1 / (({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)).card : ℝ) else 0, ?_, ?_⟩
  · intro x _
    by_cases hx : x ∈ ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ))
    · simp only [hx, if_true]
      positivity
    · simp only [hx, if_false, le_refl]
  · unfold R3.MoOf
    rw [Finset.smul_sum]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]

private theorem cellCone : CellCone := by
  classical
  intro B W _ M _ _ cs χ e S g' hfree y hy
  obtain ⟨k, hk, hyk⟩ := T2CPAux.mem_cell.1 hy
  rw [hyk, T2CPAux.pull_sum]
  refine Finset.sum_induction _ (fun x => x ∈ G4.LamCone χ e S) ?_ ?_ ?_
  · intro a c ha hc
    obtain ⟨t1, h1, rfl⟩ := T2CPAux.mem_lamCone.1 ha
    obtain ⟨t2, h2, rfl⟩ := T2CPAux.mem_lamCone.1 hc
    refine T2CPAux.mem_lamCone.2 ⟨fun x => t1 x + t2 x, fun x hx => add_nonneg (h1 x hx) (h2 x hx), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => (add_smul _ _ _).symm)
  · exact T2CPAux.mem_lamCone.2 ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
  · intro o ho
    obtain ⟨t, ht, hteq⟩ := T2CPAux.mem_lamCone.1 (moCone B W M cs χ e S hfree o ho)
    refine T2CPAux.mem_lamCone.2 ⟨fun x => k o * t x, fun x hx => mul_nonneg (hk o ho) (ht x hx), ?_⟩
    rw [hteq, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun x _ => smul_smul _ _ _)

end T2CP

namespace T2CP

open F26

private theorem strict : Strict := by
  classical
  intro B W _ M _ _ cs hirr hcard χ e S₁ S₂ S'' k₁ k₂ k₃ hf1 hf2 hS'' hk1 hk2 hk3 hx1 hx2 hsum
  have hR3 := R3.unitProof_R3 B W M cs hirr hcard χ e
  have hc1 := hR3.2 S₁ k₁ hf1 hk1
  have hc2 := hR3.2 S₂ k₃ hf2 hk3
  obtain ⟨s1, hs1, he1⟩ := T2CPAux.mem_lamCone.1 hx1
  obtain ⟨s2, hs2, he2⟩ := T2CPAux.mem_lamCone.1 hx2
  have hF2 := F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e
  have supp : ∀ (x : B →₀ ℝ) (S : Finset (B →₀ ℝ)) (s : (B →₀ ℝ) → ℝ), (∀ b ∈ S'', 0 ≤ s b) →
      x = ∑ b ∈ S'', s b • E1.lamP (Glue.toF16 χ) e b → G4.IsCarrier χ e x S →
      S = S''.filter (fun b => 0 < s b) := by
    intro x S s hs hx hcar
    obtain ⟨hSg, t, ht, hxt⟩ := hcar
    have hT : S''.filter (fun b => 0 < s b) ∈ F16.gammaC (Glue.toF16 χ) :=
      HXG4eAux.gamma_mono (Glue.toF16 χ) hS'' (Finset.filter_subset _ _)
    have hsumT : ∑ b ∈ S''.filter (fun b => 0 < s b), s b • E1.lamP (Glue.toF16 χ) e b =
        ∑ b ∈ S'', s b • E1.lamP (Glue.toF16 χ) e b := by
      apply Finset.sum_filter_of_ne
      intro b hb hne
      rcases (hs b hb).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [← h, zero_smul]) hne
    exact (hF2.2 S hSg _ hT t s ht (fun b hb => (Finset.mem_filter.1 hb).2)
      (by rw [← hxt, hsumT, ← hx])).1
  have e1 := supp _ S₁ s1 hs1 he1 hc1
  have he3 : ∑ o ∈ R3.atoms χ e S₂, k₃ o • R3.MoOf χ e o =
      ∑ b ∈ S'', (s1 b + s2 b) • E1.lamP (Glue.toF16 χ) e b := by
    rw [← hsum, he1, he2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => (add_smul _ _ _).symm)
  have e3 := supp _ S₂ (fun b => s1 b + s2 b) (fun b hb => add_nonneg (hs1 b hb) (hs2 b hb)) he3 hc2
  intro b hb
  rw [e1] at hb
  rw [e3]
  obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
  exact Finset.mem_filter.2 ⟨hb1, add_pos_of_pos_of_nonneg hb2 (hs2 b hb1)⟩

end T2CP

namespace T2CP

open F26

private theorem span : Span := by
  classical
  intro B W _ M _ _ cs hirr hcard χ e S u g' P hfree hre hsub hcard' y hy
  have hR3 := R3.unitProof_R3 B W M cs hirr hcard χ e
  have hC0 : ∀ o ∈ R3.atoms χ e S, R3.MoOf χ e o ∈ R0.C0 χ e := by
    intro o ho
    obtain ⟨b, -, heq, hb, -⟩ := HXR6.atoms_basic χ e hfree hre o ho
    rw [heq]
    exact hb
  let v : R3.atoms χ e S → B →₀ ℝ := fun o => R3.MoOf χ e (o : Finset (B →₀ ℝ))
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hx0C : (∑ o ∈ R3.atoms χ e S, (1 : ℝ) • R3.MoOf χ e o) ∈ R0.C0 χ e :=
      HXR6.C0_sum χ e _ (R3.MoOf χ e) (fun _ => 1) hC0 (fun _ _ => zero_le_one)
    have hcar : G4.IsCarrier χ e (∑ o ∈ R3.atoms χ e S, (1 : ℝ) • R3.MoOf χ e o) S :=
      hR3.2 S (fun _ => 1) hfree (fun _ _ => one_pos)
    obtain ⟨-, k, -, -, huniq⟩ := hR3.1 _ hx0C S hcar
    let c' : Finset (B →₀ ℝ) → ℝ := fun o => if h : o ∈ R3.atoms χ e S then c ⟨o, h⟩ else 0
    have hz : ∑ o ∈ R3.atoms χ e S, c' o • R3.MoOf χ e o = 0 := by
      rw [← Finset.sum_coe_sort (R3.atoms χ e S), ← hc]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [c', dif_pos i.2, v]
    have hx : (∑ o ∈ R3.atoms χ e S, (1 : ℝ) • R3.MoOf χ e o) =
        ∑ o ∈ R3.atoms χ e S, (1 + c' o) • R3.MoOf χ e o := by
      simp only [add_smul, Finset.sum_add_distrib, hz, add_zero]
    have e1 := huniq (fun _ => 1) rfl i i.2
    have e2 := huniq (fun o => 1 + c' o) hx i i.2
    have h0 : c' i = 0 := by
      have e1' : (1 : ℝ) = k i := e1
      have e2' : 1 + c' i = k i := e2
      linarith
    simpa [c', i.2] using h0
  have hinj : LinearMap.ker (CoxeterSystem.geometricRepresentation cs g') = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    have h := congrArg (CoxeterSystem.geometricRepresentation cs g'⁻¹) hab
    rwa [T2CPAux.inv_rep, T2CPAux.inv_rep] at h
  have hliw := hli.map' (CoxeterSystem.geometricRepresentation cs g') hinj
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (CoxeterSystem.geometricRepresentation cs g' ∘ v))) =
      (R3.atoms χ e S).card := by
    rw [finrank_span_eq_card hliw]
    simp
  have hle : Submodule.span ℝ (Set.range (CoxeterSystem.geometricRepresentation cs g' ∘ v)) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    exact hsub (T2CPAux.vec_mem_cell χ e g' S o.2)
  have heqP := Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin, hcard'])
  have hyw : y ∈ Submodule.span ℝ (Set.range (CoxeterSystem.geometricRepresentation cs g' ∘ v)) := by
    rw [heqP]
    exact hy
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hyw
  let c' : Finset (B →₀ ℝ) → ℝ := fun o => if h : o ∈ R3.atoms χ e S then c ⟨o, h⟩ else 0
  have hyc : y = ∑ o ∈ R3.atoms χ e S, c' o • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) := by
    rw [← hc, ← Finset.sum_coe_sort (R3.atoms χ e S)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [c', dif_pos i.2, v, Function.comp_apply]
  refine ⟨∑ o ∈ R3.atoms χ e S, (|c' o| + 1) • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o),
    T2CPAux.mem_cellInt.2 ⟨fun o => |c' o| + 1, fun o _ => by positivity, rfl⟩,
    T2CPAux.mem_cellInt.2 ⟨fun o => c' o + (|c' o| + 1), fun o _ => by linarith [neg_abs_le (c' o)], ?_⟩⟩
  rw [hyc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun o _ => (add_smul _ _ _).symm)

end T2CP

private theorem T2C.unitProof_T2C : T2C.UNIT_T2C := by
  exact T2CP.unit_of_pieces T2CP.cellCone T2CP.hatEq T2CP.strict T2CP.span

end PaperOrder

open F26 T3Q

section Order

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
variable (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W)
variable (key : Set (B →₀ ℝ) → Finset (B →₀ ℝ) × W → ℝ) (D : Set (B →₀ ℝ))

/-- An earlier entry has at least the score of a later entry, and they are distinct. -/
private theorem earlier_facet {i j : ℕ} (hij : i < j) (hj : j < mm χ e q u key D) :
    key D (LF χ e q u key D j) ≤ key D (LF χ e q u key D i) ∧
      LF χ e q u key D i ≠ LF χ e q u key D j := by
  classical
  let l := facL χ e q u key D
  have hi : i < l.length := hij.trans hj
  have hj' : j < l.length := hj
  have hs : l.Pairwise (fun a b => key D b ≤ key D a) := by
    dsimp only [l, facL]
    rw [dif_pos (facS_finite χ e q u D)]
    let cmp := fun (a b : Finset (B →₀ ℝ) × W) => decide (key D b ≤ key D a)
    have ht : ∀ a b c, cmp a b → cmp b c → cmp a c := by
      simpa [cmp] using (fun a b c (h : key D b ≤ key D a) (h' : key D c ≤ key D b) => h'.trans h)
    have hall : ∀ a b, cmp a b || cmp b a := by
      simpa [cmp] using (fun a b => le_total (key D b) (key D a))
    simpa [cmp] using (List.pairwise_mergeSort (le := cmp) ht hall
      (facS_finite χ e q u D).toFinset.toList)
  have hn : l.Nodup := by
    dsimp only [l, facL]
    rw [dif_pos (facS_finite χ e q u D)]
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  change i < (facL χ e q u key D).length at hi
  change j < (facL χ e q u key D).length at hj'
  rw [LF, dif_pos hj', LF, dif_pos hi]
  exact ⟨List.pairwise_iff_getElem.mp hs i j hi hj' hij,
    List.pairwise_iff_getElem.mp hn i j hi hj' hij⟩

end Order

open BASEPT

/-- On a geometric facet, the positive coordinates of the base point pick out exactly
the cells outside the descent walls on which this facet strictly maximises the score. -/
private theorem tau_iff_strict_max {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {K : Finset (Finset E)} {Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)} (hs : Setting K Ws Ds Ls)
    {p : E} (hp : IsBase K Ws Ds Ls p) {φ : E → ℝ} {φF : Finset E → E →ₗ[ℝ] ℝ}
    (hk : IsKinked K Ws Ls φ φF) {F S : Finset E} (hF : FacetX K Ws Ls F) (hSF : S ⊆ F) :
    (∀ v, InTau p F v → v ∈ S) ↔ CellX K Ws Ls S ∧ ¬ InDescent Ds S ∧
      ∀ F', FacetX K Ws Ls F' → S ⊆ F' → F' ≠ F → φF F' p < φF F p := by
  obtain ⟨_, ha, hb, hc⟩ := BASEPT.unitProof_BASEPT.{0}
  have hτ := hb E K Ws Ds Ls hs p hp F hF S hSF
  constructor
  · intro h
    obtain ⟨hS, hnd, hn⟩ := hτ.mpr h
    exact ⟨hS, hnd, hc E K Ws Ds Ls hs p hp φ φF hk S hS hnd F hF hSF hn⟩
  · rintro ⟨hS, hnd, hm⟩
    obtain ⟨A, ⟨hA, hSA, hneg⟩, _⟩ := ha E K Ws Ds Ls hs p hp S hS hnd
    have hAF : A = F := by
      by_contra h
      exact (not_lt_of_gt (hm A hA hSA h))
        (hc E K Ws Ds Ls hs p hp φ φF hk S hS hnd A hA hSA hneg F hF hSF (Ne.symm h))
    exact hτ.mp ⟨hS, hnd, hAF ▸ hneg⟩

/-- The data of Section 12 on one component. The values of the linear pieces
at the same admissible point order every facet of that component. -/
private structure ComponentChart (E : Type) [AddCommGroup E] [Module ℝ E] where
  K : Finset (Finset E)
  Ws : Finset (E →ₗ[ℝ] ℝ)
  Ds : Finset (E →ₗ[ℝ] ℝ)
  Ls : Finset (E →ₗ[ℝ] ℝ)
  p : E
  φ : E → ℝ
  φF : Finset E → E →ₗ[ℝ] ℝ
  setting : Setting K Ws Ds Ls
  base : IsBase K Ws Ds Ls p
  kinked : IsKinked K Ws Ls φ φF

section Block

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
variable (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W)

local notation "V" => B →₀ ℝ
local notation "Face" => Finset (B →₀ ℝ) × W

private noncomputable def cellCenter (F : Face) : V :=
  ∑ o ∈ R3.atoms χ e F.1, (1 : ℝ) • CoxeterSystem.geometricRepresentation cs F.2 (R3.MoOf χ e o)

private theorem center_mem (F : Face) : cellCenter χ e F ∈ R6.CellInt χ e F.2 F.1 :=
  ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩

private noncomputable def component (C : Set V) (F : Face) : Set (B → ℝ) :=
  connectedComponentIn (Finsupp.lcoeFun (R := ℝ) (M := ℝ) '' T3R.T2AB2.NewIn χ e q C)
    (cellCenter χ e F : B → ℝ)

private theorem interior_new (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    {C : Set V} {F : Face} (hF : NewBF χ e q u F) (hC : R6.Cell χ e F.2 F.1 ⊆ C)
    {x : V} (hx : x ∈ R6.CellInt χ e F.2 F.1) : x ∈ T3R.T2AB2.NewIn χ e q C := by
  obtain ⟨⟨hf, hg, hr⟩, hn⟩ := hF
  obtain ⟨hhat, _, hcar, _⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu F.1 hf F.2 hg hr x hx
  exact ⟨hC (cellInt_sub' χ e _ _ hx), _, F.1, hhat, hcar, hn⟩

private theorem component_of_point (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    {C : Set V} {F : Face} (hF : NewBF χ e q u F) (hC : R6.Cell χ e F.2 F.1 ⊆ C)
    {x : V} (hx : x ∈ R6.Cell χ e F.2 F.1) (hxnew : x ∈ T3R.T2AB2.NewIn χ e q C) :
    connectedComponentIn ((fun z : V => (z : B → ℝ)) '' T3R.T2AB2.NewIn χ e q C) (x : B → ℝ) =
      component χ e q C F := by
  let y := cellCenter χ e F
  have hy : y ∈ R6.CellInt χ e F.2 F.1 := center_mem χ e F
  have hseg : segment ℝ x y ⊆ T3R.T2AB2.NewIn χ e q C := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rcases hb.eq_or_lt with rfl | hbpos
    · simpa [show a = 1 by linarith] using hxnew
    · apply interior_new χ e q u hirr hcard hq hu hF hC
      obtain ⟨f, hf, ex⟩ := mem_cell.mp hx
      obtain ⟨g, hg, ey⟩ := mem_cellInt.mp hy
      refine ⟨fun o => a * f o + b * g o, fun o ho =>
        add_pos_of_nonneg_of_pos (mul_nonneg ha (hf o ho)) (mul_pos hbpos (hg o ho)), ?_⟩
      rw [ex, ey, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by simp only [smul_smul, add_smul])
  let L : V →ₗ[ℝ] (B → ℝ) := Finsupp.lcoeFun
  have hconn := ((convex_segment x y).linear_image L).isPreconnected
  apply connectedComponentIn_eq
  exact hconn.subset_connectedComponentIn ⟨x, left_mem_segment ℝ x y, rfl⟩
    (Set.image_mono hseg) ⟨y, right_mem_segment ℝ x y, rfl⟩

/-- A new subface and any containing new facet lie in the same component. -/
private theorem component_of_subface (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    {C : Set V} {P F : Face} (hP : NewBF χ e q u P) (hF : NewBF χ e q u F)
    (hPF : T3.FaceLE χ e P F) (hC : R6.Cell χ e F.2 F.1 ⊆ C) :
    component χ e q C P = component χ e q C F := by
  have hpCell := cell_mono χ e hP.1.1.2.1 hPF
  exact component_of_point χ e q u hirr hcard hq hu hF hC
    (hpCell (cellInt_sub' χ e _ _ (center_mem χ e P)))
    (interior_new χ e q u hirr hcard hq hu hP (hpCell.trans hC) (center_mem χ e P))

open Classical in
/-- Use coordinates in the span of the chamber's chart cone.
The zero branch extends the map to atoms outside the chart. -/
private noncomputable def atomCoord (E : Submodule ℝ V) (g : W) (o : Finset V) : E :=
  let v := CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)
  if h : v ∈ E then ⟨v, h⟩ else 0

open Classical in
private noncomputable def coords (E : Submodule ℝ V) (F : Face) : Finset E :=
  (R3.atoms χ e F.1).image (atomCoord χ e E F.2)

private theorem coord_val {E : Submodule ℝ V} {F : Face} (hE : R6.Cell χ e F.2 F.1 ⊆ E)
    {o : Finset V} (ho : o ∈ R3.atoms χ e F.1) :
    (atomCoord χ e E F.2 o : V) = CoxeterSystem.geometricRepresentation cs F.2 (R3.MoOf χ e o) := by
  have hm : CoxeterSystem.geometricRepresentation cs F.2 (R3.MoOf χ e o) ∈ E :=
    hE (T3R.vec_mem_cell χ e _ _ ho)
  simp [atomCoord, hm]

private theorem coords_le_of_faceLE {E : Submodule ℝ V} {P F : Face}
    (hP : R0.IsFree χ e P.1) (hle : T3.FaceLE χ e P F) :
    coords χ e E P ⊆ coords χ e E F := by
  classical
  intro v hv
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hv
  have heq := T3Q.vec_eq χ e (fun b hb => hle.2 b (T3Q.atom_sub χ e hP.2.1 ho hb))
  exact Finset.mem_image.mpr ⟨o, T3Q.atoms_mono χ e hle.1 ho, by simp [atomCoord, heq]⟩

private theorem faceLE_of_coords_le {E : Submodule ℝ V} (hple : T3R.PLE χ e q u)
    {P F : Face} (hp : NewBF χ e q u P) (hf : NewBF χ e q u F)
    (hpE : R6.Cell χ e P.2 P.1 ⊆ E) (hfE : R6.Cell χ e F.2 F.1 ⊆ E)
    (hle : coords χ e E P ⊆ coords χ e E F) : T3.FaceLE χ e P F := by
  classical
  apply hple P F hp hf
  intro o ho
  have hm : atomCoord χ e E P.2 o ∈ coords χ e E P := Finset.mem_image_of_mem _ ho
  obtain ⟨o', ho', heq⟩ := Finset.mem_image.mp (hle hm)
  refine ⟨o', ho', ?_⟩
  rw [← coord_val χ e hpE ho, ← coord_val χ e hfE ho']
  exact congrArg Subtype.val heq.symm

private theorem facet_eq_of_mutual_le {D : Set V} {F G : Face}
    (hF : F ∈ FacS χ e q u D) (hG : G ∈ FacS χ e q u D)
    (hFG : T3.FaceLE χ e F G) (hGF : T3.FaceLE χ e G F) : F = G := by
  obtain ⟨S, g⟩ := F
  obtain ⟨T, h⟩ := G
  have hST : S = T := Finset.Subset.antisymm hFG.1 hGF.1
  subst T
  exact Prod.ext rfl (hF.2.1.trans ((canon_congr χ e q hFG.2).trans hG.2.1.symm))

private theorem tau_atoms_iff {E : Submodule ℝ V} (X : ComponentChart E) {F : Face}
    (hF : T3.IsBlockFace χ e q u F) (hE : R6.Cell χ e F.2 F.1 ⊆ E)
    {S : Finset V} (hS : S ⊆ F.1) :
    let A := coords χ e E F
    let T := (R3.atoms χ e F.1).filter
      (fun o => @decide (InTau X.p A (atomCoord χ e E F.2 o)) (Classical.propDecidable _))
    (T ⊆ R3.atoms χ e S) ↔ ∀ v, InTau X.p A v → v ∈ coords χ e E (S, F.2) := by
  classical
  dsimp only
  constructor
  · intro h v hv
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hv.1
    exact Finset.mem_image_of_mem _ (h (Finset.mem_filter.mpr ⟨ho, by simpa using hv⟩))
  · intro h o ho
    obtain ⟨hoF, hτ⟩ := Finset.mem_filter.mp ho
    obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp (h _ (of_decide_eq_true hτ))
    have haF := atoms_mono χ e hS ha
    have he : CoxeterSystem.geometricRepresentation cs F.2 (R3.MoOf χ e a) =
        CoxeterSystem.geometricRepresentation cs F.2 (R3.MoOf χ e o) := by
      rw [← coord_val χ e hE haF, ← coord_val χ e hE hoF]
      exact congrArg Subtype.val hea
    exact T3R.pinj_of χ e q u _ _ hF.1 hF.2.2 haF hoF he ▸ ha

/-- Geometric identifications needed over one chamber. The chart is chosen once
per component. Its facets are the vector sets of the listed block facets, and
new subfaces over this chamber are its cells outside the descent walls. -/
private structure ChamberCharts (D : Set V) (E : Submodule ℝ V) where
  chart : (F : Face) → F ∈ FacS χ e q u D → ComponentChart E
  inSpan : ∀ F (hF : F ∈ FacS χ e q u D), R6.Cell χ e F.2 F.1 ⊆ E
  facet : ∀ F (hF : F ∈ FacS χ e q u D), let X := chart F hF
    FacetX X.K X.Ws X.Ls (coords χ e E F)
  subface : ∀ F (hF : F ∈ FacS χ e q u D) (S : Finset V), S ⊆ F.1 →
    E3A.Flab (Glue.toF16 χ) e '' (S : Set V) = (S : Set V) →
    let X := chart F hF
    let s := coords χ e E (S, F.2)
    (R7.IsNew χ e q S ∧ kap χ e q u (S, F.2) = D) ↔ CellX X.K X.Ws X.Ls s ∧ ¬ InDescent X.Ds s
  common : ∀ F (hF : F ∈ FacS χ e q u D) G (hG : G ∈ FacS χ e q u D) P,
    NewBF χ e q u P → T3.FaceLE χ e P F → T3.FaceLE χ e P G → chart F hF = chart G hG
  liftFacet : ∀ F (hF : F ∈ FacS χ e q u D) P A, let X := chart F hF
    NewBF χ e q u P → T3.FaceLE χ e P F → kap χ e q u P = D →
    FacetX X.K X.Ws X.Ls A → coords χ e E P ⊆ A →
    ∃ (G : Face) (hG : G ∈ FacS χ e q u D), chart G hG = X ∧ coords χ e E G = A

/-- Interleaving different components does not affect the interval. Among facets
containing an eligible subface only the scores in its own chart are compared. -/
private theorem exists_key_of_charts (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    (charts : ∀ D ∈ Cs χ e q u, ∃ E : Submodule ℝ V, Nonempty (ChamberCharts χ e q u D E)) :
    ∃ key, G4I χ e q u key := by
  classical
  choose space cover using charts
  let atlas := fun D hD => Classical.choice (cover D hD)
  let key := fun (D : Set V) (F : Face) =>
    if hD : D ∈ Cs χ e q u then
      if hF : F ∈ FacS χ e q u D then
        let X := (atlas D hD).chart F hF
        X.φF (coords χ e (space D hD) F) X.p
      else 0
    else 0
  refine ⟨key, ?_⟩
  intro D hD j hj
  let E := space D hD
  let C := atlas D hD
  let F := LF χ e q u key D j
  have hF : F ∈ FacS χ e q u D := LF_mem χ e q u key D j hj
  let X := C.chart F hF
  let A := coords χ e E F
  have score (G : Face) (hG : G ∈ FacS χ e q u D) :
      key D G = (C.chart G hG).φF (coords χ e E G) (C.chart G hG).p := by
    simp only [key, dif_pos hD, dif_pos hG, E, C]
  have hA : FacetX X.K X.Ws X.Ls A := C.facet F hF
  have hple := T3R.ple_of hirr hcard χ e q hq u hu (T3R.pinj_of χ e q u)
  refine ⟨(R3.atoms χ e F.1).filter (fun o => decide (InTau X.p A (atomCoord χ e E F.2 o))),
    Finset.filter_subset _ _, ?_⟩
  intro S hSF hstable
  let P : Face := (S, F.2)
  let s := coords χ e E P
  have hP : T3.IsBlockFace χ e q u P := T3P.blockFace_sub χ e q u F S hF.1.1 hSF hstable
  have hPF : T3.FaceLE χ e P F := ⟨hSF, fun _ _ => rfl⟩
  have hsA : s ⊆ A := coords_le_of_faceLE χ e hP.1 hPF
  have hpE := (cell_mono χ e hstable hPF).trans (C.inSpan F hF)
  have sub := C.subface F hF S hSF hstable
  have hτ := tau_atoms_iff χ e q u X hF.1.1 (C.inSpan F hF) hSF
  constructor
  · rintro ⟨hn, hd, hearlier⟩
    obtain ⟨hs, hnd⟩ := sub.mp ⟨hn, hd⟩
    obtain ⟨A', ⟨hA', hsA', hneg⟩, _⟩ :=
      BASEPT.unitProof_BASEPT.2.1 E X.K X.Ws X.Ds X.Ls X.setting X.p X.base s hs hnd
    have heq : A' = A := by
      by_contra hne
      obtain ⟨G, hG, hXG, hcoords⟩ := C.liftFacet F hF P A' ⟨hP, hn⟩ hPF hd hA' hsA'
      have hPG := faceLE_of_coords_le χ e q u hple ⟨hP, hn⟩ hG.1 hpE (C.inSpan G hG)
        (show s ⊆ coords χ e E G by rw [hcoords]; exact hsA')
      have hlt : key D F < key D G := by
        rw [score F hF, score G hG, hXG, hcoords]
        exact BASEPT.unitProof_BASEPT.2.2.2 E X.K X.Ws X.Ds X.Ls X.setting X.p X.base _ _
          X.kinked s hs hnd A' hA' hsA' hneg A hA hsA (Ne.symm hne)
      obtain ⟨i, hi, hGi⟩ := mem_LF χ e q u key D (facS_finite χ e q u D) G hG
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hearlier i hij (hGi ▸ hPG)
      · exact (lt_irrefl _) (hGi ▸ hlt)
      · have hle := (earlier_facet χ e q u key D hji hi).1
        rw [hGi] at hle
        exact hlt.not_ge hle
    apply hτ.mpr
    exact (BASEPT.unitProof_BASEPT.2.2.1 E X.K X.Ws X.Ds X.Ls X.setting X.p X.base A hA s hsA).mp
      ⟨hs, hnd, heq ▸ hneg⟩
  · intro ht
    obtain ⟨hs, hnd, hmax⟩ := (tau_iff_strict_max X.setting X.base X.kinked hA hsA).mp (hτ.mp ht)
    obtain ⟨hn, hd⟩ := sub.mpr ⟨hs, hnd⟩
    refine ⟨hn, hd, ?_⟩
    intro i hij hPG
    let G := LF χ e q u key D i
    have hG : G ∈ FacS χ e q u D := LF_mem χ e q u key D i (hij.trans hj)
    have hXG : C.chart G hG = X := (C.common F hF G hG P ⟨hP, hn⟩ hPF hPG).symm
    have hAG := C.facet G hG
    change FacetX (C.chart G hG).K (C.chart G hG).Ws (C.chart G hG).Ls (coords χ e E G) at hAG
    rw [hXG] at hAG
    obtain ⟨hle, hGF⟩ := earlier_facet χ e q u key D hij hj
    have hne : coords χ e E G ≠ A := by
      intro h
      apply hGF
      apply facet_eq_of_mutual_le χ e q u hG hF
      · exact faceLE_of_coords_le χ e q u hple hG.1 hF.1 (C.inSpan G hG) (C.inSpan F hF) h.subset
      · exact faceLE_of_coords_le χ e q u hple hF.1 hG.1 (C.inSpan F hF) (C.inSpan G hG) h.symm.subset
    have hlt := hmax _ hAG (coords_le_of_faceLE χ e hP.1 hPG) hne
    change key D F ≤ key D G at hle
    rw [score F hF, score G hG, hXG] at hle
    exact hlt.not_ge hle

private theorem coord_inj {E : Submodule ℝ V} {F : Face} (hF : T3.IsBlockFace χ e q u F)
    (hE : R6.Cell χ e F.2 F.1 ⊆ E) :
    Set.InjOn (atomCoord χ e E F.2) (R3.atoms χ e F.1 : Set (Finset V)) := by
  intro a ha b hb he
  apply T3R.pinj_of χ e q u F.1 F.2 hF.1 hF.2.2 ha hb
  dsimp only
  rw [← coord_val χ e hE ha, ← coord_val χ e hE hb, he]

private theorem card_coords {E : Submodule ℝ V} {F : Face} (hF : T3.IsBlockFace χ e q u F)
    (hE : R6.Cell χ e F.2 F.1 ⊆ E) :
    (coords χ e E F).card = (R3.atoms χ e F.1).card := by
  classical
  unfold coords
  apply Finset.card_image_of_injOn
  exact coord_inj χ e q u hF hE

private theorem sum_coords {E : Submodule ℝ V} {F : Face} (hF : T3.IsBlockFace χ e q u F)
    (hE : R6.Cell χ e F.2 F.1 ⊆ E) :
    ∑ v ∈ coords χ e E F, (v : V) = cellCenter χ e F := by
  classical
  unfold coords cellCenter
  rw [Finset.sum_image (coord_inj χ e q u hF hE)]
  exact Finset.sum_congr rfl (fun o ho => by rw [one_smul]; exact coord_val χ e hE ho)

private theorem labels_of_coords_eq (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    {E : Submodule ℝ V} {P G : Face}
    (hp : T3.IsBlockFace χ e q u P) (hg : T3.IsBlockFace χ e q u G)
    (hpE : R6.Cell χ e P.2 P.1 ⊆ E) (hgE : R6.Cell χ e G.2 G.1 ⊆ E)
    (he : coords χ e E P = coords χ e E G) : P.1 = G.1 := by
  have hc : cellCenter χ e P = cellCenter χ e G := by
    rw [← sum_coords χ e q u hp hpE, ← sum_coords χ e q u hg hgE, he]
  have hy := center_mem χ e P
  obtain ⟨_, _, _, _, _, huniq⟩ :=
    R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu P.1 hp.1 P.2 hp.2.1 hp.2.2 _ hy
  exact (huniq G.1 hg.1 G.2 hg.2.1 hg.2.2 (hc ▸ center_mem χ e G)).1.symm

/-- Canonicalise a full-size block face over its nearest chamber without changing
its atoms or their vectors. -/
private theorem listed_representative (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    {D : Set V} {F : Face} (hF : NewBF χ e q u F) (hG : Good χ e q u F D)
    (hk : kap χ e q u F = D)
    (hc : (R3.atoms χ e F.1).card = (D3.chartRays χ e q u D).ncard) :
    ∃ G ∈ FacS χ e q u D, T3.FaceLE χ e F G ∧ T3.FaceLE χ e G F := by
  let g := canon χ e q F.1 F.2
  have hrep : g ∈ R0B.Stab cs q ∧ ∀ b ∈ F.1,
      CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b) =
      CoxeterSystem.geometricRepresentation cs F.2 (E1.lamP (Glue.toF16 χ) e b) :=
    Classical.epsilon_spec (p := fun g' : W => g' ∈ R0B.Stab cs q ∧ ∀ b ∈ F.1,
      CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
      CoxeterSystem.geometricRepresentation cs F.2 (E1.lamP (Glue.toF16 χ) e b))
      ⟨F.2, hF.1.2.1, fun _ _ => rfl⟩
  let G : Face := (F.1, g)
  have hg : NewBF χ e q u G := ⟨⟨hF.1.1, hrep.1,
    real_transfer χ e u hF.1.1.2.1 hrep.2 hF.1.2.2⟩, hF.2⟩
  have hgood (D' : Set V) : Good χ e q u G D' ↔ Good χ e q u F D' := by
    unfold Good
    rw [(cell_congr χ e hF.1.1.2.1 hrep.2).1]
  refine ⟨G, ⟨hg, (canon_congr χ e q hrep.2).symm, (kap_congr χ e q u G F hgood).trans hk,
    ⟨D, (hgood D).mpr hG⟩, hc, chart_of hirr hcard χ e q hq u hu G hg D ((hgood D).mpr hG)⟩,
    ⟨Finset.Subset.refl _, fun b hb => (hrep.2 b hb).symm⟩, Finset.Subset.refl _, hrep.2⟩

/-- Component form of the two geometric identifications. The first clause is
the cell description in Lemma 13.2(a), using the sum of the cell vectors as a
relative interior point. The second clause is the descent-wall test of step 1. -/
private def ComponentCells (D : Set V) : Prop :=
  let C := T3R.T2AB2.ConeD χ e q u D
  let E := Submodule.span ℝ C
  ∀ Y : Set (B → ℝ), (∃ F ∈ FacS χ e q u D, component χ e q C F = Y) →
    ∃ X : ComponentChart E,
      (∀ A, CellX X.K X.Ws X.Ls A ↔ ∃ P, NewBF χ e q u P ∧ R6.Cell χ e P.2 P.1 ⊆ C ∧
        component χ e q C P = Y ∧ coords χ e E P = A) ∧
      (∀ P, NewBF χ e q u P → R6.Cell χ e P.2 P.1 ⊆ C → component χ e q C P = Y →
        (kap χ e q u P = D ↔ ¬ InDescent X.Ds (coords χ e E P)))

private theorem charts_of_component_cells (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u) {D : Set V}
    (hdim : T3R.PDIM χ e q u) (hcell : T3R.PCELL χ e q u) (hX : ComponentCells χ e q u D) :
    Nonempty (ChamberCharts χ e q u D (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))) := by
  classical
  let C := T3R.T2AB2.ConeD χ e q u D
  let E := Submodule.span ℝ C
  let comp := component χ e q C
  let fcomp (F : Face) (hF : F ∈ FacS χ e q u D) :
      {Y // ∃ G ∈ FacS χ e q u D, comp G = Y} := ⟨comp F, F, hF, rfl⟩
  let chart (i : {Y // ∃ G ∈ FacS χ e q u D, comp G = Y}) := Classical.choose (hX i.1 i.2)
  have cells (F : Face) (hF : F ∈ FacS χ e q u D) :=
    (Classical.choose_spec (hX (fcomp F hF).1 (fcomp F hF).2)).1
  have descent (F : Face) (hF : F ∈ FacS χ e q u D) :=
    (Classical.choose_spec (hX (fcomp F hF).1 (fcomp F hF).2)).2
  have inC (F : Face) (hF : F ∈ FacS χ e q u D) : R6.Cell χ e F.2 F.1 ⊆ C := by
    have h := hcell F hF.1
    rwa [hF.2.2.1] at h
  have inE (F : Face) (hF : F ∈ FacS χ e q u D) : R6.Cell χ e F.2 F.1 ⊆ E :=
    (inC F hF).trans Submodule.subset_span
  have common (F : Face) (hF : F ∈ FacS χ e q u D) (G : Face) (hG : G ∈ FacS χ e q u D)
      (P : Face) (hp : NewBF χ e q u P) (hf : T3.FaceLE χ e P F) (hg : T3.FaceLE χ e P G) :
      chart (fcomp F hF) = chart (fcomp G hG) := by
    apply congrArg chart
    apply Subtype.ext
    exact (component_of_subface χ e q u hirr hcard hq hu hp hF.1 hf (inC F hF)).symm.trans
      (component_of_subface χ e q u hirr hcard hq hu hp hG.1 hg (inC G hG))
  have dimE (F : Face) (hF : F ∈ FacS χ e q u D) :
      Module.finrank ℝ E = (D3.chartRays χ e q u D).ncard := by
    have hd := hdim F hF.1
    rwa [hF.2.2.1] at hd
  refine ⟨⟨fun F hF => chart (fcomp F hF), inE, ?_, ?_, common, ?_⟩⟩
  · intro F hF
    refine ⟨(cells F hF _).mpr ⟨F, hF.1, inC F hF, rfl, rfl⟩, ?_⟩
    exact (card_coords χ e q u hF.1.1 (inE F hF)).trans
      (hF.2.2.2.2.1.trans (dimE F hF).symm)
  · intro F hF S hSF hstable
    let P : Face := (S, F.2)
    have hp := T3P.blockFace_sub χ e q u F S hF.1.1 hSF hstable
    have hPF : T3.FaceLE χ e P F := ⟨hSF, fun _ _ => rfl⟩
    have hpC : R6.Cell χ e P.2 P.1 ⊆ C := (cell_mono χ e hstable hPF).trans (inC F hF)
    have compEq (hn : R7.IsNew χ e q S) : comp P = comp F :=
      component_of_subface χ e q u hirr hcard hq hu ⟨hp, hn⟩ hF.1 hPF (inC F hF)
    constructor
    · rintro ⟨hn, hk⟩
      exact ⟨(cells F hF _).mpr ⟨P, ⟨hp, hn⟩, hpC, compEq hn, rfl⟩,
        (descent F hF P ⟨hp, hn⟩ hpC (compEq hn)).mp hk⟩
    · rintro ⟨hs, hnd⟩
      obtain ⟨G, hG, hGC, _, heq⟩ := (cells F hF _).mp hs
      have he := labels_of_coords_eq χ e q u hirr hcard hq hu hG.1 hp
        (hGC.trans Submodule.subset_span) (hpC.trans Submodule.subset_span) heq
      change G.1 = S at he
      have hn : R7.IsNew χ e q S := he ▸ hG.2
      exact ⟨hn, (descent F hF P ⟨hp, hn⟩ hpC (compEq hn)).mpr hnd⟩
  · intro F hF P A
    dsimp only
    intro hp hPF hk hA hSA
    obtain ⟨G, hG, hGC, _, he⟩ := (cells F hF _).mp hA.1
    have hGE : R6.Cell χ e G.2 G.1 ⊆ E := hGC.trans Submodule.subset_span
    have hPE := (cell_mono χ e hp.1.1.2.1 hPF).trans (inE F hF)
    have hPG := faceLE_of_coords_le χ e q u (T3R.ple_of hirr hcard χ e q hq u hu
      (T3R.pinj_of χ e q u)) hp hG hPE hGE (he ▸ hSA)
    have hD := (kap_spec χ e q u F hF.2.2.2.1).1.1
    rw [hF.2.2.1] at hD
    have hgood : Good χ e q u G D := ⟨hD, hGC.trans (T3R.coneD_sub χ e q u hD)⟩
    have hkG := T3R.kap_of_le χ e q u P G hp.1.1.2.1 hPG (g1a hirr hcard χ e q hq u hu P hp)
      (hk ▸ hgood)
    have hc := (card_coords χ e q u hG.1 hGE).symm.trans ((congrArg Finset.card he).trans
      (hA.2.trans (dimE F hF)))
    obtain ⟨G', hG', hgg', hg'g⟩ := listed_representative χ e q u hirr hcard hq hu hG hgood (hkG.trans hk) hc
    have hPG' : T3.FaceLE χ e P G' :=
      ⟨hPG.1.trans hgg'.1, fun b hb => (hPG.2 b hb).trans (hgg'.2 b (hPG.1 hb))⟩
    exact ⟨G', hG', common G' hG' F hF P hp hPG' hPF,
      (Finset.Subset.antisymm (coords_le_of_faceLE χ e hG'.1.1.1 hg'g)
        (coords_le_of_faceLE χ e hG.1.1 hgg')).trans he⟩

private theorem exists_key_of_component_cells (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    (hb : T3R.PB1 χ e q u) (hcl : T3R.PCL χ e q u)
    (h : ∀ D ∈ Cs χ e q u, ComponentCells χ e q u D) : ∃ key, G4I χ e q u key :=
  exists_key_of_charts χ e q u hirr hcard hq hu (fun D hD => ⟨_, charts_of_component_cells χ e q u
    hirr hcard hq hu (T3R.pdim_of hirr hcard χ e q hq u hu hb) (T3R.pcc_of hirr hcard χ e q hq u hu hcl)
    (h D hD)⟩)

private theorem isCellIn_iff {C : Set V} {P : Face} {E : Submodule ℝ V} (hCE : C ⊆ E) {A : Finset E} :
    T3R.T2AB2.IsCellIn χ e q u C P.1 P.2 A ↔ T3.IsBlockFace χ e q u P ∧
      R6.Cell χ e P.2 P.1 ⊆ C ∧ coords χ e E P = A := by
  classical
  have val_coords (hc : R6.Cell χ e P.2 P.1 ⊆ C) :
      (coords χ e E P).image (fun v : E => (v : V)) =
        (R3.atoms χ e P.1).image (fun o => CoxeterSystem.geometricRepresentation cs P.2 (R3.MoOf χ e o)) := by
    unfold coords
    rw [Finset.image_image]
    apply Finset.image_congr
    exact fun o ho => coord_val χ e (hc.trans hCE) ho
  constructor
  · rintro ⟨hf, hg, hr, hc, hv⟩
    refine ⟨⟨hf, hg, hr⟩, hc, ?_⟩
    apply Finset.image_injective (f := fun v : E => (v : V)) Subtype.val_injective
    exact (val_coords hc).trans hv.symm
  · rintro ⟨hp, hc, rfl⟩
    exact ⟨hp.1, hp.2.1, hp.2.2, hc, val_coords hc⟩

private theorem component_cell_description (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    (C : Set V) (E : Submodule ℝ V) (hCE : C ⊆ E) (F : Face)
    (K : Finset (Finset E)) (Ws Ls : Finset (E →ₗ[ℝ] ℝ))
    (hcx : ∀ A, CellX K Ws Ls A ↔ ∃ (S : Finset V) (g : W),
      T3R.T2AB2.IsCellIn χ e q u C S g A ∧ R7.IsNew χ e q S ∧
      (R6.CellInt χ e g S ∩ {y : V | y ∈ T3R.T2AB2.NewIn χ e q C ∧
        (y : B → ℝ) ∈ component χ e q C F}).Nonempty) :
    ∀ A, CellX K Ws Ls A ↔ ∃ P, NewBF χ e q u P ∧ R6.Cell χ e P.2 P.1 ⊆ C ∧
      component χ e q C P = component χ e q C F ∧ coords χ e E P = A := by
  intro A
  rw [hcx]
  constructor
  · rintro ⟨S, g, hci, hn, y, hyI, hynew, hycomp⟩
    obtain ⟨hp, hc, hA⟩ := (isCellIn_iff χ e q u (P := (S, g)) hCE).mp hci
    refine ⟨(S, g), ⟨hp, hn⟩, hc, ?_, hA⟩
    have hy := component_of_point χ e q u hirr hcard hq hu ⟨hp, hn⟩ hc (cellInt_sub' χ e g S hyI) hynew
    exact hy.symm.trans (connectedComponentIn_eq hycomp).symm
  · rintro ⟨P, hp, hc, hcomp, hA⟩
    have hy := center_mem χ e P
    have hn := interior_new χ e q u hirr hcard hq hu hp hc hy
    refine ⟨P.1, P.2, (isCellIn_iff χ e q u hCE).mpr ⟨hp.1, hc, hA⟩, hp.2, _, hy, hn, ?_⟩
    rw [← hcomp]
    exact mem_connectedComponentIn ⟨_, hn, rfl⟩

open T3R.T2AB2

/-- Reverse direction of the descent-wall test. A new cell assigned to an
earlier chamber and contained in this chart must lie on a descent wall. -/
private def EarlierWall (D : Set V) : Prop :=
  let C := T3R.T2AB2.ConeD χ e q u D
  let E := Submodule.span ℝ C
  ∀ (rv : Finset V), (∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R) →
    (∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R) →
    ∀ P, NewBF χ e q u P → R6.Cell χ e P.2 P.1 ⊆ C → kap χ e q u P ≠ D →
      ∃ (v : V) (w : E →ₗ[ℝ] ℝ), v ∈ rv ∧ IsCoordOf rv v w ∧
        IsDescentAt cs q u (baseCh cs q u) D v ∧ ∀ o ∈ R3.atoms χ e P.1, w (atomCoord χ e E P.2 o) = 0

/-- Lemma 13.2(c) in the vector-set presentation of Section 12. -/
private def ComponentOrder (D : Set V) : Prop :=
  let C := T3R.T2AB2.ConeD χ e q u D
  let E := Submodule.span ℝ C
  ∀ F ∈ FacS χ e q u D, ∀ (K : Finset (Finset E)) (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)),
    Setting K Ws Ds Ls →
    (fun y : E => (y : V)) '' Xset Ws Ls =
      {y : V | y ∈ NewIn χ e q C ∧ (y : B → ℝ) ∈ component χ e q C F} →
    (∀ A, CellX K Ws Ls A ↔ ∃ P, NewBF χ e q u P ∧ R6.Cell χ e P.2 P.1 ⊆ C ∧
      component χ e q C P = component χ e q C F ∧ coords χ e E P = A) →
    ∃ φ φF, IsKinked K Ws Ls φ φF

private theorem component_cells_of_section13 (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    (hab : T3R.T2AB2.UNIT_T2AB2) (hrays : T3R.PRV χ e q u) (hpg : T3R.PG χ e q u)
    (hcell : T3R.PCELL χ e q u) (hpnd : T3R.PND χ e q u) {D : Set V}
    (hw : EarlierWall χ e q u D) (ho : ComponentOrder χ e q u D) : ComponentCells χ e q u D := by
  classical
  intro Y hY
  obtain ⟨F, hF, rfl⟩ := hY
  let C := T3R.T2AB2.ConeD χ e q u D
  let E := Submodule.span ℝ C
  have hk := hF.2.2.1
  have hD := (kap_spec χ e q u F hF.2.2.2.1).1.1
  rw [hk] at hD
  have hb : D3.IsLChamber cs q u (baseCh cs q u) :=
    Classical.epsilon_spec (p := fun D => D3.IsLChamber cs q u D) ⟨_, hD⟩
  obtain ⟨rv, hrv, hone⟩ := hrays D hD
  obtain ⟨g, hg, hgC⟩ := hpg F hF.1
  have hFC := hcell F hF.1
  rw [hk] at hgC hFC
  have hy := center_mem χ e F
  have hnew := interior_new χ e q u hirr hcard hq hu hF.1 hFC hy
  have hcomp : (cellCenter χ e F : B → ℝ) ∈ component χ e q C F :=
    mem_connectedComponentIn ⟨_, hnew, rfl⟩
  have h := hab B W M cs hirr hcard χ e q hq u hu (baseCh cs q u) hb D hD rv hrv hone g hg hgC _ hnew
  dsimp only at h
  obtain ⟨_, _, _, Ws, Ds, Ls, K, hws, hds, _, _, ⟨hs, _, him, _, hcx, _⟩, p, hbase⟩ :=
    h ⟨F.1, F.2, hF.1.1.1, hF.1.2, hF.1.1.2.1, hF.1.1.2.2, _, ⟨hnew, hcomp⟩,
      cellInt_sub' χ e F.2 F.1 hy⟩
  have hcells := component_cell_description χ e q u hirr hcard hq hu C E Submodule.subset_span F K Ws Ls hcx
  obtain ⟨φ, φF, hφ⟩ := ho F hF K Ws Ds Ls hs him hcells
  refine ⟨⟨K, Ws, Ds, Ls, p, φ, φF, hs, hbase, hφ⟩, hcells, ?_⟩
  intro P hp hPC _
  constructor
  · rintro hD' ⟨w, hwd, hall⟩
    have hn := hpnd P hp
    rw [hD'] at hn
    obtain ⟨o, hoP, x, hx, hnonzero⟩ := hn rv hrv hone w ((hds w).mp hwd).2
    have he : x = atomCoord χ e E P.2 o := Subtype.ext
      (hx.trans (coord_val χ e (hPC.trans Submodule.subset_span) hoP).symm)
    exact hnonzero (he ▸ hall _ (Finset.mem_image_of_mem _ hoP))
  · intro hnd
    by_contra hne
    obtain ⟨v, w, hv, hcoord, hd, hzero⟩ := hw rv hrv hone P hp hPC hne
    apply hnd
    refine ⟨w, (hds w).mpr ⟨(hws w).mpr ⟨v, hv, hcoord⟩, v, hv, hcoord, hd⟩, ?_⟩
    intro x hx
    obtain ⟨o, hoP, rfl⟩ := Finset.mem_image.mp hx
    exact hzero o hoP

open private face_subset face_of_cone cone_mono rel_cone center_rel from Library.StepsL3s.Basept

private theorem cone_eq_iff {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {K : Finset (Finset E)} (hc : IsConeComplex K) {A B' : Finset E} (ha : A ∈ K) (hb : B' ∈ K) :
    Cone A = Cone B' ↔ A = B' := by
  constructor
  · intro he
    apply Finset.Subset.antisymm
    · exact face_subset hc ha hb (center_rel A) (he ▸ rel_cone (center_rel A))
    · exact face_subset hc hb ha (center_rel B') (he ▸ rel_cone (center_rel B'))
  · rintro rfl
    rfl

private theorem cone_inter {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {K : Finset (Finset E)} (hc : IsConeComplex K) {A B' I : Finset E} (ha : A ∈ K) (hb : B' ∈ K)
    (hm : ∀ v, v ∈ I ↔ v ∈ A ∧ v ∈ B') : Cone I = Cone A ∩ Cone B' := by
  have h1 : I ⊆ A := fun v hv => ((hm v).mp hv).1
  have h2 : I ⊆ B' := fun v hv => ((hm v).mp hv).2
  ext x
  constructor
  · intro hx
    exact ⟨cone_mono h1 hx, cone_mono h2 hx⟩
  · rintro ⟨hxA, hxB⟩
    obtain ⟨T, hTA, hxT⟩ := face_of_cone hxA
    have hTB := face_subset hc (hc.1 A ha T hTA) hb hxT hxB
    exact cone_mono (fun v hv => (hm v).mpr ⟨hTA hv, hTB hv⟩) (rel_cone hxT)

private theorem image_cone_coords {E : Submodule ℝ V} {P : Face} (hp : T3.IsBlockFace χ e q u P)
    (hE : R6.Cell χ e P.2 P.1 ⊆ E) :
    (fun v : E => (v : V)) '' Cone (coords χ e E P) = R6.Cell χ e P.2 P.1 := by
  classical
  let a := atomCoord χ e E P.2
  let O := R3.atoms χ e P.1
  have hinj : Set.InjOn a (O : Set (Finset V)) := coord_inj χ e q u hp hE
  have hsum (k : E → ℝ) :
      (↑(∑ v ∈ coords χ e E P, k v • v) : V) =
        ∑ o ∈ O, k (a o) • CoxeterSystem.geometricRepresentation cs P.2 (R3.MoOf χ e o) := by
    change E.subtype (∑ v ∈ O.image a, k v • v) = _
    rw [map_sum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun o ho => ?_)
    rw [map_smul]
    exact congrArg (fun v : V => k (a o) • v) (coord_val χ e hE ho)
  ext y
  constructor
  · rintro ⟨z, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨fun o => k (a o), fun o ho => hk _ (Finset.mem_image_of_mem _ ho), hsum k⟩
  · rintro ⟨f, hf, rfl⟩
    let k (v : E) := if h : ∃ o ∈ O, a o = v then f (Classical.choose h) else 0
    have hv (o) (ho : o ∈ O) : k (a o) = f o := by
      have hex : ∃ t ∈ O, a t = a o := ⟨o, ho, rfl⟩
      have hh := Classical.choose_spec hex
      simp only [k, dif_pos hex, hinj hh.1 ho hh.2]
    refine ⟨_, ⟨k, ?_, rfl⟩, (hsum k).trans ?_⟩
    · intro v h
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
      change 0 ≤ k (a o)
      rw [hv o ho]
      exact hf o ho
    · exact Finset.sum_congr rfl (fun o ho => by rw [hv o ho])

private theorem component_order (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    (hpg : T3R.PG χ e q u) (hcell : T3R.PCELL χ e q u) (D : Set V) :
    ComponentOrder χ e q u D := by
  classical
  let C := T3R.T2AB2.ConeD χ e q u D
  let E := Submodule.span ℝ C
  intro F hF K Ws Ds Ls hs him hcells
  let Y := {y : V | y ∈ NewIn χ e q C ∧ (y : B → ℝ) ∈ component χ e q C F}
  let ambient (A : Finset E) := (fun v : E => (v : V)) '' Cone A
  have hk := hF.2.2.1
  have hD := (kap_spec χ e q u F hF.2.2.2.1).1.1
  obtain ⟨g, hg, hgC⟩ := hpg F hF.1
  have hFC := hcell F hF.1
  rw [hk] at hgC hFC hD
  have hY (P : Face) (hp : NewBF χ e q u P) (hPC : R6.Cell χ e P.2 P.1 ⊆ C)
      (hcomp : component χ e q C P = component χ e q C F) : cellCenter χ e P ∈ Y := by
    have hn := interior_new χ e q u hirr hcard hq hu hp hPC (center_mem χ e P)
    refine ⟨hn, ?_⟩
    rw [← hcomp]
    exact mem_connectedComponentIn ⟨_, hn, rfl⟩
  have cell (A : Finset E) (hA : CellX K Ws Ls A) : PaperOrder.T2C.IsCellOf χ e q u C Y (ambient A) A.card := by
    obtain ⟨P, hp, hPC, hcmp, rfl⟩ := (hcells A).mp hA
    have hPE : R6.Cell χ e P.2 P.1 ⊆ E := hPC.trans Submodule.subset_span
    have he := image_cone_coords χ e q u hp.1 hPE
    exact ⟨P.1, P.2, hp.1.1, hp.1.2.1, hp.1.2.2, he, he.subset.trans hPC,
      ⟨_, center_mem χ e P, hY P hp hPC hcmp⟩, (card_coords χ e q u hp.1 hPE).symm⟩
  obtain ⟨f, hf⟩ := PaperOrder.exists_order_fn χ e
  let φ := fun y : V => -f (CoxeterSystem.geometricRepresentation cs g⁻¹ y)
  have h := PaperOrder.T2C.unitProof_T2C B W M cs hirr hcard χ e q hq u hu D hD g hg hgC
    (cellCenter χ e F) (hY F hF.1 hFC rfl).1
  dsimp only at h
  obtain ⟨hconc, ψ, hagree, hdiff⟩ := h ⟨F.1, F.2, hF.1.1.1, hF.1.2, hF.1.1.2.1, hF.1.1.2.2,
    _, hY F hF.1 hFC rfl, cellInt_sub' χ e _ _ (center_mem χ e F)⟩ f hf
  refine ⟨fun y : E => φ y, fun A => (ψ (ambient A)).comp E.subtype, ?_, ?_, ?_⟩
  · have hcv : Convex ℝ (Xset (E := E) Ws Ls) := by
      intro x hx y hy a b ha hb hab
      constructor
      · intro w hw
        simpa only [map_add, map_smul, smul_eq_mul] using
          add_nonneg (mul_nonneg ha (hx.1 w hw)) (mul_nonneg hb (hy.1 w hw))
      · intro l hl
        simp only [map_add, map_smul, smul_eq_mul]
        rcases ha.eq_or_lt with rfl | ha'
        · simpa [show b = 1 by linarith] using hy.2 l hl
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.2 l hl)) (mul_nonneg hb (hy.2 l hl).le)
    exact (hconc.comp_linearMap E.subtype).subset (fun _ _ => trivial) hcv
  · intro A hA y hy hyA
    have hyY := him ▸ Set.mem_image_of_mem (fun v : E => (v : V)) hy
    have hca := cell A hA.1
    rw [hA.2] at hca
    exact hagree _ hca y hyY ⟨y, hyA, rfl⟩
  · intro A B' hA hB hne hI hsize heq
    have hca := cell A hA.1
    have hcb := cell B' hB.1
    rw [hA.2] at hca
    rw [hB.2] at hcb
    have hcne : ambient A ≠ ambient B' := fun he =>
      hne ((cone_eq_iff hs.1 hA.1.1 hB.1.1).mp (Set.image_injective.mpr Subtype.val_injective he))
    have onWall {I : Finset E} (hcellI : CellX K Ws Ls I)
        (hcardI : I.card + 1 = Module.finrank ℝ E) (hm : ∀ v, v ∈ I ↔ v ∈ A ∧ v ∈ B') :
        ∃ m, PaperOrder.T2C.IsCellOf χ e q u C Y (ambient A ∩ ambient B') m ∧
          m + 1 = Module.finrank ℝ E := by
      have hcap : ambient I = ambient A ∩ ambient B' :=
        (congrArg (fun s : Set E => (fun v : E => (v : V)) '' s)
          (cone_inter hs.1 hA.1.1 hB.1.1 hm)).trans (Set.image_inter Subtype.val_injective)
      have hci := cell I hcellI
      rw [← hcap]
      exact ⟨_, hci, hcardI⟩
    have forFilter (d : DecidablePred (fun v : E => v ∈ B'))
        (hcI : CellX K Ws Ls (@Finset.filter E (fun v => v ∈ B') d A))
        (hnI : (@Finset.filter E (fun v => v ∈ B') d A).card + 1 = Module.finrank ℝ E) :=
      onWall hcI hnI (fun v => @Finset.mem_filter E (fun v => v ∈ B') d A v)
    obtain ⟨v, hv, hn⟩ := hdiff _ _ hca hcb hcne (forFilter _ hI hsize)
    exact hn (DFunLike.congr_fun heq (⟨v, hv⟩ : E))

private theorem exists_key_of_geometry (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    (hab : T3R.T2AB2.UNIT_T2AB2) (hb : T3R.PB1 χ e q u) (hg : T3R.PGD χ e q u)
    (hc : T3R.PCL χ e q u) (hn : T3R.PND χ e q u) (hw : ∀ D ∈ Cs χ e q u, EarlierWall χ e q u D) :
    ∃ key, G4I χ e q u key := by
  have hpg := T3R.pg_of_d hirr hcard χ e q hq u hu hg
  have hcell := T3R.pcc_of hirr hcard χ e q hq u hu hc
  exact exists_key_of_component_cells χ e q u hirr hcard hq hu hb hc (fun D hD =>
    component_cells_of_section13 χ e q u hirr hcard hq hu hab (T3R.prv_of χ e q u hb)
      hpg hcell hn (hw D hD) (component_order χ e q u hirr hcard hq hu hpg hcell D))

/-- A chamber is determined by the signs of one regular point relative to the restricted roots. -/
private theorem chamber_signs {D : Set V} (hD : D3.IsLChamber cs q u D) :
    ∃ d ∈ D, (∀ γ ∈ HyS cs q u, E1.formP M γ d ≠ 0) ∧ ∀ x : V,
      x ∈ D ↔ x ∈ R0B.Lfix cs u ∧ ∀ γ ∈ HyS cs q u, 0 ≤ E1.formP M γ d * E1.formP M γ x := by
  obtain ⟨⟨τ, ⟨d, hdL, hdτ⟩, rfl⟩, hdim⟩ := hD
  let D := R5.LFaceOf cs q u τ
  have hs : Submodule.span ℝ D = Submodule.span ℝ (R0B.Lfix cs u) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (fun _ hx => hx.1)) hdim
  have side (γ : V) (hγ : γ ∈ HyS cs q u) : τ γ = SignType.sign (E1.formP M γ d) :=
    (hdτ γ hγ.1 hγ.2).symm
  have hreg (γ : V) (hγ : γ ∈ HyS cs q u) : E1.formP M γ d ≠ 0 := by
    intro he
    let f : V →ₗ[ℝ] ℝ := (2 : ℝ) • F16.CoxeterMatrix.geometricForm M γ
    have hsub : Submodule.span ℝ D ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      intro x hx
      exact (hx.2 γ hγ.1 hγ.2).1 (by rw [side γ hγ, he, sign_zero])
    rw [hs] at hsub
    exact hγ.2 (fun x hx => hsub (Submodule.subset_span hx))
  have hchar (x : V) : x ∈ D ↔ x ∈ R0B.Lfix cs u ∧
      ∀ γ ∈ HyS cs q u, 0 ≤ E1.formP M γ d * E1.formP M γ x := by
    constructor
    · intro hx
      refine ⟨hx.1, fun γ hγ => ?_⟩
      have hh := hx.2 γ hγ.1 hγ.2
      rw [side γ hγ] at hh
      rcases lt_or_gt_of_ne (hreg γ hγ) with hn | hp
      · exact mul_nonneg_of_nonpos_of_nonpos hn.le (hh.2.2 (sign_neg hn))
      · exact mul_nonneg hp.le (hh.2.1 (sign_pos hp))
    · rintro ⟨hx, hh⟩
      refine ⟨hx, fun γ hγ hn => ?_⟩
      have hr : γ ∈ HyS cs q u := ⟨hγ, hn⟩
      rw [side γ hr]
      rcases lt_or_gt_of_ne (hreg γ hr) with h | h
      · simp only [sign_neg h]
        have hx' := nonpos_of_mul_nonneg_right (hh γ hr) h
        norm_num [hx']
      · simp only [sign_pos h]
        have hx' := nonneg_of_mul_nonneg_right (hh γ hr) h
        norm_num [hx']
  exact ⟨d, (hchar d).2 ⟨hdL, fun γ _ => mul_self_nonneg _⟩, hreg, hchar⟩

private def sepRoots (D : Set V) : Set V :=
  {γ | γ ∈ R0.PhiQ cs q ∧ ∃ x ∈ D, ∃ b ∈ baseCh cs q u, E1.formP M γ x * E1.formP M γ b < 0}

private theorem negative_centers {a b x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : 0 ≤ a * x) (hy : 0 ≤ b * y) (h : x * y < 0) : a * b < 0 := by
  grind [mul_nonneg_iff, mul_neg_iff]

private theorem sepRoots_signs {D : Set V} {d b : V}
    (hd : d ∈ D) (hb : b ∈ baseCh cs q u)
    (hr : ∀ γ ∈ HyS cs q u, E1.formP M γ d ≠ 0 ∧ E1.formP M γ b ≠ 0)
    (ch : ∀ x ∈ D, x ∈ R0B.Lfix cs u ∧ ∀ γ ∈ HyS cs q u, 0 ≤ E1.formP M γ d * E1.formP M γ x)
    (ba : ∀ x ∈ baseCh cs q u, ∀ γ ∈ HyS cs q u, 0 ≤ E1.formP M γ b * E1.formP M γ x) (γ : V) :
    γ ∈ sepRoots (cs := cs) q u D ↔ γ ∈ HyS cs q u ∧ E1.formP M γ d * E1.formP M γ b < 0 := by
  constructor
  · rintro ⟨hg, x, hx, y, hy, h⟩
    have hrγ : γ ∈ HyS cs q u := ⟨hg, fun hz => by
      rw [hz x (ch x hx).1, zero_mul] at h
      exact lt_irrefl _ h⟩
    exact ⟨hrγ, negative_centers (hr _ hrγ).1 (hr _ hrγ).2 ((ch _ hx).2 γ hrγ) (ba _ hy γ hrγ) h⟩
  · rintro ⟨hg, h⟩
    exact ⟨hg.1, d, hd, b, hb, h⟩

/-- A chamber other than the chosen minimum has a separating restricted root
whose hyperplane contains the entire cell. -/
private theorem separating_root_of_other {P : Face} {D : Set V} (hD : Good χ e q u P D)
    (hne : kap χ e q u P ≠ D) : ∃ γ ∈ sepRoots (cs := cs) q u D,
      ∀ x ∈ R6.Cell χ e P.2 P.1, E1.formP M γ x = 0 := by
  classical
  let D' := kap χ e q u P
  obtain ⟨hD', hmin⟩ := kap_spec χ e q u P ⟨D, hD⟩
  have hbCh : D3.IsLChamber cs q u (baseCh cs q u) :=
    Classical.epsilon_spec (p := fun A => D3.IsLChamber cs q u A) ⟨_, hD.1⟩
  obtain ⟨d, hd, hdr, hdx⟩ := chamber_signs q u hD.1
  obtain ⟨d', hd', hdr', hdx'⟩ := chamber_signs q u hD'.1
  obtain ⟨b, hb, hbr, hbx⟩ := chamber_signs q u hbCh
  let S := sepRoots (cs := cs) q u D
  let S' := sepRoots (cs := cs) q u D'
  have hS := sepRoots_signs q u hd hb (fun γ h => ⟨hdr γ h, hbr γ h⟩)
    (fun x h => (hdx x).1 h) (fun x h => ((hbx x).1 h).2)
  have hS' := sepRoots_signs q u hd' hb (fun γ h => ⟨hdr' γ h, hbr γ h⟩)
    (fun x h => (hdx' x).1 h) (fun x h => ((hbx x).1 h).2)
  by_contra! h
  have hsub : S ⊆ S' := by
    intro γ hγ
    obtain ⟨x, hx, hn⟩ := h γ hγ
    obtain ⟨hr, ht⟩ := (hS γ).1 hγ
    have ha := ((hdx x).1 (hD.2 hx)).2 γ hr
    have ha' := ((hdx' x).1 (hD'.2 hx)).2 γ hr
    have hr' := hdr' γ hr
    apply (hS' γ).2
    exact ⟨hr, by grind [mul_neg_iff, mul_nonneg_iff]⟩
  have hneq : S ≠ S' := by
    intro heq
    apply hne
    ext x
    rw [hdx' x, hdx x]
    have orient (γ : V) (hg : γ ∈ HyS cs q u) :
        (0 ≤ E1.formP M γ d' * E1.formP M γ x) ↔ 0 ≤ E1.formP M γ d * E1.formP M γ x := by
      have iffmem : γ ∈ S ↔ γ ∈ S' := heq ▸ Iff.rfl
      rw [show S = sepRoots (cs := cs) q u D from rfl,
        show S' = sepRoots (cs := cs) q u D' from rfl, hS γ, hS' γ,
        and_iff_right hg, and_iff_right hg] at iffmem
      have hr1 := hdr γ hg
      have hr2 := hdr' γ hg
      have hrb := hbr γ hg
      grind [mul_neg_iff, mul_nonneg_iff]
    exact and_congr_right (fun _ => forall_congr' (fun γ => forall_congr' (orient γ)))
  have hlt : sepC cs q u D < sepC cs q u D' :=
    Set.ncard_lt_ncard (lt_of_le_of_ne hsub hneq) ((roots_fin' cs).subset (fun γ hγ => hγ.1.1))
  have hindex := cix_lt cs q u (allCh_finite cs q u) hD.1
  have hmul := Nat.mul_le_mul_right ((AllCh cs q u).ncard + 1) (Nat.succ_le_of_lt hlt)
  have hmin' : sepN cs q u D' ≤ sepN cs q u D := hmin D hD
  unfold sepN at hmin'
  rw [Nat.succ_mul] at hmul
  omega

/-- Maximizing pairing with an interior point of the positive chamber moves a
vector into the closed chamber. Each violated inequality supplies a strictly
improving reflection in the stabilizer. -/
private theorem dominant_in_stabilizer (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) {d : V} (hd : d ∈ R0.VQ cs q) :
    ∃ h ∈ R0B.Stab cs q, CoxeterSystem.geometricRepresentation cs h d ∈ R2.Dq χ e q := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  let G := Finset.univ.filter (fun h : W => h ∈ R0B.Stab cs q)
  obtain ⟨ρ, _, _, hpos, hcone⟩ := (R2.unitProof_R2 B W M cs hirr hcard χ e q hq).1
  let form (h : W) := E1.formP M ρ (CoxeterSystem.geometricRepresentation cs h d)
  have hmem (g : W) : g ∈ G ↔ g ∈ R0B.Stab cs q := by simp [G]
  have h1 : (1 : W) ∈ R0B.Stab cs q := by
    change CoxeterSystem.geometricRepresentation cs 1 q = q
    simp
  obtain ⟨h, hh, hmax⟩ := G.exists_max_image form ⟨1, (hmem _).2 h1⟩
  have hg := (hmem _).1 hh
  refine ⟨h, hg, ?_⟩
  rw [hcone]
  refine ⟨HXR5.stab_VQ cs q hg hd, fun γ hγ => ?_⟩
  rw [hpos] at hγ
  obtain ⟨hroot, hposγ⟩ := hγ
  obtain ⟨r, hr⟩ := HXD3Lib.refl_elem q hroot
  have hrG : r ∈ R0B.Stab cs q := by
    change CoxeterSystem.geometricRepresentation cs r q = q
    rw [hr, HXD3Lib.refl_apply_root hroot.1, hroot.2, zero_smul, sub_zero]
  have hle := hmax (r * h) ((hmem _).2 (PaperOrder.T2CPAux.stab_mul hrG hg))
  change E1.formP M ρ (CoxeterSystem.geometricRepresentation cs (r*h) d) ≤
    E1.formP M ρ (CoxeterSystem.geometricRepresentation cs h d) at hle
  rw [HXR5.rep_mul, hr, HXD3Lib.refl_apply_root hroot.1, HXR5.fP_sub, HXR5.fP_smul,
    HXR5.fP_symm ρ γ] at hle
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤
    E1.formP M γ (CoxeterSystem.geometricRepresentation cs h d) * E1.formP M γ ρ) hposγ

private theorem chamber_to_Dq (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    {D : Set V} (hD : D3.IsLChamber cs q u D) :
    ∃ g ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs g⁻¹) '' D ⊆ R2.Dq χ e q := by
  obtain ⟨d, hd, hr, hx⟩ := chamber_signs q u hD
  obtain ⟨h, hh, hdom⟩ := dominant_in_stabilizer χ e q hirr hcard hq
    (HXR5.Lfix_sub_VQ cs q hu ((hx d).1 hd).1)
  refine ⟨h⁻¹, HXR5.stab_inv cs q hh, ?_⟩
  rw [inv_inv]
  obtain ⟨_, _, _, hpos, hcone⟩ := (R2.unitProof_R2 B W M cs hirr hcard χ e q hq).1
  rw [hcone] at hdom ⊢
  rintro _ ⟨x, hxd, rfl⟩
  obtain ⟨hxL, hxsign⟩ := (hx x).1 hxd
  refine ⟨HXR5.stab_VQ cs q hh (HXR5.Lfix_sub_VQ cs q hu hxL), fun γ hγ => ?_⟩
  have hdpos := hdom.2 γ hγ
  rw [HXR5.fP_rep_right] at hdpos ⊢
  let δ := CoxeterSystem.geometricRepresentation cs h⁻¹ γ
  have hδ : δ ∈ R0.PhiQ cs q := HXR5.stab_PhiQ cs q (HXR5.stab_inv cs q hh)
    (show γ ∈ R0.PhiQ cs q from (show γ ∈ {v | v ∈ R0.PhiQ cs q ∧ _} from hpos ▸ hγ).1)
  by_cases hzero : ∀ z ∈ R0B.Lfix cs u, E1.formP M δ z = 0
  · exact (hzero x hxL).ge
  · have hδh : δ ∈ HyS cs q u := ⟨hδ, hzero⟩
    exact nonneg_of_mul_nonneg_right (hxsign δ hδh) (lt_of_le_of_ne hdpos (hr δ hδh).symm)

private theorem pgd (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u) : T3R.PGD χ e q u := by
  intro P hP
  exact chamber_to_Dq χ e q u hirr hcard hq hu
    (kap_spec χ e q u P (g1a hirr hcard χ e q hq u hu P hP)).1.1

open HXBASEPTAux
open private coord_sum expand from Library.StepsL3s.Basept

private theorem cone_coord_nonneg {s : Finset V} (hi : Indep s) {v : V} (hv : v ∈ s) {x : V} (hx : x ∈ Cone s) :
    0 ≤ coord s v x := by
  obtain ⟨k, hk, rfl⟩ := hx
  rw [coord_sum hi hv]
  exact hk v hv

private theorem coord_on_gen {s : Finset V} (hi : Indep s) {v w : V} (hv : v ∈ s) (hw : w ∈ s) :
    coord s v w = if v = w then 1 else 0 := by
  classical
  have h := coord_sum hi hv (fun j => if j = w then (1 : ℝ) else 0)
  by_cases he : v = w <;> simpa [ite_smul, Finset.sum_ite_eq', hw, he] using h

private theorem gen_mem_cone {s : Finset V} {v : V} (hv : v ∈ s) : v ∈ Cone s := by
  classical
  refine ⟨fun j => if j = v then 1 else 0, fun _ _ => by positivity, ?_⟩
  simp [ite_smul, Finset.sum_ite_eq', hv]

private theorem faceAt_sub {C : Set V} (hC : R5.IsFanFace cs q C) {y : V} (hy : y ∈ C) :
    R6.FaceAt cs q y ⊆ C := by
  obtain ⟨σ, -, rfl⟩ := hC
  rintro z ⟨hzV, hz⟩
  refine ⟨hzV, fun γ hγ => ?_⟩
  obtain ⟨h0, hp, hn⟩ := hy.2 γ hγ
  obtain ⟨z0, zp, zn⟩ := hz γ hγ
  rcases lt_trichotomy (E1.formP M γ y) 0 with hl | he | hg
  · have hz' := zn (sign_neg hl)
    exact ⟨fun h => absurd (h0 h) hl.ne, fun h => absurd (hp h) (not_le.2 hl), fun _ => hz'⟩
  · have hs : SignType.sign (E1.formP M γ y) = 0 := by rw [he, sign_zero]
    have hz' := z0 hs
    exact ⟨fun _ => hz', fun _ => hz'.ge, fun _ => hz'.le⟩
  · have hz' := zp (sign_pos hg)
    exact ⟨fun h => absurd (h0 h) hg.ne', fun _ => hz', fun h => absurd (hn h) (not_le.2 hg)⟩

/-- Extend a segment in the minimal fan face a short distance past its defining point. -/
private theorem faceAt_back {y z : V} (hy : y ∈ R0.VQ cs q) (hz : z ∈ R6.FaceAt cs q y) :
    ∃ t : ℝ, 0 < t ∧ y + t • (-z) ∈ R6.FaceAt cs q y := by
  classical
  have hfin : {γ | γ ∈ R0.PhiQ cs q ∧ E1.formP M γ y ≠ 0}.Finite :=
    (roots_fin' cs).subset (fun _ h => h.1.1)
  obtain ⟨t, ht, hs⟩ := small_s hfin.toFinset (fun γ => E1.formP M γ y)
    (fun γ => E1.formP M γ (-z)) (fun _ h => (hfin.mem_toFinset.1 h).2)
  refine ⟨t, ht, (R0.VQ cs q).add_mem hy ((R0.VQ cs q).smul_mem t ((R0.VQ cs q).neg_mem hz.1)),
    fun γ hγ => ?_⟩
  by_cases h : E1.formP M γ y = 0
  · have hz0 := (hz.2 γ hγ).1 (by change SignType.sign (E1.formP M γ y) = 0; rw [h, sign_zero])
    rw [formP_comb, h, HXR5.fP_neg, hz0]
    norm_num
  · have he := hs γ (hfin.mem_toFinset.2 ⟨hγ, h⟩)
    rw [← formP_comb] at he
    change (SignType.sign (E1.formP M γ y) = 0 → _) ∧ (SignType.sign (E1.formP M γ y) = 1 → _) ∧
      (SignType.sign (E1.formP M γ y) = -1 → _)
    rw [← he]
    exact sign_conds _

private theorem ray_face_of_gen {s : Finset V} (hi : Indep s) (hC : R5.IsFanFace cs q (Cone s))
    {v : V} (hv : v ∈ s) : R6.FaceAt cs q v = T3R.rayOf v := by
  classical
  have hvC := gen_mem_cone hv
  have hvV := HXR5.fanFace_sub_VQ cs q hC hvC
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨t, ht, hback⟩ := faceAt_back q hvV hz
    have sub := faceAt_sub q hC hvC
    obtain ⟨f, hf, he⟩ := sub hz
    have off (w : V) (hw : w ∈ s) (hne : w ≠ v) : f w = 0 := by
      have hnn := cone_coord_nonneg hi hw (sub hback)
      rw [map_add, map_smul, map_neg, coord_on_gen hi hw hv, if_neg hne,
        he, coord_sum hi hw, smul_eq_mul] at hnn
      nlinarith [hf w hw]
    refine ⟨f v, hf v hv, he.trans (Finset.sum_eq_single v ?_ ?_)⟩
    · intro w hw hn
      rw [off w hw hn, zero_smul]
    · exact fun h => (h hv).elim
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(R0.VQ cs q).smul_mem _ hvV, fun γ hγ => ?_⟩
    have hh := sign_conds (E1.formP M γ v)
    rw [HXR5.fP_smul]
    exact ⟨fun h => by rw [hh.1 h, mul_zero], fun h => mul_nonneg ht (hh.2.1 h),
      fun h => mul_nonpos_of_nonneg_of_nonpos ht (hh.2.2 h)⟩

private theorem span_ray {v : V} : Submodule.span ℝ (T3R.rayOf v) = ℝ ∙ v := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · apply Submodule.span_mono
    exact Set.singleton_subset_iff.mpr ⟨1, zero_le_one, (one_smul _ _).symm⟩

private theorem pcl (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u) : T3R.PCL χ e q u := by
  classical
  intro P _ C hC hCD
  obtain ⟨hfan, hCL, g, hg, hDq, hC0⟩ := hC
  obtain ⟨s, hi, rfl⟩ := (R5.unitProof_R5 B W M cs hirr hcard χ e q hq u hu).2.2.2 C hfan hCL
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨s, f, fun v hv => ?_, hf, rfl⟩
  have hvC := gen_mem_cone hv
  have hvV := HXR5.fanFace_sub_VQ cs q hfan hvC
  have hsub := faceAt_sub q hfan hvC
  have hray := ray_face_of_gen q hi hfan hv
  refine Set.mem_sUnion.2 ⟨R6.FaceAt cs q v, ⟨hsub.trans hCD,
    ⟨⟨_, ⟨v, hvV, fun _ _ => rfl⟩, rfl⟩, hsub.trans hCL, g, hg, (Set.image_mono hsub).trans hDq,
      (Set.image_mono hsub).trans hC0⟩, ?_⟩, HXR5.self_mem cs q hvV (fun _ _ => rfl)⟩
  rw [hray, span_ray]
  exact finrank_span_singleton (T3R.g1_ne_zero hi hv)

private theorem fan_smul {R : Set V} (hR : R5.IsFanFace cs q R) {x : V} (hx : x ∈ R)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ R := by
  obtain ⟨σ, -, rfl⟩ := hR
  refine ⟨(R0.VQ cs q).smul_mem _ hx.1, fun γ hγ => ?_⟩
  obtain ⟨h0, hp, hn⟩ := hx.2 γ hγ
  rw [HXR5.fP_smul]
  exact ⟨fun h => by rw [h0 h, mul_zero], fun h => mul_nonneg ht (hp h),
    fun h => mul_nonpos_of_nonneg_of_nonpos ht (hn h)⟩

private theorem fan_summand {D R : Set V} (hD : R5.IsFanFace cs q D) (hR : R5.IsFanFace cs q R)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hs : x + y ∈ R) : x ∈ R := by
  obtain ⟨τ, -, rfl⟩ := hD
  obtain ⟨σ, -, rfl⟩ := hR
  refine ⟨hx.1, fun γ hγ => ?_⟩
  have ha := hx.2 γ hγ
  have hb := hy.2 γ hγ
  have hc := hs.2 γ hγ
  rw [HXR5.fP_add] at hc
  have hτ : τ γ = 0 ∨ τ γ = 1 ∨ τ γ = -1 := by cases τ γ <;> decide
  grind

private theorem ray_of_chamber_gen {D R : Set V} {s : Finset V} (hD : R5.IsFanFace cs q D)
    (hcone : D = Cone s) (hi : Indep s) (hRD : R ⊆ D) (hR : R5.IsFanFace cs q R)
    (hn : Module.finrank ℝ (Submodule.span ℝ R) = 1) : ∃ v ∈ s, R = T3R.rayOf v := by
  classical
  have hex : ∃ x ∈ R, x ≠ 0 := by
    by_contra! he
    have hbot : Submodule.span ℝ R = ⊥ := eq_bot_iff.mpr (Submodule.span_le.mpr he)
    rw [hbot, finrank_bot] at hn
    omega
  obtain ⟨x, hx, hx0⟩ := hex
  obtain ⟨f, hf, hsum⟩ := (show x ∈ Cone s from hcone ▸ hRD hx)
  obtain ⟨v, hv, hpos⟩ : ∃ v ∈ s, 0 < f v := by
    by_contra! he
    exact hx0 (hsum.trans (Finset.sum_eq_zero (fun j hj => by rw [le_antisymm (he j hj) (hf j hj), zero_smul])))
  have hvD : v ∈ D := hcone ▸ gen_mem_cone hv
  let rest := ∑ j ∈ s.erase v, f j • j
  have hrD : rest ∈ D := by
    rw [hcone]
    refine ⟨fun j => if j = v then 0 else f j, fun j hj => ?_, ?_⟩
    · change 0 ≤ if j = v then 0 else f j
      split_ifs <;> simp_all
    rw [← Finset.sum_erase_add _ _ hv]
    simp only [ite_true, zero_smul, add_zero, ↓reduceIte]
    exact Finset.sum_congr rfl (fun j hj => by simp [Finset.ne_of_mem_erase hj])
  have hvR : v ∈ R := by
    have he : f v • v + rest = x := by
      rw [hsum, add_comm, Finset.sum_erase_add _ _ hv]
    have hfv := fan_summand q hD hR (fan_smul q hD hvD hpos.le) hrD (he ▸ hx)
    simpa [smul_smul, hpos.ne'] using fan_smul q hR hfv (inv_nonneg.mpr hpos.le : 0 ≤ (f v)⁻¹)
  refine ⟨v, hv, Set.Subset.antisymm ?_ ?_⟩
  · have he : ℝ ∙ v = Submodule.span ℝ R := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.singleton_subset_iff.mpr hvR)) (by rw [hn, finrank_span_singleton (T3R.g1_ne_zero hi hv)])
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (he ▸ Submodule.subset_span hz)
    have hnn := cone_coord_nonneg hi hv (show a • v ∈ Cone s from hcone ▸ hRD hz)
    rw [map_smul, coord_on_gen hi hv hv, if_pos rfl, smul_eq_mul, mul_one] at hnn
    exact ⟨a, hnn, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact fan_smul q hR hvR ha

private theorem chamber_cone (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u) {D : Set V} (hD : D3.IsLChamber cs q u D) :
    R5.IsFanFace cs q D ∧ ∃ s : Finset V, Indep s ∧ D = Cone s := by
  obtain ⟨_, _, heq, hs⟩ := R5.unitProof_R5 B W M cs hirr hcard χ e q hq u hu
  have ⟨hfan, hL⟩ := (show D ∈ {C | R5.IsFanFace cs q C ∧ C ⊆ R0B.Lfix cs u}
    from heq ▸ hD.1)
  exact ⟨hfan, hs D hfan hL⟩

private theorem pb1 (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u) : T3R.PB1 χ e q u := by
  classical
  intro D hD
  obtain ⟨hfan, s, hi, heq⟩ := chamber_cone χ e q u hirr hcard hq hu hD
  let vs := s.filter (fun v => T3R.rayOf v ∈ D3.chartRays χ e q u D)
  have hsub : vs ⊆ s := Finset.filter_subset _ _
  refine ⟨vs, hi.comp (Set.inclusion (show (vs : Set V) ⊆ s from hsub)) (Set.inclusion_injective _), ?_⟩
  ext R
  constructor
  · intro hR
    obtain ⟨v, hv, rfl⟩ := ray_of_chamber_gen q hfan heq hi hR.1 hR.2.1.1 hR.2.2
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hR⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2

private theorem regular_is_chamber {x : V} (hxL : x ∈ R0B.Lfix cs u)
    (hxne : ∀ γ ∈ HyS cs q u, E1.formP M γ x ≠ 0) :
    D3.IsLChamber cs q u (R5.LFaceOf cs q u (fun γ => SignType.sign (E1.formP M γ x))) := by
  classical
  let τ : V → SignType := fun γ => SignType.sign (E1.formP M γ x)
  have hHy : (HyS cs q u).Finite := (roots_fin' cs).subset (fun γ hγ => hγ.1.1)
  have hxD : x ∈ R5.LFaceOf cs q u τ := ⟨hxL, fun γ _ _ => sign_conds _⟩
  refine ⟨⟨τ, ⟨x, hxL, fun γ _ _ => rfl⟩, rfl⟩, ?_⟩
  have hspan : Submodule.span ℝ (R5.LFaceOf cs q u τ) = Submodule.span ℝ (R0B.Lfix cs u) := by
    apply le_antisymm
    · apply Submodule.span_mono
      intro z hz
      simp only [R5.LFaceOf, Set.mem_setOf_eq] at hz
      exact hz.1
    · rw [Submodule.span_le]
      intro w hw
      obtain ⟨s, hspos, hs⟩ := small_s hHy.toFinset (fun γ => E1.formP M γ x) (fun γ => E1.formP M γ w)
        (fun γ hγ => hxne γ ((Set.Finite.mem_toFinset hHy).1 hγ))
      have hxsw : x + s • w ∈ R5.LFaceOf cs q u τ := by
        simp only [R5.LFaceOf, Set.mem_setOf_eq]
        refine ⟨lfix_comb hxL hw s, fun γ hγ hn => ?_⟩
        have hs1 := hs γ ((Set.Finite.mem_toFinset hHy).2 ⟨hγ, hn⟩)
        rw [← formP_comb] at hs1
        show (SignType.sign (E1.formP M γ x) = 0 → _) ∧ (SignType.sign (E1.formP M γ x) = 1 → _) ∧
          (SignType.sign (E1.formP M γ x) = -1 → _)
        rw [← hs1]
        exact sign_conds _
      have hs0 : s ≠ 0 := ne_of_gt hspos
      have hw' : w = s⁻¹ • ((x + s • w) - x) := by
        simp [hs0]
      rw [hw']
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hxsw) (Submodule.subset_span hxD))
  rw [hspan]

/-- Perturb the cell center toward a regular point of the base chamber. The chamber
so obtained has the base sign at every hyperplane containing the center. -/
private theorem kap_separates_center (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    {P : Face} (hP : NewBF χ e q u P) {γ : V} (hγ : γ ∈ sepRoots (cs := cs) q u (kap χ e q u P)) :
    E1.formP M γ (cellCenter χ e P) ≠ 0 := by
  classical
  let y := cellCenter χ e P
  have hyI := center_mem χ e P
  have hyC := cellInt_sub' χ e P.2 P.1 hyI
  have hgeom := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu P.1 hP.1.1 P.2 hP.1.2.1 hP.1.2.2 y hyI
  have hCL := hgeom.2.2.2.1.2.1
  have hcell := hgeom.2.2.2.2.1
  have hyL : y ∈ R0B.Lfix cs u := hCL (hcell hyC)
  have hbCh : D3.IsLChamber cs q u (baseCh cs q u) :=
    Classical.epsilon_spec (p := fun A => D3.IsLChamber cs q u A)
      ⟨_, (kap_spec χ e q u P (g1a hirr hcard χ e q hq u hu P hP)).1.1⟩
  obtain ⟨b, hb, hbr, hbx⟩ := chamber_signs q u hbCh
  have hHy : (HyS cs q u).Finite := (roots_fin' cs).subset (fun _ h => h.1.1)
  obtain ⟨t, ht, htγ⟩ := small_t hHy.toFinset (fun δ => E1.formP M δ y) (fun δ => E1.formP M δ b)
    (fun δ hδ => hbr δ (hHy.mem_toFinset.1 hδ))
  let x := y + t • b
  let D := R5.LFaceOf cs q u (fun δ => SignType.sign (E1.formP M δ x))
  have hxL : x ∈ R0B.Lfix cs u := lfix_comb hyL ((hbx b).1 hb).1 t
  have hstep (δ : V) (hδ : δ ∈ HyS cs q u) : E1.formP M δ x ≠ 0 ∧
      (E1.formP M δ y ≠ 0 → SignType.sign (E1.formP M δ x) = SignType.sign (E1.formP M δ y)) := by
    simpa only [x, formP_comb] using htγ δ (hHy.mem_toFinset.2 hδ)
  have hD : Good χ e q u P D := by
    refine ⟨regular_is_chamber q u hxL (fun δ hδ => (hstep δ hδ).1), fun z hz => ?_⟩
    have hf := hcell hz
    refine ⟨hCL hf, fun δ hδ hn => ?_⟩
    have hsign := hf.2 δ hδ
    by_cases hy0 : E1.formP M δ y = 0
    · have hz0 := hsign.1 (by change SignType.sign (E1.formP M δ y) = 0; rw [hy0, sign_zero])
      exact ⟨fun _ => hz0, fun _ => hz0.ge, fun _ => hz0.le⟩
    · change (SignType.sign (E1.formP M δ x) = 0 → _) ∧ (SignType.sign (E1.formP M δ x) = 1 → _) ∧
        (SignType.sign (E1.formP M δ x) = -1 → _)
      rw [(hstep δ ⟨hδ, hn⟩).2 hy0]
      exact hsign
  have clean (δ : V) (hδ : δ ∈ sepRoots (cs := cs) q u D) : E1.formP M δ y ≠ 0 := by
    obtain ⟨hg, z, hz, b', hb', hneg⟩ := hδ
    have hr : δ ∈ HyS cs q u := ⟨hg, fun he => by simpa [he z hz.1] using hneg⟩
    have hprod := ((hbx b').1 hb').2 δ hr
    have hsign := hz.2 δ hg hr.2
    intro hz0
    have he : E1.formP M δ x = t * E1.formP M δ b := by simp [x, formP_comb, hz0]
    rcases lt_or_gt_of_ne (hbr δ hr) with hn | hp
    · have hzn := hsign.2.2 (sign_neg (he ▸ mul_neg_of_pos_of_neg ht hn))
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hzn (nonpos_of_mul_nonneg_right hprod hn))) hneg
    · have hzp := hsign.2.1 (sign_pos (he ▸ mul_pos ht hp))
      exact (not_lt_of_ge (mul_nonneg hzp (nonneg_of_mul_nonneg_right hprod hp))) hneg
  have hkap : kap χ e q u P = D := by
    by_contra hn
    obtain ⟨δ, hδ, hz⟩ := separating_root_of_other χ e q u hD hn
    exact clean δ hδ (hz y hyC)
  exact clean γ (hkap ▸ hγ)

private theorem point_mem_coneD {D R : Set V} (hR : R ∈ D3.chartRays χ e q u D) {v : V} (hv : v ∈ R) :
    v ∈ ConeD χ e q u D := by
  classical
  refine ⟨{v}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
  simpa only [Finset.coe_singleton] using Set.singleton_subset_iff.mpr (Set.mem_sUnion.mpr ⟨R, hR, hv⟩)

private theorem coord_detects_descent (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u) {D : Set V} {rv : Finset V}
    (hrv : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R)
    (hone : ∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R)
    {v γ : V} (hv : v ∈ rv) {w : Submodule.span ℝ (ConeD χ e q u D) →ₗ[ℝ] ℝ}
    (hw : IsCoordOf rv v w)
    (hoff : ∀ R, IsRayOf cs q u D R → v ∉ R → ∀ x ∈ R, E1.formP M γ x = 0)
    {x : V} (hx : x ∈ ConeD χ e q u D) :
    E1.formP M γ x = E1.formP M γ v * w ⟨x, Submodule.subset_span hx⟩ := by
  classical
  let E := Submodule.span ℝ (ConeD χ e q u D)
  let l : V →ₗ[ℝ] ℝ := (2 : ℝ) • F16.CoxeterMatrix.geometricForm M γ
  let lift (y : V) : E := if h : y ∈ E then ⟨y, h⟩ else 0
  have lift_val {y : V} (hy : y ∈ E) : (lift y : V) = y := by simp [lift, hy]
  have ray_eq := (R5.unitProof_R5 B W M cs hirr hcard χ e q hq u hu).2.2.1
  have at_gen (j : V) (hj : j ∈ rv) : l j = l v * w (lift j) := by
    obtain ⟨R, hR, hjR⟩ := (hrv j hj).2
    have hjC := point_mem_coneD χ e q u hR hjR
    have hcoord := hw (lift j) j hj (lift_val (Submodule.subset_span hjC))
    rw [hcoord]
    by_cases he : j = v
    · simp [he]
    · rw [if_neg he, mul_zero]
      have hrL : R ∈ {C | R5.IsLFace cs q u C} := ray_eq ▸
        (show R ∈ {C | R5.IsFanFace cs q C ∧ C ⊆ R0B.Lfix cs u} from ⟨hR.2.1.1, hR.2.1.2.1⟩)
      apply hoff R ⟨hR.1, hrL, hR.2.2⟩ _ j hjR
      intro hvR
      exact he ((hone R hR).unique ⟨hj, hjR⟩ ⟨hv, hvR⟩)
  have ray (z : V) (hz : z ∈ ⋃₀ D3.chartRays χ e q u D) : l z = l v * w (lift z) := by
    obtain ⟨R, hR, hzR⟩ := Set.mem_sUnion.mp hz
    obtain ⟨a, ⟨ha, haR⟩, _⟩ := hone R hR
    have hs : ℝ ∙ a = Submodule.span ℝ R := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.singleton_subset_iff.mpr haR)) (by rw [finrank_span_singleton (hrv a ha).1, hR.2.2])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hs ▸ Submodule.subset_span hzR)
    have he : lift z = c • lift a := Subtype.ext (by
      rw [lift_val (Submodule.subset_span (point_mem_coneD χ e q u hR hzR)), Submodule.coe_smul_of_tower,
        lift_val (Submodule.subset_span (point_mem_coneD χ e q u hR haR)), hc])
    rw [he, ← hc, map_smul, map_smul, at_gen a ha]
    simp only [smul_eq_mul]
    ring
  obtain ⟨s, k, hs, -, hsum⟩ := id hx
  have he : (⟨x, Submodule.subset_span hx⟩ : E) = ∑ j ∈ s, k j • lift j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    refine hsum.trans (Finset.sum_congr rfl (fun j hj => ?_))
    obtain ⟨R, hR, hjR⟩ := Set.mem_sUnion.mp (hs hj)
    simp only [Submodule.coe_smul_of_tower, lift_val (Submodule.subset_span (point_mem_coneD χ e q u hR hjR))]
  change l x = l v * w _
  rw [he, hsum]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z hz => by rw [ray z (hs hz)]; ring)

private theorem pnd (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u) : T3R.PND χ e q u := by
  classical
  intro P hP rv hrv hone w
  rintro ⟨v, hv, hw, γ, hγ, hoff, b, hb, hneg⟩
  let D := kap χ e q u P
  obtain ⟨R, hR, hvR⟩ := (hrv v hv).2
  have hsep : γ ∈ sepRoots (cs := cs) q u D := ⟨hγ, v, hR.1 hvR, b, hb, hneg⟩
  have hn := kap_separates_center χ e q u hirr hcard hq hu hP hsep
  have hcell := T3R.pcc_of hirr hcard χ e q hq u hu (pcl χ e q u hirr hcard hq hu) P hP
  let l : V →ₗ[ℝ] ℝ := (2 : ℝ) • F16.CoxeterMatrix.geometricForm M γ
  by_contra! he
  apply hn
  change l (cellCenter χ e P) = 0
  rw [cellCenter, map_sum]
  refine Finset.sum_eq_zero (fun o ho => ?_)
  rw [one_smul]
  have hC := hcell (T3R.vec_mem_cell χ e P.2 P.1 ho)
  have h := coord_detects_descent χ e q u hirr hcard hq hu hrv hone hv hw hoff hC
  rw [he o ho ⟨_, Submodule.subset_span hC⟩ rfl, mul_zero] at h
  exact h

private theorem span_cone_eq {s : Finset V} : Submodule.span ℝ (Cone s) = Vspan s := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, _, rfl⟩
    exact Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span hj))
  · exact Submodule.span_mono (fun _ hj => gen_mem_cone hj)

private theorem chamber_spans {D : Set V} (hD : D3.IsLChamber cs q u D) :
    Submodule.span ℝ D = Submodule.span ℝ (R0B.Lfix cs u) := by
  obtain ⟨⟨τ, _, rfl⟩, hn⟩ := hD
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (fun _ hx => hx.1)) hn

private theorem fan_same_side {D : Set V} (hD : R5.IsFanFace cs q D) {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    {γ : V} (hr : γ ∈ R0.PhiQ cs q) : 0 ≤ E1.formP M γ x * E1.formP M γ y := by
  obtain ⟨τ, _, rfl⟩ := hD
  have hx' := hx.2 γ hr
  have hy' := hy.2 γ hr
  have hτ : τ γ = 0 ∨ τ γ = 1 ∨ τ γ = -1 := by cases τ γ <;> decide
  grind [mul_nonneg_iff]

/-- Every coordinate hyperplane of a simplicial chamber is cut out by an actual
root. Use the sum of the other generators as a relative interior point of the wall. -/
private theorem wall_normal {s : Finset V} (hi : Indep s) (hfan : R5.IsFanFace cs q (Cone s))
    {v : V} (hv : v ∈ s) : ∃ δ ∈ R0.PhiQ cs q, E1.formP M δ v ≠ 0 ∧
      ∀ x ∈ Vspan s, E1.formP M δ x = (coord s v x) * E1.formP M δ v := by
  classical
  let a (j : V) : ℝ := if j = v then 0 else 1
  let y := ∑ j ∈ s, a j • j
  have hyC : y ∈ Cone s := ⟨a, fun j _ => by dsimp [a]; split_ifs <;> norm_num, rfl⟩
  have hvC := gen_mem_cone hv
  have hyV := HXR5.fanFace_sub_VQ cs q hfan hyC
  have hvV := HXR5.fanFace_sub_VQ cs q hfan hvC
  have hnot : v ∉ R6.FaceAt cs q y := by
    intro h
    obtain ⟨t, ht, hb⟩ := faceAt_back q hyV h
    have hn := cone_coord_nonneg hi hv (faceAt_sub q hfan hyC hb)
    simp only [map_add, map_smul, map_neg, smul_eq_mul, y, coord_sum hi hv, a, coord_on_gen hi hv hv,
      ↓reduceIte] at hn
    linarith
  obtain ⟨δ, hδ, hy0, hv0⟩ : ∃ δ ∈ R0.PhiQ cs q, E1.formP M δ y = 0 ∧ E1.formP M δ v ≠ 0 := by
    by_contra! hn
    apply hnot
    refine ⟨hvV, fun δ hδ => ?_⟩
    have hnn := fan_same_side q hfan hyC hvC hδ
    exact ⟨fun h => hn δ hδ (sign_eq_zero_iff.mp h),
      fun h => nonneg_of_mul_nonneg_right hnn (sign_eq_one_iff.mp h),
      fun h => nonpos_of_mul_nonneg_right hnn (sign_eq_neg_one_iff.mp h)⟩
  let l : V →ₗ[ℝ] ℝ := (2 : ℝ) • F16.CoxeterMatrix.geometricForm M δ
  have hy' : l y = 0 := hy0
  have htotal : ∑ j ∈ s, a j * (l v * l j) = 0 := by
    calc
      _ = l v * l y := by simp only [y, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = 0 := by rw [hy', mul_zero]
  have hoff (j : V) (hj : j ∈ s) (hne : j ≠ v) : l j = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (s := s) (f := fun k => a k * (l v * l k))
      (fun k hk => mul_nonneg (show 0 ≤ a k by dsimp [a]; split_ifs <;> norm_num)
        (fan_same_side q hfan hvC (gen_mem_cone hk) hδ))).mp htotal j hj
    simpa [a, hne, show l v ≠ 0 from hv0] using h
  refine ⟨δ, hδ, hv0, fun x hx => ?_⟩
  change l x = coord s v x * l v
  calc
    _ = ∑ j ∈ s, coord s j x * l j := by
      conv_lhs => rw [expand hi hx]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := Finset.sum_eq_single v (fun j hj hn => by rw [hoff j hj hn, mul_zero]) (fun hn => (hn hv).elim)

private theorem separating_coordinate {D : Set V} (hD : D3.IsLChamber cs q u D) (hfan : R5.IsFanFace cs q D)
    {s : Finset V} (hi : Indep s) (hcone : D = Cone s) {γ : V}
    (hsep : γ ∈ sepRoots (cs := cs) q u D) :
    ∃ v ∈ s, (∃ b ∈ baseCh cs q u, coord s v b < 0) ∧
      ∀ x ∈ D, E1.formP M γ x = 0 → coord s v x = 0 := by
  classical
  obtain ⟨hγ, z, hz, b, hb, hneg⟩ := hsep
  have hbCh : D3.IsLChamber cs q u (baseCh cs q u) :=
    Classical.epsilon_spec (p := fun A => D3.IsLChamber cs q u A) ⟨_, hD⟩
  have hbL : b ∈ R0B.Lfix cs u := by obtain ⟨⟨τ, -, he⟩, -⟩ := hbCh; rw [he] at hb; exact hb.1
  have hsL := chamber_spans q u hD
  rw [hcone, span_cone_eq] at hsL
  have hbV : b ∈ Vspan s := hsL ▸ Submodule.subset_span hbL
  let l : V →ₗ[ℝ] ℝ := (2 : ℝ) • F16.CoxeterMatrix.geometricForm M γ
  let a (j : V) := l j * l b
  have hb0 : l b ≠ 0 := fun he => by change l z * l b < 0 at hneg; simp [he] at hneg
  have hnn (j : V) (hj : j ∈ s) : a j ≤ 0 := by
    have h := fan_same_side q hfan hz (hcone ▸ gen_mem_cone hj) hγ
    change E1.formP M γ j * E1.formP M γ b ≤ 0
    grind [mul_nonpos_iff, mul_nonneg_iff, mul_neg_iff]
  have hsum (x : V) (hx : x ∈ Vspan s) : ∑ j ∈ s, coord s j x * a j = l x * l b := by
    conv_rhs => lhs; rw [expand hi hx]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j hj => by dsimp [a]; ring)
  obtain ⟨v, hv, hvb, hva⟩ : ∃ v ∈ s, coord s v b < 0 ∧ a v ≠ 0 := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := s) (f := fun j => coord s j b * a j) (by
      intro j hj
      by_cases h : coord s j b < 0
      · simp [hn j hj h]
      · exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) (hnn j hj))
    rw [hsum b hbV] at h
    exact (not_lt_of_ge h) (mul_self_pos.mpr hb0)
  refine ⟨v, hv, ⟨b, hb, hvb⟩, fun x hx hx0 => ?_⟩
  have hxC : x ∈ Cone s := hcone ▸ hx
  have hxV : x ∈ Vspan s := span_cone_eq (s := s) ▸ Submodule.subset_span hxC
  have h := hsum x hxV
  rw [show l x = 0 from hx0, zero_mul] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonpos
    (fun j hj => mul_nonpos_of_nonneg_of_nonpos (cone_coord_nonneg hi hj hxC) (hnn j hj))).mp h v hv
  exact (mul_eq_zero.mp hz).resolve_right hva

private theorem earlier_wall (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u)
    {D : Set V} (hDs : D ∈ Cs χ e q u) : EarlierWall χ e q u D := by
  classical
  have hDs' : D ∈ CsS χ e q u := by simpa [Cs, csS_finite χ e q u] using hDs
  obtain ⟨Q, hQ, hexQ, hkapQ⟩ := hDs'
  have hD := (kap_spec χ e q u Q hexQ).1.1
  rw [hkapQ] at hD
  obtain ⟨hfan, s, hi, hcone⟩ := chamber_cone χ e q u hirr hcard hq hu hD
  have hfun := (R5.unitProof_R5 B W M cs hirr hcard χ e q hq u hu).2.2.1
  have ray (R : Set V) (hR : R ∈ D3.chartRays χ e q u D) : ∃ j ∈ s, R = T3R.rayOf j :=
    ray_of_chamber_gen q hfan hcone hi hR.1 hR.2.1.1 hR.2.2
  have rayfan (R : Set V) (hR : IsRayOf cs q u D R) : R5.IsFanFace cs q R :=
    (show R ∈ {C | R5.IsFanFace cs q C ∧ C ⊆ R0B.Lfix cs u} from hfun ▸ hR.2.1).1
  have spanD (x : V) (hx : x ∈ D) : x ∈ Vspan s := by
    rw [← span_cone_eq, ← hcone]
    exact Submodule.subset_span hx
  let C := ConeD χ e q u D
  let E := Submodule.span ℝ C
  have hCD := T3R.coneD_sub χ e q u hD
  intro rv hrv hone P hP hPC hne
  have hpD : Good χ e q u P D := ⟨hD, hPC.trans hCD⟩
  obtain ⟨γ, hsep, hvan⟩ := separating_root_of_other χ e q u hpD hne
  obtain ⟨v, hv, ⟨b, hb, hvb⟩, hcut⟩ := separating_coordinate q u hD hfan hi hcone hsep
  obtain ⟨δ, hδ, hnδ, hwall⟩ := wall_normal q hi (hcone ▸ hfan) hv
  have hvD : v ∈ D := hcone ▸ gen_mem_cone hv
  have hbCh : D3.IsLChamber cs q u (baseCh cs q u) :=
    Classical.epsilon_spec (p := fun A => D3.IsLChamber cs q u A) ⟨_, hD⟩
  have hbL : b ∈ R0B.Lfix cs u := by obtain ⟨⟨τ, -, he⟩, -⟩ := hbCh; rw [he] at hb; exact hb.1
  have hbV : b ∈ Vspan s := by
    rw [← span_cone_eq, ← hcone, chamber_spans q u hD]
    exact Submodule.subset_span hbL
  have hneg : E1.formP M δ v * E1.formP M δ b < 0 := by
    rw [hwall b hbV, mul_left_comm]
    exact mul_neg_of_neg_of_pos hvb (mul_self_pos.mpr hnδ)
  have off {R : Set V} {a : V} (ha : a ∈ s) (he : R = T3R.rayOf a) (hne : a ≠ v)
      {z : V} (hz : z ∈ R) : coord s v z = 0 := by
    rw [he] at hz
    obtain ⟨c, _, rfl⟩ := hz
    simp [coord_on_gen hi hv ha, hne.symm]
  have hchart : T3R.rayOf v ∈ D3.chartRays χ e q u D := by
    by_contra hno
    have hQC := T3R.pcc_of hirr hcard χ e q hq u hu (pcl χ e q u hirr hcard hq hu) Q hQ
    rw [hkapQ] at hQC
    have hy := hQC (cellInt_sub' χ e Q.2 Q.1 (center_mem χ e Q))
    have hsepδ : δ ∈ sepRoots (cs := cs) q u (kap χ e q u Q) := hkapQ ▸ ⟨hδ, v, hvD, b, hb, hneg⟩
    apply kap_separates_center χ e q u hirr hcard hq hu hQ hsepδ
    rw [hwall _ (spanD _ (hCD hy))]
    obtain ⟨A, k, hA, _, he⟩ := hy
    rw [he, map_sum, Finset.sum_eq_zero (fun z hz => ?_), zero_mul]
    obtain ⟨R, hR, hzR⟩ := Set.mem_sUnion.mp (hA hz)
    obtain ⟨a, ha, heR⟩ := ray R hR
    have hne : a ≠ v := by rintro rfl; exact hno (heR ▸ hR)
    rw [map_smul, off ha heR hne hzR, smul_zero]
  obtain ⟨r, ⟨hr, hrR⟩, _⟩ := hone _ hchart
  obtain ⟨t, ht, hrt⟩ := hrR
  have htp : 0 < t := lt_of_le_of_ne ht (fun he => (hrv r hr).1 (by simpa [← he] using hrt))
  let w : E →ₗ[ℝ] ℝ := (t⁻¹ • coord s v).comp E.subtype
  have eval (x : E) : w x = t⁻¹ * coord s v (x : V) := rfl
  refine ⟨r, w, hr, ?_, ⟨δ, hδ, ?_, b, hb, ?_⟩, ?_⟩
  · intro x j hj hx
    rw [eval, hx]
    by_cases he : j = r
    · rw [if_pos he, he, hrt, map_smul, coord_on_gen hi hv hv]
      simp [htp.ne']
    · rw [if_neg he]
      obtain ⟨R, hR, hjR⟩ := (hrv j hj).2
      obtain ⟨a, ha, heR⟩ := ray R hR
      have hne : a ≠ v := by
        rintro rfl
        exact he ((hone _ hchart).unique ⟨hj, heR ▸ hjR⟩ ⟨hr, ⟨t, ht, hrt⟩⟩)
      rw [off ha heR hne hjR, mul_zero]
  · intro R hR hnr z hz
    obtain ⟨a, ha, heR⟩ := ray_of_chamber_gen q hfan hcone hi hR.1 (rayfan R hR) hR.2.2
    have hne : a ≠ v := by rintro rfl; exact hnr (heR ▸ ⟨t, ht, hrt⟩)
    rw [hwall z (spanD _ (hR.1 hz)), off ha heR hne hz, zero_mul]
  · rw [hrt, HXR5.fP_smul, mul_assoc]
    exact mul_neg_of_pos_of_neg htp hneg
  · intro o ho
    have hx := T3R.vec_mem_cell χ e P.2 P.1 ho
    rw [eval, coord_val χ e (hPC.trans Submodule.subset_span) ho,
      hcut _ (hpD.2 hx) (hvan _ hx), mul_zero]

private theorem exists_key_of_T2AB2 (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B)
    (hq : R0.IsBlockVec χ e q) (hu : R0B.IsElliptic cs q u) (hab : T3R.T2AB2.UNIT_T2AB2) :
    ∃ key, G4I χ e q u key :=
  exists_key_of_geometry χ e q u hirr hcard hq hu hab (pb1 χ e q u hirr hcard hq hu)
    (pgd χ e q u hirr hcard hq hu) (pcl χ e q u hirr hcard hq hu) (pnd χ e q u hirr hcard hq hu)
    (fun _ hD => earlier_wall χ e q u hirr hcard hq hu hD)

end Block

namespace Section13

/- Reflection transport for the roots perpendicular to the chart vector. -/

/-- A nonnegative expression for a vector using other vectors of the same set. -/
private def GeneratedByOthers {E : Type} [AddCommMonoid E] [Module ℝ E] (P : Set E) (v : E) : Prop :=
  ∃ (T : Finset E) (c : E → ℝ), (∀ β ∈ T, β ∈ P ∧ β ≠ v ∧ 0 ≤ c β) ∧
    v = ∑ β ∈ T, c β • β

/-- The roots perpendicular to `q` on the positive side of `g`. -/
private def positiveAt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (q : B →₀ ℝ) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ) : Set (B →₀ ℝ) :=
  {γ ∈ R0.PhiQ cs q | 0 < g γ}

local notation "heightForm(" ι ")" =>
  (∑ k : ι, Finsupp.lapply k : (ι →₀ ℝ) →ₗ[ℝ] ℝ)

namespace HXD7C1

open F26

section Gen

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

private theorem refl_pos_aux (q : B →₀ ℝ) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hg0 : ∀ γ ∈ (R0.PhiQ cs q), g γ ≠ 0) {a : B →₀ ℝ} (ha : a ∈ positiveAt cs q g ∧ ¬ GeneratedByOthers (positiveAt cs q g) a) {β : B →₀ ℝ}
    (hβ : β ∈ positiveAt cs q g) (hne : β ≠ a) : D2.refl M a β ∈ positiveAt cs q g := by
  classical
  have haP : a ∈ positiveAt cs q g := ha.1
  have haΨ : a ∈ (R0.PhiQ cs q) := haP.1
  have hga : 0 < g a := haP.2
  have hr : D2.refl M a β ∈ (R0.PhiQ cs q) := HXD3Lib.refl_mem_PhiQ q haΨ hβ.1
  refine ⟨hr, ?_⟩
  by_contra hcon
  have hlt : g (D2.refl M a β) < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hg0 _ hr)
  obtain ⟨γ', hγ'⟩ : ∃ γ' : B →₀ ℝ, γ' = -(D2.refl M a β) := ⟨_, rfl⟩
  have hγ'Ψ : γ' ∈ (R0.PhiQ cs q) := by rw [hγ']; exact HXR6.neg_phiq hr
  have hgγ' : 0 < g γ' := by rw [hγ', map_neg]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = E1.formP M a β := ⟨_, rfl⟩
  have hrefl : D2.refl M a β = β - c • a := by
    rw [HXD3Lib.refl_apply_root (haΨ.1) β, hc]
  have hsum : β + γ' = c • a := by rw [hγ', hrefl]; abel
  have hcpos : 0 < c := by
    have h1 : g β + g γ' = c * g a := by rw [← map_add, hsum, map_smul]; rfl
    have h2 : 0 < c * g a := by linarith [hβ.2]
    by_contra hc0
    push_neg at hc0
    nlinarith [mul_nonneg (neg_nonneg.2 hc0) hga.le]
  by_cases hγa : γ' = a
  · rw [hγa] at hsum
    have hβe : β = c • a - a := eq_sub_of_add_eq hsum
    have hβ2 : E1.formP M β β = 2 := HXD3Lib.formP_root_two (hβ.1.1)
    have haa : E1.formP M a a = 2 := HXD3Lib.formP_root_two (haΨ.1)
    have hβa : E1.formP M β a = c := by rw [HXR5.fP_symm, hc]
    have hβe' : β = (c - 1) • a := by rw [hβe, sub_smul, one_smul]
    have h3 : E1.formP M β β = (c - 1) * c := by
      have h6 := HXR5.fP_smul (M := M) β a (c - 1)
      rw [← hβe', hβa] at h6
      exact h6
    have h4 : (c - 2) * (c + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · apply hne
      rw [hβe', show c - 1 = 1 by linarith, one_smul]
    · linarith
  · apply ha.2
    refine ⟨{β, γ'}, fun x => (if x = β then 1 / c else 0) + (if x = γ' then 1 / c else 0), ?_, ?_⟩
    · intro x hx
      have hc1 : 0 < 1 / c := one_div_pos.2 hcpos
      have hnn : ∀ y : B →₀ ℝ, 0 ≤ (if y = β then 1 / c else 0) + (if y = γ' then 1 / c else 0) := by
        intro y
        split_ifs <;> linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · rw [h]; exact ⟨hβ, hne, hnn _⟩
      · rw [h]; exact ⟨⟨hγ'Ψ, hgγ'⟩, hγa, hnn _⟩
    · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ite_true]
      rw [← smul_add, hsum, smul_smul, one_div, inv_mul_cancel₀ hcpos.ne', one_smul]

private theorem refl_image (q : B →₀ ℝ) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hg0 : ∀ γ ∈ (R0.PhiQ cs q), g γ ≠ 0) {a : B →₀ ℝ} (ha : a ∈ positiveAt cs q g ∧ ¬ GeneratedByOthers (positiveAt cs q g) a) :
    D2.refl M a '' positiveAt cs q g = insert (-a) (positiveAt cs q g \ {a}) := by
  have haP : a ∈ positiveAt cs q g := ha.1
  have har : a ∈ roots cs := haP.1.1
  ext x
  constructor
  · rintro ⟨β, hβ, rfl⟩
    by_cases hβa : β = a
    · left; rw [hβa]; exact HXD3Lib.refl_self har
    · right
      refine ⟨refl_pos_aux (cs := cs) q g hg0 ha hβ hβa, ?_⟩
      intro hx
      rw [Set.mem_singleton_iff] at hx
      have h1 : β = -a := by
        have := congrArg (D2.refl M a) hx
        rw [HXD3Lib.refl_invol har, HXD3Lib.refl_self har] at this
        exact this
      have := hβ.2
      rw [h1, map_neg] at this
      linarith [haP.2]
  · intro hx
    rcases hx with rfl | ⟨hxP, hxa⟩
    · exact ⟨a, haP, HXD3Lib.refl_self har⟩
    · refine ⟨D2.refl M a x, refl_pos_aux (cs := cs) q g hg0 ha hxP hxa, HXD3Lib.refl_invol har x⟩

private theorem refl_image_Pg (q : B →₀ ℝ) (g : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    {a : B →₀ ℝ} (haΨ : a ∈ (R0.PhiQ cs q)) :
    D2.refl M a '' positiveAt cs q g = positiveAt cs q (g.comp (D2.refl M a)) := by
  have har : a ∈ roots cs := haΨ.1
  ext x
  constructor
  · rintro ⟨β, ⟨hβΨ, hβg⟩, rfl⟩
    refine ⟨HXD3Lib.refl_mem_PhiQ q haΨ hβΨ, ?_⟩
    show 0 < g (D2.refl M a (D2.refl M a β))
    rw [HXD3Lib.refl_invol har]; exact hβg
  · rintro ⟨hxΨ, hxg⟩
    refine ⟨D2.refl M a x, ⟨HXD3Lib.refl_mem_PhiQ q haΨ hxΨ, hxg⟩, HXD3Lib.refl_invol har x⟩

private theorem refl_inj {a : B →₀ ℝ} (har : a ∈ roots cs) : Function.Injective (D2.refl M a) :=
  Function.LeftInverse.injective (fun x => HXD3Lib.refl_invol har x)

end Gen

section C2

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

private theorem hL_apply (v : B →₀ ℝ) : heightForm(B) v = ∑ k, v k := by
  simp [LinearMap.sum_apply]

private theorem hL_nonneg_of_nonneg {β : B →₀ ℝ} (h : IsNonneg β) : 0 ≤ heightForm(B) β := by
  rw [hL_apply]; exact Finset.sum_nonneg (fun i _ => h i)

private theorem hL_pos_of_nonneg {β : B →₀ ℝ} (hne : β ≠ 0) (h : IsNonneg β) : 0 < heightForm(B) β := by
  rw [hL_apply]
  refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => h i)) ?_
  intro h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 h0.symm
  apply hne
  ext i
  simpa using h1 i (Finset.mem_univ i)

private theorem root_cases {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    (0 < heightForm(B) β ∧ IsNonneg β) ∨ (heightForm(B) β < 0 ∧ IsNonneg (-β)) := by
  have hne := F26.Glue.root_ne_zero cs hβ
  rcases (F26.Glue.root_nonneg_or_nonpos cs β hβ).1 with h | h
  · left; exact ⟨hL_pos_of_nonneg hne h, h⟩
  · right
    have h' : IsNonneg (-β) := fun i => by simp only [Finsupp.coe_neg, Pi.neg_apply]; linarith [h i]
    refine ⟨?_, h'⟩
    have := hL_pos_of_nonneg (neg_ne_zero.2 hne) h'
    rw [map_neg] at this; linarith

private theorem pos_iff {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ∈ positiveRoots cs ↔ 0 < heightForm(B) β := by
  constructor
  · intro h
    rcases root_cases hβ with h1 | h1
    · exact h1.1
    · have := hL_nonneg_of_nonneg h.2; linarith [h1.1]
  · intro h
    refine ⟨hβ, ?_⟩
    rcases root_cases hβ with h1 | h1
    · exact h1.2
    · linarith [h1.1]

end C2
end HXD7C1

namespace HXD11T

open F26

section Basic

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `Δ` is a simple system (cone sense) of the set `P`. -/
private def CS (P : Set (B →₀ ℝ)) (Δ : Finset (B →₀ ℝ)) : Prop :=
  (↑Δ : Set (B →₀ ℝ)) ⊆ P ∧ LinearIndependent ℝ (fun x : Δ => (x : B →₀ ℝ)) ∧
    ∀ γ ∈ P, ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ

private theorem fP_def (x y : B →₀ ℝ) : E1.formP M x y = 2 * CoxeterMatrix.geometricForm M x y := rfl

private theorem fP_add_r (x y z : B →₀ ℝ) : E1.formP M x (y + z) = E1.formP M x y + E1.formP M x z := by
  simp only [fP_def, map_add]; ring

private theorem fP_sub_r (x y z : B →₀ ℝ) : E1.formP M x (y - z) = E1.formP M x y - E1.formP M x z := by
  simp only [fP_def, map_sub]; ring

private theorem fP_smul_r (x y : B →₀ ℝ) (c : ℝ) : E1.formP M x (c • y) = c * E1.formP M x y := by
  simp only [fP_def, map_smul, smul_eq_mul]; ring

private theorem fP_comm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by
  simp only [fP_def, Glue.geometricForm_comm (M := M) x y]

private theorem fP_smul_l (c : ℝ) (x y : B →₀ ℝ) : E1.formP M (c • x) y = c * E1.formP M x y := by
  rw [fP_comm, fP_smul_r, fP_comm]

private theorem fP_sub_l (x y z : B →₀ ℝ) : E1.formP M (x - y) z = E1.formP M x z - E1.formP M y z := by
  rw [fP_comm, fP_sub_r, fP_comm, fP_comm z y]

/-- the reflection in a root is an isometry of the form. -/
private theorem refl_isometry {a : B →₀ ℝ} (ha : a ∈ roots cs) (x y : B →₀ ℝ) :
    E1.formP M (D2.refl M a x) (D2.refl M a y) = E1.formP M x y := by
  rw [HXD3Lib.refl_apply_root ha, HXD3Lib.refl_apply_root ha, fP_sub_r, fP_sub_l, fP_sub_l, fP_smul_r, fP_smul_l,
    fP_smul_r, fP_smul_l, HXD3Lib.formP_root_two ha]
  rw [fP_comm a y, fP_comm x a]; ring

private theorem CS_unique {P : Set (B →₀ ℝ)} (hP2 : ∀ γ ∈ P, E1.formP M γ γ = 2) {Δ Δ' : Finset (B →₀ ℝ)}
    (h : CS P Δ) (h' : CS P Δ') : Δ = Δ' := by
  apply Finset.Subset.antisymm
  · exact HXD3Lib.simple_sub P Δ' Δ h'.1 h.1 hP2 h.2.1 h'.2.2 h.2.2
  · exact HXD3Lib.simple_sub P Δ Δ' h.1 h'.1 hP2 h'.2.1 h.2.2 h'.2.2

open Classical in
private theorem CS_map {P : Set (B →₀ ℝ)} {Δ : Finset (B →₀ ℝ)} (h : CS P Δ) (T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hT : Function.Injective T) : CS (T '' P) (Δ.image T) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨d, h.1 hd, rfl⟩
  · have h1 := h.2.1.map' T (LinearMap.ker_eq_bot.mpr hT)
    let e : Δ ≃ (Δ.image T) := Equiv.ofBijective (fun x => ⟨T x, Finset.mem_image_of_mem T x.2⟩)
      ⟨fun a b hab => Subtype.ext (hT (congrArg Subtype.val hab)), fun y => by
        obtain ⟨d, hd, hdy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨d, hd⟩, Subtype.ext hdy⟩⟩
    exact (linearIndependent_equiv e).mp h1
  · intro γ hγ
    obtain ⟨p, hp, rfl⟩ := hγ
    obtain ⟨c, hc, hsum⟩ := h.2.2 p hp
    refine ⟨fun y => c (Function.invFun T y), ?_, ?_⟩
    · intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      show 0 ≤ c (Function.invFun T (T d))
      rw [Function.leftInverse_invFun hT d]; exact hc d hd
    · rw [Finset.sum_image (fun a _ b _ hab => hT hab), hsum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      show T (c d • d) = c (Function.invFun T (T d)) • T d
      rw [Function.leftInverse_invFun hT d, map_smul]

private theorem Delta_simple {P : Set (B →₀ ℝ)} (hP2 : ∀ γ ∈ P, E1.formP M γ γ = 2) {Δ : Finset (B →₀ ℝ)}
    (h : CS P Δ) {a : B →₀ ℝ} (ha : a ∈ Δ) : a ∈ P ∧ ¬ GeneratedByOthers P a := by
  classical
  refine ⟨h.1 ha, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  choose! d hd0 hdsum using fun β (hβ : β ∈ T) => h.2.2 β (hT β hβ).1
  have h1 : ∑ δ ∈ Δ, (∑ β ∈ T, c β * d β δ) • δ = a := by
    calc ∑ δ ∈ Δ, (∑ β ∈ T, c β * d β δ) • δ
        = ∑ δ ∈ Δ, ∑ β ∈ T, (c β * d β δ) • δ := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_smul]
      _ = ∑ β ∈ T, ∑ δ ∈ Δ, (c β * d β δ) • δ := Finset.sum_comm
      _ = ∑ β ∈ T, c β • β := by
          refine Finset.sum_congr rfl fun β hβ => ?_
          have e := hdsum β hβ
          calc ∑ δ ∈ Δ, (c β * d β δ) • δ = c β • ∑ δ ∈ Δ, d β δ • δ := by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun δ _ => by rw [mul_smul]
            _ = c β • β := by rw [← e]
      _ = a := hsum.symm
  have h2 : ∑ δ ∈ Δ, (if δ = a then (1:ℝ) else 0) • δ = a := by
    simp [ite_smul, ha]
  have key : ∑ δ ∈ Δ, ((∑ β ∈ T, c β * d β δ) - (if δ = a then (1:ℝ) else 0)) • δ = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [h1, h2, sub_self]
  have hz := HXD3Lib.coef_zero Δ h.2.1 _ key
  have hnn : ∀ β ∈ T, ∀ δ ∈ Δ, 0 ≤ c β * d β δ := fun β hβ δ hδ => mul_nonneg (hT β hβ).2.2 (hd0 β hβ δ hδ)
  have hzero : ∀ δ ∈ Δ, δ ≠ a → ∀ β ∈ T, c β * d β δ = 0 := by
    intro δ hδ hne
    have := hz δ hδ
    rw [if_neg hne, sub_zero] at this
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => hnn β hβ δ hδ)).mp this
  have hone := hz a ha
  rw [if_pos rfl, sub_eq_zero] at hone
  obtain ⟨β, hβ, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := T) (f := fun β => c β * d β a)
    (by rw [hone]; exact one_ne_zero)
  have hcpos : 0 < c β := lt_of_le_of_ne (hT β hβ).2.2 (fun h0 => hβne (by rw [← h0]; ring))
  have hdpos : 0 < d β a := lt_of_le_of_ne (hd0 β hβ a ha) (fun h0 => hβne (by rw [← h0]; ring))
  have hβa : β = d β a • a := by
    have e := hdsum β hβ
    calc β = ∑ δ ∈ Δ, d β δ • δ := e
      _ = d β a • a := by
        apply Finset.sum_eq_single a
        · intro δ hδ hne
          have := hzero δ hδ hne β hβ
          have hd : d β δ = 0 := by
            rcases mul_eq_zero.mp this with h0 | h0
            · exact absurd h0 hcpos.ne'
            · exact h0
          rw [hd, zero_smul]
        · intro hna; exact absurd ha hna
  have hf := hP2 β (hT β hβ).1
  rw [hβa, fP_smul_l, fP_smul_r, hP2 a (h.1 ha)] at hf
  have hd1 : d β a = 1 := by
    have : d β a * d β a = 1 := by linarith
    nlinarith
  exact (hT β hβ).2.1 (by rw [hβa, hd1, one_smul])

open HXD7C1 in
private theorem conj_pos (q : B →₀ ℝ) (g' : (B →₀ ℝ) →ₗ[ℝ] ℝ) (hg0' : ∀ γ ∈ (R0.PhiQ cs q), g' γ ≠ 0) :
    ∀ n : ℕ, ∀ (g : (B →₀ ℝ) →ₗ[ℝ] ℝ) (Δ : Finset (B →₀ ℝ)), (∀ γ ∈ (R0.PhiQ cs q), g γ ≠ 0) → CS (positiveAt cs q g) Δ →
      {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g γ ∧ g' γ < 0}.ncard = n →
      ∃ T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), Function.Injective T ∧
        (∀ x y, E1.formP M (T x) (T y) = E1.formP M x y) ∧ T '' positiveAt cs q g = positiveAt cs q g' := by
  classical
  have hfin : (R0.PhiQ cs q).Finite := (HXG5Aux.roots_fin cs).subset (fun _ h => h.1)
  intro n
  induction n with
  | zero =>
    intro g Δ hg0 hCS hn
    have hsub : {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g γ ∧ g' γ < 0} ⊆ (R0.PhiQ cs q) := fun γ hγ => hγ.1
    have hS : {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g γ ∧ g' γ < 0} = ∅ :=
      (Set.ncard_eq_zero (hfin.subset hsub)).mp hn
    have hnone : ∀ γ, γ ∈ (R0.PhiQ cs q) → 0 < g γ → ¬ g' γ < 0 := fun γ h1 h2 h3 => by
      have : γ ∈ {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g γ ∧ g' γ < 0} := ⟨h1, h2, h3⟩
      rw [hS] at this; exact this
    refine ⟨LinearMap.id, Function.injective_id, fun x y => rfl, ?_⟩
    rw [LinearMap.id_coe, Set.image_id]
    ext γ
    constructor
    · intro hm
      have hγ : γ ∈ (R0.PhiQ cs q) := hm.1
      have hg : 0 < g γ := hm.2
      exact ⟨hγ, lt_of_le_of_ne (not_lt.mp (hnone γ hγ hg)) (Ne.symm (hg0' γ hγ))⟩
    · intro hm
      have hγ : γ ∈ (R0.PhiQ cs q) := hm.1
      have hg' : 0 < g' γ := hm.2
      refine ⟨hγ, ?_⟩
      by_contra hneg
      have hlt : g γ < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hg0 γ hγ)
      have := hnone (-γ) (HXR6.neg_phiq hγ) (by rw [map_neg]; linarith)
      apply this; rw [map_neg]; linarith
  | succ n ih =>
    intro g Δ hg0 hCS hn
    have hSne : {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g γ ∧ g' γ < 0}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hn]; omega)
    obtain ⟨γ0, hγ0Ψ, hγ0g, hγ0g'⟩ := hSne
    obtain ⟨c, hc, hsum⟩ := hCS.2.2 γ0 ⟨hγ0Ψ, hγ0g⟩
    have hex : ∃ a ∈ Δ, g' a < 0 := by
      by_contra hno
      push_neg at hno
      have : 0 ≤ g' γ0 := by
        rw [hsum, map_sum]
        exact Finset.sum_nonneg (fun δ hδ => by rw [map_smul]; exact mul_nonneg (hc δ hδ) (hno δ hδ))
      linarith
    obtain ⟨a, haΔ, hag'⟩ := hex
    have haP : a ∈ positiveAt cs q g := hCS.1 haΔ
    have haΨ : a ∈ (R0.PhiQ cs q) := haP.1
    have har : a ∈ roots cs := haΨ.1
    have hP2 : ∀ γ ∈ positiveAt cs q g, E1.formP M γ γ = 2 := fun γ hγ => HXD3Lib.formP_root_two (hγ.1.1)
    have haS : a ∈ positiveAt cs q g ∧ ¬ GeneratedByOthers (positiveAt cs q g) a := Delta_simple hP2 hCS haΔ
    set g₁ : (B →₀ ℝ) →ₗ[ℝ] ℝ := g ∘ₗ D2.refl M a with hg₁
    have hg1 : ∀ γ ∈ (R0.PhiQ cs q), g₁ γ ≠ 0 := fun γ hγ => hg0 _ (HXD3Lib.refl_mem_PhiQ q haΨ hγ)
    have himg : D2.refl M a '' positiveAt cs q g = positiveAt cs q g₁ := refl_image_Pg (cs := cs) q g haΨ
    have hCS1 : CS (positiveAt cs q g₁) (Δ.image (D2.refl M a)) := by
      rw [← himg]; exact CS_map hCS (D2.refl M a) (refl_inj har)
    have hcount : {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g₁ γ ∧ g' γ < 0}.ncard = n := by
      have hset : {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g₁ γ ∧ g' γ < 0} =
          {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g γ ∧ g' γ < 0} \ {a} := by
        ext γ
        have himg' : γ ∈ positiveAt cs q g₁ ↔ γ = -a ∨ (γ ∈ positiveAt cs q g ∧ γ ≠ a) := by
          rw [← himg, refl_image (cs := cs) q g hg0 haS]
          simp [Set.mem_insert_iff]
        constructor
        · rintro ⟨hγ, hg1', hg'⟩
          have hm : γ ∈ positiveAt cs q g₁ := ⟨hγ, hg1'⟩
          rcases himg'.mp hm with h | ⟨h1, h2⟩
          · exfalso; rw [h, map_neg] at hg'; linarith
          · exact ⟨⟨hγ, h1.2, hg'⟩, h2⟩
        · rintro ⟨⟨hγ, hg1', hg'⟩, hne⟩
          have : γ ∈ positiveAt cs q g₁ := himg'.mpr (Or.inr ⟨⟨hγ, hg1'⟩, hne⟩)
          exact ⟨hγ, this.2, hg'⟩
      have haS' : a ∈ {γ | γ ∈ (R0.PhiQ cs q) ∧ 0 < g γ ∧ g' γ < 0} := ⟨haΨ, haP.2, hag'⟩
      rw [hset, Set.ncard_diff_singleton_of_mem haS', hn]; rfl
    obtain ⟨T₁, hT1i, hT1f, hT1⟩ := ih g₁ _ hg1 hCS1 hcount
    refine ⟨T₁ ∘ₗ D2.refl M a, hT1i.comp (refl_inj har), fun x y => ?_, ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT1f, refl_isometry har]
    · rw [LinearMap.coe_comp, Set.image_comp, himg, hT1]

private theorem simpleRoot_inj : Function.Injective (simpleRoot : B → B →₀ ℝ) :=
  Finsupp.single_left_injective one_ne_zero

private theorem simpleRoot_mem_roots (i : B) : (simpleRoot i : B →₀ ℝ) ∈ roots cs :=
  ⟨1, i, by simp⟩

private theorem fP_sum_l {ι : Type} (s : Finset ι) (c : ι → ℝ) (v : ι → B →₀ ℝ) (z : B →₀ ℝ) :
    E1.formP M (∑ i ∈ s, c i • v i) z = ∑ i ∈ s, c i * E1.formP M (v i) z := by
  induction s using Finset.cons_induction with
  | empty => simp [fP_def]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    simp only [fP_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

open HXD7C1 Classical in
private theorem dominant_CS [Nonempty B] {q' : B →₀ ℝ}
    (hq : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) q') :
    CS (positiveAt cs q' heightForm(B))
      ((Finset.univ.filter (fun i => E1.formP M (simpleRoot i) q' = 0)).image simpleRoot) := by
  set K : Finset B := Finset.univ.filter (fun i => E1.formP M (simpleRoot i) q' = 0) with hK
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hK, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨⟨simpleRoot_mem_roots i, hi⟩, ?_⟩
    rw [hL_apply]
    simp [simpleRoot, Finsupp.single_apply]
  · have li0 : LinearIndependent ℝ (fun i : B => (simpleRoot i : B →₀ ℝ)) :=
      (Finsupp.basisSingleOne (R := ℝ) (ι := B)).linearIndependent
    have li1 : LinearIndependent ℝ (fun i : K => (simpleRoot (i : B) : B →₀ ℝ)) :=
      li0.comp (Subtype.val : K → B) Subtype.val_injective
    let e : K ≃ (K.image simpleRoot) := Equiv.ofBijective (fun x => ⟨simpleRoot x, Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun a b hab => Subtype.ext (simpleRoot_inj (congrArg Subtype.val hab)), fun y => by
        obtain ⟨d, hd, hdy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨d, hd⟩, Subtype.ext hdy⟩⟩
    refine (linearIndependent_equiv (R := ℝ) e (f := fun y : K.image simpleRoot => (y : B →₀ ℝ))).mp ?_
    exact li1
  · intro γ hγ
    have hγr : γ ∈ roots cs := hγ.1.1
    have hγq : E1.formP M γ q' = 0 := hγ.1.2
    have hγh : 0 < heightForm(B) γ := hγ.2
    have hnn : ∀ i, 0 ≤ γ i := by
      rcases HXD7C1.root_cases hγr with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd hγh (not_lt.mpr h.le)
    have hexp : γ = ∑ i : B, γ i • (simpleRoot i : B →₀ ℝ) := by
      ext k
      simp [simpleRoot, Finsupp.single_apply]
    have hsum0 : ∑ i : B, γ i * E1.formP M (simpleRoot i) q' = 0 := by
      rw [← fP_sum_l, ← hexp]; exact hγq
    have hterm : ∀ i ∈ (Finset.univ : Finset B), 0 ≤ γ i * E1.formP M (simpleRoot i) q' := by
      intro i _
      exact mul_nonneg (hnn i) (by rw [fP_def]; exact mul_nonneg (by norm_num) (hq i))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0
    refine ⟨fun δ => γ (Function.invFun simpleRoot δ), ?_, ?_⟩
    · intro δ hδ
      exact hnn _
    · rw [Finset.sum_image (fun a _ b _ hab => simpleRoot_inj hab)]
      have : ∀ i : B, i ∈ K → γ (Function.invFun simpleRoot (simpleRoot i)) • (simpleRoot i : B →₀ ℝ) =
          γ i • simpleRoot i := by
        intro i _
        rw [Function.leftInverse_invFun simpleRoot_inj i]
      rw [Finset.sum_congr rfl this]
      conv_lhs => rw [hexp]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hiK
      have hne : E1.formP M (simpleRoot i) q' ≠ 0 := by
        intro h0; exact hiK (by simp [hK, h0])
      have := hz i (Finset.mem_univ i)
      rcases mul_eq_zero.mp this with h | h
      · rw [h, zero_smul]
      · exact absurd h hne

end Basic
end HXD11T

namespace T2P

open F26 BASEPT

/-- the set `X` of the statement: the connected component of `NewIn C` containing `y₀` (`C = C(D)`). -/
private def Xc {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) (y₀ : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {y | y ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) ∧
    (y : B → ℝ) ∈ connectedComponentIn
      ((fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D)) (y₀ : B → ℝ)}

private def Ctx {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ) : Prop :=
  IsIrreducible M ∧ 1 < Fintype.card B ∧ R0.IsBlockVec χ e q ∧ R0B.IsElliptic cs q u ∧
  D3.IsLChamber cs q u Db ∧ D3.IsLChamber cs q u D ∧
  (∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R) ∧
  (∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R) ∧
  g ∈ R0B.Stab cs q ∧
  (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D ⊆ R2.Dq χ e q ∧
  y₀ ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) ∧
  (∃ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S ∧ R7.IsNew χ e q S ∧ g' ∈ R0B.Stab cs q ∧
      R0B.IsRealised χ e u g' S ∧ (Xc χ e q u D y₀ ∩ R6.Cell χ e g' S).Nonempty)

/-- `Y` is a piece of `N(q)` with `g⁻¹ X = Y ∩ g⁻¹ C`. -/
private def YOK {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (D : Set (B →₀ ℝ)) (g : W) (y₀ : B →₀ ℝ)
    (Y : Set (B →₀ ℝ)) : Prop :=
  C2.IsPiece χ e (R0.NQ cs q) Y ∧
    (CoxeterSystem.geometricRepresentation cs g⁻¹) '' Xc χ e q u D y₀ =
      Y ∩ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D

/-- the set of the coordinate forms. -/
private def WsSet {B : Type} {E : Submodule ℝ (B →₀ ℝ)} (rv : Finset (B →₀ ℝ)) : Set (E →ₗ[ℝ] ℝ) :=
  {w | ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w}

/-- the set of the forms `ℒ`. -/
private def LsSet {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (g : W) (Y : Set (B →₀ ℝ)) (E : Submodule ℝ (B →₀ ℝ)) :
    Set (E →ₗ[ℝ] ℝ) :=
  {l | (∃ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ y : E,
        l y = E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (y : B →₀ ℝ))) ∨
      (∃ γ ∈ C2.NMinus χ e (R0.NQ cs q) Y, ∀ y : E,
        l y = -E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (y : B →₀ ℝ)))}

/-- the set of the cells `𝒦`. -/
private def KSet {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (C : Set (B →₀ ℝ)) (E : Submodule ℝ (B →₀ ℝ)) :
    Set (Finset E) :=
  {c | ∃ (S : Finset (B →₀ ℝ)) (g' : W), T3R.T2AB2.IsCellIn χ e q u C S g' c}

/-- the four characterisations of the statement. -/
private def Chars {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (Y : Set (B →₀ ℝ))
    (Ws Ds Ls : Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ))
    (K : Finset (Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)))) : Prop :=
  (∀ w, w ∈ Ws ↔ ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w) ∧
  (∀ w, w ∈ Ds ↔ w ∈ Ws ∧ ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w ∧ T3R.T2AB2.IsDescentAt cs q u Db D v) ∧
  (∀ l, l ∈ Ls ↔ l ∈ LsSet χ e q g Y (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))) ∧
  (∀ c, c ∈ K ↔ ∃ (S : Finset (B →₀ ℝ)) (g' : W), T3R.T2AB2.IsCellIn χ e q u (T3R.T2AB2.ConeD χ e q u D) S g' c)

/-- there is a piece `Y` of `N(q)` with `g⁻¹ X = Y ∩ g⁻¹ C`. -/
private def PY : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∃ Y, YOK χ e q u D g y₀ Y

/-- the sets of `𝒲`, `ℒ` and `𝒦` are finite. -/
private def PFIN : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y →
    (WsSet (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) rv).Finite ∧
    (LsSet χ e q g Y (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))).Finite ∧
    (KSet χ e q u (T3R.T2AB2.ConeD χ e q u D) (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))).Finite

/-- `𝒦` is a complex of simplicial cones. -/
private def PCX : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K → IsConeComplex K

/-- the coordinate forms are linearly independent. -/
private def PLI : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    LinearIndependent ℝ (fun w : Ws => (w : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ))

/-- `X` is the set `Xset 𝒲 ℒ` of Section 12 (read in `V`). -/
private def PXS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    (fun y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (y : B →₀ ℝ)) '' Xset Ws Ls = Xc χ e q u D y₀

/-- the cells whose relative interior meets `X` lie in `X`, and they cover `X`. -/
private def PCOV : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    (∀ S ∈ K, (RelInt S ∩ Xset Ws Ls).Nonempty → RelInt S ⊆ Xset Ws Ls) ∧
      ∀ y ∈ Xset Ws Ls, ∃ S ∈ K, y ∈ RelInt S

/-- the cells of `X` are the cells of the new faces in `C` whose relative interior meets `X`. -/
private def PCELLX : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    ∀ c, CellX K Ws Ls c ↔ ∃ (S : Finset (B →₀ ℝ)) (g' : W),
      T3R.T2AB2.IsCellIn χ e q u (T3R.T2AB2.ConeD χ e q u D) S g' c ∧ R7.IsNew χ e q S ∧
        (R6.CellInt χ e g' S ∩ Xc χ e q u D y₀).Nonempty

/-- every `y ∈ X` lies in the relative interior of the cell of `[S(ŷ), g]`, `S(ŷ)` free and realised at `g`. -/
private def PLAST : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∀ y ∈ Xc χ e q u D y₀, ∀ (v : B →₀ ℝ) (S : Finset (B →₀ ℝ)), R6.IsHat χ e q y v → G4.IsCarrier χ e v S →
      R0.IsFree χ e S ∧ R0B.IsRealised χ e u g S ∧ y ∈ R6.CellInt χ e g S

/-- a point of `X` on every wall that `X` meets. -/
private def PP0 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → ∀ Y, YOK χ e q u D g y₀ Y → ∀ Ws Ds Ls K,
    Chars χ e q u Db D rv g Y Ws Ds Ls K →
    ∃ p0 ∈ Xset Ws Ls, ∀ w ∈ Ws, Meets (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) Ws Ls w → w p0 = 0

/-- `Xset` is convex. -/
private theorem convex_xset {E : Type*} [AddCommGroup E] [Module ℝ E] (Ws Ls : Finset (E →ₗ[ℝ] ℝ)) :
    Convex ℝ (Xset Ws Ls) := by
  intro x hx y hy a b ha hb hab
  have hx' : (∀ w ∈ Ws, 0 ≤ w x) ∧ ∀ l ∈ Ls, 0 < l x := hx
  have hy' : (∀ w ∈ Ws, 0 ≤ w y) ∧ ∀ l ∈ Ls, 0 < l y := hy
  show (∀ w ∈ Ws, 0 ≤ w (a • x + b • y)) ∧ ∀ l ∈ Ls, 0 < l (a • x + b • y)
  refine ⟨fun w hw => ?_, fun l hl => ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hx'.1 w hw
    have h2 := hy'.1 w hw
    positivity
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hx'.2 l hl
    have h2 := hy'.2 l hl
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
    · have hb1 : b = 1 := by rw [← ha'] at hab; linarith
      rw [← ha', hb1]
      linarith

private theorem unit_of_pieces (hY : PY) (hF : PFIN) (hCX : PCX) (hLI : PLI) (hXS : PXS) (hCOV : PCOV)
    (hCE : PCELLX) (hL : PLAST) (hP0 : PP0) : T3R.T2AB2.UNIT_T2AB2 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu Db hDb D hD rv hrv1 hrv2 g hg hgC y₀ hy₀ C X ginv hmeet
  have hctx : Ctx χ e q u Db D rv g y₀ := ⟨hirr, hcard, hq, hu, hDb, hD, hrv1, hrv2, hg, hgC, hy₀, hmeet⟩
  obtain ⟨Y, hYp, hYX⟩ := hY B W M cs χ e q u Db D rv g y₀ hctx
  have hYOK : YOK χ e q u D g y₀ Y := ⟨hYp, hYX⟩
  refine ⟨Y, hYp, hYX, ?_⟩
  obtain ⟨fW, fL, fK⟩ := hF B W M cs χ e q u Db D rv g y₀ hctx Y hYOK
  classical
  let Ws := fW.toFinset
  let Ds := Ws.filter (fun w => ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w ∧ T3R.T2AB2.IsDescentAt cs q u Db D v)
  let Ls := fL.toFinset
  let K := fK.toFinset
  have hch : Chars χ e q u Db D rv g Y Ws Ds Ls K :=
    ⟨fun w => fW.mem_toFinset, fun w => Finset.mem_filter, fun l => fL.mem_toFinset,
      fun c => fK.mem_toFinset⟩
  have hCOV' := hCOV B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch
  have hSet : Setting K Ws Ds Ls :=
    ⟨hCX B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch, Finset.filter_subset _ _,
      hCOV'.1, hCOV'.2⟩
  have hli := hLI B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch
  have hxs := hXS B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch
  obtain ⟨p0, hp0, hw0⟩ := hP0 B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch
  have hconv : Convex ℝ (Xc χ e q u D y₀) := by
    have hc : Convex ℝ (Xset (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) Ws Ls) :=
      convex_xset (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) Ws Ls
    rw [← hxs]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, hc hx hy ha hb hab, by simp⟩
  refine ⟨Ws, Ds, Ls, K, hch.1, hch.2.1, hch.2.2.1, hch.2.2.2,
    ⟨hSet, hli, hxs, hconv, hCE B W M cs χ e q u Db D rv g y₀ hctx Y hYOK Ws Ds Ls K hch,
      hL B W M cs χ e q u Db D rv g y₀ hctx⟩, ?_⟩
  exact BASEPT.unitProof_BASEPT.1 _ K Ws Ds Ls hSet hli p0 hp0 hw0

end T2P

namespace T2PF

open F26 BASEPT T2P

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {D : Set (B →₀ ℝ)} {rv : Finset (B →₀ ℝ)}

/-- every vector of `rv` lies in `C = C(D)`. -/
private theorem rv_mem_cone (hrv1 : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R) (v : B →₀ ℝ) (hv : v ∈ rv) :
    v ∈ T3R.T2AB2.ConeD χ e q u D := by
  obtain ⟨-, R, hR, hvR⟩ := hrv1 v hv
  simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq]
  refine ⟨{v}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
  intro x hx
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
  subst hx
  exact Set.mem_sUnion.2 ⟨R, hR, hvR⟩

/-- `C ⊆ span rv`: every point of a chart ray is a multiple of the vector of `rv` on it. -/
private theorem cone_sub_span (hrv1 : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R)
    (hrv2 : ∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R) :
    T3R.T2AB2.ConeD χ e q u D ⊆ Submodule.span ℝ (rv : Set (B →₀ ℝ)) := by
  intro y hy
  simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq] at hy
  obtain ⟨s, k, hs, -, rfl⟩ := hy
  refine Submodule.sum_mem _ (fun v' hv' => Submodule.smul_mem _ _ ?_)
  obtain ⟨R, hR, hv'R⟩ := Set.mem_sUnion.1 (hs hv')
  obtain ⟨v, ⟨hvrv, hvR⟩, -⟩ := hrv2 R hR
  have hv0 : v ≠ 0 := (hrv1 v hvrv).1
  have hR' : R ⊆ D ∧ R6.IsChartCone χ e q u R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR
  have h1 : Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR'.2.2
  have hle : Submodule.span ℝ ({v} : Set (B →₀ ℝ)) ≤ Submodule.span ℝ R :=
    Submodule.span_mono (Set.singleton_subset_iff.2 hvR)
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (B →₀ ℝ))) = 1 := finrank_span_singleton hv0
  have heq : Submodule.span ℝ ({v} : Set (B →₀ ℝ)) = Submodule.span ℝ R :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [h1, h2])
  have hv'v : v' ∈ Submodule.span ℝ ({v} : Set (B →₀ ℝ)) := heq ▸ Submodule.subset_span hv'R
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hvrv)) hv'v

/-- the coordinate form of `v` for `rv` on `E₀ = span C` is unique. -/
private theorem coord_unique (hrv1 : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R)
    (hrv2 : ∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R) (v : B →₀ ℝ)
    (w1 w2 : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ)
    (h1 : T3R.T2AB2.IsCoordOf rv v w1) (h2 : T3R.T2AB2.IsCoordOf rv v w2) : w1 = w2 := by
  have hsub : (rv : Set (B →₀ ℝ)) ⊆
      (LinearMap.eqLocus w1 w2).map (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype := by
    intro v' hv'
    have hv'E : v' ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) :=
      Submodule.subset_span (rv_mem_cone hrv1 v' (Finset.mem_coe.1 hv'))
    refine Submodule.mem_map.2 ⟨⟨v', hv'E⟩, ?_, rfl⟩
    rw [LinearMap.mem_eqLocus, h1 ⟨v', hv'E⟩ v' (Finset.mem_coe.1 hv') rfl,
      h2 ⟨v', hv'E⟩ v' (Finset.mem_coe.1 hv') rfl]
  have hspan : Submodule.span ℝ (rv : Set (B →₀ ℝ)) ≤
      (LinearMap.eqLocus w1 w2).map (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype :=
    Submodule.span_le.2 hsub
  ext x
  have hx : (x : B →₀ ℝ) ∈ Submodule.span ℝ (rv : Set (B →₀ ℝ)) :=
    (Submodule.span_le.2 (cone_sub_span hrv1 hrv2)) x.2
  obtain ⟨x', hx', hxx⟩ := Submodule.mem_map.1 (hspan hx)
  have hx'x : x' = x := Subtype.ext hxx
  rw [← hx'x]
  exact LinearMap.mem_eqLocus.1 hx'

private theorem pfin : PFIN := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY
  obtain ⟨-, -, -, -, -, -, hrv1, hrv2, -⟩ := hctx
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hsub : WsSet (E := Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) rv ⊆
        ⋃ v ∈ (rv : Set (B →₀ ℝ)), {w | T3R.T2AB2.IsCoordOf rv v w} := by
      rintro w ⟨v, hv, hw⟩
      exact Set.mem_biUnion (Finset.mem_coe.2 hv) hw
    refine Set.Finite.subset (Set.Finite.biUnion rv.finite_toSet fun v _ => ?_) hsub
    exact Set.Subsingleton.finite (fun w1 h1 w2 h2 => coord_unique hrv1 hrv2 v w1 w2 h1 h2)
  · have hN : (R0.NQ cs q).Finite := (F26.Glue.positiveRoots_finite cs).subset (fun β hβ => hβ.1)
    have hsub : LsSet χ e q g Y (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) ⊆
        ⋃ γ ∈ R0.NQ cs q,
          ({l : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ | ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D),
              l y = E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (y : B →₀ ℝ))} ∪
            {l : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ | ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D),
              l y = -E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (y : B →₀ ℝ))}) := by
      rintro l (⟨γ, hγ, hl⟩ | ⟨γ, hγ, hl⟩)
      · have hγN : γ ∈ R0.NQ cs q := hγ.1
        exact Set.mem_biUnion hγN (Or.inl hl)
      · have hγN : γ ∈ R0.NQ cs q := hγ.1
        exact Set.mem_biUnion hγN (Or.inr hl)
    refine Set.Finite.subset (hN.biUnion fun γ _ => ?_) hsub
    refine Set.Finite.union ?_ ?_
    · exact Set.Subsingleton.finite (fun l1 h1 l2 h2 => LinearMap.ext fun y => by rw [h1 y, h2 y])
    · exact Set.Subsingleton.finite (fun l1 h1 l2 h2 => LinearMap.ext fun y => by rw [h1 y, h2 y])
  · have hsub : KSet χ e q u (T3R.T2AB2.ConeD χ e q u D) (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) ⊆
        ⋃ S ∈ ((F16.gammaC (Glue.toF16 χ) : Finset (Finset (B →₀ ℝ))) : Set (Finset (B →₀ ℝ))),
          ⋃ g' : W, {c | T3R.T2AB2.IsCellIn χ e q u (T3R.T2AB2.ConeD χ e q u D) S g' c} := by
      rintro c ⟨S, g', hc⟩
      have hfree : R0.IsFree χ e S := hc.1
      exact Set.mem_biUnion (Finset.mem_coe.2 hfree.1) (Set.mem_iUnion.2 ⟨g', hc⟩)
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun S _ =>
      Set.finite_iUnion fun g' => ?_) hsub
    refine Set.Subsingleton.finite fun c1 h1 c2 h2 => ?_
    obtain ⟨-, -, -, -, e1⟩ := h1
    obtain ⟨-, -, -, -, e2⟩ := h2
    exact Finset.image_injective Subtype.coe_injective (by convert e1.trans e2.symm)

private theorem pli : PLI := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  obtain ⟨-, -, -, -, -, -, hrv1, hrv2, -⟩ := hctx
  classical
  rw [linearIndependent_iff']
  intro s c hs i0 hi0
  obtain ⟨v0, hv0, hc0⟩ := (hch.1 i0).1 i0.2
  have hx0 : v0 ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := Submodule.subset_span (rv_mem_cone hrv1 v0 hv0)
  have happ := congrArg (fun f => f ⟨v0, hx0⟩) hs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at happ
  rw [Finset.sum_eq_single i0] at happ
  · rw [hc0 ⟨v0, hx0⟩ v0 hv0 rfl, if_pos rfl, mul_one] at happ
    exact happ
  · intro i _ hne
    obtain ⟨v, hv, hci⟩ := (hch.1 i).1 i.2
    rw [hci ⟨v0, hx0⟩ v0 hv0 rfl]
    by_cases h : v0 = v
    · exfalso
      apply hne
      subst h
      exact Subtype.ext (coord_unique hrv1 hrv2 _ _ _ hci hc0)
    · rw [if_neg h, mul_zero]
  · intro h
    exact absurd hi0 h

end T2PF

namespace T2PC

open F26 BASEPT T2P

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the coefficients of the vectors `M_o` of a free face are unique (they are independent). -/
private theorem mo_indep (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hfree : R0.IsFree χ e S)
    (k : Finset (B →₀ ℝ) → ℝ) (hk : ∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o = 0) :
    ∀ o ∈ R3.atoms χ e S, k o = 0 := by
  classical
  obtain ⟨-, hclo, hinv, -⟩ := HXR6.free_basic χ e hfree
  rw [HXR3Aux.sum_Mo χ e hclo hinv k] at hk
  have hli := HXV3Aux.lam_indep (Glue.toF16 χ) e S hfree.1
  rw [Fintype.linearIndependent_iff] at hli
  have h0 := hli (fun b => k ({(b : B →₀ ℝ), E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) /
      (({(b : B →₀ ℝ), E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)).card : ℝ))
    ((Finset.sum_coe_sort S (fun b => (k ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) /
      (({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)).card : ℝ)) • E1.lamP (Glue.toF16 χ) e b)).trans hk)
  intro o ho
  obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
  have h1 := h0 ⟨b, hb⟩
  have hcard : (0 : ℝ) < (({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨b, Finset.mem_insert_self _ _⟩
  simp only at h1
  rcases div_eq_zero_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 hcard.ne'

private theorem rep_inv_apply (g : W) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs g⁻¹ (CoxeterSystem.geometricRepresentation cs g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- the same for the vectors `g' M_o`. -/
private theorem gmo_indep (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hfree : R0.IsFree χ e S) (g' : W)
    (k : Finset (B →₀ ℝ) → ℝ)
    (hk : ∑ o ∈ R3.atoms χ e S, k o • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) = 0) :
    ∀ o ∈ R3.atoms χ e S, k o = 0 := by
  apply mo_indep χ e hfree k
  have h1 : CoxeterSystem.geometricRepresentation cs g' (∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact hk
  have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g'⁻¹) h1
  rwa [rep_inv_apply, map_zero] at h2

/-- `o ↦ g' M_o` is injective on the atoms of a free face. -/
private theorem gmo_inj (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hfree : R0.IsFree χ e S) (g' : W) :
    ∀ o ∈ R3.atoms χ e S, ∀ o' ∈ R3.atoms χ e S,
      CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) =
        CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o') → o = o' := by
  classical
  intro o ho o' ho' h
  by_contra hne
  have h0 := gmo_indep χ e hfree g' (fun x => (if x = o then 1 else 0) - (if x = o' then 1 else 0)) (by
    simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq, ho, ho', if_true, h, sub_self]) o ho
  simp [hne] at h0

open Classical in
/-- sums over a cell `c` (in `E₀`) are sums over the atoms. -/
private theorem sum_conv {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (c : Finset E)
    (A : Finset (Finset (B →₀ ℝ))) (G : Finset (B →₀ ℝ) → (B →₀ ℝ))
    (hG : ∀ o ∈ A, ∀ o' ∈ A, G o = G o' → o = o')
    (himg : c.image (fun x : E => (x : B →₀ ℝ)) = A.image G) (k : E → ℝ) :
    ((∑ e ∈ c, k e • e : E) : B →₀ ℝ) =
      ∑ o ∈ A, (if h : G o ∈ E then k ⟨G o, h⟩ else 0) • G o := by
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  have h1 : ∑ e ∈ c, k e • (e : B →₀ ℝ) =
      ∑ x ∈ c.image (fun x : E => (x : B →₀ ℝ)), (if h : x ∈ E then k ⟨x, h⟩ else 0) • x := by
    rw [Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [dif_pos e.2]
  rw [h1, himg, Finset.sum_image hG]

/-- each atom gives a vector of the cell. -/
private theorem atom_vec {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (c : Finset E)
    (A : Finset (Finset (B →₀ ℝ))) (G : Finset (B →₀ ℝ) → (B →₀ ℝ))
    (himg : c.image (fun x : E => (x : B →₀ ℝ)) = A.image G) (o : Finset (B →₀ ℝ)) (ho : o ∈ A) :
    ∃ x ∈ c, (x : B →₀ ℝ) = G o := by
  have : G o ∈ c.image (fun x : E => (x : B →₀ ℝ)) := by
    rw [himg]
    exact Finset.mem_image_of_mem G ho
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 this
  exact ⟨x, hx, hxe⟩

/-- each vector of the cell comes from an atom. -/
private theorem vec_atom {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (c : Finset E)
    (A : Finset (Finset (B →₀ ℝ))) (G : Finset (B →₀ ℝ) → (B →₀ ℝ))
    (himg : c.image (fun x : E => (x : B →₀ ℝ)) = A.image G) (x : E) (hx : x ∈ c) :
    ∃ o ∈ A, G o = (x : B →₀ ℝ) := by
  have : (x : B →₀ ℝ) ∈ A.image G := by
    rw [← himg]
    exact Finset.mem_image_of_mem _ hx
  exact Finset.mem_image.1 this

private theorem pcx : PCX := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  obtain ⟨hirr, hcard, hq, hu, -⟩ := hctx
  classical
  have hK := hch.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · -- subsets of cells are cells
    intro c hc c' hc'
    obtain ⟨S, g', hfree, hg', hreal, hcellC, himg0⟩ := (hK c).1 hc
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    obtain ⟨hA, hclo, hinv, hpos⟩ := HXR6.free_basic χ e hfree
    let G : Finset (B →₀ ℝ) → (B →₀ ℝ) := fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)
    let F := E3A.Flab (Glue.toF16 χ) e
    let S' := S.filter (fun b => G {b, F b} ∈ c'.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)))
    have hS'S : S' ⊆ S := Finset.filter_subset _ _
    have hpair : ∀ b ∈ S, ({F b, F (F b)} : Finset (B →₀ ℝ)) = {b, F b} := by
      intro b hb
      have hinvF : ∀ b ∈ S, F (F b) = b := hinv
      rw [hinvF b hb, Finset.pair_comm]
    have hclo' : ∀ b ∈ S', F b ∈ S' := by
      intro b hb
      have hb' := Finset.mem_filter.1 hb
      refine Finset.mem_filter.2 ⟨hclo b hb'.1, ?_⟩
      rw [hpair b hb'.1]
      exact hb'.2
    have hatoms : R3.atoms χ e S' ⊆ R3.atoms χ e S := Finset.image_subset_image hS'S
    have hfree' : R0.IsFree χ e S' := by
      obtain ⟨hS1, hS2⟩ := HXR3Aux.gamma_sub (Glue.toF16 χ) hfree.1
      refine ⟨HXR3Aux.gamma_mk (Glue.toF16 χ) (hS'S.trans hS1)
        (fun a ha b hb hab => hS2 a (hS'S ha) b (hS'S hb) hab), ?_, ?_⟩
      · ext x
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact hclo' b hb
        · intro hx
          refine ⟨F x, hclo' x hx, ?_⟩
          exact hinv x (hS'S hx)
      · intro j hj hmem
        exact hfree.2.2 j hj (hS'S hmem)
    refine (hK c').2 ⟨S', g', hfree', hg', fun b hb => hreal b (hS'S hb), ?_, ?_⟩
    · -- the cell of S' lies in the cell of S, hence in C
      rintro y ⟨k, hk, rfl⟩
      apply hcellC
      refine ⟨fun o => if o ∈ R3.atoms χ e S' then k o else 0, fun o _ => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact hk o h
        · exact le_refl 0
      · rw [← Finset.sum_subset hatoms (fun o _ ho => by simp only [if_neg ho, zero_smul])]
        exact Finset.sum_congr rfl (fun o ho => by simp only [if_pos ho])
    · -- the vectors of c' are those of the atoms of S'
      have hgoal : c'.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
          (R3.atoms χ e S').image G := by
        ext y
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨o, ho, hGo⟩ := vec_atom c _ G himg x (hc' hx)
          obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
          have hbS' : b ∈ S' := Finset.mem_filter.2 ⟨hb, by rw [hGo]; exact Finset.mem_image_of_mem _ hx⟩
          exact Finset.mem_image.2 ⟨{b, F b}, HXR3Aux.mem_atoms χ e hbS', hGo⟩
        · intro hy
          obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
          exact (Finset.mem_filter.1 hb).2
      convert hgoal
  · -- every cell is linearly independent
    intro c hc
    obtain ⟨S, g', hfree, -, -, -, himg0⟩ := (hK c).1 hc
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    refine Fintype.linearIndependent_iff.2 ?_
    intro f hf i
    let k : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) → ℝ := fun x => if h : x ∈ c then f ⟨x, h⟩ else 0
    have hsum : ∑ x ∈ c, k x • x = 0 := by
      rw [← Finset.sum_coe_sort c (fun x => k x • x)]
      rw [← hf]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [k, dif_pos x.2]
    have hV := congrArg (fun z : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (z : B →₀ ℝ)) hsum
    rw [sum_conv c _ _ (gmo_inj χ e hfree g') himg k, Submodule.coe_zero] at hV
    have h0 := gmo_indep χ e hfree g' _ hV
    have hk0 : ∀ x ∈ c, k x = 0 := by
      intro x hx
      obtain ⟨o, ho, hGo⟩ := vec_atom c _ _ himg x hx
      have h1 := h0 o ho
      have hmem : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈
          Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := by rw [hGo]; exact x.2
      simp only [dif_pos hmem] at h1
      have hxx : (⟨_, hmem⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) = x := Subtype.ext hGo
      rwa [hxx] at h1
    have hki : k i.1 = f i := dif_pos i.2
    rw [← hki]
    exact hk0 i.1 i.2
  · -- relative interiors meet only for equal cells
    rintro c hc c' hc' ⟨y, hy, hy'⟩
    obtain ⟨S, g1, hfree, hg1, hreal, -, himg0⟩ := (hK c).1 hc
    obtain ⟨S', g2, hfree', hg2, hreal', -, himg0'⟩ := (hK c').1 hc'
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g1 (R3.MoOf χ e o)) := by
      convert himg0
    have himg' : c'.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S').image (fun o => CoxeterSystem.geometricRepresentation cs g2 (R3.MoOf χ e o)) := by
      convert himg0'
    -- y in the relative interior of the cell of [S, g1] and of [S', g2]
    have hint : ∀ (c : Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))) (S : Finset (B →₀ ℝ)) (g' : W),
        R0.IsFree χ e S →
        c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
          (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) →
        y ∈ RelInt c → (y : B →₀ ℝ) ∈ R6.CellInt χ e g' S := by
      intro c S g' hfr him hyc
      obtain ⟨k, hk, hyk⟩ := hyc
      refine ⟨fun o => if h : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈
          Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) then k ⟨_, h⟩ else 0, fun o ho => ?_, ?_⟩
      · obtain ⟨x, hx, hxe⟩ := atom_vec c _ _ him o ho
        have hmem : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈
            Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := by rw [← hxe]; exact x.2
        dsimp only
        rw [dif_pos hmem]
        have hxx : (⟨_, hmem⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) = x := Subtype.ext hxe.symm
        rw [hxx]
        exact hk x hx
      · rw [hyk, sum_conv c _ _ (gmo_inj χ e hfr g') him k]
    have hy1 := hint c S g1 hfree himg hy
    have hy2 := hint c' S' g2 hfree' himg' hy'
    obtain ⟨hSS, hlam⟩ := (R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S hfree g1 hg1 hreal _ hy1).2.2.2.2.2
      S' hfree' g2 hg2 hreal' hy2
    subst hSS
    obtain ⟨-, hclo, hinv, -⟩ := HXR6.free_basic χ e hfree
    have hG : ∀ o ∈ R3.atoms χ e S', CoxeterSystem.geometricRepresentation cs g2 (R3.MoOf χ e o) =
        CoxeterSystem.geometricRepresentation cs g1 (R3.MoOf χ e o) := by
      intro o ho
      simp only [R3.MoOf, map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl (fun b hb => hlam b (HXR3Aux.atom_mem χ e hclo hinv ho hb).1)
    have himg2 : c'.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) := by
      rw [himg', himg]
      exact Finset.image_congr (by intro o ho; exact hG o ho)
    exact (Finset.image_injective Subtype.coe_injective himg2).symm

end T2PC

namespace T2PL

open F26 BASEPT T2P

/-- `C(D)`, the cone on the chart rays of `D`, is a chart cone. -/
private def PCH : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → R6.IsChartCone χ e q u (T3R.T2AB2.ConeD χ e q u D)

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a point of the closed cell of a free face realised at `g'` is in the relative interior of the cell of a sub-face. -/
private theorem subface (χ : Bicolouring cs) (e : Bool) {u g' : W} {S0 : Finset (B →₀ ℝ)} (hfree0 : R0.IsFree χ e S0)
    (hreal0 : R0B.IsRealised χ e u g' S0) (k : Finset (B →₀ ℝ) → ℝ) (hk : ∀ o ∈ R3.atoms χ e S0, 0 ≤ k o) :
    ∃ S1 : Finset (B →₀ ℝ), R0.IsFree χ e S1 ∧ R0B.IsRealised χ e u g' S1 ∧ S1 ⊆ S0 ∧
      (∑ o ∈ R3.atoms χ e S0, k o • CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) ∈
        R6.CellInt χ e g' S1 := by
  classical
  obtain ⟨-, hclo, hinv, -⟩ := HXR6.free_basic χ e hfree0
  let S1 := S0.filter (fun b => 0 < k ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)))
  have hS1 : S1 ⊆ S0 := Finset.filter_subset _ _
  have hclo1 : ∀ b ∈ S1, E3A.Flab (Glue.toF16 χ) e b ∈ S1 := by
    intro b hb
    have hb' := Finset.mem_filter.1 hb
    refine Finset.mem_filter.2 ⟨hclo b hb'.1, ?_⟩
    rw [hinv b hb'.1, Finset.pair_comm]
    exact hb'.2
  have hfree1 : R0.IsFree χ e S1 := by
    obtain ⟨hA1, hA2⟩ := HXR3Aux.gamma_sub (Glue.toF16 χ) hfree0.1
    refine ⟨HXR3Aux.gamma_mk (Glue.toF16 χ) (hS1.trans hA1)
      (fun a ha b hb hab => hA2 a (hS1 ha) b (hS1 hb) hab), ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hclo1 b hb
      · intro hx
        exact ⟨E3A.Flab (Glue.toF16 χ) e x, hclo1 x hx, hinv x (hS1 hx)⟩
    · intro j hj hmem
      exact hfree0.2.2 j hj (hS1 hmem)
  refine ⟨S1, hfree1, fun b hb => hreal0 b (hS1 hb), hS1, k, ?_, ?_⟩
  · intro o ho
    obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
    exact (Finset.mem_filter.1 hb).2
  · refine (Finset.sum_subset (Finset.image_subset_image hS1) (fun o ho ho1 => ?_)).symm
    obtain ⟨b, hb, -, rfl⟩ := HXR3Aux.atom_rep χ e ho
    have hnot : ¬ 0 < k ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) :=
      fun h => ho1 (HXR3Aux.mem_atoms χ e (Finset.mem_filter.2 ⟨hb, h⟩))
    have h0 : k ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)) = 0 :=
      le_antisymm (not_lt.1 hnot) (hk _ (HXR3Aux.mem_atoms χ e hb))
    rw [h0, zero_smul]

private theorem plast_of_pch (hCH : PCH) : PLAST := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx y hyX v S hhat hcar
  have hCh := hCH B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, -, S0, g', hfree0, -, hg', hreal0, y1, hy1X, hy1cell⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq
  -- the hat of a point of C is its image under g⁻¹
  have hatEq : ∀ z ∈ T3R.T2AB2.ConeD χ e q u D, ∀ w, R6.IsHat χ e q z w →
      w = CoxeterSystem.geometricRepresentation cs g⁻¹ z := by
    rintro z hz w ⟨hwD, h, hh, hw⟩
    have hgz : CoxeterSystem.geometricRepresentation cs g⁻¹ z ∈ R2.Dq χ e q := hgC ⟨z, hz, rfl⟩
    have hmul : h * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul hh hg
    have hw' : CoxeterSystem.geometricRepresentation cs (h * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ z) = w := by
      rw [HXR5.rep_mul, HXR5.rep_rep_inv, hw]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgz (by rw [hw']; exact hwD)
    rw [← hw', hfix]
  have hXC : ∀ z ∈ Xc χ e q u D y₀, z ∈ T3R.T2AB2.ConeD χ e q u D := fun z hz => hz.1.1
  have hnew : ∀ z ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D),
      CoxeterSystem.geometricRepresentation cs g⁻¹ z ∈
        R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D) := by
    rintro z ⟨hzC, w, S', hw, hS', hnS'⟩
    refine ⟨⟨z, hzC, rfl⟩, S', ?_, hnS'⟩
    rw [← hatEq z hzC w hw]
    exact hS'
  -- the sub-face at the point y1 of X in the cell of the hypothesis
  obtain ⟨k1, hk1, hy1eq⟩ := hy1cell
  obtain ⟨S1, hfree1, hreal1g', -, hy1int⟩ := subface χ e hfree0 hreal0 k1 hk1
  rw [← hy1eq] at hy1int
  obtain ⟨hhat1, hC01, hcar1, -, -, -⟩ :=
    R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S1 hfree1 g' hg' hreal1g' y1 hy1int
  have hy1C := hXC y1 hy1X
  have hv1 : CoxeterSystem.geometricRepresentation cs g'⁻¹ y1 = CoxeterSystem.geometricRepresentation cs g⁻¹ y1 :=
    hatEq y1 hy1C _ hhat1
  have hneg := (HXR6.cell_data hirr hcard χ e hq hu hfree1 hg' hreal1g' hy1int).2.2.2.1
  have hR4 := ((R4.unitProof_R4 B W M cs hirr hcard χ e q hq u hu _ hC01 S1 hcar1 g' hg' hneg).2 hreal1g').2
  have hw : g⁻¹ * g' ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.stab_inv hg) hg'
  have hwv : CoxeterSystem.geometricRepresentation cs (g⁻¹ * g') (CoxeterSystem.geometricRepresentation cs g'⁻¹ y1) =
      CoxeterSystem.geometricRepresentation cs g'⁻¹ y1 := by
    rw [HXR5.rep_mul, HXR5.rep_rep_inv, hv1]
  have hlam := hR4 _ hw hwv

  have hreal1 : R0B.IsRealised χ e u g S1 := by
    intro b hb
    obtain ⟨-, hclo1, -, -⟩ := HXR6.free_basic χ e hfree1
    have h1 := hreal1g' b hb
    have h2 := hlam _ (hclo1 b hb)
    have h3 := hlam b hb
    have hconj : R0B.conj u g = (g⁻¹ * g') * R0B.conj u g' * (g⁻¹ * g')⁻¹ := by
      simp only [R0B.conj]
      group
    have h4 : CoxeterSystem.geometricRepresentation cs (g⁻¹ * g')⁻¹ (E1.lamP (Glue.toF16 χ) e b) =
        E1.lamP (Glue.toF16 χ) e b := by
      conv_lhs => rw [← h3]
      exact HXR5.rep_inv_rep cs _ _
    rw [hconj, HXR5.rep_mul, HXR5.rep_mul, h4, h1, map_neg, h2]

  have hconn : ((CoxeterSystem.geometricRepresentation cs g⁻¹ y : B →₀ ℝ) : B → ℝ) ∈
      connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) ''
        R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D))
        ((CoxeterSystem.geometricRepresentation cs g⁻¹ y1 : B →₀ ℝ) : B → ℝ) := by
    let L := Finsupp.linearEquivFunOnFinite ℝ ℝ B
    let fL : (B → ℝ) →ₗ[ℝ] (B → ℝ) :=
      L.toLinearMap ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ L.symm.toLinearMap
    have hf : Continuous fL := LinearMap.continuous_of_finiteDimensional fL
    have hfx : ∀ x : B →₀ ℝ, fL (x : B → ℝ) =
        ((CoxeterSystem.geometricRepresentation cs g⁻¹ x : B →₀ ℝ) : B → ℝ) := by
      intro x
      simp [fL, L]
      rfl
    have hyc : (y : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D)) (y1 : B → ℝ) := by
      rw [← connectedComponentIn_eq hy1X.2]
      exact hyX.2
    have hy1m : (y1 : B → ℝ) ∈
        (fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) :=
      Set.mem_image_of_mem _ hy1X.1
    have h1 := hf.image_connectedComponentIn_subset hy1m
    have h2 : fL '' ((fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D)) ⊆
        (fun x : B →₀ ℝ => (x : B → ℝ)) ''
          R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D) := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, hnew z hz, (hfx z).symm⟩
    have h3 := h1 (Set.mem_image_of_mem fL hyc)
    have h4 := connectedComponentIn_mono _ h2 h3
    rw [hfx y, hfx y1] at h4
    exact h4
  have hR7 := R7.unitProof_R7 B W M cs hirr hcard χ e q hq u hu _ hCh g hg hgC _ (hnew y1 hy1X.1) _
    (hnew y hyX.1) hconn ⟨S1, hv1 ▸ hcar1, hreal1⟩
  have hvy : v = CoxeterSystem.geometricRepresentation cs g⁻¹ y := hatEq y (hXC y hyX) v hhat
  subst hvy
  have hrealS := hR7 S hcar
  have hC0 := (HXR7.hat_props hirr hcard χ e hq hCh hg hgC _ ⟨y, hXC y hyX, rfl⟩).2.1
  obtain ⟨hfreeS, k, hk, hvk, -⟩ := (R3.unitProof_R3 B W M cs hirr hcard χ e).1 _ hC0 S hcar
  refine ⟨hfreeS, hrealS, k, hk, ?_⟩
  have hy := congrArg (CoxeterSystem.geometricRepresentation cs g) hvk
  rw [HXR5.rep_rep_inv, map_sum] at hy
  rw [hy]
  exact Finset.sum_congr rfl (fun o _ => map_smul _ _ _)

end T2PL

namespace T2PH

open F26 BASEPT T2P

/-- `C(D)` is a face of the fan of `Φ_q`. -/
private def PFF : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → R5.IsFanFace cs q (T3R.T2AB2.ConeD χ e q u D)

private theorem pch_of_pff (hFF : PFF) : T2PL.PCH := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  have hff := hFF B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, -⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq
  have hmemC : ∀ R ∈ D3.chartRays χ e q u D, ∀ v ∈ R, v ∈ T3R.T2AB2.ConeD χ e q u D := by
    intro R hR v hv
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq]
    refine ⟨{v}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
    intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_sUnion.2 ⟨R, hR, hv⟩
  refine ⟨hff, ?_, g, hg, hgC, ?_⟩
  · intro y hy
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq] at hy
    obtain ⟨s, k, hs, -, rfl⟩ := hy
    show CoxeterSystem.geometricRepresentation cs u (∑ v ∈ s, k v • v) = -(∑ v ∈ s, k v • v)
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    obtain ⟨R, hR, hvR⟩ := Set.mem_sUnion.1 (hs hv)
    have hR' : R ⊆ D ∧ R6.IsChartCone χ e q u R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR
    have hvL : CoxeterSystem.geometricRepresentation cs u v = -v := hR'.2.1.2.1 hvR
    rw [map_smul, hvL, smul_neg]
  · rintro _ ⟨y, hy, rfl⟩
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq] at hy
    obtain ⟨s, k, hs, hk, rfl⟩ := hy
    rw [map_sum]
    simp only [map_smul]
    refine HXR6.C0_sum χ e s (fun v => CoxeterSystem.geometricRepresentation cs g⁻¹ v) k (fun v hv => ?_) hk
    obtain ⟨R, hR, hvR⟩ := Set.mem_sUnion.1 (hs hv)
    have hR' : R ⊆ D ∧ R6.IsChartCone χ e q u R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1 := hR
    obtain ⟨h, hh, hhD, hhC⟩ := hR'.2.1.2.2
    have hgv : CoxeterSystem.geometricRepresentation cs g⁻¹ v ∈ R2.Dq χ e q := hgC ⟨v, hmemC R hR v hvR, rfl⟩
    have hhv : CoxeterSystem.geometricRepresentation cs h⁻¹ v ∈ R2.Dq χ e q := hhD ⟨v, hvR, rfl⟩
    have hmul : h⁻¹ * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.stab_inv hh) hg
    have hw : CoxeterSystem.geometricRepresentation cs (h⁻¹ * g) (CoxeterSystem.geometricRepresentation cs g⁻¹ v) =
        CoxeterSystem.geometricRepresentation cs h⁻¹ v := by
      rw [HXR5.rep_mul, HXR5.rep_rep_inv]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgv (by rw [hw]; exact hhv)
    rw [hw] at hfix
    show CoxeterSystem.geometricRepresentation cs g⁻¹ v ∈ R0.C0 χ e
    rw [← hfix]
    exact hhC ⟨v, hvR, rfl⟩

end T2PH

namespace T2PY

open F26 BASEPT T2P

/-- `g⁻¹ C(D)` is the cone on the `ev i`, `i ∈ T ⊆ Δ`. -/
private def PCONE : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∃ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (T : Finset (B →₀ ℝ)),
      S4.IsSimpleOfDq χ e q Δ ∧ (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) ∧
      (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) ∧ T ⊆ Δ ∧
      (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D =
        {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i}

variable {B : Type} [Fintype B]

/-- a linear map carries a point of a connected component into the component of the image. -/
private theorem comp_map (A : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) {P Q : Set (B →₀ ℝ)} (hPQ : A '' P ⊆ Q) {a x : B →₀ ℝ} (ha : a ∈ P)
    (hx : (x : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' P) (a : B → ℝ)) :
    ((A x : B →₀ ℝ) : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' Q) ((A a : B →₀ ℝ) : B → ℝ) := by
  let L := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let fL : (B → ℝ) →ₗ[ℝ] (B → ℝ) := L.toLinearMap ∘ₗ A ∘ₗ L.symm.toLinearMap
  have hf : Continuous fL := LinearMap.continuous_of_finiteDimensional fL
  have hfx : ∀ z : B →₀ ℝ, fL (z : B → ℝ) = ((A z : B →₀ ℝ) : B → ℝ) := by
    intro z
    simp [fL, L]
    rfl
  have ham : (a : B → ℝ) ∈ (fun z : B →₀ ℝ => (z : B → ℝ)) '' P := Set.mem_image_of_mem _ ha
  have h1 := hf.continuousOn.image_connectedComponentIn_subset ham
  have h2 : fL '' ((fun z : B →₀ ℝ => (z : B → ℝ)) '' P) ⊆ (fun z : B →₀ ℝ => (z : B → ℝ)) '' Q := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨A z, hPQ ⟨z, hz, rfl⟩, (hfx z).symm⟩
  have h3 := connectedComponentIn_mono _ h2 (h1 (Set.mem_image_of_mem fL hx))
  rw [hfx x, hfx a] at h3
  exact h3

private theorem py_of (hS4 : S4.UNIT_S4) (hCH : T2PL.PCH) (hCONE : PCONE) : PY := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  have hCh := hCH B W M cs χ e q u Db D rv g y₀ hctx
  have hLAST := T2PL.plast_of_pch hCH B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨Δ, ev, T, hΔ, hev, hdual, hT, hcone⟩ := hCONE B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, hy₀, S0, g', -, -, -, -, y1, hy1X, -⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq
  set C := T3R.T2AB2.ConeD χ e q u D with hCdef
  let G := CoxeterSystem.geometricRepresentation cs g⁻¹
  let H := CoxeterSystem.geometricRepresentation cs g
  have hHG : ∀ z, H (G z) = z := fun z => HXR5.rep_rep_inv cs g z
  have hGH : ∀ z, G (H z) = z := fun z => by
    show CoxeterSystem.geometricRepresentation cs g⁻¹ (CoxeterSystem.geometricRepresentation cs g z) = z
    exact HXR5.rep_inv_rep cs g z
  have hatEq : ∀ z ∈ C, ∀ w, R6.IsHat χ e q z w → w = G z := by
    rintro z hz w ⟨hwD, h, hh, hw⟩
    have hgz : G z ∈ R2.Dq χ e q := hgC ⟨z, hz, rfl⟩
    have hmul : h * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul hh hg
    have hw' : CoxeterSystem.geometricRepresentation cs (h * g) (G z) = w := by
      show CoxeterSystem.geometricRepresentation cs (h * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ z) = w
      rw [HXR5.rep_mul, HXR5.rep_rep_inv, hw]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgz (by rw [hw']; exact hwD)
    rw [← hw', hfix]
  have hnew : ∀ z ∈ T3R.T2AB2.NewIn χ e q C, G z ∈ R7.NewSet χ e q (G '' C) := by
    rintro z ⟨hzC, w, S', hw, hS', hnS'⟩
    refine ⟨⟨z, hzC, rfl⟩, S', ?_, hnS'⟩
    rw [← hatEq z hzC w hw]
    exact hS'
  have hback : ∀ v ∈ R7.NewSet χ e q (G '' C), H v ∈ T3R.T2AB2.NewIn χ e q C := by
    rintro v ⟨⟨z, hzC, rfl⟩, S', hS', hnS'⟩
    rw [hHG]
    refine ⟨hzC, G z, S', ⟨hgC ⟨z, hzC, rfl⟩, g⁻¹, HXR4Aux.stab_inv hg, rfl⟩, hS', hnS'⟩
  have hGimg : G '' T3R.T2AB2.NewIn χ e q C ⊆ R7.NewSet χ e q (G '' C) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hnew z hz
  have hHimg : H '' R7.NewSet χ e q (G '' C) ⊆ T3R.T2AB2.NewIn χ e q C := by
    rintro _ ⟨z, hz, rfl⟩
    exact hback z hz
  have hv₀ := hnew y₀ hy₀
  have hX : {v | v ∈ R7.NewSet χ e q (G '' C) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q (G '' C)) ((G y₀ : B →₀ ℝ) : B → ℝ)} =
      G '' Xc χ e q u D y₀ := by
    ext v
    constructor
    · rintro ⟨hv, hvc⟩
      refine ⟨H v, ⟨hback v hv, ?_⟩, hGH v⟩
      have := comp_map H hHimg hv₀ hvc
      rwa [hHG] at this
    · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
      exact ⟨hnew y hy, comp_map G hGimg hy₀ hyc⟩
  -- the hypothesis of Theorem 10.4 at `g⁻¹ y1`
  have hexS : ∃ v ∈ G '' Xc χ e q u D y₀, ∃ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S ∧ R0B.IsRealised χ e u g S := by
    obtain ⟨-, w, S', hw, hS', -⟩ := hy1X.1
    have hwG := hatEq y1 hy1X.1.1 w hw
    refine ⟨G y1, ⟨y1, hy1X, rfl⟩, S', hwG ▸ hS', (hLAST y1 hy1X w S' hw hS').2.1⟩
  have hmain := hS4 B W M cs hirr hcard χ e q hq u hu C hCh g hg hgC Δ ev T hΔ hev hdual hT hcone (G y₀) hv₀
  simp only at hmain
  rw [hX] at hmain
  obtain ⟨⟨Y, ⟨hYp, hYeq⟩, -⟩, -⟩ := hmain hexS
  exact ⟨Y, hYp, hYeq⟩

end T2PY

namespace T2PX

open F26 BASEPT T2P

/-- a point of `span C(D)` is in `C(D)` iff every coordinate form is `≥ 0` at it. -/
private def PWS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∀ Ws : Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ),
      (∀ w, w ∈ Ws ↔ ∃ v ∈ rv, T3R.T2AB2.IsCoordOf rv v w) →
      ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D),
        ((y : B →₀ ℝ) ∈ T3R.T2AB2.ConeD χ e q u D ↔ ∀ w ∈ Ws, 0 ≤ w y)

/-- the form `(γ, ·)` as a linear map. -/
private noncomputable def formL {B : Type} [Fintype B] (M : CoxeterMatrix B) (γ : B →₀ ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun := fun y => E1.formP M γ y
  map_add' := by
    intro x y
    unfold E1.formP
    simp only [map_add]
    ring
  map_smul' := by
    intro c x
    unfold E1.formP
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    ring

private theorem pxs_of (hWS : PWS) : PXS := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  have hws := hWS B W M cs χ e q u Db D rv g y₀ hctx Ws hch.1
  obtain ⟨hYp, hYeq⟩ := hY
  classical
  have hN := HXH6Aux.nq_cc (cs := cs) χ e q
  have hd := (C2d.unitProof_C2d B W M cs χ e (R0.NQ cs q) Y hN hYp).1
  have hXc : ∀ y, y ∈ Xc χ e q u D y₀ ↔
      y ∈ T3R.T2AB2.ConeD χ e q u D ∧ CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ Y := by
    intro y
    constructor
    · intro hy
      have h1 : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈
          (CoxeterSystem.geometricRepresentation cs g⁻¹) '' Xc χ e q u D y₀ := ⟨y, hy, rfl⟩
      rw [hYeq] at h1
      exact ⟨hy.1.1, h1.1⟩
    · rintro ⟨hyC, hyY⟩
      have h1 : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈
          Y ∩ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D := ⟨hyY, y, hyC, rfl⟩
      rw [← hYeq] at h1
      obtain ⟨z, hz, hzy⟩ := h1
      have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g) hzy
      rw [HXR5.rep_rep_inv, HXR5.rep_rep_inv] at h2
      rwa [h2] at hz
  have hLs : ∀ x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), (∀ l ∈ Ls, 0 < l x) ↔
      CoxeterSystem.geometricRepresentation cs g⁻¹ (x : B →₀ ℝ) ∈ Y := by
    intro x
    rw [hd]
    constructor
    · intro hl
      refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
      · have hmem : (formL M γ ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ
            (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype) ∈ Ls :=
          (hch.2.2.1 _).2 (Or.inl ⟨γ, hγ, fun y => rfl⟩)
        exact hl _ hmem
      · have hmem : (-(formL M γ ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ
            (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype)) ∈ Ls :=
          (hch.2.2.1 _).2 (Or.inr ⟨γ, hγ, fun y => rfl⟩)
        have h1 := hl _ hmem
        have h2 : (-(formL M γ ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ
            (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype)) x =
            -E1.formP M γ (CoxeterSystem.geometricRepresentation cs g⁻¹ (x : B →₀ ℝ)) := rfl
        rw [h2] at h1
        linarith
    · rintro ⟨hP, hM⟩ l hl
      rcases (hch.2.2.1 l).1 hl with ⟨γ, hγ, hlγ⟩ | ⟨γ, hγ, hlγ⟩
      · rw [hlγ]
        exact hP γ hγ
      · rw [hlγ]
        linarith [hM γ hγ]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (∀ w ∈ Ws, 0 ≤ w x) ∧ ∀ l ∈ Ls, 0 < l x := hx
    exact (hXc _).2 ⟨(hws x).2 hx'.1, (hLs x).1 hx'.2⟩
  · intro hy
    obtain ⟨hyC, hyY⟩ := (hXc y).1 hy
    let x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := ⟨y, Submodule.subset_span hyC⟩
    have hx : x ∈ Xset Ws Ls := by
      show (∀ w ∈ Ws, 0 ≤ w x) ∧ ∀ l ∈ Ls, 0 < l x
      exact ⟨(hws x).1 hyC, (hLs x).2 hyY⟩
    exact ⟨x, hx, rfl⟩

end T2PX

namespace T2PW

open F26 BASEPT T2P

/-- the chosen ray vectors are linearly independent. -/
private def PRVLI : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ → LinearIndependent ℝ (fun v : rv => (v : B →₀ ℝ))

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

private theorem c0_coord {χ : Bicolouring cs} {e : Bool} {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) (i : B) : 0 ≤ v i := by
  obtain ⟨t, ht, rfl⟩ := hv
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg (fun j _ => ?_)
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg (ht j) ?_
  simp only [simpleRoot]
  classical
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

private theorem ray_nonneg {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {D R : Set (B →₀ ℝ)}
    (hR : R ∈ D3.chartRays χ e q u D) {vR v : B →₀ ℝ} (hvR0 : vR ≠ 0) (hvR : vR ∈ R) (hv : v ∈ R) :
    ∃ c : ℝ, 0 ≤ c ∧ v = c • vR := by
  obtain ⟨-, hch, h1⟩ := hR
  have hle : Submodule.span ℝ {vR} ≤ Submodule.span ℝ R := Submodule.span_mono (Set.singleton_subset_iff.2 hvR)
  have heq : Submodule.span ℝ {vR} = Submodule.span ℝ R :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hvR0, h1])
  have hvs : v ∈ Submodule.span ℝ {vR} := heq ▸ Submodule.subset_span hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvs
  refine ⟨c, ?_, rfl⟩
  by_contra hc
  push_neg at hc
  obtain ⟨h, -, -, hhC⟩ := hch.2.2
  have hA := hhC ⟨_, hv, rfl⟩
  have hB := hhC ⟨_, hvR, rfl⟩
  apply hvR0
  have hz : CoxeterSystem.geometricRepresentation cs h⁻¹ vR = 0 := by
    ext i
    have a1 := c0_coord hA i
    have a2 := c0_coord hB i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at a1
    rw [Finsupp.zero_apply]
    exact le_antisymm (by nlinarith) a2
  have h3 := congrArg (CoxeterSystem.geometricRepresentation cs h) hz
  rwa [HXR5.rep_rep_inv, map_zero] at h3

private theorem mem_cone_of_ray {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {D : Set (B →₀ ℝ)} {v : B →₀ ℝ}
    (hv : v ∈ ⋃₀ D3.chartRays χ e q u D) : v ∈ T3R.T2AB2.ConeD χ e q u D := by
  simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq]
  refine ⟨{v}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
  intro x hx
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
  subst hx
  exact hv

private theorem pws_of (hLI : PRVLI) : T2PX.PWS := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Ws hWs y
  have hli := hLI B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨-, -, -, -, -, -, hrv1, hrv2, -⟩ := hctx
  classical
  have hrvE : ∀ v ∈ rv, v ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) :=
    fun v hv => Submodule.subset_span (T2PF.rv_mem_cone hrv1 v hv)
  constructor
  · intro hyC w hw
    obtain ⟨v0, hv0, hcw⟩ := (hWs w).1 hw
    have hyC' := hyC
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq] at hyC'
    obtain ⟨s, k, hs, hk, hy⟩ := hyC'
    have hvE : ∀ v ∈ s, v ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) :=
      fun v hv => Submodule.subset_span (mem_cone_of_ray (hs hv))
    have hyx : y = ∑ v ∈ s.attach,
        k v • (⟨v, hvE v v.2⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [Finset.sum_attach s (fun v => k v • v)]
      exact hy
    rw [hyx, map_sum]
    refine Finset.sum_nonneg (fun v _ => ?_)
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (hk v v.2) ?_
    obtain ⟨R, hR, hvR⟩ := Set.mem_sUnion.1 (hs v.2)
    obtain ⟨vR, ⟨hvRrv, hvRR⟩, -⟩ := hrv2 R hR
    obtain ⟨c, hc, hvc⟩ := ray_nonneg hR (hrv1 vR hvRrv).1 hvRR hvR
    have hsub : (⟨(v : B →₀ ℝ), hvE v v.2⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) =
        c • (⟨vR, hrvE vR hvRrv⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) :=
      Subtype.ext (by simp [hvc])
    rw [hsub, map_smul, hcw ⟨vR, hrvE vR hvRrv⟩ vR hvRrv rfl, smul_eq_mul]
    split_ifs <;> nlinarith
  · intro hw
    have hrange : Set.range (fun v : rv => (v : B →₀ ℝ)) = (rv : Set (B →₀ ℝ)) := by
      ext x
      simp
    have hle : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) ≤
        Submodule.span ℝ (Set.range (fun v : rv => (v : B →₀ ℝ))) := by
      rw [hrange]
      exact Submodule.span_le.2 (T2PF.cone_sub_span hrv1 hrv2)
    let cw : rv → (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ) := fun v0 =>
      (Finsupp.lapply v0) ∘ₗ hli.repr ∘ₗ Submodule.inclusion hle
    have hcw : ∀ v0 : rv, T3R.T2AB2.IsCoordOf rv (v0 : B →₀ ℝ) (cw v0) := by
      rintro ⟨v0, hv0⟩ x v' hv' hx
      show hli.repr (Submodule.inclusion hle x) ⟨v0, hv0⟩ = _
      rw [hli.repr_eq_single ⟨v', hv'⟩ (Submodule.inclusion hle x) hx, Finsupp.single_apply]
      simp only [Subtype.mk.injEq]
    have hnn : ∀ v0 : rv, 0 ≤ hli.repr (Submodule.inclusion hle y) v0 := by
      intro v0
      exact hw (cw v0) ((hWs _).2 ⟨v0, v0.2, hcw v0⟩)
    have hy' : (y : B →₀ ℝ) = Finsupp.linearCombination ℝ (fun v : rv => (v : B →₀ ℝ))
        (hli.repr (Submodule.inclusion hle y)) := (hli.linearCombination_repr (Submodule.inclusion hle y)).symm
    simp only [T3R.T2AB2.ConeD, Set.mem_setOf_eq]
    refine ⟨rv, fun v => if h : v ∈ rv then hli.repr (Submodule.inclusion hle y) ⟨v, h⟩ else 0, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨-, R, hR, hvR⟩ := hrv1 v hv
      exact Set.mem_sUnion.2 ⟨R, hR, hvR⟩
    · intro v hv
      simp only [dif_pos hv]
      exact hnn _
    · rw [hy', Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
        ← Finset.sum_coe_sort rv (fun v => (if h : v ∈ rv then hli.repr (Submodule.inclusion hle y) ⟨v, h⟩ else 0) • v)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [dif_pos i.2]

end T2PW

namespace T2P0

open F26 BASEPT T2P

/-- the chart-ray description of `C(D)` (Lemma 11.3). -/
private def PWALL : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∃ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (T : Finset (B →₀ ℝ)),
      S4.IsSimpleOfDq χ e q Δ ∧ (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) ∧
      (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) ∧ T ⊆ Δ ∧
      (CoxeterSystem.geometricRepresentation cs g⁻¹) '' T3R.T2AB2.ConeD χ e q u D =
        {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} ∧
      ∃ (idx : (B →₀ ℝ) → (B →₀ ℝ)) (sc : (B →₀ ℝ) → ℝ), ∀ v ∈ rv, idx v ∈ T ∧ 0 < sc v ∧
        CoxeterSystem.geometricRepresentation cs g⁻¹ v = sc v • ev (idx v) ∧ ∀ v' ∈ rv, idx v' = idx v → v' = v

private theorem pcone_of_pwall (hW : PWALL) : T2PY.PCONE := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  obtain ⟨Δ, ev, T, h1, h2, h3, h4, h5, -⟩ := hW B W M cs χ e q u Db D rv g y₀ hctx
  exact ⟨Δ, ev, T, h1, h2, h3, h4, h5⟩

/-- two forms on `span C(D)` that agree on the chosen ray vectors are equal. -/
private theorem agree {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {u : W} {D : Set (B →₀ ℝ)} {rv : Finset (B →₀ ℝ)}
    (hrv1 : ∀ v ∈ rv, v ≠ 0 ∧ ∃ R ∈ D3.chartRays χ e q u D, v ∈ R)
    (hrv2 : ∀ R ∈ D3.chartRays χ e q u D, ∃! v, v ∈ rv ∧ v ∈ R)
    (w1 w2 : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) →ₗ[ℝ] ℝ)
    (h : ∀ v' ∈ rv, ∀ x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), (x : B →₀ ℝ) = v' → w1 x = w2 x) :
    w1 = w2 := by
  have hsub : (rv : Set (B →₀ ℝ)) ⊆
      (LinearMap.eqLocus w1 w2).map (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype := by
    intro v' hv'
    have hv'E : v' ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) :=
      Submodule.subset_span (T2PF.rv_mem_cone hrv1 v' (Finset.mem_coe.1 hv'))
    exact Submodule.mem_map.2 ⟨⟨v', hv'E⟩, LinearMap.mem_eqLocus.2 (h v' (Finset.mem_coe.1 hv') ⟨v', hv'E⟩ rfl), rfl⟩
  have hspan : Submodule.span ℝ (rv : Set (B →₀ ℝ)) ≤
      (LinearMap.eqLocus w1 w2).map (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype :=
    Submodule.span_le.2 hsub
  ext x
  have hx : (x : B →₀ ℝ) ∈ Submodule.span ℝ (rv : Set (B →₀ ℝ)) :=
    (Submodule.span_le.2 (T2PF.cone_sub_span hrv1 hrv2)) x.2
  obtain ⟨x', hx', hxx⟩ := Submodule.mem_map.1 (hspan hx)
  have hx'x : x' = x := Subtype.ext hxx
  rw [← hx'x]
  exact LinearMap.mem_eqLocus.1 hx'

private theorem pp0_of (hS4 : S4.UNIT_S4) (hCH : T2PL.PCH) (hW : PWALL) (hXS : PXS) : PP0 := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  have hCh := hCH B W M cs χ e q u Db D rv g y₀ hctx
  have hLAST := T2PL.plast_of_pch hCH B W M cs χ e q u Db D rv g y₀ hctx
  have hxs := hXS B W M cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  obtain ⟨Δ, ev, T, hΔ, hev, hdual, hT, hcone, idx, sc, hidx⟩ := hW B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, hrv1, hrv2, hg, hgC, hy₀, S0, g', -, -, -, -, y1, hy1X, -⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq
  let G := CoxeterSystem.geometricRepresentation cs g⁻¹
  let H := CoxeterSystem.geometricRepresentation cs g
  have hHG : ∀ z, H (G z) = z := fun z => HXR5.rep_rep_inv cs g z
  have hGH : ∀ z, G (H z) = z := fun z => by
    show CoxeterSystem.geometricRepresentation cs g⁻¹ (CoxeterSystem.geometricRepresentation cs g z) = z
    exact HXR5.rep_inv_rep cs g z
  have hatEq : ∀ z ∈ (T3R.T2AB2.ConeD χ e q u D), ∀ w, R6.IsHat χ e q z w → w = G z := by
    rintro z hz w ⟨hwD, h, hh, hw⟩
    have hgz : G z ∈ R2.Dq χ e q := hgC ⟨z, hz, rfl⟩
    have hmul : h * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul hh hg
    have hw' : CoxeterSystem.geometricRepresentation cs (h * g) (G z) = w := by
      show CoxeterSystem.geometricRepresentation cs (h * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ z) = w
      rw [HXR5.rep_mul, HXR5.rep_rep_inv, hw]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgz (by rw [hw']; exact hwD)
    rw [← hw', hfix]
  have hnew : ∀ z ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D), G z ∈ R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)) := by
    rintro z ⟨hzC, w, S', hw, hS', hnS'⟩
    refine ⟨⟨z, hzC, rfl⟩, S', ?_, hnS'⟩
    rw [← hatEq z hzC w hw]
    exact hS'
  have hback : ∀ v ∈ R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)), H v ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) := by
    rintro v ⟨⟨z, hzC, rfl⟩, S', hS', hnS'⟩
    rw [hHG]
    refine ⟨hzC, G z, S', ⟨hgC ⟨z, hzC, rfl⟩, g⁻¹, HXR4Aux.stab_inv hg, rfl⟩, hS', hnS'⟩
  have hGimg : G '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) ⊆ R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hnew z hz
  have hHimg : H '' R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)) ⊆ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hback z hz
  have hv₀ := hnew y₀ hy₀
  have hX : {v | v ∈ R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D)) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q (G '' (T3R.T2AB2.ConeD χ e q u D))) ((G y₀ : B →₀ ℝ) : B → ℝ)} =
      G '' Xc χ e q u D y₀ := by
    ext v
    constructor
    · rintro ⟨hv, hvc⟩
      refine ⟨H v, ⟨hback v hv, ?_⟩, hGH v⟩
      have := T2PY.comp_map H hHimg hv₀ hvc
      rwa [hHG] at this
    · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
      exact ⟨hnew y hy, T2PY.comp_map G hGimg hy₀ hyc⟩
  -- the hypothesis of Theorem 10.4 at `g⁻¹ y1`
  have hexS : ∃ v ∈ G '' Xc χ e q u D y₀, ∃ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S ∧ R0B.IsRealised χ e u g S := by
    obtain ⟨-, w, S', hw, hS', -⟩ := hy1X.1
    have hwG := hatEq y1 hy1X.1.1 w hw
    refine ⟨G y1, ⟨y1, hy1X, rfl⟩, S', hwG ▸ hS', (hLAST y1 hy1X w S' hw hS').2.1⟩
  have hmain := hS4 B W M cs hirr hcard χ e q hq u hu (T3R.T2AB2.ConeD χ e q u D) hCh g hg hgC Δ ev T hΔ hev hdual hT hcone (G y₀) hv₀
  simp only at hmain
  rw [hX] at hmain
  obtain ⟨-, hZ⟩ := hmain hexS
  have hkey : ∀ w ∈ Ws, ∃ i ∈ T, ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D),
      (w y = 0 ↔ E1.formP M i (G (y : B →₀ ℝ)) = 0) := by
    intro w hw
    obtain ⟨v0, hv0, hcw⟩ := (hch.1 w).1 hw
    obtain ⟨hi0T, hc0, -, -⟩ := hidx v0 hv0
    refine ⟨idx v0, hi0T, ?_⟩
    have hEq : (T2PX.formL M (idx v0) ∘ₗ (CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ₗ
        (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)).subtype) = sc v0 • w := by
      apply agree hrv1 hrv2
      intro v' hv' x hx
      obtain ⟨hi'T, -, hg', hinj'⟩ := hidx v' hv'
      simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply]
      show E1.formP M (idx v0) (CoxeterSystem.geometricRepresentation cs g⁻¹ (x : B →₀ ℝ)) = _
      rw [hcw x v' hv' hx, hx, hg']
      have hlin : E1.formP M (idx v0) (sc v' • ev (idx v')) = sc v' * E1.formP M (idx v0) (ev (idx v')) := by
        unfold E1.formP
        simp only [map_smul, smul_eq_mul]
        ring
      rw [hlin, hdual _ (hT hi0T) _ (hT hi'T)]
      by_cases hvv : v' = v0
      · subst hvv
        simp
      · have hne : idx v0 ≠ idx v' := fun h => hvv (hinj' v0 hv0 h).symm
        simp [hne, hvv]
    intro y
    have h1 := LinearMap.congr_fun hEq y
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply] at h1
    have h2 : E1.formP M (idx v0) (G (y : B →₀ ℝ)) = sc v0 * w y := h1
    constructor
    · intro h
      rw [h2, h, mul_zero]
    · intro h
      rw [h2] at h
      exact (mul_eq_zero.1 h).resolve_left hc0.ne'
  obtain ⟨x, hxX, hxZ⟩ := hZ (T.filter (fun i => ∃ x ∈ G '' Xc χ e q u D y₀, E1.formP M i x = 0))
    (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.1 hi).2)
  obtain ⟨y, hyX, rfl⟩ := hxX
  have hyE : y ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := Submodule.subset_span hyX.1.1
  have hp0 : (⟨y, hyE⟩ : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) ∈ Xset Ws Ls := by
    have h1 : y ∈ (fun y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (y : B →₀ ℝ)) '' Xset Ws Ls := by
      rw [hxs]
      exact hyX
    obtain ⟨z, hz, hzy⟩ := h1
    have h2 : z = ⟨y, hyE⟩ := Subtype.ext hzy
    rwa [← h2]
  refine ⟨⟨y, hyE⟩, hp0, fun w hw hmeet => ?_⟩
  obtain ⟨i, hiT, hi⟩ := hkey w hw
  obtain ⟨z, hz, hwz⟩ := hmeet
  have hzX : (z : B →₀ ℝ) ∈ Xc χ e q u D y₀ := by
    rw [← hxs]
    exact ⟨z, hz, rfl⟩
  have hiZ : i ∈ T.filter (fun i => ∃ x ∈ G '' Xc χ e q u D y₀, E1.formP M i x = 0) :=
    Finset.mem_filter.2 ⟨hiT, G z, ⟨z, hzX, rfl⟩, (hi z).1 hwz⟩
  exact (hi ⟨y, hyE⟩).2 (hxZ i hiZ)

end T2P0

namespace T2PFF

open F26 BASEPT T2P

private theorem pff_of_pwall (hW : T2P0.PWALL) : T2PH.PFF := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  obtain ⟨Δ, ev, T, hΔ, hev, hdual, hT, hcone, -⟩ := hW B W M cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, -⟩ := hctx
  classical
  obtain ⟨ρ, hρV, hreg, hPos, hDqc⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).1 (hΔ.1 hδ)
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hp => hΔ.2.2 γ ((hPos γ).2 ⟨hγ, hp⟩)
  have hd1 : ∀ i ∈ Δ, E1.formP M i (ev i) = 1 := fun i hi => by rw [hdual i hi i hi, if_pos rfl]
  have hd0 : ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → E1.formP M i (ev l) = 0 :=
    fun i hi l hl h => by rw [hdual i hi l hl, if_neg h]
  have hy1V : (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i) ∈ R0.VQ cs q :=
    Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (hev i (hT hi)))
  have hy1 : ∀ δ ∈ Δ, E1.formP M δ (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i) = if δ ∈ T then 1 else 0 :=
    fun δ hδ => HXD3Lib.dual_sum Δ T hT ev hd1 hd0 (fun _ => (1 : ℝ)) hδ
  have hy1nn : ∀ δ ∈ Δ, 0 ≤ E1.formP M δ (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i) := by
    intro δ hδ
    rw [hy1 δ hδ]
    split_ifs <;> norm_num
  have hface := HXD3Lib.face_cone q ρ hreg Δ hΔP hgen ev hev hd1 hd0 hy1V hy1nn
  have hfilt : Δ.filter (fun i => 0 < E1.formP M i (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i)) = T := by
    ext i
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hp⟩
      rw [hy1 i hi] at hp
      by_contra hn
      rw [if_neg hn] at hp
      exact lt_irrefl 0 hp
    · intro hi
      refine ⟨hT hi, ?_⟩
      rw [hy1 i (hT hi), if_pos hi]
      norm_num
  rw [hfilt] at hface
  have hC : T3R.T2AB2.ConeD χ e q u D =
      R5.FanFaceOf cs q (HXR5.signVec M (CoxeterSystem.geometricRepresentation cs g
        (∑ i ∈ T, (fun _ => (1 : ℝ)) i • ev i))) := by
    rw [← HXD3Lib.stab_face q hg, hface]
    have h1 := HXD3Lib.image_inv_image (cs := cs) g (T3R.T2AB2.ConeD χ e q u D)
    rw [hcone] at h1
    exact h1.symm
  exact ⟨_, ⟨_, HXR5.stab_VQ cs q hg hy1V, fun γ _ => rfl⟩, hC⟩

end T2PFF

namespace T2PA

open F26 BASEPT T2P

/-- apply `g⁻¹` and pair with `δ_{i(v)}` (the `ev` are dual to `Δ`, `v ↦ i(v)` injective). -/
private theorem prvli_of_pwall (hW : T2P0.PWALL) : T2PW.PRVLI := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  obtain ⟨Δ, ev, T, -, -, hdual, hT, -, idx, sc, hidx⟩ := hW B W M cs χ e q u Db D rv g y₀ hctx
  classical
  apply LinearIndependent.of_comp (CoxeterSystem.geometricRepresentation cs g⁻¹)
  rw [linearIndependent_iff']
  intro s c hs i0 hi0
  obtain ⟨hi0T, hc0, -, -⟩ := hidx i0 i0.2
  have h1 := congrArg (T2PX.formL M (idx i0)) hs
  rw [map_sum, map_zero] at h1
  have h2 : ∀ i ∈ s, T2PX.formL M (idx i0)
      (c i • ((CoxeterSystem.geometricRepresentation cs g⁻¹) ∘ fun v : rv => (v : B →₀ ℝ)) i) =
      if i = i0 then c i * sc i else 0 := by
    intro i _
    obtain ⟨hiT, -, hgi, hinj⟩ := hidx i i.2
    rw [map_smul, Function.comp_apply, hgi, map_smul]
    simp only [smul_eq_mul]
    change c i * (sc i * E1.formP M (idx i0) (ev (idx i))) = _
    rw [hdual _ (hT hi0T) _ (hT hiT)]
    by_cases h : i = i0
    · subst h
      simp
    · have hne : idx i0 ≠ idx i := fun hh => h (Subtype.ext (hinj i0 i0.2 hh).symm)
      simp [hne, h]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' s i0, if_pos hi0] at h1
  exact (mul_eq_zero.1 h1).resolve_right hc0.ne'

private theorem unit_of (hS4 : S4.UNIT_S4) (hW : T2P0.PWALL) (hCOV : PCOV) (hCE : PCELLX) :
    T3R.T2AB2.UNIT_T2AB2 := by
  have hCH := T2PH.pch_of_pff (T2PFF.pff_of_pwall hW)
  have hXS := T2PX.pxs_of (T2PW.pws_of (prvli_of_pwall hW))
  exact unit_of_pieces (T2PY.py_of hS4 hCH (T2P0.pcone_of_pwall hW)) T2PF.pfin T2PC.pcx T2PF.pli hXS hCOV hCE
    (T2PL.plast_of_pch hCH) (T2P0.pp0_of hS4 hCH hW hXS)

end T2PA

namespace T2PWL

open F26

section W

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

open HXD7C1 HXD11T Classical in

private theorem exists_simple (hn : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) :
    ∃ Δ : Finset (B →₀ ℝ), S4.IsSimpleOfDq χ e q Δ := by
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  set x : W := F9.altProd (χ.prod (!e)) (χ.prod e) (χ.order / 2) with hx
  set g0 : (B →₀ ℝ) →ₗ[ℝ] ℝ := heightForm(B) ∘ₗ (CoxeterSystem.geometricRepresentation cs x⁻¹) with hg0def
  have hroot : ∀ γ ∈ R0.PhiQ cs q, CoxeterSystem.geometricRepresentation cs x⁻¹ γ ∈ roots cs :=
    fun γ hγ => F26.Glue.geometricRepresentation_mem_roots cs x⁻¹ hγ.1
  have hPos : R2.PosSys χ e q = positiveAt cs q g0 := by
    ext γ
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      show 0 < heightForm(B) (CoxeterSystem.geometricRepresentation cs x⁻¹ γ)
      exact (pos_iff (hroot γ h1)).mp h2
    · intro h
      have h1 : γ ∈ R0.PhiQ cs q := h.1
      have h2 : 0 < heightForm(B) (CoxeterSystem.geometricRepresentation cs x⁻¹ γ) := h.2
      exact ⟨h1, (pos_iff (hroot γ h1)).mpr h2⟩
  have hg0 : ∀ γ ∈ R0.PhiQ cs q, g0 γ ≠ 0 := by
    intro γ hγ
    show heightForm(B) (CoxeterSystem.geometricRepresentation cs x⁻¹ γ) ≠ 0
    rcases root_cases (hroot γ hγ) with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber cs q
  set z : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := CoxeterSystem.geometricRepresentation cs w with hz
  set zi : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := CoxeterSystem.geometricRepresentation cs w⁻¹ with hzi
  have hzz : ∀ x, zi (z x) = x := fun x => by
    rw [hz, hzi, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hzz' : ∀ x, z (zi x) = x := fun x => by
    rw [hz, hzi, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hz_iso : ∀ x y, E1.formP M (z x) (z y) = E1.formP M x y := fun x y => by
    rw [fP_def, fP_def, hz]
    exact congrArg (2 * ·) (F26.Glue.geometricForm_geometricRepresentation cs w x y)
  have hz_root : ∀ {γ}, γ ∈ roots cs → z γ ∈ roots cs := fun {γ} h =>
    F26.Glue.geometricRepresentation_mem_roots cs w h
  have hzi_root : ∀ {γ}, γ ∈ roots cs → zi γ ∈ roots cs := fun {γ} h =>
    F26.Glue.geometricRepresentation_mem_roots cs w⁻¹ h
  set q' := z q with hq'
  set Ψ : Set (B →₀ ℝ) := R0.PhiQ cs q' with hΨdef
  set g1 : (B →₀ ℝ) →ₗ[ℝ] ℝ := g0 ∘ₗ zi with hg1def
  have hmemΨ : ∀ γ', γ' ∈ Ψ → zi γ' ∈ R0.PhiQ cs q := by
    intro γ' hγ'
    refine ⟨hzi_root hγ'.1, ?_⟩
    have := hz_iso (zi γ') q
    rw [hzz'] at this
    rw [← this]
    exact hγ'.2
  have hmemΨ' : ∀ γ, γ ∈ R0.PhiQ cs q → z γ ∈ Ψ := by
    intro γ hγ
    exact ⟨hz_root hγ.1, by rw [hq', hz_iso]; exact hγ.2⟩
  have hPeq : z '' positiveAt cs q g0 = positiveAt cs q' g1 := by
    ext γ'
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨hmemΨ' γ hγ.1, by show 0 < g0 (zi (z γ)); rw [hzz]; exact hγ.2⟩
    · intro h
      have hm : γ' ∈ Ψ := h.1
      have hp : 0 < g1 γ' := h.2
      exact ⟨zi γ', ⟨hmemΨ γ' hm, hp⟩, hzz' γ'⟩
  have hg1 : ∀ γ ∈ Ψ, g1 γ ≠ 0 := fun γ hγ => hg0 _ (hmemΨ γ hγ)
  have hL0 : ∀ γ ∈ Ψ, heightForm(B) γ ≠ 0 := by
    intro γ hγ
    rcases root_cases hγ.1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  have hCSK := dominant_CS (cs := cs) (q' := q') (fun i => hw i)
  -- the transport, run from the dominant functional `heightForm(B)` to `g1`
  obtain ⟨T, hTi, -, hT⟩ := conj_pos (cs := cs) q' g1 hg1 _ heightForm(B) _ hL0 hCSK rfl
  obtain ⟨Δ1, hCS2⟩ : ∃ Δ1 : Finset (B →₀ ℝ), CS (positiveAt cs q' g1) Δ1 :=
    ⟨_, by rw [← hT]; exact CS_map hCSK T hTi⟩
  have hzi_inj : Function.Injective zi := Function.LeftInverse.injective hzz'
  have hCS3 := CS_map hCS2 zi hzi_inj
  have hPeq' : zi '' positiveAt cs q' g1 = positiveAt cs q g0 := by
    rw [← hPeq, Set.image_image]
    simp only [hzz, Set.image_id']
  rw [hPeq', ← hPos] at hCS3
  exact ⟨_, hCS3⟩

end W

private theorem exists_rep_f {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ v, v ≠ 0 → 0 < Bf v v)
    (U : Submodule ℝ V) (f : Module.Dual ℝ U) : ∃ ρ ∈ U, ∀ u (hu : u ∈ U), Bf u ρ = f ⟨u, hu⟩ := by
  let Br : LinearMap.BilinForm ℝ U := Bf.restrict U
  have hBr : ∀ x n : U, Br x n = Bf (x : V) (n : V) := fun x n => rfl
  have key : ∀ x : U, (∀ n : U, Br x n = 0) → x = 0 := by
    intro x hx
    by_contra hne
    have hx0 : (x : V) ≠ 0 := fun h => hne (Subtype.ext (by simpa using h))
    have h1 := hpos (x : V) hx0
    have h2 := hx x
    rw [hBr] at h2
    linarith
  have hnd : Br.Nondegenerate :=
    ⟨key, fun n hn => key n (fun m => by rw [hBr, hsymm, ← hBr]; exact hn m)⟩
  refine ⟨((Br.toDual hnd).symm f : U), ((Br.toDual hnd).symm f).2, fun u hu => ?_⟩
  have h := LinearMap.BilinForm.apply_toDual_symm_apply (B := Br) (hB := hnd) f ⟨u, hu⟩
  rw [hsymm]
  exact h

open Classical in

private theorem exists_dual {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (Δ : Finset (B →₀ ℝ)) (hli : LinearIndependent ℝ (fun x : Δ => (x : B →₀ ℝ))) :
    ∃ ev : (B →₀ ℝ) → (B →₀ ℝ), (∀ l ∈ Δ, ev l ∈ Submodule.span ℝ (Set.range (fun x : Δ => (x : B →₀ ℝ)))) ∧
      ∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0 := by
  set U : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ (Set.range (fun x : Δ => (x : B →₀ ℝ))) with hU
  have hsymm : ∀ x y, HXR2Aux.Bf M x y = HXR2Aux.Bf M y x := fun x y => by
    rw [HXR2Aux.Bf_apply, HXR2Aux.Bf_apply, HXR2Aux.formP_symm]
  have hpos : ∀ v, v ≠ 0 → 0 < HXR2Aux.Bf M v v := fun v hv => by
    rw [HXR2Aux.Bf_apply]
    unfold E1.formP
    have := F26.Glue.geometricForm_pos cs v hv
    have h2 : (0 : ℝ) < F16.CoxeterMatrix.geometricForm M v v := this
    linarith
  let b0 : Module.Basis Δ ℝ U := Module.Basis.span hli
  have hiU : ∀ i ∈ Δ, i ∈ U := fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hb0 : ∀ i (hi : i ∈ Δ), (⟨i, hiU i hi⟩ : U) = b0 ⟨i, hi⟩ := fun i hi =>
    (Module.Basis.span_apply hli ⟨i, hi⟩).symm
  have hrep : ∀ l : Δ, ∃ ρ ∈ U, ∀ u (hu : u ∈ U), HXR2Aux.Bf M u ρ = b0.coord l ⟨u, hu⟩ :=
    fun l => exists_rep_f (HXR2Aux.Bf M) hsymm hpos U (b0.coord l)
  choose ρ hρU hρ using hrep
  refine ⟨fun l => if hl : l ∈ Δ then ρ ⟨l, hl⟩ else 0, ?_, ?_⟩
  · intro l hl
    simp only [dif_pos hl]
    exact hρU _
  · intro i hi l hl
    simp only [dif_pos hl]
    have h := hρ ⟨l, hl⟩ i (hiU i hi)
    rw [HXR2Aux.Bf_apply] at h
    rw [h, hb0 i hi, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hil : i = l
    · subst hil; simp
    · have : (⟨i, hi⟩ : Δ) ≠ ⟨l, hl⟩ := fun h' => hil (congrArg Subtype.val h')
      rw [if_neg this, if_neg hil]

section W2

variable {B : Type}

private theorem cone_single (ev : (B →₀ ℝ) → (B →₀ ℝ)) (i y : B →₀ ℝ) :
    y ∈ HXD3Lib.cone ev {i} ↔ ∃ c : ℝ, 0 ≤ c ∧ y = c • ev i := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c i, hc i (Finset.mem_singleton_self i), by rw [Finset.sum_singleton]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun _ => c, fun _ _ => hc, by rw [Finset.sum_singleton]⟩

end W2

open Classical in

private theorem pwall : T2P0.PWALL := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx
  obtain ⟨hirr, hcard, hq, hu, -, hD, hrv1, hrv2, hg, hgC, -⟩ := hctx
  obtain ⟨Δ, hΔ⟩ := exists_simple (cs := cs) hcard χ e q
  obtain ⟨ev, hevU, hdual⟩ := exists_dual cs Δ hΔ.2.1
  have hdualX : ∀ P : Prop, ∀ (d1 d2 : Decidable P), @ite ℝ P d1 1 0 = @ite ℝ P d2 1 0 := by
    intro P d1 d2
    by_cases h : P <;> simp [h]
  have hΔV : ∀ δ ∈ Δ, δ ∈ R0.VQ cs q := fun δ hδ => Submodule.subset_span (hΔ.1 hδ).1
  have hUV : Submodule.span ℝ (Set.range (fun x : Δ => (x : B →₀ ℝ))) ≤ R0.VQ cs q := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    exact hΔV x x.2
  have hev : ∀ i ∈ Δ, ev i ∈ R0.VQ cs q := fun i hi => hUV (hevU i hi)
  obtain ⟨ρ, hρV, hreg, hPos, hDqc⟩ := HXD3Items.R2a hirr hcard χ e hq
  have hΔP : ∀ δ ∈ Δ, δ ∈ R0.PhiQ cs q ∧ 0 < E1.formP M δ ρ := fun δ hδ => (hPos δ).1 (hΔ.1 hδ)
  have hgen : ∀ γ ∈ R0.PhiQ cs q, 0 < E1.formP M γ ρ →
      ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ Δ, 0 ≤ c δ) ∧ γ = ∑ δ ∈ Δ, c δ • δ :=
    fun γ hγ hp => hΔ.2.2 γ ((hPos γ).2 ⟨hγ, hp⟩)
  have hd1 : ∀ i ∈ Δ, E1.formP M i (ev i) = 1 := fun i hi => by rw [hdual i hi i hi, if_pos rfl]
  have hd0 : ∀ i ∈ Δ, ∀ l ∈ Δ, i ≠ l → E1.formP M i (ev l) = 0 :=
    fun i hi l hl h => by rw [hdual i hi l hl, if_neg h]
  have hDq_nn : ∀ y ∈ R2.Dq χ e q, ∀ δ ∈ Δ, 0 ≤ E1.formP M δ y :=
    fun y hy δ hδ => ((hDqc y).1 hy).2 δ (hΔ.1 hδ)
  have hgi : g⁻¹ ∈ R0B.Stab cs q := HXR5.stab_inv cs q hg
  have hginj : Function.Injective (CoxeterSystem.geometricRepresentation cs g⁻¹) := by
    intro x y h
    have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g) h
    rwa [HXR5.rep_rep_inv, HXR5.rep_rep_inv] at h2
  -- ev j on the ray of ev i: j = i
  have hsingle : ∀ i ∈ Δ, ∀ j ∈ Δ, ∀ c : ℝ, ev j = c • ev i → j = i := by
    intro i hi j hj c hc
    by_contra hne
    have h1 := hd1 j hj
    rw [hc, HXD11T.fP_smul_r, hd0 j hj i hi hne, mul_zero] at h1
    exact zero_ne_one h1
  -- every point of a chart ray lies in C(D)
  have hRC : ∀ R ∈ D3.chartRays χ e q u D, ∀ x ∈ R, x ∈ T3R.T2AB2.ConeD χ e q u D := by
    intro R hR x hx
    refine ⟨{x}, fun _ => 1, ?_, fun _ _ => zero_le_one, by simp⟩
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact Set.mem_sUnion.2 ⟨R, hR, hx⟩
  -- each chart ray: g⁻¹ R = cone(ev i), i ∈ Δ
  have hray : ∀ R ∈ D3.chartRays χ e q u D, ∃ i ∈ Δ,
      (CoxeterSystem.geometricRepresentation cs g⁻¹) '' R = HXD3Lib.cone ev {i} := by
    intro R hR
    obtain ⟨y0, hy0V, hReq⟩ := HXD3Lib.fanFace_own q hR.2.1.1
    have hCeq : (CoxeterSystem.geometricRepresentation cs g⁻¹) '' R =
        R5.FanFaceOf cs q (HXR5.signVec M (CoxeterSystem.geometricRepresentation cs g⁻¹ y0)) := by
      rw [hReq]
      exact HXD3Lib.stab_face q hgi y0
    have hy1V : CoxeterSystem.geometricRepresentation cs g⁻¹ y0 ∈ R0.VQ cs q := HXR5.stab_VQ cs q hgi hy0V
    have hy0R : y0 ∈ R := by
      rw [hReq]
      exact HXR5.self_mem cs q hy0V (fun _ _ => rfl)
    have hy1D : CoxeterSystem.geometricRepresentation cs g⁻¹ y0 ∈ R2.Dq χ e q :=
      hgC ⟨y0, hRC R hR y0 hy0R, rfl⟩
    have hface := HXD3Lib.face_cone q ρ hreg Δ hΔP hgen ev hev hd1 hd0 hy1V (hDq_nn _ hy1D)
    rw [← hCeq] at hface
    have hex : ∃ TR : Finset (B →₀ ℝ), TR ⊆ Δ ∧
        (CoxeterSystem.geometricRepresentation cs g⁻¹) '' R = HXD3Lib.cone ev TR := by
      refine ⟨_, ?_, hface⟩
      exact Finset.filter_subset _ _
    obtain ⟨TR, hTRΔ, hTR⟩ := hex
    have hcard1 := HXD3Lib.finrank_cone Δ TR hTRΔ ev hd1 hd0
    rw [← hTR, HXD3Lib.finrank_image, hR.2.2] at hcard1
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard1.symm
    exact ⟨i, hTRΔ (Finset.mem_singleton_self i), hTR⟩
  -- the index and the scale of each chosen ray vector
  have hpick : ∀ v ∈ rv, ∃ i : B →₀ ℝ, ∃ c : ℝ, i ∈ Δ ∧ 0 < c ∧
      CoxeterSystem.geometricRepresentation cs g⁻¹ v = c • ev i ∧
      ∀ R ∈ D3.chartRays χ e q u D, v ∈ R → (CoxeterSystem.geometricRepresentation cs g⁻¹) '' R = HXD3Lib.cone ev {i} := by
    intro v hv
    obtain ⟨hv0, R0', hR0, hvR0⟩ := hrv1 v hv
    obtain ⟨i, hi, hRi⟩ := hray R0' hR0
    have hmem : CoxeterSystem.geometricRepresentation cs g⁻¹ v ∈ HXD3Lib.cone ev {i} := by
      rw [← hRi]; exact ⟨v, hvR0, rfl⟩
    obtain ⟨c, hc, hcv⟩ := (cone_single ev i _).1 hmem
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hcv
      exact hv0 (hginj (by rw [hcv, map_zero]))
    refine ⟨i, c, hi, lt_of_le_of_ne hc (Ne.symm hc0), hcv, fun R hR hvR => ?_⟩
    obtain ⟨i', hi', hRi'⟩ := hray R hR
    have hmem' : CoxeterSystem.geometricRepresentation cs g⁻¹ v ∈ HXD3Lib.cone ev {i'} := by
      rw [← hRi']; exact ⟨v, hvR, rfl⟩
    obtain ⟨c', -, hcv'⟩ := (cone_single ev i' _).1 hmem'
    have hev_eq : ev i = (c' / c) • ev i' := by
      have h3 : c • ev i = c' • ev i' := by rw [← hcv, ← hcv']
      rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hsingle i' hi' i hi _ hev_eq]
    exact hRi'
  choose! idx sc hidx using hpick
  have hinj : ∀ v ∈ rv, ∀ v' ∈ rv, idx v' = idx v → v' = v := by
    intro v hv v' hv' h
    obtain ⟨-, R, hR, hvR⟩ := hrv1 v hv
    obtain ⟨-, R', hR', hvR'⟩ := hrv1 v' hv'
    have h1 := (hidx v hv).2.2.2 R hR hvR
    have h2 := (hidx v' hv').2.2.2 R' hR' hvR'
    rw [h] at h2
    have hRR : R' = R := (Set.image_injective.2 hginj) (h2.trans h1.symm)
    obtain ⟨w0, -, huniq⟩ := hrv2 R hR
    have e1 := huniq v ⟨hv, hvR⟩
    have e2 := huniq v' ⟨hv', hRR ▸ hvR'⟩
    rw [e1, e2]
  set T : Finset (B →₀ ℝ) := rv.image idx with hTdef
  have hTΔ : T ⊆ Δ := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
    exact (hidx v hv).1
  refine ⟨Δ, ev, T, hΔ, hev, fun i hi l hl => (hdual i hi l hl).trans (hdualX _ _ _), hTΔ, ?_, idx, sc, fun v hv => ⟨Finset.mem_image_of_mem idx hv, (hidx v hv).2.1,
    (hidx v hv).2.2.1, fun v' hv' h => hinj v hv v' hv' h⟩⟩
  ext y
  constructor
  · rintro ⟨y', ⟨s, k, hs, hk, rfl⟩, rfl⟩
    -- each x ∈ s is on a chart ray R; g⁻¹ x is a multiple of ev (idx v_R)
    have hx : ∀ x ∈ s, ∃ j : B →₀ ℝ, ∃ c : ℝ, j ∈ T ∧ 0 ≤ c ∧
        CoxeterSystem.geometricRepresentation cs g⁻¹ x = c • ev j := by
      intro x hxs
      obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.1 (hs hxs)
      obtain ⟨v, ⟨hv, hvR⟩, -⟩ := hrv2 R hR
      have h1 := (hidx v hv).2.2.2 R hR hvR
      have hmem : CoxeterSystem.geometricRepresentation cs g⁻¹ x ∈ HXD3Lib.cone ev {idx v} := by
        rw [← h1]; exact ⟨x, hxR, rfl⟩
      obtain ⟨c, hc, hcx⟩ := (cone_single ev (idx v) _).1 hmem
      exact ⟨idx v, c, Finset.mem_image_of_mem idx hv, hc, hcx⟩
    choose! jx cx hjx using hx
    refine ⟨fun i => ∑ x ∈ s.filter (fun x => jx x = i), k x * cx x, fun i _ =>
      Finset.sum_nonneg (fun x hx' => mul_nonneg (hk x (Finset.mem_filter.1 hx').1)
        (hjx x (Finset.mem_filter.1 hx').1).2.1), ?_⟩
    rw [map_sum]
    have h1 : ∀ x ∈ s, CoxeterSystem.geometricRepresentation cs g⁻¹ (k x • x) = (k x * cx x) • ev (jx x) := by
      intro x hxs
      rw [map_smul, (hjx x hxs).2.2, smul_smul]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := jx) (t := T) (fun x hxs => (hjx x hxs).1)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun x hx' => ?_)
    rw [(Finset.mem_filter.1 hx').2]
  · rintro ⟨t, ht, rfl⟩
    have hinjOn : Set.InjOn idx (rv : Set (B →₀ ℝ)) := fun a ha b hb h => hinj b hb a ha h
    rw [hTdef, Finset.sum_image hinjOn]
    have hevv : ∀ v ∈ rv, ev (idx v) = (sc v)⁻¹ • CoxeterSystem.geometricRepresentation cs g⁻¹ v := by
      intro v hv
      rw [(hidx v hv).2.2.1, smul_smul, inv_mul_cancel₀ (hidx v hv).2.1.ne', one_smul]
    refine ⟨∑ v ∈ rv, (t (idx v) * (sc v)⁻¹) • v, ⟨rv, fun v => t (idx v) * (sc v)⁻¹, ?_, ?_, rfl⟩, ?_⟩
    · intro v hv
      obtain ⟨-, R, hR, hvR⟩ := hrv1 v hv
      exact Set.mem_sUnion.2 ⟨R, hR, hvR⟩
    · intro v hv
      exact mul_nonneg (ht _ (Finset.mem_image_of_mem idx hv)) (inv_nonneg.2 (hidx v hv).2.1.le)
    · rw [map_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [map_smul, hevv v hv, smul_smul]

end T2PWL

private theorem T2PWL.unit_of2 (hS4 : S4.UNIT_S4) (hCOV : T2P.PCOV) (hCE : T2P.PCELLX) : T3R.T2AB2.UNIT_T2AB2 :=
  T2PA.unit_of hS4 T2PWL.pwall hCOV hCE

namespace T2PCV

open F26 BASEPT T2P

section G

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the face of the fan at a point of a face `C` of the fan lies in `C`. -/
private theorem faceAt_sub (q : B →₀ ℝ) {C : Set (B →₀ ℝ)} (hC : R5.IsFanFace cs q C) {y : B →₀ ℝ} (hy : y ∈ C) :
    R6.FaceAt cs q y ⊆ C := by
  obtain ⟨σ, -, rfl⟩ := hC
  rintro z ⟨hzV, hz⟩
  refine ⟨hzV, fun γ hγ => ?_⟩
  obtain ⟨h0, hp, hn⟩ := hy.2 γ hγ
  obtain ⟨z0, zp, zn⟩ := hz γ hγ
  rcases lt_trichotomy (E1.formP M γ y) 0 with hl | he | hg
  · have hz' := zn (sign_neg hl)
    exact ⟨fun h => absurd (h0 h) hl.ne, fun h => absurd (hp h) (not_le.2 hl), fun _ => hz'⟩
  · have hs : SignType.sign (E1.formP M γ y) = 0 := by rw [he, sign_zero]
    have hz' := z0 hs
    exact ⟨fun _ => hz', fun _ => hz'.ge, fun _ => hz'.le⟩
  · have hz' := zp (sign_pos hg)
    exact ⟨fun h => absurd (h0 h) hg.ne', fun _ => hz', fun h => absurd (hn h) (not_le.2 hg)⟩

open Classical in

private theorem relint_cell {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (χ : Bicolouring cs) (e : Bool) (c : Finset E)
    (S : Finset (B →₀ ℝ)) (g' : W) (hfr : R0.IsFree χ e S)
    (him : c.image (fun x : E => (x : B →₀ ℝ)) =
      (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)))
    (y : E) (hyc : y ∈ RelInt c) : (y : B →₀ ℝ) ∈ R6.CellInt χ e g' S := by
  obtain ⟨k, hk, hyk⟩ := hyc
  refine ⟨fun o => if h : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈ E then k ⟨_, h⟩ else 0,
    fun o ho => ?_, ?_⟩
  · obtain ⟨x, hx, hxe⟩ := T2PC.atom_vec c _ _ him o ho
    have hmem : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈ E := by rw [← hxe]; exact x.2
    dsimp only
    rw [dif_pos hmem]
    have hxx : (⟨_, hmem⟩ : E) = x := Subtype.ext hxe.symm
    rw [hxx]
    exact hk x hx
  · rw [hyk, T2PC.sum_conv c _ _ (T2PC.gmo_inj χ e hfr g') him k]

open Classical in
/-- a point of `E` in the open cell is in the relative interior of the cell `c`. -/
private theorem cell_relint {E : Submodule ℝ (B →₀ ℝ)} [DecidableEq (B →₀ ℝ)] (χ : Bicolouring cs) (e : Bool) (c : Finset E)
    (S : Finset (B →₀ ℝ)) (g' : W) (hfr : R0.IsFree χ e S)
    (him : c.image (fun x : E => (x : B →₀ ℝ)) =
      (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)))
    (y : E) (hy : (y : B →₀ ℝ) ∈ R6.CellInt χ e g' S) : y ∈ RelInt c := by
  obtain ⟨kf, hk, hyk⟩ := hy
  let k : E → ℝ := fun x => if h : ∃ o ∈ R3.atoms χ e S,
      CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) = (x : B →₀ ℝ) then kf (Classical.choose h) else 0
  refine ⟨k, fun x hx => ?_, ?_⟩
  · obtain ⟨o, ho, hGo⟩ := T2PC.vec_atom c _ _ him x hx
    have h : ∃ o ∈ R3.atoms χ e S, CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) = (x : B →₀ ℝ) :=
      ⟨o, ho, hGo⟩
    simp only [k, dif_pos h]
    exact hk _ (Classical.choose_spec h).1
  · apply Subtype.ext
    rw [T2PC.sum_conv c _ _ (T2PC.gmo_inj χ e hfr g') him k, hyk]
    refine Finset.sum_congr rfl (fun o ho => ?_)
    obtain ⟨x, hx, hxe⟩ := T2PC.atom_vec c _ _ him o ho
    have hmem : CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o) ∈ E := by rw [← hxe]; exact x.2
    rw [dif_pos hmem]
    have h : ∃ o' ∈ R3.atoms χ e S, CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o') =
        ((⟨_, hmem⟩ : E) : B →₀ ℝ) := ⟨o, ho, rfl⟩
    have hch := Classical.choose_spec h
    have heq : Classical.choose h = o := T2PC.gmo_inj χ e hfr g' _ hch.1 o ho hch.2
    simp only [k, dif_pos h, heq]

end G

/-- the open cell of a free face realised at `g'` with its cell in `C`, meeting `X`: the face is new and the open cell
lies in `X`. -/
private theorem cell_core : ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) (Db D : Set (B →₀ ℝ)) (rv : Finset (B →₀ ℝ)) (g : W)
    (y₀ : B →₀ ℝ), Ctx χ e q u Db D rv g y₀ →
    ∀ (S0 : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S0 → g' ∈ R0B.Stab cs q → R0B.IsRealised χ e u g' S0 →
    R6.Cell χ e g' S0 ⊆ T3R.T2AB2.ConeD χ e q u D → ∀ y1 ∈ R6.CellInt χ e g' S0, y1 ∈ Xc χ e q u D y₀ →
    R7.IsNew χ e q S0 ∧ R6.CellInt χ e g' S0 ⊆ Xc χ e q u D y₀ := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx S0 g' hfree hg' hreal hcellC y1 hy1 hy1X
  obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, hgC, -⟩ := hctx
  classical
  have hDqfan := HXR6.Dq_isFan hirr hcard χ e hq

  have hatEq : ∀ z ∈ T3R.T2AB2.ConeD χ e q u D, ∀ w, R6.IsHat χ e q z w →
      w = CoxeterSystem.geometricRepresentation cs g⁻¹ z := by
    rintro z hz w ⟨hwD, h, hh, hw⟩
    have hgz : CoxeterSystem.geometricRepresentation cs g⁻¹ z ∈ R2.Dq χ e q := hgC ⟨z, hz, rfl⟩
    have hmul : h * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul hh hg
    have hw' : CoxeterSystem.geometricRepresentation cs (h * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ z) = w := by
      rw [HXR5.rep_mul, HXR5.rep_rep_inv, hw]
    have hfix := HXR5.face_fix cs q hDqfan hmul hgz (by rw [hw']; exact hwD)
    rw [← hw', hfix]
  have hCI : ∀ y ∈ R6.CellInt χ e g' S0, y ∈ T3R.T2AB2.ConeD χ e q u D := by
    rintro y ⟨k, hk, hyk⟩
    exact hcellC ⟨k, fun o ho => (hk o ho).le, hyk⟩
  obtain ⟨hhat1, -, hcar1, -, -, -⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S0 hfree g' hg' hreal y1 hy1
  obtain ⟨-, w, S, hw, hS, hnS⟩ := hy1X.1
  have e1 := hatEq y1 (hCI y1 hy1) w hw
  have e2 := hatEq y1 (hCI y1 hy1) _ hhat1
  rw [e1] at hS
  rw [e2] at hcar1
  have hSS : S = S0 := HXR7.carriers_eq χ e hS hcar1
  have hnew : R7.IsNew χ e q S0 := hSS ▸ hnS
  have hall : ∀ z ∈ R6.CellInt χ e g' S0, z ∈ T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) := by
    intro z hz
    obtain ⟨hhatz, -, hcarz, -, -, -⟩ := R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S0 hfree g' hg' hreal z hz
    exact ⟨hCI z hz, _, S0, hhatz, hcarz, hnew⟩
  refine ⟨hnew, fun y' hy' => ⟨hall y' hy', ?_⟩⟩
  have hconv : Convex ℝ (R6.CellInt χ e g' S0) := by
    rintro x ⟨k1, hk1, rfl⟩ y ⟨k2, hk2, rfl⟩ a b ha hb hab
    refine ⟨fun o => a * k1 o + b * k2 o, fun o ho => ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hk1 o ho)) (mul_nonneg hb (hk2 o ho).le)
      · have hb' : 0 < b := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hk1 o ho).le) (mul_pos hb' (hk2 o ho))
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun o _ => by simp only [smul_smul, add_smul])
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := Finsupp.lcoeFun
  have hconvI : Convex ℝ (L '' R6.CellInt χ e g' S0) := hconv.linear_image L
  have hsub : L '' R6.CellInt χ e g' S0 ⊆
      (fun x : B →₀ ℝ => (x : B → ℝ)) '' T3R.T2AB2.NewIn χ e q (T3R.T2AB2.ConeD χ e q u D) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hall z hz, rfl⟩
  have h1 := hconvI.isPreconnected.subset_connectedComponentIn ⟨y1, hy1, rfl⟩ hsub
  have h2 := h1 ⟨y', hy', rfl⟩
  rw [connectedComponentIn_eq hy1X.2]
  exact h2

private theorem pcov : PCOV := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch
  classical
  have hXS := T2PX.pxs_of (T2PW.pws_of (T2PA.prvli_of_pwall T2PWL.pwall)) B W M cs χ e q u Db D rv g y₀ hctx Y hY
    Ws Ds Ls K hch
  have hcore := cell_core B W M cs χ e q u Db D rv g y₀ hctx
  have hK := hch.2.2.2
  have toX : ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), y ∈ Xset Ws Ls →
      (y : B →₀ ℝ) ∈ Xc χ e q u D y₀ := fun y hy => hXS ▸ ⟨y, hy, rfl⟩
  have ofX : ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), (y : B →₀ ℝ) ∈ Xc χ e q u D y₀ →
      y ∈ Xset Ws Ls := by
    intro y hy
    rw [← hXS] at hy
    obtain ⟨y', hy', he⟩ := hy
    rwa [← Subtype.ext he]
  constructor
  · rintro c hc ⟨y1, hy1c, hy1X⟩ y hy
    obtain ⟨S0, g', hfree, hg', hreal, hcellC, himg0⟩ := (hK c).1 hc
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S0).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    have h1 := relint_cell χ e c S0 g' hfree himg y1 hy1c
    exact ofX y ((hcore S0 g' hfree hg' hreal hcellC _ h1 (toX y1 hy1X)).2
      (relint_cell χ e c S0 g' hfree himg y hy))
  · intro y hy
    have hyX := toX y hy
    obtain ⟨-, v, S, hhat, hcar, -⟩ := hyX.1
    have hCH := T2PH.pch_of_pff (T2PFF.pff_of_pwall T2PWL.pwall)
    obtain ⟨hfreeS, hrealS, hyint⟩ :=
      T2PL.plast_of_pch hCH B W M cs χ e q u Db D rv g y₀ hctx _ hyX v S hhat hcar
    have hFF := T2PFF.pff_of_pwall T2PWL.pwall B W M cs χ e q u Db D rv g y₀ hctx
    obtain ⟨hirr, hcard, hq, hu, -, -, -, -, hg, -, -⟩ := hctx
    obtain ⟨-, -, -, -, hcellF, -⟩ :=
      R6.unitProof_R6 B W M cs hirr hcard χ e q hq u hu S hfreeS g hg hrealS _ hyint
    have hcellC : R6.Cell χ e g S ⊆ T3R.T2AB2.ConeD χ e q u D := hcellF.trans (faceAt_sub q hFF hyX.1.1)
    have hAE : ∀ x ∈ (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)),
        x ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) := by
      intro x hx
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
      apply Submodule.subset_span
      apply hcellC
      refine ⟨fun o' => if o' = o then 1 else 0, fun o' _ => ?_, ?_⟩
      · show (0 : ℝ) ≤ if o' = o then 1 else 0
        split_ifs <;> norm_num
      · simp [ho]
    let c : Finset (Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D)) :=
      ((R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o))).subtype
        (fun x => x ∈ Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D))
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S).image (fun o => CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)) := by
      have h := Finset.subtype_map_of_mem hAE
      rw [Finset.map_eq_image] at h
      exact h
    exact ⟨c, (hK c).2 ⟨S, g, hfreeS, hg, hrealS, hcellC, himg⟩, cell_relint χ e c S g hfreeS himg y hyint⟩

private theorem pcellx : PCELLX := by
  intro B W _ M _ _ cs χ e q u Db D rv g y₀ hctx Y hY Ws Ds Ls K hch c
  classical
  have hXS := T2PX.pxs_of (T2PW.pws_of (T2PA.prvli_of_pwall T2PWL.pwall)) B W M cs χ e q u Db D rv g y₀ hctx Y hY
    Ws Ds Ls K hch
  have hcore := cell_core B W M cs χ e q u Db D rv g y₀ hctx
  have hK := hch.2.2.2
  have toX : ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), y ∈ Xset Ws Ls →
      (y : B →₀ ℝ) ∈ Xc χ e q u D y₀ := fun y hy => hXS ▸ ⟨y, hy, rfl⟩
  have ofX : ∀ y : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D), (y : B →₀ ℝ) ∈ Xc χ e q u D y₀ →
      y ∈ Xset Ws Ls := by
    intro y hy
    rw [← hXS] at hy
    obtain ⟨y', hy', he⟩ := hy
    rwa [← Subtype.ext he]
  constructor
  · rintro ⟨hc, hsub⟩
    obtain ⟨S0, g', hcell⟩ := (hK c).1 hc
    obtain ⟨hfree, hg', hreal, hcellC, himg0⟩ := hcell
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S0).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    have hy : (∑ x ∈ c, (fun _ => (1 : ℝ)) x • x) ∈ RelInt c := ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
    have hyX := toX _ (hsub hy)
    have hyC := relint_cell χ e c S0 g' hfree himg _ hy
    exact ⟨S0, g', ⟨hfree, hg', hreal, hcellC, himg0⟩, (hcore S0 g' hfree hg' hreal hcellC _ hyC hyX).1,
      ⟨_, hyC, hyX⟩⟩
  · rintro ⟨S0, g', hcell, -, y1, hy1c, hy1X⟩
    have hcK : c ∈ K := (hK c).2 ⟨S0, g', hcell⟩
    obtain ⟨hfree, hg', hreal, hcellC, himg0⟩ := hcell
    have himg : c.image (fun x : Submodule.span ℝ (T3R.T2AB2.ConeD χ e q u D) => (x : B →₀ ℝ)) =
        (R3.atoms χ e S0).image (fun o => CoxeterSystem.geometricRepresentation cs g' (R3.MoOf χ e o)) := by
      convert himg0
    exact ⟨hcK, fun y hy => ofX y ((hcore S0 g' hfree hg' hreal hcellC y1 hy1c hy1X).2
      (relint_cell χ e c S0 g' hfree himg y hy))⟩

end T2PCV

private theorem T2PCV.unit_of_S4 (hS4 : S4.UNIT_S4) : T3R.T2AB2.UNIT_T2AB2 :=
  T2PA.unit_of hS4 T2PWL.pwall T2PCV.pcov T2PCV.pcellx

end Section13

end HXT3CAux

theorem T3C.unitProof_T3C : T3C.UNIT_T3C := by
  intro hD12 hB2
  have hT2 := HXT3CAux.Section13.T2PCV.unit_of_S4 S4.unitProof_S4
  apply T3R.unit_of_goals7 hD12 hT2 hB2
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu
  exact ⟨⟨HXT3CAux.pb1 χ e q u hirr hcard hq hu, HXT3CAux.pgd χ e q u hirr hcard hq hu,
    HXT3CAux.pcl χ e q u hirr hcard hq hu, HXT3CAux.pnd χ e q u hirr hcard hq hu⟩,
    HXT3CAux.exists_key_of_T2AB2 χ e q u hirr hcard hq hu hT2⟩
