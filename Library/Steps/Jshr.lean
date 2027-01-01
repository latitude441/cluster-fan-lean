/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.R2a1
public import Library.Base002.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace JSHR

open F2

/-- interval-shelling data of `K` (facets `Fc i`, `m` vertices, restriction faces `τ i`, `i < N`) and
of `L` (facets `Gc j`, `m'` vertices, restriction faces `ρ j`, `j < N'`) give interval-shelling data of the join `K * L`: the
facets `Fc i ⊔ Gc j` in the lexicographic order of `(i, j)` (number `n = j + N' * i`, so `i = n / N'`, `j = n % N'`), with
`m + m'` vertices and restriction faces `τ i ⊔ ρ j`. -/
def JSH_A : Prop :=
  ∀ (V : Type) [LinearOrder V] (V' : Type) [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (m m' N N' : ℕ) (Fc τ : ℕ → Finset V) (Gc ρ : ℕ → Finset V'),
    LFR2A1.IvData K m N Fc τ → LFR2A1.IvData L m' N' Gc ρ →
      LFR2A1.IvData (join K L) (m + m') (N * N')
        (fun n => joinFace (Fc (n / N')) (Gc (n % N')))
        (fun n => joinFace (τ (n / N')) (ρ (n % N')))

/-- with the same data, if `σ₁` lies in `τ i` whenever it lies in `Fc i`, and `σ₂`
lies in `ρ j` whenever it lies in `Gc j`, then `σ₁ ⊔ σ₂` lies in the restriction face `τ i ⊔ ρ j` of every facet `Fc i ⊔ Gc j`
of the join that contains it. -/
def JSH_B : Prop :=
  ∀ (V : Type) [LinearOrder V] (V' : Type) [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (m m' N N' : ℕ) (Fc τ : ℕ → Finset V) (Gc ρ : ℕ → Finset V'),
    LFR2A1.IvData K m N Fc τ → LFR2A1.IvData L m' N' Gc ρ →
      ∀ (σ₁ : Finset V) (σ₂ : Finset V'), (∀ i < N, σ₁ ⊆ Fc i → σ₁ ⊆ τ i) → (∀ j < N', σ₂ ⊆ Gc j → σ₂ ⊆ ρ j) →
        ∀ n < N * N', joinFace σ₁ σ₂ ⊆ joinFace (Fc (n / N')) (Gc (n % N')) →
          joinFace σ₁ σ₂ ⊆ joinFace (τ (n / N')) (ρ (n % N'))

/-- both. -/
def UNIT_JSHR : Prop := JSH_A ∧ JSH_B

end JSHR

namespace HXJSHRAux

open F2

variable {V W : Type*}

theorem splitFace (S : Finset (V ⊕ₗ W)) :
    ∃ (A : Finset V) (B : Finset W), joinFace A B = S := by
  let U : Finset (V ⊕ W) := S
  refine ⟨U.toLeft, U.toRight, ?_⟩
  rw [joinFace, Finset.toLeft_disjSum_toRight]
  change U.map (Function.Embedding.refl _) = U
  exact Finset.map_refl

theorem joinedSubset {A C : Finset V} {B D : Finset W} :
    joinFace A B ⊆ joinFace C D ↔ A ⊆ C ∧ B ⊆ D := by
  simp only [joinFace, Finset.map_subset_map, Finset.disjSum_subset,
    Finset.toLeft_disjSum, Finset.toRight_disjSum]

theorem joinedMember [LinearOrder V] [LinearOrder W] {K : Finset (Finset V)} {L : Finset (Finset W)}
    {A : Finset V} {B : Finset W} :
    joinFace A B ∈ join K L ↔ A ∈ K ∧ B ∈ L := by
  simp only [join, Finset.mem_image, Prod.exists, Finset.mem_product,
    joinFace, Finset.map_inj, Finset.disjSum_inj]
  constructor
  · rintro ⟨C, D, ⟨hC, hD⟩, rfl, rfl⟩
    exact ⟨hC, hD⟩
  · rintro ⟨hA, hB⟩
    exact ⟨A, B, ⟨hA, hB⟩, rfl, rfl⟩

theorem indexBounds {n rows width : ℕ} (hn : n < rows * width) :
    n / width < rows ∧ n % width < width := by
  cases width with
  | zero => simp at hn
  | succ w =>
    exact ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos w)).2 hn, Nat.mod_lt _ (Nat.succ_pos w)⟩

theorem decodeIndex (i : ℕ) {j width : ℕ} (hj : j < width) :
    (j + width * i) / width = i ∧ (j + width * i) % width = j := by
  have hw : 0 < width := by omega
  constructor
  · rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- At a pair satisfying both predicates, avoiding every earlier pair is equivalent
to avoiding every earlier index in each coordinate. -/
theorem earlierPairs {n width : ℕ} {P Q : ℕ → Prop} (hw : 0 < width)
    (hP : P (n / width)) (hQ : Q (n % width)) :
    (∀ k < n, ¬ (P (k / width) ∧ Q (k % width))) ↔
      (∀ i < n / width, ¬ P i) ∧ (∀ j < n % width, ¬ Q j) := by
  have hsplit := Nat.mod_add_div n width
  have hj := Nat.mod_lt n hw
  constructor
  · intro h
    constructor
    · intro i hi hPi
      have hrow := Nat.mul_lt_mul_of_pos_left hi hw
      have hk : n % width + width * i < n := by omega
      obtain ⟨hdiv, hmod⟩ := decodeIndex i hj
      apply h _ hk
      simpa only [hdiv, hmod] using And.intro hPi hQ
    · intro j hlt hQj
      have hk : j + width * (n / width) < n := by omega
      obtain ⟨hdiv, hmod⟩ := decodeIndex (n / width) (hlt.trans hj)
      apply h _ hk
      simpa only [hdiv, hmod] using And.intro hP hQj
  · rintro ⟨hleft, hright⟩ k hk ⟨hkP, hkQ⟩
    have hle : k / width ≤ n / width := Nat.div_le_div_right hk.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hleft _ hlt hkP
    · have hsplitK := Nat.mod_add_div k width
      rw [heq] at hsplitK
      exact hright _ (by omega) hkQ

theorem jointIntervals : JSHR.JSH_A := by
  intro V _ W _ K L m m' N M Fc τ Gc ρ hK hL
  constructor
  · intro n hn
    obtain ⟨hi, hj⟩ := indexBounds hn
    obtain ⟨cardF, resF, newF⟩ := hK.1 _ hi
    obtain ⟨cardG, resG, newG⟩ := hL.1 _ hj
    refine ⟨?_, joinedSubset.mpr ⟨resF, resG⟩, ?_⟩
    · simp only [joinFace, Finset.card_map, Finset.card_disjSum, cardF, cardG]
    · intro S hS
      obtain ⟨A, B, rfl⟩ := splitFace S
      obtain ⟨hA, hB⟩ := joinedSubset.mp hS
      have earlier := earlierPairs (n := n) (width := M)
        (P := fun i => A ⊆ Fc i) (Q := fun j => B ⊆ Gc j) (by omega) hA hB
      simp only [joinedMember, joinedSubset]
      rw [earlier, ← newF A hA, ← newG B hB]
      exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩,
        fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  · intro S hS
    obtain ⟨A, B, rfl⟩ := splitFace S
    obtain ⟨hAK, hBL⟩ := joinedMember.mp hS
    obtain ⟨i, hi, hA⟩ := hK.2 A hAK
    obtain ⟨j, hj, hB⟩ := hL.2 B hBL
    obtain ⟨hdiv, hmod⟩ := decodeIndex i hj
    have hnum : j + M * i < N * M := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mp
      simpa only [hdiv] using hi
    refine ⟨j + M * i, hnum, ?_⟩
    simpa only [hdiv, hmod, joinedSubset] using And.intro hA hB

end HXJSHRAux

theorem JSHR.unitProof_JSHR : JSHR.UNIT_JSHR := by
  refine ⟨HXJSHRAux.jointIntervals, ?_⟩
  intro V _ W _ K L m m' N M Fc τ Gc ρ _ _ σ₁ σ₂ h₁ h₂ n hn hσ
  obtain ⟨hi, hj⟩ := HXJSHRAux.indexBounds hn
  obtain ⟨hF, hG⟩ := HXJSHRAux.joinedSubset.mp hσ
  exact HXJSHRAux.joinedSubset.mpr ⟨h₁ _ hi hF, h₂ _ hj hG⟩
